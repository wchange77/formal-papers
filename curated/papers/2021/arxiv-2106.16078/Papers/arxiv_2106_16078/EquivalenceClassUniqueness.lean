module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16078.CovarianceIdentifiability

import Mathlib.Algebra.Order.Star.Real

/-!
# Examples and Equivalence-Class Uniqueness (Proposition 2)

This module formalizes Examples 1–2 and Proposition 2 (`prop:unique_of_equiv_class`) from
Section 3.1 of Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and Tyler Summers,
*Identification of Linear Systems with Multiplicative Noise from Multiple Trajectory Data*,
arXiv:2106.16078v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_16078.example1_tildeA_tildeB_entries`,
  `Papers.arxiv_2106_16078.example1_SigmaA_of_alpha_shift`,
  `Papers.arxiv_2106_16078.example2_eigenNoise_variance_identifiable`,
  `Papers.arxiv_2106_16078.example2_eigenNoise_nonidentifiable_of_shared_support`:
  Examples 1 and 2 illustrating unidentifiable covariance entries and eigen-noise variances.
- `Papers.arxiv_2106_16078.prop2_i_unique_equivClassB_of_one`,
  `Papers.arxiv_2106_16078.prop2_i_unique_equivClassA_of_one`,
  `Papers.arxiv_2106_16078.prop2_i_unique_equivClassSigma_of_one_one`,
  `Papers.arxiv_2106_16078.prop2_i_infinite_equivClassA_of_posDef`,
  `Papers.arxiv_2106_16078.prop2_i_infinite_equivClassB_of_posDef`,
  `Papers.arxiv_2106_16078.prop2_i_infinite_equivClassSigma_of_posDef`:
  Proposition 2(i) uniqueness for scalar state/input dimension and infinitude under strict
  positive definiteness.
- `Papers.arxiv_2106_16078.T_A`, `Papers.arxiv_2106_16078.uniqueAlphaForTA`,
  `Papers.arxiv_2106_16078.prop2_ii_unique_affine_intersection`,
  `Papers.arxiv_2106_16078.prop2_ii_subsingleton_equivClassA_inter`,
  `Papers.arxiv_2106_16078.prop2_ii_existsUnique_equivClassA_inter_iff`,
  `Papers.arxiv_2106_16078.T_B`, `Papers.arxiv_2106_16078.uniqueBetaForTB`,
  `Papers.arxiv_2106_16078.prop2_ii_unique_affine_intersection_B`,
  `Papers.arxiv_2106_16078.prop2_ii_subsingleton_equivClassB_inter`,
  `Papers.arxiv_2106_16078.prop2_ii_existsUnique_equivClassB_inter_iff`,
  `Papers.arxiv_2106_16078.prop2_ii_erratum_counterexample`:
  Proposition 2(ii) for both `SigmaA` and `SigmaB`, together with the positive-semidefiniteness
  erratum counterexample and sharp repaired characterizations.

## Source correspondence

- Section 3.1 (`lines 348–433`): Example 1 (`exam:identifiability`) and Example 2
  (`exam:system_eigen_noises`).
- Section 3.1 (`lines 435–454`): Proposition 2 (`prop:unique_of_equiv_class`) for `S*(tildeSA)`,
  `S*(tildeSB)`, `S*_Sigma`, `T_A`, and `T_B`.

## Formalization Notes

In Proposition 2(ii) (`\label{prop:unique_of_equiv_class}`, p. 5, lines 440–444 of
`arXiv:2106.16078v1`), the paper states that whenever $S^*(\tilde{\Sigma}_A')$ has infinitely many
elements and $\gamma_{ij, kl} \ne \delta_{ij, kl}$ for all $i < j$ and $k < l$, the intersection
$S^*(\tilde{\Sigma}_A') \cap T_A$ has a unique element (and similarly for
$S^*(\tilde{\Sigma}_B') \cap T_B$). Because $S^*(\tilde{\Sigma}_A')$ imposes the
positive-semidefiniteness constraint $\Sigma_A(\alpha) \succeq 0$, the unique affine solution
$\Sigma_A(\alpha_{\mathrm{unique}}) \in \{\Sigma_A(\alpha) : \alpha\} \cap T_A$ fails to belong to
$S^*(\tilde{\Sigma}_A')$ whenever $\tau_{ij, kl}$ lies outside the positive-semidefinite
feasibility interval. Theorem `prop2_ii_erratum_counterexample` exhibits an explicit $n = 2$
counterexample with $\Sigma_A = I_4 \succ 0$, $\gamma = 1$, $\delta = 0$, $\tau = 2$, where
$S^*(\tilde{\Sigma}_A')$ is infinite by Proposition 2(i) and $\gamma \ne \delta$, yet the unique
affine solution has $\alpha = 2$, quadratic form value $-2 < 0$ on $e_{(0,0)} - e_{(1,1)}$, and
$S^*(\tilde{\Sigma}_A') \cap T_A = \emptyset$. Theorems `prop2_ii_unique_affine_intersection`,
`prop2_ii_subsingleton_equivClassA_inter`, `prop2_ii_existsUnique_equivClassA_inter_iff` (and
their `T_B` counterparts) establish the sharp repaired statements.
-/

@[expose] public section

namespace Papers.arxiv_2106_16078

open Matrix
open scoped Kronecker

/-! ### Examples 1 & 2 (`exam:identifiability` and `exam:system_eigen_noises`) -/

/-- The first diagonal basis index `(0, 0)` of `LowerTriIdx 2`. -/
def lt2_0 : LowerTriIdx 2 := ⟨(0, 0), le_rfl⟩

/-- The off-diagonal basis index `(0, 1)` of `LowerTriIdx 2`. -/
def lt2_1 : LowerTriIdx 2 := ⟨(0, 1), by decide⟩

/-- The second diagonal basis index `(1, 1)` of `LowerTriIdx 2`. -/
def lt2_2 : LowerTriIdx 2 := ⟨(1, 1), le_rfl⟩

/-- The unique element `(0, 1)` of `StrictPairIdx 2`. -/
def sp2_01 : StrictPairIdx 2 := ⟨(0, 1), by decide⟩

/-- The unique element `(0, 0)` of `LowerTriIdx 1`. -/
def lt1_0 : LowerTriIdx 1 := ⟨(0, 0), le_rfl⟩

/-- Every element of `StrictPairIdx 2` is equal to `sp2_01`. -/
theorem strictPairIdx_two_eq (p : StrictPairIdx 2) : p = sp2_01 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl _ hij).elim
  · rfl
  · exact (hij.not_ge (by decide)).elim
  · exact (lt_irrefl _ hij).elim

/-- **Example 1 (`exam:identifiability`)**: explicit entries of `tildeA A` for a `2 × 2` matrix `A`
and `tildeB B` for a `2 × 1` matrix `B`. -/
theorem example1_tildeA_tildeB_entries
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ) :
    tildeA A lt2_0 lt2_0 = A 0 0 * A 0 0 ∧
    tildeA A lt2_0 lt2_1 = A 0 0 * A 0 1 + A 0 1 * A 0 0 ∧
    tildeA A lt2_0 lt2_2 = A 0 1 * A 0 1 ∧
    tildeA A lt2_1 lt2_0 = A 0 0 * A 1 0 ∧
    tildeA A lt2_1 lt2_1 = A 0 0 * A 1 1 + A 0 1 * A 1 0 ∧
    tildeA A lt2_1 lt2_2 = A 0 1 * A 1 1 ∧
    tildeA A lt2_2 lt2_0 = A 1 0 * A 1 0 ∧
    tildeA A lt2_2 lt2_1 = A 1 0 * A 1 1 + A 1 1 * A 1 0 ∧
    tildeA A lt2_2 lt2_2 = A 1 1 * A 1 1 ∧
    tildeB B lt2_0 lt1_0 = B 0 0 * B 0 0 ∧
    tildeB B lt2_1 lt1_0 = B 0 0 * B 1 0 ∧
    tildeB B lt2_2 lt1_0 = B 1 0 * B 1 0 := by
  have h01 : (0 : Fin 2) < 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [tildeA_def, tildeB_def, Q2_def, lt2_0, lt2_1, lt2_2, lt1_0]
  · rw [mul_Q1_diag, P1_mul_apply, kronecker_apply]
  · rw [mul_Q1_offDiag _ _ h01, P1_mul_apply, P1_mul_apply, kronecker_apply, kronecker_apply]
  · rw [mul_Q1_diag, P1_mul_apply, kronecker_apply]
  · rw [mul_Q1_diag, P1_mul_apply, kronecker_apply]
  · rw [mul_Q1_offDiag _ _ h01, P1_mul_apply, P1_mul_apply, kronecker_apply, kronecker_apply]
  · rw [mul_Q1_diag, P1_mul_apply, kronecker_apply]
  · rw [mul_Q1_diag, P1_mul_apply, kronecker_apply]
  · rw [mul_Q1_offDiag _ _ h01, P1_mul_apply, P1_mul_apply, kronecker_apply, kronecker_apply]
  · rw [mul_Q1_diag, P1_mul_apply, kronecker_apply]
  · rw [mul_Q1_diag, P1_mul_apply, kronecker_apply]
  · rw [mul_Q1_diag, P1_mul_apply, kronecker_apply]
  · rw [mul_Q1_diag, P1_mul_apply, kronecker_apply]

/-- **Example 1 (`exam:identifiability`)**: shifting `alphaStar SigmaA` by a scalar `δ` on `n = 2`
perturbs the four coupled corner entries `((0, 0), (1, 1))`, `((1, 1), (0, 0))` by `+δ` and
`((0, 1), (1, 0))`, `((1, 0), (0, 1))` by `-δ`. -/
theorem example1_SigmaA_of_alpha_shift
    {SigmaA : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hSymm : SigmaA.IsSymm) (δ : ℝ) :
    let S := SigmaA_of_alpha (tildeSigmaA' (blockReshapeG SigmaA))
      (alphaStar SigmaA + fun _ _ ↦ δ)
    S (0, 0) (1, 1) = SigmaA (0, 0) (1, 1) + δ ∧
    S (0, 1) (1, 0) = SigmaA (0, 1) (1, 0) - δ ∧
    S (1, 0) (0, 1) = SigmaA (1, 0) (0, 1) - δ ∧
    S (1, 1) (0, 0) = SigmaA (1, 1) (0, 0) + δ := by
  have hdecomp :
      SigmaA_of_alpha (tildeSigmaA' (blockReshapeG SigmaA)) (alphaStar SigmaA + fun _ _ ↦ δ) =
        SigmaA + blockReshapeF (E_alpha (fun _ _ ↦ δ)) := by
    rw [SigmaA_of_alpha_def, E_alpha_add, ← add_assoc, blockReshapeF_add, ← SigmaA_of_alpha_def,
      SigmaA_of_alpha_alphaStar hSymm]
  have h01 : (0 : Fin 2) < 1 := by decide
  dsimp only
  rw [hdecomp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [blockReshapeF_apply, E_alpha_of_lt_of_lt _ h01 h01]
  · rw [Matrix.add_apply, blockReshapeF_apply]
    change SigmaA (0, 1) (1, 0) + E_alpha (fun _ _ ↦ δ) (0, 1).swap (0, 1) = _
    rw [E_alpha_swap_left, E_alpha_of_lt_of_lt _ h01 h01, ← sub_eq_add_neg]
  · rw [Matrix.add_apply, blockReshapeF_apply]
    change SigmaA (1, 0) (0, 1) + E_alpha (fun _ _ ↦ δ) (0, 1) (0, 1).swap = _
    rw [E_alpha_swap_right, E_alpha_of_lt_of_lt _ h01 h01, ← sub_eq_add_neg]
  · rw [Matrix.add_apply, blockReshapeF_apply]
    change SigmaA (1, 1) (0, 0) + E_alpha (fun _ _ ↦ δ) (0, 1).swap (0, 1).swap = _
    rw [E_alpha_swap_both, E_alpha_of_lt_of_lt _ h01 h01]

/-- **Example 2 (`exam:system_eigen_noises`), unique variance identifiability under disjoint entry
support**: if the `(k₀, l₀)` entry of `Ai i₀` is nonzero while `Ai j k₀ l₀ = 0` for all `j ≠ i₀`,
then `tildeSigmaA' (∑ i, σ_sq i • (Ai i ⊗ₖ Ai i)) ⟨(k₀, k₀), _⟩ ⟨(l₀, l₀), _⟩` equals
`σ_sq i₀ * (Ai i₀ k₀ l₀) ^ 2` and uniquely determines `σ_sq i₀`. -/
theorem example2_eigenNoise_variance_identifiable {n r : ℕ}
    (Ai : Fin r → Matrix (Fin n) (Fin n) ℝ) (σ_sq : Fin r → ℝ)
    (i₀ : Fin r) (k₀ l₀ : Fin n)
    (hi₀ : Ai i₀ k₀ l₀ ≠ 0) (hother : ∀ j : Fin r, j ≠ i₀ → Ai j k₀ l₀ = 0) :
    let SigmaA' := ∑ i : Fin r, σ_sq i • (Ai i ⊗ₖ Ai i)
    tildeSigmaA' SigmaA' ⟨(k₀, k₀), le_rfl⟩ ⟨(l₀, l₀), le_rfl⟩ =
      σ_sq i₀ * (Ai i₀ k₀ l₀) ^ 2 ∧
    σ_sq i₀ =
      tildeSigmaA' SigmaA' ⟨(k₀, k₀), le_rfl⟩ ⟨(l₀, l₀), le_rfl⟩ / (Ai i₀ k₀ l₀) ^ 2 := by
  dsimp only
  have hval :
      tildeSigmaA' (∑ i : Fin r, σ_sq i • (Ai i ⊗ₖ Ai i))
        ⟨(k₀, k₀), le_rfl⟩ ⟨(l₀, l₀), le_rfl⟩ = σ_sq i₀ * (Ai i₀ k₀ l₀) ^ 2 := by
    rw [tildeSigmaA'_def, mul_Q1_diag, P1_mul_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single i₀]
    · simp [sq]
    · intro j _ hj
      simp [hother j hj]
    · intro habs
      exact (habs (Finset.mem_univ i₀)).elim
  refine ⟨hval, ?_⟩
  rw [hval, mul_div_cancel_right₀ _ (pow_ne_zero 2 hi₀)]

/-- **Example 2 (`exam:system_eigen_noises`), non-identifiability under shared single-entry
support**: if every `Ai i` vanishes outside `(0, 0)`, then any two variance vectors `σ_sq₁, σ_sq₂`
satisfying `∑ i, σ_sq₁ i * (Ai i 0 0) ^ 2 = ∑ i, σ_sq₂ i * (Ai i 0 0) ^ 2` generate identical
`SigmaA'` and `tildeSigmaA'`. -/
theorem example2_eigenNoise_nonidentifiable_of_shared_support {n r : ℕ}
    (Ai : Fin r → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hsupp : ∀ (i : Fin r) (k l : Fin (n + 1)), (k, l) ≠ (0, 0) → Ai i k l = 0)
    (σ_sq₁ σ_sq₂ : Fin r → ℝ)
    (hsum : ∑ i : Fin r, σ_sq₁ i * (Ai i 0 0) ^ 2 = ∑ i : Fin r, σ_sq₂ i * (Ai i 0 0) ^ 2) :
    (∑ i : Fin r, σ_sq₁ i • (Ai i ⊗ₖ Ai i)) =
      ∑ i : Fin r, σ_sq₂ i • (Ai i ⊗ₖ Ai i) := by
  ext ⟨k₁, k₂⟩ ⟨l₁, l₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, kronecker_apply, smul_eq_mul]
  by_cases h1 : (k₁, l₁) = (0, 0) <;> by_cases h2 : (k₂, l₂) = (0, 0)
  · rcases Prod.ext_iff.mp h1 with ⟨rfl, rfl⟩
    rcases Prod.ext_iff.mp h2 with ⟨rfl, rfl⟩
    simpa [sq] using hsum
  · have hz : ∀ i : Fin r, Ai i k₂ l₂ = 0 := fun i ↦ hsupp i k₂ l₂ h2
    simp [hz]
  · have hz : ∀ i : Fin r, Ai i k₁ l₁ = 0 := fun i ↦ hsupp i k₁ l₁ h1
    simp [hz]
  · have hz : ∀ i : Fin r, Ai i k₁ l₁ = 0 := fun i ↦ hsupp i k₁ l₁ h1
    simp [hz]

/-! ### Proposition 2 (`prop:unique_of_equiv_class`) and Erratum Counterexample + Repair -/

/-- When `n ≤ 1`, `StrictPairIdx n` is empty. -/
theorem isEmpty_strictPairIdx_of_le_one {n : ℕ} (hn : n ≤ 1) :
    IsEmpty (StrictPairIdx n) := by
  refine ⟨fun ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩ ↦ ?_⟩
  change i < j at hij
  omega

/-- When `n ≤ 1`, `E_alpha α = 0` for every `α`. -/
theorem E_alpha_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1)
    (α : StrictPairIdx n → StrictPairIdx n → ℝ) :
    E_alpha α = 0 := by
  have : IsEmpty (StrictPairIdx n) := isEmpty_strictPairIdx_of_le_one hn
  simp [E_alpha_def]

/-- When `m ≤ 1`, `E_beta β = 0` for every `β`. -/
theorem E_beta_eq_zero_of_le_one {n m : ℕ} (hm : m ≤ 1)
    (β : StrictPairIdx n → StrictPairIdx m → ℝ) :
    E_beta β = 0 := by
  have : IsEmpty (StrictPairIdx m) := isEmpty_strictPairIdx_of_le_one hm
  simp [E_beta_def]

/-- **Proposition 2(i), uniqueness of `S*(tildeSigmaB')` when `m = 1`**: for any positive
semidefinite `SigmaB : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℝ`, `equivClassB` has `SigmaB` as its
unique element. -/
theorem prop2_i_unique_equivClassB_of_one {n : ℕ}
    {SigmaB : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℝ} (hPSD : SigmaB.PosSemidef) :
    ∃! S, S ∈ equivClassB (tildeSigmaB' (blockReshapeG SigmaB)) := by
  refine ⟨SigmaB, mem_equivClassB_self hPSD, ?_⟩
  rintro S ⟨β, rfl, -⟩
  have h1 := SigmaB_of_beta_betaStar hPSD.isHermitian.isSymm
  simp only [SigmaB_of_beta_def, E_beta_eq_zero_of_le_one le_rfl, add_zero] at h1 ⊢
  exact h1

/-- **Proposition 2(i), uniqueness of `S*(tildeSigmaA')` when `n = 1`**: for any positive
semidefinite `SigmaA : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ`, `equivClassA` has `SigmaA` as its
unique element. -/
theorem prop2_i_unique_equivClassA_of_one
    {SigmaA : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ} (hPSD : SigmaA.PosSemidef) :
    ∃! S, S ∈ equivClassA (tildeSigmaA' (blockReshapeG SigmaA)) := by
  refine ⟨SigmaA, mem_equivClassA_self hPSD, ?_⟩
  rintro S ⟨α, rfl, -⟩
  have h1 := SigmaA_of_alpha_alphaStar hPSD.isHermitian.isSymm
  simp only [SigmaA_of_alpha_def, E_alpha_eq_zero_of_le_one le_rfl, add_zero] at h1 ⊢
  exact h1

/-- **Proposition 2(i), uniqueness of `S*_Sigma` when `n = 1` and `m = 1`**. -/
theorem prop2_i_unique_equivClassSigma_of_one_one
    {SigmaA : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ}
    {SigmaB : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ}
    (hA : SigmaA.PosSemidef) (hB : SigmaB.PosSemidef) :
    ∃! p, p ∈ equivClassSigma
      (tildeSigmaA' (blockReshapeG SigmaA)) (tildeSigmaB' (blockReshapeG SigmaB)) := by
  refine ⟨(SigmaA, SigmaB), mem_equivClassSigma_self hA hB, ?_⟩
  rintro ⟨S₁, S₂⟩ ⟨hS₁, hS₂⟩
  exact Prod.ext
    ((prop2_i_unique_equivClassA_of_one hA).unique hS₁ (mem_equivClassA_self hA))
    ((prop2_i_unique_equivClassB_of_one hB).unique hS₂ (mem_equivClassB_self hB))

private lemma exists_pos_posSemidef_sub_smul_one {ι : Type*} [Finite ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (M - c • 1).PosSemidef := by
  have := Fintype.ofFinite ι
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.1.eigenvalues
  have hc_pos : 0 < c :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i
  have hc_le : ∀ i : ι, c ≤ hM.1.eigenvalues i :=
    fun i ↦ Finset.inf'_le hM.1.eigenvalues (Finset.mem_univ i)
  refine ⟨c, hc_pos, ?_⟩
  let U : Matrix ι ι ℝ := (hM.1.eigenvectorUnitary : Matrix ι ι ℝ)
  have hspec : M = U * diagonal hM.1.eigenvalues * star U := by
    have h := hM.1.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using h
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
  have hdiag : c • (1 : Matrix ι ι ℝ) = diagonal (fun _ ↦ c) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hcU : c • (1 : Matrix ι ι ℝ) = U * diagonal (fun _ ↦ c) * star U := by
    calc c • (1 : Matrix ι ι ℝ)
        = c • (U * 1 * star U) := by rw [Matrix.mul_one, hU_mul]
      _ = U * (c • (1 : Matrix ι ι ℝ)) * star U := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = U * diagonal (fun _ ↦ c) * star U := by rw [hdiag]
  have hsub : M - c • 1 = U * diagonal (fun i ↦ hM.1.eigenvalues i - c) * star U := by
    conv_lhs => rw [hspec, hcU]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  rw [hsub]
  exact (PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hc_le i)).mul_mul_conjTranspose_same U

private lemma posSemidef_card_smul_one_add_of_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hE_symm : E.IsSymm) (hE_bound : ∀ u v : ι, |E u v| ≤ 1) :
    (((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) + E).PosSemidef := by
  have hH : (((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) + E).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_one,
      conjTranspose_eq_transpose_of_trivial, hE_symm.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  rw [star_trivial]
  have hterm : ∀ u v : ι, 0 ≤ (x u) ^ 2 + (x v) ^ 2 + 2 * (x u * E u v * x v) := by
    intro u v
    have habs := abs_le.mp (hE_bound u v)
    have h1 : 0 ≤ (1 + E u v) * (x u + x v) ^ 2 + (1 - E u v) * (x u - x v) ^ 2 :=
      add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
        (mul_nonneg (by linarith) (sq_nonneg _))
    linarith
  have hsum : 0 ≤ ∑ u : ι, ∑ v : ι, ((x u) ^ 2 + (x v) ^ 2 + 2 * (x u * E u v * x v)) :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hterm u v
  have hquad :
      (∑ u : ι, ∑ v : ι, ((x u) ^ 2 + (x v) ^ 2 + 2 * (x u * E u v * x v))) =
        2 * (x ⬝ᵥ ((((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) + E) *ᵥ x)) := by
    have hswap :
        (∑ u : ι, ∑ v : ι, (x v) ^ 2) = (Fintype.card ι : ℝ) * ∑ v : ι, (x v) ^ 2 := by
      rw [Finset.sum_comm]
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    have hleft :
        (∑ u : ι, ∑ v : ι, (x u) ^ 2) = (Fintype.card ι : ℝ) * ∑ u : ι, (x u) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    have hcross :
        (∑ u : ι, ∑ v : ι, 2 * (x u * E u v * x v)) = 2 * (x ⬝ᵥ (E *ᵥ x)) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    simp only [Finset.sum_add_distrib, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    rw [hleft, hswap, hcross]
    have hxx : x ⬝ᵥ x = ∑ u : ι, (x u) ^ 2 := by
      simp [dotProduct, sq]
    rw [hxx]
    ring
  linarith

private lemma abs_skewPairVec_le_one {n : ℕ} (ij : StrictPairIdx n) (q : Fin n × Fin n) :
    |skewPairVec ij q| ≤ 1 := by
  simp only [skewPairVec_apply]
  split_ifs <;> norm_num

private lemma infinite_of_posDef_add_perturbation {ι : Type*} [Finite ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (E : Matrix ι ι ℝ) (hPD : M.PosDef) (hE_symm : E.IsSymm)
    (hE_bound : ∀ u v : ι, |E u v| ≤ 1) {u₀ v₀ : ι} (hE_entry : E u₀ v₀ = 1)
    {S : Set (Matrix ι ι ℝ)} (hmem : ∀ t : ℝ, (M + t • E).PosSemidef → M + t • E ∈ S) :
    S.Infinite := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨c, hc_pos, hsub_psd⟩ := exists_pos_posSemidef_sub_smul_one hPD
  have hE_psd : (((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) + E).PosSemidef :=
    posSemidef_card_smul_one_add_of_abs_le_one hE_symm hE_bound
  let N : ℝ := Fintype.card ι
  have hN_nonneg : 0 ≤ N := Nat.cast_nonneg _
  let t : ℕ → ℝ := fun k ↦ c / ((N + 1) * ((k : ℝ) + 1))
  refine Set.infinite_of_injective_forall_mem (f := fun k ↦ M + t k • E) ?_ ?_
  · intro k₁ k₂ hk
    have hentry := congr_fun (congr_fun hk u₀) v₀
    simp only [Matrix.add_apply, Matrix.smul_apply, hE_entry, smul_eq_mul, mul_one,
      add_right_inj] at hentry
    have hN1 : (N + 1 : ℝ) ≠ 0 := by linarith
    have ha : (N + 1) * ((k₁ : ℝ) + 1) ≠ 0 := by positivity
    have hb : (N + 1) * ((k₂ : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [t] at hentry
    rw [div_eq_div_iff ha hb] at hentry
    have hinv : (N + 1) * ((k₁ : ℝ) + 1) = (N + 1) * ((k₂ : ℝ) + 1) :=
      mul_left_cancel₀ hc_pos.ne' hentry.symm
    have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by
      have := mul_left_cancel₀ hN1 hinv
      linarith
    exact Nat.cast_injective hcast
  · intro k
    have htk_pos : 0 < t k := by dsimp [t]; positivity
    have htk_le : t k * N ≤ c := by
      dsimp [t]
      have hdenom : 0 < (N + 1) * ((k : ℝ) + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hNle : N ≤ (N + 1) * ((k : ℝ) + 1) := by nlinarith
      nlinarith
    apply hmem (t k)
    have hsplit :
        M + t k • E = (M - c • 1) + (c - t k * N) • (1 : Matrix ι ι ℝ) +
          t k • (N • (1 : Matrix ι ι ℝ) + E) := by
      ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsplit]
    exact (hsub_psd.add (PosSemidef.one.smul (sub_nonneg.mpr htk_le))).add
      (hE_psd.smul htk_pos.le)

/-- **Proposition 2(i), infinitude of `S*(tildeSigmaA')` when `n ≥ 2` and `SigmaA.PosDef`**. -/
theorem prop2_i_infinite_equivClassA_of_posDef {n : ℕ} (hn : 2 ≤ n)
    {SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hPD : SigmaA.PosDef) :
    (equivClassA (tildeSigmaA' (blockReshapeG SigmaA))).Infinite := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let p₀ : StrictPairIdx n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  let δ₀ : StrictPairIdx n → StrictPairIdx n → ℝ :=
    fun ij kl ↦ if ij = p₀ ∧ kl = p₀ then 1 else 0
  let E₀ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := blockReshapeF (E_alpha δ₀)
  refine infinite_of_posDef_add_perturbation E₀ hPD ?_ ?_
    (u₀ := (p₀.1.1, p₀.1.1)) (v₀ := (p₀.1.2, p₀.1.2)) ?_ ?_
  · simpa [E₀, SigmaA_of_alpha_def, Q1_mul_mul_Q1_transpose_mul_Dn_apply] using
      isSymm_SigmaA_of_alpha (0 : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ) δ₀
  · intro u v
    have hEq : E₀ u v = skewPairVec p₀ (u.2, v.2) * skewPairVec p₀ (u.1, v.1) := by
      simp only [E₀, blockReshapeF_apply, E_alpha_def, δ₀, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, outerMat_apply]
      rw [Finset.sum_eq_single p₀]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hEq, abs_mul]
    nlinarith [abs_skewPairVec_le_one p₀ (u.2, v.2), abs_skewPairVec_le_one p₀ (u.1, v.1),
      abs_nonneg (skewPairVec p₀ (u.2, v.2)), abs_nonneg (skewPairVec p₀ (u.1, v.1))]
  · change E_alpha δ₀ p₀.1 p₀.1 = 1
    rw [E_alpha_of_lt_of_lt δ₀ p₀.2 p₀.2]
    simp [δ₀]
  · intro t hpsd
    refine ⟨alphaStar SigmaA + t • δ₀, ?_, hpsd⟩
    dsimp only [E₀]
    rw [SigmaA_of_alpha_def, E_alpha_add, E_alpha_smul, ← add_assoc, blockReshapeF_add,
      blockReshapeF_smul, ← SigmaA_of_alpha_def, SigmaA_of_alpha_alphaStar hPD.1.isSymm]

/-- **Proposition 2(i), infinitude of `S*(tildeSigmaB')` when `n ≥ 2`, `m ≥ 2`, and
`SigmaB.PosDef`**. -/
theorem prop2_i_infinite_equivClassB_of_posDef {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {SigmaB : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} (hPD : SigmaB.PosDef) :
    (equivClassB (tildeSigmaB' (blockReshapeG SigmaB))).Infinite := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let p₀ : StrictPairIdx n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  let q₀ : StrictPairIdx m := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  let δ₀ : StrictPairIdx n → StrictPairIdx m → ℝ :=
    fun ij pq ↦ if ij = p₀ ∧ pq = q₀ then 1 else 0
  let E₀ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ := blockReshapeF (E_beta δ₀)
  refine infinite_of_posDef_add_perturbation E₀ hPD ?_ ?_
    (u₀ := (q₀.1.1, p₀.1.1)) (v₀ := (q₀.1.2, p₀.1.2)) ?_ ?_
  · simpa [E₀, SigmaB_of_beta_def, Q2_def, Dm_def, Q1_mul_mul_Q1_transpose_mul_Dn_apply] using
      isSymm_SigmaB_of_beta (0 : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) δ₀
  · intro u v
    have hEq : E₀ u v = skewPairVec p₀ (u.2, v.2) * skewPairVec q₀ (u.1, v.1) := by
      simp only [E₀, blockReshapeF_apply, E_beta_def, δ₀, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, outerMat_apply]
      rw [Finset.sum_eq_single p₀]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hEq, abs_mul]
    nlinarith [abs_skewPairVec_le_one p₀ (u.2, v.2), abs_skewPairVec_le_one q₀ (u.1, v.1),
      abs_nonneg (skewPairVec p₀ (u.2, v.2)), abs_nonneg (skewPairVec q₀ (u.1, v.1))]
  · change E_beta δ₀ p₀.1 q₀.1 = 1
    rw [E_beta_of_lt_of_lt δ₀ p₀.2 q₀.2]
    simp [δ₀]
  · intro t hpsd
    refine ⟨betaStar SigmaB + t • δ₀, ?_, hpsd⟩
    dsimp only [E₀]
    rw [SigmaB_of_beta_def, E_beta_add, E_beta_smul, ← add_assoc, blockReshapeF_add,
      blockReshapeF_smul, ← SigmaB_of_beta_def, SigmaB_of_beta_betaStar hPD.1.isSymm]

/-- **Proposition 2(i), infinitude of the joint equivalence class `S*_Sigma`** (`line 439`):
assuming `SigmaA.PosSemidef` and `SigmaB.PosSemidef`, if either `2 ≤ n ∧ SigmaA.PosDef` or
`2 ≤ n ∧ 2 ≤ m ∧ SigmaB.PosDef` (where `2 ≤ n` follows from `2 ≤ m` under the paper's standing
assumption `m ≤ n` at `line 188`), then `equivClassSigma` is infinite. -/
theorem prop2_i_infinite_equivClassSigma_of_posDef {n m : ℕ}
    {SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {SigmaB : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ}
    (hA : SigmaA.PosSemidef) (hB : SigmaB.PosSemidef)
    (hcond : (2 ≤ n ∧ SigmaA.PosDef) ∨ (2 ≤ n ∧ 2 ≤ m ∧ SigmaB.PosDef)) :
    (equivClassSigma (tildeSigmaA' (blockReshapeG SigmaA))
      (tildeSigmaB' (blockReshapeG SigmaB))).Infinite := by
  rcases hcond with ⟨hn, hAPD⟩ | ⟨hn, hm, hBPD⟩
  · exact (prop2_i_infinite_equivClassA_of_posDef hn hAPD).prod_left
      ⟨SigmaB, mem_equivClassB_self hB⟩
  · exact (prop2_i_infinite_equivClassB_of_posDef hn hm hBPD).prod_right
      ⟨SigmaA, mem_equivClassA_self hA⟩

/-- Affine linear-constraint hyperplane `T_A` from Proposition 2(ii) (`lines 441–444`):
`γ_{ij,kl} S_{(k,i),(l,j)} + δ_{ij,kl} S_{(l,i),(k,j)} = τ_{ij,kl}` for all `i < j`, `k < l`. -/
def T_A {n : ℕ} (γ δ τ : StrictPairIdx n → StrictPairIdx n → ℝ) :
    Set (Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :=
  { S | ∀ ij kl : StrictPairIdx n,
      γ ij kl * S (kl.1.1, ij.1.1) (kl.1.2, ij.1.2) +
        δ ij kl * S (kl.1.2, ij.1.1) (kl.1.1, ij.1.2) = τ ij kl }

/-- Closed-form parameter `α` uniquely solving `SigmaA_of_alpha tildeSA α ∈ T_A` when
`γ ij kl ≠ δ ij kl`. -/
noncomputable def uniqueAlphaForTA {n : ℕ}
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (γ δ τ : StrictPairIdx n → StrictPairIdx n → ℝ) :
    StrictPairIdx n → StrictPairIdx n → ℝ :=
  fun ij kl ↦
    (τ ij kl - (γ ij kl + δ ij kl) * (tildeSA ⟨ij.1, ij.2.le⟩ ⟨kl.1, kl.2.le⟩ * (1 / 2))) /
      (γ ij kl - δ ij kl)

theorem SigmaA_of_alpha_apply_strictPairs {n : ℕ}
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (α : StrictPairIdx n → StrictPairIdx n → ℝ)
    (ij kl : StrictPairIdx n) :
    SigmaA_of_alpha tildeSA α (kl.1.1, ij.1.1) (kl.1.2, ij.1.2) =
      tildeSA ⟨ij.1, ij.2.le⟩ ⟨kl.1, kl.2.le⟩ * (1 / 2) + α ij kl ∧
    SigmaA_of_alpha tildeSA α (kl.1.2, ij.1.1) (kl.1.1, ij.1.2) =
      tildeSA ⟨ij.1, ij.2.le⟩ ⟨kl.1, kl.2.le⟩ * (1 / 2) - α ij kl := by
  rcases ij with ⟨⟨i, j⟩, hij⟩
  rcases kl with ⟨⟨k, l⟩, hkl⟩
  refine ⟨?_, ?_⟩
  · simp [SigmaA_of_alpha_def, blockReshapeF_apply, Q1_mul_mul_Q1_transpose_mul_Dn_apply,
      symmPair_of_le hij.le, symmPair_of_le hkl.le, hkl.ne, E_alpha_of_lt_of_lt _ hij hkl]
  · have hswap : (l, k) = (k, l).swap := rfl
    simp only [SigmaA_of_alpha_def, blockReshapeF_apply, Matrix.add_apply,
      Q1_mul_mul_Q1_transpose_mul_Dn_apply, symmPair_of_le hij.le, symmPair_of_gt hkl,
      hkl.ne', ↓reduceIte]
    rw [hswap, E_alpha_swap_right, E_alpha_of_lt_of_lt _ hij hkl, sub_eq_add_neg]

/-- Injectivity of `α ↦ SigmaA_of_alpha tildeSA α`. -/
theorem SigmaA_of_alpha_injective {n : ℕ}
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ) :
    Function.Injective (SigmaA_of_alpha tildeSA) := by
  intro α₁ α₂ h
  ext ij kl
  have h1 := (SigmaA_of_alpha_apply_strictPairs tildeSA α₁ ij kl).1
  have h2 := (SigmaA_of_alpha_apply_strictPairs tildeSA α₂ ij kl).1
  rw [h] at h1
  linarith

/-- Under `∀ ij kl, γ ij kl ≠ δ ij kl`, `SigmaA_of_alpha tildeSA α ∈ T_A γ δ τ` if and only if
`α = uniqueAlphaForTA tildeSA γ δ τ`. -/
theorem SigmaA_of_alpha_mem_T_A_iff {n : ℕ}
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (γ δ τ : StrictPairIdx n → StrictPairIdx n → ℝ)
    (hγδ : ∀ ij kl, γ ij kl ≠ δ ij kl)
    (α : StrictPairIdx n → StrictPairIdx n → ℝ) :
    SigmaA_of_alpha tildeSA α ∈ T_A γ δ τ ↔ α = uniqueAlphaForTA tildeSA γ δ τ := by
  change (∀ ij kl, _) ↔ α = uniqueAlphaForTA tildeSA γ δ τ
  rw [funext_iff]
  simp only [funext_iff]
  refine forall_congr' fun ij ↦ forall_congr' fun kl ↦ ?_
  obtain ⟨h1, h2⟩ := SigmaA_of_alpha_apply_strictPairs tildeSA α ij kl
  rw [h1, h2, uniqueAlphaForTA]
  have hne : γ ij kl - δ ij kl ≠ 0 := sub_ne_zero.mpr (hγδ ij kl)
  constructor
  · intro h
    rw [eq_div_iff hne]
    linarith
  · intro h
    have h' := (eq_div_iff hne).mp h
    linarith

/-- **Proposition 2(ii), repaired unconstrained affine uniqueness**: under
`∀ ij kl, γ ij kl ≠ δ ij kl`, there is a unique matrix in the unconstrained affine family
`{ SigmaA_of_alpha tildeSA α | α }` lying in `T_A γ δ τ`. -/
theorem prop2_ii_unique_affine_intersection {n : ℕ}
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (γ δ τ : StrictPairIdx n → StrictPairIdx n → ℝ)
    (hγδ : ∀ ij kl, γ ij kl ≠ δ ij kl) :
    ∃! S, (∃ α, S = SigmaA_of_alpha tildeSA α) ∧ S ∈ T_A γ δ τ := by
  refine ⟨SigmaA_of_alpha tildeSA (uniqueAlphaForTA tildeSA γ δ τ),
    ⟨⟨_, rfl⟩, (SigmaA_of_alpha_mem_T_A_iff tildeSA γ δ τ hγδ _).mpr rfl⟩, ?_⟩
  rintro S ⟨⟨α, rfl⟩, hTA⟩
  rw [(SigmaA_of_alpha_mem_T_A_iff tildeSA γ δ τ hγδ α).mp hTA]

/-- **Proposition 2(ii), at-most-one-element property of `S*(tildeSigmaA') ∩ T_A`**:
under `∀ ij kl, γ ij kl ≠ δ ij kl`, `equivClassA tildeSA ∩ T_A γ δ τ` is a subsingleton. -/
theorem prop2_ii_subsingleton_equivClassA_inter {n : ℕ}
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (γ δ τ : StrictPairIdx n → StrictPairIdx n → ℝ)
    (hγδ : ∀ ij kl, γ ij kl ≠ δ ij kl) :
    (equivClassA tildeSA ∩ T_A γ δ τ).Subsingleton := by
  rintro S₁ ⟨⟨α₁, rfl, -⟩, hT₁⟩ S₂ ⟨⟨α₂, rfl, -⟩, hT₂⟩
  rw [(SigmaA_of_alpha_mem_T_A_iff tildeSA γ δ τ hγδ α₁).mp hT₁,
    (SigmaA_of_alpha_mem_T_A_iff tildeSA γ δ τ hγδ α₂).mp hT₂]

/-- **Proposition 2(ii), sharp necessary and sufficient condition for unique existence in
`S*(tildeSigmaA') ∩ T_A`**: under `∀ ij kl, γ ij kl ≠ δ ij kl`, `equivClassA tildeSA ∩ T_A γ δ τ`
has a unique element if and only if the unique affine solution is positive semidefinite. -/
theorem prop2_ii_existsUnique_equivClassA_inter_iff {n : ℕ}
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (γ δ τ : StrictPairIdx n → StrictPairIdx n → ℝ)
    (hγδ : ∀ ij kl, γ ij kl ≠ δ ij kl) :
    (∃! S, S ∈ equivClassA tildeSA ∩ T_A γ δ τ) ↔
      (SigmaA_of_alpha tildeSA (uniqueAlphaForTA tildeSA γ δ τ)).PosSemidef := by
  constructor
  · rintro ⟨S, ⟨⟨α, rfl, hPSD⟩, hTA⟩, -⟩
    rwa [(SigmaA_of_alpha_mem_T_A_iff tildeSA γ δ τ hγδ α).mp hTA] at hPSD
  · intro hPSD
    refine ⟨SigmaA_of_alpha tildeSA (uniqueAlphaForTA tildeSA γ δ τ),
      ⟨⟨_, rfl, hPSD⟩, (SigmaA_of_alpha_mem_T_A_iff tildeSA γ δ τ hγδ _).mpr rfl⟩, ?_⟩
    rintro S ⟨⟨α, rfl, -⟩, hTA⟩
    rw [(SigmaA_of_alpha_mem_T_A_iff tildeSA γ δ τ hγδ α).mp hTA]

/-- Affine linear-constraint hyperplane `T_B` from Proposition 2(ii) (`line 444`), the counterpart
of `T_A` adapted to the dimension `nm × nm` of `SigmaB`:
`γ_{ij,pq} S_{(p,i),(q,j)} + δ_{ij,pq} S_{(q,i),(p,j)} = τ_{ij,pq}` for all `i < j`, `p < q`. -/
def T_B {n m : ℕ} (γ δ τ : StrictPairIdx n → StrictPairIdx m → ℝ) :
    Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :=
  { S | ∀ (ij : StrictPairIdx n) (pq : StrictPairIdx m),
      γ ij pq * S (pq.1.1, ij.1.1) (pq.1.2, ij.1.2) +
        δ ij pq * S (pq.1.2, ij.1.1) (pq.1.1, ij.1.2) = τ ij pq }

/-- Closed-form parameter `β` uniquely solving `SigmaB_of_beta tildeSB β ∈ T_B` when
`γ ij pq ≠ δ ij pq`. -/
noncomputable def uniqueBetaForTB {n m : ℕ}
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (γ δ τ : StrictPairIdx n → StrictPairIdx m → ℝ) :
    StrictPairIdx n → StrictPairIdx m → ℝ :=
  fun ij pq ↦
    (τ ij pq - (γ ij pq + δ ij pq) * (tildeSB ⟨ij.1, ij.2.le⟩ ⟨pq.1, pq.2.le⟩ * (1 / 2))) /
      (γ ij pq - δ ij pq)

theorem SigmaB_of_beta_apply_strictPairs {n m : ℕ}
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (β : StrictPairIdx n → StrictPairIdx m → ℝ)
    (ij : StrictPairIdx n) (pq : StrictPairIdx m) :
    SigmaB_of_beta tildeSB β (pq.1.1, ij.1.1) (pq.1.2, ij.1.2) =
      tildeSB ⟨ij.1, ij.2.le⟩ ⟨pq.1, pq.2.le⟩ * (1 / 2) + β ij pq ∧
    SigmaB_of_beta tildeSB β (pq.1.2, ij.1.1) (pq.1.1, ij.1.2) =
      tildeSB ⟨ij.1, ij.2.le⟩ ⟨pq.1, pq.2.le⟩ * (1 / 2) - β ij pq := by
  rcases ij with ⟨⟨i, j⟩, hij⟩
  rcases pq with ⟨⟨p, q⟩, hpq⟩
  refine ⟨?_, ?_⟩
  · simp [SigmaB_of_beta_def, blockReshapeF_apply, Q2_def, Dm_def,
      Q1_mul_mul_Q1_transpose_mul_Dn_apply, symmPair_of_le hij.le, symmPair_of_le hpq.le,
      hpq.ne, E_beta_of_lt_of_lt _ hij hpq]
  · have hswap : (q, p) = (p, q).swap := rfl
    simp only [SigmaB_of_beta_def, blockReshapeF_apply, Matrix.add_apply, Q2_def, Dm_def,
      Q1_mul_mul_Q1_transpose_mul_Dn_apply, symmPair_of_le hij.le, symmPair_of_gt hpq,
      hpq.ne', ↓reduceIte]
    rw [hswap, E_beta_swap_right, E_beta_of_lt_of_lt _ hij hpq, sub_eq_add_neg]

/-- Injectivity of `β ↦ SigmaB_of_beta tildeSB β`. -/
theorem SigmaB_of_beta_injective {n m : ℕ}
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) :
    Function.Injective (SigmaB_of_beta tildeSB) := by
  intro β₁ β₂ h
  ext ij pq
  have h1 := (SigmaB_of_beta_apply_strictPairs tildeSB β₁ ij pq).1
  have h2 := (SigmaB_of_beta_apply_strictPairs tildeSB β₂ ij pq).1
  rw [h] at h1
  linarith

/-- Under `∀ ij pq, γ ij pq ≠ δ ij pq`, `SigmaB_of_beta tildeSB β ∈ T_B γ δ τ` if and only if
`β = uniqueBetaForTB tildeSB γ δ τ`. -/
theorem SigmaB_of_beta_mem_T_B_iff {n m : ℕ}
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (γ δ τ : StrictPairIdx n → StrictPairIdx m → ℝ)
    (hγδ : ∀ ij pq, γ ij pq ≠ δ ij pq)
    (β : StrictPairIdx n → StrictPairIdx m → ℝ) :
    SigmaB_of_beta tildeSB β ∈ T_B γ δ τ ↔ β = uniqueBetaForTB tildeSB γ δ τ := by
  change (∀ ij pq, _) ↔ β = uniqueBetaForTB tildeSB γ δ τ
  rw [funext_iff]
  simp only [funext_iff]
  refine forall_congr' fun ij ↦ forall_congr' fun pq ↦ ?_
  obtain ⟨h1, h2⟩ := SigmaB_of_beta_apply_strictPairs tildeSB β ij pq
  rw [h1, h2, uniqueBetaForTB]
  have hne : γ ij pq - δ ij pq ≠ 0 := sub_ne_zero.mpr (hγδ ij pq)
  constructor
  · intro h
    rw [eq_div_iff hne]
    linarith
  · intro h
    have h' := (eq_div_iff hne).mp h
    linarith

/-- **Proposition 2(ii), repaired unconstrained affine uniqueness for `SigmaB`** (`line 444`):
under `∀ ij pq, γ ij pq ≠ δ ij pq`, there is a unique matrix in the unconstrained affine family
`{ SigmaB_of_beta tildeSB β | β }` lying in `T_B γ δ τ`. -/
theorem prop2_ii_unique_affine_intersection_B {n m : ℕ}
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (γ δ τ : StrictPairIdx n → StrictPairIdx m → ℝ)
    (hγδ : ∀ ij pq, γ ij pq ≠ δ ij pq) :
    ∃! S, (∃ β, S = SigmaB_of_beta tildeSB β) ∧ S ∈ T_B γ δ τ := by
  refine ⟨SigmaB_of_beta tildeSB (uniqueBetaForTB tildeSB γ δ τ),
    ⟨⟨_, rfl⟩, (SigmaB_of_beta_mem_T_B_iff tildeSB γ δ τ hγδ _).mpr rfl⟩, ?_⟩
  rintro S ⟨⟨β, rfl⟩, hTB⟩
  rw [(SigmaB_of_beta_mem_T_B_iff tildeSB γ δ τ hγδ β).mp hTB]

/-- **Proposition 2(ii), at-most-one-element property of `S*(tildeSigmaB') ∩ T_B`** (`line 444`):
under `∀ ij pq, γ ij pq ≠ δ ij pq`, `equivClassB tildeSB ∩ T_B γ δ τ` is a subsingleton. -/
theorem prop2_ii_subsingleton_equivClassB_inter {n m : ℕ}
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (γ δ τ : StrictPairIdx n → StrictPairIdx m → ℝ)
    (hγδ : ∀ ij pq, γ ij pq ≠ δ ij pq) :
    (equivClassB tildeSB ∩ T_B γ δ τ).Subsingleton := by
  rintro S₁ ⟨⟨β₁, rfl, -⟩, hT₁⟩ S₂ ⟨⟨β₂, rfl, -⟩, hT₂⟩
  rw [(SigmaB_of_beta_mem_T_B_iff tildeSB γ δ τ hγδ β₁).mp hT₁,
    (SigmaB_of_beta_mem_T_B_iff tildeSB γ δ τ hγδ β₂).mp hT₂]

/-- **Proposition 2(ii), sharp necessary and sufficient condition for unique existence in
`S*(tildeSigmaB') ∩ T_B`** (`line 444`): under `∀ ij pq, γ ij pq ≠ δ ij pq`,
`equivClassB tildeSB ∩ T_B γ δ τ` has a unique element if and only if the unique affine solution is
positive semidefinite. -/
theorem prop2_ii_existsUnique_equivClassB_inter_iff {n m : ℕ}
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (γ δ τ : StrictPairIdx n → StrictPairIdx m → ℝ)
    (hγδ : ∀ ij pq, γ ij pq ≠ δ ij pq) :
    (∃! S, S ∈ equivClassB tildeSB ∩ T_B γ δ τ) ↔
      (SigmaB_of_beta tildeSB (uniqueBetaForTB tildeSB γ δ τ)).PosSemidef := by
  constructor
  · rintro ⟨S, ⟨⟨β, rfl, hPSD⟩, hTB⟩, -⟩
    rwa [(SigmaB_of_beta_mem_T_B_iff tildeSB γ δ τ hγδ β).mp hTB] at hPSD
  · intro hPSD
    refine ⟨SigmaB_of_beta tildeSB (uniqueBetaForTB tildeSB γ δ τ),
      ⟨⟨_, rfl, hPSD⟩, (SigmaB_of_beta_mem_T_B_iff tildeSB γ δ τ hγδ _).mpr rfl⟩, ?_⟩
    rintro S ⟨⟨β, rfl, -⟩, hTB⟩
    rw [(SigmaB_of_beta_mem_T_B_iff tildeSB γ δ τ hγδ β).mp hTB]

/-- **Erratum counterexample to Proposition 2(ii) (`prop2_ii_erratum_counterexample`)**:
on `n = 2` with `SigmaA = 1` (`SigmaA.PosDef`, so `equivClassA tildeSA` is infinite by
Proposition 2(i)), and `γ = 1`, `δ = 0`, `τ = 2` (satisfying `∀ ij kl, γ ij kl ≠ δ ij kl`),
the unique affine solution `SigmaA_of_alpha tildeSA (uniqueAlphaForTA tildeSA γ δ τ)` fails to be
positive semidefinite, and consequently `equivClassA tildeSA ∩ T_A γ δ τ = ∅`. -/
theorem prop2_ii_erratum_counterexample :
    let SigmaA : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let tildeSA := tildeSigmaA' (blockReshapeG SigmaA)
    let γ : StrictPairIdx 2 → StrictPairIdx 2 → ℝ := fun _ _ ↦ 1
    let δ : StrictPairIdx 2 → StrictPairIdx 2 → ℝ := fun _ _ ↦ 0
    let τ : StrictPairIdx 2 → StrictPairIdx 2 → ℝ := fun _ _ ↦ 2
    SigmaA.PosDef ∧
      (equivClassA tildeSA).Infinite ∧
      (∀ ij kl, γ ij kl ≠ δ ij kl) ∧
      ¬ (SigmaA_of_alpha tildeSA (uniqueAlphaForTA tildeSA γ δ τ)).PosSemidef ∧
      equivClassA tildeSA ∩ T_A γ δ τ = ∅ := by
  dsimp only
  let I4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
  let tildeI : Matrix (LowerTriIdx 2) (LowerTriIdx 2) ℝ := tildeSigmaA' (blockReshapeG I4)
  have hPD : I4.PosDef := PosDef.one
  have hInf : (equivClassA tildeI).Infinite :=
    prop2_i_infinite_equivClassA_of_posDef (by decide) hPD
  have hγδ : ∀ ij kl : StrictPairIdx 2, (1 : ℝ) ≠ (0 : ℝ) := fun _ _ ↦ one_ne_zero
  have htilde_01 : tildeI ⟨sp2_01.1, sp2_01.2.le⟩ ⟨sp2_01.1, sp2_01.2.le⟩ = 0 := by
    have h01 : (0 : Fin 2) < 1 := by decide
    change tildeSigmaA' (blockReshapeG I4) ⟨(0, 1), h01.le⟩ ⟨(0, 1), h01.le⟩ = 0
    rw [tildeSigmaA'_offDiag_offDiag _ h01 h01]
    simp [I4]
  have hα_val :
      uniqueAlphaForTA tildeI (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 2) = fun _ _ ↦ (2 : ℝ) := by
    ext ij kl
    rw [strictPairIdx_two_eq ij, strictPairIdx_two_eq kl, uniqueAlphaForTA, htilde_01]
    norm_num
  have hαStar_zero : alphaStar I4 = 0 := by
    ext ij kl
    rw [strictPairIdx_two_eq ij, strictPairIdx_two_eq kl, alphaStar_apply]
    have h1 : I4 (0, 0) (1, 1) = 0 := by simp [I4]
    have h2 : I4 (1, 0) (0, 1) = 0 := by simp [I4]
    change (I4 (0, 0) (1, 1) - I4 (1, 0) (0, 1)) / 2 = 0
    rw [h1, h2]
    norm_num
  have hnot_psd :
      ¬ (SigmaA_of_alpha tildeI
          (uniqueAlphaForTA tildeI (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 2))).PosSemidef := by
    rw [hα_val]
    intro hpsd
    let v : Fin 2 × Fin 2 → ℝ :=
      fun q ↦ if q = (0, 0) then 1 else if q = (1, 1) then -1 else 0
    have hv_nonneg := hpsd.dotProduct_mulVec_nonneg v
    have hS_eq :
        SigmaA_of_alpha tildeI (fun _ _ ↦ (2 : ℝ)) =
          I4 + blockReshapeF (E_alpha (fun _ _ ↦ (2 : ℝ))) := by
      have hshift :
          (fun _ _ : StrictPairIdx 2 ↦ (2 : ℝ)) = alphaStar I4 + fun _ _ ↦ (2 : ℝ) := by
        rw [hαStar_zero, zero_add]
      conv_lhs => rw [hshift]
      rw [SigmaA_of_alpha_def, E_alpha_add, ← add_assoc, blockReshapeF_add, ← SigmaA_of_alpha_def,
        SigmaA_of_alpha_alphaStar (isSymm_one : I4.IsSymm)]
    rw [hS_eq, star_trivial, add_mulVec, one_mulVec, dotProduct_add] at hv_nonneg
    have hv_norm : v ⬝ᵥ v = 2 := by
      simp [v, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    have hv_E : v ⬝ᵥ (blockReshapeF (E_alpha (fun _ _ ↦ (2 : ℝ))) *ᵥ v) = -4 := by
      have h01 : (0 : Fin 2) < 1 := by decide
      have hE0011 : E_alpha (fun _ _ : StrictPairIdx 2 ↦ (2 : ℝ)) (0, 1) (0, 1) = 2 :=
        E_alpha_of_lt_of_lt _ h01 h01
      have hE1100 : E_alpha (fun _ _ : StrictPairIdx 2 ↦ (2 : ℝ)) (1, 0) (1, 0) = 2 := by
        change E_alpha (fun _ _ : StrictPairIdx 2 ↦ (2 : ℝ)) ((0 : Fin 2), (1 : Fin 2)).swap
          ((0 : Fin 2), (1 : Fin 2)).swap = 2
        rw [E_alpha_swap_both, hE0011]
      simp [v, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        blockReshapeF_apply, E_alpha_diag_left, hE0011, hE1100]
      norm_num
    linarith
  have hempty : equivClassA tildeI ∩ T_A (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 2) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro S ⟨⟨α, rfl, hPSD⟩, hTA⟩
    have hα := (SigmaA_of_alpha_mem_T_A_iff tildeI _ _ _ hγδ α).mp hTA
    subst hα
    exact hnot_psd hPSD
  exact ⟨hPD, hInf, hγδ, hnot_psd, hempty⟩

/-- **Proposition 2(ii), universal refutation (`prop2_ii_disproof`)**: the universal claim of
Proposition 2(ii) (`arxiv.tex`, line 440) — that whenever `equivClassA tildeSA` is infinite and
`∀ ij kl, γ ij kl ≠ δ ij kl`, the intersection `equivClassA tildeSA ∩ T_A γ δ τ` has a unique
element — is false, as witnessed by `prop2_ii_erratum_counterexample`. -/
theorem prop2_ii_disproof :
    ¬ (∀ (n : ℕ) (SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ),
      SigmaA.PosSemidef →
      let tildeSA := tildeSigmaA' (blockReshapeG SigmaA)
      ∀ (γ δ τ : StrictPairIdx n → StrictPairIdx n → ℝ),
        (equivClassA tildeSA).Infinite →
        (∀ ij kl, γ ij kl ≠ δ ij kl) →
        ∃! S, S ∈ equivClassA tildeSA ∩ T_A γ δ τ) := by
  intro h
  obtain ⟨hPD, hInf, hγδ, -, hempty⟩ := prop2_ii_erratum_counterexample
  obtain ⟨S, hS, -⟩ :=
    h 2 1 hPD.posSemidef (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 2) hInf hγδ
  rw [hempty] at hS
  exact hS

end Papers.arxiv_2106_16078
