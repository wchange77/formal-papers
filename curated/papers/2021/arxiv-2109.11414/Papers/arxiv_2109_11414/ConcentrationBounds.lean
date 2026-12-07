module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengying Zhu, Jinchi Chen, Weiguo Gao,
   "Blind super-resolution of point sources via fast iterative hard thresholding",
   arXiv:2109.11414 (v3), https://arxiv.org/abs/2109.11414. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11414.DeterministicConvergence
public import Papers.arxiv_2109_11414.HankelLift
public import Papers.arxiv_2109_11414.LocalRIP
public import Papers.arxiv_2109_11414.MatrixBernstein

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spectral Initialization and Stochastic Convergence Bounds for Vectorized Hankel Lift

This module formalizes the spectral initialization concentration bound (`spectral_init_prob_bound`)
and the main stochastic linear convergence theorem (`vhlFiht_stochastic_convergence`) for blind
super-resolution via vectorized Hankel lift in `arXiv:2109.11414v3`, and re-exports the complex
Matrix Bernstein inequalities, standing statistical assumptions (`MatrixBernstein`), and
tangent-space local restricted isometry bound (`LocalRIP`):

1. **Spectral initialization concentration (`spectral_init_prob_bound`)**:
   - High-probability operator-norm and Frobenius-norm error bounds for the rank-`r` spectral
     initialization $\mathbf{Z}_0 = \mathcal{T}_r(\mathcal{H}(\mathcal{A}^*(\mathbf{y})))$ via
     the complex rectangular Matrix Bernstein inequality.
2. **Main stochastic linear convergence (`vhlFiht_stochastic_convergence`)**:
   - Union-bound combination of `local_rip_prob_bound`, `spectral_init_prob_bound`, and
     `vhlFiht_deterministic_convergence`, showing that with failure probability at most
     `12 * n ^ (-2)`, VHL-FIHT converges geometrically at rate `1 / 2` in both the lifted
     and signal Frobenius norms.

## Main declarations

- `Papers.arxiv_2109_11414.spectral_init_prob_bound`
- `Papers.arxiv_2109_11414.vhlFiht_stochastic_convergence`

## Source correspondence

- `main.tex` (`arXiv:2109.11414v3`):
  - Section 5, Lemma 5.2: `spectral_init_prob_bound`.
  - Section 3, Theorem 3.1: `vhlFiht_stochastic_convergence`.

## Formalization Notes

See `README.md#formalization-notes` for the sharp initialization distance metric
`‖Z^0 - Z^♮‖_F` in Theorem 3.1.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_11414

/-! ### 4. Spectral Initialization Concentration Bound -/

section SpectralInit

private lemma continuous_matrix_entry {m n R : Type*} [TopologicalSpace R] (i : m) (j : n) :
    Continuous (fun A : Matrix m n R ↦ A i j) :=
  (continuous_apply j).comp (continuous_apply i : Continuous (fun A : m → n → R ↦ A i))

private lemma re_star_dotProduct_self {d : Type*} [Fintype d] (z : d → ℂ) :
    (star z ⬝ᵥ z).re = ∑ i : d, ‖z i‖ ^ 2 := by
  classical
  have hre : ∀ (s : Finset d) (f : d → ℂ), (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | @insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]
  simp only [dotProduct, hre, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma sum_col_norm_sq_blockRow_le {s n n₁ n₂ r : ℕ} {hn : n₁ + n₂ = n + 1}
    {X_true : Matrix (Fin s) (Fin n) ℂ} {μ₁ : ℝ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁) (p : Fin n₁) :
    ∑ q : Fin n₂, ∑ ℓ : Fin s, ‖X_true ℓ (hankelIndex n n₁ n₂ hn p q)‖ ^ 2 ≤
      (μ₁ * (r : ℝ) / (n : ℝ)) * ‖hankelLift s n n₁ n₂ hn X_true‖ ^ 2 := by
  set Z_true := hankelLift s n n₁ n₂ hn X_true
  rcases hinc with ⟨hμ₁, U, V, σ, hSVD, hU_inc, -⟩
  have hZ_svd : Z_true = U * (Uᴴ * Z_true) := by
    rcases hSVD with ⟨hU, -, -, -, hZ⟩
    have hZ' : Z_true = (U * Matrix.diagonal (fun k ↦ (σ k : ℂ))) * Vᴴ := hZ
    calc Z_true = U * (Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ) := by rw [hZ', Matrix.mul_assoc]
      _ = U * ((Uᴴ * U) * (Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ)) := by rw [hU, Matrix.one_mul]
      _ = U * (Uᴴ * Z_true) := by rw [hZ']; simp only [Matrix.mul_assoc]
  have hZ_eq : blockRow Z_true p = blockRow U p * (Uᴴ * Z_true) := by
    ext ℓ q
    rw [blockRow_apply]
    conv_lhs => rw [hZ_svd]
    simp [Matrix.mul_apply, blockRow_apply]
  have hfrob_block :
      Matrix.matrixFrobNorm (blockRow Z_true p) ^ 2 =
        ∑ q : Fin n₂, ∑ ℓ : Fin s, ‖X_true ℓ (hankelIndex n n₁ n₂ hn p q)‖ ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [blockRow_hankelLift]
  have hnorm_U : ‖Uᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    refine (sq_le_sq₀ (norm_nonneg U) zero_le_one).mp ?_
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hSVD.1, one_pow]
    exact Matrix.l2_opNorm_one_le
  have hnorm_UZ : ‖Uᴴ * Z_true‖ ≤ ‖Z_true‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right hnorm_U (norm_nonneg _))
  rw [← hfrob_block, hZ_eq]
  calc Matrix.matrixFrobNorm (blockRow U p * (Uᴴ * Z_true)) ^ 2
      ≤ (Matrix.matrixFrobNorm (blockRow U p) * ‖Uᴴ * Z_true‖) ^ 2 :=
        pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
          (Matrix.matrixFrobNorm_mul_le_mul_l2_opNorm _ _) 2
    _ = Matrix.matrixFrobNorm (blockRow U p) ^ 2 * ‖Uᴴ * Z_true‖ ^ 2 := mul_pow _ _ _
    _ ≤ (μ₁ * (r : ℝ) / (n : ℝ)) * ‖Z_true‖ ^ 2 :=
        mul_le_mul (hU_inc p) (pow_le_pow_left₀ (norm_nonneg _) hnorm_UZ 2) (sq_nonneg _)
          (by positivity)

private lemma sum_col_norm_sq_blockCol_le {s n n₁ n₂ r : ℕ} {hn : n₁ + n₂ = n + 1}
    {X_true : Matrix (Fin s) (Fin n) ℂ} {μ₁ : ℝ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁) (q : Fin n₂) :
    ∑ p : Fin n₁, ∑ ℓ : Fin s, ‖X_true ℓ (hankelIndex n n₁ n₂ hn p q)‖ ^ 2 ≤
      (μ₁ * (r : ℝ) / (n : ℝ)) * ‖hankelLift s n n₁ n₂ hn X_true‖ ^ 2 := by
  set Z_true := hankelLift s n n₁ n₂ hn X_true
  rcases hinc with ⟨hμ₁, U, V, σ, hSVD, -, hV_inc⟩
  have hZ_svd : Z_true = (Z_true * V) * Vᴴ := by
    rcases hSVD with ⟨-, hV, -, -, hZ⟩
    have hZ' : Z_true = (U * Matrix.diagonal (fun k ↦ (σ k : ℂ))) * Vᴴ := hZ
    calc Z_true = (U * Matrix.diagonal (fun k ↦ (σ k : ℂ))) * Vᴴ := hZ'
      _ = (U * Matrix.diagonal (fun k ↦ (σ k : ℂ))) * ((Vᴴ * V) * Vᴴ) := by
          rw [hV, Matrix.one_mul]
      _ = (Z_true * V) * Vᴴ := by rw [hZ']; simp only [Matrix.mul_assoc]
  have hnorm_V : ‖V‖ ≤ 1 := by
    refine (sq_le_sq₀ (norm_nonneg V) zero_le_one).mp ?_
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hSVD.2.1, one_pow]
    exact Matrix.l2_opNorm_one_le
  have hnorm_ZV : ‖Z_true * V‖ ≤ ‖Z_true‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left hnorm_V (norm_nonneg _))
  let w : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun k : Fin r ↦ star (V q k))
  let y : EuclideanSpace ℂ (Fin (s * n₁)) := (Z_true * V).toEuclideanLin w
  have hy_entry : ∀ i : Fin (s * n₁), y.ofLp i = Z_true i q := by
    intro i
    conv_rhs => rw [hZ_svd]
    simp [y, w, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  have hy_norm : ‖y‖ ^ 2 =
      ∑ p : Fin n₁, ∑ ℓ : Fin s, ‖X_true ℓ (hankelIndex n n₁ n₂ hn p q)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2,
      ← (hankelRowEquiv s n₁).sum_comp (fun i ↦ ‖y.ofLp i‖ ^ 2), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have he : y.ofLp (hankelRowEquiv s n₁ (p, ℓ)) = X_true ℓ (hankelIndex n n₁ n₂ hn p q) := by
      rw [hy_entry]
      exact blockRow_hankelLift s n n₁ n₂ hn X_true p ℓ q
    rw [he]
  have hw_norm : ‖w‖ ^ 2 = ∑ k : Fin r, ‖V q k‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [w]
  rw [← hy_norm]
  calc ‖y‖ ^ 2
      ≤ (‖Z_true * V‖ * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((Z_true * V).l2_opNorm_mulVec w) 2
    _ = ‖Z_true * V‖ ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ _
    _ ≤ ‖Z_true‖ ^ 2 * (μ₁ * (r : ℝ) / (n : ℝ)) := by
        rw [hw_norm]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_ZV 2) (hV_inc q)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    _ = (μ₁ * (r : ℝ) / (n : ℝ)) * ‖Z_true‖ ^ 2 := mul_comm _ _

private lemma sum_col_norm_sq_single_le {s n n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {hn : n₁ + n₂ = n + 1} {X_true : Matrix (Fin s) (Fin n) ℂ} {μ₁ : ℝ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁) (j : Fin n) :
    ∑ ℓ : Fin s, ‖X_true ℓ j‖ ^ 2 ≤
      ((μ₁ * (r : ℝ) / (n : ℝ)) * ‖hankelLift s n n₁ n₂ hn X_true‖) ^ 2 := by
  set Z_true := hankelLift s n n₁ n₂ hn X_true
  rcases hinc with ⟨hμ₁, U, V, σ, hSVD, hU_inc, hV_inc⟩
  have hw_pos : 0 < hankelWeight n n₁ n₂ j := one_le_hankelWeight hn hn₁ hn₂ j
  obtain ⟨⟨p, q⟩, hpq⟩ := Finset.card_pos.mp hw_pos
  have hj_eq : hankelIndex n n₁ n₂ hn p q = j := by
    ext; exact (Finset.mem_filter.mp hpq).2
  let w : Fin r → ℂ := fun k ↦ (σ k : ℂ) * star (V q k)
  have hentry : ∀ ℓ : Fin s, X_true ℓ j = ∑ k : Fin r, blockRow U p ℓ k * w k := by
    intro ℓ
    rw [← hj_eq, ← blockRow_hankelLift s n n₁ n₂ hn X_true p ℓ q, blockRow_apply]
    have hZ := hSVD.2.2.2.2
    conv_lhs => rw [hZ]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, blockRow_apply, w, mul_assoc]
  have hcs_ell : ∀ ℓ : Fin s,
      ‖X_true ℓ j‖ ^ 2 ≤
        (∑ k : Fin r, ‖blockRow U p ℓ k‖ ^ 2) * (∑ k : Fin r, ‖w k‖ ^ 2) := by
    intro ℓ
    rw [hentry ℓ]
    calc ‖∑ k : Fin r, blockRow U p ℓ k * w k‖ ^ 2
        ≤ (∑ k : Fin r, ‖blockRow U p ℓ k‖ * ‖w k‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          calc ‖∑ k : Fin r, blockRow U p ℓ k * w k‖
              ≤ ∑ k : Fin r, ‖blockRow U p ℓ k * w k‖ := norm_sum_le _ _
            _ = ∑ k : Fin r, ‖blockRow U p ℓ k‖ * ‖w k‖ :=
                Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
      _ ≤ (∑ k : Fin r, ‖blockRow U p ℓ k‖ ^ 2) * (∑ k : Fin r, ‖w k‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hw_sum : ∑ k : Fin r, ‖w k‖ ^ 2 ≤ (μ₁ * (r : ℝ) / (n : ℝ)) * ‖Z_true‖ ^ 2 := by
    have hσ_le : ∀ k : Fin r, σ k ^ 2 ≤ ‖Z_true‖ ^ 2 := by
      intro k
      have hr_pos : 0 < r := Nat.zero_lt_of_lt k.2
      rw [l2_opNorm_eq_sigma_zero_of_isCompactSVD hSVD hr_pos]
      exact pow_le_pow_left₀ (hSVD.2.2.1 k).le (hSVD.2.2.2.1 (Nat.zero_le k.1)) 2
    calc ∑ k : Fin r, ‖w k‖ ^ 2
        = ∑ k : Fin r, σ k ^ 2 * ‖V q k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSVD.2.2.1 k).le,
            norm_star, mul_pow]
      _ ≤ ∑ k : Fin r, ‖Z_true‖ ^ 2 * ‖V q k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hσ_le k) (sq_nonneg _)
      _ = ‖Z_true‖ ^ 2 * ∑ k : Fin r, ‖V q k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖Z_true‖ ^ 2 * (μ₁ * (r : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hV_inc q) (sq_nonneg _)
      _ = (μ₁ * (r : ℝ) / (n : ℝ)) * ‖Z_true‖ ^ 2 := mul_comm _ _
  calc ∑ ℓ : Fin s, ‖X_true ℓ j‖ ^ 2
      ≤ ∑ ℓ : Fin s, (∑ k : Fin r, ‖blockRow U p ℓ k‖ ^ 2) * (∑ k : Fin r, ‖w k‖ ^ 2) :=
        Finset.sum_le_sum fun ℓ _ ↦ hcs_ell ℓ
    _ = Matrix.matrixFrobNorm (blockRow U p) ^ 2 * ∑ k : Fin r, ‖w k‖ ^ 2 := by
        rw [← Finset.sum_mul, Matrix.matrixFrobNorm_sq]
    _ ≤ (μ₁ * (r : ℝ) / (n : ℝ)) * ((μ₁ * (r : ℝ) / (n : ℝ)) * ‖Z_true‖ ^ 2) :=
        mul_le_mul (hU_inc p) hw_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = ((μ₁ * (r : ℝ) / (n : ℝ)) * ‖Z_true‖) ^ 2 := by ring

private lemma star_dotProduct_conjTranspose_mul_self_colLift {s n n₁ n₂ : ℕ}
    (hn : n₁ + n₂ = n + 1) (j : Fin n) (u : Fin s → ℂ) (w : Fin n₂ → ℂ) :
    (star w ⬝ᵥ
      ((hankelLift s n n₁ n₂ hn (colMatrix j u))ᴴ *
        hankelLift s n n₁ n₂ hn (colMatrix j u)) *ᵥ w).re ≤
      (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin n₂ ↦ ∃ p : Fin n₁, p.1 + q.1 = j.1), ‖w q‖ ^ 2 := by
  let S := hankelLift s n n₁ n₂ hn (colMatrix j u)
  have hquad :
      (star w ⬝ᵥ (Sᴴ * S) *ᵥ w).re = ∑ i : Fin (s * n₁), ‖(S *ᵥ w) i‖ ^ 2 := by
    have hmul : star w ⬝ᵥ (Sᴴ * S) *ᵥ w = star (S *ᵥ w) ⬝ᵥ (S *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    rw [hmul, re_star_dotProduct_self]
  rw [hquad, ← (hankelRowEquiv s n₁).sum_comp (fun i ↦ ‖(S *ᵥ w) i‖ ^ 2), Fintype.sum_prod_type]
  have hp_bound : ∀ p : Fin n₁,
      ∑ ℓ : Fin s, ‖(S *ᵥ w) (hankelRowEquiv s n₁ (p, ℓ))‖ ^ 2 ≤
        ∑ q : Fin n₂, if p.1 + q.1 = j.1 then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ‖w q‖ ^ 2 else 0 := by
    intro p
    by_cases hp : ∃ q₀ : Fin n₂, p.1 + q₀.1 = j.1
    · obtain ⟨q₀, hq₀⟩ := hp
      have hentry : ∀ ℓ : Fin s, (S *ᵥ w) (hankelRowEquiv s n₁ (p, ℓ)) = u ℓ * w q₀ := by
        intro ℓ
        simp only [S, Matrix.mulVec, dotProduct, ← blockRow_apply, blockRow_hankelLift,
          colMatrix_apply]
        rw [Finset.sum_eq_single q₀]
        · have hidx : hankelIndex n n₁ n₂ hn p q₀ = j := Fin.ext hq₀
          simp [hidx]
        · intro q _ hq_ne
          have hidx_ne : hankelIndex n n₁ n₂ hn p q ≠ j := fun h ↦ hq_ne (Fin.ext (by
            have h1 : p.1 + q.1 = j.1 := congrArg Fin.val h; omega))
          simp [hidx_ne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsum_q :
          (∑ q : Fin n₂, if p.1 + q.1 = j.1 then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ‖w q‖ ^ 2 else 0) =
            (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ‖w q₀‖ ^ 2 := by
        rw [Finset.sum_eq_single q₀]
        · simp [hq₀]
        · intro q _ hq_ne
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hq_ne
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum_q]
      refine le_of_eq ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [hentry ℓ, norm_mul, mul_pow]
    · have hentry0 : ∀ ℓ : Fin s, (S *ᵥ w) (hankelRowEquiv s n₁ (p, ℓ)) = 0 := by
        intro ℓ
        simp only [S, Matrix.mulVec, dotProduct, ← blockRow_apply, blockRow_hankelLift,
          colMatrix_apply]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hne : hankelIndex n n₁ n₂ hn p q ≠ j := fun h ↦ hp ⟨q, congrArg Fin.val h⟩
        simp [hne]
      simp only [hentry0, norm_zero]
      norm_num
      exact Finset.sum_nonneg fun q _ ↦ by split_ifs <;> positivity
  let Qset : Finset (Fin n₂) :=
    Finset.univ.filter (fun q : Fin n₂ ↦ ∃ p : Fin n₁, p.1 + q.1 = j.1)
  have hq_sum : ∀ q : Fin n₂,
      (∑ p : Fin n₁, if p.1 + q.1 = j.1 then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ‖w q‖ ^ 2 else 0) =
        if q ∈ Qset then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ‖w q‖ ^ 2 else 0 := by
    intro q
    by_cases hq : q ∈ Qset
    · obtain ⟨p₀, hp₀⟩ := (Finset.mem_filter.mp hq).2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h), Finset.sum_eq_single p₀]
      · simp [hp₀]
      · intro p _ hp_ne
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hp_ne
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, h⟩⟩) hq
  calc ∑ p : Fin n₁, ∑ ℓ : Fin s, ‖(S *ᵥ w) (hankelRowEquiv s n₁ (p, ℓ))‖ ^ 2
      ≤ ∑ p : Fin n₁, ∑ q : Fin n₂,
          if p.1 + q.1 = j.1 then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ‖w q‖ ^ 2 else 0 :=
        Finset.sum_le_sum fun p _ ↦ hp_bound p
    _ = ∑ q : Fin n₂, ∑ p : Fin n₁,
          if p.1 + q.1 = j.1 then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ‖w q‖ ^ 2 else 0 := Finset.sum_comm
    _ = ∑ q : Fin n₂, if q ∈ Qset then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ‖w q‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun q _ ↦ hq_sum q
    _ = ∑ q ∈ Qset, (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ‖w q‖ ^ 2 := by rw [← Finset.sum_filter]; simp
    _ = (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ∑ q ∈ Qset, ‖w q‖ ^ 2 := (Finset.mul_sum _ _ _).symm

private lemma star_dotProduct_self_mul_conjTranspose_colLift {s n n₁ n₂ : ℕ}
    (hn : n₁ + n₂ = n + 1) (j : Fin n) (u : Fin s → ℂ) (y : Fin (s * n₁) → ℂ) :
    (star y ⬝ᵥ
      (hankelLift s n n₁ n₂ hn (colMatrix j u) *
        (hankelLift s n n₁ n₂ hn (colMatrix j u))ᴴ) *ᵥ y).re ≤
      (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin n₁ ↦ ∃ q : Fin n₂, p.1 + q.1 = j.1),
          ∑ ℓ : Fin s, ‖y (hankelRowEquiv s n₁ (p, ℓ))‖ ^ 2 := by
  let S := hankelLift s n n₁ n₂ hn (colMatrix j u)
  have hquad :
      (star y ⬝ᵥ (S * Sᴴ) *ᵥ y).re = ∑ q : Fin n₂, ‖(Sᴴ *ᵥ y) q‖ ^ 2 := by
    have hmul : star y ⬝ᵥ (S * Sᴴ) *ᵥ y = star (Sᴴ *ᵥ y) ⬝ᵥ (Sᴴ *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose]
    rw [hmul, re_star_dotProduct_self]
  rw [hquad]
  let blockY : Fin n₁ → ℝ := fun p ↦ ∑ ℓ : Fin s, ‖y (hankelRowEquiv s n₁ (p, ℓ))‖ ^ 2
  have hq_bound : ∀ q : Fin n₂,
      ‖(Sᴴ *ᵥ y) q‖ ^ 2 ≤
        ∑ p : Fin n₁, if p.1 + q.1 = j.1 then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * blockY p else 0 := by
    intro q
    by_cases hq : ∃ p₀ : Fin n₁, p₀.1 + q.1 = j.1
    · obtain ⟨p₀, hp₀⟩ := hq
      have hentry : (Sᴴ *ᵥ y) q =
          ∑ ℓ : Fin s, star (u ℓ) * y (hankelRowEquiv s n₁ (p₀, ℓ)) := by
        simp only [S, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          ← (hankelRowEquiv s n₁).sum_comp, Fintype.sum_prod_type, ← blockRow_apply,
          blockRow_hankelLift, colMatrix_apply]
        rw [Finset.sum_eq_single p₀]
        · have hidx : hankelIndex n n₁ n₂ hn p₀ q = j := Fin.ext hp₀
          simp [hidx]
        · intro p _ hp_ne
          have hidx_ne : hankelIndex n n₁ n₂ hn p q ≠ j := fun h ↦ hp_ne (Fin.ext (by
            have h1 : p.1 + q.1 = j.1 := congrArg Fin.val h; omega))
          simp [hidx_ne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsum_p :
          (∑ p : Fin n₁, if p.1 + q.1 = j.1 then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * blockY p else 0) =
            (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * blockY p₀ := by
        rw [Finset.sum_eq_single p₀]
        · simp [hp₀]
        · intro p _ hp_ne
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hp_ne
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum_p, hentry]
      exact cauchy_schwarz_finset_sum_sq _ u (fun ℓ ↦ y (hankelRowEquiv s n₁ (p₀, ℓ)))
    · have hentry0 : (Sᴴ *ᵥ y) q = 0 := by
        simp only [S, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          ← (hankelRowEquiv s n₁).sum_comp, Fintype.sum_prod_type, ← blockRow_apply,
          blockRow_hankelLift, colMatrix_apply]
        refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun ℓ _ ↦ ?_
        have hne : hankelIndex n n₁ n₂ hn p q ≠ j := fun h ↦ hq ⟨p, congrArg Fin.val h⟩
        simp [hne]
      simp only [hentry0, norm_zero]
      norm_num
      exact Finset.sum_nonneg fun p _ ↦ by
        split_ifs
        · exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        · exact le_rfl
  let Pset : Finset (Fin n₁) :=
    Finset.univ.filter (fun p : Fin n₁ ↦ ∃ q : Fin n₂, p.1 + q.1 = j.1)
  have hp_sum : ∀ p : Fin n₁,
      (∑ q : Fin n₂, if p.1 + q.1 = j.1 then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * blockY p else 0) =
        if p ∈ Pset then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * blockY p else 0 := by
    intro p
    by_cases hp : p ∈ Pset
    · obtain ⟨q₀, hq₀⟩ := (Finset.mem_filter.mp hp).2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), Finset.sum_eq_single q₀]
      · simp [hq₀]
      · intro q _ hq_ne
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hq_ne
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, h⟩⟩) hp
  calc ∑ q : Fin n₂, ‖(Sᴴ *ᵥ y) q‖ ^ 2
      ≤ ∑ q : Fin n₂, ∑ p : Fin n₁,
          if p.1 + q.1 = j.1 then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * blockY p else 0 :=
        Finset.sum_le_sum fun q _ ↦ hq_bound q
    _ = ∑ p : Fin n₁, ∑ q : Fin n₂,
          if p.1 + q.1 = j.1 then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * blockY p else 0 := Finset.sum_comm
    _ = ∑ p : Fin n₁, if p ∈ Pset then (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * blockY p else 0 :=
        Finset.sum_congr rfl fun p _ ↦ hp_sum p
    _ = ∑ p ∈ Pset, (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * blockY p := by rw [← Finset.sum_filter]; simp
    _ = (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ∑ p ∈ Pset, blockY p := (Finset.mul_sum _ _ _).symm

private lemma l2_opNorm_hankelLift_colMatrix_le {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (j : Fin n) (u : Fin s → ℂ) :
    ‖hankelLift s n n₁ n₂ hn (colMatrix j u)‖ ≤ Real.sqrt (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) := by
  let S := hankelLift s n n₁ n₂ hn (colMatrix j u)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hnorm_sq : ‖WithLp.toLp 2 (S *ᵥ w.ofLp)‖ ^ 2 = (star w.ofLp ⬝ᵥ (Sᴴ * S) *ᵥ w.ofLp).re := by
    have hmul : star w.ofLp ⬝ᵥ (Sᴴ * S) *ᵥ w.ofLp =
        star (S *ᵥ w.ofLp) ⬝ᵥ (S *ᵥ w.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    rw [hmul, PiLp.norm_sq_eq_of_L2, re_star_dotProduct_self]
  change ‖WithLp.toLp 2 (S *ᵥ w.ofLp)‖ ^ 2 ≤ (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ‖w‖ ^ 2
  rw [hnorm_sq]
  calc (star w.ofLp ⬝ᵥ (Sᴴ * S) *ᵥ w.ofLp).re
      ≤ (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin n₂ ↦ ∃ p : Fin n₁, p.1 + q.1 = j.1),
            ‖w.ofLp q‖ ^ 2 := star_dotProduct_conjTranspose_mul_self_colLift hn j u w.ofLp
    _ ≤ (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ∑ q : Fin n₂, ‖w.ofLp q‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ‖w‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]

private def spectralInitTerm (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X_true : Matrix (Fin s) (Fin n) ℂ) (j : Fin n) (b : EuclideanSpace ℂ (Fin s)) :
    Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
  hankelLift s n n₁ n₂ hn
    (colMatrix j ((Matrix.vecMulVec b.ofLp (star b.ofLp) - 1) *ᵥ fun ℓ ↦ X_true ℓ j))

private lemma continuous_spectralInitTerm (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X_true : Matrix (Fin s) (Fin n) ℂ) (j : Fin n) :
    Continuous (spectralInitTerm s n n₁ n₂ hn X_true j) := by
  refine continuous_pi fun i ↦ continuous_pi fun q ↦ ?_
  simp only [spectralInitTerm, hankelLift_apply, colMatrix_apply]
  split_ifs with hij
  · let xj : Fin s → ℂ := fun ℓ ↦ X_true ℓ j
    have hneg : ∀ b : EuclideanSpace ℂ (Fin s),
        ((Matrix.vecMulVec b.ofLp (star b.ofLp) - 1) *ᵥ xj)
          ((hankelRowEquiv s n₁).symm i).2 =
          -((1 - Matrix.vecMulVec b.ofLp (star b.ofLp)) *ᵥ xj)
            ((hankelRowEquiv s n₁).symm i).2 := by
      intro b
      rw [← neg_sub (1 : Matrix (Fin s) (Fin s) ℂ), Matrix.neg_mulVec, Pi.neg_apply]
    change Continuous (fun b : EuclideanSpace ℂ (Fin s) ↦
      ((Matrix.vecMulVec b.ofLp (star b.ofLp) - 1) *ᵥ xj) ((hankelRowEquiv s n₁).symm i).2)
    simp_rw [hneg]
    exact ((continuous_apply _).comp (continuous_one_sub_vecMulVec_mulVec xj)).neg
  · exact continuous_const

private lemma spectral_init_W_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n n₁ n₂ : ℕ} {hn : n₁ + n₂ = n + 1}
    {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)} {μ₀ M : ℝ}
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    (X_true : Matrix (Fin s) (Fin n) ℂ)
    (hW_meas : ∀ j, AEMeasurable (fun ω ↦ spectralInitTerm s n n₁ n₂ hn X_true j (B j ω)) μ)
    (hW_bdd : ∀ j, ∀ᵐ ω ∂μ, ‖spectralInitTerm s n n₁ n₂ hn X_true j (B j ω)‖ ≤ M)
    (j : Fin n) :
    ∫ ω, spectralInitTerm s n n₁ n₂ hn X_true j (B j ω) ∂μ = 0 := by
  let xj : Fin s → ℂ := fun ℓ ↦ X_true ℓ j
  have hint_vec := integrable_vecMulVec_of_isIsotropicBoundedSensing hB j
  have hW_int : Integrable (fun ω ↦ spectralInitTerm s n n₁ n₂ hn X_true j (B j ω)) μ :=
    Integrable.of_bound (hW_meas j).aestronglyMeasurable M (hW_bdd j)
  let linCLM : Matrix (Fin s) (Fin s) ℂ →L[ℝ] Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
    { toFun := fun Q ↦ hankelLift s n n₁ n₂ hn (colMatrix j (Q *ᵥ xj))
      map_add' := fun Q₁ Q₂ ↦ by rw [Matrix.add_mulVec, colMatrix_add, hankelLift_add]
      map_smul' := fun r Q ↦ by
        have hsm : (r • Q) *ᵥ xj = (r : ℂ) • (Q *ᵥ xj) := by
          ext ℓ; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        rw [hsm, colMatrix_smul, hankelLift_smul]
        rfl
      cont := by
        refine continuous_pi fun i ↦ continuous_pi fun q ↦ ?_
        simp only [hankelLift_apply, colMatrix_apply]
        split_ifs with hij
        · simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun ℓ' _ ↦
            (continuous_matrix_entry (R := ℂ) _ ℓ').mul continuous_const
        · exact continuous_const }
  have hint_sub : Integrable (fun ω ↦
      Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) - (1 : Matrix (Fin s) (Fin s) ℂ)) μ :=
    hint_vec.sub (integrable_const _)
  change ∫ ω, linCLM (Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) - 1) ∂μ = 0
  rw [linCLM.integral_comp_comm hint_sub, integral_sub hint_vec (integrable_const _),
    integral_const, probReal_univ, one_smul, hB.2.2.2.1 j, sub_self, map_zero]

private lemma spectral_init_W_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s n n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {hn : n₁ + n₂ = n + 1} {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)} {μ₀ μ₁ : ℝ}
    (hμs : 1 ≤ μ₀ * (s : ℝ))
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    {X_true : Matrix (Fin s) (Fin n) ℂ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁)
    (j : Fin n) :
    ∀ᵐ ω ∂μ, ‖spectralInitTerm s n n₁ n₂ hn X_true j (B j ω)‖ ≤
      (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ‖hankelLift s n n₁ n₂ hn X_true‖ := by
  have hμ₁ : 0 < μ₁ := hinc.1
  have hμ₀ : 0 ≤ μ₀ := by
    by_contra! h
    have : μ₀ * (s : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg s)
    linarith
  let M : ℝ := (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ‖hankelLift s n n₁ n₂ hn X_true‖
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg n)) (norm_nonneg _)
  filter_upwards [hB.2.2.2.2 j] with ω hω
  let xj : Fin s → ℂ := fun ℓ ↦ X_true ℓ j
  let u := (Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) - 1) *ᵥ xj
  have hu_norm_sq : ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 ≤ (μ₀ * (s : ℝ)) ^ 2 * ∑ ℓ : Fin s, ‖xj ℓ‖ ^ 2 := by
    have heq : ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 =
        ∑ ℓ : Fin s, ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xj) ℓ‖ ^ 2 := by
      have hneg : u = -((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xj) := by
        dsimp only [u]; rw [← Matrix.neg_mulVec, neg_sub]
      rw [hneg]
      refine Finset.sum_congr rfl fun ℓ _ ↦ by simp
    rw [heq]
    exact sum_sq_norm_one_sub_vecMulVec_mulVec_le hμs hω
  have hx_norm_sq : ∑ ℓ : Fin s, ‖xj ℓ‖ ^ 2 ≤
      ((μ₁ * (r : ℝ) / (n : ℝ)) * ‖hankelLift s n n₁ n₂ hn X_true‖) ^ 2 :=
    sum_col_norm_sq_single_le hn₁ hn₂ hinc j
  have hu_le_M : ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 ≤ M ^ 2 := by
    calc ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2
        ≤ (μ₀ * (s : ℝ)) ^ 2 * ∑ ℓ : Fin s, ‖xj ℓ‖ ^ 2 := hu_norm_sq
      _ ≤ (μ₀ * (s : ℝ)) ^ 2 *
            ((μ₁ * (r : ℝ) / (n : ℝ)) * ‖hankelLift s n n₁ n₂ hn X_true‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hx_norm_sq (sq_nonneg _)
      _ = M ^ 2 := by dsimp only [M]; ring
  calc ‖spectralInitTerm s n n₁ n₂ hn X_true j (B j ω)‖
      ≤ Real.sqrt (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) := l2_opNorm_hankelLift_colMatrix_le hn j u
    _ ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hu_le_M
    _ = M := Real.sqrt_sq hM_nonneg

private lemma spectral_init_V₁ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n n₁ n₂ r : ℕ} (hs : 0 < s) (hn_pos : 0 < n)
    {hn : n₁ + n₂ = n + 1} {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)} {μ₀ μ₁ : ℝ}
    (hμs : 1 ≤ μ₀ * (s : ℝ))
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    {X_true : Matrix (Fin s) (Fin n) ℂ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁)
    (hW_meas : ∀ j, AEMeasurable (fun ω ↦ spectralInitTerm s n n₁ n₂ hn X_true j (B j ω)) μ)
    (hW_bdd : ∀ j ∈ Finset.univ, ∀ᵐ ω ∂μ,
      ‖spectralInitTerm s n n₁ n₂ hn X_true j (B j ω)‖ ≤
        (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ‖hankelLift s n n₁ n₂ hn X_true‖) :
    ∑ j ∈ Finset.univ,
      ∫ ω, spectralInitTerm s n n₁ n₂ hn X_true j (B j ω) *
        (spectralInitTerm s n n₁ n₂ hn X_true j (B j ω))ᴴ ∂μ ≤
      (((μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ‖hankelLift s n n₁ n₂ hn X_true‖ ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin (s * n₁)) (Fin (s * n₁)) ℂ) := by
  have hμ₁ : 0 < μ₁ := hinc.1
  have hμ₀ : 0 ≤ μ₀ := by
    by_contra! h
    have : μ₀ * (s : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg s)
    linarith
  let Z_true := hankelLift s n n₁ n₂ hn X_true
  let M : ℝ := (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ‖Z_true‖
  let v : ℝ := (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ‖Z_true‖ ^ 2
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg n)) (norm_nonneg _)
  have hv_nonneg : 0 ≤ v :=
    mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg n)) (sq_nonneg _)
  let xCol : Fin n → (Fin s → ℂ) := fun j ℓ ↦ X_true ℓ j
  let W : Fin n → Ω → Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
    fun j ω ↦ spectralInitTerm s n n₁ n₂ hn X_true j (B j ω)
  have hgram₁_int : ∀ j : Fin n, Integrable (fun ω ↦ W j ω * (W j ω)ᴴ) μ := fun j ↦
    Integrable.of_bound
      (continuous_mul_conjTranspose.measurable.comp_aemeasurable (hW_meas j)).aestronglyMeasurable
      (M * M) (by
        filter_upwards [hW_bdd j (Finset.mem_univ j)] with ω hω
        calc ‖W j ω * (W j ω)ᴴ‖
            ≤ ‖W j ω‖ * ‖(W j ω)ᴴ‖ := Matrix.l2_opNorm_mul _ _
          _ = ‖W j ω‖ * ‖W j ω‖ := by rw [Matrix.l2_opNorm_conjTranspose]
          _ ≤ M * M := mul_le_mul hω hω (norm_nonneg _) hM_nonneg)
  have hint_u_sq : ∀ j : Fin n, Integrable (fun ω ↦
      ∑ ℓ : Fin s,
        ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) ℓ‖ ^ 2) μ := by
    intro j
    have hcont : Continuous (fun b : EuclideanSpace ℂ (Fin s) ↦
        ∑ ℓ : Fin s, ‖((1 - Matrix.vecMulVec b.ofLp (star b.ofLp)) *ᵥ xCol j) ℓ‖ ^ 2) :=
      continuous_finsetSum _ fun ℓ _ ↦
        (continuous_norm.comp ((continuous_apply ℓ).comp
          (continuous_one_sub_vecMulVec_mulVec (xCol j)))).pow 2
    refine Integrable.of_bound
      (hcont.measurable.comp_aemeasurable (hB.2.1 j)).aestronglyMeasurable
      ((μ₀ * (s : ℝ)) ^ 2 * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) ?_
    filter_upwards [hB.2.2.2.2 j] with ω hω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact sum_sq_norm_one_sub_vecMulVec_mulVec_le hμs hω
  change ∑ j ∈ Finset.univ, ∫ ω, W j ω * (W j ω)ᴴ ∂μ ≤ (v : ℂ) • 1
  refine sum_gram_le_smul_one_of_quad_le hM_nonneg hW_meas hW_bdd fun y ↦ ?_
  let qfCLM : Matrix (Fin (s * n₁)) (Fin (s * n₁)) ℂ →L[ℝ] ℝ :=
    { toFun := fun A ↦ (star y ⬝ᵥ A *ᵥ y).re
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
      cont := by
        refine Complex.continuous_re.comp ?_
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
          (continuous_finsetSum _ fun i' _ ↦
            (continuous_matrix_entry (R := ℂ) i i').mul continuous_const) }
  let Pset : Fin n → Finset (Fin n₁) := fun j ↦
    Finset.univ.filter (fun p : Fin n₁ ↦ ∃ q : Fin n₂, p.1 + q.1 = j.1)
  let blockY : Fin n₁ → ℝ := fun p ↦ ∑ ℓ : Fin s, ‖y (hankelRowEquiv s n₁ (p, ℓ))‖ ^ 2
  have hterm_le : ∀ j : Fin n,
      ∫ ω, (star y ⬝ᵥ (W j ω * (W j ω)ᴴ) *ᵥ y).re ∂μ ≤
        ∑ p : Fin n₁, if p ∈ Pset j then
          blockY p * ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) else 0 := by
    intro j
    have hpoint : ∀ ω,
        (star y ⬝ᵥ (W j ω * (W j ω)ᴴ) *ᵥ y).re ≤
          (∑ ℓ : Fin s,
            ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) ℓ‖ ^ 2) *
            ∑ p ∈ Pset j, blockY p := by
      intro ω
      let u := (Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) - 1) *ᵥ xCol j
      have hu_eq :
          ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 =
            ∑ ℓ : Fin s,
              ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) ℓ‖ ^ 2 := by
        have hneg : u = -((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) := by
          dsimp only [u]; rw [← Matrix.neg_mulVec, neg_sub]
        rw [hneg]
        refine Finset.sum_congr rfl fun ℓ _ ↦ by simp
      calc (star y ⬝ᵥ (W j ω * (W j ω)ᴴ) *ᵥ y).re
          ≤ (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ∑ p ∈ Pset j, blockY p :=
            star_dotProduct_self_mul_conjTranspose_colLift hn j u y
        _ = (∑ ℓ : Fin s,
              ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) ℓ‖ ^ 2) *
              ∑ p ∈ Pset j, blockY p := by rw [hu_eq]
    have hrhs_eq :
        ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) * ∑ p ∈ Pset j, blockY p =
          ∑ p : Fin n₁, if p ∈ Pset j then
            blockY p * ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) else 0 := by
      have hf : ∑ p : Fin n₁, (if p ∈ Pset j then blockY p else 0) = ∑ p ∈ Pset j, blockY p := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [← hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    rw [← hrhs_eq]
    calc ∫ ω, (star y ⬝ᵥ (W j ω * (W j ω)ᴴ) *ᵥ y).re ∂μ
        ≤ ∫ ω, ((∑ ℓ : Fin s,
            ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) ℓ‖ ^ 2) *
            ∑ p ∈ Pset j, blockY p) ∂μ :=
          integral_mono (qfCLM.integrable_comp (hgram₁_int j))
            ((hint_u_sq j).mul_const _) hpoint
      _ = (∫ ω, (∑ ℓ : Fin s,
            ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) ℓ‖ ^ 2) ∂μ) *
            ∑ p ∈ Pset j, blockY p := integral_mul_const _ _
      _ ≤ ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) * ∑ p ∈ Pset j, blockY p :=
          mul_le_mul_of_nonneg_right
            (integral_sum_sq_norm_one_sub_vecMulVec_le hs hn_pos hB j (xCol j))
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hp_inner : ∀ p : Fin n₁,
      (μ₀ * (s : ℝ)) *
        (∑ j : Fin n, if p ∈ Pset j then ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2 else 0) ≤ v := by
    intro p
    have hsum_j :
        (∑ j : Fin n, if p ∈ Pset j then ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2 else 0) =
          ∑ q : Fin n₂, ∑ ℓ : Fin s, ‖X_true ℓ (hankelIndex n n₁ n₂ hn p q)‖ ^ 2 := by
      have hq_each : ∀ q : Fin n₂,
          (∑ ℓ : Fin s, ‖X_true ℓ (hankelIndex n n₁ n₂ hn p q)‖ ^ 2) =
            ∑ j : Fin n, if hankelIndex n n₁ n₂ hn p q = j then
              ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2 else 0 := by
        intro q
        rw [Finset.sum_eq_single (hankelIndex n n₁ n₂ hn p q)]
        · simp [xCol]
        · intro j _ hj
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hj.symm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hq_each]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hpj : p ∈ Pset j
      · obtain ⟨q₀, hq₀⟩ := (Finset.mem_filter.mp hpj).2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpj h), Finset.sum_eq_single q₀]
        · have hidx : hankelIndex n n₁ n₂ hn p q₀ = j := Fin.ext hq₀
          simp [hidx]
        · intro q _ hq_ne
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by
            have h1 : p.1 + q.1 = j.1 := congrArg Fin.val h; omega)) hq_ne
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpj)]
        refine (Finset.sum_eq_zero fun q _ ↦ ?_).symm
        exact ite_eq_right_iff.mpr fun h ↦ absurd
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, congrArg Fin.val h⟩⟩) hpj
    rw [hsum_j]
    calc (μ₀ * (s : ℝ)) *
            ∑ q : Fin n₂, ∑ ℓ : Fin s, ‖X_true ℓ (hankelIndex n n₁ n₂ hn p q)‖ ^ 2
        ≤ (μ₀ * (s : ℝ)) * ((μ₁ * (r : ℝ) / (n : ℝ)) * ‖Z_true‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_col_norm_sq_blockRow_le hinc p) (by positivity)
      _ = v := by dsimp only [v]; ring
  have hy_sum :
      ∑ i : Fin (s * n₁), ‖y i‖ ^ 2 = ∑ p : Fin n₁, blockY p := by
    rw [← (hankelRowEquiv s n₁).sum_comp (fun i ↦ ‖y i‖ ^ 2), Fintype.sum_prod_type]
  rw [hy_sum]
  calc ∑ j ∈ Finset.univ, ∫ ω, (star y ⬝ᵥ (W j ω * (W j ω)ᴴ) *ᵥ y).re ∂μ
      ≤ ∑ j : Fin n, ∑ p : Fin n₁, if p ∈ Pset j then
          blockY p * ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) else 0 :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = ∑ p : Fin n₁, ∑ j : Fin n, if p ∈ Pset j then
          blockY p * ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) else 0 := Finset.sum_comm
    _ = ∑ p : Fin n₁, blockY p *
          ((μ₀ * (s : ℝ)) *
            (∑ j : Fin n, if p ∈ Pset j then ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2 else 0)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
    _ ≤ ∑ p : Fin n₁, blockY p * v :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hp_inner p)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = v * ∑ p : Fin n₁, blockY p := by rw [← Finset.sum_mul, mul_comm]

private lemma spectral_init_V₂ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n n₁ n₂ r : ℕ} (hs : 0 < s) (hn_pos : 0 < n)
    {hn : n₁ + n₂ = n + 1} {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)} {μ₀ μ₁ : ℝ}
    (hμs : 1 ≤ μ₀ * (s : ℝ))
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    {X_true : Matrix (Fin s) (Fin n) ℂ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁)
    (hW_meas : ∀ j, AEMeasurable (fun ω ↦ spectralInitTerm s n n₁ n₂ hn X_true j (B j ω)) μ)
    (hW_bdd : ∀ j ∈ Finset.univ, ∀ᵐ ω ∂μ,
      ‖spectralInitTerm s n n₁ n₂ hn X_true j (B j ω)‖ ≤
        (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ‖hankelLift s n n₁ n₂ hn X_true‖) :
    ∑ j ∈ Finset.univ,
      ∫ ω, (spectralInitTerm s n n₁ n₂ hn X_true j (B j ω))ᴴ *
        spectralInitTerm s n n₁ n₂ hn X_true j (B j ω) ∂μ ≤
      (((μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ‖hankelLift s n n₁ n₂ hn X_true‖ ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin n₂) (Fin n₂) ℂ) := by
  have hμ₁ : 0 < μ₁ := hinc.1
  have hμ₀ : 0 ≤ μ₀ := by
    by_contra! h
    have : μ₀ * (s : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg s)
    linarith
  let Z_true := hankelLift s n n₁ n₂ hn X_true
  let M : ℝ := (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ‖Z_true‖
  let v : ℝ := (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ‖Z_true‖ ^ 2
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg n)) (norm_nonneg _)
  have hv_nonneg : 0 ≤ v :=
    mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg n)) (sq_nonneg _)
  let xCol : Fin n → (Fin s → ℂ) := fun j ℓ ↦ X_true ℓ j
  let W : Fin n → Ω → Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
    fun j ω ↦ spectralInitTerm s n n₁ n₂ hn X_true j (B j ω)
  have hgram₂_int : ∀ j : Fin n, Integrable (fun ω ↦ (W j ω)ᴴ * W j ω) μ := fun j ↦
    Integrable.of_bound
      (continuous_conjTranspose_mul.measurable.comp_aemeasurable (hW_meas j)).aestronglyMeasurable
      (M * M) (by
        filter_upwards [hW_bdd j (Finset.mem_univ j)] with ω hω
        calc ‖(W j ω)ᴴ * W j ω‖
            ≤ ‖(W j ω)ᴴ‖ * ‖W j ω‖ := Matrix.l2_opNorm_mul _ _
          _ = ‖W j ω‖ * ‖W j ω‖ := by rw [Matrix.l2_opNorm_conjTranspose]
          _ ≤ M * M := mul_le_mul hω hω (norm_nonneg _) hM_nonneg)
  have hint_u_sq : ∀ j : Fin n, Integrable (fun ω ↦
      ∑ ℓ : Fin s,
        ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) ℓ‖ ^ 2) μ := by
    intro j
    have hcont : Continuous (fun b : EuclideanSpace ℂ (Fin s) ↦
        ∑ ℓ : Fin s, ‖((1 - Matrix.vecMulVec b.ofLp (star b.ofLp)) *ᵥ xCol j) ℓ‖ ^ 2) :=
      continuous_finsetSum _ fun ℓ _ ↦
        (continuous_norm.comp ((continuous_apply ℓ).comp
          (continuous_one_sub_vecMulVec_mulVec (xCol j)))).pow 2
    refine Integrable.of_bound
      (hcont.measurable.comp_aemeasurable (hB.2.1 j)).aestronglyMeasurable
      ((μ₀ * (s : ℝ)) ^ 2 * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) ?_
    filter_upwards [hB.2.2.2.2 j] with ω hω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact sum_sq_norm_one_sub_vecMulVec_mulVec_le hμs hω
  change ∑ j ∈ Finset.univ, ∫ ω, (W j ω)ᴴ * W j ω ∂μ ≤ (v : ℂ) • 1
  have hconj_eq : ∑ j ∈ Finset.univ, ∫ ω, (W j ω)ᴴ * W j ω ∂μ =
      ∑ j ∈ Finset.univ, ∫ ω, (W j ω)ᴴ * ((W j ω)ᴴ)ᴴ ∂μ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.conjTranspose_conjTranspose]
  rw [hconj_eq]
  have hWh_meas : ∀ j, AEMeasurable (fun ω ↦ (W j ω)ᴴ) μ := fun j ↦ by
    have hcont : Continuous (Matrix.conjTranspose : Matrix (Fin (s * n₁)) (Fin n₂) ℂ →
        Matrix (Fin n₂) (Fin (s * n₁)) ℂ) := by
      refine continuous_pi fun q ↦ continuous_pi fun i ↦ ?_
      simp only [Matrix.conjTranspose_apply]
      exact continuous_star.comp (continuous_matrix_entry (R := ℂ) i q)
    exact hcont.measurable.comp_aemeasurable (hW_meas j)
  have hWh_bdd : ∀ j ∈ Finset.univ, ∀ᵐ ω ∂μ, ‖(W j ω)ᴴ‖ ≤ M := fun j hj ↦ by
    filter_upwards [hW_bdd j hj] with ω hω
    rwa [Matrix.l2_opNorm_conjTranspose]
  refine sum_gram_le_smul_one_of_quad_le hM_nonneg hWh_meas hWh_bdd fun w ↦ ?_
  simp only [Matrix.conjTranspose_conjTranspose]
  let qfCLM : Matrix (Fin n₂) (Fin n₂) ℂ →L[ℝ] ℝ :=
    { toFun := fun A ↦ (star w ⬝ᵥ A *ᵥ w).re
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
      cont := by
        refine Complex.continuous_re.comp ?_
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finsetSum _ fun q _ ↦ continuous_const.mul
          (continuous_finsetSum _ fun q' _ ↦
            (continuous_matrix_entry (R := ℂ) q q').mul continuous_const) }
  let Qset : Fin n → Finset (Fin n₂) := fun j ↦
    Finset.univ.filter (fun q : Fin n₂ ↦ ∃ p : Fin n₁, p.1 + q.1 = j.1)
  have hterm_le : ∀ j : Fin n,
      ∫ ω, (star w ⬝ᵥ ((W j ω)ᴴ * W j ω) *ᵥ w).re ∂μ ≤
        ∑ q : Fin n₂, if q ∈ Qset j then
          ‖w q‖ ^ 2 * ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) else 0 := by
    intro j
    have hpoint : ∀ ω,
        (star w ⬝ᵥ ((W j ω)ᴴ * W j ω) *ᵥ w).re ≤
          (∑ ℓ : Fin s,
            ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) ℓ‖ ^ 2) *
            ∑ q ∈ Qset j, ‖w q‖ ^ 2 := by
      intro ω
      let u := (Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) - 1) *ᵥ xCol j
      have hu_eq :
          ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 =
            ∑ ℓ : Fin s,
              ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) ℓ‖ ^ 2 := by
        have hneg : u = -((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) := by
          dsimp only [u]; rw [← Matrix.neg_mulVec, neg_sub]
        rw [hneg]
        refine Finset.sum_congr rfl fun ℓ _ ↦ by simp
      calc (star w ⬝ᵥ ((W j ω)ᴴ * W j ω) *ᵥ w).re
          ≤ (∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) * ∑ q ∈ Qset j, ‖w q‖ ^ 2 :=
            star_dotProduct_conjTranspose_mul_self_colLift hn j u w
        _ = (∑ ℓ : Fin s,
              ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) ℓ‖ ^ 2) *
              ∑ q ∈ Qset j, ‖w q‖ ^ 2 := by rw [hu_eq]
    have hrhs_eq :
        ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) * ∑ q ∈ Qset j, ‖w q‖ ^ 2 =
          ∑ q : Fin n₂, if q ∈ Qset j then
            ‖w q‖ ^ 2 * ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) else 0 := by
      have hf : ∑ q : Fin n₂, (if q ∈ Qset j then ‖w q‖ ^ 2 else 0) = ∑ q ∈ Qset j, ‖w q‖ ^ 2 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [← hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring
    rw [← hrhs_eq]
    calc ∫ ω, (star w ⬝ᵥ ((W j ω)ᴴ * W j ω) *ᵥ w).re ∂μ
        ≤ ∫ ω, ((∑ ℓ : Fin s,
            ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) ℓ‖ ^ 2) *
            ∑ q ∈ Qset j, ‖w q‖ ^ 2) ∂μ :=
          integral_mono (qfCLM.integrable_comp (hgram₂_int j))
            ((hint_u_sq j).mul_const _) hpoint
      _ = (∫ ω, (∑ ℓ : Fin s,
            ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ xCol j) ℓ‖ ^ 2) ∂μ) *
            ∑ q ∈ Qset j, ‖w q‖ ^ 2 := integral_mul_const _ _
      _ ≤ ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) * ∑ q ∈ Qset j, ‖w q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (integral_sum_sq_norm_one_sub_vecMulVec_le hs hn_pos hB j (xCol j))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hq_inner : ∀ q : Fin n₂,
      (μ₀ * (s : ℝ)) *
        (∑ j : Fin n, if q ∈ Qset j then ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2 else 0) ≤ v := by
    intro q
    have hsum_j :
        (∑ j : Fin n, if q ∈ Qset j then ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2 else 0) =
          ∑ p : Fin n₁, ∑ ℓ : Fin s, ‖X_true ℓ (hankelIndex n n₁ n₂ hn p q)‖ ^ 2 := by
      have hp_each : ∀ p : Fin n₁,
          (∑ ℓ : Fin s, ‖X_true ℓ (hankelIndex n n₁ n₂ hn p q)‖ ^ 2) =
            ∑ j : Fin n, if hankelIndex n n₁ n₂ hn p q = j then
              ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2 else 0 := by
        intro p
        rw [Finset.sum_eq_single (hankelIndex n n₁ n₂ hn p q)]
        · simp [xCol]
        · intro j _ hj
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hj.symm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hp_each]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hqj : q ∈ Qset j
      · obtain ⟨p₀, hp₀⟩ := (Finset.mem_filter.mp hqj).2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqj h), Finset.sum_eq_single p₀]
        · have hidx : hankelIndex n n₁ n₂ hn p₀ q = j := Fin.ext hp₀
          simp [hidx]
        · intro p _ hp_ne
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by
            have h1 : p.1 + q.1 = j.1 := congrArg Fin.val h; omega)) hp_ne
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqj)]
        refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
        exact ite_eq_right_iff.mpr fun h ↦ absurd
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, congrArg Fin.val h⟩⟩) hqj
    rw [hsum_j]
    calc (μ₀ * (s : ℝ)) *
            ∑ p : Fin n₁, ∑ ℓ : Fin s, ‖X_true ℓ (hankelIndex n n₁ n₂ hn p q)‖ ^ 2
        ≤ (μ₀ * (s : ℝ)) * ((μ₁ * (r : ℝ) / (n : ℝ)) * ‖Z_true‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_col_norm_sq_blockCol_le hinc q) (by positivity)
      _ = v := by dsimp only [v]; ring
  calc ∑ j ∈ Finset.univ, ∫ ω, (star w ⬝ᵥ ((W j ω)ᴴ * W j ω) *ᵥ w).re ∂μ
      ≤ ∑ j : Fin n, ∑ q : Fin n₂, if q ∈ Qset j then
          ‖w q‖ ^ 2 * ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) else 0 :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = ∑ q : Fin n₂, ∑ j : Fin n, if q ∈ Qset j then
          ‖w q‖ ^ 2 * ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2) else 0 := Finset.sum_comm
    _ = ∑ q : Fin n₂, ‖w q‖ ^ 2 *
          ((μ₀ * (s : ℝ)) *
            (∑ j : Fin n, if q ∈ Qset j then ∑ ℓ : Fin s, ‖xCol j ℓ‖ ^ 2 else 0)) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
    _ ≤ ∑ q : Fin n₂, ‖w q‖ ^ 2 * v :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hq_inner q) (sq_nonneg _)
    _ = v * ∑ q : Fin n₂, ‖w q‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]

private lemma spectral_init_exp_bound {s n r : ℕ} {ε μ₀ μ₁ σmin zNorm : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hμ₀ : 1 ≤ μ₀) (hμ₁ : 1 ≤ μ₁)
    (hs1 : (1 : ℝ) ≤ (s : ℝ)) (hr1 : (1 : ℝ) ≤ (r : ℝ)) (hn2 : (2 : ℝ) ≤ (n : ℝ))
    (hσmin_pos : 0 < σmin) (hσmin_le_norm : σmin ≤ zNorm)
    (hn_bound :
      (n : ℝ) ≥
        65536 * ε⁻¹ ^ 2 * (zNorm / σmin) ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
          (Real.log (s * n)) ^ 2) :
    let M : ℝ := (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * zNorm
    let v : ℝ := (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * zNorm ^ 2
    let δ : ℝ := σmin * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))
    let t : ℝ := δ / (2 * Real.sqrt (2 * (r : ℝ)))
    Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) ≤ ((s : ℝ) * (n : ℝ))⁻¹ ^ 4 := by
  dsimp only
  have hμs : 1 ≤ μ₀ * (s : ℝ) := by nlinarith
  have hzNorm_pos : 0 < zNorm := lt_of_lt_of_le hσmin_pos hσmin_le_norm
  have hsn2 : (2 : ℝ) ≤ (s : ℝ) * (n : ℝ) := by nlinarith
  have hsn1 : (1 : ℝ) ≤ (s : ℝ) * (n : ℝ) := by linarith
  have hlog_ge : 2 / 3 ≤ Real.log ((s : ℝ) * (n : ℝ)) :=
    two_thirds_lt_log_two.le.trans (Real.log_le_log (by norm_num) hsn2)
  have hlog_nonneg : 0 ≤ Real.log ((s : ℝ) * (n : ℝ)) := by linarith
  let M : ℝ := (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * zNorm
  let v : ℝ := (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * zNorm ^ 2
  let δ : ℝ := σmin * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))
  let t : ℝ := δ / (2 * Real.sqrt (2 * (r : ℝ)))
  let κ : ℝ := zNorm / σmin
  have hM_nonneg : 0 ≤ M := by dsimp only [M]; positivity
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have ht_pos : 0 < t := by dsimp only [t, δ]; positivity
  have ht_le_norm : t ≤ zNorm := by
    have hsqrt_ge : 1 ≤ Real.sqrt (2 * (r : ℝ)) * Real.sqrt ((1 + ε) * (μ₀ * (s : ℝ))) := by
      have ha : 1 ≤ Real.sqrt (2 * (r : ℝ)) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (2 * (r : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      have hb : 1 ≤ Real.sqrt ((1 + ε) * (μ₀ * (s : ℝ))) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((1 + ε) * (μ₀ * (s : ℝ))) := Real.sqrt_le_sqrt (by nlinarith)
      nlinarith
    have hnum_le : σmin * ε ≤ zNorm := by
      calc σmin * ε ≤ zNorm * 1 := mul_le_mul hσmin_le_norm hε_le hε_pos.le hzNorm_pos.le
        _ = zNorm := mul_one _
    have ht_eq : t = σmin * ε /
        (32 * (Real.sqrt (2 * (r : ℝ)) * Real.sqrt ((1 + ε) * (μ₀ * (s : ℝ))))) := by
      dsimp only [t, δ]; ring
    rw [ht_eq, div_le_iff₀ (by positivity)]
    nlinarith
  have hMt : M * t ≤ v := by
    calc M * t ≤ M * zNorm := mul_le_mul_of_nonneg_left ht_le_norm hM_nonneg
      _ = v := by dsimp only [v, M]; ring
  refine exp_bernstein_le_inv_pow_four ht_pos hM_nonneg hv_pos hsn1 hMt ?_
  have htsq_ge : σmin ^ 2 * ε ^ 2 / (8192 * (r : ℝ) * μ₀ * (s : ℝ)) ≤ t ^ 2 / 2 := by
    have htsq_eq :
        t ^ 2 / 2 = σmin ^ 2 * ε ^ 2 / (4096 * (r : ℝ) * (1 + ε) * μ₀ * (s : ℝ)) := by
      dsimp only [t, δ]
      rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      field_simp
      ring
    rw [htsq_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hden_cmp :
        4096 * (r : ℝ) * (1 + ε) * μ₀ * (s : ℝ) ≤ 8192 * (r : ℝ) * μ₀ * (s : ℝ) := by
      nlinarith [show 0 ≤ (r : ℝ) * μ₀ * (s : ℝ) by positivity]
    exact mul_le_mul_of_nonneg_left hden_cmp (by positivity)
  have h43_pos : 0 < 4 / 3 * v := by positivity
  have hκ_sq : σmin ^ 2 * κ ^ 2 = zNorm ^ 2 := by
    dsimp only [κ]
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hσmin_pos.ne')]
  have hid :
      (σmin ^ 2 * ε ^ 2 / (8192 * (r : ℝ) * μ₀ * (s : ℝ))) / (4 / 3 * v) =
        3 * (n : ℝ) * ε ^ 2 /
          (32768 * κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
    dsimp only [v]
    rw [← hκ_sq]
    field_simp
    ring
  have hfrac2 :
      4 * Real.log ((s : ℝ) * (n : ℝ)) ≤
        (σmin ^ 2 * ε ^ 2 / (8192 * (r : ℝ) * μ₀ * (s : ℝ))) / (4 / 3 * v) := by
    rw [hid, le_div_iff₀ (by positivity)]
    have hnb' :
        65536 * κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
          (Real.log ((s : ℝ) * (n : ℝ))) ^ 2 ≤ (n : ℝ) * ε ^ 2 := by
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have h1 : (n : ℝ) * ε ^ 2 ≥
          (65536 * ε⁻¹ ^ 2 * κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
            (Real.log (s * n)) ^ 2) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hn_bound (sq_nonneg ε)
      have hcancel : ε⁻¹ ^ 2 * ε ^ 2 = 1 := by field_simp
      calc 65536 * κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
              (Real.log ((s : ℝ) * (n : ℝ))) ^ 2
          = 65536 * (ε⁻¹ ^ 2 * ε ^ 2) * κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
              (Real.log (s * n)) ^ 2 := by rw [hcancel, mul_one]
        _ = (65536 * ε⁻¹ ^ 2 * κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
              (Real.log (s * n)) ^ 2) * ε ^ 2 := by ring
        _ ≤ (n : ℝ) * ε ^ 2 := h1
    have hlog_sq : 4 * Real.log ((s : ℝ) * (n : ℝ)) ≤ 6 * (Real.log ((s : ℝ) * (n : ℝ))) ^ 2 := by
      nlinarith
    have hcoeff_nonneg : 0 ≤ κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 := by positivity
    nlinarith
  exact hfrac2.trans (div_le_div_of_nonneg_right htsq_ge h43_pos.le)

/-- **Spectral initialization concentration bound**: under isotropic bounded sensing and Hankel
incoherence, when
`n ≥ 65536 * ε⁻¹ ^ 2 * κ ^ 2 * μ₀ ^ 2 * μ₁ * s ^ 2 * r ^ 2 * (Real.log (s * n)) ^ 2`,
the rank-`r` best approximation `Z0 ω = Matrix.bestRankApprox r (hankelLift (𝒜^*(𝒜(X_true))))`
satisfies both `‖Z0 ω - Z_true‖ ≤ δ` and `matrixFrobNorm (Z0 ω - Z_true) ≤ δ` for
`δ = Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))` with probability
at least `1 - 8 * (n : ℝ) ^ (-2 : ℝ)`. -/
theorem spectral_init_prob_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (hs : 0 < s) (hr : 0 < r) {ε μ₀ μ₁ : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)}
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    {X_true : Matrix (Fin s) (Fin n) ℂ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁)
    (hn_bound :
      let Z_true := hankelLift s n n₁ n₂ hn X_true
      let κ := ‖Z_true‖ / Z_true.minPosSingularValue
      (n : ℝ) ≥
        65536 * ε⁻¹ ^ 2 * κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
          (Real.log (s * n)) ^ 2) :
    let Z_true := hankelLift s n n₁ n₂ hn X_true
    let Z0 : Ω → Matrix (Fin (s * n₁)) (Fin n₂) ℂ := fun ω ↦
      Matrix.bestRankApprox r
        (hankelLift s n n₁ n₂ hn
          (sensingAdjoint (fun j ↦ B j ω) (sensingOp (fun j ↦ B j ω) X_true)))
    μ.real ({ω |
      ‖Z0 ω - Z_true‖ ≤
        Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s))) ∧
      Matrix.matrixFrobNorm (Z0 ω - Z_true) ≤
        Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))}ᶜ) ≤
      8 * (n : ℝ) ^ (-2 : ℝ) := by
  dsimp only
  have hn_pos_nat : 0 < n := by omega
  rcases lt_trichotomy n 1 with hn0 | rfl | hn_ge_two
  · omega
  · have h1 : (1 : ℝ) ^ (-2 : ℝ) = 1 := Real.one_rpow _
    push_cast
    rw [h1, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; norm_num)
  · have hμ₀ : 1 ≤ μ₀ := one_le_mu0_of_isIsotropicBoundedSensing hs hn_pos_nat hB
    have hμ₁ : 1 ≤ μ₁ := one_le_mu1_of_isHankelIncoherent hr (by omega) hinc
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hs
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_two
    have hμs : 1 ≤ μ₀ * (s : ℝ) := by nlinarith
    have _ : Nonempty (Fin (s * n₁)) := ⟨⟨0, Nat.mul_pos hs hn₁⟩⟩
    have _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
    let Z_true := hankelLift s n n₁ n₂ hn X_true
    rcases hinc with ⟨hμ₁_pos, U, V, σ, hSVD, hU_inc, hV_inc⟩
    have hinc' : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁ :=
      ⟨hμ₁_pos, U, V, σ, hSVD, hU_inc, hV_inc⟩
    have hZ_rank : Z_true.rank = r := rank_eq_of_isCompactSVD hSVD
    have hσmin_eq : Z_true.minPosSingularValue = σ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ :=
      minPosSingularValue_eq_sigma_last_of_isCompactSVD hSVD hr
    have hZnorm_eq : ‖Z_true‖ = σ ⟨0, hr⟩ := l2_opNorm_eq_sigma_zero_of_isCompactSVD hSVD hr
    have hσmin_pos : 0 < Z_true.minPosSingularValue := by
      rw [hσmin_eq]; exact hSVD.2.2.1 _
    have hσmin_le_norm : Z_true.minPosSingularValue ≤ ‖Z_true‖ := by
      rw [hσmin_eq, hZnorm_eq]; exact hSVD.2.2.2.1 (Nat.zero_le _)
    let W : Fin n → Ω → Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
      fun j ω ↦ spectralInitTerm s n n₁ n₂ hn X_true j (B j ω)
    let M : ℝ := (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ‖Z_true‖
    let v : ℝ := (μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ‖Z_true‖ ^ 2
    have hM_nonneg : 0 ≤ M := by dsimp only [M]; positivity
    have hv_nonneg : 0 ≤ v := by dsimp only [v]; positivity
    have hW_ind : iIndepFun W μ :=
      hB.1.comp (spectralInitTerm s n n₁ n₂ hn X_true)
        (fun j ↦ (continuous_spectralInitTerm s n n₁ n₂ hn X_true j).measurable)
    have hW_meas : ∀ j, AEMeasurable (W j) μ := fun j ↦
      (continuous_spectralInitTerm s n n₁ n₂ hn X_true j).measurable.comp_aemeasurable (hB.2.1 j)
    have hW_bdd : ∀ j ∈ Finset.univ, ∀ᵐ ω ∂μ, ‖W j ω‖ ≤ M := fun j _ ↦
      spectral_init_W_bdd hn₁ hn₂ hμs hB hinc' j
    have hW_mean : ∀ j ∈ Finset.univ, ∫ ω, W j ω ∂μ = 0 := fun j _ ↦
      spectral_init_W_mean hB X_true hW_meas (fun j' ↦ hW_bdd j' (Finset.mem_univ j')) j
    let V₁ : Matrix (Fin (s * n₁)) (Fin (s * n₁)) ℂ := (v : ℂ) • 1
    let V₂ : Matrix (Fin n₂) (Fin n₂) ℂ := (v : ℂ) • 1
    have hV₁ : ∑ j ∈ Finset.univ, ∫ ω, W j ω * (W j ω)ᴴ ∂μ ≤ V₁ :=
      spectral_init_V₁ hs hn_pos_nat hμs hB hinc' hW_meas hW_bdd
    have hV₂ : ∑ j ∈ Finset.univ, ∫ ω, (W j ω)ᴴ * W j ω ∂μ ≤ V₂ :=
      spectral_init_V₂ hs hn_pos_nat hμs hB hinc' hW_meas hW_bdd
    let δ : ℝ := Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))
    let t : ℝ := δ / (2 * Real.sqrt (2 * (r : ℝ)))
    have ht_pos : 0 < t := by dsimp only [t, δ]; positivity
    have hbern := complex_rect_matrix_bernstein_norm hW_ind hW_meas hM_nonneg hW_mean hW_bdd
      hV₁ hV₂ ht_pos
    let Y : Ω → Matrix (Fin (s * n₁)) (Fin n₂) ℂ := fun ω ↦
      hankelLift s n n₁ n₂ hn
        (sensingAdjoint (fun j ↦ B j ω) (sensingOp (fun j ↦ B j ω) X_true))
    let Z0 : Ω → Matrix (Fin (s * n₁)) (Fin n₂) ℂ := fun ω ↦ Matrix.bestRankApprox r (Y ω)
    have hY_sub : ∀ ω, Y ω - Z_true = ∑ j ∈ Finset.univ, W j ω := by
      intro ω
      have hX_sub :
          sensingAdjoint (fun j ↦ B j ω) (sensingOp (fun j ↦ B j ω) X_true) - X_true =
            ∑ j : Fin n, colMatrix j
              ((Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp) - 1) *ᵥ
                fun ℓ ↦ X_true ℓ j) := by
        rw [← neg_sub X_true, sub_sensingAdjoint_sensingOp_eq_sum_colMatrix (fun j ↦ B j ω) X_true,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext ℓ i
        simp only [Matrix.neg_apply, colMatrix_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
          Pi.sub_apply]
        split_ifs <;> simp
      have hpush : ∀ s' : Finset (Fin n), ∀ f : Fin n → Matrix (Fin s) (Fin n) ℂ,
          hankelLift s n n₁ n₂ hn (∑ j ∈ s', f j) =
            ∑ j ∈ s', hankelLift s n n₁ n₂ hn (f j) := by
        intro s' f
        classical
        induction s' using Finset.induction with
        | empty => simp [hankelLift_zero]
        | @insert a s'' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hankelLift_add, ih]
      dsimp only [Y, Z_true, W, spectralInitTerm]
      rw [← hankelLift_sub, hX_sub, hpush]
    have hevent_sub :
        ({ω | ‖Z0 ω - Z_true‖ ≤ δ ∧ Matrix.matrixFrobNorm (Z0 ω - Z_true) ≤ δ}ᶜ) ⊆
          {ω | t ≤ ‖∑ j ∈ Finset.univ, W j ω‖} := by
      intro ω hω
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, not_le] at hω
      rw [Set.mem_ofPred_eq, ← hY_sub ω]
      have hZ_rk : Z_true.rank ≤ r := hZ_rank.le
      have hop : ‖Z0 ω - Z_true‖ ≤ 2 * ‖Y ω - Z_true‖ :=
        Matrix.l2_opNorm_bestRankApprox_sub_le_two_mul_of_rank_le (Y ω) hZ_rk
      have hrk_diff : (Z0 ω - Z_true).rank ≤ 2 * r := by
        calc (Z0 ω - Z_true).rank
            = (Z0 ω + (-Z_true)).rank := by rw [sub_eq_add_neg]
          _ ≤ (Z0 ω).rank + (-Z_true).rank := Matrix.rank_add_le _ _
          _ = (Z0 ω).rank + Z_true.rank := by rw [Matrix.rank_neg]
          _ ≤ r + r := add_le_add (Matrix.rank_bestRankApprox_le r (Y ω)) hZ_rk
          _ = 2 * r := (two_mul r).symm
      have hfrob :
          Matrix.matrixFrobNorm (Z0 ω - Z_true) ≤
            2 * Real.sqrt (2 * (r : ℝ)) * ‖Y ω - Z_true‖ := by
        calc Matrix.matrixFrobNorm (Z0 ω - Z_true)
            ≤ Real.sqrt ((Z0 ω - Z_true).rank : ℝ) * ‖Z0 ω - Z_true‖ :=
              Matrix.matrixFrobNorm_le_sqrt_rank_mul_l2_opNorm _
          _ ≤ Real.sqrt ((2 * r : ℕ) : ℝ) * ‖Z0 ω - Z_true‖ :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hrk_diff))
                (norm_nonneg _)
          _ = Real.sqrt (2 * (r : ℝ)) * ‖Z0 ω - Z_true‖ := by rw [Nat.cast_mul, Nat.cast_ofNat]
          _ ≤ Real.sqrt (2 * (r : ℝ)) * (2 * ‖Y ω - Z_true‖) :=
              mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)
          _ = 2 * Real.sqrt (2 * (r : ℝ)) * ‖Y ω - Z_true‖ := by ring
      have hsqrt1 : 1 ≤ Real.sqrt (2 * (r : ℝ)) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (2 * (r : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      have hop2 : ‖Z0 ω - Z_true‖ ≤ 2 * Real.sqrt (2 * (r : ℝ)) * ‖Y ω - Z_true‖ := by
        calc ‖Z0 ω - Z_true‖ ≤ 2 * ‖Y ω - Z_true‖ := hop
          _ = 2 * 1 * ‖Y ω - Z_true‖ := by ring
          _ ≤ 2 * Real.sqrt (2 * (r : ℝ)) * ‖Y ω - Z_true‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt1 zero_le_two)
                (norm_nonneg _)
      have hlt : δ < 2 * Real.sqrt (2 * (r : ℝ)) * ‖Y ω - Z_true‖ := by
        rcases hω with h1 | h2
        · exact h1.trans_le hop2
        · exact h2.trans_le hfrob
      exact ((div_lt_iff₀' (by positivity)).mpr hlt).le
    have h_op_V₁ : ‖V₁‖ = v := l2_opNorm_real_smul_one_eq_of_nonempty hv_nonneg
    have h_op_V₂ : ‖V₂‖ = v := l2_opNorm_real_smul_one_eq_of_nonempty hv_nonneg
    have hcard_le :
        4 * (Fintype.card (Fin (s * n₁)) + Fintype.card (Fin n₂) : ℝ) ≤
          8 * ((s : ℝ) * (n : ℝ)) := by
      simp only [Fintype.card_fin]
      have hn₁_le : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n₁ ≤ n by omega)
      have hn₂_le : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n₂ ≤ n by omega)
      have h1 : (s : ℝ) * (n₁ : ℝ) ≤ (s : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hn₁_le (Nat.cast_nonneg s)
      have h2 : (n₂ : ℝ) ≤ (s : ℝ) * (n : ℝ) := by nlinarith
      push_cast; nlinarith
    have hexp_bound :
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) ≤
          ((s : ℝ) * (n : ℝ))⁻¹ ^ 4 := by
      rw [h_op_V₁, h_op_V₂, max_self]
      exact spectral_init_exp_bound hε_pos hε_le hμ₀ hμ₁ hs1 hr1 hn2 hσmin_pos
        hσmin_le_norm hn_bound
    calc μ.real ({ω |
            ‖Z0 ω - Z_true‖ ≤
              Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s))) ∧
            Matrix.matrixFrobNorm (Z0 ω - Z_true) ≤
              Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))}ᶜ)
        ≤ μ.real {ω | t ≤ ‖∑ j ∈ Finset.univ, W j ω‖} := measureReal_mono hevent_sub
      _ ≤ 4 * (Fintype.card (Fin (s * n₁)) + Fintype.card (Fin n₂) : ℝ) *
            Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) := hbern
      _ ≤ 8 * ((s : ℝ) * (n : ℝ)) * (((s : ℝ) * (n : ℝ))⁻¹ ^ 4) :=
          mul_le_mul hcard_le hexp_bound (Real.exp_nonneg _) (by positivity)
      _ ≤ 8 * (n : ℝ) ^ (-2 : ℝ) := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
            Real.rpow_natCast]
          have hs3 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hs1
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
          have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
          have hsimp :
              8 * ((s : ℝ) * (n : ℝ)) * (((s : ℝ) * (n : ℝ))⁻¹ ^ 4) =
                8 * ((n : ℝ) ^ 3)⁻¹ * ((s : ℝ) ^ 3)⁻¹ := by
            rw [inv_pow, mul_pow, mul_inv]
            field_simp [hs_pos.ne', hn_pos.ne']
          rw [hsimp]
          have hsinv : ((s : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs3
          have hninv : ((n : ℝ) ^ 3)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ :=
            inv_anti₀ (sq_pos_of_pos hn_pos) hn23
          calc 8 * ((n : ℝ) ^ 3)⁻¹ * ((s : ℝ) ^ 3)⁻¹
              ≤ 8 * ((n : ℝ) ^ 3)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hsinv (by positivity)
            _ = 8 * ((n : ℝ) ^ 3)⁻¹ := mul_one _
            _ ≤ 8 * ((n : ℝ) ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_left hninv (by norm_num)

end SpectralInit

/-! ### 5. Main Stochastic Linear Convergence Theorem -/

section StochasticConvergence

private lemma measureReal_union_le_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Set Ω) :
    μ.real (A ∪ B) ≤ μ.real A + μ.real B := by
  simp only [measureReal_def]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ B⟩)
    (measure_union_le A B)).trans_eq (ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B))

/-- **Main stochastic linear convergence theorem for VHL-FIHT**: under isotropic bounded sensing
and Hankel incoherence, for `0 < ε ≤ 4 / 37` and sample size
`n ≥ 65536 * ε⁻¹ ^ 2 * κ ^ 2 * μ₀ ^ 2 * μ₁ * s ^ 2 * r ^ 2 * (Real.log (s * n)) ^ 2`,
except on an event of probability at most `12 * (n : ℝ) ^ (-2 : ℝ)`, the VHL-FIHT iterates
initialized at `Z^0 = 𝒯_r(ℋ(𝒜^*(y)))` satisfy both
`‖Z^t - Z_true‖_F ≤ (1 / 2) ^ t * ‖Z^0 - Z_true‖_F` and
`‖X^t - X_true‖_F ≤ (1 / 2) ^ t * ‖Z^0 - Z_true‖_F` for every `t : ℕ`. -/
theorem vhlFiht_stochastic_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (hs : 0 < s) (hr : 0 < r) {ε μ₀ μ₁ : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 4 / 37)
    {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)}
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    {X_true : Matrix (Fin s) (Fin n) ℂ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁)
    (hn_bound :
      let Z_true := hankelLift s n n₁ n₂ hn X_true
      let κ := ‖Z_true‖ / Z_true.minPosSingularValue
      (n : ℝ) ≥
        65536 * ε⁻¹ ^ 2 * κ ^ 2 * μ₀ ^ 2 * μ₁ * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
          (Real.log (s * n)) ^ 2) :
    let Z_true := hankelLift s n n₁ n₂ hn X_true
    μ.real ({ω | ∀ t : ℕ,
      let y := sensingOp (fun j ↦ B j ω) X_true
      let Z0 := vhlFihtInitZ s n n₁ n₂ hn (fun j ↦ B j ω) y r
      Matrix.matrixFrobNorm
          (vhlFihtIterZ s n n₁ n₂ hn (fun j ↦ B j ω) y r t - Z_true) ≤
        (1 / 2) ^ t * Matrix.matrixFrobNorm (Z0 - Z_true) ∧
      Matrix.matrixFrobNorm
          (vhlFihtIterX s n n₁ n₂ hn (fun j ↦ B j ω) y r t - X_true) ≤
        (1 / 2) ^ t * Matrix.matrixFrobNorm (Z0 - Z_true)}ᶜ) ≤
      12 * (n : ℝ) ^ (-2 : ℝ) := by
  dsimp only
  have hn_pos_nat : 0 < n := by omega
  rcases lt_trichotomy n 1 with hn0 | rfl | hn_ge_two
  · omega
  · have h1 : (1 : ℝ) ^ (-2 : ℝ) = 1 := Real.one_rpow _
    push_cast
    rw [h1, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; norm_num)
  · have hε_le1 : ε ≤ 1 := hε_le.trans (by norm_num)
    have hμ₀ : 1 ≤ μ₀ := one_le_mu0_of_isIsotropicBoundedSensing hs hn_pos_nat hB
    have hμ₁ : 1 ≤ μ₁ := one_le_mu1_of_isHankelIncoherent hr (by omega) hinc
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hs
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_two
    have hμs : 1 ≤ μ₀ * (s : ℝ) := by nlinarith
    rcases hinc with ⟨hμ₁_pos, U, V, σ, hSVD, hU_inc, hV_inc⟩
    have hinc' : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁ :=
      ⟨hμ₁_pos, U, V, σ, hSVD, hU_inc, hV_inc⟩
    generalize hZ_true_def : hankelLift s n n₁ n₂ hn X_true = Z_true
    rw [hZ_true_def] at hSVD
    have hZ_rank : Z_true.rank = r := rank_eq_of_isCompactSVD hSVD
    have hσmin_eq : Z_true.minPosSingularValue = σ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ :=
      minPosSingularValue_eq_sigma_last_of_isCompactSVD hSVD hr
    have hZnorm_eq : ‖Z_true‖ = σ ⟨0, hr⟩ := l2_opNorm_eq_sigma_zero_of_isCompactSVD hSVD hr
    have hσmin_pos : 0 < Z_true.minPosSingularValue := by
      rw [hσmin_eq]; exact hSVD.2.2.1 _
    have hσmin_le_norm : Z_true.minPosSingularValue ≤ ‖Z_true‖ := by
      rw [hσmin_eq, hZnorm_eq]; exact hSVD.2.2.2.1 (Nat.zero_le _)
    have hκ_ge : 1 ≤ ‖Z_true‖ / Z_true.minPosSingularValue :=
      (one_le_div hσmin_pos).mpr hσmin_le_norm
    have hsn2 : (2 : ℝ) ≤ (s : ℝ) * (n : ℝ) := by nlinarith
    have hlog_ge : 2 / 3 ≤ Real.log ((s : ℝ) * (n : ℝ)) :=
      two_thirds_lt_log_two.le.trans (Real.log_le_log (by norm_num) hsn2)
    have hlog_nonneg : 0 ≤ Real.log ((s : ℝ) * (n : ℝ)) := by linarith
    have hn_rip :
        (n : ℝ) ≥ 24 * ε⁻¹ ^ 2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) * Real.log (s * n) := by
      have hκ_sq : 1 ≤ (‖Z_true‖ / Z_true.minPosSingularValue) ^ 2 := by nlinarith
      have hμ₀_sq : μ₀ ≤ μ₀ ^ 2 := by nlinarith
      have hs_sq : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
      have hr_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      have hlog_sq :
          24 * Real.log ((s : ℝ) * (n : ℝ)) ≤
            65536 * (Real.log ((s : ℝ) * (n : ℝ))) ^ 2 := by
        nlinarith
      have hbase_nonneg : 0 ≤ ε⁻¹ ^ 2 * μ₁ := by positivity
      calc 24 * ε⁻¹ ^ 2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) * Real.log (s * n)
          = (ε⁻¹ ^ 2 * μ₁) * (μ₀ * (s : ℝ) * (r : ℝ)) * (24 * Real.log ((s : ℝ) * (n : ℝ))) := by
            ring
        _ ≤ (ε⁻¹ ^ 2 * μ₁) * ((‖Z_true‖ / Z_true.minPosSingularValue) ^ 2 *
              (μ₀ ^ 2 * (s : ℝ) ^ 2 * (r : ℝ) ^ 2)) *
              (65536 * (Real.log ((s : ℝ) * (n : ℝ))) ^ 2) := by
            have h1 : μ₀ * (s : ℝ) * (r : ℝ) ≤ μ₀ ^ 2 * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 :=
              mul_le_mul (mul_le_mul hμ₀_sq hs_sq (Nat.cast_nonneg s) (sq_nonneg μ₀))
                hr_sq (Nat.cast_nonneg r) (by positivity)
            have h2 :
                μ₀ * (s : ℝ) * (r : ℝ) ≤
                  (‖Z_true‖ / Z_true.minPosSingularValue) ^ 2 *
                    (μ₀ ^ 2 * (s : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
              nlinarith [show 0 ≤ μ₀ ^ 2 * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 by positivity]
            refine mul_le_mul (mul_le_mul_of_nonneg_left h2 hbase_nonneg) hlog_sq
              (by positivity) (by positivity)
        _ = 65536 * ε⁻¹ ^ 2 * (‖Z_true‖ / Z_true.minPosSingularValue) ^ 2 * μ₀ ^ 2 * μ₁ *
              (s : ℝ) ^ 2 * (r : ℝ) ^ 2 * (Real.log (s * n)) ^ 2 := by ring
        _ ≤ (n : ℝ) := by
            have hn_bound' := hn_bound
            dsimp only at hn_bound'
            rwa [hZ_true_def] at hn_bound'
    let E_bdd : Set Ω := {ω | ∀ j : Fin n, ∀ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀}
    let E_rip : Set Ω := {ω | ∀ H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ,
      Matrix.matrixFrobNorm
          (tangentSensingDeviation s n n₁ n₂ hn (fun j ↦ B j ω) Z_true H) ≤
        ε * Matrix.matrixFrobNorm H}
    let δ : ℝ := Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))
    let E_init : Set Ω := {ω |
      Matrix.matrixFrobNorm
          (vhlFihtInitZ s n n₁ n₂ hn (fun j ↦ B j ω)
            (sensingOp (fun j ↦ B j ω) X_true) r - Z_true) ≤ δ}
    have hE_bdd : μ.real (E_bddᶜ) = 0 := by
      have hfin : ∀ s' : Finset (Fin n),
          μ.real {ω | ¬ ∀ j ∈ s', ∀ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀} = 0 := by
        intro s'
        classical
        induction s' using Finset.induction with
        | empty =>
          have hemp :
              ({ω | ¬ ∀ j ∈ (∅ : Finset (Fin n)),
                ∀ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀} : Set Ω) = ∅ := by
            ext ω; simp
          rw [hemp]
          simp
        | @insert a s'' ha ih =>
          have hsub :
              ({ω | ¬ ∀ j ∈ insert a s'', ∀ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀} : Set Ω) ⊆
                {ω | ¬ ∀ ℓ : Fin s, ‖(B a ω).ofLp ℓ‖ ^ 2 ≤ μ₀} ∪
                  {ω | ¬ ∀ j ∈ s'', ∀ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀} := by
            intro ω hω
            rw [Set.mem_ofPred_eq] at hω
            rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
            by_contra! hnot
            exact hω fun j hj ↦ by
              rcases Finset.mem_insert.mp hj with rfl | hj''
              · exact hnot.1
              · exact hnot.2 j hj''
          have ha0 : μ.real {ω | ¬ ∀ ℓ : Fin s, ‖(B a ω).ofLp ℓ‖ ^ 2 ≤ μ₀} = 0 := by
            rw [measureReal_def, ae_iff.mp (hB.2.2.2.2 a), ENNReal.toReal_zero]
          refine le_antisymm ?_ measureReal_nonneg
          calc μ.real {ω | ¬ ∀ j ∈ insert a s'', ∀ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀}
              ≤ μ.real ({ω | ¬ ∀ ℓ : Fin s, ‖(B a ω).ofLp ℓ‖ ^ 2 ≤ μ₀} ∪
                  {ω | ¬ ∀ j ∈ s'', ∀ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀}) :=
                measureReal_mono hsub
            _ ≤ μ.real {ω | ¬ ∀ ℓ : Fin s, ‖(B a ω).ofLp ℓ‖ ^ 2 ≤ μ₀} +
                  μ.real {ω | ¬ ∀ j ∈ s'', ∀ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀} :=
                measureReal_union_le_prob μ _ _
            _ = 0 := by rw [ha0, ih, add_zero]
      have heq : E_bddᶜ = {ω | ¬ ∀ j ∈ Finset.univ, ∀ ℓ : Fin s, ‖(B j ω).ofLp ℓ‖ ^ 2 ≤ μ₀} := by
        ext ω; simp [E_bdd]
      rw [heq]
      exact hfin Finset.univ
    have hE_rip : μ.real (E_ripᶜ) ≤ 4 * (n : ℝ) ^ (-2 : ℝ) := by
      have hrip_raw := local_rip_prob_bound hn₁ hn₂ hn hs hr hε_pos hε_le1 hB hinc' hn_rip
      rw [hZ_true_def] at hrip_raw
      have heq : E_ripᶜ = {ω | ∃ H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ,
          ε * Matrix.matrixFrobNorm H <
            Matrix.matrixFrobNorm
              (Matrix.lowRankTangentProj Z_true
                (hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn
                  (Matrix.lowRankTangentProj Z_true H)) -
                 hankelNormLift s n n₁ n₂ hn (sensingAdjoint (fun j ↦ B j ω)
                   (sensingOp (fun j ↦ B j ω)
                     (hankelNormAdjoint s n n₁ n₂ hn
                       (Matrix.lowRankTangentProj Z_true H))))))} := by
        ext ω
        simp only [E_rip, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
          tangentSensingDeviation_def]
      rw [heq]
      exact hrip_raw
    have hE_init : μ.real (E_initᶜ) ≤ 8 * (n : ℝ) ^ (-2 : ℝ) := by
      have hinit_raw := spectral_init_prob_bound hn₁ hn₂ hn hs hr hε_pos hε_le1 hB hinc' hn_bound
      dsimp only at hinit_raw
      rw [hZ_true_def] at hinit_raw
      let Z0 : Ω → Matrix (Fin (s * n₁)) (Fin n₂) ℂ := fun ω ↦
        Matrix.bestRankApprox r
          (hankelLift s n n₁ n₂ hn
            (sensingAdjoint (fun j ↦ B j ω) (sensingOp (fun j ↦ B j ω) X_true)))
      have hsub :
          E_initᶜ ⊆
            ({ω | ‖Z0 ω - Z_true‖ ≤ δ ∧ Matrix.matrixFrobNorm (Z0 ω - Z_true) ≤ δ}ᶜ) := by
        intro ω hω
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
        exact fun h ↦ hω h.2
      exact (measureReal_mono hsub).trans hinit_raw
    generalize hE_good_def :
      ({ω | ∀ t : ℕ,
        let y := sensingOp (fun j ↦ B j ω) X_true
        let Z0 := vhlFihtInitZ s n n₁ n₂ hn (fun j ↦ B j ω) y r
        Matrix.matrixFrobNorm
            (vhlFihtIterZ s n n₁ n₂ hn (fun j ↦ B j ω) y r t - Z_true) ≤
          (1 / 2) ^ t * Matrix.matrixFrobNorm (Z0 - Z_true) ∧
        Matrix.matrixFrobNorm
            (vhlFihtIterX s n n₁ n₂ hn (fun j ↦ B j ω) y r t - X_true) ≤
          (1 / 2) ^ t * Matrix.matrixFrobNorm (Z0 - Z_true)} : Set Ω) = E_good
    have hmain_sub : E_goodᶜ ⊆ E_bddᶜ ∪ E_ripᶜ ∪ E_initᶜ := by
      intro ω hω
      rw [← hE_good_def, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
      rw [Set.mem_union, Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff, Set.mem_compl_iff]
      by_contra! hgood
      rcases hgood with ⟨⟨hbdd_ω, hrip_ω⟩, hinit_ω⟩
      exact hω (vhlFiht_deterministic_convergence s n n₁ n₂ hn hn₁ hn₂ (fun j ↦ B j ω)
        X_true Z_true hZ_true_def.symm r hr hZ_rank ε μ₀ hε_pos hε_le (zero_le_one.trans hμ₀)
        hμs hbdd_ω hrip_ω hinit_ω)
    calc μ.real (E_goodᶜ)
        ≤ μ.real (E_bddᶜ ∪ E_ripᶜ ∪ E_initᶜ) := measureReal_mono hmain_sub
      _ ≤ μ.real (E_bddᶜ ∪ E_ripᶜ) + μ.real (E_initᶜ) :=
          measureReal_union_le_prob μ (E_bddᶜ ∪ E_ripᶜ) (E_initᶜ)
      _ ≤ (μ.real (E_bddᶜ) + μ.real (E_ripᶜ)) + μ.real (E_initᶜ) :=
          add_le_add_left (measureReal_union_le_prob μ (E_bddᶜ) (E_ripᶜ)) (μ.real (E_initᶜ))
      _ ≤ (0 + 4 * (n : ℝ) ^ (-2 : ℝ)) + 8 * (n : ℝ) ^ (-2 : ℝ) :=
          add_le_add (add_le_add hE_bdd.le hE_rip) hE_init
      _ = 12 * (n : ℝ) ^ (-2 : ℝ) := by ring

end StochasticConvergence

end Papers.arxiv_2109_11414

end
