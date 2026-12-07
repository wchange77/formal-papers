module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, H. Lexie Yang, Stefan
   Schnake, "Dynamical Low-Rank Compression of Neural Networks with Robustness under Adversarial
   Attacks", arXiv:2505.08022 (v1), https://arxiv.org/abs/2505.08022. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Papers.arxiv_2505_08022.ConditionNumber
public import Papers.arxiv_2505_08022.Gradient

import Mathlib.Tactic.NormNum

/-!
# Rank-Adaptive Robust Dynamical Low-Rank Training Scheme

This module formalizes Section 5 (`\label{sec:robustdlrt}`, `\label{alg_efficient_TDLRT}`,
`\label{eq_basis_augmentation}`, `\label{eq_coeff_update}`, `output.tex:349-424`,
`algs/main_algo.tex`, Figure 3 `\label{fig_manifold}`) of Schotthöfer, Yang, and Schnake
(`arXiv:2505.08022v1`):

- **Basis augmentation (`exists_augmented_basis_factor`)**: real column-space QR
  orthonormalization (`Matrix.exists_real_colSpace_factor`) of `Matrix.concatCols U G_U`,
  establishing `HasOrthonormalBasisSpan Q U` (`Qᵀ * Q = 1` and `Q * (Qᵀ * U) = U`).
- **Exact re-representation (`augmented_reconstruct_eq`)**:
  $\widehat{U}\widehat{S}_0\widehat{V}^\top = U S V^\top$ for
  $\widehat{S}_0 = \widehat{U}^\top U S V^\top \widehat{V}$.
- **Vanishing Stiefel variation (`hasDerivAt_regularizer_stiefel_curve`)**: along any curve on the
  Stiefel manifold $U(t)^\top U(t) = I_r$, $V(t)^\top V(t) = I_r$, $\mathcal{R}(U(t) S V(t)^\top)$
  has time derivative `0` (`output.tex:390`).
- **Galerkin projection and pullback gradient (`galerkin_projection_orthogonal`,
  `hasGradientAt_pullback_factors`, `gradient_pullback_factors_eq`)**:
  $\nabla_{\widehat{S}}\mathcal{L}(\widehat{U}\widehat{S}\widehat{V}^\top) =
  \widehat{U}^\top \nabla_W \mathcal{L}(\widehat{U}\widehat{S}\widehat{V}^\top)\widehat{V}$
  (`output.tex:401`, `\label{fig_manifold}`).
- **Regularized latent updates and thresholded SVD truncation (`latentCoeffStep`,
  `latentCoeffTrain`, `latentCoeffStep_galerkin_eq`, `exists_svd_truncation_factors`,
  `truncSvdTol_of_factor_rank_le`, `truncation_pinvL2CondNumber_eq`)**: regularized inner updates
  (`\label{eq_coeff_update}`) and adaptive SVD retraction (`Matrix.truncSvdTol`,
  `Matrix.truncatedSVD`).

## Main declarations

- `Papers.«arxiv-2505.08022».HasOrthonormalBasisSpan`,
  `Papers.«arxiv-2505.08022».exists_augmented_basis_factor`
- `Papers.«arxiv-2505.08022».initAugmentedCoeff`,
  `Papers.«arxiv-2505.08022».augmented_reconstruct_eq`
- `Papers.«arxiv-2505.08022».hasDerivAt_regularizer_stiefel_curve`
- `Papers.«arxiv-2505.08022».galerkin_projection_orthogonal`,
  `Papers.«arxiv-2505.08022».hasGradientAt_pullback_factors`,
  `Papers.«arxiv-2505.08022».gradient_pullback_factors_eq`
- `Papers.«arxiv-2505.08022».latentCoeffStep`,
  `Papers.«arxiv-2505.08022».latentCoeffTrain`,
  `Papers.«arxiv-2505.08022».latentCoeffStep_galerkin_eq`
- `Papers.«arxiv-2505.08022».truncation_isOrthonormalCols_mul`,
  `Papers.«arxiv-2505.08022».truncSvdTol_of_factor_rank_le`,
  `Papers.«arxiv-2505.08022».exists_svd_truncation_factors`,
  `Papers.«arxiv-2505.08022».truncation_pinvL2CondNumber_eq`

## Source correspondence

- `output.tex` and `algs/main_algo.tex` (`arXiv:2505.08022v1`):
  - Section 5, Equation (6) (`\label{eq_basis_augmentation}`, lines 379–398) and Algorithm 1
    (`\label{alg_efficient_TDLRT}`, lines 11–14): `HasOrthonormalBasisSpan`,
    `exists_augmented_basis_factor`, `initAugmentedCoeff`, `augmented_reconstruct_eq`,
    `hasDerivAt_regularizer_stiefel_curve`.
  - Section 5, Equation (8) (`\label{eq_coeff_update}`, lines 399–406), Figure 3
    (`\label{fig_manifold}`), and Algorithm 1 (lines 21–28): `galerkin_projection_orthogonal`,
    `hasGradientAt_pullback_factors`, `gradient_pullback_factors_eq`, `latentCoeffStep`,
    `latentCoeffTrain`, `latentCoeffStep_galerkin_eq`.
  - Section 5, Truncation (lines 407–411) and Algorithm 1 (lines 32–38):
    `truncation_isOrthonormalCols_mul`, `truncSvdTol_of_factor_rank_le`,
    `exists_svd_truncation_factors`, `truncation_pinvL2CondNumber_eq`.
-/

public section

namespace Papers.arxiv_2505_08022

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section RobustDLRT

/-- Matrix `Q : Matrix (Fin n) (Fin k) ℝ` has orthonormal columns (`Qᵀ * Q = 1`) whose column
space contains every column of `U : Matrix (Fin n) (Fin r) ℝ`, expressed identically as
`Q * (Qᵀ * U) = U`. -/
def HasOrthonormalBasisSpan {n k r : ℕ} (Q : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  Q.IsOrthonormalCols ∧ Q * (Qᵀ * U) = U

theorem hasOrthonormalBasisSpan_def {n k r : ℕ} (Q : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) :
    HasOrthonormalBasisSpan Q U ↔ Q.IsOrthonormalCols ∧ Q * (Qᵀ * U) = U := by rfl

/-- Exact algebraic basis-augmentation existence: for any current basis
`U : Matrix (Fin n) (Fin r) ℝ` and gradient direction `G_U : Matrix (Fin n) (Fin r) ℝ`,
column-space orthonormalization of the horizontal concatenation `Matrix.concatCols U G_U` produces
an orthonormal-column matrix `Q` whose column span contains both `U` and `G_U`, with
`k = (Matrix.concatCols U G_U).rank ≤ 2 * r`. -/
theorem exists_augmented_basis_factor {n r : ℕ} (U G_U : Matrix (Fin n) (Fin r) ℝ) :
    ∃ (Q : Matrix (Fin n) (Fin (Matrix.concatCols U G_U).rank) ℝ),
      HasOrthonormalBasisSpan Q U ∧
      HasOrthonormalBasisSpan Q G_U ∧
      (Matrix.concatCols U G_U).rank ≤ 2 * r := by
  let M : Matrix (Fin n) (Fin (r + r)) ℝ := Matrix.concatCols U G_U
  obtain ⟨Q, R, hQ_orth, hM_eq⟩ := Matrix.exists_real_colSpace_factor M
  have hcoeff : Qᵀ * M = R := hQ_orth.transpose_mul_of_eq_mul hM_eq
  have hQR : Q * (Qᵀ * M) = M := by
    calc
      Q * (Qᵀ * M) = Q * R := by rw [hcoeff]
      _ = M := hM_eq.symm
  have hU_rec : Q * (Qᵀ * U) = U := by
    ext i j
    let j' : Fin (r + r) := ⟨j.1, by omega⟩
    have hj' : j'.1 < r := j.2
    have hcol := congr_fun (congr_fun hQR i) j'
    have hM_ij : M i j' = U i j := Matrix.concatCols_apply_lt U G_U i hj'
    rw [hM_ij] at hcol
    rw [← hcol, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    exact (Matrix.concatCols_apply_lt U G_U l hj').symm
  have hG_rec : Q * (Qᵀ * G_U) = G_U := by
    ext i j
    let j' : Fin (r + r) := ⟨r + j.1, by omega⟩
    have hj' : r ≤ j'.1 := Nat.le_add_right r j.1
    have hcol := congr_fun (congr_fun hQR i) j'
    have hM_ij : M i j' = G_U i j := by
      have hnlt : ¬ (j'.1 < r) := Nat.not_lt.mpr hj'
      simp only [M, Matrix.concatCols_apply, dite_eq_right hnlt]
      congr 1; exact Fin.ext (by simp [j'])
    rw [hM_ij] at hcol
    rw [← hcol, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    have hnlt : ¬ (j'.1 < r) := Nat.not_lt.mpr hj'
    simp only [M, Matrix.concatCols_apply, dite_eq_right hnlt]
    congr 1; exact Fin.ext (by simp [j'])
  have hrank : M.rank ≤ 2 * r := by
    calc
      M.rank ≤ Fintype.card (Fin (r + r)) := M.rank_le_card_width
      _ = r + r := Fintype.card_fin (r + r)
      _ = 2 * r := by ring
  exact ⟨Q, ⟨hQ_orth, hU_rec⟩, ⟨hQ_orth, hG_rec⟩, hrank⟩

/-- Augmented latent coefficient initialization
$\widehat{S}_0 = \widehat{U}^\top U S V^\top \widehat{V}$. -/
def initAugmentedCoeff {n r kU kV : ℕ}
    (U_hat : Matrix (Fin n) (Fin kU) ℝ) (V_hat : Matrix (Fin n) (Fin kV) ℝ)
    (U V : Matrix (Fin n) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin kU) (Fin kV) ℝ :=
  U_hatᵀ * U * S * Vᵀ * V_hat

theorem initAugmentedCoeff_def {n r kU kV : ℕ}
    (U_hat : Matrix (Fin n) (Fin kU) ℝ) (V_hat : Matrix (Fin n) (Fin kV) ℝ)
    (U V : Matrix (Fin n) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ) :
    initAugmentedCoeff U_hat V_hat U V S = U_hatᵀ * U * S * Vᵀ * V_hat := by rfl

/-- **Exact low-rank representation preservation under basis augmentation**: whenever
$\mathrm{range}(U) \subseteq \mathrm{range}(\widehat{U})$ and
$\mathrm{range}(V) \subseteq \mathrm{range}(\widehat{V})$, the augmented weight equals the original
weight: $\widehat{U} \widehat{S}_0 \widehat{V}^\top = U S V^\top$. -/
theorem augmented_reconstruct_eq {n r kU kV : ℕ}
    {U_hat : Matrix (Fin n) (Fin kU) ℝ} {V_hat : Matrix (Fin n) (Fin kV) ℝ}
    {U V : Matrix (Fin n) (Fin r) ℝ} (S : Matrix (Fin r) (Fin r) ℝ)
    (hU : U_hat * (U_hatᵀ * U) = U) (hV : V_hat * (V_hatᵀ * V) = V) :
    U_hat * initAugmentedCoeff U_hat V_hat U V S * V_hatᵀ = U * S * Vᵀ := by
  have hVt : (Vᵀ * V_hat) * V_hatᵀ = Vᵀ := by
    have htr := congrArg Matrix.transpose hV
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using htr
  rw [initAugmentedCoeff_def]
  calc
    U_hat * (U_hatᵀ * U * S * Vᵀ * V_hat) * V_hatᵀ
      = (U_hat * (U_hatᵀ * U)) * S * ((Vᵀ * V_hat) * V_hatᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = U * S * Vᵀ := by rw [hU, hVt]

/-- **Vanishing Stiefel-manifold basis derivatives of the regularizer**: along any curves
`U, V : ℝ → Matrix (Fin n) (Fin r) ℝ` remaining on the Stiefel manifold `(U t).IsOrthonormalCols`
and `(V t).IsOrthonormalCols` (`n > 0`, `r > 0`), the function
`t ↦ robustnessRegularizer (U t * S * (V t)ᵀ)` is constant and therefore has derivative `0`
everywhere. -/
theorem hasDerivAt_regularizer_stiefel_curve {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (U V : ℝ → Matrix (Fin n) (Fin r) ℝ)
    (hU : ∀ t : ℝ, (U t).IsOrthonormalCols)
    (hV : ∀ t : ℝ, (V t).IsOrthonormalCols)
    (S : Matrix (Fin r) (Fin r) ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ robustnessRegularizer (U s * S * (V s)ᵀ)) 0 t := by
  have hconst : ∀ s : ℝ,
      robustnessRegularizer (U s * S * (V s)ᵀ) =
        Real.sqrt (robustnessRegularizer S ^ 2 + (1 / (r : ℝ) - 1 / (n : ℝ)) * ‖S‖ ^ 4) :=
    fun s ↦ by
      have hsq := robustnessRegularizerSq_orthonormal_embed hn hr
        (Matrix.isOrthonormalCols_iff.mp (hU s))
        (Matrix.isOrthonormalCols_iff.mp (hV s)) S
      rw [← hsq, Real.sqrt_sq (robustnessRegularizer_nonneg _)]
  have hfun : (fun s ↦ robustnessRegularizer (U s * S * (V s)ᵀ)) =
      fun _ ↦ Real.sqrt (robustnessRegularizer S ^ 2 +
        (1 / (r : ℝ) - 1 / (n : ℝ)) * ‖S‖ ^ 4) := funext hconst
  rw [hfun]
  exact hasDerivAt_const t _

/-- **Galerkin orthogonal projection onto the latent space**: for orthonormal-column bases `U_hat`
and `V_hat`, the latent projection `P_S(G) = U_hat * (U_hatᵀ * G * V_hat) * V_hatᵀ` satisfies the
Galerkin orthogonality condition `⟪G - P_S(G), U_hat * Z * V_hatᵀ⟫_ℝ = 0` for every `Z` in the
latent space. -/
theorem galerkin_projection_orthogonal {n kU kV : ℕ}
    {U_hat : Matrix (Fin n) (Fin kU) ℝ} {V_hat : Matrix (Fin n) (Fin kV) ℝ}
    (hU : U_hat.IsOrthonormalCols) (hV : V_hat.IsOrthonormalCols)
    (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin kU) (Fin kV) ℝ) :
    ⟪G - U_hat * (U_hatᵀ * G * V_hat) * V_hatᵀ, U_hat * Z * V_hatᵀ⟫_ℝ = 0 := by
  have hproj_in : ⟪U_hat * (U_hatᵀ * G * V_hat) * V_hatᵀ, U_hat * Z * V_hatᵀ⟫_ℝ =
      ⟪G, U_hat * Z * V_hatᵀ⟫_ℝ := by
    calc
      ⟪U_hat * (U_hatᵀ * G * V_hat) * V_hatᵀ, U_hat * Z * V_hatᵀ⟫_ℝ
        = ⟪U_hat * (U_hatᵀ * G * V_hat), U_hat * Z * V_hatᵀ * V_hat⟫_ℝ := by
            rw [frobenius_inner_mul_right, Matrix.transpose_transpose]
      _ = ⟪U_hatᵀ * G * V_hat, U_hatᵀ * (U_hat * Z * (V_hatᵀ * V_hat))⟫_ℝ := by
            rw [frobenius_inner_mul_left, Matrix.mul_assoc (U_hat * Z)]
      _ = ⟪U_hatᵀ * G * V_hat, Z⟫_ℝ := by
            rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one, ← Matrix.mul_assoc,
              Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul]
      _ = ⟪U_hatᵀ * G, Z * V_hatᵀ⟫_ℝ := by
            rw [frobenius_inner_mul_right]
      _ = ⟪G, U_hat * (Z * V_hatᵀ)⟫_ℝ := by
            rw [frobenius_inner_mul_left, Matrix.transpose_transpose]
      _ = ⟪G, U_hat * Z * V_hatᵀ⟫_ℝ := by rw [Matrix.mul_assoc]
  rw [inner_sub_left, hproj_in, sub_self]

/-- **Frobenius chain-rule pullback gradient onto the latent subspace**: for any fixed factor
matrices `U_hat : Matrix (Fin m) (Fin kU) ℝ` and `V_hat : Matrix (Fin n) (Fin kV) ℝ`, if a full
loss `L : Matrix (Fin m) (Fin n) ℝ → ℝ` has Frobenius gradient `G` at `U_hat * S * V_hatᵀ`, then
the pulled-back latent loss `Z ↦ L (U_hat * Z * V_hatᵀ)` has Frobenius gradient
`U_hatᵀ * G * V_hat` at `S`. -/
theorem hasGradientAt_pullback_factors {m n kU kV : ℕ}
    (U_hat : Matrix (Fin m) (Fin kU) ℝ) (V_hat : Matrix (Fin n) (Fin kV) ℝ)
    {L : Matrix (Fin m) (Fin n) ℝ → ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix (Fin kU) (Fin kV) ℝ}
    (hL : HasGradientAt L G (U_hat * S * V_hatᵀ)) :
    HasGradientAt (fun Z ↦ L (U_hat * Z * V_hatᵀ)) (U_hatᵀ * G * V_hat) S := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero] at hL ⊢
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  let C : ℝ := ‖U_hat‖ * ‖V_hat‖ + 1
  have hC_pos : 0 < C := by positivity
  have hε' : 0 < ε / C := div_pos hε hC_pos
  have hL_bound := hL.bound hε'
  rw [Metric.eventually_nhds_iff] at hL_bound
  obtain ⟨δ, hδ_pos, hδ⟩ := hL_bound
  let η : ℝ := δ / C
  have hη_pos : 0 < η := div_pos hδ_pos hC_pos
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin kU) (Fin kV) ℝ) hη_pos] with H hH
  rw [mem_ball_zero_iff] at hH
  have hnorm_USH : ‖U_hat * H * V_hatᵀ‖ ≤ (‖U_hat‖ * ‖V_hat‖) * ‖H‖ := by
    calc
      ‖U_hat * H * V_hatᵀ‖ ≤ ‖U_hat * H‖ * ‖V_hatᵀ‖ := frobenius_norm_mul_le _ _
      _ ≤ (‖U_hat‖ * ‖H‖) * ‖V_hat‖ := by
          rw [Matrix.frobenius_norm_transpose]
          exact mul_le_mul_of_nonneg_right (frobenius_norm_mul_le U_hat H) (norm_nonneg V_hat)
      _ = (‖U_hat‖ * ‖V_hat‖) * ‖H‖ := by ring
  have hCH : (‖U_hat‖ * ‖V_hat‖) * ‖H‖ ≤ C * ‖H‖ := by
    dsimp [C]
    nlinarith [norm_nonneg H]
  have hdist : dist (U_hat * H * V_hatᵀ) 0 < δ := by
    rw [dist_zero_right]
    have hlt : C * ‖H‖ < C * η := mul_lt_mul_of_pos_left hH hC_pos
    have hCη : C * η = δ := by
      dsimp [η]
      field_simp [hC_pos.ne']
    exact (hnorm_USH.trans hCH).trans_lt (hlt.trans_eq hCη)
  have hstep := hδ hdist
  have hadd : U_hat * (S + H) * V_hatᵀ = U_hat * S * V_hatᵀ + U_hat * H * V_hatᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul]
  have hadj : ⟪U_hatᵀ * G * V_hat, H⟫_ℝ = ⟪G, U_hat * H * V_hatᵀ⟫_ℝ := by
    calc
      ⟪U_hatᵀ * G * V_hat, H⟫_ℝ
        = ⟪U_hatᵀ * G, H * V_hatᵀ⟫_ℝ := frobenius_inner_mul_right _ _ _
      _ = ⟪G, U_hat * (H * V_hatᵀ)⟫_ℝ := by
          rw [frobenius_inner_mul_left, Matrix.transpose_transpose]
      _ = ⟪G, U_hat * H * V_hatᵀ⟫_ℝ := by rw [Matrix.mul_assoc]
  rw [hadd, hadj]
  calc
    ‖L (U_hat * S * V_hatᵀ + U_hat * H * V_hatᵀ) - L (U_hat * S * V_hatᵀ) -
        ⟪G, U_hat * H * V_hatᵀ⟫_ℝ‖
      ≤ (ε / C) * ‖U_hat * H * V_hatᵀ‖ := hstep
    _ ≤ (ε / C) * (C * ‖H‖) :=
        mul_le_mul_of_nonneg_left (hnorm_USH.trans hCH) hε'.le
    _ = ε * ‖H‖ := by
        field_simp [hC_pos.ne']

/-- `gradient` form of the Frobenius pullback identity: whenever `L` admits a Frobenius gradient at
`U_hat * S * V_hatᵀ`, `gradient (fun Z ↦ L (U_hat * Z * V_hatᵀ)) S =
U_hatᵀ * gradient L (U_hat * S * V_hatᵀ) * V_hat`. -/
theorem gradient_pullback_factors_eq {m n kU kV : ℕ}
    (U_hat : Matrix (Fin m) (Fin kU) ℝ) (V_hat : Matrix (Fin n) (Fin kV) ℝ)
    {L : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {S : Matrix (Fin kU) (Fin kV) ℝ}
    (hL : ∃ G, HasGradientAt L G (U_hat * S * V_hatᵀ)) :
    gradient (fun Z ↦ L (U_hat * Z * V_hatᵀ)) S =
      U_hatᵀ * gradient L (U_hat * S * V_hatᵀ) * V_hat := by
  rcases hL with ⟨G, hG⟩
  rw [hG.gradient]
  exact (hasGradientAt_pullback_factors U_hat V_hat hG).gradient

/-- Single regularized latent coefficient update step
`S_{s+1} = S_s - λ • gradL S_s - β • gradRegularizer S_s`. -/
noncomputable def latentCoeffStep {k : ℕ} (lam β : ℝ)
    (gradL : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  S - lam • gradL S - β • gradRegularizer S

theorem latentCoeffStep_def {k : ℕ} (lam β : ℝ)
    (gradL : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) :
    latentCoeffStep lam β gradL S = S - lam • gradL S - β • gradRegularizer S := by rfl

/-- Multi-step latent coefficient training loop of length `s_*`. -/
noncomputable def latentCoeffTrain {k : ℕ} (lam β : ℝ)
    (gradL : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ) :
    ℕ → Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ
  | 0, S => S
  | s + 1, S => latentCoeffStep lam β gradL (latentCoeffTrain lam β gradL s S)

@[simp]
theorem latentCoeffTrain_zero {k : ℕ} (lam β : ℝ)
    (gradL : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) :
    latentCoeffTrain lam β gradL 0 S = S := by rfl

@[simp]
theorem latentCoeffTrain_succ {k : ℕ} (lam β : ℝ)
    (gradL : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (s : ℕ) (S : Matrix (Fin k) (Fin k) ℝ) :
    latentCoeffTrain lam β gradL (s + 1) S =
      latentCoeffStep lam β gradL (latentCoeffTrain lam β gradL s S) := by rfl

/-- For any full-matrix loss `L` admitting a Frobenius gradient at `U_hat * S * V_hatᵀ`, the latent
gradient step driven by `gradient (fun Z ↦ L (U_hat * Z * V_hatᵀ))` equals the Galerkin-projected
update `S - λ • (U_hatᵀ * gradient L (U_hat * S * V_hatᵀ) * V_hat) - β • gradRegularizer S`. -/
theorem latentCoeffStep_galerkin_eq {n k : ℕ} (lam β : ℝ)
    (U_hat V_hat : Matrix (Fin n) (Fin k) ℝ)
    {L : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ}
    (hL : ∃ G, HasGradientAt L G (U_hat * S * V_hatᵀ)) :
    latentCoeffStep lam β (gradient (fun Z ↦ L (U_hat * Z * V_hatᵀ))) S =
      S - lam • (U_hatᵀ * gradient L (U_hat * S * V_hatᵀ) * V_hat) -
        β • gradRegularizer S := by
  rw [latentCoeffStep_def, gradient_pullback_factors_eq U_hat V_hat hL]

/-- Truncated basis updates `U_new = U_hat * P_r1` preserve orthonormal columns whenever
`U_hat` and `P_r1` have orthonormal columns. -/
theorem truncation_isOrthonormalCols_mul {n k r1 : ℕ}
    {U_hat : Matrix (Fin n) (Fin k) ℝ} {P_r1 : Matrix (Fin k) (Fin r1) ℝ}
    (hU : U_hat.IsOrthonormalCols) (hP : P_r1.IsOrthonormalCols) :
    (U_hat * P_r1).IsOrthonormalCols :=
  hU.mul hP

/-- Rank-threshold truncation `Matrix.truncSvdTol` produces a matrix of rank at most `r1` whenever
every singular value above threshold `tol` lies below index `r1`. -/
theorem truncSvdTol_of_factor_rank_le {k : ℕ} (S_tilde : Matrix (Fin k) (Fin k) ℝ)
    (tol : ℝ) {r1 : ℕ}
    (hlo : ∀ i : ℕ, i < r1 → tol ≤ (Matrix.toEuclideanLin S_tilde).singularValues i)
    (hhi : (Matrix.toEuclideanLin S_tilde).singularValues r1 < tol) :
    (S_tilde.truncSvdTol tol).rank ≤ r1 := by
  rw [Matrix.truncSvdTol_eq_truncatedSVD S_tilde hlo hhi]
  exact Matrix.rank_truncatedSVD_le S_tilde r1

/-- Existence of rank-`r1` SVD truncation factors: given `S_tilde : Matrix (Fin k) (Fin k) ℝ` and
any target rank `r1 ≤ k`, there exist orthonormal-column factors
`P_r1, Q_r1 : Matrix (Fin k) (Fin r1) ℝ` and diagonal `Sigma_r1 : Matrix (Fin r1) (Fin r1) ℝ`
whose diagonal entries are the top `r1` singular values of `S_tilde` such that if every retained
singular value `i < r1` is `≥ tol > 0` and
`(Matrix.toEuclideanLin S_tilde).singularValues r1 < tol`, then
`P_r1 * Sigma_r1 * Q_r1ᵀ = S_tilde.truncSvdTol tol` and
`‖S_tilde - P_r1 * Sigma_r1 * Q_r1ᵀ‖_F^2 = ∑_{j ≥ r1} σ_j(S_tilde)^2`. -/
theorem exists_svd_truncation_factors {k r1 : ℕ} (hr1 : r1 ≤ k)
    (S_tilde : Matrix (Fin k) (Fin k) ℝ)
    {tol : ℝ} (htol_pos : 0 < tol)
    (hlo : ∀ i : ℕ, i < r1 → tol ≤ (Matrix.toEuclideanLin S_tilde).singularValues i)
    (hhi : (Matrix.toEuclideanLin S_tilde).singularValues r1 < tol) :
    ∃ (P_r1 Q_r1 : Matrix (Fin k) (Fin r1) ℝ) (Sigma_r1 : Matrix (Fin r1) (Fin r1) ℝ),
      P_r1.IsOrthonormalCols ∧ Q_r1.IsOrthonormalCols ∧
      Sigma_r1 = Matrix.diagonal (fun i : Fin r1 ↦
        (Matrix.toEuclideanLin S_tilde).singularValues i.1) ∧
      P_r1 * Sigma_r1 * Q_r1ᵀ = S_tilde.truncSvdTol tol ∧
      ‖S_tilde - P_r1 * Sigma_r1 * Q_r1ᵀ‖ ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r1 ≤ (j : ℕ)),
          (Matrix.toEuclideanLin S_tilde).singularValues j ^ 2 := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary S_tilde
  let σ : Fin k → ℝ := fun i ↦ (Matrix.toEuclideanLin S_tilde).singularValues i
  let Um : Matrix (Fin k) (Fin k) ℝ := U
  let Vm : Matrix (Fin k) (Fin k) ℝ := V
  let Qfull : Matrix (Fin k) (Fin k) ℝ := Vmᵀ
  have hUm_orth : Um.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simpa [Um, Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)
  have hQm_orth : Qfull.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
    simpa [Qfull, Vm, Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp V.2)
  let P_r1 : Matrix (Fin k) (Fin r1) ℝ := Um.submatrix id (Fin.castLE hr1)
  let Q_r1 : Matrix (Fin k) (Fin r1) ℝ := Qfull.submatrix id (Fin.castLE hr1)
  let Sigma_r1 : Matrix (Fin r1) (Fin r1) ℝ :=
    Matrix.diagonal (fun i : Fin r1 ↦ (Matrix.toEuclideanLin S_tilde).singularValues i.1)
  have hP_orth : P_r1.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    have hUU := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hUm_orth)
      (Fin.castLE hr1 i)) (Fin.castLE hr1 j)
    simpa [P_r1, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hUU
  have hQ_orth : Q_r1.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    have hQQ := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hQm_orth)
      (Fin.castLE hr1 i)) (Fin.castLE hr1 j)
    simpa [Q_r1, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hQQ
  have hSVD' : S_tilde = Um * Matrix.diagonal σ * Qfullᴴ := by
    simpa [Um, Vm, Qfull, σ, Matrix.conjTranspose_eq_transpose_of_trivial] using hSVD
  have htrunc := Matrix.truncSvdTol_eq_of_svd (A := S_tilde) (U := Um) (V := Qfull) (σ := σ)
    hSVD' (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUm_orth)
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQm_orth)
    (fun i ↦ LinearMap.singularValues_nonneg (Matrix.toEuclideanLin S_tilde) i) tol
  have hPSigmaQ : P_r1 * Sigma_r1 * Q_r1ᵀ = S_tilde.truncSvdTol tol := by
    rw [htrunc]
    have hdiag_full : Um * Matrix.diagonal (fun i : Fin k ↦
        if 0 < σ i ∧ tol ≤ σ i then σ i else 0) * Qfullᴴ = P_r1 * Sigma_r1 * Q_r1ᵀ := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.transpose_apply, P_r1, Q_r1, Sigma_r1, Matrix.submatrix_apply, id_eq]
      have hsub : Finset.univ.image (Fin.castLE hr1) ⊆ (Finset.univ : Finset (Fin k)) :=
        Finset.subset_univ _
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, star_trivial]
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image fun x _ y _ hxy ↦ Fin.castLE_injective hr1 hxy]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_lt : (j : ℕ) < r1 := j.2
        have hj_ge : tol ≤ σ (Fin.castLE hr1 j) := by
          simpa [σ] using hlo j.1 hj_lt
        have hj_pos : 0 < σ (Fin.castLE hr1 j) := lt_of_lt_of_le htol_pos hj_ge
        simp only [hj_pos, hj_ge, and_self, ↓reduceIte]
        rfl
      · intro i _ hi_not
        have hi_ge : r1 ≤ i.1 := by
          by_contra hlt
          exact hi_not (Finset.mem_image.mpr ⟨⟨i.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
        have hi_lt : σ i < tol := by
          have hanti : (Matrix.toEuclideanLin S_tilde).singularValues i.1 ≤
              (Matrix.toEuclideanLin S_tilde).singularValues r1 :=
            (Matrix.toEuclideanLin S_tilde).singularValues_antitone hi_ge
          have hσi : σ i = (Matrix.toEuclideanLin S_tilde).singularValues i.1 := by
            simp [σ]
          rw [hσi]
          exact hanti.trans_lt hhi
        have hnot : ¬ (0 < σ i ∧ tol ≤ σ i) := fun h ↦ not_le_of_gt hi_lt h.2
        simp [hnot]
    exact hdiag_full.symm
  have hnorm : ‖S_tilde - P_r1 * Sigma_r1 * Q_r1ᵀ‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r1 ≤ (j : ℕ)),
        (Matrix.toEuclideanLin S_tilde).singularValues j ^ 2 := by
    rw [hPSigmaQ, Matrix.truncSvdTol_eq_truncatedSVD S_tilde hlo hhi,
      Matrix.frobenius_norm_sub_truncatedSVD_sq S_tilde r1]
    have hmin : min (Fintype.card (Fin k)) (Fintype.card (Fin k)) = k := by
      simp [Fintype.card_fin]
    simp_rw [Finset.sum_filter]
    refine Fintype.sum_equiv (finCongr hmin) _ _ fun j ↦ ?_
    rfl
  exact ⟨P_r1, Q_r1, Sigma_r1, hP_orth, hQ_orth, rfl, hPSigmaQ, hnorm⟩

/-- When truncation yields factorized matrices `U_new = U_hat * P`, `V_new = V_hat * Q`, and
`S_new` with `P, Q` having orthonormal columns, the layer's pseudoinverse Euclidean condition
number `Matrix.pinvL2CondNumber` coincides with `S_new.pinvL2CondNumber`. -/
theorem truncation_pinvL2CondNumber_eq {n k r1 : ℕ}
    {U_hat V_hat : Matrix (Fin n) (Fin k) ℝ}
    {P Q : Matrix (Fin k) (Fin r1) ℝ}
    (hU : U_hat.IsOrthonormalCols) (hV : V_hat.IsOrthonormalCols)
    (hP : P.IsOrthonormalCols) (hQ : Q.IsOrthonormalCols)
    (S_new : Matrix (Fin r1) (Fin r1) ℝ) :
    (open scoped Matrix.Norms.L2Operator in
      ((U_hat * P) * S_new * (V_hat * Q)ᵀ).pinvL2CondNumber) =
      (open scoped Matrix.Norms.L2Operator in S_new.pinvL2CondNumber) := by
  exact pinvL2CondNumber_isometric_embed
    (Matrix.isOrthonormalCols_iff.mp (hU.mul hP))
    (Matrix.isOrthonormalCols_iff.mp (hV.mul hQ))
    S_new

end RobustDLRT

end Papers.arxiv_2505_08022
