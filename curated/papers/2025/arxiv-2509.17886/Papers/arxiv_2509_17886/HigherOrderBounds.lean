module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2509_17886.FirstOrderBound

/-!
# Higher-Order Bhattacharyya Bounds and Curvature-Corrected Jet Refinements

Hilbert-space characterization of higher-order log-likelihood Bhattacharyya bounds, square-root
isometric transfer between $L^2(P_\theta)$ and $L^2(\mu)$, and higher-order jet curvature
refinements from Section 4.1 and Section 4.2 of Sunder Ram Krishnan, *Improving Cramér--Rao Bound
And Its Variants: An Extrinsic Geometry Perspective* (`CRB.tex`,
`arXiv:2509.17886`).

## Main declarations

- **Higher-order score Bhattacharyya matrices and square-root isometric equivalence**:
  `Papers.arxiv_2509_17886.scoreGram`, `Papers.arxiv_2509_17886.scoreCrossVec`,
  `Papers.arxiv_2509_17886.bhattacharyyaMatrix`,
  `Papers.arxiv_2509_17886.scoreBound_eq_quadForm`,
  `Papers.arxiv_2509_17886.variance_ge_scoreBound`,
  `Papers.arxiv_2509_17886.det_bhattacharyyaMatrix_eq`,
  `Papers.arxiv_2509_17886.centeredErrorLp_mem_scoreSubspace_iff_det_eq_zero`,
  `Papers.arxiv_2509_17886.inv_bhattacharyyaMatrix_inl_inl`,
  `Papers.arxiv_2509_17886.scoreBound_mono`,
  `Papers.arxiv_2509_17886.scoreBound_eq_variance_of_mem`,
  `Papers.arxiv_2509_17886.scoreBound_one_eq_inv_rawFisherInfo`,
  `Papers.arxiv_2509_17886.inner_scoreLp_eq_inner_scoreImageLp`,
  `Papers.arxiv_2509_17886.inner_centeredErrorLp_scoreLp_eq_inner_ambient`,
  `Papers.arxiv_2509_17886.scoreBound_eq_scoreImageBound`.
- **Higher-order jet curvature-corrected bounds**:
  `Papers.arxiv_2509_17886.jetSubspace_succ_eq_sup_curvatureSpan`,
  `Papers.arxiv_2509_17886.curvCorrectedBound_eq_jetBound_succ`,
  `Papers.arxiv_2509_17886.jetBound_succ_sub_jetBound_eq`,
  `Papers.arxiv_2509_17886.jetBound_mono`,
  `Papers.arxiv_2509_17886.variance_ge_curvCorrectedBound`,
  `Papers.arxiv_2509_17886.variance_eq_curvCorrectedBound_iff`,
  `Papers.arxiv_2509_17886.jetBound_eq_quadForm`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 4.1:
  `scoreGram`, `scoreCrossVec`, `bhattacharyyaMatrix`, `scoreBound_eq_quadForm`,
  `variance_ge_scoreBound`, `det_bhattacharyyaMatrix_eq`,
  `centeredErrorLp_mem_scoreSubspace_iff_det_eq_zero`, `inv_bhattacharyyaMatrix_inl_inl`,
  `scoreBound_mono`, `scoreBound_eq_variance_of_mem`, `scoreBound_one_eq_inv_rawFisherInfo`,
  `inner_scoreLp_eq_inner_scoreImageLp`, `inner_centeredErrorLp_scoreLp_eq_inner_ambient`,
  `scoreBound_eq_scoreImageBound`.
- Section 4.2:
  `curvCorrectedBound_eq_jetBound_succ`, `jetBound_succ_sub_jetBound_eq`, `jetBound_mono`,
  `variance_ge_curvCorrectedBound`, `variance_eq_curvCorrectedBound_iff`,
  `jetBound_one_eq_scoreImageBound_one`, `jetBound_eq_quadForm`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Submodule

private lemma starProjection_congr_high {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U W : Submodule ℝ H} [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hUW : U = W) (z : H) : U.starProjection z = W.starProjection z :=
  U.eq_starProjection_of_mem_of_inner_eq_zero (hUW ▸ W.starProjection_apply_mem z)
    fun w hw ↦ W.starProjection_inner_eq_zero z w (hUW ▸ hw)

private lemma starProjection_eq_map_of_map_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {V₁ : Submodule ℝ H₁} {V₂ : Submodule ℝ H₂}
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (hV : V₁.map e.toLinearEquiv.toLinearMap = V₂) (z : H₁) :
    V₂.starProjection (e z) = e (V₁.starProjection z) := by
  refine V₂.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [← hV]
    exact Submodule.mem_map_of_mem (V₁.starProjection_apply_mem z)
  · intro w hw
    rw [← hV] at hw
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
    change ⟪e z - e (V₁.starProjection z), e u⟫_ℝ = 0
    rw [← map_sub, e.inner_map_map]
    exact V₁.starProjection_inner_eq_zero z u hu

/-! ### Section 4.1: Higher-order Bhattacharyya bounds and square-root isometry -/

section ScoreBhattacharyyaBounds
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The raw-score Gram matrix $G^Y(\theta) \in \mathbb{R}^{m \times m}$ in $L^2(P_\theta)$ with
entries $G^Y_{ij} = \langle Y_{i+1}, Y_{j+1} \rangle_\theta$. -/
def scoreGram (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.gram ℝ (scoreTuple μ f m θ)

/-- Definitional equation for `scoreGram`. -/
theorem scoreGram_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    scoreGram μ f m θ = Matrix.gram ℝ (scoreTuple μ f m θ) := by rfl

/-- Entrywise evaluation of `scoreGram`. -/
@[simp, grind =]
theorem scoreGram_apply (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) (i j : Fin m) :
    scoreGram μ f m θ i j = ⟪scoreLp μ f (i.val + 1) θ, scoreLp μ f (j.val + 1) θ⟫_ℝ := by
  rw [scoreGram_def, Matrix.gram_apply, scoreTuple_apply, scoreTuple_apply]

/-- The cross-covariance vector $b(\theta) \in \mathbb{R}^m$ with entries
$b_i = \langle Z_0, Y_{i+1} \rangle_\theta$ in $L^2(P_\theta)$. -/
def scoreCrossVec (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) : Fin m → ℝ :=
  Matrix.gramCrossVec (scoreTuple μ f m θ) (centeredErrorLp μ f T θ)

/-- Definitional equation for `scoreCrossVec`. -/
theorem scoreCrossVec_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    scoreCrossVec μ f T m θ =
      Matrix.gramCrossVec (scoreTuple μ f m θ) (centeredErrorLp μ f T θ) := by rfl

/-- Entrywise evaluation of `scoreCrossVec`. -/
@[simp, grind =]
theorem scoreCrossVec_apply (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ)
    (i : Fin m) :
    scoreCrossVec μ f T m θ i = ⟪centeredErrorLp μ f T θ, scoreLp μ f (i.val + 1) θ⟫_ℝ := by
  rw [scoreCrossVec_def, Matrix.gramCrossVec_apply, scoreTuple_apply]

/-- The bordered Bhattacharyya covariance matrix $B^{(m)}(\theta)$ of
$(Z_0, Y_1(\theta), \dots, Y_m(\theta))$ in $L^2(P_\theta)$, indexed by `Unit ⊕ Fin m`. -/
def bhattacharyyaMatrix (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
  Matrix.realBorderedGram (centeredErrorLp μ f T θ) (scoreTuple μ f m θ)

/-- Definitional equation for `bhattacharyyaMatrix`. -/
theorem bhattacharyyaMatrix_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    bhattacharyyaMatrix μ f T m θ =
      Matrix.realBorderedGram (centeredErrorLp μ f T θ) (scoreTuple μ f m θ) := by rfl

/-- Top-left block entry of `bhattacharyyaMatrix`. -/
@[simp, grind =]
theorem bhattacharyyaMatrix_apply_inl_inl (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ)
    (θ : ℝ) (a b : Unit) :
    bhattacharyyaMatrix μ f T m θ (Sum.inl a) (Sum.inl b) = ‖centeredErrorLp μ f T θ‖ ^ 2 := by
  rw [bhattacharyyaMatrix_def, Matrix.realBorderedGram_apply_inl_inl]

/-- Top-left entry of `bhattacharyyaMatrix` equals the estimator variance $\mathrm{Var}_\theta[T]$.
-/
theorem bhattacharyyaMatrix_inl_inl_eq_variance {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T) (m : ℕ) :
    bhattacharyyaMatrix μ f T m θ (Sum.inl ()) (Sum.inl ()) =
      Var[T; densityMeasure μ f θ] := by
  rw [bhattacharyyaMatrix_apply_inl_inl, variance_eq_norm_centeredErrorLp_sq hM hT]

/-- Top-right block entry of `bhattacharyyaMatrix`. -/
@[simp, grind =]
theorem bhattacharyyaMatrix_apply_inl_inr (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ)
    (θ : ℝ) (a : Unit) (j : Fin m) :
    bhattacharyyaMatrix μ f T m θ (Sum.inl a) (Sum.inr j) = scoreCrossVec μ f T m θ j := by
  rw [bhattacharyyaMatrix_def, Matrix.realBorderedGram_apply_inl_inr, scoreCrossVec_def,
    Matrix.gramCrossVec_apply]

/-- Bottom-left block entry of `bhattacharyyaMatrix`. -/
@[simp, grind =]
theorem bhattacharyyaMatrix_apply_inr_inl (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ)
    (θ : ℝ) (i : Fin m) (b : Unit) :
    bhattacharyyaMatrix μ f T m θ (Sum.inr i) (Sum.inl b) = scoreCrossVec μ f T m θ i := by
  rw [bhattacharyyaMatrix_def, Matrix.realBorderedGram_apply_inr_inl, scoreCrossVec_def,
    Matrix.gramCrossVec_apply]

/-- Bottom-right block entry of `bhattacharyyaMatrix`. -/
@[simp, grind =]
theorem bhattacharyyaMatrix_apply_inr_inr (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ)
    (θ : ℝ) (i j : Fin m) :
    bhattacharyyaMatrix μ f T m θ (Sum.inr i) (Sum.inr j) = scoreGram μ f m θ i j := by
  rw [bhattacharyyaMatrix_def, Matrix.realBorderedGram_apply_inr_inr, scoreGram_def,
    Matrix.gram_apply]

/-- Bottom-right submatrix of `bhattacharyyaMatrix` equals `scoreGram`. -/
@[simp, grind =]
theorem bhattacharyyaMatrix_toBlocks₂₂ (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ)
    (θ : ℝ) : (bhattacharyyaMatrix μ f T m θ).toBlocks₂₂ = scoreGram μ f m θ := by
  rw [bhattacharyyaMatrix_def, scoreGram_def, Matrix.realBorderedGram_toBlocks₂₂]

/-- The raw-score Gram matrix $G^Y(\theta)$ is symmetric. -/
theorem isSymm_scoreGram (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    (scoreGram μ f m θ).IsSymm := by
  rw [scoreGram_def]
  exact (Matrix.isHermitian_gram ℝ (scoreTuple μ f m θ)).isSymm

/-- The bordered Bhattacharyya matrix $B^{(m)}(\theta)$ is symmetric. -/
theorem isSymm_bhattacharyyaMatrix (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    (bhattacharyyaMatrix μ f T m θ).IsSymm := by
  rw [bhattacharyyaMatrix_def]
  exact Matrix.isSymm_realBorderedGram _ _

/-- The bordered Bhattacharyya matrix $B^{(m)}(\theta)$ is positive semidefinite. -/
theorem posSemidef_bhattacharyyaMatrix (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ)
    (θ : ℝ) : (bhattacharyyaMatrix μ f T m θ).PosSemidef := by
  rw [bhattacharyyaMatrix_def]
  exact Matrix.posSemidef_realBorderedGram _ _

/-- For linearly independent raw scores $(Y_1, \dots, Y_m)$, the Gram matrix $G^Y(\theta)$ is
positive definite. -/
theorem posDef_scoreGram_of_linearIndependent {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (scoreTuple μ f m θ)) : (scoreGram μ f m θ).PosDef := by
  rw [scoreGram_def]
  exact Matrix.posDef_gram_of_linearIndependent hli

/-- Explicit coordinate expansion of $\mathrm{Proj}^\theta_{\mathcal{T}^Y_m}(Z_0)$ for linearly
independent raw scores:
$\mathrm{Proj}^\theta_{\mathcal{T}^Y_m}(Z_0) = \sum_{k=1}^m ((G^Y)^{-1} b)_k Y_k$. -/
theorem starProjection_scoreSubspace_eq_sum {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (scoreTuple μ f m θ)) (T : Ω → ℝ) :
    (scoreSubspace μ f m θ).starProjection (centeredErrorLp μ f T θ) =
      ∑ k : Fin m, ((scoreGram μ f m θ)⁻¹ *ᵥ scoreCrossVec μ f T m θ) k •
        scoreTuple μ f m θ k := by
  rw [starProjection_congr_high (scoreSubspace_def μ f m θ),
    Submodule.starProjection_span_range_eq_sum hli]
  simp only [Matrix.gramProjCoeff_def, scoreGram_def, scoreCrossVec_def]

/-- Quadratic-form formula for the $m$-th order score Bhattacharyya bound under linear independence
of $(Y_1, \dots, Y_m)$: $\mathcal{B}^{(m)} = b^\top (G^Y)^{-1} b$. -/
theorem scoreBound_eq_quadForm {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (scoreTuple μ f m θ)) (T : Ω → ℝ) :
    scoreBound μ f T m θ =
      scoreCrossVec μ f T m θ ⬝ᵥ (scoreGram μ f m θ)⁻¹ *ᵥ scoreCrossVec μ f T m θ := by
  rw [scoreBound_def, starProjection_congr_high (scoreSubspace_def μ f m θ), scoreCrossVec_def,
    scoreGram_def]
  exact Submodule.norm_starProjection_span_range_sq hli (centeredErrorLp μ f T θ)

/-- Projection variance bound in $L^2(P_\theta)$:
$\mathcal{B}^{(m)} \le \mathrm{Var}_\theta[T]$. -/
theorem scoreBound_le_variance {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ} {T : Ω → ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hT : IsUnbiasedRegularEstimator μ f θ T) (m : ℕ) :
    scoreBound μ f T m θ ≤ Var[T; densityMeasure μ f θ] := by
  rw [scoreBound_def, variance_eq_norm_centeredErrorLp_sq hM hT]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((scoreSubspace μ f m θ).norm_starProjection_apply_le (centeredErrorLp μ f T θ)) 2

/-- Higher-order Bhattacharyya quadratic-form variance lower bound:
$b^\top (G^Y)^{-1} b \le \mathrm{Var}_\theta[T]$. -/
theorem variance_ge_scoreBound {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N m : ℕ} {θ : ℝ} {T : Ω → ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hT : IsUnbiasedRegularEstimator μ f θ T)
    (hli : LinearIndependent ℝ (scoreTuple μ f m θ)) :
    scoreCrossVec μ f T m θ ⬝ᵥ (scoreGram μ f m θ)⁻¹ *ᵥ scoreCrossVec μ f T m θ ≤
      Var[T; densityMeasure μ f θ] := by
  rw [← scoreBound_eq_quadForm hli T]
  exact scoreBound_le_variance hM hT m

/-- Schur-complement determinant factorization of the bordered Bhattacharyya matrix:
$\det B^{(m)} = (\det G^Y) \|Z_0 - \mathrm{Proj}^\theta_{\mathcal{T}^Y_m}(Z_0)\|_\theta^2$. -/
theorem det_bhattacharyyaMatrix_eq {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (scoreTuple μ f m θ)) (T : Ω → ℝ) :
    (bhattacharyyaMatrix μ f T m θ).det =
      (scoreGram μ f m θ).det *
        ‖centeredErrorLp μ f T θ -
          (scoreSubspace μ f m θ).starProjection (centeredErrorLp μ f T θ)‖ ^ 2 := by
  rw [bhattacharyyaMatrix_def, scoreGram_def,
    starProjection_congr_high (scoreSubspace_def μ f m θ)]
  exact Matrix.det_realBorderedGram_eq_det_mul_norm_sub_sq hli (centeredErrorLp μ f T θ)

/-- Schur-complement determinant formula in terms of the variance residual:
$\det B^{(m)} = (\det G^Y) (\mathrm{Var}_\theta[T] - \mathcal{B}^{(m)})$. -/
theorem det_bhattacharyyaMatrix_eq_variance_sub {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N m : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T)
    (hli : LinearIndependent ℝ (scoreTuple μ f m θ)) :
    (bhattacharyyaMatrix μ f T m θ).det =
      (scoreGram μ f m θ).det * (Var[T; densityMeasure μ f θ] - scoreBound μ f T m θ) := by
  rw [bhattacharyyaMatrix_def, Matrix.det_realBorderedGram hli,
    variance_eq_norm_centeredErrorLp_sq hM hT, scoreBound_eq_quadForm hli T, scoreGram_def,
    scoreCrossVec_def]

/-- The centered error lies in $\mathcal{T}^Y_m(\theta)$ if and only if the squared projection
error $\|Z_0 - \mathrm{Proj}^\theta_{\mathcal{T}^Y_m}(Z_0)\|_\theta^2$ vanishes. -/
theorem centeredErrorLp_mem_scoreSubspace_iff_norm_sub_sq_eq_zero (μ : Measure Ω)
    (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    centeredErrorLp μ f T θ ∈ scoreSubspace μ f m θ ↔
      ‖centeredErrorLp μ f T θ -
        (scoreSubspace μ f m θ).starProjection (centeredErrorLp μ f T θ)‖ ^ 2 = 0 := by
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

/-- Under linear independence of $(Y_1, \dots, Y_m)$, the centered error lies in
$\mathcal{T}^Y_m(\theta)$ if and only if $\det B^{(m)}(\theta) = 0$. -/
theorem centeredErrorLp_mem_scoreSubspace_iff_det_eq_zero {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ}
    {θ : ℝ} (hli : LinearIndependent ℝ (scoreTuple μ f m θ)) (T : Ω → ℝ) :
    centeredErrorLp μ f T θ ∈ scoreSubspace μ f m θ ↔
      (bhattacharyyaMatrix μ f T m θ).det = 0 := by
  rw [bhattacharyyaMatrix_def, scoreSubspace_def, Matrix.det_realBorderedGram_eq_zero_iff hli]

/-- Under linear independence of $(Y_1, \dots, Y_m)$, the centered error lies in
$\mathcal{T}^Y_m(\theta)$ if and only if $B^{(m)}(\theta)$ is singular (`¬ IsUnit`). -/
theorem centeredErrorLp_mem_scoreSubspace_iff_not_isUnit {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ}
    {θ : ℝ} (hli : LinearIndependent ℝ (scoreTuple μ f m θ)) (T : Ω → ℝ) :
    centeredErrorLp μ f T θ ∈ scoreSubspace μ f m θ ↔
      ¬ IsUnit (bhattacharyyaMatrix μ f T m θ) := by
  rw [bhattacharyyaMatrix_def, scoreSubspace_def, Matrix.not_isUnit_realBorderedGram_iff hli]

/-- Schur-complement formula for the top-left entry of $(B^{(m)})^{-1}$ when
$Z_0 \notin \mathcal{T}^Y_m(\theta)$:
$[(B^{(m)})^{-1}]_{11} = 1 / \|Z_0 - \mathrm{Proj}^\theta_{\mathcal{T}^Y_m}(Z_0)\|_\theta^2$. -/
theorem inv_bhattacharyyaMatrix_inl_inl_eq_inv_norm_sub_sq {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ}
    {θ : ℝ} {T : Ω → ℝ} (hli : LinearIndependent ℝ (scoreTuple μ f m θ))
    (hz : centeredErrorLp μ f T θ ∉ scoreSubspace μ f m θ) :
    (bhattacharyyaMatrix μ f T m θ)⁻¹ (Sum.inl ()) (Sum.inl ()) =
      1 / ‖centeredErrorLp μ f T θ -
        (scoreSubspace μ f m θ).starProjection (centeredErrorLp μ f T θ)‖ ^ 2 := by
  have hz' : centeredErrorLp μ f T θ ∉ Submodule.span ℝ (Set.range (scoreTuple μ f m θ)) := by
    rwa [← scoreSubspace_def]
  rw [bhattacharyyaMatrix_def, starProjection_congr_high (scoreSubspace_def μ f m θ), one_div]
  exact Matrix.inv_realBorderedGram_inl_inl hli hz'

/-- Schur-complement formula for the top-left entry of $(B^{(m)})^{-1}$ in terms of the variance
gap when $Z_0 \notin \mathcal{T}^Y_m(\theta)$:
$[(B^{(m)})^{-1}]_{11} = 1 / (\mathrm{Var}_\theta[T] - \mathcal{B}^{(m)})$. -/
theorem inv_bhattacharyyaMatrix_inl_inl {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N m : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T)
    (hli : LinearIndependent ℝ (scoreTuple μ f m θ))
    (hz : centeredErrorLp μ f T θ ∉ scoreSubspace μ f m θ) :
    (bhattacharyyaMatrix μ f T m θ)⁻¹ (Sum.inl ()) (Sum.inl ()) =
      1 / (Var[T; densityMeasure μ f θ] - scoreBound μ f T m θ) := by
  have hz' : centeredErrorLp μ f T θ ∉ Submodule.span ℝ (Set.range (scoreTuple μ f m θ)) := by
    rwa [← scoreSubspace_def]
  rw [bhattacharyyaMatrix_def, Matrix.inv_realBorderedGram_inl_inl_eq_sub hli hz', one_div,
    variance_eq_norm_centeredErrorLp_sq hM hT, scoreBound_eq_quadForm hli T,
    scoreCrossVec_def, scoreGram_def]

/-- Inclusion monotonicity of the raw-score subspaces $\mathcal{T}^Y_{k_1} \subseteq
\mathcal{T}^Y_{k_2}$ for $k_1 \le k_2$. -/
theorem scoreSubspace_mono {μ : Measure Ω} {f : ℝ → Ω → ℝ} {θ : ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    scoreSubspace μ f k₁ θ ≤ scoreSubspace μ f k₂ θ := by
  rw [scoreSubspace_def, scoreSubspace_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.val, by omega⟩, by simp⟩

/-- Monotonicity of the higher-order score bounds:
$\mathcal{B}^{(k_1)} \le \mathcal{B}^{(k_2)}$ for $k_1 \le k_2$. -/
theorem scoreBound_mono {μ : Measure Ω} {f : ℝ → Ω → ℝ} {T : Ω → ℝ} {θ : ℝ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : scoreBound μ f T k₁ θ ≤ scoreBound μ f T k₂ θ := by
  rw [scoreBound_def, scoreBound_def]
  exact Submodule.norm_starProjection_sq_mono (scoreSubspace_mono hk) (centeredErrorLp μ f T θ)

/-- Stabilization of higher-order score bounds: if $Z_0 \in \mathcal{T}^Y_m(\theta)$, then
$\mathcal{B}^{(k)} = \mathrm{Var}_\theta[T]$ for every $k \ge m$. -/
theorem scoreBound_eq_variance_of_mem {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N m : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T)
    (hz : centeredErrorLp μ f T θ ∈ scoreSubspace μ f m θ) {k : ℕ} (hk : m ≤ k) :
    scoreBound μ f T k θ = Var[T; densityMeasure μ f θ] := by
  rw [scoreBound_def,
    Submodule.norm_starProjection_sq_eq_norm_sq_of_mem_of_le hz (scoreSubspace_mono hk),
    variance_eq_norm_centeredErrorLp_sq hM hT]

/-- Stabilization of higher-order score bounds from singularity of $B^{(m)}(\theta)$: if
$(Y_1, \dots, Y_m)$ is linearly independent and $\det B^{(m)}(\theta) = 0$, then
$\mathcal{B}^{(k)} = \mathrm{Var}_\theta[T]$ for all $k \ge m$. -/
theorem scoreBound_eq_variance_of_det_eq_zero {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N m : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T)
    (hli : LinearIndependent ℝ (scoreTuple μ f m θ))
    (hdet : (bhattacharyyaMatrix μ f T m θ).det = 0) {k : ℕ} (hk : m ≤ k) :
    scoreBound μ f T k θ = Var[T; densityMeasure μ f θ] :=
  scoreBound_eq_variance_of_mem hM hT
    ((centeredErrorLp_mem_scoreSubspace_iff_det_eq_zero hli T).mpr hdet) hk

/-- Square-root isometry preservation of score inner products: for $1 \le i, j \le N$,
$\langle Y_i, Y_j \rangle_\theta = \langle \widetilde{Y}_i, \widetilde{Y}_j \rangle$. -/
theorem inner_scoreLp_eq_inner_scoreImageLp {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N i j : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hi1 : 1 ≤ i) (hiN : i ≤ N)
    (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    ⟪scoreLp μ f i θ, scoreLp μ f j θ⟫_ℝ = ⟪scoreImageLp μ f i θ, scoreImageLp μ f j θ⟫_ℝ := by
  rw [← weightIsometry_scoreLp hM hi1 hiN, ← weightIsometry_scoreLp hM hj1 hjN,
    hM.weightIsometry.inner_map_map]

/-- Square-root isometry preservation of error-score inner products: for $1 \le i \le N$,
$\langle Z_0, Y_i \rangle_\theta = \langle \widetilde{Z}_0, \widetilde{Y}_i \rangle$. -/
theorem inner_centeredErrorLp_scoreLp_eq_inner_ambient {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N i : ℕ}
    {θ : ℝ} {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    ⟪centeredErrorLp μ f T θ, scoreLp μ f i θ⟫_ℝ =
      ⟪ambientErrorLp μ f T θ, scoreImageLp μ f i θ⟫_ℝ := by
  rw [← weightIsometry_centeredErrorLp hM hT, ← weightIsometry_scoreLp hM hi1 hiN,
    hM.weightIsometry.inner_map_map]

/-- Linear independence of raw scores $(Y_1, \dots, Y_m)$ in $L^2(P_\theta)$ is equivalent to
linear independence of score images $(\widetilde{Y}_1, \dots, \widetilde{Y}_m)$ in $L^2(\mu)$
for $m \le N$. -/
theorem linearIndependent_scoreTuple_iff_scoreImageTuple {μ : Measure Ω} {f : ℝ → Ω → ℝ}
    {N m : ℕ} {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hm : m ≤ N) :
    LinearIndependent ℝ (scoreTuple μ f m θ) ↔ LinearIndependent ℝ (scoreImageTuple μ f m θ) := by
  have heq : scoreImageTuple μ f m θ =
      hM.weightIsometry.toLinearEquiv.toLinearMap ∘ scoreTuple μ f m θ := by
    ext i : 1
    simp only [Function.comp_apply, scoreImageTuple_apply, scoreTuple_apply]
    exact (weightIsometry_scoreLp hM (Nat.succ_pos i.val) (by omega)).symm
  rw [heq]
  exact (LinearMap.linearIndependent_iff hM.weightIsometry.toLinearEquiv.toLinearMap
    hM.weightIsometry.toLinearEquiv.ker).symm

/-- Equivalence of the $L^2(P_\theta)$ score projection bound and the $L^2(\mu)$ score-image
projection bound: $\mathcal{B}^{(k)} = \mathcal{B}^{(k)}_{\mathrm{score}}$ for $k \le N$. -/
theorem scoreBound_eq_scoreImageBound {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N k : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T) (hk : k ≤ N) :
    scoreBound μ f T k θ = scoreImageBound μ f T k θ := by
  have hproj := starProjection_eq_map_of_map_eq hM.weightIsometry
    (map_weightIsometry_scoreSubspace hM hk) (centeredErrorLp μ f T θ)
  rw [weightIsometry_centeredErrorLp hM hT] at hproj
  rw [scoreBound_def, scoreImageBound_def, hproj, hM.weightIsometry.norm_map]

/-- Order-1 raw-score Gram entry equals the Fisher information:
$G^Y_{11} = \mathcal{I}(\theta)$. -/
theorem scoreGram_one_apply {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) :
    scoreGram μ f 1 θ 0 0 = rawFisherInfo μ f θ := by
  rw [scoreGram_apply, Fin.val_zero, zero_add, inner_scoreLp_eq_inner_scoreImageLp hM le_rfl hN
    le_rfl hN]
  have hjet := inner_jetLp_one_self hM hN
  rw [jetLp_one_eq_half_scoreImageLp hM hN, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real] at hjet
  linarith

/-- Order-1 raw-score cross-covariance entry equals `1`:
$b_1 = \langle Z_0, Y_1 \rangle_\theta = 1$. -/
theorem scoreCrossVec_one_apply {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ} {T : Ω → ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    scoreCrossVec μ f T 1 θ 0 = 1 := by
  rw [scoreCrossVec_apply, Fin.val_zero, zero_add,
    inner_centeredErrorLp_scoreLp_eq_inner_ambient hM hT le_rfl hN]
  have hjet := inner_ambientErrorLp_jetLp_one hM hN hT
  rw [jetLp_one_eq_half_scoreImageLp hM hN, inner_smul_right] at hjet
  linarith

/-- At order $m = 1$, the score Bhattacharyya bound reduces to the classical Cramér--Rao bound:
$\mathcal{B}^{(1)} = 1 / \mathcal{I}(\theta)$. -/
theorem scoreBound_one_eq_inv_rawFisherInfo {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    scoreBound μ f T 1 θ = 1 / rawFisherInfo μ f θ := by
  rw [scoreBound_eq_scoreImageBound hM hT hN, scoreImageBound_def,
    ← starProjection_congr_high (jetSubspace_one_eq_scoreImageSubspace_one hM hN), ← jetBound_def,
    jetBound_one_eq_inv_rawFisherInfo hM hN hT]

/-- Inclusion monotonicity of the score-image subspaces
$\widetilde{\mathcal{T}}_{k_1} \subseteq \widetilde{\mathcal{T}}_{k_2}$ for $k_1 \le k_2$. -/
theorem scoreImageSubspace_mono {μ : Measure Ω} {f : ℝ → Ω → ℝ} {θ : ℝ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : scoreImageSubspace μ f k₁ θ ≤ scoreImageSubspace μ f k₂ θ := by
  rw [scoreImageSubspace_def, scoreImageSubspace_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.val, by omega⟩, by simp⟩

/-- Monotonicity of the score-image projection bounds:
$\mathcal{B}^{(k_1)}_{\mathrm{score}} \le \mathcal{B}^{(k_2)}_{\mathrm{score}}$ for
$k_1 \le k_2$. -/
theorem scoreImageBound_mono {μ : Measure Ω} {f : ℝ → Ω → ℝ} {T : Ω → ℝ} {θ : ℝ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : scoreImageBound μ f T k₁ θ ≤ scoreImageBound μ f T k₂ θ := by
  rw [scoreImageBound_def, scoreImageBound_def]
  exact Submodule.norm_starProjection_sq_mono (scoreImageSubspace_mono hk)
    (ambientErrorLp μ f T θ)

end ScoreBhattacharyyaBounds

/-! ### Section 4.2: Higher-order curvature-corrected variance bounds ($m \ge 1$) -/

section HigherOrderCurvatureBound
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Inductive span decomposition of the $(m+1)$-th jet subspace:
$\mathcal{T}_{m+1}(\theta) = \mathcal{T}_m(\theta) \sqcup \mathbb{R} \cdot \eta_{m+1}(\theta)$. -/
theorem jetSubspace_succ_eq_sup_span (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    jetSubspace μ f (m + 1) θ = jetSubspace μ f m θ ⊔ (ℝ ∙ jetLp μ f (m + 1) θ) := by
  rw [jetSubspace_def, jetSubspace_def, ← Submodule.span_union]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, jetTuple_apply]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ ?_ i
    · exact Or.inr rfl
    · intro j
      rw [Fin.val_castSucc]
      exact Or.inl ⟨j, rfl⟩
  · rintro (⟨j, rfl⟩ | rfl)
    · exact ⟨Fin.castSucc j, by rw [Fin.val_castSucc]⟩
    · exact ⟨Fin.last m, rfl⟩

/-- Orthogonal splitting of the $(m+1)$-th jet subspace into $\mathcal{T}_m(\theta)$ and the
curvature span $\mathcal{N}_m(\theta) = \mathrm{span}\{\mathrm{II}_m\}$ when $(\eta_1, \dots,
\eta_m)$ is linearly independent:
$\mathcal{T}_{m+1}(\theta) = \mathcal{T}_m(\theta) \oplus \mathcal{N}_m(\theta)$. -/
theorem jetSubspace_succ_eq_sup_curvatureSpan {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) :
    jetSubspace μ f (m + 1) θ = jetSubspace μ f m θ ⊔ curvatureSpan μ f m θ := by
  rw [jetSubspace_succ_eq_sup_span,
    Submodule.sup_span_singleton_eq_sup_span_sub_starProjection,
    ← secondFundVec_eq_sub_starProjection hli, ← curvatureSpan_def]

/-- Projecting the ambient residual $R_m$ onto the curvature span $\mathcal{N}_m(\theta)$ gives the
same vector as projecting the ambient error $\widetilde{Z}_0$:
$\mathrm{Proj}_{\mathcal{N}_m} R_m = \mathrm{Proj}_{\mathcal{N}_m} \widetilde{Z}_0$. -/
theorem starProjection_curvatureSpan_ambientResidual {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ}
    {θ : ℝ} (hli : LinearIndependent ℝ (jetTuple μ f m θ)) (T : Ω → ℝ) :
    (curvatureSpan μ f m θ).starProjection (ambientResidual μ f T m θ) =
      (curvatureSpan μ f m θ).starProjection (ambientErrorLp μ f T θ) := by
  rw [ambientResidual_def]
  exact Submodule.starProjection_sub_of_le_orthogonal (curvatureSpan_le_orthogonal hli)
    (ambientErrorLp μ f T θ)

/-- Identity between the $m$-th order curvature-corrected bound and the $(m+1)$-th order jet
projection bound: $\mathcal{C}^{(m)} = \mathcal{B}^{(m+1)}_{\mathrm{jet}}$. -/
theorem curvCorrectedBound_eq_jetBound_succ {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) (T : Ω → ℝ) :
    curvCorrectedBound μ f T m θ = jetBound μ f T (m + 1) θ := by
  rw [jetBound_def, starProjection_congr_high (jetSubspace_succ_eq_sup_curvatureSpan hli),
    Submodule.norm_starProjection_sup_sq_of_le_orthogonal (curvatureSpan_le_orthogonal hli),
    ← jetBound_def, ← curvCorrectedBound_def]

/-- Successive increment of the jet projection bounds equals the squared curvature projection:
$\mathcal{B}^{(m+1)}_{\mathrm{jet}} - \mathcal{B}^{(m)}_{\mathrm{jet}} =
\|\mathrm{Proj}_{\mathcal{N}_m} \widetilde{Z}_0\|^2$. -/
theorem jetBound_succ_sub_jetBound_eq {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) (T : Ω → ℝ) :
    jetBound μ f T (m + 1) θ - jetBound μ f T m θ =
      ‖(curvatureSpan μ f m θ).starProjection (ambientErrorLp μ f T θ)‖ ^ 2 := by
  rw [← curvCorrectedBound_eq_jetBound_succ hli T, curvCorrectedBound_def, add_sub_cancel_left]

/-- Inclusion monotonicity of the jet subspaces $\mathcal{T}_{k_1} \subseteq \mathcal{T}_{k_2}$ for
$k_1 \le k_2$. -/
theorem jetSubspace_mono {μ : Measure Ω} {f : ℝ → Ω → ℝ} {θ : ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    jetSubspace μ f k₁ θ ≤ jetSubspace μ f k₂ θ := by
  rw [jetSubspace_def, jetSubspace_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.val, by omega⟩, by simp⟩

/-- Monotonicity of the jet-subspace projection bounds:
$\mathcal{B}^{(k_1)}_{\mathrm{jet}} \le \mathcal{B}^{(k_2)}_{\mathrm{jet}}$ for $k_1 \le k_2$. -/
theorem jetBound_mono {μ : Measure Ω} {f : ℝ → Ω → ℝ} {T : Ω → ℝ} {θ : ℝ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : jetBound μ f T k₁ θ ≤ jetBound μ f T k₂ θ := by
  rw [jetBound_def, jetBound_def]
  exact Submodule.norm_starProjection_sq_mono (jetSubspace_mono hk) (ambientErrorLp μ f T θ)

/-- Jet-subspace projection variance lower bound:
$\mathcal{B}^{(m)}_{\mathrm{jet}} \le \mathrm{Var}_\theta[T]$. -/
theorem jetBound_le_variance {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ} {T : Ω → ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hT : IsUnbiasedRegularEstimator μ f θ T) (m : ℕ) :
    jetBound μ f T m θ ≤ Var[T; densityMeasure μ f θ] := by
  rw [jetBound_def, variance_eq_norm_ambientErrorLp_sq hM hT]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((jetSubspace μ f m θ).norm_starProjection_apply_le (ambientErrorLp μ f T θ)) 2

/-- Higher-order curvature-corrected variance lower bound:
$\mathcal{C}^{(m)} \le \mathrm{Var}_\theta[T]$. -/
theorem variance_ge_curvCorrectedBound {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N m : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T)
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) :
    curvCorrectedBound μ f T m θ ≤ Var[T; densityMeasure μ f θ] := by
  rw [curvCorrectedBound_eq_jetBound_succ hli T]
  exact jetBound_le_variance hM hT (m + 1)

/-- Equality holds in `variance_ge_curvCorrectedBound` if and only if the $m$-th order ambient
residual lies in the curvature span:
$\mathrm{Var}_\theta[T] = \mathcal{C}^{(m)} \iff R_m(\theta) \in \mathcal{N}_m(\theta)$. -/
theorem variance_eq_curvCorrectedBound_iff {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N m : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T)
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) :
    Var[T; densityMeasure μ f θ] = curvCorrectedBound μ f T m θ ↔
      ambientResidual μ f T m θ ∈ curvatureSpan μ f m θ := by
  rw [variance_eq_jetBound_add_norm_ambientResidual_sq hM hT m, curvCorrectedBound_def,
    add_left_cancel_iff, ← starProjection_curvatureSpan_ambientResidual hli T,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), eq_comm,
    (curvatureSpan μ f m θ).mem_iff_norm_starProjection]

/-- At order $m = 1$, the jet projection bound and score-image projection bound coincide:
$\mathcal{B}^{(1)}_{\mathrm{jet}} = \mathcal{B}^{(1)}_{\mathrm{score}}$. -/
theorem jetBound_one_eq_scoreImageBound_one {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) (T : Ω → ℝ) :
    jetBound μ f T 1 θ = scoreImageBound μ f T 1 θ := by
  rw [jetBound_def, scoreImageBound_def,
    starProjection_congr_high (jetSubspace_one_eq_scoreImageSubspace_one hM hN)]

/-- When the $k$-th jet subspace and $k$-th score-image subspace coincide, their projection bounds
agree: $\mathcal{T}_k = \widetilde{\mathcal{T}}_k \implies \mathcal{B}^{(k)}_{\mathrm{jet}} =
\mathcal{B}^{(k)}_{\mathrm{score}}$. -/
theorem jetBound_eq_scoreImageBound_of_subspace_eq {μ : Measure Ω} {f : ℝ → Ω → ℝ} {k : ℕ}
    {θ : ℝ} (hsub : jetSubspace μ f k θ = scoreImageSubspace μ f k θ) (T : Ω → ℝ) :
    jetBound μ f T k θ = scoreImageBound μ f T k θ := by
  rw [jetBound_def, scoreImageBound_def, starProjection_congr_high hsub]

/-- Quadratic-form formula for the $m$-th order jet projection bound under linear independence of
$(\eta_1, \dots, \eta_m)$: $\mathcal{B}^{(m)}_{\mathrm{jet}} = b_\eta^\top G^{-1} b_\eta$. -/
theorem jetBound_eq_quadForm {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) (T : Ω → ℝ) :
    jetBound μ f T m θ =
      Matrix.gramCrossVec (jetTuple μ f m θ) (ambientErrorLp μ f T θ) ⬝ᵥ
        (jetGram μ f m θ)⁻¹ *ᵥ
          Matrix.gramCrossVec (jetTuple μ f m θ) (ambientErrorLp μ f T θ) := by
  rw [jetBound_def, starProjection_congr_high (jetSubspace_def μ f m θ), jetGram_def]
  exact Submodule.norm_starProjection_span_range_sq hli (ambientErrorLp μ f T θ)

end HigherOrderCurvatureBound

end Papers.arxiv_2509_17886
