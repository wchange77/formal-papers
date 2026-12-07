module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoji Toyota and Yuto Miyatake, "Bayesian
   Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering",
   arXiv:2607.26552v1
   (2026-07-29), https://arxiv.org/abs/2607.26552v1. Original paper copyright (c) 2026 the
   author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.KalmanRecursion

/-!
# Fixed-Lag Ensemble Kalman Smoothing for Discretization Error Mean Inference

Formalization of the fixed-lag augmented state-space smoothing reduction from Section 2.3.3 and
Appendix B of Shoji Toyota and Yuto Miyatake, *Bayesian Inference of Discretization Error Means in
ODEs via Ensemble Kalman Filtering* (`arXiv:2607.26552v1`).

At lag $L \in \mathbb{N}$, the augmented discretization-error mean state
$\boldsymbol{\mu}_{t_{i+1}} = (\mu_{t_{i+1}}, \mu_{t_i}, \ldots, \mu_{t_{i+1-L}})^\top$ is
represented over the product index type `Fin (L + 1) × Fin dX` (`m = 0` indexing the current step
$i + 1$ and `m = k` indexing the lagged step $i + 1 - k$), with Euclidean embedding into
`EuclideanSpace ℝ (Fin (L + 1) × Fin dX)` and augmented observation matrix
$\tilde{H} = (H, O, \ldots, O)$. Applying the standard Ensemble Kalman Filter correction step to the
augmented state-space model decomposes blockwise into the simplified fixed-lag smoothing update
using the sample cross-covariance $\hat{\Sigma}_{j, i+1 \mid i}$ and smoothing Kalman gain
$\hat{K}_{j \mid i}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_26552`:

- `augStateFlatten`, `augBlock`, `augStateLinearEquiv`, `augShiftState`, `augEuclideanFlatten`,
  `augEuclideanBlock`, `augEuclideanLinearEquiv`, `norm_sq_augEuclideanFlatten`,
  `inner_augEuclideanFlatten`: augmented fixed-lag state flattening, block extraction, shift
  dynamics, and Euclidean $L^2$ inner-product space equivalences.
- `augObsMatrix`, `augObsMatrix_mulVec`, `augObsMatrix_mulVec_augShiftState`,
  `augObsMatrix_toEuclideanLin`, `gaussianObsLikelihood_augState`: augmented observation operator
  $\tilde{H} = (H, O, \ldots, O)$, evaluation identity $\tilde{H}\mathbf{v} = H v_0$, and
  likelihood reduction.
- `ensembleCrossCov`, `ensembleCrossCov_self`, `transpose_ensembleCrossCov`,
  `ensembleMean_augStateFlatten`, `ensembleCovarianceMatrix_augStateFlatten`, `augCov_posSemidef`:
  Bessel-corrected sample cross-covariance, block covariance decomposition of
  $\hat{\boldsymbol{\Sigma}}_{i+1 \mid i}$, and positive semidefiniteness for $N_e \ge 2$.
- `augCov_mul_augObsMatrix_transpose`, `augObsMatrix_mul_augCov_mul_transpose`: block
  cross-covariance and projected innovation-covariance reductions.
- `smoothingInnovCov`, `posDef_augObsCov`, `posDef_smoothingInnovCov`, `det_smoothingInnovCov_pos`,
  `isUnit_smoothingInnovCov`, `posDef_augInnovCov`, `vecMean_eq_zero_of_hasLaw_smoothingNoise`,
  `vecCov_eq_of_hasLaw_smoothingNoise`, `smoothingGain`, `kalmanFilterGain_augState_block`:
  strict positive definiteness and invertibility of the smoothing innovation covariance
  ($N_e \ge 2$, $\Sigma \succeq 0$, $\Gamma \succ 0$), Gaussian noise-law moments on
  `EuclideanSpace`, and block factorization of `ProbabilityTheory.kalmanFilterGain`.
- `augEnKFUpdate`, `simplifiedSmoothingUpdate`, `augEnKFUpdate_eq_simplifiedSmoothingUpdate`,
  `augEuclideanBlock_augEnKFUpdate`, `augBlock_last_augEnKFUpdate`,
  `ensembleMean_simplifiedSmoothingUpdate`, `ensembleCovarianceMatrix_augEnKFUpdate_block`,
  `exists_nondegenerate_fixedLagSmoothing`: equivalence between the augmented EnKF correction
  update and the simplified lagwise smoothing update, sample mean and block covariance consistency,
  and a coupled non-degenerate finite-dimensional witness.

## Source correspondence

- Section 2.3.3 (Eq. (13)): augmented state `augStateFlatten` / `augEuclideanFlatten`,
  deterministic lag shift `augShiftState`, observation model reduction
  `gaussianObsLikelihood_augState`, final-lag extraction `augBlock_last_augEnKFUpdate`, sample
  cross-covariance `ensembleCrossCov`, smoothing Kalman gain `smoothingGain`, and simplified
  fixed-lag update `simplifiedSmoothingUpdate`.
- Appendix B:
  - $\tilde{H} = (H, O, \ldots, O)$: `augObsMatrix`.
  - Augmented EnKF update: `augEnKFUpdate`.
  - Supporting reductions: `augObsMatrix_mulVec`, `augObsMatrix_toEuclideanLin`,
    `ensembleCovarianceMatrix_augStateFlatten`, `augCov_mul_augObsMatrix_transpose`,
    `augObsMatrix_mul_augCov_mul_transpose`.
  - Main equivalence concluding Appendix B: `augEnKFUpdate_eq_simplifiedSmoothingUpdate`,
    `augEuclideanBlock_augEnKFUpdate`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26552

open ProbabilityTheory
open scoped Matrix RealInnerProductSpace

section AugmentedState

/-- Flattens a lag-indexed vector family `Fin (L + 1) → Fin dX → ℝ` onto the product index
`Fin (L + 1) × Fin dX`. Index `0` holds the leading state and index `m` holds lag `m`. -/
def augStateFlatten {L dX : ℕ} (v : Fin (L + 1) → Fin dX → ℝ) :
    (Fin (L + 1) × Fin dX) → ℝ :=
  fun p ↦ v p.1 p.2

/-- Definitional unfolding of `augStateFlatten v`. -/
lemma augStateFlatten_def {L dX : ℕ} (v : Fin (L + 1) → Fin dX → ℝ) :
    augStateFlatten v = fun p ↦ v p.1 p.2 := rfl

/-- Pointwise evaluation of `augStateFlatten v p`. -/
@[simp, grind =] lemma augStateFlatten_apply {L dX : ℕ} (v : Fin (L + 1) → Fin dX → ℝ)
    (p : Fin (L + 1) × Fin dX) :
    augStateFlatten v p = v p.1 p.2 := rfl

/-- Extracts the `m`-th lag block `Fin dX → ℝ` from an augmented state vector indexed by
`Fin (L + 1) × Fin dX`. -/
def augBlock {L dX : ℕ} (w : (Fin (L + 1) × Fin dX) → ℝ) (m : Fin (L + 1)) : Fin dX → ℝ :=
  fun r ↦ w (m, r)

/-- Definitional unfolding of `augBlock w`. -/
lemma augBlock_def {L dX : ℕ} (w : (Fin (L + 1) × Fin dX) → ℝ) :
    augBlock w = fun m r ↦ w (m, r) := rfl

/-- Pointwise evaluation of `augBlock w m r`. -/
@[simp, grind =] lemma augBlock_apply {L dX : ℕ} (w : (Fin (L + 1) × Fin dX) → ℝ)
    (m : Fin (L + 1)) (r : Fin dX) :
    augBlock w m r = w (m, r) := rfl

/-- Left inverse identity `augBlock (augStateFlatten v) = v`. -/
@[simp] lemma augBlock_augStateFlatten {L dX : ℕ} (v : Fin (L + 1) → Fin dX → ℝ) :
    augBlock (augStateFlatten v) = v := rfl

/-- Right inverse identity `augStateFlatten (augBlock w) = w`. -/
@[simp] lemma augStateFlatten_augBlock {L dX : ℕ} (w : (Fin (L + 1) × Fin dX) → ℝ) :
    augStateFlatten (augBlock w) = w := by
  ext ⟨m, r⟩; rfl

/-- Linear equivalence between lag-indexed state tuples `Fin (L + 1) → Fin dX → ℝ` and
flattened augmented states `(Fin (L + 1) × Fin dX) → ℝ`. -/
def augStateLinearEquiv (L dX : ℕ) :
    (Fin (L + 1) → Fin dX → ℝ) ≃ₗ[ℝ] ((Fin (L + 1) × Fin dX) → ℝ) where
  toFun := augStateFlatten
  invFun := augBlock
  left_inv := augBlock_augStateFlatten
  right_inv := augStateFlatten_augBlock
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `augStateLinearEquiv L dX`. -/
@[simp] lemma augStateLinearEquiv_apply (L dX : ℕ) (v : Fin (L + 1) → Fin dX → ℝ) :
    augStateLinearEquiv L dX v = augStateFlatten v := rfl

/-- Inverse evaluation of `augStateLinearEquiv L dX`. -/
@[simp] lemma augStateLinearEquiv_symm_apply (L dX : ℕ) (w : (Fin (L + 1) × Fin dX) → ℝ) :
    (augStateLinearEquiv L dX).symm w = augBlock w := rfl

/-- One-step deterministic lag shift assembling $(\mu_{t_{i+1}}, \mu_{t_i}, \ldots,
\mu_{t_{i+1-L}})$ from the new component `μ_next` at offset `0` and the first $L$ components of
`μ_prev` shifted to offsets `1, ..., L`. -/
def augShiftState {L dX : ℕ} (μ_next : Fin dX → ℝ) (μ_prev : Fin (L + 1) → Fin dX → ℝ) :
    Fin (L + 1) → Fin dX → ℝ :=
  Fin.cases μ_next (fun k ↦ μ_prev k.castSucc)

/-- Definitional unfolding of `augShiftState μ_next μ_prev`. -/
lemma augShiftState_def {L dX : ℕ} (μ_next : Fin dX → ℝ) (μ_prev : Fin (L + 1) → Fin dX → ℝ) :
    augShiftState μ_next μ_prev = Fin.cases μ_next (fun k ↦ μ_prev k.castSucc) := rfl

/-- Leading (`0`-th) block of `augShiftState μ_next μ_prev` equals `μ_next`. -/
@[simp, grind =] lemma augShiftState_zero {L dX : ℕ} (μ_next : Fin dX → ℝ)
    (μ_prev : Fin (L + 1) → Fin dX → ℝ) :
    augShiftState μ_next μ_prev 0 = μ_next := rfl

/-- Shifted (`k.succ`-th) block of `augShiftState μ_next μ_prev` equals `μ_prev k.castSucc`. -/
@[simp, grind =] lemma augShiftState_succ {L dX : ℕ} (μ_next : Fin dX → ℝ)
    (μ_prev : Fin (L + 1) → Fin dX → ℝ) (k : Fin L) :
    augShiftState μ_next μ_prev k.succ = μ_prev k.castSucc := rfl

/-- Flattens a lag-indexed family of vectors in `EuclideanSpace ℝ (Fin dX)` into
`EuclideanSpace ℝ (Fin (L + 1) × Fin dX)`. -/
noncomputable def augEuclideanFlatten {L dX : ℕ}
    (v : Fin (L + 1) → EuclideanSpace ℝ (Fin dX)) :
    EuclideanSpace ℝ (Fin (L + 1) × Fin dX) :=
  WithLp.toLp 2 (augStateFlatten fun m ↦ (v m).ofLp)

/-- Definitional unfolding of `augEuclideanFlatten v`. -/
lemma augEuclideanFlatten_def {L dX : ℕ} (v : Fin (L + 1) → EuclideanSpace ℝ (Fin dX)) :
    augEuclideanFlatten v = WithLp.toLp 2 (augStateFlatten fun m ↦ (v m).ofLp) := rfl

/-- Coordinate evaluation of `augEuclideanFlatten v` at `p : Fin (L + 1) × Fin dX`. -/
@[simp, grind =] lemma augEuclideanFlatten_apply {L dX : ℕ}
    (v : Fin (L + 1) → EuclideanSpace ℝ (Fin dX)) (p : Fin (L + 1) × Fin dX) :
    augEuclideanFlatten v p = v p.1 p.2 := rfl

/-- Extracts the `m`-th lag block from an augmented vector in
`EuclideanSpace ℝ (Fin (L + 1) × Fin dX)` as an element of `EuclideanSpace ℝ (Fin dX)`. -/
noncomputable def augEuclideanBlock {L dX : ℕ}
    (w : EuclideanSpace ℝ (Fin (L + 1) × Fin dX)) (m : Fin (L + 1)) :
    EuclideanSpace ℝ (Fin dX) :=
  WithLp.toLp 2 (augBlock w.ofLp m)

/-- Definitional unfolding of `augEuclideanBlock w`. -/
lemma augEuclideanBlock_def {L dX : ℕ} (w : EuclideanSpace ℝ (Fin (L + 1) × Fin dX)) :
    augEuclideanBlock w = fun m ↦ WithLp.toLp 2 (augBlock w.ofLp m) := rfl

/-- Coordinate evaluation of `augEuclideanBlock w m r`. -/
@[simp, grind =] lemma augEuclideanBlock_apply {L dX : ℕ}
    (w : EuclideanSpace ℝ (Fin (L + 1) × Fin dX)) (m : Fin (L + 1)) (r : Fin dX) :
    augEuclideanBlock w m r = w (m, r) := rfl

/-- Left inverse identity `augEuclideanBlock (augEuclideanFlatten v) = v`. -/
@[simp] lemma augEuclideanBlock_augEuclideanFlatten {L dX : ℕ}
    (v : Fin (L + 1) → EuclideanSpace ℝ (Fin dX)) :
    augEuclideanBlock (augEuclideanFlatten v) = v := by
  ext m r; rfl

/-- Right inverse identity `augEuclideanFlatten (augEuclideanBlock w) = w`. -/
@[simp] lemma augEuclideanFlatten_augEuclideanBlock {L dX : ℕ}
    (w : EuclideanSpace ℝ (Fin (L + 1) × Fin dX)) :
    augEuclideanFlatten (augEuclideanBlock w) = w := by
  ext ⟨m, r⟩; rfl

/-- Linear equivalence between `Fin (L + 1) → EuclideanSpace ℝ (Fin dX)` and
`EuclideanSpace ℝ (Fin (L + 1) × Fin dX)`. -/
noncomputable def augEuclideanLinearEquiv (L dX : ℕ) :
    (Fin (L + 1) → EuclideanSpace ℝ (Fin dX)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (L + 1) × Fin dX) where
  toFun := augEuclideanFlatten
  invFun := augEuclideanBlock
  left_inv := augEuclideanBlock_augEuclideanFlatten
  right_inv := augEuclideanFlatten_augEuclideanBlock
  map_add' _ _ := by ext ⟨m, r⟩; rfl
  map_smul' _ _ := by ext ⟨m, r⟩; rfl

/-- Forward evaluation of `augEuclideanLinearEquiv L dX`. -/
@[simp] lemma augEuclideanLinearEquiv_apply (L dX : ℕ)
    (v : Fin (L + 1) → EuclideanSpace ℝ (Fin dX)) :
    augEuclideanLinearEquiv L dX v = augEuclideanFlatten v := rfl

/-- Inverse evaluation of `augEuclideanLinearEquiv L dX`. -/
@[simp] lemma augEuclideanLinearEquiv_symm_apply (L dX : ℕ)
    (w : EuclideanSpace ℝ (Fin (L + 1) × Fin dX)) :
    (augEuclideanLinearEquiv L dX).symm w = augEuclideanBlock w := rfl

/-- Squared Euclidean norm identity $\| \mathrm{flatten}(v) \|_2^2 = \sum_{m=0}^L \| v_m \|_2^2$. -/
theorem norm_sq_augEuclideanFlatten {L dX : ℕ}
    (v : Fin (L + 1) → EuclideanSpace ℝ (Fin dX)) :
    ‖augEuclideanFlatten v‖ ^ 2 = ∑ m : Fin (L + 1), ‖v m‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, augEuclideanFlatten_apply]

/-- Euclidean inner-product identity
$\langle \mathrm{flatten}(u), \mathrm{flatten}(v) \rangle = \sum_m \langle u_m, v_m \rangle$. -/
theorem inner_augEuclideanFlatten {L dX : ℕ}
    (u v : Fin (L + 1) → EuclideanSpace ℝ (Fin dX)) :
    ⟪augEuclideanFlatten u, augEuclideanFlatten v⟫ = ∑ m : Fin (L + 1), ⟪u m, v m⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, augEuclideanFlatten_apply]

end AugmentedState

section AugmentedObsAndCov

/-- Augmented observation matrix $\tilde{H} = (H, O, \ldots, O)$ mapping flattened lag vectors
indexed by `Fin (L + 1) × Fin dX` to observations in `Fin dY`, acting by `H` on block `0` and
zero on all lagged blocks `m ≠ 0`. -/
def augObsMatrix (L : ℕ) {dY dX : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ) :
    Matrix (Fin dY) (Fin (L + 1) × Fin dX) ℝ :=
  Matrix.of fun r (m, c) ↦ if m = 0 then H r c else 0

/-- Definitional unfolding of `augObsMatrix L H`. -/
lemma augObsMatrix_def (L : ℕ) {dY dX : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ) :
    augObsMatrix L H = Matrix.of fun r (m, c) ↦ if m = 0 then H r c else 0 := rfl

/-- Entry `(r, p)` of `augObsMatrix L H`. -/
@[simp, grind =] lemma augObsMatrix_apply (L : ℕ) {dY dX : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (r : Fin dY) (p : Fin (L + 1) × Fin dX) :
    augObsMatrix L H r p = if p.1 = 0 then H r p.2 else 0 := rfl

/-- Action of the augmented observation matrix $\tilde{H} = (H, O, \ldots, O)$ on a flattened
state vector reduces to $H$ on its leading (`0`-th) block: $\tilde{H} \mathbf{v} = H v_0$. -/
theorem augObsMatrix_mulVec {L dY dX : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (v : Fin (L + 1) → Fin dX → ℝ) :
    (augObsMatrix L H).mulVec (augStateFlatten v) = H.mulVec (v 0) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, augObsMatrix_apply, augStateFlatten_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [hm]) (by simp)]
  simp

/-- Action of `augObsMatrix L H` on a shifted state `augShiftState μ_next μ_prev` depends only on
the new state `μ_next`. -/
theorem augObsMatrix_mulVec_augShiftState {L dY dX : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (μ_next : Fin dX → ℝ) (μ_prev : Fin (L + 1) → Fin dX → ℝ) :
    (augObsMatrix L H).mulVec (augStateFlatten (augShiftState μ_next μ_prev)) =
      H.mulVec μ_next := by
  rw [augObsMatrix_mulVec, augShiftState_zero]

/-- Euclidean linear-map action of `augObsMatrix L H` on `augEuclideanFlatten v` reduces to
`H.toEuclideanLin (v 0)`. -/
theorem augObsMatrix_toEuclideanLin {L dY dX : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (v : Fin (L + 1) → EuclideanSpace ℝ (Fin dX)) :
    (augObsMatrix L H).toEuclideanLin (augEuclideanFlatten v) = H.toEuclideanLin (v 0) := by
  ext r
  have hmv := congr_fun (augObsMatrix_mulVec H (fun m ↦ (v m).ofLp)) r
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, augEuclideanFlatten_def] using hmv

/-- Augmented Gaussian observation likelihood reduction
$p(y_{t_{i+1}} \mid \boldsymbol{\mu}_{t_{i+1}}) = p(y_{t_{i+1}} \mid \mu_{t_{i+1}})$:
evaluating `gaussianObsLikelihood` on the augmented predictor
$H x_{t_{i+1}} + \tilde{H} \boldsymbol{\mu}$ agrees with the single-step likelihood on
$H(x_{t_{i+1}} + \mu_0)$. -/
theorem gaussianObsLikelihood_augState {L dY dX : ℕ} (Rinv : Matrix (Fin dY) (Fin dY) ℝ)
    (H : Matrix (Fin dY) (Fin dX) ℝ) (xNum : Fin dX → ℝ) (yObs : Fin dY → ℝ)
    (μ : Fin (L + 1) → Fin dX → ℝ) :
    gaussianObsLikelihood Rinv
        (fun w : (Fin (L + 1) × Fin dX) → ℝ ↦
          H.mulVec xNum + (augObsMatrix L H).mulVec w) yObs (augStateFlatten μ) =
      gaussianObsLikelihood Rinv (fun u : Fin dX → ℝ ↦ H.mulVec (xNum + u)) yObs (μ 0) := by
  simp only [gaussianObsLikelihood_apply, obsQuadraticForm_apply, augObsMatrix_mulVec,
    ← Matrix.mulVec_add]

/-- Bessel-corrected sample cross-covariance matrix
$\hat{\Sigma}_{1,2} = \frac{1}{N_e - 1} A(\mu_1) A(\mu_2)^\top$
between two ensembles `μ₁` and `μ₂`. -/
noncomputable def ensembleCrossCov {N_e : ℕ} {ι₁ ι₂ : Type*}
    (μ₁ : Fin N_e → ι₁ → ℝ) (μ₂ : Fin N_e → ι₂ → ℝ) : Matrix ι₁ ι₂ ℝ :=
  ((N_e : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix μ₁ * (ensembleAnomalyMatrix μ₂)ᵀ)

/-- Definitional unfolding of `ensembleCrossCov μ₁ μ₂`. -/
lemma ensembleCrossCov_def {N_e : ℕ} {ι₁ ι₂ : Type*}
    (μ₁ : Fin N_e → ι₁ → ℝ) (μ₂ : Fin N_e → ι₂ → ℝ) :
    ensembleCrossCov μ₁ μ₂ =
      ((N_e : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix μ₁ * (ensembleAnomalyMatrix μ₂)ᵀ) := rfl

/-- Entry `(x, y)` of `ensembleCrossCov μ₁ μ₂`. -/
@[simp, grind =] lemma ensembleCrossCov_apply {N_e : ℕ} {ι₁ ι₂ : Type*}
    (μ₁ : Fin N_e → ι₁ → ℝ) (μ₂ : Fin N_e → ι₂ → ℝ) (x : ι₁) (y : ι₂) :
    ensembleCrossCov μ₁ μ₂ x y = ((N_e : ℝ) - 1)⁻¹ *
      ∑ n : Fin N_e, (μ₁ n x - ensembleMean μ₁ x) * (μ₂ n y - ensembleMean μ₂ y) := by
  simp only [ensembleCrossCov_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, ensembleAnomalyMatrix_apply]

/-- Self cross-covariance equals the sample covariance matrix `ensembleCovarianceMatrix μ`. -/
@[simp] theorem ensembleCrossCov_self {N_e : ℕ} {ι : Type*} (μ : Fin N_e → ι → ℝ) :
    ensembleCrossCov μ μ = ensembleCovarianceMatrix μ := by
  rw [ensembleCrossCov_def, ensembleCovarianceMatrix_def]

/-- Transpose symmetry `(ensembleCrossCov μ₁ μ₂)ᵀ = ensembleCrossCov μ₂ μ₁`. -/
theorem transpose_ensembleCrossCov {N_e : ℕ} {ι₁ ι₂ : Type*}
    (μ₁ : Fin N_e → ι₁ → ℝ) (μ₂ : Fin N_e → ι₂ → ℝ) :
    (ensembleCrossCov μ₁ μ₂)ᵀ = ensembleCrossCov μ₂ μ₁ := by
  rw [ensembleCrossCov_def, ensembleCrossCov_def, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Sample mean of a flattened augmented ensemble at `(m, r)` equals the sample mean of the
`m`-th lag ensemble at `r`. -/
theorem ensembleMean_augStateFlatten {N_e L dX : ℕ}
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ) (m : Fin (L + 1)) (r : Fin dX) :
    ensembleMean (fun n ↦ augStateFlatten (μ_ens n)) (m, r) =
      ensembleMean (fun n ↦ μ_ens n m) r := by
  simp only [ensembleMean_apply, augStateFlatten_apply]

/-- Block covariance decomposition of the augmented ensemble covariance matrix: block `(m₁, m₂)`
equals the sample cross-covariance between lag `m₁` and lag `m₂`. -/
theorem ensembleCovarianceMatrix_augStateFlatten {N_e L dX : ℕ}
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ)
    (m₁ m₂ : Fin (L + 1)) (r c : Fin dX) :
    ensembleCovarianceMatrix (fun n ↦ augStateFlatten (μ_ens n)) (m₁, r) (m₂, c) =
      ensembleCrossCov (fun n ↦ μ_ens n m₁) (fun n ↦ μ_ens n m₂) r c := by
  simp only [ensembleCovarianceMatrix_apply, ensembleCrossCov_apply,
    ensembleMean_augStateFlatten, augStateFlatten_apply]

/-- For $N_e \ge 2$, the augmented ensemble covariance matrix is symmetric positive semidefinite. -/
theorem augCov_posSemidef {N_e L dX : ℕ} (hN : 2 ≤ N_e)
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ) :
    (ensembleCovarianceMatrix (fun n ↦ augStateFlatten (μ_ens n))).PosSemidef :=
  posSemidef_ensembleCovarianceMatrix hN _

/-- Block cross-covariance reduction $\hat{\boldsymbol{\Sigma}}_{i+1 \mid i} \tilde{H}^\top$:
the `m`-th row block equals $\hat{\Sigma}_{i+1-m, i+1 \mid i} H^\top$. -/
theorem augCov_mul_augObsMatrix_transpose {N_e L dY dX : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ)
    (m : Fin (L + 1)) (r : Fin dX) (c : Fin dY) :
    (ensembleCovarianceMatrix (fun n ↦ augStateFlatten (μ_ens n)) * (augObsMatrix L H)ᵀ)
        (m, r) c =
      (ensembleCrossCov (fun n ↦ μ_ens n m) (fun n ↦ μ_ens n 0) * Hᵀ) r c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp only [Matrix.transpose_apply, augObsMatrix_apply, ↓reduceIte,
    ensembleCovarianceMatrix_augStateFlatten, Matrix.mul_apply]

/-- Projected innovation covariance reduction
$\tilde{H} \hat{\boldsymbol{\Sigma}}_{i+1 \mid i} \tilde{H}^\top =
H \hat{\Sigma}_{i+1, i+1 \mid i} H^\top$. -/
theorem augObsMatrix_mul_augCov_mul_transpose {N_e L dY dX : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ) :
    augObsMatrix L H * ensembleCovarianceMatrix (fun n ↦ augStateFlatten (μ_ens n)) *
        (augObsMatrix L H)ᵀ =
      H * ensembleCovarianceMatrix (fun n ↦ μ_ens n 0) * Hᵀ := by
  ext a b
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [hm]) (by simp)]
  simp only [augObsMatrix_apply, ↓reduceIte, augCov_mul_augObsMatrix_transpose,
    ensembleCrossCov_self]
  rw [← Matrix.mul_apply, ← Matrix.mul_assoc]

end AugmentedObsAndCov

section SmoothingReduction

/-- Smoothing innovation covariance matrix
$H \hat{\Sigma}_{i+1, i+1 \mid i} H^\top + H \Sigma_x H^\top + \Gamma$. -/
noncomputable def smoothingInnovCov {N_e dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (μ_curr : Fin N_e → Fin dX → ℝ) :
    Matrix (Fin dY) (Fin dY) ℝ :=
  H * ensembleCovarianceMatrix μ_curr * Hᵀ + H * errCov * Hᵀ + Γ

/-- Definitional unfolding of `smoothingInnovCov H errCov Γ μ_curr`. -/
lemma smoothingInnovCov_def {N_e dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (μ_curr : Fin N_e → Fin dX → ℝ) :
    smoothingInnovCov H errCov Γ μ_curr =
      H * ensembleCovarianceMatrix μ_curr * Hᵀ + H * errCov * Hᵀ + Γ := rfl

/-- Entry `(a, b)` of `smoothingInnovCov H errCov Γ μ_curr`. -/
@[simp, grind =] lemma smoothingInnovCov_apply {N_e dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (μ_curr : Fin N_e → Fin dX → ℝ) (a b : Fin dY) :
    smoothingInnovCov H errCov Γ μ_curr a b =
      (H * ensembleCovarianceMatrix μ_curr * Hᵀ + H * errCov * Hᵀ + Γ) a b := rfl

/-- Factorization of `smoothingInnovCov` as nested `kalmanInnovCov` operators. -/
lemma smoothingInnovCov_eq_kalmanInnovCov {N_e dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (μ_curr : Fin N_e → Fin dX → ℝ) :
    smoothingInnovCov H errCov Γ μ_curr =
      kalmanInnovCov H (kalmanInnovCov H Γ errCov) (ensembleCovarianceMatrix μ_curr) := by
  rw [smoothingInnovCov_def, kalmanInnovCov_def, kalmanInnovCov_def, add_assoc]

/-- The observation noise covariance $H \Sigma_x H^\top + \Gamma$ is symmetric positive definite
whenever $\Sigma_x \succeq 0$ and $\Gamma \succ 0$. -/
theorem posDef_augObsCov {dX dY : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (hErr : errCov.PosSemidef) (hΓ : Γ.PosDef) :
    (H * errCov * Hᵀ + Γ).PosDef :=
  posDef_kalmanInnovCov H hErr hΓ

/-- For $N_e \ge 2$, $\Sigma_x \succeq 0$, and $\Gamma \succ 0$, the smoothing innovation covariance
$H \hat{\Sigma}_{i+1, i+1 \mid i} H^\top + H \Sigma_x H^\top + \Gamma$ is strictly positive
definite. -/
theorem posDef_smoothingInnovCov {N_e dX dY : ℕ} (hN : 2 ≤ N_e)
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (hErr : errCov.PosSemidef) (hΓ : Γ.PosDef) (μ_curr : Fin N_e → Fin dX → ℝ) :
    (smoothingInnovCov H errCov Γ μ_curr).PosDef := by
  rw [smoothingInnovCov_eq_kalmanInnovCov]
  exact posDef_kalmanInnovCov H (posSemidef_ensembleCovarianceMatrix hN μ_curr)
    (posDef_augObsCov H hErr hΓ)

/-- Strict positivity of $\det(\mathrm{smoothingInnovCov})$ when $N_e \ge 2$, $\Sigma_x \succeq 0$,
and $\Gamma \succ 0$. -/
theorem det_smoothingInnovCov_pos {N_e dX dY : ℕ} (hN : 2 ≤ N_e)
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (hErr : errCov.PosSemidef) (hΓ : Γ.PosDef) (μ_curr : Fin N_e → Fin dX → ℝ) :
    0 < (smoothingInnovCov H errCov Γ μ_curr).det :=
  (posDef_smoothingInnovCov hN H hErr hΓ μ_curr).det_pos

/-- Matrix invertibility (`IsUnit`) of `smoothingInnovCov` when $N_e \ge 2$, $\Sigma_x \succeq 0$,
and $\Gamma \succ 0$. -/
theorem isUnit_smoothingInnovCov {N_e dX dY : ℕ} (hN : 2 ≤ N_e)
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (hErr : errCov.PosSemidef) (hΓ : Γ.PosDef) (μ_curr : Fin N_e → Fin dX → ℝ) :
    IsUnit (smoothingInnovCov H errCov Γ μ_curr) :=
  (posDef_smoothingInnovCov hN H hErr hΓ μ_curr).isUnit

/-- Strict positive definiteness of the augmented innovation covariance
`kalmanInnovCov (augObsMatrix L H) (H * errCov * Hᵀ + Γ) augCov` when $N_e \ge 2$,
$\Sigma_x \succeq 0$, and $\Gamma \succ 0$. -/
theorem posDef_augInnovCov {N_e L dX dY : ℕ} (hN : 2 ≤ N_e)
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (hErr : errCov.PosSemidef) (hΓ : Γ.PosDef)
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ) :
    (kalmanInnovCov (augObsMatrix L H) (H * errCov * Hᵀ + Γ)
      (ensembleCovarianceMatrix (fun n ↦ augStateFlatten (μ_ens n)))).PosDef :=
  posDef_kalmanInnovCov (augObsMatrix L H) (augCov_posSemidef hN μ_ens)
    (posDef_augObsCov H hErr hΓ)

/-- If an observation perturbation vector $w : \Omega \to \mathrm{Fin}\,d_{\mathcal{Y}} \to
\mathbb{R}$ has law $\mathcal{N}(0, H \Sigma_x H^\top + \Gamma)$ on
`EuclideanSpace ℝ (Fin dY)`, where $\Sigma_x \succeq 0$ and $\Gamma \succ 0$, then its
coordinatewise mean vector `vecMean P w` is zero. -/
theorem vecMean_eq_zero_of_hasLaw_smoothingNoise {Ω : Type*} [MeasurableSpace Ω]
    {dX dY : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (hErr : errCov.PosSemidef) (hΓ : Γ.PosDef)
    {P : MeasureTheory.Measure Ω} {w : Ω → Fin dY → ℝ}
    (hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (w ω))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin dY)) (H * errCov * Hᵀ + Γ)) P) :
    vecMean P w = 0 := by
  have hS : (H * errCov * Hᵀ + Γ).PosSemidef := (posDef_augObsCov H hErr hΓ).posSemidef
  ext i
  have hWi : HasLaw (fun ω ↦ w ω i)
      (gaussianReal 0 ((H * errCov * Hᵀ + Γ) i i).toNNReal) P := by
    simpa using (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin dY))) hS (i := i)).fun_comp_hasLaw hLaw
  rw [vecMean_apply, hWi.integral_eq, integral_id_gaussianReal, Pi.zero_apply]

/-- If an observation perturbation vector $w : \Omega \to \mathrm{Fin}\,d_{\mathcal{Y}} \to
\mathbb{R}$ has law $\mathcal{N}(0, H \Sigma_x H^\top + \Gamma)$ on
`EuclideanSpace ℝ (Fin dY)`, where $\Sigma_x \succeq 0$ and $\Gamma \succ 0$, then its
coordinatewise covariance matrix `vecCov P w` equals $H \Sigma_x H^\top + \Gamma$. -/
theorem vecCov_eq_of_hasLaw_smoothingNoise {Ω : Type*} [MeasurableSpace Ω]
    {dX dY : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (hErr : errCov.PosSemidef) (hΓ : Γ.PosDef)
    {P : MeasureTheory.Measure Ω} {w : Ω → Fin dY → ℝ}
    (hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (w ω))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin dY)) (H * errCov * Hᵀ + Γ)) P) :
    vecCov P w = H * errCov * Hᵀ + Γ := by
  have hS : (H * errCov * Hᵀ + Γ).PosSemidef := (posDef_augObsCov H hErr hΓ).posSemidef
  have : MeasureTheory.IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  ext i j
  rw [vecCov_apply]
  have hcov := covariance_map (μ := P)
    (X := fun z : EuclideanSpace ℝ (Fin dY) ↦ z i)
    (Y := fun z : EuclideanSpace ℝ (Fin dY) ↦ z j)
    (Z := fun ω ↦ WithLp.toLp 2 (w ω)) (by fun_prop) (by fun_prop) hLaw.aemeasurable
  simpa [Function.comp_def, hLaw.map_eq, covariance_eval_multivariateGaussian hS] using hcov.symm

/-- Fixed-lag smoothing Kalman gain
$\hat{K}_{j \mid i} = \hat{\Sigma}_{j, i+1 \mid i} H^\top
(H \hat{\Sigma}_{i+1, i+1 \mid i} H^\top + H \Sigma_x H^\top + \Gamma)^{-1}$. -/
noncomputable def smoothingGain {N_e dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (μ_lag μ_curr : Fin N_e → Fin dX → ℝ) :
    Matrix (Fin dX) (Fin dY) ℝ :=
  ensembleCrossCov μ_lag μ_curr * Hᵀ *
    (H * ensembleCovarianceMatrix μ_curr * Hᵀ + H * errCov * Hᵀ + Γ)⁻¹

/-- Definitional unfolding of `smoothingGain H errCov Γ μ_lag μ_curr`. -/
lemma smoothingGain_def {N_e dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (μ_lag μ_curr : Fin N_e → Fin dX → ℝ) :
    smoothingGain H errCov Γ μ_lag μ_curr =
      ensembleCrossCov μ_lag μ_curr * Hᵀ *
        (H * ensembleCovarianceMatrix μ_curr * Hᵀ + H * errCov * Hᵀ + Γ)⁻¹ := rfl

/-- Entry `(r, c)` of `smoothingGain H errCov Γ μ_lag μ_curr`. -/
@[simp, grind =] lemma smoothingGain_apply {N_e dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (μ_lag μ_curr : Fin N_e → Fin dX → ℝ)
    (r : Fin dX) (c : Fin dY) :
    smoothingGain H errCov Γ μ_lag μ_curr r c =
      (ensembleCrossCov μ_lag μ_curr * Hᵀ *
        (H * ensembleCovarianceMatrix μ_curr * Hᵀ + H * errCov * Hᵀ + Γ)⁻¹) r c := rfl

/-- Factorized expression for `smoothingGain` in terms of `smoothingInnovCov`. -/
lemma smoothingGain_eq_mul_inv_smoothingInnovCov {N_e dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (μ_lag μ_curr : Fin N_e → Fin dX → ℝ) :
    smoothingGain H errCov Γ μ_lag μ_curr =
      ensembleCrossCov μ_lag μ_curr * Hᵀ * (smoothingInnovCov H errCov Γ μ_curr)⁻¹ := rfl

/-- Block factorization of the augmented Kalman filter gain: the `m`-th lag block of
`kalmanFilterGain (augObsMatrix L H) (H * errCov * Hᵀ + Γ) augCov` equals `smoothingGain` between
lag `m` and lead `0`. -/
theorem kalmanFilterGain_augState_block {N_e L dY dX : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ)
    (m : Fin (L + 1)) (r : Fin dX) (c : Fin dY) :
    kalmanFilterGain (augObsMatrix L H) (H * errCov * Hᵀ + Γ)
        (ensembleCovarianceMatrix (fun n ↦ augStateFlatten (μ_ens n))) (m, r) c =
      smoothingGain H errCov Γ (fun n ↦ μ_ens n m) (fun n ↦ μ_ens n 0) r c := by
  rw [kalmanFilterGain_apply, Matrix.mul_apply]
  simp only [augObsMatrix_mul_augCov_mul_transpose, augCov_mul_augObsMatrix_transpose,
    smoothingGain_apply, add_assoc]
  rw [Matrix.mul_apply]

/-- Augmented EnKF correction update for ensemble member `n` in the fixed-lag state-space
formulation, using the augmented Kalman gain
`kalmanFilterGain (augObsMatrix L H) (H * errCov * Hᵀ + Γ) augCov`. -/
noncomputable def augEnKFUpdate {N_e L dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ)
    (w_pert : Fin N_e → Fin dY → ℝ) (n : Fin N_e) :
    (Fin (L + 1) × Fin dX) → ℝ :=
  let augEns : Fin N_e → (Fin (L + 1) × Fin dX) → ℝ :=
    fun k ↦ augStateFlatten (μ_ens k)
  let augCov := ensembleCovarianceMatrix augEns
  let K_aug := kalmanFilterGain (augObsMatrix L H) (H * errCov * Hᵀ + Γ) augCov
  augEns n + K_aug.mulVec (yObs + w_pert n - H.mulVec xNum - (augObsMatrix L H).mulVec (augEns n))

/-- Definitional unfolding of `augEnKFUpdate`. -/
lemma augEnKFUpdate_def {N_e L dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ)
    (w_pert : Fin N_e → Fin dY → ℝ) (n : Fin N_e) :
    augEnKFUpdate H errCov Γ yObs xNum μ_ens w_pert n =
      let augEns : Fin N_e → (Fin (L + 1) × Fin dX) → ℝ :=
        fun k ↦ augStateFlatten (μ_ens k)
      let augCov := ensembleCovarianceMatrix augEns
      let K_aug := kalmanFilterGain (augObsMatrix L H) (H * errCov * Hᵀ + Γ) augCov
      augEns n + K_aug.mulVec
        (yObs + w_pert n - H.mulVec xNum - (augObsMatrix L H).mulVec (augEns n)) := rfl

/-- Coordinatewise evaluation of `augEnKFUpdate` at `(m, r)`. -/
@[simp, grind =] lemma augEnKFUpdate_apply {N_e L dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ)
    (w_pert : Fin N_e → Fin dY → ℝ) (n : Fin N_e) (m : Fin (L + 1)) (r : Fin dX) :
    augEnKFUpdate H errCov Γ yObs xNum μ_ens w_pert n (m, r) =
      μ_ens n m r +
        ((kalmanFilterGain (augObsMatrix L H) (H * errCov * Hᵀ + Γ)
            (ensembleCovarianceMatrix fun k ↦ augStateFlatten (μ_ens k))).mulVec
          (yObs + w_pert n - H.mulVec xNum -
            (augObsMatrix L H).mulVec (augStateFlatten (μ_ens n)))) (m, r) := rfl

/-- Simplified lagwise fixed-lag smoothing update for ensemble member `n` at a lag time $j$
given its prior lag ensemble `μ_lag`, the current ensemble `μ_curr`, and observation
perturbation `w_pert`. -/
noncomputable def simplifiedSmoothingUpdate {N_e dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_lag μ_curr : Fin N_e → Fin dX → ℝ)
    (w_pert : Fin N_e → Fin dY → ℝ) (n : Fin N_e) : Fin dX → ℝ :=
  μ_lag n +
    (smoothingGain H errCov Γ μ_lag μ_curr).mulVec (yObs + w_pert n - H.mulVec (xNum + μ_curr n))

/-- Definitional unfolding of `simplifiedSmoothingUpdate`. -/
lemma simplifiedSmoothingUpdate_def {N_e dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_lag μ_curr : Fin N_e → Fin dX → ℝ)
    (w_pert : Fin N_e → Fin dY → ℝ) (n : Fin N_e) :
    simplifiedSmoothingUpdate H errCov Γ yObs xNum μ_lag μ_curr w_pert n =
      μ_lag n + (smoothingGain H errCov Γ μ_lag μ_curr).mulVec
        (yObs + w_pert n - H.mulVec (xNum + μ_curr n)) := rfl

/-- Coordinatewise evaluation of `simplifiedSmoothingUpdate` at `r`. -/
@[simp, grind =] lemma simplifiedSmoothingUpdate_apply {N_e dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_lag μ_curr : Fin N_e → Fin dX → ℝ)
    (w_pert : Fin N_e → Fin dY → ℝ) (n : Fin N_e) (r : Fin dX) :
    simplifiedSmoothingUpdate H errCov Γ yObs xNum μ_lag μ_curr w_pert n r =
      μ_lag n r +
        ((smoothingGain H errCov Γ μ_lag μ_curr).mulVec
          (yObs + w_pert n - H.mulVec (xNum + μ_curr n))) r := rfl

/-- Main fixed-lag smoothing equivalence: for every lag index `m : Fin (L + 1)` and ensemble member
`n : Fin N_e`, the `m`-th block of the augmented EnKF update equals the simplified lagwise
smoothing update using the cross-covariance between lag `m` and lead `0`. -/
theorem augEnKFUpdate_eq_simplifiedSmoothingUpdate {N_e L dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ)
    (w_pert : Fin N_e → Fin dY → ℝ) (m : Fin (L + 1)) (n : Fin N_e) :
    augBlock (augEnKFUpdate H errCov Γ yObs xNum μ_ens w_pert n) m =
      simplifiedSmoothingUpdate H errCov Γ yObs xNum
        (fun k ↦ μ_ens k m) (fun k ↦ μ_ens k 0) w_pert n := by
  ext r
  rw [augBlock_apply, augEnKFUpdate_apply, simplifiedSmoothingUpdate_apply]
  congr 1
  rw [augObsMatrix_mulVec, sub_sub, ← Matrix.mulVec_add]
  simp only [Matrix.mulVec, dotProduct, kalmanFilterGain_augState_block]

/-- Euclidean space bridge for the fixed-lag smoothing equivalence: lifting the augmented EnKF
update into `EuclideanSpace ℝ (Fin (L + 1) × Fin dX)` and extracting block `m` equals lifting
the simplified lagwise smoothing update into `EuclideanSpace ℝ (Fin dX)`. -/
theorem augEuclideanBlock_augEnKFUpdate {N_e L dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ)
    (w_pert : Fin N_e → Fin dY → ℝ) (m : Fin (L + 1)) (n : Fin N_e) :
    augEuclideanBlock (WithLp.toLp 2 (augEnKFUpdate H errCov Γ yObs xNum μ_ens w_pert n)) m =
      WithLp.toLp 2 (simplifiedSmoothingUpdate H errCov Γ yObs xNum
        (fun k ↦ μ_ens k m) (fun k ↦ μ_ens k 0) w_pert n) := by
  ext r
  change augBlock (augEnKFUpdate H errCov Γ yObs xNum μ_ens w_pert n) m r =
    simplifiedSmoothingUpdate H errCov Γ yObs xNum
      (fun k ↦ μ_ens k m) (fun k ↦ μ_ens k 0) w_pert n r
  rw [augEnKFUpdate_eq_simplifiedSmoothingUpdate]

/-- Terminal lag extraction: the final (`Fin.last L`) block of `augEnKFUpdate` yields the
fixed-lag smoothed update for $\mu_{t_{i+1-L}}$ conditioned on observations up to $t_{i+1}$. -/
theorem augBlock_last_augEnKFUpdate {N_e L dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ)
    (w_pert : Fin N_e → Fin dY → ℝ) (n : Fin N_e) :
    augBlock (augEnKFUpdate H errCov Γ yObs xNum μ_ens w_pert n) (Fin.last L) =
      simplifiedSmoothingUpdate H errCov Γ yObs xNum
        (fun k ↦ μ_ens k (Fin.last L)) (fun k ↦ μ_ens k 0) w_pert n :=
  augEnKFUpdate_eq_simplifiedSmoothingUpdate H errCov Γ yObs xNum μ_ens w_pert (Fin.last L) n

/-- Empirical mean consistency of the simplified fixed-lag smoothing ensemble when $N_e \ge 1$. -/
theorem ensembleMean_simplifiedSmoothingUpdate {N_e dX dY : ℕ} (hN : 0 < N_e)
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_lag μ_curr : Fin N_e → Fin dX → ℝ)
    (w_pert : Fin N_e → Fin dY → ℝ) :
    ensembleMean (fun n ↦ simplifiedSmoothingUpdate H errCov Γ yObs xNum μ_lag μ_curr w_pert n) =
      ensembleMean μ_lag + (smoothingGain H errCov Γ μ_lag μ_curr).mulVec
        (yObs + ensembleMean w_pert - H.mulVec (xNum + ensembleMean μ_curr)) := by
  have hNNe : (N_e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext r
  simp only [Pi.add_apply, ensembleMean_apply, simplifiedSmoothingUpdate_apply,
    Finset.sum_add_distrib, mul_add]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm (N_e : ℝ)⁻¹]
  congr 1
  have hInner : (N_e : ℝ)⁻¹ * ∑ n : Fin N_e,
        (yObs c + w_pert n c - ∑ j : Fin dX, H c j * (xNum j + μ_curr n j)) =
      yObs c + (N_e : ℝ)⁻¹ * ∑ n : Fin N_e, w_pert n c -
        ∑ j : Fin dX, H c j * (xNum j + (N_e : ℝ)⁻¹ * ∑ n : Fin N_e, μ_curr n j) := by
    have hH : ∑ n : Fin N_e, ∑ j : Fin dX, H c j * (xNum j + μ_curr n j) =
        ∑ j : Fin dX, ((N_e : ℝ) * (H c j * xNum j) + H c j * ∑ n : Fin N_e, μ_curr n j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hH, mul_sub, mul_add, inv_mul_cancel_left₀ hNNe]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_add, inv_mul_cancel_left₀ hNNe, mul_left_comm (N_e : ℝ)⁻¹ (H c j), ← mul_add]
  simpa only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, ensembleMean_apply] using
    hInner

/-- Sample covariance block consistency: block `(m₁, m₂)` of the updated augmented ensemble
covariance matrix equals the sample cross-covariance between the `m₁`-th and `m₂`-th updated
simplified smoothing ensembles. -/
theorem ensembleCovarianceMatrix_augEnKFUpdate_block {N_e L dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin (L + 1) → Fin dX → ℝ)
    (w_pert : Fin N_e → Fin dY → ℝ) (m₁ m₂ : Fin (L + 1)) (r c : Fin dX) :
    ensembleCovarianceMatrix (augEnKFUpdate H errCov Γ yObs xNum μ_ens w_pert)
        (m₁, r) (m₂, c) =
      ensembleCrossCov
        (fun n ↦ simplifiedSmoothingUpdate H errCov Γ yObs xNum
          (fun k ↦ μ_ens k m₁) (fun k ↦ μ_ens k 0) w_pert n)
        (fun n ↦ simplifiedSmoothingUpdate H errCov Γ yObs xNum
          (fun k ↦ μ_ens k m₂) (fun k ↦ μ_ens k 0) w_pert n) r c := by
  have hFlat : augEnKFUpdate H errCov Γ yObs xNum μ_ens w_pert =
      fun n ↦ augStateFlatten (fun m ↦ simplifiedSmoothingUpdate H errCov Γ yObs xNum
        (fun k ↦ μ_ens k m) (fun k ↦ μ_ens k 0) w_pert n) := by
    ext n ⟨m, i⟩
    change augBlock (augEnKFUpdate H errCov Γ yObs xNum μ_ens w_pert n) m i = _
    rw [augEnKFUpdate_eq_simplifiedSmoothingUpdate]
    rfl
  rw [hFlat, ensembleCovarianceMatrix_augStateFlatten]

/-- Non-degenerate coupled witness ($L = 1$, $d_{\mathcal{X}} = d_{\mathcal{Y}} = 2$, $N_e = 2$)
confirming joint inhabitation of positive semidefinite $\Sigma_x$, positive definite $\Gamma$,
non-diagonal off-block cross-covariance, invertible smoothing innovation covariance, nonzero
smoothing Kalman gain, and exact agreement between `augEnKFUpdate` and
`simplifiedSmoothingUpdate`. -/
theorem exists_nondegenerate_fixedLagSmoothing :
    ∃ (H errCov Γ : Matrix (Fin 2) (Fin 2) ℝ) (yObs : Fin 2 → ℝ) (xNum : Fin 2 → ℝ)
      (μ_ens : Fin 2 → Fin 2 → Fin 2 → ℝ) (w_pert : Fin 2 → Fin 2 → ℝ),
      errCov.PosSemidef ∧ Γ.PosDef ∧
      (smoothingInnovCov H errCov Γ (fun k ↦ μ_ens k 0)).PosDef ∧
      IsUnit (smoothingInnovCov H errCov Γ (fun k ↦ μ_ens k 0)) ∧
      smoothingGain H errCov Γ (fun k ↦ μ_ens k 1) (fun k ↦ μ_ens k 0) ≠ 0 ∧
      ∀ (m : Fin 2) (n : Fin 2),
        augBlock (augEnKFUpdate H errCov Γ yObs xNum μ_ens w_pert n) m =
          simplifiedSmoothingUpdate H errCov Γ yObs xNum
            (fun k ↦ μ_ens k m) (fun k ↦ μ_ens k 0) w_pert n := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
  let vOne : Fin 2 → ℝ := fun _ ↦ 1
  let errCov : Matrix (Fin 2) (Fin 2) ℝ := 1 + Matrix.vecMulVec vOne vOne
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1 + Matrix.vecMulVec vOne vOne
  let yObs : Fin 2 → ℝ := fun _ ↦ 1
  let xNum : Fin 2 → ℝ := fun _ ↦ 0
  let μ_ens : Fin 2 → Fin 2 → Fin 2 → ℝ := fun n m r ↦
    if n = 0 then (if m = 0 then (if r = 0 then 1 else 0) else (if r = 0 then 2 else 1))
    else 0
  let w_pert : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  have hErr : errCov.PosSemidef :=
    Matrix.PosDef.one.posSemidef.add (Matrix.posSemidef_vecMulVec_self_star vOne)
  have hΓ : Γ.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star vOne)
  have hS : (smoothingInnovCov H errCov Γ (fun k ↦ μ_ens k 0)).PosDef :=
    posDef_smoothingInnovCov (le_refl 2) H hErr hΓ _
  have hUnit : IsUnit (smoothingInnovCov H errCov Γ (fun k ↦ μ_ens k 0)) := hS.isUnit
  have hGain : smoothingGain H errCov Γ (fun k ↦ μ_ens k 1) (fun k ↦ μ_ens k 0) ≠ 0 := by
    intro hzero
    have hEntry : smoothingGain H errCov Γ (fun k ↦ μ_ens k 1) (fun k ↦ μ_ens k 0) 0 0 = 0 := by
      rw [hzero]; rfl
    let Smat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 17 / 2 | 0, 1 => 4 | 1, 0 => 4 | 1, 1 => 4
    have hInnov : smoothingInnovCov H errCov Γ (fun k ↦ μ_ens k 0) = Smat := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [smoothingInnovCov_apply, ensembleCovarianceMatrix_apply, ensembleMean_apply,
          Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
          Fin.sum_univ_two, H, errCov, Γ, vOne, μ_ens, Smat] <;>
        norm_num
    have hCrossH : ensembleCrossCov (fun k ↦ μ_ens k 1) (fun k ↦ μ_ens k 0) * Hᵀ =
        Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 / 2 | 1, 1 => 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [ensembleCrossCov_apply, ensembleMean_apply, Matrix.mul_apply,
          Fin.sum_univ_two, H, μ_ens] <;>
        norm_num
    have hInv : Smat⁻¹ =
        Matrix.of fun | 0, 0 => 2 / 9 | 0, 1 => -2 / 9 | 1, 0 => -2 / 9 | 1, 1 => 17 / 36 := by
      rw [Matrix.inv_eq_right_inv]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Smat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [smoothingGain_eq_mul_inv_smoothingInnovCov, hInnov, hCrossH, hInv] at hEntry
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hEntry
  exact ⟨H, errCov, Γ, yObs, xNum, μ_ens, w_pert, hErr, hΓ, hS, hUnit, hGain,
    fun m n ↦ augEnKFUpdate_eq_simplifiedSmoothingUpdate H errCov Γ yObs xNum μ_ens w_pert m n⟩

end SmoothingReduction

end Papers.arxiv_2607_26552
