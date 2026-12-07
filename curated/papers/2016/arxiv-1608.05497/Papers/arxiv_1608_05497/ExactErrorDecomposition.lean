module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanat Biswas, Li Qiao, Andrew Dempster, "A
   Novel a priori State Computation Strategy for the Unscented Kalman Filter to Improve
   Computational Efficiency", arXiv:1608.05497 (v1), https://arxiv.org/abs/1608.05497, DOI:
   https://doi.org/10.1109/TAC.2016.2599291. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_05497.UnscentedTransform

/-!
# Exact Algebraic Error Decompositions for Approximate Sigma-Point Filters

Exact algebraic error identities for the predicted mean, predicted error covariance, predicted
measurement mean, innovation, cross-covariance, innovation covariance, Kalman gain, posterior
state estimate, and posterior error covariance when replacing exact propagated sigma points
$\bm{Y}_i$ by approximate sigma points $\widetilde{\bm{Y}}_i$ (applicable to both the SPUKF
and the ESPUKF).

## Main declarations

* `Papers.arxiv_1608_05497.sigmaPointError`, `Papers.arxiv_1608_05497.meanError`,
  `Papers.arxiv_1608_05497.meanError_eq_weightedMean`,
  `Papers.arxiv_1608_05497.spukf_weightedMean_eq_center`,
  `Papers.arxiv_1608_05497.utMean_sub_spukfMean_eq`:
  sigma-point approximation error, pairwise first-order cancellation in the SPUKF predicted
  mean, and exact mean error formula.
* `Papers.arxiv_1608_05497.crossCovErrorTerm`,
  `Papers.arxiv_1608_05497.weightedCrossCov_eq_add`,
  `Papers.arxiv_1608_05497.weightedCov_eq_add`,
  `Papers.arxiv_1608_05497.ukf_weightedCov_eq_split`:
  exact bilinear covariance and cross-covariance error decompositions, specialized to the
  center-plus-tail splitting of the Julier–Uhlmann weights.
* `Papers.arxiv_1608_05497.innovation_eq_sub`, `Papers.arxiv_1608_05497.utInnovCov_eq_add`:
  measurement prediction, innovation, and innovation-covariance error decompositions.
* `Papers.arxiv_1608_05497.inv_add_eq_sub_mul_inv`, `Papers.arxiv_1608_05497.kalmanGainError`,
  `Papers.arxiv_1608_05497.utKalmanGain_eq_add`:
  exact matrix resolvent identity and Kalman-gain error decomposition.
* `Papers.arxiv_1608_05497.postMeanError`, `Papers.arxiv_1608_05497.utPostMean_eq_add`,
  `Papers.arxiv_1608_05497.postCovError`, `Papers.arxiv_1608_05497.utPostCov_eq_add`:
  exact posterior mean and posterior error covariance decompositions.

## Source correspondence

* Sections III-A-1 and III-A-2 (`Proposed_Strategy.tex`, `arXiv:1608.05497v1`): eqs. (23)–(35),
  eq. (36) (repaired), eq. (37), and eq. (38).

## Formalization notes

* Section III-A-2, eq. (36) in `Proposed_Strategy.tex` prints the inverse perturbation of
  $(\widetilde{\bm{S}} + \bm{S}_e)^{-1}$ as
  $\widetilde{\bm{S}}^{-1} - \widetilde{\bm{S}}^{-1}\bm{S}_e(\bm{S}_e +
  \bm{S}_e\widetilde{\bm{S}}^{-1}\bm{S}_e)\bm{S}_e\widetilde{\bm{S}}^{-1}$, omitting the inverse
  superscript in the Woodbury step (for $n = 1$, $\widetilde{S} = 1$, $S_e = 1$, the LHS is $1/2$
  while the RHS is $-1$). Here we formalize the exact resolvent decomposition
  $(\widetilde{\bm{S}} + \bm{S}_e)^{-1} = \widetilde{\bm{S}}^{-1} -
  \widetilde{\bm{S}}^{-1}\bm{S}_e(\widetilde{\bm{S}} + \bm{S}_e)^{-1}$.
-/

@[expose] public section

namespace Papers.arxiv_1608_05497

noncomputable section

open Matrix PaperLib.Quadrature

/-! ### 1. Sigma-point approximation error and predicted mean decomposition -/

section MeanError

/-- Pointwise sigma-point approximation error $\bm{e}_i = \bm{Y}_i - \widetilde{\bm{Y}}_i$. -/
def sigmaPointError {ι : Type*} {n : ℕ} (Y YTil : ι → (Fin n → ℝ)) (i : ι) : Fin n → ℝ :=
  Y i - YTil i

/-- Definitional unfolding of `sigmaPointError`. -/
lemma sigmaPointError_def {ι : Type*} {n : ℕ} (Y YTil : ι → (Fin n → ℝ)) :
    sigmaPointError Y YTil = fun i ↦ Y i - YTil i := rfl

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Predicted mean approximation error $\bar{\bm{e}} = \widehat{\bm{Y}}^- -
\widetilde{\bm{Y}}^-$. -/
def meanError (w : ι → ℝ) (Y YTil : ι → (Fin n → ℝ)) : Fin n → ℝ :=
  weightedMean w Y - weightedMean w YTil

/-- Definitional unfolding of `meanError`. -/
lemma meanError_def (w : ι → ℝ) (Y YTil : ι → (Fin n → ℝ)) :
    meanError w Y YTil = weightedMean w Y - weightedMean w YTil := rfl

/-- The predicted mean error equals the weighted average $\sum_i W_i \bm{e}_i$ of the
pointwise sigma-point errors. -/
theorem meanError_eq_weightedMean (w : ι → ℝ) (Y YTil : ι → (Fin n → ℝ)) :
    meanError w Y YTil = weightedMean w (sigmaPointError Y YTil) := by
  simp only [meanError_def, weightedMean_def, sigmaPointError_def, smul_sub,
    Finset.sum_sub_distrib]

/-- Under symmetric sigma-point deviations $\Delta \bm{Y}_{n+j} = -\Delta \bm{Y}_j$, the
first-order directional derivatives cancel pairwise so the SPUKF predicted mean equals the
propagated central state $G(\bm{y}_0)$. -/
theorem spukf_weightedMean_eq_center {n : ℕ} (κ : ℝ) (hκ : (n : ℝ) + κ ≠ 0)
    (G : (Fin n → ℝ) → (Fin n → ℝ)) (y₀ : Fin n → ℝ) (ΔY : SigmaPointIdx n → (Fin n → ℝ))
    (hsym : ∀ j : Fin n, ΔY (some (j, false)) = -ΔY (some (j, true))) :
    weightedMean (ukfWeight n κ) (spukfSigmaPoints G y₀ ΔY) = G y₀ := by
  rw [weightedMean_def, Fintype.sum_option, spukfSigmaPoints_none, Fintype.sum_prod_type]
  have htail : ∑ j : Fin n, ∑ b : Bool,
      ukfWeight n κ (some (j, b)) • spukfSigmaPoints G y₀ ΔY (some (j, b)) =
      ∑ j : Fin n, ∑ b : Bool, ukfWeight n κ (some (j, b)) • G y₀ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fintype.sum_bool, spukfSigmaPoints_some, spukfApproxPoint_def, hsym j,
      map_neg, ukfWeight_some, smul_add, smul_neg]
    abel
  rw [htail]
  simp only [ukfWeight_some, ukfWeight_none, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_bool, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul]
  have hw : κ / ((n : ℝ) + κ) + (n : ℝ) * (((2 : ℕ) : ℝ) * (1 / (2 * ((n : ℝ) + κ)))) = 1 := by
    norm_num
    field_simp [hκ]
    ring
  rw [hw, one_smul]

/-- Exact mean prediction error $\widehat{\bm{Y}}^- - \widetilde{\bm{Y}}^- =
\frac{1}{2(n+\kappa)} \sum_{i=1}^{2n} \bm{e}_i$ when the central sigma point is exact
($\bm{Y}_0 = G(\bm{y}_0)$). -/
theorem utMean_sub_spukfMean_eq {n : ℕ} (κ : ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (y₀ : Fin n → ℝ) (ΔY : SigmaPointIdx n → (Fin n → ℝ))
    (Y : SigmaPointIdx n → (Fin n → ℝ)) (hY0 : Y none = G y₀) :
    weightedMean (ukfWeight n κ) Y - weightedMean (ukfWeight n κ) (spukfSigmaPoints G y₀ ΔY) =
      (1 / (2 * ((n : ℝ) + κ))) •
        ∑ p : Fin n × Bool, sigmaPointError Y (spukfSigmaPoints G y₀ ΔY) (some p) := by
  rw [← meanError_def, meanError_eq_weightedMean, weightedMean_def, Fintype.sum_option]
  have he0 : sigmaPointError Y (spukfSigmaPoints G y₀ ΔY) none = 0 := by
    simp [sigmaPointError_def, hY0]
  simp only [he0, smul_zero, zero_add, ukfWeight_some, ← Finset.smul_sum]

end MeanError

/-! ### 2. Exact covariance and cross-covariance error decompositions -/

section CovarianceError

variable {ι : Type*} [Fintype ι] {n m : ℕ}

/-- Exact bilinear perturbation remainder in the cross-covariance $\bm{P}_{UV} -
\widetilde{\bm{P}}_{UV}$ induced by replacing $(U_i, V_i)$ with $(U'_i, V'_i)$. -/
def crossCovErrorTerm (w : ι → ℝ) (U U' : ι → (Fin n → ℝ))
    (V V' : ι → (Fin m → ℝ)) : Matrix (Fin n) (Fin m) ℝ :=
  let eU := sigmaPointError U U'
  let eV := sigmaPointError V V'
  let eBarU := meanError w U U'
  let eBarV := meanError w V V'
  let μU' := weightedMean w U'
  let μV' := weightedMean w V'
  ∑ i, w i • (vecMulVec (eU i - eBarU) (V' i - μV') +
    vecMulVec (U' i - μU') (eV i - eBarV) +
    vecMulVec (eU i - eBarU) (eV i - eBarV))

/-- Definitional unfolding of `crossCovErrorTerm`. -/
lemma crossCovErrorTerm_def (w : ι → ℝ) (U U' : ι → (Fin n → ℝ))
    (V V' : ι → (Fin m → ℝ)) :
    crossCovErrorTerm w U U' V V' =
      ∑ i, w i • (vecMulVec (sigmaPointError U U' i - meanError w U U')
          (V' i - weightedMean w V') +
        vecMulVec (U' i - weightedMean w U')
          (sigmaPointError V V' i - meanError w V V') +
        vecMulVec (sigmaPointError U U' i - meanError w U U')
          (sigmaPointError V V' i - meanError w V V')) := rfl

private lemma vecMulVec_add_add {n m : ℕ} (a δa : Fin n → ℝ) (b δb : Fin m → ℝ) :
    vecMulVec (a + δa) (b + δb) =
      vecMulVec a b + (vecMulVec δa b + vecMulVec a δb + vecMulVec δa δb) := by
  ext r c
  simp only [vecMulVec_apply, Pi.add_apply, Matrix.add_apply]
  ring

/-- Exact cross-covariance decomposition $\bm{P}_{UV} = \widetilde{\bm{P}}_{UV} +
\bm{P}_{e_{UV}}$ (eq. (34)). -/
theorem weightedCrossCov_eq_add (w : ι → ℝ) (U U' : ι → (Fin n → ℝ))
    (V V' : ι → (Fin m → ℝ)) :
    weightedCrossCov w U V = weightedCrossCov w U' V' + crossCovErrorTerm w U U' V V' := by
  rw [weightedCrossCov_def, weightedCrossCov_def, crossCovErrorTerm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hU : U i - weightedMean w U =
      (U' i - weightedMean w U') + (sigmaPointError U U' i - meanError w U U') := by
    simp only [sigmaPointError_def, meanError_def]
    abel
  have hV : V i - weightedMean w V =
      (V' i - weightedMean w V') + (sigmaPointError V V' i - meanError w V V') := by
    simp only [sigmaPointError_def, meanError_def]
    abel
  rw [hU, hV, vecMulVec_add_add, smul_add]

/-- Exact sample-covariance decomposition $\bm{P}_{UU} = \widetilde{\bm{P}}_{UU} +
\bm{P}_{UU_e}$ (eqs. (30) and (35)). -/
theorem weightedCov_eq_add (w : ι → ℝ) (U U' : ι → (Fin n → ℝ)) :
    weightedCov w U = weightedCov w U' + crossCovErrorTerm w U U' U U' := by
  simpa only [weightedCov_def, weightedCrossCov_def] using weightedCrossCov_eq_add w U U' U U'

/-- Center-plus-tail expansion of the predicted covariance error $\bm{P}_{YY_e}$ for
Julier–Uhlmann weights when $\bm{Y}_0 = \widetilde{\bm{Y}}_0$ (`Proposed_Strategy.tex` lines
68–72). -/
theorem ukf_weightedCov_eq_split {n : ℕ} (κ : ℝ)
    (Y YTil : SigmaPointIdx n → (Fin n → ℝ)) (hY0 : Y none = YTil none) :
    let w := ukfWeight n κ
    let e := sigmaPointError Y YTil
    let eBar := meanError w Y YTil
    let yTilMean := weightedMean w YTil
    weightedCov w Y = weightedCov w YTil +
      (κ / ((n : ℝ) + κ)) • (vecMulVec eBar eBar -
        vecMulVec eBar (YTil none - yTilMean) -
        vecMulVec (YTil none - yTilMean) eBar) +
      (1 / (2 * ((n : ℝ) + κ))) • ∑ p : Fin n × Bool,
        (vecMulVec (e (some p) - eBar) (YTil (some p) - yTilMean) +
          vecMulVec (YTil (some p) - yTilMean) (e (some p) - eBar) +
          vecMulVec (e (some p) - eBar) (e (some p) - eBar)) := by
  dsimp only
  have he0 : sigmaPointError Y YTil none = 0 := by simp [sigmaPointError_def, hY0]
  rw [weightedCov_eq_add (ukfWeight n κ) Y YTil, crossCovErrorTerm_def, Fintype.sum_option,
    ← add_assoc]
  congr 1
  · congr 1
    simp only [ukfWeight_none, he0, zero_sub]
    congr 1
    ext r c
    simp only [vecMulVec_apply, Pi.neg_apply, Matrix.sub_apply, Matrix.add_apply]
    ring
  · simp only [ukfWeight_some, ← Finset.smul_sum]

end CovarianceError

/-! ### 3. Measurement, innovation, Kalman gain, and posterior error decompositions -/

section PosteriorError

variable {ι : Type*} [Fintype ι] {n m : ℕ}

/-- Innovation perturbation identity $\Delta \bm{Z} = \Delta \widetilde{\bm{Z}} -
\bar{\bm{e}}_z$. -/
theorem innovation_eq_sub (w : ι → ℝ) (Z ZTil : ι → (Fin m → ℝ)) (zMeas : Fin m → ℝ) :
    zMeas - weightedMean w Z = (zMeas - weightedMean w ZTil) - meanError w Z ZTil := by
  rw [meanError_def]
  abel

/-- Exact innovation covariance decomposition $\bm{S} = \widetilde{\bm{S}} + \bm{S}_e$
(eq. (35)). -/
theorem utInnovCov_eq_add (w : ι → ℝ) (Z ZTil : ι → (Fin m → ℝ))
    (R : Matrix (Fin m) (Fin m) ℝ) :
    utInnovCov w Z R = utInnovCov w ZTil R + crossCovErrorTerm w Z ZTil Z ZTil := by
  rw [utInnovCov_def, utInnovCov_def, weightedCov_eq_add w Z ZTil]
  abel

/-- Exact matrix resolvent identity
$(\widetilde{\bm{S}} + \bm{S}_e)^{-1} = \widetilde{\bm{S}}^{-1} -
\widetilde{\bm{S}}^{-1}\bm{S}_e(\widetilde{\bm{S}} + \bm{S}_e)^{-1}$
for invertible $\widetilde{\bm{S}}$ and $\widetilde{\bm{S}} + \bm{S}_e$. -/
theorem inv_add_eq_sub_mul_inv
    {S_tilde S_e : Matrix (Fin m) (Fin m) ℝ}
    (hS_tilde : IsUnit S_tilde) (hS : IsUnit (S_tilde + S_e)) :
    (S_tilde + S_e)⁻¹ = S_tilde⁻¹ - S_tilde⁻¹ * S_e * (S_tilde + S_e)⁻¹ := by
  have h1 : S_tilde * S_tilde⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (S_tilde.isUnit_iff_isUnit_det.mp hS_tilde)
  have h2 : (S_tilde + S_e) * (S_tilde + S_e)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((S_tilde + S_e).isUnit_iff_isUnit_det.mp hS)
  have hleft : S_tilde * (S_tilde + S_e)⁻¹ =
      S_tilde * (S_tilde⁻¹ - S_tilde⁻¹ * S_e * (S_tilde + S_e)⁻¹) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc S_tilde (S_tilde⁻¹ * S_e),
      ← Matrix.mul_assoc S_tilde S_tilde⁻¹, h1, Matrix.one_mul]
    have hsplit : (S_tilde + S_e) * (S_tilde + S_e)⁻¹ =
        S_tilde * (S_tilde + S_e)⁻¹ + S_e * (S_tilde + S_e)⁻¹ := Matrix.add_mul _ _ _
    rw [h2] at hsplit
    calc
      S_tilde * (S_tilde + S_e)⁻¹
        = (S_tilde * (S_tilde + S_e)⁻¹ + S_e * (S_tilde + S_e)⁻¹) - S_e * (S_tilde + S_e)⁻¹ := by
            abel
      _ = 1 - S_e * (S_tilde + S_e)⁻¹ := by rw [← hsplit]
  exact hS_tilde.mul_left_cancel hleft

/-- Exact Kalman-gain perturbation $\bm{K}_e = \bm{K} - \widetilde{\bm{K}}$ arising from
$\bm{P}_{YZ} = \widetilde{\bm{P}}_{YZ} + \bm{P}_{e_{YZ}}$ and
$\bm{S} = \widetilde{\bm{S}} + \bm{S}_e$ (repaired form of eq. (36)). -/
def kalmanGainError (P_tilde P_e : Matrix (Fin n) (Fin m) ℝ)
    (S_tilde S_e : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  P_e * S_tilde⁻¹ - (P_tilde + P_e) * (S_tilde⁻¹ * S_e * (S_tilde + S_e)⁻¹)

/-- Definitional unfolding of `kalmanGainError`. -/
lemma kalmanGainError_def (P_tilde P_e : Matrix (Fin n) (Fin m) ℝ)
    (S_tilde S_e : Matrix (Fin m) (Fin m) ℝ) :
    kalmanGainError P_tilde P_e S_tilde S_e =
      P_e * S_tilde⁻¹ - (P_tilde + P_e) * (S_tilde⁻¹ * S_e * (S_tilde + S_e)⁻¹) := rfl

/-- Exact Kalman-gain decomposition $\bm{K} = \widetilde{\bm{K}} + \bm{K}_e$. -/
theorem utKalmanGain_eq_add
    (P_tilde P_e : Matrix (Fin n) (Fin m) ℝ)
    {S_tilde S_e : Matrix (Fin m) (Fin m) ℝ}
    (hS_tilde : IsUnit S_tilde) (hS : IsUnit (S_tilde + S_e)) :
    utKalmanGain (P_tilde + P_e) (S_tilde + S_e) =
      utKalmanGain P_tilde S_tilde + kalmanGainError P_tilde P_e S_tilde S_e := by
  rw [utKalmanGain_def, utKalmanGain_def, kalmanGainError_def]
  conv_lhs => rw [inv_add_eq_sub_mul_inv hS_tilde hS]
  rw [Matrix.mul_sub (P_tilde + P_e), Matrix.add_mul P_tilde P_e S_tilde⁻¹]
  abel

/-- Exact posterior state error $\widehat{\bm{Y}}^+ - \widetilde{\bm{Y}}^+$
(eq. (37)). -/
def postMeanError (K_tilde K_e : Matrix (Fin n) (Fin m) ℝ)
    (eBar : Fin n → ℝ) (eBarZ ΔZTil : Fin m → ℝ) : Fin n → ℝ :=
  eBar + K_e *ᵥ ΔZTil - K_tilde *ᵥ eBarZ - K_e *ᵥ eBarZ

/-- Definitional unfolding of `postMeanError`. -/
lemma postMeanError_def (K_tilde K_e : Matrix (Fin n) (Fin m) ℝ)
    (eBar : Fin n → ℝ) (eBarZ ΔZTil : Fin m → ℝ) :
    postMeanError K_tilde K_e eBar eBarZ ΔZTil =
      eBar + K_e *ᵥ ΔZTil - K_tilde *ᵥ eBarZ - K_e *ᵥ eBarZ := rfl

/-- Exact posterior mean decomposition $\widehat{\bm{Y}}^+ = \widetilde{\bm{Y}}^+ +
\bar{\bm{e}} + \bm{K}_e \Delta\widetilde{\bm{Z}} - \widetilde{\bm{K}}\bar{\bm{e}}_z -
\bm{K}_e\bar{\bm{e}}_z$ (eq. (37)). -/
theorem utPostMean_eq_add (yTilMean : Fin n → ℝ) (eBar : Fin n → ℝ)
    (K_tilde K_e : Matrix (Fin n) (Fin m) ℝ) (zMeas zTilMean eBarZ : Fin m → ℝ) :
    utPostMean (yTilMean + eBar) (K_tilde + K_e) zMeas (zTilMean + eBarZ) =
      utPostMean yTilMean K_tilde zMeas zTilMean +
        postMeanError K_tilde K_e eBar eBarZ (zMeas - zTilMean) := by
  ext i
  simp only [utPostMean_def, postMeanError_def, Pi.add_apply, Pi.sub_apply, mulVec, dotProduct]
  simp only [Matrix.add_apply, add_assoc, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  rw [add_left_comm (∑ x, _), ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Exact posterior covariance error $\bm{P}_{YY}^+ - \widetilde{\bm{P}}_{YY}^+$
(eq. (38)). -/
def postCovError (P_YY_e : Matrix (Fin n) (Fin n) ℝ) (K_tilde K_e : Matrix (Fin n) (Fin m) ℝ)
    (S_tilde S_e : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P_YY_e - (K_tilde * S_e * K_tildeᵀ + K_tilde * S_tilde * K_eᵀ +
    K_tilde * S_e * K_eᵀ + K_e * S_tilde * K_tildeᵀ +
    K_e * S_e * K_tildeᵀ + K_e * S_tilde * K_eᵀ + K_e * S_e * K_eᵀ)

/-- Definitional unfolding of `postCovError`. -/
lemma postCovError_def (P_YY_e : Matrix (Fin n) (Fin n) ℝ) (K_tilde K_e : Matrix (Fin n) (Fin m) ℝ)
    (S_tilde S_e : Matrix (Fin m) (Fin m) ℝ) :
    postCovError P_YY_e K_tilde K_e S_tilde S_e =
      P_YY_e - (K_tilde * S_e * K_tildeᵀ + K_tilde * S_tilde * K_eᵀ +
        K_tilde * S_e * K_eᵀ + K_e * S_tilde * K_tildeᵀ +
        K_e * S_e * K_tildeᵀ + K_e * S_tilde * K_eᵀ + K_e * S_e * K_eᵀ) := rfl

/-- Exact posterior covariance decomposition $\bm{P}_{YY}^+ = \widetilde{\bm{P}}_{YY}^+ +
\bm{P}_{YY_e} - [\dots]$ (eq. (38)). -/
theorem utPostCov_eq_add (P_YY_tilde P_YY_e : Matrix (Fin n) (Fin n) ℝ)
    (K_tilde K_e : Matrix (Fin n) (Fin m) ℝ) (S_tilde S_e : Matrix (Fin m) (Fin m) ℝ) :
    utPostCov (P_YY_tilde + P_YY_e) (K_tilde + K_e) (S_tilde + S_e) =
      utPostCov P_YY_tilde K_tilde S_tilde +
        postCovError P_YY_e K_tilde K_e S_tilde S_e := by
  rw [utPostCov_def, utPostCov_def, postCovError_def]
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  abel

end PosteriorError

end

end Papers.arxiv_1608_05497
