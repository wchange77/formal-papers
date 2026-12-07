module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Østergaard, Sangeeth Geetha
   Jayaprakash, Rodrigo Ordoñez, "Rate-Distortion under Neural Tracking of Speech: A Directed
   Redundancy Approach", arXiv:2501.16762 (v1), https://arxiv.org/abs/2501.16762. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16762.Defs

/-!
# Backward Linear Stimulus Reconstruction, Ridge Decoder, and Correlation Distortion

Formalizes Section 4.1 (`\label{eq:recon}`, Eqs. (6)–(7)) and Figure 3
decibel-distortion properties of Østergaard, Jayaprakash, and Ordoñez (`arXiv:2501.16762v1`)
under standard Lean axioms only:
1. Backward stimulus reconstruction and lagged design-matrix bridge.
2. Ridge and OLS linear decoder optimality, `posDef_ridgeDecoderMatrix`, normal equations, and
   shift-matrix optimality (Eq. (6)).
3. Normalized MSE–correlation identities (Eq. (7)): `variance_eq_integral_sq_of_integral_eq_zero`,
   `covariance_eq_integral_mul_of_integral_eq_zero`, scalar, Hilbert-space, `EuclideanSpace ℝ ι`,
   and empirical forms.
4. Correlation distortion, domain-guarded (`|\rho| < 1`) decibel
   distortion properties (Fig. 3), and the Rademacher benchmark.

## Source correspondence & errata

`main.tex` (`arXiv:2501.16762v1`), Section 4.1 (lines 290–309) and Figure 3 (lines 397, 405–417).
Source discrepancies: none in Section 4.1.
-/

public section

noncomputable section

open scoped BigOperators Matrix ProbabilityTheory InnerProductSpace
open MeasureTheory ProbabilityTheory Set Matrix

namespace Papers.arxiv_2501_16762

/-! ### 1. Backward linear stimulus reconstruction and design-matrix bridge -/

section StimulusReconstruction

variable {Time Delay Chan : Type*}

/-- Coincidence of `reconstructStimulusShift` and `reconstructStimulus` on
`{τ : ℤ // τ ∈ delays}`. -/
theorem reconstructStimulusShift_eq_reconstructStimulus [Fintype Chan]
    (r : ℤ → Chan → ℝ) (delays : Finset ℤ) (g : ℤ → Chan → ℝ) (t : ℤ) :
    reconstructStimulusShift r delays g t =
      reconstructStimulus (Time := ℤ) (Delay := {τ : ℤ // τ ∈ delays})
        (fun t' τ c ↦ r (t' + τ.1) c) (fun τ c ↦ g τ.1 c) t := by
  rw [reconstructStimulusShift_def, reconstructStimulus_apply]
  exact Finset.sum_congr rfl fun c _ ↦
    (Finset.sum_coe_sort delays (fun τ ↦ r (t + τ) c * g τ c)).symm

/-- **Matrix-vector representation of backward stimulus reconstruction**:
$\hat{s}_t = \sum_c \sum_\tau r(t + \tau, c)\, g(\tau, c) = (R \mathbf{g})_t$. -/
theorem reconstructStimulus_eq_mulVec [Fintype Delay] [Fintype Chan]
    (r : Time → Delay → Chan → ℝ) (g : Delay → Chan → ℝ) :
    reconstructStimulus r g = laggedResponseMatrix r *ᵥ fun p : Delay × Chan ↦ g p.1 p.2 := by
  funext t
  rw [reconstructStimulus_apply, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
    rw [laggedResponseMatrix_apply]

/-- **Shift-indexed matrix-vector representation** (Eq. `\label{eq:recon}`): for
$t \in \mathrm{times}$, `reconstructStimulusShift r delays g t.1` equals the $t$-th entry of
`laggedResponseMatrixShift r times delays *ᵥ fun p ↦ g p.1.1 p.2`. -/
theorem reconstructStimulusShift_eq_mulVec [Fintype Chan]
    (r : ℤ → Chan → ℝ) (times delays : Finset ℤ) (g : ℤ → Chan → ℝ)
    (t : {t : ℤ // t ∈ times}) :
    reconstructStimulusShift r delays g t.1 =
      (laggedResponseMatrixShift r times delays *ᵥ fun p ↦ g p.1.1 p.2) t := by
  rw [reconstructStimulusShift_eq_reconstructStimulus, reconstructStimulus_eq_mulVec]
  simp only [mulVec, dotProduct, laggedResponseMatrix_apply, laggedResponseMatrixShift_apply]

/-! ### 2. Ridge and OLS linear decoder optimality (Equation (6)) -/

section RidgeDecoder

variable [Fintype Time] [Fintype Delay] [Fintype Chan]

/-- At $\lambda = 0$, `ridgeDecoderObjective R 0 s g` equals
`ProbabilityTheory.olsObjective R s g`. -/
@[simp, grind =]
theorem ridgeDecoderObjective_zero (R : Matrix Time (Delay × Chan) ℝ) (s : Time → ℝ)
    (g : Delay × Chan → ℝ) :
    ridgeDecoderObjective R 0 s g = ProbabilityTheory.olsObjective R s g := by
  simp [ridgeDecoderObjective_def]

variable [DecidableEq Delay] [DecidableEq Chan]

/-- Bridge between `ridgeLinearDecoder` and `ProbabilityTheory.ridgeMean`. -/
theorem ridgeLinearDecoder_eq_ridgeMean (R : Matrix Time (Delay × Chan) ℝ) (regParam : ℝ)
    (s : Time → ℝ) :
    ridgeLinearDecoder R regParam s = ProbabilityTheory.ridgeMean R (fun _ ↦ regParam) s := by
  rw [ridgeLinearDecoder_def, ProbabilityTheory.ridgeMean_def,
    ProbabilityTheory.ridgePrecision_def]

/-- At $\lambda = 0$, `ridgeLinearDecoder R 0 s` equals
`ProbabilityTheory.multipleOlsEstimate R s`. -/
theorem ridgeLinearDecoder_zero_eq_multipleOlsEstimate (R : Matrix Time (Delay × Chan) ℝ)
    (s : Time → ℝ) :
    ridgeLinearDecoder R 0 s = ProbabilityTheory.multipleOlsEstimate R s := by
  rw [ridgeLinearDecoder_eq_ridgeMean, ProbabilityTheory.ridgeMean_def,
    show (fun _ : Delay × Chan ↦ (0 : ℝ)) = 0 from rfl,
    ProbabilityTheory.ridgePrecision_zero, ProbabilityTheory.multipleOlsEstimate_def,
    ProbabilityTheory.gramMatrix_def]

omit [Fintype Delay] [Fintype Chan] in
/-- For $\lambda > 0$, the regularized Gram matrix $R^\top R + \lambda I$ is positive definite. -/
theorem posDef_ridgeDecoderMatrix [Finite Delay] [Finite Chan]
    (R : Matrix Time (Delay × Chan) ℝ) {regParam : ℝ} (hreg : 0 < regParam) :
    (Rᵀ * R + Matrix.diagonal (fun _ : Delay × Chan ↦ regParam)).PosDef :=
  ProbabilityTheory.posDef_ridgePrecision R fun _ ↦ hreg

/-- For $\lambda > 0$, `ridgeLinearDecoder R λ s` satisfies the regularized normal equations
$(R^\top R + \lambda I)\mathbf{g} = R^\top s$. -/
theorem ridgeLinearDecoder_normalEq (R : Matrix Time (Delay × Chan) ℝ) {regParam : ℝ}
    (hreg : 0 < regParam) (s : Time → ℝ) :
    (Rᵀ * R + Matrix.diagonal (fun _ ↦ regParam)) *ᵥ ridgeLinearDecoder R regParam s =
      Rᵀ *ᵥ s := by
  have hA := posDef_ridgeDecoderMatrix R hreg
  rw [ridgeLinearDecoder_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]

/-- **Quadratic completion of the square for the ridge decoder objective**: for $\lambda > 0$,
$\mathcal{J}_\lambda(\mathbf{g}) = \mathcal{J}_\lambda(\mathbf{g}^*) +
(\mathbf{g} - \mathbf{g}^*)^\top (R^\top R + \lambda I) (\mathbf{g} - \mathbf{g}^*)$. -/
theorem ridgeDecoderObjective_eq_add_quad (R : Matrix Time (Delay × Chan) ℝ) {regParam : ℝ}
    (hreg : 0 < regParam) (s : Time → ℝ) (g : Delay × Chan → ℝ) :
    ridgeDecoderObjective R regParam s g =
      ridgeDecoderObjective R regParam s (ridgeLinearDecoder R regParam s) +
        (g - ridgeLinearDecoder R regParam s) ⬝ᵥ
          ((Rᵀ * R + Matrix.diagonal (fun _ ↦ regParam)) *ᵥ
            (g - ridgeLinearDecoder R regParam s)) := by
  have hdot (u : Delay × Chan → ℝ) : ridgeDecoderObjective R regParam s u =
      (s - R *ᵥ u) ⬝ᵥ (s - R *ᵥ u) + u ⬝ᵥ (Matrix.diagonal (fun _ ↦ regParam) *ᵥ u) := by
    rw [ridgeDecoderObjective_def, dotProduct, dotProduct, Finset.mul_sum]
    simp [Pi.sub_apply, sq, mulVec_diagonal, mul_left_comm]
  have hcomp1 := ProbabilityTheory.ridge_completion_of_square R (ψ := fun _ ↦ regParam)
    (fun _ ↦ hreg) s g
  have hcomp2 := ProbabilityTheory.ridge_completion_of_square R (ψ := fun _ ↦ regParam)
    (fun _ ↦ hreg) s (ridgeLinearDecoder R regParam s)
  rw [← ridgeLinearDecoder_eq_ridgeMean] at hcomp1 hcomp2
  simp only [sub_self, mulVec_zero, zero_dotProduct, zero_add] at hcomp2
  rw [hdot g, hdot (ridgeLinearDecoder R regParam s), hcomp1, hcomp2,
    ProbabilityTheory.ridgePrecision_def]
  ring

/-- **Global optimality of the regularized linear decoder**: for $\lambda > 0$,
`ridgeLinearDecoder R λ s` minimizes `ridgeDecoderObjective R λ s` over `Set.univ`. -/
theorem isMinOn_ridgeDecoderObjective_ridgeLinearDecoder (R : Matrix Time (Delay × Chan) ℝ)
    {regParam : ℝ} (hreg : 0 < regParam) (s : Time → ℝ) :
    IsMinOn (ridgeDecoderObjective R regParam s) Set.univ (ridgeLinearDecoder R regParam s) := by
  intro g _
  have hnn : 0 ≤ (g - ridgeLinearDecoder R regParam s) ⬝ᵥ
      ((Rᵀ * R + Matrix.diagonal (fun _ ↦ regParam)) *ᵥ
        (g - ridgeLinearDecoder R regParam s)) := by
    simpa only [star_trivial] using
      (posDef_ridgeDecoderMatrix R hreg).posSemidef.dotProduct_mulVec_nonneg
        (g - ridgeLinearDecoder R regParam s)
  simp only [Set.mem_ofPred_eq]; rw [ridgeDecoderObjective_eq_add_quad R hreg s g]; linarith

/-- **Strict uniqueness of the optimal regularized linear decoder**: for $\lambda > 0$, `g`
minimizes `ridgeDecoderObjective R λ s` on `Set.univ` iff `g = ridgeLinearDecoder R λ s`. -/
theorem ridgeDecoderObjective_unique_min (R : Matrix Time (Delay × Chan) ℝ) {regParam : ℝ}
    (hreg : 0 < regParam) (s : Time → ℝ) (g : Delay × Chan → ℝ) :
    IsMinOn (ridgeDecoderObjective R regParam s) Set.univ g ↔
      g = ridgeLinearDecoder R regParam s := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ isMinOn_ridgeDecoderObjective_ridgeLinearDecoder R hreg s⟩
  have hle := hmin (Set.mem_univ (ridgeLinearDecoder R regParam s))
  simp only [Set.mem_ofPred_eq] at hle
  rw [ridgeDecoderObjective_eq_add_quad R hreg s g] at hle
  rcases eq_or_ne g (ridgeLinearDecoder R regParam s) with rfl | hne
  · rfl
  · have hpos : 0 < (g - ridgeLinearDecoder R regParam s) ⬝ᵥ
        ((Rᵀ * R + Matrix.diagonal (fun _ ↦ regParam)) *ᵥ
          (g - ridgeLinearDecoder R regParam s)) := by
      simpa only [star_trivial] using
        (posDef_ridgeDecoderMatrix R hreg).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith

/-- **Unregularized least-squares optimality at $\lambda = 0$**: when `R.mulVec` is injective,
`g` minimizes `olsObjective R s` on `Set.univ` iff `g = ridgeLinearDecoder R 0 s`. -/
theorem isMinOn_olsObjective_ridgeLinearDecoder_zero {R : Matrix Time (Delay × Chan) ℝ}
    (hR : Function.Injective R.mulVec) (s : Time → ℝ) (g : Delay × Chan → ℝ) :
    IsMinOn (ProbabilityTheory.olsObjective R s) Set.univ g ↔
      g = ridgeLinearDecoder R 0 s := by
  rw [ridgeLinearDecoder_zero_eq_multipleOlsEstimate]
  exact ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate
    ((ProbabilityTheory.isUnit_det_gramMatrix_iff_injective R).mpr hR) s g

end RidgeDecoder

/-- The regularized reconstruction objective of `reconstructStimulusShift` over `times` and
`delays` equals `ridgeDecoderObjective (laggedResponseMatrixShift r times delays)`. -/
theorem ridgeDecoderObjective_laggedResponseMatrixShift [Fintype Chan]
    (r : ℤ → Chan → ℝ) (times delays : Finset ℤ) (regParam : ℝ)
    (s : ℤ → ℝ) (g : ℤ → Chan → ℝ) :
    ridgeDecoderObjective (laggedResponseMatrixShift r times delays) regParam
        (fun t ↦ s t.1) (fun p ↦ g p.1.1 p.2) =
      (∑ t : {t : ℤ // t ∈ times}, (s t.1 - reconstructStimulusShift r delays g t.1) ^ 2) +
        regParam * ∑ c : Chan, ∑ τ : {τ : ℤ // τ ∈ delays}, g τ.1 c ^ 2 := by
  rw [ridgeDecoderObjective_def]
  congr 1
  · exact Finset.sum_congr rfl fun t _ ↦ by rw [reconstructStimulusShift_eq_mulVec]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- **Shift-indexed regularized decoder optimality (Eqs. `\label{eq:recon}` and (6))**: for
$\lambda > 0$, `g : ℤ → Chan → ℝ` minimizes the regularized shift-indexed reconstruction objective
over `times` and `delays` iff its restriction to `delays × Chan` equals
`ridgeLinearDecoder (laggedResponseMatrixShift r times delays) regParam (fun t ↦ s t.1)`. -/
theorem isMinOn_reconstructStimulusShift_iff_eq_ridgeLinearDecoder [Fintype Chan]
    [DecidableEq Chan] (r : ℤ → Chan → ℝ) (times delays : Finset ℤ)
    {regParam : ℝ} (hreg : 0 < regParam) (s : ℤ → ℝ) (g : ℤ → Chan → ℝ) :
    IsMinOn (fun g' : ℤ → Chan → ℝ ↦
      (∑ t : {t : ℤ // t ∈ times}, (s t.1 - reconstructStimulusShift r delays g' t.1) ^ 2) +
        regParam * ∑ c : Chan, ∑ τ : {τ : ℤ // τ ∈ delays}, g' τ.1 c ^ 2)
      Set.univ g ↔
      (fun p : {τ : ℤ // τ ∈ delays} × Chan ↦ g p.1.1 p.2) =
        ridgeLinearDecoder (laggedResponseMatrixShift r times delays) regParam
          (fun t ↦ s t.1) := by
  let R := laggedResponseMatrixShift r times delays
  let s' : {t : ℤ // t ∈ times} → ℝ := fun t ↦ s t.1
  have hobj : ∀ g' : ℤ → Chan → ℝ,
      (∑ t : {t : ℤ // t ∈ times}, (s t.1 - reconstructStimulusShift r delays g' t.1) ^ 2) +
          regParam * ∑ c : Chan, ∑ τ : {τ : ℤ // τ ∈ delays}, g' τ.1 c ^ 2 =
        ridgeDecoderObjective R regParam s' (fun p ↦ g' p.1.1 p.2) :=
    fun g' ↦ (ridgeDecoderObjective_laggedResponseMatrixShift r times delays regParam s g').symm
  refine ⟨fun hmin ↦ (ridgeDecoderObjective_unique_min R hreg s' _).mp fun u _ ↦ ?_,
    fun heq g' _ ↦ by
      simpa only [Set.mem_ofPred_eq, hobj g, hobj g', heq] using
        isMinOn_ridgeDecoderObjective_ridgeLinearDecoder R hreg s' (Set.mem_univ _)⟩
  let gu : ℤ → Chan → ℝ := fun τ c ↦ if h : τ ∈ delays then u (⟨τ, h⟩, c) else 0
  have hgu : (fun p : {τ : ℤ // τ ∈ delays} × Chan ↦ gu p.1.1 p.2) = u := by
    funext p; dsimp [gu]; split_ifs with h <;> [rfl; exact absurd p.1.2 h]
  simp only [Set.mem_ofPred_eq]; rw [← hobj g, ← hgu, ← hobj gu]; exact hmin (Set.mem_univ gu)

/-- **Shift-indexed unregularized OLS decoder optimality ($\lambda = 0$, Eqs. `\label{eq:recon}`
and (6))**: when `laggedResponseMatrixShift r times delays` has full column rank
(`Function.Injective (laggedResponseMatrixShift r times delays).mulVec`), `g : ℤ → Chan → ℝ`
minimizes the unregularized MSE $\sum_{t \in \mathrm{times}} (s_t - \hat{s}_t)^2$ over `Set.univ`
iff its restriction to `delays × Chan` equals
`ridgeLinearDecoder (laggedResponseMatrixShift r times delays) 0 (fun t ↦ s t.1)`. -/
theorem isMinOn_reconstructStimulusShift_zero_iff_eq_ridgeLinearDecoder [Fintype Chan]
    [DecidableEq Chan] (r : ℤ → Chan → ℝ) (times delays : Finset ℤ)
    (hR : Function.Injective (laggedResponseMatrixShift r times delays).mulVec)
    (s : ℤ → ℝ) (g : ℤ → Chan → ℝ) :
    IsMinOn (fun g' : ℤ → Chan → ℝ ↦
      ∑ t : {t : ℤ // t ∈ times}, (s t.1 - reconstructStimulusShift r delays g' t.1) ^ 2)
      Set.univ g ↔
      (fun p : {τ : ℤ // τ ∈ delays} × Chan ↦ g p.1.1 p.2) =
        ridgeLinearDecoder (laggedResponseMatrixShift r times delays) 0 (fun t ↦ s t.1) := by
  let R := laggedResponseMatrixShift r times delays
  let s' : {t : ℤ // t ∈ times} → ℝ := fun t ↦ s t.1
  have hobj : ∀ g' : ℤ → Chan → ℝ,
      (∑ t : {t : ℤ // t ∈ times}, (s t.1 - reconstructStimulusShift r delays g' t.1) ^ 2) =
        ProbabilityTheory.olsObjective R s' (fun p ↦ g' p.1.1 p.2) := fun g' ↦ by
    have h0 := ridgeDecoderObjective_laggedResponseMatrixShift r times delays 0 s g'
    simp only [ridgeDecoderObjective_zero, zero_mul, add_zero] at h0
    exact h0.symm
  refine ⟨fun hmin ↦ (isMinOn_olsObjective_ridgeLinearDecoder_zero hR s' _).mp fun u _ ↦ ?_,
    fun heq g' _ ↦ ?_⟩
  · let gu : ℤ → Chan → ℝ := fun τ c ↦ if h : τ ∈ delays then u (⟨τ, h⟩, c) else 0
    have hgu : (fun p : {τ : ℤ // τ ∈ delays} × Chan ↦ gu p.1.1 p.2) = u := by
      funext p; dsimp [gu]; split_ifs with h <;> [rfl; exact absurd p.1.2 h]
    simp only [Set.mem_ofPred_eq]; rw [← hobj g, ← hgu, ← hobj gu]; exact hmin (Set.mem_univ gu)
  · simp only [Set.mem_ofPred_eq, hobj g, hobj g', heq]
    exact (isMinOn_olsObjective_ridgeLinearDecoder_zero hR s' _).mpr rfl (Set.mem_univ _)

end StimulusReconstruction

/-! ### 3. Normalized MSE–correlation identity (Equation (7)) -/

section NormalizedMSECorrelation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a square-integrable zero-mean random variable `X`, `Var[X; P] = ∫ ω, X ω ^ 2 ∂P`. -/
theorem variance_eq_integral_sq_of_integral_eq_zero {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) :
    Var[X; P] = ∫ ω, X ω ^ 2 ∂P := by rw [variance_eq_sub hX, hmean]; simp [sq]

/-- For square-integrable zero-mean `S_hat, S`, `cov[S_hat, S; P] = ∫ ω, S_hat ω * S ω ∂P`. -/
theorem covariance_eq_integral_mul_of_integral_eq_zero {S_hat S : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P)
    (hmean_hat : ∫ ω, S_hat ω ∂P = 0) (hmean : ∫ ω, S ω ∂P = 0) :
    cov[S_hat, S; P] = ∫ ω, S_hat ω * S ω ∂P := by
  rw [covariance_eq_sub hS_hat hS, hmean_hat, hmean, mul_zero, sub_zero]; rfl

/-- **Pearson correlation of zero-mean, unit-variance signals**:
$\rho = \mathbb{E}[\hat{S} S] = \int \omega, \hat{S}(\omega) S(\omega)\, dP(\omega)$. -/
theorem pearsonCorr_eq_integral_mul_of_normalized {S_hat S : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P)
    (hmean_hat : ∫ ω, S_hat ω ∂P = 0) (hmean : ∫ ω, S ω ∂P = 0)
    (hvar_hat : Var[S_hat; P] = 1) (hvar : Var[S; P] = 1) :
    pearsonCorr S_hat S P = ∫ ω, S_hat ω * S ω ∂P := by
  rw [pearsonCorr_def, hvar_hat, hvar, Real.sqrt_one, mul_one, div_one,
    covariance_eq_integral_mul_of_integral_eq_zero hS_hat hS hmean_hat hmean]

/-- **Scalar normalized MSE–correlation identity (Eq. (7))**: for zero-mean, unit-variance
square-integrable random variables $\hat{S}, S : \Omega \to \mathbb{R}$,
$\frac{1}{2}\mathbb{E}[(\hat{S} - S)^2] = 1 - \rho$. -/
theorem half_mse_eq_one_sub_pearsonCorr {S_hat S : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P)
    (hmean_hat : ∫ ω, S_hat ω ∂P = 0) (hmean : ∫ ω, S ω ∂P = 0)
    (hvar_hat : Var[S_hat; P] = 1) (hvar : Var[S; P] = 1) :
    (1 / 2 : ℝ) * (∫ ω, (S_hat ω - S ω) ^ 2 ∂P) = 1 - pearsonCorr S_hat S P := by
  have hint_sum : Integrable (fun ω ↦ S_hat ω ^ 2 + S ω ^ 2) P :=
    hS_hat.integrable_sq.add hS.integrable_sq
  have hint_mul : Integrable (fun ω ↦ S_hat ω * S ω) P := hS_hat.integrable_mul hS
  have hsq_hat : ∫ ω, S_hat ω ^ 2 ∂P = 1 := by
    rw [← variance_eq_integral_sq_of_integral_eq_zero hS_hat hmean_hat, hvar_hat]
  have hsq_S : ∫ ω, S ω ^ 2 ∂P = 1 := by
    rw [← variance_eq_integral_sq_of_integral_eq_zero hS hmean, hvar]
  have hexpand : (fun ω ↦ (S_hat ω - S ω) ^ 2) =
      fun ω ↦ (S_hat ω ^ 2 + S ω ^ 2) - 2 * (S_hat ω * S ω) := funext fun ω ↦ by ring
  rw [pearsonCorr_eq_integral_mul_of_normalized hS_hat hS hmean_hat hmean hvar_hat hvar,
    hexpand, integral_sub hint_sum (hint_mul.const_mul 2),
    integral_add hS_hat.integrable_sq hS.integrable_sq, integral_const_mul, hsq_hat, hsq_S]
  ring

/-- Sign-reversed normalized MSE–correlation identity:
$\frac{1}{2}\mathbb{E}[(\hat{S} + S)^2] = 1 + \mathrm{pearsonCorr}(\hat{S}, S, P)$. -/
theorem half_mse_add_eq_one_add_pearsonCorr {S_hat S : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P)
    (hmean_hat : ∫ ω, S_hat ω ∂P = 0) (hmean : ∫ ω, S ω ∂P = 0)
    (hvar_hat : Var[S_hat; P] = 1) (hvar : Var[S; P] = 1) :
    (1 / 2 : ℝ) * (∫ ω, (S_hat ω + S ω) ^ 2 ∂P) = 1 + pearsonCorr S_hat S P := by
  have hneg := half_mse_eq_one_sub_pearsonCorr hS_hat hS.neg hmean_hat
    (by simp [integral_neg, hmean]) hvar_hat (by simp [variance_neg, hvar])
  simp only [Pi.neg_apply, sub_neg_eq_add, pearsonCorr_neg_right] at hneg
  exact hneg

/-- **Vector / Hilbert-space normalized MSE–correlation identity (Eq. (7))**: for any real inner
product space `E` and `S_hat, S : Ω → E` with $\mathbb{E}[\|\hat{S}\|^2] = \mathbb{E}[\|S\|^2]
= 1$, $\frac{1}{2}\mathbb{E}[\|\hat{S} - S\|^2] = 1 - \mathbb{E}[\langle \hat{S}, S \rangle]$. -/
theorem half_expected_normSq_sub_eq_one_sub_expected_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S_hat S : Ω → E} {P : Measure Ω} (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P)
    (hnorm_hat : ∫ ω, ‖S_hat ω‖ ^ 2 ∂P = 1) (hnorm_S : ∫ ω, ‖S ω‖ ^ 2 ∂P = 1) :
    (1 / 2 : ℝ) * (∫ ω, ‖S_hat ω - S ω‖ ^ 2 ∂P) = 1 - ∫ ω, ⟪S_hat ω, S ω⟫_ℝ ∂P := by
  have hint_sum : Integrable (fun ω ↦ ‖S_hat ω‖ ^ 2 + ‖S ω‖ ^ 2) P :=
    hS_hat.norm.integrable_sq.add hS.norm.integrable_sq
  have hint_inner : Integrable (fun ω ↦ ⟪S_hat ω, S ω⟫_ℝ) P :=
    Integrable.mono' (hS_hat.norm.integrable_mul hS.norm)
      (continuous_inner.comp_aestronglyMeasurable
        (hS_hat.aestronglyMeasurable.prodMk hS.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ω ↦ norm_inner_le_norm _ _)
  have hexpand : (fun ω ↦ ‖S_hat ω - S ω‖ ^ 2) =
      fun ω ↦ (‖S_hat ω‖ ^ 2 + ‖S ω‖ ^ 2) - 2 * ⟪S_hat ω, S ω⟫_ℝ := funext fun ω ↦ by
    rw [norm_sub_sq_real]; ring
  rw [hexpand, integral_sub hint_sum (hint_inner.const_mul 2),
    integral_add hS_hat.norm.integrable_sq hS.norm.integrable_sq,
    integral_const_mul, hnorm_hat, hnorm_S]
  ring

/-- **`EuclideanSpace ℝ ι` specialization of Eq. (7)**: for unit-energy random vectors
$\hat{S}, S : \Omega \to \mathbb{R}^\iota$,
$\frac{1}{2}\mathbb{E}[\|\hat{S} - S\|^2] = 1 - \mathbb{E}[\sum_i \hat{S}_i S_i]$. -/
theorem half_expected_normSq_sub_euclidean_eq_one_sub_expected_sum
    {ι : Type*} [Fintype ι] {S_hat S : Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P)
    (hnorm_hat : ∫ ω, ‖S_hat ω‖ ^ 2 ∂P = 1) (hnorm_S : ∫ ω, ‖S ω‖ ^ 2 ∂P = 1) :
    (1 / 2 : ℝ) * (∫ ω, ‖S_hat ω - S ω‖ ^ 2 ∂P) =
      1 - ∫ ω, (∑ i : ι, S_hat ω i * S ω i) ∂P := by
  rw [half_expected_normSq_sub_eq_one_sub_expected_inner hS_hat hS hnorm_hat hnorm_S]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- **Coordinatewise `EuclideanSpace ℝ ι` specialization of Eq. (7)**:
$\frac{1}{2}\mathbb{E}[\sum_i (\hat{S}_i - S_i)^2] = 1 - \sum_i \mathbb{E}[\hat{S}_i S_i]$. -/
theorem half_expected_normSq_sub_euclidean_eq_one_sub_sum_expected
    {ι : Type*} [Fintype ι] {S_hat S : Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P)
    (hnorm_hat : ∫ ω, ‖S_hat ω‖ ^ 2 ∂P = 1) (hnorm_S : ∫ ω, ‖S ω‖ ^ 2 ∂P = 1) :
    (1 / 2 : ℝ) * (∫ ω, (∑ i : ι, (S_hat ω i - S ω i) ^ 2) ∂P) =
      1 - ∑ i : ι, ∫ ω, S_hat ω i * S ω i ∂P := by
  have hnorm_eq : (fun ω ↦ ‖S_hat ω - S ω‖ ^ 2) =
      fun ω ↦ ∑ i : ι, (S_hat ω i - S ω i) ^ 2 :=
    funext fun ω ↦ by simp [PiLp.norm_sq_eq_of_L2]
  have hint_coord : ∀ i : ι, Integrable (fun ω ↦ S_hat ω i * S ω i) P := fun i ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp' hS_hat).integrable_mul
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp' hS)
  rw [← hnorm_eq, half_expected_normSq_sub_euclidean_eq_one_sub_expected_sum
    hS_hat hS hnorm_hat hnorm_S, integral_finsetSum _ fun i _ ↦ hint_coord i]

/-- **Coordinatewise normalized vector MSE–correlation identity (Eq. (7))**: when each
time-coordinate $\hat{S}_i, S_i$ of $\hat{S}, S : \Omega \to \mathbb{R}^\iota$ ($\iota$ nonempty)
has zero mean and unit variance under probability measure $P$,
$\frac{1}{2|\iota|}\mathbb{E}[\|\hat{S} - S\|^2] =
1 - \frac{1}{|\iota|}\sum_{i \in \iota} \mathrm{pearsonCorr}(\hat{S}_i, S_i, P)$. -/
theorem half_expected_normSq_sub_euclidean_div_card_eq_one_sub_avg_pearsonCorr
    {ι : Type*} [Fintype ι] [Nonempty ι] {S_hat S : Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P)
    (hmean_hat : ∀ i : ι, ∫ ω, S_hat ω i ∂P = 0) (hmean : ∀ i : ι, ∫ ω, S ω i ∂P = 0)
    (hvar_hat : ∀ i : ι, Var[fun ω ↦ S_hat ω i; P] = 1)
    (hvar : ∀ i : ι, Var[fun ω ↦ S ω i; P] = 1) :
    (1 / (2 * (Fintype.card ι : ℝ))) * (∫ ω, ‖S_hat ω - S ω‖ ^ 2 ∂P) =
      1 - (∑ i : ι, pearsonCorr (fun ω ↦ S_hat ω i) (fun ω ↦ S ω i) P) /
        (Fintype.card ι : ℝ) := by
  have hcoord_hat (i : ι) : MemLp (fun ω ↦ S_hat ω i) 2 P :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp' hS_hat
  have hcoord_S (i : ι) : MemLp (fun ω ↦ S ω i) 2 P :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp' hS
  have hnorm_eq : (fun ω ↦ ‖S_hat ω - S ω‖ ^ 2) =
      fun ω ↦ ∑ i : ι, (S_hat ω i - S ω i) ^ 2 :=
    funext fun ω ↦ by simp [PiLp.norm_sq_eq_of_L2]
  have hint_sq (i : ι) : Integrable (fun ω ↦ (S_hat ω i - S ω i) ^ 2) P :=
    ((hcoord_hat i).sub (hcoord_S i)).integrable_sq
  have hid (i : ι) : ∫ ω, (S_hat ω i - S ω i) ^ 2 ∂P =
      2 * (1 - pearsonCorr (fun ω ↦ S_hat ω i) (fun ω ↦ S ω i) P) := by
    have h := half_mse_eq_one_sub_pearsonCorr (hcoord_hat i) (hcoord_S i)
      (hmean_hat i) (hmean i) (hvar_hat i) (hvar i)
    linarith
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hnorm_eq, integral_finsetSum _ fun i _ ↦ hint_sq i]
  simp_rw [hid, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  field_simp [hcard]

end NormalizedMSECorrelation

/-- **Empirical finite-sample normalized MSE–correlation identity**: for unit-energy series
$\sum_t \hat{s}_t^2 = N$ and $\sum_t s_t^2 = N$ ($N \neq 0$),
$\frac{1}{2N}\sum_t (\hat{s}_t - s_t)^2 = 1 - \frac{1}{N}\sum_t \hat{s}_t s_t$. -/
theorem empirical_half_mse_eq_one_sub_corr {ι : Type*} [Fintype ι] {s_hat s : ι → ℝ} {N : ℝ}
    (hN : N ≠ 0) (h_hat : ∑ t : ι, s_hat t ^ 2 = N) (h_s : ∑ t : ι, s t ^ 2 = N) :
    (1 / (2 * N)) * (∑ t : ι, (s_hat t - s t) ^ 2) =
      1 - (1 / N) * ∑ t : ι, s_hat t * s t := by
  have hsum : (∑ t : ι, (s_hat t - s t) ^ 2) =
      (∑ t : ι, s_hat t ^ 2) + (∑ t : ι, s t ^ 2) - 2 * ∑ t : ι, s_hat t * s t := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum]; ring
  rw [hsum, h_hat, h_s]; field_simp [hN]; ring

/-! ### 4. Correlation distortion and decibel distortion (Fig. 3) -/

section DistortionScalar

/-- Sign invariance of `correlationDistortion`: $D(-\rho) = D(\rho)$. -/
@[simp, grind =]
theorem correlationDistortion_neg (ρ : ℝ) :
    correlationDistortion (-ρ) = correlationDistortion ρ := by simp [correlationDistortion_def]

/-- At zero correlation, $D(0) = 1$. -/
@[simp, grind =]
theorem correlationDistortion_zero : correlationDistortion 0 = 1 := by
  simp [correlationDistortion_def]

/-- At perfect positive correlation $\rho = 1$, $D(1) = 0$. -/
@[simp, grind =]
theorem correlationDistortion_one : correlationDistortion 1 = 0 := by
  simp [correlationDistortion_def]

/-- At perfect negative correlation $\rho = -1$, $D(-1) = 0$. -/
theorem correlationDistortion_neg_one : correlationDistortion (-1) = 0 := by simp

/-- For $\rho \in [-1, 1]$, `correlationDistortion ρ` lies in $[0, 1]$. -/
theorem correlationDistortion_mem_Icc {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    correlationDistortion ρ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [correlationDistortion_def]; exact ⟨by linarith, by linarith [abs_nonneg ρ]⟩

/-- Strict antitonicity of `correlationDistortion`:
$D(\rho_2) < D(\rho_1) \iff |\rho_1| < |\rho_2|$. -/
theorem correlationDistortion_lt_iff_abs_lt (ρ₁ ρ₂ : ℝ) :
    correlationDistortion ρ₂ < correlationDistortion ρ₁ ↔ |ρ₁| < |ρ₂| := by
  rw [correlationDistortion_def, correlationDistortion_def]; constructor <;> intro h <;> linarith

/-- Monotone antitonicity of `correlationDistortion`:
$D(\rho_2) \le D(\rho_1) \iff |\rho_1| \le |\rho_2|$. -/
theorem correlationDistortion_anti_abs (ρ₁ ρ₂ : ℝ) :
    correlationDistortion ρ₂ ≤ correlationDistortion ρ₁ ↔ |ρ₁| ≤ |ρ₂| := by
  rw [correlationDistortion_def, correlationDistortion_def]; constructor <;> intro h <;> linarith

/-- At zero correlation, the decibel distortion vanishes: $D_{\mathrm{dB}}(0) = 0\,\mathrm{dB}$. -/
@[simp, grind =]
theorem correlationDistortionDB_zero : correlationDistortionDB 0 = 0 := by
  simp [correlationDistortionDB_def]

/-- Sign invariance of `correlationDistortionDB`: $D_{\mathrm{dB}}(-\rho) = D_{\mathrm{dB}}(\rho)$
(holds on $\mathbb{R}$, and in particular on the logarithm domain $|\rho| < 1$). -/
@[simp, grind =]
theorem correlationDistortionDB_neg (ρ : ℝ) :
    correlationDistortionDB (-ρ) = correlationDistortionDB ρ := by
  simp [correlationDistortionDB_def]

/-- On $|\rho| < 1$, the decibel distortion is nonpositive: $D_{\mathrm{dB}}(\rho) \le 0$. -/
theorem correlationDistortionDB_nonpos {ρ : ℝ} (hρ : |ρ| < 1) :
    correlationDistortionDB ρ ≤ 0 := by
  rw [correlationDistortionDB_def, Real.logb]
  have hlog : Real.log (1 - |ρ|) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [abs_nonneg ρ])
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (div_nonpos_of_nonpos_of_nonneg hlog (Real.log_pos (by norm_num)).le)

/-- On $0 < |\rho| < 1$, decibel distortion is strictly negative: $D_{\mathrm{dB}}(\rho) < 0$. -/
theorem correlationDistortionDB_lt_zero_of_pos_abs {ρ : ℝ} (h0 : 0 < |ρ|) (hρ : |ρ| < 1) :
    correlationDistortionDB ρ < 0 := by
  rw [correlationDistortionDB_def, Real.logb]
  have hlog : Real.log (1 - |ρ|) < 0 := Real.log_neg (by linarith) (by linarith)
  exact mul_neg_of_pos_of_neg (by norm_num)
    (div_neg_of_neg_of_pos hlog (Real.log_pos (by norm_num)))

/-- Strict antitonicity of `correlationDistortionDB` on $|\rho| < 1$:
$|\rho_1| < |\rho_2| < 1 \implies D_{\mathrm{dB}}(\rho_2) < D_{\mathrm{dB}}(\rho_1)$. -/
theorem correlationDistortionDB_strictAnti_abs {ρ₁ ρ₂ : ℝ}
    (h12 : |ρ₁| < |ρ₂|) (h2 : |ρ₂| < 1) :
    correlationDistortionDB ρ₂ < correlationDistortionDB ρ₁ := by
  rw [correlationDistortionDB_def, correlationDistortionDB_def, Real.logb, Real.logb]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
    (Real.log_lt_log (by linarith) (by linarith)) (Real.log_pos (by norm_num))) (by norm_num)

end DistortionScalar

section DistortionRandomVariables

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Symmetry of `rvCorrelationDistortion` in $\hat{S}$ and $S$. -/
theorem rvCorrelationDistortion_comm (S_hat S : Ω → ℝ) (P : Measure Ω) :
    rvCorrelationDistortion S_hat S P = rvCorrelationDistortion S S_hat P := by
  rw [rvCorrelationDistortion_def, rvCorrelationDistortion_def, pearsonCorr_comm]

/-- Sign invariance of `rvCorrelationDistortion` under negating $\hat{S}$. -/
@[simp, grind =]
theorem rvCorrelationDistortion_neg_left (S_hat S : Ω → ℝ) (P : Measure Ω) :
    rvCorrelationDistortion (-S_hat) S P = rvCorrelationDistortion S_hat S P := by
  rw [rvCorrelationDistortion_def, rvCorrelationDistortion_def, pearsonCorr_neg_left, abs_neg]

/-- Sign invariance of `rvCorrelationDistortion` under negating $S$. -/
@[simp, grind =]
theorem rvCorrelationDistortion_neg_right (S_hat S : Ω → ℝ) (P : Measure Ω) :
    rvCorrelationDistortion S_hat (-S) P = rvCorrelationDistortion S_hat S P := by
  rw [rvCorrelationDistortion_def, rvCorrelationDistortion_def, pearsonCorr_neg_right, abs_neg]

/-- For $L^2$ variables under a finite measure, `rvCorrelationDistortion` lies in $[0, 1]$. -/
theorem rvCorrelationDistortion_mem_Icc {S_hat S : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P) :
    rvCorrelationDistortion S_hat S P ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rvCorrelationDistortion_def, ← correlationDistortion_def]
  exact correlationDistortion_mem_Icc (abs_pearsonCorr_le_one hS_hat hS)

/-- Nonnegativity of `rvCorrelationDistortion` for square-integrable random variables. -/
theorem rvCorrelationDistortion_nonneg {S_hat S : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P) : 0 ≤ rvCorrelationDistortion S_hat S P :=
  (rvCorrelationDistortion_mem_Icc hS_hat hS).1

/-- Upper bound `rvCorrelationDistortion S_hat S P ≤ 1` for $L^2$ random variables. -/
theorem rvCorrelationDistortion_le_one {S_hat S : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P) : rvCorrelationDistortion S_hat S P ≤ 1 :=
  (rvCorrelationDistortion_mem_Icc hS_hat hS).2

/-- Under zero-mean, unit-variance normalization, $D(\hat{S}, S; P) \le
\frac{1}{2}\mathbb{E}[(\hat{S} - S)^2]$. -/
theorem rvCorrelationDistortion_le_half_mse {S_hat S : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P)
    (hmean_hat : ∫ ω, S_hat ω ∂P = 0) (hmean : ∫ ω, S ω ∂P = 0)
    (hvar_hat : Var[S_hat; P] = 1) (hvar : Var[S; P] = 1) :
    rvCorrelationDistortion S_hat S P ≤ (1 / 2 : ℝ) * (∫ ω, (S_hat ω - S ω) ^ 2 ∂P) := by
  rw [half_mse_eq_one_sub_pearsonCorr hS_hat hS hmean_hat hmean hvar_hat hvar,
    rvCorrelationDistortion_def]
  linarith [le_abs_self (pearsonCorr S_hat S P)]

/-- **Exact variational characterization of `rvCorrelationDistortion`**: under zero-mean,
unit-variance normalization, $D(\hat{S}, S; P) = \min\bigl(\frac{1}{2}\mathbb{E}[(\hat{S} - S)^2],
\, \frac{1}{2}\mathbb{E}[(\hat{S} + S)^2]\bigr)$. -/
theorem rvCorrelationDistortion_eq_min_half_mse {S_hat S : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS_hat : MemLp S_hat 2 P) (hS : MemLp S 2 P)
    (hmean_hat : ∫ ω, S_hat ω ∂P = 0) (hmean : ∫ ω, S ω ∂P = 0)
    (hvar_hat : Var[S_hat; P] = 1) (hvar : Var[S; P] = 1) :
    rvCorrelationDistortion S_hat S P =
      min ((1 / 2 : ℝ) * (∫ ω, (S_hat ω - S ω) ^ 2 ∂P))
        ((1 / 2 : ℝ) * (∫ ω, (S_hat ω + S ω) ^ 2 ∂P)) := by
  rw [half_mse_eq_one_sub_pearsonCorr hS_hat hS hmean_hat hmean hvar_hat hvar,
    half_mse_add_eq_one_add_pearsonCorr hS_hat hS hmean_hat hmean hvar_hat hvar,
    rvCorrelationDistortion_def]
  rcases le_total 0 (pearsonCorr S_hat S P) with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith)]
  · rw [abs_of_nonpos h, sub_neg_eq_add, min_eq_right (by linarith)]

/-- Nonpositivity of `rvCorrelationDistortionDB` on $|\rho| < 1$. -/
theorem rvCorrelationDistortionDB_nonpos {S_hat S : Ω → ℝ} {P : Measure Ω}
    (hρ : |pearsonCorr S_hat S P| < 1) : rvCorrelationDistortionDB S_hat S P ≤ 0 := by
  rw [rvCorrelationDistortionDB_def, ← correlationDistortionDB_def]
  exact correlationDistortionDB_nonpos hρ

/-- Strict negativity of `rvCorrelationDistortionDB` when $0 < |\rho| < 1$. -/
theorem rvCorrelationDistortionDB_lt_zero_of_pos_abs {S_hat S : Ω → ℝ} {P : Measure Ω}
    (h0 : 0 < |pearsonCorr S_hat S P|) (hρ : |pearsonCorr S_hat S P| < 1) :
    rvCorrelationDistortionDB S_hat S P < 0 := by
  rw [rvCorrelationDistortionDB_def, ← correlationDistortionDB_def]
  exact correlationDistortionDB_lt_zero_of_pos_abs h0 hρ

/-- Strict antitonicity of `rvCorrelationDistortionDB` on $|\rho| < 1$: $|\rho_1| < |\rho_2| < 1
\implies D_{\mathrm{dB}}(\hat{S}_2, S_2; P_2) < D_{\mathrm{dB}}(\hat{S}_1, S_1; P_1)$. -/
theorem rvCorrelationDistortionDB_strictAnti_abs {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {S_hat₁ S₁ : Ω₁ → ℝ} {P₁ : Measure Ω₁} {S_hat₂ S₂ : Ω₂ → ℝ} {P₂ : Measure Ω₂}
    (h12 : |pearsonCorr S_hat₁ S₁ P₁| < |pearsonCorr S_hat₂ S₂ P₂|)
    (h2 : |pearsonCorr S_hat₂ S₂ P₂| < 1) :
    rvCorrelationDistortionDB S_hat₂ S₂ P₂ < rvCorrelationDistortionDB S_hat₁ S₁ P₁ := by
  rw [rvCorrelationDistortionDB_def, rvCorrelationDistortionDB_def,
    ← correlationDistortionDB_def, ← correlationDistortionDB_def]
  exact correlationDistortionDB_strictAnti_abs h12 h2

end DistortionRandomVariables

/-- **Rademacher benchmark for Eqs. (7) and `\label{eq:distortion}`**: zero mean, unit variance,
$\rho = \pm 1$, vanishing distortion under both signs, and sign-inverted half MSE equal to $2$. -/
theorem rademacherBool_zero_mean_unit_var_distortion :
    MemLp rademacherBool 2 fairBoolMeasure ∧
    (∫ b, rademacherBool b ∂fairBoolMeasure = 0) ∧
    Var[rademacherBool; fairBoolMeasure] = 1 ∧
    pearsonCorr rademacherBool rademacherBool fairBoolMeasure = 1 ∧
    pearsonCorr (-rademacherBool) rademacherBool fairBoolMeasure = -1 ∧
    rvCorrelationDistortion rademacherBool rademacherBool fairBoolMeasure = 0 ∧
    rvCorrelationDistortion (-rademacherBool) rademacherBool fairBoolMeasure = 0 ∧
    (1 / 2 : ℝ) * (∫ b, ((-rademacherBool) b - rademacherBool b) ^ 2 ∂fairBoolMeasure) = 2 := by
  have hcorr_neg : pearsonCorr (-rademacherBool) rademacherBool fairBoolMeasure = -1 := by
    rw [pearsonCorr_neg_left, pearsonCorr_rademacherBool_self]
  have hmse_neg :
      (1 / 2 : ℝ) * (∫ b, ((-rademacherBool) b - rademacherBool b) ^ 2 ∂fairBoolMeasure) = 2 := by
    rw [half_mse_eq_one_sub_pearsonCorr memLp_rademacherBool.neg memLp_rademacherBool
      (by simp [integral_neg]) integral_rademacherBool
      (by simp [variance_neg, variance_rademacherBool]) variance_rademacherBool, hcorr_neg]
    norm_num
  refine ⟨memLp_rademacherBool, integral_rademacherBool, variance_rademacherBool,
    pearsonCorr_rademacherBool_self, hcorr_neg, ?_, ?_, hmse_neg⟩
  · simp [rvCorrelationDistortion_def, pearsonCorr_rademacherBool_self]
  · simp [rvCorrelationDistortion_def, pearsonCorr_rademacherBool_self]

end Papers.arxiv_2501_16762

end
