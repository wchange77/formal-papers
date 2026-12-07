module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al Ghattas, Jiajun Bao, Daniel
   Sanz-Alonso, "Ensemble Kalman Filters with Resampling", arXiv:2308.08751 (v1),
   https://arxiv.org/abs/2308.08751, DOI: https://doi.org/10.1137/23M1594935. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08751.UnifiedInduction

/-!
# Multi-Step $L^q$ Error Bounds, Zero-Noise Corollary, and Covariance-Trace Counterexample

Formalizes Theorem 3.1 (`\label{thm:MultiStepPOEnKFBounds}`), the deterministic square-root
$\mathsf{REnKF}$ remark (`\label{as}`, `\eqref{eq:SRBounds}`), its zero-noise specialization,
the sharp repair of `\eqref{eq:covtracebound}`, the standard-Lean-axioms disproof of the
literal `\eqref{eq:covtracebound}` upper bound (`c₃ r₂(Σ^{(0)})`), and standing-hypothesis
non-vacuity for *Ensemble Kalman Filters with Resampling* (`arXiv:2308.08751v1`), using standard
Lean axioms only.

## Main declarations

- `Papers.«arxiv-2308.08751».renkf_multistep_bounds`: Theorem 3.1
  (`\label{thm:MultiStepPOEnKFBounds}`).
- `Papers.«arxiv-2308.08751».renkf_squareRoot_multistep_bounds`,
  `Papers.«arxiv-2308.08751».renkf_squareRoot_multistep_bounds_of_thm32_hypotheses`,
  `Papers.«arxiv-2308.08751».renkf_squareRoot_zero_noise_bounds`: Remark 2 (`\label{as}`,
  `\eqref{eq:SRBounds}`) and its zero-noise specialization.
- `Papers.«arxiv-2308.08751».renkf_covtrace_repaired_bound`,
  `Papers.«arxiv-2308.08751».errata_eq_covtracebound_counterexample`: sharp repair and
  standard-Lean-axioms disproof of the literal `\eqref{eq:covtracebound}` bound.
- `Papers.«arxiv-2308.08751».exists_nonvacuous_renkfProcess_witness`: joint standing-hypothesis
  non-vacuity witness for both Theorem 3.1 and Remark 2.

## Source correspondence

- `main.tex`: Section 3.2.2 Theorem `\ref{thm:MultiStepPOEnKFBounds}`
  (`main.tex:263-291`) and Remark `\ref{as}` (`main.tex:297-351`), and Section 5
  (`main.tex:564-1088`) with formalization note on `\eqref{eq:covtracebound}` (`main.tex:567, 945`).

## Formalization notes

- In `main.tex` (`\eqref{eq:covtracebound}`, lines 567 and 945),
  the intermediate covariance-trace bound is stated as `c₃ r₂(Σ^{(0)})`, dropping the additive
  `Ξ` noise contribution in `Tr(A Σ Aᵀ + Ξ)` (see `errata_eq_covtracebound_counterexample` and
  the sharp repair `renkf_covtrace_repaired_bound` using `max (r₂(Σ^{(0)})) (r₂(Ξ))`).
-/

public section

namespace Papers.arxiv_2308_08751

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

/-! ### 1. Main Theorem (Theorem 3.1) and Square-Root / Zero-Noise Remarks (Remark 2) -/

section MainTheorems

/-- **Main Theorem (`\label{thm:MultiStepPOEnKFBounds}`)**: Multi-step $L^q$ error bounds for
perturbed-observation `REnKF` (`φ = 1`, Algorithm `\ref{algEnKFresample}`) with linear dynamics. -/
theorem renkf_multistep_bounds {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix d d ℝ) (H : Matrix k d ℝ) (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ)
    (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ) (y : ℕ → k → ℝ) (N : ℕ)
    (hS₀ : S₀.PosDef) (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosDef)
    (hN : max (effectiveDim S₀) (max (effectiveDim Ξ) (effectiveDim Γ)) ≤ (N : ℝ))
    (proc : IsREnKFProcess P 1 A H Ξ Γ μ₀ S₀ y N) {j : ℕ} (hj : 1 ≤ j) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ vecL2Norm (proc.μHat j ω - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j))
        (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (renkfPoMeanConst ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q
          (fun l ↦ vecL2Norm (y l - H.mulVec (kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y l))) j *
        max (Real.sqrt (effectiveDim S₀ / N))
          (max (Real.sqrt (effectiveDim Ξ / N)) (Real.sqrt (effectiveDim Γ / N)))) ∧
      eLpNorm (fun ω ↦ ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖)
          (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (renkfPoCovConst ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q j *
          max (Real.sqrt (effectiveDim S₀ / N))
            (max (Real.sqrt (effectiveDim Ξ / N)) (Real.sqrt (effectiveDim Γ / N)))) := by
  have hN1 : max (effectiveDim S₀)
      (max (effectiveDim Ξ) (if (1 : ℝ) = 0 then 0 else effectiveDim Γ)) ≤ (N : ℝ) := by
    simpa only [one_ne_zero, ↓reduceIte] using hN
  have hall := renkf_unified_multistep_bounds (Or.inr rfl) hS₀ hΞ hΓ hN1 proc (j := j) hq
  refine ⟨?_, ?_⟩
  · have hm := hall.2.2.1 hj
    rwa [renkfEffectiveRate_one] at hm
  · have hc := hall.2.2.2 hj
    rwa [renkfEffectiveRate_one] at hc

/-- **Deterministic square-root `REnKF` (`\label{as}`, `\eqref{eq:SRBounds}`)**: Multi-step $L^q$
error bounds for square-root `REnKF` (`φ = 0`), requiring only
`max (r₂(S₀)) (r₂(Ξ)) ≤ N` and independent of `‖Γ‖` and `r₂(Γ)`. -/
theorem renkf_squareRoot_multistep_bounds {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix d d ℝ) (H : Matrix k d ℝ) (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ)
    (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ) (y : ℕ → k → ℝ) (N : ℕ)
    (hS₀ : S₀.PosDef) (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosDef)
    (hN : max (effectiveDim S₀) (effectiveDim Ξ) ≤ (N : ℝ))
    (proc : IsREnKFProcess P 0 A H Ξ Γ μ₀ S₀ y N) {j : ℕ} (hj : 1 ≤ j) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ vecL2Norm (proc.μHat j ω - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j))
        (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (renkfSqRtMeanConst ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Ξ‖ q
          (fun l ↦ vecL2Norm (y l - H.mulVec (kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y l))) j *
        max (Real.sqrt (effectiveDim S₀ / N)) (Real.sqrt (effectiveDim Ξ / N))) ∧
      eLpNorm (fun ω ↦ ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖)
          (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (renkfSqRtCovConst ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Ξ‖ q j *
          max (Real.sqrt (effectiveDim S₀ / N)) (Real.sqrt (effectiveDim Ξ / N))) := by
  have hN0 : max (effectiveDim S₀)
      (max (effectiveDim Ξ) (if (0 : ℝ) = 0 then 0 else effectiveDim Γ)) ≤ (N : ℝ) := by
    simpa only [↓reduceIte, max_eq_left (effectiveDim_nonneg hΞ)] using hN
  have hall := renkf_unified_multistep_bounds (Or.inl rfl) hS₀ hΞ hΓ hN0 proc (j := j) hq
  refine ⟨?_, ?_⟩
  · have hm := hall.2.2.1 hj
    rwa [renkfEffectiveRate_zero, renkfMeanConst_zero_eq_sqRt] at hm
  · have hc := hall.2.2.2 hj
    rwa [renkfEffectiveRate_zero, renkfCovConst_zero_eq_sqRt] at hc

/-- Square-root `REnKF` bounds under the verbatim ensemble-size assumption
`max (r₂(S₀)) (max (r₂(Ξ)) (r₂(Γ))) ≤ N` stated in Remark `\ref{as}`. -/
theorem renkf_squareRoot_multistep_bounds_of_thm32_hypotheses {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : Matrix d d ℝ) (H : Matrix k d ℝ) (Ξ : Matrix d d ℝ)
    (Γ : Matrix k k ℝ) (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ) (y : ℕ → k → ℝ) (N : ℕ)
    (hS₀ : S₀.PosDef) (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosDef)
    (hN : max (effectiveDim S₀) (max (effectiveDim Ξ) (effectiveDim Γ)) ≤ (N : ℝ))
    (proc : IsREnKFProcess P 0 A H Ξ Γ μ₀ S₀ y N) {j : ℕ} (hj : 1 ≤ j) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ vecL2Norm (proc.μHat j ω - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j))
        (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (renkfSqRtMeanConst ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Ξ‖ q
          (fun l ↦ vecL2Norm (y l - H.mulVec (kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y l))) j *
        max (Real.sqrt (effectiveDim S₀ / N)) (Real.sqrt (effectiveDim Ξ / N))) ∧
      eLpNorm (fun ω ↦ ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖)
          (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (renkfSqRtCovConst ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Ξ‖ q j *
          max (Real.sqrt (effectiveDim S₀ / N)) (Real.sqrt (effectiveDim Ξ / N))) :=
  renkf_squareRoot_multistep_bounds A H Ξ Γ μ₀ S₀ y N hS₀ hΞ hΓ
    ((max_le_max_left (effectiveDim S₀) (le_max_left (effectiveDim Ξ) (effectiveDim Γ))).trans hN)
    proc hj hq

/-- Zero process-noise specialization (`Ξ = 0`, deterministic dynamics) of Remark `\ref{as}`:
error rates reduce to `√(r₂(S₀)/N)` and constants eliminate `‖Ξ‖` and `‖Γ‖`. -/
theorem renkf_squareRoot_zero_noise_bounds {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix d d ℝ) (H : Matrix k d ℝ) (Γ : Matrix k k ℝ)
    (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ) (y : ℕ → k → ℝ) (N : ℕ)
    (hS₀ : S₀.PosDef) (hΓ : Γ.PosDef) (hN : effectiveDim S₀ ≤ (N : ℝ))
    (proc : IsREnKFProcess P 0 A H 0 Γ μ₀ S₀ y N) {j : ℕ} (hj : 1 ≤ j) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ vecL2Norm (proc.μHat j ω - kalmanFilterAnalysisMean A H 0 Γ μ₀ S₀ y j))
        (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (renkfSqRtMeanConst ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ 0 q
          (fun l ↦ vecL2Norm (y l - H.mulVec (kalmanFilterForecastMean A H 0 Γ μ₀ S₀ y l))) j *
        Real.sqrt (effectiveDim S₀ / N)) ∧
      eLpNorm (fun ω ↦ ‖proc.SHat j ω - kalmanFilterAnalysisCov A H 0 Γ S₀ j‖)
          (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (renkfSqRtCovConst ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ 0 q j *
          Real.sqrt (effectiveDim S₀ / N)) := by
  have hΞ : (0 : Matrix d d ℝ).PosSemidef := Matrix.PosSemidef.zero
  have hN' : max (effectiveDim S₀) (effectiveDim (0 : Matrix d d ℝ)) ≤ (N : ℝ) := by
    simpa only [effectiveDim_zero, max_eq_left (effectiveDim_nonneg hS₀.posSemidef)] using hN
  have hsr := renkf_squareRoot_multistep_bounds A H 0 Γ μ₀ S₀ y N hS₀ hΞ hΓ hN' proc hj hq
  simpa only [norm_zero, effectiveDim_zero, zero_div, Real.sqrt_zero,
    max_eq_left (Real.sqrt_nonneg _)] using hsr

end MainTheorems

/-! ### 2. Repaired Bound and Disproof of Literal `\eqref{eq:covtracebound}` -/

section Case1Erratum

/-- **Repaired covariance trace bound (`\eqref{eq:covtracebound}`)**:
for `φ ∈ {0, 1}` and all `j ≥ 0, q ≥ 1`,
`‖|Tr(\widehat{\Sigma}^{(j)})|‖_q ≤ c₃(...) * max (r₂(Σ^{(0)})) (r₂(Ξ))`. -/
theorem renkf_covtrace_repaired_bound {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ} (hφ : φ = 0 ∨ φ = 1) (A : Matrix d d ℝ) (H : Matrix k d ℝ) (Ξ : Matrix d d ℝ)
    (Γ : Matrix k k ℝ) (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ) (y : ℕ → k → ℝ) (N : ℕ)
    (hS₀ : S₀.PosDef) (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosDef)
    (hN : max (effectiveDim S₀)
      (max (effectiveDim Ξ) (if φ = 0 then 0 else effectiveDim Γ)) ≤ (N : ℝ))
    (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q j *
        max (effectiveDim S₀) (effectiveDim Ξ)) :=
  (renkf_unified_multistep_bounds hφ hS₀ hΞ hΓ hN proc hq).1

private noncomputable def counterexampleS₀ (D : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal fun i : Fin D ↦ if i.1 = 0 then 1 else (D : ℝ)⁻¹

private lemma counterexampleS₀_posDef {D : ℕ} (hD : 2 ≤ D) :
    (counterexampleS₀ D).PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  split_ifs
  · norm_num
  · positivity

private lemma counterexampleS₀_trace {D : ℕ} (hD : 2 ≤ D) :
    (counterexampleS₀ D).trace = (2 * (D : ℝ) - 1) / (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
  let e0 : Fin D := ⟨0, by omega⟩
  simp only [counterexampleS₀, Matrix.trace_diagonal]
  rw [← Finset.add_sum_erase Finset.univ
    (fun i : Fin D ↦ if i.1 = 0 then (1 : ℝ) else (D : ℝ)⁻¹) (Finset.mem_univ e0)]
  have h0 : (if e0.1 = 0 then (1 : ℝ) else (D : ℝ)⁻¹) = 1 := by simp [e0]
  have hrest : ∑ i ∈ Finset.univ.erase e0, (if i.1 = 0 then (1 : ℝ) else (D : ℝ)⁻¹) =
      ((D - 1 : ℕ) : ℝ) * (D : ℝ)⁻¹ := by
    have hcongr : ∑ i ∈ Finset.univ.erase e0, (if i.1 = 0 then (1 : ℝ) else (D : ℝ)⁻¹) =
        ∑ _i ∈ Finset.univ.erase e0, (D : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hine : i ≠ e0 := Finset.ne_of_mem_erase hi
      have hi0 : i.1 ≠ 0 := fun h ↦ hine (Fin.ext h)
      simp [hi0]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e0),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h0, hrest, Nat.cast_sub (by omega), Nat.cast_one]
  field_simp [hDne]
  ring

private lemma counterexampleS₀_l2_opNorm {D : ℕ} (hD : 2 ≤ D) :
    ‖counterexampleS₀ D‖ = 1 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  let e0 : Fin D := ⟨0, by omega⟩
  have hpsd := (counterexampleS₀_posDef hD).posSemidef
  have hle : ‖counterexampleS₀ D‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hsq : ‖(counterexampleS₀ D).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have happ : (counterexampleS₀ D).toEuclideanLin x i =
          (if i.1 = 0 then (1 : ℝ) else (D : ℝ)⁻¹) * x i := by
        simp [counterexampleS₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
      rw [happ, mul_pow]
      have hc : (if i.1 = 0 then (1 : ℝ) else (D : ℝ)⁻¹) ^ 2 ≤ 1 := by
        split_ifs
        · norm_num
        · rw [inv_pow]
          exact inv_le_one_of_one_le₀ (by nlinarith)
      exact mul_le_of_le_one_left (sq_nonneg _) hc
    exact abs_le_of_sq_le_sq' hsq (norm_nonneg _) |>.2
  have hge : 1 ≤ ‖counterexampleS₀ D‖ := by
    let v : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 fun i : Fin D ↦ if i = e0 then 1 else 0
    have hv1 : ‖v‖ = 1 := by
      have hvsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [v]
      exact (sq_eq_one_iff.mp hvsq).resolve_right (by linarith [norm_nonneg v])
    have hlin : ‖(counterexampleS₀ D).toEuclideanLin v‖ = 1 := by
      have hsq : ‖(counterexampleS₀ D).toEuclideanLin v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hterm (i : Fin D) : (counterexampleS₀ D).toEuclideanLin v i ^ 2 =
            if i = e0 then (1 : ℝ) else 0 := by
          simp only [counterexampleS₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec_diagonal, v]
          by_cases hi : i = e0
          · subst hi; simp [e0]
          · simp [hi]
        simp_rw [hterm]
        simp
      exact (sq_eq_one_iff.mp hsq).resolve_right
        (by linarith [norm_nonneg ((counterexampleS₀ D).toEuclideanLin v)])
    have hop : ‖(counterexampleS₀ D).toEuclideanLin v‖ ≤ ‖counterexampleS₀ D‖ * ‖v‖ := by
      rw [Matrix.l2_opNorm_def]
      exact (counterexampleS₀ D).toEuclideanLin.toContinuousLinearMap.le_opNorm v
    simpa only [hlin, hv1, mul_one] using hop
  exact le_antisymm hle hge

private lemma counterexampleS₀_effectiveDim_le_two {D : ℕ} (hD : 2 ≤ D) :
    effectiveDim (counterexampleS₀ D) ≤ 2 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [effectiveDim_def, counterexampleS₀_trace hD, counterexampleS₀_l2_opNorm hD, div_one]
  rw [div_le_iff₀ hDpos]
  linarith

/-- **Formal Disproof (`\eqref{eq:covtracebound}`)**:
The literal intermediate covariance-trace bound
`‖|Tr(\widehat{\Sigma}^{(j-1)})|‖_q ≤ c₃(‖Σ^{(0)}‖, ‖A‖, ‖H‖, ‖Γ⁻¹‖, ‖Γ‖, ‖Ξ‖, q, j) * r₂(Σ^{(0)})`
(`main.tex`, lines 567 and 945) is false even under all standing
hypotheses of Theorem 3.1: for `A = 0, H = 0, Γ = I_D, Ξ = I_D, S₀ = diag(1, D⁻¹, …, D⁻¹)` on
`ℝ^D` with `N = D ≥ 2`, all operator norms are constant (`≤ 1`) and `r₂(S₀) ≤ 2`, yet at
`j = 2` (`j - 1 = 1`), `\widehat{\Sigma}^{(1)} = sampleCov (ξ^{(1)})` has
`‖|Tr(\widehat{\Sigma}^{(1)})|‖₁ = D`. Proved using standard Lean axioms only. -/
theorem errata_eq_covtracebound_counterexample :
    ¬ ∃ c₃ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ,
      ∀ {Ω d k : Type} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
        [Fintype k] [DecidableEq k] (P : Measure Ω) [IsProbabilityMeasure P]
        (A : Matrix d d ℝ) (H : Matrix k d ℝ) (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ)
        (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ) (y : ℕ → k → ℝ) (N : ℕ)
        (_hS₀ : S₀.PosDef) (_hΞ : Ξ.PosSemidef) (_hΓ : Γ.PosDef)
        (_hN : max (effectiveDim S₀) (max (effectiveDim Ξ) (effectiveDim Γ)) ≤ (N : ℝ))
        (proc : IsREnKFProcess P 1 A H Ξ Γ μ₀ S₀ y N) (j : ℕ) (_hj : 1 ≤ j)
        (q : ℝ) (_hq : 1 ≤ q),
        eLpNorm (fun ω ↦ |(proc.SHat (j - 1) ω).trace|) (ENNReal.ofReal q) P ≤
          ENNReal.ofReal (c₃ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q j * effectiveDim S₀) := by
  rintro ⟨c₃, hc₃⟩
  set C := c₃ 1 0 0 1 1 1 1 2
  obtain ⟨D, hD_gt⟩ := exists_nat_gt (max 2 (2 * C))
  have hD2 : 2 ≤ D := by
    have : (2 : ℝ) < (D : ℝ) := lt_of_le_of_lt (le_max_left _ _) hD_gt
    exact_mod_cast this.le
  have hD_twoC : 2 * C < (D : ℝ) := lt_of_le_of_lt (le_max_right _ _) hD_gt
  let _ : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  let S₀ : Matrix (Fin D) (Fin D) ℝ := counterexampleS₀ D
  let A : Matrix (Fin D) (Fin D) ℝ := 0
  let H : Matrix (Fin D) (Fin D) ℝ := 0
  let Ξ : Matrix (Fin D) (Fin D) ℝ := 1
  let Γ : Matrix (Fin D) (Fin D) ℝ := 1
  let μ₀ : Fin D → ℝ := 0
  let y : ℕ → Fin D → ℝ := fun _ _ ↦ 0
  have hS₀ : S₀.PosDef := counterexampleS₀_posDef hD2
  have hΞ : Ξ.PosSemidef := Matrix.PosSemidef.one
  have hΓ : Γ.PosDef := Matrix.PosDef.one
  have hS₀_norm : ‖S₀‖ = 1 := counterexampleS₀_l2_opNorm hD2
  have hA_norm : ‖A‖ = 0 := norm_zero
  have hH_norm : ‖H‖ = 0 := norm_zero
  have hΓ_norm : ‖Γ‖ = 1 := by
    have hle : ‖(1 : Matrix (Fin D) (Fin D) ℝ)‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      have hsq : ‖(1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp [Matrix.toEuclideanLin]
      exact abs_le_of_sq_le_sq' hsq (norm_nonneg _) |>.2
    have hge : 1 ≤ ‖(1 : Matrix (Fin D) (Fin D) ℝ)‖ := by
      let v : EuclideanSpace ℝ (Fin D) :=
        WithLp.toLp 2 fun i : Fin D ↦ if i = ⟨0, by omega⟩ then 1 else 0
      have hv1 : ‖v‖ = 1 := by
        have hvsq : ‖v‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp [v]
        exact (sq_eq_one_iff.mp hvsq).resolve_right (by linarith [norm_nonneg v])
      have hlin : (1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin v = v := by
        ext i; simp [Matrix.toEuclideanLin]
      have hop : ‖(1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin v‖ ≤
          ‖(1 : Matrix (Fin D) (Fin D) ℝ)‖ * ‖v‖ := by
        rw [Matrix.l2_opNorm_def]
        exact (1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin.toContinuousLinearMap.le_opNorm v
      simpa only [hlin, hv1, mul_one] using hop
    exact le_antisymm hle hge
  have hΓinv_norm : ‖Γ⁻¹‖ = 1 := by simp [Γ, hΓ_norm]
  have hΞ_norm : ‖Ξ‖ = 1 := hΓ_norm
  have hN : max (effectiveDim S₀) (max (effectiveDim Ξ) (effectiveDim Γ)) ≤ (D : ℝ) := by
    have h1 : effectiveDim S₀ ≤ (D : ℝ) := by
      simpa only [Fintype.card_fin] using effectiveDim_le_card hS₀.posSemidef
    have h2 : effectiveDim Ξ ≤ (D : ℝ) := by
      simpa only [Fintype.card_fin] using effectiveDim_le_card hΞ
    have h3 : effectiveDim Γ ≤ (D : ℝ) := by
      simpa only [Fintype.card_fin] using effectiveDim_le_card hΓ.posSemidef
    exact max_le h1 (max_le h2 h3)
  obtain ⟨Ω, _, P, hP, ⟨proc⟩⟩ := exists_isREnKFProcess (1 : ℝ) A H Ξ Γ μ₀ S₀ y D
  have hbound := hc₃ P A H Ξ Γ μ₀ S₀ y D hS₀ hΞ hΓ hN proc 2 (by omega) 1 le_rfl
  simp only [Nat.reduceSub, ENNReal.ofReal_one, hS₀_norm, hA_norm, hH_norm,
    hΓinv_norm, hΓ_norm, hΞ_norm] at hbound
  have hmap0 : P.map (proc.stepNoise 0) = renkfStepKernel (Fin D) (Fin D) Ξ Γ D (μ₀, S₀) :=
    map_stepNoise_zero proc
  have hmeas0 : Measurable (proc.stepNoise 0) := proc.measurable_stepNoise' 0
  have hSHat1 : (fun ω ↦ |(proc.SHat 1 ω).trace|) =
      fun ω ↦ (sampleCov (proc.xiNoise 0 ω)).trace := by
    funext ω
    have hS1 : proc.SHat 1 ω = sampleCov (proc.xiNoise 0 ω) := by
      rw [proc.SHat_succ_eq 0 ω, renkfCycleAnalysisCov_def, combinedAnalysisCov_one]
      have hC1 : renkfCycleForecastCov A (proc.uResampled 0 ω, proc.xiNoise 0 ω,
        proc.etaNoise 0 ω) =
          sampleCov (proc.xiNoise 0 ω) := by
        rw [renkfCycleForecastCov_def]
        congr 1
        ext n i
        rw [renkfCycleForecastParticles_def, enkfForecastParticles_apply]
        simp [A]
      have hK0 : ∀ M, kalmanGain H Γ M = 0 := fun M ↦ by simp [kalmanGain_def, H]
      rw [hC1]
      simp [kalmanCovUpdate_def, renkfOffset_def, hK0]
    rw [hS1, abs_of_nonneg (sampleCov_posSemidef _).trace_nonneg]
  have hX_meas : ∀ n : Fin D, Measurable (fun ω ↦ proc.xiNoise 0 ω n) := by
    intro n
    have hrew : (fun ω ↦ proc.xiNoise 0 ω n) =
        (fun x : Fin D → Fin D → ℝ ↦ x n) ∘
          ((Prod.fst ∘ Prod.snd) ∘ proc.stepNoise 0) := by
      funext ω; simp [proc.stepNoise_def]
    rw [hrew]
    exact (measurable_pi_apply n).comp ((measurable_fst.comp measurable_snd).comp hmeas0)
  have hmap_xi : P.map (fun ω n ↦ proc.xiNoise 0 ω n) =
      Measure.pi fun _ : Fin D ↦
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin D)) Ξ).map WithLp.ofLp := by
    have hcomp : (fun ω n ↦ proc.xiNoise 0 ω n) =
        (Prod.fst ∘ Prod.snd) ∘ proc.stepNoise 0 := by
      funext ω; simp [proc.stepNoise_def]
    rw [hcomp, ← Measure.map_map (measurable_fst.comp measurable_snd) hmeas0, hmap0]
    rw [renkfStepKernel_apply]
    have _ : IsProbabilityMeasure
        (Measure.pi fun _ : Fin D ↦
          (multivariateGaussian (WithLp.toLp 2 μ₀) S₀).map WithLp.ofLp) :=
      Measure.pi.instIsProbabilityMeasure _
    have _ : IsProbabilityMeasure
        (Measure.pi fun _ : Fin D ↦
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin D)) Γ).map WithLp.ofLp) :=
      Measure.pi.instIsProbabilityMeasure _
    rw [← Measure.map_map measurable_fst measurable_snd]
    simp [Measure.map_snd_prod, Measure.map_fst_prod]
  have hmeas_to : Measurable (fun x : Fin D → Fin D → ℝ ↦ fun n ↦ WithLp.toLp 2 (x n)) :=
    measurable_pi_iff.mpr fun n ↦
      (WithLp.measurable_toLp 2 (Fin D → ℝ)).comp (measurable_pi_apply n)
  have hpi : P.map (fun ω n ↦ WithLp.toLp 2 (proc.xiNoise 0 ω n)) =
      Measure.pi fun _ : Fin D ↦
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin D)) (1 : Matrix (Fin D) (Fin D) ℝ)) := by
    have hcomp : (fun ω n ↦ WithLp.toLp 2 (proc.xiNoise 0 ω n)) =
        (fun x : Fin D → Fin D → ℝ ↦ fun n ↦ WithLp.toLp 2 (x n)) ∘
          (fun ω n ↦ proc.xiNoise 0 ω n) := rfl
    rw [hcomp, ← Measure.map_map hmeas_to (measurable_pi_iff.mpr hX_meas), hmap_xi,
      Measure.pi_map_pi (fun _ ↦ (WithLp.measurable_toLp 2 (Fin D → ℝ)).aemeasurable)]
    congr 1
    funext n
    rw [Measure.map_map (WithLp.measurable_toLp 2 (Fin D → ℝ))
      (WithLp.measurable_ofLp 2 (Fin D → ℝ))]
    have hid : (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) ∘ WithLp.ofLp = id := by
      funext x; rfl
    rw [hid, Measure.map_id]
  have hlaw : ∀ n : Fin D, HasLaw (fun ω ↦ WithLp.toLp 2 (proc.xiNoise 0 ω n))
      (multivariateGaussian 0 (1 : Matrix (Fin D) (Fin D) ℝ)) P := by
    intro n
    have hm : Measurable (fun ω ↦ WithLp.toLp 2 (proc.xiNoise 0 ω n)) :=
      (WithLp.measurable_toLp 2 (Fin D → ℝ)).comp (hX_meas n)
    refine ⟨hm.aemeasurable, ?_⟩
    have hm2 : Measurable (fun ω m ↦ WithLp.toLp 2 (proc.xiNoise 0 ω m)) :=
      measurable_pi_iff.mpr fun m ↦ (WithLp.measurable_toLp 2 (Fin D → ℝ)).comp (hX_meas m)
    have hcomp : (fun ω ↦ WithLp.toLp 2 (proc.xiNoise 0 ω n)) =
        (fun x : Fin D → EuclideanSpace ℝ (Fin D) ↦ x n) ∘
          (fun ω m ↦ WithLp.toLp 2 (proc.xiNoise 0 ω m)) := rfl
    rw [hcomp]
    rw [← Measure.map_map (measurable_pi_apply n) hm2, hpi, (measurePreserving_eval _ n).map_eq]
  have hindep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (proc.xiNoise 0 ω n)) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun n ↦ (hlaw n).aemeasurable).mpr ?_
    rw [hpi]
    simp_rw [(hlaw _).map_eq]
  have hexact := eLpNorm_one_trace_sampleCov_stdGaussian hD2 hindep hlaw
  rw [hSHat1, hexact] at hbound
  have hreal : (D : ℝ) ≤ C * effectiveDim S₀ := by
    by_cases hneg : C * effectiveDim S₀ < 0
    · rw [ENNReal.ofReal_of_nonpos hneg.le, le_zero_iff, ENNReal.ofReal_eq_zero] at hbound
      have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
      exact absurd hbound hDpos.not_ge
    · exact (ENNReal.ofReal_le_ofReal_iff (not_lt.mp hneg)).mp hbound
  have hC_nn : 0 ≤ C := by
    by_contra hCneg
    push Not at hCneg
    have heff_pos : 0 < effectiveDim S₀ :=
      lt_of_lt_of_le zero_lt_one (one_le_effectiveDim hS₀.posSemidef (by
        intro hzero
        have h0 := congr_arg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩)
          hzero
        simp [S₀, counterexampleS₀] at h0))
    have hprod_neg : C * effectiveDim S₀ < 0 := mul_neg_of_neg_of_pos hCneg heff_pos
    linarith
  have hle_2C : C * effectiveDim S₀ ≤ 2 * C := by
    calc C * effectiveDim S₀
        ≤ C * 2 := mul_le_mul_of_nonneg_left (counterexampleS₀_effectiveDim_le_two hD2) hC_nn
      _ = 2 * C := mul_comm C 2
  linarith

end Case1Erratum

/-! ### 3. Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuity

/-- **Joint standing-hypothesis non-vacuity witness** for both Theorem 3.1
(`renkf_multistep_bounds`) and Remark 2 (`renkf_squareRoot_multistep_bounds`). -/
theorem exists_nonvacuous_renkfProcess_witness :
    ∃ (Ω₁ Ω₀ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₀)
      (P₁ : Measure Ω₁) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₀)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
      (Ξ : Matrix (Fin 2) (Fin 2) ℝ) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
      (μ₀ : Fin 2 → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (y : ℕ → Fin 2 → ℝ) (N : ℕ),
      S₀.PosDef ∧ Ξ.PosSemidef ∧ Γ.PosDef ∧
        max (effectiveDim S₀) (max (effectiveDim Ξ) (effectiveDim Γ)) ≤ (N : ℝ) ∧
        Nonempty (IsREnKFProcess P₁ 1 A H Ξ Γ μ₀ S₀ y N) ∧
        Nonempty (IsREnKFProcess P₀ 0 A H Ξ Γ μ₀ S₀ y N) := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Ξ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μ₀ : Fin 2 → ℝ := 0
  let y : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  have hS₀ : S₀.PosDef := Matrix.PosDef.one
  have hΞ : Ξ.PosSemidef := Matrix.PosSemidef.one
  have hΓ : Γ.PosDef := Matrix.PosDef.one
  have hN : max (effectiveDim S₀) (max (effectiveDim Ξ) (effectiveDim Γ)) ≤ (2 : ℕ) := by
    have h1 : effectiveDim S₀ ≤ 2 := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using effectiveDim_le_card hS₀.posSemidef
    have h2 : effectiveDim Ξ ≤ 2 := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using effectiveDim_le_card hΞ
    have h3 : effectiveDim Γ ≤ 2 := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using effectiveDim_le_card hΓ.posSemidef
    exact max_le h1 (max_le h2 h3)
  obtain ⟨Ω₁, _, P₁, hP₁, ⟨proc1⟩⟩ := exists_isREnKFProcess (1 : ℝ) A H Ξ Γ μ₀ S₀ y 2
  obtain ⟨Ω₀, _, P₀, hP₀, ⟨proc0⟩⟩ := exists_isREnKFProcess (0 : ℝ) A H Ξ Γ μ₀ S₀ y 2
  exact ⟨Ω₁, Ω₀, _, _, P₁, P₀, hP₁, hP₀, A, H, Ξ, Γ, μ₀, S₀, y, 2, hS₀, hΞ, hΓ, hN,
    ⟨proc1⟩, ⟨proc0⟩⟩

end NonVacuity

end Papers.arxiv_2308_08751
