module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Bhandari, Jakiw Pidstrigach,
   Sebastian Reich, "Affine Invariant Ensemble Transform Methods to Improve Predictive
   Uncertainty in Neural Networks", arXiv:2309.04742 (v1), https://arxiv.org/abs/2309.04742.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04742.EstimatorConvergence

/-!
# Mean-Field Flow Continuity, Composite Error Fields, and Pointwise ODE Difference Bound

Joint continuity of the finite-particle ALDI flow and mean-field flows, composite
$O(J^{-1/4})$ and $O(J^{-1/2})$ estimator error fields `errFieldQuarter` and `errFieldHalf`
with uniform $L^p(\Omega)$ convergence rates, and the pointwise differential inequality for
$\Delta_s^2 = \frac{1}{J} \sum_{j=1}^J \|\eta_s^j - \theta_s^j\|^2$ of Diksha Bhandari, Jakiw
Pidstrigach, and Sebastian Reich, *Affine Invariant ensemble transform methods to improve predictive
uncertainty in neural networks* (`arXiv:2309.04742v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_04742.continuousOn_uncurry_aldiFlow`,
  `Papers.arxiv_2309_04742.continuous_uncurry_eta`.
- `Papers.arxiv_2309_04742.errFieldQuarter`, `Papers.arxiv_2309_04742.errFieldHalf`,
  `Papers.arxiv_2309_04742.continuous_uncurry_errFieldQuarter`,
  `Papers.arxiv_2309_04742.continuousOn_uncurry_errFieldHalf`,
  `Papers.arxiv_2309_04742.errFieldQuarter_moment_bound`,
  `Papers.arxiv_2309_04742.errFieldHalf_moment_bound`.
- `Papers.arxiv_2309_04742.mflDiffConsts`, `Papers.arxiv_2309_04742.mflDiffConsts_nonneg`,
  `Papers.arxiv_2309_04742.pointwise_ode_diff_bound`.

## Source correspondence

- `journal.tex` (`arXiv:2309.04742v1`): Section 3.2
  (`\label{thm:mfl_deterministic_aldi}`, lines 574–647) and Appendix C.3
  (`\label{sec:mfl_deterministic_aldi_proof}`, lines 1639–1758).

## Formalization notes

None in the declarations of this module (see `Papers/arxiv_2309_04742/Errata.lean` and
`Papers/arxiv_2309_04742/README.md` for Section 3.1 display sign discrepancies in the compiled
source).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_04742

private abbrev Vec (D : ℕ) := EuclideanSpace ℝ (Fin D)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev piGauss {D : ℕ} (m₀ : Vec D) (P₀ : Mat D) (J : ℕ) :=
  Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀

/-! ### 1. Matrix Norm Helpers and Joint Continuity of Flows and Error Fields -/

section ContinuityAndErrors

private lemma continuous_matOpNorm_comp {X m n : Type*} [TopologicalSpace X] [Fintype m]
    [Fintype n] [DecidableEq n] (A : X → Matrix m n ℝ) (hA : ∀ i k, Continuous (fun x ↦ A x i k)) :
    Continuous (fun x ↦ matOpNorm (A x)) := by
  have hlip : ∀ x y, |matOpNorm (A x) - matOpNorm (A y)| ≤ matFrobNorm (A x - A y) := fun x y ↦ by
    have h1 : matOpNorm (A x) - matOpNorm (A y) ≤ matOpNorm (A x - A y) := by
      have h := matOpNorm_add_le (A x - A y) (A y)
      rw [sub_add_cancel] at h
      linarith
    have h2 : matOpNorm (A y) - matOpNorm (A x) ≤ matOpNorm (A x - A y) := by
      have h := matOpNorm_add_le (A y - A x) (A x)
      rw [sub_add_cancel, show A y - A x = -(A x - A y) by abel, matOpNorm_neg] at h
      linarith
    exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (matOpNorm_le_matFrobNorm _)
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun x ↦ matFrobNorm (A x - A x₀)) (𝓝 x₀) (𝓝 0) := by
    simpa only [sub_self, matFrobNorm_zero] using
      ((continuous_matFrobNorm_comp (fun x ↦ A x - A x₀)
        fun i k ↦ (hA i k).sub continuous_const).continuousAt (x := x₀)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) fun x ↦ ?_
  rw [Real.norm_eq_abs]
  exact hlip x x₀

section MeanFieldExpContinuity

open scoped Matrix.Norms.Frobenius

variable {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
  (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)

include hP₀ in
private lemma continuousOn_measureExp_logisticProb_meanField :
    ContinuousOn (fun s ↦ measureExp (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s)
      (logisticProb Φ)) (Set.Ici 0) := by
  let S := LinearMap.ker P₀.toEuclideanLin
  have h1 := (locallyLipschitzOn_measureExp_logisticProb Φ S).continuousOn
  have hpair : ContinuousOn (fun s ↦ (meanFieldMean Φ d m_prior P_prior m₀ P₀ s,
      meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) (Set.Ici 0) :=
    (continuous_meanFieldMean Φ d m_prior P_prior m₀ P₀).continuousOn.prodMk
      (continuous_meanFieldCov Φ d m_prior P_prior m₀ P₀).continuousOn
  have hcomp := h1.comp hpair fun s _ ↦
    mem_fixedKernelPSDSet_meanField Φ d m_prior P_prior m₀ hP₀ s
  exact hcomp.congr fun s _ ↦ by rw [meanFieldMeasure_def]; rfl

include hP₀ in
private lemma continuousOn_measureExpMat_logisticWeightMat_meanField (i k : Fin N) :
    ContinuousOn (fun s ↦ measureExpMat (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s)
      (logisticWeightMat Φ) i k) (Set.Ici 0) := by
  let S := LinearMap.ker P₀.toEuclideanLin
  have h1 := (locallyLipschitzOn_measureExpMat_logisticWeightMat Φ S).continuousOn
  have hpair : ContinuousOn (fun s ↦ (meanFieldMean Φ d m_prior P_prior m₀ P₀ s,
      meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) (Set.Ici 0) :=
    (continuous_meanFieldMean Φ d m_prior P_prior m₀ P₀).continuousOn.prodMk
      (continuous_meanFieldCov Φ d m_prior P_prior m₀ P₀).continuousOn
  have hcomp := h1.comp hpair fun s _ ↦
    mem_fixedKernelPSDSet_meanField Φ d m_prior P_prior m₀ hP₀ s
  have heval : Continuous (fun A : Mat N ↦ A i k) :=
    (continuous_apply k).comp (continuous_apply i)
  exact (heval.comp_continuousOn hcomp).congr fun s _ ↦ by rw [meanFieldMeasure_def]; rfl

end MeanFieldExpContinuity

variable {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D))

/-- Joint continuity of `(s, ω) ↦ aldiFlow Φ d m_prior P_prior s ω` on `[0, ∞) × (Fin J → ℝ^D)`
when `0 < J` and `P_prior.PosDef`. -/
theorem continuousOn_uncurry_aldiFlow {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) {J : ℕ} (hJ : 0 < J) :
    ContinuousOn (Function.uncurry (aldiFlow (J := J) Φ d m_prior P_prior))
      (Set.Ici 0 ×ˢ Set.univ) := by
  intro ⟨s₀, ω₀⟩ hmem
  have hs₀ : 0 ≤ s₀ := hmem.1
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let T : ℝ := s₀ + 1
  have hT : 0 ≤ T := by linarith
  let R : ℝ := ‖ω₀‖ + 1
  have hR : 0 ≤ R := by positivity
  let R' : ℝ := Real.sqrt ((J : ℝ) * aldiAprioriConst Φ d m_prior P_prior T) * R
  let K : ℝ := (aldiEnsembleLipConst Φ d m_prior P_prior R' : ℝ)
  let L : ℝ := Real.exp (K * T)
  have hL_pos : 0 < L := Real.exp_pos _
  have hcont_t : ContinuousWithinAt (fun s ↦ aldiFlow Φ d m_prior P_prior s ω₀) (Set.Ici 0) s₀ :=
    (isGlobalForwardODESol_aldiFlow hJ Φ d m_prior hPprior ω₀).continuousOn s₀ hs₀
  obtain ⟨δ₁, hδ₁, hball_t⟩ := Metric.continuousWithinAt_iff.mp hcont_t (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ 1) (ε / (2 * L)), by positivity, fun ⟨s, ω⟩ hmem' hdist ↦ ?_⟩
  have hs : 0 ≤ s := hmem'.1
  rw [Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨hd_s, hd_ω⟩ := hdist
  have hs_le : s ≤ T := by
    have : |s - s₀| < 1 := by
      rw [← Real.dist_eq]; exact hd_s.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith [(abs_lt.mp this).2]
  have hω_mem : ω ∈ Metric.closedBall 0 R := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖ω - ω₀‖ < 1 := by
      rw [← dist_eq_norm]; exact hd_ω.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : ‖ω‖ ≤ ‖ω - ω₀‖ + ‖ω₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ω - ω₀) ω₀
    linarith
  have hω₀_mem : ω₀ ∈ Metric.closedBall 0 R := by
    rw [mem_closedBall_zero_iff]; linarith
  have hlip := (lipschitzOnWith_aldiFlow_closedBall hJ Φ d m_prior hPprior hs R).dist_le_mul
    ω hω_mem ω₀ hω₀_mem
  have hKs_le : (aldiEnsembleLipConst Φ d m_prior P_prior
      (Real.sqrt ((J : ℝ) * aldiAprioriConst Φ d m_prior P_prior s) * max R 0) : ℝ) ≤ K := by
    have hR_le : Real.sqrt ((J : ℝ) * aldiAprioriConst Φ d m_prior P_prior s) * max R 0 ≤ R' := by
      rw [max_eq_left hR]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (aldiAprioriConst_mono Φ d m_prior P_prior hs_le) (Nat.cast_nonneg J))) hR
    exact_mod_cast aldiEnsembleLipConst_mono Φ d m_prior P_prior hR_le
  have hLs_le : ((Real.exp ((aldiEnsembleLipConst Φ d m_prior P_prior
      (Real.sqrt ((J : ℝ) * aldiAprioriConst Φ d m_prior P_prior s) * max R 0) : ℝ) * s)).toNNReal
      : ℝ) ≤ L := by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul hKs_le hs_le hs (NNReal.coe_nonneg _))
  have hd1 :
      dist (aldiFlow Φ d m_prior P_prior s ω) (aldiFlow Φ d m_prior P_prior s ω₀) < ε / 2 :=
    calc
      dist (aldiFlow Φ d m_prior P_prior s ω) (aldiFlow Φ d m_prior P_prior s ω₀)
          ≤ L * dist ω ω₀ := hlip.trans (mul_le_mul_of_nonneg_right hLs_le dist_nonneg)
      _ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left (hd_ω.trans_le (min_le_right _ _)) hL_pos
      _ = ε / 2 := by field_simp [hL_pos.ne']
  have hd2 :
      dist (aldiFlow Φ d m_prior P_prior s ω₀) (aldiFlow Φ d m_prior P_prior s₀ ω₀) < ε / 2 :=
    hball_t hs (hd_s.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  change dist (aldiFlow Φ d m_prior P_prior s ω) (aldiFlow Φ d m_prior P_prior s₀ ω₀) < ε
  exact (dist_triangle _ (aldiFlow Φ d m_prior P_prior s ω₀) _).trans_lt (by linarith)

/-- Composite $O(J^{-1/4})$ error field `Z₁(s, ω)` collecting all `J^{-1/4}` and initial-time
covariance estimator errors along the mean-field particles. -/
def errFieldQuarter {J : ℕ} (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ)
    (s : ℝ) (ω : Fin J → EuclideanSpace ℝ (Fin D)) : ℝ :=
  let η_s := fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)
  |Real.sqrt (empCov η_s).trace - Real.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).trace| +
    |Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace| +
    ‖empMean η_s - meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖ +
    matFrobNorm (empCov ω - P₀)

theorem errFieldQuarter_def {J : ℕ} (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ)
    (s : ℝ) (ω : Fin J → EuclideanSpace ℝ (Fin D)) :
    errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω =
      let η_s := fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)
      |Real.sqrt (empCov η_s).trace -
          Real.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).trace| +
        |Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace| +
        ‖empMean η_s - meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖ +
        matFrobNorm (empCov ω - P₀) := (rfl)

/-- Composite $O(J^{-1/2})$ error field `Z₂(s, ω)` collecting all `J^{-1/2}` mean-field
estimator errors at time `s`. -/
def errFieldHalf {J : ℕ} (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ)
    (s : ℝ) (ω : Fin J → EuclideanSpace ℝ (Fin D)) : ℝ :=
  let η_s := fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)
  let μ_s := meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s
  matOpNorm (empCov η_s - meanFieldCov Φ d m_prior P_prior m₀ P₀ s) +
    ‖empMean η_s - meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖ +
    ‖measureExp (empMeasure η_s) (logisticProb Φ) - measureExp μ_s (logisticProb Φ)‖ +
    matOpNorm (measureExpMat (empMeasure η_s) (logisticWeightMat Φ) -
      measureExpMat μ_s (logisticWeightMat Φ))

theorem errFieldHalf_def {J : ℕ} (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ)
    (s : ℝ) (ω : Fin J → EuclideanSpace ℝ (Fin D)) :
    errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω =
      let η_s := fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)
      let μ_s := meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s
      matOpNorm (empCov η_s - meanFieldCov Φ d m_prior P_prior m₀ P₀ s) +
        ‖empMean η_s - meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖ +
        ‖measureExp (empMeasure η_s) (logisticProb Φ) - measureExp μ_s (logisticProb Φ)‖ +
        matOpNorm (measureExpMat (empMeasure η_s) (logisticWeightMat Φ) -
          measureExpMat μ_s (logisticWeightMat Φ)) := (rfl)

/-- Nonnegativity of `errFieldQuarter`. -/
@[simp]
theorem errFieldQuarter_nonneg {J : ℕ} (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ)
    (s : ℝ) (ω : Fin J → EuclideanSpace ℝ (Fin D)) :
    0 ≤ errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω :=
  add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _))
    (matFrobNorm_nonneg _)

/-- Nonnegativity of `errFieldHalf`. -/
@[simp]
theorem errFieldHalf_nonneg {J : ℕ} (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ)
    (s : ℝ) (ω : Fin J → EuclideanSpace ℝ (Fin D)) :
    0 ≤ errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω :=
  add_nonneg (add_nonneg (add_nonneg (matOpNorm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (matOpNorm_nonneg _)

/-- Joint continuity of `(s, ω) ↦ (fun j ↦ aldiMeanFieldFlow ... s (ω j))`. -/
theorem continuous_uncurry_eta {J : ℕ} (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ) :
    Continuous (fun p : ℝ × (Fin J → EuclideanSpace ℝ (Fin D)) ↦ fun j : Fin J ↦
      aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j)) :=
  continuous_pi fun j ↦ (continuous_uncurry_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀).comp
    (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))

/-- Joint continuity of `errFieldQuarter` on `ℝ × (Fin J → ℝ^D)`. -/
theorem continuous_uncurry_errFieldQuarter {J : ℕ} (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ) :
    Continuous (Function.uncurry (errFieldQuarter (J := J) Φ d m_prior P_prior m₀ P₀)) := by
  have hη := continuous_uncurry_eta (J := J) Φ d m_prior P_prior m₀ P₀
  have hcov_η : ∀ i k, Continuous (fun p : ℝ × (Fin J → Vec D) ↦
      empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j)) i k) :=
    fun i k ↦ (continuous_empCov_entry i k).comp hη
  have htr_η : Continuous (fun p : ℝ × (Fin J → Vec D) ↦
      Real.sqrt (empCov (fun j ↦
        aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j))).trace) :=
    Real.continuous_sqrt.comp (continuous_finset_sum_aux Finset.univ fun i _ ↦ hcov_η i i)
  have htr_P : Continuous (fun p : ℝ × (Fin J → Vec D) ↦
      Real.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ p.1).trace) :=
    Real.continuous_sqrt.comp (continuous_finset_sum_aux Finset.univ fun i _ ↦
      ((continuous_apply i).comp ((continuous_apply i).comp
        (continuous_meanFieldCov Φ d m_prior P_prior m₀ P₀))).comp continuous_fst)
  have htr_0 : Continuous (fun p : ℝ × (Fin J → Vec D) ↦ Real.sqrt (empCov p.2).trace) :=
    Real.continuous_sqrt.comp (continuous_finset_sum_aux Finset.univ fun i _ ↦
      (continuous_empCov_entry i i).comp continuous_snd)
  have hmean_η : Continuous (fun p : ℝ × (Fin J → Vec D) ↦
      empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j))) := by
    have heq : (fun p : ℝ × (Fin J → Vec D) ↦
        empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j))) =
        fun p ↦ ((J : ℝ)⁻¹) • ∑ j : Fin J,
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j) :=
      funext fun p ↦ empMean_eq_smul_sum _
    rw [heq]
    exact (continuous_const (y := (J : ℝ)⁻¹)).smul (continuous_finset_sum_aux Finset.univ fun j _ ↦
      (continuous_apply j).comp hη)
  have hfrob_0 : Continuous (fun p : ℝ × (Fin J → Vec D) ↦ matFrobNorm (empCov p.2 - P₀)) :=
    continuous_matFrobNorm_comp (fun p : ℝ × (Fin J → Vec D) ↦ empCov p.2 - P₀) fun i k ↦
      ((continuous_empCov_entry i k).comp continuous_snd).sub continuous_const
  exact (((htr_η.sub htr_P).abs.add (htr_0.sub continuous_const).abs).add
    (hmean_η.sub ((continuous_meanFieldMean Φ d m_prior P_prior m₀ P₀).comp continuous_fst)).norm
    ).add hfrob_0

/-- Joint continuity of `errFieldHalf` on `[0, ∞) × (Fin J → ℝ^D)` when `P₀.PosSemidef`. -/
theorem continuousOn_uncurry_errFieldHalf {J : ℕ} (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) :
    ContinuousOn (Function.uncurry (errFieldHalf (J := J) Φ d m_prior P_prior m₀ P₀))
      (Set.Ici 0 ×ˢ Set.univ) := by
  have hη := continuous_uncurry_eta (J := J) Φ d m_prior P_prior m₀ P₀
  have hP_sub : Continuous (fun p : ℝ × (Fin J → Vec D) ↦
      matOpNorm (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j)) -
        meanFieldCov Φ d m_prior P_prior m₀ P₀ p.1)) :=
    continuous_matOpNorm_comp _ fun i k ↦
      ((continuous_empCov_entry i k).comp hη).sub
        (((continuous_apply k).comp ((continuous_apply i).comp
          (continuous_meanFieldCov Φ d m_prior P_prior m₀ P₀))).comp continuous_fst)
  have hmean : Continuous (fun p : ℝ × (Fin J → Vec D) ↦
      ‖empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j)) -
        meanFieldMean Φ d m_prior P_prior m₀ P₀ p.1‖) := by
    have heq : (fun p : ℝ × (Fin J → Vec D) ↦
        empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j))) =
        fun p ↦ ((J : ℝ)⁻¹) • ∑ j : Fin J,
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j) :=
      funext fun p ↦ empMean_eq_smul_sum _
    have h1 : Continuous (fun p : ℝ × (Fin J → Vec D) ↦ ((J : ℝ)⁻¹) • ∑ j : Fin J,
        aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j)) :=
      (continuous_const (y := (J : ℝ)⁻¹)).smul (continuous_finset_sum_aux Finset.univ fun j _ ↦
        (continuous_apply j).comp hη)
    exact ((heq ▸ h1).sub
      ((continuous_meanFieldMean Φ d m_prior P_prior m₀ P₀).comp continuous_fst)).norm
  have hy_emp : Continuous (fun p : ℝ × (Fin J → Vec D) ↦
      measureExp (empMeasure (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j)))
        (logisticProb Φ)) := by
    have heq : (fun p : ℝ × (Fin J → Vec D) ↦
        measureExp (empMeasure (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j)))
          (logisticProb Φ)) =
        fun p ↦ ((J : ℝ)⁻¹) • ∑ j : Fin J,
          logisticProb Φ (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j)) :=
      funext fun p ↦ measureExp_empMeasure _ _
    rw [heq]
    exact (continuous_const (y := (J : ℝ)⁻¹)).smul (continuous_finset_sum_aux Finset.univ fun j _ ↦
      (continuous_logisticProb_aux Φ).comp ((continuous_apply j).comp hη))
  have hy_mf : ContinuousOn (fun p : ℝ × (Fin J → Vec D) ↦
      measureExp (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ p.1) (logisticProb Φ))
      (Set.Ici 0 ×ˢ Set.univ) :=
    (continuousOn_measureExp_logisticProb_meanField Φ d m_prior P_prior m₀ hP₀).comp
      continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hR_emp : ∀ i k, Continuous (fun p : ℝ × (Fin J → Vec D) ↦
      measureExpMat (empMeasure (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j)))
        (logisticWeightMat Φ) i k) := fun i k ↦ by
    have heq : (fun p : ℝ × (Fin J → Vec D) ↦
        measureExpMat (empMeasure (fun j ↦
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j)))
          (logisticWeightMat Φ) i k) =
        fun p ↦ (J : ℝ)⁻¹ * ∑ j : Fin J,
          logisticWeightMat Φ (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j)) i k :=
      funext fun p ↦ by
        rw [measureExpMat_empMeasure]; simp [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [heq]
    exact continuous_const.mul (continuous_finset_sum_aux Finset.univ fun j _ ↦
      (continuous_logisticWeightMat_entry Φ i k).comp ((continuous_apply j).comp hη))
  have hR_sub : ContinuousOn (fun p : ℝ × (Fin J → Vec D) ↦
      matOpNorm (measureExpMat (empMeasure (fun j ↦
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j))) (logisticWeightMat Φ) -
        measureExpMat (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ p.1) (logisticWeightMat Φ)))
      (Set.Ici 0 ×ˢ Set.univ) := by
    let F : ℝ × (Fin J → Vec D) → Mat N := fun p ↦
      measureExpMat (empMeasure (fun j ↦
        aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j))) (logisticWeightMat Φ) -
      measureExpMat (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ p.1) (logisticWeightMat Φ)
    have hF : ContinuousOn (fun p (i : Fin N) (k : Fin N) ↦ F p i k) (Set.Ici 0 ×ˢ Set.univ) := by
      rw [continuousOn_pi]
      intro i
      rw [continuousOn_pi]
      intro k
      exact (hR_emp i k).continuousOn.sub
        ((continuousOn_measureExpMat_logisticWeightMat_meanField Φ d m_prior P_prior m₀ hP₀ i k
          ).comp continuous_fst.continuousOn (fun _ hp ↦ hp.1))
    have hmat : Continuous (matOpNorm : Mat N → ℝ) :=
      continuous_matOpNorm_comp id fun i k ↦ (continuous_apply k).comp (continuous_apply i)
    exact hmat.comp_continuousOn hF
  exact ((hP_sub.continuousOn.add hmean.continuousOn).add
    (hy_emp.continuousOn.sub hy_mf).norm).add hR_sub

/-- Uniform $L^p(\Omega)$ moment bound `‖errFieldQuarter s‖_p ≤ C * J^(-1/4)` for `1 ≤ p` and
`s ∈ [0, T]`. -/
theorem errFieldQuarter_moment_bound {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ}
    (hP₀ : P₀.PosSemidef) (p : ℝ) (hp : 1 ≤ p) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      MemLp (errFieldQuarter (J := J) Φ d m_prior P_prior m₀ P₀ s)
        (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) ∧
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
          (errFieldQuarter (J := J) Φ d m_prior P_prior m₀ P₀ s) ≤
        C * (J : ℝ) ^ (-1 / 4 : ℝ) := by
  have hT' : 0 ≤ max T 0 := le_max_right T 0
  obtain ⟨C₁, hC₁, h1⟩ := estimator_trace_sqrt_convergence Φ d m_prior hPprior m₀ hP₀ p hp (max T 0)
  obtain ⟨C₂, hC₂, h2⟩ := estimator_mean_convergence Φ d m_prior hPprior m₀ hP₀ p hp (max T 0)
  obtain ⟨C₃, hC₃, h3⟩ :=
    estimator_cov_matFrobNorm_convergence Φ d m_prior hPprior m₀ hP₀ p hp (max T 0)
  refine ⟨C₁ + C₁ + C₂ + C₃, by positivity, fun J hJ s hs ↦ ?_⟩
  let ℙJ := piGauss m₀ P₀ J
  have hs' : s ∈ Set.Icc 0 (max T 0) := ⟨hs.1, hs.2.trans (le_max_left T 0)⟩
  have h0' : (0 : ℝ) ∈ Set.Icc 0 (max T 0) := ⟨le_rfl, hT'⟩
  have hm1 : MemLp (fun ω : Fin J → Vec D ↦
      |Real.sqrt (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))).trace -
        Real.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).trace|) (ENNReal.ofReal p) ℙJ :=
    (memLp_sqrt_trace_empCov_sub (J := J) Φ d m_prior hPprior m₀ hP₀ p hs.1).norm
  have hm2 : MemLp (fun ω : Fin J → Vec D ↦
      |Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace|) (ENNReal.ofReal p) ℙJ := by
    have h := (memLp_sqrt_trace_empCov_sub (J := J) Φ d m_prior hPprior m₀ hP₀ p le_rfl).norm
    simpa only [aldiMeanFieldFlow_zero, meanFieldCov_zero, Real.norm_eq_abs] using h
  have hm3 : MemLp (fun ω : Fin J → Vec D ↦
      ‖empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
        meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖) (ENNReal.ofReal p) ℙJ :=
    memLp_norm_empMean_sub_meanFieldMean (J := J) Φ d m_prior hPprior m₀ hP₀ p hs.1
  have hm4 : MemLp (fun ω : Fin J → Vec D ↦ matFrobNorm (empCov ω - P₀)) (ENNReal.ofReal p) ℙJ := by
    have h := memLp_matFrobNorm_empCov_sub (J := J) Φ d m_prior hPprior m₀ hP₀ p le_rfl
    simpa only [aldiMeanFieldFlow_zero, meanFieldCov_zero] using h
  refine ⟨((hm1.add hm2).add hm3).add hm4, ?_⟩
  have hJpow : (J : ℝ) ^ (-1 / 2 : ℝ) ≤ (J : ℝ) ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hJ) (by norm_num)
  have hb1 : rvLpNorm ℙJ p (fun ω : Fin J → Vec D ↦
      |Real.sqrt (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))).trace -
        Real.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).trace|) ≤
      C₁ * (J : ℝ) ^ (-1 / 4 : ℝ) := by
    have := h1 J hJ s hs'
    rwa [show rvLpNorm ℙJ p (fun ω ↦ |Real.sqrt (empCov (fun j ↦
        aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))).trace -
        Real.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).trace|) =
      rvLpNorm ℙJ p (fun ω ↦ Real.sqrt (empCov (fun j ↦
        aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))).trace -
        Real.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).trace) by simp [rvLpNorm_def]]
  have hb2 : rvLpNorm ℙJ p (fun ω : Fin J → Vec D ↦
      |Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace|) ≤ C₁ * (J : ℝ) ^ (-1 / 4 : ℝ) := by
    have := h1 J hJ 0 h0'
    simp only [aldiMeanFieldFlow_zero, meanFieldCov_zero] at this
    rwa [show rvLpNorm ℙJ p (fun ω ↦ |Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace|) =
      rvLpNorm ℙJ p (fun ω ↦ Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace) by
      simp [rvLpNorm_def]]
  have hb3 : rvLpNorm ℙJ p (fun ω : Fin J → Vec D ↦
      ‖empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
        meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖) ≤ C₂ * (J : ℝ) ^ (-1 / 4 : ℝ) :=
    (h2 J hJ s hs').trans (mul_le_mul_of_nonneg_left hJpow hC₂)
  have hb4 : rvLpNorm ℙJ p (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
      matFrobNorm (empCov ω - P₀)) ≤ C₃ * (J : ℝ) ^ (-1 / 4 : ℝ) := by
    have := h3 J hJ 0 h0'
    simp only [aldiMeanFieldFlow_zero, meanFieldCov_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hJpow hC₃)
  have h12 : rvLpNorm ℙJ p (fun ω ↦
      |Real.sqrt (empCov (fun j ↦
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))).trace -
          Real.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).trace| +
        |Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace|) ≤
      C₁ * (J : ℝ) ^ (-1 / 4 : ℝ) + C₁ * (J : ℝ) ^ (-1 / 4 : ℝ) :=
    (rvLpNorm_add_le hp hm1 hm2).trans (add_le_add hb1 hb2)
  have h123 : rvLpNorm ℙJ p (fun ω ↦
      (|Real.sqrt (empCov (fun j ↦
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))).trace -
          Real.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).trace| +
        |Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace|) +
        ‖empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
          meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖) ≤
      (C₁ * (J : ℝ) ^ (-1 / 4 : ℝ) + C₁ * (J : ℝ) ^ (-1 / 4 : ℝ)) +
        C₂ * (J : ℝ) ^ (-1 / 4 : ℝ) := by
    have htri := rvLpNorm_add_le hp (hm1.add hm2) hm3
    change rvLpNorm ℙJ p _ ≤ rvLpNorm ℙJ p (fun ω ↦ _ + _) + _ at htri
    exact htri.trans (add_le_add h12 hb3)
  have h1234 : rvLpNorm ℙJ p (errFieldQuarter (J := J) Φ d m_prior P_prior m₀ P₀ s) ≤
      ((C₁ * (J : ℝ) ^ (-1 / 4 : ℝ) + C₁ * (J : ℝ) ^ (-1 / 4 : ℝ)) +
        C₂ * (J : ℝ) ^ (-1 / 4 : ℝ)) + C₃ * (J : ℝ) ^ (-1 / 4 : ℝ) := by
    have htri := rvLpNorm_add_le hp ((hm1.add hm2).add hm3) hm4
    change rvLpNorm ℙJ p (errFieldQuarter (J := J) Φ d m_prior P_prior m₀ P₀ s) ≤
      rvLpNorm ℙJ p (fun ω ↦ (_ + _) + _) + _ at htri
    exact htri.trans (add_le_add h123 hb4)
  exact h1234.trans_eq (by ring)

/-- Uniform $L^p(\Omega)$ moment bound `‖errFieldHalf s‖_p ≤ C * J^(-1/2)` for `1 ≤ p` and
`s ∈ [0, T]`. -/
theorem errFieldHalf_moment_bound {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ}
    (hP₀ : P₀.PosSemidef) (p : ℝ) (hp : 1 ≤ p) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      MemLp (errFieldHalf (J := J) Φ d m_prior P_prior m₀ P₀ s)
        (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) ∧
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
          (errFieldHalf (J := J) Φ d m_prior P_prior m₀ P₀ s) ≤
        C * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, h1⟩ := estimator_cov_matOpNorm_convergence Φ d m_prior hPprior m₀ hP₀ p hp T
  obtain ⟨C₂, hC₂, h2⟩ := estimator_mean_convergence Φ d m_prior hPprior m₀ hP₀ p hp T
  obtain ⟨C₃, hC₃, h3⟩ := estimator_prob_convergence Φ d m_prior hPprior m₀ hP₀ p hp
  obtain ⟨C₄, hC₄, h4⟩ := estimator_weightMat_convergence Φ d m_prior hPprior m₀ hP₀ p hp
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun J hJ s hs ↦ ?_⟩
  let ℙJ := piGauss m₀ P₀ J
  have hm1 := memLp_matOpNorm_empCov_sub (J := J) Φ d m_prior hPprior m₀ hP₀ p hs.1
  have hm2 := memLp_norm_empMean_sub_meanFieldMean (J := J) Φ d m_prior hPprior m₀ hP₀ p hs.1
  have hm3 := memLp_norm_measureExp_logisticProb_sub (J := J) Φ d m_prior P_prior m₀ P₀ p s
  have hm4 :=
    memLp_matOpNorm_measureExpMat_logisticWeightMat_sub (J := J) Φ d m_prior P_prior m₀ P₀ p s
  refine ⟨((hm1.add hm2).add hm3).add hm4, ?_⟩
  have hb1 := h1 J hJ s hs
  have hb2 := h2 J hJ s hs
  have hb3 := h3 J hJ s hs.1
  have hb4 := h4 J hJ s hs.1
  have h12 : rvLpNorm ℙJ p (fun ω ↦
      matOpNorm (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
        meanFieldCov Φ d m_prior P_prior m₀ P₀ s) +
      ‖empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
        meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖) ≤
      C₁ * (J : ℝ) ^ (-1 / 2 : ℝ) + C₂ * (J : ℝ) ^ (-1 / 2 : ℝ) :=
    (rvLpNorm_add_le hp hm1 hm2).trans (add_le_add hb1 hb2)
  have h123 : rvLpNorm ℙJ p (fun ω ↦
      (matOpNorm (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
        meanFieldCov Φ d m_prior P_prior m₀ P₀ s) +
      ‖empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
        meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖) +
      ‖measureExp (empMeasure (fun j ↦
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))) (logisticProb Φ) -
        measureExp (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) (logisticProb Φ)‖) ≤
      (C₁ * (J : ℝ) ^ (-1 / 2 : ℝ) + C₂ * (J : ℝ) ^ (-1 / 2 : ℝ)) +
        C₃ * (J : ℝ) ^ (-1 / 2 : ℝ) := by
    have htri := rvLpNorm_add_le hp (hm1.add hm2) hm3
    change rvLpNorm ℙJ p _ ≤ rvLpNorm ℙJ p (fun ω ↦ _ + _) + _ at htri
    exact htri.trans (add_le_add h12 hb3)
  have h1234 : rvLpNorm ℙJ p (errFieldHalf (J := J) Φ d m_prior P_prior m₀ P₀ s) ≤
      ((C₁ * (J : ℝ) ^ (-1 / 2 : ℝ) + C₂ * (J : ℝ) ^ (-1 / 2 : ℝ)) +
        C₃ * (J : ℝ) ^ (-1 / 2 : ℝ)) + C₄ * (J : ℝ) ^ (-1 / 2 : ℝ) := by
    have htri := rvLpNorm_add_le hp ((hm1.add hm2).add hm3) hm4
    change rvLpNorm ℙJ p (errFieldHalf (J := J) Φ d m_prior P_prior m₀ P₀ s) ≤
      rvLpNorm ℙJ p (fun ω ↦ (_ + _) + _) + _ at htri
    exact htri.trans (add_le_add h123 hb4)
  exact h1234.trans_eq (by ring)

end ContinuityAndErrors

/-! ### 2. Pointwise ODE Difference Bound (`journal.tex:1660–1758`) -/

section PointwiseODEBound

section MatrixNormTriangle
open scoped Matrix.Norms.Frobenius

private lemma matFrobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    matFrobNorm (A + B) ≤ matFrobNorm A + matFrobNorm B := by
  simpa only [matFrobNorm_def] using norm_add_le A B
end MatrixNormTriangle

private lemma matOpNorm_sum_le {ι m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix m n ℝ) :
    matOpNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, matOpNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matOpNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma avg_mul_le_sqrt_avg_sq_mul {J : ℕ} (hJ : 0 < J) {a b : Fin J → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    (1 / (J : ℝ)) * ∑ j : Fin J, a j * b j ≤
      Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, a j ^ 2) *
        Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, b j ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have h1 : ((1 / (J : ℝ)) * ∑ j : Fin J, a j * b j) ^ 2 ≤
      ((1 / (J : ℝ)) * ∑ j : Fin J, a j ^ 2) * ((1 / (J : ℝ)) * ∑ j : Fin J, b j ^ 2) := by
    have hinv : (0 : ℝ) ≤ (1 / (J : ℝ)) ^ 2 := by positivity
    calc
      ((1 / (J : ℝ)) * ∑ j : Fin J, a j * b j) ^ 2
          = (1 / (J : ℝ)) ^ 2 * (∑ j : Fin J, a j * b j) ^ 2 := by ring
      _ ≤ (1 / (J : ℝ)) ^ 2 * ((∑ j : Fin J, a j ^ 2) * (∑ j : Fin J, b j ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hinv
      _ = ((1 / (J : ℝ)) * ∑ j : Fin J, a j ^ 2) * ((1 / (J : ℝ)) * ∑ j : Fin J, b j ^ 2) := by
          ring
  have hLHS : 0 ≤ (1 / (J : ℝ)) * ∑ j : Fin J, a j * b j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (hb j))
  rw [← Real.sqrt_sq hLHS, ← Real.sqrt_mul (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  exact Real.sqrt_le_sqrt h1

private lemma avg_le_sqrt_avg_sq {J : ℕ} (hJ : 0 < J) {a : Fin J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    (1 / (J : ℝ)) * ∑ j : Fin J, a j ≤ Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, a j ^ 2) := by
  have h := avg_mul_le_sqrt_avg_sq_mul hJ ha (b := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  have h1 : (1 / (J : ℝ)) * ∑ _j : Fin J, (1 : ℝ) ^ 2 = 1 := by
    simp [Finset.sum_const, Fintype.card_fin, Nat.cast_ne_zero.mpr hJ.ne']
  simpa only [mul_one, h1, Real.sqrt_one] using h

variable {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D)) {P_prior : Matrix (Fin D) (Fin D) ℝ}
  (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ}
  (hP₀ : P₀.PosSemidef)

/-- Explicit deterministic constants `(C₀, C₁, C₂)` for the pointwise differential inequality
`d/ds (Δ_s^2) ≤ 2 Δ_s (C₀ Δ_s + C₁ (Z₁ + Z₁^2) Δ_s + C₂ Z₂ (1 + Z₁ + Z₁^2))`. -/
def mflDiffConsts (P_prior : Matrix (Fin D) (Fin D) ℝ) (m₀ : EuclideanSpace ℝ (Fin D))
    (P₀ : Matrix (Fin D) (Fin D) ℝ) (T : ℝ) : ℝ × ℝ × ℝ :=
  let aΦ := matOpNorm Φ
  let fΦ := matFrobNorm Φ
  let aPinv := matOpNorm P_prior⁻¹
  let T' := max T 0
  let eT := Real.exp T'
  let ce := Real.sqrt eT + 1
  let Bm := meanFieldMeanBound Φ d m_prior P_prior m₀ P₀ T'
  let Btr := Real.sqrt ((D : ℝ) * (eT * matFrobNorm P₀))
  let BP0 := eT * matFrobNorm P₀
  let Ku1 := (1 / 4 : ℝ) * aΦ ^ 2 + aPinv
  let Ku0 := 2 * aΦ * (Real.sqrt N + ‖d‖) + 2 * aPinv * (Bm + ‖m_prior‖)
  let αΔ0 := (1 / 4 : ℝ) * aΦ ^ 2 * fΦ * Btr + 2 * Ku1 + (1 / 2 : ℝ) * aΦ * fΦ
  let αΔ1 := (1 / 4 : ℝ) * aΦ ^ 2 * fΦ
  let β0 := aΦ ^ 2 * Btr + Ku1 + 2 * aΦ
  let β1 := aΦ ^ 2
  let C0 := (1 / 2 : ℝ) * ce * (Ku1 * Btr ^ 2 + Ku0 * Btr) + (1 / 2 : ℝ) * BP0 * αΔ0 + 1
  let a1 := (1 / 2 : ℝ) * ce * (2 * Ku1 * Btr + Ku0) + (1 / 2 : ℝ) * (BP0 * αΔ1 + eT * αΔ0)
  let a2 := (1 / 2 : ℝ) * ce * Ku1 + (1 / 2 : ℝ) * eT * αΔ1
  let b0 := (1 / 2 : ℝ) * (Ku1 * Btr + Ku0) + (1 / 2 : ℝ) * BP0 * β0 + 1 / 2
  let b1 := (1 / 2 : ℝ) * Ku1 + (1 / 2 : ℝ) * (BP0 * β1 + eT * β0)
  let b2 := (1 / 2 : ℝ) * eT * β1
  (C0, max a1 a2, max b0 (max b1 b2))

theorem mflDiffConsts_def (P_prior : Matrix (Fin D) (Fin D) ℝ) (m₀ : EuclideanSpace ℝ (Fin D))
    (P₀ : Matrix (Fin D) (Fin D) ℝ) (T : ℝ) :
    mflDiffConsts Φ d m_prior P_prior m₀ P₀ T =
      let aΦ := matOpNorm Φ
      let fΦ := matFrobNorm Φ
      let aPinv := matOpNorm P_prior⁻¹
      let T' := max T 0
      let eT := Real.exp T'
      let ce := Real.sqrt eT + 1
      let Bm := meanFieldMeanBound Φ d m_prior P_prior m₀ P₀ T'
      let Btr := Real.sqrt ((D : ℝ) * (eT * matFrobNorm P₀))
      let BP0 := eT * matFrobNorm P₀
      let Ku1 := (1 / 4 : ℝ) * aΦ ^ 2 + aPinv
      let Ku0 := 2 * aΦ * (Real.sqrt N + ‖d‖) + 2 * aPinv * (Bm + ‖m_prior‖)
      let αΔ0 := (1 / 4 : ℝ) * aΦ ^ 2 * fΦ * Btr + 2 * Ku1 + (1 / 2 : ℝ) * aΦ * fΦ
      let αΔ1 := (1 / 4 : ℝ) * aΦ ^ 2 * fΦ
      let β0 := aΦ ^ 2 * Btr + Ku1 + 2 * aΦ
      let β1 := aΦ ^ 2
      let C0 := (1 / 2 : ℝ) * ce * (Ku1 * Btr ^ 2 + Ku0 * Btr) + (1 / 2 : ℝ) * BP0 * αΔ0 + 1
      let a1 := (1 / 2 : ℝ) * ce * (2 * Ku1 * Btr + Ku0) + (1 / 2 : ℝ) * (BP0 * αΔ1 + eT * αΔ0)
      let a2 := (1 / 2 : ℝ) * ce * Ku1 + (1 / 2 : ℝ) * eT * αΔ1
      let b0 := (1 / 2 : ℝ) * (Ku1 * Btr + Ku0) + (1 / 2 : ℝ) * BP0 * β0 + 1 / 2
      let b1 := (1 / 2 : ℝ) * Ku1 + (1 / 2 : ℝ) * (BP0 * β1 + eT * β0)
      let b2 := (1 / 2 : ℝ) * eT * β1
      (C0, max a1 a2, max b0 (max b1 b2)) := (rfl)

include hPprior hP₀ in
/-- Nonnegativity of all three components of `mflDiffConsts`. -/
theorem mflDiffConsts_nonneg (T : ℝ) :
    let c := mflDiffConsts Φ d m_prior P_prior m₀ P₀ T
    0 ≤ c.1 ∧ 0 ≤ c.2.1 ∧ 0 ≤ c.2.2 := by
  dsimp only [mflDiffConsts]
  have hBm : 0 ≤ meanFieldMeanBound Φ d m_prior P_prior m₀ P₀ (max T 0) :=
    (norm_nonneg _).trans
      (norm_meanFieldMean_le Φ d m_prior hPprior m₀ hP₀ ⟨le_rfl, le_max_right T 0⟩)
  have h1 : 0 ≤ matOpNorm Φ := matOpNorm_nonneg _
  have h2 : 0 ≤ matFrobNorm Φ := matFrobNorm_nonneg _
  have h3 : 0 ≤ matOpNorm P_prior⁻¹ := matOpNorm_nonneg _
  have h4 : 0 ≤ matFrobNorm P₀ := matFrobNorm_nonneg _
  have h5 : 0 ≤ Real.exp (max T 0) := (Real.exp_pos _).le
  refine ⟨by positivity, le_trans (by positivity) (le_max_left _ _),
    le_trans (by positivity) (le_max_left _ _)⟩

private lemma empMeasure_logisticProb_sub_le {J : ℕ} (hJ : 0 < J) (θ η : Fin J → Vec D) :
    ‖measureExp (empMeasure η) (logisticProb Φ) - measureExp (empMeasure θ) (logisticProb Φ)‖ ≤
      (1 / 4 : ℝ) * matFrobNorm Φ *
        Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η j - θ j‖ ^ 2) := by
  have hF : 0 ≤ matFrobNorm Φ := matFrobNorm_nonneg _
  rw [measureExp_empMeasure, measureExp_empMeasure, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    (J : ℝ)⁻¹ * ‖∑ j : Fin J, (logisticProb Φ (η j) - logisticProb Φ (θ j))‖
        ≤ (J : ℝ)⁻¹ * ∑ j : Fin J, ‖logisticProb Φ (η j) - logisticProb Φ (θ j)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (J : ℝ)⁻¹ * ∑ j : Fin J, ((1 / 4 : ℝ) * matFrobNorm Φ * ‖η j - θ j‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ norm_logisticProb_sub_le Φ _ _)
        (by positivity)
    _ = (1 / 4 : ℝ) * matFrobNorm Φ * ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η j - θ j‖) := by
      rw [← Finset.mul_sum, one_div]; ring
    _ ≤ (1 / 4 : ℝ) * matFrobNorm Φ *
          Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η j - θ j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (avg_le_sqrt_avg_sq hJ fun j ↦ norm_nonneg _)
        (mul_nonneg (by norm_num) hF)

private lemma empMeasure_logisticWeightMat_sub_le {J : ℕ} (hJ : 0 < J) (θ η : Fin J → Vec D) :
    matOpNorm (measureExpMat (empMeasure η) (logisticWeightMat Φ) -
        measureExpMat (empMeasure θ) (logisticWeightMat Φ)) ≤
      (1 / 4 : ℝ) * matFrobNorm Φ *
        Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η j - θ j‖ ^ 2) := by
  have hF : 0 ≤ matFrobNorm Φ := matFrobNorm_nonneg _
  rw [measureExpMat_empMeasure, measureExpMat_empMeasure, ← smul_sub, ← Finset.sum_sub_distrib,
    matOpNorm_smul, abs_of_nonneg (by positivity)]
  have hsum_norm :
      matOpNorm (∑ j : Fin J, (logisticWeightMat Φ (η j) - logisticWeightMat Φ (θ j))) ≤
        ∑ j : Fin J, matOpNorm (logisticWeightMat Φ (η j) - logisticWeightMat Φ (θ j)) :=
    matOpNorm_sum_le Finset.univ _
  calc
    (J : ℝ)⁻¹ *
        matOpNorm (∑ j : Fin J, (logisticWeightMat Φ (η j) - logisticWeightMat Φ (θ j)))
        ≤ (J : ℝ)⁻¹ *
            ∑ j : Fin J, matOpNorm (logisticWeightMat Φ (η j) - logisticWeightMat Φ (θ j)) :=
      mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ ≤ (J : ℝ)⁻¹ * ∑ j : Fin J, ((1 / 4 : ℝ) * matFrobNorm Φ * ‖η j - θ j‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
        matOpNorm_logisticWeightMat_sub_le Φ _ _) (by positivity)
    _ = (1 / 4 : ℝ) * matFrobNorm Φ * ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η j - θ j‖) := by
      rw [← Finset.mul_sum, one_div]; ring
    _ ≤ (1 / 4 : ℝ) * matFrobNorm Φ *
          Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η j - θ j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (avg_le_sqrt_avg_sq hJ fun j ↦ norm_nonneg _)
        (mul_nonneg (by norm_num) hF)

private lemma empMean_sub_le_rms {J : ℕ} (hJ : 0 < J) (θ η : Fin J → Vec D) :
    ‖empMean η - empMean θ‖ ≤ Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η j - θ j‖ ^ 2) := by
  rw [empMean_eq_smul_sum, empMean_eq_smul_sum, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    (J : ℝ)⁻¹ * ‖∑ j : Fin J, (η j - θ j)‖
        ≤ (1 / (J : ℝ)) * ∑ j : Fin J, ‖η j - θ j‖ := by
      rw [one_div]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η j - θ j‖ ^ 2) :=
      avg_le_sqrt_avg_sq hJ fun _ ↦ norm_nonneg _

include hPprior hP₀ in
private lemma norm_delta_rhs_le {J : ℕ} (hJ : 0 < J) {T : ℝ} (hT : 0 ≤ T)
    (ω : Fin J → Vec D) {s : ℝ} (hs : s ∈ Set.Ioo 0 T) (j : Fin J) :
    let θ_s := aldiFlow Φ d m_prior P_prior s ω
    let η_s := fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)
    let δ' := aldiMeanFieldParticleRHS Φ d m_prior P_prior
      (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
      (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) (η_s j) -
      aldiParticleRHS Φ d m_prior P_prior θ_s j
    let m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s
    let P_s := meanFieldCov Φ d m_prior P_prior m₀ P₀ s
    let μ_s := meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s
    let R_mf := measureExpMat μ_s (logisticWeightMat Φ)
    let y_mf := measureExp μ_s (logisticProb Φ)
    let m_θ := empMean θ_s
    let P_θ := empCov θ_s
    let R_θ := measureExpMat (empMeasure θ_s) (logisticWeightMat Φ)
    let y_θ := measureExp (empMeasure θ_s) (logisticProb Φ)
    let aΦ := matOpNorm Φ
    let aPinv := matOpNorm P_prior⁻¹
    let Bm := meanFieldMeanBound Φ d m_prior P_prior m₀ P₀ (max T 0)
    let Ku1 := (1 / 4 : ℝ) * aΦ ^ 2 + aPinv
    let Ku0 := 2 * aΦ * (Real.sqrt N + ‖d‖) + 2 * aPinv * (Bm + ‖m_prior‖)
    ‖δ'‖ ≤ (1 / 2 : ℝ) * matOpNorm (P_s - P_θ) * (Ku1 * ‖η_s j - m_s‖ + Ku0) +
      (1 / 2 : ℝ) * matOpNorm P_θ * (aΦ ^ 2 * matOpNorm (R_mf - R_θ) * ‖η_s j - m_s‖ +
        Ku1 * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) + 2 * aΦ * ‖y_mf - y_θ‖) +
      (1 / 2 : ℝ) * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) := by
  intro θ_s η_s δ' m_s P_s μ_s R_mf y_mf m_θ P_θ R_θ y_θ aΦ aPinv Bm Ku1 Ku0
  have hs_max : s ∈ Set.Icc 0 (max T 0) := by
    rw [max_eq_left hT]; exact Ioo_subset_Icc_self hs
  have hPs : P_s.PosSemidef := posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀ s
  let u_mf : Vec D := Φ.toEuclideanLin (R_mf.toEuclideanLin (Φᵀ.toEuclideanLin (η_s j - m_s)) +
    (2 : ℝ) • (y_mf - d)) + P_prior⁻¹.toEuclideanLin (η_s j + m_s - (2 : ℝ) • m_prior)
  let u_θ : Vec D := Φ.toEuclideanLin (R_θ.toEuclideanLin (Φᵀ.toEuclideanLin (θ_s j - m_θ)) +
    (2 : ℝ) • (y_θ - d)) + P_prior⁻¹.toEuclideanLin (θ_s j + m_θ - (2 : ℝ) • m_prior)
  have hblock : δ' = -(1 / 2 : ℝ) • (P_s - P_θ).toEuclideanLin u_mf +
      -(1 / 2 : ℝ) • P_θ.toEuclideanLin (u_mf - u_θ) +
      (1 / 2 : ℝ) • ((η_s j - θ_s j) - (m_s - m_θ)) := by
    dsimp only [δ']
    rw [aldiMeanFieldParticleRHS_eq Φ d m_prior P_prior m_s hPs (η_s j),
      aldiParticleRHS_eq hJ Φ d m_prior P_prior θ_s j]
    simp only [← meanFieldMeasure_def, map_sub, LinearMap.sub_apply, smul_sub,
      neg_smul, μ_s, m_s, P_s, R_mf, y_mf, m_θ, P_θ, R_θ, y_θ, u_mf, u_θ]
    abel
  have hdiff_u : u_mf - u_θ =
      Φ.toEuclideanLin ((R_mf - R_θ).toEuclideanLin (Φᵀ.toEuclideanLin (η_s j - m_s)) +
        R_θ.toEuclideanLin (Φᵀ.toEuclideanLin ((η_s j - θ_s j) - (m_s - m_θ))) +
        (2 : ℝ) • (y_mf - y_θ)) +
      P_prior⁻¹.toEuclideanLin ((η_s j - θ_s j) + (m_s - m_θ)) := by
    have h1 : (η_s j - m_s) - (θ_s j - m_θ) = (η_s j - θ_s j) - (m_s - m_θ) := by abel
    have h2 : (η_s j + m_s - (2 : ℝ) • m_prior) - (θ_s j + m_θ - (2 : ℝ) • m_prior) =
        (η_s j - θ_s j) + (m_s - m_θ) := by abel
    have h3 : (y_mf - d) - (y_θ - d) = y_mf - y_θ := by abel
    dsimp only [u_mf, u_θ]
    rw [add_sub_add_comm, ← map_sub, ← map_sub, h2, add_sub_add_comm, ← smul_sub, h3]
    congr 2
    have h4 : R_mf.toEuclideanLin (Φᵀ.toEuclideanLin (η_s j - m_s)) -
        R_θ.toEuclideanLin (Φᵀ.toEuclideanLin (θ_s j - m_θ)) =
        (R_mf - R_θ).toEuclideanLin (Φᵀ.toEuclideanLin (η_s j - m_s)) +
        R_θ.toEuclideanLin (Φᵀ.toEuclideanLin ((η_s j - m_s) - (θ_s j - m_θ))) := by
      simp only [map_sub, LinearMap.sub_apply]; abel
    rw [h4, h1]
  have hy_mf_le : ‖y_mf‖ ≤ Real.sqrt N := by
    have hprob : IsProbabilityMeasure μ_s := by
      rw [show μ_s = multivariateGaussian m_s P_s from meanFieldMeasure_def _ _ _ _ _ _ _]
      infer_instance
    rw [show y_mf = ∫ x, logisticProb Φ x ∂μ_s from measureExp_def _ _]
    exact (norm_integral_le_of_norm_le_const (.of_forall (norm_logisticProb_le Φ))).trans_eq
      (by simp)
  have hR_mf_le : matOpNorm R_mf ≤ 1 / 4 := matOpNorm_measureExpMat_logisticWeightMat_le Φ μ_s
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  have : IsProbabilityMeasure (empMeasure θ_s) := by rw [empMeasure_def]; infer_instance
  have hR_θ_le : matOpNorm R_θ ≤ 1 / 4 :=
    matOpNorm_measureExpMat_logisticWeightMat_le Φ (empMeasure θ_s)
  have hm_le : ‖m_s‖ ≤ Bm := norm_meanFieldMean_le Φ d m_prior hPprior m₀ hP₀ hs_max
  have hprior_vec : ‖η_s j + m_s - (2 : ℝ) • m_prior‖ ≤
      ‖η_s j - m_s‖ + 2 * (Bm + ‖m_prior‖) := by
    have heq : η_s j + m_s - (2 : ℝ) • m_prior = (η_s j - m_s) + (2 : ℝ) • (m_s - m_prior) := by
      rw [two_smul, two_smul]; abel
    rw [heq]
    have hns := norm_sub_le m_s m_prior
    calc
      ‖(η_s j - m_s) + (2 : ℝ) • (m_s - m_prior)‖
          ≤ ‖η_s j - m_s‖ + ‖(2 : ℝ) • (m_s - m_prior)‖ := norm_add_le _ _
      _ = ‖η_s j - m_s‖ + 2 * ‖m_s - m_prior‖ := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      _ ≤ ‖η_s j - m_s‖ + 2 * (‖m_s‖ + ‖m_prior‖) := by linarith only [hns]
      _ ≤ ‖η_s j - m_s‖ + 2 * (Bm + ‖m_prior‖) := by linarith only [hm_le]
  have hu_mf_le : ‖u_mf‖ ≤ Ku1 * ‖η_s j - m_s‖ + Ku0 := by
    have hA : ‖R_mf.toEuclideanLin (Φᵀ.toEuclideanLin (η_s j - m_s))‖ ≤
        (1 / 4 : ℝ) * aΦ * ‖η_s j - m_s‖ := by
      calc
        ‖R_mf.toEuclideanLin (Φᵀ.toEuclideanLin (η_s j - m_s))‖
            ≤ matOpNorm R_mf * ‖Φᵀ.toEuclideanLin (η_s j - m_s)‖ := norm_toEuclideanLin_le _ _
        _ ≤ (1 / 4 : ℝ) * (matOpNorm Φᵀ * ‖η_s j - m_s‖) :=
          mul_le_mul hR_mf_le (norm_toEuclideanLin_le _ _) (norm_nonneg _) (by positivity)
        _ = (1 / 4 : ℝ) * aΦ * ‖η_s j - m_s‖ := by rw [matOpNorm_transpose]; ring
    have hB : ‖(2 : ℝ) • (y_mf - d)‖ ≤ 2 * (Real.sqrt N + ‖d‖) := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      have hns := norm_sub_le y_mf d
      linarith only [hy_mf_le, hns]
    have hC : ‖Φ.toEuclideanLin (R_mf.toEuclideanLin (Φᵀ.toEuclideanLin (η_s j - m_s)) +
          (2 : ℝ) • (y_mf - d))‖ ≤
        aΦ * ((1 / 4 : ℝ) * aΦ * ‖η_s j - m_s‖ + 2 * (Real.sqrt N + ‖d‖)) :=
      (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add hA hB)) (matOpNorm_nonneg Φ))
    have hD : ‖P_prior⁻¹.toEuclideanLin (η_s j + m_s - (2 : ℝ) • m_prior)‖ ≤
        aPinv * (‖η_s j - m_s‖ + 2 * (Bm + ‖m_prior‖)) :=
      (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_left hprior_vec (matOpNorm_nonneg _))
    have hsum := (norm_add_le _ _).trans (add_le_add hC hD)
    change ‖u_mf‖ ≤ _ at hsum
    dsimp only [Ku1, Ku0]
    linarith only [hsum]
  have hu_diff_le : ‖u_mf - u_θ‖ ≤ aΦ ^ 2 * matOpNorm (R_mf - R_θ) * ‖η_s j - m_s‖ +
      Ku1 * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) + 2 * aΦ * ‖y_mf - y_θ‖ := by
    rw [hdiff_u]
    have h1 : ‖(R_mf - R_θ).toEuclideanLin (Φᵀ.toEuclideanLin (η_s j - m_s))‖ ≤
        matOpNorm (R_mf - R_θ) * aΦ * ‖η_s j - m_s‖ := by
      calc
        ‖(R_mf - R_θ).toEuclideanLin (Φᵀ.toEuclideanLin (η_s j - m_s))‖
            ≤ matOpNorm (R_mf - R_θ) * ‖Φᵀ.toEuclideanLin (η_s j - m_s)‖ :=
          norm_toEuclideanLin_le _ _
        _ ≤ matOpNorm (R_mf - R_θ) * (matOpNorm Φᵀ * ‖η_s j - m_s‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (matOpNorm_nonneg _)
        _ = matOpNorm (R_mf - R_θ) * aΦ * ‖η_s j - m_s‖ := by rw [matOpNorm_transpose]; ring
    have h2 : ‖R_θ.toEuclideanLin (Φᵀ.toEuclideanLin ((η_s j - θ_s j) - (m_s - m_θ)))‖ ≤
        (1 / 4 : ℝ) * aΦ * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) := by
      calc
        ‖R_θ.toEuclideanLin (Φᵀ.toEuclideanLin ((η_s j - θ_s j) - (m_s - m_θ)))‖
            ≤ matOpNorm R_θ * ‖Φᵀ.toEuclideanLin ((η_s j - θ_s j) - (m_s - m_θ))‖ :=
          norm_toEuclideanLin_le _ _
        _ ≤ (1 / 4 : ℝ) * (matOpNorm Φᵀ * ‖(η_s j - θ_s j) - (m_s - m_θ)‖) :=
          mul_le_mul hR_θ_le (norm_toEuclideanLin_le _ _) (norm_nonneg _) (by positivity)
        _ ≤ (1 / 4 : ℝ) * (aΦ * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖)) := by
          rw [matOpNorm_transpose]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (matOpNorm_nonneg _)) (by positivity)
        _ = (1 / 4 : ℝ) * aΦ * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) := by ring
    have h3 : ‖(2 : ℝ) • (y_mf - y_θ)‖ = 2 * ‖y_mf - y_θ‖ := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    have h4 : ‖Φ.toEuclideanLin ((R_mf - R_θ).toEuclideanLin (Φᵀ.toEuclideanLin (η_s j - m_s)) +
          R_θ.toEuclideanLin (Φᵀ.toEuclideanLin ((η_s j - θ_s j) - (m_s - m_θ))) +
          (2 : ℝ) • (y_mf - y_θ))‖ ≤
        aΦ * (matOpNorm (R_mf - R_θ) * aΦ * ‖η_s j - m_s‖ +
          (1 / 4 : ℝ) * aΦ * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) + 2 * ‖y_mf - y_θ‖) := by
      have htri : ‖(R_mf - R_θ).toEuclideanLin (Φᵀ.toEuclideanLin (η_s j - m_s)) +
            R_θ.toEuclideanLin (Φᵀ.toEuclideanLin ((η_s j - θ_s j) - (m_s - m_θ))) +
            (2 : ℝ) • (y_mf - y_θ)‖ ≤
          ‖(R_mf - R_θ).toEuclideanLin (Φᵀ.toEuclideanLin (η_s j - m_s))‖ +
            ‖R_θ.toEuclideanLin (Φᵀ.toEuclideanLin ((η_s j - θ_s j) - (m_s - m_θ)))‖ +
            ‖(2 : ℝ) • (y_mf - y_θ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hbd := htri.trans (add_le_add (add_le_add h1 h2) h3.le)
      exact (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_left hbd (matOpNorm_nonneg Φ))
    have h5 : ‖P_prior⁻¹.toEuclideanLin ((η_s j - θ_s j) + (m_s - m_θ))‖ ≤
        aPinv * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) :=
      (norm_toEuclideanLin_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (matOpNorm_nonneg _))
    have hsum := (norm_add_le _ _).trans (add_le_add h4 h5)
    dsimp only [Ku1]; linarith only [hsum]
  rw [hblock]
  have hb1 : ‖-(1 / 2 : ℝ) • (P_s - P_θ).toEuclideanLin u_mf‖ ≤
      (1 / 2 : ℝ) * matOpNorm (P_s - P_θ) * (Ku1 * ‖η_s j - m_s‖ + Ku0) := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    calc
      (1 / 2 : ℝ) * ‖(P_s - P_θ).toEuclideanLin u_mf‖
          ≤ (1 / 2 : ℝ) * (matOpNorm (P_s - P_θ) * ‖u_mf‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (matOpNorm (P_s - P_θ) * (Ku1 * ‖η_s j - m_s‖ + Ku0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_mf_le (matOpNorm_nonneg _))
          (by positivity)
      _ = (1 / 2 : ℝ) * matOpNorm (P_s - P_θ) * (Ku1 * ‖η_s j - m_s‖ + Ku0) := by ring
  have hb2 : ‖-(1 / 2 : ℝ) • P_θ.toEuclideanLin (u_mf - u_θ)‖ ≤
      (1 / 2 : ℝ) * matOpNorm P_θ * (aΦ ^ 2 * matOpNorm (R_mf - R_θ) * ‖η_s j - m_s‖ +
        Ku1 * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) + 2 * aΦ * ‖y_mf - y_θ‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    calc
      (1 / 2 : ℝ) * ‖P_θ.toEuclideanLin (u_mf - u_θ)‖
          ≤ (1 / 2 : ℝ) * (matOpNorm P_θ * ‖u_mf - u_θ‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (matOpNorm P_θ * (aΦ ^ 2 * matOpNorm (R_mf - R_θ) * ‖η_s j - m_s‖ +
            Ku1 * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) + 2 * aΦ * ‖y_mf - y_θ‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_diff_le (matOpNorm_nonneg _))
          (by positivity)
      _ = _ := by ring
  have hb3 : ‖(1 / 2 : ℝ) • ((η_s j - θ_s j) - (m_s - m_θ))‖ ≤
      (1 / 2 : ℝ) * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hb1 hb2) hb3)

include hPprior hP₀ in
/-- **Pointwise four-block ODE difference bound** (`journal.tex:1660–1758`):
`d/ds (Δ_s^2) ≤ 2 Δ_s (C₀ Δ_s + C₁ (Z₁ + Z₁^2) Δ_s + C₂ Z₂ (1 + Z₁ + Z₁^2))` for `s ∈ (0, T)`. -/
theorem pointwise_ode_diff_bound {J : ℕ} (hJ : 0 < J) {T : ℝ} (hT : 0 ≤ T)
    (ω : Fin J → EuclideanSpace ℝ (Fin D)) {s : ℝ} (hs : s ∈ Set.Ioo 0 T) :
    let θ_s := aldiFlow Φ d m_prior P_prior s ω
    let η_s := fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)
    let δ' := fun j ↦
      aldiMeanFieldParticleRHS Φ d m_prior P_prior
        (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
        (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) (η_s j) -
      aldiParticleRHS Φ d m_prior P_prior θ_s j
    let Δ_s := Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η_s j - θ_s j‖ ^ 2)
    let Z₁ := errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω
    let Z₂ := errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω
    let c := mflDiffConsts Φ d m_prior P_prior m₀ P₀ T
    (1 / (J : ℝ)) * ∑ j : Fin J, 2 * ⟪η_s j - θ_s j, δ' j⟫ ≤
      2 * Δ_s * (c.1 * Δ_s + c.2.1 * (Z₁ + Z₁ ^ 2) * Δ_s +
        c.2.2 * Z₂ * (1 + Z₁ + Z₁ ^ 2)) := by
  intro θ_s η_s δ' Δ_s Z₁ Z₂ c
  have hsIcc : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self hs
  have hs_max : s ∈ Set.Icc 0 (max T 0) := by rwa [max_eq_left hT]
  let m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s
  let P_s := meanFieldCov Φ d m_prior P_prior m₀ P₀ s
  let μ_s := meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s
  let R_mf := measureExpMat μ_s (logisticWeightMat Φ)
  let y_mf := measureExp μ_s (logisticProb Φ)
  let m_θ := empMean θ_s
  let P_θ := empCov θ_s
  let R_θ := measureExpMat (empMeasure θ_s) (logisticWeightMat Φ)
  let y_θ := measureExp (empMeasure θ_s) (logisticProb Φ)
  let m_η := empMean η_s
  let P_η := empCov η_s
  let R_η := measureExpMat (empMeasure η_s) (logisticWeightMat Φ)
  let y_η := measureExp (empMeasure η_s) (logisticProb Φ)
  have hPη : P_η.PosSemidef := posSemidef_empCov η_s
  let aΦ := matOpNorm Φ; let fΦ := matFrobNorm Φ; let aPinv := matOpNorm P_prior⁻¹
  let eT := Real.exp (max T 0); let ce := Real.sqrt eT + 1
  let Bm := meanFieldMeanBound Φ d m_prior P_prior m₀ P₀ (max T 0)
  let Btr := Real.sqrt ((D : ℝ) * (eT * matFrobNorm P₀))
  let BP0 := eT * matFrobNorm P₀
  let Ku1 := (1 / 4 : ℝ) * aΦ ^ 2 + aPinv
  let Ku0 := 2 * aΦ * (Real.sqrt N + ‖d‖) + 2 * aPinv * (Bm + ‖m_prior‖)
  -- Step 1: Four-block norm bound on δ' j
  have hδ'_norm : ∀ j : Fin J, ‖δ' j‖ ≤
      (1 / 2 : ℝ) * matOpNorm (P_s - P_θ) * (Ku1 * ‖η_s j - m_s‖ + Ku0) +
      (1 / 2 : ℝ) * matOpNorm P_θ * (aΦ ^ 2 * matOpNorm (R_mf - R_θ) * ‖η_s j - m_s‖ +
        Ku1 * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) + 2 * aΦ * ‖y_mf - y_θ‖) +
      (1 / 2 : ℝ) * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) :=
    fun j ↦ norm_delta_rhs_le Φ d m_prior hPprior m₀ hP₀ hJ hT ω hs j
  -- Step 2: Average over j using Cauchy-Schwarz
  let S_η := Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η_s j - m_s‖ ^ 2)
  have hCS_η : (1 / (J : ℝ)) * ∑ j : Fin J, ‖η_s j - θ_s j‖ * ‖η_s j - m_s‖ ≤ Δ_s * S_η :=
    avg_mul_le_sqrt_avg_sq_mul hJ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hCS_1 : (1 / (J : ℝ)) * ∑ j : Fin J, ‖η_s j - θ_s j‖ ≤ Δ_s :=
    avg_le_sqrt_avg_sq hJ (fun _ ↦ norm_nonneg _)
  have hCS_2 : (1 / (J : ℝ)) * ∑ j : Fin J, ‖η_s j - θ_s j‖ ^ 2 = Δ_s ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  have haΦ0 : 0 ≤ aΦ := matOpNorm_nonneg _
  have haPinv0 : 0 ≤ aPinv := matOpNorm_nonneg _
  have hBm : 0 ≤ Bm :=
    (norm_nonneg m_s).trans (norm_meanFieldMean_le Φ d m_prior hPprior m₀ hP₀ hs_max)
  have havg : (1 / (J : ℝ)) * ∑ j : Fin J, 2 * ⟪η_s j - θ_s j, δ' j⟫ ≤
      2 * Δ_s * ((1 / 2 : ℝ) * matOpNorm (P_s - P_θ) * (Ku1 * S_η + Ku0) +
        (1 / 2 : ℝ) * matOpNorm P_θ * (aΦ ^ 2 * matOpNorm (R_mf - R_θ) * S_η +
          Ku1 * (Δ_s + ‖m_s - m_θ‖) + 2 * aΦ * ‖y_mf - y_θ‖) +
        (1 / 2 : ℝ) * (Δ_s + ‖m_s - m_θ‖)) := by
    let α_η : ℝ := (1 / 2 : ℝ) * matOpNorm (P_s - P_θ) * Ku1 +
      (1 / 2 : ℝ) * matOpNorm P_θ * (aΦ ^ 2 * matOpNorm (R_mf - R_θ))
    let α_δ : ℝ := (1 / 2 : ℝ) * matOpNorm P_θ * Ku1 + 1 / 2
    let α_0 : ℝ := (1 / 2 : ℝ) * matOpNorm (P_s - P_θ) * Ku0 +
      (1 / 2 : ℝ) * matOpNorm P_θ * (Ku1 * ‖m_s - m_θ‖ + 2 * aΦ * ‖y_mf - y_θ‖) +
      (1 / 2 : ℝ) * ‖m_s - m_θ‖
    have hα_η : 0 ≤ α_η := by
      have h1 := matOpNorm_nonneg (P_s - P_θ); have h2 := matOpNorm_nonneg P_θ
      have h3 := matOpNorm_nonneg (R_mf - R_θ)
      dsimp only [α_η, Ku1]; positivity
    have hα_δ : 0 ≤ α_δ := by
      have h1 := matOpNorm_nonneg P_θ
      dsimp only [α_δ, Ku1]; positivity
    have hα_0 : 0 ≤ α_0 := by
      have h1 := matOpNorm_nonneg (P_s - P_θ); have h2 := matOpNorm_nonneg P_θ
      dsimp only [α_0, Ku0, Ku1]; positivity
    have hpt : ∀ j : Fin J, 2 * ⟪η_s j - θ_s j, δ' j⟫ ≤
        2 * (α_η * (‖η_s j - θ_s j‖ * ‖η_s j - m_s‖) + α_δ * ‖η_s j - θ_s j‖ ^ 2 +
          α_0 * ‖η_s j - θ_s j‖) := fun j ↦ by
      have hin := real_inner_le_norm (η_s j - θ_s j) (δ' j)
      have hdn := mul_le_mul_of_nonneg_left (hδ'_norm j) (norm_nonneg (η_s j - θ_s j))
      have hrw :
          ‖η_s j - θ_s j‖ * ((1 / 2 : ℝ) * matOpNorm (P_s - P_θ) * (Ku1 * ‖η_s j - m_s‖ + Ku0) +
            (1 / 2 : ℝ) * matOpNorm P_θ * (aΦ ^ 2 * matOpNorm (R_mf - R_θ) * ‖η_s j - m_s‖ +
              Ku1 * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖) + 2 * aΦ * ‖y_mf - y_θ‖) +
            (1 / 2 : ℝ) * (‖η_s j - θ_s j‖ + ‖m_s - m_θ‖)) =
          α_η * (‖η_s j - θ_s j‖ * ‖η_s j - m_s‖) + α_δ * ‖η_s j - θ_s j‖ ^ 2 +
            α_0 * ‖η_s j - θ_s j‖ := by
        dsimp only [α_η, α_δ, α_0]; ring
      rw [hrw] at hdn
      exact mul_le_mul_of_nonneg_left (hin.trans hdn) zero_le_two
    have hsum : (1 / (J : ℝ)) * ∑ j : Fin J, 2 * ⟪η_s j - θ_s j, δ' j⟫ ≤
        (1 / (J : ℝ)) * ∑ j : Fin J,
          2 * (α_η * (‖η_s j - θ_s j‖ * ‖η_s j - m_s‖) + α_δ * ‖η_s j - θ_s j‖ ^ 2 +
            α_0 * ‖η_s j - θ_s j‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (by positivity)
    have hexpand : (1 / (J : ℝ)) * ∑ j : Fin J,
        2 * (α_η * (‖η_s j - θ_s j‖ * ‖η_s j - m_s‖) + α_δ * ‖η_s j - θ_s j‖ ^ 2 +
          α_0 * ‖η_s j - θ_s j‖) =
        2 * (α_η * ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η_s j - θ_s j‖ * ‖η_s j - m_s‖) +
          α_δ * ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η_s j - θ_s j‖ ^ 2) +
          α_0 * ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η_s j - θ_s j‖)) := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hexpand, hCS_2] at hsum
    have hle2 : 2 * (α_η * ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η_s j - θ_s j‖ * ‖η_s j - m_s‖) +
          α_δ * Δ_s ^ 2 + α_0 * ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η_s j - θ_s j‖)) ≤
        2 * (α_η * (Δ_s * S_η) + α_δ * Δ_s ^ 2 + α_0 * Δ_s) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hCS_η hα_η) le_rfl)
          (mul_le_mul_of_nonneg_left hCS_1 hα_0)) zero_le_two
    refine (hsum.trans hle2).trans_eq ?_
    dsimp only [α_η, α_δ, α_0]; ring
  -- Step 3: Bound estimator quantities in terms of Z₁, Z₂, Δ_s
  have hZ₁_nn : 0 ≤ Z₁ := errFieldQuarter_nonneg Φ d m_prior P_prior m₀ P₀ s ω
  have hZ₂_nn : 0 ≤ Z₂ := errFieldHalf_nonneg Φ d m_prior P_prior m₀ P₀ s ω
  have hΔ_nn : 0 ≤ Δ_s := Real.sqrt_nonneg _
  have hPs_tr : Real.sqrt P_s.trace ≤ Btr := by
    refine Real.sqrt_le_sqrt ?_
    have h1 := matOpNorm_meanFieldCov_le_exp_max Φ d m_prior m₀ hPprior hP₀ hsIcc
    exact (Finset.sum_le_sum fun i _ ↦ ((le_abs_self _).trans
      (abs_apply_le_matOpNorm P_s i i)).trans h1).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have htr_η_le : Real.sqrt P_η.trace ≤ Btr + |Real.sqrt P_η.trace - Real.sqrt P_s.trace| := by
    have ha := le_abs_self (Real.sqrt P_η.trace - Real.sqrt P_s.trace)
    linarith only [hPs_tr, ha]
  have hSη_le : S_η ≤ Btr + Z₁ := by
    have hsplit : (1 / (J : ℝ)) * ∑ j : Fin J, ‖η_s j - m_s‖ ^ 2 =
        ‖m_η - m_s‖ ^ 2 + P_η.trace := by
      have h1 := avg_norm_sq_eq_norm_empMean_sq_add_trace_empCov hJ (fun j ↦ η_s j - m_s)
      rwa [empMean_sub_const hJ, empCov_sub_const hJ] at h1
    have hsq_add : Real.sqrt (‖m_η - m_s‖ ^ 2 + P_η.trace) ≤
        ‖m_η - m_s‖ + Real.sqrt P_η.trace := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hPη.trace_nonneg, norm_nonneg (m_η - m_s), Real.sqrt_nonneg P_η.trace]
    have hS_bd : S_η ≤ ‖m_η - m_s‖ + Real.sqrt P_η.trace := by
      change Real.sqrt _ ≤ _; rw [hsplit]; exact hsq_add
    have hZ1_def : Z₁ = |Real.sqrt P_η.trace - Real.sqrt P_s.trace| +
        |Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace| + ‖m_η - m_s‖ +
        matFrobNorm (empCov ω - P₀) := rfl
    have h1 := abs_nonneg (Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace)
    have h2 := matFrobNorm_nonneg (empCov ω - P₀)
    linarith only [hS_bd, htr_η_le, hZ1_def, h1, h2]
  have htr_θ_le : Real.sqrt P_θ.trace ≤ Real.sqrt eT * (Btr + |Real.sqrt (empCov ω).trace -
      Real.sqrt P₀.trace|) := by
    have hP0_tr : Real.sqrt P₀.trace ≤ Btr := by
      refine Real.sqrt_le_sqrt ?_
      have h1 : matOpNorm P₀ ≤ eT * matFrobNorm P₀ :=
        (matOpNorm_le_matFrobNorm P₀).trans (le_mul_of_one_le_left (matFrobNorm_nonneg P₀)
          (Real.one_le_exp (le_max_right T 0)))
      exact (Finset.sum_le_sum fun i _ ↦ ((le_abs_self _).trans
        (abs_apply_le_matOpNorm P₀ i i)).trans h1).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have htr_flow := (trace_empCov_aldiFlow_le hJ Φ d m_prior hPprior ω hs.1.le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs_max.2)
        (posSemidef_empCov ω).trace_nonneg)
    have h1 := (Real.sqrt_le_sqrt htr_flow).trans_eq (Real.sqrt_mul (Real.exp_pos _).le _)
    have ha := le_abs_self (Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace)
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hP0_tr, ha]) (Real.sqrt_nonneg _))
  have hPθ_le : matOpNorm P_θ ≤ BP0 + eT * Z₁ := by
    have htri : matFrobNorm (empCov ω) ≤ matFrobNorm (empCov ω - P₀) + matFrobNorm P₀ := by
      simpa only [sub_add_cancel] using matFrobNorm_add_le (empCov ω - P₀) P₀
    have h1 := (matOpNorm_le_matFrobNorm P_θ).trans
      ((matFrobNorm_empCov_aldiFlow_le hJ Φ d m_prior hPprior ω hs.1.le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs_max.2) (matFrobNorm_nonneg _)))
    have hZ_ge : matFrobNorm (empCov ω - P₀) ≤ Z₁ := by
      have hZ1_def : Z₁ = |Real.sqrt P_η.trace - Real.sqrt P_s.trace| +
          |Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace| + ‖m_η - m_s‖ +
          matFrobNorm (empCov ω - P₀) := rfl
      have ha1 := abs_nonneg (Real.sqrt P_η.trace - Real.sqrt P_s.trace)
      have ha2 := abs_nonneg (Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace)
      have ha3 := norm_nonneg (m_η - m_s)
      linarith only [hZ1_def, ha1, ha2, ha3]
    have h2 : matOpNorm P_θ ≤ eT * (matFrobNorm P₀ + matFrobNorm (empCov ω - P₀)) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith only [htri]) (Real.exp_pos _).le)
    have hmul := mul_le_mul_of_nonneg_left hZ_ge (Real.exp_pos (max T 0)).le
    have h3 : eT * (matFrobNorm P₀ + matFrobNorm (empCov ω - P₀)) ≤ BP0 + eT * Z₁ := by
      dsimp only [BP0]; linarith only [hmul]
    exact h2.trans h3
  have hP_diff_le : matOpNorm (P_s - P_θ) ≤ Z₂ + ce * (Btr + Z₁) * Δ_s := by
    have h1 : matOpNorm (P_s - P_θ) ≤ matOpNorm (P_η - P_s) + matOpNorm (P_η - P_θ) := by
      have heq : P_s - P_θ = (P_η - P_θ) - (P_η - P_s) := by abel
      have hsub := matOpNorm_sub_le (P_η - P_θ) (P_η - P_s)
      rw [heq]; linarith only [hsub]
    have h2 : matOpNorm (P_η - P_θ) ≤ (Real.sqrt P_θ.trace + Real.sqrt P_η.trace) * Δ_s :=
      matOpNorm_empCov_sub_le hJ θ_s η_s
    have hZ1_tr : |Real.sqrt P_η.trace - Real.sqrt P_s.trace| ≤ Z₁ := by
      have hZ1_def : Z₁ = |Real.sqrt P_η.trace - Real.sqrt P_s.trace| +
          |Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace| + ‖m_η - m_s‖ +
          matFrobNorm (empCov ω - P₀) := rfl
      have h_a := abs_nonneg (Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace)
      have h_b := norm_nonneg (m_η - m_s); have h_c := matFrobNorm_nonneg (empCov ω - P₀)
      linarith only [hZ1_def, h_a, h_b, h_c]
    have hZ1_tr0 : |Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace| ≤ Z₁ := by
      have hZ1_def : Z₁ = |Real.sqrt P_η.trace - Real.sqrt P_s.trace| +
          |Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace| + ‖m_η - m_s‖ +
          matFrobNorm (empCov ω - P₀) := rfl
      have h_a := abs_nonneg (Real.sqrt P_η.trace - Real.sqrt P_s.trace)
      have h_b := norm_nonneg (m_η - m_s); have h_c := matFrobNorm_nonneg (empCov ω - P₀)
      linarith only [hZ1_def, h_a, h_b, h_c]
    have hZ2_P : matOpNorm (P_η - P_s) ≤ Z₂ := by
      have hZ2_def : Z₂ = matOpNorm (P_η - P_s) + ‖m_η - m_s‖ + ‖y_η - y_mf‖ +
          matOpNorm (R_η - R_mf) := rfl
      have h_a := norm_nonneg (m_η - m_s); have h_b := norm_nonneg (y_η - y_mf)
      have h_c := matOpNorm_nonneg (R_η - R_mf)
      linarith only [hZ2_def, h_a, h_b, h_c]
    have htr_θ' : Real.sqrt P_θ.trace ≤ Real.sqrt eT * (Btr + Z₁) :=
      htr_θ_le.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hZ1_tr0) (Real.sqrt_nonneg _))
    have htr_η' : Real.sqrt P_η.trace ≤ 1 * (Btr + Z₁) := by linarith only [htr_η_le, hZ1_tr]
    have htr_sum : Real.sqrt P_θ.trace + Real.sqrt P_η.trace ≤ ce * (Btr + Z₁) := by
      dsimp only [ce]; linarith only [htr_θ', htr_η']
    calc
      matOpNorm (P_s - P_θ) ≤ matOpNorm (P_η - P_s) + matOpNorm (P_η - P_θ) := h1
      _ ≤ Z₂ + (Real.sqrt P_θ.trace + Real.sqrt P_η.trace) * Δ_s := add_le_add hZ2_P h2
      _ ≤ Z₂ + ce * (Btr + Z₁) * Δ_s :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right htr_sum hΔ_nn)
  have hm_diff_le : ‖m_s - m_θ‖ ≤ Z₂ + Δ_s := by
    have h1 : ‖m_s - m_θ‖ ≤ ‖m_η - m_s‖ + ‖m_η - m_θ‖ := by
      have heq : m_s - m_θ = (m_η - m_θ) - (m_η - m_s) := by abel
      have hsub := norm_sub_le (m_η - m_θ) (m_η - m_s)
      rw [heq]; linarith only [hsub]
    have h2 : ‖m_η - m_θ‖ ≤ Δ_s := empMean_sub_le_rms hJ θ_s η_s
    have hZ2_m : ‖m_η - m_s‖ ≤ Z₂ := by
      have hZ2_def : Z₂ = matOpNorm (P_η - P_s) + ‖m_η - m_s‖ + ‖y_η - y_mf‖ +
          matOpNorm (R_η - R_mf) := rfl
      have h_a := matOpNorm_nonneg (P_η - P_s); have h_b := norm_nonneg (y_η - y_mf)
      have h_c := matOpNorm_nonneg (R_η - R_mf)
      linarith only [hZ2_def, h_a, h_b, h_c]
    linarith only [h1, h2, hZ2_m]
  have hy_diff_le : ‖y_mf - y_θ‖ ≤ Z₂ + (1 / 4 : ℝ) * fΦ * Δ_s := by
    have h1 : ‖y_mf - y_θ‖ ≤ ‖y_η - y_mf‖ + ‖y_η - y_θ‖ := by
      have heq : y_mf - y_θ = (y_η - y_θ) - (y_η - y_mf) := by abel
      have hsub := norm_sub_le (y_η - y_θ) (y_η - y_mf)
      rw [heq]; linarith only [hsub]
    have h2 : ‖y_η - y_θ‖ ≤ (1 / 4 : ℝ) * fΦ * Δ_s := empMeasure_logisticProb_sub_le Φ hJ θ_s η_s
    have hZ2_y : ‖y_η - y_mf‖ ≤ Z₂ := by
      have hZ2_def : Z₂ = matOpNorm (P_η - P_s) + ‖m_η - m_s‖ + ‖y_η - y_mf‖ +
          matOpNorm (R_η - R_mf) := rfl
      have h_a := matOpNorm_nonneg (P_η - P_s); have h_b := norm_nonneg (m_η - m_s)
      have h_c := matOpNorm_nonneg (R_η - R_mf)
      linarith only [hZ2_def, h_a, h_b, h_c]
    linarith only [h1, h2, hZ2_y]
  have hR_diff_le : matOpNorm (R_mf - R_θ) ≤ Z₂ + (1 / 4 : ℝ) * fΦ * Δ_s := by
    have h1 : matOpNorm (R_mf - R_θ) ≤ matOpNorm (R_η - R_mf) + matOpNorm (R_η - R_θ) := by
      have heq : R_mf - R_θ = (R_η - R_θ) - (R_η - R_mf) := by abel
      have hsub := matOpNorm_sub_le (R_η - R_θ) (R_η - R_mf)
      rw [heq]; linarith only [hsub]
    have h2 : matOpNorm (R_η - R_θ) ≤ (1 / 4 : ℝ) * fΦ * Δ_s :=
      empMeasure_logisticWeightMat_sub_le Φ hJ θ_s η_s
    have hZ2_R : matOpNorm (R_η - R_mf) ≤ Z₂ := by
      have hZ2_def : Z₂ = matOpNorm (P_η - P_s) + ‖m_η - m_s‖ + ‖y_η - y_mf‖ +
          matOpNorm (R_η - R_mf) := rfl
      have h_a := matOpNorm_nonneg (P_η - P_s); have h_b := norm_nonneg (m_η - m_s)
      have h_c := norm_nonneg (y_η - y_mf)
      linarith only [hZ2_def, h_a, h_b, h_c]
    linarith only [h1, h2, hZ2_R]
  -- Step 4: Combine into C0 * Δ + C1 * (Z₁ + Z₁^2) * Δ + C2 * Z₂ * (1 + Z₁ + Z₁^2)
  refine havg.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hfΦ : 0 ≤ fΦ := matFrobNorm_nonneg _
  have hfP0 : 0 ≤ matFrobNorm P₀ := matFrobNorm_nonneg _
  have heT : 0 ≤ eT := (Real.exp_pos _).le
  have hKu1 : 0 ≤ Ku1 := by dsimp only [Ku1]; positivity
  have hKu0 : 0 ≤ Ku0 := by dsimp only [Ku0]; positivity
  have hBtr : 0 ≤ Btr := Real.sqrt_nonneg _
  have hBP0 : 0 ≤ BP0 := by dsimp only [BP0]; positivity
  have hce : 0 ≤ ce := by dsimp only [ce]; positivity
  have hSη_nn : 0 ≤ S_η := Real.sqrt_nonneg _
  have hL1 : (1 / 2 : ℝ) * matOpNorm (P_s - P_θ) * (Ku1 * S_η + Ku0) ≤
      (1 / 2 : ℝ) * (Z₂ + ce * (Btr + Z₁) * Δ_s) * (Ku1 * (Btr + Z₁) + Ku0) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hP_diff_le (by positivity))
      (add_le_add (mul_le_mul_of_nonneg_left hSη_le hKu1) le_rfl)
      (by positivity) (by positivity)
  have hL2_inner : aΦ ^ 2 * matOpNorm (R_mf - R_θ) * S_η + Ku1 * (Δ_s + ‖m_s - m_θ‖) +
        2 * aΦ * ‖y_mf - y_θ‖ ≤
      aΦ ^ 2 * (Z₂ + (1 / 4 : ℝ) * fΦ * Δ_s) * (Btr + Z₁) + Ku1 * (2 * Δ_s + Z₂) +
        2 * aΦ * (Z₂ + (1 / 4 : ℝ) * fΦ * Δ_s) := by
    have hA : aΦ ^ 2 * matOpNorm (R_mf - R_θ) * S_η ≤
        aΦ ^ 2 * (Z₂ + (1 / 4 : ℝ) * fΦ * Δ_s) * (Btr + Z₁) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hR_diff_le (sq_nonneg aΦ)) hSη_le hSη_nn (by positivity)
    have hB : Ku1 * (Δ_s + ‖m_s - m_θ‖) ≤ Ku1 * (2 * Δ_s + Z₂) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm_diff_le]) hKu1
    have hC : 2 * aΦ * ‖y_mf - y_θ‖ ≤ 2 * aΦ * (Z₂ + (1 / 4 : ℝ) * fΦ * Δ_s) :=
      mul_le_mul_of_nonneg_left hy_diff_le (by positivity)
    linarith only [hA, hB, hC]
  have hL2 : (1 / 2 : ℝ) * matOpNorm P_θ * (aΦ ^ 2 * matOpNorm (R_mf - R_θ) * S_η +
        Ku1 * (Δ_s + ‖m_s - m_θ‖) + 2 * aΦ * ‖y_mf - y_θ‖) ≤
      (1 / 2 : ℝ) * (BP0 + eT * Z₁) * (aΦ ^ 2 * (Z₂ + (1 / 4 : ℝ) * fΦ * Δ_s) * (Btr + Z₁) +
        Ku1 * (2 * Δ_s + Z₂) + 2 * aΦ * (Z₂ + (1 / 4 : ℝ) * fΦ * Δ_s)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hPθ_le (by positivity)) hL2_inner
      (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg aΦ) (matOpNorm_nonneg _)) hSη_nn)
        (mul_nonneg hKu1 (add_nonneg hΔ_nn (norm_nonneg _))))
        (mul_nonneg (mul_nonneg zero_le_two haΦ0) (norm_nonneg _)))
      (by positivity)
  have hL3 : (1 / 2 : ℝ) * (Δ_s + ‖m_s - m_θ‖) ≤ (1 / 2 : ℝ) * (2 * Δ_s + Z₂) :=
    mul_le_mul_of_nonneg_left (by linarith only [hm_diff_le]) (by positivity)
  have hpoly :
      (1 / 2 : ℝ) * (Z₂ + ce * (Btr + Z₁) * Δ_s) * (Ku1 * (Btr + Z₁) + Ku0) +
      (1 / 2 : ℝ) * (BP0 + eT * Z₁) * (aΦ ^ 2 * (Z₂ + (1 / 4 : ℝ) * fΦ * Δ_s) * (Btr + Z₁) +
        Ku1 * (2 * Δ_s + Z₂) + 2 * aΦ * (Z₂ + (1 / 4 : ℝ) * fΦ * Δ_s)) +
      (1 / 2 : ℝ) * (2 * Δ_s + Z₂) ≤
      c.1 * Δ_s + c.2.1 * (Z₁ + Z₁ ^ 2) * Δ_s + c.2.2 * Z₂ * (1 + Z₁ + Z₁ ^ 2) := by
    let αΔ0 := (1 / 4 : ℝ) * aΦ ^ 2 * fΦ * Btr + 2 * Ku1 + (1 / 2 : ℝ) * aΦ * fΦ
    let αΔ1 := (1 / 4 : ℝ) * aΦ ^ 2 * fΦ
    let β0 := aΦ ^ 2 * Btr + Ku1 + 2 * aΦ
    let β1 := aΦ ^ 2
    let C0 := (1 / 2 : ℝ) * ce * (Ku1 * Btr ^ 2 + Ku0 * Btr) + (1 / 2 : ℝ) * BP0 * αΔ0 + 1
    let a1 := (1 / 2 : ℝ) * ce * (2 * Ku1 * Btr + Ku0) + (1 / 2 : ℝ) * (BP0 * αΔ1 + eT * αΔ0)
    let a2 := (1 / 2 : ℝ) * ce * Ku1 + (1 / 2 : ℝ) * eT * αΔ1
    let b0 := (1 / 2 : ℝ) * (Ku1 * Btr + Ku0) + (1 / 2 : ℝ) * BP0 * β0 + 1 / 2
    let b1 := (1 / 2 : ℝ) * Ku1 + (1 / 2 : ℝ) * (BP0 * β1 + eT * β0)
    let b2 := (1 / 2 : ℝ) * eT * β1
    have hid :
        (1 / 2 : ℝ) * (Z₂ + ce * (Btr + Z₁) * Δ_s) * (Ku1 * (Btr + Z₁) + Ku0) +
        (1 / 2 : ℝ) * (BP0 + eT * Z₁) * (aΦ ^ 2 * (Z₂ + (1 / 4 : ℝ) * fΦ * Δ_s) * (Btr + Z₁) +
          Ku1 * (2 * Δ_s + Z₂) + 2 * aΦ * (Z₂ + (1 / 4 : ℝ) * fΦ * Δ_s)) +
        (1 / 2 : ℝ) * (2 * Δ_s + Z₂) =
        C0 * Δ_s + (a1 * (Z₁ * Δ_s) + a2 * (Z₁ ^ 2 * Δ_s)) +
          (b0 * Z₂ + b1 * (Z₂ * Z₁) + b2 * (Z₂ * Z₁ ^ 2)) := by
      dsimp only [C0, a1, a2, b0, b1, b2, αΔ0, αΔ1, β0, β1]
      ring
    have hc_eq : c = (C0, max a1 a2, max b0 (max b1 b2)) := rfl
    have hZ1Δ : 0 ≤ Z₁ * Δ_s := mul_nonneg hZ₁_nn hΔ_nn
    have hZ1sqΔ : 0 ≤ Z₁ ^ 2 * Δ_s := mul_nonneg (sq_nonneg Z₁) hΔ_nn
    have hZ2Z1 : 0 ≤ Z₂ * Z₁ := mul_nonneg hZ₂_nn hZ₁_nn
    have hZ2Z1sq : 0 ≤ Z₂ * Z₁ ^ 2 := mul_nonneg hZ₂_nn (sq_nonneg Z₁)
    have h1 := mul_le_mul_of_nonneg_right (le_max_left a1 a2) hZ1Δ
    have h2 := mul_le_mul_of_nonneg_right (le_max_right a1 a2) hZ1sqΔ
    have h3 := mul_le_mul_of_nonneg_right (le_max_left b0 (max b1 b2)) hZ₂_nn
    have h4 := mul_le_mul_of_nonneg_right ((le_max_left b1 b2).trans (le_max_right b0 _)) hZ2Z1
    have h5 := mul_le_mul_of_nonneg_right ((le_max_right b1 b2).trans (le_max_right b0 _)) hZ2Z1sq
    have hgoal :
        C0 * Δ_s + (a1 * (Z₁ * Δ_s) + a2 * (Z₁ ^ 2 * Δ_s)) +
          (b0 * Z₂ + b1 * (Z₂ * Z₁) + b2 * (Z₂ * Z₁ ^ 2)) ≤
        C0 * Δ_s + max a1 a2 * (Z₁ + Z₁ ^ 2) * Δ_s +
          max b0 (max b1 b2) * Z₂ * (1 + Z₁ + Z₁ ^ 2) := by
      linarith only [h1, h2, h3, h4, h5]
    rw [hc_eq]
    exact hid.symm ▸ hgoal
  exact ((add_le_add (add_le_add hL1 hL2) hL3)).trans hpoly

end PointwiseODEBound

end Papers.arxiv_2309_04742
