module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jindi Zhong, Ziyuan Guo, Hongxia Wang,
   Huanshui Zhang, "An Efficient Algorithm for Learning-Based Visual Localization",
   arXiv:2511.04232, https://arxiv.org/abs/2511.04232v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04232.CNNArchitecture
public import Papers.arxiv_2511_04232.StochasticConvergence
public import Papers.arxiv_2511_04232.StochasticCounterexamples
public import Papers.arxiv_2511_04232.UnbiasedConvergence

/-!
# Intended-Domain Non-Vacuity, CNN Bridge, and Unified Stochastic Disproof for Diag-OCP

Connects the closed-loop stochastic trajectory (`Papers.arxiv_2511_04232.diagOcpStochasticIter`)
and historical `σ`-algebra (`Papers.arxiv_2511_04232.diagOcpHistorySigma`) from
`Papers.arxiv_2511_04232.StochasticTrajectory` directly to the stochastic counterexamples in
`Papers.arxiv_2511_04232.StochasticCounterexamples`, the repaired convergence theorems in
`Papers.arxiv_2511_04232.StochasticConvergence` and
`Papers.arxiv_2511_04232.UnbiasedConvergence`, and the `89,378`-parameter visual localization CNN
objective in `Papers.arxiv_2511_04232.CNNArchitecture`.

## Main declarations

- **Closed-loop trajectory and filtration bridge**:
  `Papers.arxiv_2511_04232.diagOcpStochasticIter_fin2_eq_stochDiagOcpIter`,
  `Papers.arxiv_2511_04232.diagOcpStochasticGrad_fin2_eq_stochDiagOcpGrad`,
  `Papers.arxiv_2511_04232.diagOcpHistorySigma_fin2_eq_stochDiagOcpHistSigma`,
  `Papers.arxiv_2511_04232.diagOcpHistorySigma_le_pastCoinsSigma_succ`.
- **Benchmark Hessian clipping and non-stationary initialization**:
  `Papers.arxiv_2511_04232.clipDiagLower_pseudoHuberDiagHessian_eq_smul`,
  `Papers.arxiv_2511_04232.norm_gradient_pseudoHuber_one_one_sq`.
- **Unified stochastic disproof and joint intended-domain non-vacuity**:
  `Papers.arxiv_2511_04232.disproof_unrepaired_diagOcpStochasticIter_fin2`,
  `Papers.arxiv_2511_04232.intended_domain_diagOcp_inv_T_witness_fin2`,
  `Papers.arxiv_2511_04232.intended_domain_diagOcp_unbiased_inv_T_witness_fin2`.
- **Section 3-to-4 visual localization CNN and Diag-OCP bridge**:
  `Papers.arxiv_2511_04232.visualLocalizationParamDim_eq_num`,
  `Papers.arxiv_2511_04232.instNeZeroVisualLocalizationParamDim`,
  `Papers.arxiv_2511_04232.visualLocalizationDiagOcpIter`,
  `Papers.arxiv_2511_04232.visualLocalizationDiagOcpIter_def`,
  `Papers.arxiv_2511_04232.visualLocalization_diagOcp_bridge`,
  `Papers.arxiv_2511_04232.visualLocalization_benchmark_diagOcp_instantiation`.

## Source correspondence

Anchored to `cas-dc-sample.tex` (`arXiv:2511.04232v1`), Sections 3–5
and Appendix A (`\label{Problem Formulation}`, `\label{eq16}`–`\label{eq18}`,
`\label{ass:a1}`–`\label{ass:a5}`):
- `Papers.arxiv_2511_04232.disproof_unrepaired_diagOcpStochasticIter_fin2` transfers the
  stochastic `O(1 / T)` refutation onto `Papers.arxiv_2511_04232.diagOcpStochasticIter` and
  `Papers.arxiv_2511_04232.diagOcpHistorySigma`.
- `Papers.arxiv_2511_04232.intended_domain_diagOcp_inv_T_witness_fin2` jointly inhabits all
  hypotheses of `Papers.arxiv_2511_04232.diagOcp_min_grad_norm_sq_inv_T_rate`,
  `Papers.arxiv_2511_04232.diagOcp_min_grad_norm_sq_neighborhood_bound`, and
  `Papers.arxiv_2511_04232.diagOcp_bounded_grad_telescoping_bound` on a concrete non-degenerate
  2D benchmark.
- `Papers.arxiv_2511_04232.intended_domain_diagOcp_unbiased_inv_T_witness_fin2` jointly inhabits
  the `(A3)` conditional unbiasedness filtration, curvature-momentum dominance, and sharpened
  `O(1 / T)` bounds (`Papers.arxiv_2511_04232.diagOcp_expected_grad_sum_le_of_unbiased` and
  `Papers.arxiv_2511_04232.diagOcp_min_grad_norm_sq_unbiased_inv_T_rate`) on the same 2D
  benchmark.
- `Papers.arxiv_2511_04232.visualLocalizationDiagOcpIter`,
  `Papers.arxiv_2511_04232.visualLocalization_diagOcp_bridge`, and
  `Papers.arxiv_2511_04232.visualLocalization_benchmark_diagOcp_instantiation` connect the
  `89,378`-parameter CNN localization objective
  `Papers.arxiv_2511_04232.visualLocalizationObjective` directly to the closed-loop Diag-OCP
  trajectory, decoupled weight-decay step, and Section 5.1 benchmark parameters.

## Formalization Notes

Standing assumptions `\label{ass:a1}`–`\label{ass:a5}` alone do not imply `\mathcal{O}(1 / T)`
decay on `Papers.arxiv_2511_04232.diagOcpStochasticIter` and
`Papers.arxiv_2511_04232.diagOcpHistorySigma`
(`Papers.arxiv_2511_04232.disproof_unrepaired_diagOcpStochasticIter_fin2`); adding summable
gradient-noise variance and curvature-momentum dominance yields a simultaneously inhabited
`\mathcal{O}(1 / T)` regime with non-stationary initial iterate, non-zero momentum and
second-moment EMA parameters, and non-zero stochastic gradient noise
(`Papers.arxiv_2511_04232.intended_domain_diagOcp_inv_T_witness_fin2` and
`Papers.arxiv_2511_04232.intended_domain_diagOcp_unbiased_inv_T_witness_fin2`).
-/

public section

namespace Papers.arxiv_2511_04232

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Closed-loop trajectory, filtration bridge, and benchmark helper lemmas -/

/-- Exact pathwise identity between `diagOcpStochasticIter` (at `β₁ = β₂ = 0`, `f = pseudoHuber`,
`x_init = unitVec0Fin2`, `ζ = rademacherGradNoiseFin2`, `H = 1`) and `stochDiagOcpIter`. -/
theorem diagOcpStochasticIter_fin2_eq_stochDiagOcpIter (M : Matrix (Fin 2) (Fin 2) ℝ)
    (k : ℕ) (ω : FairCoinSeq) :
    diagOcpStochasticIter M 0 0 (pseudoHuber (d := 2)) unitVec0Fin2 rademacherGradNoiseFin2
        (fun _ _ ↦ 1) k ω =
      stochDiagOcpIter M k ω := by
  rw [diagOcpStochasticIter_def, diagOcpStochasticState_def, stochDiagOcpIter_def]

/-- Exact pathwise identity between `diagOcpStochasticGrad` and `stochDiagOcpGrad` on the `Fin 2`
Rademacher benchmark. -/
theorem diagOcpStochasticGrad_fin2_eq_stochDiagOcpGrad (M : Matrix (Fin 2) (Fin 2) ℝ)
    (k : ℕ) (ω : FairCoinSeq) :
    diagOcpStochasticGrad M 0 0 (pseudoHuber (d := 2)) unitVec0Fin2 rademacherGradNoiseFin2
        (fun _ _ ↦ 1) k ω =
      stochDiagOcpGrad M k ω := by
  rw [diagOcpStochasticGrad_def, stochDiagOcpGrad_def,
    diagOcpStochasticIter_fin2_eq_stochDiagOcpIter]

/-- Exact `σ`-algebra identity between `diagOcpHistorySigma ... (k - 1)` and
`stochDiagOcpHistSigma M k` on the `Fin 2` Rademacher benchmark. -/
theorem diagOcpHistorySigma_fin2_eq_stochDiagOcpHistSigma (M : Matrix (Fin 2) (Fin 2) ℝ)
    (k : ℕ) :
    diagOcpHistorySigma M 0 0 (pseudoHuber (d := 2)) unitVec0Fin2 rademacherGradNoiseFin2
        (fun _ _ ↦ 1) (k - 1) =
      stochDiagOcpHistSigma M k := by
  rw [diagOcpHistorySigma_def, stochDiagOcpHistSigma_def]
  refine iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
  rw [show diagOcpStochasticGrad M 0 0 (pseudoHuber (d := 2)) unitVec0Fin2
      rademacherGradNoiseFin2 (fun _ _ ↦ 1) j = stochDiagOcpGrad M j from
    funext (diagOcpStochasticGrad_fin2_eq_stochDiagOcpGrad M j)]

/-- Causal filtration bound on `FairCoinSeq`: whenever `gradient f` is measurable and each `ζ j`,
`H j` (`1 ≤ j`) is `pastCoinsSigma (j + 1)`-measurable, the historical `σ`-algebra
`diagOcpHistorySigma ... n` is contained in `pastCoinsSigma (n + 1)`. -/
theorem diagOcpHistorySigma_le_pastCoinsSigma_succ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (β₁ β₂ : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_grad : Measurable (gradient f))
    (x_init : EuclideanSpace ℝ (Fin d)) (ζ : ℕ → FairCoinSeq → EuclideanSpace ℝ (Fin d))
    (H : ℕ → FairCoinSeq → Matrix (Fin d) (Fin d) ℝ)
    (hζ : ∀ j, 1 ≤ j → Measurable[pastCoinsSigma (j + 1)] (ζ j))
    (hH : ∀ j, 1 ≤ j → Measurable[pastCoinsSigma (j + 1)] (H j)) :
    ∀ n : ℕ, diagOcpHistorySigma M β₁ β₂ f x_init ζ H n ≤ pastCoinsSigma (n + 1)
  | 0 => by rw [diagOcpHistorySigma_zero]; exact bot_le
  | n + 1 => by
    have ih := diagOcpHistorySigma_le_pastCoinsSigma_succ M β₁ β₂ hf_grad x_init ζ H hζ hH n
    rw [diagOcpHistorySigma_def]
    refine iSup₂_le fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n + 1 := (Finset.mem_Icc.mp hj).2
    have hmono : pastCoinsSigma (j + 1) ≤ pastCoinsSigma (n + 2) := pastCoinsSigma_mono (by omega)
    refine sup_le ?_ ((hH j hj1).mono hmono le_rfl).comap_le
    have hx_hist : Measurable[diagOcpHistorySigma M β₁ β₂ f x_init ζ H (j - 1)]
        (diagOcpStochasticIter M β₁ β₂ f x_init ζ H j) := by
      simpa [Nat.sub_add_cancel hj1] using
        measurable_diagOcpStochasticIter_succ_historySigma M β₁ β₂ f x_init ζ H (j - 1)
    have hx_past : Measurable[pastCoinsSigma (n + 2)]
        (diagOcpStochasticIter M β₁ β₂ f x_init ζ H j) :=
      hx_hist.mono ((diagOcpHistorySigma_mono M β₁ β₂ f x_init ζ H (by omega)).trans
        (ih.trans (pastCoinsSigma_mono (Nat.le_succ (n + 1))))) le_rfl
    have hg_past : Measurable[pastCoinsSigma (n + 2)]
        (diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j) := by
      rw [show diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j =
          fun ω ↦ gradient f (diagOcpStochasticIter M β₁ β₂ f x_init ζ H j ω) + ζ j ω from
        funext (diagOcpStochasticGrad_def M β₁ β₂ f x_init ζ H j)]
      exact (hf_grad.comp hx_past).add ((hζ j hj1).mono hmono le_rfl)
    exact hg_past.comap_le

/-- Lower diagonal clipping at any threshold `μ ≥ 1` maps `pseudoHuberDiagHessian x`
identically to `μ • 1` for every `x : EuclideanSpace ℝ (Fin d)`. -/
theorem clipDiagLower_pseudoHuberDiagHessian_eq_smul {d : ℕ} {μ : ℝ} (hμ : 1 ≤ μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    clipDiagLower μ (pseudoHuberDiagHessian x) = μ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [clipDiagLower_apply_diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      max_eq_right ((pseudoHuberDiagHessian_diag_mem_Ioc x i).2.trans hμ)]
  · rw [clipDiagLower_apply_of_ne _ _ hij, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]

/-- Exact squared gradient norm `‖∇(pseudoHuber) (1, 1)‖^2 = 2 / 3 > 0` and non-stationarity
`∇(pseudoHuber) (1, 1) ≠ 0` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_gradient_pseudoHuber_one_one_sq :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ‖gradient (pseudoHuber (d := 2)) x₀‖ ^ 2 = 2 / 3 ∧
      0 < ‖gradient (pseudoHuber (d := 2)) x₀‖ ^ 2 ∧
      gradient (pseudoHuber (d := 2)) x₀ ≠ 0 := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx0_sq : ‖x₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x₀]
    norm_num
  have hsq : ‖gradient (pseudoHuber (d := 2)) x₀‖ ^ 2 = 2 / 3 := by
    rw [norm_gradient_pseudoHuber_sq, hx0_sq]
    norm_num
  refine ⟨hsq, by linarith, fun h0 ↦ ?_⟩
  rw [h0, norm_zero] at hsq
  norm_num at hsq

/-! ### Unified disproof on `diagOcpStochasticIter` and `diagOcpHistorySigma` -/

/-- **Unified `Fin 2` stochastic disproof directly on `diagOcpStochasticIter` and
`diagOcpHistorySigma`**: for every matrix `M : Matrix (Fin 2) (Fin 2) ℝ` satisfying
`‖1 - M‖ < 1`, on `(FairCoinSeq, fairCoinSeqMeasure)` with `f = pseudoHuber`, `β₁ = 0`, `β₂ = 0`,
`x_init = unitVec0Fin2`, `ζ = rademacherGradNoiseFin2`, `ε = 0`, and `H _ _ = 1` (equal to
`clipDiagLower 1 (pseudoHuberDiagHessian _)`), all five standing assumptions `(A1)`–`(A5)` hold
simultaneously while `\min_{1 \le k \le T} \mathbb{E}[\|\nabla f(x_k)\|^2] \le C / T` fails. -/
theorem disproof_unrepaired_diagOcpStochasticIter_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ‖1 - M‖ < 1) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := pseudoHuber
    let x_init : EuclideanSpace ℝ (Fin 2) := unitVec0Fin2
    let ζ : ℕ → FairCoinSeq → EuclideanSpace ℝ (Fin 2) := rademacherGradNoiseFin2
    let ε : ℕ → FairCoinSeq → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
    let H : ℕ → FairCoinSeq → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let x := diagOcpStochasticIter M 0 0 f x_init ζ H
    let g := diagOcpStochasticGrad M 0 0 f x_init ζ H
    let histSigma := diagOcpHistorySigma M 0 0 f x_init ζ H
    (∀ k ω, x k ω = stochDiagOcpIter M k ω) ∧
    (∀ k ω, g k ω = stochDiagOcpGrad M k ω) ∧
    (∀ k, histSigma (k - 1) = stochDiagOcpHistSigma M k) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2), clipDiagLower 1 (pseudoHuberDiagHessian y) = 1) ∧
    (∀ k ω, H k ω = clipDiagLower 1 (pseudoHuberDiagHessian (x k ω))) ∧
    (Differentiable ℝ f ∧
      (∀ u v : EuclideanSpace ℝ (Fin 2),
        ‖gradient f u - gradient f v‖ ≤ 1 * ‖u - v‖) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), 1 ≤ f u)) ∧
    ((∀ u : EuclideanSpace ℝ (Fin 2), ‖gradient f u‖ ≤ 1) ∧
      (∀ k, 1 ≤ k → ∀ ω, ‖g k ω‖ ≤ 2) ∧
      (∀ k, 1 ≤ k →
        Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) fairCoinSeqMeasure ∧
          ∫ ω, ‖ζ k ω‖ ^ 2 ∂fairCoinSeqMeasure ≤ 1)) ∧
    (∀ k, 1 ≤ k →
      Measurable[pastCoinsSigma k] (x k) ∧
      Measurable[histSigma (k - 1)] (x k) ∧
      histSigma (k - 1) ≤ pastCoinsSigma k ∧
      fairCoinSeqMeasure[ζ k | MeasurableSpace.comap (x k) inferInstance] =ᵐ[fairCoinSeqMeasure]
        0 ∧
      fairCoinSeqMeasure[ε k | MeasurableSpace.comap (x k) inferInstance] =ᵐ[fairCoinSeqMeasure]
        0 ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap (ζ k) inferInstance)
        (histSigma (k - 1)) fairCoinSeqMeasure ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap (ε k) inferInstance)
        (histSigma (k - 1)) fairCoinSeqMeasure) ∧
    (∀ k, 1 ≤ k → ∀ ω,
      (H k ω - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
        ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - H k ω).PosSemidef) ∧
    (∀ k, 1 ≤ k → ∀ ω, ‖1 - M * diagOcpSecondMomentHat 0 (fun j ↦ H j ω) k‖ < 1) ∧
    (∀ k, 1 ≤ k → Integrable (fun ω ↦ ‖gradient f (x k ω)‖ ^ 2) fairCoinSeqMeasure) ∧
    (∃ c₀ > 0, ∀ k, 1 ≤ k → c₀ ≤ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂fairCoinSeqMeasure) ∧
    ¬ ∃ C : ℝ, ∀ (T : ℕ) (hT : 1 ≤ T),
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient (pseudoHuber (d := 2))
          (diagOcpStochasticIter M 0 0 (pseudoHuber (d := 2)) unitVec0Fin2
            rademacherGradNoiseFin2 (fun _ _ ↦ 1) k ω)‖ ^ 2 ∂fairCoinSeqMeasure) ≤
          C / (T : ℝ) := by
  dsimp only
  obtain ⟨hA1, ⟨hgrad_bd, hg_bd, hζ_bd⟩, hA3, hA4, hA5, hint, hlow, hdisproof⟩ :=
    disproof_unrepaired_convergence_stochastic_fin2 M hM
  have hx_eq : ∀ k, diagOcpStochasticIter M 0 0 (pseudoHuber (d := 2)) unitVec0Fin2
      rademacherGradNoiseFin2 (fun _ _ ↦ 1) k = stochDiagOcpIter M k :=
    fun k ↦ funext (diagOcpStochasticIter_fin2_eq_stochDiagOcpIter M k)
  have hg_eq : ∀ k, diagOcpStochasticGrad M 0 0 (pseudoHuber (d := 2)) unitVec0Fin2
      rademacherGradNoiseFin2 (fun _ _ ↦ 1) k = stochDiagOcpGrad M k :=
    fun k ↦ funext (diagOcpStochasticGrad_fin2_eq_stochDiagOcpGrad M k)
  have hhist_eq : ∀ k, diagOcpHistorySigma M 0 0 (pseudoHuber (d := 2)) unitVec0Fin2
      rademacherGradNoiseFin2 (fun _ _ ↦ 1) (k - 1) = stochDiagOcpHistSigma M k :=
    diagOcpHistorySigma_fin2_eq_stochDiagOcpHistSigma M
  refine ⟨diagOcpStochasticIter_fin2_eq_stochDiagOcpIter M,
    diagOcpStochasticGrad_fin2_eq_stochDiagOcpGrad M, hhist_eq,
    clipDiagLower_one_pseudoHuberDiagHessian,
    fun k ω ↦ (clipDiagLower_one_pseudoHuberDiagHessian _).symm, hA1,
    ⟨hgrad_bd, fun k hk ω ↦ ?_, hζ_bd⟩, fun k hk ↦ ?_, hA4, hA5, fun k hk ↦ ?_, ?_, ?_⟩
  · simpa only [hg_eq k] using hg_bd k hk ω
  · obtain ⟨hx_past, hhist_le, hce_ζ, hce_ε, hind_ζ, hind_ε⟩ := hA3 k hk
    have hx_hist : Measurable[diagOcpHistorySigma M 0 0 (pseudoHuber (d := 2)) unitVec0Fin2
        rademacherGradNoiseFin2 (fun _ _ ↦ 1) (k - 1)]
        (diagOcpStochasticIter M 0 0 (pseudoHuber (d := 2)) unitVec0Fin2
          rademacherGradNoiseFin2 (fun _ _ ↦ 1) k) := by
      simpa [Nat.sub_add_cancel hk] using
        measurable_diagOcpStochasticIter_succ_historySigma M 0 0 (pseudoHuber (d := 2)) unitVec0Fin2
          rademacherGradNoiseFin2 (fun _ _ ↦ 1) (k - 1)
    rw [hx_eq k, hhist_eq k] at hx_hist
    rw [hx_eq k, hhist_eq k]
    exact ⟨hx_past, hx_hist, hhist_le, hce_ζ, hce_ε, hind_ζ, hind_ε⟩
  · simpa only [hx_eq k] using hint k hk
  · obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := hlow
    exact ⟨c₀, hc₀_pos, fun k hk ↦ by simpa only [hx_eq k] using hc₀_le k hk⟩
  · simpa only [hx_eq] using hdisproof

/-! ### Joint intended-domain non-vacuity witness for repaired convergence -/

/-- **Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: instantiates
`f = pseudoHuber` (`L = 1`, `f_* = 1`), non-stationary initial point `x_init = (1, 1)`
(`‖∇f(x_init)‖^2 = 2 / 3`), non-zero momentum and second-moment EMA parameters `β₁ = 1 / 1000`,
`β₂ = 999 / 1000`, non-zero decaying Rademacher gradient noise `ζ = scaledRademacherNoise`
(`‖ζ_k(ω)‖ = (k + 1)⁻¹ > 0`, `∑_{k=1}^T 𝔼[‖ζ_k‖^2] ≤ 1`), exact clipped Hessian
`H_k(ω) = 32 I = clipDiagLower 32 (pseudoHuberDiagHessian (x_k(ω)))` (`μ = G_d = 32`), and
scalar learning rate `α = 1 / 64 = μ / (2 G_d^2)`, simultaneously establishing `(A1)`–`(A5)`,
curvature-momentum dominance, and all three non-asymptotic bounds
(`diagOcp_min_grad_norm_sq_inv_T_rate`, `diagOcp_min_grad_norm_sq_neighborhood_bound`, and
`diagOcp_bounded_grad_telescoping_bound`). -/
theorem intended_domain_diagOcp_inv_T_witness_fin2 :
    let α : ℝ := 1 / 64
    let β₁ : ℝ := 1 / 1000
    let β₂ : ℝ := 999 / 1000
    let M : Matrix (Fin 2) (Fin 2) ℝ := α • 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := pseudoHuber
    let x_init : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ζ : ℕ → FairCoinSeq → EuclideanSpace ℝ (Fin 2) := scaledRademacherNoise (d := 2)
    let ε : ℕ → FairCoinSeq → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
    let H : ℕ → FairCoinSeq → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ (32 : ℝ) • 1
    let x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
    let g := diagOcpStochasticGrad M β₁ β₂ f x_init ζ H
    let histSigma := diagOcpHistorySigma M β₁ β₂ f x_init ζ H
    (0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < α ∧ α = (32 : ℝ) / (2 * (32 : ℝ) ^ 2)) ∧
    (‖gradient f x_init‖ ^ 2 = 2 / 3 ∧ 0 < ‖gradient f x_init‖ ^ 2 ∧
      gradient f x_init ≠ 0) ∧
    (∀ k ω, ‖ζ k ω‖ = ((k : ℝ) + 1)⁻¹ ∧ 0 < ‖ζ k ω‖ ∧ ζ k ω ≠ 0) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2),
      clipDiagLower 32 (pseudoHuberDiagHessian y) = (32 : ℝ) • 1) ∧
    (∀ k ω, H k ω = clipDiagLower 32 (pseudoHuberDiagHessian (x k ω))) ∧
    (Differentiable ℝ f ∧
      (∀ u v : EuclideanSpace ℝ (Fin 2),
        ‖gradient f u - gradient f v‖ ≤ 1 * ‖u - v‖) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), 1 ≤ f u)) ∧
    ((∀ u : EuclideanSpace ℝ (Fin 2), ‖gradient f u‖ ≤ 1) ∧
      (∀ k, 1 ≤ k → ∀ ω, ‖g k ω‖ ≤ 2) ∧
      (∀ k, 1 ≤ k →
        Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) fairCoinSeqMeasure ∧
          ∫ ω, ‖ζ k ω‖ ^ 2 ∂fairCoinSeqMeasure ≤ 1) ∧
      (∀ T : ℕ, 1 ≤ T →
        ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖ζ k ω‖ ^ 2 ∂fairCoinSeqMeasure ≤ 1)) ∧
    (∀ k, 1 ≤ k →
      Measurable[pastCoinsSigma k] (x k) ∧
      Measurable[histSigma (k - 1)] (x k) ∧
      histSigma (k - 1) ≤ pastCoinsSigma k ∧
      fairCoinSeqMeasure[ζ k | MeasurableSpace.comap (x k) inferInstance] =ᵐ[fairCoinSeqMeasure]
        0 ∧
      fairCoinSeqMeasure[ε k | MeasurableSpace.comap (x k) inferInstance] =ᵐ[fairCoinSeqMeasure]
        0 ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap (ζ k) inferInstance)
        (histSigma (k - 1)) fairCoinSeqMeasure ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap (ε k) inferInstance)
        (histSigma (k - 1)) fairCoinSeqMeasure) ∧
    (∀ k, 1 ≤ k → ∀ ω,
      (H k ω - (32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
        ((32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - H k ω).PosSemidef) ∧
    (∀ k, 1 ≤ k → ∀ ω,
      ‖1 - M * diagOcpSecondMomentHat β₂ (fun j ↦ H j ω) k‖ < 1) ∧
    diagOcpErrorCoeff 1 32 (1 / 1000) <
      (3 / 4 : ℝ) * (((1 / 64 : ℝ) * 32) / 32) ∧
    (∃ C > 0, ∀ (T : ℕ) (hT : 1 ≤ T),
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient (pseudoHuber (d := 2))
          (diagOcpStochasticIter M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H k ω)‖ ^ 2
          ∂fairCoinSeqMeasure) ≤ C / (T : ℝ)) ∧
    (∀ (T : ℕ) (hT : 1 ≤ T),
      let c_desc := (3 / 4 : ℝ) * ((α * 32) / 32) - diagOcpErrorCoeff 1 32 β₁
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂fairCoinSeqMeasure) ≤
        (f x_init - 1) / (c_desc * T) +
          (diagOcpNoiseCoeff 1 32 32 α β₁ / c_desc) * 1 ^ 2) ∧
    (∀ (T : ℕ) (hT : 1 ≤ T),
      let γ := (α * 32) / 32
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂fairCoinSeqMeasure) ≤
        (f x_init - 1 + diagOcpBoundedResidual 1 32 α β₁ 1 2 1 T) / (γ * T)) := by
  dsimp only
  set α : ℝ := 1 / 64
  set β₁ : ℝ := 1 / 1000
  set β₂ : ℝ := 999 / 1000
  set M : Matrix (Fin 2) (Fin 2) ℝ := α • 1
  set x_init : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set ζ : ℕ → FairCoinSeq → EuclideanSpace ℝ (Fin 2) := scaledRademacherNoise (d := 2)
  set ε : ℕ → FairCoinSeq → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
  set H : ℕ → FairCoinSeq → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ (32 : ℝ) • 1
  have hζ_norm_bd : ∀ k ω, ‖ζ k ω‖ = ((k : ℝ) + 1)⁻¹ ∧ 0 < ‖ζ k ω‖ ∧ ζ k ω ≠ 0 := by
    intro k ω
    have hnr := norm_scaledRademacherNoise (d := 2) k ω
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos : 0 < ‖ζ k ω‖ := by rw [hnr]; exact inv_pos.mpr hk_pos
    exact ⟨hnr, hpos, fun h0 ↦ by rw [h0, norm_zero] at hpos; exact hpos.false⟩
  have hζ_le1 : ∀ k ω, ‖ζ k ω‖ ≤ 1 := fun k ω ↦ by
    rw [(hζ_norm_bd k ω).1]
    exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])
  have hg_bd : ∀ k, 1 ≤ k → ∀ ω,
      ‖diagOcpStochasticGrad M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H k ω‖ ≤ 2 := by
    intro k _ ω
    rw [diagOcpStochasticGrad_def]
    have htri := norm_add_le
      (gradient (pseudoHuber (d := 2))
        (diagOcpStochasticIter M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H k ω))
      (ζ k ω)
    linarith [norm_gradient_pseudoHuber_le_one
      (diagOcpStochasticIter M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H k ω), hζ_le1 k ω]
  have hζ_sq : ∀ k, Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) fairCoinSeqMeasure := fun k ↦ by
    have hconst : (fun ω ↦ ‖ζ k ω‖ ^ 2) = fun _ ↦ (((k : ℝ) + 1)⁻¹) ^ 2 :=
      funext fun ω ↦ by rw [(hζ_norm_bd k ω).1]
    rw [hconst]
    exact integrable_const _
  have hζ_var : ∀ k, 1 ≤ k → ∫ ω, ‖ζ k ω‖ ^ 2 ∂fairCoinSeqMeasure ≤ 1 ^ 2 := fun k _ ↦ by
    rw [integral_norm_scaledRademacherNoise_sq (d := 2) k, one_pow]
    exact inv_le_one_of_one_le₀ (by
      have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      nlinarith)
  have hζ_past : ∀ j, 1 ≤ j → Measurable[pastCoinsSigma (j + 1)] (ζ j) := fun j _ ↦ by
    have hfn : ζ j = fun ω ↦ (rademacherCoord j ω / ((j : ℝ) + 1)) •
        WithLp.toLp 2 (Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne 2)⟩ (1 : ℝ)) :=
      funext (scaledRademacherNoise_def j)
    rw [hfn]
    exact ((measurable_rademacherCoord_pastCoinsSigma (Nat.lt_succ_self j)).div_const
      ((j : ℝ) + 1)).smul_const _
  have hhist_past : ∀ n : ℕ,
      diagOcpHistorySigma M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H n ≤ pastCoinsSigma (n + 1) :=
    diagOcpHistorySigma_le_pastCoinsSigma_succ M β₁ β₂ continuous_gradient_pseudoHuber.measurable
      x_init ζ H hζ_past (fun _ _ ↦ measurable_const)
  have hH_lo : ∀ j ω, 1 ≤ j → (H j ω - (32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    fun _ _ _ ↦ by simp [H, Matrix.PosSemidef.zero]
  have hH_hi : ∀ j ω, 1 ≤ j → ((32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - H j ω).PosSemidef :=
    fun _ _ _ ↦ by simp [H, Matrix.PosSemidef.zero]
  have hA3 : ∀ k, 1 ≤ k →
      Measurable[pastCoinsSigma k]
        (diagOcpStochasticIter M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H k) ∧
      Measurable[diagOcpHistorySigma M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H (k - 1)]
        (diagOcpStochasticIter M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H k) ∧
      diagOcpHistorySigma M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H (k - 1) ≤ pastCoinsSigma k ∧
      fairCoinSeqMeasure[ζ k | MeasurableSpace.comap
        (diagOcpStochasticIter M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H k) inferInstance]
          =ᵐ[fairCoinSeqMeasure] 0 ∧
      fairCoinSeqMeasure[ε k | MeasurableSpace.comap
        (diagOcpStochasticIter M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H k) inferInstance]
          =ᵐ[fairCoinSeqMeasure] 0 ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap (ζ k) inferInstance)
        (diagOcpHistorySigma M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H (k - 1))
        fairCoinSeqMeasure ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap (ε k) inferInstance)
        (diagOcpHistorySigma M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H (k - 1))
        fairCoinSeqMeasure := by
    intro k hk
    have hhist_le : diagOcpHistorySigma M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H (k - 1) ≤
        pastCoinsSigma k := by
      simpa [Nat.sub_add_cancel hk] using hhist_past (k - 1)
    have hx_hist : Measurable[diagOcpHistorySigma M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H
        (k - 1)] (diagOcpStochasticIter M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H k) := by
      simpa [Nat.sub_add_cancel hk] using
        measurable_diagOcpStochasticIter_succ_historySigma M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ
          H (k - 1)
    have hx_past : Measurable[pastCoinsSigma k]
        (diagOcpStochasticIter M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H k) :=
      hx_hist.mono hhist_le le_rfl
    let e₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne 2)⟩ (1 : ℝ))
    let v_k : EuclideanSpace ℝ (Fin 2) := ((k : ℝ) + 1)⁻¹ • e₀
    have hζ_eq : ζ k = fun ω ↦ rademacherCoord k ω • v_k := by
      funext ω
      dsimp only [ζ]
      rw [scaledRademacherNoise_def]
      change (rademacherCoord k ω / ((k : ℝ) + 1)) • e₀ =
        rademacherCoord k ω • (((k : ℝ) + 1)⁻¹ • e₀)
      rw [smul_smul, div_eq_mul_inv]
    have hζ_le : MeasurableSpace.comap (ζ k) inferInstance ≤
        MeasurableSpace.comap (rademacherCoord k) inferInstance := by
      rw [hζ_eq]
      change MeasurableSpace.comap ((fun s : ℝ ↦ s • v_k) ∘ rademacherCoord k) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_id.smul_const v_k).comap_le
    have hε_le : MeasurableSpace.comap (ε k) inferInstance ≤
        MeasurableSpace.comap (rademacherCoord k) inferInstance := by
      change MeasurableSpace.comap
        ((fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∘ rademacherCoord k) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_const.comap_le
    refine ⟨hx_past, hx_hist, hhist_le, ?_, Filter.EventuallyEq.of_eq MeasureTheory.condExp_zero,
      ProbabilityTheory.indep_of_indep_of_le (indep_rademacherCoord_pastCoinsSigma k) hζ_le
        hhist_le,
      ProbabilityTheory.indep_of_indep_of_le (indep_rademacherCoord_pastCoinsSigma k) hε_le
        hhist_le⟩
    rw [hζ_eq]
    exact condExp_rademacherCoord_smul_eq_zero hx_past.comap_le v_k
  have hA5 : ∀ k, 1 ≤ k → ∀ ω,
      ‖1 - M * diagOcpSecondMomentHat β₂ (fun j ↦ H j ω) k‖ < 1 := by
    intro k hk ω
    have hloD := posSemidef_diagOcpSecondMomentHat_sub (by norm_num : (0 : ℝ) ≤ β₂)
      (by norm_num : β₂ < 1) (fun j ↦ H j ω) hk (fun j hj _ ↦ hH_lo j ω hj)
    have hhiD := posSemidef_sub_diagOcpSecondMomentHat (by norm_num : (0 : ℝ) ≤ β₂)
      (by norm_num : β₂ < 1) (fun j ↦ H j ω) hk (fun j hj _ ↦ hH_hi j ω hj)
    obtain ⟨hn, hlt⟩ := norm_one_sub_smul_secondMomentHat_le (μ := (32 : ℝ)) (G_d := (32 : ℝ))
      (α := α) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hloD hhiD
    exact hn.trans_lt hlt
  have hclip32 : ∀ y : EuclideanSpace ℝ (Fin 2),
      clipDiagLower 32 (pseudoHuberDiagHessian y) = (32 : ℝ) • 1 :=
    clipDiagLower_pseudoHuberDiagHessian_eq_smul (by norm_num)
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    norm_gradient_pseudoHuber_one_one_sq, hζ_norm_bd, hclip32,
    fun k ω ↦ (hclip32 _).symm,
    ⟨differentiable_pseudoHuber, lipschitz_gradient_pseudoHuber, one_le_pseudoHuber⟩,
    ⟨norm_gradient_pseudoHuber_le_one, hg_bd,
      fun k hk ↦ ⟨hζ_sq k, by simpa using hζ_var k hk⟩,
      fun T _ ↦ sum_integral_norm_scaledRademacherNoise_sq_le_one (d := 2) T⟩,
    hA3, fun k hk ω ↦ ⟨hH_lo k ω hk, hH_hi k ω hk⟩, hA5, diagOcpErrorCoeff_benchmark_lt,
    diagOcp_min_grad_norm_sq_inv_T_rate
      (L := (1 : ℝ)) (f_star := (1 : ℝ)) (μ := (32 : ℝ)) (G_d := (32 : ℝ))
      (α := α) (β₁ := β₁) (β₂ := β₂) (S_ζ := (1 : ℝ))
      zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one
      differentiable_pseudoHuber lipschitz_gradient_pseudoHuber one_le_pseudoHuber
      x_init ζ H (fun j ↦ measurable_scaledRademacherNoise (d := 2) j) (fun _ ↦ measurable_const)
      (fun T _ ↦ sum_integral_norm_scaledRademacherNoise_sq_le_one (d := 2) T)
      hζ_sq hH_lo hH_hi diagOcpErrorCoeff_benchmark_lt,
    fun T hT ↦ diagOcp_min_grad_norm_sq_neighborhood_bound
      (L := (1 : ℝ)) (f_star := (1 : ℝ)) (μ := (32 : ℝ)) (G_d := (32 : ℝ))
      (α := α) (β₁ := β₁) (β₂ := β₂) (σ_g := (1 : ℝ))
      zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      differentiable_pseudoHuber lipschitz_gradient_pseudoHuber one_le_pseudoHuber
      x_init ζ H (fun j ↦ measurable_scaledRademacherNoise (d := 2) j) (fun _ ↦ measurable_const)
      hζ_var hζ_sq hH_lo hH_hi diagOcpErrorCoeff_benchmark_lt hT,
    fun T hT ↦ diagOcp_bounded_grad_telescoping_bound
      (L := (1 : ℝ)) (f_star := (1 : ℝ)) (μ := (32 : ℝ)) (G_d := (32 : ℝ))
      (α := α) (β₁ := β₁) (β₂ := β₂) (H_grad := (1 : ℝ)) (H_g := (2 : ℝ)) (σ_g := (1 : ℝ))
      zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      zero_le_one (by norm_num) zero_le_one
      differentiable_pseudoHuber lipschitz_gradient_pseudoHuber one_le_pseudoHuber
      norm_gradient_pseudoHuber_le_one x_init ζ H
      (fun j ↦ measurable_scaledRademacherNoise (d := 2) j) (fun _ ↦ measurable_const)
      (fun j ω hj ↦ hg_bd j hj ω) hζ_var hζ_sq hH_lo hH_hi hT⟩

/-- **Joint intended-domain non-vacuity witness for the sharpened `(A3)` unbiased-noise
convergence rate on `EuclideanSpace ℝ (Fin 2)`**: on the same non-degenerate `Fin 2` benchmark
(`α = 1 / 64`, `β₁ = 1 / 1000`, `β₂ = 999 / 1000`, `f = pseudoHuber`, `x_init = (1, 1)`,
`ζ = scaledRademacherNoise`, `H = 32 I`), verifies `(A3)` conditional unbiasedness
`𝔼[ζ_k | diagOcpHistorySigma ... (k - 1) ⊔ ⨆ j ∈ Icc 1 k, σ(H_j)] = 0` a.e., curvature-momentum
dominance `diagOcpErrorCoeff 1 32 (1 / 1000) < ((1 / 64 : ℝ) * 32) / 32`, the expected
gradient-sum inequality `diagOcp_expected_grad_sum_le_of_unbiased`, and the sharpened `(A3)`
`O(1 / T)` rate `diagOcp_min_grad_norm_sq_unbiased_inv_T_rate`. -/
theorem intended_domain_diagOcp_unbiased_inv_T_witness_fin2 :
    let α : ℝ := 1 / 64
    let β₁ : ℝ := 1 / 1000
    let β₂ : ℝ := 999 / 1000
    let M : Matrix (Fin 2) (Fin 2) ℝ := α • 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := pseudoHuber
    let x_init : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ζ : ℕ → FairCoinSeq → EuclideanSpace ℝ (Fin 2) := scaledRademacherNoise (d := 2)
    let H : ℕ → FairCoinSeq → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ (32 : ℝ) • 1
    let x := diagOcpStochasticIter M β₁ β₂ f x_init ζ H
    let histSigma := diagOcpHistorySigma M β₁ β₂ f x_init ζ H
    (∀ k, 1 ≤ k →
      fairCoinSeqMeasure[ζ k | histSigma (k - 1) ⊔
        ⨆ j ∈ Finset.Icc 1 k, MeasurableSpace.comap (H j) inferInstance] =ᵐ[fairCoinSeqMeasure]
        0) ∧
    diagOcpErrorCoeff 1 32 (1 / 1000) < ((1 / 64 : ℝ) * 32) / 32 ∧
    (∀ (T : ℕ) (hT : 1 ≤ T),
      let c_desc := (α * 32) / 32 - diagOcpErrorCoeff 1 32 β₁
      c_desc * ((T : ℝ) * (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
          (fun k ↦ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂fairCoinSeqMeasure)) ≤
        (f x_init - 1) +
          diagOcpUnbiasedNoiseCoeff 1 32 β₁ *
            ∑ k ∈ Finset.Icc 1 T, ∫ ω, ‖ζ k ω‖ ^ 2 ∂fairCoinSeqMeasure) ∧
    (∃ C > 0, ∀ (T : ℕ) (hT : 1 ≤ T),
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient (pseudoHuber (d := 2))
          (diagOcpStochasticIter M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H k ω)‖ ^ 2
          ∂fairCoinSeqMeasure) ≤ C / (T : ℝ)) := by
  dsimp only
  set α : ℝ := 1 / 64
  set β₁ : ℝ := 1 / 1000
  set β₂ : ℝ := 999 / 1000
  set M : Matrix (Fin 2) (Fin 2) ℝ := α • 1
  set x_init : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set ζ : ℕ → FairCoinSeq → EuclideanSpace ℝ (Fin 2) := scaledRademacherNoise (d := 2)
  set H : ℕ → FairCoinSeq → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ (32 : ℝ) • 1
  have hζ_past : ∀ j, 1 ≤ j → Measurable[pastCoinsSigma (j + 1)] (ζ j) := fun j _ ↦ by
    have hfn : ζ j = fun ω ↦ (rademacherCoord j ω / ((j : ℝ) + 1)) •
        WithLp.toLp 2 (Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne 2)⟩ (1 : ℝ)) :=
      funext (scaledRademacherNoise_def j)
    rw [hfn]
    exact ((measurable_rademacherCoord_pastCoinsSigma (Nat.lt_succ_self j)).div_const
      ((j : ℝ) + 1)).smul_const _
  have hhist_past : ∀ n : ℕ,
      diagOcpHistorySigma M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H n ≤ pastCoinsSigma (n + 1) :=
    diagOcpHistorySigma_le_pastCoinsSigma_succ M β₁ β₂ continuous_gradient_pseudoHuber.measurable
      x_init ζ H hζ_past (fun _ _ ↦ measurable_const)
  have hζ_cond : ∀ k, 1 ≤ k →
      fairCoinSeqMeasure[ζ k |
        diagOcpHistorySigma M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H (k - 1) ⊔
          ⨆ j ∈ Finset.Icc 1 k, MeasurableSpace.comap (H j) inferInstance] =ᵐ[fairCoinSeqMeasure]
        0 := by
    intro k hk
    have hhist_le : diagOcpHistorySigma M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H (k - 1) ≤
        pastCoinsSigma k := by
      simpa [Nat.sub_add_cancel hk] using hhist_past (k - 1)
    have hH_bot : (⨆ j ∈ Finset.Icc 1 k, MeasurableSpace.comap (H j) inferInstance) = ⊥ := by
      refine le_antisymm ?_ bot_le
      exact iSup₂_le fun j _ ↦ (measurable_const : Measurable[⊥] (H j)).comap_le
    have hjoin_le :
        diagOcpHistorySigma M β₁ β₂ (pseudoHuber (d := 2)) x_init ζ H (k - 1) ⊔
          (⨆ j ∈ Finset.Icc 1 k, MeasurableSpace.comap (H j) inferInstance) ≤
          pastCoinsSigma k := by
      rw [hH_bot, sup_bot_eq]
      exact hhist_le
    let e₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne 2)⟩ (1 : ℝ))
    let v_k : EuclideanSpace ℝ (Fin 2) := ((k : ℝ) + 1)⁻¹ • e₀
    have hζ_eq : ζ k = fun ω ↦ rademacherCoord k ω • v_k := by
      funext ω
      dsimp only [ζ]
      rw [scaledRademacherNoise_def]
      change (rademacherCoord k ω / ((k : ℝ) + 1)) • e₀ =
        rademacherCoord k ω • (((k : ℝ) + 1)⁻¹ • e₀)
      rw [smul_smul, div_eq_mul_inv]
    rw [hζ_eq]
    exact condExp_rademacherCoord_smul_eq_zero hjoin_le v_k
  have hdom : diagOcpErrorCoeff 1 32 (1 / 1000) < ((1 / 64 : ℝ) * 32) / 32 := by
    linarith [diagOcpErrorCoeff_benchmark_lt]
  have hζ_sq : ∀ k, Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) fairCoinSeqMeasure := fun k ↦ by
    have hconst : (fun ω ↦ ‖ζ k ω‖ ^ 2) = fun _ ↦ (((k : ℝ) + 1)⁻¹) ^ 2 :=
      funext fun ω ↦ by rw [norm_scaledRademacherNoise (d := 2) k ω]
    rw [hconst]
    exact integrable_const _
  have hH_lo : ∀ j ω, 1 ≤ j →
      (H j ω - (32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    fun _ _ _ ↦ by simp [H, Matrix.PosSemidef.zero]
  have hH_hi : ∀ j ω, 1 ≤ j →
      ((32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - H j ω).PosSemidef :=
    fun _ _ _ ↦ by simp [H, Matrix.PosSemidef.zero]
  refine ⟨hζ_cond, hdom, fun T hT ↦ ?_, ?_⟩
  · exact diagOcp_expected_grad_sum_le_of_unbiased
      (L := (1 : ℝ)) (f_star := (1 : ℝ)) (μ := (32 : ℝ)) (G_d := (32 : ℝ))
      (α := α) (β₁ := β₁) (β₂ := β₂)
      zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      differentiable_pseudoHuber lipschitz_gradient_pseudoHuber one_le_pseudoHuber
      x_init ζ H (fun j ↦ measurable_scaledRademacherNoise (d := 2) j) (fun _ ↦ measurable_const)
      hζ_sq hH_lo hH_hi hζ_cond hdom hT
  · exact diagOcp_min_grad_norm_sq_unbiased_inv_T_rate
      (L := (1 : ℝ)) (f_star := (1 : ℝ)) (μ := (32 : ℝ)) (G_d := (32 : ℝ))
      (α := α) (β₁ := β₁) (β₂ := β₂) (S_ζ := (1 : ℝ))
      zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one
      differentiable_pseudoHuber lipschitz_gradient_pseudoHuber one_le_pseudoHuber
      x_init ζ H (fun j ↦ measurable_scaledRademacherNoise (d := 2) j) (fun _ ↦ measurable_const)
      (fun T _ ↦ sum_integral_norm_scaledRademacherNoise_sq_le_one (d := 2) T)
      hζ_sq hH_lo hH_hi hζ_cond hdom

/-! ### Section 3-to-4 visual localization CNN and Diag-OCP optimization bridge -/

section VisualLocalizationBridge

/-- Exact numerical evaluation `visualLocalizationParamDim = 89378` derived from the layer-by-layer
parameter decomposition. -/
theorem visualLocalizationParamDim_eq_num : visualLocalizationParamDim = 89378 :=
  visualLocalizationParamDim_eq.trans (by norm_num)

/-- Non-emptiness (`[NeZero visualLocalizationParamDim]`) of the `89,378`-dimensional CNN Euclidean
parameter space. -/
instance instNeZeroVisualLocalizationParamDim : NeZero visualLocalizationParamDim :=
  ⟨by rw [visualLocalizationParamDim_eq_num]; omega⟩

/-- Closed-loop Diag-OCP parameter trajectory on the `89,378`-dimensional Euclidean CNN parameter
space `EuclideanSpace ℝ (Fin visualLocalizationParamDim)`, initialized at
`visualLocalizationParamEquiv netInit` with lower-clipped diagonal Hessian estimates
`clipDiagLower μ (hessRaw j θ)`. -/
@[expose] noncomputable def visualLocalizationDiagOcpIter
    (M : Matrix (Fin visualLocalizationParamDim) (Fin visualLocalizationParamDim) ℝ)
    (β₁ β₂ μ : ℝ) (netInit : VisualLocalizationCNN)
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin visualLocalizationParamDim) →
      EuclideanSpace ℝ (Fin visualLocalizationParamDim))
    (hessRaw : ℕ → EuclideanSpace ℝ (Fin visualLocalizationParamDim) →
      Matrix (Fin visualLocalizationParamDim) (Fin visualLocalizationParamDim) ℝ)
    (k : ℕ) : EuclideanSpace ℝ (Fin visualLocalizationParamDim) :=
  (diagOcpFeedback M β₁ β₂ (visualLocalizationParamEquiv netInit) gradOracle
    (fun j θ ↦ clipDiagLower μ (hessRaw j θ)) k).1

/-- Definitional expansion of `visualLocalizationDiagOcpIter`. -/
theorem visualLocalizationDiagOcpIter_def
    (M : Matrix (Fin visualLocalizationParamDim) (Fin visualLocalizationParamDim) ℝ)
    (β₁ β₂ μ : ℝ) (netInit : VisualLocalizationCNN)
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin visualLocalizationParamDim) →
      EuclideanSpace ℝ (Fin visualLocalizationParamDim))
    (hessRaw : ℕ → EuclideanSpace ℝ (Fin visualLocalizationParamDim) →
      Matrix (Fin visualLocalizationParamDim) (Fin visualLocalizationParamDim) ℝ)
    (k : ℕ) :
    visualLocalizationDiagOcpIter M β₁ β₂ μ netInit gradOracle hessRaw k =
      (diagOcpFeedback M β₁ β₂ (visualLocalizationParamEquiv netInit) gradOracle
        (fun j θ ↦ clipDiagLower μ (hessRaw j θ)) k).1 := rfl

/-- **End-to-end Section 3-to-4 visual localization Diag-OCP bridge**: instantiates
`visualLocalizationObjective` on `EuclideanSpace ℝ (Fin visualLocalizationParamDim)` alongside
`visualLocalizationDiagOcpIter`, establishing global lower-boundedness by `f^* = 0`, exact
parameter-equivalence initialization, stream-trajectory equivalence with `diagOcpTraj`, clipped
second-moment spectral bounds and contraction `‖1 - (α • 1) * D̂_k‖ ≤ 1 - α * μ < 1`, and
closed-form parameter and decoupled weight-decay updates on the `89,378`-parameter CNN space. -/
theorem visualLocalization_diagOcp_bridge {batch : ℕ} (ε p : ℝ)
    (masks : VisualLocalizationMask batch)
    (inputs : Fin batch → Fin 128 → Fin 128 → Fin 3 → ℝ)
    (targets : Fin batch → Fin 2 → ℝ)
    {μ G_d α β₁ β₂ : ℝ} (hμ : 0 < μ) (hG : 0 < G_d) (hμG : μ ≤ G_d)
    (hα₀ : 0 < α) (hαG : α ≤ 1 / G_d) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (netInit : VisualLocalizationCNN)
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin visualLocalizationParamDim) →
      EuclideanSpace ℝ (Fin visualLocalizationParamDim))
    (hessRaw : ℕ → EuclideanSpace ℝ (Fin visualLocalizationParamDim) →
      Matrix (Fin visualLocalizationParamDim) (Fin visualLocalizationParamDim) ℝ)
    (hH_hi : ∀ j θ i, hessRaw j θ i i ≤ G_d) :
    let M : Matrix (Fin visualLocalizationParamDim) (Fin visualLocalizationParamDim) ℝ := α • 1
    let θ := visualLocalizationDiagOcpIter M β₁ β₂ μ netInit gradOracle hessRaw
    let g := fun j ↦ gradOracle j (θ j)
    let H := fun j ↦ clipDiagLower μ (hessRaw j (θ j))
    (∀ θ' : EuclideanSpace ℝ (Fin visualLocalizationParamDim),
      0 ≤ visualLocalizationObjective ε p masks inputs targets θ') ∧
    (∀ k : ℕ, 0 ≤ visualLocalizationObjective ε p masks inputs targets (θ k)) ∧
    visualLocalizationParamEquiv.symm (θ 0) = netInit ∧
    visualLocalizationParamEquiv.symm (θ 1) = netInit ∧
    (∀ k : ℕ, θ k = diagOcpTraj M β₁ β₂ (visualLocalizationParamEquiv netInit) g H k) ∧
    (∀ k, 1 ≤ k →
      (diagOcpSecondMomentHat β₂ H k - μ • 1).PosSemidef ∧
      (G_d • 1 - diagOcpSecondMomentHat β₂ H k).PosSemidef ∧
      ‖1 - M * diagOcpSecondMomentHat β₂ H k‖ ≤ 1 - α * μ ∧
      1 - α * μ < 1 ∧
      θ (k + 1) = θ k - Matrix.toEuclideanLin
        (diagOcpGamma M (diagOcpSecondMomentHat β₂ H k) k) (diagOcpFirstMomentHat β₁ g k) ∧
      ∀ lam : ℝ,
        diagOcpWeightDecayStep α lam M (diagOcpSecondMomentHat β₂ H k)
            (diagOcpFirstMomentHat β₁ g k) (θ k) k =
          ((1 - α * lam) • θ k) - Matrix.toEuclideanLin
            (diagOcpGamma M (diagOcpSecondMomentHat β₂ H k) k) (diagOcpFirstMomentHat β₁ g k)) := by
  dsimp only
  set M : Matrix (Fin visualLocalizationParamDim) (Fin visualLocalizationParamDim) ℝ := α • 1
  set θ := visualLocalizationDiagOcpIter M β₁ β₂ μ netInit gradOracle hessRaw
  set g := fun j ↦ gradOracle j (θ j)
  set H := fun j ↦ clipDiagLower μ (hessRaw j (θ j))
  have htraj : ∀ k : ℕ, θ k = diagOcpTraj M β₁ β₂ (visualLocalizationParamEquiv netInit) g H k :=
    fun k ↦ diagOcpFeedback_traj_eq M β₁ β₂ (visualLocalizationParamEquiv netInit) gradOracle
      (fun j y ↦ clipDiagLower μ (hessRaw j y)) k
  have hθ0 : visualLocalizationParamEquiv.symm (θ 0) = netInit := by
    rw [htraj 0, diagOcpTraj_zero, LinearEquiv.symm_apply_apply]
  have hθ1 : visualLocalizationParamEquiv.symm (θ 1) = netInit := by
    rw [htraj 1, diagOcpTraj_one, LinearEquiv.symm_apply_apply]
  refine ⟨visualLocalizationObjective_nonneg ε p masks inputs targets,
    fun k ↦ visualLocalizationObjective_nonneg ε p masks inputs targets (θ k),
    hθ0, hθ1, htraj, fun k hk ↦ ?_⟩
  have hlo : (diagOcpSecondMomentHat β₂ H k - μ • 1).PosSemidef :=
    posSemidef_diagOcpSecondMomentHat_sub hβ₂₀ hβ₂₁ H hk
      fun j _ _ ↦ posSemidef_clipDiagLower_sub (hessRaw j (θ j))
  have hhi : (G_d • 1 - diagOcpSecondMomentHat β₂ H k).PosSemidef :=
    posSemidef_sub_diagOcpSecondMomentHat hβ₂₀ hβ₂₁ H hk
      fun j _ _ ↦ posSemidef_sub_clipDiagLower hμG (hH_hi j (θ j))
  obtain ⟨hcontr, hlt1⟩ := norm_one_sub_smul_secondMomentHat_le hμ hG hα₀ hαG hlo hhi
  have hnorm_lt : ‖1 - M * diagOcpSecondMomentHat β₂ H k‖ < 1 := hcontr.trans_lt hlt1
  have hstep : θ (k + 1) = θ k - Matrix.toEuclideanLin
      (diagOcpGamma M (diagOcpSecondMomentHat β₂ H k) k) (diagOcpFirstMomentHat β₁ g k) := by
    rcases k with _ | m; · omega
    rw [htraj (m + 2), diagOcpTraj_succ_succ, ← htraj (m + 1),
      diagOcpDir_eq_diagOcpGamma hnorm_lt]
  refine ⟨hlo, hhi, hcontr, hlt1, hstep, fun lam ↦ ?_⟩
  rw [diagOcpWeightDecayStep_apply, diagOcpDir_eq_diagOcpGamma hnorm_lt]

/-- Concrete simulation-regime instantiation of `visualLocalization_diagOcp_bridge` on
`benchmarkLocalizationCNN` and `benchmarkImageBatch` (`\alpha = 0.05`, `\beta_1 = 0.9`,
`\beta_2 = 0.999`, `\lambda = 0.008`, `\mu = 0.001`, `p = 0.3`, `\varepsilon = 10^{-5}`),
verifying non-zero `89,378`-dimensional parameter initialization, non-degenerate sample
differentiation, contraction `≤ 19999 / 20000 < 1`, and well-defined closed-form Diag-OCP and
weight-decay steps. -/
theorem visualLocalization_benchmark_diagOcp_instantiation
    (targets : Fin 2 → Fin 2 → ℝ)
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin visualLocalizationParamDim) →
      EuclideanSpace ℝ (Fin visualLocalizationParamDim)) :
    let α : ℝ := 1 / 20
    let β₁ : ℝ := 9 / 10
    let β₂ : ℝ := 999 / 1000
    let lam : ℝ := 8 / 1000
    let μ : ℝ := 1 / 1000
    let ε : ℝ := 1 / 100000
    let p : ℝ := 3 / 10
    let M : Matrix (Fin visualLocalizationParamDim) (Fin visualLocalizationParamDim) ℝ := α • 1
    let θ := visualLocalizationDiagOcpIter M β₁ β₂ μ benchmarkLocalizationCNN gradOracle
      (fun _ y ↦ pseudoHuberDiagHessian y)
    let g := fun j ↦ gradOracle j (θ j)
    let H := fun j ↦ clipDiagLower μ (pseudoHuberDiagHessian (θ j))
    θ 1 ≠ 0 ∧
    (visualLocalizationParamEquiv.symm (θ 1)).forward ε p (.keepAll 2) benchmarkImageBatch 0 ≠
      (visualLocalizationParamEquiv.symm (θ 1)).forward ε p (.keepAll 2) benchmarkImageBatch 1 ∧
    (∀ k : ℕ,
      0 ≤ visualLocalizationObjective ε p (.keepAll 2) benchmarkImageBatch targets (θ k)) ∧
    (∀ k, 1 ≤ k →
      ‖1 - M * diagOcpSecondMomentHat β₂ H k‖ ≤ 19999 / 20000 ∧
      diagOcpWeightDecayStep α lam M (diagOcpSecondMomentHat β₂ H k)
          (diagOcpFirstMomentHat β₁ g k) (θ k) k =
        (9996 / 10000 : ℝ) • θ k - Matrix.toEuclideanLin
          (diagOcpGamma M (diagOcpSecondMomentHat β₂ H k) k) (diagOcpFirstMomentHat β₁ g k)) := by
  dsimp only
  obtain ⟨_, hobj, _, hθ1, htraj, hsteps⟩ :=
    visualLocalization_diagOcp_bridge (batch := 2) (1 / 100000) (3 / 10)
      (.keepAll 2) benchmarkImageBatch targets
      (μ := 1 / 1000) (G_d := 1) (α := 1 / 20) (β₁ := 9 / 10) (β₂ := 999 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) benchmarkLocalizationCNN gradOracle (fun _ y ↦ pseudoHuberDiagHessian y)
      (fun _ y i ↦ (pseudoHuberDiagHessian_diag_mem_Ioc y i).2)
  refine ⟨by rw [htraj 1, diagOcpTraj_one]; exact visualLocalizationParamEquiv_benchmark_ne_zero,
    by rw [hθ1]; exact benchmarkLocalizationCNN_forward_distinguishes (by norm_num) (by norm_num),
    hobj, fun k hk ↦ ?_⟩
  obtain ⟨_, _, hcontr, _, _, hwd⟩ := hsteps k hk
  refine ⟨hcontr.trans_eq (by norm_num), ?_⟩
  have hwd_lam := hwd (8 / 1000)
  have hcoeff : (1 : ℝ) - (1 / 20) * (8 / 1000) = 9996 / 10000 := by norm_num
  rwa [hcoeff] at hwd_lam

end VisualLocalizationBridge

end Papers.arxiv_2511_04232
