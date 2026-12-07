module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Chung-Yiu Yau, Hoi-To Wai,
   "Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents",
   arXiv:2209.03811 (v1), https://arxiv.org/abs/2209.03811. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03811.TimeVarying

import Papers.arxiv_2209_03811.ErrataConvergence
import Papers.arxiv_2209_03811.Examples

/-!
# Counterexamples for Appendix F Time-Varying Graph Bounds (`arXiv:2209.03811v1`)

Formal counterexamples refuting the literal source inequalities in Appendix F (`L1304--1525`) of
Qiang Li, Chung-Yiu Yau, and Hoi-To Wai, *Multi-agent Performative Prediction with Greedy Deployment
and Consensus Seeking Agents* (`arXiv:2209.03811v1`, 2022-09-08).

## Main declarations

* `Papers.arxiv_2209_03811.erratum_appendixF_lemDescent2`: refutes the literal `Lemma 8`
  (`main.tex:1304-1306`) bound missing a factor `B` in `2 B^2 σ^2 / n`.
* `Papers.arxiv_2209_03811.erratum_appendixF_stepBound_L1390`: refutes the unscaled `B`-term
  norm-sum Cauchy--Schwarz step (`main.tex:1390`).
* `Papers.arxiv_2209_03811.erratum_appendixF_lemConsens2`: refutes the literal `Lemma 9`
  (`main.tex:1352-1362`) bound on a `2`-agent `100`-periodic `IsBConnectedMixing`
  trajectory at `t = 100`.
* `Papers.arxiv_2209_03811.erratum_appendixF_lhs_L1482`,
  `Papers.arxiv_2209_03811.erratum_appendixF_stepBound_L1489`,
  `Papers.arxiv_2209_03811.erratum_appendixF_contraction_L1523`: refute the literal Appendix F
  block Lyapunov algebraic bounds (`main.tex:1482-1486`, `1489-1491`, and `1523` under both
  `repairedC1` and `paperC1`).

## Source correspondence

* Appendix F (`main.tex:1304-1525`): `Lemma 8`, `Lemma 9`, and `main.tex:1390`, `1482-1525`.
-/

public section

open Filter Finset Function Matrix MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MeasureTheory NNReal
  ProbabilityTheory Topology

namespace Papers.arxiv_2209_03811

section ErratumAppendixF

private lemma finset_sum_range_sq (m : ℕ) :
    ∑ k ∈ Finset.range m, (k : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Erratum 4a (`lem:descent2`, `L1306`)**: the literal Appendix F block descent bound omits a
factor of `B` in `\frac{2 B \sigma^2}{n} \gamma_{t+1}^2` (iterating `B` steps sums `B` copies
of `\frac{2 B \sigma^2}{n} \gamma^2`, giving `\frac{2 B^2 \sigma^2}{n}`). On the `1`-agent
Gaussian trajectory (`B = 3, t = 3, μ = L = 10⁻³, v = 10⁶, σ = 1, γ = 10⁻⁴, θ₀ = 0`), all
hypotheses hold while `Tprm(4, 6) > (1 - μ̃ γ)^3 Tprm(1, 3) + 2 B σ^2 γ^2 / n`. -/
theorem erratum_appendixF_lemDescent2 :
    ∃ (P : Measure (ℕ → Fin 1 → ℝ)) (_hP : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 1 → ℝ)))
      (W : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (γ : ℕ → ℝ)
      (D : Fin 1 → EuclideanSpace ℝ (Fin 1) → Measure ℝ)
      (ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (θ : ℕ → Fin 1 → (ℕ → Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1))
      (Zrv : ℕ → Fin 1 → (ℕ → Fin 1 → ℝ) → ℝ)
      (μ L σ δ : ℝ) (ε : Fin 1 → ℝ) (θps : EuclideanSpace ℝ (Fin 1)),
      HasExpectedGradient D ℓ g ∧
        IsExpectedStronglyConvex D ℓ μ ∧
        IsJointlySmoothLoss L ℓ g ∧
        IsAgentSensitive D ε ∧
        HasLinearGrowthSecondMoment D g θps σ ∧
        IsDsgdGdTrajectory P ℱ W γ D g θ Zrv ∧
        avgExpectedGrad D g θps θps = 0 ∧
        0 < δ ∧
        avgSensitivity ε ≤ μ / ((1 + δ) * L) ∧
        (∀ s, W s ∈ doublyStochastic ℝ (Fin 1)) ∧
        (∀ j ≥ 1, 0 ≤ γ j ∧ γ (j + 1) ≤ γ j) ∧
        (∀ j ≥ 1, γ j ≤ effStrongConvexity μ L δ (avgSensitivity ε) /
          lyapC2 L σ 1 (maxSensitivity ε)) ∧
        (let B : ℕ := 3
        let t : ℕ := 3
        let Tprm := fun (m k : ℕ) ↦ ∑ s ∈ Finset.Icc m k,
          ∫ ω, ‖avgIterate (fun i ↦ θ s i ω) - θps‖ ^ 2 ∂P
        let Prm := fun (m k : ℕ) ↦ ∑ s ∈ Finset.Icc m k,
          ∫ ω, ‖consensusError (fun i ↦ θ s i ω)‖ ^ 2 ∂P
        ¬ (Tprm (t + 1) (t + B) ≤
            (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + B)) ^ B *
                Tprm (t - B + 1) t +
              (2 * (B : ℝ) * σ ^ 2 / 1) * γ (t + 1) ^ 2 +
              (B : ℝ) * (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * γ (t + 1) / 1 +
                lyapC2 L σ 1 (maxSensitivity ε) * γ (t + 1) ^ 2 / 1) *
                (Prm (t - B + 1) t + Prm (t + 1) (t + B)))) := by
  let M : ℝ := 1 / 1000
  let v : ℝ≥0 := ⟨10 ^ 6, by norm_num⟩
  let P := gaussianMeanMeasure 1 v
  let ℱ := gaussianNoiseFiltration 1
  let W : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let γ : ℕ → ℝ := fun _ ↦ 1 / 10000
  let zbar : Fin 1 → ℝ := ![0]
  let ε : Fin 1 → ℝ := ![1 / 4]
  let D := gaussianMeanDist 1 1 zbar ε v
  let ℓ := gaussianMeanLoss 1 M
  let g := gaussianMeanGrad 1 M
  let θ₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![0]
  let θ := gaussianMeanTheta 1 1 W γ M zbar ε θ₀
  let Zrv := gaussianMeanSample 1 1 W γ M zbar ε θ₀
  have hM : 0 < M := by norm_num [M]
  have hε_pos : ∀ i : Fin 1, 0 < ε i := fun _ ↦ by norm_num [ε]
  obtain ⟨hgrad, hsc, hsmooth, hsens, hmom_raw⟩ :=
    gaussianMean_assumptions (d := 1) (n := 1) hM zbar hε_pos v 0
  have hsqrt_v : Real.sqrt (v : ℝ) = 1000 := by
    have hv : (v : ℝ) = (1000 : ℝ) ^ 2 := by change (10 ^ 6 : ℝ) = _; norm_num
    rw [hv, Real.sqrt_sq (by norm_num)]
  have hmom : HasLinearGrowthSecondMoment D g 0 1 := by
    rwa [hsqrt_v, show M * (1000 : ℝ) = 1 by norm_num [M]] at hmom_raw
  have htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv :=
    isDsgdGdTrajectory_gaussianMean W γ M zbar ε v θ₀
  have havg_ε : avgSensitivity ε = 1 / 4 := by
    rw [avgSensitivity_def, Fin.sum_univ_one]
    norm_num [ε]
  have hmax_ε : maxSensitivity ε = 1 / 4 := by
    rw [maxSensitivity_def]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
      fin_cases i; norm_num [ε]) (Finset.le_sup' ε (Finset.mem_univ (0 : Fin 1)))
  have hθps : avgExpectedGrad D g 0 0 = 0 := by
    rw [gaussianMean_fixedPt_iff (d := 1) (n := 1) hM zbar (by norm_num [havg_ε]) v 0]
    simp [zbar]
  have hμt : effStrongConvexity M M 1 (avgSensitivity ε) = 1 / 2000 := by
    rw [effStrongConvexity_def, havg_ε]
    norm_num [M]
  have hc2 : lyapC2 M 1 1 (maxSensitivity ε) = 4 + 25 / 4 * M ^ 2 := by
    rw [lyapC2_def, hmax_ε]
    ring
  let X : ℕ → (ℕ → Fin 1 → ℝ) → ℝ := fun k ω ↦ θ k 0 ω 0
  have hX_sm : ∀ k, StronglyMeasurable[ℱ k] (X k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_stronglyMeasurable (htraj.1 k 0)
  have hX_mem : ∀ k, MemLp (X k) 2 P := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' (htraj.2.1 k 0)
  let a : ℝ := 1 - 3 / (4 * 10 ^ 7 : ℝ)
  have hX_step : ∀ k ω, X (k + 1) ω = a * X k ω + (1 / 10 ^ 7 : ℝ) * ω k 0 := by
    intro k ω
    have h := gaussianMeanTheta_succ 1 1 W γ M zbar ε θ₀ k 0 ω
    have hZ := gaussianMeanSample_succ 1 1 W γ M zbar ε θ₀ k 0 ω
    dsimp [X, θ]
    rw [h, hZ, gaussianMeanGrad_def]
    simp only [Fin.sum_univ_one, Fin.isValue, W, Matrix.one_apply_eq, one_smul,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
      mul_one, zbar, Matrix.cons_val_zero, ε, zero_add]
    dsimp [a, γ, M]
    ring
  have hX_rec : ∀ k, ∫ ω, (X (k + 1) ω) ^ 2 ∂P =
      a ^ 2 * ∫ ω, (X k ω) ^ 2 ∂P + (1 / 10 ^ 8 : ℝ) := by
    intro k
    let η : (ℕ → Fin 1 → ℝ) → ℝ := fun ω ↦ (1 / 10 ^ 7 : ℝ) * ω k 0
    have hη_mem : MemLp η 2 P := (gaussianMeanMeasure_memLp_coord v k 0).const_mul (1 / 10 ^ 7 : ℝ)
    have hXsq : Integrable (fun ω ↦ (a * X k ω) ^ 2) P :=
      ((hX_mem k).const_mul a).integrable_sq
    have hηsq : Integrable (fun ω ↦ (η ω) ^ 2) P := hη_mem.integrable_sq
    have hsum_sq : Integrable (fun ω ↦ (a * X k ω) ^ 2 + (η ω) ^ 2) P := hXsq.add hηsq
    have hcross : Integrable (fun ω ↦ 2 * a * (1 / 10 ^ 7 : ℝ) * (X k ω * ω k 0)) P :=
      ((hX_mem k).integrable_mul (gaussianMeanMeasure_memLp_coord v k 0)).const_mul _
    have hexp : (fun ω ↦ (X (k + 1) ω) ^ 2) = fun ω ↦
        ((a * X k ω) ^ 2 + (η ω) ^ 2) + 2 * a * (1 / 10 ^ 7 : ℝ) * (X k ω * ω k 0) := by
      ext ω
      rw [hX_step k ω]
      dsimp [η]
      ring
    have hcross_z : ∫ ω, 2 * a * (1 / 10 ^ 7 : ℝ) * (X k ω * ω k 0) ∂P = 0 := by
      rw [integral_const_mul,
        gaussianMeanMeasure_integral_mul_filtration_zero v k (hX_sm k) (hX_mem k) 0, mul_zero]
    rw [hexp, integral_add hsum_sq hcross, integral_add hXsq hηsq, hcross_z, add_zero]
    have ha2 : ∫ ω, (a * X k ω) ^ 2 ∂P = a ^ 2 * ∫ ω, (X k ω) ^ 2 ∂P := by
      simp_rw [mul_pow, integral_const_mul]
    have hη2 : ∫ ω, (η ω) ^ 2 ∂P = (1 / 10 ^ 8 : ℝ) := by
      have heq : (fun ω ↦ (η ω) ^ 2) = fun ω ↦ (1 / 10 ^ 7 : ℝ) ^ 2 * (ω k 0) ^ 2 := by
        ext ω
        dsimp [η]
        ring
      have hv : (v : ℝ) = 10 ^ 6 := rfl
      rw [heq, integral_const_mul, gaussianMeanMeasure_integral_sq_coord, hv]
      norm_num
    rw [ha2, hη2]
  have hE_eq : ∀ k, ∫ ω, ‖avgIterate (fun i ↦ θ k i ω) - 0‖ ^ 2 ∂P =
      ∫ ω, (X k ω) ^ 2 ∂P := fun k ↦ by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, avgIterate_def, Nat.cast_one,
      inv_one, one_smul, Real.norm_eq_abs, sq_abs]
    rfl
  have hce_zero : ∀ k, ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P = 0 := fun k ↦ by
    have hpw : ∀ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 = 0 := fun ω ↦ by
      rw [norm_consensusError_sq, Fin.sum_univ_one]
      simp [avgIterate_def]
    simp [hpw]
  have hX0 : ∫ ω, (X 0 ω) ^ 2 ∂P = 0 := by
    have hpw : ∀ ω, (X 0 ω) ^ 2 = 0 := fun ω ↦ by
      dsimp [X, θ]
      simp [gaussianMeanTheta_zero, θ₀]
    simp [hpw]
  have hX1 : ∫ ω, (X 1 ω) ^ 2 ∂P = 1 / 10 ^ 8 := by rw [hX_rec 0, hX0]; ring
  have hX2 : ∫ ω, (X 2 ω) ^ 2 ∂P = (1 + a ^ 2) * (1 / 10 ^ 8) := by
    rw [hX_rec 1, hX1]; ring
  have hX3 : ∫ ω, (X 3 ω) ^ 2 ∂P = (1 + a ^ 2 + a ^ 4) * (1 / 10 ^ 8) := by
    rw [hX_rec 2, hX2]; ring
  have hX4 : ∫ ω, (X 4 ω) ^ 2 ∂P = (1 + a ^ 2 + a ^ 4 + a ^ 6) * (1 / 10 ^ 8) := by
    rw [hX_rec 3, hX3]; ring
  have hX5 : ∫ ω, (X 5 ω) ^ 2 ∂P = (1 + a ^ 2 + a ^ 4 + a ^ 6 + a ^ 8) * (1 / 10 ^ 8) := by
    rw [hX_rec 4, hX4]; ring
  have hX6 : ∫ ω, (X 6 ω) ^ 2 ∂P =
      (1 + a ^ 2 + a ^ 4 + a ^ 6 + a ^ 8 + a ^ 10) * (1 / 10 ^ 8) := by
    rw [hX_rec 5, hX5]; ring
  refine ⟨P, inferInstance, ℱ, W, γ, D, ℓ, g, θ, Zrv, M, M, 1, 1, ε, 0,
    hgrad, hsc, hsmooth, hsens, hmom, htraj, hθps, zero_lt_one,
    by rw [havg_ε]; norm_num [M], fun _ ↦ OneMemClass.one_mem _,
    fun j _ ↦ ⟨by norm_num [γ], le_rfl⟩, fun j _ ↦ ?_, ?_⟩
  · rw [hμt, hc2]
    norm_num [γ, M]
  · dsimp only
    intro hbad
    have hIcc1 : Finset.Icc (3 + 1) (3 + 3) = {4, 5, 6} := by decide
    have hIcc0 : Finset.Icc (3 - 3 + 1) 3 = {1, 2, 3} := by decide
    simp only [hce_zero, Finset.sum_const_zero, add_zero, mul_zero] at hbad
    simp only [hE_eq] at hbad
    have h46 : ∑ s ∈ Finset.Icc (3 + 1) (3 + 3), ∫ ω, (X s ω) ^ 2 ∂P =
        ∫ ω, (X 4 ω) ^ 2 ∂P + (∫ ω, (X 5 ω) ^ 2 ∂P + ∫ ω, (X 6 ω) ^ 2 ∂P) := by
      rw [hIcc1]
      simp
    have h13 : ∑ s ∈ Finset.Icc (3 - 3 + 1) 3, ∫ ω, (X s ω) ^ 2 ∂P =
        ∫ ω, (X 1 ω) ^ 2 ∂P + (∫ ω, (X 2 ω) ^ 2 ∂P + ∫ ω, (X 3 ω) ^ 2 ∂P) := by
      rw [hIcc0]
      simp
    rw [h46, h13, hX1, hX2, hX3, hX4, hX5, hX6, hμt] at hbad
    dsimp [γ, a] at hbad
    norm_num at hbad

/-- **Erratum 4b (`L1390`)**: Cauchy--Schwarz on a `B`-term norm sum `‖∑_{s=1}^B v_s‖^2 ≤
∑_{s=1}^B ‖v_s‖^2` omits the factor `B` (witnessed already for `B = 2` with `v_1 = v_2 = 1`:
`4 > 2`). -/
theorem erratum_appendixF_stepBound_L1390 :
    ¬ (∀ (B : ℕ) (v : Fin B → ℝ), ‖∑ s : Fin B, v s‖ ^ 2 ≤ ∑ s : Fin B, ‖v s‖ ^ 2) := by
  intro h
  have h2 := h 2 (fun _ ↦ 1)
  norm_num at h2

private lemma gaussianMeanMeasure_zero_ae_lt {n : ℕ} (N : ℕ) :
    ∀ᵐ ω ∂(gaussianMeanMeasure n 0), ∀ s < N, ∀ i : Fin n, ω s i = 0 := by
  have heach (s : ℕ) (i : Fin n) : ∀ᵐ ω ∂(gaussianMeanMeasure n 0), ω s i = 0 := by
    have hmap := gaussianMeanMeasure_map_coord (n := n) 0 s i
    rw [gaussianReal_zero_var] at hmap
    have hnull : (gaussianMeanMeasure n 0) {ω : ℕ → Fin n → ℝ | ω s i ≠ 0} = 0 := by
      have hpre : {ω : ℕ → Fin n → ℝ | ω s i ≠ 0} =
          (fun ω : ℕ → Fin n → ℝ ↦ ω s i) ⁻¹' ({0}ᶜ : Set ℝ) := rfl
      have hm : Measurable (fun ω : ℕ → Fin n → ℝ ↦ ω s i) :=
        (measurable_pi_apply i).comp (measurable_pi_apply s)
      have hmap_app := (gaussianMeanMeasure n 0).map_apply hm
        (measurableSet_singleton (0 : ℝ)).compl
      rw [hmap, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl,
        Set.indicator_of_notMem (by simp)] at hmap_app
      exact hpre ▸ hmap_app.symm
    exact ae_iff.mpr hnull
  have hfin : ∀ᵐ ω ∂(gaussianMeanMeasure n 0),
      ∀ s ∈ Finset.range N, ∀ i ∈ Finset.univ, ω s i = 0 :=
    (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun s _ ↦
      (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun i _ ↦ heach s i
  filter_upwards [hfin] with ω hω s hs i
  exact hω s (Finset.mem_range.mpr hs) i (Finset.mem_univ i)

/-- **Erratum 4c (`lem: consens2`, `L1360--1362`)**:
because `L1390` drops the Cauchy--Schwarz factor `B`, the literal block consensus bound
`L1360--1362` understates the stochastic/heterogeneity block noise by a factor of `B` (`B^2 d_1` vs
`B^3 d_1`). On a `2`-agent time-varying periodic `B = 100` trajectory (`W s = J` iff `100 ∣ s + 1`,
`IsBConnectedMixing W 100 1`, `μ = L = 1`, `ε = ![1/4, 1/4]`, `zbar = ![1, -1]`, `σ = 0`, `ς = 1`,
`γ = 10⁻⁴`, `θ₀ = 0`), all hypotheses of `lem: consens2` hold while `Prm(101, 200)` strictly
exceeds `L1360--1362` at `t = 100`. -/
theorem erratum_appendixF_lemConsens2 :
    ∃ (P : Measure (ℕ → Fin 2 → ℝ)) (_hP : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2 → ℝ)))
      (W : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (γ : ℕ → ℝ)
      (D : Fin 2 → EuclideanSpace ℝ (Fin 1) → Measure ℝ)
      (ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (θ : ℕ → Fin 2 → (ℕ → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 1))
      (Zrv : ℕ → Fin 2 → (ℕ → Fin 2 → ℝ) → ℝ)
      (L ρbar σ ς : ℝ) (ε : Fin 2 → ℝ) (θps : EuclideanSpace ℝ (Fin 1)),
      let B : ℕ := 100
      let t : ℕ := 100
      HasExpectedGradient D ℓ g ∧
        IsJointlySmoothLoss L ℓ g ∧
        IsAgentSensitive D ε ∧
        HasLinearGrowthSecondMoment D g θps σ ∧
        HasLinearGrowthHeterogeneity D g θps ς ∧
        IsDsgdGdTrajectory P ℱ W γ D g θ Zrv ∧
        avgExpectedGrad D g θps θps = 0 ∧
        IsBConnectedMixing W B ρbar ∧
        (∀ j ≥ 1, 0 ≤ γ j ∧ γ (j + 1) ≤ γ j) ∧
        (∀ j ≥ 1, γ j ≤ ρbar / Real.sqrt (2 * (B : ℝ) * lyapC3 L σ (maxSensitivity ε))) ∧
        (let Prm := fun (m k : ℕ) ↦ ∑ s ∈ Finset.Icc m k,
          ∫ ω, ‖consensusError (fun i ↦ θ s i ω)‖ ^ 2 ∂P
        let Tprm := fun (m k : ℕ) ↦ ∑ s ∈ Finset.Icc m k,
          ∫ ω, ‖avgIterate (fun i ↦ θ s i ω) - θps‖ ^ 2 ∂P
        let d₁ : ℝ := 9 * 2 * (σ ^ 2 + ς ^ 2)
        let d₂ : ℝ := 12 * 2 * (σ ^ 2 + ς ^ 2)
        let c₃ : ℝ := lyapC3 L σ (maxSensitivity ε)
        ¬ (Prm (t + 1) (t + B) ≤
            ((1 - ρbar / 2) / (1 - (B : ℝ) * c₃ * γ (t - B + 1) ^ 2 / ρbar)) *
                Prm (t - B + 1) t +
              (γ (t - B + 1) ^ 2 / (ρbar - (B : ℝ) * c₃ * γ (t - B + 1) ^ 2)) *
                ((B : ℝ) ^ 2 * d₁ +
                  d₂ * (B : ℝ) * (Tprm (t - B + 1) t + Tprm (t + 1) (t + B))))) := by
  let P := gaussianMeanMeasure 2 0
  let ℱ := gaussianNoiseFiltration 2
  let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    if (s + 1) % 100 = 0 then Matrix.completeConsensus (Fin 2) else 1
  let γ : ℕ → ℝ := fun _ ↦ 1 / 10000
  let zbar : Fin 2 → ℝ := ![1, -1]
  let ε : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  let D := gaussianMeanDist 1 2 zbar ε 0
  let ℓ := gaussianMeanLoss 1 1
  let g := gaussianMeanGrad 1 1
  let θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, 0]
  let θ := gaussianMeanTheta 1 2 W γ 1 zbar ε θ₀
  let Zrv := gaussianMeanSample 1 2 W γ 1 zbar ε θ₀
  have hε_pos : ∀ i : Fin 2, 0 < ε i := fun i ↦ by fin_cases i <;> norm_num [ε]
  obtain ⟨hgrad, _, hsmooth, hsens, hmom_raw⟩ :=
    gaussianMean_assumptions (d := 1) (n := 2) zero_lt_one zbar hε_pos 0 0
  have hmom : HasLinearGrowthSecondMoment D g 0 0 := by
    simpa only [NNReal.coe_zero, Real.sqrt_zero, mul_zero] using hmom_raw
  have hhet : HasLinearGrowthHeterogeneity D g 0 1 := by
    refine ⟨zero_le_one, fun i x ↦ ?_⟩
    have hexp_eq : ∀ j : Fin 2, expectedGrad D g j x x =
        x - (zbar j + (1 / 4 : ℝ) * x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      intro j
      dsimp [D, g]
      rw [expectedGrad_def, gaussianMeanDist_def]
      have hdist : gaussianReal (zbar j + ε j * x 0) 0 =
          Measure.dirac (zbar j + (1 / 4 : ℝ) * x 0) := by
        rw [gaussianReal_zero_var]
        fin_cases j <;> simp [ε]
      rw [hdist, integral_dirac, gaussianMeanGrad_def, one_smul]
    have havg_eq : avgExpectedGrad D g x x =
        x - ((1 / 4 : ℝ) * x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [avgExpectedGrad_def, Fin.sum_univ_two, hexp_eq 0, hexp_eq 1]
      ext k
      fin_cases k
      simp [zbar]
      ring
    have hdiff : avgExpectedGrad D g x x - expectedGrad D g i x x =
        (zbar i) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [havg_eq, hexp_eq i]
      ext k
      fin_cases k
      simp
    have he₀_norm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
    rw [hdiff, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have hzbar_sq : zbar i ^ 2 = 1 := by fin_cases i <;> norm_num [zbar]
    rw [hzbar_sq, one_pow, one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv :=
    isDsgdGdTrajectory_gaussianMean W γ 1 zbar ε 0 θ₀
  have havg_ε : avgSensitivity ε = 1 / 4 := by
    rw [avgSensitivity_def, Fin.sum_univ_two]
    norm_num [ε]
  have hmax_ε : maxSensitivity ε = 1 / 4 := by
    rw [maxSensitivity_def]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
      fin_cases i <;> norm_num [ε]) (Finset.le_sup' ε (Finset.mem_univ (0 : Fin 2)))
  have hθps : avgExpectedGrad D g 0 0 = 0 := by
    rw [gaussianMean_fixedPt_iff (d := 1) (n := 2) zero_lt_one zbar (by norm_num [havg_ε]) 0 0]
    simp [zbar]
  have hds_cc : Matrix.completeConsensus (Fin 2) ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by norm_num [Matrix.completeConsensus_apply],
      fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, Matrix.completeConsensus_apply],
      fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, Matrix.completeConsensus_apply]⟩
  have hW_ds : ∀ s, W s ∈ doublyStochastic ℝ (Fin 2) := fun s ↦ by
    dsimp [W]
    split_ifs
    · exact hds_cc
    · exact OneMemClass.one_mem _
  have hmix : IsBConnectedMixing W 100 1 := by
    refine ⟨by norm_num, hW_ds, zero_lt_one, le_rfl, fun s ↦ ?_⟩
    have hex_mem : ∃ r : ℕ, s ≤ r ∧ r ≤ s + 99 ∧ (r + 1) % 100 = 0 := by
      let q := (s + 1) % 100
      rcases eq_or_ne q 0 with hq | hq
      · exact ⟨s, le_rfl, by omega, hq⟩
      · refine ⟨s + (100 - q), by omega, by omega, ?_⟩
        omega
    obtain ⟨r, hsr, hr_le, hr_mod⟩ := hex_mem
    have hWr : W r = Matrix.completeConsensus (Fin 2) := by
      dsimp [W]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hr_mod)
    have htr : Matrix.timeVaryingTransition W (s + 100 - 1) s =
        Matrix.completeConsensus (Fin 2) := by
      rw [show s + 100 - 1 = s + 99 by omega]
      by_cases hrs : r = s
      · subst hrs
        rw [← Matrix.timeVaryingTransition_mul_right W (k := r + 99) (s := r) (by omega), hWr]
        exact Matrix.mul_completeConsensus_of_mem_doublyStochastic
          (Matrix.timeVaryingTransition_mem_doublyStochastic hW_ds (r + 99) (r + 1))
      · have hsr_pos : s + 1 ≤ r := by omega
        rw [← Matrix.timeVaryingTransition_mul W (k := s + 99) (r := r - 1) (s := s)
          (by omega) (by omega), show r - 1 + 1 = r by omega]
        have hright : Matrix.timeVaryingTransition W (s + 99) r =
            Matrix.completeConsensus (Fin 2) := by
          rw [← Matrix.timeVaryingTransition_mul_right W (k := s + 99) (s := r) hr_le, hWr]
          exact Matrix.mul_completeConsensus_of_mem_doublyStochastic
            (Matrix.timeVaryingTransition_mem_doublyStochastic hW_ds (s + 99) (r + 1))
        rw [hright]
        exact Matrix.completeConsensus_mul_of_mem_doublyStochastic
          (Matrix.timeVaryingTransition_mem_doublyStochastic hW_ds (r - 1) s)
    rw [htr, sub_self, norm_zero]
    norm_num
  have hc3 : lyapC3 1 0 (maxSensitivity ε) = 225 / 8 := by
    rw [lyapC3_def, hmax_ε]
    norm_num
  have hzero_ae : ∀ᵐ ω ∂P, ∀ s < 200, ∀ i : Fin 2, ω s i = 0 :=
    gaussianMeanMeasure_zero_ae_lt 200
  let a : ℝ := 1 - 3 / 40000
  let x : ℕ → ℝ := Nat.rec 0 fun s prev ↦
    if (s + 1) % 100 = 0 then (1 - (3 / 4 : ℝ) * prev) * (1 / 10000) else a * prev + 1 / 10000
  have hx_step : ∀ m : ℕ, x (m + 1) =
      if (m + 1) % 100 = 0 then (1 - (3 / 4 : ℝ) * x m) * (1 / 10000)
      else a * x m + 1 / 10000 := fun _ ↦ rfl
  have hx_antisym : ∀ ω : ℕ → Fin 2 → ℝ, (∀ s < 200, ∀ i : Fin 2, ω s i = 0) →
      ∀ k ≤ 200,
        θ k 0 ω = (x k) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∧
        θ k 1 ω = (-(x k)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    intro ω hω k hk
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩ <;> simp [θ, gaussianMeanTheta_zero, θ₀, x]
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      have hω0 : ω k 0 = 0 := hω k (by omega) 0
      have hω1 : ω k 1 = 0 := hω k (by omega) 1
      have hstep0 : θ (k + 1) 0 ω = ∑ j : Fin 2, W k 0 j • θ k j ω -
          γ (k + 1) • g (θ k 0 ω) (Zrv (k + 1) 0 ω) :=
        gaussianMeanTheta_succ 1 2 W γ 1 zbar ε θ₀ k 0 ω
      have hstep1 : θ (k + 1) 1 ω = ∑ j : Fin 2, W k 1 j • θ k j ω -
          γ (k + 1) • g (θ k 1 ω) (Zrv (k + 1) 1 ω) :=
        gaussianMeanTheta_succ 1 2 W γ 1 zbar ε θ₀ k 1 ω
      have hZ0 : Zrv (k + 1) 0 ω = zbar 0 + ε 0 * θ k 0 ω 0 + ω k 0 :=
        gaussianMeanSample_succ 1 2 W γ 1 zbar ε θ₀ k 0 ω
      have hZ1 : Zrv (k + 1) 1 ω = zbar 1 + ε 1 * θ k 1 ω 0 + ω k 1 :=
        gaussianMeanSample_succ 1 2 W γ 1 zbar ε θ₀ k 1 ω
      simp only [Fin.sum_univ_two] at hstep0 hstep1
      rw [hstep0, hstep1, hZ0, hZ1, hω0, hω1, ih0, ih1]
      dsimp [g, W]
      rw [gaussianMeanGrad_def, gaussianMeanGrad_def]
      by_cases hmod : (k + 1) % 100 = 0
      · have hW : (if (k + 1) % 100 = 0 then Matrix.completeConsensus (Fin 2) else 1) =
            Matrix.completeConsensus (Fin 2) :=
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hmod)
        have hx_eq : x (k + 1) = (1 - (3 / 4 : ℝ) * x k) * (1 / 10000) := by
          rw [hx_step k]
          exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hmod)
        rw [hW, hx_eq]
        constructor <;>
        · ext m
          fin_cases m
          simp [Matrix.completeConsensus_apply, zbar, ε, γ]
          ring
      · have hW : (if (k + 1) % 100 = 0 then Matrix.completeConsensus (Fin 2) else 1) = 1 :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (hmod h)
        have hx_eq : x (k + 1) = a * x k + 1 / 10000 := by
          rw [hx_step k]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hmod h)
        rw [hW, hx_eq]
        constructor <;>
        · ext m
          fin_cases m
          simp [zbar, ε, γ, a]
          ring
  have hx_up : ∀ k : ℕ, k ≤ 99 → 0 ≤ x k ∧ x k ≤ (k : ℝ) / 10000 := by
    intro k hk
    induction k with
    | zero => simp [x]
    | succ k ih =>
      obtain ⟨hk0, hku⟩ := ih (by omega)
      have hmod : (k + 1) % 100 ≠ 0 := by omega
      have hstep : x (k + 1) = a * x k + 1 / 10000 := by
        rw [hx_step k]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hmod h)
      rw [hstep]
      have ha0 : 0 ≤ a := by dsimp [a]; norm_num
      have ha1 : a ≤ 1 := by dsimp [a]; norm_num
      constructor
      · nlinarith only [ha0, hk0]
      · push_cast
        nlinarith only [ha0, ha1, hk0, hku]
  have hx_low : ∀ k : ℕ, k ≤ 99 → (99 / 100 : ℝ) * (k : ℝ) * (1 / 10000) ≤ x k := by
    intro k hk
    induction k with
    | zero => simp [x]
    | succ k ih =>
      have hmod : (k + 1) % 100 ≠ 0 := by omega
      have hstep : x (k + 1) = a * x k + 1 / 10000 := by
        rw [hx_step k]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hmod h)
      rw [hstep]
      have hk_real : (k : ℝ) ≤ 98 := by exact_mod_cast (by omega : k ≤ 98)
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have ih' := ih (by omega)
      push_cast
      dsimp [a] at *
      nlinarith only [ih', hk_real, hk_nn]
  have hx_100_eq : x 100 = (1 - (3 / 4 : ℝ) * x 99) * (1 / 10000) := by
    have h100 : x 100 = x (99 + 1) := rfl
    rw [h100, hx_step 99]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (by decide))
  have hx_100 : 0 ≤ x 100 := by
    have hx99 := (hx_up 99 le_rfl).2
    rw [hx_100_eq]
    nlinarith only [hx99]
  have hx_100_le : x 100 ≤ 1 / 10000 := by
    have hx99_nn := (hx_up 99 le_rfl).1
    rw [hx_100_eq]
    nlinarith only [hx99_nn]
  have hx_shift : ∀ k : ℕ, k ≤ 99 → x k ≤ x (100 + k) := by
    intro k hk
    induction k with
    | zero => simpa [x] using hx_100
    | succ k ih =>
      have hmod1 : (k + 1) % 100 ≠ 0 := by omega
      have hmod2 : (100 + k + 1) % 100 ≠ 0 := by omega
      have hs1 : x (k + 1) = a * x k + 1 / 10000 := by
        rw [hx_step k]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hmod1 h)
      have hs2 : x (100 + k + 1) = a * x (100 + k) + 1 / 10000 := by
        rw [hx_step (100 + k)]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hmod2 h)
      rw [show 100 + (k + 1) = 100 + k + 1 by omega, hs1, hs2]
      have ha0 : 0 ≤ a := by dsimp [a]; norm_num
      nlinarith only [ha0, ih (by omega)]
  have hce_int : ∀ k ≤ 200, ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P = 2 * x k ^ 2 := by
    intro k hk
    have hae : (fun ω ↦ ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2) =ᵐ[P] fun _ ↦ 2 * x k ^ 2 := by
      filter_upwards [hzero_ae] with ω hω
      obtain ⟨h0, h1⟩ := hx_antisym ω hω k hk
      have havg : avgIterate (fun i ↦ θ k i ω) = 0 := by
        rw [avgIterate_def, Fin.sum_univ_two, h0, h1, ← add_smul, add_neg_cancel, zero_smul,
          smul_zero]
      have he₀_norm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
      simp only [norm_consensusError_sq, Fin.sum_univ_two, havg, sub_zero, h0, h1, norm_smul,
        he₀_norm, mul_one, Real.norm_eq_abs, abs_neg, sq_abs]
      ring
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have havg_int : ∀ k ≤ 200, ∫ ω, ‖avgIterate (fun i ↦ θ k i ω) - 0‖ ^ 2 ∂P = 0 := by
    intro k hk
    have hae : (fun ω ↦ ‖avgIterate (fun i ↦ θ k i ω) - 0‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hzero_ae] with ω hω
      obtain ⟨h0, h1⟩ := hx_antisym ω hω k hk
      rw [sub_zero, avgIterate_def, Fin.sum_univ_two, h0, h1, ← add_smul, add_neg_cancel,
        zero_smul, smul_zero, norm_zero, zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_zero]
  refine ⟨P, inferInstance, ℱ, W, γ, D, ℓ, g, θ, Zrv, 1, 1, 0, 1, ε, 0,
    hgrad, hsmooth, hsens, hmom, hhet, htraj, hθps, hmix,
    fun j _ ↦ ⟨by norm_num [γ], le_rfl⟩, fun j _ ↦ ?_, ?_⟩
  · rw [hc3]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    change (1 / 10000 : ℝ) * Real.sqrt (2 * (100 : ℝ) * (225 / 8)) ≤ 1
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10000), ← Real.sqrt_mul (by norm_num)]
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  · dsimp only
    intro hbad
    let S : ℝ := ∑ k ∈ Finset.Icc 1 99, 2 * x k ^ 2
    have hIcc1_top : Finset.Icc (100 - 100 + 1) 100 = Finset.Icc 1 100 := by decide
    have hIcc2_top : Finset.Icc (100 + 1) (100 + 100) = Finset.Icc 101 200 := by decide
    have hT0 : ∑ s ∈ Finset.Icc (100 - 100 + 1) 100,
        ∫ ω, ‖avgIterate (fun i ↦ θ s i ω) - 0‖ ^ 2 ∂P = 0 :=
      Finset.sum_eq_zero fun s hs ↦ havg_int s (by rw [Finset.mem_Icc] at hs; omega)
    have hT1 : ∑ s ∈ Finset.Icc (100 + 1) (100 + 100),
        ∫ ω, ‖avgIterate (fun i ↦ θ s i ω) - 0‖ ^ 2 ∂P = 0 :=
      Finset.sum_eq_zero fun s hs ↦ havg_int s (by rw [Finset.mem_Icc] at hs; omega)
    have hP0_up : ∑ s ∈ Finset.Icc (100 - 100 + 1) 100,
        ∫ ω, ‖consensusError (fun i ↦ θ s i ω)‖ ^ 2 ∂P ≤ S + 2 / 10 ^ 8 := by
      rw [hIcc1_top, show (100 : ℕ) = 99 + 1 from rfl,
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 99 + 1)]
      have h99 : ∑ s ∈ Finset.Icc 1 99,
          ∫ ω, ‖consensusError (fun i ↦ θ s i ω)‖ ^ 2 ∂P = S :=
        Finset.sum_congr rfl fun s hs ↦ hce_int s (by rw [Finset.mem_Icc] at hs; omega)
      have h100 : ∫ ω, ‖consensusError (fun i ↦ θ (99 + 1) i ω)‖ ^ 2 ∂P = 2 * x 100 ^ 2 :=
        hce_int 100 (by omega)
      rw [h99, h100]
      nlinarith only [hx_100, hx_100_le]
    have hP1_low : S ≤ ∑ s ∈ Finset.Icc (100 + 1) (100 + 100),
        ∫ ω, ‖consensusError (fun i ↦ θ s i ω)‖ ^ 2 ∂P := by
      rw [hIcc2_top, show (200 : ℕ) = 199 + 1 from rfl,
        Finset.sum_Icc_succ_top (by norm_num : 101 ≤ 199 + 1)]
      have h200_nn : 0 ≤ ∫ ω, ‖consensusError (fun i ↦ θ (199 + 1) i ω)‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hIcc_im : Finset.Icc 101 199 = Finset.image (100 + ·) (Finset.Icc 1 99) := by
        ext s
        simp only [Finset.mem_Icc, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨s - 100, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
          omega
      have hsum_im : ∑ s ∈ Finset.Icc 101 199,
          ∫ ω, ‖consensusError (fun i ↦ θ s i ω)‖ ^ 2 ∂P =
          ∑ k ∈ Finset.Icc 1 99, 2 * x (100 + k) ^ 2 := by
        rw [hIcc_im, Finset.sum_image (fun k₁ _ k₂ _ heq ↦ by omega)]
        exact Finset.sum_congr rfl fun k hk ↦
          hce_int (100 + k) (by rw [Finset.mem_Icc] at hk; omega)
      have hS_le : S ≤ ∑ k ∈ Finset.Icc 1 99, 2 * x (100 + k) ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk99 : k ≤ 99 := (Finset.mem_Icc.mp hk).2
        have hle := hx_shift k hk99
        have hk_nn := (hx_up k hk99).1
        nlinarith only [hle, hk_nn]
      linarith only [h200_nn, hsum_im, hS_le]
    have hS_low : 643631 / 10 ^ 8 ≤ S := by
      have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) 99,
          2 * ((99 / 100 : ℝ) * (k : ℝ) * (1 / 10000)) ^ 2 ≤ 2 * x k ^ 2 := by
        intro k hk
        have hk99 : k ≤ 99 := (Finset.mem_Icc.mp hk).2
        have hl := hx_low k hk99
        have hnn : 0 ≤ (99 / 100 : ℝ) * (k : ℝ) * (1 / 10000) := by positivity
        nlinarith only [hl, hnn]
      have hsum_low := Finset.sum_le_sum hterm
      have hadd0 : ∑ k ∈ Finset.Icc (1 : ℕ) 99,
          2 * ((99 / 100 : ℝ) * (k : ℝ) * (1 / 10000)) ^ 2 =
          ∑ k ∈ Finset.range 100, 2 * ((99 / 100 : ℝ) * (k : ℝ) * (1 / 10000)) ^ 2 := by
        have hIcc_eq : Finset.range 100 = insert 0 (Finset.Icc (1 : ℕ) 99) := by decide
        rw [hIcc_eq, Finset.sum_insert (by decide)]
        norm_num
      have hpow_sum : ∑ k ∈ Finset.range 100,
          2 * ((99 / 100 : ℝ) * (k : ℝ) * (1 / 10000)) ^ 2 =
          2 * (99 / 100 : ℝ) ^ 2 * (1 / 10000 : ℝ) ^ 2 *
            ∑ k ∈ Finset.range 100, (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hadd0, hpow_sum, finset_sum_range_sq 100] at hsum_low
      have hnum : (643631 : ℝ) / 10 ^ 8 ≤
          2 * (99 / 100 : ℝ) ^ 2 * (1 / 10000 : ℝ) ^ 2 *
            ((100 : ℝ) * ((100 : ℝ) - 1) * (2 * (100 : ℝ) - 1) / 6) := by
        norm_num
      exact hnum.trans hsum_low
    have hmul :
        ((1 - (1 : ℝ) / 2) / (1 - (100 : ℝ) * (225 / 8) * (1 / 10000 : ℝ) ^ 2 / 1)) *
          ∑ s ∈ Finset.Icc (100 - 100 + 1) 100,
            ∫ ω, ‖consensusError (fun i ↦ θ s i ω)‖ ^ 2 ∂P ≤
        ((1 - (1 : ℝ) / 2) / (1 - (100 : ℝ) * (225 / 8) * (1 / 10000 : ℝ) ^ 2 / 1)) *
          (S + 2 / 10 ^ 8) :=
      mul_le_mul_of_nonneg_left hP0_up (by norm_num)
    have hbad' :
        ∑ s ∈ Finset.Icc (100 + 1) (100 + 100),
            ∫ ω, ‖consensusError (fun i ↦ θ s i ω)‖ ^ 2 ∂P ≤
          ((1 - (1 : ℝ) / 2) / (1 - (100 : ℝ) * (225 / 8) * (1 / 10000 : ℝ) ^ 2 / 1)) *
            ∑ s ∈ Finset.Icc (100 - 100 + 1) 100,
              ∫ ω, ‖consensusError (fun i ↦ θ s i ω)‖ ^ 2 ∂P +
            ((1 / 10000 : ℝ) ^ 2 / (1 - (100 : ℝ) * (225 / 8) * (1 / 10000 : ℝ) ^ 2)) *
              ((100 : ℝ) ^ 2 * (9 * 2 * ((0 : ℝ) ^ 2 + 1 ^ 2)) + 0) := by
      dsimp [γ] at hbad
      rw [hT0, hT1, add_zero, mul_zero, hc3] at hbad
      exact hbad
    have hbound : S ≤
        ((1 - (1 : ℝ) / 2) / (1 - (100 : ℝ) * (225 / 8) * (1 / 10000 : ℝ) ^ 2 / 1)) *
          (S + 2 / 10 ^ 8) +
        ((1 / 10000 : ℝ) ^ 2 / (1 - (100 : ℝ) * (225 / 8) * (1 / 10000 : ℝ) ^ 2)) *
          ((100 : ℝ) ^ 2 * (9 * 2 * ((0 : ℝ) ^ 2 + 1 ^ 2)) + 0) := by
      linarith only [hP1_low, hbad', hmul]
    norm_num at hbound
    linarith only [hbound, hS_low]

/-- **Erratum 4d (`L1482`)**: the step-size condition on `L1482` omits `d₂`, so the LHS bound
`L1484--1486` fails for large heterogeneity `ς` (`n = 1, B = 1, L = 1, δ = 1, ε = 1/4, ς = 1000,
σ = 0, ρ̄ = 1, γ = 2 / 15`). -/
theorem erratum_appendixF_lhs_L1482 :
    ∃ (B n : ℕ) (_ : NeZero n) (L δ σ ς ρbar γ : ℝ) (ε : Fin n → ℝ),
      0 < B ∧ 0 < n ∧ 0 < L ∧ 0 < δ ∧ 0 ≤ σ ∧ 0 ≤ ς ∧ 0 < ρbar ∧ ρbar ≤ 1 ∧
        (∀ i, 0 < ε i) ∧
        (let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
        let c₂ := lyapC2 L σ n (maxSensitivity ε)
        let c₃ := lyapC3 L σ (maxSensitivity ε)
        let d₂ := 12 * (n : ℝ) * (σ ^ 2 + ς ^ 2)
        0 ≤ γ ∧
        γ ≤ c₁ / c₂ ∧
        γ ≤ Real.sqrt (ρbar / (2 * (B : ℝ) * c₃)) ∧
        γ ≤ ρbar * c₁ / (n : ℝ) ∧
        ¬ (1 - 2 * (B : ℝ) * c₁ * γ / (n : ℝ) ≤
            1 - d₂ * (B : ℝ) * γ ^ 2 / (ρbar - (B : ℝ) * c₃ * γ ^ 2))) := by
  refine ⟨1, 1, inferInstance, 1, 1, 0, 1000, 1, 2 / 15, ![1 / 4], by decide, by decide,
    zero_lt_one, zero_lt_one, le_rfl, by norm_num, zero_lt_one, le_rfl, fun _ ↦ by norm_num, ?_⟩
  have havg : avgSensitivity ![1 / 4] = 1 / 4 := by
    rw [avgSensitivity_def, Fin.sum_univ_one]
    norm_num
  have hmax : maxSensitivity ![1 / 4] = 1 / 4 := by
    rw [maxSensitivity_def]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ by norm_num)
      (Finset.le_sup' ![1 / 4] (Finset.mem_univ (0 : Fin 1)))
  rw [repairedC1_def, lyapC2_def, lyapC3_def, havg, hmax]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- **Erratum 4e (`L1489--1491`)**: replacing `ρ̄^2` by `ρ` inside `√(ρ / ((4 - ρ̄) B c₃))` makes
`(1 - ρ̄ / 2) / (1 - B c₃ γ^2 / ρ̄) ≤ 1 - ρ̄ / 4` fail (`ρ = ρ̄ = 1/2, B = 1, c₃ = 1, γ = √(1/7)`
gives `21 / 20 > 1 > 3 / 4`). -/
theorem erratum_appendixF_stepBound_L1489 :
    ∃ (B : ℕ) (ρ ρbar c₃ γ : ℝ),
      0 < B ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < ρbar ∧ ρbar ≤ 1 ∧ 0 < c₃ ∧ 0 ≤ γ ∧
        γ ^ 2 ≤ ρ / ((4 - ρbar) * (B : ℝ) * c₃) ∧
        (B : ℝ) * c₃ * γ ^ 2 < ρbar ∧
        ¬ ((1 - ρbar / 2) / (1 - (B : ℝ) * c₃ * γ ^ 2 / ρbar) ≤ 1 - ρbar / 4) := by
  refine ⟨1, 1 / 2, 1 / 2, 1, Real.sqrt (1 / 7), by decide, by norm_num, by norm_num,
    by norm_num, by norm_num, zero_lt_one, Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-- **Erratum 4f (`L1523`)**: the unweighted Lyapunov contraction ratio
`(1 - μ̃ γ / 2) / (1 - 2 B c₁ γ / n)` exceeds `1` whenever `2 B c₁ / n > μ̃ / 2` (here at
`B = 1, n = 2, μ = L = δ = 1, ε = 1/4, γ = 1/100`, under both `repairedC1` and `paperC1`). -/
theorem erratum_appendixF_contraction_L1523 :
    ∃ (B n : ℕ) (_ : NeZero n) (μ L δ γ : ℝ) (ε : Fin n → ℝ),
      0 < B ∧ 0 < n ∧ 0 < μ ∧ 0 < L ∧ 0 < δ ∧ 0 < γ ∧
        (∀ i, 0 < ε i) ∧
        avgSensitivity ε < μ / ((1 + δ) * L) ∧
        (let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
        let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
        let c₁p := paperC1 L δ (avgSensitivity ε) (maxSensitivity ε) n
        2 * (B : ℝ) * c₁ * γ / (n : ℝ) < 1 ∧
        2 * (B : ℝ) * c₁p * γ / (n : ℝ) < 1 ∧
        1 < (1 - μtilde * γ / 2) / (1 - 2 * (B : ℝ) * c₁ * γ / (n : ℝ)) ∧
        1 < (1 - μtilde * γ / 2) / (1 - 2 * (B : ℝ) * c₁p * γ / (n : ℝ))) := by
  refine ⟨1, 2, inferInstance, 1, 1, 1, 1 / 100, ![1 / 4, 1 / 4], by decide, by decide,
    zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, fun i ↦ by fin_cases i <;> norm_num,
    ?_, ?_⟩
  · rw [avgSensitivity_def, Fin.sum_univ_two]
    norm_num
  · have havg : avgSensitivity ![1 / 4, 1 / 4] = 1 / 4 := by
      rw [avgSensitivity_def, Fin.sum_univ_two]
      norm_num
    have hmax : maxSensitivity ![1 / 4, 1 / 4] = 1 / 4 := by
      rw [maxSensitivity_def]
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
        fin_cases i <;> norm_num) (Finset.le_sup' ![1 / 4, 1 / 4] (Finset.mem_univ (0 : Fin 2)))
    rw [effStrongConvexity_def, repairedC1_def, paperC1_def, havg, hmax]
    norm_num

end ErratumAppendixF

end Papers.arxiv_2209_03811
