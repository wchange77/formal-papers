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

public import Papers.arxiv_2209_03811.Examples
public import Papers.arxiv_2209_03811.Trajectory

import Mathlib.Probability.Independence.Integration

/-!
# Counterexamples for Theorem 1 and Lemma 5 Step-Size Ratio Condition (`arXiv:2209.03811v1`)

Shared Gaussian noise moment/independence lemmas on `gaussianMeanMeasure` and formal
counterexamples refuting the literal `(2, 3)` root step-size ratio condition (`main.tex:467`,
`main.tex:565`) both algebraically and on a full `2`-agent Gaussian stochastic trajectory violating
Eq. (16) (`main.tex:474`) under both `paperC1` and `repairedC1`, from Qiang Li, Chung-Yiu Yau, and
Hoi-To Wai, *Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking
Agents* (`arXiv:2209.03811v1`, 2022-09-08).

## Main declarations

* Gaussian noise moment & independence helpers:
  `Papers.arxiv_2209_03811.gaussianMeanMeasure_map_coord`,
  `Papers.arxiv_2209_03811.gaussianMeanMeasure_memLp_coord`,
  `Papers.arxiv_2209_03811.gaussianMeanMeasure_integral_sq_coord`,
  `Papers.arxiv_2209_03811.gaussianMeanMeasure_integral_mul_filtration_zero`,
  `Papers.arxiv_2209_03811.gaussianMeanMeasure_integral_pair_zero`,
  `Papers.arxiv_2209_03811.gaussianMeanMeasure_scalar_step_integral_sq`.
* `Papers.arxiv_2209_03811.erratum_thm1_rootRatio_stepSize`: algebraic step-size counterexample
  for the literal `(2, 3)` root ratio bounds (`main.tex:467`, `main.tex:565`).
* `Papers.arxiv_2209_03811.erratum_thm1_full_trajectory`: full `2`-agent Gaussian stochastic
  trajectory satisfying every literal hypothesis of `Theorem 1` (all `main.tex:463-465` step-size
  caps and all three `main.tex:467` ratio bounds) while violating Eq. (16) (`main.tex:474`) at
  `t = 29` (`t + 1 = 30`) under both `repairedC1` and `paperC1`.

## Source correspondence

* Section 3.1 (`Theorem 1` `main.tex:460-482`, `Lemma 5` `main.tex:565`).
-/

public section

open Filter Finset Function Matrix MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MeasureTheory NNReal
  ProbabilityTheory Topology

namespace Papers.arxiv_2209_03811

/-! ### 1. Gaussian Noise Independence and Moment Helpers -/

section GaussianNoiseHelpers

/-- Marginal distribution of coordinate `ω t i` under `gaussianMeanMeasure n v` is
`gaussianReal 0 v`. -/
lemma gaussianMeanMeasure_map_coord {n : ℕ} (v : ℝ≥0) (t : ℕ) (i : Fin n) :
    (gaussianMeanMeasure n v).map (fun ω : ℕ → Fin n → ℝ ↦ ω t i) = gaussianReal 0 v := by
  have hmap_t : (gaussianMeanMeasure n v).map (fun ω : ℕ → Fin n → ℝ ↦ ω t) =
      Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v) := by
    rw [gaussianMeanMeasure_def]
    exact Measure.infinitePi_map_eval _ t
  have hcomp : (fun ω : ℕ → Fin n → ℝ ↦ ω t i) =
      (fun x : Fin n → ℝ ↦ x i) ∘ (fun ω : ℕ → Fin n → ℝ ↦ ω t) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply t), hmap_t,
    (measurePreserving_eval _ i).map_eq]

/-- Coordinate `ω t i` belongs to `L²(gaussianMeanMeasure n v)`. -/
lemma gaussianMeanMeasure_memLp_coord {n : ℕ} (v : ℝ≥0) (t : ℕ) (i : Fin n) :
    MemLp (fun ω : ℕ → Fin n → ℝ ↦ ω t i) 2 (gaussianMeanMeasure n v) := by
  have hg : MemLp (id : ℝ → ℝ) 2
      ((gaussianMeanMeasure n v).map (fun ω : ℕ → Fin n → ℝ ↦ ω t i)) := by
    rw [gaussianMeanMeasure_map_coord v t i]
    exact memLp_id_gaussianReal 2
  exact hg.comp_of_map ((measurable_pi_apply i).comp (measurable_pi_apply t)).aemeasurable

/-- Mean zero of coordinate `ω t i` under `gaussianMeanMeasure n v`. -/
lemma gaussianMeanMeasure_integral_coord_zero {n : ℕ} (v : ℝ≥0) (t : ℕ) (i : Fin n) :
    ∫ ω : ℕ → Fin n → ℝ, ω t i ∂(gaussianMeanMeasure n v) = 0 := by
  have hm : AEMeasurable (fun ω : ℕ → Fin n → ℝ ↦ ω t i) (gaussianMeanMeasure n v) :=
    ((measurable_pi_apply i).comp (measurable_pi_apply t)).aemeasurable
  have him := integral_map hm (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
  rw [gaussianMeanMeasure_map_coord v t i, integral_id_gaussianReal] at him
  exact him.symm

/-- Second moment of coordinate `ω t i` under `gaussianMeanMeasure n v` equals `(v : ℝ)`. -/
lemma gaussianMeanMeasure_integral_sq_coord {n : ℕ} (v : ℝ≥0) (t : ℕ) (i : Fin n) :
    ∫ ω : ℕ → Fin n → ℝ, (ω t i) ^ 2 ∂(gaussianMeanMeasure n v) = (v : ℝ) := by
  have hm : AEMeasurable (fun ω : ℕ → Fin n → ℝ ↦ ω t i) (gaussianMeanMeasure n v) :=
    ((measurable_pi_apply i).comp (measurable_pi_apply t)).aemeasurable
  have hf : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by fun_prop
  have him := integral_map hm (by rw [gaussianMeanMeasure_map_coord]; exact hf)
  rw [gaussianMeanMeasure_map_coord v t i] at him
  have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  have hsq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
    simpa only [sub_zero, id_eq] using hv
  exact him.symm.trans hsq

/-- Any `gaussianNoiseFiltration n t`-measurable random variable `X` is independent of `ω t i`. -/
lemma gaussianMeanMeasure_indepFun_filtration {n : ℕ} (v : ℝ≥0) (t : ℕ)
    {X : (ℕ → Fin n → ℝ) → ℝ} (hX : StronglyMeasurable[gaussianNoiseFiltration n t] X)
    (i : Fin n) :
    IndepFun X (fun ω : ℕ → Fin n → ℝ ↦ ω t i) (gaussianMeanMeasure n v) := by
  let P := gaussianMeanMeasure n v
  let μstep : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v)
  have h_iIndep : iIndepFun (fun k (ω : ℕ → Fin n → ℝ) ↦ ω k) P := by
    dsimp [P]
    rw [gaussianMeanMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μstep) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  have hST : Disjoint {k : ℕ | k < t} ({t} : Set ℕ) :=
    Set.disjoint_iff.mpr fun k ⟨hk1, hk2⟩ ↦ Nat.lt_irrefl t (hk2 ▸ hk1)
  have hind_set :
      IndepFun (fun (ω : ℕ → Fin n → ℝ) (k : {k : ℕ | k < t}) ↦ ω k.1)
        (fun (ω : ℕ → Fin n → ℝ) (k : ({t} : Set ℕ)) ↦ ω k.1) P :=
    h_iIndep.indepFun_set _ _ hST (fun k ↦ measurable_pi_apply k)
  let φ₁ : ({k : ℕ | k < t} → Fin n → ℝ) → (Fin t → Fin n → ℝ) := fun g k ↦ g ⟨k.1, k.2⟩
  let φ₂ : (({t} : Set ℕ) → Fin n → ℝ) → ℝ := fun g ↦ g ⟨t, Set.mem_singleton t⟩ i
  have hφ₁ : Measurable φ₁ := by fun_prop
  have hφ₂ : Measurable φ₂ := by fun_prop
  have hind_proj :
      IndepFun (fun (ω : ℕ → Fin n → ℝ) (k : Fin t) ↦ ω k.1) (fun ω ↦ ω t i) P :=
    hind_set.comp hφ₁ hφ₂
  have hm₁ : MeasurableSpace.comap X inferInstance ≤ gaussianNoiseFiltration n t :=
    measurable_iff_comap_le.mp hX.measurable
  have hind_ft : Indep (gaussianNoiseFiltration n t)
      (MeasurableSpace.comap (fun ω : ℕ → Fin n → ℝ ↦ ω t i) inferInstance) P := by
    rw [gaussianNoiseFiltration_apply n t]
    exact hind_proj
  exact indep_of_indep_of_le_left hind_ft hm₁

/-- Cross-expectation `E[X * ω t i]` vanishes when `X` is `ℱ_t`-measurable and in `L²`. -/
lemma gaussianMeanMeasure_integral_mul_filtration_zero {n : ℕ} (v : ℝ≥0) (t : ℕ)
    {X : (ℕ → Fin n → ℝ) → ℝ} (hX : StronglyMeasurable[gaussianNoiseFiltration n t] X)
    (hX_mem : MemLp X 2 (gaussianMeanMeasure n v)) (i : Fin n) :
    ∫ ω : ℕ → Fin n → ℝ, X ω * ω t i ∂(gaussianMeanMeasure n v) = 0 := by
  have hind := gaussianMeanMeasure_indepFun_filtration v t hX i
  have hX_asm : AEStronglyMeasurable X (gaussianMeanMeasure n v) := hX_mem.aestronglyMeasurable
  have hY_asm : AEStronglyMeasurable (fun ω : ℕ → Fin n → ℝ ↦ ω t i) (gaussianMeanMeasure n v) :=
    (gaussianMeanMeasure_memLp_coord v t i).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral hX_asm hY_asm,
    gaussianMeanMeasure_integral_coord_zero, mul_zero]

/-- Cross-expectation `E[ω t 0 * ω t 1]` vanishes for `n = 2`. -/
lemma gaussianMeanMeasure_integral_pair_zero (v : ℝ≥0) (t : ℕ) :
    ∫ ω : ℕ → Fin 2 → ℝ, ω t 0 * ω t 1 ∂(gaussianMeanMeasure 2 v) = 0 := by
  let P := gaussianMeanMeasure 2 v
  let μstep : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 v)
  have hmap_t : P.map (fun ω : ℕ → Fin 2 → ℝ ↦ ω t) = μstep := by
    dsimp [P, μstep]
    rw [gaussianMeanMeasure_def]
    exact Measure.infinitePi_map_eval _ t
  have hm_t : AEMeasurable (fun ω : ℕ → Fin 2 → ℝ ↦ ω t) P :=
    (measurable_pi_apply t).aemeasurable
  have hf : AEStronglyMeasurable (fun x : Fin 2 → ℝ ↦ x 0 * x 1) (P.map fun ω ↦ ω t) := by
    rw [hmap_t]
    fun_prop
  have him := integral_map hm_t hf
  rw [hmap_t] at him
  have hind_pi : iIndepFun (fun i (x : Fin 2 → ℝ) ↦ x i) μstep :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 v) (fun _ ↦ aemeasurable_id)
  have h01 : IndepFun (fun x : Fin 2 → ℝ ↦ x 0) (fun x : Fin 2 → ℝ ↦ x 1) μstep :=
    hind_pi.indepFun (by decide : (0 : Fin 2) ≠ 1)
  have h0_asm : AEStronglyMeasurable (fun x : Fin 2 → ℝ ↦ x 0) μstep :=
    (measurable_pi_apply (0 : Fin 2)).aestronglyMeasurable
  have h1_asm : AEStronglyMeasurable (fun x : Fin 2 → ℝ ↦ x 1) μstep :=
    (measurable_pi_apply (1 : Fin 2)).aestronglyMeasurable
  have hz0 : ∫ x : Fin 2 → ℝ, x 0 ∂μstep = 0 := by
    have hmap0 : μstep.map (fun x : Fin 2 → ℝ ↦ x 0) = gaussianReal 0 v :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 v) 0).map_eq
    have h0_id : AEStronglyMeasurable (fun y : ℝ ↦ y)
        (μstep.map (fun x : Fin 2 → ℝ ↦ x 0)) := by
      rw [hmap0]
      exact measurable_id.aestronglyMeasurable
    have hm0 : AEMeasurable (fun x : Fin 2 → ℝ ↦ x 0) μstep :=
      (measurable_pi_apply (0 : Fin 2)).aemeasurable
    have him0 := integral_map hm0 h0_id
    rw [hmap0, integral_id_gaussianReal] at him0
    exact him0.symm
  have hprod : ∫ x : Fin 2 → ℝ, x 0 * x 1 ∂μstep = 0 := by
    rw [h01.integral_fun_mul_eq_mul_integral h0_asm h1_asm, hz0, zero_mul]
  exact him.symm.trans hprod

/-- Second-moment lower bound `E[(a * X + ∑ i, c i * ω t i)^2] ≥ a^2 * E[X^2]` for
`ℱ_t`-measurable `X ∈ L²`. -/
lemma gaussianMeanMeasure_scalar_step_integral_sq {n : ℕ} (v : ℝ≥0) (t : ℕ)
    {X : (ℕ → Fin n → ℝ) → ℝ} (hX : StronglyMeasurable[gaussianNoiseFiltration n t] X)
    (hX_mem : MemLp X 2 (gaussianMeanMeasure n v)) (a : ℝ) (c : Fin n → ℝ) :
    ∫ ω : ℕ → Fin n → ℝ, (a * X ω + ∑ i : Fin n, c i * ω t i) ^ 2 ∂(gaussianMeanMeasure n v) ≥
      a ^ 2 * ∫ ω : ℕ → Fin n → ℝ, (X ω) ^ 2 ∂(gaussianMeanMeasure n v) := by
  let P := gaussianMeanMeasure n v
  let η : (ℕ → Fin n → ℝ) → ℝ := fun ω ↦ ∑ i : Fin n, c i * ω t i
  have hη_mem : MemLp η 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (gaussianMeanMeasure_memLp_coord v t i).const_mul (c i)
  have hXsq_int : Integrable (fun ω ↦ (a * X ω) ^ 2) P :=
    (hX_mem.const_mul a).integrable_sq
  have hηsq_int : Integrable (fun ω ↦ (η ω) ^ 2) P := hη_mem.integrable_sq
  have hsum12_int : Integrable (fun ω ↦ (a * X ω) ^ 2 + (η ω) ^ 2) P := hXsq_int.add hηsq_int
  have hcross_int : Integrable (fun ω ↦ 2 * a * (X ω * η ω)) P := by
    have hmul := hX_mem.integrable_mul hη_mem
    simpa [mul_assoc] using hmul.const_mul (2 * a)
  have hexp : (fun ω ↦ (a * X ω + η ω) ^ 2) =
      fun ω ↦ ((a * X ω) ^ 2 + (η ω) ^ 2) + 2 * a * (X ω * η ω) := by
    ext ω
    ring
  have hcross_zero : ∫ ω, 2 * a * (X ω * η ω) ∂P = 0 := by
    have hterm_int : ∀ i : Fin n, Integrable (fun ω ↦ c i * (X ω * ω t i)) P := fun i ↦
      (hX_mem.integrable_mul (gaussianMeanMeasure_memLp_coord v t i)).const_mul (c i)
    have hsum_eq : (fun ω ↦ X ω * η ω) = fun ω ↦ ∑ i : Fin n, c i * (X ω * ω t i) := by
      ext ω
      simp only [η, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [integral_const_mul, hsum_eq, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    have hzero : ∀ i : Fin n, ∫ ω, c i * (X ω * ω t i) ∂P = 0 := fun i ↦ by
      rw [integral_const_mul, gaussianMeanMeasure_integral_mul_filtration_zero v t hX hX_mem i,
        mul_zero]
    simp [hzero]
  have hdecomp : ∫ ω, (a * X ω + η ω) ^ 2 ∂P =
      (∫ ω, (a * X ω) ^ 2 ∂P + ∫ ω, (η ω) ^ 2 ∂P) + ∫ ω, 2 * a * (X ω * η ω) ∂P := by
    rw [hexp, integral_add hsum12_int hcross_int, integral_add hXsq_int hηsq_int]
  have ha2 : ∫ ω, (a * X ω) ^ 2 ∂P = a ^ 2 * ∫ ω, (X ω) ^ 2 ∂P := by
    simp_rw [mul_pow, integral_const_mul]
  have hη_nn : 0 ≤ ∫ ω, (η ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [ge_iff_le]
  linarith only [hdecomp, hcross_zero, ha2, hη_nn]

end GaussianNoiseHelpers

/-! ### 2. Erratum 3: Literal `(2, 3)` Root Ratio Condition in Theorem 1 & Lemma 5 -/

section ErratumThm1Ratio

/-- **Erratum 3a (`main.tex:467`, `main.tex:565`)**: pure step-size counterexample showing that the
literal `(2, 3)` root ratio bounds
`γ_j / γ_{j+1} ≤ min { √(1 + (μ̃ / 4) γ_{j+1}^2), ∛(1 + (μ̃ / 4) γ_{j+1}^3) }`
do not imply the `(1, 2)` linear-ratio bound `γ_j^2 ≤ (1 + (μ̃ / 4) γ_{j+1}) γ_{j+1}^2` or
`Lemma 6` (`p = 2`) when `γ_1 > 1` (`μ̃ = 1 / 4`, `γ_1 = 16`, `γ_j = 8` for `j ≥ 2`). -/
theorem erratum_thm1_rootRatio_stepSize :
    ∃ (μtilde : ℝ) (γ : ℕ → ℝ),
      0 < μtilde ∧
        (∀ j ≥ 1, 0 ≤ γ j) ∧
        (∀ j ≥ 1, γ (j + 1) ≤ γ j) ∧
        (∀ j ≥ 1, γ j ^ 2 ≤ (1 + (μtilde / 4) * γ (j + 1) ^ 2) * γ (j + 1) ^ 2) ∧
        (∀ j ≥ 1, γ j ^ 3 ≤ (1 + (μtilde / 4) * γ (j + 1) ^ 3) * γ (j + 1) ^ 3) ∧
        ¬ (γ 1 ^ 2 ≤ (1 + (μtilde / 4) * γ 2) * γ 2 ^ 2) := by
  let γ : ℕ → ℝ := fun j ↦ if j ≤ 1 then 16 else 8
  refine ⟨1 / 4, γ, by norm_num, fun j _ ↦ by dsimp [γ]; split_ifs <;> norm_num,
    fun j hj ↦ by dsimp [γ]; split_ifs <;> linarith, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · dsimp [γ]
    rcases eq_or_lt_of_le hj with rfl | hgt
    · norm_num
    · split_ifs <;> try omega
      norm_num
  · dsimp [γ]
    rcases eq_or_lt_of_le hj with rfl | hgt
    · norm_num
    · split_ifs <;> try omega
      norm_num
  · dsimp [γ]
    norm_num

private lemma gaussianMean_two_completeConsensus_step {M : ℝ}
    (γ : ℕ → ℝ) (t : ℕ) (ω : ℕ → Fin 2 → ℝ) :
    let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.completeConsensus (Fin 2)
    let θ := gaussianMeanTheta 1 2 W γ M ![0, 0] ![1 / 4, 1 / 4] ![0, 0]
    avgIterate (fun i ↦ θ (t + 1) i ω) 0 =
      (1 - (3 / 4 : ℝ) * M * γ (t + 1)) * avgIterate (fun i ↦ θ t i ω) 0 +
        (M / 2) * γ (t + 1) * (ω t 0 + ω t 1) := by
  dsimp only
  let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.completeConsensus (Fin 2)
  let θ := gaussianMeanTheta 1 2 W γ M ![0, 0] ![1 / 4, 1 / 4] ![0, 0]
  have hθ0 : θ (t + 1) 0 ω =
      (∑ j : Fin 2, W t 0 j • θ t j ω) -
        γ (t + 1) • gaussianMeanGrad 1 M (θ t 0 ω)
          (gaussianMeanSample 1 2 W γ M ![0, 0] ![1 / 4, 1 / 4] ![0, 0] (t + 1) 0 ω) :=
    gaussianMeanTheta_succ 1 2 W γ M ![0, 0] ![1 / 4, 1 / 4] ![0, 0] t 0 ω
  have hθ1 : θ (t + 1) 1 ω =
      (∑ j : Fin 2, W t 1 j • θ t j ω) -
        γ (t + 1) • gaussianMeanGrad 1 M (θ t 1 ω)
          (gaussianMeanSample 1 2 W γ M ![0, 0] ![1 / 4, 1 / 4] ![0, 0] (t + 1) 1 ω) :=
    gaussianMeanTheta_succ 1 2 W γ M ![0, 0] ![1 / 4, 1 / 4] ![0, 0] t 1 ω
  rw [avgIterate_def, Fin.sum_univ_two, avgIterate_def, Fin.sum_univ_two]
  dsimp only [θ] at hθ0 hθ1 ⊢
  rw [hθ0, hθ1, gaussianMeanGrad_def, gaussianMeanGrad_def,
    gaussianMeanSample_succ, gaussianMeanSample_succ]
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, Fin.sum_univ_two, W,
    Matrix.completeConsensus_apply, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add]
  ring

/-- **Erratum 3b (`Theorem 1` `main.tex:460-482`, `Lemma 5` `main.tex:565`)**:
full `2`-agent Gaussian stochastic trajectory (`μ = L = 10⁻¹⁵`, `δ = 1`, `ε = ![1/4, 1/4]`,
`v = 1/100`, `σ = 10⁻¹⁶`, `ς = 0`, `W = J`, `ρ = 1`, `θ₀ = 0`, `θps = 0`) with step sizes
`γ_j = (1 / (20 M)) * (2 / 3)^{min(j, 30) - 1}` satisfying ALL hypotheses of `Theorem 1`
(including all five `main.tex:463-465` step-size caps and all three `main.tex:467` ratio bounds
with `(2, 3)` root exponents), yet violating Eq. (16) (`main.tex:474`) at `t = 29` (`t + 1 = 30`)
under BOTH `repairedC1` and `paperC1`. -/
theorem erratum_thm1_full_trajectory :
    ∃ (P : Measure (ℕ → Fin 2 → ℝ)) (_hP : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2 → ℝ)))
      (W : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (γ : ℕ → ℝ)
      (D : Fin 2 → EuclideanSpace ℝ (Fin 1) → Measure ℝ)
      (ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (θ : ℕ → Fin 2 → (ℕ → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 1))
      (Zrv : ℕ → Fin 2 → (ℕ → Fin 2 → ℝ) → ℝ)
      (μ L ρ σ ς δ : ℝ) (ε : Fin 2 → ℝ) (θps : EuclideanSpace ℝ (Fin 1)) (t : ℕ),
      HasExpectedGradient D ℓ g ∧
        IsExpectedStronglyConvex D ℓ μ ∧
        IsJointlySmoothLoss L ℓ g ∧
        IsAgentSensitive D ε ∧
        HasLinearGrowthSecondMoment D g θps σ ∧
        HasLinearGrowthHeterogeneity D g θps ς ∧
        IsDsgdGdTrajectory P ℱ W γ D g θ Zrv ∧
        avgExpectedGrad D g θps θps = 0 ∧
        0 < δ ∧
        avgSensitivity ε < μ / ((1 + δ) * L) ∧
        (∀ s : ℕ, IsMixingMatrix (W s) ρ) ∧
        (∀ j ≥ 1, 0 ≤ γ j) ∧
        (∀ j ≥ 1, γ (j + 1) ≤ γ j) ∧
        γ 1 ≤ 4 / effStrongConvexity μ L δ (avgSensitivity ε) ∧
        γ 1 ≤ effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ 2 (maxSensitivity ε) ∧
        γ 1 ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε)) ∧
        γ 1 ≤ Real.sqrt (ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε) /
          (192 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2))) ∧
        γ 1 ≤ ρ * paperC1 L δ (avgSensitivity ε) (maxSensitivity ε) 2 /
          (4 * effStrongConvexity μ L δ (avgSensitivity ε) *
            paperC1 L δ (avgSensitivity ε) (maxSensitivity ε) 2 +
            ρ * lyapC2 L σ 2 (maxSensitivity ε)) ∧
        γ 1 ≤ ρ * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) /
          (4 * effStrongConvexity μ L δ (avgSensitivity ε) *
            repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) +
            ρ * lyapC2 L σ 2 (maxSensitivity ε)) ∧
        (∀ j ≥ 1, γ j ^ 2 ≤ (1 + effStrongConvexity μ L δ (avgSensitivity ε) / 4 *
          γ (j + 1) ^ 2) * γ (j + 1) ^ 2) ∧
        (∀ j ≥ 1, γ j ^ 3 ≤ (1 + effStrongConvexity μ L δ (avgSensitivity ε) / 4 *
          γ (j + 1) ^ 3) * γ (j + 1) ^ 3) ∧
        (∀ j ≥ 1, γ j ≤ (1 + ρ / (4 - 2 * ρ)) * γ (j + 1)) ∧
        (let D₀ := ∫ ω, ‖avgIterate (fun i ↦ θ 0 i ω) - θps‖ ^ 2 ∂P +
          γ 1 * (8 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / (2 * ρ)) *
            ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P
        let D₀p := ∫ ω, ‖avgIterate (fun i ↦ θ 0 i ω) - θps‖ ^ 2 ∂P +
          γ 1 * (8 * paperC1 L δ (avgSensitivity ε) (maxSensitivity ε) 2 / (2 * ρ)) *
            ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P
        ¬ (∫ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 ∂P ≤
            (∏ i ∈ Finset.Icc 1 (t + 1),
                (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ i / 2)) * D₀ +
              288 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2) /
                (ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε)) * γ (t + 1) ^ 2 +
              8 * σ ^ 2 / (effStrongConvexity μ L δ (avgSensitivity ε) * 2) * γ (t + 1)) ∧
        ¬ (∫ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 ∂P ≤
            (∏ i ∈ Finset.Icc 1 (t + 1),
                (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ i / 2)) * D₀p +
              288 * paperC1 L δ (avgSensitivity ε) (maxSensitivity ε) 2 * (σ ^ 2 + ς ^ 2) /
                (ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε)) * γ (t + 1) ^ 2 +
              8 * σ ^ 2 / (effStrongConvexity μ L δ (avgSensitivity ε) * 2) * γ (t + 1))) := by
  let M : ℝ := (1 : ℝ) / 10 ^ 15
  let v : ℝ≥0 := ⟨(1 : ℝ) / 100, by norm_num⟩
  let P := gaussianMeanMeasure 2 v
  let ℱ := gaussianNoiseFiltration 2
  let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.completeConsensus (Fin 2)
  let γ : ℕ → ℝ := fun j ↦
    if j ≤ 30 then (1 / (20 * M)) * (2 / 3 : ℝ) ^ (j - 1) else (1 / (20 * M)) * (2 / 3 : ℝ) ^ 29
  let zbar : Fin 2 → ℝ := ![0, 0]
  let ε : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  let D := gaussianMeanDist 1 2 zbar ε v
  let ℓ := gaussianMeanLoss 1 M
  let g := gaussianMeanGrad 1 M
  let θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, 0]
  let θ := gaussianMeanTheta 1 2 W γ M zbar ε θ₀
  let Zrv := gaussianMeanSample 1 2 W γ M zbar ε θ₀
  have hM : 0 < M := by norm_num [M]
  have hε_pos : ∀ i : Fin 2, 0 < ε i := fun i ↦ by fin_cases i <;> norm_num [ε]
  obtain ⟨hgrad, hsc, hsmooth, hsens, hmom_raw⟩ :=
    gaussianMean_assumptions (d := 1) (n := 2) hM zbar hε_pos v 0
  have hsqrt_v : Real.sqrt (v : ℝ) = 1 / 10 := by
    have hv : (v : ℝ) = (1 / 10 : ℝ) ^ 2 := by change (1 / 100 : ℝ) = _; norm_num
    rw [hv, Real.sqrt_sq (by norm_num)]
  have hmom : HasLinearGrowthSecondMoment D g 0 (M / 10) := by
    rwa [hsqrt_v, show M * (1 / 10 : ℝ) = M / 10 by ring] at hmom_raw
  have hhet : HasLinearGrowthHeterogeneity D g 0 0 := by
    refine ⟨le_rfl, fun i x ↦ ?_⟩
    have hexp_eq : ∀ j : Fin 2, expectedGrad D g j x x =
        M • (x - ((1 / 4 : ℝ) * x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      intro j
      dsimp [D]
      rw [expectedGrad_def]
      have hdist : gaussianMeanDist 1 2 zbar ε v j x = gaussianReal ((1 / 4 : ℝ) * x 0) v := by
        rw [gaussianMeanDist_def]
        fin_cases j <;> simp [zbar, ε]
      rw [hdist]
      have hid_L1 : Integrable (fun z : ℝ ↦ z) (gaussianReal ((1 / 4 : ℝ) * x 0) v) :=
        (memLp_id_gaussianReal 2).integrable one_le_two
      have hgrad_rew : gaussianMeanGrad 1 M x =
          fun z : ℝ ↦ M • x - z • (M • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
        ext z k
        rw [gaussianMeanGrad_def]
        simp only [smul_sub, smul_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      change ∫ z, gaussianMeanGrad 1 M x z ∂(gaussianReal ((1 / 4 : ℝ) * x 0) v) = _
      rw [hgrad_rew, integral_sub (integrable_const _) (hid_L1.smul_const _), integral_const,
        probReal_univ, one_smul, integral_smul_const, integral_id_gaussianReal]
      ext k
      simp only [smul_sub, smul_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have havg_eq : avgExpectedGrad D g x x = expectedGrad D g i x x := by
      rw [avgExpectedGrad_def, Fin.sum_univ_two, hexp_eq 0, hexp_eq 1, hexp_eq i]
      rw [← two_smul ℝ, smul_smul]
      norm_num
    rw [havg_eq, sub_self, norm_zero]
    norm_num
  have htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv :=
    isDsgdGdTrajectory_gaussianMean W γ M zbar ε v θ₀
  have havg_ε : avgSensitivity ε = 1 / 4 := by
    rw [avgSensitivity_def, Fin.sum_univ_two]
    norm_num [ε]
  have hmax_ε : maxSensitivity ε = 1 / 4 := by
    rw [maxSensitivity_def]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
      fin_cases i <;> norm_num [ε]) (Finset.le_sup' ε (Finset.mem_univ (0 : Fin 2)))
  have hθps : avgExpectedGrad D g 0 0 = 0 := by
    rw [gaussianMean_fixedPt_iff (d := 1) (n := 2) hM zbar (by norm_num [havg_ε]) v 0]
    simp [zbar]
  have hμt : effStrongConvexity M M 1 (avgSensitivity ε) = M / 2 := by
    rw [effStrongConvexity_def, havg_ε]
    ring
  have hrc1 : repairedC1 M 1 (avgSensitivity ε) (maxSensitivity ε) = 25 / 8 * M := by
    rw [repairedC1_def, havg_ε, hmax_ε]
    ring
  have hpc1 : paperC1 M 1 (avgSensitivity ε) (maxSensitivity ε) 2 = 25 / 16 * M := by
    rw [paperC1_def, havg_ε, hmax_ε]
    ring
  have hc2 : lyapC2 M (M / 10) 2 (maxSensitivity ε) = 627 / 100 * M ^ 2 := by
    rw [lyapC2_def, hmax_ε]
    ring
  have hc3 : lyapC3 M (M / 10) (maxSensitivity ε) = 5649 / 200 * M ^ 2 := by
    rw [lyapC3_def, hmax_ε]
    ring
  have hds_cc : Matrix.completeConsensus (Fin 2) ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by norm_num [Matrix.completeConsensus_apply],
      fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, Matrix.completeConsensus_apply],
      fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, Matrix.completeConsensus_apply]⟩
  have hW : ∀ s : ℕ, IsMixingMatrix (W s) 1 := fun _ ↦ by
    refine ⟨hds_cc, zero_lt_one, le_rfl, ?_⟩
    simp [W]
  have hγ1_val : γ 1 = 1 / (20 * M) := by dsimp [γ]; norm_num
  have hγ30_val : γ 30 = (1 / (20 * M)) * (2 / 3 : ℝ) ^ 29 := by dsimp [γ]
  have hγ_nn : ∀ j ≥ 1, 0 ≤ γ j := fun j _ ↦ by
    dsimp [γ]
    split_ifs <;> positivity
  have hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j := fun j hj ↦ by
    dsimp [γ]
    split_ifs with h1 h2
    · have hpow : (2 / 3 : ℝ) ^ (j + 1 - 1) ≤ (2 / 3 : ℝ) ^ (j - 1) := by
        rw [show j + 1 - 1 = (j - 1) + 1 by omega]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    · omega
    · have hj30 : j = 30 := by omega
      subst hj30
      norm_num
    · exact le_rfl
  have hγ_le1 : ∀ j ≥ 1, γ j ≤ γ 1 := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hγ_anti (m + 1) (by omega)).trans (ih (by omega))
  have hγ_ge_30 : ∀ j ≥ 1, γ 30 ≤ γ j := fun j hj ↦ by
    dsimp [γ]
    split_ifs with h30
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    · exact le_rfl
  have hratio_ge : ∀ j ≥ 1, γ j ≤ (3 / 2 : ℝ) * γ (j + 1) := fun j hj ↦ by
    dsimp [γ]
    split_ifs with h1 h2
    · have hpow : (2 / 3 : ℝ) ^ (j - 1) = (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ j := by
        conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
        ring
      rw [hpow]
      exact le_of_eq (by ring)
    · have hj30 : j = 30 := by omega
      subst hj30
      norm_num [M]
    · omega
    · exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hγ30_low : (1 : ℝ) ≤ γ 30 := by
    rw [hγ30_val]
    norm_num [M]
  have hratio2_cap : (9 / 4 : ℝ) ≤ 1 + (M / 2) / 4 * γ 30 ^ 2 := by
    rw [hγ30_val]
    norm_num [M]
  have hratio3_cap : (27 / 8 : ℝ) ≤ 1 + (M / 2) / 4 * γ 30 ^ 3 := by
    rw [hγ30_val]
    norm_num [M]
  have hratio_sq : ∀ j ≥ 1, γ j ^ 2 ≤ (1 + (M / 2) / 4 * γ (j + 1) ^ 2) * γ (j + 1) ^ 2 := by
    intro j hj
    have h1 := pow_le_pow_left₀ (hγ_nn j hj) (hratio_ge j hj) 2
    have h2 : ((3 / 2 : ℝ) * γ (j + 1)) ^ 2 = (9 / 4 : ℝ) * γ (j + 1) ^ 2 := by ring
    have h3 : (9 / 4 : ℝ) ≤ 1 + (M / 2) / 4 * γ (j + 1) ^ 2 := by
      have hge := hγ_ge_30 (j + 1) (by omega)
      have hsq : γ 30 ^ 2 ≤ γ (j + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hge 2
      nlinarith only [hratio2_cap, hsq, hM]
    calc γ j ^ 2 ≤ (9 / 4 : ℝ) * γ (j + 1) ^ 2 := h1.trans_eq h2
      _ ≤ (1 + (M / 2) / 4 * γ (j + 1) ^ 2) * γ (j + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have hratio_cb : ∀ j ≥ 1, γ j ^ 3 ≤ (1 + (M / 2) / 4 * γ (j + 1) ^ 3) * γ (j + 1) ^ 3 := by
    intro j hj
    have h1 := pow_le_pow_left₀ (hγ_nn j hj) (hratio_ge j hj) 3
    have h2 : ((3 / 2 : ℝ) * γ (j + 1)) ^ 3 = (27 / 8 : ℝ) * γ (j + 1) ^ 3 := by ring
    have h3 : (27 / 8 : ℝ) ≤ 1 + (M / 2) / 4 * γ (j + 1) ^ 3 := by
      have hge := hγ_ge_30 (j + 1) (by omega)
      have hcb : γ 30 ^ 3 ≤ γ (j + 1) ^ 3 := pow_le_pow_left₀ (by linarith) hge 3
      nlinarith only [hratio3_cap, hcb, hM]
    calc γ j ^ 3 ≤ (27 / 8 : ℝ) * γ (j + 1) ^ 3 := h1.trans_eq h2
      _ ≤ (1 + (M / 2) / 4 * γ (j + 1) ^ 3) * γ (j + 1) ^ 3 :=
          mul_le_mul_of_nonneg_right h3 (pow_nonneg (hγ_nn (j + 1) (by omega)) 3)
  let X : ℕ → (ℕ → Fin 2 → ℝ) → ℝ := fun k ω ↦ avgIterate (fun i ↦ θ k i ω) 0
  have hX_sm : ∀ k, StronglyMeasurable[ℱ k] (X k) := fun k ↦ by
    have hsum : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ i : Fin 2, θ k i ω) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ htraj.1 k i
    have havg : StronglyMeasurable[ℱ k] (fun ω ↦ avgIterate (fun i ↦ θ k i ω)) := by
      simp_rw [avgIterate_def]
      exact hsum.const_smul (2 : ℝ)⁻¹
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_stronglyMeasurable havg
  have hX_mem : ∀ k, MemLp (X k) 2 P := fun k ↦ by
    have hsum : MemLp (fun ω ↦ ∑ i : Fin 2, θ k i ω) 2 P :=
      memLp_finsetSum Finset.univ fun i _ ↦ htraj.2.1 k i
    have havg : MemLp (fun ω ↦ avgIterate (fun i ↦ θ k i ω)) 2 P := by
      simp_rw [avgIterate_def]
      exact hsum.const_smul (2 : ℝ)⁻¹
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' havg
  have hX_step : ∀ k ω, X (k + 1) ω =
      (1 - (3 / 4 : ℝ) * M * γ (k + 1)) * X k ω +
        ((M / 2) * γ (k + 1) * ω k 0 + (M / 2) * γ (k + 1) * ω k 1) := by
    intro k ω
    have h := gaussianMean_two_completeConsensus_step (M := M) γ k ω
    change X (k + 1) ω = (1 - (3 / 4 : ℝ) * M * γ (k + 1)) * X k ω +
        (M / 2) * γ (k + 1) * (ω k 0 + ω k 1) at h
    linarith only [h]
  have hX1 : ∫ ω, (X 1 ω) ^ 2 ∂P = (M ^ 2 * (v : ℝ) / 2) * γ 1 ^ 2 := by
    have hX0 : ∀ ω, X 0 ω = 0 := fun ω ↦ by
      dsimp [X, θ]
      rw [avgIterate_def, Fin.sum_univ_two]
      simp [gaussianMeanTheta_zero, θ₀]
    have hX1_eq : (fun ω ↦ (X 1 ω) ^ 2) = fun ω ↦
        ((M / 2) * γ 1) ^ 2 * ((ω 0 0) ^ 2 + (ω 0 1) ^ 2 + 2 * (ω 0 0 * ω 0 1)) := by
      ext ω
      rw [hX_step 0 ω, hX0 ω]
      ring
    have h0_sq : Integrable (fun ω : ℕ → Fin 2 → ℝ ↦ (ω 0 0) ^ 2) P :=
      (gaussianMeanMeasure_memLp_coord v 0 0).integrable_sq
    have h1_sq : Integrable (fun ω : ℕ → Fin 2 → ℝ ↦ (ω 0 1) ^ 2) P :=
      (gaussianMeanMeasure_memLp_coord v 0 1).integrable_sq
    have h01_sq : Integrable (fun ω : ℕ → Fin 2 → ℝ ↦ (ω 0 0) ^ 2 + (ω 0 1) ^ 2) P :=
      h0_sq.add h1_sq
    have h01 : Integrable (fun ω : ℕ → Fin 2 → ℝ ↦ 2 * (ω 0 0 * ω 0 1)) P :=
      ((gaussianMeanMeasure_memLp_coord v 0 0).integrable_mul
        (gaussianMeanMeasure_memLp_coord v 0 1)).const_mul 2
    rw [hX1_eq, integral_const_mul, integral_add h01_sq h01, integral_add h0_sq h1_sq,
      gaussianMeanMeasure_integral_sq_coord, gaussianMeanMeasure_integral_sq_coord,
      integral_const_mul, gaussianMeanMeasure_integral_pair_zero]
    ring
  have hX_mono : ∀ k ≥ 1,
      (77 / 80 : ℝ) ^ 2 * ∫ ω, (X k ω) ^ 2 ∂P ≤ ∫ ω, (X (k + 1) ω) ^ 2 ∂P := by
    intro k hk
    have hge := gaussianMeanMeasure_scalar_step_integral_sq v k (hX_sm k) (hX_mem k)
      (1 - (3 / 4 : ℝ) * M * γ (k + 1)) (fun _ ↦ (M / 2) * γ (k + 1))
    have hsum_eq : ∀ ω : ℕ → Fin 2 → ℝ,
        (1 - (3 / 4 : ℝ) * M * γ (k + 1)) * X k ω +
            ∑ i : Fin 2, ((M / 2) * γ (k + 1)) * ω k i =
          X (k + 1) ω := fun ω ↦ by
      rw [Fin.sum_univ_two, hX_step k ω]
    simp_rw [hsum_eq] at hge
    have hγk_le : γ (k + 1) ≤ γ 1 := hγ_le1 (k + 1) (by omega)
    have ha_ge : (77 / 80 : ℝ) ≤ 1 - (3 / 4 : ℝ) * M * γ (k + 1) := by
      have hm : (3 / 4 : ℝ) * M * γ (k + 1) ≤ (3 / 4 : ℝ) * M * (1 / (20 * M)) := by
        rw [← hγ1_val]
        exact mul_le_mul_of_nonneg_left hγk_le (by positivity)
      have hid : (3 / 4 : ℝ) * M * (1 / (20 * M)) = 3 / 80 := by
        field_simp [hM.ne']
        norm_num
      linarith only [hm, hid]
    have ha_sq : (77 / 80 : ℝ) ^ 2 ≤ (1 - (3 / 4 : ℝ) * M * γ (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) ha_ge 2
    have hX_nn : 0 ≤ ∫ ω, (X k ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    exact (mul_le_mul_of_nonneg_right ha_sq hX_nn).trans hge
  have hX30 : ((77 / 80 : ℝ) ^ 2) ^ 29 * (M ^ 2 * (v : ℝ) / 2 * γ 1 ^ 2) ≤
      ∫ ω, (X 30 ω) ^ 2 ∂P := by
    have hind : ∀ m : ℕ, ((77 / 80 : ℝ) ^ 2) ^ m * ∫ ω, (X 1 ω) ^ 2 ∂P ≤
        ∫ ω, (X (1 + m) ω) ^ 2 ∂P := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := hX_mono (1 + m) (by omega)
        have hmul := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (77 / 80 : ℝ) ^ 2)
        have hpow : ((77 / 80 : ℝ) ^ 2) ^ (m + 1) * ∫ ω, (X 1 ω) ^ 2 ∂P =
            (77 / 80 : ℝ) ^ 2 * (((77 / 80 : ℝ) ^ 2) ^ m * ∫ ω, (X 1 ω) ^ 2 ∂P) := by
          rw [pow_succ']
          ring
        rw [hpow, show 1 + (m + 1) = (1 + m) + 1 by omega]
        exact hmul.trans hstep
    have h29 := hind 29
    rw [hX1] at h29
    simpa only [show 1 + 29 = 30 by norm_num] using h29
  have hnorm30 : ∫ ω, (X 30 ω) ^ 2 ∂P =
      ∫ ω, ‖avgIterate (fun i ↦ θ 30 i ω) - 0‖ ^ 2 ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    rfl
  refine ⟨P, inferInstance, ℱ, W, γ, D, ℓ, g, θ, Zrv, M, M, 1, M / 10, 0, 1, ε, 0, 29,
    hgrad, hsc, hsmooth, hsens, hmom, hhet, htraj, hθps, zero_lt_one, ?_, hW, hγ_nn, hγ_anti,
    ?_, ?_, ?_, ?_, ?_, ?_, by rw [hμt]; exact hratio_sq, by rw [hμt]; exact hratio_cb, ?_, ?_⟩
  · rw [havg_ε]
    field_simp [hM.ne']
    norm_num
  · rw [hμt, hγ1_val]
    field_simp [hM.ne']
    norm_num
  · rw [hμt, hc2, hγ1_val]
    field_simp [hM.ne']
    norm_num
  · rw [hc3, hγ1_val]
    have hsqrt_le : Real.sqrt (2 * (5649 / 200 * M ^ 2)) ≤ 10 * M := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg M]
    have hinv : 1 / (10 * M) ≤ 1 / Real.sqrt (2 * (5649 / 200 * M ^ 2)) :=
      div_le_div_of_nonneg_left zero_le_one
        (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    refine le_trans ?_ hinv
    field_simp [hM.ne']
    norm_num
  · rw [hrc1, hμt, hγ1_val]
    rw [Real.le_sqrt (by positivity) (by positivity)]
    field_simp [hM.ne']
    norm_num
  · rw [hpc1, hμt, hc2, hγ1_val]
    field_simp [hM.ne']
    norm_num
  · rw [hrc1, hμt, hc2, hγ1_val]
    field_simp [hM.ne']
    norm_num
  · intro j hj
    exact (hratio_ge j hj).trans_eq (by ring)
  · intro D₀ D₀p
    have h0_avg : ∀ ω, avgIterate (fun i ↦ θ 0 i ω) - 0 = 0 := fun ω ↦ by
      dsimp [θ]
      rw [sub_zero, avgIterate_def, Fin.sum_univ_two]
      simp [gaussianMeanTheta_zero, θ₀]
    have h0_ce : ∀ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 = 0 := fun ω ↦ by
      dsimp [θ]
      rw [norm_consensusError_sq, Fin.sum_univ_two]
      simp [gaussianMeanTheta_zero, θ₀, avgIterate_def]
    have hD0_eq : D₀ = 0 := by simp [D₀, h0_avg, h0_ce]
    have hD0p_eq : D₀p = 0 := by simp [D₀p, h0_avg, h0_ce]
    have hM2v : M ^ 2 * (v : ℝ) / 2 * (1 / (20 * M)) ^ 2 = 1 / 80000 := by
      have hv : (v : ℝ) = 1 / 100 := rfl
      rw [hv]
      field_simp [hM.ne']
      norm_num
    have hlow : ((77 / 80 : ℝ) ^ 2) ^ 29 * (1 / 80000 : ℝ) ≤
        ∫ ω, ‖avgIterate (fun i ↦ θ (29 + 1) i ω) - 0‖ ^ 2 ∂P := by
      rw [← hM2v, ← hγ1_val, ← hnorm30]
      exact hX30
    constructor
    · intro hfail
      rw [hD0_eq, mul_zero, zero_add, hrc1, hμt, hγ30_val] at hfail
      have hrhs_eq :
          288 * (25 / 8 * M) * ((M / 10) ^ 2 + 0 ^ 2) / (1 ^ 2 * (M / 2)) *
                (1 / (20 * M) * (2 / 3 : ℝ) ^ 29) ^ 2 +
              8 * (M / 10) ^ 2 / (M / 2 * 2) * (1 / (20 * M) * (2 / 3 : ℝ) ^ 29) =
            (9 / 200 : ℝ) * (2 / 3 : ℝ) ^ 58 + (1 / 250 : ℝ) * (2 / 3 : ℝ) ^ 29 := by
        field_simp [hM.ne']
        ring
      rw [hrhs_eq] at hfail
      have hnum : ¬ (((77 / 80 : ℝ) ^ 2) ^ 29 * (1 / 80000 : ℝ) ≤
          (9 / 200 : ℝ) * (2 / 3 : ℝ) ^ 58 + (1 / 250 : ℝ) * (2 / 3 : ℝ) ^ 29) := by
        norm_num
      exact hnum (hlow.trans hfail)
    · intro hfail
      rw [hD0p_eq, mul_zero, zero_add, hpc1, hμt, hγ30_val] at hfail
      have hrhs_eq :
          288 * (25 / 16 * M) * ((M / 10) ^ 2 + 0 ^ 2) / (1 ^ 2 * (M / 2)) *
                (1 / (20 * M) * (2 / 3 : ℝ) ^ 29) ^ 2 +
              8 * (M / 10) ^ 2 / (M / 2 * 2) * (1 / (20 * M) * (2 / 3 : ℝ) ^ 29) =
            (9 / 400 : ℝ) * (2 / 3 : ℝ) ^ 58 + (1 / 250 : ℝ) * (2 / 3 : ℝ) ^ 29 := by
        field_simp [hM.ne']
        ring
      rw [hrhs_eq] at hfail
      have hnum : ¬ (((77 / 80 : ℝ) ^ 2) ^ 29 * (1 / 80000 : ℝ) ≤
          (9 / 400 : ℝ) * (2 / 3 : ℝ) ^ 58 + (1 / 250 : ℝ) * (2 / 3 : ℝ) ^ 29) := by
        norm_num
      exact hnum (hlow.trans hfail)

end ErratumThm1Ratio

end Papers.arxiv_2209_03811
