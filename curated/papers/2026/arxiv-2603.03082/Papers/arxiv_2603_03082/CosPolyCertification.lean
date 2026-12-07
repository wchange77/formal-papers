module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Maxwell Fitzsimmons, Jun
   Liu, "Safe and Robust Domains of Attraction for Discrete-Time Systems: A Set-Based
   Characterization and Certifiable Neural Network Estimation", arXiv:2603.03082 (v1),
   https://arxiv.org/abs/2603.03082v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03082.PolynomialSystem
public import Papers.arxiv_2603_03082.Verification

/-!
# Cosine-Polynomial Stability, Benchmark ROAs, and 4-Neuron ReLU Neural Enlargement

This module builds on `PolynomialSystem` to establish uniform local $\ell_p$ stability ($p > 2$),
benchmark initial sublevel regions of attraction, joint intended-domain certifications, and a
concrete 4-neuron one-hidden-layer ReLU `TauCeti.Neuromanifold.MLPSpec` neural Lyapunov strict
ROA enlargement for the uncertain cosine-polynomial system from Section VII.C and Appendix G
of Serry, Fitzsimmons, and Liu (`arXiv:2603.03082v1`) in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_03082.isUniformlyLocallyLpStable_cosPoly`,
  `isSafeRobustROA_cosPoly`, `isSafeRobustROA_cosPoly_benchmark`,
  `isInitialSublevelROA_cosPoly_benchmark`, `cosPoly_benchmark_joint_certification`: uniform
  local $\ell_p$ stability ($p > 2$) and certified benchmark safe robust ROAs for
  $(w_{\min}, w_{\max}) = (1, 2)$.
- `Papers.arxiv_2603_03082.cosPolyMLP`, `cosPolyMLPParams`, `cosPolyNN`, `cosPolyNN_eq`,
  `continuous_cosPolyNN`, `isSafeRobustROA_cosPoly_neural_strict_enlargement`: 4-neuron ReLU
  `TauCeti.Neuromanifold.MLPSpec` neural Lyapunov candidate $|x_1| + |x_2|$ fed via `cosPolyEmbed`
  and certified strict ROA enlargement beyond both the initial quadratic ROA and enlarged
  ellipsoid.

## Source correspondence

- `\label{sec:PolynomiallyStable}`,
  `\label{sec:enlarge_neural}`: `isUniformlyLocallyLpStable_cosPoly`,
  `isSafeRobustROA_cosPoly_benchmark`, `isInitialSublevelROA_cosPoly_benchmark`,
  `cosPoly_benchmark_joint_certification`, `cosPolyMLP`, `cosPolyNN`,
  `isSafeRobustROA_cosPoly_neural_strict_enlargement`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Pointwise Topology ENNReal

namespace Papers.arxiv_2603_03082

/-! ### Uniform Local $\ell_p$ Stability and Benchmark Safe Robust ROA Guarantees -/

section StabilityAndBenchmarkROA

/-- The origin `{0}` is uniformly locally $\ell_p$-stable for `cosPolyDynamics` under
`cosPolyDisturbance wMin wMax` within any state set `Xcal` whenever `0 < wMin` and `2 < p`. -/
theorem isUniformlyLocallyLpStable_cosPoly (wMax : ℝ)
    (Xcal : Set (EuclideanSpace ℝ (Fin 2))) {wMin p : ℝ} (hwMin : 0 < wMin) (hp : 2 < p) :
    IsUniformlyLocallyLpStable cosPolyDynamics (cosPolyDisturbance wMin wMax) Xcal
      {(0 : EuclideanSpace ℝ (Fin 2))} p := by
  let ε : ℝ := 1 / (2 * wMin)
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / wMin := by
    dsimp [ε]
    have h1 : 0 < 1 / (2 * wMin) := by positivity
    have h2 : 1 / wMin = 2 * (1 / (2 * wMin)) := by field_simp [hwMin.ne']
    linarith
  have hρ_pos : 0 < cosPolyRho wMin wMax ε := cosPolyRho_pos wMax hε_lt
  let r : ℝ := Real.sqrt (cosPolyRho wMin wMax ε)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hρ_pos
  have hrate : IsLpDecayRate r p (quadPolyDecayRate wMin (1 / 2)) :=
    isLpDecayRate_quadPolyDecayRate hwMin (by norm_num) le_rfl hr_pos (by linarith) (by linarith)
  rw [isUniformlyLocallyLpStable_def]
  refine ⟨r, hr_pos, 1, le_rfl, quadPolyDecayRate wMin (1 / 2), hrate, ?_⟩
  intro x _ hx_dist π hπ k
  simp only [Metric.infDist_singleton, dist_zero_right] at hx_dist ⊢
  have hx_sub : x ∈ ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho wMin wMax ε) := by
    rw [ProbabilityTheory.mem_sublevelSet_iff, cosPolyLyapunov_apply]
    calc
      ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_dist 2
      _ = cosPolyRho wMin wMax ε := Real.sq_sqrt hρ_pos.le
  rw [one_mul]
  exact norm_trajectory_cosPoly_le_quadPolyDecayRate hwMin hε_pos hx_sub hπ k

/-- General safe robust ROA theorem for `cosPolyDynamics`: whenever `0 < wMin`, `0 < ε`,
`ε < 1 / wMin`, and `ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho wMin wMax ε) ⊆ Xcal`,
the sublevel set $\Omega_\rho$ is a safe robust ROA to `{0}` within `Xcal`. -/
theorem isSafeRobustROA_cosPoly {wMin wMax ε : ℝ} {Xcal : Set (EuclideanSpace ℝ (Fin 2))}
    (hwMin : 0 < wMin) (hε0 : 0 < ε) (hε1 : ε < 1 / wMin)
    (hsub : ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho wMin wMax ε) ⊆ Xcal) :
    IsSafeRobustROA cosPolyDynamics (cosPolyDisturbance wMin wMax) Xcal
      {(0 : EuclideanSpace ℝ (Fin 2))}
      (ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho wMin wMax ε)) := by
  have hρ_pos : 0 < cosPolyRho wMin wMax ε := cosPolyRho_pos wMax hε1
  have hris := isRobustInvariantSet_sublevelSet_cosPolyRho hwMin hε0.le hε1 hsub
  rw [isSafeRobustROA_def]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [mem_safeRobustDOA]
    intro π hπ
    refine ⟨fun k ↦ hris.trajectory_mem_safeSet
      (by simpa only [coe_cosPolySublevelCompact] using hx) hπ k, ?_⟩
    let r : ℝ := max ‖x‖ 1
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right ‖x‖ 1)
    have hLp : IsLpDecayRate r 3 (quadPolyDecayRate wMin (1 / 2)) :=
      isLpDecayRate_quadPolyDecayRate hwMin (by norm_num) le_rfl hr_pos (by norm_num)
        (by norm_num)
    have htend_rate :
        Filter.Tendsto (fun k : ℕ ↦ quadPolyDecayRate wMin (1 / 2) ‖x‖ k)
          Filter.atTop (𝓝 0) :=
      hLp.tendsto_rate_zero ⟨norm_nonneg x, le_max_left ‖x‖ 1⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rate
      (fun k ↦ Metric.infDist_nonneg) fun k ↦ ?_
    rw [Metric.infDist_singleton, dist_zero_right]
    exact norm_trajectory_cosPoly_le_quadPolyDecayRate hwMin hε0 hx hπ k
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [ProbabilityTheory.mem_sublevelSet_iff, cosPolyLyapunov_zero]
    exact hρ_pos.le
  · intro x hx w hw
    exact mapsTo_sublevelSet_cosPolyRho hwMin hε0.le hx hw

/-- Numerical upper bound $\rho_{\mathrm{pos}}(2) = -2 + \sqrt{6} < 1 / 2$ for the benchmark
disturbance upper bound $w_{\max} = 2$. -/
theorem cosPolyRhoPos_two_lt_half : cosPolyRhoPos 2 < 1 / 2 := by
  rw [cosPolyRhoPos_apply, show (2 : ℝ) ^ 2 + 2 = 6 by norm_num]
  have hsqrt6 : Real.sqrt 6 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- Strict bound $\rho_{\mathrm{pos}}(2) = -2 + \sqrt{6} < 9 / 20$ for $w_{\max} = 2$. -/
theorem cosPolyRhoPos_two_lt_nine_twentieths : cosPolyRhoPos 2 < 9 / 20 := by
  rw [cosPolyRhoPos_apply, show (2 : ℝ) ^ 2 + 2 = 6 by norm_num]
  have hsqrt6 : Real.sqrt 6 < 49 / 20 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private lemma cosPoly_ball_subset_safeSet_and_verif {c : ℝ} (hc : c < 1 / 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : cosPolyLyapunov x ≤ c) :
    x ∈ cosPolySafeSet ∧ x ∈ cosPolyVerifDomain := by
  rw [cosPolyLyapunov_eq_coord_sq] at hx
  have hlt : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 < 1 / 2 := hx.trans_lt hc
  refine ⟨?_, ?_⟩
  · rw [mem_cosPolySafeSet]
    have hsq : (x.ofLp 0 + x.ofLp 1) ^ 2 < 1 := by
      nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1)]
    nlinarith
  · rw [mem_cosPolyVerifDomain]
    intro i; fin_cases i <;> dsimp <;> constructor <;>
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]

/-- For $(w_{\min}, w_{\max}) = (1, 2)$, $\mathbb{E}_{c_1} \subseteq \mathcal{X}$. -/
theorem sublevelSet_cosPolyRho_subset_cosPolySafeSet (ε : ℝ) :
    ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho 1 2 ε) ⊆ cosPolySafeSet :=
  fun _ hx ↦ (cosPoly_ball_subset_safeSet_and_verif cosPolyRhoPos_two_lt_half
    ((ProbabilityTheory.mem_sublevelSet_iff.mp hx).trans (cosPolyRho_le_cosPolyRhoPos 1 2 ε))).1

/-- For $(w_{\min}, w_{\max}) = (1, 2)$, $\mathbb{E}_{c_1} \subseteq \mathbb{X}_v$. -/
theorem sublevelSet_cosPolyRho_subset_cosPolyVerifDomain (ε : ℝ) :
    ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho 1 2 ε) ⊆ cosPolyVerifDomain :=
  fun _ hx ↦ (cosPoly_ball_subset_safeSet_and_verif cosPolyRhoPos_two_lt_half
    ((ProbabilityTheory.mem_sublevelSet_iff.mp hx).trans (cosPolyRho_le_cosPolyRhoPos 1 2 ε))).2

/-- Benchmark safe robust ROA theorem: for $(w_{\min}, w_{\max}) = (1, 2)$ and any
$0 < \varepsilon < 1$, the sublevel set $\mathbb{E}_{c_1}$ with
$c_1 = \min\{1 - \varepsilon, -2 + \sqrt{6}\}$ is a safe robust ROA to `{0}` within
`cosPolySafeSet`. -/
theorem isSafeRobustROA_cosPoly_benchmark {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsSafeRobustROA cosPolyDynamics (cosPolyDisturbance 1 2) cosPolySafeSet
      {(0 : EuclideanSpace ℝ (Fin 2))}
      (ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho 1 2 ε)) := by
  exact isSafeRobustROA_cosPoly zero_lt_one hε0 (by simpa using hε1)
    (sublevelSet_cosPolyRho_subset_cosPolySafeSet ε)

/-- Benchmark initial sublevel ROA theorem: for $(w_{\min}, w_{\max}) = (1, 2)$ and any
$0 < \varepsilon < 1$, $\mathbb{E}_{c_1}$ satisfies `IsInitialSublevelROA` inside
`cosPolySafeSet ∩ cosPolyVerifDomain`. -/
theorem isInitialSublevelROA_cosPoly_benchmark {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsInitialSublevelROA cosPolyDynamics (cosPolyDisturbance 1 2) cosPolySafeSet
      cosPolyVerifDomain {(0 : EuclideanSpace ℝ (Fin 2))} cosPolyLyapunov
      (cosPolyRho 1 2 ε) := by
  rw [isInitialSublevelROA_def]
  exact ⟨Set.subset_inter (sublevelSet_cosPolyRho_subset_cosPolySafeSet ε)
      (sublevelSet_cosPolyRho_subset_cosPolyVerifDomain ε),
    isSafeRobustROA_cosPoly_benchmark hε0 hε1⟩

/-- Joint intended-domain certification for the cosine-polynomial benchmark
$(w_{\min}, w_{\max}) = (1, 2)$ at any exponent $p \in (2, 4]$, barrier offset $\gamma_0 > 0$,
and margin $\varepsilon \in (0, 1)$: continuity of dynamics, openness of the safe set, robust
invariance and uniform local $\ell_p$ stability of $\{0\}$, admissibility of $\alpha(x) = \|x\|^4$
and the sublevel barrier $\gamma$, and the certified initial sublevel ROA $\mathbb{E}_{c_1}$ hold
simultaneously. -/
theorem cosPoly_benchmark_joint_certification {p γ₀ ε : ℝ} (hp2 : 2 < p) (hp4 : p ≤ 4)
    (hγ₀ : 0 < γ₀) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Continuous cosPolyDynamics ∧
      IsOpen cosPolySafeSet ∧
      IsRobustInvariantSet cosPolyDynamics (cosPolyDisturbance 1 2) cosPolySafeSet
        (singletonCompact (0 : EuclideanSpace ℝ (Fin 2))) ∧
      IsUniformlyLocallyLpStable cosPolyDynamics (cosPolyDisturbance 1 2) cosPolySafeSet
        {(0 : EuclideanSpace ℝ (Fin 2))} p ∧
      IsAdmissibleAlpha {(0 : EuclideanSpace ℝ (Fin 2))} p cosPolyAlpha ∧
      IsAdmissibleGamma cosPolySafeSet (sublevelGamma cosPolyConstraintFn γ₀) ∧
      IsInitialSublevelROA cosPolyDynamics (cosPolyDisturbance 1 2) cosPolySafeSet
        cosPolyVerifDomain {(0 : EuclideanSpace ℝ (Fin 2))} cosPolyLyapunov
        (cosPolyRho 1 2 ε) := by
  exact ⟨continuous_cosPolyDynamics,
    isOpen_cosPolySafeSet,
    isRobustInvariantSet_cosPoly_origin _,
    isUniformlyLocallyLpStable_cosPoly 2 cosPolySafeSet zero_lt_one hp2,
    isAdmissibleAlpha_cosPolyAlpha hp4,
    isAdmissibleGamma_sublevelGamma_cosPoly hγ₀,
    isInitialSublevelROA_cosPoly_benchmark hε0 hε1⟩

end StabilityAndBenchmarkROA

/-! ### 4-Neuron ReLU `MLPSpec` Neural Lyapunov Certification and Strict ROA Enlargement -/

section NeuralROAEnlargement

/-- One-hidden-layer 4-neuron ReLU MLP specification `[4, 4, 1]` on `ℝ` (`NeuralNetwork.relu`)
matching `TauCeti.Neuromanifold.MLPSpec`. -/
@[expose] def cosPolyMLP : TauCeti.Neuromanifold.MLPSpec ℝ 2 where
  width := ![4, 4, 1]
  activation := fun _ ↦ NeuralNetwork.relu

/-- Weight-bias parameters for `cosPolyMLP` realizing $|x_1| + |x_2|$ from `cosPolyEmbed`. -/
def cosPolyMLPParams : cosPolyMLP.Parameters
  | 0 => (Matrix.of ![![1, 0, 0, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0]], 0)
  | 1 => (Matrix.of ![![1, 1, 1, 1]], 0)

/-- Concrete neural Lyapunov candidate $\omega_{\mathrm{nn}}(x) = |x_1| + |x_2|$ wrapped via
`feedforwardLyapunovCandidate cosPolyMLP rfl cosPolyEmbed cosPolyMLPParams`. -/
def cosPolyNN (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  feedforwardLyapunovCandidate cosPolyMLP rfl cosPolyEmbed cosPolyMLPParams x

theorem cosPolyNN_def (x : EuclideanSpace ℝ (Fin 2)) :
    cosPolyNN x = feedforwardLyapunovCandidate cosPolyMLP rfl cosPolyEmbed cosPolyMLPParams x := by
  rfl

private lemma relu_add_relu_neg (t : ℝ) :
    NeuralNetwork.relu t + NeuralNetwork.relu (-t) = |t| := by
  rcases le_total t 0 with ht | ht
  · rw [NeuralNetwork.relu_eq_zero_of_nonpos ht,
      NeuralNetwork.relu_eq_self_of_nonneg (neg_nonneg.mpr ht), zero_add, abs_of_nonpos ht]
  · rw [NeuralNetwork.relu_eq_self_of_nonneg ht,
      NeuralNetwork.relu_eq_zero_of_nonpos (neg_nonpos.mpr ht), add_zero, abs_of_nonneg ht]

/-- Closed-form identification `cosPolyNN x = |x.ofLp 0| + |x.ofLp 1|`. -/
theorem cosPolyNN_eq (x : EuclideanSpace ℝ (Fin 2)) :
    cosPolyNN x = |x.ofLp 0| + |x.ofLp 1| := by
  rw [cosPolyNN_def]
  erw [feedforwardLyapunovCandidate_apply, TauCeti.Neuromanifold.MLPSpec.realize_succ (L := 1),
    TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ (i := (0 : Fin 2)),
    TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]
  rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt _ 0 (by omega),
    cosPolyEmbed_singletonCompact]
  change ((Matrix.of ![![(1 : ℝ), 1, 1, 1]]).mulVec (fun j : Fin 4 ↦
      NeuralNetwork.relu ((Matrix.of ![![(1 : ℝ), 0, 0, 0], ![-1, 0, 0, 0],
        ![0, 1, 0, 0], ![0, -1, 0, 0]]).mulVec ![x.ofLp 0, x.ofLp 1, 0, 0] j + 0)) + 0) 0 = _
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero,
    Matrix.cons_mulVec, one_mul, zero_mul, neg_mul, zero_add, Matrix.empty_mulVec,
    Pi.add_apply, Pi.zero_apply]
  linarith [relu_add_relu_neg (x.ofLp 0), relu_add_relu_neg (x.ofLp 1)]

/-- Global continuity of `cosPolyNN`, certified via `continuous_feedforwardLyapunovCandidate`. -/
@[continuity, fun_prop]
theorem continuous_cosPolyNN : Continuous cosPolyNN := by
  refine continuous_feedforwardLyapunovCandidate cosPolyMLP rfl cosPolyEmbed cosPolyMLPParams ?_ ?_
  · have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)
    rw [show (fun x ↦ cosPolyEmbed (singletonCompact x)) =
        fun x ↦ ![x.ofLp 0, x.ofLp 1, (0 : ℝ), 0] from funext cosPolyEmbed_singletonCompact]
    exact continuous_pi fun i ↦ by fin_cases i <;>
      [exact hc0; exact hc1; exact continuous_const; exact continuous_const]
  · exact fun _ ↦ NeuralNetwork.continuous_relu

private lemma cosPoly_step_nn_eq (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    |((cosPolyDynamics (x, w)).ofLp 0)| + |((cosPolyDynamics (x, w)).ofLp 1)| =
      |Real.cos (cosPolyLyapunov x) - w * cosPolyLyapunov x| * (|x.ofLp 0| + |x.ofLp 1|) := by
  simp only [cosPolyDynamics_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, cosPolyLyapunov_apply]
  ring

private lemma enlargeQuadCondition_cosPoly {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    EnlargeQuadCondition cosPolyDynamics (cosPolyDisturbance 1 2) cosPolyVerifDomain
      cosPolyConstraintFn cosPolyLyapunov (cosPolyRho 1 2 ε) (9 / 20)
      ((cosPolyRho 1 2 ε) ^ 2 * (2 - cosPolyRho 1 2 ε)) := by
  set c₁ := cosPolyRho 1 2 ε
  have hc₁_pos : 0 < c₁ := cosPolyRho_pos 2 (by simpa using hε1)
  have hc₁_lt : c₁ < 9 / 20 :=
    (cosPolyRho_le_cosPolyRhoPos 1 2 ε).trans_lt cosPolyRhoPos_two_lt_nine_twentieths
  rw [enlargeQuadCondition_def]
  rintro x _ w hw ⟨hc1_le, h_le⟩
  obtain ⟨hw1, hw2⟩ := mem_cosPolyDisturbance.mp hw
  set s := cosPolyLyapunov x
  have hcos_hi : Real.cos s - w * s ≤ 1 - c₁ := by
    have : 1 * c₁ ≤ w * s := mul_le_mul hw1 hc1_le hc₁_pos.le (by positivity)
    linarith [Real.cos_le_one s]
  have hcos_lo : -(1 - c₁) ≤ Real.cos s - w * s := by
    have hlow : 1 - s ^ 2 / 2 - 2 * s ≤ Real.cos s - w * s := by
      have : w * s ≤ 2 * s := mul_le_mul_of_nonneg_right hw2 (cosPolyLyapunov_nonneg x)
      linarith [one_sub_sq_div_two_le_cos s]
    exact le_trans (by nlinarith) hlow
  have hsq : (Real.cos s - w * s) ^ 2 ≤ (1 - c₁) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hcos_lo, hcos_hi⟩) 2
  have hstep : cosPolyLyapunov (cosPolyDynamics (x, w)) ≤ (1 - c₁) ^ 2 * s := by
    rw [cosPolyLyapunov_step]
    exact mul_le_mul_of_nonneg_right hsq (cosPolyLyapunov_nonneg x)
  have hmul : c₁ * (2 - c₁) * c₁ ≤ c₁ * (2 - c₁) * s :=
    mul_le_mul_of_nonneg_left hc1_le (mul_nonneg hc₁_pos.le (by linarith))
  have hdec : cosPolyLyapunov (cosPolyDynamics (x, w)) - s ≤ -(c₁ ^ 2 * (2 - c₁)) := by
    linarith [show (1 - c₁) ^ 2 * s - s = -(c₁ * (2 - c₁) * s) by ring,
      show c₁ ^ 2 * (2 - c₁) = c₁ * (2 - c₁) * c₁ by ring]
  have hstep_le : cosPolyLyapunov (cosPolyDynamics (x, w)) ≤ 9 / 20 := by
    have : 0 ≤ c₁ ^ 2 * (2 - c₁) := mul_nonneg (sq_nonneg c₁) (by linarith)
    linarith
  refine ⟨hdec, ?_,
    (cosPoly_ball_subset_safeSet_and_verif (by norm_num : (9 / 20 : ℝ) < 1 / 2) hstep_le).2⟩
  rw [cosPolyConstraintFn_apply]
  exact mem_cosPolySafeSet.mp (cosPoly_ball_subset_safeSet_and_verif
    (by norm_num : (9 / 20 : ℝ) < 1 / 2) h_le).1

private lemma neuralInclusionCondition_cosPoly :
    NeuralInclusionCondition cosPolyDynamics (cosPolyDisturbance 1 2) cosPolyVerifDomain
      cosPolyLyapunov cosPolyNN (9 / 20) (3 / 5) (4 / 5) := by
  rw [neuralInclusionCondition_def]
  rintro x _ w hw hω
  obtain ⟨hw1, hw2⟩ := mem_cosPolyDisturbance.mp hw
  rw [cosPolyNN_eq] at hω ⊢
  have hν_le : cosPolyLyapunov x ≤ (3 / 5 : ℝ) ^ 2 := by
    rw [cosPolyLyapunov_eq_coord_sq]
    have hsq : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 ≤ (|x.ofLp 0| + |x.ofLp 1|) ^ 2 := by
      nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1), sq_abs (x.ofLp 0),
        sq_abs (x.ofLp 1)]
    exact hsq.trans (pow_le_pow_left₀ (by positivity) hω 2)
  set s := cosPolyLyapunov x
  have hcos_hi : Real.cos s - w * s ≤ 1 := by
    have : 0 ≤ w * s := mul_nonneg (by linarith) (cosPolyLyapunov_nonneg x)
    linarith [Real.cos_le_one s]
  have hcos_lo : -1 ≤ Real.cos s - w * s := by
    have : w * s ≤ 2 * s := mul_le_mul_of_nonneg_right hw2 (cosPolyLyapunov_nonneg x)
    nlinarith [one_sub_sq_div_two_le_cos s, cosPolyLyapunov_nonneg x]
  have habs : |Real.cos s - w * s| ≤ 1 := abs_le.mpr ⟨hcos_lo, hcos_hi⟩
  refine ⟨by linarith, ?_⟩
  rw [cosPoly_step_nn_eq]
  nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]

private lemma neuralDecreaseCondition_cosPoly :
    NeuralDecreaseCondition cosPolyDynamics (cosPolyDisturbance 1 2) cosPolyVerifDomain
      cosPolyConstraintFn cosPolyNN (3 / 5) (4 / 5) (27 / 250) := by
  rw [neuralDecreaseCondition_def]
  rintro x hxXv w hw ⟨hlo, hhi⟩
  obtain ⟨hw1, hw2⟩ := mem_cosPolyDisturbance.mp hw
  simp only [cosPolyNN_eq] at hlo hhi ⊢
  have hs_lo : (9 / 50 : ℝ) ≤ cosPolyLyapunov x := by
    rw [cosPolyLyapunov_eq_coord_sq]
    have hsq : (|x.ofLp 0| + |x.ofLp 1|) ^ 2 ≤ 2 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) := by
      nlinarith [sq_abs (x.ofLp 0), sq_abs (x.ofLp 1), sq_nonneg (|x.ofLp 0| - |x.ofLp 1|)]
    nlinarith
  have hs_hi : cosPolyLyapunov x ≤ 16 / 25 := by
    rw [cosPolyLyapunov_eq_coord_sq]
    have hsq : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 ≤ (|x.ofLp 0| + |x.ofLp 1|) ^ 2 := by
      nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1), sq_abs (x.ofLp 0),
        sq_abs (x.ofLp 1)]
    nlinarith
  set s := cosPolyLyapunov x
  have hcos_hi : Real.cos s - w * s ≤ 41 / 50 := by
    have : 1 * s ≤ w * s := mul_le_mul_of_nonneg_right hw1 (cosPolyLyapunov_nonneg x)
    linarith [Real.cos_le_one s]
  have hcos_lo : -(41 / 50 : ℝ) ≤ Real.cos s - w * s := by
    have : w * s ≤ 2 * s := mul_le_mul_of_nonneg_right hw2 (cosPolyLyapunov_nonneg x)
    nlinarith [one_sub_sq_div_two_le_cos s]
  have habs : |Real.cos s - w * s| ≤ 41 / 50 := abs_le.mpr ⟨hcos_lo, hcos_hi⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [cosPoly_step_nn_eq]
    nlinarith
  · rw [cosPolyConstraintFn_apply]
    linarith [le_abs_self (x.ofLp 0), le_abs_self (x.ofLp 1)]
  · rw [mem_cosPolyVerifDomain] at hxXv ⊢
    intro i
    simp only [cosPolyDynamics_apply, PiLp.smul_apply, smul_eq_mul, ← cosPolyLyapunov_apply]
    rw [← abs_le, abs_mul]
    have hi_le : |x.ofLp i| ≤ 1 := abs_le.mpr (hxXv i)
    have hf_le : |Real.cos s - w * s| ≤ 1 := habs.trans (by norm_num)
    exact (mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)).trans (by simpa using hi_le)

/-- Certified neural safe robust ROA theorem on `cosPolyDynamics` via the 4-neuron ReLU `MLPSpec`
`cosPolyNN`, together with a concrete witness strictly outside the initial quadratic ROA
`ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho 1 2 ε)` and even outside the enlarged
ellipsoid `verifSublevelSet cosPolyVerifDomain cosPolyLyapunov (9 / 20)`. -/
theorem isSafeRobustROA_cosPoly_neural_strict_enlargement {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsSafeRobustROA cosPolyDynamics (cosPolyDisturbance 1 2) cosPolySafeSet
        {(0 : EuclideanSpace ℝ (Fin 2))}
        (verifSublevelSet cosPolyVerifDomain cosPolyNN (4 / 5)) ∧
      ∃ x ∈ verifSublevelSet cosPolyVerifDomain cosPolyNN (4 / 5),
        x ∉ ProbabilityTheory.sublevelSet cosPolyLyapunov (cosPolyRho 1 2 ε) ∧
        x ∉ verifSublevelSet cosPolyVerifDomain cosPolyLyapunov (9 / 20) := by
  have hc₁_pos : 0 < cosPolyRho 1 2 ε := cosPolyRho_pos 2 (by simpa using hε1)
  have hc₁_lt : cosPolyRho 1 2 ε < 9 / 20 :=
    (cosPolyRho_le_cosPolyRhoPos 1 2 ε).trans_lt cosPolyRhoPos_two_lt_nine_twentieths
  have hsafe_sub : {x : EuclideanSpace ℝ (Fin 2) | cosPolyConstraintFn x < 1} ⊆ cosPolySafeSet :=
    fun x (hx : cosPolyConstraintFn x < 1) ↦
      mem_cosPolySafeSet.mpr (by simpa only [cosPolyConstraintFn_apply] using hx)
  have hne : (verifSublevelSet cosPolyVerifDomain cosPolyNN (4 / 5)).Nonempty :=
    ⟨0, mem_verifSublevelSet.mpr ⟨mem_cosPolyVerifDomain.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩,
      by simp [cosPolyNN_eq]; norm_num⟩⟩
  have hroa := isSafeRobustROA_enlarge_neural_singleton
    (isInitialSublevelROA_cosPoly_benchmark hε0 hε1) hsafe_sub
    ⟨1, mem_cosPolyDisturbance.mpr ⟨by norm_num, by norm_num⟩⟩
    hc₁_lt (mul_pos (sq_pos_of_pos hc₁_pos) (by linarith)) (enlargeQuadCondition_cosPoly hε0 hε1)
    (by norm_num : (0 : ℝ) < 27 / 250) neuralInclusionCondition_cosPoly
    neuralDecreaseCondition_cosPoly continuous_cosPolyNN.continuousOn hne
  refine ⟨hroa, WithLp.toLp 2 ![-(4 / 5 : ℝ), 0], ?_, ?_, ?_⟩
  · rw [mem_verifSublevelSet, cosPolyNN_eq]
    refine ⟨mem_cosPolyVerifDomain.mpr fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, add_zero]
    norm_num
  · rw [ProbabilityTheory.mem_sublevelSet_iff, cosPolyLyapunov_eq_coord_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [cosPolyRho_le_cosPolyRhoPos 1 2 ε, cosPolyRhoPos_two_lt_nine_twentieths]
  · rw [mem_verifSublevelSet, not_and]
    intro _
    rw [cosPolyLyapunov_eq_coord_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end NeuralROAEnlargement

end Papers.arxiv_2603_03082

end
