module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Umar B. Niazi, Michelle S. Chong, Amr
   Alanwar, Karl H. Johansson, "Secure Set-based State Estimation for Safety-Critical
   Applications under Adversarial Attacks on Sensors", arXiv:2309.05075 (v4),
   https://arxiv.org/abs/2309.05075, DOI: https://doi.org/10.1145/3837859. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05075.Defs

/-!
# State Inclusion, Estimation Error, and Attack Detection, Identification, and Filtering

This module formalizes the state-inclusion guarantees, overbounding-zonotope estimation error
bounds, and attack detection, identification, and filtering results of `arXiv:2309.05075v4`
(Sections 4.3–4.6 and Section 5) under standard Lean axioms:

- **Safe sensor inclusion and set-based agreement (`\label{thm:safe-agreement}`)**:
  `state_mem_outputMeasSet_of_mem_safeSensors`, `state_mem_measUpdateSet_of_mem_safeSensors`,
  `exists_sensorCombination_subset_safeSensors`, `safe_agreement`, `s3e_safe_agreement`, and the
  contrapositive detection criterion `exists_attackedSensor_of_agreementSet_eq_empty`.
- **Recursive S3E state inclusion (`\label{thm:estimated-inclusion}`)**:
  `state_mem_s3eEstimatedSet`, `state_mem_s3eTimeUpdateSet`, and `estimated_inclusion`.
- **Overbounding zonotope estimation error (`\label{sec:set-vs-point-based}`)**:
  `overbounding_zonotope_error_bound` establishing both
  $\|\hat{c}_x(k) - x(k)\|_\infty \le \mathrm{rad}(\bar{\mathcal{X}}_k)$ and the sharp Euclidean
  bound $\|\hat{c}_x(k) - x(k)\|_2 \le \sqrt{n_x}\,\mathrm{rad}(\bar{\mathcal{X}}_k)$, paired with
  `counterexample_overbounding_zonotope_unscaled_l2_bound`.
- **Attack detection (`\label{prop:detection-multisets}`)**:
  `attack_detection_of_iInter_agreementSet_empty` and `s3e_attack_detection`.
- **Attack identification via measurement update (`\label{thm:attack-detect-meas-update}`)**:
  `measUpdateSet_eq_empty_of_center_dist_gt`, `measUpdateSet_eq_empty_of_attack_norm_gt`,
  `mem_attackedSensors_of_measUpdateSet_eq_empty`,
  `measUpdateSet_eq_empty_of_deterministic_attack_norm_gt`,
  `attack_norm_le_of_measUpdateSet_nonempty`, and `counterexample_thm3_minus_sign`.
- **Attack filtering via agreement sets (`\label{prop:detection-agreementset}`)**:
  `attackedAgreementSet`, `safeAgreementSet`, `agreementSet_eq_safe_inter_attacked`,
  `agreementSet_eq_empty_of_center_sub_norm_gt`, `agreementSet_eq_empty_of_center_norm_gt`,
  `center_norm_le_of_agreementSet_nonempty`, and `counterexample_prop2_minus_sign`.
- **Attack filtering and identification algorithm (`\label{alg:detection}`)**:
  `alg2SafeSensors`, `alg2AttackedSensors`, `one_le_c_J_of_isRedundantlyObservable`,
  `remark1_safeSensors_subset_alg2SafeSensors`,
  `remark1_alg2AttackedSensors_subset_attackedSensors`, `cumulativeAttackedSensors`,
  `cumulativeAttackedSensors_mono`, and `cumulativeAttackedSensors_subset_attackedSensors`.

## Main declarations

- `Papers.arxiv_2309_05075.safe_agreement`, `Papers.arxiv_2309_05075.s3e_safe_agreement`,
  `Papers.arxiv_2309_05075.exists_attackedSensor_of_agreementSet_eq_empty`
- `Papers.arxiv_2309_05075.state_mem_s3eEstimatedSet`,
  `Papers.arxiv_2309_05075.state_mem_s3eTimeUpdateSet`,
  `Papers.arxiv_2309_05075.estimated_inclusion`
- `Papers.arxiv_2309_05075.overbounding_zonotope_error_bound`,
  `Papers.arxiv_2309_05075.counterexample_overbounding_zonotope_unscaled_l2_bound`
- `Papers.arxiv_2309_05075.attack_detection_of_iInter_agreementSet_empty`,
  `Papers.arxiv_2309_05075.s3e_attack_detection`
- `Papers.arxiv_2309_05075.measUpdateSet_eq_empty_of_center_dist_gt`,
  `Papers.arxiv_2309_05075.measUpdateSet_eq_empty_of_attack_norm_gt`,
  `Papers.arxiv_2309_05075.mem_attackedSensors_of_measUpdateSet_eq_empty`,
  `Papers.arxiv_2309_05075.measUpdateSet_eq_empty_of_deterministic_attack_norm_gt`,
  `Papers.arxiv_2309_05075.attack_norm_le_of_measUpdateSet_nonempty`,
  `Papers.arxiv_2309_05075.counterexample_thm3_minus_sign`
- `Papers.arxiv_2309_05075.attackedAgreementSet`, `Papers.arxiv_2309_05075.safeAgreementSet`,
  `Papers.arxiv_2309_05075.agreementSet_eq_safe_inter_attacked`,
  `Papers.arxiv_2309_05075.agreementSet_eq_empty_of_center_sub_norm_gt`,
  `Papers.arxiv_2309_05075.agreementSet_eq_empty_of_center_norm_gt`,
  `Papers.arxiv_2309_05075.counterexample_prop2_minus_sign`
- `Papers.arxiv_2309_05075.alg2SafeSensors`, `Papers.arxiv_2309_05075.alg2AttackedSensors`,
  `Papers.arxiv_2309_05075.one_le_c_J_of_isRedundantlyObservable`,
  `Papers.arxiv_2309_05075.remark1_safeSensors_subset_alg2SafeSensors`,
  `Papers.arxiv_2309_05075.remark1_alg2AttackedSensors_subset_attackedSensors`,
  `Papers.arxiv_2309_05075.cumulativeAttackedSensors`

## Source correspondence

- `main_v3.tex` `\label{thm:safe-agreement}`:
  `state_mem_outputMeasSet_of_mem_safeSensors`, `state_mem_measUpdateSet_of_mem_safeSensors`,
  `exists_sensorCombination_subset_safeSensors`, `safe_agreement`,
  `exists_attackedSensor_of_agreementSet_eq_empty`.
- `\label{thm:estimated-inclusion}`: `state_mem_s3eEstimatedSet`,
  `state_mem_s3eTimeUpdateSet`, `s3e_safe_agreement`, `estimated_inclusion`.
- `\label{sec:set-vs-point-based}`, `\label{eq:overbounding_zono}`, & `\label{eq:zono_inclusion}`:
  `overbounding_zonotope_error_bound`, `counterexample_overbounding_zonotope_unscaled_l2_bound`.
- `\label{prop:detection-multisets}` & `\label{eq:attack-detection-suff-cond}`:
  `attack_detection_of_iInter_agreementSet_empty`, `s3e_attack_detection`.
- `\label{thm:attack-detect-meas-update}` & `\label{eq:detection-meas-update}`:
  `measUpdateSet_eq_empty_of_center_dist_gt`, `measUpdateSet_eq_empty_of_attack_norm_gt`,
  `mem_attackedSensors_of_measUpdateSet_eq_empty`,
  `measUpdateSet_eq_empty_of_deterministic_attack_norm_gt`,
  `attack_norm_le_of_measUpdateSet_nonempty`, `counterexample_thm3_minus_sign`.
- `\label{prop:detection-agreementset}` & `\label{eq:attack-detect-agreement-protocol}`:
  `attackedAgreementSet`, `safeAgreementSet`, `agreementSet_eq_safe_inter_attacked`,
  `agreementSet_eq_empty_of_center_sub_norm_gt`, `agreementSet_eq_empty_of_center_norm_gt`,
  `center_norm_le_of_agreementSet_nonempty`, `counterexample_prop2_minus_sign`.
- `\label{sec:attack_detection}` & `\label{alg:detection}`:
  `alg2SafeSensors`, `alg2AttackedSensors`, `one_le_c_J_of_isRedundantlyObservable`,
  `remark1_safeSensors_subset_alg2SafeSensors`,
  `remark1_alg2AttackedSensors_subset_attackedSensors`, `cumulativeAttackedSensors`,
  `cumulativeAttackedSensors_mono`, `cumulativeAttackedSensors_subset_attackedSensors`.
-/

public section

open Convex Finset Function Matrix Set
open scoped Pointwise

namespace Papers.arxiv_2309_05075

/-! ### Safe Sensor Inclusion and Set-Based Agreement -/

/-- If sensor $i$ is uncompromised at time $k$ ($i \in \mathsf{S}_k$) and its measurement noise lies
in $\mathcal{V}_i$, then the true noise-free output $C_i x(k)$ belongs to sensor $i$'s output
measurement set $\mathcal{Y}_k^i$. -/
theorem state_mem_outputMeasSet_of_mem_safeSensors {n_x p : ℕ} {m : Fin p → ℕ}
    {ξ_v : Type*} [Fintype ξ_v]
    {C : ∀ j : Fin p, Matrix (Fin (m j)) (Fin n_x) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v a y : ∀ j : Fin p, ℕ → EuclideanSpace ℝ (Fin (m j))}
    {i : Fin p} {V_i : CenteredZonotope (Fin (m i)) ξ_v} {k : ℕ}
    (hmeas : IsSensorMeasurement C x v a y)
    (hv : v i k ∈ V_i.toSet) (hsafe : i ∈ safeSensors a k) :
    WithLp.toLp 2 (C i *ᵥ (x k).ofLp) ∈ outputMeasSet (y i k) V_i := by
  have ha0 : a i k = 0 := mem_safeSensors_iff.mp hsafe
  have hy_sub : y i k - v i k = WithLp.toLp 2 (C i *ᵥ (x k).ofLp) := by
    rw [isSensorMeasurement_iff.mp hmeas i k, ha0, add_zero, add_sub_cancel_right]
  rw [outputMeasSet_eq_singleton_sub]
  have hsub : y i k - v i k ∈ ({y i k} : Set (EuclideanSpace ℝ (Fin (m i)))) - V_i.toSet :=
    Set.sub_mem_sub (Set.mem_singleton (y i k)) hv
  rwa [hy_sub] at hsub

/-- If $x(k) \in \hat{\mathcal{X}}_{\mathrm{pred}}$, sensor $i$ is uncompromised at time $k$, and
$v_i(k) \in \mathcal{V}_i$, then $x(k)$ belongs to sensor $i$'s measurement update set
$\hat{\mathcal{Z}}_k^i$, which is therefore nonempty. -/
theorem state_mem_measUpdateSet_of_mem_safeSensors {n_x p : ℕ} {m : Fin p → ℕ}
    {ξ_v : Type*} [Fintype ξ_v] {X_pred : Set (EuclideanSpace ℝ (Fin n_x))}
    {C : ∀ j : Fin p, Matrix (Fin (m j)) (Fin n_x) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v a y : ∀ j : Fin p, ℕ → EuclideanSpace ℝ (Fin (m j))}
    {i : Fin p} {V_i : CenteredZonotope (Fin (m i)) ξ_v} {k : ℕ}
    (hx : x k ∈ X_pred) (hmeas : IsSensorMeasurement C x v a y)
    (hv : v i k ∈ V_i.toSet) (hsafe : i ∈ safeSensors a k) :
    x k ∈ measUpdateSet X_pred (C i) (y i k) V_i ∧
      (measUpdateSet X_pred (C i) (y i k) V_i).Nonempty := by
  have hmem : x k ∈ measUpdateSet X_pred (C i) (y i k) V_i :=
    mem_measUpdateSet_iff.mpr ⟨hx, state_mem_outputMeasSet_of_mem_safeSensors hmeas hv hsafe⟩
  exact ⟨hmem, ⟨x k, hmem⟩⟩

/-- Whenever at most $q < p$ sensors are attacked and $c_{\mathsf{J}} \le p - q$, at every time
$k \in \mathbb{N}$ there exists a $c_{\mathsf{J}}$-element sensor combination
$\mathsf{J} \subseteq \mathsf{S}_k$ consisting solely of uncompromised sensors. -/
theorem exists_sensorCombination_subset_safeSensors {p q c_J : ℕ} {m : Fin p → ℕ}
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    (ha : IsMaxAttackedSensors a q) (hc_J : c_J ≤ p - q) (k : ℕ) :
    ∃ J ∈ sensorCombinations p c_J, J ⊆ safeSensors a k := by
  have hcard : c_J ≤ (safeSensors a k).card := hc_J.trans (card_safeSensors_ge ha k)
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨J, mem_sensorCombinations_iff.mpr hJcard, hJsub⟩

section S3EInclusion

variable {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
  {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
  {C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ}
  {W : CenteredZonotope (Fin n_x) (Fin ξ_w)}
  {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
  {X₀ : Set (EuclideanSpace ℝ (Fin n_x))} {q c_J : ℕ}
  {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
  {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
  {v a y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}

/-- Under `StandingAssumptions` and prior inclusion $x(k) \in \hat{\mathcal{X}}_{\mathrm{pred}}$,
there exists a $c_{\mathsf{J}}$-sensor combination $\mathsf{J}$ whose agreement set is nonempty and
contains the true state $x(k)$. -/
theorem safe_agreement {X_pred : Set (EuclideanSpace ℝ (Fin n_x))} {k : ℕ}
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y) (hx : x k ∈ X_pred) :
    ∃ J ∈ sensorCombinations p c_J,
      (agreementSet (fun i ↦ measUpdateSet X_pred (C i) (y i k) (V i)) J).Nonempty ∧
        x k ∈ agreementSet (fun i ↦ measUpdateSet X_pred (C i) (y i k) (V i)) J := by
  obtain ⟨J, hJcomb, hJsafe⟩ :=
    exists_sensorCombination_subset_safeSensors hAssum.max_attacks
      (isRedundantlyObservable_iff.mp hAssum.redundant_obs).1 k
  have hxJ : x k ∈ agreementSet (fun i ↦ measUpdateSet X_pred (C i) (y i k) (V i)) J := by
    rw [mem_agreementSet_iff]
    exact fun i hi ↦ (state_mem_measUpdateSet_of_mem_safeSensors hx hAssum.sensor_meas
      (hAssum.meas_noise_mem i k) (hJsafe hi)).1
  exact ⟨J, hJcomb, ⟨x k, hxJ⟩, hxJ⟩

/-- Contrapositive agreement-emptiness certificate: under `StandingAssumptions` and
$x(k) \in \hat{\mathcal{X}}_{\mathrm{pred}}$, if the agreement set over $\mathsf{J}$ is empty, then
at least one sensor in $\mathsf{J}$ is compromised at time $k$. -/
theorem exists_attackedSensor_of_agreementSet_eq_empty
    {X_pred : Set (EuclideanSpace ℝ (Fin n_x))} {J : Finset (Fin p)} {k : ℕ}
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y) (hx : x k ∈ X_pred)
    (hemp : agreementSet (fun i ↦ measUpdateSet X_pred (C i) (y i k) (V i)) J = ∅) :
    ∃ i ∈ J, i ∈ attackedSensors a k := by
  by_contra! hall
  have hxJ : x k ∈ agreementSet (fun i ↦ measUpdateSet X_pred (C i) (y i k) (V i)) J := by
    rw [mem_agreementSet_iff]
    intro i hi
    have hna := hall i hi
    rw [mem_attackedSensors_iff, not_not] at hna
    exact (state_mem_measUpdateSet_of_mem_safeSensors hx hAssum.sensor_meas
      (hAssum.meas_noise_mem i k) (mem_safeSensors_iff.mpr hna)).1
  rw [hemp] at hxJ
  exact Set.notMem_empty (x k) hxJ

/-! ### Recursive S3E State Inclusion -/

/-- Under `StandingAssumptions`, the true state $x(k)$ lies in the recursive S3E estimated set
$\hat{\mathcal{X}}_k$ for every $k \in \mathbb{N}$. -/
theorem state_mem_s3eEstimatedSet
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y) :
    ∀ k : ℕ, x k ∈ s3eEstimatedSet A B C W V X₀ c_J u y k
  | 0 => by
      rw [s3eEstimatedSet_zero]
      exact hAssum.init_mem
  | k + 1 => by
      have ih := state_mem_s3eEstimatedSet hAssum k
      have hx_pred : x (k + 1) ∈ s3eTimeUpdateSet A B C W V X₀ c_J u y k := by
        rw [s3eTimeUpdateSet_def, isStateTrajectory_iff.mp hAssum.state_traj k]
        exact next_state_mem_timeUpdateSet A B (u k) ih (hAssum.proc_noise_mem k)
      obtain ⟨J, hJ, _, hxJ⟩ := safe_agreement hAssum hx_pred
      rw [s3eEstimatedSet_succ, mem_estimatedSetFromPred_iff]
      exact ⟨J, hJ, hxJ⟩

/-- Under `StandingAssumptions`, the next state $x(k + 1)$ lies in the S3E time-update set
$\hat{\mathcal{X}}_{k+1 \mid k}$ for every $k \in \mathbb{N}$. -/
theorem state_mem_s3eTimeUpdateSet
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y) (k : ℕ) :
    x (k + 1) ∈ s3eTimeUpdateSet A B C W V X₀ c_J u y k := by
  rw [s3eTimeUpdateSet_def, isStateTrajectory_iff.mp hAssum.state_traj k]
  exact next_state_mem_timeUpdateSet A B (u k)
    (state_mem_s3eEstimatedSet hAssum k) (hAssum.proc_noise_mem k)

/-- Under `StandingAssumptions`, at every step $k + 1$ there exists a $c_{\mathsf{J}}$-sensor
combination $\mathsf{J}$ whose S3E agreement set $\mathcal{I}_{k+1}^{\mathsf{J}}$ is nonempty and
contains $x(k + 1)$. -/
theorem s3e_safe_agreement
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y) (k : ℕ) :
    ∃ J ∈ sensorCombinations p c_J,
      (s3eAgreementSet A B C W V X₀ c_J u y k J).Nonempty ∧
        x (k + 1) ∈ s3eAgreementSet A B C W V X₀ c_J u y k J := by
  obtain ⟨J, hJ, hne, hxJ⟩ := safe_agreement hAssum (state_mem_s3eTimeUpdateSet hAssum k)
  have heq : s3eAgreementSet A B C W V X₀ c_J u y k J =
      agreementSet (fun i ↦ measUpdateSet (s3eTimeUpdateSet A B C W V X₀ c_J u y k)
        (C i) (y i (k + 1)) (V i)) J := by
    rw [s3eAgreementSet_def]
    congr 1; ext i; rw [s3eMeasUpdateSet_def]
  refine ⟨J, hJ, ?_, ?_⟩ <;> rwa [heq]

/-- Under `StandingAssumptions`, for every time step $k \ge 1$, the union-of-agreements estimate
$\hat{\mathcal{X}}_k$ contains the true state $x(k)$. -/
theorem estimated_inclusion
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y) {k : ℕ} (hk : 1 ≤ k) :
    x k ∈ s3eEstimatedSet A B C W V X₀ c_J u y k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨J, hJ, _, hxJ⟩ := safe_agreement hAssum (state_mem_s3eTimeUpdateSet hAssum k')
  rw [s3eEstimatedSet_succ, mem_estimatedSetFromPred_iff]
  exact ⟨J, hJ, hxJ⟩

/-! ### Overbounding Zonotope Estimation Error Bound and 2D Counterexample -/

/-- If a centered zonotope $\bar{\mathcal{X}}_k$ overbounds the S3E estimated set
$\hat{\mathcal{X}}_k$ under `StandingAssumptions`, then $x(k) \in \bar{\mathcal{X}}_k$,
$\|\hat{c}_x(k) - x(k)\|_\infty \le \mathrm{rad}(\bar{\mathcal{X}}_k)$, and
$\|\hat{c}_x(k) - x(k)\|_2 \le \sqrt{n_x}\,\mathrm{rad}(\bar{\mathcal{X}}_k)$. -/
theorem overbounding_zonotope_error_bound {ξ_bar : Type*} [Fintype ξ_bar]
    {X_bar : CenteredZonotope (Fin n_x) ξ_bar} {k : ℕ}
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y)
    (hsub : s3eEstimatedSet A B C W V X₀ c_J u y k ⊆ X_bar.toSet) :
    x k ∈ X_bar.toSet ∧
      ‖(X_bar.center - x k).ofLp‖ ≤ X_bar.radius ∧
      ‖X_bar.center - x k‖ ≤ Real.sqrt n_x * X_bar.radius := by
  have hx : x k ∈ X_bar.toSet := hsub (state_mem_s3eEstimatedSet hAssum k)
  have hpi : ‖(X_bar.center - x k).ofLp‖ ≤ X_bar.radius := by
    have hmem := (mem_hypercubeSet_iff_pi_norm_le X_bar.radius_nonneg).mp
      (X_bar.subset_hypercubeSet_radius hx)
    have hneg : (X_bar.center - x k).ofLp = -(x k - X_bar.center).ofLp := by ext i; simp
    rwa [hneg, norm_neg]
  have hl2 : ‖X_bar.center - x k‖ ≤ Real.sqrt n_x * X_bar.radius := by
    simpa [Fintype.card_fin] using X_bar.norm_sub_center_le_sqrt_mul_radius hx
  exact ⟨hx, hpi, hl2⟩

end S3EInclusion

private lemma radius_hypercubeZonotope_of_nonneg {n : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (CenteredZonotope.hypercubeZonotope c Δ).radius = Δ := by
  refine le_antisymm ?_ ?_
  · rw [← CenteredZonotope.subset_hypercubeSet_iff _ hΔ,
      CenteredZonotope.center_hypercubeZonotope, CenteredZonotope.toSet_hypercubeZonotope c hΔ]
  · let p : EuclideanSpace ℝ (Fin n) := c + WithLp.toLp 2 (fun _ : Fin n ↦ Δ)
    have hp : p ∈ (CenteredZonotope.hypercubeZonotope c Δ).toSet := by
      rw [CenteredZonotope.toSet_hypercubeZonotope c hΔ, mem_hypercubeSet_iff]
      intro i; simp [p, abs_of_nonneg hΔ]
    have hrad := mem_hypercubeSet_iff.mp
      ((CenteredZonotope.hypercubeZonotope c Δ).subset_hypercubeSet_radius hp) ⟨0, hn⟩
    simpa [p, abs_of_nonneg hΔ] using hrad

private lemma le_radius_of_hypercubeSet_subset {n : ℕ} {ξ : Type*} [Fintype ξ]
    (hn : 1 ≤ n) {c : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {Z : CenteredZonotope (Fin n) ξ} (hsub : hypercubeSet c Δ ⊆ Z.toSet) :
    Δ ≤ Z.radius := by
  let i₀ : Fin n := ⟨0, hn⟩
  let p₁ : EuclideanSpace ℝ (Fin n) := c + WithLp.toLp 2 (fun _ : Fin n ↦ Δ)
  let p₂ : EuclideanSpace ℝ (Fin n) := c - WithLp.toLp 2 (fun _ : Fin n ↦ Δ)
  have hp₁ : p₁ ∈ hypercubeSet c Δ :=
    mem_hypercubeSet_iff.mpr fun i ↦ by simp [p₁, abs_of_nonneg hΔ]
  have hp₂ : p₂ ∈ hypercubeSet c Δ :=
    mem_hypercubeSet_iff.mpr fun i ↦ by simp [p₂, abs_of_nonneg hΔ]
  have h₁ := abs_le.mp (mem_hypercubeSet_iff.mp (Z.subset_hypercubeSet_radius (hsub hp₁)) i₀)
  have h₂ := abs_le.mp (mem_hypercubeSet_iff.mp (Z.subset_hypercubeSet_radius (hsub hp₂)) i₀)
  simp only [p₁, p₂, PiLp.add_apply, PiLp.sub_apply] at h₁ h₂
  linarith

private lemma isRedundantlyObservable_one_const_one {n_x p q c_J : ℕ}
    (hc_le : c_J ≤ p - q) (hc_pos : 1 ≤ c_J) :
    IsRedundantlyObservable (1 : Matrix (Fin n_x) (Fin n_x) ℝ)
      (fun _ : Fin p ↦ (1 : Matrix (Fin n_x) (Fin n_x) ℝ)) q c_J := by
  rw [isRedundantlyObservable_iff]
  refine ⟨hc_le, fun J hJcard ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have hv0 := hv 0
  rw [pow_zero, Matrix.mul_one] at hv0
  ext r
  let idx : Sigma (fun _ : {i : Fin p // i ∈ J} ↦ Fin n_x) := Sigma.mk ⟨i₀, hi₀⟩ r
  have hr := congr_fun hv0 idx
  have hmul :
      (stackedSensorMatrix (m := fun _ ↦ n_x)
        (fun _ : Fin p ↦ (1 : Matrix (Fin n_x) (Fin n_x) ℝ)) J *ᵥ v) idx = v r := by
    change ∑ col : Fin n_x,
      stackedSensorMatrix (m := fun _ ↦ n_x) _ J idx col * v col = v r
    simp_rw [stackedSensorMatrix_apply]
    exact congr_fun (Matrix.one_mulVec v) r
  simpa [hmul] using hr

private lemma timeUpdateSet_one_zero_zero {n_x n_u : ℕ}
    (X_prev : Set (EuclideanSpace ℝ (Fin n_x))) :
    timeUpdateSet (1 : Matrix (Fin n_x) (Fin n_x) ℝ) (0 : Matrix (Fin n_x) (Fin n_u) ℝ)
      X_prev 0 (CenteredZonotope.hypercubeZonotope 0 0).toSet = X_prev := by
  have hW : (CenteredZonotope.hypercubeZonotope (0 : EuclideanSpace ℝ (Fin n_x)) 0).toSet =
      {0} := by
    rw [CenteredZonotope.toSet_hypercubeZonotope 0 le_rfl, hypercubeSet_zero]
  have hid : (fun z : EuclideanSpace ℝ (Fin n_x) ↦
      WithLp.toLp 2 ((1 : Matrix (Fin n_x) (Fin n_x) ℝ) *ᵥ z.ofLp)) = id := by
    ext z i; simp
  have hu0 : WithLp.toLp 2
      ((0 : Matrix (Fin n_x) (Fin n_u) ℝ) *ᵥ (0 : EuclideanSpace ℝ (Fin n_u)).ofLp) = 0 := by
    ext i; simp
  rw [timeUpdateSet_def, hW, hid, hu0]
  simp

/-- Two-dimensional counterexample under `StandingAssumptions` showing that even for a global
minimum-radius overbounding zonotope $\bar{\mathcal{X}}_1$ of $\hat{\mathcal{X}}_1$, the unscaled
Euclidean bound $\|\hat{c}_x(1) - x(1)\|_2 \le \mathrm{rad}(\bar{\mathcal{X}}_1)$ fails
($\sqrt{2} > 1$), so the $\sqrt{n_x}$ factor in `overbounding_zonotope_error_bound` cannot be
omitted. -/
theorem counterexample_overbounding_zonotope_unscaled_l2_bound.{u} :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (W : CenteredZonotope (Fin 2) (Fin 2))
      (V : Fin 2 → CenteredZonotope (Fin 2) (Fin 2)) (X₀ : Set (EuclideanSpace ℝ (Fin 2)))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (u : ℕ → EuclideanSpace ℝ (Fin 1))
      (w : ℕ → EuclideanSpace ℝ (Fin 2)) (v a y : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2))
      (X_bar : CenteredZonotope (Fin 2) (Fin 2)),
      StandingAssumptions A B C W V X₀ 1 1 x u w v a y ∧
      s3eEstimatedSet A B C W V X₀ 1 u y 1 = X_bar.toSet ∧
      (∀ {ξ : Type u} [Fintype ξ] (Z : CenteredZonotope (Fin 2) ξ),
        s3eEstimatedSet A B C W V X₀ 1 u y 1 ⊆ Z.toSet → X_bar.radius ≤ Z.radius) ∧
      X_bar.radius < ‖X_bar.center - x 1‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := 0
  let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let W : CenteredZonotope (Fin 2) (Fin 2) := CenteredZonotope.hypercubeZonotope 0 0
  let X_bar : CenteredZonotope (Fin 2) (Fin 2) := CenteredZonotope.hypercubeZonotope 0 1
  let V : Fin 2 → CenteredZonotope (Fin 2) (Fin 2) := fun _ ↦ X_bar
  let X₀ : Set (EuclideanSpace ℝ (Fin 2)) := X_bar.toSet
  let x1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x1
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := 0
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := 0
  let v : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ -x1
  let a : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2) := 0
  let y : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  have hXbar_set : X_bar.toSet = hypercubeSet 0 1 :=
    CenteredZonotope.toSet_hypercubeZonotope 0 zero_le_one
  have hx1_mem : x1 ∈ X_bar.toSet := by
    rw [hXbar_set, mem_hypercubeSet_iff]; intro i; simp [x1]
  have hv_mem : -x1 ∈ X_bar.toSet := by
    rw [hXbar_set, mem_hypercubeSet_iff]; intro i; simp [x1]
  have hw_mem : ∀ k : ℕ, w k ∈ W.toSet := fun _ ↦ by simp [w, W]
  have hAssum : StandingAssumptions A B C W V X₀ 1 1 x u w v a y := by
    refine ⟨?_, ?_, ?_, isRedundantlyObservable_one_const_one (by decide) (by decide),
      X_bar.isCompact_toSet.isBounded, hx1_mem, hw_mem, fun _ _ ↦ hv_mem⟩
    · rw [isStateTrajectory_iff]; intro k; ext i; simp [A, B, x, u, w, x1]
    · rw [isSensorMeasurement_iff]; intro i k; ext r; simp [C, x, v, a, y, x1]
    · rw [isMaxAttackedSensors_iff]
      refine ⟨by decide, fun k ↦ ?_⟩
      have hemp : attackedSensors a k = ∅ := by ext i; simp [a]
      simp [hemp]
  have hpred : s3eTimeUpdateSet A B C W V X₀ 1 u y 0 = X_bar.toSet := by
    rw [s3eTimeUpdateSet_def, s3eEstimatedSet_zero]
    exact timeUpdateSet_one_zero_zero X_bar.toSet
  have hout : ∀ i : Fin 2, outputMeasSet (y i 1) (V i) = X_bar.toSet := fun i ↦ by
    rw [outputMeasSet_def]; congr 1; ext <;> simp [y, V, X_bar]
  have hmeas_eq : ∀ i : Fin 2,
      measUpdateSet (s3eTimeUpdateSet A B C W V X₀ 1 u y 0) (C i) (y i 1) (V i) =
        X_bar.toSet := fun i ↦ by
    rw [hpred, measUpdateSet_def, hout i]; ext z; simp [C]
  have hest : s3eEstimatedSet A B C W V X₀ 1 u y 1 = X_bar.toSet := by
    rw [s3eEstimatedSet_succ]; ext z; rw [mem_estimatedSetFromPred_iff]
    constructor
    · rintro ⟨J, hJ, hzJ⟩
      have hcard : J.card = 1 := mem_sensorCombinations_iff.mp hJ
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
      have hz := mem_agreementSet_iff.mp hzJ i₀ hi₀
      rwa [hmeas_eq i₀] at hz
    · intro hz
      refine ⟨{0}, by simp, mem_agreementSet_iff.mpr fun j _ ↦ ?_⟩
      rwa [hmeas_eq j]
  have hrad : X_bar.radius = 1 := radius_hypercubeZonotope_of_nonneg (by decide) 0 zero_le_one
  refine ⟨A, B, C, W, V, X₀, x, u, w, v, a, y, X_bar, hAssum, hest, ?_, ?_⟩
  · intro ξ _ Z hsub
    rw [hrad]
    rw [hest, hXbar_set] at hsub
    exact le_radius_of_hypercubeSet_subset (by decide) zero_le_one hsub
  · rw [hrad]
    have hnorm_sq : ‖X_bar.center - x 1‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [X_bar, x, x1]
    have hlt_sq : (1 : ℝ) ^ 2 < ‖X_bar.center - x 1‖ ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt_sq

/-! ### Attack Detection -/

section AttackDetection

variable {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
  {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
  {C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ}
  {W : CenteredZonotope (Fin n_x) (Fin ξ_w)}
  {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
  {X₀ : Set (EuclideanSpace ℝ (Fin n_x))} {q c_J : ℕ}
  {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
  {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
  {v a y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}

/-- Sufficient condition for attack detection: under `StandingAssumptions` and
$x(k) \in \hat{\mathcal{X}}_{\mathrm{pred}}$, if the intersection of all $c_{\mathsf{J}}$-sensor
agreement sets is empty, then at least one sensor is compromised at time $k$
($\mathsf{A}_k \ne \emptyset$, equivalently $|\mathsf{S}_k| < p$). -/
theorem attack_detection_of_iInter_agreementSet_empty
    {X_pred : Set (EuclideanSpace ℝ (Fin n_x))} {k : ℕ}
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y) (hx : x k ∈ X_pred)
    (hemp :
      (⋂ J ∈ sensorCombinations p c_J,
        agreementSet (fun i ↦ measUpdateSet X_pred (C i) (y i k) (V i)) J) = ∅) :
    (attackedSensors a k).Nonempty ∧ (safeSensors a k).card < p := by
  have hne : (attackedSensors a k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hatk_emp
    have hx_inter : x k ∈ ⋂ J ∈ sensorCombinations p c_J,
        agreementSet (fun i ↦ measUpdateSet X_pred (C i) (y i k) (V i)) J := by
      rw [Set.mem_iInter₂]
      intro J _
      rw [mem_agreementSet_iff]
      intro i _
      have hsafe : i ∈ safeSensors a k := by simp [safeSensors_eq_sdiff, hatk_emp]
      exact (state_mem_measUpdateSet_of_mem_safeSensors hx hAssum.sensor_meas
        (hAssum.meas_noise_mem i k) hsafe).1
    rw [hemp] at hx_inter
    exact Set.notMem_empty (x k) hx_inter
  have hpos : 0 < (attackedSensors a k).card := Finset.card_pos.mpr hne
  have hsum := card_safeSensors_add_card_attackedSensors a k
  exact ⟨hne, by omega⟩

/-- S3E attack detection at step $k + 1$: under `StandingAssumptions`, if the intersection of all
S3E agreement sets $\mathcal{I}_{k+1}^{\mathsf{J}}$ is empty, then at least one sensor is
compromised at time $k + 1$. -/
theorem s3e_attack_detection {k : ℕ}
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y)
    (hemp : (⋂ J ∈ sensorCombinations p c_J, s3eAgreementSet A B C W V X₀ c_J u y k J) = ∅) :
    (attackedSensors a (k + 1)).Nonempty ∧ (safeSensors a (k + 1)).card < p := by
  refine attack_detection_of_iInter_agreementSet_empty hAssum
    (state_mem_s3eTimeUpdateSet hAssum k) ?_
  convert hemp using 1
  refine Set.iInter₂_congr fun J _ ↦ ?_
  rw [s3eAgreementSet_def]; congr 1; ext i; rw [s3eMeasUpdateSet_def]

end AttackDetection

/-! ### Attack Identification via Measurement Update and Counterexample -/

/-- Center-separation criterion for an empty measurement update: if
$\hat{\mathcal{X}}_{\mathrm{pred}} \subseteq \bar{\mathcal{X}}$ and the Euclidean distance between
$C_i c_x$ and the center of $\mathcal{Y}_k^i$ exceeds
$\sqrt{m_i}\,(\mathrm{rad}(C_i \bar{\mathcal{X}}) + \mathrm{rad}(\mathcal{V}_i))$, then
$\hat{\mathcal{Z}}_k^i = \emptyset$. -/
theorem measUpdateSet_eq_empty_of_center_dist_gt {n_x m_i : ℕ}
    {ξ_bar ξ_v : Type*} [Fintype ξ_bar] [Fintype ξ_v]
    {X_pred : Set (EuclideanSpace ℝ (Fin n_x))} {X_bar : CenteredZonotope (Fin n_x) ξ_bar}
    {C_i : Matrix (Fin m_i) (Fin n_x) ℝ} {y_ik : EuclideanSpace ℝ (Fin m_i)}
    {V_i : CenteredZonotope (Fin m_i) ξ_v}
    (hsub : X_pred ⊆ X_bar.toSet)
    (hdist :
      Real.sqrt m_i * ((X_bar.map C_i).radius + V_i.radius) <
        ‖WithLp.toLp 2 (C_i *ᵥ X_bar.center.ofLp) -
          (outputMeasZonotope y_ik V_i).center‖) :
    measUpdateSet X_pred C_i y_ik V_i = ∅ := by
  have hdisj : (X_bar.map C_i).toSet ∩ (outputMeasZonotope y_ik V_i).toSet = ∅ := by
    refine disjoint_of_center_dist_gt_sqrt_mul_radius_add
      (X_bar.map C_i).radius_nonneg (outputMeasZonotope y_ik V_i).radius_nonneg
      (X_bar.map C_i).subset_hypercubeSet_radius
      (outputMeasZonotope y_ik V_i).subset_hypercubeSet_radius ?_
    simpa [Fintype.card_fin] using hdist
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨hz_pred, hCz⟩ := mem_measUpdateSet_iff.mp hz
  have h1 : WithLp.toLp 2 (C_i *ᵥ z.ofLp) ∈ (X_bar.map C_i).toSet := by
    rw [CenteredZonotope.toSet_map]; exact ⟨z, hsub hz_pred, rfl⟩
  have h2 : WithLp.toLp 2 (C_i *ᵥ z.ofLp) ∈ (outputMeasZonotope y_ik V_i).toSet := by
    rwa [← outputMeasSet_def]
  have hmem : WithLp.toLp 2 (C_i *ᵥ z.ofLp) ∈
      (X_bar.map C_i).toSet ∩ (outputMeasZonotope y_ik V_i).toSet := ⟨h1, h2⟩
  rw [hdisj] at hmem
  exact Set.notMem_empty _ hmem

/-- Sharp sufficient attack-magnitude condition forcing an empty measurement update: if
$\hat{\mathcal{X}}_{\mathrm{pred}} \subseteq \bar{\mathcal{X}}$ and
$\|a_i(k)\|_2 > \sqrt{m_i}\,(\mathrm{rad}(C_i \bar{\mathcal{X}}) + \mathrm{rad}(\mathcal{V}_i)) +
\|C_i(x(k) - c_x) + v_i(k) - c_{v_i}\|_2$, then $\hat{\mathcal{Z}}_k^i = \emptyset$. -/
theorem measUpdateSet_eq_empty_of_attack_norm_gt {n_x p : ℕ} {m : Fin p → ℕ}
    {ξ_bar : Type*} [Fintype ξ_bar] {ξ_v : Fin p → Type*} [∀ j, Fintype (ξ_v j)]
    {X_pred : Set (EuclideanSpace ℝ (Fin n_x))} {X_bar : CenteredZonotope (Fin n_x) ξ_bar}
    {C : ∀ j : Fin p, Matrix (Fin (m j)) (Fin n_x) ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v a y : ∀ j : Fin p, ℕ → EuclideanSpace ℝ (Fin (m j))}
    {V : ∀ j : Fin p, CenteredZonotope (Fin (m j)) (ξ_v j)} {i : Fin p} {k : ℕ}
    (hmeas : IsSensorMeasurement C x v a y) (hsub : X_pred ⊆ X_bar.toSet)
    (ha :
      Real.sqrt (m i) * ((X_bar.map (C i)).radius + (V i).radius) +
          ‖WithLp.toLp 2 (C i *ᵥ (x k - X_bar.center).ofLp) + v i k - (V i).center‖ <
        ‖a i k‖) :
    measUpdateSet X_pred (C i) (y i k) (V i) = ∅ := by
  refine measUpdateSet_eq_empty_of_center_dist_gt hsub ?_
  let d : EuclideanSpace ℝ (Fin (m i)) :=
    WithLp.toLp 2 (C i *ᵥ (x k - X_bar.center).ofLp) + v i k - (V i).center
  have hcenter_eq :
      WithLp.toLp 2 (C i *ᵥ X_bar.center.ofLp) -
          (outputMeasZonotope (y i k) (V i)).center = -(d + a i k) := by
    rw [center_outputMeasZonotope, isSensorMeasurement_iff.mp hmeas i k]
    ext r
    simp only [d, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, WithLp.ofLp_sub,
      Matrix.mulVec_sub, Pi.sub_apply]
    ring
  have htri : ‖a i k‖ ≤ ‖d + a i k‖ + ‖d‖ := by
    simpa [add_neg_cancel_comm, norm_neg] using norm_add_le (d + a i k) (-d)
  rw [hcenter_eq, norm_neg]
  linarith

/-- Attack identification certificate: if $x(k) \in \hat{\mathcal{X}}_{\mathrm{pred}}$,
$v_i(k) \in \mathcal{V}_i$, and sensor $i$'s measurement update set $\hat{\mathcal{Z}}_k^i$ is
empty, then sensor $i$ is compromised at time $k$ ($i \in \mathsf{A}_k$). -/
theorem mem_attackedSensors_of_measUpdateSet_eq_empty {n_x p : ℕ} {m : Fin p → ℕ}
    {ξ_v : Type*} [Fintype ξ_v] {X_pred : Set (EuclideanSpace ℝ (Fin n_x))}
    {C : ∀ j : Fin p, Matrix (Fin (m j)) (Fin n_x) ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v a y : ∀ j : Fin p, ℕ → EuclideanSpace ℝ (Fin (m j))}
    {i : Fin p} {V_i : CenteredZonotope (Fin (m i)) ξ_v} {k : ℕ}
    (hmeas : IsSensorMeasurement C x v a y) (hx : x k ∈ X_pred)
    (hv : v i k ∈ V_i.toSet) (hemp : measUpdateSet X_pred (C i) (y i k) V_i = ∅) :
    i ∈ attackedSensors a k := by
  by_contra hnot
  rw [mem_attackedSensors_iff, not_not] at hnot
  obtain ⟨_, hne⟩ :=
    state_mem_measUpdateSet_of_mem_safeSensors hx hmeas hv (mem_safeSensors_iff.mpr hnot)
  exact hne.ne_empty hemp

/-- Deterministic noise-independent sufficient condition for an empty measurement update: if
$v_i(k) \in \mathcal{V}_i$, $\hat{\mathcal{X}}_{\mathrm{pred}} \subseteq \bar{\mathcal{X}}$, and
$\|a_i(k)\|_2 > \sqrt{m_i}\,(\mathrm{rad}(C_i \bar{\mathcal{X}}) + 2\,\mathrm{rad}(\mathcal{V}_i)) +
\|C_i(x(k) - c_x)\|_2$, then $\hat{\mathcal{Z}}_k^i = \emptyset$. -/
theorem measUpdateSet_eq_empty_of_deterministic_attack_norm_gt {n_x p : ℕ} {m : Fin p → ℕ}
    {ξ_bar : Type*} [Fintype ξ_bar] {ξ_v : Fin p → Type*} [∀ j, Fintype (ξ_v j)]
    {X_pred : Set (EuclideanSpace ℝ (Fin n_x))} {X_bar : CenteredZonotope (Fin n_x) ξ_bar}
    {C : ∀ j : Fin p, Matrix (Fin (m j)) (Fin n_x) ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v a y : ∀ j : Fin p, ℕ → EuclideanSpace ℝ (Fin (m j))}
    {V : ∀ j : Fin p, CenteredZonotope (Fin (m j)) (ξ_v j)} {i : Fin p} {k : ℕ}
    (hmeas : IsSensorMeasurement C x v a y) (hsub : X_pred ⊆ X_bar.toSet)
    (hv : v i k ∈ (V i).toSet)
    (ha :
      Real.sqrt (m i) * ((X_bar.map (C i)).radius + 2 * (V i).radius) +
          ‖WithLp.toLp 2 (C i *ᵥ (x k - X_bar.center).ofLp)‖ <
        ‖a i k‖) :
    measUpdateSet X_pred (C i) (y i k) (V i) = ∅ := by
  refine measUpdateSet_eq_empty_of_attack_norm_gt hmeas hsub ?_
  have hv_norm : ‖v i k - (V i).center‖ ≤ Real.sqrt (m i) * (V i).radius := by
    rw [norm_sub_rev]
    simpa [Fintype.card_fin] using (V i).norm_sub_center_le_sqrt_mul_radius hv
  have htri :
      ‖WithLp.toLp 2 (C i *ᵥ (x k - X_bar.center).ofLp) + v i k - (V i).center‖ ≤
        ‖WithLp.toLp 2 (C i *ᵥ (x k - X_bar.center).ofLp)‖ + ‖v i k - (V i).center‖ := by
    rw [add_sub_assoc]; exact norm_add_le _ _
  linarith

/-- Necessary upper bounds on the attack signal $a_i(k)$ for stealthiness at the measurement update
($\hat{\mathcal{Z}}_k^i \ne \emptyset$), both in noise-dependent and deterministic forms. -/
theorem attack_norm_le_of_measUpdateSet_nonempty {n_x p : ℕ} {m : Fin p → ℕ}
    {ξ_bar : Type*} [Fintype ξ_bar] {ξ_v : Fin p → Type*} [∀ j, Fintype (ξ_v j)]
    {X_pred : Set (EuclideanSpace ℝ (Fin n_x))} {X_bar : CenteredZonotope (Fin n_x) ξ_bar}
    {C : ∀ j : Fin p, Matrix (Fin (m j)) (Fin n_x) ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v a y : ∀ j : Fin p, ℕ → EuclideanSpace ℝ (Fin (m j))}
    {V : ∀ j : Fin p, CenteredZonotope (Fin (m j)) (ξ_v j)} {i : Fin p} {k : ℕ}
    (hne : (measUpdateSet X_pred (C i) (y i k) (V i)).Nonempty)
    (hsub : X_pred ⊆ X_bar.toSet) (hmeas : IsSensorMeasurement C x v a y)
    (hv : v i k ∈ (V i).toSet) :
    ‖a i k‖ ≤
        Real.sqrt (m i) * ((X_bar.map (C i)).radius + (V i).radius) +
          ‖WithLp.toLp 2 (C i *ᵥ (x k - X_bar.center).ofLp) + v i k - (V i).center‖ ∧
      ‖a i k‖ ≤
        Real.sqrt (m i) * ((X_bar.map (C i)).radius + 2 * (V i).radius) +
          ‖WithLp.toLp 2 (C i *ᵥ (x k - X_bar.center).ofLp)‖ :=
  ⟨not_lt.mp fun hlt ↦ hne.ne_empty (measUpdateSet_eq_empty_of_attack_norm_gt hmeas hsub hlt),
    not_lt.mp fun hlt ↦
      hne.ne_empty (measUpdateSet_eq_empty_of_deterministic_attack_norm_gt hmeas hsub hv hlt)⟩

/-- Scalar multi-sensor counterexample under `StandingAssumptions` refuting the minus-sign
inequalities for measurement-update emptiness and deterministic stealthiness: sensor $0$ is
attacked at $k = 1$, both subtracted thresholds are strictly smaller than $\|a_0(1)\|_2 = 1$, yet
the S3E measurement update $\hat{\mathcal{Z}}_1^0$ is nonempty and contains $x(1)$. -/
theorem counterexample_thm3_minus_sign :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (W : CenteredZonotope (Fin 1) (Fin 1))
      (V : Fin 2 → CenteredZonotope (Fin 1) (Fin 1)) (X₀ : Set (EuclideanSpace ℝ (Fin 1)))
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (u : ℕ → EuclideanSpace ℝ (Fin 1))
      (w : ℕ → EuclideanSpace ℝ (Fin 1)) (v a y : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1))
      (X_bar : CenteredZonotope (Fin 1) (Fin 1)),
      StandingAssumptions A B C W V X₀ 1 1 x u w v a y ∧
      (0 : Fin 2) ∈ attackedSensors a 1 ∧
      s3eTimeUpdateSet A B C W V X₀ 1 u y 0 = X_bar.toSet ∧
      Real.sqrt 1 * ((X_bar.map (C 0)).radius + (V 0).radius) -
          ‖WithLp.toLp 2 (C 0 *ᵥ (x 1 - X_bar.center).ofLp) + v 0 1 - (V 0).center‖ <
        ‖a 0 1‖ ∧
      Real.sqrt 1 * (X_bar.map (C 0)).radius -
          ‖WithLp.toLp 2 (C 0 *ᵥ (x 1 - X_bar.center).ofLp)‖ <
        ‖a 0 1‖ ∧
      (s3eMeasUpdateSet A B C W V X₀ 1 u y 0 0).Nonempty := by
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let C : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let W : CenteredZonotope (Fin 1) (Fin 1) := CenteredZonotope.hypercubeZonotope 0 0
  let X_bar : CenteredZonotope (Fin 1) (Fin 1) := CenteredZonotope.hypercubeZonotope 0 1
  let V : Fin 2 → CenteredZonotope (Fin 1) (Fin 1) := fun _ ↦ X_bar
  let X₀ : Set (EuclideanSpace ℝ (Fin 1)) := X_bar.toSet
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e1
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := 0
  let w : ℕ → EuclideanSpace ℝ (Fin 1) := 0
  let v : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e1
  let a : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) := fun i _ ↦ if i = 0 then -e1 else 0
  let y : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun i k ↦ WithLp.toLp 2 (C i *ᵥ (x k).ofLp) + v i k + a i k
  have he1_mem : e1 ∈ X_bar.toSet := by
    rw [CenteredZonotope.toSet_hypercubeZonotope 0 zero_le_one, mem_hypercubeSet_iff]
    intro i; simp [e1]
  have he1_ne : -e1 ≠ 0 := by
    intro h; have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h; simp [e1] at h0
  have hw_mem : ∀ k : ℕ, w k ∈ W.toSet := fun _ ↦ by simp [w, W]
  have hAssum : StandingAssumptions A B C W V X₀ 1 1 x u w v a y := by
    refine ⟨?_, isSensorMeasurement_iff.mpr fun _ _ ↦ rfl, ?_,
      isRedundantlyObservable_one_const_one (by decide) (by decide),
      X_bar.isCompact_toSet.isBounded, he1_mem, hw_mem, fun _ _ ↦ he1_mem⟩
    · rw [isStateTrajectory_iff]; intro k; ext i; simp [A, B, x, u, w, e1]
    · rw [isMaxAttackedSensors_iff]
      refine ⟨by decide, fun k ↦ ?_⟩
      have hsub : attackedSensors a k ⊆ {0} := by
        intro i hi; rw [mem_attackedSensors_iff] at hi
        fin_cases i
        · simp
        · exfalso; exact hi (by simp [a])
      exact (Finset.card_le_card hsub).trans (by simp)
  have hpred : s3eTimeUpdateSet A B C W V X₀ 1 u y 0 = X_bar.toSet := by
    rw [s3eTimeUpdateSet_def, s3eEstimatedSet_zero]
    exact timeUpdateSet_one_zero_zero X_bar.toSet
  have hrad_X : X_bar.radius = 1 := radius_hypercubeZonotope_of_nonneg (by decide) 0 zero_le_one
  have hrad_map : (X_bar.map (C 0)).radius = 1 := by
    have hgen : (X_bar.map (C 0)).gen = X_bar.gen := by simp [C]
    rw [CenteredZonotope.radius_eq_of_gen_eq _ _ hgen, hrad_X]
  have hnorm_e1 : ∀ c : ℝ, ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖ = |c| := fun c ↦ by
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖ ^ 2 = |c| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, sq_abs]; simp
    exact sq_eq_sq₀ (norm_nonneg _) (abs_nonneg c) |>.mp hsq
  have hnorm_a : ‖a 0 1‖ = 1 := by
    have ha0 : a 0 1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) := by ext i; simp [a, e1]
    rw [ha0, hnorm_e1]; norm_num
  have hnorm_d :
      ‖WithLp.toLp 2 (C 0 *ᵥ (x 1 - X_bar.center).ofLp) + v 0 1 - (V 0).center‖ = 2 := by
    have hd : WithLp.toLp 2 (C 0 *ᵥ (x 1 - X_bar.center).ofLp) + v 0 1 - (V 0).center =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) := by
      ext i; simp [C, x, X_bar, v, V, e1]; norm_num
    rw [hd, hnorm_e1]; norm_num
  have hnorm_dx : ‖WithLp.toLp 2 (C 0 *ᵥ (x 1 - X_bar.center).ofLp)‖ = 1 := by
    have hdx : WithLp.toLp 2 (C 0 *ᵥ (x 1 - X_bar.center).ofLp) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by ext i; simp [C, x, X_bar, e1]
    rw [hdx, hnorm_e1]; norm_num
  refine ⟨A, B, C, W, V, X₀, x, u, w, v, a, y, X_bar, hAssum, ?_, hpred, ?_, ?_, ?_⟩
  · rw [mem_attackedSensors_iff]; simpa [a] using he1_ne
  · change Real.sqrt 1 * ((X_bar.map (C 0)).radius + X_bar.radius) -
        ‖WithLp.toLp 2 (C 0 *ᵥ (x 1 - X_bar.center).ofLp) + v 0 1 - (V 0).center‖ < ‖a 0 1‖
    rw [Real.sqrt_one, hrad_map, hrad_X, hnorm_d, hnorm_a]; norm_num
  · rw [Real.sqrt_one, hrad_map, hnorm_dx, hnorm_a]; norm_num
  · refine ⟨e1, ?_⟩
    rw [s3eMeasUpdateSet_def, hpred, mem_measUpdateSet_iff]
    refine ⟨he1_mem, ?_⟩
    rw [outputMeasSet_eq_singleton_sub]
    have hy01 : y 0 1 = e1 := by ext i; simp [y, C, x, v, a, e1]
    have h0V : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (V 0).toSet := by
      simp [V, X_bar, mem_hypercubeSet_iff]
    have hsub0 : y 0 1 - 0 ∈ ({y 0 1} : Set (EuclideanSpace ℝ (Fin 1))) - (V 0).toSet :=
      Set.sub_mem_sub (Set.mem_singleton _) h0V
    have hCe1 : WithLp.toLp 2 (C 0 *ᵥ e1.ofLp) = y 0 1 - 0 := by ext i; simp [hy01, C, e1]
    rwa [hCe1]

/-! ### Attack Filtering via Agreement Sets and Counterexample -/

/-- Partial agreement set $\mathcal{I}_k^{h, \mathsf{A}_k} =
\bigcap_{j \in \mathsf{J} \setminus \mathsf{S}_k} \hat{\mathcal{Z}}_k^j$ over the compromised
sensors in $\mathsf{J}$ at time $k$. -/
noncomputable def attackedAgreementSet {n_x p : ℕ} {m : Fin p → ℕ}
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (k : ℕ)
    (Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))) (J : Finset (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n_x)) :=
  agreementSet Z_k (J \ safeSensors a k)

theorem attackedAgreementSet_def {n_x p : ℕ} {m : Fin p → ℕ}
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (k : ℕ)
    (Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))) (J : Finset (Fin p)) :
    attackedAgreementSet a k Z_k J = agreementSet Z_k (J \ safeSensors a k) := by rfl

@[simp, grind =]
theorem mem_attackedAgreementSet_iff {n_x p : ℕ} {m : Fin p → ℕ}
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {k : ℕ}
    {Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))} {J : Finset (Fin p)}
    {z : EuclideanSpace ℝ (Fin n_x)} :
    z ∈ attackedAgreementSet a k Z_k J ↔
      ∀ j ∈ J, j ∉ safeSensors a k → z ∈ Z_k j := by
  simp [attackedAgreementSet_def]

/-- Partial agreement set $\mathcal{I}_k^{h, \mathsf{S}_k} =
\bigcap_{j \in \mathsf{J} \setminus \mathsf{A}_k} \hat{\mathcal{Z}}_k^j$ over the uncompromised
sensors in $\mathsf{J}$ at time $k$. -/
noncomputable def safeAgreementSet {n_x p : ℕ} {m : Fin p → ℕ}
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (k : ℕ)
    (Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))) (J : Finset (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n_x)) :=
  agreementSet Z_k (J \ attackedSensors a k)

theorem safeAgreementSet_def {n_x p : ℕ} {m : Fin p → ℕ}
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (k : ℕ)
    (Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))) (J : Finset (Fin p)) :
    safeAgreementSet a k Z_k J = agreementSet Z_k (J \ attackedSensors a k) := by rfl

@[simp, grind =]
theorem mem_safeAgreementSet_iff {n_x p : ℕ} {m : Fin p → ℕ}
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {k : ℕ}
    {Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))} {J : Finset (Fin p)}
    {z : EuclideanSpace ℝ (Fin n_x)} :
    z ∈ safeAgreementSet a k Z_k J ↔
      ∀ j ∈ J, j ∉ attackedSensors a k → z ∈ Z_k j := by
  simp [safeAgreementSet_def]

/-- Exact partition decomposition of an agreement set into its uncompromised and compromised sensor
intersections:
$\mathcal{I}_k^{\mathsf{J}} = \mathcal{I}_k^{\mathsf{J}, \mathsf{S}_k} \cap
\mathcal{I}_k^{\mathsf{J}, \mathsf{A}_k}$. -/
theorem agreementSet_eq_safe_inter_attacked {n_x p : ℕ} {m : Fin p → ℕ}
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (k : ℕ)
    (Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))) (J : Finset (Fin p)) :
    agreementSet Z_k J =
      safeAgreementSet a k Z_k J ∩ attackedAgreementSet a k Z_k J := by
  ext z
  simp only [mem_agreementSet_iff, Set.mem_inter_iff, mem_safeAgreementSet_iff,
    mem_attackedAgreementSet_iff, mem_attackedSensors_iff, mem_safeSensors_iff, not_not]
  refine ⟨fun hz ↦ ⟨fun j hj _ ↦ hz j hj, fun j hj _ ↦ hz j hj⟩, fun ⟨hsafe, hatk⟩ j hj ↦ ?_⟩
  by_cases ha0 : a j k = 0
  · exact hsafe j hj ha0
  · exact hatk j hj ha0

/-- Center-difference criterion for agreement-set filtering: if centered zonotopes
$\bar{\mathcal{I}}_{\mathsf{S}}$ and $\bar{\mathcal{I}}_{\mathsf{A}}$ overbound the safe and
attacked partial agreement sets on $\mathsf{J}$ and
$\|c_{\mathsf{A}} - c_{\mathsf{S}}\|_2 > \sqrt{n_x}\,(\mathrm{rad}(\bar{\mathcal{I}}_{\mathsf{S}})
+ \mathrm{rad}(\bar{\mathcal{I}}_{\mathsf{A}}))$, then $\mathcal{I}_k^{\mathsf{J}} = \emptyset$. -/
theorem agreementSet_eq_empty_of_center_sub_norm_gt {n_x p : ℕ} {m : Fin p → ℕ}
    {ξ_S ξ_A : Type*} [Fintype ξ_S] [Fintype ξ_A]
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {k : ℕ}
    {Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))} {J : Finset (Fin p)}
    {I_bar_S : CenteredZonotope (Fin n_x) ξ_S} {I_bar_A : CenteredZonotope (Fin n_x) ξ_A}
    (hS : safeAgreementSet a k Z_k J ⊆ I_bar_S.toSet)
    (hA : attackedAgreementSet a k Z_k J ⊆ I_bar_A.toSet)
    (hdist :
      Real.sqrt n_x * (I_bar_S.radius + I_bar_A.radius) <
        ‖I_bar_A.center - I_bar_S.center‖) :
    agreementSet Z_k J = ∅ := by
  rw [agreementSet_eq_safe_inter_attacked a k Z_k J, ← Set.subset_empty_iff]
  refine (Set.inter_subset_inter hS hA).trans ?_
  have hdisj : I_bar_S.toSet ∩ I_bar_A.toSet = ∅ := by
    refine disjoint_of_center_dist_gt_sqrt_mul_radius_add
      I_bar_S.radius_nonneg I_bar_A.radius_nonneg
      I_bar_S.subset_hypercubeSet_radius I_bar_A.subset_hypercubeSet_radius ?_
    rw [norm_sub_rev]
    simpa [Fintype.card_fin] using hdist
  rw [hdisj]

/-- Sharp center-norm criterion for agreement-set filtering: if centered zonotopes
$\bar{\mathcal{I}}_{\mathsf{S}}$ and $\bar{\mathcal{I}}_{\mathsf{A}}$ overbound the safe and
attacked partial agreement sets on $\mathsf{J}$ and
$\|c_{\mathsf{A}}\|_2 > \sqrt{n_x}\,(\mathrm{rad}(\bar{\mathcal{I}}_{\mathsf{S}}) +
\mathrm{rad}(\bar{\mathcal{I}}_{\mathsf{A}})) + \|c_{\mathsf{S}}\|_2$, then
$\mathcal{I}_k^{\mathsf{J}} = \emptyset$. -/
theorem agreementSet_eq_empty_of_center_norm_gt {n_x p : ℕ} {m : Fin p → ℕ}
    {ξ_S ξ_A : Type*} [Fintype ξ_S] [Fintype ξ_A]
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {k : ℕ}
    {Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))} {J : Finset (Fin p)}
    {I_bar_S : CenteredZonotope (Fin n_x) ξ_S} {I_bar_A : CenteredZonotope (Fin n_x) ξ_A}
    (hS : safeAgreementSet a k Z_k J ⊆ I_bar_S.toSet)
    (hA : attackedAgreementSet a k Z_k J ⊆ I_bar_A.toSet)
    (hnorm :
      Real.sqrt n_x * (I_bar_S.radius + I_bar_A.radius) + ‖I_bar_S.center‖ <
        ‖I_bar_A.center‖) :
    agreementSet Z_k J = ∅ := by
  refine agreementSet_eq_empty_of_center_sub_norm_gt hS hA ?_
  have htri : ‖I_bar_A.center‖ ≤ ‖I_bar_A.center - I_bar_S.center‖ + ‖I_bar_S.center‖ := by
    simpa [sub_add_cancel] using norm_add_le (I_bar_A.center - I_bar_S.center) I_bar_S.center
  linarith

/-- Necessary upper bounds on $\|c_{\mathsf{A}} - c_{\mathsf{S}}\|_2$ and $\|c_{\mathsf{A}}\|_2$
for a nonempty agreement set $\mathcal{I}_k^{\mathsf{J}} \ne \emptyset$. -/
theorem center_norm_le_of_agreementSet_nonempty {n_x p : ℕ} {m : Fin p → ℕ}
    {ξ_S ξ_A : Type*} [Fintype ξ_S] [Fintype ξ_A]
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {k : ℕ}
    {Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))} {J : Finset (Fin p)}
    {I_bar_S : CenteredZonotope (Fin n_x) ξ_S} {I_bar_A : CenteredZonotope (Fin n_x) ξ_A}
    (hne : (agreementSet Z_k J).Nonempty)
    (hS : safeAgreementSet a k Z_k J ⊆ I_bar_S.toSet)
    (hA : attackedAgreementSet a k Z_k J ⊆ I_bar_A.toSet) :
    ‖I_bar_A.center - I_bar_S.center‖ ≤
        Real.sqrt n_x * (I_bar_S.radius + I_bar_A.radius) ∧
      ‖I_bar_A.center‖ ≤
        Real.sqrt n_x * (I_bar_S.radius + I_bar_A.radius) + ‖I_bar_S.center‖ :=
  ⟨not_lt.mp fun hlt ↦ hne.ne_empty (agreementSet_eq_empty_of_center_sub_norm_gt hS hA hlt),
    not_lt.mp fun hlt ↦ hne.ne_empty (agreementSet_eq_empty_of_center_norm_gt hS hA hlt)⟩

/-- Three-sensor counterexample ($n_x = 1$, $p = 3$, $q = 1$, $c_{\mathsf{J}} = 2$) under
`StandingAssumptions` refuting the minus-sign threshold in agreement-set filtering: for a
$2$-sensor combination $\mathsf{J} = \{0, 1\}$, exact minimum-radius Chebyshev-centered
overbounding zonotopes $\bar{\mathcal{I}}_{\mathsf{S}}$ and $\bar{\mathcal{I}}_{\mathsf{A}}$
satisfy $\|c_{\mathsf{A}}\|_2 > \sqrt{1}\,(\mathrm{rad}(\bar{\mathcal{I}}_{\mathsf{S}}) +
\mathrm{rad}(\bar{\mathcal{I}}_{\mathsf{A}})) - \|c_{\mathsf{S}}\|_2$, yet the S3E agreement set
$\mathcal{I}_1^{\mathsf{J}}$ is nonempty. -/
theorem counterexample_prop2_minus_sign :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ) (W : CenteredZonotope (Fin 1) (Fin 1))
      (V : Fin 3 → CenteredZonotope (Fin 1) (Fin 1)) (X₀ : Set (EuclideanSpace ℝ (Fin 1)))
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (u : ℕ → EuclideanSpace ℝ (Fin 1))
      (w : ℕ → EuclideanSpace ℝ (Fin 1)) (v a y : Fin 3 → ℕ → EuclideanSpace ℝ (Fin 1))
      (J : Finset (Fin 3)) (I_bar_S I_bar_A : CenteredZonotope (Fin 1) (Fin 1)),
      StandingAssumptions A B C W V X₀ 1 2 x u w v a y ∧
      J ∈ sensorCombinations 3 2 ∧
      safeAgreementSet a 1 (s3eMeasUpdateSet A B C W V X₀ 2 u y 0) J = I_bar_S.toSet ∧
      attackedAgreementSet a 1 (s3eMeasUpdateSet A B C W V X₀ 2 u y 0) J = I_bar_A.toSet ∧
      Real.sqrt 1 * (I_bar_S.radius + I_bar_A.radius) - ‖I_bar_S.center‖ <
        ‖I_bar_A.center‖ ∧
      (s3eAgreementSet A B C W V X₀ 2 u y 0 J).Nonempty := by
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let c2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let C : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let W : CenteredZonotope (Fin 1) (Fin 1) := CenteredZonotope.hypercubeZonotope 0 0
  let V_box : CenteredZonotope (Fin 1) (Fin 1) := CenteredZonotope.hypercubeZonotope 0 1
  let V : Fin 3 → CenteredZonotope (Fin 1) (Fin 1) := fun _ ↦ V_box
  let I_box : CenteredZonotope (Fin 1) (Fin 1) := CenteredZonotope.hypercubeZonotope c2 1
  let X₀ : Set (EuclideanSpace ℝ (Fin 1)) := I_box.toSet
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ c2
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := 0
  let w : ℕ → EuclideanSpace ℝ (Fin 1) := 0
  let v : Fin 3 → ℕ → EuclideanSpace ℝ (Fin 1) := fun i _ ↦ if i = 0 then -e1 else 0
  let a : Fin 3 → ℕ → EuclideanSpace ℝ (Fin 1) := fun i _ ↦ if i = 0 then e1 else 0
  let y : Fin 3 → ℕ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ c2
  let J : Finset (Fin 3) := {0, 1}
  have he1_ne : e1 ≠ 0 := by
    intro h; have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h; simp [e1] at h0
  have hc2_mem : c2 ∈ I_box.toSet := by simp [I_box, mem_hypercubeSet_iff]
  have hw_mem : ∀ k : ℕ, w k ∈ W.toSet := fun _ ↦ by simp [w, W]
  have hv_mem : ∀ (i : Fin 3) (k : ℕ), v i k ∈ (V i).toSet := fun i k ↦ by
    rw [CenteredZonotope.toSet_hypercubeZonotope 0 zero_le_one, mem_hypercubeSet_iff]
    intro r; by_cases hi : i = 0 <;> simp [v, hi, e1]
  have hAssum : StandingAssumptions A B C W V X₀ 1 2 x u w v a y := by
    refine ⟨?_, ?_, ?_, isRedundantlyObservable_one_const_one (by decide) (by decide),
      I_box.isCompact_toSet.isBounded, hc2_mem, hw_mem, hv_mem⟩
    · rw [isStateTrajectory_iff]; intro k; ext r; simp [A, B, x, u, w, c2]
    · rw [isSensorMeasurement_iff]; intro i k; ext r
      by_cases hi : i = 0 <;> simp [C, x, v, a, y, hi, e1, c2]
    · rw [isMaxAttackedSensors_iff]
      refine ⟨by decide, fun k ↦ ?_⟩
      have hsub : attackedSensors a k ⊆ {0} := by
        intro i hi; rw [mem_attackedSensors_iff] at hi
        by_cases h0 : i = 0
        · simp [h0]
        · exfalso; exact hi (by simp [a, h0])
      exact (Finset.card_le_card hsub).trans (by simp)
  have hpred : s3eTimeUpdateSet A B C W V X₀ 2 u y 0 = I_box.toSet := by
    rw [s3eTimeUpdateSet_def, s3eEstimatedSet_zero]
    exact timeUpdateSet_one_zero_zero I_box.toSet
  have hout : ∀ i : Fin 3, outputMeasSet (y i 1) (V i) = I_box.toSet := fun i ↦ by
    rw [outputMeasSet_def]
    have hgen : outputMeasZonotope (y i 1) (V i) = I_box := by
      ext <;> simp [y, V, V_box, I_box, c2]
    rw [hgen]
  have hmeas_eq : ∀ i : Fin 3, s3eMeasUpdateSet A B C W V X₀ 2 u y 0 i = I_box.toSet :=
    fun i ↦ by rw [s3eMeasUpdateSet_def, hpred, measUpdateSet_def, hout i]; ext z; simp [C]
  have hsafe_set :
      safeAgreementSet a 1 (s3eMeasUpdateSet A B C W V X₀ 2 u y 0) J = I_box.toSet := by
    ext z; rw [mem_safeAgreementSet_iff]
    refine ⟨fun hz ↦ ?_, fun hz j _ _ ↦ by rwa [hmeas_eq j]⟩
    simpa [hmeas_eq 1] using hz 1 (by decide) (by simp [a])
  have hatk_set :
      attackedAgreementSet a 1 (s3eMeasUpdateSet A B C W V X₀ 2 u y 0) J = I_box.toSet := by
    ext z; rw [mem_attackedAgreementSet_iff]
    refine ⟨fun hz ↦ ?_, fun hz j _ _ ↦ by rwa [hmeas_eq j]⟩
    have h0ns : (0 : Fin 3) ∉ safeSensors a 1 := by
      rw [mem_safeSensors_iff]; simpa [a] using he1_ne
    simpa [hmeas_eq 0] using hz 0 (by decide) h0ns
  have hrad_I : I_box.radius = 1 := radius_hypercubeZonotope_of_nonneg (by decide) c2 zero_le_one
  have hnorm_c2 : ‖I_box.center‖ = 2 := by
    have hsq : ‖I_box.center‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [I_box, c2]
    exact sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp hsq
  refine ⟨A, B, C, W, V, X₀, x, u, w, v, a, y, J, I_box, I_box, hAssum, ?_,
    hsafe_set, hatk_set, ?_, ?_⟩
  · rw [mem_sensorCombinations_iff]; decide
  · rw [Real.sqrt_one, hrad_I, hnorm_c2]; norm_num
  · refine ⟨c2, ?_⟩
    rw [s3eAgreementSet_def, mem_agreementSet_iff]
    intro j _; rwa [hmeas_eq j]

/-! ### Attack Filtering and Identification Algorithm and Soundness -/

/-- Estimated safe sensor set $\hat{\mathsf{S}}_k =
\bigcup \{ \mathsf{J} \in \binom{\mathrm{Fin}\,p}{c_{\mathsf{J}}} \mid
\mathcal{I}_k^{\mathsf{J}} \ne \emptyset \}$. -/
noncomputable def alg2SafeSensors {n_x : ℕ} (p c_J : ℕ)
    (Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))) : Finset (Fin p) := by
  classical
  exact ((sensorCombinations p c_J).filter fun J ↦ (agreementSet Z_k J).Nonempty).biUnion id

@[simp, grind =]
theorem mem_alg2SafeSensors_iff {n_x p c_J : ℕ}
    {Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))} {i : Fin p} :
    i ∈ alg2SafeSensors p c_J Z_k ↔
      ∃ J ∈ sensorCombinations p c_J, (agreementSet Z_k J).Nonempty ∧ i ∈ J := by
  classical
  change i ∈ ((sensorCombinations p c_J).filter
      fun J ↦ (agreementSet Z_k J).Nonempty).biUnion id ↔ _
  simp [and_assoc]

/-- Identified attacked sensor set
$\hat{\mathsf{A}}_k = \{ i \in \mathrm{Fin}\,p \mid \hat{\mathcal{Z}}_k^i = \emptyset \} \cup
(\mathrm{Fin}\,p \setminus \hat{\mathsf{S}}_k)$. -/
noncomputable def alg2AttackedSensors {n_x : ℕ} (p c_J : ℕ)
    (Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))) : Finset (Fin p) := by
  classical
  exact (Finset.univ.filter fun i : Fin p ↦ Z_k i = ∅) ∪
    (Finset.univ \ alg2SafeSensors p c_J Z_k)

@[simp, grind =]
theorem mem_alg2AttackedSensors_iff {n_x p c_J : ℕ}
    {Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))} {i : Fin p} :
    i ∈ alg2AttackedSensors p c_J Z_k ↔
      Z_k i = ∅ ∨ i ∉ alg2SafeSensors p c_J Z_k := by
  classical
  change i ∈ (Finset.univ.filter fun j : Fin p ↦ Z_k j = ∅) ∪
      (Finset.univ \ alg2SafeSensors p c_J Z_k) ↔ _
  simp

/-- Because every sensor with $\hat{\mathcal{Z}}_k^i = \emptyset$ forces every agreement set
containing $i$ to be empty, `alg2AttackedSensors p c_J Z_k` equals the complement
`Finset.univ \ alg2SafeSensors p c_J Z_k`. -/
theorem alg2AttackedSensors_eq_sdiff {n_x : ℕ} (p c_J : ℕ)
    (Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))) :
    alg2AttackedSensors p c_J Z_k = Finset.univ \ alg2SafeSensors p c_J Z_k := by
  ext i
  simp only [mem_alg2AttackedSensors_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  refine ⟨?_, Or.inr⟩
  rintro (hemp | hnot)
  · rw [mem_alg2SafeSensors_iff]
    rintro ⟨J, _, ⟨z, hzJ⟩, hiJ⟩
    have hzi := mem_agreementSet_iff.mp hzJ i hiJ
    rw [hemp] at hzi
    exact Set.notMem_empty z hzi
  · exact hnot

/-- For any nontrivial state dimension $n_x \ge 1$, redundant observability implies that the
observability subset cardinality $c_{\mathsf{J}}$ is at least $1$. -/
theorem one_le_c_J_of_isRedundantlyObservable {n_x p : ℕ} {m : Fin p → ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ}
    {q c_J : ℕ} (hn : 1 ≤ n_x) (hobs : IsRedundantlyObservable A C q c_J) :
    1 ≤ c_J := by
  by_contra hc
  have hc0 : c_J = 0 := by omega
  have hobs_emp : Matrix.IsObservable A (stackedSensorMatrix C ∅) :=
    (isRedundantlyObservable_iff.mp hobs).2 ∅ (by simp [hc0])
  have hzero : (fun _ : Fin n_x ↦ (1 : ℝ)) = 0 := by
    refine Matrix.isObservable_iff_forall_eq_zero.mp hobs_emp _ fun k ↦ ?_
    ext idx
    exact (Finset.notMem_empty idx.1.1 idx.1.2).elim
  have h10 : (1 : ℝ) = 0 := congr_fun hzero ⟨0, hn⟩
  norm_num at h10

section AlgorithmSoundness

variable {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
  {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
  {C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ}
  {W : CenteredZonotope (Fin n_x) (Fin ξ_w)}
  {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
  {X₀ : Set (EuclideanSpace ℝ (Fin n_x))} {q c_J : ℕ}
  {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
  {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
  {v a y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}

/-- Whenever $1 \le c_{\mathsf{J}}$, `StandingAssumptions` and
$x(k) \in \hat{\mathcal{X}}_{\mathrm{pred}}$ guarantee that every uncompromised sensor at time $k$
is classified as potentially safe: $\mathsf{S}_k \subseteq \hat{\mathsf{S}}_k$. -/
theorem safeSensors_subset_alg2SafeSensors_of_one_le
    {X_pred : Set (EuclideanSpace ℝ (Fin n_x))} {k : ℕ}
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y)
    (hc : 1 ≤ c_J) (hx : x k ∈ X_pred) :
    safeSensors a k ⊆
      alg2SafeSensors p c_J (fun i ↦ measUpdateSet X_pred (C i) (y i k) (V i)) := by
  classical
  intro i hi
  have hc_le : c_J ≤ (safeSensors a k).card :=
    (isRedundantlyObservable_iff.mp hAssum.redundant_obs).1.trans
      (card_safeSensors_ge hAssum.max_attacks k)
  have herase_card : c_J - 1 ≤ ((safeSensors a k).erase i).card := by
    rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨J', hJ'sub, hJ'card⟩ := Finset.exists_subset_card_eq herase_card
  have hi_notMem : i ∉ J' := fun hiJ' ↦ Finset.notMem_erase i (safeSensors a k) (hJ'sub hiJ')
  let J : Finset (Fin p) := insert i J'
  have hJ_card : J.card = c_J := by rw [Finset.card_insert_of_notMem hi_notMem, hJ'card]; omega
  have hJ_safe : J ⊆ safeSensors a k :=
    Finset.insert_subset_iff.mpr ⟨hi, hJ'sub.trans (Finset.erase_subset i _)⟩
  have hxJ : x k ∈ agreementSet (fun j ↦ measUpdateSet X_pred (C j) (y j k) (V j)) J := by
    rw [mem_agreementSet_iff]
    exact fun j hj ↦ (state_mem_measUpdateSet_of_mem_safeSensors hx hAssum.sensor_meas
      (hAssum.meas_noise_mem j k) (hJ_safe hj)).1
  exact mem_alg2SafeSensors_iff.mpr
    ⟨J, mem_sensorCombinations_iff.mpr hJ_card, ⟨x k, hxJ⟩, Finset.mem_insert_self i J'⟩

/-- Whenever $1 \le c_{\mathsf{J}}$, `StandingAssumptions` and
$x(k) \in \hat{\mathcal{X}}_{\mathrm{pred}}$ guarantee zero false positives in attack
identification: $\hat{\mathsf{A}}_k \subseteq \mathsf{A}_k$. -/
theorem alg2AttackedSensors_subset_attackedSensors_of_one_le
    {X_pred : Set (EuclideanSpace ℝ (Fin n_x))} {k : ℕ}
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y)
    (hc : 1 ≤ c_J) (hx : x k ∈ X_pred) :
    alg2AttackedSensors p c_J (fun i ↦ measUpdateSet X_pred (C i) (y i k) (V i)) ⊆
      attackedSensors a k := by
  rw [alg2AttackedSensors_eq_sdiff, attackedSensors_eq_sdiff]
  exact Finset.sdiff_subset_sdiff Finset.Subset.rfl
    (safeSensors_subset_alg2SafeSensors_of_one_le hAssum hc hx)

/-- Under `StandingAssumptions` on a nontrivial state space ($n_x \ge 1$) with
$x(k) \in \hat{\mathcal{X}}_{\mathrm{pred}}$, the estimated safe sensor subset contains the true
uncompromised sensor subset: $\mathsf{S}_k \subseteq \hat{\mathsf{S}}_k$. -/
theorem remark1_safeSensors_subset_alg2SafeSensors
    {X_pred : Set (EuclideanSpace ℝ (Fin n_x))} {k : ℕ}
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y)
    (hn : 1 ≤ n_x) (hx : x k ∈ X_pred) :
    safeSensors a k ⊆
      alg2SafeSensors p c_J (fun i ↦ measUpdateSet X_pred (C i) (y i k) (V i)) :=
  safeSensors_subset_alg2SafeSensors_of_one_le hAssum
    (one_le_c_J_of_isRedundantlyObservable hn hAssum.redundant_obs) hx

/-- Under `StandingAssumptions` on a nontrivial state space ($n_x \ge 1$) with
$x(k) \in \hat{\mathcal{X}}_{\mathrm{pred}}$, the identified attacked sensor subset is contained in
the true attacked sensor subset: $\hat{\mathsf{A}}_k \subseteq \mathsf{A}_k$. -/
theorem remark1_alg2AttackedSensors_subset_attackedSensors
    {X_pred : Set (EuclideanSpace ℝ (Fin n_x))} {k : ℕ}
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y)
    (hn : 1 ≤ n_x) (hx : x k ∈ X_pred) :
    alg2AttackedSensors p c_J (fun i ↦ measUpdateSet X_pred (C i) (y i k) (V i)) ⊆
      attackedSensors a k :=
  alg2AttackedSensors_subset_attackedSensors_of_one_le hAssum
    (one_le_c_J_of_isRedundantlyObservable hn hAssum.redundant_obs) hx

end AlgorithmSoundness

/-- Cumulative identified attacked sensor set $\hat{\mathsf{A}}_{[1, K]} =
\bigcup_{k = 1}^K \hat{\mathsf{A}}_k$ accumulated over S3E steps $1 \le k \le K$. -/
noncomputable def cumulativeAttackedSensors {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x))) (c_J : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (K : ℕ) : Finset (Fin p) := by
  classical
  exact (Finset.Icc 1 K).biUnion fun k ↦
    alg2AttackedSensors p c_J (s3eMeasUpdateSet A B C W V X₀ c_J u y (k - 1))

@[simp, grind =]
theorem mem_cumulativeAttackedSensors_iff {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ}
    {W : CenteredZonotope (Fin n_x) (Fin ξ_w)}
    {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
    {X₀ : Set (EuclideanSpace ℝ (Fin n_x))} {c_J : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {K : ℕ} {i : Fin p} :
    i ∈ cumulativeAttackedSensors A B C W V X₀ c_J u y K ↔
      ∃ k ∈ Finset.Icc 1 K,
        i ∈ alg2AttackedSensors p c_J (s3eMeasUpdateSet A B C W V X₀ c_J u y (k - 1)) := by
  classical
  change i ∈ (Finset.Icc 1 K).biUnion _ ↔ _
  simp

/-- Monotonicity of `cumulativeAttackedSensors` with respect to the horizon $K$. -/
theorem cumulativeAttackedSensors_mono {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x))) (c_J : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    cumulativeAttackedSensors A B C W V X₀ c_J u y K₁ ⊆
      cumulativeAttackedSensors A B C W V X₀ c_J u y K₂ := by
  intro i hi
  obtain ⟨k, hk, hik⟩ := mem_cumulativeAttackedSensors_iff.mp hi
  exact mem_cumulativeAttackedSensors_iff.mpr ⟨k, Finset.Icc_subset_Icc_right hK hk, hik⟩

/-- Under `StandingAssumptions` on $n_x \ge 1$ and time-invariant compromised sensor identities
($\mathsf{A}_{k_1} = \mathsf{A}_{k_2}$ for all $k_1, k_2$), the cumulative detected set
$\hat{\mathsf{A}}_{[1, K]}$ is contained in the static attacked sensor set $\mathsf{A}_0$ for every
horizon $K \in \mathbb{N}$. -/
theorem cumulativeAttackedSensors_subset_attackedSensors {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ}
    {W : CenteredZonotope (Fin n_x) (Fin ξ_w)}
    {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
    {X₀ : Set (EuclideanSpace ℝ (Fin n_x))} {q c_J : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v a y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))}
    (hAssum : StandingAssumptions A B C W V X₀ q c_J x u w v a y) (hn : 1 ≤ n_x)
    (hinv : ∀ k₁ k₂ : ℕ, attackedSensors a k₁ = attackedSensors a k₂) (K : ℕ) :
    cumulativeAttackedSensors A B C W V X₀ c_J u y K ⊆ attackedSensors a 0 := by
  intro i hi
  obtain ⟨k, hk, hik⟩ := mem_cumulativeAttackedSensors_iff.mp hi
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have hmeas_eq : s3eMeasUpdateSet A B C W V X₀ c_J u y (k - 1) =
      fun j ↦ measUpdateSet (s3eTimeUpdateSet A B C W V X₀ c_J u y (k - 1))
        (C j) (y j (k - 1 + 1)) (V j) := by ext j; rw [s3eMeasUpdateSet_def]
  rw [hmeas_eq] at hik
  have hx_pred : x (k - 1 + 1) ∈ s3eTimeUpdateSet A B C W V X₀ c_J u y (k - 1) :=
    state_mem_s3eTimeUpdateSet hAssum (k - 1)
  have hatk := remark1_alg2AttackedSensors_subset_attackedSensors hAssum hn hx_pred hik
  rwa [hk_eq, hinv k 0] at hatk

end Papers.arxiv_2309_05075
