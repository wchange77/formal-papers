module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyu Pang, Kostas Margellos, "Efficient
   Quantification of Time-Series Prediction Error: Optimal Selection Conformal Prediction",
   arXiv:2511.02103, https://arxiv.org/abs/2511.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02103.Defs
public import Papers.arxiv_2511_02103.InductiveConformal
public import Papers.arxiv_2511_02103.RegionShapes
public import Papers.arxiv_2511_02103.Optimization
public import Papers.arxiv_2511_02103.FastOptimization

/-!
# Optimal Selection Conformal Prediction: Validity and Empirical Optimality

This module formalizes under standard Lean axioms the Optimal Selection Conformal Prediction
(OSCP) method, its finite-sample marginal validity guarantees under split calibration, and its
empirical average-radius optimality over norm-ball inductive conformal regions from Boyu Pang and
Kostas Margellos, *"Efficient Quantification of Time-Series Prediction Error: Optimal Selection
Conformal Prediction"* (`arXiv:2511.02103`).

## Main declarations

- `Papers.arxiv_2511_02103.normedResidualSeries`, `Papers.arxiv_2511_02103.oscpSeriesScore`,
  `Papers.arxiv_2511_02103.oscpScore`: normed residual series and parameterized OSCP scores.
- `Papers.arxiv_2511_02103.oscpSeriesQuantile`,
  `Papers.arxiv_2511_02103.oscpSeriesCalibratedRadii`, `Papers.arxiv_2511_02103.oscpQuantile`,
  `Papers.arxiv_2511_02103.oscpCalibratedRadii`,
  `Papers.arxiv_2511_02103.oscpCalibratedRadii_nonneg`,
  `Papers.arxiv_2511_02103.oscpStepRegion`, `Papers.arxiv_2511_02103.oscpRegion`,
  `Papers.arxiv_2511_02103.oscpRegion_eq_icpRegion`,
  `Papers.arxiv_2511_02103.oscpExtendedRegion`: recalibrated OSCP quantiles, unconditional
  step-radius nonnegativity, decoupled norm-ball regions, and agreement with `icpRegion`.
- `Papers.arxiv_2511_02103.oscp_validity_fixed`, `Papers.arxiv_2511_02103.oscp_validity_split`,
  `Papers.arxiv_2511_02103.oscp_validity_milp`,
  `Papers.arxiv_2511_02103.oscp_validity_fastAlgo`,
  `Papers.arxiv_2511_02103.oscp_extended_validity_fastAlgo`,
  `Papers.arxiv_2511_02103.le_integral_empiricalTestCoverage_oscp_fastAlgo`: finite-sample
  $(1 - \varepsilon)$ marginal validity, unrestricted validity over $\varepsilon \in (0, 1)$, and
  expected test-set coverage.
- `Papers.arxiv_2511_02103.oscp_empirical_radius_lower_bound`,
  `Papers.arxiv_2511_02103.oscpSeriesQuantile_eq_zero_of_isMilpOptimal`,
  `Papers.arxiv_2511_02103.oscp_empirical_quantile_eq_zero`,
  `Papers.arxiv_2511_02103.isLeast_averageRadius_empirical_cp_region`,
  `Papers.arxiv_2511_02103.isLeast_averageRadius_empirical_cp_region_fastAlgo`: empirical
  average-radius lower bound, quantile vanishing, and global empirical optimality.

## Source correspondence

- `ArXiv_version.tex` (`arXiv:2511.02103`): Section III-B
  (`\label{subsec: algo}`, Definition 4 `\label{def: residual-series}`, Theorem 1 `\label{thm:
  valid probability guarantee}`,
  Theorem 2 `\label{thm: my method is least conservative}`) and Appendix A
  (`\label{Appendix-proof: proof of my method is least conservative}`, Lemma 1
  `\label{lemma: cp_region_lower_bound}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02103

open MeasureTheory

/-! ### Normed Residual Series and Parameterized OSCP Score Functions -/

section ScoreFunctions

/-- Normed residual time series $\tilde{e}_t = \|\tilde{Y}_t\|$ induced by a residual trajectory
`tildeY : Fin T → E` in a seminormed additive commutative group. -/
def normedResidualSeries {T : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (tildeY : Fin T → E) : Fin T → ℝ := fun t ↦ ‖tildeY t‖
lemma normedResidualSeries_def {T : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (tildeY : Fin T → E) : normedResidualSeries tildeY = fun t ↦ ‖tildeY t‖ := by rfl
@[simp, grind =] lemma normedResidualSeries_apply {T : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (tildeY : Fin T → E) (t : Fin T) : normedResidualSeries tildeY t = ‖tildeY t‖ := by rfl
lemma normedResidualSeries_nonneg {T : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (tildeY : Fin T → E) (t : Fin T) : 0 ≤ normedResidualSeries tildeY t := norm_nonneg (tildeY t)

@[continuity, fun_prop] lemma continuous_normedResidualSeries {T : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] : Continuous (normedResidualSeries (T := T) (E := E)) :=
  continuous_pi fun t ↦ (continuous_apply t).norm
@[fun_prop] lemma measurable_normedResidualSeries {T : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable (normedResidualSeries (T := T) (E := E)) :=
  Measurable.of_eval fun t ↦ continuous_norm.measurable.comp (measurable_pi_apply t)

/-- Parameterized scalar non-conformity score $\max_{0 \le t < T} (e_t - r_t)$ for a scalar
residual series `e` and step-radius parameter vector `r` over a positive horizon $T \ge 1$. -/
def oscpSeriesScore {T : ℕ} [NeZero T] (r e : Fin T → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t ↦ e t - r t)
lemma oscpSeriesScore_def {T : ℕ} [NeZero T] (r e : Fin T → ℝ) :
    oscpSeriesScore r e = Finset.univ.sup' Finset.univ_nonempty (fun t ↦ e t - r t) := by rfl
@[simp, grind =] lemma oscpSeriesScore_le_iff {T : ℕ} [NeZero T] {r e : Fin T → ℝ} {q : ℝ} :
    oscpSeriesScore r e ≤ q ↔ ∀ t : Fin T, e t ≤ q + r t := by
  simp only [oscpSeriesScore_def, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
    sub_le_iff_le_add]
lemma sub_le_oscpSeriesScore {T : ℕ} [NeZero T] (r e : Fin T → ℝ) (t : Fin T) :
    e t - r t ≤ oscpSeriesScore r e := Finset.le_sup' (fun s ↦ e s - r s) (Finset.mem_univ t)
lemma neg_le_oscpSeriesScore_of_nonneg {T : ℕ} [NeZero T] {r e : Fin T → ℝ}
    (he : ∀ t : Fin T, 0 ≤ e t) (t : Fin T) : -r t ≤ oscpSeriesScore r e :=
  (by linarith [he t] : -r t ≤ e t - r t).trans (sub_le_oscpSeriesScore r e t)

@[continuity, fun_prop] lemma continuous_oscpSeriesScore_pair {T : ℕ} [NeZero T] :
    Continuous fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦ oscpSeriesScore p.1 p.2 := by
  rw [show (fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦ oscpSeriesScore p.1 p.2) =
      Finset.univ.sup' Finset.univ_nonempty
        fun t (p : (Fin T → ℝ) × (Fin T → ℝ)) ↦ p.2 t - p.1 t by
    ext p; simp [oscpSeriesScore_def, Finset.sup'_apply]]
  exact Finset.sup'_induction Finset.univ_nonempty
    (fun t (p : (Fin T → ℝ) × (Fin T → ℝ)) ↦ p.2 t - p.1 t)
    (fun _ hf _ hg ↦ hf.max hg) fun t _ ↦
      ((continuous_apply t).comp continuous_snd).sub ((continuous_apply t).comp continuous_fst)
@[continuity, fun_prop] lemma continuous_oscpSeriesScore {T : ℕ} [NeZero T] (r : Fin T → ℝ) :
    Continuous (oscpSeriesScore r) :=
  continuous_oscpSeriesScore_pair.comp (continuous_const.prodMk continuous_id)
@[fun_prop] lemma measurable_oscpSeriesScore_pair {T : ℕ} [NeZero T] :
    Measurable fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦ oscpSeriesScore p.1 p.2 :=
  continuous_oscpSeriesScore_pair.measurable
@[fun_prop] lemma measurable_oscpSeriesScore {T : ℕ} [NeZero T] (r : Fin T → ℝ) :
    Measurable (oscpSeriesScore r) := (continuous_oscpSeriesScore r).measurable

/-- Parameterized OSCP non-conformity score $\mathcal{A}(\tilde{\mathbf{Y}}) =
\max_{0 \le t < T} (\|\tilde{Y}_t\| - r_t)$ on residual trajectories in a seminormed additive
commutative group. -/
def oscpScore {T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (r : Fin T → ℝ) (tildeY : Fin T → E) : ℝ :=
  oscpSeriesScore r (normedResidualSeries tildeY)
lemma oscpScore_def {T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (r : Fin T → ℝ) (tildeY : Fin T → E) :
    oscpScore r tildeY = oscpSeriesScore r (normedResidualSeries tildeY) := by rfl
@[simp, grind =] lemma oscpScore_le_iff {T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    {r : Fin T → ℝ} {tildeY : Fin T → E} {q : ℝ} :
    oscpScore r tildeY ≤ q ↔ ∀ t : Fin T, ‖tildeY t‖ ≤ q + r t := by simp [oscpScore_def]
@[continuity, fun_prop] lemma continuous_oscpScore {T : ℕ} [NeZero T] {E : Type*}
    [SeminormedAddCommGroup E] (r : Fin T → ℝ) : Continuous (oscpScore (E := E) r) :=
  (continuous_oscpSeriesScore r).comp continuous_normedResidualSeries
@[fun_prop] lemma measurable_oscpScore_pair {T : ℕ} [NeZero T] {E : Type*}
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable fun p : (Fin T → ℝ) × (Fin T → E) ↦ oscpScore p.1 p.2 :=
  measurable_oscpSeriesScore_pair.comp
    (measurable_fst.prodMk (measurable_normedResidualSeries.comp measurable_snd))
@[fun_prop] lemma measurable_oscpScore {T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (r : Fin T → ℝ) :
    Measurable (oscpScore (E := E) r) :=
  measurable_oscpScore_pair.comp (measurable_const.prodMk measurable_id)

end ScoreFunctions

/-! ### Recalibrated Quantiles, Calibrated Radii, and OSCP Prediction Regions -/

section CalibratedRegions

/-- Recalibrated $p_2$-th smallest non-conformity score on scalar second-stage residual series
`ecal₂ : Fin n₂ → Fin T → ℝ`. -/
noncomputable def oscpSeriesQuantile {n₂ T : ℕ} [NeZero T] (p₂ : ℕ) (hp₂ : 1 ≤ p₂)
    (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (ecal₂ : Fin n₂ → Fin T → ℝ) : ℝ :=
  kthSmallest p₂ hp₂ hpn₂ (fun j ↦ oscpSeriesScore r (ecal₂ j))
lemma oscpSeriesQuantile_def {n₂ T : ℕ} [NeZero T] (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (r : Fin T → ℝ) (ecal₂ : Fin n₂ → Fin T → ℝ) :
    oscpSeriesQuantile p₂ hp₂ hpn₂ r ecal₂ =
      kthSmallest p₂ hp₂ hpn₂ (fun j ↦ oscpSeriesScore r (ecal₂ j)) := by rfl

/-- Recalibrated step-radius vector $R^{[p_2]} + r_t$ induced by scalar residual series `ecal₂`. -/
noncomputable def oscpSeriesCalibratedRadii {n₂ T : ℕ} [NeZero T] (p₂ : ℕ) (hp₂ : 1 ≤ p₂)
    (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (ecal₂ : Fin n₂ → Fin T → ℝ) (t : Fin T) : ℝ :=
  oscpSeriesQuantile p₂ hp₂ hpn₂ r ecal₂ + r t
lemma oscpSeriesCalibratedRadii_def {n₂ T : ℕ} [NeZero T] (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (r : Fin T → ℝ) (ecal₂ : Fin n₂ → Fin T → ℝ) :
    oscpSeriesCalibratedRadii p₂ hp₂ hpn₂ r ecal₂ =
      fun t ↦ oscpSeriesQuantile p₂ hp₂ hpn₂ r ecal₂ + r t := by rfl
@[simp, grind =] lemma oscpSeriesCalibratedRadii_apply {n₂ T : ℕ} [NeZero T] (p₂ : ℕ)
    (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (ecal₂ : Fin n₂ → Fin T → ℝ) (t : Fin T) :
    oscpSeriesCalibratedRadii p₂ hp₂ hpn₂ r ecal₂ t =
      oscpSeriesQuantile p₂ hp₂ hpn₂ r ecal₂ + r t := by rfl

/-- Whenever all second-stage scalar residuals `ecal₂ j t` are nonnegative, every recalibrated
radius $R^{[p_2]} + r_t$ is nonnegative regardless of the sign or magnitude of `r`. -/
theorem oscpSeriesCalibratedRadii_nonneg {n₂ T : ℕ} [NeZero T] (p₂ : ℕ) (hp₂ : 1 ≤ p₂)
    (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) {ecal₂ : Fin n₂ → Fin T → ℝ}
    (he : ∀ (j : Fin n₂) (t : Fin T), 0 ≤ ecal₂ j t) (t : Fin T) :
    0 ≤ oscpSeriesCalibratedRadii p₂ hp₂ hpn₂ r ecal₂ t := by
  rw [oscpSeriesCalibratedRadii_apply, oscpSeriesQuantile_def]
  have hneg : -r t ≤ kthSmallest p₂ hp₂ hpn₂ (fun j ↦ oscpSeriesScore r (ecal₂ j)) :=
    le_kthSmallest_of_forall_le p₂ hp₂ hpn₂ fun j ↦ neg_le_oscpSeriesScore_of_nonneg (he j) t
  linarith

/-- Recalibrated $p_2$-th smallest OSCP non-conformity score $R^{[p_2]}$ on second-stage
calibration residual trajectories `Dcal₂ : Fin n₂ → Fin T → E`. -/
noncomputable def oscpQuantile {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E) : ℝ :=
  oscpSeriesQuantile p₂ hp₂ hpn₂ r (fun j ↦ normedResidualSeries (Dcal₂ j))
lemma oscpQuantile_def {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E) :
    oscpQuantile p₂ hp₂ hpn₂ r Dcal₂ =
      oscpSeriesQuantile p₂ hp₂ hpn₂ r (fun j ↦ normedResidualSeries (Dcal₂ j)) := by rfl
lemma oscpQuantile_eq_kthSmallest {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E) :
    oscpQuantile p₂ hp₂ hpn₂ r Dcal₂ =
      kthSmallest p₂ hp₂ hpn₂ (fun j ↦ oscpScore r (Dcal₂ j)) := by rfl

/-- Recalibrated OSCP step-radius vector $R^{[p_2]} + r_t$ at horizon step `t`. -/
noncomputable def oscpCalibratedRadii {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E)
    (t : Fin T) : ℝ := oscpQuantile p₂ hp₂ hpn₂ r Dcal₂ + r t
lemma oscpCalibratedRadii_def {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E) :
    oscpCalibratedRadii p₂ hp₂ hpn₂ r Dcal₂ =
      fun t ↦ oscpQuantile p₂ hp₂ hpn₂ r Dcal₂ + r t := by rfl
@[simp, grind =] lemma oscpCalibratedRadii_apply {n₂ T : ℕ} [NeZero T] {E : Type*}
    [SeminormedAddCommGroup E] (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → E) (t : Fin T) :
    oscpCalibratedRadii p₂ hp₂ hpn₂ r Dcal₂ t = oscpQuantile p₂ hp₂ hpn₂ r Dcal₂ + r t := by rfl

/-- Unconditional nonnegativity of every recalibrated OSCP radius $R^{[p_2]} + r_t$. -/
theorem oscpCalibratedRadii_nonneg {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E)
    (t : Fin T) : 0 ≤ oscpCalibratedRadii p₂ hp₂ hpn₂ r Dcal₂ t :=
  oscpSeriesCalibratedRadii_nonneg p₂ hp₂ hpn₂ r
    (fun j s ↦ normedResidualSeries_nonneg (Dcal₂ j) s) t

/-- Per-step OSCP prediction region $\mathcal{C}_t = \overline{B}(\hat{Y}_t, R^{[p_2]} + r_t)$
centered at nominal state `hatY t`. -/
noncomputable def oscpStepRegion {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E)
    (hatY : Fin T → E) (t : Fin T) : Set E :=
  Metric.closedBall (hatY t) (oscpCalibratedRadii p₂ hp₂ hpn₂ r Dcal₂ t)
lemma oscpStepRegion_def {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E)
    (hatY : Fin T → E) (t : Fin T) : oscpStepRegion p₂ hp₂ hpn₂ r Dcal₂ hatY t =
      Metric.closedBall (hatY t) (oscpCalibratedRadii p₂ hp₂ hpn₂ r Dcal₂ t) := by rfl
@[simp, grind =] lemma mem_oscpStepRegion_iff {n₂ T : ℕ} [NeZero T] {E : Type*}
    [SeminormedAddCommGroup E] {p₂ : ℕ} {hp₂ : 1 ≤ p₂} {hpn₂ : p₂ ≤ n₂} {r : Fin T → ℝ}
    {Dcal₂ : Fin n₂ → Fin T → E} {hatY : Fin T → E} {t : Fin T} {y : E} :
    y ∈ oscpStepRegion p₂ hp₂ hpn₂ r Dcal₂ hatY t ↔
      ‖y - hatY t‖ ≤ oscpQuantile p₂ hp₂ hpn₂ r Dcal₂ + r t := by
  simp [oscpStepRegion_def, Metric.mem_closedBall, dist_eq_norm]
lemma oscpStepRegion_eq_setOf {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E)
    (hatY : Fin T → E) (t : Fin T) : oscpStepRegion p₂ hp₂ hpn₂ r Dcal₂ hatY t =
      {y : E | ‖y - hatY t‖ ≤ oscpQuantile p₂ hp₂ hpn₂ r Dcal₂ + r t} := by ext y; simp
lemma oscpStepRegion_nonempty {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E)
    (hatY : Fin T → E) (t : Fin T) : (oscpStepRegion p₂ hp₂ hpn₂ r Dcal₂ hatY t).Nonempty :=
  ⟨hatY t, by
    rw [mem_oscpStepRegion_iff, sub_self, norm_zero, ← oscpCalibratedRadii_apply]
    exact oscpCalibratedRadii_nonneg p₂ hp₂ hpn₂ r Dcal₂ t⟩

/-- Decoupled trajectory OSCP prediction region $\bigotimes_{t=0}^{T-1} \mathcal{C}_t$ around
nominal trajectory `hatY`. -/
noncomputable def oscpRegion {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E)
    (hatY : Fin T → E) : Set (Fin T → E) :=
  decoupledRegion (oscpStepRegion p₂ hp₂ hpn₂ r Dcal₂ hatY)
lemma oscpRegion_def {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E)
    (hatY : Fin T → E) : oscpRegion p₂ hp₂ hpn₂ r Dcal₂ hatY =
      decoupledRegion (oscpStepRegion p₂ hp₂ hpn₂ r Dcal₂ hatY) := by rfl
lemma oscpRegion_eq_normBallProduct {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E)
    (hatY : Fin T → E) : oscpRegion p₂ hp₂ hpn₂ r Dcal₂ hatY =
      normBallProduct hatY (oscpCalibratedRadii p₂ hp₂ hpn₂ r Dcal₂) := by
  rw [oscpRegion_def, normBallProduct_def]; rfl
@[simp, grind =] lemma mem_oscpRegion_iff {n₂ T : ℕ} [NeZero T] {E : Type*}
    [SeminormedAddCommGroup E] {p₂ : ℕ} {hp₂ : 1 ≤ p₂} {hpn₂ : p₂ ≤ n₂} {r : Fin T → ℝ}
    {Dcal₂ : Fin n₂ → Fin T → E} {hatY y : Fin T → E} :
    y ∈ oscpRegion p₂ hp₂ hpn₂ r Dcal₂ hatY ↔
      ∀ t : Fin T, ‖y t - hatY t‖ ≤ oscpQuantile p₂ hp₂ hpn₂ r Dcal₂ + r t := by
  simp [oscpRegion_def]

/-- Exact equivalence between `oscpRegion` and `icpRegion` induced by `oscpScore r`. -/
theorem oscpRegion_eq_icpRegion {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : ε < 1) (hp₂ : conformalRank ε n₂ ≤ n₂)
    (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E) (hatY : Fin T → E) :
    oscpRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂ r Dcal₂ hatY =
      icpRegion ε (oscpScore r) Dcal₂ hatY := by
  ext y; rw [mem_oscpRegion_iff, icpRegion_of_le hε hp₂, Set.mem_ofPred_eq, oscpScore_le_iff,
    oscpQuantile_eq_kthSmallest]; simp only [residualSeq_apply]
lemma isClosed_oscpRegion {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E)
    (hatY : Fin T → E) : IsClosed (oscpRegion p₂ hp₂ hpn₂ r Dcal₂ hatY) := by
  rw [oscpRegion_eq_normBallProduct]; exact isClosed_normBallProduct hatY _
lemma isBounded_oscpRegion {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E)
    (hatY : Fin T → E) : Bornology.IsBounded (oscpRegion p₂ hp₂ hpn₂ r Dcal₂ hatY) := by
  rw [oscpRegion_eq_normBallProduct]; exact isBounded_normBallProduct hatY _
lemma convex_oscpRegion {n₂ T : ℕ} [NeZero T] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E)
    (hatY : Fin T → E) : Convex ℝ (oscpRegion p₂ hp₂ hpn₂ r Dcal₂ hatY) := by
  rw [oscpRegion_eq_normBallProduct]; exact convex_normBallProduct hatY _
lemma measurableSet_oscpRegion {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E) (hatY : Fin T → E) :
    MeasurableSet (oscpRegion p₂ hp₂ hpn₂ r Dcal₂ hatY) := by
  rw [oscpRegion_eq_normBallProduct]; exact measurableSet_normBallProduct hatY _

/-- Extended OSCP trajectory prediction region across arbitrary error levels `ε`. -/
noncomputable def oscpExtendedRegion {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (ε : ℝ) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E) (hatY : Fin T → E) : Set (Fin T → E) :=
  icpRegion ε (oscpScore r) Dcal₂ hatY
lemma oscpExtendedRegion_def {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    (ε : ℝ) (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E) (hatY : Fin T → E) :
    oscpExtendedRegion ε r Dcal₂ hatY = icpRegion ε (oscpScore r) Dcal₂ hatY := by rfl
@[simp] lemma oscpExtendedRegion_of_le {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : ε < 1) (hp₂ : conformalRank ε n₂ ≤ n₂)
    (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E) (hatY : Fin T → E) :
    oscpExtendedRegion ε r Dcal₂ hatY =
      oscpRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂ r Dcal₂ hatY := by
  rw [oscpExtendedRegion_def, oscpRegion_eq_icpRegion hε hp₂]
@[simp] lemma oscpExtendedRegion_of_lt {n₂ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hp₂ : n₂ < conformalRank ε n₂)
    (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → E) (hatY : Fin T → E) :
    oscpExtendedRegion ε r Dcal₂ hatY = Set.univ := by
  rw [oscpExtendedRegion_def, icpRegion_of_lt hp₂]

end CalibratedRegions

/-! ### Finite-Sample Marginal Validity Guarantees for OSCP -/

section ValidityGuarantees

private lemma aemeasurable_snoc_traj {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {N : ℕ} {S : Ω → Fin N → α} {Snew : Ω → α} {P : Measure Ω}
    (hS : AEMeasurable S P) (hSnew : AEMeasurable Snew P) :
    AEMeasurable (fun ω ↦ Fin.snoc (α := fun _ ↦ α) (S ω) (Snew ω)) P := by
  refine AEMeasurable.of_eval fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [show (fun ω ↦ Fin.snoc (α := fun _ ↦ α) (S ω) (Snew ω) (Fin.last N)) = Snew by ext ω; simp]
    exact hSnew
  · rw [show (fun ω ↦ Fin.snoc (α := fun _ ↦ α) (S ω) (Snew ω) i.castSucc) =
        (fun f ↦ f i) ∘ S by ext ω; simp]
    exact (measurable_pi_apply i).comp_aemeasurable hS

/-- Finite-sample $(1 - \varepsilon)$ marginal validity of OSCP with fixed step-radius parameters
`r` under exchangeability of `Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω))`. -/
theorem oscp_validity_fixed {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₂ T : ℕ} [NeZero T] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (r : Fin T → ℝ)
    {Dcal₂ : Ω → Fin n₂ → Fin T → E} {Ynew hatYnew : Ω → Fin T → E}
    (hDcal₂ : AEMeasurable Dcal₂ P)
    (hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω))) P)
    {ε : ℝ} (hε : ε < 1) (hp₂ : conformalRank ε n₂ ≤ n₂) :
    (1 - ε ≤ P.real {ω | ∀ t : Fin T,
        Ynew ω t ∈ oscpStepRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          r (Dcal₂ ω) (hatYnew ω) t}) ∧
      IsValidPredictor P ε (fun ω hatY ↦ oscpRegion (conformalRank ε n₂)
        (one_le_conformalRank hε) hp₂ r (Dcal₂ ω) hatY) Ynew hatYnew := by
  have hA : Measurable (oscpScore (E := E) r) := measurable_oscpScore r
  have hS : AEMeasurable (fun ω (j : Fin n₂) ↦ oscpScore r (Dcal₂ ω j)) P :=
    AEMeasurable.of_eval fun j ↦
      hA.comp_aemeasurable ((measurable_pi_apply j).comp_aemeasurable hDcal₂)
  have hMapExch := hExch.map (aemeasurable_snoc_traj hDcal₂ hRes) hA
  rw [show (fun ω j ↦ oscpScore r
        (Fin.snoc (α := fun _ ↦ Fin T → E) (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)) j)) =
      fun ω ↦ Fin.snoc (α := fun _ ↦ ℝ)
        (fun j ↦ oscpScore r (Dcal₂ ω j)) (oscpScore r (residualSeq (Ynew ω) (hatYnew ω))) by
    ext ω k; refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp] at hMapExch
  have hValid : IsValidPredictor P ε (fun ω hatY ↦ oscpRegion (conformalRank ε n₂)
      (one_le_conformalRank hε) hp₂ r (Dcal₂ ω) hatY) Ynew hatYnew := by
    rw [isValidPredictor_iff]
    simp only [oscpRegion_eq_icpRegion hε hp₂, icpRegion_of_le hε hp₂, Set.mem_ofPred_eq]
    exact icp_score_validity hS (hA.comp_aemeasurable hRes) hMapExch hε hp₂
  exact ⟨isValidPredictor_decoupled_iff.mp (by simpa only [oscpRegion_def] using hValid), hValid⟩

/-- Split-calibrated $(1 - \varepsilon)$ marginal validity of OSCP for any measurable parameter
selection rule `ρ : (Fin n₁ → Fin T → E) → (Fin T → ℝ)` fitted on $D_{\mathrm{cal}, 1}$ and
recalibrated on $D_{\mathrm{cal}, 2}$. -/
theorem oscp_validity_split {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₁ n₂ T : ℕ} [NeZero T] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {ρ : (Fin n₁ → Fin T → E) → (Fin T → ℝ)} (hρ : Measurable ρ)
    {Dcal₁ : Ω → Fin n₁ → Fin T → E} {Dcal₂ : Ω → Fin n₂ → Fin T → E}
    {Ynew hatYnew : Ω → Fin T → E}
    (hDcal₁ : AEMeasurable Dcal₁ P) (hDcal₂ : AEMeasurable Dcal₂ P)
    (hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) P)
    {ε : ℝ} (hε : ε < 1) (hp₂ : conformalRank ε n₂ ≤ n₂) :
    (1 - ε ≤ P.real {ω | ∀ t : Fin T,
        Ynew ω t ∈ oscpStepRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (ρ (Dcal₁ ω)) (Dcal₂ ω) (hatYnew ω) t}) ∧
      IsValidPredictor P ε (fun ω hatY ↦ oscpRegion (conformalRank ε n₂)
        (one_le_conformalRank hε) hp₂ (ρ (Dcal₁ ω)) (Dcal₂ ω) hatY) Ynew hatYnew := by
  let Φ : (Fin n₁ → Fin T → E) × (Fin T → E) → ℝ := fun p ↦ oscpScore (ρ p.1) p.2
  have hΦ : Measurable Φ :=
    measurable_oscpScore_pair.comp ((hρ.comp measurable_fst).prodMk measurable_snd)
  have hScoreExch := IsExchangeableCollection.splitCalTestScore hDcal₁ hDcal₂ hRes hExch hΦ
  have hS : AEMeasurable (fun ω (j : Fin n₂) ↦ Φ (Dcal₁ ω, Dcal₂ ω j)) P :=
    AEMeasurable.of_eval fun j ↦
      hΦ.comp_aemeasurable (hDcal₁.prodMk ((measurable_pi_apply j).comp_aemeasurable hDcal₂))
  have hValid : IsValidPredictor P ε (fun ω hatY ↦ oscpRegion (conformalRank ε n₂)
      (one_le_conformalRank hε) hp₂ (ρ (Dcal₁ ω)) (Dcal₂ ω) hatY) Ynew hatYnew := by
    rw [isValidPredictor_iff]
    simp only [oscpRegion_eq_icpRegion hε hp₂, icpRegion_of_le hε hp₂, Set.mem_ofPred_eq]
    exact icp_score_validity hS (hΦ.comp_aemeasurable (hDcal₁.prodMk hRes)) hScoreExch hε hp₂
  exact ⟨isValidPredictor_decoupled_iff.mp (by simpa only [oscpRegion_def] using hValid), hValid⟩

/-- End-to-end $(1 - \varepsilon)$ marginal validity of OSCP when optimal step radii are computed
on $D_{\mathrm{cal}, 1}$ via `canonicalMilpRadii`. -/
theorem oscp_validity_milp {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₁ n₂ T : ℕ} [NeZero T] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Dcal₁ : Ω → Fin n₁ → Fin T → E} {Dcal₂ : Ω → Fin n₂ → Fin T → E}
    {Ynew hatYnew : Ω → Fin T → E}
    (hDcal₁ : AEMeasurable Dcal₁ P) (hDcal₂ : AEMeasurable Dcal₂ P)
    (hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) P)
    {ε : ℝ} (hε : ε < 1) (hp₁ : conformalRank ε n₁ ≤ n₁) (hp₂ : conformalRank ε n₂ ≤ n₂) :
    (1 - ε ≤ P.real {ω | ∀ t : Fin T,
        Ynew ω t ∈ oscpStepRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (canonicalMilpRadii (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ normedResidualSeries (Dcal₁ ω i))) (Dcal₂ ω) (hatYnew ω) t}) ∧
      IsValidPredictor P ε (fun ω hatY ↦ oscpRegion (conformalRank ε n₂)
        (one_le_conformalRank hε) hp₂ (canonicalMilpRadii (conformalRank ε n₁)
          (one_le_conformalRank hε) hp₁ (fun i ↦ normedResidualSeries (Dcal₁ ω i)))
        (Dcal₂ ω) hatY) Ynew hatYnew :=
  oscp_validity_split ((measurable_canonicalMilpRadii _ _ _).comp
    (Measurable.of_eval fun i ↦ measurable_normedResidualSeries.comp (measurable_pi_apply i)))
    hDcal₁ hDcal₂ hRes hExch hε hp₂

/-- End-to-end $(1 - \varepsilon)$ marginal validity of OSCP when optimal step radii are computed
on $D_{\mathrm{cal}, 1}$ via `oscpFastAlgo`. -/
theorem oscp_validity_fastAlgo {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₁ n₂ T : ℕ} [NeZero T] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Dcal₁ : Ω → Fin n₁ → Fin T → E} {Dcal₂ : Ω → Fin n₂ → Fin T → E}
    {Ynew hatYnew : Ω → Fin T → E}
    (hDcal₁ : AEMeasurable Dcal₁ P) (hDcal₂ : AEMeasurable Dcal₂ P)
    (hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) P)
    {ε : ℝ} (hε : ε < 1) (hp₁ : conformalRank ε n₁ ≤ n₁) (hp₂ : conformalRank ε n₂ ≤ n₂) :
    (1 - ε ≤ P.real {ω | ∀ t : Fin T,
        Ynew ω t ∈ oscpStepRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ normedResidualSeries (Dcal₁ ω i))) (Dcal₂ ω) (hatYnew ω) t}) ∧
      IsValidPredictor P ε (fun ω hatY ↦ oscpRegion (conformalRank ε n₂)
        (one_le_conformalRank hε) hp₂ (oscpFastAlgo (conformalRank ε n₁)
          (one_le_conformalRank hε) hp₁ (fun i ↦ normedResidualSeries (Dcal₁ ω i)))
        (Dcal₂ ω) hatY) Ynew hatYnew :=
  oscp_validity_split ((measurable_oscpFastAlgo _ _ _).comp
    (Measurable.of_eval fun i ↦ measurable_normedResidualSeries.comp (measurable_pi_apply i)))
    hDcal₁ hDcal₂ hRes hExch hε hp₂

/-- Unrestricted end-to-end $(1 - \varepsilon)$ marginal validity of extended OSCP with
`oscpFastAlgo` across all $\varepsilon \in (0, 1)$, without sample-size assumptions. -/
theorem oscp_extended_validity_fastAlgo {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₁ n₂ T : ℕ} [NeZero T] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Dcal₁ : Ω → Fin n₁ → Fin T → E} {Dcal₂ : Ω → Fin n₂ → Fin T → E}
    {Ynew hatYnew : Ω → Fin T → E}
    (hDcal₁ : AEMeasurable Dcal₁ P) (hDcal₂ : AEMeasurable Dcal₂ P)
    (hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    IsValidPredictor P ε
      (fun ω hatY ↦ oscpExtendedRegion ε
        (if hp₁ : conformalRank ε n₁ ≤ n₁ then oscpFastAlgo (conformalRank ε n₁)
          (one_le_conformalRank hε.2) hp₁ (fun i ↦ normedResidualSeries (Dcal₁ ω i))
        else 0) (Dcal₂ ω) hatY) Ynew hatYnew := by
  by_cases hp₂ : conformalRank ε n₂ ≤ n₂
  · let ρ : (Fin n₁ → Fin T → E) → (Fin T → ℝ) := fun d₁ ↦
      if hp₁ : conformalRank ε n₁ ≤ n₁ then oscpFastAlgo (conformalRank ε n₁)
        (one_le_conformalRank hε.2) hp₁ (fun i ↦ normedResidualSeries (d₁ i)) else 0
    have hρ : Measurable ρ := by
      by_cases hp₁ : conformalRank ε n₁ ≤ n₁ <;> simp only [ρ, hp₁, ↓reduceDIte]
      · exact (measurable_oscpFastAlgo _ _ _).comp
          (Measurable.of_eval fun i ↦ measurable_normedResidualSeries.comp (measurable_pi_apply i))
      · exact measurable_const
    simpa only [oscpExtendedRegion_of_le hε.2 hp₂, ρ] using
      (oscp_validity_split hρ hDcal₁ hDcal₂ hRes hExch hε.2 hp₂).2
  · rw [isValidPredictor_iff]
    simp only [oscpExtendedRegion_of_lt (Nat.lt_of_not_ge hp₂), Set.mem_univ, Set.ofPred_true,
      probReal_univ]
    linarith [hε.1]

/-- Expected test-set coverage guarantee for `oscpFastAlgo` over an $M$-trajectory test split
($M \ge 1$). -/
theorem le_integral_empiricalTestCoverage_oscp_fastAlgo
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n₁ n₂ T M : ℕ} [NeZero T] [NeZero M] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Dcal₁ : Ω → Fin n₁ → Fin T → E} {Dcal₂ : Ω → Fin n₂ → Fin T → E}
    {Ytest hatYtest : Fin M → Ω → Fin T → E}
    (hDcal₁ : Measurable Dcal₁) (hDcal₂ : Measurable Dcal₂)
    (hRes : ∀ m : Fin M, Measurable fun ω ↦ residualSeq (Ytest m ω) (hatYtest m ω))
    (hExch : ∀ m : Fin M, IsExchangeableCollection (fun ω ↦ Fin.append (Dcal₁ ω)
      (Fin.snoc (Dcal₂ ω) (residualSeq (Ytest m ω) (hatYtest m ω)))) P)
    {ε : ℝ} (hε : ε < 1) (hp₁ : conformalRank ε n₁ ≤ n₁) (hp₂ : conformalRank ε n₂ ≤ n₂) :
    1 - ε ≤ ∫ ω, empiricalTestCoverage
      (fun hatY ↦ oscpRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
        (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
          (fun i ↦ normedResidualSeries (Dcal₁ ω i))) (Dcal₂ ω) hatY)
      (fun m ↦ hatYtest m ω) (fun m ↦ Ytest m ω) ∂P := by
  let r_fn : Ω → Fin T → ℝ := fun ω ↦ oscpFastAlgo (conformalRank ε n₁)
    (one_le_conformalRank hε) hp₁ (fun i ↦ normedResidualSeries (Dcal₁ ω i))
  have hr_meas : Measurable r_fn := (measurable_oscpFastAlgo _ _ _).comp
    (Measurable.of_eval fun i ↦
      measurable_normedResidualSeries.comp ((measurable_pi_apply i).comp hDcal₁))
  have hq_meas : Measurable fun ω ↦
      oscpQuantile (conformalRank ε n₂) (one_le_conformalRank hε) hp₂ (r_fn ω) (Dcal₂ ω) :=
    (measurable_kthSmallest _ _ _).comp (Measurable.of_eval fun j ↦
      measurable_oscpScore_pair.comp (hr_meas.prodMk ((measurable_pi_apply j).comp hDcal₂)))
  refine le_integral_empiricalTestCoverage_of_isValidPredictor (fun m ↦ ?_) (fun m ↦
    (oscp_validity_fastAlgo hDcal₁.aemeasurable hDcal₂.aemeasurable
      (hRes m).aemeasurable (hExch m) hε hp₁ hp₂).2)
  rw [show {ω | Ytest m ω ∈ oscpRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
      (r_fn ω) (Dcal₂ ω) (hatYtest m ω)} =
    {ω | oscpScore (r_fn ω) (residualSeq (Ytest m ω) (hatYtest m ω)) ≤
      oscpQuantile (conformalRank ε n₂) (one_le_conformalRank hε) hp₂ (r_fn ω) (Dcal₂ ω)} by
    ext ω; simp only [Set.mem_ofPred_eq, mem_oscpRegion_iff, oscpScore_le_iff, residualSeq_apply]]
  exact measurableSet_le (measurable_oscpScore_pair.comp (hr_meas.prodMk (hRes m))) hq_meas

end ValidityGuarantees

/-! ### Empirical Average-Radius Lower Bound and Optimality of OSCP -/

section EmpiricalOptimality

/-- Any closed norm-ball trajectory region `normBallProduct` containing at least `p₁` trajectories
of $(Y_{\mathrm{cal}, 1}, \hat{Y}_{\mathrm{cal}, 1})$ has `averageRadius` at least that of any
`(MILP)`-optimal radius vector `rStar`. -/
theorem averageRadius_milp_le_of_card_mem_normBallProduct_ge
    {n₁ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    {p₁ : ℕ} {Ycal₁ hatYcal₁ : Fin n₁ → Fin T → E} {rStar r : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hOpt : IsMilpOptimal
      (fun i ↦ normedResidualSeries (residualSeq (Ycal₁ i) (hatYcal₁ i))) p₁ rStar bStar)
    (hcard : p₁ ≤ (@Finset.filter (Fin n₁) (fun i ↦ Ycal₁ i ∈ normBallProduct (hatYcal₁ i) r)
      (Classical.decPred _) Finset.univ).card) :
    averageRadius rStar ≤ averageRadius r := by
  classical
  have hfilter : (Finset.univ.filter fun i : Fin n₁ ↦ Ycal₁ i ∈ normBallProduct (hatYcal₁ i) r) =
      Finset.univ.filter fun i : Fin n₁ ↦
        ∀ t : Fin T, normedResidualSeries (residualSeq (Ycal₁ i) (hatYcal₁ i)) t ≤ r t := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_normBallProduct_iff_residualSeq,
      normedResidualSeries_apply]
  have hcard' : p₁ ≤ (Finset.univ.filter fun i : Fin n₁ ↦
      ∀ t : Fin T, normedResidualSeries (residualSeq (Ycal₁ i) (hatYcal₁ i)) t ≤ r t).card := by
    simpa only [← hfilter, Finset.filter_congr_decidable] using hcard
  obtain ⟨b, hb⟩ := (exists_isMilpFeasible_iff_card_ge
    (fun i ↦ normedResidualSeries (residualSeq (Ycal₁ i) (hatYcal₁ i))) p₁ r).mpr hcard'
  exact averageRadius_le_iff_milpObjective_le.mpr ((isMilpOptimal_iff.mp hOpt).2 r b hb)

/-- Residual-space empirical radius lower bound when `icpRegion ε A Dcal₁ 0 = normBallProduct 0 r`.
-/
theorem oscp_empirical_radius_lower_bound_zero
    {n₁ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : ε < 1) (hp₁ : conformalRank ε n₁ ≤ n₁)
    {A : (Fin T → E) → ℝ} {Dcal₁ : Fin n₁ → Fin T → E} {rStar r : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hOpt : IsMilpOptimal (fun i ↦ normedResidualSeries (Dcal₁ i))
      (conformalRank ε n₁) rStar bStar)
    (h_eq : icpRegion ε A Dcal₁ 0 = normBallProduct 0 r) :
    (∀ t : Fin T, 0 ≤ r t) ∧ averageRadius rStar ≤ averageRadius r := by
  classical
  refine ⟨icpRegion_normBall_radius_nonneg hε hp₁ h_eq, ?_⟩
  have hres_pt (j : Fin n₁) : residualSeq (Dcal₁ j) 0 = Dcal₁ j := by ext t; simp
  have hcard_icp := card_cal_mem_icpRegion_ge hε hp₁ A Dcal₁ (fun _ ↦ 0)
  have hfilter : (Finset.univ.filter fun i : Fin n₁ ↦
      Dcal₁ i ∈ icpRegion ε A (fun j ↦ residualSeq (Dcal₁ j) 0) 0) =
      Finset.univ.filter fun i : Fin n₁ ↦ Dcal₁ i ∈ normBallProduct 0 r := by
    ext i; rw [funext hres_pt, h_eq]
  have hcard_ball : conformalRank ε n₁ ≤
      (@Finset.filter (Fin n₁) (fun i ↦ Dcal₁ i ∈ normBallProduct (0 : Fin T → E) r)
        (Classical.decPred _) Finset.univ).card := by
    simpa only [Finset.filter_congr_decidable, hfilter] using hcard_icp
  have hOpt' : IsMilpOptimal (fun i ↦ normedResidualSeries (residualSeq (Dcal₁ i) 0))
      (conformalRank ε n₁) rStar bStar := by simpa only [hres_pt] using hOpt
  exact averageRadius_milp_le_of_card_mem_normBallProduct_ge hOpt' hcard_ball

/-- Empirical radius lower bound over arbitrary score functions `A`: if `icpRegion` constructed on
$D_{\mathrm{cal}, 1}$ has closed norm-ball product shape with step radii `r`, then `r` is
pointwise nonnegative and `averageRadius rStar ≤ averageRadius r`. -/
theorem oscp_empirical_radius_lower_bound
    {n₁ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : ε < 1) (hp₁ : conformalRank ε n₁ ≤ n₁)
    {A : (Fin T → E) → ℝ} {Ycal₁ hatYcal₁ : Fin n₁ → Fin T → E}
    {rStar r : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hOpt : IsMilpOptimal (fun i ↦ normedResidualSeries (residualSeq (Ycal₁ i) (hatYcal₁ i)))
      (conformalRank ε n₁) rStar bStar)
    (h_shape : ∀ hatY : Fin T → E,
      icpRegion ε A (fun i ↦ residualSeq (Ycal₁ i) (hatYcal₁ i)) hatY = normBallProduct hatY r) :
    (∀ t : Fin T, 0 ≤ r t) ∧ averageRadius rStar ≤ averageRadius r :=
  oscp_empirical_radius_lower_bound_zero hε hp₁ hOpt (h_shape 0)

/-- Exact vanishing of the empirical $p_1$-th smallest scalar OSCP score at any `(MILP)`-optimal
step-radius vector `rStar`. -/
theorem oscpSeriesQuantile_eq_zero_of_isMilpOptimal
    {n₁ T : ℕ} [NeZero T] {p₁ : ℕ} (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    {e : Fin n₁ → Fin T → ℝ} {rStar : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hOpt : IsMilpOptimal e p₁ rStar bStar) :
    oscpSeriesQuantile p₁ hp₁ hpn₁ rStar e = 0 := by
  obtain ⟨hFeas, hMin⟩ := isMilpOptimal_iff.mp hOpt
  obtain ⟨_, hsum, hbin⟩ := isMilpFeasible_iff.mp hFeas
  have hle : oscpSeriesQuantile p₁ hp₁ hpn₁ rStar e ≤ 0 := by
    rw [oscpSeriesQuantile_def]
    refine kthSmallest_le_of_card_le p₁ hp₁ hpn₁
      (card_supportFinset_of_sum_eq hbin hsum).ge fun i hi ↦ ?_
    rw [oscpSeriesScore_le_iff]; intro t; rw [zero_add]
    exact le_of_isMilpFeasible_of_mem_supportFinset hFeas hi t
  refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
  rw [oscpSeriesQuantile_def, kthSmallest_lt_iff] at hlt
  obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hlt
  have hI'ne : I'.Nonempty := Finset.card_pos.mp (by omega)
  have hFeas' := isMilpFeasible_subsetEnvelopeRadii e hI'ne hI'card
  have hlt_pt : ∀ t : Fin T, subsetEnvelopeRadii e I' hI'ne t < rStar t := fun t ↦ by
    rw [subsetEnvelopeRadii_apply, Finset.sup'_lt_iff]; intro i hi
    linarith [(Finset.mem_filter.mp (hI'sub hi)).2, sub_le_oscpSeriesScore rStar (e i) t]
  have hlt_obj : milpObjective (subsetEnvelopeRadii e I' hI'ne) < milpObjective rStar := by
    rw [milpObjective_apply, milpObjective_apply]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ ↦ hlt_pt t
  exact (hMin _ _ hFeas').not_gt hlt_obj

/-- Exact vanishing $R^{[p_1]} = 0$ of the empirical OSCP quantile when `oscpScore rStar` is
evaluated on the same dataset $D_{\mathrm{cal}, 1}$ on which `rStar` solves `(MILP)`. -/
theorem oscp_empirical_quantile_eq_zero
    {n₁ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E] {p₁ : ℕ} (hp₁ : 1 ≤ p₁)
    (hpn₁ : p₁ ≤ n₁) {Dcal₁ : Fin n₁ → Fin T → E} {rStar : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hOpt : IsMilpOptimal (fun i ↦ normedResidualSeries (Dcal₁ i)) p₁ rStar bStar) :
    oscpQuantile p₁ hp₁ hpn₁ rStar Dcal₁ = 0 := by
  rw [oscpQuantile_def]; exact oscpSeriesQuantile_eq_zero_of_isMilpOptimal hp₁ hpn₁ hOpt

/-- Calibrating on $D_{\mathrm{cal}, 1}$ with `(MILP)`-optimal parameters `rStar` yields the
closed ball $\overline{B}(\hat{Y}_t, r_t^*)$ at each horizon step `t`. -/
theorem oscp_empirical_stepRegion_eq_closedBall
    {n₁ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E] {p₁ : ℕ} (hp₁ : 1 ≤ p₁)
    (hpn₁ : p₁ ≤ n₁) {Dcal₁ : Fin n₁ → Fin T → E} {rStar : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hOpt : IsMilpOptimal (fun i ↦ normedResidualSeries (Dcal₁ i)) p₁ rStar bStar)
    (hatY : Fin T → E) (t : Fin T) :
    oscpStepRegion p₁ hp₁ hpn₁ rStar Dcal₁ hatY t = Metric.closedBall (hatY t) (rStar t) := by
  rw [oscpStepRegion_def, oscpCalibratedRadii_apply,
    oscp_empirical_quantile_eq_zero hp₁ hpn₁ hOpt, zero_add]

/-- Calibrating on $D_{\mathrm{cal}, 1}$ with `(MILP)`-optimal parameters `rStar` recovers the
trajectory norm-ball product `normBallProduct hatY rStar`. -/
theorem oscp_empirical_region_eq_normBallProduct
    {n₁ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E] {p₁ : ℕ} (hp₁ : 1 ≤ p₁)
    (hpn₁ : p₁ ≤ n₁) {Dcal₁ : Fin n₁ → Fin T → E} {rStar : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hOpt : IsMilpOptimal (fun i ↦ normedResidualSeries (Dcal₁ i)) p₁ rStar bStar)
    (hatY : Fin T → E) :
    oscpRegion p₁ hp₁ hpn₁ rStar Dcal₁ hatY = normBallProduct hatY rStar := by
  rw [oscpRegion_def, normBallProduct_def]
  congr 1; funext t; exact oscp_empirical_stepRegion_eq_closedBall hp₁ hpn₁ hOpt hatY t

/-- On $D_{\mathrm{cal}, 1}$, the calibrated OSCP radii at any `(MILP)` optimum `rStar` have
horizon average radius equal to `averageRadius rStar`. -/
theorem averageRadius_oscpCalibratedRadii_eq_of_isMilpOptimal
    {n₁ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E] {p₁ : ℕ} (hp₁ : 1 ≤ p₁)
    (hpn₁ : p₁ ≤ n₁) {Dcal₁ : Fin n₁ → Fin T → E} {rStar : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hOpt : IsMilpOptimal (fun i ↦ normedResidualSeries (Dcal₁ i)) p₁ rStar bStar) :
    averageRadius (oscpCalibratedRadii p₁ hp₁ hpn₁ rStar Dcal₁) = averageRadius rStar := by
  rw [show oscpCalibratedRadii p₁ hp₁ hpn₁ rStar Dcal₁ = rStar by
    ext t; rw [oscpCalibratedRadii_apply, oscp_empirical_quantile_eq_zero hp₁ hpn₁ hOpt, zero_add]]

/-- Empirical average-radius minimization: `averageRadius rStar` is the least `averageRadius`
achievable on $D_{\mathrm{cal}, 1}$ by any inductive conformal region `icpRegion` of closed
norm-ball product shape across all score functions `A : (Fin T → E) → ℝ`. -/
theorem isLeast_averageRadius_empirical_cp_region
    {n₁ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : ε < 1) (hp₁ : conformalRank ε n₁ ≤ n₁)
    {Dcal₁ : Fin n₁ → Fin T → E} {rStar : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hOpt : IsMilpOptimal (fun i ↦ normedResidualSeries (Dcal₁ i))
      (conformalRank ε n₁) rStar bStar) :
    IsLeast {avg : ℝ | ∃ (A : (Fin T → E) → ℝ) (r : Fin T → ℝ),
      (∀ hatY : Fin T → E, icpRegion ε A Dcal₁ hatY = normBallProduct hatY r) ∧
      avg = averageRadius r} (averageRadius rStar) := by
  refine ⟨⟨oscpScore rStar, rStar, fun hatY ↦ ?_, rfl⟩, ?_⟩
  · rw [← oscpRegion_eq_icpRegion hε hp₁,
      oscp_empirical_region_eq_normBallProduct (one_le_conformalRank hε) hp₁ hOpt]
  · rintro _ ⟨A, r, h_shape, rfl⟩
    exact (oscp_empirical_radius_lower_bound_zero hε hp₁ hOpt (h_shape 0)).2

/-- Parameter-free empirical average-radius minimization instantiated directly on `oscpFastAlgo`. -/
theorem isLeast_averageRadius_empirical_cp_region_fastAlgo
    {n₁ T : ℕ} [NeZero T] {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : ε < 1) (hp₁ : conformalRank ε n₁ ≤ n₁) (Dcal₁ : Fin n₁ → Fin T → E) :
    IsLeast {avg : ℝ | ∃ (A : (Fin T → E) → ℝ) (r : Fin T → ℝ),
      (∀ hatY : Fin T → E, icpRegion ε A Dcal₁ hatY = normBallProduct hatY r) ∧
      avg = averageRadius r}
      (averageRadius (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
        (fun i ↦ normedResidualSeries (Dcal₁ i)))) := by
  obtain ⟨_, hOpt⟩ := exists_isMilpOptimal_oscpFastAlgo
    (conformalRank ε n₁) (one_le_conformalRank hε) hp₁ (fun i ↦ normedResidualSeries (Dcal₁ i))
  exact isLeast_averageRadius_empirical_cp_region hε hp₁ hOpt

/-- In any nontrivial real normed space, no norm-ball inductive conformal predictor on
$D_{\mathrm{cal}, 1}$ is strictly more efficient than empirical OSCP with respect to
`sumStepDiameters`. -/
theorem not_isMoreEfficient_sumStepDiameters_empirical_oscp
    {n₁ T : ℕ} [NeZero T] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {ε : ℝ} (hε : ε < 1) (hp₁ : conformalRank ε n₁ ≤ n₁)
    {Dcal₁ : Fin n₁ → Fin T → E} {rStar : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hOpt : IsMilpOptimal (fun i ↦ normedResidualSeries (Dcal₁ i))
      (conformalRank ε n₁) rStar bStar)
    {A : (Fin T → E) → ℝ} {r : Fin T → ℝ}
    (h_shape : ∀ hatY : Fin T → E, icpRegion ε A Dcal₁ hatY = normBallProduct hatY r)
    (hatY : Fin T → E) :
    ¬ IsMoreEfficient sumStepDiameters hatY (fun y t ↦ Metric.closedBall (y t) (r t))
        (oscpStepRegion (conformalRank ε n₁) (one_le_conformalRank hε) hp₁ rStar Dcal₁) := by
  obtain ⟨hr, hle⟩ := oscp_empirical_radius_lower_bound_zero hε hp₁ hOpt (h_shape 0)
  have hrStar : ∀ t : Fin T, 0 ≤ rStar t := nonneg_of_isMilpFeasible (one_le_conformalRank hε) hp₁
    (fun i t ↦ normedResidualSeries_nonneg (Dcal₁ i) t) (isMilpOptimal_iff.mp hOpt).1
  have hstep : oscpStepRegion (conformalRank ε n₁) (one_le_conformalRank hε) hp₁ rStar Dcal₁ =
      fun y t ↦ Metric.closedBall (y t) (rStar t) := by
    ext y t y'; rw [oscp_empirical_stepRegion_eq_closedBall (one_le_conformalRank hε) hp₁ hOpt y t]
  rw [hstep, isMoreEfficient_sumStepDiameters_closedBall_iff hatY hr hrStar]
  exact not_lt.mpr hle

/-- In dimension $d = 1$ (`EuclideanSpace ℝ (Fin 1)`), no norm-ball inductive conformal predictor
on $D_{\mathrm{cal}, 1}$ is strictly more efficient than empirical OSCP with respect to
`sumStepVolumes`. -/
theorem not_isMoreEfficient_sumStepVolumes_dim_one_empirical_oscp
    {n₁ T : ℕ} [NeZero T] {ε : ℝ} (hε : ε < 1) (hp₁ : conformalRank ε n₁ ≤ n₁)
    {Dcal₁ : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin 1)} {rStar : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hOpt : IsMilpOptimal (fun i ↦ normedResidualSeries (Dcal₁ i))
      (conformalRank ε n₁) rStar bStar)
    {A : (Fin T → EuclideanSpace ℝ (Fin 1)) → ℝ} {r : Fin T → ℝ}
    (h_shape : ∀ hatY : Fin T → EuclideanSpace ℝ (Fin 1),
      icpRegion ε A Dcal₁ hatY = normBallProduct hatY r)
    (hatY : Fin T → EuclideanSpace ℝ (Fin 1)) :
    ¬ IsMoreEfficient sumStepVolumes hatY (fun y t ↦ Metric.closedBall (y t) (r t))
        (oscpStepRegion (conformalRank ε n₁) (one_le_conformalRank hε) hp₁ rStar Dcal₁) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  obtain ⟨hr, hle⟩ := oscp_empirical_radius_lower_bound_zero hε hp₁ hOpt (h_shape 0)
  have hrStar : ∀ t : Fin T, 0 ≤ rStar t := nonneg_of_isMilpFeasible (one_le_conformalRank hε) hp₁
    (fun i t ↦ normedResidualSeries_nonneg (Dcal₁ i) t) (isMilpOptimal_iff.mp hOpt).1
  have hstep : oscpStepRegion (conformalRank ε n₁) (one_le_conformalRank hε) hp₁ rStar Dcal₁ =
      fun y t ↦ Metric.closedBall (y t) (rStar t) := by
    ext y t y'; rw [oscp_empirical_stepRegion_eq_closedBall (one_le_conformalRank hε) hp₁ hOpt y t]
  intro hEff
  rw [isMoreEfficient_iff, hstep, sumStepVolumes_dim_one_eq_sumStepDiameters hatY hr,
    sumStepVolumes_dim_one_eq_sumStepDiameters hatY hrStar] at hEff
  have hEffDiam : IsMoreEfficient sumStepDiameters hatY
      (fun y t ↦ Metric.closedBall (y t) (r t))
      (fun y t ↦ Metric.closedBall (y t) (rStar t)) := isMoreEfficient_iff.mpr hEff
  exact not_lt.mpr hle ((isMoreEfficient_sumStepDiameters_closedBall_iff hatY hr hrStar).mp
    hEffDiam)

end EmpiricalOptimality

end Papers.arxiv_2511_02103
