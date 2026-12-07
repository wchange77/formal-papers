module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simone Cuonzo and Nina Deliu, "Conformal Prediction Intervals with Tail-Specific Guarantees",
arXiv:2606.18199v1 (2026-06-16), https://arxiv.org/abs/2606.18199v1. Original paper copyright
(c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2606_18199.ShortTermRegret

/-!
# Short-Term DtACI Stochastic-Process MSE Bounds and One-Sided Coverage Bridges

Formalization of the stochastic-process finite-sample mean-squared error (`MSE`) bounds for
one-sided and intersection `DtACI` (both unclipped and `[0, 1]`-clipped variants) together with
conditional-coverage bridges connecting `dtaciPinnedBeta` quantiles to conditional conformal-set
coverage from `arXiv:2606.18199` (2026-06-16).

## Main declarations

- **Online conformal sets, clipping invariance & one-sided conditional-coverage bridges**:
  `Papers.«arxiv-2606.18199».onlineConformalSet`,
  `Papers.«arxiv-2606.18199».onlineConformalSet_conformalQuantileFun`,
  `Papers.«arxiv-2606.18199».onlineConformalSet_clipUnitLevel_eq`,
  `Papers.«arxiv-2606.18199».splitConformalSet_clipUnitLevel_eq`,
  `Papers.«arxiv-2606.18199».condExp_mem_onlineConformalSet_ae_eq`,
  `Papers.«arxiv-2606.18199».condExp_mem_onlineConformalSet_eq_iff`,
  `Papers.«arxiv-2606.18199».condExp_mem_splitConformalSet_ae_eq`,
  `Papers.«arxiv-2606.18199».condExp_mem_splitConformalSet_eq_iff`.
- **One-sided short-term MSE bounds**:
  `Papers.«arxiv-2606.18199».dtaciShortTermBound`,
  `Papers.«arxiv-2606.18199».dtaci_onesided_mse_bound_unclipped`,
  `Papers.«arxiv-2606.18199».dtaci_onesided_mse_bound_clipped`,
  `Papers.«arxiv-2606.18199».dtaci_onesided_mse_bound_clipped_onlineConformalSet`.
- **Two-sided total-level short-term MSE bounds**:
  `Papers.«arxiv-2606.18199».dtaci_total_mse_bound_unclipped`,
  `Papers.«arxiv-2606.18199».dtaci_total_mse_bound_clipped`.

## Source correspondence

From `main.tex` (Section 4.2 and Appendix C,
`arXiv:2606.18199` (2026-06-16)):

- `\label{prop:dtaci_onesided_regret}` / `\label{_prop:dtaci_onesided_regret}` Part (2)
  (`\label{eq:onesided_mse_from_regret}` / `\label{_eq:onesided_mse_from_regret}`):
  `Papers.«arxiv-2606.18199».condExp_mem_onlineConformalSet_eq_iff`,
  `Papers.«arxiv-2606.18199».condExp_mem_splitConformalSet_eq_iff`,
  `Papers.«arxiv-2606.18199».dtaci_onesided_mse_bound_unclipped`,
  `Papers.«arxiv-2606.18199».dtaci_onesided_mse_bound_clipped`,
  `Papers.«arxiv-2606.18199».dtaci_onesided_mse_bound_clipped_onlineConformalSet`.
- `\label{thr:pinball_to_alpha_total_improved}` / `\label{_thr:pinball_to_alpha_total_improved}`
  (`\label{eq:short_term_total_like6_improved}` / `\label{_eq:short_term_total_like6_improved}`):
  `Papers.«arxiv-2606.18199».dtaci_total_mse_bound_unclipped`,
  `Papers.«arxiv-2606.18199».dtaci_total_mse_bound_clipped`
  (see `Papers/arxiv-2606.18199/LocalCoverage.lean` for `dtaciJointCondCov`, intersection
  conditional-coverage bridges, Lipschitz local coverage bounds, and joint non-vacuity witnesses).

-/

public section

namespace Papers.arxiv_2606_18199

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Online conformal sets, clipping invariance, and conditional-coverage bridges -/

/-- Online conformal prediction set `{y | (s y : EReal) ≤ Q (1 - α)}` at miscoverage level `α`,
associated with threshold function `Q : ℝ → EReal` and score function `s : 𝒴 → ℝ`. When `Q` is
`conformalQuantileFun` of a calibration sample, this reduces to `splitConformalSet`. -/
@[expose]
def onlineConformalSet {𝒴 : Type*} (Q : ℝ → EReal) (s : 𝒴 → ℝ) (α : ℝ) : Set 𝒴 :=
  {y | (s y : EReal) ≤ Q (1 - α)}

/-- Definitional unfolding of `Papers.«arxiv-2606.18199».onlineConformalSet`. -/
theorem onlineConformalSet_def {𝒴 : Type*} (Q : ℝ → EReal) (s : 𝒴 → ℝ) (α : ℝ) :
    onlineConformalSet Q s α = {y | (s y : EReal) ≤ Q (1 - α)} := rfl

/-- Membership characterization for `Papers.«arxiv-2606.18199».onlineConformalSet`. -/
@[simp, grind =]
theorem mem_onlineConformalSet_iff {𝒴 : Type*} (Q : ℝ → EReal) (s : 𝒴 → ℝ) (α : ℝ) (y : 𝒴) :
    y ∈ onlineConformalSet Q s α ↔ (s y : EReal) ≤ Q (1 - α) := Iff.rfl

/-- Specializing `onlineConformalSet` to `conformalQuantileFun` recovers `splitConformalSet`. -/
theorem onlineConformalSet_conformalQuantileFun {𝒳 𝒴 : Type*} (score : 𝒳 → 𝒴 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) (α : ℝ) :
    onlineConformalSet (conformalQuantileFun fun i ↦ score (cal i).1 (cal i).2) (score x) α =
      splitConformalSet score cal x α := by
  ext y; simp [onlineConformalSet_def, splitConformalSet_def, conformalQuantileFun_apply]

/-- When `Q` sends nonpositive inputs to `⊥` and inputs `≥ 1` to `⊤`, clipping the miscoverage
level `α` to `[0, 1]` via `clipUnitLevel` leaves `onlineConformalSet Q s α` unchanged. -/
theorem onlineConformalSet_clipUnitLevel_eq {𝒴 : Type*} {Q : ℝ → EReal}
    (hQ_bot : ∀ x ≤ 0, Q x = ⊥) (hQ_top : ∀ x ≥ 1, Q x = ⊤) (s : 𝒴 → ℝ) (α : ℝ) :
    onlineConformalSet Q s (clipUnitLevel α) = onlineConformalSet Q s α := by
  ext y; simp only [mem_onlineConformalSet_iff]
  rcases le_or_gt α 0 with hle | hgt
  · have hc : clipUnitLevel α = 0 := by
      rw [clipUnitLevel_apply, max_eq_right hle, min_eq_left zero_le_one]
    rw [hc, sub_zero, hQ_top 1 le_rfl, hQ_top (1 - α) (by linarith)]
  · rcases le_or_gt 1 α with h1 | h1
    · have hc : clipUnitLevel α = 1 := by
        rw [clipUnitLevel_apply, max_eq_left (zero_le_one.trans h1), min_eq_right h1]
      rw [hc, sub_self, hQ_bot 0 le_rfl, hQ_bot (1 - α) (by linarith)]
    · rw [clipUnitLevel_eq_self ⟨hgt.le, h1.le⟩]

/-- Clipping the miscoverage level `α` to `[0, 1]` via `clipUnitLevel` leaves `splitConformalSet`
identically unchanged. -/
theorem splitConformalSet_clipUnitLevel_eq {𝒳 𝒴 : Type*} (score : 𝒳 → 𝒴 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) (α : ℝ) :
    splitConformalSet score cal x (clipUnitLevel α) = splitConformalSet score cal x α := by
  ext y
  rw [mem_splitConformalSet_iff, mem_splitConformalSet_iff, conformalQuantile_clipUnitLevel_eq]

/-- Away from the boundary point `τ = dtaciPinnedBeta Q y`, score inclusion
`(y : EReal) ≤ Q (1 - τ)` is equivalent to `τ ≤ dtaciPinnedBeta Q y`. -/
theorem le_quantile_iff_le_dtaciPinnedBeta_of_ne {Q : ℝ → EReal} (hQ_mono : Monotone Q)
    (hQ_bot : ∀ x < 0, Q x = ⊥) (hQ_top : ∀ x > 1, Q x = ⊤) {y τ : ℝ}
    (hne : dtaciPinnedBeta Q y ≠ τ) :
    ((y : EReal) ≤ Q (1 - τ) ↔ τ ≤ dtaciPinnedBeta Q y) := by
  rcases lt_or_gt_of_ne hne.symm with hlt | hgt
  · have h0 := aciErr_eq_zero_of_lt_dtaciPinnedBeta hQ_mono hQ_top hlt
    rw [aciErr_apply] at h0
    have hle : (y : EReal) ≤ Q (1 - τ) := by
      by_contra hnot; simp [hnot] at h0
    exact ⟨fun _ ↦ hlt.le, fun _ ↦ hle⟩
  · have h1 := aciErr_eq_one_of_dtaciPinnedBeta_lt hQ_bot hgt
    rw [aciErr_apply] at h1
    have hnot : ¬ (y : EReal) ≤ Q (1 - τ) := fun hle ↦ by simp [hle] at h1
    exact ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h (not_le_of_gt hgt)⟩

/-- Conditional `NullSingletonClass` implies vanishing conditional mass at any random singleton
`{f ω}`. -/
theorem condDistrib_singleton_zero_of_nullSingletonClass {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsFiniteMeasure P] {β : Ω → ℝ} (f : Ω → ℝ) (t : ℕ)
    (h_null : ∀ᵐ ω ∂P, NullSingletonClass (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) β id P _ ω)) :
    ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) β id P _ ω) {f ω} = 0 := by
  filter_upwards [h_null] with ω hω
  exact @measure_singleton ℝ _ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) β id P _ ω) hω (f ω)

/-- Conditional absolute continuity with respect to Lebesgue `volume` implies vanishing conditional
mass at any random singleton `{f ω}`. -/
theorem condDistrib_singleton_zero_of_absolutelyContinuous {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsFiniteMeasure P] {β : Ω → ℝ} (f : Ω → ℝ) (t : ℕ)
    (h_ac : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) β id P _ ω) ≪ volume) :
    ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) β id P _ ω) {f ω} = 0 := by
  filter_upwards [h_ac] with ω hω
  exact hω Real.volume_singleton

private lemma stronglyMeasurable_diag_indicator {Ω : Type*} [m : MeasurableSpace Ω]
    {f : Ω → ℝ} (hf : Measurable f) :
    StronglyMeasurable (Set.indicator {q : Ω × ℝ | q.2 = f q.1} (1 : Ω × ℝ → ℝ)) :=
  stronglyMeasurable_one.indicator (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))

private lemma stronglyMeasurable_Ici_indicator {Ω : Type*} [m : MeasurableSpace Ω]
    {f : Ω → ℝ} (hf : Measurable f) :
    StronglyMeasurable (Set.indicator {q : Ω × ℝ | f q.1 ≤ q.2} (1 : Ω × ℝ → ℝ)) :=
  stronglyMeasurable_one.indicator (measurableSet_le (hf.comp measurable_fst) measurable_snd)

/-- If the regular conditional distribution of `β` given `ℱ t` assigns zero mass to `{f ω}`
almost everywhere for an `ℱ t`-measurable `f`, then `β ω ≠ f ω` almost everywhere. -/
theorem ae_ne_of_condDistrib_singleton_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P] {β f : Ω → ℝ} (t : ℕ)
    (hβ : Measurable β) (hf : Measurable[ℱ t] f)
    (h_atom : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) β id P _ ω) {f ω} = 0) :
    ∀ᵐ ω ∂P, β ω ≠ f ω := by
  let g : Ω × ℝ → ℝ := Set.indicator {q : Ω × ℝ | q.2 = f q.1} 1
  have hg_sm : @StronglyMeasurable (Ω × ℝ) ℝ inferInstance ((ℱ t).prod inferInstance) g :=
    @stronglyMeasurable_diag_indicator Ω (ℱ t) f hf
  have hS : MeasurableSet {ω : Ω | β ω = f ω} := measurableSet_eq_fun hβ (hf.mono (ℱ.le t) le_rfl)
  have hg_eq : (fun ω ↦ g (id ω, β ω)) = {ω : Ω | β ω = f ω}.indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h : β ω = f ω <;> simp [g, h]
  have hg_int : Integrable (fun ω ↦ g (id ω, β ω)) P := by
    rw [hg_eq]; exact integrable_const (1 : ℝ) |>.indicator hS
  have hce := @condExp_prod_ae_eq_integral_condDistrib Ω Ω ℝ ℝ _ _ _ _ m₀ P _ id β (ℱ t) g _ _
    (measurable_id'' (ℱ.le t)) hβ.aemeasurable hg_sm hg_int
  rw [MeasurableSpace.comap_id] at hce
  have hce0 : P[fun ω ↦ g (id ω, β ω) | ℱ t] =ᵐ[P] 0 := by
    filter_upwards [hce, h_atom] with ω hω h0
    rw [hω]; dsimp only [id_eq, Pi.zero_apply]
    have hsec : (fun b : ℝ ↦ g (ω, b)) = ({f ω} : Set ℝ).indicator (1 : ℝ → ℝ) := by
      ext b; by_cases hb : b = f ω <;> simp [g, hb]
    rw [hsec, integral_indicator_one (measurableSet_singleton (f ω)), Measure.real, h0,
      ENNReal.toReal_zero]
  have hint0 : P.real {ω : Ω | β ω = f ω} = 0 := by
    rw [← integral_indicator_one hS, ← hg_eq, ← integral_condExp (ℱ.le t),
      integral_congr_ae hce0]
    simp only [Pi.zero_apply, integral_zero]
  have h0_meas : P {ω : Ω | β ω = f ω} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P _)).mp hint0
  rw [ae_iff]; convert h0_meas using 2; simp

/-- Score-level one-sided conditional-coverage bridge: under conditional atomlessness at `f`, the
conditional probability of `{ω' | (s_t ω' : EReal) ≤ Q ω' (1 - f ω')}` given `ℱ t` equals
`1 - (condDistrib β id P ω).real (Iio (f ω))` almost everywhere. -/
theorem condExp_le_quantile_ae_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ → EReal} {s_t f : Ω → ℝ} (t : ℕ)
    (hQ_mono : ∀ ω, Monotone (Q ω)) (hQ_bot : ∀ ω, ∀ x < 0, Q ω x = ⊥)
    (hQ_top : ∀ ω, ∀ x > 1, Q ω x = ⊤)
    (hβ_meas : Measurable (fun ω ↦ dtaciPinnedBeta (Q ω) (s_t ω)))
    (hf : Measurable[ℱ t] f)
    (h_atom : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (Q ω') (s_t ω')) id P _ ω) {f ω} = 0) :
    P⟦{ω' | (s_t ω' : EReal) ≤ Q ω' (1 - f ω')} | ℱ t⟧ =ᵐ[P]
      fun ω ↦ 1 - (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (Q ω') (s_t ω')) id P _ ω).real (Iio (f ω)) := by
  let β : Ω → ℝ := fun ω ↦ dtaciPinnedBeta (Q ω) (s_t ω)
  have hne := ae_ne_of_condDistrib_singleton_zero ℱ t hβ_meas hf h_atom
  have hind_ae : ({ω' | (s_t ω' : EReal) ≤ Q ω' (1 - f ω')}.indicator (1 : Ω → ℝ)) =ᵐ[P]
      ({ω' | f ω' ≤ β ω'}.indicator (1 : Ω → ℝ)) := by
    filter_upwards [hne] with ω' hω'
    have hiff := le_quantile_iff_le_dtaciPinnedBeta_of_ne (hQ_mono ω') (hQ_bot ω') (hQ_top ω') hω'
    by_cases h : f ω' ≤ β ω'
    · have h1 : (s_t ω' : EReal) ≤ Q ω' (1 - f ω') := hiff.mpr h
      simp [h, h1]
    · have h1 : ¬ (s_t ω' : EReal) ≤ Q ω' (1 - f ω') := fun hc ↦ h (hiff.mp hc)
      simp [h, h1]
  let g : Ω × ℝ → ℝ := Set.indicator {q : Ω × ℝ | f q.1 ≤ q.2} 1
  have hg_sm : @StronglyMeasurable (Ω × ℝ) ℝ inferInstance ((ℱ t).prod inferInstance) g :=
    @stronglyMeasurable_Ici_indicator Ω (ℱ t) f hf
  have hS : MeasurableSet {ω' : Ω | f ω' ≤ β ω'} :=
    measurableSet_le (hf.mono (ℱ.le t) le_rfl) hβ_meas
  have hg_eq : (fun ω' ↦ g (id ω', β ω')) = {ω' : Ω | f ω' ≤ β ω'}.indicator (1 : Ω → ℝ) := by
    ext ω'; by_cases h : f ω' ≤ β ω' <;> simp [g, h]
  have hg_int : Integrable (fun ω' ↦ g (id ω', β ω')) P := by
    rw [hg_eq]; exact (integrable_const (1 : ℝ)).indicator hS
  have hce := @condExp_prod_ae_eq_integral_condDistrib Ω Ω ℝ ℝ _ _ _ _ m₀ P _ id β (ℱ t) g _ _
    (measurable_id'' (ℱ.le t)) hβ_meas.aemeasurable hg_sm hg_int
  rw [MeasurableSpace.comap_id, hg_eq] at hce
  refine (condExp_congr_ae hind_ae).trans ?_
  filter_upwards [hce] with ω hω
  rw [hω]; dsimp only [id_eq]
  let μω : Measure ℝ := @condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) β id P _ ω
  have : IsProbabilityMeasure μω :=
    IsMarkovKernel.isProbabilityMeasure (κ := @condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) β id P _) ω
  have hsec : (fun b : ℝ ↦ g (ω, b)) = (Ici (f ω)).indicator (1 : ℝ → ℝ) := by
    ext b; by_cases hb : f ω ≤ b <;> simp [g, hb]
  rw [hsec, integral_indicator_one measurableSet_Ici, ← compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio]

/-- Conditional coverage of `onlineConformalSet` given `ℱ t` equals
`1 - (condDistrib β id P ω).real (Iio (f ω))` almost everywhere under conditional atomlessness. -/
theorem condExp_mem_onlineConformalSet_ae_eq {Ω 𝒴 : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ → EReal} {s_score : Ω → 𝒴 → ℝ} {Y : Ω → 𝒴} {f : Ω → ℝ} (t : ℕ)
    (hQ_mono : ∀ ω, Monotone (Q ω)) (hQ_bot : ∀ ω, ∀ x < 0, Q ω x = ⊥)
    (hQ_top : ∀ ω, ∀ x > 1, Q ω x = ⊤)
    (hβ_meas : Measurable (fun ω ↦ dtaciPinnedBeta (Q ω) (s_score ω (Y ω))))
    (hf : Measurable[ℱ t] f)
    (h_atom : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (Q ω') (s_score ω' (Y ω'))) id P _ ω) {f ω} = 0) :
    P⟦{ω' | Y ω' ∈ onlineConformalSet (Q ω') (s_score ω') (f ω')} | ℱ t⟧ =ᵐ[P]
      fun ω ↦ 1 - (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (Q ω') (s_score ω' (Y ω'))) id P _ ω).real (Iio (f ω)) :=
  condExp_le_quantile_ae_eq ℱ t hQ_mono hQ_bot hQ_top hβ_meas hf h_atom

/-- Equivalence between the conditional coverage equation
`P(Y ∈ onlineConformalSet (Q ω') (s_score ω') (f ω') | ℱ t) = 1 - α` and the `dtaciPinnedBeta`
quantile condition `(condDistrib β id P ω).real (Iio (f ω)) = α`. -/
theorem condExp_mem_onlineConformalSet_eq_iff {Ω 𝒴 : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ → EReal} {s_score : Ω → 𝒴 → ℝ} {Y : Ω → 𝒴} {f : Ω → ℝ} (t : ℕ) (α : ℝ)
    (hQ_mono : ∀ ω, Monotone (Q ω)) (hQ_bot : ∀ ω, ∀ x < 0, Q ω x = ⊥)
    (hQ_top : ∀ ω, ∀ x > 1, Q ω x = ⊤)
    (hβ_meas : Measurable (fun ω ↦ dtaciPinnedBeta (Q ω) (s_score ω (Y ω))))
    (hf : Measurable[ℱ t] f)
    (h_atom : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (Q ω') (s_score ω' (Y ω'))) id P _ ω) {f ω} = 0) :
    (P⟦{ω' | Y ω' ∈ onlineConformalSet (Q ω') (s_score ω') (f ω')} | ℱ t⟧ =ᵐ[P]
        fun _ ↦ 1 - α) ↔
      (∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (Q ω') (s_score ω' (Y ω'))) id P _ ω).real (Iio (f ω)) = α) := by
  have hbr := condExp_mem_onlineConformalSet_ae_eq ℱ t hQ_mono hQ_bot hQ_top hβ_meas hf h_atom
  refine ⟨fun h ↦ ?_, fun h ↦ hbr.trans ?_⟩
  · filter_upwards [hbr.symm.trans h] with ω hω; linarith
  · filter_upwards [h] with ω hω; rw [hω]

/-- Conditional coverage of `splitConformalSet` given `ℱ t` equals
`1 - (condDistrib β id P ω).real (Iio (f ω))` almost everywhere under conditional atomlessness of
the associated `dtaciPinnedBeta`. -/
theorem condExp_mem_splitConformalSet_ae_eq {Ω 𝒳 𝒴 : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    (score : 𝒳 → 𝒴 → ℝ) {n : ℕ} (cal : Ω → Fin n → 𝒳 × 𝒴) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    {f : Ω → ℝ} (t : ℕ)
    (hβ_meas : Measurable (fun ω ↦ dtaciPinnedBeta
      (conformalQuantileFun fun i ↦ score (cal ω i).1 (cal ω i).2) (score (X ω) (Y ω))))
    (hf : Measurable[ℱ t] f)
    (h_atom : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta
      (conformalQuantileFun fun i ↦ score (cal ω' i).1 (cal ω' i).2) (score (X ω') (Y ω')))
      id P _ ω) {f ω} = 0) :
    P⟦{ω' | Y ω' ∈ splitConformalSet score (cal ω') (X ω') (f ω')} | ℱ t⟧ =ᵐ[P]
      fun ω ↦ 1 - (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta
        (conformalQuantileFun fun i ↦ score (cal ω' i).1 (cal ω' i).2) (score (X ω') (Y ω')))
        id P _ ω).real (Iio (f ω)) := by
  simp_rw [← onlineConformalSet_conformalQuantileFun]
  exact condExp_mem_onlineConformalSet_ae_eq ℱ t
    (fun ω ↦ monotone_conformalQuantileFun _)
    (fun ω _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun ω _ hx ↦ conformalQuantileFun_of_one_lt _ hx) hβ_meas hf h_atom

/-- Equivalence between Proposition 4(2)'s conditional `splitConformalSet` coverage condition
`P(Y ∈ splitConformalSet score (cal ω') (X ω') (f ω') | ℱ t) = 1 - α` and the `dtaciPinnedBeta`
quantile condition `(condDistrib β id P ω).real (Iio (f ω)) = α`. -/
theorem condExp_mem_splitConformalSet_eq_iff {Ω 𝒳 𝒴 : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    (score : 𝒳 → 𝒴 → ℝ) {n : ℕ} (cal : Ω → Fin n → 𝒳 × 𝒴) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    {f : Ω → ℝ} (t : ℕ) (α : ℝ)
    (hβ_meas : Measurable (fun ω ↦ dtaciPinnedBeta
      (conformalQuantileFun fun i ↦ score (cal ω i).1 (cal ω i).2) (score (X ω) (Y ω))))
    (hf : Measurable[ℱ t] f)
    (h_atom : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta
      (conformalQuantileFun fun i ↦ score (cal ω' i).1 (cal ω' i).2) (score (X ω') (Y ω')))
      id P _ ω) {f ω} = 0) :
    (P⟦{ω' | Y ω' ∈ splitConformalSet score (cal ω') (X ω') (f ω')} | ℱ t⟧ =ᵐ[P]
        fun _ ↦ 1 - α) ↔
      (∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta
        (conformalQuantileFun fun i ↦ score (cal ω' i).1 (cal ω' i).2) (score (X ω') (Y ω')))
        id P _ ω).real (Iio (f ω)) = α) := by
  simp_rw [← onlineConformalSet_conformalQuantileFun]
  exact condExp_mem_onlineConformalSet_eq_iff ℱ t α
    (fun ω ↦ monotone_conformalQuantileFun _)
    (fun ω _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun ω _ hx ↦ conformalQuantileFun_of_one_lt _ hx) hβ_meas hf h_atom

/-! ### 2. Stochastic-process one-sided and two-sided DtACI MSE bounds -/

private lemma dtaci_grid_choose' {k : ℕ} [NeZero k] (γ : Fin k → ℝ) (hγ_pos : ∀ j, 0 < γ j)
    (hγ_rat : ∀ (j : ℕ) (hj : j + 1 < k), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2)
    {target : ℝ} (h_bot : γ 0 ≤ target)
    (h_top : target ≤ γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) :
    ∃ jStar : Fin k, target ≤ γ jStar ∧ γ jStar ≤ 2 * target := by
  by_cases hex : ∃ j : Fin k, γ j = target
  · obtain ⟨j, hj⟩ := hex; exact ⟨j, hj.symm.le, by linarith [hγ_pos j]⟩
  · have hkl : target < γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ :=
      lt_of_le_of_ne h_top (fun h ↦ hex ⟨_, h.symm⟩)
    let A := Finset.univ.filter (fun j : Fin k ↦ γ j ≤ target)
    have hAn : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h_bot⟩⟩
    let j₀ := A.max' hAn
    have hj₀ : γ j₀ ≤ target := (Finset.mem_filter.mp (Finset.max'_mem A hAn)).2
    have hlt : j₀.val + 1 < k := by
      by_contra hge
      have hlast : j₀ = ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ :=
        Fin.ext (by have := j₀.isLt; dsimp; omega)
      rw [hlast] at hj₀; linarith
    let jStar : Fin k := ⟨j₀.val + 1, hlt⟩
    have hjgt : target < γ jStar := by
      by_contra hle
      have hm := Finset.le_max' A jStar
        (Finset.mem_filter.mpr ⟨Finset.mem_univ jStar, not_lt.mp hle⟩)
      change jStar.val ≤ j₀.val at hm; dsimp [jStar] at hm; omega
    have hrat := hγ_rat j₀.val hlt; rw [Fin.eta j₀ _] at hrat
    exact ⟨jStar, hjgt.le, ((div_le_iff₀ (hγ_pos j₀)).mp hrat).trans (by linarith)⟩

private lemma len_mul_neg_log_one_sub_half_div_le' {len : ℝ} (hlen : 1 ≤ len) :
    len * (-Real.log (1 - 1 / (2 * len))) ≤ 1 := by
  have hp : 0 < len := lt_of_lt_of_le zero_lt_one hlen
  have hs : 0 < 1 - 1 / (2 * len) := sub_pos.mpr (by rw [div_lt_one (by positivity)]; linarith)
  have h21 : 2 * len - 1 ≠ 0 := by linarith
  have hl : -Real.log (1 - 1 / (2 * len)) ≤ (1 / (2 * len)) / (1 - 1 / (2 * len)) := by
    rw [← Real.log_inv]; refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hs)).trans_eq ?_
    field_simp [hs.ne', hp.ne', h21]; ring
  have hi : (1 / (2 * len)) / (1 - 1 / (2 * len)) ≤ 1 / len := by
    rw [div_le_div_iff₀ hs hp]
    have h1 : (1 / (2 * len)) * len = 1 / 2 := by field_simp [hp.ne']
    have h2 : 1 / (2 * len) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  exact (mul_le_mul_of_nonneg_left (hl.trans hi) hp.le).trans_eq (mul_one_div_cancel hp.ne')

private lemma sigma_mem_Icc_of_lt {r s : ℕ} (hrs : r < s) {σ : ℕ → ℝ}
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ))) : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
  have hl : (1 : ℝ) ≤ ((s - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hrs
  rw [hσ t]; exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

private lemma dtaci_onesided_expectedRegret_integral_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} [NeZero k]
    {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η₀ : ℝ} {σ : ℕ → ℝ}
    {Q : ℕ → Ω → ℝ → EReal} {s_seq αStar : ℕ → Ω → ℝ} {r s : ℕ} (hrs : r < s)
    (hα : α ∈ Icc (0 : ℝ) 1) (hw₀ : ∀ j, 0 < w₀ j) (hw₀_eq : r = 0 → ∀ i j, w₀ i = w₀ j)
    (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hγ_pos : ∀ j, 0 < γ j)
    (hγ_ratio : ∀ (j : ℕ) (hj : j + 1 < k), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2)
    (hγ_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩)
    (hγ_bot : γ 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStar t ω - αStar (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη₀ : η₀ = Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ η₀) σ
        (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t ∂P))
    (hQ_mono : ∀ t ω, Monotone (Q t ω)) (hQ_bot : ∀ t ω, ∀ x < 0, Q t ω x = ⊥)
    (hQ_top : ∀ t ω, ∀ x > 1, Q t ω x = ⊤)
    (hβ_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (Q t ω) (s_seq t ω)))
    (hα_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j))
    (hαStar_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStar t))
    (hαStar_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStar t ω ∈ Icc (0 : ℝ) 1) :
    ((s - r : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ico r s, ∫ ω,
        (dtaciExpectedLoss α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t -
          pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω)) (αStar t ω)) ∂P ≤
      2 * Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) / ((s - r : ℕ) : ℝ)) *
          Real.sqrt (((s - r : ℕ) : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.Ico r s,
            dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω)
              (fun n ↦ s_seq n ω) t ∂P) +
        4 * (1 + Finset.univ.sup' Finset.univ_nonempty γ) ^ 2 *
          Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
            ∫ ω, |αStar t ω - αStar (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)) := by
  let len : ℝ := ((s - r : ℕ) : ℝ)
  let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
  change len⁻¹ * _ ≤ _
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (NeZero.pos k)
  have hl1 : (1 : ℝ) ≤ len := by
    change (1 : ℝ) ≤ ((s - r : ℕ) : ℝ); exact_mod_cast Nat.sub_pos_of_lt hrs
  have hlp : 0 < len := lt_of_lt_of_le zero_lt_one hl1
  have hσ_all : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    rw [hσ t]; exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hγmax_pos : 0 < γ_max :=
    (Finset.lt_sup'_iff Finset.univ_nonempty).mpr ⟨0, Finset.mem_univ _, hγ_pos 0⟩
  let η : ℕ → ℝ := fun _ ↦ η₀
  let S_fun : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Ico r s,
    dtaciExpectedLossSq α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t
  have hS_meas : Measurable S_fun := Finset.measurable_sum _ fun t _ ↦
    (dtaciExpectedLossSq_measurable ℱ hβ_meas hα_meas t).mono (ℱ.le (t + 1)) le_rfl
  have hS_nn : ∀ ω, 0 ≤ S_fun ω := fun ω ↦ Finset.sum_nonneg fun t _ ↦
    (dtaciExpectedLossSq_bound hα (fun j ↦ (hγ_pos j).le) hα₀ hw₀ hσ_all
      (fun t ↦ hQ_bot t ω) (fun t ↦ hQ_top t ω) t).1
  have hS_int : Integrable S_fun P := Integrable.of_bound hS_meas.aestronglyMeasurable
    (len * (1 + γ_max) ^ 2) (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn ω)]
      exact (Finset.sum_le_sum fun t _ ↦ (dtaciExpectedLossSq_bound hα (fun j ↦ (hγ_pos j).le)
        hα₀ hw₀ hσ_all (fun t ↦ hQ_bot t ω) (fun t ↦ hQ_top t ω) t).2).trans_eq
        (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]))
  have h_diff_int : ∀ t ∈ Finset.Ico r s, Integrable (fun ω ↦
      dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t -
        pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω)) (αStar t ω)) P := fun t ht ↦ by
    have hm1 : Measurable (fun ω ↦
        dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t) :=
      (dtaciExpectedLoss_measurable ℱ hβ_meas hα_meas t).mono (ℱ.le (t + 1)) le_rfl
    have hm2 : Measurable (fun ω ↦
        pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω)) (αStar t ω)) :=
      measurable_pinballLoss_comp α ((hβ_meas t).mono (ℱ.le (t + 1)) le_rfl)
        ((hαStar_meas t ht).mono (ℱ.le t) le_rfl)
    refine Integrable.of_bound (hm1.sub hm2).aestronglyMeasurable (2 + γ_max)
      (ae_of_all P fun ω ↦ ?_)
    have hEL := dtaciExpectedLoss_bound (η := η) (s_seq := fun n ↦ s_seq n ω) hα
      (fun j ↦ (hγ_pos j).le) hα₀ hw₀ hσ_all (fun u ↦ hQ_bot u ω) (fun u ↦ hQ_top u ω) t
    have hpS := pinballLoss_mem_bound hα (dtaciPinnedBeta_mem_Icc (Q t ω) (s_seq t ω))
      (τ := αStar t ω) (B := 0) (by simpa using hαStar_mem t ht ω)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hEL.1, hpS.2], by linarith [hEL.2, hpS.1]⟩
  let C : ℝ := Real.log ((k : ℝ) * len) + 2
  have hC : 0 < C := by linarith [Real.log_nonneg (one_le_mul_of_one_le_of_one_le hk1 hl1)]
  rcases (integral_nonneg_of_ae (ae_of_all P hS_nn)).eq_or_lt with hS0 | hSp
  · have hae0 : S_fun =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P hS_nn) hS_int).mp hS0.symm
    have h_ae_le : ∀ᵐ ω ∂P, ∑ t ∈ Finset.Ico r s,
        (dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t -
          pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω)) (αStar t ω)) ≤ 0 := by
      filter_upwards [hae0] with ω hω
      have hzero : ∑ t ∈ Finset.Ico r s,
          dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦
          (dtaciExpectedLossSq_bound hα (fun j ↦ (hγ_pos j).le) hα₀ hw₀ hσ_all
            (fun t ↦ hQ_bot t ω) (fun t ↦ hQ_top t ω) t').1).mp hω t ht
        rw [dtaciExpectedLossSq_apply] at ht0; rw [dtaciExpectedLoss_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ mul_nonneg
          (dtaciProb_nonneg hw₀ hσ_all t j') (sq_nonneg _)).mp ht0 j (Finset.mem_univ j)) with
          hp0 | hq0
        · exact absurd hp0 (dtaciProb_pos hw₀ hσ_all t j).ne'
        · rw [sq_eq_zero_iff.mp hq0, mul_zero]
      rw [Finset.sum_sub_distrib, hzero, zero_sub, neg_nonpos]
      exact Finset.sum_nonneg fun _ _ ↦ pinballLoss_nonneg hα _ _
    have h_int_le : len⁻¹ * ∑ t ∈ Finset.Ico r s, ∫ ω,
        (dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t -
          pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω)) (αStar t ω)) ∂P ≤ 0 := by
      rw [← integral_finsetSum _ fun t ht ↦ h_diff_int t ht]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hlp.le) (integral_nonpos_of_ae h_ae_le)
    exact h_int_le.trans (by positivity)
  · have hη₀_pos : 0 < η₀ := by rw [hη₀]; exact Real.sqrt_pos.mpr (div_pos hC hSp)
    have hσ₀ : (1 / (2 * len)) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
    have h_init : (0 < r ∧ 1 / (2 * len) ≤ σ (r - 1)) ∨ (r = 0 ∧ ∀ i j, w₀ i = w₀ j) := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact Or.inr ⟨rfl, hw₀_eq rfl⟩
      · exact Or.inl ⟨hr, le_of_eq (hσ (r - 1)).symm⟩
    let V_fun : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Ico (r + 1) s, |αStar t ω - αStar (t - 1) ω|
    have hV_nn : ∀ ω, 0 ≤ V_fun ω := fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hV_le : ∀ ω, V_fun ω ≤ len := fun ω ↦ calc
      V_fun ω ≤ ∑ _t ∈ Finset.Ico (r + 1) s, (1 : ℝ) := Finset.sum_le_sum fun t ht ↦ by
        have hm := Finset.mem_Ico.mp ht
        have h1 := hαStar_mem t (Finset.mem_Ico.mpr ⟨by omega, hm.2⟩) ω
        have h2 := hαStar_mem (t - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) ω
        exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      _ = ((s - (r + 1) : ℕ) : ℝ) := by simp [Nat.card_Ico]
      _ ≤ len := Nat.cast_le.mpr (by omega)
    have h_abs_int : ∀ t ∈ Finset.Ico (r + 1) s,
        Integrable (fun ω ↦ |αStar t ω - αStar (t - 1) ω|) P := fun t ht ↦ by
      have hm := Finset.mem_Ico.mp ht
      exact Integrable.of_bound (continuous_abs.measurable.comp
        (((hαStar_meas t (Finset.mem_Ico.mpr ⟨by omega, hm.2⟩)).mono (ℱ.le t) le_rfl).sub
          ((hαStar_meas (t - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).mono
            (ℱ.le (t - 1)) le_rfl))).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
        have h1 := hαStar_mem t (Finset.mem_Ico.mpr ⟨by omega, hm.2⟩) ω
        have h2 := hαStar_mem (t - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) ω
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
    let V_exp : ℝ := ∑ t ∈ Finset.Ico (r + 1) s, ∫ ω, |αStar t ω - αStar (t - 1) ω| ∂P
    have hV_int_eq : ∫ ω, V_fun ω ∂P = V_exp := integral_finsetSum _ h_abs_int
    have hV_int : Integrable V_fun P := integrable_finsetSum _ h_abs_int
    have hVexp_nn : 0 ≤ V_exp := hV_int_eq ▸ integral_nonneg hV_nn
    have hVexp_le : V_exp ≤ len := by
      rw [← hV_int_eq]
      exact (integral_mono hV_int (integrable_const len) hV_le).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    let t0 : ℝ := Real.sqrt ((V_exp + 1) / len)
    have ht0 : 0 < t0 := Real.sqrt_pos.mpr (by positivity)
    have htop : t0 ≤ γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ := by
      refine (Real.sqrt_le_sqrt ?_).trans hγ_top
      rw [add_div]; exact add_le_add (div_le_one_of_le₀ hVexp_le hlp.le) le_rfl
    obtain ⟨jStar, hj_lo, hj_hi⟩ := dtaci_grid_choose' γ hγ_pos hγ_ratio hγ_bot htop
    have h_path : ∀ ω, len⁻¹ * ∑ t ∈ Finset.Ico r s,
        (dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t -
          pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω)) (αStar t ω)) ≤
        C / (len * η₀) + (η₀ / (2 * len)) * S_fun ω +
          ((1 + γ_max) ^ 2 / (len * γ jStar)) * (V_fun ω + 1) + γ jStar / 2 := fun ω ↦ by
      have hfs := dtaci_fixedShare_regret_le (α := α) (γ := γ) (α₀ := α₀) (w₀ := w₀)
        (Q := fun n ↦ Q n ω) (s_seq := fun n ↦ s_seq n ω) hrs hα hw₀ hσ_all hη₀_pos hσ₀
        (fun _ _ ↦ rfl) (fun t _ ↦ hσ t) jStar
      have hp_r := dtaciProb_ge_inv_two_mul (α := α) (γ := γ) (α₀ := α₀) (η := η)
        (Q := fun n ↦ Q n ω) (s_seq := fun n ↦ s_seq n ω) hrs hw₀ hσ_all h_init jStar
      have hlbd : -Real.log (dtaciProb α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) r jStar) +
          len * (-Real.log (1 - 1 / (2 * len))) ≤ C := by
        have h1 : -Real.log (dtaciProb α γ α₀ w₀ η σ (fun n ↦ Q n ω)
              (fun n ↦ s_seq n ω) r jStar) ≤ Real.log ((k : ℝ) * len) + Real.log 2 :=
          (neg_le_neg (Real.log_le_log (by positivity) hp_r)).trans_eq (by
            rw [one_div, Real.log_inv, neg_neg, show 2 * (k : ℝ) * len = ((k : ℝ) * len) * 2 by
              ring, Real.log_mul (by positivity) (by norm_num)])
        linarith [Real.log_le_sub_one_of_pos two_pos, len_mul_neg_log_one_sub_half_div_le' hl1]
      have hfs' : len⁻¹ * ∑ t ∈ Finset.Ico r s,
          (dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t -
            pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω))
              (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t jStar)) ≤
          C / (len * η₀) + (η₀ / (2 * len)) * S_fun ω :=
        (mul_le_mul_of_nonneg_left (hfs.trans (add_le_add (div_le_div_of_nonneg_right hlbd
          hη₀_pos.le) le_rfl)) (inv_nonneg.mpr hlp.le)).trans_eq (by dsimp only [S_fun, η]; ring)
      have hogd := aci_ogd_dynamic_regret_le (Q := fun n ↦ Q n ω) (s_seq := fun n ↦ s_seq n ω)
        hrs hα (hγ_pos jStar) (hα₀ jStar) (fun t ↦ hQ_mono t ω) (fun t ↦ hQ_bot t ω)
        (fun t ↦ hQ_top t ω) (fun t ht ↦ hαStar_mem t ht ω)
      have hogd' : len⁻¹ * ∑ t ∈ Finset.Ico r s,
          (pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω))
              (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t jStar) -
            pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω)) (αStar t ω)) ≤
          ((1 + γ_max) ^ 2 / (len * γ jStar)) * (V_fun ω + 1) + γ jStar / 2 := by
        have hγj_le : γ jStar ≤ γ_max := Finset.le_sup' γ (Finset.mem_univ jStar)
        have h_sqγ : (1 + γ jStar) ^ 2 ≤ (1 + γ_max) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hγ_pos jStar]) (by linarith) 2
        have h_1γ : 1 + γ jStar ≤ (1 + γ_max) ^ 2 := by nlinarith [hγ_pos jStar, hγmax_pos]
        refine (mul_le_mul_of_nonneg_left hogd (inv_nonneg.mpr hlp.le)).trans ?_
        calc len⁻¹ * ((1 + γ jStar) ^ 2 / (2 * γ jStar) +
                (1 + γ jStar) / γ jStar * V_fun ω + len * (γ jStar / 2))
              ≤ len⁻¹ * ((1 + γ_max) ^ 2 / γ jStar +
                  (1 + γ_max) ^ 2 / γ jStar * V_fun ω + len * (γ jStar / 2)) :=
                mul_le_mul_of_nonneg_left (add_le_add (add_le_add (by
                  calc (1 + γ jStar) ^ 2 / (2 * γ jStar)
                      ≤ (1 + γ_max) ^ 2 / (2 * γ jStar) :=
                        div_le_div_of_nonneg_right h_sqγ (by linarith [hγ_pos jStar])
                    _ ≤ (1 + γ_max) ^ 2 / γ jStar :=
                        div_le_div_of_nonneg_left (sq_nonneg _) (hγ_pos jStar)
                          (by linarith [hγ_pos jStar])) (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right h_1γ (hγ_pos jStar).le) (hV_nn ω))) le_rfl)
                  (inv_nonneg.mpr hlp.le)
          _ = ((1 + γ_max) ^ 2 / (len * γ jStar)) * (V_fun ω + 1) + γ jStar / 2 := by
              field_simp [hlp.ne', (hγ_pos jStar).ne']; ring
      calc len⁻¹ * ∑ t ∈ Finset.Ico r s,
            (dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t -
              pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω)) (αStar t ω))
          = len⁻¹ * ∑ t ∈ Finset.Ico r s,
              (dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t -
                pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω))
                  (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t jStar)) +
            len⁻¹ * ∑ t ∈ Finset.Ico r s,
              (pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω))
                  (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t jStar) -
                pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω)) (αStar t ω)) := by
              rw [← mul_add, ← Finset.sum_add_distrib]
              congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ C / (len * η₀) + (η₀ / (2 * len)) * S_fun ω +
              ((1 + γ_max) ^ 2 / (len * γ jStar)) * (V_fun ω + 1) + γ jStar / 2 := by linarith
    let cV : ℝ := (1 + γ_max) ^ 2 / (len * γ jStar)
    have h1_int : Integrable (fun ω ↦ C / (len * η₀) + (η₀ / (2 * len)) * S_fun ω) P :=
      (integrable_const _).add (hS_int.const_mul _)
    have h2_int : Integrable (fun ω ↦ cV * V_fun ω + (cV + γ jStar / 2)) P :=
      (hV_int.const_mul cV).add (integrable_const _)
    have h_int_mono := integral_mono ((integrable_finsetSum _ fun t ht ↦ h_diff_int t ht).const_mul
      len⁻¹) (h1_int.add h2_int) fun ω ↦ by
        simpa only [Pi.add_apply] using (h_path ω).trans_eq (by dsimp only [cV]; ring)
    simp only [Pi.add_apply] at h_int_mono
    rw [← integral_finsetSum _ fun t ht ↦ h_diff_int t ht]
    rw [integral_add h1_int h2_int,
      integral_add (integrable_const _) (hS_int.const_mul _),
      integral_add (hV_int.const_mul cV) (integrable_const _)] at h_int_mono
    simp_rw [integral_const_mul] at h_int_mono
    rw [hV_int_eq] at h_int_mono
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h_int_mono
    have hogd_alg : cV * V_exp + (cV + γ jStar / 2) ≤ 4 * (1 + γ_max) ^ 2 * t0 := by
      have heq : cV * V_exp + (cV + γ jStar / 2) =
          (1 + γ_max) ^ 2 * ((V_exp + 1) / len) / γ jStar + γ jStar / 2 := by
        dsimp only [cV]; field_simp [hlp.ne', (hγ_pos jStar).ne']; ring
      rw [heq]
      calc (1 + γ_max) ^ 2 * ((V_exp + 1) / len) / γ jStar + γ jStar / 2
          ≤ (1 + γ_max) ^ 2 * t0 ^ 2 / t0 + (2 * t0) / 2 := add_le_add (by
              rw [show t0 ^ 2 = (V_exp + 1) / len from Real.sq_sqrt (by positivity)]
              exact div_le_div_of_nonneg_left (by positivity) ht0 hj_lo)
              (div_le_div_of_nonneg_right hj_hi zero_le_two)
        _ = (1 + γ_max) ^ 2 * t0 + t0 := by field_simp [ht0.ne']
        _ ≤ 4 * (1 + γ_max) ^ 2 * t0 := by
              linarith [le_mul_of_one_le_left ht0.le (show (1 : ℝ) ≤ (1 + γ_max) ^ 2 by nlinarith)]
    have hfs_alg : C / (len * η₀) + (η₀ / (2 * len)) * ∫ ω, S_fun ω ∂P ≤
        2 * Real.sqrt (C / len) * Real.sqrt (len⁻¹ * ∫ ω, S_fun ω ∂P) := by
      set S_tot : ℝ := ∫ ω, S_fun ω ∂P
      have hCe : C / Real.sqrt (C / S_tot) = Real.sqrt (C * S_tot) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr (div_pos hC hSp)).ne',
          ← Real.sqrt_mul (mul_nonneg hC.le hSp.le),
          show C * S_tot * (C / S_tot) = C ^ 2 by field_simp [hSp.ne'], Real.sqrt_sq hC.le]
      have hSe : Real.sqrt (C / S_tot) * S_tot = Real.sqrt (C * S_tot) := by
        rw [show Real.sqrt (C / S_tot) * S_tot = Real.sqrt (C / S_tot) * Real.sqrt (S_tot ^ 2) by
          rw [Real.sqrt_sq hSp.le], ← Real.sqrt_mul (div_nonneg hC.le hSp.le)]
        congr 1; field_simp [hSp.ne']
      have hsp :
          Real.sqrt (C / len) * Real.sqrt (len⁻¹ * S_tot) = len⁻¹ * Real.sqrt (C * S_tot) := by
        rw [← Real.sqrt_mul (div_nonneg hC.le hlp.le),
          show C / len * (len⁻¹ * S_tot) = len⁻¹ ^ 2 * (C * S_tot) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hlp.le)]
      calc C / (len * η₀) + (η₀ / (2 * len)) * S_tot
            = len⁻¹ * (C / Real.sqrt (C / S_tot) + Real.sqrt (C / S_tot) * S_tot / 2) := by
              rw [hη₀]; ring
        _ = (3 / 2) * (len⁻¹ * Real.sqrt (C * S_tot)) := by rw [hCe, hSe]; ring
        _ = (3 / 2) * (Real.sqrt (C / len) * Real.sqrt (len⁻¹ * S_tot)) := by rw [hsp]
        _ ≤ 2 * Real.sqrt (C / len) * Real.sqrt (len⁻¹ * S_tot) := by
            linarith [show (0 : ℝ) ≤ Real.sqrt (C / len) * Real.sqrt (len⁻¹ * S_tot) by positivity]
    exact h_int_mono.trans (add_le_add hfs_alg hogd_alg)

private lemma condDistrib_pinnedBeta_support {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (P : Measure Ω) [IsProbabilityMeasure P]
    {β : Ω → ℝ} (hβ_mem : ∀ ω, β ω ∈ Icc (0 : ℝ) 1) (hβ_meas : Measurable β) (t : ℕ) :
    ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) β id P _ ω) (Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hcond := condDistrib_ae_eq_condExp (mβ := ℱ t) (X := id) (Y := β) (μ := P)
    (measurable_id'' (ℱ.le t)) hβ_meas (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)).compl
  have hpre : β ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ := by ext ω; simp [hβ_mem ω]
  rw [MeasurableSpace.comap_id, hpre, Set.indicator_empty] at hcond
  rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, condExp_zero] at hcond
  filter_upwards [hcond] with ω hω
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hω

private lemma integrable_pinballLoss_Icc {P : Measure ℝ} [IsFiniteMeasure P]
    (h_supp : P (Icc (0 : ℝ) 1)ᶜ = 0) (α τ : ℝ) :
    Integrable (fun x ↦ pinballLoss α x τ) P := by
  refine Integrable.of_bound
    (measurable_pinballLoss_comp α measurable_id measurable_const).aestronglyMeasurable
    ((|α| + 1) * (1 + |τ|)) ?_
  filter_upwards [ae_iff.mpr h_supp] with x hx
  have hxt : |x - τ| ≤ 1 + |τ| :=
    (abs_sub x τ).trans (add_le_add_left (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) _)
  have hmin : |min 0 (x - τ)| ≤ 1 + |τ| := by
    rcases le_total 0 (x - τ) with h | h
    · rw [min_eq_left h, abs_zero]; positivity
    · rw [min_eq_right h]; exact hxt
  rw [Real.norm_eq_abs, pinballLoss_apply]
  calc |α * (x - τ) - min 0 (x - τ)| ≤ |α| * |x - τ| + |min 0 (x - τ)| := by
        simpa [abs_mul] using abs_sub (α * (x - τ)) (min 0 (x - τ))
    _ ≤ (|α| + 1) * (1 + |τ|) := by nlinarith [abs_nonneg α]

private lemma integrable_prob_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {k : ℕ} {p : Fin k → Ω → ℝ} {g : Fin k → Ω → ℝ}
    (hp_meas : ∀ j, Measurable (p j)) (hg_meas : ∀ j, Measurable (g j))
    (hp_nn : ∀ j ω, 0 ≤ p j ω) (hp_sum : ∀ ω, ∑ j : Fin k, p j ω = 1)
    {M : ℝ} (hg_bdd : ∀ j ω, 0 ≤ g j ω ∧ g j ω ≤ M) :
    Integrable (fun ω ↦ ∑ j : Fin k, p j ω * g j ω) P :=
  Integrable.of_bound
    (Finset.measurable_sum _ fun j _ ↦ (hp_meas j).mul (hg_meas j)).aestronglyMeasurable
    M (ae_of_all P fun ω ↦ by
      have h0 : 0 ≤ ∑ j : Fin k, p j ω * g j ω :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_nn j ω) (hg_bdd j ω).1
      have h1 : ∑ j : Fin k, p j ω * g j ω ≤ M := calc
        ∑ j : Fin k, p j ω * g j ω ≤ ∑ j : Fin k, p j ω * M :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hg_bdd j ω).2 (hp_nn j ω)
        _ = M := by rw [← Finset.sum_mul, hp_sum ω, one_mul]
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)

private lemma integrable_jointProb_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {kL kU : ℕ} {pL : Fin kL → Ω → ℝ} {pU : Fin kU → Ω → ℝ}
    {g : Fin kL → Fin kU → Ω → ℝ}
    (hpL_meas : ∀ jL, Measurable (pL jL)) (hpU_meas : ∀ jU, Measurable (pU jU))
    (hg_meas : ∀ jL jU, Measurable (g jL jU))
    (hpL_nn : ∀ jL ω, 0 ≤ pL jL ω) (hpU_nn : ∀ jU ω, 0 ≤ pU jU ω)
    (hpL_sum : ∀ ω, ∑ jL : Fin kL, pL jL ω = 1) (hpU_sum : ∀ ω, ∑ jU : Fin kU, pU jU ω = 1)
    {M : ℝ} (hg_bdd : ∀ jL jU ω, 0 ≤ g jL jU ω ∧ g jL jU ω ≤ M) :
    Integrable (fun ω ↦ ∑ jL : Fin kL, ∑ jU : Fin kU, pL jL ω * pU jU ω * g jL jU ω) P :=
  Integrable.of_bound (Finset.measurable_sum _ fun jL _ ↦ Finset.measurable_sum _ fun jU _ ↦
    ((hpL_meas jL).mul (hpU_meas jU)).mul (hg_meas jL jU)).aestronglyMeasurable M
    (ae_of_all P fun ω ↦ by
      have h0 : 0 ≤ ∑ jL : Fin kL, ∑ jU : Fin kU, pL jL ω * pU jU ω * g jL jU ω :=
        Finset.sum_nonneg fun jL _ ↦ Finset.sum_nonneg fun jU _ ↦
          mul_nonneg (mul_nonneg (hpL_nn jL ω) (hpU_nn jU ω)) (hg_bdd jL jU ω).1
      have h1 : ∑ jL : Fin kL, ∑ jU : Fin kU, pL jL ω * pU jU ω * g jL jU ω ≤ M := calc
        ∑ jL : Fin kL, ∑ jU : Fin kU, pL jL ω * pU jU ω * g jL jU ω
            ≤ ∑ jL : Fin kL, ∑ jU : Fin kU, pL jL ω * pU jU ω * M :=
              Finset.sum_le_sum fun jL _ ↦ Finset.sum_le_sum fun jU _ ↦
                mul_le_mul_of_nonneg_left (hg_bdd jL jU ω).2
                  (mul_nonneg (hpL_nn jL ω) (hpU_nn jU ω))
        _ = ∑ jL : Fin kL, (∑ jU : Fin kU, pL jL ω * pU jU ω) * M :=
              Finset.sum_congr rfl fun jL _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ jL : Fin kL, pL jL ω * M :=
              Finset.sum_congr rfl fun jL _ ↦ by rw [← Finset.mul_sum, hpU_sum ω, mul_one]
        _ = M := by rw [← Finset.sum_mul, hpL_sum ω, one_mul]
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)

private lemma stronglyMeasurable_pinballProd {Ω : Type*} [m : MeasurableSpace Ω] (α : ℝ)
    {p τ αStar : Ω → ℝ} (hp : Measurable p) (hτ : Measurable τ) (hαStar : Measurable αStar) :
    StronglyMeasurable (fun q : Ω × ℝ ↦
      p q.1 * (pinballLoss α q.2 (τ q.1) - pinballLoss α q.2 (αStar q.1))) :=
  ((hp.comp measurable_fst).mul ((measurable_pinballLoss_comp α measurable_snd
    (hτ.comp measurable_fst)).sub (measurable_pinballLoss_comp α measurable_snd
    (hαStar.comp measurable_fst)))).stronglyMeasurable

private lemma dtaci_onesided_mse_core {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} [NeZero k]
    {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η₀ : ℝ} {σ : ℕ → ℝ}
    {Q : ℕ → Ω → ℝ → EReal} {s_seq αStar : ℕ → Ω → ℝ} {r s : ℕ} (hrs : r < s)
    (hα : α ∈ Icc (0 : ℝ) 1) (hw₀ : ∀ j, 0 < w₀ j) (hw₀_eq : r = 0 → ∀ i j, w₀ i = w₀ j)
    (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hγ_pos : ∀ j, 0 < γ j)
    (hγ_ratio : ∀ (j : ℕ) (hj : j + 1 < k), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2)
    (hγ_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩)
    (hγ_bot : γ 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStar t ω - αStar (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη₀ : η₀ = Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ η₀) σ
        (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t ∂P))
    (hQ_mono : ∀ t ω, Monotone (Q t ω)) (hQ_bot : ∀ t ω, ∀ x < 0, Q t ω x = ⊥)
    (hQ_top : ∀ t ω, ∀ x > 1, Q t ω x = ⊤)
    (hβ_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (Q t ω) (s_seq t ω)))
    (hα_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j))
    (hαStar_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStar t))
    (hαStar_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStar t ω ∈ Icc (0 : ℝ) 1)
    {c : ℝ} {τ : ℕ → Fin k → Ω → ℝ}
    (hτ_meas : ∀ t ∈ Finset.Ico r s, ∀ j, Measurable[ℱ t] (τ t j))
    {B : ℝ} (hτ_bdd : ∀ t ∈ Finset.Ico r s, ∀ j ω, τ t j ω ∈ Icc (-B) (1 + B))
    (hτ_pinball : ∀ t ∈ Finset.Ico r s, ∀ j ω,
      pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω)) (τ t j ω) ≤
        pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω))
          (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j))
    (h_quad : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ j : Fin k,
      c * (τ t j ω - αStar t ω) ^ 2 ≤
        (∫ b, pinballLoss α b (τ t j ω) ∂(@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
          (fun ω' ↦ dtaciPinnedBeta (Q t ω') (s_seq t ω')) id P _ ω)) -
        ∫ b, pinballLoss α b (αStar t ω) ∂(@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
          (fun ω' ↦ dtaciPinnedBeta (Q t ω') (s_seq t ω')) id P _ ω)) :
    ((s - r : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ico r s, c * ∫ ω, ∑ j : Fin k,
        dtaciProb α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j *
          (τ t j ω - αStar t ω) ^ 2 ∂P ≤
      2 * Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) / ((s - r : ℕ) : ℝ)) *
          Real.sqrt (((s - r : ℕ) : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.Ico r s,
            dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω)
              (fun n ↦ s_seq n ω) t ∂P) +
        4 * (1 + Finset.univ.sup' Finset.univ_nonempty γ) ^ 2 *
          Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
            ∫ ω, |αStar t ω - αStar (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)) := by
  let len : ℝ := ((s - r : ℕ) : ℝ)
  let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
  change len⁻¹ * _ ≤ _
  have hlp : 0 < len := by change (0 : ℝ) < ((s - r : ℕ) : ℝ); exact_mod_cast Nat.sub_pos_of_lt hrs
  have h1_le : (1 : ℝ) ≤ len := by
    change (1 : ℝ) ≤ ((s - r : ℕ) : ℝ); exact_mod_cast Nat.sub_pos_of_lt hrs
  have hσ_all : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    rw [hσ t]; exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  let η : ℕ → ℝ := fun _ ↦ η₀
  let p_fun : ℕ → Fin k → Ω → ℝ := fun t j ω ↦
    dtaciProb α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j
  let β_fun : ℕ → Ω → ℝ := fun t ω ↦ dtaciPinnedBeta (Q t ω) (s_seq t ω)
  have h_term : ∀ t ∈ Finset.Ico r s, c * ∫ ω, ∑ j : Fin k, p_fun t j ω *
      (τ t j ω - αStar t ω) ^ 2 ∂P ≤
      ∫ ω, (dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t -
        pinballLoss α (β_fun t ω) (αStar t ω)) ∂P := fun t ht ↦ by
    have hβ_meas' : Measurable (β_fun t) := (hβ_meas t).mono (ℱ.le (t + 1)) le_rfl
    have h_supp := condDistrib_pinnedBeta_support ℱ P
      (fun ω ↦ dtaciPinnedBeta_mem_Icc (Q t ω) (s_seq t ω)) hβ_meas' t
    have h_sq_int : ∀ j : Fin k, Integrable
        (fun ω ↦ p_fun t j ω * (τ t j ω - αStar t ω) ^ 2) P := fun j ↦
      Integrable.of_bound (((dtaciProb_measurable ℱ hβ_meas hα_meas t j).mono (ℱ.le t) le_rfl).mul
        (((hτ_meas t ht j).mono (ℱ.le t) le_rfl |>.sub
          ((hαStar_meas t ht).mono (ℱ.le t) le_rfl)).pow_const 2)).aestronglyMeasurable
        ((1 + B) ^ 2) (ae_of_all P fun ω ↦ by
          have hp0 := dtaciProb_nonneg hw₀ hσ_all t j (α := α) (γ := γ) (α₀ := α₀) (η := η)
            (Q := fun n ↦ Q n ω) (s := fun n ↦ s_seq n ω)
          have hp1 := dtaciProb_le_one hw₀ hσ_all t j (α := α) (γ := γ) (α₀ := α₀) (η := η)
            (Q := fun n ↦ Q n ω) (s := fun n ↦ s_seq n ω)
          have hτm := hτ_bdd t ht j ω; have ha := hαStar_mem t ht ω
          have hsq : (τ t j ω - αStar t ω) ^ 2 ≤ (1 + B) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [hτm.1, ha.2], by linarith [hτm.2, ha.1]⟩) 2
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0 (sq_nonneg _))]
          exact (mul_le_of_le_one_left (sq_nonneg _) hp1).trans hsq)
    have h_rhs_int : ∀ j : Fin k, Integrable (fun ω ↦ p_fun t j ω *
        (pinballLoss α (β_fun t ω) (τ t j ω) - pinballLoss α (β_fun t ω) (αStar t ω))) P :=
      fun j ↦ Integrable.of_bound (((dtaciProb_measurable ℱ hβ_meas hα_meas t j).mono (ℱ.le t)
        le_rfl).mul ((measurable_pinballLoss_comp α hβ_meas' ((hτ_meas t ht j).mono (ℱ.le t)
        le_rfl)).sub (measurable_pinballLoss_comp α hβ_meas' ((hαStar_meas t ht).mono (ℱ.le t)
        le_rfl)))).aestronglyMeasurable (2 + B) (ae_of_all P fun ω ↦ by
          have hp0 := dtaciProb_nonneg hw₀ hσ_all t j (α := α) (γ := γ) (α₀ := α₀) (η := η)
            (Q := fun n ↦ Q n ω) (s := fun n ↦ s_seq n ω)
          have hp1 := dtaciProb_le_one hw₀ hσ_all t j (α := α) (γ := γ) (α₀ := α₀) (η := η)
            (Q := fun n ↦ Q n ω) (s := fun n ↦ s_seq n ω)
          have hl1 := pinballLoss_mem_bound hα (dtaciPinnedBeta_mem_Icc (Q t ω) (s_seq t ω))
            (hτ_bdd t ht j ω)
          have hl2 := pinballLoss_mem_bound hα (dtaciPinnedBeta_mem_Icc (Q t ω) (s_seq t ω))
            (τ := αStar t ω) (B := 0) (by simpa using hαStar_mem t ht ω)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans
            (abs_le.mpr ⟨by linarith, by linarith⟩))
    have h_j_le : ∀ j : Fin k, c * ∫ ω, p_fun t j ω * (τ t j ω - αStar t ω) ^ 2 ∂P ≤
        ∫ ω, p_fun t j ω * (pinballLoss α (β_fun t ω) (τ t j ω) -
          pinballLoss α (β_fun t ω) (αStar t ω)) ∂P := fun j ↦ by
      have hp_meas : Measurable[ℱ t] (p_fun t j) := dtaciProb_measurable ℱ hβ_meas hα_meas t j
      let f : Ω × ℝ → ℝ := fun q ↦
        p_fun t j q.1 * (pinballLoss α q.2 (τ t j q.1) - pinballLoss α q.2 (αStar t q.1))
      have hf_smeas :
          @StronglyMeasurable (Ω × ℝ) ℝ inferInstance ((ℱ t).prod inferInstance) f :=
        @stronglyMeasurable_pinballProd Ω (ℱ t) α (p_fun t j) (τ t j) (αStar t)
          hp_meas (hτ_meas t ht j) (hαStar_meas t ht)
      have hce := @condExp_prod_ae_eq_integral_condDistrib Ω Ω ℝ ℝ _ _ _ _ m₀ P _ id
        (β_fun t) (ℱ t) f _ _ (measurable_id'' (ℱ.le t)) hβ_meas'.aemeasurable hf_smeas
        (h_rhs_int j)
      rw [MeasurableSpace.comap_id] at hce
      have h_ae_le : ∀ᵐ ω ∂P, c * (p_fun t j ω * (τ t j ω - αStar t ω) ^ 2) ≤
          ∫ b, f (ω, b) ∂(@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (β_fun t) id P _ ω) := by
        filter_upwards [h_supp, h_quad t ht] with ω hω_supp hω_q
        have hp0 := dtaciProb_nonneg hw₀ hσ_all t j (α := α) (γ := γ) (α₀ := α₀) (η := η)
          (Q := fun n ↦ Q n ω) (s := fun n ↦ s_seq n ω)
        rw [show c * (p_fun t j ω * (τ t j ω - αStar t ω) ^ 2) =
            p_fun t j ω * (c * (τ t j ω - αStar t ω) ^ 2) by ring]
        refine (mul_le_mul_of_nonneg_left (hω_q j) hp0).trans_eq ?_
        rw [← integral_sub (integrable_pinballLoss_Icc hω_supp α (τ t j ω))
          (integrable_pinballLoss_Icc hω_supp α (αStar t ω)), ← integral_const_mul]
      rw [← integral_const_mul]
      calc ∫ ω, c * (p_fun t j ω * (τ t j ω - αStar t ω) ^ 2) ∂P
          ≤ ∫ ω, (∫ b, f (ω, b) ∂(@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (β_fun t) id P _ ω)) ∂P :=
            integral_mono_ae ((h_sq_int j).const_mul c) (integrable_condExp.congr hce) h_ae_le
        _ = ∫ ω, P[fun ω' ↦ f (id ω', β_fun t ω') | ℱ t] ω ∂P := integral_congr_ae hce.symm
        _ = ∫ ω, f (id ω, β_fun t ω) ∂P := integral_condExp (ℱ.le t)
    have h_sum_le : c * ∫ ω, ∑ j : Fin k, p_fun t j ω * (τ t j ω - αStar t ω) ^ 2 ∂P ≤
        ∫ ω, ∑ j : Fin k, p_fun t j ω * (pinballLoss α (β_fun t ω) (τ t j ω) -
          pinballLoss α (β_fun t ω) (αStar t ω)) ∂P := by
      rw [integral_finsetSum _ fun j _ ↦ h_sq_int j, Finset.mul_sum,
        integral_finsetSum _ fun j _ ↦ h_rhs_int j]
      exact Finset.sum_le_sum fun j _ ↦ h_j_le j
    have h_pt : ∀ ω, ∑ j : Fin k, p_fun t j ω * (pinballLoss α (β_fun t ω) (τ t j ω) -
          pinballLoss α (β_fun t ω) (αStar t ω)) ≤
        dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t -
          pinballLoss α (β_fun t ω) (αStar t ω) := fun ω ↦ by
      rw [dtaciExpectedLoss_apply]
      have hs1 : ∑ j : Fin k, p_fun t j ω * pinballLoss α (β_fun t ω) (αStar t ω) =
          pinballLoss α (β_fun t ω) (αStar t ω) := by
        rw [← Finset.sum_mul, sum_dtaciProb_eq_one hw₀ hσ_all t, one_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hs1]
      exact sub_le_sub_right (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (hτ_pinball t ht j ω) (dtaciProb_nonneg hw₀ hσ_all t j)) _
    have h_diff_t_int : Integrable (fun ω ↦
        dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t -
          pinballLoss α (β_fun t ω) (αStar t ω)) P :=
      Integrable.of_bound (((dtaciExpectedLoss_measurable ℱ hβ_meas hα_meas t).mono (ℱ.le (t + 1))
        le_rfl).sub (measurable_pinballLoss_comp α hβ_meas' ((hαStar_meas t ht).mono (ℱ.le t)
        le_rfl))).aestronglyMeasurable (2 + γ_max) (ae_of_all P fun ω ↦ by
          have hEL := dtaciExpectedLoss_bound (η := η) (s_seq := fun n ↦ s_seq n ω) hα
            (fun j ↦ (hγ_pos j).le) hα₀ hw₀ hσ_all (fun u ↦ hQ_bot u ω) (fun u ↦ hQ_top u ω) t
          dsimp only at hEL
          have hpS := pinballLoss_mem_bound hα (dtaciPinnedBeta_mem_Icc (Q t ω) (s_seq t ω))
            (τ := αStar t ω) (B := 0) (by simpa using hαStar_mem t ht ω)
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [hEL.1, hpS.2], by linarith [hEL.2, hpS.1]⟩)
    exact h_sum_le.trans (integral_mono (integrable_finsetSum _ fun j _ ↦ h_rhs_int j)
      h_diff_t_int h_pt)
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_term) (inv_nonneg.mpr hlp.le)).trans
    (dtaci_onesided_expectedRegret_integral_le ℱ hrs hα hw₀ hw₀_eq hα₀ hγ_pos hγ_ratio hγ_top
      hγ_bot hσ hη₀ hQ_mono hQ_bot hQ_top hβ_meas hα_meas hαStar_meas hαStar_mem)

/-- Short-term expected dynamic-regret upper bound for a one-sided `DtACI` procedure over
`Finset.Ico r s` with deterministic learning rate `η₀`. -/
@[expose]
noncomputable def dtaciShortTermBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} [NeZero k] (α : ℝ) (γ α₀ w₀ : Fin k → ℝ) (η₀ : ℝ) (σ : ℕ → ℝ)
    (Q : ℕ → Ω → ℝ → EReal) (s_seq αStar : ℕ → Ω → ℝ) (r s : ℕ) : ℝ :=
  let len : ℝ := ((s - r : ℕ) : ℝ)
  2 * Real.sqrt ((Real.log ((k : ℝ) * len) + 2) / len) *
      Real.sqrt (len⁻¹ * ∫ ω, ∑ t ∈ Finset.Ico r s,
        dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω)
          (fun n ↦ s_seq n ω) t ∂P) +
    4 * (1 + Finset.univ.sup' Finset.univ_nonempty γ) ^ 2 *
      Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
        ∫ ω, |αStar t ω - αStar (t - 1) ω| ∂P + 1) / len)

/-- Definitional expansion of `Papers.«arxiv-2606.18199».dtaciShortTermBound`. -/
theorem dtaciShortTermBound_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} [NeZero k] (α : ℝ) (γ α₀ w₀ : Fin k → ℝ) (η₀ : ℝ) (σ : ℕ → ℝ)
    (Q : ℕ → Ω → ℝ → EReal) (s_seq αStar : ℕ → Ω → ℝ) (r s : ℕ) :
    dtaciShortTermBound P α γ α₀ w₀ η₀ σ Q s_seq αStar r s =
      2 * Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) / ((s - r : ℕ) : ℝ)) *
          Real.sqrt (((s - r : ℕ) : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.Ico r s,
            dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω)
              (fun n ↦ s_seq n ω) t ∂P) +
        4 * (1 + Finset.univ.sup' Finset.univ_nonempty γ) ^ 2 *
          Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
            ∫ ω, |αStar t ω - αStar (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)) := rfl

/-- Repaired one-sided finite-sample DtACI MSE bound for unclipped expert levels using the
explicit quadratic-excess constant on `[-γ_max, 1 + γ_max]` and a deterministic learning rate. -/
theorem dtaci_onesided_mse_bound_unclipped {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} [NeZero k]
    {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η₀ : ℝ} {σ : ℕ → ℝ}
    {Q : ℕ → Ω → ℝ → EReal} {s_seq αStar : ℕ → Ω → ℝ} {r s : ℕ} (hrs : r < s)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hw₀ : ∀ j, 0 < w₀ j) (hw₀_eq : r = 0 → ∀ i j, w₀ i = w₀ j)
    (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hγ_pos : ∀ j, 0 < γ j)
    (hγ_ratio : ∀ (j : ℕ) (hj : j + 1 < k), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2)
    (hγ_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩)
    (hγ_bot : γ 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStar t ω - αStar (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη₀ : η₀ = Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ η₀) σ
        (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t ∂P))
    (hQ_mono : ∀ t ω, Monotone (Q t ω)) (hQ_bot : ∀ t ω, ∀ x < 0, Q t ω x = ⊥)
    (hQ_top : ∀ t ω, ∀ x > 1, Q t ω x = ⊤)
    (hβ_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (Q t ω) (s_seq t ω)))
    (hα_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j))
    (hαStar_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStar t))
    (hαStar_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStar t ω ∈ Icc (0 : ℝ) 1)
    {p_min : ℝ} (hp_min : 0 < p_min)
    (h_quant : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta (Q t ω') (s_seq t ω'))
        id P _ ω).real (Iio (αStar t ω)) = α)
    (h_dens : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      p_min * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (Q t ω') (s_seq t ω')) id P _ ω).real u) :
    let len : ℝ := ((s - r : ℕ) : ℝ); let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    let c : ℝ := min (p_min / 4) (min α (1 - α) / (2 * max γ_max 1))
    let bound : ℝ := dtaciShortTermBound P α γ α₀ w₀ η₀ σ Q s_seq αStar r s
    (len⁻¹ * ∑ t ∈ Finset.Ico r s, c * ∫ ω, ∑ j : Fin k,
        dtaciProb α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j *
          (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j - αStar t ω) ^ 2 ∂P ≤
      bound) ∧
    (len⁻¹ * ∑ t ∈ Finset.Ico r s, ∫ ω, ∑ j : Fin k,
        dtaciProb α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j *
          (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j - αStar t ω) ^ 2 ∂P ≤
      c⁻¹ * bound) := by
  intro len γ_max c bound
  have hc_pos : 0 < c := lt_min (by positivity)
    (div_pos (lt_min hα.1 (sub_pos.mpr hα.2)) (by positivity))
  have hmem : ∀ t ∈ Finset.Ico r s, ∀ j ω, dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω)
      (fun n ↦ s_seq n ω) t j ∈ Icc (-γ_max) (1 + γ_max) := fun t _ j ω ↦
    let hm := dtaciExpertLevel_mem_Icc (s := fun n ↦ s_seq n ω) ⟨hα.1.le, hα.2.le⟩
      (fun i ↦ (hγ_pos i).le) hα₀ (fun u ↦ hQ_bot u ω) (fun u ↦ hQ_top u ω) t j
    have hle := Finset.le_sup' γ (Finset.mem_univ j)
    ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have h1 : len⁻¹ * ∑ t ∈ Finset.Ico r s, c * ∫ ω, ∑ j : Fin k,
      dtaciProb α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j *
        (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j - αStar t ω) ^ 2 ∂P ≤
      bound := by
    refine dtaci_onesided_mse_core ℱ hrs ⟨hα.1.le, hα.2.le⟩ hw₀ hw₀_eq hα₀ hγ_pos hγ_ratio hγ_top
      hγ_bot hσ hη₀ hQ_mono hQ_bot hQ_top hβ_meas hα_meas hαStar_meas hαStar_mem
      (fun t _ j ↦ hα_meas t j) hmem (fun _ _ _ _ ↦ le_rfl) fun t ht ↦ ?_
    have h_supp := condDistrib_pinnedBeta_support ℱ P (fun ω ↦ dtaciPinnedBeta_mem_Icc (Q t ω)
      (s_seq t ω)) ((hβ_meas t).mono (ℱ.le (t + 1)) le_rfl) t
    filter_upwards [h_supp, h_quant t ht, h_dens t ht] with ω hω_supp hω_q hω_d j
    exact integral_pinballLoss_sub_ge_of_density_Icc hω_supp hω_q ⟨hα.1.le, hα.2.le⟩
      (hαStar_mem t ht ω) hω_d (hmem t ht j ω)
  refine ⟨h1, ?_⟩
  rw [← Finset.mul_sum, mul_left_comm] at h1
  exact (div_le_div_of_nonneg_right h1 hc_pos.le).trans_eq' (by field_simp [hc_pos.ne'])
    |>.trans_eq (by ring)

/-- Repaired one-sided finite-sample DtACI MSE bound for `[0, 1]`-clipped levels
`clipUnitLevel (α_t^j)`, recovering the sharper quadratic-excess constant `p_min / 2`. -/
theorem dtaci_onesided_mse_bound_clipped {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} [NeZero k]
    {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η₀ : ℝ} {σ : ℕ → ℝ}
    {Q : ℕ → Ω → ℝ → EReal} {s_seq αStar : ℕ → Ω → ℝ} {r s : ℕ} (hrs : r < s)
    (hα : α ∈ Icc (0 : ℝ) 1) (hw₀ : ∀ j, 0 < w₀ j) (hw₀_eq : r = 0 → ∀ i j, w₀ i = w₀ j)
    (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hγ_pos : ∀ j, 0 < γ j)
    (hγ_ratio : ∀ (j : ℕ) (hj : j + 1 < k), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2)
    (hγ_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩)
    (hγ_bot : γ 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStar t ω - αStar (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη₀ : η₀ = Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ η₀) σ
        (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t ∂P))
    (hQ_mono : ∀ t ω, Monotone (Q t ω)) (hQ_bot : ∀ t ω, ∀ x < 0, Q t ω x = ⊥)
    (hQ_top : ∀ t ω, ∀ x > 1, Q t ω x = ⊤)
    (hβ_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (Q t ω) (s_seq t ω)))
    (hα_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j))
    (hαStar_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStar t))
    (hαStar_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStar t ω ∈ Icc (0 : ℝ) 1)
    {p_min : ℝ} (hp_min : 0 < p_min)
    (h_quant : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta (Q t ω') (s_seq t ω'))
        id P _ ω).real (Iio (αStar t ω)) = α)
    (h_dens : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      p_min * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (Q t ω') (s_seq t ω')) id P _ ω).real u) :
    let len : ℝ := ((s - r : ℕ) : ℝ)
    let bound : ℝ := dtaciShortTermBound P α γ α₀ w₀ η₀ σ Q s_seq αStar r s
    (len⁻¹ * ∑ t ∈ Finset.Ico r s, (p_min / 2) * ∫ ω, ∑ j : Fin k,
        dtaciProb α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j *
          (clipUnitLevel (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j) -
            αStar t ω) ^ 2 ∂P ≤
      bound) ∧
    (len⁻¹ * ∑ t ∈ Finset.Ico r s, ∫ ω, ∑ j : Fin k,
        dtaciProb α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j *
          (clipUnitLevel (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j) -
            αStar t ω) ^ 2 ∂P ≤
      (2 / p_min) * bound) := by
  intro len bound
  have hclip_meas : ∀ t j, Measurable[ℱ t] (fun ω ↦
      clipUnitLevel (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j)) :=
    fun t j ↦ by
      simp_rw [clipUnitLevel_apply]
      exact ((hα_meas t j).max measurable_const).min measurable_const
  have h1 : len⁻¹ * ∑ t ∈ Finset.Ico r s, (p_min / 2) * ∫ ω, ∑ j : Fin k,
      dtaciProb α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j *
        (clipUnitLevel (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j) -
          αStar t ω) ^ 2 ∂P ≤
      bound := by
    refine dtaci_onesided_mse_core ℱ hrs hα hw₀ hw₀_eq hα₀ hγ_pos hγ_ratio hγ_top hγ_bot hσ hη₀
      hQ_mono hQ_bot hQ_top hβ_meas hα_meas hαStar_meas hαStar_mem
      (fun t _ j ↦ hclip_meas t j) (B := 0) (fun _ _ _ ω ↦ by simp)
      (fun t _ j ω ↦ pinballLoss_clipUnitLevel_le hα
        (dtaciPinnedBeta_mem_Icc (Q t ω) (s_seq t ω)) _) fun t ht ↦ ?_
    have h_supp := condDistrib_pinnedBeta_support ℱ P (fun ω ↦ dtaciPinnedBeta_mem_Icc (Q t ω)
      (s_seq t ω)) ((hβ_meas t).mono (ℱ.le (t + 1)) le_rfl) t
    filter_upwards [h_supp, h_quant t ht, h_dens t ht] with ω hω_supp hω_q hω_d j
    exact integral_pinballLoss_sub_ge_of_density hω_supp hω_q (hαStar_mem t ht ω) hω_d
      (clipUnitLevel_mem_Icc _)
  refine ⟨h1, ?_⟩
  rw [← Finset.mul_sum, mul_left_comm] at h1
  have hp2 : 0 < p_min / 2 := div_pos hp_min zero_lt_two
  have h2 := div_le_div_of_nonneg_right h1 hp2.le
  rw [mul_div_cancel_left₀ _ hp2.ne'] at h2
  exact h2.trans_eq (by ring)

/-- Proposition 4(2) stated directly in terms of conditional `onlineConformalSet` coverage
`P(Y t ∈ onlineConformalSet (Q t) (s_score t) (αStar t) | ℱ t) = 1 - α` under conditional
Lebesgue absolute continuity of `dtaciPinnedBeta`. -/
theorem dtaci_onesided_mse_bound_clipped_onlineConformalSet {Ω 𝒴 : Type*}
    {m₀ : MeasurableSpace Ω} (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} [NeZero k] {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η₀ : ℝ} {σ : ℕ → ℝ}
    {Q : ℕ → Ω → ℝ → EReal} {s_score : ℕ → Ω → 𝒴 → ℝ} {Y : ℕ → Ω → 𝒴}
    {αStar : ℕ → Ω → ℝ} {r s : ℕ} (hrs : r < s)
    (hα : α ∈ Icc (0 : ℝ) 1) (hw₀ : ∀ j, 0 < w₀ j) (hw₀_eq : r = 0 → ∀ i j, w₀ i = w₀ j)
    (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hγ_pos : ∀ j, 0 < γ j)
    (hγ_ratio : ∀ (j : ℕ) (hj : j + 1 < k), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2)
    (hγ_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩)
    (hγ_bot : γ 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStar t ω - αStar (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη₀ : η₀ = Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ η₀) σ
        (fun n ↦ Q n ω) (fun n ↦ s_score n ω (Y n ω)) t ∂P))
    (hQ_mono : ∀ t ω, Monotone (Q t ω)) (hQ_bot : ∀ t ω, ∀ x < 0, Q t ω x = ⊥)
    (hQ_top : ∀ t ω, ∀ x > 1, Q t ω x = ⊤)
    (hβ_meas : ∀ t, Measurable[ℱ (t + 1)]
      (fun ω ↦ dtaciPinnedBeta (Q t ω) (s_score t ω (Y t ω))))
    (hα_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_score n ω (Y n ω)) t j))
    (hαStar_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStar t))
    (hαStar_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStar t ω ∈ Icc (0 : ℝ) 1)
    {p_min : ℝ} (hp_min : 0 < p_min)
    (h_ac : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (Q t ω') (s_score t ω' (Y t ω'))) id P _ ω) ≪ volume)
    (h_cov : ∀ t ∈ Finset.Ico r s,
      P⟦{ω' | Y t ω' ∈ onlineConformalSet (Q t ω') (s_score t ω') (αStar t ω')} | ℱ t⟧ =ᵐ[P]
        fun _ ↦ 1 - α)
    (h_dens : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      p_min * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (Q t ω') (s_score t ω' (Y t ω'))) id P _ ω).real u) :
    let len : ℝ := ((s - r : ℕ) : ℝ)
    let s_seq : ℕ → Ω → ℝ := fun n ω ↦ s_score n ω (Y n ω)
    let bound : ℝ := dtaciShortTermBound P α γ α₀ w₀ η₀ σ Q s_seq αStar r s
    (len⁻¹ * ∑ t ∈ Finset.Ico r s, (p_min / 2) * ∫ ω, ∑ j : Fin k,
        dtaciProb α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j *
          (clipUnitLevel (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j) -
            αStar t ω) ^ 2 ∂P ≤
      bound) ∧
    (len⁻¹ * ∑ t ∈ Finset.Ico r s, ∫ ω, ∑ j : Fin k,
        dtaciProb α γ α₀ w₀ (fun _ ↦ η₀) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j *
          (clipUnitLevel (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j) -
            αStar t ω) ^ 2 ∂P ≤
      (2 / p_min) * bound) :=
  dtaci_onesided_mse_bound_clipped ℱ hrs hα hw₀ hw₀_eq hα₀ hγ_pos hγ_ratio hγ_top hγ_bot hσ hη₀
    hQ_mono hQ_bot hQ_top hβ_meas hα_meas hαStar_meas hαStar_mem hp_min
    (fun t ht ↦ (condExp_mem_onlineConformalSet_eq_iff ℱ t α (hQ_mono t) (hQ_bot t) (hQ_top t)
      ((hβ_meas t).mono (ℱ.le (t + 1)) le_rfl) (hαStar_meas t ht)
      (condDistrib_singleton_zero_of_absolutelyContinuous ℱ (αStar t) t
        (h_ac t ht))).mp (h_cov t ht))
    h_dens

private lemma dtaci_total_mse_from_sides {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {kL kU : ℕ} {pL_prob : ℕ → Fin kL → Ω → ℝ}
    {pU_prob : ℕ → Fin kU → Ω → ℝ} {τL : ℕ → Fin kL → Ω → ℝ} {τU : ℕ → Fin kU → Ω → ℝ}
    {αStarL αStarU : ℕ → Ω → ℝ} {r s : ℕ} {cL cU c_min boundL boundU : ℝ}
    (hc_min : 0 ≤ c_min) (hcL : c_min ≤ cL) (hcU : c_min ≤ cU)
    (hpL_nn : ∀ t j ω, 0 ≤ pL_prob t j ω) (hpU_nn : ∀ t j ω, 0 ≤ pU_prob t j ω)
    (hpL_sum : ∀ t ω, ∑ j : Fin kL, pL_prob t j ω = 1)
    (hpU_sum : ∀ t ω, ∑ j : Fin kU, pU_prob t j ω = 1)
    (hpL_meas : ∀ t j, Measurable (pL_prob t j)) (hpU_meas : ∀ t j, Measurable (pU_prob t j))
    (hτL_meas : ∀ t ∈ Finset.Ico r s, ∀ j, Measurable (τL t j))
    (hτU_meas : ∀ t ∈ Finset.Ico r s, ∀ j, Measurable (τU t j))
    (hαStarL_meas : ∀ t ∈ Finset.Ico r s, Measurable (αStarL t))
    (hαStarU_meas : ∀ t ∈ Finset.Ico r s, Measurable (αStarU t))
    {BL BU : ℝ}
    (hτL_bdd : ∀ t ∈ Finset.Ico r s, ∀ j ω, τL t j ω ∈ Icc (-BL) (1 + BL))
    (hτU_bdd : ∀ t ∈ Finset.Ico r s, ∀ j ω, τU t j ω ∈ Icc (-BU) (1 + BU))
    (hαStarL_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStarL t ω ∈ Icc (0 : ℝ) 1)
    (hαStarU_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStarU t ω ∈ Icc (0 : ℝ) 1)
    (h_sideL : ((s - r : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ico r s, cL * ∫ ω, ∑ j : Fin kL,
        pL_prob t j ω * (τL t j ω - αStarL t ω) ^ 2 ∂P ≤ boundL)
    (h_sideU : ((s - r : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ico r s, cU * ∫ ω, ∑ j : Fin kU,
        pU_prob t j ω * (τU t j ω - αStarU t ω) ^ 2 ∂P ≤ boundU) :
    let len : ℝ := ((s - r : ℕ) : ℝ)
    len⁻¹ * ∑ t ∈ Finset.Ico r s, (c_min / 2) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        pL_prob t jL ω * pU_prob t jU ω *
          (τL t jL ω + τU t jU ω - (αStarL t ω + αStarU t ω)) ^ 2 ∂P ≤
      boundL + boundU := by
  intro len
  have h_term : ∀ t ∈ Finset.Ico r s, (c_min / 2) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
      pL_prob t jL ω * pU_prob t jU ω *
        (τL t jL ω + τU t jU ω - (αStarL t ω + αStarU t ω)) ^ 2 ∂P ≤
      cL * ∫ ω, ∑ jL : Fin kL, pL_prob t jL ω * (τL t jL ω - αStarL t ω) ^ 2 ∂P +
        cU * ∫ ω, ∑ jU : Fin kU, pU_prob t jU ω * (τU t jU ω - αStarU t ω) ^ 2 ∂P := fun t ht ↦ by
    let fL : Ω → ℝ := fun ω ↦ ∑ jL : Fin kL, pL_prob t jL ω * (τL t jL ω - αStarL t ω) ^ 2
    let fU : Ω → ℝ := fun ω ↦ ∑ jU : Fin kU, pU_prob t jU ω * (τU t jU ω - αStarU t ω) ^ 2
    let fT : Ω → ℝ := fun ω ↦ ∑ jL : Fin kL, ∑ jU : Fin kU, pL_prob t jL ω * pU_prob t jU ω *
      (τL t jL ω + τU t jU ω - (αStarL t ω + αStarU t ω)) ^ 2
    have hfL_int : Integrable (fun ω ↦ cL * fL ω) P :=
      (integrable_prob_sum (hpL_meas t) (fun jL ↦ ((hτL_meas t ht jL).sub
        (hαStarL_meas t ht)).pow_const 2) (hpL_nn t) (hpL_sum t)
        (M := (1 + BL) ^ 2) fun jL ω ↦ ⟨sq_nonneg _, by
          have h1 := hτL_bdd t ht jL ω; have h2 := hαStarL_mem t ht ω
          have hab : |τL t jL ω - αStarL t ω| ≤ 1 + BL :=
            abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hab 2⟩).const_mul cL
    have hfU_int : Integrable (fun ω ↦ cU * fU ω) P :=
      (integrable_prob_sum (hpU_meas t) (fun jU ↦ ((hτU_meas t ht jU).sub
        (hαStarU_meas t ht)).pow_const 2) (hpU_nn t) (hpU_sum t)
        (M := (1 + BU) ^ 2) fun jU ω ↦ ⟨sq_nonneg _, by
          have h1 := hτU_bdd t ht jU ω; have h2 := hαStarU_mem t ht ω
          have hab : |τU t jU ω - αStarU t ω| ≤ 1 + BU :=
            abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hab 2⟩).const_mul cU
    have hfT_int : Integrable (fun ω ↦ (c_min / 2) * fT ω) P :=
      (integrable_jointProb_sum (hpL_meas t) (hpU_meas t) (fun jL jU ↦
        (((hτL_meas t ht jL).add (hτU_meas t ht jU)).sub
          ((hαStarL_meas t ht).add (hαStarU_meas t ht))).pow_const 2) (hpL_nn t) (hpU_nn t)
        (hpL_sum t) (hpU_sum t) (M := (2 + BL + BU) ^ 2) fun jL jU ω ↦
          ⟨sq_nonneg _, by
            have h1L := hτL_bdd t ht jL ω; have h2L := hαStarL_mem t ht ω
            have h1U := hτU_bdd t ht jU ω; have h2U := hαStarU_mem t ht ω
            have hab : |τL t jL ω + τU t jU ω - (αStarL t ω + αStarU t ω)| ≤ 2 + BL + BU :=
              abs_le.mpr ⟨by linarith [h1L.1, h1U.1, h2L.2, h2U.2],
                by linarith [h1L.2, h1U.2, h2L.1, h2U.1]⟩
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hab 2⟩).const_mul (c_min / 2)
    have h_pt : ∀ ω, (c_min / 2) * fT ω ≤ cL * fL ω + cU * fU ω := fun ω ↦ by
      have h1 : fT ω ≤ ∑ jL : Fin kL, ∑ jU : Fin kU, pL_prob t jL ω * pU_prob t jU ω *
          (2 * (τL t jL ω - αStarL t ω) ^ 2 + 2 * (τU t jU ω - αStarU t ω) ^ 2) :=
        Finset.sum_le_sum fun jL _ ↦ Finset.sum_le_sum fun jU _ ↦ mul_le_mul_of_nonneg_left
          (by linarith [sq_nonneg ((τL t jL ω - αStarL t ω) - (τU t jU ω - αStarU t ω))])
          (mul_nonneg (hpL_nn t jL ω) (hpU_nn t jU ω))
      have h2 : ∑ jL : Fin kL, ∑ jU : Fin kU, pL_prob t jL ω * pU_prob t jU ω *
          (2 * (τL t jL ω - αStarL t ω) ^ 2 + 2 * (τU t jU ω - αStarU t ω) ^ 2) =
          2 * fL ω + 2 * fU ω := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hL_sum : ∑ jL : Fin kL, ∑ jU : Fin kU,
            pL_prob t jL ω * pU_prob t jU ω * (2 * (τL t jL ω - αStarL t ω) ^ 2) = 2 * fL ω := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun jL _ ↦ ?_
          rw [show ∑ jU : Fin kU, pL_prob t jL ω * pU_prob t jU ω *
              (2 * (τL t jL ω - αStarL t ω) ^ 2) = (∑ jU : Fin kU, pU_prob t jU ω) *
              (2 * (pL_prob t jL ω * (τL t jL ω - αStarL t ω) ^ 2)) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
          rw [hpU_sum t ω, one_mul]
        have hU_sum : ∑ jL : Fin kL, ∑ jU : Fin kU,
            pL_prob t jL ω * pU_prob t jU ω * (2 * (τU t jU ω - αStarU t ω) ^ 2) = 2 * fU ω := by
          rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun jU _ ↦ ?_
          rw [show ∑ jL : Fin kL, pL_prob t jL ω * pU_prob t jU ω *
              (2 * (τU t jU ω - αStarU t ω) ^ 2) = (∑ jL : Fin kL, pL_prob t jL ω) *
              (2 * (pU_prob t jU ω * (τU t jU ω - αStarU t ω) ^ 2)) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
          rw [hpL_sum t ω, one_mul]
        rw [hL_sum, hU_sum]
      have hfL_nn : 0 ≤ fL ω :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hpL_nn t j ω) (sq_nonneg _)
      have hfU_nn : 0 ≤ fU ω :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hpU_nn t j ω) (sq_nonneg _)
      calc (c_min / 2) * fT ω ≤ (c_min / 2) * (2 * fL ω + 2 * fU ω) :=
            mul_le_mul_of_nonneg_left (h1.trans_eq h2) (div_nonneg hc_min zero_le_two)
        _ = c_min * fL ω + c_min * fU ω := by ring
        _ ≤ cL * fL ω + cU * fU ω :=
            add_le_add (mul_le_mul_of_nonneg_right hcL hfL_nn)
              (mul_le_mul_of_nonneg_right hcU hfU_nn)
    simpa only [integral_const_mul] using
      (integral_mono hfT_int (hfL_int.add hfU_int) h_pt).trans_eq (integral_add hfL_int hfU_int)
  calc len⁻¹ * ∑ t ∈ Finset.Ico r s, (c_min / 2) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
          pL_prob t jL ω * pU_prob t jU ω *
            (τL t jL ω + τU t jU ω - (αStarL t ω + αStarU t ω)) ^ 2 ∂P
      ≤ len⁻¹ * ∑ t ∈ Finset.Ico r s,
          (cL * ∫ ω, ∑ jL : Fin kL, pL_prob t jL ω * (τL t jL ω - αStarL t ω) ^ 2 ∂P +
            cU * ∫ ω, ∑ jU : Fin kU, pU_prob t jU ω * (τU t jU ω - αStarU t ω) ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_term) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = len⁻¹ * ∑ t ∈ Finset.Ico r s,
            cL * ∫ ω, ∑ jL : Fin kL, pL_prob t jL ω * (τL t jL ω - αStarL t ω) ^ 2 ∂P +
          len⁻¹ * ∑ t ∈ Finset.Ico r s,
            cU * ∫ ω, ∑ jU : Fin kU, pU_prob t jU ω * (τU t jU ω - αStarU t ω) ^ 2 ∂P := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ boundL + boundU := add_le_add h_sideL h_sideU

/-- Two-sided finite-sample DtACI total-level MSE bound for unclipped expert levels using the
explicit quadratic-excess constants on `[-γ_max, 1 + γ_max]` and deterministic learning rates. -/
theorem dtaci_total_mse_bound_unclipped {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {kL kU : ℕ} [NeZero kL] [NeZero kU]
    {αL αU : ℝ} {γL α₀L w₀L : Fin kL → ℝ} {γU α₀U w₀U : Fin kU → ℝ} {η₀L η₀U : ℝ} {σ : ℕ → ℝ}
    {QL QU : ℕ → Ω → ℝ → EReal} {sL sU αStarL αStarU : ℕ → Ω → ℝ} {r s : ℕ} (hrs : r < s)
    (hαL : αL ∈ Ioo (0 : ℝ) 1) (hαU : αU ∈ Ioo (0 : ℝ) 1)
    (hw₀L : ∀ j, 0 < w₀L j) (hw₀U : ∀ j, 0 < w₀U j)
    (hw₀L_eq : r = 0 → ∀ i j, w₀L i = w₀L j) (hw₀U_eq : r = 0 → ∀ i j, w₀U i = w₀U j)
    (hα₀L : ∀ j, α₀L j ∈ Icc (-γL j) (1 + γL j)) (hα₀U : ∀ j, α₀U j ∈ Icc (-γU j) (1 + γU j))
    (hγL_pos : ∀ j, 0 < γL j) (hγU_pos : ∀ j, 0 < γU j)
    (hγL_ratio : ∀ (j : ℕ) (hj : j + 1 < kL), γL ⟨j + 1, hj⟩ / γL ⟨j, by omega⟩ ≤ 2)
    (hγU_ratio : ∀ (j : ℕ) (hj : j + 1 < kU), γU ⟨j + 1, hj⟩ / γU ⟨j, by omega⟩ ≤ 2)
    (hγL_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γL ⟨kL - 1, Nat.sub_lt (NeZero.pos kL) Nat.one_pos⟩)
    (hγU_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γU ⟨kU - 1, Nat.sub_lt (NeZero.pos kU) Nat.one_pos⟩)
    (hγL_bot : γL 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStarL t ω - αStarL (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hγU_bot : γU 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStarU t ω - αStarU (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη₀L : η₀L = Real.sqrt ((Real.log ((kL : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq αL γL α₀L w₀L (fun _ ↦ η₀L) σ
        (fun n ↦ QL n ω) (fun n ↦ sL n ω) t ∂P))
    (hη₀U : η₀U = Real.sqrt ((Real.log ((kU : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq αU γU α₀U w₀U (fun _ ↦ η₀U) σ
        (fun n ↦ QU n ω) (fun n ↦ sU n ω) t ∂P))
    (hQL_mono : ∀ t ω, Monotone (QL t ω)) (hQU_mono : ∀ t ω, Monotone (QU t ω))
    (hQL_bot : ∀ t ω, ∀ x < 0, QL t ω x = ⊥) (hQU_bot : ∀ t ω, ∀ x < 0, QU t ω x = ⊥)
    (hQL_top : ∀ t ω, ∀ x > 1, QL t ω x = ⊤) (hQU_top : ∀ t ω, ∀ x > 1, QU t ω x = ⊤)
    (hβL_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (QL t ω) (sL t ω)))
    (hβU_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (QU t ω) (sU t ω)))
    (hαL_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω) (fun n ↦ sL n ω) t j))
    (hαU_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω) (fun n ↦ sU n ω) t j))
    (hαStarL_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStarL t))
    (hαStarU_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStarU t))
    (hαStarL_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStarL t ω ∈ Icc (0 : ℝ) 1)
    (hαStarU_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStarU t ω ∈ Icc (0 : ℝ) 1)
    {pL pU : ℝ} (hpL : 0 < pL) (hpU : 0 < pU)
    (h_quantL : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta (QL t ω') (sL t ω'))
        id P _ ω).real (Iio (αStarL t ω)) = αL)
    (h_quantU : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta (QU t ω') (sU t ω'))
        id P _ ω).real (Iio (αStarU t ω)) = αU)
    (h_densL : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      pL * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (QL t ω') (sL t ω')) id P _ ω).real u)
    (h_densU : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      pU * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (QU t ω') (sU t ω')) id P _ ω).real u) :
    ((s - r : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ico r s,
        (min (min (pL / 4) (min αL (1 - αL) /
            (2 * max (Finset.univ.sup' Finset.univ_nonempty γL) 1)))
          (min (pU / 4) (min αU (1 - αU) /
            (2 * max (Finset.univ.sup' Finset.univ_nonempty γU) 1))) / 2) *
        ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
          dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL n ω) t jL *
            dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU n ω) t jU *
            (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω) (fun n ↦ sL n ω) t jL +
              dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω) (fun n ↦ sU n ω) t jU -
              (αStarL t ω + αStarU t ω)) ^ 2 ∂P ≤
      2 * Real.sqrt ((Real.log ((kL : ℝ) * ((s - r : ℕ) : ℝ)) + 2) / ((s - r : ℕ) : ℝ)) *
          Real.sqrt (((s - r : ℕ) : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.Ico r s,
            dtaciExpectedLossSq αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω)
              (fun n ↦ sL n ω) t ∂P) +
        4 * (1 + Finset.univ.sup' Finset.univ_nonempty γL) ^ 2 *
          Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
            ∫ ω, |αStarL t ω - αStarL (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)) +
      (2 * Real.sqrt ((Real.log ((kU : ℝ) * ((s - r : ℕ) : ℝ)) + 2) / ((s - r : ℕ) : ℝ)) *
          Real.sqrt (((s - r : ℕ) : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.Ico r s,
            dtaciExpectedLossSq αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω)
              (fun n ↦ sU n ω) t ∂P) +
        4 * (1 + Finset.univ.sup' Finset.univ_nonempty γU) ^ 2 *
          Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
            ∫ ω, |αStarU t ω - αStarU (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ))) := by
  let len : ℝ := ((s - r : ℕ) : ℝ)
  let γL_max := Finset.univ.sup' Finset.univ_nonempty γL
  let γU_max := Finset.univ.sup' Finset.univ_nonempty γU
  let c_min : ℝ := min (min (pL / 4) (min αL (1 - αL) / (2 * max γL_max 1)))
    (min (pU / 4) (min αU (1 - αU) / (2 * max γU_max 1)))
  change len⁻¹ * ∑ t ∈ Finset.Ico r s, (c_min / 2) * _ ≤ _
  have hσ_all := sigma_mem_Icc_of_lt hrs hσ
  have hcL : 0 ≤ min (pL / 4) (min αL (1 - αL) / (2 * max γL_max 1)) :=
    le_min (by positivity) (div_nonneg (le_min hαL.1.le (sub_nonneg.mpr hαL.2.le)) (by positivity))
  have hcU : 0 ≤ min (pU / 4) (min αU (1 - αU) / (2 * max γU_max 1)) :=
    le_min (by positivity) (div_nonneg (le_min hαU.1.le (sub_nonneg.mpr hαU.2.le)) (by positivity))
  exact dtaci_total_mse_from_sides (le_min hcL hcU) (min_le_left _ _) (min_le_right _ _)
    (fun t j _ ↦ dtaciProb_nonneg hw₀L hσ_all t j) (fun t j _ ↦ dtaciProb_nonneg hw₀U hσ_all t j)
    (fun t _ ↦ sum_dtaciProb_eq_one hw₀L hσ_all t) (fun t _ ↦ sum_dtaciProb_eq_one hw₀U hσ_all t)
    (fun t j ↦ (dtaciProb_measurable ℱ hβL_meas hαL_meas t j).mono (ℱ.le t) le_rfl)
    (fun t j ↦ (dtaciProb_measurable ℱ hβU_meas hαU_meas t j).mono (ℱ.le t) le_rfl)
    (fun t _ j ↦ (hαL_meas t j).mono (ℱ.le t) le_rfl)
    (fun t _ j ↦ (hαU_meas t j).mono (ℱ.le t) le_rfl)
    (fun t ht ↦ (hαStarL_meas t ht).mono (ℱ.le t) le_rfl)
    (fun t ht ↦ (hαStarU_meas t ht).mono (ℱ.le t) le_rfl)
    (BL := γL_max) (BU := γU_max)
    (fun t _ j ω ↦ by
      have hm := dtaciExpertLevel_mem_Icc (s := fun n ↦ sL n ω) ⟨hαL.1.le, hαL.2.le⟩
        (fun i ↦ (hγL_pos i).le) hα₀L (fun u ↦ hQL_bot u ω) (fun u ↦ hQL_top u ω) t j
      have hle := Finset.le_sup' γL (Finset.mem_univ j)
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩)
    (fun t _ j ω ↦ by
      have hm := dtaciExpertLevel_mem_Icc (s := fun n ↦ sU n ω) ⟨hαU.1.le, hαU.2.le⟩
        (fun i ↦ (hγU_pos i).le) hα₀U (fun u ↦ hQU_bot u ω) (fun u ↦ hQU_top u ω) t j
      have hle := Finset.le_sup' γU (Finset.mem_univ j)
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩)
    hαStarL_mem hαStarU_mem
    (dtaci_onesided_mse_bound_unclipped ℱ hrs hαL hw₀L hw₀L_eq hα₀L hγL_pos hγL_ratio hγL_top
      hγL_bot hσ hη₀L hQL_mono hQL_bot hQL_top hβL_meas hαL_meas hαStarL_meas hαStarL_mem
      hpL h_quantL h_densL).1
    (dtaci_onesided_mse_bound_unclipped ℱ hrs hαU hw₀U hw₀U_eq hα₀U hγU_pos hγU_ratio hγU_top
      hγU_bot hσ hη₀U hQU_mono hQU_bot hQU_top hβU_meas hαU_meas hαStarU_meas hαStarU_mem
      hpU h_quantU h_densU).1

/-- Two-sided finite-sample DtACI total-level MSE bound for `[0, 1]`-clipped expert levels,
achieving the sharp constant `p_min / 4`. -/
theorem dtaci_total_mse_bound_clipped {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {kL kU : ℕ} [NeZero kL] [NeZero kU]
    {αL αU : ℝ} {γL α₀L w₀L : Fin kL → ℝ} {γU α₀U w₀U : Fin kU → ℝ} {η₀L η₀U : ℝ} {σ : ℕ → ℝ}
    {QL QU : ℕ → Ω → ℝ → EReal} {sL sU αStarL αStarU : ℕ → Ω → ℝ} {r s : ℕ} (hrs : r < s)
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1)
    (hw₀L : ∀ j, 0 < w₀L j) (hw₀U : ∀ j, 0 < w₀U j)
    (hw₀L_eq : r = 0 → ∀ i j, w₀L i = w₀L j) (hw₀U_eq : r = 0 → ∀ i j, w₀U i = w₀U j)
    (hα₀L : ∀ j, α₀L j ∈ Icc (-γL j) (1 + γL j)) (hα₀U : ∀ j, α₀U j ∈ Icc (-γU j) (1 + γU j))
    (hγL_pos : ∀ j, 0 < γL j) (hγU_pos : ∀ j, 0 < γU j)
    (hγL_ratio : ∀ (j : ℕ) (hj : j + 1 < kL), γL ⟨j + 1, hj⟩ / γL ⟨j, by omega⟩ ≤ 2)
    (hγU_ratio : ∀ (j : ℕ) (hj : j + 1 < kU), γU ⟨j + 1, hj⟩ / γU ⟨j, by omega⟩ ≤ 2)
    (hγL_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γL ⟨kL - 1, Nat.sub_lt (NeZero.pos kL) Nat.one_pos⟩)
    (hγU_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γU ⟨kU - 1, Nat.sub_lt (NeZero.pos kU) Nat.one_pos⟩)
    (hγL_bot : γL 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStarL t ω - αStarL (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hγU_bot : γU 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStarU t ω - αStarU (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη₀L : η₀L = Real.sqrt ((Real.log ((kL : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq αL γL α₀L w₀L (fun _ ↦ η₀L) σ
        (fun n ↦ QL n ω) (fun n ↦ sL n ω) t ∂P))
    (hη₀U : η₀U = Real.sqrt ((Real.log ((kU : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq αU γU α₀U w₀U (fun _ ↦ η₀U) σ
        (fun n ↦ QU n ω) (fun n ↦ sU n ω) t ∂P))
    (hQL_mono : ∀ t ω, Monotone (QL t ω)) (hQU_mono : ∀ t ω, Monotone (QU t ω))
    (hQL_bot : ∀ t ω, ∀ x < 0, QL t ω x = ⊥) (hQU_bot : ∀ t ω, ∀ x < 0, QU t ω x = ⊥)
    (hQL_top : ∀ t ω, ∀ x > 1, QL t ω x = ⊤) (hQU_top : ∀ t ω, ∀ x > 1, QU t ω x = ⊤)
    (hβL_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (QL t ω) (sL t ω)))
    (hβU_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (QU t ω) (sU t ω)))
    (hαL_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω) (fun n ↦ sL n ω) t j))
    (hαU_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω) (fun n ↦ sU n ω) t j))
    (hαStarL_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStarL t))
    (hαStarU_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStarU t))
    (hαStarL_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStarL t ω ∈ Icc (0 : ℝ) 1)
    (hαStarU_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStarU t ω ∈ Icc (0 : ℝ) 1)
    {pL pU : ℝ} (hpL : 0 < pL) (hpU : 0 < pU)
    (h_quantL : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta (QL t ω') (sL t ω'))
        id P _ ω).real (Iio (αStarL t ω)) = αL)
    (h_quantU : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta (QU t ω') (sU t ω'))
        id P _ ω).real (Iio (αStarU t ω)) = αU)
    (h_densL : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      pL * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (QL t ω') (sL t ω')) id P _ ω).real u)
    (h_densU : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      pU * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (QU t ω') (sU t ω')) id P _ ω).real u) :
    ((s - r : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ico r s, (min pL pU / 4) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL n ω) t jL *
          dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU n ω) t jU *
          (clipUnitLevel (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω) (fun n ↦ sL n ω) t jL) +
            clipUnitLevel (dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω) (fun n ↦ sU n ω) t jU) -
            (αStarL t ω + αStarU t ω)) ^ 2 ∂P ≤
      2 * Real.sqrt ((Real.log ((kL : ℝ) * ((s - r : ℕ) : ℝ)) + 2) / ((s - r : ℕ) : ℝ)) *
          Real.sqrt (((s - r : ℕ) : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.Ico r s,
            dtaciExpectedLossSq αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω)
              (fun n ↦ sL n ω) t ∂P) +
        4 * (1 + Finset.univ.sup' Finset.univ_nonempty γL) ^ 2 *
          Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
            ∫ ω, |αStarL t ω - αStarL (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)) +
      (2 * Real.sqrt ((Real.log ((kU : ℝ) * ((s - r : ℕ) : ℝ)) + 2) / ((s - r : ℕ) : ℝ)) *
          Real.sqrt (((s - r : ℕ) : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.Ico r s,
            dtaciExpectedLossSq αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω)
              (fun n ↦ sU n ω) t ∂P) +
        4 * (1 + Finset.univ.sup' Finset.univ_nonempty γU) ^ 2 *
          Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
            ∫ ω, |αStarU t ω - αStarU (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ))) := by
  let len : ℝ := ((s - r : ℕ) : ℝ)
  let γL_max := Finset.univ.sup' Finset.univ_nonempty γL
  let γU_max := Finset.univ.sup' Finset.univ_nonempty γU
  let p_min : ℝ := min pL pU
  change len⁻¹ * ∑ t ∈ Finset.Ico r s, (p_min / 4) * _ ≤ _
  have hσ_all := sigma_mem_Icc_of_lt hrs hσ
  rw [show p_min / 4 = p_min / 2 / 2 by ring]
  let pL_prob : ℕ → Fin kL → Ω → ℝ := fun t j ω ↦
    dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL n ω) t j
  let pU_prob : ℕ → Fin kU → Ω → ℝ := fun t j ω ↦
    dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU n ω) t j
  let clipL : ℕ → Fin kL → Ω → ℝ := fun t j ω ↦
    clipUnitLevel (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω) (fun n ↦ sL n ω) t j)
  let clipU : ℕ → Fin kU → Ω → ℝ := fun t j ω ↦
    clipUnitLevel (dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω) (fun n ↦ sU n ω) t j)
  exact dtaci_total_mse_from_sides (pL_prob := pL_prob) (pU_prob := pU_prob)
    (τL := clipL) (τU := clipU) (cL := pL / 2) (cU := pU / 2) (c_min := p_min / 2)
    (by positivity) (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    (fun t j _ ↦ dtaciProb_nonneg hw₀L hσ_all t j) (fun t j _ ↦ dtaciProb_nonneg hw₀U hσ_all t j)
    (fun t _ ↦ sum_dtaciProb_eq_one hw₀L hσ_all t) (fun t _ ↦ sum_dtaciProb_eq_one hw₀U hσ_all t)
    (fun t j ↦ (dtaciProb_measurable ℱ hβL_meas hαL_meas t j).mono (ℱ.le t) le_rfl)
    (fun t j ↦ (dtaciProb_measurable ℱ hβU_meas hαU_meas t j).mono (ℱ.le t) le_rfl)
    (fun t _ j ↦ by simp_rw [clipL, clipUnitLevel_apply]; exact (((hαL_meas t j).mono (ℱ.le t)
      le_rfl).max measurable_const).min measurable_const)
    (fun t _ j ↦ by simp_rw [clipU, clipUnitLevel_apply]; exact (((hαU_meas t j).mono (ℱ.le t)
      le_rfl).max measurable_const).min measurable_const)
    (fun t ht ↦ (hαStarL_meas t ht).mono (ℱ.le t) le_rfl)
    (fun t ht ↦ (hαStarU_meas t ht).mono (ℱ.le t) le_rfl) (BL := 0) (BU := 0)
    (fun _ _ _ ω ↦ by simp [clipL]) (fun _ _ _ ω ↦ by simp [clipU]) hαStarL_mem hαStarU_mem
    (dtaci_onesided_mse_bound_clipped ℱ hrs hαL hw₀L hw₀L_eq hα₀L hγL_pos hγL_ratio hγL_top
      hγL_bot hσ hη₀L hQL_mono hQL_bot hQL_top hβL_meas hαL_meas hαStarL_meas hαStarL_mem
      hpL h_quantL h_densL).1
    (dtaci_onesided_mse_bound_clipped ℱ hrs hαU hw₀U hw₀U_eq hα₀U hγU_pos hγU_ratio hγU_top
      hγU_bot hσ hη₀U hQU_mono hQU_bot hQU_top hβU_meas hαU_meas hαStarU_meas hαStarU_mem
      hpU h_quantU h_densU).1

end Papers.arxiv_2606_18199
