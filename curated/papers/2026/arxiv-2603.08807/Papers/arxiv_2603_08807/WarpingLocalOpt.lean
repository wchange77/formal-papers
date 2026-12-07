module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Time warping with Hellinger
   elasticity", arXiv:2603.08807 (v1), https://arxiv.org/abs/2603.08807. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2603_08807.Defs

/-!
# Local Optimality of Warping Parametrizations

This module formalizes Propositions 8 and 9 from Section 4 (`\label{algorithm}`, lines 273–319)
of Yuly Billig, *"Time warping with Hellinger elasticity"* (`arXiv:2603.08807v1`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2603_08807.integral_sqrt_deriv_le`,
  `Papers.arxiv_2603_08807.integral_sqrt_deriv_sq_le`,
  `Papers.arxiv_2603_08807.integral_sqrt_deriv_eq_iff_deriv_const`,
  `Papers.arxiv_2603_08807.integral_sqrt_deriv_eq_iff_linear`: Cauchy-Schwarz bound and
  equality characterization for $\int_a^b \sqrt{\alpha'(\tau)} \, d\tau$.
* `Papers.arxiv_2603_08807.linearParametrization`,
  `Papers.arxiv_2603_08807.linear_parametrization_optimal`,
  `Papers.arxiv_2603_08807.linear_parametrization_attains_bound`,
  `linear_parametrization_optimal_inter`: Proposition 8, establishing optimality and linearity
  of $\alpha$ on the overlap interval
  $[a, b] = [\tau_i, \tau_{i+1}] \cap [t_j, t_{j+1}]$.
* `Papers.arxiv_2603_08807.weighted_cauchy_schwarz_sq`,
  `Papers.arxiv_2603_08807.weighted_cauchy_schwarz_sqrt`,
  `Papers.arxiv_2603_08807.caseBOptimalSlope`,
  `Papers.arxiv_2603_08807.caseB_optimal_integral_le`: Proposition 9,
  weighted Cauchy-Schwarz inequality on $\mathbb{R}^k$ and optimal piecewise linear slopes when
  matching $g_j, \dots, g_{j+k-1}$ to $f_i$ on $[t_j, t_{j+k}]$.

## Source correspondence

* Section 4, Proposition 8 (`\label{linear}`, lines 273–289): `integral_sqrt_deriv_sq_le`,
  `integral_sqrt_deriv_le`, `integral_sqrt_deriv_eq_iff_deriv_const`,
  `integral_sqrt_deriv_eq_iff_linear`, `linear_parametrization_optimal`,
  `linear_parametrization_attains_bound`, `linear_parametrization_optimal_inter`.
* Section 4, Proposition 9 (`\label{caseB}`, lines 291–319): `weighted_cauchy_schwarz_sq`,
  `weighted_cauchy_schwarz_sqrt`, `caseBOptimalSlope`, `caseB_optimal_slope_proportional`,
  `caseB_optimal_slopes_nonneg`, `caseB_optimal_slopes_sum`, `caseB_optimal_slopes_attain`,
  `caseB_optimal_integral_le`.
-/

public section

namespace Papers.arxiv_2603_08807

open MeasureTheory intervalIntegral

/-! ### Optimality of Linear Parametrization on a Subinterval -/

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ τ ∈ Set.Ioo a b, f τ = g τ) :
    ∫ τ in a..b, f τ = ∫ τ in a..b, g τ := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h

private lemma integral_deriv_within_Icc_eq_sub {a b : ℝ} (hab : a ≤ b) {α α' : ℝ → ℝ}
    (hcont' : ContinuousOn α' (Set.Icc a b))
    (hderiv : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt α (α' τ) (Set.Icc a b) τ) :
    ∫ τ in a..b, α' τ = α b - α a := by
  have hcont : ContinuousOn α (Set.Icc a b) := fun τ hτ => (hderiv τ hτ).continuousWithinAt
  have hderiv_Ioo : ∀ τ ∈ Set.Ioo a b, HasDerivAt α (α' τ) τ := fun τ hτ =>
    (hderiv τ (Set.Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv_Ioo
    (hcont'.intervalIntegrable_of_Icc hab)

private lemma continuousOn_eq_zero_of_integral_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hnonneg : ∀ τ ∈ Set.Icc a b, 0 ≤ f τ)
    (hint : ∫ τ in a..b, f τ = 0) : ∀ τ ∈ Set.Icc a b, f τ = 0 := by
  intro τ hτ; by_contra hne
  have hpos : 0 < f τ := lt_of_le_of_ne (hnonneg τ hτ) (Ne.symm hne)
  linarith [intervalIntegral.integral_pos hab hcont
    (fun u hu => hnonneg u (Set.Ioc_subset_Icc_self hu)) ⟨τ, hτ, hpos⟩]

private lemma integral_sq_sqrt_sub_identity {a b : ℝ} (hab : a < b) {α α' : ℝ → ℝ}
    (hcont' : ContinuousOn α' (Set.Icc a b))
    (hderiv : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt α (α' τ) (Set.Icc a b) τ)
    (hnonneg : ∀ τ ∈ Set.Icc a b, 0 ≤ α' τ) :
    let k := (α b - α a) / (b - a)
    ∫ τ in a..b, (Real.sqrt (α' τ) - Real.sqrt k) ^ 2 =
      2 * Real.sqrt k *
        (Real.sqrt ((b - a) * (α b - α a)) - ∫ τ in a..b, Real.sqrt (α' τ)) := by
  intro k
  have hba : 0 < b - a := sub_pos.mpr hab
  have hftc : ∫ τ in a..b, α' τ = α b - α a :=
    integral_deriv_within_Icc_eq_sub hab.le hcont' hderiv
  have hsub_nonneg : 0 ≤ α b - α a := by
    rw [← hftc]; exact intervalIntegral.integral_nonneg hab.le hnonneg
  have hk_nonneg : 0 ≤ k := div_nonneg hsub_nonneg hba.le
  have hint_α' : IntervalIntegrable α' volume a b := hcont'.intervalIntegrable_of_Icc hab.le
  have hint_sqrt : IntervalIntegrable (fun τ => Real.sqrt (α' τ)) volume a b :=
    (Real.continuous_sqrt.comp_continuousOn hcont').intervalIntegrable_of_Icc hab.le
  have hcongr :
      ∫ τ in a..b, (Real.sqrt (α' τ) - Real.sqrt k) ^ 2 =
        ∫ τ in a..b, ((α' τ - 2 * Real.sqrt k * Real.sqrt (α' τ)) + k) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le hab.le] at hτ
    calc (Real.sqrt (α' τ) - Real.sqrt k) ^ 2
      _ = Real.sqrt (α' τ) ^ 2 - 2 * Real.sqrt k * Real.sqrt (α' τ) + Real.sqrt k ^ 2 := by ring
      _ = (α' τ - 2 * Real.sqrt k * Real.sqrt (α' τ)) + k := by
        rw [Real.sq_sqrt (hnonneg τ hτ), Real.sq_sqrt hk_nonneg]
  rw [hcongr,
    intervalIntegral.integral_add
      (hint_α'.sub (hint_sqrt.const_mul (2 * Real.sqrt k))) intervalIntegrable_const,
    intervalIntegral.integral_sub hint_α' (hint_sqrt.const_mul (2 * Real.sqrt k)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hftc]
  have hbk : (b - a) * k = α b - α a := mul_div_cancel₀ (α b - α a) hba.ne'
  have hsqrt_prod : Real.sqrt k * Real.sqrt ((b - a) * (α b - α a)) = α b - α a := by
    rw [← Real.sqrt_mul hk_nonneg]
    have hprod : k * ((b - a) * (α b - α a)) = (α b - α a) ^ 2 := by
      dsimp [k]; field_simp [hba.ne']
    rw [hprod, Real.sqrt_sq hsub_nonneg]
  calc α b - α a - 2 * Real.sqrt k * (∫ x in a..b, Real.sqrt (α' x)) + (b - a) * k
    _ = 2 * (α b - α a) - 2 * Real.sqrt k * (∫ x in a..b, Real.sqrt (α' x)) := by rw [hbk]; ring
    _ = 2 * (Real.sqrt k * Real.sqrt ((b - a) * (α b - α a))) -
          2 * Real.sqrt k * (∫ x in a..b, Real.sqrt (α' x)) := by rw [hsqrt_prod]
    _ = 2 * Real.sqrt k * (Real.sqrt ((b - a) * (α b - α a)) - ∫ x in a..b, Real.sqrt (α' x)) := by
      ring

/-- Cauchy-Schwarz integral bound for a $C^1$ parametrization $\alpha$ on $[a, b]$ with
nonnegative derivative:
$$\int_a^b \sqrt{\alpha'(\tau)} \, d\tau \le \sqrt{(b - a)(\alpha(b) - \alpha(a))}.$$ -/
theorem integral_sqrt_deriv_le {a b : ℝ} (hab : a ≤ b) {α α' : ℝ → ℝ}
    (hcont' : ContinuousOn α' (Set.Icc a b))
    (hderiv : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt α (α' τ) (Set.Icc a b) τ)
    (hnonneg : ∀ τ ∈ Set.Icc a b, 0 ≤ α' τ) :
    ∫ τ in a..b, Real.sqrt (α' τ) ≤ Real.sqrt ((b - a) * (α b - α a)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have hftc := integral_deriv_within_Icc_eq_sub hab hcont' hderiv
    have hsub_nonneg : 0 ≤ α b - α a := by
      rw [← hftc]; exact intervalIntegral.integral_nonneg hab hnonneg
    rcases eq_or_lt_of_le hsub_nonneg with hzero | hpos
    · have hα'_zero :=
        continuousOn_eq_zero_of_integral_eq_zero hlt hcont' hnonneg (hftc.trans hzero.symm)
      have hint_zero : ∫ τ in a..b, Real.sqrt (α' τ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun τ hτ => by
          rw [Set.uIcc_of_le hab] at hτ; simp [hα'_zero τ hτ]), intervalIntegral.integral_zero]
      rw [hint_zero, ← hzero, mul_zero, Real.sqrt_zero]
    · have hsqrt_k_pos : 0 < 2 * Real.sqrt ((α b - α a) / (b - a)) :=
        mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hpos hba))
      have hid := integral_sq_sqrt_sub_identity hlt hcont' hderiv hnonneg
      have hsq_nonneg :
          0 ≤ ∫ τ in a..b, (Real.sqrt (α' τ) - Real.sqrt ((α b - α a) / (b - a))) ^ 2 :=
        intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
      rw [hid] at hsq_nonneg
      linarith [nonneg_of_mul_nonneg_right hsq_nonneg hsqrt_k_pos]

/-- Squared Cauchy-Schwarz integral bound for a $C^1$ parametrization $\alpha$ on $[a, b]$ with
nonnegative derivative:
$$\left(\int_a^b \sqrt{\alpha'(\tau)} \, d\tau\right)^2 \le (b - a)(\alpha(b) - \alpha(a)).$$ -/
theorem integral_sqrt_deriv_sq_le {a b : ℝ} (hab : a ≤ b) {α α' : ℝ → ℝ}
    (hcont' : ContinuousOn α' (Set.Icc a b))
    (hderiv : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt α (α' τ) (Set.Icc a b) τ)
    (hnonneg : ∀ τ ∈ Set.Icc a b, 0 ≤ α' τ) :
    (∫ τ in a..b, Real.sqrt (α' τ)) ^ 2 ≤ (b - a) * (α b - α a) := by
  have hle := integral_sqrt_deriv_le hab hcont' hderiv hnonneg
  have hint_nonneg : 0 ≤ ∫ τ in a..b, Real.sqrt (α' τ) :=
    intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _)
  have hftc := integral_deriv_within_Icc_eq_sub hab hcont' hderiv
  have hsub_nonneg : 0 ≤ α b - α a := by
    rw [← hftc]; exact intervalIntegral.integral_nonneg hab hnonneg
  calc (∫ τ in a..b, Real.sqrt (α' τ)) ^ 2
    _ ≤ (Real.sqrt ((b - a) * (α b - α a))) ^ 2 := pow_le_pow_left₀ hint_nonneg hle 2
    _ = (b - a) * (α b - α a) := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hab) hsub_nonneg)

/-- Equality holds in the Cauchy-Schwarz integral bound on $[a, b]$ ($a < b$) if and only if
$\alpha'(\tau) = \frac{\alpha(b) - \alpha(a)}{b - a}$ is constant on $[a, b]$. -/
theorem integral_sqrt_deriv_eq_iff_deriv_const {a b : ℝ} (hab : a < b) {α α' : ℝ → ℝ}
    (hcont' : ContinuousOn α' (Set.Icc a b))
    (hderiv : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt α (α' τ) (Set.Icc a b) τ)
    (hnonneg : ∀ τ ∈ Set.Icc a b, 0 ≤ α' τ) :
    ∫ τ in a..b, Real.sqrt (α' τ) = Real.sqrt ((b - a) * (α b - α a)) ↔
      ∀ τ ∈ Set.Icc a b, α' τ = (α b - α a) / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hftc := integral_deriv_within_Icc_eq_sub hab.le hcont' hderiv
  have hsub_nonneg : 0 ≤ α b - α a := by
    rw [← hftc]; exact intervalIntegral.integral_nonneg hab.le hnonneg
  let k := (α b - α a) / (b - a)
  have hk_nonneg : 0 ≤ k := div_nonneg hsub_nonneg hba.le
  constructor
  · intro heq τ hτ
    rcases eq_or_lt_of_le hsub_nonneg with hzero | _
    · have hα'_zero :=
        continuousOn_eq_zero_of_integral_eq_zero hab hcont' hnonneg (hftc.trans hzero.symm)
      rw [hα'_zero τ hτ, ← hzero, zero_div]
    · have hid := integral_sq_sqrt_sub_identity hab hcont' hderiv hnonneg
      dsimp only at hid; rw [heq, sub_self, mul_zero] at hid
      have hcont_sq :
          ContinuousOn (fun u => (Real.sqrt (α' u) - Real.sqrt k) ^ 2) (Set.Icc a b) :=
        ((Real.continuous_sqrt.comp_continuousOn hcont').sub continuousOn_const).pow 2
      have hzero_sq :=
        continuousOn_eq_zero_of_integral_eq_zero hab hcont_sq (fun _ _ => sq_nonneg _) hid τ hτ
      have hsqrt_eq := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero_sq)
      calc α' τ
        _ = (Real.sqrt (α' τ)) ^ 2 := (Real.sq_sqrt (hnonneg τ hτ)).symm
        _ = k := by rw [hsqrt_eq, Real.sq_sqrt hk_nonneg]
  · intro hconst
    have hcongr : ∫ τ in a..b, Real.sqrt (α' τ) = ∫ _ in a..b, Real.sqrt k := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le hab.le] at hτ; rw [hconst τ hτ]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    calc (b - a) * Real.sqrt k
      _ = Real.sqrt ((b - a) ^ 2) * Real.sqrt k := by rw [Real.sqrt_sq hba.le]
      _ = Real.sqrt ((b - a) ^ 2 * k) := (Real.sqrt_mul (sq_nonneg _) k).symm
      _ = Real.sqrt ((b - a) * (α b - α a)) := by congr 1; dsimp [k]; field_simp [hba.ne']

/-- The linear parametrization
$\alpha_{\mathrm{lin}}(\tau) = \alpha_a + \frac{\alpha_b - \alpha_a}{b - a}(\tau - a)$
connecting $(a, \alpha_a)$ to $(b, \alpha_b)$ on $[a, b]$. -/
noncomputable def linearParametrization (a b αa αb : ℝ) (τ : ℝ) : ℝ :=
  αa + (αb - αa) / (b - a) * (τ - a)

/-- Unfolding lemma for `linearParametrization`. -/
theorem linearParametrization_def (a b αa αb τ : ℝ) :
    linearParametrization a b αa αb τ = αa + (αb - αa) / (b - a) * (τ - a) := by rfl

/-- Evaluating `linearParametrization` at the left endpoint `a` gives `αa`. -/
@[simp]
theorem linearParametrization_left (a b αa αb : ℝ) :
    linearParametrization a b αa αb a = αa := by
  rw [linearParametrization_def]; simp

/-- Evaluating `linearParametrization` at the right endpoint `b` (for `a < b`) gives `αb`. -/
theorem linearParametrization_right {a b : ℝ} (hab : a < b) (αa αb : ℝ) :
    linearParametrization a b αa αb b = αb := by
  rw [linearParametrization_def, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; ring

/-- Derivative of `linearParametrization` at any point $\tau \in \mathbb{R}$. -/
theorem hasDerivAt_linearParametrization (a b αa αb τ : ℝ) :
    HasDerivAt (linearParametrization a b αa αb) ((αb - αa) / (b - a)) τ := by
  have heq : linearParametrization a b αa αb =
      fun u => αa + (αb - αa) / (b - a) * (u - a) :=
    funext (linearParametrization_def a b αa αb)
  rw [heq]
  simpa using (((hasDerivAt_id τ).sub_const a).const_mul ((αb - αa) / (b - a))).const_add αa

/-- For `a < b` and `αa < αb`, `linearParametrization` maps `(a, b)` into `(αa, αb)`. -/
theorem linearParametrization_mem_Ioo {a b αa αb : ℝ} (hab : a < b) (hα : αa < αb)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo a b) :
    linearParametrization a b αa αb τ ∈ Set.Ioo αa αb := by
  have hk_pos : 0 < (αb - αa) / (b - a) := div_pos (sub_pos.mpr hα) (sub_pos.mpr hab)
  constructor
  · rw [linearParametrization_def]; linarith [mul_pos hk_pos (sub_pos.mpr hτ.1)]
  · calc
      linearParametrization a b αa αb τ < linearParametrization a b αa αb b := by
        rw [linearParametrization_def, linearParametrization_def]
        linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hτ.2 a) hk_pos]
      _ = αb := linearParametrization_right hab αa αb

/-- Optimality of linear parametrization on $[a, b] = [\tau_i, \tau_{i+1}] \cap [t_j, t_{j+1}]$:
for any $C^1$ parametrization $\alpha$ on $[a, b]$ mapping $(a, b)$ into $[s_i, s_{i+1})$ with
$[a, b] \subseteq [t_j, t_{j+1}]$ and $C(f_i, g_j) \ge 0$,
$$\int_a^b C(f(\alpha(\tau)), g(\tau)) \sqrt{\alpha'(\tau)} \, d\tau
  \le C(f_i, g_j) \sqrt{(b - a)(\alpha(b) - \alpha(a))}.$$ -/
theorem linear_parametrization_optimal {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    {i j : ℕ} (hi : i < n) (hj : j < m) {a b : ℝ} (hab : a ≤ b)
    (ha_t : tsG.grid.pt j ≤ a) (hb_t : b ≤ tsG.grid.pt (j + 1)) {α α' : ℝ → ℝ}
    (hcont' : ContinuousOn α' (Set.Icc a b))
    (hderiv : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt α (α' τ) (Set.Icc a b) τ)
    (hnonneg : ∀ τ ∈ Set.Icc a b, 0 ≤ α' τ)
    (hα_range : ∀ τ ∈ Set.Ioo a b, α τ ∈ Set.Ico (tsF.grid.pt i) (tsF.grid.pt (i + 1)))
    (hC : 0 ≤ C (tsF.valAt i) (tsG.valAt j)) :
    ∫ τ in a..b, C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α' τ) ≤
      C (tsF.valAt i) (tsG.valAt j) * Real.sqrt ((b - a) * (α b - α a)) := by
  have hcongr : ∫ τ in a..b, C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α' τ) =
      C (tsF.valAt i) (tsG.valAt j) * ∫ τ in a..b, Real.sqrt (α' τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo hab fun τ hτ => ?_
    rw [tsF.eval_of_mem_Ico_pt hi (hα_range τ hτ),
      tsG.eval_of_mem_Ioo_pt hj ⟨lt_of_le_of_lt ha_t hτ.1, lt_of_lt_of_le hτ.2 hb_t⟩]
  rw [hcongr]
  exact mul_le_mul_of_nonneg_left (integral_sqrt_deriv_le hab hcont' hderiv hnonneg) hC

/-- The linear parametrization $\alpha_{\mathrm{lin}}$ on $[a, b] \subseteq [t_j, t_{j+1}]$ with
$s_i \le \alpha_a < \alpha_b \le s_{i+1}$ attains the upper bound
$C(f_i, g_j) \sqrt{(b - a)(\alpha_b - \alpha_a)}$. -/
theorem linear_parametrization_attains_bound {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    {i j : ℕ} (hi : i < n) (hj : j < m) {a b αa αb : ℝ} (hab : a < b) (hα : αa < αb)
    (ha_t : tsG.grid.pt j ≤ a) (hb_t : b ≤ tsG.grid.pt (j + 1))
    (hαa : tsF.grid.pt i ≤ αa) (hαb : αb ≤ tsF.grid.pt (i + 1)) :
    let k := (αb - αa) / (b - a)
    ∫ τ in a..b, C (tsF.eval (linearParametrization a b αa αb τ)) (tsG.eval τ) * Real.sqrt k =
      C (tsF.valAt i) (tsG.valAt j) * Real.sqrt ((b - a) * (αb - αa)) := by
  intro k
  have hcongr :
      ∫ τ in a..b, C (tsF.eval (linearParametrization a b αa αb τ)) (tsG.eval τ) * Real.sqrt k =
        C (tsF.valAt i) (tsG.valAt j) * ∫ _ in a..b, Real.sqrt k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo hab.le fun τ hτ => ?_
    have hα_mem := linearParametrization_mem_Ioo hab hα hτ
    rw [tsF.eval_of_mem_Ioo_pt hi ⟨lt_of_le_of_lt hαa hα_mem.1, lt_of_lt_of_le hα_mem.2 hαb⟩,
      tsG.eval_of_mem_Ioo_pt hj ⟨lt_of_le_of_lt ha_t hτ.1, lt_of_lt_of_le hτ.2 hb_t⟩]
  rw [hcongr]
  have hderiv : ∀ τ ∈ Set.Icc a b,
      HasDerivWithinAt (linearParametrization a b αa αb) k (Set.Icc a b) τ :=
    fun τ _ => (hasDerivAt_linearParametrization a b αa αb τ).hasDerivWithinAt
  have hk_nonneg : 0 ≤ k := div_nonneg (sub_pos.mpr hα).le (sub_pos.mpr hab).le
  have heq := (integral_sqrt_deriv_eq_iff_deriv_const hab continuousOn_const hderiv
    (fun _ _ => hk_nonneg)).mpr (fun _ _ => by
      dsimp [k]; rw [linearParametrization_left, linearParametrization_right hab])
  rw [heq, linearParametrization_left, linearParametrization_right hab]

/-- Equality holds in the Cauchy-Schwarz integral bound on $[a, b]$ ($a < b$) if and only if
$\alpha(\tau) = \alpha(a) + \frac{\alpha(b) - \alpha(a)}{b - a}(\tau - a)$ is linear on $[a, b]$. -/
theorem integral_sqrt_deriv_eq_iff_linear {a b : ℝ} (hab : a < b) {α α' : ℝ → ℝ}
    (hcont' : ContinuousOn α' (Set.Icc a b))
    (hderiv : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt α (α' τ) (Set.Icc a b) τ)
    (hnonneg : ∀ τ ∈ Set.Icc a b, 0 ≤ α' τ) :
    ∫ τ in a..b, Real.sqrt (α' τ) = Real.sqrt ((b - a) * (α b - α a)) ↔
      ∀ τ ∈ Set.Icc a b, α τ = linearParametrization a b (α a) (α b) τ := by
  rw [integral_sqrt_deriv_eq_iff_deriv_const hab hcont' hderiv hnonneg]
  let k := (α b - α a) / (b - a)
  constructor
  · intro hconst τ hτ
    have hftc : ∫ u in a..τ, α' u = α τ - α a := integral_deriv_within_Icc_eq_sub hτ.1
      (hcont'.mono (Set.Icc_subset_Icc_right hτ.2))
      (fun u hu => (hderiv u ⟨hu.1, hu.2.trans hτ.2⟩).mono (Set.Icc_subset_Icc_right hτ.2))
    have hcongr : ∫ u in a..τ, α' u = ∫ _ in a..τ, k := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hτ.1] at hu; exact hconst u ⟨hu.1, hu.2.trans hτ.2⟩
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul] at hftc
    rw [linearParametrization_def]; dsimp [k] at hftc ⊢; linarith
  · intro hlin τ hτ
    have hlin_deriv : HasDerivWithinAt (linearParametrization a b (α a) (α b)) k
        (Set.Icc a b) τ := (hasDerivAt_linearParametrization a b (α a) (α b) τ).hasDerivWithinAt
    have hα_deriv := hlin_deriv.congr (fun u hu => hlin u hu) (hlin τ hτ)
    exact (uniqueDiffOn_Icc hab τ hτ).eq_deriv (Set.Icc a b) (hderiv τ hτ) hα_deriv

/-- Intersection formulation of Proposition 8 for $\alpha \in \mathrm{Diff}([0, 1])$:
with $\alpha(\tau_i) = s_i$, $\alpha(\tau_{i+1}) = s_{i+1}$, and
$[a, b] = [\tau_i, \tau_{i+1}] \cap [t_j, t_{j+1}]$ ($a \le b$), the Hellinger similarity
integral on $[a, b]$ is bounded by $C(f_i, g_j)\sqrt{(b - a)(\alpha(b) - \alpha(a))}$ when
$C(f_i, g_j) \ge 0$, and for $a < b$ with $C(f_i, g_j) > 0$, equality holds if and only if
$\alpha$ is linear on $[a, b]$. -/
theorem linear_parametrization_optimal_inter {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (α : Diff01) {i j : ℕ} (hi : i < n) (hj : j < m) {τi τi1 : ℝ}
    (hαi : α τi = tsF.grid.pt i) (hαi1 : α τi1 = tsF.grid.pt (i + 1))
    (hab : max τi (tsG.grid.pt j) ≤ min τi1 (tsG.grid.pt (j + 1))) :
    let a := max τi (tsG.grid.pt j)
    let b := min τi1 (tsG.grid.pt (j + 1))
    Set.Icc a b = Set.Icc τi τi1 ∩ Set.Icc (tsG.grid.pt j) (tsG.grid.pt (j + 1)) ∧
    (0 ≤ C (tsF.valAt i) (tsG.valAt j) →
      ∫ τ in a..b, C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α.deriv01 τ) ≤
        C (tsF.valAt i) (tsG.valAt j) * Real.sqrt ((b - a) * (α b - α a))) ∧
    (a < b → 0 < C (tsF.valAt i) (tsG.valAt j) →
      (∫ τ in a..b, C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α.deriv01 τ) =
        C (tsF.valAt i) (tsG.valAt j) * Real.sqrt ((b - a) * (α b - α a)) ↔
          ∀ τ ∈ Set.Icc a b, α τ = linearParametrization a b (α a) (α b) τ)) := by
  intro a b
  have hτi_mem : τi ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← α.mem_Icc_iff, hαi]; exact tsF.grid.pt_mem_Icc i
  have hτi1_mem : τi1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← α.mem_Icc_iff, hαi1]; exact tsF.grid.pt_mem_Icc (i + 1)
  have hsub01 : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc
    (le_trans hτi_mem.1 (le_max_left _ _)) (le_trans (min_le_left _ _) hτi1_mem.2)
  have hcont' : ContinuousOn α.deriv01 (Set.Icc a b) := α.continuousOn_deriv01.mono hsub01
  have hderiv : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt α (α.deriv01 τ) (Set.Icc a b) τ :=
    fun τ hτ => (α.hasDerivWithinAt_deriv01 (hsub01 hτ)).mono hsub01
  have hnonneg : ∀ τ ∈ Set.Icc a b, 0 ≤ α.deriv01 τ := fun τ hτ => α.deriv01_nonneg (hsub01 hτ)
  have ha_t : tsG.grid.pt j ≤ a := le_max_right _ _
  have hb_t : b ≤ tsG.grid.pt (j + 1) := min_le_right _ _
  have hα_range : ∀ τ ∈ Set.Ioo a b, α τ ∈ Set.Ico (tsF.grid.pt i) (tsF.grid.pt (i + 1)) := by
    intro τ hτ
    have hτ_gt : τi < τ := lt_of_le_of_lt (le_max_left _ _) hτ.1
    have hτ_lt : τ < τi1 := lt_of_lt_of_le hτ.2 (min_le_left _ _)
    exact ⟨(hαi.symm.trans_lt (α.strictMono hτ_gt)).le, (α.strictMono hτ_lt).trans_eq hαi1⟩
  refine ⟨Set.Icc_inter_Icc.symm, ?_, ?_⟩
  · exact fun hC => linear_parametrization_optimal tsF tsG C hi hj hab ha_t hb_t
      hcont' hderiv hnonneg hα_range hC
  · intro hab_lt hC_pos
    have hcongr : ∫ τ in a..b, C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α.deriv01 τ) =
        C (tsF.valAt i) (tsG.valAt j) * ∫ τ in a..b, Real.sqrt (α.deriv01 τ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral_congr_Ioo hab fun τ hτ => ?_
      rw [tsF.eval_of_mem_Ico_pt hi (hα_range τ hτ),
        tsG.eval_of_mem_Ioo_pt hj ⟨lt_of_le_of_lt ha_t hτ.1, lt_of_lt_of_le hτ.2 hb_t⟩]
    rw [hcongr, mul_right_inj' hC_pos.ne']
    exact integral_sqrt_deriv_eq_iff_linear hab_lt hcont' hderiv hnonneg

/-! ### Matching Multiple $g$-Subintervals to a Single $f$-Subinterval -/

private lemma intervalIntegrable_of_eq_on_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (heq : ∀ τ ∈ Set.Ioo a b, f τ = g τ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have hg_int : IntegrableOn g (Set.Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp (hg.intervalIntegrable_of_Icc hab)
  exact hg_int.congr_fun (fun τ hτ => (heq τ hτ).symm) measurableSet_Ioo

private lemma intervalIntegrable_trans_range (τ : ℕ → ℝ) (f : ℝ → ℝ) :
    ∀ k : ℕ, (∀ l < k, IntervalIntegrable f volume (τ l) (τ (l + 1))) →
      IntervalIntegrable f volume (τ 0) (τ k)
  | 0, _ => IntervalIntegrable.refl
  | k + 1, hint =>
    (intervalIntegrable_trans_range τ f k (fun l hl => hint l (Nat.lt_succ_of_lt hl))).trans
      (hint k (Nat.lt_succ_self k))

private lemma integral_eq_sum_adjacent (τ : ℕ → ℝ) (f : ℝ → ℝ) :
    ∀ k : ℕ, (∀ l < k, IntervalIntegrable f volume (τ l) (τ (l + 1))) →
      ∫ u in τ 0..τ k, f u = ∑ l ∈ Finset.range k, ∫ u in τ l..τ (l + 1), f u
  | 0, _ => by simp
  | k + 1, hint => by
    have hint_k : IntervalIntegrable f volume (τ 0) (τ k) :=
      intervalIntegrable_trans_range τ f k (fun l hl => hint l (Nat.lt_succ_of_lt hl))
    rw [Finset.sum_range_succ,
      ← integral_eq_sum_adjacent τ f k (fun l hl => hint l (Nat.lt_succ_of_lt hl)),
      intervalIntegral.integral_add_adjacent_intervals hint_k (hint k (Nat.lt_succ_self k))]

/-- Weighted Cauchy-Schwarz inequality on $\mathbb{R}^k$ for the positive-definite inner product
$(\mathbf{x}, \mathbf{y}) = \sum_{\ell = 0}^{k-1} \Delta t_\ell \, x_\ell y_\ell$:
$$\left(\sum_{\ell = 0}^{k-1} \Delta t_\ell \, c_\ell \sqrt{k_\ell}\right)^2
  \le \left(\sum_{\ell = 0}^{k-1} \Delta t_\ell \, k_\ell\right)
      \left(\sum_{\ell = 0}^{k-1} \Delta t_\ell \, c_\ell^2\right).$$ -/
theorem weighted_cauchy_schwarz_sq (dt c slope : ℕ → ℝ) (k : ℕ) (hdt : ∀ l < k, 0 ≤ dt l) :
    (∑ l ∈ Finset.range k, dt l * c l * Real.sqrt (slope l)) ^ 2 ≤
      (∑ l ∈ Finset.range k, dt l * Real.sqrt (slope l) ^ 2) *
        (∑ l ∈ Finset.range k, dt l * c l ^ 2) := by
  have hrew : ∑ l ∈ Finset.range k, dt l * c l * Real.sqrt (slope l) =
      ∑ l ∈ Finset.range k,
        (Real.sqrt (dt l) * Real.sqrt (slope l)) * (Real.sqrt (dt l) * c l) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hsq := Real.mul_self_sqrt (hdt l (Finset.mem_range.mp hl))
    calc dt l * c l * Real.sqrt (slope l)
      _ = (Real.sqrt (dt l) * Real.sqrt (dt l)) * c l * Real.sqrt (slope l) := by rw [hsq]
      _ = (Real.sqrt (dt l) * Real.sqrt (slope l)) * (Real.sqrt (dt l) * c l) := by ring
  have h1 : ∑ l ∈ Finset.range k, (Real.sqrt (dt l) * Real.sqrt (slope l)) ^ 2 =
      ∑ l ∈ Finset.range k, dt l * Real.sqrt (slope l) ^ 2 :=
    Finset.sum_congr rfl fun l hl => by rw [mul_pow, Real.sq_sqrt (hdt l (Finset.mem_range.mp hl))]
  have h2 : ∑ l ∈ Finset.range k, (Real.sqrt (dt l) * c l) ^ 2 =
      ∑ l ∈ Finset.range k, dt l * c l ^ 2 :=
    Finset.sum_congr rfl fun l hl => by rw [mul_pow, Real.sq_sqrt (hdt l (Finset.mem_range.mp hl))]
  rw [hrew, ← h1, ← h2]
  exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
    (fun l => Real.sqrt (dt l) * Real.sqrt (slope l)) (fun l => Real.sqrt (dt l) * c l)

/-- Square-root form of the weighted Cauchy-Schwarz inequality on $\mathbb{R}^k$ under the slope
constraint $\sum_{\ell = 0}^{k-1} \Delta t_\ell \, k_\ell = \Delta s$:
$$\sum_{\ell = 0}^{k-1} \Delta t_\ell \, c_\ell \sqrt{k_\ell}
  \le \sqrt{\Delta s \sum_{\ell = 0}^{k-1} \Delta t_\ell \, c_\ell^2}.$$ -/
theorem weighted_cauchy_schwarz_sqrt {ds : ℝ} (dt c slope : ℕ → ℝ) (k : ℕ)
    (hdt : ∀ l < k, 0 ≤ dt l) (hslope : ∀ l < k, 0 ≤ slope l)
    (hsum : ∑ l ∈ Finset.range k, dt l * slope l = ds) :
    ∑ l ∈ Finset.range k, dt l * c l * Real.sqrt (slope l) ≤
      Real.sqrt (ds * ∑ l ∈ Finset.range k, dt l * c l ^ 2) := by
  have hsq := weighted_cauchy_schwarz_sq dt c slope k hdt
  have hsum_sq : ∑ l ∈ Finset.range k, dt l * Real.sqrt (slope l) ^ 2 = ds := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun l hl => by rw [Real.sq_sqrt (hslope l (Finset.mem_range.mp hl))]
  rw [hsum_sq] at hsq; exact Real.le_sqrt_of_sq_le hsq

/-- Optimal slope $k_\ell$ on the $\ell$-th subinterval $(t_{j+\ell}, t_{j+\ell+1})$ when matching
$g_j, \dots, g_{j+k-1}$ to $f_i$, chosen proportional to $c_\ell^2 = C(f_i, g_{j+\ell})^2$. -/
noncomputable def caseBOptimalSlope (ds : ℝ) (dt c : ℕ → ℝ) (k l : ℕ) : ℝ :=
  if (∑ m ∈ Finset.range k, dt m * c m ^ 2) = 0 then ds / (∑ m ∈ Finset.range k, dt m)
  else ds * c l ^ 2 / (∑ m ∈ Finset.range k, dt m * c m ^ 2)

/-- Unfolding lemma for `caseBOptimalSlope`. -/
theorem caseBOptimalSlope_def (ds : ℝ) (dt c : ℕ → ℝ) (k l : ℕ) :
    caseBOptimalSlope ds dt c k l =
      if (∑ m ∈ Finset.range k, dt m * c m ^ 2) = 0 then ds / (∑ m ∈ Finset.range k, dt m)
      else ds * c l ^ 2 / (∑ m ∈ Finset.range k, dt m * c m ^ 2) := by rfl

/-- When $\sum_{m=0}^{k-1} \Delta t_m c_m^2 \ne 0$, the optimal slope `caseBOptimalSlope` is
proportional to $c_\ell^2$ with proportionality constant
$\frac{\Delta s}{\sum_{m=0}^{k-1} \Delta t_m c_m^2}$. -/
theorem caseB_optimal_slope_proportional (ds : ℝ) (dt c : ℕ → ℝ) (k l : ℕ)
    (hS : ∑ m ∈ Finset.range k, dt m * c m ^ 2 ≠ 0) :
    caseBOptimalSlope ds dt c k l =
      (ds / (∑ m ∈ Finset.range k, dt m * c m ^ 2)) * c l ^ 2 := by
  rw [caseBOptimalSlope_def, ite_eq_right_iff.mpr fun h => absurd h hS]; ring

/-- Nonnegativity of the optimal slopes `caseBOptimalSlope` when $0 \le \Delta s$ and
$0 \le \Delta t_m$. -/
theorem caseB_optimal_slopes_nonneg {ds : ℝ} (hds : 0 ≤ ds) (dt c : ℕ → ℝ) (k l : ℕ)
    (hdt : ∀ m < k, 0 ≤ dt m) : 0 ≤ caseBOptimalSlope ds dt c k l := by
  rw [caseBOptimalSlope_def]
  have hS : 0 ≤ ∑ m ∈ Finset.range k, dt m * c m ^ 2 :=
    Finset.sum_nonneg fun m hm => mul_nonneg (hdt m (Finset.mem_range.mp hm)) (sq_nonneg _)
  have hdt_sum : 0 ≤ ∑ m ∈ Finset.range k, dt m :=
    Finset.sum_nonneg fun m hm => hdt m (Finset.mem_range.mp hm)
  split_ifs
  · exact div_nonneg hds hdt_sum
  · exact div_nonneg (mul_nonneg hds (sq_nonneg _)) hS

/-- The optimal slopes $k_\ell$ satisfy the total displacement constraint
$\sum_{\ell = 0}^{k-1} \Delta t_\ell \, k_\ell = \Delta s$. -/
theorem caseB_optimal_slopes_sum (ds : ℝ) (dt c : ℕ → ℝ) {k : ℕ} (hk : 0 < k)
    (hdt : ∀ m < k, 0 < dt m) :
    ∑ l ∈ Finset.range k, dt l * caseBOptimalSlope ds dt c k l = ds := by
  simp only [caseBOptimalSlope_def]
  set S := ∑ m ∈ Finset.range k, dt m * c m ^ 2
  by_cases hS : S = 0
  · simp only [hS, ↓reduceIte, ← Finset.sum_mul]
    have hpos : 0 < ∑ m ∈ Finset.range k, dt m := Finset.sum_pos
      (fun m hm => hdt m (Finset.mem_range.mp hm))
      (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hk))
    exact mul_div_cancel₀ ds hpos.ne'
  · simp only [hS, ↓reduceIte]
    have hrew : ∑ l ∈ Finset.range k, dt l * (ds * c l ^ 2 / S) = S * (ds / S) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [hrew, mul_div_cancel₀ ds hS]

/-- The optimal slopes $k_\ell$ proportional to $c_\ell^2$ attain equality in the weighted
Cauchy-Schwarz inequality:
$$\sum_{\ell = 0}^{k-1} \Delta t_\ell \, c_\ell \sqrt{k_\ell}
  = \sqrt{\Delta s \sum_{\ell = 0}^{k-1} \Delta t_\ell \, c_\ell^2}.$$ -/
theorem caseB_optimal_slopes_attain {ds : ℝ} (hds : 0 ≤ ds) (dt c : ℕ → ℝ) (k : ℕ)
    (hdt : ∀ m < k, 0 ≤ dt m) (hc : ∀ m < k, 0 ≤ c m) :
    ∑ l ∈ Finset.range k, dt l * c l * Real.sqrt (caseBOptimalSlope ds dt c k l) =
      Real.sqrt (ds * ∑ l ∈ Finset.range k, dt l * c l ^ 2) := by
  simp only [caseBOptimalSlope_def]
  set S := ∑ m ∈ Finset.range k, dt m * c m ^ 2
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun m hm => mul_nonneg (hdt m (Finset.mem_range.mp hm)) (sq_nonneg _)
  by_cases hS : S = 0
  · simp only [hS, ↓reduceIte, mul_zero, Real.sqrt_zero]
    have hterm_zero : ∀ l ∈ Finset.range k, dt l * c l ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun m hm =>
        mul_nonneg (hdt m (Finset.mem_range.mp hm)) (sq_nonneg _))).mp hS
    refine Finset.sum_eq_zero fun l hl => ?_
    rcases mul_eq_zero.mp (hterm_zero l hl) with hdt_zero | hc_sq_zero
    · simp [hdt_zero]
    · simp [sq_eq_zero_iff.mp hc_sq_zero]
  · simp only [hS, ↓reduceIte]
    have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS)
    have hrew : ∑ l ∈ Finset.range k, dt l * c l * Real.sqrt (ds * c l ^ 2 / S) =
        ∑ l ∈ Finset.range k, (dt l * c l ^ 2) * (Real.sqrt ds / Real.sqrt S) :=
      Finset.sum_congr rfl fun l hl => by
        rw [Real.sqrt_div (mul_nonneg hds (sq_nonneg _)), Real.sqrt_mul hds,
          Real.sqrt_sq (hc l (Finset.mem_range.mp hl))]; ring
    rw [hrew, ← Finset.sum_mul]
    have hsqrtS_ne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
    calc S * (Real.sqrt ds / Real.sqrt S)
      _ = (Real.sqrt S * Real.sqrt S) * (Real.sqrt ds / Real.sqrt S) := by
        rw [Real.mul_self_sqrt hS_nonneg]
      _ = Real.sqrt ds * Real.sqrt S := by field_simp [hsqrtS_ne]
      _ = Real.sqrt (ds * S) := (Real.sqrt_mul hds S).symm

/-- When $\tau_i = t_j$ and $\tau_{i+1} = t_{j+k}$ ($k \ge 1$), any piecewise-$C^1$
parametrization $\alpha$ on $[t_j, t_{j+k}]$ with $\alpha(t_j) = s_i$, $\alpha(t_{j+k}) = s_{i+1}$,
and $\alpha((t_{j+\ell}, t_{j+\ell+1})) \subseteq [s_i, s_{i+1})$ satisfies
$$\int_{t_j}^{t_{j+k}} C(f(\alpha(\tau)), g(\tau)) \sqrt{\alpha'(\tau)} \, d\tau
  \le \sqrt{(s_{i+1} - s_i)
    \sum_{\ell = 0}^{k-1} (t_{j+\ell+1} - t_{j+\ell}) C(f_i, g_{j+\ell})^2}.$$ -/
theorem caseB_optimal_integral_le {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    {i j k : ℕ} (hi : i < n) (hjk : j + k ≤ m) {α α' : ℝ → ℝ}
    (hα_start : α (tsG.grid.pt j) = tsF.grid.pt i)
    (hα_end : α (tsG.grid.pt (j + k)) = tsF.grid.pt (i + 1))
    (hcont' : ∀ l < k, ContinuousOn α' (Set.Icc (tsG.grid.pt (j + l)) (tsG.grid.pt (j + l + 1))))
    (hderiv : ∀ l < k, ∀ τ ∈ Set.Icc (tsG.grid.pt (j + l)) (tsG.grid.pt (j + l + 1)),
      HasDerivWithinAt α (α' τ) (Set.Icc (tsG.grid.pt (j + l)) (tsG.grid.pt (j + l + 1))) τ)
    (hnonneg : ∀ l < k, ∀ τ ∈ Set.Icc (tsG.grid.pt (j + l)) (tsG.grid.pt (j + l + 1)), 0 ≤ α' τ)
    (hα_range : ∀ l < k, ∀ τ ∈ Set.Ioo (tsG.grid.pt (j + l)) (tsG.grid.pt (j + l + 1)),
      α τ ∈ Set.Ico (tsF.grid.pt i) (tsF.grid.pt (i + 1)))
    (hC : ∀ l < k, 0 ≤ C (tsF.valAt i) (tsG.valAt (j + l))) :
    ∫ τ in tsG.grid.pt j..tsG.grid.pt (j + k),
        C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α' τ) ≤
      Real.sqrt ((tsF.grid.pt (i + 1) - tsF.grid.pt i) *
        ∑ l ∈ Finset.range k,
          (tsG.grid.pt (j + l + 1) - tsG.grid.pt (j + l)) *
            (C (tsF.valAt i) (tsG.valAt (j + l))) ^ 2) := by
  let τ : ℕ → ℝ := fun l => tsG.grid.pt (j + l)
  let f : ℝ → ℝ := fun u => C (tsF.eval (α u)) (tsG.eval u) * Real.sqrt (α' u)
  have hint : ∀ l < k, IntervalIntegrable f volume (τ l) (τ (l + 1)) := by
    intro l hl
    have hle : τ l ≤ τ (l + 1) := by
      dsimp [τ]; rw [← Nat.add_assoc]; exact tsG.grid.pt_mono (Nat.le_succ (j + l))
    have hc : ContinuousOn α' (Set.Icc (τ l) (τ (l + 1))) := by
      simpa [τ, Nat.add_assoc] using hcont' l hl
    refine intervalIntegrable_of_eq_on_Ioo hle
      (g := fun u => C (tsF.valAt i) (tsG.valAt (j + l)) * Real.sqrt (α' u))
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hc)) fun u hu => ?_
    have hu' : u ∈ Set.Ioo (tsG.grid.pt (j + l)) (tsG.grid.pt (j + l + 1)) := by
      simpa [τ, Nat.add_assoc] using hu
    dsimp [f]; rw [tsF.eval_of_mem_Ico_pt hi (hα_range l hl u hu'),
      tsG.eval_of_mem_Ioo_pt (by omega) hu']
  have hdecomp : ∫ u in tsG.grid.pt j..tsG.grid.pt (j + k), f u =
      ∑ l ∈ Finset.range k, ∫ u in τ l..τ (l + 1), f u := by
    simpa [τ] using integral_eq_sum_adjacent τ f k hint
  rw [hdecomp]
  let dt : ℕ → ℝ := fun l => tsG.grid.pt (j + l + 1) - tsG.grid.pt (j + l)
  let c : ℕ → ℝ := fun l => C (tsF.valAt i) (tsG.valAt (j + l))
  let slope : ℕ → ℝ := fun l => (α (τ (l + 1)) - α (τ l)) / dt l
  have hdt_pos : ∀ l < k, 0 < dt l := fun l hl => tsG.grid.step_pos (by omega)
  have hsub_nonneg : ∀ l < k, 0 ≤ α (τ (l + 1)) - α (τ l) := fun l hl => by
    have hle := tsG.grid.pt_mono (Nat.le_succ (j + l))
    have hftc := integral_deriv_within_Icc_eq_sub hle (hcont' l hl) (hderiv l hl)
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hle (hnonneg l hl)
    have htau1 : τ (l + 1) = tsG.grid.pt (j + l + 1) := by dsimp [τ]; rw [← Nat.add_assoc]
    rw [htau1]; dsimp [τ]; linarith
  have hslope_nonneg : ∀ l < k, 0 ≤ slope l :=
    fun l hl => div_nonneg (hsub_nonneg l hl) (hdt_pos l hl).le
  have hstep_le : ∑ l ∈ Finset.range k, ∫ u in τ l..τ (l + 1), f u ≤
      ∑ l ∈ Finset.range k, dt l * c l * Real.sqrt (slope l) := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hlk := Finset.mem_range.mp hl
    have hpos := hdt_pos l hlk
    have hopt := linear_parametrization_optimal tsF tsG C hi (by omega)
      (tsG.grid.pt_mono (Nat.le_succ (j + l))) le_rfl le_rfl
      (hcont' l hlk) (hderiv l hlk) (hnonneg l hlk) (hα_range l hlk) (hC l hlk)
    have hdt_eq : dt l * Real.sqrt (slope l) =
        Real.sqrt (dt l * (α (tsG.grid.pt (j + l + 1)) - α (tsG.grid.pt (j + l)))) := by
      calc dt l * Real.sqrt (slope l)
        _ = Real.sqrt (dt l ^ 2) * Real.sqrt (slope l) := by rw [Real.sqrt_sq hpos.le]
        _ = Real.sqrt (dt l ^ 2 * slope l) := (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (dt l * (α (tsG.grid.pt (j + l + 1)) - α (tsG.grid.pt (j + l)))) := by
          congr 1; dsimp [slope, τ]; rw [← Nat.add_assoc]; field_simp [hpos.ne']
    have hrew : dt l * c l * Real.sqrt (slope l) =
        c l * Real.sqrt (dt l * (α (tsG.grid.pt (j + l + 1)) - α (tsG.grid.pt (j + l)))) := by
      rw [mul_right_comm, hdt_eq, mul_comm]
    have htau1 : τ (l + 1) = tsG.grid.pt (j + l + 1) := by dsimp [τ]; rw [← Nat.add_assoc]
    rw [htau1, hrew]; exact hopt
  have hsum_slopes : ∑ l ∈ Finset.range k, dt l * slope l =
      tsF.grid.pt (i + 1) - tsF.grid.pt i := by
    have htele : ∀ r ≤ k, ∑ l ∈ Finset.range r, dt l * slope l = α (τ r) - α (τ 0) := by
      intro r hr; induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hr)]
        linarith [mul_div_cancel₀ (α (τ (r + 1)) - α (τ r))
          (hdt_pos r (Nat.lt_of_succ_le hr)).ne']
    rw [htele k le_rfl]; dsimp [τ]; rw [Nat.add_zero, hα_start, hα_end]
  exact hstep_le.trans (weighted_cauchy_schwarz_sqrt dt c slope k
    (fun l hl => (hdt_pos l hl).le) hslope_nonneg hsum_slopes)

end Papers.arxiv_2603_08807
