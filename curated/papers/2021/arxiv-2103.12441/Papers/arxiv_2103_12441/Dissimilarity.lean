module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Louis Antonsanti, Joan Glaunès,
   Thomas Benseghir, Vincent Jugnon, Irène Kaltenmark, "Partial Matching in the Space of
   Varifolds", arXiv:2103.12441 (v1), https://arxiv.org/abs/2103.12441. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12441.Defs

/-!
# Partial and Normalized Varifold Matching Dissimilarities (Definitions 1–2)

Formalization of Sections 2.2–2.3 of `arXiv:2103.12441v1` (*Partial Matching in the Space of
Varifolds*), proved under standard Lean axioms:

* **Definition 1**: positive-part squared threshold
  $g(s) = (\max(0, s))^2$, asymmetric partial matching dissimilarity $\Delta(S, T)$, expanded
  double-integral identity, and the linear-$g$ inner-product recovery remark.
* **Definition 2**: smooth minimum
  $\min_\epsilon(1, s)$, `1`-Lipschitz and uniform bounds, normalized discrepancy
  $f_{S, T, \epsilon} \in C_0(\mathbb{R}^d \times \mathbb{S}^{d-1})$, normalized partial matching
  dissimilarity $\underline{\Delta}_\epsilon(S, T)$, and mathematical independence from real
  division-by-zero totalization.

## Main declarations

* `Papers.arxiv_2103_12441.posSqThreshold`, `Papers.arxiv_2103_12441.partialDissimilarity`,
  `Papers.arxiv_2103_12441.partialDissimilarity_eq_double_integral`,
  `Papers.arxiv_2103_12441.integral_shapeRepresenter_sub_eq_inner`
* `Papers.arxiv_2103_12441.smoothMinOne`, `Papers.arxiv_2103_12441.normalizedDiscrepancy`,
  `Papers.arxiv_2103_12441.normalizedThresholdC0`,
  `Papers.arxiv_2103_12441.normalizedPartialDissimilarity`,
  `Papers.arxiv_2103_12441.normalizedDiscrepancy_congr_div`,
  `Papers.arxiv_2103_12441.normalizedPartialDissimilarity_congr_div`

## Source correspondence

In `template.tex` (`arXiv:2103.12441v1`):
* Section 2.2 (lines 233–248): Definition 1 (lines 237–246)
  and linear-$g$ remark (line 247).
* Section 2.3 (lines 299–312): Definition 2 (lines 304–312).
-/

public section

namespace Papers.arxiv_2103_12441

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal ZeroAtInfty

/-! ### 1. Definition 1: Positive-Part Squared Threshold and Partial Dissimilarity -/

/-- Positive-part squared threshold $g(s) = (\max(0, s))^2$ from Definition 1. -/
def posSqThreshold (s : ℝ) : ℝ :=
  (max 0 s) ^ 2

theorem posSqThreshold_def (s : ℝ) : posSqThreshold s = (max 0 s) ^ 2 := by
  rfl

@[simp]
theorem posSqThreshold_of_nonpos {s : ℝ} (hs : s ≤ 0) : posSqThreshold s = 0 := by
  rw [posSqThreshold_def, max_eq_left hs, zero_pow two_ne_zero]

@[simp]
theorem posSqThreshold_of_nonneg {s : ℝ} (hs : 0 ≤ s) : posSqThreshold s = s ^ 2 := by
  rw [posSqThreshold_def, max_eq_right hs]

theorem posSqThreshold_nonneg (s : ℝ) : 0 ≤ posSqThreshold s :=
  sq_nonneg _

theorem posSqThreshold_eq_zero_iff {s : ℝ} : posSqThreshold s = 0 ↔ s ≤ 0 := by
  rw [posSqThreshold_def, sq_eq_zero_iff, max_eq_left_iff]

theorem monotone_posSqThreshold : Monotone posSqThreshold := fun a _ hab ↦
  pow_le_pow_left₀ (le_max_left 0 a) (max_le_max_left 0 hab) 2

theorem continuous_posSqThreshold : Continuous posSqThreshold :=
  (continuous_const.max continuous_id).pow 2

/-- Local Lipschitz bound $|g(a) - g(b)| \le 2 M |a - b|$ on $[-M, M]$. -/
theorem abs_posSqThreshold_sub_le {a b M : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |posSqThreshold a - posSqThreshold b| ≤ 2 * M * |a - b| := by
  let ma := max 0 a
  let mb := max 0 b
  have hma0 : 0 ≤ ma := le_max_left 0 a
  have hmb0 : 0 ≤ mb := le_max_left 0 b
  have hmaM : ma ≤ M := max_le hM ((le_abs_self a).trans ha)
  have hmbM : mb ≤ M := max_le hM ((le_abs_self b).trans hb)
  have hmax_sub : |ma - mb| ≤ |a - b| := by
    dsimp [ma, mb]
    rcases le_total a 0 with ha0 | ha0 <;> rcases le_total b 0 with hb0 | hb0
    · rw [max_eq_left ha0, max_eq_left hb0, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left ha0, max_eq_right hb0, zero_sub, abs_neg, abs_of_nonneg hb0,
        abs_of_nonpos (sub_nonpos.mpr (ha0.trans hb0))]
      linarith
    · rw [max_eq_right ha0, max_eq_left hb0, sub_zero, abs_of_nonneg ha0,
        abs_of_nonneg (sub_nonneg.mpr (hb0.trans ha0))]
      linarith
    · rw [max_eq_right ha0, max_eq_right hb0]
  have hprod : posSqThreshold a - posSqThreshold b = (ma + mb) * (ma - mb) := by
    rw [posSqThreshold_def, posSqThreshold_def]
    dsimp [ma, mb]
    ring
  calc |posSqThreshold a - posSqThreshold b|
      = |(ma + mb) * (ma - mb)| := by rw [hprod]
    _ = |ma + mb| * |ma - mb| := abs_mul _ _
    _ = (ma + mb) * |ma - mb| := by rw [abs_of_nonneg (add_nonneg hma0 hmb0)]
    _ ≤ (2 * M) * |a - b| :=
        mul_le_mul (by linarith) hmax_sub (abs_nonneg _) (mul_nonneg zero_le_two hM)

section Dissimilarity

variable {d : ℕ} [NeZero d] {kind : ShapeKind}
  (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
  (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (k_t : UnitSphere d → UnitSphere d → ℝ)
  [IsVarifoldKernelPair d W k_e k_t]

/-- **Definition 1**: asymmetric partial matching
dissimilarity $\Delta(S, T) = \int_S g(\omega_S(\mathbf{x}) - \omega_T(\mathbf{x})) \,
d\mathcal{H}^m(x)$. -/
def partialDissimilarity (S T : OrientedShape d kind) : ℝ :=
  ∫ x in S.carrier,
    posSqThreshold (shapeRepresenter W k_e k_t S (x, S.orientSphere x) -
      shapeRepresenter W k_e k_t T (x, S.orientSphere x))
    ∂μHE[kind.dim d]

/-- Unfolding equation for `partialDissimilarity`. -/
theorem partialDissimilarity_def (S T : OrientedShape d kind) :
    partialDissimilarity W k_e k_t S T =
      ∫ x in S.carrier,
        posSqThreshold (shapeRepresenter W k_e k_t S (x, S.orientSphere x) -
          shapeRepresenter W k_e k_t T (x, S.orientSphere x))
        ∂μHE[kind.dim d] := by
  rfl

/-- Integrability of the integrand of `partialDissimilarity`. -/
theorem integrableOn_partialDissimilarity (S T : OrientedShape d kind) :
    IntegrableOn
      (fun x ↦ posSqThreshold (shapeRepresenter W k_e k_t S (x, S.orientSphere x) -
        shapeRepresenter W k_e k_t T (x, S.orientSphere x)))
      S.carrier μHE[kind.dim d] := by
  have := S.isFiniteMeasure_restrict
  let F : VarifoldPhaseSpace d → ℝ := fun p ↦
    posSqThreshold (shapeRepresenter W k_e k_t S p - shapeRepresenter W k_e k_t T p)
  have hF_cont : Continuous F :=
    continuous_posSqThreshold.comp
      ((continuous_varifoldRKHS_apply W k_e k_t _).sub
        (continuous_varifoldRKHS_apply W k_e k_t _))
  let C : ℝ := ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ *
    (‖shapeRepresenter W k_e k_t S‖ + ‖shapeRepresenter W k_e k_t T‖)
  refine Integrable.of_bound (hF_cont.comp_aestronglyMeasurable S.aestronglyMeasurable_phaseMap)
    (C ^ 2) (Eventually.of_forall fun x ↦ ?_)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hle : shapeRepresenter W k_e k_t S (x, S.orientSphere x) -
      shapeRepresenter W k_e k_t T (x, S.orientSphere x) ≤ C := by
    have h1 := norm_varifoldRKHS_apply_le W k_e k_t (shapeRepresenter W k_e k_t S)
      (x, S.orientSphere x)
    have h2 := norm_varifoldRKHS_apply_le W k_e k_t (shapeRepresenter W k_e k_t T)
      (x, S.orientSphere x)
    rw [Real.norm_eq_abs] at h1 h2
    dsimp [C]
    linarith [le_abs_self (shapeRepresenter W k_e k_t S (x, S.orientSphere x)),
      neg_abs_le (shapeRepresenter W k_e k_t T (x, S.orientSphere x))]
  rw [Real.norm_of_nonneg (posSqThreshold_nonneg _), posSqThreshold_def]
  exact pow_le_pow_left₀ (le_max_left 0 _) (max_le hC0 hle) 2

/-- Nonnegativity of $\Delta(S, T)$. -/
theorem partialDissimilarity_nonneg (S T : OrientedShape d kind) :
    0 ≤ partialDissimilarity W k_e k_t S T :=
  integral_nonneg fun _ ↦ posSqThreshold_nonneg _

/-- Expanded double-integral form of Definition 1 (`template.tex:243`). -/
theorem partialDissimilarity_eq_double_integral (S T : OrientedShape d kind) :
    partialDissimilarity W k_e k_t S T =
      ∫ x in S.carrier,
        posSqThreshold
          ((∫ x' in S.carrier,
              k_e x x' * k_t (S.orientSphere x) (S.orientSphere x') ∂μHE[kind.dim d]) -
            (∫ y in T.carrier,
              k_e x y * k_t (S.orientSphere x) (T.orientSphere y) ∂μHE[kind.dim d]))
        ∂μHE[kind.dim d] := by
  rw [partialDissimilarity_def]
  refine setIntegral_congr_fun S.measurableSet_carrier fun x _ ↦ ?_
  rw [shapeRepresenter_apply, shapeRepresenter_apply]

/-- Linear-$g$ remark (`template.tex:247`): replacing $g(s)$ by $s$ recovers
$\langle \mu_S, \mu_S - \mu_T \rangle_{W'} = \langle \omega_S, \omega_S - \omega_T \rangle_W$. -/
theorem integral_shapeRepresenter_sub_eq_inner (S T : OrientedShape d kind) :
    (∫ x in S.carrier,
        (shapeRepresenter W k_e k_t S (x, S.orientSphere x) -
          shapeRepresenter W k_e k_t T (x, S.orientSphere x)) ∂μHE[kind.dim d]) =
      ⟪shapeRepresenter W k_e k_t S,
        shapeRepresenter W k_e k_t S - shapeRepresenter W k_e k_t T⟫_ℝ := by
  rw [inner_shapeRepresenter_eq_shapeVarifold, shapeVarifold_apply]
  exact setIntegral_congr_fun S.measurableSet_carrier fun x _ ↦ by
    simp [RKHS.coe_sub]

end Dissimilarity

/-! ### 2. Definition 2: Smooth Minimum and Normalized Partial Dissimilarity -/

/-- Smooth approximation $\min_\epsilon(1, s) = \frac{s + 1 - \sqrt{\epsilon + (s - 1)^2}}{2}$ of
$\min(1, s)$ from Definition 2 (`template.tex:311`). -/
def smoothMinOne (ε s : ℝ) : ℝ :=
  (s + 1 - √(ε + (s - 1) ^ 2)) / 2

theorem smoothMinOne_def (ε s : ℝ) :
    smoothMinOne ε s = (s + 1 - √(ε + (s - 1) ^ 2)) / 2 := by
  rfl

/-- At $\epsilon = 0$, `smoothMinOne 0 s = min 1 s`. -/
theorem smoothMinOne_zero_eq_min (s : ℝ) : smoothMinOne 0 s = min 1 s := by
  rw [smoothMinOne_def, zero_add, Real.sqrt_sq_eq_abs]
  rcases le_total 1 s with h | h
  · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring

/-- Upper bound $\min_\epsilon(1, s) \le \min(1, s)$ for all $\epsilon \ge 0$. -/
theorem smoothMinOne_le_min {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) :
    smoothMinOne ε s ≤ min 1 s := by
  rw [← smoothMinOne_zero_eq_min, smoothMinOne_def, smoothMinOne_def, zero_add]
  have hle : √((s - 1) ^ 2) ≤ √(ε + (s - 1) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Lower approximation bound $\min(1, s) - \frac{\sqrt{\epsilon}}{2} \le \min_\epsilon(1, s)$ for
all $\epsilon \ge 0$. -/
theorem min_sub_half_sqrt_le_smoothMinOne {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) :
    min 1 s - √ε / 2 ≤ smoothMinOne ε s := by
  rw [← smoothMinOne_zero_eq_min, smoothMinOne_def, smoothMinOne_def, zero_add,
    Real.sqrt_sq_eq_abs]
  have hsub : √(ε + (s - 1) ^ 2) ≤ √ε + |s - 1| := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg ε) (abs_nonneg _))).mp ?_
    rw [Real.sq_sqrt (add_nonneg hε (sq_nonneg _))]
    calc ε + (s - 1) ^ 2 = ε + |s - 1| ^ 2 := by rw [sq_abs]
      _ ≤ ε + 2 * √ε * |s - 1| + |s - 1| ^ 2 := by
          linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg ε)) (abs_nonneg (s - 1))]
      _ = (√ε + |s - 1|) ^ 2 := by
          ring_nf; rw [Real.sq_sqrt hε]; ring
  linarith

/-- Uniform magnitude bound $|\min_\epsilon(1, s)| \le 1 + \frac{\sqrt{\epsilon}}{2}$ on $[0,
\infty)$ when $\epsilon \ge 0$. -/
theorem abs_smoothMinOne_le_of_nonneg {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) :
    |smoothMinOne ε s| ≤ 1 + √ε / 2 := by
  rw [abs_le]
  have hup := (smoothMinOne_le_min hε s).trans (min_le_left 1 s)
  have hlow := min_sub_half_sqrt_le_smoothMinOne hε s
  have hmin0 : 0 ≤ min 1 s := le_min zero_le_one hs
  constructor <;> linarith [Real.sqrt_nonneg ε]

private lemma abs_sqrt_add_sq_sub_le {ε a b : ℝ} (hε : 0 ≤ ε) :
    |√(ε + a ^ 2) - √(ε + b ^ 2)| ≤ |a - b| := by
  let S := √(ε + a ^ 2) + √(ε + b ^ 2)
  have hSa : |a| ≤ √(ε + a ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hSb : |b| ≤ √(ε + b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  rcases eq_or_lt_of_le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) : 0 ≤ S) with h0 | hS
  · have ha0 : √(ε + a ^ 2) = 0 := by
      linarith [Real.sqrt_nonneg (ε + a ^ 2), Real.sqrt_nonneg (ε + b ^ 2)]
    have hb0 : √(ε + b ^ 2) = 0 := by
      linarith [Real.sqrt_nonneg (ε + a ^ 2), Real.sqrt_nonneg (ε + b ^ 2)]
    rw [ha0, hb0, sub_self, abs_zero]
    exact abs_nonneg _
  · have hprod : (√(ε + a ^ 2) - √(ε + b ^ 2)) * S = (a - b) * (a + b) := by
      dsimp [S]
      calc (√(ε + a ^ 2) - √(ε + b ^ 2)) * (√(ε + a ^ 2) + √(ε + b ^ 2))
          = √(ε + a ^ 2) ^ 2 - √(ε + b ^ 2) ^ 2 := by ring
        _ = (ε + a ^ 2) - (ε + b ^ 2) := by
            rw [Real.sq_sqrt (add_nonneg hε (sq_nonneg a)),
              Real.sq_sqrt (add_nonneg hε (sq_nonneg b))]
        _ = (a - b) * (a + b) := by ring
    have habs := congrArg abs hprod
    rw [abs_mul, abs_of_pos hS, abs_mul] at habs
    have hsum : |a + b| ≤ S := (abs_add_le a b).trans (add_le_add hSa hSb)
    nlinarith [abs_nonneg (a - b)]

/-- Monotonicity of $s \mapsto \min_\epsilon(1, s)$ for $\epsilon \ge 0$. -/
theorem monotone_smoothMinOne {ε : ℝ} (hε : 0 ≤ ε) : Monotone (smoothMinOne ε) := by
  intro s₁ s₂ hs
  rw [smoothMinOne_def, smoothMinOne_def]
  have h := (le_abs_self _).trans (abs_sqrt_add_sq_sub_le hε (a := s₂ - 1) (b := s₁ - 1))
  have hab : |(s₂ - 1) - (s₁ - 1)| = s₂ - s₁ := by
    rw [show (s₂ - 1) - (s₁ - 1) = s₂ - s₁ by ring, abs_of_nonneg (sub_nonneg.mpr hs)]
  linarith

/-- Global `1`-Lipschitz bound $|\min_\epsilon(1, s_1) - \min_\epsilon(1, s_2)| \le |s_1 - s_2|$
for all $\epsilon \ge 0$. -/
theorem abs_smoothMinOne_sub_le {ε : ℝ} (hε : 0 ≤ ε) (s₁ s₂ : ℝ) :
    |smoothMinOne ε s₁ - smoothMinOne ε s₂| ≤ |s₁ - s₂| := by
  have hdiff : smoothMinOne ε s₁ - smoothMinOne ε s₂ =
      ((s₁ - s₂) - (√(ε + (s₁ - 1) ^ 2) - √(ε + (s₂ - 1) ^ 2))) / 2 := by
    rw [smoothMinOne_def, smoothMinOne_def]; ring
  rw [hdiff, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
  have hsqrt := abs_sqrt_add_sq_sub_le hε (a := s₁ - 1) (b := s₂ - 1)
  rw [show (s₁ - 1) - (s₂ - 1) = s₁ - s₂ by ring] at hsqrt
  have htri := abs_sub (s₁ - s₂) (√(ε + (s₁ - 1) ^ 2) - √(ε + (s₂ - 1) ^ 2))
  linarith

/-- `smoothMinOne ε` is `1`-Lipschitz on $\mathbb{R}$ for every $\epsilon \ge 0$. -/
theorem lipschitzWith_smoothMinOne {ε : ℝ} (hε : 0 ≤ ε) :
    LipschitzWith 1 (smoothMinOne ε) :=
  LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_smoothMinOne_sub_le hε s₁ s₂

theorem continuous_smoothMinOne (ε : ℝ) : Continuous (smoothMinOne ε) := by
  unfold smoothMinOne
  fun_prop

section NormalizedDissimilarity

variable {d : ℕ} [NeZero d] {kind : ShapeKind}
  (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
  (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (k_t : UnitSphere d → UnitSphere d → ℝ)
  [IsVarifoldKernelPair d W k_e k_t]

/-- Normalized discrepancy function
$f_{S, T, \epsilon}(\mathbf{x}) = \omega_S(\mathbf{x}) - \int_T \min_\epsilon(1,
\omega_S(\mathbf{x}) / \omega_T(\mathbf{y})) \, k(\mathbf{x}, \mathbf{y}) \, d\mathcal{H}^m(y)$
used in Definition 2 and Eq. (4) (`template.tex:330`). -/
def normalizedDiscrepancy (ε : ℝ) (S T : OrientedShape d kind) (p : VarifoldPhaseSpace d) : ℝ :=
  shapeRepresenter W k_e k_t S p -
    ∫ y in T.carrier,
      smoothMinOne ε
        (shapeRepresenter W k_e k_t S p / shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
        varifoldKernel k_e k_t p (y, T.orientSphere y)
      ∂μHE[kind.dim d]

/-- Unfolding equation for `normalizedDiscrepancy`. -/
theorem normalizedDiscrepancy_def (ε : ℝ) (S T : OrientedShape d kind)
    (p : VarifoldPhaseSpace d) :
    normalizedDiscrepancy W k_e k_t ε S T p =
      shapeRepresenter W k_e k_t S p -
        ∫ y in T.carrier,
          smoothMinOne ε
            (shapeRepresenter W k_e k_t S p / shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
            varifoldKernel k_e k_t p (y, T.orientSphere y)
          ∂μHE[kind.dim d] := by
  rfl

/-- Integrability over $T$ of the normalized kernel weight for any $\epsilon \ge 0$. -/
theorem integrableOn_normalizedWeight {ε : ℝ} (hε : 0 ≤ ε) (S T : OrientedShape d kind)
    (p : VarifoldPhaseSpace d) :
    IntegrableOn
      (fun y ↦ smoothMinOne ε
        (shapeRepresenter W k_e k_t S p / shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
          varifoldKernel k_e k_t p (y, T.orientSphere y))
      T.carrier μHE[kind.dim d] := by
  have := T.isFiniteMeasure_restrict
  obtain ⟨M, _, hM⟩ := exists_varifoldKernel_bound W k_e k_t
  have hω_cont : Continuous (shapeRepresenter W k_e k_t T : VarifoldPhaseSpace d → ℝ) :=
    continuous_varifoldRKHS_apply W k_e k_t _
  have hk_cont : Continuous (fun q : VarifoldPhaseSpace d ↦ varifoldKernel k_e k_t p q) :=
    (continuous_varifoldKernel W k_e k_t).comp (continuous_const.prodMk continuous_id)
  have hG_meas : Measurable (fun q : VarifoldPhaseSpace d ↦
      smoothMinOne ε (shapeRepresenter W k_e k_t S p / shapeRepresenter W k_e k_t T q) *
        varifoldKernel k_e k_t p q) :=
    ((continuous_smoothMinOne ε).measurable.comp
      (measurable_const.div hω_cont.measurable)).mul hk_cont.measurable
  refine Integrable.of_bound
    (hG_meas.comp_aemeasurable T.aemeasurable_phaseMap).aestronglyMeasurable
    ((1 + √ε / 2) * M) (Eventually.of_forall fun y ↦ ?_)
  have hratio_nn : 0 ≤ shapeRepresenter W k_e k_t S p /
      shapeRepresenter W k_e k_t T (y, T.orientSphere y) :=
    div_nonneg (shapeRepresenter_nonneg W k_e k_t S p)
      (shapeRepresenter_nonneg W k_e k_t T (y, T.orientSphere y))
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (varifoldKernel_nonneg W k_e k_t p (y, T.orientSphere y))]
  exact mul_le_mul (abs_smoothMinOne_le_of_nonneg hε hratio_nn) (hM p _)
    (varifoldKernel_nonneg W k_e k_t p _) (by positivity)

/-- Continuity of `normalizedDiscrepancy W k_e k_t ε S T` on $\mathbb{R}^d \times
\mathbb{S}^{d-1}$ for $\epsilon \ge 0$. -/
theorem continuous_normalizedDiscrepancy {ε : ℝ} (hε : 0 ≤ ε) (S T : OrientedShape d kind) :
    Continuous (normalizedDiscrepancy W k_e k_t ε S T) := by
  have := T.isFiniteMeasure_restrict
  obtain ⟨M, _, hM⟩ := exists_varifoldKernel_bound W k_e k_t
  have hωS_cont := continuous_varifoldRKHS_apply W k_e k_t (shapeRepresenter W k_e k_t S)
  have heq : normalizedDiscrepancy W k_e k_t ε S T = fun p ↦
      shapeRepresenter W k_e k_t S p -
        ∫ y in T.carrier,
          smoothMinOne ε
            (shapeRepresenter W k_e k_t S p /
              shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
            varifoldKernel k_e k_t p (y, T.orientSphere y)
          ∂μHE[kind.dim d] :=
    funext (normalizedDiscrepancy_def W k_e k_t ε S T)
  rw [heq]
  refine hωS_cont.sub (continuous_iff_continuousAt.mpr fun p₀ ↦ ?_)
  have hF_meas (p : VarifoldPhaseSpace d) : AEStronglyMeasurable
      (fun y ↦ smoothMinOne ε
        (shapeRepresenter W k_e k_t S p / shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
          varifoldKernel k_e k_t p (y, T.orientSphere y))
      (μHE[kind.dim d].restrict T.carrier) :=
    (integrableOn_normalizedWeight W k_e k_t hε S T p).aestronglyMeasurable
  have hbnd : ∀ p : VarifoldPhaseSpace d, ∀ᵐ y ∂(μHE[kind.dim d].restrict T.carrier),
      ‖smoothMinOne ε
        (shapeRepresenter W k_e k_t S p / shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
          varifoldKernel k_e k_t p (y, T.orientSphere y)‖ ≤ (1 + √ε / 2) * M := fun p ↦
    Eventually.of_forall fun y ↦ by
      have hnn : 0 ≤ shapeRepresenter W k_e k_t S p /
          shapeRepresenter W k_e k_t T (y, T.orientSphere y) :=
        div_nonneg (shapeRepresenter_nonneg W k_e k_t S p)
          (shapeRepresenter_nonneg W k_e k_t T (y, T.orientSphere y))
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (varifoldKernel_nonneg W k_e k_t p _)]
      exact mul_le_mul (abs_smoothMinOne_le_of_nonneg hε hnn) (hM p _)
        (varifoldKernel_nonneg W k_e k_t p _) (by positivity)
  have hpt : ∀ᵐ y ∂(μHE[kind.dim d].restrict T.carrier),
      ContinuousAt (fun p : VarifoldPhaseSpace d ↦
        smoothMinOne ε
          (shapeRepresenter W k_e k_t S p / shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
            varifoldKernel k_e k_t p (y, T.orientSphere y)) p₀ := by
    refine Eventually.of_forall fun y ↦ ?_
    have hc1 : Continuous (fun p : VarifoldPhaseSpace d ↦
        smoothMinOne ε
          (shapeRepresenter W k_e k_t S p /
            shapeRepresenter W k_e k_t T (y, T.orientSphere y))) :=
      (continuous_smoothMinOne ε).comp (hωS_cont.div_const _)
    have hc2 : Continuous (fun p : VarifoldPhaseSpace d ↦
        varifoldKernel k_e k_t p (y, T.orientSphere y)) :=
      (continuous_varifoldKernel W k_e k_t).comp (continuous_id.prodMk continuous_const)
    exact (hc1.mul hc2).continuousAt
  exact continuousAt_of_dominated (Eventually.of_forall hF_meas)
    (Eventually.of_forall hbnd) (integrable_const _) hpt

/-- `normalizedDiscrepancy W k_e k_t ε S T` vanishes along `cocompact (VarifoldPhaseSpace d)` when
$\epsilon \ge 0$. -/
theorem tendsto_cocompact_normalizedDiscrepancy {ε : ℝ} (hε : 0 ≤ ε) (S T : OrientedShape d kind) :
    Tendsto (normalizedDiscrepancy W k_e k_t ε S T) (cocompact (VarifoldPhaseSpace d)) (𝓝 0) := by
  have hωS_zero : Tendsto (shapeRepresenter W k_e k_t S : VarifoldPhaseSpace d → ℝ)
      (cocompact (VarifoldPhaseSpace d)) (𝓝 0) := by
    rw [← varifoldRKHSToZeroAtInftyCLM_def W k_e k_t]
    exact ZeroAtInftyContinuousMapClass.zero_at_infty
      (varifoldRKHSToZeroAtInftyCLM W k_e k_t (shapeRepresenter W k_e k_t S))
  have hωT_zero : Tendsto (shapeRepresenter W k_e k_t T : VarifoldPhaseSpace d → ℝ)
      (cocompact (VarifoldPhaseSpace d)) (𝓝 0) := by
    rw [← varifoldRKHSToZeroAtInftyCLM_def W k_e k_t]
    exact ZeroAtInftyContinuousMapClass.zero_at_infty
      (varifoldRKHSToZeroAtInftyCLM W k_e k_t (shapeRepresenter W k_e k_t T))
  suffices hint_zero : Tendsto
      (fun p : VarifoldPhaseSpace d ↦ ∫ y in T.carrier,
        smoothMinOne ε
          (shapeRepresenter W k_e k_t S p / shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
          varifoldKernel k_e k_t p (y, T.orientSphere y)
        ∂μHE[kind.dim d])
      (cocompact (VarifoldPhaseSpace d)) (𝓝 0) by
    rw [funext (normalizedDiscrepancy_def W k_e k_t ε S T)]
    simpa only [sub_zero] using hωS_zero.sub hint_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (by simpa only [mul_zero] using hωT_zero.const_mul (1 + √ε / 2))
  calc ‖∫ y in T.carrier,
          smoothMinOne ε
            (shapeRepresenter W k_e k_t S p /
              shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
            varifoldKernel k_e k_t p (y, T.orientSphere y)
          ∂μHE[kind.dim d]‖
      ≤ ∫ y in T.carrier,
          ‖smoothMinOne ε
            (shapeRepresenter W k_e k_t S p /
              shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
            varifoldKernel k_e k_t p (y, T.orientSphere y)‖
          ∂μHE[kind.dim d] := norm_integral_le_integral_norm _
    _ ≤ ∫ y in T.carrier,
          (1 + √ε / 2) * varifoldKernel k_e k_t p (y, T.orientSphere y)
          ∂μHE[kind.dim d] := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((integrableOn_varifoldKernel_right W k_e k_t T p).const_mul (1 + √ε / 2))
          (Eventually.of_forall fun y ↦ ?_)
        have hnn : 0 ≤ shapeRepresenter W k_e k_t S p /
            shapeRepresenter W k_e k_t T (y, T.orientSphere y) :=
          div_nonneg (shapeRepresenter_nonneg W k_e k_t S p)
            (shapeRepresenter_nonneg W k_e k_t T (y, T.orientSphere y))
        dsimp only
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (varifoldKernel_nonneg W k_e k_t p _)]
        exact mul_le_mul_of_nonneg_right (abs_smoothMinOne_le_of_nonneg hε hnn)
          (varifoldKernel_nonneg W k_e k_t p _)
    _ = (1 + √ε / 2) * shapeRepresenter W k_e k_t T p := by
        rw [integral_const_mul, shapeRepresenter_apply]
        congr 1
        exact setIntegral_congr_fun T.measurableSet_carrier fun y _ ↦
          varifoldKernel_apply k_e k_t p (y, T.orientSphere y)

/-- Bundled $C_0(\mathbb{R}^d \times \mathbb{S}^{d-1})$ test function $g \circ f_{S, T, \epsilon}$
appearing in Eq. (4) (`template.tex:334`). -/
def normalizedThresholdC0 {ε : ℝ} (hε : 0 ≤ ε) (S T : OrientedShape d kind) :
    C₀(VarifoldPhaseSpace d, ℝ) :=
  ⟨⟨fun p ↦ posSqThreshold (normalizedDiscrepancy W k_e k_t ε S T p),
    continuous_posSqThreshold.comp (continuous_normalizedDiscrepancy W k_e k_t hε S T)⟩, by
    simpa only [Function.comp_def, posSqThreshold_of_nonpos le_rfl] using
      (continuous_posSqThreshold.tendsto 0).comp
        (tendsto_cocompact_normalizedDiscrepancy W k_e k_t hε S T)⟩

@[simp]
theorem normalizedThresholdC0_apply {ε : ℝ} (hε : 0 ≤ ε) (S T : OrientedShape d kind)
    (p : VarifoldPhaseSpace d) :
    normalizedThresholdC0 W k_e k_t hε S T p =
      posSqThreshold (normalizedDiscrepancy W k_e k_t ε S T p) := by
  rfl

/-- **Definition 2**: normalized partial matching
dissimilarity $\underline{\Delta}_\epsilon(S, T)$. -/
def normalizedPartialDissimilarity (ε : ℝ) (S T : OrientedShape d kind) : ℝ :=
  ∫ x in S.carrier,
    posSqThreshold (normalizedDiscrepancy W k_e k_t ε S T (x, S.orientSphere x))
    ∂μHE[kind.dim d]

/-- Unfolding equation for `normalizedPartialDissimilarity`. -/
theorem normalizedPartialDissimilarity_def (ε : ℝ) (S T : OrientedShape d kind) :
    normalizedPartialDissimilarity W k_e k_t ε S T =
      ∫ x in S.carrier,
        posSqThreshold (normalizedDiscrepancy W k_e k_t ε S T (x, S.orientSphere x))
        ∂μHE[kind.dim d] := by
  rfl

/-- Nonnegativity of $\underline{\Delta}_\epsilon(S, T)$. -/
theorem normalizedPartialDissimilarity_nonneg (ε : ℝ) (S T : OrientedShape d kind) :
    0 ≤ normalizedPartialDissimilarity W k_e k_t ε S T :=
  integral_nonneg fun _ ↦ posSqThreshold_nonneg _

/-- Representation of $\underline{\Delta}_\epsilon(S, T)$ as the evaluation of the Radon varifold
`shapeC0Varifold S` on $g \circ f_{S, T, \epsilon} \in C_0(\mathbb{R}^d \times \mathbb{S}^{d-1})$,
yielding Eq. (4) (`template.tex:334`). -/
theorem normalizedPartialDissimilarity_eq_shapeC0Varifold {ε : ℝ} (hε : 0 ≤ ε)
    (S T : OrientedShape d kind) :
    normalizedPartialDissimilarity W k_e k_t ε S T =
      shapeC0Varifold S (normalizedThresholdC0 W k_e k_t hε S T) := by
  simp [normalizedPartialDissimilarity_def]

/-- Division-by-zero totalization independence for `normalizedDiscrepancy`: replacing real division
`a / b` by *any* operation `divAlt : ℝ → ℝ → ℝ` agreeing with `a / b` whenever `b ≠ 0` leaves
`normalizedDiscrepancy` unchanged everywhere on $\mathbb{R}^d \times \mathbb{S}^{d-1}$. -/
theorem normalizedDiscrepancy_congr_div (ε : ℝ) (S T : OrientedShape d kind)
    {divAlt : ℝ → ℝ → ℝ} (hdiv : ∀ a b : ℝ, b ≠ 0 → divAlt a b = a / b)
    (p : VarifoldPhaseSpace d) :
    normalizedDiscrepancy W k_e k_t ε S T p =
      shapeRepresenter W k_e k_t S p -
        ∫ y in T.carrier,
          smoothMinOne ε
            (divAlt (shapeRepresenter W k_e k_t S p)
              (shapeRepresenter W k_e k_t T (y, T.orientSphere y))) *
            varifoldKernel k_e k_t p (y, T.orientSphere y)
          ∂μHE[kind.dim d] := by
  rw [normalizedDiscrepancy_def]
  congr 1
  refine integral_congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' T.measurableSet_carrier]
  filter_upwards [ae_varifoldKernel_eq_zero_of_shapeRepresenter_eq_zero W k_e k_t T]
    with y hy hyT
  by_cases h0 : shapeRepresenter W k_e k_t T (y, T.orientSphere y) = 0
  · rw [hy hyT h0 p, mul_zero, mul_zero]
  · rw [hdiv _ _ h0]

/-- Division-by-zero totalization independence for Definition 2 (`normalizedPartialDissimilarity`):
replacing `a / b` at `b = 0` by any function leaves $\underline{\Delta}_\epsilon(S, T)$ unchanged.
-/
theorem normalizedPartialDissimilarity_congr_div (ε : ℝ) (S T : OrientedShape d kind)
    {divAlt : ℝ → ℝ → ℝ} (hdiv : ∀ a b : ℝ, b ≠ 0 → divAlt a b = a / b) :
    normalizedPartialDissimilarity W k_e k_t ε S T =
      ∫ x in S.carrier,
        posSqThreshold
          (shapeRepresenter W k_e k_t S (x, S.orientSphere x) -
            ∫ y in T.carrier,
              smoothMinOne ε
                (divAlt (shapeRepresenter W k_e k_t S (x, S.orientSphere x))
                  (shapeRepresenter W k_e k_t T (y, T.orientSphere y))) *
                varifoldKernel k_e k_t (x, S.orientSphere x) (y, T.orientSphere y)
              ∂μHE[kind.dim d])
        ∂μHE[kind.dim d] := by
  rw [normalizedPartialDissimilarity_def]
  refine setIntegral_congr_fun S.measurableSet_carrier fun x _ ↦ ?_
  rw [normalizedDiscrepancy_congr_div W k_e k_t ε S T hdiv]

end NormalizedDissimilarity

end
end Papers.arxiv_2103_12441
