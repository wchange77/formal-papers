module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengwei Tian, Ravi Tandon, "Inference
   Privacy: Properties and Mechanisms", arXiv:2411.18746 (v1), https://arxiv.org/abs/2411.18746.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.LocalDifferentialPrivacy.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Inference Privacy: Foundational Definitions and Privacy Comparisons

This module formalizes Section II of Fengwei Tian and Ravi Tandon, *Inference Privacy: Properties
and Mechanisms* (`arXiv:2411.18746v1`), on canonical `Mathlib` and `PaperLib` carriers:

1. **Metric and $\ell_p$ closed balls**: `metricClosedBall` ($B(x, \alpha) = \{x' \in \mathcal{X}
   \mid d(x', x) \le \alpha\}$, equation (1)) and `lpClosedBall` ($B_p(x, \alpha) = \{x' \in
   \mathcal{X} \mid \Vert x - x'\Vert_p \le \alpha\}$ on `PiLp p (fun _ : ι ↦ ℝ)`, equation (2)),
   with membership equivalences and radius monotonicity.
2. **Pure and approximate Inference Privacy**:
   - `IsPureInferencePrivate`: pure $\{\varepsilon, \alpha\}$ Inference Privacy
     (Definition 1, equation (3)), requiring $\Pr[M(x_a) \in S] \le e^\varepsilon
     \Pr[M(x_b) \in S]$ for all measurable sets $S$ and all $x_a, x_b$ with $d(x_a, x_b) \le
     \alpha$, together with measure finiteness guarding `Measure.real` at $\infty$.
   - `IsApproxInferencePrivate`: approximate $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy
     (Definition 2, equation (4)), requiring $\Pr[M(x_a) \in S] \le
     e^\varepsilon \Pr[M(x_b) \in S] + \delta$ for all measurable sets $S$ and all $x_a, x_b$ with
     $d(x_a, x_b) \le \alpha$.
   - Specialization `isPureInferencePrivate_iff_isApproxInferencePrivate_zero` showing that pure
     $\{\varepsilon, \alpha\}$ Inference Privacy coincides with $\{(\varepsilon, 0), \alpha\}$
     Inference Privacy, parameter monotonicity, radius antimonotonicity, and zero-radius
     reflexivity.
3. **Comparisons with Local Differential Privacy and Metric Differential Privacy**:
   - Canonical `InformationTheory.IsMeasureLocalDP` (Remark 1, equation (5)): $(\varepsilon,
     \delta)$ Local Differential Privacy across arbitrary input pairs, its implication of
     $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy for every radius $\alpha$, its exact
     equivalence with $\forall \alpha \ge 0$, $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy,
     and its coincidence with $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy on spaces of
     diameter at most $\alpha$.
   - `IsMetricDifferentiallyPrivate` (Remark 3, equation (6)): bounded
     $d_{\mathcal{X}}$-differential privacy $\Pr[M(x_a) \in S] \le e^{\varepsilon d(x_a, x_b)}
     \Pr[M(x_b) \in S] + \delta$ and its implication of $\{(\varepsilon \alpha, \delta), \alpha\}$
     Inference Privacy for $\varepsilon \ge 0$.

## Main declarations

- `Papers.arxiv_2411_18746.metricClosedBall`, `Papers.arxiv_2411_18746.lpClosedBall`:
  closed balls in general metric spaces and Euclidean $\ell_p$ spaces.
- `Papers.arxiv_2411_18746.IsPureInferencePrivate`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate`:
  pure $\{\varepsilon, \alpha\}$ and approximate $\{(\varepsilon, \delta), \alpha\}$ Inference
  Privacy.
- `Papers.arxiv_2411_18746.isPureInferencePrivate_iff_isApproxInferencePrivate_zero`,
  `Papers.arxiv_2411_18746.isPureInferencePrivate_iff_forall_measureReal`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_iff_forall_measureReal`:
  eventwise real-measure characterizations and the $\delta = 0$ equivalence.
- `Papers.arxiv_2411_18746.isMeasureLocalDP_iff_forall_isApproxInferencePrivate`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_iff_isMeasureLocalDP_of_dist_le`,
  `Papers.arxiv_2411_18746.IsMetricDifferentiallyPrivate`,
  `Papers.arxiv_2411_18746.IsMetricDifferentiallyPrivate.isApproxInferencePrivate`:
  Local Differential Privacy and Metric Differential Privacy bridges.

## Source correspondence

From `main.tex` (`arXiv:2411.18746v1`), Section II:

- Equations (1)–(2) (lines 126–132): `Papers.arxiv_2411_18746.metricClosedBall`,
  `Papers.arxiv_2411_18746.mem_metricClosedBall_iff`,
  `Papers.arxiv_2411_18746.lpClosedBall`,
  `Papers.arxiv_2411_18746.mem_lpClosedBall_iff`.
- Definition 1 (lines 142–149): `Papers.arxiv_2411_18746.IsPureInferencePrivate`,
  `Papers.arxiv_2411_18746.isPureInferencePrivate_def`,
  `Papers.arxiv_2411_18746.isPureInferencePrivate_iff`,
  `Papers.arxiv_2411_18746.isPureInferencePrivate_iff_forall_measureReal`.
- Definition 2 and line 162 (lines 153–162):
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_def`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_iff`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_iff_forall_measureReal`,
  `Papers.arxiv_2411_18746.isPureInferencePrivate_iff_isApproxInferencePrivate_zero`.
- Remark 1 (lines 164–177): `InformationTheory.IsMeasureLocalDP`,
  `Papers.arxiv_2411_18746.isMeasureLocalDP_iff_forall_measureReal`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_of_isMeasureLocalDP`,
  `Papers.arxiv_2411_18746.isMeasureLocalDP_iff_forall_isApproxInferencePrivate`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_iff_isMeasureLocalDP_of_dist_le`.
- Remark 3 (lines 189–198): `Papers.arxiv_2411_18746.IsMetricDifferentiallyPrivate`,
  `Papers.arxiv_2411_18746.IsMetricDifferentiallyPrivate.isApproxInferencePrivate`,
  `Papers.arxiv_2411_18746.IsMetricDifferentiallyPrivate`
  `.isApproxIndistinguishable_of_dist_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2411_18746

open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory
open scoped ENNReal

/-! ### Metric and $\ell_p$ Closed Balls -/

section ClosedBalls

variable {X : Type*} [PseudoMetricSpace X]

/-- The closed metric ball $B(x, \alpha) = \{x' \in \mathcal{X} \mid d(x', x) \le \alpha\}$ of
radius $\alpha$ centered at $x$ in a metric space $(\mathcal{X}, d)$. -/
def metricClosedBall (x : X) (α : ℝ) : Set X :=
  Metric.closedBall x α

/-- Unfolding formula for `metricClosedBall`. -/
lemma metricClosedBall_def (x : X) (α : ℝ) :
    metricClosedBall x α = Metric.closedBall x α := rfl

/-- Membership characterization for `metricClosedBall`: $x' \in B(x, \alpha)$ if and only if
$d(x', x) \le \alpha$. -/
@[simp, grind =]
lemma mem_metricClosedBall_iff {x x' : X} {α : ℝ} :
    x' ∈ metricClosedBall x α ↔ dist x' x ≤ α :=
  Metric.mem_closedBall

/-- Symmetric distance characterization for `metricClosedBall`: $x' \in B(x, \alpha)$ if and only
if $d(x, x') \le \alpha$. -/
lemma mem_metricClosedBall_iff_dist_le {x x' : X} {α : ℝ} :
    x' ∈ metricClosedBall x α ↔ dist x x' ≤ α := by
  rw [mem_metricClosedBall_iff, dist_comm]

/-- Monotonicity of `metricClosedBall` with respect to the privacy radius: if $\alpha_1 \le
\alpha_2$, then $B(x, \alpha_1) \subseteq B(x, \alpha_2)$. -/
lemma metricClosedBall_subset_metricClosedBall {x : X} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    metricClosedBall x α₁ ⊆ metricClosedBall x α₂ :=
  Metric.closedBall_subset_closedBall hα

variable {p : ℝ≥0∞} {ι : Type*} [Fintype ι]

/-- The closed $\ell_p$-ball $B_p(x, \alpha) = \{x' \in \mathbb{R}^\iota \mid \Vert x - x'\Vert_p
\le \alpha\}$ of radius $\alpha$ centered at $x$ in the finite-dimensional $\ell_p$-space
`PiLp p (fun _ : ι ↦ ℝ)`. -/
noncomputable def lpClosedBall (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : PiLp p (fun _ : ι ↦ ℝ)) (α : ℝ) :
    Set (PiLp p (fun _ : ι ↦ ℝ)) :=
  Metric.closedBall x α

/-- Unfolding formula for `lpClosedBall`. -/
lemma lpClosedBall_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : PiLp p (fun _ : ι ↦ ℝ)) (α : ℝ) :
    lpClosedBall p x α = Metric.closedBall x α := rfl

/-- Membership characterization for `lpClosedBall` in terms of the $\ell_p$-norm
$\Vert x - x'\Vert_p \le \alpha$. -/
@[simp, grind =]
lemma mem_lpClosedBall_iff [Fact (1 ≤ p)] {x x' : PiLp p (fun _ : ι ↦ ℝ)} {α : ℝ} :
    x' ∈ lpClosedBall p x α ↔ ‖x - x'‖ ≤ α := by
  rw [lpClosedBall_def, Metric.mem_closedBall, dist_comm, dist_eq_norm]

/-- Monotonicity of `lpClosedBall` in the radius parameter: if $\alpha_1 \le \alpha_2$, then
$B_p(x, \alpha_1) \subseteq B_p(x, \alpha_2)$. -/
lemma lpClosedBall_subset_lpClosedBall [Fact (1 ≤ p)] {x : PiLp p (fun _ : ι ↦ ℝ)} {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) :
    lpClosedBall p x α₁ ⊆ lpClosedBall p x α₂ :=
  Metric.closedBall_subset_closedBall hα

end ClosedBalls

/-! ### Pure and Approximate Inference Privacy -/

section InferencePrivacyDefs

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace Y]

/-- **Approximate $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy**: a randomized mechanism
$M : \mathcal{X} \to \mathrm{Measure}\,\mathcal{Y}$ satisfies $\{(\varepsilon, \delta), \alpha\}$
Inference Privacy with respect to the metric on $\mathcal{X}$ if for all inputs $x_a, x_b \in
\mathcal{X}$ with $d(x_a, x_b) \le \alpha$, the output distributions $M(x_a)$ and $M(x_b)$ are
$(\varepsilon, \delta)$-indistinguishable (`InformationTheory.IsApproxIndistinguishable`). -/
def IsApproxInferencePrivate (M : X → Measure Y) (ε δ α : ℝ) : Prop :=
  ∀ x_a x_b : X, dist x_a x_b ≤ α → IsApproxIndistinguishable ε δ (M x_a) (M x_b)

/-- Unfolding formula for `IsApproxInferencePrivate`. -/
lemma isApproxInferencePrivate_def (M : X → Measure Y) (ε δ α : ℝ) :
    IsApproxInferencePrivate M ε δ α =
      (∀ x_a x_b : X, dist x_a x_b ≤ α → IsApproxIndistinguishable ε δ (M x_a) (M x_b)) := rfl

/-- Characterization of `IsApproxInferencePrivate`. -/
@[grind =]
lemma isApproxInferencePrivate_iff (M : X → Measure Y) (ε δ α : ℝ) :
    IsApproxInferencePrivate M ε δ α ↔
      ∀ x_a x_b : X, dist x_a x_b ≤ α → IsApproxIndistinguishable ε δ (M x_a) (M x_b) :=
  Iff.rfl

/-- **Pure $\{\varepsilon, \alpha\}$ Inference Privacy**: a randomized mechanism $M : \mathcal{X}
\to \mathrm{Measure}\,\mathcal{Y}$ satisfies pure $\{\varepsilon, \alpha\}$ Inference Privacy with
respect to the metric on $\mathcal{X}$ if for all inputs $x_a, x_b \in \mathcal{X}$ with
$d(x_a, x_b) \le \alpha$, the output distributions $M(x_a)$ and $M(x_b)$ are
$(\varepsilon, 0)$-indistinguishable. -/
def IsPureInferencePrivate (M : X → Measure Y) (ε α : ℝ) : Prop :=
  ∀ x_a x_b : X, dist x_a x_b ≤ α → IsApproxIndistinguishable ε 0 (M x_a) (M x_b)

/-- Unfolding formula for `IsPureInferencePrivate`. -/
lemma isPureInferencePrivate_def (M : X → Measure Y) (ε α : ℝ) :
    IsPureInferencePrivate M ε α =
      (∀ x_a x_b : X, dist x_a x_b ≤ α → IsApproxIndistinguishable ε 0 (M x_a) (M x_b)) := rfl

/-- Characterization of `IsPureInferencePrivate`. -/
@[grind =]
lemma isPureInferencePrivate_iff (M : X → Measure Y) (ε α : ℝ) :
    IsPureInferencePrivate M ε α ↔
      ∀ x_a x_b : X, dist x_a x_b ≤ α → IsApproxIndistinguishable ε 0 (M x_a) (M x_b) :=
  Iff.rfl

/-- Pure $\{\varepsilon, \alpha\}$ Inference Privacy is equivalent to approximate
$\{(\varepsilon, 0), \alpha\}$ Inference Privacy. -/
@[simp, grind =]
theorem isPureInferencePrivate_iff_isApproxInferencePrivate_zero (M : X → Measure Y) (ε α : ℝ) :
    IsPureInferencePrivate M ε α ↔ IsApproxInferencePrivate M ε 0 α :=
  Iff.rfl

/-- Every pure $\{\varepsilon, \alpha\}$ inference-private mechanism satisfies approximate
$\{(\varepsilon, 0), \alpha\}$ Inference Privacy. -/
lemma IsPureInferencePrivate.isApproxInferencePrivate_zero {M : X → Measure Y} {ε α : ℝ}
    (h : IsPureInferencePrivate M ε α) : IsApproxInferencePrivate M ε 0 α := h

/-- Eventwise real-probability characterization of approximate $\{(\varepsilon, \delta), \alpha\}$
Inference Privacy for finite-measure-valued mechanisms: for all $x_a, x_b \in \mathcal{X}$ with
$d(x_a, x_b) \le \alpha$ and all measurable sets $S \subseteq \mathcal{Y}$,
$\Pr[M(x_a) \in S] \le e^\varepsilon \Pr[M(x_b) \in S] + \delta$. -/
theorem isApproxInferencePrivate_iff_forall_measureReal (M : X → Measure Y)
    [∀ x, IsFiniteMeasure (M x)] (ε δ α : ℝ) :
    IsApproxInferencePrivate M ε δ α ↔
      ∀ x_a x_b : X, dist x_a x_b ≤ α →
        ∀ S : Set Y, MeasurableSet S → (M x_a).real S ≤ Real.exp ε * (M x_b).real S + δ := by
  refine ⟨fun h x_a x_b hdist S hS ↦ ((h x_a x_b hdist).approxIndistinguishableReal hS).1,
    fun h x_a x_b hdist ↦ ?_⟩
  rw [isApproxIndistinguishable_iff_forall]
  intro S hS
  rw [approxIndistinguishableReal_iff]
  exact ⟨h x_a x_b hdist S hS, h x_b x_a (by rwa [dist_comm]) S hS⟩

/-- Eventwise real-probability characterization of pure $\{\varepsilon, \alpha\}$ Inference Privacy
for finite-measure-valued mechanisms: for all $x_a, x_b \in \mathcal{X}$ with $d(x_a, x_b) \le
\alpha$ and all measurable sets $S \subseteq \mathcal{Y}$,
$\Pr[M(x_a) \in S] \le e^\varepsilon \Pr[M(x_b) \in S]$. -/
theorem isPureInferencePrivate_iff_forall_measureReal (M : X → Measure Y)
    [∀ x, IsFiniteMeasure (M x)] (ε α : ℝ) :
    IsPureInferencePrivate M ε α ↔
      ∀ x_a x_b : X, dist x_a x_b ≤ α →
        ∀ S : Set Y, MeasurableSet S → (M x_a).real S ≤ Real.exp ε * (M x_b).real S := by
  rw [isPureInferencePrivate_iff_isApproxInferencePrivate_zero,
    isApproxInferencePrivate_iff_forall_measureReal]
  simp only [add_zero]

/-- Closed-ball characterization of `IsApproxInferencePrivate`: for every center $x \in \mathcal{X}$
and neighbor $x' \in B(x, \alpha)$, $M(x')$ and $M(x)$ are
$(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxInferencePrivate_iff_mem_metricClosedBall (M : X → Measure Y) (ε δ α : ℝ) :
    IsApproxInferencePrivate M ε δ α ↔
      ∀ x x' : X, x' ∈ metricClosedBall x α →
        IsApproxIndistinguishable ε δ (M x') (M x) := by
  simp only [isApproxInferencePrivate_iff, mem_metricClosedBall_iff]
  exact ⟨fun h x x' hx ↦ h x' x hx, fun h x_a x_b hx ↦ h x_b x_a hx⟩

/-- Eventwise probability inequality projection from `IsApproxInferencePrivate`. -/
lemma IsApproxInferencePrivate.measureReal_le {M : X → Measure Y} {ε δ α : ℝ}
    (h : IsApproxInferencePrivate M ε δ α) {x_a x_b : X} (hdist : dist x_a x_b ≤ α)
    {S : Set Y} (hS : MeasurableSet S) :
    (M x_a).real S ≤ Real.exp ε * (M x_b).real S + δ :=
  ((h x_a x_b hdist).approxIndistinguishableReal hS).1

/-- Eventwise probability inequality projection from `IsPureInferencePrivate`. -/
lemma IsPureInferencePrivate.measureReal_le {M : X → Measure Y} {ε α : ℝ}
    (h : IsPureInferencePrivate M ε α) {x_a x_b : X} (hdist : dist x_a x_b ≤ α)
    {S : Set Y} (hS : MeasurableSet S) :
    (M x_a).real S ≤ Real.exp ε * (M x_b).real S := by
  simpa using (h.isApproxInferencePrivate_zero.measureReal_le hdist hS)

/-- Parameter monotonicity for `IsApproxInferencePrivate`: relaxing $\varepsilon_1 \le
\varepsilon_2$ and $\delta_1 \le \delta_2$ while shrinking the privacy radius $\alpha_2 \le
\alpha_1$ preserves Inference Privacy. -/
theorem IsApproxInferencePrivate.mono {M : X → Measure Y} {ε₁ ε₂ δ₁ δ₂ α₁ α₂ : ℝ}
    (h : IsApproxInferencePrivate M ε₁ δ₁ α₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) (hα : α₂ ≤ α₁) :
    IsApproxInferencePrivate M ε₂ δ₂ α₂ :=
  fun x_a x_b hdist ↦ (h x_a x_b (hdist.trans hα)).mono hε hδ

/-- Radius antimonotonicity for `IsApproxInferencePrivate`: since $B(x, \alpha_2) \subseteq
B(x, \alpha_1)$ for $\alpha_2 \le \alpha_1$, an $\{(\varepsilon, \delta), \alpha_1\}$
inference-private mechanism is also $\{(\varepsilon, \delta), \alpha_2\}$ inference-private. -/
theorem IsApproxInferencePrivate.anti_radius {M : X → Measure Y} {ε δ α₁ α₂ : ℝ}
    (h : IsApproxInferencePrivate M ε δ α₁) (hα : α₂ ≤ α₁) :
    IsApproxInferencePrivate M ε δ α₂ :=
  h.mono le_rfl le_rfl hα

/-- Parameter monotonicity for `IsPureInferencePrivate`. -/
theorem IsPureInferencePrivate.mono {M : X → Measure Y} {ε₁ ε₂ α₁ α₂ : ℝ}
    (h : IsPureInferencePrivate M ε₁ α₁) (hε : ε₁ ≤ ε₂) (hα : α₂ ≤ α₁) :
    IsPureInferencePrivate M ε₂ α₂ :=
  IsApproxInferencePrivate.mono h hε le_rfl hα

/-- Pure $\{\varepsilon, \alpha\}$ Inference Privacy implies approximate $\{(\varepsilon, \delta),
\alpha\}$ Inference Privacy for every $\delta \ge 0$. -/
theorem IsPureInferencePrivate.isApproxInferencePrivate {M : X → Measure Y} {ε δ α : ℝ}
    (h : IsPureInferencePrivate M ε α) (hδ : 0 ≤ δ) :
    IsApproxInferencePrivate M ε δ α :=
  h.isApproxInferencePrivate_zero.mono le_rfl hδ le_rfl

/-- Constant finite-measure mechanisms satisfy $\{(0, 0), \alpha\}$ Inference Privacy for every
radius $\alpha \in \mathbb{R}$. -/
lemma isPureInferencePrivate_const (P : Measure Y) [IsFiniteMeasure P] (α : ℝ) :
    IsPureInferencePrivate (fun _ : X ↦ P) 0 α :=
  fun _ _ _ ↦ isApproxIndistinguishable_zero_zero_refl P

end InferencePrivacyDefs

section ZeroRadius

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace Y]

/-- On a separated metric space (`MetricSpace X`), every finite-measure-valued mechanism satisfies
pure $\{0, 0\}$ Inference Privacy at radius $\alpha = 0$. -/
lemma isPureInferencePrivate_zero_radius (M : X → Measure Y)
    [∀ x, IsFiniteMeasure (M x)] :
    IsPureInferencePrivate M 0 0 := by
  intro x_a x_b hdist
  have hEq : x_a = x_b := dist_le_zero.mp hdist
  subst hEq
  exact isApproxIndistinguishable_zero_zero_refl (M x_a)

/-- On a separated metric space (`MetricSpace X`), every finite-measure-valued mechanism satisfies
approximate $\{(\varepsilon, \delta), 0\}$ Inference Privacy at radius $\alpha = 0$ whenever
$\varepsilon, \delta \ge 0$. -/
lemma isApproxInferencePrivate_zero_radius (M : X → Measure Y)
    [∀ x, IsFiniteMeasure (M x)] {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxInferencePrivate M ε δ 0 :=
  ((isPureInferencePrivate_zero_radius M).mono hε le_rfl).isApproxInferencePrivate hδ

end ZeroRadius

/-! ### Comparison with Local Differential Privacy and Metric Differential Privacy -/

section PrivacyComparisons

variable {X Y : Type*} [MeasurableSpace Y]

/-- Eventwise real-probability characterization of $(\varepsilon, \delta)$ Local Differential
Privacy (`InformationTheory.IsMeasureLocalDP`) for finite-measure-valued mechanisms:
$\Pr[M(x_a) \in S] \le e^\varepsilon \Pr[M(x_b) \in S] + \delta$ for all $x_a, x_b \in \mathcal{X}$
and all measurable sets $S \subseteq \mathcal{Y}$. -/
theorem isMeasureLocalDP_iff_forall_measureReal (M : X → Measure Y)
    [∀ x, IsFiniteMeasure (M x)] (ε δ : ℝ) :
    IsMeasureLocalDP M ε δ ↔
      ∀ x_a x_b : X, ∀ S : Set Y, MeasurableSet S →
        (M x_a).real S ≤ Real.exp ε * (M x_b).real S + δ := by
  rw [isMeasureLocalDP_iff]
  refine ⟨fun h x_a x_b S hS ↦ ((h x_a x_b).approxIndistinguishableReal hS).1,
    fun h x_a x_b ↦ ?_⟩
  rw [isApproxIndistinguishable_iff_forall]
  intro S hS
  rw [approxIndistinguishableReal_iff]
  exact ⟨h x_a x_b S hS, h x_b x_a S hS⟩

variable [PseudoMetricSpace X]

/-- Every $(\varepsilon, \delta)$ locally differentially private mechanism satisfies
$\{(\varepsilon, \delta), \alpha\}$ Inference Privacy for every radius $\alpha \in \mathbb{R}$. -/
theorem isApproxInferencePrivate_of_isMeasureLocalDP {M : X → Measure Y} {ε δ : ℝ}
    (h : IsMeasureLocalDP M ε δ) (α : ℝ) :
    IsApproxInferencePrivate M ε δ α :=
  fun x_a x_b _ ↦ (isMeasureLocalDP_iff.mp h) x_a x_b

/-- Every $(\varepsilon, \delta)$ locally differentially private mechanism coincides with a
mechanism satisfying $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy for all non-negative
radii $\alpha \ge 0$ (the $\alpha \to \infty$ limit of Inference Privacy). -/
theorem isMeasureLocalDP_iff_forall_isApproxInferencePrivate
    (M : X → Measure Y) (ε δ : ℝ) :
    IsMeasureLocalDP M ε δ ↔
      ∀ α : ℝ, 0 ≤ α → IsApproxInferencePrivate M ε δ α := by
  rw [isMeasureLocalDP_iff]
  exact ⟨fun h α _ x_a x_b _ ↦ h x_a x_b,
    fun h x_a x_b ↦ h (dist x_a x_b) dist_nonneg x_a x_b le_rfl⟩

/-- If the distance between any two points of $\mathcal{X}$ is at most $\alpha$, then
$\{(\varepsilon, \delta), \alpha\}$ Inference Privacy coincides with $(\varepsilon, \delta)$ Local
Differential Privacy (`InformationTheory.IsMeasureLocalDP`). -/
theorem isApproxInferencePrivate_iff_isMeasureLocalDP_of_dist_le
    (M : X → Measure Y) (ε δ α : ℝ) (hdiam : ∀ x_a x_b : X, dist x_a x_b ≤ α) :
    IsApproxInferencePrivate M ε δ α ↔ IsMeasureLocalDP M ε δ := by
  rw [isMeasureLocalDP_iff]
  exact ⟨fun h x_a x_b ↦ h x_a x_b (hdiam x_a x_b),
    fun h x_a x_b _ ↦ h x_a x_b⟩

/-- **Bounded Metric Differential Privacy ($d_{\mathcal{X}}$-DP)** (Remark 3, equation (6)):
a randomized mechanism $M : \mathcal{X} \to \mathrm{Measure}\,\mathcal{Y}$ satisfies
$(\varepsilon, \delta)$ metric differential privacy if for all $x_a, x_b \in \mathcal{X}$,
$M(x_a)$ and $M(x_b)$ are $(\varepsilon d(x_a, x_b), \delta)$-indistinguishable. -/
def IsMetricDifferentiallyPrivate (M : X → Measure Y) (ε δ : ℝ) : Prop :=
  ∀ x_a x_b : X, IsApproxIndistinguishable (ε * dist x_a x_b) δ (M x_a) (M x_b)

/-- Unfolding formula for `IsMetricDifferentiallyPrivate`. -/
lemma isMetricDifferentiallyPrivate_def (M : X → Measure Y) (ε δ : ℝ) :
    IsMetricDifferentiallyPrivate M ε δ =
      (∀ x_a x_b : X, IsApproxIndistinguishable (ε * dist x_a x_b) δ (M x_a) (M x_b)) := rfl

/-- Characterization of `IsMetricDifferentiallyPrivate`. -/
@[grind =]
lemma isMetricDifferentiallyPrivate_iff (M : X → Measure Y) (ε δ : ℝ) :
    IsMetricDifferentiallyPrivate M ε δ ↔
      ∀ x_a x_b : X, IsApproxIndistinguishable (ε * dist x_a x_b) δ (M x_a) (M x_b) :=
  Iff.rfl

/-- Eventwise real-probability characterization of $(\varepsilon, \delta)$ Metric Differential
Privacy for finite-measure-valued mechanisms (equation (6)):
$\Pr[M(x_a) \in S] \le e^{\varepsilon d(x_a, x_b)} \Pr[M(x_b) \in S] + \delta$ for all
$x_a, x_b \in \mathcal{X}$ and all measurable sets $S \subseteq \mathcal{Y}$. -/
theorem isMetricDifferentiallyPrivate_iff_forall_measureReal (M : X → Measure Y)
    [∀ x, IsFiniteMeasure (M x)] (ε δ : ℝ) :
    IsMetricDifferentiallyPrivate M ε δ ↔
      ∀ x_a x_b : X, ∀ S : Set Y, MeasurableSet S →
        (M x_a).real S ≤ Real.exp (ε * dist x_a x_b) * (M x_b).real S + δ := by
  refine ⟨fun h x_a x_b S hS ↦ ((h x_a x_b).approxIndistinguishableReal hS).1,
    fun h x_a x_b ↦ ?_⟩
  rw [isApproxIndistinguishable_iff_forall]
  intro S hS
  rw [approxIndistinguishableReal_iff]
  exact ⟨h x_a x_b S hS, by simpa [dist_comm] using h x_b x_a S hS⟩

/-- Remark 3 bridge: any $(\varepsilon, \delta)$ metric differentially private mechanism with
$\varepsilon \ge 0$ satisfies $\{(\varepsilon \alpha, \delta), \alpha\}$ Inference Privacy for every
radius $\alpha \in \mathbb{R}$. -/
theorem IsMetricDifferentiallyPrivate.isApproxInferencePrivate {M : X → Measure Y} {ε δ : ℝ}
    (h : IsMetricDifferentiallyPrivate M ε δ) (hε : 0 ≤ ε) (α : ℝ) :
    IsApproxInferencePrivate M (ε * α) δ α :=
  fun x_a x_b hdist ↦ (h x_a x_b).mono (mul_le_mul_of_nonneg_left hdist hε) le_rfl

/-- Remark 3 unit-distance specialization: for any pair of inputs $x_a, x_b \in \mathcal{X}$ at unit
distance $d(x_a, x_b) = 1$, the metric differential privacy guarantee between $M(x_a)$ and $M(x_b)$
reduces to $(\varepsilon, \delta)$-indistinguishability. -/
lemma IsMetricDifferentiallyPrivate.isApproxIndistinguishable_of_dist_eq_one
    {M : X → Measure Y} {ε δ : ℝ} (h : IsMetricDifferentiallyPrivate M ε δ)
    {x_a x_b : X} (hd : dist x_a x_b = 1) :
    IsApproxIndistinguishable ε δ (M x_a) (M x_b) := by
  simpa [hd] using h x_a x_b

end PrivacyComparisons

end Papers.arxiv_2411_18746
