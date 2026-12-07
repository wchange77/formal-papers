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

public import Papers.arxiv_2411_18746.GaussianOutput

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Gauss-Input Mechanism, Theorem 3, Ratio Invariance, and Variance Calibration Bounds

This module formalizes Definition 5 (the Gauss-Input mechanism), Theorem 3, Appendix G, the
Section V $\alpha / \varepsilon$ ratio-invariance property, the Section
VI.c hybrid split-model post-processing guarantee, intended-domain non-vacuity witnesses, and the
sharp $\varepsilon > 1$ counterexample for the Dwork–Roth variance formula in Fengwei Tian and Ravi
Tandon, *Inference Privacy: Properties and Mechanisms* (`arXiv:2411.18746v1`):

1. **Definition 5 & Theorem 3: Gauss-Input Mechanism**:
   - `gaussInputVariance`, `gaussInputScale`:
     $\sigma^2 = 2 \ln\bigl(\frac{1.25}{\delta}\bigr) \frac{\alpha^2}{\varepsilon^2}$ and
     $\sigma = \sqrt{2 \ln\bigl(\frac{1.25}{\delta}\bigr)} \frac{\alpha}{\varepsilon}$
     (Definition 5, line 420 and Appendix G, line 880).
   - `gaussInputPerturbation`, `gaussInputMechanism`: input perturbation
     $A(x) + Z_2 = x + Z_2$ where $A = \mathrm{id}$ has global Lipschitz constant $1$, followed by
     post-processing through an arbitrary measurable model $C :
     \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_1 \to Y$, so that
     $M_{\mathrm{Gi}}(x) = C(x + Z_2)$ (`gaussInputMechanism_eq_map_gaussOutputMechanism_id`,
     Remark 10 & Appendix G equation (58), line 891).
   - **Theorem 3**:
     - `isApproxInferencePrivate_gaussInputScale_of_gaussianQ_le` and
       `isApproxInferencePrivate_gaussInputScale_of_two_mul_gaussianQ_le`: Theorem 3 for arbitrary
       input noise scale $\sigma > 0$ satisfying the one-sided or two-sided Gaussian tail bound
       (equations (68)–(72)).
     - `isApproxInferencePrivate_gaussInputPerturbation` and
       `isApproxInferencePrivate_gaussInputMechanism`: Theorem 3 for the Dwork–Roth variance
       calibration $\sigma^2 = 2 \ln(1.25 / \delta) \alpha^2 / \varepsilon^2$ under the full
       classical regime $\varepsilon \in (0, 1]$, $\delta \in (0, 1)$, valid for any measurable
       model $C$ without requiring $C$ to have a finite Lipschitz constant (Remark 10, lines
       431–437).
2. **Section V $\alpha / \varepsilon$ ratio invariance & Section VI.c hybrid split models**:
   - `gaussOutputVariance_mul_left`, `gaussOutputScale_mul_left`,
     `gaussOutputMechanism_scale_invariant`, `gaussInputVariance_mul_left`,
     `gaussInputScale_mul_left`, `gaussInputMechanism_scale_invariant`, and the explicit
     `Table \ref{table}` (Figure 6) equivalence $(\alpha, \varepsilon) = (1 / 100, 1 / 10)$ vs.
     $(1 / 10, 1)$ (Section V, lines 505–509).
   - `isApproxInferencePrivate_hybridGaussOutput`: Section VI.c hybrid model $C = C_2 \circ C_1$
     where only the first half $C_1$ is $\mu_{C_1}$-Lipschitz and $C_2$ is an arbitrary measurable
     post-processing map.
3. **Intended-domain non-vacuity witnesses and $\varepsilon > 1$ counterexample**:
   - `exists_nontrivial_gaussOutputMechanism` and `exists_nontrivial_gaussInputMechanism`: concrete
     intended-domain witnesses on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ with the
     experimental parameters $\alpha = 1 / 10$, $\varepsilon = 1$, $\delta = 10^{-5}$ from Section
     V (Figures 3–5 and `Table \ref{table}`, Figure 6).
   - `globalLipschitzConst_id_fin1`, `not_isApproxInferencePrivate_gaussOutputMechanism_large_eps`,
     and `not_isApproxInferencePrivate_gaussInputMechanism_large_eps`: counterexample on
     $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$ with $C = \mathrm{id}$ (exact
     $\ell_2$ global Lipschitz constant $\mu_C = 1$), $\alpha = 1$, $\delta = 1 / 4$, and
     $\varepsilon = 10 > 1$, demonstrating that the unqualified Dwork–Roth variance formula
     $\sigma^2 = 2 \ln(1.25 / \delta) (\alpha \mu_C)^2 / \varepsilon^2$ does not satisfy
     $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy for arbitrarily large $\varepsilon > 1$.

## Main declarations

- `Papers.arxiv_2411_18746.gaussInputVariance`,
  `Papers.arxiv_2411_18746.gaussInputScale`,
  `Papers.arxiv_2411_18746.gaussInputPerturbation`,
  `Papers.arxiv_2411_18746.gaussInputMechanism`:
  Definition 5 (Gauss-Input mechanism).
- `Papers.arxiv_2411_18746.gaussInputMechanism_eq_map_gaussOutputMechanism_id`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussInputScale_of_gaussianQ_le`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussInputScale_of_two_mul_gaussianQ_le`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussInputPerturbation`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussInputMechanism`:
  Theorem 3 and Appendix G proof of $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy for the
  Gauss-Input mechanism.
- `Papers.arxiv_2411_18746.gaussOutputMechanism_scale_invariant`,
  `Papers.arxiv_2411_18746.gaussInputMechanism_scale_invariant`,
  `Papers.arxiv_2411_18746.gaussOutputMechanism_table1_param_eq`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_hybridGaussOutput`:
  Section V $\alpha / \varepsilon$ ratio invariance and Section VI.c hybrid split-model guarantee.
- `Papers.arxiv_2411_18746.exists_nontrivial_gaussOutputMechanism`,
  `Papers.arxiv_2411_18746.exists_nontrivial_gaussInputMechanism`,
  `Papers.arxiv_2411_18746.globalLipschitzConst_id_fin1`,
  `Papers.arxiv_2411_18746.not_isApproxInferencePrivate_gaussOutputMechanism_large_eps`,
  `Papers.arxiv_2411_18746.not_isApproxInferencePrivate_gaussInputMechanism_large_eps`:
  intended-domain witnesses and large-$\varepsilon$ counterexample.

## Source correspondence

From `main.tex` (`arXiv:2411.18746v1`), Sections IV–VI and Appendix
G:

- Equations (11)–(13) and Definition 5 (lines 398–422):
  `Papers.arxiv_2411_18746.gaussInputVariance`,
  `Papers.arxiv_2411_18746.gaussInputScale`,
  `Papers.arxiv_2411_18746.gaussInputPerturbation`,
  `Papers.arxiv_2411_18746.gaussInputMechanism`,
  `Papers.arxiv_2411_18746.gaussInputMechanism_eq_map_gaussOutputMechanism_id`.
- Theorem 3, Remark 10 & Appendix `\label{Gauss-Input}` (lines 427–437, 873–967, equations
  (56)–(72)):
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussInputScale_of_gaussianQ_le`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussInputScale_of_two_mul_gaussianQ_le`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussInputPerturbation`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussInputMechanism`.
- Section V ratio invariance & `Table \ref{table}` (Figure 6) parameter equality (lines 505–509):
  `Papers.arxiv_2411_18746.gaussOutputVariance_mul_left`,
  `Papers.arxiv_2411_18746.gaussOutputScale_mul_left`,
  `Papers.arxiv_2411_18746.gaussOutputMechanism_scale_invariant`,
  `Papers.arxiv_2411_18746.gaussInputVariance_mul_left`,
  `Papers.arxiv_2411_18746.gaussInputScale_mul_left`,
  `Papers.arxiv_2411_18746.gaussInputMechanism_scale_invariant`,
  `Papers.arxiv_2411_18746.gaussOutputMechanism_table1_param_eq`.
- Section VI.c hybrid split-model discussion (line 538):
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_hybridGaussOutput`.

## Formalization Notes

See `globalLipschitzConst_id_fin1`, `not_isApproxInferencePrivate_gaussOutputMechanism_large_eps`,
`not_isApproxInferencePrivate_gaussInputMechanism_large_eps`, and
`README.md#formalization-notes` for the counterexample showing that the Dwork–Roth variance
formula in Definitions 4–5 and Theorems 2–3 requires a small-$\varepsilon$ bound (such as
$\varepsilon \in (0, 1]$ with $\delta \in (0, 1)$) and fails at $\varepsilon = 10$,
$\delta = 1 / 4$, $\alpha = 1$, $\mu_C = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2411_18746

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

/-! ### Definition 5 & Theorem 3: The Gauss-Input Mechanism -/

section GaussInputMechanism

variable {ι₁ : Type*} [Fintype ι₁] {Y : Type*} [MeasurableSpace Y]

/-- Coordinatewise noise variance
$\sigma^2 = 2 \ln\bigl(\frac{1.25}{\delta}\bigr) \frac{\alpha^2}{\varepsilon^2}$ of the
Gauss-Input mechanism (Definition 5, line 420 and Appendix G, line 880). -/
noncomputable def gaussInputVariance (α ε δ : ℝ) : ℝ :=
  2 * Real.log (1.25 / δ) * α ^ 2 / ε ^ 2

/-- Unfolding formula for `gaussInputVariance`. -/
lemma gaussInputVariance_def (α ε δ : ℝ) :
    gaussInputVariance α ε δ = 2 * Real.log (1.25 / δ) * α ^ 2 / ε ^ 2 := rfl

/-- `gaussInputVariance α ε δ` is the $\mu_C = 1$ specialization of `gaussOutputVariance`
(Section IV, lines 405–412 and Appendix G, lines 885–893). -/
@[simp, grind =]
lemma gaussInputVariance_eq_gaussOutputVariance_one (α ε δ : ℝ) :
    gaussInputVariance α ε δ = gaussOutputVariance 1 α ε δ := by
  simp [gaussInputVariance_def, gaussOutputVariance_def]

/-- Coordinatewise standard deviation
$\sigma = \sqrt{2 \ln\bigl(\frac{1.25}{\delta}\bigr)} \frac{\alpha}{\varepsilon}$ of the
Gauss-Input mechanism (Appendix G, line 956). -/
noncomputable def gaussInputScale (α ε δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (1.25 / δ)) * α / ε

/-- Unfolding formula for `gaussInputScale`. -/
lemma gaussInputScale_def (α ε δ : ℝ) :
    gaussInputScale α ε δ = Real.sqrt (2 * Real.log (1.25 / δ)) * α / ε := rfl

/-- `gaussInputScale α ε δ` is the $\mu_C = 1$ specialization of `gaussOutputScale`. -/
@[simp, grind =]
lemma gaussInputScale_eq_gaussOutputScale_one (α ε δ : ℝ) :
    gaussInputScale α ε δ = gaussOutputScale 1 α ε δ := by
  simp [gaussInputScale_def, gaussOutputScale_def]

/-- Positivity of `gaussInputScale` when $\alpha, \varepsilon > 0$ and $0 < \delta < 1.25$. -/
lemma gaussInputScale_pos {α ε δ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1.25) :
    0 < gaussInputScale α ε δ := by
  rw [gaussInputScale_eq_gaussOutputScale_one]
  exact gaussOutputScale_pos zero_lt_one hα hε hδ₀ hδ₁

/-- Direct input-perturbation mechanism $A(x) + Z_2 = x + Z_2$ on
`EuclideanSpace ℝ ι₁` before applying the pre-trained model $C$ (Section IV, equation (12), line
407 and Appendix G, lines 885–896). -/
noncomputable def gaussInputPerturbation (α ε δ : ℝ)
    (x : EuclideanSpace ℝ ι₁) : Measure (EuclideanSpace ℝ ι₁) :=
  gaussianEuclideanMeasure x (gaussInputScale α ε δ)

/-- Unfolding formula for `gaussInputPerturbation`. -/
lemma gaussInputPerturbation_def (α ε δ : ℝ) (x : EuclideanSpace ℝ ι₁) :
    gaussInputPerturbation α ε δ x =
      gaussianEuclideanMeasure x (gaussInputScale α ε δ) := rfl

/-- `gaussInputPerturbation α ε δ` coincides with `gaussOutputMechanism id 1 α ε δ`
(Section IV, lines 405–410 and Appendix G, lines 885–893). -/
theorem gaussInputPerturbation_eq_gaussOutputMechanism_id (α ε δ : ℝ) :
    (gaussInputPerturbation α ε δ :
      EuclideanSpace ℝ ι₁ → Measure (EuclideanSpace ℝ ι₁)) =
      gaussOutputMechanism id 1 α ε δ := by
  ext x : 1
  simp [gaussInputPerturbation_def, gaussOutputMechanism_def]

/-- **Definition 5 (Gauss-Input Mechanism, lines 414–422, equation (13) & Appendix G, lines
876–881)**:
given any pre-trained model $C : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_1 \to Y$,
`gaussInputMechanism C α ε δ x` is the distribution of $C(x + Z_2)$, where $Z_2 \sim
\mathcal{N}(0, \sigma^2 I)$ with $\sigma^2 = 2 \ln(1.25 / \delta) \alpha^2 / \varepsilon^2$. -/
noncomputable def gaussInputMechanism
    (C : EuclideanSpace ℝ ι₁ → Y) (α ε δ : ℝ)
    (x : EuclideanSpace ℝ ι₁) : Measure Y :=
  (gaussInputPerturbation α ε δ x).map C

/-- Unfolding formula for `gaussInputMechanism`. -/
lemma gaussInputMechanism_def
    (C : EuclideanSpace ℝ ι₁ → Y) (α ε δ : ℝ) (x : EuclideanSpace ℝ ι₁) :
    gaussInputMechanism C α ε δ x =
      (gaussInputPerturbation α ε δ x).map C := rfl

/-- When $C$ is measurable, every output distribution of `gaussInputMechanism C α ε δ` is a
probability measure. -/
lemma isProbabilityMeasure_gaussInputMechanism
    {C : EuclideanSpace ℝ ι₁ → Y} (hC : Measurable C) (α ε δ : ℝ)
    (x : EuclideanSpace ℝ ι₁) :
    IsProbabilityMeasure (gaussInputMechanism C α ε δ x) := by
  rw [gaussInputMechanism_def, gaussInputPerturbation_def]
  exact (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).mpr inferInstance

/-- Appendix G factorization (equation (58), line 891 and Remark 10, line 434):
$M_{\mathrm{Gi}}(x) = C \circ (A(x) + Z_2)$ is the post-processing of the identity-model
Gauss-Output mechanism `gaussOutputMechanism id 1 α ε δ` by $C$. -/
theorem gaussInputMechanism_eq_map_gaussOutputMechanism_id
    (C : EuclideanSpace ℝ ι₁ → Y) (α ε δ : ℝ) (x : EuclideanSpace ℝ ι₁) :
    gaussInputMechanism C α ε δ x =
      (gaussOutputMechanism id 1 α ε δ x).map C := by
  rw [gaussInputMechanism_def, gaussInputPerturbation_eq_gaussOutputMechanism_id]

/-- **Theorem 3 for general noise scale $\sigma > 0$ (one-sided Gaussian tail bound, Appendix G)**:
for any measurable model $C : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_1 \to Y$, $\alpha, \sigma
> 0$, $\varepsilon \ge 0$, and
$\mathrm{gaussianQ}\bigl(\frac{\sigma \varepsilon}{\alpha} - \frac{\alpha}{2\sigma}\bigr) \le
\delta$, the input-perturbed mechanism $x \mapsto C(x + \sigma Z)$ satisfies
$\{(\varepsilon, \delta), \alpha\}$ Inference Privacy. -/
theorem isApproxInferencePrivate_gaussInputScale_of_gaussianQ_le
    {C : EuclideanSpace ℝ ι₁ → Y} {α σ ε δ : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hε : 0 ≤ ε) (hC : Measurable C)
    (hδ : gaussianQ (σ * ε / α - α / (2 * σ)) ≤ δ) :
    IsApproxInferencePrivate
      (fun x ↦ (gaussianEuclideanMeasure x σ).map C) ε δ α := by
  have hid : IsApproxInferencePrivate
      (fun x : EuclideanSpace ℝ ι₁ ↦ gaussianEuclideanMeasure (id x) σ) ε δ α :=
    isApproxInferencePrivate_gaussOutputScale_of_gaussianQ_le
      zero_lt_one hα hσ hε isGlobalLpLipschitz_id (by simpa using hδ)
  exact hid.map hC

/-- **Theorem 3 for general noise scale $\sigma > 0$ (two-sided Gaussian tail bound, Appendix G
equations (70)–(72))**:
if $2\,\mathrm{gaussianQ}\bigl(\frac{\sigma \varepsilon}{\alpha} - \frac{\alpha}{2\sigma}\bigr) \le
\delta$, then $x \mapsto C(x + \sigma Z)$ satisfies $\{(\varepsilon, \delta), \alpha\}$ Inference
Privacy for any measurable model $C$. -/
theorem isApproxInferencePrivate_gaussInputScale_of_two_mul_gaussianQ_le
    {C : EuclideanSpace ℝ ι₁ → Y} {α σ ε δ : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hε : 0 ≤ ε) (hC : Measurable C)
    (hδ : 2 * gaussianQ (σ * ε / α - α / (2 * σ)) ≤ δ) :
    IsApproxInferencePrivate
      (fun x ↦ (gaussianEuclideanMeasure x σ).map C) ε δ α := by
  refine isApproxInferencePrivate_gaussInputScale_of_gaussianQ_le hα hσ hε hC ?_
  have hq : 0 ≤ gaussianQ (σ * ε / α - α / (2 * σ)) := gaussianQ_nonneg _
  linarith

/-- Appendix G intermediate guarantee (lines 893–964): the direct input perturbation
$A(x) + Z_2 = x + Z_2$ (`gaussInputPerturbation α ε δ`) satisfies
$\{(\varepsilon, \delta), \alpha\}$ Inference Privacy for $\alpha > 0$, $\varepsilon \in (0, 1]$,
and $\delta \in (0, 1)$. -/
theorem isApproxInferencePrivate_gaussInputPerturbation {α ε δ : ℝ}
    (hα : 0 < α) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    IsApproxInferencePrivate
      (gaussInputPerturbation α ε δ :
        EuclideanSpace ℝ ι₁ → Measure (EuclideanSpace ℝ ι₁)) ε δ α := by
  rw [gaussInputPerturbation_eq_gaussOutputMechanism_id]
  exact isApproxInferencePrivate_gaussOutputMechanism
    zero_lt_one hα hε₀ hε₁ hδ₀ hδ₁ isGlobalLpLipschitz_id

/-- **Theorem 3 (Gauss-Input Mechanism satisfies $\{(\varepsilon, \delta), \alpha\}$ Inference
Privacy, lines 427–429 & Appendix G)**:
for any measurable pre-trained model $C : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_1 \to Y$
(without any Lipschitz restriction on $C$), $\alpha > 0$, $\varepsilon \in (0, 1]$, and
$\delta \in (0, 1)$, `gaussInputMechanism C α ε δ` satisfies
$\{(\varepsilon, \delta), \alpha\}$ Inference Privacy. -/
theorem isApproxInferencePrivate_gaussInputMechanism
    {C : EuclideanSpace ℝ ι₁ → Y} {α ε δ : ℝ}
    (hα : 0 < α) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hC : Measurable C) :
    IsApproxInferencePrivate (gaussInputMechanism C α ε δ) ε δ α :=
  (isApproxInferencePrivate_gaussInputPerturbation hα hε₀ hε₁ hδ₀ hδ₁).map hC

end GaussInputMechanism

/-! ### Section V $\alpha / \varepsilon$ Ratio Invariance and Section VI.c Hybrid Split Models -/

section RatioInvarianceAndHybrid

variable {ι₁ ι₂ : Type*} [Fintype ι₂] {Y : Type*} [MeasurableSpace Y]

/-- Simultaneous rescaling $(\alpha, \varepsilon) \mapsto (c \alpha, c \varepsilon)$ for $c \neq 0$
leaves `gaussOutputVariance` invariant (Section V, lines 506–509). -/
@[simp, grind =]
theorem gaussOutputVariance_mul_left (μ_C α ε δ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    gaussOutputVariance μ_C (c * α) (c * ε) δ =
      gaussOutputVariance μ_C α ε δ := by
  simp only [gaussOutputVariance_def]
  field_simp [hc]

/-- Simultaneous rescaling $(\alpha, \varepsilon) \mapsto (c \alpha, c \varepsilon)$ for $c \neq 0$
leaves `gaussOutputScale` invariant (Section V, lines 506–509). -/
@[simp, grind =]
theorem gaussOutputScale_mul_left (μ_C α ε δ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    gaussOutputScale μ_C (c * α) (c * ε) δ =
      gaussOutputScale μ_C α ε δ := by
  simp only [gaussOutputScale_def]
  field_simp [hc]

/-- Simultaneous rescaling $(\alpha, \varepsilon) \mapsto (c \alpha, c \varepsilon)$ for $c \neq 0$
leaves the Gauss-Output mechanism distribution identical (Section V, lines 505–509). -/
theorem gaussOutputMechanism_scale_invariant
    (C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂) (μ_C α ε δ : ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    gaussOutputMechanism C μ_C (c * α) (c * ε) δ =
      gaussOutputMechanism C μ_C α ε δ := by
  ext x : 1
  simp [gaussOutputMechanism_def, gaussOutputScale_mul_left μ_C α ε δ hc]

/-- Exact `Table \ref{table}` (Figure 6) parameter identity (Section V, line 506): the
Gauss-Output mechanism at $(\alpha, \varepsilon) = (1 / 100, 1 / 10)$ has the exact same output
distribution as at $(\alpha, \varepsilon) = (1 / 10, 1)$ for every model $C$, Lipschitz bound
$\mu_C$, and $\delta$. -/
theorem gaussOutputMechanism_table1_param_eq
    (C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂) (μ_C δ : ℝ) :
    gaussOutputMechanism C μ_C (1 / 100) (1 / 10) δ =
      gaussOutputMechanism C μ_C (1 / 10) 1 δ := by
  have hscale : gaussOutputScale μ_C (1 / 100) (1 / 10) δ =
      gaussOutputScale μ_C (1 / 10) 1 δ := by
    simp only [gaussOutputScale_def]
    ring
  ext x : 1
  rw [gaussOutputMechanism_def, gaussOutputMechanism_def, hscale]

/-- Simultaneous rescaling $(\alpha, \varepsilon) \mapsto (c \alpha, c \varepsilon)$ for $c \neq 0$
leaves `gaussInputVariance` invariant (Section V, lines 506–509). -/
@[grind =]
theorem gaussInputVariance_mul_left (α ε δ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    gaussInputVariance (c * α) (c * ε) δ = gaussInputVariance α ε δ := by
  simp [gaussInputVariance_eq_gaussOutputVariance_one,
    gaussOutputVariance_mul_left 1 α ε δ hc]

/-- Simultaneous rescaling $(\alpha, \varepsilon) \mapsto (c \alpha, c \varepsilon)$ for $c \neq 0$
leaves `gaussInputScale` invariant. -/
@[grind =]
theorem gaussInputScale_mul_left (α ε δ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    gaussInputScale (c * α) (c * ε) δ = gaussInputScale α ε δ := by
  simp [gaussInputScale_eq_gaussOutputScale_one,
    gaussOutputScale_mul_left 1 α ε δ hc]

/-- Simultaneous rescaling $(\alpha, \varepsilon) \mapsto (c \alpha, c \varepsilon)$ for $c \neq 0$
leaves the Gauss-Input mechanism distribution identical. -/
theorem gaussInputMechanism_scale_invariant [Fintype ι₁]
    (C : EuclideanSpace ℝ ι₁ → Y) (α ε δ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    gaussInputMechanism C (c * α) (c * ε) δ =
      gaussInputMechanism C α ε δ := by
  ext x : 1
  simp [gaussInputMechanism_def, gaussInputPerturbation_def,
    gaussOutputScale_mul_left 1 α ε δ hc]

/-- **Section VI.c Hybrid Split-Model Guarantee for Gaussian Perturbation (line 538)**:
if a hybrid model factors as $C = C_2 \circ C_1$ where the initial segment
$C_1 : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_1 \to
\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_2$ is $\ell_2$ $\mu_{C_1}$-Lipschitz ($\mu_{C_1} > 0$,
e.g., $\mu_{C_1} = 1$) and the second half
$C_2 : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_2 \to Y$
is an arbitrary measurable map, then injecting Gaussian noise after $C_1$ and post-processing by
$C_2$ satisfies $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy. -/
theorem isApproxInferencePrivate_hybridGaussOutput [Fintype ι₁]
    {C₁ : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂}
    {C₂ : EuclideanSpace ℝ ι₂ → Y} {μ₁ α ε δ : ℝ}
    (hμ₁ : 0 < μ₁) (hα : 0 < α) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hC₁ : IsGlobalLpLipschitz C₁ μ₁) (hC₂ : Measurable C₂) :
    IsApproxInferencePrivate
      (fun x ↦ (gaussOutputMechanism C₁ μ₁ α ε δ x).map C₂) ε δ α :=
  (isApproxInferencePrivate_gaussOutputMechanism hμ₁ hα hε₀ hε₁ hδ₀ hδ₁ hC₁).map hC₂

end RatioInvarianceAndHybrid

/-! ### Intended-Domain Non-Vacuity Witnesses and $\varepsilon > 1$ Variance Counterexample -/

section NonVacuityAndCounterexample

/-- Concrete intended-domain non-vacuity witness for Theorem 2: on the $2$-dimensional Euclidean
space $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ with the $1$-Lipschitz identity model
$C = \mathrm{id}$ and the Section V experimental parameters $\alpha = 1 / 10$, $\varepsilon = 1$,
$\delta = 10^{-5}$, `gaussOutputMechanism` is a probability-measure mechanism satisfying
$\{(\varepsilon, \delta), \alpha\}$ Inference Privacy. -/
theorem exists_nontrivial_gaussOutputMechanism :
    ∃ (C : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (μ_C α ε δ : ℝ),
      0 < μ_C ∧ 0 < α ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧
      Function.Injective C ∧
      IsGlobalLpLipschitz C μ_C ∧
      (∀ x, IsProbabilityMeasure (gaussOutputMechanism C μ_C α ε δ x)) ∧
      IsApproxInferencePrivate (gaussOutputMechanism C μ_C α ε δ) ε δ α := by
  refine ⟨id, 1, 1 / 10, 1, 1 / 100000, zero_lt_one, by norm_num, zero_lt_one, le_rfl,
    by norm_num, by norm_num, Function.injective_id, isGlobalLpLipschitz_id,
    fun x ↦ inferInstance,
    isApproxInferencePrivate_gaussOutputMechanism zero_lt_one (by norm_num) zero_lt_one le_rfl
      (by norm_num) (by norm_num) isGlobalLpLipschitz_id⟩

/-- Concrete intended-domain non-vacuity witness for Theorem 3: on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ with the Section V experimental parameters
$\alpha = 1 / 10$, $\varepsilon = 1$, $\delta = 10^{-5}$, `gaussInputMechanism` is a
probability-measure mechanism satisfying $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy. -/
theorem exists_nontrivial_gaussInputMechanism :
    ∃ (C : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (α ε δ : ℝ),
      0 < α ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧
      Function.Injective C ∧
      Measurable C ∧
      (∀ x, IsProbabilityMeasure (gaussInputMechanism C α ε δ x)) ∧
      IsApproxInferencePrivate (gaussInputMechanism C α ε δ) ε δ α := by
  refine ⟨id, 1 / 10, 1, 1 / 100000, by norm_num, zero_lt_one, le_rfl,
    by norm_num, by norm_num, Function.injective_id, measurable_id,
    isProbabilityMeasure_gaussInputMechanism measurable_id (1 / 10) 1 (1 / 100000),
    isApproxInferencePrivate_gaussInputMechanism (by norm_num) zero_lt_one le_rfl
      (by norm_num) (by norm_num) measurable_id⟩

/-- Evaluating `gaussianEuclideanMeasure u σ` (for $\sigma > 0$) on a half-space
$\{y \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1) \mid t < y\,0\}$ yields the
Gaussian tail probability $\mathrm{gaussianQ}\bigl(\frac{t - u\,0}{\sigma}\bigr)$. -/
lemma gaussianEuclideanMeasure_fin1_measureReal_Ioi
    (u : EuclideanSpace ℝ (Fin 1)) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (gaussianEuclideanMeasure u σ).real {y : EuclideanSpace ℝ (Fin 1) | t < y 0} =
      gaussianQ ((t - u 0) / σ) := by
  have hpre : {y : EuclideanSpace ℝ (Fin 1) | t < y 0} =
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ⁻¹' Set.Ioi t := rfl
  have heval_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hmap_eval : (gaussianEuclideanMeasure u σ).map (fun y ↦ y 0) =
      (gaussianReal 0 1).map (fun w : ℝ ↦ u 0 + σ * w) := by
    have h1 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
        (Function.eval (0 : Fin 1)) ∘ WithLp.ofLp := rfl
    rw [h1, ← Measure.map_map (measurable_pi_apply (0 : Fin 1))
      (WithLp.measurable_ofLp 2 (Fin 1 → ℝ)),
      gaussianEuclideanMeasure_map_ofLp, gaussianPiMeasure_def]
    have hmp := MeasureTheory.measurePreserving_eval
      (fun i : Fin 1 ↦ gaussianReal (u i) (Real.toNNReal (σ ^ 2))) (0 : Fin 1)
    rw [hmp.map_eq, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg σ)]
  rw [hpre, Measure.real_def, ← Measure.map_apply heval_meas measurableSet_Ioi,
    hmap_eval,
    Measure.map_apply (by fun_prop) measurableSet_Ioi,
    ← Measure.real_def, gaussianQ_eq_measureReal_Ioi]
  congr 1
  ext w
  simp only [Set.mem_preimage, Set.mem_Ioi]
  rw [← sub_lt_iff_lt_add', ← div_lt_iff₀' hσ]

/-- The exact $\ell_2$ global Lipschitz constant of the identity map on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$ equals $1$ (certifying $\mu_C = 1$
for the counterexample in `not_isApproxInferencePrivate_gaussOutputMechanism_large_eps`). -/
theorem globalLipschitzConst_id_fin1 :
    globalLipschitzConst (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) = 1 := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hne : x₀ ≠ 0 := by
    intro h
    have h0 : x₀ 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun v ↦ v 0) h
    simp [x₀] at h0
  refine globalLipschitzConst_eq_of_isGlobalLpLipschitz isGlobalLpLipschitz_id hne ?_
  have hpos : ‖x₀ - 0‖ ≠ 0 := (norm_sub_pos_iff.mpr hne).ne'
  exact div_self hpos

/-- **Counterexample for the unqualified Dwork–Roth variance formula at $\varepsilon > 1$
(`README.md#formalization-notes`)**:
on $E = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$ with the $1$-Lipschitz identity
model $C = \mathrm{id}$ (exact $\ell_2$ global Lipschitz constant $\mu_C = 1 > 0$), radius
$\alpha = 1 > 0$, $\delta = 1 / 4 \in (0, 1)$, and $\varepsilon = 10 > 1$, the Gauss-Output
mechanism `gaussOutputMechanism id 1 1 10 (1 / 4)` with variance
$\sigma^2 = 2 \ln(1.25 / \delta) (\alpha \mu_C)^2 / \varepsilon^2$ does **not** satisfy
$\{(10, 1 / 4), 1\}$ Inference Privacy. -/
theorem not_isApproxInferencePrivate_gaussOutputMechanism_large_eps :
    ¬ IsApproxInferencePrivate
      (gaussOutputMechanism (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        1 1 10 (1 / 4))
      10 (1 / 4) 1 := by
  intro hpriv
  let x_a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let x_b : EuclideanSpace ℝ (Fin 1) := 0
  have hdist : dist x_a x_b ≤ 1 := by
    rw [dist_zero_right, PiLp.norm_eq_of_L2]
    simp [x_a]
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | (1 : ℝ) < y 0}
  have hS : MeasurableSet S :=
    measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hineq := ((hpriv x_a x_b hdist).approxIndistinguishableReal hS).1
  let σ : ℝ := gaussOutputScale 1 1 10 (1 / 4)
  have hσ_pos : 0 < σ :=
    gaussOutputScale_pos zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hxa : (gaussOutputMechanism id 1 1 10 (1 / 4) x_a).real S = 1 / 2 := by
    change (gaussianEuclideanMeasure x_a σ).real S = 1 / 2
    rw [gaussianEuclideanMeasure_fin1_measureReal_Ioi x_a hσ_pos 1]
    have hx0 : x_a 0 = 1 := rfl
    rw [hx0, sub_self, zero_div, gaussianQ_zero]
  have hxb : (gaussOutputMechanism id 1 1 10 (1 / 4) x_b).real S =
      gaussianQ (1 / σ) := by
    change (gaussianEuclideanMeasure x_b σ).real S = gaussianQ (1 / σ)
    rw [gaussianEuclideanMeasure_fin1_measureReal_Ioi x_b hσ_pos 1]
    have hx0 : x_b 0 = 0 := rfl
    rw [hx0, sub_zero]
  rw [hxa, hxb] at hineq
  have hσ_sq : σ ^ 2 = Real.log 5 / 50 := by
    have hsq := gaussOutputScale_sq (μ_C := 1) (α := 1) (ε := 10) (δ := 1 / 4)
      (by norm_num) (by norm_num)
    change σ ^ 2 = gaussOutputVariance 1 1 10 (1 / 4) at hsq
    rw [hsq, gaussOutputVariance_def]
    have hdiv : (1.25 / (1 / 4 : ℝ)) = 5 := by norm_num
    rw [hdiv]
    ring
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog5_lt_two : Real.log 5 < 2 := by
    have hexp1 : (5 / 2 : ℝ) < Real.exp 1 :=
      (by norm_num : (5 / 2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
    have h5_lt : (5 : ℝ) < Real.exp (2 : ℝ) := by
      have hsq : (5 / 2 : ℝ) ^ (2 : ℕ) < Real.exp 1 ^ (2 : ℕ) :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      have hexp2 : Real.exp 1 ^ (2 : ℕ) = Real.exp (2 : ℝ) := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith [show (5 : ℝ) < (5 / 2 : ℝ) ^ (2 : ℕ) by norm_num]
    simpa using Real.log_lt_log (by norm_num) h5_lt
  have hq_le : gaussianQ (1 / σ) ≤ (1 / 2) * Real.exp (-25 / Real.log 5) := by
    have hm := gaussianQ_le_half_mul_exp_neg_sq_div_two (one_div_nonneg.mpr hσ_pos.le)
    have hexp_eq : -(1 / σ) ^ 2 / 2 = -25 / Real.log 5 := by
      rw [one_div_pow, hσ_sq]
      field_simp [hlog5_pos.ne']
      ring
    rwa [hexp_eq] at hm
  have hexp_lt : Real.exp 10 * gaussianQ (1 / σ) < 1 / 4 := by
    calc
      Real.exp 10 * gaussianQ (1 / σ)
          ≤ Real.exp 10 * ((1 / 2) * Real.exp (-25 / Real.log 5)) :=
        mul_le_mul_of_nonneg_left hq_le (Real.exp_pos 10).le
      _ = (1 / 2) * Real.exp (10 - 25 / Real.log 5) := by
        rw [sub_eq_add_neg, neg_div, Real.exp_add]
        ring
      _ < (1 / 2) * Real.exp (-1) := by
        refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
        have h1 : (25 / 2 : ℝ) < 25 / Real.log 5 :=
          div_lt_div_of_pos_left (by norm_num) hlog5_pos hlog5_lt_two
        linarith
      _ < (1 / 2) * (1 / 2) := by
        refine mul_lt_mul_of_pos_left ?_ (by norm_num)
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        norm_num
        exact (by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
      _ = 1 / 4 := by norm_num
  linarith

/-- **Counterexample for the Gauss-Input mechanism at $\varepsilon = 10 > 1$**:
on $E = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$ with $C = \mathrm{id}$,
$\alpha = 1$, $\delta = 1 / 4$, and $\varepsilon = 10 > 1$, `gaussInputMechanism id 1 10 (1 / 4)`
does **not** satisfy $\{(10, 1 / 4), 1\}$ Inference Privacy. -/
theorem not_isApproxInferencePrivate_gaussInputMechanism_large_eps :
    ¬ IsApproxInferencePrivate
      (gaussInputMechanism (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        1 10 (1 / 4))
      10 (1 / 4) 1 := by
  have heq : gaussInputMechanism (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      1 10 (1 / 4) =
      gaussOutputMechanism (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        1 1 10 (1 / 4) := by
    ext x : 1
    rw [gaussInputMechanism_eq_map_gaussOutputMechanism_id, Measure.map_id]
  rw [heq]
  exact not_isApproxInferencePrivate_gaussOutputMechanism_large_eps

end NonVacuityAndCounterexample

end Papers.arxiv_2411_18746
