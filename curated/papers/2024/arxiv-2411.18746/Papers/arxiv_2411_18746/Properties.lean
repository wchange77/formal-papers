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

public import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2411_18746.Defs

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Properties of Inference Privacy: Post-Processing and Composition

This module formalizes Propositions 1, 2, and 3 (and Appendices A–C) of Fengwei Tian and Ravi
Tandon, *Inference Privacy: Properties and Mechanisms* (`arXiv:2411.18746v1`):

1. **Bounded test-function inequality and Post-Processing (Proposition 1 & Appendix A)**:
   - `isApproxIndistinguishable_lintegral_le_of_le_one`: for any
     $(\varepsilon, \delta)$-indistinguishable finite measures $P, Q$ and measurable
     $g : Y \to [0, 1]$, $\int^- g\,dP \le e^\varepsilon \int^- g\,dQ + \delta$, proved via
     Radon--Nikodym derivatives with respect to $P + Q$.
   - `IsApproxInferencePrivate.map`, `IsPureInferencePrivate.map`: deterministic measurable
     post-processing via preimages $S = F^{-1}(T)$ (Appendix A, equations (14)–(17)).
   - `isApproxIndistinguishable_bind_kernel`, `IsApproxInferencePrivate.bind_kernel`,
     `IsPureInferencePrivate.bind_kernel`: randomized post-processing under arbitrary Markov kernels
     $F : \mathrm{Kernel}\,Y\,Z$.
2. **Basic Composition of Independent IP Mechanisms (Proposition 2 & Appendix B)**:
   - Reuses canonical `InformationTheory.IsApproxIndistinguishable.prod_of_isProbabilityMeasure` and
     `InformationTheory.IsApproxIndistinguishable.pi_of_isProbabilityMeasure` from
     `PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition`, together with the
     explicit product-rectangle derivation `measureReal_pi_univ_pi_le` of Appendix B (equations
     (18)–(20)).
   - `IsApproxInferencePrivate.basicComposition_prod`,
     `isApproxInferencePrivate_basicComposition`,
     `isApproxInferencePrivate_basicComposition_inf'`: basic composition of $m$ independent
     $\{(\varepsilon_i, \delta_i), \alpha_i\}$ inference-private mechanisms with aggregate budget
     $(\sum_i \varepsilon_i, \sum_i \delta_i)$ and radius $\min_i \alpha_i$.
3. **Parallel Composition of Independent IP Mechanisms (Proposition 3 & Appendix C)**:
   - `lp_block_dist_eq_rpow_sum`, `lp_block_norm_eq_rpow_sum`, `dist_apply_le_of_piLp`:
     $\ell_p$ block-partition norm decomposition and coordinate projection contraction
     $d(x_{a,i}, x_{b,i}) \le d(x_a, x_b)$ (Appendix C, equations (21)–(24)).
   - `isApproxInferencePrivate_parallelComposition`,
     `isApproxInferencePrivate_parallelComposition_inf'`,
     `isApproxInferencePrivate_parallelComposition_curry`: parallel composition of independent
     mechanisms acting on disjoint $\ell_p$ input partitions.

## Main declarations

- `Papers.arxiv_2411_18746.isApproxIndistinguishable_lintegral_le_of_le_one`,
  `Papers.arxiv_2411_18746.isApproxIndistinguishable_bind_kernel`:
  $[0, 1]$-valued test-function expectation bound and Markov-kernel post-processing for
  `IsApproxIndistinguishable`.
- `Papers.arxiv_2411_18746.IsApproxInferencePrivate.map`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.bind_kernel`:
  Proposition 1 (post-processing property of Inference Privacy).
- `Papers.arxiv_2411_18746.measureReal_pi_univ_pi_le`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.basicComposition_prod`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_basicComposition`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_basicComposition_inf'`:
  Proposition 2 (basic composition of independent Inference Privacy mechanisms).
- `Papers.arxiv_2411_18746.lp_block_norm_eq_rpow_sum`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_parallelComposition`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_parallelComposition_inf'`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_parallelComposition_curry`:
  Proposition 3 (parallel composition on $\ell_p$-partitioned inputs).

## Source correspondence

From `main.tex` (`arXiv:2411.18746v1`), Section III and Appendices
A–C:

- Proposition 1 & Appendix `\label{Post Processing}` (lines 229–235, 549–575):
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.map`,
  `Papers.arxiv_2411_18746.IsPureInferencePrivate.map`,
  `Papers.arxiv_2411_18746.isApproxIndistinguishable_bind_kernel`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.bind_kernel`,
  `Papers.arxiv_2411_18746.IsPureInferencePrivate.bind_kernel`.
- Proposition 2 & Appendix `\label{Basic Composition}` (lines 245–250, 577–607):
  `Papers.arxiv_2411_18746.measureReal_pi_univ_pi_le`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.basicComposition_prod`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_basicComposition`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_basicComposition_inf'`.
- Proposition 3 & Appendix `\label{Parallel Composition}` (lines 260–266, 609–647):
  `Papers.arxiv_2411_18746.lp_block_dist_eq_rpow_sum`,
  `Papers.arxiv_2411_18746.lp_block_norm_eq_rpow_sum`,
  `Papers.arxiv_2411_18746.dist_apply_le_of_piLp`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_parallelComposition`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_parallelComposition_inf'`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_parallelComposition_curry`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_18746

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

/-! ### Bounded $[0, 1]$ Test-Function Expectation Inequality -/

section BoundedTestFunction

variable {Y : Type*} [MeasurableSpace Y]

/-- If $P$ and $Q$ are $(\varepsilon, \delta)$-indistinguishable finite measures on $Y$, then for
every measurable test function $g : Y \to [0, \infty]$ bounded above by $1$,
$\int^- y, g(y)\,dP(y) \le e^\varepsilon \int^- y, g(y)\,dQ(y) + \delta$. -/
theorem isApproxIndistinguishable_lintegral_le_of_le_one {ε δ : ℝ} {P Q : Measure Y}
    (h : IsApproxIndistinguishable ε δ P Q) {g : Y → ℝ≥0∞} (hg : Measurable g)
    (hg_le : ∀ y, g y ≤ 1) :
    ∫⁻ y, g y ∂P ≤ ENNReal.ofReal (Real.exp ε) * (∫⁻ y, g y ∂Q) + ENNReal.ofReal δ := by
  have _ : IsFiniteMeasure P := h.isFiniteMeasure_left
  have _ : IsFiniteMeasure Q := h.isFiniteMeasure_right
  let μ : Measure Y := P + Q
  have hPμ : P ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQμ : Q ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let fP : Y → ℝ≥0∞ := P.rnDeriv μ
  let fQ : Y → ℝ≥0∞ := Q.rnDeriv μ
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
  have hfP_meas : Measurable fP := P.measurable_rnDeriv μ
  have hfQ_meas : Measurable fQ := Q.measurable_rnDeriv μ
  have hP_eq : μ.withDensity fP = P := Measure.withDensity_rnDeriv_eq P μ hPμ
  have hQ_eq : μ.withDensity fQ = Q := Measure.withDensity_rnDeriv_eq Q μ hQμ
  let A : Set Y := {y : Y | c * fQ y < fP y}
  have hA_meas : MeasurableSet A := measurableSet_lt (hfQ_meas.const_mul c) hfP_meas
  let d : Y → ℝ≥0∞ := fP - fun z ↦ c * fQ z
  have hd_meas : Measurable d := hfP_meas.sub (hfQ_meas.const_mul c)
  have hpt : ∀ y : Y,
      fP y * g y ≤ A.indicator d y + c * (fQ y * g y) := by
    intro y
    by_cases hy : y ∈ A
    · have hlt : c * fQ y < fP y := hy
      have hdecomp : fP y = d y + c * fQ y := (tsub_add_cancel_of_le hlt.le).symm
      rw [Set.indicator_of_mem hy]
      calc
        fP y * g y = d y * g y + c * (fQ y * g y) := by
          conv_lhs => rw [hdecomp]
          rw [add_mul, mul_assoc]
        _ ≤ d y * 1 + c * (fQ y * g y) := by
          gcongr
          exact hg_le y
        _ = d y + c * (fQ y * g y) := by rw [mul_one]
    · have hle : fP y ≤ c * fQ y := not_lt.mp hy
      rw [Set.indicator_of_notMem hy, zero_add, ← mul_assoc]
      gcongr
  have hA_add : (∫⁻ y, A.indicator d y ∂μ) + c * Q A = P A := by
    have hQ_A : c * Q A = ∫⁻ y, A.indicator (fun z ↦ c * fQ z) y ∂μ := by
      rw [← hQ_eq, withDensity_apply _ hA_meas, ← lintegral_indicator hA_meas,
        ← lintegral_const_mul c (hfQ_meas.indicator hA_meas)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ A <;> simp [hy]
    have hP_A : P A = ∫⁻ y, A.indicator fP y ∂μ := by
      rw [← hP_eq, withDensity_apply _ hA_meas, ← lintegral_indicator hA_meas]
    rw [hQ_A, hP_A, ← lintegral_add_left (hd_meas.indicator hA_meas)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A
    · simp only [Set.indicator_of_mem hy, d, Pi.sub_apply]
      exact tsub_add_cancel_of_le (le_of_lt hy)
    · simp [hy]
  have hPA_le : P A ≤ c * Q A + ENNReal.ofReal δ := by
    have hReal := (h.approxIndistinguishableReal hA_meas).1
    have hδ : 0 ≤ δ := by
      have h0 := (h.approxIndistinguishableReal MeasurableSet.empty).1
      simpa using h0
    have hof := ENNReal.ofReal_le_ofReal hReal
    rw [ofReal_measureReal,
      ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg ε) measureReal_nonneg) hδ,
      ENNReal.ofReal_mul (Real.exp_nonneg ε), ofReal_measureReal] at hof
    exact hof
  have hA_diff_le : ∫⁻ y, A.indicator d y ∂μ ≤ ENNReal.ofReal δ := by
    have hfin : c * Q A ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q A)
    refine (ENNReal.add_le_add_iff_right hfin).mp ?_
    rw [hA_add, add_comm (ENNReal.ofReal δ) (c * Q A)]
    exact hPA_le
  have hP_int : ∫⁻ y, g y ∂P = ∫⁻ y, fP y * g y ∂μ := by
    rw [← hP_eq, lintegral_withDensity_eq_lintegral_mul _ hfP_meas hg]
    rfl
  have hQ_int : ∫⁻ y, g y ∂Q = ∫⁻ y, fQ y * g y ∂μ := by
    rw [← hQ_eq, lintegral_withDensity_eq_lintegral_mul _ hfQ_meas hg]
    rfl
  rw [hP_int, hQ_int]
  calc
    ∫⁻ y, fP y * g y ∂μ
        ≤ ∫⁻ y, A.indicator d y + c * (fQ y * g y) ∂μ := lintegral_mono hpt
    _ = (∫⁻ y, A.indicator d y ∂μ) + c * ∫⁻ y, fQ y * g y ∂μ := by
      rw [lintegral_add_left (hd_meas.indicator hA_meas),
        lintegral_const_mul c (f := fun y ↦ fQ y * g y) (hfQ_meas.mul hg)]
    _ ≤ ENNReal.ofReal δ + c * ∫⁻ y, fQ y * g y ∂μ := by gcongr
    _ = c * (∫⁻ y, fQ y * g y ∂μ) + ENNReal.ofReal δ := add_comm _ _

end BoundedTestFunction

/-! ### Proposition 1: Post-Processing Property of IP Mechanisms -/

section PostProcessing

variable {X Y Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- **Proposition 1 (Deterministic Post-Processing of IP Mechanisms, Appendix A)**:
if $M : \mathcal{X} \to \mathrm{Measure}\,\mathcal{Y}$ satisfies $\{(\varepsilon, \delta), \alpha\}$
Inference Privacy and $F : \mathcal{Y} \to \mathcal{Z}$ is measurable, then the post-processed
mechanism $x \mapsto (M(x)).\mathrm{map}\,F$ satisfies $\{(\varepsilon, \delta), \alpha\}$
Inference Privacy. -/
theorem IsApproxInferencePrivate.map {M : X → Measure Y} {ε δ α : ℝ}
    (hM : IsApproxInferencePrivate M ε δ α) {F : Y → Z} (hF : Measurable F) :
    IsApproxInferencePrivate (fun x ↦ (M x).map F) ε δ α :=
  fun x_a x_b hdist ↦ (hM x_a x_b hdist).map hF

/-- Deterministic post-processing preserves pure $\{\varepsilon, \alpha\}$ Inference Privacy. -/
theorem IsPureInferencePrivate.map {M : X → Measure Y} {ε α : ℝ}
    (hM : IsPureInferencePrivate M ε α) {F : Y → Z} (hF : Measurable F) :
    IsPureInferencePrivate (fun x ↦ (M x).map F) ε α :=
  IsApproxInferencePrivate.map hM hF

/-- Markov-kernel post-processing preserves $(\varepsilon, \delta)$-indistinguishability: if
$P \approx_{\varepsilon, \delta} Q$ on $\mathcal{Y}$ and $F : \mathrm{Kernel}\,\mathcal{Y}\,
\mathcal{Z}$ is a Markov kernel, then $P.\mathrm{bind}\,F \approx_{\varepsilon, \delta}
Q.\mathrm{bind}\,F$ on $\mathcal{Z}$. -/
theorem isApproxIndistinguishable_bind_kernel {ε δ : ℝ} {P Q : Measure Y}
    (hPQ : IsApproxIndistinguishable ε δ P Q) (F : Kernel Y Z) [IsMarkovKernel F] :
    IsApproxIndistinguishable ε δ (P.bind F) (Q.bind F) := by
  have _ : IsFiniteMeasure P := hPQ.isFiniteMeasure_left
  have _ : IsFiniteMeasure Q := hPQ.isFiniteMeasure_right
  have hbound : ∀ {μ₁ μ₂ : Measure Y},
      IsApproxIndistinguishable ε δ μ₁ μ₂ →
      ∀ T : Set Z, MeasurableSet T →
        (μ₁.bind F).real T ≤ Real.exp ε * (μ₂.bind F).real T + δ := by
    intro μ₁ μ₂ h12 T hT
    have _ : IsFiniteMeasure μ₁ := h12.isFiniteMeasure_left
    have _ : IsFiniteMeasure μ₂ := h12.isFiniteMeasure_right
    have hδ : 0 ≤ δ := by
      have h0 := (h12.approxIndistinguishableReal MeasurableSet.empty).1
      simpa using h0
    have hlin := isApproxIndistinguishable_lintegral_le_of_le_one h12
      (F.measurable_coe hT) fun _ ↦ prob_le_one
    rw [← Measure.bind_apply hT F.aemeasurable,
      ← Measure.bind_apply hT F.aemeasurable] at hlin
    have hfin : ENNReal.ofReal (Real.exp ε) * (μ₂.bind F) T + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (μ₂.bind F) T),
          ENNReal.ofReal_ne_top⟩
    have hreal := ENNReal.toReal_mono hfin hlin
    rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (μ₂.bind F) T))
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε),
      ENNReal.toReal_ofReal hδ] at hreal
    exact hreal
  rw [isApproxIndistinguishable_iff_forall]
  intro T hT
  rw [approxIndistinguishableReal_iff]
  exact ⟨hbound hPQ T hT, hbound hPQ.symm T hT⟩

/-- **Proposition 1 (Randomized Markov-Kernel Post-Processing of IP Mechanisms)**:
if $M : \mathcal{X} \to \mathrm{Measure}\,\mathcal{Y}$ satisfies $\{(\varepsilon, \delta), \alpha\}$
Inference Privacy and $F : \mathrm{Kernel}\,\mathcal{Y}\,\mathcal{Z}$ is an arbitrary Markov
kernel (randomized mapping), then the composed mechanism $x \mapsto (M(x)).\mathrm{bind}\,F$
satisfies $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy. -/
theorem IsApproxInferencePrivate.bind_kernel {M : X → Measure Y} {ε δ α : ℝ}
    (hM : IsApproxInferencePrivate M ε δ α) (F : Kernel Y Z) [IsMarkovKernel F] :
    IsApproxInferencePrivate (fun x ↦ (M x).bind F) ε δ α :=
  fun x_a x_b hdist ↦ isApproxIndistinguishable_bind_kernel (hM x_a x_b hdist) F

/-- Randomized Markov-kernel post-processing preserves pure $\{\varepsilon, \alpha\}$ Inference
Privacy. -/
theorem IsPureInferencePrivate.bind_kernel {M : X → Measure Y} {ε α : ℝ}
    (hM : IsPureInferencePrivate M ε α) (F : Kernel Y Z) [IsMarkovKernel F] :
    IsPureInferencePrivate (fun x ↦ (M x).bind F) ε α :=
  IsApproxInferencePrivate.bind_kernel hM F

end PostProcessing

/-! ### Proposition 2: Basic Composition of Independent IP Mechanisms -/

section BasicComposition

variable {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]

/-- Explicit product-rectangle bound from Appendix B (equations (18)–(20)): for independent
$(\varepsilon_i, \delta_i)$-indistinguishable probability measures $P_i, Q_i$ ($i \in \iota$) and
measurable cylinder rectangles $S = \prod_{i \in \iota} S_i$,
$\prod_{i \in \iota} P_i(S_i) \le e^{\sum_i \varepsilon_i} \prod_{i \in \iota} Q_i(S_i) +
\sum_{i \in \iota} \delta_i$. -/
theorem measureReal_pi_univ_pi_le {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {P Q : ∀ i, Measure (Y i)}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    {ε δ : ι → ℝ}
    (h : ∀ i, IsApproxIndistinguishable (ε i) (δ i) (P i) (Q i))
    {S : ∀ i, Set (Y i)} (hS : ∀ i, MeasurableSet (S i)) :
    ∏ i, (P i).real (S i) ≤
      Real.exp (∑ i, ε i) * (∏ i, (Q i).real (S i)) + ∑ i, δ i := by
  have hpi := (IsApproxIndistinguishable.pi_of_isProbabilityMeasure
    (fun i ↦ inferInstance) (fun i ↦ inferInstance) h).approxIndistinguishableReal
    (MeasurableSet.univ_pi hS)
  have hP_rect : (Measure.pi P).real (Set.univ.pi S) = ∏ i, (P i).real (S i) := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  have hQ_rect : (Measure.pi Q).real (Set.univ.pi S) = ∏ i, (Q i).real (S i) := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  simpa [hP_rect, hQ_rect] using hpi.1

variable {X : Type*} [PseudoMetricSpace X]

/-- Binary basic composition of two independent Inference Privacy mechanisms: if $M_1$ satisfies
$\{(\varepsilon_1, \delta_1), \alpha_1\}$ IP and $M_2$ satisfies
$\{(\varepsilon_2, \delta_2), \alpha_2\}$ IP, then $x \mapsto M_1(x) \otimes M_2(x)$ satisfies
$\{(\varepsilon_1 + \varepsilon_2, \delta_1 + \delta_2), \min(\alpha_1, \alpha_2)\}$ IP. -/
theorem IsApproxInferencePrivate.basicComposition_prod
    {M₁ : X → Measure Y₁} {M₂ : X → Measure Y₂}
    [∀ x, IsProbabilityMeasure (M₁ x)] [∀ x, IsProbabilityMeasure (M₂ x)]
    {ε₁ ε₂ δ₁ δ₂ α₁ α₂ : ℝ}
    (h₁ : IsApproxInferencePrivate M₁ ε₁ δ₁ α₁)
    (h₂ : IsApproxInferencePrivate M₂ ε₂ δ₂ α₂) :
    IsApproxInferencePrivate (fun x ↦ (M₁ x).prod (M₂ x))
      (ε₁ + ε₂) (δ₁ + δ₂) (min α₁ α₂) := by
  intro x_a x_b hdist
  exact (h₁ x_a x_b (hdist.trans (min_le_left α₁ α₂))).prod_of_isProbabilityMeasure
    (h₂ x_a x_b (hdist.trans (min_le_right α₁ α₂)))

/-- **Proposition 2 (Basic Composition of Independent IP Mechanisms, Appendix B)**:
for a finite family of independent mechanisms
$M_i : \mathcal{X} \to \mathrm{Measure}\,\mathcal{Y}_i$ ($i \in \iota$), if each $M_i$ satisfies
$\{(\varepsilon_i, \delta_i), \alpha_i\}$ Inference Privacy and $\alpha \le \alpha_i$ for all
$i \in \iota$, then the joint mechanism $M(x) = \bigotimes_{i \in \iota} M_i(x)$ satisfies
$\bigl\{\bigl(\sum_{i \in \iota} \varepsilon_i, \sum_{i \in \iota} \delta_i\bigr), \alpha\bigr\}$
Inference Privacy. -/
theorem isApproxInferencePrivate_basicComposition {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {M : ∀ i, X → Measure (Y i)}
    [∀ i x, IsProbabilityMeasure (M i x)]
    {ε δ α : ι → ℝ} {α₀ : ℝ}
    (hM : ∀ i, IsApproxInferencePrivate (M i) (ε i) (δ i) (α i))
    (hα : ∀ i, α₀ ≤ α i) :
    IsApproxInferencePrivate (fun x ↦ Measure.pi fun i ↦ M i x)
      (∑ i, ε i) (∑ i, δ i) α₀ := by
  intro x_a x_b hdist
  exact IsApproxIndistinguishable.pi_of_isProbabilityMeasure
    (fun i ↦ inferInstance) (fun i ↦ inferInstance)
    fun i ↦ hM i x_a x_b (hdist.trans (hα i))

/-- **Proposition 2 with explicit minimum radius $\min_i \alpha_i$**:
for a nonempty finite family of independent $\{(\varepsilon_i, \delta_i), \alpha_i\}$
inference-private mechanisms $M_i$, the joint mechanism $M(x) = \bigotimes_{i \in \iota} M_i(x)$
satisfies $\bigl\{\bigl(\sum_i \varepsilon_i, \sum_i \delta_i\bigr), \min_i \alpha_i\bigr\}$
Inference Privacy. -/
theorem isApproxInferencePrivate_basicComposition_inf' {ι : Type*} [Fintype ι] [Nonempty ι]
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)] {M : ∀ i, X → Measure (Y i)}
    [∀ i x, IsProbabilityMeasure (M i x)] {ε δ α : ι → ℝ}
    (hM : ∀ i, IsApproxInferencePrivate (M i) (ε i) (δ i) (α i)) :
    IsApproxInferencePrivate (fun x ↦ Measure.pi fun i ↦ M i x)
      (∑ i, ε i) (∑ i, δ i) (Finset.univ.inf' Finset.univ_nonempty α) :=
  isApproxInferencePrivate_basicComposition hM fun i ↦
    Finset.inf'_le α (Finset.mem_univ i)

end BasicComposition

/-! ### Proposition 3: Parallel Composition of Independent IP Mechanisms -/

section ParallelComposition

universe u v
variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

/-- In an $\ell_p$ block-partitioned space $\bigoplus_{i \in \iota} \mathcal{X}_i$
(`PiLp p X`), the distance on each block $\mathcal{X}_i$ is bounded above by the full $\ell_p$
distance (Appendix C, equations (21)–(22)): $d(x_{a,i}, x_{b,i}) \le d(x_a, x_b)$. -/
theorem dist_apply_le_of_piLp {X : ι → Type u} [∀ i, PseudoMetricSpace (X i)]
    (x_a x_b : PiLp p X) (i : ι) :
    dist (x_a i) (x_b i) ≤ dist x_a x_b :=
  PiLp.dist_apply_le x_a x_b i

/-- If $x' \in B(x, \alpha_0)$ in the $\ell_p$ block space `PiLp p X` and $\alpha_0 \le \alpha_i$,
then the $i$-th block satisfies $x'_i \in B(x_i, \alpha_i)$ (Appendix C, equation (23)). -/
theorem mem_metricClosedBall_apply_of_piLp {X : ι → Type u} [∀ i, PseudoMetricSpace (X i)]
    {x x' : PiLp p X} {α₀ α_i : ℝ} (hx : x' ∈ metricClosedBall x α₀) (hα : α₀ ≤ α_i) (i : ι) :
    x' i ∈ metricClosedBall (x i) α_i := by
  rw [mem_metricClosedBall_iff] at hx ⊢
  exact (dist_apply_le_of_piLp p x' x i).trans (hx.trans hα)

/-- Appendix C distance decomposition (equation (21)): for $1 \le p < \infty$, the $\ell_p$
distance between partitioned inputs $x_a, x_b \in \bigoplus_{i \in \iota} X_i$ equals
$\bigl(\sum_{i \in \iota} d(x_{a,i}, x_{b,i})^p\bigr)^{1/p}$. -/
theorem lp_block_dist_eq_rpow_sum {X : ι → Type u} [∀ i, PseudoMetricSpace (X i)]
    (hp : p ≠ ⊤) (x_a x_b : PiLp p X) :
    dist x_a x_b = (∑ i : ι, dist (x_a i) (x_b i) ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  exact PiLp.dist_eq_sum hp_pos x_a x_b

/-- Appendix C norm decomposition (equation (21)): for $1 \le p < \infty$, the $\ell_p$
norm of the difference between partitioned inputs $x_a, x_b \in \bigoplus_{i \in \iota} E_i$ equals
$\bigl(\sum_{i \in \iota} \Vert x_{a,i} - x_{b,i}\Vert_p^p\bigr)^{1/p}$. -/
theorem lp_block_norm_eq_rpow_sum {E : ι → Type u} [∀ i, SeminormedAddCommGroup (E i)]
    (hp : p ≠ ⊤) (x_a x_b : PiLp p E) :
    ‖x_a - x_b‖ = (∑ i : ι, ‖x_a i - x_b i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  exact PiLp.norm_eq_sum hp_pos (x_a - x_b)

/-- **Proposition 3 (Parallel Composition of Independent IP Mechanisms, Appendix C)**:
when an input $x = (x_i)_{i \in \iota} \in \mathrm{PiLp}\,p\,X$ is partitioned into disjoint blocks
$x_i \in X_i$ and each independent mechanism $M_i : X_i \to \mathrm{Measure}\,Y_i$ satisfies
$\{(\varepsilon_i, \delta_i), \alpha_i\}$ Inference Privacy with $\alpha_0 \le \alpha_i$, the
parallel mechanism $M(x) = \bigotimes_{i \in \iota} M_i(x_i)$ satisfies
$\bigl\{\bigl(\sum_{i \in \iota} \varepsilon_i, \sum_{i \in \iota} \delta_i\bigr), \alpha_0\bigr\}$
Inference Privacy. -/
theorem isApproxInferencePrivate_parallelComposition {X : ι → Type u} {Y : ι → Type v}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    {M : ∀ i, X i → Measure (Y i)} [∀ i x, IsProbabilityMeasure (M i x)]
    {ε δ α : ι → ℝ} {α₀ : ℝ}
    (hM : ∀ i, IsApproxInferencePrivate (M i) (ε i) (δ i) (α i))
    (hα : ∀ i, α₀ ≤ α i) :
    IsApproxInferencePrivate
      (fun (x : PiLp p X) ↦ Measure.pi fun i ↦ M i (x i))
      (∑ i, ε i) (∑ i, δ i) α₀ := by
  intro x_a x_b hdist
  refine IsApproxIndistinguishable.pi_of_isProbabilityMeasure
    (fun i ↦ inferInstance) (fun i ↦ inferInstance) fun i ↦ hM i (x_a i) (x_b i) ?_
  exact (dist_apply_le_of_piLp p x_a x_b i).trans (hdist.trans (hα i))

/-- **Proposition 3 with explicit minimum radius $\min_i \alpha_i$**:
for a nonempty finite partition $x = (x_i)_{i \in \iota} \in \mathrm{PiLp}\,p\,X$ and independent
$\{(\varepsilon_i, \delta_i), \alpha_i\}$ inference-private mechanisms $M_i$ on the blocks $X_i$,
the parallel mechanism $M(x) = \bigotimes_{i \in \iota} M_i(x_i)$ satisfies
$\bigl\{\bigl(\sum_i \varepsilon_i, \sum_i \delta_i\bigr), \min_i \alpha_i\bigr\}$ Inference
Privacy. -/
theorem isApproxInferencePrivate_parallelComposition_inf' [Nonempty ι]
    {X : ι → Type u} {Y : ι → Type v}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    {M : ∀ i, X i → Measure (Y i)} [∀ i x, IsProbabilityMeasure (M i x)]
    {ε δ α : ι → ℝ}
    (hM : ∀ i, IsApproxInferencePrivate (M i) (ε i) (δ i) (α i)) :
    IsApproxInferencePrivate
      (fun (x : PiLp p X) ↦ Measure.pi fun i ↦ M i (x i))
      (∑ i, ε i) (∑ i, δ i) (Finset.univ.inf' Finset.univ_nonempty α) :=
  isApproxInferencePrivate_parallelComposition p hM fun i ↦
    Finset.inf'_le α (Finset.mem_univ i)

/-- **Proposition 3 on a flat $\ell_p$ vector space $\mathbb{R}^{\sum_i n_i}$ partitioned across
disjoint coordinate blocks $\kappa_i$** via `LinearIsometryEquiv.piLpCurry`:
splitting $x \in \mathrm{PiLp}\,p\,(\text{fun } _ : \Sigma i : \iota, \kappa i \mapsto \mathbb{R})$
into $m$ disjoint chunks $x_i \in \mathrm{PiLp}\,p\,(\text{fun } _ : \kappa i \mapsto \mathbb{R})$
and applying independent $\{(\varepsilon_i, \delta_i), \alpha_i\}$ inference-private mechanisms
$M_i$ yields a $\bigl\{\bigl(\sum_i \varepsilon_i, \sum_i \delta_i\bigr), \min_i \alpha_i\bigr\}$
inference-private mechanism. -/
theorem isApproxInferencePrivate_parallelComposition_curry [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] {Y : ι → Type v} [∀ i, MeasurableSpace (Y i)]
    {M : ∀ i, PiLp p (fun _ : κ i ↦ ℝ) → Measure (Y i)}
    [∀ i x, IsProbabilityMeasure (M i x)] {ε δ α : ι → ℝ}
    (hM : ∀ i, IsApproxInferencePrivate (M i) (ε i) (δ i) (α i)) :
    IsApproxInferencePrivate
      (fun (x : PiLp p (fun _ : Σ i : ι, κ i ↦ ℝ)) ↦
        Measure.pi fun i ↦
          M i (LinearIsometryEquiv.piLpCurry ℝ p (fun i (_ : κ i) ↦ ℝ) x i))
      (∑ i, ε i) (∑ i, δ i) (Finset.univ.inf' Finset.univ_nonempty α) := by
  intro x_a x_b hdist
  let e := LinearIsometryEquiv.piLpCurry ℝ p (fun i (_ : κ i) ↦ ℝ)
  have hdist_e : dist (e x_a) (e x_b) ≤ Finset.univ.inf' Finset.univ_nonempty α := by
    rwa [e.dist_map]
  exact isApproxInferencePrivate_parallelComposition_inf' p hM (e x_a) (e x_b) hdist_e

end ParallelComposition

end Papers.arxiv_2411_18746
