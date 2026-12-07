module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawei Ge, Debarghya Mukherjee, Jianqing
   Fan, "Optimal Aggregation of Prediction Intervals under Unsupervised Domain Shift",
   arXiv:2405.10302 (v1), https://arxiv.org/abs/2405.10302. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import PaperLib.Probability.Kernel.SharedCondLaw
public import TauCeti.Probability.Density

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Definitions, Domain-Shift Formulations, and Algorithms for Optimal Prediction Intervals

Canonical definitions for Ge, Mukherjee, and Fan (`arXiv:2405.10302v1`), *Optimal Aggregation of
Prediction Intervals under Unsupervised Domain Shift*:

- Population interval optimization `\eqref{eq:main_opt_prob}`, symmetric reduction
  `\eqref{eq:popopt_2}`, and Rademacher complexity `\label{def:rc,rc}` (`Preliminary.tex`).
- Covariate shift with bounded density ratio `\label{assm:density_ratio_bound}`, hinge loss
  $h_\delta$, Step 1 and Step 2 estimators `\eqref{eq:twostep_1}`, `\eqref{eq:twostep_2}`,
  `\eqref{eq:opt_main_sample_hinge}`, `\eqref{eq:PI_def}`, `\label{alg:bounded_density}`, and
  population oracle $f^*$ `\eqref{eq:f_pop_def}` (`Density_ratio_3.tex`).
- Measure-preserving conditional-law transport `\label{asm:transport}`, transported two-step
  estimators `\label{alg:OT}` (`\eqref{ot_step2}`, `\eqref{ot_step3}`), upper-tail Lipschitz
  surrogate $\ell_\delta$, model aggregation class, and conditional squared-response CDF regularity
  (`OT_2.tex`, `Appendix.tex`).

## Main declarations

- `Papers.«arxiv-2405.10302».resSq`, `Papers.«arxiv-2405.10302».symmetricPredInterval`,
  `Papers.«arxiv-2405.10302».paperRademacher`: residual squared error, symmetric prediction
  interval, and Rademacher complexity specialization.
- `Papers.«arxiv-2405.10302».IsCovariateShift`, `Papers.«arxiv-2405.10302».hingeLoss`,
  `Papers.«arxiv-2405.10302».hingeEmpRisk`, `Papers.«arxiv-2405.10302».IsAlg1Step1Minimizer`,
  `Papers.«arxiv-2405.10302».alg1ShrinkageLevel`, `Papers.«arxiv-2405.10302».IsPopSqOracle`:
  covariate-shift Radon–Nikodym model and Algorithm 1 definitions.
- `Papers.«arxiv-2405.10302».IsTransportShift`, `Papers.«arxiv-2405.10302».otUpperSurrogate`,
  `Papers.«arxiv-2405.10302».IsAlg2Step1Minimizer`, `Papers.«arxiv-2405.10302».alg2ShrinkageLevel`,
  `Papers.«arxiv-2405.10302».HasCondSqLipschitzCDF`, `Papers.«arxiv-2405.10302».modelAggClass`:
  measure-transport domain shift and Algorithm 2 definitions.

## Source correspondence

- `Preliminary.tex:30-88`: `\eqref{eq:main_opt_prob}`, `\eqref{eq:popopt_2}`, `\label{def:rc,rc}`.
- `Density_ratio_3.tex:8-96`: `\label{assm:density_ratio_bound}`, `\eqref{eq:sampleopt}`,
  `\eqref{eq:twostep_1}`, `\eqref{eq:twostep_2}`, `\eqref{eq:PI_def}`,
  `\eqref{eq:opt_main_sample_hinge}`, `\label{alg:bounded_density}`, `\eqref{eq:f_pop_def}`.
- `OT_2.tex:11-60`, `Appendix.tex:411`: `\label{asm:transport}`, `\label{alg:OT}`,
  `\eqref{ot_step2}`, `\eqref{ot_step3}`, Model Aggregation Remark, `\ell_\delta`.

See `README.md ## Formalization Notes` for theorem-level formalization notes.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2405_10302

public section

/-! ### 1. Prediction Intervals, Objectives, and Rademacher Complexity -/

section PreliminaryDefs

/-- Squared prediction residual $(y - m(x))^2$ for a pair $(x, y) \in \alpha \times \mathbb{R}$. -/
def resSq {α : Type*} (m : α → ℝ) (z : α × ℝ) : ℝ :=
  (z.2 - m z.1) ^ 2

lemma resSq_def {α : Type*} (m : α → ℝ) (z : α × ℝ) :
    resSq m z = (z.2 - m z.1) ^ 2 := by rfl

@[simp]
theorem resSq_apply {α : Type*} (m : α → ℝ) (x : α) (y : ℝ) :
    resSq m (x, y) = (y - m x) ^ 2 := by rfl

@[simp]
theorem resSq_zero {α : Type*} (z : α × ℝ) :
    resSq (fun _ ↦ 0) z = z.2 ^ 2 := by
  simp [resSq_def]

/-- Nonnegativity of squared prediction residual. -/
theorem resSq_nonneg {α : Type*} (m : α → ℝ) (z : α × ℝ) : 0 ≤ resSq m z :=
  sq_nonneg _

/-- Borel measurability of `resSq m` when `m` is measurable. -/
theorem measurable_resSq {α : Type*} [MeasurableSpace α] {m : α → ℝ} (hm : Measurable m) :
    Measurable (resSq m) :=
  (measurable_snd.sub (hm.comp measurable_fst)).pow_const 2

/-- Symmetric prediction interval $[m(x) - \sqrt{r(x)}, m(x) + \sqrt{r(x)}]$. -/
def symmetricPredInterval {α : Type*} (m r : α → ℝ) (x : α) : Set ℝ :=
  Icc (m x - √(r x)) (m x + √(r x))

lemma symmetricPredInterval_def {α : Type*} (m r : α → ℝ) (x : α) :
    symmetricPredInterval m r x = Icc (m x - √(r x)) (m x + √(r x)) := by rfl

@[simp]
theorem mem_symmetricPredInterval_iff {α : Type*} {m r : α → ℝ} {x : α} (hr : 0 ≤ r x)
    {y : ℝ} : y ∈ symmetricPredInterval m r x ↔ resSq m (x, y) ≤ r x := by
  rw [symmetricPredInterval_def, mem_Icc, resSq_apply,
    show m x - √(r x) ≤ y ∧ y ≤ m x + √(r x) ↔ |y - m x| ≤ √(r x) by
      rw [abs_le]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith,
    ← sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _), sq_abs, sq_sqrt hr]

/-- Outside-interval characterization when $0 \le r(x)$. -/
theorem notMem_symmetricPredInterval_iff {α : Type*} {m r : α → ℝ} {x : α} (hr : 0 ≤ r x)
    {y : ℝ} : y ∉ symmetricPredInterval m r x ↔ r x < resSq m (x, y) := by
  rw [mem_symmetricPredInterval_iff hr, not_le]

/-- Population interval width minimization over integrable candidate lower/upper interval
functions $(l, u)$ achieving target coverage at least $1 - \alpha_{\mathrm{cov}}$. -/
def IsPopIntervalOpt {α : Type*} [MeasurableSpace α] (P_T : Measure (α × ℝ)) (α_cov : ℝ)
    (𝒞 : Set ((α → ℝ) × (α → ℝ))) (l u : α → ℝ) : Prop :=
  (l, u) ∈ 𝒞 ∧
    Integrable (fun z ↦ u z.1 - l z.1) P_T ∧
    1 - α_cov ≤ P_T.real {z : α × ℝ | l z.1 ≤ z.2 ∧ z.2 ≤ u z.1} ∧
    ∀ l' u' : α → ℝ, (l', u') ∈ 𝒞 →
      Integrable (fun z ↦ u' z.1 - l' z.1) P_T →
      1 - α_cov ≤ P_T.real {z : α × ℝ | l' z.1 ≤ z.2 ∧ z.2 ≤ u' z.1} →
      ∫ z, (u z.1 - l z.1) ∂P_T ≤ ∫ z, (u' z.1 - l' z.1) ∂P_T

lemma isPopIntervalOpt_def {α : Type*} [MeasurableSpace α] (P_T : Measure (α × ℝ)) (α_cov : ℝ)
    (𝒞 : Set ((α → ℝ) × (α → ℝ))) (l u : α → ℝ) :
    IsPopIntervalOpt P_T α_cov 𝒞 l u =
      ((l, u) ∈ 𝒞 ∧
        Integrable (fun z ↦ u z.1 - l z.1) P_T ∧
        1 - α_cov ≤ P_T.real {z : α × ℝ | l z.1 ≤ z.2 ∧ z.2 ≤ u z.1} ∧
        ∀ l' u' : α → ℝ, (l', u') ∈ 𝒞 →
          Integrable (fun z ↦ u' z.1 - l' z.1) P_T →
          1 - α_cov ≤ P_T.real {z : α × ℝ | l' z.1 ≤ z.2 ∧ z.2 ≤ u' z.1} →
          ∫ z, (u z.1 - l z.1) ∂P_T ≤ ∫ z, (u' z.1 - l' z.1) ∂P_T) := by rfl

/-- Target population squared-width minimization over integrable $f \in \mathcal{F}$ subject to
miscoverage at most $\alpha_{\mathrm{cov}}$. -/
def IsPopSqWidthOpt {α : Type*} [MeasurableSpace α] (P_T : Measure (α × ℝ)) (m : α → ℝ)
    (α_cov : ℝ) (ℱ : Set (α → ℝ)) (f : α → ℝ) : Prop :=
  f ∈ ℱ ∧
    Integrable (fun z ↦ f z.1) P_T ∧
    P_T.real {z : α × ℝ | f z.1 < resSq m z} ≤ α_cov ∧
    ∀ g ∈ ℱ, Integrable (fun z ↦ g z.1) P_T →
      P_T.real {z : α × ℝ | g z.1 < resSq m z} ≤ α_cov →
      ∫ z, f z.1 ∂P_T ≤ ∫ z, g z.1 ∂P_T

lemma isPopSqWidthOpt_def {α : Type*} [MeasurableSpace α] (P_T : Measure (α × ℝ)) (m : α → ℝ)
    (α_cov : ℝ) (ℱ : Set (α → ℝ)) (f : α → ℝ) :
    IsPopSqWidthOpt P_T m α_cov ℱ f =
      (f ∈ ℱ ∧
        Integrable (fun z ↦ f z.1) P_T ∧
        P_T.real {z : α × ℝ | f z.1 < resSq m z} ≤ α_cov ∧
        ∀ g ∈ ℱ, Integrable (fun z ↦ g z.1) P_T →
          P_T.real {z : α × ℝ | g z.1 < resSq m z} ≤ α_cov →
          ∫ z, f z.1 ∂P_T ≤ ∫ z, g z.1 ∂P_T) := by rfl

/-- Equivalence between symmetric interval coverage $\ge 1 - \alpha$ and miscoverage $\le \alpha$
when $f(x) \ge 0$ everywhere. -/
theorem symmetricPredInterval_coverage_iff {α : Type*} [MeasurableSpace α]
    {P_T : Measure (α × ℝ)} [IsProbabilityMeasure P_T] {m f : α → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hm : Measurable m) (hf : Measurable f) {α_cov : ℝ} :
    1 - α_cov ≤ P_T.real {z : α × ℝ | m z.1 - √(f z.1) ≤ z.2 ∧ z.2 ≤ m z.1 + √(f z.1)} ↔
      P_T.real {z : α × ℝ | f z.1 < resSq m z} ≤ α_cov := by
  let A : Set (α × ℝ) := {z : α × ℝ | m z.1 - √(f z.1) ≤ z.2 ∧ z.2 ≤ m z.1 + √(f z.1)}
  let B : Set (α × ℝ) := {z : α × ℝ | f z.1 < resSq m z}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le ((hm.comp measurable_fst).sub ((hf.comp measurable_fst).sqrt))
      measurable_snd).inter
      (measurableSet_le measurable_snd
        ((hm.comp measurable_fst).add ((hf.comp measurable_fst).sqrt)))
  have hB_eq : B = Aᶜ := by
    ext ⟨x, y⟩
    have hiff := notMem_symmetricPredInterval_iff (m := m) (hf_nonneg x) (y := y)
    simpa [A, B, symmetricPredInterval_def, mem_Icc] using hiff.symm
  rw [show P_T.real B = 1 - P_T.real A by
    rw [hB_eq, measureReal_compl hA_meas, probReal_univ]]
  constructor <;> intro h <;> linarith

/-- Population Rademacher complexity $\mathcal{R}_n(\mathcal{F})$,
defined directly via `ProbabilityTheory.populationRademacherComplexity (Fin n) P ℱ`. -/
def paperRademacher {α : Type*} [MeasurableSpace α] (n : ℕ) (P : Measure α)
    (ℱ : Set (α → ℝ)) : ℝ :=
  populationRademacherComplexity (Fin n) P ℱ

lemma paperRademacher_def {α : Type*} [MeasurableSpace α] (n : ℕ) (P : Measure α)
    (ℱ : Set (α → ℝ)) :
    paperRademacher n P ℱ = populationRademacherComplexity (Fin n) P ℱ := by rfl

/-- Explicit expectation-of-sign-cube formula matching the standard Rademacher expectation. -/
theorem paperRademacher_eq_integral_expect {α : Type*} [MeasurableSpace α] (n : ℕ)
    (P : Measure α) (ℱ : Set (α → ℝ)) :
    let _ := Classical.decEq (Fin n)
    paperRademacher n P ℱ =
      ∫ x : Fin n → α,
        (𝔼 ε : Fin n → ℤˣ, sSup ((fun f : α → ℝ ↦
          ((n : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)) '' ℱ))
        ∂Measure.pi (fun _ : Fin n ↦ P) := by
  intro _
  simp only [paperRademacher_def, populationRademacherComplexity_def,
    empiricalRademacherComplexity_def, Fintype.card_fin]

end PreliminaryDefs

/-! ### 2. Covariate Shift with Bounded Density Ratio and Algorithm 1 -/

section DensityRatioDefs

/-- Covariate shift with uniformly bounded density ratio: `P_S` and `P_T` are probability
measures sharing the conditional law of `Y | X`, with target covariate marginal given by tilting
`P_S.map Prod.fst` by `0 ≤ w₀ ≤ W`. -/
def IsCovariateShift {α : Type*} [MeasurableSpace α]
    (P_S P_T : Measure (α × ℝ)) (w₀ : α → ℝ) (W : ℝ) : Prop :=
  IsProbabilityMeasure P_S ∧
    IsProbabilityMeasure P_T ∧
    Measurable w₀ ∧
    SharedCondLaw Prod.snd Prod.fst P_S Prod.snd Prod.fst P_T ∧
    P_T.map Prod.fst = (P_S.map Prod.fst).withDensity (fun x ↦ ENNReal.ofReal (w₀ x)) ∧
    ∀ x, 0 ≤ w₀ x ∧ w₀ x ≤ W

lemma isCovariateShift_def {α : Type*} [MeasurableSpace α]
    (P_S P_T : Measure (α × ℝ)) (w₀ : α → ℝ) (W : ℝ) :
    IsCovariateShift P_S P_T w₀ W =
      (IsProbabilityMeasure P_S ∧
        IsProbabilityMeasure P_T ∧
        Measurable w₀ ∧
        SharedCondLaw Prod.snd Prod.fst P_S Prod.snd Prod.fst P_T ∧
        P_T.map Prod.fst = (P_S.map Prod.fst).withDensity (fun x ↦ ENNReal.ofReal (w₀ x)) ∧
        ∀ x, 0 ≤ w₀ x ∧ w₀ x ≤ W) := by rfl

namespace IsCovariateShift

variable {α : Type*} [MeasurableSpace α]
  {P_S P_T : Measure (α × ℝ)} {w₀ : α → ℝ} {W : ℝ}

theorem isProbabilityMeasure_source (h : IsCovariateShift P_S P_T w₀ W) :
    IsProbabilityMeasure P_S := h.1

theorem isProbabilityMeasure_target (h : IsCovariateShift P_S P_T w₀ W) :
    IsProbabilityMeasure P_T := h.2.1

theorem measurable_densityRatio (h : IsCovariateShift P_S P_T w₀ W) : Measurable w₀ := h.2.2.1

theorem sharedCondLaw (h : IsCovariateShift P_S P_T w₀ W) :
    SharedCondLaw Prod.snd Prod.fst P_S Prod.snd Prod.fst P_T := h.2.2.2.1

theorem map_fst_target_eq (h : IsCovariateShift P_S P_T w₀ W) :
    P_T.map Prod.fst = (P_S.map Prod.fst).withDensity (fun x ↦ ENNReal.ofReal (w₀ x)) :=
  h.2.2.2.2.1

theorem densityRatio_nonneg (h : IsCovariateShift P_S P_T w₀ W) (x : α) : 0 ≤ w₀ x :=
  (h.2.2.2.2.2 x).1

theorem densityRatio_le (h : IsCovariateShift P_S P_T w₀ W) (x : α) : w₀ x ≤ W :=
  (h.2.2.2.2.2 x).2

theorem bound_nonneg (h : IsCovariateShift P_S P_T w₀ W) : 0 ≤ W := by
  have : IsProbabilityMeasure P_S := h.isProbabilityMeasure_source
  obtain ⟨⟨x₀, _⟩⟩ := nonempty_of_isProbabilityMeasure P_S
  exact (h.densityRatio_nonneg x₀).trans (h.densityRatio_le x₀)

/-- Joint Radon–Nikodym identity: under covariate shift, `P_T` equals `P_S` tilted by
`w₀ ∘ Prod.fst`. -/
theorem target_eq_withDensity (h : IsCovariateShift P_S P_T w₀ W) :
    P_T = P_S.withDensity (fun z : α × ℝ ↦ ENNReal.ofReal (w₀ z.1)) := by
  have : IsProbabilityMeasure P_S := h.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := h.isProbabilityMeasure_target
  rcases h.sharedCondLaw with ⟨κ, _, hS, hT⟩
  have hS_id : P_S = (P_S.map Prod.fst) ⊗ₘ κ := by
    simpa [Measure.map_id] using hS
  have hT_id : P_T = (P_T.map Prod.fst) ⊗ₘ κ := by
    simpa [Measure.map_id] using hT
  have hw_meas : Measurable (fun x ↦ ENNReal.ofReal (w₀ x)) :=
    h.measurable_densityRatio.ennreal_ofReal
  have htilt := map_prod_withDensity_comp_right_eq_compProd
    (A := (Prod.snd : α × ℝ → ℝ)) (B := (Prod.fst : α × ℝ → α)) (μ := P_S) (κ := κ)
    measurable_snd.aemeasurable measurable_fst.aemeasurable hw_meas hS
  have hfst_tilt :
      (P_S.withDensity ((fun x ↦ ENNReal.ofReal (w₀ x)) ∘ Prod.fst)).map Prod.fst =
        P_T.map Prod.fst := by
    rw [Measure.map_withDensity_comp measurable_fst hw_meas, h.map_fst_target_eq]
  have hid_tilt :
      (P_S.withDensity ((fun x ↦ ENNReal.ofReal (w₀ x)) ∘ Prod.fst)).map
          (fun z : α × ℝ ↦ (z.1, z.2)) =
        P_S.withDensity (fun z : α × ℝ ↦ ENNReal.ofReal (w₀ z.1)) := by
    rw [show (fun z : α × ℝ ↦ (z.1, z.2)) = id from rfl, Measure.map_id]
    rfl
  rw [hT_id, ← hfst_tilt, ← htilt, hid_tilt]

/-- Expectation transfer under covariate shift: $\mathbb{E}_T[\varphi(X, Y)] =
\mathbb{E}_S[w_0(X) \varphi(X, Y)]$ for any `φ : α × ℝ → ℝ`. -/
theorem integral_target_eq_integral_source_mul (h : IsCovariateShift P_S P_T w₀ W)
    (φ : α × ℝ → ℝ) :
    ∫ z, φ z ∂P_T = ∫ z, w₀ z.1 * φ z ∂P_S := by
  rw [h.target_eq_withDensity]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (h.measurable_densityRatio.comp measurable_fst).aemeasurable
    (ae_of_all _ fun z ↦ h.densityRatio_nonneg z.1) φ

/-- Integrability transfer under covariate shift. -/
theorem integrable_target_iff (h : IsCovariateShift P_S P_T w₀ W) (φ : α × ℝ → ℝ) :
    Integrable φ P_T ↔ Integrable (fun z ↦ w₀ z.1 * φ z) P_S := by
  rw [h.target_eq_withDensity]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (h.measurable_densityRatio.comp measurable_fst).aemeasurable
    (ae_of_all _ fun z ↦ h.densityRatio_nonneg z.1)

/-- Under covariate shift, `w₀` has `P_S`-expectation `1`. -/
theorem integral_densityRatio_eq_one (h : IsCovariateShift P_S P_T w₀ W) :
    ∫ z, w₀ z.1 ∂P_S = 1 := by
  have : IsProbabilityMeasure P_T := h.isProbabilityMeasure_target
  have h1 := h.integral_target_eq_integral_source_mul (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h1
  exact h1.symm

/-- Probability transfer under covariate shift for measurable events `E : Set (α × ℝ)`. -/
theorem measureReal_target_eq_integral_source (h : IsCovariateShift P_S P_T w₀ W)
    {E : Set (α × ℝ)} (hE : MeasurableSet E) :
    P_T.real E = ∫ z, (w₀ z.1 * E.indicator (fun _ ↦ (1 : ℝ)) z) ∂P_S := by
  have : IsProbabilityMeasure P_T := h.isProbabilityMeasure_target
  rw [← integral_indicator_one hE, h.integral_target_eq_integral_source_mul]
  rfl

/-- Null-event characterization: $\mathbb{P}_T(E) = 0$ if and only if
$w_0(X) \mathbf{1}_E(X, Y) = 0$ $P_S$-almost surely. -/
theorem measureReal_target_eq_zero_iff_ae_mul_indicator_eq_zero (h : IsCovariateShift P_S P_T w₀ W)
    {E : Set (α × ℝ)} (hE : MeasurableSet E) :
    P_T.real E = 0 ↔ ∀ᵐ z ∂P_S, w₀ z.1 * E.indicator (fun _ ↦ (1 : ℝ)) z = 0 := by
  have : IsProbabilityMeasure P_S := h.isProbabilityMeasure_source
  have hnonneg : 0 ≤ fun z ↦ w₀ z.1 * E.indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦
    mul_nonneg (h.densityRatio_nonneg z.1) (indicator_nonneg (fun _ _ ↦ zero_le_one) z)
  have hb : ∀ z, ‖w₀ z.1 * E.indicator (fun _ ↦ (1 : ℝ)) z‖ ≤ W := fun z ↦ by
    rw [Real.norm_of_nonneg (hnonneg z)]
    by_cases hz : z ∈ E
    · simpa [hz] using h.densityRatio_le z.1
    · simpa [hz] using h.bound_nonneg
  have hint : Integrable (fun z ↦ w₀ z.1 * E.indicator (fun _ ↦ (1 : ℝ)) z) P_S :=
    Integrable.of_bound
      ((h.measurable_densityRatio.comp measurable_fst).mul
        (measurable_const.indicator hE)).aestronglyMeasurable
      W (ae_of_all _ hb)
  rw [h.measureReal_target_eq_integral_source hE, integral_eq_zero_iff_of_nonneg hnonneg hint]
  rfl

end IsCovariateShift

/-- Hinge function $h_\delta(t) = \max\{0, t / \delta + 1\}$. -/
def hingeLoss (δ t : ℝ) : ℝ :=
  max 0 (t / δ + 1)

lemma hingeLoss_def (δ t : ℝ) : hingeLoss δ t = max 0 (t / δ + 1) := by rfl

@[simp]
theorem hingeLoss_nonneg (δ t : ℝ) : 0 ≤ hingeLoss δ t :=
  le_max_left 0 _

theorem hingeLoss_eq_zero_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ) :
    hingeLoss δ t = 0 := by
  rw [hingeLoss_def, max_eq_left_iff]
  have h1 : t / δ ≤ -1 := (div_le_iff₀ hδ).mpr (by linarith)
  linarith

theorem hingeLoss_le_one_of_nonpos {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 0) :
    hingeLoss δ t ≤ 1 := by
  rw [hingeLoss_def]
  have hdiv : t / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hδ.le
  exact max_le zero_le_one (by linarith)

theorem hingeLoss_le_of_le {δ t B : ℝ} (hδ : 0 < δ) (ht : t ≤ B) :
    hingeLoss δ t ≤ max 0 ((B + δ) / δ) := by
  rw [hingeLoss_def]
  refine max_le_max le_rfl ?_
  have hdiv : t / δ ≤ B / δ := div_le_div_of_nonneg_right ht hδ.le
  rw [show (B + δ) / δ = B / δ + 1 by field_simp [hδ.ne']]
  linarith

theorem hingeLoss_le_div_of_le {δ t B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B + δ) (ht : t ≤ B) :
    hingeLoss δ t ≤ (B + δ) / δ :=
  (hingeLoss_le_of_le hδ ht).trans (max_le (div_nonneg hB hδ.le) le_rfl)

/-- Sign-correct majorization: `1_{0 < t} ≤ hingeLoss δ t` holds for `δ > 0`. -/
theorem indicator_pos_le_hingeLoss {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (if 0 < t then (1 : ℝ) else 0) ≤ hingeLoss δ t := by
  split_ifs with ht
  · rw [hingeLoss_def]
    have : 0 ≤ t / δ := div_nonneg ht.le hδ.le
    exact le_trans (by linarith) (le_max_right 0 _)
  · exact hingeLoss_nonneg δ t

/-- $(1/\delta)$-Lipschitz continuity of $t \mapsto h_\delta(t)$ for $\delta > 0$. -/
theorem abs_hingeLoss_sub_le {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    |hingeLoss δ a - hingeLoss δ b| ≤ δ⁻¹ * |a - b| := by
  rw [hingeLoss_def, hingeLoss_def]
  have h1 : |max (0 : ℝ) (a / δ + 1) - max 0 (b / δ + 1)| ≤ |(a / δ + 1) - (b / δ + 1)| :=
    (abs_max_sub_max_le_max 0 (a / δ + 1) 0 (b / δ + 1)).trans_eq (by simp)
  refine h1.trans_eq ?_
  rw [show (a / δ + 1) - (b / δ + 1) = δ⁻¹ * (a - b) by ring, abs_mul, abs_of_pos (inv_pos.mpr hδ)]

theorem measurable_hingeLoss (δ : ℝ) : Measurable (hingeLoss δ) :=
  measurable_const.max ((measurable_id.div_const δ).add_const 1)

/-- Empirical hinge constraint $\mathbb{E}_{n, S}[\hat{w}(X) h_\delta((Y - m_0(X))^2 - f(X))]$
for covariate-shift Step 1 optimization. -/
def hingeEmpRisk {α κ : Type*} [Fintype κ] (m₀ : α → ℝ) (wHat : α → ℝ) (δ : ℝ)
    (dS : κ → α × ℝ) (f : α → ℝ) : ℝ :=
  empiricalExpectation dS (fun z ↦ wHat z.1 * hingeLoss δ (resSq m₀ z - f z.1))

lemma hingeEmpRisk_def {α κ : Type*} [Fintype κ] (m₀ : α → ℝ) (wHat : α → ℝ) (δ : ℝ)
    (dS : κ → α × ℝ) (f : α → ℝ) :
    hingeEmpRisk m₀ wHat δ dS f =
      empiricalExpectation dS (fun z ↦ wHat z.1 * hingeLoss δ (resSq m₀ z - f z.1)) := by rfl

/-- Sample optimization with direct weighted indicator constraint at level $\alpha_{\mathrm{cov}}$.
-/
def IsDirectSampleOpt {α κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (m₀ : α → ℝ) (w₀ : α → ℝ)
    (α_cov : ℝ) (ℱ : Set (α → ℝ)) (dS : κ₁ → α × ℝ) (dT : κ₂ → α) (f : α → ℝ) : Prop :=
  f ∈ ℱ ∧
    empiricalExpectation dS (fun z ↦ if f z.1 < resSq m₀ z then w₀ z.1 else 0) ≤ α_cov ∧
    ∀ g ∈ ℱ,
      empiricalExpectation dS (fun z ↦ if g z.1 < resSq m₀ z then w₀ z.1 else 0) ≤ α_cov →
      empiricalExpectation dT f ≤ empiricalExpectation dT g

lemma isDirectSampleOpt_def {α κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (m₀ : α → ℝ) (w₀ : α → ℝ)
    (α_cov : ℝ) (ℱ : Set (α → ℝ)) (dS : κ₁ → α × ℝ) (dT : κ₂ → α) (f : α → ℝ) :
    IsDirectSampleOpt m₀ w₀ α_cov ℱ dS dT f =
      (f ∈ ℱ ∧
        empiricalExpectation dS (fun z ↦ if f z.1 < resSq m₀ z then w₀ z.1 else 0) ≤ α_cov ∧
        ∀ g ∈ ℱ,
          empiricalExpectation dS (fun z ↦ if g z.1 < resSq m₀ z then w₀ z.1 else 0) ≤ α_cov →
          empiricalExpectation dT f ≤ empiricalExpectation dT g) := by rfl

/-- Unpenalized Step 1 optimization enforcing coverage on source points with $w_0(X_i) > 0$. -/
def IsAlg1UnpenalizedMinimizer {α κ₁ κ₂ : Type*} [Fintype κ₂] (m₀ : α → ℝ)
    (w₀ : α → ℝ) (ℱ : Set (α → ℝ)) (dS1 : κ₁ → α × ℝ) (dT : κ₂ → α) (f : α → ℝ) : Prop :=
  f ∈ ℱ ∧
    (∀ i, 0 < w₀ (dS1 i).1 → resSq m₀ (dS1 i) ≤ f (dS1 i).1) ∧
    ∀ g ∈ ℱ, (∀ i, 0 < w₀ (dS1 i).1 → resSq m₀ (dS1 i) ≤ g (dS1 i).1) →
      empiricalExpectation dT f ≤ empiricalExpectation dT g

lemma isAlg1UnpenalizedMinimizer_def {α κ₁ κ₂ : Type*} [Fintype κ₂] (m₀ : α → ℝ)
    (w₀ : α → ℝ) (ℱ : Set (α → ℝ)) (dS1 : κ₁ → α × ℝ) (dT : κ₂ → α) (f : α → ℝ) :
    IsAlg1UnpenalizedMinimizer m₀ w₀ ℱ dS1 dT f =
      (f ∈ ℱ ∧
        (∀ i, 0 < w₀ (dS1 i).1 → resSq m₀ (dS1 i) ≤ f (dS1 i).1) ∧
        ∀ g ∈ ℱ, (∀ i, 0 < w₀ (dS1 i).1 → resSq m₀ (dS1 i) ≤ g (dS1 i).1) →
          empiricalExpectation dT f ≤ empiricalExpectation dT g) := by rfl

/-- Step 1 hinge-constrained empirical width minimization for bounded density-ratio prediction
intervals. -/
def IsAlg1Step1Minimizer {α κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (m₀ : α → ℝ)
    (wHat : α → ℝ) (δ eps : ℝ) (ℱ : Set (α → ℝ)) (dS1 : κ₁ → α × ℝ) (dT : κ₂ → α)
    (f : α → ℝ) : Prop :=
  f ∈ ℱ ∧
    hingeEmpRisk m₀ wHat δ dS1 f ≤ eps ∧
    ∀ g ∈ ℱ, hingeEmpRisk m₀ wHat δ dS1 g ≤ eps →
      empiricalExpectation dT f ≤ empiricalExpectation dT g

lemma isAlg1Step1Minimizer_def {α κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (m₀ : α → ℝ)
    (wHat : α → ℝ) (δ eps : ℝ) (ℱ : Set (α → ℝ)) (dS1 : κ₁ → α × ℝ) (dT : κ₂ → α)
    (f : α → ℝ) :
    IsAlg1Step1Minimizer m₀ wHat δ eps ℱ dS1 dT f =
      (f ∈ ℱ ∧
        hingeEmpRisk m₀ wHat δ dS1 f ≤ eps ∧
        ∀ g ∈ ℱ, hingeEmpRisk m₀ wHat δ dS1 g ≤ eps →
          empiricalExpectation dT f ≤ empiricalExpectation dT g) := by rfl

/-- Step 2 shrinkage level $\hat{\lambda}(\alpha)$ under estimated covariate-shift weights
$\hat{w}$. -/
def alg1ShrinkageLevel {α κ : Type*} [Fintype κ] (m₀ : α → ℝ) (wHat : α → ℝ) (α_cov : ℝ)
    (fInit : α → ℝ) (dS2 : κ → α × ℝ) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧
    empiricalExpectation dS2 (fun z ↦ if lam * fInit z.1 < resSq m₀ z then wHat z.1 else 0) ≤
      α_cov}

lemma alg1ShrinkageLevel_def {α κ : Type*} [Fintype κ] (m₀ : α → ℝ) (wHat : α → ℝ)
    (α_cov : ℝ) (fInit : α → ℝ) (dS2 : κ → α × ℝ) :
    alg1ShrinkageLevel m₀ wHat α_cov fInit dS2 =
      sInf {lam : ℝ | 0 ≤ lam ∧
        empiricalExpectation dS2
          (fun z ↦ if lam * fInit z.1 < resSq m₀ z then wHat z.1 else 0) ≤ α_cov} := by rfl

theorem alg1ShrinkageLevel_nonneg {α κ : Type*} [Fintype κ] (m₀ : α → ℝ) (wHat : α → ℝ)
    (α_cov : ℝ) (fInit : α → ℝ) (dS2 : κ → α × ℝ) :
    0 ≤ alg1ShrinkageLevel m₀ wHat α_cov fInit dS2 := by
  rw [alg1ShrinkageLevel_def]
  exact Real.sInf_nonneg fun _ hx ↦ hx.1

/-- Output symmetric prediction interval from bounded density-ratio two-step aggregation. -/
def alg1PredInterval {α κ : Type*} [Fintype κ] (m₀ : α → ℝ) (wHat : α → ℝ) (α_cov : ℝ)
    (fInit : α → ℝ) (dS2 : κ → α × ℝ) (x : α) : Set ℝ :=
  symmetricPredInterval m₀ (fun x' ↦ alg1ShrinkageLevel m₀ wHat α_cov fInit dS2 * fInit x') x

lemma alg1PredInterval_def {α κ : Type*} [Fintype κ] (m₀ : α → ℝ) (wHat : α → ℝ) (α_cov : ℝ)
    (fInit : α → ℝ) (dS2 : κ → α × ℝ) (x : α) :
    alg1PredInterval m₀ wHat α_cov fInit dS2 x =
      symmetricPredInterval m₀
        (fun x' ↦ alg1ShrinkageLevel m₀ wHat α_cov fInit dS2 * fInit x') x := by
  rfl

/-- Population oracle $f^*$: minimizes $\mathbb{E}_T[f(X)]$ over $P_T$-integrable
$f \in \mathcal{F}$ subject to $(Y - m_0(X))^2 < f(X)$ $P_T$-a.s. -/
def IsPopSqOracle {α : Type*} [MeasurableSpace α] (P_T : Measure (α × ℝ)) (m₀ : α → ℝ)
    (ℱ : Set (α → ℝ)) (fStar : α → ℝ) : Prop :=
  fStar ∈ ℱ ∧
    Integrable (fun z ↦ fStar z.1) P_T ∧
    (∀ᵐ z ∂P_T, resSq m₀ z < fStar z.1) ∧
    ∀ f ∈ ℱ, Integrable (fun z ↦ f z.1) P_T →
      (∀ᵐ z ∂P_T, resSq m₀ z < f z.1) → ∫ z, fStar z.1 ∂P_T ≤ ∫ z, f z.1 ∂P_T

lemma isPopSqOracle_def {α : Type*} [MeasurableSpace α] (P_T : Measure (α × ℝ)) (m₀ : α → ℝ)
    (ℱ : Set (α → ℝ)) (fStar : α → ℝ) :
    IsPopSqOracle P_T m₀ ℱ fStar =
      (fStar ∈ ℱ ∧
        Integrable (fun z ↦ fStar z.1) P_T ∧
        (∀ᵐ z ∂P_T, resSq m₀ z < fStar z.1) ∧
        ∀ f ∈ ℱ, Integrable (fun z ↦ f z.1) P_T →
          (∀ᵐ z ∂P_T, resSq m₀ z < f z.1) → ∫ z, fStar z.1 ∂P_T ≤ ∫ z, f z.1 ∂P_T) := by
  rfl

/-- Lower bound on the hinge tolerance $\varepsilon$ ensuring feasibility of the population
oracle in Step 1. -/
def hingeToleranceLB (L δ W W' B t : ℝ) (n_S : ℕ) (wDiffL1 : ℝ) : ℝ :=
  L * δ + W * √(t / (n_S : ℝ)) +
    ((B + δ) / δ) * (wDiffL1 + (W + W') * √(t / (n_S : ℝ)))

lemma hingeToleranceLB_def (L δ W W' B t : ℝ) (n_S : ℕ) (wDiffL1 : ℝ) :
    hingeToleranceLB L δ W W' B t n_S wDiffL1 =
      L * δ + W * √(t / (n_S : ℝ)) +
        ((B + δ) / δ) * (wDiffL1 + (W + W') * √(t / (n_S : ℝ))) := by rfl

end DensityRatioDefs

/-! ### 3. Measure Transport Domain Shift and Algorithm 2 -/

section OptimalTransportDefs

/-- Measure-preserving conditional-law transport shift: there exists a measurable map
$T_0 : \alpha \to \beta$ pushing $X_T$ to $X_S$ such that
$\mathbb{P}_T(Y \mid X = x) = \mathbb{P}_S(Y \mid X = T_0(x))$ via kernel $\kappa$. -/
def IsTransportShift {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P_S : Measure (β × ℝ)) (P_T : Measure (α × ℝ)) (T₀ : α → β) : Prop :=
  IsProbabilityMeasure P_S ∧
    IsProbabilityMeasure P_T ∧
    ∃ (hT₀ : Measurable T₀) (κ : Kernel β ℝ),
      IsMarkovKernel κ ∧
      (P_T.map Prod.fst).map T₀ = P_S.map Prod.fst ∧
      P_S = (P_S.map Prod.fst) ⊗ₘ κ ∧
      P_T = (P_T.map Prod.fst) ⊗ₘ (κ.comap T₀ hT₀)

lemma isTransportShift_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P_S : Measure (β × ℝ)) (P_T : Measure (α × ℝ)) (T₀ : α → β) :
    IsTransportShift P_S P_T T₀ =
      (IsProbabilityMeasure P_S ∧
        IsProbabilityMeasure P_T ∧
        ∃ (hT₀ : Measurable T₀) (κ : Kernel β ℝ),
          IsMarkovKernel κ ∧
          (P_T.map Prod.fst).map T₀ = P_S.map Prod.fst ∧
          P_S = (P_S.map Prod.fst) ⊗ₘ κ ∧
          P_T = (P_T.map Prod.fst) ⊗ₘ (κ.comap T₀ hT₀)) := by rfl

namespace IsTransportShift

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {P_S : Measure (β × ℝ)} {P_T : Measure (α × ℝ)} {T₀ : α → β}

theorem isProbabilityMeasure_source (h : IsTransportShift P_S P_T T₀) :
    IsProbabilityMeasure P_S := h.1

theorem isProbabilityMeasure_target (h : IsTransportShift P_S P_T T₀) :
    IsProbabilityMeasure P_T := h.2.1

theorem measurable_transport (h : IsTransportShift P_S P_T T₀) : Measurable T₀ :=
  h.2.2.choose

theorem map_fst_transport_eq (h : IsTransportShift P_S P_T T₀) :
    (P_T.map Prod.fst).map T₀ = P_S.map Prod.fst :=
  h.2.2.choose_spec.choose_spec.2.1

/-- Joint pushforward equality: under `IsTransportShift`,
$(T_0(X_T), Y_T) \stackrel{d}{=} (X_S, Y_S)$. -/
theorem map_transport_prod_eq (h : IsTransportShift P_S P_T T₀) :
    P_T.map (fun z : α × ℝ ↦ (T₀ z.1, z.2)) = P_S := by
  have : IsProbabilityMeasure P_S := h.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := h.isProbabilityMeasure_target
  obtain ⟨hT₀, κ, hκ, hmarg, hS, hT⟩ := h.2.2
  have hmap_meas : Measurable (fun z : α × ℝ ↦ (T₀ z.1, z.2)) :=
    (hT₀.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hmap_meas hE, hT,
    Measure.compProd_apply (hmap_meas hE), hS, Measure.compProd_apply hE]
  have heq : ∀ x : α,
      (κ.comap T₀ hT₀ x) (Prod.mk x ⁻¹' ((fun z : α × ℝ ↦ (T₀ z.1, z.2)) ⁻¹' E)) =
        κ (T₀ x) (Prod.mk (T₀ x) ⁻¹' E) := fun x ↦ by
    rw [Kernel.comap_apply]
    rfl
  simp_rw [heq]
  have hm_k : Measurable (fun u : β ↦ κ u (Prod.mk u ⁻¹' E)) :=
    Kernel.measurable_kernel_prodMk_left hE
  rw [← lintegral_map hm_k hT₀, hmarg]

/-- Shared conditional law of `Y` given `T₀(X)` on target and `Y` given `X` on source. -/
theorem sharedCondLaw (h : IsTransportShift P_S P_T T₀) :
    SharedCondLaw Prod.snd (T₀ ∘ Prod.fst) P_T Prod.snd Prod.fst P_S := by
  have : IsProbabilityMeasure P_S := h.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := h.isProbabilityMeasure_target
  obtain ⟨hT₀, κ, hκ, hmarg, hS, hT⟩ := h.2.2
  refine ⟨κ, hκ, ?_, ?_⟩
  · have hprod : P_T.map (fun z : α × ℝ ↦ ((T₀ ∘ Prod.fst) z, z.2)) = P_S :=
      h.map_transport_prod_eq
    have hcomp : P_T.map (T₀ ∘ Prod.fst) = P_S.map Prod.fst := by
      rw [← hmarg, Measure.map_map hT₀ measurable_fst]
    rw [hprod, hcomp]
    simpa [Measure.map_id] using hS
  · simpa [Measure.map_id] using hS

/-- Expectation transfer along $T_0$: $\mathbb{E}_T[\varphi(T_0(X), Y)] =
\mathbb{E}_S[\varphi(X, Y)]$. -/
theorem integral_comp_transport (h : IsTransportShift P_S P_T T₀) {φ : β × ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ P_S) :
    ∫ z, φ (T₀ z.1, z.2) ∂P_T = ∫ z, φ z ∂P_S := by
  have hmap := h.map_transport_prod_eq
  have hmeas : AEMeasurable (fun z : α × ℝ ↦ (T₀ z.1, z.2)) P_T :=
    ((h.measurable_transport.comp measurable_fst).prodMk measurable_snd).aemeasurable
  rw [← hmap, integral_map hmeas (hmap ▸ hφ)]

/-- Almost-sure transfer along $T_0$. -/
theorem ae_comp_transport_iff (h : IsTransportShift P_S P_T T₀) {p : β × ℝ → Prop}
    (hp : MeasurableSet {z : β × ℝ | p z}) :
    (∀ᵐ z ∂P_T, p (T₀ z.1, z.2)) ↔ (∀ᵐ z ∂P_S, p z) := by
  have hmeas : Measurable (fun z : α × ℝ ↦ (T₀ z.1, z.2)) :=
    (h.measurable_transport.comp measurable_fst).prodMk measurable_snd
  rw [← h.map_transport_prod_eq]
  exact (ae_map_iff hmeas.aemeasurable hp).symm

/-- Probability transfer along $T_0$: $\mathbb{P}_T((T_0(X), Y) \in E) = \mathbb{P}_S(E)$. -/
theorem measureReal_comp_transport (h : IsTransportShift P_S P_T T₀) {E : Set (β × ℝ)}
    (hE : MeasurableSet E) :
    P_T.real {z : α × ℝ | (T₀ z.1, z.2) ∈ E} = P_S.real E := by
  have hmeas : Measurable (fun z : α × ℝ ↦ (T₀ z.1, z.2)) :=
    (h.measurable_transport.comp measurable_fst).prodMk measurable_snd
  have hpre : {z : α × ℝ | (T₀ z.1, z.2) ∈ E} = (fun z : α × ℝ ↦ (T₀ z.1, z.2)) ⁻¹' E := by rfl
  rw [← h.map_transport_prod_eq, measureReal_def, measureReal_def,
    Measure.map_apply hmeas hE, hpre]

end IsTransportShift

/-- Upper-tail Lipschitz surrogate loss $\ell_\delta(u) = \max\{0, \min\{1, -u / \delta\}\}$:
equals $1$ for $u \le -\delta$, $0$ for $u \ge 0$, and $-u / \delta$ on $[-\delta, 0]$. -/
def otUpperSurrogate (δ u : ℝ) : ℝ :=
  max 0 (min 1 (-u / δ))

lemma otUpperSurrogate_def (δ u : ℝ) :
    otUpperSurrogate δ u = max 0 (min 1 (-u / δ)) := by rfl

@[simp]
theorem otUpperSurrogate_nonneg (δ u : ℝ) : 0 ≤ otUpperSurrogate δ u :=
  le_max_left 0 _

theorem otUpperSurrogate_le_one (δ u : ℝ) : otUpperSurrogate δ u ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

theorem otUpperSurrogate_mem_Icc (δ u : ℝ) : otUpperSurrogate δ u ∈ Icc (0 : ℝ) 1 :=
  ⟨otUpperSurrogate_nonneg δ u, otUpperSurrogate_le_one δ u⟩

theorem otUpperSurrogate_eq_zero_of_nonneg {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) :
    otUpperSurrogate δ u = 0 := by
  rw [otUpperSurrogate_def, max_eq_left_iff]
  refine (min_le_right 1 _).trans ?_
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hδ.le

theorem otUpperSurrogate_eq_one_of_le {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ -δ) :
    otUpperSurrogate δ u = 1 := by
  rw [otUpperSurrogate_def]
  have h1 : 1 ≤ -u / δ := (le_div_iff₀ hδ).mpr (by linarith)
  simp [min_eq_left h1]

theorem indicator_le_otUpperSurrogate {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    (if u ≤ -δ then (1 : ℝ) else 0) ≤ otUpperSurrogate δ u := by
  split_ifs with hu
  · rw [otUpperSurrogate_eq_one_of_le hδ hu]
  · exact otUpperSurrogate_nonneg δ u

/-- $(1/\delta)$-Lipschitz continuity of $u \mapsto \ell_\delta(u)$ for $\delta > 0$. -/
theorem abs_otUpperSurrogate_sub_le {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    |otUpperSurrogate δ a - otUpperSurrogate δ b| ≤ δ⁻¹ * |a - b| := by
  rw [otUpperSurrogate_def, otUpperSurrogate_def]
  have h1 :
      |max (0 : ℝ) (min 1 (-a / δ)) - max 0 (min 1 (-b / δ))| ≤
        |min (1 : ℝ) (-a / δ) - min 1 (-b / δ)| :=
    (abs_max_sub_max_le_max 0 (min 1 (-a / δ)) 0 (min 1 (-b / δ))).trans_eq (by simp)
  have h2 : |min (1 : ℝ) (-a / δ) - min 1 (-b / δ)| ≤ |-a / δ - -b / δ| :=
    (abs_min_sub_min_le_max 1 (-a / δ) 1 (-b / δ)).trans_eq (by simp)
  refine (h1.trans h2).trans_eq ?_
  rw [show -a / δ - -b / δ = (-δ⁻¹) * (a - b) by ring, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr hδ)]

theorem measurable_otUpperSurrogate (δ : ℝ) : Measurable (otUpperSurrogate δ) :=
  measurable_const.max (measurable_const.min (measurable_id.neg.div_const δ))

/-- Step 1 optimization for the transported interval algorithm on labeled source samples. -/
def IsAlg2Step1Minimizer {β κ : Type*} [Fintype κ] (m₀ : β → ℝ) (ℱ : Set (β → ℝ))
    (dS1 : κ → β × ℝ) (f : β → ℝ) : Prop :=
  f ∈ ℱ ∧
    (∀ i, resSq m₀ (dS1 i) ≤ f (dS1 i).1) ∧
    ∀ g ∈ ℱ, (∀ i, resSq m₀ (dS1 i) ≤ g (dS1 i).1) →
      empiricalExpectation dS1 (fun z ↦ f z.1) ≤ empiricalExpectation dS1 (fun z ↦ g z.1)

lemma isAlg2Step1Minimizer_def {β κ : Type*} [Fintype κ] (m₀ : β → ℝ) (ℱ : Set (β → ℝ))
    (dS1 : κ → β × ℝ) (f : β → ℝ) :
    IsAlg2Step1Minimizer m₀ ℱ dS1 f =
      (f ∈ ℱ ∧
        (∀ i, resSq m₀ (dS1 i) ≤ f (dS1 i).1) ∧
        ∀ g ∈ ℱ, (∀ i, resSq m₀ (dS1 i) ≤ g (dS1 i).1) →
          empiricalExpectation dS1 (fun z ↦ f z.1) ≤ empiricalExpectation dS1 (fun z ↦ g z.1)) := by
  rfl

/-- Step 2 shrinkage level $\hat{\lambda}(\alpha)$ in the transported interval algorithm. -/
def alg2ShrinkageLevel {β κ : Type*} [Fintype κ] (m₀ : β → ℝ) (δ α_cov : ℝ)
    (fInit : β → ℝ) (dS2 : κ → β × ℝ) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧
    empiricalExpectation dS2 (fun z ↦ if lam * (fInit z.1 + δ) ≤ resSq m₀ z then (1 : ℝ) else 0) ≤
      α_cov}

lemma alg2ShrinkageLevel_def {β κ : Type*} [Fintype κ] (m₀ : β → ℝ) (δ α_cov : ℝ)
    (fInit : β → ℝ) (dS2 : κ → β × ℝ) :
    alg2ShrinkageLevel m₀ δ α_cov fInit dS2 =
      sInf {lam : ℝ | 0 < lam ∧
        empiricalExpectation dS2
          (fun z ↦ if lam * (fInit z.1 + δ) ≤ resSq m₀ z then (1 : ℝ) else 0) ≤ α_cov} := by rfl

theorem alg2ShrinkageLevel_nonneg {β κ : Type*} [Fintype κ] (m₀ : β → ℝ) (δ α_cov : ℝ)
    (fInit : β → ℝ) (dS2 : κ → β × ℝ) :
    0 ≤ alg2ShrinkageLevel m₀ δ α_cov fInit dS2 := by
  rw [alg2ShrinkageLevel_def]
  exact Real.sInf_nonneg fun _ hx ↦ hx.1.le

/-- Output transported prediction interval from two-step aggregation under transport shift. -/
def alg2PredInterval {α β κ : Type*} [Fintype κ] (m₀ : β → ℝ) (THat : α → β)
    (δ α_cov : ℝ) (fInit : β → ℝ) (dS2 : κ → β × ℝ) (x : α) : Set ℝ :=
  symmetricPredInterval (m₀ ∘ THat)
    (fun x' ↦ alg2ShrinkageLevel m₀ δ α_cov fInit dS2 * (fInit (THat x') + δ)) x

lemma alg2PredInterval_def {α β κ : Type*} [Fintype κ] (m₀ : β → ℝ) (THat : α → β)
    (δ α_cov : ℝ) (fInit : β → ℝ) (dS2 : κ → β × ℝ) (x : α) :
    alg2PredInterval m₀ THat δ α_cov fInit dS2 x =
      symmetricPredInterval (m₀ ∘ THat)
        (fun x' ↦ alg2ShrinkageLevel m₀ δ α_cov fInit dS2 * (fInit (THat x') + δ)) x := by rfl

/-- Minimal target oracle squared width $\Delta$ over $f \in \mathcal{F}$ with $P_T$-integrable
$f \circ T_0$ covering $Y^2$ almost surely on the target domain. -/
def transportMinWidth {α β : Type*} [MeasurableSpace α]
    (P_T : Measure (α × ℝ)) (T₀ : α → β) (ℱ : Set (β → ℝ)) : ℝ :=
  sInf ((fun f : β → ℝ ↦ ∫ z, f (T₀ z.1) ∂P_T) ''
    {f ∈ ℱ | Integrable (fun z ↦ f (T₀ z.1)) P_T ∧ ∀ᵐ z ∂P_T, z.2 ^ 2 ≤ f (T₀ z.1)})

lemma transportMinWidth_def {α β : Type*} [MeasurableSpace α]
    (P_T : Measure (α × ℝ)) (T₀ : α → β) (ℱ : Set (β → ℝ)) :
    transportMinWidth P_T T₀ ℱ =
      sInf ((fun f : β → ℝ ↦ ∫ z, f (T₀ z.1) ∂P_T) ''
        {f ∈ ℱ | Integrable (fun z ↦ f (T₀ z.1)) P_T ∧ ∀ᵐ z ∂P_T, z.2 ^ 2 ≤ f (T₀ z.1)}) := by
  rfl

/-- Model aggregation function class: nonnegative linear combinations
$\{\sum_{j=1}^K \alpha_j f_j : \alpha_j \ge 0\}$. -/
def modelAggClass {β : Type*} {K : ℕ} (cand : Fin K → β → ℝ) : Set (β → ℝ) :=
  {f : β → ℝ | ∃ c : Fin K → ℝ, (∀ j, 0 ≤ c j) ∧ f = fun x ↦ ∑ j : Fin K, c j * cand j x}

lemma modelAggClass_def {β : Type*} {K : ℕ} (cand : Fin K → β → ℝ) :
    modelAggClass cand =
      {f : β → ℝ | ∃ c : Fin K → ℝ, (∀ j, 0 ≤ c j) ∧ f = fun x ↦ ∑ j : Fin K, c j * cand j x} := by
  rfl

/-- Conditional squared-response CDF $G$-Lipschitz regularity: for $P_{S,X}$-a.e. covariate $u$,
the conditional law of $Y^2$ given $X = u$ assigns mass at most $G (b - a)$ to $[a, b)$ for all
$0 \le a \le b$. -/
def HasCondSqLipschitzCDF {β : Type*} [MeasurableSpace β]
    (P_S : Measure (β × ℝ)) (κ : Kernel β ℝ) (G : ℝ) : Prop :=
  IsMarkovKernel κ ∧
    P_S = (P_S.map Prod.fst) ⊗ₘ κ ∧
    ∀ᵐ u ∂(P_S.map Prod.fst), ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (κ u).real {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < b} ≤ G * (b - a)

lemma hasCondSqLipschitzCDF_def {β : Type*} [MeasurableSpace β]
    (P_S : Measure (β × ℝ)) (κ : Kernel β ℝ) (G : ℝ) :
    HasCondSqLipschitzCDF P_S κ G =
      (IsMarkovKernel κ ∧
        P_S = (P_S.map Prod.fst) ⊗ₘ κ ∧
        ∀ᵐ u ∂(P_S.map Prod.fst), ∀ a b : ℝ, 0 ≤ a → a ≤ b →
          (κ u).real {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < b} ≤ G * (b - a)) := by rfl

/-- Conditional survival Lipschitzness and atomlessness of $Y^2 \mid X$ under
`HasCondSqLipschitzCDF`. -/
theorem HasCondSqLipschitzCDF.abs_survival_sub_le {β : Type*} [MeasurableSpace β]
    {P_S : Measure (β × ℝ)} {κ : Kernel β ℝ} {G : ℝ}
    (h : HasCondSqLipschitzCDF P_S κ G) :
    ∀ᵐ u ∂(P_S.map Prod.fst), ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |(κ u).real {y : ℝ | a ≤ y ^ 2} - (κ u).real {y : ℝ | b ≤ y ^ 2}| ≤ G * |a - b| := by
  have : IsMarkovKernel κ := h.1
  filter_upwards [h.2.2] with u hu a b ha hb
  have haux : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      (κ u).real {r : ℝ | x ≤ r ^ 2} - (κ u).real {r : ℝ | y ≤ r ^ 2} ≤ G * (y - x) := by
    intro x y hx hxy
    have hm_x : MeasurableSet {r : ℝ | x ≤ r ^ 2} :=
      measurableSet_le measurable_const (measurable_id.pow_const 2)
    have hm_y : MeasurableSet {r : ℝ | y ≤ r ^ 2} :=
      measurableSet_le measurable_const (measurable_id.pow_const 2)
    have hsub : {r : ℝ | y ≤ r ^ 2} ⊆ {r : ℝ | x ≤ r ^ 2} := fun r hr ↦ hxy.trans hr
    have hsdiff : {r : ℝ | x ≤ r ^ 2} \ {r : ℝ | y ≤ r ^ 2} = {r : ℝ | x ≤ r ^ 2 ∧ r ^ 2 < y} := by
      ext r; simp [not_le]
    rw [← measureReal_sdiff hsub hm_y (measure_ne_top (κ u) _), hsdiff]
    exact hu x y hx hxy
  rcases le_total a b with hab | hba
  · have hnonneg : 0 ≤ (κ u).real {r : ℝ | a ≤ r ^ 2} - (κ u).real {r : ℝ | b ≤ r ^ 2} :=
      sub_nonneg.mpr (measureReal_mono fun r hr ↦ hab.trans hr)
    rw [abs_of_nonneg hnonneg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact haux a b ha hab
  · have hnonneg : 0 ≤ (κ u).real {r : ℝ | b ≤ r ^ 2} - (κ u).real {r : ℝ | a ≤ r ^ 2} :=
      sub_nonneg.mpr (measureReal_mono fun r hr ↦ hba.trans hr)
    rw [abs_sub_comm, abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact haux b a hb hba

theorem HasCondSqLipschitzCDF.ae_atomless_sq {β : Type*} [MeasurableSpace β]
    {P_S : Measure (β × ℝ)} {κ : Kernel β ℝ} {G : ℝ}
    (h : HasCondSqLipschitzCDF P_S κ G) :
    ∀ᵐ u ∂(P_S.map Prod.fst), ∀ a : ℝ, 0 ≤ a → (κ u).real {y : ℝ | y ^ 2 = a} = 0 := by
  have : IsMarkovKernel κ := h.1
  filter_upwards [h.2.2] with u hu a ha
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
  have hG : 0 ≤ G := by
    have h0 := hu 0 1 le_rfl zero_le_one
    linarith [measureReal_nonneg (μ := κ u) (s := {y : ℝ | 0 ≤ y ^ 2 ∧ y ^ 2 < 1})]
  have hdelta_pos : 0 < ε / (G + 1) := div_pos hε (by linarith)
  have hsub : {y : ℝ | y ^ 2 = a} ⊆ {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < a + ε / (G + 1)} := by
    intro y hy
    rw [Set.mem_ofPred_eq] at hy ⊢
    exact ⟨hy.symm.le, by linarith⟩
  calc (κ u).real {y : ℝ | y ^ 2 = a}
      ≤ (κ u).real {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < a + ε / (G + 1)} := measureReal_mono hsub
    _ ≤ G * ((a + ε / (G + 1)) - a) := hu a (a + ε / (G + 1)) ha (by linarith)
    _ = G * (ε / (G + 1)) := by ring
    _ ≤ (G + 1) * (ε / (G + 1)) := by
          gcongr
          linarith
    _ = 0 + ε := by field_simp [(by linarith : G + 1 ≠ 0)]; ring

end OptimalTransportDefs

end

end Papers.arxiv_2405_10302
