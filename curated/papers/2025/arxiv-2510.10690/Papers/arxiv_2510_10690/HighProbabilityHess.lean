module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdurakhmon Sadiev, Peter Richtárik, Ilyas
   Fatkhullin, "Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample
   Complexity Limits", arXiv:2510.10690, https://arxiv.org/abs/2510.10690. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10690.Defs
public import Papers.arxiv_2510_10690.ExpectedConvergenceSetup
public import Papers.arxiv_2510_10690.HighProbabilitySetup
public import Papers.arxiv_2510_10690.TechnicalLemmas

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# High-Probability Concentration of Clipped Hessian Momentum (`arXiv:2510.10690`)

Formalization of Lemma `\label{lem:technical_lemma_hp_2}` (`main.tex:1642-1766`) for Algorithm 2
(`Clip NSGDHess`) from:

* Abdurakhmon Sadiev, Peter Richtárik, and Ilyas Fatkhullin,
  *Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample Complexity
  Limits*, `arXiv:2510.10690`.

## Main declarations

- **Clipped Hessian conditional mean and variance**: `clipHessMean`, `clipHessCondVar`.
- **Unbiased Hessian increment, Cutkosky projection, and Bernstein events**:
  `clipNsgdHessUnbiased`, `clipNsgdHessWeighted`, `clipNsgdHessVarEnv`,
  `clipNsgdHessCutkosky`, `clipNsgdHessSqDiff`, `clipNsgdHessEvent1`, `clipNsgdHessEvent2`.
- **Probability bounds and deterministic implication (`lem:technical_lemma_hp_2`)**:
  `clipNsgdHessEvent1_prob_ge`, `clipNsgdHessEvent2_prob_ge`,
  `clipNsgdHess_sum_norm_le_on_events`, `hp_hess_momentum_concentration`.

## Source correspondence

- Lemma `\label{lem:technical_lemma_hp_2}` (`main.tex:1642-1766`):
  `hp_hess_momentum_concentration`, `clipNsgdHessEvent1_prob_ge`,
  `clipNsgdHessEvent2_prob_ge`, `clipNsgdHess_sum_norm_le_on_events`.

## Formalization Notes

- Minor typographical slips in the proof of Lemma `\label{lem:technical_lemma_hp_2}`:
  `main.tex:1667-1668` drops `+ 1` on `(1 - α)^{t - j}` in the first line, `main.tex:1715`
  writes `λ^{2 - p}` and `σ^p` without subscript `h` and `γ^p`, `main.tex:1734` writes `λ^p` for
  `λ_h^p`, and `main.tex:1754` drops `γ^p`; the stated constant `59` holds cleanly with the true
  Hessian-clipping parameters (`(4 / 3 + 6 * √6 + 24 + √(32 / 3 + 48 * √6 + 216)) < 59`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_10690

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### High-Probability Concentration of Hessian Momentum (`lem:technical_lemma_hp_2`) -/

section HessMomentumConcentration

variable {E Ξ : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Conditional expectation `𝔼_{ξ_hat, q}[clip(hessF(q u₁ + (1 - q) u₂, ξ_hat)(u₁ - u₂), lamH)]`
for fixed consecutive iterates `u = (u₁, u₂)`. -/
def clipHessMean (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ) (lamH : ℝ)
    (u : E × E) : E :=
  ∫ r : Ξ × ℝ, clipVec lamH (hessF (r.2 • u.1 + (1 - r.2) • u.2) r.1 (u.1 - u.2))
    ∂(μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1))

theorem clipHessMean_def (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ) (lamH : ℝ)
    (u : E × E) :
    clipHessMean hessF μ_ξ lamH u =
      ∫ r : Ξ × ℝ, clipVec lamH (hessF (r.2 • u.1 + (1 - r.2) • u.2) r.1 (u.1 - u.2))
        ∂(μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1)) := by
  rfl

/-- Conditional variance of the clipped Hessian-vector product around `clipHessMean` for fixed
consecutive iterates `u = (u₁, u₂)`. -/
def clipHessCondVar (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ) (lamH : ℝ)
    (u : E × E) : ℝ :=
  ∫ r : Ξ × ℝ,
    ‖clipVec lamH (hessF (r.2 • u.1 + (1 - r.2) • u.2) r.1 (u.1 - u.2)) -
        clipHessMean hessF μ_ξ lamH u‖ ^ 2
    ∂(μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1))

theorem clipHessCondVar_def (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ) (lamH : ℝ)
    (u : E × E) :
    clipHessCondVar hessF μ_ξ lamH u =
      ∫ r : Ξ × ℝ,
        ‖clipVec lamH (hessF (r.2 • u.1 + (1 - r.2) • u.2) r.1 (u.1 - u.2)) -
            clipHessMean hessF μ_ξ lamH u‖ ^ 2
        ∂(μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1)) := by
  rfl

/-- Unbiased clipped Hessian-vector increment `ω_{k+1}^u` (`main.tex:1498`) on path space. -/
def clipNsgdHessUnbiased (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (T k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : E :=
  if k < T then
    let x := clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
      (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω) (fun m ↦ nsgdPathXiHat T m ω)
    let qk := nsgdPathQ T (k + 1) ω
    clipVec (γ * lamBarH)
        (hessF (qk • x (k + 1) + (1 - qk) • x k) (nsgdPathXiHat T (k + 1) ω)
          (x (k + 1) - x k)) -
      clipHessMean hessF μ_ξ (γ * lamBarH) (x (k + 1), x k)
  else 0

/-- Weighted unbiased Hessian increment `(1 - α)^{t - k} • ω_{k+1}^u` for `k < t`. -/
def clipNsgdHessWeighted (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (T t k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : E :=
  if k < t then
    (1 - α) ^ (t - k) • clipNsgdHessUnbiased gradF hessF μ_ξ x₀ γ α lamG lamBarH T k ω
  else 0

/-- Conditional variance envelope `(1 - α)^{2(t - k)} * clipHessCondVar (x_{k+1}, x_k)`. -/
def clipNsgdHessVarEnv (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (T t k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : ℝ :=
  if k < t then
    let x := clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
      (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω) (fun m ↦ nsgdPathXiHat T m ω)
    (1 - α) ^ (2 * (t - k)) * clipHessCondVar hessF μ_ξ (γ * lamBarH) (x (k + 1), x k)
  else 0

/-- Cutkosky scalar projection `W_k^t` for the weighted unbiased Hessian sum (`main.tex:1658`). -/
def clipNsgdHessCutkosky (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (T t k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : ℝ :=
  cutkoskySignedProjectionSeq
    (fun i ↦ clipNsgdHessWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t i ω) k

/-- Squared-norm martingale difference `Z_k^t` (`main.tex:1657`). -/
def clipNsgdHessSqDiff (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (T t k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : ℝ :=
  ‖clipNsgdHessWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ ^ 2 -
    clipNsgdHessVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω

/-- Unconditional Bernstein event `E_{⑤, t}` (`\label{eq:def_event_5}`, `main.tex:1727`). -/
def clipNsgdHessEvent1 (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH p L σ_h δ'' : ℝ) (T t : ℕ) :
    Set (Fin (T + 1) → Ξ × Ξ × ℝ) :=
  let lamH := γ * lamBarH
  let c₃ := 2 * lamH
  let G₃ := 18 * lamH ^ (2 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / α
  let logD := Real.log (2 / δ'')
  let b₃ := (c₃ / 3 + Real.sqrt (c₃ ^ 2 / 9 + 2 * G₃)) * logD
  {ω | |∑ k ∈ Finset.range t,
        clipNsgdHessCutkosky gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω| ≤ b₃ ∨
      G₃ * logD < ∑ k ∈ Finset.range t,
        clipNsgdHessVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω}

/-- Unconditional Bernstein event `E_{⑥, t}` (`\label{eq:def_event_6}`, `main.tex:1740`). -/
def clipNsgdHessEvent2 (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH p L σ_h δ'' : ℝ) (T t : ℕ) :
    Set (Fin (T + 1) → Ξ × Ξ × ℝ) :=
  let lamH := γ * lamBarH
  let c₄ := 8 * lamH ^ 2
  let G₄ := 16 * 18 * lamH ^ (4 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / α
  let logD := Real.log (2 / δ'')
  let b₄ := (c₄ / 3 + Real.sqrt (c₄ ^ 2 / 9 + 2 * G₄)) * logD
  {ω | |∑ k ∈ Finset.range t,
        clipNsgdHessSqDiff gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω| ≤ b₄ ∨
      G₄ * logD < ∑ k ∈ Finset.range t,
        16 * lamH ^ 2 * clipNsgdHessVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω}

private lemma clipHessCondVar_nonneg (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ) (lamH : ℝ)
    (u : E × E) : 0 ≤ clipHessCondVar hessF μ_ξ lamH u :=
  integral_nonneg fun _ ↦ sq_nonneg _

section HessConcentrationProofs

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
private lemma stronglyMeasurable_hessInterpVec_fixed (hessF : E → Ξ → E →L[ℝ] E)
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF)) (u : E × E) :
    StronglyMeasurable
      (fun r : Ξ × ℝ ↦ hessF (r.2 • u.1 + (1 - r.2) • u.2) r.1 (u.1 - u.2)) := by
  have hseg : Measurable (fun q : ℝ ↦ q • u.1 + (1 - q) • u.2) :=
    ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)).measurable
  have hop := hhess_sm.comp_measurable ((hseg.comp measurable_snd).prodMk measurable_fst)
  have heval : Continuous (fun T : E →L[ℝ] E ↦ T (u.1 - u.2)) :=
    (ContinuousLinearMap.apply ℝ E (u.1 - u.2)).continuous
  exact heval.comp_stronglyMeasurable hop

omit [CompleteSpace E] in
private lemma stronglyMeasurable_hessInterpVec_on {Ω : Type*} [m : MeasurableSpace Ω]
    (hessF : E → Ξ → E →L[ℝ] E) (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    {u₁ u₂ : Ω → E} (hu₁ : StronglyMeasurable u₁) (hu₂ : StronglyMeasurable u₂) :
    StronglyMeasurable (fun p : Ω × (Ξ × ℝ) ↦
      hessF (p.2.2 • u₁ p.1 + (1 - p.2.2) • u₂ p.1) p.2.1 (u₁ p.1 - u₂ p.1)) := by
  have hu1p : StronglyMeasurable (fun p : Ω × (Ξ × ℝ) ↦ u₁ p.1) :=
    hu₁.comp_measurable measurable_fst
  have hu2p : StronglyMeasurable (fun p : Ω × (Ξ × ℝ) ↦ u₂ p.1) :=
    hu₂.comp_measurable measurable_fst
  have hqp : StronglyMeasurable (fun p : Ω × (Ξ × ℝ) ↦ p.2.2) :=
    (measurable_snd.comp measurable_snd).stronglyMeasurable
  have hq1p : StronglyMeasurable (fun p : Ω × (Ξ × ℝ) ↦ 1 - p.2.2) :=
    (measurable_const.sub (measurable_snd.comp measurable_snd)).stronglyMeasurable
  have hz : StronglyMeasurable (fun p : Ω × (Ξ × ℝ) ↦ p.2.2 • u₁ p.1 + (1 - p.2.2) • u₂ p.1) :=
    (hqp.smul hu1p).add (hq1p.smul hu2p)
  have hop := hhess_sm.comp_measurable (hz.measurable.prodMk (measurable_fst.comp measurable_snd))
  exact isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
    (hop.prodMk (hu1p.sub hu2p))

omit [CompleteSpace E] in
private lemma stronglyMeasurable_clipHessMean_on {Ω : Type*} [m : MeasurableSpace Ω]
    (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ) [IsProbabilityMeasure μ_ξ]
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF)) (lamH : ℝ)
    {u₁ u₂ : Ω → E} (hu₁ : StronglyMeasurable u₁) (hu₂ : StronglyMeasurable u₂) :
    StronglyMeasurable (fun ω ↦ clipHessMean hessF μ_ξ lamH (u₁ ω, u₂ ω)) :=
  (stronglyMeasurable_clipVec_comp
    (stronglyMeasurable_hessInterpVec_on hessF hhess_sm hu₁ hu₂) lamH).integral_prod_right'
    (ν := μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1))

omit [CompleteSpace E] in
private lemma stronglyMeasurable_clipHessCondVar_on {Ω : Type*} [m : MeasurableSpace Ω]
    (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ) [IsProbabilityMeasure μ_ξ]
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF)) (lamH : ℝ)
    {u₁ u₂ : Ω → E} (hu₁ : StronglyMeasurable u₁) (hu₂ : StronglyMeasurable u₂) :
    StronglyMeasurable (fun ω ↦ clipHessCondVar hessF μ_ξ lamH (u₁ ω, u₂ ω)) := by
  have hm := stronglyMeasurable_clipHessMean_on hessF μ_ξ hhess_sm lamH hu₁ hu₂
  have hclip := stronglyMeasurable_clipVec_comp
    (stronglyMeasurable_hessInterpVec_on hessF hhess_sm hu₁ hu₂) lamH
  exact ((hclip.sub (hm.comp_measurable measurable_fst)).norm.pow 2).integral_prod_right'
    (ν := μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1))

omit [CompleteSpace E] in
private lemma stronglyMeasurable_clipHessStepPhi_on {Ω : Type*} [m : MeasurableSpace Ω]
    (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ) [IsProbabilityMeasure μ_ξ]
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF)) (α lamH : ℝ) (t k : ℕ)
    {u₁ u₂ : Ω → E} (hu₁ : StronglyMeasurable u₁) (hu₂ : StronglyMeasurable u₂) :
    StronglyMeasurable (fun p : Ω × (Ξ × Ξ × ℝ) ↦
      (1 - α) ^ (t - k) •
        (clipVec lamH
            (hessF (p.2.2.2 • u₁ p.1 + (1 - p.2.2.2) • u₂ p.1) p.2.2.1 (u₁ p.1 - u₂ p.1)) -
          clipHessMean hessF μ_ξ lamH (u₁ p.1, u₂ p.1))) := by
  have hg_sm := stronglyMeasurable_hessInterpVec_on hessF hhess_sm hu₁ hu₂
  have hproj : Measurable (fun p : Ω × (Ξ × Ξ × ℝ) ↦ (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hm := (stronglyMeasurable_clipHessMean_on hessF μ_ξ hhess_sm lamH hu₁ hu₂).comp_measurable
    (measurable_fst : Measurable (Prod.fst : Ω × (Ξ × Ξ × ℝ) → Ω))
  exact ((stronglyMeasurable_clipVec_comp (hg_sm.comp_measurable hproj) lamH).sub hm).const_smul _

omit [CompleteSpace E] in
private lemma stronglyMeasurable_clipHessCondVar_comp {Ω : Type*} {m : MeasurableSpace Ω}
    (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ) [IsProbabilityMeasure μ_ξ]
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF)) (lamH : ℝ)
    {u₁ u₂ : Ω → E} (hu₁ : StronglyMeasurable[m] u₁) (hu₂ : StronglyMeasurable[m] u₂) :
    StronglyMeasurable[m] (fun ω ↦ clipHessCondVar hessF μ_ξ lamH (u₁ ω, u₂ ω)) :=
  stronglyMeasurable_clipHessCondVar_on (m := m) hessF μ_ξ hhess_sm lamH hu₁ hu₂

omit [CompleteSpace E] in
private lemma stronglyMeasurable_clipHessStepPhi_comp {Ω : Type*} {m : MeasurableSpace Ω}
    (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ) [IsProbabilityMeasure μ_ξ]
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF)) (α lamH : ℝ) (t k : ℕ)
    {u₁ u₂ : Ω → E} (hu₁ : StronglyMeasurable[m] u₁) (hu₂ : StronglyMeasurable[m] u₂) :
    StronglyMeasurable[m.prod inferInstance] (fun p : Ω × (Ξ × Ξ × ℝ) ↦
      (1 - α) ^ (t - k) •
        (clipVec lamH
            (hessF (p.2.2.2 • u₁ p.1 + (1 - p.2.2.2) • u₂ p.1) p.2.2.1 (u₁ p.1 - u₂ p.1)) -
          clipHessMean hessF μ_ξ lamH (u₁ p.1, u₂ p.1))) :=
  stronglyMeasurable_clipHessStepPhi_on (m := m) hessF μ_ξ hhess_sm α lamH t k hu₁ hu₂

omit [CompleteSpace E] in
private lemma norm_clipNsgdHessUnbiased_le (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    {μ_ξ : Measure Ξ} [IsProbabilityMeasure μ_ξ]
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) {γ : ℝ} (hγ : 0 ≤ γ) (α lamG : ℝ) {lamBarH : ℝ} (hlamBarH : 0 ≤ lamBarH)
    (T k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) :
    ‖clipNsgdHessUnbiased gradF hessF μ_ξ x₀ γ α lamG lamBarH T k ω‖ ≤
      2 * (γ * lamBarH) := by
  dsimp only [clipNsgdHessUnbiased]
  split_ifs with hk
  · let u : E × E :=
      (clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
        (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω) (fun m ↦ nsgdPathXiHat T m ω)
        (k + 1),
       clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
        (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω) (fun m ↦ nsgdPathXiHat T m ω) k)
    have hu_sm := stronglyMeasurable_hessInterpVec_fixed hessF hhess_sm u
    change ‖clipVec (γ * lamBarH)
        (hessF (nsgdPathQ T (k + 1) ω • u.1 + (1 - nsgdPathQ T (k + 1) ω) • u.2)
          (nsgdPathXiHat T (k + 1) ω) (u.1 - u.2)) -
      clipHessMean hessF μ_ξ (γ * lamBarH) u‖ ≤ 2 * (γ * lamBarH)
    rw [clipHessMean_def]
    exact norm_clipVec_sub_expectation_le
      (μ := μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1)) hu_sm.aestronglyMeasurable
      (mul_nonneg hγ hlamBarH) (nsgdPathXiHat T (k + 1) ω, nsgdPathQ T (k + 1) ω)
  · rw [norm_zero]; exact mul_nonneg two_pos.le (mul_nonneg hγ hlamBarH)

omit [CompleteSpace E] in
private lemma clipHessCondVar_le_four_sq (hessF : E → Ξ → E →L[ℝ] E) {μ_ξ : Measure Ξ}
    [IsProbabilityMeasure μ_ξ] (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    {lamH : ℝ} (hlamH : 0 ≤ lamH) (u : E × E) :
    clipHessCondVar hessF μ_ξ lamH u ≤ 4 * lamH ^ 2 := by
  let ν := μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1)
  have hu_sm := stronglyMeasurable_hessInterpVec_fixed hessF hhess_sm u
  have hsm : StronglyMeasurable (fun r : Ξ × ℝ ↦
      ‖clipVec lamH (hessF (r.2 • u.1 + (1 - r.2) • u.2) r.1 (u.1 - u.2)) -
          clipHessMean hessF μ_ξ lamH u‖ ^ 2) :=
    ((stronglyMeasurable_clipVec_comp hu_sm lamH).sub stronglyMeasurable_const).norm.pow 2
  have hpt : ∀ r : Ξ × ℝ,
      ‖clipVec lamH (hessF (r.2 • u.1 + (1 - r.2) • u.2) r.1 (u.1 - u.2)) -
          clipHessMean hessF μ_ξ lamH u‖ ^ 2 ≤ 4 * lamH ^ 2 := fun r ↦ by
    have h1 : ‖clipVec lamH (hessF (r.2 • u.1 + (1 - r.2) • u.2) r.1 (u.1 - u.2)) -
        clipHessMean hessF μ_ξ lamH u‖ ≤ 2 * lamH := by
      rw [clipHessMean_def]
      exact norm_clipVec_sub_expectation_le (μ := ν) hu_sm.aestronglyMeasurable hlamH r
    nlinarith [norm_nonneg
      (clipVec lamH (hessF (r.2 • u.1 + (1 - r.2) • u.2) r.1 (u.1 - u.2)) -
        clipHessMean hessF μ_ξ lamH u)]
  calc clipHessCondVar hessF μ_ξ lamH u
      ≤ ∫ _ : Ξ × ℝ, 4 * lamH ^ 2 ∂ν :=
        integral_mono
          (Integrable.of_bound hsm.aestronglyMeasurable (4 * lamH ^ 2) (ae_of_all _ fun r ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt r))
          (integrable_const _) hpt
    _ = 4 * lamH ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma clipNsgdHessWeighted_properties {gradF : E → Ξ → E} {hessF : E → Ξ → E →L[ℝ] E}
    (μ_ξ : Measure Ξ) [IsProbabilityMeasure μ_ξ]
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) {γ α lamG lamBarH : ℝ} (hγ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hlamBarH : 0 ≤ lamBarH) {T t : ℕ} (ht : t ≤ T) :
    let μ := nsgdPathMeasure μ_ξ T
    let ℱ := clipNsgdPathFiltration Ξ T
    let W := clipNsgdHessWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t
    let V := clipNsgdHessVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t
    let lamH := γ * lamBarH
    IsMartingaleDifference W ℱ μ ∧
      (∀ k ω, ‖W k ω‖ ≤ 2 * lamH) ∧ (∀ k, StronglyMeasurable[ℱ k] (V k)) ∧
      (∀ k ω, 0 ≤ V k ω) ∧ (∀ k ω, V k ω ≤ 4 * lamH ^ 2) ∧
      (∀ k, μ[fun ω ↦ ‖W k ω‖ ^ 2 | ℱ k] =ᵐ[μ] V k) := by
  intro μ ℱ W V lamH
  have := isProbabilityMeasure_nsgdStepMeasure μ_ξ
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  have hlamH : 0 ≤ lamH := mul_nonneg hγ hlamBarH
  let X : ℕ → (Fin (T + 1) → Ξ × Ξ × ℝ) → E := fun m ω ↦
    clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
      (fun j ↦ nsgdPathQ T j ω) (fun j ↦ nsgdPathXi T j ω) (fun j ↦ nsgdPathXiHat T j ω) m
  have hx_sm : ∀ m ≤ T, StronglyMeasurable[ℱ (m - 1)] (X m) := fun m hm ↦
    (stronglyMeasurable_clipNsgdHessTrajectory_step gradF hessF hgrad_sm hhess_sm
      x₀ γ α lamG lamBarH T m hm).1
  have hpow_le : ∀ k, (1 - α) ^ k ≤ 1 := fun k ↦ pow_le_one₀ (sub_nonneg.mpr hα₁) (by linarith)
  have hW_bdd : ∀ k ω, ‖W k ω‖ ≤ 2 * lamH := fun k ω ↦ by
    dsimp only [W, clipNsgdHessWeighted]; split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα₁) _)]
      exact (mul_le_mul (hpow_le _)
        (norm_clipNsgdHessUnbiased_le gradF hessF hhess_sm x₀ hγ α lamG hlamBarH T k ω)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [norm_zero]; exact mul_nonneg two_pos.le hlamH
  have hV_sm : ∀ k, StronglyMeasurable[ℱ k] (V k) := fun k ↦ by
    by_cases hkt : k < t
    · have hkT : k < T := lt_of_lt_of_le hkt ht
      have hx1 : StronglyMeasurable[ℱ k] (X (k + 1)) := by
        simpa only [Nat.add_sub_cancel] using hx_sm (k + 1) hkT
      have hx0 : StronglyMeasurable[ℱ k] (X k) :=
        (hx_sm k hkT.le).mono (ℱ.mono (Nat.sub_le k 1))
      have heq : V k = fun ω ↦
          (1 - α) ^ (2 * (t - k)) * clipHessCondVar hessF μ_ξ lamH (X (k + 1) ω, X k ω) :=
        funext fun ω ↦ by simp only [V, clipNsgdHessVarEnv, hkt, ↓reduceIte, X, lamH]
      rw [heq]
      exact (stronglyMeasurable_clipHessCondVar_comp hessF μ_ξ hhess_sm lamH hx1 hx0).const_mul _
    · have heq : V k = 0 := funext fun ω ↦ by
        simp only [V, clipNsgdHessVarEnv, hkt, ↓reduceIte, Pi.zero_apply]
      rw [heq]; exact stronglyMeasurable_zero
  have hV_nn : ∀ k ω, 0 ≤ V k ω := fun k ω ↦ by
    dsimp only [V, clipNsgdHessVarEnv]; split_ifs
    · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hα₁) _)
        (clipHessCondVar_nonneg hessF μ_ξ lamH _)
    · exact le_rfl
  have hV_bdd : ∀ k ω, V k ω ≤ 4 * lamH ^ 2 := fun k ω ↦ by
    dsimp only [V, clipNsgdHessVarEnv]; split_ifs
    · exact (mul_le_mul (hpow_le _) (clipHessCondVar_le_four_sq hessF hhess_sm hlamH _)
        (clipHessCondVar_nonneg hessF μ_ξ lamH _) zero_le_one).trans_eq (one_mul _)
    · positivity
  have hnonempty_ξ : Nonempty Ξ := nonempty_of_isProbabilityMeasure μ_ξ
  let s₀ : Ξ × Ξ × ℝ := (Classical.arbitrary Ξ, Classical.arbitrary Ξ, 0)
  have hstep_vec : ∀ k, StronglyMeasurable[ℱ (k + 1)] (W k) ∧ Integrable (W k) μ ∧
      μ[W k | ℱ k] =ᵐ[μ] 0 ∧ μ[fun ω ↦ ‖W k ω‖ ^ 2 | ℱ k] =ᵐ[μ] V k := fun k ↦ by
    by_cases hkt : k < t
    · have hkT : k < T := lt_of_lt_of_le hkt ht
      have hx1 : StronglyMeasurable[ℱ k] (X (k + 1)) := by
        simpa only [Nat.add_sub_cancel] using hx_sm (k + 1) hkT
      have hx0 : StronglyMeasurable[ℱ k] (X k) :=
        (hx_sm k hkT.le).mono (ℱ.mono (Nat.sub_le k 1))
      let i : Fin (T + 1) := ⟨k + 1, Nat.succ_lt_succ hkT⟩
      let U : (Fin (T + 1) → Ξ × Ξ × ℝ) → (Fin (T + 1) → Ξ × Ξ × ℝ) :=
        fun ω ↦ Function.update ω i s₀
      have hU_prefix : ∀ ω, clipNsgdPathPrefix Ξ T k (U ω) = clipNsgdPathPrefix Ξ T k ω :=
        fun ω ↦ funext fun m ↦ by
          simp only [clipNsgdPathPrefix_def, U]
          have hne : m.1 ≠ i := fun h ↦ by
            have hm := m.2
            have hv := congrArg Fin.val h
            dsimp [i] at hv
            omega
          exact Function.update_of_ne hne s₀ ω
      have hU_m : @Measurable (Fin (T + 1) → Ξ × Ξ × ℝ) (Fin (T + 1) → Ξ × Ξ × ℝ)
          (ℱ k) (ℱ k) U := by
        rw [clipNsgdPathFiltration_apply]
        refine Measurable.of_comap_le ?_
        rw [MeasurableSpace.comap_comp, show clipNsgdPathPrefix Ξ T k ∘ U =
          clipNsgdPathPrefix Ξ T k from funext hU_prefix]
      have hU_const : ∀ y s s',
          U ((clipNsgdPathSplit T i).symm (y, s)) =
            U ((clipNsgdPathSplit T i).symm (y, s')) := fun y s s' ↦ by
        funext j
        by_cases hj : j = i
        · subst hj; simp [U]
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
          simp only [U, Function.update_of_ne hj, clipNsgdPathSplit_symm_apply,
            Fin.insertNth_apply_succAbove]
      have hf_U : ∀ {f : (Fin (T + 1) → Ξ × Ξ × ℝ) → E}, StronglyMeasurable[ℱ k] f →
          ∀ ω, f (U ω) = f ω := fun {f} hf ω ↦ by
        have hfn : ∀ n, hf.approx n (U ω) = hf.approx n ω := fun n ↦ by
          have hpre := @SimpleFunc.measurableSet_preimage _ _ (ℱ k) (hf.approx n)
            {hf.approx n ω}
          have hpre' := Eq.mp (congrArg (fun m ↦
            @MeasurableSet _ m (⇑(hf.approx n) ⁻¹' {(hf.approx n) ω}))
            (clipNsgdPathFiltration_apply Ξ T k)) hpre
          obtain ⟨B, -, hB⟩ := hpre'
          have h2 : ω ∈ clipNsgdPathPrefix Ξ T k ⁻¹' B := hB ▸ Set.mem_singleton _
          have h1 : U ω ∈ clipNsgdPathPrefix Ξ T k ⁻¹' B := by
            change clipNsgdPathPrefix Ξ T k (U ω) ∈ B; rw [hU_prefix]; exact h2
          rw [hB] at h1; exact Set.mem_singleton_iff.mp h1
        exact tendsto_nhds_unique (hf.tendsto_approx (U ω))
          (by simp_rw [hfn]; exact hf.tendsto_approx ω)
      let φ : (Fin (T + 1) → Ξ × Ξ × ℝ) → (Ξ × Ξ × ℝ) → E := fun u s ↦
        (1 - α) ^ (t - k) •
          (clipVec lamH (hessF (s.2.2 • X (k + 1) u + (1 - s.2.2) • X k u) s.2.1
              (X (k + 1) u - X k u)) -
            clipHessMean hessF μ_ξ lamH (X (k + 1) u, X k u))
      have hφ_sm : StronglyMeasurable[(ℱ k).prod inferInstance] (Function.uncurry φ) :=
        stronglyMeasurable_clipHessStepPhi_comp hessF μ_ξ hhess_sm α lamH t k hx1 hx0
      have hφ_pt : ∀ u s, ‖φ u s‖ ≤ 2 * lamH := fun u s ↦ by
        dsimp only [φ]
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα₁) _)]
        have hu_sm := stronglyMeasurable_hessInterpVec_fixed hessF hhess_sm (X (k + 1) u, X k u)
        rw [clipHessMean_def]
        exact (mul_le_mul (hpow_le _)
          (norm_clipVec_sub_expectation_le
            (μ := μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1))
            hu_sm.aestronglyMeasurable hlamH s.2)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hW_eq : W k = fun ω ↦ φ (U ω) (ω i) := funext fun ω ↦ by
        simp only [W, clipNsgdHessWeighted, clipNsgdHessUnbiased, hkt, hkT, ↓reduceIte]
        dsimp only [φ]
        rw [hf_U hx1 ω, hf_U hx0 ω]
        simp only [X, lamH, nsgdPathQ_def, nsgdPathXiHat_def,
          dite_eq_left (Nat.succ_lt_succ hkT), i]
      have hres := @clipNsgdStepCondExp_ae_eq Ξ (Fin (T + 1) → Ξ × Ξ × ℝ) E _ (ℱ k) _ _ _ μ_ξ _
        T k hkT U hU_m hU_const φ hφ_sm ⟨2 * lamH, hφ_pt⟩
      have hzero_int : ∀ u, ∫ s, φ u s ∂(nsgdStepMeasure μ_ξ) = 0 := fun u ↦ by
        dsimp only [φ]
        let ν := μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1)
        let u_pair : E × E := (X (k + 1) u, X k u)
        rw [integral_smul, nsgdStepMeasure_def,
          integral_fun_snd (f := fun r : Ξ × ℝ ↦
            clipVec lamH (hessF (r.2 • u_pair.1 + (1 - r.2) • u_pair.2) r.1
                (u_pair.1 - u_pair.2)) -
              clipHessMean hessF μ_ξ lamH u_pair),
          probReal_univ, one_smul]
        have hu_sm := stronglyMeasurable_hessInterpVec_fixed hessF hhess_sm u_pair
        have hint_clip : Integrable (fun r : Ξ × ℝ ↦
            clipVec lamH (hessF (r.2 • u_pair.1 + (1 - r.2) • u_pair.2) r.1
              (u_pair.1 - u_pair.2))) ν :=
          Integrable.of_bound (stronglyMeasurable_clipVec_comp hu_sm lamH).aestronglyMeasurable
            lamH (ae_of_all _ fun r ↦ by
              rw [clipVec_apply]; exact InformationTheory.norm_ballClip_le hlamH _)
        rw [integral_sub hint_clip (integrable_const _), integral_const, probReal_univ, one_smul,
          ← clipHessMean_def, sub_self, smul_zero]
      have hce0 : μ[W k | ℱ k] =ᵐ[μ] 0 := by
        rw [hW_eq]; filter_upwards [hres.2.2.2] with ω hω; rw [hω, hzero_int]; rfl
      let ψ : (Fin (T + 1) → Ξ × Ξ × ℝ) → (Ξ × Ξ × ℝ) → ℝ := fun u s ↦ ‖φ u s‖ ^ 2
      have hψ_sm : StronglyMeasurable[(ℱ k).prod inferInstance] (Function.uncurry ψ) :=
        hφ_sm.norm.pow 2
      have hres2 := @clipNsgdStepCondExp_ae_eq Ξ (Fin (T + 1) → Ξ × Ξ × ℝ) ℝ _ (ℱ k) _ _ _ μ_ξ _
        T k hkT U hU_m hU_const ψ hψ_sm
        ⟨4 * lamH ^ 2, fun u s ↦ by
          dsimp only [ψ]; rw [Real.norm_of_nonneg (sq_nonneg _)]
          have := hφ_pt u s; nlinarith [norm_nonneg (φ u s)]⟩
      have hsq_eq : (fun ω ↦ ‖W k ω‖ ^ 2) = fun ω ↦ ψ (U ω) (ω i) :=
        funext fun ω ↦ by dsimp only [ψ]; rw [hW_eq]
      have hce_sq : μ[fun ω ↦ ‖W k ω‖ ^ 2 | ℱ k] =ᵐ[μ] V k := by
        rw [hsq_eq]
        filter_upwards [hres2.2.2.2] with ω hω
        rw [hω]
        let u : E × E := (X (k + 1) ω, X k ω)
        change ∫ s, ‖(1 - α) ^ (t - k) •
            (clipVec lamH (hessF (s.2.2 • X (k + 1) (U ω) + (1 - s.2.2) • X k (U ω)) s.2.1
                (X (k + 1) (U ω) - X k (U ω))) -
              clipHessMean hessF μ_ξ lamH (X (k + 1) (U ω), X k (U ω)))‖ ^ 2
              ∂(nsgdStepMeasure μ_ξ) =
          if k < t then (1 - α) ^ (2 * (t - k)) * clipHessCondVar hessF μ_ξ lamH u else 0
        rw [hf_U hx1 ω, hf_U hx0 ω]
        simp only [hkt, ↓reduceIte]
        simp_rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα₁) _), mul_pow,
          ← pow_mul, mul_comm (t - k) 2]
        rw [integral_const_mul, nsgdStepMeasure_def,
          integral_fun_snd (f := fun r : Ξ × ℝ ↦
            ‖clipVec lamH (hessF (r.2 • u.1 + (1 - r.2) • u.2) r.1 (u.1 - u.2)) -
              clipHessMean hessF μ_ξ lamH u‖ ^ 2),
          probReal_univ, one_smul, ← clipHessCondVar_def]
      exact ⟨hW_eq ▸ hres.1, hW_eq ▸ hres.2.1, hce0, hce_sq⟩
    · have hW0 : W k = 0 := funext fun ω ↦ by
        simp only [W, clipNsgdHessWeighted, hkt, ↓reduceIte, Pi.zero_apply]
      have hV0 : V k = 0 := funext fun ω ↦ by
        simp only [V, clipNsgdHessVarEnv, hkt, ↓reduceIte, Pi.zero_apply]
      refine ⟨hW0 ▸ stronglyMeasurable_zero, hW0 ▸ integrable_zero _ E μ,
        by rw [hW0, condExp_zero], ?_⟩
      have hsq0 : (fun ω ↦ ‖W k ω‖ ^ 2) = 0 := funext fun ω ↦ by rw [hW0]; simp
      rw [hsq0, hV0, condExp_zero]
  exact ⟨isMartingaleDifference_iff.mpr
      ⟨fun k ↦ (hstep_vec k).1, fun k ↦ (hstep_vec k).2.1, fun k ↦ (hstep_vec k).2.2.1⟩,
    hW_bdd, hV_sm, hV_nn, hV_bdd, fun k ↦ (hstep_vec k).2.2.2⟩

/-- Measurability and unconditional high-probability lower bound `1 - δ'' ≤ μ.real E₅`
for `clipNsgdHessEvent1` (`main.tex:1730`). -/
theorem clipNsgdHessEvent1_prob_ge {gradF : E → Ξ → E} {hessF : E → Ξ → E →L[ℝ] E}
    {μ_ξ : Measure Ξ} [IsProbabilityMeasure μ_ξ]
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) {γ α : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (lamG : ℝ) {lamBarH p L σ_h δ'' : ℝ} (hlamBarH : 0 < lamBarH) (hL : 0 ≤ L) (hσh : 0 < σ_h)
    (hδ₀ : 0 < δ'') (hδ₁ : δ'' ≤ 1 / 2) {T t : ℕ} (ht : t ≤ T) :
    MeasurableSet (clipNsgdHessEvent1 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ'' T t) ∧
      1 - δ'' ≤ (nsgdPathMeasure μ_ξ T).real
        (clipNsgdHessEvent1 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ'' T t) := by
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  have ⟨hmdW, hW_bdd, hV_sm, hV_nn, _, hV_ce⟩ :=
    clipNsgdHessWeighted_properties (lamG := lamG) μ_ξ hgrad_sm hhess_sm x₀ hγ.le hα₀.le hα₁
      hlamBarH.le ht
  have hlamH : 0 < γ * lamBarH := mul_pos hγ hlamBarH
  have hLσ : 0 < 6 * L ^ p + 3 * σ_h ^ p := by
    have : 0 ≤ 6 * L ^ p := mul_nonneg (by norm_num) (Real.rpow_nonneg hL _)
    have : 0 < 3 * σ_h ^ p := mul_pos (by norm_num) (Real.rpow_pos_of_pos hσh _)
    linarith
  have hG₃ : 0 < 18 * (γ * lamBarH) ^ (2 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / α :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hlamH _)) hLσ)
      (Real.rpow_pos_of_pos hγ _)) hα₀
  exact bernstein_cutkosky_event_prob_ge hmdW (by positivity : 0 < 2 * (γ * lamBarH)) hG₃
    hδ₀ hδ₁ hW_bdd hV_sm hV_nn hV_ce t

/-- Measurability and unconditional high-probability lower bound `1 - δ'' ≤ μ.real E₆`
for `clipNsgdHessEvent2` (`main.tex:1742`). -/
theorem clipNsgdHessEvent2_prob_ge {gradF : E → Ξ → E} {hessF : E → Ξ → E →L[ℝ] E}
    {μ_ξ : Measure Ξ} [IsProbabilityMeasure μ_ξ]
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) {γ α : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (lamG : ℝ) {lamBarH p L σ_h δ'' : ℝ} (hlamBarH : 0 < lamBarH) (hL : 0 ≤ L) (hσh : 0 < σ_h)
    (hδ₀ : 0 < δ'') (hδ₁ : δ'' ≤ 1 / 2) {T t : ℕ} (ht : t ≤ T) :
    MeasurableSet (clipNsgdHessEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ'' T t) ∧
      1 - δ'' ≤ (nsgdPathMeasure μ_ξ T).real
        (clipNsgdHessEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ'' T t) := by
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  have ⟨hmdW, hW_bdd, hV_sm, hV_nn, hV_bdd, hV_ce⟩ :=
    clipNsgdHessWeighted_properties (lamG := lamG) μ_ξ hgrad_sm hhess_sm x₀ hγ.le hα₀.le hα₁
      hlamBarH.le ht
  have hlamH : 0 < γ * lamBarH := mul_pos hγ hlamBarH
  have hLσ : 0 < 6 * L ^ p + 3 * σ_h ^ p := by
    have : 0 ≤ 6 * L ^ p := mul_nonneg (by norm_num) (Real.rpow_nonneg hL _)
    have : 0 < 3 * σ_h ^ p := mul_pos (by norm_num) (Real.rpow_pos_of_pos hσh _)
    linarith
  have hG₄ : 0 < 16 * 18 * (γ * lamBarH) ^ (4 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / α :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hlamH _)) hLσ)
      (Real.rpow_pos_of_pos hγ _)) hα₀
  have hres := bernstein_sq_diff_event_prob_ge hmdW (by positivity : 0 < 2 * (γ * lamBarH)) hG₄
    hδ₀ hδ₁ hW_bdd hV_sm hV_nn (fun k ω ↦ (hV_bdd k ω).trans_eq (by ring)) hV_ce t
  have hc4 : 2 * (2 * (γ * lamBarH)) ^ 2 = 8 * (γ * lamBarH) ^ 2 := by ring
  have h4c : 4 * (2 * (γ * lamBarH)) ^ 2 = 16 * (γ * lamBarH) ^ 2 := by ring
  have heq : clipNsgdHessEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ'' T t =
      {ω | |∑ k ∈ Finset.range t,
          (‖clipNsgdHessWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ ^ 2 -
            clipNsgdHessVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω)| ≤
          ((2 * (2 * (γ * lamBarH)) ^ 2) / 3 +
            Real.sqrt ((2 * (2 * (γ * lamBarH)) ^ 2) ^ 2 / 9 +
              2 * (16 * 18 * (γ * lamBarH) ^ (4 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / α))) *
            Real.log (2 / δ'') ∨
        (16 * 18 * (γ * lamBarH) ^ (4 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / α) *
            Real.log (2 / δ'') <
          ∑ k ∈ Finset.range t, 4 * (2 * (γ * lamBarH)) ^ 2 *
            clipNsgdHessVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω} := by
    ext ω
    simp only [clipNsgdHessEvent2, clipNsgdHessSqDiff, hc4, h4c]
  exact heq ▸ hres

private lemma hess_const_fiftyNine :
    4 / 3 + 6 * Real.sqrt 6 + 24 + Real.sqrt (32 / 3 + 48 * Real.sqrt 6 + 216) ≤ 59 := by
  have hsqrt6 : Real.sqrt 6 ≤ 49 / 20 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrad : 32 / 3 + 48 * Real.sqrt 6 + 216 ≤ (93 / 5 : ℝ) ^ 2 := by linarith
  have hsqrt_big : Real.sqrt (32 / 3 + 48 * Real.sqrt 6 + 216) ≤ 93 / 5 :=
    (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by norm_num))
  linarith

private lemma hessInterp_moments_for_clipping {F : E → ℝ} {L p σ_h : ℝ}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hL : HasLipschitzGradObj L F) (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    {u₁ u₀ : E} {γ : ℝ} (hdist : ‖u₁ - u₀‖ ≤ γ) :
    let ν := μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1)
    let X := fun r : Ξ × ℝ ↦ hessF (r.2 • u₁ + (1 - r.2) • u₀) r.1 (u₁ - u₀)
    Integrable X ν ∧
      (∫ r, X r ∂ν = gradient F u₁ - gradient F u₀) ∧
      Integrable (fun r ↦ ‖X r - (gradient F u₁ - gradient F u₀)‖ ^ p) ν ∧
      ∫ r, ‖X r - (gradient F u₁ - gradient F u₀)‖ ^ p ∂ν ≤
        (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p := by
  intro ν X
  have ⟨hp₁, _, _, hprob, _, _, _⟩ := hH
  have hint_err := integrable_nsgdHessInterpError hL hH hhess_sm u₁ u₀
  have hzero_err := integral_nsgdHessInterpError_eq_zero hL hH hhess_sm u₁ u₀
  have hint_pow := integrable_norm_nsgdHessInterpError_rpow hL hH hhess_sm u₁ u₀
  have hle_pow := integral_norm_nsgdHessInterpError_rpow_le hL hH hhess_sm u₁ u₀
  have hX_eq : X = fun r : Ξ × ℝ ↦
      nsgdHessInterpError F hessF u₁ u₀ r.2 r.1 + (gradient F u₁ - gradient F u₀) :=
    funext fun r ↦ by simp only [X, nsgdHessInterpError_def, sub_add_cancel]
  have hint_X : Integrable X ν := by
    rw [hX_eq]; exact hint_err.add (integrable_const _)
  have hint_eq : ∫ r, X r ∂ν = gradient F u₁ - gradient F u₀ := by
    rw [hX_eq, integral_add hint_err (integrable_const _), hzero_err, zero_add,
      integral_const, probReal_univ, one_smul]
  have hgp : ‖u₁ - u₀‖ ^ p ≤ γ ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) hdist (by linarith)
  have hLσ : 0 ≤ 6 * L ^ p + 3 * σ_h ^ p := by
    have : 0 ≤ L := hL.nonneg
    have : 0 ≤ σ_h := hH.2.2.1.le
    positivity
  have hint_pow' : Integrable (fun r ↦ ‖X r - (gradient F u₁ - gradient F u₀)‖ ^ p) ν := by
    simpa only [X, nsgdHessInterpError_def] using hint_pow
  have hle_pow' : ∫ r, ‖X r - (gradient F u₁ - gradient F u₀)‖ ^ p ∂ν ≤
      (6 * L ^ p + 3 * σ_h ^ p) * ‖u₁ - u₀‖ ^ p := by
    simpa only [X, nsgdHessInterpError_def] using hle_pow
  exact ⟨hint_X, hint_eq, hint_pow', hle_pow'.trans (mul_le_mul_of_nonneg_left hgp hLσ)⟩

/-- Pointwise deterministic implication on `clipNsgdHessEvent1 ∩ clipNsgdHessEvent2` under the
clipping-level bounds `2 * γ * L ≤ γ * lamBarH` and `γ * (L + σ_h) / α ^ (1 / p) ≤ γ * lamBarH`
(`main.tex:1653-1761`). -/
theorem clipNsgdHess_sum_norm_le_on_events {F : E → ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ} {L p σ_h : ℝ}
    (hL : HasLipschitzGradObj L F) (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) {γ α lamG lamBarH δ'' : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hlamH_L : 2 * γ * L ≤ γ * lamBarH)
    (hlamH_lb : γ * (L + σ_h) / α ^ (1 / p) ≤ γ * lamBarH)
    (hδ₀ : 0 < δ'') (hδ₁ : δ'' ≤ 1 / 2) {T t : ℕ} (ht : t ≤ T)
    {ω : Fin (T + 1) → Ξ × Ξ × ℝ}
    (hE1 : ω ∈ clipNsgdHessEvent1 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ'' T t)
    (hE2 : ω ∈ clipNsgdHessEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ'' T t) :
    let ω_err := clipNsgdHessHessErr F gradF hessF x₀ γ α lamG lamBarH
      (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω) (fun m ↦ nsgdPathXiHat T m ω)
    ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) • ω_err j‖ ≤
      59 * (γ * lamBarH) * Real.log (2 / δ'') := by
  intro ω_err
  have ⟨hp₁, hp₂, hσh, hprob, _, _, _⟩ := hH
  have := hprob
  have hL_nn : 0 ≤ L := hL.nonneg
  let x := clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
    (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω) (fun m ↦ nsgdPathXiHat T m ω)
  let lamH := γ * lamBarH
  have hαp_pos : 0 < α ^ (1 / p) := Real.rpow_pos_of_pos hα₀ _
  have hLσ_pos : 0 < L + σ_h := add_pos_of_nonneg_of_pos hL_nn hσh
  have hlamH : 0 < lamH := lt_of_lt_of_le (div_pos (mul_pos hγ hLσ_pos) hαp_pos) hlamH_lb
  have hLσp_pos : 0 < 6 * L ^ p + 3 * σ_h ^ p := by
    have : 0 ≤ 6 * L ^ p := mul_nonneg (by norm_num) (Real.rpow_nonneg hL_nn _)
    have : 0 < 3 * σ_h ^ p := mul_pos (by norm_num) (Real.rpow_pos_of_pos hσh _)
    linarith
  set c₃ := 2 * lamH
  set G₃ := 18 * lamH ^ (2 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / α
  set c₄ := 8 * lamH ^ 2
  set G₄ := 16 * 18 * lamH ^ (4 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / α
  set logD := Real.log (2 / δ'')
  set b₃ := (c₃ / 3 + Real.sqrt (c₃ ^ 2 / 9 + 2 * G₃)) * logD
  set b₄ := (c₄ / 3 + Real.sqrt (c₄ ^ 2 / 9 + 2 * G₄)) * logD
  have hc₃ : 0 < c₃ := by positivity
  have hG₃ : 0 < G₃ := div_pos (mul_pos (mul_pos (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos hlamH _)) hLσp_pos) (Real.rpow_pos_of_pos hγ _)) hα₀
  have hc₄ : 0 < c₄ := by positivity
  have hG₄ : 0 < G₄ := div_pos (mul_pos (mul_pos (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos hlamH _)) hLσp_pos) (Real.rpow_pos_of_pos hγ _)) hα₀
  have ⟨hlogD, _, _, hb₃_le⟩ := bernstein_threshold_tail_eq hc₃ hG₃ hδ₀ hδ₁
  have ⟨_, _, _, hb₄_le⟩ := bernstein_threshold_tail_eq hc₄ hG₄ hδ₀ hδ₁
  have hlogD_nn : 0 ≤ logD := zero_le_one.trans hlogD.le
  have hu_base : (L + σ_h) ^ p * γ ^ p / (α * lamH ^ p) ≤ 1 := by
    have hpow := Real.rpow_le_rpow (div_pos (mul_pos hγ hLσ_pos) hαp_pos).le hlamH_lb
      (by linarith : 0 ≤ p)
    rw [Real.div_rpow (mul_pos hγ hLσ_pos).le hαp_pos.le,
      Real.mul_rpow hγ.le hLσ_pos.le, ← Real.rpow_mul hα₀.le,
      one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one, div_le_iff₀ hα₀] at hpow
    rw [div_le_one (mul_pos hα₀ (Real.rpow_pos_of_pos hlamH p))]
    linarith
  have hLp_add : L ^ p + σ_h ^ p ≤ (L + σ_h) ^ p := by
    have h1 := Real.rpow_add_rpow_le_add hL_nn hσh.le hp₁.le
    have hpow := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ p)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : p ≠ 0),
      Real.rpow_one] at hpow
  let u : ℝ := (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / (α * lamH ^ p)
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg hLσp_pos.le (Real.rpow_nonneg hγ.le _))
    (mul_nonneg hα₀.le (Real.rpow_pos_of_pos hlamH p).le)
  have hu_le6 : u ≤ 6 := by
    have h6 : 6 * L ^ p + 3 * σ_h ^ p ≤ 6 * (L + σ_h) ^ p := by
      have : 0 ≤ σ_h ^ p := Real.rpow_nonneg hσh.le p
      linarith
    calc u = (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / (α * lamH ^ p) := rfl
      _ ≤ (6 * (L + σ_h) ^ p) * γ ^ p / (α * lamH ^ p) := by gcongr
      _ = 6 * ((L + σ_h) ^ p * γ ^ p / (α * lamH ^ p)) := by ring
      _ ≤ 6 * 1 := mul_le_mul_of_nonneg_left hu_base (by norm_num)
      _ = 6 := mul_one 6
  have hG₃_eq : G₃ = 18 * lamH ^ 2 * u := by
    simp only [G₃, u]
    rw [Real.rpow_sub hlamH, Real.rpow_two]
    field_simp [hα₀.ne', (Real.rpow_pos_of_pos hlamH p).ne']
  have hG₄_eq : G₄ = 16 * 18 * lamH ^ 4 * u := by
    simp only [G₄, u]
    rw [Real.rpow_sub hlamH, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hα₀.ne', (Real.rpow_pos_of_pos hlamH p).ne']
  have hG₃_le : G₃ ≤ 108 * lamH ^ 2 := by
    rw [hG₃_eq]
    calc 18 * lamH ^ 2 * u ≤ 18 * lamH ^ 2 * 6 := mul_le_mul_of_nonneg_left hu_le6 (by positivity)
      _ = 108 * lamH ^ 2 := by ring
  have hG₄_le : G₄ ≤ 1728 * lamH ^ 4 := by
    rw [hG₄_eq]
    calc 16 * 18 * lamH ^ 4 * u ≤ 16 * 18 * lamH ^ 4 * 6 :=
          mul_le_mul_of_nonneg_left hu_le6 (by positivity)
      _ = 1728 * lamH ^ 4 := by ring
  have hgeom : ∑ k ∈ Finset.range t, (1 - α) ^ (t - k) ≤ 1 / α := by
    have hpt : ∀ k ∈ Finset.range t, (1 - α) ^ (t - k) ≤ (1 - α) ^ (t - 1 - k) := fun k hk ↦ by
      have hkt : k < t := Finset.mem_range.mp hk
      rw [show t - k = (t - 1 - k) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hα₁) _) (by linarith)
    calc ∑ k ∈ Finset.range t, (1 - α) ^ (t - k)
        ≤ ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) := Finset.sum_le_sum hpt
      _ = ∑ k ∈ Finset.range t, (1 - α) ^ k :=
          Finset.sum_range_reflect (fun k ↦ (1 - α) ^ k) t
      _ ≤ 1 / α := (le_div_iff₀ hα₀).mpr (finset_sum_one_sub_mul_le hα₁ t)
  let σ_eff : ℝ := ((6 * L ^ p + 3 * σ_h ^ p) * γ ^ p) ^ (1 / p)
  have hσ_eff_nn : 0 ≤ σ_eff :=
    Real.rpow_nonneg (mul_nonneg hLσp_pos.le (Real.rpow_nonneg hγ.le _)) _
  have hσ_eff_pow : σ_eff ^ p = (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p := by
    dsimp only [σ_eff]
    rw [← Real.rpow_mul (mul_nonneg hLσp_pos.le (Real.rpow_nonneg hγ.le _)),
      one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
  have hgrad_diff_bd : ∀ k : ℕ, ‖gradient F (x (k + 1)) - gradient F (x k)‖ ≤ lamH / 2 :=
    fun k ↦ by
      have h1 : ‖gradient F (x (k + 1)) - gradient F (x k)‖ ≤ L * ‖x (k + 1) - x k‖ :=
        hL.lipschitz _ _
      have h2 : ‖x (k + 1) - x k‖ ≤ γ :=
        norm_clipNsgdHessIterates_sub_le gradF hessF x₀ hγ.le α lamG lamBarH _ _ _ k
      have h3 : L * ‖x (k + 1) - x k‖ ≤ L * γ := mul_le_mul_of_nonneg_left h2 hL_nn
      linarith [show lamH = γ * lamBarH from rfl]
  have hsumV_le : ∑ k ∈ Finset.range t,
      clipNsgdHessVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω ≤ G₃ := by
    have hpt : ∀ k ∈ Finset.range t,
        clipNsgdHessVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω ≤
          (1 - α) ^ (t - k) * (18 * lamH ^ (2 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p) :=
      fun k hk ↦ by
        have hkt : k < t := Finset.mem_range.mp hk
        simp only [clipNsgdHessVarEnv, hkt, ↓reduceIte]
        have hpow_le : (1 - α) ^ (2 * (t - k)) ≤ (1 - α) ^ (t - k) := by
          rw [two_mul, pow_add]
          exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hα₁) _)
            (pow_le_one₀ (sub_nonneg.mpr hα₁) (by linarith))
        have hm := hessInterp_moments_for_clipping hL hH hhess_sm
          (norm_clipNsgdHessIterates_sub_le gradF hessF x₀ hγ.le α lamG lamBarH
            (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
            (fun m ↦ nsgdPathXiHat T m ω) k)
        have hvar_bd : clipHessCondVar hessF μ_ξ lamH (x (k + 1), x k) ≤
            18 * lamH ^ (2 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p := by
          rw [clipHessCondVar_def]
          have h1 := integral_norm_clipVec_sub_expectation_sq_le
            hm.1.aestronglyMeasurable hlamH.le (by linarith) hp₂ (hgrad_diff_bd k)
            hm.2.2.1 (hm.2.2.2.trans_eq hσ_eff_pow.symm)
          rw [hσ_eff_pow] at h1
          exact h1.trans_eq (by ring)
        exact mul_le_mul hpow_le hvar_bd (clipHessCondVar_nonneg hessF μ_ξ lamH _)
          (pow_nonneg (sub_nonneg.mpr hα₁) _)
    calc ∑ k ∈ Finset.range t, clipNsgdHessVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω
        ≤ ∑ k ∈ Finset.range t,
            (1 - α) ^ (t - k) * (18 * lamH ^ (2 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p) :=
          Finset.sum_le_sum hpt
      _ = (∑ k ∈ Finset.range t, (1 - α) ^ (t - k)) *
            (18 * lamH ^ (2 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / α) * (18 * lamH ^ (2 - p) * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p) := by gcongr
      _ = G₃ := by simp only [G₃]; ring
  have h1_bd : |∑ k ∈ Finset.range t,
      clipNsgdHessCutkosky gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω| ≤ b₃ := by
    rcases hE1 with h | h
    · exact h
    · exact absurd h (not_lt.mpr (hsumV_le.trans (le_mul_of_one_le_right hG₃.le hlogD.le)))
  have h2_bd : |∑ k ∈ Finset.range t,
      clipNsgdHessSqDiff gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω| ≤ b₄ := by
    rcases hE2 with h | h
    · exact h
    · have hsumV2 : ∑ k ∈ Finset.range t,
          16 * lamH ^ 2 * clipNsgdHessVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω ≤ G₄ := by
        rw [← Finset.mul_sum]
        have hG₄_eq' : 16 * lamH ^ 2 * G₃ = G₄ := by
          simp only [G₃, G₄]
          rw [show (4 : ℝ) - p = 2 + (2 - p) by ring, Real.rpow_add hlamH, Real.rpow_two]; ring
        rw [← hG₄_eq']; exact mul_le_mul_of_nonneg_left hsumV_le (by positivity)
      exact absurd h (not_lt.mpr (hsumV2.trans (le_mul_of_one_le_right hG₄.le hlogD.le)))
  let ω_b : ℕ → E := fun j ↦
    clipHessMean hessF μ_ξ lamH (x j, x (j - 1)) - (gradient F (x j) - gradient F (x (j - 1)))
  have hsum_split : ∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) • ω_err j =
      (∑ k ∈ Finset.range t,
        clipNsgdHessWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω) +
        ∑ k ∈ Finset.range t, (1 - α) ^ (t - k) • ω_b (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nbij (fun j ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by simp⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : j - 1 < t := by omega
      have hjT : j - 1 < T := by omega
      have hsucc : j - 1 + 1 = j := by omega
      simp only [clipNsgdHessWeighted, clipNsgdHessUnbiased, hj1, hjT, ↓reduceIte, hsucc,
        show t - (j - 1) = t - j + 1 by omega, ← smul_add]
      congr 1; simp only [ω_err, ω_b, clipNsgdHessHessErr_def, x, lamH]; abel
  have hcut := cutkosky_signed_sum_bound_two_mul
    (fun k ↦ clipNsgdHessWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω) t
  have hsq_decomp : ∑ k ∈ Finset.range t,
      ‖clipNsgdHessWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ ^ 2 =
      (∑ k ∈ Finset.range t, clipNsgdHessSqDiff gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω) +
        ∑ k ∈ Finset.range t, clipNsgdHessVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [clipNsgdHessSqDiff]; ring
  have hbias_le : ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - k) • ω_b (k + 1)‖ ≤ 24 * lamH * logD := by
    have h2p : (2 : ℝ) ^ p ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp₂).trans_eq (by norm_num)
    have hpt : ∀ k ∈ Finset.range t, ‖(1 - α) ^ (t - k) • ω_b (k + 1)‖ ≤
        (1 - α) ^ (t - k) * (4 * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / lamH ^ (p - 1)) :=
      fun k _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα₁) _)]
        have hm := hessInterp_moments_for_clipping hL hH hhess_sm
          (norm_clipNsgdHessIterates_sub_le gradF hessF x₀ hγ.le α lamG lamBarH
            (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
            (fun m ↦ nsgdPathXiHat T m ω) k)
        have hb_pt : ‖ω_b (k + 1)‖ ≤
            2 ^ p * ((6 * L ^ p + 3 * σ_h ^ p) * γ ^ p) / lamH ^ (p - 1) := by
          dsimp only [ω_b]
          rw [Nat.add_sub_cancel, clipHessMean_def]
          have h1 := norm_integral_clipVec_sub_le hm.1 hm.2.1 hlamH hp₁.le (hgrad_diff_bd k)
            hm.2.2.1 (hm.2.2.2.trans_eq hσ_eff_pow.symm)
          rwa [hσ_eff_pow] at h1
        have hb_pt' : ‖ω_b (k + 1)‖ ≤
            4 * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / lamH ^ (p - 1) :=
          hb_pt.trans (by
            have hnum : 2 ^ p * ((6 * L ^ p + 3 * σ_h ^ p) * γ ^ p) ≤
                4 * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right h2p
                (mul_nonneg hLσp_pos.le (Real.rpow_nonneg hγ.le _))
            exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hlamH.le _))
        exact mul_le_mul_of_nonneg_left hb_pt' (pow_nonneg (sub_nonneg.mpr hα₁) _)
    have h24 : (1 / α) * (4 * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / lamH ^ (p - 1)) ≤ 24 * lamH := by
      have heq : (1 / α) * (4 * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / lamH ^ (p - 1)) =
          4 * lamH * u := by
        dsimp only [u]; rw [Real.rpow_sub hlamH, Real.rpow_one]
        field_simp [hα₀.ne', hlamH.ne', (Real.rpow_pos_of_pos hlamH p).ne']
      rw [heq]; linarith [mul_le_mul_of_nonneg_left hu_le6 (by positivity : 0 ≤ 4 * lamH)]
    calc ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - k) • ω_b (k + 1)‖
        ≤ ∑ k ∈ Finset.range t, ‖(1 - α) ^ (t - k) • ω_b (k + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range t,
            (1 - α) ^ (t - k) * (4 * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / lamH ^ (p - 1)) :=
          Finset.sum_le_sum hpt
      _ = (∑ k ∈ Finset.range t, (1 - α) ^ (t - k)) *
            (4 * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / lamH ^ (p - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / α) * (4 * (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p / lamH ^ (p - 1)) := by gcongr
      _ ≤ 24 * lamH := h24
      _ ≤ 24 * lamH * logD := le_mul_of_one_le_right (by positivity) hlogD.le
  have hb₃_num : b₃ ≤ (4 / 3 + 6 * Real.sqrt 6) * lamH * logD := by
    have hsqrt : Real.sqrt (2 * G₃) ≤ 6 * Real.sqrt 6 * lamH := by
      have h1 : 2 * G₃ ≤ (6 * Real.sqrt 6 * lamH) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        linarith
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : 2 / 3 * c₃ + Real.sqrt (2 * G₃) ≤ (4 / 3 + 6 * Real.sqrt 6) * lamH := by
      dsimp only [c₃]; linarith
    exact hb₃_le.trans (mul_le_mul_of_nonneg_right h1 hlogD_nn)
  have hb₄_num : b₄ ≤ (16 / 3 + 24 * Real.sqrt 6) * lamH ^ 2 * logD := by
    have hsqrt : Real.sqrt (2 * G₄) ≤ 24 * Real.sqrt 6 * lamH ^ 2 := by
      have h1 : 2 * G₄ ≤ (24 * Real.sqrt 6 * lamH ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        linarith
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : 2 / 3 * c₄ + Real.sqrt (2 * G₄) ≤ (16 / 3 + 24 * Real.sqrt 6) * lamH ^ 2 := by
      dsimp only [c₄]; linarith
    exact hb₄_le.trans (mul_le_mul_of_nonneg_right h1 hlogD_nn)
  have hsqrt_num : Real.sqrt (2 * ∑ k ∈ Finset.range t,
      ‖clipNsgdHessWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ ^ 2) ≤
      Real.sqrt (32 / 3 + 48 * Real.sqrt 6 + 216) * lamH * logD := by
    have hlogD_le_sq : logD ≤ logD ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hlogD_nn hlogD.le
    have h1_le_sq : (1 : ℝ) ≤ logD ^ 2 := hlogD.le.trans hlogD_le_sq
    have hC_nn : 0 ≤ 32 / 3 + 48 * Real.sqrt 6 := by positivity
    have hrad : 2 * ∑ k ∈ Finset.range t,
        ‖clipNsgdHessWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ ^ 2 ≤
        (Real.sqrt (32 / 3 + 48 * Real.sqrt 6 + 216) * lamH * logD) ^ 2 := by
      rw [hsq_decomp]
      calc 2 * ((∑ k ∈ Finset.range t,
              clipNsgdHessSqDiff gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω) +
              ∑ k ∈ Finset.range t,
                clipNsgdHessVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω)
          ≤ 2 * (b₄ + G₃) :=
            mul_le_mul_of_nonneg_left (add_le_add ((le_abs_self _).trans h2_bd) hsumV_le) two_pos.le
        _ ≤ 2 * ((16 / 3 + 24 * Real.sqrt 6) * lamH ^ 2 * logD + 108 * lamH ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hb₄_num hG₃_le) two_pos.le
        _ = (32 / 3 + 48 * Real.sqrt 6) * (lamH ^ 2 * logD) + 216 * (lamH ^ 2 * 1) := by ring
        _ ≤ (32 / 3 + 48 * Real.sqrt 6) * (lamH ^ 2 * logD ^ 2) +
              216 * (lamH ^ 2 * logD ^ 2) := by gcongr
        _ = (32 / 3 + 48 * Real.sqrt 6 + 216) * (lamH ^ 2 * logD ^ 2) := by ring
        _ = (Real.sqrt (32 / 3 + 48 * Real.sqrt 6 + 216) * lamH * logD) ^ 2 := by
            rw [mul_pow (Real.sqrt _ * lamH) logD, mul_pow (Real.sqrt _) lamH,
              Real.sq_sqrt (by positivity)]
            ring
    exact (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
  rw [hsum_split]
  calc ‖(∑ k ∈ Finset.range t,
          clipNsgdHessWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω) +
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - k) • ω_b (k + 1)‖
      ≤ ‖∑ k ∈ Finset.range t,
          clipNsgdHessWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ +
          ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - k) • ω_b (k + 1)‖ := norm_add_le _ _
    _ ≤ (|∑ k ∈ Finset.range t,
          clipNsgdHessCutkosky gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω| +
          Real.sqrt (2 * ∑ k ∈ Finset.range t,
            ‖clipNsgdHessWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ ^ 2)) +
          24 * lamH * logD := add_le_add hcut hbias_le
    _ ≤ ((4 / 3 + 6 * Real.sqrt 6) * lamH * logD +
          Real.sqrt (32 / 3 + 48 * Real.sqrt 6 + 216) * lamH * logD) + 24 * lamH * logD :=
        add_le_add (add_le_add (h1_bd.trans hb₃_num) hsqrt_num) le_rfl
    _ = (4 / 3 + 6 * Real.sqrt 6 + 24 + Real.sqrt (32 / 3 + 48 * Real.sqrt 6 + 216)) *
          (lamH * logD) := by ring
    _ ≤ 59 * (lamH * logD) :=
        mul_le_mul_of_nonneg_right hess_const_fiftyNine (mul_nonneg hlamH.le hlogD_nn)
    _ = 59 * (γ * lamBarH) * Real.log (2 / δ'') := by ring

/-- Standalone high-probability concentration bound for the clipped Hessian momentum sum
(`main.tex:1642-1766`). -/
theorem hp_hess_momentum_concentration {F : E → ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ} {L p σ_h : ℝ}
    (hL : HasLipschitzGradObj L F) (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) {γ α lamG lamBarH δ'' : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hlamH_L : 2 * γ * L ≤ γ * lamBarH)
    (hlamH_lb : γ * (L + σ_h) / α ^ (1 / p) ≤ γ * lamBarH)
    (hδ₀ : 0 < δ'') (hδ₁ : δ'' ≤ 1 / 2) {T t : ℕ} (ht : t ≤ T) :
    1 - 2 * δ'' ≤ (nsgdPathMeasure μ_ξ T).real
      {ω | ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) •
          clipNsgdHessHessErr F gradF hessF x₀ γ α lamG lamBarH
            (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
            (fun m ↦ nsgdPathXiHat T m ω) j‖ ≤ 59 * (γ * lamBarH) * Real.log (2 / δ'')} := by
  have ⟨_, _, hσh, hprob, _, _, _⟩ := hH
  have := hprob
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  let μ := nsgdPathMeasure μ_ξ T
  have hlamH : 0 < γ * lamBarH :=
    lt_of_lt_of_le (div_pos (mul_pos hγ (add_pos_of_nonneg_of_pos hL.nonneg hσh))
      (Real.rpow_pos_of_pos hα₀ _)) hlamH_lb
  have hlamBarH : 0 < lamBarH := pos_of_mul_pos_right hlamH hγ.le
  let E₁ := clipNsgdHessEvent1 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ'' T t
  let E₂ := clipNsgdHessEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ'' T t
  have ⟨hE1_m, hE1_p⟩ := clipNsgdHessEvent1_prob_ge (μ_ξ := μ_ξ) (p := p) hgrad_sm hhess_sm x₀
    hγ hα₀ hα₁ lamG hlamBarH hL.nonneg hσh hδ₀ hδ₁ ht
  have ⟨hE2_m, hE2_p⟩ := clipNsgdHessEvent2_prob_ge (μ_ξ := μ_ξ) (p := p) hgrad_sm hhess_sm x₀
    hγ hα₀ hα₁ lamG hlamBarH hL.nonneg hσh hδ₀ hδ₁ ht
  have hinter : 1 - 2 * δ'' ≤ μ.real (E₁ ∩ E₂) := by
    have hcompl_le : μ.real (E₁ ∩ E₂)ᶜ ≤ μ.real E₁ᶜ + μ.real E₂ᶜ := by
      rw [Set.compl_inter]; exact measureReal_union_le E₁ᶜ E₂ᶜ
    rw [probReal_compl_eq_one_sub (hE1_m.inter hE2_m),
      probReal_compl_eq_one_sub hE1_m, probReal_compl_eq_one_sub hE2_m] at hcompl_le
    linarith
  have hmono : μ.real (E₁ ∩ E₂) ≤ μ.real
      {ω | ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) •
          clipNsgdHessHessErr F gradF hessF x₀ γ α lamG lamBarH
            (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
            (fun m ↦ nsgdPathXiHat T m ω) j‖ ≤ 59 * (γ * lamBarH) * Real.log (2 / δ'')} := by
    refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω ⟨h1, h2⟩ ↦ ?_)
    exact clipNsgdHess_sum_norm_le_on_events hL hH hhess_sm x₀ hγ hα₀ hα₁ hlamH_L hlamH_lb
      hδ₀ hδ₁ ht h1 h2
  exact hinter.trans hmono

end HessConcentrationProofs

end HessMomentumConcentration

end Papers.arxiv_2510_10690

end
