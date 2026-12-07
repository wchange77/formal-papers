module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2512_20108.QuantizedInference.Bounds

/-!
# Mills-Ratio Bridges, Half-Line Limits, and 1-Bit Quantizer Specialization

This module bridges the extended-real quantized score correction `quantCorrectionTerm` from
`Papers.arxiv_2512_20108.QuantizedInference.Bounds` to `ProbabilityTheory.millsRatio`, proving
half-line inverse Mills-ratio asymptotics and the 1-bit ($B = 2$) quantizer specialization from
Sections II-A2, III, and V of *Generative Spectrum Cartography: Unified Reconstruction and Active
Sensing via Diffusion Models* (`arXiv:2512.20108v2`), under standard Lean axioms.

## Main declarations

* `stdNormalPDF_div_one_sub_stdNormalCDF_eq_inv_millsRatio`, `quantCorrectionTerm_coe_top`,
  `quantCorrectionTerm_bot_coe`: exact identities connecting half-infinite score corrections to
  `(ProbabilityTheory.millsRatio _)⁻¹`.
* `tendsto_quantCorrectionTerm_atTop_inv_millsRatio`,
  `tendsto_quantCorrectionTerm_atBot_neg_inv_millsRatio`: half-line inverse Mills-ratio limits.
* `oneBitThresholds`, `strictMono_oneBitThresholds`, `quantCorrectionTerm_oneBit_bin0`,
  `quantCorrectionTerm_oneBit_bin1`: 1-bit ($B = 2$) threshold specialization.

## Source correspondence

* Section II-A2 (`IEEE_TAES_regular_template_latex.tex`, `lines 202–221`): `oneBitThresholds`,
  `strictMono_oneBitThresholds`.
* Section V (`IEEE_TAES_regular_template_latex.tex`, `lines 1310–1378`, Table II
  `\label{tab:results_quantized}` and Fig. 6 `\label{fig:active_learning_quantized}`):
  `tendsto_quantCorrectionTerm_atTop_inv_millsRatio`,
  `tendsto_quantCorrectionTerm_atBot_neg_inv_millsRatio`, `quantCorrectionTerm_oneBit_bin0`,
  `quantCorrectionTerm_oneBit_bin1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-- The probit score $\phi(a) / (1 - \Phi(a))$ equals `(ProbabilityTheory.millsRatio a)⁻¹`. -/
theorem stdNormalPDF_div_one_sub_stdNormalCDF_eq_inv_millsRatio (a : ℝ) :
    stdNormalPDF a / (1 - stdNormalCDF a) = (ProbabilityTheory.millsRatio a)⁻¹ := by
  rw [ProbabilityTheory.millsRatio_def, ProbabilityTheory.gaussianQ_eq_one_sub_cdf,
    ← stdNormalPDF_def, ← stdNormalCDF_def, inv_div]

@[simp, grind =]
theorem quantCorrectionTerm_coe_top (a : ℝ) :
    quantCorrectionTerm (a : EReal) ⊤ = (ProbabilityTheory.millsRatio a)⁻¹ := by
  rw [quantCorrectionTerm_coe_top_eq_div, stdNormalPDF_div_one_sub_stdNormalCDF_eq_inv_millsRatio]

@[simp, grind =]
theorem quantCorrectionTerm_bot_coe (b : ℝ) :
    quantCorrectionTerm ⊥ (b : EReal) = -(ProbabilityTheory.millsRatio (-b))⁻¹ := by
  rw [quantCorrectionTerm_bot_coe_eq_neg_div,
    stdNormalPDF_div_one_sub_stdNormalCDF_eq_inv_millsRatio]

/-- As $b \to +\infty$, `quantCorrectionTerm (a : EReal) (b : EReal)` converges to
`(ProbabilityTheory.millsRatio a)⁻¹`. -/
theorem tendsto_quantCorrectionTerm_atTop_inv_millsRatio (a : ℝ) :
    Filter.Tendsto (fun b : ℝ ↦ quantCorrectionTerm (a : EReal) (b : EReal)) Filter.atTop
      (nhds (ProbabilityTheory.millsRatio a)⁻¹) := by
  rw [← stdNormalPDF_div_one_sub_stdNormalCDF_eq_inv_millsRatio]
  exact tendsto_quantCorrectionTerm_atTop a

/-- As $a \to -\infty$, `quantCorrectionTerm (a : EReal) (b : EReal)` converges to
`-(ProbabilityTheory.millsRatio (-b))⁻¹`. -/
theorem tendsto_quantCorrectionTerm_atBot_neg_inv_millsRatio (b : ℝ) :
    Filter.Tendsto (fun a : ℝ ↦ quantCorrectionTerm (a : EReal) (b : EReal)) Filter.atBot
      (nhds (-(ProbabilityTheory.millsRatio (-b))⁻¹)) := by
  rw [← stdNormalPDF_div_one_sub_stdNormalCDF_eq_inv_millsRatio]
  exact tendsto_quantCorrectionTerm_atBot b

/-- Extended-real decision thresholds $[-\infty, \tau, +\infty]$ for 1-bit ($B = 2$) scalar
quantization at decision threshold $\tau \in \mathbb{R}$. -/
def oneBitThresholds (τ : ℝ) : Fin 3 → EReal := ![⊥, (τ : EReal), ⊤]

lemma oneBitThresholds_def (τ : ℝ) : oneBitThresholds τ = ![⊥, (τ : EReal), ⊤] := by rfl

theorem strictMono_oneBitThresholds (τ : ℝ) : StrictMono (oneBitThresholds τ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact EReal.bot_lt_coe τ
    | exact bot_lt_top
    | exact EReal.coe_lt_top τ

@[simp, grind =]
theorem oneBitThresholds_bot (τ : ℝ) : oneBitThresholds τ 0 = ⊥ := by rfl

@[simp, grind =]
theorem oneBitThresholds_mid (τ : ℝ) : oneBitThresholds τ 1 = (τ : EReal) := by rfl

theorem oneBitThresholds_top (τ : ℝ) : oneBitThresholds τ (Fin.last 2) = ⊤ := by rfl

theorem quantCorrectionTerm_oneBit_bin0 (τ μ_i : ℝ) {s : ℝ} (_hs : 0 < s) :
    quantCorrectionTerm
        (quantLowerBound (oneBitThresholds τ (0 : Fin 2).castSucc) μ_i s)
        (quantUpperBound (oneBitThresholds τ (0 : Fin 2).succ) μ_i s) =
      -(ProbabilityTheory.millsRatio (-((τ - μ_i) / s)))⁻¹ := by
  change quantCorrectionTerm (quantLowerBound ⊥ μ_i s) (quantUpperBound (τ : EReal) μ_i s) = _
  rw [quantLowerBound_bot, quantUpperBound_coe, quantCorrectionTerm_bot_coe]

theorem quantCorrectionTerm_oneBit_bin1 (τ μ_i : ℝ) {s : ℝ} (_hs : 0 < s) :
    quantCorrectionTerm
        (quantLowerBound (oneBitThresholds τ (1 : Fin 2).castSucc) μ_i s)
        (quantUpperBound (oneBitThresholds τ (1 : Fin 2).succ) μ_i s) =
      (ProbabilityTheory.millsRatio ((τ - μ_i) / s))⁻¹ := by
  change quantCorrectionTerm (quantLowerBound (τ : EReal) μ_i s) (quantUpperBound ⊤ μ_i s) = _
  rw [quantLowerBound_coe, quantUpperBound_top, quantCorrectionTerm_coe_top]

end Papers.arxiv_2512_20108
