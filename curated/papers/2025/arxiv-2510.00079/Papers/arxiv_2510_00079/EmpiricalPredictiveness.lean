module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Huang, "Directed Information
   $γ$-covering: An Information-Theoretic Framework for Context Engineering", arXiv:2510.00079
   (v1), https://arxiv.org/abs/2510.00079v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00079.DirectedInformation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Empirical Predictiveness and Gibbs Deterministic Bias Bounds

Formalizes Definition 3.3, Massey's per-token log-ratio expectation identity, and the
Gibbs-inequality deterministic bias bounds for Section 3.2 and Appendix A.2 of Hai Huang,
*"Directed Information $\gamma$-covering: An Information-Theoretic Framework for Context
Engineering"* (`arXiv:2510.00079v1`):

- **Definition 3.3 (`def:hat_w`, Empirical predictiveness)**: tokenwise negative
  log-likelihoods `tokenwiseNLL` and `condTokenwiseNLL`, per-token log-ratio scores
  `perTokenLogRatio` ($s_t^\theta$), and the empirical NLL-drop estimator
  `empiricalPredictiveness`, together with `empiricalPredictiveness_eq_avg_perTokenLogRatio`.
- **Reference per-token log-ratios and Massey's expectation bridge (Appendix A.2)**: true token
  conditional probabilities `refTokenCondProb` and `refTokenCondProbGiven`, reference per-token
  log-ratio random variables `refPerTokenLogRatio` ($s_t^\star$), and the exact identity
  `integral_refPerTokenLogRatio_eq_condMutualInfo`
  ($\mathbb{E}_{p^\star}[s_t^\star] = I^\star(C_i^{\le t}; y_{j,t} \mid y_{j,<t})$) summing to
  `avg_integral_refPerTokenLogRatio_eq_directedInfo_rate`.
- **Gibbs' inequality deterministic bias bounds (Theorem 3.2)**:
  `kl_sum_mem_Icc_zero_eps`, `integral_perTokenLogRatio_sub_condMutualInfo_abs_le`, and
  `avg_integral_perTokenLogRatio_sub_directedInfo_rate_le` for genuine normalized conditional
  distributions under support-guarded Assumption (A1).

## Main declarations

- `Papers.arxiv_2510_00079.tokenwiseNLL`, `Papers.arxiv_2510_00079.condTokenwiseNLL`,
  `Papers.arxiv_2510_00079.perTokenLogRatio`, `Papers.arxiv_2510_00079.empiricalPredictiveness`
- `Papers.arxiv_2510_00079.empiricalPredictiveness_eq_avg_perTokenLogRatio`,
  `Papers.arxiv_2510_00079.integral_refPerTokenLogRatio_eq_condMutualInfo`,
  `Papers.arxiv_2510_00079.avg_integral_refPerTokenLogRatio_eq_directedInfo_rate`
- `Papers.arxiv_2510_00079.kl_sum_mem_Icc_zero_eps`,
  `Papers.arxiv_2510_00079.integral_perTokenLogRatio_sub_condMutualInfo_abs_le`,
  `Papers.arxiv_2510_00079.avg_integral_perTokenLogRatio_sub_directedInfo_rate_le`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_00079

/-! ### 1. Definition 3.3: Empirical Predictiveness and Per-Token Log-Ratio Scores -/

section EmpiricalPredictivenessDefs

variable {T₁ T₂ : ℕ} {V₁ V₂ : Type*}

/-- Unconditional tokenwise negative log-likelihood
$\mathrm{NLL}_\theta(C_j) = -\sum_{t=1}^{T_j} \log p_\theta(y_{j,t} \mid y_{j,<t})$
(`main.tex` L171). -/
@[expose] def tokenwiseNLL (pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ)
    (y : Fin T₂ → V₂) : ℝ :=
  -∑ t : Fin T₂, Real.log (pCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t))

/-- Definitional unfolding of `tokenwiseNLL`. -/
theorem tokenwiseNLL_def (pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ)
    (y : Fin T₂ → V₂) :
    tokenwiseNLL pCond y =
      -∑ t : Fin T₂,
        Real.log (pCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t)) := rfl

/-- Conditional tokenwise negative log-likelihood
$\mathrm{NLL}_\theta(C_j \mid C_i) = -\sum_{t=1}^{T_j}
\log p_\theta(y_{j,t} \mid y_{j,<t}, C_i^{\le t})$ (`main.tex` L169, L506). -/
@[expose] def condTokenwiseNLL
    (pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ)
    (x : Fin T₁ → V₁) (y : Fin T₂ → V₂) : ℝ :=
  -∑ t : Fin T₂,
    Real.log (pCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
      (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t))

/-- Definitional unfolding of `condTokenwiseNLL`. -/
theorem condTokenwiseNLL_def
    (pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ)
    (x : Fin T₁ → V₁) (y : Fin T₂ → V₂) :
    condTokenwiseNLL pCondGiven x y =
      -∑ t : Fin T₂,
        Real.log (pCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
          (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t)) := rfl

/-- Per-token log-ratio score
$s_t^\theta := \log p_\theta(y_{j,t} \mid y_{j,<t}, C_i^{\le t}) -
\log p_\theta(y_{j,t} \mid y_{j,<t})$ (`main.tex` L501). -/
@[expose] def perTokenLogRatio (pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ)
    (pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ)
    (x : Fin T₁ → V₁) (y : Fin T₂ → V₂) (t : Fin T₂) : ℝ :=
  Real.log (pCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
      (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t)) -
    Real.log (pCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t))

/-- Definitional unfolding of `perTokenLogRatio`. -/
theorem perTokenLogRatio_def (pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ)
    (pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ)
    (x : Fin T₁ → V₁) (y : Fin T₂ → V₂) (t : Fin T₂) :
    perTokenLogRatio pCond pCondGiven x y t =
      Real.log (pCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
          (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t)) -
        Real.log (pCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t)) := rfl

/-- **Definition 3.3 (`def:hat_w`, Empirical predictiveness, `main.tex` L165–172)**:
$\hat{w}_{i \to j} = \frac{1}{T_j}(\mathrm{NLL}_\theta(C_j) -
\mathrm{NLL}_\theta(C_j \mid C_i))$. -/
@[expose] def empiricalPredictiveness (pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ)
    (pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ)
    (x : Fin T₁ → V₁) (y : Fin T₂ → V₂) : ℝ :=
  (T₂ : ℝ)⁻¹ * (tokenwiseNLL pCond y - condTokenwiseNLL pCondGiven x y)

/-- Definitional unfolding of `empiricalPredictiveness`. -/
theorem empiricalPredictiveness_def (pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ)
    (pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ)
    (x : Fin T₁ → V₁) (y : Fin T₂ → V₂) :
    empiricalPredictiveness pCond pCondGiven x y =
      (T₂ : ℝ)⁻¹ * (tokenwiseNLL pCond y - condTokenwiseNLL pCondGiven x y) := rfl

/-- Tokenwise average representation of `empiricalPredictiveness` (`main.tex` L505–507):
$\hat{w}_{i \to j} = \frac{1}{T_j} \sum_{t=1}^{T_j} s_t^\theta$. -/
theorem empiricalPredictiveness_eq_avg_perTokenLogRatio
    (pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ)
    (pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ)
    (x : Fin T₁ → V₁) (y : Fin T₂ → V₂) :
    empiricalPredictiveness pCond pCondGiven x y =
      (T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, perTokenLogRatio pCond pCondGiven x y t := by
  rw [empiricalPredictiveness_def, tokenwiseNLL_def, condTokenwiseNLL_def,
    sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  rfl

end EmpiricalPredictivenessDefs

/-! ### 2. Reference Conditional Token Probabilities and Massey's Expectation Bridge -/

section ReferenceScoreBridge

variable {Ω V₁ V₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace V₁] [MeasurableSpace V₂]

/-- True conditional probability $p^\star(y_{j,t} \mid y_{j,<t})$ under reference measure `P`. -/
@[expose] def refTokenCondProb {T₂ : ℕ} (C₂ : Ω → (Fin T₂ → V₂)) (P : Measure Ω)
    (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂) : ℝ :=
  (P.map fun ω ↦ (tokenAt C₂ t ω, tokenStrictPrefix C₂ t ω)).real {(y, yPrev)} /
    (P.map (tokenStrictPrefix C₂ t)).real {yPrev}

/-- Definitional unfolding of `refTokenCondProb`. -/
theorem refTokenCondProb_def {T₂ : ℕ} (C₂ : Ω → (Fin T₂ → V₂)) (P : Measure Ω)
    (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂) :
    refTokenCondProb C₂ P t yPrev y =
      (P.map fun ω ↦ (tokenAt C₂ t ω, tokenStrictPrefix C₂ t ω)).real {(y, yPrev)} /
        (P.map (tokenStrictPrefix C₂ t)).real {yPrev} := rfl

/-- True conditional probability $p^\star(y_{j,t} \mid y_{j,<t}, C_i^{\le t})$ under `P`. -/
@[expose] def refTokenCondProbGiven {T₁ T₂ : ℕ} (C₁ : Ω → (Fin T₁ → V₁)) (C₂ : Ω → (Fin T₂ → V₂))
    (P : Measure Ω) (t : Fin T₂) (yPrev : Fin t.val → V₂)
    (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂) : ℝ :=
  (P.map fun ω ↦
      (tokenAt C₂ t ω, (tokenStrictPrefix C₂ t ω, tokenCausalPrefix C₁ t.val ω))).real
      {(y, (yPrev, xPrefix))} /
    (P.map fun ω ↦ (tokenStrictPrefix C₂ t ω, tokenCausalPrefix C₁ t.val ω)).real
      {(yPrev, xPrefix)}

/-- Definitional unfolding of `refTokenCondProbGiven`. -/
theorem refTokenCondProbGiven_def {T₁ T₂ : ℕ} (C₁ : Ω → (Fin T₁ → V₁))
    (C₂ : Ω → (Fin T₂ → V₂)) (P : Measure Ω) (t : Fin T₂) (yPrev : Fin t.val → V₂)
    (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂) :
    refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y =
      (P.map fun ω ↦
          (tokenAt C₂ t ω, (tokenStrictPrefix C₂ t ω, tokenCausalPrefix C₁ t.val ω))).real
          {(y, (yPrev, xPrefix))} /
        (P.map fun ω ↦ (tokenStrictPrefix C₂ t ω, tokenCausalPrefix C₁ t.val ω)).real
          {(yPrev, xPrefix)} := rfl

/-- Reference per-token log-ratio random variable
$s_t^\star(\omega) = \log p^\star(y_{j,t}(\omega) \mid y_{j,<t}(\omega), C_i^{\le t}(\omega)) -
\log p^\star(y_{j,t}(\omega) \mid y_{j,<t}(\omega))$ (`main.tex` L499). -/
@[expose] def refPerTokenLogRatio {T₁ T₂ : ℕ} (C₁ : Ω → (Fin T₁ → V₁)) (C₂ : Ω → (Fin T₂ → V₂))
    (P : Measure Ω) (t : Fin T₂) (ω : Ω) : ℝ :=
  perTokenLogRatio (refTokenCondProb C₂ P) (refTokenCondProbGiven C₁ C₂ P) (C₁ ω) (C₂ ω) t

/-- Definitional unfolding of `refPerTokenLogRatio`. -/
theorem refPerTokenLogRatio_def {T₁ T₂ : ℕ} (C₁ : Ω → (Fin T₁ → V₁)) (C₂ : Ω → (Fin T₂ → V₂))
    (P : Measure Ω) (t : Fin T₂) (ω : Ω) :
    refPerTokenLogRatio C₁ C₂ P t ω =
      Real.log (refTokenCondProbGiven C₁ C₂ P t (tokenStrictPrefix C₂ t ω)
          (tokenCausalPrefix C₁ t.val ω) (tokenAt C₂ t ω)) -
        Real.log (refTokenCondProb C₂ P t (tokenStrictPrefix C₂ t ω) (tokenAt C₂ t ω)) := rfl

private lemma log_div_eq_neg_log_div (a b : ℝ) : Real.log (a / b) = -Real.log (b / a) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · rw [Real.log_div ha hb, Real.log_div hb ha]; ring

private lemma aemeasurable_tokenTriple_parts
    {T₁ T₂ : ℕ} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω}
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) (t : Fin T₂) :
    AEMeasurable (tokenAt C₂ t) P ∧
      AEMeasurable (tokenStrictPrefix C₂ t) P ∧
      AEMeasurable (tokenCausalPrefix C₁ t.val) P :=
  ⟨(measurable_pi_apply t).comp_aemeasurable h₂,
    AEMeasurable.of_eval fun s ↦
      (measurable_pi_apply (⟨s.val, s.isLt.trans t.isLt⟩ : Fin T₂)).comp_aemeasurable h₂,
    AEMeasurable.of_eval fun s ↦ (measurable_pi_apply s.1).comp_aemeasurable h₁⟩

private lemma sum_marginal_triple_measureReal [Fintype V₁] [Finite V₂]
    [MeasurableSingletonClass V₁] [MeasurableSingletonClass V₂]
    {T₁ T₂ : ℕ} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) (t : Fin T₂)
    (y : V₂) (z : Fin t.val → V₂) :
    (∑ x : {s : Fin T₁ // s.val ≤ t.val} → V₁,
      (P.map fun ω ↦
        (tokenAt C₂ t ω, (tokenStrictPrefix C₂ t ω, tokenCausalPrefix C₁ t.val ω))).real
        {(y, (z, x))}) =
      (P.map fun ω ↦ (tokenAt C₂ t ω, tokenStrictPrefix C₂ t ω)).real {(y, z)} := by
  classical
  obtain ⟨hY, hZ, hX⟩ := aemeasurable_tokenTriple_parts h₁ h₂ t
  let Y : Ω → V₂ := tokenAt C₂ t
  let Z : Ω → (Fin t.val → V₂) := tokenStrictPrefix C₂ t
  let X : Ω → ({s : Fin T₁ // s.val ≤ t.val} → V₁) := tokenCausalPrefix C₁ t.val
  let W : Ω → V₂ × ((Fin t.val → V₂) × ({s : Fin T₁ // s.val ≤ t.val} → V₁)) :=
    fun ω ↦ (Y ω, (Z ω, X ω))
  have hW : AEMeasurable W P := hY.prodMk (hZ.prodMk hX)
  let ρ₃ := P.map W
  let ρ₂ := P.map fun ω ↦ (Y ω, Z ω)
  let proj : V₂ × ((Fin t.val → V₂) × ({s : Fin T₁ // s.val ≤ t.val} → V₁)) →
      V₂ × (Fin t.val → V₂) := fun p ↦ (p.1, p.2.1)
  have hmap2 : ρ₂ = ρ₃.map proj := by
    rw [AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable hW]; rfl
  have hpre : proj ⁻¹' ({(y, z)} : Set (V₂ × (Fin t.val → V₂))) =
      ((Finset.univ.image fun x : {s : Fin T₁ // s.val ≤ t.val} → V₁ ↦ (y, (z, x))) :
        Set _) := by
    ext ⟨y', ⟨z', x'⟩⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, proj, Prod.mk.injEq]
    exact ⟨fun ⟨hy, hz⟩ ↦ ⟨x', hy.symm, hz.symm, rfl⟩,
      fun ⟨_, hy, hz, _⟩ ↦ ⟨hy.symm, hz.symm⟩⟩
  rw [show (P.map fun ω ↦ (tokenAt C₂ t ω, tokenStrictPrefix C₂ t ω)) = ρ₂ from rfl,
    hmap2, Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    hpre, ← sum_measure_singleton,
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ₃ _]
  rfl

private lemma integral_perTokenLogRatio_eq_sum [Fintype V₁] [Fintype V₂]
    [MeasurableSingletonClass V₁] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ}
    (pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ)
    (pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ)
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) (t : Fin T₂) :
    ∫ ω, perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) t ∂P =
      ∑ y : V₂, ∑ z : Fin t.val → V₂, ∑ x : {s : Fin T₁ // s.val ≤ t.val} → V₁,
        (P.map fun ω ↦
            (tokenAt C₂ t ω, (tokenStrictPrefix C₂ t ω, tokenCausalPrefix C₁ t.val ω))).real
            {(y, (z, x))} *
          (Real.log (pCondGiven t z x y) - Real.log (pCond t z y)) := by
  obtain ⟨hY, hZ, hX⟩ := aemeasurable_tokenTriple_parts h₁ h₂ t
  have hW : AEMeasurable (fun ω ↦
      (tokenAt C₂ t ω, (tokenStrictPrefix C₂ t ω, tokenCausalPrefix C₁ t.val ω))) P :=
    hY.prodMk (hZ.prodMk hX)
  let g : V₂ × ((Fin t.val → V₂) × ({s : Fin T₁ // s.val ≤ t.val} → V₁)) → ℝ :=
    fun p ↦ Real.log (pCondGiven t p.2.1 p.2.2 p.1) - Real.log (pCond t p.2.1 p.1)
  change ∫ ω, g (tokenAt C₂ t ω, (tokenStrictPrefix C₂ t ω, tokenCausalPrefix C₁ t.val ω)) ∂P = _
  rw [← integral_map hW (Measurable.of_discrete.aestronglyMeasurable),
    integral_fintype (μ := P.map _) Integrable.of_finite, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, smul_eq_mul, g]

/-- **Massey's per-step expectation identity (`main.tex` L509–513)**:
the expected value of $s_t^\star$ under $P$ equals the conditional mutual information
$I^\star(C_i^{\le t}; y_{j,t} \mid y_{j,<t})$. -/
theorem integral_refPerTokenLogRatio_eq_condMutualInfo [Fintype V₁] [Fintype V₂]
    [MeasurableSingletonClass V₁] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) (t : Fin T₂) :
    ∫ ω, refPerTokenLogRatio C₁ C₂ P t ω ∂P =
      condMutualInfoRVReal (tokenCausalPrefix C₁ t.val) (tokenAt C₂ t)
        (tokenStrictPrefix C₂ t) P := by
  classical
  obtain ⟨hY, hZ, hX⟩ := aemeasurable_tokenTriple_parts h₁ h₂ t
  let Y : Ω → V₂ := tokenAt C₂ t
  let Z : Ω → (Fin t.val → V₂) := tokenStrictPrefix C₂ t
  let X : Ω → ({s : Fin T₁ // s.val ≤ t.val} → V₁) := tokenCausalPrefix C₁ t.val
  let ρ₃ := P.map fun ω ↦ (Y ω, (Z ω, X ω))
  let ρ₂ := P.map fun ω ↦ (Y ω, Z ω)
  rw [show refPerTokenLogRatio C₁ C₂ P t = fun ω ↦
      perTokenLogRatio (refTokenCondProb C₂ P) (refTokenCondProbGiven C₁ C₂ P) (C₁ ω) (C₂ ω) t
      from rfl,
    integral_perTokenLogRatio_eq_sum _ _ h₁ h₂ t]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hsnd3 : ρ₃.snd = P.map fun ω ↦ (Z ω, X ω) := Measure.snd_map_prodMk₀ hY (hZ.prodMk hX)
  have hsnd2 : ρ₂.snd = P.map Z := Measure.snd_map_prodMk₀ hY hZ
  have hfirst :
      (∑ y : V₂, ∑ z : Fin t.val → V₂, ∑ x : {s : Fin T₁ // s.val ≤ t.val} → V₁,
        ρ₃.real {(y, (z, x))} * Real.log (refTokenCondProbGiven C₁ C₂ P t z x y)) =
        -condEntropyRVReal Y (fun ω ↦ (Z ω, X ω)) P := by
    conv_lhs => rw [Finset.sum_comm]; arg 2; ext z; rw [Finset.sum_comm]
    rw [condEntropyRVReal_def, condEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show refTokenCondProbGiven C₁ C₂ P t z x y = ρ₃.real {(y, (z, x))} / ρ₃.snd.real {(z, x)}
      from by rw [refTokenCondProbGiven_def, hsnd3], log_div_eq_neg_log_div]; ring
  have hsecond :
      (∑ y : V₂, ∑ z : Fin t.val → V₂, ∑ x : {s : Fin T₁ // s.val ≤ t.val} → V₁,
        ρ₃.real {(y, (z, x))} * Real.log (refTokenCondProb C₂ P t z y)) =
        -condEntropyRVReal Y Z P := by
    simp_rw [← Finset.sum_mul, show ∀ y z,
        (∑ x : {s : Fin T₁ // s.val ≤ t.val} → V₁, ρ₃.real {(y, (z, x))}) = ρ₂.real {(y, z)}
      from fun y z ↦ sum_marginal_triple_measureReal h₁ h₂ t y z]
    rw [condEntropyRVReal_def, condEntropyReal_def,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show refTokenCondProb C₂ P t z y = ρ₂.real {(y, z)} / ρ₂.snd.real {z} from by
      rw [refTokenCondProb_def, hsnd2], log_div_eq_neg_log_div]; ring
  have hswap : condEntropyRVReal Y (fun ω ↦ (Z ω, X ω)) P =
      condEntropyRVReal Y (fun ω ↦ (X ω, Z ω)) P := by
    change condEntropyRVReal Y (MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, Z ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hY (hX.prodMk hZ)
  rw [show (P.map fun ω ↦ (tokenAt C₂ t ω, (tokenStrictPrefix C₂ t ω,
      tokenCausalPrefix C₁ t.val ω))) = ρ₃ from rfl,
    hfirst, hsecond, hswap, condMutualInfoRVReal_comm hX hY hZ,
    condMutualInfoRVReal_eq_cond_sub hY hX hZ]
  ring

/-- **Directed-information rate identity (`main.tex` L515–518)**:
the average expected reference log-ratio equals the normalized directed information
$\frac{1}{T_j} \mathrm{DI}_{i \to j}$. -/
theorem avg_integral_refPerTokenLogRatio_eq_directedInfo_rate [Fintype V₁] [Fintype V₂]
    [MeasurableSingletonClass V₁] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    (T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, ∫ ω, refPerTokenLogRatio C₁ C₂ P t ω ∂P =
      (T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P := by
  simp_rw [integral_refPerTokenLogRatio_eq_condMutualInfo h₁ h₂]
  rfl

end ReferenceScoreBridge

/-! ### 3. Gibbs' Inequality Expected-Bias Bounds (Theorem 3.2) -/

section GibbsBiasBounds

/-- **Gibbs' inequality with bounded log-likelihood error**:
if $p, q$ are discrete probability distributions on a finite type $V$ satisfying support-guarded
Assumption (A1) ($0 < p(y) \implies 0 < q(y) \wedge |\log q(y) - \log p(y)| \le \varepsilon$),
then the Kullback–Leibler divergence $D_{\mathrm{KL}}(p \| q) = \sum_y p(y) (\log p(y) - \log q(y))$
lies in $[0, \varepsilon]$. -/
theorem kl_sum_mem_Icc_zero_eps {V : Type*} [Fintype V] {p q : V → ℝ} {ε : ℝ}
    (hp_nonneg : ∀ y : V, 0 ≤ p y) (hp_sum : ∑ y : V, p y = 1)
    (hq_nonneg : ∀ y : V, 0 ≤ q y) (hq_sum : ∑ y : V, q y = 1)
    (hA1 : ∀ y : V, 0 < p y → 0 < q y ∧ |Real.log (q y) - Real.log (p y)| ≤ ε) :
    0 ≤ ∑ y : V, p y * (Real.log (p y) - Real.log (q y)) ∧
      ∑ y : V, p y * (Real.log (p y) - Real.log (q y)) ≤ ε := by
  constructor
  · have hterm : ∀ y : V, p y - q y ≤ p y * (Real.log (p y) - Real.log (q y)) := fun y ↦ by
      rcases eq_or_lt_of_le (hp_nonneg y) with hp0 | hp_pos
      · rw [← hp0, zero_sub, zero_mul, neg_nonpos]; exact hq_nonneg y
      · obtain ⟨hq_pos, _⟩ := hA1 y hp_pos
        have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
        rw [Real.log_div hq_pos.ne' hp_pos.ne'] at hlog
        have hmul : p y * (Real.log (q y) - Real.log (p y)) ≤ q y - p y :=
          (mul_le_mul_of_nonneg_left hlog hp_pos.le).trans_eq
            (by rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_pos.ne'])
        linarith
    have hsum0 : (0 : ℝ) = ∑ y : V, (p y - q y) := by
      rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
    exact hsum0.trans_le (Finset.sum_le_sum fun y _ ↦ hterm y)
  · have hterm : ∀ y : V, p y * (Real.log (p y) - Real.log (q y)) ≤ p y * ε := fun y ↦ by
      rcases eq_or_lt_of_le (hp_nonneg y) with hp0 | hp_pos
      · simp [← hp0]
      · have hle : Real.log (p y) - Real.log (q y) ≤ ε :=
          (le_abs_self (Real.log (p y) - Real.log (q y))).trans
            ((abs_sub_comm (Real.log (p y)) (Real.log (q y))).trans_le (hA1 y hp_pos).2)
        exact mul_le_mul_of_nonneg_left hle hp_pos.le
    refine (Finset.sum_le_sum fun y _ ↦ hterm y).trans_eq ?_
    rw [← Finset.sum_mul, hp_sum, one_mul]

private lemma sum_fst_measureReal_singleton {A B : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (ρ : Measure (A × B)) [IsFiniteMeasure ρ] (b : B) :
    ∑ a : A, ρ.real {(a, b)} = ρ.snd.real {b} := by
  classical
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton b)]
  have hpre : Prod.snd ⁻¹' ({b} : Set B) =
      ((Finset.univ.image fun a : A ↦ (a, b)) : Set (A × B)) := by ext ⟨a', b'⟩; simp [eq_comm]
  rw [hpre, ← sum_measure_singleton, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
  rfl

private lemma sum_measureReal_singleton_univ {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ a : α, μ.real {a} = 1 := by
  rw [← probReal_univ (μ := μ), Measure.real, ← Finset.coe_univ, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  rfl

private lemma weighted_kl_mem_Icc_zero_eps {V Γ : Type*} [Fintype V] [Fintype Γ]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (ρ : Measure (V × Γ)) [IsProbabilityMeasure ρ]
    {q : Γ → V → ℝ} {ε : ℝ}
    (hq_nonneg : ∀ (g : Γ) (y : V), 0 ≤ q g y)
    (hq_sum : ∀ g : Γ, ∑ y : V, q g y = 1)
    (hA1 : ∀ (g : Γ) (y : V),
      0 < ρ.real {(y, g)} / ρ.snd.real {g} →
        0 < q g y ∧
          |Real.log (q g y) - Real.log (ρ.real {(y, g)} / ρ.snd.real {g})| ≤ ε) :
    0 ≤ ∑ g : Γ, ∑ y : V, ρ.real {(y, g)} *
        (Real.log (ρ.real {(y, g)} / ρ.snd.real {g}) - Real.log (q g y)) ∧
      ∑ g : Γ, ∑ y : V, ρ.real {(y, g)} *
        (Real.log (ρ.real {(y, g)} / ρ.snd.real {g}) - Real.log (q g y)) ≤ ε := by
  have hctx : ∀ g : Γ,
      0 ≤ ∑ y : V, ρ.real {(y, g)} *
          (Real.log (ρ.real {(y, g)} / ρ.snd.real {g}) - Real.log (q g y)) ∧
        ∑ y : V, ρ.real {(y, g)} *
          (Real.log (ρ.real {(y, g)} / ρ.snd.real {g}) - Real.log (q g y)) ≤
          ρ.snd.real {g} * ε := by
    intro g
    by_cases hg0 : ρ.snd.real {g} = 0
    · have hzero : ∀ y : V, ρ.real {(y, g)} = 0 := fun y ↦
        le_antisymm ((Finset.single_le_sum (f := fun y' : V ↦ ρ.real {(y', g)})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ y)).trans_eq
          (by rw [sum_fst_measureReal_singleton, hg0])) measureReal_nonneg
      simp [hzero, hg0]
    · have hg_pos : 0 < ρ.snd.real {g} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hg0)
      let p : V → ℝ := fun y ↦ ρ.real {(y, g)} / ρ.snd.real {g}
      have hp_nonneg : ∀ y : V, 0 ≤ p y := fun y ↦ div_nonneg measureReal_nonneg hg_pos.le
      have hp_sum : ∑ y : V, p y = 1 := by
        simp only [p, ← Finset.sum_div, sum_fst_measureReal_singleton]; exact div_self hg0
      obtain ⟨hkl_lo, hkl_hi⟩ :=
        kl_sum_mem_Icc_zero_eps hp_nonneg hp_sum (hq_nonneg g) (hq_sum g) (hA1 g)
      have hrewrite :
          ∑ y : V, ρ.real {(y, g)} *
              (Real.log (ρ.real {(y, g)} / ρ.snd.real {g}) - Real.log (q g y)) =
            ρ.snd.real {g} * ∑ y : V, p y * (Real.log (p y) - Real.log (q g y)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp [p]
        rw [← mul_assoc, mul_div_cancel₀ _ hg0]
      rw [hrewrite]
      exact ⟨mul_nonneg hg_pos.le hkl_lo, mul_le_mul_of_nonneg_left hkl_hi hg_pos.le⟩
  refine ⟨Finset.sum_nonneg fun g _ ↦ (hctx g).1,
    (Finset.sum_le_sum fun g _ ↦ (hctx g).2).trans_eq ?_⟩
  rw [← Finset.sum_mul, sum_measureReal_singleton_univ ρ.snd, one_mul]

/-- **Per-token Gibbs deterministic bias bound**:
if `pCond` and `pCondGiven` are genuine normalized conditional probability distributions satisfying
support-guarded Assumption (A1) with error $\varepsilon$, then at every step $t$,
$$\left|\mathbb{E}_P[s_t^\theta] - I^\star(C_i^{\le t}; y_{j,t} \mid y_{j,<t})\right|
\le \varepsilon.$$ -/
theorem integral_perTokenLogRatio_sub_condMutualInfo_abs_le {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
    [Fintype V₁] [Fintype V₂]
    [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ}
    {pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P)
    (hpCond_nonneg : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂), 0 ≤ pCond t yPrev y)
    (hpCond_sum : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂), ∑ y : V₂, pCond t yPrev y = 1)
    (hpCondGiven_nonneg : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 ≤ pCondGiven t yPrev xPrefix y)
    (hpCondGiven_sum : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁),
      ∑ y : V₂, pCondGiven t yPrev xPrefix y = 1)
    {ε : ℝ}
    (hA1Given : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 < refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y →
        0 < pCondGiven t yPrev xPrefix y ∧
          |Real.log (pCondGiven t yPrev xPrefix y) -
            Real.log (refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y)| ≤ ε)
    (hA1Uncond : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂),
      0 < refTokenCondProb C₂ P t yPrev y →
        0 < pCond t yPrev y ∧
          |Real.log (pCond t yPrev y) - Real.log (refTokenCondProb C₂ P t yPrev y)| ≤ ε)
    (t : Fin T₂) :
    |∫ ω, perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) t ∂P -
      condMutualInfoRVReal (tokenCausalPrefix C₁ t.val) (tokenAt C₂ t)
        (tokenStrictPrefix C₂ t) P| ≤ ε := by
  classical
  obtain ⟨hY, hZ, hX⟩ := aemeasurable_tokenTriple_parts h₁ h₂ t
  let ρ₃ := P.map fun ω ↦
    (tokenAt C₂ t ω, (tokenStrictPrefix C₂ t ω, tokenCausalPrefix C₁ t.val ω))
  let ρ₂ := P.map fun ω ↦ (tokenAt C₂ t ω, tokenStrictPrefix C₂ t ω)
  have hsnd3 : ρ₃.snd = P.map fun ω ↦ (tokenStrictPrefix C₂ t ω, tokenCausalPrefix C₁ t.val ω) :=
    Measure.snd_map_prodMk₀ hY (hZ.prodMk hX)
  have hsnd2 : ρ₂.snd = P.map (tokenStrictPrefix C₂ t) := Measure.snd_map_prodMk₀ hY hZ
  have hsub_eq :
      ∫ ω, perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) t ∂P -
        condMutualInfoRVReal (tokenCausalPrefix C₁ t.val) (tokenAt C₂ t)
          (tokenStrictPrefix C₂ t) P =
      (∑ z : Fin t.val → V₂, ∑ y : V₂, ρ₂.real {(y, z)} *
          (Real.log (ρ₂.real {(y, z)} / ρ₂.snd.real {z}) - Real.log (pCond t z y))) -
        (∑ p : (Fin t.val → V₂) × ({s : Fin T₁ // s.val ≤ t.val} → V₁), ∑ y : V₂,
          ρ₃.real {(y, p)} *
            (Real.log (ρ₃.real {(y, p)} / ρ₃.snd.real {p}) -
              Real.log (pCondGiven t p.1 p.2 y))) := by
    rw [← integral_refPerTokenLogRatio_eq_condMutualInfo h₁ h₂ t,
      integral_perTokenLogRatio_eq_sum pCond pCondGiven h₁ h₂ t,
      show refPerTokenLogRatio C₁ C₂ P t = fun ω ↦
          perTokenLogRatio (refTokenCondProb C₂ P) (refTokenCondProbGiven C₁ C₂ P)
            (C₁ ω) (C₂ ω) t from rfl,
      integral_perTokenLogRatio_eq_sum (refTokenCondProb C₂ P)
        (refTokenCondProbGiven C₁ C₂ P) h₁ h₂ t]
    simp_rw [← Finset.sum_sub_distrib]
    have hpoint : ∀ y z x,
        ρ₃.real {(y, (z, x))} * (Real.log (pCondGiven t z x y) - Real.log (pCond t z y)) -
          ρ₃.real {(y, (z, x))} *
            (Real.log (refTokenCondProbGiven C₁ C₂ P t z x y) -
              Real.log (refTokenCondProb C₂ P t z y)) =
        ρ₃.real {(y, (z, x))} * (Real.log (refTokenCondProb C₂ P t z y) - Real.log (pCond t z y)) -
          ρ₃.real {(y, (z, x))} *
            (Real.log (refTokenCondProbGiven C₁ C₂ P t z x y) -
              Real.log (pCondGiven t z x y)) := fun y z x ↦ by ring
    simp_rw [show (P.map fun ω ↦ (tokenAt C₂ t ω,
        (tokenStrictPrefix C₂ t ω, tokenCausalPrefix C₁ t.val ω))) = ρ₃ from rfl,
      hpoint, Finset.sum_sub_distrib]
    congr 1
    · simp_rw [← Finset.sum_mul, show ∀ y z,
          (∑ x : {s : Fin T₁ // s.val ≤ t.val} → V₁, ρ₃.real {(y, (z, x))}) = ρ₂.real {(y, z)}
        from fun y z ↦ sum_marginal_triple_measureReal h₁ h₂ t y z]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [refTokenCondProb_def, hsnd2]
    · rw [Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]; arg 2; ext z; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun y _ ↦ ?_
      rw [refTokenCondProbGiven_def, hsnd3]
  have hKL_uncond := weighted_kl_mem_Icc_zero_eps ρ₂ (hpCond_nonneg t) (hpCond_sum t)
    fun z y hy ↦ by
      have h := hA1Uncond t z y
      rw [refTokenCondProb_def, ← hsnd2] at h
      exact h hy
  have hKL_given := weighted_kl_mem_Icc_zero_eps ρ₃ (q := fun p y ↦ pCondGiven t p.1 p.2 y)
    (fun p y ↦ hpCondGiven_nonneg t p.1 p.2 y) (fun p ↦ hpCondGiven_sum t p.1 p.2)
    fun p y hy ↦ by
      have h := hA1Given t p.1 p.2 y
      rw [refTokenCondProbGiven_def, ← hsnd3] at h
      exact h hy
  rw [hsub_eq]
  exact abs_le.2 ⟨by linarith [hKL_uncond.1, hKL_given.2],
    by linarith [hKL_uncond.2, hKL_given.1]⟩

/-- **Gibbs' inequality deterministic bias bound for Theorem 3.2 (`thm:consistency`)**:
if `pCond` and `pCondGiven` are genuine normalized conditional probability distributions satisfying
support-guarded Assumption (A1) with error $\varepsilon$, then the expected empirical log-ratio
rate deviates from the directed-information rate by at most $\varepsilon$:
$$\left|\frac{1}{T_j} \sum_{t=1}^{T_j} \mathbb{E}_P[s_t^\theta] -
\frac{1}{T_j} \mathrm{DI}_{i \to j}\right| \le \varepsilon.$$ -/
theorem avg_integral_perTokenLogRatio_sub_directedInfo_rate_le {Ω V₁ V₂ : Type*}
    [MeasurableSpace Ω] [Fintype V₁] [Fintype V₂]
    [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ} [NeZero T₂]
    {pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P)
    (hpCond_nonneg : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂), 0 ≤ pCond t yPrev y)
    (hpCond_sum : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂), ∑ y : V₂, pCond t yPrev y = 1)
    (hpCondGiven_nonneg : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 ≤ pCondGiven t yPrev xPrefix y)
    (hpCondGiven_sum : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁),
      ∑ y : V₂, pCondGiven t yPrev xPrefix y = 1)
    {ε : ℝ}
    (hA1Given : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 < refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y →
        0 < pCondGiven t yPrev xPrefix y ∧
          |Real.log (pCondGiven t yPrev xPrefix y) -
            Real.log (refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y)| ≤ ε)
    (hA1Uncond : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂),
      0 < refTokenCondProb C₂ P t yPrev y →
        0 < pCond t yPrev y ∧
          |Real.log (pCond t yPrev y) - Real.log (refTokenCondProb C₂ P t yPrev y)| ≤ ε) :
    |(T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, ∫ ω, perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) t ∂P -
      (T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P| ≤ ε := by
  have hT_pos : (0 : ℝ) < (T₂ : ℝ) := Nat.cast_pos.2 (NeZero.pos T₂)
  rw [directedInfo_def, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hT_pos),
    ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun t _ ↦ integral_perTokenLogRatio_sub_condMutualInfo_abs_le
      h₁ h₂ hpCond_nonneg hpCond_sum hpCondGiven_nonneg hpCondGiven_sum
      hA1Given hA1Uncond t).trans_eq <| by simp [nsmul_eq_mul])
    (inv_nonneg.2 hT_pos.le)).trans_eq (inv_mul_cancel_left₀ hT_pos.ne' _)

end GibbsBiasBounds

end Papers.arxiv_2510_00079
