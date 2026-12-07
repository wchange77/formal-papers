module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Ahadi, Kamran Paynabar, "Certifying
   Distributionally Robust Decisions from Projection Observations", arXiv:2610.34493 (v1),
   https://arxiv.org/abs/2610.34493v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2610_34493.IdentificationAndSeparation
public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.Concentration.SubGamma

/-!
# Confidence-Set Decision Certificate and Finite-Sample Coverage

Formalization of the checkpoint confidence sets, decision certification rule, soundness theorem,
Gaussian and Laurent–Massart box coverage bounds, and pregenerated-stack adaptive coupling in
Sections 5 and 6 (`\label{sec:algorithm}`, and Appendix A.3
`\label{app:proof3}`) of Ahadi and Paynabar, *Certifying Distributionally Robust Decisions from
Projection Observations* (`arXiv:2610.34493v1`, <https://arxiv.org/abs/2610.34493v1>):

1. **Checkpoint box intervals and confidence sets**:
   `boxLogTerm`, `boxEps`, `boxVarUpper`, `boxVarInterval`, `boxMeanHalfWidth`,
   `boxMeanInterval`, `boxConfidenceSet`, and `convex_boxConfidenceSet`.
2. **Joint moment confidence ellipsoid**:
   `jointVarUpper`, `jointNormalizedSqErr`, `jointConfidenceSet`, and `convex_jointConfidenceSet`.
3. **Confidence-set decision rule and Theorem 1**:
   `checkpointCertifies`, `checkpointCandidate`, `checkpointRule`, and
   `theorem_one_certificate_soundness`.
4. **Gaussian and Laurent–Massart box coverage and adaptive stack coupling**:
   `measureReal_abs_sub_ge_le_of_hasLaw_gaussianReal`,
   `measureReal_sub_ge_le_of_hasLaw_chiSquaredMeasure`,
   `measureReal_const_sub_ge_le_of_hasLaw_chiSquaredMeasure`,
   `singleQuery_boxInterval_coverage`, `boxConfidenceSet_simultaneous_coverage`, and
   `adaptive_stack_boxConfidenceSet_coverage`.

## Main declarations

- `Papers.arxiv_2610_34493.boxLogTerm`, `Papers.arxiv_2610_34493.boxEps`,
  `Papers.arxiv_2610_34493.boxVarUpper`, `Papers.arxiv_2610_34493.boxVarInterval`,
  `Papers.arxiv_2610_34493.boxMeanHalfWidth`, `Papers.arxiv_2610_34493.boxMeanInterval`,
  `Papers.arxiv_2610_34493.boxConfidenceSet`,
  `Papers.arxiv_2610_34493.convex_boxConfidenceSet`.
- `Papers.arxiv_2610_34493.jointVarUpper`, `Papers.arxiv_2610_34493.jointNormalizedSqErr`,
  `Papers.arxiv_2610_34493.jointConfidenceSet`,
  `Papers.arxiv_2610_34493.convex_jointConfidenceSet`.
- `Papers.arxiv_2610_34493.checkpointCertifies`,
  `Papers.arxiv_2610_34493.checkpointCandidate`, `Papers.arxiv_2610_34493.checkpointRule`,
  `Papers.arxiv_2610_34493.theorem_one_certificate_soundness`.
- `Papers.arxiv_2610_34493.measureReal_abs_sub_ge_le_of_hasLaw_gaussianReal`,
  `Papers.arxiv_2610_34493.measureReal_sub_ge_le_of_hasLaw_chiSquaredMeasure`,
  `Papers.arxiv_2610_34493.measureReal_const_sub_ge_le_of_hasLaw_chiSquaredMeasure`,
  `Papers.arxiv_2610_34493.singleQuery_boxInterval_coverage`,
  `Papers.arxiv_2610_34493.boxConfidenceSet_simultaneous_coverage`,
  `Papers.arxiv_2610_34493.adaptive_stack_boxConfidenceSet_coverage`,
  `Papers.arxiv_2610_34493.certificateRule_fin_two_witness`.

## Source correspondence

`main.tex` (`arXiv:2610.34493v1`):

- Section 5 (`\label{sec:algorithm}`, lines 254–346): `\label{eq:query-intervals}`, and the
  decision rule.
- Section 6 (`\label{sec:guarantees}`, lines 355–385) and Appendix A.3 (`\label{app:proof3}`,
  lines 828–840): `\label{thm:soundness}` and box/adaptive concentration guarantees.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2610_34493

/-! ### 1. Checkpoint Box Intervals and Confidence Sets -/

section BoxConfidenceSet

/-- Logarithmic union-bound threshold `L = log(4 |S| J / δ)`. -/
def boxLogTerm {Q : Type*} (S : Finset Q) (J : ℕ) (δ : ℝ) : ℝ :=
  Real.log (4 * (S.card : ℝ) * (J : ℝ) / δ)

theorem boxLogTerm_def {Q : Type*} (S : Finset Q) (J : ℕ) (δ : ℝ) :
    boxLogTerm S J δ = Real.log (4 * (S.card : ℝ) * (J : ℝ) / δ) := by
  rfl

@[simp, grind =]
theorem boxLogTerm_apply {Q : Type*} (S : Finset Q) (J : ℕ) (δ : ℝ) :
    boxLogTerm S J δ = Real.log (4 * (S.card : ℝ) * (J : ℝ) / δ) := by
  rfl

theorem boxLogTerm_nonneg {Q : Type*} (S : Finset Q) (J : ℕ) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 4 * (S.card : ℝ) * (J : ℝ)) :
    0 ≤ boxLogTerm S J δ := by
  rw [boxLogTerm_def]
  exact Real.log_nonneg ((one_le_div hδ_pos).mpr hδ_le)

/-- Sample-variance relative slack `ε_{q,j} = 2 √(L / (n - 1)) + 2 L / (n - 1)`. -/
def boxEps (L : ℝ) (n : ℕ) : ℝ :=
  2 * Real.sqrt (L / ((n : ℝ) - 1)) + 2 * L / ((n : ℝ) - 1)

theorem boxEps_def (L : ℝ) (n : ℕ) :
    boxEps L n = 2 * Real.sqrt (L / ((n : ℝ) - 1)) + 2 * L / ((n : ℝ) - 1) := by
  rfl

@[simp, grind =]
theorem boxEps_apply (L : ℝ) (n : ℕ) :
    boxEps L n = 2 * Real.sqrt (L / ((n : ℝ) - 1)) + 2 * L / ((n : ℝ) - 1) := by
  rfl

theorem boxEps_nonneg {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ boxEps L n := by
  have hk : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [boxEps_def]
  positivity

/-- Upper confidence bound `U^v_{q,j} = s_{q,j}² / (1 - ε_{q,j})` on the query variance. -/
def boxVarUpper (sSq ε : ℝ) : ℝ :=
  sSq / (1 - ε)

theorem boxVarUpper_def (sSq ε : ℝ) :
    boxVarUpper sSq ε = sSq / (1 - ε) := by
  rfl

@[simp, grind =]
theorem boxVarUpper_apply (sSq ε : ℝ) :
    boxVarUpper sSq ε = sSq / (1 - ε) := by
  rfl

/-- Query-variance confidence interval `I^v_{q,j} = [s_{q,j}² / (1 + ε_{q,j}), U^v_{q,j}]`. -/
def boxVarInterval (sSq ε : ℝ) : Set ℝ :=
  Set.Icc (sSq / (1 + ε)) (boxVarUpper sSq ε)

theorem boxVarInterval_def (sSq ε : ℝ) :
    boxVarInterval sSq ε = Set.Icc (sSq / (1 + ε)) (boxVarUpper sSq ε) := by
  rfl

@[simp, grind =]
theorem mem_boxVarInterval_iff (sSq ε v : ℝ) :
    v ∈ boxVarInterval sSq ε ↔ sSq / (1 + ε) ≤ v ∧ v ≤ boxVarUpper sSq ε :=
  Set.mem_Icc

/-- Query-mean confidence half-width `h_{q,j} = √(2 U^v_{q,j} L / n)`. -/
def boxMeanHalfWidth (U_v L : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * U_v * L / (n : ℝ))

theorem boxMeanHalfWidth_def (U_v L : ℝ) (n : ℕ) :
    boxMeanHalfWidth U_v L n = Real.sqrt (2 * U_v * L / (n : ℝ)) := by
  rfl

@[simp, grind =]
theorem boxMeanHalfWidth_apply (U_v L : ℝ) (n : ℕ) :
    boxMeanHalfWidth U_v L n = Real.sqrt (2 * U_v * L / (n : ℝ)) := by
  rfl

/-- Query-mean confidence interval `I^m_{q,j} = [ȳ_{q,j} - h_{q,j}, ȳ_{q,j} + h_{q,j}]`. -/
def boxMeanInterval (ybar sSq ε L : ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc (ybar - boxMeanHalfWidth (boxVarUpper sSq ε) L n)
    (ybar + boxMeanHalfWidth (boxVarUpper sSq ε) L n)

theorem boxMeanInterval_def (ybar sSq ε L : ℝ) (n : ℕ) :
    boxMeanInterval ybar sSq ε L n =
      Set.Icc (ybar - boxMeanHalfWidth (boxVarUpper sSq ε) L n)
        (ybar + boxMeanHalfWidth (boxVarUpper sSq ε) L n) := by
  rfl

@[simp, grind =]
theorem mem_boxMeanInterval_iff (ybar sSq ε L : ℝ) (n : ℕ) (m : ℝ) :
    m ∈ boxMeanInterval ybar sSq ε L n ↔
      ybar - boxMeanHalfWidth (boxVarUpper sSq ε) L n ≤ m ∧
        m ≤ ybar + boxMeanHalfWidth (boxVarUpper sSq ε) L n :=
  Set.mem_Icc

/-- Checkpoint box confidence set `C_j`, defaulting to `Θ` when
some query `q ∈ S` fails the eligibility condition `ε_{q,j} < 1`. -/
def boxConfidenceSet {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (ybar sSq : S → ℝ) (n : S → ℕ) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :=
  @ite _ (∀ q : S, boxEps L (n q) < 1) (Classical.propDecidable _)
    {θ ∈ Θ | ∀ q : S,
      queryMean φQ θ.1 q.1 ∈ boxMeanInterval (ybar q) (sSq q) (boxEps L (n q)) L (n q) ∧
        queryVar φQ θ.2 q.1 ∈ boxVarInterval (sSq q) (boxEps L (n q))}
    Θ

theorem boxConfidenceSet_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (ybar sSq : S → ℝ) (n : S → ℕ) (L : ℝ) :
    boxConfidenceSet φQ S Θ ybar sSq n L =
      @ite _ (∀ q : S, boxEps L (n q) < 1) (Classical.propDecidable _)
        {θ ∈ Θ | ∀ q : S,
          queryMean φQ θ.1 q.1 ∈ boxMeanInterval (ybar q) (sSq q) (boxEps L (n q)) L (n q) ∧
            queryVar φQ θ.2 q.1 ∈ boxVarInterval (sSq q) (boxEps L (n q))}
        Θ := by
  rfl

theorem boxConfidenceSet_of_eligible {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (ybar sSq : S → ℝ) (n : S → ℕ) (L : ℝ)
    (helig : ∀ q : S, boxEps L (n q) < 1) :
    boxConfidenceSet φQ S Θ ybar sSq n L =
      {θ ∈ Θ | ∀ q : S,
        queryMean φQ θ.1 q.1 ∈ boxMeanInterval (ybar q) (sSq q) (boxEps L (n q)) L (n q) ∧
          queryVar φQ θ.2 q.1 ∈ boxVarInterval (sSq q) (boxEps L (n q))} :=
  (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hnot ↦ False.elim (hnot helig)

theorem boxConfidenceSet_of_not_eligible {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (ybar sSq : S → ℝ) (n : S → ℕ) (L : ℝ)
    (hnot : ¬∀ q : S, boxEps L (n q) < 1) :
    boxConfidenceSet φQ S Θ ybar sSq n L = Θ :=
  (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun helig ↦ False.elim (hnot helig)

theorem mem_boxConfidenceSet_of_eligible {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (ybar sSq : S → ℝ) (n : S → ℕ) (L : ℝ)
    (helig : ∀ q : S, boxEps L (n q) < 1)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    θ ∈ boxConfidenceSet φQ S Θ ybar sSq n L ↔
      θ ∈ Θ ∧ ∀ q : S,
        queryMean φQ θ.1 q.1 ∈ boxMeanInterval (ybar q) (sSq q) (boxEps L (n q)) L (n q) ∧
          queryVar φQ θ.2 q.1 ∈ boxVarInterval (sSq q) (boxEps L (n q)) := by
  rw [boxConfidenceSet_of_eligible φQ S Θ ybar sSq n L helig]
  rfl

private lemma convex_combination_bounds {a b x₁ x₂ lo hi : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hlo₁ : lo ≤ x₁) (hhi₁ : x₁ ≤ hi) (hlo₂ : lo ≤ x₂) (hhi₂ : x₂ ≤ hi) :
    lo ≤ a * x₁ + b * x₂ ∧ a * x₁ + b * x₂ ≤ hi := by
  constructor
  · calc lo = (a + b) * lo := by rw [hab, one_mul]
      _ = a * lo + b * lo := by ring
      _ ≤ a * x₁ + b * x₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hlo₁ ha) (mul_le_mul_of_nonneg_left hlo₂ hb)
  · calc a * x₁ + b * x₂ ≤ a * hi + b * hi :=
          add_le_add (mul_le_mul_of_nonneg_left hhi₁ ha) (mul_le_mul_of_nonneg_left hhi₂ hb)
      _ = (a + b) * hi := by ring
      _ = hi := by rw [hab, one_mul]

/-- Because `queryMean` and `queryVar` are affine in `(μ, Σ)` and intervals are convex,
`boxConfidenceSet` is convex whenever `Θ` is convex and all queries satisfy `ε_{q,j} < 1`. -/
theorem convex_boxConfidenceSet {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    (hΘ : Convex ℝ Θ) (ybar sSq : S → ℝ) (n : S → ℕ) (L : ℝ)
    (helig : ∀ q : S, boxEps L (n q) < 1) :
    Convex ℝ (boxConfidenceSet φQ S Θ ybar sSq n L) := by
  rw [boxConfidenceSet_of_eligible φQ S Θ ybar sSq n L helig]
  rintro θ₁ ⟨h₁, hq₁⟩ θ₂ ⟨h₂, hq₂⟩ a b ha hb hab
  refine ⟨hΘ h₁ h₂ ha hb hab, fun q ↦ ?_⟩
  obtain ⟨hm₁, hv₁⟩ := (mem_boxMeanInterval_iff _ _ _ _ _ _).mp (hq₁ q).1
  obtain ⟨hm₂, hv₂⟩ := (mem_boxMeanInterval_iff _ _ _ _ _ _).mp (hq₂ q).1
  obtain ⟨hvl₁, hvu₁⟩ := (mem_boxVarInterval_iff _ _ _).mp (hq₁ q).2
  obtain ⟨hvl₂, hvu₂⟩ := (mem_boxVarInterval_iff _ _ _).mp (hq₂ q).2
  have hmean : queryMean φQ (a • θ₁ + b • θ₂).1 q.1 =
      a * queryMean φQ θ₁.1 q.1 + b * queryMean φQ θ₂.1 q.1 := by
    simp only [Prod.fst_add, Prod.smul_fst, queryMean_def, projMean_add_left, projMean_smul_left]
  have hvar : queryVar φQ (a • θ₁ + b • θ₂).2 q.1 =
      a * queryVar φQ θ₁.2 q.1 + b * queryVar φQ θ₂.2 q.1 := by
    simp only [Prod.snd_add, Prod.smul_snd, queryVar_def, projVar_add, projVar_smul]
  refine ⟨(mem_boxMeanInterval_iff _ _ _ _ _ _).mpr ?_,
    (mem_boxVarInterval_iff _ _ _).mpr ?_⟩
  · rw [hmean]
    exact convex_combination_bounds ha hb hab hm₁ hv₁ hm₂ hv₂
  · rw [hvar]
    exact convex_combination_bounds ha hb hab hvl₁ hvu₁ hvl₂ hvu₂

end BoxConfidenceSet

/-! ### 2. Joint Moment Confidence Ellipsoid -/

section JointConfidenceSet

/-- Upper confidence bound `U_{q,j} = ν_{q,j} s_{q,j}² / χ²_{ν_{q,j}, a}` on the query variance
for the joint moment ellipsoid. -/
def jointVarUpper (ν sSq q_lo : ℝ) : ℝ :=
  ν * sSq / q_lo

theorem jointVarUpper_def (ν sSq q_lo : ℝ) :
    jointVarUpper ν sSq q_lo = ν * sSq / q_lo := by
  rfl

@[simp, grind =]
theorem jointVarUpper_apply (ν sSq q_lo : ℝ) :
    jointVarUpper ν sSq q_lo = ν * sSq / q_lo := by
  rfl

/-- Normalized squared moment residual `‖D_j⁻¹ (B_S(θ) - B̂_j)‖₂²`. -/
def jointNormalizedSqErr {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (ybar sSq U : S → ℝ) (n : S → ℕ)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  ∑ q : S, ((queryMean φQ θ.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) ^ 2 +
    ∑ q : S, ((queryVar φQ θ.2 q.1 - sSq q) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2

theorem jointNormalizedSqErr_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (ybar sSq U : S → ℝ) (n : S → ℕ)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    jointNormalizedSqErr φQ S ybar sSq U n θ =
      ∑ q : S, ((queryMean φQ θ.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) ^ 2 +
        ∑ q : S,
          ((queryVar φQ θ.2 q.1 - sSq q) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2 := by
  rfl

@[simp, grind =]
theorem jointNormalizedSqErr_apply {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (ybar sSq U : S → ℝ) (n : S → ℕ)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    jointNormalizedSqErr φQ S ybar sSq U n θ =
      ∑ q : S, ((queryMean φQ θ.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) ^ 2 +
        ∑ q : S,
          ((queryVar φQ θ.2 q.1 - sSq q) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2 := by
  rfl

/-- Checkpoint joint moment confidence ellipsoid `C_j^{joint}`,
defaulting to `Θ` when `eligible` fails. -/
def jointConfidenceSet {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (ybar sSq U : S → ℝ) (n : S → ℕ) (c_j : ℝ) (eligible : Prop) :
    Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :=
  @ite _ eligible (Classical.propDecidable _)
    {θ ∈ Θ | jointNormalizedSqErr φQ S ybar sSq U n θ ≤ c_j}
    Θ

theorem jointConfidenceSet_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (ybar sSq U : S → ℝ) (n : S → ℕ) (c_j : ℝ) (eligible : Prop) :
    jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible =
      @ite _ eligible (Classical.propDecidable _)
        {θ ∈ Θ | jointNormalizedSqErr φQ S ybar sSq U n θ ≤ c_j}
        Θ := by
  rfl

theorem jointConfidenceSet_of_eligible {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (ybar sSq U : S → ℝ) (n : S → ℕ) (c_j : ℝ) {eligible : Prop} (helig : eligible) :
    jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible =
      {θ ∈ Θ | jointNormalizedSqErr φQ S ybar sSq U n θ ≤ c_j} :=
  (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hnot ↦ False.elim (hnot helig)

@[simp, grind =]
theorem mem_jointConfidenceSet_of_eligible {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (ybar sSq U : S → ℝ) (n : S → ℕ) (c_j : ℝ) {eligible : Prop} (helig : eligible)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    θ ∈ jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible ↔
      θ ∈ Θ ∧ jointNormalizedSqErr φQ S ybar sSq U n θ ≤ c_j := by
  rw [jointConfidenceSet_of_eligible φQ S Θ ybar sSq U n c_j helig]
  rfl

private lemma convex_sq_combination {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hdiff : (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2
        = a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2 := by
            rw [hab, mul_one, mul_one]
      _ = a * b * (x - y) ^ 2 := by ring
  have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := by positivity
  linarith

/-- Because `jointNormalizedSqErr` is a sum of squares of affine functions of `(μ, Σ)`, the
joint moment confidence ellipsoid `jointConfidenceSet` is convex whenever `Θ` is convex. -/
theorem convex_jointConfidenceSet {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    (hΘ : Convex ℝ Θ) (ybar sSq U : S → ℝ) (n : S → ℕ) (c_j : ℝ) {eligible : Prop}
    (helig : eligible) :
    Convex ℝ (jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible) := by
  rw [jointConfidenceSet_of_eligible φQ S Θ ybar sSq U n c_j helig]
  rintro θ₁ ⟨h₁, herr₁⟩ θ₂ ⟨h₂, herr₂⟩ a b ha hb hab
  refine ⟨hΘ h₁ h₂ ha hb hab, ?_⟩
  have hterm₁ : ∀ q : S,
      ((queryMean φQ (a • θ₁ + b • θ₂).1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) ^ 2 ≤
        a * ((queryMean φQ θ₁.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) ^ 2 +
          b * ((queryMean φQ θ₂.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) ^ 2 := by
    intro q
    have haff : (queryMean φQ (a • θ₁ + b • θ₂).1 q.1 - ybar q) /
          Real.sqrt (U q / (n q : ℝ)) =
        a * ((queryMean φQ θ₁.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) +
          b * ((queryMean φQ θ₂.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) := by
      simp only [Prod.fst_add, Prod.smul_fst, queryMean_def, projMean_add_left,
        projMean_smul_left]
      calc (a * projMean θ₁.1 (φQ q.1) + b * projMean θ₂.1 (φQ q.1) - ybar q) /
            Real.sqrt (U q / (n q : ℝ))
          = (a * projMean θ₁.1 (φQ q.1) + b * projMean θ₂.1 (φQ q.1) -
              (a + b) * ybar q) / Real.sqrt (U q / (n q : ℝ)) := by rw [hab, one_mul]
        _ = a * ((projMean θ₁.1 (φQ q.1) - ybar q) / Real.sqrt (U q / (n q : ℝ))) +
              b * ((projMean θ₂.1 (φQ q.1) - ybar q) / Real.sqrt (U q / (n q : ℝ))) := by ring
    rw [haff]
    exact convex_sq_combination ha hb hab
  have hterm₂ : ∀ q : S,
      ((queryVar φQ (a • θ₁ + b • θ₂).2 q.1 - sSq q) /
          (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2 ≤
        a * ((queryVar φQ θ₁.2 q.1 - sSq q) /
            (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2 +
          b * ((queryVar φQ θ₂.2 q.1 - sSq q) /
            (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2 := by
    intro q
    have haff : (queryVar φQ (a • θ₁ + b • θ₂).2 q.1 - sSq q) /
          (U q * Real.sqrt (2 / ((n q : ℝ) - 1))) =
        a * ((queryVar φQ θ₁.2 q.1 - sSq q) /
            (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) +
          b * ((queryVar φQ θ₂.2 q.1 - sSq q) /
            (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) := by
      simp only [Prod.snd_add, Prod.smul_snd, queryVar_def, projVar_add, projVar_smul]
      calc (a * projVar θ₁.2 (φQ q.1) + b * projVar θ₂.2 (φQ q.1) - sSq q) /
            (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))
          = (a * projVar θ₁.2 (φQ q.1) + b * projVar θ₂.2 (φQ q.1) -
              (a + b) * sSq q) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1))) := by
              rw [hab, one_mul]
        _ = a * ((projVar θ₁.2 (φQ q.1) - sSq q) /
              (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) +
            b * ((projVar θ₂.2 (φQ q.1) - sSq q) /
              (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) := by ring
    rw [haff]
    exact convex_sq_combination ha hb hab
  simp only [jointNormalizedSqErr_apply] at herr₁ herr₂ ⊢
  have hcomb :
      ∑ q : S, (((queryMean φQ (a • θ₁ + b • θ₂).1 q.1 - ybar q) /
          Real.sqrt (U q / (n q : ℝ))) ^ 2 +
        ((queryVar φQ (a • θ₁ + b • θ₂).2 q.1 - sSq q) /
          (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2) ≤
      ∑ q : S,
        (a * (((queryMean φQ θ₁.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) ^ 2 +
            ((queryVar φQ θ₁.2 q.1 - sSq q) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2) +
          b * (((queryMean φQ θ₂.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) ^ 2 +
            ((queryVar φQ θ₂.2 q.1 - sSq q) / (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2)) := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    linarith [hterm₁ q, hterm₂ q]
  rw [← Finset.sum_add_distrib]
  refine hcomb.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  calc a * (∑ q : S, ((queryMean φQ θ₁.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) ^ 2 +
          ∑ q : S, ((queryVar φQ θ₁.2 q.1 - sSq q) /
            (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2) +
        b * (∑ q : S, ((queryMean φQ θ₂.1 q.1 - ybar q) / Real.sqrt (U q / (n q : ℝ))) ^ 2 +
          ∑ q : S, ((queryVar φQ θ₂.2 q.1 - sSq q) /
            (U q * Real.sqrt (2 / ((n q : ℝ) - 1)))) ^ 2)
      ≤ a * c_j + b * c_j :=
        add_le_add (mul_le_mul_of_nonneg_left herr₁ ha) (mul_le_mul_of_nonneg_left herr₂ hb)
    _ = (a + b) * c_j := by ring
    _ = c_j := by rw [hab, one_mul]

end JointConfidenceSet

/-! ### 3. Confidence-Set Decision Rule and Theorem 1 -/

section DecisionRuleAndSoundness

private lemma lt_of_lt_sInf {s : Set ℝ} {x : ℝ} (hs : 0 < sInf s) (hx : x ∈ s) : 0 < x := by
  have hbdd : BddBelow s := by
    by_contra hnb
    rw [Real.sInf_of_not_bddBelow hnb] at hs
    exact lt_irrefl 0 hs
  exact hs.trans_le (csInf_le hbdd hx)

/-- Single-checkpoint certification predicate: candidate `x : Fin K`
is certified when the checkpoint is eligible, the confidence set `H` is nonempty, and every
competitor `z ≠ x` has strictly positive contrast lower bound `0 < lowerBound x z`. -/
def checkpointCertifies {M K : ℕ}
    (H : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (eligible : Prop) (lowerBound : Fin K → Fin K → ℝ) (x : Fin K) : Prop :=
  eligible ∧ H.Nonempty ∧ ∀ z : Fin K, z ≠ x → 0 < lowerBound x z

theorem checkpointCertifies_def {M K : ℕ}
    (H : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (eligible : Prop) (lowerBound : Fin K → Fin K → ℝ) (x : Fin K) :
    checkpointCertifies H eligible lowerBound x =
      (eligible ∧ H.Nonempty ∧ ∀ z : Fin K, z ≠ x → 0 < lowerBound x z) := by
  rfl

@[simp, grind =]
theorem checkpointCertifies_iff {M K : ℕ}
    (H : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (eligible : Prop) (lowerBound : Fin K → Fin K → ℝ) (x : Fin K) :
    checkpointCertifies H eligible lowerBound x ↔
      eligible ∧ H.Nonempty ∧ ∀ z : Fin K, z ≠ x → 0 < lowerBound x z := by
  rfl

/-- Candidate selected at a single checkpoint: returns the first
`x : Fin K` in `List.finRange K` satisfying `checkpointCertifies`, or `none` if none passes. -/
def checkpointCandidate {M K : ℕ}
    (H : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (eligible : Prop) (lowerBound : Fin K → Fin K → ℝ) : Option (Fin K) :=
  (List.finRange K).find? fun x : Fin K ↦
    @decide (checkpointCertifies H eligible lowerBound x) (Classical.propDecidable _)

theorem checkpointCandidate_def {M K : ℕ}
    (H : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (eligible : Prop) (lowerBound : Fin K → Fin K → ℝ) :
    checkpointCandidate H eligible lowerBound =
      (List.finRange K).find? fun x : Fin K ↦
        @decide (checkpointCertifies H eligible lowerBound x) (Classical.propDecidable _) := by
  rfl

theorem checkpointCertifies_of_checkpointCandidate_eq_some {M K : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {eligible : Prop} {lowerBound : Fin K → Fin K → ℝ} {x : Fin K}
    (hcand : checkpointCandidate H eligible lowerBound = some x) :
    checkpointCertifies H eligible lowerBound x := by
  rw [checkpointCandidate_def] at hcand
  have hdec := List.find?_some (p := fun y : Fin K ↦
    @decide (checkpointCertifies H eligible lowerBound y) (Classical.propDecidable _)) hcand
  exact @of_decide_eq_true _ (Classical.propDecidable _) hdec

/-- Multi-checkpoint confidence-set decision rule: returns the
candidate certified at the earliest checkpoint `j : Fin J` where certification succeeds, or
`none` (`⊥`) if no checkpoint certifies any candidate. -/
def checkpointRule {M J K : ℕ}
    (H : Fin J → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (eligible : Fin J → Prop) (lowerBound : Fin J → Fin K → Fin K → ℝ) : Option (Fin K) :=
  (List.finRange J).findSome? fun j : Fin J ↦
    checkpointCandidate (H j) (eligible j) (lowerBound j)

theorem checkpointRule_def {M J K : ℕ}
    (H : Fin J → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (eligible : Fin J → Prop) (lowerBound : Fin J → Fin K → Fin K → ℝ) :
    checkpointRule H eligible lowerBound =
      (List.finRange J).findSome? fun j : Fin J ↦
        checkpointCandidate (H j) (eligible j) (lowerBound j) := by
  rfl

/-- Any resolved decision `some x` returned by `checkpointRule` is certified at some
checkpoint `j : Fin J` (with no earlier checkpoint certifying any candidate). -/
theorem checkpointCertifies_of_checkpointRule_eq_some {M J K : ℕ}
    {H : Fin J → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {eligible : Fin J → Prop} {lowerBound : Fin J → Fin K → Fin K → ℝ} {x : Fin K}
    (hrule : checkpointRule H eligible lowerBound = some x) :
    ∃ j : Fin J, checkpointCertifies (H j) (eligible j) (lowerBound j) x := by
  rw [checkpointRule_def, List.findSome?_eq_some_iff] at hrule
  obtain ⟨_, j, _, _, hcand, _⟩ := hrule
  exact ⟨j, checkpointCertifies_of_checkpointCandidate_eq_some hcand⟩

/-- **Theorem 1 (Certificate soundness, Appendix A.3
`\label{app:proof3}`)**: if the data-dependent confidence sets `H j ω` simultaneously cover
every `θ★ ∈ Θ` with probability at least `1 - δ` and every `lowerBound j ω x z` is a valid
lower bound on `inf_{θ ∈ H j ω} [R_θ(z) - R_θ(x)]` whenever `θ★ ∈ H j ω`, `eligible j ω`, and
`z ≠ x`, then `checkpointRule` is `δ`-correct regardless of which checkpoint first certifies. -/
theorem theorem_one_certificate_soundness {M J K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) → Measure Ω}
    (hprob : ∀ θstar, IsProbabilityMeasure (P θstar))
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {c : ℝ} {φX : Fin K → EuclideanSpace ℝ (Fin M)}
    {H : Fin J → Ω → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {eligible : Fin J → Ω → Prop}
    {lowerBound : Fin J → Ω → Fin K → Fin K → ℝ}
    {δ : ℝ}
    (hmeas : ∀ θstar ∈ Θ, MeasurableSet {ω | ∀ j : Fin J, θstar ∈ H j ω})
    (hcov : ∀ θstar ∈ Θ, 1 - δ ≤ (P θstar).real {ω | ∀ j : Fin J, θstar ∈ H j ω})
    (hlb : ∀ θstar ∈ Θ, ∀ (j : Fin J) (ω : Ω) (x z : Fin K),
      θstar ∈ H j ω → eligible j ω → z ≠ x →
        lowerBound j ω x z ≤
          sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' H j ω)) :
    IsDeltaCorrect P Θ c φX
      (fun ω ↦ checkpointRule (fun j ↦ H j ω) (fun j ↦ eligible j ω) (fun j ↦ lowerBound j ω))
      δ := by
  refine isDeltaCorrect_of_goodEvent
    (fun θstar _ ↦ by let _ := hprob θstar; infer_instance)
    (fun θstar ↦ {ω | ∀ j : Fin J, θstar ∈ H j ω})
    (fun θstar hθstar ↦ ?_) (fun θstar hθstar ω hG x hrule ↦ ?_)
  · have : IsProbabilityMeasure (P θstar) := hprob θstar
    rw [measureReal_compl (hmeas θstar hθstar), probReal_univ]
    have hG := hcov θstar hθstar
    linarith
  · obtain ⟨j, helig, _, hcert⟩ := checkpointCertifies_of_checkpointRule_eq_some hrule
    rw [mem_optimalDecisions_iff]
    intro z
    rcases eq_or_ne z x with rfl | hz
    · exact le_rfl
    · have hpos_lb : 0 < lowerBound j ω x z := hcert z hz
      have hpos_inf :
          0 < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' H j ω) :=
        hpos_lb.trans_le (hlb θstar hθstar j ω x z (hG j) helig hz)
      have hdiff : 0 < droRisk c θstar.1 θstar.2 (φX z) - droRisk c θstar.1 θstar.2 (φX x) :=
        lt_of_lt_sInf hpos_inf ⟨θstar, hG j, rfl⟩
      linarith

end DecisionRuleAndSoundness

/-! ### 4. Gaussian and Laurent–Massart Box Coverage and Adaptive Stack Coupling -/

section BoxCoverageAndAdaptiveCoupling

private lemma hasSubgaussianMGF_id_gaussianReal_zero' (v : ℝ≥0) :
    HasSubgaussianMGF id v (gaussianReal 0 v) where
  integrable_exp_mul t := by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
  mgf_le t := by simp [mgf_id_gaussianReal]

private lemma one_sub_le_of_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Set Ω} {δ : ℝ} (hGc : P.real Gᶜ ≤ δ) :
    1 - δ ≤ P.real G := by
  have huniv : P.real Set.univ ≤ P.real G + P.real Gᶜ := by
    have hsub : Set.univ ⊆ G ∪ Gᶜ := fun x _ ↦ em (x ∈ G)
    exact (measureReal_mono hsub).trans (measureReal_union_le G Gᶜ)
  rw [probReal_univ] at huniv
  linarith

/-- Two-sided Gaussian tail bound: if `Z` has law `gaussianReal m ⟨v, hv⟩` with `0 < v`, then
`P.real {ω | √(2 * v * L) ≤ |Z ω - m|} ≤ 2 * exp (-L)` for every `0 ≤ L`. -/
theorem measureReal_abs_sub_ge_le_of_hasLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {m v : ℝ} (hv_pos : 0 < v) (hZ : HasLaw Z (gaussianReal m ⟨v, hv_pos.le⟩) P)
    {L : ℝ} (hL : 0 ≤ L) :
    P.real {ω | Real.sqrt (2 * v * L) ≤ |Z ω - m|} ≤ 2 * Real.exp (-L) := by
  let v' : ℝ≥0 := ⟨v, hv_pos.le⟩
  have hsub_law : HasLaw (fun ω ↦ Z ω - m) (gaussianReal 0 v') P := by
    have hshift : HasLaw (fun x : ℝ ↦ x - m) ((gaussianReal m v').map (fun x : ℝ ↦ x - m))
        (gaussianReal m v') :=
      ⟨by fun_prop, rfl⟩
    have h1 := hshift.comp hZ
    rw [gaussianReal_map_sub_const, sub_self] at h1
    exact h1
  have hP_univ : P Set.univ = 1 := by
    calc P Set.univ = P (Z ⁻¹' Set.univ) := rfl
      _ = (P.map Z) Set.univ :=
          (Measure.map_apply_of_aemeasurable hZ.aemeasurable MeasurableSet.univ).symm
      _ = (gaussianReal m v') Set.univ := by rw [hZ.map_eq]
      _ = 1 := measure_univ
  let _ : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hsg : HasSubgaussianMGF (fun ω ↦ Z ω - m) v' P :=
    (HasSubgaussianMGF.id_map_iff hsub_law.aemeasurable).mp
      (hsub_law.map_eq ▸ hasSubgaussianMGF_id_gaussianReal_zero' v')
  set t : ℝ := Real.sqrt (2 * v * L)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have hexp_eq : -t ^ 2 / (2 * (v' : ℝ)) = -L := by
    have hsq : t ^ 2 = 2 * v * L := Real.sq_sqrt (by positivity)
    change -t ^ 2 / (2 * v) = -L
    rw [hsq]
    field_simp [hv_pos.ne']
  have hpos_tail : P.real {ω | t ≤ Z ω - m} ≤ Real.exp (-L) :=
    (hsg.measure_ge_le ht_nonneg).trans_eq (by rw [hexp_eq])
  have hneg_tail : P.real {ω | t ≤ -(Z ω - m)} ≤ Real.exp (-L) :=
    (hsg.neg.measure_ge_le ht_nonneg).trans_eq (by rw [hexp_eq])
  have hsub : {ω | t ≤ |Z ω - m|} ⊆ {ω | t ≤ Z ω - m} ∪ {ω | t ≤ -(Z ω - m)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    exact (le_abs.mp hω).elim Or.inl Or.inr
  calc P.real {ω | t ≤ |Z ω - m|}
      ≤ P.real ({ω | t ≤ Z ω - m} ∪ {ω | t ≤ -(Z ω - m)}) := measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ Z ω - m} + P.real {ω | t ≤ -(Z ω - m)} := measureReal_union_le _ _
    _ ≤ Real.exp (-L) + Real.exp (-L) := add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-L) := by ring

/-- Upper Laurent–Massart chi-square tail bound: for `H` distributed as
`chiSquaredMeasure k` (`0 < k`), `P.real {ω | 2 * √(k * L) + 2 * L ≤ H ω - k} ≤ exp (-L)` for
every `0 ≤ L`. -/
theorem measureReal_sub_ge_le_of_hasLaw_chiSquaredMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → ℝ}
    {k : ℝ} (hk : 0 < k) (hH : HasLaw H (chiSquaredMeasure k) P)
    {L : ℝ} (hL : 0 ≤ L) :
    P.real {ω | 2 * Real.sqrt (k * L) + 2 * L ≤ H ω - k} ≤ Real.exp (-L) := by
  let a : ℝ≥0 := ⟨k / 2, by positivity⟩
  let r : ℝ≥0 := ⟨1 / 2, by positivity⟩
  have ha : 0 < a := by exact_mod_cast half_pos hk
  have hr : 0 < r := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have hsubG := hasSubGammaMGF_sub_gammaMeasure ha hr
  have hq := hsubG.measureReal_ge_quantile_le (Or.inr (by positivity)) hL
  have har : (a : ℝ) / (r : ℝ) = k := by
    change (k / 2) / (1 / 2) = k
    ring
  have har2 : ((a / r ^ 2 : ℝ≥0) : ℝ) = 2 * k := by
    change (k / 2) / (1 / 2) ^ 2 = 2 * k
    ring
  have h1r : ((1 / r : ℝ≥0) : ℝ) = 2 := by
    change 1 / (1 / 2 : ℝ) = 2
    norm_num
  have hsqrt : Real.sqrt (2 * (2 * k) * L) = 2 * Real.sqrt (k * L) := by
    rw [show 2 * (2 * k) * L = 2 ^ 2 * (k * L) by ring,
      Real.sqrt_mul (by norm_num) (k * L), Real.sqrt_sq (by norm_num)]
  have hγ : gammaMeasure a r = chiSquaredMeasure k :=
    (chiSquaredMeasure_eq_gammaMeasure hk).symm
  rw [har, har2, h1r, hsqrt, hγ, ← hH.map_eq] at hq
  have hmeas : MeasurableSet {x : ℝ | 2 * Real.sqrt (k * L) + 2 * L ≤ x - k} :=
    measurableSet_le measurable_const (measurable_id.sub measurable_const)
  rwa [Measure.real_def, Measure.map_apply_of_aemeasurable hH.aemeasurable hmeas] at hq

/-- Lower Laurent–Massart chi-square tail bound: for `H` distributed as
`chiSquaredMeasure k` (`0 < k`), `P.real {ω | 2 * √(k * L) ≤ k - H ω} ≤ exp (-L)` for every
`0 ≤ L`. -/
theorem measureReal_const_sub_ge_le_of_hasLaw_chiSquaredMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → ℝ}
    {k : ℝ} (hk : 0 < k) (hH : HasLaw H (chiSquaredMeasure k) P)
    {L : ℝ} (hL : 0 ≤ L) :
    P.real {ω | 2 * Real.sqrt (k * L) ≤ k - H ω} ≤ Real.exp (-L) := by
  let a : ℝ≥0 := ⟨k / 2, by positivity⟩
  let r : ℝ≥0 := ⟨1 / 2, by positivity⟩
  have ha : 0 < a := by exact_mod_cast half_pos hk
  have hr : 0 < r := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have hsubG := hasSubGammaMGF_const_sub_gammaMeasure ha hr
  have hq := hsubG.measureReal_ge_quantile_le (Or.inl (by positivity)) hL
  have har : (a : ℝ) / (r : ℝ) = k := by
    change (k / 2) / (1 / 2) = k
    ring
  have har2 : ((a / r ^ 2 : ℝ≥0) : ℝ) = 2 * k := by
    change (k / 2) / (1 / 2) ^ 2 = 2 * k
    ring
  have hsqrt : Real.sqrt (2 * (2 * k) * L) = 2 * Real.sqrt (k * L) := by
    rw [show 2 * (2 * k) * L = 2 ^ 2 * (k * L) by ring,
      Real.sqrt_mul (by norm_num) (k * L), Real.sqrt_sq (by norm_num)]
  have hγ : gammaMeasure a r = chiSquaredMeasure k :=
    (chiSquaredMeasure_eq_gammaMeasure hk).symm
  rw [har, har2, NNReal.coe_zero, zero_mul, add_zero, hsqrt, hγ, ← hH.map_eq] at hq
  have hmeas : MeasurableSet {x : ℝ | 2 * Real.sqrt (k * L) ≤ k - x} :=
    measurableSet_le measurable_const (measurable_const.sub measurable_id)
  rwa [Measure.real_def, Measure.map_apply_of_aemeasurable hH.aemeasurable hmeas] at hq

private lemma singleQuery_boxInterval_compl_le {M : ℕ} {Q Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (q : Q)
    {n : ℕ} (hn : 2 ≤ n) {Y : Fin n → Ω → ℝ}
    (hind : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (queryLaw φQ θstar.1 θstar.2 q) P)
    (hv : 0 < queryVar φQ θstar.2 q) {L : ℝ} (hL : 0 ≤ L) (heps : boxEps L n < 1) :
    P.real {ω |
      let ybar := sampleMean (fun i : Fin n ↦ Y i ω)
      let sSq := sampleSumSqDev (fun i : Fin n ↦ Y i ω) / ((n : ℝ) - 1)
      queryMean φQ θstar.1 q ∈ boxMeanInterval ybar sSq (boxEps L n) L n ∧
        queryVar φQ θstar.2 q ∈ boxVarInterval sSq (boxEps L n)}ᶜ ≤ 4 * Real.exp (-L) := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let m : ℝ := queryMean φQ θstar.1 q
  let v : ℝ := queryVar φQ θstar.2 q
  let σ : ℝ := Real.sqrt v
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv.le
  have hnn : v.toNNReal = ⟨σ ^ 2, sq_nonneg σ⟩ := by
    ext
    rw [Real.coe_toNNReal v hv.le]
    exact hσ_sq.symm
  have hY' : ∀ i : Fin n, HasLaw (Y i) (gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    intro i
    have hi := hY i
    rw [queryLaw_def, projLaw_def, ← queryMean_def, ← queryVar_def] at hi
    dsimp only [m, v]
    rwa [hnn] at hi
  have hcochran := hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun_fin (by omega : 0 < n) hσ hind hY'
  have hvn_eq : (⟨σ ^ 2 / (n : ℝ), by positivity⟩ : ℝ≥0) = ⟨v / (n : ℝ), by positivity⟩ := by
    ext
    simp [hσ_sq]
  rw [hvn_eq] at hcochran
  let k : ℝ := (n : ℝ) - 1
  have hk_pos : 0 < k := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [k]
    linarith
  have : IsProbabilityMeasure (chiSquaredMeasure ((n : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  have : IsProbabilityMeasure (gaussianReal m ⟨v / (n : ℝ), by positivity⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hmean_law : HasLaw (fun ω ↦ sampleMean (fun i : Fin n ↦ Y i ω))
      (gaussianReal m ⟨v / (n : ℝ), by positivity⟩) P := by
    have hfst : HasLaw Prod.fst
        (((gaussianReal m ⟨v / (n : ℝ), by positivity⟩).prod
          (chiSquaredMeasure ((n : ℝ) - 1))).fst)
        ((gaussianReal m ⟨v / (n : ℝ), by positivity⟩).prod (chiSquaredMeasure ((n : ℝ) - 1))) :=
      ⟨by fun_prop, rfl⟩
    have hcomp := hfst.comp hcochran
    rw [Measure.fst_prod] at hcomp
    exact hcomp
  have hchi_law : HasLaw (fun ω ↦ sampleSumSqDev (fun i : Fin n ↦ Y i ω) / v)
      (chiSquaredMeasure ((n : ℝ) - 1)) P := by
    have hsnd : HasLaw Prod.snd
        (((gaussianReal m ⟨v / (n : ℝ), by positivity⟩).prod
          (chiSquaredMeasure ((n : ℝ) - 1))).snd)
        ((gaussianReal m ⟨v / (n : ℝ), by positivity⟩).prod (chiSquaredMeasure ((n : ℝ) - 1))) :=
      ⟨by fun_prop, rfl⟩
    have hcomp := hsnd.comp hcochran
    rw [Measure.snd_prod] at hcomp
    simpa only [Function.comp_def, hσ_sq] using hcomp
  let E_mean : Set Ω :=
    {ω | Real.sqrt (2 * (v / (n : ℝ)) * L) ≤ |sampleMean (fun i : Fin n ↦ Y i ω) - m|}
  let E_hi : Set Ω :=
    {ω | 2 * Real.sqrt (k * L) + 2 * L ≤ sampleSumSqDev (fun i : Fin n ↦ Y i ω) / v - k}
  let E_lo : Set Ω :=
    {ω | 2 * Real.sqrt (k * L) ≤ k - sampleSumSqDev (fun i : Fin n ↦ Y i ω) / v}
  have hP_mean : P.real E_mean ≤ 2 * Real.exp (-L) :=
    measureReal_abs_sub_ge_le_of_hasLaw_gaussianReal (by positivity) hmean_law hL
  have hP_hi : P.real E_hi ≤ Real.exp (-L) :=
    measureReal_sub_ge_le_of_hasLaw_chiSquaredMeasure hk_pos hchi_law hL
  have hP_lo : P.real E_lo ≤ Real.exp (-L) :=
    measureReal_const_sub_ge_le_of_hasLaw_chiSquaredMeasure hk_pos hchi_law hL
  let G : Set Ω := {ω |
    let ybar := sampleMean (fun i : Fin n ↦ Y i ω)
    let sSq := sampleSumSqDev (fun i : Fin n ↦ Y i ω) / ((n : ℝ) - 1)
    queryMean φQ θstar.1 q ∈ boxMeanInterval ybar sSq (boxEps L n) L n ∧
      queryVar φQ θstar.2 q ∈ boxVarInterval sSq (boxEps L n)}
  have hsub : Gᶜ ⊆ E_mean ∪ E_hi ∪ E_lo := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨hnot_mean, hnot_hi⟩, hnot_lo⟩ := hnot
    have hlt_mean : |sampleMean (fun i : Fin n ↦ Y i ω) - m| < Real.sqrt (2 * (v / (n : ℝ)) * L) :=
      not_le.mp hnot_mean
    have hlt_hi : sampleSumSqDev (fun i : Fin n ↦ Y i ω) / v - k < 2 * Real.sqrt (k * L) + 2 * L :=
      not_le.mp hnot_hi
    have hlt_lo : k - sampleSumSqDev (fun i : Fin n ↦ Y i ω) / v < 2 * Real.sqrt (k * L) :=
      not_le.mp hnot_lo
    let ε : ℝ := boxEps L n
    have heps_nonneg : 0 ≤ ε := boxEps_nonneg hL (by omega)
    have hsqrt_div : Real.sqrt (L / k) = Real.sqrt (k * L) / k := by
      have hsq : (Real.sqrt (k * L) / k) ^ 2 = L / k := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp [hk_pos.ne']
      rw [← hsq, Real.sqrt_sq (by positivity)]
    have heps_mul_k : ε * k = 2 * Real.sqrt (k * L) + 2 * L := by
      dsimp [ε, k]
      rw [boxEps_def]
      change (2 * Real.sqrt (L / k) + 2 * L / k) * k = 2 * Real.sqrt (k * L) + 2 * L
      rw [hsqrt_div]
      field_simp [hk_pos.ne']
    let Hω : ℝ := sampleSumSqDev (fun i : Fin n ↦ Y i ω) / v
    let sSqω : ℝ := sampleSumSqDev (fun i : Fin n ↦ Y i ω) / k
    have hsSq_eq : sSqω = v * Hω / k := by
      dsimp [sSqω, Hω]
      rw [mul_div_cancel₀ _ hv.ne']
    have hH_upper : Hω ≤ (1 + ε) * k := by
      dsimp [Hω] at hlt_hi ⊢
      linarith
    have hH_lower : (1 - ε) * k ≤ Hω := by
      dsimp [Hω] at hlt_lo ⊢
      linarith
    have hv_lower : sSqω / (1 + ε) ≤ v := by
      have h1 : sSqω ≤ v * (1 + ε) := by
        rw [hsSq_eq, div_le_iff₀ hk_pos]
        calc v * Hω ≤ v * ((1 + ε) * k) := mul_le_mul_of_nonneg_left hH_upper hv.le
          _ = v * (1 + ε) * k := by ring
      exact (div_le_iff₀ (by linarith)).mpr h1
    have hv_upper : v ≤ boxVarUpper sSqω ε := by
      have h1 : v * (1 - ε) ≤ sSqω := by
        rw [hsSq_eq, le_div_iff₀ hk_pos]
        calc v * (1 - ε) * k = v * ((1 - ε) * k) := by ring
          _ ≤ v * Hω := mul_le_mul_of_nonneg_left hH_lower hv.le
      rw [boxVarUpper_def]
      exact (le_div_iff₀ (by linarith)).mpr h1
    have hvar_mem : queryVar φQ θstar.2 q ∈ boxVarInterval sSqω ε :=
      (mem_boxVarInterval_iff sSqω ε v).mpr ⟨hv_lower, hv_upper⟩
    have hn_pos : (0 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hhw : Real.sqrt (2 * (v / (n : ℝ)) * L) ≤
        boxMeanHalfWidth (boxVarUpper sSqω ε) L n := by
      rw [boxMeanHalfWidth_def]
      refine Real.sqrt_le_sqrt ?_
      rw [show 2 * (v / (n : ℝ)) * L = 2 * v * L / (n : ℝ) by ring]
      gcongr
    have habs_le : |sampleMean (fun i : Fin n ↦ Y i ω) - m| ≤
        boxMeanHalfWidth (boxVarUpper sSqω ε) L n :=
      hlt_mean.le.trans hhw
    obtain ⟨hm_lo, hm_hi⟩ := abs_sub_le_iff.mp habs_le
    have hmean_mem : queryMean φQ θstar.1 q ∈ boxMeanInterval
        (sampleMean (fun i : Fin n ↦ Y i ω)) sSqω ε L n :=
      (mem_boxMeanInterval_iff _ _ _ _ _ _).mpr ⟨by linarith, by linarith⟩
    exact hω ⟨hmean_mem, hvar_mem⟩
  calc P.real Gᶜ
      ≤ P.real (E_mean ∪ E_hi ∪ E_lo) := measureReal_mono hsub
    _ ≤ P.real (E_mean ∪ E_hi) + P.real E_lo := measureReal_union_le _ _
    _ ≤ P.real E_mean + P.real E_hi + P.real E_lo := by
        gcongr
        exact measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-L) + Real.exp (-L) + Real.exp (-L) :=
        add_le_add (add_le_add hP_mean hP_hi) hP_lo
    _ = 4 * Real.exp (-L) := by ring

/-- Single-query, single-checkpoint box interval coverage: for `n ≥ 2`
independent observations drawn from `queryLaw φQ θstar.1 θstar.2 q` with positive query variance
`0 < queryVar φQ θstar.2 q`, `0 ≤ L`, and `boxEps L n < 1`, the joint event that
`queryMean φQ θstar.1 q ∈ boxMeanInterval ...` and `queryVar φQ θstar.2 q ∈ boxVarInterval ...`
has probability at least `1 - 4 * exp (-L)`. -/
theorem singleQuery_boxInterval_coverage {M : ℕ} {Q Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (q : Q)
    {n : ℕ} (hn : 2 ≤ n) {Y : Fin n → Ω → ℝ}
    (hind : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (queryLaw φQ θstar.1 θstar.2 q) P)
    (hv : 0 < queryVar φQ θstar.2 q) {L : ℝ} (hL : 0 ≤ L) (heps : boxEps L n < 1) :
    1 - 4 * Real.exp (-L) ≤
      P.real {ω |
        let ybar := sampleMean (fun i : Fin n ↦ Y i ω)
        let sSq := sampleSumSqDev (fun i : Fin n ↦ Y i ω) / ((n : ℝ) - 1)
        queryMean φQ θstar.1 q ∈ boxMeanInterval ybar sSq (boxEps L n) L n ∧
          queryVar φQ θstar.2 q ∈ boxVarInterval sSq (boxEps L n)} := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  exact one_sub_le_of_measureReal_compl_le
    (singleQuery_boxInterval_compl_le φQ θstar q hn hind hY hv hL heps)

/-- Multi-query, multi-checkpoint simultaneous box coverage: with
`L = boxLogTerm S J δ`, `0 < δ`, `0 < S.card`, `0 < J`, and `δ ≤ 4 * |S| * J`, the checkpoint
box confidence sets `boxConfidenceSet` simultaneously cover `θ★ ∈ Θ` across all `j : Fin J`
with probability at least `1 - δ`. -/
theorem boxConfidenceSet_simultaneous_coverage {M J : ℕ} {Q Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    {n : Fin J → S → ℕ} (hn : ∀ (j : Fin J) (q : S), 2 ≤ n j q)
    {Y : ∀ (j : Fin J) (q : S), Fin (n j q) → Ω → ℝ}
    (hind : ∀ (j : Fin J) (q : S), iIndepFun (Y j q) P)
    (hY : ∀ (j : Fin J) (q : S) (i : Fin (n j q)),
      HasLaw (Y j q i) (queryLaw φQ θstar.1 θstar.2 q.1) P)
    (hv : ∀ q : S, 0 < queryVar φQ θstar.2 q.1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hS_pos : 0 < S.card) (hJ_pos : 0 < J)
    (hδ_le : δ ≤ 4 * (S.card : ℝ) * (J : ℝ)) :
    let L := boxLogTerm S J δ
    1 - δ ≤ P.real {ω | ∀ j : Fin J,
      let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω)
      let sSq := fun q : S ↦ sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω) / ((n j q : ℝ) - 1)
      θstar ∈ boxConfidenceSet φQ S Θ ybar sSq (n j) L} := by
  intro L
  have hL_nonneg : 0 ≤ L := boxLogTerm_nonneg S J hδ_pos hδ_le
  have hS_real : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_pos
  have hJ_real : (0 : ℝ) < J := Nat.cast_pos.mpr hJ_pos
  have hexp_eq : Real.exp (-L) = δ / (4 * (S.card : ℝ) * (J : ℝ)) := by
    dsimp [L]
    rw [boxLogTerm_def, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let GoodPair : Fin J × S → Set Ω := fun p ↦ {ω |
    let ybar := sampleMean (fun i : Fin (n p.1 p.2) ↦ Y p.1 p.2 i ω)
    let sSq := sampleSumSqDev (fun i : Fin (n p.1 p.2) ↦ Y p.1 p.2 i ω) / ((n p.1 p.2 : ℝ) - 1)
    queryMean φQ θstar.1 p.2.1 ∈ boxMeanInterval ybar sSq (boxEps L (n p.1 p.2)) L (n p.1 p.2) ∧
      queryVar φQ θstar.2 p.2.1 ∈ boxVarInterval sSq (boxEps L (n p.1 p.2))}
  let Bad : Fin J × S → Set Ω := fun p ↦
    @ite _ (boxEps L (n p.1 p.2) < 1) (Classical.propDecidable _) (GoodPair p)ᶜ ∅
  have hBad_le : ∀ p : Fin J × S, P.real (Bad p) ≤ 4 * Real.exp (-L) := by
    intro p
    dsimp [Bad]
    by_cases heps : boxEps L (n p.1 p.2) < 1
    · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ False.elim (h heps)]
      exact singleQuery_boxInterval_compl_le φQ θstar p.2.1 (hn p.1 p.2) (hind p.1 p.2)
        (hY p.1 p.2) (hv p.2) hL_nonneg heps
    · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ False.elim (heps h),
        measureReal_empty]
      positivity
  let G : Set Ω := {ω | ∀ j : Fin J,
    let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω)
    let sSq := fun q : S ↦ sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω) / ((n j q : ℝ) - 1)
    θstar ∈ boxConfidenceSet φQ S Θ ybar sSq (n j) L}
  refine one_sub_le_of_measureReal_compl_le ?_
  have hsub : Gᶜ ⊆ ⋃ p : Fin J × S, Bad p := by
    intro ω hω
    change ¬∀ j : Fin J, _ at hω
    push Not at hω
    obtain ⟨j, hj⟩ := hω
    dsimp only at hj
    by_cases helig : ∀ q : S, boxEps L (n j q) < 1
    · rw [mem_boxConfidenceSet_of_eligible φQ S Θ _ _ (n j) L helig] at hj
      push Not at hj
      obtain ⟨q, hq⟩ := hj hθstar
      refine Set.mem_iUnion.mpr ⟨(j, q), ?_⟩
      dsimp [Bad]
      rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
        fun h ↦ False.elim (h (helig q))]
      exact fun hmem ↦ hq hmem.1 hmem.2
    · exact False.elim (hj (by
        rw [boxConfidenceSet_of_not_eligible φQ S Θ _ _ (n j) L helig]
        exact hθstar))
  calc P.real Gᶜ
      ≤ P.real (⋃ p : Fin J × S, Bad p) := measureReal_mono hsub
    _ ≤ ∑ p : Fin J × S, P.real (Bad p) := measureReal_iUnion_fintype_le Bad
    _ ≤ ∑ _p : Fin J × S, 4 * Real.exp (-L) := Finset.sum_le_sum fun p _ ↦ hBad_le p
    _ = ((Fintype.card (Fin J × S) : ℕ) : ℝ) * (4 * Real.exp (-L)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (J : ℝ) * (S.card : ℝ) * (4 * (δ / (4 * (S.card : ℝ) * (J : ℝ)))) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul, hexp_eq]
    _ = δ := by field_simp [hS_real.ne', hJ_real.ne']

/-- Adaptive response-stack coupling: given pregenerated independent
Gaussian response stacks `Y : S → ℕ → Ω → ℝ` such that every permitted prefix count
`n ∈ N_perm q` satisfies `2 ≤ n`, any data-dependent allocation `n_hat : S → Fin J → Ω → ℕ`
taking values in `N_perm q` enjoys simultaneous box confidence set coverage across all
checkpoints `j : Fin J` with probability at least
`1 - 4 * (∑ q : S, (N_perm q).card) * exp (-L_adapt)`. -/
theorem adaptive_stack_boxConfidenceSet_coverage {M J : ℕ} {Q Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    {Y : S → ℕ → Ω → ℝ}
    (hind : ∀ q : S, iIndepFun (Y q) P)
    (hY : ∀ (q : S) (t : ℕ), HasLaw (Y q t) (queryLaw φQ θstar.1 θstar.2 q.1) P)
    (hv : ∀ q : S, 0 < queryVar φQ θstar.2 q.1)
    {N_perm : S → Finset ℕ} (hN : ∀ (q : S) (n : ℕ), n ∈ N_perm q → 2 ≤ n)
    {L_adapt : ℝ} (hL : 0 ≤ L_adapt)
    (n_hat : S → Fin J → Ω → ℕ)
    (hn_hat : ∀ (q : S) (j : Fin J) (ω : Ω), n_hat q j ω ∈ N_perm q) :
    1 - 4 * (∑ q : S, ((N_perm q).card : ℝ)) * Real.exp (-L_adapt) ≤
      P.real {ω | ∀ j : Fin J,
        let ybar := fun q : S ↦ sampleMean (fun i : Fin (n_hat q j ω) ↦ Y q i.1 ω)
        let sSq := fun q : S ↦
          sampleSumSqDev (fun i : Fin (n_hat q j ω) ↦ Y q i.1 ω) / ((n_hat q j ω : ℝ) - 1)
        θstar ∈ boxConfidenceSet φQ S Θ ybar sSq (fun q ↦ n_hat q j ω) L_adapt} := by
  let GoodPrefix : S → ℕ → Set Ω := fun q n ↦ {ω |
    let ybar := sampleMean (fun i : Fin n ↦ Y q i.1 ω)
    let sSq := sampleSumSqDev (fun i : Fin n ↦ Y q i.1 ω) / ((n : ℝ) - 1)
    queryMean φQ θstar.1 q.1 ∈ boxMeanInterval ybar sSq (boxEps L_adapt n) L_adapt n ∧
      queryVar φQ θstar.2 q.1 ∈ boxVarInterval sSq (boxEps L_adapt n)}
  let BadPrefix : S → ℕ → Set Ω := fun q n ↦
    @ite _ (boxEps L_adapt n < 1) (Classical.propDecidable _) (GoodPrefix q n)ᶜ ∅
  have hBadPrefix_le : ∀ (q : S) (n : ℕ), n ∈ N_perm q →
      P.real (BadPrefix q n) ≤ 4 * Real.exp (-L_adapt) := by
    intro q n hn
    dsimp [BadPrefix]
    by_cases heps : boxEps L_adapt n < 1
    · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ False.elim (h heps)]
      exact singleQuery_boxInterval_compl_le φQ θstar q.1 (hN q n hn)
        ((hind q).precomp Fin.val_injective) (fun i ↦ hY q i.1) (hv q) hL heps
    · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ False.elim (heps h),
        measureReal_empty]
      positivity
  let G : Set Ω := {ω | ∀ j : Fin J,
    let ybar := fun q : S ↦ sampleMean (fun i : Fin (n_hat q j ω) ↦ Y q i.1 ω)
    let sSq := fun q : S ↦
      sampleSumSqDev (fun i : Fin (n_hat q j ω) ↦ Y q i.1 ω) / ((n_hat q j ω : ℝ) - 1)
    θstar ∈ boxConfidenceSet φQ S Θ ybar sSq (fun q ↦ n_hat q j ω) L_adapt}
  refine one_sub_le_of_measureReal_compl_le ?_
  have hsub : Gᶜ ⊆ ⋃ q : S, ⋃ n ∈ N_perm q, BadPrefix q n := by
    intro ω hω
    change ¬∀ j : Fin J, _ at hω
    push Not at hω
    obtain ⟨j, hj⟩ := hω
    dsimp only at hj
    by_cases helig : ∀ q : S, boxEps L_adapt (n_hat q j ω) < 1
    · rw [mem_boxConfidenceSet_of_eligible φQ S Θ _ _ (fun q ↦ n_hat q j ω) L_adapt helig] at hj
      push Not at hj
      obtain ⟨q, hq⟩ := hj hθstar
      refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion₂.mpr ⟨n_hat q j ω, hn_hat q j ω, ?_⟩⟩
      dsimp [BadPrefix]
      rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
        fun h ↦ False.elim (h (helig q))]
      exact fun hmem ↦ hq hmem.1 hmem.2
    · exact False.elim (hj (by
        rw [boxConfidenceSet_of_not_eligible φQ S Θ _ _ (fun q ↦ n_hat q j ω) L_adapt helig]
        exact hθstar))
  calc P.real Gᶜ
      ≤ P.real (⋃ q : S, ⋃ n ∈ N_perm q, BadPrefix q n) := measureReal_mono hsub
    _ ≤ ∑ q : S, P.real (⋃ n ∈ N_perm q, BadPrefix q n) :=
        measureReal_iUnion_fintype_le (fun q : S ↦ ⋃ n ∈ N_perm q, BadPrefix q n)
    _ ≤ ∑ q : S, ∑ n ∈ N_perm q, P.real (BadPrefix q n) :=
        Finset.sum_le_sum fun q _ ↦ measureReal_biUnion_finset_le (N_perm q) (BadPrefix q)
    _ ≤ ∑ q : S, ∑ _n ∈ N_perm q, 4 * Real.exp (-L_adapt) :=
        Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun n hn ↦ hBadPrefix_le q n hn
    _ = 4 * (∑ q : S, ((N_perm q).card : ℝ)) * Real.exp (-L_adapt) := by
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
        ring

end BoxCoverageAndAdaptiveCoupling

/-! ### 5. Concrete Non-Vacuity Witness -/

section ConcreteNonVacuityWitness

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness verifying joint consistency of `boxLogTerm`,
`boxEps`, `boxConfidenceSet`, `jointConfidenceSet`, `checkpointCertifies`, `checkpointRule`,
and `theorem_one_certificate_soundness` on a non-degenerate two-decision Gaussian model with
`δ = 0`. -/
theorem certificateRule_fin_two_witness :
    let μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let S : Finset (Fin 2) := Finset.univ
    let L : ℝ := boxLogTerm S 1 1
    let ybar : S → ℝ := fun q ↦ queryMean φ μ q.1
    let sSq : S → ℝ := fun q ↦ queryVar φ S₀ q.1
    let n : S → ℕ := fun _ ↦ 100
    let lb : Fin 2 → Fin 2 → ℝ := fun x z ↦ if x = 0 ∧ z = 1 then 1 / 2 else -1
    (∀ q : S, boxEps L (n q) < 1) ∧
      (μ, S₀) ∈ boxConfidenceSet φ S Set.univ ybar sSq n L ∧
      (μ, S₀) ∈ jointConfidenceSet φ S Set.univ ybar sSq (fun _ ↦ 1) n 1 True ∧
      checkpointRule (fun _ : Fin 1 ↦ boxConfidenceSet φ S Set.univ ybar sSq n L)
        (fun _ : Fin 1 ↦ ∀ q : S, boxEps L (n q) < 1) (fun _ : Fin 1 ↦ lb) = some 0 ∧
      IsDeltaCorrect (fun θ ↦ multivariateGaussian θ.1 θ.2) {(μ, S₀)} 1 φ
        (fun _ ↦ checkpointRule (fun _ : Fin 1 ↦ boxConfidenceSet φ S Set.univ ybar sSq n L)
          (fun _ : Fin 1 ↦ ∀ q : S, boxEps L (n q) < 1) (fun _ : Fin 1 ↦ lb)) 0 := by
  intro μ S₀ φ S L ybar sSq n lb
  have hScard : (S.card : ℝ) = 2 := by
    simp [S]
  have hL_nonneg : 0 ≤ L := by
    apply boxLogTerm_nonneg S 1 zero_lt_one
    rw [hScard]
    norm_num
  have hL_lt : L < 4 := by
    dsimp [L]
    rw [boxLogTerm_def, hScard]
    have h8 : (4 * (2 : ℝ) * (1 : ℝ) / 1) < Real.exp 4 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc 4 * (2 : ℝ) * (1 : ℝ) / 1 = 8 := by norm_num
        _ < (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := by gcongr
        _ = Real.exp 4 := by
            rw [← Real.exp_nat_mul]
            norm_num
    rw [Nat.cast_one]
    exact (Real.log_lt_log (by norm_num) h8).trans_eq (Real.log_exp 4)
  have helig : ∀ q : S, boxEps L (n q) < 1 := by
    intro q
    rw [boxEps_def]
    have hn_eq : ((n q : ℝ) - 1) = 99 := by
      dsimp [n]
      norm_num
    rw [hn_eq]
    have hdiv_lt : L / 99 < 1 / 16 := by linarith
    have hsqrt_lt : Real.sqrt (L / 99) < 1 / 4 := by
      rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by positivity) hdiv_lt
    linarith
  have hbox_mem : (μ, S₀) ∈ boxConfidenceSet φ S Set.univ ybar sSq n L := by
    rw [mem_boxConfidenceSet_of_eligible φ S Set.univ ybar sSq n L helig]
    refine ⟨Set.mem_univ _, fun q ↦ ⟨?_, ?_⟩⟩
    · rw [mem_boxMeanInterval_iff]
      have hhw : 0 ≤ boxMeanHalfWidth (boxVarUpper (sSq q) (boxEps L (n q))) L (n q) := by
        rw [boxMeanHalfWidth_def]
        exact Real.sqrt_nonneg _
      dsimp [ybar]
      constructor <;> linarith
    · rw [mem_boxVarInterval_iff]
      have hsSq_pos : 0 < sSq q := by
        rcases q with ⟨q, _⟩
        fin_cases q <;> simp [sSq, queryVar_apply, φ, S₀]
      have heps_nonneg : 0 ≤ boxEps L (n q) := boxEps_nonneg hL_nonneg (by dsimp [n]; omega)
      have heps_lt : boxEps L (n q) < 1 := helig q
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ (by linarith)]
        nlinarith
      · rw [boxVarUpper_def, le_div_iff₀ (by linarith)]
        nlinarith
  have hjoint_mem : (μ, S₀) ∈ jointConfidenceSet φ S Set.univ ybar sSq (fun _ ↦ 1) n 1 True := by
    rw [mem_jointConfidenceSet_of_eligible φ S Set.univ ybar sSq (fun _ ↦ 1) n 1 trivial]
    refine ⟨Set.mem_univ _, ?_⟩
    simp [jointNormalizedSqErr_apply, ybar, sSq]
  have hcert0 : checkpointCertifies (boxConfidenceSet φ S Set.univ ybar sSq n L)
      (∀ q : S, boxEps L (n q) < 1) lb 0 := by
    refine ⟨helig, ⟨(μ, S₀), hbox_mem⟩, fun z hz ↦ ?_⟩
    fin_cases z
    · exact absurd rfl hz
    · simp [lb]
  have hrule : checkpointRule (fun _ : Fin 1 ↦ boxConfidenceSet φ S Set.univ ybar sSq n L)
      (fun _ : Fin 1 ↦ ∀ q : S, boxEps L (n q) < 1) (fun _ : Fin 1 ↦ lb) = some 0 := by
    rw [checkpointRule_def, List.finRange_succ, List.finRange_zero]
    simp only [List.map_nil, List.findSome?_cons]
    have hcand0 : checkpointCandidate (boxConfidenceSet φ S Set.univ ybar sSq n L)
        (∀ q : S, boxEps L (n q) < 1) lb = some 0 := by
      rw [checkpointCandidate_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]
      simp only [List.map_cons, List.map_nil, List.find?_cons]
      rw [(@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hcert0]
    rw [hcand0]
  refine ⟨helig, hbox_mem, hjoint_mem, hrule, ?_⟩
  have hrule_sing :
      checkpointRule (fun _ : Fin 1 ↦ ({(μ, S₀)} :
          Set (EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ)))
        (fun _ : Fin 1 ↦ ∀ q : S, boxEps L (n q) < 1) (fun _ : Fin 1 ↦ lb) = some 0 := by
    rw [checkpointRule_def, List.finRange_succ, List.finRange_zero]
    simp only [List.map_nil, List.findSome?_cons]
    have hcand0 : checkpointCandidate ({(μ, S₀)} :
        Set (EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ))
        (∀ q : S, boxEps L (n q) < 1) lb = some 0 := by
      rw [checkpointCandidate_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]
      simp only [List.map_cons, List.map_nil, List.find?_cons]
      have hcert0' : checkpointCertifies ({(μ, S₀)} :
          Set (EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ))
          (∀ q : S, boxEps L (n q) < 1) lb 0 := by
        refine ⟨helig, Set.singleton_nonempty _, fun z hz ↦ ?_⟩
        fin_cases z
        · exact absurd rfl hz
        · simp [lb]
      rw [(@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hcert0']
    rw [hcand0]
  have hdelta := theorem_one_certificate_soundness
    (P := fun θ : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ ↦
      multivariateGaussian θ.1 θ.2)
    (Θ := {(μ, S₀)}) (c := 1) (φX := φ)
    (H := fun (_ : Fin 1) (_ : EuclideanSpace ℝ (Fin 2)) ↦ {(μ, S₀)})
    (eligible := fun (_ : Fin 1) (_ : EuclideanSpace ℝ (Fin 2)) ↦ ∀ q : S, boxEps L (n q) < 1)
    (lowerBound := fun (_ : Fin 1) (_ : EuclideanSpace ℝ (Fin 2)) ↦ lb)
    (δ := 0)
    (fun θ ↦ inferInstance)
    (fun θstar _ ↦ by
      by_cases h : θstar ∈ ({(μ, S₀)} :
          Set (EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ)) <;> simp [h])
    (fun θstar hθstar ↦ ?_)
    (fun θstar hθstar j _ x z hmem _ hne ↦ ?_)
  · simpa only [hrule_sing, hrule] using hdelta
  · rw [Set.mem_singleton_iff] at hθstar
    subst hθstar
    have huniv : {ω : EuclideanSpace ℝ (Fin 2) |
        ∀ _ : Fin 1, (μ, S₀) ∈ ({(μ, S₀)} :
          Set (EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ))} = Set.univ := by
      ext ω
      simp
    rw [huniv, probReal_univ]
    norm_num
  · rw [Set.mem_singleton_iff] at hθstar
    subst hθstar
    rw [Set.image_singleton, csInf_singleton]
    have h0 : droRisk 1 μ S₀ (φ 0) = 1 := by
      rw [droRisk_def, ← queryMean_def, ← queryVar_def]
      have hm0 : queryMean φ μ 0 = 0 := by
        simp only [queryMean_apply, φ, μ]
        rw [EuclideanSpace.inner_single_left]
        simp
      have hv0 : queryVar φ S₀ 0 = 1 := by
        simp [queryVar_apply, φ, S₀]
      rw [hm0, hv0]
      norm_num
    have h1 : droRisk 1 μ S₀ (φ 1) = 2 := by
      rw [droRisk_def]
      have hm1 : projMean μ (φ 1) = 1 := by
        simp only [projMean_apply, φ, μ]
        rw [EuclideanSpace.inner_single_left]
        simp
      have hv1 : projVar S₀ (φ 1) = 1 := by
        simp [projVar_apply, φ, S₀]
      rw [hm1, hv1]
      norm_num
    fin_cases x <;> fin_cases z
    · exact absurd rfl hne
    · change lb 0 1 ≤ droRisk 1 μ S₀ (φ 1) - droRisk 1 μ S₀ (φ 0)
      rw [h0, h1]
      simp only [lb]
      norm_num
    · change lb 1 0 ≤ droRisk 1 μ S₀ (φ 0) - droRisk 1 μ S₀ (φ 1)
      rw [h0, h1]
      simp only [lb]
      norm_num
    · exact absurd rfl hne

end ConcreteNonVacuityWitness

end Papers.arxiv_2610_34493
