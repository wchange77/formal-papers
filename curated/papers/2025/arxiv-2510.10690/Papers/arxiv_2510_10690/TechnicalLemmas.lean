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

public import PaperLib.Probability.Concentration.MartingaleBernstein
public import PaperLib.Probability.Martingale.CutkoskyNormBound
public import PaperLib.Probability.Martingale.VectorVonBahr
public import PaperLib.Probability.Moments.ClippedMomentBounds
public import Papers.arxiv_2510_10690.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Appendix C Technical Lemmas for `arXiv:2510.10690`

Paper-facing bridges from the canonical `PaperLib` martingale, clipping, and concentration
libraries to the four technical lemmas in Appendix C (`main.tex:1009-1053`) of:

* Abdurakhmon Sadiev, Peter Richtárik, and Ilyas Fatkhullin,
  *Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample Complexity
  Limits*, `arXiv:2510.10690`.

## Main declarations

- **Von Bahr–Esseen `L^p` inequalities (`main.tex:1009-1019`)**:
  `von_bahr_esseen_ineq`, `von_bahr_esseen_cond_ineq`, `von_bahr_esseen_weighted_ineq`,
  `von_bahr_esseen_indep_ineq`.
- **Cutkosky–Mehta signed scalar projection (`main.tex:1022-1037`)**:
  `abs_cutkosky_weight_le`, `cutkosky_signed_sum_bound`, `cutkosky_signed_sum_bound_sharp`,
  `cutkosky_signed_sum_bound_two_mul`, `cutkosky_martingale_diff`,
  `not_cutkosky_norm_bound_with_real_sign_zero`.
- **Stopped martingale Bernstein inequality (`main.tex:1039-1045`)**:
  `martingale_bernstein_ineq`, `martingale_bernstein_ineq_condVar`,
  `martingale_bernstein_ineq_condExp`.
- **Clipped moment bounds (`main.tex:1047-1053`)**:
  `norm_clipVec_sub_expectation_le`, `norm_integral_clipVec_sub_le`,
  `integral_norm_clipVec_sub_sq_le`, `integral_norm_clipVec_sub_expectation_sq_le`,
  `clipped_moment_bounds`.

## Source correspondence

- Lemma `\label{lem:von_Bahr_inequality}` (`main.tex:1009-1019`):
  `von_bahr_esseen_ineq`, `von_bahr_esseen_cond_ineq`, `von_bahr_esseen_weighted_ineq`,
  `von_bahr_esseen_indep_ineq`.
- Lemma `\label{lem:inequlity_from_cutkosky}` (`main.tex:1022-1037`):
  `abs_cutkosky_weight_le`, `cutkosky_signed_sum_bound`, `cutkosky_signed_sum_bound_sharp`,
  `cutkosky_signed_sum_bound_two_mul`, `cutkosky_martingale_diff`,
  `not_cutkosky_norm_bound_with_real_sign_zero`.
- Lemma `\label{lem:Bernstain_inequality}` (`main.tex:1039-1045`):
  `martingale_bernstein_ineq`, `martingale_bernstein_ineq_condVar`,
  `martingale_bernstein_ineq_condExp`.
- Lemma `\label{lem:bound_variance_magnitude}` (`main.tex:1047-1053`):
  `norm_clipVec_sub_expectation_le`, `norm_integral_clipVec_sub_le`,
  `integral_norm_clipVec_sub_sq_le`, `integral_norm_clipVec_sub_expectation_sq_le`,
  `clipped_moment_bounds`.

## Formalization Notes

- In Lemma `\label{lem:inequlity_from_cutkosky}` (`main.tex:1029`), `sign(∑_{i=1}^{j-1} w_i)`
  omits the convention at `0`; using `Real.sign` (where `Real.sign 0 = 0`) makes all weights `w_j`
  vanish and falsifies the inequality (`not_cutkosky_norm_bound_with_real_sign_zero`), whereas the
  standard binary sign convention sending `0 ↦ 1`
  (`ProbabilityTheory.cutkoskySignedProjectionSeq`) makes the bound hold universally
  (`cutkosky_signed_sum_bound`).
- Minor index typos in `main.tex:1013` (`i=1,...,n` for `j`), `main.tex:1017` (`i=j` for `j=1`),
  `main.tex:1026` (`w_0 = 0` for `w_1 = 0`), `main.tex:1041` (`R^d` for `R` and `i=1` for `j=1`),
  and `main.tex:1043` (`\sigma_i^2` for `\sigma_j^2`) are formalized with consistent indices.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2510_10690

/-! ### 1. Von Bahr–Esseen `L^p` Inequalities (`lem:von_Bahr_inequality`) -/

section VonBahrEsseen

/-- Unconditional Hilbert-space von Bahr–Esseen `L^p` inequality
(`\label{lem:von_Bahr_inequality}`, `main.tex:1009-1019`) for `1 ≤ p ≤ 2` on a `σ`-finite
filtration. -/
theorem von_bahr_esseen_ineq {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ] {X : ℕ → Ω → E}
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {n : ℕ}
    (hint : ∀ j < n, Integrable (fun ω ↦ ‖X j ω‖ ^ p) μ) :
    ∫ ω, ‖∑ j ∈ Finset.range n, X j ω‖ ^ p ∂μ ≤
      2 * ∑ j ∈ Finset.range n, ∫ ω, ‖X j ω‖ ^ p ∂μ := by
  simpa only [martingaleSum_def] using
    hX.integral_norm_martingaleSum_rpow_le_of_one_le hp₁ hp₂ hint

/-- Conditional Hilbert-space von Bahr–Esseen `L^p` inequality for `1 ≤ p ≤ 2` given a
sub-`σ`-algebra `m₀ ≤ ℱ 0` on a finite measure space. -/
theorem von_bahr_esseen_cond_ineq {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {n : ℕ}
    (hint : ∀ j < n, Integrable (fun ω ↦ ‖X j ω‖ ^ p) μ)
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ ℱ 0) :
    μ[fun ω ↦ ‖∑ j ∈ Finset.range n, X j ω‖ ^ p | m₀] ≤ᵐ[μ]
      fun ω ↦ 2 * ∑ j ∈ Finset.range n, μ[fun ω' ↦ ‖X j ω'‖ ^ p | m₀] ω := by
  simpa only [martingaleSum_def] using
    hX.condExp_norm_martingaleSum_rpow_le_two_mul hp₁ hp₂ hint hm₀

/-- Deterministic-weight Hilbert-space von Bahr–Esseen `L^p` inequality for `1 ≤ p ≤ 2` on a
`σ`-finite filtration. -/
theorem von_bahr_esseen_weighted_ineq {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ] {X : ℕ → Ω → E}
    (hX : IsMartingaleDifference X ℱ μ) (w : ℕ → ℝ) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    {n : ℕ} (hint : ∀ j < n, Integrable (fun ω ↦ ‖X j ω‖ ^ p) μ) :
    ∫ ω, ‖∑ j ∈ Finset.range n, w j • X j ω‖ ^ p ∂μ ≤
      2 * ∑ j ∈ Finset.range n, |w j| ^ p * ∫ ω, ‖X j ω‖ ^ p ∂μ := by
  simpa only [weightedNoiseSum_def] using
    hX.integral_norm_weightedNoiseSum_deterministic_rpow_le w hp₁ hp₂ hint

/-- Von Bahr–Esseen `L^p` inequality (`1 ≤ p ≤ 2`) for a finite sum of independent,
zero-mean random vectors in a separable real Hilbert space. -/
theorem von_bahr_esseen_indep_ineq {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℕ → Ω → E} (h_indep : iIndepFun X μ) (h_meas : ∀ j, Measurable (X j))
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {n : ℕ}
    (hint : ∀ j < n, Integrable (fun ω ↦ ‖X j ω‖ ^ p) μ)
    (h_zero : ∀ j < n, ∫ ω, X j ω ∂μ = 0) :
    ∫ ω, ‖∑ j ∈ Finset.range n, X j ω‖ ^ p ∂μ ≤
      2 * ∑ j ∈ Finset.range n, ∫ ω, ‖X j ω‖ ^ p ∂μ := by
  let mX : ℕ → MeasurableSpace Ω := fun j ↦ MeasurableSpace.comap (X j) inferInstance
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun k ↦ ⨆ i ∈ {i : ℕ | i < k}, mX i
      mono' := fun _ _ hij ↦ iSup₂_mono' fun k hk ↦ ⟨k, lt_of_lt_of_le hk hij, le_rfl⟩
      le' := fun _ ↦ iSup₂_le fun i _ ↦ (h_meas i).comap_le }
  let X' : ℕ → Ω → E := fun j ω ↦ if j < n then X j ω else 0
  have hind : iIndep mX μ := (iIndepFun_iff_iIndep _ X μ).mp h_indep
  have hX'_md : IsMartingaleDifference X' ℱ μ := by
    refine isMartingaleDifference_iff.mpr ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk : k < n
      · have hsm : StronglyMeasurable[mX k] (X k) := (comap_measurable (X k)).stronglyMeasurable
        have hle : mX k ≤ ℱ (k + 1) := le_iSup₂ (f := fun i _ ↦ mX i) k (Nat.lt_succ_self k)
        simpa only [X', hk, ↓reduceIte] using hsm.mono hle
      · simp only [X', hk, ↓reduceIte]
        exact stronglyMeasurable_const
    · by_cases hk : k < n
      · have haesm : AEStronglyMeasurable (X k) μ :=
          (h_meas k).stronglyMeasurable.aestronglyMeasurable
        have hdom : Integrable (fun ω ↦ (1 : ℝ) + ‖X k ω‖ ^ p) μ :=
          (integrable_const (1 : ℝ)).add (hint k hk)
        have hpt : ∀ ω, ‖X k ω‖ ≤ (1 : ℝ) + ‖X k ω‖ ^ p := fun ω ↦ by
          by_cases h1 : ‖X k ω‖ ≤ 1
          · linarith [Real.rpow_nonneg (norm_nonneg (X k ω)) p]
          · have hlt : 1 < ‖X k ω‖ := not_le.mp h1
            have hrpow : ‖X k ω‖ ≤ ‖X k ω‖ ^ p := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlt.le hp₁
            linarith
        simpa only [X', hk, ↓reduceIte] using hdom.mono' haesm (ae_of_all μ hpt)
      · simp only [X', hk, ↓reduceIte]
        exact (integrable_zero Ω E μ).congr (.of_forall fun _ ↦ rfl)
    · by_cases hk : k < n
      · have hk_le : mX k ≤ mΩ := (h_meas k).comap_le
        have hdisj : Disjoint ({k} : Set ℕ) {i : ℕ | i < k} := by
          simp [Set.disjoint_singleton_left]
        have hind_k : Indep (mX k) (ℱ k) μ := by
          have hind_sup := indep_iSup_of_disjoint (fun i ↦ (h_meas i).comap_le) hind hdisj
          simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left] using hind_sup
        have hce := condExp_indep_eq hk_le (ℱ.le k)
          ((comap_measurable (X k)).stronglyMeasurable) hind_k
        have heq : X' k = X k := by ext ω; simp [X', hk]
        rw [heq]
        filter_upwards [hce] with ω hω
        simp only [Pi.zero_apply]
        rw [hω, h_zero k hk]
      · have heq : X' k = 0 := by ext ω; simp [X', hk]
        rw [heq, condExp_zero]
  have hint' : ∀ j < n, Integrable (fun ω ↦ ‖X' j ω‖ ^ p) μ := fun j hj ↦ by
    simpa only [X', hj, ↓reduceIte] using hint j hj
  have hle := hX'_md.integral_norm_martingaleSum_rpow_le_of_one_le hp₁ hp₂ hint'
  have hlhs : (fun ω ↦ ‖martingaleSum X' n ω‖ ^ p) =
      fun ω ↦ ‖∑ j ∈ Finset.range n, X j ω‖ ^ p := by
    ext ω; congr 2; rw [martingaleSum_def]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [X', Finset.mem_range.mp hj]
  have hrhs : ∑ j ∈ Finset.range n, ∫ ω, ‖X' j ω‖ ^ p ∂μ =
      ∑ j ∈ Finset.range n, ∫ ω, ‖X j ω‖ ^ p ∂μ :=
    Finset.sum_congr rfl fun j hj ↦ integral_congr_ae (ae_of_all μ fun ω ↦ by
      simp [X', Finset.mem_range.mp hj])
  simpa only [hlhs, hrhs] using hle

end VonBahrEsseen

/-! ### 2. Cutkosky–Mehta Signed Scalar Projection (`lem:inequlity_from_cutkosky`) -/

section CutkoskyBound

/-- Pointwise Cauchy–Schwarz bound for the Cutkosky–Mehta signed scalar projection weights
(`\label{lem:inequlity_from_cutkosky}`, `main.tex:1033`):
`|cutkoskySignedProjectionSeq X j| ≤ ‖X j‖`. -/
theorem abs_cutkosky_weight_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → E) (j : ℕ) :
    |cutkoskySignedProjectionSeq X j| ≤ ‖X j‖ :=
  abs_cutkoskySignedProjectionSeq_le X j

/-- Cutkosky–Mehta signed scalar projection norm bound (`\label{lem:inequlity_from_cutkosky}`,
`main.tex:1022-1037`) under the standard binary sign convention sending `0 ↦ 1`:
`‖∑ j ∈ Finset.range n, X j‖ ≤`
`|∑ j ∈ Finset.range n, w j| + √(max_{j < n} ‖X j‖² + ∑ ‖X j‖²)`. -/
theorem cutkosky_signed_sum_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → E) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, X j‖ ≤
      |∑ j ∈ Finset.range n, cutkoskySignedProjectionSeq X j| +
        Real.sqrt ((((Finset.range n).sup (fun j ↦ (‖X j‖₊ : ℝ≥0) ^ 2) : ℝ≥0) : ℝ) +
          ∑ j ∈ Finset.range n, ‖X j‖ ^ 2) :=
  norm_sum_le_abs_sum_cutkosky_add_sup X n

/-- Sharp Cutkosky–Mehta norm bound without the maximum term (`main.tex:1035`). -/
theorem cutkosky_signed_sum_bound_sharp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : ℕ → E) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, X j‖ ≤
      |∑ j ∈ Finset.range n, cutkoskySignedProjectionSeq X j| +
        Real.sqrt (∑ j ∈ Finset.range n, ‖X j‖ ^ 2) :=
  norm_sum_le_abs_sum_cutkosky X n

/-- Corollary of `cutkosky_signed_sum_bound` (`main.tex:1551, 1668`) with `√(2 * ∑ ‖X j‖²)`. -/
theorem cutkosky_signed_sum_bound_two_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : ℕ → E) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, X j‖ ≤
      |∑ j ∈ Finset.range n, cutkoskySignedProjectionSeq X j| +
        Real.sqrt (2 * ∑ j ∈ Finset.range n, ‖X j‖ ^ 2) := by
  refine (cutkosky_signed_sum_bound X n).trans ?_
  gcongr
  have hsup : (Finset.range n).sup (fun j ↦ (‖X j‖₊ : ℝ≥0) ^ 2) ≤
      ∑ j ∈ Finset.range n, (‖X j‖₊ : ℝ≥0) ^ 2 :=
    Finset.sup_le fun j hj ↦
      Finset.single_le_sum (f := fun j ↦ (‖X j‖₊ : ℝ≥0) ^ 2) (fun _ _ ↦ by positivity) hj
  have hsup_real : (((Finset.range n).sup (fun j ↦ (‖X j‖₊ : ℝ≥0) ^ 2) : ℝ≥0) : ℝ) ≤
      ∑ j ∈ Finset.range n, ‖X j‖ ^ 2 :=
    (NNReal.coe_le_coe.mpr hsup).trans_eq (by simp)
  linarith

/-- Martingale-difference preservation under the Cutkosky–Mehta signed scalar projection. -/
theorem cutkosky_martingale_diff {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {X : ℕ → Ω → E}
    (hX : IsMartingaleDifference X ℱ μ) :
    IsMartingaleDifference
      (fun j ω ↦ cutkoskySignedProjectionSeq (fun i ↦ X i ω) j) ℱ μ :=
  hX.cutkoskySignedProjectionSeq

/-- Counterexample demonstrating why `Real.sign` (for which `Real.sign 0 = 0`) cannot be used
in `\label{lem:inequlity_from_cutkosky}`: when `w_0 = 0` and `Real.sign 0 = 0`, all scalar
projections vanish and the bound fails already on `X j = (1, 0)` at `n = 3`. -/
theorem not_cutkosky_norm_bound_with_real_sign_zero :
    ¬ ∀ (X : ℕ → EuclideanSpace ℝ (Fin 2)) (wSign : ℕ → ℝ) (n : ℕ),
      (let W : ℕ → ℝ := Nat.rec 0 (fun j Wj ↦ Wj + wSign j)
      ∀ j, wSign j =
        if ∑ i ∈ Finset.range j, X i = 0 then 0
        else Real.sign (W j) *
          (⟪∑ i ∈ Finset.range j, X i, X j⟫_ℝ / ‖∑ i ∈ Finset.range j, X i‖)) →
      ‖∑ j ∈ Finset.range n, X j‖ ≤
        |∑ j ∈ Finset.range n, wSign j| +
          Real.sqrt ((((Finset.range n).sup (fun j ↦ (‖X j‖₊ : ℝ≥0) ^ 2) : ℝ≥0) : ℝ) +
            ∑ j ∈ Finset.range n, ‖X j‖ ^ 2) := by
  intro h
  obtain ⟨X, wSign, hrec, _, hgt⟩ := exists_realSign_cutkoskyNormBound_fails
  exact not_le.mpr hgt (h X wSign 3 hrec)

end CutkoskyBound

/-! ### 3. Stopped Martingale Bernstein Inequality (`lem:Bernstain_inequality`) -/

section MartingaleBernstein

/-- Discrete-time martingale Bernstein inequality (`\label{lem:Bernstain_inequality}`,
`main.tex:1039-1045`) for a real martingale-difference sequence `d` with a.s. bounded increments
`|d j ω| ≤ c` and adapted nonnegative conditional variance envelopes `v j`:
`μ.real {ω | b < |∑ j ∈ Finset.range n, d j ω| ∧ ∑ j ∈ Finset.range n, v j ω ≤ G} ≤`
`2 * Real.exp (-b ^ 2 / (2 * G + 2 * c * b / 3))`. -/
theorem martingale_bernstein_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ}
    (hd : IsMartingaleDifference d ℱ μ) {n : ℕ} {c b G : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hG : 0 < G)
    (h_bdd : ∀ j < n, ∀ᵐ ω ∂μ, |d j ω| ≤ c)
    (hv_sm : ∀ j < n, StronglyMeasurable[ℱ j] (v j))
    (hv_nn : ∀ j < n, ∀ ω, 0 ≤ v j ω)
    (hv_le : ∀ j < n, ∀ᵐ ω ∂μ, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω ≤ v j ω) :
    μ.real {ω | b < |∑ j ∈ Finset.range n, d j ω| ∧ ∑ j ∈ Finset.range n, v j ω ≤ G} ≤
      2 * Real.exp (-b ^ 2 / (2 * G + 2 * c * b / 3)) := by
  let g : ℕ → Ω → ℝ := fun j ω ↦
    if j < n then if ∑ i ∈ Finset.range (j + 1), v i ω ≤ G then 1 else 0 else 0
  have hg_sm : StronglyAdapted ℱ g := fun j ↦ by
    by_cases hj : j < n
    · simp only [g, hj, ↓reduceIte]
      have hsum_sm : StronglyMeasurable[ℱ j] (fun ω ↦ ∑ i ∈ Finset.range (j + 1), v i ω) :=
        Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
          (hv_sm i (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj)).mono
            (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      have hset : MeasurableSet[ℱ j] {ω | ∑ i ∈ Finset.range (j + 1), v i ω ≤ G} :=
        measurableSet_Iic.preimage hsum_sm.measurable
      exact StronglyMeasurable.ite hset stronglyMeasurable_const stronglyMeasurable_const
    · simp only [g, hj, ↓reduceIte]
      exact stronglyMeasurable_const
  have hg_nn : ∀ j ω, 0 ≤ g j ω := fun j ω ↦ by
    dsimp only [g]; split_ifs <;> norm_num
  have hg_le : ∀ j ω, g j ω ≤ 1 := fun j ω ↦ by
    dsimp only [g]; split_ifs <;> norm_num
  have hg_abs : ∀ j ω, |g j ω| ≤ 1 := fun j ω ↦
    abs_le.mpr ⟨by linarith [hg_nn j ω], hg_le j ω⟩
  have hg_sq : ∀ j ω, g j ω ^ 2 = g j ω := fun j ω ↦ by
    dsimp only [g]; split_ifs <;> norm_num
  have hd' : IsMartingaleDifference (fun j ω ↦ g j ω • d j ω) ℱ μ :=
    hd.smul_adapted_of_bdd hg_sm fun _ ↦ ⟨1, hg_abs _⟩
  let M : ℕ → Ω → ℝ := martingaleSum (fun j ω ↦ g j ω • d j ω)
  have hM : Martingale M ℱ μ := hd'.martingale_martingaleSum
  let v' : ℕ → Ω → ℝ := fun j ω ↦ g j ω * v j ω
  have hJ : ∀ j < n, ∀ᵐ ω ∂μ, |M (j + 1) ω - M j ω| ≤ c := fun j hj ↦ by
    filter_upwards [h_bdd j hj] with ω hω
    have hdiff : M (j + 1) ω - M j ω = g j ω * d j ω := by
      simp only [M, martingaleSum_succ, add_sub_cancel_left, smul_eq_mul]
    rw [hdiff, abs_mul]
    calc
      |g j ω| * |d j ω| ≤ 1 * c :=
        mul_le_mul (hg_abs j ω) hω (abs_nonneg _) zero_le_one
      _ = c := one_mul c
  have hv'_sm : ∀ j < n, StronglyMeasurable[ℱ j] (v' j) := fun j hj ↦
    (hg_sm j).mul (hv_sm j hj)
  have hv'_nn : ∀ j < n, ∀ ω, 0 ≤ v' j ω := fun j hj ω ↦
    mul_nonneg (hg_nn j ω) (hv_nn j hj ω)
  have hv'_le : ∀ j < n, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ (M (j + 1) ω' - M j ω') ^ 2 | ℱ j] ω ≤ v' j ω := fun j hj ↦ by
    have hdj_sq_int : Integrable (fun ω ↦ d j ω ^ 2) μ := by
      refine Integrable.of_bound
        (((hd.stronglyMeasurable_succ j).mono (ℱ.le (j + 1))).pow 2).aestronglyMeasurable
        (c ^ 2) ?_
      filter_upwards [h_bdd j hj] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    have hgdj_sq_int : Integrable (g j ^ 2 * fun ω ↦ d j ω ^ 2) μ := by
      refine Integrable.of_bound
        ((((hg_sm j).mono (ℱ.le j)).pow 2).mul
          (((hd.stronglyMeasurable_succ j).mono (ℱ.le (j + 1))).pow 2)).aestronglyMeasurable
        (c ^ 2) ?_
      filter_upwards [h_bdd j hj] with ω hω
      rw [Pi.mul_apply, Pi.pow_apply, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), hg_sq j ω]
      have hdsq : d j ω ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs (d j ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2
      exact (mul_le_of_le_one_left (sq_nonneg _) (hg_le j ω)).trans hdsq
    have hmul_eq : (fun ω' ↦ (M (j + 1) ω' - M j ω') ^ 2) =
        g j ^ 2 * fun ω' ↦ d j ω' ^ 2 := by
      ext ω'
      simp only [M, martingaleSum_succ, add_sub_cancel_left, smul_eq_mul, Pi.mul_apply,
        Pi.pow_apply, mul_pow]
    rw [hmul_eq]
    have hpull := condExp_mul_of_stronglyMeasurable_left ((hg_sm j).pow 2) hgdj_sq_int hdj_sq_int
    filter_upwards [hpull, hv_le j hj] with ω hp hle
    rw [hp, Pi.mul_apply, Pi.pow_apply, hg_sq j ω]
    exact mul_le_mul_of_nonneg_left hle (hg_nn j ω)
  have hsumV : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range n, v' j ω ≤ G := by
    refine ae_of_all μ fun ω ↦ ?_
    have hpartial : ∀ m ≤ n, ∑ j ∈ Finset.range m, v' j ω ≤ G := by
      intro m hm
      induction m with
      | zero => simpa using hG.le
      | succ k ih =>
        rw [Finset.sum_range_succ]
        by_cases hsum : ∑ i ∈ Finset.range (k + 1), v i ω ≤ G
        · calc
            (∑ j ∈ Finset.range k, v' j ω) + v' k ω
                = ∑ j ∈ Finset.range (k + 1), v' j ω := (Finset.sum_range_succ _ k).symm
            _ ≤ ∑ j ∈ Finset.range (k + 1), v j ω := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) hm
                exact mul_le_of_le_one_left (hv_nn j hjn ω) (hg_le j ω)
            _ ≤ G := hsum
        · have hgk : g k ω = 0 := by simp only [g, show k < n by omega, ↓reduceIte, hsum]
          have hvk : v' k ω = 0 := by simp [v', hgk]
          rw [hvk, add_zero]
          exact ih (Nat.le_of_succ_le hm)
    exact hpartial n le_rfl
  have hbern := hM.measureReal_exists_le_abs_sub_zero_gt_le_bernstein
    hc.le hG hb.le hJ hv'_sm hv'_nn hv'_le hsumV
  have hsub : {ω | b < |∑ j ∈ Finset.range n, d j ω| ∧ ∑ j ∈ Finset.range n, v j ω ≤ G} ⊆
      {ω | ∃ k ≤ n, b < |M k ω - M 0 ω|} := by
    rintro ω ⟨hgt, hv_sum⟩
    refine ⟨n, le_rfl, ?_⟩
    have hMn : M n ω = ∑ j ∈ Finset.range n, d j ω := by
      dsimp only [M]
      rw [martingaleSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      have hpart : ∑ i ∈ Finset.range (j + 1), v i ω ≤ G := by
        calc
          ∑ i ∈ Finset.range (j + 1), v i ω
              ≤ ∑ i ∈ Finset.range n, v i ω :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun i hi _ ↦ hv_nn i (Finset.mem_range.mp hi) ω
          _ ≤ G := hv_sum
      have hgj : g j ω = 1 := by simp only [g, hjn, ↓reduceIte, hpart]
      rw [hgj, one_smul]
    have hM0 : M 0 ω = 0 := by
      dsimp only [M]
      exact martingaleSum_zero _ ω
    rwa [hMn, hM0, sub_zero]
  refine (measureReal_mono hsub).trans (hbern.trans_eq ?_)
  congr 2
  ring

/-- Specialization of `martingale_bernstein_ineq` to the canonical nonnegative conditional
variance `fun ω ↦ max 0 (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω)`. -/
theorem martingale_bernstein_ineq_condVar {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : IsMartingaleDifference d ℱ μ) {n : ℕ} {c b G : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hG : 0 < G)
    (h_bdd : ∀ j < n, ∀ᵐ ω ∂μ, |d j ω| ≤ c) :
    μ.real {ω | b < |∑ j ∈ Finset.range n, d j ω| ∧
        ∑ j ∈ Finset.range n, max 0 (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω) ≤ G} ≤
      2 * Real.exp (-b ^ 2 / (2 * G + 2 * c * b / 3)) :=
  martingale_bernstein_ineq hd hc hb hG h_bdd
    (fun _ _ ↦ (continuous_const.max continuous_id).comp_stronglyMeasurable
      stronglyMeasurable_condExp)
    (fun _ _ _ ↦ le_max_left 0 _)
    (fun _ _ ↦ ae_of_all μ fun _ ↦ le_max_right 0 _)

/-- Form of `martingale_bernstein_ineq_condVar` using the raw conditional expectation
`μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω`. -/
theorem martingale_bernstein_ineq_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : IsMartingaleDifference d ℱ μ) {n : ℕ} {c b G : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hG : 0 < G)
    (h_bdd : ∀ j < n, ∀ᵐ ω ∂μ, |d j ω| ≤ c) :
    μ.real {ω | b < |∑ j ∈ Finset.range n, d j ω| ∧
        ∑ j ∈ Finset.range n, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω ≤ G} ≤
      2 * Real.exp (-b ^ 2 / (2 * G + 2 * c * b / 3)) := by
  have hnn : ∀ j : ℕ, ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω := fun j ↦
    condExp_nonneg (ae_of_all μ fun _ ↦ sq_nonneg _)
  have hae : ∀ᵐ ω ∂μ,
      ∑ j ∈ Finset.range n, max 0 (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω) =
        ∑ j ∈ Finset.range n, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω := by
    filter_upwards [ae_all_iff.mpr hnn] with ω hω
    exact Finset.sum_congr rfl fun j _ ↦ max_eq_right (hω j)
  have hreal_le :
      μ.real {ω | b < |∑ j ∈ Finset.range n, d j ω| ∧
          ∑ j ∈ Finset.range n, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω ≤ G} ≤
        μ.real {ω | b < |∑ j ∈ Finset.range n, d j ω| ∧
          ∑ j ∈ Finset.range n, max 0 (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω) ≤ G} := by
    refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
    filter_upwards [hae] with ω hω ⟨h1, h2⟩
    exact ⟨h1, hω.symm ▸ h2⟩
  exact hreal_le.trans (martingale_bernstein_ineq_condVar hd hc hb hG h_bdd)

end MartingaleBernstein

/-! ### 4. Clipped Moment Bounds (`lem:bound_variance_magnitude`) -/

section ClippedMoments

/-- Uniform `2 * lam` oscillation bound for `clipVec` around its expectation
(`\label{lem:bound_variance_magnitude}`, `main.tex:1049`). -/
theorem norm_clipVec_sub_expectation_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) {lam : ℝ} (hlam : 0 ≤ lam) (ω : Ω) :
    ‖clipVec lam (X ω) - ∫ ω', clipVec lam (X ω') ∂μ‖ ≤ 2 * lam := by
  simpa only [clipVec_apply] using norm_ballClip_sub_expectation_le hX hlam ω

/-- Clipped bias bound (`\label{lem:bound_variance_magnitude}`, `main.tex:1051`):
`‖∫ ω, clipVec lam (X ω) ∂μ - x‖ ≤ 2 ^ p * σ ^ p / lam ^ (p - 1)`. -/
theorem norm_integral_clipVec_sub_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Ω → E} (hX_int : Integrable X μ) {x : E} (hx : ∫ ω, X ω ∂μ = x)
    {lam σ p : ℝ} (hlam : 0 < lam) (hp₁ : 1 ≤ p) (hx_norm : ‖x‖ ≤ lam / 2)
    (hint_p : Integrable (fun ω ↦ ‖X ω - x‖ ^ p) μ)
    (h_moment : ∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p) :
    ‖∫ ω, clipVec lam (X ω) ∂μ - x‖ ≤ 2 ^ p * σ ^ p / lam ^ (p - 1) := by
  simpa only [clipVec_apply] using
    norm_integral_ballClip_sub_le hX_int hx hlam hp₁ hx_norm hint_p h_moment

/-- Uncentered MSE bound for `clipVec` (`\label{lem:bound_variance_magnitude}`, `main.tex:1051`):
`∫ ω, ‖clipVec lam (X ω) - x‖ ^ 2 ∂μ ≤ 18 * lam ^ (2 - p) * σ ^ p`. -/
theorem integral_norm_clipVec_sub_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) {x : E}
    {lam σ p : ℝ} (hlam : 0 ≤ lam) (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) (hx_norm : ‖x‖ ≤ lam / 2)
    (hint_p : Integrable (fun ω ↦ ‖X ω - x‖ ^ p) μ)
    (h_moment : ∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p) :
    ∫ ω, ‖clipVec lam (X ω) - x‖ ^ 2 ∂μ ≤ 18 * lam ^ (2 - p) * σ ^ p := by
  simpa only [clipVec_apply] using
    integral_norm_ballClip_sub_sq_le_eighteen hX hlam hp₀ hp₂ hx_norm hint_p h_moment

/-- Centered variance bound for `clipVec` (`\label{lem:bound_variance_magnitude}`,
`main.tex:1051`):
`∫ ω, ‖clipVec lam (X ω) - ∫ ω', clipVec lam (X ω') ∂μ‖ ^ 2 ∂μ ≤`
`18 * lam ^ (2 - p) * σ ^ p`. -/
theorem integral_norm_clipVec_sub_expectation_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) {x : E}
    {lam σ p : ℝ} (hlam : 0 ≤ lam) (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) (hx_norm : ‖x‖ ≤ lam / 2)
    (hint_p : Integrable (fun ω ↦ ‖X ω - x‖ ^ p) μ)
    (h_moment : ∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p) :
    ∫ ω, ‖clipVec lam (X ω) - ∫ ω', clipVec lam (X ω') ∂μ‖ ^ 2 ∂μ ≤
      18 * lam ^ (2 - p) * σ ^ p := by
  simpa only [clipVec_apply] using
    integral_norm_ballClip_sub_expectation_sq_le_eighteen hX hlam hp₀ hp₂ hx_norm hint_p h_moment

/-- Magnitude, bias, uncentered MSE, and centered variance bounds for radial vector clipping
(`\label{lem:bound_variance_magnitude}`, `main.tex:1047-1053`). -/
theorem clipped_moment_bounds {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Ω → E} (hX_int : Integrable X μ) {x : E} (hx : ∫ ω, X ω ∂μ = x)
    {lam σ p : ℝ} (hlam : 0 < lam) (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hx_norm : ‖x‖ ≤ lam / 2)
    (hint_p : Integrable (fun ω ↦ ‖X ω - x‖ ^ p) μ)
    (h_moment : ∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p) :
    (∀ ω, ‖clipVec lam (X ω) - ∫ ω', clipVec lam (X ω') ∂μ‖ ≤ 2 * lam) ∧
    ‖∫ ω, clipVec lam (X ω) ∂μ - x‖ ≤ 2 ^ p * σ ^ p / lam ^ (p - 1) ∧
    ∫ ω, ‖clipVec lam (X ω) - x‖ ^ 2 ∂μ ≤ 18 * lam ^ (2 - p) * σ ^ p ∧
    ∫ ω, ‖clipVec lam (X ω) - ∫ ω', clipVec lam (X ω') ∂μ‖ ^ 2 ∂μ ≤
      18 * lam ^ (2 - p) * σ ^ p :=
  ⟨norm_clipVec_sub_expectation_le hX_int.aestronglyMeasurable hlam.le,
    norm_integral_clipVec_sub_le hX_int hx hlam hp₁.le hx_norm hint_p h_moment,
    integral_norm_clipVec_sub_sq_le hX_int.aestronglyMeasurable hlam.le (by linarith) hp₂
      hx_norm hint_p h_moment,
    integral_norm_clipVec_sub_expectation_sq_le hX_int.aestronglyMeasurable hlam.le
      (by linarith) hp₂ hx_norm hint_p h_moment⟩

end ClippedMoments

end Papers.arxiv_2510_10690

end
