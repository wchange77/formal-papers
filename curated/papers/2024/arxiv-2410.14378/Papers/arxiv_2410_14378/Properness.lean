module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa M. Fernández-Alcalá, José D.
   Jiménez-López, Nicolas Le Bihan, Clive Cheong Took, "An Optimal Linear Fusion Estimation
   Algorithm of Reduced Dimension for T-Proper Systems with Multiple Packet Dropouts",
   arXiv:2410.14378 (v1), https://arxiv.org/abs/2410.14378, DOI:
   https://doi.org/10.3390/s23084047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14378.Augmented
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

/-!
# Second-Order Tessarine Statistics and `𝕋_k`-Properness

This module formalizes pseudo-correlation matrices, `L²` integrability of tessarine random vectors,
the Hadamard expectation identity for independent multiplicative noise, and Definition 2
(`𝕋_1`-properness, `𝕋_2`-properness, cross `𝕋_k`-properness, and joint `𝕋_k`-properness) together
with their augmented block-diagonal and real-covariance characterizations from Section 2 of
`arXiv:2410.14378v1`.

## Main declarations

- `Papers.«arxiv-2410.14378».IsL2`: square-integrability (`MemLp · 2 P`) of a tessarine random
  vector.
- `Papers.«arxiv-2410.14378».expVec`, `pseudoCorr`, `realCorr`, `realCov`: expectation, tessarine
  pseudo-correlation `Γ_{xy} = E[x yᴴ]`, real correlation, and real covariance matrices.
- `Papers.«arxiv-2410.14378».pseudoCorr_hadamard`, `pseudoCorr_sandwich_hadamard`: Hadamard-product
  expectation identities for diagonal multiplicative noise independent of tessarine signals.
- `Papers.«arxiv-2410.14378».IsT1Proper`, `IsT2Proper`, `IsCrossT1Proper`, `IsCrossT2Proper`,
  `IsJointlyT1Proper`, `IsJointlyT2Proper`: Definition 2 (`template.tex:339-356`).
- `Papers.«arxiv-2410.14378».isCrossT1Proper_iff_augVec_blockDiag`,
  `isCrossT2Proper_iff_augVec_blockDiag`: block-diagonal characterizations of `Γ_{x̄ ȳ}` used in
  Proposition 1, Remark 1, Section 3 dimension reduction, and Theorem 1.

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`).

- Pseudo autocorrelation / cross-correlation (`template.tex:296-298`): `pseudoCorr`.
- Definition 2 (`template.tex:339-356`): `IsT1Proper`, `IsT2Proper`, `IsCrossT1Proper`,
  `IsCrossT2Proper`, `IsJointlyT1Proper`, `IsJointlyT2Proper`.
- Real-to-augmented covariance relation (`template.tex:313-324`): `pseudoCorr_augVec_eq_realCorr`.
- Hadamard expectation identities (Appendix A, `template.tex:1180-1190`): `pseudoCorr_hadamard`,
  `pseudoCorr_sandwich_hadamard`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2410_14378

section NormAndL2

private lemma finite_tessarine : Module.Finite ℝ Tessarine :=
  Module.Finite.of_basis (Multicomplex.standardBasis ℝ 2)

private lemma complete_tessarine : CompleteSpace Tessarine := by
  have : Module.Finite ℝ Tessarine := finite_tessarine
  exact FiniteDimensional.completeSpace ℝ Tessarine

private lemma norm_star_tessarine (x : Tessarine) : ‖star x‖ = ‖x‖ := by
  have hsq : ‖star x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← mkTessarine_parts x, star_mkTessarine, norm_sq_tessarine, norm_sq_tessarine,
      Fin.sum_univ_four, Fin.sum_univ_four]
    simp
  nlinarith [norm_nonneg (star x), norm_nonneg x]

private lemma norm_mul_tessarine_le (x y : Tessarine) :
    ‖x * y‖ ≤ Real.sqrt 2 * ‖x‖ * ‖y‖ := by
  have hx : ‖x‖ ^ 2 = (2 : ℝ)⁻¹ * (‖Multicomplex.projℂ 1 0 x‖ ^ 2 +
      ‖Multicomplex.projℂ 1 1 x‖ ^ 2) := by
    simpa [Fin.sum_univ_two] using Multicomplex.norm_sq_eq_inv_two_pow_sum_projℂ 1 x
  have hy : ‖y‖ ^ 2 = (2 : ℝ)⁻¹ * (‖Multicomplex.projℂ 1 0 y‖ ^ 2 +
      ‖Multicomplex.projℂ 1 1 y‖ ^ 2) := by
    simpa [Fin.sum_univ_two] using Multicomplex.norm_sq_eq_inv_two_pow_sum_projℂ 1 y
  have hxy : ‖x * y‖ ^ 2 = (2 : ℝ)⁻¹ * (‖Multicomplex.projℂ 1 0 x‖ ^ 2 *
      ‖Multicomplex.projℂ 1 0 y‖ ^ 2 +
      ‖Multicomplex.projℂ 1 1 x‖ ^ 2 * ‖Multicomplex.projℂ 1 1 y‖ ^ 2) := by
    simpa [Fin.sum_univ_two, pow_one, map_mul, norm_mul, mul_pow] using
      Multicomplex.norm_sq_eq_inv_two_pow_sum_projℂ 1 (x * y)
  have hle : ‖x * y‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖ * ‖y‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hx, hy, hxy]
    have h00 : 0 ≤ ‖Multicomplex.projℂ 1 0 x‖ ^ 2 * ‖Multicomplex.projℂ 1 1 y‖ ^ 2 := by positivity
    have h10 : 0 ≤ ‖Multicomplex.projℂ 1 1 x‖ ^ 2 * ‖Multicomplex.projℂ 1 0 y‖ ^ 2 := by positivity
    linarith
  have hnonneg : 0 ≤ Real.sqrt 2 * ‖x‖ * ‖y‖ := by positivity
  nlinarith [norm_nonneg (x * y)]

private lemma norm_conjAt_tessarine (a : Fin 4) (x : Tessarine) :
    ‖conjAt a x‖ = ‖x‖ := by
  have hsq : ‖conjAt a x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← mkTessarine_parts x, conjAt_mkTessarine, norm_sq_tessarine, norm_sq_tessarine,
      Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases a <;> simp
  nlinarith [norm_nonneg (conjAt a x), norm_nonneg x]

private lemma norm_algebraMap_tessarine (r : ℝ) : ‖algebraMap ℝ Tessarine r‖ = |r| := by
  have hsq : ‖algebraMap ℝ Tessarine r‖ ^ 2 = |r| ^ 2 := by
    rw [algebraMap_eq_mkTessarine, norm_sq_tessarine, Fin.sum_univ_four]
    simp [sq_abs]
  nlinarith [norm_nonneg (algebraMap ℝ Tessarine r), abs_nonneg r]

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Entrywise square-integrability (`MemLp · 2 P`) of a tessarine random vector `X : Ω → ι → 𝕋`. -/
def IsL2 (P : Measure Ω) (X : Ω → ι → Tessarine) : Prop :=
  ∀ i : ι, MemLp (fun ω ↦ X ω i) 2 P

/-- Entrywise square-integrability of a real random vector `g : Ω → ι → ℝ`. -/
def IsRealL2 (P : Measure Ω) (g : Ω → ι → ℝ) : Prop :=
  ∀ i : ι, MemLp (fun ω ↦ g ω i) 2 P

/-- Unfolding lemma for `IsL2`. -/
lemma isL2_iff (P : Measure Ω) (X : Ω → ι → Tessarine) :
    IsL2 P X ↔ ∀ i : ι, MemLp (fun ω ↦ X ω i) 2 P := Iff.rfl

/-- Product `f ω * star (g ω)` of two `L²` tessarine random variables is integrable. -/
theorem integrable_mul_star_of_memLp {f g : Ω → Tessarine}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * star (g ω)) P := by
  have hbound : Integrable (fun ω ↦ Real.sqrt 2 * (‖f ω‖ * ‖g ω‖)) P :=
    (hf.norm.integrable_mul hg.norm).const_mul (Real.sqrt 2)
  have hmeas : AEStronglyMeasurable (fun ω ↦ f ω * star (g ω)) P :=
    continuous_mul.comp_aestronglyMeasurable₂ hf.aestronglyMeasurable
      (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  refine hbound.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  calc
    ‖f ω * star (g ω)‖ ≤ Real.sqrt 2 * ‖f ω‖ * ‖star (g ω)‖ :=
      norm_mul_tessarine_le (f ω) (star (g ω))
    _ = Real.sqrt 2 * (‖f ω‖ * ‖g ω‖) := by rw [norm_star_tessarine, mul_assoc]

/-- Any `L²` tessarine random variable has integrable squared norm. -/
theorem integrable_norm_sq_of_memLp {f : Ω → Tessarine} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  convert hf.norm.integrable_mul hf.norm using 1
  funext ω
  simp [sq]

/-- Zero vector is `L²`. -/
theorem isL2_zero : IsL2 P (fun _ (_ : ι) ↦ (0 : Tessarine)) :=
  fun _ ↦ MemLp.zero'

/-- Sum of two `L²` tessarine random vectors is `L²`. -/
theorem IsL2.add {X Y : Ω → ι → Tessarine} (hX : IsL2 P X) (hY : IsL2 P Y) :
    IsL2 P (fun ω ↦ X ω + Y ω) :=
  fun i ↦ (hX i).add (hY i)

/-- Difference of two `L²` tessarine random vectors is `L²`. -/
theorem IsL2.sub {X Y : Ω → ι → Tessarine} (hX : IsL2 P X) (hY : IsL2 P Y) :
    IsL2 P (fun ω ↦ X ω - Y ω) :=
  fun i ↦ (hX i).sub (hY i)

/-- Negation of an `L²` tessarine random vector is `L²`. -/
theorem IsL2.neg {X : Ω → ι → Tessarine} (hX : IsL2 P X) :
    IsL2 P (fun ω ↦ -X ω) :=
  fun i ↦ (hX i).neg

/-- Applying any conjugation `conjAt a` preserves `IsL2`. -/
theorem IsL2.conjAt {X : Ω → ι → Tessarine} (hX : IsL2 P X) (a : Fin 4) :
    IsL2 P (fun ω i ↦ conjAt a (X ω i)) := by
  intro i
  refine (hX i).norm.mono'
    ((continuous_conjAt a).comp_aestronglyMeasurable (hX i).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_conjAt_tessarine]

/-- Left multiplication by a deterministic tessarine scalar preserves `MemLp · 2`. -/
theorem memLp_const_mul {c : Tessarine} {f : Ω → Tessarine} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ c * f ω) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ c * f ω) P :=
    (continuous_const_mul c).comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine ((hf.norm.const_mul (Real.sqrt 2 * ‖c‖)).mono' hmeas
    (Filter.Eventually.of_forall fun ω ↦ ?_))
  calc
    ‖c * f ω‖ ≤ Real.sqrt 2 * ‖c‖ * ‖f ω‖ := norm_mul_tessarine_le c (f ω)
    _ = (Real.sqrt 2 * ‖c‖) * ‖f ω‖ := rfl

private lemma memLp_finset_sum_tessarine {s : Finset κ} {f : κ → Ω → Tessarine}
    (hf : ∀ j ∈ s, MemLp (f j) 2 P) :
    MemLp (fun ω ↦ ∑ j ∈ s, f j ω) 2 P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hjs ih =>
    simp_rw [Finset.sum_insert hjs]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))

/-- Left multiplication by a deterministic tessarine matrix preserves `IsL2`. -/
theorem IsL2.mulVec [Fintype κ] {X : Ω → κ → Tessarine} (hX : IsL2 P X)
    (A : Matrix ι κ Tessarine) :
    IsL2 P (fun ω ↦ A *ᵥ X ω) := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finset_sum_tessarine fun j _ ↦ memLp_const_mul (hX j)

/-- Augmented vector `augVec (X ω)` of an `L²` tessarine random vector is `L²`. -/
theorem IsL2.augVec {X : Ω → ι → Tessarine} (hX : IsL2 P X) :
    IsL2 P (fun ω ↦ augVec (X ω)) := by
  rintro ⟨a, i⟩
  simpa [augVec_apply] using (hX.conjAt a) i

/-- Real vector `realVec (X ω)` of an `L²` tessarine random vector is `IsRealL2`. -/
theorem IsL2.realVec {X : Ω → ι → Tessarine} (hX : IsL2 P X) :
    IsRealL2 P (fun ω ↦ realVec (X ω)) := by
  rintro ⟨ν, i⟩
  have hcont : Continuous (tessarinePart ν) := by
    have : Module.Finite ℝ Tessarine := finite_tessarine
    exact LinearMap.continuous_of_finiteDimensional (tessarinePart ν)
  refine (hX i).norm.mono' (hcont.comp_aestronglyMeasurable (hX i).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsq : (tessarinePart ν (X ω i)) ^ 2 ≤ ‖X ω i‖ ^ 2 := by
    rw [norm_sq_tessarine]
    exact Finset.single_le_sum (f := fun μ : Fin 4 ↦ (tessarinePart μ (X ω i)) ^ 2)
      (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ ν)
  have h1 : |tessarinePart ν (X ω i)| ≤ ‖X ω i‖ := by
    nlinarith [sq_abs (tessarinePart ν (X ω i)), abs_nonneg (tessarinePart ν (X ω i)),
      norm_nonneg (X ω i)]
  simpa [Real.norm_eq_abs, realVec_apply] using h1

/-- Multiplying an `L²` tessarine random vector by a bounded real random vector preserves `IsL2`. -/
theorem IsL2.smul_bounded {g : Ω → ι → ℝ} {X : Ω → ι → Tessarine}
    (hg_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ g ω i) P)
    (hg_bdd : ∀ i, ∀ᵐ ω ∂P, |g ω i| ≤ 1)
    (hX : IsL2 P X) :
    IsL2 P (fun ω i ↦ algebraMap ℝ Tessarine (g ω i) * X ω i) := by
  intro i
  have hcont : Continuous (algebraMap ℝ Tessarine) := by
    have hfun : (algebraMap ℝ Tessarine : ℝ → Tessarine) = fun r ↦ r • (1 : Tessarine) := by
      funext r; exact Algebra.algebraMap_eq_smul_one r
    rw [hfun]; fun_prop
  have hmeas : AEStronglyMeasurable (fun ω ↦ algebraMap ℝ Tessarine (g ω i) * X ω i) P :=
    continuous_mul.comp_aestronglyMeasurable₂ (hcont.comp_aestronglyMeasurable (hg_meas i))
      (hX i).aestronglyMeasurable
  refine (hX i).norm.mono' hmeas ?_
  filter_upwards [hg_bdd i] with ω hω
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hω

end NormAndL2

section PseudoCorrelation

variable {Ω ι κ μ : Type*} [MeasurableSpace Ω]

/-- Expectation `E[X]` of a tessarine random vector. -/
noncomputable def expVec (P : Measure Ω) (X : Ω → ι → Tessarine) : ι → Tessarine :=
  fun i ↦ ∫ ω, X ω i ∂P

/-- Tessarine pseudo-correlation matrix `Γ_{xy} = E[x yᴴ]`. -/
noncomputable def pseudoCorr (P : Measure Ω) (X : Ω → ι → Tessarine) (Y : Ω → κ → Tessarine) :
    Matrix ι κ Tessarine :=
  Matrix.of fun i j ↦ ∫ ω, X ω i * star (Y ω j) ∂P

/-- Real cross-correlation matrix `E[g hᵀ]` of two real random vectors. -/
noncomputable def realCorr (P : Measure Ω) (g : Ω → ι → ℝ) (h : Ω → κ → ℝ) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ∫ ω, g ω i * h ω j ∂P

/-- Real covariance matrix `Cov(g) = E[(g - E[g])(g - E[g])ᵀ]`. -/
noncomputable def realCov (P : Measure Ω) (g : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (g ω i - ∫ ω', g ω' i ∂P) * (g ω j - ∫ ω', g ω' j ∂P) ∂P

/-- Entrywise evaluation of `pseudoCorr`. -/
@[simp]
lemma pseudoCorr_apply (P : Measure Ω) (X : Ω → ι → Tessarine) (Y : Ω → κ → Tessarine)
    (i : ι) (j : κ) :
    pseudoCorr P X Y i j = ∫ ω, X ω i * star (Y ω j) ∂P := rfl

/-- Entrywise evaluation of `realCorr`. -/
@[simp]
lemma realCorr_apply (P : Measure Ω) (g : Ω → ι → ℝ) (h : Ω → κ → ℝ) (i : ι) (j : κ) :
    realCorr P g h i j = ∫ ω, g ω i * h ω j ∂P := rfl

/-- Entrywise evaluation of `realCov`. -/
@[simp]
lemma realCov_apply (P : Measure Ω) (g : Ω → ι → ℝ) (i j : ι) :
    realCov P g i j = ∫ ω, (g ω i - ∫ ω', g ω' i ∂P) * (g ω j - ∫ ω', g ω' j ∂P) ∂P := rfl

/-- Continuous `ℝ`-linear map realizing `conjAt a` on `Tessarine`. -/
private noncomputable def conjAtCLM (a : Fin 4) : Tessarine →L[ℝ] Tessarine :=
  { (conjAt a).toLinearMap with cont := continuous_conjAt a }

/-- Continuous `ℝ`-linear map realizing left multiplication by `c : Tessarine`. -/
private noncomputable def mulLeftCLM (c : Tessarine) : Tessarine →L[ℝ] Tessarine :=
  { LinearMap.mulLeft ℝ c with cont := continuous_const_mul c }

/-- Continuous `ℝ`-linear map realizing right multiplication by `c : Tessarine`. -/
private noncomputable def mulRightCLM (c : Tessarine) : Tessarine →L[ℝ] Tessarine :=
  { LinearMap.mulRight ℝ c with cont := continuous_mul_const c }

/-- Continuous `ℝ`-linear map realizing `projℂ 1 k : Tessarine → ℂ`. -/
private noncomputable def projℂCLM (k : Fin (2 ^ 1)) : Tessarine →L[ℝ] ℂ :=
  { (Multicomplex.projℂ 1 k).toLinearMap.restrictScalars ℝ with
    cont := Multicomplex.continuous_projℂ 1 k }

private lemma integrable_finset_sum_tessarine {P : Measure Ω} {s : Finset μ}
    {f : μ → Ω → Tessarine} (hf : ∀ l ∈ s, Integrable (f l) P) :
    Integrable (fun ω ↦ ∑ l ∈ s, f l ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert l s hls ih =>
    simp_rw [Finset.sum_insert hls]
    exact (hf l (Finset.mem_insert_self l s)).add
      (ih fun l' hl' ↦ hf l' (Finset.mem_insert_of_mem hl'))

private lemma integral_finset_sum_tessarine {P : Measure Ω} {s : Finset μ}
    {f : μ → Ω → Tessarine} (hf : ∀ l ∈ s, Integrable (f l) P) :
    ∫ ω, ∑ l ∈ s, f l ω ∂P = ∑ l ∈ s, ∫ ω, f l ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert l s hls ih =>
    simp_rw [Finset.sum_insert hls]
    rw [integral_add (hf l (Finset.mem_insert_self l s))
      (integrable_finset_sum_tessarine fun l' hl' ↦ hf l' (Finset.mem_insert_of_mem hl')),
      ih fun l' hl' ↦ hf l' (Finset.mem_insert_of_mem hl')]

/-- `conjAt a` commutes with Bochner integration on `Tessarine`. -/
theorem integral_conjAt (P : Measure Ω) (a : Fin 4) {f : Ω → Tessarine}
    (hf : Integrable f P) :
    ∫ ω, conjAt a (f ω) ∂P = conjAt a (∫ ω, f ω ∂P) := by
  have : CompleteSpace Tessarine := complete_tessarine
  exact (conjAtCLM a).integral_comp_comm hf

/-- `star` commutes with Bochner integration on `Tessarine`. -/
theorem integral_star_tessarine (P : Measure Ω) {f : Ω → Tessarine} (hf : Integrable f P) :
    ∫ ω, star (f ω) ∂P = star (∫ ω, f ω ∂P) := by
  simpa [conjAt_one, tConj_eq_star] using integral_conjAt P 1 hf

/-- Left multiplication by a constant commutes with Bochner integration on `Tessarine`. -/
theorem integral_const_mul_tessarine (P : Measure Ω) (c : Tessarine) {f : Ω → Tessarine}
    (hf : Integrable f P) :
    ∫ ω, c * f ω ∂P = c * ∫ ω, f ω ∂P := by
  have : CompleteSpace Tessarine := complete_tessarine
  exact (mulLeftCLM c).integral_comp_comm hf

/-- Right multiplication by a constant commutes with Bochner integration on `Tessarine`. -/
theorem integral_mul_const_tessarine (P : Measure Ω) {f : Ω → Tessarine} (c : Tessarine)
    (hf : Integrable f P) :
    ∫ ω, f ω * c ∂P = (∫ ω, f ω ∂P) * c := by
  have : CompleteSpace Tessarine := complete_tessarine
  exact (mulRightCLM c).integral_comp_comm hf

/-- `projℂ 1 k` commutes with Bochner integration on `Tessarine`. -/
theorem integral_projℂ (P : Measure Ω) (k : Fin (2 ^ 1)) {f : Ω → Tessarine}
    (hf : Integrable f P) :
    ∫ ω, Multicomplex.projℂ 1 k (f ω) ∂P = Multicomplex.projℂ 1 k (∫ ω, f ω ∂P) := by
  have : CompleteSpace Tessarine := complete_tessarine
  exact (projℂCLM k).integral_comp_comm hf

/-- `pseudoCorr P 0 Y = 0`. -/
@[simp]
theorem pseudoCorr_zero_left (P : Measure Ω) (Y : Ω → κ → Tessarine) :
    pseudoCorr P (fun _ (_ : ι) ↦ (0 : Tessarine)) Y = 0 := by
  refine Matrix.ext fun i j ↦ ?_; simp

/-- `pseudoCorr P X 0 = 0`. -/
@[simp]
theorem pseudoCorr_zero_right (P : Measure Ω) (X : Ω → ι → Tessarine) :
    pseudoCorr P X (fun _ (_ : κ) ↦ (0 : Tessarine)) = 0 := by
  refine Matrix.ext fun i j ↦ ?_; simp

/-- Additivity of `pseudoCorr` in the left argument. -/
theorem pseudoCorr_add_left {P : Measure Ω} {X₁ X₂ : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine}
    (hX₁ : IsL2 P X₁) (hX₂ : IsL2 P X₂) (hY : IsL2 P Y) :
    pseudoCorr P (fun ω ↦ X₁ ω + X₂ ω) Y = pseudoCorr P X₁ Y + pseudoCorr P X₂ Y := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [pseudoCorr_apply, Pi.add_apply, add_mul, Matrix.add_apply]
  exact integral_add (integrable_mul_star_of_memLp (hX₁ i) (hY j))
    (integrable_mul_star_of_memLp (hX₂ i) (hY j))

/-- Additivity of `pseudoCorr` in the right argument. -/
theorem pseudoCorr_add_right {P : Measure Ω} {X : Ω → ι → Tessarine} {Y₁ Y₂ : Ω → κ → Tessarine}
    (hX : IsL2 P X) (hY₁ : IsL2 P Y₁) (hY₂ : IsL2 P Y₂) :
    pseudoCorr P X (fun ω ↦ Y₁ ω + Y₂ ω) = pseudoCorr P X Y₁ + pseudoCorr P X Y₂ := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [pseudoCorr_apply, Pi.add_apply, star_add, mul_add, Matrix.add_apply]
  exact integral_add (integrable_mul_star_of_memLp (hX i) (hY₁ j))
    (integrable_mul_star_of_memLp (hX i) (hY₂ j))

/-- Subtractivity of `pseudoCorr` in the left argument. -/
theorem pseudoCorr_sub_left {P : Measure Ω} {X₁ X₂ : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine}
    (hX₁ : IsL2 P X₁) (hX₂ : IsL2 P X₂) (hY : IsL2 P Y) :
    pseudoCorr P (fun ω ↦ X₁ ω - X₂ ω) Y = pseudoCorr P X₁ Y - pseudoCorr P X₂ Y := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [pseudoCorr_apply, Pi.sub_apply, sub_mul, Matrix.sub_apply]
  exact integral_sub (integrable_mul_star_of_memLp (hX₁ i) (hY j))
    (integrable_mul_star_of_memLp (hX₂ i) (hY j))

/-- Subtractivity of `pseudoCorr` in the right argument. -/
theorem pseudoCorr_sub_right {P : Measure Ω} {X : Ω → ι → Tessarine} {Y₁ Y₂ : Ω → κ → Tessarine}
    (hX : IsL2 P X) (hY₁ : IsL2 P Y₁) (hY₂ : IsL2 P Y₂) :
    pseudoCorr P X (fun ω ↦ Y₁ ω - Y₂ ω) = pseudoCorr P X Y₁ - pseudoCorr P X Y₂ := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [pseudoCorr_apply, Pi.sub_apply, star_sub, mul_sub, Matrix.sub_apply]
  exact integral_sub (integrable_mul_star_of_memLp (hX i) (hY₁ j))
    (integrable_mul_star_of_memLp (hX i) (hY₂ j))

/-- Negation in the left argument of `pseudoCorr`. -/
theorem pseudoCorr_neg_left (P : Measure Ω) (X : Ω → ι → Tessarine) (Y : Ω → κ → Tessarine) :
    pseudoCorr P (fun ω ↦ -X ω) Y = -pseudoCorr P X Y := by
  refine Matrix.ext fun i j ↦ ?_
  simp [integral_neg]

/-- Negation in the right argument of `pseudoCorr`. -/
theorem pseudoCorr_neg_right (P : Measure Ω) (X : Ω → ι → Tessarine) (Y : Ω → κ → Tessarine) :
    pseudoCorr P X (fun ω ↦ -Y ω) = -pseudoCorr P X Y := by
  refine Matrix.ext fun i j ↦ ?_
  simp [integral_neg]

/-- Conjugate transpose flips `pseudoCorr P X Y` to `pseudoCorr P Y X`. -/
theorem pseudoCorr_conjTranspose {P : Measure Ω} {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine}
    (hX : IsL2 P X) (hY : IsL2 P Y) :
    (pseudoCorr P X Y)ᴴ = pseudoCorr P Y X := by
  refine Matrix.ext fun j i ↦ ?_
  rw [Matrix.conjTranspose_apply, pseudoCorr_apply, pseudoCorr_apply,
    ← integral_star_tessarine P (integrable_mul_star_of_memLp (hX i) (hY j))]
  congr 1; funext ω
  rw [star_mul, star_star]

/-- Self pseudo-correlation `Γ_{xx}` is Hermitian. -/
theorem pseudoCorr_self_isHermitian {P : Measure Ω} {X : Ω → ι → Tessarine} (hX : IsL2 P X) :
    (pseudoCorr P X X).IsHermitian :=
  pseudoCorr_conjTranspose hX hX

/-- Left deterministic matrix factor pulls out of `pseudoCorr`: `Γ_{(A X) Y} = A * Γ_{X Y}`. -/
theorem pseudoCorr_mulVec_left [Fintype μ] {P : Measure Ω} (A : Matrix ι μ Tessarine)
    {X : Ω → μ → Tessarine} {Y : Ω → κ → Tessarine} (hX : IsL2 P X) (hY : IsL2 P Y) :
    pseudoCorr P (fun ω ↦ A *ᵥ X ω) Y = A * pseudoCorr P X Y := by
  refine Matrix.ext fun i j ↦ ?_
  rw [pseudoCorr_apply, Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [integral_finset_sum_tessarine]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul_tessarine P (A i l) (integrable_mul_star_of_memLp (hX l) (hY j)),
      pseudoCorr_apply]
  · intro l _
    have : CompleteSpace Tessarine := complete_tessarine
    exact (mulLeftCLM (A i l)).integrable_comp (integrable_mul_star_of_memLp (hX l) (hY j))

/-- Right deterministic matrix factor pulls out as conjugate transpose:
`Γ_{X (B Y)} = Γ_{X Y} * Bᴴ`. -/
theorem pseudoCorr_mulVec_right [Fintype μ] {P : Measure Ω} {X : Ω → ι → Tessarine}
    (B : Matrix κ μ Tessarine) {Y : Ω → μ → Tessarine} (hX : IsL2 P X) (hY : IsL2 P Y) :
    pseudoCorr P X (fun ω ↦ B *ᵥ Y ω) = pseudoCorr P X Y * Bᴴ := by
  have h := pseudoCorr_mulVec_left B hY hX
  have h1 := congrArg Matrix.conjTranspose h
  rw [pseudoCorr_conjTranspose (hY.mulVec B) hX, Matrix.conjTranspose_mul,
    pseudoCorr_conjTranspose hY hX] at h1
  exact h1

/-- Conjugation equivariance of `pseudoCorr`:
`Γ_{(conjAt a X) (conjAt b Y)} i j = conjAt a (Γ_{X (conjAt (kleinMul a b) Y)} i j)`. -/
theorem pseudoCorr_conjAt_apply {P : Measure Ω} (a b : Fin 4)
    {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine} (hX : IsL2 P X) (hY : IsL2 P Y)
    (i : ι) (j : κ) :
    pseudoCorr P (fun ω l ↦ conjAt a (X ω l)) (fun ω l ↦ conjAt b (Y ω l)) i j =
      conjAt a (pseudoCorr P X (fun ω l ↦ conjAt (kleinMul a b) (Y ω l)) i j) := by
  rw [pseudoCorr_apply, pseudoCorr_apply,
    ← integral_conjAt P a (integrable_mul_star_of_memLp (hX i) ((hY.conjAt (kleinMul a b)) j))]
  congr 1; funext ω
  rw [map_mul, conjAt_star, conjAt_comp]
  have hk : kleinMul a (kleinMul a b) = b := by
    fin_cases a <;> fin_cases b <;> rfl
  rw [hk]

/-- `projℂ 1 k` maps `pseudoCorr P X Y` to the complex pseudo-correlation matrix of the
`projℂ 1 k` projections. -/
theorem matrixMapProjℂ_pseudoCorr {P : Measure Ω} (k : Fin (2 ^ 1))
    {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine} (hX : IsL2 P X) (hY : IsL2 P Y) :
    Multicomplex.matrixMapProjℂ 1 k (pseudoCorr P X Y) =
      Matrix.of fun i j ↦
        ∫ ω, Multicomplex.projℂ 1 k (X ω i) * star (Multicomplex.projℂ 1 k (Y ω j)) ∂P := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Multicomplex.matrixMapProjℂ_apply, pseudoCorr_apply, Matrix.of_apply,
    ← integral_projℂ P k (integrable_mul_star_of_memLp (hX i) (hY j))]
  congr 1; funext ω
  rw [map_mul, Multicomplex.projℂ_star]

/-- Augmented pseudo-correlation in terms of real correlation:
`Γ_{x̄ ȳ} = 4 𝒯 Γ_{x^r y^r} 𝒯ᴴ`. -/
theorem pseudoCorr_augVec_eq_realCorr [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Measure Ω} {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine}
    (hX : IsL2 P X) (hY : IsL2 P Y) :
    pseudoCorr P (fun ω ↦ augVec (X ω)) (fun ω ↦ augVec (Y ω)) =
      (4 : ℝ) • (matT ι * (realCorr P (fun ω ↦ realVec (X ω)) (fun ω ↦ realVec (Y ω))).map
        (algebraMap ℝ Tessarine) * (matT κ)ᴴ) := by
  have hXr : IsL2 P (fun ω p ↦ algebraMap ℝ Tessarine (realVec (X ω) p)) := by
    intro p
    have hcont : Continuous (algebraMap ℝ Tessarine) := by
      have hfun : (algebraMap ℝ Tessarine : ℝ → Tessarine) = fun r ↦ r • (1 : Tessarine) := by
        funext r; exact Algebra.algebraMap_eq_smul_one r
      rw [hfun]; fun_prop
    refine (hX.realVec p).norm.mono'
      (hcont.comp_aestronglyMeasurable (hX.realVec p).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_algebraMap_tessarine, Real.norm_eq_abs]
  have hYr : IsL2 P (fun ω q ↦ algebraMap ℝ Tessarine (realVec (Y ω) q)) := by
    intro q
    have hcont : Continuous (algebraMap ℝ Tessarine) := by
      have hfun : (algebraMap ℝ Tessarine : ℝ → Tessarine) = fun r ↦ r • (1 : Tessarine) := by
        funext r; exact Algebra.algebraMap_eq_smul_one r
      rw [hfun]; fun_prop
    refine (hY.realVec q).norm.mono'
      (hcont.comp_aestronglyMeasurable (hY.realVec q).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_algebraMap_tessarine, Real.norm_eq_abs]
  have haugX : (fun ω ↦ augVec (X ω)) =
      (fun ω ↦ ((2 : ℝ) • matT ι) *ᵥ (fun p ↦ algebraMap ℝ Tessarine (realVec (X ω) p))) := by
    funext ω; rw [augVec_eq_two_mul_matT, Matrix.smul_mulVec]
  have haugY : (fun ω ↦ augVec (Y ω)) =
      (fun ω ↦ ((2 : ℝ) • matT κ) *ᵥ (fun q ↦ algebraMap ℝ Tessarine (realVec (Y ω) q))) := by
    funext ω; rw [augVec_eq_two_mul_matT, Matrix.smul_mulVec]
  have hinner :
      pseudoCorr P (fun ω p ↦ algebraMap ℝ Tessarine (realVec (X ω) p))
        (fun ω q ↦ algebraMap ℝ Tessarine (realVec (Y ω) q)) =
      (realCorr P (fun ω ↦ realVec (X ω)) (fun ω ↦ realVec (Y ω))).map
        (algebraMap ℝ Tessarine) := by
    refine Matrix.ext fun p q ↦ ?_
    simp only [pseudoCorr_apply, Matrix.map_apply, realCorr_apply]
    have hstar : ∀ ω, algebraMap ℝ Tessarine (realVec (X ω) p) *
        star (algebraMap ℝ Tessarine (realVec (Y ω) q)) =
        (realVec (X ω) p * realVec (Y ω) q) • (1 : Tessarine) := fun ω ↦ by
      rw [Multicomplex.star_algebraMap, ← map_mul, Algebra.algebraMap_eq_smul_one]
    simp_rw [hstar, integral_smul_const, Algebra.algebraMap_eq_smul_one]
  rw [haugX, haugY, pseudoCorr_mulVec_left _ hXr (hYr.mulVec _),
    pseudoCorr_mulVec_right _ hXr hYr, hinner, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  have hfour : (2 : ℝ) * 2 = 4 := by norm_num
  rw [hfour]

/-- Hadamard-product expectation lemma for independent real diagonal multiplicative factors:
`E[diag(g) X Yᴴ diag(h)] = E[g hᵀ] ⊙ E[X Yᴴ]`. -/
theorem pseudoCorr_hadamard [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Measure Ω} {g : Ω → ι → ℝ} {h : Ω → κ → ℝ}
    {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine}
    (hg : ∀ i, AEStronglyMeasurable (fun ω ↦ g ω i) P)
    (hh : ∀ j, AEStronglyMeasurable (fun ω ↦ h ω j) P)
    (hX : ∀ i, AEStronglyMeasurable (fun ω ↦ X ω i) P)
    (hY : ∀ j, AEStronglyMeasurable (fun ω ↦ Y ω j) P)
    (hind : ∀ i j,
      (fun ω ↦ g ω i * h ω j) ⟂ᵢ[P] (fun ω ↦ X ω i * star (Y ω j))) :
    pseudoCorr P
      (fun ω ↦ Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) *ᵥ X ω)
      (fun ω ↦ Matrix.diagonal (fun j ↦ algebraMap ℝ Tessarine (h ω j)) *ᵥ Y ω) =
      (realCorr P g h).map (algebraMap ℝ Tessarine) ⊙ pseudoCorr P X Y := by
  have : CompleteSpace Tessarine := complete_tessarine
  refine Matrix.ext fun i j ↦ ?_
  simp only [pseudoCorr_apply, Matrix.mulVec_diagonal, Matrix.hadamard_apply,
    Matrix.map_apply, realCorr_apply]
  have hentry : ∀ ω,
      algebraMap ℝ Tessarine (g ω i) * X ω i * star (algebraMap ℝ Tessarine (h ω j) * Y ω j) =
        (g ω i * h ω j) • (X ω i * star (Y ω j)) := fun ω ↦ by
    rw [star_mul, Multicomplex.star_algebraMap, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul]
  simp_rw [hentry]
  have h1 : AEStronglyMeasurable (fun ω ↦ g ω i * h ω j) P := (hg i).mul (hh j)
  have h2 : AEStronglyMeasurable (fun ω ↦ X ω i * star (Y ω j)) P :=
    continuous_mul.comp_aestronglyMeasurable₂ (hX i)
      (continuous_star.comp_aestronglyMeasurable (hY j))
  rw [(hind i j).integral_fun_smul_eq_smul_integral h1 h2, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

/-- Sandwiched Hadamard-product expectation identity for `U diag(g) V X` and `U' diag(h) V' Y`:
`Γ_{(U diag(g) V X) (U' diag(h) V' Y)} = U (E[g hᵀ] ⊙ (V Γ_{X Y} V'ᴴ)) U'ᴴ`. -/
theorem pseudoCorr_sandwich_hadamard [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α β γ δ : Type*} [Fintype γ] [Fintype δ] {P : Measure Ω}
    (U : Matrix α ι Tessarine) (V : Matrix ι γ Tessarine)
    (U' : Matrix β κ Tessarine) (V' : Matrix κ δ Tessarine)
    {g : Ω → ι → ℝ} {h : Ω → κ → ℝ} {X : Ω → γ → Tessarine} {Y : Ω → δ → Tessarine}
    (hg_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ g ω i) P)
    (hh_meas : ∀ j, AEStronglyMeasurable (fun ω ↦ h ω j) P)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ ω ∂P, |g ω i| ≤ C)
    (hh_bdd : ∀ j, ∃ C : ℝ, ∀ᵐ ω ∂P, |h ω j| ≤ C)
    (hX : IsL2 P X) (hY : IsL2 P Y)
    (hind : ∀ i j,
      (fun ω ↦ g ω i * h ω j) ⟂ᵢ[P] (fun ω ↦ (V *ᵥ X ω) i * star ((V' *ᵥ Y ω) j))) :
    pseudoCorr P
      (fun ω ↦ (U * Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) * V) *ᵥ X ω)
      (fun ω ↦ (U' * Matrix.diagonal (fun j ↦ algebraMap ℝ Tessarine (h ω j)) * V') *ᵥ Y ω) =
      U * ((realCorr P g h).map (algebraMap ℝ Tessarine) ⊙ (V * pseudoCorr P X Y * V'ᴴ)) *
        U'ᴴ := by
  have hVX : IsL2 P (fun ω ↦ V *ᵥ X ω) := hX.mulVec V
  have hVY : IsL2 P (fun ω ↦ V' *ᵥ Y ω) := hY.mulVec V'
  have hdiagX : IsL2 P (fun ω ↦ Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) *ᵥ
      (V *ᵥ X ω)) := by
    intro i
    obtain ⟨C, hC⟩ := hg_bdd i
    have hcont : Continuous (algebraMap ℝ Tessarine) := by
      have hfun : (algebraMap ℝ Tessarine : ℝ → Tessarine) = fun r ↦ r • (1 : Tessarine) := by
        funext r; exact Algebra.algebraMap_eq_smul_one r
      rw [hfun]; fun_prop
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ algebraMap ℝ Tessarine (g ω i) * (V *ᵥ X ω) i) P :=
      continuous_mul.comp_aestronglyMeasurable₂ (hcont.comp_aestronglyMeasurable (hg_meas i))
        (hVX i).aestronglyMeasurable
    refine ((hVX i).norm.const_mul (max C 0)).mono'
      (by simpa [Matrix.mulVec_diagonal] using hmeas) ?_
    filter_upwards [hC] with ω hω
    simp only [Matrix.mulVec_diagonal, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left C 0)) (norm_nonneg _)
  have hdiagY : IsL2 P (fun ω ↦ Matrix.diagonal (fun j ↦ algebraMap ℝ Tessarine (h ω j)) *ᵥ
      (V' *ᵥ Y ω)) := by
    intro j
    obtain ⟨C, hC⟩ := hh_bdd j
    have hcont : Continuous (algebraMap ℝ Tessarine) := by
      have hfun : (algebraMap ℝ Tessarine : ℝ → Tessarine) = fun r ↦ r • (1 : Tessarine) := by
        funext r; exact Algebra.algebraMap_eq_smul_one r
      rw [hfun]; fun_prop
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ algebraMap ℝ Tessarine (h ω j) * (V' *ᵥ Y ω) j) P :=
      continuous_mul.comp_aestronglyMeasurable₂ (hcont.comp_aestronglyMeasurable (hh_meas j))
        (hVY j).aestronglyMeasurable
    refine ((hVY j).norm.const_mul (max C 0)).mono'
      (by simpa [Matrix.mulVec_diagonal] using hmeas) ?_
    filter_upwards [hC] with ω hω
    simp only [Matrix.mulVec_diagonal, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left C 0)) (norm_nonneg _)
  have hrewX : (fun ω ↦ (U * Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) * V) *ᵥ
      X ω) = fun ω ↦ U *ᵥ (Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) *ᵥ
      (V *ᵥ X ω)) := by
    funext ω; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hrewY : (fun ω ↦ (U' * Matrix.diagonal (fun j ↦ algebraMap ℝ Tessarine (h ω j)) * V') *ᵥ
      Y ω) = fun ω ↦ U' *ᵥ (Matrix.diagonal (fun j ↦ algebraMap ℝ Tessarine (h ω j)) *ᵥ
      (V' *ᵥ Y ω)) := by
    funext ω; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hrewX, hrewY, pseudoCorr_mulVec_left U hdiagX (hdiagY.mulVec U'),
    pseudoCorr_mulVec_right U' hdiagX hdiagY,
    pseudoCorr_hadamard hg_meas hh_meas (fun i ↦ (hVX i).aestronglyMeasurable)
      (fun j ↦ (hVY j).aestronglyMeasurable) hind,
    pseudoCorr_mulVec_left V hX hVY, pseudoCorr_mulVec_right V' hX hY,
    Matrix.mul_assoc, Matrix.mul_assoc]

end PseudoCorrelation

section Properness

variable {T Ω ι κ : Type*} [MeasurableSpace Ω]

/-- `𝕋_1`-properness of a tessarine process `x`:
`Γ_{x x^ν}(t, s) = 0` for `ν ∈ {*, η, η''}` (`a ≠ 0`) and all `t, s`. -/
def IsT1Proper (P : Measure Ω) (x : T → Ω → ι → Tessarine) : Prop :=
  ∀ (t s : T) (a : Fin 4), a ≠ 0 → pseudoCorr P (x t) (fun ω i ↦ conjAt a (x s ω i)) = 0

/-- `𝕋_2`-properness of a tessarine process `x`:
`Γ_{x x^ν}(t, s) = 0` for `ν ∈ {η, η''}` (`a ∈ {2, 3}`) and all `t, s`. -/
def IsT2Proper (P : Measure Ω) (x : T → Ω → ι → Tessarine) : Prop :=
  ∀ (t s : T) (a : Fin 4), a = 2 ∨ a = 3 → pseudoCorr P (x t) (fun ω i ↦ conjAt a (x s ω i)) = 0

/-- Cross `𝕋_1`-properness of two tessarine processes `x, y`:
`Γ_{x y^ν}(t, s) = 0` for `ν ∈ {*, η, η''}` (`a ≠ 0`) and all `t, s`. -/
def IsCrossT1Proper (P : Measure Ω) (x : T → Ω → ι → Tessarine) (y : T → Ω → κ → Tessarine) :
    Prop :=
  ∀ (t s : T) (a : Fin 4), a ≠ 0 → pseudoCorr P (x t) (fun ω j ↦ conjAt a (y s ω j)) = 0

/-- Cross `𝕋_2`-properness of two tessarine processes `x, y`:
`Γ_{x y^ν}(t, s) = 0` for `ν ∈ {η, η''}` (`a ∈ {2, 3}`) and all `t, s`. -/
def IsCrossT2Proper (P : Measure Ω) (x : T → Ω → ι → Tessarine) (y : T → Ω → κ → Tessarine) :
    Prop :=
  ∀ (t s : T) (a : Fin 4), a = 2 ∨ a = 3 → pseudoCorr P (x t) (fun ω j ↦ conjAt a (y s ω j)) = 0

/-- Joint `𝕋_1`-properness of two tessarine processes `x` and `y`. -/
def IsJointlyT1Proper (P : Measure Ω) (x : T → Ω → ι → Tessarine) (y : T → Ω → κ → Tessarine) :
    Prop :=
  IsT1Proper P x ∧ IsT1Proper P y ∧ IsCrossT1Proper P x y

/-- Joint `𝕋_2`-properness of two tessarine processes `x` and `y`. -/
def IsJointlyT2Proper (P : Measure Ω) (x : T → Ω → ι → Tessarine) (y : T → Ω → κ → Tessarine) :
    Prop :=
  IsT2Proper P x ∧ IsT2Proper P y ∧ IsCrossT2Proper P x y

/-- Every `𝕋_1`-proper process is `𝕋_2`-proper. -/
theorem IsT1Proper.toT2 {P : Measure Ω} {x : T → Ω → ι → Tessarine} (hx : IsT1Proper P x) :
    IsT2Proper P x := by
  intro t s a ha
  apply hx t s a
  rcases ha with rfl | rfl <;> decide

/-- Cross `𝕋_1`-properness implies cross `𝕋_2`-properness. -/
theorem IsCrossT1Proper.toT2 {P : Measure Ω} {x : T → Ω → ι → Tessarine}
    {y : T → Ω → κ → Tessarine} (hxy : IsCrossT1Proper P x y) :
    IsCrossT2Proper P x y := by
  intro t s a ha
  apply hxy t s a
  rcases ha with rfl | rfl <;> decide

/-- Joint `𝕋_1`-properness implies joint `𝕋_2`-properness. -/
theorem IsJointlyT1Proper.toT2 {P : Measure Ω} {x : T → Ω → ι → Tessarine}
    {y : T → Ω → κ → Tessarine} (h : IsJointlyT1Proper P x y) :
    IsJointlyT2Proper P x y :=
  ⟨h.1.toT2, h.2.1.toT2, h.2.2.toT2⟩

/-- Cross `𝕋_1`-properness is equivalent to block-diagonality (`a ≠ b → 0`) of `Γ_{x̄ ȳ}(t, s)`. -/
theorem isCrossT1Proper_iff_augVec_blockDiag {P : Measure Ω}
    {x : T → Ω → ι → Tessarine} {y : T → Ω → κ → Tessarine}
    (hx : ∀ t, IsL2 P (x t)) (hy : ∀ s, IsL2 P (y s)) :
    IsCrossT1Proper P x y ↔
      ∀ (t s : T) (a b : Fin 4) (i : ι) (j : κ), a ≠ b →
        pseudoCorr P (fun ω ↦ augVec (x t ω)) (fun ω ↦ augVec (y s ω)) (a, i) (b, j) = 0 := by
  constructor
  · intro h t s a b i j hab
    have hEntry :
        pseudoCorr P (fun ω ↦ augVec (x t ω)) (fun ω ↦ augVec (y s ω)) (a, i) (b, j) =
          conjAt a (pseudoCorr P (x t) (fun ω l ↦ conjAt (kleinMul a b) (y s ω l)) i j) := by
      simpa [augVec_apply] using pseudoCorr_conjAt_apply a b (hx t) (hy s) i j
    rw [hEntry]
    have hk : kleinMul a b ≠ 0 := by
      intro h0
      apply hab
      fin_cases a <;> fin_cases b <;> simp_all [kleinMul_def]
    rw [h t s (kleinMul a b) hk, Matrix.zero_apply, map_zero]
  · intro h t s a ha
    refine Matrix.ext fun i j ↦ ?_
    have h0 := h t s 0 a i j (Ne.symm ha)
    simpa [pseudoCorr_apply, augVec_apply, conjAt_zero] using h0

/-- Cross `𝕋_2`-properness is equivalent to `2 × 2` block-diagonality of `Γ_{x̄ ȳ}(t, s)`
(vanishing whenever one index is in `{0, 1}` and the other in `{2, 3}`). -/
theorem isCrossT2Proper_iff_augVec_blockDiag {P : Measure Ω}
    {x : T → Ω → ι → Tessarine} {y : T → Ω → κ → Tessarine}
    (hx : ∀ t, IsL2 P (x t)) (hy : ∀ s, IsL2 P (y s)) :
    IsCrossT2Proper P x y ↔
      ∀ (t s : T) (a b : Fin 4) (i : ι) (j : κ), (a.val < 2 ↔ 2 ≤ b.val) →
        pseudoCorr P (fun ω ↦ augVec (x t ω)) (fun ω ↦ augVec (y s ω)) (a, i) (b, j) = 0 := by
  constructor
  · intro h t s a b i j hab
    have hEntry :
        pseudoCorr P (fun ω ↦ augVec (x t ω)) (fun ω ↦ augVec (y s ω)) (a, i) (b, j) =
          conjAt a (pseudoCorr P (x t) (fun ω l ↦ conjAt (kleinMul a b) (y s ω l)) i j) := by
      simpa [augVec_apply] using pseudoCorr_conjAt_apply a b (hx t) (hy s) i j
    rw [hEntry]
    have hk : kleinMul a b = 2 ∨ kleinMul a b = 3 := by
      fin_cases a <;> fin_cases b <;> simp_all [kleinMul_def]
    rw [h t s (kleinMul a b) hk, Matrix.zero_apply, map_zero]
  · intro h t s a ha
    refine Matrix.ext fun i j ↦ ?_
    have hab : ((0 : Fin 4).val < 2 ↔ 2 ≤ a.val) := by
      rcases ha with rfl | rfl <;> decide
    have h0 := h t s 0 a i j hab
    simpa [pseudoCorr_apply, augVec_apply, conjAt_zero] using h0

/-- `𝕋_1`-properness is equivalent to block-diagonality of `Γ_{x̄ x̄}(t, s)`. -/
theorem isT1Proper_iff_augVec_blockDiag {P : Measure Ω}
    {x : T → Ω → ι → Tessarine} (hx : ∀ t, IsL2 P (x t)) :
    IsT1Proper P x ↔
      ∀ (t s : T) (a b : Fin 4) (i j : ι), a ≠ b →
        pseudoCorr P (fun ω ↦ augVec (x t ω)) (fun ω ↦ augVec (x s ω)) (a, i) (b, j) = 0 :=
  isCrossT1Proper_iff_augVec_blockDiag hx hx

/-- `𝕋_2`-properness is equivalent to `2 × 2` block-diagonality of `Γ_{x̄ x̄}(t, s)`. -/
theorem isT2Proper_iff_augVec_blockDiag {P : Measure Ω}
    {x : T → Ω → ι → Tessarine} (hx : ∀ t, IsL2 P (x t)) :
    IsT2Proper P x ↔
      ∀ (t s : T) (a b : Fin 4) (i j : ι), (a.val < 2 ↔ 2 ≤ b.val) →
        pseudoCorr P (fun ω ↦ augVec (x t ω)) (fun ω ↦ augVec (x s ω)) (a, i) (b, j) = 0 :=
  isCrossT2Proper_iff_augVec_blockDiag hx hx

/-- Cross `𝕋_1`-properness is symmetric in `x` and `y`. -/
theorem isCrossT1Proper_symm {P : Measure Ω}
    {x : T → Ω → ι → Tessarine} {y : T → Ω → κ → Tessarine}
    (hx : ∀ t, IsL2 P (x t)) (hy : ∀ s, IsL2 P (y s)) :
    IsCrossT1Proper P x y ↔ IsCrossT1Proper P y x := by
  rw [isCrossT1Proper_iff_augVec_blockDiag hx hy, isCrossT1Proper_iff_augVec_blockDiag hy hx]
  constructor
  · intro h t s a b j i hab
    have hct := pseudoCorr_conjTranspose (hx s).augVec (hy t).augVec
    have hentry := congrArg (fun M : Matrix (Fin 4 × κ) (Fin 4 × ι) Tessarine ↦ M (a, j) (b, i))
      hct
    rw [Matrix.conjTranspose_apply] at hentry
    rw [← hentry, h s t b a i j (Ne.symm hab), star_zero]
  · intro h t s a b i j hab
    have hct := pseudoCorr_conjTranspose (hy s).augVec (hx t).augVec
    have hentry := congrArg (fun M : Matrix (Fin 4 × ι) (Fin 4 × κ) Tessarine ↦ M (a, i) (b, j))
      hct
    rw [Matrix.conjTranspose_apply] at hentry
    rw [← hentry, h s t b a j i (Ne.symm hab), star_zero]

/-- Cross `𝕋_2`-properness is symmetric in `x` and `y`. -/
theorem isCrossT2Proper_symm {P : Measure Ω}
    {x : T → Ω → ι → Tessarine} {y : T → Ω → κ → Tessarine}
    (hx : ∀ t, IsL2 P (x t)) (hy : ∀ s, IsL2 P (y s)) :
    IsCrossT2Proper P x y ↔ IsCrossT2Proper P y x := by
  rw [isCrossT2Proper_iff_augVec_blockDiag hx hy, isCrossT2Proper_iff_augVec_blockDiag hy hx]
  have hsymm : ∀ a b : Fin 4, (a.val < 2 ↔ 2 ≤ b.val) ↔ (b.val < 2 ↔ 2 ≤ a.val) := by
    intro a b; omega
  constructor
  · intro h t s a b j i hab
    have hct := pseudoCorr_conjTranspose (hx s).augVec (hy t).augVec
    have hentry := congrArg (fun M : Matrix (Fin 4 × κ) (Fin 4 × ι) Tessarine ↦ M (a, j) (b, i))
      hct
    rw [Matrix.conjTranspose_apply] at hentry
    rw [← hentry, h s t b a i j ((hsymm a b).1 hab), star_zero]
  · intro h t s a b i j hab
    have hct := pseudoCorr_conjTranspose (hy s).augVec (hx t).augVec
    have hentry := congrArg (fun M : Matrix (Fin 4 × ι) (Fin 4 × κ) Tessarine ↦ M (a, i) (b, j))
      hct
    rw [Matrix.conjTranspose_apply] at hentry
    rw [← hentry, h s t b a j i ((hsymm a b).1 hab), star_zero]

private lemma pseudoCorr_conjAt_eq_sum_realCorr {P : Measure Ω}
    {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine}
    (hX : IsL2 P X) (hY : IsL2 P Y) (a : Fin 4) (i : ι) (j : κ) :
    pseudoCorr P X (fun ω l ↦ conjAt a (Y ω l)) i j =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        realCorr P (fun ω ↦ realVec (X ω)) (fun ω ↦ realVec (Y ω)) (μ, i) (ν, j) •
          (tessarineUnit μ * star (conjAt a (tessarineUnit ν))) := by
  rw [pseudoCorr_apply]
  have hexp : ∀ ω, X ω i * star (conjAt a (Y ω j)) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (realVec (X ω) (μ, i) * realVec (Y ω) (ν, j)) •
          (tessarineUnit μ * star (conjAt a (tessarineUnit ν))) := fun ω ↦ by
    conv_lhs => rw [← sum_tessarinePart_smul_unit (X ω i), ← sum_tessarinePart_smul_unit (Y ω j)]
    rw [map_sum, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_smul, star_smul, star_trivial, smul_mul_smul_comm, realVec_apply, realVec_apply]
  simp_rw [hexp]
  have hint : ∀ μ ν : Fin 4, Integrable
      (fun ω ↦ (realVec (X ω) (μ, i) * realVec (Y ω) (ν, j)) •
        (tessarineUnit μ * star (conjAt a (tessarineUnit ν)))) P := fun μ ν ↦
    ((hX.realVec (μ, i)).integrable_mul (hY.realVec (ν, j))).smul_const _
  rw [integral_finset_sum_tessarine]
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [integral_finset_sum_tessarine]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [integral_smul_const, realCorr_apply]
    · intro ν _; exact hint μ ν
  · intro μ _
    have hsum_int : ∀ s : Finset (Fin 4),
        Integrable (fun ω ↦ ∑ ν ∈ s, (realVec (X ω) (μ, i) * realVec (Y ω) (ν, j)) •
          (tessarineUnit μ * star (conjAt a (tessarineUnit ν)))) P := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert ν s hνs ih =>
        simp_rw [Finset.sum_insert hνs]
        exact (hint μ ν).add ih
    exact hsum_int Finset.univ

/-- Real-covariance criterion for cross `𝕋_2`-properness: if `Γ_{x^r y^r}` has the block
pattern `[[A, 0, C, 0], [0, B, 0, C], [C, 0, A, 0], [0, C, 0, B]]`, then `x` and `y` are cross
`𝕋_2`-proper. -/
theorem isCrossT2Proper_of_realCorr_pattern {P : Measure Ω}
    {x : T → Ω → ι → Tessarine} {y : T → Ω → κ → Tessarine}
    (hx : ∀ t, IsL2 P (x t)) (hy : ∀ s, IsL2 P (y s))
    (A B C : T → T → Matrix ι κ ℝ)
    (hreal : ∀ t s (μ ν : Fin 4) (i : ι) (j : κ),
      realCorr P (fun ω ↦ realVec (x t ω)) (fun ω ↦ realVec (y s ω)) (μ, i) (ν, j) =
        match μ.val, ν.val with
        | 0, 0 => A t s i j | 2, 2 => A t s i j
        | 1, 1 => B t s i j | 3, 3 => B t s i j
        | 0, 2 => C t s i j | 2, 0 => C t s i j
        | 1, 3 => C t s i j | 3, 1 => C t s i j
        | _, _ => 0) :
    IsCrossT2Proper P x y := by
  intro t s a ha
  refine Matrix.ext fun i j ↦ ?_
  rw [pseudoCorr_conjAt_eq_sum_realCorr (hx t) (hy s) a i j, Matrix.zero_apply]
  have h1 : etaPrime * eta = etaDoublePrime := by rw [mul_comm, eta_mul_etaPrime]
  have h2 : etaDoublePrime * etaPrime = eta := by rw [mul_comm, etaPrime_mul_etaDoublePrime]
  rcases ha with rfl | rfl
  · have hc2 : ∀ b : Fin 4, star (conjAt 2 (tessarineUnit b)) =
        match b.val with
        | 0 => 1 | 1 => -eta | 2 => -etaPrime | _ => etaDoublePrime := fun b ↦ by
      rw [tessarineUnit_eq_mkTessarine]
      fin_cases b <;>
        (simp only [conjAt_two, tEta_mkTessarine, star_mkTessarine]; simp [mkTessarine_def])
    simp_rw [hreal t s, hc2, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      tessarineUnit_zero, tessarineUnit_one, tessarineUnit_two, tessarineUnit_three,
      zero_smul, add_zero, zero_add, mul_neg, mul_one, one_mul,
      eta_mul_eta, etaPrime_mul_etaPrime, etaDoublePrime_mul_etaDoublePrime,
      eta_mul_etaPrime, etaPrime_mul_etaDoublePrime, etaDoublePrime_mul_eta,
      eta_mul_etaDoublePrime, h1, h2, smul_neg, neg_neg]
    module
  · have hc3 : ∀ b : Fin 4, star (conjAt 3 (tessarineUnit b)) =
        match b.val with
        | 0 => 1 | 1 => eta | 2 => -etaPrime | _ => -etaDoublePrime := fun b ↦ by
      rw [tessarineUnit_eq_mkTessarine]
      fin_cases b <;>
        (simp only [conjAt_three, tEtaDoublePrime_mkTessarine, star_mkTessarine];
         simp [mkTessarine_def])
    simp_rw [hreal t s, hc3, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      tessarineUnit_zero, tessarineUnit_one, tessarineUnit_two, tessarineUnit_three,
      zero_smul, add_zero, zero_add, mul_neg, mul_one, one_mul,
      eta_mul_eta, etaPrime_mul_etaPrime, etaDoublePrime_mul_etaDoublePrime,
      eta_mul_etaPrime, etaPrime_mul_etaDoublePrime, etaDoublePrime_mul_eta,
      eta_mul_etaDoublePrime, h1, h2, smul_neg, neg_neg]
    module

/-- Real-covariance criterion for cross `𝕋_1`-properness: if `Γ_{x^r y^r}` has the block pattern
`[[A, 0, C, 0], [0, A, 0, C], [C, 0, A, 0], [0, C, 0, A]]`, then `x` and `y` are cross
`𝕋_1`-proper. -/
theorem isCrossT1Proper_of_realCorr_pattern {P : Measure Ω}
    {x : T → Ω → ι → Tessarine} {y : T → Ω → κ → Tessarine}
    (hx : ∀ t, IsL2 P (x t)) (hy : ∀ s, IsL2 P (y s))
    (A C : T → T → Matrix ι κ ℝ)
    (hreal : ∀ t s (μ ν : Fin 4) (i : ι) (j : κ),
      realCorr P (fun ω ↦ realVec (x t ω)) (fun ω ↦ realVec (y s ω)) (μ, i) (ν, j) =
        match μ.val, ν.val with
        | 0, 0 => A t s i j | 2, 2 => A t s i j
        | 1, 1 => A t s i j | 3, 3 => A t s i j
        | 0, 2 => C t s i j | 2, 0 => C t s i j
        | 1, 3 => C t s i j | 3, 1 => C t s i j
        | _, _ => 0) :
    IsCrossT1Proper P x y := by
  have hT2 : IsCrossT2Proper P x y := isCrossT2Proper_of_realCorr_pattern hx hy A A C hreal
  intro t s a ha
  fin_cases a
  · exact absurd rfl ha
  · refine Matrix.ext fun i j ↦ ?_
    change pseudoCorr P (x t) (fun ω l ↦ conjAt 1 (y s ω l)) i j = 0
    rw [pseudoCorr_conjAt_eq_sum_realCorr (hx t) (hy s) 1 i j]
    have h1 : etaPrime * eta = etaDoublePrime := by rw [mul_comm, eta_mul_etaPrime]
    have h2 : etaDoublePrime * etaPrime = eta := by rw [mul_comm, etaPrime_mul_etaDoublePrime]
    have hs : ∀ b : Fin 4, star (conjAt 1 (tessarineUnit b)) = tessarineUnit b := fun b ↦ by
      rw [conjAt_one, tConj_eq_star, star_star]
    simp_rw [hreal t s, hs, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      tessarineUnit_zero, tessarineUnit_one, tessarineUnit_two, tessarineUnit_three,
      zero_smul, add_zero, zero_add, mul_one, one_mul,
      eta_mul_eta, etaPrime_mul_etaPrime, etaDoublePrime_mul_etaDoublePrime,
      eta_mul_etaPrime, etaPrime_mul_etaDoublePrime, etaDoublePrime_mul_eta,
      eta_mul_etaDoublePrime, h1, h2, smul_neg]
    module
  · exact hT2 t s 2 (Or.inl rfl)
  · exact hT2 t s 3 (Or.inr rfl)

end Properness

end Papers.arxiv_2410_14378
