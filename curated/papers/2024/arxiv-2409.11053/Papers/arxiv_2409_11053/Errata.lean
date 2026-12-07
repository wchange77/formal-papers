module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Peng, Xiaohui Liu, Heng Lian,
   "Functional Adaptive Huber Linear Regression", arXiv:2409.11053,
   https://arxiv.org/abs/2409.11053, DOI: https://doi.org/10.1137/24m171125x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11053.Assumptions
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Analysis.InnerProductSpace.TraceClassSpectral
import PaperLib.Statistics.Robust.HuberLoss
import PaperLib.Probability.Distributions.HilbertGaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Functional Adaptive Huber Linear Regression: Source Discrepancy Counterexamples

Constructs a concrete infinite-dimensional regression model on
$H = \ell^2(\mathbb{N}, \mathbb{R})$ with centered Gaussian predictor
$X_0 \sim \mathcal{N}(0, \Gamma)$ ($\Gamma e_n = (n+1)^{-2} e_n$) and independent symmetric
Rademacher noise $\varepsilon_0 \in \{-1, 1\}$ satisfying every standing assumption (A)–(E) of
`arXiv:2409.11053`, and proves counterexamples to two literal statements in
`manuscript.tex`:

1. **Literal Assumption (E) uncentered quadratic MGF bound (`manuscript.tex:186`)**:
   `IsFLRLiteralAssumpE` ($\mathbb{E}[\exp(t \xi_j^2 / s_j)] \le \exp(C t^2)$ for all $t$)
   fails for every $C \in \mathbb{R}$ whenever $\mathbb{E}[\xi_0^2] = s_0 > 0$
   (`not_isFLRLiteralAssumpE_of_hasVariance_one`, `erratum_literalAssumpE_counterexample`).
2. **Unsaturated `κ > 1` claims**: for
   $\varepsilon_0 \sim \mathrm{Rad}$ ($\kappa = 2 > 1$, $v_2 = 1$),
   $\mathbb{E}[\psi_\gamma(\varepsilon_0)^2 \mid X_0] = 1 > 2 \gamma^{-1}$ for $\gamma > 2$
   (`erratum_lemMoment_gt_one_counterexample`), and
   $\mathbb{E}[\|(\Gamma + \lambda I)^{-1/2} \eta_0 X_0\|^2] = \mathcal{N}(\lambda) >
   C \gamma^{-1} \mathcal{N}(\lambda)$ at $\gamma = \max(2, 2 \max(C, 1))$
   (`erratum_lemEp_gt_one_counterexample`).

## Main declarations

* `Papers.arxiv_2409_11053.IsFLRLiteralAssumpE`, `isFLRLiteralAssumpE_def`,
  `isFLRLiteralAssumpE_iff`, `not_isFLRLiteralAssumpE_of_hasVariance_one`.
* `Papers.arxiv_2409_11053.flrWitnessBasis`, `flrWitnessEig`, `flrWitnessCov`,
  `flrWitnessMeasure`, `flrWitness_standing_assumptions`.
* `Papers.arxiv_2409_11053.erratum_literalAssumpE_counterexample`,
  `erratum_lemMoment_gt_one_counterexample`, `erratum_lemEp_gt_one_counterexample`.

## Source correspondence

From `manuscript.tex` (`arXiv:2409.11053`):
* Line 186 (Assumption (E)): `IsFLRLiteralAssumpE`, `not_isFLRLiteralAssumpE_of_hasVariance_one`,
  `erratum_literalAssumpE_counterexample`.
*  (lines 542–546): `erratum_lemMoment_gt_one_counterexample`.
*  (lines 490–494, 506–509): `erratum_lemEp_gt_one_counterexample`.

## Formalization Notes

See `Papers/arxiv_2409_11053/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.AdaptiveHuber Set
open scoped BigOperators ENNReal InnerProductSpace lp NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_11053

/-! ### 1. Literal Assumption (E) predicate and general variance-one disproof -/

section LiteralAssumpE

/-- Literal uncentered exponential bound stated in `manuscript.tex:186`
($\mathbb{E}[\exp(t \xi_j^2 / s_j)] \le \exp(C t^2)$), falsified in
`not_isFLRLiteralAssumpE_of_hasVariance_one`. -/
def IsFLRLiteralAssumpE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℝ)
    (s : ℕ → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ j : ℕ, 0 < s j ∧ ∀ t : ℝ,
    Integrable (fun ω ↦ Real.exp (t * ξ j ω ^ 2 / s j)) P ∧
      ∫ ω, Real.exp (t * ξ j ω ^ 2 / s j) ∂P ≤ Real.exp (C * t ^ 2)

/-- Definitional characterization of `IsFLRLiteralAssumpE`. -/
theorem isFLRLiteralAssumpE_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℝ)
    (s : ℕ → ℝ) (C : ℝ) :
    IsFLRLiteralAssumpE P ξ s C ↔
      0 < C ∧ ∀ j : ℕ, 0 < s j ∧ ∀ t : ℝ,
        Integrable (fun ω ↦ Real.exp (t * ξ j ω ^ 2 / s j)) P ∧
          ∫ ω, Real.exp (t * ξ j ω ^ 2 / s j) ∂P ≤ Real.exp (C * t ^ 2) :=
  Iff.rfl

@[simp, grind =]
theorem isFLRLiteralAssumpE_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℝ)
    (s : ℕ → ℝ) (C : ℝ) :
    IsFLRLiteralAssumpE P ξ s C ↔
      0 < C ∧ ∀ j : ℕ, 0 < s j ∧ ∀ t : ℝ,
        Integrable (fun ω ↦ Real.exp (t * ξ j ω ^ 2 / s j)) P ∧
          ∫ ω, Real.exp (t * ξ j ω ^ 2 / s j) ∂P ≤ Real.exp (C * t ^ 2) :=
  Iff.rfl

/-- Any probability space with standardized coordinate variance $\mathbb{E}[\xi_0^2] = s_0 > 0$
violates the literal uncentered bound $\mathbb{E}[\exp(t \xi_j^2 / s_j)] \le \exp(C t^2)$ for
every $C \in \mathbb{R}$. -/
theorem not_isFLRLiteralAssumpE_of_hasVariance_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {s : ℕ → ℝ} (hs : ∀ j, 0 < s j)
    (hvar : ∫ ω, ξ 0 ω ^ 2 ∂P = s 0) (C : ℝ) :
    ¬ IsFLRLiteralAssumpE P ξ s C := by
  rintro ⟨hC, h⟩
  obtain ⟨_, h0⟩ := h 0
  have hint_sq0 : Integrable (fun ω ↦ ξ 0 ω ^ 2) P := by
    by_contra hni; rw [integral_undef hni] at hvar; exact (hs 0).ne' hvar.symm
  have hint_sq : Integrable (fun ω ↦ ξ 0 ω ^ 2 / s 0) P := hint_sq0.div_const (s 0)
  have hint_val : ∫ ω, ξ 0 ω ^ 2 / s 0 ∂P = 1 := by
    rw [integral_div, hvar, div_self (hs 0).ne']
  set t : ℝ := min (1 / (4 * C)) (1 / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
  have hCt_le : C * t ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans_eq (by field_simp [hC.ne'])
  have hCt2_le_half : C * t ^ 2 ≤ 1 / 2 := by
    nlinarith [ht_pos.le, min_le_right (1 / (4 * C)) (1 / 2), hCt_le]
  obtain ⟨hint_exp, hle_exp⟩ := h0 t
  have hmono : 1 + t ≤ ∫ ω, Real.exp (t * ξ 0 ω ^ 2 / s 0) ∂P := by
    calc 1 + t = ∫ ω, (1 + t * (ξ 0 ω ^ 2 / s 0)) ∂P := by
          rw [integral_add (integrable_const 1) (hint_sq.const_mul t), integral_const,
            probReal_univ, one_smul, integral_const_mul, hint_val, mul_one]
      _ ≤ ∫ ω, Real.exp (t * ξ 0 ω ^ 2 / s 0) ∂P :=
          integral_mono ((integrable_const 1).add (hint_sq.const_mul t)) hint_exp fun ω ↦ by
            rw [mul_div_assoc]; linarith [Real.add_one_le_exp (t * (ξ 0 ω ^ 2 / s 0))]
  have hexp_ub : Real.exp (C * t ^ 2) ≤ 1 + 2 * (C * t ^ 2) := by
    set x := C * t ^ 2
    have hx0 : 0 ≤ x := by positivity
    have hx_sub : 0 < 1 - x := by linarith
    have h1 : 1 - x ≤ (Real.exp x)⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
    calc Real.exp x ≤ (1 - x)⁻¹ := by simpa only [inv_inv] using inv_anti₀ hx_sub h1
      _ ≤ 1 + 2 * x := by rw [inv_le_iff_one_le_mul₀ hx_sub]; nlinarith
  have h2Ct2 : 2 * (C * t ^ 2) ≤ t / 2 := by nlinarith [ht_pos.le, hCt_le]
  linarith

end LiteralAssumpE

/-! ### 2. Concrete $\ell^2(\mathbb{N}, \mathbb{R})$ Gaussian+Rademacher model -/

section L2NatModel

/-- Canonical orthonormal Hilbert basis of $\ell^2(\mathbb{N}, \mathbb{R})$ for the witness. -/
noncomputable def flrWitnessBasis : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)

/-- Definitional characterization of `flrWitnessBasis`. -/
theorem flrWitnessBasis_def :
    flrWitnessBasis = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _) := rfl

/-- Polynomially decaying eigenvalues $s_n = (n + 1)^{-2}$ on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def flrWitnessEig : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ (-2 : ℝ)

/-- Definitional characterization of `flrWitnessEig`. -/
theorem flrWitnessEig_def :
    flrWitnessEig = fun n : ℕ ↦ (n + 1 : ℝ) ^ (-2 : ℝ) := rfl

/-- Positive-definite trace-class diagonal covariance operator $\Gamma$ on
$\ell^2(\mathbb{N}, \mathbb{R})$ with eigenvalues `(n + 1) ^ (-2 : ℝ)`. -/
noncomputable def flrWitnessCov : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  ProbabilityTheory.hilbertBasisDiagCLM flrWitnessBasis flrWitnessEig

/-- Definitional characterization of `flrWitnessCov`. -/
theorem flrWitnessCov_def :
    flrWitnessCov = ProbabilityTheory.hilbertBasisDiagCLM flrWitnessBasis flrWitnessEig := rfl

/-- Local Borel measurable space on $\ell^2(\mathbb{N}, \mathbb{R})$ for the witness model. -/
noncomputable local instance instMeasurableSpaceL2Nat : MeasurableSpace ℓ^2(ℕ, ℝ) :=
  borel ℓ^2(ℕ, ℝ)

/-- Local `BorelSpace` instance matching `instMeasurableSpaceL2Nat`. -/
local instance instBorelSpaceL2Nat : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩

/-- Local separability instance on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable local instance instSeparableSpaceL2Nat :
    TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) :=
  lp.separableSpace (by norm_num)

/-- Product probability measure $\mathcal{N}(0, \Gamma) \otimes \mathrm{Rad}$ on
$\ell^2(\mathbb{N}, \mathbb{R}) \times \mathbb{R}$. -/
noncomputable def flrWitnessMeasure : Measure (ℓ^2(ℕ, ℝ) × ℝ) :=
  (ProbabilityTheory.hilbertGaussian (0 : ℓ^2(ℕ, ℝ)) flrWitnessCov).prod
    TauCeti.Probability.rademacherMeasure

/-- Definitional characterization of `flrWitnessMeasure`. -/
theorem flrWitnessMeasure_def :
    flrWitnessMeasure =
      (ProbabilityTheory.hilbertGaussian (0 : ℓ^2(ℕ, ℝ)) flrWitnessCov).prod
        TauCeti.Probability.rademacherMeasure := rfl

private lemma flrWitnessEig_pos (n : ℕ) : 0 < flrWitnessEig n := by
  rw [flrWitnessEig_def]; exact Real.rpow_pos_of_pos (by positivity) _

private lemma flrWitnessEig_summable : Summable flrWitnessEig := by
  have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
    Nat.succ_injective
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_succ, flrWitnessEig_def,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1), Real.rpow_two]

private lemma flrWitnessCov_props :
    ¬ FiniteDimensional ℝ ℓ^2(ℕ, ℝ) ∧
      0 ≤ flrWitnessCov ∧
      flrWitnessCov ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge ℓ^2(ℕ, ℝ)
          ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (flrWitnessCov : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      (∀ n, flrWitnessCov (flrWitnessBasis n) = flrWitnessEig n • flrWitnessBasis n) ∧
      flrWitnessCov.operatorTrace = ∑' n, flrWitnessEig n ∧
      (∀ lam : ℝ, 0 < lam → 0 < flrWitnessCov.effectiveDimension lam) := by
  have hwit := ContinuousLinearMap.witness_traceClass_effectiveDimension_lp_nat
  refine ⟨hwit.1, ?_, ?_, ?_, fun n ↦ ?_, ?_, fun lam hlam ↦ ?_⟩ <;>
    simpa only [flrWitnessCov_def, flrWitnessBasis_def, flrWitnessEig_def] using by
      first | exact hwit.2.1 | exact hwit.2.2.1 | exact hwit.2.2.2.1 |
        exact hwit.2.2.2.2.1 n | exact hwit.2.2.2.2.2.1 |
        exact (hwit.2.2.2.2.2.2.1 lam hlam).2.2.2.1

private lemma isProbabilityMeasure_flrWitnessMeasure :
    IsProbabilityMeasure flrWitnessMeasure := by
  rw [flrWitnessMeasure_def]; infer_instance

private lemma flrWitnessMeasure_map_fst :
    flrWitnessMeasure.map (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ)) =
      ProbabilityTheory.hilbertGaussian (0 : ℓ^2(ℕ, ℝ)) flrWitnessCov := by
  rw [flrWitnessMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

private lemma flrWitnessMeasure_map_snd :
    flrWitnessMeasure.map (Prod.snd : ℓ^2(ℕ, ℝ) × ℝ → ℝ) =
      TauCeti.Probability.rademacherMeasure := by
  rw [flrWitnessMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

private lemma hasGaussianLaw_flrWitnessX :
    HasGaussianLaw (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ)) flrWitnessMeasure := by
  have : IsGaussian (flrWitnessMeasure.map (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ))) := by
    rw [flrWitnessMeasure_map_fst]; infer_instance
  exact IsGaussian.hasGaussianLaw (P := flrWitnessMeasure) measurable_fst.aemeasurable

private lemma integral_flrWitnessX :
    ∫ ω : ℓ^2(ℕ, ℝ) × ℝ, ω.1 ∂flrWitnessMeasure = 0 := by
  have hmap : ∫ ω : ℓ^2(ℕ, ℝ) × ℝ, ω.1 ∂flrWitnessMeasure =
      ∫ x : ℓ^2(ℕ, ℝ), x ∂(flrWitnessMeasure.map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
  rw [hmap, flrWitnessMeasure_map_fst, ProbabilityTheory.integral_hilbertGaussian]

private lemma centeredCovarianceOperator_flrWitnessX :
    centeredCovarianceOperator (flrWitnessMeasure.map (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ))) =
      flrWitnessCov := by
  rw [flrWitnessMeasure_map_fst]
  exact ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0
    (ContinuousLinearMap.nonneg_iff_isPositive.mp flrWitnessCov_props.2.1)
    flrWitnessCov_props.2.2.1

private lemma integrable_comp_flrWitnessEps (f : ℝ → ℝ) :
    Integrable (fun ω : ℓ^2(ℕ, ℝ) × ℝ ↦ f ω.2) flrWitnessMeasure := by
  have hf : Integrable f (flrWitnessMeasure.map (Prod.snd : ℓ^2(ℕ, ℝ) × ℝ → ℝ)) := by
    rw [flrWitnessMeasure_map_snd]; exact TauCeti.Probability.integrable_rademacherMeasure f
  exact (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).mp hf

private lemma condExp_comp_flrWitnessEps (f : ℝ → ℝ) :
    flrWitnessMeasure[fun ω : ℓ^2(ℕ, ℝ) × ℝ ↦ f ω.2 |
        MeasurableSpace.comap (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ)) inferInstance] =ᵐ[
      flrWitnessMeasure]
      fun _ ↦ ∫ x, f x ∂TauCeti.Probability.rademacherMeasure := by
  have hprob : IsProbabilityMeasure flrWitnessMeasure := isProbabilityMeasure_flrWitnessMeasure
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    (measurable_fst : Measurable (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ))).comap_le
    (integrable_comp_flrWitnessEps f) (fun _ _ _ ↦ (integrable_const _).integrableOn) ?_
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rintro s ⟨t, ht, rfl⟩ _
  have hpre : (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ)) ⁻¹' t = t ×ˢ Set.univ := Set.prod_univ.symm
  have hmul : (fun ω : ℓ^2(ℕ, ℝ) × ℝ ↦ f ω.2) =
      fun ω ↦ (fun _ : ℓ^2(ℕ, ℝ) ↦ (1 : ℝ)) ω.1 * f ω.2 := by ext ω; simp
  rw [hpre, setIntegral_const, smul_eq_mul, flrWitnessMeasure_def, measureReal_prod_prod,
    probReal_univ, mul_one, hmul,
    setIntegral_prod_mul (fun _ : ℓ^2(ℕ, ℝ) ↦ (1 : ℝ)) f t Set.univ,
    setIntegral_const, smul_eq_mul, mul_one, setIntegral_univ]

/-- The concrete $\ell^2(\mathbb{N}, \mathbb{R})$ Gaussian+Rademacher model satisfies every
standing assumption of the paper: `H` is infinite-dimensional, `P` is a probability measure,
$X_0$ is centered Gaussian with covariance $\Gamma$, Assumption (A) holds with $C_A = 3^{1/4}$,
Assumption (B) holds for both $f_0 = 0$ and the nonzero eigenfunction $f_0 = b_0$, Assumption (C)
holds at $\beta = 1$, Assumption (D) holds with $(\kappa, v_\kappa) = (2, 1)$, and repaired
Assumption (E) holds with $K = 1$. -/
theorem flrWitness_standing_assumptions :
    ¬ FiniteDimensional ℝ ℓ^2(ℕ, ℝ) ∧
      IsProbabilityMeasure flrWitnessMeasure ∧
      HasGaussianLaw (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ)) flrWitnessMeasure ∧
      ∫ ω : ℓ^2(ℕ, ℝ) × ℝ, ω.1 ∂flrWitnessMeasure = 0 ∧
      centeredCovarianceOperator
        (flrWitnessMeasure.map (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ))) = flrWitnessCov ∧
      IsFLRAssumpA flrWitnessMeasure Prod.fst ((3 : ℝ) ^ ((1 : ℝ) / 4)) ∧
      (∀ r : ℝ, 0 ≤ r → IsFLRAssumpB flrWitnessCov 0 r 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        flrWitnessBasis 0 ≠ 0 ∧
          IsFLRAssumpB flrWitnessCov (flrWitnessBasis 0) r (flrWitnessEig 0 ^ (-r))) ∧
      IsFLRAssumpC flrWitnessCov 1 flrWitnessCov.operatorTrace ∧
      IsFLRAssumpD flrWitnessMeasure Prod.fst Prod.snd 2 1 ∧
      IsFLRAssumpE flrWitnessMeasure Prod.fst flrWitnessBasis flrWitnessEig 1 := by
  have hprob : IsProbabilityMeasure flrWitnessMeasure := isProbabilityMeasure_flrWitnessMeasure
  obtain ⟨hnot_fd, hΓ_nn, hΓ_tc, hker, heig, htr, _⟩ := flrWitnessCov_props
  have hgauss := hasGaussianLaw_flrWitnessX
  have hmean := integral_flrWitnessX
  have hcov := centeredCovarianceOperator_flrWitnessX
  have hA : IsFLRAssumpA flrWitnessMeasure Prod.fst ((3 : ℝ) ^ ((1 : ℝ) / 4)) :=
    isFLRAssumpA_of_hasGaussianLaw hgauss hmean (by rw [hcov]; exact hker)
  have hB0 : ∀ r : ℝ, 0 ≤ r → IsFLRAssumpB flrWitnessCov 0 r 1 := fun r hr ↦ by
    rw [isFLRAssumpB_iff]; exact ⟨hr, zero_lt_one, 0, by simp, (map_zero _).symm⟩
  have hB_b0 : ∀ r : ℝ, 0 ≤ r →
      flrWitnessBasis 0 ≠ 0 ∧
        IsFLRAssumpB flrWitnessCov (flrWitnessBasis 0) r (flrWitnessEig 0 ^ (-r)) := fun r hr ↦ by
    refine ⟨fun h0 ↦ by have h1 := flrWitnessBasis.orthonormal.1 0; simp [h0] at h1, ?_⟩
    rw [isFLRAssumpB_iff]
    refine ⟨hr, Real.rpow_pos_of_pos (flrWitnessEig_pos 0) _,
      (flrWitnessEig 0 ^ (-r)) • flrWitnessBasis 0, ?_, ?_⟩
    · rw [norm_smul, flrWitnessBasis.orthonormal.1 0, mul_one, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (flrWitnessEig_pos 0) _)]
    · have hpow : flrWitnessCov.posRpow r (flrWitnessBasis 0) =
          flrWitnessEig 0 ^ r • flrWitnessBasis 0 :=
        ContinuousLinearMap.posRpow_apply_of_apply_eq_smul (μ := flrWitnessEig 0)
          hΓ_nn hr (heig 0)
      rw [map_smul, hpow, smul_smul, ← Real.rpow_add (flrWitnessEig_pos 0), neg_add_cancel,
        Real.rpow_zero, one_smul]
  have htr_pos : 0 < flrWitnessCov.operatorTrace := by
    rw [htr]
    exact (flrWitnessEig_pos 0).trans_le
      (flrWitnessEig_summable.le_tsum 0 fun n _ ↦ (flrWitnessEig_pos n).le)
  have hD : IsFLRAssumpD flrWitnessMeasure Prod.fst Prod.snd 2 1 := by
    rw [isFLRAssumpD_iff]
    refine ⟨by norm_num, zero_lt_one, measurable_fst, integrable_comp_flrWitnessEps id,
      integrable_comp_flrWitnessEps (fun x ↦ |x| ^ (1 + (2 : ℝ))), ?_, ?_⟩
    · have hce := condExp_comp_flrWitnessEps (f := fun x : ℝ ↦ x)
      rw [TauCeti.Probability.integral_id_rademacherMeasure] at hce
      exact hce
    · have hce := condExp_comp_flrWitnessEps (f := fun x : ℝ ↦ |x| ^ (1 + (2 : ℝ)))
      have hint : ∫ x : ℝ, |x| ^ (1 + (2 : ℝ)) ∂TauCeti.Probability.rademacherMeasure = 1 := by
        rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
      rw [hint] at hce
      exact hce.le
  have hE : IsFLRAssumpE flrWitnessMeasure Prod.fst flrWitnessBasis flrWitnessEig 1 :=
    isFLRAssumpE_of_hasGaussianLaw hgauss hmean flrWitnessBasis flrWitnessEig
      flrWitnessEig_pos flrWitnessEig_summable fun j ↦ by rw [hcov]; exact heig j
  exact ⟨hnot_fd, hprob, hgauss, hmean, hcov, hA, hB0, hB_b0,
    isFLRAssumpC_one hΓ_nn hΓ_tc htr_pos, hD, hE⟩

/-! ### 3. Counterexamples to the literal source statements -/

/-- **Erratum #1 (`manuscript.tex:186`)**: on the concrete $\ell^2(\mathbb{N}, \mathbb{R})$
Gaussian+Rademacher model satisfying Assumptions (A), (C), and repaired (E), the literal
uncentered quadratic MGF inequality `IsFLRLiteralAssumpE` fails for every $C \in \mathbb{R}$. -/
theorem erratum_literalAssumpE_counterexample :
    IsProbabilityMeasure flrWitnessMeasure ∧
      IsFLRAssumpA flrWitnessMeasure Prod.fst ((3 : ℝ) ^ ((1 : ℝ) / 4)) ∧
      IsFLRAssumpC flrWitnessCov 1 flrWitnessCov.operatorTrace ∧
      IsFLRAssumpE flrWitnessMeasure Prod.fst flrWitnessBasis flrWitnessEig 1 ∧
      ∀ C : ℝ,
        ¬ IsFLRLiteralAssumpE flrWitnessMeasure
          (fun j ω ↦ ⟪ω.1, flrWitnessBasis j⟫_ℝ) flrWitnessEig C := by
  have ⟨_, hP, _, hmean, hcov, hA, _, _, hC, _, hE⟩ := flrWitness_standing_assumptions
  refine ⟨hP, hA, hC, hE, fun C ↦ ?_⟩
  have hvar : ∫ ω : ℓ^2(ℕ, ℝ) × ℝ, ⟪ω.1, flrWitnessBasis 0⟫_ℝ ^ 2 ∂flrWitnessMeasure =
      flrWitnessEig 0 := by
    have hcov_eq := inner_centeredCovarianceOperator_map_eq_integral hA.memLp_two hmean
      (flrWitnessBasis 0) (flrWitnessBasis 0)
    rw [hcov, flrWitnessCov_props.2.2.2.2.1 0, real_inner_smul_left, real_inner_self_eq_norm_sq,
      flrWitnessBasis.orthonormal.1 0, one_pow, mul_one] at hcov_eq
    simpa only [sq] using hcov_eq.symm
  exact not_isFLRLiteralAssumpE_of_hasVariance_one flrWitnessEig_pos hvar C

private lemma ae_huberDeriv_flrWitnessEps {γ : ℝ} (hγ : 1 ≤ γ) :
    (fun ω : ℓ^2(ℕ, ℝ) × ℝ ↦ AdaptiveHuber.huberDeriv γ ω.2) =ᵐ[flrWitnessMeasure]
      Prod.snd := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    flrWitnessMeasure_map_snd] with ω hω
  exact AdaptiveHuber.huberDeriv_of_abs_le (by rcases hω with h | h <;> simp [h, hγ])

/-- **Erratum #2, Part 1 (, `manuscript.tex:545`)**: on the concrete
$\ell^2(\mathbb{N}, \mathbb{R})$ Gaussian+Rademacher model satisfying Assumptions (A),
(D) at $\kappa = 2 > 1$, $v_2 = 1$, and (E), for every $\gamma > 2$ the conditional second moment
$\mathbb{E}[\psi_\gamma(\varepsilon_0)^2 \mid X_0] = 1$ almost surely, refuting the unsaturated
upper bound $2 v_\kappa \gamma^{1 - \kappa} = 2 \gamma^{-1} < 1$. -/
theorem erratum_lemMoment_gt_one_counterexample :
    IsProbabilityMeasure flrWitnessMeasure ∧
      IsFLRAssumpA flrWitnessMeasure Prod.fst ((3 : ℝ) ^ ((1 : ℝ) / 4)) ∧
      IsFLRAssumpD flrWitnessMeasure Prod.fst Prod.snd 2 1 ∧
      IsFLRAssumpE flrWitnessMeasure Prod.fst flrWitnessBasis flrWitnessEig 1 ∧
      ∀ γ : ℝ, 2 < γ →
        flrWitnessMeasure[fun ω : ℓ^2(ℕ, ℝ) × ℝ ↦ AdaptiveHuber.huberDeriv γ ω.2 ^ 2 |
          MeasurableSpace.comap (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ)) inferInstance] =ᵐ[
          flrWitnessMeasure] (fun _ ↦ 1) ∧
        ¬ (flrWitnessMeasure[fun ω : ℓ^2(ℕ, ℝ) × ℝ ↦ AdaptiveHuber.huberDeriv γ ω.2 ^ 2 |
            MeasurableSpace.comap (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ)) inferInstance] ≤ᵐ[
            flrWitnessMeasure] fun _ ↦ 2 * (1 : ℝ) * γ ^ (1 - (2 : ℝ))) := by
  have ⟨_, hP, _, _, _, hA, _, _, _, hD, hE⟩ := flrWitness_standing_assumptions
  refine ⟨hP, hA, hD, hE, fun γ hγ ↦ ?_⟩
  have hae : (fun ω : ℓ^2(ℕ, ℝ) × ℝ ↦ AdaptiveHuber.huberDeriv γ ω.2 ^ 2) =ᵐ[
      flrWitnessMeasure] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_huberDeriv_flrWitnessEps (by linarith),
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        flrWitnessMeasure_map_snd] with ω hhub hrad
    rw [hhub]; rcases hrad with h1 | h1 <;> simp [h1]
  have hce_eq :
      flrWitnessMeasure[fun ω : ℓ^2(ℕ, ℝ) × ℝ ↦ AdaptiveHuber.huberDeriv γ ω.2 ^ 2 |
          MeasurableSpace.comap (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ)) inferInstance] =ᵐ[
        flrWitnessMeasure] fun _ ↦ (1 : ℝ) :=
    (condExp_congr_ae hae).trans
      (EventuallyEq.of_eq (condExp_const measurable_fst.comap_le (1 : ℝ)))
  refine ⟨hce_eq, fun hle ↦ ?_⟩
  obtain ⟨_, hω⟩ := (hce_eq.symm.trans_le hle).exists
  have hlt : 2 * (1 : ℝ) * γ ^ (1 - (2 : ℝ)) < 1 := by
    rw [show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, mul_one, ← div_eq_mul_inv]
    exact (div_lt_one (by linarith)).mpr hγ
  linarith

private lemma integral_norm_sq_invSqrt_flrWitnessX {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω : ℓ^2(ℕ, ℝ) × ℝ,
        ‖ContinuousLinearMap.invSqrt (flrWitnessCov + lam • (1 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)))
          ω.1‖ ^ 2 ∂flrWitnessMeasure =
      flrWitnessCov.effectiveDimension lam := by
  have hprob : IsProbabilityMeasure flrWitnessMeasure := isProbabilityMeasure_flrWitnessMeasure
  set S : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
    flrWitnessCov + lam • (1 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ))
  set T : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := ContinuousLinearMap.invSqrt S
  let Y : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ) := T ∘ Prod.fst
  have hY2 : MemLp Y 2 flrWitnessMeasure := (hasGaussianLaw_flrWitnessX.map T).memLp_two
  have hY_mean : ∫ ω : ℓ^2(ℕ, ℝ) × ℝ, Y ω ∂flrWitnessMeasure = 0 := by
    change ∫ ω, T ω.1 ∂flrWitnessMeasure = 0
    rw [T.integral_comp_comm hasGaussianLaw_flrWitnessX.integrable, integral_flrWitnessX,
      map_zero]
  have hY_cov :
      centeredCovarianceOperator (flrWitnessMeasure.map Y) = T ∘L flrWitnessCov ∘L T := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [inner_centeredCovarianceOperator_map_eq_integral hY2 hY_mean u v]
    have hTsa : T.adjoint = T := ContinuousLinearMap.adjoint_invSqrt S
    have hpt (ω : ℓ^2(ℕ, ℝ) × ℝ) :
        ⟪Y ω, u⟫_ℝ * ⟪Y ω, v⟫_ℝ = ⟪ω.1, T u⟫_ℝ * ⟪ω.1, T v⟫_ℝ := by
      change ⟪T ω.1, u⟫_ℝ * ⟪T ω.1, v⟫_ℝ = ⟪ω.1, T u⟫_ℝ * ⟪ω.1, T v⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_right T ω.1 u,
        ← ContinuousLinearMap.adjoint_inner_right T ω.1 v, hTsa]
    simp_rw [hpt]
    rw [← inner_centeredCovarianceOperator_map_eq_integral hasGaussianLaw_flrWitnessX.memLp_two
      integral_flrWitnessX (T u) (T v), centeredCovarianceOperator_flrWitnessX]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right T (flrWitnessCov (T u)) v, hTsa]
  have hSsp : IsStrictlyPositive S :=
    ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp flrWitnessCov_props.2.1).isSelfAdjoint.add
        (by rw [IsSelfAdjoint, star_smul, star_trivial, star_one]))
      hlam (le_add_of_nonneg_left flrWitnessCov_props.2.1)
  have hΓ_fin : flrWitnessCov.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] using flrWitnessCov_props.2.2.1
  have hTΓ_fin : (T ∘L flrWitnessCov).nuclearENorm < ∞ := by
    have hle := ContinuousLinearMap.nuclearENorm_comp_comp_le T flrWitnessCov (.id ℝ ℓ^2(ℕ, ℝ))
    rw [ContinuousLinearMap.comp_id] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hΓ_fin) eNorm_lt_top)
  calc ∫ ω : ℓ^2(ℕ, ℝ) × ℝ, ‖T ω.1‖ ^ 2 ∂flrWitnessMeasure
      = (centeredCovarianceOperator (flrWitnessMeasure.map Y)).operatorTrace :=
        (operatorTrace_centeredCovarianceOperator_map_eq_integral hY2 hY_mean).symm
    _ = ((T ∘L flrWitnessCov) ∘L T).operatorTrace := by
        rw [hY_cov, ContinuousLinearMap.comp_assoc]
    _ = (T ∘L (T ∘L flrWitnessCov)).operatorTrace :=
        (ContinuousLinearMap.operatorTrace_comp_comm hTΓ_fin T).symm
    _ = (Ring.inverse S ∘L flrWitnessCov).operatorTrace := by
        rw [← ContinuousLinearMap.comp_assoc,
          ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hSsp]
    _ = flrWitnessCov.effectiveDimension lam :=
        (ContinuousLinearMap.effectiveDimension_eq_operatorTrace flrWitnessCov_props.2.1
          flrWitnessCov_props.2.2.1 hlam).symm

/-- **Erratum #2, Part 2 (, `manuscript.tex:506–509`)**: on the concrete
$\ell^2(\mathbb{N}, \mathbb{R})$ Gaussian+Rademacher model satisfying Assumptions (A), (D) at
$\kappa = 2 > 1$, $v_2 = 1$, and (E), for every constant $C \in \mathbb{R}$ and every
$\lambda > 0$, choosing $\gamma = \max(2, 2 \max(C, 1))$ gives
$\mathbb{E}[\|(\Gamma + \lambda I)^{-1/2} \eta_0 X_0\|^2] = \mathcal{N}(\lambda) > 0$, refuting
the unsaturated bound $C v_\kappa \gamma^{1 - \kappa} \mathcal{N}(\lambda)$. -/
theorem erratum_lemEp_gt_one_counterexample :
    IsProbabilityMeasure flrWitnessMeasure ∧
      IsFLRAssumpA flrWitnessMeasure Prod.fst ((3 : ℝ) ^ ((1 : ℝ) / 4)) ∧
      IsFLRAssumpD flrWitnessMeasure Prod.fst Prod.snd 2 1 ∧
      IsFLRAssumpE flrWitnessMeasure Prod.fst flrWitnessBasis flrWitnessEig 1 ∧
      ∀ C lam : ℝ, 0 < lam →
        let γ : ℝ := max 2 (2 * max C 1)
        let mX : MeasurableSpace (ℓ^2(ℕ, ℝ) × ℝ) :=
          MeasurableSpace.comap (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ)) inferInstance
        (∫ ω : ℓ^2(ℕ, ℝ) × ℝ,
            ‖ContinuousLinearMap.invSqrt (flrWitnessCov + lam • (1 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)))
              ((AdaptiveHuber.huberDeriv γ ω.2 -
                flrWitnessMeasure[fun ω' : ℓ^2(ℕ, ℝ) × ℝ ↦
                  AdaptiveHuber.huberDeriv γ ω'.2 | mX] ω) • ω.1)‖ ^ 2 ∂flrWitnessMeasure =
          flrWitnessCov.effectiveDimension lam) ∧
        0 < flrWitnessCov.effectiveDimension lam ∧
        ¬ (∫ ω : ℓ^2(ℕ, ℝ) × ℝ,
              ‖ContinuousLinearMap.invSqrt
                (flrWitnessCov + lam • (1 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)))
                ((AdaptiveHuber.huberDeriv γ ω.2 -
                  flrWitnessMeasure[fun ω' : ℓ^2(ℕ, ℝ) × ℝ ↦
                    AdaptiveHuber.huberDeriv γ ω'.2 | mX] ω) • ω.1)‖ ^ 2 ∂flrWitnessMeasure ≤
            C * (1 : ℝ) * γ ^ (1 - (2 : ℝ)) * flrWitnessCov.effectiveDimension lam) := by
  have ⟨_, hP, _, _, _, hA, _, _, _, hD, hE⟩ := flrWitness_standing_assumptions
  refine ⟨hP, hA, hD, hE, fun C lam hlam ↦ ?_⟩
  dsimp only
  set γ : ℝ := max 2 (2 * max C 1)
  have hγ1 : 1 ≤ γ := by linarith [le_max_left (2 : ℝ) (2 * max C 1)]
  have hce0 :
      flrWitnessMeasure[fun ω' : ℓ^2(ℕ, ℝ) × ℝ ↦ AdaptiveHuber.huberDeriv γ ω'.2 |
          MeasurableSpace.comap (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ)) inferInstance] =ᵐ[
        flrWitnessMeasure] 0 :=
    (condExp_congr_ae (ae_huberDeriv_flrWitnessEps hγ1)).trans hD.2.2.2.2.2.1
  set T := ContinuousLinearMap.invSqrt
    (flrWitnessCov + lam • (1 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)))
  have heq :
      ∫ ω : ℓ^2(ℕ, ℝ) × ℝ,
          ‖T ((AdaptiveHuber.huberDeriv γ ω.2 -
            flrWitnessMeasure[fun ω' : ℓ^2(ℕ, ℝ) × ℝ ↦ AdaptiveHuber.huberDeriv γ ω'.2 |
              MeasurableSpace.comap (Prod.fst : ℓ^2(ℕ, ℝ) × ℝ → ℓ^2(ℕ, ℝ)) inferInstance] ω) •
            ω.1)‖ ^ 2 ∂flrWitnessMeasure =
        flrWitnessCov.effectiveDimension lam := by
    refine (integral_congr_ae ?_).trans (integral_norm_sq_invSqrt_flrWitnessX hlam)
    filter_upwards [ae_huberDeriv_flrWitnessEps hγ1, hce0,
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        flrWitnessMeasure_map_snd] with ω hhub hce hrad
    rw [hhub, hce, Pi.zero_apply, sub_zero, map_smul, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, (by rcases hrad with h1 | h1 <;> simp [h1] : ω.2 ^ 2 = 1), one_mul]
  have hdim_pos : 0 < flrWitnessCov.effectiveDimension lam :=
    flrWitnessCov_props.2.2.2.2.2.2 lam hlam
  refine ⟨heq, hdim_pos, fun hle ↦ ?_⟩
  rw [heq] at hle
  have hM : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hγ_inv : γ ^ (1 - (2 : ℝ)) ≤ (2 * max C 1)⁻¹ := by
    rw [show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    exact inv_anti₀ (by positivity) (le_max_right 2 (2 * max C 1))
  have hCγ : C * (1 : ℝ) * γ ^ (1 - (2 : ℝ)) ≤ 1 / 2 := by
    have h1 : C * (1 : ℝ) * γ ^ (1 - (2 : ℝ)) ≤ max C 1 * (2 * max C 1)⁻¹ := by
      rw [mul_one]
      exact mul_le_mul (le_max_left C 1) hγ_inv (Real.rpow_nonneg (by linarith) _) hM.le
    exact h1.trans_eq (by field_simp [hM.ne'])
  have hle_half := hle.trans (mul_le_mul_of_nonneg_right hCγ hdim_pos.le)
  linarith

end L2NatModel

end Papers.arxiv_2409_11053
