module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, Suddhasattwa Das, "Image
   denoising as a conditional expectation", arXiv:2505.21546 (v1),
   https://arxiv.org/abs/2505.21546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2505_21546.ConditionalBridge
public import Papers.arxiv_2505_21546.CounterexampleKernels
public import Papers.arxiv_2505_21546.Kernels

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Formal Refutations of Irreparably False Continuum Claims in `arXiv:2505.21546v1`

Provides unconditional, standard-Lean-axioms-only formal disproofs under all standing assumptions
(`A:1`–`A:5`) and stated local hypotheses for the irreparably false continuum claims in
Chakroborty and Das (2025) (with discrete convergence refutations in `DiscreteRefutations.lean`):

- `standingAssumptions_unitSquare_witness`: concrete joint non-vacuity witness of
  `StandingAssumptions` on `[0, 1]²`.
- `refute_eqn_def_err_1`: refutes the noise-residual equivalence `eqn:def:err:1` vs.
  `eqn:def:err:2` and `eqn:def:err:7` (`main.tex:579–581, 586, 595`).
- `refute_eqn_approx_1_bounded`, `refute_eqn_approx_1_continuous_nonuniversal`: refutes the
  density claim `eqn:approx:1` (`main.tex:604–610`) both in `B([0, 1]²)` for every continuous SPD
  kernel and on `C([0, 1]²)` for `nonUnivZeroMeanCosKernel`.
- `refute_lem_scheme_6`, `refute_lem_scheme_6_weak_limit`: refutes Lemma 1 (`lem:scheme:6`,
  `main.tex:377–384`) under all standing hypotheses and `fbar ∈ ℋ`, both via reflection symmetry
  for `p ≡ 1` and via failure of weak convergence of `\tilde{P}^β f` for `markovGaussianKernel`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2505_21546

/-! ### Common Points, Reflection Symmetry, and Non-Vacuity Witness -/

private def originPt : unitSquare :=
  ⟨0, mem_unitSquare_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩

private def cornerPt : unitSquare :=
  ⟨WithLp.toLp 2 ![1, 1],
    toLp_fin2_mem_unitSquare ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩⟩

/-- Symmetric `n`-point diagonal midpoint grid `((i + 1/2) / n, (i + 1/2) / n)` in `unitSquare`. -/
def unitSquareDiagGrid (n : ℕ) (i : Fin n) : unitSquare :=
  let t : ℝ := ((i.1 : ℝ) + 1 / 2) / (n : ℝ)
  have hmem : t ∈ Icc (0 : ℝ) 1 := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by
      subst h; exact Fin.elim0 i)
    have hi : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    exact ⟨by positivity, (div_le_one hn).mpr (by linarith)⟩
  ⟨WithLp.toLp 2 ![t, t], toLp_fin2_mem_unitSquare hmem hmem⟩

/-- Definitional unfolding of `unitSquareDiagGrid`. -/
theorem unitSquareDiagGrid_def (n : ℕ) (i : Fin n) :
    (unitSquareDiagGrid n i : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![((i.1 : ℝ) + 1 / 2) / (n : ℝ), ((i.1 : ℝ) + 1 / 2) / (n : ℝ)] := by
  rfl

/-- Coordinate evaluation of `unitSquareDiagGrid`. -/
@[simp, grind =]
theorem unitSquareDiagGrid_apply (n : ℕ) (i : Fin n) (j : Fin 2) :
    (unitSquareDiagGrid n i).1 j = ((i.1 : ℝ) + 1 / 2) / (n : ℝ) := by
  fin_cases j <;> rfl

private def reflectUnitSquare (x : unitSquare) : unitSquare :=
  ⟨WithLp.toLp 2 ![1 - x.1 0, 1 - x.1 1],
    toLp_fin2_mem_unitSquare
      ⟨by linarith [(mem_unitSquare_iff.mp x.2).1.2], by linarith [(mem_unitSquare_iff.mp x.2).1.1]⟩
      ⟨by linarith [(mem_unitSquare_iff.mp x.2).2.2],
       by linarith [(mem_unitSquare_iff.mp x.2).2.1]⟩⟩

private theorem reflectUnitSquare_involutive (x : unitSquare) :
    reflectUnitSquare (reflectUnitSquare x) = x := by
  ext i; fin_cases i <;> simp [reflectUnitSquare]

private theorem reflectUnitSquare_originPt : reflectUnitSquare originPt = cornerPt := by
  ext i; fin_cases i <;> simp [reflectUnitSquare, originPt, cornerPt]

private theorem continuous_reflectUnitSquare : Continuous reflectUnitSquare := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have h0 : Continuous fun x : unitSquare ↦ x.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val
  have h1 : Continuous fun x : unitSquare ↦ x.1 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val
  fin_cases i
  · exact continuous_const.sub h0
  · exact continuous_const.sub h1

private theorem dist_reflectUnitSquare (x y : unitSquare) :
    dist (reflectUnitSquare x) (reflectUnitSquare y) = dist x y := by
  have hsq : dist (reflectUnitSquare x) (reflectUnitSquare y) ^ 2 = dist x y ^ 2 := by
    change ‖(reflectUnitSquare x : EuclideanSpace ℝ (Fin 2)) - reflectUnitSquare y‖ ^ 2 =
      ‖(x : EuclideanSpace ℝ (Fin 2)) - y‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [reflectUnitSquare, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [dist_nonneg (x := reflectUnitSquare x) (y := reflectUnitSquare y),
    dist_nonneg (x := x) (y := y)]

private theorem gaussianKernel_reflectUnitSquare (δ : ℝ) (x y : unitSquare) :
    gaussianKernel δ (reflectUnitSquare x) (reflectUnitSquare y) = gaussianKernel δ x y := by
  simp only [gaussianKernel_apply, dist_reflectUnitSquare]

private theorem gaussianKernel_originPt_cornerPt :
    gaussianKernel 1 originPt cornerPt = Real.exp (-2) := by
  have hsq : dist originPt cornerPt ^ 2 = 2 := by
    change ‖(originPt : EuclideanSpace ℝ (Fin 2)) - cornerPt‖ ^ 2 = 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [originPt, cornerPt]; norm_num
  rw [gaussianKernel_apply, hsq]; ring_nf

private theorem integral_unitInterval_reflect (φ : ℝ → ℝ) :
    ∫ t : Icc (0 : ℝ) 1, φ (1 - t.1) ∂unitIntervalMeasure =
      ∫ t : Icc (0 : ℝ) 1, φ t.1 ∂unitIntervalMeasure := by
  rw [integral_unitIntervalMeasure (fun t ↦ φ (1 - t)), integral_unitIntervalMeasure φ]
  simp [intervalIntegral.integral_comp_sub_left]

private theorem measurePreserving_reflectUnitSquare :
    MeasurePreserving reflectUnitSquare uniformUnitSquare uniformUnitSquare := by
  refine ⟨continuous_reflectUnitSquare.measurable, ?_⟩
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hf_int : Integrable (fun x : unitSquare ↦ f x) uniformUnitSquare :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_comp_int : Integrable (fun x : unitSquare ↦ f (reflectUnitSquare x)) uniformUnitSquare :=
    (f.continuous.comp continuous_reflectUnitSquare).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_map continuous_reflectUnitSquare.measurable.aemeasurable
    f.continuous.aestronglyMeasurable, integral_uniformUnitSquare hf_comp_int,
    integral_uniformUnitSquare hf_int]
  have hinner : ∀ t₀ : Icc (0 : ℝ) 1,
      (∫ t₁ : Icc (0 : ℝ) 1,
        f (reflectUnitSquare
          ⟨WithLp.toLp 2 ![t₀.1, t₁.1], toLp_fin2_mem_unitSquare t₀.2 t₁.2⟩)
        ∂unitIntervalMeasure) =
      ∫ t₁ : Icc (0 : ℝ) 1,
        f ⟨WithLp.toLp 2 ![1 - t₀.1, t₁.1],
          toLp_fin2_mem_unitSquare ⟨by linarith [t₀.2.2], by linarith [t₀.2.1]⟩ t₁.2⟩
        ∂unitIntervalMeasure := by
    intro t₀
    let ψ : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then
      f ⟨WithLp.toLp 2 ![1 - t₀.1, s],
        toLp_fin2_mem_unitSquare ⟨by linarith [t₀.2.2], by linarith [t₀.2.1]⟩ hs⟩ else 0
    have h1 : (fun t₁ : Icc (0 : ℝ) 1 ↦
        f (reflectUnitSquare
          ⟨WithLp.toLp 2 ![t₀.1, t₁.1], toLp_fin2_mem_unitSquare t₀.2 t₁.2⟩)) =
        fun t₁ : Icc (0 : ℝ) 1 ↦ ψ (1 - t₁.1) := by
      ext t₁
      have hm : 1 - t₁.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t₁.2.2], by linarith [t₁.2.1]⟩
      dsimp only [ψ]
      rw [dite_eq_left_of_eq_true (eq_true hm)]
      congr 1
    have h2 : (fun t₁ : Icc (0 : ℝ) 1 ↦
        f ⟨WithLp.toLp 2 ![1 - t₀.1, t₁.1],
          toLp_fin2_mem_unitSquare ⟨by linarith [t₀.2.2], by linarith [t₀.2.1]⟩ t₁.2⟩) =
        fun t₁ : Icc (0 : ℝ) 1 ↦ ψ t₁.1 := by
      ext t₁; dsimp only [ψ]; rw [dite_eq_left_of_eq_true (eq_true t₁.2)]
    rw [h1, h2, integral_unitInterval_reflect ψ]
  simp_rw [hinner]
  let Φ : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then
    ∫ t₁ : Icc (0 : ℝ) 1,
      f ⟨WithLp.toLp 2 ![s, t₁.1], toLp_fin2_mem_unitSquare hs t₁.2⟩ ∂unitIntervalMeasure else 0
  have h1 : (fun t₀ : Icc (0 : ℝ) 1 ↦
      ∫ t₁ : Icc (0 : ℝ) 1,
        f ⟨WithLp.toLp 2 ![1 - t₀.1, t₁.1],
          toLp_fin2_mem_unitSquare ⟨by linarith [t₀.2.2], by linarith [t₀.2.1]⟩ t₁.2⟩
        ∂unitIntervalMeasure) = fun t₀ : Icc (0 : ℝ) 1 ↦ Φ (1 - t₀.1) := by
    ext t₀
    have hm : 1 - t₀.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t₀.2.2], by linarith [t₀.2.1]⟩
    dsimp only [Φ]; rw [dite_eq_left_of_eq_true (eq_true hm)]
  have h2 : (fun t₀ : Icc (0 : ℝ) 1 ↦
      ∫ t₁ : Icc (0 : ℝ) 1,
        f ⟨WithLp.toLp 2 ![t₀.1, t₁.1], toLp_fin2_mem_unitSquare t₀.2 t₁.2⟩
        ∂unitIntervalMeasure) = fun t₀ : Icc (0 : ℝ) 1 ↦ Φ t₀.1 := by
    ext t₀; dsimp only [Φ]; rw [dite_eq_left_of_eq_true (eq_true t₀.2)]
  rw [h1, h2, integral_unitInterval_reflect Φ]

private theorem integral_reflectUnitSquare (g : unitSquare → ℝ) :
    ∫ x, g (reflectUnitSquare x) ∂uniformUnitSquare = ∫ x, g x ∂uniformUnitSquare :=
  measurePreserving_reflectUnitSquare.integral_comp'
    (f := { toFun := reflectUnitSquare, invFun := reflectUnitSquare,
            left_inv := reflectUnitSquare_involutive, right_inv := reflectUnitSquare_involutive,
            measurable_toFun := continuous_reflectUnitSquare.measurable,
            measurable_invFun := continuous_reflectUnitSquare.measurable }) g

private theorem isContinuousSPD_gaussianKernel_unitSquare :
    IsContinuousSPD (fun x y : unitSquare ↦ gaussianKernel 1 x y) := by
  have heq : (fun x y : unitSquare ↦ gaussianKernel 1 x y) =
      fun x y : unitSquare ↦ gaussianKernel 1 (x : EuclideanSpace ℝ (Fin 2)) y := by
    ext x y; simp only [gaussianKernel_apply]; rfl
  rw [heq]
  exact isContinuousSPD_gaussianKernel_subtype one_pos unitSquare

/-- Explicit joint non-vacuity witness of `StandingAssumptions` (`A:1`–`A:5`) on `unitSquare`
with `exampleSinusoid Real.pi`, `uniformUnitSquare`, `gaussianNoiseKernel 1`, and
`gaussianKernel 1`. -/
theorem standingAssumptions_unitSquare_witness :
    StandingAssumptions unitSquare
      (fun x : unitSquare ↦ exampleSinusoid Real.pi x.1)
      uniformUnitSquare
      (gaussianNoiseKernel 1)
      (jointMeasure uniformUnitSquare (gaussianNoiseKernel 1))
      (fun x y : unitSquare ↦ gaussianKernel 1 x y) := by
  refine ⟨?_, inferInstance, inferInstance, hasZeroMeanNoiseKernel_gaussian uniformUnitSquare 1,
    hasJointMarginal_jointMeasure uniformUnitSquare (gaussianNoiseKernel 1),
    isContinuousSPD_gaussianKernel_unitSquare⟩
  have hbase := hasTrueImage_iff.mp (hasTrueImage_exampleSinusoid Real.pi)
  exact hasTrueImage_iff.mpr ⟨hbase.1.comp continuous_subtype_val, fun x ↦ hbase.2 x.1⟩

private theorem hasTrueImage_gaussianSection :
    HasTrueImage (fun x : unitSquare ↦ gaussianKernel 1 originPt x) :=
  hasTrueImage_iff.mpr ⟨(continuous_gaussianKernel (Z := unitSquare) 1).comp
    (continuous_const.prodMk continuous_id),
    fun x ↦ ⟨(gaussianKernel_pos 1 originPt x).le, gaussianKernel_le_one zero_le_one originPt x⟩⟩

private theorem standingAssumptions_nonUniv_constOne :
    StandingAssumptions unitSquare
      (fun _ : unitSquare ↦ (1 : ℝ))
      uniformUnitSquare
      (gaussianNoiseKernel 1)
      (jointMeasure uniformUnitSquare (gaussianNoiseKernel 1))
      nonUnivZeroMeanCosKernel :=
  ⟨hasTrueImage_iff.mpr ⟨continuous_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩,
    inferInstance, inferInstance, hasZeroMeanNoiseKernel_gaussian uniformUnitSquare 1,
    hasJointMarginal_jointMeasure uniformUnitSquare (gaussianNoiseKernel 1),
    isContinuousSPD_nonUnivZeroMeanCosKernel⟩

private theorem exp_neg_two_lt_half : Real.exp (-2 : ℝ) < 1 / 2 := by
  have he : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have he2 : (2 : ℝ) < Real.exp 2 := by
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    nlinarith
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

private theorem exists_gap_of_eq_origin_corner {g : unitSquare → ℝ}
    (heq : g originPt = g cornerPt) :
    ∃ z : unitSquare, (1 / 4 : ℝ) ≤ |g z - gaussianKernel 1 originPt z| := by
  by_contra! hlt
  have h0 := hlt originPt
  have h1 := hlt cornerPt
  have hf0 : gaussianKernel 1 originPt originPt = 1 := gaussianKernel_self 1 originPt
  have hf1 : gaussianKernel 1 originPt cornerPt = Real.exp (-2) := gaussianKernel_originPt_cornerPt
  have hgap : (1 : ℝ) - Real.exp (-2) ≤
      |g originPt - gaussianKernel 1 originPt originPt| +
        |g cornerPt - gaussianKernel 1 originPt cornerPt| := by
    have hsplit : (1 : ℝ) - Real.exp (-2) =
        (1 - g originPt) + (g cornerPt - Real.exp (-2)) := by rw [heq]; ring
    have hpos : 0 ≤ (1 : ℝ) - Real.exp (-2) := by linarith [exp_neg_two_lt_half]
    calc (1 : ℝ) - Real.exp (-2) = |(1 : ℝ) - Real.exp (-2)| := (abs_of_nonneg hpos).symm
      _ ≤ |1 - g originPt| + |g cornerPt - Real.exp (-2)| := by rw [hsplit]; exact abs_add_le _ _
      _ = |g originPt - 1| + |g cornerPt - Real.exp (-2)| := by rw [abs_sub_comm 1]
      _ = _ := by rw [hf0, hf1]
  linarith [exp_neg_two_lt_half]

/-! ### 1. Refutation of `eqn:def:err:1` (`main.tex:579–581, 586, 595`) -/

/-- Literal noise-residual expression `(P̃^β - P̃^μ) f + (P^{β_X} - P^{μ_X}) f̄` from
`eqn:def:err:1` (`main.tex:580`). -/
def literalNoiseResidual {X : Type*} [MeasurableSpace X]
    (p : X → X → ℝ) (fbar : X → ℝ) (μX : Measure X) (μ : Measure (X × ℝ))
    (βX : Measure X) (β : Measure (X × ℝ)) (x₀ : X) : ℝ :=
  (markovExtendedOp p β (noisyImage fbar) x₀ - markovExtendedOp p μ (noisyImage fbar) x₀) +
    (kernelIntegralOp p βX fbar x₀ - kernelIntegralOp p μX fbar x₀)

/-- Definitional unfolding of `literalNoiseResidual`. -/
theorem literalNoiseResidual_def {X : Type*} [MeasurableSpace X]
    (p : X → X → ℝ) (fbar : X → ℝ) (μX : Measure X) (μ : Measure (X × ℝ))
    (βX : Measure X) (β : Measure (X × ℝ)) :
    literalNoiseResidual p fbar μX μ βX β = fun x₀ ↦
      (markovExtendedOp p β (noisyImage fbar) x₀ - markovExtendedOp p μ (noisyImage fbar) x₀) +
        (kernelIntegralOp p βX fbar x₀ - kernelIntegralOp p μX fbar x₀) := by
  rfl

/-- Pointwise evaluation of `literalNoiseResidual`. -/
@[simp, grind =]
theorem literalNoiseResidual_apply {X : Type*} [MeasurableSpace X]
    (p : X → X → ℝ) (fbar : X → ℝ) (μX : Measure X) (μ : Measure (X × ℝ))
    (βX : Measure X) (β : Measure (X × ℝ)) (x₀ : X) :
    literalNoiseResidual p fbar μX μ βX β x₀ =
      (markovExtendedOp p β (noisyImage fbar) x₀ - markovExtendedOp p μ (noisyImage fbar) x₀) +
        (kernelIntegralOp p βX fbar x₀ - kernelIntegralOp p μX fbar x₀) := by
  rfl

private theorem integral_cos_pi_unit : ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) = 0 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.sin (Real.pi * s) / Real.pi) (Real.cos (Real.pi * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h2 : HasDerivAt (fun s ↦ Real.sin (Real.pi * s) / Real.pi)
        (Real.cos (Real.pi * t) * Real.pi / Real.pi) t :=
      ((Real.hasDerivAt_sin (Real.pi * t)).comp t h1).div_const Real.pi
    simpa [mul_div_cancel_right₀ _ Real.pi_ne_zero] using h2
  have hcont : Continuous fun t : ℝ ↦ Real.cos (Real.pi * t) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp [Real.sin_pi]

private theorem integral_exampleSinusoid_uniformUnitSquare :
    ∫ x : unitSquare, exampleSinusoid Real.pi x.1 ∂uniformUnitSquare = 1 / 2 := by
  rw [integral_uniformUnitSquare
    (standingAssumptions_unitSquare_witness.trueImage.integrable uniformUnitSquare)]
  have hinner : ∀ t₀ : Icc (0 : ℝ) 1,
      (∫ t₁ : Icc (0 : ℝ) 1,
        exampleSinusoid Real.pi
          (⟨WithLp.toLp 2 ![t₀.1, t₁.1], toLp_fin2_mem_unitSquare t₀.2 t₁.2⟩ : unitSquare).1
        ∂unitIntervalMeasure) = 1 / 2 := by
    intro t₀
    have heq :
        (fun t₁ : Icc (0 : ℝ) 1 ↦
          exampleSinusoid Real.pi
            (⟨WithLp.toLp 2 ![t₀.1, t₁.1], toLp_fin2_mem_unitSquare t₀.2 t₁.2⟩ : unitSquare).1) =
        fun t₁ : Icc (0 : ℝ) 1 ↦
          (1 / 2 : ℝ) + (Real.cos (Real.pi * t₀.1) / 2) * Real.cos (Real.pi * t₁.1) := by
      ext t₁; simp [exampleSinusoid_apply]; ring
    rw [heq]
    have hcos_int : Integrable
        (fun t₁ : Icc (0 : ℝ) 1 ↦ (Real.cos (Real.pi * t₀.1) / 2) * Real.cos (Real.pi * t₁.1))
        unitIntervalMeasure :=
      ((continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_subtype_val)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add (integrable_const _) hcos_int, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_unitIntervalMeasure (fun t ↦ Real.cos (Real.pi * t)),
      integral_cos_pi_unit, mul_zero, add_zero]
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]

/-- Refutation of `eqn:def:err:1` (`main.tex:579–581, 586, 595`): under full `StandingAssumptions`
on `unitSquare` with zero noise (`ν x = δ_0`), valid Markov kernel `p ≡ 1`, and a 1-sample
empirical measure `β = δ_{(x₀, 0)}`, the literal expression `eqn:def:err:1` equals `1` whereas
both `eqn:def:err:2` (`P̃^β f - P^{β_X} f̄`) and `eqn:def:err:7` (`N⁻¹ ∑ p(x₀, x_n) y_n`) equal
`0`. -/
theorem refute_eqn_def_err_1 :
    ∃ (fbar : unitSquare → ℝ) (μX : Measure unitSquare) (ν : Kernel unitSquare ℝ)
      (μ : Measure (unitSquare × ℝ)) (k p : unitSquare → unitSquare → ℝ)
      (x : Fin 1 → unitSquare) (y : Fin 1 → ℝ) (x₀ : unitSquare),
      let βX : Measure unitSquare :=
        (ENNReal.ofReal ((1 : ℕ) : ℝ)⁻¹) • ∑ n : Fin 1, Measure.dirac (x n)
      let β : Measure (unitSquare × ℝ) :=
        (ENNReal.ofReal ((1 : ℕ) : ℝ)⁻¹) • ∑ n : Fin 1, Measure.dirac (x n, y n)
      StandingAssumptions unitSquare fbar μX ν μ k ∧
        μ = jointMeasure μX ν ∧
        Continuous (Function.uncurry p) ∧
        (∀ u v, 0 < p u v) ∧
        (∀ (α : Measure unitSquare) [IsProbabilityMeasure α] (u : unitSquare),
          ∫ v, p u v ∂α = 1) ∧
        literalNoiseResidual p fbar μX μ βX β x₀ ≠
          markovExtendedOp p β (noisyImage fbar) x₀ - kernelIntegralOp p βX fbar x₀ ∧
        literalNoiseResidual p fbar μX μ βX β x₀ ≠
          ((1 : ℕ) : ℝ)⁻¹ * ∑ n : Fin 1, p x₀ (x n) * y n := by
  let fbar : unitSquare → ℝ := fun x ↦ exampleSinusoid Real.pi x.1
  let μX : Measure unitSquare := uniformUnitSquare
  let ν : Kernel unitSquare ℝ := Kernel.const unitSquare (Measure.dirac (0 : ℝ))
  let μ : Measure (unitSquare × ℝ) := jointMeasure μX ν
  let k : unitSquare → unitSquare → ℝ := fun u v ↦ gaussianKernel 1 u v
  let p : unitSquare → unitSquare → ℝ := fun _ _ ↦ (1 : ℝ)
  let x : Fin 1 → unitSquare := fun _ ↦ originPt
  let y : Fin 1 → ℝ := fun _ ↦ 0
  have hzero : HasZeroMeanNoiseKernel μX ν :=
    hasZeroMeanNoiseKernel_iff.mpr (.of_forall fun _ ↦
      ⟨by simp only [ν, Kernel.const_apply]; exact integrable_dirac (by simp), by simp [ν]⟩)
  have hnoise_int : Integrable (fun q : unitSquare × ℝ ↦ q.2) μ := by
    rw [show μ = jointMeasure μX ν from rfl, integrable_snd_jointMeasure_iff]
    exact ⟨.of_forall fun _ ↦ by
      simp only [ν, Kernel.const_apply]; exact integrable_dirac (by simp),
      by simp only [ν, Kernel.const_apply, integral_dirac, norm_zero]; exact integrable_const 0⟩
  have hSA : StandingAssumptions unitSquare fbar μX ν μ k :=
    ⟨standingAssumptions_unitSquare_witness.trueImage, inferInstance, inferInstance, hzero,
      hasJointMarginal_jointMeasure μX ν, isContinuousSPD_gaussianKernel_unitSquare⟩
  have hbridge : markovExtendedOp p μ (noisyImage fbar) originPt =
      kernelIntegralOp p μX fbar originPt :=
    congrFun (markovExtendedOp_noisyImage_eq hSA.trueImage μX ν hzero hnoise_int
      (p := p) measurable_const ⟨1, fun _ _ ↦ by simp [p]⟩) originPt
  have hμX_val : kernelIntegralOp p μX fbar originPt = 1 / 2 := by
    simp only [kernelIntegralOp_apply, p, one_mul]
    exact integral_exampleSinusoid_uniformUnitSquare
  have hβX_val : kernelIntegralOp p
      ((ENNReal.ofReal ((1 : ℕ) : ℝ)⁻¹) • ∑ n : Fin 1, Measure.dirac (x n)) fbar originPt = 1 := by
    simp only [kernelIntegralOp_apply, Fin.sum_univ_one, Nat.cast_one, inv_one,
      ENNReal.ofReal_one, one_smul, integral_dirac, p, one_mul, x, fbar, originPt,
      exampleSinusoid_apply, PiLp.zero_apply, mul_zero, Real.cos_zero]
    norm_num
  have hβ_val : markovExtendedOp p
      ((ENNReal.ofReal ((1 : ℕ) : ℝ)⁻¹) • ∑ n : Fin 1, Measure.dirac (x n, y n))
      (noisyImage fbar) originPt = 1 := by
    rw [markovExtendedOp_empirical p fbar x y originPt]
    simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, p, x, y, add_zero, fbar,
      originPt, exampleSinusoid_apply, PiLp.zero_apply, mul_zero, Real.cos_zero]
    norm_num
  refine ⟨fbar, μX, ν, μ, k, p, x, y, originPt, hSA, rfl, continuous_const,
    fun _ _ ↦ zero_lt_one, fun α _ _ ↦ by simp [p], ?_, ?_⟩
  · rw [literalNoiseResidual_apply, hbridge, hμX_val, hβX_val, hβ_val]
    norm_num
  · rw [literalNoiseResidual_apply, hbridge, hμX_val, hβX_val, hβ_val]
    simp only [Fin.sum_univ_one, y, mul_zero]
    norm_num

/-! ### 2. Refutation of `eqn:approx:1` (`main.tex:604–610`) -/

/-- Open `ε`-neighborhood `ℋ_N(ε)` inside `B(X) = lp (fun _ : X ↦ ℝ) ∞` around the
finite-dimensional RKHS span `span {k(x_n, ·) : n < N}` (`main.tex:600–604`). -/
def rkhsEpsBall {X : Type*} (k : X → X → ℝ) (x : ℕ → X) (N : ℕ) (ε : ℝ) :
    Set (lp (fun _ : X ↦ ℝ) ∞) :=
  {f | ∃ a : Fin N → ℝ, ∃ h : lp (fun _ : X ↦ ℝ) ∞,
    (∀ z, h z = ∑ n : Fin N, a n * k (x n.1) z) ∧ ‖f - h‖ < ε}

/-- Definitional unfolding of `rkhsEpsBall`. -/
theorem rkhsEpsBall_def {X : Type*} (k : X → X → ℝ) (x : ℕ → X) (N : ℕ) (ε : ℝ) :
    rkhsEpsBall k x N ε =
      {f | ∃ a : Fin N → ℝ, ∃ h : lp (fun _ : X ↦ ℝ) ∞,
        (∀ z, h z = ∑ n : Fin N, a n * k (x n.1) z) ∧ ‖f - h‖ < ε} := by
  rfl

/-- Membership characterization of `rkhsEpsBall`. -/
@[simp, grind =]
theorem mem_rkhsEpsBall_iff {X : Type*} {k : X → X → ℝ} {x : ℕ → X} {N : ℕ} {ε : ℝ}
    {f : lp (fun _ : X ↦ ℝ) ∞} :
    f ∈ rkhsEpsBall k x N ε ↔
      ∃ a : Fin N → ℝ, ∃ h : lp (fun _ : X ↦ ℝ) ∞,
        (∀ z, h z = ∑ n : Fin N, a n * k (x n.1) z) ∧ ‖f - h‖ < ε := by
  rfl

private def edgeIndicatorFn (z : unitSquare) : ℝ :=
  if z.1 0 = 0 then 1 else 0

private theorem edgeIndicatorFn_mem_Icc (z : unitSquare) : edgeIndicatorFn z ∈ Icc (0 : ℝ) 1 := by
  unfold edgeIndicatorFn; split_ifs <;> norm_num

private theorem exists_dist_edgeIndicator_ge_half {h : unitSquare → ℝ} (hh : Continuous h) :
    ∃ z : unitSquare, 1 / 2 ≤ |h z - edgeIndicatorFn z| := by
  by_contra! hlt
  have h0 : |h originPt - 1| < 1 / 2 := by simpa [edgeIndicatorFn, originPt] using hlt originPt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x := originPt))
    ((1 / 2 - |h originPt - 1|) / 2) (by linarith)
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  let pt : unitSquare :=
    ⟨WithLp.toLp 2 ![t, 0], toLp_fin2_mem_unitSquare ⟨ht_pos.le, ht_le_one⟩ ⟨le_rfl, zero_le_one⟩⟩
  have hdist : dist pt originPt < δ := by
    have hsq : dist pt originPt ^ 2 = t ^ 2 := by
      change ‖(pt : EuclideanSpace ℝ (Fin 2)) - originPt‖ ^ 2 = t ^ 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [pt, originPt, Real.norm_eq_abs, sq_abs]
    have hdist_eq : dist pt originPt = t := by
      nlinarith [dist_nonneg (x := pt) (y := originPt), ht_pos]
    rwa [hdist_eq]
  have hnear : |h pt - h originPt| < (1 / 2 - |h originPt - 1|) / 2 := by
    simpa [Real.dist_eq] using hδ hdist
  have h1 : |h pt| < 1 / 2 := by
    have he1 : edgeIndicatorFn pt = 0 :=
      ite_eq_right_iff.mpr fun heq ↦ False.elim (ht_pos.ne' (by simpa [pt] using heq))
    simpa [he1] using hlt pt
  have htri : (1 : ℝ) ≤ |h originPt - 1| + |h pt - h originPt| + |h pt| := by
    have hsplit : (1 : ℝ) = (1 - h originPt) + (h originPt - h pt) + h pt := by ring
    calc (1 : ℝ) = |(1 : ℝ)| := (abs_of_pos zero_lt_one).symm
      _ = |(1 - h originPt) + (h originPt - h pt) + h pt| := by rw [← hsplit]
      _ ≤ |(1 - h originPt) + (h originPt - h pt)| + |h pt| := abs_add_le _ _
      _ ≤ |1 - h originPt| + |h originPt - h pt| + |h pt| := by
          linarith [abs_add_le (1 - h originPt) (h originPt - h pt)]
      _ = |h originPt - 1| + |h pt - h originPt| + |h pt| := by
          rw [abs_sub_comm 1 (h originPt), abs_sub_comm (h originPt) (h pt)]
  linarith

private theorem continuous_finset_linear_comb {X : Type*} [TopologicalSpace X] {N : ℕ}
    {f : Fin N → X → ℝ} (hf : ∀ n, Continuous (f n)) (a : Fin N → ℝ) :
    Continuous fun z : X ↦ ∑ n : Fin N, a n * f n z := by
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert n s hn ih =>
    simp_rw [Finset.sum_insert hn]
    exact (continuous_const.mul (hf n)).add ih

/-- Refutation of `eqn:approx:1` (`main.tex:604–610`) in `B([0, 1]²)`: for EVERY continuous
strictly positive definite kernel `k` (`A:5`) and EVERY sequence `x : ℕ → unitSquare`,
`closure (⋃ N, ℋ_N(1 / 8))` is a proper subset of `B([0, 1]²) = lp (fun _ : unitSquare ↦ ℝ) ∞`. -/
theorem refute_eqn_approx_1_bounded
    {k : unitSquare → unitSquare → ℝ} (hk : IsContinuousSPD k) (x : ℕ → unitSquare) :
    closure (⋃ N : ℕ, rkhsEpsBall k x N (1 / 8)) ≠ Set.univ := by
  have hg_mem : Memℓp edgeIndicatorFn ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    change ‖edgeIndicatorFn z‖ ≤ 1
    rw [Real.norm_of_nonneg (edgeIndicatorFn_mem_Icc z).1]
    exact (edgeIndicatorFn_mem_Icc z).2
  let g : lp (fun _ : unitSquare ↦ ℝ) ∞ := ⟨edgeIndicatorFn, hg_mem⟩
  intro huniv
  have hcl : g ∈ closure (⋃ N : ℕ, rkhsEpsBall k x N (1 / 8)) := by rw [huniv]; trivial
  obtain ⟨f, hf_mem, hgf⟩ := Metric.mem_closure_iff.mp hcl (1 / 8) (by norm_num)
  rw [Set.mem_iUnion] at hf_mem
  obtain ⟨N, a, h, hh_eq, hfh⟩ := hf_mem
  have hgh : ‖g - h‖ < 1 / 4 := by
    calc ‖g - h‖ = ‖(g - f) + (f - h)‖ := by abel_nf
      _ ≤ ‖g - f‖ + ‖f - h‖ := norm_add_le _ _
      _ = dist g f + ‖f - h‖ := by rw [dist_eq_norm]
      _ < 1 / 8 + 1 / 8 := add_lt_add hgf hfh
      _ = 1 / 4 := by norm_num
  have hh_cont : Continuous (fun z : unitSquare ↦ h z) := by
    rw [show (fun z : unitSquare ↦ h z) = fun z ↦ ∑ n : Fin N, a n * k (x n.1) z from
      funext hh_eq]
    exact continuous_finset_linear_comb
      (fun n ↦ (isContinuousSPD_iff.mp hk).1.comp (continuous_const.prodMk continuous_id)) a
  obtain ⟨z, hz⟩ := exists_dist_edgeIndicator_ge_half hh_cont
  have hpt : |h z - edgeIndicatorFn z| ≤ ‖g - h‖ := by
    have hle := lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (g - h) z
    simp only [g, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hle
    rwa [abs_sub_comm]
  linarith

/-- Refutation of `eqn:approx:1` (`main.tex:604–610`) even when restricted to continuous true
images (`A:1`): under full `StandingAssumptions` with `k = nonUnivZeroMeanCosKernel`, for EVERY
sequence `x : ℕ → unitSquare`, the continuous constant function `1` does not belong to
`closure (⋃ N, ℋ_N(1 / 4))`. -/
theorem refute_eqn_approx_1_continuous_nonuniversal (x : ℕ → unitSquare) :
    ∃ (fbar : unitSquare → ℝ) (μX : Measure unitSquare) (ν : Kernel unitSquare ℝ)
      (μ : Measure (unitSquare × ℝ)) (k : unitSquare → unitSquare → ℝ)
      (hf_mem : Memℓp fbar ∞),
      StandingAssumptions unitSquare fbar μX ν μ k ∧
        (⟨fbar, hf_mem⟩ : lp (fun _ : unitSquare ↦ ℝ) ∞) ∉
          closure (⋃ N : ℕ, rkhsEpsBall k x N (1 / 4)) := by
  have h1_mem : Memℓp (fun _ : unitSquare ↦ (1 : ℝ)) ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨_, rfl⟩; norm_num
  refine ⟨fun _ ↦ 1, uniformUnitSquare, gaussianNoiseKernel 1,
    jointMeasure uniformUnitSquare (gaussianNoiseKernel 1), nonUnivZeroMeanCosKernel, h1_mem,
    standingAssumptions_nonUniv_constOne, ?_⟩
  intro hcl
  let g : lp (fun _ : unitSquare ↦ ℝ) ∞ := ⟨fun _ ↦ 1, h1_mem⟩
  obtain ⟨f, hf_mem, hgf⟩ := Metric.mem_closure_iff.mp hcl (1 / 4) (by norm_num)
  rw [Set.mem_iUnion] at hf_mem
  obtain ⟨N, a, h, hh_eq, hfh⟩ := hf_mem
  have hgh : ‖g - h‖ < 1 / 2 := by
    calc ‖g - h‖ = ‖(g - f) + (f - h)‖ := by abel_nf
      _ ≤ ‖g - f‖ + ‖f - h‖ := norm_add_le _ _
      _ = dist g f + ‖f - h‖ := by rw [dist_eq_norm]
      _ < 1 / 4 + 1 / 4 := add_lt_add hgf hfh
      _ = 1 / 2 := by norm_num
  obtain ⟨z, hz⟩ := exists_one_sub_span_ge_one N (fun n : Fin N ↦ x n.1) a
  have hpt : |1 - ∑ n : Fin N, a n * nonUnivZeroMeanCosKernel (x n.1) z| ≤ ‖g - h‖ := by
    have hle := lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (g - h) z
    simp only [g, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hle
    rwa [hh_eq z] at hle
  linarith

/-! ### 3. Refutation of `lem:scheme:6` (`main.tex:377–384`) -/

/-- Tikhonov-regularized least-squares objective functional on `L^2(ν)` from `eqn:scheme:4`
(`main.tex:370–373`). -/
def tikhonovObjective {X : Type*} [MeasurableSpace X]
    (p k : X → X → ℝ) (fbar : X → ℝ) (βX ν : Measure X) (β : Measure (X × ℝ))
    (θ : ℝ) (a : X → ℝ) : ℝ :=
  (∫ x, (kernelIntegralOp p βX (kernelIntegralOp k ν a) x -
      markovExtendedOp p β (noisyImage fbar) x) ^ 2 ∂ν) +
    θ * ∫ x, (a x) ^ 2 ∂ν

/-- Definitional unfolding of `tikhonovObjective`. -/
theorem tikhonovObjective_def {X : Type*} [MeasurableSpace X]
    (p k : X → X → ℝ) (fbar : X → ℝ) (βX ν : Measure X) (β : Measure (X × ℝ))
    (θ : ℝ) (a : X → ℝ) :
    tikhonovObjective p k fbar βX ν β θ a =
      (∫ x, (kernelIntegralOp p βX (kernelIntegralOp k ν a) x -
          markovExtendedOp p β (noisyImage fbar) x) ^ 2 ∂ν) +
        θ * ∫ x, (a x) ^ 2 ∂ν := by
  rfl

/-- Pointwise evaluation of `tikhonovObjective`. -/
@[simp, grind =]
theorem tikhonovObjective_apply {X : Type*} [MeasurableSpace X]
    (p k : X → X → ℝ) (fbar : X → ℝ) (βX ν : Measure X) (β : Measure (X × ℝ))
    (θ : ℝ) (a : X → ℝ) :
    tikhonovObjective p k fbar βX ν β θ a =
      (∫ x, (kernelIntegralOp p βX (kernelIntegralOp k ν a) x -
          markovExtendedOp p β (noisyImage fbar) x) ^ 2 ∂ν) +
        θ * ∫ x, (a x) ^ 2 ∂ν := by
  rfl

/-- Characterization of an `L^2(ν)` minimizer `a_{β, ν, θ}` of the Tikhonov problem
`eqn:scheme:4` (`main.tex:370–373`). -/
def IsTikhonovMinimizer {X : Type*} [MeasurableSpace X]
    (p k : X → X → ℝ) (fbar : X → ℝ) (βX ν : Measure X) (β : Measure (X × ℝ))
    (θ : ℝ) (a : X → ℝ) : Prop :=
  MemLp a 2 ν ∧ ∀ b : X → ℝ, MemLp b 2 ν →
    tikhonovObjective p k fbar βX ν β θ a ≤ tikhonovObjective p k fbar βX ν β θ b

/-- Definitional unfolding of `IsTikhonovMinimizer`. -/
theorem isTikhonovMinimizer_def {X : Type*} [MeasurableSpace X]
    (p k : X → X → ℝ) (fbar : X → ℝ) (βX ν : Measure X) (β : Measure (X × ℝ))
    (θ : ℝ) (a : X → ℝ) :
    IsTikhonovMinimizer p k fbar βX ν β θ a =
      (MemLp a 2 ν ∧ ∀ b : X → ℝ, MemLp b 2 ν →
        tikhonovObjective p k fbar βX ν β θ a ≤ tikhonovObjective p k fbar βX ν β θ b) := by
  rfl

/-- Characterization of `IsTikhonovMinimizer`. -/
@[simp, grind =]
theorem isTikhonovMinimizer_iff {X : Type*} [MeasurableSpace X]
    {p k : X → X → ℝ} {fbar : X → ℝ} {βX ν : Measure X} {β : Measure (X × ℝ)}
    {θ : ℝ} {a : X → ℝ} :
    IsTikhonovMinimizer p k fbar βX ν β θ a ↔
      MemLp a 2 ν ∧ ∀ b : X → ℝ, MemLp b 2 ν →
        tikhonovObjective p k fbar βX ν β θ a ≤ tikhonovObjective p k fbar βX ν β θ b := by
  rfl

/-- Literal unsquared `L^2(ν)` norm Tikhonov objective functional
`‖P^{β_X} K^ν a - P̃^β f‖_{L^2(ν)} + θ ‖a‖_{L^2(ν)}` from `eqn:scheme:4` (`main.tex:372`). -/
def tikhonovNormObjective {X : Type*} [MeasurableSpace X]
    (p k : X → X → ℝ) (fbar : X → ℝ) (βX ν : Measure X) (β : Measure (X × ℝ))
    (θ : ℝ) (a : X → ℝ) : ℝ :=
  Real.sqrt (∫ x, (kernelIntegralOp p βX (kernelIntegralOp k ν a) x -
      markovExtendedOp p β (noisyImage fbar) x) ^ 2 ∂ν) +
    θ * Real.sqrt (∫ x, (a x) ^ 2 ∂ν)

/-- Definitional unfolding of `tikhonovNormObjective`. -/
theorem tikhonovNormObjective_def {X : Type*} [MeasurableSpace X]
    (p k : X → X → ℝ) (fbar : X → ℝ) (βX ν : Measure X) (β : Measure (X × ℝ))
    (θ : ℝ) (a : X → ℝ) :
    tikhonovNormObjective p k fbar βX ν β θ a =
      Real.sqrt (∫ x, (kernelIntegralOp p βX (kernelIntegralOp k ν a) x -
          markovExtendedOp p β (noisyImage fbar) x) ^ 2 ∂ν) +
        θ * Real.sqrt (∫ x, (a x) ^ 2 ∂ν) := by
  rfl

/-- Pointwise evaluation of `tikhonovNormObjective`. -/
@[simp, grind =]
theorem tikhonovNormObjective_apply {X : Type*} [MeasurableSpace X]
    (p k : X → X → ℝ) (fbar : X → ℝ) (βX ν : Measure X) (β : Measure (X × ℝ))
    (θ : ℝ) (a : X → ℝ) :
    tikhonovNormObjective p k fbar βX ν β θ a =
      Real.sqrt (∫ x, (kernelIntegralOp p βX (kernelIntegralOp k ν a) x -
          markovExtendedOp p β (noisyImage fbar) x) ^ 2 ∂ν) +
        θ * Real.sqrt (∫ x, (a x) ^ 2 ∂ν) := by
  rfl

private theorem integrable_sq_of_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X → ℝ} (ha : MemLp a 2 μ) : Integrable (fun x ↦ (a x) ^ 2) μ := by
  simpa [Real.norm_eq_abs, sq_abs] using ha.integrable_sq

private theorem integrable_gaussian_mul_of_memLp_two {a : unitSquare → ℝ}
    (ha : MemLp a 2 uniformUnitSquare) (x : unitSquare) :
    Integrable (fun y : unitSquare ↦ gaussianKernel 1 x y * a y) uniformUnitSquare := by
  refine (ha.integrable one_le_two).bdd_mul (c := 1)
    ((continuous_gaussianKernel (Z := unitSquare) 1).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianKernel_pos 1 x y).le]
  exact gaussianKernel_le_one zero_le_one x y

private theorem continuous_kernelIntegralOp_gaussian {a : unitSquare → ℝ}
    (ha : MemLp a 2 uniformUnitSquare) :
    Continuous (kernelIntegralOp (fun x y : unitSquare ↦ gaussianKernel 1 x y)
      uniformUnitSquare a) := by
  rw [kernelIntegralOp_def]
  refine MeasureTheory.continuous_of_dominated (α := unitSquare) (bound := fun y ↦ ‖a y‖) ?_ ?_
    (ha.integrable one_le_two).norm ?_
  · intro x
    exact (integrable_gaussian_mul_of_memLp_two ha x).aestronglyMeasurable
  · intro x
    refine .of_forall fun y ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (gaussianKernel_pos 1 x y).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (gaussianKernel_le_one zero_le_one x y)
  · refine .of_forall fun y ↦ ?_
    exact ((continuous_gaussianKernel (Z := unitSquare) 1).comp
      (continuous_id.prodMk continuous_const)).mul continuous_const

private theorem exists_tikhonovMinimizer_p_one
    (fbar : unitSquare → ℝ) (hfbar : HasTrueImage fbar) {θ : ℝ} (hθ : 0 < θ) :
    let μX : Measure unitSquare := uniformUnitSquare
    let ν : Kernel unitSquare ℝ := gaussianNoiseKernel 1
    let μ : Measure (unitSquare × ℝ) := jointMeasure μX ν
    let k : unitSquare → unitSquare → ℝ := fun u v ↦ gaussianKernel 1 u v
    let p : unitSquare → unitSquare → ℝ := fun _ _ ↦ (1 : ℝ)
    ∃ aStar : unitSquare → ℝ,
      IsTikhonovMinimizer p k fbar μX μX μ θ aStar ∧
        (∀ x : unitSquare,
          aStar x = ((∫ y : unitSquare, fbar y ∂μX) /
            ((∫ z : unitSquare, (∫ y : unitSquare, k y z ∂μX) ^ 2 ∂μX) + θ)) *
            ∫ y : unitSquare, k y x ∂μX) ∧
        (∀ x : unitSquare, 0 < ∫ y : unitSquare, k y x ∂μX) := by
  intro μX ν μ k p
  let g₀ : unitSquare → ℝ := fun z ↦ ∫ y : unitSquare, k y z ∂μX
  have hg₀_eq : g₀ = kernelIntegralOp k μX (fun _ ↦ 1) := by
    ext z
    simp only [g₀, kernelIntegralOp_apply, mul_one, k, gaussianKernel_symm]
  have h1_lp : MemLp (fun _ : unitSquare ↦ (1 : ℝ)) 2 μX := memLp_const 1
  have hg₀_cont : Continuous g₀ := by
    rw [hg₀_eq]
    exact continuous_kernelIntegralOp_gaussian h1_lp
  have hg₀_lo : ∀ z : unitSquare, Real.exp (-2) ≤ g₀ z := by
    intro z
    have hpt : ∀ y : unitSquare, Real.exp (-2) ≤ k y z := by
      intro y
      have hsq : dist y z ^ 2 ≤ 2 := norm_sub_sq_unitSquare_le y.2 z.2
      simp only [k, gaussianKernel_apply]
      exact Real.exp_le_exp.mpr (by linarith)
    have hk_int : Integrable (fun y : unitSquare ↦ k y z) μX := by
      have h1 : Integrable (fun y : unitSquare ↦ k z y * (1 : ℝ)) μX :=
        integrable_gaussian_mul_of_memLp_two h1_lp z
      simpa only [k, mul_one, gaussianKernel_symm] using h1
    simpa [g₀, integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const _) hk_int hpt
  have hg₀_hi : ∀ z : unitSquare, g₀ z ≤ 1 := by
    intro z
    have hk_int : Integrable (fun y : unitSquare ↦ k y z) μX := by
      have h1 : Integrable (fun y : unitSquare ↦ k z y * (1 : ℝ)) μX :=
        integrable_gaussian_mul_of_memLp_two h1_lp z
      simpa only [k, mul_one, gaussianKernel_symm] using h1
    simpa [g₀, integral_const, probReal_univ, one_smul] using
      integral_mono hk_int (integrable_const _) (fun y ↦ gaussianKernel_le_one zero_le_one y z)
  have hg₀_lp : MemLp g₀ 2 μX :=
    MemLp.of_bound hg₀_cont.aestronglyMeasurable 1 (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg ((Real.exp_pos _).le.trans (hg₀_lo z))]
      exact hg₀_hi z)
  let I₂ : ℝ := ∫ z : unitSquare, (g₀ z) ^ 2 ∂μX
  have hI₂_nonneg : 0 ≤ I₂ := integral_nonneg fun z ↦ sq_nonneg (g₀ z)
  have hPKb : ∀ (b : unitSquare → ℝ), MemLp b 2 μX → ∀ x : unitSquare,
      kernelIntegralOp p μX (kernelIntegralOp k μX b) x = ∫ z : unitSquare, g₀ z * b z ∂μX := by
    intro b hb x
    simp only [kernelIntegralOp_apply, p, one_mul]
    have hprod_int : Integrable (Function.uncurry fun y z : unitSquare ↦ k y z * b z)
        (μX.prod μX) := by
      have hk_cont : Continuous (fun q : unitSquare × unitSquare ↦ k q.1 q.2) :=
        continuous_gaussianKernel 1
      refine ((hb.integrable one_le_two).comp_snd μX).bdd_mul (c := 1)
        hk_cont.aestronglyMeasurable (.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (gaussianKernel_pos 1 q.1 q.2).le]
      exact gaussianKernel_le_one zero_le_one q.1 q.2
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    exact integral_mul_const _ _
  have hnoise_int : Integrable (fun q : unitSquare × ℝ ↦ q.2) μ := by
    rw [show μ = jointMeasure μX ν from rfl, integrable_snd_jointMeasure_iff]
    refine ⟨(hasZeroMeanNoiseKernel_iff.mp (hasZeroMeanNoiseKernel_gaussian μX 1)).mono
      fun _ hx ↦ hx.1, ?_⟩
    have hconst : (fun x : unitSquare ↦ ∫ y, ‖y‖ ∂ν x) =
        fun _ : unitSquare ↦ ∫ y, ‖y‖ ∂ν originPt := by
      ext x
      have hx : ν x = ν originPt := by
        simp [ν]
      rw [hx]
    rw [hconst]
    exact integrable_const _
  let m₀ : ℝ := ∫ y : unitSquare, fbar y ∂μX
  have hPf : ∀ x : unitSquare, markovExtendedOp p μ (noisyImage fbar) x = m₀ := by
    intro x
    have hbridge := congrFun (markovExtendedOp_noisyImage_eq
      hfbar μX ν (hasZeroMeanNoiseKernel_gaussian μX 1) hnoise_int
      (p := p) measurable_const ⟨1, fun _ _ ↦ by simp [p]⟩) x
    rw [hbridge, kernelIntegralOp_apply]
    simp only [p, one_mul, m₀]
  let c : ℝ := m₀ / (I₂ + θ)
  let aStar : unitSquare → ℝ := fun z ↦ c * g₀ z
  have haStar_lp : MemLp aStar 2 μX := hg₀_lp.const_smul c
  have haStar_cont : Continuous aStar := continuous_const.mul hg₀_cont
  have hmin : ∀ b : unitSquare → ℝ, MemLp b 2 μX →
      tikhonovObjective p k fbar μX μX μ θ aStar ≤
        tikhonovObjective p k fbar μX μX μ θ b := by
    intro b hb_lp
    let d : unitSquare → ℝ := fun z ↦ b z - aStar z
    have hd_lp : MemLp d 2 μX := hb_lp.sub haStar_lp
    let A : ℝ := ∫ z : unitSquare, g₀ z * aStar z ∂μX
    let D : ℝ := ∫ z : unitSquare, g₀ z * d z ∂μX
    let B : ℝ := ∫ z : unitSquare, g₀ z * b z ∂μX
    have hg₀_aStar_int : Integrable (fun z ↦ g₀ z * aStar z) μX := by
      refine (haStar_lp.integrable one_le_two).bdd_mul (c := 1)
        hg₀_cont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg ((Real.exp_pos _).le.trans (hg₀_lo z))]
      exact hg₀_hi z
    have hg₀_d_int : Integrable (fun z ↦ g₀ z * d z) μX := by
      refine (hd_lp.integrable one_le_two).bdd_mul (c := 1)
        hg₀_cont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg ((Real.exp_pos _).le.trans (hg₀_lo z))]
      exact hg₀_hi z
    have hB_eq : B = A + D := by
      have hfun : (fun z ↦ g₀ z * b z) = fun z ↦ g₀ z * aStar z + g₀ z * d z := by
        ext z; dsimp only [d]; ring
      simpa only [B, A, D, hfun] using integral_add hg₀_aStar_int hg₀_d_int
    have haStar_d_int : Integrable (fun z ↦ aStar z * d z) μX := by
      refine (hd_lp.integrable one_le_two).bdd_mul (c := |c|)
        haStar_cont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((Real.exp_pos _).le.trans (hg₀_lo z))]
      exact mul_le_of_le_one_right (abs_nonneg c) (hg₀_hi z)
    have hcross_aStar_d : ∫ z : unitSquare, aStar z * d z ∂μX = c * D := by
      have hfun : (fun z ↦ aStar z * d z) = fun z ↦ c * (g₀ z * d z) := by
        ext z; dsimp only [aStar]; ring
      rw [hfun, integral_const_mul]
    have hsq_b : ∫ z : unitSquare, (b z) ^ 2 ∂μX =
        (∫ z : unitSquare, (aStar z) ^ 2 ∂μX) + 2 * (c * D) +
          ∫ z : unitSquare, (d z) ^ 2 ∂μX := by
      have hfun : (fun z ↦ (b z) ^ 2) =
          fun z ↦ ((aStar z) ^ 2 + 2 * (aStar z * d z)) + (d z) ^ 2 := by
        ext z; dsimp only [d]; ring
      have h12 : Integrable (fun z ↦ (aStar z) ^ 2 + 2 * (aStar z * d z)) μX :=
        (integrable_sq_of_memLp_two haStar_lp).add (haStar_d_int.const_mul 2)
      rw [hfun, integral_add h12 (integrable_sq_of_memLp_two hd_lp),
        integral_add (integrable_sq_of_memLp_two haStar_lp) (haStar_d_int.const_mul 2),
        integral_const_mul, hcross_aStar_d]
    have hA_eq : A = c * I₂ := by
      have hfun : (fun z ↦ g₀ z * aStar z) = fun z ↦ c * (g₀ z) ^ 2 := by
        ext z; dsimp only [aStar]; ring
      rw [show A = ∫ z : unitSquare, g₀ z * aStar z ∂μX from rfl, hfun, integral_const_mul]
    have hvanish : (A - m₀) + θ * c = 0 := by
      rw [hA_eq]
      have hne : I₂ + θ ≠ 0 := by linarith
      dsimp only [c]
      field_simp
      ring
    have hobj_aStar : tikhonovObjective p k fbar μX μX μ θ aStar =
        (A - m₀) ^ 2 + θ * ∫ z : unitSquare, (aStar z) ^ 2 ∂μX := by
      simp only [tikhonovObjective_apply, hPKb aStar haStar_lp, hPf, integral_const,
        probReal_univ, one_smul]
      rfl
    have hobj_b : tikhonovObjective p k fbar μX μX μ θ b =
        (B - m₀) ^ 2 + θ * ∫ z : unitSquare, (b z) ^ 2 ∂μX := by
      simp only [tikhonovObjective_apply, hPKb b hb_lp, hPf, integral_const,
        probReal_univ, one_smul]
      rfl
    rw [hobj_aStar, hobj_b, hB_eq, hsq_b]
    have hd_sq_nonneg : 0 ≤ ∫ z : unitSquare, (d z) ^ 2 ∂μX :=
      integral_nonneg fun z ↦ sq_nonneg (d z)
    have hθd_nonneg : 0 ≤ θ * ∫ z : unitSquare, (d z) ^ 2 ∂μX := mul_nonneg hθ.le hd_sq_nonneg
    have hD_sq_nonneg : 0 ≤ D ^ 2 := sq_nonneg D
    have hid : (A + D - m₀) ^ 2 +
          θ * ((∫ z : unitSquare, (aStar z) ^ 2 ∂μX) + 2 * (c * D) +
            ∫ z : unitSquare, (d z) ^ 2 ∂μX) =
        ((A - m₀) ^ 2 + θ * ∫ z : unitSquare, (aStar z) ^ 2 ∂μX) +
          2 * ((A - m₀) + θ * c) * D + (D ^ 2 + θ * ∫ z : unitSquare, (d z) ^ 2 ∂μX) := by
      ring
    rw [hid, hvanish]
    linarith
  exact ⟨aStar, ⟨haStar_lp, hmin⟩, fun _ ↦ rfl, fun z ↦ lt_of_lt_of_le (Real.exp_pos _) (hg₀_lo z)⟩

/-- Non-vacuity witness for `IsTikhonovMinimizer`: on `unitSquare` with non-constant
`fbar = exampleSinusoid Real.pi`, `μX = uniformUnitSquare`, `ν = gaussianNoiseKernel 1`,
`μ = jointMeasure μX ν`, `k = gaussianKernel 1`, `p ≡ 1`, and `θ = 1`, there exists an explicit
nonzero `L^2(μX)` Tikhonov minimizer `aStar`. -/
theorem isTikhonovMinimizer_witness :
    let fbar : unitSquare → ℝ := fun x ↦ exampleSinusoid Real.pi x.1
    let μX : Measure unitSquare := uniformUnitSquare
    let ν : Kernel unitSquare ℝ := gaussianNoiseKernel 1
    let μ : Measure (unitSquare × ℝ) := jointMeasure μX ν
    let k : unitSquare → unitSquare → ℝ := fun u v ↦ gaussianKernel 1 u v
    let p : unitSquare → unitSquare → ℝ := fun _ _ ↦ (1 : ℝ)
    ∃ aStar : unitSquare → ℝ,
      StandingAssumptions unitSquare fbar μX ν μ k ∧
        μ = jointMeasure μX ν ∧
        IsTikhonovMinimizer p k fbar μX μX μ 1 aStar ∧
        (∃ x : unitSquare, aStar x ≠ 0) ∧
        (∃ x₀ x₁ : unitSquare, fbar x₀ ≠ fbar x₁) := by
  intro fbar μX ν μ k p
  obtain ⟨aStar, haMin, haEq, hg₀Pos⟩ :=
    exists_tikhonovMinimizer_p_one fbar standingAssumptions_unitSquare_witness.trueImage one_pos
  have haStar_ne : aStar originPt ≠ 0 := by
    have hm₀ : (∫ y : unitSquare, fbar y ∂μX) = 1 / 2 :=
      integral_exampleSinusoid_uniformUnitSquare
    have ha0 := haEq originPt
    rw [hm₀] at ha0
    rw [ha0]
    have hg₀_pos : 0 < ∫ y : unitSquare, k y originPt ∂μX := hg₀Pos originPt
    have hI₂_nonneg : 0 ≤ ∫ z : unitSquare, (∫ y : unitSquare, k y z ∂μX) ^ 2 ∂μX :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hden_pos : 0 < (∫ z : unitSquare, (∫ y : unitSquare, k y z ∂μX) ^ 2 ∂μX) + 1 := by
      linarith
    exact (mul_pos (div_pos (by norm_num) hden_pos) hg₀_pos).ne'
  let x₁ : unitSquare :=
    ⟨WithLp.toLp 2 ![1, 0], toLp_fin2_mem_unitSquare ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩⟩
  have hf_ne : fbar originPt ≠ fbar x₁ := by
    simp only [fbar, exampleSinusoid_apply, originPt, x₁, PiLp.zero_apply, mul_zero, Real.cos_zero,
      mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  exact ⟨aStar, standingAssumptions_unitSquare_witness, rfl, haMin,
    ⟨originPt, haStar_ne⟩, ⟨originPt, x₁, hf_ne⟩⟩

private theorem kernelIntegralOp_p_const_symm_eq {a : unitSquare → ℝ}
    (ha_lp : MemLp a 2 uniformUnitSquare) :
    ∀ x : unitSquare,
      kernelIntegralOp (fun _ _ ↦ (1 : ℝ)) uniformUnitSquare
          (kernelIntegralOp (fun u v : unitSquare ↦ gaussianKernel 1 u v)
            uniformUnitSquare (fun y ↦ (a y + a (reflectUnitSquare y)) / 2)) x =
        kernelIntegralOp (fun _ _ ↦ (1 : ℝ)) uniformUnitSquare
          (kernelIntegralOp (fun u v : unitSquare ↦ gaussianKernel 1 u v)
            uniformUnitSquare a) x := by
  let k : unitSquare → unitSquare → ℝ := fun u v ↦ gaussianKernel 1 u v
  let p : unitSquare → unitSquare → ℝ := fun _ _ ↦ (1 : ℝ)
  let μX : Measure unitSquare := uniformUnitSquare
  let a' : unitSquare → ℝ := fun y ↦ a (reflectUnitSquare y)
  let aSym : unitSquare → ℝ := fun y ↦ (a y + a' y) / 2
  have ha'_lp : MemLp a' 2 μX := ha_lp.comp_measurePreserving measurePreserving_reflectUnitSquare
  have hKa'_eq : ∀ x : unitSquare,
      kernelIntegralOp k μX a' x = kernelIntegralOp k μX a (reflectUnitSquare x) := by
    intro x
    simp only [kernelIntegralOp_apply, a']
    calc ∫ y, k x y * a (reflectUnitSquare y) ∂μX
        = ∫ y, k (reflectUnitSquare x) (reflectUnitSquare y) * a (reflectUnitSquare y) ∂μX := by
          congr 1; ext y; simp only [k, gaussianKernel_reflectUnitSquare]
      _ = ∫ y, k (reflectUnitSquare x) y * a y ∂μX :=
          integral_reflectUnitSquare (fun y ↦ k (reflectUnitSquare x) y * a y)
  have hPKa'_eq : ∀ x : unitSquare,
      kernelIntegralOp p μX (kernelIntegralOp k μX a') x =
        kernelIntegralOp p μX (kernelIntegralOp k μX a) x := by
    intro x
    rw [kernelIntegralOp_apply, kernelIntegralOp_apply]
    simp only [p, one_mul]
    rw [show (fun y ↦ kernelIntegralOp k μX a' y) =
      fun y ↦ kernelIntegralOp k μX a (reflectUnitSquare y) from funext hKa'_eq]
    exact integral_reflectUnitSquare (kernelIntegralOp k μX a)
  have hKaSym_eq : ∀ x : unitSquare,
      kernelIntegralOp k μX aSym x =
        (kernelIntegralOp k μX a x + kernelIntegralOp k μX a' x) / 2 := by
    intro x
    simp only [kernelIntegralOp_apply, aSym]
    have hsplit : (fun y ↦ k x y * ((a y + a' y) / 2)) =
        fun y ↦ (2 : ℝ)⁻¹ * (k x y * a y + k x y * a' y) := by ext y; ring
    rw [hsplit, integral_const_mul,
      integral_add (integrable_gaussian_mul_of_memLp_two ha_lp x)
        (integrable_gaussian_mul_of_memLp_two ha'_lp x)]
    ring
  intro x
  rw [kernelIntegralOp_apply, kernelIntegralOp_apply]
  simp only [one_mul]
  have hfun : (fun y ↦ kernelIntegralOp k μX aSym y) =
      fun y ↦ (2 : ℝ)⁻¹ * (kernelIntegralOp k μX a y + kernelIntegralOp k μX a' y) := by
    ext y; rw [hKaSym_eq y]; ring
  have hKa_int : Integrable (kernelIntegralOp k μX a) μX :=
    (continuous_kernelIntegralOp_gaussian ha_lp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hKa'_int : Integrable (kernelIntegralOp k μX a') μX :=
    (continuous_kernelIntegralOp_gaussian ha'_lp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hfun, integral_const_mul, integral_add hKa_int hKa'_int]
  have hEq := hPKa'_eq x
  rw [kernelIntegralOp_apply, kernelIntegralOp_apply] at hEq
  simp only [p, one_mul] at hEq
  linarith

private theorem gap_of_sq_le_symm {a : unitSquare → ℝ}
    (ha_lp : MemLp a 2 uniformUnitSquare)
    (hsq_le : ∫ y, (a y) ^ 2 ∂uniformUnitSquare ≤
      ∫ y, ((a y + a (reflectUnitSquare y)) / 2) ^ 2 ∂uniformUnitSquare) :
    (∃ z : unitSquare, (1 / 4 : ℝ) ≤
        |kernelIntegralOp (fun u v : unitSquare ↦ gaussianKernel 1 u v)
          uniformUnitSquare a z - gaussianKernel 1 originPt z|) ∧
      ¬ ∀ z : unitSquare,
        |kernelIntegralOp (fun u v : unitSquare ↦ gaussianKernel 1 u v)
          uniformUnitSquare a z - gaussianKernel 1 originPt z| < 1 / 4 := by
  let k : unitSquare → unitSquare → ℝ := fun u v ↦ gaussianKernel 1 u v
  let μX : Measure unitSquare := uniformUnitSquare
  let a' : unitSquare → ℝ := fun y ↦ a (reflectUnitSquare y)
  let aSym : unitSquare → ℝ := fun y ↦ (a y + a' y) / 2
  have ha'_lp : MemLp a' 2 μX := ha_lp.comp_measurePreserving measurePreserving_reflectUnitSquare
  have haSym_lp : MemLp aSym 2 μX := by
    convert (ha_lp.add ha'_lp).const_smul (2 : ℝ)⁻¹ using 1
    ext y; simp [aSym, div_eq_inv_mul]
  have hKa'_eq : ∀ x : unitSquare,
      kernelIntegralOp k μX a' x = kernelIntegralOp k μX a (reflectUnitSquare x) := by
    intro x
    simp only [kernelIntegralOp_apply, a']
    calc ∫ y, k x y * a (reflectUnitSquare y) ∂μX
        = ∫ y, k (reflectUnitSquare x) (reflectUnitSquare y) * a (reflectUnitSquare y) ∂μX := by
          congr 1; ext y; simp only [k, gaussianKernel_reflectUnitSquare]
      _ = ∫ y, k (reflectUnitSquare x) y * a y ∂μX :=
          integral_reflectUnitSquare (fun y ↦ k (reflectUnitSquare x) y * a y)
  have hsq_a' : ∫ y, (a' y) ^ 2 ∂μX = ∫ y, (a y) ^ 2 ∂μX :=
    integral_reflectUnitSquare (fun y ↦ (a y) ^ 2)
  have hdiff_lp : MemLp (fun y ↦ (a y - a' y) / 2) 2 μX := by
    convert (ha_lp.sub ha'_lp).const_smul (2 : ℝ)⁻¹ using 1
    ext y; simp [div_eq_inv_mul]
  have hint_par :
      (∫ y, (aSym y) ^ 2 ∂μX) + ∫ y, ((a y - a' y) / 2) ^ 2 ∂μX = ∫ y, (a y) ^ 2 ∂μX := by
    have hpar : (fun y ↦ (aSym y) ^ 2 + ((a y - a' y) / 2) ^ 2) =
        fun y ↦ (2 : ℝ)⁻¹ * ((a y) ^ 2 + (a' y) ^ 2) := by ext y; dsimp only [aSym]; ring
    rw [← integral_add (integrable_sq_of_memLp_two haSym_lp) (integrable_sq_of_memLp_two hdiff_lp),
      hpar, integral_const_mul,
      integral_add (integrable_sq_of_memLp_two ha_lp) (integrable_sq_of_memLp_two ha'_lp), hsq_a']
    ring
  have hdiff_zero : ∫ y, ((a y - a' y) / 2) ^ 2 ∂μX = 0 := by
    linarith [integral_nonneg (μ := μX) fun y ↦ sq_nonneg ((a y - a' y) / 2)]
  have hae_eq : a =ᵐ[μX] a' := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_sq_of_memLp_two hdiff_lp)).mp hdiff_zero] with y hy
    linarith [sq_eq_zero_iff.mp hy]
  have hsym_eval : kernelIntegralOp k μX a originPt = kernelIntegralOp k μX a cornerPt := by
    calc kernelIntegralOp k μX a originPt
        = ∫ y, k originPt y * a' y ∂μX := by
          rw [kernelIntegralOp_apply]
          exact integral_congr_ae (hae_eq.mono fun y hy ↦ by dsimp only; rw [hy])
      _ = kernelIntegralOp k μX a' originPt := (kernelIntegralOp_apply k μX a' originPt).symm
      _ = kernelIntegralOp k μX a (reflectUnitSquare originPt) := hKa'_eq originPt
      _ = kernelIntegralOp k μX a cornerPt := by rw [reflectUnitSquare_originPt]
  obtain ⟨z, hz⟩ := exists_gap_of_eq_origin_corner hsym_eval
  exact ⟨⟨z, hz⟩, fun hlt ↦ by linarith [hlt z]⟩

/-- Refutation of Lemma 1 (`lem:scheme:6`, `main.tex:377–384`): under full `StandingAssumptions`
(`A:1`–`A:5`) on `unitSquare` with `k = gaussianKernel 1`, `fbar = k(0, ·) ∈ ℋ`, and valid
continuous strictly positive Markov kernel `p ≡ 1`, even at the exact limit measures `β = μ` and
`ν = μX`, for EVERY `θ > 0` and EVERY `L^2(μX)` Tikhonov minimizer `a` of `eqn:scheme:4`,
`fhat = K^{μX} a` stays at supremum distance at least `1 / 4` from `fbar`. -/
theorem refute_lem_scheme_6 :
    ∃ (fbar : unitSquare → ℝ) (μX : Measure unitSquare) (ν : Kernel unitSquare ℝ)
      (μ : Measure (unitSquare × ℝ)) (k p : unitSquare → unitSquare → ℝ),
      StandingAssumptions unitSquare fbar μX ν μ k ∧
        μ = jointMeasure μX ν ∧
        (∃ x₀ : unitSquare, fbar = fun x ↦ k x₀ x) ∧
        Continuous (Function.uncurry p) ∧
        (∀ u v, 0 < p u v) ∧
        (∀ (α : Measure unitSquare) [IsProbabilityMeasure α] (u : unitSquare),
          ∫ v, p u v ∂α = 1) ∧
        (∀ θ : ℝ, 0 < θ → ∃ a : unitSquare → ℝ, IsTikhonovMinimizer p k fbar μX μX μ θ a) ∧
        ∀ θ : ℝ, 0 < θ → ∀ a : unitSquare → ℝ,
          IsTikhonovMinimizer p k fbar μX μX μ θ a →
            (∃ z : unitSquare, (1 / 4 : ℝ) ≤ |kernelIntegralOp k μX a z - fbar z|) ∧
              ¬ ∀ z : unitSquare, |kernelIntegralOp k μX a z - fbar z| < 1 / 4 := by
  let k : unitSquare → unitSquare → ℝ := fun u v ↦ gaussianKernel 1 u v
  let fbar : unitSquare → ℝ := fun x ↦ k originPt x
  let μX : Measure unitSquare := uniformUnitSquare
  let ν : Kernel unitSquare ℝ := gaussianNoiseKernel 1
  let μ : Measure (unitSquare × ℝ) := jointMeasure μX ν
  let p : unitSquare → unitSquare → ℝ := fun _ _ ↦ (1 : ℝ)
  have hSA : StandingAssumptions unitSquare fbar μX ν μ k :=
    ⟨hasTrueImage_gaussianSection, inferInstance, inferInstance,
      hasZeroMeanNoiseKernel_gaussian μX 1, hasJointMarginal_jointMeasure μX ν,
      isContinuousSPD_gaussianKernel_unitSquare⟩
  refine ⟨fbar, μX, ν, μ, k, p, hSA, rfl, ⟨originPt, rfl⟩, continuous_const,
    fun _ _ ↦ zero_lt_one, fun α _ _ ↦ by simp [p],
    fun θ hθ ↦ ⟨(exists_tikhonovMinimizer_p_one fbar hSA.trueImage hθ).choose,
      (exists_tikhonovMinimizer_p_one fbar hSA.trueImage hθ).choose_spec.1⟩, ?_⟩
  intro θ hθ a ⟨ha_lp, ha_min⟩
  let aSym : unitSquare → ℝ := fun y ↦ (a y + a (reflectUnitSquare y)) / 2
  have ha'_lp : MemLp (fun y ↦ a (reflectUnitSquare y)) 2 μX :=
    ha_lp.comp_measurePreserving measurePreserving_reflectUnitSquare
  have haSym_lp : MemLp aSym 2 μX := by
    convert (ha_lp.add ha'_lp).const_smul (2 : ℝ)⁻¹ using 1
    ext y; simp [aSym, div_eq_inv_mul]
  have hobj_le := ha_min aSym haSym_lp
  simp only [tikhonovObjective_apply] at hobj_le
  have hsym_int :
      (∫ x, (kernelIntegralOp p μX (kernelIntegralOp k μX aSym) x -
          markovExtendedOp p μ (noisyImage fbar) x) ^ 2 ∂μX) =
        ∫ x, (kernelIntegralOp p μX (kernelIntegralOp k μX a) x -
          markovExtendedOp p μ (noisyImage fbar) x) ^ 2 ∂μX := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact congrArg (fun t ↦ (t - markovExtendedOp p μ (noisyImage fbar) x) ^ 2)
      (kernelIntegralOp_p_const_symm_eq ha_lp x)
  rw [hsym_int] at hobj_le
  have hsq_le : ∫ y, (a y) ^ 2 ∂μX ≤ ∫ y, (aSym y) ^ 2 ∂μX := by nlinarith
  exact gap_of_sq_le_symm ha_lp hsq_le

/-- Refutation of Lemma 1 (`lem:scheme:6`, `main.tex:377–384`) under the literal unsquared
`L^2(ν)` norm objective `tikhonovNormObjective` (`eqn:scheme:4`, `main.tex:372`). -/
theorem refute_lem_scheme_6_unsquared :
    ∃ (fbar : unitSquare → ℝ) (μX : Measure unitSquare) (ν : Kernel unitSquare ℝ)
      (μ : Measure (unitSquare × ℝ)) (k p : unitSquare → unitSquare → ℝ),
      StandingAssumptions unitSquare fbar μX ν μ k ∧
        μ = jointMeasure μX ν ∧
        (∃ x₀ : unitSquare, fbar = fun x ↦ k x₀ x) ∧
        Continuous (Function.uncurry p) ∧
        (∀ u v, 0 < p u v) ∧
        (∀ (α : Measure unitSquare) [IsProbabilityMeasure α] (u : unitSquare),
          ∫ v, p u v ∂α = 1) ∧
        ∀ θ : ℝ, 0 < θ → ∀ a : unitSquare → ℝ,
          MemLp a 2 μX →
          (∀ b : unitSquare → ℝ, MemLp b 2 μX →
            tikhonovNormObjective p k fbar μX μX μ θ a ≤
              tikhonovNormObjective p k fbar μX μX μ θ b) →
            (∃ z : unitSquare, (1 / 4 : ℝ) ≤ |kernelIntegralOp k μX a z - fbar z|) ∧
              ¬ ∀ z : unitSquare, |kernelIntegralOp k μX a z - fbar z| < 1 / 4 := by
  let k : unitSquare → unitSquare → ℝ := fun u v ↦ gaussianKernel 1 u v
  let fbar : unitSquare → ℝ := fun x ↦ k originPt x
  let μX : Measure unitSquare := uniformUnitSquare
  let ν : Kernel unitSquare ℝ := gaussianNoiseKernel 1
  let μ : Measure (unitSquare × ℝ) := jointMeasure μX ν
  let p : unitSquare → unitSquare → ℝ := fun _ _ ↦ (1 : ℝ)
  have hSA : StandingAssumptions unitSquare fbar μX ν μ k :=
    ⟨hasTrueImage_gaussianSection, inferInstance, inferInstance,
      hasZeroMeanNoiseKernel_gaussian μX 1, hasJointMarginal_jointMeasure μX ν,
      isContinuousSPD_gaussianKernel_unitSquare⟩
  refine ⟨fbar, μX, ν, μ, k, p, hSA, rfl, ⟨originPt, rfl⟩, continuous_const,
    fun _ _ ↦ zero_lt_one, fun α _ _ ↦ by simp [p], ?_⟩
  intro θ hθ a ha_lp ha_min
  let aSym : unitSquare → ℝ := fun y ↦ (a y + a (reflectUnitSquare y)) / 2
  have ha'_lp : MemLp (fun y ↦ a (reflectUnitSquare y)) 2 μX :=
    ha_lp.comp_measurePreserving measurePreserving_reflectUnitSquare
  have haSym_lp : MemLp aSym 2 μX := by
    convert (ha_lp.add ha'_lp).const_smul (2 : ℝ)⁻¹ using 1
    ext y; simp [aSym, div_eq_inv_mul]
  have hobj_le := ha_min aSym haSym_lp
  simp only [tikhonovNormObjective_apply] at hobj_le
  have hsym_int :
      (∫ x, (kernelIntegralOp p μX (kernelIntegralOp k μX aSym) x -
          markovExtendedOp p μ (noisyImage fbar) x) ^ 2 ∂μX) =
        ∫ x, (kernelIntegralOp p μX (kernelIntegralOp k μX a) x -
          markovExtendedOp p μ (noisyImage fbar) x) ^ 2 ∂μX := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact congrArg (fun t ↦ (t - markovExtendedOp p μ (noisyImage fbar) x) ^ 2)
      (kernelIntegralOp_p_const_symm_eq ha_lp x)
  rw [hsym_int] at hobj_le
  have hsqrt_le : Real.sqrt (∫ y, (a y) ^ 2 ∂μX) ≤ Real.sqrt (∫ y, (aSym y) ^ 2 ∂μX) := by
    nlinarith
  have hsq_le : ∫ y, (a y) ^ 2 ∂μX ≤ ∫ y, (aSym y) ^ 2 ∂μX :=
    (Real.sqrt_le_sqrt_iff (integral_nonneg fun y ↦ sq_nonneg (aSym y))).mp hsqrt_le
  exact gap_of_sq_le_symm ha_lp hsq_le

/-- Supplementary refutation of the weak-limit step in `lem:scheme:6` (`main.tex:377–384`) even
for `p = markovGaussianKernel uniformUnitSquare 1`: there exists a weakly convergent sequence
`β_n → μ` in `ProbabilityMeasure (unitSquare × ℝ)` for which `markovExtendedOp p (β_n)` fails to
converge to `markovExtendedOp p μ` on the unbounded noisy image `noisyImage fbar`. -/
theorem refute_lem_scheme_6_weak_limit :
    let fbar : unitSquare → ℝ := fun x ↦ exampleSinusoid Real.pi x.1
    let μX : Measure unitSquare := uniformUnitSquare
    let ν : Kernel unitSquare ℝ := Kernel.const unitSquare (gaussianReal 0 1)
    let μ : Measure (unitSquare × ℝ) := jointMeasure μX ν
    let p : unitSquare → unitSquare → ℝ := markovGaussianKernel μX 1
    ∃ (x₀ : unitSquare) (β : ℕ → ProbabilityMeasure (unitSquare × ℝ)),
      Tendsto β atTop (𝓝 μ.toProbabilityMeasure) ∧
        ¬ Tendsto (fun n ↦ markovExtendedOp p (β n : Measure (unitSquare × ℝ))
            (noisyImage fbar) x₀)
          atTop (𝓝 (markovExtendedOp p μ (noisyImage fbar) x₀)) := by
  intro fbar μX ν μ p
  let w : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ inv_pos.mpr (by positivity)
  have hw_le_one : ∀ n : ℕ, w n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let βm : ℕ → Measure (unitSquare × ℝ) := fun n ↦
    ENNReal.ofReal (1 - w n) • μ + ENNReal.ofReal (w n) • Measure.dirac (originPt, (n : ℝ) + 1)
  have hβ_prob : ∀ n : ℕ, IsProbabilityMeasure (βm n) := fun n ↦ ⟨by
    simp only [βm, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hw_le_one n)) (hw_pos n).le, sub_add_cancel,
      ENNReal.ofReal_one]⟩
  let β : ℕ → ProbabilityMeasure (unitSquare × ℝ) :=
    fun n ↦ @Measure.toProbabilityMeasure _ _ (βm n) (hβ_prob n)
  have hw_tendsto : Tendsto w atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨originPt, β, ?_, ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have hint_eq : ∀ n : ℕ,
        ∫ q, φ q ∂(β n : Measure (unitSquare × ℝ)) =
          (1 - w n) * (∫ q, φ q ∂μ) + w n * φ (originPt, (n : ℝ) + 1) := by
      intro n
      have h1 : Integrable (fun q ↦ φ q) (ENNReal.ofReal (1 - w n) • μ) :=
        (φ.integrable (μ := μ)).smul_measure ENNReal.ofReal_ne_top
      have h2 : Integrable (fun q ↦ φ q)
          (ENNReal.ofReal (w n) • Measure.dirac (originPt, (n : ℝ) + 1)) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
      change ∫ q, φ q ∂(βm n) = _
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        integral_dirac, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hw_le_one n)),
        ENNReal.toReal_ofReal (hw_pos n).le]
    simp_rw [hint_eq]
    have ht1 : Tendsto (fun n ↦ (1 - w n) * ∫ q, φ q ∂μ) atTop (𝓝 (∫ q, φ q ∂μ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hw_tendsto).mul_const (∫ q, φ q ∂μ)
    have ht2 : Tendsto (fun n ↦ w n * φ (originPt, (n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hw_tendsto.mul_const ‖φ‖)
      rw [norm_mul, Real.norm_of_nonneg (hw_pos n).le]
      exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (hw_pos n).le
    simpa using ht1.add ht2
  · intro htend
    have hnoise_int : Integrable (fun q : unitSquare × ℝ ↦ q.2) μ := by
      rw [show μ = jointMeasure μX ν from rfl, integrable_snd_jointMeasure_iff]
      refine ⟨.of_forall fun _ ↦ ?_, ?_⟩
      · simp only [ν, Kernel.const_apply]
        exact (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
      · simp only [ν, Kernel.const_apply]
        exact integrable_const _
    have hp_cont : Continuous (p originPt) := by
      have heq : p originPt = fun y ↦ gaussianKernel 1 originPt y /
          markovGaussianDenom μX 1 originPt :=
            funext fun y ↦ markovGaussianKernel_apply μX 1 originPt y
      rw [heq]
      exact ((continuous_gaussianKernel (Z := unitSquare) 1).comp
        (continuous_const.prodMk continuous_id)).div_const _
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hp_cont.continuousOn
    have hint_μ : Integrable (fun q ↦ kernelTrivExt p originPt q * noisyImage fbar q) μ := by
      rw [kernelTrivExt_section_eq_trivExt]
      exact integrable_trivExt_mul_noisyImage standingAssumptions_unitSquare_witness.trueImage
        μX ν hnoise_int hp_cont.measurable
        ⟨C, fun u ↦ by simpa [Real.norm_eq_abs] using hC u (mem_univ u)⟩
    have heval : ∀ n : ℕ,
        markovExtendedOp p (β n : Measure (unitSquare × ℝ)) (noisyImage fbar) originPt =
          (1 - w n) * markovExtendedOp p μ (noisyImage fbar) originPt +
            w n * (p originPt originPt * fbar originPt) + p originPt originPt := by
      intro n
      have h1 : Integrable (fun q ↦ kernelTrivExt p originPt q * noisyImage fbar q)
          (ENNReal.ofReal (1 - w n) • μ) := hint_μ.smul_measure ENNReal.ofReal_ne_top
      have h2 : Integrable (fun q ↦ kernelTrivExt p originPt q * noisyImage fbar q)
          (ENNReal.ofReal (w n) • Measure.dirac (originPt, (n : ℝ) + 1)) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
      rw [markovExtendedOp_apply, markovExtendedOp_apply]
      change ∫ q, kernelTrivExt p originPt q * noisyImage fbar q ∂(βm n) = _
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, integral_dirac,
        smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (hw_le_one n)),
        ENNReal.toReal_ofReal (hw_pos n).le, kernelTrivExt_apply, noisyImage_apply]
      have hwn : w n * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
      calc (1 - w n) * (∫ q, kernelTrivExt p originPt q * noisyImage fbar q ∂μ) +
            w n * (p originPt originPt * (fbar originPt + ((n : ℝ) + 1)))
          = (1 - w n) * (∫ q, kernelTrivExt p originPt q * noisyImage fbar q ∂μ) +
              w n * (p originPt originPt * fbar originPt) +
              (w n * ((n : ℝ) + 1)) * p originPt originPt := by ring
        _ = _ := by rw [hwn, one_mul]
    have htend2 : Tendsto
        (fun n ↦ markovExtendedOp p (β n : Measure (unitSquare × ℝ)) (noisyImage fbar) originPt)
        atTop (𝓝 (markovExtendedOp p μ (noisyImage fbar) originPt + p originPt originPt)) := by
      simp_rw [heval]
      have ha : Tendsto
          (fun n ↦ (1 - w n) * markovExtendedOp p μ (noisyImage fbar) originPt) atTop
          (𝓝 ((1 - 0) * markovExtendedOp p μ (noisyImage fbar) originPt)) :=
        (tendsto_const_nhds.sub hw_tendsto).mul_const _
      have hb : Tendsto (fun n ↦ w n * (p originPt originPt * fbar originPt)) atTop
          (𝓝 (0 * (p originPt originPt * fbar originPt))) :=
        hw_tendsto.mul_const _
      simpa using (ha.add hb).add tendsto_const_nhds
    have heq_lim := tendsto_nhds_unique htend htend2
    have hp_pos : 0 < p originPt originPt := by
      rw [show p originPt originPt =
          gaussianKernel 1 originPt originPt / markovGaussianDenom μX 1 originPt from
        markovGaussianKernel_apply μX 1 originPt originPt]
      exact div_pos (gaussianKernel_pos 1 originPt originPt)
        (markovGaussianDenom_pos μX one_pos originPt)
    linarith

end Papers.arxiv_2505_21546
