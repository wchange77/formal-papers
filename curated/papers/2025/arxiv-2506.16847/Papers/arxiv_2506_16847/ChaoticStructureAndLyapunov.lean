module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Hybrid Zernike-Lyapunov
   Framework for Aberration-Based Statistical Wavefront Reconstruction of Chaotic Optical
   Surfaces", arXiv:2506.16847 (v1), https://arxiv.org/abs/2506.16847v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Dynamics.Interval.LogisticErgodic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Integration

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chaotic Structure Function, Lyapunov Distribution, and Normalization Justification

Formalization under standard Lean axioms of the ergodic chaotic structure function, trajectory
form-factor reduction, position- and frequency-dependent Lyapunov distributions, and theoretical
justification of maximum-Lyapunov normalization from Moriya (`arXiv:2506.16847v1`):

1. **Chaotic Structure Function & Ergodic Orbit Approximation**
   (`\ref{eq:chaos_struct_spatial_final}`, `\ref{eq:chaos_struct_trajectory_final}`,
   `\ref{eq:scaling_law}`): `chaoticStructureFunction`, nonnegativity, even frequency symmetry,
   $L^1$ peak bound, Berry--Hannay fractal dilation scaling $\alpha^{-(8 - 2 D_f)}$,
   `trajectoryFourierAvg`, pointwise Birkhoff convergence for ergodic probability systems and
   uniform aperture pushforwards, and a full logistic map witness.
2. **Temporal Trajectory Fourier Transform & Diagonal Form-Factor Reduction** (Appendix B,
   `\ref{eq:temp_fourier}`--`\ref{eq:structure_diagonal}`): `temporalTrajectoryFourier`,
   `ensembleTrajectoryStructure`, `trajectoryModeFormFactor`, its double-integral correlation
   representation, pairwise-independent random-phase orthogonality (with uniform $[0, 2\pi]$ phase
   witness), and exact diagonal reduction eliminating cross-mode terms.
3. **Position- and Frequency-Dependent Lyapunov Distribution** (Section 3.2,
   `\ref{eq:local_lyapunov}`--`\ref{eq:discrete_frequency_lyapunov}`): `jacobianCocycle` and
   `finiteTimeLocalLyapunov` via canonical `Matrix.singularValue` / `Matrix.spectralNorm`, cocycle
   multiplicativity, determinant product, subadditive log-singular-value bound, constant hyperbolic
   diagonal evaluation, `positionLyapunovField` with shrinking-window convergence, and
   `frequencyLyapunovTransform` / `discreteFrequencyLyapunov` with uniform bounds and ergodic
   trajectory quadrature convergence.
4. **Appendix H: Theoretical Justification of Lyapunov Normalization**
   (`\ref{sec:Lyapunov_Normalization}`): `chaoticVolumeEvolution` and its exponential ODE,
   `invariantMeasureFreqWeight`, `normalizedLyapunovWeight`, the five-part invariant-measure
   justification theorem (ergodic convergence, $[0, 1]$ range, unit weight at peak instability,
   order preservation, and positive scale invariance), a logistic-map witness, and explicit
   counterexamples demonstrating limitations of $L^1$, $L^2$, and mean normalizations.

## Source correspondence

- `ACH_16.tex` (`arXiv:2506.16847v1`): Sections 1.1.3, 3.1, 3.2,
  Appendix B, and Appendix H (`\ref{sec:Lyapunov_Normalization}`).

## Formalization Notes

None in the sections formalized here. Equation (556) of `ACH_16.tex` absorbs the constant aperture
factor $(\mathrm{Area}(A))^{-2}$ into $\mathcal{S}_{\text{chaos}}$;
`ae_tendsto_norm_sq_trajectoryFourierAvg_uniform` retains `(volume.real A)⁻¹ ^ 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_16847

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Pointwise Real RealInnerProductSpace Topology

/-! ### Private Auxiliary Lemmas -/

section PrivateHelpers

private abbrev Plane2D : Type := EuclideanSpace ℝ (Fin 2)

private lemma cexp_neg_two_pi_inner_eq (f x : Plane2D) :
    Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) =
      Complex.exp (((-2 * Real.pi * inner ℝ f x : ℝ) : ℂ) * Complex.I) := by
  push_cast; ring_nf

private lemma norm_cexp_neg_two_pi_inner_I (f x : Plane2D) :
    ‖Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖ = 1 := by
  rw [cexp_neg_two_pi_inner_eq]; exact Complex.norm_exp_ofReal_mul_I _

private lemma star_cexp_neg_two_pi_inner_I (f x : Plane2D) :
    starRingEnd ℂ (Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)) =
      Complex.exp (2 * Real.pi * inner ℝ f x * Complex.I) := by
  rw [cexp_neg_two_pi_inner_eq, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

private lemma cexp_neg_two_pi_inner_re (f x : Plane2D) :
    (Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)).re =
      Real.cos (2 * Real.pi * inner ℝ f x) := by
  rw [cexp_neg_two_pi_inner_eq, Complex.exp_ofReal_mul_I_re,
    show -2 * Real.pi * inner ℝ f x = -(2 * Real.pi * inner ℝ f x) by ring, Real.cos_neg]

private lemma integrable_fourier_integrand {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h : Plane2D → ℝ} {r : X → Plane2D} (hr : Measurable r) (hh : Integrable (fun x ↦ h (r x)) μ)
    (f : Plane2D) :
    Integrable
      (fun x ↦ (h (r x) : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f (r x) * Complex.I)) μ := by
  have h1 : Continuous (fun y : Plane2D ↦
      Complex.exp (-2 * Real.pi * inner ℝ f y * Complex.I)) :=
    Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id))).mul continuous_const)
  refine hh.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable
    hh.aestronglyMeasurable).mul (h1.measurable.comp hr).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, Complex.norm_real, norm_cexp_neg_two_pi_inner_I, mul_one]

private lemma spectralNorm_diagonal_fin2 {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    Matrix.spectralNorm (Matrix.diagonal (![a, b] : Fin 2 → ℝ)) = a := by
  have ha : 0 ≤ a := hb.trans hba
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![a, b] : Fin 2 → ℝ)
  refine le_antisymm ((Matrix.spectralNorm_le_iff ha).mpr fun v ↦ ?_) ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg v))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0 : (D.toEuclideanLin v).ofLp 0 = a * v.ofLp 0 := by
      change (D *ᵥ v.ofLp) 0 = a * v.ofLp 0; simp [D, Matrix.mulVec_diagonal]
    have h1 : (D.toEuclideanLin v).ofLp 1 = b * v.ofLp 1 := by
      change (D *ᵥ v.ofLp) 1 = b * v.ofLp 1; simp [D, Matrix.mulVec_diagonal]
    change ((D.toEuclideanLin v).ofLp 0) ^ 2 + ((D.toEuclideanLin v).ofLp 1) ^ 2 ≤
      a ^ 2 * ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2)
    rw [h0, h1]
    have hsq : b ^ 2 ≤ a ^ 2 := by nlinarith
    nlinarith [sq_nonneg (v.ofLp 1)]
  · let e₀ : Plane2D := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hmul : D.toEuclideanLin e₀ = a • e₀ := by
      ext i; fin_cases i
      · change (D *ᵥ e₀.ofLp) 0 = a * e₀.ofLp 0; simp [D, e₀, Matrix.mulVec_diagonal]
      · change (D *ᵥ e₀.ofLp) 1 = a * e₀.ofLp 1; simp [D, e₀, Matrix.mulVec_diagonal]
    simpa [hmul, e₀, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] using
      Matrix.norm_toEuclideanLin_le_spectralNorm D e₀

end PrivateHelpers

/-! ### 1. Chaotic Structure Function, Ergodic Orbit Approximation, and Fractal Scaling -/

section ChaoticStructureFunction

/-- Spatial chaotic structure function (`\ref{eq:chaos_struct_spatial_final}`). -/
def chaoticStructureFunction (A : Set (EuclideanSpace ℝ (Fin 2)))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖∫ x in A, (h x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖ ^ 2

/-- Definitional unfolding of `chaoticStructureFunction`. -/
theorem chaoticStructureFunction_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    chaoticStructureFunction A h = fun f ↦
      ‖∫ x in A, (h x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖ ^ 2 := by rfl

/-- Pointwise evaluation of `chaoticStructureFunction`. -/
@[simp, grind =]
theorem chaoticStructureFunction_apply (A : Set (EuclideanSpace ℝ (Fin 2)))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (f : EuclideanSpace ℝ (Fin 2)) :
    chaoticStructureFunction A h f =
      ‖∫ x in A, (h x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖ ^ 2 := by rfl

/-- Nonnegativity of `chaoticStructureFunction`. -/
theorem chaoticStructureFunction_nonneg (A : Set (EuclideanSpace ℝ (Fin 2)))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (f : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ chaoticStructureFunction A h f := by
  rw [chaoticStructureFunction_apply]; exact sq_nonneg _

/-- Even frequency symmetry $\mathcal{S}_{\text{chaos}}(-\mathbf{f}) =
\mathcal{S}_{\text{chaos}}(\mathbf{f})$ for any real-valued surface height `h`. -/
theorem chaoticStructureFunction_neg (A : Set (EuclideanSpace ℝ (Fin 2)))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (f : EuclideanSpace ℝ (Fin 2)) :
    chaoticStructureFunction A h (-f) = chaoticStructureFunction A h f := by
  rw [chaoticStructureFunction_apply, chaoticStructureFunction_apply]
  have hconj :
      ∫ x in A, (h x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ (-f) x * Complex.I) =
        starRingEnd ℂ
          (∫ x in A, (h x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)) := by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [map_mul, Complex.conj_ofReal, star_cexp_neg_two_pi_inner_I, inner_neg_left]
    congr 2; push_cast; ring
  rw [hconj, RCLike.norm_conj]

/-- $L^1$ peak bound: $\mathcal{S}_{\text{chaos}}(\mathbf{f}) \le (\iint_A |h|)^2$. -/
theorem chaoticStructureFunction_le_sq_integral_abs {A : Set (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (f : EuclideanSpace ℝ (Fin 2)) :
    chaoticStructureFunction A h f ≤ (∫ x in A, |h x|) ^ 2 := by
  rw [chaoticStructureFunction_apply]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans_eq ?_) 2
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_two_pi_inner_I,
    mul_one]

/-- Equality at $\mathbf{f} = 0$ for nonnegative height profiles on measurable $A$. -/
theorem chaoticStructureFunction_zero_of_nonneg {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hnonneg : ∀ x ∈ A, 0 ≤ h x) :
    chaoticStructureFunction A h 0 = (∫ x in A, |h x|) ^ 2 := by
  rw [chaoticStructureFunction_apply]
  have hsimp :
      ∫ x in A, (h x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ (0 : Plane2D) x * Complex.I) =
        ((∫ x in A, h x : ℝ) : ℂ) := by simp [integral_complex_ofReal]
  rw [hsimp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1; exact setIntegral_congr_fun hA fun x hx ↦ (abs_of_nonneg (hnonneg x hx)).symm

/-- **Fractal Dilation Scaling Law** (`\ref{eq:scaling_law}`): under spatial dilation of $A$ to
$\alpha^{-1} A$ and self-affine height rescaling $h_\alpha(\mathbf{x}) = \alpha^{D_f - 2}
h(\alpha \mathbf{x})$ ($\alpha > 0$), $\mathcal{S}_{\text{chaos}}^{(\alpha)}(\alpha \mathbf{f}) =
\alpha^{-(8 - 2 D_f)} \mathcal{S}_{\text{chaos}}(\mathbf{f})$. -/
theorem chaoticStructureFunction_rescaled_dilation (A : Set (EuclideanSpace ℝ (Fin 2)))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (D_f : ℝ) {α : ℝ} (hα : 0 < α)
    (f : EuclideanSpace ℝ (Fin 2)) :
    chaoticStructureFunction ((fun x ↦ α⁻¹ • x) '' A)
        (fun x ↦ α ^ (D_f - 2) * h (α • x)) (α • f) =
      α ^ (-(8 - 2 * D_f)) * chaoticStructureFunction A h f := by
  rw [chaoticStructureFunction_apply, chaoticStructureFunction_apply]
  let g : Plane2D → ℂ := fun y ↦ (h y : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f y * Complex.I)
  have hcomp :
      (fun x : Plane2D ↦ ((α ^ (D_f - 2) * h (α • x) : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * inner ℝ (α • f) x * Complex.I)) =
        fun x ↦ ((α ^ (D_f - 2) : ℝ) : ℂ) * g (α • x) := by
    ext x; simp only [g, Complex.ofReal_mul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, mul_assoc]
  have hsmul_set : α • ((fun x ↦ α⁻¹ • x) '' A) = A := by
    ext y; constructor
    · rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩; change α • α⁻¹ • a ∈ A; rwa [smul_inv_smul₀ hα.ne']
    · intro hy; exact ⟨α⁻¹ • y, ⟨y, hy, rfl⟩, smul_inv_smul₀ hα.ne' y⟩
  have hfin : Module.finrank ℝ Plane2D = 2 := by simp [Plane2D, finrank_euclideanSpace]
  rw [hcomp, integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos volume g ((fun x ↦ α⁻¹ • x) '' A) hα,
    hsmul_set, hfin, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  rw [← Real.rpow_natCast α 2, ← Real.rpow_neg hα.le, ← Real.rpow_add hα,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hα.le]
  congr 1; push_cast; ring

/-- Trajectory-based discrete Fourier average (`\ref{eq:chaos_struct_trajectory_final}`). -/
def trajectoryFourierAvg (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (f : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
    (h (r n) : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f (r n) * Complex.I)

/-- Definitional unfolding of `trajectoryFourierAvg`. -/
theorem trajectoryFourierAvg_def (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    trajectoryFourierAvg h r N = fun f ↦
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        (h (r n) : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f (r n) * Complex.I) := by rfl

/-- Pointwise evaluation of `trajectoryFourierAvg`. -/
@[simp, grind =]
theorem trajectoryFourierAvg_apply (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (f : EuclideanSpace ℝ (Fin 2)) :
    trajectoryFourierAvg h r N f =
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        (h (r n) : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f (r n) * Complex.I) := by rfl

/-- **Ergodic Trajectory Fourier Convergence (General Probability Space)**: Birkhoff's pointwise
ergodic theorem yields $\mu$-a.e. convergence of `trajectoryFourierAvg`. -/
theorem ae_tendsto_trajectoryFourierAvg_ergodic {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ)
    {r : X → EuclideanSpace ℝ (Fin 2)} (hr : Measurable r)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : Integrable (fun x ↦ h (r x)) μ)
    (f : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun N ↦ trajectoryFourierAvg h (fun n ↦ r (T^[n] x₀)) N f) atTop
      (𝓝 (∫ x, (h (r x) : ℂ) *
        Complex.exp (-2 * Real.pi * inner ℝ f (r x) * Complex.I) ∂μ)) := by
  let g : X → ℂ := fun x ↦
    (h (r x) : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f (r x) * Complex.I)
  have hg : Integrable g μ := integrable_fourier_integrand hr hh f
  filter_upwards [hErg.ae_tendsto_birkhoffAverage_integral hg.re,
    hErg.ae_tendsto_birkhoffAverage_integral hg.im] with x₀ hxre hxim
  have h_eq : ∀ N : ℕ, trajectoryFourierAvg h (fun n ↦ r (T^[n] x₀)) N f =
      ((birkhoffAverage ℝ T (fun x ↦ (g x).re) N x₀ : ℝ) : ℂ) +
        ((birkhoffAverage ℝ T (fun x ↦ (g x).im) N x₀ : ℝ) : ℂ) * Complex.I := by
    intro N
    have hcast : ((N : ℂ)⁻¹).re = (N : ℝ)⁻¹ ∧ ((N : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
    apply Complex.ext <;>
      simp [trajectoryFourierAvg_apply, birkhoffAverage, birkhoffSum, smul_eq_mul,
        hcast.1, hcast.2, g]
  have hlim_eq : ∫ x, g x ∂μ =
      ((∫ x, (g x).re ∂μ : ℝ) : ℂ) + ((∫ x, (g x).im ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (∫ x, g x ∂μ),
      show (∫ x, g x ∂μ).re = ∫ x, (g x).re ∂μ from (Complex.reCLM.integral_comp_comm hg).symm,
      show (∫ x, g x ∂μ).im = ∫ x, (g x).im ∂μ from (Complex.imCLM.integral_comp_comm hg).symm]
  simp_rw [h_eq]
  change Tendsto _ atTop (𝓝 (∫ x, g x ∂μ)); rw [hlim_eq]
  exact (Complex.continuous_ofReal.tendsto _ |>.comp hxre).add
    ((Complex.continuous_ofReal.tendsto _ |>.comp hxim).mul tendsto_const_nhds)

/-- **Uniform-Aperture Ergodic Trajectory Fourier Convergence**
(`\ref{eq:chaos_struct_trajectory_final}`). -/
theorem ae_tendsto_trajectoryFourierAvg_uniform {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA_pos : 0 < volume.real A)
    {r : X → EuclideanSpace ℝ (Fin 2)} (hr : Measurable r)
    (hmap : μ.map r = (ENNReal.ofReal (volume.real A))⁻¹ • volume.restrict A)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : IntegrableOn h A)
    (f : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun N ↦ trajectoryFourierAvg h (fun n ↦ r (T^[n] x₀)) N f) atTop
      (𝓝 (((volume.real A : ℂ)⁻¹) *
        ∫ y in A, (h y : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f y * Complex.I))) := by
  have hc_ne_top : (ENNReal.ofReal (volume.real A))⁻¹ ≠ ⊤ := by
    rw [ne_eq, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero]; linarith
  have hh_map : Integrable h (μ.map r) := by rw [hmap]; exact hh.smul_measure hc_ne_top
  have hh_comp : Integrable (fun x ↦ h (r x)) μ :=
    (integrable_map_measure hh_map.aestronglyMeasurable hr.aemeasurable).mp hh_map
  let g : Plane2D → ℂ := fun y ↦ (h y : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f y * Complex.I)
  have hg_map : Integrable g (μ.map r) := by
    rw [hmap]; exact (integrable_fourier_integrand measurable_id hh f).smul_measure hc_ne_top
  have hint_eq : ∫ x, g (r x) ∂μ = ((volume.real A : ℂ)⁻¹) * ∫ y in A, g y := by
    rw [← integral_map hr.aemeasurable hg_map.aestronglyMeasurable, hmap, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hA_pos.le, Complex.real_smul, Complex.ofReal_inv]
  have hmain := ae_tendsto_trajectoryFourierAvg_ergodic hErg hr hh_comp f
  change ∀ᵐ x₀ ∂μ, Tendsto _ atTop (𝓝 (∫ x, g (r x) ∂μ)) at hmain
  rwa [hint_eq] at hmain

/-- **Trajectory-Based Chaotic Structure Function Convergence** (`ACH_16.tex`, Eq. (556)--(562)). -/
theorem ae_tendsto_norm_sq_trajectoryFourierAvg_uniform {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA_pos : 0 < volume.real A)
    {r : X → EuclideanSpace ℝ (Fin 2)} (hr : Measurable r)
    (hmap : μ.map r = (ENNReal.ofReal (volume.real A))⁻¹ • volume.restrict A)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : IntegrableOn h A)
    (f : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun N ↦ ‖trajectoryFourierAvg h (fun n ↦ r (T^[n] x₀)) N f‖ ^ 2) atTop
      (𝓝 ((volume.real A)⁻¹ ^ 2 * chaoticStructureFunction A h f)) := by
  filter_upwards [ae_tendsto_trajectoryFourierAvg_uniform hErg hA_pos hr hmap hh f] with x₀ hx₀
  have hval :
      ‖((volume.real A : ℂ)⁻¹) *
          ∫ y in A, (h y : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f y * Complex.I)‖ ^ 2 =
        (volume.real A)⁻¹ ^ 2 * chaoticStructureFunction A h f := by
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA_pos,
      chaoticStructureFunction_apply]
  simpa only [hval] using (hx₀.norm).pow 2

/-- **Concrete Chaotic Non-Vacuity Witness (Full Logistic Map)**: instantiating
`ae_tendsto_trajectoryFourierAvg_ergodic` on `Dynamics.fullLogisticMap` and
`Dynamics.arcsineMeasure`. -/
theorem ae_tendsto_trajectoryFourierAvg_logistic_witness (f : EuclideanSpace ℝ (Fin 2)) :
    let r : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ EuclideanSpace.single (0 : Fin 2) x
    ∀ᵐ x₀ ∂Dynamics.arcsineMeasure,
      Tendsto (fun N ↦ trajectoryFourierAvg (fun _ ↦ (1 : ℝ))
          (fun n ↦ r (Dynamics.fullLogisticMap^[n] x₀)) N f) atTop
        (𝓝 (∫ x, (1 : ℂ) *
          Complex.exp (-2 * Real.pi * inner ℝ f (r x) * Complex.I) ∂Dynamics.arcsineMeasure)) := by
  intro r
  have hr : Measurable r := by
    have heq : r = fun x : ℝ ↦ x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext x i; fin_cases i <;> simp [r]
    rw [heq]; exact (continuous_id.smul continuous_const).measurable
  simpa only [Complex.ofReal_one] using ae_tendsto_trajectoryFourierAvg_ergodic
    Dynamics.ergodic_fullLogisticMap_arcsineMeasure hr (h := fun _ ↦ (1 : ℝ))
    (integrable_const (1 : ℝ)) f

end ChaoticStructureFunction

/-! ### 2. Appendix B: Temporal Trajectory Fourier Transform & Diagonal Form-Factor Reduction -/

section AppendixB

/-- Temporal Fourier transform along a continuous trajectory `r` over $[0, T]$
(`\ref{eq:temp_fourier}`). -/
def temporalTrajectoryFourier (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2)) (T : ℝ) : ℂ :=
  ∫ t in Set.Ioc 0 T,
    (h (r t) : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I)

/-- Definitional unfolding of `temporalTrajectoryFourier`. -/
theorem temporalTrajectoryFourier_def (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2)) :
    temporalTrajectoryFourier h r f = fun T ↦
      ∫ t in Set.Ioc 0 T,
        (h (r t) : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I) := by rfl

/-- Pointwise evaluation of `temporalTrajectoryFourier`. -/
@[simp, grind =]
theorem temporalTrajectoryFourier_apply (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    temporalTrajectoryFourier h r f T =
      ∫ t in Set.Ioc 0 T,
        (h (r t) : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I) := by rfl

/-- Ensemble-averaged trajectory structure function (`\ref{eq:structure_function}`). -/
def ensembleTrajectoryStructure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ) (r : Ω → ℝ → EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2)) (T : ℝ) : ℝ :=
  (1 / T) * ∫ ω, ‖temporalTrajectoryFourier (h ω) (r ω) f T‖ ^ 2 ∂P

/-- Definitional unfolding of `ensembleTrajectoryStructure`. -/
theorem ensembleTrajectoryStructure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ) (r : Ω → ℝ → EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2)) :
    ensembleTrajectoryStructure P h r f = fun T ↦
      (1 / T) * ∫ ω, ‖temporalTrajectoryFourier (h ω) (r ω) f T‖ ^ 2 ∂P := by rfl

/-- Pointwise evaluation of `ensembleTrajectoryStructure`. -/
@[simp, grind =]
theorem ensembleTrajectoryStructure_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ) (r : Ω → ℝ → EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    ensembleTrajectoryStructure P h r f T =
      (1 / T) * ∫ ω, ‖temporalTrajectoryFourier (h ω) (r ω) f T‖ ^ 2 ∂P := by rfl

/-- Nonnegativity of `ensembleTrajectoryStructure` for `0 < T`. -/
theorem ensembleTrajectoryStructure_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ) (r : Ω → ℝ → EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2)) {T : ℝ} (hT : 0 < T) :
    0 ≤ ensembleTrajectoryStructure P h r f T := by
  rw [ensembleTrajectoryStructure_apply]
  exact mul_nonneg (one_div_nonneg.mpr hT.le) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Geometric mode form factor $\mathcal{G}_n(\mathbf{f}, T)$ (`\ref{eq:structure_diagonal}`). -/
def trajectoryModeFormFactor (r : ℝ → EuclideanSpace ℝ (Fin 2))
    (fn f : EuclideanSpace ℝ (Fin 2)) (T : ℝ) : ℝ :=
  (1 / (2 * T)) *
    (‖∫ t in Set.Ioc 0 T,
        (Real.cos (2 * Real.pi * inner ℝ fn (r t)) : ℂ) *
          Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I)‖ ^ 2 +
     ‖∫ t in Set.Ioc 0 T,
        (Real.sin (2 * Real.pi * inner ℝ fn (r t)) : ℂ) *
          Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I)‖ ^ 2)

/-- Definitional unfolding of `trajectoryModeFormFactor`. -/
theorem trajectoryModeFormFactor_def (r : ℝ → EuclideanSpace ℝ (Fin 2))
    (fn f : EuclideanSpace ℝ (Fin 2)) :
    trajectoryModeFormFactor r fn f = fun T ↦
      (1 / (2 * T)) *
        (‖∫ t in Set.Ioc 0 T,
            (Real.cos (2 * Real.pi * inner ℝ fn (r t)) : ℂ) *
              Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I)‖ ^ 2 +
         ‖∫ t in Set.Ioc 0 T,
            (Real.sin (2 * Real.pi * inner ℝ fn (r t)) : ℂ) *
              Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I)‖ ^ 2) := by rfl

/-- Pointwise evaluation of `trajectoryModeFormFactor`. -/
@[simp, grind =]
theorem trajectoryModeFormFactor_apply (r : ℝ → EuclideanSpace ℝ (Fin 2))
    (fn f : EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    trajectoryModeFormFactor r fn f T =
      (1 / (2 * T)) *
        (‖∫ t in Set.Ioc 0 T,
            (Real.cos (2 * Real.pi * inner ℝ fn (r t)) : ℂ) *
              Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I)‖ ^ 2 +
         ‖∫ t in Set.Ioc 0 T,
            (Real.sin (2 * Real.pi * inner ℝ fn (r t)) : ℂ) *
              Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I)‖ ^ 2) := by rfl

/-- Nonnegativity of `trajectoryModeFormFactor` for `0 < T`. -/
theorem trajectoryModeFormFactor_nonneg (r : ℝ → EuclideanSpace ℝ (Fin 2))
    (fn f : EuclideanSpace ℝ (Fin 2)) {T : ℝ} (hT : 0 < T) :
    0 ≤ trajectoryModeFormFactor r fn f T := by
  rw [trajectoryModeFormFactor_apply]
  exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two hT.le)) (by positivity)

private lemma norm_sq_setIntegral_real_mul_cexp {u : ℝ → ℝ} (hu : Continuous u)
    {r : ℝ → Plane2D} (hr : Continuous r) (f : Plane2D) (T : ℝ) :
    ‖∫ t in Set.Ioc 0 T,
        (u t : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I)‖ ^ 2 =
      ∫ t₁ in Set.Ioc 0 T, ∫ t₂ in Set.Ioc 0 T,
        u t₁ * u t₂ * Real.cos (2 * Real.pi * inner ℝ f (r t₁ - r t₂)) := by
  let g : ℝ → ℂ := fun t ↦ (u t : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I)
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp hu).mul (Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner hr))).mul continuous_const))
  have hg_int : IntegrableOn g (Set.Ioc 0 T) :=
    (hg_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnorm_sq : ‖∫ t in Set.Ioc 0 T, g t‖ ^ 2 =
      ((∫ t₁ in Set.Ioc 0 T, g t₁) * starRingEnd ℂ (∫ t₂ in Set.Ioc 0 T, g t₂)).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hnorm_sq, ← integral_conj]
  have hprod : (∫ t₁ in Set.Ioc 0 T, g t₁) * (∫ t₂ in Set.Ioc 0 T, starRingEnd ℂ (g t₂)) =
      ∫ t₁ in Set.Ioc 0 T, ∫ t₂ in Set.Ioc 0 T, g t₁ * starRingEnd ℂ (g t₂) := by
    simp_rw [integral_const_mul, integral_mul_const]
  have houter_int : IntegrableOn (fun t₁ ↦ ∫ t₂ in Set.Ioc 0 T, g t₁ * starRingEnd ℂ (g t₂))
      (Set.Ioc 0 T) := by simp_rw [integral_const_mul]; exact hg_int.mul_const _
  rw [hprod, show (∫ t₁ in Set.Ioc 0 T, ∫ t₂ in Set.Ioc 0 T, g t₁ * starRingEnd ℂ (g t₂)).re =
      ∫ t₁ in Set.Ioc 0 T, (∫ t₂ in Set.Ioc 0 T, g t₁ * starRingEnd ℂ (g t₂)).re from
    (Complex.reCLM.integral_comp_comm houter_int).symm]
  refine integral_congr_ae (Eventually.of_forall fun t₁ ↦ ?_); dsimp only
  have hg_conj_int : IntegrableOn (fun t₂ ↦ starRingEnd ℂ (g t₂)) (Set.Ioc 0 T) :=
    ((Complex.continuous_conj.comp hg_cont).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [show (∫ t₂ in Set.Ioc 0 T, g t₁ * starRingEnd ℂ (g t₂)).re =
      ∫ t₂ in Set.Ioc 0 T, (g t₁ * starRingEnd ℂ (g t₂)).re from
    (Complex.reCLM.integral_comp_comm (hg_conj_int.const_mul (g t₁))).symm]
  refine integral_congr_ae (Eventually.of_forall fun t₂ ↦ ?_); dsimp only
  have hexp : g t₁ * starRingEnd ℂ (g t₂) = ((u t₁ * u t₂ : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * inner ℝ f (r t₁ - r t₂) * Complex.I) := by
    simp only [g, map_mul, Complex.conj_ofReal, star_cexp_neg_two_pi_inner_I, Complex.ofReal_mul]
    calc
      (u t₁ : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f (r t₁) * Complex.I) *
          ((u t₂ : ℂ) * Complex.exp (2 * Real.pi * inner ℝ f (r t₂) * Complex.I))
        = (u t₁ : ℂ) * (u t₂ : ℂ) *
            (Complex.exp (-2 * Real.pi * inner ℝ f (r t₁) * Complex.I) *
              Complex.exp (2 * Real.pi * inner ℝ f (r t₂) * Complex.I)) := by ring
      _ = (u t₁ : ℂ) * (u t₂ : ℂ) *
            Complex.exp (-2 * Real.pi * inner ℝ f (r t₁ - r t₂) * Complex.I) := by
          rw [← Complex.exp_add, inner_sub_right]; congr 2; push_cast; ring
  rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    cexp_neg_two_pi_inner_re]

/-- **Double-Integral Representation of the Mode Form Factor** (`\ref{eq:structure_explicit}`)
for `0 < T`. -/
theorem trajectoryModeFormFactor_eq_doubleIntegral {r : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hr : Continuous r) (fn f : EuclideanSpace ℝ (Fin 2)) (T : ℝ) (hT : 0 < T) :
    trajectoryModeFormFactor r fn f T =
      (1 / (2 * T)) * ∫ t₁ in Set.Ioc 0 T, ∫ t₂ in Set.Ioc 0 T,
        Real.cos (2 * Real.pi * inner ℝ fn (r t₁ - r t₂)) *
          Real.cos (2 * Real.pi * inner ℝ f (r t₁ - r t₂)) := by
  let uc : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * inner ℝ fn (r t))
  let us : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * inner ℝ fn (r t))
  have huc : Continuous uc :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner hr))
  have hus : Continuous us :=
    Real.continuous_sin.comp (continuous_const.mul (continuous_const.inner hr))
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hT.ne')
  rw [trajectoryModeFormFactor_apply,
    ← mul_assoc, mul_one_div_cancel (mul_ne_zero two_ne_zero hT.ne'), one_mul,
    ← mul_assoc, mul_one_div_cancel (mul_ne_zero two_ne_zero hT.ne'), one_mul,
    norm_sq_setIntegral_real_mul_cexp huc hr f T,
    norm_sq_setIntegral_real_mul_cexp hus hr f T]
  have hdiff : Continuous (fun p : ℝ × ℝ ↦ r p.1 - r p.2) :=
    (hr.comp continuous_fst).sub (hr.comp continuous_snd)
  have hcont_c : Continuous (fun p : ℝ × ℝ ↦
      uc p.1 * uc p.2 * Real.cos (2 * Real.pi * inner ℝ f (r p.1 - r p.2))) :=
    ((huc.comp continuous_fst).mul (huc.comp continuous_snd)).mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner hdiff)))
  have hcont_s : Continuous (fun p : ℝ × ℝ ↦
      us p.1 * us p.2 * Real.cos (2 * Real.pi * inner ℝ f (r p.1 - r p.2))) :=
    ((hus.comp continuous_fst).mul (hus.comp continuous_snd)).mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner hdiff)))
  have hsub_prod : Set.Ioc (0 : ℝ) T ×ˢ Set.Ioc (0 : ℝ) T ⊆
      Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hint_outer_c : IntegrableOn
      (fun t₁ ↦ ∫ t₂ in Set.Ioc 0 T,
        uc t₁ * uc t₂ * Real.cos (2 * Real.pi * inner ℝ f (r t₁ - r t₂))) (Set.Ioc 0 T) := by
    have hprod : IntegrableOn
        (fun p : ℝ × ℝ ↦ uc p.1 * uc p.2 * Real.cos (2 * Real.pi * inner ℝ f (r p.1 - r p.2)))
        (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) :=
      (hcont_c.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_prod
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hprod
    exact hprod.integral_prod_left
  have hint_outer_s : IntegrableOn
      (fun t₁ ↦ ∫ t₂ in Set.Ioc 0 T,
        us t₁ * us t₂ * Real.cos (2 * Real.pi * inner ℝ f (r t₁ - r t₂))) (Set.Ioc 0 T) := by
    have hprod : IntegrableOn
        (fun p : ℝ × ℝ ↦ us p.1 * us p.2 * Real.cos (2 * Real.pi * inner ℝ f (r p.1 - r p.2)))
        (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) :=
      (hcont_s.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_prod
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hprod
    exact hprod.integral_prod_left
  rw [← integral_add hint_outer_c hint_outer_s]
  refine integral_congr_ae (Eventually.of_forall fun t₁ ↦ ?_); dsimp only
  have hc_in : IntegrableOn
      (fun t₂ ↦ uc t₁ * uc t₂ * Real.cos (2 * Real.pi * inner ℝ f (r t₁ - r t₂))) (Set.Ioc 0 T) :=
    ((hcont_c.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hs_in : IntegrableOn
      (fun t₂ ↦ us t₁ * us t₂ * Real.cos (2 * Real.pi * inner ℝ f (r t₁ - r t₂))) (Set.Ioc 0 T) :=
    ((hcont_s.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  rw [← integral_add hc_in hs_in]
  refine integral_congr_ae (Eventually.of_forall fun t₂ ↦ ?_); dsimp only
  have htrig : uc t₁ * uc t₂ + us t₁ * us t₂ =
      Real.cos (2 * Real.pi * inner ℝ fn (r t₁ - r t₂)) := by
    simp only [uc, us]; rw [← Real.cos_sub, inner_sub_right]; congr 1; ring
  calc
    uc t₁ * uc t₂ * Real.cos (2 * Real.pi * inner ℝ f (r t₁ - r t₂)) +
        us t₁ * us t₂ * Real.cos (2 * Real.pi * inner ℝ f (r t₁ - r t₂))
      = (uc t₁ * uc t₂ + us t₁ * us t₂) *
          Real.cos (2 * Real.pi * inner ℝ f (r t₁ - r t₂)) := by ring
    _ = Real.cos (2 * Real.pi * inner ℝ fn (r t₁ - r t₂)) *
          Real.cos (2 * Real.pi * inner ℝ f (r t₁ - r t₂)) := by rw [htrig]

/-- **Random Phase Orthogonality from Pairwise Independence**. -/
theorem phaseOrthogonality_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {φ : Fin M → Ω → ℝ}
    (hmeas : ∀ n, AEMeasurable (φ n) P)
    (hindep : Pairwise fun n m ↦ IndepFun (φ n) (φ m) P)
    (hcos1 : ∀ n, ∫ ω, Real.cos (φ n ω) ∂P = 0)
    (hsin1 : ∀ n, ∫ ω, Real.sin (φ n ω) ∂P = 0)
    (hcos2 : ∀ n, ∫ ω, Real.cos (2 * φ n ω) ∂P = 0)
    (hsin2 : ∀ n, ∫ ω, Real.sin (2 * φ n ω) ∂P = 0)
    (n m : Fin M) (α β : ℝ) :
    ∫ ω, Real.cos (α + φ n ω) * Real.cos (β + φ m ω) ∂P =
      if n = m then (1 / 2 : ℝ) * Real.cos (α - β) else 0 := by
  have hint_cos : ∀ (k : Fin M) (c : ℝ), Integrable (fun ω ↦ Real.cos (c * φ k ω)) P := fun k c ↦
    Integrable.of_bound
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        (hmeas k).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hint_sin : ∀ (k : Fin M) (c : ℝ), Integrable (fun ω ↦ Real.sin (c * φ k ω)) P := fun k c ↦
    Integrable.of_bound
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        (hmeas k).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
  by_cases hnm : n = m
  · subst hnm; simp only [↓reduceIte]
    have hident : (fun ω ↦ Real.cos (α + φ n ω) * Real.cos (β + φ n ω)) =
        fun ω ↦ ((1 / 2 : ℝ) * Real.cos (α - β) +
          ((1 / 2 : ℝ) * Real.cos (α + β)) * Real.cos (2 * φ n ω)) -
          ((1 / 2 : ℝ) * Real.sin (α + β)) * Real.sin (2 * φ n ω) := by
      ext ω
      have h1 := Real.cos_sub (α + φ n ω) (β + φ n ω)
      have h2 := Real.cos_add (α + φ n ω) (β + φ n ω)
      have hprod : Real.cos (α + φ n ω) * Real.cos (β + φ n ω) =
          (Real.cos ((α + φ n ω) - (β + φ n ω)) + Real.cos ((α + φ n ω) + (β + φ n ω))) / 2 := by
        linarith
      rw [hprod, show (α + φ n ω) - (β + φ n ω) = α - β by ring,
        show (α + φ n ω) + (β + φ n ω) = (α + β) + 2 * φ n ω by ring, Real.cos_add]; ring
    have hint12 : Integrable (fun ω ↦ (1 / 2 : ℝ) * Real.cos (α - β) +
        ((1 / 2 : ℝ) * Real.cos (α + β)) * Real.cos (2 * φ n ω)) P :=
      (integrable_const _).add ((hint_cos n 2).const_mul _)
    rw [hident, integral_sub hint12 ((hint_sin n 2).const_mul _),
      integral_add (integrable_const _) ((hint_cos n 2).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      hcos2 n, hsin2 n]
    ring
  · simp only [hnm, ↓reduceIte]
    let f₁ : ℝ → ℝ := fun θ ↦ Real.cos (α + θ)
    let f₂ : ℝ → ℝ := fun θ ↦ Real.cos (β + θ)
    have hf₁ : Continuous f₁ := Real.continuous_cos.comp (continuous_const.add continuous_id)
    have hf₂ : Continuous f₂ := Real.continuous_cos.comp (continuous_const.add continuous_id)
    have hprod :=
      ((hindep hnm).comp hf₁.measurable hf₂.measurable).integral_fun_mul_eq_mul_integral
        (hf₁.comp_aestronglyMeasurable (hmeas n).aestronglyMeasurable)
        (hf₂.comp_aestronglyMeasurable (hmeas m).aestronglyMeasurable)
    have hcos_n : Integrable (fun ω ↦ Real.cos (φ n ω)) P := by simpa using hint_cos n 1
    have hsin_n : Integrable (fun ω ↦ Real.sin (φ n ω)) P := by simpa using hint_sin n 1
    have hzero : ∫ ω, f₁ (φ n ω) ∂P = 0 := by
      rw [show (fun ω ↦ f₁ (φ n ω)) =
          fun ω ↦ Real.cos α * Real.cos (φ n ω) - Real.sin α * Real.sin (φ n ω) from
        funext fun ω ↦ Real.cos_add α (φ n ω),
        integral_sub (hcos_n.const_mul _) (hsin_n.const_mul _),
        integral_const_mul, integral_const_mul, hcos1 n, hsin1 n]
      ring
    simpa [f₁, f₂, hzero] using hprod

/-- Uniform random phase on $(0, 2\pi]$ has vanishing first and second trigonometric moments. -/
theorem uniformPhase_trig_moments_zero :
    let P_unif : Measure ℝ :=
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))
    IsProbabilityMeasure P_unif ∧
      (∫ θ, Real.cos θ ∂P_unif = 0) ∧ (∫ θ, Real.sin θ ∂P_unif = 0) ∧
      (∫ θ, Real.cos (2 * θ) ∂P_unif = 0) ∧ (∫ θ, Real.sin (2 * θ) ∂P_unif = 0) := by
  intro P_unif
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨⟨by simp only [P_unif, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, smul_eq_mul]; exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top⟩,
    ?_, ?_, ?_, ?_⟩
  · simp only [P_unif, integral_smul_measure, smul_eq_mul]
    rw [← intervalIntegral.integral_of_le h2pi_pos.le, integral_cos, Real.sin_two_pi,
      Real.sin_zero, sub_self, mul_zero]
  · simp only [P_unif, integral_smul_measure, smul_eq_mul]
    rw [← intervalIntegral.integral_of_le h2pi_pos.le, integral_sin, Real.cos_two_pi,
      Real.cos_zero, sub_self, mul_zero]
  · simp only [P_unif, integral_smul_measure, smul_eq_mul]
    rw [← intervalIntegral.integral_of_le h2pi_pos.le]
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u)
      (by norm_num : (2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [mul_zero, show 2 * (2 * Real.pi) = 4 * Real.pi by ring, integral_cos] at hcomp
    have hsin4 : Real.sin (4 * Real.pi) = 0 := by
      rw [show (4 : ℝ) * Real.pi = (4 : ℕ) * Real.pi by norm_num]; exact Real.sin_nat_mul_pi 4
    rw [hcomp, hsin4, Real.sin_zero, sub_self, smul_zero, mul_zero]
  · simp only [P_unif, integral_smul_measure, smul_eq_mul]
    rw [← intervalIntegral.integral_of_le h2pi_pos.le]
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u)
      (by norm_num : (2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [mul_zero, show 2 * (2 * Real.pi) = 4 * Real.pi by ring, integral_sin] at hcomp
    have hcos4 : Real.cos (4 * Real.pi) = 1 := by
      rw [show (4 : ℝ) * Real.pi = (2 : ℕ) * (2 * Real.pi) by ring]; exact Real.cos_nat_mul_two_pi 2
    rw [hcomp, hcos4, Real.cos_zero, sub_self, smul_zero, mul_zero]

/-- **Appendix B Diagonal Form-Factor Reduction** (`\ref{eq:structure_diagonal}`): for `0 < T` and
a multi-mode surface along a continuous trajectory `r` with phase-orthogonal random phases `φ`,
all cross-mode terms ($n \ne m$) cancel identically, yielding
$\sum_n A_n^2 \mathcal{G}_n(\mathbf{f}, T)$. -/
theorem ensembleTrajectoryStructure_diagonal_reduction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {M : ℕ}
    (A : Fin M → ℝ) (freq : Fin M → EuclideanSpace ℝ (Fin 2))
    {φ : Fin M → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (φ n) P)
    (hphase : ∀ n m : Fin M, ∀ α β : ℝ,
      ∫ ω, Real.cos (α + φ n ω) * Real.cos (β + φ m ω) ∂P =
        if n = m then (1 / 2 : ℝ) * Real.cos (α - β) else 0)
    {r : ℝ → EuclideanSpace ℝ (Fin 2)} (hr : Continuous r)
    (f : EuclideanSpace ℝ (Fin 2)) (T : ℝ) (hT : 0 < T) :
    ensembleTrajectoryStructure P
        (fun ω x ↦ ∑ n : Fin M, A n * Real.cos (2 * Real.pi * inner ℝ (freq n) x + φ n ω))
        (fun _ ↦ r) f T =
      ∑ n : Fin M, (A n) ^ 2 * trajectoryModeFormFactor r (freq n) f T := by
  let e : ℝ → ℂ := fun t ↦ Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I)
  let gc : Fin M → ℝ → ℂ := fun n t ↦ (Real.cos (2 * Real.pi * inner ℝ (freq n) (r t)) : ℂ) * e t
  let gs : Fin M → ℝ → ℂ := fun n t ↦ (Real.sin (2 * Real.pi * inner ℝ (freq n) (r t)) : ℂ) * e t
  let C : Fin M → ℂ := fun n ↦ ∫ t in Set.Ioc 0 T, gc n t
  let S : Fin M → ℂ := fun n ↦ ∫ t in Set.Ioc 0 T, gs n t
  have he_cont : Continuous e := Complex.continuous_exp.comp ((continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.inner hr))).mul continuous_const)
  have hint_c : ∀ n, IntegrableOn (gc n) (Set.Ioc 0 T) := fun n ↦
    (((Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.inner hr)))).mul he_cont).integrableOn_Icc)
      |>.mono_set Set.Ioc_subset_Icc_self
  have hint_s : ∀ n, IntegrableOn (gs n) (Set.Ioc 0 T) := fun n ↦
    (((Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_const.mul (continuous_const.inner hr)))).mul he_cont).integrableOn_Icc)
      |>.mono_set Set.Ioc_subset_Icc_self
  let z : Fin M → Ω → ℂ := fun n ω ↦
    (A n : ℂ) * (C n * (Real.cos (φ n ω) : ℂ) - S n * (Real.sin (φ n ω) : ℂ))
  have hfactor : ∀ ω, temporalTrajectoryFourier
      (fun x ↦ ∑ n : Fin M, A n * Real.cos (2 * Real.pi * inner ℝ (freq n) x + φ n ω)) r f T =
      ∑ n : Fin M, z n ω := by
    intro ω; rw [temporalTrajectoryFourier_apply]
    have hpt : ∀ t, ((∑ n : Fin M, A n *
        Real.cos (2 * Real.pi * inner ℝ (freq n) (r t) + φ n ω) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * inner ℝ f (r t) * Complex.I) =
        ∑ n : Fin M, (A n : ℂ) *
          (gc n t * (Real.cos (φ n ω) : ℂ) - gs n t * (Real.sin (φ n ω) : ℂ)) := fun t ↦ by
      rw [Complex.ofReal_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [gc, gs, e, Complex.ofReal_mul, Real.cos_add, Complex.ofReal_sub]; ring
    simp_rw [hpt]
    have hint_n : ∀ n : Fin M, IntegrableOn (fun t ↦ (A n : ℂ) *
        (gc n t * (Real.cos (φ n ω) : ℂ) - gs n t * (Real.sin (φ n ω) : ℂ))) (Set.Ioc 0 T) :=
      fun n ↦ (((hint_c n).mul_const _).sub ((hint_s n).mul_const _)).const_mul _
    rw [integral_finsetSum Finset.univ (fun n _ ↦ hint_n n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, integral_sub ((hint_c n).mul_const _) ((hint_s n).mul_const _),
      integral_mul_const, integral_mul_const]
  have hsin_shift : ∀ x : ℝ, Real.cos (-(Real.pi / 2) + x) = Real.sin x := fun x ↦ by
    rw [show -(Real.pi / 2) + x = x - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  have hcc : ∀ n m, ∫ ω, Real.cos (φ n ω) * Real.cos (φ m ω) ∂P =
      if n = m then (1 / 2 : ℝ) else 0 :=
    fun n m ↦ by simpa [zero_add, sub_self, Real.cos_zero] using hphase n m 0 0
  have hss : ∀ n m, ∫ ω, Real.sin (φ n ω) * Real.sin (φ m ω) ∂P =
      if n = m then (1 / 2 : ℝ) else 0 := fun n m ↦ by
    simpa [hsin_shift, sub_self, Real.cos_zero] using hphase n m (-(Real.pi / 2)) (-(Real.pi / 2))
  have hcs : ∀ n m, ∫ ω, Real.cos (φ n ω) * Real.sin (φ m ω) ∂P = 0 := fun n m ↦ by
    simpa only [zero_add, hsin_shift, zero_sub, neg_neg, Real.cos_pi_div_two, mul_zero,
      ite_self] using hphase n m 0 (-(Real.pi / 2))
  have hsc : ∀ n m, ∫ ω, Real.sin (φ n ω) * Real.cos (φ m ω) ∂P = 0 :=
    fun n m ↦ by simpa [mul_comm] using hcs m n
  have hbnd_prod : ∀ {u v : Ω → ℝ}, AEMeasurable u P → AEMeasurable v P →
      (∀ ω, |u ω| ≤ 1) → (∀ ω, |v ω| ≤ 1) → Integrable (fun ω ↦ u ω * v ω) P :=
    fun hu hv hbu hbv ↦ Integrable.of_bound
      (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hbu ω) (hbv ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hint_trig : ∀ n m : Fin M,
      Integrable (fun ω ↦ Real.cos (φ n ω) * Real.cos (φ m ω)) P ∧
      Integrable (fun ω ↦ Real.cos (φ n ω) * Real.sin (φ m ω)) P ∧
      Integrable (fun ω ↦ Real.sin (φ n ω) * Real.cos (φ m ω)) P ∧
      Integrable (fun ω ↦ Real.sin (φ n ω) * Real.sin (φ m ω)) P := fun n m ↦
    ⟨hbnd_prod (Real.continuous_cos.measurable.comp_aemeasurable (hmeas n))
        (Real.continuous_cos.measurable.comp_aemeasurable (hmeas m))
        (fun _ ↦ Real.abs_cos_le_one _) (fun _ ↦ Real.abs_cos_le_one _),
     hbnd_prod (Real.continuous_cos.measurable.comp_aemeasurable (hmeas n))
        (Real.continuous_sin.measurable.comp_aemeasurable (hmeas m))
        (fun _ ↦ Real.abs_cos_le_one _) (fun _ ↦ Real.abs_sin_le_one _),
     hbnd_prod (Real.continuous_sin.measurable.comp_aemeasurable (hmeas n))
        (Real.continuous_cos.measurable.comp_aemeasurable (hmeas m))
        (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_cos_le_one _),
     hbnd_prod (Real.continuous_sin.measurable.comp_aemeasurable (hmeas n))
        (Real.continuous_sin.measurable.comp_aemeasurable (hmeas m))
        (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_sin_le_one _)⟩
  let q : Fin M → Fin M → Ω → ℝ := fun n m ω ↦
    A n * A m * (C n * starRingEnd ℂ (C m)).re * (Real.cos (φ n ω) * Real.cos (φ m ω)) -
    A n * A m * (C n * starRingEnd ℂ (S m)).re * (Real.cos (φ n ω) * Real.sin (φ m ω)) -
    A n * A m * (S n * starRingEnd ℂ (C m)).re * (Real.sin (φ n ω) * Real.cos (φ m ω)) +
    A n * A m * (S n * starRingEnd ℂ (S m)).re * (Real.sin (φ n ω) * Real.sin (φ m ω))
  have hexpand : ∀ ω, ‖∑ n : Fin M, z n ω‖ ^ 2 = ∑ n : Fin M, ∑ m : Fin M, q n m ω := fun ω ↦ by
    rw [show ‖∑ n : Fin M, z n ω‖ ^ 2 =
        ((∑ n : Fin M, z n ω) * starRingEnd ℂ (∑ m : Fin M, z m ω)).re by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re],
      map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hterm : z n ω * starRingEnd ℂ (z m ω) =
        ((A n * A m * (Real.cos (φ n ω) * Real.cos (φ m ω)) : ℝ) : ℂ) *
          (C n * starRingEnd ℂ (C m)) -
        ((A n * A m * (Real.cos (φ n ω) * Real.sin (φ m ω)) : ℝ) : ℂ) *
          (C n * starRingEnd ℂ (S m)) -
        ((A n * A m * (Real.sin (φ n ω) * Real.cos (φ m ω)) : ℝ) : ℂ) *
          (S n * starRingEnd ℂ (C m)) +
        ((A n * A m * (Real.sin (φ n ω) * Real.sin (φ m ω)) : ℝ) : ℂ) *
          (S n * starRingEnd ℂ (S m)) := by
      simp only [z, map_mul, map_sub, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [hterm]; simp only [q, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; ring
  have hint_q : ∀ n m, Integrable (q n m) P := fun n m ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hint_trig n m
    exact (((h1.const_mul _).sub (h2.const_mul _)).sub (h3.const_mul _)).add (h4.const_mul _)
  rw [ensembleTrajectoryStructure_apply]; simp_rw [hfactor]
  change (1 / T) * ∫ ω, ‖∑ n : Fin M, z n ω‖ ^ 2 ∂P = _; simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ (fun n _ ↦
    integrable_finsetSum Finset.univ (fun m _ ↦ hint_q n m)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun m _ ↦ hint_q n m)]
  have hinner : ∀ m, ∫ ω, q n m ω ∂P =
      if n = m then (A n) ^ 2 * ((1 / 2 : ℝ) * (‖C n‖ ^ 2 + ‖S n‖ ^ 2)) else 0 := fun m ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hint_trig n m
    have i1 := h1.const_mul (A n * A m * (C n * starRingEnd ℂ (C m)).re)
    have i2 := h2.const_mul (A n * A m * (C n * starRingEnd ℂ (S m)).re)
    have i3 := h3.const_mul (A n * A m * (S n * starRingEnd ℂ (C m)).re)
    have i4 := h4.const_mul (A n * A m * (S n * starRingEnd ℂ (S m)).re)
    have i12 : Integrable (fun ω ↦
        A n * A m * (C n * starRingEnd ℂ (C m)).re * (Real.cos (φ n ω) * Real.cos (φ m ω)) -
        A n * A m * (C n * starRingEnd ℂ (S m)).re * (Real.cos (φ n ω) * Real.sin (φ m ω))) P :=
      i1.sub i2
    have i123 : Integrable (fun ω ↦
        A n * A m * (C n * starRingEnd ℂ (C m)).re * (Real.cos (φ n ω) * Real.cos (φ m ω)) -
        A n * A m * (C n * starRingEnd ℂ (S m)).re * (Real.cos (φ n ω) * Real.sin (φ m ω)) -
        A n * A m * (S n * starRingEnd ℂ (C m)).re * (Real.sin (φ n ω) * Real.cos (φ m ω))) P :=
      i12.sub i3
    dsimp only [q]
    rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hcc n m, hcs n m, hsc n m, hss n m]
    split_ifs with hnm
    · subst hnm
      rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.ofReal_re]; ring
    · ring
  simp_rw [hinner]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    trajectoryModeFormFactor_apply]
  apply mul_left_cancel₀ hT.ne'
  calc T * (1 / T * (A n ^ 2 * (1 / 2 * (‖C n‖ ^ 2 + ‖S n‖ ^ 2))))
      = (T * (1 / T)) * (A n ^ 2 * (1 / 2 * (‖C n‖ ^ 2 + ‖S n‖ ^ 2))) := by ring
    _ = A n ^ 2 * (1 / 2 * (‖C n‖ ^ 2 + ‖S n‖ ^ 2)) := by
        rw [mul_one_div_cancel hT.ne', one_mul]
    _ = A n ^ 2 * (1 / 2 * (T * (1 / T)) * (‖C n‖ ^ 2 + ‖S n‖ ^ 2)) := by
        rw [mul_one_div_cancel hT.ne', mul_one]
    _ = T * (A n ^ 2 * (1 / (2 * T) * (‖C n‖ ^ 2 + ‖S n‖ ^ 2))) := by ring

end AppendixB

/-! ### 3. Position- and Frequency-Dependent Lyapunov Distribution -/

section LyapunovDistribution

/-- The $n$-step Jacobian cocycle $\mathbf{J}(T^{n-1} x) \cdots \mathbf{J}(x)$
(`\ref{eq:local_lyapunov}`). -/
def jacobianCocycle {X : Type*} (T : X → X) (J : X → Matrix (Fin 2) (Fin 2) ℝ) :
    ℕ → X → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | n + 1, x => J (T^[n] x) * jacobianCocycle T J n x

/-- Base step of `jacobianCocycle`. -/
@[simp, grind =]
theorem jacobianCocycle_zero {X : Type*} (T : X → X)
    (J : X → Matrix (Fin 2) (Fin 2) ℝ) (x : X) : jacobianCocycle T J 0 x = 1 := by rfl

/-- Recursive step of `jacobianCocycle`. -/
@[simp, grind =]
theorem jacobianCocycle_succ {X : Type*} (T : X → X)
    (J : X → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) (x : X) :
    jacobianCocycle T J (n + 1) x = J (T^[n] x) * jacobianCocycle T J n x := by rfl

/-- One-step evaluation of `jacobianCocycle`. -/
theorem jacobianCocycle_one {X : Type*} (T : X → X)
    (J : X → Matrix (Fin 2) (Fin 2) ℝ) (x : X) : jacobianCocycle T J 1 x = J x := by
  simp [jacobianCocycle_succ, jacobianCocycle_zero]

/-- Multiplicative cocycle law: $M_{m+n}(x) = M_m(T^n x) M_n(x)$. -/
theorem jacobianCocycle_add {X : Type*} (T : X → X)
    (J : X → Matrix (Fin 2) (Fin 2) ℝ) (m n : ℕ) (x : X) :
    jacobianCocycle T J (m + n) x =
      jacobianCocycle T J m (T^[n] x) * jacobianCocycle T J n x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, jacobianCocycle_succ, jacobianCocycle_succ, ih, Matrix.mul_assoc,
      Function.iterate_add_apply]

/-- Determinant product formula along an orbit. -/
theorem det_jacobianCocycle {X : Type*} (T : X → X)
    (J : X → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) (x : X) :
    (jacobianCocycle T J n x).det = ∏ k ∈ Finset.range n, (J (T^[k] x)).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [jacobianCocycle_succ, Matrix.det_mul, ih, Finset.prod_range_succ, mul_comm]

/-- Determinant multiplicativity for `jacobianCocycle`. -/
theorem det_jacobianCocycle_add {X : Type*} (T : X → X)
    (J : X → Matrix (Fin 2) (Fin 2) ℝ) (m n : ℕ) (x : X) :
    (jacobianCocycle T J (m + n) x).det =
      (jacobianCocycle T J m (T^[n] x)).det * (jacobianCocycle T J n x).det := by
  rw [jacobianCocycle_add, Matrix.det_mul]

/-- Area-preserving maps ($\det J \equiv 1$) have unimodular Jacobian cocycles. -/
theorem det_jacobianCocycle_eq_one_of_areaPreserving {X : Type*} {T : X → X}
    {J : X → Matrix (Fin 2) (Fin 2) ℝ} (harea : ∀ y, (J y).det = 1) (n : ℕ) (x : X) :
    (jacobianCocycle T J n x).det = 1 := by
  rw [det_jacobianCocycle]; exact Finset.prod_eq_one fun k _ ↦ harea _

/-- Submultiplicativity of the top singular value $\sigma_+$ of the Jacobian cocycle. -/
theorem singularValue_zero_jacobianCocycle_add_le {X : Type*} (T : X → X)
    (J : X → Matrix (Fin 2) (Fin 2) ℝ) (m n : ℕ) (x : X) :
    (jacobianCocycle T J (m + n) x).singularValue 0 ≤
      (jacobianCocycle T J m (T^[n] x)).singularValue 0 *
        (jacobianCocycle T J n x).singularValue 0 := by
  rw [jacobianCocycle_add, Matrix.singularValue_zero_eq_spectralNorm,
    Matrix.singularValue_zero_eq_spectralNorm, Matrix.singularValue_zero_eq_spectralNorm]
  exact Matrix.spectralNorm_mul_le _ _

/-- Finite-time local Lyapunov exponent (`\ref{eq:local_lyapunov}`) via `Matrix.singularValue`. -/
def finiteTimeLocalLyapunov {X : Type*} (T : X → X) (J : X → Matrix (Fin 2) (Fin 2) ℝ)
    (n : ℕ) (x : X) : ℝ :=
  (1 / (n : ℝ)) * Real.log ((jacobianCocycle T J n x).singularValue 0)

/-- Definitional unfolding of `finiteTimeLocalLyapunov`. -/
theorem finiteTimeLocalLyapunov_def {X : Type*} (T : X → X)
    (J : X → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    finiteTimeLocalLyapunov T J n = fun x ↦
      (1 / (n : ℝ)) * Real.log ((jacobianCocycle T J n x).singularValue 0) := by rfl

/-- Pointwise evaluation of `finiteTimeLocalLyapunov`. -/
@[simp, grind =]
theorem finiteTimeLocalLyapunov_apply {X : Type*} (T : X → X)
    (J : X → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) (x : X) :
    finiteTimeLocalLyapunov T J n x =
      (1 / (n : ℝ)) * Real.log ((jacobianCocycle T J n x).singularValue 0) := by rfl

/-- **Cocycle Log-Subadditivity**: $(m + n)\tilde\lambda_L^{(m+n)}(x) \le
m \tilde\lambda_L^{(m)}(T^n x) + n \tilde\lambda_L^{(n)}(x)$. -/
theorem finiteTimeLocalLyapunov_add_le {X : Type*} (T : X → X)
    (J : X → Matrix (Fin 2) (Fin 2) ℝ) (m n : ℕ) (x : X)
    (hpos : 0 < (jacobianCocycle T J (m + n) x).singularValue 0) :
    ((m : ℝ) + n) * finiteTimeLocalLyapunov T J (m + n) x ≤
      (m : ℝ) * finiteTimeLocalLyapunov T J m (T^[n] x) +
        (n : ℝ) * finiteTimeLocalLyapunov T J n x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmn_ne : ((m : ℝ) + n) ≠ 0 := by positivity
  have hsub := singularValue_zero_jacobianCocycle_add_le T J m n x
  have hpos_m : 0 < (jacobianCocycle T J m (T^[n] x)).singularValue 0 := by
    by_contra hle
    have h0 := le_antisymm (not_lt.mp hle) (Matrix.singularValue_nonneg _ 0)
    rw [h0, zero_mul] at hsub; linarith
  have hpos_n : 0 < (jacobianCocycle T J n x).singularValue 0 := by
    by_contra hle
    have h0 := le_antisymm (not_lt.mp hle) (Matrix.singularValue_nonneg _ 0)
    rw [h0, mul_zero] at hsub; linarith
  simp only [finiteTimeLocalLyapunov_apply, Nat.cast_add]
  have hL : ((m : ℝ) + n) * (1 / ((m : ℝ) + n) *
      Real.log ((jacobianCocycle T J (m + n) x).singularValue 0)) =
      Real.log ((jacobianCocycle T J (m + n) x).singularValue 0) := by field_simp
  have hRm : (m : ℝ) * (1 / (m : ℝ) *
      Real.log ((jacobianCocycle T J m (T^[n] x)).singularValue 0)) =
      Real.log ((jacobianCocycle T J m (T^[n] x)).singularValue 0) := by field_simp
  have hRn : (n : ℝ) * (1 / (n : ℝ) *
      Real.log ((jacobianCocycle T J n x).singularValue 0)) =
      Real.log ((jacobianCocycle T J n x).singularValue 0) := by field_simp
  rw [hL, hRm, hRn, ← Real.log_mul hpos_m.ne' hpos_n.ne']
  exact Real.log_le_log hpos hsub

/-- Cocycle log-subadditivity for invertible Jacobians. -/
theorem finiteTimeLocalLyapunov_add_le_of_det_ne_zero {X : Type*} (T : X → X)
    (J : X → Matrix (Fin 2) (Fin 2) ℝ) (hdet : ∀ y, (J y).det ≠ 0) (m n : ℕ) (x : X) :
    ((m : ℝ) + n) * finiteTimeLocalLyapunov T J (m + n) x ≤
      (m : ℝ) * finiteTimeLocalLyapunov T J m (T^[n] x) +
        (n : ℝ) * finiteTimeLocalLyapunov T J n x := by
  refine finiteTimeLocalLyapunov_add_le T J m n x ?_
  have hdet_mn : (jacobianCocycle T J (m + n) x).det ≠ 0 := by
    rw [det_jacobianCocycle]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hdet _
  have hne : jacobianCocycle T J (m + n) x ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.det_zero] at hdet_mn; exact hdet_mn rfl
  rw [Matrix.singularValue_zero_eq_spectralNorm]
  exact (Matrix.spectralNorm_nonneg _).lt_of_ne'
    (mt (Matrix.spectralNorm_eq_zero_iff _).mp hne)

/-- **Exact Hyperbolic Diagonal Evaluation**: for constant $\mathrm{diag}(\Lambda, \Lambda^{-1})$
with $\Lambda \ge 1$ and $n \ge 1$, $\tilde\lambda_L^{(n)}(x) = \ln \Lambda$. -/
theorem finiteTimeLocalLyapunov_const_diagonal_hyperbolic {X : Type*} (T : X → X)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) {n : ℕ} (hn : 1 ≤ n) (x : X) :
    finiteTimeLocalLyapunov T (fun _ ↦ Matrix.diagonal (![Λ, Λ⁻¹] : Fin 2 → ℝ)) n x =
      Real.log Λ := by
  have hcoc : ∀ k : ℕ, jacobianCocycle T (fun _ ↦ Matrix.diagonal (![Λ, Λ⁻¹] : Fin 2 → ℝ)) k x =
      Matrix.diagonal (![Λ ^ k, (Λ⁻¹) ^ k] : Fin 2 → ℝ) := by
    intro k; induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [jacobianCocycle_succ, ih, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> simp [pow_succ']
  have hΛ_pos : 0 < Λ := by linarith
  have hsv : (jacobianCocycle T (fun _ ↦ Matrix.diagonal (![Λ, Λ⁻¹] : Fin 2 → ℝ)) n x).singularValue
      0 = Λ ^ n := by
    rw [hcoc n, Matrix.singularValue_zero_eq_spectralNorm]
    exact spectralNorm_diagonal_fin2 (pow_nonneg (inv_nonneg.mpr hΛ_pos.le) n)
      (pow_le_pow_left₀ (inv_nonneg.mpr hΛ_pos.le) ((inv_le_one_of_one_le₀ hΛ).trans hΛ) n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [finiteTimeLocalLyapunov_apply, hsv, Real.log_pow]; field_simp

/-- Window-averaged position-dependent Lyapunov field (`\ref{eq:position_lyapunov}`). -/
def positionLyapunovField (A : Set (EuclideanSpace ℝ (Fin 2)))
    (lam_tilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ r' in A, lam_tilde r' * W r r'

/-- Definitional unfolding of `positionLyapunovField`. -/
theorem positionLyapunovField_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (lam_tilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    positionLyapunovField A lam_tilde W = fun r ↦ ∫ r' in A, lam_tilde r' * W r r' := by rfl

/-- Pointwise evaluation of `positionLyapunovField`. -/
@[simp, grind =]
theorem positionLyapunovField_apply (A : Set (EuclideanSpace ℝ (Fin 2)))
    (lam_tilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    positionLyapunovField A lam_tilde W r = ∫ r' in A, lam_tilde r' * W r r' := by rfl

/-- Constant-field preservation under a normalized window. -/
theorem positionLyapunovField_const {A : Set (EuclideanSpace ℝ (Fin 2))} (c : ℝ)
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hW_norm : ∫ r' in A, W r r' = 1) :
    positionLyapunovField A (fun _ ↦ c) W r = c := by
  rw [positionLyapunovField_apply, integral_const_mul, hW_norm, mul_one]

/-- Uniform amplitude bound for `positionLyapunovField` under a nonnegative normalized window. -/
theorem abs_positionLyapunovField_le {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A)
    {lam_tilde : EuclideanSpace ℝ (Fin 2) → ℝ}
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} {Λ_max : ℝ}
    (hW_nonneg : ∀ r' ∈ A, 0 ≤ W r r') (hW_int : IntegrableOn (W r) A)
    (hW_norm : ∫ r' in A, W r r' = 1)
    (hbound : ∀ r' ∈ A, |lam_tilde r'| ≤ Λ_max)
    (hint : IntegrableOn (fun r' ↦ lam_tilde r' * W r r') A) :
    |positionLyapunovField A lam_tilde W r| ≤ Λ_max := by
  rw [positionLyapunovField_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∫ r' in A, ‖lam_tilde r' * W r r'‖ ≤ ∫ r' in A, Λ_max * W r r' := by
    refine integral_mono_ae hint.norm (hW_int.const_mul Λ_max) ?_
    filter_upwards [ae_restrict_mem hA] with r' hr'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nonneg r' hr')]
    exact mul_le_mul_of_nonneg_right (hbound r' hr') (hW_nonneg r' hr')
  exact hle.trans_eq (by rw [integral_const_mul, hW_norm, mul_one])

/-- **Shrinking-Window Convergence** (`ACH_16.tex`, line 613): as $\delta \to 0^+$, normalized
nonnegative kernels on $B(\mathbf{r}, \delta) \cap A$ recover $\tilde\lambda_L(\mathbf{r})$ at
every point of continuity. -/
theorem tendsto_positionLyapunovField_shrinkingWindow {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) {lam_tilde : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousAt lam_tilde r)
    {W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW_nonneg : ∀ δ > 0, ∀ r' ∈ A, 0 ≤ W δ r')
    (hW_supp : ∀ δ > 0, ∀ r' ∈ A, r' ∉ Metric.ball r δ → W δ r' = 0)
    (hW_int : ∀ δ > 0, IntegrableOn (W δ) A)
    (hW_norm : ∀ δ > 0, ∫ r' in A, W δ r' = 1)
    (hlamW_int : ∀ δ > 0, IntegrableOn (fun r' ↦ lam_tilde r' * W δ r') A) :
    Tendsto (fun δ ↦ positionLyapunovField A lam_tilde (fun _ ↦ W δ) r) (𝓝[>] 0)
      (𝓝 (lam_tilde r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hdiff : positionLyapunovField A lam_tilde (fun _ ↦ W δ) r - lam_tilde r =
      ∫ r' in A, (lam_tilde r' - lam_tilde r) * W δ r' := by
    calc
      positionLyapunovField A lam_tilde (fun _ ↦ W δ) r - lam_tilde r
        = (∫ r' in A, lam_tilde r' * W δ r') - (∫ r' in A, lam_tilde r * W δ r') := by
            rw [positionLyapunovField_apply, integral_const_mul, hW_norm δ hδ_pos, mul_one]
      _ = ∫ r' in A, (lam_tilde r' * W δ r' - lam_tilde r * W δ r') :=
            (integral_sub (hlamW_int δ hδ_pos) ((hW_int δ hδ_pos).const_mul (lam_tilde r))).symm
      _ = ∫ r' in A, (lam_tilde r' - lam_tilde r) * W δ r' :=
            integral_congr_ae (Eventually.of_forall fun r' ↦ by dsimp only; ring)
  rw [Real.dist_eq, hdiff, ← Real.norm_eq_abs]
  have hint_sub : IntegrableOn (fun r' ↦ (lam_tilde r' - lam_tilde r) * W δ r') A := by
    have hfun : (fun r' ↦ (lam_tilde r' - lam_tilde r) * W δ r') =
        fun r' ↦ lam_tilde r' * W δ r' - lam_tilde r * W δ r' := funext fun _ ↦ by ring
    rw [hfun]; exact (hlamW_int δ hδ_pos).sub ((hW_int δ hδ_pos).const_mul _)
  have hbound : ∫ r' in A, ‖(lam_tilde r' - lam_tilde r) * W δ r'‖ ≤
      ∫ r' in A, (ε / 2) * W δ r' := by
    refine integral_mono_ae hint_sub.norm ((hW_int δ hδ_pos).const_mul (ε / 2)) ?_
    filter_upwards [ae_restrict_mem hA] with r' hr'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nonneg δ hδ_pos r' hr')]
    by_cases hmem : r' ∈ Metric.ball r δ
    · have hclose : |lam_tilde r' - lam_tilde r| ≤ ε / 2 :=
        (Real.dist_eq _ _ ▸ hball ((Metric.mem_ball.mp hmem).trans hδ.2)).le
      exact mul_le_mul_of_nonneg_right hclose (hW_nonneg δ hδ_pos r' hr')
    · rw [hW_supp δ hδ_pos r' hr' hmem, mul_zero, mul_zero]
  calc
    ‖∫ r' in A, (lam_tilde r' - lam_tilde r) * W δ r'‖
      ≤ ∫ r' in A, ‖(lam_tilde r' - lam_tilde r) * W δ r'‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r' in A, (ε / 2) * W δ r' := hbound
    _ = ε / 2 := by rw [integral_const_mul, hW_norm δ hδ_pos, mul_one]
    _ < ε := half_lt_self hε

/-- Frequency-space Lyapunov transform (`\ref{eq:frequency_lyapunov}`). -/
def frequencyLyapunovTransform (A : Set (EuclideanSpace ℝ (Fin 2)))
    (lam_pos : EuclideanSpace ℝ (Fin 2) → ℝ) (f : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ r in A, (lam_pos r : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f r * Complex.I)

/-- Definitional unfolding of `frequencyLyapunovTransform`. -/
theorem frequencyLyapunovTransform_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (lam_pos : EuclideanSpace ℝ (Fin 2) → ℝ) :
    frequencyLyapunovTransform A lam_pos = fun f ↦
      ∫ r in A, (lam_pos r : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f r * Complex.I) := by rfl

/-- Pointwise evaluation of `frequencyLyapunovTransform`. -/
@[simp, grind =]
theorem frequencyLyapunovTransform_apply (A : Set (EuclideanSpace ℝ (Fin 2)))
    (lam_pos : EuclideanSpace ℝ (Fin 2) → ℝ) (f : EuclideanSpace ℝ (Fin 2)) :
    frequencyLyapunovTransform A lam_pos f =
      ∫ r in A, (lam_pos r : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f r * Complex.I) := by rfl

/-- Area-times-supremum bound on `frequencyLyapunovTransform`. -/
theorem norm_frequencyLyapunovTransform_le {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) (hA_fin : volume A ≠ ⊤)
    {lam_pos : EuclideanSpace ℝ (Fin 2) → ℝ} {Λ_max : ℝ} (hΛ : 0 ≤ Λ_max)
    (hbound : ∀ r ∈ A, |lam_pos r| ≤ Λ_max) (f : EuclideanSpace ℝ (Fin 2)) :
    ‖frequencyLyapunovTransform A lam_pos f‖ ≤ volume.real A * Λ_max := by
  rw [frequencyLyapunovTransform_apply]
  by_cases hint : IntegrableOn
      (fun r ↦ (lam_pos r : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f r * Complex.I)) A
  · refine (norm_integral_le_integral_norm _).trans ?_
    calc
      ∫ r in A, ‖(lam_pos r : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f r * Complex.I)‖
        ≤ ∫ _ in A, Λ_max := by
          refine integral_mono_ae hint.norm (integrableOn_const hA_fin) ?_
          filter_upwards [ae_restrict_mem hA] with r hr
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_two_pi_inner_I, mul_one]
          exact hbound r hr
      _ = volume.real A * Λ_max := by rw [setIntegral_const, smul_eq_mul]
  · rw [integral_undef hint, norm_zero]; exact mul_nonneg ENNReal.toReal_nonneg hΛ

/-- Discrete trajectory quadrature approximation (`\ref{eq:discrete_frequency_lyapunov}`). -/
def discreteFrequencyLyapunov {M : ℕ} (lam_m w : Fin M → ℝ)
    (r_m : Fin M → EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ m : Fin M, (lam_m m * w m : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f (r_m m) * Complex.I)

/-- Definitional unfolding of `discreteFrequencyLyapunov`. -/
theorem discreteFrequencyLyapunov_def {M : ℕ} (lam_m w : Fin M → ℝ)
    (r_m : Fin M → EuclideanSpace ℝ (Fin 2)) :
    discreteFrequencyLyapunov lam_m w r_m = fun f ↦
      ∑ m : Fin M, (lam_m m * w m : ℂ) *
        Complex.exp (-2 * Real.pi * inner ℝ f (r_m m) * Complex.I) := by rfl

/-- Pointwise evaluation of `discreteFrequencyLyapunov`. -/
@[simp, grind =]
theorem discreteFrequencyLyapunov_apply {M : ℕ} (lam_m w : Fin M → ℝ)
    (r_m : Fin M → EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2)) :
    discreteFrequencyLyapunov lam_m w r_m f =
      ∑ m : Fin M, (lam_m m * w m : ℂ) *
        Complex.exp (-2 * Real.pi * inner ℝ f (r_m m) * Complex.I) := by rfl

/-- Uniform bound on `discreteFrequencyLyapunov` under convex weights (`0 ≤ w m`, `∑ w = 1`). -/
theorem norm_discreteFrequencyLyapunov_le {M : ℕ} {lam_m w : Fin M → ℝ}
    {r_m : Fin M → EuclideanSpace ℝ (Fin 2)} {Λ_max : ℝ}
    (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : ∑ m : Fin M, w m = 1)
    (hbound : ∀ m, |lam_m m| ≤ Λ_max) (f : EuclideanSpace ℝ (Fin 2)) :
    ‖discreteFrequencyLyapunov lam_m w r_m f‖ ≤ Λ_max := by
  rw [discreteFrequencyLyapunov_apply]
  calc
    ‖∑ m : Fin M, (lam_m m * w m : ℂ) *
        Complex.exp (-2 * Real.pi * inner ℝ f (r_m m) * Complex.I)‖
      ≤ ∑ m : Fin M, ‖(lam_m m * w m : ℂ) *
          Complex.exp (-2 * Real.pi * inner ℝ f (r_m m) * Complex.I)‖ := norm_sum_le _ _
    _ = ∑ m : Fin M, |lam_m m| * w m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hw_nonneg m), norm_cexp_neg_two_pi_inner_I, mul_one]
    _ ≤ ∑ m : Fin M, Λ_max * w m :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hbound m) (hw_nonneg m)
    _ = Λ_max := by rw [← Finset.mul_sum, hw_sum, mul_one]

/-- **Ergodic Quadrature Convergence** (`ACH_16.tex`, lines 638--639). -/
theorem ae_tendsto_discreteFrequencyLyapunov_uniform {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA_pos : 0 < volume.real A)
    {r : X → EuclideanSpace ℝ (Fin 2)} (hr : Measurable r)
    (hmap : μ.map r = (ENNReal.ofReal (volume.real A))⁻¹ • volume.restrict A)
    {lam_pos : EuclideanSpace ℝ (Fin 2) → ℝ} (hlam : IntegrableOn lam_pos A)
    (f : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun M : ℕ ↦
        discreteFrequencyLyapunov (fun m : Fin M ↦ lam_pos (r (T^[m.val] x₀)))
          (fun _ : Fin M ↦ (M : ℝ)⁻¹) (fun m : Fin M ↦ r (T^[m.val] x₀)) f) atTop
      (𝓝 (((volume.real A : ℂ)⁻¹) * frequencyLyapunovTransform A lam_pos f)) := by
  filter_upwards [ae_tendsto_trajectoryFourierAvg_uniform hErg hA_pos hr hmap hlam f] with x₀ hx₀
  have hfun : ∀ M : ℕ,
      discreteFrequencyLyapunov (fun m : Fin M ↦ lam_pos (r (T^[m.val] x₀)))
          (fun _ : Fin M ↦ (M : ℝ)⁻¹) (fun m : Fin M ↦ r (T^[m.val] x₀)) f =
        trajectoryFourierAvg lam_pos (fun n ↦ r (T^[n] x₀)) M f := fun M ↦ by
    rw [discreteFrequencyLyapunov_apply, trajectoryFourierAvg_apply, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun n ↦
        ((lam_pos (r (T^[n] x₀)) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * inner ℝ f (r (T^[n] x₀)) * Complex.I))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]; ring
  simpa only [hfun, frequencyLyapunovTransform_apply] using hx₀

end LyapunovDistribution

/-! ### 4. Appendix H: Theoretical Justification of Lyapunov Normalization -/

section AppendixH

/-- Phase-space volume evolution (`ACH_16.tex`, line 2252):
$V(t) = V_0 \exp(\int_0^t \lambda_{\mathrm{orb}}(s)\,ds)$. -/
def chaoticVolumeEvolution (V₀ : ℝ) (lam_orb : ℝ → ℝ) (t : ℝ) : ℝ :=
  V₀ * Real.exp (∫ s in (0 : ℝ)..t, lam_orb s)

/-- Definitional unfolding of `chaoticVolumeEvolution`. -/
theorem chaoticVolumeEvolution_def (V₀ : ℝ) (lam_orb : ℝ → ℝ) :
    chaoticVolumeEvolution V₀ lam_orb = fun t ↦
      V₀ * Real.exp (∫ s in (0 : ℝ)..t, lam_orb s) := by rfl

/-- Pointwise evaluation of `chaoticVolumeEvolution`. -/
@[simp, grind =]
theorem chaoticVolumeEvolution_apply (V₀ : ℝ) (lam_orb : ℝ → ℝ) (t : ℝ) :
    chaoticVolumeEvolution V₀ lam_orb t = V₀ * Real.exp (∫ s in (0 : ℝ)..t, lam_orb s) := by rfl

/-- Initial condition $V(0) = V_0$. -/
theorem chaoticVolumeEvolution_zero (V₀ : ℝ) (lam_orb : ℝ → ℝ) :
    chaoticVolumeEvolution V₀ lam_orb 0 = V₀ := by simp [chaoticVolumeEvolution_apply]

/-- Positivity of `chaoticVolumeEvolution` for $V_0 > 0$. -/
theorem chaoticVolumeEvolution_pos {V₀ : ℝ} (hV₀ : 0 < V₀) (lam_orb : ℝ → ℝ) (t : ℝ) :
    0 < chaoticVolumeEvolution V₀ lam_orb t := by
  rw [chaoticVolumeEvolution_apply]; exact mul_pos hV₀ (Real.exp_pos _)

/-- **Volume-Evolution ODE**: $V'(t) = \lambda_{\mathrm{orb}}(t) V(t)$. -/
theorem hasDerivAt_chaoticVolumeEvolution (V₀ : ℝ) {lam_orb : ℝ → ℝ}
    (hcont : Continuous lam_orb) (t : ℝ) :
    HasDerivAt (chaoticVolumeEvolution V₀ lam_orb)
      (lam_orb t * chaoticVolumeEvolution V₀ lam_orb t) t := by
  have hint : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, lam_orb s) (lam_orb t) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt).hasDerivAt
  have hmul : HasDerivAt (fun τ ↦ V₀ * Real.exp (∫ s in (0 : ℝ)..τ, lam_orb s))
      (V₀ * (Real.exp (∫ s in (0 : ℝ)..t, lam_orb s) * lam_orb t)) t :=
    (hint.exp).const_mul V₀
  rw [chaoticVolumeEvolution_apply, chaoticVolumeEvolution_def]
  convert hmul using 1; ring

/-- Measure-theoretic frequency weight $w(\mathbf{f}) = \int_\Omega \lambda_L(\mathbf{f}, x)\,d\mu$
(`ACH_16.tex`, line 2300). -/
def invariantMeasureFreqWeight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lam_local : EuclideanSpace ℝ (Fin 2) → Ω → ℝ) (f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x, lam_local f x ∂μ

/-- Definitional unfolding of `invariantMeasureFreqWeight`. -/
theorem invariantMeasureFreqWeight_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lam_local : EuclideanSpace ℝ (Fin 2) → Ω → ℝ) :
    invariantMeasureFreqWeight μ lam_local = fun f ↦ ∫ x, lam_local f x ∂μ := by rfl

/-- Pointwise evaluation of `invariantMeasureFreqWeight`. -/
@[simp, grind =]
theorem invariantMeasureFreqWeight_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lam_local : EuclideanSpace ℝ (Fin 2) → Ω → ℝ) (f : EuclideanSpace ℝ (Fin 2)) :
    invariantMeasureFreqWeight μ lam_local f = ∫ x, lam_local f x ∂μ := by rfl

/-- Supremum-normalized Lyapunov frequency weight (`ACH_16.tex`, line 2287). -/
def normalizedLyapunovWeight (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |w f| / (⨆ g : EuclideanSpace ℝ (Fin 2), |w g|)

/-- Definitional unfolding of `normalizedLyapunovWeight`. -/
theorem normalizedLyapunovWeight_def (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    normalizedLyapunovWeight w =
      fun f ↦ |w f| / (⨆ g : EuclideanSpace ℝ (Fin 2), |w g|) := by rfl

/-- Pointwise evaluation of `normalizedLyapunovWeight`. -/
@[simp, grind =]
theorem normalizedLyapunovWeight_apply (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 2)) :
    normalizedLyapunovWeight w f = |w f| / (⨆ g : EuclideanSpace ℝ (Fin 2), |w g|) := by rfl

/-- Unit-interval bounds (`ACH_16.tex`, line 2287). -/
theorem normalizedLyapunovWeight_mem_Icc {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hbdd : BddAbove (Set.range fun g ↦ |w g|))
    (hpos : 0 < ⨆ g : EuclideanSpace ℝ (Fin 2), |w g|) (f : EuclideanSpace ℝ (Fin 2)) :
    normalizedLyapunovWeight w f ∈ Set.Icc (0 : ℝ) 1 := by
  rw [normalizedLyapunovWeight_apply]
  exact ⟨div_nonneg (abs_nonneg _) hpos.le, (div_le_one hpos).mpr (le_ciSup hbdd f)⟩

/-- Unit weight at maximum instability (`ACH_16.tex`, lines 2286 and 2313). -/
theorem normalizedLyapunovWeight_eq_one_of_eq_iSup {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f_max : EuclideanSpace ℝ (Fin 2)}
    (hmax : |w f_max| = ⨆ g : EuclideanSpace ℝ (Fin 2), |w g|) (hpos : 0 < |w f_max|) :
    normalizedLyapunovWeight w f_max = 1 := by
  rw [normalizedLyapunovWeight_apply, ← hmax, div_self hpos.ne']

/-- Non-strict order preservation across frequencies (`ACH_16.tex`, lines 2288 and 2314). -/
theorem normalizedLyapunovWeight_le_iff {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpos : 0 < ⨆ g : EuclideanSpace ℝ (Fin 2), |w g|) (f₁ f₂ : EuclideanSpace ℝ (Fin 2)) :
    |w f₁| ≤ |w f₂| ↔ normalizedLyapunovWeight w f₁ ≤ normalizedLyapunovWeight w f₂ := by
  simp only [normalizedLyapunovWeight_apply]; exact (div_le_div_iff_of_pos_right hpos).symm

/-- Strict order preservation across frequencies (`ACH_16.tex`, lines 2288 and 2314). -/
theorem normalizedLyapunovWeight_lt_iff {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpos : 0 < ⨆ g : EuclideanSpace ℝ (Fin 2), |w g|) (f₁ f₂ : EuclideanSpace ℝ (Fin 2)) :
    |w f₁| < |w f₂| ↔ normalizedLyapunovWeight w f₁ < normalizedLyapunovWeight w f₂ := by
  simp only [normalizedLyapunovWeight_apply]; exact (div_lt_div_iff_of_pos_right hpos).symm

/-- Positive-scale invariance (`ACH_16.tex`, line 2277, Requirement 2). -/
theorem normalizedLyapunovWeight_const_mul (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    {c : ℝ} (hc : 0 < c) (f : EuclideanSpace ℝ (Fin 2)) :
    normalizedLyapunovWeight (fun g ↦ c * w g) f = normalizedLyapunovWeight w f := by
  simp only [normalizedLyapunovWeight_apply, abs_mul, abs_of_pos hc,
    ← Real.mul_iSup_of_nonneg hc.le]
  exact mul_div_mul_left _ _ hc.ne'

/-- Ergodic time-average convergence to `invariantMeasureFreqWeight` (`ACH_16.tex`, line 2308). -/
theorem ae_tendsto_invariantMeasureFreqWeight {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hErg : Ergodic T μ)
    {lam_local : EuclideanSpace ℝ (Fin 2) → Ω → ℝ} (f : EuclideanSpace ℝ (Fin 2))
    (hint : Integrable (lam_local f) μ) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, lam_local f (T^[n] x₀))
      atTop (𝓝 (invariantMeasureFreqWeight μ lam_local f)) := by
  filter_upwards [hErg.ae_tendsto_birkhoffAverage_integral hint] with x₀ hx₀
  simpa only [birkhoffAverage, birkhoffSum, smul_eq_mul, invariantMeasureFreqWeight_apply] using hx₀

/-- **Appendix H Main Theorem (Invariant-Measure Justification of Maximum-Lyapunov Normalization)**
(`ACH_16.tex`, lines 2283--2319): ergodic convergence, $[0, 1]$ bounds, unit weight at peak
instability, order preservation, and positive-scale invariance. -/
theorem lyapunovNormalization_invariantMeasure_justification {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hErg : Ergodic T μ)
    {lam_local : EuclideanSpace ℝ (Fin 2) → Ω → ℝ}
    (hint : ∀ f, Integrable (lam_local f) μ)
    (hbdd : BddAbove (Set.range fun g ↦ |invariantMeasureFreqWeight μ lam_local g|))
    {f_max : EuclideanSpace ℝ (Fin 2)}
    (hmax : |invariantMeasureFreqWeight μ lam_local f_max| =
      ⨆ g : EuclideanSpace ℝ (Fin 2), |invariantMeasureFreqWeight μ lam_local g|)
    (hpos : 0 < |invariantMeasureFreqWeight μ lam_local f_max|) :
    (∀ f, ∀ᵐ x₀ ∂μ, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, lam_local f (T^[n] x₀))
        atTop (𝓝 (invariantMeasureFreqWeight μ lam_local f))) ∧
    (∀ f, normalizedLyapunovWeight (invariantMeasureFreqWeight μ lam_local) f ∈ Set.Icc 0 1) ∧
    normalizedLyapunovWeight (invariantMeasureFreqWeight μ lam_local) f_max = 1 ∧
    (∀ f₁ f₂,
      (|invariantMeasureFreqWeight μ lam_local f₁| ≤ |invariantMeasureFreqWeight μ lam_local f₂| ↔
        normalizedLyapunovWeight (invariantMeasureFreqWeight μ lam_local) f₁ ≤
          normalizedLyapunovWeight (invariantMeasureFreqWeight μ lam_local) f₂) ∧
      (|invariantMeasureFreqWeight μ lam_local f₁| < |invariantMeasureFreqWeight μ lam_local f₂| ↔
        normalizedLyapunovWeight (invariantMeasureFreqWeight μ lam_local) f₁ <
          normalizedLyapunovWeight (invariantMeasureFreqWeight μ lam_local) f₂)) ∧
    (∀ c > 0, ∀ f,
      normalizedLyapunovWeight (fun g ↦ c * invariantMeasureFreqWeight μ lam_local g) f =
        normalizedLyapunovWeight (invariantMeasureFreqWeight μ lam_local) f) := by
  have hsup_pos : 0 < ⨆ g : EuclideanSpace ℝ (Fin 2), |invariantMeasureFreqWeight μ lam_local g| :=
    hmax ▸ hpos
  refine ⟨fun f ↦ ae_tendsto_invariantMeasureFreqWeight hErg f (hint f),
    fun f ↦ normalizedLyapunovWeight_mem_Icc hbdd hsup_pos f,
    normalizedLyapunovWeight_eq_one_of_eq_iSup hmax hpos,
    fun f₁ f₂ ↦ ⟨normalizedLyapunovWeight_le_iff hsup_pos f₁ f₂,
      normalizedLyapunovWeight_lt_iff hsup_pos f₁ f₂⟩,
    fun c hc f ↦ normalizedLyapunovWeight_const_mul _ hc f⟩

/-- **Concrete Intended-Domain Non-Vacuity Witness (Appendix H on Full Logistic Map)**. -/
theorem lyapunovNormalization_logistic_witness :
    let lam_local : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun f x ↦ Real.exp (-(‖f‖ ^ 2)) * (1 + Real.sin (Real.pi * x) ^ 2)
    (∀ f, ∀ᵐ x₀ ∂Dynamics.arcsineMeasure,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
          lam_local f (Dynamics.fullLogisticMap^[n] x₀)) atTop
        (𝓝 (invariantMeasureFreqWeight Dynamics.arcsineMeasure lam_local f))) ∧
    (∀ f, normalizedLyapunovWeight
        (invariantMeasureFreqWeight Dynamics.arcsineMeasure lam_local) f =
      Real.exp (-(‖f‖ ^ 2))) ∧
    normalizedLyapunovWeight
      (invariantMeasureFreqWeight Dynamics.arcsineMeasure lam_local) 0 = 1 := by
  intro lam_local
  let c : ℝ := ∫ x, (1 + Real.sin (Real.pi * x) ^ 2) ∂Dynamics.arcsineMeasure
  have hbase_int : Integrable (fun x : ℝ ↦ 1 + Real.sin (Real.pi * x) ^ 2)
      Dynamics.arcsineMeasure := Integrable.of_bound
    ((continuous_const.add ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).pow 2)).aestronglyMeasurable) 2
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [sq_nonneg (Real.sin (Real.pi * x))])]
      linarith [Real.sin_sq_le_one (Real.pi * x)])
  have hc_pos : 0 < c := by
    have h1 : (1 : ℝ) ≤ c := by
      simpa [probReal_univ] using integral_mono (integrable_const 1) hbase_int fun x ↦
        by linarith [sq_nonneg (Real.sin (Real.pi * x))]
    linarith
  have hw_abs : ∀ f, |invariantMeasureFreqWeight Dynamics.arcsineMeasure lam_local f| =
      Real.exp (-(‖f‖ ^ 2)) * c := fun f ↦ by
    rw [invariantMeasureFreqWeight_apply, integral_const_mul,
      abs_of_pos (mul_pos (Real.exp_pos _) hc_pos)]
  have hbdd : BddAbove (Set.range fun g ↦
      |invariantMeasureFreqWeight Dynamics.arcsineMeasure lam_local g|) := by
    refine ⟨c, ?_⟩; rintro _ ⟨g, rfl⟩; dsimp only; rw [hw_abs g]
    nlinarith [Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖g‖] : -(‖g‖ ^ 2) ≤ 0)]
  have hsup : ⨆ g : Plane2D,
      |invariantMeasureFreqWeight Dynamics.arcsineMeasure lam_local g| = c := by
    refine le_antisymm (ciSup_le fun g ↦ ?_) ?_
    · rw [hw_abs g]
      nlinarith [Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖g‖] : -(‖g‖ ^ 2) ≤ 0)]
    · have h0 := le_ciSup hbdd (0 : Plane2D); rw [hw_abs 0] at h0; simpa using h0
  have hmax : |invariantMeasureFreqWeight Dynamics.arcsineMeasure lam_local 0| =
      ⨆ g : Plane2D, |invariantMeasureFreqWeight Dynamics.arcsineMeasure lam_local g| := by
    rw [hw_abs 0, hsup]; simp
  have hpos0 : 0 < |invariantMeasureFreqWeight Dynamics.arcsineMeasure lam_local 0| := by
    rw [hw_abs 0]; simpa using hc_pos
  have hmain := lyapunovNormalization_invariantMeasure_justification
    Dynamics.ergodic_fullLogisticMap_arcsineMeasure (fun f ↦ hbase_int.const_mul _) hbdd hmax hpos0
  refine ⟨hmain.1, fun f ↦ ?_, hmain.2.2.1⟩
  rw [normalizedLyapunovWeight_apply, hw_abs f, hsup, mul_div_cancel_right₀ _ hc_pos.ne']

/-- **Appendix H.6 Limitation 1 ($L^1$ and $L^2$ Divergence)** (`ACH_16.tex`, lines 2332--2338). -/
theorem alternativeNormalization_L1_L2_diverge_on_const {c : ℝ} (hc : c ≠ 0) :
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ c
    BddAbove (Set.range fun g ↦ |w g|) ∧
      (∀ f, normalizedLyapunovWeight w f = 1) ∧
      ¬ Integrable (fun f : EuclideanSpace ℝ (Fin 2) ↦ |w f|) ∧
      ¬ Integrable (fun f : EuclideanSpace ℝ (Fin 2) ↦ |w f| ^ 2) := by
  intro w
  have habs_pos : 0 < |c| := abs_pos.mpr hc
  have hbdd : BddAbove (Set.range fun g ↦ |w g|) := ⟨|c|, by rintro _ ⟨g, rfl⟩; exact le_rfl⟩
  have hsup : ⨆ g : Plane2D, |w g| = |c| := by simp [w]
  have huniv : volume (Set.univ : Set Plane2D) = ⊤ := measure_univ_of_isAddLeftInvariant volume
  refine ⟨hbdd, fun f ↦ ?_, ?_, ?_⟩
  · rw [normalizedLyapunovWeight_apply, hsup]; exact div_self habs_pos.ne'
  · intro hint
    rcases (integrable_const_iff (μ := (volume : Measure Plane2D)) (c := |c|)).mp hint
      with h0 | hfin
    · exact habs_pos.ne' h0
    · exact hfin.measure_univ_lt_top.ne huniv
  · intro hint
    rcases (integrable_const_iff (μ := (volume : Measure Plane2D)) (c := |c| ^ 2)).mp hint
      with h0 | hfin
    · exact pow_ne_zero 2 habs_pos.ne' h0
    · exact hfin.measure_univ_lt_top.ne huniv

/-- **Appendix H.6 Limitation 2 (Mean Normalization Exceeds Unity)**
(`ACH_16.tex`, lines 2340--2342). -/
theorem alternativeNormalization_mean_exceeds_one_witness :
    let u : ℝ → ℝ := fun t ↦ 2 * t
    (∫ t in Set.Icc (0 : ℝ) 1, |u t| = 1) ∧
      |u 1| / (∫ t in Set.Icc (0 : ℝ) 1, |u t|) = 2 ∧
      1 < |u 1| / (∫ t in Set.Icc (0 : ℝ) 1, |u t|) := by
  intro u
  have hint : ∫ t in Set.Icc (0 : ℝ) 1, |u t| = 1 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hcongr : ∫ t in (0 : ℝ)..1, |u t| = ∫ t in (0 : ℝ)..1, 2 * t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact abs_of_nonneg (by linarith [ht.1])
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]; norm_num
  have hu1 : |u 1| = 2 := by norm_num [u]
  refine ⟨hint, ?_, ?_⟩ <;> rw [hint, hu1] <;> norm_num

end AppendixH

end Papers.arxiv_2506_16847
