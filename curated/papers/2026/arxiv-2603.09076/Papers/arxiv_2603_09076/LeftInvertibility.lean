module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Yi, Leyan Fang, Romeo Ortega, "On the
   solvability of parameter estimation-based observers for nonlinear systems",
   arXiv:2603.09076 (v2), https://arxiv.org/abs/2603.09076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2603_09076.Defs
public import Papers.arxiv_2603_09076.PDESolvability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Bases
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Left Invertibility of Time-Varying PEBO Transformations (Section 3.2, Proposition 2)

Formalization of Section 3.2 (Condition 1, Eq. (12), and Proposition 2) of `arXiv:2603.09076` (v2)
under standard Lean axioms, including a complete self-contained proof of the Bernard–Andrieu /
Coron generic injectivity theorem for complex-eigenvalue KKL and PEBO transformations.

## Main declarations

- `eq_zero_of_forall_integral_exp_mul_eq_zero`: uniqueness of finite-horizon Laplace transforms for
  continuous real signals on `[0, t]` (`0 < t`), proved via Weierstrass polynomial approximation on
  `[1, exp t]`.
- `volume_bad_param_set_eq_zero_on`, `volume_bad_param_set_eq_zero`: zero-Lebesgue-measure
  theorems for simultaneous complex zeros of a holomorphic-in-`λ`, `C¹`-in-parameter family on an
  open parameter domain `Ω` when `finrank ℝ P < 2 * m` (via Taylor-order stratification, the
  implicit function theorem, Lindelöf covering, and low-dimensional Sard).
- `IsDiffeoOutput`: Condition 1 (`H(·, t)` is a `C¹` diffeomorphism for all `t ≥ 0`), satisfied by
  `expDecayOutput`.
- `openLeftHalfPlane`: open left half-plane `ℂ_{<0}^m = {λ : Fin m → ℂ | ∀ j, (λ j).re < 0}`.
- `complexKKLTransform`, `complexPeboTransform`, `complexPeboBeta`: complex block-diagonal KKL and
  PEBO mappings of Eq. (12), together with `complexToRealEquiv`, `realKKLTransform`,
  `realPeboTransform`, and `realPeboBeta` in canonical real Euclidean coordinates.
- `blockDiagA`, `blockDiagB`, `complexKKLTransform_ofReal_eq`, `complexPeboTransform_ofReal_eq`:
  coordinatewise identification with `kklTransform` and `peboTransform` for real diagonal `Λ`.
- `complexPeboTransform_contDiff`, `complexPeboTransform_solvesPeboPDE`,
  `realPeboTransform_contDiff`, `realPeboTransform_solvesPeboPDE`: joint `C^(k+1)` regularity on
  `U × J` and PEBO PDE solvability on `𝒳 × [0, ∞)` for a local flow `IsFlowOn f X 𝒳 J` and
  arbitrary `k : ℕ`.
- `backwardDistinguishable_altOutput`: Condition 1 preserves backward distinguishability.
- `prop2_peboTransform_injective`, `prop2_kklTransform_injective`,
  `prop2_realPeboTransform_injective`: Proposition 2, injectivity of `φ(·, t)` and `T(·, t)` on `𝒳`
  for all `t ≥ tStar` and almost every `λ ∈ ℂ_{<0}^{n+1}` under a local flow `IsFlowOn f X 𝒳 J`.

## Source correspondence

Corresponds to Section 3.2 (`cond:1`, `prop:2`, Eq. (12)) of `arXiv:2603.09076` (v2).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_09076

open MeasureTheory NormedSpace Polynomial Set Filter Topology
open scoped Interval

/-! ### Part 1: Parametric Integral Regularity and Holomorphic Differentiation -/

section ParametricCalculus

/-- Joint `C^n` regularity on `J ×ˢ V` of a variable-upper-limit parametric integral
`(u, p) ↦ ∫ s in 0..u, G p s` for any `n : ℕ∞`, when `V` and `J` are open, `J` is convex, and
`0 ∈ J`. -/
theorem contDiffOn_parametric_primitive_of_contDiffOn {P Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : P → ℝ → Z} {V : Set P} {J : Set ℝ} {n : ℕ∞}
    (hV : IsOpen V) (hJ : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hG : ContDiffOn ℝ n (fun q : P × ℝ ↦ G q.1 q.2) (V ×ˢ J)) :
    ContDiffOn ℝ n (fun q : ℝ × P ↦ ∫ s in (0 : ℝ)..q.1, G q.2 s) (J ×ˢ V) := by
  rw [show (fun q : ℝ × P ↦ ∫ s in (0 : ℝ)..q.1, G q.2 s) =
      fun q : ℝ × P ↦ q.1 • ∫ τ in (0 : ℝ)..(1 : ℝ), G q.2 (q.1 * τ) from funext fun q ↦ by
    rw [intervalIntegral.smul_integral_comp_mul_left (fun s ↦ G q.2 s)]; simp]
  refine contDiff_fst.contDiffOn.smul (ContDiffOn.parametric_intervalIntegral (hJ.prod hV)
    (hG.comp (contDiff_fst.snd.prodMk (contDiff_fst.fst.mul contDiff_snd)).contDiffOn ?_))
  rintro ⟨⟨t, p⟩, u⟩ ⟨⟨ht, hp⟩, hu⟩
  rw [Set.uIcc_of_le zero_le_one] at hu
  refine ⟨hp, ?_⟩
  simpa [smul_eq_mul, mul_comm] using
    hJ_conv h0 ht (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)

/-- Joint `C^n` regularity of a variable-upper-limit parametric integral
`(u, p) ↦ ∫ s in 0..u, G p s` for any `n : ℕ∞`, obtained via the scaling substitution
`s = u * τ` and `ContDiff.parametric_intervalIntegral`. -/
theorem contDiff_parametric_primitive_of_contDiff {P Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : P → ℝ → Z} {n : ℕ∞}
    (hG : ContDiff ℝ n (fun q : P × ℝ ↦ G q.1 q.2)) :
    ContDiff ℝ n (fun q : ℝ × P ↦ ∫ s in (0 : ℝ)..q.1, G q.2 s) := by
  rw [← contDiffOn_univ, ← univ_prod_univ]
  exact contDiffOn_parametric_primitive_of_contDiffOn isOpen_univ isOpen_univ convex_univ
    (mem_univ 0) (by simpa only [univ_prod_univ] using hG.contDiffOn)

/-- Joint `C^n` regularity on `U ×ˢ J` of `(x, t) ↦ ∫ s in 0..t, G x t s` for any `n : ℕ∞`,
when `U` and `J` are open, `J` is convex, and `0 ∈ J`. -/
theorem contDiffOn_selfLimit_parametric_integral_of_contDiffOn {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : E → ℝ → ℝ → Z} {U : Set E} {J : Set ℝ} {n : ℕ∞}
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hG : ContDiffOn ℝ n (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J)) :
    ContDiffOn ℝ n (fun p : E × ℝ ↦ ∫ s in (0 : ℝ)..p.2, G p.1 p.2 s) (U ×ˢ J) :=
  (contDiffOn_parametric_primitive_of_contDiffOn (hU.prod hJ) hJ hJ_conv h0
    (G := fun p : E × ℝ ↦ fun s ↦ G p.1 p.2 s) hG).comp
    (contDiff_snd.prodMk contDiff_id).contDiffOn (fun _ hp ↦ ⟨hp.2, hp⟩)

/-- Joint `C^n` regularity of `(x, t) ↦ ∫ s in 0..t, G x t s` for any `n : ℕ∞`. -/
theorem contDiff_selfLimit_parametric_integral_of_contDiff {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : E → ℝ → ℝ → Z} {n : ℕ∞}
    (hG : ContDiff ℝ n (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) :
    ContDiff ℝ n (fun p : E × ℝ ↦ ∫ s in (0 : ℝ)..p.2, G p.1 p.2 s) :=
  (contDiff_parametric_primitive_of_contDiff (G := fun p : E × ℝ ↦ fun s ↦ G p.1 p.2 s) hG).comp
    (contDiff_snd.prodMk contDiff_id)

/-- Time derivative of `τ ↦ ∫ s in 0..τ, G x τ s` at `(x, t) ∈ U ×ˢ J` via the chain rule on
the localized `C¹` parametric primitive. -/
theorem deriv_time_selfLimit_integral_on {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {G : E → ℝ → ℝ → Z} {U : Set E} {J : Set ℝ}
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hG : ContDiffOn ℝ 1 (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J))
    {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) :
    deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, G x τ s) t =
      G x t t +
        ∫ s in (0 : ℝ)..t, fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (0, (1 : ℝ)) := by
  let F : ℝ × (E × ℝ) → Z := fun q ↦ ∫ s in (0 : ℝ)..q.1, G q.2.1 q.2.2 s
  have hF_diff : DifferentiableAt ℝ F (t, (x, t)) :=
    ((contDiffOn_parametric_primitive_of_contDiffOn (hU.prod hJ) hJ hJ_conv h0
      (G := fun p : E × ℝ ↦ fun s ↦ G p.1 p.2 s) hG).differentiableOn
      one_ne_zero).differentiableAt ((hJ.prod (hU.prod hJ)).mem_nhds ⟨ht, hx, ht⟩)
  have hcomp : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, G x τ s)
      (fderiv ℝ F (t, (x, t)) ((1 : ℝ), (0, (1 : ℝ)))) t :=
    HasFDerivAt.comp_hasDerivAt (l := F) (f := fun τ ↦ (τ, (x, τ))) t hF_diff.hasFDerivAt
      ((hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))
  rw [hcomp.deriv, show ((1 : ℝ), ((0 : E), (1 : ℝ))) = ((1 : ℝ), ((0 : E), (0 : ℝ))) +
    ((0 : ℝ), ((0 : E), (1 : ℝ))) by simp, map_add]
  congr 1
  · have hslice_cont : ContinuousOn (fun s ↦ G x t s) J :=
      hG.continuousOn.comp ((continuous_const (y := (x, t))).prodMk continuous_id).continuousOn
        fun _ hs ↦ ⟨⟨hx, ht⟩, hs⟩
    have hftc : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, G x t s) (G x t t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hslice_cont.mono (hJ_conv.ordConnected.uIcc_subset h0 ht)).intervalIntegrable)
        (hslice_cont.stronglyMeasurableAtFilter hJ t ht) (hslice_cont.continuousAt (hJ.mem_nhds ht))
    exact (HasFDerivAt.comp_hasDerivAt (l := F) (f := fun u : ℝ ↦ (u, (x, t))) t
      hF_diff.hasFDerivAt ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x, t)))).unique hftc
  · have hparam : HasFDerivAt (fun p : E × ℝ ↦ ∫ s in (0 : ℝ)..t, G p.1 p.2 s)
        (∫ s in (0 : ℝ)..t, fderiv ℝ (fun p : E × ℝ ↦ G p.1 p.2 s) (x, t)) (x, t) :=
      intervalIntegral.hasFDerivAt_integral_of_contDiffOn ((hU.prod hJ).mem_nhds ⟨hx, ht⟩)
        (hG.mono (prod_mono_right (hJ_conv.ordConnected.uIcc_subset h0 ht)))
    have hclm_eq : (fderiv ℝ F (t, (x, t))).comp (ContinuousLinearMap.inr ℝ ℝ (E × ℝ)) =
        ∫ s in (0 : ℝ)..t, fderiv ℝ (fun p : E × ℝ ↦ G p.1 p.2 s) (x, t) :=
      (HasFDerivAt.comp (g := F) (f := fun p : E × ℝ ↦ (t, p)) (x, t) hF_diff.hasFDerivAt
        ((hasFDerivAt_const t (x, t)).prodMk (hasFDerivAt_id (x, t)))).unique hparam
    have hint_slice : IntervalIntegrable
        (fun s ↦ fderiv ℝ (fun p : E × ℝ ↦ G p.1 p.2 s) (x, t)) volume 0 t := by
      have hcont_fd : ContinuousOn
          (fun s ↦ (fderiv ℝ (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((x, t), s)).comp
            (ContinuousLinearMap.inl ℝ (E × ℝ) ℝ)) J :=
        ((ContinuousLinearMap.compL ℝ (E × ℝ) ((E × ℝ) × ℝ) Z).flip
          (ContinuousLinearMap.inl ℝ (E × ℝ) ℝ)).continuous.comp_continuousOn
          ((hG.continuousOn_fderiv_of_isOpen ((hU.prod hJ).prod hJ) le_rfl).comp
            ((continuous_const (y := (x, t))).prodMk continuous_id).continuousOn
            fun _ hs ↦ ⟨⟨hx, ht⟩, hs⟩)
      refine ((hcont_fd.congr fun s hs ↦ ?_).mono
        (hJ_conv.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
      have hG_at : DifferentiableAt ℝ (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((x, t), s) :=
        (hG.contDiffAt (((hU.prod hJ).prod hJ).mem_nhds ⟨⟨hx, ht⟩, hs⟩)).differentiableAt
          one_ne_zero
      exact (HasFDerivAt.comp (g := fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)
        (f := fun p : E × ℝ ↦ (p, s)) (x, t) hG_at.hasFDerivAt
        ((hasFDerivAt_id (x, t)).prodMk (hasFDerivAt_const s (x, t)))).fderiv
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
      (congrArg (fun L : E × ℝ →L[ℝ] Z ↦ L ((0 : E), (1 : ℝ))) hclm_eq).trans
        (ContinuousLinearMap.intervalIntegral_apply hint_slice ((0 : E), (1 : ℝ)))

/-- Time derivative of `τ ↦ ∫ s in 0..τ, G x τ s` via the chain rule on the `C¹` parametric
primitive. -/
theorem deriv_time_selfLimit_integral {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {G : E → ℝ → ℝ → Z}
    (hG : ContDiff ℝ 1 (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) (x : E) (t : ℝ) :
    deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, G x τ s) t =
      G x t t +
        ∫ s in (0 : ℝ)..t, fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (0, (1 : ℝ)) :=
  deriv_time_selfLimit_integral_on isOpen_univ isOpen_univ convex_univ (mem_univ 0)
    hG.contDiffOn (mem_univ x) (mem_univ t)

/-- Spatial Fréchet derivative of `y ↦ ∫ s in 0..t, G y t s` at `x ∈ U` for fixed `t ∈ J`. -/
theorem hasFDerivAt_space_selfLimit_integral_on {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : E → ℝ → ℝ → Z} {U : Set E} {J : Set ℝ}
    (hU : IsOpen U) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hG : ContDiffOn ℝ 1 (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J))
    {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) :
    HasFDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, G y t s)
      (∫ s in (0 : ℝ)..t, fderiv ℝ (fun y ↦ G y t s) x) x := by
  have hGt : ContDiffOn ℝ 1 (fun q : E × ℝ ↦ G q.1 t q.2) (U ×ˢ J) :=
    hG.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
      fun _ hq ↦ ⟨⟨hq.1, ht⟩, hq.2⟩
  exact intervalIntegral.hasFDerivAt_integral_of_contDiffOn (hU.mem_nhds hx)
    (hGt.mono (prod_mono_right (hJ_conv.ordConnected.uIcc_subset h0 ht)))

/-- Spatial Fréchet derivative of `y ↦ ∫ s in 0..t, G y t s` at `x` for fixed `t`. -/
theorem hasFDerivAt_space_selfLimit_integral {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : E → ℝ → ℝ → Z}
    (hG : ContDiff ℝ 1 (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) (x : E) (t : ℝ) :
    HasFDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, G y t s)
      (∫ s in (0 : ℝ)..t, fderiv ℝ (fun y ↦ G y t s) x) x :=
  hasFDerivAt_space_selfLimit_integral_on isOpen_univ convex_univ (mem_univ 0)
    hG.contDiffOn (mem_univ x) (mem_univ t)

/-- Differentiating the Laplace-moment integral `z ↦ ∫ s in 0..t, (-s)^r * exp(-z * s) * w s`
with respect to `z : ℂ` when `w` is continuous on `Set.uIcc 0 t`. -/
theorem hasDerivAt_integral_neg_pow_mul_exp_on {w : ℝ → ℂ} {t : ℝ}
    (hw : ContinuousOn w (Set.uIcc 0 t)) (r : ℕ) (z : ℂ) :
    HasDerivAt
      (fun ζ : ℂ ↦ ∫ s in (0 : ℝ)..t, (-(s : ℂ)) ^ r * Complex.exp (-ζ * (s : ℂ)) * w s)
      (∫ s in (0 : ℝ)..t, (-(s : ℂ)) ^ (r + 1) * Complex.exp (-z * (s : ℂ)) * w s) z := by
  let F : ℂ → ℝ → ℂ := fun ζ s ↦ (-(s : ℂ)) ^ r * Complex.exp (-ζ * (s : ℂ)) * w s
  let F' : ℂ → ℝ → ℂ := fun ζ s ↦ (-(s : ℂ)) ^ (r + 1) * Complex.exp (-ζ * (s : ℂ)) * w s
  have hderiv : ∀ ζ s, HasDerivAt (fun ξ : ℂ ↦ F ξ s) (F' ζ s) ζ := fun ζ s ↦ by
    have h1 : HasDerivAt (fun ξ : ℂ ↦ -ξ * (s : ℂ)) (-(s : ℂ)) ζ := by
      simpa using ((hasDerivAt_id ζ).neg).mul_const (s : ℂ)
    exact (((Complex.hasDerivAt_exp _).comp ζ h1).const_mul _).mul_const _ |>.congr_deriv
      (by simp only [F', pow_succ]; ring)
  have hw_snd : ContinuousOn (fun q : ℂ × ℝ ↦ w q.2) (Set.univ ×ˢ Set.uIcc 0 t) :=
    hw.comp continuousOn_snd fun _ hq ↦ hq.2
  have hexp_cont : Continuous (fun q : ℂ × ℝ ↦ Complex.exp (-q.1 * (q.2 : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_fst.neg.mul (Complex.continuous_ofReal.comp continuous_snd))
  have hF_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F q.1 q.2) (Set.univ ×ˢ Set.uIcc 0 t) :=
    (((Complex.continuous_ofReal.comp continuous_snd).neg.pow r).mul hexp_cont).continuousOn.mul
      hw_snd
  have hF'_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F' q.1 q.2) (Set.univ ×ˢ Set.uIcc 0 t) :=
    (((Complex.continuous_ofReal.comp continuous_snd).neg.pow (r + 1)).mul
      hexp_cont).continuousOn.mul hw_snd
  have hfderiv_eq : ∀ q : ℂ × ℝ,
      fderiv ℂ (fun ξ ↦ F ξ q.2) q.1 =
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (F' q.1 q.2) := fun q ↦
    (hderiv q.1 q.2).hasFDerivAt.fderiv
  have hfd_cont : ContinuousOn (fun q : ℂ × ℝ ↦ fderiv ℂ (fun ξ ↦ F ξ q.2) q.1)
      (Set.univ ×ˢ Set.uIcc 0 t) :=
    ((ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).continuous.comp_continuousOn
      hF'_cont).congr fun q _ ↦ hfderiv_eq q
  have hfd : HasFDerivAt (fun ζ : ℂ ↦ ∫ s in (0 : ℝ)..t, F ζ s)
      (∫ s in (0 : ℝ)..t, fderiv ℂ (fun ξ ↦ F ξ s) z) z :=
    intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv Filter.univ_mem hF_cont
      (fun s _ ξ _ ↦ (hderiv ξ s).differentiableAt.differentiableWithinAt) hfd_cont
  have hint_fd : IntervalIntegrable (fun s ↦ fderiv ℂ (fun ξ ↦ F ξ s) z) volume 0 t :=
    (hfd_cont.comp ((continuous_const (y := z)).prodMk continuous_id).continuousOn
      fun _ hs ↦ ⟨mem_univ z, hs⟩).intervalIntegrable
  refine hfd.hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply hint_fd (1 : ℂ)]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [hfderiv_eq (z, s)]; simp [F']

/-- Differentiating the Laplace-moment integral `z ↦ ∫ s in 0..t, (-s)^r * exp(-z * s) * w s`
with respect to `z : ℂ`. -/
theorem hasDerivAt_integral_neg_pow_mul_exp {w : ℝ → ℂ} (hw : Continuous w)
    (t : ℝ) (r : ℕ) (z : ℂ) :
    HasDerivAt
      (fun ζ : ℂ ↦ ∫ s in (0 : ℝ)..t, (-(s : ℂ)) ^ r * Complex.exp (-ζ * (s : ℂ)) * w s)
      (∫ s in (0 : ℝ)..t, (-(s : ℂ)) ^ (r + 1) * Complex.exp (-z * (s : ℂ)) * w s) z :=
  hasDerivAt_integral_neg_pow_mul_exp_on hw.continuousOn r z

end ParametricCalculus

/-! ### Part 2: Finite-Horizon Laplace Uniqueness and Bernard–Andrieu Generic Zero-Measure Lemma -/

section BernardAndrieu

/-- Finite-horizon Laplace-transform uniqueness: if `w : ℝ → ℝ` is continuous on `[0, t]` with
`0 < t` and `∫ s in 0..t, exp(-λ s) * w(s) ds = 0` for all `λ ∈ ℂ`, then `w = 0` on `[0, t]`. -/
theorem eq_zero_of_forall_integral_exp_mul_eq_zero {w : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hw : ContinuousOn w (Icc 0 t))
    (hzero : ∀ z : ℂ, ∫ s in (0 : ℝ)..t, Complex.exp (-z * (s : ℂ)) * (w s : ℂ) = 0) :
    ∀ s ∈ Icc (0 : ℝ) t, w s = 0 := by
  have hpow : ∀ k : ℕ, ∫ s in (0 : ℝ)..t, (Real.exp s) ^ k * w s = 0 := by
    intro k
    have hzk := hzero (-((k : ℝ) : ℂ))
    have hre := congrArg Complex.re hzk
    have hintegrand : ∀ s : ℝ,
        Complex.exp (-(-((k : ℝ) : ℂ)) * (s : ℂ)) * (w s : ℂ) =
          (((Real.exp s) ^ k * w s : ℝ) : ℂ) := fun s ↦ by
      rw [neg_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        Real.exp_nat_mul]
    simp_rw [hintegrand] at hre
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re, Complex.zero_re] at hre
    exact hre
  have hpoly : ∀ p : ℝ[X], ∫ s in (0 : ℝ)..t, p.eval (Real.exp s) * w s = 0 := by
    intro p
    refine Polynomial.induction_on' p ?_ ?_
    · intro p q hp hq
      have hp_int : IntervalIntegrable (fun s ↦ p.eval (Real.exp s) * w s) volume 0 t :=
        ((p.continuous.comp Real.continuous_exp).continuousOn.mul
          hw).intervalIntegrable_of_Icc ht.le
      have hq_int : IntervalIntegrable (fun s ↦ q.eval (Real.exp s) * w s) volume 0 t :=
        ((q.continuous.comp Real.continuous_exp).continuousOn.mul
          hw).intervalIntegrable_of_Icc ht.le
      simp_rw [Polynomial.eval_add, add_mul]
      rw [intervalIntegral.integral_add hp_int hq_int, hp, hq, add_zero]
    · intro k a
      simp_rw [Polynomial.eval_monomial, mul_assoc]
      rw [intervalIntegral.integral_const_mul, hpow k, mul_zero]
  have hg_cont : ContinuousOn (fun u : ℝ ↦ w (Real.log u)) (Icc (1 : ℝ) (Real.exp t)) := by
    refine hw.comp (Real.continuousOn_log.mono ?_) ?_
    · intro u hu; exact ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)
    · intro u hu
      exact ⟨Real.log_nonneg hu.1,
        (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one hu.1)).2 hu.2⟩
  have hsq_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, w s ^ 2 :=
    intervalIntegral.integral_nonneg ht.le fun s _ ↦ sq_nonneg (w s)
  have hsq_zero : ∫ s in (0 : ℝ)..t, w s ^ 2 = 0 := by
    refine le_antisymm ?_ hsq_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hM_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, |w s| :=
      intervalIntegral.integral_nonneg ht.le fun s _ ↦ abs_nonneg (w s)
    set δ : ℝ := ε / ((∫ s in (0 : ℝ)..t, |w s|) + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 1 (Real.exp t)
      (fun u ↦ w (Real.log u)) hg_cont δ hδ
    have hw2_int : IntervalIntegrable (fun s ↦ w s ^ 2) volume 0 t :=
      (hw.pow 2).intervalIntegrable_of_Icc ht.le
    have hpw_int : IntervalIntegrable (fun s ↦ p.eval (Real.exp s) * w s) volume 0 t :=
      ((p.continuous.comp Real.continuous_exp).continuousOn.mul hw).intervalIntegrable_of_Icc ht.le
    have habs_int : IntervalIntegrable (fun s ↦ δ * |w s|) volume 0 t :=
      (continuousOn_const.mul hw.abs).intervalIntegrable_of_Icc ht.le
    have hsub : ∫ s in (0 : ℝ)..t, w s ^ 2 =
        ∫ s in (0 : ℝ)..t, (w s - p.eval (Real.exp s)) * w s := by
      have h1 : (fun s ↦ (w s - p.eval (Real.exp s)) * w s) =
          fun s ↦ w s ^ 2 - p.eval (Real.exp s) * w s := funext fun s ↦ by ring
      rw [h1, intervalIntegral.integral_sub hw2_int hpw_int, hpoly p, sub_zero]
    rw [hsub]
    have hle : ∫ s in (0 : ℝ)..t, (w s - p.eval (Real.exp s)) * w s ≤
        ∫ s in (0 : ℝ)..t, δ * |w s| := by
      refine intervalIntegral.integral_mono_on ht.le ?_ habs_int fun s hs ↦ ?_
      · exact ((hw.sub (p.continuous.comp Real.continuous_exp).continuousOn).mul
          hw).intervalIntegrable_of_Icc ht.le
      · have hmem : Real.exp s ∈ Icc (1 : ℝ) (Real.exp t) :=
          ⟨Real.one_le_exp hs.1, Real.exp_le_exp.2 hs.2⟩
        have hnear : |w s - p.eval (Real.exp s)| ≤ δ := by
          have h1 := hp (Real.exp s) hmem
          rw [Real.log_exp, abs_sub_comm] at h1
          exact h1.le
        calc (w s - p.eval (Real.exp s)) * w s
            ≤ |(w s - p.eval (Real.exp s)) * w s| := le_abs_self _
          _ = |w s - p.eval (Real.exp s)| * |w s| := abs_mul _ _
          _ ≤ δ * |w s| := mul_le_mul_of_nonneg_right hnear (abs_nonneg _)
    calc ∫ s in (0 : ℝ)..t, (w s - p.eval (Real.exp s)) * w s
        ≤ ∫ s in (0 : ℝ)..t, δ * |w s| := hle
      _ = δ * ∫ s in (0 : ℝ)..t, |w s| := intervalIntegral.integral_const_mul δ _
      _ ≤ δ * ((∫ s in (0 : ℝ)..t, |w s|) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε := by simp only [δ]; field_simp [show (∫ s in (0 : ℝ)..t, |w s|) + 1 ≠ 0 by linarith]
  have hae : (fun s ↦ w s ^ 2) =ᵐ[volume.restrict (Ioc 0 t ∪ Ioc t 0)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun s ↦ sq_nonneg (w s))
      ((hw.pow 2).intervalIntegrable_of_Icc ht.le)).1 hsq_zero
  have hae_Ioo : (fun s ↦ w s ^ 2) =ᵐ[volume.restrict (Ioo 0 t)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioc_self.trans subset_union_left) hae
  have hzero_Ioo : ∀ s ∈ Ioo (0 : ℝ) t, w s = 0 := by
    intro s hs
    by_contra hne
    have hpos : 0 < w s ^ 2 := sq_pos_of_ne_zero hne
    have hcont_at : ContinuousAt (fun u ↦ w u ^ 2) s :=
      (hw.pow 2).continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hopen_set : ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ U ⊆ Ioo 0 t ∧ ∀ u ∈ U, 0 < w u ^ 2 := by
      have h1 : ∀ᶠ u in 𝓝 s, 0 < w u ^ 2 := hcont_at.eventually (isOpen_Ioi.mem_nhds hpos)
      have h2 : ∀ᶠ u in 𝓝 s, u ∈ Ioo 0 t := isOpen_Ioo.mem_nhds hs
      obtain ⟨U, hU_sub, hU_open, hsU⟩ := mem_nhds_iff.1 (h1.and h2)
      exact ⟨U, hU_open, hsU, fun u hu ↦ (hU_sub hu).2, fun u hu ↦ (hU_sub hu).1⟩
    obtain ⟨U, hU_open, hsU, hU_sub, hU_pos⟩ := hopen_set
    have hU_pos_meas : 0 < volume.restrict (Ioo 0 t) U := by
      rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.2 hU_sub]
      exact hU_open.measure_pos volume ⟨s, hsU⟩
    have hU_zero_meas : volume.restrict (Ioo 0 t) U = 0 := by
      refine measure_mono_null (fun u hu ↦ ?_) hae_Ioo
      exact ne_of_gt (hU_pos u hu)
    exact ne_of_gt hU_pos_meas hU_zero_meas
  intro s hs
  have hmem_cl : s ∈ closure (Ioo (0 : ℝ) t) := by
    rw [closure_Ioo ht.ne]
    exact hs
  have hcont_within : ContinuousWithinAt w (Icc 0 t) s := hw s hs
  have hlim_w : Tendsto w (𝓝[Ioo 0 t] s) (𝓝 (w s)) :=
    hcont_within.tendsto.mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
  have hlim_0 : Tendsto w (𝓝[Ioo 0 t] s) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ (hzero_Ioo u hu).symm)
  have : (𝓝[Ioo 0 t] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem_cl
  exact tendsto_nhds_unique hlim_w hlim_0

/-- Real-derivative invertibility of a `ℂ`-differentiable map `ℂ → ℂ` with nonzero complex
derivative `c ≠ 0`. -/
private lemma isInvertible_complex_mul_clm {c : ℂ} (hc : c ≠ 0) :
    (c • (1 : ℂ →L[ℝ] ℂ)).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • (1 : ℂ →L[ℝ] ℂ)) ?_ ?_
  · ext w; simp [hc]
  · ext w; simp [hc]

/-- If `f : ℂ → ℂ` is entire (`∀ r, HasDerivAt (g r) (g (r + 1))`), vanishes at `z₀`, and does not
vanish identically, then there exists `r : ℕ` with `g r z₀ = 0` and `g (r + 1) z₀ ≠ 0`. -/
private lemma exists_order_vanishing_of_entire {g : ℕ → ℂ → ℂ}
    (hderiv : ∀ r z, HasDerivAt (g r) (g (r + 1) z) z)
    {z₀ z₁ : ℂ} (h0 : g 0 z₀ = 0) (hne : g 0 z₁ ≠ 0) :
    ∃ r : ℕ, g r z₀ = 0 ∧ g (r + 1) z₀ ≠ 0 := by
  have hiter : ∀ r : ℕ, iteratedDeriv r (g 0) = g r := by
    intro r
    induction r with
    | zero => ext z; simp
    | succ r ih =>
      ext z
      rw [iteratedDeriv_succ, ih]
      exact (hderiv r z).deriv
  have hent : Differentiable ℂ (g 0) := fun z ↦ (hderiv 0 z).differentiableAt
  have hex : ∃ k : ℕ, g k z₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum := Complex.hasSum_taylorSeries_of_entire (f := g 0) hent (c := z₀) (z := z₁)
    simp_rw [hiter, hall, smul_zero] at hsum
    exact hne (hsum.unique hasSum_zero)
  classical
  set k := Nat.find hex
  have hk_ne : g k z₀ ≠ 0 := Nat.find_spec hex
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hk_ne (hk0 ▸ h0)
  refine ⟨k - 1, ?_, ?_⟩
  · have hlt : k - 1 < k := Nat.sub_lt hk_pos zero_lt_one
    have := Nat.find_min hex hlt
    push Not at this
    exact this
  · rwa [Nat.sub_add_cancel hk_pos]

/-- **Bernard–Andrieu / Coron Generic Zero-Measure Lemma (Localized Form)**: Let `P` be a
finite-dimensional real normed space with `finrank ℝ P < 2 * m`, let `S ⊆ Ω ⊆ P` with `Ω` open,
and let `G : ℕ → P → ℂ → Fin p → ℂ` be a family of functions that are jointly `C¹` on `Ω × ℂ`
such that `G (r + 1) u · i` is the complex derivative of `G r u · i` for all `u ∈ Ω` and
`G 0 u` is not identically zero on `ℂ` for each `u ∈ S`. Then the set of eigenvalue tuples
`λ : Fin m → ℂ` that simultaneously annihilate `G 0 u` for some `u ∈ S` has zero Lebesgue measure
in `Fin m → ℂ`. -/
theorem volume_bad_param_set_eq_zero_on {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {m p : ℕ} (hdim : Module.finrank ℝ P < 2 * m)
    {S Ω : Set P} (hΩ : IsOpen Ω) (hSΩ : S ⊆ Ω) (G : ℕ → P → ℂ → Fin p → ℂ)
    (hG_cd : ∀ r : ℕ, ∀ i : Fin p,
      ContDiffOn ℝ 1 (fun q : P × ℂ ↦ G r q.1 q.2 i) (Ω ×ˢ Set.univ))
    (hG_deriv : ∀ r : ℕ, ∀ u ∈ Ω, ∀ z : ℂ, ∀ i : Fin p,
      HasDerivAt (fun w ↦ G r u w i) (G (r + 1) u z i) z)
    (hG_ne : ∀ u ∈ S, ∃ z : ℂ, ∃ i : Fin p, G 0 u z i ≠ 0) :
    volume {lam : Fin m → ℂ | ∃ u ∈ S, ∀ j : Fin m, ∀ i : Fin p, G 0 u (lam j) i = 0} = 0 := by
  have : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  have hfin_target : Module.finrank ℝ (Fin m → ℂ) = 2 * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Complex.finrank_real_complex, mul_comm]
  have hdim' : Module.finrank ℝ P < Module.finrank ℝ (Fin m → ℂ) := by
    rw [hfin_target]; exact hdim
  -- Stratify bad pairs (u, lam) by coordinate index i₀ and derivative orders r : Fin m → ℕ
  let stratum (i₀ : Fin p) (r : Fin m → ℕ) : Set (P × (Fin m → ℂ)) :=
    {q | q.1 ∈ S ∧ ∀ j : Fin m, G (r j) q.1 (q.2 j) i₀ = 0 ∧ G (r j + 1) q.1 (q.2 j) i₀ ≠ 0}
  have hcover : {lam : Fin m → ℂ | ∃ u ∈ S, ∀ j : Fin m, ∀ i : Fin p, G 0 u (lam j) i = 0} ⊆
      ⋃ c : Fin p × (Fin m → ℕ), Prod.snd '' stratum c.1 c.2 := by
    rintro lam ⟨u, huS, hzero⟩
    obtain ⟨z₁, i₀, hne⟩ := hG_ne u huS
    have hex_r : ∀ j : Fin m, ∃ r : ℕ, G r u (lam j) i₀ = 0 ∧ G (r + 1) u (lam j) i₀ ≠ 0 :=
      fun j ↦ exists_order_vanishing_of_entire (g := fun r w ↦ G r u w i₀)
        (fun r z ↦ hG_deriv r u (hSΩ huS) z i₀) (hzero j i₀) hne
    choose r hr using hex_r
    exact mem_iUnion.2 ⟨(i₀, r), ⟨(u, lam), ⟨huS, hr⟩, rfl⟩⟩
  refine measure_mono_null hcover (measure_iUnion_null fun ⟨i₀, r⟩ ↦ ?_)
  -- At each point q₀ = (u₀, lam₀) in stratum i₀ r, apply the Implicit Function Theorem
  have hlocal : ∀ q₀ ∈ stratum i₀ r,
      ∃ (W : Set P) (V : Set (Fin m → ℂ)) (Ψ : P → (Fin m → ℂ)),
        IsOpen W ∧ IsOpen V ∧ q₀.1 ∈ W ∧ q₀.2 ∈ V ∧
        DifferentiableOn ℝ Ψ W ∧
        ∀ q ∈ stratum i₀ r, q ∈ W ×ˢ V → q.2 = Ψ q.1 := by
    intro ⟨u₀, lam₀⟩ ⟨hu₀S, hq₀⟩
    have hcomp_ift : ∀ j : Fin m,
        ∃ (Wj : Set P) (Vj : Set ℂ) (ψj : P → ℂ),
          IsOpen Wj ∧ IsOpen Vj ∧ u₀ ∈ Wj ∧ lam₀ j ∈ Vj ∧
          DifferentiableOn ℝ ψj Wj ∧
          ∀ u ∈ Wj, ∀ z ∈ Vj, G (r j) u z i₀ = 0 → z = ψj u := by
      intro j
      let F : P × ℂ → ℂ := fun q ↦ G (r j) q.1 q.2 i₀
      have hF_cd : ContDiffAt ℝ 1 F (u₀, lam₀ j) :=
        (hG_cd (r j) i₀).contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hSΩ hu₀S, mem_univ _⟩)
      have hF_inr : fderiv ℝ F (u₀, lam₀ j) ∘L ContinuousLinearMap.inr ℝ P ℂ =
          (G (r j + 1) u₀ (lam₀ j) i₀) • (1 : ℂ →L[ℝ] ℂ) := by
        have h1 : HasFDerivAt (fun w : ℂ ↦ F (u₀, w))
            (fderiv ℝ F (u₀, lam₀ j) ∘L ContinuousLinearMap.inr ℝ P ℂ) (lam₀ j) :=
          HasFDerivAt.comp (g := F) (f := fun w : ℂ ↦ (u₀, w)) (lam₀ j)
            (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
            ((hasFDerivAt_const u₀ (lam₀ j)).prodMk (hasFDerivAt_id (lam₀ j)))
        have h2 : HasFDerivAt (fun w : ℂ ↦ F (u₀, w))
            ((G (r j + 1) u₀ (lam₀ j) i₀) • (1 : ℂ →L[ℝ] ℂ)) (lam₀ j) :=
          (hG_deriv (r j) u₀ (hSΩ hu₀S) (lam₀ j) i₀).complexToReal_fderiv
        exact h1.unique h2
      have hinv : (fderiv ℝ F (u₀, lam₀ j) ∘L ContinuousLinearMap.inr ℝ P ℂ).IsInvertible := by
        rw [hF_inr]
        exact isInvertible_complex_mul_clm (hq₀ j).2
      let ψj : P → ℂ := hF_cd.implicitFunction one_ne_zero hinv
      have hψj_cd : ContDiffAt ℝ 1 ψj u₀ := hF_cd.contDiffAt_implicitFunction one_ne_zero hinv
      have hψj_diff : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ ψj u :=
        (hψj_cd.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt one_ne_zero
      have hψj_iff : ∀ᶠ v : P × ℂ in 𝓝 (u₀, lam₀ j), F v = F (u₀, lam₀ j) ↔ ψj v.1 = v.2 :=
        hF_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
      rw [nhds_prod_eq] at hψj_iff
      obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.eventually_prod_iff.1 hψj_iff
      obtain ⟨W₁, hW₁_sub, hW₁_open, hu₀_W₁⟩ := mem_nhds_iff.1 (hU₁.and hψj_diff)
      obtain ⟨V₁, hV₁_sub, hV₁_open, hlam_V₁⟩ := mem_nhds_iff.1 hU₂
      refine ⟨W₁, V₁, ψj, hW₁_open, hV₁_open, hu₀_W₁, hlam_V₁,
        fun u hu ↦ (hW₁_sub hu).2.differentiableWithinAt, fun u hu z hz hFz ↦ ?_⟩
      have heq := hU₁₂ (hW₁_sub hu).1 (hV₁_sub hz)
      have h0 : F (u₀, lam₀ j) = 0 := (hq₀ j).1
      rw [h0] at heq
      exact (heq.1 hFz).symm
    choose Wj Vj ψj hWj_open hVj_open hu₀_Wj hlam_Vj hψj_diff hψj_eq using hcomp_ift
    refine ⟨⋂ j : Fin m, Wj j, Set.univ.pi Vj, fun u j ↦ ψj j u,
      isOpen_iInter_of_finite hWj_open, isOpen_set_pi Set.finite_univ (fun j _ ↦ hVj_open j),
      mem_iInter.2 hu₀_Wj, fun j _ ↦ hlam_Vj j, ?_, ?_⟩
    · intro u hu
      exact differentiableWithinAt_pi.2 fun j ↦
        (hψj_diff j u (mem_iInter.1 hu j)).mono (iInter_subset Wj j)
    · rintro ⟨u, lam⟩ ⟨_, hstr⟩ ⟨huW, hlamV⟩
      ext j
      exact hψj_eq j u (mem_iInter.1 huW j) (lam j) (hlamV j trivial) (hstr j).1
  choose W V Ψ hW_open hV_open hmemW hmemV hΨ_diff hΨ_eq using
    fun q : stratum i₀ r ↦ hlocal q.1 q.2
  -- Extract a countable Lindelöf subcover of the union of open product boxes W q ×ˢ V q
  obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun q : stratum i₀ r ↦ W q ×ˢ V q) (fun q ↦ (hW_open q).prod (hV_open q))
  have hsub_img : Prod.snd '' stratum i₀ r ⊆ ⋃ q ∈ T, Ψ q '' W q := by
    rintro _ ⟨q₀, hq₀, rfl⟩
    have hmem : q₀ ∈ ⋃ q : stratum i₀ r, W q ×ˢ V q :=
      mem_iUnion.2 ⟨⟨q₀, hq₀⟩, ⟨hmemW ⟨q₀, hq₀⟩, hmemV ⟨q₀, hq₀⟩⟩⟩
    rw [← hT_eq] at hmem
    obtain ⟨q, hqT, hq_mem⟩ := mem_iUnion₂.1 hmem
    refine mem_iUnion₂.2 ⟨q, hqT, q₀.1, hq_mem.1, ?_⟩
    exact (hΨ_eq q q₀ hq₀ hq_mem).symm
  refine measure_mono_null hsub_img
    ((MeasureTheory.measure_biUnion_null_iff hT_count).2 fun q _ ↦ ?_)
  exact (hΨ_diff q).addHaar_image_eq_zero_of_finrank_lt_finrank volume hdim'

/-- **Bernard–Andrieu / Coron Generic Zero-Measure Lemma**: global specialization of
`volume_bad_param_set_eq_zero_on` to `Ω = Set.univ`. -/
theorem volume_bad_param_set_eq_zero {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {m p : ℕ} (hdim : Module.finrank ℝ P < 2 * m)
    (S : Set P) (G : ℕ → P → ℂ → Fin p → ℂ)
    (hG_cd : ∀ r : ℕ, ∀ i : Fin p, ContDiff ℝ 1 (fun q : P × ℂ ↦ G r q.1 q.2 i))
    (hG_deriv : ∀ r : ℕ, ∀ u : P, ∀ z : ℂ, ∀ i : Fin p,
      HasDerivAt (fun w ↦ G r u w i) (G (r + 1) u z i) z)
    (hG_ne : ∀ u ∈ S, ∃ z : ℂ, ∃ i : Fin p, G 0 u z i ≠ 0) :
    volume {lam : Fin m → ℂ | ∃ u ∈ S, ∀ j : Fin m, ∀ i : Fin p, G 0 u (lam j) i = 0} = 0 :=
  volume_bad_param_set_eq_zero_on hdim isOpen_univ (subset_univ S) G
    (fun r i ↦ (hG_cd r i).contDiffOn) (fun r u _ z i ↦ hG_deriv r u z i) hG_ne

end BernardAndrieu

/-! ### Part 3: Condition 1, Complex & Real KKL / PEBO Transforms (Section 3.2, Eq. (12)) -/

section ComplexPeboDefinitions

/-- **Condition 1 (`cond:1`)**: `H(·, t)` is a `C¹` diffeomorphism on `F` for every `t ≥ 0`
(bijective with invertible Fréchet derivative at every point). -/
def IsDiffeoOutput {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : F → ℝ → F) : Prop :=
  ∀ t ≥ (0 : ℝ), Function.Bijective (fun y ↦ H y t) ∧
    ∀ y : F, (fderiv ℝ (fun u ↦ H u t) y).IsInvertible

theorem isDiffeoOutput_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : F → ℝ → F) :
    IsDiffeoOutput H =
      (∀ t ≥ (0 : ℝ), Function.Bijective (fun y ↦ H y t) ∧
        ∀ y : F, (fderiv ℝ (fun u ↦ H u t) y).IsInvertible) := by rfl

@[simp]
theorem isDiffeoOutput_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : F → ℝ → F} :
    IsDiffeoOutput H ↔
      ∀ t ≥ (0 : ℝ), Function.Bijective (fun y ↦ H y t) ∧
        ∀ y : F, (fderiv ℝ (fun u ↦ H u t) y).IsInvertible := by rfl

theorem IsDiffeoOutput.injective {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : F → ℝ → F} (hH : IsDiffeoOutput H) {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (fun y ↦ H y t) :=
  (hH t ht).1.1

theorem IsDiffeoOutput.fderiv_injective {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : F → ℝ → F} (hH : IsDiffeoOutput H) {t : ℝ} (ht : 0 ≤ t) (y : F) :
    Function.Injective (fderiv ℝ (fun u ↦ H u t) y) :=
  ((hH t ht).2 y).injective

/-- The exponentially decaying auxiliary output `H(y, t) = exp(-ρ t) y` (Section 3.1) satisfies
Condition 1 for every `ρ ∈ ℝ`. -/
theorem isDiffeoOutput_expDecayOutput {p : ℕ} (ρ : ℝ) :
    IsDiffeoOutput (expDecayOutput (p := p) ρ) := by
  rw [isDiffeoOutput_iff]
  intro t _
  set c : ℝ := Real.exp (-ρ * t)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  refine ⟨⟨fun y₁ y₂ h ↦ ?_, fun z ↦ ⟨c⁻¹ • z, ?_⟩⟩, fun y ↦ ?_⟩
  · simp only [expDecayOutput_apply] at h
    exact smul_right_injective _ hc h
  · simp [expDecayOutput_apply, c]
  · have hfd : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin p) ↦ expDecayOutput ρ u t) y =
        c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by
      have h1 : (fun u : EuclideanSpace ℝ (Fin p) ↦ expDecayOutput ρ u t) =
          ⇑(c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))) := by
        ext u i; simp [expDecayOutput_apply, c]
      rw [h1]
      exact ContinuousLinearMap.fderiv _
    rw [hfd]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := c⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))) ?_ ?_
    · ext v i; simp [hc]
    · ext v i; simp [hc]

/-- The open left half-plane `ℂ_{<0}^m = {λ ∈ ℂ^m | ∀ j, Re(λ_j) < 0}`. -/
def openLeftHalfPlane (m : ℕ) : Set (Fin m → ℂ) :=
  {lam | ∀ j : Fin m, (lam j).re < 0}

theorem openLeftHalfPlane_def (m : ℕ) :
    openLeftHalfPlane m = {lam : Fin m → ℂ | ∀ j : Fin m, (lam j).re < 0} := by rfl

@[simp]
theorem mem_openLeftHalfPlane_iff {m : ℕ} {lam : Fin m → ℂ} :
    lam ∈ openLeftHalfPlane m ↔ ∀ j : Fin m, (lam j).re < 0 := by rfl

/-- Complex block-diagonal KKL transformation `T(x, t)` for Eq. (12) with
`A = blockDiag(Λ, ..., Λ)`, `B = blockDiag(1_m, ..., 1_m)`, and `Λ = diag(λ_1, ..., λ_m)`. -/
noncomputable def complexKKLTransform {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) : EuclideanSpace ℂ (Fin p × Fin m) :=
  WithLp.toLp 2 fun k : Fin p × Fin m ↦
    ∫ s in (0 : ℝ)..t,
      Complex.exp (lam k.2 * ((t - s : ℝ) : ℂ)) * (altOutputEvolution h H X x t s k.1 : ℂ)

theorem complexKKLTransform_def {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) :
    complexKKLTransform lam h H X x t =
      WithLp.toLp 2 fun k : Fin p × Fin m ↦
        ∫ s in (0 : ℝ)..t,
          Complex.exp (lam k.2 * ((t - s : ℝ) : ℂ)) * (altOutputEvolution h H X x t s k.1 : ℂ) := by
  rfl

@[simp]
theorem complexKKLTransform_apply {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) (k : Fin p × Fin m) :
    complexKKLTransform lam h H X x t k =
      ∫ s in (0 : ℝ)..t,
        Complex.exp (lam k.2 * ((t - s : ℝ) : ℂ)) * (altOutputEvolution h H X x t s k.1 : ℂ) := by
  rfl

/-- Complex block-diagonal PEBO transformation `φ(x, t) = exp(-A t) T(x, t)` for Eq. (12). -/
noncomputable def complexPeboTransform {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) : EuclideanSpace ℂ (Fin p × Fin m) :=
  WithLp.toLp 2 fun k : Fin p × Fin m ↦
    Complex.exp (-(lam k.2) * (t : ℂ)) * complexKKLTransform lam h H X x t k

theorem complexPeboTransform_def {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) :
    complexPeboTransform lam h H X x t =
      WithLp.toLp 2 fun k : Fin p × Fin m ↦
        Complex.exp (-(lam k.2) * (t : ℂ)) * complexKKLTransform lam h H X x t k := by rfl

@[simp]
theorem complexPeboTransform_apply {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) (k : Fin p × Fin m) :
    complexPeboTransform lam h H X x t k =
      Complex.exp (-(lam k.2) * (t : ℂ)) * complexKKLTransform lam h H X x t k := by rfl

/-- Complex block-diagonal PEBO right-hand side `β(y, t) = exp(-A t) B H(y, t)` for Eq. (12). -/
noncomputable def complexPeboBeta {p m : ℕ}
    (lam : Fin m → ℂ)
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin p)) (t : ℝ) : EuclideanSpace ℂ (Fin p × Fin m) :=
  WithLp.toLp 2 fun k : Fin p × Fin m ↦
    Complex.exp (-(lam k.2) * (t : ℂ)) * (H y t k.1 : ℂ)

theorem complexPeboBeta_def {p m : ℕ}
    (lam : Fin m → ℂ)
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    complexPeboBeta lam H y t =
      WithLp.toLp 2 fun k : Fin p × Fin m ↦
        Complex.exp (-(lam k.2) * (t : ℂ)) * (H y t k.1 : ℂ) := by rfl

@[simp]
theorem complexPeboBeta_apply {p m : ℕ}
    (lam : Fin m → ℂ)
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin p)) (t : ℝ) (k : Fin p × Fin m) :
    complexPeboBeta lam H y t k =
      Complex.exp (-(lam k.2) * (t : ℂ)) * (H y t k.1 : ℂ) := by rfl

/-- Coordinatewise integral representation of `complexPeboTransform`:
`φ(x, t)_{(i, j)} = ∫₀ᵗ exp(-λ_j s) Y_a(x, t; s)_i ds`. -/
theorem complexPeboTransform_eq_integral {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) (k : Fin p × Fin m) :
    complexPeboTransform lam h H X x t k =
      ∫ s in (0 : ℝ)..t,
        Complex.exp (-(lam k.2) * (s : ℂ)) * (altOutputEvolution h H X x t s k.1 : ℂ) := by
  rw [complexPeboTransform_apply, complexKKLTransform_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Injectivity of `complexPeboTransform (·, t)` is equivalent to injectivity of
`complexKKLTransform (·, t)` because `exp(-λ_j t) ≠ 0` for every finite `t` (Proposition 2,
first paragraph of proof). -/
theorem complexPeboTransform_injOn_iff_kkl {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (S : Set E) (t : ℝ) :
    Set.InjOn (fun x ↦ complexPeboTransform lam h H X x t) S ↔
      Set.InjOn (fun x ↦ complexKKLTransform lam h H X x t) S := by
  constructor <;> intro hinj x₁ hx₁ x₂ hx₂ heq
  · refine hinj hx₁ hx₂ ?_
    ext k
    simp only [complexPeboTransform_apply, congrArg (fun v : EuclideanSpace ℂ _ ↦ v k) heq]
  · refine hinj hx₁ hx₂ ?_
    ext k
    have hk := congrArg (fun v : EuclideanSpace ℂ _ ↦ v k) heq
    simp only [complexPeboTransform_apply] at hk
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hk

/-- Canonical `ℝ`-linear isometric equivalence identifying `EuclideanSpace ℂ ι` with the real
Euclidean space `EuclideanSpace ℝ (ι × Fin 2)` via real and imaginary parts. -/
noncomputable def complexToRealEquiv (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Fin 2) :=
  { toFun := fun z : EuclideanSpace ℂ ι ↦ WithLp.toLp 2 fun q : ι × Fin 2 ↦
      if q.2 = 0 then (z q.1).re else (z q.1).im
    invFun := fun w : EuclideanSpace ℝ (ι × Fin 2) ↦ WithLp.toLp 2 fun k : ι ↦
      (⟨w (k, 0), w (k, 1)⟩ : ℂ)
    map_add' := fun z₁ z₂ ↦ by ext ⟨k, r⟩; fin_cases r <;> simp
    map_smul' := fun c z ↦ by ext ⟨k, r⟩; fin_cases r <;> simp
    left_inv := fun z ↦ by ext k; apply Complex.ext <;> simp
    right_inv := fun w ↦ by ext ⟨k, r⟩; fin_cases r <;> simp
    norm_map' := fun z ↦ by
      change ‖(WithLp.toLp 2 fun q : ι × Fin 2 ↦
          if q.2 = 0 then (z q.1).re else (z q.1).im)‖ = ‖z‖
      have hsq : ‖(WithLp.toLp 2 fun q : ι × Fin 2 ↦
          if q.2 = 0 then (z q.1).re else (z q.1).im)‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
          Nat.succ_ne_self, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
        congr 1; ext k; ring
      nlinarith [norm_nonneg z, norm_nonneg (WithLp.toLp 2 fun q : ι × Fin 2 ↦
        if q.2 = 0 then (z q.1).re else (z q.1).im)] }

@[simp]
theorem complexToRealEquiv_apply_zero {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℂ ι) (k : ι) :
    complexToRealEquiv ι z (k, 0) = (z k).re := by
  simp [complexToRealEquiv]

@[simp]
theorem complexToRealEquiv_apply_one {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℂ ι) (k : ι) :
    complexToRealEquiv ι z (k, 1) = (z k).im := by
  simp [complexToRealEquiv]

/-- Real Euclidean representation of `complexKKLTransform` via `complexToRealEquiv`. -/
noncomputable def realKKLTransform {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) :
    EuclideanSpace ℝ ((Fin p × Fin m) × Fin 2) :=
  complexToRealEquiv (Fin p × Fin m) (complexKKLTransform lam h H X x t)

theorem realKKLTransform_def {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) :
    realKKLTransform lam h H X x t =
      complexToRealEquiv (Fin p × Fin m) (complexKKLTransform lam h H X x t) := by rfl

/-- Real Euclidean representation of `complexPeboTransform` via `complexToRealEquiv`. -/
noncomputable def realPeboTransform {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) :
    EuclideanSpace ℝ ((Fin p × Fin m) × Fin 2) :=
  complexToRealEquiv (Fin p × Fin m) (complexPeboTransform lam h H X x t)

theorem realPeboTransform_def {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (x : E) (t : ℝ) :
    realPeboTransform lam h H X x t =
      complexToRealEquiv (Fin p × Fin m) (complexPeboTransform lam h H X x t) := by rfl

/-- Real Euclidean representation of `complexPeboBeta` via `complexToRealEquiv`. -/
noncomputable def realPeboBeta {p m : ℕ}
    (lam : Fin m → ℂ)
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    EuclideanSpace ℝ ((Fin p × Fin m) × Fin 2) :=
  complexToRealEquiv (Fin p × Fin m) (complexPeboBeta lam H y t)

theorem realPeboBeta_def {p m : ℕ}
    (lam : Fin m → ℂ)
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    realPeboBeta lam H y t =
      complexToRealEquiv (Fin p × Fin m) (complexPeboBeta lam H y t) := by rfl

theorem realPeboTransform_injOn_iff {E : Type*} {p m : ℕ}
    (lam : Fin m → ℂ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E) (S : Set E) (t : ℝ) :
    Set.InjOn (fun x ↦ realPeboTransform lam h H X x t) S ↔
      Set.InjOn (fun x ↦ complexPeboTransform lam h H X x t) S := by
  constructor <;> intro hinj x₁ hx₁ x₂ hx₂ heq
  · refine hinj hx₁ hx₂ ?_
    dsimp only at heq ⊢
    rw [realPeboTransform_def, realPeboTransform_def, heq]
  · exact hinj hx₁ hx₂ ((complexToRealEquiv _).injective heq)

end ComplexPeboDefinitions

/-! ### Part 4: Real Block-Diagonal Matrix Bridge (Eq. (12) for Real `Λ`) -/

section RealMatrixBridge

/-- Block-diagonal real matrix `A = blockDiag(Λ, ..., Λ)` of Eq. (12) with `p` identical blocks
`Λ = diag(μ₁, ..., μ_m)`. -/
def blockDiagA (p m : ℕ) (μ : Fin m → ℝ) : Matrix (Fin (p * m)) (Fin (p * m)) ℝ :=
  Matrix.diagonal fun idx ↦ μ (finProdFinEquiv.symm idx).2

/-- Block-diagonal real input matrix `B = blockDiag(1_m, ..., 1_m)` of Eq. (12). -/
def blockDiagB (p m : ℕ) : Matrix (Fin (p * m)) (Fin p) ℝ :=
  Matrix.of fun idx i ↦ if (finProdFinEquiv.symm idx).1 = i then 1 else 0

private lemma toEuclideanCLM_diagonal_apply {N : ℕ} (d : Fin N → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) v i = d i * v i := by
  change Matrix.mulVec (Matrix.diagonal d) v i = d i * v i
  simp [Matrix.mulVec_diagonal]

private lemma exp_toEuclideanCLM_diagonal_apply {N : ℕ} (d : Fin N → ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) v i =
      Real.exp (t * d i) * v i := by
  let D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦ exp (τ • D) v
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦ WithLp.toLp 2 fun j ↦ Real.exp (τ * d j) * v j
  have h2 : ∀ τ, HasDerivAt γ₂ (D (γ₂ τ)) τ := fun τ ↦ by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap
    have hpi : HasDerivAt (fun u : ℝ ↦ fun j : Fin N ↦ Real.exp (u * d j) * v j)
        (fun j : Fin N ↦ (Real.exp (τ * d j) * d j) * v j) τ :=
      hasDerivAt_pi.2 fun j ↦ by
        have hd := ((Real.hasDerivAt_exp (τ * d j)).comp τ
          ((hasDerivAt_id τ).mul_const (d j))).mul_const (v j)
        simpa [Function.comp_def, one_mul] using hd
    refine (e.hasFDerivAt.comp_hasDerivAt τ hpi).congr_deriv ?_
    ext j
    rw [toEuclideanCLM_diagonal_apply]
    simp only [e, γ₂, ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
      WithLp.ofLp_toLp]
    ring
  have hdiff : ∀ τ, HasDerivAt (fun u ↦ exp ((-u) • D) (γ₂ u)) 0 τ := fun τ ↦ by
    have hneg : HasDerivAt (fun u ↦ exp ((-u) • D)) (-(exp ((-τ) • D) * D)) τ := by
      have hc := (hasDerivAt_exp_smul_const D (-τ)).scomp τ (hasDerivAt_neg τ)
      rw [Function.comp_def] at hc
      refine hc.congr_deriv (ContinuousLinearMap.ext fun x ↦ ?_)
      change (-1 : ℝ) • ((exp ((-τ) • D)) (D x)) = -((exp ((-τ) • D)) (D x))
      exact neg_one_smul ℝ _
    have hc := hneg.clm_apply (h2 τ)
    refine hc.congr_deriv ?_
    simp [ContinuousLinearMap.mul_def]
  have hconst : exp ((-t) • D) (γ₂ t) = exp ((-(0 : ℝ)) • D) (γ₂ 0) :=
    is_const_of_deriv_eq_zero (fun τ ↦ (hdiff τ).differentiableAt)
      (fun τ ↦ (hdiff τ).deriv) t 0
  have hγ₂0 : γ₂ 0 = v := by ext j; simp [γ₂]
  have hγeq : γ₁ t = γ₂ t := by
    have := congrArg (fun u ↦ exp (t • D) u) hconst
    have h0D : (-(0 : ℝ)) • D = 0 :=
      ContinuousLinearMap.ext fun x ↦ by change (-(0 : ℝ)) • D x = 0; simp
    have h0D' : (t + -t) • D = 0 :=
      ContinuousLinearMap.ext fun x ↦ by change (t + -t) • D x = 0; simp
    rw [h0D, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, hγ₂0, ← ContinuousLinearMap.exp_add_smul_apply D t (-t),
      h0D', NormedSpace.exp_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply] at this
    exact this.symm
  simpa [γ₁, γ₂] using congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w i) hγeq

/-- For real eigenvalues `μ : Fin m → ℝ`, `complexKKLTransform` agrees coordinatewise with the
real KKL transformation `kklTransform (blockDiagA p m μ) (blockDiagB p m)` of Eq. (12). -/
theorem complexKKLTransform_ofReal_eq {E : Type*} [TopologicalSpace E] {p m : ℕ}
    (μ : Fin m → ℝ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E)
    (hh_cont : Continuous h)
    (hH_cont : Continuous (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hX_cont : ∀ x t, Continuous (fun s ↦ X x t s))
    (x : E) (t : ℝ) (k : Fin p × Fin m) :
    complexKKLTransform (fun j ↦ (μ j : ℂ)) h H X x t k =
      (kklTransform (blockDiagA p m μ) (blockDiagB p m) h H X x t (finProdFinEquiv k) : ℂ) := by
  have hint : IntervalIntegrable
      (fun s ↦ exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) (blockDiagA p m μ))
        (Matrix.toEuclideanLin (blockDiagB p m) (altOutputEvolution h H X x t s))) volume 0 t := by
    have hY : Continuous (fun s ↦ altOutputEvolution h H X x t s) := by
      simp_rw [altOutputEvolution_apply]
      exact hH_cont.comp ((hh_cont.comp (hX_cont x t)).prodMk continuous_id)
    have hexp : Continuous (fun s : ℝ ↦
        exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) (blockDiagA p m μ))) :=
      (NormedSpace.contDiff_exp (k := 1) ℝ).continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)
    exact (hexp.clm_apply
      ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (blockDiagB p m))).continuous.comp
        hY)).intervalIntegrable 0 t
  let pr : EuclideanSpace ℝ (Fin (p * m)) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (p * m) ↦ ℝ) (finProdFinEquiv k)
  rw [kklTransform_def]
  have hpr := pr.intervalIntegral_comp_comm hint
  change complexKKLTransform (fun j ↦ (μ j : ℂ)) h H X x t k =
    (pr (∫ s in (0 : ℝ)..t, exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) (blockDiagA p m μ))
      (Matrix.toEuclideanLin (blockDiagB p m) (altOutputEvolution h H X x t s))) : ℂ)
  rw [← hpr, ← intervalIntegral.integral_ofReal, complexKKLTransform_apply]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [pr, PiLp.proj_apply, blockDiagA, exp_toEuclideanCLM_diagonal_apply,
    Equiv.symm_apply_apply]
  have hB : Matrix.toEuclideanLin (blockDiagB p m) (altOutputEvolution h H X x t s)
      (finProdFinEquiv k) = altOutputEvolution h H X x t s k.1 := by
    change Matrix.mulVec (blockDiagB p m) (altOutputEvolution h H X x t s).ofLp
      (finProdFinEquiv k) = _
    simp only [Matrix.mulVec, dotProduct, blockDiagB, Matrix.of_apply, Equiv.symm_apply_apply]
    simp
  rw [hB, Complex.ofReal_mul, Complex.ofReal_exp, mul_comm (t - s) (μ k.2)]
  push_cast
  rfl

/-- For real eigenvalues `μ : Fin m → ℝ`, `complexPeboTransform` agrees coordinatewise with
`peboTransform (blockDiagA p m μ) (blockDiagB p m)`. -/
theorem complexPeboTransform_ofReal_eq {E : Type*} [TopologicalSpace E] {p m : ℕ}
    (μ : Fin m → ℝ) (h : E → EuclideanSpace ℝ (Fin p))
    (H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p))
    (X : E → ℝ → ℝ → E)
    (hh_cont : Continuous h)
    (hH_cont : Continuous (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hX_cont : ∀ x t, Continuous (fun s ↦ X x t s))
    (x : E) (t : ℝ) (k : Fin p × Fin m) :
    complexPeboTransform (fun j ↦ (μ j : ℂ)) h H X x t k =
      (peboTransform (blockDiagA p m μ) (blockDiagB p m) h H X x t (finProdFinEquiv k) : ℂ) := by
  rw [complexPeboTransform_apply, complexKKLTransform_ofReal_eq μ h H X hh_cont hH_cont hX_cont,
    peboTransform_def, psiTransform_def, blockDiagA, exp_toEuclideanCLM_diagonal_apply,
    Equiv.symm_apply_apply, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

end RealMatrixBridge

/-! ### Part 5: Regularity and PEBO PDE Solvability of Complex & Real PEBO Transforms -/

section ComplexPeboRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p m : ℕ}

private lemma altOutputEvolution_contDiffOn {k : ℕ}
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ (k + 1) (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ (k + 1) h)
    (hH : ContDiff ℝ (k + 1) (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hX : IsFlowOn f X U J) :
    ContDiffOn ℝ (k + 1)
      (fun q : (E × ℝ) × ℝ ↦ altOutputEvolution h H X q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J) := by
  have hEq : (fun q : (E × ℝ) × ℝ ↦ altOutputEvolution h H X q.1.1 q.1.2 q.2) =
      fun q ↦ H (h (X q.1.1 q.1.2 q.2)) q.2 :=
    funext fun q ↦ altOutputEvolution_apply h H X q.1.1 q.1.2 q.2
  rw [hEq]
  have h1 : ContDiffOn ℝ (k + 1) (fun q : (E × ℝ) × ℝ ↦ X q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J) :=
    (hX.contDiffOn hf hU_open hJ_open hJ_conv).comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      (fun _ hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩)
  exact (hH.contDiffOn (s := univ)).comp
    (((hh.contDiffOn (s := univ)).comp h1 (fun _ _ ↦ mem_univ _)).prodMk
      contDiff_snd.contDiffOn)
    (fun _ _ ↦ mem_univ _)

/-- Joint `C^(k+1)` regularity on `U ×ˢ J` of `complexPeboTransform` for any `k : ℕ` (covering
both `C¹` in Propositions 1–2 and `C²` in Proposition 4). -/
theorem complexPeboTransform_contDiff {k : ℕ}
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ (k + 1) (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ (k + 1) h)
    (hH : ContDiff ℝ (k + 1) (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J) (lam : Fin m → ℂ) :
    ContDiffOn ℝ (k + 1)
      (fun q : E × ℝ ↦ complexPeboTransform lam h H X q.1 q.2) (U ×ˢ J) := by
  have hY_cd := altOutputEvolution_contDiffOn hf hh hH hU_open hJ_open hJ_conv hX
  refine contDiffOn_piLp' (p := 2) fun idx ↦ ?_
  rw [show (fun q : E × ℝ ↦ complexPeboTransform lam h H X q.1 q.2 idx) = fun q : E × ℝ ↦
      ∫ s in (0 : ℝ)..q.2, Complex.exp (-(lam idx.2) * (s : ℂ)) *
        (altOutputEvolution h H X q.1 q.2 s idx.1 : ℂ) from
    funext fun q ↦ complexPeboTransform_eq_integral lam h H X q.1 q.2 idx]
  exact_mod_cast contDiffOn_selfLimit_parametric_integral_of_contDiffOn
    hU_open hJ_open hJ_conv h0 (n := ((k + 1 : ℕ) : ℕ∞))
    (G := fun x t s ↦
      Complex.exp (-(lam idx.2) * (s : ℂ)) * (altOutputEvolution h H X x t s idx.1 : ℂ))
    ((Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).contDiffOn.mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := idx.1)).comp_contDiffOn
          (by exact_mod_cast hY_cd))))

/-- Joint `C^(k+1)` regularity on `U ×ˢ J` of `realPeboTransform` for any `k : ℕ`. -/
theorem realPeboTransform_contDiff {k : ℕ}
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ (k + 1) (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ (k + 1) h)
    (hH : ContDiff ℝ (k + 1) (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J) (lam : Fin m → ℂ) :
    ContDiffOn ℝ (k + 1)
      (fun q : E × ℝ ↦ realPeboTransform lam h H X q.1 q.2) (U ×ˢ J) :=
  (complexToRealEquiv (Fin p × Fin m)).toContinuousLinearMap.contDiff.comp_contDiffOn
    (complexPeboTransform_contDiff hf hh hH hU_open hJ_open hJ_conv h0 hX lam)

/-- `complexPeboTransform` solves the PEBO PDE `∂φ/∂t + (∂φ/∂x) f = β(h(x), t)` on `𝒳 × [0, ∞)`
for `β = complexPeboBeta lam H`, given a local `C¹` flow on `𝒳 × J` with `[0, ∞) ⊆ J`. -/
theorem complexPeboTransform_solvesPeboPDE
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J) (lam : Fin m → ℂ) :
    SolvesPeboPDE f h (complexPeboBeta lam H) (complexPeboTransform lam h H X) 𝒳 := by
  rw [solvesPeboPDE_iff]
  have h0 : (0 : ℝ) ∈ J := hJ_nonneg le_rfl
  have hφ_cd := complexPeboTransform_contDiff (k := 0) hf hh hH h𝒳_open hJ_open hJ_conv h0 hX lam
  have hX_cd := hX.contDiffOn (k := 0) hf h𝒳_open hJ_open hJ_conv
  have hY_cd := altOutputEvolution_contDiffOn (k := 0) hf hh hH h𝒳_open hJ_open hJ_conv hX
  intro x hx t ht
  have htJ : t ∈ J := hJ_nonneg ht
  have hφ_diff : DifferentiableAt ℝ
      (fun q : E × ℝ ↦ complexPeboTransform lam h H X q.1 q.2) (x, t) :=
    (hφ_cd.differentiableOn one_ne_zero).differentiableAt
      ((h𝒳_open.prod hJ_open).mem_nhds ⟨hx, htJ⟩)
  refine ⟨hφ_diff, ?_⟩
  ext idx
  let G : E → ℝ → ℝ → ℂ := fun y τ s ↦
    Complex.exp (-(lam idx.2) * (s : ℂ)) * (altOutputEvolution h H X y τ s idx.1 : ℂ)
  have hG_cd : ContDiffOn ℝ 1 (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((𝒳 ×ˢ J) ×ˢ J) :=
    (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).contDiffOn.mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := idx.1)).comp_contDiffOn hY_cd))
  let proj : EuclideanSpace ℂ (Fin p × Fin m) →L[ℝ] ℂ :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin p × Fin m ↦ ℂ) idx).restrictScalars ℝ
  have hdt_idx : (deriv (fun τ ↦ complexPeboTransform lam h H X x τ) t) idx =
      deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, G x τ s) t := by
    have hτ : DifferentiableAt ℝ (fun τ ↦ complexPeboTransform lam h H X x τ) t :=
      (HasFDerivAt.comp_hasDerivAt (l := fun q : E × ℝ ↦ complexPeboTransform lam h H X q.1 q.2)
        (f := fun τ ↦ (x, τ)) t hφ_diff.hasFDerivAt
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).differentiableAt
    have hcomp := proj.hasFDerivAt.comp_hasDerivAt t hτ.hasDerivAt
    rw [show proj ∘ (fun τ ↦ complexPeboTransform lam h H X x τ) =
        fun τ ↦ ∫ s in (0 : ℝ)..τ, G x τ s from
      funext fun τ ↦ complexPeboTransform_eq_integral lam h H X x τ idx] at hcomp
    exact hcomp.deriv.symm
  have hdx_idx : (fderiv ℝ (fun y ↦ complexPeboTransform lam h H X y t) x (f x t)) idx =
      fderiv ℝ (fun y ↦ ∫ s in (0 : ℝ)..t, G y t s) x (f x t) := by
    have hy : DifferentiableAt ℝ (fun y ↦ complexPeboTransform lam h H X y t) x :=
      (HasFDerivAt.comp (g := fun q : E × ℝ ↦ complexPeboTransform lam h H X q.1 q.2)
        (f := fun y : E ↦ (y, t)) x hφ_diff.hasFDerivAt
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).differentiableAt
    have hcomp := proj.hasFDerivAt.comp x hy.hasFDerivAt
    rw [show proj ∘ (fun y ↦ complexPeboTransform lam h H X y t) =
        fun y ↦ ∫ s in (0 : ℝ)..t, G y t s from
      funext fun y ↦ complexPeboTransform_eq_integral lam h H X y t idx] at hcomp
    exact (congrArg (fun L : E →L[ℝ] ℂ ↦ L (f x t)) hcomp.fderiv).symm
  have hG_at : ∀ s ∈ J,
      DifferentiableAt ℝ (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((x, t), s) := fun s hs ↦
    (hG_cd.contDiffAt (((h𝒳_open.prod hJ_open).prod hJ_open).mem_nhds
      ⟨⟨hx, htJ⟩, hs⟩)).differentiableAt one_ne_zero
  have hfd_cont : ContinuousOn (fun s ↦ fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t)) J := by
    refine (((ContinuousLinearMap.compL ℝ (E × ℝ) ((E × ℝ) × ℝ) ℂ).flip
      (ContinuousLinearMap.inl ℝ (E × ℝ) ℝ)).continuous.comp_continuousOn
      ((hG_cd.continuousOn_fderiv_of_isOpen ((h𝒳_open.prod hJ_open).prod hJ_open) le_rfl).comp
        ((continuous_const (y := (x, t))).prodMk continuous_id).continuousOn
        fun _ hs ↦ ⟨⟨hx, htJ⟩, hs⟩)).congr fun s hs ↦ ?_
    exact (HasFDerivAt.comp (g := fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)
      (f := fun p : E × ℝ ↦ (p, s)) (x, t) (hG_at s hs).hasFDerivAt
      ((hasFDerivAt_id (x, t)).prodMk (hasFDerivAt_const s (x, t)))).fderiv
  have hint_v : ∀ v : E × ℝ,
      IntervalIntegrable (fun s ↦ fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) v) volume 0 t :=
    fun v ↦ (((ContinuousLinearMap.apply ℝ ℂ v).continuous.comp_continuousOn hfd_cont).mono
      (hJ_conv.ordConnected.uIcc_subset h0 htJ)).intervalIntegrable
  have hdt := deriv_time_selfLimit_integral_on h𝒳_open hJ_open hJ_conv h0 hG_cd hx htJ
  have hdx : fderiv ℝ (fun y ↦ ∫ s in (0 : ℝ)..t, G y t s) x (f x t) =
      ∫ s in (0 : ℝ)..t, fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (f x t, (0 : ℝ)) := by
    have hsp := hasFDerivAt_space_selfLimit_integral_on h𝒳_open hJ_conv h0 hG_cd hx htJ
    have hfd_y : ∀ s ∈ J, fderiv ℝ (fun y ↦ G y t s) x =
        (fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t)).comp
          (ContinuousLinearMap.inl ℝ E ℝ) := fun s hs ↦ by
      have hGs : DifferentiableAt ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) :=
        ((hG_cd.contDiffAt (((h𝒳_open.prod hJ_open).prod hJ_open).mem_nhds
          ⟨⟨hx, htJ⟩, hs⟩)).comp (x, t)
          ((contDiff_fst.prodMk contDiff_snd).prodMk contDiff_const).contDiffAt).differentiableAt
          one_ne_zero
      have hx' : HasFDerivAt (fun y ↦ G y t s)
          ((fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t)).comp
            (ContinuousLinearMap.inl ℝ E ℝ)) x :=
        HasFDerivAt.comp (g := fun q : E × ℝ ↦ G q.1 q.2 s) (f := fun y : E ↦ (y, t)) x
          hGs.hasFDerivAt ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
      exact hx'.fderiv
    have hint_sp : IntervalIntegrable (fun s ↦ fderiv ℝ (fun y ↦ G y t s) x) volume 0 t :=
      ((((ContinuousLinearMap.compL ℝ E (E × ℝ) ℂ).flip
        (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp_continuousOn hfd_cont).congr
        hfd_y |>.mono (hJ_conv.ordConnected.uIcc_subset h0 htJ)).intervalIntegrable
    rw [hsp.fderiv, ContinuousLinearMap.intervalIntegral_apply hint_sp (f x t)]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [hfd_y s (hJ_conv.ordConnected.uIcc_subset h0 htJ hs)]; rfl
  have hcancel : ∀ s ∈ J,
      fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (0, (1 : ℝ)) +
        fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) (f x t, (0 : ℝ)) = 0 := by
    intro s hs
    let φs : E → ℂ := fun e ↦
      Complex.exp (-(lam idx.2) * (s : ℂ)) * (H (h e) s idx.1 : ℂ)
    have hφs_cd : ContDiff ℝ 1 φs := contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := idx.1)).comp
        (hH.comp (hh.prodMk contDiff_const))))
    have hX_pair : DifferentiableAt ℝ (fun q : E × ℝ ↦ X q.1 q.2 s) (x, t) :=
      ((hX_cd.contDiffAt ((h𝒳_open.prod (hJ_open.prod hJ_open)).mem_nhds
        ⟨hx, htJ, hs⟩)).comp (x, t)
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt).differentiableAt
        one_ne_zero
    have hcomp : fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2 s) (x, t) =
        (fderiv ℝ φs (X x t s)).comp (fderiv ℝ (fun q : E × ℝ ↦ X q.1 q.2 s) (x, t)) := by
      have hEq : (fun q : E × ℝ ↦ G q.1 q.2 s) = φs ∘ fun q : E × ℝ ↦ X q.1 q.2 s :=
        funext fun q ↦ by simp only [G, φs, Function.comp_apply, altOutputEvolution_apply]
      rw [hEq]
      exact ((hφs_cd.differentiable one_ne_zero (X x t s)).hasFDerivAt.comp (x, t)
        hX_pair.hasFDerivAt).fderiv
    have hpair : fderiv ℝ (fun q : E × ℝ ↦ X q.1 q.2 s) (x, t) (f x t, (1 : ℝ)) =
        deriv (fun τ ↦ X x τ s) t + fderiv ℝ (fun y ↦ X y t s) x (f x t) := by
      rw [show (f x t, (1 : ℝ)) = ((0 : E), (1 : ℝ)) + (f x t, (0 : ℝ)) by simp, map_add]
      congr 1
      · exact (HasFDerivAt.comp_hasDerivAt (l := fun q : E × ℝ ↦ X q.1 q.2 s)
          (f := fun τ ↦ (x, τ)) t hX_pair.hasFDerivAt
          ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv.symm
      · exact (HasFDerivAt.comp (g := fun q : E × ℝ ↦ X q.1 q.2 s)
          (f := fun y : E ↦ (y, t)) x hX_pair.hasFDerivAt
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).fderiv ▸ rfl
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
      ← map_add, show ((0 : E), (1 : ℝ)) + (f x t, (0 : ℝ)) = (f x t, (1 : ℝ)) by simp,
      hpair, hX.deriv_init_add_fderiv_eq_zero hf h𝒳_open hJ_open hJ_conv hx htJ hs, map_zero]
  rw [PiLp.add_apply, hdt_idx, hdx_idx, hdt, hdx, add_assoc,
    ← intervalIntegral.integral_add (hint_v (0, (1 : ℝ))) (hint_v (f x t, (0 : ℝ))),
    intervalIntegral.integral_congr fun s hs ↦
      hcancel s (hJ_conv.ordConnected.uIcc_subset h0 htJ hs),
    intervalIntegral.integral_zero]
  simp [G, altOutputEvolution_apply, hX.init hx htJ, complexPeboBeta_apply]

/-- `realPeboTransform` solves the PEBO PDE `∂φ/∂t + (∂φ/∂x) f = β(h(x), t)` on `𝒳 × [0, ∞)`
for `β = realPeboBeta lam H`, given a local `C¹` flow on `𝒳 × J` with `[0, ∞) ⊆ J`. -/
theorem realPeboTransform_solvesPeboPDE
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J) (lam : Fin m → ℂ) :
    SolvesPeboPDE f h (realPeboBeta lam H) (realPeboTransform lam h H X) 𝒳 := by
  let L := (complexToRealEquiv (Fin p × Fin m)).toContinuousLinearMap
  have hC := solvesPeboPDE_iff.1
    (complexPeboTransform_solvesPeboPDE hf hh hH h𝒳_open hJ_open hJ_conv hJ_nonneg hX lam)
  rw [solvesPeboPDE_iff]
  intro x hx t ht
  obtain ⟨hdiff, hpde⟩ := hC x hx t ht
  refine ⟨L.differentiableAt.comp (x, t) hdiff, ?_⟩
  have hdt : deriv (fun τ ↦ realPeboTransform lam h H X x τ) t =
      L (deriv (fun τ ↦ complexPeboTransform lam h H X x τ) t) :=
    (L.hasFDerivAt.comp_hasDerivAt t
      (HasFDerivAt.comp_hasDerivAt (l := fun q : E × ℝ ↦ complexPeboTransform lam h H X q.1 q.2)
        (f := fun τ ↦ (x, τ)) t hdiff.hasFDerivAt
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).differentiableAt.hasDerivAt).deriv
  have hdx : fderiv ℝ (fun y ↦ realPeboTransform lam h H X y t) x (f x t) =
      L (fderiv ℝ (fun y ↦ complexPeboTransform lam h H X y t) x (f x t)) :=
    congrArg (fun M : E →L[ℝ] _ ↦ M (f x t))
      (L.hasFDerivAt.comp x
        (HasFDerivAt.comp (g := fun q : E × ℝ ↦ complexPeboTransform lam h H X q.1 q.2)
          (f := fun y : E ↦ (y, t)) x hdiff.hasFDerivAt
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).differentiableAt.hasFDerivAt).fderiv
  rw [hdt, hdx, ← map_add, hpde]
  rfl

end ComplexPeboRegularity

/-! ### Part 6: Proposition 2 — Generic Injectivity of `φ(·, t)` and `T(·, t)` -/

section Proposition2

/-- Condition 1 (`H(·, t)` injective for all `t ≥ 0`) preserves backward distinguishability
(Proposition 2 proof, `arXiv:2603.09076` (v2) Section 3.2). -/
theorem backwardDistinguishable_altOutput {E F : Type*}
    {h : E → F} {H : F → ℝ → F} {X : E → ℝ → ℝ → E} {𝒳 : Set E} {tStar : ℝ}
    (hbd : IsBackwardDistinguishable h X 𝒳 tStar)
    (hH_inj : ∀ s ≥ (0 : ℝ), Function.Injective (fun y ↦ H y s)) :
    ∀ t ≥ tStar, ∀ xₐ ∈ 𝒳, ∀ x_b ∈ 𝒳,
      (∀ s ∈ Icc (t - tStar) t,
        altOutputEvolution h H X xₐ t s = altOutputEvolution h H X x_b t s) →
      xₐ = x_b := by
  intro t ht xₐ hxₐ x_b hx_b heq
  refine (isBackwardDistinguishable_iff.1 hbd) t ht xₐ hxₐ x_b hx_b fun s hs ↦ ?_
  have hs0 : 0 ≤ s := by linarith [hs.1, ht]
  have h1 := heq s hs
  rw [altOutputEvolution_apply, altOutputEvolution_apply] at h1
  rw [outputEvolution_apply, outputEvolution_apply]
  exact hH_inj s hs0 h1

/-- **Proposition 2 (Injectivity of `φ(x, t)`, general state space with `finrank ℝ E ≤ n`)**:
Under `C¹` dynamics `f`, `C¹` output `h`, `C¹` auxiliary map `H` satisfying `H(·, s)` injective for
all `s ≥ 0`, local flow `X` on `𝒳 × J` (with `𝒳` open, `J` open and convex, and `[0, ∞) ⊆ J`),
and backward distinguishability on `𝒳` over `[0, tStar]` (`0 < tStar`), there exists a
zero-Lebesgue-measure set `ℰ ⊂ ℂ^{n+1}` such that for every `λ ∈ ℂ_{<0}^{n+1} \ ℰ` and every
`t ≥ tStar`, `complexPeboTransform λ h H X (·, t)` is injective on `𝒳`. -/
theorem prop2_peboTransform_injective_of_injective {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n p : ℕ} (hdim : Module.finrank ℝ E ≤ n)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {J : Set ℝ} {tStar : ℝ}
    (htStar : 0 < tStar)
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (hbd : IsBackwardDistinguishable h X 𝒳 tStar)
    (hH_inj : ∀ s ≥ (0 : ℝ), Function.Injective (fun y ↦ H y s)) :
    ∃ ℰ : Set (Fin (n + 1) → ℂ), volume ℰ = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ, ∀ t ≥ tStar,
        Set.InjOn (fun x ↦ complexPeboTransform lam h H X x t) 𝒳 := by
  let P := E × E × ℝ
  let U : Set P := {u | u.1 ∈ 𝒳 ∧ u.2.1 ∈ 𝒳 ∧ u.1 ≠ u.2.1 ∧ tStar ≤ u.2.2}
  let Ω : Set P := 𝒳 ×ˢ (𝒳 ×ˢ J)
  have hΩ_open : IsOpen Ω := h𝒳_open.prod (h𝒳_open.prod hJ_open)
  have h0 : (0 : ℝ) ∈ J := hJ_nonneg le_rfl
  have hU_sub : U ⊆ Ω := fun _ hu ↦ ⟨hu.1, hu.2.1, hJ_nonneg (le_trans htStar.le hu.2.2.2)⟩
  let ΔY : P → ℝ → EuclideanSpace ℝ (Fin p) := fun u s ↦
    altOutputEvolution h H X u.1 u.2.2 s - altOutputEvolution h H X u.2.1 u.2.2 s
  let G : ℕ → P → ℂ → Fin p → ℂ := fun r u z i ↦
    ∫ s in (0 : ℝ)..u.2.2, (-(s : ℂ)) ^ r * Complex.exp (-z * (s : ℂ)) * (ΔY u s i : ℂ)
  have hY_cd := altOutputEvolution_contDiffOn (k := 0) hf hh hH h𝒳_open hJ_open hJ_conv hX
  have hΔY_cd : ContDiffOn ℝ 1 (fun q : P × ℝ ↦ ΔY q.1 q.2) (Ω ×ˢ J) :=
    (hY_cd.comp (((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd).contDiffOn
      (by rintro ⟨⟨x₁, _, t⟩, s⟩ ⟨⟨hx₁, _, ht⟩, hs⟩; exact ⟨⟨hx₁, ht⟩, hs⟩)).sub
      (hY_cd.comp (((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd).contDiffOn
        (by rintro ⟨⟨_, x₂, t⟩, s⟩ ⟨⟨_, hx₂, ht⟩, hs⟩; exact ⟨⟨hx₂, ht⟩, hs⟩))
  have hG_cd : ∀ r : ℕ, ∀ i : Fin p,
      ContDiffOn ℝ 1 (fun q : P × ℂ ↦ G r q.1 q.2 i) (Ω ×ˢ Set.univ) := fun r i ↦ by
    let F : (P × ℂ) → ℝ → ℂ := fun q s ↦
      (-(s : ℂ)) ^ r * Complex.exp (-q.2 * (s : ℂ)) * (ΔY q.1 s i : ℂ)
    have hF_cd : ContDiffOn ℝ 1 (fun w : (P × ℂ) × ℝ ↦ F w.1 w.2) ((Ω ×ˢ Set.univ) ×ˢ J) :=
      ((((Complex.ofRealCLM.contDiff.comp contDiff_snd).neg.pow r).contDiffOn.mul
        (Complex.contDiff_exp.comp ((contDiff_snd.comp contDiff_fst).neg.mul
          (Complex.ofRealCLM.contDiff.comp contDiff_snd))).contDiffOn).mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := i)).comp_contDiffOn
            (hΔY_cd.comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
              (s := (Ω ×ˢ Set.univ) ×ˢ J)) fun _ hw ↦ ⟨hw.1.1, hw.2⟩))))
    have hprim : ContDiffOn ℝ 1 (fun q : ℝ × (P × ℂ) ↦ ∫ s in (0 : ℝ)..q.1, F q.2 s)
        (J ×ˢ (Ω ×ˢ Set.univ)) :=
      contDiffOn_parametric_primitive_of_contDiffOn (hΩ_open.prod isOpen_univ) hJ_open
        hJ_conv h0 (G := F) hF_cd
    have hmap_cd : ContDiffOn ℝ 1 (fun q : P × ℂ ↦ (q.1.2.2, q)) (Ω ×ˢ Set.univ) :=
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_id).contDiffOn
    exact hprim.comp hmap_cd fun _ hq ↦ ⟨hq.1.2.2, hq⟩
  have hΔY_cont : ∀ u ∈ Ω, ∀ i : Fin p,
      ContinuousOn (fun s ↦ (ΔY u s i : ℂ)) (Set.uIcc 0 u.2.2) := fun u hu i ↦
    (Complex.continuous_ofReal.comp_continuousOn
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn
        (hΔY_cd.continuousOn.comp ((continuous_const (y := u)).prodMk continuous_id).continuousOn
          fun _ hs ↦ ⟨hu, hs⟩))).mono (hJ_conv.ordConnected.uIcc_subset h0 hu.2.2)
  have hG_deriv : ∀ r : ℕ, ∀ u ∈ Ω, ∀ z : ℂ, ∀ i : Fin p,
      HasDerivAt (fun w ↦ G r u w i) (G (r + 1) u z i) z := fun r u hu z i ↦
    hasDerivAt_integral_neg_pow_mul_exp_on (hΔY_cont u hu i) r z
  have hG_ne : ∀ u ∈ U, ∃ z : ℂ, ∃ i : Fin p, G 0 u z i ≠ 0 := by
    rintro ⟨xₐ, x_b, t⟩ ⟨hxₐ, hx_b, hne, ht⟩
    by_contra hall; push Not at hall
    have ht0 : 0 < t := lt_of_lt_of_le htStar ht
    have huΩ : (xₐ, x_b, t) ∈ Ω := ⟨hxₐ, hx_b, hJ_nonneg ht0.le⟩
    have hΔY_zero : ∀ s ∈ Icc (0 : ℝ) t, ΔY (xₐ, x_b, t) s = 0 := fun s hs ↦ by
      ext i
      exact eq_zero_of_forall_integral_exp_mul_eq_zero ht0
        (((PiLp.continuous_apply 2 _ i).comp_continuousOn
          (hΔY_cd.continuousOn.comp
            ((continuous_const (y := (xₐ, x_b, t))).prodMk continuous_id).continuousOn
            fun _ hs' ↦ ⟨huΩ, hs'⟩)).mono fun _ hs' ↦ hJ_nonneg hs'.1)
        (fun z ↦ by simpa [G] using hall z i) s hs
    exact hne (backwardDistinguishable_altOutput hbd hH_inj t ht xₐ hxₐ x_b hx_b fun s hs ↦
      sub_eq_zero.1 (hΔY_zero s ⟨by linarith [hs.1, ht], hs.2⟩))
  have hdimP : Module.finrank ℝ P < 2 * (n + 1) := by
    simp only [P, Module.finrank_prod, Module.finrank_self]; omega
  refine ⟨{lam : Fin (n + 1) → ℂ | ∃ u ∈ U, ∀ j : Fin (n + 1), ∀ i : Fin p, G 0 u (lam j) i = 0},
    volume_bad_param_set_eq_zero_on hdimP hΩ_open hU_sub G hG_cd hG_deriv hG_ne, ?_⟩
  intro lam hlam t ht xₐ hxₐ x_b hx_b heq
  by_contra hne
  refine hlam.2 ⟨(xₐ, x_b, t), ⟨hxₐ, hx_b, hne, ht⟩, fun j i ↦ ?_⟩
  have hk := congrArg (fun v : EuclideanSpace ℂ (Fin p × Fin (n + 1)) ↦ v (i, j)) heq
  rw [complexPeboTransform_eq_integral, complexPeboTransform_eq_integral] at hk
  have htJ : t ∈ J := hJ_nonneg (le_trans htStar.le ht)
  have hcont_Y : ∀ x ∈ 𝒳, ContinuousOn (fun s : ℝ ↦
      Complex.exp (-(lam j) * (s : ℂ)) * (altOutputEvolution h H X x t s i : ℂ))
      (Set.uIcc 0 t) := fun x hx ↦
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      ((Complex.continuous_ofReal.comp_continuousOn ((PiLp.continuous_apply 2 _ i).comp_continuousOn
        (hY_cd.continuousOn.comp ((continuous_const (y := (x, t))).prodMk
          continuous_id).continuousOn fun _ hs ↦ ⟨⟨hx, htJ⟩, hs⟩))).mono
        (hJ_conv.ordConnected.uIcc_subset h0 htJ))
  have hsub : G 0 (xₐ, x_b, t) (lam j) i =
      (∫ s in (0 : ℝ)..t, Complex.exp (-(lam j) * (s : ℂ)) *
        (altOutputEvolution h H X xₐ t s i : ℂ)) -
      (∫ s in (0 : ℝ)..t, Complex.exp (-(lam j) * (s : ℂ)) *
        (altOutputEvolution h H X x_b t s i : ℂ)) := by
    rw [← intervalIntegral.integral_sub (hcont_Y xₐ hxₐ).intervalIntegrable
      (hcont_Y x_b hx_b).intervalIntegrable]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      simp only [ΔY, pow_zero, one_mul, PiLp.sub_apply, Complex.ofReal_sub, mul_sub]
  rw [hsub, hk, sub_self]

/-- **Proposition 2 (`prop:2`, Injectivity of `φ(x, t)`)**: Under Condition 1 (`IsDiffeoOutput H`),
backward distinguishability on `𝒳` over `[0, tStar]` (`0 < tStar`), and `C¹` dynamics/outputs on
`ℝ^n` (`finrank ℝ E ≤ n`) with local flow `IsFlowOn f X 𝒳 J` (`[0, ∞) ⊆ J`), there exists a
zero-Lebesgue-measure set `ℰ ⊂ ℂ^{n+1}` such that for all `λ ∈ ℂ_{<0}^{n+1} \ ℰ` and all
`t ≥ tStar`, `complexPeboTransform λ h H X (·, t)` is injective on `𝒳`. -/
theorem prop2_peboTransform_injective {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n p : ℕ} (hdim : Module.finrank ℝ E ≤ n)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {J : Set ℝ} {tStar : ℝ}
    (htStar : 0 < tStar)
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (hbd : IsBackwardDistinguishable h X 𝒳 tStar)
    (hH_diffeo : IsDiffeoOutput H) :
    ∃ ℰ : Set (Fin (n + 1) → ℂ), volume ℰ = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ, ∀ t ≥ tStar,
        Set.InjOn (fun x ↦ complexPeboTransform lam h H X x t) 𝒳 :=
  prop2_peboTransform_injective_of_injective hdim htStar hf hh hH h𝒳_open hJ_open hJ_conv
    hJ_nonneg hX hbd (fun _ hs ↦ hH_diffeo.injective hs)

/-- **Proposition 2 (KKL form)**: Generic injectivity of `complexKKLTransform λ h H X (·, t)` on
`𝒳` for all `t ≥ tStar` and almost every `λ ∈ ℂ_{<0}^{n+1}`. -/
theorem prop2_kklTransform_injective {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n p : ℕ} (hdim : Module.finrank ℝ E ≤ n)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {J : Set ℝ} {tStar : ℝ}
    (htStar : 0 < tStar)
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (hbd : IsBackwardDistinguishable h X 𝒳 tStar)
    (hH_diffeo : IsDiffeoOutput H) :
    ∃ ℰ : Set (Fin (n + 1) → ℂ), volume ℰ = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ, ∀ t ≥ tStar,
        Set.InjOn (fun x ↦ complexKKLTransform lam h H X x t) 𝒳 := by
  obtain ⟨ℰ, hℰ, hinj⟩ := prop2_peboTransform_injective hdim htStar hf hh hH h𝒳_open hJ_open
    hJ_conv hJ_nonneg hX hbd hH_diffeo
  exact ⟨ℰ, hℰ, fun lam hlam t ht ↦
    (complexPeboTransform_injOn_iff_kkl lam h H X 𝒳 t).1 (hinj lam hlam t ht)⟩

/-- **Proposition 2 (Real Euclidean form)**: Generic injectivity of
`realPeboTransform λ h H X (·, t)` on `𝒳` for all `t ≥ tStar` and almost every
`λ ∈ ℂ_{<0}^{n+1}`. -/
theorem prop2_realPeboTransform_injective {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n p : ℕ} (hdim : Module.finrank ℝ E ≤ n)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {𝒳 : Set E} {J : Set ℝ} {tStar : ℝ}
    (htStar : 0 < tStar)
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (hbd : IsBackwardDistinguishable h X 𝒳 tStar)
    (hH_diffeo : IsDiffeoOutput H) :
    ∃ ℰ : Set (Fin (n + 1) → ℂ), volume ℰ = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ, ∀ t ≥ tStar,
        Set.InjOn (fun x ↦ realPeboTransform lam h H X x t) 𝒳 := by
  obtain ⟨ℰ, hℰ, hinj⟩ := prop2_peboTransform_injective hdim htStar hf hh hH h𝒳_open hJ_open
    hJ_conv hJ_nonneg hX hbd hH_diffeo
  exact ⟨ℰ, hℰ, fun lam hlam t ht ↦
    (realPeboTransform_injOn_iff lam h H X 𝒳 t).2 (hinj lam hlam t ht)⟩

end Proposition2

end Papers.arxiv_2603_09076

end
