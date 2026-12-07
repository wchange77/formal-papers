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
public import Papers.arxiv_2603_09076.Appendix
public import Papers.arxiv_2603_09076.Defs
public import Papers.arxiv_2603_09076.LeftInvertibility
public import Papers.arxiv_2603_09076.PDESolvability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Jacobians and Generic Variational Immersion of PEBO Transformations

Spatial Fréchet derivative formulas for the complex and real block-diagonal KKL and PEBO
transformations of Eq. (12), together with general finite-horizon Bernard–Andrieu generic
injectivity and variational generic immersion theorems localized to local flows `IsFlowOn f X U J`
and variational solutions `IsVariationalSolutionOn` (used in Sections 4.1, 4.3, and Appendix A of
`arXiv:2603.09076` (v2)).

## Main declarations

- `fderiv_altOutputEvolution_apply`: chain rule for `(∂Y_a/∂x)(x, t; s) δx` on `U × J × J`.
- `fderiv_complexPeboTransform_apply`, `fderiv_complexKKLTransform_apply`,
  `fderiv_complexKKLTransform_eq_variational`: exact integral representations of the spatial
  Jacobians `∂φ/∂x` and `∂T/∂x` on `U × J` (Appendix A `sec:app_a` / Eq. (29) `eq:Tbar_tc` and
  `prop:id` Step 1 via Appendix Lemma 3).
- `fderiv_realPeboTransform_injective_iff`, `fderiv_complexPeboTransform_injective_iff_kkl`:
  equivalence of spatial immersion across complex/real PEBO and KKL coordinates on `U × J`.
- `variational_complexPeboTransform_immersion_of_set`,
  `variational_realPeboTransform_immersion_of_set`: Bernard–Andrieu generic immersion theorem
  producing a zero-Lebesgue-measure exceptional set `ℰ_v ⊂ ℂ^{n+1}` for any set `S_xt ⊆ U × J` of
  `(x, t)` pairs with `t > 0` having finite-horizon infinitesimal distinguishability on `[0, t]`.
- `peboTransform_injective_of_set`, `realPeboTransform_injective_of_set`: finite-horizon
  generic injectivity over any positive time subset `I ⊆ J ∩ (0, ∞)` and state subset `S ⊆ U`.

## Source correspondence

Corresponds to Section 4.1 (`prop:global_id`), Section 4.3 (Step 1 of `prop:id`), and Appendix A
(`sec:app_a`, Eq. (29)) of `arXiv:2603.09076` (v2).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_09076

open MeasureTheory Set Filter Topology
open scoped Interval

section SpatialJacobians

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p m : ℕ}

private lemma altOutputEvolution_contDiffOn_local {k : ℕ}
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

/-- Chain rule for the spatial Fréchet derivative of the alternative output evolution
`Y_a(x, t; s) = H(h(X(x, t; s)), s)` on `U × J × J`. -/
theorem fderiv_altOutputEvolution_apply
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hX : IsFlowOn f X U J) {x : E} (hx : x ∈ U) (δx : E) {t s : ℝ}
    (ht : t ∈ J) (hs : s ∈ J) :
    fderiv ℝ (fun y ↦ altOutputEvolution h H X y t s) x δx =
      fderiv ℝ (fun u ↦ H u s) (h (X x t s))
        (fderiv ℝ h (X x t s) (fderiv ℝ (fun y ↦ X y t s) x δx)) := by
  have hX_cd : ContDiffOn ℝ 1 (fun q : E × ℝ × ℝ ↦ X q.1 q.2.1 q.2.2) (U ×ˢ J ×ˢ J) :=
    hX.contDiffOn (k := 0) hf hU_open hJ_open hJ_conv
  have hX_at : ContDiffAt ℝ 1 (fun q : E × ℝ × ℝ ↦ X q.1 q.2.1 q.2.2) (x, t, s) :=
    hX_cd.contDiffAt ((hU_open.prod (hJ_open.prod hJ_open)).mem_nhds ⟨hx, ht, hs⟩)
  have hX_da : DifferentiableAt ℝ (fun y : E ↦ X y t s) x :=
    (hX_at.comp x (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)).contDiffAt
      ).differentiableAt one_ne_zero
  have hX_diff : HasFDerivAt (fun y : E ↦ X y t s) (fderiv ℝ (fun y ↦ X y t s) x) x :=
    hX_da.hasFDerivAt
  have hHs_cd : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin p) ↦ H u s) :=
    hH.comp (contDiff_id.prodMk contDiff_const)
  have hh_diff : HasFDerivAt h (fderiv ℝ h (X x t s)) (X x t s) :=
    (hh.differentiable one_ne_zero (X x t s)).hasFDerivAt
  have hH_diff : HasFDerivAt (fun u ↦ H u s)
      (fderiv ℝ (fun u ↦ H u s) (h (X x t s))) (h (X x t s)) :=
    (hHs_cd.differentiable one_ne_zero (h (X x t s))).hasFDerivAt
  have hcomp := hH_diff.comp x (hh_diff.comp x hX_diff)
  have hEq : (fun y ↦ altOutputEvolution h H X y t s) =
      (fun u ↦ H u s) ∘ h ∘ fun y ↦ X y t s :=
    funext fun y ↦ altOutputEvolution_apply h H X y t s
  rw [hEq, hcomp.fderiv]
  rfl

/-- Exact integral formula for the spatial Fréchet derivative of `complexPeboTransform`:
`(∂φ/∂x)(x, t) δx = ∫₀ᵗ exp(-λ_j s) (∂Y_a/∂x)(x, t; s)_i δx ds` (Appendix A / `prop:id` Step 1).
-/
theorem fderiv_complexPeboTransform_apply
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J) (lam : Fin m → ℂ)
    {x : E} (hx : x ∈ U) (δx : E) {t : ℝ} (ht : t ∈ J) (idx : Fin p × Fin m) :
    (fderiv ℝ (fun y ↦ complexPeboTransform lam h H X y t) x δx) idx =
      ∫ s in (0 : ℝ)..t,
        Complex.exp (-(lam idx.2) * (s : ℂ)) *
          (fderiv ℝ (fun y ↦ altOutputEvolution h H X y t s) x δx idx.1 : ℂ) := by
  have hφ_cd := complexPeboTransform_contDiff (k := 0) hf hh hH hU_open hJ_open hJ_conv h0 hX lam
  have hY_cd := altOutputEvolution_contDiffOn_local (k := 0) hf hh hH hU_open hJ_open hJ_conv hX
  let G : E → ℝ → ℝ → ℂ := fun y τ s ↦
    Complex.exp (-(lam idx.2) * (s : ℂ)) * (altOutputEvolution h H X y τ s idx.1 : ℂ)
  have hG_cd : ContDiffOn ℝ 1 (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((U ×ˢ J) ×ˢ J) :=
    (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).contDiffOn.mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := idx.1)).comp_contDiffOn hY_cd))
  let proj : EuclideanSpace ℂ (Fin p × Fin m) →L[ℝ] ℂ :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin p × Fin m ↦ ℂ) idx).restrictScalars ℝ
  have hdx_idx : (fderiv ℝ (fun y ↦ complexPeboTransform lam h H X y t) x δx) idx =
      fderiv ℝ (fun y ↦ ∫ s in (0 : ℝ)..t, G y t s) x δx := by
    have hφ_at : DifferentiableAt ℝ
        (fun q : E × ℝ ↦ complexPeboTransform lam h H X q.1 q.2) (x, t) :=
      (hφ_cd.differentiableOn one_ne_zero).differentiableAt
        ((hU_open.prod hJ_open).mem_nhds ⟨hx, ht⟩)
    have hy : DifferentiableAt ℝ (fun y ↦ complexPeboTransform lam h H X y t) x :=
      (HasFDerivAt.comp (g := fun q : E × ℝ ↦ complexPeboTransform lam h H X q.1 q.2)
        (f := fun y : E ↦ (y, t)) x hφ_at.hasFDerivAt
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).differentiableAt
    have hcomp := proj.hasFDerivAt.comp x hy.hasFDerivAt
    have hfun : proj ∘ (fun y ↦ complexPeboTransform lam h H X y t) =
        fun y ↦ ∫ s in (0 : ℝ)..t, G y t s :=
      funext fun y ↦ complexPeboTransform_eq_integral lam h H X y t idx
    rw [hfun] at hcomp
    exact (congrArg (fun L : E →L[ℝ] ℂ ↦ L δx) hcomp.fderiv).symm
  have hsp := hasFDerivAt_space_selfLimit_integral_on hU_open hJ_conv h0 hG_cd hx ht
  have hint_sp : IntervalIntegrable (fun s ↦ fderiv ℝ (fun y ↦ G y t s) x) volume 0 t := by
    let incl : E →L[ℝ] (E × ℝ) × ℝ :=
      ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)).prod (0 : E →L[ℝ] ℝ)
    have hfd_cont : ContinuousOn (fun s ↦ fderiv ℝ (fun y ↦ G y t s) x) J := by
      have hcomp_cont : Continuous ((ContinuousLinearMap.compL ℝ E ((E × ℝ) × ℝ) ℂ).flip incl) :=
        ((ContinuousLinearMap.compL ℝ E ((E × ℝ) × ℝ) ℂ).flip incl).continuous
      refine (hcomp_cont.comp_continuousOn
        ((hG_cd.continuousOn_fderiv_of_isOpen ((hU_open.prod hJ_open).prod hJ_open) le_rfl).comp
          ((continuous_const (y := (x, t))).prodMk continuous_id).continuousOn
          fun _ hs ↦ ⟨⟨hx, ht⟩, hs⟩)).congr fun s hs ↦ ?_
      have hG_at : DifferentiableAt ℝ (fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((x, t), s) :=
        (hG_cd.contDiffAt (((hU_open.prod hJ_open).prod hJ_open).mem_nhds
          ⟨⟨hx, ht⟩, hs⟩)).differentiableAt one_ne_zero
      exact (HasFDerivAt.comp (g := fun q : (E × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)
        (f := fun y : E ↦ ((y, t), s)) x hG_at.hasFDerivAt
        (((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)).prodMk
          (hasFDerivAt_const s x))).fderiv
    exact (hfd_cont.mono (hJ_conv.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
  rw [hdx_idx, hsp.fderiv, ContinuousLinearMap.intervalIntegral_apply hint_sp δx]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hsJ : s ∈ J := hJ_conv.ordConnected.uIcc_subset h0 ht hs
  have hY_at : ContDiffAt ℝ 1
      (fun q : (E × ℝ) × ℝ ↦ altOutputEvolution h H X q.1.1 q.1.2 q.2) ((x, t), s) :=
    hY_cd.contDiffAt (((hU_open.prod hJ_open).prod hJ_open).mem_nhds ⟨⟨hx, ht⟩, hsJ⟩)
  have hY_diff : DifferentiableAt ℝ (fun y ↦ altOutputEvolution h H X y t s) x :=
    (hY_at.comp x ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffAt
      ).differentiableAt one_ne_zero
  let eval : EuclideanSpace ℝ (Fin p) →L[ℝ] ℂ :=
    ((Complex.exp (-(lam idx.2) * (s : ℂ))) • (1 : ℂ →L[ℝ] ℂ)).comp
      (Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p ↦ ℝ) idx.1))
  have hG_eq : (fun y ↦ G y t s) = eval ∘ fun y ↦ altOutputEvolution h H X y t s :=
    funext fun y ↦ by simp [G, eval]
  rw [hG_eq, (eval.hasFDerivAt.comp x hY_diff.hasFDerivAt).fderiv]
  simp [eval]

/-- Exact integral formula for the spatial Fréchet derivative of `complexKKLTransform`:
`(∂T/∂x)(x, t) δx = ∫₀ᵗ exp(λ_j (t - s)) (∂Y_a/∂x)(x, t; s)_i δx ds` (`prop:id` Step 1). -/
theorem fderiv_complexKKLTransform_apply
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J) (lam : Fin m → ℂ)
    {x : E} (hx : x ∈ U) (δx : E) {t : ℝ} (ht : t ∈ J) (idx : Fin p × Fin m) :
    (fderiv ℝ (fun y ↦ complexKKLTransform lam h H X y t) x δx) idx =
      ∫ s in (0 : ℝ)..t,
        Complex.exp (lam idx.2 * ((t - s : ℝ) : ℂ)) *
          (fderiv ℝ (fun y ↦ altOutputEvolution h H X y t s) x δx idx.1 : ℂ) := by
  let scale : EuclideanSpace ℂ (Fin p × Fin m) →L[ℝ] EuclideanSpace ℂ (Fin p × Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p × Fin m ↦ ℂ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin p × Fin m ↦
        (Complex.exp (lam k.2 * (t : ℂ)) • (1 : ℂ →L[ℝ] ℂ)).comp
          ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin p × Fin m ↦ ℂ) k).restrictScalars ℝ))
  have hT_eq : (fun y ↦ complexKKLTransform lam h H X y t) =
      scale ∘ fun y ↦ complexPeboTransform lam h H X y t := by
    funext y; ext k
    simp only [Function.comp_apply, scale, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.pi_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
      ContinuousLinearMap.coe_restrictScalars', PiLp.proj_apply,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearEquiv.coe_coe,
      complexPeboTransform_apply]
    rw [← mul_assoc, ← Complex.exp_add]
    have h0' : lam k.2 * (t : ℂ) + -lam k.2 * (t : ℂ) = 0 := by ring
    rw [h0', Complex.exp_zero, one_mul]
  have hφ_cd := complexPeboTransform_contDiff (k := 0) hf hh hH hU_open hJ_open hJ_conv h0 hX lam
  have hφ_diff : DifferentiableAt ℝ (fun y ↦ complexPeboTransform lam h H X y t) x :=
    ((hφ_cd.contDiffAt ((hU_open.prod hJ_open).mem_nhds ⟨hx, ht⟩)).comp x
      (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt one_ne_zero
  rw [hT_eq, (scale.hasFDerivAt.comp x hφ_diff.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, scale, ContinuousLinearMap.pi_apply, smul_apply,
    one_apply_eq_self, smul_eq_mul, ContinuousLinearMap.coe_restrictScalars', PiLp.proj_apply,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearEquiv.coe_coe]
  rw [fderiv_complexPeboTransform_apply hf hh hH hU_open hJ_open hJ_conv h0 hX lam hx δx ht idx,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Identification of the variational KKL map `T̄(δx, x, t)` (Eq. (29) `eq:Tbar_tc`, `prop:id`
Step 1) with `(∂T/∂x)(x, t) δx` via localized Appendix Lemma 3
(`variational_solutionOn_apply_eq_fderiv_flow`). -/
theorem fderiv_complexKKLTransform_eq_variational
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J) (lam : Fin m → ℂ) {x δx : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J)
    {δX : ℝ → E} (hδX : IsVariationalSolutionOn f X x δx t J δX) (idx : Fin p × Fin m) :
    (fderiv ℝ (fun y ↦ complexKKLTransform lam h H X y t) x δx) idx =
      ∫ s in (0 : ℝ)..t,
        Complex.exp (lam idx.2 * ((t - s : ℝ) : ℂ)) *
          (fderiv ℝ (fun u ↦ H u s) (h (X x t s))
            (fderiv ℝ h (X x t s) (δX s)) idx.1 : ℂ) := by
  rw [fderiv_complexKKLTransform_apply hf hh hH hU_open hJ_open hJ_conv h0 hX lam hx δx ht idx]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hsJ : s ∈ J := hJ_conv.ordConnected.uIcc_subset h0 ht hs
  rw [fderiv_altOutputEvolution_apply hf hh hH hU_open hJ_open hJ_conv hX hx δx ht hsJ,
    variational_solutionOn_apply_eq_fderiv_flow hf hX hU_open hJ_open hJ_conv hx ht hδX hsJ]

/-- Spatial Fréchet derivative of `realPeboTransform` equals `complexToRealEquiv` composed with the
spatial Fréchet derivative of `complexPeboTransform`. -/
theorem fderiv_realPeboTransform_eq
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J) (lam : Fin m → ℂ) {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) :
    fderiv ℝ (fun y ↦ realPeboTransform lam h H X y t) x =
      (complexToRealEquiv (Fin p × Fin m)).toContinuousLinearMap.comp
        (fderiv ℝ (fun y ↦ complexPeboTransform lam h H X y t) x) := by
  have hφ_cd := complexPeboTransform_contDiff (k := 0) hf hh hH hU_open hJ_open hJ_conv h0 hX lam
  have hφ_diff : DifferentiableAt ℝ (fun y ↦ complexPeboTransform lam h H X y t) x :=
    ((hφ_cd.contDiffAt ((hU_open.prod hJ_open).mem_nhds ⟨hx, ht⟩)).comp x
      (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt one_ne_zero
  have hEq : (fun y ↦ realPeboTransform lam h H X y t) =
      (complexToRealEquiv (Fin p × Fin m)).toContinuousLinearMap ∘
        fun y ↦ complexPeboTransform lam h H X y t :=
    funext fun y ↦ realPeboTransform_def lam h H X y t
  rw [hEq, ((complexToRealEquiv (Fin p × Fin m)).toContinuousLinearMap.hasFDerivAt.comp x
    hφ_diff.hasFDerivAt).fderiv]

/-- Immersion equivalence between `realPeboTransform` and `complexPeboTransform`. -/
theorem fderiv_realPeboTransform_injective_iff
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J) (lam : Fin m → ℂ) {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) :
    Function.Injective (fderiv ℝ (fun y ↦ realPeboTransform lam h H X y t) x) ↔
      Function.Injective (fderiv ℝ (fun y ↦ complexPeboTransform lam h H X y t) x) := by
  rw [fderiv_realPeboTransform_eq hf hh hH hU_open hJ_open hJ_conv h0 hX lam hx ht]
  constructor
  · intro hinj u v huv
    exact hinj (by simp [huv])
  · intro hinj u v huv
    exact hinj ((complexToRealEquiv (Fin p × Fin m)).injective huv)

/-- Immersion equivalence between `complexPeboTransform` and `complexKKLTransform` (since
`exp(-λ_j t) ≠ 0` for all finite `t`). -/
theorem fderiv_complexPeboTransform_injective_iff_kkl
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J) (lam : Fin m → ℂ) {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) :
    Function.Injective (fderiv ℝ (fun y ↦ complexPeboTransform lam h H X y t) x) ↔
      Function.Injective (fderiv ℝ (fun y ↦ complexKKLTransform lam h H X y t) x) := by
  have hrel : ∀ δx : E, ∀ idx : Fin p × Fin m,
      (fderiv ℝ (fun y ↦ complexKKLTransform lam h H X y t) x δx) idx =
        Complex.exp (lam idx.2 * (t : ℂ)) *
          (fderiv ℝ (fun y ↦ complexPeboTransform lam h H X y t) x δx) idx := by
    intro δx idx
    rw [fderiv_complexKKLTransform_apply hf hh hH hU_open hJ_open hJ_conv h0 hX lam hx δx ht idx,
      fderiv_complexPeboTransform_apply hf hh hH hU_open hJ_open hJ_conv h0 hX lam hx δx ht idx,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  constructor <;> intro hinj u v huv
  · refine hinj ?_; ext idx
    have hk := congrArg (fun w : EuclideanSpace ℂ (Fin p × Fin m) ↦ w idx) huv
    rw [hrel u idx, hrel v idx] at hk
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hk
  · refine hinj ?_; ext idx
    rw [hrel u idx, hrel v idx, congrArg (fun w : EuclideanSpace ℂ (Fin p × Fin m) ↦ w idx) huv]

end SpatialJacobians

section GenericVariationalImmersion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n p : ℕ}

/-- **Variational Bernard–Andrieu Generic Immersion Theorem**: For a `C²` system with local flow
`X` on `U × J × J` (`U`, `J` open, `J` convex, `0 ∈ J`), Condition 1 (`IsDiffeoOutput H`),
`finrank ℝ E ≤ n`, and any set `S_xt ⊆ U × J` of `(x, t)` pairs with `t > 0` where vanishing of
the variational output on `[0, t]` forces `δx = 0`, there exists a zero-Lebesgue-measure set
`ℰ_v ⊂ ℂ^{n+1}` such that for all `λ ∈ ℂ_{<0}^{n+1} \ ℰ_v` and all `(x, t) ∈ S_xt`,
`complexPeboTransform λ h H X (·, t)` is an immersion at `x`. -/
theorem variational_complexPeboTransform_immersion_of_set
    (hdim : Module.finrank ℝ E ≤ n)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ} (S_xt : Set (E × ℝ))
    (hpos : ∀ q ∈ S_xt, 0 < q.2)
    (hf : ContDiff ℝ 2 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 2 h)
    (hH : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J) (hS_sub : S_xt ⊆ U ×ˢ J)
    (hH_diffeo : IsDiffeoOutput H)
    (hdist : ∀ q ∈ S_xt, ∀ δx : E,
      (∀ s ∈ Icc (0 : ℝ) q.2,
        fderiv ℝ h (X q.1 q.2 s) (fderiv ℝ (fun y ↦ X y q.2 s) q.1 δx) = 0) →
      δx = 0) :
    ∃ ℰ_v : Set (Fin (n + 1) → ℂ), volume ℰ_v = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ_v, ∀ q ∈ S_xt,
        Function.Injective (fderiv ℝ (fun y ↦ complexPeboTransform lam h H X y q.2) q.1) := by
  have hf1 : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2) := hf.of_le (by norm_num)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hH1 : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2) :=
    hH.of_le (by norm_num)
  let P := E × E × ℝ
  let S_P : Set P := {u | (u.1, u.2.2) ∈ S_xt ∧ u.2.1 ≠ 0}
  let Ω : Set P := U ×ˢ (Set.univ ×ˢ J)
  have hΩ_open : IsOpen Ω := hU_open.prod (isOpen_univ.prod hJ_open)
  have hS_P_sub : S_P ⊆ Ω := fun _ hu ↦ ⟨(hS_sub hu.1).1, mem_univ _, (hS_sub hu.1).2⟩
  let DY : P → ℝ → EuclideanSpace ℝ (Fin p) := fun u s ↦
    fderiv ℝ (fun y ↦ altOutputEvolution h H X y u.2.2 s) u.1 u.2.1
  let G : ℕ → P → ℂ → Fin p → ℂ := fun r u z i ↦
    ∫ s in (0 : ℝ)..u.2.2, (-(s : ℂ)) ^ r * Complex.exp (-z * (s : ℂ)) * (DY u s i : ℂ)
  have hY_cd := altOutputEvolution_contDiffOn_local (k := 1) hf hh hH hU_open hJ_open hJ_conv hX
  have hDY_cd : ContDiffOn ℝ 1 (fun q : P × ℝ ↦ DY q.1 q.2) (Ω ×ˢ J) := by
    let incl : E →L[ℝ] (E × ℝ) × ℝ :=
      ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)).prod (0 : E →L[ℝ] ℝ)
    have hY_open : IsOpen ((U ×ˢ J) ×ˢ J) := (hU_open.prod hJ_open).prod hJ_open
    have hY_diff : ∀ w ∈ (U ×ˢ J) ×ˢ J,
        DifferentiableAt ℝ (fun r : (E × ℝ) × ℝ ↦ altOutputEvolution h H X r.1.1 r.1.2 r.2) w :=
      fun w hw ↦ (hY_cd.differentiableOn (by norm_num)).differentiableAt (hY_open.mem_nhds hw)
    have hfd_cd : ContDiffOn ℝ 1 (fun w : (E × ℝ) × ℝ ↦
        fderiv ℝ (fun r : (E × ℝ) × ℝ ↦ altOutputEvolution h H X r.1.1 r.1.2 r.2) w)
        ((U ×ˢ J) ×ˢ J) :=
      fun w hw ↦ ((hY_cd.contDiffAt (hY_open.mem_nhds hw)).fderiv_right (m := 1)
        (by norm_num)).contDiffWithinAt
    have hbase : ContDiff ℝ 1 (fun q : P × ℝ ↦ ((q.1.1, q.1.2.2), q.2)) :=
      ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd
    have hvec : ContDiff ℝ 1 (fun q : P × ℝ ↦ incl q.1.2.1) :=
      incl.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
    have hRHS_cd : ContDiffOn ℝ 1 (fun q : P × ℝ ↦
        fderiv ℝ (fun w : (E × ℝ) × ℝ ↦ altOutputEvolution h H X w.1.1 w.1.2 w.2)
          ((q.1.1, q.1.2.2), q.2) (incl q.1.2.1)) (Ω ×ˢ J) :=
      (hfd_cd.comp (hbase.contDiffOn (s := Ω ×ˢ J))
        fun _ hq ↦ ⟨⟨hq.1.1, hq.1.2.2⟩, hq.2⟩).clm_apply
        (hvec.contDiffOn (s := Ω ×ˢ J))
    refine hRHS_cd.congr fun ⟨⟨x, δx, t⟩, s⟩ ⟨⟨hxU, _, htJ⟩, hsJ⟩ ↦ ?_
    have hc := (HasFDerivAt.comp
      (g := fun w : (E × ℝ) × ℝ ↦ altOutputEvolution h H X w.1.1 w.1.2 w.2)
      (f := fun y : E ↦ ((y, t), s)) x
      (hY_diff ((x, t), s) ⟨⟨hxU, htJ⟩, hsJ⟩).hasFDerivAt
      (((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)).prodMk
        (hasFDerivAt_const s x))).fderiv
    exact congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin p) ↦ L δx) hc
  have hG_cd : ∀ r : ℕ, ∀ i : Fin p,
      ContDiffOn ℝ 1 (fun q : P × ℂ ↦ G r q.1 q.2 i) (Ω ×ˢ Set.univ) := fun r i ↦ by
    let F : (P × ℂ) → ℝ → ℂ := fun q s ↦
      (-(s : ℂ)) ^ r * Complex.exp (-q.2 * (s : ℂ)) * (DY q.1 s i : ℂ)
    have hF_cd : ContDiffOn ℝ 1 (fun w : (P × ℂ) × ℝ ↦ F w.1 w.2) ((Ω ×ˢ Set.univ) ×ˢ J) :=
      ((((Complex.ofRealCLM.contDiff.comp contDiff_snd).neg.pow r).contDiffOn.mul
        (Complex.contDiff_exp.comp ((contDiff_snd.comp contDiff_fst).neg.mul
          (Complex.ofRealCLM.contDiff.comp contDiff_snd))).contDiffOn).mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := i)).comp_contDiffOn
            (hDY_cd.comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
              (s := (Ω ×ˢ Set.univ) ×ˢ J)) fun _ hw ↦ ⟨hw.1.1, hw.2⟩))))
    have hprim : ContDiffOn ℝ 1 (fun q : ℝ × (P × ℂ) ↦ ∫ s in (0 : ℝ)..q.1, F q.2 s)
        (J ×ˢ (Ω ×ˢ Set.univ)) :=
      contDiffOn_parametric_primitive_of_contDiffOn (hΩ_open.prod isOpen_univ) hJ_open
        hJ_conv h0 (G := F) hF_cd
    have hmap_cd : ContDiffOn ℝ 1 (fun q : P × ℂ ↦ (q.1.2.2, q)) (Ω ×ˢ Set.univ) :=
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_id).contDiffOn
    exact hprim.comp hmap_cd fun _ hq ↦ ⟨hq.1.2.2, hq⟩
  have hDY_cont : ∀ u ∈ Ω, ∀ i : Fin p,
      ContinuousOn (fun s ↦ (DY u s i : ℂ)) (Set.uIcc 0 u.2.2) := fun u hu i ↦
    (Complex.continuous_ofReal.comp_continuousOn
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn
        (hDY_cd.continuousOn.comp ((continuous_const (y := u)).prodMk continuous_id).continuousOn
          fun _ hs ↦ ⟨hu, hs⟩))).mono (hJ_conv.ordConnected.uIcc_subset h0 hu.2.2)
  have hG_deriv : ∀ r : ℕ, ∀ u ∈ Ω, ∀ z : ℂ, ∀ i : Fin p,
      HasDerivAt (fun w ↦ G r u w i) (G (r + 1) u z i) z := fun r u hu z i ↦
    hasDerivAt_integral_neg_pow_mul_exp_on (hDY_cont u hu i) r z
  have hG_ne : ∀ u ∈ S_P, ∃ z : ℂ, ∃ i : Fin p, G 0 u z i ≠ 0 := by
    rintro ⟨x, δx, t⟩ ⟨hq_mem, hδx_ne⟩
    by_contra hall
    push Not at hall
    have hxU : x ∈ U := (hS_sub hq_mem).1
    have htJ : t ∈ J := (hS_sub hq_mem).2
    have huΩ : (x, δx, t) ∈ Ω := ⟨hxU, mem_univ _, htJ⟩
    have hIcc_J : Icc (0 : ℝ) t ⊆ J := hJ_conv.ordConnected.out h0 htJ
    have hDY_zero : ∀ s ∈ Icc (0 : ℝ) t, DY (x, δx, t) s = 0 := by
      have hcoord : ∀ i : Fin p, ∀ s ∈ Icc (0 : ℝ) t, DY (x, δx, t) s i = 0 := fun i ↦
        eq_zero_of_forall_integral_exp_mul_eq_zero (hpos (x, t) hq_mem)
          (((PiLp.continuous_apply 2 _ i).comp_continuousOn
            (hDY_cd.continuousOn.comp
              ((continuous_const (y := (x, δx, t))).prodMk continuous_id).continuousOn
              fun _ hs' ↦ ⟨huΩ, hs'⟩)).mono hIcc_J)
          (fun z ↦ by simpa [G] using hall z i)
      intro s hs; ext i; exact hcoord i s hs
    refine hδx_ne (hdist (x, t) hq_mem δx fun s hs ↦ ?_)
    have h1 := hDY_zero s hs
    have hsJ : s ∈ J := hIcc_J hs
    simp only [DY, fderiv_altOutputEvolution_apply hf1 hh1 hH1 hU_open hJ_open hJ_conv hX
      hxU δx htJ hsJ] at h1
    exact hH_diffeo.fderiv_injective hs.1 (h (X x t s)) (h1.trans (map_zero _).symm)
  have hdimP : Module.finrank ℝ P < 2 * (n + 1) := by
    have : Module.finrank ℝ P = Module.finrank ℝ E + (Module.finrank ℝ E + 1) := by
      simp [P, Module.finrank_prod, Module.finrank_self]
    omega
  refine ⟨{lam : Fin (n + 1) → ℂ | ∃ u ∈ S_P, ∀ j : Fin (n + 1), ∀ i : Fin p, G 0 u (lam j) i = 0},
    volume_bad_param_set_eq_zero_on hdimP hΩ_open hS_P_sub G hG_cd hG_deriv hG_ne, ?_⟩
  intro lam hlam ⟨x, t⟩ hq_mem
  have hxU : x ∈ U := (hS_sub hq_mem).1
  have htJ : t ∈ J := (hS_sub hq_mem).2
  refine (injective_iff_map_eq_zero _).2 fun δx hδx ↦ ?_
  by_contra hδx_ne
  refine hlam.2 ⟨(x, δx, t), ⟨hq_mem, hδx_ne⟩, fun j i ↦ ?_⟩
  have hk := congrArg (fun v : EuclideanSpace ℂ (Fin p × Fin (n + 1)) ↦ v (i, j)) hδx
  rw [fderiv_complexPeboTransform_apply hf1 hh1 hH1 hU_open hJ_open hJ_conv h0 hX lam
    hxU δx htJ (i, j)] at hk
  simpa [G, DY] using hk

/-- Real Euclidean form of `variational_complexPeboTransform_immersion_of_set`. -/
theorem variational_realPeboTransform_immersion_of_set
    (hdim : Module.finrank ℝ E ≤ n)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ} (S_xt : Set (E × ℝ))
    (hpos : ∀ q ∈ S_xt, 0 < q.2)
    (hf : ContDiff ℝ 2 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 2 h)
    (hH : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J) (hS_sub : S_xt ⊆ U ×ˢ J)
    (hH_diffeo : IsDiffeoOutput H)
    (hdist : ∀ q ∈ S_xt, ∀ δx : E,
      (∀ s ∈ Icc (0 : ℝ) q.2,
        fderiv ℝ h (X q.1 q.2 s) (fderiv ℝ (fun y ↦ X y q.2 s) q.1 δx) = 0) →
      δx = 0) :
    ∃ ℰ_v : Set (Fin (n + 1) → ℂ), volume ℰ_v = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ_v, ∀ q ∈ S_xt,
        Function.Injective (fderiv ℝ (fun y ↦ realPeboTransform lam h H X y q.2) q.1) := by
  obtain ⟨ℰ_v, hℰ_v, himm⟩ := variational_complexPeboTransform_immersion_of_set hdim S_xt hpos hf hh
    hH hU_open hJ_open hJ_conv h0 hX hS_sub hH_diffeo hdist
  exact ⟨ℰ_v, hℰ_v, fun lam hlam q hq ↦
    (fderiv_realPeboTransform_injective_iff (hf.of_le (by norm_num)) (hh.of_le (by norm_num))
      (hH.of_le (by norm_num)) hU_open hJ_open hJ_conv h0 hX lam
      (hS_sub hq).1 (hS_sub hq).2).2 (himm lam hlam q hq)⟩

/-- Finite-horizon Bernard–Andrieu generic injectivity of `complexPeboTransform` on a state set
`S ⊆ U` over an arbitrary positive time subset `I ⊆ J ∩ (0, ∞)` where output equality on `[0, t]`
separates points of `S`. -/
theorem peboTransform_injective_of_set
    (hdim : Module.finrank ℝ E ≤ n)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ} (S : Set E) (I : Set ℝ)
    (hpos : ∀ t ∈ I, 0 < t)
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J) (hSU : S ⊆ U) (hIJ : I ⊆ J)
    (hH_inj : ∀ s ≥ (0 : ℝ), Function.Injective (fun y ↦ H y s))
    (hdist : ∀ t ∈ I, ∀ xₐ ∈ S, ∀ x_b ∈ S,
      (∀ s ∈ Icc (0 : ℝ) t, outputEvolution h X xₐ t s = outputEvolution h X x_b t s) →
      xₐ = x_b) :
    ∃ ℰ : Set (Fin (n + 1) → ℂ), volume ℰ = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ, ∀ t ∈ I,
        Set.InjOn (fun x ↦ complexPeboTransform lam h H X x t) S := by
  let P := E × E × ℝ
  let S_P : Set P := {u | u.1 ∈ S ∧ u.2.1 ∈ S ∧ u.1 ≠ u.2.1 ∧ u.2.2 ∈ I}
  let Ω : Set P := U ×ˢ (U ×ˢ J)
  have hΩ_open : IsOpen Ω := hU_open.prod (hU_open.prod hJ_open)
  have hS_P_sub : S_P ⊆ Ω := fun _ hu ↦ ⟨hSU hu.1, hSU hu.2.1, hIJ hu.2.2.2⟩
  let ΔY : P → ℝ → EuclideanSpace ℝ (Fin p) := fun u s ↦
    altOutputEvolution h H X u.1 u.2.2 s - altOutputEvolution h H X u.2.1 u.2.2 s
  let G : ℕ → P → ℂ → Fin p → ℂ := fun r u z i ↦
    ∫ s in (0 : ℝ)..u.2.2, (-(s : ℂ)) ^ r * Complex.exp (-z * (s : ℂ)) * (ΔY u s i : ℂ)
  have hY_cd := altOutputEvolution_contDiffOn_local (k := 0) hf hh hH hU_open hJ_open hJ_conv hX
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
  have hG_ne : ∀ u ∈ S_P, ∃ z : ℂ, ∃ i : Fin p, G 0 u z i ≠ 0 := by
    rintro ⟨xₐ, x_b, t⟩ ⟨hxₐ, hx_b, hne, htI⟩
    by_contra hall
    push Not at hall
    have huΩ : (xₐ, x_b, t) ∈ Ω := ⟨hSU hxₐ, hSU hx_b, hIJ htI⟩
    have hIcc_J : Icc (0 : ℝ) t ⊆ J := hJ_conv.ordConnected.out h0 (hIJ htI)
    have hΔY_zero : ∀ s ∈ Icc (0 : ℝ) t, ΔY (xₐ, x_b, t) s = 0 := by
      have hcoord : ∀ i : Fin p, ∀ s ∈ Icc (0 : ℝ) t, ΔY (xₐ, x_b, t) s i = 0 := fun i ↦
        eq_zero_of_forall_integral_exp_mul_eq_zero (hpos t htI)
          (((PiLp.continuous_apply 2 _ i).comp_continuousOn
            (hΔY_cd.continuousOn.comp
              ((continuous_const (y := (xₐ, x_b, t))).prodMk continuous_id).continuousOn
              fun _ hs' ↦ ⟨huΩ, hs'⟩)).mono hIcc_J)
          (fun z ↦ by simpa [G] using hall z i)
      intro s hs; ext i; exact hcoord i s hs
    refine hne (hdist t htI xₐ hxₐ x_b hx_b fun s hs ↦ ?_)
    have h1 : altOutputEvolution h H X xₐ t s = altOutputEvolution h H X x_b t s :=
      sub_eq_zero.1 (hΔY_zero s hs)
    rw [altOutputEvolution_apply, altOutputEvolution_apply] at h1
    rw [outputEvolution_apply, outputEvolution_apply]
    exact hH_inj s hs.1 h1
  have hdimP : Module.finrank ℝ P < 2 * (n + 1) := by
    have : Module.finrank ℝ P = Module.finrank ℝ E + (Module.finrank ℝ E + 1) := by
      simp [P, Module.finrank_prod, Module.finrank_self]
    omega
  refine ⟨{lam : Fin (n + 1) → ℂ | ∃ u ∈ S_P, ∀ j : Fin (n + 1), ∀ i : Fin p, G 0 u (lam j) i = 0},
    volume_bad_param_set_eq_zero_on hdimP hΩ_open hS_P_sub G hG_cd hG_deriv hG_ne, ?_⟩
  intro lam hlam t htI xₐ hxₐ x_b hx_b heq
  by_contra hne
  refine hlam.2 ⟨(xₐ, x_b, t), ⟨hxₐ, hx_b, hne, htI⟩, fun j i ↦ ?_⟩
  have hk := congrArg (fun v : EuclideanSpace ℂ (Fin p × Fin (n + 1)) ↦ v (i, j)) heq
  rw [complexPeboTransform_eq_integral, complexPeboTransform_eq_integral] at hk
  have htJ : t ∈ J := hIJ htI
  have hcont_Y : ∀ x ∈ U, ContinuousOn (fun s : ℝ ↦
      Complex.exp (-(lam j) * (s : ℂ)) * (altOutputEvolution h H X x t s i : ℂ))
      (Set.uIcc 0 t) := fun x hx ↦
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      ((Complex.continuous_ofReal.comp_continuousOn
        ((PiLp.continuous_apply 2 _ i).comp_continuousOn
          (hY_cd.continuousOn.comp ((continuous_const (y := (x, t))).prodMk
            continuous_id).continuousOn fun _ hs ↦ ⟨⟨hx, htJ⟩, hs⟩))).mono
        (hJ_conv.ordConnected.uIcc_subset h0 htJ))
  have hsub : G 0 (xₐ, x_b, t) (lam j) i =
      (∫ s in (0 : ℝ)..t,
        Complex.exp (-(lam j) * (s : ℂ)) * (altOutputEvolution h H X xₐ t s i : ℂ)) -
      (∫ s in (0 : ℝ)..t,
        Complex.exp (-(lam j) * (s : ℂ)) * (altOutputEvolution h H X x_b t s i : ℂ)) := by
    rw [← intervalIntegral.integral_sub (hcont_Y xₐ (hSU hxₐ)).intervalIntegrable
      (hcont_Y x_b (hSU hx_b)).intervalIntegrable]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [ΔY, pow_zero, one_mul, PiLp.sub_apply, Complex.ofReal_sub, mul_sub]
  rw [hsub, hk, sub_self]

/-- Real Euclidean form of `peboTransform_injective_of_set`. -/
theorem realPeboTransform_injective_of_set
    (hdim : Module.finrank ℝ E ≤ n)
    {f : E → ℝ → E} {h : E → EuclideanSpace ℝ (Fin p)}
    {H : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ} (S : Set E) (I : Set ℝ)
    (hpos : ∀ t ∈ I, 0 < t)
    (hf : ContDiff ℝ 1 (fun q : E × ℝ ↦ f q.1 q.2))
    (hh : ContDiff ℝ 1 h)
    (hH : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ H q.1 q.2))
    (hU_open : IsOpen U) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX : IsFlowOn f X U J) (hSU : S ⊆ U) (hIJ : I ⊆ J)
    (hH_inj : ∀ s ≥ (0 : ℝ), Function.Injective (fun y ↦ H y s))
    (hdist : ∀ t ∈ I, ∀ xₐ ∈ S, ∀ x_b ∈ S,
      (∀ s ∈ Icc (0 : ℝ) t, outputEvolution h X xₐ t s = outputEvolution h X x_b t s) →
      xₐ = x_b) :
    ∃ ℰ : Set (Fin (n + 1) → ℂ), volume ℰ = 0 ∧
      ∀ lam ∈ openLeftHalfPlane (n + 1) \ ℰ, ∀ t ∈ I,
        Set.InjOn (fun x ↦ realPeboTransform lam h H X x t) S := by
  obtain ⟨ℰ, hℰ, hinj⟩ := peboTransform_injective_of_set hdim S I hpos hf hh hH
    hU_open hJ_open hJ_conv h0 hX hSU hIJ hH_inj hdist
  exact ⟨ℰ, hℰ, fun lam hlam t htI ↦
    (realPeboTransform_injOn_iff lam h H X S t).2 (hinj lam hlam t htI)⟩

end GenericVariationalImmersion

end Papers.arxiv_2603_09076

end
