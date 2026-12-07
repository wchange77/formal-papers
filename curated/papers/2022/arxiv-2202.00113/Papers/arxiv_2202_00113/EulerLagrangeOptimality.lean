module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Corbett, Dmitry Kangin, "Imbedding
   Deep Neural Networks", arXiv:2202.00113 (v1), https://arxiv.org/abs/2202.00113. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00113.CalculusAndBolza
public import Papers.arxiv_2202_00113.ForwardImbedding
public import Papers.arxiv_2202_00113.BackwardAdjoint
public import Papers.arxiv_2202_00113.FirstVariation
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lagrange Multipliers, Euler--Lagrange Integration by Parts, and Theorem 3 Optimality

Formalizes the Lagrange-multiplier reformulation of the Bolza first variation, Euler--Lagrange
integration by parts, the Fundamental Lemma of the Calculus of Variations, Pontryagin stationarity
along a Bolza minimizer, and the invariant-imbedding first-order optimality condition (`Theorem 3`)
for `arXiv:2202.00113v1` (*Imbedding Deep Neural Networks*, Andrew Corbett and Dmitry Kangin) in
Lean with standard Lean axioms.

## Source correspondence

Corresponds to `inimnet-camera-ready.tex`:
- Appendix E.2:
  `firstVariation_lagrange_identity`, `firstVariation_eq_of_stationarity`.
- Appendix E.3:
  `firstVariation_euler_lagrange_general`, `firstVariation_euler_lagrange_ibp`,
  `firstVariation_euler_lagrange_ibp_matrix`.
- Section 2.4:
  `eq_zero_of_integral_inner_eq_zero`, `pontryagin_stationarity_along_trajectory`, `thm_optimal`,
  `thm_optimal_matrix`, `thm_optimal_of_bolza_minimizer`.

## Formalization Notes

- Theorem 3 (, , Section 2.4) omits the standing
  assumption that `\theta` minimizes (or is stationary for) `\mathcal{J}`; witnessed by
  `erratum_2_nonoptimal_control_counterexample` in `WitnessesAndErrata.lean` and repaired here in
  `thm_optimal` and `thm_optimal_of_bolza_minimizer`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2202_00113

/-! ### Private integration and calculus helpers -/

section PrivateHelpers

private lemma ae_ne_self (q : ℝ) : ∀ᵐ t ∂volume, t ≠ q := by simp [ae_iff]

private lemma intervalIntegrable_inner_left {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℝ} (hab : a ≤ b)
    {p v : ℝ → H} (hp : ContinuousOn p (Icc a b)) (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun t ↦ inner ℝ (p t) (v t)) volume a b := by
  refine (hv.norm.continuousOn_mul ((uIcc_of_le hab).symm ▸ hp.norm)).mono_fun' ?_
    (.of_forall fun t ↦ norm_inner_le_norm (p t) (v t))
  exact continuous_inner.comp_aestronglyMeasurable₂
    ((hp.mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
    hv.aestronglyMeasurable_restrict_uIoc

private lemma intervalIntegrable_deriv_var {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hpq : p ≤ q)
    (heta : IsVariationalTrajectory f z theta nu eta p q x)
    (hDzf : ContinuousOn (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)) (Icc p q))
    (hDuf : ContinuousOn (fun t ↦ fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)) (Icc p q))
    (hnu : ContinuousOn (fun t ↦ nu t p x) (Icc p q)) :
    IntervalIntegrable (fun t ↦ deriv (fun s ↦ eta s p x) t) volume p q := by
  have hrhs : IntervalIntegrable (fun t ↦ variationalRhs f z theta nu t p x (eta t p x))
      volume p q :=
    ((hDzf.clm_apply heta.continuousOn).add (hDuf.clm_apply hnu)).intervalIntegrable_of_Icc hpq
  refine hrhs.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  filter_upwards [ae_ne_self q] with t hne hmem
  rw [uIoc_of_le hpq] at hmem
  exact (heta.hasDerivAt_of_mem_Ioo ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).deriv.symm

private lemma intervalIntegrable_deriv_adj {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hpq : p ≤ q)
    (hlam : IsAdjointTrajectory f R T z theta lam p q x)
    (hDzf : ContinuousOn (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)) (Icc p q))
    (hgradRz : ContinuousOn
      (fun t ↦ gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (Icc p q)) :
    IntervalIntegrable (deriv (fun s ↦ lam s p x)) volume p q := by
  let E := EuclideanSpace ℝ (Fin N)
  have hadj := ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E)
    (F := E)).continuous.comp_continuousOn hDzf).clm_apply hlam.continuousOn
  have hrhs : IntervalIntegrable (fun t ↦ adjointRhs f R z theta t p x (lam t p x)) volume p q :=
    (hadj.add hgradRz).neg.intervalIntegrable_of_Icc hpq
  refine hrhs.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  filter_upwards [ae_ne_self q] with t hne hmem
  rw [uIoc_of_le hpq] at hmem
  exact (hlam.hasDerivAt_of_mem_Ioo ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).deriv.symm

private noncomputable def inlCompL (E U F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : (E × U →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ E (E × U) F).flip (ContinuousLinearMap.inl ℝ E U)

private noncomputable def inrCompL (E U F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : (E × U →L[ℝ] F) →L[ℝ] (U →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ U (E × U) F).flip (ContinuousLinearMap.inr ℝ E U)

private noncomputable def gradFstL (E U : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] : (E × U →L[ℝ] ℝ) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.comp (inlCompL E U ℝ)

private noncomputable def gradSndL (E U : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] : (E × U →L[ℝ] ℝ) →L[ℝ] U :=
  (InnerProductSpace.toDual ℝ U).symm.toLinearIsometry.toContinuousLinearMap.comp (inrCompL E U ℝ)

private lemma fderiv_fst_eq_comp_inl {E U F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → U → F} {zu : E × U}
    (hφ : DifferentiableAt ℝ (fun p' : E × U ↦ φ p'.1 p'.2) zu) :
    fderiv ℝ (fun w ↦ φ w zu.2) zu.1 =
      inlCompL E U F (fderiv ℝ (fun p' : E × U ↦ φ p'.1 p'.2) zu) := by
  have hfd := (hφ.hasFDerivAt.comp (f := fun w : E ↦ (w, zu.2)) zu.1
    ((hasFDerivAt_id zu.1).prodMk (hasFDerivAt_const zu.2 zu.1))).fderiv
  rw [Function.comp_def] at hfd; rw [hfd]; rfl

private lemma fderiv_snd_eq_comp_inr {E U F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → U → F} {zu : E × U}
    (hφ : DifferentiableAt ℝ (fun p' : E × U ↦ φ p'.1 p'.2) zu) :
    fderiv ℝ (fun u' ↦ φ zu.1 u') zu.2 =
      inrCompL E U F (fderiv ℝ (fun p' : E × U ↦ φ p'.1 p'.2) zu) := by
  have hfd := (hφ.hasFDerivAt.comp (f := fun u' : U ↦ (zu.1, u')) zu.2
    ((hasFDerivAt_const zu.1 zu.2).prodMk (hasFDerivAt_id zu.2))).fderiv
  rw [Function.comp_def] at hfd; rw [hfd]; rfl

private lemma gradient_fst_eq_comp {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {φ : E → U → ℝ} {zu : E × U}
    (hφ : DifferentiableAt ℝ (fun p' : E × U ↦ φ p'.1 p'.2) zu) :
    gradient (fun w ↦ φ w zu.2) zu.1 =
      gradFstL E U (fderiv ℝ (fun p' : E × U ↦ φ p'.1 p'.2) zu) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, fderiv_fst_eq_comp_inl hφ]
  simp only [gradFstL, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    InnerProductSpace.toDual_symm_apply]

private lemma gradient_snd_eq_comp {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {φ : E → U → ℝ} {zu : E × U}
    (hφ : DifferentiableAt ℝ (fun p' : E × U ↦ φ p'.1 p'.2) zu) :
    gradient (fun u' ↦ φ zu.1 u') zu.2 =
      gradSndL E U (fderiv ℝ (fun p' : E × U ↦ φ p'.1 p'.2) zu) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, fderiv_snd_eq_comp_inr hφ]
  simp only [gradSndL, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    InnerProductSpace.toDual_symm_apply]

private lemma continuousOn_comp_fderiv_along {N M : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → F}
    {z : ℝ → EuclideanSpace ℝ (Fin N)} {u : ℝ → EuclideanSpace ℝ (Fin M)} {p q : ℝ}
    (L : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) →L[ℝ] F) →L[ℝ] G)
    (g : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → G)
    (hg : ∀ t ∈ Icc p q, ∀ zu, g t zu.1 zu.2 = L (fderiv ℝ (fun zu' ↦ φ t zu'.1 zu'.2) zu))
    (hz : ContinuousOn z (Icc p q)) (hu : ContinuousOn u (Icc p q))
    (hφ_fd : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu ↦ φ q'.1 zu.1 zu.2) q'.2) (Icc p q ×ˢ univ ×ˢ univ)) :
    ContinuousOn (fun t ↦ g t (z t) (u t)) (Icc p q) :=
  (L.continuous.comp_continuousOn
    (hφ_fd.comp (continuousOn_id.prodMk (hz.prodMk hu))
      fun _ ht ↦ ⟨ht, mem_univ _, mem_univ _⟩)).congr fun t ht ↦ hg t ht (z t, u t)

private lemma adjoint_pairing_integral_eq_zero {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hpq : p ≤ q)
    (hlam : IsAdjointTrajectory f R T z theta lam p q x) :
    (∫ t in p..q, inner ℝ
      ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x) +
        deriv (fun s ↦ lam s p x) t) (eta t p x)) = 0 := by
  rw [← intervalIntegral.integral_zero (a := p) (b := q) (μ := volume)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_self q] with t hne hmem
  rw [uIoc_of_le hpq] at hmem
  rw [(hlam.hasDerivAt_of_mem_Ioo ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).deriv,
    adjointRhs_apply, add_neg_cancel, inner_zero_left]

private lemma simplifiedFirstVariation_euler_lagrange_aux {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lam : ℝ → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hpq : p ≤ q)
    (heta_init : eta p p x = 0) (heta_cont : ContinuousOn (fun s ↦ eta s p x) (Icc p q))
    (heta_diff : ∀ t ∈ Ioo p q, DifferentiableAt ℝ (fun s ↦ eta s p x) t)
    (heta_int : IntervalIntegrable (fun t ↦ deriv (fun s ↦ eta s p x) t) volume p q)
    (hlam_cont : ContinuousOn lam (Icc p q))
    (hlam_diff : ∀ t ∈ Ioo p q, DifferentiableAt ℝ lam t)
    (hlam_int : IntervalIntegrable (deriv lam) volume p q)
    (hDzf : ContinuousOn (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)) (Icc p q))
    (hgradRz : ContinuousOn
      (fun t ↦ gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (Icc p q)) :
    (∫ t in p..q, inner ℝ (lam t)
      (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) (eta t p x) -
        deriv (fun s ↦ eta s p x) t)) +
      (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
      inner ℝ (gradient T (z q p x)) (eta q p x) =
    (∫ t in p..q, inner ℝ
      ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x) + deriv lam t) (eta t p x)) +
      inner ℝ (gradient T (z q p x) - lam q) (eta q p x) := by
  let E := EuclideanSpace ℝ (Fin N)
  have h_ibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    (F := ∅) hpq heta_cont hlam_cont heta_int hlam_int
    (fun t ht ↦ (heta_diff t ht.1).hasDerivAt) (fun t ht ↦ (hlam_diff t ht.1).hasDerivAt)
  have h1_int := intervalIntegrable_inner_left hpq hlam_cont heta_int
  have h2_int : IntervalIntegrable (fun t ↦ inner ℝ (deriv lam t) (eta t p x)) volume p q := by
    simpa only [real_inner_comm] using intervalIntegrable_inner_left hpq heta_cont hlam_int
  rw [intervalIntegral.integral_add h1_int h2_int, heta_init, inner_zero_right, sub_zero] at h_ibp
  have hDz_int : IntervalIntegrable (fun t ↦
      inner ℝ (lam t) (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) (eta t p x)))
      volume p q :=
    (ContinuousOn.inner (𝕜 := ℝ) hlam_cont (hDzf.clm_apply heta_cont)).intervalIntegrable_of_Icc
      hpq
  have hadj_cont : ContinuousOn
      (fun t ↦ (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t)) (Icc p q) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E)
      (F := E)).continuous.comp_continuousOn hDzf).clm_apply hlam_cont
  have hadj_int :=
    (ContinuousOn.inner (𝕜 := ℝ) hadj_cont heta_cont).intervalIntegrable_of_Icc (μ := volume) hpq
  have hR_int :=
    (ContinuousOn.inner (𝕜 := ℝ) hgradRz heta_cont).intervalIntegrable_of_Icc (μ := volume) hpq
  have hsub_eq :
      (∫ t in p..q, inner ℝ (lam t)
        (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) (eta t p x) -
          deriv (fun s ↦ eta s p x) t)) =
      (∫ t in p..q, inner ℝ ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t))
        (eta t p x)) - ∫ t in p..q, inner ℝ (lam t) (deriv (fun s ↦ eta s p x) t) := by
    simp_rw [inner_sub_right]
    rw [intervalIntegral.integral_sub hDz_int h1_int]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
  have hrhs_split :
      (∫ t in p..q, inner ℝ
        ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t) +
          gradient (fun z' ↦ R t z' (theta t p x)) (z t p x) + deriv lam t) (eta t p x)) =
      (∫ t in p..q, inner ℝ ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t))
        (eta t p x)) +
        (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
        (∫ t in p..q, inner ℝ (deriv lam t) (eta t p x)) := by
    simp_rw [inner_add_left]
    rw [intervalIntegral.integral_add (hadj_int.add hR_int) h2_int,
      intervalIntegral.integral_add hadj_int hR_int]
  rw [hsub_eq, hrhs_split, inner_sub_left]
  linarith

end PrivateHelpers

/-! ### Appendix E.2: Lagrange Multiplier Insertion and Stationarity Simplification -/

section AppendixE2

/-- **Lagrange Multiplier Identity (Appendix E.2)**: inserts a multiplier curve `lam` into the
first variation using `\dot{\eta} = D_z f \cdot \eta + D_u f \cdot \nu`. -/
theorem firstVariation_lagrange_identity {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (lam : ℝ → EuclideanSpace ℝ (Fin N)) {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hpq : p ≤ q)
    (heta : IsVariationalTrajectory f z theta nu eta p q x)
    (h_int_R_u : IntervalIntegrable
      (fun t ↦ inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x))
      volume p q)
    (h_int_lam_u : IntervalIntegrable
      (fun t ↦ inner ℝ ((fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t))
        (nu t p x)) volume p q) :
    (∫ t in p..q, inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x)) +
      (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
      inner ℝ (gradient T (z q p x)) (eta q p x) =
    (∫ t in p..q, inner ℝ
      (gradient (fun u' ↦ R t (z t p x) u') (theta t p x) +
        (fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t)) (nu t p x)) +
      (∫ t in p..q, inner ℝ (lam t)
        (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) (eta t p x) -
          deriv (fun s ↦ eta s p x) t)) +
      (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
      inner ℝ (gradient T (z q p x)) (eta q p x) := by
  have h_ae :
      (fun t ↦ inner ℝ (lam t)
        (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) (eta t p x) -
          deriv (fun s ↦ eta s p x) t)) =ᶠ[ae (volume.restrict (uIoc p q))]
      (fun t ↦ -inner ℝ ((fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t))
        (nu t p x)) := by
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [ae_ne_self q] with t hne hmem
    rw [uIoc_of_le hpq] at hmem
    rw [(heta.hasDerivAt_of_mem_Ioo ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).deriv,
      variationalRhs_apply, sub_add_eq_sub_sub, sub_self, zero_sub, inner_neg_right,
      ContinuousLinearMap.adjoint_inner_left]
  have h_int_stat :
      (∫ t in p..q, inner ℝ
        (gradient (fun u' ↦ R t (z t p x) u') (theta t p x) +
          (fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t)) (nu t p x)) =
      (∫ t in p..q, inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x)) +
        ∫ t in p..q, inner ℝ ((fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t))
          (nu t p x) := by
    simp_rw [inner_add_left]; exact intervalIntegral.integral_add h_int_R_u h_int_lam_u
  have h_eta_eq :
      (∫ t in p..q, inner ℝ (lam t)
        (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) (eta t p x) -
          deriv (fun s ↦ eta s p x) t)) =
      -(∫ t in p..q, inner ℝ ((fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t))
        (nu t p x)) := by
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp h_ae),
      intervalIntegral.integral_neg]
  rw [h_int_stat, h_eta_eq]; ring

/-- **Simplified First Variation under Control Stationarity (Appendix E.2,
)**: under `\nabla_u R + (D_u f)^* \lambda = 0` on `[p, q]`,
the control-variation integral vanishes. -/
theorem firstVariation_eq_of_stationarity {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (lam : ℝ → EuclideanSpace ℝ (Fin N)) {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hpq : p ≤ q)
    (heta : IsVariationalTrajectory f z theta nu eta p q x)
    (h_int_R_u : IntervalIntegrable
      (fun t ↦ inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x))
      volume p q)
    (h_int_lam_u : IntervalIntegrable
      (fun t ↦ inner ℝ ((fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t))
        (nu t p x)) volume p q)
    (h_stat : ∀ t ∈ Icc p q,
      gradient (fun u' ↦ R t (z t p x) u') (theta t p x) +
        (fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t) = 0) :
    (∫ t in p..q, inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x)) +
      (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
      inner ℝ (gradient T (z q p x)) (eta q p x) =
    (∫ t in p..q, inner ℝ (lam t)
      (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) (eta t p x) -
        deriv (fun s ↦ eta s p x) t)) +
      (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
      inner ℝ (gradient T (z q p x)) (eta q p x) := by
  rw [firstVariation_lagrange_identity lam hpq heta h_int_R_u h_int_lam_u]
  have hzero :
      (∫ t in p..q, inner ℝ
        (gradient (fun u' ↦ R t (z t p x) u') (theta t p x) +
          (fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t))
        (nu t p x)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := p) (b := q) (μ := volume)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hpq] at ht; rw [h_stat t ht, inner_zero_left]
  rw [hzero, zero_add]

end AppendixE2

/-! ### Appendix E.3: Euler--Lagrange Integration by Parts -/

section AppendixE3

/-- **General Euler--Lagrange Integration by Parts (Appendix E.3,
)**:
integrates `-\langle \lambda, \dot{\eta} \rangle` by parts using `\eta(p; p, x) = 0`. -/
theorem firstVariation_euler_lagrange_general {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (lam : ℝ → EuclideanSpace ℝ (Fin N)) {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hpq : p ≤ q)
    (heta : IsVariationalTrajectory f z theta nu eta p q x)
    (h_etaDot_int : IntervalIntegrable (fun t ↦ deriv (fun s ↦ eta s p x) t) volume p q)
    (hlam_cont : ContinuousOn lam (Icc p q))
    (hlam_diff : ∀ t ∈ Ioo p q, DifferentiableAt ℝ lam t)
    (hlam_deriv_int : IntervalIntegrable (deriv lam) volume p q)
    (hDzf_cont : ContinuousOn
      (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)) (Icc p q))
    (hgradRz_cont : ContinuousOn
      (fun t ↦ gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (Icc p q)) :
    (∫ t in p..q, inner ℝ (lam t)
      (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) (eta t p x) -
        deriv (fun s ↦ eta s p x) t)) +
      (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
      inner ℝ (gradient T (z q p x)) (eta q p x) =
    (∫ t in p..q, inner ℝ
      ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x) + deriv lam t) (eta t p x)) +
      inner ℝ (gradient T (z q p x) - lam q) (eta q p x) :=
  simplifiedFirstVariation_euler_lagrange_aux hpq heta.init heta.continuousOn
    (fun _ ht ↦ (heta.hasDerivAt_of_mem_Ioo ht).differentiableAt)
    h_etaDot_int hlam_cont hlam_diff hlam_deriv_int hDzf_cont hgradRz_cont

section AdjointIBP

variable {N M : ℕ}
  {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
  {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
  {T : EuclideanSpace ℝ (Fin N) → ℝ}
  {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {theta nu : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
  {eta lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hpq : p ≤ q)
  (heta : IsVariationalTrajectory f z theta nu eta p q x)
  (hlam : IsAdjointTrajectory f R T z theta lam p q x)
  (hDzf_cont : ContinuousOn
    (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)) (Icc p q))
  (hDuf_cont : ContinuousOn
    (fun t ↦ fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)) (Icc p q))
  (hgradRz_cont : ContinuousOn
    (fun t ↦ gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (Icc p q))
  (hgradRu_cont : ContinuousOn
    (fun t ↦ gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (Icc p q))
  (hnu_cont : ContinuousOn (fun t ↦ nu t p x) (Icc p q))

include hpq heta hlam hDzf_cont hDuf_cont hgradRz_cont hgradRu_cont hnu_cont

/-- **Full First-Variation Adjoint Representation (Appendix E.3)**: when `lam` solves
`IsAdjointTrajectory`, Euler--Lagrange integration by parts eliminates `eta` in favor of `nu`. -/
theorem firstVariation_euler_lagrange_ibp :
    (∫ t in p..q, inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x)) +
      (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
      inner ℝ (gradient T (z q p x)) (eta q p x) =
    ∫ t in p..q, inner ℝ
      (gradient (fun u' ↦ R t (z t p x) u') (theta t p x) +
        (fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t p x))
      (nu t p x) := by
  let U := EuclideanSpace ℝ (Fin M)
  let E := EuclideanSpace ℝ (Fin N)
  have h_int_R_u :=
    (ContinuousOn.inner (𝕜 := ℝ) hgradRu_cont hnu_cont).intervalIntegrable_of_Icc (μ := volume) hpq
  have hadj_u_cont := ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := U)
    (F := E)).continuous.comp_continuousOn hDuf_cont).clm_apply hlam.continuousOn
  have h_int_lam_u :=
    (ContinuousOn.inner (𝕜 := ℝ) hadj_u_cont hnu_cont).intervalIntegrable_of_Icc (μ := volume) hpq
  have h_etaDot_int := intervalIntegrable_deriv_var hpq heta hDzf_cont hDuf_cont hnu_cont
  have h_lamDot_int := intervalIntegrable_deriv_adj hpq hlam hDzf_cont hgradRz_cont
  rw [firstVariation_lagrange_identity (fun t ↦ lam t p x) hpq heta h_int_R_u h_int_lam_u]
  have hel := firstVariation_euler_lagrange_general (T := T) (fun t ↦ lam t p x) hpq heta
    h_etaDot_int hlam.continuousOn (fun _ ht ↦ (hlam.hasDerivAt_of_mem_Ioo ht).differentiableAt)
    h_lamDot_int hDzf_cont hgradRz_cont
  rw [adjoint_pairing_integral_eq_zero hpq hlam, hlam.terminal, sub_self, inner_zero_left,
    add_zero] at hel
  linarith

/-- Jacobian-transpose matrix form of `firstVariation_euler_lagrange_ibp`. -/
theorem firstVariation_euler_lagrange_ibp_matrix :
    (∫ t in p..q, inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nu t p x)) +
      (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
      inner ℝ (gradient T (z q p x)) (eta q p x) =
    ∫ t in p..q, inner ℝ
      (gradient (fun u' ↦ R t (z t p x) u') (theta t p x) +
        Matrix.toEuclideanLin
          (jacobian (fun u' ↦ f t (z t p x) u') (theta t p x))ᵀ (lam t p x))
      (nu t p x) := by
  simpa only [toEuclideanLin_jacobian_transpose] using
    firstVariation_euler_lagrange_ibp hpq heta hlam hDzf_cont hDuf_cont hgradRz_cont
      hgradRu_cont hnu_cont

end AdjointIBP

end AppendixE3

/-! ### Section 2.4: Fundamental Lemma, Pontryagin Stationarity, and Optimality Condition -/

section Section24

/-- **Fundamental Lemma of the Calculus of Variations**: if `g` is continuous on `Icc p q`
(`p < q`) and `∫ t in p..q, ⟨g t, nu t⟩ = 0` for all continuous test curves `nu`, then `g = 0` on
`Icc p q`. -/
theorem eq_zero_of_integral_inner_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : ℝ} (hpq : p < q) {g : ℝ → E}
    (hg : ContinuousOn g (Icc p q))
    (hint : ∀ nu : ℝ → E, ContinuousOn nu (Icc p q) → ∫ t in p..q, inner ℝ (g t) (nu t) = 0) :
    ∀ t ∈ Icc p q, g t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < ∫ s in p..q, inner ℝ (g s) (g s) := by
    refine intervalIntegral.integral_pos hpq (hg.inner hg)
      (fun _ _ ↦ real_inner_self_nonneg) ⟨t, ht, ?_⟩
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr hne)
  exact hpos.ne' (hint g hg)

section OptimalAtP

variable {N M : ℕ}
  {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
  {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
  {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
  {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hpq : p ≤ q) (hz_init : z p p x = x)
  (h_opt : ∀ t ∈ Icc p q,
    gradient (fun u' ↦ R t (z t p x) u') (theta t p x) +
      (fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t p x) = 0)

include hpq hz_init h_opt

/-- **Theorem 3 (Section 2.4, , )** in Fréchet adjoint
form: evaluating  at `t = p` yields
`\nabla_\theta R(p, x, \Psi(p, x)) + (D_\theta f(p, x, \Psi(p, x)))^* \Lambda(p, x) = 0`. -/
theorem thm_optimal :
    gradient (fun u' ↦ R p x u') (inimControlInit theta p x) +
      (fderiv ℝ (fun u' ↦ f p x u') (inimControlInit theta p x)).adjoint
        (imbeddedAdjoint lam p x) = 0 := by
  have h := h_opt p ⟨le_rfl, hpq⟩
  rwa [hz_init, ← inimControlInit_apply theta p x, ← imbeddedAdjoint_apply lam p x] at h

/-- **Theorem 3 (Section 2.4, , )** in
Jacobian-transpose matrix form:
`[\nabla_\theta R](p, x, \Psi) + [\nabla_\theta f](p, x, \Psi)^{\mathrm{T}}\Lambda = 0`. -/
theorem thm_optimal_matrix :
    gradient (fun u' ↦ R p x u') (inimControlInit theta p x) +
      Matrix.toEuclideanLin
        (jacobian (fun u' ↦ f p x u') (inimControlInit theta p x))ᵀ
        (imbeddedAdjoint lam p x) = 0 := by
  rw [toEuclideanLin_jacobian_transpose]
  exact thm_optimal hpq hz_init h_opt

end OptimalAtP

section BolzaMinimizerOptimality

variable {N M : ℕ}
  {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
  {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
  {T : EuclideanSpace ℝ (Fin N) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin M)} {p q K : ℝ} (hpq : p < q)
  (x : EuclideanSpace ℝ (Fin N)) (hu_cont : ContinuousOn u (Icc p q))
  (hf_cont : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
    f q'.1 q'.2.1 q'.2.2) (Icc p q ×ˢ univ ×ˢ univ))
  (hf_c1 : ∀ t ∈ Icc p q,
    ContDiff ℝ 1 (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ f t zu.1 zu.2))
  (hf_fderiv : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
    fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      f q'.1 zu.1 zu.2) q'.2) (Icc p q ×ˢ univ ×ˢ univ))
  (hf_lip : ∀ t ∈ Icc p q, ∀ z' : EuclideanSpace ℝ (Fin N), ∀ u' : EuclideanSpace ℝ (Fin M),
    ‖fderiv ℝ (fun z'' ↦ f t z'' u') z'‖ ≤ K)
  (hR_cont : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
    R q'.1 q'.2.1 q'.2.2) (Icc p q ×ˢ univ ×ˢ univ))
  (hR_c1 : ∀ t ∈ Icc p q,
    ContDiff ℝ 1 (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ R t zu.1 zu.2))
  (hR_fderiv : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
    fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      R q'.1 zu.1 zu.2) q'.2) (Icc p q ×ˢ univ ×ˢ univ))
  (hT_diff : DifferentiableAt ℝ T (ODE.nonautFlow (fun s w ↦ f s w (u s)) p q p x q))
  (hmin : ∀ nu : ℝ → EuclideanSpace ℝ (Fin M), ContinuousOn nu (Icc p q) →
    IsLocalMin (fun ε : ℝ ↦
      bolzaLoss R T
        (fun t r y ↦ ODE.nonautFlow (fun s w ↦ f s w (u s + ε • nu s)) p q r y t)
        (fun t _ _ ↦ u t + ε • nu t) p q x) 0)

include hpq hu_cont hf_cont hf_c1 hf_fderiv hf_lip hR_cont hR_c1 hR_fderiv hT_diff hmin

/-- **Pontryagin Stationarity along a Bolza Local Minimizer (Section 2.4, )**:
any locally optimal continuous control `u` on `[p, q]` (`p < q`) satisfies
`\nabla_u R + (D_u f)^* \lambda = 0` everywhere on `Icc p q`. -/
theorem pontryagin_stationarity_along_trajectory :
    let E := EuclideanSpace ℝ (Fin N)
    let U := EuclideanSpace ℝ (Fin M)
    let z : ℝ → ℝ → E → E := fun t r y ↦ ODE.nonautFlow (fun s w ↦ f s w (u s)) p q r y t
    let theta : ℝ → ℝ → E → U := fun t _ _ ↦ u t
    let lam := adjointFlow f R T z theta q
    ∀ t ∈ Icc p q,
      gradient (fun u' ↦ R t (z t p x) u') (theta t p x) +
        (fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t p x) = 0 := by
  intro E U z theta lam
  have hF_cont : ContinuousOn (Function.uncurry fun s w ↦ f s w (u s)) (Icc p q ×ˢ univ) :=
    hf_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk
      (hu_cont.comp continuousOn_fst
        fun (q' : ℝ × E) (hq' : q' ∈ Icc p q ×ˢ univ) ↦ hq'.1)))
      fun (q' : ℝ × E) (hq' : q' ∈ Icc p q ×ˢ univ) ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩
  have hF_lip : ∀ t ∈ Icc p q, ∀ z₁ z₂ : E, ‖f t z₁ (u t) - f t z₂ (u t)‖ ≤ max K 0 * ‖z₁ - z₂‖ :=
    fun t ht z₁ z₂ ↦ by
      have hdiff_z : Differentiable ℝ (fun z' : E ↦ f t z' (u t)) := fun z' ↦
        (((hf_c1 t ht).differentiable one_ne_zero (z', u t)).hasFDerivAt.comp
          (f := fun z'' : E ↦ (z'', u t)) z'
          ((hasFDerivAt_id (𝕜 := ℝ) z').prodMk (hasFDerivAt_const (u t) z'))).differentiableAt
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z' _ ↦ hdiff_z z')
        (fun z' _ ↦ (hf_lip t ht z' (u t)).trans (le_max_left K 0)) (mem_univ z₂) (mem_univ z₁)
  have hz_cont := ODE.continuousOn_nonautFlow ⟨le_rfl, hpq.le⟩ hF_cont hF_lip x
  have hDzf_cont : ContinuousOn (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (u t)) (z t p x)) (Icc p q) :=
    continuousOn_comp_fderiv_along (inlCompL E U E) (fun t w u' ↦ fderiv ℝ (fun z' ↦ f t z' u') w)
      (fun t ht zu ↦ fderiv_fst_eq_comp_inl ((hf_c1 t ht).differentiable one_ne_zero zu))
      hz_cont hu_cont hf_fderiv
  have hDuf_cont : ContinuousOn (fun t ↦ fderiv ℝ (fun u' ↦ f t (z t p x) u') (u t)) (Icc p q) :=
    continuousOn_comp_fderiv_along (inrCompL E U E) (fun t w u' ↦ fderiv ℝ (fun z' ↦ f t w z') u')
      (fun t ht zu ↦ fderiv_snd_eq_comp_inr ((hf_c1 t ht).differentiable one_ne_zero zu))
      hz_cont hu_cont hf_fderiv
  have hgradRz_cont : ContinuousOn (fun t ↦ gradient (fun z' ↦ R t z' (u t)) (z t p x)) (Icc p q) :=
    continuousOn_comp_fderiv_along (gradFstL E U) (fun t w u' ↦ gradient (fun z' ↦ R t z' u') w)
      (fun t ht zu ↦ gradient_fst_eq_comp ((hR_c1 t ht).differentiable one_ne_zero zu))
      hz_cont hu_cont hR_fderiv
  have hgradRu_cont : ContinuousOn (fun t ↦ gradient (fun u' ↦ R t (z t p x) u') (u t)) (Icc p q) :=
    continuousOn_comp_fderiv_along (gradSndL E U) (fun t w u' ↦ gradient (fun z' ↦ R t w z') u')
      (fun t ht zu ↦ gradient_snd_eq_comp ((hR_c1 t ht).differentiable one_ne_zero zu))
      hz_cont hu_cont hR_fderiv
  have hlam := isAdjointTrajectory_adjointFlow f R T z theta hpq.le x hDzf_cont hgradRz_cont
  have hg_cont : ContinuousOn (fun t ↦
      gradient (fun u' ↦ R t (z t p x) u') (theta t p x) +
        (fderiv ℝ (fun u' ↦ f t (z t p x) u') (theta t p x)).adjoint (lam t p x)) (Icc p q) :=
    hgradRu_cont.add (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := U)
      (F := E)).continuous.comp_continuousOn hDuf_cont).clm_apply hlam.continuousOn)
  refine eq_zero_of_integral_inner_eq_zero hpq hg_cont fun nu hnu_cont ↦ ?_
  have hsens := hasDerivAt_perturbedFlow_and_bolzaLoss hpq.le x hu_cont hnu_cont hf_cont hf_c1
    hf_fderiv hf_lip hR_cont hR_c1 hR_fderiv hT_diff
  set zPert : ℝ → ℝ → ℝ → E → E :=
    fun ε t r y ↦ ODE.nonautFlow (fun s w ↦ f s w (u s + ε • nu s)) p q r y t
  set nuField : ℝ → ℝ → E → U := fun t _ _ ↦ nu t
  have h0f : (fun s w ↦ f s w (u s + (0 : ℝ) • nu s)) = fun s w ↦ f s w (u s) := by
    funext s w; simp
  have hfirst_zero : firstVariation R T zPert theta nuField p q x = 0 :=
    firstVariation_eq_zero_of_isLocalMin (hmin nu hnu_cont)
  have hvar : IsVariationalTrajectory f z theta nuField
      (variationalFlow f z theta nuField q) p q x := by
    have h := hsens.2.1
    dsimp only at h
    simp_rw [h0f] at h
    exact h
  have hint_zero :
      (∫ t in p..q, inner ℝ (gradient (fun u' ↦ R t (z t p x) u') (theta t p x)) (nuField t p x)) +
        (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x))
          (variationalFlow f z theta nuField q t p x)) +
        inner ℝ (gradient T (z q p x)) (variationalFlow f z theta nuField q q p x) = 0 := by
    have hfv := hsens.2.2.2
    dsimp only at hfv
    simp_rw [h0f] at hfv
    rw [← hfv]
    exact hfirst_zero
  have hibp := firstVariation_euler_lagrange_ibp hpq.le hvar hlam hDzf_cont hDuf_cont
    hgradRz_cont hgradRu_cont hnu_cont
  rw [hint_zero] at hibp; exact hibp.symm

/-- **End-to-End Theorem 3 from Bolza Local Optimality**: any continuous locally optimal control `u`
on `[p, q]` (`p < q`) satisfies  at `(p, x)`. -/
theorem thm_optimal_of_bolza_minimizer :
    let E := EuclideanSpace ℝ (Fin N)
    let U := EuclideanSpace ℝ (Fin M)
    let z : ℝ → ℝ → E → E := fun t r y ↦ ODE.nonautFlow (fun s w ↦ f s w (u s)) p q r y t
    let theta : ℝ → ℝ → E → U := fun t _ _ ↦ u t
    let lam := adjointFlow f R T z theta q
    gradient (fun u' ↦ R p x u') (inimControlInit theta p x) +
      Matrix.toEuclideanLin
        (jacobian (fun u' ↦ f p x u') (inimControlInit theta p x))ᵀ
        (imbeddedAdjoint lam p x) = 0 :=
  thm_optimal_matrix (z := fun t r y ↦ ODE.nonautFlow (fun s w ↦ f s w (u s)) p q r y t)
    (theta := fun t _ _ ↦ u t)
    (lam := adjointFlow f R T (fun t r y ↦ ODE.nonautFlow (fun s w ↦ f s w (u s)) p q r y t)
      (fun t _ _ ↦ u t) q)
    hpq.le (ODE.nonautFlow_init (fun s w ↦ f s w (u s)) ⟨le_rfl, hpq.le⟩ x)
    (pontryagin_stationarity_along_trajectory hpq x hu_cont hf_cont hf_c1 hf_fderiv hf_lip
      hR_cont hR_c1 hR_fderiv hT_diff hmin)

end BolzaMinimizerOptimality

end Section24

end Papers.arxiv_2202_00113

end
