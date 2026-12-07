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
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Variational Identity and Backward Adjoint Recovery via Basis Variations

Formalizes the simplified first-variation functional, differentiation of the simplified first
variation along invariant-imbedding characteristics, the sign-repaired auxiliary variational
identity (`Appendix E.6`), and recovery of the backward adjoint integral equation via coordinate
basis variations (`Appendix E.7`) for `arXiv:2202.00113v1` (*Imbedding Deep Neural Networks*,
Andrew Corbett and Dmitry Kangin) in Lean with standard Lean axioms.

## Source correspondence

Corresponds to `inimnet-camera-ready.tex`:
- Appendix E.6:
  `simplifiedFirstVariation`, `simplifiedFirstVariation_eq_zero_of_isAdjointTrajectory`,
  `auxiliary_variational_identity`, `auxiliary_variational_identity_of_imbedding`,
  `appendix_e6_aux_eq_sign_counterexample`.
- Appendix E.7: `basisVariation`,
  `adjoint_init_from_basis_variations`, `adjoint_init_from_basis_variations_coord`,
  `adjoint_init_from_basis_variations_matrix`, `adjoint_init_from_basis_variations_backward`.

## Formalization Notes

- Appendix E.6 ( of `arXiv:2202.00113v1`) prints `+` before
  `\int_p^q \langle \lambda(t; p, x), \nabla_p \dot{\eta} + \nabla_x \dot{\eta} \cdot \Phi \rangle`
  when differentiating  along
  `\partial_p + \nabla_x(\cdot)\Phi`. Because `\dot{\eta}` enters
   with `-`, the differentiated integral carries `-`
  (`auxiliary_variational_identity`). Linear basis variations `\eta_j(t; p, x) = (t - p) e_j`
  in Appendix E.7 have `\dot{\eta}_j = e_j` independent of `(p, x)`, leaving
   unaffected, whereas `\eta(t; p, x) = (t - p)^2 e_0`
  (`appendix_e6_aux_eq_sign_counterexample`) gives `-4 ≠ 0` under `+` and `0` under `-`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2202_00113

/-! ### Private integration and differentiation helpers -/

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

private noncomputable def gradFstL (E U : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] : (E × U →L[ℝ] ℝ) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.comp (inlCompL E U ℝ)

private lemma fderiv_fst_eq_comp_inl {E U F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → U → F} {zu : E × U}
    (hφ : DifferentiableAt ℝ (fun p' : E × U ↦ φ p'.1 p'.2) zu) :
    fderiv ℝ (fun w ↦ φ w zu.2) zu.1 =
      inlCompL E U F (fderiv ℝ (fun p' : E × U ↦ φ p'.1 p'.2) zu) := by
  have hfd := (hφ.hasFDerivAt.comp (f := fun w : E ↦ (w, zu.2)) zu.1
    ((hasFDerivAt_id zu.1).prodMk (hasFDerivAt_const zu.2 zu.1))).fderiv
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
      (μ := volume) hpq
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

private lemma hasDerivAt_integral_lower_self {p δ : ℝ} (hδ : 0 < δ) {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (fun q' : ℝ × ℝ ↦ H q'.1 q'.2) (closedBall p δ ×ˢ closedBall p δ)) :
    HasDerivAt (fun r ↦ ∫ t in r..p, H r t) (-H p p) p := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨ρ, hρ, hρ_bound⟩ := Metric.continuousWithinAt_iff.mp
    (hH (p, p) ⟨mem_closedBall_self hδ.le, mem_closedBall_self hδ.le⟩) c hc
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds p (lt_min hρ hδ)) fun r hr ↦ ?_
  rw [Metric.mem_ball, Real.dist_eq] at hr
  have hr_ρ : |r - p| < ρ := lt_of_lt_of_le hr (min_le_left _ _)
  have hr_δ : |r - p| < δ := lt_of_lt_of_le hr (min_le_right _ _)
  have hr_cb : r ∈ closedBall p δ := mem_closedBall_iff_norm.mpr hr_δ.le
  have hsub_cb : uIcc r p ⊆ closedBall p δ := fun t ht ↦ by
    rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_le]
    rcases mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [abs_le.mp hr_δ.le], by linarith [abs_le.mp hr_δ.le]⟩
  have hH_int : IntervalIntegrable (H r) volume r p :=
    ((hH.comp (continuousOn_const.prodMk continuousOn_id)
      fun (_ : ℝ) ht ↦ ⟨hr_cb, ht⟩).mono hsub_cb).intervalIntegrable
  have halg : (∫ t in r..p, H r t) - (∫ t in p..p, H p t) - (r - p) • (-H p p) =
      ∫ t in r..p, (H r t - H p p) := by
    rw [intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_sub hH_int
      continuousOn_const.intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [halg, Real.norm_eq_abs]
  have hclose : ∀ t ∈ uIoc r p, ‖H r t - H p p‖ ≤ c := by
    intro t ht
    have ht_abs : |t - p| ≤ |r - p| := by
      rw [abs_le]
      rcases mem_uIcc.mp (uIoc_subset_uIcc ht) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact ⟨by linarith [neg_le_abs (r - p), abs_nonneg (r - p)],
               by linarith [le_abs_self (r - p), abs_nonneg (r - p)]⟩
    have hdist : dist (r, t) (p, p) < ρ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hr_ρ (ht_abs.trans_lt hr_ρ)
    exact (hρ_bound ⟨hr_cb, mem_closedBall_iff_norm.mpr (ht_abs.trans hr_δ.le)⟩ hdist).le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hclose).trans ?_
  rw [Real.norm_eq_abs, abs_sub_comm p r]

private lemma hasDerivAt_integral_of_continuousOn_deriv {p q δ : ℝ} (hpq : p < q) (hδ : 0 < δ)
    {G G' : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun q' : ℝ × ℝ ↦ G q'.1 q'.2) (closedBall p δ ×ˢ Icc p q))
    (hG'_cont : ContinuousOn (fun q' : ℝ × ℝ ↦ G' q'.1 q'.2) (closedBall p δ ×ˢ Icc p q))
    (hG_diff : ∀ r ∈ ball p δ, ∀ t ∈ Ioc p q, HasDerivAt (fun r' ↦ G r' t) (G' r t) r) :
    HasDerivAt (fun r ↦ ∫ t in p..q, G r t) (∫ t in p..q, G' p t) p := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall p δ |>.prod isCompact_Icc).exists_bound_of_continuousOn
    hG'_cont
  have hu : uIoc p q ⊆ Icc p q := uIoc_subset_uIcc.trans (uIcc_of_le hpq.le ▸ Subset.rfl)
  have hG_meas : ∀ᶠ r in 𝓝 p, AEStronglyMeasurable (G r) (volume.restrict (uIoc p q)) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds p hδ) fun r hr ↦
      ((hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun (_ : ℝ) ht ↦ ⟨ball_subset_closedBall hr, ht⟩).mono hu).aestronglyMeasurable
        measurableSet_uIoc
  have hGp_int : IntervalIntegrable (G p) volume p q :=
    (hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun (_ : ℝ) ht ↦ ⟨mem_closedBall_self hδ.le, ht⟩).intervalIntegrable_of_Icc hpq.le
  have hG'p_meas : AEStronglyMeasurable (G' p) (volume.restrict (uIoc p q)) :=
    ((hG'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun (_ : ℝ) ht ↦ ⟨mem_closedBall_self hδ.le, ht⟩).mono hu).aestronglyMeasurable
      measurableSet_uIoc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds p hδ) hG_meas hGp_int hG'p_meas
    (Eventually.of_forall fun t ht r hr ↦
      hC (r, t) ⟨ball_subset_closedBall hr, Ioc_subset_Icc_self (uIoc_of_le hpq.le ▸ ht)⟩)
    continuousOn_const.intervalIntegrable
    (Eventually.of_forall fun t ht r hr ↦ hG_diff r hr t (uIoc_of_le hpq.le ▸ ht))).2

private lemma hasDerivAt_field_along {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → F}
    {p δ a b : ℝ} (x v : EuclideanSpace ℝ (Fin N)) (hδ : 0 < δ)
    (hK_cont : ContinuousOn (fun q' ↦ K q'.1 q'.2.1 q'.2.2) (Icc a b ×ˢ closedBall p δ ×ˢ univ))
    (hK_diff : ∀ t ∈ Icc a b, ∀ q' ∈ closedBall p δ ×ˢ univ,
      DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ K t p'.1 p'.2) q')
    (hK_fderiv : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ K q'.1 p'.1 p'.2) (q'.2.1, q'.2.2))
      (Icc a b ×ˢ closedBall p δ ×ˢ univ)) :
    let y : ℝ → EuclideanSpace ℝ (Fin N) := fun r ↦ x + (r - p) • v
    let K' : ℝ → ℝ → F := fun r t ↦
      fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ K t p'.1 p'.2) (r, y r) (1, v)
    ContinuousOn (fun q' : ℝ × ℝ ↦ K q'.2 q'.1 (y q'.1)) (closedBall p δ ×ˢ Icc a b) ∧
    ContinuousOn (fun q' : ℝ × ℝ ↦ K' q'.1 q'.2) (closedBall p δ ×ˢ Icc a b) ∧
    (∀ r ∈ ball p δ, ∀ t ∈ Icc a b, HasDerivAt (fun r' ↦ K t r' (y r')) (K' r t) r) ∧
    (∀ t ∈ Icc a b, K' p t = deriv (fun r' ↦ K t r' x) p + fderiv ℝ (fun y' ↦ K t p y') x v) := by
  intro y K'
  have hy_cont : Continuous y :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hy_deriv : ∀ r, HasDerivAt y v r := fun r ↦ by
    simpa only [one_smul] using (((hasDerivAt_id' r).sub_const p).smul_const v).const_add x
  have h1 : ContinuousOn (fun q' : ℝ × ℝ ↦ K q'.2 q'.1 (y q'.1)) (closedBall p δ ×ˢ Icc a b) :=
    hK_cont.comp (continuousOn_snd.prodMk (continuousOn_fst.prodMk
      (hy_cont.continuousOn.comp continuousOn_fst
        fun (q' : ℝ × ℝ) (_ : q' ∈ closedBall p δ ×ˢ Icc a b) ↦ mem_univ _)))
      fun (q' : ℝ × ℝ) (hq' : q' ∈ closedBall p δ ×ˢ Icc a b) ↦ ⟨hq'.2, hq'.1, mem_univ _⟩
  have h2 : ContinuousOn (fun q' : ℝ × ℝ ↦ K' q'.1 q'.2) (closedBall p δ ×ˢ Icc a b) :=
    (hK_fderiv.comp (continuousOn_snd.prodMk (continuousOn_fst.prodMk
      (hy_cont.continuousOn.comp continuousOn_fst
        fun (q' : ℝ × ℝ) (_ : q' ∈ closedBall p δ ×ˢ Icc a b) ↦ mem_univ _)))
      fun (q' : ℝ × ℝ) (hq' : q' ∈ closedBall p δ ×ˢ Icc a b) ↦ ⟨hq'.2, hq'.1, mem_univ _⟩
    ).clm_apply continuousOn_const
  have h3 : ∀ r ∈ ball p δ, ∀ t ∈ Icc a b, HasDerivAt (fun r' ↦ K t r' (y r')) (K' r t) r :=
    fun r hr t ht ↦
      (hK_diff t ht (r, y r) ⟨ball_subset_closedBall hr, mem_univ _⟩).hasFDerivAt.comp_hasDerivAt
        (f := fun r' : ℝ ↦ (r', y r')) r ((hasDerivAt_id' r).prodMk (hy_deriv r))
  refine ⟨h1, h2, h3, fun t ht ↦ ?_⟩
  have hyp : y p = x := by simp [y]
  have hd := hK_diff t ht (p, x) ⟨mem_closedBall_self hδ.le, mem_univ _⟩
  have hchain := hasDerivAt_uncurry_comp
    (H := fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ K t p'.1 p'.2)
    (show DifferentiableAt ℝ _ (p, y p) from by rw [hyp]; exact hd) (hy_deriv p)
  simp only [hyp] at hchain
  exact (h3 p (mem_ball_self hδ) t ht).unique hchain

private lemma hasDerivAt_comp_fderiv_along {N M : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → F}
    {z z' : ℝ → ℝ → EuclideanSpace ℝ (Fin N)} {u u' : ℝ → ℝ → EuclideanSpace ℝ (Fin M)}
    {p δ a b : ℝ}
    (L : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) →L[ℝ] F) →L[ℝ] G)
    (g : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → G)
    (hg_eq : ∀ t ∈ Icc a b, ∀ zu, g t zu.1 zu.2 = L (fderiv ℝ (fun zu' ↦ φ t zu'.1 zu'.2) zu))
    (hφ_c2 : ∀ t ∈ Icc a b,
      ContDiff ℝ 2 fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ φ t zu.1 zu.2)
    (hφ_fd : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          φ q'.1 zu.1 zu.2) q'.2)
      (Icc a b ×ˢ univ ×ˢ univ))
    (hφ_fd2 : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          fderiv ℝ (fun zu' : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
            φ q'.1 zu'.1 zu'.2) zu) q'.2)
      (Icc a b ×ˢ univ ×ˢ univ))
    (hz_c : ContinuousOn (fun q' : ℝ × ℝ ↦ z q'.1 q'.2) (closedBall p δ ×ˢ Icc a b))
    (hz'_c : ContinuousOn (fun q' : ℝ × ℝ ↦ z' q'.1 q'.2) (closedBall p δ ×ˢ Icc a b))
    (hz_d : ∀ r ∈ ball p δ, ∀ t ∈ Icc a b, HasDerivAt (fun r' ↦ z r' t) (z' r t) r)
    (hu_c : ContinuousOn (fun q' : ℝ × ℝ ↦ u q'.1 q'.2) (closedBall p δ ×ˢ Icc a b))
    (hu'_c : ContinuousOn (fun q' : ℝ × ℝ ↦ u' q'.1 q'.2) (closedBall p δ ×ˢ Icc a b))
    (hu_d : ∀ r ∈ ball p δ, ∀ t ∈ Icc a b, HasDerivAt (fun r' ↦ u r' t) (u' r t) r) :
    let E := EuclideanSpace ℝ (Fin N)
    let U := EuclideanSpace ℝ (Fin M)
    let G' : ℝ → ℝ → G := fun r t ↦ L (fderiv ℝ (fun zu : E × U ↦
      fderiv ℝ (fun zu' : E × U ↦ φ t zu'.1 zu'.2) zu) (z r t, u r t) (z' r t, u' r t))
    ContinuousOn (fun q' : ℝ × ℝ ↦ g q'.2 (z q'.1 q'.2) (u q'.1 q'.2))
      (closedBall p δ ×ˢ Icc a b) ∧
    ContinuousOn (fun q' : ℝ × ℝ ↦ G' q'.1 q'.2) (closedBall p δ ×ˢ Icc a b) ∧
    (∀ r ∈ ball p δ, ∀ t ∈ Icc a b, HasDerivAt (fun r' ↦ g t (z r' t) (u r' t)) (G' r t) r) := by
  intro E U G'
  have h1 := (L.continuous.comp_continuousOn
    (hφ_fd.comp (continuousOn_snd.prodMk (hz_c.prodMk hu_c))
      fun (q' : ℝ × ℝ) (hq' : q' ∈ closedBall p δ ×ˢ Icc a b) ↦
        ⟨hq'.2, mem_univ _, mem_univ _⟩)).congr
    fun q' hq' ↦ hg_eq q'.2 hq'.2 (z q'.1 q'.2, u q'.1 q'.2)
  have h2 := L.continuous.comp_continuousOn
    ((hφ_fd2.comp (continuousOn_snd.prodMk (hz_c.prodMk hu_c))
      fun (q' : ℝ × ℝ) (hq' : q' ∈ closedBall p δ ×ˢ Icc a b) ↦
        ⟨hq'.2, mem_univ _, mem_univ _⟩).clm_apply (hz'_c.prodMk hu'_c))
  refine ⟨h1, h2, fun r hr t ht ↦ ?_⟩
  have hc1 := (hφ_c2 t ht).fderiv_right (m := 1) (by norm_num)
  have hd := (L.hasFDerivAt.comp (z r t, u r t)
    (hc1.differentiable one_ne_zero (z r t, u r t)).hasFDerivAt).comp_hasDerivAt r
    (HasDerivAt.prodMk (hz_d r hr t ht) (hu_d r hr t ht))
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun r' ↦ hg_eq t ht (z r' t, u r' t))

private lemma hasDerivAt_imbed_line {N : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : ℝ → EuclideanSpace ℝ (Fin N) → G}
    {p : ℝ} {x v : EuclideanSpace ℝ (Fin N)} {y : ℝ → EuclideanSpace ℝ (Fin N)} (hyp : y p = x)
    (hy : HasDerivAt y v p)
    (hdiff : DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ K p'.1 p'.2) (p, x))
    (himbed : HasDerivAt (fun r ↦ K r x) (-fderiv ℝ (fun y' ↦ K p y') x v) p) :
    HasDerivAt (fun r ↦ K r (y r)) 0 p := by
  have hchain := hasDerivAt_uncurry_comp
    (H := fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ K p'.1 p'.2)
    (show DifferentiableAt ℝ _ (p, y p) from by rw [hyp]; exact hdiff) hy
  simp only [hyp, himbed.deriv, neg_add_cancel] at hchain
  exact hchain

end PrivateHelpers

/-! ### Appendix E.6–E.7: Simplified First Variation, Auxiliary Identity, and Basis Variations -/

section AppendixE6E7

/-- Simplified first-variation functional. -/
noncomputable def simplifiedFirstVariation {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (eta lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∫ t in p..q, inner ℝ (lam t p x)
    (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) (eta t p x) -
      deriv (fun s ↦ eta s p x) t)) +
    (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
    inner ℝ (gradient T (z q p x)) (eta q p x)

/-- Definitional unfolding of `simplifiedFirstVariation`. -/
lemma simplifiedFirstVariation_def {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (eta lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    simplifiedFirstVariation f R T z theta eta lam = fun p q x ↦
      (∫ t in p..q, inner ℝ (lam t p x)
        (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) (eta t p x) -
          deriv (fun s ↦ eta s p x) t)) +
        (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
        inner ℝ (gradient T (z q p x)) (eta q p x) := rfl

/-- Pointwise evaluation of `simplifiedFirstVariation`. -/
@[simp, grind =]
lemma simplifiedFirstVariation_apply {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (T : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (eta lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    simplifiedFirstVariation f R T z theta eta lam p q x =
      (∫ t in p..q, inner ℝ (lam t p x)
        (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x) (eta t p x) -
          deriv (fun s ↦ eta s p x) t)) +
        (∫ t in p..q, inner ℝ (gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (eta t p x)) +
        inner ℝ (gradient T (z q p x)) (eta q p x) := rfl

/-- Vanishing of `simplifiedFirstVariation` along any backward adjoint trajectory with
`eta p p x = 0`. -/
theorem simplifiedFirstVariation_eq_zero_of_isAdjointTrajectory {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hpq : p ≤ q)
    (hlam : IsAdjointTrajectory f R T z theta lam p q x) (heta_init : eta p p x = 0)
    (heta_cont : ContinuousOn (fun s ↦ eta s p x) (Icc p q))
    (heta_diff : ∀ t ∈ Ioo p q, DifferentiableAt ℝ (fun s ↦ eta s p x) t)
    (heta_deriv_int : IntervalIntegrable (fun t ↦ deriv (fun s ↦ eta s p x) t) volume p q)
    (hDzf_cont : ContinuousOn
      (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)) (Icc p q))
    (hgradRz_cont : ContinuousOn
      (fun t ↦ gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (Icc p q)) :
    simplifiedFirstVariation f R T z theta eta lam p q x = 0 := by
  rw [simplifiedFirstVariation_apply,
    simplifiedFirstVariation_euler_lagrange_aux hpq heta_init heta_cont heta_diff heta_deriv_int
      hlam.continuousOn (fun _ ht ↦ (hlam.hasDerivAt_of_mem_Ioo ht).differentiableAt)
      (intervalIntegrable_deriv_adj hpq hlam hDzf_cont hgradRz_cont) hDzf_cont hgradRz_cont,
    adjoint_pairing_integral_eq_zero hpq hlam, hlam.terminal, sub_self, inner_zero_left, add_zero]

/-- **Auxiliary Variational Identity (Appendix E.6, , sign-repaired)**:
differentiating `r ↦ simplifiedFirstVariation f R T z theta eta lam r q (x + (r - p) • v)` at
`r = p` along `(1, v)` yields the terminal, initial-time, adjoint-RHS pairings, and **minus**
`\int_p^q \langle \lambda(t; p, x), \partial_p \dot{\eta} + D_x \dot{\eta} \cdot v \rangle dt`. -/
theorem auxiliary_variational_identity {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p q δ : ℝ} (x v : EuclideanSpace ℝ (Fin N)) (hpq : p < q) (hδ : 0 < δ) (hpδ : p + δ ≤ q)
    (hf_c2 : ∀ t ∈ Icc (p - δ) q,
      ContDiff ℝ 2 fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ f t zu.1 zu.2)
    (hf_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          f q'.1 zu.1 zu.2) q'.2)
      (Icc (p - δ) q ×ˢ univ ×ˢ univ))
    (hf_fderiv2 : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          fderiv ℝ (fun zu' : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
            f q'.1 zu'.1 zu'.2) zu) q'.2)
      (Icc (p - δ) q ×ˢ univ ×ˢ univ))
    (hR_c2 : ∀ t ∈ Icc (p - δ) q,
      ContDiff ℝ 2 fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ R t zu.1 zu.2)
    (hR_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          R q'.1 zu.1 zu.2) q'.2)
      (Icc (p - δ) q ×ˢ univ ×ˢ univ))
    (hR_fderiv2 : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          fderiv ℝ (fun zu' : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
            R q'.1 zu'.1 zu'.2) zu) q'.2)
      (Icc (p - δ) q ×ˢ univ ×ˢ univ))
    (hT_diff : DifferentiableAt ℝ (gradient T) (z q p x))
    (hz_cont : ContinuousOn (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ z q'.1 q'.2.1 q'.2.2)
      (Icc (p - δ) q ×ˢ closedBall p δ ×ˢ univ))
    (hz_diff : ∀ t ∈ Icc (p - δ) q, ∀ q' ∈ closedBall p δ ×ˢ univ,
      DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z t p'.1 p'.2) q')
    (hz_fderiv : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z q'.1 p'.1 p'.2) (q'.2.1, q'.2.2))
      (Icc (p - δ) q ×ˢ closedBall p δ ×ˢ univ))
    (hz_imbed : ∀ t ∈ Ioc p q, HasDerivAt (fun r ↦ z t r (x + (r - p) • v)) 0 p)
    (htheta_cont : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ theta q'.1 q'.2.1 q'.2.2)
      (Icc (p - δ) q ×ˢ closedBall p δ ×ˢ univ))
    (htheta_diff : ∀ t ∈ Icc (p - δ) q, ∀ q' ∈ closedBall p δ ×ˢ univ,
      DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ theta t p'.1 p'.2) q')
    (htheta_fderiv : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ theta q'.1 p'.1 p'.2) (q'.2.1, q'.2.2))
      (Icc (p - δ) q ×ˢ closedBall p δ ×ˢ univ))
    (htheta_imbed : ∀ t ∈ Ioc p q, HasDerivAt (fun r ↦ theta t r (x + (r - p) • v)) 0 p)
    (hlam_cont : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ lam q'.1 q'.2.1 q'.2.2)
      (Icc (p - δ) q ×ˢ closedBall p δ ×ˢ univ))
    (hlam_diff : ∀ t ∈ Icc (p - δ) q, ∀ q' ∈ closedBall p δ ×ˢ univ,
      DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam t p'.1 p'.2) q')
    (hlam_fderiv : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam q'.1 p'.1 p'.2) (q'.2.1, q'.2.2))
      (Icc (p - δ) q ×ˢ closedBall p δ ×ˢ univ))
    (hlam_imbed : ∀ t ∈ Ioc p q, HasDerivAt (fun r ↦ lam t r (x + (r - p) • v)) 0 p)
    (heta_init : eta p p x = 0)
    (heta_cont : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ eta q'.1 q'.2.1 q'.2.2)
      (Icc (p - δ) q ×ˢ closedBall p δ ×ˢ univ))
    (heta_diff : ∀ t ∈ Icc (p - δ) q, ∀ q' ∈ closedBall p δ ×ˢ univ,
      DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ eta t p'.1 p'.2) q')
    (heta_fderiv : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ eta q'.1 p'.1 p'.2) (q'.2.1, q'.2.2))
      (Icc (p - δ) q ×ˢ closedBall p δ ×ˢ univ))
    (hetaDot_cont : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun s ↦ eta s q'.2.1 q'.2.2) q'.1)
      (Icc (p - δ) q ×ˢ closedBall p δ ×ˢ univ))
    (hetaDot_diff : ∀ t ∈ Icc (p - δ) q, ∀ q' ∈ closedBall p δ ×ˢ univ,
      DifferentiableAt ℝ
        (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun s ↦ eta s p'.1 p'.2) t) q')
    (hetaDot_fderiv : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun s ↦ eta s p'.1 p'.2) q'.1)
          (q'.2.1, q'.2.2))
      (Icc (p - δ) q ×ˢ closedBall p δ ×ˢ univ)) :
    HasDerivAt
      (fun r ↦ simplifiedFirstVariation f R T z theta eta lam r q (x + (r - p) • v))
      (inner ℝ (gradient T (z q p x))
          (deriv (fun r ↦ eta q r x) p + fderiv ℝ (fun y' ↦ eta q p y') x v) +
        inner ℝ (lam p p x) (deriv (fun s ↦ eta s p x) p) +
        (∫ t in p..q, inner ℝ
          ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
            gradient (fun z' ↦ R t z' (theta t p x)) (z t p x))
          (deriv (fun r ↦ eta t r x) p + fderiv ℝ (fun y' ↦ eta t p y') x v)) -
        ∫ t in p..q, inner ℝ (lam t p x)
          (deriv (fun r ↦ deriv (fun s ↦ eta s r x) t) p +
            fderiv ℝ (fun y' ↦ deriv (fun s ↦ eta s p y') t) x v))
      p := by
  let E := EuclideanSpace ℝ (Fin N)
  let U := EuclideanSpace ℝ (Fin M)
  let J : Set ℝ := Icc (p - δ) q
  let y : ℝ → E := fun r ↦ x + (r - p) • v
  have hyp : y p = x := by simp [y]
  let etaDot : ℝ → ℝ → E → E := fun t r y' ↦ deriv (fun s ↦ eta s r y') t
  obtain ⟨hz_c, hz'_c, hz_d, _⟩ := hasDerivAt_field_along x v hδ hz_cont hz_diff hz_fderiv
  obtain ⟨hth_c, hth'_c, hth_d, _⟩ :=
    hasDerivAt_field_along x v hδ htheta_cont htheta_diff htheta_fderiv
  obtain ⟨hlam_c, hlam'_c, hlam_d, _⟩ :=
    hasDerivAt_field_along x v hδ hlam_cont hlam_diff hlam_fderiv
  obtain ⟨heta_c, heta'_c, heta_d, heta_p⟩ :=
    hasDerivAt_field_along x v hδ heta_cont heta_diff heta_fderiv
  obtain ⟨hetaDot_c, hetaDot'_c, hetaDot_d, hetaDot_p⟩ :=
    hasDerivAt_field_along (K := etaDot) x v hδ hetaDot_cont hetaDot_diff hetaDot_fderiv
  obtain ⟨hDf_c, hDf'_c, hDf_d⟩ := hasDerivAt_comp_fderiv_along (inlCompL E U E)
    (fun t w u' ↦ fderiv ℝ (fun z' ↦ f t z' u') w)
    (fun t ht zu ↦ fderiv_fst_eq_comp_inl ((hf_c2 t ht).differentiable (by simp) zu))
    hf_c2 hf_fderiv hf_fderiv2 hz_c hz'_c hz_d hth_c hth'_c hth_d
  obtain ⟨hgradR_c, hgradR'_c, hgradR_d⟩ := hasDerivAt_comp_fderiv_along (gradFstL E U)
    (fun t w u' ↦ gradient (fun z' ↦ R t z' u') w)
    (fun t ht zu ↦ gradient_fst_eq_comp ((hR_c2 t ht).differentiable (by simp) zu))
    hR_c2 hR_fderiv hR_fderiv2 hz_c hz'_c hz_d hth_c hth'_c hth_d
  let z'_r := fun r t ↦ fderiv ℝ (fun p' : ℝ × E ↦ z t p'.1 p'.2) (r, y r) (1, v)
  let u'_r := fun r t ↦ fderiv ℝ (fun p' : ℝ × E ↦ theta t p'.1 p'.2) (r, y r) (1, v)
  let lam'_r := fun r t ↦ fderiv ℝ (fun p' : ℝ × E ↦ lam t p'.1 p'.2) (r, y r) (1, v)
  let eta'_r := fun r t ↦ fderiv ℝ (fun p' : ℝ × E ↦ eta t p'.1 p'.2) (r, y r) (1, v)
  let etaDot'_r := fun r t ↦ fderiv ℝ (fun p' : ℝ × E ↦ etaDot t p'.1 p'.2) (r, y r) (1, v)
  let Df_r := fun r t ↦ fderiv ℝ (fun w ↦ f t w (theta t r (y r))) (z t r (y r))
  let Df'_r := fun r t ↦ inlCompL E U E (fderiv ℝ (fun zu : E × U ↦
    fderiv ℝ (fun zu' : E × U ↦ f t zu'.1 zu'.2) zu) (z t r (y r), theta t r (y r))
    (z'_r r t, u'_r r t))
  let gradRz_r := fun r t ↦ gradient (fun w ↦ R t w (theta t r (y r))) (z t r (y r))
  let gradRz'_r := fun r t ↦ gradFstL E U (fderiv ℝ (fun zu : E × U ↦
    fderiv ℝ (fun zu' : E × U ↦ R t zu'.1 zu'.2) zu) (z t r (y r), theta t r (y r))
    (z'_r r t, u'_r r t))
  let H : ℝ → ℝ → ℝ := fun r t ↦
    inner ℝ (lam t r (y r)) (Df_r r t (eta t r (y r)) - etaDot t r (y r)) +
      inner ℝ (gradRz_r r t) (eta t r (y r))
  let H' : ℝ → ℝ → ℝ := fun r t ↦
    inner ℝ (lam'_r r t) (Df_r r t (eta t r (y r)) - etaDot t r (y r)) +
      inner ℝ (lam t r (y r))
        (Df'_r r t (eta t r (y r)) + Df_r r t (eta'_r r t) - etaDot'_r r t) +
      (inner ℝ (gradRz'_r r t) (eta t r (y r)) + inner ℝ (gradRz_r r t) (eta'_r r t))
  have hH_c : ContinuousOn (fun q' : ℝ × ℝ ↦ H q'.1 q'.2) (closedBall p δ ×ˢ J) :=
    (ContinuousOn.inner (𝕜 := ℝ) hlam_c ((hDf_c.clm_apply heta_c).sub hetaDot_c)).add
      (ContinuousOn.inner (𝕜 := ℝ) hgradR_c heta_c)
  have hH'_c : ContinuousOn (fun q' : ℝ × ℝ ↦ H' q'.1 q'.2) (closedBall p δ ×ˢ J) :=
    ((ContinuousOn.inner (𝕜 := ℝ) hlam'_c ((hDf_c.clm_apply heta_c).sub hetaDot_c)).add
      (ContinuousOn.inner (𝕜 := ℝ) hlam_c
        (((hDf'_c.clm_apply heta_c).add (hDf_c.clm_apply heta'_c)).sub hetaDot'_c))).add
      ((ContinuousOn.inner (𝕜 := ℝ) hgradR'_c heta_c).add
        (ContinuousOn.inner (𝕜 := ℝ) hgradR_c heta'_c))
  have hH_d : ∀ r ∈ ball p δ, ∀ t ∈ J, HasDerivAt (fun r' ↦ H r' t) (H' r t) r := by
    intro r hr t ht
    have hd := ((hlam_d r hr t ht).inner ℝ
      (((hDf_d r hr t ht).clm_apply (heta_d r hr t ht)).sub (hetaDot_d r hr t ht))).add
      ((hgradR_d r hr t ht).inner ℝ (heta_d r hr t ht))
    refine hd.congr_deriv ?_
    simp only [Pi.sub_apply]
    dsimp only [y, H', Df_r, Df'_r, gradRz_r, gradRz'_r, etaDot, z'_r, u'_r, lam'_r, eta'_r,
      etaDot'_r]
    ring
  have hcb_sub_J : closedBall p δ ⊆ J := fun r hr ↦ by
    have := abs_le.mp (mem_closedBall_iff_norm.mp hr); exact ⟨by linarith, by linarith⟩
  have hpq_sub_J : Icc p q ⊆ J := Icc_subset_Icc_left (by linarith)
  have hL_deriv := hasDerivAt_integral_lower_self hδ (hH_c.mono (Set.prod_mono_right hcb_sub_J))
  have hL_val : -H p p = inner ℝ (lam p p x) (deriv (fun s ↦ eta s p x) p) := by
    simp only [H, Df_r, gradRz_r, hyp, heta_init, map_zero, zero_sub,
      inner_neg_right, inner_zero_right, add_zero, neg_neg, etaDot]
  have hB_deriv := hasDerivAt_integral_of_continuousOn_deriv hpq hδ
    (hH_c.mono (Set.prod_mono_right hpq_sub_J)) (hH'_c.mono (Set.prod_mono_right hpq_sub_J))
    fun r hr t ht ↦ hH_d r hr t (hpq_sub_J (Ioc_subset_Icc_self ht))
  have heta_p' : ∀ t ∈ J,
      fderiv ℝ (fun p' : ℝ × E ↦ eta t p'.1 p'.2) (p, x) (1, v) =
        deriv (fun r ↦ eta t r x) p + fderiv ℝ (fun y' ↦ eta t p y') x v := fun t ht ↦ by
    simpa only [sub_self, zero_smul, add_zero] using heta_p t ht
  have hetaDot_p' : ∀ t ∈ J,
      fderiv ℝ (fun p' : ℝ × E ↦ etaDot t p'.1 p'.2) (p, x) (1, v) =
        deriv (fun r ↦ deriv (fun s ↦ eta s r x) t) p +
          fderiv ℝ (fun y' ↦ deriv (fun s ↦ eta s p y') t) x v := fun t ht ↦ by
    simpa only [sub_self, zero_smul, add_zero, etaDot] using hetaDot_p t ht
  have hlam_p : ContinuousOn (fun t ↦ lam t p x) (Icc p q) :=
    (hlam_c.comp ((continuousOn_const (c := p)).prodMk continuousOn_id)
      fun t ht ↦ ⟨mem_closedBall_self hδ.le, hpq_sub_J ht⟩).congr fun t _ ↦ by
        simp only [Function.comp_apply, id_eq, sub_self, zero_smul, add_zero]
  have h_int1 : IntervalIntegrable (fun t ↦ inner ℝ
      ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x))
      (deriv (fun r ↦ eta t r x) p + fderiv ℝ (fun y' ↦ eta t p y') x v)) volume p q := by
    have hDf_p : ContinuousOn (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x))
        (Icc p q) :=
      (hDf_c.comp ((continuousOn_const (c := p)).prodMk continuousOn_id)
        fun t ht ↦ ⟨mem_closedBall_self hδ.le, hpq_sub_J ht⟩).congr fun t _ ↦ by
          simp only [Function.comp_apply, id_eq, sub_self, zero_smul, add_zero]; rfl
    have hadj : ContinuousOn
        (fun t ↦ (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x))
        (Icc p q) :=
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E)
        (F := E)).continuous.comp_continuousOn hDf_p).clm_apply hlam_p
    have hgradR_p : ContinuousOn
        (fun t ↦ gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (Icc p q) :=
      (hgradR_c.comp ((continuousOn_const (c := p)).prodMk continuousOn_id)
        fun t ht ↦ ⟨mem_closedBall_self hδ.le, hpq_sub_J ht⟩).congr fun t _ ↦ by
          simp only [Function.comp_apply, id_eq, sub_self, zero_smul, add_zero]; rfl
    have heta'_p : ContinuousOn
        (fun t ↦ deriv (fun r ↦ eta t r x) p + fderiv ℝ (fun y' ↦ eta t p y') x v)
        (Icc p q) :=
      (heta'_c.comp ((continuousOn_const (c := p)).prodMk continuousOn_id)
        fun t ht ↦ ⟨mem_closedBall_self hδ.le, hpq_sub_J ht⟩).congr fun t ht ↦ by
          rw [← heta_p' t (hpq_sub_J ht)]
          simp only [Function.comp_apply, id_eq, sub_self, zero_smul, add_zero]; rfl
    exact (ContinuousOn.inner (𝕜 := ℝ) (hadj.add hgradR_p) heta'_p).intervalIntegrable_of_Icc
      (μ := volume) hpq.le
  have h_int2 : IntervalIntegrable (fun t ↦ inner ℝ (lam t p x)
      (deriv (fun r ↦ deriv (fun s ↦ eta s r x) t) p +
        fderiv ℝ (fun y' ↦ deriv (fun s ↦ eta s p y') t) x v)) volume p q := by
    have hetaDot'_p : ContinuousOn
        (fun t ↦ deriv (fun r ↦ deriv (fun s ↦ eta s r x) t) p +
          fderiv ℝ (fun y' ↦ deriv (fun s ↦ eta s p y') t) x v) (Icc p q) :=
      (hetaDot'_c.comp ((continuousOn_const (c := p)).prodMk continuousOn_id)
        fun t ht ↦ ⟨mem_closedBall_self hδ.le, hpq_sub_J ht⟩).congr fun t ht ↦ by
          rw [← hetaDot_p' t (hpq_sub_J ht)]
          simp only [Function.comp_apply, id_eq, sub_self, zero_smul, add_zero]; rfl
    exact (ContinuousOn.inner (𝕜 := ℝ) hlam_p hetaDot'_p).intervalIntegrable_of_Icc
      (μ := volume) hpq.le
  have hB_eq : (∫ t in p..q, H' p t) =
      (∫ t in p..q, inner ℝ
        ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
          gradient (fun z' ↦ R t z' (theta t p x)) (z t p x))
        (deriv (fun r ↦ eta t r x) p + fderiv ℝ (fun y' ↦ eta t p y') x v)) -
        ∫ t in p..q, inner ℝ (lam t p x)
          (deriv (fun r ↦ deriv (fun s ↦ eta s r x) t) p +
            fderiv ℝ (fun y' ↦ deriv (fun s ↦ eta s p y') t) x v) := by
    rw [← intervalIntegral.integral_sub h_int1 h_int2]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_self q] with t hne hmem
    rw [uIoc_of_le hpq.le] at hmem
    have ht_J : t ∈ J := hpq_sub_J (Ioc_subset_Icc_self hmem)
    have hz0 : z'_r p t = 0 := (hz_d p (mem_ball_self hδ) t ht_J).unique (hz_imbed t hmem)
    have hu0 : u'_r p t = 0 := (hth_d p (mem_ball_self hδ) t ht_J).unique (htheta_imbed t hmem)
    have hlam0 : lam'_r p t = 0 := (hlam_d p (mem_ball_self hδ) t ht_J).unique (hlam_imbed t hmem)
    have hDf0 : Df'_r p t = 0 := by
      dsimp only [Df'_r]
      rw [hz0, hu0, show ((0 : E), (0 : U)) = (0 : E × U) from rfl, map_zero, map_zero]
    have hgradR0 : gradRz'_r p t = 0 := by
      dsimp only [gradRz'_r]
      rw [hz0, hu0, show ((0 : E), (0 : U)) = (0 : E × U) from rfl, map_zero, map_zero]
    simp only [H', hlam0, hDf0, hgradR0, zero_apply, zero_add, inner_zero_left,
      Df_r, gradRz_r, eta'_r, etaDot'_r, hyp]
    rw [← heta_p' t ht_J, ← hetaDot_p' t ht_J, inner_add_left, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  have hC_deriv : HasDerivAt (fun r ↦ inner ℝ (gradient T (z q r (y r))) (eta q r (y r)))
      (inner ℝ (gradient T (z q p x))
        (deriv (fun r ↦ eta q r x) p + fderiv ℝ (fun y' ↦ eta q p y') x v)) p := by
    have hq_J : q ∈ J := ⟨by linarith, le_rfl⟩
    have hT_diff' : HasFDerivAt (gradient T) (fderiv ℝ (gradient T) (z q p (y p)))
        (z q p (y p)) := by
      rw [hyp]; exact hT_diff.hasFDerivAt
    have hgradT_q := (hT_diff'.comp_hasDerivAt (f := fun r ↦ z q r (y r)) p
      (hz_imbed q ⟨hpq, le_rfl⟩)).congr_deriv (ContinuousLinearMap.map_zero _)
    have hC := hgradT_q.inner ℝ (heta_d p (mem_ball_self hδ) q hq_J)
    refine hC.congr_deriv ?_
    simp only [Function.comp_apply, y, sub_self, zero_smul, add_zero, inner_zero_left]
    rw [heta_p' q hq_J]
  have h_sum_eq :
      (fun r ↦ simplifiedFirstVariation f R T z theta eta lam r q (y r)) =ᶠ[𝓝 p]
        fun r ↦ (∫ t in r..p, H r t) + (∫ t in p..q, H r t) +
          inner ℝ (gradient T (z q r (y r))) (eta q r (y r)) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds p hδ) fun r hr ↦ ?_
    have hr_cb : r ∈ closedBall p δ := ball_subset_closedBall hr
    have h_int_rp : IntervalIntegrable (H r) volume r p :=
      ((hH_c.comp (continuousOn_const.prodMk continuousOn_id)
        fun (_ : ℝ) ht ↦ ⟨hr_cb, hcb_sub_J ht⟩).mono fun t ht ↦ by
          rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_le]
          have := abs_le.mp (mem_closedBall_iff_norm.mp hr_cb)
          rcases mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
        ).intervalIntegrable
    have h_int_pq : IntervalIntegrable (H r) volume p q :=
      (hH_c.comp (continuousOn_const.prodMk continuousOn_id)
        fun (_ : ℝ) ht ↦ ⟨hr_cb, hpq_sub_J ht⟩).intervalIntegrable_of_Icc hpq.le
    have hrq : r ≤ q := by have := abs_le.mp (mem_closedBall_iff_norm.mp hr_cb); linarith
    have h1_int : IntervalIntegrable
        (fun t ↦ inner ℝ (lam t r (y r))
          ((fderiv ℝ (fun z' ↦ f t z' (theta t r (y r))) (z t r (y r))) (eta t r (y r)) -
            deriv (fun s ↦ eta s r (y r)) t)) volume r q :=
      ((ContinuousOn.inner (𝕜 := ℝ) hlam_c
        ((hDf_c.clm_apply heta_c).sub hetaDot_c)).comp (continuousOn_const.prodMk continuousOn_id)
        fun (_ : ℝ) ht ↦ ⟨hr_cb, Icc_subset_Icc_left (hcb_sub_J hr_cb).1 ht⟩
      ).intervalIntegrable_of_Icc (μ := volume) hrq
    have h2_int : IntervalIntegrable
        (fun t ↦ inner ℝ (gradient (fun z' ↦ R t z' (theta t r (y r))) (z t r (y r)))
          (eta t r (y r))) volume r q :=
      ((ContinuousOn.inner (𝕜 := ℝ) hgradR_c heta_c).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun (_ : ℝ) ht ↦ ⟨hr_cb, Icc_subset_Icc_left (hcb_sub_J hr_cb).1 ht⟩
      ).intervalIntegrable_of_Icc (μ := volume) hrq
    dsimp only
    rw [simplifiedFirstVariation_apply, ← intervalIntegral.integral_add h1_int h2_int,
      (intervalIntegral.integral_add_adjacent_intervals h_int_rp h_int_pq).symm]
  have h_tot := ((hL_deriv.add hB_deriv).add hC_deriv).congr_of_eventuallyEq h_sum_eq
  rw [hL_val, hB_eq] at h_tot
  convert h_tot using 1; ring

/-- **Auxiliary Variational Identity under Invariant Imbedding (Appendix E.6,
, sign-repaired)**: under invariant imbedding of `z, theta, lam` on
`[p₀, q]`, differentiating `simplifiedFirstVariation` yields the sign-repaired auxiliary
equation. -/
theorem auxiliary_variational_identity_of_imbedding {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {eta lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ p q : ℝ} (x : EuclideanSpace ℝ (Fin N)) (hp : p ∈ Ioo p₀ q)
    (hflow : IsFlowConsistent z theta p₀ q)
    (hcomp_left : ∀ r ∈ Icc p₀ p, ∀ s ∈ Icc p q,
      z s r (z r p x) = z s p x ∧ theta s r (z r p x) = theta s p x)
    (hz_traj : IsStateTrajectory f z theta p q x)
    (hz_deriv : HasDerivAt (fun r ↦ z r p x) (inimDrift f theta p x) p)
    (hlam_traj : ∀ r ∈ Icc p₀ q, ∀ y', IsAdjointTrajectory f R T z theta lam r q y')
    (hf_c2 : ∀ t ∈ Icc p₀ q,
      ContDiff ℝ 2 fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ f t zu.1 zu.2)
    (hf_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          f q'.1 zu.1 zu.2) q'.2)
      (Icc p₀ q ×ˢ univ ×ˢ univ))
    (hf_fderiv2 : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          fderiv ℝ (fun zu' : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
            f q'.1 zu'.1 zu'.2) zu) q'.2)
      (Icc p₀ q ×ˢ univ ×ˢ univ))
    (hR_c2 : ∀ t ∈ Icc p₀ q,
      ContDiff ℝ 2 fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ R t zu.1 zu.2)
    (hR_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          R q'.1 zu.1 zu.2) q'.2)
      (Icc p₀ q ×ˢ univ ×ˢ univ))
    (hR_fderiv2 : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          fderiv ℝ (fun zu' : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
            R q'.1 zu'.1 zu'.2) zu) q'.2)
      (Icc p₀ q ×ˢ univ ×ˢ univ))
    (hT_diff : DifferentiableAt ℝ (gradient T) (z q p x))
    (hz_cont : ContinuousOn (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ z q'.1 q'.2.1 q'.2.2)
      (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
    (hz_diff : ∀ t ∈ Icc p₀ q, ∀ q' ∈ Icc p₀ q ×ˢ univ,
      DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z t p'.1 p'.2) q')
    (hz_fderiv : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z q'.1 p'.1 p'.2) (q'.2.1, q'.2.2))
      (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
    (htheta_cont : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ theta q'.1 q'.2.1 q'.2.2)
      (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
    (htheta_diff : ∀ t ∈ Icc p₀ q, ∀ q' ∈ Icc p₀ q ×ˢ univ,
      DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ theta t p'.1 p'.2) q')
    (htheta_fderiv : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ theta q'.1 p'.1 p'.2) (q'.2.1, q'.2.2))
      (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
    (hlam_cont : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ lam q'.1 q'.2.1 q'.2.2)
      (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
    (hlam_diff : ∀ t ∈ Icc p₀ q, ∀ q' ∈ Icc p₀ q ×ˢ univ,
      DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam t p'.1 p'.2) q')
    (hlam_fderiv : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam q'.1 p'.1 p'.2) (q'.2.1, q'.2.2))
      (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
    (heta_init : ∀ r ∈ Icc p₀ q, ∀ y', eta r r y' = 0)
    (heta_cont : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ eta q'.1 q'.2.1 q'.2.2)
      (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
    (heta_diff : ∀ t ∈ Icc p₀ q, ∀ q' ∈ Icc p₀ q ×ˢ univ,
      DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ eta t p'.1 p'.2) q')
    (heta_fderiv : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ eta q'.1 p'.1 p'.2) (q'.2.1, q'.2.2))
      (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
    (heta_diff_t : ∀ t ∈ Icc p₀ q, ∀ r ∈ Icc p₀ q, ∀ y', DifferentiableAt ℝ (fun s ↦ eta s r y') t)
    (hetaDot_cont : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun s ↦ eta s q'.2.1 q'.2.2) q'.1)
      (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
    (hetaDot_diff : ∀ t ∈ Icc p₀ q, ∀ q' ∈ Icc p₀ q ×ˢ univ,
      DifferentiableAt ℝ
        (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun s ↦ eta s p'.1 p'.2) t) q')
    (hetaDot_fderiv : ContinuousOn
      (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun s ↦ eta s p'.1 p'.2) q'.1)
          (q'.2.1, q'.2.2))
      (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ)) :
    inner ℝ (gradient T (z q p x))
        (deriv (fun r ↦ eta q r x) p +
          fderiv ℝ (fun y' ↦ eta q p y') x (inimDrift f theta p x)) +
      inner ℝ (lam p p x) (deriv (fun s ↦ eta s p x) p) +
      (∫ t in p..q, inner ℝ
        ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
          gradient (fun z' ↦ R t z' (theta t p x)) (z t p x))
        (deriv (fun r ↦ eta t r x) p +
          fderiv ℝ (fun y' ↦ eta t p y') x (inimDrift f theta p x))) -
      ∫ t in p..q, inner ℝ (lam t p x)
        (deriv (fun r ↦ deriv (fun s ↦ eta s r x) t) p +
          fderiv ℝ (fun y' ↦ deriv (fun s ↦ eta s p y') t) x (inimDrift f theta p x)) = 0 := by
  let E := EuclideanSpace ℝ (Fin N)
  let U := EuclideanSpace ℝ (Fin M)
  let δ : ℝ := min (p - p₀) (q - p) / 2
  have hpq : p < q := hp.2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hp.1) (sub_pos.mpr hp.2))
  have hpδ_le : p + δ ≤ q := by dsimp only [δ]; linarith [min_le_right (p - p₀) (q - p)]
  have hp₀δ : p₀ ≤ p - δ := by
    dsimp only [δ]; linarith [min_le_left (p - p₀) (q - p), hp.1]
  have hJ_sub : Icc (p - δ) q ⊆ Icc p₀ q := Icc_subset_Icc_left hp₀δ
  have hcb_sub : closedBall p δ ⊆ Icc p₀ q := fun r hr ↦ by
    have := abs_le.mp (mem_closedBall_iff_norm.mp hr); exact ⟨by linarith, by linarith⟩
  have hS_sub : Icc (p - δ) q ×ˢ closedBall p δ ×ˢ (univ : Set E) ⊆ Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ :=
    Set.prod_mono hJ_sub (Set.prod_mono hcb_sub Subset.rfl)
  let v : E := inimDrift f theta p x
  let y : ℝ → E := fun r ↦ x + (r - p) • v
  have hyp : y p = x := by simp [y]
  have hy_deriv : ∀ r, HasDerivAt y v r := fun r ↦ by
    simpa only [one_smul] using (((hasDerivAt_id' r).sub_const p).smul_const v).const_add x
  have hDf_fn : ∀ {r}, r ∈ Icc p₀ q → ∀ y',
      ContinuousOn (fun s ↦ fderiv ℝ (fun z' ↦ f s z' (theta s r y')) (z s r y')) (Icc r q) := by
    intro r hr y'
    have hzr := hz_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := (r, y'))))
      fun (_ : ℝ) hs ↦ ⟨Icc_subset_Icc_left hr.1 hs, hr, mem_univ _⟩
    have hthr := htheta_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := (r, y'))))
      fun (_ : ℝ) hs ↦ ⟨Icc_subset_Icc_left hr.1 hs, hr, mem_univ _⟩
    exact continuousOn_comp_fderiv_along (inlCompL E U E)
      (fun t w u' ↦ fderiv ℝ (fun z' ↦ f t z' u') w)
      (fun t ht zu ↦ fderiv_fst_eq_comp_inl ((hf_c2 t (Icc_subset_Icc_left hr.1 ht)).differentiable
        (by simp) zu))
      hzr hthr (hf_fderiv.mono (Set.prod_mono (Icc_subset_Icc_left hr.1) Subset.rfl))
  have hz_imbed : ∀ t ∈ Ioc p q, HasDerivAt (fun r ↦ z t r (y r)) 0 p := fun t ht ↦
    have hdiff := hz_diff t ⟨hp.1.le.trans ht.1.le, ht.2⟩ (p, x) ⟨⟨hp.1.le, hp.2.le⟩, mem_univ _⟩
    hasDerivAt_imbed_line hyp (hy_deriv p) hdiff
      (thm_forward_interior hp.1.le ht.1 ht.2 hflow hz_traj hdiff)
  have hth_imbed : ∀ t ∈ Ioc p q, HasDerivAt (fun r ↦ theta t r (y r)) 0 p := fun t ht ↦
    have hdiff := htheta_diff t ⟨hp.1.le.trans ht.1.le, ht.2⟩ (p, x)
      ⟨⟨hp.1.le, hp.2.le⟩, mem_univ _⟩
    hasDerivAt_imbed_line hyp (hy_deriv p) hdiff
      (control_invariant_imbedding_interior hp.1.le ht.1 ht.2 hflow hz_traj hdiff)
  have hlam_imbed : ∀ t ∈ Ioc p q, HasDerivAt (fun r ↦ lam t r (y r)) 0 p := fun t ht ↦
    have hdiff := hlam_diff t ⟨hp.1.le.trans ht.1.le, ht.2⟩ (p, x) ⟨⟨hp.1.le, hp.2.le⟩, mem_univ _⟩
    hasDerivAt_imbed_line hyp (hy_deriv p) hdiff
      (adjoint_invariant_imbedding_interior ⟨hp.1, ht.1⟩ ht.2 hflow hcomp_left
        hz_traj.init hz_deriv (fun r hr ↦ hlam_traj r (Icc_subset_Icc_right ht.2 hr) (z r p x))
        (hDf_fn ⟨hp.1.le, hp.2.le⟩ x) hdiff)
  have hderiv := auxiliary_variational_identity x v hpq hδ hpδ_le
    (fun t ht ↦ hf_c2 t (hJ_sub ht)) (hf_fderiv.mono (Set.prod_mono hJ_sub Subset.rfl))
    (hf_fderiv2.mono (Set.prod_mono hJ_sub Subset.rfl))
    (fun t ht ↦ hR_c2 t (hJ_sub ht)) (hR_fderiv.mono (Set.prod_mono hJ_sub Subset.rfl))
    (hR_fderiv2.mono (Set.prod_mono hJ_sub Subset.rfl)) hT_diff
    (hz_cont.mono hS_sub) (fun t ht q' hq' ↦ hz_diff t (hJ_sub ht) q' ⟨hcb_sub hq'.1, hq'.2⟩)
    (hz_fderiv.mono hS_sub) hz_imbed
    (htheta_cont.mono hS_sub)
    (fun t ht q' hq' ↦ htheta_diff t (hJ_sub ht) q' ⟨hcb_sub hq'.1, hq'.2⟩)
    (htheta_fderiv.mono hS_sub) hth_imbed
    (hlam_cont.mono hS_sub)
    (fun t ht q' hq' ↦ hlam_diff t (hJ_sub ht) q' ⟨hcb_sub hq'.1, hq'.2⟩)
    (hlam_fderiv.mono hS_sub) hlam_imbed (heta_init p ⟨hp.1.le, hp.2.le⟩ x)
    (heta_cont.mono hS_sub) (fun t ht q' hq' ↦ heta_diff t (hJ_sub ht) q' ⟨hcb_sub hq'.1, hq'.2⟩)
    (heta_fderiv.mono hS_sub) (hetaDot_cont.mono hS_sub)
    (fun t ht q' hq' ↦ hetaDot_diff t (hJ_sub ht) q' ⟨hcb_sub hq'.1, hq'.2⟩)
    (hetaDot_fderiv.mono hS_sub)
  have hzero_ev :
      (fun r ↦ simplifiedFirstVariation f R T z theta eta lam r q (y r)) =ᶠ[𝓝 p] fun _ ↦ 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds p hδ) fun r hr ↦ ?_
    have hr_p₀q : r ∈ Icc p₀ q := hcb_sub (ball_subset_closedBall hr)
    have hzr_cont := hz_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := (r, y r))))
      fun (_ : ℝ) hs ↦ ⟨Icc_subset_Icc_left hr_p₀q.1 hs, hr_p₀q, mem_univ _⟩
    have hthr_cont :=
      htheta_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := (r, y r))))
        fun (_ : ℝ) hs ↦ ⟨Icc_subset_Icc_left hr_p₀q.1 hs, hr_p₀q, mem_univ _⟩
    have hgradRr := continuousOn_comp_fderiv_along (gradFstL E U)
      (fun t w u' ↦ gradient (fun z' ↦ R t z' u') w)
      (fun t ht zu ↦ gradient_fst_eq_comp
        ((hR_c2 t (Icc_subset_Icc_left hr_p₀q.1 ht)).differentiable (by simp) zu))
      hzr_cont hthr_cont (hR_fderiv.mono (Set.prod_mono (Icc_subset_Icc_left hr_p₀q.1) Subset.rfl))
    have hetar_cont := heta_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := (r, y r))))
      fun (_ : ℝ) hs ↦ ⟨Icc_subset_Icc_left hr_p₀q.1 hs, hr_p₀q, mem_univ _⟩
    have hetaDotr_int : IntervalIntegrable
        (fun s ↦ deriv (fun s' ↦ eta s' r (y r)) s) volume r q :=
      (hetaDot_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := (r, y r))))
        fun (_ : ℝ) hs ↦ ⟨Icc_subset_Icc_left hr_p₀q.1 hs, hr_p₀q, mem_univ _⟩
      ).intervalIntegrable_of_Icc (μ := volume) hr_p₀q.2
    exact simplifiedFirstVariation_eq_zero_of_isAdjointTrajectory hr_p₀q.2
      (hlam_traj r hr_p₀q (y r)) (heta_init r hr_p₀q (y r)) hetar_cont
      (fun t ht ↦ heta_diff_t t (Icc_subset_Icc_left hr_p₀q.1 (Ioo_subset_Icc_self ht))
        r hr_p₀q (y r))
      hetaDotr_int (hDf_fn hr_p₀q (y r)) hgradRr
  exact hderiv.unique ((hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq hzero_ev)

/-- **Sign-Erratum Counterexample for Appendix E.6**: on
`EuclideanSpace ℝ (Fin 1)` over `[-1, 1]` with `p = 0, q = 1`, `f = 0`, `R = 0`, `T(z) = z_0`,
`z(t; p, x) = x`, `lam(t; p, x) = e_0`, `theta = 0`, and `\eta(t; p, x) = (t - p)^2 e_0`, the
printed `+` form evaluates to `-4 ≠ 0` while the repaired `-` form evaluates to `0`. -/
theorem appendix_e6_aux_eq_sign_counterexample (x : EuclideanSpace ℝ (Fin 1)) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let R : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
    let T : EuclideanSpace ℝ (Fin 1) → ℝ := fun z' ↦ inner ℝ z' e₀
    let z : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ y ↦ y
    let theta : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let lam : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ e₀
    let eta : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t p _ ↦ (t - p) ^ 2 • e₀
    IsFlowConsistent z theta (-1) 1 ∧
    (∀ r ≤ (1 : ℝ), ∀ y',
      IsStateTrajectory f z theta r 1 y' ∧ IsAdjointTrajectory f R T z theta lam r 1 y') ∧
    (∀ r ≤ (1 : ℝ), ∀ y', simplifiedFirstVariation f R T z theta eta lam r 1 y' = 0) ∧
    (inner ℝ (gradient T (z 1 0 x))
        (deriv (fun r ↦ eta 1 r x) 0 +
          fderiv ℝ (fun y' ↦ eta 1 0 y') x (inimDrift f theta 0 x)) +
      inner ℝ (lam 0 0 x) (deriv (fun s ↦ eta s 0 x) 0) +
      (∫ t in (0 : ℝ)..1, inner ℝ
        ((fderiv ℝ (fun z' ↦ f t z' (theta t 0 x)) (z t 0 x)).adjoint (lam t 0 x) +
          gradient (fun z' ↦ R t z' (theta t 0 x)) (z t 0 x))
        (deriv (fun r ↦ eta t r x) 0 +
          fderiv ℝ (fun y' ↦ eta t 0 y') x (inimDrift f theta 0 x))) +
      ∫ t in (0 : ℝ)..1, inner ℝ (lam t 0 x)
        (deriv (fun r ↦ deriv (fun s ↦ eta s r x) t) 0 +
          fderiv ℝ (fun y' ↦ deriv (fun s ↦ eta s 0 y') t) x (inimDrift f theta 0 x))) ≠ 0 ∧
    (inner ℝ (gradient T (z 1 0 x))
        (deriv (fun r ↦ eta 1 r x) 0 +
          fderiv ℝ (fun y' ↦ eta 1 0 y') x (inimDrift f theta 0 x)) +
      inner ℝ (lam 0 0 x) (deriv (fun s ↦ eta s 0 x) 0) +
      (∫ t in (0 : ℝ)..1, inner ℝ
        ((fderiv ℝ (fun z' ↦ f t z' (theta t 0 x)) (z t 0 x)).adjoint (lam t 0 x) +
          gradient (fun z' ↦ R t z' (theta t 0 x)) (z t 0 x))
        (deriv (fun r ↦ eta t r x) 0 +
          fderiv ℝ (fun y' ↦ eta t 0 y') x (inimDrift f theta 0 x))) -
      ∫ t in (0 : ℝ)..1, inner ℝ (lam t 0 x)
        (deriv (fun r ↦ deriv (fun s ↦ eta s r x) t) 0 +
          fderiv ℝ (fun y' ↦ deriv (fun s ↦ eta s 0 y') t) x (inimDrift f theta 0 x))) = 0 := by
  intro e₀ f R T z theta lam eta
  have he₀_norm : inner ℝ e₀ e₀ = (1 : ℝ) := by simp [e₀]
  have hgradT : ∀ y, gradient T y = e₀ := fun y ↦ ext_inner_right ℝ fun w ↦ by
    rw [inner_gradient_eq_fderiv,
      show T = (innerSL ℝ e₀ : EuclideanSpace ℝ (Fin 1) → ℝ) from
        funext fun z' ↦ by simp [T, real_inner_comm],
      ContinuousLinearMap.fderiv]
    simp [real_inner_comm]
  have hDf0 : ∀ t z' u', fderiv ℝ (fun w ↦ f t w u') z' = 0 := fun _ z' _ ↦
    (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 1)) z').fderiv
  have hgradR0 : ∀ t z' u', gradient (fun w ↦ R t w u') z' = 0 := fun _ z' _ ↦
    ext_inner_right ℝ fun w ↦ by
      rw [inner_gradient_eq_fderiv, (hasFDerivAt_const (0 : ℝ) z').fderiv]; simp
  have htraj : ∀ r ≤ (1 : ℝ), ∀ y',
      IsStateTrajectory f z theta r 1 y' ∧ IsAdjointTrajectory f R T z theta lam r 1 y' := by
    intro r _ y'
    refine ⟨⟨rfl, fun t _ ↦ (hasDerivAt_const t y').hasDerivWithinAt⟩,
      ⟨(hgradT _).symm, fun t _ ↦ ?_⟩⟩
    simp only [adjointRhs_apply, hDf0, hgradR0, LinearIsometryEquiv.map_zero,
      zero_apply, add_zero, neg_zero]
    exact (hasDerivAt_const t e₀).hasDerivWithinAt
  have heta_s : ∀ t r y', HasDerivAt (fun s ↦ eta s r y') ((2 * (t - r)) • e₀) t := fun t r y' ↦ by
    simpa only [eta] using (by simpa using ((hasDerivAt_id t).sub_const r).fun_pow 2 :
      HasDerivAt (fun s : ℝ ↦ (s - r) ^ 2) (2 * (t - r)) t).smul_const e₀
  have heta_r_1 : deriv (fun r ↦ eta 1 r x) 0 = (-2 : ℝ) • e₀ :=
    ((by simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).fun_pow 2 :
      HasDerivAt (fun r : ℝ ↦ ((1 : ℝ) - r) ^ 2) (-2) 0).smul_const e₀).deriv
  have heta_s_0 : deriv (fun s ↦ eta s 0 x) 0 = 0 := by simpa using (heta_s 0 0 x).deriv
  have hetaDot_r : ∀ t, deriv (fun r ↦ deriv (fun s ↦ eta s r x) t) 0 = (-2 : ℝ) • e₀ := fun t ↦ by
    rw [show (fun r ↦ deriv (fun s ↦ eta s r x) t) = fun r ↦ (2 * (t - r)) • e₀ from
      funext fun r ↦ (heta_s t r x).deriv]
    exact ((by simpa using ((hasDerivAt_id (0 : ℝ)).const_sub t).const_mul 2 :
      HasDerivAt (fun r : ℝ ↦ 2 * (t - r)) (-2) 0).smul_const e₀).deriv
  have heta_y0 : ∀ t, fderiv ℝ (fun y' ↦ eta t 0 y') x = 0 := fun t ↦
    (hasFDerivAt_const (eta t 0 x) x).fderiv
  have hetaDot_y0 : ∀ t, fderiv ℝ (fun y' ↦ deriv (fun s ↦ eta s 0 y') t) x = 0 := fun t ↦ by
    rw [show (fun y' ↦ deriv (fun s ↦ eta s 0 y') t) = fun _ ↦ (2 * (t - 0)) • e₀ from
      funext fun y' ↦ (heta_s t 0 y').deriv]
    exact (hasFDerivAt_const _ x).fderiv
  have hsfv : ∀ r ≤ (1 : ℝ), ∀ y', simplifiedFirstVariation f R T z theta eta lam r 1 y' = 0 := by
    intro r hr y'
    have hDfr : (fun t ↦ fderiv ℝ (fun z' ↦ f t z' (theta t r y')) (z t r y')) = fun _ ↦ 0 :=
      funext fun t ↦ hDf0 t (z t r y') (theta t r y')
    have hgradRr : (fun t ↦ gradient (fun z' ↦ R t z' (theta t r y')) (z t r y')) = fun _ ↦ 0 :=
      funext fun t ↦ hgradR0 t (z t r y') (theta t r y')
    refine simplifiedFirstVariation_eq_zero_of_isAdjointTrajectory hr (htraj r hr y').2
      (by simp [eta])
      (((continuous_id.sub continuous_const).pow 2).smul continuous_const).continuousOn
      (fun t _ ↦ (heta_s t r y').differentiableAt) ?_ (hDfr ▸ continuousOn_const)
      (hgradRr ▸ continuousOn_const)
    rw [show (fun t ↦ deriv (fun s ↦ eta s r y') t) = fun t ↦ (2 * (t - r)) • e₀ from
      funext fun t ↦ (heta_s t r y').deriv]
    exact (((continuous_const.mul (continuous_id.sub continuous_const)).smul
      continuous_const).continuousOn).intervalIntegrable_of_Icc (μ := volume) hr
  have hterm : inner ℝ (gradient T (z 1 0 x))
      (deriv (fun r ↦ eta 1 r x) 0 + fderiv ℝ (fun y' ↦ eta 1 0 y') x (inimDrift f theta 0 x)) =
      (-2 : ℝ) := by
    rw [hgradT, heta_r_1, heta_y0 1, zero_apply, add_zero, inner_smul_right, he₀_norm, mul_one]
  have hp_term : inner ℝ (lam 0 0 x) (deriv (fun s ↦ eta s 0 x) 0) = 0 := by
    rw [heta_s_0, inner_zero_right]
  have hint1 : (∫ t in (0 : ℝ)..1, inner ℝ
      ((fderiv ℝ (fun z' ↦ f t z' (theta t 0 x)) (z t 0 x)).adjoint (lam t 0 x) +
        gradient (fun z' ↦ R t z' (theta t 0 x)) (z t 0 x))
      (deriv (fun r ↦ eta t r x) 0 +
        fderiv ℝ (fun y' ↦ eta t 0 y') x (inimDrift f theta 0 x))) = 0 := by
    trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
    · refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [hDf0, LinearIsometryEquiv.map_zero, zero_apply, hgradR0,
        add_zero, inner_zero_left]
    · simp
  have hint2 : (∫ t in (0 : ℝ)..1, inner ℝ (lam t 0 x)
      (deriv (fun r ↦ deriv (fun s ↦ eta s r x) t) 0 +
        fderiv ℝ (fun y' ↦ deriv (fun s ↦ eta s 0 y') t) x (inimDrift f theta 0 x))) =
      (-2 : ℝ) := by
    trans ∫ _ in (0 : ℝ)..1, (-2 : ℝ)
    · refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hetaDot_r t, hetaDot_y0 t, zero_apply, add_zero]
      simp only [lam, inner_smul_right, he₀_norm, mul_one]
    · simp
  refine ⟨by rw [isFlowConsistent_iff]; intro _ _ _ _ _ _ _ _ _; exact ⟨rfl, rfl⟩,
    htraj, hsfv, ?_, ?_⟩ <;> · rw [hterm, hp_term, hint1, hint2]; norm_num

/-- `j`-th coordinate linear basis variation `\eta_j(t; p, x) = (t - p) e_j` used in
Appendix E.7. -/
noncomputable def basisVariation {N : ℕ} (j : Fin N) (t p : ℝ)
    (_ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (t - p) • EuclideanSpace.single j (1 : ℝ)

/-- Definitional unfolding of `basisVariation`. -/
lemma basisVariation_def {N : ℕ} (j : Fin N) :
    basisVariation j = fun t p _ ↦ (t - p) • EuclideanSpace.single j (1 : ℝ) := rfl

/-- Pointwise evaluation of `basisVariation`. -/
@[simp, grind =]
lemma basisVariation_apply {N : ℕ} (j : Fin N) (t p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    basisVariation j t p x = (t - p) • EuclideanSpace.single j (1 : ℝ) := rfl

section BasisAdjointInit

variable {N M : ℕ}
  {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
  {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
  {T : EuclideanSpace ℝ (Fin N) → ℝ}
  {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
  {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {p₀ p q : ℝ} (x : EuclideanSpace ℝ (Fin N)) (hp : p ∈ Ioo p₀ q)
  (hflow : IsFlowConsistent z theta p₀ q)
  (hcomp_left : ∀ r ∈ Icc p₀ p, ∀ s ∈ Icc p q,
    z s r (z r p x) = z s p x ∧ theta s r (z r p x) = theta s p x)
  (hz_traj : IsStateTrajectory f z theta p q x)
  (hz_deriv : HasDerivAt (fun r ↦ z r p x) (inimDrift f theta p x) p)
  (hlam_traj : ∀ r ∈ Icc p₀ q, ∀ y', IsAdjointTrajectory f R T z theta lam r q y')
  (hf_c2 : ∀ t ∈ Icc p₀ q,
    ContDiff ℝ 2 fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ f t zu.1 zu.2)
  (hf_fderiv : ContinuousOn
    (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 zu.1 zu.2) q'.2)
    (Icc p₀ q ×ˢ univ ×ˢ univ))
  (hf_fderiv2 : ContinuousOn
    (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu' : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          f q'.1 zu'.1 zu'.2) zu) q'.2)
    (Icc p₀ q ×ˢ univ ×ˢ univ))
  (hR_c2 : ∀ t ∈ Icc p₀ q,
    ContDiff ℝ 2 fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ R t zu.1 zu.2)
  (hR_fderiv : ContinuousOn
    (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        R q'.1 zu.1 zu.2) q'.2)
    (Icc p₀ q ×ˢ univ ×ˢ univ))
  (hR_fderiv2 : ContinuousOn
    (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu' : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          R q'.1 zu'.1 zu'.2) zu) q'.2)
    (Icc p₀ q ×ˢ univ ×ˢ univ))
  (hT_diff : DifferentiableAt ℝ (gradient T) (z q p x))
  (hz_cont : ContinuousOn (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ z q'.1 q'.2.1 q'.2.2)
    (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
  (hz_diff : ∀ t ∈ Icc p₀ q, ∀ q' ∈ Icc p₀ q ×ˢ univ,
    DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z t p'.1 p'.2) q')
  (hz_fderiv : ContinuousOn
    (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
      fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z q'.1 p'.1 p'.2) (q'.2.1, q'.2.2))
    (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
  (htheta_cont : ContinuousOn
    (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ theta q'.1 q'.2.1 q'.2.2)
    (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
  (htheta_diff : ∀ t ∈ Icc p₀ q, ∀ q' ∈ Icc p₀ q ×ˢ univ,
    DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ theta t p'.1 p'.2) q')
  (htheta_fderiv : ContinuousOn
    (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
      fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ theta q'.1 p'.1 p'.2) (q'.2.1, q'.2.2))
    (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
  (hlam_cont : ContinuousOn
    (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦ lam q'.1 q'.2.1 q'.2.2)
    (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))
  (hlam_diff : ∀ t ∈ Icc p₀ q, ∀ q' ∈ Icc p₀ q ×ˢ univ,
    DifferentiableAt ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam t p'.1 p'.2) q')
  (hlam_fderiv : ContinuousOn
    (fun q' : ℝ × ℝ × EuclideanSpace ℝ (Fin N) ↦
      fderiv ℝ (fun p' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lam q'.1 p'.1 p'.2) (q'.2.1, q'.2.2))
    (Icc p₀ q ×ˢ Icc p₀ q ×ˢ univ))

include hp hflow hcomp_left hz_traj hz_deriv hlam_traj hf_c2 hf_fderiv hf_fderiv2 hR_c2 hR_fderiv
  hR_fderiv2 hT_diff hz_cont hz_diff hz_fderiv htheta_cont htheta_diff htheta_fderiv hlam_cont
  hlam_diff hlam_fderiv

/-- **Backward Adjoint Integral Equation via Basis Variations (Appendix E.7,
)**: instantiating `auxiliary_variational_identity_of_imbedding` on
`basisVariation j` (`j : Fin N`) recovers the integral formula for `\lambda(p; p, x)`. -/
theorem adjoint_init_from_basis_variations :
    lam p p x = gradient T (z q p x) +
      ∫ t in p..q, ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) := by
  let E := EuclideanSpace ℝ (Fin N)
  let U := EuclideanSpace ℝ (Fin M)
  have hz_px := hz_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := (p, x))))
    fun (_ : ℝ) ht ↦ ⟨Icc_subset_Icc_left hp.1.le ht, Ioo_subset_Icc_self hp, mem_univ _⟩
  have hth_px := htheta_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := (p, x))))
    fun (_ : ℝ) ht ↦ ⟨Icc_subset_Icc_left hp.1.le ht, Ioo_subset_Icc_self hp, mem_univ _⟩
  have hlam_px := hlam_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := (p, x))))
    fun (_ : ℝ) ht ↦ ⟨Icc_subset_Icc_left hp.1.le ht, Ioo_subset_Icc_self hp, mem_univ _⟩
  have hDf_px := continuousOn_comp_fderiv_along (inlCompL E U E)
    (fun t w u' ↦ fderiv ℝ (fun z' ↦ f t z' u') w)
    (fun t ht zu ↦ fderiv_fst_eq_comp_inl ((hf_c2 t (Icc_subset_Icc_left hp.1.le ht)).differentiable
      (by simp) zu))
    hz_px hth_px (hf_fderiv.mono (Set.prod_mono (Icc_subset_Icc_left hp.1.le) Subset.rfl))
  have hgradR_px := continuousOn_comp_fderiv_along (gradFstL E U)
    (fun t w u' ↦ gradient (fun z' ↦ R t z' u') w)
    (fun t ht zu ↦ gradient_fst_eq_comp ((hR_c2 t (Icc_subset_Icc_left hp.1.le ht)).differentiable
      (by simp) zu))
    hz_px hth_px (hR_fderiv.mono (Set.prod_mono (Icc_subset_Icc_left hp.1.le) Subset.rfl))
  have h_int : IntervalIntegrable
      (fun t ↦ (fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) volume p q :=
    ((((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_continuousOn
      hDf_px).clm_apply hlam_px).add hgradR_px).intervalIntegrable_of_Icc (μ := volume) hp.2.le
  ext j
  let ej : E := EuclideanSpace.single j (1 : ℝ)
  have heta_s : ∀ t r y', HasDerivAt (fun s ↦ basisVariation j s r y') ej t := fun t r y' ↦ by
    simpa [basisVariation_apply] using ((hasDerivAt_id t).sub_const r).smul_const ej
  have heta_r : ∀ t, HasDerivAt (fun r ↦ basisVariation j t r x) (-ej) p := fun t ↦ by
    simpa [basisVariation_apply] using ((hasDerivAt_id p).const_sub t).smul_const ej
  have heta_fd : ∀ t q', fderiv ℝ (fun p' : ℝ × E ↦ basisVariation j t p'.1 p'.2) q' =
      -(ContinuousLinearMap.fst ℝ ℝ E).smulRight ej := fun t q' ↦ by
    have hfd : HasFDerivAt (fun p' : ℝ × E ↦ basisVariation j t p'.1 p'.2)
        ((-(ContinuousLinearMap.fst ℝ ℝ E)).smulRight ej) q' :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E) (p := q')).const_sub t).smul_const ej
    rw [hfd.fderiv]
    exact ContinuousLinearMap.ext fun v ↦ by simp
  have hetaDot_fn : ∀ t r y', deriv (fun s ↦ basisVariation j s r y') t = ej := fun t r y' ↦
    (heta_s t r y').deriv
  have haux := auxiliary_variational_identity_of_imbedding (eta := basisVariation j) x hp hflow
    hcomp_left hz_traj hz_deriv hlam_traj hf_c2 hf_fderiv hf_fderiv2 hR_c2 hR_fderiv hR_fderiv2
    hT_diff hz_cont hz_diff hz_fderiv htheta_cont htheta_diff htheta_fderiv
    hlam_cont hlam_diff hlam_fderiv (fun r _ y' ↦ by simp [basisVariation_apply])
    ((continuous_fst.sub (continuous_fst.comp continuous_snd)).smul continuous_const).continuousOn
    (fun t _ q' _ ↦ (((differentiableAt_const t).sub differentiableAt_fst).smul_const ej))
    (continuousOn_const.congr fun q' _ ↦ heta_fd q'.1 (q'.2.1, q'.2.2))
    (fun t _ r _ y' ↦ (heta_s t r y').differentiableAt)
    (continuousOn_const.congr fun q' _ ↦ hetaDot_fn q'.1 q'.2.1 q'.2.2)
    (fun t _ _ _ ↦ by simp_rw [hetaDot_fn]; exact differentiableAt_const ej)
    (continuousOn_const.congr fun q' _ ↦ by
      rw [show (fun p' : ℝ × E ↦ deriv (fun s ↦ basisVariation j s p'.1 p'.2) q'.1) = fun _ ↦ ej
        from funext fun p' ↦ hetaDot_fn q'.1 p'.1 p'.2,
        (hasFDerivAt_const ej (q'.2.1, q'.2.2)).fderiv])
  have hy0 : ∀ t, fderiv ℝ (fun y' ↦ basisVariation j t p y') x = 0 := fun t ↦
    (hasFDerivAt_const (basisVariation j t p x) x).fderiv
  have hdot_r0 : ∀ t, deriv (fun r ↦ deriv (fun s ↦ basisVariation j s r x) t) p = 0 := fun t ↦ by
    simp_rw [hetaDot_fn]; exact deriv_const p ej
  have hdot_y0 : ∀ t, fderiv ℝ (fun y' ↦ deriv (fun s ↦ basisVariation j s p y') t) x = 0 :=
    fun t ↦ by simp_rw [hetaDot_fn]; exact (hasFDerivAt_const ej x).fderiv
  simp only [hy0, hdot_r0, hdot_y0, zero_apply, add_zero, inner_zero_right,
    intervalIntegral.integral_zero, sub_zero] at haux
  simp only [hetaDot_fn, (heta_r _).deriv] at haux
  have hint_comm : (∫ t in p..q, inner ℝ
      ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) (-ej)) =
      -inner ℝ (∫ t in p..q,
        ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
          gradient (fun z' ↦ R t z' (theta t p x)) (z t p x))) ej := by
    simp_rw [inner_neg_right, intervalIntegral.integral_neg]
    congr 1
    have hclm := ((InnerProductSpace.toDual ℝ E) ej).intervalIntegral_comp_comm h_int
    simp only [InnerProductSpace.toDual_apply_apply] at hclm
    simp_rw [fun w ↦ real_inner_comm w ej] at hclm
    exact hclm
  rw [inner_neg_right, hint_comm] at haux
  have hinner_eq : inner ℝ (lam p p x) ej =
      inner ℝ (gradient T (z q p x)) ej +
        inner ℝ (∫ t in p..q,
          ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
            gradient (fun z' ↦ R t z' (theta t p x)) (z t p x))) ej := by linarith
  have hcoord : ∀ w : E, w j = inner ℝ w ej := fun w ↦ by
    rw [← EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_apply, real_inner_comm]
  rw [hcoord (lam p p x), hinner_eq, ← inner_add_left]
  exact (hcoord _).symm

/-- Coordinatewise form of `adjoint_init_from_basis_variations` (`Appendix E.7`). -/
theorem adjoint_init_from_basis_variations_coord (j : Fin N) :
    lam p p x j = (gradient T (z q p x) +
      ∫ t in p..q, ((fderiv ℝ (fun z' ↦ f t z' (theta t p x)) (z t p x)).adjoint (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x))) j :=
  congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w j)
    (adjoint_init_from_basis_variations x hp hflow hcomp_left hz_traj hz_deriv hlam_traj
      hf_c2 hf_fderiv hf_fderiv2 hR_c2 hR_fderiv hR_fderiv2 hT_diff hz_cont hz_diff hz_fderiv
      htheta_cont htheta_diff htheta_fderiv hlam_cont hlam_diff hlam_fderiv)

/-- Matrix-transpose form of `adjoint_init_from_basis_variations` (`Appendix E.7`). -/
theorem adjoint_init_from_basis_variations_matrix :
    lam p p x = gradient T (z q p x) +
      ∫ t in p..q, (Matrix.toEuclideanLin
          (jacobian (fun z' ↦ f t z' (theta t p x)) (z t p x))ᵀ (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) := by
  simpa only [toEuclideanLin_jacobian_transpose] using
    adjoint_init_from_basis_variations x hp hflow hcomp_left hz_traj hz_deriv hlam_traj
      hf_c2 hf_fderiv hf_fderiv2 hR_c2 hR_fderiv hR_fderiv2 hT_diff hz_cont hz_diff hz_fderiv
      htheta_cont htheta_diff htheta_fderiv hlam_cont hlam_diff hlam_fderiv

/-- Backward-integral (`q..p`) matrix-transpose form of `adjoint_init_from_basis_variations`
matching the orientation of  in Appendix E.7. -/
theorem adjoint_init_from_basis_variations_backward :
    lam p p x = gradient T (z q p x) -
      ∫ t in q..p, (Matrix.toEuclideanLin
          (jacobian (fun z' ↦ f t z' (theta t p x)) (z t p x))ᵀ (lam t p x) +
        gradient (fun z' ↦ R t z' (theta t p x)) (z t p x)) := by
  rw [adjoint_init_from_basis_variations_matrix x hp hflow hcomp_left hz_traj hz_deriv hlam_traj
    hf_c2 hf_fderiv hf_fderiv2 hR_c2 hR_fderiv hR_fderiv2 hT_diff
    hz_cont hz_diff hz_fderiv htheta_cont htheta_diff htheta_fderiv hlam_cont hlam_diff hlam_fderiv,
    intervalIntegral.integral_symm p q, sub_neg_eq_add]

end BasisAdjointInit

end AppendixE6E7

end Papers.arxiv_2202_00113

end
