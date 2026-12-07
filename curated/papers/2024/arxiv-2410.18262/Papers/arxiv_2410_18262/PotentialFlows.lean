module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priscilla Canizares, Davide Murari,
   Carola-Bibiane Schönlieb, Ferdia Sherry, Zakhar Shumaylov, "Hamiltonian Matching for
   Symplectic Neural Integrators", arXiv:2410.18262 (v1), https://arxiv.org/abs/2410.18262.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18262.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Position and Momentum Potential Flows and Hamiltonian Composition

Formalization of Section 2.1 and
Proposition 1 (`\label{pr:symplectic}`, Polterovich 2001 Proposition 1.4.D) of Canizares,
Murari, Schönlieb, Sherry, and Shumaylov, *Hamiltonian Matching for Symplectic Neural
Integrators* (`arXiv:2410.18262v1`), proved under standard Lean axioms on top of
`Papers.arxiv_2410_18262.Defs` and `PaperLib.Dynamics.Hamiltonian.FlowComposition`.

## Main declarations

- Flow composition recall: `differentiable_composedHamiltonian`, `isExactHamiltonianFlow_compFlow`,
  `isExactHamiltonianFlow_compFlow_of_contDiff`, `isExactHamiltonianFlow_compFlow_of_contDiff2_ode`,
  `isExactHamiltonianFlow_add_time_const`, `eq_add_const_of_isExactHamiltonianFlow_eq`.
- Position/momentum potential flows: `posHamiltonian_apply`, `momHamiltonian_apply`,
  `posFlow_apply`, `posFlow_zero`, `posFlowInv_apply`, `posFlowEquiv_apply`,
  `posFlowEquiv_symm_apply`, `differentiable_posHamiltonian`, `isExactHamiltonianFlow_posFlowEquiv`,
  `momFlow_apply`, `momFlow_zero`, `momFlowInv_apply`, `momFlowEquiv_apply`,
  `momFlowEquiv_symm_apply`, `differentiable_momHamiltonian`, `isExactHamiltonianFlow_momFlowEquiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_18262

open ContinuousLinearMap InnerProductSpace MeasureTheory PaperLib TauCeti
open scoped InnerProductSpace Gradient ContDiff

noncomputable section

section FlowCompositionRecall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Spatial differentiability of the composed Hamiltonian $H_t^3$. -/
theorem differentiable_composedHamiltonian {H₂ H₁ : ℝ → V × V → ℝ} {φ₂ : ℝ → V × V ≃ V × V}
    {t : ℝ} (hH₂ : Differentiable ℝ (H₂ t)) (hH₁ : Differentiable ℝ (H₁ t))
    (hφ₂ : IsExactHamiltonianFlow H₂ φ₂) :
    Differentiable ℝ (composedHamiltonian H₂ H₁ φ₂ t) :=
  Dynamics.Hamiltonian.differentiable_composedHamiltonian hH₂ hH₁ hφ₂

/-- Composition $\psi_t = \phi_{2, t} \circ \phi_{1, t}$ of two exact time-dependent
Hamiltonian flows is the exact flow of $H_t^3(x) = H_t^2(x) + H_t^1(\phi_{2, t}^{-1}(x))$. -/
theorem isExactHamiltonianFlow_compFlow {H₁ H₂ : ℝ → V × V → ℝ}
    {φ₁ φ₂ : ℝ → V × V ≃ V × V}
    (hH₁ : ∀ t, Differentiable ℝ (H₁ t)) (hH₂ : ∀ t, Differentiable ℝ (H₂ t))
    (hφ₁ : IsExactHamiltonianFlow H₁ φ₁) (hφ₂ : IsExactHamiltonianFlow H₂ φ₂) :
    IsExactHamiltonianFlow (composedHamiltonian H₂ H₁ φ₂) (compFlow φ₂ φ₁) :=
  Dynamics.Hamiltonian.isExactHamiltonianFlow_compFlow hH₁ hH₂ hφ₁ hφ₂

/-- Exact Hamiltonian flow composition under joint $C^1$ regularity of $H^1$ and $H^2$. -/
theorem isExactHamiltonianFlow_compFlow_of_contDiff {H₁ H₂ : ℝ → V × V → ℝ}
    {φ₁ φ₂ : ℝ → V × V ≃ V × V}
    (hH₁ : ContDiff ℝ 1 (Function.uncurry H₁)) (hH₂ : ContDiff ℝ 1 (Function.uncurry H₂))
    (hφ₁ : IsExactHamiltonianFlow H₁ φ₁) (hφ₂ : IsExactHamiltonianFlow H₂ φ₂) :
    IsExactHamiltonianFlow (composedHamiltonian H₂ H₁ φ₂) (compFlow φ₂ φ₁) :=
  Dynamics.Hamiltonian.isExactHamiltonianFlow_compFlow_of_contDiff hH₁ hH₂ hφ₁ hφ₂

/-- Pure-ODE $C^2$ Hamiltonian flow composition, deriving symplecticity automatically via
Poincaré's theorem without an explicit symplecticity assumption. -/
theorem isExactHamiltonianFlow_compFlow_of_contDiff2_ode {H₁ H₂ : ℝ → V × V → ℝ}
    {φ₁ φ₂ : ℝ → V × V ≃ V × V}
    (hH₁ : ∀ t, ContDiff ℝ 2 (H₁ t)) (hH₂ : ∀ t, ContDiff ℝ 2 (H₂ t))
    (hφ₁ : ContDiff ℝ 2 (fun p : ℝ × (V × V) ↦ φ₁ p.1 p.2))
    (hφ₂ : ContDiff ℝ 2 (fun p : ℝ × (V × V) ↦ φ₂ p.1 p.2))
    (hinv₁ : ∀ t, Differentiable ℝ (φ₁ t).symm) (hinv₂ : ∀ t, Differentiable ℝ (φ₂ t).symm)
    (hzero₁ : ∀ x, φ₁ 0 x = x) (hzero₂ : ∀ x, φ₂ 0 x = x)
    (hode₁ : ∀ t x, HasDerivAt (fun s ↦ φ₁ s x) (hamiltonianGradField (H₁ t) (φ₁ t x)) t)
    (hode₂ : ∀ t x, HasDerivAt (fun s ↦ φ₂ s x) (hamiltonianGradField (H₂ t) (φ₂ t x)) t) :
    IsExactHamiltonianFlow (composedHamiltonian H₂ H₁ φ₂) (compFlow φ₂ φ₁) :=
  Dynamics.Hamiltonian.isExactHamiltonianFlow_compFlow_of_contDiff2_ode
    hH₁ hH₂ hφ₁ hφ₂ hinv₁ hinv₂ hzero₁ hzero₂ hode₁ hode₂

/-- Adding a purely time-dependent offset $c(t)$ to a Hamiltonian leaves its exact flow
unchanged. -/
theorem isExactHamiltonianFlow_add_time_const {H : ℝ → V × V → ℝ}
    {φ : ℝ → V × V ≃ V × V} (hφ : IsExactHamiltonianFlow H φ) (c : ℝ → ℝ) :
    IsExactHamiltonianFlow (fun t x ↦ H t x + c t) φ :=
  hφ.add_time_const c

/-- Any two spatially differentiable time-dependent Hamiltonians generating the same exact flow
differ at each time $t$ by at most a spatial constant. -/
theorem eq_add_const_of_isExactHamiltonianFlow_eq {H₁ H₂ : ℝ → V × V → ℝ}
    {φ : ℝ → V × V ≃ V × V}
    (hH₁ : ∀ t, Differentiable ℝ (H₁ t)) (hH₂ : ∀ t, Differentiable ℝ (H₂ t))
    (hφ₁ : IsExactHamiltonianFlow H₁ φ) (hφ₂ : IsExactHamiltonianFlow H₂ φ)
    (t : ℝ) (x y : V × V) :
    H₁ t x - H₂ t x = H₁ t y - H₂ t y :=
  Dynamics.Hamiltonian.eq_add_const_of_isExactHamiltonianFlow_eq hH₁ hH₂ hφ₁ hφ₂ t x y

end FlowCompositionRecall

section PotentialFlows

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma gradient_slice_eq_toDual_symm_spatialFDeriv {U : ℝ → V → ℝ}
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (t : ℝ) (q : V) :
    ∇ (U t) q = (toDual ℝ V).symm (spatialFDeriv (𝕜 := ℝ) (Function.uncurry U) q t) := by
  have hd : DifferentiableAt ℝ (Function.uncurry U) (t, q) :=
    (hU.differentiable (by decide)) (t, q)
  exact congrArg (toDual ℝ V).symm (fderiv_timeSlice hd)

private lemma contDiff_uncurry_gradient {U : ℝ → V → ℝ}
    (hU : ContDiff ℝ 2 (Function.uncurry U)) :
    ContDiff ℝ 1 (fun p : ℝ × V ↦ ∇ (U p.1) p.2) := by
  have hfun : (fun p : ℝ × V ↦ ∇ (U p.1) p.2) =
      fun p : ℝ × V ↦ (toDual ℝ V).symm
        ((fderiv ℝ (Function.uncurry U) p).comp (inr ℝ ℝ V)) := by
    funext ⟨t, q⟩
    rw [gradient_slice_eq_toDual_symm_spatialFDeriv hU t q, spatialFDeriv_def]
  rw [hfun]
  have hf : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry U)) :=
    hU.fderiv_right (m := 1) (by norm_num)
  exact (toDual ℝ V).symm.contDiff.comp (hf.clm_comp contDiff_const)

private lemma differentiable_gradient_slice {U : ℝ → V → ℝ}
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (t : ℝ) :
    Differentiable ℝ (fun q : V ↦ ∇ (U t) q) :=
  ((contDiff_uncurry_gradient hU).comp (contDiff_prodMk_right t)).differentiable one_ne_zero

omit [FiniteDimensional ℝ V] in
private lemma deriv_time_eq_timeFDeriv {U : ℝ → V → ℝ}
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (t : ℝ) (q : V) :
    _root_.deriv (fun s ↦ U s q) t = timeFDeriv (Function.uncurry U) t q :=
  (hasDerivAt_parameterCurve ((hU.differentiable (by decide)) (t, q))).deriv

omit [FiniteDimensional ℝ V] in
private lemma differentiable_deriv_time {U : ℝ → V → ℝ}
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (t : ℝ) :
    Differentiable ℝ (fun q : V ↦ _root_.deriv (fun s ↦ U s q) t) := by
  have heq : (fun q : V ↦ _root_.deriv (fun s ↦ U s q) t) =
      timeFDeriv (Function.uncurry U) t :=
    funext (deriv_time_eq_timeFDeriv hU t)
  rw [heq]
  exact fun q ↦ (hU.contDiffAt (x := (t, q))).differentiableAt_timeFDeriv

private lemma hasDerivAt_gradient_slice {U : ℝ → V → ℝ}
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (t : ℝ) (q : V) :
    HasDerivAt (fun s ↦ ∇ (U s) q)
      (∇ (fun q' ↦ _root_.deriv (fun s ↦ U s q') t) q) t := by
  have hG : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry U) (t, q) := by
    simpa [minSmoothness_of_isRCLikeNormedField] using hU.contDiffAt
  have hspat := hasDerivAt_spatialFDeriv hG
  have hcomp := (toDual ℝ V).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hspat
  have htime : (fun q' ↦ _root_.deriv (fun s ↦ U s q') t) =
      timeFDeriv (Function.uncurry U) t :=
    funext (deriv_time_eq_timeFDeriv hU t)
  convert hcomp using 1
  · funext s
    exact gradient_slice_eq_toDual_symm_spatialFDeriv hU s q
  · rw [htime]; rfl

private lemma inner_fderiv_gradient_comm {f : V → ℝ} (hf : ContDiff ℝ 2 f) (q u w : V) :
    ⟪fderiv ℝ (∇ f) q u, w⟫_ℝ = ⟪fderiv ℝ (∇ f) q w, u⟫_ℝ := by
  have hgrad_diff : DifferentiableAt ℝ (∇ f) q := by
    have h1 : ContDiff ℝ 1 (∇ f) :=
      (toDual ℝ V).symm.contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))
    exact (h1.differentiable one_ne_zero) q
  have hcomp : HasFDerivAt (fderiv ℝ f)
      ((toDual ℝ V).toContinuousLinearMap.comp (fderiv ℝ (∇ f) q)) q := by
    rw [← toDual_comp_gradient]
    exact (toDual ℝ V).toContinuousLinearMap.hasFDerivAt.comp q hgrad_diff.hasFDerivAt
  have h1 : ⟪fderiv ℝ (∇ f) q u, w⟫_ℝ = fderiv ℝ (fderiv ℝ f) q u w := by
    change toDual ℝ V (fderiv ℝ (∇ f) q u) w = _; rw [hcomp.fderiv]; rfl
  have h2 : ⟪fderiv ℝ (∇ f) q w, u⟫_ℝ = fderiv ℝ (fderiv ℝ f) q w u := by
    change toDual ℝ V (fderiv ℝ (∇ f) q w) u = _; rw [hcomp.fderiv]; rfl
  rw [h1, h2]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u w

theorem posFlow_zero (Vp : ℝ → V → ℝ) (x : V × V) : posFlow Vp 0 x = x := by
  ext <;> simp [posFlow_apply]

omit [FiniteDimensional ℝ V] in
/-- For a $C^2$ position potential $V_{\mathrm{p}}$, `posHamiltonian Vp t` is spatially
differentiable at every time $t$. -/
theorem differentiable_posHamiltonian {Vp : ℝ → V → ℝ}
    (hVp : ContDiff ℝ 2 (Function.uncurry Vp)) (t : ℝ) :
    Differentiable ℝ (posHamiltonian Vp t) := by
  rw [show posHamiltonian Vp t = (fun q ↦ _root_.deriv (fun s ↦ Vp s q) t) ∘ Prod.fst from
    funext (posHamiltonian_apply Vp t)]
  exact (differentiable_deriv_time hVp t).comp differentiable_fst

/-- For every jointly $C^2$ position potential $V_{\mathrm{p}} : \mathbb{R} \to V \to \mathbb{R}$,
`posFlowEquiv Vp` is the exact time-dependent Hamiltonian flow (starting from time $0$) of
$H_{\mathrm{p}, t}(q, p) = \dot{V}_{\mathrm{p}}(t, q)$. -/
theorem isExactHamiltonianFlow_posFlowEquiv {Vp : ℝ → V → ℝ}
    (hVp : ContDiff ℝ 2 (Function.uncurry Vp)) :
    IsExactHamiltonianFlow (posHamiltonian Vp) (posFlowEquiv Vp) where
  apply_zero x := by ext <;> simp [posFlowEquiv_apply]
  hasDerivAt t x := by
    rw [show (fun s ↦ posFlowEquiv Vp s x) = _ from funext fun s ↦ posFlowEquiv_apply Vp s x,
      show posHamiltonian Vp t = _ from funext (posHamiltonian_apply Vp t)]
    have h2 : HasDerivAt (fun s ↦ x.2 - (∇ (Vp s) x.1 - ∇ (Vp 0) x.1))
        (0 - (∇ (fun q' ↦ _root_.deriv (fun s ↦ Vp s q') t) x.1 - 0)) t :=
      (hasDerivAt_const t x.2).sub
        ((hasDerivAt_gradient_slice hVp t x.1).sub (hasDerivAt_const t (∇ (Vp 0) x.1)))
    refine ((hasDerivAt_const t x.1).prodMk h2).congr_deriv ?_
    have hfield := hamiltonianGradField_comp_fst
      (fun q' ↦ _root_.deriv (fun s ↦ Vp s q') t) (posFlowEquiv Vp t x)
    exact (by simp : ((0 : V), (0 : V) -
      (∇ (fun q' ↦ _root_.deriv (fun s ↦ Vp s q') t) x.1 - 0)) =
      ((0 : V), -∇ (fun q' ↦ _root_.deriv (fun s ↦ Vp s q') t) (posFlowEquiv Vp t x).1)).trans
      hfield.symm
  differentiable_uncurry := by
    simp only [posFlowEquiv_apply]
    exact differentiable_snd.fst.prodMk (differentiable_snd.snd.sub
      ((((contDiff_uncurry_gradient hVp).differentiable one_ne_zero).comp
        (differentiable_fst.prodMk differentiable_snd.fst)).sub
        ((differentiable_gradient_slice hVp 0).comp differentiable_snd.fst)))
  differentiable_symm t := by
    rw [show ((posFlowEquiv Vp t).symm : V × V → V × V) = _ from
      funext (posFlowEquiv_symm_apply Vp t)]
    exact differentiable_fst.prodMk (differentiable_snd.add
      (((differentiable_gradient_slice hVp t).comp differentiable_fst).sub
        ((differentiable_gradient_slice hVp 0).comp differentiable_fst)))
  isSymplectic t x := (Dynamics.Hamiltonian.isSymplecticLinearMap_iff _).mpr fun u w ↦ by
    have hdt : HasFDerivAt (fun y : V × V ↦ ∇ (Vp t) y.1)
        ((fderiv ℝ (∇ (Vp t)) x.1).comp (fst ℝ V V)) x :=
      (differentiable_gradient_slice hVp t x.1).hasFDerivAt.comp x hasFDerivAt_fst
    have hd0 : HasFDerivAt (fun y : V × V ↦ ∇ (Vp 0) y.1)
        ((fderiv ℝ (∇ (Vp 0)) x.1).comp (fst ℝ V V)) x :=
      (differentiable_gradient_slice hVp 0 x.1).hasFDerivAt.comp x hasFDerivAt_fst
    have hflow : HasFDerivAt (posFlowEquiv Vp t)
        ((fst ℝ V V).prod (snd ℝ V V -
          ((fderiv ℝ (∇ (Vp t)) x.1).comp (fst ℝ V V) -
            (fderiv ℝ (∇ (Vp 0)) x.1).comp (fst ℝ V V)))) x := by
      rw [show (posFlowEquiv Vp t : V × V → V × V) = _ from funext (posFlowEquiv_apply Vp t)]
      exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub (hdt.sub hd0))
    rw [hflow.fderiv]
    simp only [ContinuousLinearMap.prod_apply, coe_fst', sub_apply, comp_apply, coe_snd',
      stdSymplecticForm_apply, inner_sub_left, inner_sub_right]
    rw [inner_fderiv_gradient_comm (f := Vp t) (hVp.comp (contDiff_prodMk_right t)) x.1 u.1 w.1,
      inner_fderiv_gradient_comm (f := Vp 0) (hVp.comp (contDiff_prodMk_right 0)) x.1 u.1 w.1,
      real_inner_comm u.1 (fderiv ℝ (∇ (Vp t)) x.1 w.1),
      real_inner_comm u.1 (fderiv ℝ (∇ (Vp 0)) x.1 w.1)]
    ring

theorem momFlow_zero (Vm : ℝ → V → ℝ) (x : V × V) : momFlow Vm 0 x = x := by
  ext <;> simp [momFlow_apply]

omit [FiniteDimensional ℝ V] in
/-- For a $C^2$ momentum potential $V_{\mathrm{m}}$, `momHamiltonian Vm t` is spatially
differentiable at every time $t$. -/
theorem differentiable_momHamiltonian {Vm : ℝ → V → ℝ}
    (hVm : ContDiff ℝ 2 (Function.uncurry Vm)) (t : ℝ) :
    Differentiable ℝ (momHamiltonian Vm t) := by
  rw [show momHamiltonian Vm t = (fun q ↦ _root_.deriv (fun s ↦ Vm s q) t) ∘ Prod.snd from
    funext (momHamiltonian_apply Vm t)]
  exact (differentiable_deriv_time hVm t).comp differentiable_snd

/-- For every jointly $C^2$ momentum potential $V_{\mathrm{m}} : \mathbb{R} \to V \to \mathbb{R}$,
`momFlowEquiv Vm` is the exact time-dependent Hamiltonian flow (starting from time $0$) of
$H_{\mathrm{m}, t}(q, p) = \dot{V}_{\mathrm{m}}(t, p)$. -/
theorem isExactHamiltonianFlow_momFlowEquiv {Vm : ℝ → V → ℝ}
    (hVm : ContDiff ℝ 2 (Function.uncurry Vm)) :
    IsExactHamiltonianFlow (momHamiltonian Vm) (momFlowEquiv Vm) where
  apply_zero x := by ext <;> simp [momFlowEquiv_apply]
  hasDerivAt t x := by
    rw [show (fun s ↦ momFlowEquiv Vm s x) = _ from funext fun s ↦ momFlowEquiv_apply Vm s x,
      show momHamiltonian Vm t = _ from funext (momHamiltonian_apply Vm t)]
    have h1 : HasDerivAt (fun s ↦ x.1 + (∇ (Vm s) x.2 - ∇ (Vm 0) x.2))
        (0 + (∇ (fun p' ↦ _root_.deriv (fun s ↦ Vm s p') t) x.2 - 0)) t :=
      (hasDerivAt_const t x.1).add
        ((hasDerivAt_gradient_slice hVm t x.2).sub (hasDerivAt_const t (∇ (Vm 0) x.2)))
    refine (h1.prodMk (hasDerivAt_const t x.2)).congr_deriv ?_
    have hfield := hamiltonianGradField_comp_snd
      (fun p' ↦ _root_.deriv (fun s ↦ Vm s p') t) (momFlowEquiv Vm t x)
    exact (by simp : ((0 : V) +
      (∇ (fun p' ↦ _root_.deriv (fun s ↦ Vm s p') t) x.2 - 0), (0 : V)) =
      (∇ (fun p' ↦ _root_.deriv (fun s ↦ Vm s p') t) (momFlowEquiv Vm t x).2, (0 : V))).trans
      hfield.symm
  differentiable_uncurry := by
    simp only [momFlowEquiv_apply]
    exact (differentiable_snd.fst.add
      ((((contDiff_uncurry_gradient hVm).differentiable one_ne_zero).comp
        (differentiable_fst.prodMk differentiable_snd.snd)).sub
        ((differentiable_gradient_slice hVm 0).comp differentiable_snd.snd))).prodMk
      differentiable_snd.snd
  differentiable_symm t := by
    rw [show ((momFlowEquiv Vm t).symm : V × V → V × V) = _ from
      funext (momFlowEquiv_symm_apply Vm t)]
    exact (differentiable_fst.sub
      (((differentiable_gradient_slice hVm t).comp differentiable_snd).sub
        ((differentiable_gradient_slice hVm 0).comp differentiable_snd))).prodMk differentiable_snd
  isSymplectic t x := (Dynamics.Hamiltonian.isSymplecticLinearMap_iff _).mpr fun u w ↦ by
    have hdt : HasFDerivAt (fun y : V × V ↦ ∇ (Vm t) y.2)
        ((fderiv ℝ (∇ (Vm t)) x.2).comp (snd ℝ V V)) x :=
      (differentiable_gradient_slice hVm t x.2).hasFDerivAt.comp x hasFDerivAt_snd
    have hd0 : HasFDerivAt (fun y : V × V ↦ ∇ (Vm 0) y.2)
        ((fderiv ℝ (∇ (Vm 0)) x.2).comp (snd ℝ V V)) x :=
      (differentiable_gradient_slice hVm 0 x.2).hasFDerivAt.comp x hasFDerivAt_snd
    have hflow : HasFDerivAt (momFlowEquiv Vm t)
        ((fst ℝ V V +
          ((fderiv ℝ (∇ (Vm t)) x.2).comp (snd ℝ V V) -
            (fderiv ℝ (∇ (Vm 0)) x.2).comp (snd ℝ V V))).prod (snd ℝ V V)) x := by
      rw [show (momFlowEquiv Vm t : V × V → V × V) = _ from funext (momFlowEquiv_apply Vm t)]
      exact (hasFDerivAt_fst.add (hdt.sub hd0)).prodMk hasFDerivAt_snd
    rw [hflow.fderiv]
    simp only [ContinuousLinearMap.prod_apply, add_apply, coe_fst', sub_apply, comp_apply,
      coe_snd', stdSymplecticForm_apply, inner_add_left, inner_sub_left, inner_add_right,
      inner_sub_right]
    rw [inner_fderiv_gradient_comm (f := Vm t) (hVm.comp (contDiff_prodMk_right t)) x.2 u.2 w.2,
      inner_fderiv_gradient_comm (f := Vm 0) (hVm.comp (contDiff_prodMk_right 0)) x.2 u.2 w.2,
      real_inner_comm u.2 (fderiv ℝ (∇ (Vm t)) x.2 w.2),
      real_inner_comm u.2 (fderiv ℝ (∇ (Vm 0)) x.2 w.2)]
    ring

end PotentialFlows

end

end Papers.arxiv_2410_18262
