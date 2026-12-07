module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Gopalakrishnan, Michael Neunteufel,
   "Guided modes of helical waveguides", arXiv:2506.03276 (v1),
   https://arxiv.org/abs/2506.03276v1, DOI: https://doi.org/10.1016/j.wavemoti.2025.103621.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03276.HelmholtzAnsatz

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sesquilinear Eigenoperators and Weak Formulation on Helical Waveguides

This module formalizes the sesquilinear forms $a, b, c$, the weak quadratic eigenproblem, and the
strong-weak equivalence (second part of Section 2.2, including Proposition 2.2) of Jay
Gopalakrishnan and Michael Neunteufel, *"Guided modes of helical waveguides"*,
`arXiv:2506.03276v1`, under standard Lean axioms:

1. **Sesquilinear forms and weak quadratic eigenproblem**: `sesqA`, `sesqB`, `sesqC` on
   $H^1_{0,\mathrm{loc}}(\Omega) \times \mathcal{D}(\Omega)$, `sesqC_eq_norm_sq_integral`, and
   `SolvesHelicalWeakEigenproblem`.
2. **Integration by parts, Proposition 2.2, and propagating mode witness**:
   `integral_cdiv_mul_conj_eq_neg_l2Inner`, `integral_phaseReducedLHS_mul_conj_eq`,
   `sesq_quadratic_eq_integral_weakForm3d`, `prop_weak_form_of_classical`,
   `prop_weak_form_of_classical_frontier`, `prop_classical_of_weak_form`,
   `solvesHelicalCellBVP_iff_weak`, and `exists_nonzero_propagating_mode`.

## Main declarations

- `Papers.arxiv_2506_03276.sesqA`, `Papers.arxiv_2506_03276.sesqB`,
  `Papers.arxiv_2506_03276.sesqC`, `Papers.arxiv_2506_03276.SolvesHelicalWeakEigenproblem`:
  sesquilinear forms $a, b, c$ and weak quadratic eigenproblem.
- `Papers.arxiv_2506_03276.integral_phaseReducedLHS_mul_conj_eq`,
  `Papers.arxiv_2506_03276.sesq_quadratic_eq_integral_weakForm3d`,
  `Papers.arxiv_2506_03276.prop_weak_form_of_classical`,
  `Papers.arxiv_2506_03276.prop_classical_of_weak_form`,
  `Papers.arxiv_2506_03276.solvesHelicalCellBVP_iff_weak`: weak-strong equivalence.

## Source correspondence

- `the_text.tex` (`arXiv:2506.03276v1`):
  - `\label{eq:a-b-c}` (lines 499–508): `sesqA`, `sesqB`, `sesqC`, `sesqC_eq_norm_sq_integral`.
  - Proposition 2.2 (`\label{prop:weak-form}`,
    lines 510–541): `SolvesHelicalWeakEigenproblem`, `integral_phaseReducedLHS_mul_conj_eq`,
    `sesq_quadratic_eq_integral_weakForm3d`, `prop_weak_form_of_classical`,
    `prop_weak_form_of_classical_frontier`, `prop_classical_of_weak_form`,
    `solvesHelicalCellBVP_iff_weak`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03276

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace Topology WithLp
open scoped ContDiff Distributions Gradient InnerProductSpace

/-! ### Sesquilinear Forms, Weak Eigenproblem, and Proposition 2.2 -/

/-- Stiffness-minus-mass sesquilinear form
$a(W, V) = (\nabla W, \nabla V)_\Omega - (k^2 n^2 W, V)_\Omega$ on
$H^1_{0,\mathrm{loc}}(\Omega) \times \mathcal{D}(\Omega)$. -/
noncomputable def sesqA (Ω : Opens Vec3) (k : ℝ) (n : Vec3 → ℝ)
    (W : Vec3 → ℂ) (V : 𝓓(Ω, ℂ)) : ℂ :=
  l2Inner (Ω : Set Vec3) (cweakGrad Ω W) (cgrad V) -
    l2Inner (Ω : Set Vec3) (fun x ↦ ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * W x) V

theorem sesqA_def (Ω : Opens Vec3) (k : ℝ) (n : Vec3 → ℝ)
    (W : Vec3 → ℂ) (V : 𝓓(Ω, ℂ)) :
    sesqA Ω k n W V =
      l2Inner (Ω : Set Vec3) (cweakGrad Ω W) (cgrad V) -
        l2Inner (Ω : Set Vec3) (fun x ↦ ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * W x) V := by rfl

/-- Gyroscopic first-order sesquilinear form
$b(W, V) = \mathrm{i} (W \nabla S, \nabla V)_\Omega -
\mathrm{i} (\nabla W, V \nabla S)_\Omega$. -/
noncomputable def sesqB (Ω : Opens Vec3) (S : Vec3 → ℝ)
    (W : Vec3 → ℂ) (V : 𝓓(Ω, ℂ)) : ℂ :=
  Complex.I * l2Inner (Ω : Set Vec3) (fun x ↦ W x • realVecToCVec (gradient S x)) (cgrad V) -
    Complex.I * l2Inner (Ω : Set Vec3) (cweakGrad Ω W)
      (fun x ↦ (V x : ℂ) • realVecToCVec (gradient S x))

theorem sesqB_def (Ω : Opens Vec3) (S : Vec3 → ℝ)
    (W : Vec3 → ℂ) (V : 𝓓(Ω, ℂ)) :
    sesqB Ω S W V =
      Complex.I * l2Inner (Ω : Set Vec3)
          (fun x ↦ W x • realVecToCVec (gradient S x)) (cgrad V) -
        Complex.I * l2Inner (Ω : Set Vec3) (cweakGrad Ω W)
          (fun x ↦ (V x : ℂ) • realVecToCVec (gradient S x)) := by rfl

/-- Phase-gradient quadratic sesquilinear form
$c(W, V) = (W \nabla S, V \nabla S)_\Omega$. -/
noncomputable def sesqC (Ω : Opens Vec3) (S : Vec3 → ℝ)
    (W : Vec3 → ℂ) (V : 𝓓(Ω, ℂ)) : ℂ :=
  l2Inner (Ω : Set Vec3) (fun x ↦ W x • realVecToCVec (gradient S x))
    (fun x ↦ (V x : ℂ) • realVecToCVec (gradient S x))

theorem sesqC_def (Ω : Opens Vec3) (S : Vec3 → ℝ)
    (W : Vec3 → ℂ) (V : 𝓓(Ω, ℂ)) :
    sesqC Ω S W V =
      l2Inner (Ω : Set Vec3) (fun x ↦ W x • realVecToCVec (gradient S x))
        (fun x ↦ (V x : ℂ) • realVecToCVec (gradient S x)) := by rfl

/-- Scalar integral representation $c(W, V) = \int_\Omega \|\nabla S(x)\|^2 W(x)
\overline{V(x)}\,dx$. -/
theorem sesqC_eq_norm_sq_integral (Ω : Opens Vec3) (S : Vec3 → ℝ)
    (W : Vec3 → ℂ) (V : 𝓓(Ω, ℂ)) :
    sesqC Ω S W V =
      ∫ x in (Ω : Set Vec3), (‖gradient S x‖ ^ 2 : ℂ) * W x * starRingEnd ℂ (V x) := by
  rw [sesqC_def, l2Inner_def]
  refine congrArg (integral (volume.restrict (Ω : Set Vec3))) (funext fun x ↦ ?_)
  rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_realVecToCVec]
  change starRingEnd ℂ (V x) * (W x * (‖gradient S x‖ ^ 2 : ℂ)) = _
  ring

/-- Weak quadratic eigenproblem on the helical waveguide:
$U \in H^1_{0,\mathrm{loc}}(\Omega)$ and
$a(U, V) + \beta\,b(U, V) + \beta^2\,c(U, V) = 0$ for all $V \in \mathcal{D}(\Omega)$. -/
def SolvesHelicalWeakEigenproblem (Ω : Opens Vec3) (k : ℝ) (n S : Vec3 → ℝ) (β : ℝ)
    (U : Vec3 → ℂ) : Prop :=
  MeasureTheory.MemW12ZeroLoc volume Ω U ∧
    ∀ V : 𝓓(Ω, ℂ), sesqA Ω k n U V + (β : ℂ) * sesqB Ω S U V + (β : ℂ) ^ 2 * sesqC Ω S U V = 0

theorem solvesHelicalWeakEigenproblem_def (Ω : Opens Vec3) (k : ℝ) (n S : Vec3 → ℝ)
    (β : ℝ) (U : Vec3 → ℂ) :
    SolvesHelicalWeakEigenproblem Ω k n S β U =
      (MeasureTheory.MemW12ZeroLoc volume Ω U ∧
        ∀ V : 𝓓(Ω, ℂ),
          sesqA Ω k n U V + (β : ℂ) * sesqB Ω S U V + (β : ℂ) ^ 2 * sesqC Ω S U V = 0) := by rfl

@[simp] theorem solvesHelicalWeakEigenproblem_iff {Ω : Opens Vec3} {k : ℝ} {n S : Vec3 → ℝ}
    {β : ℝ} {U : Vec3 → ℂ} :
    SolvesHelicalWeakEigenproblem Ω k n S β U ↔ MeasureTheory.MemW12ZeroLoc volume Ω U ∧
      ∀ V : 𝓓(Ω, ℂ), sesqA Ω k n U V + (β : ℂ) * sesqB Ω S U V + (β : ℂ) ^ 2 * sesqC Ω S U V = 0 :=
  by rfl

private lemma continuousOn_finset_sum' {α ι β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Set α} (I : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ I, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a I ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_mul_conj_testFunction {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : LocallyIntegrableOn g Ω volume) (V : 𝓓(Ω, ℂ)) :
    IntegrableOn (fun x ↦ g x * starRingEnd ℂ (V x)) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      volume :=
  ((TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap V).integrable_bilin
    (ContinuousLinearMap.mul ℝ ℂ).flip hg).integrableOn

private lemma integrableOn_mul_cgrad_conj_testFunction {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : LocallyIntegrableOn g Ω volume) (V : 𝓓(Ω, ℂ)) (i : Fin d) :
    IntegrableOn (fun x ↦ g x * starRingEnd ℂ (cgrad V x i))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
  let Vi : 𝓓(Ω, ℂ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) V
  have hVi_eq : ∀ x, starRingEnd ℂ (cgrad V x i) = starRingEnd ℂ (Vi x) := fun x ↦ by
    have hVdiff : DifferentiableAt ℝ (V : EuclideanSpace ℝ (Fin d) → ℂ) x :=
      V.contDiff.differentiable (by simp) x
    rw [cgrad_apply hVdiff i]
    rfl
  simp_rw [hVi_eq]
  exact integrableOn_mul_conj_testFunction hg Vi

private lemma conj_eq_re_sub_I_mul_im (z : ℂ) :
    starRingEnd ℂ z = (z.re : ℂ) - Complex.I * (z.im : ℂ) := by
  apply Complex.ext <;> simp

/-- Divergence integration by parts against the conjugate of a smooth compactly supported test
function $V \in \mathcal{D}(\Omega; \mathbb{C})$: for $F \in C^1(\Omega; \mathbb{C}^d)$,
$\int_\Omega \mathrm{div}\,F(x) \overline{V(x)}\,dx = -(F, \nabla V)_\Omega$. -/
theorem integral_cdiv_mul_conj_eq_neg_l2Inner {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → CVec d}
    (hF : ∀ i : Fin d, ContDiffOn ℝ 1 (fun x ↦ F x i) Ω) (V : 𝓓(Ω, ℂ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), cdiv F x * starRingEnd ℂ (V x) =
      -l2Inner (Ω : Set (EuclideanSpace ℝ (Fin d))) F (cgrad V) := by
  let φre : 𝓓(Ω, ℝ) := TestFunction.postcompCLM Complex.reCLM V
  let φim : 𝓓(Ω, ℝ) := TestFunction.postcompCLM Complex.imCLM V
  have hΩ : IsOpen (Ω : Set (EuclideanSpace ℝ (Fin d))) := Ω.isOpen
  have hcoord : ∀ i : Fin d,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) * starRingEnd ℂ (V x)) =
        -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            F x i * starRingEnd ℂ (cgrad V x i)) := fun i ↦ by
    let e := EuclideanSpace.single i (1 : ℝ)
    let fi : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ F y i
    let fi' : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ fderiv ℝ fi x e
    have hfi_loc : LocallyIntegrableOn fi Ω volume :=
      (hF i).continuousOn.locallyIntegrableOn hΩ.measurableSet
    have hfi'_cd : ContDiffOn ℝ 0 fi' Ω :=
      ((hF i).fderiv_of_isOpen hΩ le_rfl).clm_apply (contDiffOn_const (c := e))
    have hfi'_loc : LocallyIntegrableOn fi' Ω volume :=
      hfi'_cd.continuousOn.locallyIntegrableOn hΩ.measurableSet
    have hweak : TauCeti.HasWeakLineDerivOn volume Ω fi fi' e :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hfi_loc hfi'_loc fun x hx ↦
        (((hF i).differentiableOn one_ne_zero).differentiableAt
          (hΩ.mem_nhds hx)).hasFDerivAt.hasLineDerivAt e
    have hibp_real : ∀ φ : 𝓓(Ω, ℝ),
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ((φ : _ → ℝ) x : ℂ) * fi' x) =
          -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (fderiv ℝ (φ : _ → ℝ) x e : ℂ) * fi x) := fun φ ↦ by
      have h1 := TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (w := fi') φ
      have h2 := hweak.integral_lineDeriv_smul_eq_neg_integral_smul φ
      have h3 := TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
        (μ := volume) (w := fi) φ e
      have hld : ∀ x, lineDeriv ℝ (φ : _ → ℝ) x e = fderiv ℝ (φ : _ → ℝ) x e := fun x ↦
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      simp only [Complex.real_smul] at h1 h2 h3
      simp_rw [hld] at h2 h3
      linear_combination h1 + h2 + h3
    have hsplit_lhs : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          fi' x * starRingEnd ℂ (V x)) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (((φre : _ → ℝ) x : ℂ) * fi' x - Complex.I * (((φim : _ → ℝ) x : ℂ) * fi' x)) := by
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      have hVre : (φre : _ → ℝ) x = (V x).re := rfl
      have hVim : (φim : _ → ℝ) x = (V x).im := rfl
      rw [hVre, hVim, conj_eq_re_sub_I_mul_im]
      ring
    have hsplit_rhs : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          fi x * starRingEnd ℂ (cgrad V x i)) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((fderiv ℝ (φre : _ → ℝ) x e : ℂ) * fi x -
            Complex.I * ((fderiv ℝ (φim : _ → ℝ) x e : ℂ) * fi x)) := by
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      have hre_eq : (φre : _ → ℝ) = fun y ↦ (V y).re := rfl
      have him_eq : (φim : _ → ℝ) = fun y ↦ (V y).im := rfl
      rw [cgrad_apply_re_im, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofReal, ← hre_eq, ← him_eq]
      change fi x * ((fderiv ℝ (φre : _ → ℝ) x e : ℂ) +
        -Complex.I * (fderiv ℝ (φim : _ → ℝ) x e : ℂ)) = _
      ring
    have hint_re1 : IntegrableOn (fun x ↦ ((φre : _ → ℝ) x : ℂ) * fi' x) Ω volume := by
      simpa [Complex.real_smul] using (φre.integrable_smul hfi'_loc).integrableOn
    have hint_im1 : IntegrableOn
        (fun x ↦ Complex.I * (((φim : _ → ℝ) x : ℂ) * fi' x)) Ω volume := by
      have h0 : Integrable (fun x ↦ ((φim : _ → ℝ) x : ℂ) * fi' x) volume := by
        simpa [Complex.real_smul] using φim.integrable_smul hfi'_loc
      exact (h0.const_mul Complex.I).integrableOn
    have hint_re2 : IntegrableOn
        (fun x ↦ (fderiv ℝ (φre : _ → ℝ) x e : ℂ) * fi x) Ω volume := by
      have h0 := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hfi_loc φre e
      have hld : ∀ x, (fderiv ℝ (φre : _ → ℝ) x e : ℂ) * fi x =
          lineDeriv ℝ (φre : _ → ℝ) x e • fi x := fun x ↦ by
        rw [(φre.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, Complex.real_smul]
      simp_rw [hld]
      exact h0.integrableOn
    have hint_im2 : IntegrableOn
        (fun x ↦ Complex.I * ((fderiv ℝ (φim : _ → ℝ) x e : ℂ) * fi x)) Ω volume := by
      have h0 := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hfi_loc φim e
      have hld : ∀ x, (fderiv ℝ (φim : _ → ℝ) x e : ℂ) * fi x =
          lineDeriv ℝ (φim : _ → ℝ) x e • fi x := fun x ↦ by
        rw [(φim.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, Complex.real_smul]
      have h1 : Integrable (fun x ↦ (fderiv ℝ (φim : _ → ℝ) x e : ℂ) * fi x) volume := by
        simp_rw [hld]; exact h0
      exact (h1.const_mul Complex.I).integrableOn
    change (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fi' x * starRingEnd ℂ (V x)) =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fi x * starRingEnd ℂ (cgrad V x i))
    rw [hsplit_lhs, hsplit_rhs, integral_sub hint_re1 hint_im1, integral_sub hint_re2 hint_im2,
      integral_const_mul, integral_const_mul, hibp_real φre, hibp_real φim]
    ring
  have hint_lhs : ∀ i : Fin d, IntegrableOn
      (fun x ↦ fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) * starRingEnd ℂ (V x))
      Ω volume := fun i ↦ by
    have hcd : ContDiffOn ℝ 0 (fun x ↦ fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1))
        Ω := ((hF i).fderiv_of_isOpen hΩ le_rfl).clm_apply
          (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))
    exact integrableOn_mul_conj_testFunction
      (hcd.continuousOn.locallyIntegrableOn hΩ.measurableSet) V
  have hint_rhs : ∀ i : Fin d, IntegrableOn
      (fun x ↦ F x i * starRingEnd ℂ (cgrad V x i)) Ω volume := fun i ↦
    integrableOn_mul_cgrad_conj_testFunction
      ((hF i).continuousOn.locallyIntegrableOn hΩ.measurableSet) V i
  simp only [cdiv_def, Finset.sum_mul, l2Inner_cvec_eq]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_lhs i),
    integral_finsetSum Finset.univ (fun i _ ↦ hint_rhs i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

private lemma continuousOn_norm_sq_gradient {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 1 S Ω) :
    ContinuousOn (fun x ↦ ‖gradient S x‖ ^ 2) Ω := by
  have heq : (fun x ↦ ‖gradient S x‖ ^ 2) = fun x ↦ ∑ i : Fin d, gradient S x i ^ 2 :=
    funext fun x ↦ EuclideanSpace.real_norm_sq_eq (gradient S x)
  rw [heq]
  refine continuousOn_finset_sum' Finset.univ fun i _ ↦ ?_
  have hfd : ContDiffOn ℝ 0 (fderiv ℝ S) Ω := hS.fderiv_of_isOpen hΩ le_rfl
  have hi : ContinuousOn (fun x ↦ gradient S x i) Ω := by
    simpa only [gradient_coord_apply] using
      (hfd.clm_apply (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))).continuousOn
  exact hi.pow 2

/-- Integration-by-parts residual identity relating the strong phase-reduced PDE operator to the
quadratic combination of sesquilinear forms $a, b, c$. -/
theorem integral_phaseReducedLHS_mul_conj_eq {Ω : Opens Vec3} {k : ℝ} {n S : Vec3 → ℝ}
    {β : ℝ} {U : Vec3 → ℂ}
    (hU : ContDiffOn ℝ 2 U Ω) (hS : ContDiffOn ℝ 2 S Ω)
    (hn : LocallyIntegrableOn (fun x ↦ n x ^ 2) Ω volume) (V : 𝓓(Ω, ℂ)) :
    ∫ x in (Ω : Set Vec3),
        (Laplacian.laplacian U x +
          Complex.I * (β : ℂ) * cdiv (fun y ↦ U y • realVecToCVec (gradient S y)) x +
          Complex.I * (β : ℂ) * realDotCVec (gradient S x) (cgrad U x) +
          (((k ^ 2 * n x ^ 2 : ℝ) : ℂ) - (β : ℂ) ^ 2 * (‖gradient S x‖ ^ 2 : ℂ)) * U x) *
        starRingEnd ℂ (V x) =
      -(sesqA Ω k n U V + (β : ℂ) * sesqB Ω S U V + (β : ℂ) ^ 2 * sesqC Ω S U V) := by
  have hΩ : IsOpen (Ω : Set Vec3) := Ω.isOpen
  have hU1 : ContDiffOn ℝ 1 U Ω := hU.of_le (by norm_num)
  have hS1 : ContDiffOn ℝ 1 S Ω := hS.of_le (by norm_num)
  have hgradU_cd : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun x ↦ cgrad U x i) Ω :=
    contDiffOn_cgrad_coord hΩ hU
  have hgradS_cd : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun x ↦ gradient S x i) Ω :=
    contDiffOn_gradient_coord hΩ hS
  have hUS_cd : ∀ i : Fin 3,
      ContDiffOn ℝ 1 (fun x ↦ (U x • realVecToCVec (gradient S x)) i) Ω := fun i ↦ by
    have hmul := hU1.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hgradS_cd i))
    exact hmul.congr fun x _ ↦ by simp
  have hae_grad : cweakGrad Ω U =ᵐ[volume.restrict Ω] cgrad U :=
    cweakGrad_ae_eq_cgrad_of_contDiffOn hU1
  have hlap_eq : ∫ x in (Ω : Set Vec3), Laplacian.laplacian U x * starRingEnd ℂ (V x) =
      -l2Inner (Ω : Set Vec3) (cweakGrad Ω U) (cgrad V) := by
    have hcongr : ∫ x in (Ω : Set Vec3), Laplacian.laplacian U x * starRingEnd ℂ (V x) =
        ∫ x in (Ω : Set Vec3), cdiv (cgrad U) x * starRingEnd ℂ (V x) := by
      refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
      rw [cdiv_cgrad_eq_laplacian hΩ hU hx]
    rw [hcongr, integral_cdiv_mul_conj_eq_neg_l2Inner hgradU_cd V,
      l2Inner_congr_ae hae_grad EventuallyEq.rfl]
  have hdiv_eq : ∫ x in (Ω : Set Vec3),
      Complex.I * (β : ℂ) * cdiv (fun y ↦ U y • realVecToCVec (gradient S y)) x *
        starRingEnd ℂ (V x) =
      -(Complex.I * (β : ℂ) *
        l2Inner (Ω : Set Vec3) (fun x ↦ U x • realVecToCVec (gradient S x)) (cgrad V)) := by
    have hcongr : (∫ x in (Ω : Set Vec3),
        Complex.I * (β : ℂ) * cdiv (fun y ↦ U y • realVecToCVec (gradient S y)) x *
          starRingEnd ℂ (V x)) =
        ∫ x in (Ω : Set Vec3),
          (Complex.I * (β : ℂ)) *
            (cdiv (fun y ↦ U y • realVecToCVec (gradient S y)) x * starRingEnd ℂ (V x)) :=
      setIntegral_congr_fun hΩ.measurableSet fun _ _ ↦ by ring
    rw [hcongr, integral_const_mul, integral_cdiv_mul_conj_eq_neg_l2Inner hUS_cd V, mul_neg]
  have hdot_eq : ∫ x in (Ω : Set Vec3),
      Complex.I * (β : ℂ) * realDotCVec (gradient S x) (cgrad U x) * starRingEnd ℂ (V x) =
      Complex.I * (β : ℂ) * l2Inner (Ω : Set Vec3) (cweakGrad Ω U)
        (fun x ↦ (V x : ℂ) • realVecToCVec (gradient S x)) := by
    rw [l2Inner_congr_ae hae_grad EventuallyEq.rfl, l2Inner_def]
    have hcongr : (∫ x in (Ω : Set Vec3),
        Complex.I * (β : ℂ) * realDotCVec (gradient S x) (cgrad U x) * starRingEnd ℂ (V x)) =
        ∫ x in (Ω : Set Vec3),
          (Complex.I * (β : ℂ)) * (realDotCVec (gradient S x) (cgrad U x) * starRingEnd ℂ (V x)) :=
      setIntegral_congr_fun hΩ.measurableSet fun _ _ ↦ by ring
    rw [hcongr, integral_const_mul]
    refine congrArg (Complex.I * (β : ℂ) * ·)
      (setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_)
    rw [inner_smul_left, ← realDotCVec_eq_inner]
    ring
  have hmass_eq : ∫ x in (Ω : Set Vec3),
      ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * U x * starRingEnd ℂ (V x) =
      l2Inner (Ω : Set Vec3) (fun x ↦ ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * U x) V := by
    rw [l2Inner_scalar_eq]
  have hphase_eq : ∫ x in (Ω : Set Vec3),
      -((β : ℂ) ^ 2 * (‖gradient S x‖ ^ 2 : ℂ) * U x * starRingEnd ℂ (V x)) =
      -(β : ℂ) ^ 2 * sesqC Ω S U V := by
    rw [sesqC_eq_norm_sq_integral, integral_neg, neg_mul, ← integral_const_mul]
    refine congrArg (- ·) (setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by ring)
  have hloc_t1 : LocallyIntegrableOn (Laplacian.laplacian U) Ω volume :=
    (hU.continuousOn_laplacian hΩ).locallyIntegrableOn hΩ.measurableSet
  have hloc_t2 : LocallyIntegrableOn
      (fun x ↦ Complex.I * (β : ℂ) * cdiv (fun y ↦ U y • realVecToCVec (gradient S y)) x)
      Ω volume := by
    have hcont : ContinuousOn (fun x ↦ cdiv (fun y ↦ U y • realVecToCVec (gradient S y)) x) Ω := by
      simp only [cdiv_def]
      exact continuousOn_finset_sum' Finset.univ fun i _ ↦
        (((hUS_cd i).fderiv_of_isOpen (m := 0) hΩ le_rfl).clm_apply
          (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))).continuousOn
    exact (continuousOn_const.mul hcont).locallyIntegrableOn hΩ.measurableSet
  have hloc_t3 : LocallyIntegrableOn
      (fun x ↦ Complex.I * (β : ℂ) * realDotCVec (gradient S x) (cgrad U x)) Ω volume := by
    have hcont : ContinuousOn (fun x ↦ realDotCVec (gradient S x) (cgrad U x)) Ω := by
      simp only [realDotCVec_def]
      exact continuousOn_finset_sum' Finset.univ fun i _ ↦
        (Complex.continuous_ofReal.comp_continuousOn (hgradS_cd i).continuousOn).mul
          (hgradU_cd i).continuousOn
    exact (continuousOn_const.mul hcont).locallyIntegrableOn hΩ.measurableSet
  have hloc_t4 : LocallyIntegrableOn (fun x ↦ ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * U x) Ω volume := by
    have hn_c : LocallyIntegrableOn (fun x ↦ ((k ^ 2 * n x ^ 2 : ℝ) : ℂ)) Ω volume :=
      Complex.ofRealCLM.locallyIntegrableOn_comp (hn.smul (k ^ 2))
    exact (hn_c.continuousOn_smul_of_isOpen hΩ hU.continuousOn).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
  have hloc_t5 : LocallyIntegrableOn
      (fun x ↦ -((β : ℂ) ^ 2 * (‖gradient S x‖ ^ 2 : ℂ) * U x)) Ω volume := by
    have hns : ContinuousOn (fun x ↦ (‖gradient S x‖ ^ 2 : ℂ)) Ω := by
      have hc := Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_norm_sq_gradient hΩ hS1)
      exact hc.congr fun x _ ↦ by simp
    have hcont : ContinuousOn (fun x ↦ -((β : ℂ) ^ 2 * (‖gradient S x‖ ^ 2 : ℂ) * U x)) Ω :=
      ((continuousOn_const.mul hns).mul hU.continuousOn).neg
    exact hcont.locallyIntegrableOn hΩ.measurableSet
  let g1 : Vec3 → ℂ := fun x ↦ Laplacian.laplacian U x * starRingEnd ℂ (V x)
  let g2 : Vec3 → ℂ := fun x ↦
    Complex.I * (β : ℂ) * cdiv (fun y ↦ U y • realVecToCVec (gradient S y)) x *
      starRingEnd ℂ (V x)
  let g3 : Vec3 → ℂ := fun x ↦
    Complex.I * (β : ℂ) * realDotCVec (gradient S x) (cgrad U x) * starRingEnd ℂ (V x)
  let g4 : Vec3 → ℂ := fun x ↦ ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * U x * starRingEnd ℂ (V x)
  let g5 : Vec3 → ℂ := fun x ↦
    -((β : ℂ) ^ 2 * (‖gradient S x‖ ^ 2 : ℂ) * U x * starRingEnd ℂ (V x))
  let s12 : Vec3 → ℂ := fun x ↦ g1 x + g2 x
  let s123 : Vec3 → ℂ := fun x ↦ s12 x + g3 x
  let s1234 : Vec3 → ℂ := fun x ↦ s123 x + g4 x
  have hi1 : IntegrableOn g1 Ω volume := integrableOn_mul_conj_testFunction hloc_t1 V
  have hi2 : IntegrableOn g2 Ω volume := integrableOn_mul_conj_testFunction hloc_t2 V
  have hi3 : IntegrableOn g3 Ω volume := integrableOn_mul_conj_testFunction hloc_t3 V
  have hi4 : IntegrableOn g4 Ω volume := integrableOn_mul_conj_testFunction hloc_t4 V
  have hi5 : IntegrableOn g5 Ω volume := by
    simpa only [g5, neg_mul] using integrableOn_mul_conj_testFunction hloc_t5 V
  have hs12 : IntegrableOn s12 Ω volume := hi1.add hi2
  have hs123 : IntegrableOn s123 Ω volume := hs12.add hi3
  have hs1234 : IntegrableOn s1234 Ω volume := hs123.add hi4
  have hsplit : (∫ x in (Ω : Set Vec3),
        (Laplacian.laplacian U x +
          Complex.I * (β : ℂ) * cdiv (fun y ↦ U y • realVecToCVec (gradient S y)) x +
          Complex.I * (β : ℂ) * realDotCVec (gradient S x) (cgrad U x) +
          (((k ^ 2 * n x ^ 2 : ℝ) : ℂ) - (β : ℂ) ^ 2 * (‖gradient S x‖ ^ 2 : ℂ)) * U x) *
        starRingEnd ℂ (V x)) =
      ∫ x in (Ω : Set Vec3), s1234 x + g5 x :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
      dsimp only [s1234, s123, s12, g1, g2, g3, g4, g5]
      ring
  rw [hsplit, integral_add hs1234 hi5, integral_add hs123 hi4, integral_add hs12 hi3,
    integral_add hi1 hi2, hlap_eq, hdiv_eq, hdot_eq, hmass_eq, hphase_eq, sesqA_def, sesqB_def]
  ring

private lemma locallyIntegrableOn_cweakGrad_coord {Ω : Opens Vec3} {U : Vec3 → ℂ}
    (hU : MeasureTheory.MemW12ZeroLoc volume Ω U) (i : Fin 3) :
    LocallyIntegrableOn (fun x ↦ cweakGrad Ω U x i) Ω volume := by
  let proj : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
  have hre : LocallyIntegrableOn
      (fun x ↦ (MeasureTheory.weakGrad volume Ω (fun y ↦ (U y).re) x i : ℂ)) Ω volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp
      (proj.locallyIntegrableOn_comp hU.re.locallyIntegrableOn_weakGrad)
  have him : LocallyIntegrableOn
      (fun x ↦ (MeasureTheory.weakGrad volume Ω (fun y ↦ (U y).im) x i : ℂ)) Ω volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp
      (proj.locallyIntegrableOn_comp hU.im.locallyIntegrableOn_weakGrad)
  refine (hre.add (him.smul Complex.I)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [cweakGrad_apply, MeasureTheory.weakGradRe_apply, MeasureTheory.weakGradIm_apply]

private lemma locallyIntegrableOn_memW12ZeroLoc {Ω : Opens Vec3} {U : Vec3 → ℂ}
    (hU : MeasureTheory.MemW12ZeroLoc volume Ω U) :
    LocallyIntegrableOn U Ω volume := by
  have hre : LocallyIntegrableOn (fun x ↦ ((U x).re : ℂ)) Ω volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp hU.re.locallyIntegrableOn
  have him : LocallyIntegrableOn (fun x ↦ ((U x).im : ℂ)) Ω volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp hU.im.locallyIntegrableOn
  refine (hre.add (him.smul Complex.I)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Complex.re_add_im, mul_comm Complex.I]

private lemma integrableOn_fin3_sum {Ω : Set Vec3} {f : Fin 3 → Vec3 → ℂ}
    (hf : ∀ i : Fin 3, IntegrableOn (f i) Ω volume) :
    IntegrableOn (fun x ↦ ∑ i : Fin 3, f i x) Ω volume := by
  have heq : (fun x ↦ ∑ i : Fin 3, f i x) = fun x ↦ f 0 x + f 1 x + f 2 x :=
    funext fun x ↦ by rw [Fin.sum_univ_three]
  rw [heq]
  exact ((hf 0).add (hf 1)).add (hf 2)

/-- Combined single-integral representation of $a(U, V) + \beta b(U, V) + \beta^2 c(U, V)$
for $U \in H^1_{0,\mathrm{loc}}(\Omega)$. -/
theorem sesq_quadratic_eq_integral_weakForm3d {Ω : Opens Vec3} {k : ℝ} {n S : Vec3 → ℝ}
    {β : ℝ} {U : Vec3 → ℂ}
    (hU : MeasureTheory.MemW12ZeroLoc volume Ω U) (hS : ContDiffOn ℝ 1 S Ω)
    (hnU : LocallyIntegrableOn (fun x ↦ ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * U x) Ω volume)
    (V : 𝓓(Ω, ℂ)) :
    sesqA Ω k n U V + (β : ℂ) * sesqB Ω S U V + (β : ℂ) ^ 2 * sesqC Ω S U V =
      ∫ x in (Ω : Set Vec3),
        ((∑ i : Fin 3, cweakGrad Ω U x i * starRingEnd ℂ (cgrad V x i)) +
          Complex.I * (β : ℂ) *
            ((∑ i : Fin 3,
                (U x * (gradient S x i : ℂ)) * starRingEnd ℂ (cgrad V x i)) -
              starRingEnd ℂ (V x) * realDotCVec (gradient S x) (cweakGrad Ω U x)) +
          ((β : ℂ) ^ 2 * (‖gradient S x‖ ^ 2 : ℂ) - ((k ^ 2 * n x ^ 2 : ℝ) : ℂ)) *
            U x * starRingEnd ℂ (V x)) := by
  have hΩ : IsOpen (Ω : Set Vec3) := Ω.isOpen
  have hU_loc : LocallyIntegrableOn U Ω volume := locallyIntegrableOn_memW12ZeroLoc hU
  have hgradS_cont : ∀ i : Fin 3, ContinuousOn (fun x ↦ gradient S x i) Ω := fun i ↦ by
    have hfd : ContDiffOn ℝ 0 (fderiv ℝ S) Ω := hS.fderiv_of_isOpen hΩ le_rfl
    simpa only [gradient_coord_apply] using
      (hfd.clm_apply (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))).continuousOn
  let fA1 : Vec3 → ℂ := fun x ↦ ∑ i : Fin 3, cweakGrad Ω U x i * starRingEnd ℂ (cgrad V x i)
  let fA2 : Vec3 → ℂ := fun x ↦ ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * U x * starRingEnd ℂ (V x)
  let fB1 : Vec3 → ℂ :=
    fun x ↦ ∑ i : Fin 3, (U x * (gradient S x i : ℂ)) * starRingEnd ℂ (cgrad V x i)
  let fB2 : Vec3 → ℂ :=
    fun x ↦ starRingEnd ℂ (V x) * realDotCVec (gradient S x) (cweakGrad Ω U x)
  let fC : Vec3 → ℂ := fun x ↦ (‖gradient S x‖ ^ 2 : ℂ) * U x * starRingEnd ℂ (V x)
  have hiA1 : IntegrableOn fA1 Ω volume :=
    integrableOn_fin3_sum fun i ↦
      integrableOn_mul_cgrad_conj_testFunction (locallyIntegrableOn_cweakGrad_coord hU i) V i
  have hiA2 : IntegrableOn fA2 Ω volume := integrableOn_mul_conj_testFunction hnU V
  have hiB1 : IntegrableOn fB1 Ω volume := by
    refine integrableOn_fin3_sum fun i ↦ ?_
    have hloc_i : LocallyIntegrableOn (fun x ↦ U x * (gradient S x i : ℂ)) Ω volume :=
      (hU_loc.continuousOn_smul_of_isOpen hΩ
        (Complex.continuous_ofReal.comp_continuousOn (hgradS_cont i))).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
    exact integrableOn_mul_cgrad_conj_testFunction hloc_i V i
  have hiB2 : IntegrableOn fB2 Ω volume := by
    have hloc_dot : LocallyIntegrableOn
        (fun x ↦ realDotCVec (gradient S x) (cweakGrad Ω U x)) Ω volume := by
      simp only [realDotCVec_def]
      refine MeasureTheory.locallyIntegrableOn_finsetSum Finset.univ fun i _ ↦ ?_
      exact ((locallyIntegrableOn_cweakGrad_coord hU i).continuousOn_smul_of_isOpen hΩ
        (Complex.continuous_ofReal.comp_continuousOn (hgradS_cont i))).congr
        (Filter.Eventually.of_forall fun x ↦ by simp)
    exact (integrableOn_mul_conj_testFunction hloc_dot V).congr_fun
      (fun x _ ↦ mul_comm _ _) hΩ.measurableSet
  have hiC : IntegrableOn fC Ω volume := by
    have hns : ContinuousOn (fun x ↦ (‖gradient S x‖ ^ 2 : ℂ)) Ω :=
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_norm_sq_gradient hΩ hS)).congr fun x _ ↦ by simp
    have hloc_c : LocallyIntegrableOn (fun x ↦ (‖gradient S x‖ ^ 2 : ℂ) * U x) Ω volume :=
      (hU_loc.continuousOn_smul_of_isOpen hΩ hns).congr
        (Filter.Eventually.of_forall fun x ↦ by simp)
    exact integrableOn_mul_conj_testFunction hloc_c V
  have hb2_eq : l2Inner (Ω : Set Vec3) (cweakGrad Ω U)
      (fun x ↦ (V x : ℂ) • realVecToCVec (gradient S x)) =
      ∫ x in (Ω : Set Vec3), fB2 x := by
    rw [l2Inner_def]
    refine congrArg (integral (volume.restrict (Ω : Set Vec3))) (funext fun x ↦ ?_)
    rw [inner_smul_left, ← realDotCVec_eq_inner]
  rw [sesqA_def, sesqB_def, sesqC_eq_norm_sq_integral, l2Inner_cvec_eq, l2Inner_scalar_eq,
    l2Inner_cvec_eq, hb2_eq]
  simp only [PiLp.smul_apply, realVecToCVec_apply, smul_eq_mul]
  change ((∫ x in (Ω : Set Vec3), fA1 x) - (∫ x in (Ω : Set Vec3), fA2 x)) +
      (β : ℂ) * (Complex.I * (∫ x in (Ω : Set Vec3), fB1 x) -
        Complex.I * (∫ x in (Ω : Set Vec3), fB2 x)) +
      (β : ℂ) ^ 2 * (∫ x in (Ω : Set Vec3), fC x) = _
  let gA : Vec3 → ℂ := fun x ↦ fA1 x - fA2 x
  let gB : Vec3 → ℂ := fun x ↦ (Complex.I * (β : ℂ)) * (fB1 x - fB2 x)
  let gAB : Vec3 → ℂ := fun x ↦ gA x + gB x
  let gC : Vec3 → ℂ := fun x ↦ (β : ℂ) ^ 2 * fC x
  have hsubA : (∫ x in (Ω : Set Vec3), fA1 x) - (∫ x in (Ω : Set Vec3), fA2 x) =
      ∫ x in (Ω : Set Vec3), gA x := (integral_sub hiA1 hiA2).symm
  have hsubB : (β : ℂ) * (Complex.I * (∫ x in (Ω : Set Vec3), fB1 x) -
        Complex.I * (∫ x in (Ω : Set Vec3), fB2 x)) =
      ∫ x in (Ω : Set Vec3), gB x := by
    have hmul : (β : ℂ) * (Complex.I * (∫ x in (Ω : Set Vec3), fB1 x) -
          Complex.I * (∫ x in (Ω : Set Vec3), fB2 x)) =
        (Complex.I * (β : ℂ)) * ((∫ x in (Ω : Set Vec3), fB1 x) -
          (∫ x in (Ω : Set Vec3), fB2 x)) := by ring
    rw [hmul, ← integral_sub hiB1 hiB2, ← integral_const_mul]
  have hmulC : (β : ℂ) ^ 2 * (∫ x in (Ω : Set Vec3), fC x) =
      ∫ x in (Ω : Set Vec3), gC x := (integral_const_mul _ _).symm
  have hiAB1 : IntegrableOn gA Ω volume := hiA1.sub hiA2
  have hiAB2 : IntegrableOn gB Ω volume := (hiB1.sub hiB2).const_mul (Complex.I * (β : ℂ))
  have hiAB : IntegrableOn gAB Ω volume := hiAB1.add hiAB2
  have hiC2 : IntegrableOn gC Ω volume := hiC.const_mul ((β : ℂ) ^ 2)
  rw [hsubA, hsubB, hmulC, ← integral_add hiAB1 hiAB2, ← integral_add hiAB hiC2]
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
  dsimp only [gAB, gA, gB, gC, fA1, fA2, fB1, fB2, fC]
  ring

/-- Classical-to-weak implication for the helical waveguide eigenproblem: every $C^2$ classical
solution $U \in H^1_{0,\mathrm{loc}}(\Omega)$ of `SolvesHelicalCellBVP` solves
`SolvesHelicalWeakEigenproblem`. -/
theorem prop_weak_form_of_classical {Ω : Opens Vec3} {k : ℝ} {n S : Vec3 → ℝ} {β : ℝ}
    {U : Vec3 → ℂ}
    (hU : ContDiffOn ℝ 2 U Ω) (hS : ContDiffOn ℝ 2 S Ω)
    (hn : LocallyIntegrableOn (fun x ↦ n x ^ 2) Ω volume)
    (hW12 : MeasureTheory.MemW12ZeroLoc volume Ω U)
    (hbvp : SolvesHelicalCellBVP Ω k n S β U) :
    SolvesHelicalWeakEigenproblem Ω k n S β U := by
  have hbvp' := (solvesHelicalCellBVP_iff.trans solvesPhaseReducedBVP_iff).mp hbvp
  refine ⟨hW12, fun V ↦ ?_⟩
  have hid := integral_phaseReducedLHS_mul_conj_eq (k := k) (β := β) hU hS hn V
  have hzero : ∫ x in (Ω : Set Vec3),
      (Laplacian.laplacian U x +
        Complex.I * (β : ℂ) * cdiv (fun y ↦ U y • realVecToCVec (gradient S y)) x +
        Complex.I * (β : ℂ) * realDotCVec (gradient S x) (cgrad U x) +
        (((k ^ 2 * n x ^ 2 : ℝ) : ℂ) - (β : ℂ) ^ 2 * (‖gradient S x‖ ^ 2 : ℂ)) * U x) *
      starRingEnd ℂ (V x) = 0 := by
    refine (setIntegral_congr_fun Ω.isOpen.measurableSet
      (g := fun _ ↦ (0 : ℂ)) fun x hx ↦ ?_).trans (by simp)
    rw [hbvp'.1 x hx, zero_mul]
  exact neg_eq_zero.mp (hid.symm.trans hzero)

/-- Classical-to-weak implication deducing $U \in H^1_{0,\mathrm{loc}}(\Omega)$ directly from
continuity on $\overline{\Omega}$, local $L^2$ gradient bounds, and the boundary condition
$U|_{\partial \Omega} = 0$ of `SolvesHelicalCellBVP`. -/
theorem prop_weak_form_of_classical_frontier {Ω : Opens Vec3} {k : ℝ} {n S : Vec3 → ℝ}
    {β : ℝ} {U : Vec3 → ℂ}
    (hU : ContDiffOn ℝ 2 U Ω) (hU_cl : ContinuousOn U (closure (Ω : Set Vec3)))
    (hgrad : ∀ (W : Opens Vec3), W ≤ Ω → Bornology.IsBounded (W : Set Vec3) →
      MemLp (fderiv ℝ U) 2 (volume.restrict W))
    (hS : ContDiffOn ℝ 2 S Ω) (hn : LocallyIntegrableOn (fun x ↦ n x ^ 2) Ω volume)
    (hbvp : SolvesHelicalCellBVP Ω k n S β U) :
    SolvesHelicalWeakEigenproblem Ω k n S β U := by
  have hbvp' := (solvesHelicalCellBVP_iff.trans solvesPhaseReducedBVP_iff).mp hbvp
  exact prop_weak_form_of_classical hU hS hn
    (MeasureTheory.memW12ZeroLoc_of_contDiffOn_zero_frontier (hU.of_le (by norm_num))
      hU_cl hbvp'.2 hgrad)
    hbvp

/-- Weak-to-classical regularity recovery: any $U \in C^2(\Omega)$ vanishing on $\partial \Omega$
that solves `SolvesHelicalWeakEigenproblem` (with continuous $n$ on $\Omega$) solves the strong
boundary value problem `SolvesHelicalCellBVP` pointwise on $\Omega$. -/
theorem prop_classical_of_weak_form {Ω : Opens Vec3} {k : ℝ} {n S : Vec3 → ℝ} {β : ℝ}
    {U : Vec3 → ℂ}
    (hU : ContDiffOn ℝ 2 U Ω) (hS : ContDiffOn ℝ 2 S Ω)
    (hn : ContinuousOn n Ω) (hU_front : ∀ x ∈ frontier (Ω : Set Vec3), U x = 0)
    (hweak : SolvesHelicalWeakEigenproblem Ω k n S β U) :
    SolvesHelicalCellBVP Ω k n S β U := by
  rw [solvesHelicalCellBVP_iff, solvesPhaseReducedBVP_iff]
  refine ⟨?_, hU_front⟩
  have hΩ : IsOpen (Ω : Set Vec3) := Ω.isOpen
  let L : Vec3 → ℂ := fun x ↦
    Laplacian.laplacian U x +
      Complex.I * (β : ℂ) * cdiv (fun y ↦ U y • realVecToCVec (gradient S y)) x +
      Complex.I * (β : ℂ) * realDotCVec (gradient S x) (cgrad U x) +
      (((k ^ 2 * n x ^ 2 : ℝ) : ℂ) - (β : ℂ) ^ 2 * (‖gradient S x‖ ^ 2 : ℂ)) * U x
  have hgradU_cd : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun x ↦ cgrad U x i) Ω :=
    contDiffOn_cgrad_coord hΩ hU
  have hgradS_cd : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun x ↦ gradient S x i) Ω :=
    contDiffOn_gradient_coord hΩ hS
  have hUS_cd : ∀ i : Fin 3,
      ContDiffOn ℝ 1 (fun x ↦ (U x • realVecToCVec (gradient S x)) i) Ω := fun i ↦ by
    have hmul := (hU.of_le (by norm_num)).mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hgradS_cd i))
    exact hmul.congr fun x _ ↦ by simp
  have hns_cont : ContinuousOn (fun x ↦ (‖gradient S x‖ ^ 2 : ℂ)) Ω :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_norm_sq_gradient hΩ (hS.of_le (by norm_num)))).congr fun x _ ↦ by simp
  have hL_cont : ContinuousOn L Ω := by
    have hc1 : ContinuousOn (Laplacian.laplacian U) Ω := hU.continuousOn_laplacian hΩ
    have hc2 : ContinuousOn
        (fun x ↦ Complex.I * (β : ℂ) * cdiv (fun y ↦ U y • realVecToCVec (gradient S y)) x) Ω := by
      have hcdiv_c : ContinuousOn
          (fun x ↦ cdiv (fun y ↦ U y • realVecToCVec (gradient S y)) x) Ω := by
        simp only [cdiv_def]
        exact continuousOn_finset_sum' Finset.univ fun i _ ↦
          (((hUS_cd i).fderiv_of_isOpen (m := 0) hΩ le_rfl).clm_apply
            (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))).continuousOn
      exact continuousOn_const.mul hcdiv_c
    have hc3 : ContinuousOn
        (fun x ↦ Complex.I * (β : ℂ) * realDotCVec (gradient S x) (cgrad U x)) Ω := by
      have hdot_c : ContinuousOn (fun x ↦ realDotCVec (gradient S x) (cgrad U x)) Ω := by
        simp only [realDotCVec_def]
        exact continuousOn_finset_sum' Finset.univ fun i _ ↦
          (Complex.continuous_ofReal.comp_continuousOn (hgradS_cd i).continuousOn).mul
            (hgradU_cd i).continuousOn
      exact continuousOn_const.mul hdot_c
    have hc4 : ContinuousOn
        (fun x ↦ (((k ^ 2 * n x ^ 2 : ℝ) : ℂ) - (β : ℂ) ^ 2 * (‖gradient S x‖ ^ 2 : ℂ)) * U x)
        Ω :=
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (hn.pow 2))).sub
        (continuousOn_const.mul hns_cont)).mul hU.continuousOn
    exact ((hc1.add hc2).add hc3).add hc4
  have hn_loc : LocallyIntegrableOn (fun x ↦ n x ^ 2) Ω volume :=
    (hn.pow 2).locallyIntegrableOn hΩ.measurableSet
  have hL_loc : LocallyIntegrableOn L Ω volume := hL_cont.locallyIntegrableOn hΩ.measurableSet
  have hae_zero := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ hL_loc
    fun g hg hgc hgs ↦ by
      let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
      let V : 𝓓(Ω, ℂ) := TestFunction.postcompCLM Complex.ofRealCLM φ
      have hset : ∫ x in (Ω : Set Vec3), g x • L x = ∫ x, g x • L x :=
        TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (w := L) φ
      have heq_int : ∫ x in (Ω : Set Vec3), g x • L x =
          ∫ x in (Ω : Set Vec3), L x * starRingEnd ℂ (V x) := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
        have hVx : V x = (g x : ℂ) := rfl
        rw [hVx, Complex.conj_ofReal, Complex.real_smul, mul_comm]
      rw [← hset, heq_int]
      have hid := integral_phaseReducedLHS_mul_conj_eq (k := k) (β := β) hU hS hn_loc V
      simpa [L, hweak.2 V] using hid
  have hae : L =ᵐ[volume.restrict Ω] (0 : Vec3 → ℂ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hae_zero] with x hx hxΩ
    exact hx hxΩ
  have heqOn := Measure.eqOn_open_of_ae_eq hae hΩ hL_cont continuousOn_const
  exact fun x hx ↦ heqOn hx

/-- Exact strong-weak equivalence for classical $C^2(\Omega) \cap C^0(\overline{\Omega})$ modes
with locally square-integrable gradient on bounded open subsets of $\Omega$. -/
theorem solvesHelicalCellBVP_iff_weak {Ω : Opens Vec3} {k : ℝ} {n S : Vec3 → ℝ} {β : ℝ}
    {U : Vec3 → ℂ}
    (hU : ContDiffOn ℝ 2 U Ω) (hU_cl : ContinuousOn U (closure (Ω : Set Vec3)))
    (hgrad : ∀ (W : Opens Vec3), W ≤ Ω → Bornology.IsBounded (W : Set Vec3) →
      MemLp (fderiv ℝ U) 2 (volume.restrict W))
    (hS : ContDiffOn ℝ 2 S Ω) (hn : ContinuousOn n Ω) :
    SolvesHelicalCellBVP Ω k n S β U ↔
      (∀ x ∈ frontier (Ω : Set Vec3), U x = 0) ∧ SolvesHelicalWeakEigenproblem Ω k n S β U :=
  ⟨fun hbvp ↦
      ⟨((solvesHelicalCellBVP_iff.trans solvesPhaseReducedBVP_iff).mp hbvp).2,
        prop_weak_form_of_classical_frontier hU hU_cl hgrad hS
          ((hn.pow 2).locallyIntegrableOn Ω.isOpen.measurableSet) hbvp⟩,
    fun ⟨hfront, hweak⟩ ↦ prop_classical_of_weak_form hU hS hn hfront hweak⟩

/-! ### Joint Non-Vacuity of Strong and Weak Waveguide Eigenproblems -/

private noncomputable def proj3 (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i

private def unitPiCube : Opens Vec3 :=
  ⟨{x : Vec3 | ∀ i : Fin 3, x i ∈ Ioo 0 Real.pi}, by
    rw [show {x : Vec3 | ∀ i : Fin 3, x i ∈ Ioo 0 Real.pi} =
        ⋂ i : Fin 3, (proj3 i) ⁻¹' Ioo 0 Real.pi by ext x; simp [proj3]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (proj3 i).continuous⟩

private noncomputable def cubeSineReal (x : Vec3) : ℝ :=
  Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)

private noncomputable def cubeSineMode (x : Vec3) : ℂ :=
  (cubeSineReal x : ℂ)

private lemma contDiff_cubeSineReal : ContDiff ℝ ∞ cubeSineReal :=
  ((Real.contDiff_sin.comp (proj3 0).contDiff).mul
    (Real.contDiff_sin.comp (proj3 1).contDiff)).mul
    (Real.contDiff_sin.comp (proj3 2).contDiff)

private lemma hasFDerivAt_sin_coord (i : Fin 3) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 ↦ Real.sin (y i)) (Real.cos (x i) • proj3 i) x := by
  refine ((Real.hasDerivAt_sin (x i)).hasFDerivAt.comp x (proj3 i).hasFDerivAt).congr_fderiv ?_
  ext v; simp [mul_comm]

private lemma hasFDerivAt_cos_coord (i : Fin 3) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 ↦ Real.cos (y i)) ((-Real.sin (x i)) • proj3 i) x := by
  refine ((Real.hasDerivAt_cos (x i)).hasFDerivAt.comp x (proj3 i).hasFDerivAt).congr_fderiv ?_
  ext v; simp [mul_comm]

private lemma hasFDerivAt_cubeSineReal (x : Vec3) :
    HasFDerivAt cubeSineReal
      ((Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2)) • proj3 0 +
        (Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2)) • proj3 1 +
        (Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)) • proj3 2) x := by
  refine (((hasFDerivAt_sin_coord 0 x).mul (hasFDerivAt_sin_coord 1 x)).mul
    (hasFDerivAt_sin_coord 2 x)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul, proj3, PiLp.proj_apply]
  ring

private lemma laplacian_cubeSineMode (x : Vec3) :
    Laplacian.laplacian cubeSineMode x = (-3 : ℂ) * cubeSineMode x := by
  have h2_le_inf : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  have hcd2 : ContDiff ℝ 2 cubeSineReal := contDiff_cubeSineReal.of_le h2_le_inf
  have hdu : DifferentiableAt ℝ (fderiv ℝ cubeSineReal) x :=
    ((hcd2.contDiffAt (x := x)).hasFDerivAt_fderiv (le_refl 2)).differentiableAt
  have hreal : Laplacian.laplacian cubeSineReal x = -3 * cubeSineReal x := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hdu,
      Fin.sum_univ_three]
    have hb : ∀ i : Fin 3,
        (EuclideanSpace.basisFun (Fin 3) ℝ) i = EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
      simp [EuclideanSpace.basisFun]; rfl
    rw [hb 0, hb 1, hb 2]
    have hf0 : (fun y ↦ fderiv ℝ cubeSineReal y (EuclideanSpace.single 0 1)) =
        fun y ↦ Real.cos (y 0) * Real.sin (y 1) * Real.sin (y 2) := by
      ext y; rw [(hasFDerivAt_cubeSineReal y).fderiv]; simp [proj3]
    have hf1 : (fun y ↦ fderiv ℝ cubeSineReal y (EuclideanSpace.single 1 1)) =
        fun y ↦ Real.sin (y 0) * Real.cos (y 1) * Real.sin (y 2) := by
      ext y; rw [(hasFDerivAt_cubeSineReal y).fderiv]; simp [proj3]
    have hf2 : (fun y ↦ fderiv ℝ cubeSineReal y (EuclideanSpace.single 2 1)) =
        fun y ↦ Real.sin (y 0) * Real.sin (y 1) * Real.cos (y 2) := by
      ext y; rw [(hasFDerivAt_cubeSineReal y).fderiv]; simp [proj3]
    rw [hf0, hf1, hf2]
    have hd0 : fderiv ℝ (fun y : Vec3 ↦ Real.cos (y 0) * Real.sin (y 1) * Real.sin (y 2)) x = _ :=
      (((hasFDerivAt_cos_coord 0 x).mul (hasFDerivAt_sin_coord 1 x)).mul
        (hasFDerivAt_sin_coord 2 x)).fderiv
    have hd1 : fderiv ℝ (fun y : Vec3 ↦ Real.sin (y 0) * Real.cos (y 1) * Real.sin (y 2)) x = _ :=
      (((hasFDerivAt_sin_coord 0 x).mul (hasFDerivAt_cos_coord 1 x)).mul
        (hasFDerivAt_sin_coord 2 x)).fderiv
    have hd2 : fderiv ℝ (fun y : Vec3 ↦ Real.sin (y 0) * Real.sin (y 1) * Real.cos (y 2)) x = _ :=
      (((hasFDerivAt_sin_coord 0 x).mul (hasFDerivAt_sin_coord 1 x)).mul
        (hasFDerivAt_cos_coord 2 x)).fderiv
    rw [hd0, hd1, hd2]
    simp [proj3, cubeSineReal]
    ring
  have hclm :=
    ContDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM) (hcd2.contDiffAt (x := x))
  have hcomp : Complex.ofRealCLM ∘ cubeSineReal = cubeSineMode := rfl
  rw [hcomp] at hclm
  rw [hclm, Function.comp_apply, Complex.ofRealCLM_apply, hreal]
  simp only [cubeSineMode]; push_cast; ring

private lemma cubeSineMode_eq_zero_of_frontier {x : Vec3}
    (hx : x ∈ frontier (unitPiCube : Set Vec3)) : cubeSineMode x = 0 := by
  have hcl : (unitPiCube : Set Vec3) ⊆ {y : Vec3 | ∀ i : Fin 3, y i ∈ Icc 0 Real.pi} :=
    fun y hy i ↦ Ioo_subset_Icc_self (hy i)
  have hisClosed : IsClosed {y : Vec3 | ∀ i : Fin 3, y i ∈ Icc 0 Real.pi} := by
    rw [show {y : Vec3 | ∀ i : Fin 3, y i ∈ Icc 0 Real.pi} =
        ⋂ i : Fin 3, (proj3 i) ⁻¹' Icc 0 Real.pi by ext y; simp [proj3]]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (proj3 i).continuous
  have hx_icc : ∀ i : Fin 3, x i ∈ Icc 0 Real.pi := closure_minimal hcl hisClosed hx.1
  have hx_not_open : ¬ ∀ i : Fin 3, x i ∈ Ioo 0 Real.pi := by
    have h := hx.2; rw [unitPiCube.isOpen.interior_eq] at h; exact h
  push Not at hx_not_open
  obtain ⟨i, hi_not⟩ := hx_not_open
  have hbd : x i = 0 ∨ x i = Real.pi := by
    rcases eq_or_lt_of_le (hx_icc i).1 with h0 | h0
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le (hx_icc i).2 with hpi | hpi
      · exact Or.inr hpi
      · exact False.elim (hi_not ⟨h0, hpi⟩)
  have hsin : Real.sin (x i) = 0 := by rcases hbd with h | h <;> simp [h]
  have hreal : cubeSineReal x = 0 := by
    fin_cases i <;> · dsimp at hsin; simp [cubeSineReal, hsin]
  simp [cubeSineMode, hreal]

/-- Joint non-vacuity witness: there exist a nonempty open 3D domain $\Omega \subseteq
\mathbb{R}^3$, a wavenumber $k > 0$, a positive refractive index $n$, a smooth phase $S$ with
nonvanishing gradient, a nonzero propagation constant $\beta \neq 0$, and a smooth nonzero mode
amplitude $U \not\equiv 0$ such that $u = e^{\mathrm{i} \beta S} U$ solves `SolvesHelmholtzBVP`
and $U$ simultaneously solves `SolvesPhaseReducedBVP`, `SolvesHelicalCellBVP`, and
`SolvesHelicalWeakEigenproblem`. -/
theorem exists_nonzero_propagating_mode :
    ∃ (Ω : Opens Vec3) (k : ℝ) (n S : Vec3 → ℝ) (β : ℝ) (U : Vec3 → ℂ),
      0 < k ∧ β ≠ 0 ∧ (∃ x ∈ (Ω : Set Vec3), U x ≠ 0 ∧ gradient S x ≠ 0) ∧
        SolvesHelmholtzBVP (Ω : Set Vec3) k n (phaseAnsatz (β : ℂ) S U) ∧
        SolvesHelicalCellBVP (Ω : Set Vec3) k n S β U ∧
        SolvesHelicalWeakEigenproblem Ω k n S β U := by
  let Ω := unitPiCube
  let k : ℝ := √3
  let n : Vec3 → ℝ := fun _ ↦ 1
  let S : Vec3 → ℝ := fun x ↦ x 2
  let β : ℝ := 1
  let U : Vec3 → ℂ := fun x ↦ Complex.exp (-Complex.I * (S x : ℂ)) * cubeSineMode x
  have h2_le_inf : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  have hS_cd : ContDiff ℝ ∞ S := (proj3 2).contDiff
  have hmode_cd : ContDiff ℝ ∞ cubeSineMode :=
    Complex.ofRealCLM.contDiff.comp contDiff_cubeSineReal
  have hU_cd : ContDiff ℝ ∞ U := by
    have hexp : ContDiff ℝ ∞ (fun x : Vec3 ↦ Complex.exp (-Complex.I * (S x : ℂ))) :=
      (ContDiff.restrict_scalars (𝕜' := ℂ) ℝ (Complex.contDiff_exp (n := ∞))).comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hS_cd))
    exact hexp.mul hmode_cd
  have hansatz : phaseAnsatz (β : ℂ) S U = cubeSineMode := by
    ext x
    simp only [phaseAnsatz_apply, U, β, Complex.ofReal_one, mul_one, ← mul_assoc,
      ← Complex.exp_add]
    simp
  have hhelm : SolvesHelmholtzBVP (Ω : Set Vec3) k n (phaseAnsatz (β : ℂ) S U) := by
    rw [hansatz, solvesHelmholtzBVP_iff]
    refine ⟨fun x _ ↦ ?_, fun x hx ↦ cubeSineMode_eq_zero_of_frontier hx⟩
    rw [laplacian_cubeSineMode]
    have hk2 : k ^ 2 * n x ^ 2 = 3 := by simp [k, n]
    rw [hk2]; push_cast; ring
  have hcell : SolvesHelicalCellBVP (Ω : Set Vec3) k n S β U :=
    (solvesHelmholtzBVP_helicalAnsatz_iff Ω.isOpen
      (hU_cd.contDiffOn.of_le h2_le_inf) (hS_cd.contDiffOn.of_le h2_le_inf)).mp hhelm
  have hgrad_lp : ∀ (W : Opens Vec3), W ≤ Ω → Bornology.IsBounded (W : Set Vec3) →
      MemLp (fderiv ℝ U) 2 (volume.restrict W) := fun W _ hbdd ↦
    ((hU_cd.continuous_fderiv (by simp)).continuousOn).memLp_restrict_of_subset_isCompact
      hbdd.isCompact_closure W.isOpen.measurableSet subset_closure 2
  have hn_loc : LocallyIntegrableOn (fun x ↦ n x ^ 2) Ω volume :=
    ((continuousOn_const : ContinuousOn n Ω).pow 2).locallyIntegrableOn Ω.isOpen.measurableSet
  have hweak : SolvesHelicalWeakEigenproblem Ω k n S β U :=
    prop_weak_form_of_classical_frontier (hU_cd.contDiffOn.of_le h2_le_inf)
      hU_cd.continuous.continuousOn hgrad_lp (hS_cd.contDiffOn.of_le h2_le_inf) hn_loc hcell
  let x₀ : Vec3 := vec3 (Real.pi / 2) (Real.pi / 2) (Real.pi / 2)
  have hx₀_mem : x₀ ∈ (Ω : Set Vec3) := by
    intro i; fin_cases i <;> simp [x₀, Real.pi_pos, div_lt_self Real.pi_pos one_lt_two]
  have hx₀_U : U x₀ ≠ 0 := by
    simp only [U, cubeSineMode, cubeSineReal, x₀, vec3_zero, vec3_one, vec3_two,
      Real.sin_pi_div_two, mul_one, Complex.ofReal_one]
    exact Complex.exp_ne_zero _
  have hx₀_gradS : gradient S x₀ ≠ 0 := by
    intro h0
    have h2 := congrArg (fun v : Vec3 ↦ v 2) h0
    rw [gradient_coord_apply] at h2
    change fderiv ℝ (proj3 2) x₀ (EuclideanSpace.single 2 1) = (0 : Vec3) 2 at h2
    rw [(proj3 2).fderiv] at h2
    simp [proj3] at h2
  exact ⟨Ω, k, n, S, β, U, by positivity, one_ne_zero, ⟨x₀, hx₀_mem, hx₀_U, hx₀_gradS⟩,
    hhelm, hcell, hweak⟩

end Papers.arxiv_2506_03276
