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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete InImNet Euler Architectures and Numerical Input Gradients

Formalization (under standard Lean axioms) of Section 3 of
`arXiv:2202.00113v1` (*Imbedding Deep Neural Networks*, Andrew Corbett and Dmitry Kangin):
- Section 3.1:
  `discreteForwardEulerStep`, `discreteForwardRollout`, `linearEulerPropagator`,
  `discreteForwardRollout_linear`, `discreteForwardRollout_scalar_linear`,
  `discreteForwardEulerStep_local_error{,_of_hasDerivAt,_within}`,
  `IsDiscreteAdjointSemiImplicitStep`, `discreteAdjointEulerStep{,_local_error,_within}`,
  `imbeddingIntegralForwardPass`, `imbeddingIntegralBackwardPass`,
  `imbeddingIntegralForwardPass_eq_flow`, `imbeddingIntegralBackwardPass_eq_imbeddedAdjoint`.
- Section 3.2: `symmDiffQuotient`, `symmDiffQuotient_eq_jacobian_linear`,
  `norm_symmDiffQuotient_col_sub_le{,_sq}`, `forwardDiffQuotient`,
  `forwardDiffQuotient_eq_jacobian_linear`, `norm_forwardDiffQuotient_col_sub_le`,
  `croppedJacobianStep`, `jacobian_discreteForwardEulerStep_eq`,
  `section_32_line578_counterexample`, `jacobian_shift_tendsto`,
  `section_32_newton_xi_sign_counterexample`, `discrete_forward_benchmark_witness`.

## Formalization Notes

- Section 3.1 (, p. 6): inputs line prints `z(q; p_i, x) = x` instead of
  `z(q; p_n, x) = x`.
- Section 3.2 (, p. 7): prints `\nabla_x z(q; p, x + \Delta_i e_i)
  \approx -\nabla_x z(q; p, x)` with a spurious minus sign (`jacobian_shift_tendsto`,
  `section_32_newton_xi_sign_counterexample`).
- Section 3.2 (p. 7, preceding ): omits `(p_i - p_{i+1})` and the first-order
  chain-rule term (`jacobian_discreteForwardEulerStep_eq`, `section_32_line578_counterexample`).
-/

@[expose] public section

open Asymptotics Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2202_00113

/-! ### Section 3.1: Discrete Forward & Backward Euler and Integral InImNet Architectures -/

section
variable {N M : ℕ}
  (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
  (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))

section
variable (zNext : EuclideanSpace ℝ (Fin N))
  (zNextFun : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
  (pCurr pNext : ℝ) (x : EuclideanSpace ℝ (Fin N))

/-- One backward-in-depth forward-Euler invariant imbedding step from depth `pNext` to `pCurr`. -/
noncomputable def discreteForwardEulerStep : EuclideanSpace ℝ (Fin N) :=
  zNext - (pCurr - pNext) • Matrix.toEuclideanLin (jacobian zNextFun x) (inimDrift f theta pCurr x)

/-- Definitional unfolding of `discreteForwardEulerStep`. -/
lemma discreteForwardEulerStep_def :
    discreteForwardEulerStep f theta zNext zNextFun pCurr pNext x = zNext -
      (pCurr - pNext) • Matrix.toEuclideanLin (jacobian zNextFun x) (inimDrift f theta pCurr x) :=
  rfl

/-- Pointwise evaluation of `discreteForwardEulerStep`. -/
@[simp, grind =]
lemma discreteForwardEulerStep_apply :
    discreteForwardEulerStep f theta zNext zNextFun pCurr pNext x = zNext -
      (pCurr - pNext) • Matrix.toEuclideanLin (jacobian zNextFun x) (inimDrift f theta pCurr x) :=
  rfl

/-- Fréchet-derivative form of `discreteForwardEulerStep`. -/
lemma discreteForwardEulerStep_eq_fderiv :
    discreteForwardEulerStep f theta zNext zNextFun pCurr pNext x =
      zNext - (pCurr - pNext) • fderiv ℝ zNextFun x (inimDrift f theta pCurr x) := by
  rw [discreteForwardEulerStep_apply, toEuclideanLin_jacobian_apply]

end

/-- Multi-layer backward-in-depth forward-Euler rollout over a depth grid `p : Fin (n + 1) → ℝ`. -/
noncomputable def discreteForwardRollout {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
  Fin.reverseInduction (fun y ↦ y) (fun j zNext y ↦
    discreteForwardEulerStep f theta (zNext y) zNext (p j.castSucc) (p j.succ) y) i

/-- Definitional unfolding of `discreteForwardRollout`. -/
lemma discreteForwardRollout_def {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    discreteForwardRollout f theta p i = Fin.reverseInduction (fun y ↦ y) (fun j zNext y ↦
      discreteForwardEulerStep f theta (zNext y) zNext (p j.castSucc) (p j.succ) y) i := rfl

/-- Terminal grid-node initialization `discreteForwardRollout f theta p (Fin.last n) y = y`. -/
@[simp]
lemma discreteForwardRollout_last {n : ℕ} (p : Fin (n + 1) → ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    discreteForwardRollout f theta p (Fin.last n) y = y := by simp [discreteForwardRollout_def]

/-- Backward-in-depth recurrence relation of `discreteForwardRollout`. -/
lemma discreteForwardRollout_castSucc {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin N)) :
    discreteForwardRollout f theta p i.castSucc y =
      discreteForwardEulerStep f theta (discreteForwardRollout f theta p i.succ y)
        (discreteForwardRollout f theta p i.succ) (p i.castSucc) (p i.succ) y := by
  simp [discreteForwardRollout_def]

end

/-- Linear-operator propagator obtained by composing
`id + (p j.succ - p j.castSucc) • A (p j.castSucc)`. -/
noncomputable def linearEulerPropagator {N : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  Fin.reverseInduction (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
    (fun j MNext ↦ MNext.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) +
      (p j.succ - p j.castSucc) • A (p j.castSucc))) i

/-- Exact closed-form evaluation of `discreteForwardRollout` on any linear ODE `f t z u = A t z`. -/
theorem discreteForwardRollout_linear {N M : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin N)) :
    discreteForwardRollout (fun t z _ ↦ A t z) theta p i x = linearEulerPropagator A p i x := by
  induction i using Fin.reverseInduction generalizing x with
  | last => rw [discreteForwardRollout_last]; simp [linearEulerPropagator]
  | cast j ih =>
    rw [discreteForwardRollout_castSucc, discreteForwardEulerStep_eq_fderiv,
      show discreteForwardRollout (fun t z _ ↦ A t z) theta p j.succ =
        fun y ↦ linearEulerPropagator A p j.succ y from funext ih,
      (linearEulerPropagator A p j.succ).fderiv, inimDrift_apply]
    simp only [linearEulerPropagator, Fin.reverseInduction_castSucc, ContinuousLinearMap.coe_comp,
      Function.comp_apply, add_apply, ContinuousLinearMap.id_apply, smul_apply]
    rw [map_add, map_smul, sub_eq_add_neg, ← neg_smul, neg_sub]

/-- Exact product-formula evaluation of `discreteForwardRollout` on `f t z u = c t • z`. -/
theorem discreteForwardRollout_scalar_linear {N M : ℕ} (c : ℝ → ℝ)
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin N)) :
    discreteForwardRollout (fun t z _ ↦ c t • z) theta p i x =
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.val ≤ k.val),
        (1 + (p k.succ - p k.castSucc) * c (p k.castSucc))) • x := by
  let A : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    fun t ↦ c t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))
  rw [show discreteForwardRollout (fun t z _ ↦ c t • z) theta p i x =
    linearEulerPropagator A p i x from discreteForwardRollout_linear A theta p i x]
  induction i using Fin.reverseInduction generalizing x with
  | last =>
    have hempty : Finset.univ.filter (fun k : Fin n ↦ (Fin.last n).val ≤ k.val) = ∅ := by
      ext k; simp [Nat.not_le.mpr k.isLt]
    rw [hempty, Finset.prod_empty, one_smul]; simp [linearEulerPropagator]
  | cast j ih =>
    have hsplit : Finset.univ.filter (fun k : Fin n ↦ j.castSucc.val ≤ k.val) =
        insert j (Finset.univ.filter (fun k : Fin n ↦ j.succ.val ≤ k.val)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_succ, Finset.mem_insert, Fin.ext_iff]; omega
    have hj : j ∉ Finset.univ.filter (fun k : Fin n ↦ j.succ.val ≤ k.val) := by simp
    have hstep : linearEulerPropagator A p j.castSucc = (linearEulerPropagator A p j.succ).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) +
          (p j.succ - p j.castSucc) • A (p j.castSucc)) := Fin.reverseInduction_castSucc j
    rw [hsplit, Finset.prod_insert hj, hstep, ContinuousLinearMap.coe_comp, Function.comp_apply, ih]
    simp only [A, add_apply, ContinuousLinearMap.id_apply, smul_apply]
    rw [smul_add, smul_smul, smul_smul, add_mul, one_mul, add_smul]; congr 1; congr 1; ring

private lemma euler_step_local_error_within {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : ℝ → E} {s : Set ℝ} {pCurr : ℝ}
    (hF : HasDerivWithinAt F (-G pCurr) s pCurr) (hG : ContinuousWithinAt G s pCurr) :
    (fun pNext ↦ F pCurr - (F pNext - (pCurr - pNext) • G pNext)) =o[𝓝[s] pCurr]
      fun pNext ↦ pNext - pCurr := by
  have htend : Tendsto (fun pNext ↦ G pNext - G pCurr) (𝓝[s] pCurr) (𝓝 0) := by
    simpa only [sub_self] using hG.tendsto.sub (tendsto_const_nhds (x := G pCurr))
  have h2 : (fun pNext ↦ (pNext - pCurr) • (G pNext - G pCurr)) =o[𝓝[s] pCurr]
      fun pNext ↦ pNext - pCurr := by
    simpa only [smul_eq_mul, mul_one] using (isBigO_refl (fun pNext ↦ pNext - pCurr)
      (𝓝[s] pCurr)).smul_isLittleO ((isLittleO_one_iff ℝ).mpr htend)
  refine (hF.isLittleO.neg_left.sub h2).congr' (Eventually.of_forall fun pNext ↦ ?_)
    EventuallyEq.rfl
  dsimp only; rw [smul_sub, smul_neg, show (pCurr - pNext) • G pNext = -((pNext - pCurr) • G pNext)
    by rw [← neg_smul, neg_sub]]; abel

/-- Local truncation error of `discreteForwardEulerStep` from an interior `HasDerivAt`
invariant-imbedding identity and continuity of `r ↦ fderiv ℝ (fun y ↦ z t r y) x` at `pCurr`. -/
theorem discreteForwardEulerStep_local_error_of_hasDerivAt {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {pCurr t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hpde : HasDerivAt (fun r ↦ z t r x) (-Matrix.toEuclideanLin
      (jacobian (fun y ↦ z t pCurr y) x) (inimDrift f theta pCurr x)) pCurr)
    (hJ_cont : ContinuousAt (fun r ↦ fderiv ℝ (fun y ↦ z t r y) x) pCurr) :
    (fun pNext ↦ z t pCurr x -
        discreteForwardEulerStep f theta (z t pNext x) (z t pNext) pCurr pNext x) =o[𝓝 pCurr]
      fun pNext ↦ pNext - pCurr := by
  let G : ℝ → EuclideanSpace ℝ (Fin N) :=
    fun r ↦ fderiv ℝ (fun y ↦ z t r y) x (inimDrift f theta pCurr x)
  have hpde' : HasDerivWithinAt (fun r ↦ z t r x) (-G pCurr) univ pCurr := by
    rw [hasDerivWithinAt_univ]; simpa only [toEuclideanLin_jacobian_apply, G] using hpde
  have hcore := euler_step_local_error_within hpde'
    (hJ_cont.clm_apply continuousAt_const).continuousWithinAt
  rw [nhdsWithin_univ] at hcore
  refine hcore.congr' (Eventually.of_forall fun pNext ↦ ?_) EventuallyEq.rfl
  dsimp only [G]; rw [discreteForwardEulerStep_eq_fderiv]

/-- **First-order consistency of `discreteForwardEulerStep`**: for a flow-consistent state
trajectory satisfying `thm_forward_interior_matrix` with continuous `r ↦ D_x z(t; r, x)` at
`pCurr`, the single-step Euler residual is `o(pNext - pCurr)` as `pNext → pCurr`. -/
theorem discreteForwardEulerStep_local_error {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ pCurr q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ pCurr) (hpt : pCurr < t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q) (hz : IsStateTrajectory f z theta pCurr q x)
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z t q'.1 q'.2) (pCurr, x))
    (hJ_cont : ContinuousAt (fun r ↦ fderiv ℝ (fun y ↦ z t r y) x) pCurr) :
    (fun pNext ↦ z t pCurr x -
        discreteForwardEulerStep f theta (z t pNext x) (z t pNext) pCurr pNext x) =o[𝓝 pCurr]
      fun pNext ↦ pNext - pCurr :=
  discreteForwardEulerStep_local_error_of_hasDerivAt
    (thm_forward_interior_matrix hp₀ hpt htq hcons hz hdiff) hJ_cont

/-- Within-interval consistency of `discreteForwardEulerStep` on `𝓝[Icc pCurr t] pCurr` deduced
from `thm_forward_matrix`. -/
theorem discreteForwardEulerStep_local_error_within {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ pCurr q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ pCurr) (hpt : pCurr < t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q) (hz : IsStateTrajectory f z theta pCurr q x)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z t q'.1 q'.2) (Icc pCurr t ×ˢ univ) (pCurr, x))
    (hJ_cont : ContinuousWithinAt (fun r ↦ fderiv ℝ (fun y ↦ z t r y) x) (Icc pCurr t) pCurr) :
    (fun pNext ↦ z t pCurr x -
        discreteForwardEulerStep f theta (z t pNext x) (z t pNext) pCurr pNext x)
      =o[𝓝[Icc pCurr t] pCurr] fun pNext ↦ pNext - pCurr := by
  let G : ℝ → EuclideanSpace ℝ (Fin N) :=
    fun r ↦ fderiv ℝ (fun y ↦ z t r y) x (inimDrift f theta pCurr x)
  have hmaps : MapsTo (fun r : ℝ ↦ (r, x)) (Icc pCurr t) (Icc pCurr t ×ˢ univ) :=
    fun _ hr ↦ ⟨hr, mem_univ _⟩
  have hdiff_r : DifferentiableWithinAt ℝ (fun r ↦ z t r x) (Icc pCurr t) pCurr :=
    (hdiff.hasFDerivWithinAt.comp pCurr ((hasFDerivWithinAt_id pCurr (Icc pCurr t)).prodMk
      (hasFDerivWithinAt_const x pCurr (Icc pCurr t))) hmaps).differentiableWithinAt
  have hwithin : HasDerivWithinAt (fun r ↦ z t r x) (-G pCurr) (Icc pCurr t) pCurr := by
    have hd := hdiff_r.hasDerivWithinAt
    rwa [thm_forward_matrix hp₀ hpt htq hcons hz hdiff, toEuclideanLin_jacobian_apply] at hd
  refine (euler_step_local_error_within hwithin
    (hJ_cont.clm_apply continuousWithinAt_const)).congr'
    (Eventually.of_forall fun pNext ↦ ?_) EventuallyEq.rfl
  dsimp only [G]; rw [discreteForwardEulerStep_eq_fderiv]

section
variable {N M : ℕ}
  (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
  (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
  (LamCurr LamNext : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
  (pCurr pNext : ℝ) (x : EuclideanSpace ℝ (Fin N))

/-- Semi-implicit discrete backward adjoint update relation connecting `LamCurr` to `LamNext`. -/
def IsDiscreteAdjointSemiImplicitStep : Prop :=
  LamCurr x = LamNext x - (pCurr - pNext) •
    (Matrix.toEuclideanLin (jacobian LamCurr x) (inimDrift f theta pCurr x) +
      Matrix.toEuclideanLin
        (jacobian (fun z' ↦ f pCurr z' (theta pCurr pCurr x)) x)ᵀ (LamNext x))

/-- Definitional unfolding of `IsDiscreteAdjointSemiImplicitStep`. -/
lemma isDiscreteAdjointSemiImplicitStep_def :
    IsDiscreteAdjointSemiImplicitStep f theta LamCurr LamNext pCurr pNext x =
      (LamCurr x = LamNext x - (pCurr - pNext) •
        (Matrix.toEuclideanLin (jacobian LamCurr x) (inimDrift f theta pCurr x) +
          Matrix.toEuclideanLin
            (jacobian (fun z' ↦ f pCurr z' (theta pCurr pCurr x)) x)ᵀ (LamNext x))) := rfl

end

/-- Unfolding equivalence for `IsDiscreteAdjointSemiImplicitStep`. -/
@[simp, grind =]
lemma isDiscreteAdjointSemiImplicitStep_iff {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {LamCurr LamNext : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {pCurr pNext : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    IsDiscreteAdjointSemiImplicitStep f theta LamCurr LamNext pCurr pNext x ↔
      LamCurr x = LamNext x - (pCurr - pNext) •
        (Matrix.toEuclideanLin (jacobian LamCurr x) (inimDrift f theta pCurr x) +
          Matrix.toEuclideanLin
            (jacobian (fun z' ↦ f pCurr z' (theta pCurr pCurr x)) x)ᵀ (LamNext x)) := Iff.rfl

section
variable {N M : ℕ}
  (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
  (R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
  (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
  (lamNext : EuclideanSpace ℝ (Fin N))
  (lamNextFun : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
  (pCurr pNext : ℝ) (x : EuclideanSpace ℝ (Fin N))

/-- Explicit forward-Euler step in backward depth `pCurr` from `pNext` for `\Lambda(p, x)`. -/
noncomputable def discreteAdjointEulerStep : EuclideanSpace ℝ (Fin N) :=
  lamNext - (pCurr - pNext) •
    (Matrix.toEuclideanLin (jacobian lamNextFun x) (inimDrift f theta pCurr x) +
      Matrix.toEuclideanLin
        (jacobian (fun z' ↦ f pCurr z' (inimControlInit theta pCurr x)) x)ᵀ lamNext +
      gradient (fun z' ↦ R pCurr z' (inimControlInit theta pCurr x)) x)

/-- Definitional unfolding of `discreteAdjointEulerStep`. -/
lemma discreteAdjointEulerStep_def :
    discreteAdjointEulerStep f R theta lamNext lamNextFun pCurr pNext x =
      lamNext - (pCurr - pNext) •
        (Matrix.toEuclideanLin (jacobian lamNextFun x) (inimDrift f theta pCurr x) +
          Matrix.toEuclideanLin
            (jacobian (fun z' ↦ f pCurr z' (inimControlInit theta pCurr x)) x)ᵀ lamNext +
          gradient (fun z' ↦ R pCurr z' (inimControlInit theta pCurr x)) x) := rfl

/-- Pointwise evaluation of `discreteAdjointEulerStep`. -/
@[simp, grind =]
lemma discreteAdjointEulerStep_apply :
    discreteAdjointEulerStep f R theta lamNext lamNextFun pCurr pNext x =
      lamNext - (pCurr - pNext) •
        (Matrix.toEuclideanLin (jacobian lamNextFun x) (inimDrift f theta pCurr x) +
          Matrix.toEuclideanLin
            (jacobian (fun z' ↦ f pCurr z' (inimControlInit theta pCurr x)) x)ᵀ lamNext +
          gradient (fun z' ↦ R pCurr z' (inimControlInit theta pCurr x)) x) := rfl

/-- Fréchet-derivative and adjoint representation of `discreteAdjointEulerStep`. -/
lemma discreteAdjointEulerStep_eq_fderiv :
    discreteAdjointEulerStep f R theta lamNext lamNextFun pCurr pNext x =
      lamNext - (pCurr - pNext) •
        (fderiv ℝ lamNextFun x (inimDrift f theta pCurr x) +
          (fderiv ℝ (fun z' ↦ f pCurr z' (inimControlInit theta pCurr x)) x).adjoint lamNext +
          gradient (fun z' ↦ R pCurr z' (inimControlInit theta pCurr x)) x) := by
  rw [discreteAdjointEulerStep_apply, toEuclideanLin_jacobian_apply,
    toEuclideanLin_jacobian_transpose]

end

/-- **First-order consistency of `discreteAdjointEulerStep` (interior)**: under the hypotheses of
`hasDerivAt_imbeddedAdjoint_interior` together with continuity of `r ↦ D_x \Lambda(r, x)` at
`pCurr`, the single-step Euler residual for `\Lambda(p, x)` is `o(pNext - pCurr)`. -/
theorem discreteAdjointEulerStep_local_error {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ pCurr q : ℝ} (hp : pCurr ∈ Ioo p₀ q) {x : EuclideanSpace ℝ (Fin N)}
    (hcomp_all : ∀ r ∈ Icc p₀ q, ∀ s ∈ Icc r q,
      z s r (z r pCurr x) = z s pCurr x ∧ theta s r (z r pCurr x) = theta s pCurr x)
    (hz_init : z pCurr pCurr x = x)
    (hz_deriv : HasDerivAt (fun r ↦ z r pCurr x) (inimDrift f theta pCurr x) pCurr)
    (hlam : ∀ r ∈ Icc p₀ q, IsAdjointTrajectory f R T z theta lam r q (z r pCurr x))
    (hlam_line : ∀ s ∈ Icc p₀ q,
      HasDerivWithinAt (fun τ ↦ lam τ pCurr x)
        (adjointRhs f R z theta s pCurr x (lam s pCurr x)) (Icc p₀ q) s)
    (hDf_cont : ContinuousOn
      (fun s ↦ fderiv ℝ (fun z' ↦ f s z' (theta s pCurr x)) (z s pCurr x)) (Icc p₀ q))
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2) (pCurr, x))
    (hJ_cont : ContinuousAt (fun r ↦ fderiv ℝ (fun y ↦ imbeddedAdjoint lam r y) x) pCurr) :
    (fun pNext ↦ imbeddedAdjoint lam pCurr x -
        discreteAdjointEulerStep f R theta
          (imbeddedAdjoint lam pNext x) (imbeddedAdjoint lam pNext) pCurr pNext x) =o[𝓝 pCurr]
      fun pNext ↦ pNext - pCurr := by
  have hpde := hasDerivAt_imbeddedAdjoint_interior hp hcomp_all hz_init hz_deriv hlam hlam_line
    hDf_cont hdiff
  let A := (fderiv ℝ (fun z' ↦ f pCurr z' (inimControlInit theta pCurr x)) x).adjoint
  let G : ℝ → EuclideanSpace ℝ (Fin N) :=
    fun r ↦ fderiv ℝ (fun y ↦ imbeddedAdjoint lam r y) x (inimDrift f theta pCurr x) +
      A (imbeddedAdjoint lam r x) + gradient (fun z' ↦ R pCurr z' (inimControlInit theta pCurr x)) x
  have hG_cont : ContinuousWithinAt G univ pCurr :=
    (((hJ_cont.clm_apply continuousAt_const).add
      (A.continuous.continuousAt.comp hpde.continuousAt)).add
      continuousAt_const).continuousWithinAt
  have hcore := euler_step_local_error_within (hasDerivWithinAt_univ.mpr hpde) hG_cont
  rw [nhdsWithin_univ] at hcore
  refine hcore.congr' (Eventually.of_forall fun pNext ↦ ?_) EventuallyEq.rfl
  dsimp only [G]; rw [discreteAdjointEulerStep_eq_fderiv]

/-- Within-interval consistency of `discreteAdjointEulerStep` on `𝓝[Icc pCurr q] pCurr`
deduced directly from `thm_backward_matrix`. -/
theorem discreteAdjointEulerStep_local_error_within {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p₀ pCurr q : ℝ} (hp₀ : p₀ ≤ pCurr) (hpq : pCurr < q) {x : EuclideanSpace ℝ (Fin N)}
    (hflow : IsFlowConsistent z theta p₀ q) (hz : IsStateTrajectory f z theta pCurr q x)
    (hlam : ∀ r ∈ Icc pCurr q, IsAdjointTrajectory f R T z theta lam r q (z r pCurr x))
    (hDf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun y ↦ f q'.1 y (theta q'.1 pCurr x)) q'.2) (Icc pCurr q ×ˢ univ))
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2)
      (Icc pCurr q ×ˢ univ) (pCurr, x))
    (hJ_cont : ContinuousWithinAt
      (fun r ↦ fderiv ℝ (fun y ↦ imbeddedAdjoint lam r y) x) (Icc pCurr q) pCurr) :
    (fun pNext ↦ imbeddedAdjoint lam pCurr x -
        discreteAdjointEulerStep f R theta
          (imbeddedAdjoint lam pNext x) (imbeddedAdjoint lam pNext) pCurr pNext x)
      =o[𝓝[Icc pCurr q] pCurr] fun pNext ↦ pNext - pCurr := by
  have hbwd := thm_backward_matrix hp₀ hpq hflow hz hlam hDf_cont hdiff
  have hmaps : MapsTo (fun r : ℝ ↦ (r, x)) (Icc pCurr q) (Icc pCurr q ×ˢ univ) :=
    fun _ hr ↦ ⟨hr, mem_univ _⟩
  have hdiff_r : DifferentiableWithinAt ℝ (fun r ↦ imbeddedAdjoint lam r x) (Icc pCurr q) pCurr :=
    (hdiff.hasFDerivWithinAt.comp pCurr ((hasFDerivWithinAt_id pCurr (Icc pCurr q)).prodMk
      (hasFDerivWithinAt_const x pCurr (Icc pCurr q))) hmaps).differentiableWithinAt
  let A := (fderiv ℝ (fun z' ↦ f pCurr z' (inimControlInit theta pCurr x)) x).adjoint
  let G : ℝ → EuclideanSpace ℝ (Fin N) :=
    fun r ↦ fderiv ℝ (fun y ↦ imbeddedAdjoint lam r y) x (inimDrift f theta pCurr x) +
      A (imbeddedAdjoint lam r x) + gradient (fun z' ↦ R pCurr z' (inimControlInit theta pCurr x)) x
  have hwithin :
      HasDerivWithinAt (fun r ↦ imbeddedAdjoint lam r x) (-G pCurr) (Icc pCurr q) pCurr := by
    rw [← show -derivWithin (fun r ↦ imbeddedAdjoint lam r x) (Icc pCurr q) pCurr = G pCurr by
      simpa only [G, A, toEuclideanLin_jacobian_apply, toEuclideanLin_jacobian_transpose]
        using hbwd, neg_neg]
    exact hdiff_r.hasDerivWithinAt
  have hG_cont : ContinuousWithinAt G (Icc pCurr q) pCurr :=
    ((hJ_cont.clm_apply continuousWithinAt_const).add
      (A.continuous.continuousWithinAt.comp hwithin.continuousWithinAt (mapsTo_univ _ _))).add
      continuousWithinAt_const
  refine (euler_step_local_error_within hwithin hG_cont).congr'
    (Eventually.of_forall fun pNext ↦ ?_) EventuallyEq.rfl
  dsimp only [G]; rw [discreteAdjointEulerStep_eq_fderiv]

section
variable {N : ℕ} (dp_z : ℝ → EuclideanSpace ℝ (Fin N)) {n : ℕ} (p : Fin (n + 1) → ℝ)
  (x : EuclideanSpace ℝ (Fin N))

/-- Forward invariant imbedding integral pass of Algorithm 1, integrating
the depth derivative `dp_z` backward across `p` from terminal state `x` at `p (Fin.last n)`.
(Algorithm 1 prints `z(q; p_i, x) = x` in its inputs line for `z(q; p_n, x) = x`.) -/
noncomputable def imbeddingIntegralForwardPass (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin N) :=
  Fin.reverseInduction x (fun j zNext ↦ zNext + ∫ s in p j.succ..p j.castSucc, dp_z s) i

/-- Definitional unfolding of `imbeddingIntegralForwardPass`. -/
lemma imbeddingIntegralForwardPass_def (i : Fin (n + 1)) :
    imbeddingIntegralForwardPass dp_z p x i =
      Fin.reverseInduction x (fun j zNext ↦ zNext + ∫ s in p j.succ..p j.castSucc, dp_z s) i :=
  rfl

/-- Terminal grid-node initialization `imbeddingIntegralForwardPass dp_z p x (Fin.last n) = x`. -/
@[simp]
lemma imbeddingIntegralForwardPass_last :
    imbeddingIntegralForwardPass dp_z p x (Fin.last n) = x := by
  simp [imbeddingIntegralForwardPass_def]

/-- Backward-in-depth integral recurrence of `imbeddingIntegralForwardPass`. -/
lemma imbeddingIntegralForwardPass_castSucc (j : Fin n) :
    imbeddingIntegralForwardPass dp_z p x j.castSucc =
      imbeddingIntegralForwardPass dp_z p x j.succ + ∫ s in p j.succ..p j.castSucc, dp_z s := by
  simp [imbeddingIntegralForwardPass_def]

end

section
variable {N : ℕ} (T : EuclideanSpace ℝ (Fin N) → ℝ) (dp_lam : ℝ → EuclideanSpace ℝ (Fin N))
  {n : ℕ} (p : Fin (n + 1) → ℝ) (x : EuclideanSpace ℝ (Fin N))

/-- Backward invariant imbedding integral pass of Algorithm 1, integrating
the depth derivative `dp_lam` backward across `p` from terminal gradient `gradient T x`. -/
noncomputable def imbeddingIntegralBackwardPass (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin N) :=
  Fin.reverseInduction (gradient T x)
    (fun j lamNext ↦ lamNext + ∫ s in p j.succ..p j.castSucc, dp_lam s) i

/-- Definitional unfolding of `imbeddingIntegralBackwardPass`. -/
lemma imbeddingIntegralBackwardPass_def (i : Fin (n + 1)) :
    imbeddingIntegralBackwardPass T dp_lam p x i = Fin.reverseInduction (gradient T x)
      (fun j lamNext ↦ lamNext + ∫ s in p j.succ..p j.castSucc, dp_lam s) i := rfl

/-- Terminal grid-node initialization
`imbeddingIntegralBackwardPass T dp_lam p x (Fin.last n) = gradient T x`. -/
@[simp]
lemma imbeddingIntegralBackwardPass_last :
    imbeddingIntegralBackwardPass T dp_lam p x (Fin.last n) = gradient T x := by
  simp [imbeddingIntegralBackwardPass_def]

/-- Backward-in-depth integral recurrence of `imbeddingIntegralBackwardPass`. -/
lemma imbeddingIntegralBackwardPass_castSucc (j : Fin n) :
    imbeddingIntegralBackwardPass T dp_lam p x j.castSucc =
      imbeddingIntegralBackwardPass T dp_lam p x j.succ +
        ∫ s in p j.succ..p j.castSucc, dp_lam s := by simp [imbeddingIntegralBackwardPass_def]

end

private lemma reverseInduction_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g dg : ℝ → E} {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : Monotone p)
    (hcont : ContinuousOn g (Icc (p 0) (p (Fin.last n))))
    (hderiv : ∀ j : Fin n, ∀ s ∈ Ioo (p j.castSucc) (p j.succ), HasDerivAt g (dg s) s)
    (hint : IntervalIntegrable dg volume (p 0) (p (Fin.last n))) (i : Fin (n + 1)) :
    Fin.reverseInduction (g (p (Fin.last n)))
      (fun j next ↦ next + ∫ s in p j.succ..p j.castSucc, dg s) i = g (p i) := by
  induction i using Fin.reverseInduction with
  | last => exact Fin.reverseInduction_last
  | cast j ih =>
    rw [Fin.reverseInduction_castSucc, ih]
    have hab := hp (Fin.castSucc_le_succ j)
    have hsub := Icc_subset_Icc (hp (Fin.zero_le j.castSucc)) (hp (Fin.le_last j.succ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hcont.mono hsub)
      (hderiv j) (hint.mono_set (by rwa [uIcc_of_le hab, uIcc_of_le (hp (Fin.zero_le _))]))
    rw [intervalIntegral.integral_symm (p j.castSucc) (p j.succ), hftc]; abel

private lemma differentiableAt_of_Icc_prod_univ {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × E → F} {a b s : ℝ} (x : E)
    (hdiff : DifferentiableOn ℝ G (Icc a b ×ˢ univ)) (hs : s ∈ Ioo a b) :
    DifferentiableAt ℝ G (s, x) :=
  (hdiff (s, x) ⟨Ioo_subset_Icc_self hs, mem_univ x⟩).differentiableAt
    (by rw [nhds_prod_eq]; exact Filter.prod_mem_prod (Icc_mem_nhds hs.1 hs.2) Filter.univ_mem)

/-- **Exact flow recovery for Algorithm 1 forward pass**: when `p` is monotone, `z` and `theta`
satisfy flow consistency and state-trajectory equations on `[p 0, p (Fin.last n)]` with jointly
differentiable `(r, y) ↦ z (p (Fin.last n)) r y`, and `dp_z` is an integrable realization of
`-fderiv ℝ (fun y ↦ z (p (Fin.last n)) s y) x (inimDrift f theta s x)`, the integral pass
`imbeddingIntegralForwardPass dp_z p x i` equals `z (p (Fin.last n)) (p i) x`. -/
theorem imbeddingIntegralForwardPass_eq_flow {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {dp_z : ℝ → EuclideanSpace ℝ (Fin N)}
    {n : ℕ} {p : Fin (n + 1) → ℝ} {x : EuclideanSpace ℝ (Fin N)} (hp : Monotone p)
    (hcons : IsFlowConsistent z theta (p 0) (p (Fin.last n)))
    (hz : ∀ r ∈ Icc (p 0) (p (Fin.last n)), IsStateTrajectory f z theta r (p (Fin.last n)) x)
    (hdiff : DifferentiableOn ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z (p (Fin.last n)) q'.1 q'.2)
      (Icc (p 0) (p (Fin.last n)) ×ˢ univ))
    (hdp : ∀ s ∈ Ioo (p 0) (p (Fin.last n)),
      dp_z s = -fderiv ℝ (fun y ↦ z (p (Fin.last n)) s y) x (inimDrift f theta s x))
    (hint : IntervalIntegrable dp_z volume (p 0) (p (Fin.last n))) (i : Fin (n + 1)) :
    imbeddingIntegralForwardPass dp_z p x i = z (p (Fin.last n)) (p i) x := by
  let q : ℝ := p (Fin.last n)
  have hcont_all : ContinuousOn (fun r ↦ z q r x) (Icc (p 0) q) :=
    hdiff.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨hr, mem_univ _⟩
  calc imbeddingIntegralForwardPass dp_z p x i
    _ = Fin.reverseInduction (z q (p (Fin.last n)) x)
          (fun j zNext ↦ zNext + ∫ s in p j.succ..p j.castSucc, dp_z s) i := by
        rw [imbeddingIntegralForwardPass_def, (hz q ⟨hp (Fin.zero_le _), le_rfl⟩).init]
    _ = z q (p i) x := by
        refine reverseInduction_integral_eq hp hcont_all (fun j s hs ↦ ?_) hint i
        have hs_oo : s ∈ Ioo (p 0) q :=
          ⟨(hp (Fin.zero_le j.castSucc)).trans_lt hs.1, hs.2.trans_le (hp (Fin.le_last j.succ))⟩
        have hpde := thm_forward_interior hs_oo.1.le hs_oo.2 le_rfl hcons
          (hz s (Ioo_subset_Icc_self hs_oo)) (differentiableAt_of_Icc_prod_univ x hdiff hs_oo)
        rwa [← hdp s hs_oo] at hpde

/-- **Exact imbedded-adjoint recovery for Algorithm 1 backward pass**: when `p` is monotone,
`imbeddedAdjoint lam (p (Fin.last n)) x = gradient T x`, `z, theta, lam` satisfy the hypotheses of
`thm_backward`, and `dp_lam` is an integrable realization of the right-hand side of `thm_backward`,
`imbeddingIntegralBackwardPass T dp_lam p x i` equals `imbeddedAdjoint lam (p i) x`. -/
theorem imbeddingIntegralBackwardPass_eq_imbeddedAdjoint {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {lam : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dp_lam : ℝ → EuclideanSpace ℝ (Fin N)}
    {n : ℕ} {p : Fin (n + 1) → ℝ} {x : EuclideanSpace ℝ (Fin N)} (hp : Monotone p)
    (hterm : imbeddedAdjoint lam (p (Fin.last n)) x = gradient T x)
    (hflow : IsFlowConsistent z theta (p 0) (p (Fin.last n)))
    (hz : ∀ s ∈ Ioo (p 0) (p (Fin.last n)), IsStateTrajectory f z theta s (p (Fin.last n)) x)
    (hlam : ∀ s ∈ Ioo (p 0) (p (Fin.last n)), ∀ r ∈ Icc s (p (Fin.last n)),
      IsAdjointTrajectory f R T z theta lam r (p (Fin.last n)) (z r s x))
    (hDf_cont : ∀ s ∈ Ioo (p 0) (p (Fin.last n)),
      ContinuousOn
        (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
          fderiv ℝ (fun y ↦ f q'.1 y (theta q'.1 s x)) q'.2) (Icc s (p (Fin.last n)) ×ˢ univ))
    (hdiff : DifferentiableOn ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint lam q'.1 q'.2)
      (Icc (p 0) (p (Fin.last n)) ×ˢ univ))
    (hdp : ∀ s ∈ Ioo (p 0) (p (Fin.last n)),
      dp_lam s = -(fderiv ℝ (fun y ↦ imbeddedAdjoint lam s y) x (inimDrift f theta s x) +
        (fderiv ℝ (fun z' ↦ f s z' (inimControlInit theta s x)) x).adjoint
          (imbeddedAdjoint lam s x) +
        gradient (fun z' ↦ R s z' (inimControlInit theta s x)) x))
    (hint : IntervalIntegrable dp_lam volume (p 0) (p (Fin.last n))) (i : Fin (n + 1)) :
    imbeddingIntegralBackwardPass T dp_lam p x i = imbeddedAdjoint lam (p i) x := by
  let q : ℝ := p (Fin.last n)
  have hcont_all : ContinuousOn (fun r ↦ imbeddedAdjoint lam r x) (Icc (p 0) q) :=
    hdiff.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨hr, mem_univ _⟩
  rw [imbeddingIntegralBackwardPass_def, ← hterm]
  refine reverseInduction_integral_eq hp hcont_all (fun j s hs ↦ ?_) hint i
  have hs_oo : s ∈ Ioo (p 0) q :=
    ⟨(hp (Fin.zero_le j.castSucc)).trans_lt hs.1, hs.2.trans_le (hp (Fin.le_last j.succ))⟩
  have hdiff_s := differentiableAt_of_Icc_prod_univ x hdiff hs_oo
  have hbwd := thm_backward hs_oo.1.le hs_oo.2 hflow (hz s hs_oo) (hlam s hs_oo)
    (hDf_cont s hs_oo) hdiff_s.differentiableWithinAt
  have hr_diff : DifferentiableAt ℝ (fun r ↦ imbeddedAdjoint lam r x) s :=
    DifferentiableAt.comp (f := fun r : ℝ ↦ (r, x)) s hdiff_s
      (differentiableAt_fun_id.prodMk (differentiableAt_const x))
  rw [hr_diff.hasDerivAt.hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc hs_oo.2).uniqueDiffWithinAt ⟨le_rfl, hs_oo.2.le⟩)] at hbwd
  rw [show dp_lam s = deriv (fun r ↦ imbeddedAdjoint lam r x) s by
    rw [hdp s hs_oo, ← hbwd, neg_neg]]
  exact hr_diff.hasDerivAt

/-! ### Section 3.2: Numerical Input Gradient Approximations & Cropped Jacobians -/

section
variable {K L : ℕ} (F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L))
  (x : EuclideanSpace ℝ (Fin K)) (Δ : Fin K → ℝ)

/-- Symmetric finite-difference Jacobian matrix approximation at `x` with step sizes `Δ`. -/
noncomputable def symmDiffQuotient : Matrix (Fin L) (Fin K) ℝ :=
  Matrix.of fun k j ↦
    (F (x + Δ j • EuclideanSpace.single j 1) k - F (x - Δ j • EuclideanSpace.single j 1) k) /
      (2 * Δ j)

/-- Definitional unfolding of `symmDiffQuotient`. -/
lemma symmDiffQuotient_def :
    symmDiffQuotient F x Δ = Matrix.of fun k j ↦
      (F (x + Δ j • EuclideanSpace.single j 1) k - F (x - Δ j • EuclideanSpace.single j 1) k) /
        (2 * Δ j) := rfl

/-- Entrywise evaluation of `symmDiffQuotient`. -/
@[simp, grind =]
lemma symmDiffQuotient_apply (k : Fin L) (j : Fin K) :
    symmDiffQuotient F x Δ k j =
      (F (x + Δ j • EuclideanSpace.single j 1) k - F (x - Δ j • EuclideanSpace.single j 1) k) /
        (2 * Δ j) := rfl

/-- Forward (Newton) finite-difference Jacobian matrix approximation at `x` with step sizes `Δ`. -/
noncomputable def forwardDiffQuotient : Matrix (Fin L) (Fin K) ℝ :=
  Matrix.of fun k j ↦ (F (x + Δ j • EuclideanSpace.single j 1) k - F x k) / Δ j

/-- Definitional unfolding of `forwardDiffQuotient`. -/
lemma forwardDiffQuotient_def :
    forwardDiffQuotient F x Δ =
      Matrix.of fun k j ↦ (F (x + Δ j • EuclideanSpace.single j 1) k - F x k) / Δ j := rfl

/-- Entrywise evaluation of `forwardDiffQuotient`. -/
@[simp, grind =]
lemma forwardDiffQuotient_apply (k : Fin L) (j : Fin K) :
    forwardDiffQuotient F x Δ k j = (F (x + Δ j • EuclideanSpace.single j 1) k - F x k) / Δ j :=
  rfl

end

private lemma toEuclideanLin_single_apply {K L : ℕ}
    (A : Matrix (Fin L) (Fin K) ℝ) (j : Fin K) (k : Fin L) :
    Matrix.toEuclideanLin A (EuclideanSpace.single j 1) k = A k j := by
  simp [Matrix.toLpLin_apply]

/-- Exactness of `symmDiffQuotient` on any continuous linear map with nonzero step sizes. -/
theorem symmDiffQuotient_eq_jacobian_linear {K L : ℕ}
    (T : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin K)) (Δ : Fin K → ℝ) (hΔ : ∀ j, Δ j ≠ 0) :
    symmDiffQuotient T x Δ = jacobian T x := by
  ext k j; rw [symmDiffQuotient_apply, jacobian_apply, T.fderiv]
  simp only [map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hj := hΔ j; field_simp; ring

/-- Exactness of `forwardDiffQuotient` on any continuous linear map with nonzero step sizes. -/
theorem forwardDiffQuotient_eq_jacobian_linear {K L : ℕ}
    (T : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin K)) (Δ : Fin K → ℝ) (hΔ : ∀ j, Δ j ≠ 0) :
    forwardDiffQuotient T x Δ = jacobian T x := by
  ext k j; rw [forwardDiffQuotient_apply, jacobian_apply, T.fderiv]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hj := hΔ j; field_simp; ring

private lemma continuous_of_norm_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : E → F} {L : ℝ} (hLip : ∀ y₁ y₂, ‖g y₁ - g y₂‖ ≤ L * ‖y₁ - y₂‖) : Continuous g := by
  rw [Metric.continuous_iff]; intro y ε hε
  refine ⟨ε / (max L 0 + 1), div_pos hε (by positivity), fun z hz ↦ ?_⟩
  rw [dist_eq_norm] at hz ⊢
  calc ‖g z - g y‖ ≤ L * ‖z - y‖ := hLip z y
    _ ≤ (max L 0 + 1) * ‖z - y‖ := mul_le_mul_of_nonneg_right
        ((le_max_left L 0).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
    _ < (max L 0 + 1) * (ε / (max L 0 + 1)) := mul_lt_mul_of_pos_left hz (by positivity)
    _ = ε := by field_simp

private lemma norm_taylor_one_rem_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : E → F} {L : ℝ}
    (hG : Differentiable ℝ G) (hLip : ∀ y₁ y₂, ‖fderiv ℝ G y₁ - fderiv ℝ G y₂‖ ≤ L * ‖y₁ - y₂‖)
    (x v : E) (hv : ‖v‖ = 1) (h : ℝ) :
    ‖G (x + h • v) - G x - h • fderiv ℝ G x v‖ ≤ (L / 2) * |h| ^ 2 := by
  let ψ : ℝ → F := fun u ↦ G (x + (u * h) • v) - G x - u • (h • fderiv ℝ G x v)
  let ψ' : ℝ → F := fun u ↦ h • fderiv ℝ G (x + (u * h) • v) v - h • fderiv ℝ G x v
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (ψ' u) u := fun u ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ x + (r * h) • v) (h • v) u := by
      have h1 := (((hasDerivAt_id' u).mul_const h).smul_const v).const_add x; rwa [one_mul] at h1
    have hG_u : HasDerivAt (fun r : ℝ ↦ G (x + (r * h) • v))
        (h • fderiv ℝ G (x + (u * h) • v) v) u := by
      have h1 := (hG (x + (u * h) • v)).hasFDerivAt.comp_hasDerivAt u hline; rwa [map_smul] at h1
    have hu : HasDerivAt (fun r : ℝ ↦ r • (h • fderiv ℝ G x v)) (h • fderiv ℝ G x v) u := by
      simpa only [one_smul] using (hasDerivAt_id' u).smul_const (h • fderiv ℝ G x v)
    exact (hG_u.sub_const (G x)).sub hu
  have hψ'_cont : Continuous ψ' :=
    (continuous_const.smul (((continuous_of_norm_sub_le hLip).comp (by fun_prop)).clm_apply
      continuous_const)).sub continuous_const
  rw [show G (x + h • v) - G x - h • fderiv ℝ G x v = ψ 1 - ψ 0 by simp [ψ],
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hψ_deriv u)
      (hψ'_cont.intervalIntegrable 0 1)]
  have hbound : ∀ u ∈ Ioc (0 : ℝ) 1, ‖ψ' u‖ ≤ L * |h| ^ 2 * u := fun u hu ↦ by
    rw [show ψ' u = h • (fderiv ℝ G (x + (u * h) • v) - fderiv ℝ G x) v by simp [ψ', smul_sub],
      norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((fderiv ℝ G _ - fderiv ℝ G x).le_opNorm v)
      (abs_nonneg _)).trans ?_
    rw [hv, mul_one]
    refine (mul_le_mul_of_nonneg_left (hLip _ _) (abs_nonneg _)).trans_eq ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hu.1, hv, mul_one]
    ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hbound) (Continuous.intervalIntegrable (by fun_prop) 0 1 :
      IntervalIntegrable (fun u : ℝ ↦ L * |h| ^ 2 * u) volume 0 1)
  have hint_id : (∫ u in (0 : ℝ)..1, u) = (1 / 2 : ℝ) := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) u u :=
      fun u _ ↦ by convert (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ) using 1; norm_num; ring
    linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_id.intervalIntegrable 0 1)]
  exact hint_le.trans_eq (by rw [intervalIntegral.integral_const_mul, hint_id]; ring)

/-- **Quantitative error bound for `forwardDiffQuotient`**: if `F` is differentiable with
`L`-Lipschitz Fréchet derivative, then the `j`-th column error is at most `(L / 2) * |Δ j|`. -/
theorem norm_forwardDiffQuotient_col_sub_le {K L_dim : ℕ}
    {F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L_dim)} {L : ℝ}
    (hF : Differentiable ℝ F) (hLip : ∀ y₁ y₂, ‖fderiv ℝ F y₁ - fderiv ℝ F y₂‖ ≤ L * ‖y₁ - y₂‖)
    (x : EuclideanSpace ℝ (Fin K)) (Δ : Fin K → ℝ) (j : Fin K) (hΔ : Δ j ≠ 0) :
    ‖Matrix.toEuclideanLin (forwardDiffQuotient F x Δ - jacobian F x)
        (EuclideanSpace.single j 1)‖ ≤ (L / 2) * |Δ j| := by
  let e : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e]
  have hcol : Matrix.toEuclideanLin (forwardDiffQuotient F x Δ - jacobian F x) e =
      (Δ j)⁻¹ • (F (x + Δ j • e) - F x - Δ j • fderiv ℝ F x e) := by
    ext k; rw [map_sub, LinearMap.sub_apply, PiLp.sub_apply, toEuclideanLin_jacobian_apply,
      toEuclideanLin_single_apply, forwardDiffQuotient_apply]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e]; field_simp
  rw [hcol, norm_smul, Real.norm_eq_abs, abs_inv]
  have habs_pos : 0 < |Δ j| := abs_pos.mpr hΔ
  calc |Δ j|⁻¹ * ‖F (x + Δ j • e) - F x - Δ j • fderiv ℝ F x e‖
    _ ≤ |Δ j|⁻¹ * ((L / 2) * |Δ j| ^ 2) := mul_le_mul_of_nonneg_left
        (norm_taylor_one_rem_le hF hLip x e he (Δ j)) (inv_nonneg.mpr (abs_nonneg _))
    _ = (L / 2) * |Δ j| := by field_simp

private lemma toEuclideanLin_symmDiffQuotient_sub_single {K L_dim : ℕ}
    (F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L_dim))
    (x : EuclideanSpace ℝ (Fin K)) (Δ : Fin K → ℝ) (j : Fin K) (hΔ : Δ j ≠ 0) :
    let e : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single j 1
    Matrix.toEuclideanLin (symmDiffQuotient F x Δ - jacobian F x) e =
      (2 * Δ j)⁻¹ • ((F (x + Δ j • e) - F x - Δ j • fderiv ℝ F x e) -
        (F (x + (-Δ j) • e) - F x - (-Δ j) • fderiv ℝ F x e)) := by
  intro e; ext k
  rw [map_sub, LinearMap.sub_apply, PiLp.sub_apply, toEuclideanLin_jacobian_apply,
    toEuclideanLin_single_apply, symmDiffQuotient_apply, neg_smul, ← sub_eq_add_neg]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e]; field_simp; ring

/-- **Quantitative `O(\Delta)` error bound for `symmDiffQuotient`**: if `F` is differentiable with
`L`-Lipschitz Fréchet derivative, then the `j`-th column error is at most `(L / 2) * |Δ j|`. -/
theorem norm_symmDiffQuotient_col_sub_le {K L_dim : ℕ}
    {F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L_dim)} {L : ℝ}
    (hF : Differentiable ℝ F) (hLip : ∀ y₁ y₂, ‖fderiv ℝ F y₁ - fderiv ℝ F y₂‖ ≤ L * ‖y₁ - y₂‖)
    (x : EuclideanSpace ℝ (Fin K)) (Δ : Fin K → ℝ) (j : Fin K) (hΔ : Δ j ≠ 0) :
    ‖Matrix.toEuclideanLin (symmDiffQuotient F x Δ - jacobian F x)
        (EuclideanSpace.single j 1)‖ ≤ (L / 2) * |Δ j| := by
  let e : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e]
  rw [toEuclideanLin_symmDiffQuotient_sub_single F x Δ j hΔ, norm_smul, Real.norm_eq_abs, abs_inv]
  have hplus := norm_taylor_one_rem_le hF hLip x e he (Δ j)
  have hminus := norm_taylor_one_rem_le hF hLip x e he (-Δ j); rw [abs_neg] at hminus
  have h2_pos : 0 < |2 * Δ j| := abs_pos.mpr (mul_ne_zero two_ne_zero hΔ)
  calc |2 * Δ j|⁻¹ * _ ≤ |2 * Δ j|⁻¹ * (L * |Δ j| ^ 2) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans ((add_le_add hplus hminus).trans_eq (by ring)))
        (inv_nonneg.mpr (abs_nonneg _))
    _ = (L / 2) * |Δ j| := by rw [abs_mul, abs_two]; field_simp

private lemma continuous_multilinear_eval {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (m : Fin n → E) :
    Continuous (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F ↦ M m) :=
  continuous_of_norm_sub_le (L := ∏ i : Fin n, ‖m i‖)
    fun N M ↦ ((N - M).le_opNorm m).trans_eq (mul_comm _ _)

private lemma taylor_two_integral_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : E → F} (hG : ContDiff ℝ 2 G) (hD2_cont : Continuous (iteratedFDeriv ℝ 2 G))
    (x v : E) (h : ℝ) :
    G (x + h • v) - G x - h • fderiv ℝ G x v = ∫ u in (0 : ℝ)..1,
      ((1 - u) * h ^ 2) • iteratedFDeriv ℝ 2 G (x + (u * h) • v) ![v, v] := by
  let φ : ℝ → F := fun u ↦ (1 - u) • (h • fderiv ℝ G (x + (u * h) • v) v) + G (x + (u * h) • v)
  let φ' : ℝ → F := fun u ↦ ((1 - u) * h ^ 2) • iteratedFDeriv ℝ 2 G (x + (u * h) • v) ![v, v]
  have hDf_diff : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hG_diff : Differentiable ℝ G := hG.differentiable (by simp)
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ x + (r * h) • v) (h • v) u := by
      have h1 := (((hasDerivAt_id' u).mul_const h).smul_const v).const_add x; rwa [one_mul] at h1
    have hDf_line : HasDerivAt (fun r : ℝ ↦ fderiv ℝ G (x + (r * h) • v))
        (h • fderiv ℝ (fderiv ℝ G) (x + (u * h) • v) v) u := by
      have h1 := (hDf_diff (x + (u * h) • v)).hasFDerivAt.comp_hasDerivAt u hline
      rwa [map_smul] at h1
    have hDf_v : HasDerivAt (fun r : ℝ ↦ h • fderiv ℝ G (x + (r * h) • v) v)
        ((h ^ 2) • iteratedFDeriv ℝ 2 G (x + (u * h) • v) ![v, v]) u := by
      have happ := ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt u
        hDf_line).const_smul h
      change HasDerivAt (fun r ↦ h • fderiv ℝ G (x + (r * h) • v) v) _ u at happ
      rw [map_smul, ContinuousLinearMap.apply_apply, smul_smul, ← sq] at happ
      simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using happ
    have hG_u : HasDerivAt (fun r : ℝ ↦ G (x + (r * h) • v))
        (h • fderiv ℝ G (x + (u * h) • v) v) u := by
      have h1 := (hG_diff (x + (u * h) • v)).hasFDerivAt.comp_hasDerivAt u hline
      rwa [map_smul] at h1
    have h1u : HasDerivAt (fun r : ℝ ↦ (1 - r : ℝ)) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
    convert (h1u.smul hDf_v).add hG_u using 1; simp only [φ', smul_smul]; module
  have hφ'_cont : Continuous φ' :=
    (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) * h ^ 2).smul
      ((continuous_multilinear_eval ![v, v]).comp (hD2_cont.comp (by fun_prop)))
  rw [show G (x + h • v) - G x - h • fderiv ℝ G x v = φ 1 - φ 0 by simp [φ]; abel,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hφ_deriv u)
      (hφ'_cont.intervalIntegrable 0 1)]

/-- **Quantitative `O(\Delta^2)` error bound for `symmDiffQuotient` on `C^2` maps**: if `F` is
`C^2` with `L₂`-Lipschitz `iteratedFDeriv ℝ 2 F`, the `j`-th column error is at most
`(L₂ / 6) * |Δ j| ^ 2`. -/
theorem norm_symmDiffQuotient_col_sub_le_sq {K L_dim : ℕ}
    {F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin L_dim)} {L₂ : ℝ} (hF : ContDiff ℝ 2 F)
    (hLip2 : ∀ y₁ y₂, ‖iteratedFDeriv ℝ 2 F y₁ - iteratedFDeriv ℝ 2 F y₂‖ ≤ L₂ * ‖y₁ - y₂‖)
    (x : EuclideanSpace ℝ (Fin K)) (Δ : Fin K → ℝ) (j : Fin K) (hΔ : Δ j ≠ 0) :
    ‖Matrix.toEuclideanLin (symmDiffQuotient F x Δ - jacobian F x)
        (EuclideanSpace.single j 1)‖ ≤ (L₂ / 6) * |Δ j| ^ 2 := by
  have hD2_cont : Continuous (iteratedFDeriv ℝ 2 F) := continuous_of_norm_sub_le hLip2
  let e : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e]
  rw [toEuclideanLin_symmDiffQuotient_sub_single F x Δ j hΔ]
  have hint_sub :
      (F (x + Δ j • e) - F x - Δ j • fderiv ℝ F x e) -
        (F (x + (-Δ j) • e) - F x - (-Δ j) • fderiv ℝ F x e) =
      ∫ u in (0 : ℝ)..1, ((1 - u) * (Δ j) ^ 2) •
        (iteratedFDeriv ℝ 2 F (x + (u * Δ j) • e) ![e, e] -
          iteratedFDeriv ℝ 2 F (x + (u * (-Δ j)) • e) ![e, e]) := by
    have hi : ∀ c : ℝ, IntervalIntegrable (fun u : ℝ ↦ ((1 - u) * c ^ 2) •
        iteratedFDeriv ℝ 2 F (x + (u * c) • e) ![e, e]) volume 0 1 := fun c ↦
      ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) * c ^ 2).smul
        ((continuous_multilinear_eval ![e, e]).comp
          (hD2_cont.comp (by fun_prop)))).intervalIntegrable 0 1
    rw [taylor_two_integral_eq hF hD2_cont x e (Δ j),
      taylor_two_integral_eq hF hD2_cont x e (-Δ j),
      ← intervalIntegral.integral_sub (hi (Δ j)) (hi (-Δ j))]
    exact intervalIntegral.integral_congr fun u _ ↦ by simp only [neg_sq, smul_sub]
  have hbound : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖((1 - u) * (Δ j) ^ 2) • (iteratedFDeriv ℝ 2 F (x + (u * Δ j) • e) ![e, e] -
        iteratedFDeriv ℝ 2 F (x + (u * (-Δ j)) • e) ![e, e])‖ ≤
      2 * L₂ * |Δ j| ^ 3 * (u - u ^ 2) := fun u hu ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2), abs_pow]
    have hdiff_op : ‖iteratedFDeriv ℝ 2 F (x + (u * Δ j) • e) ![e, e] -
          iteratedFDeriv ℝ 2 F (x + (u * (-Δ j)) • e) ![e, e]‖ ≤ 2 * L₂ * |Δ j| * u := by
      have hle := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 2 F (x + (u * Δ j) • e) -
          iteratedFDeriv ℝ 2 F (x + (u * (-Δ j)) • e)) ![e, e]
      simp only [sub_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, he, mul_one] at hle
      refine hle.trans ((hLip2 _ _).trans_eq ?_)
      rw [show (x + (u * Δ j) • e) - (x + (u * (-Δ j)) • e) = (2 * u * Δ j) • e by module,
        norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_pos hu.1]
      ring
    exact (mul_le_mul_of_nonneg_left hdiff_op
      (mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg _))).trans_eq (by ring)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hbound) (Continuous.intervalIntegrable (by fun_prop) 0 1 :
      IntervalIntegrable (fun u : ℝ ↦ 2 * L₂ * |Δ j| ^ 3 * (u - u ^ 2)) volume 0 1)
  have hint_poly :
      (∫ u in (0 : ℝ)..1, 2 * L₂ * |Δ j| ^ 3 * (u - u ^ 2)) = (L₂ / 3) * |Δ j| ^ 3 := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 - (1 / 3 : ℝ) * y ^ 3) (u - u ^ 2) u := by
      intro u _
      convert ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).sub
        ((hasDerivAt_pow 3 u).const_mul (1 / 3 : ℝ)) using 1
      norm_num; ring
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1 :
        IntervalIntegrable (fun u : ℝ ↦ u - u ^ 2) volume 0 1)]; norm_num; ring
  rw [hint_sub, norm_smul, Real.norm_eq_abs, abs_inv]
  have h2_pos : 0 < |2 * Δ j| := abs_pos.mpr (mul_ne_zero two_ne_zero hΔ)
  refine (mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_poly)
    (inv_nonneg.mpr (abs_nonneg _))).trans_eq ?_
  rw [abs_mul, abs_two]; field_simp; ring

section
variable {N : ℕ} (JNext : Matrix (Fin N) (Fin N) ℝ)
  (Phi : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
  (pCurr : ℝ) (x : EuclideanSpace ℝ (Fin N))

/-- Cropped Jacobian update `JNext - jacobian (Phi pCurr) x`. -/
noncomputable def croppedJacobianStep : Matrix (Fin N) (Fin N) ℝ :=
  JNext - jacobian (Phi pCurr) x

/-- Definitional unfolding of `croppedJacobianStep`. -/
lemma croppedJacobianStep_def :
    croppedJacobianStep JNext Phi pCurr x = JNext - jacobian (Phi pCurr) x := rfl

/-- Pointwise evaluation of `croppedJacobianStep`. -/
@[simp, grind =]
lemma croppedJacobianStep_apply (i j : Fin N) :
    croppedJacobianStep JNext Phi pCurr x i j = JNext i j - jacobian (Phi pCurr) x i j := rfl

end

/-- Exact second-order product-rule identity for the Jacobian matrix of a discrete forward-Euler
step `y ↦ discreteForwardEulerStep f theta (zNextFun y) zNextFun pCurr pNext y` at `x`. -/
theorem jacobian_discreteForwardEulerStep_eq {N M : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (zNextFun : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (pCurr pNext : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (hz_diff : DifferentiableAt ℝ zNextFun x)
    (hDf_diff : DifferentiableAt ℝ (fderiv ℝ zNextFun) x)
    (hPhi_diff : DifferentiableAt ℝ (inimDrift f theta pCurr) x) :
    jacobian (fun y ↦ discreteForwardEulerStep f theta (zNextFun y) zNextFun pCurr pNext y) x =
      jacobian zNextFun x - (pCurr - pNext) •
        (Matrix.of (fun i j ↦
          iteratedFDeriv ℝ 2 zNextFun x
            ![EuclideanSpace.single j 1, inimDrift f theta pCurr x] i) +
        jacobian zNextFun x * jacobian (inimDrift f theta pCurr) x) := by
  have hfun : (fun y ↦ discreteForwardEulerStep f theta (zNextFun y) zNextFun pCurr pNext y) =
      fun y ↦ zNextFun y - (pCurr - pNext) • ((fderiv ℝ zNextFun y) (inimDrift f theta pCurr y)) :=
    by ext y i; rw [discreteForwardEulerStep_eq_fderiv]
  have hclm := hDf_diff.hasFDerivAt.clm_apply hPhi_diff.hasFDerivAt
  have hsub : DifferentiableAt ℝ
      (fun y ↦ (pCurr - pNext) • (fderiv ℝ zNextFun y) (inimDrift f theta pCurr y)) x :=
    (hclm.const_smul (pCurr - pNext)).differentiableAt
  rw [hfun]; ext i j
  rw [jacobian_apply, fderiv_fun_sub hz_diff hsub,
    fderiv_fun_const_smul hclm.differentiableAt (pCurr - pNext), hclm.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← jacobian_apply zNextFun x i j, show fderiv ℝ zNextFun x
      (fderiv ℝ (inimDrift f theta pCurr) x (EuclideanSpace.single j 1)) i =
      (jacobian zNextFun x * jacobian (inimDrift f theta pCurr) x) i j by
    rw [← toEuclideanLin_jacobian_apply, Matrix.toLpLin_apply]
    change (jacobian zNextFun x *ᵥ
      fun m ↦ (fderiv ℝ (inimDrift f theta pCurr) x (EuclideanSpace.single j 1)).ofLp m) i = _
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [jacobian_apply, jacobian_apply], add_comm]

/-- Concrete 1D counterexample witnessing the discrepancy in the displayed Jacobian identity of
Section 3.2 (p. 7 of `arXiv:2202.00113v1`, preceding ). -/
theorem section_32_line578_counterexample :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ z _ ↦ z
    let theta : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let zNextFun : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun y ↦ ((1 / 2 : ℝ) * inner ℝ e₀ y ^ 2) • e₀
    jacobian (fun y ↦ discreteForwardEulerStep f theta (zNextFun y) zNextFun 0 1 y) e₀ 0 0 = 3 ∧
      jacobian zNextFun e₀ 0 0 -
        iteratedFDeriv ℝ 2 zNextFun e₀ ![e₀, inimDrift f theta 0 e₀] 0 = 0 := by
  intro f theta e₀ zNextFun
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ _).toContinuousLinearMap e₀
  have hDf : ∀ y : EuclideanSpace ℝ (Fin 1), HasFDerivAt zNextFun ((L y • L).smulRight e₀) y :=
    fun y ↦ by
      have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (L w * L w))
          (L y • L) y := by
        convert (L.hasFDerivAt.mul L.hasFDerivAt).const_mul (1 / 2 : ℝ) using 1
        ext v; simp [smul_eq_mul]; ring
      simpa only [zNextFun, show ∀ w, L w = inner ℝ e₀ w from fun _ ↦ rfl, sq] using
        hsq.smul_const e₀
  have hDf_fun : fderiv ℝ zNextFun = fun y ↦ L y • L.smulRight e₀ := funext fun y ↦ by
    rw [(hDf y).fderiv]; ext v; simp [smul_smul]
  have hPhi_eq : inimDrift f theta 0 = fun y : EuclideanSpace ℝ (Fin 1) ↦ y := by
    ext y i; simp [f]
  have hjac := jacobian_discreteForwardEulerStep_eq f theta zNextFun 0 1 e₀
    (hDf e₀).differentiableAt
    (by rw [hDf_fun]; exact (L.differentiable.smul_const (L.smulRight e₀)) e₀)
    (by rw [hPhi_eq]; exact differentiableAt_id)
  have hLe₀ : L e₀ = 1 := by
    rw [show L e₀ = inner ℝ e₀ e₀ from rfl, real_inner_self_eq_norm_sq]; simp [e₀]
  have hjz : jacobian zNextFun e₀ 0 0 = 1 := by
    rw [jacobian_apply, (hDf e₀).fderiv]; simp [e₀, hLe₀]
  have hjPhi : jacobian (inimDrift f theta 0) e₀ 0 0 = 1 := by
    rw [hPhi_eq, jacobian_apply, fderiv_fun_id]; simp
  have hD2 : iteratedFDeriv ℝ 2 zNextFun e₀ ![e₀, inimDrift f theta 0 e₀] 0 = 1 := by
    rw [show inimDrift f theta 0 e₀ = e₀ by simp [f], iteratedFDeriv_two_apply, hDf_fun,
      (L.hasFDerivAt.smul_const (L.smulRight e₀)).fderiv]; simp [e₀, hLe₀]
  refine ⟨?_, by rw [hjz, hD2, sub_self]⟩
  have hentry := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hjac
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
    hjz, hjPhi, show iteratedFDeriv ℝ 2 zNextFun e₀
      ![EuclideanSpace.single (0 : Fin 1) 1, inimDrift f theta 0 e₀] 0 = 1 from hD2] at hentry
  linarith

/-- **Small-step limit of the shifted Jacobian ( correction)**:
if `z_q` has continuous Fréchet derivative at `x`, then `jacobian z_q (x + δ • e_j)` converges
to `+jacobian z_q x` as `δ → 0` (not `-jacobian z_q x`). -/
theorem jacobian_shift_tendsto {N : ℕ}
    (z_q : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (j : Fin N) (hfderiv : ContinuousAt (fderiv ℝ z_q) x) :
    Tendsto (fun δ : ℝ ↦ jacobian z_q (x + δ • EuclideanSpace.single j 1))
      (𝓝 0) (𝓝 (jacobian z_q x)) := by
  have hshift : Tendsto (fun δ : ℝ ↦ x + δ • EuclideanSpace.single j 1) (𝓝 0) (𝓝 x) := by
    simpa [zero_smul, add_zero] using
      (by fun_prop : Continuous fun δ : ℝ ↦ x + δ • EuclideanSpace.single j 1).tendsto 0
  let toJac : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →
      Matrix (Fin N) (Fin N) ℝ := fun L ↦ Matrix.of fun i k ↦ L (EuclideanSpace.single k 1) i
  have htoJac : Continuous toJac := continuous_matrix fun i k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single k 1)).continuous
  rw [show (fun δ : ℝ ↦ jacobian z_q (x + δ • EuclideanSpace.single j 1)) =
      fun δ : ℝ ↦ toJac (fderiv ℝ z_q (x + δ • EuclideanSpace.single j 1)) from
    funext fun _ ↦ by ext i k; exact jacobian_apply z_q _ i k,
    show jacobian z_q x = toJac (fderiv ℝ z_q x) from by ext i k; exact jacobian_apply z_q x i k]
  exact (htoJac.tendsto (fderiv ℝ z_q x)).comp (hfderiv.tendsto.comp hshift)

/-- Concrete identity-flow counterexample showing that the minus sign in
 fails to approximate `D_x z(q; p, x + \Delta_i e_i)`: for every
`Δ ≠ 0`, `jacobian (z q p) (x + Δ • e_0) 0 0 = 1` whereas `(-jacobian (z q p) x) 0 0 = -1`. -/
theorem section_32_newton_xi_sign_counterexample (p q : ℝ) :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let theta : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let z : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ y ↦ y
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let x : EuclideanSpace ℝ (Fin 1) := 0
    IsFlowConsistent z theta p q ∧ IsStateTrajectory f z theta p q x ∧
      ∀ Δ : ℝ, Δ ≠ 0 →
        jacobian (z q p) (x + Δ • e₀) 0 0 = 1 ∧ (-jacobian (z q p) x) 0 0 = -1 := by
  intro f theta z e₀ x
  refine ⟨?_, ?_, fun Δ _ ↦ ⟨?_, ?_⟩⟩
  · rw [isFlowConsistent_iff]; intro _ _ _ _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  · rw [isStateTrajectory_iff]; exact ⟨rfl, fun t _ ↦ (hasDerivAt_const t x).hasDerivWithinAt⟩
  · rw [jacobian_apply, show z q p = fun y ↦ y from rfl, fderiv_fun_id]; simp
  · rw [Matrix.neg_apply, jacobian_apply, show z q p = fun y ↦ y from rfl, fderiv_fun_id]; simp

/-! ### Non-Vacuity Benchmark Witness for Discrete Architectures -/

/-- Non-vacuity benchmark witness on `f t z u = z`, quadratic terminal loss
`T y = (1 / 2) ‖y‖ ^ 2`, and depth grid `p = ![0, 1 / 2, 1]`, jointly instantiating
`discreteForwardRollout_scalar_linear`, `discreteForwardEulerStep_local_error`,
`symmDiffQuotient_eq_jacobian_linear`, `imbeddingIntegralForwardPass_eq_flow`, and
`imbeddingIntegralBackwardPass_eq_imbeddedAdjoint`. -/
theorem discrete_forward_benchmark_witness (x : EuclideanSpace ℝ (Fin 1)) :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ z _ ↦ z
    let R : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
    let T : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let theta : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let z : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t r y ↦ Real.exp (t - r) • y
    let lam : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t r y ↦ Real.exp (2 - r - t) • y
    let p : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let Δ : Fin 1 → ℝ := fun _ ↦ 1 / 10
    let dp_z : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ -fderiv ℝ (fun y ↦ z (p (Fin.last 2)) s y) x (inimDrift f theta s x)
    let dp_lam : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦
      -(fderiv ℝ (fun y ↦ imbeddedAdjoint lam s y) x (inimDrift f theta s x) +
        (fderiv ℝ (fun z' ↦ f s z' (inimControlInit theta s x)) x).adjoint
          (imbeddedAdjoint lam s x) +
        gradient (fun z' ↦ R s z' (inimControlInit theta s x)) x)
    discreteForwardRollout f theta p 0 x = (9 / 4 : ℝ) • x ∧
      (fun pNext ↦ z 1 (1 / 2) x -
          discreteForwardEulerStep f theta (z 1 pNext x) (z 1 pNext) (1 / 2) pNext x)
        =o[𝓝 (1 / 2)] (fun pNext ↦ pNext - 1 / 2) ∧
      symmDiffQuotient (z 1 0) x Δ = jacobian (z 1 0) x ∧
      (∀ i : Fin 3, imbeddingIntegralForwardPass dp_z p x i = z (p (Fin.last 2)) (p i) x) ∧
      (∀ i : Fin 3,
        imbeddingIntegralBackwardPass T dp_lam p x i = imbeddedAdjoint lam (p i) x) := by
  intro f R T theta z lam p Δ dp_z dp_lam
  have hp_mono : Monotone p :=
    Fin.monotone_iff_le_succ.mpr fun j ↦ by fin_cases j <;> norm_num [p]
  have hp2 : p (Fin.last 2) = 1 := rfl
  have hcons : IsFlowConsistent z theta (p 0) (p (Fin.last 2)) := by
    rw [isFlowConsistent_iff]; intro _ _ _ _ _ y _ _ _
    exact ⟨by simp only [z, smul_smul, ← Real.exp_add]; congr 2; ring, rfl⟩
  have hz_all : ∀ r, IsStateTrajectory f z theta r 1 x := fun r ↦ by
    rw [isStateTrajectory_iff]; refine ⟨by simp [z], fun t _ ↦ ?_⟩
    simpa [f, theta] using ((hasDerivAt_id t).sub_const r).exp.smul_const x |>.hasDerivWithinAt
  have hdiff_z : ∀ q' : ℝ × EuclideanSpace ℝ (Fin 1),
      DifferentiableAt ℝ (fun q'' : ℝ × EuclideanSpace ℝ (Fin 1) ↦ z 1 q''.1 q''.2) q' :=
    fun _ ↦ (((differentiableAt_const (1 : ℝ)).sub differentiableAt_fst).exp).smul
      differentiableAt_snd
  have hJ_cont_z : ContinuousAt (fun r ↦ fderiv ℝ (fun y ↦ z 1 r y) x) (1 / 2) := by
    rw [show (fun r ↦ fderiv ℝ (fun y ↦ z 1 r y) x) = fun r ↦
        Real.exp (1 - r) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) from funext fun r ↦
      (Real.exp (1 - r) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).fderiv]
    exact ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).smul
      continuous_const).continuousAt
  have hgradT : ∀ y : EuclideanSpace ℝ (Fin 1), gradient T y = y := fun y ↦
    ext_inner_right ℝ fun _ ↦ by
      have hf := ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).const_mul (1 / 2 : ℝ)
      rw [inner_gradient_eq_fderiv, show T = fun y₁ ↦ (1 / 2 : ℝ) * inner ℝ (id y₁) (id y₁) by
        ext v; simp [T], hf.fderiv]; simp [fderivInnerCLM_apply, real_inner_comm]; ring
  have hgrad0 : ∀ (g : EuclideanSpace ℝ (Fin 1) → ℝ) y, (∀ v, g v = 0) → gradient g y = 0 :=
    fun g y hg ↦ ext_inner_right ℝ fun _ ↦ by
      rw [inner_gradient_eq_fderiv, show g = fun _ ↦ 0 from funext hg,
        (hasFDerivAt_const (0 : ℝ) _).fderiv]; simp
  have hlam_all : ∀ s r, IsAdjointTrajectory f R T z theta lam r 1 (z r s x) := fun s r ↦ by
    rw [isAdjointTrajectory_iff]; refine ⟨?_, fun t _ ↦ ?_⟩
    · simp only [lam, z, hgradT, smul_smul, ← Real.exp_add]; congr 2; ring
    · have hd : HasDerivAt (fun τ ↦ Real.exp (2 - r - τ) • z r s x)
          (-Real.exp (2 - r - t) • z r s x) t := by
        simpa [neg_smul] using ((hasDerivAt_id t).const_sub (2 - r)).exp.smul_const (z r s x)
      rw [adjointRhs_apply, show fderiv ℝ (fun z' ↦ f t z' (theta t r (z r s x))) (z t r (z r s x))
          = ContinuousLinearMap.id ℝ _ from (ContinuousLinearMap.id ℝ _).fderiv,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hgrad0 _ _ (fun _ ↦ rfl),
        add_zero, ← neg_smul]; exact hd.hasDerivWithinAt
  have hDf_cont : ∀ s, ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun y ↦ f q'.1 y (theta q'.1 s x)) q'.2) (Icc s 1 ×ˢ univ) := fun s ↦ by
    simpa only [f, fderiv_fun_id] using (continuousOn_const :
      ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (Icc s 1 ×ˢ univ))
  have hdiff_lam : DifferentiableOn ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      imbeddedAdjoint lam q'.1 q'.2) (Icc (p 0) (p (Fin.last 2)) ×ˢ univ) := by
    simp only [imbeddedAdjoint_apply, lam]
    exact (((((differentiable_const (2 : ℝ)).sub differentiable_fst).sub
      differentiable_fst).exp).smul differentiable_snd).differentiableOn
  have hint_z : IntervalIntegrable dp_z volume (p 0) (p (Fin.last 2)) := by
    have heq : dp_z = fun s ↦ -Real.exp (1 - s) • x := funext fun s ↦ by
      dsimp only [dp_z]; rw [hp2, show z 1 s = ⇑(Real.exp (1 - s) • ContinuousLinearMap.id ℝ _)
        from rfl, ContinuousLinearMap.fderiv]; simp [inimDrift_apply, f, theta, neg_smul]
    rw [heq]; exact (((Real.continuous_exp.comp (continuous_const.sub continuous_id)).neg).smul
      continuous_const).intervalIntegrable (p 0) (p (Fin.last 2))
  have hint_lam : IntervalIntegrable dp_lam volume (p 0) (p (Fin.last 2)) := by
    have heq : dp_lam = fun s ↦ (-2 * Real.exp (2 - s - s)) • x := funext fun s ↦ by
      dsimp only [dp_lam]
      rw [show imbeddedAdjoint lam s = ⇑(Real.exp (2 - s - s) • ContinuousLinearMap.id ℝ _)
        from rfl, show (fun z' ↦ f s z' (inimControlInit theta s x)) =
        ⇑(ContinuousLinearMap.id ℝ _) from rfl, ContinuousLinearMap.fderiv,
        ContinuousLinearMap.fderiv, ContinuousLinearMap.adjoint_id, hgrad0 _ _ (fun _ ↦ rfl),
        add_zero]
      simp only [inimDrift_apply, f, theta, smul_apply, ContinuousLinearMap.id_apply]
      rw [← two_smul ℝ, smul_smul, ← neg_smul]; congr 1; ring
    rw [heq]; exact ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).sub continuous_id))).smul
      continuous_const).intervalIntegrable (p 0) (p (Fin.last 2))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hlin := discreteForwardRollout_scalar_linear (N := 1) (M := 1) (fun _ ↦ 1) theta p 0 x
    rw [show (fun _ (z' : EuclideanSpace ℝ (Fin 1)) (_ : EuclideanSpace ℝ (Fin 1)) ↦
        (1 : ℝ) • z') = f from by ext _ _ _; simp [f],
      show Finset.univ.filter (fun k : Fin 2 ↦ (0 : Fin 3).val ≤ k.val) = Finset.univ by
        ext k; simp, Fin.prod_univ_two] at hlin
    rw [hlin]; simp [p]; norm_num
  · exact discreteForwardEulerStep_local_error (p₀ := 0) (pCurr := 1 / 2) (q := 1) (t := 1)
      (by norm_num) (by norm_num) le_rfl (by rw [← hp2]; exact hcons) (hz_all (1 / 2))
      (hdiff_z (1 / 2, x)) hJ_cont_z
  · let T_lin : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      Real.exp 1 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    rw [show z 1 0 = T_lin from funext fun y ↦ by simp [z, T_lin]]
    exact symmDiffQuotient_eq_jacobian_linear T_lin x Δ (fun _ ↦ by norm_num [Δ])
  · exact fun i ↦ imbeddingIntegralForwardPass_eq_flow hp_mono hcons
      (fun r _ ↦ by rw [hp2]; exact hz_all r)
      (fun q' _ ↦ by rw [hp2]; exact (hdiff_z q').differentiableWithinAt)
      (fun _ _ ↦ rfl) hint_z i
  · exact fun i ↦ imbeddingIntegralBackwardPass_eq_imbeddedAdjoint hp_mono
      (by rw [hp2]; simp [imbeddedAdjoint_apply, lam, hgradT]; ring_nf; simp) hcons
      (fun s _ ↦ by rw [hp2]; exact hz_all s)
      (fun s _ r _ ↦ by rw [hp2]; exact hlam_all s r)
      (fun s _ ↦ by rw [hp2]; exact hDf_cont s) hdiff_lam (fun _ _ ↦ rfl) hint_lam i

end Papers.arxiv_2202_00113

end
