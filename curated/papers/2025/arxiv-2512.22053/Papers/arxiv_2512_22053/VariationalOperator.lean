/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. Shalgin, "Local identifiability of a
   parameter function in a system of differential equations", arXiv:2512.22053v1,
   https://arxiv.org/abs/2512.22053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ParametricLinear
public import Papers.arxiv_2512_22053.MatrixMininorm
public import Papers.arxiv_2512_22053.RegularODE
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Partial Jacobians, Fundamental Matrix, and the Variational Operator $\Psi_{\tau, \theta}$

Partial Jacobian matrices, linearized state and parameter coefficient matrices along a reference
Cauchy solution, the two-parameter fundamental matrix $Y_\tau(t)$, and the variational integral
operator $\Psi_{\tau, \theta}$ for the parameter-dependent ODE system
$$\dot{x}(t) = f(t, x(t), p(t)), \qquad t \in [0, T], \quad x(0) = x_0,$$
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_22053.dfdxMatrix`, `Papers.arxiv_2512_22053.dfdxMatrix_def`,
  `Papers.arxiv_2512_22053.toEuclideanLin_dfdxMatrix`,
  `Papers.arxiv_2512_22053.dfdxMatrix_apply`,
  `Papers.arxiv_2512_22053.continuousOn_dfdxMatrix`,
  `Papers.arxiv_2512_22053.dfdpMatrix`, `Papers.arxiv_2512_22053.dfdpMatrix_def`,
  `Papers.arxiv_2512_22053.toEuclideanLin_dfdpMatrix`,
  `Papers.arxiv_2512_22053.dfdpMatrix_apply`,
  `Papers.arxiv_2512_22053.continuousOn_dfdpMatrix`.
* `Papers.arxiv_2512_22053.amat`, `Papers.arxiv_2512_22053.amat_def`,
  `Papers.arxiv_2512_22053.continuousOn_amat`,
  `Papers.arxiv_2512_22053.dmat`, `Papers.arxiv_2512_22053.dmat_def`,
  `Papers.arxiv_2512_22053.continuousOn_dmat`,
  `Papers.arxiv_2512_22053.dmat_contDiffOn_of_contDiffOn`.
* `Papers.arxiv_2512_22053.fundamentalMatrix`,
  `Papers.arxiv_2512_22053.fundamentalMatrix_def`,
  `Papers.arxiv_2512_22053.fundamentalMatrix_self`,
  `Papers.arxiv_2512_22053.fundamentalMatrix_mul_fundamentalMatrix`,
  `Papers.arxiv_2512_22053.fundamentalMatrix_mul_swap`,
  `Papers.arxiv_2512_22053.isUnit_fundamentalMatrix`,
  `Papers.arxiv_2512_22053.det_fundamentalMatrix_ne_zero`,
  `Papers.arxiv_2512_22053.fundamentalMatrix_inv_eq`,
  `Papers.arxiv_2512_22053.hasDerivAt_fundamentalMatrix`,
  `Papers.arxiv_2512_22053.hasDerivAt_fundamentalMatrix_inv`,
  `Papers.arxiv_2512_22053.hasDerivAt_toEuclideanCLM_fundamentalMatrix_inv`,
  `Papers.arxiv_2512_22053.continuous_fundamentalMatrix`,
  `Papers.arxiv_2512_22053.continuousOn_fundamentalMatrix`,
  `Papers.arxiv_2512_22053.continuousOn_fundamentalMatrix_inv`,
  `Papers.arxiv_2512_22053.pos_mininorm_fundamentalMatrix`,
  `Papers.arxiv_2512_22053.exists_pos_mininorm_fundamentalMatrix`.
* `Papers.arxiv_2512_22053.psiOp`, `Papers.arxiv_2512_22053.psiOp_def`,
  `Papers.arxiv_2512_22053.psiOp_zero`, `Papers.arxiv_2512_22053.psiOp_smul`,
  `Papers.arxiv_2512_22053.psiOp_add`, `Papers.arxiv_2512_22053.psiOp_sub`.
* `Papers.arxiv_2512_22053.continuousOn_sum_finset`,
  `Papers.arxiv_2512_22053.continuousOn_matrix_toEuclideanLin_apply`,
  `Papers.arxiv_2512_22053.continuousOn_psiOp_integrand`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 145–147 and 198: parameter-Jacobian matrix
    $\mathcal{D}(t) = \frac{\partial f}{\partial p}(t, x(t, \{p_0\}), p_0(t))$
    (`dfdpMatrix`, `dmat`, `dmat_contDiffOn_of_contDiffOn`).
  * Lines 152–156: fundamental matrix $Y_\tau(t)$ of
    $\dot{y} = \frac{\partial f}{\partial x}(t, x(t, \{p_0\}), p_0(t))\,y$ with $Y_\tau(\tau) = I$
    (`dfdxMatrix`, `amat`, `fundamentalMatrix`, and its algebraic, analytic, and coercivity API).
  * Lines 158–162: variational integral operator $\Psi_{\tau,\theta}$ (`psiOp`,
    `psiOp_zero`, `psiOp_smul`, `psiOp_add`, `psiOp_sub`).

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2512_22053

/-! ## Partial Jacobian Matrices, Fundamental Matrix, and the Operator $\Psi_{\tau, \theta}$ -/

section JacobiansDefs

variable {n l : ℕ}
  (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n))
  (D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)))
  (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (p₀ : ℝ → EuclideanSpace ℝ (Fin l))

/-- Partial Jacobian matrix $\frac{\partial f}{\partial x}(z)$ in `EuclideanSpace.basisFun`. -/
@[nolint defsWithUnderscore]
noncomputable def dfdxMatrix (z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm ((fderiv ℝ (fun y ↦ f (z.1, y, z.2.2)) z.2.1).toLinearMap)

/-- Definitional unfolding of `Papers.arxiv_2512_22053.dfdxMatrix`. -/
theorem dfdxMatrix_def (z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)) :
    dfdxMatrix f z =
      Matrix.toEuclideanLin.symm
        ((fderiv ℝ (fun y ↦ f (z.1, y, z.2.2)) z.2.1).toLinearMap) := by
  rfl

/-- Partial Jacobian matrix $\frac{\partial f}{\partial p}(z)$ in `EuclideanSpace.basisFun`. -/
@[nolint defsWithUnderscore]
noncomputable def dfdpMatrix (z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)) :
    Matrix (Fin n) (Fin l) ℝ :=
  Matrix.toEuclideanLin.symm ((fderiv ℝ (fun q ↦ f (z.1, z.2.1, q)) z.2.2).toLinearMap)

/-- Definitional unfolding of `Papers.arxiv_2512_22053.dfdpMatrix`. -/
theorem dfdpMatrix_def (z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)) :
    dfdpMatrix f z =
      Matrix.toEuclideanLin.symm
        ((fderiv ℝ (fun q ↦ f (z.1, z.2.1, q)) z.2.2).toLinearMap) := by
  rfl

/-- State-Jacobian matrix $A(t) = \frac{\partial f}{\partial x}(t, x(t, \{p_0\}), p_0(t))$. -/
@[nolint defsWithUnderscore]
noncomputable def amat (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  dfdxMatrix f (t, cauchySol f D x₀ T p₀ t, p₀ t)

/-- Definitional unfolding of `Papers.arxiv_2512_22053.amat`. -/
theorem amat_def (t : ℝ) :
    amat f D x₀ T p₀ t = dfdxMatrix f (t, cauchySol f D x₀ T p₀ t, p₀ t) := by rfl

/-- Parameter-Jacobian matrix
$\mathcal{D}(t) = \frac{\partial f}{\partial p}(t, x(t, \{p_0\}), p_0(t))$. -/
@[nolint defsWithUnderscore]
noncomputable def dmat (t : ℝ) : Matrix (Fin n) (Fin l) ℝ :=
  dfdpMatrix f (t, cauchySol f D x₀ T p₀ t, p₀ t)

/-- Definitional unfolding of `Papers.arxiv_2512_22053.dmat`. -/
theorem dmat_def (t : ℝ) :
    dmat f D x₀ T p₀ t = dfdpMatrix f (t, cauchySol f D x₀ T p₀ t, p₀ t) := by rfl

/-- Two-parameter fundamental matrix $Y_\tau(t)$ of $\dot{y} = A(t)\, y$ with $Y_\tau(\tau) = I$,
built from `TauCeti.linearPropagator` on the clamped `amat` path. -/
@[nolint defsWithUnderscore]
noncomputable def fundamentalMatrix (τ t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (TauCeti.linearPropagator
    (TauCeti.extendIcc 0 (max 0 T) (le_max_left 0 T)
      (fun s ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (amat f D x₀ T p₀ s))) t τ)

/-- Definitional unfolding of `Papers.arxiv_2512_22053.fundamentalMatrix`. -/
theorem fundamentalMatrix_def (τ t : ℝ) :
    fundamentalMatrix f D x₀ T p₀ τ t =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (TauCeti.linearPropagator
        (TauCeti.extendIcc 0 (max 0 T) (le_max_left 0 T)
          (fun s ↦
            Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (amat f D x₀ T p₀ s))) t τ) := by
  rfl

/-- Variational operator
$\Psi_{\tau, \theta}(q) = \int_\tau^\theta Y_\tau(s)^{-1} \mathcal{D}(s) q(s)\,ds$. -/
@[nolint defsWithUnderscore]
noncomputable def psiOp (τ θ : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin l)) :
    EuclideanSpace ℝ (Fin n) :=
  ∫ s in τ..θ, ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin
    ((dmat f D x₀ T p₀ s).toEuclideanLin (q s))

/-- Definitional unfolding of `Papers.arxiv_2512_22053.psiOp`. -/
theorem psiOp_def (τ θ : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin l)) :
    psiOp f D x₀ T p₀ τ θ q = ∫ s in τ..θ,
      ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin
        ((dmat f D x₀ T p₀ s).toEuclideanLin (q s)) := by
  rfl

end JacobiansDefs

section JacobiansAPI

variable {n l : ℕ}
  (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n))
  (z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))

/-- Euclidean action of `dfdxMatrix f z` as the partial `x`-Fréchet derivative. -/
@[simp] theorem toEuclideanLin_dfdxMatrix (v : EuclideanSpace ℝ (Fin n)) :
    (dfdxMatrix f z).toEuclideanLin v = fderiv ℝ (fun y ↦ f (z.1, y, z.2.2)) z.2.1 v := by
  rw [dfdxMatrix_def, Matrix.toEuclideanLin.apply_symm_apply]; rfl

/-- Euclidean action of `dfdpMatrix f z` as the partial `p`-Fréchet derivative. -/
@[simp] theorem toEuclideanLin_dfdpMatrix (u : EuclideanSpace ℝ (Fin l)) :
    (dfdpMatrix f z).toEuclideanLin u = fderiv ℝ (fun q ↦ f (z.1, z.2.1, q)) z.2.2 u := by
  rw [dfdpMatrix_def, Matrix.toEuclideanLin.apply_symm_apply]; rfl

/-- Entrywise evaluation of `dfdxMatrix`. -/
theorem dfdxMatrix_apply (i j : Fin n) : dfdxMatrix f z i j =
    fderiv ℝ (fun y ↦ f (z.1, y, z.2.2)) z.2.1 (EuclideanSpace.single j 1) i := by
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i)
    (toEuclideanLin_dfdxMatrix f z (EuclideanSpace.single j 1))
  simpa [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single,
    Matrix.mulVec_single_one] using h

/-- Entrywise evaluation of `dfdpMatrix`. -/
theorem dfdpMatrix_apply (i : Fin n) (j : Fin l) : dfdpMatrix f z i j =
    fderiv ℝ (fun q ↦ f (z.1, z.2.1, q)) z.2.2 (EuclideanSpace.single j 1) i := by
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i)
    (toEuclideanLin_dfdpMatrix f z (EuclideanSpace.single j 1))
  simpa [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single,
    Matrix.mulVec_single_one] using h

end JacobiansAPI

section FundamentalMatrixAPI

variable {n l : ℕ}
  {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
  {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}

private lemma continuousOn_entry_of_fderiv_snd {k : ℕ} (hf : IsRegularField f D)
    (M : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → Fin n → Fin k → ℝ)
    (G : Fin k → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))
    (hM : ∀ z ∈ D, ∀ i j, M z i j = (fderiv ℝ (fun w ↦ f (z.1, w)) z.2 (G j)) i) :
    ContinuousOn M D := by
  change ContinuousOn (fun z i j ↦ M z i j) D
  rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
  refine ContinuousOn.congr (f := fun z ↦ (fderiv ℝ (fun w ↦ f (z.1, w)) z.2 (G j)) i) ?_
    (fun z hz ↦ by dsimp only; exact hM z hz i j)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (G j)).continuous).comp_continuousOn
    hf.continuousOn_fderiv_snd

/-- Joint continuity of `dfdxMatrix f` on `D` for a regular ODE vector field `f`. -/
theorem continuousOn_dfdxMatrix (hf : IsRegularField f D) : ContinuousOn (dfdxMatrix f) D :=
  continuousOn_entry_of_fderiv_snd hf (dfdxMatrix f)
    (fun j ↦ ContinuousLinearMap.inl ℝ _ _ (EuclideanSpace.single j 1))
    fun z hz i j ↦ by rw [dfdxMatrix_apply, hf.fderiv_state_eq hz, ContinuousLinearMap.comp_apply]

/-- Joint continuity of `dfdpMatrix f` on `D` for a regular ODE vector field `f`. -/
theorem continuousOn_dfdpMatrix (hf : IsRegularField f D) : ContinuousOn (dfdpMatrix f) D :=
  continuousOn_entry_of_fderiv_snd hf (dfdpMatrix f)
    (fun j ↦ ContinuousLinearMap.inr ℝ _ _ (EuclideanSpace.single j 1))
    fun z hz i j ↦ by rw [dfdpMatrix_apply, hf.fderiv_param_eq hz, ContinuousLinearMap.comp_apply]

/-- Continuity of `amat` on `[0, T]` along a Cauchy solution. -/
theorem continuousOn_amat (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) : ContinuousOn (amat f D x₀ T p₀) (Set.Icc 0 T) :=
  (continuousOn_dfdxMatrix hf).comp
    (continuousOn_id.prodMk ((isCauchySolOn_cauchySol hx₀).continuousOn.prodMk hp₀))
    (fun t ht ↦ (isCauchySolOn_cauchySol hx₀).mem_domain t ht)

/-- Continuity of `dmat` on `[0, T]` along a Cauchy solution. -/
theorem continuousOn_dmat (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) : ContinuousOn (dmat f D x₀ T p₀) (Set.Icc 0 T) :=
  (continuousOn_dfdpMatrix hf).comp
    (continuousOn_id.prodMk ((isCauchySolOn_cauchySol hx₀).continuousOn.prodMk hp₀))
    (fun t ht ↦ (isCauchySolOn_cauchySol hx₀).mem_domain t ht)

/-- Entrywise $C^1$ regularity of `dmat` on `[0, T]`. -/
theorem dmat_contDiffOn_of_contDiffOn (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ∀ i j, ContDiffOn ℝ 1 (fun t ↦ dmat f D x₀ T p₀ t i j) (Set.Icc 0 T) := fun i j ↦
  (hdfdp i j).comp
    (contDiffOn_id.prodMk ((contDiffOn_cauchySol hT hf hp₀.continuousOn hx₀).prodMk hp₀))
    fun t ht ↦ (isCauchySolOn_cauchySol hx₀).mem_domain t ht

private lemma continuous_clm_extendIcc_amat (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    Continuous (TauCeti.extendIcc 0 (max 0 T) (le_max_left 0 T)
      (fun s ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (amat f D x₀ T p₀ s))) :=
  TauCeti.continuous_extendIcc_of_continuousOn (le_max_left 0 T)
    (Matrix.continuous_toEuclideanCLM.comp_continuousOn (by
      rw [max_eq_right hT]; exact continuousOn_amat hf hp₀ hx₀))

/-- At coinciding times, `fundamentalMatrix` equals the identity matrix `1`. -/
@[simp] theorem fundamentalMatrix_self (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (τ : ℝ) :
    fundamentalMatrix f D x₀ T p₀ τ τ = 1 := by
  rw [fundamentalMatrix_def,
    TauCeti.linearPropagator_self (continuous_clm_extendIcc_amat hT hf hp₀ hx₀) τ, map_one]

/-- Cocycle composition law for `fundamentalMatrix`: $Y_u(t) Y_\tau(u) = Y_\tau(t)$. -/
theorem fundamentalMatrix_mul_fundamentalMatrix (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (t u τ : ℝ) :
    fundamentalMatrix f D x₀ T p₀ u t * fundamentalMatrix f D x₀ T p₀ τ u =
      fundamentalMatrix f D x₀ T p₀ τ t := by
  rw [fundamentalMatrix_def, fundamentalMatrix_def, fundamentalMatrix_def, ← map_mul,
    TauCeti.linearPropagator_mul_linearPropagator (continuous_clm_extendIcc_amat hT hf hp₀ hx₀)
      t u τ]

/-- Swapping the time arguments inverts `fundamentalMatrix`. -/
theorem fundamentalMatrix_mul_swap (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (τ t : ℝ) :
    fundamentalMatrix f D x₀ T p₀ τ t * fundamentalMatrix f D x₀ T p₀ t τ = 1 := by
  rw [fundamentalMatrix_mul_fundamentalMatrix hT hf hp₀ hx₀ t τ t,
    fundamentalMatrix_self hT hf hp₀ hx₀ t]

/-- Every value of `fundamentalMatrix` is an invertible matrix. -/
theorem isUnit_fundamentalMatrix (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (τ t : ℝ) :
    IsUnit (fundamentalMatrix f D x₀ T p₀ τ t) :=
  ⟨⟨fundamentalMatrix f D x₀ T p₀ τ t, fundamentalMatrix f D x₀ T p₀ t τ,
    fundamentalMatrix_mul_swap hT hf hp₀ hx₀ τ t,
    fundamentalMatrix_mul_swap hT hf hp₀ hx₀ t τ⟩, rfl⟩

/-- Nonvanishing of the determinant of `fundamentalMatrix`. -/
theorem det_fundamentalMatrix_ne_zero (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (τ t : ℝ) :
    (fundamentalMatrix f D x₀ T p₀ τ t).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_fundamentalMatrix hT hf hp₀ hx₀ τ t

/-- Explicit inverse formula $(Y_\tau(s))^{-1} = Y_s(\tau)$ for `fundamentalMatrix`. -/
theorem fundamentalMatrix_inv_eq (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (τ s : ℝ) :
    (fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ = fundamentalMatrix f D x₀ T p₀ s τ :=
  Matrix.inv_eq_right_inv (fundamentalMatrix_mul_swap hT hf hp₀ hx₀ τ s)

section MatrixDeriv

open scoped Matrix.Norms.Operator

private noncomputable def toEuclideanCLMSymmL (m : ℕ) :
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun T := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm T
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  cont := Matrix.continuous_toEuclideanCLM_symm

private noncomputable def toEuclideanCLML (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) where
  toFun A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  cont := Matrix.continuous_toEuclideanCLM

private lemma continuousOn_clm_amat_Icc (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ContinuousOn (fun s ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (amat f D x₀ T p₀ s))
      (Set.Icc 0 (max 0 T)) := by
  rw [max_eq_right hT]
  exact Matrix.continuous_toEuclideanCLM.comp_continuousOn (continuousOn_amat hf hp₀ hx₀)

/-- Forward differential equation $\frac{d}{dt} Y_\tau(t) = A(t) Y_\tau(t)$ on `[0, T]`. -/
theorem hasDerivAt_fundamentalMatrix (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (τ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun s ↦ fundamentalMatrix f D x₀ T p₀ τ s)
      (amat f D x₀ T p₀ t * fundamentalMatrix f D x₀ T p₀ τ t) t := by
  let M := fun s ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (amat f D x₀ T p₀ s)
  have hd := TauCeti.hasDerivAt_linearPropagator_extendIcc_left (le_max_left 0 T)
    (continuousOn_clm_amat_Icc hT hf hp₀ hx₀) (by rwa [max_eq_right hT]) τ
  refine ((toEuclideanCLMSymmL n).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
      (M t * TauCeti.linearPropagator (TauCeti.extendIcc 0 (max 0 T) (le_max_left 0 T) M) t τ) =
    amat f D x₀ T p₀ t * fundamentalMatrix f D x₀ T p₀ τ t
  rw [map_mul, StarAlgEquiv.symm_apply_apply]; rfl

/-- Backward differential equation
$\frac{d}{ds} (Y_\tau(s))^{-1} = -(Y_\tau(s))^{-1} A(s)$ on `[0, T]`. -/
theorem hasDerivAt_fundamentalMatrix_inv (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (τ : ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    HasDerivAt (fun r ↦ (fundamentalMatrix f D x₀ T p₀ τ r)⁻¹)
      (-((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ * amat f D x₀ T p₀ s)) s := by
  let M := fun r ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (amat f D x₀ T p₀ r)
  have hd := TauCeti.hasDerivAt_linearPropagator_extendIcc_right (le_max_left 0 T)
    (continuousOn_clm_amat_Icc hT hf hp₀ hx₀) τ (by rwa [max_eq_right hT])
  have hcongr : (fun r ↦ (fundamentalMatrix f D x₀ T p₀ τ r)⁻¹) = fun r ↦ toEuclideanCLMSymmL n
      (TauCeti.linearPropagator (TauCeti.extendIcc 0 (max 0 T) (le_max_left 0 T) M) τ r) := by
    ext r i j; rw [fundamentalMatrix_inv_eq hT hf hp₀ hx₀ τ r, fundamentalMatrix_def]; rfl
  rw [hcongr]; refine ((toEuclideanCLMSymmL n).hasFDerivAt.comp_hasDerivAt s hd).congr_deriv ?_
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
      (-(TauCeti.linearPropagator (TauCeti.extendIcc 0 (max 0 T) (le_max_left 0 T) M) τ s *
        M s)) = -((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ * amat f D x₀ T p₀ s)
  rw [map_neg, map_mul, StarAlgEquiv.symm_apply_apply, fundamentalMatrix_inv_eq hT hf hp₀ hx₀ τ s]
  rfl

/-- Backward differential equation for `Matrix.toEuclideanCLM ((fundamentalMatrix ... r)⁻¹)` on
`[0, T]`. -/
theorem hasDerivAt_toEuclideanCLM_fundamentalMatrix_inv (hT : 0 ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (τ : ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    HasDerivAt
      (fun r ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        ((fundamentalMatrix f D x₀ T p₀ τ r)⁻¹))
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (-((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹ * amat f D x₀ T p₀ s))) s :=
  (toEuclideanCLML n).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_fundamentalMatrix_inv hT hf hp₀ hx₀ τ hs)

end MatrixDeriv

/-- Joint continuity of `fundamentalMatrix` in `(τ, t) ∈ ℝ × ℝ`. -/
theorem continuous_fundamentalMatrix (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    Continuous (fun q : ℝ × ℝ ↦ fundamentalMatrix f D x₀ T p₀ q.1 q.2) :=
  Matrix.continuous_toEuclideanCLM_symm.comp
    ((TauCeti.continuous_linearPropagator (continuous_clm_extendIcc_amat hT hf hp₀ hx₀)).comp
      (continuous_snd.prodMk continuous_fst))

/-- Continuity of `t ↦ fundamentalMatrix f D x₀ T p₀ τ t` on `[0, T]`. -/
theorem continuousOn_fundamentalMatrix (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (τ : ℝ) :
    ContinuousOn (fun t ↦ fundamentalMatrix f D x₀ T p₀ τ t) (Set.Icc 0 T) :=
  ((continuous_fundamentalMatrix hT hf hp₀ hx₀).comp
    (continuous_const.prodMk continuous_id)).continuousOn

/-- Continuity of `s ↦ (fundamentalMatrix f D x₀ T p₀ τ s)⁻¹` on any set `S ⊆ ℝ`. -/
theorem continuousOn_fundamentalMatrix_inv {τ : ℝ} (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) {S : Set ℝ} :
    ContinuousOn (fun s ↦ (fundamentalMatrix f D x₀ T p₀ τ s)⁻¹) S :=
  (((continuous_fundamentalMatrix hT hf hp₀ hx₀).comp
    (continuous_id.prodMk continuous_const)).continuousOn).congr
    fun s _ ↦ fundamentalMatrix_inv_eq hT hf hp₀ hx₀ τ s

/-- Strict positivity of `mininorm (fundamentalMatrix f D x₀ T p₀ τ θ)` in `[NeZero n]`. -/
theorem pos_mininorm_fundamentalMatrix [NeZero n] (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (τ θ : ℝ) :
    0 < mininorm (fundamentalMatrix f D x₀ T p₀ τ θ) := by
  rw [mininorm_pos_iff_det_transpose_mul_self_ne_zero, det_transpose_mul_self_sq]
  exact pow_ne_zero 2 (det_fundamentalMatrix_ne_zero hT hf hp₀ hx₀ τ θ)

/-- Lower coercivity bound for `fundamentalMatrix` for every `n : ℕ`. -/
theorem exists_pos_mininorm_fundamentalMatrix (hT : 0 ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (τ θ : ℝ) :
    ∃ ν > 0, ∀ v : EuclideanSpace ℝ (Fin n),
      ν * ‖v‖ ≤ ‖(fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, fun v ↦ by simp [Subsingleton.elim v 0]⟩
  · have : NeZero n := ⟨hn.ne'⟩
    exact ⟨mininorm (fundamentalMatrix f D x₀ T p₀ τ θ),
      pos_mininorm_fundamentalMatrix hT hf hp₀ hx₀ τ θ,
      mininorm_mul_norm_le_norm_toEuclideanLin _⟩

/-- Evaluation of `psiOp` at the zero function. -/
@[simp] theorem psiOp_zero (τ θ : ℝ) : psiOp f D x₀ T p₀ τ θ 0 = 0 := by simp [psiOp_def]

/-- Scalar homogeneity of `psiOp`. -/
theorem psiOp_smul (τ θ c : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin l)) :
    psiOp f D x₀ T p₀ τ θ (c • q) = c • psiOp f D x₀ T p₀ τ θ q := by
  simp only [psiOp_def, Pi.smul_apply, map_smul, intervalIntegral.integral_smul]

/-- Continuity of a finite sum of continuous real-valued functions on `S ⊆ ℝ`. -/
theorem continuousOn_sum_finset {ι : Type*} (s : Finset ι) {S : Set ℝ}
    {g : ι → ℝ → ℝ} (hg : ∀ j ∈ s, ContinuousOn (g j) S) :
    ContinuousOn (fun t ↦ ∑ j ∈ s, g j t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ j ∈ insert a s, g j t) = fun t ↦ g a t + ∑ j ∈ s, g j t := by
      ext t; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Continuity on `S ⊆ ℝ` of the pointwise Euclidean matrix action
`s ↦ (A s).toEuclideanLin (v s)`. -/
theorem continuousOn_matrix_toEuclideanLin_apply {m k : ℕ} {S : Set ℝ}
    {A : ℝ → Matrix (Fin m) (Fin k) ℝ} {v : ℝ → EuclideanSpace ℝ (Fin k)}
    (hA : ContinuousOn A S) (hv : ContinuousOn v S) :
    ContinuousOn (fun s ↦ (A s).toEuclideanLin (v s)) S := by
  have hfun : (fun s ↦ (A s).toEuclideanLin (v s)) =
      fun s ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin k, A s i j * v s j) := by
    ext s i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]; refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp_continuousOn ?_
  rw [continuousOn_pi]; intro i
  exact continuousOn_sum_finset Finset.univ fun j _ ↦
    (continuousOn_pi.mp (continuousOn_pi.mp hA i) j).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j).comp_continuousOn hv)

/-- Continuity on `[τ, θ]` of the integrand of `psiOp f D x₀ T p₀ τ θ q`. -/
theorem continuousOn_psiOp_integrand {τ θ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin l)}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hq : ContinuousOn q (Set.Icc τ θ)) :
    ContinuousOn (fun s ↦ ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin
      ((dmat f D x₀ T p₀ s).toEuclideanLin (q s))) (Set.Icc τ θ) :=
  continuousOn_matrix_toEuclideanLin_apply
    (continuousOn_fundamentalMatrix_inv (hτ.trans (hτθ.trans hθ)) hf hp₀ hx₀)
    (continuousOn_matrix_toEuclideanLin_apply
      ((continuousOn_dmat hf hp₀ hx₀).mono (Set.Icc_subset_Icc hτ hθ)) hq)

/-- Additivity of `psiOp` on continuous functions on `[τ, θ]`. -/
theorem psiOp_add {τ θ : ℝ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin l)}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hq₁ : ContinuousOn q₁ (Set.Icc τ θ)) (hq₂ : ContinuousOn q₂ (Set.Icc τ θ)) :
    psiOp f D x₀ T p₀ τ θ (q₁ + q₂) =
      psiOp f D x₀ T p₀ τ θ q₁ + psiOp f D x₀ T p₀ τ θ q₂ := by
  rw [psiOp_def, psiOp_def, psiOp_def, ← intervalIntegral.integral_add
    ((continuousOn_psiOp_integrand hτ hτθ hθ hf hp₀ hx₀ hq₁).intervalIntegrable_of_Icc hτθ)
    ((continuousOn_psiOp_integrand hτ hτθ hθ hf hp₀ hx₀ hq₂).intervalIntegrable_of_Icc hτθ)]
  exact intervalIntegral.integral_congr fun s _ ↦ by simp only [Pi.add_apply, map_add]

/-- Subtraction linearity of `psiOp` on continuous functions on `[τ, θ]`. -/
theorem psiOp_sub {τ θ : ℝ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin l)}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hq₁ : ContinuousOn q₁ (Set.Icc τ θ)) (hq₂ : ContinuousOn q₂ (Set.Icc τ θ)) :
    psiOp f D x₀ T p₀ τ θ (q₁ - q₂) =
      psiOp f D x₀ T p₀ τ θ q₁ - psiOp f D x₀ T p₀ τ θ q₂ := by
  rw [psiOp_def, psiOp_def, psiOp_def, ← intervalIntegral.integral_sub
    ((continuousOn_psiOp_integrand hτ hτθ hθ hf hp₀ hx₀ hq₁).intervalIntegrable_of_Icc hτθ)
    ((continuousOn_psiOp_integrand hτ hτθ hθ hf hp₀ hx₀ hq₂).intervalIntegrable_of_Icc hτθ)]
  exact intervalIntegral.integral_congr fun s _ ↦ by simp only [Pi.sub_apply, map_sub]

end FundamentalMatrixAPI

end Papers.arxiv_2512_22053
