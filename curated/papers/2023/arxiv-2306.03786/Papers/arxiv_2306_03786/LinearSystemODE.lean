module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuheng Liu, Xiyue Huang, Pavlos
   Protopapas, "Residual-based error bound for physics-informed neural networks",
   arXiv:2306.03786 (v1), https://arxiv.org/abs/2306.03786v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Papers.arxiv_2306_03786.Operators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Jordan Canonical Form Error Bounds for Constant-Coefficient Linear ODE Systems

This module formalizes Section 5.1.3 (`section:system-of-linear-odes-with-constant-coefficients`)
and Algorithm 3 (`alg:system-bound`) of Shuheng Liu, Xiyue Huang, and Pavlos Protopapas,
*Residual-Based Error Bound for Physics-Informed Neural Networks* (`arXiv:2306.03786v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_03786.system_errFun_hasDerivWithinAt`,
  `Papers.arxiv_2306_03786.system_errFun_hasDerivAt`,
  `Papers.arxiv_2306_03786.system_errFun_ode`,
  `Papers.arxiv_2306_03786.system_errFun_eq_physicsResidual`: linear constant-coefficient
  error-residual ODE $\boldsymbol{\eta}' + A \boldsymbol{\eta} = \mathbf{r}$ with
  $\boldsymbol{\eta}(0) = 0$ and identification with `NeuralNetwork.physicsResidual`.
* `Papers.arxiv_2306_03786.iterRealIntOp`, `Papers.arxiv_2306_03786.iterIntOp`,
  `Papers.arxiv_2306_03786.norm_iterIntOp_le_iterRealIntOp`: iterated integrating-factor
  operators $\mathcal{I}_\mu^k$ and $\mathcal{I}_\lambda^k$ and the operator norm inequality
  $|\mathcal{I}_\lambda^k \psi(t)| \le \mathcal{I}_{\mathrm{Re}(\lambda)}^k |\psi|(t)$.
* `Papers.arxiv_2306_03786.jordanBlockIntOp`, `Papers.arxiv_2306_03786.jordanSystemIntOp`:
  upper-triangular block operator $\mathbf{I}_k$ and block-diagonal operator matrix
  $\pmb{\mathcal{I}} = \mathrm{diag}(\mathbf{I}_1, \dots, \mathbf{I}_K)$ associated with a
  Jordan canonical form.
* `Papers.arxiv_2306_03786.jordanBlock_solution_eq`,
  `Papers.arxiv_2306_03786.jordanBlock_solution_norm_le`,
  `Papers.arxiv_2306_03786.jordanSystem_solution_norm_le`: exact backward-induction solution
  formula and componentwise upper bound for Jordan-canonical linear ODE systems.
* `Papers.arxiv_2306_03786.absMatrix`, `Papers.arxiv_2306_03786.systemComponentBound`,
  `Papers.arxiv_2306_03786.inducedMatrixOpNorm`,
  `Papers.arxiv_2306_03786.systemGeneralNormBound`,
  `Papers.arxiv_2306_03786.systemNormBound`, `Papers.arxiv_2306_03786.systemL2NormBound`,
  `Papers.arxiv_2306_03786.piLp_norm_ofReal`,
  `Papers.arxiv_2306_03786.system_componentwise_bound`,
  `Papers.arxiv_2306_03786.system_norm_bound`,
  `Papers.arxiv_2306_03786.system_norm_bound_real`,
  `Papers.arxiv_2306_03786.system_lp_norm_bound`,
  `Papers.arxiv_2306_03786.system_lp_norm_bound_real`,
  `Papers.arxiv_2306_03786.system_l2_norm_bound`,
  `Papers.arxiv_2306_03786.system_l2_norm_bound_real`,
  `Papers.arxiv_2306_03786.system_l2_norm_bound_unitary`,
  `Papers.arxiv_2306_03786.exists_jordan_system_bounds`,
  `Papers.arxiv_2306_03786.exists_jordan_system_bounds_real`: elementwise bound
  $\pmb{\mathcal{B}}(t) = P^{|\cdot|} \pmb{\mathcal{I}}[(P^{-1})^{|\cdot|}\mathbf{r}^{|\cdot|}](t)$,
  arbitrary coordinate-dominating monotone vector-norm bounds (`system_norm_bound`,
  `system_norm_bound_real`), complex and real $\ell^p$/`EuclideanSpace` norm bounds
  $\mathcal{B}(t) = \mathrm{cond}_2(P) \|\pmb{\mathcal{I}}[\|\mathbf{r}\|\mathbf{1}](t)\|$,
  unitary condition-number specialization $\kappa_2(P) = 1$, and unconditional existence via
  Jordan canonical decomposition over $\mathbb{C}$.

## Source correspondence

* `ms.tex` Section 5.1.3 (`eq:linear-system-master`, `eq:jordan-definition`, `eq:operator-block`):
  system error equation, Jordan canonical form $J = P^{-1} A P$, and operator matrix
  $\pmb{\mathcal{I}}$.
* `ms.tex` Section 5.1.3 (`eq:system-component-bound`, `eq:system-norm-bound`) and Algorithm 3
  (`alg:system-bound`): elementwise and norm error bounds for linear ODE systems.

## Formalization Notes

* `ms.tex:371` (`eq:system-norm-bound`) and `supplement.tex:306` state the scalar norm bound
  $\|\boldsymbol{\eta}(t)\| \le
  \mathrm{cond}(P)\,\|\pmb{\mathcal{I}}[\|\mathbf{r}\|\mathbf{1}](t)\|$
  for an unspecified vector norm and its induced matrix norm. The proof in `supplement.tex:306`
  deduces $\|\boldsymbol{\delta}\| \le \|\pmb{\mathcal{I}}[\|\mathbf{q}\|\mathbf{1}]\|$ from
  the componentwise bound
  $\boldsymbol{\delta}^{|\cdot|} \preceq \pmb{\mathcal{I}}\mathbf{q}^{|\cdot|}$,
  which implicitly requires both coordinate domination ($\|x_i\| \le \|x\|$) and coordinatewise
  monotonicity ($(\forall i,\, \|x_i\| \le \|y_i\|) \implies \|x\| \le \|y\|$). `system_norm_bound`
  and `system_norm_bound_real` formalize the general bound for all such norms (with
  `system_lp_norm_bound` and `system_lp_norm_bound_real` as $\ell^p$ corollaries for
  $1 \le p \le \infty$), while `ErrataSystemNorm.lean` demonstrates that dropping either
  property invalidates the literal inequality even when $P = I$ ($\mathrm{cond}(P) = 1$).
-/

public section

namespace Papers.arxiv_2306_03786

open MeasureTheory Set Filter
open scoped ENNReal Matrix Matrix.Norms.L2Operator Topology

/-! ### Private Calculus and Linear-Algebra Helpers -/

private lemma continuousOn_finset_sum_sys {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} {D : Set ℝ}
    (hf : ∀ j ∈ s, ContinuousOn (f j) D) :
    ContinuousOn (fun t ↦ ∑ j ∈ s, f j t) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ j ∈ insert a s, f j t) = fun t ↦ f a t + ∑ j ∈ s, f j t := by
      ext t
      simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegrable_cexp_mul_sys {lam : ℂ} {psi : ℝ → ℂ} {T : ℝ}
    (hpsi : ContinuousOn psi (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * psi tau) volume 0 t := by
  have hexp : ContinuousOn (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ))) (Icc 0 T) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  exact ((hexp.mul hpsi).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

private lemma intOp_finset_sum {ι : Type*} (s : Finset ι) (lam : ℂ) (f : ι → ℝ → ℂ)
    {T : ℝ} (hf : ∀ j ∈ s, ContinuousOn (f j) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    intOp lam (fun tau ↦ ∑ j ∈ s, f j tau) t = ∑ j ∈ s, intOp lam (f j) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : ContinuousOn (f a) (Icc 0 T) := hf a (Finset.mem_insert_self a s)
    have hfs : ContinuousOn (fun tau ↦ ∑ j ∈ s, f j tau) (Icc 0 T) :=
      continuousOn_finset_sum_sys s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_fn : (fun tau ↦ ∑ j ∈ insert a s, f j tau) = f a + fun tau ↦ ∑ j ∈ s, f j tau := by
      ext tau
      simp [Finset.sum_insert ha]
    rw [hsum_fn, intOp_add lam (intervalIntegrable_cexp_mul_sys hfa ht)
      (intervalIntegrable_cexp_mul_sys hfs ht), Finset.sum_insert ha,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma intOp_congr_Icc {lam : ℂ} {f g : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hfg : ∀ s ∈ Icc 0 t, f s = g s) :
    intOp lam f t = intOp lam g t := by
  simp only [intOp_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [hfg s hs]

private lemma piLp_norm_toLp_le_of_forall_norm_le {n : ℕ} (lp : ℝ≥0∞) [Fact (1 ≤ lp)]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : Fin n → E} {y : Fin n → F} (hxy : ∀ i : Fin n, ‖x i‖ ≤ ‖y i‖) :
    ‖WithLp.toLp lp x‖ ≤ ‖WithLp.toLp lp y‖ := by
  rcases lp.dichotomy with rfl | hp1
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    refine ciSup_mono (Finite.bddAbove_range _) fun i ↦ ?_
    simpa using hxy i
  · have hp_pos : 0 < lp.toReal := zero_lt_one.trans_le hp1
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    exact Real.rpow_le_rpow (norm_nonneg _) (by simpa using hxy i) hp_pos.le

/-! ### 1. Constant-Coefficient Linear System Error Equation -/

/-- Right-hand differential equation for the system error $\boldsymbol{\eta} = \mathbf{u} -
\mathbf{v}$ when $\mathbf{v}' + A \mathbf{v} = \mathbf{f}$ and
$\mathbf{u}' + A \mathbf{u} = \mathbf{f} + \mathbf{r}$ (`eq:linear-system-master`). -/
theorem system_errFun_hasDerivWithinAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {u v f r : ℝ → Fin n → ℝ} {u' v' : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t)
    (hv_eq : v' + A *ᵥ v t = f t) (hu_eq : u' + A *ᵥ u t = f t + r t) :
    HasDerivWithinAt (errFun u v) (-(A *ᵥ errFun u v t) + r t) s t := by
  have hdiff : u' - v' = -(A *ᵥ (u t - v t)) + r t := by
    have hsub : (u' + A *ᵥ u t) - (v' + A *ᵥ v t) = (f t + r t) - f t := by
      rw [hu_eq, hv_eq]
    rw [Matrix.mulVec_sub]
    ext i
    have hi := congrFun hsub i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢
    linarith
  rw [errFun_def]
  exact hdiff ▸ hu.sub hv

/-- Two-sided differential equation for the system error $\boldsymbol{\eta} = \mathbf{u} -
\mathbf{v}$ (`eq:linear-system-master`). -/
theorem system_errFun_hasDerivAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {u v f r : ℝ → Fin n → ℝ} {u' v' : Fin n → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t)
    (hv_eq : v' + A *ᵥ v t = f t) (hu_eq : u' + A *ᵥ u t = f t + r t) :
    HasDerivAt (errFun u v) (-(A *ᵥ errFun u v t) + r t) t := by
  rw [← hasDerivWithinAt_univ]
  exact system_errFun_hasDerivWithinAt A hu.hasDerivWithinAt hv.hasDerivWithinAt hv_eq hu_eq

/-- Homogeneous initial condition $\boldsymbol{\eta}(0) = 0$ and forward error-residual ODE
$\boldsymbol{\eta}'(t) = -A\boldsymbol{\eta}(t) + \mathbf{r}(t)$ on $[0, T)$ from matching
initial values $\mathbf{u}(0) = \mathbf{v}(0)$ (`eq:linear-system-master`). -/
theorem system_errFun_ode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {u v f r : ℝ → Fin n → ℝ} {T : ℝ}
    (h0 : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t)
    (hu_ode : ∀ t ∈ Ico 0 T, ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t) :
    errFun u v 0 = 0 ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt (errFun u v) (-(A *ᵥ errFun u v t) + r t) (Ici t) t := by
  refine ⟨by simp [h0], fun t ht ↦ ?_⟩
  obtain ⟨v', hv, hv_eq⟩ := hv_ode t ht
  obtain ⟨u', hu, hu_eq⟩ := hu_ode t ht
  exact system_errFun_hasDerivWithinAt A hu hv hv_eq hu_eq

/-- Linear constant-coefficient ODE system error-residual identity expressed via
`NeuralNetwork.physicsResidual` (`eq:linear-system-master`): if
$\mathbf{v}' + A\mathbf{v} = \mathbf{f}$ at $t$ and both $\mathbf{u}, \mathbf{v}$ are
differentiable at $t$, then
$\boldsymbol{\eta}'(t) + A\boldsymbol{\eta}(t) = \mathcal{R}_{\mathrm{PINN}}(\mathbf{u})(t)$. -/
theorem system_errFun_eq_physicsResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {u v f : ℝ → Fin n → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t)
    (hv_eq : deriv v t + A *ᵥ v t = f t) :
    (fun w s ↦ deriv w s + A *ᵥ w s) (errFun u v) t =
      NeuralNetwork.physicsResidual (fun w s ↦ deriv w s + A *ᵥ w s) f u t := by
  dsimp only
  rw [errFun_def, deriv_sub hu hv, Pi.sub_apply, Matrix.mulVec_sub,
    NeuralNetwork.physicsResidual_apply, ← hv_eq]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-! ### 2. Iterated Operators and Jordan Block Operator Matrix -/

/-- $k$-fold composition $\mathcal{I}_\mu^k \psi$ of the real integrating-factor operator
`realIntOp mu`, with $\mathcal{I}_\mu^0 \psi = \psi$ and
$\mathcal{I}_\mu^{k+1} \psi = \mathcal{I}_\mu(\mathcal{I}_\mu^k \psi)$. -/
@[nolint defsWithUnderscore]
noncomputable def iterRealIntOp : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, psi => psi
  | k + 1, mu, psi => realIntOp mu (iterRealIntOp k mu psi)

/-- Base-case defining formula for `iterRealIntOp`. -/
theorem iterRealIntOp_zero_def (mu : ℝ) (psi : ℝ → ℝ) :
    iterRealIntOp 0 mu psi = psi := by rfl

/-- Inductive-step defining formula for `iterRealIntOp`. -/
theorem iterRealIntOp_succ_def (k : ℕ) (mu : ℝ) (psi : ℝ → ℝ) :
    iterRealIntOp (k + 1) mu psi = realIntOp mu (iterRealIntOp k mu psi) := by rfl

/-- Pointwise evaluation of `iterRealIntOp 0`. -/
@[simp, grind =]
theorem iterRealIntOp_zero_apply (mu : ℝ) (psi : ℝ → ℝ) (t : ℝ) :
    iterRealIntOp 0 mu psi t = psi t := by rfl

/-- Pointwise evaluation of `iterRealIntOp (k + 1)`. -/
@[simp, grind =]
theorem iterRealIntOp_succ_apply (k : ℕ) (mu : ℝ) (psi : ℝ → ℝ) (t : ℝ) :
    iterRealIntOp (k + 1) mu psi t = realIntOp mu (iterRealIntOp k mu psi) t := by rfl

/-- Continuity of `iterRealIntOp k mu psi` on $[0, T]$ for `ContinuousOn psi (Icc 0 T)`. -/
theorem continuousOn_iterRealIntOp (k : ℕ) (mu : ℝ) {psi : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hpsi : ContinuousOn psi (Icc 0 T)) :
    ContinuousOn (iterRealIntOp k mu psi) (Icc 0 T) := by
  induction k with
  | zero => exact hpsi
  | succ k ih => exact continuousOn_realIntOp mu hT ih

/-- Nonnegativity of `iterRealIntOp k mu psi t` for $t \ge 0$ when $\psi \ge 0$ on $[0, t]$. -/
theorem iterRealIntOp_nonneg (k : ℕ) (mu : ℝ) {psi : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hpsi : ∀ s ∈ Icc 0 t, 0 ≤ psi s) :
    0 ≤ iterRealIntOp k mu psi t := by
  induction k generalizing t with
  | zero => exact hpsi t ⟨ht, le_rfl⟩
  | succ k ih =>
    refine realIntOp_nonneg mu ht fun s hs ↦ ?_
    exact ih hs.1 fun tau htau ↦ hpsi tau ⟨htau.1, htau.2.trans hs.2⟩

/-- Monotonicity of `iterRealIntOp k mu` on $[0, T]$ for continuous functions. -/
theorem iterRealIntOp_mono_of_continuousOn (k : ℕ) (mu : ℝ) {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hle : ∀ s ∈ Icc 0 T, f s ≤ g s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    iterRealIntOp k mu f t ≤ iterRealIntOp k mu g t := by
  induction k generalizing t with
  | zero => exact hle t ht
  | succ k ih =>
    exact realIntOp_mono_of_continuousOn mu (continuousOn_iterRealIntOp k mu hT hf)
      (continuousOn_iterRealIntOp k mu hT hg) (fun s hs ↦ ih hs) ht

/-- Scalar homogeneity of `iterRealIntOp k mu`. -/
theorem iterRealIntOp_const_mul (k : ℕ) (mu c : ℝ) (psi : ℝ → ℝ) (t : ℝ) :
    iterRealIntOp k mu (fun s ↦ c * psi s) t = c * iterRealIntOp k mu psi t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have hfun : iterRealIntOp k mu (fun s ↦ c * psi s) = fun s ↦ c * iterRealIntOp k mu psi s :=
      funext fun s ↦ ih s
    rw [iterRealIntOp_succ_apply, hfun, realIntOp_const_mul, iterRealIntOp_succ_apply]

/-- $k$-fold composition $\mathcal{I}_\lambda^k \psi$ of the complex integrating-factor operator
`intOp lam`, with $\mathcal{I}_\lambda^0 \psi = \psi$ and
$\mathcal{I}_\lambda^{k+1} \psi = \mathcal{I}_\lambda(\mathcal{I}_\lambda^k \psi)$. -/
@[nolint defsWithUnderscore]
noncomputable def iterIntOp : ℕ → ℂ → (ℝ → ℂ) → ℝ → ℂ
  | 0, _, psi => psi
  | k + 1, lam, psi => intOp lam (iterIntOp k lam psi)

/-- Base-case defining formula for `iterIntOp`. -/
theorem iterIntOp_zero_def (lam : ℂ) (psi : ℝ → ℂ) :
    iterIntOp 0 lam psi = psi := by rfl

/-- Inductive-step defining formula for `iterIntOp`. -/
theorem iterIntOp_succ_def (k : ℕ) (lam : ℂ) (psi : ℝ → ℂ) :
    iterIntOp (k + 1) lam psi = intOp lam (iterIntOp k lam psi) := by rfl

/-- Pointwise evaluation of `iterIntOp 0`. -/
@[simp, grind =]
theorem iterIntOp_zero_apply (lam : ℂ) (psi : ℝ → ℂ) (t : ℝ) :
    iterIntOp 0 lam psi t = psi t := by rfl

/-- Pointwise evaluation of `iterIntOp (k + 1)`. -/
@[simp, grind =]
theorem iterIntOp_succ_apply (k : ℕ) (lam : ℂ) (psi : ℝ → ℂ) (t : ℝ) :
    iterIntOp (k + 1) lam psi t = intOp lam (iterIntOp k lam psi) t := by rfl

/-- Continuity of `iterIntOp k lam psi` on $[0, T]$ for `ContinuousOn psi (Icc 0 T)`. -/
theorem continuousOn_iterIntOp (k : ℕ) (lam : ℂ) {psi : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hpsi : ContinuousOn psi (Icc 0 T)) :
    ContinuousOn (iterIntOp k lam psi) (Icc 0 T) := by
  induction k with
  | zero => exact hpsi
  | succ k ih => exact continuousOn_intOp lam hT ih

/-- Iterated operator norm inequality
$|\mathcal{I}_\lambda^k \psi(t)| \le \mathcal{I}_{\mathrm{Re}(\lambda)}^k |\psi|(t)$
for continuous $\psi$ on $[0, T]$. -/
theorem norm_iterIntOp_le_iterRealIntOp (k : ℕ) (lam : ℂ) {psi : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hpsi : ContinuousOn psi (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖iterIntOp k lam psi t‖ ≤ iterRealIntOp k lam.re (fun s ↦ ‖psi s‖) t := by
  induction k generalizing t with
  | zero => exact le_rfl
  | succ k ih =>
    have h1 := norm_intOp_le_realIntOp lam (iterIntOp k lam psi) ht.1
    have hcont1 : ContinuousOn (fun s ↦ ‖iterIntOp k lam psi s‖) (Icc 0 T) :=
      (continuousOn_iterIntOp k lam hT hpsi).norm
    have hcont2 : ContinuousOn (iterRealIntOp k lam.re (fun s ↦ ‖psi s‖)) (Icc 0 T) :=
      continuousOn_iterRealIntOp k lam.re hT hpsi.norm
    have h2 := realIntOp_mono_of_continuousOn lam.re hcont1 hcont2 (fun s hs ↦ ih hs) ht
    exact h1.trans h2

/-- Single $m \times m$ upper-triangular Jordan operator block $\mathbf{I}_k$ (`eq:operator-block`)
with $(i, j)$ entry $\mathcal{I}_{-\mathrm{Re}(\lambda)}^{j - i + 1}$ for $i \le j$ and $0$
otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def jordanBlockIntOp (m : ℕ) (lam : ℂ) (psi : Fin m → ℝ → ℝ)
    (i : Fin m) (t : ℝ) : ℝ :=
  ∑ j : Fin m,
    if (i : ℕ) ≤ (j : ℕ) then
      iterRealIntOp ((j : ℕ) - (i : ℕ) + 1) (-lam.re) (psi j) t
    else 0

/-- Defining formula for `jordanBlockIntOp`. -/
theorem jordanBlockIntOp_def (m : ℕ) (lam : ℂ) (psi : Fin m → ℝ → ℝ) :
    jordanBlockIntOp m lam psi = fun (i : Fin m) (t : ℝ) ↦
      ∑ j : Fin m,
        if (i : ℕ) ≤ (j : ℕ) then
          iterRealIntOp ((j : ℕ) - (i : ℕ) + 1) (-lam.re) (psi j) t
        else 0 := by rfl

/-- Pointwise evaluation of `jordanBlockIntOp`. -/
@[simp, grind =]
theorem jordanBlockIntOp_apply (m : ℕ) (lam : ℂ) (psi : Fin m → ℝ → ℝ)
    (i : Fin m) (t : ℝ) :
    jordanBlockIntOp m lam psi i t =
      ∑ j : Fin m,
        if (i : ℕ) ≤ (j : ℕ) then
          iterRealIntOp ((j : ℕ) - (i : ℕ) + 1) (-lam.re) (psi j) t
        else 0 := by rfl

/-- Nonnegativity of `jordanBlockIntOp` on nonnegative inputs on $[0, t]$. -/
theorem jordanBlockIntOp_nonneg (m : ℕ) (lam : ℂ) {psi : Fin m → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hpsi : ∀ j : Fin m, ∀ s ∈ Icc 0 t, 0 ≤ psi j s) (i : Fin m) :
    0 ≤ jordanBlockIntOp m lam psi i t := by
  rw [jordanBlockIntOp_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact iterRealIntOp_nonneg _ (-lam.re) ht (hpsi j)
  · exact le_rfl

/-- Componentwise monotonicity of `jordanBlockIntOp` for continuous inputs on $[0, T]$. -/
theorem jordanBlockIntOp_mono_of_continuousOn (m : ℕ) (lam : ℂ) {psi₁ psi₂ : Fin m → ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (h1 : ∀ j : Fin m, ContinuousOn (psi₁ j) (Icc 0 T))
    (h2 : ∀ j : Fin m, ContinuousOn (psi₂ j) (Icc 0 T))
    (hle : ∀ j : Fin m, ∀ s ∈ Icc 0 T, psi₁ j s ≤ psi₂ j s)
    (i : Fin m) {t : ℝ} (ht : t ∈ Icc 0 T) :
    jordanBlockIntOp m lam psi₁ i t ≤ jordanBlockIntOp m lam psi₂ i t := by
  rw [jordanBlockIntOp_apply, jordanBlockIntOp_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · exact iterRealIntOp_mono_of_continuousOn _ (-lam.re) hT (h1 j) (h2 j) (hle j) ht
  · exact le_rfl

/-- Scalar homogeneity of `jordanBlockIntOp`. -/
theorem jordanBlockIntOp_const_mul (m : ℕ) (lam : ℂ) (c : ℝ) (psi : Fin m → ℝ → ℝ)
    (i : Fin m) (t : ℝ) :
    jordanBlockIntOp m lam (fun j s ↦ c * psi j s) i t =
      c * jordanBlockIntOp m lam psi i t := by
  rw [jordanBlockIntOp_apply, jordanBlockIntOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · exact iterRealIntOp_const_mul _ (-lam.re) c (psi j) t
  · simp

/-- Block-diagonal operator matrix $\pmb{\mathcal{I}} = \mathrm{diag}(\mathbf{I}_1, \dots,
\mathbf{I}_K)$ (`eq:operator-block`) aligned with `Matrix.jordanNormalMatrix r μ hsum` via
`finSigmaFinEquiv.trans (finCongr hsum)`. -/
@[nolint defsWithUnderscore]
noncomputable def jordanSystemIntOp {n p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ k, r k = n) (psi : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  let idx := e.symm i
  jordanBlockIntOp (r idx.1) (μ idx.1) (fun j₀ s ↦ psi (e ⟨idx.1, j₀⟩) s) idx.2 t

/-- Defining formula for `jordanSystemIntOp`. -/
theorem jordanSystemIntOp_def {n p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ k, r k = n) (psi : Fin n → ℝ → ℝ) :
    jordanSystemIntOp r μ hsum psi = fun (i : Fin n) (t : ℝ) ↦
      let e := finSigmaFinEquiv.trans (finCongr hsum)
      let idx := e.symm i
      jordanBlockIntOp (r idx.1) (μ idx.1) (fun j₀ s ↦ psi (e ⟨idx.1, j₀⟩) s) idx.2 t := by rfl

/-- Pointwise evaluation of `jordanSystemIntOp`. -/
@[simp, grind =]
theorem jordanSystemIntOp_apply {n p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ k, r k = n) (psi : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) :
    jordanSystemIntOp r μ hsum psi i t =
      let e := finSigmaFinEquiv.trans (finCongr hsum)
      let idx := e.symm i
      jordanBlockIntOp (r idx.1) (μ idx.1) (fun j₀ s ↦ psi (e ⟨idx.1, j₀⟩) s) idx.2 t := by rfl

/-- Block-coordinate evaluation of `jordanSystemIntOp` at
`Fin.cast hsum (finSigmaFinEquiv ⟨k, i₀⟩)`. -/
theorem jordanSystemIntOp_apply_block {n p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ k, r k = n) (psi : Fin n → ℝ → ℝ) (k : Fin p) (i₀ : Fin (r k)) (t : ℝ) :
    jordanSystemIntOp r μ hsum psi (Fin.cast hsum (finSigmaFinEquiv ⟨k, i₀⟩)) t =
      jordanBlockIntOp (r k) (μ k)
        (fun j₀ s ↦ psi (Fin.cast hsum (finSigmaFinEquiv ⟨k, j₀⟩)) s) i₀ t := by
  rw [jordanSystemIntOp_apply]
  dsimp only
  have hidx : (finSigmaFinEquiv.trans (finCongr hsum)).symm
      (Fin.cast hsum (finSigmaFinEquiv ⟨k, i₀⟩)) = ⟨k, i₀⟩ :=
    (finSigmaFinEquiv.trans (finCongr hsum)).symm_apply_apply ⟨k, i₀⟩
  rw [hidx]
  rfl

/-- Nonnegativity of `jordanSystemIntOp` on nonnegative inputs on $[0, t]$. -/
theorem jordanSystemIntOp_nonneg {n p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ k, r k = n) {psi : Fin n → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hpsi : ∀ b : Fin n, ∀ s ∈ Icc 0 t, 0 ≤ psi b s) (i : Fin n) :
    0 ≤ jordanSystemIntOp r μ hsum psi i t := by
  rw [jordanSystemIntOp_apply]
  exact jordanBlockIntOp_nonneg _ _ ht (fun j₀ s hs ↦ hpsi _ s hs) _

/-- Monotonicity of `jordanSystemIntOp` for continuous inputs on $[0, T]$. -/
theorem jordanSystemIntOp_mono_of_continuousOn {n p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ k, r k = n) {psi₁ psi₂ : Fin n → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (h1 : ∀ b : Fin n, ContinuousOn (psi₁ b) (Icc 0 T))
    (h2 : ∀ b : Fin n, ContinuousOn (psi₂ b) (Icc 0 T))
    (hle : ∀ b : Fin n, ∀ s ∈ Icc 0 T, psi₁ b s ≤ psi₂ b s)
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    jordanSystemIntOp r μ hsum psi₁ i t ≤ jordanSystemIntOp r μ hsum psi₂ i t := by
  rw [jordanSystemIntOp_apply, jordanSystemIntOp_apply]
  exact jordanBlockIntOp_mono_of_continuousOn _ _ hT
    (fun j₀ ↦ h1 _) (fun j₀ ↦ h2 _) (fun j₀ s hs ↦ hle _ s hs) _ ht

/-- Scalar homogeneity of `jordanSystemIntOp`. -/
theorem jordanSystemIntOp_const_mul {n p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ k, r k = n) (c : ℝ) (psi : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) :
    jordanSystemIntOp r μ hsum (fun b s ↦ c * psi b s) i t =
      c * jordanSystemIntOp r μ hsum psi i t := by
  rw [jordanSystemIntOp_apply, jordanSystemIntOp_apply]
  exact jordanBlockIntOp_const_mul _ _ c _ _ t

/-! ### 3. Jordan-Chain Backward Induction Exact Formula and Bounds -/

/-- Exact backward-induction solution formula for a single $m \times m$ upper Jordan block
$\mathbf{z}' + J_m(\lambda)\mathbf{z} = \boldsymbol{\rho}$ with $\mathbf{z}(0) = 0$:
$z_i(t) = \sum_{j = i}^{m - 1} (-1)^{j - i} \mathcal{I}_{-\lambda}^{j - i + 1}(\rho_j)(t)$. -/
theorem jordanBlock_solution_eq {m : ℕ} (lam : ℂ) {z rho : Fin m → ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T)
    (hz_cont : ∀ i : Fin m, ContinuousOn (z i) (Icc 0 T))
    (hrho_cont : ∀ i : Fin m, ContinuousOn (rho i) (Icc 0 T))
    (hz0 : ∀ i : Fin m, z i 0 = 0)
    (hode : ∀ i : Fin m, ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (z i)
        (-(lam * z i t + if h : (i : ℕ) + 1 < m then z ⟨(i : ℕ) + 1, h⟩ t else 0) + rho i t)
        (Ici t) t) :
    ∀ (i : Fin m) {t : ℝ}, t ∈ Icc 0 T →
      z i t = ∑ j : Fin m,
        if (i : ℕ) ≤ (j : ℕ) then
          ((-1 : ℂ) ^ ((j : ℕ) - (i : ℕ))) *
            iterIntOp ((j : ℕ) - (i : ℕ) + 1) (-lam) (rho j) t
        else 0 := by
  have hind : ∀ (d : ℕ) (i : Fin m), m - 1 - (i : ℕ) = d → ∀ {t : ℝ}, t ∈ Icc 0 T →
      z i t = ∑ j : Fin m,
        if (i : ℕ) ≤ (j : ℕ) then
          ((-1 : ℂ) ^ ((j : ℕ) - (i : ℕ))) *
            iterIntOp ((j : ℕ) - (i : ℕ) + 1) (-lam) (rho j) t
        else 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hd t ht
      by_cases hlt : (i : ℕ) + 1 < m
      · let i₁ : Fin m := ⟨(i : ℕ) + 1, hlt⟩
        have hd₁ : m - 1 - (i₁ : ℕ) < d := by
          dsimp only [i₁]
          omega
        have hode_i : ∀ s ∈ Ico 0 T,
            HasDerivWithinAt (z i) ((-lam) * z i s + (rho i s - z i₁ s)) (Ici s) s := by
          intro s hs
          have hraw := hode i s hs
          simp only [hlt, ↓reduceDIte] at hraw
          convert hraw using 1
          ring
        have hzi : z i t = intOp (-lam) (rho i - z i₁) t :=
          eq_intOp_of_hasDerivWithinAt hT (hz_cont i) ((hrho_cont i).sub (hz_cont i₁))
            (hz0 i) hode_i t ht
        rw [hzi, intOp_sub (-lam)
          (intervalIntegrable_cexp_mul_sys (hrho_cont i) ht)
          (intervalIntegrable_cexp_mul_sys (hz_cont i₁) ht)]
        let term : Fin m → ℝ → ℂ := fun j s ↦
          if (i : ℕ) + 1 ≤ (j : ℕ) then
            ((-1 : ℂ) ^ ((j : ℕ) - ((i : ℕ) + 1))) *
              iterIntOp ((j : ℕ) - ((i : ℕ) + 1) + 1) (-lam) (rho j) s
          else 0
        have hterm_cont : ∀ j ∈ (Finset.univ : Finset (Fin m)),
            ContinuousOn (term j) (Icc 0 T) := by
          intro j _
          by_cases hij₁ : (i : ℕ) + 1 ≤ (j : ℕ)
          · have hfun : term j = fun s ↦ ((-1 : ℂ) ^ ((j : ℕ) - ((i : ℕ) + 1))) *
                iterIntOp ((j : ℕ) - ((i : ℕ) + 1) + 1) (-lam) (rho j) s := by
              ext s
              simp only [term, hij₁, ↓reduceIte]
            rw [hfun]
            exact continuousOn_const.mul (continuousOn_iterIntOp _ (-lam) hT (hrho_cont j))
          · have hfun : term j = fun _ ↦ (0 : ℂ) := by
              ext s
              simp only [term, hij₁, ↓reduceIte]
            rw [hfun]
            exact continuousOn_const
        have hzi₁_congr : intOp (-lam) (z i₁) t =
            intOp (-lam) (fun s ↦ ∑ j : Fin m, term j s) t := by
          refine intOp_congr_Icc ht.1 fun s hs ↦ ?_
          exact ih (m - 1 - (i₁ : ℕ)) hd₁ i₁ rfl ⟨hs.1, hs.2.trans ht.2⟩
        rw [hzi₁_congr, intOp_finset_sum Finset.univ (-lam) term hterm_cont ht]
        have hsplit : (∑ j : Fin m,
            if (i : ℕ) ≤ (j : ℕ) then
              ((-1 : ℂ) ^ ((j : ℕ) - (i : ℕ))) *
                iterIntOp ((j : ℕ) - (i : ℕ) + 1) (-lam) (rho j) t
            else 0) =
          intOp (-lam) (rho i) t + ∑ j ∈ Finset.univ.erase i,
            if (i : ℕ) ≤ (j : ℕ) then
              ((-1 : ℂ) ^ ((j : ℕ) - (i : ℕ))) *
                iterIntOp ((j : ℕ) - (i : ℕ) + 1) (-lam) (rho j) t
            else 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp
        rw [hsplit, sub_eq_add_neg, ← Finset.sum_neg_distrib,
          ← Finset.add_sum_erase Finset.univ (fun j ↦ -intOp (-lam) (term j) t)
            (Finset.mem_univ i)]
        have hterm_i : -intOp (-lam) (term i) t = 0 := by
          have hfun : term i = 0 := by
            ext s
            simp [term]
          rw [hfun, intOp_zero_fun, neg_zero]
        rw [hterm_i, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        have hval_ne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hne (Fin.ext h)
        by_cases hij : (i : ℕ) ≤ (j : ℕ)
        · have hij₁ : (i : ℕ) + 1 ≤ (j : ℕ) := by omega
          have hfun : term j = fun s ↦ ((-1 : ℂ) ^ ((j : ℕ) - ((i : ℕ) + 1))) *
              iterIntOp ((j : ℕ) - ((i : ℕ) + 1) + 1) (-lam) (rho j) s := by
            ext s
            simp only [term, hij₁, ↓reduceIte]
          rw [hfun, intOp_const_mul]
          have hord : ((j : ℕ) - ((i : ℕ) + 1) + 1) + 1 = (j : ℕ) - (i : ℕ) + 1 := by omega
          have hexp : (j : ℕ) - (i : ℕ) = ((j : ℕ) - ((i : ℕ) + 1)) + 1 := by omega
          have hsign : -((-1 : ℂ) ^ ((j : ℕ) - ((i : ℕ) + 1))) =
              (-1 : ℂ) ^ ((j : ℕ) - (i : ℕ)) := by
            rw [hexp, pow_succ]
            ring
          simp only [hij, ↓reduceIte]
          calc
            -(((-1 : ℂ) ^ ((j : ℕ) - ((i : ℕ) + 1))) *
                intOp (-lam) (iterIntOp ((j : ℕ) - ((i : ℕ) + 1) + 1) (-lam) (rho j)) t) =
              (-((-1 : ℂ) ^ ((j : ℕ) - ((i : ℕ) + 1)))) *
                iterIntOp (((j : ℕ) - ((i : ℕ) + 1) + 1) + 1) (-lam) (rho j) t := by
                rw [iterIntOp_succ_apply]
                ring
            _ = (-1 : ℂ) ^ ((j : ℕ) - (i : ℕ)) *
                iterIntOp ((j : ℕ) - (i : ℕ) + 1) (-lam) (rho j) t := by
                rw [hsign, hord]
        · have hij₁ : ¬ ((i : ℕ) + 1 ≤ (j : ℕ)) := by omega
          have hfun : term j = 0 := by
            ext s
            simp only [term, hij₁, ↓reduceIte, Pi.zero_apply]
          rw [hfun, intOp_zero_fun, neg_zero]
          simp [hij]
      · have hode_i : ∀ s ∈ Ico 0 T,
            HasDerivWithinAt (z i) ((-lam) * z i s + rho i s) (Ici s) s := by
          intro s hs
          have hraw := hode i s hs
          simp only [hlt, ↓reduceDIte] at hraw
          convert hraw using 1
          ring
        have hzi : z i t = intOp (-lam) (rho i) t :=
          eq_intOp_of_hasDerivWithinAt hT (hz_cont i) (hrho_cont i) (hz0 i) hode_i t ht
        rw [hzi, Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have hval_ne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
          have hnot_le : ¬ ((i : ℕ) ≤ (j : ℕ)) := by
            have hj_lt : (j : ℕ) < m := j.isLt
            omega
          simp [hnot_le]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ i))
  exact fun i {t} ht ↦ hind (m - 1 - (i : ℕ)) i rfl ht

/-- Componentwise norm upper bound for a single $m \times m$ upper Jordan block
$\mathbf{z}' + J_m(\lambda)\mathbf{z} = \boldsymbol{\rho}$ with $\mathbf{z}(0) = 0$:
$|z_i(t)| \le (\mathbf{I}(\lambda)\,|\boldsymbol{\rho}|)_i(t)$. -/
theorem jordanBlock_solution_norm_le {m : ℕ} (lam : ℂ) {z rho : Fin m → ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T)
    (hz_cont : ∀ i : Fin m, ContinuousOn (z i) (Icc 0 T))
    (hrho_cont : ∀ i : Fin m, ContinuousOn (rho i) (Icc 0 T))
    (hz0 : ∀ i : Fin m, z i 0 = 0)
    (hode : ∀ i : Fin m, ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (z i)
        (-(lam * z i t + if h : (i : ℕ) + 1 < m then z ⟨(i : ℕ) + 1, h⟩ t else 0) + rho i t)
        (Ici t) t) :
    ∀ (i : Fin m) {t : ℝ}, t ∈ Icc 0 T →
      ‖z i t‖ ≤ jordanBlockIntOp m lam (fun j s ↦ ‖rho j s‖) i t := by
  intro i t ht
  rw [jordanBlock_solution_eq lam hT hz_cont hrho_cont hz0 hode i ht, jordanBlockIntOp_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  split_ifs
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hnorm := norm_iterIntOp_le_iterRealIntOp ((j : ℕ) - (i : ℕ) + 1) (-lam) hT
      (hrho_cont j) ht
    simpa only [Complex.neg_re] using hnorm
  · simp

/-- Componentwise norm upper bound for a Jordan-canonical ODE system
$\mathbf{z}' + J \mathbf{z} = \boldsymbol{\rho}$ with $\mathbf{z}(0) = 0$ where
$J = \mathrm{jordanNormalMatrix}\ r\ \mu\ h_{\mathrm{sum}}$:
$|z_a(t)| \le (\pmb{\mathcal{I}}\,|\boldsymbol{\rho}|)_a(t)$. -/
theorem jordanSystem_solution_norm_le {n p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ k, r k = n) {z rho : ℝ → Fin n → ℂ} {T : ℝ}
    (hT : 0 ≤ T)
    (hz_cont : ContinuousOn z (Icc 0 T))
    (hrho_cont : ContinuousOn rho (Icc 0 T))
    (hz0 : z 0 = 0)
    (hode : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt z (-(Matrix.jordanNormalMatrix r μ hsum *ᵥ z t) + rho t) (Ici t) t) :
    ∀ (a : Fin n) {t : ℝ}, t ∈ Icc 0 T →
      ‖z t a‖ ≤ jordanSystemIntOp r μ hsum (fun b s ↦ ‖rho s b‖) a t := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  have hblock : ∀ (k : Fin p) (i₀ : Fin (r k)) {t : ℝ}, t ∈ Icc 0 T →
      ‖z t (e ⟨k, i₀⟩)‖ ≤
        jordanBlockIntOp (r k) (μ k) (fun j₀ s ↦ ‖rho s (e ⟨k, j₀⟩)‖) i₀ t := by
    intro k i₀ t ht
    let zB : Fin (r k) → ℝ → ℂ := fun j₀ s ↦ z s (e ⟨k, j₀⟩)
    let rhoB : Fin (r k) → ℝ → ℂ := fun j₀ s ↦ rho s (e ⟨k, j₀⟩)
    have hzB_cont : ∀ j₀ : Fin (r k), ContinuousOn (zB j₀) (Icc 0 T) := fun j₀ ↦
      (continuous_apply (e ⟨k, j₀⟩)).comp_continuousOn hz_cont
    have hrhoB_cont : ∀ j₀ : Fin (r k), ContinuousOn (rhoB j₀) (Icc 0 T) := fun j₀ ↦
      (continuous_apply (e ⟨k, j₀⟩)).comp_continuousOn hrho_cont
    have hzB0 : ∀ j₀ : Fin (r k), zB j₀ 0 = 0 := fun j₀ ↦ by
      simp [zB, hz0]
    have hzB_ode : ∀ j₀ : Fin (r k), ∀ s ∈ Ico 0 T,
        HasDerivWithinAt (zB j₀)
          (-(μ k * zB j₀ s +
            if h : (j₀ : ℕ) + 1 < r k then zB ⟨(j₀ : ℕ) + 1, h⟩ s else 0) + rhoB j₀ s)
          (Ici s) s := by
      intro j₀ s hs
      have hpi := (hasDerivWithinAt_pi.mp (hode s hs)) (e ⟨k, j₀⟩)
      have hmul : (Matrix.jordanNormalMatrix r μ hsum *ᵥ z s) (e ⟨k, j₀⟩) =
          μ k * zB j₀ s +
            if h : (j₀ : ℕ) + 1 < r k then zB ⟨(j₀ : ℕ) + 1, h⟩ s else 0 := by
        rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sigma,
          Finset.sum_eq_single k]
        · have hblk_sum :
              (∑ l₀ : Fin (r k),
                Matrix.jordanNormalMatrix r μ hsum (e ⟨k, j₀⟩) (e ⟨k, l₀⟩) * z s (e ⟨k, l₀⟩)) =
              ∑ l₀ : Fin (r k), Matrix.upperJordanBlock (r k) (μ k) j₀ l₀ * zB l₀ s := by
            refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
            change Matrix.jordanNormalMatrix r μ hsum
                (Fin.cast hsum (finSigmaFinEquiv ⟨k, j₀⟩))
                (Fin.cast hsum (finSigmaFinEquiv ⟨k, l₀⟩)) * z s (e ⟨k, l₀⟩) = _
            rw [Matrix.jordanNormalMatrix_apply_same]
          rw [hblk_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
            Matrix.upperJordanBlock_apply_diag]
          congr 1
          by_cases hlt : (j₀ : ℕ) + 1 < r k
          · simp only [hlt, ↓reduceDIte]
            let j₁ : Fin (r k) := ⟨(j₀ : ℕ) + 1, hlt⟩
            have hj₁_mem : j₁ ∈ Finset.univ.erase j₀ := by
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j₁⟩
              intro heq
              have hval := congrArg Fin.val heq
              dsimp only [j₁] at hval
              omega
            rw [Finset.sum_eq_single j₁]
            · rw [Matrix.upperJordanBlock_apply_superdiag (r k) (μ k) rfl, one_mul]
            · intro l₀ hl₀ hne
              have hl₀_ne : j₀ ≠ l₀ := (Finset.ne_of_mem_erase hl₀).symm
              have hl₀_sup : (l₀ : ℕ) ≠ (j₀ : ℕ) + 1 := fun h ↦ hne (Fin.ext h)
              rw [Matrix.upperJordanBlock_apply_of_ne (r k) (μ k) hl₀_ne hl₀_sup, zero_mul]
            · intro hmem
              exact False.elim (hmem hj₁_mem)
          · simp only [hlt, ↓reduceDIte]
            refine Finset.sum_eq_zero fun l₀ hl₀ ↦ ?_
            have hl₀_ne : j₀ ≠ l₀ := (Finset.ne_of_mem_erase hl₀).symm
            have hl₀_sup : (l₀ : ℕ) ≠ (j₀ : ℕ) + 1 := by
              have hl₀_lt : (l₀ : ℕ) < r k := l₀.isLt
              omega
            rw [Matrix.upperJordanBlock_apply_of_ne (r k) (μ k) hl₀_ne hl₀_sup, zero_mul]
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun l₀ _ ↦ ?_
          change Matrix.jordanNormalMatrix r μ hsum
              (Fin.cast hsum (finSigmaFinEquiv ⟨k, j₀⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨k', l₀⟩)) * z s (e ⟨k', l₀⟩) = 0
          rw [Matrix.jordanNormalMatrix_apply_ne r μ hsum hk'.symm, zero_mul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ k))
      convert hpi using 1
      simp only [Pi.add_apply, Pi.neg_apply, hmul]
      dsimp only [rhoB]
    exact jordanBlock_solution_norm_le (μ k) hT hzB_cont hrhoB_cont hzB0 hzB_ode i₀ ht
  intro a t ht
  have ha : e (e.symm a) = a := e.apply_symm_apply a
  rw [← ha, jordanSystemIntOp_apply]
  dsimp only [e]
  rw [Equiv.symm_apply_apply]
  exact hblock (e.symm a).1 (e.symm a).2 ht

/-! ### 4. Elementwise and Norm Error Bounds for Linear ODE Systems -/

/-- Entrywise modulus matrix $M^{|\cdot|}$ with $(M^{|\cdot|})_{ij} = \|M_{ij}\|$. -/
@[nolint defsWithUnderscore]
noncomputable def absMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ‖M i j‖

/-- Defining formula for `absMatrix`. -/
theorem absMatrix_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    absMatrix M = Matrix.of fun i j ↦ ‖M i j‖ := by rfl

/-- Entrywise evaluation of `absMatrix`. -/
@[simp, grind =]
theorem absMatrix_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    absMatrix M i j = ‖M i j‖ := by rfl

/-- Nonnegativity of entries of `absMatrix M`. -/
theorem absMatrix_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    0 ≤ absMatrix M i j := by
  rw [absMatrix_apply]
  exact norm_nonneg _

/-- Entrywise triangle inequality $|(M \mathbf{w})_i| \le (M^{|\cdot|} |\mathbf{w}|)_i$. -/
theorem norm_mulVec_le_absMatrix_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (w : Fin n → ℂ) (i : Fin m) :
    ‖(M *ᵥ w) i‖ ≤ (absMatrix M *ᵥ (fun j ↦ ‖w j‖)) i := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, absMatrix_apply]

/-- Monotonicity of multiplication by `absMatrix M`. -/
theorem absMatrix_mulVec_mono {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) {w₁ w₂ : Fin n → ℝ}
    (hle : ∀ j : Fin n, w₁ j ≤ w₂ j) (i : Fin m) :
    (absMatrix M *ᵥ w₁) i ≤ (absMatrix M *ᵥ w₂) i := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (absMatrix_nonneg M i j)

/-- Elementwise system error bound vector
$\pmb{\mathcal{B}}(t) := P^{|\cdot|} \pmb{\mathcal{I}}[(P^{-1})^{|\cdot|}\,\mathbf{r}^{|\cdot|}](t)$
(`eq:system-component-bound`, Algorithm 3). -/
@[nolint defsWithUnderscore]
noncomputable def systemComponentBound {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
    (rVec : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  absMatrix P *ᵥ fun a ↦
    jordanSystemIntOp rSize eig hsum
      (fun b s ↦ (absMatrix P⁻¹ *ᵥ (fun j ↦ |rVec s j|)) b) a t

/-- Defining formula for `systemComponentBound`. -/
theorem systemComponentBound_def {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
    (rVec : ℝ → Fin n → ℝ) (t : ℝ) :
    systemComponentBound P rSize eig hsum rVec t =
      absMatrix P *ᵥ fun a ↦
        jordanSystemIntOp rSize eig hsum
          (fun b s ↦ (absMatrix P⁻¹ *ᵥ (fun j ↦ |rVec s j|)) b) a t := by rfl

/-- Coordinatewise evaluation of `systemComponentBound`. -/
@[simp, grind =]
theorem systemComponentBound_apply {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
    (rVec : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) :
    systemComponentBound P rSize eig hsum rVec t i =
      (absMatrix P *ᵥ fun a ↦
        jordanSystemIntOp rSize eig hsum
          (fun b s ↦ (absMatrix P⁻¹ *ᵥ (fun j ↦ |rVec s j|)) b) a t) i := by rfl

/-- Nonnegativity of `systemComponentBound` for $t \ge 0$. -/
theorem systemComponentBound_nonneg {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
    (rVec : ℝ → Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    0 ≤ systemComponentBound P rSize eig hsum rVec t i := by
  rw [systemComponentBound_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (absMatrix_nonneg P i a) ?_
  refine jordanSystemIntOp_nonneg rSize eig hsum ht (fun b s _ ↦ ?_) a
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (absMatrix_nonneg P⁻¹ b j) (abs_nonneg _)

/-- Induced operator norm $\|M\| := \sup_{\|\mathbf{x}\| = 1} \|M\mathbf{x}\|$ of a complex
matrix $M \in \mathbb{C}^{n \times n}$ with respect to an arbitrary complex vector norm on
$V \simeq_{\mathbb{C}} \mathbb{C}^n$. -/
@[nolint defsWithUnderscore]
noncomputable def inducedMatrixOpNorm {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  have : FiniteDimensional ℂ V := φ.finiteDimensional
  ‖(φ.toLinearMap.comp ((Matrix.toLin' M).comp φ.symm.toLinearMap)).toContinuousLinearMap‖

/-- Defining formula for `inducedMatrixOpNorm`. -/
theorem inducedMatrixOpNorm_def {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    inducedMatrixOpNorm φ M =
      have : FiniteDimensional ℂ V := φ.finiteDimensional
      ‖(φ.toLinearMap.comp ((Matrix.toLin' M).comp φ.symm.toLinearMap)).toContinuousLinearMap‖ := by
  rfl

/-- Scalar norm system error bound for an arbitrary complex vector norm on
$V \simeq_{\mathbb{C}} \mathbb{C}^n$ (`eq:system-norm-bound`, Algorithm 3):
$\mathcal{B}(t) := \|P\|\,\|P^{-1}\|\,\|\pmb{\mathcal{I}}[\|\mathbf{r}\|\,\mathbf{1}](t)\|$. -/
@[nolint defsWithUnderscore]
noncomputable def systemGeneralNormBound {n p : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ)
    (hsum : ∑ k, rSize k = n) (rVec : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  (inducedMatrixOpNorm φ P.val * inducedMatrixOpNorm φ P.inv) *
    ‖φ (fun a ↦ (jordanSystemIntOp rSize eig hsum
      (fun _ s ↦ ‖φ (fun j ↦ (rVec s j : ℂ))‖) a t : ℂ))‖

/-- Defining formula for `systemGeneralNormBound`. -/
theorem systemGeneralNormBound_def {n p : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ)
    (hsum : ∑ k, rSize k = n) (rVec : ℝ → Fin n → ℝ) (t : ℝ) :
    systemGeneralNormBound φ P rSize eig hsum rVec t =
      (inducedMatrixOpNorm φ P.val * inducedMatrixOpNorm φ P.inv) *
        ‖φ (fun a ↦ (jordanSystemIntOp rSize eig hsum
          (fun _ s ↦ ‖φ (fun j ↦ (rVec s j : ℂ))‖) a t : ℂ))‖ := by rfl

/-- Pointwise evaluation of `systemGeneralNormBound`. -/
@[simp, grind =]
theorem systemGeneralNormBound_apply {n p : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ)
    (hsum : ∑ k, rSize k = n) (rVec : ℝ → Fin n → ℝ) (t : ℝ) :
    systemGeneralNormBound φ P rSize eig hsum rVec t =
      (inducedMatrixOpNorm φ P.val * inducedMatrixOpNorm φ P.inv) *
        ‖φ (fun a ↦ (jordanSystemIntOp rSize eig hsum
          (fun _ s ↦ ‖φ (fun j ↦ (rVec s j : ℂ))‖) a t : ℂ))‖ := by rfl

/-- Scalar $\ell^p$ norm system error bound
$\mathcal{B}(t) := \mathrm{cond}(P)\,\|\pmb{\mathcal{I}}[\|\mathbf{r}\|_p\,\mathbf{1}](t)\|_p$
(`eq:system-norm-bound`, Algorithm 3). -/
@[nolint defsWithUnderscore]
noncomputable def systemNormBound {n p : ℕ} (normCond : ℝ) (lp : ℝ≥0∞)
    (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
    (rVec : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  normCond *
    ‖WithLp.toLp lp (fun a ↦
      jordanSystemIntOp rSize eig hsum
        (fun _ s ↦ ‖WithLp.toLp lp (fun j ↦ (rVec s j : ℂ))‖) a t)‖

/-- Defining formula for `systemNormBound`. -/
theorem systemNormBound_def {n p : ℕ} (normCond : ℝ) (lp : ℝ≥0∞)
    (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
    (rVec : ℝ → Fin n → ℝ) (t : ℝ) :
    systemNormBound normCond lp rSize eig hsum rVec t =
      normCond *
        ‖WithLp.toLp lp (fun a ↦
          jordanSystemIntOp rSize eig hsum
            (fun _ s ↦ ‖WithLp.toLp lp (fun j ↦ (rVec s j : ℂ))‖) a t)‖ := by rfl

/-- Pointwise evaluation of `systemNormBound`. -/
@[simp, grind =]
theorem systemNormBound_apply {n p : ℕ} (normCond : ℝ) (lp : ℝ≥0∞)
    (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
    (rVec : ℝ → Fin n → ℝ) (t : ℝ) :
    systemNormBound normCond lp rSize eig hsum rVec t =
      normCond *
        ‖WithLp.toLp lp (fun a ↦
          jordanSystemIntOp rSize eig hsum
            (fun _ s ↦ ‖WithLp.toLp lp (fun j ↦ (rVec s j : ℂ))‖) a t)‖ := by rfl

/-- Euclidean ($\ell^2$) scalar system error bound
$\mathcal{B}_2(t) := \kappa_2(P)\,\|\pmb{\mathcal{I}}[\|\mathbf{r}\|_2\,\mathbf{1}](t)\|_2$
(`eq:system-norm-bound`). -/
@[nolint defsWithUnderscore]
noncomputable def systemL2NormBound {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
    (rVec : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  systemNormBound P.l2CondNumber 2 rSize eig hsum rVec t

/-- Defining formula for `systemL2NormBound`. -/
theorem systemL2NormBound_def {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
    (rVec : ℝ → Fin n → ℝ) (t : ℝ) :
    systemL2NormBound P rSize eig hsum rVec t =
      systemNormBound P.l2CondNumber 2 rSize eig hsum rVec t := by rfl

/-- Pointwise evaluation of `systemL2NormBound`. -/
@[simp, grind =]
theorem systemL2NormBound_apply {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
    (rVec : ℝ → Fin n → ℝ) (t : ℝ) :
    systemL2NormBound P rSize eig hsum rVec t =
      systemNormBound P.l2CondNumber 2 rSize eig hsum rVec t := by rfl

/-- Nonnegativity of `systemL2NormBound`. -/
theorem systemL2NormBound_nonneg {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
    (rVec : ℝ → Fin n → ℝ) (t : ℝ) :
    0 ≤ systemL2NormBound P rSize eig hsum rVec t := by
  rw [systemL2NormBound_apply, systemNormBound_apply]
  exact mul_nonneg (Matrix.l2CondNumber_nonneg P) (norm_nonneg _)

private lemma jordan_coord_norm_le {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ)
    (hsum : ∑ k, rSize k = n)
    (hJ : P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum)
    {u v f r : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (h0 : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t)
    (hu_ode : ∀ t ∈ Ico 0 T, ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t) :
    ∀ (a : Fin n) {t : ℝ}, t ∈ Icc 0 T →
      ‖(P.inv *ᵥ (fun i ↦ (errFun u v t i : ℂ))) a‖ ≤
        jordanSystemIntOp rSize eig hsum
          (fun b s ↦ ‖(P.inv *ᵥ (fun j ↦ (r s j : ℂ))) b‖) a t := by
  let etaC : ℝ → Fin n → ℂ := fun t i ↦ (errFun u v t i : ℂ)
  let rC : ℝ → Fin n → ℂ := fun t i ↦ (r t i : ℂ)
  let z : ℝ → Fin n → ℂ := fun t ↦ P.inv *ᵥ etaC t
  let rho : ℝ → Fin n → ℂ := fun t ↦ P.inv *ᵥ rC t
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  let J : Matrix (Fin n) (Fin n) ℂ := Matrix.jordanNormalMatrix rSize eig hsum
  have hPA : P.inv * AC = J * P.inv := by
    calc
      P.inv * AC = (P.inv * AC) * (P.val * P.inv) := by rw [P.val_inv, Matrix.mul_one]
      _ = (P.inv * AC * P.val) * P.inv := by simp only [Matrix.mul_assoc]
      _ = J * P.inv := by rw [hJ]
  have heta_cont : ContinuousOn etaC (Icc 0 T) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hsub : ContinuousOn (errFun u v) (Icc 0 T) := by
      rw [errFun_def]
      exact hu_cont.sub hv_cont
    exact Complex.continuous_ofReal.comp_continuousOn
      ((continuous_apply i).comp_continuousOn hsub)
  have hrC_cont : ContinuousOn rC (Icc 0 T) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    exact Complex.continuous_ofReal.comp_continuousOn
      ((continuous_apply i).comp_continuousOn hr_cont)
  have hz_cont : ContinuousOn z (Icc 0 T) := by
    refine continuousOn_pi.mpr fun a ↦ ?_
    simp only [z, Matrix.mulVec, dotProduct]
    exact continuousOn_finset_sum_sys Finset.univ fun i _ ↦
      continuousOn_const.mul ((continuous_apply i).comp_continuousOn heta_cont)
  have hrho_cont : ContinuousOn rho (Icc 0 T) := by
    refine continuousOn_pi.mpr fun a ↦ ?_
    simp only [rho, Matrix.mulVec, dotProduct]
    exact continuousOn_finset_sum_sys Finset.univ fun i _ ↦
      continuousOn_const.mul ((continuous_apply i).comp_continuousOn hrC_cont)
  have hz0 : z 0 = 0 := by
    have heta0 : etaC 0 = 0 := by
      ext i
      simp [etaC, h0]
    simp [z, heta0]
  have heta_ode := (system_errFun_ode A h0 hv_ode hu_ode).2
  have hz_ode : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt z (-(J *ᵥ z t) + rho t) (Ici t) t := by
    intro t ht
    refine hasDerivWithinAt_pi.mpr fun a ↦ ?_
    have hcomp : ∀ i : Fin n,
        HasDerivWithinAt (fun s ↦ P.inv a i * etaC s i)
          (P.inv a i * ((-AC *ᵥ etaC t + rC t) i)) (Ici t) t := by
      intro i
      have hreal := (hasDerivWithinAt_pi.mp (heta_ode t ht)) i
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hreal
      have hc' : HasDerivWithinAt (fun s ↦ etaC s i)
          (((-(A *ᵥ errFun u v t) + r t) i : ℝ) : ℂ) (Ici t) t := hc
      have hvec : (((-(A *ᵥ errFun u v t) + r t) i : ℝ) : ℂ) = (-AC *ᵥ etaC t + rC t) i := by
        simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply,
          Matrix.map_apply, AC, etaC, rC, Complex.ofReal_add, Complex.ofReal_neg,
          Complex.ofReal_sum, Complex.ofReal_mul]
        rw [← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [mul_comm]
      rw [hvec] at hc'
      exact hc'.const_mul (P.inv a i)
    have hsum_deriv : HasDerivWithinAt (fun s ↦ ∑ i : Fin n, P.inv a i * etaC s i)
        (∑ i : Fin n, P.inv a i * ((-AC *ᵥ etaC t + rC t) i)) (Ici t) t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ hcomp i
    have hrhs : (∑ i : Fin n, P.inv a i * ((-AC *ᵥ etaC t + rC t) i)) =
        (-(J *ᵥ z t) + rho t) a := by
      change (P.inv *ᵥ (-AC *ᵥ etaC t + rC t)) a = (-(J *ᵥ z t) + rho t) a
      rw [Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hPA,
        ← Matrix.mulVec_mulVec]
    rw [hrhs] at hsum_deriv
    exact hsum_deriv
  exact jordanSystem_solution_norm_le rSize eig hsum hT hz_cont hrho_cont hz0 hz_ode

/-- **Elementwise system error bound** (`eq:system-component-bound`, Algorithm 3):
given $P^{-1} A_{\mathbb{C}} P = J$, for all $t \in [0, T]$ and $i \in \{0, \dots, n - 1\}$,
$|\eta_i(t)| \le \pmb{\mathcal{B}}_i(t)$ (and in particular $\eta_i(t) \le \pmb{\mathcal{B}}_i(t)$).
-/
theorem system_componentwise_bound {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ)
    (hsum : ∑ k, rSize k = n)
    (hJ : P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum)
    {u v f r : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (h0 : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t)
    (hu_ode : ∀ t ∈ Ico 0 T, ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin n) :
    |errFun u v t i| ≤ systemComponentBound P.val rSize eig hsum r t i ∧
      errFun u v t i ≤ systemComponentBound P.val rSize eig hsum r t i := by
  let etaC : Fin n → ℂ := fun j ↦ (errFun u v t j : ℂ)
  let zt : Fin n → ℂ := P.inv *ᵥ etaC
  have heta_eq : etaC = P.val *ᵥ zt := by
    simp [zt, Matrix.mulVec_mulVec]
  have hz_bound := jordan_coord_norm_le A P rSize eig hsum hJ hT hu_cont hv_cont hr_cont h0
    hv_ode hu_ode
  have hPinv : P.val⁻¹ = P.inv := Matrix.inv_eq_right_inv P.val_inv
  have hrho_cont : ∀ b : Fin n,
      ContinuousOn (fun s ↦ ‖(P.inv *ᵥ (fun j ↦ (r s j : ℂ))) b‖) (Icc 0 T) := by
    intro b
    simp only [Matrix.mulVec, dotProduct]
    refine ContinuousOn.norm (continuousOn_finset_sum_sys Finset.univ fun j _ ↦ ?_)
    exact continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_apply j).comp_continuousOn hr_cont))
  have hrhs_cont : ∀ b : Fin n,
      ContinuousOn (fun s ↦ (absMatrix P.val⁻¹ *ᵥ (fun j ↦ |r s j|)) b) (Icc 0 T) := by
    intro b
    simp only [Matrix.mulVec, dotProduct]
    refine continuousOn_finset_sum_sys Finset.univ fun j _ ↦ ?_
    exact continuousOn_const.mul
      (continuous_abs.comp_continuousOn ((continuous_apply j).comp_continuousOn hr_cont))
  have hrho_le : ∀ (b : Fin n), ∀ s ∈ Icc 0 T,
      ‖(P.inv *ᵥ (fun j ↦ (r s j : ℂ))) b‖ ≤ (absMatrix P.val⁻¹ *ᵥ (fun j ↦ |r s j|)) b := by
    intro b s _
    rw [hPinv]
    simpa [Complex.norm_real] using norm_mulVec_le_absMatrix_mulVec P.inv (fun j ↦ (r s j : ℂ)) b
  have habs_le : |errFun u v t i| ≤ systemComponentBound P.val rSize eig hsum r t i := by
    have hnorm_eta : |errFun u v t i| = ‖(P.val *ᵥ zt) i‖ := by
      have hi := congrFun heta_eq i
      have harg := congrArg norm hi
      simpa only [etaC, Complex.norm_real, Real.norm_eq_abs] using harg
    rw [hnorm_eta, systemComponentBound_apply]
    refine (norm_mulVec_le_absMatrix_mulVec P.val zt i).trans ?_
    refine absMatrix_mulVec_mono P.val (fun a ↦ ?_) i
    exact (hz_bound a ht).trans
      (jordanSystemIntOp_mono_of_continuousOn rSize eig hsum hT hrho_cont hrhs_cont hrho_le a ht)
  exact ⟨habs_le, (le_abs_self _).trans habs_le⟩

/-- **General coordinate-dominating monotone vector-norm system bound**
(`eq:system-norm-bound`, Algorithm 3): for any complex vector norm on
$V \simeq_{\mathbb{C}} \mathbb{C}^n$ and its induced matrix operator norm satisfying coordinate
domination ($\|x_i\| \le \|x\|$) and coordinatewise monotonicity
($(\forall i,\, \|x_i\| \le \|y_i\|) \implies \|x\| \le \|y\|$),
$$\|\boldsymbol{\eta}(t)\| \le
\mathrm{cond}(P)\,\|\pmb{\mathcal{I}}[\|\mathbf{r}\|\,\mathbf{1}](t)\|.$$ -/
theorem system_norm_bound {n p : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (hdom : ∀ (x : V) (i : Fin n), ‖φ.symm x i‖ ≤ ‖x‖)
    (hmono : ∀ (x y : V), (∀ i : Fin n, ‖φ.symm x i‖ ≤ ‖φ.symm y i‖) → ‖x‖ ≤ ‖y‖)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ)
    (hsum : ∑ k, rSize k = n)
    (hJ : P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum)
    {u v f r : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (h0 : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t)
    (hu_ode : ∀ t ∈ Ico 0 T, ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖φ (fun i ↦ (errFun u v t i : ℂ))‖ ≤
      systemGeneralNormBound φ P rSize eig hsum r t := by
  have : FiniteDimensional ℂ V := φ.finiteDimensional
  let clmP :=
    (φ.toLinearMap.comp ((Matrix.toLin' P.val).comp φ.symm.toLinearMap)).toContinuousLinearMap
  let clmPinv :=
    (φ.toLinearMap.comp ((Matrix.toLin' P.inv).comp φ.symm.toLinearMap)).toContinuousLinearMap
  let etaC : Fin n → ℂ := fun j ↦ (errFun u v t j : ℂ)
  let zt : Fin n → ℂ := P.inv *ᵥ etaC
  have heta_eq : φ etaC = clmP (φ zt) := by
    apply φ.symm.injective
    simp [clmP, zt, Matrix.mulVec_mulVec]
  have hz_bound := jordan_coord_norm_le A P rSize eig hsum hJ hT hu_cont hv_cont hr_cont h0
    hv_ode hu_ode
  have hrho_cont : ∀ b : Fin n,
      ContinuousOn (fun s ↦ ‖(P.inv *ᵥ (fun j ↦ (r s j : ℂ))) b‖) (Icc 0 T) := by
    intro b
    simp only [Matrix.mulVec, dotProduct]
    refine ContinuousOn.norm (continuousOn_finset_sum_sys Finset.univ fun j _ ↦ ?_)
    exact continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_apply j).comp_continuousOn hr_cont))
  have hφ_cont : Continuous φ.toLinearMap := φ.toLinearMap.continuous_of_finiteDimensional
  have hr_norm_cont : ContinuousOn
      (fun s ↦ ‖clmPinv‖ * ‖φ (fun j ↦ (r s j : ℂ))‖) (Icc 0 T) := by
    refine continuousOn_const.mul (ContinuousOn.norm (hφ_cont.comp_continuousOn ?_))
    refine continuousOn_pi.mpr fun j ↦ ?_
    exact Complex.continuous_ofReal.comp_continuousOn
      ((continuous_apply j).comp_continuousOn hr_cont)
  have hrho_le : ∀ (b : Fin n), ∀ s ∈ Icc 0 T,
      ‖(P.inv *ᵥ (fun j ↦ (r s j : ℂ))) b‖ ≤ ‖clmPinv‖ * ‖φ (fun j ↦ (r s j : ℂ))‖ := by
    intro b s _
    have hcoord : ‖(φ.symm (clmPinv (φ (fun j ↦ (r s j : ℂ))))) b‖ ≤
        ‖clmPinv (φ (fun j ↦ (r s j : ℂ)))‖ :=
      hdom (clmPinv (φ (fun j ↦ (r s j : ℂ)))) b
    have hclm : φ.symm (clmPinv (φ (fun j ↦ (r s j : ℂ)))) =
        P.inv *ᵥ (fun j ↦ (r s j : ℂ)) := by
      simp [clmPinv]
    rw [hclm] at hcoord
    exact hcoord.trans (clmPinv.le_opNorm _)
  let baseVec : Fin n → ℝ := fun a ↦
    jordanSystemIntOp rSize eig hsum (fun _ s ↦ ‖φ (fun j ↦ (r s j : ℂ))‖) a t
  have hbase_nn : ∀ a : Fin n, 0 ≤ baseVec a := fun a ↦
    jordanSystemIntOp_nonneg rSize eig hsum ht.1 (fun _ _ _ ↦ norm_nonneg _) a
  let baseVecC : Fin n → ℂ := fun a ↦ (baseVec a : ℂ)
  have hzt_coord : ∀ a : Fin n,
      ‖φ.symm (φ zt) a‖ ≤ ‖φ.symm ((‖clmPinv‖ : ℂ) • φ baseVecC) a‖ := by
    intro a
    have h1 := (hz_bound a ht).trans
      (jordanSystemIntOp_mono_of_continuousOn rSize eig hsum hT
        hrho_cont (fun _ ↦ hr_norm_cont) hrho_le a ht)
    rw [jordanSystemIntOp_const_mul] at h1
    have hrhs : ‖φ.symm ((‖clmPinv‖ : ℂ) • φ baseVecC) a‖ = ‖clmPinv‖ * baseVec a := by
      rw [map_smul, φ.symm_apply_apply, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), Complex.norm_real,
        Real.norm_of_nonneg (hbase_nn a)]
    rw [φ.symm_apply_apply, hrhs]
    exact h1
  have hzt_norm : ‖φ zt‖ ≤ ‖clmPinv‖ * ‖φ baseVecC‖ := by
    have h1 := hmono (φ zt) ((‖clmPinv‖ : ℂ) • φ baseVecC) hzt_coord
    rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h1
  calc
    ‖φ etaC‖ = ‖clmP (φ zt)‖ := congrArg norm heta_eq
    _ ≤ ‖clmP‖ * ‖φ zt‖ := clmP.le_opNorm _
    _ ≤ ‖clmP‖ * (‖clmPinv‖ * ‖φ baseVecC‖) :=
      mul_le_mul_of_nonneg_left hzt_norm (norm_nonneg _)
    _ = systemGeneralNormBound φ P rSize eig hsum r t := by
      rw [systemGeneralNormBound_apply, mul_assoc]
      rfl

/-- **General real-vector coordinate-dominating monotone norm system bound**
(`eq:system-norm-bound`, Algorithm 3): for any real normed space
$V_{\mathbb{R}} \simeq_{\mathbb{R}} \mathbb{R}^n$ isometric on real vectors to $(V, \varphi)$
satisfying coordinate domination and coordinatewise monotonicity,
$\|\boldsymbol{\eta}(t)\| \le
\mathrm{cond}(P)\,\|\pmb{\mathcal{I}}[\|\mathbf{r}\|\,\mathbf{1}](t)\|$. -/
theorem system_norm_bound_real {n p : ℕ} {V V_R : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : (Fin n → ℂ) ≃ₗ[ℂ] V)
    [NormedAddCommGroup V_R] [NormedSpace ℝ V_R] (φ_R : (Fin n → ℝ) ≃ₗ[ℝ] V_R)
    (hiso : ∀ x : Fin n → ℝ, ‖φ_R x‖ = ‖φ (fun i ↦ (x i : ℂ))‖)
    (hdom : ∀ (x : V) (i : Fin n), ‖φ.symm x i‖ ≤ ‖x‖)
    (hmono : ∀ (x y : V), (∀ i : Fin n, ‖φ.symm x i‖ ≤ ‖φ.symm y i‖) → ‖x‖ ≤ ‖y‖)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ)
    (hsum : ∑ k, rSize k = n)
    (hJ : P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum)
    {u v f r : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (h0 : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t)
    (hu_ode : ∀ t ∈ Ico 0 T, ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖φ_R (errFun u v t)‖ ≤ systemGeneralNormBound φ P rSize eig hsum r t := by
  rw [hiso]
  exact system_norm_bound φ hdom hmono A P rSize eig hsum hJ hT hu_cont hv_cont hr_cont h0
    hv_ode hu_ode ht

/-- Isometric embedding of real coordinate vectors into complex `PiLp` spaces:
$\|(x_1, \dots, x_n)_{\mathbb{C}}\|_p = \|(x_1, \dots, x_n)\|_p$ for every $p \in [0, \infty]$. -/
theorem piLp_norm_ofReal {n : ℕ} (lp : ℝ≥0∞) (x : Fin n → ℝ) :
    ‖WithLp.toLp lp (fun i ↦ (x i : ℂ))‖ = ‖WithLp.toLp lp x‖ := by
  by_cases hp0 : lp = 0
  · subst hp0
    simp only [Norm.norm, ↓reduceIte]
    congr 2
    ext i
    simp
  · by_cases hptop : lp = ⊤
    · subst hptop
      rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      congr 1
      ext i
      simp
    · have hp : 0 < lp.toReal := ENNReal.toReal_pos hp0 hptop
      rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp

/-- **General $\ell^p$ system norm bound** (`1 ≤ lp`):
$\|\boldsymbol{\eta}(t)\|_p \le \|P\|_{p \to p}\,\|P^{-1}\|_{p \to p}\,
\|\pmb{\mathcal{I}}[\|\mathbf{r}\|_p\,\mathbf{1}](t)\|_p$, specialized from `system_norm_bound`. -/
theorem system_lp_norm_bound {n p : ℕ} (lp : ℝ≥0∞) [Fact (1 ≤ lp)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ)
    (hsum : ∑ k, rSize k = n)
    (hJ : P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum)
    {u v f r : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (h0 : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t)
    (hu_ode : ∀ t ∈ Ico 0 T, ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖WithLp.toLp lp (fun i ↦ (errFun u v t i : ℂ))‖ ≤
      systemNormBound
        (‖(Matrix.toLpLin lp lp P.val).toContinuousLinearMap‖ *
          ‖(Matrix.toLpLin lp lp P.inv).toContinuousLinearMap‖)
        lp rSize eig hsum r t := by
  let φ : (Fin n → ℂ) ≃ₗ[ℂ] PiLp lp (fun _ : Fin n ↦ ℂ) :=
    (WithLp.linearEquiv lp ℂ (Fin n → ℂ)).symm
  have hgen := system_norm_bound φ
    (fun x i ↦ PiLp.norm_apply_le x i)
    (fun x y hxy ↦ piLp_norm_toLp_le_of_forall_norm_le lp hxy)
    A P rSize eig hsum hJ hT hu_cont hv_cont hr_cont h0 hv_ode hu_ode ht
  have hop : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      inducedMatrixOpNorm φ M = ‖(Matrix.toLpLin lp lp M).toContinuousLinearMap‖ := fun M ↦ by
    rw [inducedMatrixOpNorm_def]
    congr 1
  have hbound : systemGeneralNormBound φ P rSize eig hsum r t =
      systemNormBound
        (‖(Matrix.toLpLin lp lp P.val).toContinuousLinearMap‖ *
          ‖(Matrix.toLpLin lp lp P.inv).toContinuousLinearMap‖)
        lp rSize eig hsum r t := by
    rw [systemGeneralNormBound_apply, systemNormBound_apply, hop P.val, hop P.inv]
    congr 1
    change ‖WithLp.toLp lp (fun a ↦ ((jordanSystemIntOp rSize eig hsum
      (fun _ s ↦ ‖WithLp.toLp lp (fun j ↦ (r s j : ℂ))‖) a t : ℝ) : ℂ))‖ = _
    exact piLp_norm_ofReal lp _
  rw [hbound] at hgen
  exact hgen

/-- **Euclidean ($\ell^2$) system norm bound** (`eq:system-norm-bound`, Algorithm 3):
$\|\boldsymbol{\eta}(t)\|_2 \le
\kappa_2(P)\,\|\pmb{\mathcal{I}}[\|\mathbf{r}\|_2\,\mathbf{1}](t)\|_2$. -/
theorem system_l2_norm_bound {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ)
    (hsum : ∑ k, rSize k = n)
    (hJ : P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum)
    {u v f r : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (h0 : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t)
    (hu_ode : ∀ t ∈ Ico 0 T, ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖WithLp.toLp 2 (fun i ↦ (errFun u v t i : ℂ))‖ ≤
      systemL2NormBound P.val rSize eig hsum r t := by
  have hlp := system_lp_norm_bound 2 A P rSize eig hsum hJ hT hu_cont hv_cont hr_cont h0
    hv_ode hu_ode ht
  have hl2_eq : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      ‖(Matrix.toLpLin 2 2 M).toContinuousLinearMap‖ = ‖M‖ := fun M ↦ by
    rw [Matrix.l2_opNorm_def]
    rfl
  have hcond : ‖(Matrix.toLpLin 2 2 P.val).toContinuousLinearMap‖ *
      ‖(Matrix.toLpLin 2 2 P.inv).toContinuousLinearMap‖ = P.val.l2CondNumber := by
    have hPinv : P.val⁻¹ = P.inv := Matrix.inv_eq_right_inv P.val_inv
    rw [hl2_eq P.val, hl2_eq P.inv, ← hPinv, Matrix.l2CondNumber_def]
  rw [hcond] at hlp
  exact hlp

/-- **Existence of Jordan canonical form error bounds** (`eq:jordan-definition`,
`eq:system-component-bound`, `eq:system-norm-bound`, Algorithm 3): for every real square matrix
$A \in \mathbb{R}^{n \times n}$, there exist a Jordan canonical decomposition
$P^{-1} A_{\mathbb{C}} P = J$ over $\mathbb{C}$ with positive block sizes $r_k > 0$ such that
both the elementwise bound $\pmb{\mathcal{B}}(t)$ and the Euclidean norm bound
$\mathcal{B}_2(t)$ hold for all $t \in [0, T]$. -/
theorem exists_jordan_system_bounds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {u v f r : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (h0 : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t)
    (hu_ode : ∀ t ∈ Ico 0 T, ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t) :
    ∃ (p : ℕ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
      (P : (Matrix (Fin n) (Fin n) ℂ)ˣ),
      (∀ k : Fin p, 0 < rSize k) ∧
      P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum ∧
      ∀ t ∈ Icc 0 T,
        (∀ i : Fin n,
          |errFun u v t i| ≤ systemComponentBound P.val rSize eig hsum r t i ∧
            errFun u v t i ≤ systemComponentBound P.val rSize eig hsum r t i) ∧
        ‖WithLp.toLp 2 (fun i ↦ (errFun u v t i : ℂ))‖ ≤
          systemL2NormBound P.val rSize eig hsum r t := by
  obtain ⟨p, rSize, eig, hsum, hr_pos, Q, hQ⟩ :=
    Matrix.exists_isSimilar_jordanNormalMatrix (A.map (algebraMap ℝ ℂ))
  refine ⟨p, rSize, eig, hsum, Q⁻¹, hr_pos, hQ, fun t ht ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · exact system_componentwise_bound A Q⁻¹ rSize eig hsum hQ hT hu_cont hv_cont hr_cont h0
      hv_ode hu_ode ht i
  · exact system_l2_norm_bound A Q⁻¹ rSize eig hsum hQ hT hu_cont hv_cont hr_cont h0
      hv_ode hu_ode ht

/-- **General real-vector $\ell^p$ system norm bound** (`1 ≤ lp`, `eq:system-norm-bound`):
for real vector states $\mathbf{u}(t), \mathbf{v}(t), \mathbf{r}(t) \in \mathbb{R}^n$,
$\|\boldsymbol{\eta}(t)\|_p \le \|P\|_{p \to p}\,\|P^{-1}\|_{p \to p}\,
\|\pmb{\mathcal{I}}[\|\mathbf{r}\|_p\,\mathbf{1}](t)\|_p$, specialized from `system_lp_norm_bound` /
`system_norm_bound`. -/
theorem system_lp_norm_bound_real {n p : ℕ} (lp : ℝ≥0∞) [Fact (1 ≤ lp)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ)
    (hsum : ∑ k, rSize k = n)
    (hJ : P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum)
    {u v f r : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (h0 : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t)
    (hu_ode : ∀ t ∈ Ico 0 T, ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖WithLp.toLp lp (errFun u v t)‖ ≤
      systemNormBound
        (‖(Matrix.toLpLin lp lp P.val).toContinuousLinearMap‖ *
          ‖(Matrix.toLpLin lp lp P.inv).toContinuousLinearMap‖)
        lp rSize eig hsum r t := by
  rw [← piLp_norm_ofReal lp (errFun u v t)]
  exact system_lp_norm_bound lp A P rSize eig hsum hJ hT hu_cont hv_cont hr_cont h0
    hv_ode hu_ode ht

/-- **Real Euclidean ($\ell^2$) system norm bound** (`eq:system-norm-bound`, Algorithm 3):
for real vector states $\mathbf{u}(t), \mathbf{v}(t), \mathbf{r}(t) \in \mathbb{R}^n$,
$\|\boldsymbol{\eta}(t)\|_2 \le
\kappa_2(P)\,\|\pmb{\mathcal{I}}[\|\mathbf{r}\|_2\,\mathbf{1}](t)\|_2$ directly in
`EuclideanSpace ℝ (Fin n)`. -/
theorem system_l2_norm_bound_real {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ)
    (hsum : ∑ k, rSize k = n)
    (hJ : P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum)
    {u v f r : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (h0 : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t)
    (hu_ode : ∀ t ∈ Ico 0 T, ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖WithLp.toLp 2 (errFun u v t)‖ ≤
      systemL2NormBound P.val rSize eig hsum r t := by
  rw [← piLp_norm_ofReal 2 (errFun u v t)]
  exact system_l2_norm_bound A P rSize eig hsum hJ hT hu_cont hv_cont hr_cont h0
    hv_ode hu_ode ht

/-- **Unitary / orthogonal similarity Euclidean system norm bound** (`eq:system-norm-bound`,
Section 7.2): when the similarity matrix $P$ is unitary ($P \in U(n)$, e.g. the complexification
of a real orthogonal matrix $P \in O(n)$), its Euclidean condition number satisfies
$\kappa_2(P) = 1$, simplifying the $\ell^2$ bound to
$\|\boldsymbol{\eta}(t)\|_2 \le \|\pmb{\mathcal{I}}[\|\mathbf{r}\|_2\,\mathbf{1}](t)\|_2$. -/
theorem system_l2_norm_bound_unitary {n p : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hP : P.val ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (rSize : Fin p → ℕ) (eig : Fin p → ℂ)
    (hsum : ∑ k, rSize k = n)
    (hJ : P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum)
    {u v f r : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (h0 : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t)
    (hu_ode : ∀ t ∈ Ico 0 T, ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    P.val.l2CondNumber = 1 ∧
      ‖WithLp.toLp 2 (errFun u v t)‖ ≤
        ‖WithLp.toLp 2 (fun a ↦
          jordanSystemIntOp rSize eig hsum (fun _ s ↦ ‖WithLp.toLp 2 (r s)‖) a t)‖ := by
  have hcond : P.val.l2CondNumber = 1 :=
    Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup hP
  refine ⟨hcond, ?_⟩
  have hreal := system_l2_norm_bound_real A P rSize eig hsum hJ hT hu_cont hv_cont hr_cont h0
    hv_ode hu_ode ht
  rw [systemL2NormBound_apply, systemNormBound_apply, hcond, one_mul] at hreal
  simpa only [piLp_norm_ofReal 2] using hreal

/-- **Existence of Jordan canonical form real-vector error bounds** (`eq:jordan-definition`,
`eq:system-component-bound`, `eq:system-norm-bound`, Algorithm 3): for every real square matrix
$A \in \mathbb{R}^{n \times n}$, there exist a Jordan canonical decomposition
$P^{-1} A_{\mathbb{C}} P = J$ over $\mathbb{C}$ with positive block sizes $r_k > 0$ such that
both the elementwise bound $\pmb{\mathcal{B}}(t)$ and the real `EuclideanSpace` norm bound
$\|\boldsymbol{\eta}(t)\|_2 \le \mathcal{B}_2(t)$ hold for all $t \in [0, T]$. -/
theorem exists_jordan_system_bounds_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {u v f r : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (h0 : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, ∃ v', HasDerivWithinAt v v' (Ici t) t ∧ v' + A *ᵥ v t = f t)
    (hu_ode : ∀ t ∈ Ico 0 T, ∃ u', HasDerivWithinAt u u' (Ici t) t ∧ u' + A *ᵥ u t = f t + r t) :
    ∃ (p : ℕ) (rSize : Fin p → ℕ) (eig : Fin p → ℂ) (hsum : ∑ k, rSize k = n)
      (P : (Matrix (Fin n) (Fin n) ℂ)ˣ),
      (∀ k : Fin p, 0 < rSize k) ∧
      P.inv * A.map (algebraMap ℝ ℂ) * P.val = Matrix.jordanNormalMatrix rSize eig hsum ∧
      ∀ t ∈ Icc 0 T,
        (∀ i : Fin n,
          |errFun u v t i| ≤ systemComponentBound P.val rSize eig hsum r t i ∧
            errFun u v t i ≤ systemComponentBound P.val rSize eig hsum r t i) ∧
        ‖WithLp.toLp 2 (errFun u v t)‖ ≤
          systemL2NormBound P.val rSize eig hsum r t := by
  obtain ⟨p, rSize, eig, hsum, P, hr_pos, hJ, hbounds⟩ :=
    exists_jordan_system_bounds A hT hu_cont hv_cont hr_cont h0 hv_ode hu_ode
  refine ⟨p, rSize, eig, hsum, P, hr_pos, hJ, fun t ht ↦ ?_⟩
  refine ⟨(hbounds t ht).1, ?_⟩
  rw [← piLp_norm_ofReal 2 (errFun u v t)]
  exact (hbounds t ht).2

end Papers.arxiv_2306_03786
