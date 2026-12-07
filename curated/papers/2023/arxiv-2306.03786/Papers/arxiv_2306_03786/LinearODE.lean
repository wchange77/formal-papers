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

public import PaperLib.Analysis.ODE.IntegratingFactor
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2306_03786.Operators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

/-!
# Constant-Coefficient and First-Order Linear ODE Error Bounds

This module formalizes Sections 5.1.1 and 5.1.2 of Shuheng Liu, Xiyue Huang, and Pavlos
Protopapas, *Residual-Based Error Bound for Physics-Informed Neural Networks*
(`arXiv:2306.03786v1`), under standard Lean axioms:

1. **Tight constant-coefficient error bound** (`tightConstBound`, `realTightConstBound`,
   `norm_errFun_le_tightConstBound`, `abs_errFun_le_realTightConstBound`): iterates
   $\mathcal{I}_{\mathrm{Re}(\lambda_j)}$ over characteristic roots without requiring stability.
2. **Repaired loose semi-stable error bound** (`zeroRealPartCount`, `looseConstCoeff`,
   `looseConstBound`, `tightConstBound_le_looseConstBound`, `norm_errFun_le_looseConstBound`,
   `abs_errFun_le_looseConstBound`, `exists_looseConstBound_of_monic_complex`,
   `exists_looseConstBound_of_monic_real`, `norm_errFun_le_looseConstBound_sSup`,
   `abs_errFun_le_looseConstBound_sSup`): establishes $\mathcal{B}_{\mathrm{tight}}(t) \le
   \mathcal{B}_{\mathrm{loose}}(t) = C_{\lambda_{1:n}} R_{\max} t^Z$ when
   $\mathrm{Re}(\lambda_j) \le 0$ for all $j$, with nonzero-factor filter
   $\mathrm{Re}(\lambda_j) \ne 0$ and $R_{\max} = \sup_{t \in [0, T]} |r(t)|$.
3. **Cumulative trapezoidal, discrete Algorithm 2, and conservative adjacent-maximum quadrature**
   (`cumTrap`, `cumTrap_succ_eq_trapezoidalRule`, `cumTrap_uniform_eq_compositeTrapezoidal`,
   `trapRealIntOp`, `tightConstBoundTrap`, `tightConstBoundTrapAdjMax`,
   `tightConstBoundTrap_le_tightConstBoundTrapAdjMax`, `abs_trapRealIntOp_sub_realIntOp_le`):
   bridges cumulative trapezoidal quadrature to `intervalIntegral.compositeTrapezoidal`,
   formalizes Algorithm 2 and its conservative `adjMax` variant across all $n$ stages, and proves
   an $O(K^{-2})$ trapezoidal quadrature error bound for $C^2$ integrands.
4. **Variable-coefficient first-order ODE bound** (`varFirstOrderIntOp`,
   `varFirstOrderIntOp_eq_forwardIntegratingFactor`, `abs_varFirstOrderIntOp_le`,
   `eq_varFirstOrderIntOp_of_hasDerivWithinAt`, `eq_varFirstOrderIntOp_of_hasDerivAt_Icc`,
   `abs_errFun_le_varFirstOrder`, `abs_errFun_le_varFirstOrder_of_hasDerivAt_Ioo`,
   `varFirstOrderIntOp_err_eq_physicsResidual`): aligns with `ODE.forwardIntegratingFactor` to
   solve $v' + a_0(t)v = f(t)$ via $\exp(\int_0^t a_0(s)\, ds)$ and bound $|\eta(t)|$.

## Main declarations

* `Papers.arxiv_2306_03786.tightConstBound`, `Papers.arxiv_2306_03786.realTightConstBound`,
  `Papers.arxiv_2306_03786.norm_errFun_le_tightConstBound`,
  `Papers.arxiv_2306_03786.abs_errFun_le_realTightConstBound`.
* `Papers.arxiv_2306_03786.zeroRealPartCount`, `Papers.arxiv_2306_03786.looseConstCoeff`,
  `Papers.arxiv_2306_03786.looseConstBound`,
  `Papers.arxiv_2306_03786.tightConstBound_le_looseConstBound`,
  `Papers.arxiv_2306_03786.norm_errFun_le_looseConstBound`,
  `Papers.arxiv_2306_03786.abs_errFun_le_looseConstBound`,
  `Papers.arxiv_2306_03786.exists_looseConstBound_of_monic_complex`,
  `Papers.arxiv_2306_03786.exists_looseConstBound_of_monic_real`,
  `Papers.arxiv_2306_03786.norm_errFun_le_looseConstBound_sSup`,
  `Papers.arxiv_2306_03786.abs_errFun_le_looseConstBound_sSup`.
* `Papers.arxiv_2306_03786.cumTrap`, `Papers.arxiv_2306_03786.adjMax`,
  `Papers.arxiv_2306_03786.cumTrap_succ_eq_trapezoidalRule`,
  `Papers.arxiv_2306_03786.cumTrap_uniform_eq_compositeTrapezoidal`,
  `Papers.arxiv_2306_03786.trapRealIntOp`,
  `Papers.arxiv_2306_03786.tightConstBoundTrap`,
  `Papers.arxiv_2306_03786.tightConstBoundTrapAdjMax`,
  `Papers.arxiv_2306_03786.tightConstBoundTrap_le_tightConstBoundTrapAdjMax`,
  `Papers.arxiv_2306_03786.abs_trapRealIntOp_sub_realIntOp_le`.
* `Papers.arxiv_2306_03786.varFirstOrderIntOp`,
  `Papers.arxiv_2306_03786.varFirstOrderIntOp_eq_forwardIntegratingFactor`,
  `Papers.arxiv_2306_03786.abs_varFirstOrderIntOp_le`,
  `Papers.arxiv_2306_03786.eq_varFirstOrderIntOp_of_hasDerivWithinAt`,
  `Papers.arxiv_2306_03786.eq_varFirstOrderIntOp_of_hasDerivAt_Icc`,
  `Papers.arxiv_2306_03786.abs_errFun_le_varFirstOrder`,
  `Papers.arxiv_2306_03786.abs_errFun_le_varFirstOrder_of_hasDerivAt_Ioo`,
  `Papers.arxiv_2306_03786.varFirstOrderIntOp_err_eq_physicsResidual`.

## Source correspondence

* `ms.tex` Section 5.1.1 (`eq:linear-ode-const-loose-bound`,
  `alg:single-linear-ode-constant-coeff-loose`,
  `eq:single-linear-ode-inverse-operator-inequality`,
  `eq:single-linear-ode-tight-and-loose`,
  `alg:single-linear-ode-constant-coeff-tight`).
* `ms.tex` Section 5.1.2 (variable-coefficient first-order linear ODE integrating-factor bound).

## Formalization Notes

* `ms.tex:243` defines $C_{\lambda_{1:n}}$ with product condition $\lambda_j \ne 0$ and `ms.tex:254`
  writes $\lambda_j \le 0$ for complex roots $\lambda_j \in \mathbb{C}$, whereas `ms.tex:239,257`
  require $\mathrm{Re}(\lambda_j) \le 0$ and branch on $\mathrm{Re}(\lambda_j) = 0$.
  `looseConstCoeff` uses the sound condition $\mathrm{Re}(\lambda_j) \ne 0$ (see
  `ErrataCounterexamples.lean` and `README.md` (`## Formalization Notes`)).
-/

public section

namespace Papers.arxiv_2306_03786

open MeasureTheory Polynomial Set Filter
open scoped ContDiff Interval Topology

/-! ### Private List-Iteration and Calculus Helpers -/

private lemma continuousOn_foldl_realIntOp :
    ∀ (l : List ℝ) {phi : ℝ → ℝ} {T : ℝ}, 0 ≤ T → ContinuousOn phi (Icc 0 T) →
      ContinuousOn (l.foldl (fun acc mu ↦ realIntOp mu acc) phi) (Icc 0 T)
  | [], _, _, _, hphi => hphi
  | mu :: tl, _, _, hT, hphi =>
    continuousOn_foldl_realIntOp tl hT (continuousOn_realIntOp mu hT hphi)

private lemma foldl_realIntOp_nonneg :
    ∀ (l : List ℝ) {phi : ℝ → ℝ} {T : ℝ},
      0 ≤ T → ContinuousOn phi (Icc 0 T) → (∀ t ∈ Icc 0 T, 0 ≤ phi t) →
      ∀ t ∈ Icc 0 T, 0 ≤ l.foldl (fun acc mu ↦ realIntOp mu acc) phi t
  | [], _, _, _, _, hnonneg, t, ht => hnonneg t ht
  | mu :: tl, _, _, hT, hphi, hnonneg, t, ht => by
    refine foldl_realIntOp_nonneg tl hT (continuousOn_realIntOp mu hT hphi) ?_ t ht
    intro s hs
    exact realIntOp_nonneg mu hs.1 fun tau htau ↦ hnonneg tau ⟨htau.1, htau.2.trans hs.2⟩

private lemma foldl_realIntOp_mono :
    ∀ (l : List ℝ) {phi₁ phi₂ : ℝ → ℝ} {T : ℝ},
      0 ≤ T → ContinuousOn phi₁ (Icc 0 T) → ContinuousOn phi₂ (Icc 0 T) →
      (∀ t ∈ Icc 0 T, phi₁ t ≤ phi₂ t) →
      ∀ t ∈ Icc 0 T,
        l.foldl (fun acc mu ↦ realIntOp mu acc) phi₁ t ≤
          l.foldl (fun acc mu ↦ realIntOp mu acc) phi₂ t
  | [], _, _, _, _, _, _, hle, t, ht => hle t ht
  | mu :: tl, _, _, _, hT, h₁, h₂, hle, t, ht =>
    foldl_realIntOp_mono tl hT (continuousOn_realIntOp mu hT h₁) (continuousOn_realIntOp mu hT h₂)
      (fun _ hs ↦ realIntOp_mono_of_continuousOn mu h₁ h₂ hle hs) t ht

/-- Iterated integrating-factor norm inequality on `List ℂ`: applying `intOp` along `l` on
$[0, T]$ is bounded pointwise in norm by applying `realIntOp` along `l.map Complex.re` to
$\|\psi\|$. -/
theorem norm_foldl_intOp_le_tightConstBound :
    ∀ (l : List ℂ) {psi : ℝ → ℂ} {T : ℝ},
      0 ≤ T → ContinuousOn psi (Icc 0 T) →
      ∀ t ∈ Icc 0 T,
        ‖l.foldl (fun acc lam ↦ intOp lam acc) psi t‖ ≤
          (l.map Complex.re).foldl (fun acc mu ↦ realIntOp mu acc) (fun s ↦ ‖psi s‖) t
  | [], _, _, _, _, _, _ => le_rfl
  | lam :: tl, psi, T, hT, hpsi, t, ht => by
    have hpsi' : ContinuousOn (intOp lam psi) (Icc 0 T) := continuousOn_intOp lam hT hpsi
    have hphi₁ : ContinuousOn (fun s ↦ ‖intOp lam psi s‖) (Icc 0 T) :=
      continuous_norm.comp_continuousOn hpsi'
    have hphi₂ : ContinuousOn (realIntOp lam.re (fun s ↦ ‖psi s‖)) (Icc 0 T) :=
      continuousOn_realIntOp lam.re hT (continuous_norm.comp_continuousOn hpsi)
    have hstep : ∀ s ∈ Icc 0 T, ‖intOp lam psi s‖ ≤ realIntOp lam.re (fun tau ↦ ‖psi tau‖) s :=
      fun _ hs ↦ norm_intOp_le_realIntOp lam psi hs.1
    exact (norm_foldl_intOp_le_tightConstBound tl hT hpsi' t ht).trans
      (foldl_realIntOp_mono (tl.map Complex.re) hT hphi₁ hphi₂ hstep t ht)

private lemma hasDerivWithinAt_primitive_of_continuousOn {g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ tau in (0 : ℝ)..s, g tau) (g t) (Ici t) t := by
  have hint : IntervalIntegrable g volume 0 t :=
    (hg.mono (Icc_subset_Icc_right (mem_Icc_of_Ico ht).2)).intervalIntegrable_of_Icc ht.1
  have hmem : Icc 0 T ∈ 𝓝[>] t :=
    mem_nhdsWithin.mpr ⟨Ioo (t - 1) T, isOpen_Ioo, ⟨by linarith, ht.2⟩,
      fun x hx ↦ ⟨ht.1.trans hx.2.le, hx.1.2.le⟩⟩
  have hmeas : StronglyMeasurableAtFilter g (𝓝[>] t) :=
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
      (nhdsWithin_le_of_mem hmem)
  have hcwa : ContinuousWithinAt g (Ioi t) t :=
    (hg t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin hmem
  exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcwa

/-! ### 1. Tight Constant-Coefficient ODE Error Bound -/

/-- Tight constant-coefficient ODE residual bound
$\mathcal{B}_{\mathrm{tight}}(t) = (\mathcal{I}_{\mathrm{Re}(\lambda_{n-1})} \circ \cdots \circ
\mathcal{I}_{\mathrm{Re}(\lambda_0)})(\|r\|)(t)$
(`eq:single-linear-ode-inverse-operator-inequality`). -/
@[nolint defsWithUnderscore]
noncomputable def tightConstBound {n : ℕ} (roots : Fin n → ℂ) (r : ℝ → ℂ) (t : ℝ) : ℝ :=
  (List.ofFn (fun j ↦ (roots j).re)).foldl (fun acc mu ↦ realIntOp mu acc) (fun s ↦ ‖r s‖) t

/-- Function-level defining formula for `tightConstBound`. -/
theorem tightConstBound_def {n : ℕ} (roots : Fin n → ℂ) (r : ℝ → ℂ) :
    tightConstBound roots r = fun (t : ℝ) ↦
      (List.ofFn (fun j ↦ (roots j).re)).foldl
        (fun acc mu ↦ realIntOp mu acc) (fun s ↦ ‖r s‖) t := by
  rfl

/-- Pointwise evaluation of `tightConstBound`. -/
@[simp, grind =]
theorem tightConstBound_apply {n : ℕ} (roots : Fin n → ℂ) (r : ℝ → ℂ) (t : ℝ) :
    tightConstBound roots r t =
      (List.ofFn (fun j ↦ (roots j).re)).foldl
        (fun acc mu ↦ realIntOp mu acc) (fun s ↦ ‖r s‖) t := by
  rfl

/-- Real-valued tight constant-coefficient ODE residual bound
$\mathcal{B}_{\mathrm{tight}}(t) = (\mathcal{I}_{\mathrm{Re}(\lambda_{n-1})} \circ \cdots \circ
\mathcal{I}_{\mathrm{Re}(\lambda_0)})(|r|)(t)$. -/
@[nolint defsWithUnderscore]
noncomputable def realTightConstBound {n : ℕ} (roots : Fin n → ℂ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  (List.ofFn (fun j ↦ (roots j).re)).foldl (fun acc mu ↦ realIntOp mu acc) (fun s ↦ |r s|) t

/-- Function-level defining formula for `realTightConstBound`. -/
theorem realTightConstBound_def {n : ℕ} (roots : Fin n → ℂ) (r : ℝ → ℝ) :
    realTightConstBound roots r = fun (t : ℝ) ↦
      (List.ofFn (fun j ↦ (roots j).re)).foldl
        (fun acc mu ↦ realIntOp mu acc) (fun s ↦ |r s|) t := by
  rfl

/-- Pointwise evaluation of `realTightConstBound`. -/
@[simp, grind =]
theorem realTightConstBound_apply {n : ℕ} (roots : Fin n → ℂ) (r : ℝ → ℝ) (t : ℝ) :
    realTightConstBound roots r t =
      (List.ofFn (fun j ↦ (roots j).re)).foldl
        (fun acc mu ↦ realIntOp mu acc) (fun s ↦ |r s|) t := by
  rfl

/-- `tightConstBound` on a real-valued residual cast to $\mathbb{C}$ agrees with
`realTightConstBound`. -/
theorem realTightConstBound_ofReal {n : ℕ} (roots : Fin n → ℂ) (r : ℝ → ℝ) (t : ℝ) :
    tightConstBound roots (fun s ↦ (r s : ℂ)) t = realTightConstBound roots r t := by
  simp [tightConstBound_apply, realTightConstBound_apply, Real.norm_eq_abs]

/-- Continuity of `tightConstBound roots r` on $[0, T]$ for continuous $r$. -/
theorem continuousOn_tightConstBound {n : ℕ} (roots : Fin n → ℂ) {r : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T) (hr : ContinuousOn r (Icc 0 T)) :
    ContinuousOn (tightConstBound roots r) (Icc 0 T) := by
  rw [tightConstBound_def]
  exact continuousOn_foldl_realIntOp _ hT (continuous_norm.comp_continuousOn hr)

/-- Continuity of `realTightConstBound roots r` on $[0, T]$ for continuous $r$. -/
theorem continuousOn_realTightConstBound {n : ℕ} (roots : Fin n → ℂ) {r : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hr : ContinuousOn r (Icc 0 T)) :
    ContinuousOn (realTightConstBound roots r) (Icc 0 T) := by
  rw [realTightConstBound_def]
  exact continuousOn_foldl_realIntOp _ hT (continuous_abs.comp_continuousOn hr)

/-- Nonnegativity of `tightConstBound roots r` on $[0, T]$. -/
theorem tightConstBound_nonneg {n : ℕ} (roots : Fin n → ℂ) {r : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T) (hr : ContinuousOn r (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ tightConstBound roots r t := by
  rw [tightConstBound_apply]
  exact foldl_realIntOp_nonneg _ hT (continuous_norm.comp_continuousOn hr)
    (fun _ _ ↦ norm_nonneg _) t ht

/-- Nonnegativity of `realTightConstBound roots r` on $[0, T]$. -/
theorem realTightConstBound_nonneg {n : ℕ} (roots : Fin n → ℂ) {r : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hr : ContinuousOn r (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ realTightConstBound roots r t := by
  rw [realTightConstBound_apply]
  exact foldl_realIntOp_nonneg _ hT (continuous_abs.comp_continuousOn hr)
    (fun _ _ ↦ abs_nonneg _) t ht

/-- Monotonicity of `tightConstBound` with respect to pointwise residual norms on $[0, T]$. -/
theorem tightConstBound_mono {n : ℕ} (roots : Fin n → ℂ) {r₁ r₂ : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T) (hr₁ : ContinuousOn r₁ (Icc 0 T)) (hr₂ : ContinuousOn r₂ (Icc 0 T))
    (hle : ∀ s ∈ Icc 0 T, ‖r₁ s‖ ≤ ‖r₂ s‖) {t : ℝ} (ht : t ∈ Icc 0 T) :
    tightConstBound roots r₁ t ≤ tightConstBound roots r₂ t := by
  rw [tightConstBound_apply, tightConstBound_apply]
  exact foldl_realIntOp_mono _ hT (continuous_norm.comp_continuousOn hr₁)
    (continuous_norm.comp_continuousOn hr₂) hle t ht

/-- Monotonicity of `realTightConstBound` with respect to pointwise residual magnitudes on
$[0, T]$. -/
theorem realTightConstBound_mono {n : ℕ} (roots : Fin n → ℂ) {r₁ r₂ : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hr₁ : ContinuousOn r₁ (Icc 0 T)) (hr₂ : ContinuousOn r₂ (Icc 0 T))
    (hle : ∀ s ∈ Icc 0 T, |r₁ s| ≤ |r₂ s|) {t : ℝ} (ht : t ∈ Icc 0 T) :
    realTightConstBound roots r₁ t ≤ realTightConstBound roots r₂ t := by
  rw [realTightConstBound_apply, realTightConstBound_apply]
  exact foldl_realIntOp_mono _ hT (continuous_abs.comp_continuousOn hr₁)
    (continuous_abs.comp_continuousOn hr₂) hle t ht

/-- Tight constant-coefficient ODE error bound over $\mathbb{C}$
(`eq:single-linear-ode-inverse-operator-inequality`): if $P = \prod_{j=0}^{n-1}(X - C(\lambda_j))$,
$P(\mathrm{D})v = f$, $P(\mathrm{D})u = f + r$, and $u^{(k)}(0) = v^{(k)}(0)$ for $k < n$, then
$\|u(t) - v(t)\| \le \mathcal{B}_{\mathrm{tight}}(t)$ for all $t \in [0, T]$. -/
theorem norm_errFun_le_tightConstBound {n : ℕ} (roots : Fin n → ℂ) {P : ℂ[X]}
    (hP : P = ∏ j : Fin n, (X - C (roots j)))
    {u v f r : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n u t) (hv : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n v t)
    (hic : ∀ k < n, iteratedDeriv k u 0 = iteratedDeriv k v 0)
    (hr_cont : ContinuousOn r (Icc 0 T))
    (hv_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.polyDiffOp P v t = f t)
    (hu_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.polyDiffOp P u t = f t + r t) :
    ∀ t ∈ Icc 0 T, ‖errFun u v t‖ ≤ tightConstBound roots r t := by
  have hP_deg : P.natDegree = n := by
    rw [hP, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (roots j)]
    simp
  have herr_cd : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (errFun u v) t := fun t ht ↦ by
    rw [errFun_def]
    exact (hu t ht).sub (hv t ht)
  have herr0 : ∀ k < n, iteratedDeriv k (errFun u v) 0 = 0 :=
    iteratedDeriv_err_eq_zero (hu 0 (left_mem_Icc.mpr hT)) (hv 0 (left_mem_Icc.mpr hT)) hic
  have herr_ode : ∀ t ∈ Icc 0 T,
      PaperLib.ODE.polyDiffOp (∏ j : Fin n, (X - C (roots j))) (errFun u v) t = r t := by
    intro t ht
    rw [← hP]
    exact polyDiffOp_err_eq P (hP_deg ▸ hu t ht) (hP_deg ▸ hv t ht) (hv_eq t ht) (hu_eq t ht)
  intro t ht
  rw [polyDiffOp_prod_eq_iterated_intOp n roots hT herr_cd herr0 hr_cont herr_ode t ht,
    tightConstBound_apply]
  have hmap : (List.ofFn roots).map Complex.re = List.ofFn (fun j ↦ (roots j).re) :=
    List.map_ofFn
  rw [← hmap]
  exact norm_foldl_intOp_le_tightConstBound (List.ofFn roots) hT hr_cont t ht

/-- Existential tight error bound for any monic complex polynomial $P \in \mathbb{C}[X]$. -/
theorem exists_tightConstBound_of_monic_complex (P : ℂ[X]) (hP : P.Monic)
    {u v f r : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, ContDiffAt ℝ P.natDegree u t)
    (hv : ∀ t ∈ Icc 0 T, ContDiffAt ℝ P.natDegree v t)
    (hic : ∀ k < P.natDegree, iteratedDeriv k u 0 = iteratedDeriv k v 0)
    (hr_cont : ContinuousOn r (Icc 0 T))
    (hv_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.polyDiffOp P v t = f t)
    (hu_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.polyDiffOp P u t = f t + r t) :
    ∃ roots : Fin P.natDegree → ℂ,
      P = ∏ j : Fin P.natDegree, (X - C (roots j)) ∧
      ∀ t ∈ Icc 0 T, ‖errFun u v t‖ ≤ tightConstBound roots r t := by
  obtain ⟨roots, hroots⟩ := exists_roots_of_monic_complex P hP
  exact ⟨roots, hroots,
    norm_errFun_le_tightConstBound roots hroots hT hu hv hic hr_cont hv_eq hu_eq⟩

/-- Real-valued tight constant-coefficient ODE error bound
(`eq:single-linear-ode-inverse-operator-inequality`): if $P \in \mathbb{R}[X]$ complexifies to
$\prod_{j=0}^{n-1}(X - C(\lambda_j))$, $P(\mathrm{D})v = f$, $P(\mathrm{D})u = f + r$, and
$u^{(k)}(0) = v^{(k)}(0)$ for $k < n$, then $|u(t) - v(t)| \le \mathcal{B}_{\mathrm{tight}}(t)$
for all $t \in [0, T]$. -/
theorem abs_errFun_le_realTightConstBound {n : ℕ} (roots : Fin n → ℂ) {P : ℝ[X]}
    (hP : P.map (algebraMap ℝ ℂ) = ∏ j : Fin n, (X - C (roots j)))
    {u v f r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n u t) (hv : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n v t)
    (hic : ∀ k < n, iteratedDeriv k u 0 = iteratedDeriv k v 0)
    (hr_cont : ContinuousOn r (Icc 0 T))
    (hv_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P v t = f t)
    (hu_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P u t = f t + r t) :
    ∀ t ∈ Icc 0 T, |errFun u v t| ≤ realTightConstBound roots r t := by
  have hP_deg : P.natDegree = n := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P, hP,
      natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (roots j)]
    simp
  have herr_cd : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (errFun u v) t := fun t ht ↦ by
    rw [errFun_def]
    exact (hu t ht).sub (hv t ht)
  have herr0 : ∀ k < n, iteratedDeriv k (errFun u v) 0 = 0 :=
    iteratedDeriv_err_eq_zero (hu 0 (left_mem_Icc.mpr hT)) (hv 0 (left_mem_Icc.mpr hT)) hic
  have herr_ode : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (errFun u v) t = r t := fun t ht ↦
    realPolyDiffOp_err_eq P (hP_deg ▸ hu t ht) (hP_deg ▸ hv t ht) (hv_eq t ht) (hu_eq t ht)
  have hrc_cont : ContinuousOn (fun s ↦ (r s : ℂ)) (Icc 0 T) :=
    Complex.continuous_ofReal.comp_continuousOn hr_cont
  intro t ht
  have heq : ((errFun u v t : ℝ) : ℂ) =
      (List.ofFn roots).foldl (fun acc lam ↦ intOp lam acc) (fun s ↦ (r s : ℂ)) t :=
    realPolyDiffOp_prod_eq_iterated_intOp roots hP hT herr_cd herr0 hr_cont herr_ode t ht
  have hnorm : |errFun u v t| = ‖((errFun u v t : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, heq, realTightConstBound_apply]
  have hmap : (List.ofFn roots).map Complex.re = List.ofFn (fun j ↦ (roots j).re) :=
    List.map_ofFn
  have hnorm_r : (fun s : ℝ ↦ ‖(r s : ℂ)‖) = fun s : ℝ ↦ |r s| := by
    ext s
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [← hmap, ← hnorm_r]
  exact norm_foldl_intOp_le_tightConstBound (List.ofFn roots) hT hrc_cont t ht

/-- Existential tight error bound for any monic real polynomial $P \in \mathbb{R}[X]$. -/
theorem exists_realTightConstBound_of_monic_real (P : ℝ[X]) (hP : P.Monic)
    {u v f r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, ContDiffAt ℝ P.natDegree u t)
    (hv : ∀ t ∈ Icc 0 T, ContDiffAt ℝ P.natDegree v t)
    (hic : ∀ k < P.natDegree, iteratedDeriv k u 0 = iteratedDeriv k v 0)
    (hr_cont : ContinuousOn r (Icc 0 T))
    (hv_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P v t = f t)
    (hu_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P u t = f t + r t) :
    ∃ roots : Fin P.natDegree → ℂ,
      P.map (algebraMap ℝ ℂ) = ∏ j : Fin P.natDegree, (X - C (roots j)) ∧
      ∀ t ∈ Icc 0 T, |errFun u v t| ≤ realTightConstBound roots r t := by
  obtain ⟨roots, hroots⟩ := exists_roots_of_monic_real P hP
  exact ⟨roots, hroots,
    abs_errFun_le_realTightConstBound roots hroots hT hu hv hic hr_cont hv_eq hu_eq⟩

/-! ### 2. Repaired Loose Semi-Stable Constant-Coefficient ODE Error Bound -/

/-- Number $Z$ of characteristic roots $\lambda_j$ with $\mathrm{Re}(\lambda_j) = 0$
(`eq:linear-ode-const-loose-bound`). -/
@[nolint defsWithUnderscore]
noncomputable def zeroRealPartCount {n : ℕ} (roots : Fin n → ℂ) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ (roots j).re = 0).card

/-- Defining formula for `zeroRealPartCount`. -/
theorem zeroRealPartCount_def {n : ℕ} (roots : Fin n → ℂ) :
    zeroRealPartCount roots = (Finset.univ.filter fun j : Fin n ↦ (roots j).re = 0).card := by
  rfl

/-- Pointwise evaluation of `zeroRealPartCount`. -/
@[simp, grind =]
theorem zeroRealPartCount_apply {n : ℕ} (roots : Fin n → ℂ) :
    zeroRealPartCount roots = (Finset.univ.filter fun j : Fin n ↦ (roots j).re = 0).card := by
  rfl

/-- The zero-real-part multiplicity satisfies $Z \le n$. -/
theorem zeroRealPartCount_le {n : ℕ} (roots : Fin n → ℂ) : zeroRealPartCount roots ≤ n := by
  rw [zeroRealPartCount_apply]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Loose semi-stable constant-coefficient prefactor
$C_{\lambda_{1:n}} = \frac{1}{Z!}
\prod_{\mathrm{Re}(\lambda_j) \ne 0} \frac{1}{-\mathrm{Re}(\lambda_j)}$
(`eq:linear-ode-const-loose-bound`, repaired for complex roots). -/
@[nolint defsWithUnderscore]
noncomputable def looseConstCoeff {n : ℕ} (roots : Fin n → ℂ) : ℝ :=
  ((zeroRealPartCount roots).factorial : ℝ)⁻¹ *
    ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (roots j).re ≠ 0), (-(roots j).re)⁻¹

/-- Defining formula for `looseConstCoeff`. -/
theorem looseConstCoeff_def {n : ℕ} (roots : Fin n → ℂ) :
    looseConstCoeff roots =
      ((zeroRealPartCount roots).factorial : ℝ)⁻¹ *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (roots j).re ≠ 0), (-(roots j).re)⁻¹ := by
  rfl

/-- Pointwise evaluation of `looseConstCoeff`. -/
@[simp, grind =]
theorem looseConstCoeff_apply {n : ℕ} (roots : Fin n → ℂ) :
    looseConstCoeff roots =
      ((zeroRealPartCount roots).factorial : ℝ)⁻¹ *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (roots j).re ≠ 0), (-(roots j).re)⁻¹ := by
  rfl

/-- Loose semi-stable constant-coefficient ODE error bound
$\mathcal{B}_{\mathrm{loose}}(t) = C_{\lambda_{1:n}} R_{\max} t^Z$
(`eq:linear-ode-const-loose-bound`). -/
@[nolint defsWithUnderscore]
noncomputable def looseConstBound {n : ℕ} (roots : Fin n → ℂ) (Rmax t : ℝ) : ℝ :=
  looseConstCoeff roots * Rmax * t ^ zeroRealPartCount roots

/-- Defining formula for `looseConstBound`. -/
theorem looseConstBound_def {n : ℕ} (roots : Fin n → ℂ) (Rmax : ℝ) :
    looseConstBound roots Rmax =
      fun (t : ℝ) ↦ looseConstCoeff roots * Rmax * t ^ zeroRealPartCount roots := by
  rfl

/-- Pointwise evaluation of `looseConstBound`. -/
@[simp, grind =]
theorem looseConstBound_apply {n : ℕ} (roots : Fin n → ℂ) (Rmax t : ℝ) :
    looseConstBound roots Rmax t = looseConstCoeff roots * Rmax * t ^ zeroRealPartCount roots := by
  rfl

/-- Nonnegativity of `looseConstCoeff` under semi-stability $\mathrm{Re}(\lambda_j) \le 0$. -/
theorem looseConstCoeff_nonneg {n : ℕ} {roots : Fin n → ℂ}
    (hsemi : ∀ j : Fin n, (roots j).re ≤ 0) :
    0 ≤ looseConstCoeff roots := by
  rw [looseConstCoeff_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  refine Finset.prod_nonneg fun j _ ↦ ?_
  exact inv_nonneg.mpr (neg_nonneg.mpr (hsemi j))

/-- Nonnegativity of `looseConstBound` for semi-stable systems, $R_{\max} \ge 0$, and $t \ge 0$. -/
theorem looseConstBound_nonneg {n : ℕ} {roots : Fin n → ℂ}
    (hsemi : ∀ j : Fin n, (roots j).re ≤ 0) {Rmax t : ℝ} (hR : 0 ≤ Rmax) (ht : 0 ≤ t) :
    0 ≤ looseConstBound roots Rmax t := by
  rw [looseConstBound_apply]
  exact mul_nonneg (mul_nonneg (looseConstCoeff_nonneg hsemi) hR) (pow_nonneg ht _)

/-- Exact action of $\mathcal{I}_0$ on monomials:
$\mathcal{I}_0(\tau \mapsto C \tau^k)(t) = \frac{C}{k + 1} t^{k + 1}$. -/
theorem realIntOp_zero_const_mul_pow (C : ℝ) (k : ℕ) (t : ℝ) :
    realIntOp 0 (fun tau ↦ C * tau ^ k) t = (C / (k + 1 : ℝ)) * t ^ (k + 1) := by
  rw [realIntOp_apply]
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  ring

/-- Upper bound for $\mathcal{I}_\mu$ ($\mu < 0$) on monomials for $C \ge 0$ and $t \ge 0$:
$\mathcal{I}_\mu(\tau \mapsto C \tau^k)(t) \le \frac{C}{-\mu} t^k$. -/
theorem realIntOp_neg_const_mul_pow_le {mu C t : ℝ} (hmu : mu < 0) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (k : ℕ) :
    realIntOp mu (fun tau ↦ C * tau ^ k) t ≤ (C / (-mu)) * t ^ k := by
  have hneg_mu : 0 < -mu := neg_pos.mpr hmu
  have hneg_mu_ne : -mu ≠ 0 := hneg_mu.ne'
  have hcont1 : ContinuousOn (fun tau : ℝ ↦ C * tau ^ k) (Icc 0 t) :=
    (continuous_const.mul (continuous_pow k)).continuousOn
  have hcont2 : ContinuousOn (fun _ : ℝ ↦ C * t ^ k) (Icc 0 t) := continuousOn_const
  have hle : ∀ tau ∈ Icc 0 t, C * tau ^ k ≤ C * t ^ k := fun tau htau ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htau.1 htau.2 k) hC
  have hmono : realIntOp mu (fun tau ↦ C * tau ^ k) t ≤ realIntOp mu (fun _ ↦ C * t ^ k) t :=
    realIntOp_mono_of_continuousOn mu hcont1 hcont2 hle (right_mem_Icc.mpr ht)
  have hconst_eval : realIntOp mu (fun _ ↦ C * t ^ k) t =
      (C * t ^ k) * ((1 - Real.exp (mu * t)) / (-mu)) := by
    have h1 : (fun _ : ℝ ↦ C * t ^ k) = fun _ : ℝ ↦ (C * t ^ k) * (1 : ℝ) := by
      ext _; ring
    rw [h1, realIntOp_const_mul, realIntOp_apply]
    simp only [mul_one]
    have hderiv : ∀ tau ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s : ℝ ↦ Real.exp (-mu * s) / (-mu)) (Real.exp (-mu * tau)) tau := by
      intro tau _
      have hlin : HasDerivAt (fun s : ℝ ↦ -mu * s) (-mu) tau := by
        simpa only [mul_one] using (hasDerivAt_id' tau).const_mul (-mu)
      have hexp := hlin.exp.div_const (-mu)
      convert hexp using 1
      exact (mul_div_cancel_right₀ (Real.exp (-mu * tau)) hneg_mu_ne).symm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
    simp only [mul_zero, Real.exp_zero]
    have hexp_cancel : Real.exp (mu * t) * Real.exp (-mu * t) = 1 := by
      rw [← Real.exp_add]
      have h0 : mu * t + -mu * t = 0 := by ring
      rw [h0, Real.exp_zero]
    calc
      (C * t ^ k) * (Real.exp (mu * t) * (Real.exp (-mu * t) / -mu - 1 / -mu))
        = (C * t ^ k) * ((Real.exp (mu * t) * Real.exp (-mu * t) - Real.exp (mu * t)) / -mu) := by
          ring
      _ = (C * t ^ k) * ((1 - Real.exp (mu * t)) / -mu) := by rw [hexp_cancel]
  have hfrac_le : (1 - Real.exp (mu * t)) / (-mu) ≤ (-mu)⁻¹ := by
    rw [inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ hneg_mu.le
    linarith [Real.exp_pos (mu * t)]
  calc
    realIntOp mu (fun tau ↦ C * tau ^ k) t
      ≤ realIntOp mu (fun _ ↦ C * t ^ k) t := hmono
    _ = (C * t ^ k) * ((1 - Real.exp (mu * t)) / (-mu)) := hconst_eval
    _ ≤ (C * t ^ k) * (-mu)⁻¹ :=
      mul_le_mul_of_nonneg_left hfrac_le (mul_nonneg hC (pow_nonneg ht k))
    _ = (C / (-mu)) * t ^ k := by ring

private noncomputable def listZeroCount (l : List ℝ) : ℕ :=
  (l.filter (fun mu ↦ decide (mu = 0))).length

private lemma length_filter_ofFn :
    ∀ (n : ℕ) (f : Fin n → ℝ) (p : ℝ → Bool),
      ((List.ofFn f).filter p).length = (Finset.univ.filter (fun j : Fin n ↦ p (f j) = true)).card
  | 0, _, _ => by simp
  | n + 1, f, p => by
    let f' : Fin n → ℝ := fun i ↦ f i.castSucc
    have hlist : List.ofFn f = List.ofFn f' ++ [f (Fin.last n)] := by
      simpa [f'] using List.ofFn_succ' f
    let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
    have huniv : (Finset.univ : Finset (Fin (n + 1))) =
        insert (Fin.last n) (Finset.univ.map emb) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk, true_iff]
      refine Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, trivial, rfl⟩) j
    rw [hlist, List.filter_append, List.length_append, length_filter_ofFn n f' p, huniv,
      Finset.filter_insert]
    have hnotmem : Fin.last n ∉ Finset.univ.map emb := by
      simp [emb, Fin.castSucc_ne_last]
    have hcard_map :
        ((Finset.univ.map emb).filter (fun j ↦ p (f j) = true)).card =
          (Finset.univ.filter (fun i : Fin n ↦ p (f' i) = true)).card := by
      rw [Finset.filter_map]
      simp [emb, f']
    by_cases hp : p (f (Fin.last n)) = true
    · simp [hp, Finset.card_insert_of_notMem, hnotmem, hcard_map, Nat.add_comm]
    · simp [hp, hcard_map]

private lemma prod_map_filter_ofFn :
    ∀ (n : ℕ) (f : Fin n → ℝ) (p : ℝ → Bool) (g : ℝ → ℝ),
      (((List.ofFn f).filter p).map g).prod =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ p (f j) = true), g (f j)
  | 0, _, _, _ => by simp
  | n + 1, f, p, g => by
    let f' : Fin n → ℝ := fun i ↦ f i.castSucc
    have hlist : List.ofFn f = List.ofFn f' ++ [f (Fin.last n)] := by
      simpa [f'] using List.ofFn_succ' f
    let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
    have huniv : (Finset.univ : Finset (Fin (n + 1))) =
        insert (Fin.last n) (Finset.univ.map emb) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk, true_iff]
      refine Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, trivial, rfl⟩) j
    rw [hlist, List.filter_append, List.map_append, List.prod_append,
      prod_map_filter_ofFn n f' p g, huniv, Finset.filter_insert]
    have hnotmem : Fin.last n ∉ Finset.univ.map emb := by
      simp [emb, Fin.castSucc_ne_last]
    have hprod_map :
        ∏ j ∈ (Finset.univ.map emb).filter (fun j ↦ p (f j) = true), g (f j) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ p (f' i) = true), g (f' i) := by
      rw [Finset.filter_map, Finset.prod_map]
      rfl
    by_cases hp : p (f (Fin.last n)) = true
    · simp [hp, Finset.prod_insert, hnotmem, hprod_map, mul_comm]
    · simp [hp, hprod_map]

private lemma foldl_realIntOp_const_mul_pow_le :
    ∀ (l : List ℝ), (∀ mu ∈ l, mu ≤ 0) →
      ∀ {C : ℝ} (k : ℕ) {t : ℝ}, 0 ≤ C → 0 ≤ t →
        l.foldl (fun acc mu ↦ realIntOp mu acc) (fun tau ↦ C * tau ^ k) t ≤
          ((k.factorial : ℝ) / ((k + listZeroCount l).factorial : ℝ)) *
            ((l.filter (fun mu ↦ decide (mu ≠ 0))).map (fun mu ↦ (-mu)⁻¹)).prod *
            C * t ^ (k + listZeroCount l)
  | [], _, C, k, t, _, _ => by
    have hfac : ((k.factorial : ℝ) / (k.factorial : ℝ)) = 1 :=
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    simp [listZeroCount, hfac]
  | mu :: tl, hl, C, k, t, hC, ht => by
    have hmu_le : mu ≤ 0 := hl mu (List.mem_cons_self ..)
    have htl_le : ∀ x ∈ tl, x ≤ 0 := fun x hx ↦ hl x (List.mem_cons_of_mem mu hx)
    rcases eq_or_lt_of_le hmu_le with rfl | hmu_lt
    · have hstep : realIntOp 0 (fun tau ↦ C * tau ^ k) =
          fun tau ↦ (C / (k + 1 : ℝ)) * tau ^ (k + 1) :=
        funext fun tau ↦ realIntOp_zero_const_mul_pow C k tau
      have hC' : 0 ≤ C / (k + 1 : ℝ) := div_nonneg hC (by positivity)
      have hz : listZeroCount (0 :: tl) = listZeroCount tl + 1 := by
        simp [listZeroCount, Nat.add_comm]
      have hfilt : ((0 :: tl).filter (fun x ↦ decide (x ≠ 0))) =
          tl.filter (fun x ↦ decide (x ≠ 0)) := by simp
      have hexp : k + 1 + listZeroCount tl = k + listZeroCount (0 :: tl) := by omega
      have hfac : ((k + 1).factorial : ℝ) / ((k + 1 + listZeroCount tl).factorial : ℝ) *
          (C / (k + 1 : ℝ)) =
          ((k.factorial : ℝ) / ((k + listZeroCount (0 :: tl)).factorial : ℝ)) * C := by
        rw [hexp, Nat.factorial_succ]
        push_cast
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]
      dsimp only [List.foldl_cons]
      rw [hstep]
      refine (foldl_realIntOp_const_mul_pow_le tl htl_le (k + 1) hC' ht).trans ?_
      rw [hfilt, hexp]
      have hmul_assoc :
          ((k + 1).factorial : ℝ) / ((k + listZeroCount (0 :: tl)).factorial : ℝ) *
            ((tl.filter (fun x ↦ decide (x ≠ 0))).map (fun x ↦ (-x)⁻¹)).prod *
            (C / (k + 1 : ℝ)) * t ^ (k + listZeroCount (0 :: tl)) =
          (((k + 1).factorial : ℝ) / ((k + 1 + listZeroCount tl).factorial : ℝ) *
            (C / (k + 1 : ℝ))) *
            ((tl.filter (fun x ↦ decide (x ≠ 0))).map (fun x ↦ (-x)⁻¹)).prod *
            t ^ (k + listZeroCount (0 :: tl)) := by
        rw [hexp]; ring
      rw [hmul_assoc, hfac]
      ring_nf
      exact le_rfl
    · have hmu_ne : mu ≠ 0 := hmu_lt.ne
      have hC' : 0 ≤ C / (-mu) := div_nonneg hC (neg_nonneg.mpr hmu_lt.le)
      have hcont1 : ContinuousOn (realIntOp mu (fun tau ↦ C * tau ^ k)) (Icc 0 t) :=
        continuousOn_realIntOp mu ht ((continuous_const.mul (continuous_pow k)).continuousOn)
      have hcont2 : ContinuousOn (fun tau ↦ (C / (-mu)) * tau ^ k) (Icc 0 t) :=
        (continuous_const.mul (continuous_pow k)).continuousOn
      have hstep_le : ∀ tau ∈ Icc 0 t,
          realIntOp mu (fun s ↦ C * s ^ k) tau ≤ (C / (-mu)) * tau ^ k := fun tau htau ↦
        realIntOp_neg_const_mul_pow_le hmu_lt hC htau.1 k
      have hmono := foldl_realIntOp_mono tl ht hcont1 hcont2 hstep_le t (right_mem_Icc.mpr ht)
      have hz : listZeroCount (mu :: tl) = listZeroCount tl := by
        simp [listZeroCount, hmu_ne]
      have hfilt : ((mu :: tl).filter (fun x ↦ decide (x ≠ 0))).map (fun x ↦ (-x)⁻¹) =
          (-mu)⁻¹ :: (tl.filter (fun x ↦ decide (x ≠ 0))).map (fun x ↦ (-x)⁻¹) := by
        simp [hmu_ne]
      dsimp only [List.foldl_cons]
      refine hmono.trans ?_
      refine (foldl_realIntOp_const_mul_pow_le tl htl_le k hC' ht).trans ?_
      rw [hz, hfilt, List.prod_cons]
      have halg : ((k.factorial : ℝ) / ((k + listZeroCount tl).factorial : ℝ)) *
          ((tl.filter (fun x ↦ decide (x ≠ 0))).map (fun x ↦ (-x)⁻¹)).prod *
          (C / (-mu)) * t ^ (k + listZeroCount tl) =
          ((k.factorial : ℝ) / ((k + listZeroCount tl).factorial : ℝ)) *
          ((-mu)⁻¹ * ((tl.filter (fun x ↦ decide (x ≠ 0))).map (fun x ↦ (-x)⁻¹)).prod) *
          C * t ^ (k + listZeroCount tl) := by
        ring
      rw [halg]

/-- Tight vs. loose constant-coefficient error bound comparison
(`eq:single-linear-ode-tight-and-loose`): for any semi-stable system ($\mathrm{Re}(\lambda_j) \le 0$
for all $j$) and continuous residual $r$ bounded by $\|r(\tau)\| \le R_{\max}$ on $[0, T]$,
$\mathcal{B}_{\mathrm{tight}}(t) \le \mathcal{B}_{\mathrm{loose}}(t)$ for all $t \in [0, T]$. -/
theorem tightConstBound_le_looseConstBound {n : ℕ} {roots : Fin n → ℂ}
    (hsemi : ∀ j : Fin n, (roots j).re ≤ 0) {r : ℝ → ℂ} {Rmax T : ℝ}
    (hR : 0 ≤ Rmax) (hT : 0 ≤ T) (hr_cont : ContinuousOn r (Icc 0 T))
    (hr_le : ∀ tau ∈ Icc 0 T, ‖r tau‖ ≤ Rmax) :
    ∀ t ∈ Icc 0 T, tightConstBound roots r t ≤ looseConstBound roots Rmax t := by
  let l : List ℝ := List.ofFn (fun j ↦ (roots j).re)
  have hl_semi : ∀ mu ∈ l, mu ≤ 0 := by
    intro mu hmu
    rcases List.mem_ofFn.mp hmu with ⟨j, rfl⟩
    exact hsemi j
  have hz_eq : listZeroCount l = zeroRealPartCount roots := by
    rw [listZeroCount, zeroRealPartCount_apply,
      length_filter_ofFn n (fun j ↦ (roots j).re) (fun mu ↦ decide (mu = 0))]
    simp
  have hprod_eq : ((l.filter (fun mu ↦ decide (mu ≠ 0))).map (fun mu ↦ (-mu)⁻¹)).prod =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (roots j).re ≠ 0), (-(roots j).re)⁻¹ := by
    rw [prod_map_filter_ofFn n (fun j ↦ (roots j).re) (fun mu ↦ decide (mu ≠ 0))
      (fun mu ↦ (-mu)⁻¹)]
    simp
  intro t ht
  rw [tightConstBound_apply, looseConstBound_apply, looseConstCoeff_apply]
  have hmono :
      l.foldl (fun acc mu ↦ realIntOp mu acc) (fun s ↦ ‖r s‖) t ≤
        l.foldl (fun acc mu ↦ realIntOp mu acc) (fun _ ↦ Rmax) t :=
    foldl_realIntOp_mono l hT (continuous_norm.comp_continuousOn hr_cont) continuousOn_const
      hr_le t ht
  have hconst_fn : (fun _ : ℝ ↦ Rmax) = fun tau : ℝ ↦ Rmax * tau ^ 0 := by
    ext _; simp
  refine hmono.trans ?_
  rw [hconst_fn]
  have hbound := foldl_realIntOp_const_mul_pow_le l hl_semi 0 hR ht.1
  simp only [Nat.factorial_zero, Nat.cast_one, one_div, zero_add] at hbound
  rw [hz_eq, hprod_eq] at hbound
  exact hbound

/-- Loose semi-stable constant-coefficient ODE error bound over $\mathbb{C}$
(`eq:linear-ode-const-loose-bound`). -/
theorem norm_errFun_le_looseConstBound {n : ℕ} {roots : Fin n → ℂ}
    (hsemi : ∀ j : Fin n, (roots j).re ≤ 0) {P : ℂ[X]}
    (hP : P = ∏ j : Fin n, (X - C (roots j)))
    {u v f r : ℝ → ℂ} {Rmax T : ℝ} (hR : 0 ≤ Rmax) (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n u t) (hv : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n v t)
    (hic : ∀ k < n, iteratedDeriv k u 0 = iteratedDeriv k v 0)
    (hr_cont : ContinuousOn r (Icc 0 T)) (hr_le : ∀ tau ∈ Icc 0 T, ‖r tau‖ ≤ Rmax)
    (hv_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.polyDiffOp P v t = f t)
    (hu_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.polyDiffOp P u t = f t + r t) :
    ∀ t ∈ Icc 0 T, ‖errFun u v t‖ ≤ looseConstBound roots Rmax t := fun t ht ↦
  (norm_errFun_le_tightConstBound roots hP hT hu hv hic hr_cont hv_eq hu_eq t ht).trans
    (tightConstBound_le_looseConstBound hsemi hR hT hr_cont hr_le t ht)

/-- Real-valued tight vs. loose bound comparison (`eq:single-linear-ode-tight-and-loose`). -/
theorem realTightConstBound_le_looseConstBound {n : ℕ} {roots : Fin n → ℂ}
    (hsemi : ∀ j : Fin n, (roots j).re ≤ 0) {r : ℝ → ℝ} {Rmax T : ℝ}
    (hR : 0 ≤ Rmax) (hT : 0 ≤ T) (hr_cont : ContinuousOn r (Icc 0 T))
    (hr_le : ∀ tau ∈ Icc 0 T, |r tau| ≤ Rmax) :
    ∀ t ∈ Icc 0 T, realTightConstBound roots r t ≤ looseConstBound roots Rmax t := by
  intro t ht
  rw [← realTightConstBound_ofReal]
  refine tightConstBound_le_looseConstBound hsemi hR hT
    (Complex.continuous_ofReal.comp_continuousOn hr_cont) ?_ t ht
  intro tau htau
  dsimp only [Function.comp_apply]
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hr_le tau htau

/-- Real-valued loose semi-stable constant-coefficient ODE error bound
(`eq:linear-ode-const-loose-bound`). -/
theorem abs_errFun_le_looseConstBound {n : ℕ} {roots : Fin n → ℂ}
    (hsemi : ∀ j : Fin n, (roots j).re ≤ 0) {P : ℝ[X]}
    (hP : P.map (algebraMap ℝ ℂ) = ∏ j : Fin n, (X - C (roots j)))
    {u v f r : ℝ → ℝ} {Rmax T : ℝ} (hR : 0 ≤ Rmax) (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n u t) (hv : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n v t)
    (hic : ∀ k < n, iteratedDeriv k u 0 = iteratedDeriv k v 0)
    (hr_cont : ContinuousOn r (Icc 0 T)) (hr_le : ∀ tau ∈ Icc 0 T, |r tau| ≤ Rmax)
    (hv_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P v t = f t)
    (hu_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P u t = f t + r t) :
    ∀ t ∈ Icc 0 T, |errFun u v t| ≤ looseConstBound roots Rmax t := fun t ht ↦
  (abs_errFun_le_realTightConstBound roots hP hT hu hv hic hr_cont hv_eq hu_eq t ht).trans
    (realTightConstBound_le_looseConstBound hsemi hR hT hr_cont hr_le t ht)

/-- Existential loose error bound for any monic semi-stable complex polynomial $P \in \mathbb{C}[X]$
(`eq:linear-ode-const-loose-bound`, `alg:single-linear-ode-constant-coeff-loose`). -/
theorem exists_looseConstBound_of_monic_complex (P : ℂ[X]) (hP : P.Monic)
    (hsemi : ∀ z ∈ P.roots, z.re ≤ 0)
    {u v f r : ℝ → ℂ} {Rmax T : ℝ} (hR : 0 ≤ Rmax) (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, ContDiffAt ℝ P.natDegree u t)
    (hv : ∀ t ∈ Icc 0 T, ContDiffAt ℝ P.natDegree v t)
    (hic : ∀ k < P.natDegree, iteratedDeriv k u 0 = iteratedDeriv k v 0)
    (hr_cont : ContinuousOn r (Icc 0 T)) (hr_le : ∀ tau ∈ Icc 0 T, ‖r tau‖ ≤ Rmax)
    (hv_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.polyDiffOp P v t = f t)
    (hu_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.polyDiffOp P u t = f t + r t) :
    ∃ roots : Fin P.natDegree → ℂ,
      P = ∏ j : Fin P.natDegree, (X - C (roots j)) ∧
      ∀ t ∈ Icc 0 T, ‖errFun u v t‖ ≤ looseConstBound roots Rmax t := by
  obtain ⟨roots, hroots⟩ := exists_roots_of_monic_complex P hP
  have hroots_semi : ∀ j : Fin P.natDegree, (roots j).re ≤ 0 := by
    intro j
    refine hsemi (roots j) ((mem_roots hP.ne_zero).mpr ?_)
    rw [IsRoot.def, hroots, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  exact ⟨roots, hroots,
    norm_errFun_le_looseConstBound hroots_semi hroots hR hT hu hv hic hr_cont hr_le hv_eq hu_eq⟩

/-- Existential loose error bound for any monic semi-stable real polynomial $P \in \mathbb{R}[X]$
(`eq:linear-ode-const-loose-bound`, `alg:single-linear-ode-constant-coeff-loose`). -/
theorem exists_looseConstBound_of_monic_real (P : ℝ[X]) (hP : P.Monic)
    (hsemi : ∀ z ∈ (P.map (algebraMap ℝ ℂ)).roots, z.re ≤ 0)
    {u v f r : ℝ → ℝ} {Rmax T : ℝ} (hR : 0 ≤ Rmax) (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, ContDiffAt ℝ P.natDegree u t)
    (hv : ∀ t ∈ Icc 0 T, ContDiffAt ℝ P.natDegree v t)
    (hic : ∀ k < P.natDegree, iteratedDeriv k u 0 = iteratedDeriv k v 0)
    (hr_cont : ContinuousOn r (Icc 0 T)) (hr_le : ∀ tau ∈ Icc 0 T, |r tau| ≤ Rmax)
    (hv_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P v t = f t)
    (hu_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P u t = f t + r t) :
    ∃ roots : Fin P.natDegree → ℂ,
      P.map (algebraMap ℝ ℂ) = ∏ j : Fin P.natDegree, (X - C (roots j)) ∧
      ∀ t ∈ Icc 0 T, |errFun u v t| ≤ looseConstBound roots Rmax t := by
  obtain ⟨roots, hroots⟩ := exists_roots_of_monic_real P hP
  have hroots_semi : ∀ j : Fin P.natDegree, (roots j).re ≤ 0 := by
    intro j
    refine hsemi (roots j) ((mem_roots (hP.map (algebraMap ℝ ℂ)).ne_zero).mpr ?_)
    rw [IsRoot.def, hroots, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  exact ⟨roots, hroots,
    abs_errFun_le_looseConstBound hroots_semi hroots hR hT hu hv hic hr_cont hr_le hv_eq hu_eq⟩

/-- Complex loose constant-coefficient ODE error bound instantiated with the exact supremum
residual $R_{\max} := \sup_{\tau \in [0, T]} \|r(\tau)\|$ (`ms.tex:243`). -/
theorem norm_errFun_le_looseConstBound_sSup {n : ℕ} {roots : Fin n → ℂ}
    (hsemi : ∀ j : Fin n, (roots j).re ≤ 0) {P : ℂ[X]}
    (hP : P = ∏ j : Fin n, (X - C (roots j)))
    {u v f r : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n u t) (hv : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n v t)
    (hic : ∀ k < n, iteratedDeriv k u 0 = iteratedDeriv k v 0)
    (hr_cont : ContinuousOn r (Icc 0 T))
    (hv_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.polyDiffOp P v t = f t)
    (hu_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.polyDiffOp P u t = f t + r t) :
    ∀ t ∈ Icc 0 T,
      ‖errFun u v t‖ ≤ looseConstBound roots (sSup ((fun tau ↦ ‖r tau‖) '' Icc 0 T)) t := by
  have hbdd : BddAbove ((fun tau ↦ ‖r tau‖) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn hr_cont)).bddAbove
  have hr_le : ∀ tau ∈ Icc 0 T, ‖r tau‖ ≤ sSup ((fun tau ↦ ‖r tau‖) '' Icc 0 T) :=
    fun tau htau ↦ le_csSup hbdd (mem_image_of_mem _ htau)
  have hR : 0 ≤ sSup ((fun tau ↦ ‖r tau‖) '' Icc 0 T) :=
    (norm_nonneg (r 0)).trans (hr_le 0 (left_mem_Icc.mpr hT))
  exact norm_errFun_le_looseConstBound hsemi hP hR hT hu hv hic hr_cont hr_le hv_eq hu_eq

/-- Real-valued loose constant-coefficient ODE error bound instantiated with the exact supremum
residual $R_{\max} := \sup_{\tau \in [0, T]} |r(\tau)|$ (`ms.tex:243`). -/
theorem abs_errFun_le_looseConstBound_sSup {n : ℕ} {roots : Fin n → ℂ}
    (hsemi : ∀ j : Fin n, (roots j).re ≤ 0) {P : ℝ[X]}
    (hP : P.map (algebraMap ℝ ℂ) = ∏ j : Fin n, (X - C (roots j)))
    {u v f r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n u t) (hv : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n v t)
    (hic : ∀ k < n, iteratedDeriv k u 0 = iteratedDeriv k v 0)
    (hr_cont : ContinuousOn r (Icc 0 T))
    (hv_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P v t = f t)
    (hu_eq : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P u t = f t + r t) :
    ∀ t ∈ Icc 0 T,
      |errFun u v t| ≤ looseConstBound roots (sSup ((fun tau ↦ |r tau|) '' Icc 0 T)) t := by
  have hbdd : BddAbove ((fun tau ↦ |r tau|) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hr_cont)).bddAbove
  have hr_le : ∀ tau ∈ Icc 0 T, |r tau| ≤ sSup ((fun tau ↦ |r tau|) '' Icc 0 T) :=
    fun tau htau ↦ le_csSup hbdd (mem_image_of_mem _ htau)
  have hR : 0 ≤ sSup ((fun tau ↦ |r tau|) '' Icc 0 T) :=
    (abs_nonneg (r 0)).trans (hr_le 0 (left_mem_Icc.mpr hT))
  exact abs_errFun_le_looseConstBound hsemi hP hR hT hu hv hic hr_cont hr_le hv_eq hu_eq

/-! ### 3. Cumulative Trapezoidal & Conservative Modified-Trapezoidal Quadrature -/

/-- Cumulative trapezoidal quadrature $\mathrm{CumTrap}(\{y_k\}_{k=0}^K, \{t_k\}_{k=0}^K)$ at
grid index $k \in \{0, \dots, K\}$ (`alg:single-linear-ode-constant-coeff-tight`). -/
@[nolint defsWithUnderscore]
noncomputable def cumTrap {K : ℕ} (t y : Fin (K + 1) → ℝ) (k : Fin (K + 1)) : ℝ :=
  ∑ i : Fin K, if (i : ℕ) < (k : ℕ) then
    ((y i.castSucc + y i.succ) / 2) * (t i.succ - t i.castSucc)
  else 0

/-- Function-level defining formula for `cumTrap`. -/
theorem cumTrap_def {K : ℕ} (t y : Fin (K + 1) → ℝ) :
    cumTrap t y = fun (k : Fin (K + 1)) ↦
      ∑ i : Fin K, if (i : ℕ) < (k : ℕ) then
        ((y i.castSucc + y i.succ) / 2) * (t i.succ - t i.castSucc)
      else 0 := by
  rfl

/-- Pointwise evaluation of `cumTrap`. -/
@[simp, grind =]
theorem cumTrap_apply {K : ℕ} (t y : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    cumTrap t y k =
      ∑ i : Fin K, if (i : ℕ) < (k : ℕ) then
        ((y i.castSucc + y i.succ) / 2) * (t i.succ - t i.castSucc)
      else 0 := by
  rfl

/-- Cumulative trapezoidal quadrature vanishes at the initial grid index $k = 0$. -/
theorem cumTrap_zero {K : ℕ} (t y : Fin (K + 1) → ℝ) : cumTrap t y 0 = 0 := by
  simp [cumTrap_apply]

/-- One-step trapezoidal recurrence from grid index $i$ to $i + 1$. -/
theorem cumTrap_succ {K : ℕ} (t y : Fin (K + 1) → ℝ) (i : Fin K) :
    cumTrap t y i.succ =
      cumTrap t y i.castSucc + ((y i.castSucc + y i.succ) / 2) * (t i.succ - t i.castSucc) := by
  rw [cumTrap_apply, cumTrap_apply]
  have hsplit : ∀ j : Fin K,
      (if (j : ℕ) < (i.succ : ℕ) then
        ((y j.castSucc + y j.succ) / 2) * (t j.succ - t j.castSucc) else 0) =
      (if (j : ℕ) < (i.castSucc : ℕ) then
        ((y j.castSucc + y j.succ) / 2) * (t j.succ - t j.castSucc) else 0) +
      (if j = i then
        ((y j.castSucc + y j.succ) / 2) * (t j.succ - t j.castSucc) else 0) := by
    intro j
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    rcases lt_trichotomy (j : ℕ) (i : ℕ) with hlt | heq | hgt
    · have h1 : (j : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_lt hlt
      have hne : (j : ℕ) ≠ (i : ℕ) := Nat.ne_of_lt hlt
      simp [hlt, h1, hne]
    · simp [heq]
    · have h1 : ¬ ((j : ℕ) < (i : ℕ) + 1) := by omega
      have h2 : ¬ ((j : ℕ) < (i : ℕ)) := by omega
      have hne : (j : ℕ) ≠ (i : ℕ) := by omega
      simp [h1, h2, hne]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

/-- Nonnegativity of cumulative trapezoidal quadrature for monotone grid points and nonnegative
nodal values. -/
theorem cumTrap_nonneg {K : ℕ} {t y : Fin (K + 1) → ℝ}
    (ht : Monotone t) (hy : ∀ k : Fin (K + 1), 0 ≤ y k) (k : Fin (K + 1)) :
    0 ≤ cumTrap t y k := by
  rw [cumTrap_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · refine mul_nonneg ?_ (sub_nonneg.mpr (ht (Fin.castSucc_le_succ i)))
    have hsum := add_nonneg (hy i.castSucc) (hy i.succ)
    linarith
  · exact le_rfl

/-- Monotonicity of cumulative trapezoidal quadrature in nodal values on monotone grids. -/
theorem cumTrap_mono {K : ℕ} {t y₁ y₂ : Fin (K + 1) → ℝ}
    (ht : Monotone t) (hle : ∀ k : Fin (K + 1), y₁ k ≤ y₂ k) (k : Fin (K + 1)) :
    cumTrap t y₁ k ≤ cumTrap t y₂ k := by
  rw [cumTrap_apply, cumTrap_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs
  · refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (ht (Fin.castSucc_le_succ i)))
    linarith [hle i.castSucc, hle i.succ]
  · exact le_rfl

/-- Bridge between one step of `cumTrap` on nodal function evaluations and
`intervalIntegral.trapezoidalRule`. -/
theorem cumTrap_succ_eq_trapezoidalRule {K : ℕ} (t : Fin (K + 1) → ℝ) (f : ℝ → ℝ) (i : Fin K) :
    ((f (t i.castSucc) + f (t i.succ)) / 2) * (t i.succ - t i.castSucc) =
      intervalIntegral.trapezoidalRule f (t i.castSucc) (t i.succ) := by
  rw [intervalIntegral.trapezoidalRule_def]
  ring

/-- On a uniform grid `t k := intervalIntegral.trapezoidalNode a b K k`, full cumulative
trapezoidal quadrature at `Fin.last K` equals `intervalIntegral.compositeTrapezoidal f a b K`. -/
theorem cumTrap_uniform_eq_compositeTrapezoidal (K : ℕ) (a b : ℝ) (f : ℝ → ℝ) :
    let t : Fin (K + 1) → ℝ := fun k ↦ intervalIntegral.trapezoidalNode a b K k
    cumTrap t (fun k ↦ f (t k)) (Fin.last K) = intervalIntegral.compositeTrapezoidal f a b K := by
  intro t
  rw [cumTrap_apply, intervalIntegral.compositeTrapezoidal_def]
  have hsum :
      (∑ i : Fin K,
        if (i : ℕ) < (Fin.last K : ℕ) then
          ((f (t i.castSucc) + f (t i.succ)) / 2) * (t i.succ - t i.castSucc)
        else 0) =
      ∑ i : Fin K,
        intervalIntegral.trapezoidalRule f
          (intervalIntegral.trapezoidalNode a b K i)
          (intervalIntegral.trapezoidalNode a b K ((i : ℕ) + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_last, i.isLt, ↓reduceIte]
    exact cumTrap_succ_eq_trapezoidalRule t f i
  rw [hsum, Fin.sum_univ_eq_sum_range
    (fun k ↦ intervalIntegral.trapezoidalRule f
      (intervalIntegral.trapezoidalNode a b K k)
      (intervalIntegral.trapezoidalNode a b K (k + 1)))]

/-- Modified nodal value taking the maximum of $y_k$ and its valid adjacent grid values
$y_{k-1}$ ($k > 0$) and $y_{k+1}$ ($k < K$) for the conservative trapezoidal rule
(Section 5.1.1). -/
@[nolint defsWithUnderscore]
def adjMax {K : ℕ} (y : Fin (K + 1) → ℝ) (k : Fin (K + 1)) : ℝ :=
  let leftVal : ℝ := if h : 0 < (k : ℕ) then y ⟨(k : ℕ) - 1, by omega⟩ else y k
  let rightVal : ℝ := if h : (k : ℕ) < K then y ⟨(k : ℕ) + 1, by omega⟩ else y k
  max (y k) (max leftVal rightVal)

/-- Function-level defining formula for `adjMax`. -/
theorem adjMax_def {K : ℕ} (y : Fin (K + 1) → ℝ) :
    adjMax y = fun (k : Fin (K + 1)) ↦
      let leftVal : ℝ := if h : 0 < (k : ℕ) then y ⟨(k : ℕ) - 1, by omega⟩ else y k
      let rightVal : ℝ := if h : (k : ℕ) < K then y ⟨(k : ℕ) + 1, by omega⟩ else y k
      max (y k) (max leftVal rightVal) := by
  rfl

/-- Pointwise evaluation of `adjMax`. -/
@[simp, grind =]
theorem adjMax_apply {K : ℕ} (y : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    adjMax y k =
      let leftVal : ℝ := if h : 0 < (k : ℕ) then y ⟨(k : ℕ) - 1, by omega⟩ else y k
      let rightVal : ℝ := if h : (k : ℕ) < K then y ⟨(k : ℕ) + 1, by omega⟩ else y k
      max (y k) (max leftVal rightVal) := by
  rfl

/-- Every nodal value is bounded above by its adjacent-node maximum `adjMax y k`. -/
theorem le_adjMax {K : ℕ} (y : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    y k ≤ adjMax y k := by
  rw [adjMax_apply]
  exact le_max_left _ _

/-- When $k > 0$, the left neighbor $y_{k-1}$ is bounded above by `adjMax y k`. -/
theorem adjMax_left_le {K : ℕ} (y : Fin (K + 1) → ℝ) {k : Fin (K + 1)} (hk : 0 < (k : ℕ)) :
    y ⟨(k : ℕ) - 1, by omega⟩ ≤ adjMax y k := by
  rw [adjMax_apply]
  dsimp only
  split_ifs <;> exact (le_max_left _ _).trans (le_max_right _ _)

/-- When $k < K$, the right neighbor $y_{k+1}$ is bounded above by `adjMax y k`. -/
theorem adjMax_right_le {K : ℕ} (y : Fin (K + 1) → ℝ) {k : Fin (K + 1)} (hk : (k : ℕ) < K) :
    y ⟨(k : ℕ) + 1, by omega⟩ ≤ adjMax y k := by
  rw [adjMax_apply]
  dsimp only
  split_ifs <;> exact (le_max_right _ _).trans (le_max_right _ _)

/-- Conservative adjacent-node maximization dominates standard cumulative trapezoidal quadrature
on any monotone grid (Section 5.1.1). -/
theorem cumTrap_le_cumTrap_adjMax {K : ℕ} {t : Fin (K + 1) → ℝ} (ht : Monotone t)
    (y : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    cumTrap t y k ≤ cumTrap t (adjMax y) k :=
  cumTrap_mono ht (fun j ↦ le_adjMax y j) k

/-- Discrete trapezoidal approximation to $\mathcal{I}_\mu y(t_k)$ on grid nodes
$\{t_j\}_{j=0}^K$ (`alg:single-linear-ode-constant-coeff-tight`). -/
@[nolint defsWithUnderscore]
noncomputable def trapRealIntOp {K : ℕ} (mu : ℝ) (t y : Fin (K + 1) → ℝ)
    (k : Fin (K + 1)) : ℝ :=
  Real.exp (mu * t k) * cumTrap t (fun j ↦ Real.exp (-mu * t j) * y j) k

/-- Function-level defining formula for `trapRealIntOp`. -/
theorem trapRealIntOp_def {K : ℕ} (mu : ℝ) (t y : Fin (K + 1) → ℝ) :
    trapRealIntOp mu t y = fun (k : Fin (K + 1)) ↦
      Real.exp (mu * t k) * cumTrap t (fun j ↦ Real.exp (-mu * t j) * y j) k := by
  rfl

/-- Pointwise evaluation of `trapRealIntOp`. -/
@[simp, grind =]
theorem trapRealIntOp_apply {K : ℕ} (mu : ℝ) (t y : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    trapRealIntOp mu t y k =
      Real.exp (mu * t k) * cumTrap t (fun j ↦ Real.exp (-mu * t j) * y j) k := by
  rfl

/-- Monotonicity of `trapRealIntOp` in nodal values on monotone grids. -/
theorem trapRealIntOp_mono {K : ℕ} (mu : ℝ) {t y₁ y₂ : Fin (K + 1) → ℝ}
    (ht : Monotone t) (hle : ∀ j : Fin (K + 1), y₁ j ≤ y₂ j) (k : Fin (K + 1)) :
    trapRealIntOp mu t y₁ k ≤ trapRealIntOp mu t y₂ k := by
  rw [trapRealIntOp_apply, trapRealIntOp_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact cumTrap_mono ht (fun j ↦ mul_le_mul_of_nonneg_left (hle j) (Real.exp_pos _).le) k

/-- Discrete Algorithm 2 tight constant-coefficient bound on grid nodes $\{t_k\}_{k=0}^K$
(`alg:single-linear-ode-constant-coeff-tight`). -/
@[nolint defsWithUnderscore]
noncomputable def tightConstBoundTrap {n K : ℕ} (roots : Fin n → ℂ)
    (t r : Fin (K + 1) → ℝ) (k : Fin (K + 1)) : ℝ :=
  (List.ofFn (fun j ↦ (roots j).re)).foldl (fun acc mu ↦ trapRealIntOp mu t acc)
    (fun j ↦ |r j|) k

/-- Function-level defining formula for `tightConstBoundTrap`. -/
theorem tightConstBoundTrap_def {n K : ℕ} (roots : Fin n → ℂ) (t r : Fin (K + 1) → ℝ) :
    tightConstBoundTrap roots t r = fun (k : Fin (K + 1)) ↦
      (List.ofFn (fun j ↦ (roots j).re)).foldl (fun acc mu ↦ trapRealIntOp mu t acc)
        (fun j ↦ |r j|) k := by
  rfl

/-- Pointwise evaluation of `tightConstBoundTrap`. -/
@[simp, grind =]
theorem tightConstBoundTrap_apply {n K : ℕ} (roots : Fin n → ℂ) (t r : Fin (K + 1) → ℝ)
    (k : Fin (K + 1)) :
    tightConstBoundTrap roots t r k =
      (List.ofFn (fun j ↦ (roots j).re)).foldl (fun acc mu ↦ trapRealIntOp mu t acc)
        (fun j ↦ |r j|) k := by
  rfl

private lemma adjMax_mono {K : ℕ} {y₁ y₂ : Fin (K + 1) → ℝ}
    (hle : ∀ j : Fin (K + 1), y₁ j ≤ y₂ j) (k : Fin (K + 1)) :
    adjMax y₁ k ≤ adjMax y₂ k := by
  rw [adjMax_apply, adjMax_apply]
  dsimp only
  refine max_le_max (hle k) (max_le_max ?_ ?_)
  · split_ifs <;> exact hle _
  · split_ifs <;> exact hle _

/-- Conservative modified-trapezoidal discrete operator applying `adjMax` to the weighted
`CumTrap` integrand $y_j = e^{-\mu t_j} \mathcal{B}(t_j)$ (`ms.tex:304, 317-318`). -/
@[nolint defsWithUnderscore]
noncomputable def trapAdjMaxRealIntOp {K : ℕ} (mu : ℝ) (t y : Fin (K + 1) → ℝ)
    (k : Fin (K + 1)) : ℝ :=
  Real.exp (mu * t k) * cumTrap t (adjMax (fun j ↦ Real.exp (-mu * t j) * y j)) k

/-- Function-level defining formula for `trapAdjMaxRealIntOp`. -/
theorem trapAdjMaxRealIntOp_def {K : ℕ} (mu : ℝ) (t y : Fin (K + 1) → ℝ) :
    trapAdjMaxRealIntOp mu t y = fun (k : Fin (K + 1)) ↦
      Real.exp (mu * t k) * cumTrap t (adjMax (fun j ↦ Real.exp (-mu * t j) * y j)) k := by
  rfl

/-- Pointwise evaluation of `trapAdjMaxRealIntOp`. -/
@[simp, grind =]
theorem trapAdjMaxRealIntOp_apply {K : ℕ} (mu : ℝ) (t y : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    trapAdjMaxRealIntOp mu t y k =
      Real.exp (mu * t k) * cumTrap t (adjMax (fun j ↦ Real.exp (-mu * t j) * y j)) k := by
  rfl

/-- Monotonicity of `trapAdjMaxRealIntOp` in nodal values on monotone grids. -/
theorem trapAdjMaxRealIntOp_mono {K : ℕ} (mu : ℝ) {t y₁ y₂ : Fin (K + 1) → ℝ}
    (ht : Monotone t) (hle : ∀ j : Fin (K + 1), y₁ j ≤ y₂ j) (k : Fin (K + 1)) :
    trapAdjMaxRealIntOp mu t y₁ k ≤ trapAdjMaxRealIntOp mu t y₂ k := by
  rw [trapAdjMaxRealIntOp_apply, trapAdjMaxRealIntOp_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine cumTrap_mono ht (fun j ↦ adjMax_mono (fun m ↦ ?_) j) k
  exact mul_le_mul_of_nonneg_left (hle m) (Real.exp_pos _).le

/-- Conservative adjacent-maximum discrete Algorithm 2 tight bound on grid nodes $\{t_k\}_{k=0}^K$
(`ms.tex:304, 315-319`), applying `adjMax` to the weighted `CumTrap` integrand at each stage. -/
@[nolint defsWithUnderscore]
noncomputable def tightConstBoundTrapAdjMax {n K : ℕ} (roots : Fin n → ℂ)
    (t r : Fin (K + 1) → ℝ) (k : Fin (K + 1)) : ℝ :=
  (List.ofFn (fun j ↦ (roots j).re)).foldl (fun acc mu ↦ trapAdjMaxRealIntOp mu t acc)
    (fun j ↦ |r j|) k

/-- Function-level defining formula for `tightConstBoundTrapAdjMax`. -/
theorem tightConstBoundTrapAdjMax_def {n K : ℕ} (roots : Fin n → ℂ) (t r : Fin (K + 1) → ℝ) :
    tightConstBoundTrapAdjMax roots t r = fun (k : Fin (K + 1)) ↦
      (List.ofFn (fun j ↦ (roots j).re)).foldl (fun acc mu ↦ trapAdjMaxRealIntOp mu t acc)
        (fun j ↦ |r j|) k := by
  rfl

/-- Pointwise evaluation of `tightConstBoundTrapAdjMax`. -/
@[simp, grind =]
theorem tightConstBoundTrapAdjMax_apply {n K : ℕ} (roots : Fin n → ℂ) (t r : Fin (K + 1) → ℝ)
    (k : Fin (K + 1)) :
    tightConstBoundTrapAdjMax roots t r k =
      (List.ofFn (fun j ↦ (roots j).re)).foldl (fun acc mu ↦ trapAdjMaxRealIntOp mu t acc)
        (fun j ↦ |r j|) k := by
  rfl

private lemma foldl_trapRealIntOp_le_adjMax :
    ∀ (l : List ℝ) {K : ℕ} {t y₁ y₂ : Fin (K + 1) → ℝ},
      Monotone t → (∀ j : Fin (K + 1), y₁ j ≤ y₂ j) →
      ∀ k : Fin (K + 1),
        l.foldl (fun acc mu ↦ trapRealIntOp mu t acc) y₁ k ≤
          l.foldl (fun acc mu ↦ trapAdjMaxRealIntOp mu t acc) y₂ k
  | [], _, _, _, _, _, hle, k => hle k
  | mu :: tl, _, t, y₁, y₂, ht, hle, k => by
    refine foldl_trapRealIntOp_le_adjMax tl ht (fun j ↦ ?_) k
    have h1 : trapRealIntOp mu t y₁ j ≤ trapRealIntOp mu t y₂ j :=
      trapRealIntOp_mono mu ht hle j
    have h2 : trapRealIntOp mu t y₂ j ≤ trapAdjMaxRealIntOp mu t y₂ j := by
      rw [trapRealIntOp_apply, trapAdjMaxRealIntOp_apply]
      exact mul_le_mul_of_nonneg_left (cumTrap_le_cumTrap_adjMax ht _ j) (Real.exp_pos _).le
    exact h1.trans h2

/-- Across all $n$ iterated trapezoidal stages of Algorithm 2, the conservative adjacent-maximum
modification dominates the standard cumulative trapezoidal iterate (`ms.tex:304, 315-319`). -/
theorem tightConstBoundTrap_le_tightConstBoundTrapAdjMax {n K : ℕ} (roots : Fin n → ℂ)
    {t : Fin (K + 1) → ℝ} (ht : Monotone t) (r : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    tightConstBoundTrap roots t r k ≤ tightConstBoundTrapAdjMax roots t r k := by
  rw [tightConstBoundTrap_apply, tightConstBoundTrapAdjMax_apply]
  exact foldl_trapRealIntOp_le_adjMax _ ht (fun _ ↦ le_rfl) k

/-- Quantitative $O(K^{-2})$ trapezoidal quadrature error bound comparing `trapRealIntOp` at
`Fin.last K` on uniform nodes in $[0, T]$ against `realIntOp mu psi T` for $C^2$ integrands
via Mathlib's `trapezoidal_error_le_of_c2`. -/
theorem abs_trapRealIntOp_sub_realIntOp_le {mu T M : ℝ} {K : ℕ} (hT : 0 ≤ T) (hK : 0 < K)
    {psi : ℝ → ℝ}
    (hg_c2 : ContDiffOn ℝ 2 (fun tau ↦ Real.exp (-mu * tau) * psi tau) (Icc 0 T))
    (hM : ∀ tau ∈ Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ Real.exp (-mu * s) * psi s) (Icc 0 T) tau| ≤ M) :
    let t : Fin (K + 1) → ℝ := fun k ↦ intervalIntegral.trapezoidalNode 0 T K k
    |trapRealIntOp mu t (fun j ↦ psi (t j)) (Fin.last K) - realIntOp mu psi T| ≤
      Real.exp (mu * T) * (T ^ 3 * M / (12 * (K : ℝ) ^ 2)) := by
  intro t
  let g : ℝ → ℝ := fun tau ↦ Real.exp (-mu * tau) * psi tau
  have ht_last : t (Fin.last K) = T := intervalIntegral.trapezoidalNode_self 0 T hK.ne'
  have htrap_eq : trapRealIntOp mu t (fun j ↦ psi (t j)) (Fin.last K) =
      Real.exp (mu * T) * trapezoidal_integral g K 0 T := by
    rw [trapRealIntOp_apply, ht_last,
      cumTrap_uniform_eq_compositeTrapezoidal K 0 T g,
      intervalIntegral.compositeTrapezoidal_eq_trapezoidal_integral g 0 T hK]
  have hdiff : trapRealIntOp mu t (fun j ↦ psi (t j)) (Fin.last K) - realIntOp mu psi T =
      Real.exp (mu * T) * trapezoidal_error g K 0 T := by
    rw [htrap_eq, realIntOp_apply, trapezoidal_error]
    dsimp only [g]
    ring
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (left_mem_Icc.mpr hT))
  have hg_c2' : ContDiffOn ℝ 2 g [[(0 : ℝ), T]] := by
    rwa [uIcc_of_le hT]
  have hfpp : ∀ x, |iteratedDerivWithin 2 g [[(0 : ℝ), T]] x| ≤ M := by
    intro x
    rw [uIcc_of_le hT]
    by_cases hx : x ∈ Icc 0 T
    · exact hM x hx
    · have hnot : x ∉ closure (Icc (0 : ℝ) T) := by rwa [isClosed_Icc.closure_eq]
      have hzero : iteratedDerivWithin 2 g (Icc 0 T) x = 0 := by
        rw [iteratedDerivWithin_succ]
        exact derivWithin_zero_of_notMem_closure hnot
      rw [hzero, abs_zero]
      exact hM0
  have herr := trapezoidal_error_le_of_c2 hg_c2' hfpp hK
  rw [abs_of_nonneg (sub_nonneg.mpr hT), sub_zero] at herr
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left herr (Real.exp_pos _).le

/-! ### 4. Variable-Coefficient First-Order Linear ODE Bound (Section 5.1.2) -/

/-- Variable-coefficient first-order integrating-factor operator
$\mathcal{I}_{a_0} \psi(t) := \exp(-\int_0^t a_0(s)\, ds)
\int_0^t \exp(\int_0^\tau a_0(s)\, ds) \psi(\tau)\, d\tau$
defined via `ODE.forwardIntegratingFactor` to invert $\phi' + a_0 \phi = \psi$ with $\phi(0) = 0$
(Section 5.1.2). -/
@[nolint defsWithUnderscore]
noncomputable def varFirstOrderIntOp (a₀ psi : ℝ → ℝ) (t : ℝ) : ℝ :=
  ODE.forwardIntegratingFactor 0 (fun s ↦ -a₀ s) psi 0 t

/-- Definitional identification of `varFirstOrderIntOp` with `ODE.forwardIntegratingFactor`. -/
theorem varFirstOrderIntOp_eq_forwardIntegratingFactor (a₀ psi : ℝ → ℝ) (t : ℝ) :
    varFirstOrderIntOp a₀ psi t = ODE.forwardIntegratingFactor 0 (fun s ↦ -a₀ s) psi 0 t := by
  rfl

/-- Function-level defining formula for `varFirstOrderIntOp`. -/
theorem varFirstOrderIntOp_def (a₀ psi : ℝ → ℝ) :
    varFirstOrderIntOp a₀ psi = fun (t : ℝ) ↦
      ODE.forwardIntegratingFactor 0 (fun s ↦ -a₀ s) psi 0 t := by
  rfl

/-- Evaluation of `varFirstOrderIntOp` at $t = 0$ vanishes. -/
theorem varFirstOrderIntOp_zero_pt (a₀ psi : ℝ → ℝ) :
    varFirstOrderIntOp a₀ psi 0 = 0 :=
  ODE.forwardIntegratingFactor_init 0 (fun s ↦ -a₀ s) psi 0

/-- Unconditional absolute-value bound for the variable-coefficient first-order integrating-factor
operator: $|\mathcal{I}_{a_0} \psi(t)| \le \mathcal{I}_{a_0}(|\psi|)(t)$ for all $a_0, \psi$ and
$t \ge 0$. -/
theorem abs_varFirstOrderIntOp_le (a₀ psi : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |varFirstOrderIntOp a₀ psi t| ≤ varFirstOrderIntOp a₀ (fun tau ↦ |psi tau|) t := by
  rw [varFirstOrderIntOp_eq_forwardIntegratingFactor,
    varFirstOrderIntOp_eq_forwardIntegratingFactor,
    ODE.forwardIntegratingFactor_apply, ODE.forwardIntegratingFactor_apply, zero_mul, zero_add,
    zero_add]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht
    (f := fun tau : ℝ ↦ Real.exp (∫ s in tau..t, -a₀ s) * psi tau)
  have hfun : (fun tau : ℝ ↦ ‖Real.exp (∫ s in tau..t, -a₀ s) * psi tau‖) =
      fun tau : ℝ ↦ Real.exp (∫ s in tau..t, -a₀ s) * |psi tau| := by
    ext tau
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rwa [hfun] at hnorm

/-- Factored exponential-integral formula for `varFirstOrderIntOp` whenever $a_0$ is interval
integrable on $[0, t]$. -/
theorem varFirstOrderIntOp_apply_of_intervalIntegrable {a₀ : ℝ → ℝ} (psi : ℝ → ℝ) {t : ℝ}
    (ha₀ : IntervalIntegrable a₀ volume 0 t) :
    varFirstOrderIntOp a₀ psi t =
      Real.exp (-∫ s in (0 : ℝ)..t, a₀ s) *
        ∫ tau in (0 : ℝ)..t, Real.exp (∫ s in (0 : ℝ)..tau, a₀ s) * psi tau := by
  change ODE.forwardIntegratingFactor 0 (-a₀) psi 0 t = _
  rw [ODE.forwardIntegratingFactor_eq_exp_mul ha₀.neg]
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, neg_neg, zero_add]

/-- Pointwise evaluation of `varFirstOrderIntOp` on $[0, T]$ for `ContinuousOn a₀ (Icc 0 T)`. -/
theorem varFirstOrderIntOp_apply {a₀ : ℝ → ℝ} (psi : ℝ → ℝ) {T t : ℝ}
    (ha₀ : ContinuousOn a₀ (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    varFirstOrderIntOp a₀ psi t =
      Real.exp (-∫ s in (0 : ℝ)..t, a₀ s) *
        ∫ tau in (0 : ℝ)..t, Real.exp (∫ s in (0 : ℝ)..tau, a₀ s) * psi tau :=
  varFirstOrderIntOp_apply_of_intervalIntegrable psi
    ((ha₀.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)

/-- Uniqueness / integrating-factor representation for $\phi' + a_0(t)\phi = \psi(t)$ with
$\phi(0) = 0$ on $[0, T]$ from right derivatives on $[0, T)$ (Section 5.1.2). -/
theorem eq_varFirstOrderIntOp_of_hasDerivWithinAt {a₀ phi psi : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (ha₀ : ContinuousOn a₀ (Icc 0 T))
    (hphi_cont : ContinuousOn phi (Icc 0 T)) (hpsi_cont : ContinuousOn psi (Icc 0 T))
    (h0 : phi 0 = 0)
    (hode : ∀ t ∈ Ico 0 T, HasDerivWithinAt phi (-a₀ t * phi t + psi t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, phi t = varFirstOrderIntOp a₀ psi t := by
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, a₀ s
  have hA_cont : ContinuousOn A (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval
      ((uIcc_of_le hT).symm ▸ ha₀.integrableOn_Icc (μ := volume))
  have hA_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt A (a₀ t) (Ici t) t := fun t ht ↦
    hasDerivWithinAt_primitive_of_continuousOn ha₀ ht
  let hInt : ℝ → ℝ := fun tau ↦ Real.exp (A tau) * psi tau
  have hh_cont : ContinuousOn hInt (Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn hA_cont).mul hpsi_cont
  let PInt : ℝ → ℝ := fun t ↦ ∫ tau in (0 : ℝ)..t, hInt tau
  have hP_cont : ContinuousOn PInt (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval
      ((uIcc_of_le hT).symm ▸ hh_cont.integrableOn_Icc (μ := volume))
  have hP_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt PInt (hInt t) (Ici t) t := fun t ht ↦
    hasDerivWithinAt_primitive_of_continuousOn hh_cont ht
  let g : ℝ → ℝ := fun t ↦ Real.exp (A t) * phi t - PInt t
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    ((Real.continuous_exp.comp_continuousOn hA_cont).mul hphi_cont).sub hP_cont
  have hg_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt g 0 (Ici t) t := by
    intro t ht
    have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (A s)) (Real.exp (A t) * a₀ t) (Ici t) t :=
      (hA_deriv t ht).exp
    convert ((hexp.mul (hode t ht)).sub (hP_deriv t ht)) using 1
    dsimp only [hInt]
    ring
  have hg_const := constant_of_has_deriv_right_zero hg_cont hg_deriv
  intro t ht
  have hgt : g t = g 0 := hg_const t ht
  have hg0 : g 0 = 0 := by simp [g, PInt, h0]
  rw [hg0] at hgt
  have hmul : Real.exp (A t) * phi t = PInt t := sub_eq_zero.mp hgt
  have hexp_cancel : Real.exp (-A t) * Real.exp (A t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    phi t = Real.exp (-A t) * (Real.exp (A t) * phi t) := by
      rw [← mul_assoc, hexp_cancel, one_mul]
    _ = Real.exp (-A t) * PInt t := by rw [hmul]
    _ = varFirstOrderIntOp a₀ psi t := (varFirstOrderIntOp_apply psi ha₀ ht).symm

/-- Uniqueness / integrating-factor representation for $\phi' + a_0(t)\phi = \psi(t)$ with
$\phi(0) = 0$ on $[0, T]$ from interior `HasDerivAt` on $(0, T)$, via
`ODE.eq_forwardIntegratingFactor_of_hasDerivAt_Icc` (Section 5.1.2). -/
theorem eq_varFirstOrderIntOp_of_hasDerivAt_Icc {a₀ phi psi : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (ha₀ : ContinuousOn a₀ (Icc 0 T))
    (hphi_cont : ContinuousOn phi (Icc 0 T)) (hpsi_cont : ContinuousOn psi (Icc 0 T))
    (h0 : phi 0 = 0)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt phi (-a₀ t * phi t + psi t) t) :
    ∀ t ∈ Icc 0 T, phi t = varFirstOrderIntOp a₀ psi t :=
  ODE.eq_forwardIntegratingFactor_of_hasDerivAt_Icc hT ha₀.neg hpsi_cont hphi_cont h0 hode

/-- Variable-coefficient first-order linear ODE error identity and bound (Section 5.1.2):
if $v' + a_0(t)v = f(t)$, $u' + a_0(t)u = f(t) + r(t)$ on $[0, T)$, and $u(0) = v(0)$, then
$\eta(t) = \mathcal{I}_{a_0} r(t)$ and $|\eta(t)| \le \mathcal{I}_{a_0}(|r|)(t)$ for all
$t \in [0, T]$. -/
theorem abs_errFun_le_varFirstOrder {a₀ u v f r : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (ha₀ : ContinuousOn a₀ (Icc 0 T))
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (hic : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ico 0 T, HasDerivWithinAt v (-a₀ t * v t + f t) (Ici t) t)
    (hu_ode : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (-a₀ t * u t + (f t + r t)) (Ici t) t) :
    (∀ t ∈ Icc 0 T, errFun u v t = varFirstOrderIntOp a₀ r t) ∧
      (∀ t ∈ Icc 0 T, |errFun u v t| ≤ varFirstOrderIntOp a₀ (fun s ↦ |r s|) t) := by
  have herr_cont : ContinuousOn (errFun u v) (Icc 0 T) := by
    rw [errFun_def]
    exact hu_cont.sub hv_cont
  have herr0 : errFun u v 0 = 0 := by simp [hic]
  have herr_ode : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (errFun u v) (-a₀ t * errFun u v t + r t) (Ici t) t := by
    intro t ht
    rw [errFun_def]
    convert (hu_ode t ht).sub (hv_ode t ht) using 1
    simp only [Pi.sub_apply]
    ring
  have heq := eq_varFirstOrderIntOp_of_hasDerivWithinAt hT ha₀ herr_cont hr_cont herr0 herr_ode
  refine ⟨heq, fun t ht ↦ ?_⟩
  rw [heq t ht]
  exact abs_varFirstOrderIntOp_le a₀ r ht.1

/-- Variable-coefficient first-order linear ODE error identity and bound on $[0, T]$ from
interior `HasDerivAt` on $(0, T)$ (Section 5.1.2). -/
theorem abs_errFun_le_varFirstOrder_of_hasDerivAt_Ioo {a₀ u v f r : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (ha₀ : ContinuousOn a₀ (Icc 0 T))
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn r (Icc 0 T)) (hic : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ioo 0 T, HasDerivAt v (-a₀ t * v t + f t) t)
    (hu_ode : ∀ t ∈ Ioo 0 T, HasDerivAt u (-a₀ t * u t + (f t + r t)) t) :
    (∀ t ∈ Icc 0 T, errFun u v t = varFirstOrderIntOp a₀ r t) ∧
      (∀ t ∈ Icc 0 T, |errFun u v t| ≤ varFirstOrderIntOp a₀ (fun s ↦ |r s|) t) := by
  have herr_cont : ContinuousOn (errFun u v) (Icc 0 T) := by
    rw [errFun_def]
    exact hu_cont.sub hv_cont
  have herr0 : errFun u v 0 = 0 := by simp [hic]
  have herr_ode : ∀ t ∈ Ioo 0 T,
      HasDerivAt (errFun u v) (-a₀ t * errFun u v t + r t) t := by
    intro t ht
    rw [errFun_def]
    convert (hu_ode t ht).sub (hv_ode t ht) using 1
    simp only [Pi.sub_apply]
    ring
  have heq := eq_varFirstOrderIntOp_of_hasDerivAt_Icc hT ha₀ herr_cont hr_cont herr0 herr_ode
  refine ⟨heq, fun t ht ↦ ?_⟩
  rw [heq t ht]
  exact abs_varFirstOrderIntOp_le a₀ r ht.1

/-- Variable-coefficient first-order error representation directly in terms of
`NeuralNetwork.physicsResidual` for the operator $\mathcal{L} w(t) = w'(t) + a_0(t) w(t)$
(Section 5.1.2). -/
theorem varFirstOrderIntOp_err_eq_physicsResidual {a₀ u v f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (ha₀ : ContinuousOn a₀ (Icc 0 T))
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hr_cont : ContinuousOn
      (NeuralNetwork.physicsResidual (fun w s ↦ deriv w s + a₀ s * w s) f u) (Icc 0 T))
    (hic : u 0 = v 0)
    (hv_ode : ∀ t ∈ Ioo 0 T, HasDerivAt v (-a₀ t * v t + f t) t)
    (hu_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ u t) :
    ∀ t ∈ Icc 0 T,
      errFun u v t =
        varFirstOrderIntOp a₀
          (NeuralNetwork.physicsResidual (fun w s ↦ deriv w s + a₀ s * w s) f u) t := by
  have hu_ode : ∀ t ∈ Ioo 0 T,
      HasDerivAt u (-a₀ t * u t +
        (f t + NeuralNetwork.physicsResidual (fun w s ↦ deriv w s + a₀ s * w s) f u t)) t := by
    intro t ht
    have hd := (hu_diff t ht).hasDerivAt
    convert hd using 1
    simp only [NeuralNetwork.physicsResidual_apply]
    ring
  exact (abs_errFun_le_varFirstOrder_of_hasDerivAt_Ioo hT ha₀ hu_cont hv_cont hr_cont hic
    hv_ode hu_ode).1

end Papers.arxiv_2306_03786
