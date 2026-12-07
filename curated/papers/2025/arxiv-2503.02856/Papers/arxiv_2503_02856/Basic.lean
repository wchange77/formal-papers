module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Gadella, Luis P. Lara, "An Extended
   Picard Method to solve non-linear systems of ODE with applications", arXiv:2503.02856 (v1),
   https://arxiv.org/abs/2503.02856. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Extended Picard Method: Core Definitions and Matrix Exponential Bounds

This module defines the Extended Picard iteration scheme for first-order nonlinear systems of
ordinary differential equations on `EuclideanSpace ℝ (Fin N)` and proves the fundamental matrix
operator-norm bounds and iterate differentiability properties from Section 2 of
`arXiv:2503.02856v1`.

## Main declarations

- `Papers.arxiv_2503_02856.matCLM`: Continuous linear operator on `EuclideanSpace ℝ (Fin N)`
  associated with a real $N \times N$ matrix.
- `Papers.arxiv_2503_02856.matExp`: Matrix exponential operator $\exp(t A)$ acting on
  `EuclideanSpace ℝ (Fin N)`.
- `Papers.arxiv_2503_02856.extendedPicardStep`: Single Extended Picard integral step
  $\mathbf{y}_0(x) + \int_a^x e^{(x-s)A} \mathbf{G}(s, \mathbf{y}(s))\,ds$.
- `Papers.arxiv_2503_02856.extendedPicardIter`: Recursive Extended Picard sequence
  $\{\mathbf{y}_k\}_{k \ge 0}$.
- `Papers.arxiv_2503_02856.opNorm_pow_le`: Submultiplicative power bound $\|B^n\| \le \|B\|^n$.
- `Papers.arxiv_2503_02856.norm_matExp_le`: Operator norm bound $\|e^{tA}\| \le e^{c\|A\|}$ for
  $|t| \le c$.
- `Papers.arxiv_2503_02856.hasDerivAt_extendedPicardIter`: Differentiability of
  $\mathbf{y}_{k+1}$ and satisfaction of
  $\mathbf{y}'_{k+1}(x) = A\mathbf{y}_{k+1}(x) + \mathbf{G}(x, \mathbf{y}_k(x))$.

## Source correspondence

- Equations (1)–(5), `PICARD_N.tex` (lines 63–88).
- Equations (6)–(8), `PICARD_N.tex` (lines 95–110).
- Equation (15), `PICARD_N.tex` (lines 153–158).
-/

public section

namespace Papers.arxiv_2503_02856

open MeasureTheory intervalIntegral

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Continuous linear map on `EuclideanSpace ℝ (Fin N)` induced by a real $N \times N$ matrix $A$,
equipped with the Euclidean operator norm $\|A\| = \sup_{\|\mathbf{x}\|=1} \|A\mathbf{x}\|$
(Equation (6) of `arXiv:2503.02856v1`). -/
noncomputable def matCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) A

/-- Unfolding lemma for `matCLM`. -/
theorem matCLM_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    matCLM A = Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) A := by
  rfl

@[simp]
theorem matCLM_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    matCLM A x = Matrix.toEuclideanLin A x := by
  rfl

/-- Matrix exponential operator $e^{t A}$ acting on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def matExp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  NormedSpace.exp (t • matCLM A)

/-- Unfolding lemma for `matExp`. -/
theorem matExp_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    matExp A t = NormedSpace.exp (t • matCLM A) := by
  rfl

@[simp]
theorem matExp_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    matExp A 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
  rw [matExp_def, zero_smul, NormedSpace.exp_zero]
  rfl

/-- Exponential addition law $e^{(s + t)A} = e^{s A} e^{t A}$. -/
theorem matExp_add {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (s t : ℝ) :
    matExp A (s + t) = matExp A s * matExp A t := by
  rw [matExp_def, matExp_def, matExp_def, add_smul]
  exact NormedSpace.exp_add_of_commute
    ((Commute.refl (matCLM A)).smul_left s |>.smul_right t)

/-- Left/right cancellation $e^{x A}(e^{-x A} \mathbf{v}) = \mathbf{v}$. -/
@[simp]
theorem matExp_apply_matExp_neg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    matExp A x (matExp A (-x) v) = v := by
  have h : matExp A x * matExp A (-x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [← matExp_add, add_neg_cancel, matExp_zero]
  exact DFunLike.congr_fun h v

/-- Single Extended Picard step corresponding to Equations (4)–(5) of `arXiv:2503.02856v1`:
$\mathbf{y} \mapsto \mathbf{y}_0(x) + \int_a^x e^{(x-s)A} \mathbf{G}(s, \mathbf{y}(s))\,ds$. -/
noncomputable def extendedPicardStep {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (y₀ y : ℝ → EuclideanSpace ℝ (Fin N)) (x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  y₀ x + ∫ s in a..x, matExp A (x - s) (G s (y s))

/-- Unfolding lemma for `extendedPicardStep`. -/
theorem extendedPicardStep_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (y₀ y : ℝ → EuclideanSpace ℝ (Fin N)) (x : ℝ) :
    extendedPicardStep A G a y₀ y x =
      y₀ x + ∫ s in a..x, matExp A (x - s) (G s (y s)) := by
  rfl

@[simp]
theorem extendedPicardStep_at_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (y₀ y : ℝ → EuclideanSpace ℝ (Fin N)) :
    extendedPicardStep A G a y₀ y a = y₀ a := by
  simp [extendedPicardStep]

/-- Recursive Extended Picard iteration sequence $\{\mathbf{y}_k\}_{k \ge 0}$ starting from
a homogeneous seed $\mathbf{y}_0$. -/
noncomputable def extendedPicardIter {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (y₀ : ℝ → EuclideanSpace ℝ (Fin N)) : ℕ → ℝ → EuclideanSpace ℝ (Fin N)
  | 0 => y₀
  | k + 1 => extendedPicardStep A G a y₀ (extendedPicardIter A G a y₀ k)

@[simp]
theorem extendedPicardIter_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (y₀ : ℝ → EuclideanSpace ℝ (Fin N)) :
    extendedPicardIter A G a y₀ 0 = y₀ := by
  rfl

@[simp]
theorem extendedPicardIter_succ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (y₀ : ℝ → EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    extendedPicardIter A G a y₀ (k + 1) =
      extendedPicardStep A G a y₀ (extendedPicardIter A G a y₀ k) := by
  rfl

@[simp]
theorem extendedPicardIter_at_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (y₀ : ℝ → EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    extendedPicardIter A G a y₀ k a = y₀ a := by
  cases k <;> simp

/-- Equation (7) of `arXiv:2503.02856v1`: submultiplicative bound $\|B^n\| \le \|B\|^n$ for the
Euclidean operator norm of a square matrix $B$ and $n \ge 1$. -/
theorem opNorm_pow_le {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) {n : ℕ} (hn : 0 < n) :
    ‖matCLM B ^ n‖ ≤ ‖matCLM B‖ ^ n :=
  norm_pow_le' (matCLM B) hn

/-- Equation (8) of `arXiv:2503.02856v1`: for $|t| \le c$, the Euclidean operator norm of
$e^{t A}$ satisfies $\|e^{t A}\| \le e^{c \|A\|}$. -/
theorem norm_matExp_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {t c : ℝ} (htc : |t| ≤ c) :
    ‖matExp A t‖ ≤ Real.exp (c * ‖matCLM A‖) := by
  have h1 : ‖matExp A t‖ ≤ Real.exp ‖t • matCLM A‖ := by
    rw [matExp_def]
    exact TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le (t • matCLM A)
  have h2 : ‖t • matCLM A‖ ≤ c * ‖matCLM A‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right htc (norm_nonneg _)
  exact h1.trans (Real.exp_le_exp.mpr h2)

/-- Uniform operator-norm bound $\|e^{(x-s)A}\| \le e^{2 c \|A\|}$ for $s, x \in [a, b]$ with
$c = \max(|a|, |b|)$, used in Equations (9)–(11) of `arXiv:2503.02856v1`. -/
theorem norm_matExp_sub_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {a b s x : ℝ}
    (hs : s ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    ‖matExp A (x - s)‖ ≤ Real.exp (2 * max |a| |b| * ‖matCLM A‖) := by
  apply norm_matExp_le
  have hs_abs : |s| ≤ max |a| |b| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hma : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
      linarith [neg_abs_le a, hs.1]
    · have hmb : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right _ _)
      linarith [hs.2]
  have hx_abs : |x| ≤ max |a| |b| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hma : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
      linarith [neg_abs_le a, hx.1]
    · have hmb : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right _ _)
      linarith [hx.2]
  calc
    |x - s| ≤ |x| + |s| := abs_sub x s
    _ ≤ max |a| |b| + max |a| |b| := add_le_add hx_abs hs_abs
    _ = 2 * max |a| |b| := by ring

/-- Continuity of `t ↦ matExp A t`. -/
theorem continuous_matExp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (matExp A) := by
  unfold matExp
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

/-- Factoring the Duhamel convolution $\int_a^x e^{(x-s)A} \varphi(s)\,ds$ as
$e^{x A} \int_a^x e^{-s A} \varphi(s)\,ds$. -/
theorem duhamelIntegral_eq_matExp_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (a x : ℝ)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} (hφ : Continuous φ) :
    (∫ s in a..x, matExp A (x - s) (φ s)) =
      matExp A x (∫ s in a..x, matExp A (-s) (φ s)) := by
  have h_integrand : ∀ s : ℝ,
      matExp A (x - s) (φ s) = matExp A x (matExp A (-s) (φ s)) := by
    intro s
    rw [sub_eq_add_neg, matExp_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  simp_rw [h_integrand]
  have h_int : IntervalIntegrable (fun s ↦ matExp A (-s) (φ s)) volume a x :=
    (((continuous_matExp A).comp continuous_neg).clm_apply hφ).intervalIntegrable a x
  exact (matExp A x).intervalIntegral_comp_comm h_int

/-- Fundamental theorem of calculus / Leibniz differentiation rule for
`x ↦ ∫ s in a..x, matExp A (x - s) (φ s)` when `φ : ℝ → EuclideanSpace ℝ (Fin N)` is continuous,
establishing Equations (3) and (15) of `arXiv:2503.02856v1`. -/
theorem hasDerivAt_duhamelIntegral {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (a : ℝ)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} (hφ : Continuous φ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ s in a..u, matExp A (u - s) (φ s))
      (matCLM A (∫ s in a..x, matExp A (x - s) (φ s)) + φ x) x := by
  have h_eq : (fun u : ℝ ↦ ∫ s in a..u, matExp A (u - s) (φ s)) =
      (fun u : ℝ ↦ matExp A u (∫ s in a..u, matExp A (-s) (φ s))) :=
    funext fun u ↦ duhamelIntegral_eq_matExp_apply A a u hφ
  rw [h_eq]
  have h_exp : HasDerivAt (matExp A) (matCLM A * matExp A x) x :=
    hasDerivAt_exp_smul_const' (matCLM A) x
  have h_psi_cont : Continuous (fun s : ℝ ↦ matExp A (-s) (φ s)) :=
    ((continuous_matExp A).comp continuous_neg).clm_apply hφ
  have h_int : HasDerivAt (fun u : ℝ ↦ ∫ s in a..u, matExp A (-s) (φ s))
      (matExp A (-x) (φ x)) x :=
    intervalIntegral.integral_hasDerivAt_right (h_psi_cont.intervalIntegrable a x)
      (h_psi_cont.stronglyMeasurableAtFilter volume (nhds x)) h_psi_cont.continuousAt
  have h_prod := h_exp.clm_apply h_int
  have h_val : (matCLM A * matExp A x) (∫ s in a..x, matExp A (-s) (φ s)) +
      matExp A x (matExp A (-x) (φ x)) =
      matCLM A (∫ s in a..x, matExp A (x - s) (φ s)) + φ x := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ← duhamelIntegral_eq_matExp_apply A a x hφ, matExp_apply_matExp_neg]
  rwa [h_val] at h_prod

/-- Differentiability of a single Extended Picard step (Equations (3) and (15) of
`arXiv:2503.02856v1`): if $\mathbf{y}_0'(x) = A \mathbf{y}_0(x)$ and
$s \mapsto \mathbf{G}(s, \mathbf{y}(s))$ is continuous, then
$\tilde{\mathbf{y}} = \mathrm{extendedPicardStep}(A, \mathbf{G}, a, \mathbf{y}_0, \mathbf{y})$
satisfies $\tilde{\mathbf{y}}'(x) = A \tilde{\mathbf{y}}(x) + \mathbf{G}(x, \mathbf{y}(x))$. -/
theorem hasDerivAt_extendedPicardStep {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    {y₀ y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy₀ : ∀ x : ℝ, HasDerivAt y₀ (matCLM A (y₀ x)) x)
    (hGy : Continuous (fun s : ℝ ↦ G s (y s))) (x : ℝ) :
    HasDerivAt (extendedPicardStep A G a y₀ y)
      (matCLM A (extendedPicardStep A G a y₀ y x) + G x (y x)) x := by
  have h_step : extendedPicardStep A G a y₀ y =
      fun u : ℝ ↦ y₀ u + ∫ s in a..u, matExp A (u - s) (G s (y s)) :=
    funext fun u ↦ extendedPicardStep_def A G a y₀ y u
  rw [h_step]
  have h_sum := (hy₀ x).add (hasDerivAt_duhamelIntegral A a hGy x)
  have h_rhs : matCLM A (y₀ x) +
      (matCLM A (∫ s in a..x, matExp A (x - s) (G s (y s))) + G x (y x)) =
      matCLM A (extendedPicardStep A G a y₀ y x) + G x (y x) := by
    rw [extendedPicardStep_def, map_add, add_assoc]
  rwa [h_rhs] at h_sum

/-- Every iterate $\mathbf{y}_k$ is continuous on $\mathbb{R}$ whenever $\mathbf{y}_0$ is continuous
and $\mathbf{G}$ is jointly continuous. -/
theorem continuous_extendedPicardIter {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hG : Continuous (Function.uncurry G)) (a : ℝ)
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)} (hy₀ : Continuous y₀) (k : ℕ) :
    Continuous (extendedPicardIter A G a y₀ k) := by
  induction k with
  | zero =>
    rw [extendedPicardIter_zero]
    exact hy₀
  | succ k ih =>
    have h_eq : extendedPicardIter A G a y₀ (k + 1) =
        fun u : ℝ ↦ y₀ u + ∫ s in a..u, matExp A (u - s) (G s (extendedPicardIter A G a y₀ k s)) :=
      funext fun u ↦ by rw [extendedPicardIter_succ, extendedPicardStep_def]
    rw [h_eq]
    have hGk : Continuous (fun s : ℝ ↦ G s (extendedPicardIter A G a y₀ k s)) :=
      hG.comp (continuous_id.prodMk ih)
    have h_duhamel : Continuous (fun u : ℝ ↦
        ∫ s in a..u, matExp A (u - s) (G s (extendedPicardIter A G a y₀ k s))) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_duhamelIntegral A a hGk x).continuousAt
    exact hy₀.add h_duhamel

/-- Equation (3) / Equation (15) of `arXiv:2503.02856v1`: for every $k \ge 0$, the $(k+1)$-st
Extended Picard iterate satisfies
$\mathbf{y}'_{k+1}(x) = A \mathbf{y}_{k+1}(x) + \mathbf{G}(x, \mathbf{y}_k(x))$ for all
$x \in \mathbb{R}$. -/
theorem hasDerivAt_extendedPicardIter {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hG : Continuous (Function.uncurry G)) (a : ℝ)
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy₀ : ∀ x : ℝ, HasDerivAt y₀ (matCLM A (y₀ x)) x) (k : ℕ) (x : ℝ) :
    HasDerivAt (extendedPicardIter A G a y₀ (k + 1))
      (matCLM A (extendedPicardIter A G a y₀ (k + 1) x) +
        G x (extendedPicardIter A G a y₀ k x)) x := by
  have hy₀_cont : Continuous y₀ :=
    continuous_iff_continuousAt.mpr fun u ↦ (hy₀ u).continuousAt
  have hyk_cont := continuous_extendedPicardIter A hG a hy₀_cont k
  have hGk : Continuous (fun s : ℝ ↦ G s (extendedPicardIter A G a y₀ k s)) :=
    hG.comp (continuous_id.prodMk hyk_cont)
  simpa only [extendedPicardIter_succ] using hasDerivAt_extendedPicardStep A G a hy₀ hGk x

end Papers.arxiv_2503_02856
