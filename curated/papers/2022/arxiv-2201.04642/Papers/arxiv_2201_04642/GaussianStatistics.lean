module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian R. Sowinski, Jonathan
   Carroll-Nellenback, Jeremy M. DeSilva, Adam Frank, Gourab Ghoshal, Marcelo Gleiser, Hari
   Seldon, "Consensus between Epistemic Agents is Difficult", arXiv:2201.04642 (v1),
   https://arxiv.org/abs/2201.04642, DOI: https://doi.org/10.3390/e24101378. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04642.CoupledDynamics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Mean Trajectory, Two-Time Covariance, and History Block Covariance

Formalizes the deterministic mean trajectory $\boldsymbol{\mu}(t)$ and its asymptotic consensus
limit, the two-time Gaussian covariance integral $\boldsymbol{\Sigma}(t, t')$ and its closed-form
mode decomposition (including $\boldsymbol{\Sigma}(t, t + \Delta t)$), and the multi-snapshot
history covariance matrix $\boldsymbol{\Sigma}_N(\Delta t)$ together with its symmetry and
positive semidefiniteness for the coupled linear stochastic differential equation of Sowinski et
al., *Consensus between Epistemic Agents is Difficult* (`arXiv:2201.04642v1`).

## Main declarations

- `Papers.arxiv_2201_04642.meanVec`, `meanVec_apply_zero`, `meanVec_apply_one`,
  `tendsto_meanVec_apply_zero`, `tendsto_meanVec_apply_one`: deterministic mean trajectory
  $\boldsymbol{\mu}(t) = \exp(-(t - t_0)\tilde{\mathbf{A}})\mathbf{x}_0$ and its large-time
  limit $((1 - a)x_{0,1} + (1 + a)x_{0,2}) / 2$.
- `Papers.arxiv_2201_04642.twoTimeCovIntegrand`, `twoTimeCov`, `twoTimeCovClosedForm`,
  `twoTimeCov_transpose`, `twoTimeCov_eq_closedForm`, `twoTimeCov_add_dt_eq`, `twoTimeCov_self_eq`:
  two-time covariance integral $\boldsymbol{\Sigma}(t, t')$, transpose symmetry
  $\boldsymbol{\Sigma}(t, t')^{\mathsf{T}} = \boldsymbol{\Sigma}(t', t)$, exact decomposition into
  Wiener, slow-coupling, and fast-coupling modes, and specialization to $t' = t + \Delta t$ and
  $t' = t$.
- `Papers.arxiv_2201_04642.historyCov`, `historyCov_isSymm`, `historyCov_posSemidef`:
  $(N + 1)$-snapshot history block covariance matrix $\boldsymbol{\Sigma}_N(\Delta t)$ on
  $\mathrm{Fin}(N + 1) \times \mathrm{Fin}\,2$, its symmetry, and its positive semidefiniteness for
  $\Delta t \ge 0$ and $t_0 \le t - N\Delta t$.

## Source correspondence

- Appendix `A2.1`, Equations `(A8)`–`(A9)` (`main_ArXiV.tex`, lines `394`–`402`): `meanVec`,
  `meanVec_def`, `meanVec_apply_zero`, `meanVec_apply_one`, `meanVec_self`,
  `tendsto_meanVec_apply_zero`, `tendsto_meanVec_apply_one`.
- Appendix `A2.1`, Equations `(A10)`–`(A11)` (`main_ArXiV.tex`, lines `405`–`460`):
  `twoTimeCovIntegrand`, `twoTimeCov`, `twoTimeCovClosedForm`, `twoTimeCov_transpose`,
  `twoTimeCov_eq_closedForm`, `twoTimeCov_add_dt_eq`, `twoTimeCov_self_eq`.
- Appendix `A2.2`, Equation `(A13)` (`main_ArXiV.tex`, lines `480`–`486`): `historyCov`,
  `historyCov_def`, `historyCov_apply`, `historyCov_isSymm`, `historyCov_posSemidef`.

## Formalization Notes

In Appendix `A2.1` (`main_ArXiV.tex`, lines `418`–`420` and `450`–`452`), the $2 \times 2$ matrix
multiplying the slow-coupling coefficient
$\frac{a(1 + b^2) - 2b}{8}(1 - e^{-\min(t - t_0, t' - t_0)})$ is printed with the opposite overall
sign (writing $(1 + a)(1 + e^{-|t - t'|})$ in entry `(1,1)` instead of
$-(1 + a)(1 + e^{-|t - t'|})$, and similarly in the remaining three entries).
`twoTimeCovClosedForm` and `twoTimeCov_eq_closedForm` give the exact entries obtained by
integrating `twoTimeCovIntegrand`.
-/

public section

namespace Papers.arxiv_2201_04642

open scoped Matrix
open MeasureTheory

/-! ### Mean trajectory and asymptotic projection -/

/-- Deterministic mean trajectory $\boldsymbol{\mu}(t) = \exp(-(t - t_0)\tilde{\mathbf{A}}(a))
\mathbf{x}_0$ of the dimensionless coupled linear SDE starting from $\mathbf{x}_0$ at time $t_0$. -/
noncomputable def meanVec (a t₀ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  NormedSpace.exp ((-(t - t₀)) • dimlessDrift a) *ᵥ x₀

theorem meanVec_def (a t₀ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    meanVec a t₀ x₀ t = NormedSpace.exp ((-(t - t₀)) • dimlessDrift a) *ᵥ x₀ := by rfl

@[simp]
theorem meanVec_apply_zero (a t₀ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    meanVec a t₀ x₀ t 0 =
      (x₀ 0 + x₀ 1) / 2 +
        ((1 - Real.exp (-(t - t₀))) * a - Real.exp (-(t - t₀))) / 2 * (x₀ 1 - x₀ 0) := by
  rw [meanVec_def, exp_neg_smul_dimlessDrift, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    dimlessDrift_apply_zero_zero, dimlessDrift_apply_zero_one]
  ring

@[simp]
theorem meanVec_apply_one (a t₀ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    meanVec a t₀ x₀ t 1 =
      (x₀ 0 + x₀ 1) / 2 +
        ((1 - Real.exp (-(t - t₀))) * a + Real.exp (-(t - t₀))) / 2 * (x₀ 1 - x₀ 0) := by
  rw [meanVec_def, exp_neg_smul_dimlessDrift, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    dimlessDrift_apply_one_zero, dimlessDrift_apply_one_one]
  ring

/-- At the initial time $t = t_0$, the mean trajectory equals the initial state $\mathbf{x}_0$. -/
theorem meanVec_self (a t₀ : ℝ) (x₀ : Fin 2 → ℝ) :
    meanVec a t₀ x₀ t₀ = x₀ := by
  ext i
  fin_cases i <;> simp <;> ring

private lemma tendsto_exp_neg_sub_atTop (t₀ : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(t - t₀))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ t - t₀) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_add tendsto_const_nhds
  have h2 : Filter.Tendsto (fun t : ℝ ↦ -(t - t₀)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp h1
  exact Real.tendsto_exp_atBot.comp h2

/-- As $t \to \infty$, the first component $\mu_1(t)$ converges to the weighted consensus value
$((1 - a) x_{0,1} + (1 + a) x_{0,2}) / 2$. -/
theorem tendsto_meanVec_apply_zero (a t₀ : ℝ) (x₀ : Fin 2 → ℝ) :
    Filter.Tendsto (fun t ↦ meanVec a t₀ x₀ t 0) Filter.atTop
      (nhds (((1 - a) * x₀ 0 + (1 + a) * x₀ 1) / 2)) := by
  have hexp := tendsto_exp_neg_sub_atTop t₀
  have hlim :
      Filter.Tendsto
        (fun t ↦ (x₀ 0 + x₀ 1) / 2 +
          ((1 - Real.exp (-(t - t₀))) * a - Real.exp (-(t - t₀))) / 2 * (x₀ 1 - x₀ 0))
        Filter.atTop
        (nhds ((x₀ 0 + x₀ 1) / 2 + ((1 - (0 : ℝ)) * a - 0) / 2 * (x₀ 1 - x₀ 0))) :=
    (((tendsto_const_nhds.sub hexp).mul_const a).sub hexp).div_const 2 |>.mul_const
      (x₀ 1 - x₀ 0) |>.const_add ((x₀ 0 + x₀ 1) / 2)
  have heq :
      (x₀ 0 + x₀ 1) / 2 + ((1 - (0 : ℝ)) * a - 0) / 2 * (x₀ 1 - x₀ 0) =
        ((1 - a) * x₀ 0 + (1 + a) * x₀ 1) / 2 := by ring
  rw [heq] at hlim
  simpa only [meanVec_apply_zero] using hlim

/-- As $t \to \infty$, the second component $\mu_2(t)$ converges to the same weighted consensus
value $((1 - a) x_{0,1} + (1 + a) x_{0,2}) / 2$. -/
theorem tendsto_meanVec_apply_one (a t₀ : ℝ) (x₀ : Fin 2 → ℝ) :
    Filter.Tendsto (fun t ↦ meanVec a t₀ x₀ t 1) Filter.atTop
      (nhds (((1 - a) * x₀ 0 + (1 + a) * x₀ 1) / 2)) := by
  have hexp := tendsto_exp_neg_sub_atTop t₀
  have hlim :
      Filter.Tendsto
        (fun t ↦ (x₀ 0 + x₀ 1) / 2 +
          ((1 - Real.exp (-(t - t₀))) * a + Real.exp (-(t - t₀))) / 2 * (x₀ 1 - x₀ 0))
        Filter.atTop
        (nhds ((x₀ 0 + x₀ 1) / 2 + ((1 - (0 : ℝ)) * a + 0) / 2 * (x₀ 1 - x₀ 0))) :=
    (((tendsto_const_nhds.sub hexp).mul_const a).add hexp).div_const 2 |>.mul_const
      (x₀ 1 - x₀ 0) |>.const_add ((x₀ 0 + x₀ 1) / 2)
  have heq :
      (x₀ 0 + x₀ 1) / 2 + ((1 - (0 : ℝ)) * a + 0) / 2 * (x₀ 1 - x₀ 0) =
        ((1 - a) * x₀ 0 + (1 + a) * x₀ 1) / 2 := by ring
  rw [heq] at hlim
  simpa only [meanVec_apply_one] using hlim

/-! ### Two-time covariance integral and closed-form mode decomposition -/

/-- Matrix integrand $\exp(-(t - s)\tilde{\mathbf{A}}(a)) \tilde{\mathbf{B}}(b)
\tilde{\mathbf{B}}(b)^{\mathsf{T}} \exp(-(t' - s)\tilde{\mathbf{A}}(a))^{\mathsf{T}}$ of the
two-time Gaussian covariance integral. -/
noncomputable def twoTimeCovIntegrand (a b t t' s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp ((-(t - s)) • dimlessDrift a) * (dimlessNoise b * (dimlessNoise b)ᵀ) *
    (NormedSpace.exp ((-(t' - s)) • dimlessDrift a))ᵀ

theorem twoTimeCovIntegrand_def (a b t t' s : ℝ) :
    twoTimeCovIntegrand a b t t' s =
      NormedSpace.exp ((-(t - s)) • dimlessDrift a) * (dimlessNoise b * (dimlessNoise b)ᵀ) *
        (NormedSpace.exp ((-(t' - s)) • dimlessDrift a))ᵀ := by rfl

@[simp]
theorem twoTimeCovIntegrand_apply (a b t t' s : ℝ) (i j : Fin 2) :
    twoTimeCovIntegrand a b t t' s i j =
      (NormedSpace.exp ((-(t - s)) • dimlessDrift a) * (dimlessNoise b * (dimlessNoise b)ᵀ) *
        (NormedSpace.exp ((-(t' - s)) • dimlessDrift a))ᵀ) i j := by rfl

/-- Two-time covariance matrix $\boldsymbol{\Sigma}(t, t') = \int_{t_0}^{\min(t, t')}
\exp(-(t - s)\tilde{\mathbf{A}}(a)) \tilde{\mathbf{B}}(b) \tilde{\mathbf{B}}(b)^{\mathsf{T}}
\exp(-(t' - s)\tilde{\mathbf{A}}(a))^{\mathsf{T}}\,ds$. -/
noncomputable def twoTimeCov (a b t₀ t t' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ∫ s in t₀..min t t', twoTimeCovIntegrand a b t t' s i j

theorem twoTimeCov_def (a b t₀ t t' : ℝ) :
    twoTimeCov a b t₀ t t' =
      Matrix.of fun i j ↦ ∫ s in t₀..min t t', twoTimeCovIntegrand a b t t' s i j := by rfl

@[simp]
theorem twoTimeCov_apply (a b t₀ t t' : ℝ) (i j : Fin 2) :
    twoTimeCov a b t₀ t t' i j =
      ∫ s in t₀..min t t', twoTimeCovIntegrand a b t t' s i j := by rfl

/-- Closed-form decomposition of the two-time covariance matrix $\boldsymbol{\Sigma}(t, t')$ into
the linear Wiener diffusion term, the slow coupling term, and the fast coupling term. -/
noncomputable def twoTimeCovClosedForm (a b t₀ t t' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 * min (t - t₀) (t' - t₀)) •
    (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ)) +
  ((a * (1 + b ^ 2) - 2 * b) / 8 * (1 - Real.exp (-min (t - t₀) (t' - t₀)))) •
    (Matrix.of fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => -(1 + a) * (1 + Real.exp (-|t - t'|))
      | 0, 1 => -(1 + a) * Real.exp (-max (t - t') 0) + (1 - a) * Real.exp (-max (t' - t) 0)
      | 1, 0 => (1 - a) * Real.exp (-max (t - t') 0) - (1 + a) * Real.exp (-max (t' - t) 0)
      | 1, 1 => (1 - a) * (1 + Real.exp (-|t - t'|))) +
  ((1 + b ^ 2) / 16 * Real.exp (-|t - t'|) *
    (1 - Real.exp (-2 * min (t - t₀) (t' - t₀)))) •
    (Matrix.of fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => (1 + a) ^ 2
      | 0, 1 => -(1 - a ^ 2)
      | 1, 0 => -(1 - a ^ 2)
      | 1, 1 => (1 - a) ^ 2)

theorem twoTimeCovClosedForm_def (a b t₀ t t' : ℝ) :
    twoTimeCovClosedForm a b t₀ t t' =
      (((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 * min (t - t₀) (t' - t₀)) •
        (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ)) +
      ((a * (1 + b ^ 2) - 2 * b) / 8 * (1 - Real.exp (-min (t - t₀) (t' - t₀)))) •
        (Matrix.of fun (i j : Fin 2) ↦
          match i, j with
          | 0, 0 => -(1 + a) * (1 + Real.exp (-|t - t'|))
          | 0, 1 => -(1 + a) * Real.exp (-max (t - t') 0) + (1 - a) * Real.exp (-max (t' - t) 0)
          | 1, 0 => (1 - a) * Real.exp (-max (t - t') 0) - (1 + a) * Real.exp (-max (t' - t) 0)
          | 1, 1 => (1 - a) * (1 + Real.exp (-|t - t'|))) +
      ((1 + b ^ 2) / 16 * Real.exp (-|t - t'|) *
        (1 - Real.exp (-2 * min (t - t₀) (t' - t₀)))) •
        (Matrix.of fun (i j : Fin 2) ↦
          match i, j with
          | 0, 0 => (1 + a) ^ 2
          | 0, 1 => -(1 - a ^ 2)
          | 1, 0 => -(1 - a ^ 2)
          | 1, 1 => (1 - a) ^ 2) := by rfl

@[simp]
theorem twoTimeCovClosedForm_apply (a b t₀ t t' : ℝ) (i j : Fin 2) :
    twoTimeCovClosedForm a b t₀ t t' i j =
      ((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 * min (t - t₀) (t' - t₀) +
      (a * (1 + b ^ 2) - 2 * b) / 8 * (1 - Real.exp (-min (t - t₀) (t' - t₀))) *
        (match i, j with
        | 0, 0 => -(1 + a) * (1 + Real.exp (-|t - t'|))
        | 0, 1 => -(1 + a) * Real.exp (-max (t - t') 0) + (1 - a) * Real.exp (-max (t' - t) 0)
        | 1, 0 => (1 - a) * Real.exp (-max (t - t') 0) - (1 + a) * Real.exp (-max (t' - t) 0)
        | 1, 1 => (1 - a) * (1 + Real.exp (-|t - t'|))) +
      (1 + b ^ 2) / 16 * Real.exp (-|t - t'|) *
        (1 - Real.exp (-2 * min (t - t₀) (t' - t₀))) *
        (match i, j with
        | 0, 0 => (1 + a) ^ 2
        | 0, 1 => -(1 - a ^ 2)
        | 1, 0 => -(1 - a ^ 2)
        | 1, 1 => (1 - a) ^ 2) := by
  simp [twoTimeCovClosedForm_def]

private lemma twoTimeCovIntegrand_transpose (a b t t' s : ℝ) :
    (twoTimeCovIntegrand a b t t' s)ᵀ = twoTimeCovIntegrand a b t' t s := by
  simp only [twoTimeCovIntegrand_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- Transpose symmetry $\boldsymbol{\Sigma}(t, t')^{\mathsf{T}} = \boldsymbol{\Sigma}(t', t)$ of
the two-time covariance matrix. -/
theorem twoTimeCov_transpose (a b t₀ t t' : ℝ) :
    (twoTimeCov a b t₀ t t')ᵀ = twoTimeCov a b t₀ t' t := by
  ext i j
  simp only [Matrix.transpose_apply, twoTimeCov_apply, min_comm t t']
  have h : ∀ s : ℝ, twoTimeCovIntegrand a b t t' s j i = twoTimeCovIntegrand a b t' t s i j := by
    intro s
    have hs := congrFun (congrFun (twoTimeCovIntegrand_transpose a b t t' s) i) j
    simpa only [Matrix.transpose_apply] using hs
  simp_rw [h]

private def slowLeftEntry (a : ℝ) (i j : Fin 2) : ℝ :=
  match i, j with
  | 0, 0 => -(1 + a)
  | 0, 1 => -(1 + a)
  | 1, 0 => 1 - a
  | 1, 1 => 1 - a

private def slowRightEntry (a : ℝ) (i j : Fin 2) : ℝ :=
  match i, j with
  | 0, 0 => -(1 + a)
  | 0, 1 => 1 - a
  | 1, 0 => -(1 + a)
  | 1, 1 => 1 - a

private def fastMatrixEntry (a : ℝ) (i j : Fin 2) : ℝ :=
  match i, j with
  | 0, 0 => (1 + a) ^ 2
  | 0, 1 => -(1 - a ^ 2)
  | 1, 0 => -(1 - a ^ 2)
  | 1, 1 => (1 - a) ^ 2

private lemma twoTimeCovIntegrand_apply_decomp (a b t t' s : ℝ) (i j : Fin 2) :
    twoTimeCovIntegrand a b t t' s i j =
      ((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 +
        (a * (1 + b ^ 2) - 2 * b) / 8 *
          (slowLeftEntry a i j * Real.exp (-(t - s)) +
            slowRightEntry a i j * Real.exp (-(t' - s))) +
        (1 + b ^ 2) / 8 * fastMatrixEntry a i j * Real.exp (-(t + t' - 2 * s)) := by
  have hexp :
      Real.exp (-(t - s)) * Real.exp (-(t' - s)) = Real.exp (-(t + t' - 2 * s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [twoTimeCovIntegrand_def, exp_neg_smul_dimlessDrift, exp_neg_smul_dimlessDrift]
  fin_cases i <;> fin_cases j <;>
    simp only [slowLeftEntry, slowRightEntry, fastMatrixEntry, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero,
      zero_ne_one, ↓reduceIte, dimlessDrift_apply_zero_zero, dimlessDrift_apply_zero_one,
      dimlessDrift_apply_one_zero, dimlessDrift_apply_one_one, dimlessNoise_apply_zero_zero,
      dimlessNoise_apply_zero_one, dimlessNoise_apply_one_zero, dimlessNoise_apply_one_one]
  · calc
      _ = ((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 +
            (a * (1 + b ^ 2) - 2 * b) / 8 *
              (-(1 + a) * Real.exp (-(t - s)) + -(1 + a) * Real.exp (-(t' - s))) +
            (1 + b ^ 2) / 8 * (1 + a) ^ 2 *
              (Real.exp (-(t - s)) * Real.exp (-(t' - s))) := by ring
      _ = _ := by rw [hexp]
  · calc
      _ = ((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 +
            (a * (1 + b ^ 2) - 2 * b) / 8 *
              (-(1 + a) * Real.exp (-(t - s)) + (1 - a) * Real.exp (-(t' - s))) +
            (1 + b ^ 2) / 8 * -(1 - a ^ 2) *
              (Real.exp (-(t - s)) * Real.exp (-(t' - s))) := by ring
      _ = _ := by rw [hexp]
  · calc
      _ = ((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 +
            (a * (1 + b ^ 2) - 2 * b) / 8 *
              ((1 - a) * Real.exp (-(t - s)) + -(1 + a) * Real.exp (-(t' - s))) +
            (1 + b ^ 2) / 8 * -(1 - a ^ 2) *
              (Real.exp (-(t - s)) * Real.exp (-(t' - s))) := by ring
      _ = _ := by rw [hexp]
  · calc
      _ = ((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 +
            (a * (1 + b ^ 2) - 2 * b) / 8 *
              ((1 - a) * Real.exp (-(t - s)) + (1 - a) * Real.exp (-(t' - s))) +
            (1 + b ^ 2) / 8 * (1 - a) ^ 2 *
              (Real.exp (-(t - s)) * Real.exp (-(t' - s))) := by ring
      _ = _ := by rw [hexp]

private lemma intervalIntegral_exp_neg_sub (t₀ m u : ℝ) :
    ∫ s in t₀..m, Real.exp (-(u - s)) =
      Real.exp (-(u - m)) * (1 - Real.exp (-(m - t₀))) := by
  have hderiv :
      ∀ s ∈ Set.uIcc t₀ m,
        HasDerivAt (fun x : ℝ ↦ Real.exp (-(u - x))) (Real.exp (-(u - s))) s := by
    intro s _
    have harg : HasDerivAt (fun x : ℝ ↦ -(u - x)) 1 s := by
      convert ((hasDerivAt_const s u).sub (hasDerivAt_id s)).neg using 1
      · ext x
        simp
      · ring
    simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_exp (-(u - s))).comp s harg
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(u - s))) volume t₀ m :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(u - s))).intervalIntegrable t₀ m
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp : Real.exp (-(u - t₀)) = Real.exp (-(u - m)) * Real.exp (-(m - t₀)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private lemma intervalIntegral_exp_neg_two_sub (t₀ m t t' : ℝ) :
    ∫ s in t₀..m, Real.exp (-(t + t' - 2 * s)) =
      (1 / 2 : ℝ) * Real.exp (-(t + t' - 2 * m)) * (1 - Real.exp (-2 * (m - t₀))) := by
  have hderiv :
      ∀ s ∈ Set.uIcc t₀ m,
        HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(t + t' - 2 * x)))
          (Real.exp (-(t + t' - 2 * s))) s := by
    intro s _
    have harg : HasDerivAt (fun x : ℝ ↦ -(t + t' - 2 * x)) 2 s := by
      convert (((hasDerivAt_id s).const_mul 2).const_sub (t + t')).neg using 1
      · ext x
        simp
      · ring
    have hcomp :
        HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(t + t' - 2 * x)))
          ((1 / 2 : ℝ) * (Real.exp (-(t + t' - 2 * s)) * 2)) s :=
      ((Real.hasDerivAt_exp (-(t + t' - 2 * s))).comp s harg).const_mul (1 / 2 : ℝ)
    convert hcomp using 1
    ring
  have hint :
      IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(t + t' - 2 * s))) volume t₀ m :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(t + t' - 2 * s))).intervalIntegrable t₀ m
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp :
      Real.exp (-(t + t' - 2 * t₀)) =
        Real.exp (-(t + t' - 2 * m)) * Real.exp (-2 * (m - t₀)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private lemma sub_min_eq_max_sub (t t' : ℝ) : t - min t t' = max (t - t') 0 := by
  rcases le_total t t' with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

private lemma add_sub_two_mul_min_eq_abs (t t' : ℝ) : t + t' - 2 * min t t' = |t - t'| := by
  rcases le_total t t' with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private lemma exp_neg_max_add_exp_neg_max (t t' : ℝ) :
    Real.exp (-max (t - t') 0) + Real.exp (-max (t' - t) 0) = 1 + Real.exp (-|t - t'|) := by
  rcases le_total t t' with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    simp
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]
    simp [add_comm]

/-- Closed-form evaluation of the two-time covariance matrix $\boldsymbol{\Sigma}(t, t')$ for
$t_0 \le t$ and $t_0 \le t'$. -/
theorem twoTimeCov_eq_closedForm (a b t₀ t t' : ℝ) (ht : t₀ ≤ t) (ht' : t₀ ≤ t') :
    twoTimeCov a b t₀ t t' = twoTimeCovClosedForm a b t₀ t t' := by
  let m : ℝ := min t t'
  have hm : t₀ ≤ m := le_min ht ht'
  have hintC :
      IntervalIntegrable (fun _ : ℝ ↦ ((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8) volume t₀ m :=
    continuous_const.intervalIntegrable t₀ m
  have hintE1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(t - s))) volume t₀ m :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(t - s))).intervalIntegrable t₀ m
  have hintE2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(t' - s))) volume t₀ m :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(t' - s))).intervalIntegrable t₀ m
  have hintE12 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(t + t' - 2 * s))) volume t₀ m :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(t + t' - 2 * s))).intervalIntegrable t₀ m
  have hint_const :
      ∫ _ : ℝ in t₀..m, ((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 =
        (m - t₀) * (((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8) := by
    rw [intervalIntegral.integral_of_le hm, MeasureTheory.setIntegral_const, Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr hm), smul_eq_mul]
  ext i j
  rw [twoTimeCov_apply]
  change ∫ s in t₀..m, twoTimeCovIntegrand a b t t' s i j = twoTimeCovClosedForm a b t₀ t t' i j
  simp_rw [fun s ↦ twoTimeCovIntegrand_apply_decomp a b t t' s i j]
  rw [intervalIntegral.integral_add
        (hintC.add (((hintE1.const_mul _).add (hintE2.const_mul _)).const_mul _))
        (hintE12.const_mul _),
      intervalIntegral.integral_add
        hintC
        (((hintE1.const_mul _).add (hintE2.const_mul _)).const_mul _),
      hint_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hintE1.const_mul _) (hintE2.const_mul _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral_exp_neg_sub t₀ m t,
      intervalIntegral_exp_neg_sub t₀ m t',
      intervalIntegral_exp_neg_two_sub t₀ m t t']
  have hm_sub : m - t₀ = min (t - t₀) (t' - t₀) := (min_sub_sub_right t t' t₀).symm
  have htm : t - m = max (t - t') 0 := sub_min_eq_max_sub t t'
  have ht'm : t' - m = max (t' - t) 0 := by
    rw [show m = min t' t from min_comm t t']
    exact sub_min_eq_max_sub t' t
  have htt'm : t + t' - 2 * m = |t - t'| := add_sub_two_mul_min_eq_abs t t'
  rw [hm_sub, htm, ht'm, htt'm]
  fin_cases i <;> fin_cases j <;>
    simp only [twoTimeCovClosedForm_def, slowLeftEntry, slowRightEntry, fastMatrixEntry,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue,
      Fin.zero_eta, Fin.mk_one]
  · have hsum := exp_neg_max_add_exp_neg_max t t'
    calc
      _ = ((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 * min (t - t₀) (t' - t₀) +
            (a * (1 + b ^ 2) - 2 * b) / 8 * (1 - Real.exp (-min (t - t₀) (t' - t₀))) *
              (-(1 + a) * (Real.exp (-max (t - t') 0) + Real.exp (-max (t' - t) 0))) +
            (1 + b ^ 2) / 16 * Real.exp (-|t - t'|) *
              (1 - Real.exp (-2 * min (t - t₀) (t' - t₀))) * (1 + a) ^ 2 := by ring
      _ = _ := by rw [hsum]; ring
  · ring
  · ring
  · have hsum := exp_neg_max_add_exp_neg_max t t'
    calc
      _ = ((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 * min (t - t₀) (t' - t₀) +
            (a * (1 + b ^ 2) - 2 * b) / 8 * (1 - Real.exp (-min (t - t₀) (t' - t₀))) *
              ((1 - a) * (Real.exp (-max (t - t') 0) + Real.exp (-max (t' - t) 0))) +
            (1 + b ^ 2) / 16 * Real.exp (-|t - t'|) *
              (1 - Real.exp (-2 * min (t - t₀) (t' - t₀))) * (1 - a) ^ 2 := by ring
      _ = _ := by rw [hsum]; ring

/-- Specialized two-time covariance matrix $\boldsymbol{\Sigma}(t, t + \Delta t)$ for $t_0 \le t$
and lag $\Delta t \ge 0$. -/
theorem twoTimeCov_add_dt_eq (a b t₀ t Δt : ℝ) (ht : t₀ ≤ t) (hΔt : 0 ≤ Δt) :
    twoTimeCov a b t₀ t (t + Δt) =
      (((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 * (t - t₀)) •
        (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ)) +
      ((a * (1 + b ^ 2) - 2 * b) / 8 * (1 - Real.exp (-(t - t₀)))) •
        (Matrix.of fun (i j : Fin 2) ↦
          match i, j with
          | 0, 0 => -(1 + a) * (1 + Real.exp (-Δt))
          | 0, 1 => -(1 + a) + (1 - a) * Real.exp (-Δt)
          | 1, 0 => (1 - a) - (1 + a) * Real.exp (-Δt)
          | 1, 1 => (1 - a) * (1 + Real.exp (-Δt))) +
      ((1 + b ^ 2) / 16 * Real.exp (-Δt) * (1 - Real.exp (-2 * (t - t₀)))) •
        (Matrix.of fun (i j : Fin 2) ↦
          match i, j with
          | 0, 0 => (1 + a) ^ 2
          | 0, 1 => -(1 - a ^ 2)
          | 1, 0 => -(1 - a ^ 2)
          | 1, 1 => (1 - a) ^ 2) := by
  rw [twoTimeCov_eq_closedForm a b t₀ t (t + Δt) ht (by linarith), twoTimeCovClosedForm_def]
  have hmin : min (t - t₀) (t + Δt - t₀) = t - t₀ := min_eq_left (by linarith)
  have habs : |t - (t + Δt)| = Δt := by
    have hsub : t - (t + Δt) = -Δt := by ring
    rw [hsub, abs_neg, abs_of_nonneg hΔt]
  have hmax1 : max (t - (t + Δt)) 0 = 0 := max_eq_right (by linarith)
  have hmax2 : max (t + Δt - t) 0 = Δt := by
    have hsub : t + Δt - t = Δt := by ring
    rw [hsub, max_eq_left hΔt]
  rw [hmin, habs, hmax1, hmax2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Equal-time covariance matrix $\boldsymbol{\Sigma}(t, t)$ for $t_0 \le t$. -/
theorem twoTimeCov_self_eq (a b t₀ t : ℝ) (ht : t₀ ≤ t) :
    twoTimeCov a b t₀ t t =
      (((1 + a ^ 2) * (1 + b ^ 2) - 4 * a * b) / 8 * (t - t₀)) •
        (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ)) +
      ((a * (1 + b ^ 2) - 2 * b) / 8 * (1 - Real.exp (-(t - t₀)))) •
        (Matrix.of fun (i j : Fin 2) ↦
          match i, j with
          | 0, 0 => -2 * (1 + a)
          | 0, 1 => -2 * a
          | 1, 0 => -2 * a
          | 1, 1 => 2 * (1 - a)) +
      ((1 + b ^ 2) / 16 * (1 - Real.exp (-2 * (t - t₀)))) •
        (Matrix.of fun (i j : Fin 2) ↦
          match i, j with
          | 0, 0 => (1 + a) ^ 2
          | 0, 1 => -(1 - a ^ 2)
          | 1, 0 => -(1 - a ^ 2)
          | 1, 1 => (1 - a) ^ 2) := by
  have h0 := twoTimeCov_add_dt_eq a b t₀ t 0 ht le_rfl
  rw [add_zero] at h0
  rw [h0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, neg_zero,
      Real.exp_zero, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
    ring

/-! ### Multi-snapshot history block covariance matrix -/

/-- $(N + 1)$-snapshot history block covariance matrix $\boldsymbol{\Sigma}_N(\Delta t)$ at
timestamps $t - k \Delta t$ ($0 \le k \le N$), indexed by $\mathrm{Fin}(N + 1) \times
\mathrm{Fin}\,2$. -/
noncomputable def historyCov (a b t₀ t Δt : ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × Fin 2) (Fin (N + 1) × Fin 2) ℝ :=
  fun p q ↦
    twoTimeCov a b t₀ (t - (p.1.val : ℝ) * Δt) (t - (q.1.val : ℝ) * Δt) p.2 q.2

theorem historyCov_def (a b t₀ t Δt : ℝ) (N : ℕ) :
    historyCov a b t₀ t Δt N =
      fun p q ↦
        twoTimeCov a b t₀ (t - (p.1.val : ℝ) * Δt) (t - (q.1.val : ℝ) * Δt) p.2 q.2 := by rfl

@[simp]
theorem historyCov_apply (a b t₀ t Δt : ℝ) (N : ℕ) (p q : Fin (N + 1) × Fin 2) :
    historyCov a b t₀ t Δt N p q =
      twoTimeCov a b t₀ (t - (p.1.val : ℝ) * Δt) (t - (q.1.val : ℝ) * Δt) p.2 q.2 := by rfl

/-- The history block covariance matrix $\boldsymbol{\Sigma}_N(\Delta t)$ is symmetric. -/
theorem historyCov_isSymm (a b t₀ t Δt : ℝ) (N : ℕ) :
    (historyCov a b t₀ t Δt N).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, historyCov_apply]
  have h := congrFun (congrFun
    (twoTimeCov_transpose a b t₀ (t - (q.1.val : ℝ) * Δt) (t - (p.1.val : ℝ) * Δt)) p.2) q.2
  simpa only [Matrix.transpose_apply] using h

private noncomputable def propNoiseFactor (a b tk s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp ((-(tk - s)) • dimlessDrift a) * dimlessNoise b

private lemma propNoiseFactor_continuous (a b tk : ℝ) (i r : Fin 2) :
    Continuous (fun s : ℝ ↦ propNoiseFactor a b tk s i r) := by
  have heq :
      (fun s : ℝ ↦ propNoiseFactor a b tk s i r) =
        fun s : ℝ ↦
          ((1 + (Real.exp (-(tk - s)) - 1) • dimlessDrift a) * dimlessNoise b) i r := by
    ext s
    rw [propNoiseFactor, exp_neg_smul_dimlessDrift]
  rw [heq]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two]
  fun_prop

private lemma twoTimeCovIntegrand_eq_sum_propNoiseFactor (a b tk tl s : ℝ) (i j : Fin 2) :
    twoTimeCovIntegrand a b tk tl s i j =
      ∑ r : Fin 2, propNoiseFactor a b tk s i r * propNoiseFactor a b tl s j r := by
  have hmat :
      twoTimeCovIntegrand a b tk tl s =
        propNoiseFactor a b tk s * (propNoiseFactor a b tl s)ᵀ := by
    simp only [twoTimeCovIntegrand_def, propNoiseFactor, Matrix.transpose_mul]
    simp only [← Matrix.mul_assoc]
  rw [hmat, Matrix.mul_apply]
  rfl

private lemma intervalIntegral_eq_setIntegral_Ioc_indicator
    {t₀ m t : ℝ} (ht₀m : t₀ ≤ m) (hmt : m ≤ t) (f : ℝ → ℝ) :
    ∫ s in t₀..m, f s = ∫ s in Set.Ioc t₀ t, (Set.Iic m).indicator f s := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Iic,
    intervalIntegral.integral_of_le ht₀m]
  have hset : Set.Ioc t₀ t ∩ Set.Iic m = Set.Ioc t₀ m := by
    ext s
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, le_trans h2 hmt⟩, h2⟩⟩
  rw [hset]

/-- For nonnegative step $\Delta t \ge 0$ and initial time $t_0 \le t - N \Delta t$, the history
block covariance matrix $\boldsymbol{\Sigma}_N(\Delta t)$ is positive semidefinite. -/
theorem historyCov_posSemidef (a b t₀ t Δt : ℝ) (N : ℕ) (hΔt : 0 ≤ Δt)
    (ht : t₀ ≤ t - (N : ℝ) * Δt) :
    (historyCov a b t₀ t Δt N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact historyCov_isSymm a b t₀ t Δt N
  · intro v
    simp only [star_trivial]
    let snap : Fin (N + 1) → ℝ := fun k ↦ t - (k.val : ℝ) * Δt
    have hsnap_ge : ∀ k : Fin (N + 1), t₀ ≤ snap k := by
      intro k
      have hk : (k.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
      have hmul : (k.val : ℝ) * Δt ≤ (N : ℝ) * Δt := mul_le_mul_of_nonneg_right hk hΔt
      dsimp [snap]
      linarith
    have hsnap_le : ∀ k : Fin (N + 1), snap k ≤ t := by
      intro k
      have hmul : 0 ≤ (k.val : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg _) hΔt
      dsimp [snap]
      linarith
    let φ : (Fin (N + 1) × Fin 2) → Fin 2 → ℝ → ℝ :=
      fun p r ↦ (Set.Iic (snap p.1)).indicator (fun s ↦ propNoiseFactor a b (snap p.1) s p.2 r)
    let ψ : (Fin (N + 1) × Fin 2) → (Fin (N + 1) × Fin 2) → Fin 2 → ℝ → ℝ :=
      fun p q r ↦
        (Set.Iic (snap p.1) ∩ Set.Iic (snap q.1)).indicator
          (fun s ↦ (v p * propNoiseFactor a b (snap p.1) s p.2 r) *
            (v q * propNoiseFactor a b (snap q.1) s q.2 r))
    have hψ_eq : ∀ p q r s, ψ p q r s = (v p * φ p r s) * (v q * φ q r s) := by
      intro p q r s
      by_cases hp : s ≤ snap p.1 <;> by_cases hq : s ≤ snap q.1 <;>
        simp [ψ, φ, hp, hq]
    have hψ_int : ∀ p q r, IntegrableOn (ψ p q r) (Set.Ioc t₀ t) volume := by
      intro p q r
      have hcont :
          Continuous (fun s : ℝ ↦ (v p * propNoiseFactor a b (snap p.1) s p.2 r) *
            (v q * propNoiseFactor a b (snap q.1) s q.2 r)) :=
        (continuous_const.mul (propNoiseFactor_continuous a b (snap p.1) p.2 r)).mul
          (continuous_const.mul (propNoiseFactor_continuous a b (snap q.1) q.2 r))
      exact hcont.integrableOn_Ioc.indicator (measurableSet_Iic.inter measurableSet_Iic)
    have hquad :
        v ⬝ᵥ (historyCov a b t₀ t Δt N *ᵥ v) =
          ∫ s in Set.Ioc t₀ t, ∑ r : Fin 2, (∑ p, v p * φ p r s) ^ 2 := by
      have hsum_eq :
          (fun s ↦ ∑ r : Fin 2, (∑ p, v p * φ p r s) ^ 2) =
            fun s ↦ ∑ p, ∑ q, ∑ r : Fin 2, ψ p q r s := by
        ext s
        calc
          ∑ r : Fin 2, (∑ p, v p * φ p r s) ^ 2 =
              ∑ r : Fin 2, ∑ p, ∑ q, (v p * φ p r s) * (v q * φ q r s) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
          _ = ∑ p, ∑ q, ∑ r : Fin 2, ψ p q r s := by
            simp_rw [← hψ_eq]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm]
      rw [hsum_eq,
        MeasureTheory.integral_finsetSum _ (fun p _ ↦
          MeasureTheory.integrable_finsetSum _ fun q _ ↦
            MeasureTheory.integrable_finsetSum _ fun r _ ↦ hψ_int p q r)]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ (fun q _ ↦
        MeasureTheory.integrable_finsetSum _ fun r _ ↦ hψ_int p q r)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ (fun r _ ↦ hψ_int p q r)]
      symm
      have hmin_ge : t₀ ≤ min (snap p.1) (snap q.1) := le_min (hsnap_ge p.1) (hsnap_ge q.1)
      have hmin_le : min (snap p.1) (snap q.1) ≤ t := le_trans (min_le_left _ _) (hsnap_le p.1)
      have hinter : Set.Iic (snap p.1) ∩ Set.Iic (snap q.1) =
          Set.Iic (min (snap p.1) (snap q.1)) := Set.Iic_inter_Iic
      have hterm : ∀ r : Fin 2,
          ∫ s in Set.Ioc t₀ t, ψ p q r s =
            v p * (v q * ∫ s in t₀..min (snap p.1) (snap q.1),
              propNoiseFactor a b (snap p.1) s p.2 r *
                propNoiseFactor a b (snap q.1) s q.2 r) := by
        intro r
        have hψr : ψ p q r =
            (Set.Iic (min (snap p.1) (snap q.1))).indicator
              (fun s ↦ (v p * propNoiseFactor a b (snap p.1) s p.2 r) *
                (v q * propNoiseFactor a b (snap q.1) s q.2 r)) := by
          dsimp [ψ]
          rw [hinter]
        rw [hψr, ← intervalIntegral_eq_setIntegral_Ioc_indicator hmin_ge hmin_le]
        have hmul :
            (fun s ↦ (v p * propNoiseFactor a b (snap p.1) s p.2 r) *
              (v q * propNoiseFactor a b (snap q.1) s q.2 r)) =
              fun s ↦ (v p * v q) *
                (propNoiseFactor a b (snap p.1) s p.2 r *
                  propNoiseFactor a b (snap q.1) s q.2 r) := by
          ext s
          ring
        rw [hmul, intervalIntegral.integral_const_mul]
        ring
      have hsum_r :
          ∑ r : Fin 2, ∫ s in Set.Ioc t₀ t, ψ p q r s =
            ∑ r : Fin 2, v p * (v q * ∫ s in t₀..min (snap p.1) (snap q.1),
              propNoiseFactor a b (snap p.1) s p.2 r *
                propNoiseFactor a b (snap q.1) s q.2 r) :=
        Finset.sum_congr rfl fun r _ ↦ hterm r
      rw [hsum_r]
      have hcont_r : ∀ r : Fin 2,
          IntervalIntegrable
            (fun s ↦ propNoiseFactor a b (snap p.1) s p.2 r *
              propNoiseFactor a b (snap q.1) s q.2 r)
            volume t₀ (min (snap p.1) (snap q.1)) := fun r ↦
        ((propNoiseFactor_continuous a b (snap p.1) p.2 r).mul
          (propNoiseFactor_continuous a b (snap q.1) q.2 r)).intervalIntegrable _ _
      calc
        ∑ r : Fin 2,
            v p * (v q * ∫ s in t₀..min (snap p.1) (snap q.1),
              propNoiseFactor a b (snap p.1) s p.2 r *
                propNoiseFactor a b (snap q.1) s q.2 r) =
            v p * (v q * ∑ r : Fin 2, ∫ s in t₀..min (snap p.1) (snap q.1),
              propNoiseFactor a b (snap p.1) s p.2 r *
                propNoiseFactor a b (snap q.1) s q.2 r) := by
          simp_rw [← Finset.mul_sum]
        _ = v p * (v q * ∫ s in t₀..min (snap p.1) (snap q.1),
              ∑ r : Fin 2, propNoiseFactor a b (snap p.1) s p.2 r *
                propNoiseFactor a b (snap q.1) s q.2 r) := by
          simp_rw [Fin.sum_univ_two]
          rw [intervalIntegral.integral_add (hcont_r 0) (hcont_r 1)]
        _ = v p * (historyCov a b t₀ t Δt N p q * v q) := by
          simp_rw [← twoTimeCovIntegrand_eq_sum_propNoiseFactor]
          rw [historyCov_apply, ← twoTimeCov_apply]
          dsimp [snap]
          ring
    rw [hquad]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun s _ ↦
      Finset.sum_nonneg fun r _ ↦ sq_nonneg _

end Papers.arxiv_2201_04642
