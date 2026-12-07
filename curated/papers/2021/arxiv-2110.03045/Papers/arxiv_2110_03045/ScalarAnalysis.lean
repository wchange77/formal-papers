module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix G. Jones, Gideon Simpson, "Iterate
   Averaging, the Kalman Filter, and 3DVAR for Linear Inverse Problem", arXiv:2110.03045,
   https://arxiv.org/abs/2110.03045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2110_03045.FilterAlgebra

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of the Scalar 3DVAR and Kalman Filter Problems

Formalization of Section 3 of Jones and Simpson (`arXiv:2110.03045`):
non-convergence of unaveraged scalar 3DVAR (Theorem 1.5 `\label{t:3dvarnoconverge}`), bias and
variance bounds for iterate-averaged scalar 3DVAR (Propositions 3.1 `\label{p:bias1dbound}`,
3.2 `\label{p:var1dbound}`, and Theorem 3.3 `\label{scalarbound}`), and bias/variance comparison
for the iterate-averaged scalar Kalman filter (Theorem 1.10 `\label{t:kalmaniter}`, including a
disproof of the unguarded variance inequality at $n = 2$ and its sharp non-asymptotic repair).

## Main declarations

* `Papers.arxiv_2110_03045.gaussianWhiteNoiseMeasure`,
  `Papers.arxiv_2110_03045.isWhiteNoise_gaussianWhiteNoiseMeasure`: infinite-product Gaussian
  i.i.d. white-noise measure $\bigotimes_{t \in \mathbb{Z}} \mathcal{N}(0, \gamma^2)$.
* `Papers.arxiv_2110_03045.scalarThreeDVar_mse_succ`,
  `Papers.arxiv_2110_03045.scalarThreeDVar_mse_ge`: Theorem 1.5.
* `Papers.arxiv_2110_03045.scalarThreeDVar_iterateAvg_mse_eq`: exact bias-variance MSE
  decomposition for iterate-averaged scalar 3DVAR (`\eqref{e:bias1d2}`).
* `Papers.arxiv_2110_03045.scalarThreeDVar_bias_sq_le`: Proposition 3.1.
* `Papers.arxiv_2110_03045.scalarThreeDVar_var_mse_le`: Proposition 3.2.
* `Papers.arxiv_2110_03045.scalarThreeDVar_iterateAvg_mse_le`:
  Theorem 3.3.
* `Papers.arxiv_2110_03045.scalarKalman_iterateAvg_bias_ge`: bias inequality of Theorem 1.10.
* `Papers.arxiv_2110_03045.not_forall_scalarKalman_iterateAvg_variance_ge`,
  `Papers.arxiv_2110_03045.scalarKalman_iterateAvg_variance_ge_mul`: counterexample ($n = 2$)
  and sharp lower bound repairing Theorem 1.10.

## Source correspondence

Corresponds to Section 3 (`\label{s:scalar}`, lines 609--741) and Theorems 1.5 and 1.10 of
`main.tex` (`arXiv:2110.03045`).

## Formalization Notes

In Theorem 1.10 (`\label{t:kalmaniter}`, line 456 of `main.tex`), the inequality
$\mathrm{Var}(\bar{m}_n) \ge \mathrm{Var}(m_n)$ does not hold for all $n \ge 1$: in line 728,
$\bar{\eta}_k = \frac{1}{k} \sum_{j=1}^k \eta_j$ was expanded without the $1/k$ factor. For
$A = \Sigma = \alpha = \gamma = 1$, $u^\dagger = m_0 = 0$, and $n = 2$,
$\mathrm{Var}(\bar{m}_2) = 29/144 < 2/9 = \mathrm{Var}(m_2)$
(`not_forall_scalarKalman_iterateAvg_variance_ge`). The sharp lower bound
$\mathrm{Var}(\bar{m}_n) \ge \frac{(n+1)(2n+1)}{6n^2} \mathrm{Var}(m_n) \ge
\frac{1}{3} \mathrm{Var}(m_n)$ holds for all $n \ge 1$
(`scalarKalman_iterateAvg_variance_ge_mul`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_03045

/-! ### Gaussian White Noise and Linear Combination Moments -/

section WhiteNoiseMoments

/-- Variance parameter $\gamma^2 \in \mathbb{R}_{\ge 0}$ for centered Gaussian white noise. -/
def gaussianNoiseVar (γ : ℝ) : ℝ≥0 :=
  ⟨γ ^ 2, sq_nonneg γ⟩

/-- Infinite product of centered real Gaussian distributions $\mathcal{N}(0, \gamma^2)$ over
$\mathbb{Z}$, providing an explicit i.i.d. Gaussian noise space. -/
noncomputable def gaussianWhiteNoiseMeasure (γ : ℝ) : Measure (ℤ → ℝ) :=
  Measure.infinitePi (fun _ : ℤ ↦ gaussianReal 0 (gaussianNoiseVar γ))

/-- `gaussianWhiteNoiseMeasure γ` is a probability measure. -/
instance instIsProbabilityMeasureGaussianWhiteNoiseMeasure (γ : ℝ) :
    IsProbabilityMeasure (gaussianWhiteNoiseMeasure γ) := by
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℤ ↦ gaussianReal 0 (gaussianNoiseVar γ)))
  infer_instance

/-- The coordinate process `(t, ω) ↦ ω t` under `gaussianWhiteNoiseMeasure γ` is weak white
noise with innovation variance $\gamma^2$. -/
theorem isWhiteNoise_gaussianWhiteNoiseMeasure (γ : ℝ) :
    IsWhiteNoise (fun (t : ℤ) (ω : ℤ → ℝ) ↦ ω t) (γ ^ 2) (gaussianWhiteNoiseMeasure γ) := by
  have hmap :
      ∀ t : ℤ, (gaussianWhiteNoiseMeasure γ).map (fun ω : ℤ → ℝ ↦ ω t) =
        gaussianReal 0 (gaussianNoiseVar γ) := fun t ↦
    Measure.infinitePi_map_eval (fun _ : ℤ ↦ gaussianReal 0 (gaussianNoiseVar γ)) t
  have hL2 : ∀ t : ℤ, MemLp (fun ω : ℤ → ℝ ↦ ω t) 2 (gaussianWhiteNoiseMeasure γ) := by
    intro t
    have hmem : MemLp id (2 : ℝ≥0) (gaussianReal 0 (gaussianNoiseVar γ)) := memLp_id_gaussianReal 2
    rw [← hmap t] at hmem
    exact (memLp_map_measure_iff hmem.aestronglyMeasurable
      (measurable_pi_apply t).aemeasurable).mp hmem
  have hmean : ∀ t : ℤ, ∫ ω, ω t ∂(gaussianWhiteNoiseMeasure γ) = 0 := by
    intro t
    have hint :
        ∫ ω, ω t ∂(gaussianWhiteNoiseMeasure γ) =
          ∫ x, x ∂((gaussianWhiteNoiseMeasure γ).map (fun ω : ℤ → ℝ ↦ ω t)) :=
      (integral_map (φ := fun ω : ℤ → ℝ ↦ ω t) (f := fun x : ℝ ↦ x)
        (measurable_pi_apply t).aemeasurable measurable_id'.aestronglyMeasurable).symm
    rw [hint, hmap t, integral_id_gaussianReal]
  have hvar : ∀ t : ℤ, Var[fun ω : ℤ → ℝ ↦ ω t; gaussianWhiteNoiseMeasure γ] = γ ^ 2 := by
    intro t
    rw [← variance_id_map (measurable_pi_apply t).aemeasurable, hmap t, variance_id_gaussianReal]
    rfl
  have hind : iIndepFun (fun (t : ℤ) (ω : ℤ → ℝ) ↦ ω t) (gaussianWhiteNoiseMeasure γ) :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ gaussianReal 0 (gaussianNoiseVar γ))
      (X := fun _ : ℤ ↦ id) (fun _ ↦ measurable_id)
  exact ⟨hL2, hmean, hvar, fun t s hts ↦ (hind.indepFun hts).covariance_eq_zero (hL2 t) (hL2 s)⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Any finite linear combination of 1-indexed white-noise terms belongs to $L^2(\mu)$. -/
theorem memLp_whiteNoise_range {η : ℤ → Ω → ℝ} {σSq : ℝ}
    (hη : IsWhiteNoise η σSq μ) (c : ℕ → ℝ) (n : ℕ) :
    MemLp (fun ω ↦ ∑ j ∈ Finset.range n, c j * η ((j + 1 : ℕ) : ℤ) ω) 2 μ := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add ((hη.memLp _).const_mul (c m))

variable [IsProbabilityMeasure μ]

/-- A finite linear combination of 1-indexed white-noise terms has zero expectation. -/
theorem integral_whiteNoise_range {η : ℤ → Ω → ℝ} {σSq : ℝ}
    (hη : IsWhiteNoise η σSq μ) (c : ℕ → ℝ) (n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range n, c j * η ((j + 1 : ℕ) : ℤ) ω) ∂μ = 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add ((memLp_whiteNoise_range hη c m).integrable one_le_two)
      (((hη.memLp _).const_mul (c m)).integrable one_le_two),
      ih, integral_const_mul, hη.integral_eq_zero, mul_zero, add_zero]

private theorem integral_whiteNoise_range_mul {η : ℤ → Ω → ℝ} {σSq : ℝ}
    (hη : IsWhiteNoise η σSq μ) (c : ℕ → ℝ) (m k : ℕ) (hmk : m ≤ k) :
    ∫ ω, (∑ j ∈ Finset.range m, c j * η ((j + 1 : ℕ) : ℤ) ω) *
      (c k * η ((k + 1 : ℕ) : ℤ) ω) ∂μ = 0 := by
  induction m with
  | zero => simp
  | succ r ih =>
    simp_rw [Finset.sum_range_succ]
    have hsplit :
        (fun ω ↦
          ((∑ j ∈ Finset.range r, c j * η ((j + 1 : ℕ) : ℤ) ω) +
            c r * η ((r + 1 : ℕ) : ℤ) ω) * (c k * η ((k + 1 : ℕ) : ℤ) ω)) =
        fun ω ↦
          (∑ j ∈ Finset.range r, c j * η ((j + 1 : ℕ) : ℤ) ω) *
            (c k * η ((k + 1 : ℕ) : ℤ) ω) +
          (c r * c k) * (η ((r + 1 : ℕ) : ℤ) ω * η ((k + 1 : ℕ) : ℤ) ω) := by
      ext ω
      ring
    rw [hsplit, integral_add
      (f := fun ω ↦
        (∑ j ∈ Finset.range r, c j * η ((j + 1 : ℕ) : ℤ) ω) *
          (c k * η ((k + 1 : ℕ) : ℤ) ω))
      (g := fun ω ↦
        (c r * c k) * (η ((r + 1 : ℕ) : ℤ) ω * η ((k + 1 : ℕ) : ℤ) ω))
      ((memLp_whiteNoise_range hη c r).integrable_mul ((hη.memLp _).const_mul (c k)))
      (((hη.memLp _).integrable_mul (hη.memLp _)).const_mul (c r * c k)),
      ih (by omega), integral_const_mul, hη.integral_mul_eq_zero (by omega), mul_zero, add_zero]

/-- The second moment of $\sum_{j=0}^{n-1} c_j \eta_{j+1}$ under weak white noise of variance
$\sigma^2$ equals $\sigma^2 \sum_{j=0}^{n-1} c_j^2$. -/
theorem integral_sq_whiteNoise_range {η : ℤ → Ω → ℝ} {σSq : ℝ}
    (hη : IsWhiteNoise η σSq μ) (c : ℕ → ℝ) (n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range n, c j * η ((j + 1 : ℕ) : ℤ) ω) ^ 2 ∂μ =
      σSq * ∑ j ∈ Finset.range n, (c j) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range m, c j * η ((j + 1 : ℕ) : ℤ) ω
    let X : Ω → ℝ := fun ω ↦ c m * η ((m + 1 : ℕ) : ℤ) ω
    have hS : MemLp S 2 μ := memLp_whiteNoise_range hη c m
    have hX : MemLp X 2 μ := (hη.memLp _).const_mul (c m)
    have hexp :
        (fun ω ↦ (S ω + X ω) ^ 2) =
          fun ω ↦ ((S ω) ^ 2 + 2 * (S ω * X ω)) + (X ω) ^ 2 := by
      ext ω
      ring
    have hSX : ∫ ω, S ω * X ω ∂μ = 0 := integral_whiteNoise_range_mul hη c m m le_rfl
    have hX2 : ∫ ω, (X ω) ^ 2 ∂μ = σSq * (c m) ^ 2 := by
      have hxsq : (fun ω ↦ (X ω) ^ 2) = fun ω ↦ (c m) ^ 2 * (η ((m + 1 : ℕ) : ℤ) ω) ^ 2 := by
        ext ω
        dsimp only [X]
        ring
      rw [hxsq, integral_const_mul, hη.integral_sq_eq, mul_comm]
    rw [hexp,
      integral_add (f := fun ω ↦ (S ω) ^ 2 + 2 * (S ω * X ω)) (g := fun ω ↦ (X ω) ^ 2)
        (hS.integrable_sq.add ((hS.integrable_mul hX).const_mul 2)) hX.integrable_sq,
      integral_add (f := fun ω ↦ (S ω) ^ 2) (g := fun ω ↦ 2 * (S ω * X ω))
        hS.integrable_sq ((hS.integrable_mul hX).const_mul 2),
      integral_const_mul, hSX, mul_zero, add_zero, ih, hX2, mul_add]

/-- Second moment of a deterministic shift plus a white-noise linear combination:
$\mathbb{E}[(d + \sum_{j=0}^{n-1} c_j \eta_{j+1})^2] = d^2 + \sigma^2 \sum_{j=0}^{n-1} c_j^2$. -/
theorem integral_sq_const_add_whiteNoise_range {η : ℤ → Ω → ℝ} {σSq : ℝ}
    (hη : IsWhiteNoise η σSq μ) (d : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    ∫ ω, (d + ∑ j ∈ Finset.range n, c j * η ((j + 1 : ℕ) : ℤ) ω) ^ 2 ∂μ =
      d ^ 2 + σSq * ∑ j ∈ Finset.range n, (c j) ^ 2 := by
  let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, c j * η ((j + 1 : ℕ) : ℤ) ω
  have hS_mem : MemLp S 2 μ := memLp_whiteNoise_range hη c n
  have hS_int : Integrable S μ := hS_mem.integrable one_le_two
  have hS2_int : Integrable (fun ω ↦ (S ω) ^ 2) μ := hS_mem.integrable_sq
  have hexp :
      (fun ω ↦ (d + S ω) ^ 2) =
        fun ω ↦ (d ^ 2 + (2 * d) * S ω) + (S ω) ^ 2 := by
    ext ω
    ring
  rw [hexp,
    integral_add (f := fun ω ↦ d ^ 2 + (2 * d) * S ω) (g := fun ω ↦ (S ω) ^ 2)
      ((integrable_const (d ^ 2)).add (hS_int.const_mul (2 * d))) hS2_int,
    integral_add (f := fun _ ↦ d ^ 2) (g := fun ω ↦ (2 * d) * S ω)
      (integrable_const (d ^ 2)) (hS_int.const_mul (2 * d)),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_whiteNoise_range hη c n, mul_zero, add_zero, integral_sq_whiteNoise_range hη c n]

/-- Variance of a deterministic shift plus a white-noise linear combination:
$\mathrm{Var}(d + \sum_{j=0}^{n-1} c_j \eta_{j+1}) = \sigma^2 \sum_{j=0}^{n-1} c_j^2$. -/
theorem variance_const_add_whiteNoise_range {η : ℤ → Ω → ℝ} {σSq : ℝ}
    (hη : IsWhiteNoise η σSq μ) (d : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    Var[fun ω ↦ d + ∑ j ∈ Finset.range n, c j * η ((j + 1 : ℕ) : ℤ) ω; μ] =
      σSq * ∑ j ∈ Finset.range n, (c j) ^ 2 := by
  have hmem :
      MemLp (fun ω ↦ d + ∑ j ∈ Finset.range n, c j * η ((j + 1 : ℕ) : ℤ) ω) 2 μ :=
    (memLp_const d).add (memLp_whiteNoise_range hη c n)
  have hint :
      ∫ ω, (d + ∑ j ∈ Finset.range n, c j * η ((j + 1 : ℕ) : ℤ) ω) ∂μ = d := by
    rw [integral_add (f := fun _ ↦ d)
      (g := fun ω ↦ ∑ j ∈ Finset.range n, c j * η ((j + 1 : ℕ) : ℤ) ω)
      (integrable_const d) ((memLp_whiteNoise_range hη c n).integrable one_le_two),
      integral_const, probReal_univ, one_smul, integral_whiteNoise_range hη c n, add_zero]
  rw [variance_eq_sub hmem, hint]
  simp only [Pi.pow_apply, integral_sq_const_add_whiteNoise_range hη d c n, add_sub_cancel_left]

end WhiteNoiseMoments

/-! ### Section 3.1: Scalar 3DVAR -/

section ScalarThreeDVar

/-- Single step of the scalar 3DVAR iteration
$u_n = \mathcal{K} y_n + (1 - \mathcal{K} A) u_{n-1}$. -/
def scalarThreeDVarStep (K A u y : ℝ) : ℝ :=
  K * y + (1 - K * A) * u

/-- Sequence of scalar 3DVAR iterates $u_0, u_1, \dots$ starting from $u_0$. -/
def scalarThreeDVarSeq (K A u₀ : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => u₀
  | n + 1 => scalarThreeDVarStep K A (scalarThreeDVarSeq K A u₀ y n) (y (n + 1))

/-- Equivalence between `scalarThreeDVarSeq` and `threeDVarSeq` with `LinearMap.mulLeft ℝ`. -/
theorem scalarThreeDVarSeq_eq_threeDVarSeq (K A u₀ : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    scalarThreeDVarSeq K A u₀ y n =
      threeDVarSeq (LinearMap.mulLeft ℝ K) (LinearMap.mulLeft ℝ A) u₀ y n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [scalarThreeDVarSeq, scalarThreeDVarStep, ih, threeDVarSeq_succ,
      LinearMap.mulLeft_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    ring

/-- Unrolled expansion of the scalar 3DVAR error $u_n - u^\dagger$ when
$y_j = A u^\dagger + \eta_j$. -/
theorem scalarThreeDVar_error_eq (K A u₀ u_true : ℝ) (η : ℕ → ℝ) (n : ℕ) :
    scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η j) n - u_true =
      (1 - K * A) ^ n * (u₀ - u_true) +
        ∑ j ∈ Finset.range n, ((1 - K * A) ^ (n - 1 - j) * K) * η (j + 1) := by
  induction n with
  | zero => simp [scalarThreeDVarSeq]
  | succ m ih =>
    simp only [scalarThreeDVarSeq, scalarThreeDVarStep]
    have hstep :
        K * (A * u_true + η (m + 1)) +
          (1 - K * A) * scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η j) m - u_true =
        K * η (m + 1) +
          (1 - K * A) * (scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η j) m - u_true) := by
      ring
    rw [hstep, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
      mul_add, Finset.mul_sum, pow_succ']
    have hsum :
        ∑ x ∈ Finset.range m,
          (1 - K * A) * ((1 - K * A) ^ (m - 1 - x) * K * η (x + 1)) =
        ∑ x ∈ Finset.range m, (1 - K * A) ^ (m - x) * K * η (x + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.mp hx
      have hexp : m - 1 - x + 1 = m - x := by omega
      calc
        (1 - K * A) * ((1 - K * A) ^ (m - 1 - x) * K * η (x + 1)) =
            ((1 - K * A) ^ (m - 1 - x) * (1 - K * A)) * K * η (x + 1) := by ring
        _ = (1 - K * A) ^ (m - 1 - x + 1) * K * η (x + 1) := by rw [pow_succ]
        _ = (1 - K * A) ^ (m - x) * K * η (x + 1) := by rw [hexp]
    rw [hsum]
    ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Theorem 1.5 (`\label{t:3dvarnoconverge}`, lines 309--315 & proof lines 620--636):
unaveraged scalar 3DVAR satisfies the exact mean-square recursion
$\mathbb{E}[|u_{n+1} - u^\dagger|^2] = \mathcal{K}^2 \gamma^2 + (1 - \mathcal{K} A)^2
\mathbb{E}[|u_n - u^\dagger|^2]$. -/
theorem scalarThreeDVar_mse_succ (K A u₀ u_true γ : ℝ) {η : ℤ → Ω → ℝ}
    (hη : IsWhiteNoise η (γ ^ 2) μ) (n : ℕ) :
    ∫ ω, (scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η (j : ℤ) ω) (n + 1) - u_true) ^ 2 ∂μ =
      K ^ 2 * γ ^ 2 + (1 - K * A) ^ 2 *
        ∫ ω, (scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η (j : ℤ) ω) n - u_true) ^ 2 ∂μ := by
  have h1 :
      ∀ ω, scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η (j : ℤ) ω) (n + 1) - u_true =
        (1 - K * A) ^ (n + 1) * (u₀ - u_true) +
          ∑ j ∈ Finset.range (n + 1),
            ((1 - K * A) ^ (n + 1 - 1 - j) * K) * η ((j + 1 : ℕ) : ℤ) ω := by
    intro ω
    simpa using scalarThreeDVar_error_eq K A u₀ u_true (fun j ↦ η (j : ℤ) ω) (n + 1)
  have h0 :
      ∀ ω, scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η (j : ℤ) ω) n - u_true =
        (1 - K * A) ^ n * (u₀ - u_true) +
          ∑ j ∈ Finset.range n,
            ((1 - K * A) ^ (n - 1 - j) * K) * η ((j + 1 : ℕ) : ℤ) ω := by
    intro ω
    simpa using scalarThreeDVar_error_eq K A u₀ u_true (fun j ↦ η (j : ℤ) ω) n
  simp_rw [h1, h0]
  rw [integral_sq_const_add_whiteNoise_range hη, integral_sq_const_add_whiteNoise_range hη,
    Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  have hsum :
      ∑ x ∈ Finset.range n, ((1 - K * A) ^ (n - x) * K) ^ 2 =
        (1 - K * A) ^ 2 * ∑ x ∈ Finset.range n, ((1 - K * A) ^ (n - 1 - x) * K) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.mp hx
    have hexp : n - x = n - 1 - x + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [hsum]
  ring

/-- Theorem 1.5: for every $n \ge 1$, the mean-square error of
unaveraged scalar 3DVAR satisfies $\mathbb{E}[|u_n - u^\dagger|^2] \ge \gamma^2 \mathcal{K}^2$. -/
theorem scalarThreeDVar_mse_ge (K A u₀ u_true γ : ℝ) {η : ℤ → Ω → ℝ}
    (hη : IsWhiteNoise η (γ ^ 2) μ) {n : ℕ} (hn : 1 ≤ n) :
    γ ^ 2 * K ^ 2 ≤
      ∫ ω, (scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η (j : ℤ) ω) n - u_true) ^ 2 ∂μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [scalarThreeDVar_mse_succ K A u₀ u_true γ hη m]
  have hnonneg :
      0 ≤ (1 - K * A) ^ 2 *
        ∫ ω, (scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η (j : ℤ) ω) m - u_true) ^ 2 ∂μ :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith [show K ^ 2 * γ ^ 2 = γ ^ 2 * K ^ 2 by ring]

/-- Exact mean-square error decomposition (`\eqref{e:bias1d2}` and Section 3.1) for
iterate-averaged scalar 3DVAR with gain $K = \frac{A \Sigma}{\alpha + A^2 \Sigma}$. -/
theorem scalarThreeDVar_iterateAvg_mse_eq (A sigma α γ u₀ u_true : ℝ)
    (hsigma : 0 < sigma) (hα : 0 < α) {η : ℤ → Ω → ℝ} (hη : IsWhiteNoise η (γ ^ 2) μ)
    {n : ℕ} (hn : 1 ≤ n) :
    let K : ℝ := A * sigma / (α + A ^ 2 * sigma)
    ∫ ω, (iterateAvg (scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η (j : ℤ) ω)) n -
      u_true) ^ 2 ∂μ =
        ((α / (n : ℝ)) * qFilter n α (A ^ 2 * sigma) * (u₀ - u_true)) ^ 2 +
          (γ ^ 2 * (A * sigma) ^ 2 / (n : ℝ) ^ 2) *
            ∑ j ∈ Finset.range n, qFilter (j + 1) α (A ^ 2 * sigma) ^ 2 := by
  intro K
  have hd : 0 < α + A ^ 2 * sigma := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1KA : 1 - K * A = α * (α + A ^ 2 * sigma)⁻¹ := by
    simp only [K]
    field_simp [hd.ne']
    ring
  have hK_eq : K = α⁻¹ * (A * sigma * rFilter 1 α (A ^ 2 * sigma)) := by
    rw [rFilter_def, pow_one]
    simp only [K]
    field_simp [hα.ne', hd.ne']
  have herr :
      ∀ ω, iterateAvg (scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η (j : ℤ) ω)) n -
        u_true =
          (α / (n : ℝ)) * qFilter n α (A ^ 2 * sigma) * (u₀ - u_true) +
            ∑ j ∈ Finset.range n,
              (((n : ℝ)⁻¹) * A * sigma * qFilter (n - j) α (A ^ 2 * sigma)) *
                η ((j + 1 : ℕ) : ℤ) ω := by
    intro ω
    have hsub :
        iterateAvg (scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η (j : ℤ) ω)) n - u_true =
          iterateAvg (fun k ↦
            threeDVarSeq (LinearMap.mulLeft ℝ K) (LinearMap.mulLeft ℝ A) u₀
              (fun j ↦ A * u_true + η (j : ℤ) ω) k - u_true) n := by
      simp only [iterateAvg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, smul_eq_mul, scalarThreeDVarSeq_eq_threeDVarSeq]
      field_simp [hn_pos.ne']
    rw [hsub]
    have herr0 := iterateAvg_threeDVarErrorSeq_eq
      (LinearMap.mulLeft ℝ K) (LinearMap.mulLeft ℝ A) u₀ u_true (fun j ↦ η (j : ℤ) ω) n
    simp only [LinearMap.mulLeft_apply] at herr0
    rw [herr0]
    have hbias :
        threeDVarBiasTerm (LinearMap.mulLeft ℝ K) (LinearMap.mulLeft ℝ A) (u₀ - u_true) n =
          (α / (n : ℝ)) * qFilter n α (A ^ 2 * sigma) * (u₀ - u_true) := by
      have hb := threeDVarBiasTerm_eq_qFilter
        (LinearMap.mulLeft ℝ K) (LinearMap.mulLeft ℝ A)
        (LinearMap.id (R := ℝ) (M := ℝ)) (LinearMap.id (R := ℝ) (M := ℝ))
        (fun k ↦ LinearMap.mulLeft ℝ (rFilter k α (A ^ 2 * sigma)))
        (fun k ↦ LinearMap.mulLeft ℝ (qFilter k α (A ^ 2 * sigma)))
        α (u₀ - u_true) n
        (by
          simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
            LinearMap.mulLeft_apply]
          rw [rFilter_def, pow_one]
          calc
            u₀ - u_true - K * (A * (u₀ - u_true)) = (1 - K * A) * (u₀ - u_true) := by ring
            _ = α * (α + A ^ 2 * sigma)⁻¹ * (u₀ - u_true) := by rw [h1KA])
        (fun k w ↦ by
          simp only [LinearMap.mulLeft_apply, LinearMap.id_apply]
          rw [rFilter_def]
          have hpow_apply :
              ∀ x : ℝ,
                ((LinearMap.id (R := ℝ) (M := ℝ) -
                  (LinearMap.mulLeft ℝ K).comp (LinearMap.mulLeft ℝ A)) ^ k) x =
                (1 - K * A) ^ k * x := by
            induction k with
            | zero => intro x; simp
            | succ m ihm =>
              intro x
              rw [pow_succ', mul_apply_eq_comp, ihm]
              simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
                LinearMap.mulLeft_apply]
              ring
          rw [hpow_apply, h1KA, mul_pow, rFilter_def, pow_succ']
          ring)
        (fun w ↦ by
          simp only [LinearMap.mulLeft_apply, smul_eq_mul]
          rw [← Finset.sum_mul, sum_rFilter_eq_mul_qFilter n hα.ne']
          ring)
      simpa [LinearMap.mulLeft_apply, smul_eq_mul, mul_assoc] using hb
    have hvar :
        threeDVarVarTerm (LinearMap.mulLeft ℝ K) (LinearMap.mulLeft ℝ A)
          (fun j ↦ η (j : ℤ) ω) n =
          ∑ j ∈ Finset.range n,
            (((n : ℝ)⁻¹) * A * sigma * qFilter (n - j) α (A ^ 2 * sigma)) *
              η ((j + 1 : ℕ) : ℤ) ω := by
      have hv := threeDVarVarTerm_eq_qFilter
        (LinearMap.mulLeft ℝ K) (LinearMap.mulLeft ℝ A)
        (LinearMap.id (R := ℝ) (M := ℝ)) (LinearMap.mulLeft ℝ (A * sigma))
        (fun k ↦ LinearMap.mulLeft ℝ (rFilter k α (A ^ 2 * sigma)))
        (fun k ↦ LinearMap.mulLeft ℝ (qFilter k α (A ^ 2 * sigma)))
        α hα.ne' (fun j ↦ η (j : ℤ) ω) n
        (fun y ↦ by
          simp only [LinearMap.mulLeft_apply, LinearMap.id_apply, smul_eq_mul]
          rw [hK_eq]
          ring)
        (fun k w ↦ by
          simp only [LinearMap.mulLeft_apply, LinearMap.id_apply]
          rw [rFilter_def]
          have hpow_apply :
              ∀ x : ℝ,
                ((LinearMap.id (R := ℝ) (M := ℝ) -
                  (LinearMap.mulLeft ℝ K).comp (LinearMap.mulLeft ℝ A)) ^ k) x =
                (1 - K * A) ^ k * x := by
            induction k with
            | zero => intro x; simp
            | succ m ihm =>
              intro x
              rw [pow_succ', mul_apply_eq_comp, ihm]
              simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
                LinearMap.mulLeft_apply]
              ring
          rw [hpow_apply, h1KA, mul_pow, rFilter_def, pow_succ']
          ring)
        (fun m w ↦ by
          simp only [LinearMap.mulLeft_apply, smul_eq_mul]
          rw [← Finset.sum_mul, sum_rFilter_eq_mul_qFilter m hα.ne']
          ring)
      rw [hv]
      simp only [LinearMap.id_apply, LinearMap.mulLeft_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hvar, hbias, add_comm]
  simp_rw [herr]
  rw [integral_sq_const_add_whiteNoise_range hη]
  congr 1
  have hrev :
      ∑ j ∈ Finset.range n,
        (((n : ℝ)⁻¹) * A * sigma * qFilter (n - j) α (A ^ 2 * sigma)) ^ 2 =
      (((n : ℝ)⁻¹) * A * sigma) ^ 2 *
        ∑ j ∈ Finset.range n, qFilter (j + 1) α (A ^ 2 * sigma) ^ 2 := by
    have hfactor :
        ∑ j ∈ Finset.range n,
          (((n : ℝ)⁻¹) * A * sigma * qFilter (n - j) α (A ^ 2 * sigma)) ^ 2 =
        (((n : ℝ)⁻¹) * A * sigma) ^ 2 *
          ∑ j ∈ Finset.range n, qFilter (n - j) α (A ^ 2 * sigma) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor]
    congr 1
    have hbij :
        ∑ j ∈ Finset.range n, qFilter (n - j) α (A ^ 2 * sigma) ^ 2 =
          ∑ j ∈ Finset.range n, qFilter (j + 1) α (A ^ 2 * sigma) ^ 2 := by
      refine Finset.sum_bij (fun (j : ℕ) _ ↦ n - 1 - j) ?_ ?_ ?_ ?_
      · intro (j : ℕ) hj
        have hj' : j < n := Finset.mem_range.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro (j₁ : ℕ) hj₁ (j₂ : ℕ) hj₂ h_eq
        have hj₁' : j₁ < n := Finset.mem_range.mp hj₁
        have hj₂' : j₂ < n := Finset.mem_range.mp hj₂
        omega
      · intro (m : ℕ) hm
        have hm' : m < n := Finset.mem_range.mp hm
        refine ⟨n - 1 - m, Finset.mem_range.mpr (by omega), ?_⟩
        omega
      · intro (j : ℕ) hj
        have hj' : j < n := Finset.mem_range.mp hj
        congr 2
        omega
    exact hbij
  rw [hrev]
  ring

/-- Proposition 3.1 (`\label{p:bias1dbound}`, lines 655--661):
for $0 \le \tau_{\mathrm{b}} \le 1$,
$$|\bar{I}_n^{\mathrm{bias}}|^2 \le (A^2 \Sigma)^{-2 \tau_{\mathrm{b}}} |v_0|^2
  \left(\frac{n}{\alpha}\right)^{-2 \tau_{\mathrm{b}}}.$$ -/
theorem scalarThreeDVar_bias_sq_le (A sigma α v₀ τ_b : ℝ)
    (hA : A ≠ 0) (hsigma : 0 < sigma) (hα : 0 < α)
    (hτ0 : 0 ≤ τ_b) (hτ1 : τ_b ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ((α / (n : ℝ)) * qFilter n α (A ^ 2 * sigma) * v₀) ^ 2 ≤
      (A ^ 2 * sigma) ^ (-2 * τ_b) * v₀ ^ 2 * ((n : ℝ) / α) ^ (-2 * τ_b) := by
  have hlam : 0 < A ^ 2 * sigma := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hq_nonneg : 0 ≤ qFilter n α (A ^ 2 * sigma) := qFilter_nonneg n hα hlam.le
  have hq_bound := rpow_mul_qFilter_le_of_le_one n hα hlam.le hτ0 hτ1
  have hstep :
      0 ≤ (α / (n : ℝ)) * qFilter n α (A ^ 2 * sigma) ∧
        (α / (n : ℝ)) * qFilter n α (A ^ 2 * sigma) ≤
          (A ^ 2 * sigma) ^ (-τ_b) * ((n : ℝ) / α) ^ (-τ_b) := by
    refine ⟨by positivity, ?_⟩
    calc
      (α / (n : ℝ)) * qFilter n α (A ^ 2 * sigma) =
          ((n : ℝ) / α)⁻¹ * ((A ^ 2 * sigma) ^ (-τ_b) * (A ^ 2 * sigma) ^ τ_b) *
            qFilter n α (A ^ 2 * sigma) := by
        rw [← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero]
        field_simp [hn_pos.ne', hα.ne']
      _ = ((n : ℝ) / α)⁻¹ * (A ^ 2 * sigma) ^ (-τ_b) *
            ((A ^ 2 * sigma) ^ τ_b * qFilter n α (A ^ 2 * sigma)) := by ring
      _ ≤ ((n : ℝ) / α)⁻¹ * (A ^ 2 * sigma) ^ (-τ_b) * ((n : ℝ) / α) ^ (1 - τ_b) := by
        gcongr
      _ = (A ^ 2 * sigma) ^ (-τ_b) * (((n : ℝ) / α) ^ (-1 : ℝ) * ((n : ℝ) / α) ^ (1 - τ_b)) := by
        rw [Real.rpow_neg_one]
        ring
      _ = (A ^ 2 * sigma) ^ (-τ_b) * ((n : ℝ) / α) ^ (-τ_b) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) / α)]
        ring_nf
  calc
    ((α / (n : ℝ)) * qFilter n α (A ^ 2 * sigma) * v₀) ^ 2 =
        ((α / (n : ℝ)) * qFilter n α (A ^ 2 * sigma)) ^ 2 * v₀ ^ 2 := by ring
    _ ≤ ((A ^ 2 * sigma) ^ (-τ_b) * ((n : ℝ) / α) ^ (-τ_b)) ^ 2 * v₀ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hstep.1 hstep.2 2) (sq_nonneg v₀)
    _ = ((A ^ 2 * sigma) ^ (-τ_b)) ^ 2 * v₀ ^ 2 * (((n : ℝ) / α) ^ (-τ_b)) ^ 2 := by ring
    _ = (A ^ 2 * sigma) ^ (-2 * τ_b) * v₀ ^ 2 * ((n : ℝ) / α) ^ (-2 * τ_b) := by
      rw [← Real.rpow_natCast ((A ^ 2 * sigma) ^ (-τ_b)) 2,
        ← Real.rpow_mul hlam.le,
        ← Real.rpow_natCast (((n : ℝ) / α) ^ (-τ_b)) 2,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) / α)]
      ring_nf

/-- Proposition 3.2 (`\label{p:var1dbound}`, lines 665--685):
for $\tau_{\mathrm{v}} \in [0, 1]$,
$$\mathbb{E}[|\bar{I}_n^{\mathrm{var}}|^2] \le \frac{\Sigma \gamma^2}{\alpha}
  (A^2 \Sigma)^{-\tau_{\mathrm{v}}} \left(\frac{n}{\alpha}\right)^{-\tau_{\mathrm{v}}}.$$ -/
theorem scalarThreeDVar_var_mse_le (A sigma α γ τ_v : ℝ)
    (hA : A ≠ 0) (hsigma : 0 < sigma) (hα : 0 < α)
    (hτ0 : 0 ≤ τ_v) (hτ1 : τ_v ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (γ ^ 2 * (A * sigma) ^ 2 / (n : ℝ) ^ 2) *
        ∑ j ∈ Finset.range n, qFilter (j + 1) α (A ^ 2 * sigma) ^ 2 ≤
      (sigma * γ ^ 2 / α) * (A ^ 2 * sigma) ^ (-τ_v) * ((n : ℝ) / α) ^ (-τ_v) := by
  have hlam : 0 < A ^ 2 * sigma := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ (1 + τ_v) / 2 := by linarith
  have hp1 : (1 + τ_v) / 2 ≤ 1 := by linarith
  have hterm :
      ∀ j ∈ Finset.range n,
        qFilter (j + 1) α (A ^ 2 * sigma) ^ 2 ≤
          (A ^ 2 * sigma) ^ (-(1 + τ_v)) * (((j + 1 : ℕ) : ℝ) / α) ^ (1 - τ_v) := by
    intro j _
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    have hq_nonneg : 0 ≤ qFilter (j + 1) α (A ^ 2 * sigma) := qFilter_nonneg (j + 1) hα hlam.le
    have hqb := rpow_mul_qFilter_le_of_le_one (j + 1) hα hlam.le hp0 hp1
    have hq_le :
        qFilter (j + 1) α (A ^ 2 * sigma) ≤
          (A ^ 2 * sigma) ^ (-((1 + τ_v) / 2)) * (((j + 1 : ℕ) : ℝ) / α) ^ (1 - (1 + τ_v) / 2) := by
      calc
        qFilter (j + 1) α (A ^ 2 * sigma) =
            (A ^ 2 * sigma) ^ (-((1 + τ_v) / 2)) *
              ((A ^ 2 * sigma) ^ ((1 + τ_v) / 2) * qFilter (j + 1) α (A ^ 2 * sigma)) := by
          rw [← mul_assoc, ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ (A ^ 2 * sigma) ^ (-((1 + τ_v) / 2)) *
              (((j + 1 : ℕ) : ℝ) / α) ^ (1 - (1 + τ_v) / 2) := by
          gcongr
    calc
      qFilter (j + 1) α (A ^ 2 * sigma) ^ 2 ≤
          ((A ^ 2 * sigma) ^ (-((1 + τ_v) / 2)) *
            (((j + 1 : ℕ) : ℝ) / α) ^ (1 - (1 + τ_v) / 2)) ^ 2 := by
        gcongr
      _ = ((A ^ 2 * sigma) ^ (-((1 + τ_v) / 2))) ^ 2 *
            ((((j + 1 : ℕ) : ℝ) / α) ^ (1 - (1 + τ_v) / 2)) ^ 2 := by ring
      _ = (A ^ 2 * sigma) ^ (-(1 + τ_v)) * (((j + 1 : ℕ) : ℝ) / α) ^ (1 - τ_v) := by
        rw [← Real.rpow_natCast ((A ^ 2 * sigma) ^ (-((1 + τ_v) / 2))) 2,
          ← Real.rpow_mul hlam.le,
          ← Real.rpow_natCast ((((j + 1 : ℕ) : ℝ) / α) ^ (1 - (1 + τ_v) / 2)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / α)]
        ring_nf
  have hsum_le :
      ∑ j ∈ Finset.range n, qFilter (j + 1) α (A ^ 2 * sigma) ^ 2 ≤
        (A ^ 2 * sigma) ^ (-(1 + τ_v)) * ((n : ℝ) * ((n : ℝ) / α) ^ (1 - τ_v)) := by
    calc
      ∑ j ∈ Finset.range n, qFilter (j + 1) α (A ^ 2 * sigma) ^ 2 ≤
          ∑ j ∈ Finset.range n,
            (A ^ 2 * sigma) ^ (-(1 + τ_v)) * (((j + 1 : ℕ) : ℝ) / α) ^ (1 - τ_v) :=
        Finset.sum_le_sum hterm
      _ = (A ^ 2 * sigma) ^ (-(1 + τ_v)) *
            ∑ j ∈ Finset.range n, (((j + 1 : ℕ) : ℝ) / α) ^ (1 - τ_v) := by
        rw [← Finset.mul_sum]
      _ ≤ (A ^ 2 * sigma) ^ (-(1 + τ_v)) *
            ∑ _j ∈ Finset.range n, ((n : ℝ) / α) ^ (1 - τ_v) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_)
          (Real.rpow_nonneg hlam.le _)
        have hj' : j < n := Finset.mem_range.mp hj
        have hj1 : j + 1 ≤ n := Nat.succ_le_of_lt hj'
        have hle : ((j + 1 : ℕ) : ℝ) / α ≤ (n : ℝ) / α := by
          gcongr
        exact Real.rpow_le_rpow (by positivity) hle (sub_nonneg.mpr hτ1)
      _ = (A ^ 2 * sigma) ^ (-(1 + τ_v)) * ((n : ℝ) * ((n : ℝ) / α) ^ (1 - τ_v)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (γ ^ 2 * (A * sigma) ^ 2 / (n : ℝ) ^ 2) *
        ∑ j ∈ Finset.range n, qFilter (j + 1) α (A ^ 2 * sigma) ^ 2 ≤
      (γ ^ 2 * (A * sigma) ^ 2 / (n : ℝ) ^ 2) *
        ((A ^ 2 * sigma) ^ (-(1 + τ_v)) * ((n : ℝ) * ((n : ℝ) / α) ^ (1 - τ_v))) := by
      gcongr
    _ = (sigma * γ ^ 2 / α) *
          ((A ^ 2 * sigma) ^ (1 : ℝ) * (A ^ 2 * sigma) ^ (-(1 + τ_v))) *
          (((n : ℝ) / α) ^ (-1 : ℝ) * ((n : ℝ) / α) ^ (1 - τ_v)) := by
      rw [Real.rpow_one, Real.rpow_neg_one]
      field_simp [hn_pos.ne', hα.ne', hA, hsigma.ne']
    _ = (sigma * γ ^ 2 / α) * (A ^ 2 * sigma) ^ (-τ_v) * ((n : ℝ) / α) ^ (-τ_v) := by
      rw [← Real.rpow_add hlam, ← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) / α)]
      ring_nf

/-- Theorem 3.3 (`\label{scalarbound}`, lines 640--646):
for iterate-averaged scalar 3DVAR with $\tau_{\mathrm{b}}, \tau_{\mathrm{v}} \in [0, 1]$,
$$\mathbb{E}[|\bar{u}_n - u^\dagger|^2] \le (A^2 \Sigma)^{-2 \tau_{\mathrm{b}}} |v_0|^2
  \left(\frac{n}{\alpha}\right)^{-2 \tau_{\mathrm{b}}} + \frac{\Sigma \gamma^2}{\alpha}
  (A^2 \Sigma)^{-\tau_{\mathrm{v}}} \left(\frac{n}{\alpha}\right)^{-\tau_{\mathrm{v}}}.$$ -/
theorem scalarThreeDVar_iterateAvg_mse_le (A sigma α γ u₀ u_true τ_b τ_v : ℝ)
    (hA : A ≠ 0) (hsigma : 0 < sigma) (hα : 0 < α)
    (hτb0 : 0 ≤ τ_b) (hτb1 : τ_b ≤ 1) (hτv0 : 0 ≤ τ_v) (hτv1 : τ_v ≤ 1)
    {η : ℤ → Ω → ℝ} (hη : IsWhiteNoise η (γ ^ 2) μ) {n : ℕ} (hn : 1 ≤ n) :
    let K : ℝ := A * sigma / (α + A ^ 2 * sigma)
    ∫ ω, (iterateAvg (scalarThreeDVarSeq K A u₀ (fun j ↦ A * u_true + η (j : ℤ) ω)) n -
      u_true) ^ 2 ∂μ ≤
        (A ^ 2 * sigma) ^ (-2 * τ_b) * (u₀ - u_true) ^ 2 * ((n : ℝ) / α) ^ (-2 * τ_b) +
          (sigma * γ ^ 2 / α) * (A ^ 2 * sigma) ^ (-τ_v) * ((n : ℝ) / α) ^ (-τ_v) := by
  dsimp only
  rw [scalarThreeDVar_iterateAvg_mse_eq A sigma α γ u₀ u_true hsigma hα hη hn]
  exact add_le_add
    (scalarThreeDVar_bias_sq_le A sigma α (u₀ - u_true) τ_b hA hsigma hα hτb0 hτb1 hn)
    (scalarThreeDVar_var_mse_le A sigma α γ τ_v hA hsigma hα hτv0 hτv1 hn)

end ScalarThreeDVar

/-! ### Section 3.2: Scalar Kalman Filter and Theorem 1.10 -/

section ScalarKalman

/-- Exact decomposition of $m_n - u^\dagger$ into bias and innovation sum (line 706):
$$m_n - u^\dagger = \frac{\alpha}{\alpha + n A^2 \sigma}(m_0 - u^\dagger)
  + \sum_{j=1}^n \frac{A \sigma}{\alpha + n A^2 \sigma} \eta_j.$$ -/
theorem scalarKalmanMean_sub_eq (A sigma α γ m₀ u_true : ℝ) (η : ℕ → ℝ)
    (hsigma : 0 < sigma) (hα : 0 < α) (hγ : 0 < γ) (n : ℕ) :
    scalarKalmanMean A sigma α γ m₀ (fun j ↦ A * u_true + η j) n - u_true =
      (α / (α + n * A ^ 2 * sigma)) * (m₀ - u_true) +
        ∑ j ∈ Finset.range n, (A * sigma / (α + n * A ^ 2 * sigma)) * η (j + 1) := by
  rw [scalarKalmanMean_eq A sigma α γ m₀ _ hsigma hα hγ n, iterateAvg_def, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul]
  have hd : 0 < α + n * A ^ 2 * sigma := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [div_self hα.ne']
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← Finset.mul_sum]
    field_simp [hd.ne', hn_ne]
    ring

/-- Unrolling the Cesàro average $\bar{m}_n - u^\dagger$ in terms of individual innovations
$\eta_1, \dots, \eta_n$ (corrected lines 716 and 728--729 of `main.tex`). -/
theorem iterateAvg_scalarKalmanMean_sub_eq (A sigma α γ m₀ u_true : ℝ) (η : ℕ → ℝ)
    (hsigma : 0 < sigma) (hα : 0 < α) (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    iterateAvg (fun k ↦ scalarKalmanMean A sigma α γ m₀ (fun j ↦ A * u_true + η j) k) n -
      u_true =
        (((n : ℝ)⁻¹) * ∑ k ∈ Finset.range n,
          α / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * (m₀ - u_true) +
        ∑ j ∈ Finset.range n,
          (((n : ℝ)⁻¹) * ∑ k ∈ Finset.Ico j n,
            A * sigma / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * η (j + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub :
      iterateAvg (fun k ↦ scalarKalmanMean A sigma α γ m₀ (fun j ↦ A * u_true + η j) k) n -
        u_true =
      ((n : ℝ)⁻¹) * ∑ k ∈ Finset.range n,
        (scalarKalmanMean A sigma α γ m₀ (fun j ↦ A * u_true + η j) (k + 1) - u_true) := by
    simp only [iterateAvg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, smul_eq_mul]
    field_simp [hn_pos.ne']
  rw [hsub]
  simp_rw [scalarKalmanMean_sub_eq A sigma α γ m₀ u_true η hsigma hα hγ]
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  · rw [← Finset.sum_mul]
    ring
  · have hsigma1 :
        ∑ k ∈ Finset.range n,
          ∑ j ∈ Finset.range (k + 1),
            (A * sigma / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * η (j + 1) =
        ∑ p ∈ (Finset.range n).sigma (fun k ↦ Finset.range (k + 1)),
          (A * sigma / (α + ((p.1 + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * η (p.2 + 1) := by
      rw [Finset.sum_sigma]
    have hsigma2 :
        ∑ j ∈ Finset.range n,
          ∑ k ∈ Finset.Ico j n,
            (A * sigma / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * η (j + 1) =
        ∑ q ∈ (Finset.range n).sigma (fun j ↦ Finset.Ico j n),
          (A * sigma / (α + ((q.2 + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * η (q.1 + 1) := by
      rw [Finset.sum_sigma]
    have hswap :
        ∑ p ∈ (Finset.range n).sigma (fun k ↦ Finset.range (k + 1)),
          (A * sigma / (α + ((p.1 + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * η (p.2 + 1) =
        ∑ q ∈ (Finset.range n).sigma (fun j ↦ Finset.Ico j n),
          (A * sigma / (α + ((q.2 + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * η (q.1 + 1) := by
      refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
        ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨ha, hb⟩
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩ <;>
          dsimp only at * <;> omega
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h_eq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h_eq ⊢
        exact ⟨h_eq.2, h_eq.1⟩
      · rintro ⟨a, b⟩ hq
        rcases Finset.mem_sigma.mp hq with ⟨ha, hb⟩
        have ha' := Finset.mem_range.mp ha
        rcases Finset.mem_Ico.mp hb with ⟨hab, hbn⟩
        refine ⟨⟨b, a⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, rfl⟩ <;>
          dsimp only at * <;> omega
      · intro _ _
        rfl
    rw [hsigma1, hswap, ← hsigma2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, mul_assoc]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Expectation of the scalar Kalman filter error $\mathbb{E}[m_n] - u^\dagger$ (line 711). -/
theorem integral_scalarKalmanMean_sub (A sigma α γ m₀ u_true : ℝ)
    (hsigma : 0 < sigma) (hα : 0 < α) (hγ : 0 < γ) {η : ℤ → Ω → ℝ}
    (hη : IsWhiteNoise η (γ ^ 2) μ) (n : ℕ) :
    ∫ ω, (scalarKalmanMean A sigma α γ m₀ (fun j ↦ A * u_true + η (j : ℤ) ω) n - u_true) ∂μ =
      (α / (α + n * A ^ 2 * sigma)) * (m₀ - u_true) := by
  have herr :
      ∀ ω, scalarKalmanMean A sigma α γ m₀ (fun j ↦ A * u_true + η (j : ℤ) ω) n - u_true =
        (α / (α + n * A ^ 2 * sigma)) * (m₀ - u_true) +
          ∑ j ∈ Finset.range n, (A * sigma / (α + n * A ^ 2 * sigma)) * η ((j + 1 : ℕ) : ℤ) ω := by
    intro ω
    simpa using scalarKalmanMean_sub_eq A sigma α γ m₀ u_true (fun j ↦ η (j : ℤ) ω) hsigma hα hγ n
  simp_rw [herr]
  rw [integral_add (integrable_const _)
    ((memLp_whiteNoise_range hη _ n).integrable one_le_two),
    integral_const, probReal_univ, one_smul, integral_whiteNoise_range hη _ n, add_zero]

/-- Variance of the scalar Kalman filter estimate $\mathrm{Var}(m_n)$ (line 712). -/
theorem variance_scalarKalmanMean (A sigma α γ m₀ u_true : ℝ)
    (hsigma : 0 < sigma) (hα : 0 < α) (hγ : 0 < γ) {η : ℤ → Ω → ℝ}
    (hη : IsWhiteNoise η (γ ^ 2) μ) (n : ℕ) :
    Var[fun ω ↦ scalarKalmanMean A sigma α γ m₀ (fun j ↦ A * u_true + η (j : ℤ) ω) n; μ] =
      (n : ℝ) * (A * sigma / (α + n * A ^ 2 * sigma)) ^ 2 * γ ^ 2 := by
  have hshift :
      (fun ω ↦ scalarKalmanMean A sigma α γ m₀ (fun j ↦ A * u_true + η (j : ℤ) ω) n) =
        fun ω ↦ (u_true + (α / (α + n * A ^ 2 * sigma)) * (m₀ - u_true)) +
          ∑ j ∈ Finset.range n, (A * sigma / (α + n * A ^ 2 * sigma)) * η ((j + 1 : ℕ) : ℤ) ω := by
    ext ω
    have h1 := scalarKalmanMean_sub_eq A sigma α γ m₀ u_true
      (fun j ↦ η (j : ℤ) ω) hsigma hα hγ n
    linarith
  rw [hshift, variance_const_add_whiteNoise_range hη]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Expectation of the iterate-averaged scalar Kalman filter error
$\mathbb{E}[\bar{m}_n] - u^\dagger$ (line 716). -/
theorem integral_iterateAvg_scalarKalmanMean_sub (A sigma α γ m₀ u_true : ℝ)
    (hsigma : 0 < sigma) (hα : 0 < α) (hγ : 0 < γ) {η : ℤ → Ω → ℝ}
    (hη : IsWhiteNoise η (γ ^ 2) μ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (iterateAvg (fun k ↦ scalarKalmanMean A sigma α γ m₀
      (fun j ↦ A * u_true + η (j : ℤ) ω) k) n - u_true) ∂μ =
        (((n : ℝ)⁻¹) * ∑ k ∈ Finset.range n,
          α / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * (m₀ - u_true) := by
  have herr :
      ∀ ω, iterateAvg (fun k ↦ scalarKalmanMean A sigma α γ m₀
        (fun j ↦ A * u_true + η (j : ℤ) ω) k) n - u_true =
          (((n : ℝ)⁻¹) * ∑ k ∈ Finset.range n,
            α / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * (m₀ - u_true) +
          ∑ j ∈ Finset.range n,
            (((n : ℝ)⁻¹) * ∑ k ∈ Finset.Ico j n,
              A * sigma / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * η ((j + 1 : ℕ) : ℤ) ω := by
    intro ω
    simpa using iterateAvg_scalarKalmanMean_sub_eq A sigma α γ m₀ u_true
      (fun j ↦ η (j : ℤ) ω) hsigma hα hγ hn
  simp_rw [herr]
  rw [integral_add (integrable_const _)
    ((memLp_whiteNoise_range hη _ n).integrable one_le_two),
    integral_const, probReal_univ, one_smul, integral_whiteNoise_range hη _ n, add_zero]

/-- Exact variance of the iterate-averaged scalar Kalman filter estimate
$\mathrm{Var}(\bar{m}_n)$ (corrected line 735 of `main.tex`). -/
theorem variance_iterateAvg_scalarKalmanMean (A sigma α γ m₀ u_true : ℝ)
    (hsigma : 0 < sigma) (hα : 0 < α) (hγ : 0 < γ) {η : ℤ → Ω → ℝ}
    (hη : IsWhiteNoise η (γ ^ 2) μ) {n : ℕ} (hn : 1 ≤ n) :
    Var[fun ω ↦ iterateAvg (fun k ↦ scalarKalmanMean A sigma α γ m₀
      (fun j ↦ A * u_true + η (j : ℤ) ω) k) n; μ] =
        (γ ^ 2 / (n : ℝ) ^ 2) * ∑ j ∈ Finset.range n,
          (∑ k ∈ Finset.Ico j n, A * sigma / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) ^ 2 := by
  have hshift :
      (fun ω ↦ iterateAvg (fun k ↦ scalarKalmanMean A sigma α γ m₀
        (fun j ↦ A * u_true + η (j : ℤ) ω) k) n) =
        fun ω ↦ (u_true + (((n : ℝ)⁻¹) * ∑ k ∈ Finset.range n,
          α / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * (m₀ - u_true)) +
          ∑ j ∈ Finset.range n,
            (((n : ℝ)⁻¹) * ∑ k ∈ Finset.Ico j n,
              A * sigma / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) * η ((j + 1 : ℕ) : ℤ) ω := by
    ext ω
    have h1 := iterateAvg_scalarKalmanMean_sub_eq A sigma α γ m₀ u_true
      (fun j ↦ η (j : ℤ) ω) hsigma hα hγ hn
    linarith
  rw [hshift, variance_const_add_whiteNoise_range hη]
  have hfactor :
      ∑ j ∈ Finset.range n,
        (((n : ℝ)⁻¹) * ∑ k ∈ Finset.Ico j n,
          A * sigma / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) ^ 2 =
      ((n : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.range n,
        (∑ k ∈ Finset.Ico j n, A * sigma / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfactor]
  ring

/-- Theorem 1.10 (`\label{t:kalmaniter}`, bias inequality, line 455):
for all $n \ge 1$, $|\mathbb{E}[\bar{m}_n] - u^\dagger| \ge |\mathbb{E}[m_n] - u^\dagger|$. -/
theorem scalarKalman_iterateAvg_bias_ge (A sigma α γ m₀ u_true : ℝ)
    (hsigma : 0 < sigma) (hα : 0 < α) (hγ : 0 < γ) {η : ℤ → Ω → ℝ}
    (hη : IsWhiteNoise η (γ ^ 2) μ) {n : ℕ} (hn : 1 ≤ n) :
    |∫ ω, (scalarKalmanMean A sigma α γ m₀ (fun j ↦ A * u_true + η (j : ℤ) ω) n - u_true) ∂μ| ≤
      |∫ ω, (iterateAvg (fun k ↦ scalarKalmanMean A sigma α γ m₀
        (fun j ↦ A * u_true + η (j : ℤ) ω) k) n - u_true) ∂μ| := by
  rw [integral_scalarKalmanMean_sub A sigma α γ m₀ u_true hsigma hα hγ hη n,
    integral_iterateAvg_scalarKalmanMean_sub A sigma α γ m₀ u_true hsigma hα hγ hη hn,
    abs_mul, abs_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_n : 0 < α + (n : ℝ) * A ^ 2 * sigma := by positivity
  have hAs : 0 ≤ A ^ 2 * sigma := mul_nonneg (sq_nonneg A) hsigma.le
  have hsum_ge :
      (n : ℝ) * (α / (α + (n : ℝ) * A ^ 2 * sigma)) ≤
        ∑ k ∈ Finset.range n, α / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma) := by
    calc
      (n : ℝ) * (α / (α + (n : ℝ) * A ^ 2 * sigma)) =
          ∑ _k ∈ Finset.range n, α / (α + (n : ℝ) * A ^ 2 * sigma) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range n, α / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        have hd_k : 0 < α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma := by positivity
        refine div_le_div_of_nonneg_left hα.le hd_k ?_
        have hle : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith
  have hL : 0 ≤ α / (α + (n : ℝ) * A ^ 2 * sigma) := by positivity
  have hR : 0 ≤ ((n : ℝ)⁻¹) * ∑ k ∈ Finset.range n,
      α / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity)
  rw [abs_of_nonneg hL, abs_of_nonneg hR]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc
    α / (α + (n : ℝ) * A ^ 2 * sigma) =
        ((n : ℝ)⁻¹) * ((n : ℝ) * (α / (α + (n : ℝ) * A ^ 2 * sigma))) := by
      field_simp [hn_pos.ne']
    _ ≤ ((n : ℝ)⁻¹) * ∑ k ∈ Finset.range n, α / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma) := by
      gcongr

/-- Disproof of the unguarded variance inequality in Theorem 1.10
(`\label{t:kalmaniter}`, line 456): for $A = \Sigma = \alpha = \gamma = 1$, $m_0 = u^\dagger = 0$,
and $n = 2$ under Gaussian white noise, $\mathrm{Var}(\bar{m}_2) = \frac{29}{144} < \frac{2}{9} =
\mathrm{Var}(m_2)$. -/
theorem not_forall_scalarKalman_iterateAvg_variance_ge :
    ¬ ∀ (A sigma α γ m₀ u_true : ℝ) (n : ℕ),
      0 < sigma → 0 < α → 0 < γ → 1 ≤ n →
        Var[fun ω : ℤ → ℝ ↦ scalarKalmanMean A sigma α γ m₀
          (fun j ↦ A * u_true + ω (j : ℤ)) n; gaussianWhiteNoiseMeasure γ] ≤
        Var[fun ω : ℤ → ℝ ↦ iterateAvg (fun k ↦ scalarKalmanMean A sigma α γ m₀
          (fun j ↦ A * u_true + ω (j : ℤ)) k) n; gaussianWhiteNoiseMeasure γ] := by
  intro hall
  have h2 := hall 1 1 1 1 0 0 2 zero_lt_one zero_lt_one zero_lt_one (by decide)
  have hwn := isWhiteNoise_gaussianWhiteNoiseMeasure 1
  rw [variance_scalarKalmanMean 1 1 1 1 0 0 zero_lt_one zero_lt_one zero_lt_one hwn 2,
    variance_iterateAvg_scalarKalmanMean 1 1 1 1 0 0 zero_lt_one zero_lt_one zero_lt_one
      hwn (by decide)] at h2
  norm_num [Finset.sum_range_succ, Finset.sum_Ico_succ_top] at h2

/-- Sharp non-asymptotic repair of the variance inequality in Theorem 1.10:
for every $n \ge 1$ and all $A \in \mathbb{R}$, $\Sigma, \alpha, \gamma > 0$,
$$\mathrm{Var}(\bar{m}_n) \ge \frac{(n + 1)(2n + 1)}{6 n^2} \mathrm{Var}(m_n)
  \ge \frac{1}{3} \mathrm{Var}(m_n).$$ -/
theorem scalarKalman_iterateAvg_variance_ge_mul (A sigma α γ m₀ u_true : ℝ)
    (hsigma : 0 < sigma) (hα : 0 < α) (hγ : 0 < γ) {η : ℤ → Ω → ℝ}
    (hη : IsWhiteNoise η (γ ^ 2) μ) {n : ℕ} (hn : 1 ≤ n) :
    (((n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) / (6 * (n : ℝ) ^ 2)) *
        Var[fun ω ↦ scalarKalmanMean A sigma α γ m₀ (fun j ↦ A * u_true + η (j : ℤ) ω) n; μ] ≤
      Var[fun ω ↦ iterateAvg (fun k ↦ scalarKalmanMean A sigma α γ m₀
        (fun j ↦ A * u_true + η (j : ℤ) ω) k) n; μ] := by
  have hsum_sq_id :
      (∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℝ) ^ 2) * 6 =
        (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) := by
    clear hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have hsum_sq_nat :
      (∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) ^ 2) * 6 =
        (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) := by
    have hrev :
        ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) ^ 2 =
          ∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun (j : ℕ) _ ↦ n - 1 - j) ?_ ?_ ?_ ?_
      · intro (j : ℕ) hj
        have hj' : j < n := Finset.mem_range.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro (j₁ : ℕ) hj₁ (j₂ : ℕ) hj₂ h_eq
        have hj₁' : j₁ < n := Finset.mem_range.mp hj₁
        have hj₂' : j₂ < n := Finset.mem_range.mp hj₂
        omega
      · intro (m : ℕ) hm
        have hm' : m < n := Finset.mem_range.mp hm
        refine ⟨n - 1 - m, Finset.mem_range.mpr (by omega), ?_⟩
        omega
      · intro (j : ℕ) hj
        have hj' : j < n := Finset.mem_range.mp hj
        congr 2
        omega
    rw [hrev]
    exact hsum_sq_id
  rw [variance_scalarKalmanMean A sigma α γ m₀ u_true hsigma hα hγ hη n,
    variance_iterateAvg_scalarKalmanMean A sigma α γ m₀ u_true hsigma hα hγ hη hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_n : 0 < α + (n : ℝ) * A ^ 2 * sigma := by positivity
  have hAs : 0 ≤ A ^ 2 * sigma := mul_nonneg (sq_nonneg A) hsigma.le
  have hinner :
      ∀ j ∈ Finset.range n,
        (((n - j : ℕ) : ℝ) * (A * sigma / (α + (n : ℝ) * A ^ 2 * sigma))) ^ 2 ≤
          (∑ k ∈ Finset.Ico j n, A * sigma / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) ^ 2 := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hcoeff :
        ∀ k ∈ Finset.Ico j n,
          1 / (α + (n : ℝ) * A ^ 2 * sigma) ≤
            1 / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma) := by
      intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨_, hkn⟩
      have hd_k : 0 < α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma := by positivity
      refine one_div_le_one_div_of_le hd_k ?_
      have hle : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    have hsum_ge :
        ((n - j : ℕ) : ℝ) * (1 / (α + (n : ℝ) * A ^ 2 * sigma)) ≤
          ∑ k ∈ Finset.Ico j n, 1 / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma) := by
      calc
        ((n - j : ℕ) : ℝ) * (1 / (α + (n : ℝ) * A ^ 2 * sigma)) =
            ∑ _k ∈ Finset.Ico j n, 1 / (α + (n : ℝ) * A ^ 2 * sigma) := by
          simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico j n, 1 / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma) :=
          Finset.sum_le_sum hcoeff
    have hrewrite :
        (∑ k ∈ Finset.Ico j n, A * sigma / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) ^ 2 =
          (A * sigma) ^ 2 *
            (∑ k ∈ Finset.Ico j n, 1 / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) ^ 2 := by
      have hpull :
          ∑ k ∈ Finset.Ico j n, A * sigma / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma) =
            (A * sigma) * ∑ k ∈ Finset.Ico j n, 1 / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hpull]
      ring
    rw [hrewrite]
    calc
      (((n - j : ℕ) : ℝ) * (A * sigma / (α + (n : ℝ) * A ^ 2 * sigma))) ^ 2 =
          (A * sigma) ^ 2 *
            (((n - j : ℕ) : ℝ) * (1 / (α + (n : ℝ) * A ^ 2 * sigma))) ^ 2 := by ring
      _ ≤ (A * sigma) ^ 2 *
            (∑ k ∈ Finset.Ico j n, 1 / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) ^ 2 := by
        gcongr
  calc
    (((n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) / (6 * (n : ℝ) ^ 2)) *
        ((n : ℝ) * (A * sigma / (α + (n : ℝ) * A ^ 2 * sigma)) ^ 2 * γ ^ 2) =
      (γ ^ 2 / (n : ℝ) ^ 2) *
        ∑ j ∈ Finset.range n,
          (((n - j : ℕ) : ℝ) * (A * sigma / (α + (n : ℝ) * A ^ 2 * sigma))) ^ 2 := by
      have hfactor :
          ∑ j ∈ Finset.range n,
            (((n - j : ℕ) : ℝ) * (A * sigma / (α + (n : ℝ) * A ^ 2 * sigma))) ^ 2 =
          (∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) ^ 2) *
            (A * sigma / (α + (n : ℝ) * A ^ 2 * sigma)) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfactor]
      have h6 : ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) ^ 2 =
          (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) / 6 := by
        linarith
      rw [h6]
      field_simp [hn_pos.ne']
    _ ≤ (γ ^ 2 / (n : ℝ) ^ 2) * ∑ j ∈ Finset.range n,
          (∑ k ∈ Finset.Ico j n, A * sigma / (α + ((k + 1 : ℕ) : ℝ) * A ^ 2 * sigma)) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ hinner j hj) (by positivity)

end ScalarKalman

end Papers.arxiv_2110_03045
