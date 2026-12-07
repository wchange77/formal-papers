module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Muca Cirone, Cristopher Salvi,
   "ParallelFlow: Parallelizing Linear Transformers via Flow Discretization", arXiv:2504.00492
   (v1), https://arxiv.org/abs/2504.00492v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_00492.FlowCDE
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Low-Rank Delta Rule Continuous Flow Decomposition

This module formalizes the low-rank Delta Rule continuous-time flow decomposition from
`arXiv:2504.00492v1`, proven under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Given continuous low-rank factor paths $\mathbf{A}, \tilde{\mathbf{A}}, \mathbf{B} :
\mathbb{R} \to \mathbb{R}^{d \times R}$ inducing the rank-$R$ drivers
$\omega'_t = \mathbf{A}_t \mathbf{B}_t^\top$ and $\xi'_t = \tilde{\mathbf{A}}_t \mathbf{B}_t^\top$
in $\mathbb{R}^{d \times d}$, the two-parameter flow factors
$\mathbf{W}_{s,t} = \mathbb{P}_{s,t} \mathbf{A}_t$ and
$\mathbf{U}_{s,t} = \tilde{\mathbf{A}}_t + \bigl(\int_s^t \tilde{\mathbf{A}}_r \mathbf{B}_r^\top
\mathbb{P}_{r,t}\,dr\bigr)\mathbf{A}_t$ in $\mathbb{R}^{d \times R}$ satisfy decoupled Volterra
integral equations and represent the full $d \times d$ CDE flow via
$$\mathbf{S}_t = \mathbf{S}_s + \int_s^t (\mathbf{S}_s \mathbf{W}_{s,r} + \mathbf{U}_{s,r})
\mathbf{B}_r^\top\,dr.$$

## Main declarations

* `Papers.arxiv_2504_00492.lowRankOmegaDeriv` and
  `Papers.arxiv_2504_00492.lowRankXiDeriv`: low-rank matrix drivers
  $\mathbf{A}_t \mathbf{B}_t^\top$ and $\tilde{\mathbf{A}}_t \mathbf{B}_t^\top$.
* `Papers.arxiv_2504_00492.lowRankW` and `Papers.arxiv_2504_00492.lowRankU`:
  low-rank flow factors $\mathbf{W}_{s,t}$ and $\mathbf{U}_{s,t}$ in $\mathbb{R}^{d \times R}$.
* `Papers.arxiv_2504_00492.lowRankW_eq_volterra` and
  `Papers.arxiv_2504_00492.lowRankU_eq_volterra`: Volterra integral equations for
  $\mathbf{W}_{s,t}$ and $\mathbf{U}_{s,t}$.
* `Papers.arxiv_2504_00492.eqOn_lowRankW_of_volterra` and
  `Papers.arxiv_2504_00492.eqOn_lowRankU_of_volterra`: uniqueness of continuous solutions to
  the low-rank Volterra integral equations on compact intervals $[a, b]$.
* `Papers.arxiv_2504_00492.continuous_AB_flow` and
  `Papers.arxiv_2504_00492.continuous_AB_flow_of_volterra`: low-rank flow decomposition on
  $[s, t]$ and on the unit interval $[0, 1]$.
* `Papers.arxiv_2504_00492.lowRankW_one_const_eq_exp` and
  `Papers.arxiv_2504_00492.continuous_AB_flow_one_const_unit`: closed-form exponential
  evaluation in the scalar rank-one case $d = 1, R = 1$.

## Source correspondence

* Section 3.1, Proposition 3.2 (`prop:continuous_AB_flow`, equations (318)--(336)) and unit
  interval specialization (equations (344)--(355)): `lowRankOmegaDeriv`, `lowRankXiDeriv`,
  `lowRankW`, `lowRankU`, `lowRankW_eq_volterra`, `lowRankU_eq_volterra`,
  `continuous_AB_flow`, `continuous_AB_flow_unit`, and `continuous_AB_flow_of_volterra`.
* Appendix A.2, `app:parallelFlows_proofs` (equations (660)--(735)):
  `cdePropagator_left_mul_eq_add_integral_lowRankW`,
  `integral_lowRankXi_mul_cdePropagator_eq_integral_lowRankU`, and `continuous_AB_flow`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_00492

open Set intervalIntegral
open scoped Matrix Matrix.Norms.Operator NNReal Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace

section Helpers

private def rectMulCLM (d R k : ℕ) :
    Matrix (Fin d) (Fin R) ℝ →L[ℝ] Matrix (Fin R) (Fin k) ℝ →L[ℝ] Matrix (Fin d) (Fin k) ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A * B
          map_add' := Matrix.mul_add A
          map_smul' := fun c B ↦ by
            ext i j; simp [Matrix.mul_apply, mul_left_comm, Finset.mul_sum] }
      map_add' := fun A₁ A₂ ↦ by ext i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by
        ext i j; simp [Matrix.mul_apply, Finset.mul_sum] }
    1 fun A B ↦ by simpa [one_mul] using Matrix.linfty_opNorm_mul A B

private lemma continuous_rectMul {d R k : ℕ} {f : ℝ → Matrix (Fin d) (Fin R) ℝ}
    {g : ℝ → Matrix (Fin R) (Fin k) ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun r ↦ f r * g r) :=
  (rectMulCLM d R k).continuous₂.comp (hf.prodMk hg)

private lemma mul_rectIntervalIntegral {d R k : ℕ} {f : ℝ → Matrix (Fin R) (Fin k) ℝ}
    {a b : ℝ} (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (A : Matrix (Fin d) (Fin R) ℝ) :
    A * ∫ r in a..b, f r = ∫ r in a..b, A * f r :=
  ((rectMulCLM d R k A).intervalIntegral_comp_comm hf).symm

private lemma rectIntervalIntegral_mul {d R k : ℕ} {f : ℝ → Matrix (Fin d) (Fin R) ℝ}
    {a b : ℝ} (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (B : Matrix (Fin R) (Fin k) ℝ) :
    (∫ r in a..b, f r) * B = ∫ r in a..b, f r * B :=
  (((rectMulCLM d R k).flip B).intervalIntegral_comp_comm hf).symm

private lemma norm_transpose_le {d R : ℕ} (M : Matrix (Fin d) (Fin R) ℝ) :
    ‖Mᵀ‖ ≤ (d : ℝ) * ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun j : Fin R ↦ ∑ i : Fin d, ‖Mᵀ j i‖₊) ≤
      (d : ℝ≥0) * ‖M‖₊ := by
    refine Finset.sup_le fun j _ ↦ ?_
    calc
      ∑ i : Fin d, ‖Mᵀ j i‖₊
        ≤ ∑ _ : Fin d, ‖M‖₊ :=
          Finset.sum_le_sum fun i _ ↦ by
            exact_mod_cast Matrix.norm_apply_le_linfty_opNorm M i j
      _ = (d : ℝ≥0) * ‖M‖₊ := by simp
  exact_mod_cast hsup

private lemma continuous_matrix_transpose {d R : ℕ} {B : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hB : Continuous B) : Continuous (fun r ↦ (B r)ᵀ) :=
  (LipschitzWith.of_dist_le_mul (f := Matrix.transpose) (K := (d : ℝ≥0)) fun M N ↦ by
    simpa [dist_eq_norm, Matrix.transpose_sub] using norm_transpose_le (M - N)).continuous.comp hB

private def clampIcc (a b t : ℝ) : ℝ := max a (min t b)

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : clampIcc a b t ∈ Set.Icc a b :=
  ⟨le_max_left a _, max_le hab (min_le_right t b)⟩

private lemma clampIcc_of_mem {a b t : ℝ} (ht : t ∈ Set.Icc a b) : clampIcc a b t = t := by
  rw [clampIcc, min_eq_left ht.2, max_eq_right ht.1]

end Helpers

/-! ### Section 1: Low-Rank Matrix Drivers -/

section Drivers

variable {d R : ℕ}

/-- Low-rank state-transition driver `ω'_t = A_t * B_tᵀ` in `ℝ^{d × d}`. -/
@[expose] def lowRankOmegaDeriv (A B : ℝ → Matrix (Fin d) (Fin R) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  A t * (B t)ᵀ

/-- Unfolding lemma for `lowRankOmegaDeriv`. -/
theorem lowRankOmegaDeriv_def (A B : ℝ → Matrix (Fin d) (Fin R) ℝ) (t : ℝ) :
    lowRankOmegaDeriv A B t = A t * (B t)ᵀ := rfl

/-- Low-rank forcing driver `ξ'_t = A_tilde_t * B_tᵀ` in `ℝ^{d × d}`. -/
@[expose] def lowRankXiDeriv (A_tilde B : ℝ → Matrix (Fin d) (Fin R) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  A_tilde t * (B t)ᵀ

/-- Unfolding lemma for `lowRankXiDeriv`. -/
theorem lowRankXiDeriv_def (A_tilde B : ℝ → Matrix (Fin d) (Fin R) ℝ) (t : ℝ) :
    lowRankXiDeriv A_tilde B t = A_tilde t * (B t)ᵀ := rfl

/-- Continuity of `lowRankOmegaDeriv A B` for continuous factor paths `A, B`. -/
theorem continuous_lowRankOmegaDeriv {A B : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA : Continuous A) (hB : Continuous B) : Continuous (lowRankOmegaDeriv A B) :=
  continuous_rectMul hA (continuous_matrix_transpose hB)

/-- Continuity of `lowRankXiDeriv A_tilde B` for continuous factor paths `A_tilde, B`. -/
theorem continuous_lowRankXiDeriv {A_tilde B : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA_tilde : Continuous A_tilde) (hB : Continuous B) :
    Continuous (lowRankXiDeriv A_tilde B) :=
  continuous_rectMul hA_tilde (continuous_matrix_transpose hB)

end Drivers

/-! ### Section 2: Low-Rank Flow Factors `W_{s,t}` and `U_{s,t}` -/

section Factors

variable {d R : ℕ}

/-- Low-rank state-transition flow factor `W_{s,t} = ℙ_{s,t} * A_t` in `ℝ^{d × R}`. -/
@[expose] def lowRankW (A B : ℝ → Matrix (Fin d) (Fin R) ℝ) (s t : ℝ) :
    Matrix (Fin d) (Fin R) ℝ :=
  cdePropagator (lowRankOmegaDeriv A B) s t * A t

/-- Unfolding lemma for `lowRankW`. -/
theorem lowRankW_def (A B : ℝ → Matrix (Fin d) (Fin R) ℝ) (s t : ℝ) :
    lowRankW A B s t = cdePropagator (lowRankOmegaDeriv A B) s t * A t := rfl

/-- At `t = s`, the low-rank factor `lowRankW A B s s` reduces to `A s`. -/
@[simp] theorem lowRankW_self (A B : ℝ → Matrix (Fin d) (Fin R) ℝ) (s : ℝ) :
    lowRankW A B s s = A s := by
  rw [lowRankW_def, cdePropagator_self, Matrix.one_mul]

/-- Low-rank forcing flow factor
`U_{s,t} = A_tilde_t + (∫ r in s..t, A_tilde_r * B_rᵀ * ℙ_{r,t}) * A_t` in `ℝ^{d × R}`. -/
@[expose] def lowRankU (A A_tilde B : ℝ → Matrix (Fin d) (Fin R) ℝ) (s t : ℝ) :
    Matrix (Fin d) (Fin R) ℝ :=
  A_tilde t +
    (∫ r in s..t, A_tilde r * (B r)ᵀ * cdePropagator (lowRankOmegaDeriv A B) r t) * A t

/-- Unfolding lemma for `lowRankU`. -/
theorem lowRankU_def (A A_tilde B : ℝ → Matrix (Fin d) (Fin R) ℝ) (s t : ℝ) :
    lowRankU A A_tilde B s t =
      A_tilde t +
        (∫ r in s..t, A_tilde r * (B r)ᵀ * cdePropagator (lowRankOmegaDeriv A B) r t) * A t :=
  rfl

/-- At `t = s`, the low-rank factor `lowRankU A A_tilde B s s` reduces to `A_tilde s`. -/
@[simp] theorem lowRankU_self (A A_tilde B : ℝ → Matrix (Fin d) (Fin R) ℝ) (s : ℝ) :
    lowRankU A A_tilde B s s = A_tilde s := by
  rw [lowRankU_def, integral_same, Matrix.zero_mul, add_zero]

private lemma cdeFlowSolution_zero_eq_integral (ω' ξ' : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s t : ℝ) :
    cdeFlowSolution ω' ξ' s 0 t = ∫ r in s..t, ξ' r * cdePropagator ω' r t := by
  rw [cdeFlowSolution_def, zero_mul, zero_add]

private lemma lowRankU_eq_add_cdeFlowSolution_mul (A A_tilde B : ℝ → Matrix (Fin d) (Fin R) ℝ)
    (s t : ℝ) :
    lowRankU A A_tilde B s t =
      A_tilde t +
        cdeFlowSolution (lowRankOmegaDeriv A B) (lowRankXiDeriv A_tilde B) s 0 t * A t := by
  rw [lowRankU_def, cdeFlowSolution_zero_eq_integral]
  rfl

/-- Continuity of `t ↦ lowRankW A B s t` for continuous `A, B`. -/
theorem continuous_lowRankW_right {A B : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA : Continuous A) (hB : Continuous B) (s : ℝ) :
    Continuous (fun t ↦ lowRankW A B s t) :=
  continuous_rectMul (continuous_cdePropagator_right (continuous_lowRankOmegaDeriv hA hB) s) hA

/-- Continuity of `t ↦ lowRankU A A_tilde B s t` for continuous `A, A_tilde, B`. -/
theorem continuous_lowRankU_right {A A_tilde B : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA : Continuous A) (hA_tilde : Continuous A_tilde) (hB : Continuous B) (s : ℝ) :
    Continuous (fun t ↦ lowRankU A A_tilde B s t) := by
  have hfn : (fun t ↦ lowRankU A A_tilde B s t) =
      fun t ↦ A_tilde t +
        cdeFlowSolution (lowRankOmegaDeriv A B) (lowRankXiDeriv A_tilde B) s 0 t * A t :=
    funext fun t ↦ lowRankU_eq_add_cdeFlowSolution_mul A A_tilde B s t
  rw [hfn]
  exact hA_tilde.add (continuous_rectMul
    (continuous_cdeFlowSolution (continuous_lowRankOmegaDeriv hA hB)
      (continuous_lowRankXiDeriv hA_tilde hB) s 0) hA)

end Factors

/-! ### Section 3: Low-Rank Volterra Equations and Uniqueness -/

section Volterra

variable {d R : ℕ}

/-- Volterra integral equation `W_{s,t} = A_t + ∫_s^t W_{s,r} * B_rᵀ * A_t dr`
for `lowRankW`. -/
theorem lowRankW_eq_volterra {A B : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA : Continuous A) (hB : Continuous B) (s t : ℝ) :
    lowRankW A B s t = A t + ∫ r in s..t, lowRankW A B s r * (B r)ᵀ * A t := by
  have hω := continuous_lowRankOmegaDeriv hA hB
  have hint : IntervalIntegrable
      (fun r ↦ cdePropagator (lowRankOmegaDeriv A B) s r * lowRankOmegaDeriv A B r)
      MeasureTheory.volume s t :=
    ((continuous_cdePropagator_right hω s).mul hω).intervalIntegrable s t
  rw [lowRankW_def, cdePropagator_eq_one_add_integral_right hω s t, Matrix.add_mul,
    Matrix.one_mul, rectIntervalIntegral_mul hint (A t)]
  refine congrArg (A t + ·) (intervalIntegral.integral_congr fun r _ ↦ ?_)
  rw [lowRankW_def, lowRankOmegaDeriv_def, ← Matrix.mul_assoc]

/-- Volterra integral equation `U_{s,t} = A_tilde_t + ∫_s^t U_{s,r} * B_rᵀ * A_t dr`
for `lowRankU`. -/
theorem lowRankU_eq_volterra {A A_tilde B : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA : Continuous A) (hA_tilde : Continuous A_tilde) (hB : Continuous B) (s t : ℝ) :
    lowRankU A A_tilde B s t =
      A_tilde t + ∫ r in s..t, lowRankU A A_tilde B s r * (B r)ᵀ * A t := by
  have hω := continuous_lowRankOmegaDeriv hA hB
  have hξ := continuous_lowRankXiDeriv hA_tilde hB
  let F : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    cdeFlowSolution (lowRankOmegaDeriv A B) (lowRankXiDeriv A_tilde B) s 0
  have hF_int : F t = ∫ r in s..t, lowRankU A A_tilde B s r * (B r)ᵀ := by
    have hint1 : IntervalIntegrable (fun r ↦ F r * lowRankOmegaDeriv A B r)
        MeasureTheory.volume s t :=
      ((continuous_cdeFlowSolution hω hξ s 0).mul hω).intervalIntegrable s t
    have hint2 : IntervalIntegrable (lowRankXiDeriv A_tilde B) MeasureTheory.volume s t :=
      hξ.intervalIntegrable s t
    have hvol := cdeFlowSolution_eq_integral hω hξ s 0 t
    change F t = 0 + (∫ r in s..t, F r * lowRankOmegaDeriv A B r) +
      ∫ r in s..t, lowRankXiDeriv A_tilde B r at hvol
    rw [zero_add, ← intervalIntegral.integral_add hint1 hint2] at hvol
    rw [hvol]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [lowRankU_eq_add_cdeFlowSolution_mul, lowRankOmegaDeriv_def, lowRankXiDeriv_def,
      Matrix.add_mul, Matrix.mul_assoc, add_comm]
  have hintU : IntervalIntegrable (fun r ↦ lowRankU A A_tilde B s r * (B r)ᵀ)
      MeasureTheory.volume s t :=
    (continuous_rectMul (continuous_lowRankU_right hA hA_tilde hB s)
      (continuous_matrix_transpose hB)).intervalIntegrable s t
  rw [lowRankU_eq_add_cdeFlowSolution_mul]
  change A_tilde t + F t * A t = _
  rw [hF_int, rectIntervalIntegral_mul hintU (A t)]

/-- General uniqueness on `[a, b]` for solutions of the linear matrix Volterra equation
`Y t = X t + ∫_s^t Y r * B_rᵀ * A_t dr`. -/
theorem eqOn_lowRankVolterra_of_continuousOn {A B X Y : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA : Continuous A) (hB : Continuous B) (hX : Continuous X)
    {a b s : ℝ} (hs : s ∈ Set.Icc a b) (hY : ContinuousOn Y (Set.Icc a b))
    (hVol : ∀ t ∈ Set.Icc a b, Y t = X t + ∫ r in s..t, Y r * (B r)ᵀ * A t) :
    Set.EqOn Y
      (fun t ↦ X t + cdeFlowSolution (lowRankOmegaDeriv A B) (lowRankXiDeriv X B) s 0 t * A t)
      (Set.Icc a b) := by
  have hab : a ≤ b := hs.1.trans hs.2
  let Yext : ℝ → Matrix (Fin d) (Fin R) ℝ := fun t ↦ Y (clampIcc a b t)
  have hYext_cont : Continuous Yext :=
    hY.comp_continuous (continuous_clampIcc a b) (clampIcc_mem hab)
  have hYext_eq : ∀ t ∈ Set.Icc a b, Yext t = Y t := fun t ht ↦ by
    simp only [Yext, clampIcc_of_mem ht]
  let Z : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ ∫ r in s..t, Yext r * (B r)ᵀ
  have hZ_int : ∀ u v : ℝ, IntervalIntegrable (fun r ↦ Yext r * (B r)ᵀ)
      MeasureTheory.volume u v := fun u v ↦
    (continuous_rectMul hYext_cont (continuous_matrix_transpose hB)).intervalIntegrable u v
  have hYZ : ∀ t ∈ Set.Icc a b, Y t = X t + Z t * A t := fun t ht ↦ by
    have hcongr : (∫ r in s..t, Y r * (B r)ᵀ * A t) = ∫ r in s..t, Yext r * (B r)ᵀ * A t :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [hYext_eq r (Set.uIcc_subset_Icc hs ht hr)]
    rw [hVol t ht, hcongr, ← rectIntervalIntegral_mul (hZ_int s t) (A t)]
  have hZ_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt Z (Z t * lowRankOmegaDeriv A B t + lowRankXiDeriv X B t) t := fun t ht ↦ by
    have hftc := ((continuous_rectMul hYext_cont
      (continuous_matrix_transpose hB)).integral_hasStrictDerivAt s t).hasDerivAt
    refine hftc.congr_deriv ?_
    rw [hYext_eq t ht, hYZ t ht, lowRankOmegaDeriv_def, lowRankXiDeriv_def,
      Matrix.add_mul, Matrix.mul_assoc, add_comm]
  have hZ_eq := eqOn_cdeFlowSolution_of_hasDerivAt_Icc
    (continuous_lowRankOmegaDeriv hA hB) (continuous_lowRankXiDeriv hX hB)
    hs (by simp [Z] : Z s = 0) hZ_deriv
  intro t ht
  rw [hYZ t ht, hZ_eq ht]

/-- Uniqueness on `[a, b]` for continuous solutions of the Volterra equation for `lowRankW`. -/
theorem eqOn_lowRankW_of_volterra {A B Y : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA : Continuous A) (hB : Continuous B) {a b s : ℝ} (hs : s ∈ Set.Icc a b)
    (hY : ContinuousOn Y (Set.Icc a b))
    (hVol : ∀ t ∈ Set.Icc a b, Y t = A t + ∫ r in s..t, Y r * (B r)ᵀ * A t) :
    Set.EqOn Y (fun t ↦ lowRankW A B s t) (Set.Icc a b) := by
  have huniq := eqOn_lowRankVolterra_of_continuousOn hA hB hA hs hY hVol
  have hω := continuous_lowRankOmegaDeriv hA hB
  intro t ht
  rw [huniq ht]
  dsimp only
  rw [lowRankW_def, cdePropagator_eq_one_add_integral_left hω s t,
    cdeFlowSolution_zero_eq_integral, Matrix.add_mul, Matrix.one_mul]
  rfl

/-- Uniqueness on `[a, b]` for continuous solutions of the Volterra equation for `lowRankU`. -/
theorem eqOn_lowRankU_of_volterra {A A_tilde B Y : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA : Continuous A) (hA_tilde : Continuous A_tilde) (hB : Continuous B)
    {a b s : ℝ} (hs : s ∈ Set.Icc a b) (hY : ContinuousOn Y (Set.Icc a b))
    (hVol : ∀ t ∈ Set.Icc a b, Y t = A_tilde t + ∫ r in s..t, Y r * (B r)ᵀ * A t) :
    Set.EqOn Y (fun t ↦ lowRankU A A_tilde B s t) (Set.Icc a b) := by
  have huniq := eqOn_lowRankVolterra_of_continuousOn hA hB hA_tilde hs hY hVol
  intro t ht
  rw [huniq ht]
  dsimp only
  rw [lowRankU_eq_add_cdeFlowSolution_mul]

end Volterra

/-! ### Section 4: Low-Rank Continuous Flow Decomposition (Proposition 3.2) -/

section ContinuousABFlow

variable {d R : ℕ}

/-- Homogeneous term decomposition `S_s * ℙ_{s,t} = S_s + ∫_s^t S_s * W_{s,r} * B_rᵀ dr`. -/
theorem cdePropagator_left_mul_eq_add_integral_lowRankW
    {A B : ℝ → Matrix (Fin d) (Fin R) ℝ} (hA : Continuous A) (hB : Continuous B)
    (s : ℝ) (S_s : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    S_s * cdePropagator (lowRankOmegaDeriv A B) s t =
      S_s + ∫ r in s..t, S_s * lowRankW A B s r * (B r)ᵀ := by
  have hω := continuous_lowRankOmegaDeriv hA hB
  have hint : IntervalIntegrable
      (fun r ↦ cdePropagator (lowRankOmegaDeriv A B) s r * lowRankOmegaDeriv A B r)
      MeasureTheory.volume s t :=
    ((continuous_cdePropagator_right hω s).mul hω).intervalIntegrable s t
  rw [cdePropagator_eq_one_add_integral_right hω s t, mul_add, mul_one,
    mul_rectIntervalIntegral hint S_s]
  refine congrArg (S_s + ·) (intervalIntegral.integral_congr fun r _ ↦ ?_)
  simp only [lowRankW_def, lowRankOmegaDeriv_def, Matrix.mul_assoc]

/-- Inhomogeneous forcing term decomposition
`∫_s^t ξ'_r * ℙ_{r,t} dr = ∫_s^t U_{s,r} * B_rᵀ dr`. -/
theorem integral_lowRankXi_mul_cdePropagator_eq_integral_lowRankU
    {A A_tilde B : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA : Continuous A) (hA_tilde : Continuous A_tilde) (hB : Continuous B)
    (s t : ℝ) :
    (∫ r in s..t, lowRankXiDeriv A_tilde B r * cdePropagator (lowRankOmegaDeriv A B) r t) =
      ∫ r in s..t, lowRankU A A_tilde B s r * (B r)ᵀ := by
  have hω := continuous_lowRankOmegaDeriv hA hB
  have hξ := continuous_lowRankXiDeriv hA_tilde hB
  let F : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    cdeFlowSolution (lowRankOmegaDeriv A B) (lowRankXiDeriv A_tilde B) s 0
  have hint1 : IntervalIntegrable (fun r ↦ F r * lowRankOmegaDeriv A B r)
      MeasureTheory.volume s t :=
    ((continuous_cdeFlowSolution hω hξ s 0).mul hω).intervalIntegrable s t
  have hint2 : IntervalIntegrable (lowRankXiDeriv A_tilde B) MeasureTheory.volume s t :=
    hξ.intervalIntegrable s t
  rw [← cdeFlowSolution_zero_eq_integral, cdeFlowSolution_eq_integral hω hξ s 0 t]
  change 0 + (∫ r in s..t, F r * lowRankOmegaDeriv A B r) +
    (∫ r in s..t, lowRankXiDeriv A_tilde B r) = _
  rw [zero_add, ← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [lowRankU_eq_add_cdeFlowSolution_mul, lowRankOmegaDeriv_def, lowRankXiDeriv_def,
    Matrix.add_mul, Matrix.mul_assoc, add_comm]

/-- **Proposition 3.2 (`prop:continuous_AB_flow`):** for low-rank drivers
`ω'_t = A_t * B_tᵀ` and `ξ'_t = A_tilde_t * B_tᵀ`, the linear matrix CDE flow decomposes as
`S_t = S_s + ∫_s^t (S_s * W_{s,r} + U_{s,r}) * B_rᵀ dr`. -/
theorem continuous_AB_flow {A A_tilde B : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA : Continuous A) (hA_tilde : Continuous A_tilde) (hB : Continuous B)
    (s : ℝ) (S_s : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    cdeFlowSolution (lowRankOmegaDeriv A B) (lowRankXiDeriv A_tilde B) s S_s t =
      S_s + ∫ r in s..t, (S_s * lowRankW A B s r + lowRankU A A_tilde B s r) * (B r)ᵀ := by
  have hintW : IntervalIntegrable (fun r ↦ S_s * lowRankW A B s r * (B r)ᵀ)
      MeasureTheory.volume s t :=
    (continuous_rectMul
      ((continuous_rectMul continuous_const (continuous_lowRankW_right hA hB s)))
      (continuous_matrix_transpose hB)).intervalIntegrable s t
  have hintU : IntervalIntegrable (fun r ↦ lowRankU A A_tilde B s r * (B r)ᵀ)
      MeasureTheory.volume s t :=
    (continuous_rectMul (continuous_lowRankU_right hA hA_tilde hB s)
      (continuous_matrix_transpose hB)).intervalIntegrable s t
  rw [cdeFlowSolution_def,
    cdePropagator_left_mul_eq_add_integral_lowRankW hA hB s S_s t,
    integral_lowRankXi_mul_cdePropagator_eq_integral_lowRankU hA hA_tilde hB s t,
    add_assoc, ← intervalIntegral.integral_add hintW hintU]
  refine congrArg (S_s + ·) (intervalIntegral.integral_congr fun r _ ↦ ?_)
  rw [Matrix.add_mul]

/-- Specialization of `continuous_AB_flow` to the unit interval `[0, 1]`. -/
theorem continuous_AB_flow_unit {A A_tilde B : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA : Continuous A) (hA_tilde : Continuous A_tilde) (hB : Continuous B)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    cdeFlowSolution (lowRankOmegaDeriv A B) (lowRankXiDeriv A_tilde B) 0 S_0 1 =
      S_0 + ∫ r in (0 : ℝ)..1,
        (S_0 * lowRankW A B 0 r + lowRankU A A_tilde B 0 r) * (B r)ᵀ :=
  continuous_AB_flow hA hA_tilde hB 0 S_0 1

/-- Unit-interval flow formula (`[0, 1]`) for any continuous solutions `W, U` of the low-rank
Volterra integral equations. -/
theorem continuous_AB_flow_of_volterra {A A_tilde B W U : ℝ → Matrix (Fin d) (Fin R) ℝ}
    (hA : Continuous A) (hA_tilde : Continuous A_tilde) (hB : Continuous B)
    (hW_cont : ContinuousOn W (Set.Icc 0 1)) (hU_cont : ContinuousOn U (Set.Icc 0 1))
    (hW_vol : ∀ t ∈ Set.Icc (0 : ℝ) 1, W t = A t + ∫ r in (0 : ℝ)..t, W r * (B r)ᵀ * A t)
    (hU_vol : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      U t = A_tilde t + ∫ r in (0 : ℝ)..t, U r * (B r)ᵀ * A t)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    cdeFlowSolution (lowRankOmegaDeriv A B) (lowRankXiDeriv A_tilde B) 0 S_0 1 =
      S_0 + ∫ r in (0 : ℝ)..1, (S_0 * W r + U r) * (B r)ᵀ := by
  have hs0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hWeq := eqOn_lowRankW_of_volterra hA hB hs0 hW_cont hW_vol
  have hUeq := eqOn_lowRankU_of_volterra hA hA_tilde hB hs0 hU_cont hU_vol
  rw [continuous_AB_flow_unit hA hA_tilde hB S_0]
  refine congrArg (S_0 + ·) (intervalIntegral.integral_congr fun r hr ↦ ?_)
  rw [Set.uIcc_of_le zero_le_one] at hr
  rw [hWeq hr, hUeq hr]

end ContinuousABFlow

/-! ### Section 5: Non-Degenerate Scalar Rank-One Benchmark (`d = 1, R = 1`) -/

section Benchmark

private lemma lowRankOmegaDeriv_one_const :
    lowRankOmegaDeriv (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) = fun _ ↦ 1 := by
  funext t
  simp [lowRankOmegaDeriv]

private lemma lowRankXiDeriv_one_zero_const :
    lowRankXiDeriv (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) = fun _ ↦ 0 := by
  funext t
  simp [lowRankXiDeriv]

/-- Closed-form exponential evaluation of `cdePropagator` for the unit `1 × 1` driver. -/
theorem cdePropagator_one_const_eq_exp (s t : ℝ) :
    cdePropagator
      (lowRankOmegaDeriv (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))) s t =
      Real.exp (t - s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [lowRankOmegaDeriv_one_const]
  let y : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun r ↦ Real.exp (r - s) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hy0 : y s = 1 := by simp [y]
  have hy_deriv : ∀ r : ℝ, HasDerivAt y (y r * 1 + 0) r := fun r ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (u - s)) (Real.exp (r - s) * 1) r :=
      HasDerivAt.comp (h₂ := Real.exp) r (Real.hasDerivAt_exp (r - s))
        ((hasDerivAt_id' r).sub_const s)
    refine (hexp.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).congr_deriv ?_
    simp [y]
  have huniq := eq_cdeFlowSolution_of_hasDerivAt
    (continuous_const (y := (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    (continuous_const (y := (0 : Matrix (Fin 1) (Fin 1) ℝ))) hy0 hy_deriv
  have hval := congrFun huniq t
  simpa [y, cdeFlowSolution_def] using hval.symm

/-- Closed-form exponential evaluation `W_{s,t} = exp(t - s)` for `d = 1, R = 1` with
`A(t) = 1, B(t) = 1`. -/
theorem lowRankW_one_const_eq_exp (s t : ℝ) :
    lowRankW (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) s t =
      Real.exp (t - s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [lowRankW_def, cdePropagator_one_const_eq_exp, mul_one]

/-- Vanishing of `U_{s,t}` for `d = 1, R = 1` when `A_tilde(t) = 0`. -/
theorem lowRankU_one_zero_const_eq_zero (s t : ℝ) :
    lowRankU (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) s t = 0 := by
  simp [lowRankU_def]

/-- Non-degenerate unit-interval flow benchmark for `d = 1, R = 1` with constant drivers
`A(t) = 1, A_tilde(t) = 0, B(t) = 1`: the flow at `t = 1` evaluates to `exp(1) • S_0`. -/
theorem continuous_AB_flow_one_const_unit (S_0 : Matrix (Fin 1) (Fin 1) ℝ) :
    cdeFlowSolution
      (lowRankOmegaDeriv (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (lowRankXiDeriv (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0 S_0 1 =
      Real.exp 1 • S_0 := by
  rw [cdeFlowSolution_def, cdePropagator_one_const_eq_exp, lowRankXiDeriv_one_zero_const]
  simp

/-- Direct verification of the low-rank Volterra integral formula on `[0, 1]` for `d = 1, R = 1`
with `A(t) = 1, A_tilde(t) = 0, B(t) = 1`. -/
theorem volterra_integral_one_const_unit (S_0 : Matrix (Fin 1) (Fin 1) ℝ) :
    S_0 + ∫ r in (0 : ℝ)..1,
      (S_0 * lowRankW (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 r +
        lowRankU (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 r) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ =
      Real.exp 1 • S_0 := by
  rw [← continuous_AB_flow_unit continuous_const continuous_const continuous_const S_0,
    continuous_AB_flow_one_const_unit]

end Benchmark

end Papers.arxiv_2504_00492
