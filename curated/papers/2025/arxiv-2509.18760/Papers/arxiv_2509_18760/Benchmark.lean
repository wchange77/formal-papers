module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine P. Leeman, Johannes Köhler,
   Melanie N. Zeilinger, "Guaranteed Robust Nonlinear MPC via Disturbance Feedback",
   arXiv:2509.18760, https://arxiv.org/abs/2509.18760. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18760.ClosedLoopISS

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Closed-Loop Unanchored Fixed-Point Counterexample and Planar Nonlinear RMPC Benchmark

Full closed-loop disproof of regional input-to-state stability under unanchored nominal RMPC
optimization together with a joint intended-domain non-vacuity benchmark on a two-state,
single-input, horizon-$T = 2$ cubic nonlinear system in Lean with standard Lean axioms for
*Guaranteed Robust Nonlinear MPC via Disturbance Feedback* (`arXiv:2509.18760v1`).

## Main declarations

- `Papers.arxiv_2509_18760.erratum_thm_iss_unanchored_fixed_point`: scalar $C^2$ uncertain
  nonlinear system with Lagrange Hessian overbound satisfying all standing assumptions at horizon
  $T = 1$ for which a nonzero feasible state $x_{\mathrm{eq}} = 1/4$ is a zero-input equilibrium,
  every optimal RMPC candidate at $x_{\mathrm{eq}}$ applies $u_0^\star = 0$ via an unanchored
  nominal point $z_0^\star = -1/4 \neq x_{\mathrm{eq}}$, and consequently every optimal RMPC
  selector fails ISS-Lyapunov existence, regional discrete-time ISS, and zero-disturbance
  convergence to the origin.
- `Papers.arxiv_2509_18760.exists_planar_horizon2_nonlinear_rmpc_iss`: two-state, single-input,
  horizon-$T = 2$ uncertain cubic nonlinear RMPC benchmark ($n_{\mathrm{x}} = 2$,
  $n_{\mathrm{u}} = 1$, $n_{\mathrm{c}} = 6$, $n_{\mathrm{f}} = 4$) with strictly positive
  Hessian curvature and nonvanishing step-zero linearization remainder that simultaneously
  satisfies all standing assumptions, multi-step recursive feasibility, closed-loop state-input
  constraint satisfaction, and regional discrete-time ISS via `iss_of_stepZeroRemainder_bound`.

## Source correspondence

- §IV-A Recursive Feasibility & §IV-B Stability (`\label{thm:rec_feas}`, `root.tex` lines
  250–266 and 375–426):
  `erratum_thm_iss_unanchored_fixed_point`, `exists_planar_horizon2_nonlinear_rmpc_iss`.

## Formalization Notes

- Theorem `\label{thm:iss}` (`arXiv:2509.18760v1`, lines 401–426) claims regional closed-loop
  ISS without anchoring $z_0 = x_t$ or bounding the step-zero nominal linearization mismatch
  `stepZeroRemainder`. Theorem `erratum_thm_iss_unanchored_fixed_point` disproves the closed-loop
  ISS conclusion itself on a genuine $C^2$ system satisfying every standing assumption under the
  Lagrange Hessian overbound of `\label{rem:linearization_error}`. See
  `README.md#formalization-notes`.
-/

public section

open Matrix
open scoped NNReal

namespace Papers.arxiv_2509_18760

/-! ## Shared Diagonal Positive-Definiteness Helpers -/

section SharedHelpers

private lemma bench_posSemidef_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> simp_all
  · simp only [mulVec_diagonal, dotProduct, star_trivial]
    exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hd i, mul_self_nonneg (x i)]

private lemma bench_posDef_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> simp_all
  · simp only [star_trivial, mulVec_diagonal, dotProduct]
    have hx_ne : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨i₀, hi₀⟩ := hx_ne
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · nlinarith [hd i, sq_nonneg (x i)]
    · nlinarith [hd i₀, mul_self_pos.mpr hi₀]

end SharedHelpers

/-! ## 1. Closed-Loop Fixed-Point Counterexample for Unanchored RMPC ISS -/

section UnanchoredFixedPointErratum

private noncomputable def fpF (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ (3 / 4 : ℝ) * p.1 0 + (p.1 0) ^ 2 + p.2 0

private noncomputable def fpE₀ : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (1 / 16 : ℝ)

private noncomputable def fpE (_ : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Matrix (Fin 1) (Fin 1) ℝ :=
  fpE₀

private def fpC : Fin 4 → (Fin 1 ⊕ Fin 1 → ℝ)
  | 0 => Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  | 1 => Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)
  | 2 => Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  | 3 => Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)

private def fpB : Fin 4 → ℝ := fun _ ↦ -1

private def fpCf : Fin 2 → Fin 1 → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ -1

private noncomputable def fpBf : Fin 2 → ℝ := fun _ ↦ -(1 / 2 : ℝ)

private def fpQ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (1 : ℝ)
private def fpR : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (1 : ℝ)
private def fpP : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (2 : ℝ)
private noncomputable def fpKf : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -(3 / 4 : ℝ)

private noncomputable abbrev fpSigma : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
  lagrangeOverbound fpF fpE (constraintPolytope fpC fpB)

private noncomputable def fpXEq : Fin 1 → ℝ := fun _ ↦ (1 / 4 : ℝ)

private lemma mem_fpC_iff (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    p ∈ constraintPolytope fpC fpB ↔ |p.1 0| ≤ 1 ∧ |p.2 0| ≤ 1 := by
  rw [mem_constraintPolytope_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [fpC, fpB, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      Sum.elim_inl, Sum.elim_inr] at h0 h1 h2 h3
    rw [abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h1, h2⟩ i
    rw [abs_le] at h1 h2
    fin_cases i <;> simp [fpC, fpB, dotProduct, Fintype.sum_sum_type] <;> linarith

private lemma mem_fpXf_iff (x : Fin 1 → ℝ) :
    x ∈ terminalPolytope fpCf fpBf ↔ |x 0| ≤ (1 / 2 : ℝ) := by
  rw [mem_terminalPolytope_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    simp only [fpCf, fpBf, dotProduct, Fin.sum_univ_one] at h0 h1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro h i
    rw [abs_le] at h
    fin_cases i <;> simp [fpCf, fpBf, dotProduct] <;> linarith

private noncomputable def fpProjX : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))

private noncomputable def fpProjU : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))

private lemma hasFDerivAt_fpStep0 (w : Fin 1 → ℝ) (y : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearStep fpF fpE q.1 q.2 w 0)
      (((3 / 4 : ℝ) + 2 * y.1 0) • fpProjX + fpProjU) y := by
  have hx0 : HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ q.1 0) fpProjX y :=
    fpProjX.hasFDerivAt
  have hu0 : HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ q.2 0) fpProjU y :=
    fpProjU.hasFDerivAt
  have hsq : HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ q.1 0 * q.1 0)
      (y.1 0 • fpProjX + y.1 0 • fpProjX) y := hx0.mul hx0
  have hnom := ((hx0.const_mul (3 / 4 : ℝ)).add hsq).add hu0
  have hconst := hnom.add (hasFDerivAt_const ((fpE₀ *ᵥ w) 0) y)
  have heq : (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearStep fpF fpE q.1 q.2 w 0) =
      fun q ↦ ((3 / 4 : ℝ) * q.1 0 + q.1 0 * q.1 0 + q.2 0) + (fpE₀ *ᵥ w) 0 := by
    ext q
    rw [nonlinearStep_apply]
    simp only [fpF, fpE]
    ring
  rw [heq]
  convert hconst using 1
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply]
  ring

private lemma fpF_fderiv (z v dx du : Fin 1 → ℝ) :
    fderiv ℝ fpF (z, v) (dx, du) =
      fun _ ↦ ((3 / 4 : ℝ) + 2 * z 0) * dx 0 + du 0 := by
  have hhas : HasFDerivAt fpF
      (ContinuousLinearMap.pi fun _ ↦ ((3 / 4 : ℝ) + 2 * z 0) • fpProjX + fpProjU) (z, v) := by
    rw [hasFDerivAt_pi]
    intro i
    rw [Fin.fin_one_eq_zero i]
    have h0 := hasFDerivAt_fpStep0 0 (z, v)
    simpa only [nonlinearStep_zero_disturbance] using h0
  rw [hhas.fderiv]
  ext _
  simp [fpProjX, fpProjU, smul_eq_mul]

private lemma fp_stepHessianForm (ξ : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (w : Fin 1 → ℝ)
    (h : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    stepHessianForm fpF fpE 0 ξ w h = 2 * (h.1 0) ^ 2 := by
  rw [stepHessianForm_def]
  have hf1 : fderiv ℝ (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearStep fpF fpE q.1 q.2 w 0) =
      fun y ↦ ((3 / 4 : ℝ) + 2 * fpProjX y) • fpProjX + fpProjU := by
    funext y
    exact (hasFDerivAt_fpStep0 w y).fderiv
  rw [hf1]
  have hcoef : HasFDerivAt (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (3 / 4 : ℝ) + 2 * fpProjX y)
      ((2 : ℝ) • fpProjX) ξ := by
    convert (hasFDerivAt_const (3 / 4 : ℝ) ξ).add (fpProjX.hasFDerivAt.const_mul (2 : ℝ)) using 1
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [smul_eq_mul]
  have hf2 : HasFDerivAt
      (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ ((3 / 4 : ℝ) + 2 * fpProjX y) • fpProjX + fpProjU)
      (((2 : ℝ) • fpProjX).smulRight fpProjX + 0) ξ :=
    (hcoef.smul_const fpProjX).add (hasFDerivAt_const fpProjU ξ)
  rw [hf2.fderiv]
  change (2 * h.1 0) * h.1 0 + 0 = 2 * (h.1 0) ^ 2
  ring

private lemma fpSigma_le (z v : Fin 1 → ℝ) (τ : ℝ) :
    fpSigma z v τ 0 ≤ τ ^ 2 + (1 / 16 : ℝ) := by
  have hadm0 : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈ constraintPolytope fpC fpB := by
    rw [mem_fpC_iff]; simp
  have hcurv : curvatureBound fpF fpE (constraintPolytope fpC fpB) 0 ≤ 1 := by
    rw [curvatureBound_def]
    have hsup : sSup {r : ℝ | ∃ ξ ∈ constraintPolytope fpC fpB, ∃ w ∈ unitInfBall 1,
        ∃ h : (Fin 1 → ℝ) × (Fin 1 → ℝ), ‖h‖ ≤ 1 ∧ r = |stepHessianForm fpF fpE 0 ξ w h|} ≤
        2 := by
      refine csSup_le ⟨|stepHessianForm fpF fpE 0 (0, 0) 0 0|,
        ⟨(0, 0), hadm0, 0, zero_mem_unitInfBall 1, 0, by simp, rfl⟩⟩ ?_
      rintro _ ⟨ξ, _, w, _, h, hh, rfl⟩
      rw [fp_stepHessianForm, abs_of_nonneg (by positivity)]
      have hh0 : |h.1 0| ≤ 1 := by
        have h1 : |h.1 0| ≤ ‖h.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h.1 0
        exact h1.trans ((le_max_left ‖h.1‖ ‖h.2‖).trans hh)
      have hsq : (h.1 0) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (h.1 0)) hh0 2
      linarith
    linarith
  rw [fpSigma, lagrangeOverbound_apply]
  have hrow : (∑ j : Fin 1, |fpE (z, v) 0 j|) = (1 / 16 : ℝ) := by
    simp [fpE, fpE₀]
  rw [hrow]
  nlinarith [sq_nonneg τ]

private lemma fp_standing :
    IsWellPosedSystem fpF fpE ∧
    IsAdmissibleConstraintSet fpC fpB ∧
    IsOriginInteriorTerminalSet fpCf fpBf ∧
    IsUncertainLinearizationBound fpF fpE (constraintPolytope fpC fpB) fpSigma ∧
    IsTerminalRPISet fpF fpSigma fpC fpB (terminalPolytope fpCf fpBf) fpKf ∧
    IsTerminalLyapunovDecrease fpQ fpR fpP (closedLoopTerminalMat fpF fpKf) fpKf := by
  have hwell : IsWellPosedSystem fpF fpE := by
    refine ⟨?_, by ext _; simp [fpF], continuous_const, fun _ _ ↦ ?_⟩
    · refine contDiff_pi.mpr fun _ ↦ ?_
      have hx0 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) :=
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_fst
      have hu0 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0) :=
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_snd
      exact ((contDiff_const.mul hx0).add (hx0.pow 2)).add hu0
    · simp only [fpE, fpE₀, Matrix.det_fin_one, Matrix.of_apply]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hadm : IsAdmissibleConstraintSet fpC fpB := by
    refine ⟨?_, ?_⟩
    · have hEq : constraintPolytope fpC fpB = Metric.closedBall (0, 0) 1 := by
        ext p
        rw [mem_fpC_iff, Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff,
          pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
        simp [Real.norm_eq_abs]
      rw [hEq]; exact isCompact_closedBall _ _
    · rw [zero_mem_constraintPolytope_iff]; intro _; norm_num [fpB]
  have hXf_int : IsOriginInteriorTerminalSet fpCf fpBf := by
    rw [isOriginInteriorTerminalSet_def, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / 2, by norm_num, fun x hx ↦ ?_⟩
    rw [mem_fpXf_iff]
    have hnorm : ‖x‖ < (1 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    exact h0.trans hnorm.le
  have hσ : IsUncertainLinearizationBound fpF fpE (constraintPolytope fpC fpB) fpSigma :=
    isUncertainLinearizationBound_lagrangeOverbound_of_const (E₀ := fpE₀)
      hwell.contDiff_f hadm.isCompact (convex_constraintPolytope fpC fpB)
  have hAcl0 : closedLoopTerminalMat fpF fpKf = 0 := by
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    have hmv := congrFun (closedLoopTerminalMat_mulVec fpF fpKf (Pi.single 0 1)) 0
    have hmul : (closedLoopTerminalMat fpF fpKf *ᵥ Pi.single 0 1) 0 =
        closedLoopTerminalMat fpF fpKf 0 0 := by
      simp [mulVec, dotProduct]
    rw [hmul, ltvStep_eq_fderiv, fpF_fderiv] at hmv
    simp only [Pi.zero_apply, Pi.single_eq_same, mulVec, dotProduct, Fin.sum_univ_one,
      fpKf, Matrix.of_apply, Matrix.zero_apply] at hmv ⊢
    linarith
  have hrpi : IsTerminalRPISet fpF fpSigma fpC fpB (terminalPolytope fpCf fpBf) fpKf := by
    rw [isTerminalRPISet_def]
    have hrad_bdd : ∀ y ∈ terminalPolytope fpCf fpBf, ‖(y, fpKf *ᵥ y)‖ ≤ (1 / 2 : ℝ) := by
      intro y hy
      have hy0 : |y 0| ≤ (1 / 2 : ℝ) := (mem_fpXf_iff y).mp hy
      rw [Prod.norm_def, max_le_iff]
      refine ⟨?_, ?_⟩
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro k; rw [Fin.fin_one_eq_zero k, Real.norm_eq_abs]; exact hy0
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro k; rw [Fin.fin_one_eq_zero k, Real.norm_eq_abs]
        simp only [mulVec, dotProduct, Fin.sum_univ_one, fpKf, Matrix.of_apply]
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]; linarith
    constructor
    · intro x _ d hd
      rw [mem_fpXf_iff, hAcl0, Matrix.zero_mulVec, zero_add, terminalSigma_def]
      have hrad_le : terminalRadius (terminalPolytope fpCf fpBf) fpKf ≤ (1 / 2 : ℝ) := by
        rw [terminalRadius_def]
        refine csSup_le ⟨‖((0 : Fin 1 → ℝ), fpKf *ᵥ 0)‖, ⟨0, hXf_int.zero_mem, rfl⟩⟩ ?_
        rintro _ ⟨y, hy, rfl⟩; exact hrad_bdd y hy
      have hrad_nn : 0 ≤ terminalRadius (terminalPolytope fpCf fpBf) fpKf := by
        rw [terminalRadius_def]
        refine le_csSup ⟨1 / 2, by rintro _ ⟨y, hy, rfl⟩; exact hrad_bdd y hy⟩
          ⟨0, hXf_int.zero_mem, by simp⟩
      have hsig_nn : 0 ≤ fpSigma 0 0 (terminalRadius (terminalPolytope fpCf fpBf) fpKf) 0 :=
        hσ.sigma_nonneg hadm.zero_mem hrad_nn 0
      have hsig_le := fpSigma_le 0 0 (terminalRadius (terminalPolytope fpCf fpBf) fpKf)
      have hsq : (terminalRadius (terminalPolytope fpCf fpBf) fpKf) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hrad_nn hrad_le 2
      have hd0 : |d 0| ≤ 1 := mem_unitInfBall_iff.mp hd 0
      simp only [mulVec_diagonal]
      rw [abs_mul, abs_of_nonneg hsig_nn]
      nlinarith
    · intro x hx y hy
      rw [mem_fpC_iff]
      have hx0 : |x 0| ≤ (1 / 2 : ℝ) := (mem_fpXf_iff x).mp hx
      have hy0 : |y 0| ≤ (1 / 2 : ℝ) := (mem_fpXf_iff y).mp hy
      refine ⟨by linarith, ?_⟩
      simp only [mulVec, dotProduct, Fin.sum_univ_one, fpKf, Matrix.of_apply]
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      linarith
  have hlyap : IsTerminalLyapunovDecrease fpQ fpR fpP (closedLoopTerminalMat fpF fpKf) fpKf := by
    rw [isTerminalLyapunovDecrease_def, hAcl0]
    have hMat : fpP - (0ᵀ * fpP * 0 + fpQ + fpKfᵀ * fpR * fpKf) =
        Matrix.diagonal fun _ ↦ (7 / 16 : ℝ) := by
      ext i j; rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      simp [fpP, fpQ, fpR, fpKf, Matrix.mul_apply]; norm_num
    rw [hMat]
    exact bench_posSemidef_diagonal fun _ ↦ by norm_num
  exact ⟨hwell, hadm, hXf_int, hσ, hrpi, hlyap⟩

private noncomputable def fpCandEq : RMPCCandidate 1 1 where
  z := fun k ↦ if k = 0 then fun _ ↦ -(1 / 4 : ℝ) else 0
  v := fun k ↦ if k = 0 then fun _ ↦ (1 / 8 : ℝ) else 0
  ψx := fun k ↦ if k = 0 then fun _ ↦ (1 / 2 : ℝ) else 0
  ψu := fun k ↦ if k = 0 then fun _ ↦ -(1 / 8 : ℝ) else 0
  Φx := fun k j ↦
    if k = 1 ∧ j = 0 then
      Matrix.diagonal (fpSigma (fun _ ↦ -(1 / 4 : ℝ)) (fun _ ↦ (1 / 8 : ℝ)) (1 / 2 : ℝ))
    else 0
  Φu := 0
  τ := fun _ ↦ (1 / 2 : ℝ)

private lemma fpCandEq_feasible_and_cost
    (hσ : IsUncertainLinearizationBound fpF fpE (constraintPolytope fpC fpB) fpSigma) :
    IsAnchoredNominalRMPCFeasible fpF fpSigma fpC fpB fpCf fpBf 1 fpXEq fpCandEq ∧
      fpCandEq.cost fpQ fpR fpP 1 = (1 / 16 : ℝ) := by
  have hzv_mem : (fpCandEq.z 0, fpCandEq.v 0) ∈ constraintPolytope fpC fpB := by
    rw [mem_fpC_iff]; simp [fpCandEq]; norm_num
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    ext _; simp [fpCandEq, fpF]; norm_num
  · ext _; simp [fpCandEq, fpXEq]; norm_num
  · rfl
  · intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
    simp [fpCandEq]
  · intro j _ k hjk hk; omega
  · intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    ext _; rw [ltvStep_eq_fderiv, fpF_fderiv]; simp [fpCandEq]; norm_num
  · intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    rw [← forall_mem_constraintPolytope_iff_tightened]; intro p hp
    rw [mem_jointTube_iff] at hp; rcases hp with ⟨_, _, hp1, hp2⟩
    simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hp1 hp2
    rw [mem_fpC_iff, hp1, hp2]; simp [fpCandEq]; norm_num
  · rw [← forall_mem_terminalPolytope_iff_tightened]; intro y hy
    rw [mem_stateTube_iff] at hy; rcases hy with ⟨d, hd, rfl⟩
    rw [mem_fpXf_iff]
    have hd0 : |d 0 0| ≤ 1 := mem_unitInfBall_iff.mp (hd 0 zero_lt_one) 0
    have hsig_nn : 0 ≤ fpSigma (fun _ ↦ -(1 / 4 : ℝ)) (fun _ ↦ (1 / 8 : ℝ)) (1 / 2 : ℝ) 0 :=
      hσ.sigma_nonneg hzv_mem (by norm_num) 0
    have hsig_le := fpSigma_le (fun _ ↦ -(1 / 4 : ℝ)) (fun _ ↦ (1 / 8 : ℝ)) (1 / 2 : ℝ)
    simp only [fpCandEq, Finset.range_one, Finset.sum_singleton, Nat.one_ne_zero, and_self,
      ↓reduceIte, zero_add, Pi.add_apply, Pi.zero_apply, mulVec_diagonal]
    rw [abs_mul, abs_of_nonneg hsig_nn]
    nlinarith
  · intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    rw [concatTubeInfNorm_zero, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg (by norm_num [fpCandEq])]
      intro i; rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]; simp [fpCandEq]
    · rw [pi_norm_le_iff_of_nonneg (by norm_num [fpCandEq])]
      intro i; rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]; simp [fpCandEq]; norm_num
  · intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    exact hzv_mem
  · simp [RMPCCandidate.cost_def, rmpcCost_def, stageCost_def, terminalCost_def,
      fpCandEq, fpQ, fpR, fpP, dotProduct, mulVec]
    norm_num

private lemma fp_optimal_input_eq_zero_at_eq
    (hσ : IsUncertainLinearizationBound fpF fpE (constraintPolytope fpC fpB) fpSigma)
    {cand : RMPCCandidate 1 1}
    (hopt : IsOptimalRMPCCandidate fpF fpSigma fpC fpB fpCf fpBf fpQ fpR fpP 1 fpXEq cand) :
    rmpcFeedbackInput cand = 0 := by
  obtain ⟨hfeas_eq, hcost_eq⟩ := fpCandEq_feasible_and_cost hσ
  have hQ : fpQ.PosSemidef := bench_posSemidef_diagonal fun _ ↦ zero_le_one
  have hR : fpR.PosSemidef := bench_posSemidef_diagonal fun _ ↦ zero_le_one
  have hP : fpP.PosSemidef := bench_posSemidef_diagonal fun _ ↦ zero_le_two
  have hV_le : cand.cost fpQ fpR fpP 1 ≤ (1 / 16 : ℝ) := by
    rw [hopt.cost_eq, ← hcost_eq]
    exact optimalValue_le_cost hQ hR hP hfeas_eq
  have hlit := hopt.feasible.toLiteral
  have hx0 : cand.z 0 + cand.ψx 0 = fpXEq := by rw [hlit.ψx_zero]; abel
  have hz1 : cand.z 1 = 0 := hlit.z_terminal
  have hcost_expand : cand.cost fpQ fpR fpP 1 =
      (1 / 16 : ℝ) + (rmpcFeedbackInput cand 0) ^ 2 + 2 * (cand.ψx 1 0) ^ 2 := by
    rw [RMPCCandidate.cost_def, rmpcCost_def, Finset.range_one, Finset.sum_singleton,
      hx0, ← rmpcFeedbackInput_def, hz1, zero_add, stageCost_def, terminalCost_def]
    simp only [fpXEq, fpQ, fpR, fpP, mulVec_diagonal, dotProduct, Fin.sum_univ_one]
    ring
  have hu0 : rmpcFeedbackInput cand 0 = 0 := by nlinarith [sq_nonneg (cand.ψx 1 0)]
  ext i; rw [Fin.fin_one_eq_zero i]; exact hu0

/-- Full closed-loop counterexample showing that under unanchored nominal RMPC optimization with
the Lagrange Hessian overbound $\sigma_i(z, v, \tau) = \tau^2 \mu_i + \|e_i^\top E(z, v)\|_1$, all
standing regularity, constraint, curvature, terminal RPI, and terminal Lyapunov assumptions hold,
every feasible state admits a global RMPC minimizer, yet a nonzero state $x_{\mathrm{eq}} \neq 0$
in `feasibleRegion` is fixed by **every** optimal RMPC feedback selector at zero disturbance,
refuting closed-loop ISS-Lyapunov existence, regional discrete-time ISS, and asymptotic
convergence to the origin. -/
theorem erratum_thm_iss_unanchored_fixed_point :
    ∃ (f : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (E : (Fin 1 → ℝ) × (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (c : Fin 4 → (Fin 1 ⊕ Fin 1 → ℝ)) (b : Fin 4 → ℝ)
      (cf : Fin 2 → Fin 1 → ℝ) (bf : Fin 2 → ℝ)
      (Q R P Kf : Matrix (Fin 1) (Fin 1) ℝ)
      (x_eq : Fin 1 → ℝ),
      let σ := lagrangeOverbound f E (constraintPolytope c b)
      IsWellPosedSystem f E ∧
      IsAdmissibleConstraintSet c b ∧
      IsOriginInteriorTerminalSet cf bf ∧
      Q.PosDef ∧ R.PosDef ∧ P.PosDef ∧
      IsUncertainLinearizationBound f E (constraintPolytope c b) σ ∧
      IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf ∧
      IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf ∧
      (x_eq ≠ 0 ∧ x_eq ∈ feasibleRegion f σ c b cf bf 1) ∧
      (∀ x ∈ feasibleRegion f σ c b cf bf 1,
        ∃ cand, IsOptimalRMPCCandidate f σ c b cf bf Q R P 1 x cand) ∧
      (∀ sel : (Fin 1 → ℝ) → RMPCCandidate 1 1,
        (∀ x ∈ feasibleRegion f σ c b cf bf 1,
          IsOptimalRMPCCandidate f σ c b cf bf Q R P 1 x (sel x)) →
        (∀ V : (Fin 1 → ℝ) → ℝ,
          ¬ Dynamics.IsDiscreteISSLyapunovOn
            (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
            (feasibleRegion f σ c b cf bf 1) (unitInfBall 1) V) ∧
        ¬ Dynamics.IsDiscreteISSOn
          (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
          (feasibleRegion f σ c b cf bf 1) (unitInfBall 1) ∧
        ¬ Filter.Tendsto
          (Dynamics.discreteDisturbanceTraj
            (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w) x_eq 0)
          Filter.atTop (nhds 0)) := by
  obtain ⟨hwell, hadm, hXf_int, hσ, hrpi, hlyap⟩ := fp_standing
  obtain ⟨hfeas_eq, _⟩ := fpCandEq_feasible_and_cost hσ
  have hx_ne : fpXEq ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0; simp [fpXEq] at h0
  have hx_mem : fpXEq ∈ feasibleRegion fpF fpSigma fpC fpB fpCf fpBf 1 :=
    mem_feasibleRegion_iff.mpr ⟨fpCandEq, hfeas_eq⟩
  have hQ : fpQ.PosDef := bench_posDef_diagonal fun _ ↦ zero_lt_one
  have hR : fpR.PosDef := bench_posDef_diagonal fun _ ↦ zero_lt_one
  have hP : fpP.PosDef := bench_posDef_diagonal fun _ ↦ zero_lt_two
  refine ⟨fpF, fpE, fpC, fpB, fpCf, fpBf, fpQ, fpR, fpP, fpKf, fpXEq,
    hwell, hadm, hXf_int, hQ, hR, hP, hσ, hrpi, hlyap, ⟨hx_ne, hx_mem⟩, ?_, ?_⟩
  · intro x hx
    exact exists_isOptimalRMPCCandidate_lagrangeOverbound_const fpQ fpR fpP hwell hadm hrpi hx
  · intro sel hsel
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun x w ↦ nonlinearStep fpF fpE x (rmpcFeedbackInput (sel x)) w
    have hu_eq : rmpcFeedbackInput (sel fpXEq) = 0 :=
      fp_optimal_input_eq_zero_at_eq hσ (hsel fpXEq hx_mem)
    have hfixed : g fpXEq 0 = fpXEq := by
      dsimp only [g]
      rw [hu_eq, nonlinearStep_zero_disturbance]
      ext _; simp [fpF, fpXEq]; norm_num
    have hroll : Dynamics.discreteDisturbanceTraj g fpXEq 0 = fun _ ↦ fpXEq := by
      funext k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Dynamics.discreteDisturbanceTraj_succ, ih]
        exact hfixed
    have hnot_tendsto : ¬ Filter.Tendsto (Dynamics.discreteDisturbanceTraj g fpXEq 0)
        Filter.atTop (nhds 0) := by
      rw [hroll]
      intro hlim
      exact hx_ne (tendsto_nhds_unique tendsto_const_nhds hlim)
    have hnot_iss : ¬ Dynamics.IsDiscreteISSOn g
        (feasibleRegion fpF fpSigma fpC fpB fpCf fpBf 1) (unitInfBall 1) :=
      fun hiss ↦ hnot_tendsto
        (PaperLib.Dynamics.IsDiscreteISSOn.tendsto_zero_of_zero_disturbance hiss
          (zero_mem_unitInfBall 1) hx_mem)
    exact ⟨fun _ hV ↦ hnot_iss (Dynamics.isDiscreteISSOn_of_lyapunov hV), hnot_iss, hnot_tendsto⟩

end UnanchoredFixedPointErratum

/-! ## 2. Planar Horizon-2 Nonlinear RMPC Recursive Feasibility and ISS Benchmark -/

section PlanarNonlinearBenchmark

private noncomputable def pbF (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then (1 / 8 : ℝ) * p.1 0 + (1 / 8 : ℝ) * (p.1 0) ^ 3
    else (1 / 8 : ℝ) * p.1 1 + p.2 0

private noncomputable def pbE₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun _ ↦ (1 / 128 : ℝ)

private noncomputable def pbE (_ : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  pbE₀

private def pbC : Fin 6 → (Fin 2 ⊕ Fin 1 → ℝ)
  | 0 => Sum.elim (fun i ↦ if i = 0 then 1 else 0) 0
  | 1 => Sum.elim (fun i ↦ if i = 0 then -1 else 0) 0
  | 2 => Sum.elim (fun i ↦ if i = 0 then 0 else 1) 0
  | 3 => Sum.elim (fun i ↦ if i = 0 then 0 else -1) 0
  | 4 => Sum.elim 0 (fun _ ↦ 1)
  | 5 => Sum.elim 0 (fun _ ↦ -1)

private noncomputable def pbB : Fin 6 → ℝ := fun _ ↦ -(1 / 16 : ℝ)

private def pbCf : Fin 4 → Fin 2 → ℝ
  | 0 => fun i ↦ if i = 0 then 1 else 0
  | 1 => fun i ↦ if i = 0 then -1 else 0
  | 2 => fun i ↦ if i = 0 then 0 else 1
  | 3 => fun i ↦ if i = 0 then 0 else -1

private noncomputable def pbBf : Fin 4 → ℝ := fun _ ↦ -(1 / 32 : ℝ)

private def pbQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ (1 : ℝ)
private def pbR : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (1 : ℝ)
private def pbP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ (2 : ℝ)
private noncomputable def pbKf : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 0 else -(1 / 8 : ℝ)

private noncomputable abbrev pbSigma : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ → (Fin 2 → ℝ) :=
  lagrangeOverbound pbF pbE (constraintPolytope pbC pbB)

private noncomputable def pbX₀ : Fin 2 → ℝ := fun _ ↦ (1 / 32 : ℝ)

private lemma mem_pbC_iff (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    p ∈ constraintPolytope pbC pbB ↔
      |p.1 0| ≤ (1 / 16 : ℝ) ∧ |p.1 1| ≤ (1 / 16 : ℝ) ∧ |p.2 0| ≤ (1 / 16 : ℝ) := by
  rw [mem_constraintPolytope_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp only [pbC, pbB, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Sum.elim_inl, Sum.elim_inr, Fin.isValue, ↓reduceIte, one_ne_zero, Pi.zero_apply,
      zero_mul, one_mul, neg_one_mul, add_zero, zero_add] at h0 h1 h2 h3 h4 h5
    rw [abs_le, abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hx0, hx1, hu0⟩ i
    rw [abs_le] at hx0 hx1 hu0
    fin_cases i <;>
      simp [pbC, pbB, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
      linarith

private lemma pbC_eq_closedBall :
    constraintPolytope pbC pbB = Metric.closedBall 0 (1 / 16 : ℝ) := by
  ext p
  rw [mem_pbC_iff, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
    pi_norm_le_iff_of_nonneg (by norm_num), pi_norm_le_iff_of_nonneg (by norm_num)]
  simp only [Fin.forall_fin_two, Fin.forall_fin_one, Real.norm_eq_abs, Fin.isValue]
  tauto

private lemma mem_pbXf_iff (x : Fin 2 → ℝ) :
    x ∈ terminalPolytope pbCf pbBf ↔ |x 0| ≤ (1 / 32 : ℝ) ∧ |x 1| ≤ (1 / 32 : ℝ) := by
  rw [mem_terminalPolytope_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [pbCf, pbBf, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
      one_mul, neg_one_mul, zero_mul, add_zero, zero_add] at h0 h1 h2 h3
    rw [abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hx0, hx1⟩ i
    rw [abs_le] at hx0 hx1
    fin_cases i <;> simp [pbCf, pbBf, dotProduct, Fin.sum_univ_two] <;> linarith

private noncomputable def pbProjX0 : (Fin 2 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))

private noncomputable def pbProjX1 : (Fin 2 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) 1).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))

private noncomputable def pbProjU0 : (Fin 2 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))

private lemma hasFDerivAt_pbStep0 (w : Fin 2 → ℝ) (y : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearStep pbF pbE q.1 q.2 w 0)
      (((1 / 8 : ℝ) + (3 / 8 : ℝ) * (y.1 0) ^ 2) • pbProjX0) y := by
  have hx0 : HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.1 0) pbProjX0 y :=
    pbProjX0.hasFDerivAt
  have hsq : HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.1 0 * q.1 0)
      (y.1 0 • pbProjX0 + y.1 0 • pbProjX0) y := hx0.mul hx0
  have hcub := hsq.mul hx0
  have hnom := (hx0.const_mul (1 / 8 : ℝ)).add (hcub.const_mul (1 / 8 : ℝ))
  have hconst := hnom.add (hasFDerivAt_const ((pbE₀ *ᵥ w) 0) y)
  have heq : (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearStep pbF pbE q.1 q.2 w 0) =
      fun q ↦ ((1 / 8 : ℝ) * q.1 0 + (1 / 8 : ℝ) * ((q.1 0 * q.1 0) * q.1 0)) +
        (pbE₀ *ᵥ w) 0 := by
    ext q
    rw [nonlinearStep_apply]
    simp only [pbF, pbE, Fin.isValue, ↓reduceIte]
    ring
  rw [heq]
  convert hconst using 1
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply]
  ring

private lemma hasFDerivAt_pbStep1 (w : Fin 2 → ℝ) (y : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearStep pbF pbE q.1 q.2 w 1)
      ((1 / 8 : ℝ) • pbProjX1 + pbProjU0) y := by
  have heq : (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearStep pbF pbE q.1 q.2 w 1) =
      fun q ↦ ((1 / 8 : ℝ) • pbProjX1 + pbProjU0) q + (pbE₀ *ᵥ w) 1 := by
    ext q
    rw [nonlinearStep_apply]
    simp [pbF, pbE, pbProjX1, pbProjU0, smul_eq_mul]
  rw [heq]
  convert (((1 / 8 : ℝ) • pbProjX1 + pbProjU0).hasFDerivAt (x := y)).add
    (hasFDerivAt_const ((pbE₀ *ᵥ w) 1) y) using 1
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp

private lemma pbF_fderiv (z : Fin 2 → ℝ) (v : Fin 1 → ℝ) (dx : Fin 2 → ℝ) (du : Fin 1 → ℝ) :
    fderiv ℝ pbF (z, v) (dx, du) = fun i ↦
      if i = 0 then ((1 / 8 : ℝ) + (3 / 8 : ℝ) * (z 0) ^ 2) * dx 0
      else (1 / 8 : ℝ) * dx 1 + du 0 := by
  let L : (Fin 2 → ℝ) × (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      if i = 0 then ((1 / 8 : ℝ) + (3 / 8 : ℝ) * (z 0) ^ 2) • pbProjX0
      else (1 / 8 : ℝ) • pbProjX1 + pbProjU0
  have hhas : HasFDerivAt pbF L (z, v) := by
    rw [hasFDerivAt_pi]
    intro i
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl
    · have h0 := hasFDerivAt_pbStep0 0 (z, v)
      simp only [nonlinearStep_zero_disturbance] at h0
      exact h0
    · have h1 := hasFDerivAt_pbStep1 0 (z, v)
      simp only [nonlinearStep_zero_disturbance] at h1
      exact h1
  rw [hhas.fderiv]
  ext i
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [L, pbProjX0, pbProjX1, pbProjU0, smul_eq_mul]

private lemma pb_stepHessianForm_zero (ξ : (Fin 2 → ℝ) × (Fin 1 → ℝ)) (w : Fin 2 → ℝ)
    (h : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    stepHessianForm pbF pbE 0 ξ w h = (3 / 4 : ℝ) * ξ.1 0 * (h.1 0) ^ 2 := by
  rw [stepHessianForm_def]
  have hf1 : fderiv ℝ (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearStep pbF pbE q.1 q.2 w 0) =
      fun y ↦ ((1 / 8 : ℝ) + (3 / 8 : ℝ) * (pbProjX0 y * pbProjX0 y)) • pbProjX0 := by
    funext y
    rw [(hasFDerivAt_pbStep0 w y).fderiv]
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [pbProjX0, sq]
  rw [hf1]
  have hx0 : HasFDerivAt pbProjX0 pbProjX0 ξ := pbProjX0.hasFDerivAt
  have hcoef : HasFDerivAt
      (fun y : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ (1 / 8 : ℝ) + (3 / 8 : ℝ) * (pbProjX0 y * pbProjX0 y))
      (((3 / 4 : ℝ) * ξ.1 0) • pbProjX0) ξ := by
    convert (hasFDerivAt_const (1 / 8 : ℝ) ξ).add ((hx0.mul hx0).const_mul (3 / 8 : ℝ)) using 1
    refine ContinuousLinearMap.ext fun p ↦ ?_
    change (3 / 4 * ξ.1 0) * p.1 0 = (0 : ℝ) + (3 / 8) * (ξ.1 0 * p.1 0 + ξ.1 0 * p.1 0)
    ring
  rw [(hcoef.smul_const pbProjX0).fderiv]
  change ((3 / 4 * ξ.1 0) * h.1 0) * h.1 0 = (3 / 4 : ℝ) * ξ.1 0 * (h.1 0) ^ 2
  ring

private lemma pb_stepHessianForm_one (ξ : (Fin 2 → ℝ) × (Fin 1 → ℝ)) (w : Fin 2 → ℝ)
    (h : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    stepHessianForm pbF pbE 1 ξ w h = 0 := by
  rw [stepHessianForm_def]
  have hf1 : fderiv ℝ (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearStep pbF pbE q.1 q.2 w 1) =
      fun _ ↦ (1 / 8 : ℝ) • pbProjX1 + pbProjU0 := by
    funext y
    exact (hasFDerivAt_pbStep1 w y).fderiv
  rw [hf1, (hasFDerivAt_const ((1 / 8 : ℝ) • pbProjX1 + pbProjU0) ξ).fderiv]
  simp

private lemma pb_curvature_and_sigma_bounds :
    curvatureBound pbF pbE (constraintPolytope pbC pbB) 0 = (3 / 128 : ℝ) ∧
    curvatureBound pbF pbE (constraintPolytope pbC pbB) 1 = 0 ∧
    (∀ z v τ, (z, v) ∈ constraintPolytope pbC pbB → 0 ≤ τ →
      ∀ i : Fin 2, (1 / 128 : ℝ) ≤ pbSigma z v τ i) ∧
    (∀ τ, 0 ≤ τ → τ ≤ (1 / 32 : ℝ) → ∀ i : Fin 2, pbSigma 0 0 τ i ≤ (1 / 64 : ℝ)) := by
  let S0 : Set ℝ := {r : ℝ | ∃ ξ ∈ constraintPolytope pbC pbB, ∃ w ∈ unitInfBall 2,
    ∃ h : (Fin 2 → ℝ) × (Fin 1 → ℝ), ‖h‖ ≤ 1 ∧ r = |stepHessianForm pbF pbE 0 ξ w h|}
  have hS0_ub : ∀ r ∈ S0, r ≤ (3 / 64 : ℝ) := by
    rintro _ ⟨ξ, hξ, w, _, h, hh, rfl⟩
    have hξ0 : |ξ.1 0| ≤ (1 / 16 : ℝ) := ((mem_pbC_iff ξ).mp hξ).1
    have hh0 : |h.1 0| ≤ 1 := by
      have h1 : |h.1 0| ≤ ‖h.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h.1 0
      exact h1.trans ((le_max_left ‖h.1‖ ‖h.2‖).trans hh)
    have hsq : (h.1 0) ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (h.1 0)) hh0 2
    rw [pb_stepHessianForm_zero, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
      abs_of_nonneg (sq_nonneg (h.1 0))]
    nlinarith [abs_nonneg (ξ.1 0), sq_nonneg (h.1 0)]
  let ξ₀ : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (fun i ↦ if i = 0 then (1 / 16 : ℝ) else 0, 0)
  let h₀ : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (fun i ↦ if i = 0 then (1 : ℝ) else 0, 0)
  have hξ₀_mem : ξ₀ ∈ constraintPolytope pbC pbB := by
    rw [mem_pbC_iff]; simp [ξ₀]
  have hh₀_norm : ‖h₀‖ ≤ 1 := by
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, by simp [h₀]⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp [h₀]
  have h364_mem : (3 / 64 : ℝ) ∈ S0 := by
    refine ⟨ξ₀, hξ₀_mem, 0, zero_mem_unitInfBall 2, h₀, hh₀_norm, ?_⟩
    rw [pb_stepHessianForm_zero]; simp [ξ₀, h₀]; norm_num
  have hcurv0 : curvatureBound pbF pbE (constraintPolytope pbC pbB) 0 = (3 / 128 : ℝ) := by
    rw [curvatureBound_def]
    have hsup_eq : sSup S0 = (3 / 64 : ℝ) :=
      le_antisymm (csSup_le ⟨3 / 64, h364_mem⟩ hS0_ub) (le_csSup ⟨3 / 64, hS0_ub⟩ h364_mem)
    change (1 / 2 : ℝ) * sSup S0 = (3 / 128 : ℝ)
    rw [hsup_eq]; norm_num
  have hcurv1 : curvatureBound pbF pbE (constraintPolytope pbC pbB) 1 = 0 := by
    refine le_antisymm ?_ (curvatureBound_nonneg _ _ _ _)
    rw [curvatureBound_def]
    have hsup0 : sSup {r : ℝ | ∃ ξ ∈ constraintPolytope pbC pbB, ∃ w ∈ unitInfBall 2,
        ∃ h : (Fin 2 → ℝ) × (Fin 1 → ℝ), ‖h‖ ≤ 1 ∧ r = |stepHessianForm pbF pbE 1 ξ w h|} ≤
        0 := by
      refine csSup_le ⟨0, ⟨ξ₀, hξ₀_mem, 0, zero_mem_unitInfBall 2, 0, by simp, ?_⟩⟩ ?_
      · rw [pb_stepHessianForm_one]; simp
      · rintro _ ⟨ξ, _, w, _, h, _, rfl⟩; rw [pb_stepHessianForm_one]; simp
    linarith
  have hrow : ∀ (z : Fin 2 → ℝ) (v : Fin 1 → ℝ) (i : Fin 2),
      (∑ j : Fin 2, |pbE (z, v) i j|) = (1 / 128 : ℝ) := by
    intro z v i
    fin_cases i <;> simp [pbE, pbE₀, Fin.sum_univ_two]
  refine ⟨hcurv0, hcurv1, fun z v τ _ _ i ↦ ?_, fun τ hτ0 hτ i ↦ ?_⟩
  · rw [pbSigma, lagrangeOverbound_apply, hrow]
    have hnn := mul_nonneg (sq_nonneg τ)
      (curvatureBound_nonneg pbF pbE (constraintPolytope pbC pbB) i)
    linarith
  · have hsq : τ ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
    fin_cases i
    · change pbSigma 0 0 τ 0 ≤ 1 / 64
      rw [pbSigma, lagrangeOverbound_apply, hcurv0, hrow]; nlinarith
    · change pbSigma 0 0 τ 1 ≤ 1 / 64
      rw [pbSigma, lagrangeOverbound_apply, hcurv1, hrow]; nlinarith

private lemma pb_standing :
    IsWellPosedSystem pbF pbE ∧
    IsAdmissibleConstraintSet pbC pbB ∧
    IsOriginInteriorTerminalSet pbCf pbBf ∧
    IsUncertainLinearizationBound pbF pbE (constraintPolytope pbC pbB) pbSigma ∧
    IsTerminalRPISet pbF pbSigma pbC pbB (terminalPolytope pbCf pbBf) pbKf ∧
    IsTerminalLyapunovDecrease pbQ pbR pbP (closedLoopTerminalMat pbF pbKf) pbKf := by
  obtain ⟨_, _, _, hsig_term⟩ := pb_curvature_and_sigma_bounds
  have hwell : IsWellPosedSystem pbF pbE := by
    refine ⟨?_, ?_, continuous_const, fun _ _ ↦ ?_⟩
    · refine contDiff_pi.mpr fun i ↦ ?_
      have hx0 : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) :=
        (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst
      have hx1 : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p.1 1) :=
        (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst
      have hu0 : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0) :=
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_snd
      rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl
      · change ContDiff ℝ 2 fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
          (1 / 8 : ℝ) * p.1 0 + (1 / 8 : ℝ) * (p.1 0) ^ 3
        exact (contDiff_const.mul hx0).add (contDiff_const.mul (hx0.pow 3))
      · change ContDiff ℝ 2 fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
          (1 / 8 : ℝ) * p.1 1 + p.2 0
        exact (contDiff_const.mul hx1).add hu0
    · ext i; fin_cases i <;> simp [pbF]
    · simp only [pbE, pbE₀, Matrix.det_diagonal, Fin.prod_univ_two]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hadm : IsAdmissibleConstraintSet pbC pbB := by
    refine ⟨pbC_eq_closedBall ▸ isCompact_closedBall _ _, ?_⟩
    rw [zero_mem_constraintPolytope_iff]; intro _; norm_num [pbB]
  have hXf_int : IsOriginInteriorTerminalSet pbCf pbBf := by
    rw [isOriginInteriorTerminalSet_def, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / 32, by norm_num, fun x hx ↦ ?_⟩
    have hnorm : ‖x‖ < (1 / 32 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
    rw [mem_pbXf_iff]
    exact ⟨h0.trans hnorm.le, h1.trans hnorm.le⟩
  have hσ : IsUncertainLinearizationBound pbF pbE (constraintPolytope pbC pbB) pbSigma :=
    isUncertainLinearizationBound_lagrangeOverbound_of_const (E₀ := pbE₀)
      hwell.contDiff_f hadm.isCompact (convex_constraintPolytope pbC pbB)
  have hAcl : closedLoopTerminalMat pbF pbKf =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 / 8 : ℝ) else 0) := by
    ext i j
    have hmv := congrFun (closedLoopTerminalMat_mulVec pbF pbKf (Pi.single j 1)) i
    have hmul : (closedLoopTerminalMat pbF pbKf *ᵥ Pi.single j 1) i =
        closedLoopTerminalMat pbF pbKf i j := by
      fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [hmul, ltvStep_eq_fderiv, pbF_fderiv] at hmv
    fin_cases i <;> fin_cases j <;>
      simp [pbKf, mulVec, dotProduct, Fin.sum_univ_two] at hmv ⊢ <;> linarith
  have hrpi : IsTerminalRPISet pbF pbSigma pbC pbB (terminalPolytope pbCf pbBf) pbKf := by
    rw [isTerminalRPISet_def]
    have hrad_bdd : ∀ y ∈ terminalPolytope pbCf pbBf, ‖(y, pbKf *ᵥ y)‖ ≤ (1 / 32 : ℝ) := by
      intro y hy
      obtain ⟨hy0, hy1⟩ := (mem_pbXf_iff y).mp hy
      rw [Prod.norm_def, max_le_iff]
      refine ⟨?_, ?_⟩
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro k
        rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1) with rfl | rfl <;>
          rw [Real.norm_eq_abs] <;> assumption
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro k; rw [Fin.fin_one_eq_zero k, Real.norm_eq_abs]
        simp only [mulVec, dotProduct, Fin.sum_univ_two, pbKf, Matrix.of_apply, Fin.isValue,
          ↓reduceIte, one_ne_zero, zero_mul, zero_add]
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]; linarith
    constructor
    · intro x hx d hd
      obtain ⟨hx0, _⟩ := (mem_pbXf_iff x).mp hx
      rw [mem_pbXf_iff, hAcl, terminalSigma_def]
      have hrad_le : terminalRadius (terminalPolytope pbCf pbBf) pbKf ≤ (1 / 32 : ℝ) := by
        rw [terminalRadius_def]
        refine csSup_le ⟨‖((0 : Fin 2 → ℝ), pbKf *ᵥ 0)‖, ⟨0, hXf_int.zero_mem, rfl⟩⟩ ?_
        rintro _ ⟨y, hy, rfl⟩; exact hrad_bdd y hy
      have hrad_nn : 0 ≤ terminalRadius (terminalPolytope pbCf pbBf) pbKf := by
        rw [terminalRadius_def]
        refine le_csSup ⟨1 / 32, by rintro _ ⟨y, hy, rfl⟩; exact hrad_bdd y hy⟩
          ⟨0, hXf_int.zero_mem, by simp⟩
      have hsig0 := hsig_term _ hrad_nn hrad_le 0
      have hsig1 := hsig_term _ hrad_nn hrad_le 1
      have hsig_nn := hσ.sigma_nonneg hadm.zero_mem hrad_nn
      have hd0 : |d 0| ≤ 1 := mem_unitInfBall_iff.mp hd 0
      have hd1 : |d 1| ≤ 1 := mem_unitInfBall_iff.mp hd 1
      simp only [Pi.add_apply, mulVec_diagonal, Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul,
        zero_add]
      refine ⟨?_, ?_⟩
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by norm_num), abs_mul, abs_of_nonneg (hsig_nn 0)]
        nlinarith [hsig_nn 0, abs_nonneg (d 0)]
      · rw [abs_mul, abs_of_nonneg (hsig_nn 1)]
        nlinarith [hsig_nn 1, abs_nonneg (d 1)]
    · intro x hx y hy
      obtain ⟨hx0, hx1⟩ := (mem_pbXf_iff x).mp hx
      obtain ⟨_, hy1⟩ := (mem_pbXf_iff y).mp hy
      rw [mem_pbC_iff]
      refine ⟨by linarith, by linarith, ?_⟩
      simp only [mulVec, dotProduct, Fin.sum_univ_two, pbKf, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero, zero_mul, zero_add]
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      linarith
  have hlyap : IsTerminalLyapunovDecrease pbQ pbR pbP (closedLoopTerminalMat pbF pbKf) pbKf := by
    rw [isTerminalLyapunovDecrease_def, hAcl]
    have hMat : pbP - ((Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 / 8 : ℝ) else 0)ᵀ * pbP *
          (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 / 8 : ℝ) else 0) +
          pbQ + pbKfᵀ * pbR * pbKf) =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (31 / 32 : ℝ) else (63 / 64 : ℝ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pbP, pbQ, pbR, pbKf, Matrix.mul_apply] <;> norm_num
    rw [hMat]
    exact bench_posSemidef_diagonal fun i ↦ by fin_cases i <;> norm_num
  exact ⟨hwell, hadm, hXf_int, hσ, hrpi, hlyap⟩

private lemma pb_stepZeroRemainder_eq {x : Fin 2 → ℝ} {cand : RMPCCandidate 2 1}
    (hfeas : IsAnchoredNominalRMPCFeasible pbF pbSigma pbC pbB pbCf pbBf 2 x cand) :
    stepZeroRemainder pbF x cand =
      fun i ↦ if i = 0 then (1 / 8 : ℝ) * (x 0) ^ 3 else 0 := by
  have hlit := hfeas.toLiteral
  have hz2 : cand.z 2 0 = 0 := by rw [hlit.z_terminal]; rfl
  have hz1_step : cand.z 2 0 = (1 / 8 : ℝ) * cand.z 1 0 + (1 / 8 : ℝ) * (cand.z 1 0) ^ 3 := by
    have h1 := congrFun (hlit.nominalTrajectory.step (by decide : 1 < 2)) 0
    simpa [pbF] using h1
  have hz1 : cand.z 1 0 = 0 := by
    have hmul : (1 / 8 : ℝ) * cand.z 1 0 * (1 + (cand.z 1 0) ^ 2) = 0 := by linarith
    have hpos : 0 < 1 + (cand.z 1 0) ^ 2 := by positivity
    nlinarith
  have hz0_step : cand.z 1 0 = (1 / 8 : ℝ) * cand.z 0 0 + (1 / 8 : ℝ) * (cand.z 0 0) ^ 3 := by
    have h0 := congrFun (hlit.nominalTrajectory.step (by decide : 0 < 2)) 0
    simpa [pbF] using h0
  have hz0 : cand.z 0 0 = 0 := by
    have hmul : (1 / 8 : ℝ) * cand.z 0 0 * (1 + (cand.z 0 0) ^ 2) = 0 := by linarith
    have hpos : 0 < 1 + (cand.z 0 0) ^ 2 := by positivity
    nlinarith
  have hψ0 : cand.ψx 0 = x - cand.z 0 := hlit.ψx_zero
  ext i
  rw [stepZeroRemainder_def, Pi.sub_apply, Pi.add_apply, ltvStep_eq_fderiv, pbF_fderiv, hψ0,
    rmpcFeedbackInput_def]
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [pbF, Fin.isValue, ↓reduceIte, Pi.sub_apply, hz0]
    ring
  · simp only [pbF, Fin.isValue, one_ne_zero, ↓reduceIte, Pi.sub_apply, Pi.add_apply]
    ring

private lemma pb_perturbation_remainder_bound {x : Fin 2 → ℝ} {cand : RMPCCandidate 2 1}
    (hfeas : IsAnchoredNominalRMPCFeasible pbF pbSigma pbC pbB pbCf pbBf 2 x cand) :
    rmpcPerturbationGain 2 pbQ pbR pbP (1 / 16 : ℝ) (1 / 128 : ℝ) *
      ‖stepZeroRemainder pbF x cand‖ ≤ (5 / 16 : ℝ) * (x ⬝ᵥ (pbQ *ᵥ x)) := by
  have hx_mem : (x, rmpcFeedbackInput cand) ∈ constraintPolytope pbC pbB :=
    hfeas.toLiteral.state_rmpcFeedbackInput_mem (by decide : 0 < 2)
  have hx0_le : |x 0| ≤ (1 / 16 : ℝ) := ((mem_pbC_iff _).mp hx_mem).1
  have hrem_norm : ‖stepZeroRemainder pbF x cand‖ ≤ (1 / 8 : ℝ) * |x 0| ^ 3 := by
    rw [pb_stepZeroRemainder_eq hfeas, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Fin.isValue, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow]
      norm_num
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, norm_zero]
      positivity
  have hcub_le : (1 / 8 : ℝ) * |x 0| ^ 3 ≤ (1 / 128 : ℝ) * (x ⬝ᵥ (pbQ *ᵥ x)) := by
    have hsq_abs : |x 0| ^ 3 = |x 0| * (x 0) ^ 2 := by
      calc |x 0| ^ 3 = |x 0| * |x 0| ^ 2 := by ring
        _ = |x 0| * (x 0) ^ 2 := by rw [sq_abs]
    have hquad : x ⬝ᵥ (pbQ *ᵥ x) = (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [pbQ, dotProduct, Fin.sum_univ_two]; ring
    rw [hsq_abs, hquad]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hQ_norm : matInfNorm pbQ = 1 := by
    rw [pbQ, matInfNorm_diagonal, pi_norm_const]; norm_num
  have hR_norm : matInfNorm pbR = 1 := by
    rw [pbR, matInfNorm_diagonal, pi_norm_const]; norm_num
  have hP_norm : matInfNorm pbP = 2 := by
    rw [pbP, matInfNorm_diagonal, pi_norm_const]; norm_num
  have hgain : rmpcPerturbationGain 2 pbQ pbR pbP (1 / 16 : ℝ) (1 / 128 : ℝ) = 40 := by
    rw [rmpcPerturbationGain_def, hQ_norm, hR_norm, hP_norm]
    norm_num
  rw [hgain]
  linarith [hrem_norm.trans hcub_le]

/-- Joint non-vacuity benchmark on a two-state, single-input, horizon-$T = 2$ cubic nonlinear
uncertain system ($n_{\mathrm{x}} = 2$, $n_{\mathrm{u}} = 1$, $n_{\mathrm{c}} = 6$,
$n_{\mathrm{f}} = 4$) with Lagrange Hessian overbound: all standing assumptions hold simultaneously
with strictly positive curvature and nonvanishing step-zero linearization mismatch at a nonzero
feasible state $x_0$, and an optimal RMPC feedback selector simultaneously achieves multi-step
recursive feasibility, closed-loop constraint satisfaction, regional ISS-Lyapunov dissipation,
regional discrete-time ISS, and zero-disturbance convergence to the origin. -/
theorem exists_planar_horizon2_nonlinear_rmpc_iss :
    ∃ (f : (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (E : (Fin 2 → ℝ) × (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (c : Fin 6 → (Fin 2 ⊕ Fin 1 → ℝ)) (b : Fin 6 → ℝ)
      (cf : Fin 4 → Fin 2 → ℝ) (bf : Fin 4 → ℝ)
      (Q P : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (Kf : Matrix (Fin 1) (Fin 2) ℝ)
      (sel : (Fin 2 → ℝ) → RMPCCandidate 2 1)
      (x₀ : Fin 2 → ℝ),
      let σ := lagrangeOverbound f E (constraintPolytope c b)
      IsWellPosedSystem f E ∧
      IsAdmissibleConstraintSet c b ∧
      IsOriginInteriorTerminalSet cf bf ∧
      Q.PosDef ∧ R.PosDef ∧ P.PosDef ∧
      0 < curvatureBound f E (constraintPolytope c b) 0 ∧
      IsUncertainLinearizationBound f E (constraintPolytope c b) σ ∧
      IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf ∧
      IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf ∧
      (x₀ ≠ 0 ∧ x₀ ∈ feasibleRegion f σ c b cf bf 2 ∧
        stepZeroRemainder f x₀ (sel x₀) ≠ 0) ∧
      (∀ x ∈ feasibleRegion f σ c b cf bf 2,
        IsOptimalRMPCCandidate f σ c b cf bf Q R P 2 x (sel x)) ∧
      (∀ x_init ∈ feasibleRegion f σ c b cf bf 2,
        ∀ w : ℕ → Fin 2 → ℝ, (∀ t, w t ∈ unitInfBall 2) → ∀ t : ℕ,
          let x := closedLoopRollout f E x_init (fun _ s ↦ rmpcFeedbackInput (sel s)) w
          x t ∈ feasibleRegion f σ c b cf bf 2 ∧
          IsAnchoredNominalRMPCFeasible f σ c b cf bf 2 (x t) (sel (x t)) ∧
          (x t, rmpcFeedbackInput (sel (x t))) ∈ constraintPolytope c b) ∧
      Dynamics.IsDiscreteISSLyapunovOn
        (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
        (feasibleRegion f σ c b cf bf 2) (unitInfBall 2) (optimalValue f σ c b cf bf Q R P 2) ∧
      Dynamics.IsDiscreteISSOn
        (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
        (feasibleRegion f σ c b cf bf 2) (unitInfBall 2) ∧
      (∀ x_init ∈ feasibleRegion f σ c b cf bf 2,
        Filter.Tendsto
          (Dynamics.discreteDisturbanceTraj
            (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w) x_init 0)
          Filter.atTop (nhds 0)) := by
  classical
  obtain ⟨hcurv0, _, hσ_lower, _⟩ := pb_curvature_and_sigma_bounds
  obtain ⟨hwell, hadm, hXf_int, hσ, hrpi, hlyap⟩ := pb_standing
  have hQ : pbQ.PosDef := bench_posDef_diagonal fun _ ↦ zero_lt_one
  have hR : pbR.PosDef := bench_posDef_diagonal fun _ ↦ zero_lt_one
  have hP : pbP.PosDef := bench_posDef_diagonal fun _ ↦ zero_lt_two
  let defaultCand : RMPCCandidate 2 1 :=
    { z := 0, v := 0, ψx := 0, ψu := 0, Φx := 0, Φu := 0, τ := 0 }
  have hex : ∀ x ∈ feasibleRegion pbF pbSigma pbC pbB pbCf pbBf 2,
      ∃ cand : RMPCCandidate 2 1,
        IsOptimalRMPCCandidate pbF pbSigma pbC pbB pbCf pbBf pbQ pbR pbP 2 x cand :=
    fun x hx ↦ exists_isOptimalRMPCCandidate_lagrangeOverbound_const pbQ pbR pbP
      hwell hadm hrpi hx
  let sel : (Fin 2 → ℝ) → RMPCCandidate 2 1 :=
    fun x ↦ if hx : x ∈ feasibleRegion pbF pbSigma pbC pbB pbCf pbBf 2
      then (hex x hx).choose else defaultCand
  have hsel : ∀ x ∈ feasibleRegion pbF pbSigma pbC pbB pbCf pbBf 2,
      IsOptimalRMPCCandidate pbF pbSigma pbC pbB pbCf pbBf pbQ pbR pbP 2 x (sel x) := by
    intro x hx; simp only [sel, hx, ↓reduceDIte]; exact (hex x hx).choose_spec
  have hx₀_ne : pbX₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0; simp [pbX₀] at h0
  have hx₀_Xf : pbX₀ ∈ terminalPolytope pbCf pbBf := by
    rw [mem_pbXf_iff]; simp [pbX₀]
  have hx₀_mem : pbX₀ ∈ feasibleRegion pbF pbSigma pbC pbB pbCf pbBf 2 :=
    terminalPolytope_subset_feasibleRegion 2 hwell.f_zero hadm hrpi hx₀_Xf
  have hx₀_rem : stepZeroRemainder pbF pbX₀ (sel pbX₀) ≠ 0 := by
    intro h0
    have hc := congr_fun h0 0
    rw [pb_stepZeroRemainder_eq (hsel pbX₀ hx₀_mem).feasible] at hc
    simp [pbX₀] at hc
  have hC_bound : ∀ p ∈ constraintPolytope pbC pbB, ‖p‖ ≤ (1 / 16 : ℝ) := by
    intro p hp
    rw [pbC_eq_closedBall, Metric.mem_closedBall, dist_zero_right] at hp
    exact hp
  obtain ⟨hlyap_iss, hiss, htendsto⟩ :=
    iss_of_stepZeroRemainder_bound pbQ pbR pbP hwell hadm hXf_int hσ hrpi hlyap
      hQ hR.posSemidef hP.posSemidef (by decide : 0 < 2) hsel
      hC_bound (by norm_num : (0 : ℝ) < 1 / 128) hσ_lower (by norm_num : (5 / 16 : ℝ) < 1)
      fun x hx ↦ pb_perturbation_remainder_bound (hsel x hx).feasible
  refine ⟨pbF, pbE, pbC, pbB, pbCf, pbBf, pbQ, pbP, pbR, pbKf, sel, pbX₀,
    hwell, hadm, hXf_int, hQ, hR, hP, by linarith, hσ, hrpi, hlyap,
    ⟨hx₀_ne, hx₀_mem, hx₀_rem⟩, hsel, ?_, hlyap_iss, hiss, htendsto⟩
  intro x_init hx_init w hw t
  exact recursive_feasibility_of_selector hwell hadm hXf_int hσ hrpi (by decide : 0 < 2)
    (fun x hx ↦ (hsel x hx).feasible) hx_init hw t

end PlanarNonlinearBenchmark

end Papers.arxiv_2509_18760
