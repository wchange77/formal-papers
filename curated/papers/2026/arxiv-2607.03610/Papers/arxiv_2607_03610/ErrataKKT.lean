module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2607_03610.LTISensorRelaxation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Formalization Note: KKT Multiplier Sign for Relaxed Observer Design

Formalizes a concrete counterexample on canonical LTI sensor-design carriers together with the
sharp repaired KKT stationarity theorem for the relaxed observer-design program of
*Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations*
(`main.tex`, `arXiv:2607.03610v1`).

## Main declarations (`Papers.arxiv_2607_03610.*`)

- `kktSign_repaired`: sharp repaired KKT stationarity condition for the relaxed LTI
  observer-design program over `relaxedDesignFeasibleSet c C_max`, deduced directly from
  `kkt_stationarity_relaxed_observer_design` in `LTISensorRelaxation`.
- `kktSign_counterexample`: genuine convex, `C^2`-smooth, Slater-feasible 1D LTI sensor-design
  instance proving that every multiplier triple satisfying nonnegativity and complementary
  slackness makes the mis-signed stationarity expression `+ ν_pos - ν_neg` strictly negative
  (`≤ -1 / 2`), whereas the repaired sign `- ν_pos + ν_neg = 0` holds uniquely.
- `kktSign_repaired_witness`: explicit instantiation of `kktSign_repaired` on the 1D LTI
  sensor-design problem at `s_star = ![1]` witnessing the unique KKT multiplier triple
  `(0, ![0], ![1 / 2])`.

## Formalization note

Theorem "KKT stationarity for relaxed observer design" in `\label{sec:lti-example}` writes
`+ ν_i^+ - ν_i^-` with `ν_i^+, ν_i^- ≥ 0`, `ν_i^+ s_i⋆ = 0`, and `ν_i^- (1 - s_i⋆) = 0`.
First-order optimality for minimization over `s ∈ [0, 1]^m` with nonnegative multipliers requires
`- ν_i^+ + ν_i^-`.
-/

public section

open Filter Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2607_03610

section ErrataKKT

private lemma hasFDerivAt_sum_coordProj {m : ℕ} {f : (Fin m → ℝ) → ℝ} {s_star : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f s_star) :
    HasFDerivAt f (∑ i : Fin m, fderiv ℝ f s_star (Pi.single i 1) • coordProj i) s_star := by
  refine hf.hasFDerivAt.congr_fderiv ?_
  ext d
  have hd : d = ∑ i : Fin m, d i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_lhs => rw [hd]
  simp only [map_sum, map_smul, smul_eq_mul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, coordProj_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Sharp repaired KKT stationarity condition for relaxed LTI observer design: under Slater's
strict feasibility condition and differentiability of `s ↦ Matrix.trace (Sigma_e s)` at a local
minimizer `s_star ∈ relaxedDesignFeasibleSet c C_max` with `0 < θ`, there exist multipliers
`lam ≥ 0`, `ν_pos ≥ 0`, `ν_neg ≥ 0` satisfying complementary slackness and the repaired
stationarity equation with `- ν_pos i + ν_neg i`. -/
theorem kktSign_repaired {n m p T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (C_cand : Fin m → Matrix (Fin p) (Fin n) ℝ)
    (θ α β γ : ℝ) (hθ : 0 < θ)
    (Sigma_e : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin m → ℝ) (C_max : ℝ) (s_star : Fin m → ℝ)
    (hSigma : DifferentiableAt ℝ (fun s ↦ Matrix.trace (Sigma_e s)) s_star)
    (hs_feas : s_star ∈ relaxedDesignFeasibleSet c C_max)
    (hmin : IsLocalMinOn
      (fun s ↦ -α * Real.log (infoMatrix θ (fun i ↦ sensorGramian A (C_cand i) T) s).det +
        β * Matrix.trace (Sigma_e s) + ∑ i, γ * c i * s i)
      (relaxedDesignFeasibleSet c C_max) s_star)
    (hslater : ∃ s₀ : Fin m → ℝ, (∀ i, 0 < s₀ i ∧ s₀ i < 1) ∧ ∑ i, c i * s₀ i < C_max) :
    ∃ (lam : ℝ) (ν_pos ν_neg : Fin m → ℝ),
      0 ≤ lam ∧ (∀ i, 0 ≤ ν_pos i) ∧ (∀ i, 0 ≤ ν_neg i) ∧
      (∀ i, -α * Matrix.trace
          ((infoMatrix θ (fun j ↦ sensorGramian A (C_cand j) T) s_star)⁻¹ *
            sensorGramian A (C_cand i) T) +
        β * fderiv ℝ (fun s ↦ Matrix.trace (Sigma_e s)) s_star (Pi.single i 1) +
        γ * c i + lam * c i - ν_pos i + ν_neg i = 0) ∧
      lam * (∑ i, c i * s_star i - C_max) = 0 ∧
      (∀ i, ν_pos i * s_star i = 0) ∧ (∀ i, ν_neg i * (1 - s_star i) = 0) :=
  kkt_stationarity_relaxed_observer_design hθ
    (fun i ↦ sensorGramian_posSemidef A (C_cand i) T)
    hs_feas hslater (hasFDerivAt_sum_coordProj hSigma) hmin

private lemma sensorGramian_zero_one_zero :
    sensorGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 1 := by
  rw [sensorGramian_row_eq_transpose_mul]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]

private lemma infoMatrix_oneDim_eq (s : Fin 1 → ℝ) :
    infoMatrix 1 (fun _ : Fin 1 ↦
      sensorGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) s =
      Matrix.of (fun _ _ ↦ 1 + s 0) := by
  rw [infoMatrix_apply, Fin.sum_univ_one, sensorGramian_zero_one_zero]
  ext i j
  fin_cases i; fin_cases j
  simp

private lemma det_infoMatrix_oneDim (s : Fin 1 → ℝ) :
    (infoMatrix 1 (fun _ : Fin 1 ↦
      sensorGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) s).det =
      1 + s 0 := by
  rw [infoMatrix_oneDim_eq, Matrix.det_unique]
  simp

private lemma trace_inv_infoMatrix_oneDim :
    Matrix.trace ((infoMatrix 1 (fun _ : Fin 1 ↦
      sensorGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)
      ![(1 : ℝ)])⁻¹ *
      sensorGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) =
      (1 / 2 : ℝ) := by
  have hG : infoMatrix 1 (fun _ : Fin 1 ↦
      sensorGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)
      ![(1 : ℝ)] = Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) := by
    rw [infoMatrix_oneDim_eq]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hinv : (Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)))⁻¹ =
      Matrix.of (fun _ _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  rw [hG, hinv, sensorGramian_zero_one_zero, mul_one]
  simp [Matrix.trace]

private lemma oneDim_strictMinOn :
    ![(1 : ℝ)] ∈ relaxedDesignFeasibleSet (![(1 : ℝ)]) 2 ∧
      ∀ s ∈ relaxedDesignFeasibleSet (![(1 : ℝ)]) 2, s ≠ ![(1 : ℝ)] →
        -(1 : ℝ) * Real.log (infoMatrix 1 (fun _ : Fin 1 ↦
            sensorGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)
            ![(1 : ℝ)]).det +
          (0 : ℝ) * Matrix.trace (0 : Matrix (Fin 1) (Fin 1) ℝ) +
          ∑ i : Fin 1, 0 * (![(1 : ℝ)] i) * ![(1 : ℝ)] i <
        -(1 : ℝ) * Real.log (infoMatrix 1 (fun _ : Fin 1 ↦
            sensorGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)
            s).det +
          (0 : ℝ) * Matrix.trace (0 : Matrix (Fin 1) (Fin 1) ℝ) +
          ∑ i : Fin 1, 0 * (![(1 : ℝ)] i) * s i := by
  refine ⟨(mem_relaxedDesignFeasibleSet_iff (![(1 : ℝ)]) 2).mpr
    ⟨fun i ↦ by fin_cases i; simp, by simp⟩, ?_⟩
  intro s hs hne
  rw [mem_relaxedDesignFeasibleSet_iff] at hs
  rw [det_infoMatrix_oneDim, det_infoMatrix_oneDim]
  simp only [neg_mul, one_mul, zero_mul, add_zero, Finset.sum_const_zero,
    Matrix.cons_val_zero]
  have hs0_ne : s 0 ≠ 1 := by
    intro h0
    apply hne
    ext i
    fin_cases i
    exact h0
  have hs0_lt : s 0 < 1 := lt_of_le_of_ne (hs.1 0).2 hs0_ne
  have hpos : 0 < 1 + s 0 := by linarith [(hs.1 0).1]
  have hlt : 1 + s 0 < 1 + (1 : ℝ) := by linarith
  exact neg_lt_neg (Real.log_lt_log hpos hlt)

private lemma oneDim_multipliers_unique
    {lam : ℝ} {ν_pos ν_neg : Fin 1 → ℝ}
    (hstat : ∀ i : Fin 1,
      -(1 : ℝ) * Matrix.trace ((infoMatrix 1 (fun _ : Fin 1 ↦
          sensorGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)
          ![(1 : ℝ)])⁻¹ *
          sensorGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) +
        (0 : ℝ) * fderiv ℝ (fun _ : Fin 1 → ℝ ↦
          Matrix.trace (0 : Matrix (Fin 1) (Fin 1) ℝ)) ![(1 : ℝ)] (Pi.single i 1) +
        (0 : ℝ) * (![(1 : ℝ)] i) + lam * (![(1 : ℝ)] i) - ν_pos i + ν_neg i = 0)
    (hcs1 : lam * (∑ i : Fin 1, (![(1 : ℝ)] i) * (![(1 : ℝ)] i) - 2) = 0)
    (hcs2 : ∀ i : Fin 1, ν_pos i * (![(1 : ℝ)] i) = 0) :
    lam = 0 ∧ ν_pos = ![(0 : ℝ)] ∧ ν_neg = ![(1 / 2 : ℝ)] := by
  have hlam0 : lam = 0 := by
    have hne : (∑ i : Fin 1, (![(1 : ℝ)] i) * (![(1 : ℝ)] i) - 2) ≠ 0 := by
      simp; norm_num
    exact (mul_eq_zero.mp hcs1).resolve_right hne
  have hνp0_val : ν_pos 0 = 0 := by
    have hcs := hcs2 0
    simp only [Matrix.cons_val_zero, mul_one] at hcs
    exact hcs
  have hst := hstat 0
  rw [trace_inv_infoMatrix_oneDim, hlam0, hνp0_val] at hst
  simp only [neg_mul, one_mul, zero_mul, add_zero, sub_zero, Matrix.cons_val_zero] at hst
  have hνm0_val : ν_neg 0 = 1 / 2 := by linarith
  refine ⟨hlam0, ?_, ?_⟩
  · ext i; fin_cases i; exact hνp0_val
  · ext i; fin_cases i; exact hνm0_val

/-- Concrete counterexample to the inverted box-multiplier sign (`+ ν_pos - ν_neg = 0`) in KKT
stationarity for relaxed observer design: on the 1-state 1-sensor LTI system
`(n = 1, m = 1, A = 0, C̄₀ = [1], T = 0, θ = 1, α = 1, β = 0, γ = 0, c = [1], C_max = 2)`,
the canonical affine information matrix `G(s) = [[1 + s 0]]` is positive definite on
`relaxedDesignFeasibleSet c C_max`, the relaxed objective `J(s) = -log(1 + s 0)` is convex and
`C^2`-smooth on `relaxedDesignFeasibleSet c C_max`, Slater's condition holds strictly at
`s₀ = ![1 / 2]`, and `s_star = ![1]` is the unique global minimizer; yet every multiplier triple
`(lam, ν_pos, ν_neg)` satisfying nonnegativity and complementary slackness makes the inverted
stationarity expression `≤ -1 / 2 < 0`, whereas the repaired sign `- ν_pos + ν_neg = 0` holds
uniquely at `(0, ![0], ![1 / 2])`. -/
theorem kktSign_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ)
      (C_cand : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (Sigma_e : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (c s₀ s_star : Fin 1 → ℝ) (θ α β γ C_max : ℝ),
      0 < θ ∧ 0 < α ∧ β = 0 ∧ γ = 0 ∧
      (∀ s ∈ relaxedDesignFeasibleSet c C_max,
        infoMatrix θ (fun i ↦ sensorGramian A (C_cand i) 0) s =
          Matrix.of (fun _ _ ↦ 1 + s 0) ∧
        (infoMatrix θ (fun i ↦ sensorGramian A (C_cand i) 0) s).PosDef) ∧
      ConvexOn ℝ (relaxedDesignFeasibleSet c C_max)
        (fun s ↦ -α * Real.log
            (infoMatrix θ (fun i ↦ sensorGramian A (C_cand i) 0) s).det +
          β * Matrix.trace (Sigma_e s) + ∑ i, γ * c i * s i) ∧
      ContDiffOn ℝ 2
        (fun s ↦ -α * Real.log
            (infoMatrix θ (fun i ↦ sensorGramian A (C_cand i) 0) s).det +
          β * Matrix.trace (Sigma_e s) + ∑ i, γ * c i * s i)
        (relaxedDesignFeasibleSet c C_max) ∧
      Differentiable ℝ (fun s ↦ Matrix.trace (Sigma_e s)) ∧
      ((∀ i, 0 < s₀ i ∧ s₀ i < 1) ∧ ∑ i, c i * s₀ i < C_max) ∧
      (s_star ∈ relaxedDesignFeasibleSet c C_max ∧
        ∀ s ∈ relaxedDesignFeasibleSet c C_max, s ≠ s_star →
          -α * Real.log
              (infoMatrix θ (fun i ↦ sensorGramian A (C_cand i) 0) s_star).det +
            β * Matrix.trace (Sigma_e s_star) + ∑ i, γ * c i * s_star i <
          -α * Real.log
              (infoMatrix θ (fun i ↦ sensorGramian A (C_cand i) 0) s).det +
            β * Matrix.trace (Sigma_e s) + ∑ i, γ * c i * s i) ∧
      (∀ (lam : ℝ) (ν_pos ν_neg : Fin 1 → ℝ),
        0 ≤ lam → (∀ i, 0 ≤ ν_pos i) → (∀ i, 0 ≤ ν_neg i) →
        lam * (∑ i, c i * s_star i - C_max) = 0 →
        (∀ i, ν_pos i * s_star i = 0) →
        (∀ i, ν_neg i * (1 - s_star i) = 0) →
        (∀ i, -α * Matrix.trace
            ((infoMatrix θ (fun j ↦ sensorGramian A (C_cand j) 0) s_star)⁻¹ *
              sensorGramian A (C_cand i) 0) +
          β * fderiv ℝ (fun s ↦ Matrix.trace (Sigma_e s)) s_star (Pi.single i 1) +
          γ * c i + lam * c i + ν_pos i - ν_neg i ≤ -1 / 2) ∧
        ¬ (∀ i, -α * Matrix.trace
            ((infoMatrix θ (fun j ↦ sensorGramian A (C_cand j) 0) s_star)⁻¹ *
              sensorGramian A (C_cand i) 0) +
          β * fderiv ℝ (fun s ↦ Matrix.trace (Sigma_e s)) s_star (Pi.single i 1) +
          γ * c i + lam * c i + ν_pos i - ν_neg i = 0)) ∧
      (∃! p : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ),
        0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2.1 i) ∧ (∀ i, 0 ≤ p.2.2 i) ∧
        (∀ i, -α * Matrix.trace
            ((infoMatrix θ (fun j ↦ sensorGramian A (C_cand j) 0) s_star)⁻¹ *
              sensorGramian A (C_cand i) 0) +
          β * fderiv ℝ (fun s ↦ Matrix.trace (Sigma_e s)) s_star (Pi.single i 1) +
          γ * c i + p.1 * c i - p.2.1 i + p.2.2 i = 0) ∧
        p.1 * (∑ i, c i * s_star i - C_max) = 0 ∧
        (∀ i, p.2.1 i * s_star i = 0) ∧ (∀ i, p.2.2 i * (1 - s_star i) = 0)) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let C_cand : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Sigma_e : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let c : Fin 1 → ℝ := ![1]
  let s₀ : Fin 1 → ℝ := ![1 / 2]
  let s_star : Fin 1 → ℝ := ![1]
  refine ⟨A, C_cand, Sigma_e, c, s₀, s_star, 1, 1, 0, 0, 2,
    zero_lt_one, zero_lt_one, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [mem_relaxedDesignFeasibleSet_iff] at hs
    exact ⟨infoMatrix_oneDim_eq s, infoMatrix_posDef zero_lt_one (fun i ↦ (hs.1 i).1)
      fun i ↦ sensorGramian_posSemidef A (C_cand i) 0⟩
  · have htr_conv : ConvexOn ℝ {s : Fin 1 → ℝ | ∀ i, 0 ≤ s i}
        (fun s ↦ Matrix.trace (Sigma_e s)) :=
      ⟨fun x hx y hy a b ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),
        fun x _ y _ a b _ _ _ ↦ by simp [Sigma_e]⟩
    exact convexOn_relaxedObserverObj_feasibleSet zero_lt_one
      (fun i ↦ sensorGramian_posSemidef A (C_cand i) 0) zero_le_one le_rfl htr_conv
  · have hJ_eq : (fun s : Fin 1 → ℝ ↦ -(1 : ℝ) * Real.log
        (infoMatrix 1 (fun i ↦ sensorGramian A (C_cand i) 0) s).det +
        (0 : ℝ) * Matrix.trace (Sigma_e s) + ∑ i, 0 * c i * s i) =
        fun s ↦ -Real.log (1 + s 0) := by
      ext s
      rw [det_infoMatrix_oneDim]
      simp [Sigma_e]
    rw [hJ_eq]
    intro s hs
    rw [mem_relaxedDesignFeasibleSet_iff] at hs
    have hpos : 1 + s 0 ≠ 0 := by linarith [(hs.1 0).1]
    have haff : ContDiffAt ℝ 2 (fun u : Fin 1 → ℝ ↦ 1 + u 0) s :=
      contDiffAt_const.add
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.contDiffAt
    exact ((Real.contDiffAt_log.mpr hpos).comp s haff).neg.contDiffWithinAt
  · simp only [Sigma_e, Matrix.trace_zero]
    exact differentiable_const (0 : ℝ)
  · refine ⟨fun i ↦ by fin_cases i; simp [s₀]; norm_num, ?_⟩
    simp [c, s₀]; norm_num
  · exact oneDim_strictMinOn
  · intro lam ν_pos ν_neg hlam hνp hνm hcs1 hcs2 hcs3
    have hlam0 : lam = 0 := by
      have hne : ∑ i : Fin 1, c i * s_star i - 2 ≠ 0 := by
        simp [c, s_star]; norm_num
      exact (mul_eq_zero.mp hcs1).resolve_right hne
    have hνp0 : ν_pos 0 = 0 := by
      have hcs := hcs2 0
      simpa [s_star] using hcs
    have hle : ∀ i : Fin 1,
        -(1 : ℝ) * Matrix.trace
            ((infoMatrix 1 (fun j ↦ sensorGramian A (C_cand j) 0) s_star)⁻¹ *
              sensorGramian A (C_cand i) 0) +
          (0 : ℝ) * fderiv ℝ (fun s ↦ Matrix.trace (Sigma_e s)) s_star (Pi.single i 1) +
          (0 : ℝ) * c i + lam * c i + ν_pos i - ν_neg i ≤ -1 / 2 := by
      intro i
      rcases Fin.eq_zero i with rfl
      rw [trace_inv_infoMatrix_oneDim, hlam0, hνp0]
      simp only [neg_mul, one_mul, zero_mul, add_zero]
      linarith [hνm 0]
    refine ⟨hle, fun hzero ↦ ?_⟩
    linarith [hle 0, hzero 0]
  · refine ⟨(0, ![0], ![1 / 2]),
      ⟨le_rfl, fun i ↦ by fin_cases i; rfl, fun i ↦ by fin_cases i; norm_num,
        fun i ↦ by
          rcases Fin.eq_zero i with rfl
          rw [trace_inv_infoMatrix_oneDim]
          simp [c],
        by simp, fun i ↦ by fin_cases i; simp [s_star], fun i ↦ by fin_cases i; simp [s_star]⟩,
      ?_⟩
    rintro ⟨lam, νp, νm⟩ ⟨_, _, _, hstat, hcs1, hcs2, _⟩
    obtain ⟨rfl, rfl, rfl⟩ := oneDim_multipliers_unique hstat hcs1 hcs2
    rfl

/-- Concrete instantiation of `kktSign_repaired` on the 1D LTI sensor-design problem
(`n = 1`, `m = 1`, `A = 0`, `C̄₀ = [1]`, `T = 0`, `θ = 1`, `α = 1`, `β = 0`, `γ = 0`, `c = [1]`,
`C_max = 2`, `s_star = ![1]`): `kktSign_repaired` yields a valid multiplier triple for the
repaired `- ν_pos + ν_neg` KKT equations, and `(0, ![0], ![1 / 2])` is the unique such
triple. -/
theorem kktSign_repaired_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C_cand : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Sigma_e : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let c : Fin 1 → ℝ := ![1]
    let s_star : Fin 1 → ℝ := ![1]
    (∃ (lam : ℝ) (ν_pos ν_neg : Fin 1 → ℝ),
      0 ≤ lam ∧ (∀ i, 0 ≤ ν_pos i) ∧ (∀ i, 0 ≤ ν_neg i) ∧
      (∀ i, -(1 : ℝ) * Matrix.trace
          ((infoMatrix 1 (fun j ↦ sensorGramian A (C_cand j) 0) s_star)⁻¹ *
            sensorGramian A (C_cand i) 0) +
        (0 : ℝ) * fderiv ℝ (fun s ↦ Matrix.trace (Sigma_e s)) s_star (Pi.single i 1) +
        (0 : ℝ) * c i + lam * c i - ν_pos i + ν_neg i = 0) ∧
      lam * (∑ i, c i * s_star i - 2) = 0 ∧
      (∀ i, ν_pos i * s_star i = 0) ∧ (∀ i, ν_neg i * (1 - s_star i) = 0)) ∧
    (∀ (lam : ℝ) (ν_pos ν_neg : Fin 1 → ℝ),
      0 ≤ lam → (∀ i, 0 ≤ ν_pos i) → (∀ i, 0 ≤ ν_neg i) →
      (∀ i, -(1 : ℝ) * Matrix.trace
          ((infoMatrix 1 (fun j ↦ sensorGramian A (C_cand j) 0) s_star)⁻¹ *
            sensorGramian A (C_cand i) 0) +
        (0 : ℝ) * fderiv ℝ (fun s ↦ Matrix.trace (Sigma_e s)) s_star (Pi.single i 1) +
        (0 : ℝ) * c i + lam * c i - ν_pos i + ν_neg i = 0) →
      lam * (∑ i, c i * s_star i - 2) = 0 →
      (∀ i, ν_pos i * s_star i = 0) → (∀ i, ν_neg i * (1 - s_star i) = 0) →
      lam = 0 ∧ ν_pos = ![0] ∧ ν_neg = ![1 / 2]) := by
  intro A C_cand Sigma_e c s_star
  refine ⟨?_, ?_⟩
  · have hSigma : DifferentiableAt ℝ (fun s ↦ Matrix.trace (Sigma_e s)) s_star := by
      simp only [Sigma_e, Matrix.trace_zero]
      exact differentiableAt_const (0 : ℝ)
    have hmin : IsLocalMinOn
        (fun s ↦ -(1 : ℝ) * Real.log
            (infoMatrix 1 (fun i ↦ sensorGramian A (C_cand i) 0) s).det +
          (0 : ℝ) * Matrix.trace (Sigma_e s) + ∑ i, 0 * c i * s i)
        (relaxedDesignFeasibleSet c 2) s_star := by
      refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
      by_cases hEq : s = s_star
      · rw [hEq]
      · exact (oneDim_strictMinOn.2 s hs hEq).le
    have hslater : ∃ s₀ : Fin 1 → ℝ, (∀ i, 0 < s₀ i ∧ s₀ i < 1) ∧ ∑ i, c i * s₀ i < 2 :=
      ⟨![1 / 2], fun i ↦ by fin_cases i; simp; norm_num, by simp [c]; norm_num⟩
    exact kktSign_repaired A C_cand 1 1 0 0 zero_lt_one Sigma_e c 2 s_star
      hSigma oneDim_strictMinOn.1 hmin hslater
  · intro lam ν_pos ν_neg _ _ _ hstat hcs1 hcs2 _
    exact oneDim_multipliers_unique hstat hcs1 hcs2

private lemma twoDim_sensorGramian (k : Fin 2) :
    sensorGramian (0 : Matrix (Fin 2) (Fin 2) ℝ)
      ((![Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j.1 = 0 then (1 : ℝ) else 0,
          Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j.1 = 1 then (1 : ℝ) else 0] :
        Fin 2 → Matrix (Fin 1) (Fin 2) ℝ) k) 0 =
      Matrix.of fun i j ↦ if i = k ∧ j = k then (1 : ℝ) else 0 := by
  rw [sensorGramian_row_eq_transpose_mul]
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma infoMatrix_twoDim_eq (s : Fin 2 → ℝ) :
    infoMatrix 1 (fun k : Fin 2 ↦
      sensorGramian (0 : Matrix (Fin 2) (Fin 2) ℝ)
        ((![Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j.1 = 0 then (1 : ℝ) else 0,
            Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j.1 = 1 then (1 : ℝ) else 0] :
          Fin 2 → Matrix (Fin 1) (Fin 2) ℝ) k) 0) s =
      Matrix.of fun i j ↦ if i = j then 1 + s i else 0 := by
  rw [infoMatrix_apply, Fin.sum_univ_two, twoDim_sensorGramian 0, twoDim_sensorGramian 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma det_infoMatrix_twoDim (s : Fin 2 → ℝ) :
    (infoMatrix 1 (fun k : Fin 2 ↦
      sensorGramian (0 : Matrix (Fin 2) (Fin 2) ℝ)
        ((![Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j.1 = 0 then (1 : ℝ) else 0,
            Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j.1 = 1 then (1 : ℝ) else 0] :
          Fin 2 → Matrix (Fin 1) (Fin 2) ℝ) k) 0) s).det =
      (1 + s 0) * (1 + s 1) := by
  rw [infoMatrix_twoDim_eq, Matrix.det_fin_two]
  simp

private lemma trace_inv_infoMatrix_twoDim (k : Fin 2) :
    Matrix.trace ((infoMatrix 1 (fun j : Fin 2 ↦
      sensorGramian (0 : Matrix (Fin 2) (Fin 2) ℝ)
        ((![Matrix.of fun (_ : Fin 1) (l : Fin 2) ↦ if l.1 = 0 then (1 : ℝ) else 0,
            Matrix.of fun (_ : Fin 1) (l : Fin 2) ↦ if l.1 = 1 then (1 : ℝ) else 0] :
          Fin 2 → Matrix (Fin 1) (Fin 2) ℝ) j) 0)
      ![(1 : ℝ), 1])⁻¹ *
      sensorGramian (0 : Matrix (Fin 2) (Fin 2) ℝ)
        ((![Matrix.of fun (_ : Fin 1) (l : Fin 2) ↦ if l.1 = 0 then (1 : ℝ) else 0,
            Matrix.of fun (_ : Fin 1) (l : Fin 2) ↦ if l.1 = 1 then (1 : ℝ) else 0] :
          Fin 2 → Matrix (Fin 1) (Fin 2) ℝ) k) 0) =
      (1 / 2 : ℝ) := by
  have hG : infoMatrix 1 (fun j : Fin 2 ↦
      sensorGramian (0 : Matrix (Fin 2) (Fin 2) ℝ)
        ((![Matrix.of fun (_ : Fin 1) (l : Fin 2) ↦ if l.1 = 0 then (1 : ℝ) else 0,
            Matrix.of fun (_ : Fin 1) (l : Fin 2) ↦ if l.1 = 1 then (1 : ℝ) else 0] :
          Fin 2 → Matrix (Fin 1) (Fin 2) ℝ) j) 0)
      ![(1 : ℝ), 1] = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 0 := by
    rw [infoMatrix_twoDim_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hinv : (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 0)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else 0 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [hG, hinv, twoDim_sensorGramian k]
  fin_cases k <;> simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

private lemma twoDim_strictMinOn :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let C_cand : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
      ![Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0,
        Matrix.of fun _ j ↦ if j.1 = 1 then 1 else 0]
    let c : Fin 2 → ℝ := ![1, 1]
    let s_star : Fin 2 → ℝ := ![1, 1]
    s_star ∈ relaxedDesignFeasibleSet c 3 ∧
      ∀ s ∈ relaxedDesignFeasibleSet c 3, s ≠ s_star →
        -(1 : ℝ) * Real.log (infoMatrix 1 (fun i ↦ sensorGramian A (C_cand i) 0) s_star).det +
          (0 : ℝ) * Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℝ) +
          ∑ i : Fin 2, 0 * c i * s_star i <
        -(1 : ℝ) * Real.log (infoMatrix 1 (fun i ↦ sensorGramian A (C_cand i) 0) s).det +
          (0 : ℝ) * Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℝ) +
          ∑ i : Fin 2, 0 * c i * s i := by
  intro A C_cand c s_star
  refine ⟨(mem_relaxedDesignFeasibleSet_iff c 3).mpr
    ⟨fun i ↦ by fin_cases i <;> simp [s_star], by
      simp [c, s_star, Fin.sum_univ_two]; norm_num⟩, ?_⟩
  intro s hs hne
  rw [mem_relaxedDesignFeasibleSet_iff] at hs
  rw [det_infoMatrix_twoDim, det_infoMatrix_twoDim]
  simp only [neg_mul, one_mul, zero_mul, add_zero, Finset.sum_const_zero,
    s_star, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpos0 : 0 < 1 + s 0 := by linarith [(hs.1 0).1]
  have hpos1 : 0 < 1 + s 1 := by linarith [(hs.1 1).1]
  have hle0 : 1 + s 0 ≤ 1 + (1 : ℝ) := by linarith [(hs.1 0).2]
  have hle1 : 1 + s 1 ≤ 1 + (1 : ℝ) := by linarith [(hs.1 1).2]
  have hne_or : s 0 ≠ 1 ∨ s 1 ≠ 1 := by
    by_contra h
    push Not at h
    apply hne
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hprod_lt : (1 + s 0) * (1 + s 1) < (1 + (1 : ℝ)) * (1 + 1) := by
    rcases hne_or with h0 | h1
    · have hlt0 : 1 + s 0 < 1 + (1 : ℝ) := by linarith [lt_of_le_of_ne (hs.1 0).2 h0]
      nlinarith
    · have hlt1 : 1 + s 1 < 1 + (1 : ℝ) := by linarith [lt_of_le_of_ne (hs.1 1).2 h1]
      nlinarith
  exact neg_lt_neg (Real.log_lt_log (mul_pos hpos0 hpos1) hprod_lt)

/-- Non-degenerate 2D (`n = 2`, `m = 2`, `p = 1`, `T = 0`) instantiation of `kktSign_repaired` on
the canonical two-sensor diagonal LTI problem (`A = 0`, `C_cand = ![e₀ᵀ, e₁ᵀ]`, `c = ![1, 1]`,
`C_max = 3`, `s_star = ![1, 1]`, `s₀ = ![1 / 2, 1 / 2]`, `θ = 1`, `α = 1`, `β = 0`, `γ = 0`):
witnesses `infoMatrix`, `.det`, strict global minimality, Slater feasibility, existence of
repaired KKT multipliers via `kktSign_repaired`, and uniqueness of `(0, ![0, 0], ![1 / 2, 1 / 2])`.
-/
theorem kktSign_repaired_nondegenerate_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let C_cand : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
      ![Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0,
        Matrix.of fun _ j ↦ if j.1 = 1 then 1 else 0]
    let Sigma_e : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let c : Fin 2 → ℝ := ![1, 1]
    let s_star : Fin 2 → ℝ := ![1, 1]
    let s₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ s : Fin 2 → ℝ,
      infoMatrix 1 (fun i ↦ sensorGramian A (C_cand i) 0) s =
        (Matrix.of fun i j ↦ if i = j then 1 + s i else 0) ∧
      (infoMatrix 1 (fun i ↦ sensorGramian A (C_cand i) 0) s).det = (1 + s 0) * (1 + s 1)) ∧
    ((∀ i, 0 < s₀ i ∧ s₀ i < 1) ∧ ∑ i, c i * s₀ i < 3) ∧
    (s_star ∈ relaxedDesignFeasibleSet c 3 ∧
      ∀ s ∈ relaxedDesignFeasibleSet c 3, s ≠ s_star →
        -(1 : ℝ) * Real.log (infoMatrix 1 (fun i ↦ sensorGramian A (C_cand i) 0) s_star).det +
          (0 : ℝ) * Matrix.trace (Sigma_e s_star) + ∑ i, 0 * c i * s_star i <
        -(1 : ℝ) * Real.log (infoMatrix 1 (fun i ↦ sensorGramian A (C_cand i) 0) s).det +
          (0 : ℝ) * Matrix.trace (Sigma_e s) + ∑ i, 0 * c i * s i) ∧
    (∃ (lam : ℝ) (ν_pos ν_neg : Fin 2 → ℝ),
      0 ≤ lam ∧ (∀ i, 0 ≤ ν_pos i) ∧ (∀ i, 0 ≤ ν_neg i) ∧
      (∀ i, -(1 : ℝ) * Matrix.trace
          ((infoMatrix 1 (fun j ↦ sensorGramian A (C_cand j) 0) s_star)⁻¹ *
            sensorGramian A (C_cand i) 0) +
        (0 : ℝ) * fderiv ℝ (fun s ↦ Matrix.trace (Sigma_e s)) s_star (Pi.single i 1) +
        (0 : ℝ) * c i + lam * c i - ν_pos i + ν_neg i = 0) ∧
      lam * (∑ i, c i * s_star i - 3) = 0 ∧
      (∀ i, ν_pos i * s_star i = 0) ∧ (∀ i, ν_neg i * (1 - s_star i) = 0)) ∧
    (∀ (lam : ℝ) (ν_pos ν_neg : Fin 2 → ℝ),
      0 ≤ lam → (∀ i, 0 ≤ ν_pos i) → (∀ i, 0 ≤ ν_neg i) →
      (∀ i, -(1 : ℝ) * Matrix.trace
          ((infoMatrix 1 (fun j ↦ sensorGramian A (C_cand j) 0) s_star)⁻¹ *
            sensorGramian A (C_cand i) 0) +
        (0 : ℝ) * fderiv ℝ (fun s ↦ Matrix.trace (Sigma_e s)) s_star (Pi.single i 1) +
        (0 : ℝ) * c i + lam * c i - ν_pos i + ν_neg i = 0) →
      lam * (∑ i, c i * s_star i - 3) = 0 →
      (∀ i, ν_pos i * s_star i = 0) → (∀ i, ν_neg i * (1 - s_star i) = 0) →
      lam = 0 ∧ ν_pos = ![0, 0] ∧ ν_neg = ![1 / 2, 1 / 2]) := by
  intro A C_cand Sigma_e c s_star s₀
  have hslater : (∀ i, 0 < s₀ i ∧ s₀ i < 1) ∧ ∑ i, c i * s₀ i < 3 := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [s₀] <;> norm_num, ?_⟩
    simp [c, s₀, Fin.sum_univ_two]; norm_num
  have hstrict := twoDim_strictMinOn
  refine ⟨fun s ↦ ⟨infoMatrix_twoDim_eq s, det_infoMatrix_twoDim s⟩, hslater, hstrict, ?_, ?_⟩
  · have hSigma : DifferentiableAt ℝ (fun s ↦ Matrix.trace (Sigma_e s)) s_star := by
      simp only [Sigma_e, Matrix.trace_zero]
      exact differentiableAt_const (0 : ℝ)
    have hmin : IsLocalMinOn
        (fun s ↦ -(1 : ℝ) * Real.log
            (infoMatrix 1 (fun i ↦ sensorGramian A (C_cand i) 0) s).det +
          (0 : ℝ) * Matrix.trace (Sigma_e s) + ∑ i, 0 * c i * s i)
        (relaxedDesignFeasibleSet c 3) s_star := by
      refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
      by_cases hEq : s = s_star
      · rw [hEq]
      · exact (hstrict.2 s hs hEq).le
    exact kktSign_repaired A C_cand 1 1 0 0 zero_lt_one Sigma_e c 3 s_star
      hSigma hstrict.1 hmin ⟨s₀, hslater⟩
  · intro lam ν_pos ν_neg _ _ _ hstat hcs1 hcs2 _
    have hlam0 : lam = 0 := by
      have hne : ∑ i : Fin 2, c i * s_star i - 3 ≠ 0 := by
        simp [c, s_star, Fin.sum_univ_two]; norm_num
      exact (mul_eq_zero.mp hcs1).resolve_right hne
    have hνp : ∀ i : Fin 2, ν_pos i = 0 := fun i ↦ by
      have hcs := hcs2 i
      fin_cases i <;> simpa [s_star] using hcs
    have hνm : ∀ i : Fin 2, ν_neg i = 1 / 2 := fun i ↦ by
      have hst := hstat i
      rw [trace_inv_infoMatrix_twoDim i, hlam0, hνp i] at hst
      simp only [neg_mul, one_mul, zero_mul, add_zero, sub_zero] at hst
      linarith
    refine ⟨hlam0, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [hνp]
    · ext i; fin_cases i <;> simp [hνm]

end ErrataKKT

end Papers.arxiv_2607_03610
