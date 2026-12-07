module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine J. Pearce, Ilse C. F. Ipsen,
   Mansoor A. Haider, Arvind K. Saibaba, Ralph C. Smith, "Robust Parameter Identifiability
   Analysis via Column Subset Selection", arXiv:2205.04203v1, https://arxiv.org/abs/2205.04203.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04203.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.PicardLindelof

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Epidemiological Compartment Models and Dynamical System Sensitivity Realization

Formalization of `sec2.tex:33-61`, `supp.tex:14-61` (`EpiDiags.png`, `tab:epiTab`), and
`supp3.tex:1-51` (`e_dyn`) inside `namespace Papers.«arxiv-2205.04203»`:

1. Diagram-consistent `svirField` (`fig:SIRdiags`(c), repairing `sec2.tex:41`), population
   conservation, local Picard-Lindelöf well-posedness, `svirSensitivityMatrix`, and discrepancy
   witness `erratum_sec2_svir_conservation_witness` for printed `sec2.tex:41`.
2. Five nested epidemiological compartment models (`sirField`, `seirField`, `svirField`,
   `sevirField`, `covidFieldWith`/`covidField`), conservation, reductions, and `tab:epiTab`.
3. Dynamical system realization (`supp3.tex`, eq. `e_dyn`) for any full-column-rank `S`.
-/

public section

open scoped Matrix NNReal

namespace Papers.arxiv_2205_04203

private theorem total_const_of_field_sum_zero {d : ℕ}
    (field : (Fin d → ℝ) → (Fin d → ℝ)) (hsum : ∀ y, ∑ i : Fin d, field y i = 0)
    {sol : ℝ → Fin d → ℝ} (hsol : ∀ t, HasDerivAt sol (field (sol t)) t) (t : ℝ) :
    ∑ i : Fin d, sol t i = ∑ i : Fin d, sol 0 i := by
  have hP : ∀ s, HasDerivAt (fun τ ↦ ∑ i : Fin d, sol τ i) 0 s := fun s ↦ by
    simpa only [hsum (sol s)] using
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hasDerivAt_pi.mp (hsol s)) i
  exact is_const_of_deriv_eq_zero (fun s ↦ (hP s).differentiableAt) (fun s ↦ (hP s).deriv) t 0

private theorem total_const_Icc_of_field_sum_zero {d : ℕ}
    (field : (Fin d → ℝ) → (Fin d → ℝ)) (hsum : ∀ y, ∑ i : Fin d, field y i = 0)
    {a b : ℝ} {sol : ℝ → Fin d → ℝ}
    (hsol : ∀ t ∈ Set.Icc a b, HasDerivWithinAt sol (field (sol t)) (Set.Icc a b) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∑ i : Fin d, sol t i = ∑ i : Fin d, sol a i := by
  have hP : ∀ s ∈ Set.Icc a b, HasDerivWithinAt (fun τ ↦ ∑ i : Fin d, sol τ i) 0
      (Set.Icc a b) s := fun s hs ↦ by
    simpa only [hsum (sol s)] using HasDerivWithinAt.fun_sum
      fun i (_ : i ∈ Finset.univ) ↦ (hasDerivWithinAt_pi.mp (hsol s hs)) i
  have hbd := norm_image_sub_le_of_norm_deriv_le_segment' (C := (0 : ℝ)) hP
    (fun _ _ ↦ by simp) t ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbd

/-! ### 1. SVIR ODE, Conservation, Picard-Lindelöf Well-Posedness, and Sensitivity -/

section SvirModel

/-- Diagram-consistent SVIR ODE vector field (`fig:SIRdiags`(c), repairing `sec2.tex:41`):
compartments `(S, V, I, R) = (y 0, y 1, y 2, y 3)` and parameters `(β, ν, α, γ) = q`. -/
noncomputable def svirField (N : ℝ) (q y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-q 0 * y 2 * y 0 / N - q 1 * y 0, q 1 * y 0 - q 2 * q 0 * y 2 * y 1 / N,
    q 0 * y 2 * y 0 / N + q 2 * q 0 * y 2 * y 1 / N - q 3 * y 2, q 3 * y 2]

/-- Definitional unfolding of `svirField`. -/
theorem svirField_def (N : ℝ) (q y : Fin 4 → ℝ) : svirField N q y =
    ![-q 0 * y 2 * y 0 / N - q 1 * y 0, q 1 * y 0 - q 2 * q 0 * y 2 * y 1 / N,
      q 0 * y 2 * y 0 / N + q 2 * q 0 * y 2 * y 1 / N - q 3 * y 2, q 3 * y 2] := by rfl

@[simp, grind =] theorem svirField_apply (N : ℝ) (q y : Fin 4 → ℝ) (i : Fin 4) :
    svirField N q y i =
      ![-q 0 * y 2 * y 0 / N - q 1 * y 0, q 1 * y 0 - q 2 * q 0 * y 2 * y 1 / N,
        q 0 * y 2 * y 0 / N + q 2 * q 0 * y 2 * y 1 / N - q 3 * y 2, q 3 * y 2] i := by rfl

/-- Literally printed SVIR equations (`sec2.tex:41-44`) omitting `-ν S` in `dS/dt`
(retained solely for `erratum_sec2_svir_conservation_witness`). -/
noncomputable def svirPaperField (N : ℝ) (q y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-q 0 * y 2 * y 0 / N, q 1 * y 0 - q 2 * q 0 * y 2 * y 1 / N,
    q 0 * y 2 * y 0 / N + q 2 * q 0 * y 2 * y 1 / N - q 3 * y 2, q 3 * y 2]

/-- Definitional unfolding of `svirPaperField`. -/
theorem svirPaperField_def (N : ℝ) (q y : Fin 4 → ℝ) : svirPaperField N q y =
    ![-q 0 * y 2 * y 0 / N, q 1 * y 0 - q 2 * q 0 * y 2 * y 1 / N,
      q 0 * y 2 * y 0 / N + q 2 * q 0 * y 2 * y 1 / N - q 3 * y 2, q 3 * y 2] := by rfl

/-- Exact flux balance of the diagram-consistent SVIR vector field:
`∑ i, svirField N q y i = 0`. -/
theorem svirField_sum_eq_zero (N : ℝ) (q y : Fin 4 → ℝ) :
    ∑ i : Fin 4, svirField N q y i = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, svirField_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

/-- Global total-population conservation along any differentiable SVIR trajectory. -/
theorem svir_total_population_const {N : ℝ} {q : Fin 4 → ℝ} {sol : ℝ → Fin 4 → ℝ}
    (hsol : ∀ t, HasDerivAt sol (svirField N q (sol t)) t) (t : ℝ) :
    ∑ i : Fin 4, sol t i = ∑ i : Fin 4, sol 0 i :=
  total_const_of_field_sum_zero (svirField N q) (svirField_sum_eq_zero N q) hsol t

/-- Interval total-population conservation along any SVIR trajectory on `Icc a b`. -/
theorem svir_total_population_const_Icc {N : ℝ} {q : Fin 4 → ℝ} {a b : ℝ} {sol : ℝ → Fin 4 → ℝ}
    (hsol : ∀ t ∈ Set.Icc a b, HasDerivWithinAt sol (svirField N q (sol t)) (Set.Icc a b) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : ∑ i : Fin 4, sol t i = ∑ i : Fin 4, sol a i :=
  total_const_Icc_of_field_sum_zero (svirField N q) (svirField_sum_eq_zero N q) hsol ht

private theorem coord_diff_le {d : ℕ} (x y : Fin d → ℝ) (i : Fin d) : |x i - y i| ≤ ‖x - y‖ := by
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) i

private theorem prod_sub_abs_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {x y : Fin d → ℝ}
    (hx : ∀ i, |x i| ≤ R) (hy : ∀ i, |y i| ≤ R) (i j : Fin d) :
    |x i * x j - y i * y j| ≤ 2 * R * ‖x - y‖ := by
  have hi := coord_diff_le x y i
  have hj := coord_diff_le x y j
  calc |x i * x j - y i * y j|
      = |(x i - y i) * x j + y i * (x j - y j)| := by ring_nf
    _ ≤ |x i - y i| * |x j| + |y i| * |x j - y j| := by
        simpa only [abs_mul] using abs_add_le ((x i - y i) * x j) (y i * (x j - y j))
    _ ≤ ‖x - y‖ * R + R * ‖x - y‖ :=
        add_le_add (mul_le_mul hi (hx j) (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul (hy i) hj (abs_nonneg _) (by positivity))
    _ = 2 * R * ‖x - y‖ := by ring

private theorem coord_le_of_closedBall {d : ℕ} {x y₀ : Fin d → ℝ} {a : ℝ≥0}
    (hx : x ∈ Metric.closedBall y₀ a) (i : Fin d) : |x i| ≤ ‖y₀‖ + a := by
  have hxnorm : ‖x - y₀‖ ≤ a := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hle : ‖x‖ ≤ ‖y₀‖ + a :=
    (norm_add_le (x - y₀) y₀).trans' (by rw [sub_add_cancel]) |>.trans (by linarith)
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm x i).trans hle

private noncomputable def svirLipConst (N : ℝ) (q y₀ : Fin 4 → ℝ) (a : ℝ≥0) : ℝ≥0 :=
  ⟨(|q 0| / |N| + |q 2| * |q 0| / |N|) * (2 * (‖y₀‖ + a)) + |q 1| + |q 3|, by positivity⟩

private theorem svir_coord_bound {R : ℝ} (hR : 0 ≤ R) {x : Fin 4 → ℝ}
    (hxR : ∀ i, |x i| ≤ R) (N : ℝ) (q : Fin 4 → ℝ) :
    ‖svirField N q x‖ ≤ (|q 0| / |N| + |q 2| * |q 0| / |N|) * R ^ 2 +
      (|q 1| + |q 3|) * R + 1 := by
  set M := (|q 0| / |N| + |q 2| * |q 0| / |N|) * R ^ 2 + (|q 1| + |q 3|) * R + 1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  simp only [Real.norm_eq_abs]
  have hr2 : ∀ a b : Fin 4, |x a| * |x b| ≤ R ^ 2 := fun a b ↦
    sq R ▸ mul_le_mul (hxR a) (hxR b) (abs_nonneg _) hR
  set t01 : ℝ := q 0 * x 2 * x 0 / N
  set t02 : ℝ := q 2 * q 0 * x 2 * x 1 / N
  set tq1 : ℝ := q 1 * x 0
  set tq3 : ℝ := q 3 * x 2
  have ht01 : |t01| ≤ |q 0| / |N| * R ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, mul_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hr2 2 0) (by positivity)
  have ht02 : |t02| ≤ |q 2| * |q 0| / |N| * R ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, mul_assoc (|q 2| * |q 0|), mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hr2 2 1) (by positivity)
  have hq1 : |tq1| ≤ |q 1| * R := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxR 0) (abs_nonneg _)
  have hq3 : |tq3| ≤ |q 3| * R := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxR 2) (abs_nonneg _)
  have hsum_le : |t01| + |t02| + |tq1| + |tq3| ≤ M :=
    (add_le_add (add_le_add (add_le_add ht01 ht02) hq1) hq3).trans
      (by dsimp [M]; nlinarith [sq_nonneg R])
  fin_cases i <;> dsimp
  · rw [show svirField N q x 0 = -t01 - tq1 by simp [t01, tq1]; ring]
    linarith [abs_sub (-t01) tq1, abs_neg t01, abs_nonneg t02, abs_nonneg tq3]
  · rw [show svirField N q x 1 = tq1 - t02 by simp [tq1, t02]]
    linarith [abs_sub tq1 t02, abs_nonneg t01, abs_nonneg tq3]
  · rw [show svirField N q x 2 = t01 + t02 - tq3 by simp [t01, t02, tq3]]
    linarith [abs_sub (t01 + t02) tq3, abs_add_le t01 t02, abs_nonneg tq1]
  · rw [show svirField N q x 3 = tq3 by simp [tq3]]
    linarith [abs_nonneg t01, abs_nonneg t02, abs_nonneg tq1]

private theorem svirField_lipschitzOnWith (N : ℝ) (q y₀ : Fin 4 → ℝ) (a : ℝ≥0) :
    LipschitzOnWith (svirLipConst N q y₀ a) (svirField N q) (Metric.closedBall y₀ a) := by
  set R : ℝ := ‖y₀‖ + a
  have hR : 0 ≤ R := by positivity
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))).mpr
    fun i ↦ ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  set M := ((|q 0| / |N| + |q 2| * |q 0| / |N|) * (2 * R) + |q 1| + |q 3|) * ‖x - y‖
  change _ ≤ M
  have hxR := coord_le_of_closedBall hx
  have hyR := coord_le_of_closedBall hy
  set d20 : ℝ := q 0 / N * (x 2 * x 0 - y 2 * y 0)
  set d21 : ℝ := q 2 * q 0 / N * (x 2 * x 1 - y 2 * y 1)
  set dq1 : ℝ := q 1 * (x 0 - y 0)
  set dq3 : ℝ := q 3 * (x 2 - y 2)
  have h20 : |d20| ≤ |q 0| / |N| * (2 * R * ‖x - y‖) := by
    rw [abs_mul, abs_div]
    exact mul_le_mul_of_nonneg_left (prod_sub_abs_le hR hxR hyR 2 0) (by positivity)
  have h21 : |d21| ≤ |q 2| * |q 0| / |N| * (2 * R * ‖x - y‖) := by
    rw [abs_mul, abs_div, abs_mul]
    exact mul_le_mul_of_nonneg_left (prod_sub_abs_le hR hxR hyR 2 1) (by positivity)
  have hq1 : |dq1| ≤ |q 1| * ‖x - y‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (coord_diff_le x y 0) (abs_nonneg _)
  have hq3 : |dq3| ≤ |q 3| * ‖x - y‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (coord_diff_le x y 2) (abs_nonneg _)
  have hsum_le : |d20| + |d21| + |dq1| + |dq3| ≤ M :=
    (add_le_add (add_le_add (add_le_add h20 h21) hq1) hq3).trans_eq (by dsimp [M]; ring)
  fin_cases i <;> dsimp
  · rw [show svirField N q x 0 - svirField N q y 0 = -d20 - dq1 by simp [d20, dq1]; ring]
    linarith [abs_sub (-d20) dq1, abs_neg d20, abs_nonneg d21, abs_nonneg dq3]
  · rw [show svirField N q x 1 - svirField N q y 1 = dq1 - d21 by simp [dq1, d21]; ring]
    linarith [abs_sub dq1 d21, abs_nonneg d20, abs_nonneg dq3]
  · rw [show svirField N q x 2 - svirField N q y 2 = d20 + d21 - dq3 by
      simp [d20, d21, dq3]; ring]
    linarith [abs_sub (d20 + d21) dq3, abs_add_le d20 d21, abs_nonneg dq1]
  · rw [show svirField N q x 3 - svirField N q y 3 = dq3 by simp [dq3]; ring]
    linarith [abs_nonneg d20, abs_nonneg d21, abs_nonneg dq1]

/-- Explicit local Picard-Lindelöf witness for the SVIR ODE around `(0, y₀)` whenever `N ≠ 0`. -/
theorem svirField_isPicardLindelof {N : ℝ} (hN : N ≠ 0) (q y₀ : Fin 4 → ℝ) :
    ∃ (T : ℝ) (hT : 0 < T) (L K : ℝ≥0),
      IsPicardLindelof (fun _ y ↦ svirField N q y)
        (tmin := 0) (tmax := T) ⟨0, le_rfl, hT.le⟩ y₀ 1 0 L K := by
  let L_real : ℝ :=
    (|q 0| / |N| + |q 2| * |q 0| / |N|) * (‖y₀‖ + 1) ^ 2 + (|q 1| + |q 3|) * (‖y₀‖ + 1) + 1
  have hL_pos : 0 < L_real := by positivity
  let L : ℝ≥0 := ⟨L_real, hL_pos.le⟩
  have hT : 0 < 1 / L_real := by positivity
  refine ⟨1 / L_real, hT, L, svirLipConst N q y₀ 1, IsPicardLindelof.of_time_independent
    (fun x hx ↦ svir_coord_bound (by positivity) (coord_le_of_closedBall hx) N q)
    (svirField_lipschitzOnWith N q y₀ 1) ?_⟩
  simp only [sub_zero, max_eq_left hT.le, NNReal.coe_one, NNReal.coe_zero]
  rw [show (L : ℝ) = L_real from rfl, mul_one_div_cancel hL_pos.ne']

/-- Local existence of a conservative SVIR solution on `[0, T]`. -/
theorem svir_exists_local_solution {N : ℝ} (hN : N ≠ 0) (q y₀ : Fin 4 → ℝ) :
    ∃ (T : ℝ) (_ : 0 < T) (sol : ℝ → Fin 4 → ℝ),
      sol 0 = y₀ ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt sol (svirField N q (sol t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, ∑ i : Fin 4, sol t i = ∑ i : Fin 4, y₀ i) := by
  obtain ⟨T, hT, _, _, hpl⟩ := svirField_isPicardLindelof hN q y₀
  obtain ⟨sol, h0, hderiv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨T, hT, sol, h0, hderiv, fun t ht ↦ h0 ▸ svir_total_population_const_Icc hderiv ht⟩

/-- Local uniqueness of SVIR solutions on `[0, T]` staying in a closed ball around `y₀`. -/
theorem svir_local_solution_unique {N T : ℝ} {q y₀ : Fin 4 → ℝ} {a : ℝ≥0}
    {sol₁ sol₂ : ℝ → Fin 4 → ℝ}
    (h₁ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt sol₁ (svirField N q (sol₁ t)) (Set.Icc 0 T) t)
    (h₂ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt sol₂ (svirField N q (sol₂ t)) (Set.Icc 0 T) t)
    (hb₁ : ∀ t ∈ Set.Ico 0 T, sol₁ t ∈ Metric.closedBall y₀ a)
    (hb₂ : ∀ t ∈ Set.Ico 0 T, sol₂ t ∈ Metric.closedBall y₀ a)
    (hinit : sol₁ 0 = sol₂ 0) : Set.EqOn sol₁ sol₂ (Set.Icc 0 T) :=
  ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ svirField_lipschitzOnWith N q y₀ a)
    (HasDerivWithinAt.continuousOn h₁)
    (fun t ht ↦ (h₁ t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) hb₁
    (HasDerivWithinAt.continuousOn h₂)
    (fun t ht ↦ (h₂ t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) hb₂ hinit

/-- Sensitivity matrix of the SVIR model (`sec2.tex:54`) for `h(t_i; q) = I(t_i; q)`. -/
noncomputable def svirSensitivityMatrix {n : ℕ} (sol : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ)
    (t : Fin n → ℝ) (qStar : Fin 4 → ℝ) : Matrix (Fin n) (Fin 4) ℝ :=
  sensitivityMatrix (fun i q ↦ sol q (t i) 2) qStar

/-- Definitional unfolding of `svirSensitivityMatrix`. -/
theorem svirSensitivityMatrix_def {n : ℕ} (sol : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ)
    (t : Fin n → ℝ) (qStar : Fin 4 → ℝ) :
    svirSensitivityMatrix sol t qStar = sensitivityMatrix (fun i q ↦ sol q (t i) 2) qStar := by
  rfl

@[simp, grind =] theorem svirSensitivityMatrix_apply {n : ℕ}
    (sol : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ) (t : Fin n → ℝ) (qStar : Fin 4 → ℝ)
    (i : Fin n) (j : Fin 4) :
    svirSensitivityMatrix sol t qStar i j =
      fderiv ℝ (fun q ↦ sol q (t i) 2) qStar (Pi.single j 1) := by
  rw [svirSensitivityMatrix_def, sensitivityMatrix_apply]

end SvirModel

/-! ### 2. Five Nested Epidemiological Models and Nominal Rates (`supp.tex`, `fig:SIRdiags`) -/

section EpidemiologicalModels

/-- SIR ODE vector field (`fig:SIRdiags`(a)): compartments `(S, I, R)` and `(β, γ)`. -/
noncomputable def sirField (N : ℝ) (q : Fin 2 → ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-q 0 * y 1 * y 0 / N, q 0 * y 1 * y 0 / N - q 1 * y 1, q 1 * y 1]

/-- Definitional unfolding of `sirField`. -/
theorem sirField_def (N : ℝ) (q : Fin 2 → ℝ) (y : Fin 3 → ℝ) : sirField N q y =
    ![-q 0 * y 1 * y 0 / N, q 0 * y 1 * y 0 / N - q 1 * y 1, q 1 * y 1] := by rfl

@[simp, grind =] theorem sirField_apply (N : ℝ) (q : Fin 2 → ℝ) (y : Fin 3 → ℝ) (i : Fin 3) :
    sirField N q y i =
      ![-q 0 * y 1 * y 0 / N, q 0 * y 1 * y 0 / N - q 1 * y 1, q 1 * y 1] i := by rfl

/-- Exact flux balance for SIR: `∑ i, sirField N q y i = 0`. -/
theorem sirField_sum_eq_zero (N : ℝ) (q : Fin 2 → ℝ) (y : Fin 3 → ℝ) :
    ∑ i : Fin 3, sirField N q y i = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sirField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

/-- Global total-population conservation for SIR. -/
theorem sir_total_population_const {N : ℝ} {q : Fin 2 → ℝ} {sol : ℝ → Fin 3 → ℝ}
    (hsol : ∀ t, HasDerivAt sol (sirField N q (sol t)) t) (t : ℝ) :
    ∑ i : Fin 3, sol t i = ∑ i : Fin 3, sol 0 i :=
  total_const_of_field_sum_zero (sirField N q) (sirField_sum_eq_zero N q) hsol t

/-- SEIR ODE vector field (`fig:SIRdiags`(b)): compartments `(S, E, I, R)` and `(β, η, γ)`. -/
noncomputable def seirField (N : ℝ) (q : Fin 3 → ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-q 0 * y 2 * y 0 / N, q 0 * y 2 * y 0 / N - q 1 * y 1, q 1 * y 1 - q 2 * y 2, q 2 * y 2]

/-- Definitional unfolding of `seirField`. -/
theorem seirField_def (N : ℝ) (q : Fin 3 → ℝ) (y : Fin 4 → ℝ) : seirField N q y =
    ![-q 0 * y 2 * y 0 / N, q 0 * y 2 * y 0 / N - q 1 * y 1,
      q 1 * y 1 - q 2 * y 2, q 2 * y 2] := by rfl

@[simp, grind =] theorem seirField_apply (N : ℝ) (q : Fin 3 → ℝ) (y : Fin 4 → ℝ) (i : Fin 4) :
    seirField N q y i =
      ![-q 0 * y 2 * y 0 / N, q 0 * y 2 * y 0 / N - q 1 * y 1,
        q 1 * y 1 - q 2 * y 2, q 2 * y 2] i := by rfl

/-- Exact flux balance for SEIR: `∑ i, seirField N q y i = 0`. -/
theorem seirField_sum_eq_zero (N : ℝ) (q : Fin 3 → ℝ) (y : Fin 4 → ℝ) :
    ∑ i : Fin 4, seirField N q y i = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, seirField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

/-- Global total-population conservation for SEIR. -/
theorem seir_total_population_const {N : ℝ} {q : Fin 3 → ℝ} {sol : ℝ → Fin 4 → ℝ}
    (hsol : ∀ t, HasDerivAt sol (seirField N q (sol t)) t) (t : ℝ) :
    ∑ i : Fin 4, sol t i = ∑ i : Fin 4, sol 0 i :=
  total_const_of_field_sum_zero (seirField N q) (seirField_sum_eq_zero N q) hsol t

/-- SEVIR ODE vector field (`fig:SIRdiags`(d)): `(S, E, V, I, R)` and `(β, ν, α, η, γ)`. -/
noncomputable def sevirField (N : ℝ) (q y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-q 0 * y 3 * y 0 / N - q 1 * y 0,
    q 0 * y 3 * y 0 / N + q 2 * q 0 * y 3 * y 2 / N - q 3 * y 1,
    q 1 * y 0 - q 2 * q 0 * y 3 * y 2 / N, q 3 * y 1 - q 4 * y 3, q 4 * y 3]

/-- Definitional unfolding of `sevirField`. -/
theorem sevirField_def (N : ℝ) (q y : Fin 5 → ℝ) : sevirField N q y =
    ![-q 0 * y 3 * y 0 / N - q 1 * y 0,
      q 0 * y 3 * y 0 / N + q 2 * q 0 * y 3 * y 2 / N - q 3 * y 1,
      q 1 * y 0 - q 2 * q 0 * y 3 * y 2 / N, q 3 * y 1 - q 4 * y 3, q 4 * y 3] := by rfl

@[simp, grind =] theorem sevirField_apply (N : ℝ) (q y : Fin 5 → ℝ) (i : Fin 5) :
    sevirField N q y i =
      ![-q 0 * y 3 * y 0 / N - q 1 * y 0,
        q 0 * y 3 * y 0 / N + q 2 * q 0 * y 3 * y 2 / N - q 3 * y 1,
        q 1 * y 0 - q 2 * q 0 * y 3 * y 2 / N, q 3 * y 1 - q 4 * y 3, q 4 * y 3] i := by rfl

/-- Exact flux balance for SEVIR: `∑ i, sevirField N q y i = 0`. -/
theorem sevirField_sum_eq_zero (N : ℝ) (q y : Fin 5 → ℝ) :
    ∑ i : Fin 5, sevirField N q y i = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sevirField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

/-- Global total-population conservation for SEVIR. -/
theorem sevir_total_population_const {N : ℝ} {q : Fin 5 → ℝ} {sol : ℝ → Fin 5 → ℝ}
    (hsol : ∀ t, HasDerivAt sol (sevirField N q (sol t)) t) (t : ℝ) :
    ∑ i : Fin 5, sol t i = ∑ i : Fin 5, sol 0 i :=
  total_const_of_field_sum_zero (sevirField N q) (sevirField_sum_eq_zero N q) hsol t

/-- COVID-19 ODE vector field (`fig:SIRdiags`(e)) with infectiousness weights `infWeight`:
compartments `(S, V, E, A, I, H, R)` (`Fin 7 → ℝ`) and `(β, ν, α, σ, η, γ, δ, ω)`. -/
noncomputable def covidFieldWith (infWeight : Fin 7 → ℝ) (N : ℝ) (q : Fin 8 → ℝ)
    (y : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let foi := q 0 * (∑ k : Fin 7, infWeight k * y k) / N
  ![-foi * y 0 - q 1 * y 0, q 1 * y 0 - q 2 * foi * y 1,
    foi * y 0 + q 2 * foi * y 1 - q 4 * y 2, q 3 * q 4 * y 2 - q 5 * y 3,
    (1 - q 3) * q 4 * y 2 - q 5 * y 4, q 6 * q 5 * y 4 - q 7 * y 5,
    q 5 * y 3 + (1 - q 6) * q 5 * y 4 + q 7 * y 5]

/-- Definitional unfolding of `covidFieldWith`. -/
theorem covidFieldWith_def (infWeight : Fin 7 → ℝ) (N : ℝ) (q : Fin 8 → ℝ) (y : Fin 7 → ℝ) :
    covidFieldWith infWeight N q y =
      let foi := q 0 * (∑ k : Fin 7, infWeight k * y k) / N
      ![-foi * y 0 - q 1 * y 0, q 1 * y 0 - q 2 * foi * y 1,
        foi * y 0 + q 2 * foi * y 1 - q 4 * y 2, q 3 * q 4 * y 2 - q 5 * y 3,
        (1 - q 3) * q 4 * y 2 - q 5 * y 4, q 6 * q 5 * y 4 - q 7 * y 5,
        q 5 * y 3 + (1 - q 6) * q 5 * y 4 + q 7 * y 5] := by rfl

/-- Exact flux balance for `covidFieldWith` under any infectiousness weighting `infWeight`. -/
theorem covidFieldWith_sum_eq_zero (infWeight : Fin 7 → ℝ) (N : ℝ) (q : Fin 8 → ℝ)
    (y : Fin 7 → ℝ) : ∑ i : Fin 7, covidFieldWith infWeight N q y i = 0 := by
  rw [covidFieldWith_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]; ring

/-- Global total-population conservation for `covidFieldWith`. -/
theorem covidWith_total_population_const {infWeight : Fin 7 → ℝ} {N : ℝ} {q : Fin 8 → ℝ}
    {sol : ℝ → Fin 7 → ℝ}
    (hsol : ∀ t, HasDerivAt sol (covidFieldWith infWeight N q (sol t)) t) (t : ℝ) :
    ∑ i : Fin 7, sol t i = ∑ i : Fin 7, sol 0 i :=
  total_const_of_field_sum_zero (covidFieldWith infWeight N q)
    (covidFieldWith_sum_eq_zero infWeight N q) hsol t

/-- Standard COVID-19 ODE vector field (`fig:SIRdiags`(e), `supp.tex:26`) using infectious pool
`A + I + H = y 3 + y 4 + y 5`. -/
noncomputable def covidField (N : ℝ) (q : Fin 8 → ℝ) (y : Fin 7 → ℝ) : Fin 7 → ℝ :=
  covidFieldWith ![0, 0, 0, 1, 1, 1, 0] N q y

/-- Definitional unfolding of `covidField`. -/
theorem covidField_def (N : ℝ) (q : Fin 8 → ℝ) (y : Fin 7 → ℝ) :
    covidField N q y = covidFieldWith ![0, 0, 0, 1, 1, 1, 0] N q y := by rfl

/-- Expansion of `covidField` with infectious pool `A + I + H = y 3 + y 4 + y 5`. -/
theorem covidField_eq (N : ℝ) (q : Fin 8 → ℝ) (y : Fin 7 → ℝ) :
    covidField N q y =
      let foi := q 0 * (y 3 + y 4 + y 5) / N
      ![-foi * y 0 - q 1 * y 0, q 1 * y 0 - q 2 * foi * y 1,
        foi * y 0 + q 2 * foi * y 1 - q 4 * y 2, q 3 * q 4 * y 2 - q 5 * y 3,
        (1 - q 3) * q 4 * y 2 - q 5 * y 4, q 6 * q 5 * y 4 - q 7 * y 5,
        q 5 * y 3 + (1 - q 6) * q 5 * y 4 + q 7 * y 5] := by
  rw [covidField_def, covidFieldWith_def]
  have h : ∑ k : Fin 7, (![0, 0, 0, 1, 1, 1, 0] : Fin 7 → ℝ) k * y k = y 3 + y 4 + y 5 := by
    simp [Fin.sum_univ_succ]; ring
  rw [h]

/-- Exact flux balance for `covidField`: `∑ i, covidField N q y i = 0`. -/
theorem covidField_sum_eq_zero (N : ℝ) (q : Fin 8 → ℝ) (y : Fin 7 → ℝ) :
    ∑ i : Fin 7, covidField N q y i = 0 := by
  rw [covidField_def]; exact covidFieldWith_sum_eq_zero _ N q y

/-- Global total-population conservation for `covidField`. -/
theorem covid_total_population_const {N : ℝ} {q : Fin 8 → ℝ} {sol : ℝ → Fin 7 → ℝ}
    (hsol : ∀ t, HasDerivAt sol (covidField N q (sol t)) t) (t : ℝ) :
    ∑ i : Fin 7, sol t i = ∑ i : Fin 7, sol 0 i :=
  total_const_of_field_sum_zero (covidField N q) (covidField_sum_eq_zero N q) hsol t

/-- Nesting (`supp.tex:15`): setting `ν = 0` and `V = 0` reduces `svirField` to `sirField`. -/
theorem svirField_reduces_to_sirField (N β α γ S I R : ℝ) :
    let v := svirField N ![β, 0, α, γ] ![S, 0, I, R]
    ![v 0, v 2, v 3] = sirField N ![β, γ] ![S, I, R] := by ext i; fin_cases i <;> simp

/-- Nesting (`supp.tex:15`): setting `ν = 0` and `V = 0` reduces `sevirField` to `seirField`. -/
theorem sevirField_reduces_to_seirField (N β α η γ S E I R : ℝ) :
    let v := sevirField N ![β, 0, α, η, γ] ![S, E, 0, I, R]
    ![v 0, v 1, v 3, v 4] = seirField N ![β, η, γ] ![S, E, I, R] := by ext i; fin_cases i <;> simp

/-- Nesting (`supp.tex:15`): setting `A = H = 0` and `σ = δ = ω = 0` reduces `covidField`
(in `(S, V, E, A, I, H, R)` order) to `sevirField` (in `(S, E, V, I, R)` order). -/
theorem covidField_reduces_to_sevirField (N β ν α η γ S V E I R : ℝ) :
    let v := covidField N ![β, ν, α, 0, η, γ, 0, 0] ![S, V, E, 0, I, 0, R]
    ![v 0, v 2, v 1, v 4, v 6] = sevirField N ![β, ν, α, η, γ] ![S, E, V, I, R] := by
  intro v; ext i; fin_cases i <;> simp [v, covidField_eq, sevirField_apply] <;> ring

/-- Sensitivity matrix of the SIR model (`supp.tex:25`) for `h(t_i; q) = I(t_i; q)`. -/
noncomputable def sirSensitivityMatrix {n : ℕ} (sol : (Fin 2 → ℝ) → ℝ → Fin 3 → ℝ)
    (t : Fin n → ℝ) (qStar : Fin 2 → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  sensitivityMatrix (fun i q ↦ sol q (t i) 1) qStar

/-- Definitional unfolding of `sirSensitivityMatrix`. -/
theorem sirSensitivityMatrix_def {n : ℕ} (sol : (Fin 2 → ℝ) → ℝ → Fin 3 → ℝ)
    (t : Fin n → ℝ) (qStar : Fin 2 → ℝ) :
    sirSensitivityMatrix sol t qStar = sensitivityMatrix (fun i q ↦ sol q (t i) 1) qStar := by
  rfl

/-- Entrywise evaluation of `sirSensitivityMatrix`. -/
@[simp, grind =] theorem sirSensitivityMatrix_apply {n : ℕ}
    (sol : (Fin 2 → ℝ) → ℝ → Fin 3 → ℝ) (t : Fin n → ℝ) (qStar : Fin 2 → ℝ)
    (i : Fin n) (j : Fin 2) :
    sirSensitivityMatrix sol t qStar i j =
      fderiv ℝ (fun q ↦ sol q (t i) 1) qStar (Pi.single j 1) := by
  rw [sirSensitivityMatrix_def, sensitivityMatrix_apply]

/-- Sensitivity matrix of the SEIR model (`supp.tex:25`) for `h(t_i; q) = I(t_i; q)`. -/
noncomputable def seirSensitivityMatrix {n : ℕ} (sol : (Fin 3 → ℝ) → ℝ → Fin 4 → ℝ)
    (t : Fin n → ℝ) (qStar : Fin 3 → ℝ) : Matrix (Fin n) (Fin 3) ℝ :=
  sensitivityMatrix (fun i q ↦ sol q (t i) 2) qStar

/-- Definitional unfolding of `seirSensitivityMatrix`. -/
theorem seirSensitivityMatrix_def {n : ℕ} (sol : (Fin 3 → ℝ) → ℝ → Fin 4 → ℝ)
    (t : Fin n → ℝ) (qStar : Fin 3 → ℝ) :
    seirSensitivityMatrix sol t qStar = sensitivityMatrix (fun i q ↦ sol q (t i) 2) qStar := by
  rfl

/-- Entrywise evaluation of `seirSensitivityMatrix`. -/
@[simp, grind =] theorem seirSensitivityMatrix_apply {n : ℕ}
    (sol : (Fin 3 → ℝ) → ℝ → Fin 4 → ℝ) (t : Fin n → ℝ) (qStar : Fin 3 → ℝ)
    (i : Fin n) (j : Fin 3) :
    seirSensitivityMatrix sol t qStar i j =
      fderiv ℝ (fun q ↦ sol q (t i) 2) qStar (Pi.single j 1) := by
  rw [seirSensitivityMatrix_def, sensitivityMatrix_apply]

/-- Sensitivity matrix of the SEVIR model (`supp.tex:25`) for `h(t_i; q) = I(t_i; q)`. -/
noncomputable def sevirSensitivityMatrix {n : ℕ} (sol : (Fin 5 → ℝ) → ℝ → Fin 5 → ℝ)
    (t : Fin n → ℝ) (qStar : Fin 5 → ℝ) : Matrix (Fin n) (Fin 5) ℝ :=
  sensitivityMatrix (fun i q ↦ sol q (t i) 3) qStar

/-- Definitional unfolding of `sevirSensitivityMatrix`. -/
theorem sevirSensitivityMatrix_def {n : ℕ} (sol : (Fin 5 → ℝ) → ℝ → Fin 5 → ℝ)
    (t : Fin n → ℝ) (qStar : Fin 5 → ℝ) :
    sevirSensitivityMatrix sol t qStar = sensitivityMatrix (fun i q ↦ sol q (t i) 3) qStar := by
  rfl

/-- Entrywise evaluation of `sevirSensitivityMatrix`. -/
@[simp, grind =] theorem sevirSensitivityMatrix_apply {n : ℕ}
    (sol : (Fin 5 → ℝ) → ℝ → Fin 5 → ℝ) (t : Fin n → ℝ) (qStar : Fin 5 → ℝ)
    (i : Fin n) (j : Fin 5) :
    sevirSensitivityMatrix sol t qStar i j =
      fderiv ℝ (fun q ↦ sol q (t i) 3) qStar (Pi.single j 1) := by
  rw [sevirSensitivityMatrix_def, sensitivityMatrix_apply]

/-- Sensitivity matrix of the COVID-19 model (`supp.tex:26`) for
`h(t_i; q) = (A + I + H)(t_i; q)`. -/
noncomputable def covidSensitivityMatrix {n : ℕ} (sol : (Fin 8 → ℝ) → ℝ → Fin 7 → ℝ)
    (t : Fin n → ℝ) (qStar : Fin 8 → ℝ) : Matrix (Fin n) (Fin 8) ℝ :=
  sensitivityMatrix (fun i q ↦ sol q (t i) 3 + sol q (t i) 4 + sol q (t i) 5) qStar

/-- Definitional unfolding of `covidSensitivityMatrix`. -/
theorem covidSensitivityMatrix_def {n : ℕ} (sol : (Fin 8 → ℝ) → ℝ → Fin 7 → ℝ)
    (t : Fin n → ℝ) (qStar : Fin 8 → ℝ) :
    covidSensitivityMatrix sol t qStar =
      sensitivityMatrix (fun i q ↦ sol q (t i) 3 + sol q (t i) 4 + sol q (t i) 5) qStar := by
  rfl

/-- Entrywise evaluation of `covidSensitivityMatrix`. -/
@[simp, grind =] theorem covidSensitivityMatrix_apply {n : ℕ}
    (sol : (Fin 8 → ℝ) → ℝ → Fin 7 → ℝ) (t : Fin n → ℝ) (qStar : Fin 8 → ℝ)
    (i : Fin n) (j : Fin 8) :
    covidSensitivityMatrix sol t qStar i j =
      fderiv ℝ (fun q ↦ sol q (t i) 3 + sol q (t i) 4 + sol q (t i) 5) qStar (Pi.single j 1) := by
  rw [covidSensitivityMatrix_def, sensitivityMatrix_apply]

/-- Nominal SVIR parameters `(β, ν, α, γ) = (0.80, 0.004, 0.10, 0.14)` (`tab:epiTab`). -/
noncomputable def svirNominalRates : Fin 4 → ℝ := ![0.80, 0.004, 0.10, 0.14]

/-- Definitional unfolding of `svirNominalRates`. -/
theorem svirNominalRates_def : svirNominalRates = ![0.80, 0.004, 0.10, 0.14] := by rfl

/-- Nominal COVID-19 parameters `(β, ν, α, σ, η, γ, δ, ω)` (`tab:epiTab`). -/
noncomputable def covidNominalRates : Fin 8 → ℝ :=
  ![0.80, 0.004, 0.10, 0.35, 0.33, 0.14, 0.05, 0.82]

/-- Definitional unfolding of `covidNominalRates`. -/
theorem covidNominalRates_def :
    covidNominalRates = ![0.80, 0.004, 0.10, 0.35, 0.33, 0.14, 0.05, 0.82] := by rfl

/-- Non-vacuity and positivity at the Table `tab:epiTab` nominal parameter vectors. -/
theorem nominalRates_nonvacuity :
    (∀ i : Fin 4, 0 < svirNominalRates i) ∧ (∀ i : Fin 8, 0 < covidNominalRates i) ∧
    covidNominalRates 3 < 1 ∧ covidNominalRates 6 < 1 ∧
    svirField 1 svirNominalRates ![0.5, 0.2, 0.2, 0.1] 0 ≠ 0 ∧
    ∑ i : Fin 4, svirField 1 svirNominalRates ![0.5, 0.2, 0.2, 0.1] i = 0 ∧
    ∑ i : Fin 7, covidField 1 covidNominalRates ![0.4, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1] i = 0 := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [svirNominalRates_def],
    fun i ↦ by fin_cases i <;> norm_num [covidNominalRates_def],
    by norm_num [covidNominalRates_def], by norm_num [covidNominalRates_def], ?_,
    svirField_sum_eq_zero _ _ _, covidField_sum_eq_zero _ _ _⟩
  simp only [svirField_apply, svirNominalRates_def]; norm_num

/-- Flux imbalance of the literally printed `sec2.tex:41-44` equations (`svirPaperField`). -/
theorem svirPaperField_sum_eq (N : ℝ) (q y : Fin 4 → ℝ) :
    ∑ i : Fin 4, svirPaperField N q y i = q 1 * y 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, svirPaperField_def,
    Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

/-- **Discrepancy witness (`sec2.tex:41`)**: the literally printed equation `dS/dt = -β I S / N`
omits `-ν S` from Figure `fig:SIRdiags`(c), violating population conservation at
`svirNominalRates`. -/
theorem erratum_sec2_svir_conservation_witness :
    let sol : ℝ → Fin 4 → ℝ := fun t ↦ ![1, svirNominalRates 1 * t, 0, 0]
    (∀ t, HasDerivAt sol (svirPaperField 1 svirNominalRates (sol t)) t) ∧
    (∀ t, 0 ≤ t → ∀ i : Fin 4, 0 ≤ sol t i) ∧
    ∑ i : Fin 4, sol 0 i = 1 ∧ ∑ i : Fin 4, sol 1 i = 1.004 ∧
    ∑ i : Fin 4, sol 1 i ≠ ∑ i : Fin 4, sol 0 i := by
  intro sol
  have hderiv : ∀ t, HasDerivAt sol (svirPaperField 1 svirNominalRates (sol t)) t := fun t ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [sol, svirPaperField_def] using hasDerivAt_const t (1 : ℝ)
    · simpa [sol, svirPaperField_def] using (hasDerivAt_id t).const_mul (svirNominalRates 1)
    · simpa [sol, svirPaperField_def] using hasDerivAt_const t (0 : ℝ)
    · simpa [sol, svirPaperField_def] using hasDerivAt_const t (0 : ℝ)
  have hnonneg : ∀ t, 0 ≤ t → ∀ i : Fin 4, 0 ≤ sol t i := fun t ht i ↦ by
    fin_cases i <;>
      simp only [sol, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      first | (norm_num; done) | exact mul_nonneg (by norm_num [svirNominalRates_def]) ht
  have h0 : ∑ i : Fin 4, sol 0 i = 1 := by rw [Fin.sum_univ_four]; norm_num [sol]
  have h1 : ∑ i : Fin 4, sol 1 i = 1.004 := by
    rw [Fin.sum_univ_four]; norm_num [sol, svirNominalRates_def]
  exact ⟨hderiv, hnonneg, h0, h1, by linarith⟩

end EpidemiologicalModels

/-! ### 3. Dynamical System Sensitivity Realization (`supp3.tex`, eq. `e_dyn`) -/

section DynamicalSystemRealization

/-- Fundamental state transition matrix `exp(t Λ) Vᵀ` (`supp3.tex:34`). -/
noncomputable def dynStateMatrix {p : ℕ} (Λ V : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    Matrix (Fin p) (Fin p) ℝ := NormedSpace.exp (t • Λ) * Vᵀ

/-- Definitional unfolding of `dynStateMatrix`. -/
theorem dynStateMatrix_def {p : ℕ} (Λ V : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    dynStateMatrix Λ V t = NormedSpace.exp (t • Λ) * Vᵀ := by rfl

/-- State trajectory `x(t) = exp(t Λ) Vᵀ q` of the initial value problem `e_dyn`. -/
noncomputable def dynState {p : ℕ} (Λ V : Matrix (Fin p) (Fin p) ℝ) (t : ℝ)
    (q : Fin p → ℝ) : Fin p → ℝ := NormedSpace.exp (t • Λ) *ᵥ (Vᵀ *ᵥ q)

/-- Definitional unfolding of `dynState`. -/
theorem dynState_def {p : ℕ} (Λ V : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (q : Fin p → ℝ) :
    dynState Λ V t q = NormedSpace.exp (t • Λ) *ᵥ (Vᵀ *ᵥ q) := by rfl

/-- Compatibility `dynStateMatrix Λ V t *ᵥ q = dynState Λ V t q`. -/
theorem dynStateMatrix_mulVec {p : ℕ} (Λ V : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (q : Fin p → ℝ) :
    dynStateMatrix Λ V t *ᵥ q = dynState Λ V t q := by
  rw [dynStateMatrix_def, dynState_def, Matrix.mulVec_mulVec]

/-- Observation trajectory `y(t) = U x(t)` of the dynamical system `e_dyn`. -/
noncomputable def dynObs {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ)
    (Λ V : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (q : Fin p → ℝ) : Fin n → ℝ :=
  U *ᵥ dynState Λ V t q

/-- Definitional unfolding of `dynObs`. -/
theorem dynObs_def {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) (Λ V : Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (q : Fin p → ℝ) : dynObs U Λ V t q = U *ᵥ dynState Λ V t q := by rfl

/-- Initial condition `x(0) = Vᵀ q` (`supp3.tex:30`, eq. `e_dyn`). -/
theorem dynState_zero {p : ℕ} (Λ V : Matrix (Fin p) (Fin p) ℝ) (q : Fin p → ℝ) :
    dynState Λ V 0 q = Vᵀ *ᵥ q := by
  rw [dynState_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

private theorem exp_smul_diagonal {p : ℕ} (d : Fin p → ℝ) (t : ℝ) :
    NormedSpace.exp (t • Matrix.diagonal d) = Matrix.diagonal (fun j ↦ Real.exp (t * d j)) := by
  have hsmul : t • Matrix.diagonal d = Matrix.diagonal (fun j ↦ t * d j) := by
    ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> simp
  rw [hsmul, Matrix.exp_diagonal, Pi.exp_def]
  congr 1; funext j; exact (Real.exp_eq_exp_ℝ).symm ▸ rfl

/-- Differential equation `dx/dt = Λ x` for diagonal `Λ` (`supp3.tex:29`, eq. `e_dyn`). -/
theorem dynState_hasDerivAt {p : ℕ} (d : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (q : Fin p → ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ dynState (Matrix.diagonal d) V τ q)
      (Matrix.diagonal d *ᵥ dynState (Matrix.diagonal d) V t q) t := by
  rw [hasDerivAt_pi]; intro j
  have hfun : (fun τ ↦ dynState (Matrix.diagonal d) V τ q j) =
      fun τ ↦ Real.exp (τ * d j) * (Vᵀ *ᵥ q) j := by
    funext τ; rw [dynState_def, exp_smul_diagonal, Matrix.mulVec_diagonal]
  rw [hfun, dynState_def, exp_smul_diagonal, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  have hexp : HasDerivAt (fun τ ↦ Real.exp (τ * d j)) (Real.exp (t * d j) * d j) t := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (d j)).exp
  convert hexp.mul_const ((Vᵀ *ᵥ q) j) using 1; ring

/-- Uniqueness of solutions to the diagonal initial value problem `dx/dt = Λ x`, `x(0) = Vᵀ q`
(`supp3.tex:29-30`, eq. `e_dyn`). -/
theorem dynState_unique {p : ℕ} (d : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (q : Fin p → ℝ)
    {x : ℝ → Fin p → ℝ} (hx0 : x 0 = Vᵀ *ᵥ q)
    (hderiv : ∀ t, HasDerivAt x (Matrix.diagonal d *ᵥ x t) t) (t : ℝ) :
    x t = dynState (Matrix.diagonal d) V t q := by
  ext j
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s * d j) * x s j
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-τ * d j)) (Real.exp (-s * d j) * -d j) s := by
      simpa only [id_eq, Pi.neg_apply, one_mul, neg_mul] using
        ((hasDerivAt_id s).mul_const (d j)).neg.exp
    have hx : HasDerivAt (fun τ ↦ x τ j) (d j * x s j) s := by
      simpa only [Matrix.mulVec_diagonal] using (hasDerivAt_pi.mp (hderiv s)) j
    convert hexp.mul hx using 1; ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hg0 : g 0 = (Vᵀ *ᵥ q) j := by simp [g, hx0]
  rw [dynState_def, exp_smul_diagonal, Matrix.mulVec_diagonal, ← hg0, ← hconst]
  dsimp only [g]
  rw [← mul_assoc, ← Real.exp_add, show t * d j + -t * d j = 0 by ring, Real.exp_zero, one_mul]

/-- Coordinatewise modal expansion `y_i(t) = ∑ j, u_{ij} e^{t λ_j} (v_jᵀ q)` (`supp3.tex:38`). -/
theorem dynObs_apply_eq_sum {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) (d : Fin p → ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (q : Fin p → ℝ) (i : Fin n) :
    dynObs U (Matrix.diagonal d) V t q i =
      ∑ j : Fin p, U i j * (Real.exp (t * d j) * dotProduct (fun l ↦ V l j) q) := by
  rw [dynObs_def, dynState_def, exp_smul_diagonal, Matrix.mulVec, dotProduct]
  simp_rw [Matrix.mulVec_diagonal]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Vector modal expansion `y(t) = ∑ j, (e^{t λ_j} v_jᵀ q) • u_j` (`supp3.tex:37-38`). -/
theorem dynObs_eq_sum {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) (d : Fin p → ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (q : Fin p → ℝ) :
    dynObs U (Matrix.diagonal d) V t q =
      ∑ j : Fin p, (Real.exp (t * d j) * dotProduct (fun l ↦ V l j) q) • (fun i ↦ U i j) := by
  ext i; rw [dynObs_apply_eq_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem sensitivityMatrix_mulVec {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (qStar : Fin p → ℝ) : sensitivityMatrix (fun i q ↦ (M *ᵥ q) i) qStar = M := by
  ext i j; rw [sensitivityMatrix_apply]
  let L : (Fin p → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin p, M i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) k
  have hL : (fun q : Fin p → ℝ ↦ (M *ᵥ q) i) = L := by
    funext q; simp [L, Matrix.mulVec, dotProduct]
  rw [hL, L.fderiv]; simp [L, Pi.single_apply]

/-- Sensitivity realization (`supp3.tex:46-49`): for `p ≤ n`, full-column-rank `S`, ordered thin
SVD `D`, and `τ > 0`, `Λ = diag((1/τ) ln σ_j)` makes `dynObs U Λ V` have sensitivity `S`. -/
theorem sensitivityMatrix_dynObs_eq {n p : ℕ} (hpn : p ≤ n)
    {S : Matrix (Fin n) (Fin p) ℝ} (hrank : S.rank = p)
    {D : Matrix.CompactSVD n p (min n p)} (hD : D.IsOrderedThinSVD S)
    {τ : ℝ} (hτ : 0 < τ) (qStar : Fin p → ℝ) :
    let U : Matrix (Fin n) (Fin p) ℝ := D.U.submatrix id (Fin.cast (min_eq_right hpn).symm)
    let V : Matrix (Fin p) (Fin p) ℝ := D.V.submatrix id (Fin.cast (min_eq_right hpn).symm)
    let d : Fin p → ℝ := fun j ↦ (1 / τ) * Real.log (D.s ⟨j.1, by omega⟩)
    sensitivityMatrix (fun i q ↦ dynObs U (Matrix.diagonal d) V τ q i) qStar = S := by
  intro U V d
  have hpos : ∀ j : Fin p, 0 < D.s ⟨j.1, by omega⟩ := fun j ↦
    (hD.singularValues_pos_iff_lt_rank ⟨j.1, by omega⟩).mpr (by rw [hrank]; exact j.2)
  have hM : U * NormedSpace.exp (τ • Matrix.diagonal d) * Vᵀ = S := by
    rw [exp_smul_diagonal]; ext i l
    rw [hD.1.2.2.2, Matrix.CompactSVD.eval_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    refine (Fintype.sum_equiv (Fin.castOrderIso (min_eq_right hpn)).toEquiv _ _ fun j ↦ ?_).symm
    let j' : Fin p := Fin.cast (min_eq_right hpn) j
    have hj' : (⟨j'.1, by omega⟩ : Fin (min n p)) = j := Fin.ext rfl
    have hexp : Real.exp (τ * d j') = D.s j := by
      dsimp only [d]; rw [← mul_assoc, mul_one_div_cancel hτ.ne', one_mul, hj',
        Real.exp_log (hj' ▸ hpos j')]
    simp only [U, V, Matrix.submatrix_apply, id_eq, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
    change D.U i j * D.s j * D.V l j = D.U i (Fin.cast (min_eq_right hpn).symm j') *
      Real.exp (τ * d j') * D.V l (Fin.cast (min_eq_right hpn).symm j')
    rw [show Fin.cast (min_eq_right hpn).symm j' = j from Fin.ext rfl, hexp]
  rw [show (fun (i : Fin n) (q : Fin p → ℝ) ↦ dynObs U (Matrix.diagonal d) V τ q i) =
      fun i q ↦ (S *ᵥ q) i from by
    funext i q; rw [dynObs_def, dynState_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]]
  exact sensitivityMatrix_mulVec S qStar

/-- Unconditional existence of a dynamical system (`supp3.tex`, eq. `e_dyn`) realizing any
full-column-rank `n × p` (`p ≤ n`) sensitivity matrix `S` at measurement time `τ > 0`. -/
theorem exists_dynSystem_realizing {n p : ℕ} (hpn : p ≤ n)
    {S : Matrix (Fin n) (Fin p) ℝ} (hrank : S.rank = p) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (U : Matrix (Fin n) (Fin p) ℝ) (d : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ),
      U.IsOrthonormalCols ∧ V ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
      (∀ q : Fin p → ℝ, dynState (Matrix.diagonal d) V 0 q = Vᵀ *ᵥ q) ∧
      (∀ (q : Fin p → ℝ) (t : ℝ), HasDerivAt (fun s ↦ dynState (Matrix.diagonal d) V s q)
        (Matrix.diagonal d *ᵥ dynState (Matrix.diagonal d) V t q) t) ∧
      (∀ qStar : Fin p → ℝ,
        sensitivityMatrix (fun i q ↦ dynObs U (Matrix.diagonal d) V τ q i) qStar = S) := by
  obtain ⟨D, hD⟩ := Matrix.exists_orderedThinSVD S
  refine ⟨_, fun j ↦ (1 / τ) * Real.log (D.s ⟨j.1, by omega⟩), _, ?_, ?_,
    fun q ↦ dynState_zero _ _ q, fun q t ↦ dynState_hasDerivAt _ _ q t,
    fun qStar ↦ sensitivityMatrix_dynObs_eq hpn hrank hD hτ qStar⟩
  · rw [Matrix.isOrthonormalCols_iff]; ext a b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct,
      (Fin.cast_injective _).eq_iff] using hD.1.dotProduct_col_U
        (Fin.cast (min_eq_right hpn).symm a) (Fin.cast (min_eq_right hpn).symm b)
  · rw [Matrix.mem_orthogonalGroup_iff']; ext a b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct,
      (Fin.cast_injective _).eq_iff] using hD.1.dotProduct_col_V
        (Fin.cast (min_eq_right hpn).symm a) (Fin.cast (min_eq_right hpn).symm b)

end DynamicalSystemRealization

end Papers.arxiv_2205_04203
