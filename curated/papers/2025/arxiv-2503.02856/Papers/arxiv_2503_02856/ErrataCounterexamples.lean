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

public import Papers.arxiv_2503_02856.Basic
public import Papers.arxiv_2503_02856.Convergence
public import Papers.arxiv_2503_02856.ClassicalEquations
public import Papers.arxiv_2503_02856.ChemicalModels

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2503.02856v1`

This module constructs concrete, compiling counterexamples on genuine Euclidean and matrix
carriers verifying each mathematical discrepancy documented in `README.md#formalization-notes`
for `PICARD_N.tex` (`arXiv:2503.02856v1`).

## Main declarations

- `Papers.arxiv_2503_02856.vec1`: One-dimensional Euclidean basis vector helper.
- `Papers.arxiv_2503_02856.errata_exp_sign_counterexample`: Disproof of the printed integrand
  $e^{(s-x)A}$ in Equations (9) and (11) (`PICARD_N.tex`, lines 115–117, 127–129) against
  Equation (5).
- `Papers.arxiv_2503_02856.errata_lipschitz_exponent_counterexample`: Disproof of the printed
  bound $H M^2 K^2 (x-a)^2 / 2$ in Equations (13)–(14) (`PICARD_N.tex`, lines 139–148) and the
  printed derivative bound in Equation (17) (`PICARD_N.tex`, lines 169–171) when $0 < K < 1$.
- `Papers.arxiv_2503_02856.errata_mathieu_recurrence_counterexample`: Disproof of the printed
  prefactor $r$ and integrand $z_{k-1}(t)$ in Equations (26)–(27) (`PICARD_N.tex`, lines 239–241).
- `Papers.arxiv_2503_02856.errata_mathieu_eigen_sign_counterexample`: Disproof of the printed
  sign $-2q\cos(2x)y_{k-1}(x)$ and constant seed $(0, 1)$ in Equation (32) (`PICARD_N.tex`,
  lines 322–325).
- `Papers.arxiv_2503_02856.errata_bratu_quad_factor_counterexample`: Disproof of the omitted
  factor $1/2$ in Equation (45) (`PICARD_N.tex`, lines 482–484).
- `Papers.arxiv_2503_02856.errata_glycolysis_interval_counterexample`: Disproof of the printed
  instability window $b_+ < b < b_+$ in Section 4.1 (`PICARD_N.tex`, line 553).
- `Papers.arxiv_2503_02856.errata_brusselator_equilibrium_det_counterexample`: Disproof of the
  printed equilibrium $(1, b - a - 1)$ and Jacobian determinant $1$ in Section 4.2 (`PICARD_N.tex`,
  line 683).

## Source correspondence

- `README.md#formalization-notes` and `PICARD_N.tex`.

## Formalization Notes

- Each theorem in this file exhibits a concrete instance satisfying all standing assumptions of
  `arXiv:2503.02856v1` for which the literal printed formula fails.
-/

public section

namespace Papers.arxiv_2503_02856

open MeasureTheory intervalIntegral

/-- One-dimensional vector in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def vec1 (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![c]

/-- Unfolding lemma for `vec1`. -/
theorem vec1_def (c : ℝ) : vec1 c = WithLp.toLp 2 ![c] := by
  rfl

@[simp]
theorem vec1_zero_idx (c : ℝ) : vec1 c 0 = c := by
  rfl

private theorem vec1_eq_smul (c : ℝ) : vec1 c = c • vec1 1 := by
  ext i
  fin_cases i
  simp [vec1]

private theorem norm_vec1 (c : ℝ) : ‖vec1 c‖ = |c| := by
  rw [EuclideanSpace.norm_eq]
  simp [vec1, Real.sqrt_sq_eq_abs]

private theorem matCLM_one_finOne :
    matCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  ext v i
  fin_cases i
  simp [matCLM_apply, Matrix.toEuclideanLin]

private theorem matExp_one_finOne_vec1 (t c : ℝ) :
    matExp (1 : Matrix (Fin 1) (Fin 1) ℝ) t (vec1 c) = vec1 (Real.exp t * c) := by
  let w : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ (Real.exp s * c) • vec1 1
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (matCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) (w s)) s := by
    intro s
    rw [matCLM_one_finOne, ContinuousLinearMap.id_apply]
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp u * c) (Real.exp s * c) s :=
      (Real.hasDerivAt_exp s).mul_const c
    exact h1.smul_const (vec1 1)
  have heq := eq_matExp_of_hasDerivAt (1 : Matrix (Fin 1) (Fin 1) ℝ) hw_deriv t
  have hw0 : w 0 = vec1 c := by
    dsimp [w]
    rw [Real.exp_zero, one_mul, ← vec1_eq_smul]
  rw [hw0] at heq
  calc
    matExp (1 : Matrix (Fin 1) (Fin 1) ℝ) t (vec1 c) = w t := heq.symm
    _ = vec1 (Real.exp t * c) := (vec1_eq_smul (Real.exp t * c)).symm

/-- Counterexample for Equations (9) and (11) (`PICARD_N.tex`, lines 115–117, 127–129): for
$N = 1$, $A = I_1$, $[a, b] = [0, 1]$, $x = 1$, and $\mathbf{G}(s, \mathbf{y}_0(s)) = \mathbf{e}_0$,
the true Duhamel integrand norm $\int_0^1 \|e^{(1-s)A}\mathbf{e}_0\|\,ds = e - 1$ differs from the
printed $\int_0^1 \|e^{(s-1)A}\mathbf{e}_0\|\,ds = 1 - e^{-1}$. -/
theorem errata_exp_sign_counterexample :
    (∫ s in (0 : ℝ)..1, ‖matExp (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 - s) (vec1 1)‖) ≠
      ∫ s in (0 : ℝ)..1, ‖matExp (1 : Matrix (Fin 1) (Fin 1) ℝ) (s - 1) (vec1 1)‖ := by
  have h_true : (∫ s in (0 : ℝ)..1, ‖matExp (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 - s) (vec1 1)‖) =
      Real.exp 1 - 1 := by
    have h_fn : (fun s : ℝ ↦ ‖matExp (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 - s) (vec1 1)‖) =
        fun s : ℝ ↦ Real.exp (1 - s) := by
      funext s
      rw [matExp_one_finOne_vec1, mul_one, norm_vec1, abs_of_pos (Real.exp_pos _)]
    rw [h_fn, intervalIntegral.integral_comp_sub_left Real.exp 1]
    simp
  have h_printed :
      (∫ s in (0 : ℝ)..1, ‖matExp (1 : Matrix (Fin 1) (Fin 1) ℝ) (s - 1) (vec1 1)‖) =
        1 - Real.exp (-1) := by
    have h_fn : (fun s : ℝ ↦ ‖matExp (1 : Matrix (Fin 1) (Fin 1) ℝ) (s - 1) (vec1 1)‖) =
        fun s : ℝ ↦ Real.exp (s - 1) := by
      funext s
      rw [matExp_one_finOne_vec1, mul_one, norm_vec1, abs_of_pos (Real.exp_pos _)]
    rw [h_fn, intervalIntegral.integral_comp_sub_right Real.exp 1]
    simp
  rw [h_true, h_printed]
  have h1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h2 : (1 : ℝ) + 1 < Real.exp 1 := Real.add_one_lt_exp (by norm_num)
  linarith

private theorem matCLM_zero_finOne :
    matCLM (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
  ext v i
  fin_cases i
  simp [matCLM_apply, Matrix.toEuclideanLin]

private theorem matExp_zero_mat_apply {N : ℕ} (t : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    matExp (0 : Matrix (Fin N) (Fin N) ℝ) t v = v := by
  rw [matExp_def, matCLM_def]
  have h0 : (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (0 : Matrix (Fin N) (Fin N) ℝ)) = 0 := by
    ext w i
    simp [Matrix.toEuclideanCLM]
  rw [h0, smul_zero, NormedSpace.exp_zero]
  rfl

private theorem integral_vec1 {φ : ℝ → ℝ} (hφ : Continuous φ) (a x : ℝ) :
    (∫ s in a..x, vec1 (φ s)) = vec1 (∫ s in a..x, φ s) := by
  have hcont : Continuous (fun s ↦ vec1 (φ s)) := by
    have hEq : (fun s ↦ vec1 (φ s)) = fun s ↦ φ s • vec1 1 :=
      funext fun s ↦ vec1_eq_smul (φ s)
    rw [hEq]
    exact hφ.smul continuous_const
  ext i
  fin_cases i
  have hcomm :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).intervalIntegral_comp_comm
      (μ := volume) (hcont.intervalIntegrable a x)).symm
  simpa [vec1] using hcomm

/-- Counterexample for Equations (13), (14), and (17) (`PICARD_N.tex`, lines 139–148, 169–171):
with $N = 1$, $A = 0$, $[a, b] = [0, 1]$, $\mathbf{y}_0 \equiv 0$, and
$\mathbf{G}(s, \mathbf{v}) = \frac{1}{2}\mathbf{v} + \mathbf{e}_0$ (satisfying all standing
hypotheses with $H = 1 > 0$, $K = 1/2 > 0$, and $M = 1$), at $x = 1$ we have
$\|\mathbf{y}_2(1) - \mathbf{y}_1(1)\| = 1/4 > 1/8 = H M^2 K^2 (1 - 0)^2 / 2!$ and
$\|\mathbf{y}'_2(1) - \mathbf{y}'_1(1)\| = 1/2 > 1/4 = H M^1 K^2 (1 - 0)^1 / 1! +
H \|A\| M^2 K^2 (1 - 0)^2 / 1!$. -/
theorem errata_lipschitz_exponent_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let G : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ v ↦ (1 / 2 : ℝ) • v + vec1 1
    let y₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let H : ℝ := 1
    let K : ℝ := 1 / 2
    let M : ℝ := M_const A 0 1
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖G s (y₀ s)‖ ≤ H) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u v : EuclideanSpace ℝ (Fin 1),
        ‖G s u - G s v‖ ≤ K * ‖u - v‖) ∧
      H * M ^ 2 * K ^ 2 * (1 - 0) ^ 2 / ((2 : ℕ).factorial : ℝ) <
        ‖extendedPicardIter A G 0 y₀ 2 1 - extendedPicardIter A G 0 y₀ 1 1‖ ∧
      H * M ^ 1 * K ^ 2 * (1 - 0) ^ 1 / ((1 : ℕ).factorial : ℝ) +
        H * ‖matCLM A‖ * M ^ 2 * K ^ 2 * (1 - 0) ^ 2 / ((1 : ℕ).factorial : ℝ) <
        ‖extendedPicardDerivIter A G 0 y₀ 1 1 - extendedPicardDerivIter A G 0 y₀ 0 1‖ := by
  intro A G y₀ H K M
  have hH_val : ∀ s : ℝ, ‖G s (y₀ s)‖ = 1 := by
    intro s
    simp only [G, y₀, smul_zero, zero_add, norm_vec1]
    norm_num
  have hLip_val : ∀ (s : ℝ) (u v : EuclideanSpace ℝ (Fin 1)),
      ‖G s u - G s v‖ = (1 / 2) * ‖u - v‖ := by
    intro s u v
    have hsub : G s u - G s v = (1 / 2 : ℝ) • (u - v) := by
      simp only [G, add_sub_add_right_eq_sub, smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hy1 : ∀ t : ℝ, extendedPicardIter A G 0 y₀ 1 t = vec1 t := by
    intro t
    rw [extendedPicardIter_succ, extendedPicardIter_zero, extendedPicardStep_def]
    have hg : ∀ s : ℝ, matExp A (t - s) (G s (y₀ s)) = vec1 1 := by
      intro s
      simp only [A, G, y₀, smul_zero, zero_add, matExp_zero_mat_apply]
    simp_rw [hg]
    rw [integral_vec1 continuous_const 0 t, intervalIntegral.integral_const]
    simp [y₀]
  have hy2 : ∀ t : ℝ, extendedPicardIter A G 0 y₀ 2 t = vec1 ((1 / 4) * t ^ 2 + t) := by
    intro t
    rw [extendedPicardIter_succ, extendedPicardStep_def]
    have hg : ∀ s : ℝ, matExp A (t - s) (G s (extendedPicardIter A G 0 y₀ 1 s)) =
        vec1 ((1 / 2) * s + 1) := by
      intro s
      rw [hy1 s]
      simp only [A, matExp_zero_mat_apply]
      ext i
      fin_cases i
      simp [G, vec1]
    simp_rw [hg]
    rw [integral_vec1 (by continuity : Continuous fun s : ℝ ↦ (1 / 2) * s + 1) 0 t]
    have hint : (∫ s in (0 : ℝ)..t, ((1 / 2) * s + 1)) = (1 / 4) * t ^ 2 + t := by
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun u : ℝ ↦ (1 / 4) * u ^ 2 + u) ((1 / 2) * s + 1) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ ↦ (1 / 4) * u ^ 2) ((1 / 4) * (2 * s)) s := by
          simpa using ((hasDerivAt_pow 2 s).const_mul (1 / 4 : ℝ))
        have h2 := h1.add (hasDerivAt_id s)
        convert h2 using 1
        · funext u
          simp
        · ring
      have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable 0 t)
      simpa using h_eq
    rw [hint]
    simp [y₀]
  have hM : M = 1 := by
    simp [M, M_const_def, A, matCLM_zero_finOne]
  have hnorm_y : ‖extendedPicardIter A G 0 y₀ 2 1 - extendedPicardIter A G 0 y₀ 1 1‖ = 1 / 4 := by
    rw [hy2 1, hy1 1]
    have hdiff : vec1 ((1 / 4) * 1 ^ 2 + 1) - vec1 1 = vec1 (1 / 4) := by
      ext i
      fin_cases i
      simp [vec1]
    rw [hdiff, norm_vec1]
    norm_num
  have hnorm_dy : ‖extendedPicardDerivIter A G 0 y₀ 1 1 -
      extendedPicardDerivIter A G 0 y₀ 0 1‖ = 1 / 2 := by
    rw [extendedPicardDerivIter_def, extendedPicardDerivIter_def, hy2 1, hy1 1,
      extendedPicardIter_zero]
    have hdiff : (matCLM A (vec1 ((1 / 4) * 1 ^ 2 + 1)) + G 1 (vec1 1)) -
        (matCLM A (vec1 1) + G 1 (y₀ 1)) = vec1 (1 / 2) := by
      ext i
      fin_cases i
      simp [A, matCLM_zero_finOne, G, y₀, vec1]
    rw [hdiff, norm_vec1]
    norm_num
  refine ⟨fun s _ ↦ (hH_val s).le, fun s _ u v ↦ (hLip_val s u v).le, ?_, ?_⟩
  · rw [hnorm_y, hM]
    dsimp [H, K]
    norm_num [Nat.factorial]
  · rw [hnorm_dy, hM]
    simp only [A, matCLM_zero_finOne, norm_zero]
    dsimp [H, K]
    norm_num [Nat.factorial]

private theorem integral_mathieu_errata_y :
    (∫ t in (0 : ℝ)..(Real.pi / 2),
      (Real.sin (t + Real.pi / 2) - Real.sin (3 * t - Real.pi / 2)) * Real.cos t) =
    Real.pi / 4 := by
  have h_id : ∀ t : ℝ,
      (Real.sin (t + Real.pi / 2) - Real.sin (3 * t - Real.pi / 2)) * Real.cos t =
        (1 / 2) * (1 + Real.cos (2 * t) + Real.cos (4 * t) + Real.cos (2 * t)) := by
    intro t
    have h1 : Real.sin (t + Real.pi / 2) = Real.cos t := Real.sin_add_pi_div_two t
    have h2 : Real.sin (3 * t - Real.pi / 2) = -Real.cos (3 * t) := by
      have hs : 3 * t - Real.pi / 2 = -(Real.pi / 2 - 3 * t) := by ring
      rw [hs, Real.sin_neg, Real.sin_pi_div_two_sub]
    have hcsq : Real.cos t ^ 2 = (1 + Real.cos (2 * t)) / 2 := by
      have h := Real.cos_two_mul t
      linarith
    have hprod : 2 * Real.cos (3 * t) * Real.cos t = Real.cos (4 * t) + Real.cos (2 * t) := by
      have h := Real.two_mul_cos_mul_cos (3 * t) t
      have h31 : 3 * t - t = 2 * t := by ring
      have h32 : 3 * t + t = 4 * t := by ring
      rw [h31, h32] at h
      linarith
    rw [h1, h2]
    linarith [sq (Real.cos t)]
  simp_rw [h_id]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun u : ℝ ↦
          (1 / 2) * (u + Real.sin (2 * u) + Real.sin (4 * u) / 4))
        ((1 / 2) * (1 + Real.cos (2 * t) + Real.cos (4 * t) + Real.cos (2 * t))) t := by
    intro t _
    have hm2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hm4 : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * u)) (Real.cos (2 * t) * 2) t :=
      (Real.hasDerivAt_sin (2 * t)).comp t hm2
    have h4 : HasDerivAt (fun u : ℝ ↦ Real.sin (4 * u) / 4) ((Real.cos (4 * t) * 4) / 4) t :=
      ((Real.hasDerivAt_sin (4 * t)).comp t hm4).div_const 4
    have hsum := ((hasDerivAt_id t).add h2).add h4
    convert hsum.const_mul (1 / 2 : ℝ) using 1
    · funext u
      simp only [Pi.add_apply, id_eq]
    · ring
  have hcont : Continuous (fun t : ℝ ↦
      (1 / 2) * (1 + Real.cos (2 * t) + Real.cos (4 * t) + Real.cos (2 * t))) := by
    continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hsin_pi : Real.sin (2 * (Real.pi / 2)) = 0 := by
    have : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [this, Real.sin_pi]
  have hsin_2pi : Real.sin (4 * (Real.pi / 2)) = 0 := by
    have : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
    rw [this, Real.sin_two_pi]
  simp [hsin_pi, hsin_2pi]
  ring

private theorem integral_mathieu_errata_z_true :
    (∫ t in (0 : ℝ)..(Real.pi / 2),
      (Real.cos (t + Real.pi / 2) + Real.cos (3 * t - Real.pi / 2)) * Real.cos t) = 0 := by
  have h_id : ∀ t : ℝ,
      (Real.cos (t + Real.pi / 2) + Real.cos (3 * t - Real.pi / 2)) * Real.cos t =
        (1 / 2) * Real.sin (4 * t) := by
    intro t
    have h1 : Real.cos (t + Real.pi / 2) = -Real.sin t := Real.cos_add_pi_div_two t
    have h2 : Real.cos (3 * t - Real.pi / 2) = Real.sin (3 * t) := by
      have hs : 3 * t - Real.pi / 2 = -(Real.pi / 2 - 3 * t) := by ring
      rw [hs, Real.cos_neg, Real.cos_pi_div_two_sub]
    have hsc : 2 * Real.sin t * Real.cos t = Real.sin (2 * t) := (Real.sin_two_mul t).symm
    have h3c : 2 * Real.sin (3 * t) * Real.cos t = Real.sin (4 * t) + Real.sin (2 * t) := by
      have h := Real.two_mul_sin_mul_cos (3 * t) t
      have h31 : 3 * t - t = 2 * t := by ring
      have h32 : 3 * t + t = 4 * t := by ring
      rw [h31, h32] at h
      linarith
    rw [h1, h2]
    linarith
  simp_rw [h_id]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun u : ℝ ↦ -(1 / 8) * Real.cos (4 * u)) ((1 / 2) * Real.sin (4 * t)) t := by
    intro t _
    have hm4 : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    have h4 : HasDerivAt (fun u : ℝ ↦ Real.cos (4 * u)) (-Real.sin (4 * t) * 4) t :=
      (Real.hasDerivAt_cos (4 * t)).comp t hm4
    convert h4.const_mul (-(1 / 8 : ℝ)) using 1
    ring
  have hcont : Continuous (fun t : ℝ ↦ (1 / 2) * Real.sin (4 * t)) := by continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hcos_2pi : Real.cos (4 * (Real.pi / 2)) = 1 := by
    have : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
    rw [this, Real.cos_two_pi]
  simp [hcos_2pi]

private theorem integral_mathieu_errata_z_printed :
    (∫ t in (0 : ℝ)..(Real.pi / 2),
      (Real.cos (t + Real.pi / 2) + Real.cos (3 * t - Real.pi / 2)) * (-Real.sin t)) =
    Real.pi / 4 := by
  have h_id : ∀ t : ℝ,
      (Real.cos (t + Real.pi / 2) + Real.cos (3 * t - Real.pi / 2)) * (-Real.sin t) =
        (1 / 2) * (1 - Real.cos (2 * t) - Real.cos (2 * t) + Real.cos (4 * t)) := by
    intro t
    have h1 : Real.cos (t + Real.pi / 2) = -Real.sin t := Real.cos_add_pi_div_two t
    have h2 : Real.cos (3 * t - Real.pi / 2) = Real.sin (3 * t) := by
      have hs : 3 * t - Real.pi / 2 = -(Real.pi / 2 - 3 * t) := by ring
      rw [hs, Real.cos_neg, Real.cos_pi_div_two_sub]
    have hssq : Real.sin t ^ 2 = (1 - Real.cos (2 * t)) / 2 := by
      have h := Real.cos_two_mul t
      have hsc := Real.sin_sq_add_cos_sq t
      linarith
    have h3s : 2 * Real.sin (3 * t) * Real.sin t = Real.cos (2 * t) - Real.cos (4 * t) := by
      have h := Real.two_mul_sin_mul_sin (3 * t) t
      have h31 : 3 * t - t = 2 * t := by ring
      have h32 : 3 * t + t = 4 * t := by ring
      rw [h31, h32] at h
      linarith
    rw [h1, h2]
    linarith [sq (Real.sin t)]
  simp_rw [h_id]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun u : ℝ ↦
          (1 / 2) * (u - Real.sin (2 * u) + Real.sin (4 * u) / 4))
        ((1 / 2) * (1 - Real.cos (2 * t) - Real.cos (2 * t) + Real.cos (4 * t))) t := by
    intro t _
    have hm2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hm4 : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * u)) (Real.cos (2 * t) * 2) t :=
      (Real.hasDerivAt_sin (2 * t)).comp t hm2
    have h4 : HasDerivAt (fun u : ℝ ↦ Real.sin (4 * u) / 4) ((Real.cos (4 * t) * 4) / 4) t :=
      ((Real.hasDerivAt_sin (4 * t)).comp t hm4).div_const 4
    have hsum := ((hasDerivAt_id t).sub h2).add h4
    convert hsum.const_mul (1 / 2 : ℝ) using 1
    · funext u
      simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    · ring
  have hcont : Continuous (fun t : ℝ ↦
      (1 / 2) * (1 - Real.cos (2 * t) - Real.cos (2 * t) + Real.cos (4 * t))) := by
    continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hsin_pi : Real.sin (2 * (Real.pi / 2)) = 0 := by
    have : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [this, Real.sin_pi]
  have hsin_2pi : Real.sin (4 * (Real.pi / 2)) = 0 := by
    have : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
    rw [this, Real.sin_two_pi]
  simp [hsin_pi, hsin_2pi]
  ring

/-- Counterexample for Equations (26)–(27) (`PICARD_N.tex`, lines 239–241): for $r = 1$,
$q = 1/20$, $k = 1$, and $x = \pi/2$, the true first Extended Picard iterate has
$y_1(\pi/2) = \pi/80$ and $z_1(\pi/2) = -1$, whereas the printed formulas (with prefactor $r = 1$
and $z_0(t)$ in Eq. (27)) evaluate to $\pi/4$ and $-1 + \pi/4$. -/
theorem errata_mathieu_recurrence_counterexample :
    let r : ℝ := 1
    let q : ℝ := 1 / 20
    let y₁ := extendedPicardIter (harmonicMat 1) (mathieuPerturbation q) 0 mathieuSeed 1
    y₁ (Real.pi / 2) 0 ≠
        Real.cos (Real.pi / 2) + r * ∫ t in (0 : ℝ)..(Real.pi / 2),
          (Real.sin (t + Real.pi / 2) - Real.sin (3 * t - Real.pi / 2)) * mathieuSeed t 0 ∧
      y₁ (Real.pi / 2) 1 ≠
        -Real.sin (Real.pi / 2) + r * ∫ t in (0 : ℝ)..(Real.pi / 2),
          (Real.cos (t + Real.pi / 2) + Real.cos (3 * t - Real.pi / 2)) * mathieuSeed t 1 := by
  intro r q y₁
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hy_true : y₁ (Real.pi / 2) 0 = Real.pi / 80 := by
    dsimp [y₁]
    rw [extendedPicardIter_mathieu_fst q 0 (Real.pi / 2), extendedPicardIter_zero]
    simp only [mathieuSeed_fst, Real.cos_pi_div_two, zero_add, integral_mathieu_errata_y]
    dsimp [q]
    ring
  have hy_printed :
      Real.cos (Real.pi / 2) + r * ∫ t in (0 : ℝ)..(Real.pi / 2),
        (Real.sin (t + Real.pi / 2) - Real.sin (3 * t - Real.pi / 2)) * mathieuSeed t 0 =
      Real.pi / 4 := by
    simp only [mathieuSeed_fst, Real.cos_pi_div_two, zero_add, integral_mathieu_errata_y]
    dsimp [r]
    ring
  have hz_true : y₁ (Real.pi / 2) 1 = -1 := by
    dsimp [y₁]
    rw [extendedPicardIter_mathieu_snd q 0 (Real.pi / 2), extendedPicardIter_zero]
    simp only [mathieuSeed_fst, Real.sin_pi_div_two, integral_mathieu_errata_z_true, mul_zero,
      add_zero]
  have hz_printed :
      -Real.sin (Real.pi / 2) + r * ∫ t in (0 : ℝ)..(Real.pi / 2),
        (Real.cos (t + Real.pi / 2) + Real.cos (3 * t - Real.pi / 2)) * mathieuSeed t 1 =
      -1 + Real.pi / 4 := by
    simp only [mathieuSeed_snd, Real.sin_pi_div_two, integral_mathieu_errata_z_printed]
    dsimp [r]
    ring
  refine ⟨?_, ?_⟩
  · rw [hy_true, hy_printed]
    intro heq
    have : Real.pi = 0 := by linarith
    exact hpi this
  · rw [hz_true, hz_printed]
    intro heq
    have : Real.pi = 0 := by linarith
    exact hpi this

/-- Counterexample for Equation (32) (`PICARD_N.tex`, lines 322–325): for $r = 1 > 0$ and
$q = 1/10 > 0$, the true second-component derivative of `mathieuEigenIter r q 1` at $x = \pi/2$
differs from the printed $-r y_1(\pi/2) - 2q\cos(\pi) y_0(\pi/2)$ (which reverses the sign of $q$),
and the constant seed $c(x) = (0, 1)$ fails $c'_0(0) = c_1(0)$. -/
theorem errata_mathieu_eigen_sign_counterexample :
    let r : ℝ := 1
    let q : ℝ := 1 / 10
    let iter := mathieuEigenIter r q
    (¬ HasDerivAt (fun t ↦ iter 1 t 1)
      (-r * iter 1 (Real.pi / 2) 0 - 2 * q * Real.cos (2 * (Real.pi / 2)) * iter 0 (Real.pi / 2) 0)
      (Real.pi / 2)) ∧
      (¬ HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (1 : ℝ) 0) := by
  intro r q iter
  refine ⟨?_, ?_⟩
  · intro hfalse
    have htrue_vec := hasDerivAt_mathieuEigenIter (by norm_num : (0 : ℝ) < r) q 0 (Real.pi / 2)
    have htrue : HasDerivAt (fun t ↦ iter 1 t 1)
        ((vec2 (iter 1 (Real.pi / 2) 1)
          (-r * iter 1 (Real.pi / 2) 0 +
            2 * q * Real.cos (2 * (Real.pi / 2)) * iter 0 (Real.pi / 2) 0)) 1)
        (Real.pi / 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivAt _ htrue_vec
    have heq := htrue.unique hfalse
    have hy0 : iter 0 (Real.pi / 2) 0 = 1 := by
      simp [iter, mathieuEigenIter_def, mathieuEigenSeed_def, r]
    have hcos : Real.cos (2 * (Real.pi / 2)) = -1 := by
      have : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [this, Real.cos_pi]
    simp only [vec2_snd, hy0, hcos] at heq
    dsimp [q] at heq
    norm_num at heq
  · intro hfalse
    have htrue : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (0 : ℝ) 0 := hasDerivAt_const 0 (0 : ℝ)
    have heq := htrue.unique hfalse
    norm_num at heq

/-- Counterexample for Equation (45) (`PICARD_N.tex`, lines 482–484): for $u = 1$, $k = 0$, and
$x = \pi/2$, the true derivative $z'_1(\pi/2) = -1 - y_1(\pi/2) - \frac{1}{2} y_0(\pi/2)^2$ differs
from the printed $-1 - y_1(\pi/2) - y_0(\pi/2)^2$ because $y_0(\pi/2) = 1 \ne 0$. -/
theorem errata_bratu_quad_factor_counterexample :
    let iter := extendedPicardIter (harmonicMat 1) bratuQuadPerturbation 0 (bratuHomSeed 1)
    ¬ HasDerivAt (fun t ↦ iter 1 t 1)
      (-1 - iter 1 (Real.pi / 2) 0 - (iter 0 (Real.pi / 2) 0) ^ 2) (Real.pi / 2) := by
  intro iter hfalse
  have htrue_vec := hasDerivAt_bratuQuadIter 1 0 (Real.pi / 2)
  have htrue : HasDerivAt (fun t ↦ iter 1 t 1)
      ((vec2 (iter 1 (Real.pi / 2) 1)
        (-1 - iter 1 (Real.pi / 2) 0 - (1 / 2) * (iter 0 (Real.pi / 2) 0) ^ 2)) 1)
      (Real.pi / 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivAt _ htrue_vec
  have heq := htrue.unique hfalse
  have hy0 : iter 0 (Real.pi / 2) 0 = 1 := by
    simp [iter, bratuHomSeed_fst, Real.sin_pi_div_two]
  simp only [vec2_snd, hy0] at heq
  norm_num at heq

/-- Counterexample for Section 4.1 (`PICARD_N.tex`, line 553): at $(a, b) = (1/25, 3/5)$ with
$0 < a < 1/8$, the printed instability condition $b_+(a) < b < b_+(a)$ is impossible, whereas
$b_-(a) < b < b_+(a)$ holds and the equilibrium Jacobian trace is strictly positive. -/
theorem errata_glycolysis_interval_counterexample :
    let a : ℝ := 1 / 25
    let b : ℝ := 3 / 5
    0 < a ∧ a < 1 / 8 ∧
      ¬ (glycolysisBifurcationPlus a < b ∧ b < glycolysisBifurcationPlus a) ∧
      glycolysisBifurcationMinus a < b ∧ b < glycolysisBifurcationPlus a ∧
      0 < (glycolysisJacobian a b (b / (a + b ^ 2))).trace := by
  intro a b
  have ha0 : 0 < a := by dsimp [a]; norm_num
  have ha1 : a < 1 / 8 := by dsimp [a]; norm_num
  have hb0 : 0 < b := by dsimp [b]; norm_num
  have htr : 0 < (glycolysisJacobian a b (b / (a + b ^ 2))).trace :=
    glycolysis_regime_unstable.2
  have hwin := (glycolysisJacobian_equilibrium_trace_pos_iff ha0 ha1 hb0).mp htr
  refine ⟨ha0, ha1, ?_, hwin.1, hwin.2, htr⟩
  rintro ⟨h1, h2⟩
  exact lt_irrefl _ (h1.trans h2)

/-- Counterexample for Section 4.2 (`PICARD_N.tex`, line 683):
(1) for $a = 1 > 0, b = 1 > 0$, $(1, b - a - 1) = (1, -1)$ is not a fixed point of
`brusselatorRHS 1 1`;
(2) for $a = 2 > 0, b = 3 > 0$, the Jacobian determinant at the true fixed point $(1, b/a)$ is
$2 \ne 1$. -/
theorem errata_brusselator_equilibrium_det_counterexample :
    brusselatorRHS 1 1 (WithLp.toLp 2 ![1, 1 - 1 - 1]) ≠ 0 ∧
      (brusselatorJacobian 2 3 1 (3 / 2)).det ≠ 1 := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h0 : brusselatorRHS 1 1 (WithLp.toLp 2 ![1, 1 - 1 - 1]) 0 = 0 := by rw [heq]; rfl
    simp [brusselatorRHS_apply_zero, brusselatorReaction_def] at h0
  · rw [brusselatorJacobian_equilibrium_det]
    norm_num

end Papers.arxiv_2503_02856
