module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Jalilian, A. Abdi, G. Hojjati, "Variable
   stepsize SDIMSIMs for ordinary differential equations", arXiv:2105.05668,
   https://arxiv.org/abs/2105.05668. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05668.TaylorExpansions

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order Conditions Theorem and Local Truncation Error Expansion

Formalization of both directions of `Theorem ` (`main.tex:452-458`), stage and
output error bounds `\eqref{VS.stage}` and `\eqref{VS.out}` from `\eqref{VS.input}`, and the
leading-term local truncation error theorem `Theorem ` (`main.tex:525-577`) from
Section 2 of Jalilian, Abdi, and Hojjati (`arXiv:2105.05668`).

## Main declarations

- `thm_OC_sufficient_uniform`: sufficiency direction of `Theorem `
  (`main.tex:452-458`), showing $C_\mu(\sigma) = \widehat{C}_\mu(\sigma) = 0$ for $\mu \le p$
  implies uniform bounds $d_1 = O(h_n^p)$ and $d_2 = O(h_n^p)$ across all grids with
  $x_n = x_0$, $\sigma_n = \sigma$, and $h_n \le 1$.
- `thm_OC_explicit_stage_output_order`, `thm_OC_stage_output_order_of_small_step`: uniform
  propagation from input accuracy `\eqref{VS.input}` to stage order $q = p$ (`\eqref{VS.stage}`)
  and output order $p$ (`\eqref{VS.out}`) along autonomous ODE trajectories for explicit methods
  and small-step implicit methods.
- `thm_OC_necessary`: necessity direction of `Theorem ` (`main.tex:452-458`), proving
  $C_\mu(\sigma) = \widehat{C}_\mu(\sigma) = 0$ for all $\mu \le p$ from the $O(h_n^p)$ defect
  asymptotic over nonuniform grids at $(x_0, \sigma)$.
- `VSSDIMSIM.thm_LTE`: uniform `Theorem ` (`main.tex:525-577`), expanding the local
  truncation error as $h_n d_2(x_{n+1}) = \phi_p(\sigma_n) h_n^{p+1} y^{(p+1)}(x_n) + O(h_n^{p+2})$.

## Source correspondence

- `main.tex` (``, `arXiv:2105.05668`):
  - `\eqref{VS.stage}`, `\eqref{VS.input}`, `\eqref{VS.out}`, `Theorem `
    (`main.tex:335-353`, `452-458`): `thm_OC_sufficient_uniform`,
    `thm_OC_explicit_stage_output_order`, `thm_OC_stage_output_order_of_small_step`,
    `thm_OC_necessary`.
  - `Theorem ` (`main.tex:525-577`): `VSSDIMSIM.thm_LTE`.
-/

public section

namespace Papers.arxiv_2105_05668

/-! ### Sufficiency of the Order Conditions (`Theorem `) -/

/-- Uniform sufficiency direction of `Theorem ` (`main.tex:452-458`) at a fixed grid
base point $x_0$ and fixed ratio vector $\sigma$: whenever
$C_\mu(\sigma) = \widehat{C}_\mu(\sigma) = 0$ for all $\mu \le p$, there exists a positive constant
$C$ valid across all nonuniform grids $G$ and step indices $n$ with $G.\mathrm{point}\,n = x_0$,
$G.\mathrm{stepRatioVec}\,\rho\,n = \sigma$, and $G.\mathrm{stepSize}\,n \le 1$. -/
theorem thm_OC_sufficient_uniform {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (x₀ : ℝ) (σ : Fin ρ → ℝ) {y : ℝ → ℝ} {p : ℕ}
    (hy : ContDiff ℝ (max 2 (p + 1)) y)
    (hoc : ∀ μ : Fin (p + 1),
      stageOrderErrorVec M β σ μ = 0 ∧ outputOrderErrorVec M β σ μ = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : NonuniformGrid) (n : ℤ),
        G.point n = x₀ → G.stepRatioVec ρ n = σ → G.stepSize n ≤ 1 →
          ‖stageDefect M G β y n‖ ≤ C * G.stepSize n ^ p ∧
            ‖outputDefect M G β y n‖ ≤ C * G.stepSize n ^ p := by
  obtain ⟨K₁, hK₁, hbd₁⟩ := stageDefect_taylor_bound_uniform M β x₀ σ hy
  obtain ⟨K₂, hK₂, hbd₂⟩ := outputDefect_taylor_bound_uniform M β x₀ σ hy
  have hzero₁ : ∀ G : NonuniformGrid, ∀ n : ℤ,
      (∑ μ ∈ Finset.range (p + 1), (G.stepSize n) ^ μ •
        (iteratedDeriv μ y x₀ • stageOrderErrorVec M β σ μ)) = 0 := fun G n ↦
    Finset.sum_eq_zero fun μ hμ ↦ by
      rw [(hoc ⟨μ, Finset.mem_range.mp hμ⟩).1, smul_zero, smul_zero]
  have hzero₂ : ∀ G : NonuniformGrid, ∀ n : ℤ,
      (∑ μ ∈ Finset.range (p + 1), (G.stepSize n) ^ μ •
        (iteratedDeriv μ y x₀ • outputOrderErrorVec M β σ μ)) = 0 := fun G n ↦
    Finset.sum_eq_zero fun μ hμ ↦ by
      rw [(hoc ⟨μ, Finset.mem_range.mp hμ⟩).2, smul_zero, smul_zero]
  refine ⟨max K₁ K₂ + 1, by positivity, fun G n hx hσ hh1 ↦ ?_⟩
  have h1 := hbd₁ G n hx hσ hh1
  have h2 := hbd₂ G n hx hσ hh1
  rw [hzero₁ G n, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (G.stepSize_pos n), pow_succ',
    mul_left_comm] at h1
  rw [hzero₂ G n, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (G.stepSize_pos n), pow_succ',
    mul_left_comm] at h2
  have hle1 := le_of_mul_le_mul_left h1 (G.stepSize_pos n)
  have hle2 := le_of_mul_le_mul_left h2 (G.stepSize_pos n)
  have hK1 : K₁ ≤ max K₁ K₂ + 1 := (le_max_left _ _).trans (by linarith)
  have hK2 : K₂ ≤ max K₁ K₂ + 1 := (le_max_right _ _).trans (by linarith)
  exact ⟨hle1.trans (mul_le_mul_of_nonneg_right hK1 (pow_nonneg (G.stepSize_pos n).le _)),
    hle2.trans (mul_le_mul_of_nonneg_right hK2 (pow_nonneg (G.stepSize_pos n).le _))⟩

/-! ### Stage and Output Accuracy from `\eqref{VS.input}` (`\eqref{VS.stage}`, `\eqref{VS.out}`) -/

private lemma fin1_abs_eq_norm (v w : Fin 1 → ℝ) : |v 0 - w 0| = ‖v - w‖ := by
  rw [Pi.norm_def]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext j; simp [Subsingleton.elim j 0]
  have hle : |v 0 - w 0| ≤ ‖v - w‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (v - w) 0
  have hge : ‖v - w‖ ≤ |v 0 - w 0| := by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro j
    rw [Subsingleton.elim j 0, Pi.sub_apply, Real.norm_eq_abs]
  exact le_antisymm hle hge

private lemma output_order_from_stage_order {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (x₀ : ℝ) (σ : Fin ρ → ℝ)
    (f : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (hf : Differentiable ℝ f)
    {Lf Lg : ℝ} (hLf0 : 0 ≤ Lf) (hLg0 : 0 ≤ Lg)
    (hLf : ∀ u v : Fin 1 → ℝ, ‖f u - f v‖ ≤ Lf * ‖u - v‖)
    (hLg : ∀ u v : Fin 1 → ℝ,
      ‖secondDerivVectorField f u - secondDerivVectorField f v‖ ≤ Lg * ‖u - v‖)
    {y : ℝ → ℝ} {p : ℕ} (hode : ∀ x : ℝ, HasDerivAt y (f (fun _ ↦ y x) 0) x)
    {Kin Kstage K₂ : ℝ} (hKin : 0 ≤ Kin) (hKstage : 0 ≤ Kstage) (hK₂ : 0 ≤ K₂)
    (hdef2 : ∀ (G : NonuniformGrid) (n : ℤ),
      G.point n = x₀ → G.stepRatioVec ρ n = σ → G.stepSize n ≤ 1 →
        ‖outputDefect M G β y n‖ ≤ K₂ * G.stepSize n ^ p) :
    ∃ Kout : ℝ, 0 ≤ Kout ∧
      ∀ (G : NonuniformGrid) (n : ℤ)
        (yIn : Fin r → Fin 1 → ℝ) (Y : Fin s → Fin 1 → ℝ) (yOut : Fin r → Fin 1 → ℝ),
        G.point n = x₀ → G.stepRatioVec ρ n = σ → G.stepSize n ≤ 1 →
        yOut = M.outputStep f (secondDerivVectorField f) (G.stepSize n)
          (G.stepRatioVec ρ n) yIn Y →
        ‖yIn - fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))‖ ≤
          Kin * G.stepSize n ^ (p + 1) →
        ‖Y - fun j _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)‖ ≤
          Kstage * G.stepSize n ^ (p + 1) →
        ‖yOut - fun i _ ↦ ∑ l : Fin (ρ + 1), β i l * y (G.point (n + 1 - (l : ℕ)))‖ ≤
          Kout * G.stepSize n ^ (p + 1) := by
  let KB : Fin r → ℝ := fun i ↦
    1 * Lf * (∑ j : Fin s, |M.B σ i j|) * Kstage +
      1 ^ 2 * Lg * (∑ j : Fin s, |M.Bbar σ i j|) * Kstage +
      (∑ j : Fin r, |M.V σ i j|) * Kin + K₂
  have hKB0 : ∀ i : Fin r, 0 ≤ KB i := fun i ↦ by positivity
  let Kout : ℝ := ∑ i : Fin r, KB i
  have hKout0 : 0 ≤ Kout := Finset.sum_nonneg fun i _ ↦ hKB0 i
  refine ⟨Kout, hKout0, fun G n yIn Y yOut hx hσ hh1 hyOut hin hstage ↦ ?_⟩
  set h := G.stepSize n
  have hh0 : 0 < h := G.stepSize_pos n
  have hdef2_n := hdef2 G n hx hσ hh1
  set z1 : Fin s → Fin 1 → ℝ := fun j _ ↦ y (G.point n + M.c σ j * h)
  set z2n : Fin r → Fin 1 → ℝ := fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))
  set z2np1 : Fin r → Fin 1 → ℝ :=
    fun i _ ↦ ∑ l : Fin (ρ + 1), β i l * y (G.point (n + 1 - (l : ℕ)))
  let g := secondDerivVectorField f
  rw [hσ] at hstage hyOut
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hKout0 (pow_nonneg hh0.le _))]
  intro i
  rw [Pi.sub_apply, ← fin1_abs_eq_norm]
  have hout_exact := outputDefect_eq_approximate_ode M G β f hf hode n i
  rw [hσ] at hout_exact
  have hout_num : yOut i 0 =
      M.outputStep f g h σ yIn Y i 0 := congr_fun (congr_fun hyOut i) 0
  have hdiff_eq : yOut i 0 - z2np1 i 0 =
      h * ∑ j : Fin s, M.B σ i j * (f (Y j) 0 - f (z1 j) 0) +
        h ^ 2 * ∑ j : Fin s, M.Bbar σ i j * (g (Y j) 0 - g (z1 j) 0) +
        ∑ j : Fin r, M.V σ i j * (yIn j 0 - z2n j 0) - (h • outputDefect M G β y n) i := by
    rw [hout_num]
    dsimp only [z2np1, g]
    rw [hout_exact]
    simp only [VSSDIMSIM.outputStep_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hf_bd : ∀ j : Fin s, |f (Y j) 0 - f (z1 j) 0| ≤ Lf * (Kstage * h ^ (p + 1)) := fun j ↦ by
    rw [fin1_abs_eq_norm]
    exact (hLf (Y j) (z1 j)).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (Y - z1) j).trans hstage) hLf0)
  have hg_bd : ∀ j : Fin s, |g (Y j) 0 - g (z1 j) 0| ≤ Lg * (Kstage * h ^ (p + 1)) := fun j ↦ by
    rw [fin1_abs_eq_norm]
    exact (hLg (Y j) (z1 j)).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (Y - z1) j).trans hstage) hLg0)
  have hin_bd : ∀ j : Fin r, |yIn j 0 - z2n j 0| ≤ Kin * h ^ (p + 1) := fun j ↦ by
    rw [fin1_abs_eq_norm]
    exact (norm_le_pi_norm (yIn - z2n) j).trans hin
  have hdef_bd : |(h • outputDefect M G β y n) i| ≤ K₂ * h ^ (p + 1) := by
    have hbd : ‖h • outputDefect M G β y n‖ ≤ K₂ * h ^ (p + 1) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0, pow_succ]
      calc h * ‖outputDefect M G β y n‖ ≤ h * (K₂ * h ^ p) :=
            mul_le_mul_of_nonneg_left hdef2_n hh0.le
        _ = K₂ * (h ^ p * h) := by ring
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (h • outputDefect M G β y n) i).trans hbd
  have hB_bd : |h * ∑ j : Fin s, M.B σ i j * (f (Y j) 0 - f (z1 j) 0)| ≤
      1 * Lf * (∑ j : Fin s, |M.B σ i j|) * Kstage * h ^ (p + 1) := by
    rw [abs_mul, abs_of_pos hh0]
    calc h * |∑ j : Fin s, M.B σ i j * (f (Y j) 0 - f (z1 j) 0)|
        ≤ 1 * ∑ j : Fin s, |M.B σ i j| * (Lf * (Kstage * h ^ (p + 1))) := by
          refine mul_le_mul hh1 ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _) zero_le_one
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_bd j) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hBbar_bd : |h ^ 2 * ∑ j : Fin s, M.Bbar σ i j * (g (Y j) 0 - g (z1 j) 0)| ≤
      1 ^ 2 * Lg * (∑ j : Fin s, |M.Bbar σ i j|) * Kstage * h ^ (p + 1) := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hh0)]
    have h12 : h ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hh0.le hh1 2
    calc h ^ 2 * |∑ j : Fin s, M.Bbar σ i j * (g (Y j) 0 - g (z1 j) 0)|
        ≤ 1 ^ 2 * ∑ j : Fin s, |M.Bbar σ i j| * (Lg * (Kstage * h ^ (p + 1))) := by
          refine mul_le_mul h12 ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _) (sq_nonneg _)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg_bd j) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hV_bd : |∑ j : Fin r, M.V σ i j * (yIn j 0 - z2n j 0)| ≤
      (∑ j : Fin r, |M.V σ i j|) * Kin * h ^ (p + 1) := by
    calc |∑ j : Fin r, M.V σ i j * (yIn j 0 - z2n j 0)|
        ≤ ∑ j : Fin r, |M.V σ i j| * (Kin * h ^ (p + 1)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hin_bd j) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hKB_le : KB i ≤ Kout := Finset.single_le_sum (fun k _ ↦ hKB0 k) (Finset.mem_univ i)
  calc |yOut i 0 - z2np1 i 0|
      ≤ |h * ∑ j : Fin s, M.B σ i j * (f (Y j) 0 - f (z1 j) 0)| +
          |h ^ 2 * ∑ j : Fin s, M.Bbar σ i j * (g (Y j) 0 - g (z1 j) 0)| +
          |∑ j : Fin r, M.V σ i j * (yIn j 0 - z2n j 0)| +
          |(h • outputDefect M G β y n) i| := by
        rw [hdiff_eq]
        have h1 := abs_sub (h * ∑ j : Fin s, M.B σ i j * (f (Y j) 0 - f (z1 j) 0) +
          h ^ 2 * ∑ j : Fin s, M.Bbar σ i j * (g (Y j) 0 - g (z1 j) 0) +
          ∑ j : Fin r, M.V σ i j * (yIn j 0 - z2n j 0)) ((h • outputDefect M G β y n) i)
        have h2 := abs_add_le (h * ∑ j : Fin s, M.B σ i j * (f (Y j) 0 - f (z1 j) 0) +
          h ^ 2 * ∑ j : Fin s, M.Bbar σ i j * (g (Y j) 0 - g (z1 j) 0))
          (∑ j : Fin r, M.V σ i j * (yIn j 0 - z2n j 0))
        have h3 := abs_add_le (h * ∑ j : Fin s, M.B σ i j * (f (Y j) 0 - f (z1 j) 0))
          (h ^ 2 * ∑ j : Fin s, M.Bbar σ i j * (g (Y j) 0 - g (z1 j) 0))
        linarith
    _ ≤ KB i * h ^ (p + 1) := by
        have hsum_bd := add_le_add (add_le_add (add_le_add hB_bd hBbar_bd) hV_bd) hdef_bd
        calc _ ≤ _ := hsum_bd
          _ = KB i * h ^ (p + 1) := by dsimp only [KB]; ring
    _ ≤ Kout * h ^ (p + 1) := mul_le_mul_of_nonneg_right hKB_le (pow_nonneg hh0.le _)

/-- Uniform propagation of input accuracy `\eqref{VS.input}` to stage order $q = p$
(`\eqref{VS.stage}`) and output order $p$ (`\eqref{VS.out}`) for an explicit VS SDIMSIM
(`M.IsExplicit`) at a fixed grid base point $x_0$ and step ratio $\sigma$ satisfying
$C_\mu(\sigma) = \widehat{C}_\mu(\sigma) = 0$ ($\mu = 0, \dots, p$) along an autonomous ODE
trajectory with globally Lipschitz $f$ and $g = f' f$, over all grids with $h_n \le 1$. -/
theorem thm_OC_explicit_stage_output_order {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (hExp : M.IsExplicit) (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (x₀ : ℝ) (σ : Fin ρ → ℝ)
    (f : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (hf : Differentiable ℝ f)
    {Lf Lg : ℝ} (hLf0 : 0 ≤ Lf) (hLg0 : 0 ≤ Lg)
    (hLf : ∀ u v : Fin 1 → ℝ, ‖f u - f v‖ ≤ Lf * ‖u - v‖)
    (hLg : ∀ u v : Fin 1 → ℝ,
      ‖secondDerivVectorField f u - secondDerivVectorField f v‖ ≤ Lg * ‖u - v‖)
    {y : ℝ → ℝ} {p : ℕ} (hy : ContDiff ℝ (max 2 (p + 1)) y)
    (hode : ∀ x : ℝ, HasDerivAt y (f (fun _ ↦ y x) 0) x)
    (Kin : ℝ) (hKin : 0 ≤ Kin)
    (hoc : ∀ μ : Fin (p + 1),
      stageOrderErrorVec M β σ μ = 0 ∧ outputOrderErrorVec M β σ μ = 0) :
    ∃ Kstage Kout : ℝ, 0 ≤ Kstage ∧ 0 ≤ Kout ∧
      ∀ (G : NonuniformGrid) (n : ℤ)
        (yIn : Fin r → Fin 1 → ℝ) (Y : Fin s → Fin 1 → ℝ) (yOut : Fin r → Fin 1 → ℝ),
        G.point n = x₀ → G.stepRatioVec ρ n = σ → G.stepSize n ≤ 1 →
        Y = M.stageStep f (secondDerivVectorField f) (G.stepSize n)
          (G.stepRatioVec ρ n) yIn Y →
        yOut = M.outputStep f (secondDerivVectorField f) (G.stepSize n)
          (G.stepRatioVec ρ n) yIn Y →
        ‖yIn - fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))‖ ≤
          Kin * G.stepSize n ^ (p + 1) →
        ‖Y - fun j _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)‖ ≤
          Kstage * G.stepSize n ^ (p + 1) ∧
        ‖yOut - fun i _ ↦ ∑ l : Fin (ρ + 1), β i l * y (G.point (n + 1 - (l : ℕ)))‖ ≤
          Kout * G.stepSize n ^ (p + 1) := by
  obtain ⟨C, hCpos, hdef⟩ := thm_OC_sufficient_uniform M β x₀ σ hy hoc
  let g := secondDerivVectorField f
  have hcomp : ∀ k : ℕ, (hk : k ≤ s) →
      ∃ Cstage : ℝ, 0 ≤ Cstage ∧
        ∀ (G : NonuniformGrid) (n : ℤ)
          (yIn : Fin r → Fin 1 → ℝ) (Y : Fin s → Fin 1 → ℝ),
          G.point n = x₀ → G.stepRatioVec ρ n = σ → G.stepSize n ≤ 1 →
          Y = M.stageStep f g (G.stepSize n) (G.stepRatioVec ρ n) yIn Y →
          ‖yIn - fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))‖ ≤
            Kin * G.stepSize n ^ (p + 1) →
          ∀ (i : Fin s), (i : ℕ) < k →
            ‖Y i - fun _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) i * G.stepSize n)‖ ≤
              Cstage * G.stepSize n ^ (p + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ i hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
    | succ m ih =>
      intro hm
      obtain ⟨Cprev, hCprev, hbd_prev⟩ := ih (Nat.le_of_succ_le hm)
      let i0 : Fin s := ⟨m, hm⟩
      let Ci : ℝ := max Cprev
        (1 * Lf * (∑ j : Fin s, |M.A σ i0 j|) * Cprev +
          1 ^ 2 * Lg * (∑ j : Fin s, |M.Abar σ i0 j|) * Cprev +
          (∑ j : Fin r, |M.U σ i0 j|) * Kin + C)
      have hCi0 : 0 ≤ Ci := le_max_of_le_left hCprev
      refine ⟨Ci, hCi0, fun G n yIn Y hx hσ hh1 hY hin i hi ↦ ?_⟩
      set h := G.stepSize n
      have hh0 : 0 < h := G.stepSize_pos n
      by_cases him : (i : ℕ) < m
      · exact (hbd_prev G n yIn Y hx hσ hh1 hY hin i him).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh0.le _))
      · have hieq : i = i0 := by
          have hv : (i : ℕ) = m := by omega
          exact Fin.ext hv
        subst hieq
        have hdef1 := (hdef G n hx hσ hh1).1
        set z1 : Fin s → Fin 1 → ℝ := fun j _ ↦ y (G.point n + M.c σ j * h)
        set z2n : Fin r → Fin 1 → ℝ :=
          fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))
        have hst_exact := stageDefect_eq_approximate_ode M G β f hf hode n i0
        rw [hσ] at hst_exact
        have hYσ : Y = M.stageStep f g h σ yIn Y := hσ ▸ hY
        have hst_num : Y i0 0 = M.stageStep f g h σ yIn Y i0 0 := congr_fun (congr_fun hYσ i0) 0
        have hdiff_eq : Y i0 0 - z1 i0 0 =
            h * ∑ j : Fin s, M.A σ i0 j * (f (Y j) 0 - f (z1 j) 0) +
              h ^ 2 * ∑ j : Fin s, M.Abar σ i0 j * (g (Y j) 0 - g (z1 j) 0) +
              ∑ j : Fin r, M.U σ i0 j * (yIn j 0 - z2n j 0) -
              (h • stageDefect M G β y n) i0 := by
          rw [hst_num]
          dsimp only [z1, g]
          rw [hst_exact]
          simp only [VSSDIMSIM.stageStep_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
            smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
          ring
        have hA_term : |h * ∑ j : Fin s, M.A σ i0 j * (f (Y j) 0 - f (z1 j) 0)| ≤
            1 * Lf * (∑ j : Fin s, |M.A σ i0 j|) * Cprev * h ^ (p + 1) := by
          rw [abs_mul, abs_of_pos hh0]
          calc h * |∑ j : Fin s, M.A σ i0 j * (f (Y j) 0 - f (z1 j) 0)|
              ≤ 1 * ∑ j : Fin s, |M.A σ i0 j| * (Lf * (Cprev * h ^ (p + 1))) := by
                refine mul_le_mul hh1 ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _) zero_le_one
                by_cases hlt : j < i0
                · rw [abs_mul]
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  rw [fin1_abs_eq_norm]
                  have hj := hbd_prev G n yIn Y hx hσ hh1 hY hin j hlt
                  rw [hσ] at hj
                  exact (hLf (Y j) (z1 j)).trans (mul_le_mul_of_nonneg_left hj hLf0)
                · have hle : i0 ≤ j := not_lt.mp hlt
                  have hA0 := ((VSSDIMSIM.isExplicit_def M).mp hExp σ i0 j hle).1
                  rw [hA0, abs_zero, zero_mul, abs_zero, zero_mul]
            _ = _ := by rw [← Finset.sum_mul]; ring
        have hAbar_term : |h ^ 2 * ∑ j : Fin s, M.Abar σ i0 j * (g (Y j) 0 - g (z1 j) 0)| ≤
            1 ^ 2 * Lg * (∑ j : Fin s, |M.Abar σ i0 j|) * Cprev * h ^ (p + 1) := by
          rw [abs_mul, abs_of_pos (sq_pos_of_pos hh0)]
          have h12 : h ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hh0.le hh1 2
          calc h ^ 2 * |∑ j : Fin s, M.Abar σ i0 j * (g (Y j) 0 - g (z1 j) 0)|
              ≤ 1 ^ 2 * ∑ j : Fin s, |M.Abar σ i0 j| * (Lg * (Cprev * h ^ (p + 1))) := by
                refine mul_le_mul h12 ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _) (sq_nonneg _)
                by_cases hlt : j < i0
                · rw [abs_mul]
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  rw [fin1_abs_eq_norm]
                  have hj := hbd_prev G n yIn Y hx hσ hh1 hY hin j hlt
                  rw [hσ] at hj
                  exact (hLg (Y j) (z1 j)).trans (mul_le_mul_of_nonneg_left hj hLg0)
                · have hle : i0 ≤ j := not_lt.mp hlt
                  have hAbar0 := ((VSSDIMSIM.isExplicit_def M).mp hExp σ i0 j hle).2
                  rw [hAbar0, abs_zero, zero_mul, abs_zero, zero_mul]
            _ = _ := by rw [← Finset.sum_mul]; ring
        have hU_term : |∑ j : Fin r, M.U σ i0 j * (yIn j 0 - z2n j 0)| ≤
            (∑ j : Fin r, |M.U σ i0 j|) * Kin * h ^ (p + 1) := by
          calc |∑ j : Fin r, M.U σ i0 j * (yIn j 0 - z2n j 0)|
              ≤ ∑ j : Fin r, |M.U σ i0 j| * (Kin * h ^ (p + 1)) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                rw [abs_mul, fin1_abs_eq_norm]
                exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (yIn - z2n) j).trans hin)
                  (abs_nonneg _)
            _ = _ := by rw [← Finset.sum_mul]; ring
        have hdef_bd : |(h • stageDefect M G β y n) i0| ≤ C * h ^ (p + 1) := by
          have hbd : ‖h • stageDefect M G β y n‖ ≤ C * h ^ (p + 1) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0, pow_succ]
            calc h * ‖stageDefect M G β y n‖ ≤ h * (C * h ^ p) :=
                  mul_le_mul_of_nonneg_left hdef1 hh0.le
              _ = C * (h ^ p * h) := by ring
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm (h • stageDefect M G β y n) i0).trans hbd
        rw [hσ, ← fin1_abs_eq_norm]
        calc |Y i0 0 - z1 i0 0|
            ≤ |h * ∑ j : Fin s, M.A σ i0 j * (f (Y j) 0 - f (z1 j) 0)| +
                |h ^ 2 * ∑ j : Fin s, M.Abar σ i0 j * (g (Y j) 0 - g (z1 j) 0)| +
                |∑ j : Fin r, M.U σ i0 j * (yIn j 0 - z2n j 0)| +
                |(h • stageDefect M G β y n) i0| := by
              rw [hdiff_eq]
              have h1 := abs_sub (h * ∑ j : Fin s, M.A σ i0 j * (f (Y j) 0 - f (z1 j) 0) +
                h ^ 2 * ∑ j : Fin s, M.Abar σ i0 j * (g (Y j) 0 - g (z1 j) 0) +
                ∑ j : Fin r, M.U σ i0 j * (yIn j 0 - z2n j 0)) ((h • stageDefect M G β y n) i0)
              have h2 := abs_add_le (h * ∑ j : Fin s, M.A σ i0 j * (f (Y j) 0 - f (z1 j) 0) +
                h ^ 2 * ∑ j : Fin s, M.Abar σ i0 j * (g (Y j) 0 - g (z1 j) 0))
                (∑ j : Fin r, M.U σ i0 j * (yIn j 0 - z2n j 0))
              have h3 := abs_add_le (h * ∑ j : Fin s, M.A σ i0 j * (f (Y j) 0 - f (z1 j) 0))
                (h ^ 2 * ∑ j : Fin s, M.Abar σ i0 j * (g (Y j) 0 - g (z1 j) 0))
              linarith
          _ ≤ Ci * h ^ (p + 1) := by
              have hsum_bd := add_le_add (add_le_add (add_le_add hA_term hAbar_term) hU_term)
                hdef_bd
              refine hsum_bd.trans ?_
              have hle_Ci : _ ≤ Ci := le_max_right _ _
              calc _ = (1 * Lf * (∑ j : Fin s, |M.A σ i0 j|) * Cprev +
                    1 ^ 2 * Lg * (∑ j : Fin s, |M.Abar σ i0 j|) * Cprev +
                    (∑ j : Fin r, |M.U σ i0 j|) * Kin + C) * h ^ (p + 1) := by ring
                _ ≤ Ci * h ^ (p + 1) := mul_le_mul_of_nonneg_right hle_Ci (pow_nonneg hh0.le _)
  obtain ⟨Kstage, hKstage, hY_comp⟩ := hcomp s le_rfl
  have hY_bound : ∀ (G : NonuniformGrid) (n : ℤ)
      (yIn : Fin r → Fin 1 → ℝ) (Y : Fin s → Fin 1 → ℝ),
      G.point n = x₀ → G.stepRatioVec ρ n = σ → G.stepSize n ≤ 1 →
      Y = M.stageStep f g (G.stepSize n) (G.stepRatioVec ρ n) yIn Y →
      ‖yIn - fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))‖ ≤
        Kin * G.stepSize n ^ (p + 1) →
      ‖Y - fun j _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)‖ ≤
        Kstage * G.stepSize n ^ (p + 1) := by
    intro G n yIn Y hx hσ hh1 hY hin
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hKstage (pow_nonneg (G.stepSize_pos n).le _))]
    intro i
    exact hY_comp G n yIn Y hx hσ hh1 hY hin i i.isLt
  obtain ⟨Kout, hKout, hout_norm⟩ := output_order_from_stage_order M β x₀ σ f hf hLf0 hLg0 hLf hLg
    hode hKin hKstage hCpos.le (fun G n hx hσ hh1 ↦ (hdef G n hx hσ hh1).2)
  refine ⟨Kstage, Kout, hKstage, hKout, fun G n yIn Y yOut hx hσ hh1 hY hyOut hin ↦ ?_⟩
  have hYs := hY_bound G n yIn Y hx hσ hh1 hY hin
  exact ⟨hYs, hout_norm G n yIn Y yOut hx hσ hh1 hyOut hin hYs⟩

/-- Uniform propagation of input accuracy `\eqref{VS.input}` to stage order $q = p$
(`\eqref{VS.stage}`) and output order $p$ (`\eqref{VS.out}`) for a general (possibly implicit)
VS SDIMSIM at a fixed grid base point $x_0$ and step ratio $\sigma$, under the contractive step
condition $h_n L_f \|A(\sigma)\|_\infty + h_n^2 L_g \|\overline{A}(\sigma)\|_\infty \le 1/2$
and $h_n \le 1$. -/
theorem thm_OC_stage_output_order_of_small_step {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (x₀ : ℝ) (σ : Fin ρ → ℝ)
    (f : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (hf : Differentiable ℝ f)
    {Lf Lg : ℝ} (hLf0 : 0 ≤ Lf) (hLg0 : 0 ≤ Lg)
    (hLf : ∀ u v : Fin 1 → ℝ, ‖f u - f v‖ ≤ Lf * ‖u - v‖)
    (hLg : ∀ u v : Fin 1 → ℝ,
      ‖secondDerivVectorField f u - secondDerivVectorField f v‖ ≤ Lg * ‖u - v‖)
    {y : ℝ → ℝ} {p : ℕ} (hy : ContDiff ℝ (max 2 (p + 1)) y)
    (hode : ∀ x : ℝ, HasDerivAt y (f (fun _ ↦ y x) 0) x)
    (Kin : ℝ) (hKin : 0 ≤ Kin)
    (hoc : ∀ μ : Fin (p + 1),
      stageOrderErrorVec M β σ μ = 0 ∧ outputOrderErrorVec M β σ μ = 0) :
    ∃ Kstage Kout : ℝ, 0 ≤ Kstage ∧ 0 ≤ Kout ∧
      ∀ (G : NonuniformGrid) (n : ℤ)
        (yIn : Fin r → Fin 1 → ℝ) (Y : Fin s → Fin 1 → ℝ) (yOut : Fin r → Fin 1 → ℝ),
        G.point n = x₀ → G.stepRatioVec ρ n = σ → G.stepSize n ≤ 1 →
        (∀ i : Fin s,
          G.stepSize n * Lf * (∑ j : Fin s, |M.A (G.stepRatioVec ρ n) i j|) +
            G.stepSize n ^ 2 * Lg * (∑ j : Fin s, |M.Abar (G.stepRatioVec ρ n) i j|) ≤ 1 / 2) →
        Y = M.stageStep f (secondDerivVectorField f) (G.stepSize n)
          (G.stepRatioVec ρ n) yIn Y →
        yOut = M.outputStep f (secondDerivVectorField f) (G.stepSize n)
          (G.stepRatioVec ρ n) yIn Y →
        ‖yIn - fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))‖ ≤
          Kin * G.stepSize n ^ (p + 1) →
        ‖Y - fun j _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)‖ ≤
          Kstage * G.stepSize n ^ (p + 1) ∧
        ‖yOut - fun i _ ↦ ∑ l : Fin (ρ + 1), β i l * y (G.point (n + 1 - (l : ℕ)))‖ ≤
          Kout * G.stepSize n ^ (p + 1) := by
  obtain ⟨C, hCpos, hdef⟩ := thm_OC_sufficient_uniform M β x₀ σ hy hoc
  let g := secondDerivVectorField f
  let Urow : ℝ := ∑ i : Fin s, ∑ j : Fin r, |M.U σ i j|
  have hUrow : 0 ≤ Urow := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let Kstage : ℝ := 2 * (Urow * Kin + C)
  have hKstage : 0 ≤ Kstage := by positivity
  have hY_bound : ∀ (G : NonuniformGrid) (n : ℤ)
      (yIn : Fin r → Fin 1 → ℝ) (Y : Fin s → Fin 1 → ℝ),
      G.point n = x₀ → G.stepRatioVec ρ n = σ → G.stepSize n ≤ 1 →
      (∀ i : Fin s,
        G.stepSize n * Lf * (∑ j : Fin s, |M.A (G.stepRatioVec ρ n) i j|) +
          G.stepSize n ^ 2 * Lg * (∑ j : Fin s, |M.Abar (G.stepRatioVec ρ n) i j|) ≤ 1 / 2) →
      Y = M.stageStep f g (G.stepSize n) (G.stepRatioVec ρ n) yIn Y →
      ‖yIn - fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))‖ ≤
        Kin * G.stepSize n ^ (p + 1) →
      ‖Y - fun j _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)‖ ≤
        Kstage * G.stepSize n ^ (p + 1) := by
    intro G n yIn Y hx hσ hh1 hsmall hY hin
    set h := G.stepSize n
    have hh0 : 0 < h := G.stepSize_pos n
    have hdef1 := (hdef G n hx hσ hh1).1
    set z1 : Fin s → Fin 1 → ℝ := fun j _ ↦ y (G.point n + M.c σ j * h)
    set z2n : Fin r → Fin 1 → ℝ :=
      fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))
    rw [hσ] at hsmall hY
    have hcomp_bd : ∀ i : Fin s, ‖Y i - z1 i‖ ≤
        (1 / 2) * ‖Y - z1‖ + (Urow * Kin + C) * h ^ (p + 1) := by
      intro i
      rw [← fin1_abs_eq_norm]
      have hst_exact := stageDefect_eq_approximate_ode M G β f hf hode n i
      rw [hσ] at hst_exact
      have hst_num : Y i 0 = M.stageStep f g h σ yIn Y i 0 := congr_fun (congr_fun hY i) 0
      have hdiff_eq : Y i 0 - z1 i 0 =
          h * ∑ j : Fin s, M.A σ i j * (f (Y j) 0 - f (z1 j) 0) +
            h ^ 2 * ∑ j : Fin s, M.Abar σ i j * (g (Y j) 0 - g (z1 j) 0) +
            ∑ j : Fin r, M.U σ i j * (yIn j 0 - z2n j 0) - (h • stageDefect M G β y n) i := by
        rw [hst_num]
        dsimp only [z1, g]
        rw [hst_exact]
        simp only [VSSDIMSIM.stageStep_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
          smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
        ring
      have hA_term : |h * ∑ j : Fin s, M.A σ i j * (f (Y j) 0 - f (z1 j) 0)| ≤
          h * Lf * (∑ j : Fin s, |M.A σ i j|) * ‖Y - z1‖ := by
        rw [abs_mul, abs_of_pos hh0]
        calc h * |∑ j : Fin s, M.A σ i j * (f (Y j) 0 - f (z1 j) 0)|
            ≤ h * ∑ j : Fin s, |M.A σ i j| * (Lf * ‖Y - z1‖) := by
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ ↦ ?_)) hh0.le
              rw [abs_mul, fin1_abs_eq_norm]
              exact mul_le_mul_of_nonneg_left ((hLf (Y j) (z1 j)).trans
                (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - z1) j) hLf0)) (abs_nonneg _)
          _ = _ := by rw [← Finset.sum_mul]; ring
      have hAbar_term : |h ^ 2 * ∑ j : Fin s, M.Abar σ i j * (g (Y j) 0 - g (z1 j) 0)| ≤
          h ^ 2 * Lg * (∑ j : Fin s, |M.Abar σ i j|) * ‖Y - z1‖ := by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hh0)]
        calc h ^ 2 * |∑ j : Fin s, M.Abar σ i j * (g (Y j) 0 - g (z1 j) 0)|
            ≤ h ^ 2 * ∑ j : Fin s, |M.Abar σ i j| * (Lg * ‖Y - z1‖) := by
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ ↦ ?_)) (sq_nonneg _)
              rw [abs_mul, fin1_abs_eq_norm]
              exact mul_le_mul_of_nonneg_left ((hLg (Y j) (z1 j)).trans
                (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - z1) j) hLg0)) (abs_nonneg _)
          _ = _ := by rw [← Finset.sum_mul]; ring
      have hU_term : |∑ j : Fin r, M.U σ i j * (yIn j 0 - z2n j 0)| ≤
          Urow * Kin * h ^ (p + 1) := by
        have hUi : ∑ j : Fin r, |M.U σ i j| ≤ Urow := by
          dsimp only [Urow]
          exact Finset.single_le_sum (f := fun k ↦ ∑ j : Fin r, |M.U σ k j|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        calc |∑ j : Fin r, M.U σ i j * (yIn j 0 - z2n j 0)|
            ≤ ∑ j : Fin r, |M.U σ i j| * (Kin * h ^ (p + 1)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [abs_mul, fin1_abs_eq_norm]
              exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (yIn - z2n) j).trans hin)
                (abs_nonneg _)
          _ = (∑ j : Fin r, |M.U σ i j|) * (Kin * h ^ (p + 1)) := by rw [← Finset.sum_mul]
          _ ≤ Urow * (Kin * h ^ (p + 1)) :=
              mul_le_mul_of_nonneg_right hUi (mul_nonneg hKin (pow_nonneg hh0.le _))
          _ = _ := by ring
      have hdef_bd : |(h • stageDefect M G β y n) i| ≤ C * h ^ (p + 1) := by
        have hbd : ‖h • stageDefect M G β y n‖ ≤ C * h ^ (p + 1) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0, pow_succ]
          calc h * ‖stageDefect M G β y n‖ ≤ h * (C * h ^ p) :=
                mul_le_mul_of_nonneg_left hdef1 hh0.le
            _ = C * (h ^ p * h) := by ring
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (h • stageDefect M G β y n) i).trans hbd
      calc |Y i 0 - z1 i 0|
          ≤ |h * ∑ j : Fin s, M.A σ i j * (f (Y j) 0 - f (z1 j) 0)| +
              |h ^ 2 * ∑ j : Fin s, M.Abar σ i j * (g (Y j) 0 - g (z1 j) 0)| +
              |∑ j : Fin r, M.U σ i j * (yIn j 0 - z2n j 0)| +
              |(h • stageDefect M G β y n) i| := by
            rw [hdiff_eq]
            have h1 := abs_sub (h * ∑ j : Fin s, M.A σ i j * (f (Y j) 0 - f (z1 j) 0) +
              h ^ 2 * ∑ j : Fin s, M.Abar σ i j * (g (Y j) 0 - g (z1 j) 0) +
              ∑ j : Fin r, M.U σ i j * (yIn j 0 - z2n j 0)) ((h • stageDefect M G β y n) i)
            have h2 := abs_add_le (h * ∑ j : Fin s, M.A σ i j * (f (Y j) 0 - f (z1 j) 0) +
              h ^ 2 * ∑ j : Fin s, M.Abar σ i j * (g (Y j) 0 - g (z1 j) 0))
              (∑ j : Fin r, M.U σ i j * (yIn j 0 - z2n j 0))
            have h3 := abs_add_le (h * ∑ j : Fin s, M.A σ i j * (f (Y j) 0 - f (z1 j) 0))
              (h ^ 2 * ∑ j : Fin s, M.Abar σ i j * (g (Y j) 0 - g (z1 j) 0))
            linarith
        _ ≤ (h * Lf * (∑ j : Fin s, |M.A σ i j|) +
              h ^ 2 * Lg * (∑ j : Fin s, |M.Abar σ i j|)) * ‖Y - z1‖ +
              (Urow * Kin + C) * h ^ (p + 1) := by
            linarith [hA_term, hAbar_term, hU_term, hdef_bd]
        _ ≤ (1 / 2) * ‖Y - z1‖ + (Urow * Kin + C) * h ^ (p + 1) := by
            gcongr; exact hsmall i
    have hY_half : ‖Y - z1‖ ≤ (1 / 2) * ‖Y - z1‖ + (Urow * Kin + C) * h ^ (p + 1) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; exact hcomp_bd i
    have hY_norm : ‖Y - z1‖ ≤ Kstage * h ^ (p + 1) := by
      dsimp only [Kstage]; linarith
    simpa [hσ] using hY_norm
  obtain ⟨Kout, hKout, hout_norm⟩ := output_order_from_stage_order M β x₀ σ f hf hLf0 hLg0 hLf hLg
    hode hKin hKstage hCpos.le (fun G n hx hσ hh1 ↦ (hdef G n hx hσ hh1).2)
  refine ⟨Kstage, Kout, hKstage, hKout, fun G n yIn Y yOut hx hσ hh1 hsmall hY hyOut hin ↦ ?_⟩
  have hYs := hY_bound G n yIn Y hx hσ hh1 hsmall hY hin
  exact ⟨hYs, hout_norm G n yIn Y yOut hx hσ hh1 hyOut hin hYs⟩

/-! ### Necessity of the Order Conditions (`Theorem `) -/

private noncomputable def monomialTest (μ : ℕ) (x₀ : ℝ) : ℝ → ℝ :=
  fun x ↦ (x - x₀) ^ μ / (μ.factorial : ℝ)

private lemma contDiff_monomialTest (μ : ℕ) (x₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (monomialTest μ x₀) :=
  (((contDiff_id.sub contDiff_const).pow μ).div_const _)

private lemma deriv_monomialTest_zero (x₀ : ℝ) :
    deriv (monomialTest 0 x₀) = fun _ ↦ 0 := by
  ext x
  have hconst : monomialTest 0 x₀ = fun _ ↦ (1 : ℝ) := by
    ext t; simp [monomialTest]
  rw [hconst, deriv_const']

private lemma deriv_monomialTest_succ (m : ℕ) (x₀ : ℝ) :
    deriv (monomialTest (m + 1) x₀) = monomialTest m x₀ := by
  ext x
  have hsub : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x := by
    simpa using (hasDerivAt_id x).sub_const x₀
  have hd : HasDerivAt (monomialTest (m + 1) x₀)
      (((m + 1 : ℝ) * (x - x₀) ^ m * 1) / ((m + 1).factorial : ℝ)) x := by
    unfold monomialTest
    simpa using (hsub.pow (m + 1)).div_const (((m + 1).factorial : ℝ))
  rw [hd.deriv]
  simp only [monomialTest, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hm, hf]

private lemma iteratedDeriv_zero_fun (k : ℕ) :
    iteratedDeriv k (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x; exact deriv_const x 0

private lemma iteratedDeriv_monomialTest (k m : ℕ) (x₀ : ℝ) :
    iteratedDeriv k (monomialTest m x₀) =
      if k ≤ m then monomialTest (m - k) x₀ else fun _ ↦ 0 := by
  induction k generalizing m with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ']
    cases m with
    | zero =>
      rw [deriv_monomialTest_zero, iteratedDeriv_zero_fun]
      simp
    | succ m =>
      rw [deriv_monomialTest_succ, ih m]
      by_cases hkm : k ≤ m
      · have h1 : k + 1 ≤ m + 1 := Nat.succ_le_succ hkm
        rw [ite_eq_left hkm, ite_eq_left h1, Nat.succ_sub_succ]
      · have h1 : ¬ k + 1 ≤ m + 1 := fun h ↦ hkm (Nat.le_of_succ_le_succ h)
        rw [ite_eq_right hkm, ite_eq_right h1]

private lemma iteratedDeriv_monomialTest_self (k m : ℕ) (x₀ : ℝ) :
    iteratedDeriv k (monomialTest m x₀) x₀ = if k = m then 1 else 0 := by
  rw [iteratedDeriv_monomialTest]
  by_cases hkm : k = m
  · subst hkm; simp [monomialTest]
  · rw [ite_eq_right hkm]
    split_ifs with hle
    · simp [monomialTest, zero_pow (by omega : m - k ≠ 0)]
    · rfl

private lemma taylorWithinEval_monomialTest_eq_self (m p : ℕ) (hmp : m ≤ p) (x₀ x : ℝ) :
    taylorWithinEval (monomialTest m x₀) p Set.univ x₀ x = monomialTest m x₀ x := by
  rw [taylorWithinEval_univ_eq_sum]
  simp_rw [iteratedDeriv_monomialTest_self]
  rw [Finset.sum_eq_single m]
  · simp [monomialTest]
  · intro k _ hk; simp [hk]
  · intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hmp)))

private noncomputable def ratioGridStep {ρ : ℕ} (σ : Fin ρ → ℝ) (h : ℝ) (k : ℤ) : ℝ :=
  if _ : k < 0 then
    if hi : (-k - 1).toNat < ρ then σ ⟨(-k - 1).toNat, hi⟩ * h else h
  else h

private lemma ratioGridStep_pos {ρ : ℕ} {σ : Fin ρ → ℝ} (hσ : ∀ i : Fin ρ, 0 < σ i)
    {h : ℝ} (hh : 0 < h) (k : ℤ) : 0 < ratioGridStep σ h k := by
  unfold ratioGridStep
  split_ifs with _ hi
  · exact mul_pos (hσ _) hh
  · exact hh
  · exact hh

private noncomputable def ratioGridPoint {ρ : ℕ} (σ : Fin ρ → ℝ) (h : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then ∑ j ∈ Finset.range k.toNat, ratioGridStep σ h j
  else -∑ j ∈ Finset.range (-k).toNat, ratioGridStep σ h (-((j : ℤ) + 1))

private lemma ratioGridPoint_succ_sub {ρ : ℕ} (σ : Fin ρ → ℝ) (h : ℝ) (k : ℤ) :
    ratioGridPoint σ h (k + 1) - ratioGridPoint σ h k = ratioGridStep σ h k := by
  unfold ratioGridPoint
  by_cases hk : 0 ≤ k
  · have hk1 : 0 ≤ k + 1 := by omega
    rw [ite_eq_left hk1, ite_eq_left hk]
    have hnat : (k + 1).toNat = k.toNat + 1 := by omega
    rw [hnat, Finset.sum_range_succ, Int.toNat_of_nonneg hk]; ring
  · by_cases hk1 : k = -1
    · subst hk1; simp [ratioGridStep]
    · have hk1_neg : ¬ 0 ≤ k + 1 := by omega
      rw [ite_eq_right hk1_neg, ite_eq_right hk]
      have hnat : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      rw [hnat, Finset.sum_range_succ]
      have hidx : -((((-(k + 1)).toNat : ℕ) : ℤ) + 1) = k := by omega
      rw [hidx]; ring

private noncomputable def gridOfRatioAt {ρ : ℕ} (x₀ : ℝ) (σ : Fin ρ → ℝ) (h : ℝ) (hh : 0 < h)
    (hσ : ∀ i : Fin ρ, 0 < σ i) : NonuniformGrid where
  point k := x₀ + ratioGridPoint σ h k
  strictMono := strictMono_int_of_lt_succ fun k ↦ by
    have hdiff := ratioGridPoint_succ_sub σ h k
    linarith [ratioGridStep_pos hσ hh k]

private lemma gridOfRatioAt_point_zero {ρ : ℕ} (x₀ : ℝ) (σ : Fin ρ → ℝ) (h : ℝ) (hh : 0 < h)
    (hσ : ∀ i : Fin ρ, 0 < σ i) :
    (gridOfRatioAt x₀ σ h hh hσ).point 0 = x₀ := by
  change x₀ + ratioGridPoint σ h 0 = x₀
  simp [ratioGridPoint]

private lemma ratioGridStep_neg_succ {ρ : ℕ} (σ : Fin ρ → ℝ) (h : ℝ) (i : Fin ρ) :
    ratioGridStep σ h (-((i : ℤ) + 1)) = σ i * h := by
  unfold ratioGridStep
  split_ifs with h1 h2
  · have hnat : (-(-((i : ℤ) + 1)) - 1).toNat = (i : ℕ) := by omega
    congr 2; exact Fin.ext hnat
  · exfalso; exact h2 (by omega)
  · exfalso; exact h1 (by omega)

private lemma gridOfRatioAt_stepSize_zero {ρ : ℕ} (x₀ : ℝ) (σ : Fin ρ → ℝ) (h : ℝ) (hh : 0 < h)
    (hσ : ∀ i : Fin ρ, 0 < σ i) :
    (gridOfRatioAt x₀ σ h hh hσ).stepSize 0 = h := by
  rw [NonuniformGrid.stepSize_def]
  change (x₀ + ratioGridPoint σ h (0 + 1)) - (x₀ + ratioGridPoint σ h 0) = h
  have hr := ratioGridPoint_succ_sub σ h 0
  have hstep : ratioGridStep σ h 0 = h := by simp [ratioGridStep]
  linarith

private lemma gridOfRatioAt_stepRatioVec_zero {ρ : ℕ} (x₀ : ℝ) (σ : Fin ρ → ℝ) (h : ℝ)
    (hh : 0 < h) (hσ : ∀ i : Fin ρ, 0 < σ i) :
    (gridOfRatioAt x₀ σ h hh hσ).stepRatioVec ρ 0 = σ := by
  ext i
  rw [NonuniformGrid.stepRatioVec_apply, NonuniformGrid.stepRatio_def,
    gridOfRatioAt_stepSize_zero, NonuniformGrid.stepSize_def]
  change ((x₀ + ratioGridPoint σ h (0 - ((i : ℕ) + 1 : ℕ) + 1)) -
      (x₀ + ratioGridPoint σ h (0 - ((i : ℕ) + 1 : ℕ)))) / h = σ i
  have hsub : (x₀ + ratioGridPoint σ h (0 - ((i : ℕ) + 1 : ℕ) + 1)) -
      (x₀ + ratioGridPoint σ h (0 - ((i : ℕ) + 1 : ℕ))) =
      ratioGridPoint σ h (-((i : ℤ) + 1) + 1) - ratioGridPoint σ h (-((i : ℤ) + 1)) := by
    have h1 : (0 : ℤ) - (((i : ℕ) + 1 : ℕ) : ℤ) + 1 = -((i : ℤ) + 1) + 1 := by omega
    have h2 : (0 : ℤ) - (((i : ℕ) + 1 : ℕ) : ℤ) = -((i : ℤ) + 1) := by omega
    rw [h1, h2]
    ring
  rw [hsub, ratioGridPoint_succ_sub, ratioGridStep_neg_succ, mul_div_cancel_right₀ _ hh.ne']

private lemma monomialTest_taylor_rem_zero {μ p : ℕ} (hμp : μ ≤ p) (x₀ z : ℝ) :
    monomialTest μ x₀ z - taylorWithinEval (monomialTest μ x₀) p Set.univ x₀ z = 0 ∧
    deriv (monomialTest μ x₀) z - stageDerivTaylor (monomialTest μ x₀) p x₀ z = 0 ∧
    iteratedDeriv 2 (monomialTest μ x₀) z -
      stageSecondDerivTaylor (monomialTest μ x₀) p x₀ z = 0 := by
  refine ⟨by rw [taylorWithinEval_monomialTest_eq_self μ p hμp x₀ z, sub_self], ?_, ?_⟩
  · rw [stageDerivTaylor_def]
    cases p with
    | zero => obtain rfl := Nat.le_zero.mp hμp; simp [deriv_monomialTest_zero]
    | succ m =>
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      cases μ with
      | zero =>
        rw [deriv_monomialTest_zero]
        simp [taylorWithinEval_univ_eq_sum]
      | succ k =>
        rw [deriv_monomialTest_succ,
          taylorWithinEval_monomialTest_eq_self k m (Nat.succ_le_succ_iff.mp hμp) x₀ z, sub_self]
  · rw [stageSecondDerivTaylor_def]
    have h2 : iteratedDeriv 2 (monomialTest μ x₀) = deriv (deriv (monomialTest μ x₀)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    cases p with
    | zero => obtain rfl := Nat.le_zero.mp hμp; simp [deriv_monomialTest_zero]
    | succ p' =>
      cases p' with
      | zero =>
        rw [ite_eq_left (by omega), sub_zero]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hμp with rfl | rfl
        · rw [deriv_monomialTest_zero]; simp
        · rw [deriv_monomialTest_succ, deriv_monomialTest_zero]
      | succ m =>
        rw [ite_eq_right (by omega), show m + 1 + 1 - 2 = m from rfl]
        cases μ with
        | zero =>
          rw [deriv_monomialTest_zero]
          simp [taylorWithinEval_univ_eq_sum]
        | succ μ' =>
          rw [deriv_monomialTest_succ]
          cases μ' with
          | zero =>
            rw [deriv_monomialTest_zero]
            simp [taylorWithinEval_univ_eq_sum]
          | succ k =>
            rw [deriv_monomialTest_succ,
              taylorWithinEval_monomialTest_eq_self k m
                (Nat.succ_le_succ_iff.mp (Nat.succ_le_succ_iff.mp hμp)) x₀ z, sub_self]

/-- Necessity direction of `Theorem ` (`main.tex:452-458`): if at a fixed base
point $x_0$ and positive stepsize-ratio vector $\sigma \in \mathbb{R}_{>0}^\rho$, every $C^\infty$
function $y$ satisfies $d_1(x_{n+1}) = O(h_n^p)$ and $d_2(x_{n+1}) = O(h_n^p)$ as $h_n \to 0^+$
over nonuniform grids with $x_n = x_0$ and ratio $\sigma$, then
$C_\mu(\sigma) = \widehat{C}_\mu(\sigma) = 0$ for all $\mu = 0, \dots, p$. -/
theorem thm_OC_necessary {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (x₀ : ℝ) {σ : Fin ρ → ℝ}
    (hσ : ∀ i : Fin ρ, 0 < σ i) (p : ℕ)
    (hasymp : ∀ y : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) y →
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
        ∀ (G : NonuniformGrid) (n : ℤ),
          G.point n = x₀ → G.stepRatioVec ρ n = σ → G.stepSize n < δ →
            ‖stageDefect M G β y n‖ ≤ C * G.stepSize n ^ p ∧
              ‖outputDefect M G β y n‖ ≤ C * G.stepSize n ^ p) :
    ∀ μ : Fin (p + 1),
      stageOrderErrorVec M β σ μ = 0 ∧ outputOrderErrorVec M β σ μ = 0 := by
  intro ⟨μ, hμ⟩
  have hμp : μ ≤ p := Nat.lt_succ_iff.mp hμ
  let y := monomialTest μ x₀
  obtain ⟨C, δ, hC, hδ, hbd⟩ := hasymp y (contDiff_monomialTest μ x₀)
  have hrem := fun z ↦ monomialTest_taylor_rem_zero hμp x₀ z
  have hexact : ∀ (h : ℝ) (hh : 0 < h),
      (h • stageDefect M (gridOfRatioAt x₀ σ h hh hσ) β y 0 =
        (h ^ μ) • stageOrderErrorVec M β σ μ) ∧
      (h • outputDefect M (gridOfRatioAt x₀ σ h hh hσ) β y 0 =
        (h ^ μ) • outputOrderErrorVec M β σ μ) := by
    intro h hh
    let G := gridOfRatioAt x₀ σ h hh hσ
    have hG0 : G.point 0 = x₀ := gridOfRatioAt_point_zero x₀ σ h hh hσ
    have hGh : G.stepSize 0 = h := gridOfRatioAt_stepSize_zero x₀ σ h hh hσ
    have hGσ : G.stepRatioVec ρ 0 = σ := gridOfRatioAt_stepRatioVec_zero x₀ σ h hh hσ
    have h1 : ∀ z, y z - taylorWithinEval y p Set.univ x₀ z = 0 := fun z ↦ (hrem z).1
    have h2 : ∀ z, deriv y z - stageDerivTaylor y p x₀ z = 0 := fun z ↦ (hrem z).2.1
    have h3 : ∀ z, iteratedDeriv 2 y z - stageSecondDerivTaylor y p x₀ z = 0 :=
      fun z ↦ (hrem z).2.2
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hi := stageDefect_taylor_decomp M G β y p 0 i
      dsimp only at hi; rw [hG0] at hi
      simp_rw [h1, h2, h3] at hi
      simp only [mul_zero, Finset.sum_const_zero, sub_zero] at hi
      have heq := sub_eq_zero.mp hi; rw [hGh, hGσ] at heq
      rw [heq, Finset.sum_eq_single μ]
      · simp [y, iteratedDeriv_monomialTest_self]
      · intro k _ hk; simp [y, iteratedDeriv_monomialTest_self, hk]
      · intro hm; exact False.elim (hm (Finset.mem_range.mpr hμ))
    · have hi := outputDefect_taylor_decomp M G β y p 0 i
      dsimp only at hi; rw [hG0] at hi
      simp_rw [h1, h2, h3] at hi
      simp only [mul_zero, Finset.sum_const_zero, sub_zero] at hi
      have heq := sub_eq_zero.mp hi; rw [hGh, hGσ] at heq
      rw [heq, Finset.sum_eq_single μ]
      · simp [y, iteratedDeriv_monomialTest_self]
      · intro k _ hk; simp [y, iteratedDeriv_monomialTest_self, hk]
      · intro hm; exact False.elim (hm (Finset.mem_range.mpr hμ))
  have hnorm_le : ∀ (h : ℝ) (hh : 0 < h), h < δ →
      ‖stageOrderErrorVec M β σ μ‖ ≤ C * h ^ (p + 1 - μ) ∧
        ‖outputOrderErrorVec M β σ μ‖ ≤ C * h ^ (p + 1 - μ) := by
    intro h hh hlt
    let G := gridOfRatioAt x₀ σ h hh hσ
    obtain ⟨he₁, he₂⟩ := hexact h hh
    have hb := hbd G 0 (gridOfRatioAt_point_zero x₀ σ h hh hσ)
      (gridOfRatioAt_stepRatioVec_zero x₀ σ h hh hσ)
      ((gridOfRatioAt_stepSize_zero x₀ σ h hh hσ).symm ▸ hlt)
    rw [gridOfRatioAt_stepSize_zero] at hb
    obtain ⟨hb₁, hb₂⟩ := hb
    have hn₁ : h ^ μ * ‖stageOrderErrorVec M β σ μ‖ ≤ C * h ^ (p + 1) := by
      calc h ^ μ * ‖stageOrderErrorVec M β σ μ‖
          = ‖(h ^ μ) • stageOrderErrorVec M β σ μ‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hh _)]
        _ = ‖h • stageDefect M G β y 0‖ := by rw [← he₁]
        _ = h * ‖stageDefect M G β y 0‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
        _ ≤ h * (C * h ^ p) := mul_le_mul_of_nonneg_left hb₁ hh.le
        _ = C * h ^ (p + 1) := by rw [pow_succ']; ring
    have hn₂ : h ^ μ * ‖outputOrderErrorVec M β σ μ‖ ≤ C * h ^ (p + 1) := by
      calc h ^ μ * ‖outputOrderErrorVec M β σ μ‖
          = ‖(h ^ μ) • outputOrderErrorVec M β σ μ‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hh _)]
        _ = ‖h • outputDefect M G β y 0‖ := by rw [← he₂]
        _ = h * ‖outputDefect M G β y 0‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
        _ ≤ h * (C * h ^ p) := mul_le_mul_of_nonneg_left hb₂ hh.le
        _ = C * h ^ (p + 1) := by rw [pow_succ']; ring
    have hpow_split : h ^ (p + 1) = h ^ μ * h ^ (p + 1 - μ) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split, mul_left_comm] at hn₁ hn₂
    exact ⟨le_of_mul_le_mul_left hn₁ (pow_pos hh _), le_of_mul_le_mul_left hn₂ (pow_pos hh _)⟩
  have hzero_of_bound : ∀ {k : ℕ} (v : Fin k → ℝ),
      (∀ (h : ℝ) (hh : 0 < h), h < δ → ‖v‖ ≤ C * h ^ (p + 1 - μ)) → v = 0 := by
    intro k v hv
    rw [← norm_le_zero_iff]; by_contra hpos; push Not at hpos
    have hexp : 1 ≤ p + 1 - μ := by omega
    let h := min (δ / 2) (min (1 / 2) (‖v‖ / (2 * C)))
    have hh : 0 < h := by positivity
    have hh_lt_δ : h < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hh_le_one : h ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
    have hh_le_v : h ≤ ‖v‖ / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
    have hpow_le : h ^ (p + 1 - μ) ≤ h ^ 1 := pow_le_pow_of_le_one hh.le hh_le_one hexp
    have h1 := hv h hh hh_lt_δ
    have h2 : C * h ^ (p + 1 - μ) ≤ ‖v‖ / 2 := by
      calc C * h ^ (p + 1 - μ) ≤ C * h := by simpa using mul_le_mul_of_nonneg_left hpow_le hC.le
        _ ≤ C * (‖v‖ / (2 * C)) := mul_le_mul_of_nonneg_left hh_le_v hC.le
        _ = ‖v‖ / 2 := by field_simp [hC.ne']
    linarith
  exact ⟨hzero_of_bound _ fun h hh hlt ↦ (hnorm_le h hh hlt).1,
    hzero_of_bound _ fun h hh hlt ↦ (hnorm_le h hh hlt).2⟩

/-! ### Local Truncation Error (`Theorem `, `main.tex:525-577`) -/

namespace VSSDIMSIM

/-- `Theorem ` (`main.tex:525-577`): for a VS SDIMSIM satisfying the order-$p$ and
stage-order-$q = p$ conditions `\eqref{OC.Matrix}` at $\sigma$, the local truncation error
$lte(x_{n+1}) = h_n d_2(x_{n+1})$ satisfies
$lte(x_{n+1}) = \phi_p(\sigma) h_n^{p+1} y^{(p+1)}(x_0) + O(h_n^{p+2})$ uniformly over all
nonuniform grids $G$ and indices $n$ with $G.\mathrm{point}\,n = x_0$,
$G.\mathrm{stepRatioVec}\,\rho\,n = \sigma$, and $G.\mathrm{stepSize}\,n \le 1$. -/
theorem thm_LTE {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (x₀ : ℝ) (σ : Fin ρ → ℝ) {y : ℝ → ℝ} {p : ℕ}
    (hy : ContDiff ℝ (p + 2) y)
    (hoc : M.SatisfiesOrderConditions p β σ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (G : NonuniformGrid) (n : ℤ),
        G.point n = x₀ → G.stepRatioVec ρ n = σ → G.stepSize n ≤ 1 →
          ‖G.stepSize n • outputDefect M G β y n -
            iteratedDeriv (p + 1) y x₀ •
              (G.stepSize n ^ (p + 1) • M.lteCoeff p β σ)‖ ≤
            K * G.stepSize n ^ (p + 2) := by
  have hy' : ContDiff ℝ (max 2 ((p + 1 : ℕ) + 1)) y := by
    refine hy.of_le (max_le le_add_self ?_)
    push_cast
    rw [add_assoc]
    norm_num
  obtain ⟨K, hK, hbd⟩ := outputDefect_taylor_bound_uniform M β x₀ σ (p := p + 1) hy'
  have hoc_vec := (M.cor_OC_Matrix p β σ).mp hoc
  refine ⟨K, hK, fun G n hx hσ hh1 ↦ ?_⟩
  have hbd_n := hbd G n hx hσ hh1
  have hsum : (∑ μ ∈ Finset.range ((p + 1) + 1), (G.stepSize n) ^ μ •
      (iteratedDeriv μ y x₀ • outputOrderErrorVec M β σ μ)) =
      iteratedDeriv (p + 1) y x₀ •
        (G.stepSize n ^ (p + 1) • M.lteCoeff p β σ) := by
    rw [Finset.sum_range_succ]
    have hprev : (∑ μ ∈ Finset.range (p + 1), (G.stepSize n) ^ μ •
        (iteratedDeriv μ y x₀ • outputOrderErrorVec M β σ μ)) = 0 :=
      Finset.sum_eq_zero fun μ hμ ↦ by
        rw [(hoc_vec ⟨μ, Finset.mem_range.mp hμ⟩).2, smul_zero, smul_zero]
    rw [hprev, zero_add, lteCoeff_eq_outputOrderErrorVec_succ, smul_comm]
  rw [hsum] at hbd_n
  exact hbd_n

end VSSDIMSIM

end Papers.arxiv_2105_05668
