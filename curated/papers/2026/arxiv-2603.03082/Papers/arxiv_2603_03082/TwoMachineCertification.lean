module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Maxwell Fitzsimmons, Jun
   Liu, "Safe and Robust Domains of Attraction for Discrete-Time Systems: A Set-Based
   Characterization and Certifiable Neural Network Estimation", arXiv:2603.03082 (v1),
   https://arxiv.org/abs/2603.03082v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03082.BenchmarkSystems
public import Papers.arxiv_2603_03082.EllipsoidalROA
public import Papers.arxiv_2603_03082.Verification

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Machine Power System Origin Linearization, Stein Certification, and Neural ROA

This module builds on `BenchmarkSystems` to formalize origin linearization, polytopic Stein
certification, initial ellipsoidal ROA thresholds, a concrete 2-neuron one-hidden-layer
`TauCeti.Neuromanifold.MLPSpec` neural Lyapunov candidate, and the full end-to-end joint
intended-domain certification on the perturbed two-machine power system `twoMachineDynamics`
(`\label{sec:TwoMachine}`, Section VII.B of Serry, Fitzsimmons, and Liu, `arXiv:2603.03082v1`)
in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_03082.twoMachineJacobianMatrix`, `hasFDerivAt_twoMachineDynamics_zero`,
  `jacobianAtOrigin_twoMachineDynamics`, `twoMachineVertex`,
  `jacobianAtOrigin_twoMachineDynamics_mem_convexHull`: exact origin Fréchet derivative and
  polytopic vertex enclosure for `twoMachineDynamics`.
- `Papers.arxiv_2603_03082.twoMachineP`, `posDef_twoMachineP`, `posDef_twoMachineStein`,
  `nonlinearRemainder_twoMachine_bound`, `twoMachineInnerBox_subset`,
  `zero_mem_interior_twoMachineInnerBox`, `twoMachineAlpha`, `isAdmissibleAlpha_twoMachineAlpha`,
  `twoMachineEpsilon`, `twoMachineE2`, `twoMachineC1`, `twoMachineC1_pos_and_nonempty_ne_zero`:
  common quadratic Lyapunov matrix, polytopic Stein feasibility, quadratic remainder bound, and
  positive initial sublevel ROA threshold.
- `Papers.arxiv_2603_03082.twoMachineMLP`, `twoMachineMLPParams`, `twoMachineNN`,
  `twoMachineNN_eq`, `continuous_twoMachineNN`: 2-neuron `TauCeti.Neuromanifold.MLPSpec` neural
  Lyapunov candidate over `euclidHyperRectEmbedding` realizing `quadLyapunov twoMachineP`.
- `Papers.arxiv_2603_03082.twoMachine_joint_certification`: simultaneous instantiation of
  initial ellipsoidal ROA, uniform local $\ell_2$ stability, DOA/DOUA equivalence and openness,
  Kruzhkov value function and Zubov functional equations, and quadratic/neural sublevel verification
  on `twoMachineDynamics`.

## Source correspondence

- `\label{sec:TwoMachine}` (`ArxiV.tex:1782-1814`),
  `\label{sec:enlarge_neural}`: `twoMachineJacobianMatrix`, `twoMachineP`, `posDef_twoMachineStein`,
  `twoMachineC1`, `twoMachineMLP`, `twoMachineNN`, `twoMachine_joint_certification`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Pointwise Topology Matrix MatrixOrder

namespace Papers.arxiv_2603_03082

/-! ### Analytical Taylor and Positivity Helpers -/

section Helpers

private lemma sin_taylor_bound (a t : ℝ) :
    |Real.sin (a + t) - Real.sin a - Real.cos a * t| ≤ t ^ 2 / 2 := by
  let r : ℝ → ℝ := fun s ↦ Real.sin (a + s) - Real.sin a - Real.cos a * s
  let g₁ : ℝ → ℝ := fun s ↦ r s - s ^ 2 / 2
  let g₂ : ℝ → ℝ := fun s ↦ r s + s ^ 2 / 2
  have hr : ∀ s : ℝ, HasDerivAt r (Real.cos (a + s) - Real.cos a) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.sin (a + u)) (Real.cos (a + s) * 1) s :=
      (Real.hasDerivAt_sin (a + s)).comp s ((hasDerivAt_id s).const_add a)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.cos a * u) (Real.cos a * 1) s :=
      (hasDerivAt_id s).const_mul (Real.cos a)
    convert (h1.sub_const (Real.sin a)).sub h2 <;> ring
  have hsq : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := fun s ↦
    (((hasDerivAt_id s).pow 2).div_const 2).congr_deriv (by simp)
  have hg₁ : ∀ s : ℝ, HasDerivAt g₁ (Real.cos (a + s) - Real.cos a - s) s :=
    fun s ↦ (hr s).sub (hsq s)
  have hg₂ : ∀ s : ℝ, HasDerivAt g₂ (Real.cos (a + s) - Real.cos a + s) s :=
    fun s ↦ (hr s).add (hsq s)
  have hcos : ∀ s : ℝ, |Real.cos (a + s) - Real.cos a| ≤ |s| := fun s ↦ by
    simpa only [add_sub_cancel_left] using Real.abs_cos_sub_cos_le (a + s) a
  have hg₁_anti : AntitoneOn g₁ (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun s _ ↦ (hg₁ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg₁ s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hg₁ s).deriv]
      have h := hcos s
      rw [abs_of_nonneg (interior_subset hs : (0 : ℝ) ≤ s)] at h
      linarith [(abs_le.mp h).2]
  have hg₁_mono : MonotoneOn g₁ (Set.Iic 0) := monotoneOn_of_deriv_nonneg (convex_Iic 0)
    (fun s _ ↦ (hg₁ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg₁ s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hg₁ s).deriv]
      have h := hcos s
      rw [abs_of_nonpos (interior_subset hs : s ≤ 0)] at h
      linarith [(abs_le.mp h).1]
  have hg₂_mono : MonotoneOn g₂ (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ ↦ (hg₂ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg₂ s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hg₂ s).deriv]
      have h := hcos s
      rw [abs_of_nonneg (interior_subset hs : (0 : ℝ) ≤ s)] at h
      linarith [(abs_le.mp h).1]
  have hg₂_anti : AntitoneOn g₂ (Set.Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
    (fun s _ ↦ (hg₂ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg₂ s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hg₂ s).deriv]
      have h := hcos s
      rw [abs_of_nonpos (interior_subset hs : s ≤ 0)] at h
      linarith [(abs_le.mp h).2]
  have hg₁0 : g₁ 0 = 0 := by simp [g₁, r]
  have hg₂0 : g₂ 0 = 0 := by simp [g₂, r]
  rcases le_total 0 t with ht | ht
  · have h1 : g₁ t ≤ g₁ 0 := hg₁_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    have h2 : g₂ 0 ≤ g₂ t := hg₂_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    exact abs_le.mpr ⟨by dsimp [g₂, r] at h2; linarith, by dsimp [g₁, r] at h1; linarith⟩
  · have h1 : g₁ t ≤ g₁ 0 := hg₁_mono (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht
    have h2 : g₂ 0 ≤ g₂ t := hg₂_anti (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht
    exact abs_le.mpr ⟨by dsimp [g₂, r] at h2; linarith, by dsimp [g₁, r] at h1; linarith⟩

private lemma posDef_fin_two {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (Matrix.of ![![a, b], ![b, c]]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (Matrix.of ![![a, b], ![b, c]]) *ᵥ x =
      a * (x 0 + (b / a) * x 1) ^ 2 + ((a * c - b ^ 2) / a) * (x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [ha.ne']; ring
  rw [hquad]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    have h1 : 0 < a * (x 0 + (b / a) * x 1) ^ 2 := by
      rw [hx1, mul_zero, add_zero]; exact mul_pos ha (sq_pos_of_ne_zero hx0)
    linarith [mul_nonneg (div_nonneg hdet.le ha.le) (sq_nonneg (x 1))]
  · have h2 : 0 < ((a * c - b ^ 2) / a) * (x 1) ^ 2 :=
      mul_pos (div_pos hdet ha) (sq_pos_of_ne_zero hx1)
    linarith [mul_nonneg ha.le (sq_nonneg (x 0 + (b / a) * x 1))]

private lemma continuous_quadLyapunov {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (quadLyapunov P) := by
  rw [show quadLyapunov P = fun x ↦ inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) P x)
    from funext (quadLyapunov_def P)]
  fun_prop

end Helpers

/-! ### Origin Linearization, Polytopic Stein Feasibility, and Thresholds -/

section OriginLinearizationAndStein

/-- Closed-form Jacobian matrix $D_x f(0, w)$ of `twoMachineDynamics` at the origin. -/
def twoMachineJacobianMatrix (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, (1 / 5 : ℝ)], ![-(1 / 10 : ℝ), 1 - (1 / 5 : ℝ) * w]]

theorem twoMachineJacobianMatrix_def (w : ℝ) :
    twoMachineJacobianMatrix w =
      Matrix.of ![![1, (1 / 5 : ℝ)], ![-(1 / 10 : ℝ), 1 - (1 / 5 : ℝ) * w]] := by rfl

private lemma twoMachine_taylor_diff (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    (twoMachineDynamics (x, w) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (twoMachineJacobianMatrix w) x).ofLp 0 = 0 ∧
      (twoMachineDynamics (x, w) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (twoMachineJacobianMatrix w) x).ofLp 1 =
        -(1 / 5 : ℝ) *
          (Real.sin (x.ofLp 0 + Real.pi / 3) - Real.sin (Real.pi / 3) -
            Real.cos (Real.pi / 3) * x.ofLp 0) := by
  constructor
  · simp only [PiLp.sub_apply, twoMachineDynamics_ofLp_zero, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoMachineJacobianMatrix_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [PiLp.sub_apply, twoMachineDynamics_ofLp_one, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoMachineJacobianMatrix_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_div_three]
    ring

/-- Exact Fréchet derivative of `x ↦ twoMachineDynamics (x, w)` at the origin. -/
theorem hasFDerivAt_twoMachineDynamics_zero (w : ℝ) :
    HasFDerivAt (fun x ↦ twoMachineDynamics (x, w))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (twoMachineJacobianMatrix w)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds 0 (by positivity : 0 < 10 * c)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [zero_add, twoMachineDynamics_zero_left w, sub_zero]
  obtain ⟨h0, h1⟩ := twoMachine_taylor_diff x w
  have hnorm_eq :
      ‖twoMachineDynamics (x, w) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (twoMachineJacobianMatrix w) x‖ =
        |(twoMachineDynamics (x, w) -
            Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
              (twoMachineJacobianMatrix w) x).ofLp 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0]
    simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hsin := sin_taylor_bound (Real.pi / 3) (x.ofLp 0)
  rw [add_comm (Real.pi / 3)] at hsin
  have hx0 : (x.ofLp 0) ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x 0) 2
  have hbound :
      |(twoMachineDynamics (x, w) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (twoMachineJacobianMatrix w) x).ofLp 1| ≤
        (1 / 10 : ℝ) * ‖x‖ ^ 2 := by
    rw [h1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
    nlinarith
  rw [hnorm_eq]
  exact hbound.trans (by nlinarith [norm_nonneg x])

/-- Exact origin Jacobian formula `jacobianAtOrigin twoMachineDynamics w`. -/
theorem jacobianAtOrigin_twoMachineDynamics (w : ℝ) :
    jacobianAtOrigin twoMachineDynamics w = twoMachineJacobianMatrix w := by
  rw [jacobianAtOrigin_def, (hasFDerivAt_twoMachineDynamics_zero w).fderiv]
  exact StarAlgEquiv.symm_apply_apply (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)) _

/-- Polytopic Jacobian vertex matrices at $w = 1/4$ and $w = 3/4$. -/
def twoMachineVertex : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![1, (1 / 5 : ℝ)], ![-(1 / 10 : ℝ), (19 / 20 : ℝ)]]
  | 1 => Matrix.of ![![1, (1 / 5 : ℝ)], ![-(1 / 10 : ℝ), (17 / 20 : ℝ)]]

theorem twoMachineVertex_zero :
    twoMachineVertex 0 = Matrix.of ![![1, (1 / 5 : ℝ)], ![-(1 / 10 : ℝ), (19 / 20 : ℝ)]] := by
  rfl

theorem twoMachineVertex_one :
    twoMachineVertex 1 = Matrix.of ![![1, (1 / 5 : ℝ)], ![-(1 / 10 : ℝ), (17 / 20 : ℝ)]] := by
  rfl

private lemma twoMachineJacobian_convexCombo (w : ℝ) :
    (1 - 2 * (w - 1 / 4)) • twoMachineVertex 0 + (2 * (w - 1 / 4)) • twoMachineVertex 1 =
      jacobianAtOrigin twoMachineDynamics w := by
  rw [jacobianAtOrigin_twoMachineDynamics, twoMachineJacobianMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoMachineVertex_zero, twoMachineVertex_one] <;> ring

/-- Convex-hull inclusion $D_x f(0, w) \in \mathrm{conv}\{A_0, A_1\}$ for all $w \in [1/4, 3/4]$.
-/
theorem jacobianAtOrigin_twoMachineDynamics_mem_convexHull :
    ∀ w ∈ twoMachineDisturbance,
      jacobianAtOrigin twoMachineDynamics w ∈ convexHull ℝ (Set.range twoMachineVertex) := by
  intro w hw
  rw [mem_twoMachineDisturbance] at hw
  let t : ℝ := 2 * (w - 1 / 4)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t]; linarith [hw.1], by dsimp [t]; linarith [hw.2]⟩
  have hsub : (1 - t) • twoMachineVertex 0 + t • twoMachineVertex 1 =
      twoMachineVertex 0 + t • (twoMachineVertex 1 - twoMachineVertex 0) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [← twoMachineJacobian_convexCombo w, hsub]
  exact (convex_convexHull ℝ (Set.range twoMachineVertex)).add_smul_mem
    (subset_convexHull ℝ _ ⟨0, rfl⟩)
    (by
      have h1 : twoMachineVertex 1 ∈ convexHull ℝ (Set.range twoMachineVertex) :=
        subset_convexHull ℝ _ ⟨1, rfl⟩
      simpa only [add_sub_cancel] using h1)
    ht

/-- Explicit common quadratic Lyapunov matrix $P = \begin{pmatrix} 5 & 1 \\ 1 & 10 \end{pmatrix}$.
-/
def twoMachineP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 1], ![1, 10]]

theorem twoMachineP_def : twoMachineP = Matrix.of ![![5, 1], ![1, 10]] := by rfl

/-- Positive definiteness of `twoMachineP`. -/
theorem posDef_twoMachineP : twoMachineP.PosDef := by
  rw [twoMachineP_def]
  exact posDef_fin_two (by norm_num) (by norm_num)

/-- Common Stein Lyapunov positive definiteness $(P - A_i^\top P A_i) \succ 0$ for both vertices
$i \in \{0, 1\}$. -/
theorem posDef_twoMachineStein (i : Fin 2) :
    (twoMachineP - (twoMachineVertex i)ᵀ * twoMachineP * twoMachineVertex i).PosDef := by
  fin_cases i
  · have hQ0 :
        twoMachineP - (twoMachineVertex 0)ᵀ * twoMachineP * twoMachineVertex 0 =
          Matrix.of ![![1 / 10, 1 / 50], ![1 / 50, 79 / 200]] := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [twoMachineP_def, twoMachineVertex_zero, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
    change (twoMachineP - (twoMachineVertex 0)ᵀ * twoMachineP * twoMachineVertex 0).PosDef
    rw [hQ0]; exact posDef_fin_two (by norm_num) (by norm_num)
  · have hQ1 :
        twoMachineP - (twoMachineVertex 1)ᵀ * twoMachineP * twoMachineVertex 1 =
          Matrix.of ![![1 / 10, 1 / 50], ![1 / 50, 447 / 200]] := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [twoMachineP_def, twoMachineVertex_one, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
    change (twoMachineP - (twoMachineVertex 1)ᵀ * twoMachineP * twoMachineVertex 1).PosDef
    rw [hQ1]; exact posDef_fin_two (by norm_num) (by norm_num)

/-- Quadratic Taylor remainder bound for `twoMachineDynamics` on $[-1/5, 1/5]^2 \times W$. -/
theorem nonlinearRemainder_twoMachine_bound :
    ∀ x ∈ euclidHyperRect (fun _ : Fin 2 ↦ (1 / 5 : ℝ)),
      ∀ w ∈ twoMachineDisturbance, ∀ i : Fin 2,
        |(nonlinearRemainder twoMachineDynamics x w).ofLp i| ≤
          (‖x‖ ^ 2 / 2) * (![(0 : ℝ), (1 / 5 : ℝ)] i) := by
  intro x _ w _ i
  rw [nonlinearRemainder_def, (hasFDerivAt_twoMachineDynamics_zero w).fderiv]
  obtain ⟨h0, h1⟩ := twoMachine_taylor_diff x w
  fin_cases i
  · change |(twoMachineDynamics (x, w) - Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
      (twoMachineJacobianMatrix w) x).ofLp 0| ≤ (‖x‖ ^ 2 / 2) * (![(0 : ℝ), (1 / 5 : ℝ)] 0)
    rw [h0]; norm_num
  · change |(twoMachineDynamics (x, w) - Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
      (twoMachineJacobianMatrix w) x).ofLp 1| ≤ (‖x‖ ^ 2 / 2) * (![(0 : ℝ), (1 / 5 : ℝ)] 1)
    rw [h1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
    have hsin := sin_taylor_bound (Real.pi / 3) (x.ofLp 0)
    rw [add_comm (Real.pi / 3)] at hsin
    have hx0 : (x.ofLp 0) ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x 0) 2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith

/-- Inclusion of `[-1/5, 1/5]^2` in `twoMachineSafeSet ∩ twoMachineVerifDomain`. -/
theorem twoMachineInnerBox_subset :
    euclidHyperRect (fun _ : Fin 2 ↦ (1 / 5 : ℝ)) ⊆ twoMachineSafeSet ∩ twoMachineVerifDomain := by
  intro x hx
  rw [mem_euclidHyperRect] at hx
  have hx0 := hx 0; have hx1 := hx 1; dsimp at hx0 hx1
  refine ⟨?_, ?_⟩
  · rw [twoMachineSafeSet_eq_inter]
    refine ⟨?_, ?_⟩
    · rw [mem_strictSublevelSafeSet, twoMachineG1_apply]
      have h0 : (3 / 10 : ℝ) ≤ x.ofLp 0 + 1 / 2 := by linarith
      have h1 : x.ofLp 1 - 1 / 2 ≤ -(3 / 10 : ℝ) := by linarith
      nlinarith
    · rw [mem_strictSublevelSafeSet, twoMachineG2_apply]
      have h1 : (3 / 10 : ℝ) ≤ x.ofLp 1 + 1 / 2 := by linarith
      nlinarith [sq_nonneg (x.ofLp 0)]
  · rw [mem_twoMachineVerifDomain]
    intro i; fin_cases i <;> dsimp <;> constructor <;> linarith

theorem zero_mem_interior_twoMachineInnerBox :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (euclidHyperRect (fun _ : Fin 2 ↦ (1 / 5 : ℝ))) :=
  zero_mem_interior_euclidHyperRect_iff.mpr fun _ ↦ by norm_num

/-- Quadratic target-distance stage cost $\alpha(x) = 0.1 \nu(x)$ (`ArxiV.tex:1809`) on
`twoMachineP`. -/
def twoMachineAlpha (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 10 : ℝ) * quadLyapunov twoMachineP x

theorem twoMachineAlpha_def :
    twoMachineAlpha = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 10 : ℝ) * quadLyapunov twoMachineP x := by rfl

@[simp]
theorem twoMachineAlpha_apply (x : EuclideanSpace ℝ (Fin 2)) :
    twoMachineAlpha x = (1 / 10 : ℝ) * quadLyapunov twoMachineP x := by rfl

/-- Admissibility of `twoMachineAlpha` relative to `{0}` at exponent `p = 2`. -/
theorem isAdmissibleAlpha_twoMachineAlpha :
    IsAdmissibleAlpha {(0 : EuclideanSpace ℝ (Fin 2))} 2 twoMachineAlpha := by
  rw [isAdmissibleAlpha_def]
  have hP := posDef_twoMachineP
  refine ⟨continuous_const.mul (continuous_quadLyapunov twoMachineP),
    (1 / 10 : ℝ) * hP.isHermitian.minEigenvalue,
    mul_pos (by norm_num) hP.minEigenvalue_pos,
    (1 / 10 : ℝ) * hP.isHermitian.maxEigenvalue,
    mul_pos (by norm_num) (maxEigenvalue_pos_of_posDef hP), 2, le_rfl, ?_, ?_⟩
  · intro x
    rw [Metric.infDist_singleton, dist_zero_right, twoMachineAlpha_apply,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (minEigenvalue_mul_norm_sq_le_quadLyapunov hP x) (by norm_num)
  · intro x
    rw [Metric.infDist_singleton, dist_zero_right, twoMachineAlpha_apply,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (quadLyapunov_le_maxEigenvalue_mul_norm_sq hP x) (by norm_num)

/-- Ellipsoidal Stein decrease margin `twoMachineEpsilon` for `twoMachineP`. -/
def twoMachineEpsilon : ℝ :=
  min
    (Finset.univ.inf' Finset.univ_nonempty
      fun i : Fin 2 ↦ (posDef_twoMachineStein i).isHermitian.minEigenvalue)
    posDef_twoMachineP.isHermitian.maxEigenvalue / 2

theorem twoMachineEpsilon_def :
    twoMachineEpsilon =
      min
        (Finset.univ.inf' Finset.univ_nonempty
          fun i : Fin 2 ↦ (posDef_twoMachineStein i).isHermitian.minEigenvalue)
        posDef_twoMachineP.isHermitian.maxEigenvalue / 2 := by rfl

/-- Ellipsoidal cross-term bound `twoMachineE2` over the polytopic vertices. -/
def twoMachineE2 : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (matAbs (CFC.sqrt twoMachineP))
      (WithLp.toLp 2 ![0, (1 / 5 : ℝ)])‖ *
    (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
        (CFC.sqrt twoMachineP * twoMachineVertex 0 * (CFC.sqrt twoMachineP)⁻¹)‖ +
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
        (CFC.sqrt twoMachineP * twoMachineVertex 1 * (CFC.sqrt twoMachineP)⁻¹)‖)

theorem twoMachineE2_def :
    twoMachineE2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (matAbs (CFC.sqrt twoMachineP))
          (WithLp.toLp 2 ![0, (1 / 5 : ℝ)])‖ *
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
            (CFC.sqrt twoMachineP * twoMachineVertex 0 * (CFC.sqrt twoMachineP)⁻¹)‖ +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
            (CFC.sqrt twoMachineP * twoMachineVertex 1 * (CFC.sqrt twoMachineP)⁻¹)‖) := by rfl

/-- Certified initial ellipsoidal ROA level threshold $c_1$ for `twoMachineDynamics`. -/
def twoMachineC1 : ℝ :=
  ellipsoidC1
    (ellipsoidK1 (ellipsoidE1 twoMachineP posDef_twoMachineP ![0, (1 / 5 : ℝ)])
      twoMachineE2 (ellipsoidD posDef_twoMachineStein twoMachineEpsilon))
    (ellipsoidK2 (fun _ : Fin 2 ↦ (1 / 5 : ℝ)) twoMachineP)

theorem twoMachineC1_def :
    twoMachineC1 =
      ellipsoidC1
        (ellipsoidK1 (ellipsoidE1 twoMachineP posDef_twoMachineP ![0, (1 / 5 : ℝ)])
          twoMachineE2 (ellipsoidD posDef_twoMachineStein twoMachineEpsilon))
        (ellipsoidK2 (fun _ : Fin 2 ↦ (1 / 5 : ℝ)) twoMachineP) := by rfl

private lemma twoMachineEpsilon_bounds :
    0 < twoMachineEpsilon ∧
      twoMachineEpsilon <
        Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin 2 ↦ (posDef_twoMachineStein i).isHermitian.minEigenvalue) ∧
      twoMachineEpsilon < posDef_twoMachineP.isHermitian.maxEigenvalue := by
  let μ := Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin 2 ↦ (posDef_twoMachineStein i).isHermitian.minEigenvalue)
  have hμ : 0 < μ := by
    rw [Finset.lt_inf'_iff]
    exact fun i _ ↦ (posDef_twoMachineStein i).minEigenvalue_pos
  have hmin : 0 < min μ posDef_twoMachineP.isHermitian.maxEigenvalue :=
    lt_min hμ (maxEigenvalue_pos_of_posDef posDef_twoMachineP)
  rw [twoMachineEpsilon_def]
  exact ⟨half_pos hmin, (half_lt_self hmin).trans_le (min_le_left _ _),
    (half_lt_self hmin).trans_le (min_le_right _ _)⟩

private lemma twoMachineE2_bounds :
    0 ≤ twoMachineE2 ∧
      ∀ w ∈ twoMachineDisturbance,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (matAbs (CFC.sqrt twoMachineP))
            (WithLp.toLp 2 ![0, (1 / 5 : ℝ)])‖ *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
            (CFC.sqrt twoMachineP * jacobianAtOrigin twoMachineDynamics w *
              (CFC.sqrt twoMachineP)⁻¹)‖ ≤ twoMachineE2 := by
  rw [twoMachineE2_def]
  refine ⟨mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)), fun w hw ↦ ?_⟩
  rw [mem_twoMachineDisturbance] at hw
  let t : ℝ := 2 * (w - 1 / 4)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [hw.1]
  have h1t0 : 0 ≤ 1 - t := by dsimp [t]; linarith [hw.2]
  let S := CFC.sqrt twoMachineP
  let L₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (S * twoMachineVertex 0 * S⁻¹)
  let L₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (S * twoMachineVertex 1 * S⁻¹)
  have hclm :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
          (S * jacobianAtOrigin twoMachineDynamics w * S⁻¹) = (1 - t) • L₀ + t • L₁ := by
    rw [← twoMachineJacobian_convexCombo w, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, map_add, map_smul, map_smul]
  have hnorm_le : ‖(1 - t) • L₀ + t • L₁‖ ≤ ‖L₀‖ + ‖L₁‖ := by
    calc
      ‖(1 - t) • L₀ + t • L₁‖ ≤ ‖(1 - t) • L₀‖ + ‖t • L₁‖ := norm_add_le _ _
      _ = (1 - t) * ‖L₀‖ + t * ‖L₁‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg h1t0, abs_of_nonneg ht0]
      _ ≤ 1 * ‖L₀‖ + 1 * ‖L₁‖ := by gcongr <;> linarith
      _ = ‖L₀‖ + ‖L₁‖ := by ring
  rw [hclm]
  exact mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)

private lemma twoMachineEta_ne : (![(0 : ℝ), (1 / 5 : ℝ)]) ≠ 0 := by
  intro h; have h1 := congrFun h 1; norm_num at h1

private lemma twoMachineEta_nonneg : ∀ i : Fin 2, 0 ≤ (![(0 : ℝ), (1 / 5 : ℝ)]) i := by
  intro i; fin_cases i <;> norm_num

private lemma twoMachineC1_step_sub_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ProbabilityTheory.sublevelSet (quadLyapunov twoMachineP) twoMachineC1)
    {w : ℝ} (hw : w ∈ twoMachineDisturbance) :
    quadLyapunov twoMachineP (twoMachineDynamics (x, w)) - quadLyapunov twoMachineP x ≤
      -twoMachineEpsilon * ‖x‖ ^ 2 := by
  rw [twoMachineC1_def] at hx
  exact quadLyapunov_step_sub_le (fun _ ↦ by norm_num) twoMachineEta_nonneg twoMachineEta_ne
    nonlinearRemainder_twoMachine_bound jacobianAtOrigin_twoMachineDynamics_mem_convexHull
    posDef_twoMachineP posDef_twoMachineStein twoMachineEpsilon_bounds.2.1
    twoMachineE2_bounds.1 twoMachineE2_bounds.2 hx hw

private lemma twoMachineC1_step_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ProbabilityTheory.sublevelSet (quadLyapunov twoMachineP) twoMachineC1)
    {w : ℝ} (hw : w ∈ twoMachineDisturbance) :
    quadLyapunov twoMachineP (twoMachineDynamics (x, w)) ≤
      (1 - twoMachineEpsilon / posDef_twoMachineP.isHermitian.maxEigenvalue) *
        quadLyapunov twoMachineP x := by
  rw [twoMachineC1_def] at hx
  exact quadLyapunov_step_le (fun _ ↦ by norm_num) twoMachineEta_nonneg twoMachineEta_ne
    nonlinearRemainder_twoMachine_bound jacobianAtOrigin_twoMachineDynamics_mem_convexHull
    posDef_twoMachineP posDef_twoMachineStein twoMachineEpsilon_bounds.1
    twoMachineEpsilon_bounds.2.1 twoMachineE2_bounds.1 twoMachineE2_bounds.2 hx hw

/-- Explicit positive threshold and non-degenerate nonzero member of the certified ellipsoid for
`twoMachineDynamics`. -/
theorem twoMachineC1_pos_and_nonempty_ne_zero :
    0 < twoMachineC1 ∧
      ∃ x₀ ∈ ProbabilityTheory.sublevelSet (quadLyapunov twoMachineP) twoMachineC1, x₀ ≠ 0 := by
  have hinit := isSafeRobustROA_initialEllipsoidalROA twoMachineInnerBox_subset
    zero_mem_interior_twoMachineInnerBox twoMachineEta_nonneg twoMachineEta_ne
    nonlinearRemainder_twoMachine_bound jacobianAtOrigin_twoMachineDynamics_mem_convexHull
    posDef_twoMachineP posDef_twoMachineStein twoMachineEpsilon_bounds.1
    twoMachineEpsilon_bounds.2.1 twoMachineEpsilon_bounds.2.2
    twoMachineE2_bounds.1 twoMachineE2_bounds.2
  rw [← twoMachineC1_def] at hinit
  refine ⟨hinit.1, ?_⟩
  let r : ℝ := Real.sqrt (twoMachineC1 / 5)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hinit.1 (by norm_num))
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hc : x₀.ofLp 0 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := congrArg (fun z ↦ z.ofLp 0) h0
    simp only [x₀, Matrix.cons_val_zero, PiLp.zero_apply] at hc; linarith
  have hx₀_lyap : quadLyapunov twoMachineP x₀ = twoMachineC1 := by
    rw [quadLyapunov_def, Matrix.inner_toEuclideanCLM]
    simp only [x₀, twoMachineP_def, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : r ^ 2 = twoMachineC1 / 5 := Real.sq_sqrt (div_nonneg hinit.1.le (by norm_num))
    nlinarith
  exact ⟨x₀, ProbabilityTheory.mem_sublevelSet_iff.mpr hx₀_lyap.le, hx₀_ne⟩

end OriginLinearizationAndStein

/-! ### 2-Neuron `MLPSpec` Neural Lyapunov Candidate and Joint Intended-Domain Certification -/

section NeuralAndJointCertification

/-- One-hidden-layer 2-neuron quadratic-activation MLP specification `[4, 2, 1]` on `ℝ` matching
`TauCeti.Neuromanifold.MLPSpec`. -/
@[expose] def twoMachineMLP : TauCeti.Neuromanifold.MLPSpec ℝ 2 where
  width := ![4, 2, 1]
  activation := fun _ t ↦ t ^ 2

/-- Weight-bias parameters for `twoMachineMLP` realizing
$\frac{1}{5}(5 x_1 + x_2)^2 + \frac{49}{5} x_2^2 = x^\top P x$ from `euclidHyperRectEmbedding`. -/
def twoMachineMLPParams : twoMachineMLP.Parameters
  | 0 => (Matrix.of ![![5, 1, 0, 0], ![0, 1, 0, 0]], 0)
  | 1 => (Matrix.of ![![(1 / 5 : ℝ), (49 / 5 : ℝ)]], 0)

/-- Concrete 2-neuron `MLPSpec` neural Lyapunov candidate wrapped via
`feedforwardLyapunovCandidate twoMachineMLP rfl (euclidHyperRectEmbedding (n := 2))`. -/
def twoMachineNN (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  feedforwardLyapunovCandidate twoMachineMLP rfl (euclidHyperRectEmbedding (n := 2))
    twoMachineMLPParams x

theorem twoMachineNN_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoMachineNN x =
      feedforwardLyapunovCandidate twoMachineMLP rfl (euclidHyperRectEmbedding (n := 2))
        twoMachineMLPParams x := by rfl

/-- Exact equality `twoMachineNN x = quadLyapunov twoMachineP x` for every state `x`. -/
theorem twoMachineNN_eq (x : EuclideanSpace ℝ (Fin 2)) :
    twoMachineNN x = quadLyapunov twoMachineP x := by
  rw [twoMachineNN_def]
  erw [feedforwardLyapunovCandidate_apply, TauCeti.Neuromanifold.MLPSpec.realize_succ (L := 1),
    TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ (i := (0 : Fin 2)),
    TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]
  rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt _ 0 (by omega),
    euclidHyperRectEmbedding_singletonCompact]
  have h0 : Fin.append x.ofLp (0 : Fin 2 → ℝ) 0 = x.ofLp 0 := Fin.append_left _ _ 0
  have h1 : Fin.append x.ofLp (0 : Fin 2 → ℝ) 1 = x.ofLp 1 := Fin.append_left _ _ 1
  have h2 : Fin.append x.ofLp (0 : Fin 2 → ℝ) 2 = 0 := Fin.append_right _ _ 0
  have h3 : Fin.append x.ofLp (0 : Fin 2 → ℝ) 3 = 0 := Fin.append_right _ _ 1
  change ((Matrix.of ![![(1 / 5 : ℝ), (49 / 5 : ℝ)]]).mulVec (fun j : Fin 2 ↦
      ((Matrix.of ![![(5 : ℝ), 1, 0, 0], ![0, 1, 0, 0]]).mulVec
        (Fin.append x.ofLp (0 : Fin 2 → ℝ)) j + 0) ^ 2) + 0) 0 = quadLyapunov twoMachineP x
  rw [quadLyapunov_def, Matrix.inner_toEuclideanCLM]
  simp only [twoMachineP_def, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Fin.sum_univ_two, Fin.sum_univ_four, h0, h1, h2, h3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
    Pi.add_apply, Pi.zero_apply]
  ring

/-- Global continuity of `twoMachineNN`, certified via `continuous_feedforwardLyapunovCandidate`.
-/
@[continuity, fun_prop]
theorem continuous_twoMachineNN : Continuous twoMachineNN := by
  refine continuous_feedforwardLyapunovCandidate twoMachineMLP rfl
    (euclidHyperRectEmbedding (n := 2)) twoMachineMLPParams ?_ ?_
  · have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)
    rw [show (fun x ↦ euclidHyperRectEmbedding (n := 2) (singletonCompact x)) =
        fun x ↦ Fin.append x.ofLp (0 : Fin 2 → ℝ) from
      funext (euclidHyperRectEmbedding_singletonCompact (n := 2))]
    refine continuous_pi fun j ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp_rw [Fin.append_left]
      fin_cases i <;> [exact hc0; exact hc1]
    · simp_rw [Fin.append_right]
      exact continuous_const
  · exact fun _ ↦ continuous_pow 2

/-- Complete end-to-end joint intended-domain non-vacuity certification on `twoMachineDynamics`,
instantiating `isSafeRobustROA_initialEllipsoidalROA`,
`isUniformlyLocallyLpStable_initialEllipsoidalROA`, `safeRobustDOA_eq_safeRobustDOUA`,
`sublevelWOne_eq_safeRobustDOA`, `continuous_valueW`, `valueW_sub_valueW_setMap`,
`valueW_singletonCompact_sub_sSup_pos`, `isSafeRobustROA_enlarge_quad`, and
`isSafeRobustROA_enlarge_neural_singleton` with the 2-neuron `MLPSpec` network `twoMachineNN`. -/
theorem twoMachine_joint_certification {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    let γ := sublevelGamma (maxConstraintFn twoMachineConstraintVec) γ₀
    0 < twoMachineC1 ∧
      (∃ x₀ ∈ ProbabilityTheory.sublevelSet (quadLyapunov twoMachineP) twoMachineC1, x₀ ≠ 0) ∧
      ProbabilityTheory.sublevelSet (quadLyapunov twoMachineP) twoMachineC1 ⊆
        euclidHyperRect (fun _ : Fin 2 ↦ (1 / 5 : ℝ)) ∧
      IsSafeRobustROA twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
        {(0 : EuclideanSpace ℝ (Fin 2))}
        (ProbabilityTheory.sublevelSet (quadLyapunov twoMachineP) twoMachineC1) ∧
      IsInitialSublevelROA twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
        twoMachineVerifDomain {(0 : EuclideanSpace ℝ (Fin 2))}
        (quadLyapunov twoMachineP) twoMachineC1 ∧
      IsUniformlyLocallyLpStable twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
        {(0 : EuclideanSpace ℝ (Fin 2))} 2 ∧
      safeRobustDOA twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
        {(0 : EuclideanSpace ℝ (Fin 2))} =
        safeRobustDOUA twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
          {(0 : EuclideanSpace ℝ (Fin 2))} ∧
      IsOpen (safeRobustDOA twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
        {(0 : EuclideanSpace ℝ (Fin 2))}) ∧
      sublevelWOne twoMachineDynamics continuous_twoMachineDynamics twoMachineDisturbanceCompact
        γ twoMachineAlpha =
        safeRobustDOA twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
          {(0 : EuclideanSpace ℝ (Fin 2))} ∧
      Continuous (valueW twoMachineDynamics continuous_twoMachineDynamics
        twoMachineDisturbanceCompact γ twoMachineAlpha) ∧
      (∀ X : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2)),
        valueW twoMachineDynamics continuous_twoMachineDynamics twoMachineDisturbanceCompact
            γ twoMachineAlpha X -
          valueW twoMachineDynamics continuous_twoMachineDynamics twoMachineDisturbanceCompact
            γ twoMachineAlpha
            (setMap twoMachineDynamics continuous_twoMachineDynamics
              twoMachineDisturbanceCompact X) =
          zubovXi γ twoMachineAlpha X *
            (1 - valueW twoMachineDynamics continuous_twoMachineDynamics
              twoMachineDisturbanceCompact γ twoMachineAlpha
              (setMap twoMachineDynamics continuous_twoMachineDynamics
                twoMachineDisturbanceCompact X))) ∧
      (∀ x ∈ ProbabilityTheory.sublevelSet (quadLyapunov twoMachineP) twoMachineC1 \
          {(0 : EuclideanSpace ℝ (Fin 2))},
        0 < valueW twoMachineDynamics continuous_twoMachineDynamics twoMachineDisturbanceCompact
            γ twoMachineAlpha (singletonCompact x) -
          sSup ((fun w ↦ valueW twoMachineDynamics continuous_twoMachineDynamics
            twoMachineDisturbanceCompact γ twoMachineAlpha
            (singletonCompact (twoMachineDynamics (x, w)))) '' twoMachineDisturbance)) ∧
      (∃ ε' > 0,
        EnlargeQuadCondition twoMachineDynamics twoMachineDisturbance twoMachineVerifDomain
          (maxConstraintFn twoMachineConstraintVec) (quadLyapunov twoMachineP)
          (twoMachineC1 / 2) twoMachineC1 ε' ∧
        IsSafeRobustROA twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
          {(0 : EuclideanSpace ℝ (Fin 2))}
          (verifSublevelSet twoMachineVerifDomain (quadLyapunov twoMachineP) twoMachineC1)) ∧
      (∃ ε' > 0,
        NeuralInclusionCondition twoMachineDynamics twoMachineDisturbance twoMachineVerifDomain
          (quadLyapunov twoMachineP) twoMachineNN
          twoMachineC1 (twoMachineC1 / 2) twoMachineC1 ∧
        NeuralDecreaseCondition twoMachineDynamics twoMachineDisturbance twoMachineVerifDomain
          (maxConstraintFn twoMachineConstraintVec) twoMachineNN
          (twoMachineC1 / 2) twoMachineC1 ε' ∧
        IsSafeRobustROA twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
          {(0 : EuclideanSpace ℝ (Fin 2))}
          (verifSublevelSet twoMachineVerifDomain twoMachineNN twoMachineC1)) := by
  intro γ
  obtain ⟨hc₁_pos, hsub_box, hroa, hinit⟩ := isSafeRobustROA_initialEllipsoidalROA
    twoMachineInnerBox_subset zero_mem_interior_twoMachineInnerBox
    twoMachineEta_nonneg twoMachineEta_ne nonlinearRemainder_twoMachine_bound
    jacobianAtOrigin_twoMachineDynamics_mem_convexHull posDef_twoMachineP posDef_twoMachineStein
    twoMachineEpsilon_bounds.1 twoMachineEpsilon_bounds.2.1 twoMachineEpsilon_bounds.2.2
    twoMachineE2_bounds.1 twoMachineE2_bounds.2
  rw [← twoMachineC1_def] at hc₁_pos hsub_box hroa hinit
  have hstab : IsUniformlyLocallyLpStable twoMachineDynamics twoMachineDisturbance
      twoMachineSafeSet {(0 : EuclideanSpace ℝ (Fin 2))} 2 :=
    isUniformlyLocallyLpStable_initialEllipsoidalROA zero_mem_interior_twoMachineInnerBox
      twoMachineEta_nonneg twoMachineEta_ne nonlinearRemainder_twoMachine_bound
      jacobianAtOrigin_twoMachineDynamics_mem_convexHull posDef_twoMachineP posDef_twoMachineStein
      twoMachineEpsilon_bounds.1 twoMachineEpsilon_bounds.2.1 twoMachineEpsilon_bounds.2.2
      twoMachineE2_bounds.1 twoMachineE2_bounds.2 (by norm_num : (0 : ℝ) < 2)
  have hA : IsRobustInvariantSet twoMachineDynamics (twoMachineDisturbanceCompact : Set ℝ)
      twoMachineSafeSet (singletonCompact (0 : EuclideanSpace ℝ (Fin 2))) := by
    simpa only [coe_twoMachineDisturbanceCompact] using isRobustInvariantSet_twoMachine_origin
  have hstab' : IsUniformlyLocallyLpStable twoMachineDynamics
      (twoMachineDisturbanceCompact : Set ℝ) twoMachineSafeSet
      (singletonCompact (0 : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2))) 2 := by
    simpa only [coe_singletonCompact, coe_twoMachineDisturbanceCompact] using hstab
  have hdoa_eq : safeRobustDOA twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
        {(0 : EuclideanSpace ℝ (Fin 2))} =
      safeRobustDOUA twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
        {(0 : EuclideanSpace ℝ (Fin 2))} := by
    simpa only [coe_singletonCompact, coe_twoMachineDisturbanceCompact] using
      safeRobustDOA_eq_safeRobustDOUA continuous_twoMachineDynamics twoMachineDisturbanceCompact
        isOpen_twoMachineSafeSet hA hstab'
  have hdoa_open : IsOpen (safeRobustDOA twoMachineDynamics twoMachineDisturbance
      twoMachineSafeSet {(0 : EuclideanSpace ℝ (Fin 2))}) := by
    simpa only [coe_singletonCompact, coe_twoMachineDisturbanceCompact] using
      isOpen_safeRobustDOA continuous_twoMachineDynamics twoMachineDisturbanceCompact
        isOpen_twoMachineSafeSet hA hstab'
  have hγ := isAdmissibleGamma_twoMachine_max hγ₀
  have hα := isAdmissibleAlpha_twoMachineAlpha
  have hα' : IsAdmissibleAlpha
      (singletonCompact (0 : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)))
      2 twoMachineAlpha := by
    simpa only [coe_singletonCompact] using hα
  have hw1_eq : sublevelWOne twoMachineDynamics continuous_twoMachineDynamics
        twoMachineDisturbanceCompact γ twoMachineAlpha =
      safeRobustDOA twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
        {(0 : EuclideanSpace ℝ (Fin 2))} := by
    simpa only [coe_singletonCompact, coe_twoMachineDisturbanceCompact] using
      sublevelWOne_eq_safeRobustDOA continuous_twoMachineDynamics twoMachineDisturbanceCompact
        isOpen_twoMachineSafeSet hA hstab' hγ hα'
  have hw_cont := continuous_valueW continuous_twoMachineDynamics twoMachineDisturbanceCompact
    isOpen_twoMachineSafeSet hA.mem_compactSubsets hstab' hγ hα'
  have hw_zubov := valueW_sub_valueW_setMap twoMachineDynamics continuous_twoMachineDynamics
    twoMachineDisturbanceCompact γ twoMachineAlpha
  have hw_dec : ∀ x ∈ ProbabilityTheory.sublevelSet (quadLyapunov twoMachineP) twoMachineC1 \
        {(0 : EuclideanSpace ℝ (Fin 2))},
      0 < valueW twoMachineDynamics continuous_twoMachineDynamics twoMachineDisturbanceCompact
          γ twoMachineAlpha (singletonCompact x) -
        sSup ((fun w ↦ valueW twoMachineDynamics continuous_twoMachineDynamics
          twoMachineDisturbanceCompact γ twoMachineAlpha
          (singletonCompact (twoMachineDynamics (x, w)))) '' twoMachineDisturbance) := by
    intro x ⟨hx_sub, hx_ne⟩
    have hx_doua : x ∈ safeRobustDOUA twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
        {(0 : EuclideanSpace ℝ (Fin 2))} := by
      rw [← hdoa_eq]; exact hinit.subset_safeRobustDOA hx_sub
    simpa only [coe_singletonCompact, coe_twoMachineDisturbanceCompact] using
      valueW_singletonCompact_sub_sSup_pos continuous_twoMachineDynamics
        twoMachineDisturbanceCompact isOpen_twoMachineSafeSet hA.mem_compactSubsets hstab' hγ hα'
        ⟨by simpa only [coe_singletonCompact, coe_twoMachineDisturbanceCompact] using hx_doua,
          by simpa only [coe_singletonCompact] using hx_ne⟩
  have hinit_half : IsInitialSublevelROA twoMachineDynamics twoMachineDisturbance
      twoMachineSafeSet twoMachineVerifDomain {(0 : EuclideanSpace ℝ (Fin 2))}
      (quadLyapunov twoMachineP) (twoMachineC1 / 2) := by
    rw [isInitialSublevelROA_def]
    have hsub_half := ProbabilityTheory.sublevelSet_mono (quadLyapunov twoMachineP)
      (by linarith : twoMachineC1 / 2 ≤ twoMachineC1)
    refine ⟨hsub_half.trans hinit.subset_safe_inter_verif, ?_⟩
    rw [isSafeRobustROA_def]
    refine ⟨hsub_half.trans hinit.subset_safeRobustDOA, ?_, fun x hx w hw ↦ ?_⟩
    · rw [Set.singleton_subset_iff, ProbabilityTheory.mem_sublevelSet_iff, quadLyapunov_zero]
      linarith
    · have hρ_le :
          1 - twoMachineEpsilon / posDef_twoMachineP.isHermitian.maxEigenvalue ≤ 1 := by
        linarith [div_pos twoMachineEpsilon_bounds.1
          (maxEigenvalue_pos_of_posDef posDef_twoMachineP)]
      have hstep := twoMachineC1_step_le (hsub_half hx) hw
      rw [ProbabilityTheory.mem_sublevelSet_iff] at hx ⊢
      exact hstep.trans
        ((mul_le_of_le_one_left (quadLyapunov_nonneg_of_posDef posDef_twoMachineP x) hρ_le).trans
          hx)
  have hlamMax_pos := maxEigenvalue_pos_of_posDef posDef_twoMachineP
  let ε' : ℝ :=
    twoMachineEpsilon * ((twoMachineC1 / 2) / posDef_twoMachineP.isHermitian.maxEigenvalue)
  have hε'_pos : 0 < ε' :=
    mul_pos twoMachineEpsilon_bounds.1 (div_pos (half_pos hc₁_pos) hlamMax_pos)
  have hcond_quad : EnlargeQuadCondition twoMachineDynamics twoMachineDisturbance
      twoMachineVerifDomain (maxConstraintFn twoMachineConstraintVec)
      (quadLyapunov twoMachineP) (twoMachineC1 / 2) twoMachineC1 ε' := by
    rw [enlargeQuadCondition_def]
    intro x _ w hw ⟨hx_low, hx_high⟩
    have hx_mem : x ∈ ProbabilityTheory.sublevelSet (quadLyapunov twoMachineP) twoMachineC1 :=
      ProbabilityTheory.mem_sublevelSet_iff.mpr hx_high
    have hstep := twoMachineC1_step_sub_le hx_mem hw
    have hnorm_ge :
        (twoMachineC1 / 2) / posDef_twoMachineP.isHermitian.maxEigenvalue ≤ ‖x‖ ^ 2 :=
      (div_le_iff₀' hlamMax_pos).mpr
        (hx_low.trans (quadLyapunov_le_maxEigenvalue_mul_norm_sq posDef_twoMachineP x))
    have hmul := mul_le_mul_of_nonneg_left hnorm_ge twoMachineEpsilon_bounds.1.le
    exact ⟨by dsimp [ε']; linarith,
      mem_strictSublevelSafeSet.mp (twoMachineSafeSet_def ▸ hinit.subset_safeSet hx_mem),
      hinit.subset_verif (hinit.mapsTo hx_mem hw)⟩
  have hsafe_sub :
      {x : EuclideanSpace ℝ (Fin 2) | maxConstraintFn twoMachineConstraintVec x < 1} ⊆
        twoMachineSafeSet := by
    rw [twoMachineSafeSet_def]
    intro x hx
    exact mem_strictSublevelSafeSet.mpr hx
  have hroa_quad := isSafeRobustROA_enlarge_quad hinit_half hsafe_sub
    (half_lt_self hc₁_pos) hε'_pos hcond_quad
  have hnn_eq : twoMachineNN = quadLyapunov twoMachineP := funext twoMachineNN_eq
  have hinc_neural : NeuralInclusionCondition twoMachineDynamics twoMachineDisturbance
      twoMachineVerifDomain (quadLyapunov twoMachineP) twoMachineNN
      twoMachineC1 (twoMachineC1 / 2) twoMachineC1 := by
    rw [hnn_eq, neuralInclusionCondition_def]
    intro x _ w hw hx_half
    exact ⟨hx_half.trans (by linarith),
      (ProbabilityTheory.mem_sublevelSet_iff.mp
        (hinit_half.mapsTo (ProbabilityTheory.mem_sublevelSet_iff.mpr hx_half) hw)).trans
        (by linarith)⟩
  have hdec_neural : NeuralDecreaseCondition twoMachineDynamics twoMachineDisturbance
      twoMachineVerifDomain (maxConstraintFn twoMachineConstraintVec)
      twoMachineNN (twoMachineC1 / 2) twoMachineC1 ε' := by
    rwa [hnn_eq, neuralDecreaseCondition_def, ← enlargeQuadCondition_def]
  have hne_verif :
      (verifSublevelSet twoMachineVerifDomain twoMachineNN twoMachineC1).Nonempty :=
    ⟨0, mem_verifSublevelSet.mpr
      ⟨hinit.subset_verif
          (ProbabilityTheory.mem_sublevelSet_iff.mpr (by rw [quadLyapunov_zero]; exact hc₁_pos.le)),
        by rw [twoMachineNN_eq, quadLyapunov_zero]; exact hc₁_pos.le⟩⟩
  have hroa_neural := isSafeRobustROA_enlarge_neural_singleton hinit_half hsafe_sub
    ⟨1 / 4, mem_twoMachineDisturbance.mpr ⟨by norm_num, by norm_num⟩⟩
    (half_lt_self hc₁_pos) hε'_pos hcond_quad hε'_pos
    hinc_neural hdec_neural continuous_twoMachineNN.continuousOn hne_verif
  exact ⟨hc₁_pos, twoMachineC1_pos_and_nonempty_ne_zero.2, hsub_box, hroa, hinit, hstab,
    hdoa_eq, hdoa_open, hw1_eq, hw_cont, hw_zubov, hw_dec,
    ⟨ε', hε'_pos, hcond_quad, hroa_quad⟩, ⟨ε', hε'_pos, hinc_neural, hdec_neural, hroa_neural⟩⟩

end NeuralAndJointCertification

end Papers.arxiv_2603_03082

end
