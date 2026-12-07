module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Lin, Erick Delage, and Timothy C. Y. Chan, "Conformal Inverse Optimization",
arXiv:2402.01489 (NeurIPS 2024 preprint), https://arxiv.org/abs/2402.01489.
Original paper copyright (c) 2024 Bo Lin, Erick Delage, and Timothy C. Y. Chan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2402_01489.Example2D
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Robust Forward Optimization in the Two-Dimensional Example

This module formalizes the robust forward optimization (RFO) analysis of the two-dimensional
motivating example over spherical cap uncertainty sets $\mathcal{C}(\theta_u, \alpha)$. It
establishes the exact unique optimal decision $(u / (1 + u^2), u^2 / (1 + u^2))$, the disproof of
the paper's `AOG = 0` claim, the repaired uniform bound $\mathrm{AOG} < 1 / 4 \le \sqrt{2} / 4$,
the exact perceived optimality gap bound $\mathrm{POG} < \pi / (2\sqrt{2})$, and asymptotic
convergence as $N \to \infty$.

## Main declarations

* `Papers.arxiv_2402_01489.example2DRobustOpt`, `example2D_robustOptSet_eq`: unique RFO solution
  $(u / (1 + u^2), u^2 / (1 + u^2))$ for $\mathcal{C}(\theta_u, \alpha)$ with
  $\alpha \in (0, \pi]$.
* `Papers.arxiv_2402_01489.example2D_robust_aog_eq`, `example2D_robust_aog_eq_of_mem_optSet`,
  `example2D_robust_aog_pos`, `example2D_robust_aog_lt`, `example2D_robust_aog_le`,
  `not_example2D_robust_aog_eq_zero`, `tendsto_example2D_robust_aog_eq_zero_eq_zero`, and
  `tendsto_example2D_robust_aog`: exact AOG formula $\sqrt{2}(u - 1) / (2(1 + u^2))$, refutation
  of `AOG = 0`, uniform bound $\mathrm{AOG} < 1 / 4 \le \sqrt{2} / 4$, and asymptotic convergence
  of the repaired AOG guarantee.
* `Papers.arxiv_2402_01489.example2D_robust_pog_eq`, `example2D_robust_pog_eq_of_mem_optSet`,
  `example2D_robust_pog_lt`, `tendsto_example2D_robust_pog`, `tendsto_example2D_robust_aog_pog`,
  and `tendsto_example2D_robust_aog_pog_of_mem_optSet`: exact POG formula, uniform bound
  $\mathrm{POG} < \pi / (2\sqrt{2})$, and combined asymptotic convergence.

## Source correspondence

Formalizes `paper.tex` (`arXiv:2402.01489`):

* Section 2.3 (`subsec:risk_averse_pipeline`): Lemma 2 (`lemma:2d_robust_aog_pog`).
* Appendix A.4 (`sec:proof_prelim`): Lemmas `lemma:2d_robust_aog` and `lemma:2d_robust_pog`.

## Formalization Notes

* Documented in `README.md#formalization-notes` (`lemma:2d_robust_aog_pog`,
  `lemma:2d_robust_aog`, `arXiv:2402.01489`): the paper claims that for $\bar{\theta} = \theta_u$
  and $\alpha \in (0, \pi / 2)$, $\mathbf{RFO}(\mathcal{C}(\theta_u, \alpha), u)$ has unique
  optimal solution $(0, 1)$ and hence $\mathrm{AOG}(\bar{x}_{\mathrm{CIO}}) = 0$, checking only
  the four polytope vertices. Because
  $x \mapsto \max_{\theta \in \mathcal{C}(\theta_u, \alpha)} \theta^\top x$ is convex rather than
  linear, its unique minimizer on $\mathcal{X}(u)$ is instead the interior facet point
  $(u / (1 + u^2), u^2 / (1 + u^2))$, giving $\mathrm{AOG} = \sqrt{2}(u - 1) / (2(1 + u^2)) > 0$
  and $\mathbb{P}[\mathrm{AOG} = 0] \to 0$. The repaired uniform bound is
  $\mathrm{AOG} < 1 / 4 \le \sqrt{2} / 4$ for all $u > 1$, and $\mathrm{POG} < \pi / (2\sqrt{2})$
  still holds.
* In Appendix A.4 (`lemma:2d_robust_pog`, `arXiv:2402.01489`), the intermediate integral over
  $\delta \in (0, \pi / 2)$ inverts the uniform density factor $2 / \pi$ as $\pi / 2$; the exact
  POG formula carries $(2 / \pi)$, which strengthens the bound $\mathrm{POG} < \pi / (2\sqrt{2})$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2402_01489

/-! ### Robust Forward Optimization: Unique Solution, AOG Disproof, and Exact Bounds -/

/-- The unique optimal decision $(u / (1 + u^2), u^2 / (1 + u^2))$ of the robust forward
optimization problem $\mathbf{RFO}(\mathcal{C}(\theta_u, \alpha), u)$ for $\alpha \in (0, \pi]$. -/
def example2DRobustOpt (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u / (1 + u ^ 2), u ^ 2 / (1 + u ^ 2)]

lemma example2DRobustOpt_def (u : ℝ) :
    example2DRobustOpt u = WithLp.toLp 2 ![u / (1 + u ^ 2), u ^ 2 / (1 + u ^ 2)] := rfl

@[simp, grind =]
lemma example2DRobustOpt_apply_zero (u : ℝ) : example2DRobustOpt u 0 = u / (1 + u ^ 2) := rfl

@[simp, grind =]
lemma example2DRobustOpt_apply_one (u : ℝ) : example2DRobustOpt u 1 = u ^ 2 / (1 + u ^ 2) := rfl

private lemma example2DRobustOpt_feasible {u : ℝ} (hu : 1 ≤ u) :
    example2DRobustOpt u ∈ (example2DProblem u).feasible () := by
  have hu0 : 0 ≤ u := by linarith
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [mem_example2DProblem_feasible_iff]
  simp only [example2DRobustOpt_apply_zero, example2DRobustOpt_apply_one]
  refine ⟨?_, div_nonneg hu0 hpos.le, ?_, div_nonneg (sq_nonneg u) hpos.le, ?_⟩
  · have hsum : u / (1 + u ^ 2) + u * (u ^ 2 / (1 + u ^ 2)) = u := by
      field_simp [hpos.ne']
    linarith
  · exact div_le_self hu0 (by linarith [sq_nonneg u])
  · exact ((div_le_one hpos).mpr (by linarith)).trans (by norm_num)

private lemma example2DRobustOpt_eq_smul_thetaU (u : ℝ) :
    example2DRobustOpt u = (u / √(1 + u ^ 2)) • example2DThetaU u := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
  ext i
  fin_cases i
  · change example2DRobustOpt u 0 = (u / √(1 + u ^ 2)) * example2DThetaU u 0
    simp only [example2DRobustOpt_apply_zero, example2DThetaU_apply_zero]
    field_simp
    rw [hsq]
  · change example2DRobustOpt u 1 = (u / √(1 + u ^ 2)) * example2DThetaU u 1
    simp only [example2DRobustOpt_apply_one, example2DThetaU_apply_one]
    field_simp
    rw [hsq]

/-- For $u > 1$ and $\alpha \in (0, \pi]$, the unique optimal solution to
$\mathbf{RFO}(\mathcal{C}(\theta_u, \alpha), u)$ is $(u / (1 + u^2), u^2 / (1 + u^2))$. -/
theorem example2D_robustOptSet_eq {u α : ℝ} (hu : 1 < u) (hα0 : 0 < α) (hα : α ≤ Real.pi) :
    (example2DProblem u).robustOptSet (sphericalCap (example2DThetaU u) α) () =
      {example2DRobustOpt u} := by
  set C := sphericalCap (example2DThetaU u) α
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hpos_den : 0 < 1 + u ^ 2 := by positivity
  have hpos_sqrt : 0 < √(1 + u ^ 2) := Real.sqrt_pos.mpr hpos_den
  have hθU_norm : ‖example2DThetaU u‖ = 1 := example2DThetaU_norm u
  have hθU_mem : example2DThetaU u ∈ C := mem_sphericalCap_self hθU_norm α
  have hC_compact : IsCompact C := isCompact_sphericalCap (example2DThetaU u) α
  have hC_ne : C.Nonempty := ⟨example2DThetaU u, hθU_mem⟩
  set r : ℝ := u / √(1 + u ^ 2)
  have hr_pos : 0 < r := div_pos hu0 hpos_sqrt
  have hx_rob_obj : (example2DProblem u).robustObj C (example2DRobustOpt u) = r := by
    refine le_antisymm ?_ ?_
    · refine (example2DProblem u).robustObj_le hC_ne fun θ hθ ↦ ?_
      rw [mem_sphericalCap_iff] at hθ
      rw [example2DProblem_obj_eq_inner, example2DRobustOpt_eq_smul_thetaU, inner_smul_right]
      have hle1 : inner ℝ θ (example2DThetaU u) ≤ 1 := by
        have hcs := real_inner_le_norm θ (example2DThetaU u)
        rwa [hθ.1, hθU_norm, mul_one] at hcs
      exact mul_le_of_le_one_right hr_pos.le hle1
    · have h1 := (example2DProblem u).obj_le_robustObj (x := example2DRobustOpt u)
        hC_compact hθU_mem
      have h2 : (example2DProblem u).obj (example2DThetaU u) (example2DRobustOpt u) = r := by
        rw [example2DProblem_obj_eq_inner, example2DRobustOpt_eq_smul_thetaU, inner_smul_right,
          real_inner_self_eq_norm_sq, hθU_norm, one_pow, mul_one]
      linarith
  have hrob_ge :
      ∀ x ∈ (example2DProblem u).feasible (), r ≤ (example2DProblem u).robustObj C x := by
    intro x hx
    rw [mem_example2DProblem_feasible_iff] at hx
    have h1 := (example2DProblem u).obj_le_robustObj (x := x) hC_compact hθU_mem
    have h2 : r ≤ (example2DProblem u).obj (example2DThetaU u) x := by
      rw [example2DProblem_obj]
      simp only [example2DThetaU_apply_zero, example2DThetaU_apply_one]
      calc
        r = u / √(1 + u ^ 2) := rfl
        _ ≤ (x 0 + u * x 1) / √(1 + u ^ 2) := div_le_div_of_nonneg_right hx.1 hpos_sqrt.le
        _ = 1 / √(1 + u ^ 2) * x 0 + u / √(1 + u ^ 2) * x 1 := by ring
    exact h2.trans h1
  ext x
  rw [ForwardProblem.mem_robustOptSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx_feas, hmin⟩
    have hle := hmin (example2DRobustOpt u) (example2DRobustOpt_feasible hu.le)
    rw [hx_rob_obj] at hle
    have hge := hrob_ge x hx_feas
    have hrob_eq : (example2DProblem u).robustObj C x = r := le_antisymm hle hge
    have hθU_le : (example2DProblem u).obj (example2DThetaU u) x ≤ r :=
      hrob_eq ▸ (example2DProblem u).obj_le_robustObj hC_compact hθU_mem
    rw [mem_example2DProblem_feasible_iff] at hx_feas
    have h_line : x 0 + u * x 1 = u := by
      rw [example2DProblem_obj] at hθU_le
      simp only [example2DThetaU_apply_zero, example2DThetaU_apply_one] at hθU_le
      have hdiv : (x 0 + u * x 1) / √(1 + u ^ 2) ≤ u / √(1 + u ^ 2) := by
        calc
          (x 0 + u * x 1) / √(1 + u ^ 2) =
              1 / √(1 + u ^ 2) * x 0 + u / √(1 + u ^ 2) * x 1 := by ring
          _ ≤ u / √(1 + u ^ 2) := hθU_le
      exact le_antisymm ((div_le_div_iff_of_pos_right hpos_sqrt).mp hdiv) hx_feas.1
    by_contra hne
    set θPerp : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![-u / √(1 + u ^ 2), 1 / √(1 + u ^ 2)]
    set c : ℝ := (-u * x 0 + x 1) / √(1 + u ^ 2)
    have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos_den.le
    have hx_decomp : x = r • example2DThetaU u + c • θPerp := by
      ext i
      fin_cases i
      · change x 0 = r * example2DThetaU u 0 + c * (-u / √(1 + u ^ 2))
        simp only [example2DThetaU_apply_zero, r, c]
        field_simp [hpos_sqrt.ne', hpos_den.ne']
        rw [hsq]
        nlinarith [h_line]
      · change x 1 = r * example2DThetaU u 1 + c * (1 / √(1 + u ^ 2))
        simp only [example2DThetaU_apply_one, r, c]
        field_simp [hpos_sqrt.ne', hpos_den.ne']
        rw [hsq]
        nlinarith [h_line]
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hne
      rw [hx_decomp, hc0, zero_smul, add_zero, ← example2DRobustOpt_eq_smul_thetaU]
    have hθPerp_norm : ‖θPerp‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      change √(|-u / √(1 + u ^ 2)| ^ 2 + |1 / √(1 + u ^ 2)| ^ 2) = 1
      simp only [sq_abs]
      have hsum : (-u / √(1 + u ^ 2)) ^ 2 + (1 / √(1 + u ^ 2)) ^ 2 = 1 := by
        field_simp [hpos_sqrt.ne']
        rw [Real.sq_sqrt hpos_den.le]
        ring
      rw [hsum, Real.sqrt_one]
    have horth : inner ℝ (example2DThetaU u) θPerp = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change (-u / √(1 + u ^ 2)) * example2DThetaU u 0 +
          (1 / √(1 + u ^ 2)) * example2DThetaU u 1 = 0
      simp only [example2DThetaU_apply_zero, example2DThetaU_apply_one]
      ring
    have horth' : inner ℝ θPerp (example2DThetaU u) = 0 := by
      rw [real_inner_comm]
      exact horth
    set s : ℝ := if 0 < c then 1 else -1
    have hsc : s * c = |c| := by
      dsimp only [s]
      split_ifs with hcpos
      · rw [one_mul, abs_of_pos hcpos]
      · push Not at hcpos
        rw [neg_one_mul, abs_of_nonpos hcpos]
    have hs_sq : s ^ 2 = 1 := by
      dsimp only [s]
      split_ifs <;> norm_num
    set ε : ℝ := min α (Real.arctan (|c| / r))
    have harctan_pos : 0 < Real.arctan (|c| / r) := by
      rw [← Real.arctan_zero, Real.arctan_lt_arctan_iff]
      exact div_pos (abs_pos.mpr hc_ne) hr_pos
    have hε_pos : 0 < ε := lt_min hα0 harctan_pos
    have hε_le_α : ε ≤ α := min_le_left _ _
    have hε_lt_pi_div_two : ε < Real.pi / 2 :=
      (min_le_right _ _).trans_lt (Real.arctan_lt_pi_div_two _)
    set θ : EuclideanSpace ℝ (Fin 2) :=
      Real.cos ε • example2DThetaU u + (s * Real.sin ε) • θPerp
    have hθ_norm : ‖θ‖ = 1 := by
      have horth_scaled :
          inner ℝ (Real.cos ε • example2DThetaU u) ((s * Real.sin ε) • θPerp) = 0 := by
        rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
      have hsq_norm : ‖θ‖ ^ 2 = 1 := by
        rw [show θ = Real.cos ε • example2DThetaU u + (s * Real.sin ε) • θPerp from rfl,
          norm_add_sq_real, horth_scaled, norm_smul, norm_smul, hθU_norm, hθPerp_norm,
          mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        calc
          Real.cos ε ^ 2 + 2 * 0 + (s * Real.sin ε) ^ 2
              = Real.cos ε ^ 2 + s ^ 2 * Real.sin ε ^ 2 := by ring
          _ = Real.cos ε ^ 2 + Real.sin ε ^ 2 := by rw [hs_sq, one_mul]
          _ = 1 := Real.cos_sq_add_sin_sq ε
      nlinarith [norm_nonneg θ]
    have hθ_cap : θ ∈ C := by
      rw [mem_sphericalCap_iff]
      refine ⟨hθ_norm, ?_⟩
      have hinner_eq : inner ℝ θ (example2DThetaU u) = Real.cos ε := by
        rw [show θ = Real.cos ε • example2DThetaU u + (s * Real.sin ε) • θPerp from rfl,
          inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
          horth', hθU_norm]
        simp
      rw [hinner_eq]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨hε_pos.le, hε_le_α.trans hα⟩ ⟨hα0.le, hα⟩ hε_le_α
    have hobj_gt : r < (example2DProblem u).obj θ x := by
      have hobj_eq : (example2DProblem u).obj θ x = r * Real.cos ε + |c| * Real.sin ε := by
        rw [example2DProblem_obj_eq_inner,
          show θ = Real.cos ε • example2DThetaU u + (s * Real.sin ε) • θPerp from rfl,
          hx_decomp, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth, horth',
          hθU_norm, hθPerp_norm]
        simp only [conj_trivial, one_pow, mul_one, mul_zero, add_zero, zero_add]
        calc
          Real.cos ε * r + s * Real.sin ε * c = r * Real.cos ε + (s * c) * Real.sin ε := by ring
          _ = r * Real.cos ε + |c| * Real.sin ε := by rw [hsc]
      rw [hobj_eq]
      have hhalf_pos : 0 < ε / 2 := half_pos hε_pos
      have hhalf_lt : ε / 2 < ε := half_lt_self hε_pos
      have hhalf_gt_neg : -(Real.pi / 2) < ε / 2 := by linarith [Real.pi_pos]
      have hε_gt_neg : -(Real.pi / 2) < ε := by linarith [Real.pi_pos]
      have htan_lt : Real.tan (ε / 2) < |c| / r := by
        calc
          Real.tan (ε / 2) < Real.tan ε :=
            Real.strictMonoOn_tan ⟨hhalf_gt_neg, hhalf_lt.trans hε_lt_pi_div_two⟩
              ⟨hε_gt_neg, hε_lt_pi_div_two⟩ hhalf_lt
          _ ≤ Real.tan (Real.arctan (|c| / r)) := by
            have hle_arc : ε ≤ Real.arctan (|c| / r) := min_le_right _ _
            exact Real.strictMonoOn_tan.monotoneOn ⟨hε_gt_neg, hε_lt_pi_div_two⟩
              (Real.arctan_mem_Ioo _) hle_arc
          _ = |c| / r := Real.tan_arctan _
      have hsin_half_pos : 0 < Real.sin (ε / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith [Real.pi_pos])
      have hcos_half_pos : 0 < Real.cos (ε / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨hhalf_gt_neg, by linarith⟩
      rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos_half_pos hr_pos] at htan_lt
      have hdiff_pos : 0 < 2 * Real.sin (ε / 2) *
          (|c| * Real.cos (ε / 2) - r * Real.sin (ε / 2)) :=
        mul_pos (mul_pos zero_lt_two hsin_half_pos) (by linarith)
      have hsin_double : Real.sin ε = 2 * Real.sin (ε / 2) * Real.cos (ε / 2) := by
        simpa [two_mul] using Real.sin_two_mul (ε / 2)
      have hcos_double : 1 - Real.cos ε = 2 * Real.sin (ε / 2) ^ 2 := by
        have h := Real.cos_two_mul' (ε / 2)
        have h2 : 2 * (ε / 2) = ε := by ring
        rw [h2] at h
        have hpy := Real.sin_sq_add_cos_sq (ε / 2)
        linarith
      have hid_trig : |c| * Real.sin ε - r * (1 - Real.cos ε) =
          2 * Real.sin (ε / 2) * (|c| * Real.cos (ε / 2) - r * Real.sin (ε / 2)) := by
        rw [hsin_double, hcos_double]
        ring
      linarith [hdiff_pos, hid_trig]
    have hle_rob : (example2DProblem u).obj θ x ≤ (example2DProblem u).robustObj C x :=
      (example2DProblem u).obj_le_robustObj hC_compact hθ_cap
    linarith
  · rintro rfl
    refine ⟨example2DRobustOpt_feasible hu.le, fun y hy ↦ ?_⟩
    rw [hx_rob_obj]
    exact hrob_ge y hy

/-- Exact actual optimality gap $\sqrt{2}(u - 1) / (2(1 + u^2))$ of the robust forward optimizer
relative to $(0, 1)$. -/
theorem example2D_robust_aog_eq (u : ℝ) :
    (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
        (fun _ ↦ example2DRobustOpt u) (fun _ ↦ example2DX01) =
      √2 * (u - 1) / (2 * (1 + u ^ 2)) := by
  rw [ForwardProblem.actualOptGap_def, integral_dirac, example2DProblem_obj, example2DProblem_obj,
    example2DThetaStar_def]
  simp only [example2DTheta_apply_zero, example2DTheta_apply_one,
    Real.cos_pi_div_four, Real.sin_pi_div_four,
    example2DRobustOpt_apply_zero, example2DRobustOpt_apply_one,
    example2DX01_apply_zero, example2DX01_apply_one, mul_zero, mul_one, zero_add]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  field_simp [hpos.ne']
  ring

/-- For $u > 1$, the actual optimality gap of the robust forward optimizer relative to any
ground-truth optimal decision equals $\sqrt{2}(u - 1) / (2(1 + u^2))$. -/
theorem example2D_robust_aog_eq_of_mem_optSet {u : ℝ} (hu : 1 < u)
    {xOptStar : Unit → EuclideanSpace ℝ (Fin 2)}
    (hxOpt : ∀ ω, xOptStar ω ∈ (example2DProblem u).optSet example2DThetaStar ()) :
    (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
        (fun _ ↦ example2DRobustOpt u) xOptStar =
      √2 * (u - 1) / (2 * (1 + u ^ 2)) := by
  have huniq : xOptStar = fun _ ↦ example2DX01 := by
    funext ω
    have hω := hxOpt ω
    rwa [example2D_optSet_thetaStar hu, Set.mem_singleton_iff] at hω
  rw [huniq]
  exact example2D_robust_aog_eq u

/-- For every $u > 1$, the actual optimality gap of the robust forward optimizer is strictly
positive. -/
theorem example2D_robust_aog_pos {u : ℝ} (hu : 1 < u) :
    0 < √2 * (u - 1) / (2 * (1 + u ^ 2)) := by
  have h1 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have h2 : 0 < u - 1 := sub_pos.mpr hu
  have h3 : 0 < 2 * (1 + u ^ 2) := by positivity
  exact div_pos (mul_pos h1 h2) h3

/-- Uniform strict upper bound $\sqrt{2}(u - 1) / (2(1 + u^2)) < 1 / 4$ for all $u \in \mathbb{R}$.
-/
theorem example2D_robust_aog_lt (u : ℝ) :
    √2 * (u - 1) / (2 * (1 + u ^ 2)) < 1 / 4 := by
  have hden : 0 < 2 * (1 + u ^ 2) := by positivity
  rw [div_lt_div_iff₀ hden (by positivity : (0 : ℝ) < 4)]
  have hsqrt : 1 < 2 * √2 := by
    have h8 : 1 < √8 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsq : √8 = 2 * √2 := by
      have : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    linarith
  have hid : 2 * (1 + u ^ 2) - 4 * (√2 * (u - 1)) =
      2 * ((u - √2) ^ 2 + (2 * √2 - 1)) := by
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    ring_nf
    rw [hsq]
    ring
  have hpos : 0 < 2 * ((u - √2) ^ 2 + (2 * √2 - 1)) := by
    have h1 : 0 ≤ (u - √2) ^ 2 := sq_nonneg _
    linarith
  linarith

/-- Uniform upper bound $\sqrt{2}(u - 1) / (2(1 + u^2)) \le \sqrt{2} / 4$ for all
$u \in \mathbb{R}$. -/
theorem example2D_robust_aog_le (u : ℝ) :
    √2 * (u - 1) / (2 * (1 + u ^ 2)) ≤ √2 / 4 := by
  have h14 : (1 : ℝ) / 4 ≤ √2 / 4 := by
    have h1 : (1 : ℝ) ≤ √2 := calc
      (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √2 := Real.sqrt_le_sqrt one_le_two
    linarith
  exact (example2D_robust_aog_lt u).le.trans h14

/-- Direct counterexample refuting $\mathrm{AOG} = 0$ for
$\mathbf{RFO}(\mathcal{C}(\theta_u, \alpha), u)$: for every $u > 1$ and $\alpha \in (0, \pi]$,
every robust optimal solution has strictly nonzero actual optimality gap. -/
theorem not_example2D_robust_aog_eq_zero {u α : ℝ} (hu : 1 < u) (hα0 : 0 < α)
    (hα : α ≤ Real.pi) :
    ∀ x ∈ (example2DProblem u).robustOptSet (sphericalCap (example2DThetaU u) α) (),
      (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
        (fun _ ↦ x) (fun _ ↦ example2DX01) ≠ 0 := by
  intro x hx
  rw [example2D_robustOptSet_eq hu hα0 hα, Set.mem_singleton_iff] at hx
  subst hx
  rw [example2D_robust_aog_eq u]
  exact (example2D_robust_aog_pos hu).ne'

/-- Disproof of the asymptotic claim $\mathbb{P}[\mathrm{AOG}(\bar{x}_{\mathrm{CIO}}) = 0] \to 1$:
for any $u > 1$, $\alpha \in (0, \pi]$, and empirical IO minimizer $\bar{\theta}_N$ selecting a
robust solution $x_{\mathrm{CIO}, N}$, the probability that its actual optimality gap vanishes tends
to $0$ as $N \to \infty$. -/
theorem tendsto_example2D_robust_aog_eq_zero_eq_zero {u α : ℝ} (hu : 1 < u)
    (hα0 : 0 < α) (hα : α ≤ Real.pi)
    (θBar : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (xCIO : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (hmin : ∀ N : ℕ, 1 ≤ N → ∀ δ : Fin N → ℝ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
      θBar N δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar N δ) ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u))
    (hxCIO : ∀ N δ, xCIO N δ ∈
      (example2DProblem u).robustOptSet (sphericalCap (θBar N δ) α) ()) :
    Tendsto (fun N : ℕ ↦
        (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
          {δ | (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
            (fun _ ↦ xCIO N δ) (fun _ ↦ example2DX01) = 0})
      atTop (nhds 0) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hle_tail : ∀ N : ℕ, 1 ≤ N →
      (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
        {δ | (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
          (fun _ ↦ xCIO N δ) (fun _ ↦ example2DX01) = 0} ≤
      (2 * example2DDeltaU u / Real.pi) ^ N + (1 - 2 * example2DDeltaU u / Real.pi) ^ N := by
    intro N hN
    set μN := Measure.pi (fun _ : Fin N ↦ example2DAngleMeasure)
    set E : Set (Fin N → ℝ) := {δ | (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) ∧
      (∃ k, δ k ≤ example2DDeltaU u) ∧ (∃ k, example2DDeltaU u < δ k)}
    set S_zero : Set (Fin N → ℝ) := {δ |
      (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
        (fun _ ↦ xCIO N δ) (fun _ ↦ example2DX01) = 0}
    obtain ⟨hE_meas, hE_eq⟩ := example2D_mixedSample_measureReal hu0 hN
    have hE_sub := example2D_mixedSample_subset_eq_thetaU hu hN (θBar N) (hmin N hN)
    have hdisj : Disjoint S_zero E := by
      rw [Set.disjoint_left]
      intro δ h0 hE
      have hest : θBar N δ = example2DThetaU u := hE_sub hE
      have hx_mem := hxCIO N δ
      rw [hest] at hx_mem
      exact not_example2D_robust_aog_eq_zero hu hα0 hα (xCIO N δ) hx_mem h0
    have hcompl : μN.real Eᶜ =
        (2 * example2DDeltaU u / Real.pi) ^ N + (1 - 2 * example2DDeltaU u / Real.pi) ^ N := by
      rw [measureReal_compl hE_meas, probReal_univ, hE_eq]
      ring
    exact (measureReal_mono hdisj.subset_compl_right).trans_eq hcompl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_example2D_tail_prob hu0) ?_ ?_
  · filter_upwards with N
    exact measureReal_nonneg
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact hle_tail N hN

/-- Repaired asymptotic actual optimality gap convergence for the robustified pipeline: for every
$u > 1$ and $\alpha \in (0, \pi]$, the probability that the conformal IO policy achieves the exact
uniformly bounded gap $\mathrm{AOG} = \sqrt{2}(u - 1) / (2(1 + u^2)) < 1 / 4$ converges to $1$ as
$N \to \infty$. -/
theorem tendsto_example2D_robust_aog {u α : ℝ} (hu : 1 < u) (hα0 : 0 < α) (hα : α ≤ Real.pi)
    (θBar : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (xCIO : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (hmin : ∀ N : ℕ, 1 ≤ N → ∀ δ : Fin N → ℝ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
      θBar N δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar N δ) ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u))
    (hxCIO : ∀ N δ, xCIO N δ ∈
      (example2DProblem u).robustOptSet (sphericalCap (θBar N δ) α) ()) :
    Tendsto (fun N : ℕ ↦
        (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
          {δ | (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
              (fun _ ↦ xCIO N δ) (fun _ ↦ example2DX01) =
            √2 * (u - 1) / (2 * (1 + u ^ 2)) ∧
            (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
              (fun _ ↦ xCIO N δ) (fun _ ↦ example2DX01) < 1 / 4})
      atTop (nhds 1) := by
  have hsub : ∀ N : ℕ,
      {δ | θBar N δ = example2DThetaU u} ⊆
        {δ | (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
            (fun _ ↦ xCIO N δ) (fun _ ↦ example2DX01) =
          √2 * (u - 1) / (2 * (1 + u ^ 2)) ∧
          (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
            (fun _ ↦ xCIO N δ) (fun _ ↦ example2DX01) < 1 / 4} := by
    intro N δ hδ
    have hx_mem := hxCIO N δ
    rw [hδ, example2D_robustOptSet_eq hu hα0 hα, Set.mem_singleton_iff] at hx_mem
    have haog : (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
        (fun _ ↦ xCIO N δ) (fun _ ↦ example2DX01) = √2 * (u - 1) / (2 * (1 + u ^ 2)) := by
      rw [hx_mem]
      exact example2D_robust_aog_eq u
    exact ⟨haog, haog ▸ example2D_robust_aog_lt u⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_example2D_io_est hu θBar hmin)
    tendsto_const_nhds ?_ ?_
  · filter_upwards with N
    exact measureReal_mono (hsub N)
  · filter_upwards with N
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)

private lemma intervalIntegral_ite_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    ∫ x in a..c, (if x ≤ b then f x else g x) =
      (∫ x in a..b, f x) + ∫ x in b..c, g x := by
  have hint_f : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hint_g : IntervalIntegrable g volume b c := hg.intervalIntegrable b c
  have h_ae1 : ∀ᵐ x ∂volume.restrict (Set.uIoc a b),
      f x = (if x ≤ b then f x else g x) := by
    rw [Set.uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp [hx.2]
  have h_ae2 : ∀ᵐ x ∂volume.restrict (Set.uIoc b c),
      g x = (if x ≤ b then f x else g x) := by
    rw [Set.uIoc_of_le hbc, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [hx.1.not_ge]
  have hint1 : IntervalIntegrable (fun x ↦ if x ≤ b then f x else g x) volume a b :=
    hint_f.congr_ae h_ae1
  have hint2 : IntervalIntegrable (fun x ↦ if x ≤ b then f x else g x) volume b c :=
    hint_g.congr_ae h_ae2
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  · exact intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mp (h_ae1.mono fun x hx ↦ hx.symm))
  · exact intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mp (h_ae2.mono fun x hx ↦ hx.symm))

/-- Exact perceived optimality gap $(2 / \pi)(\sqrt{1 + u^2} - (1 + u^3) / (1 + u^2))$ of the
robust forward optimizer for $u > 1$. -/
theorem example2D_robust_pog_eq {u : ℝ} (hu : 1 < u) :
    (example2DProblem u).perceivedOptGap example2DAngleMeasure example2DTheta
        (fun _ ↦ example2DRobustOpt u)
        (fun δ ↦ if δ ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) =
      (2 / Real.pi) * (√(1 + u ^ 2) - (1 + u ^ 3) / (1 + u ^ 2)) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two hu0
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [ForwardProblem.perceivedOptGap_def, example2DAngleMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  have hintegrand : ∀ δ : ℝ,
      (example2DProblem u).obj (example2DTheta δ) (example2DRobustOpt u) -
        (example2DProblem u).obj (example2DTheta δ)
          (if δ ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) =
      if δ ≤ example2DDeltaU u then
        (u / (1 + u ^ 2)) * Real.cos δ - (1 / (1 + u ^ 2)) * Real.sin δ
      else
        -(u ^ 3 / (1 + u ^ 2)) * Real.cos δ + (u ^ 2 / (1 + u ^ 2)) * Real.sin δ := by
    intro δ
    rw [example2DProblem_obj, example2DProblem_obj]
    simp only [example2DTheta_apply_zero, example2DTheta_apply_one,
      example2DRobustOpt_apply_zero, example2DRobustOpt_apply_one]
    split_ifs
    · simp only [example2DX01_apply_zero, example2DX01_apply_one, mul_zero, mul_one, zero_add]
      field_simp [hpos.ne']
      ring
    · simp only [example2DXu0_apply_zero, example2DXu0_apply_one, mul_zero, add_zero]
      field_simp [hpos.ne']
      ring
  simp_rw [hintegrand]
  congr 1
  rw [intervalIntegral_ite_le hmem.1.le hmem.2.le
    (fun δ ↦ (u / (1 + u ^ 2)) * Real.cos δ - (1 / (1 + u ^ 2)) * Real.sin δ)
    (fun δ ↦ -(u ^ 3 / (1 + u ^ 2)) * Real.cos δ + (u ^ 2 / (1 + u ^ 2)) * Real.sin δ)
    (by fun_prop) (by fun_prop)]
  have htheta := example2DThetaU_eq_example2DTheta hu0.le
  have hcos_du : Real.cos (example2DDeltaU u) = 1 / √(1 + u ^ 2) := by
    simpa using congrArg (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) htheta.symm
  have hsin_du : Real.sin (example2DDeltaU u) = u / √(1 + u ^ 2) := by
    simpa using congrArg (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) htheta.symm
  have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
  have hint1 : ∫ δ in (0 : ℝ)..example2DDeltaU u,
      ((u / (1 + u ^ 2)) * Real.cos δ - (1 / (1 + u ^ 2)) * Real.sin δ) =
      1 / √(1 + u ^ 2) - 1 / (1 + u ^ 2) := by
    rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos, integral_sin,
      Real.sin_zero, Real.cos_zero, hsin_du, hcos_du]
    field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
    ring
  have hint2 : ∫ δ in example2DDeltaU u..Real.pi / 2,
      (-(u ^ 3 / (1 + u ^ 2)) * Real.cos δ + (u ^ 2 / (1 + u ^ 2)) * Real.sin δ) =
      u ^ 2 / √(1 + u ^ 2) - u ^ 3 / (1 + u ^ 2) := by
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos, integral_sin,
      Real.sin_pi_div_two, Real.cos_pi_div_two, hsin_du, hcos_du]
    field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
    ring
  rw [hint1, hint2]
  have hsq_mul : √(1 + u ^ 2) * √(1 + u ^ 2) = 1 + u ^ 2 := Real.mul_self_sqrt hpos.le
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
  nlinarith [hsq, hsq_mul]

/-- Uniform upper bound on the robust forward optimizer's perceived optimality gap: for every
$u > 1$, $\mathrm{POG} < \pi / (2 \sqrt{2})$. -/
theorem example2D_robust_pog_lt {u : ℝ} (hu : 1 < u) :
    (2 / Real.pi) * (√(1 + u ^ 2) - (1 + u ^ 3) / (1 + u ^ 2)) < Real.pi / (2 * √2) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hsqrt_lt : √(1 + u ^ 2) < u + 1 / (2 * u) := by
    refine Real.sqrt_lt' (by positivity) |>.mpr ?_
    have hsq_pos : 0 < 1 / (4 * u ^ 2) := by positivity
    have hid : (u + 1 / (2 * u)) ^ 2 = 1 + u ^ 2 + 1 / (4 * u ^ 2) := by
      field_simp [hu0.ne']
      ring
    linarith
  have h1 : (u - 1) / (1 + u ^ 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ hpos (by positivity : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (u - 1)]
  have h2 : 1 / (2 * u) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity : (0 : ℝ) < 2)]
    linarith
  have hdiff_eq : u - (1 + u ^ 3) / (1 + u ^ 2) = (u - 1) / (1 + u ^ 2) := by
    field_simp [hpos.ne']
    ring
  have hlt1 : √(1 + u ^ 2) - (1 + u ^ 3) / (1 + u ^ 2) < 1 := by
    linarith
  have hmul : (2 / Real.pi) * (√(1 + u ^ 2) - (1 + u ^ 3) / (1 + u ^ 2)) < 2 / Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hlt1 (by positivity : 0 < 2 / Real.pi)
  have hpi_bound : 2 / Real.pi < Real.pi / (2 * √2) := by
    have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
    have hsqrt2_lt : √2 < 2 := by
      calc
        √2 < √(2 ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
        _ = 2 := Real.sqrt_sq zero_le_two
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    rw [div_lt_div_iff₀ Real.pi_pos (by positivity)]
    nlinarith
  exact hmul.trans hpi_bound

/-- Asymptotic perceived optimality gap bound for the robustified conformal IO pipeline: for every
$u > 1$ and $\alpha \in (0, \pi]$,
$\mathbb{P}[\mathrm{POG}(x_{\mathrm{CIO}, N}) < \pi / (2\sqrt{2})] \to 1$ as $N \to \infty$. -/
theorem tendsto_example2D_robust_pog {u α : ℝ} (hu : 1 < u) (hα0 : 0 < α) (hα : α ≤ Real.pi)
    (θBar : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (xCIO : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (hmin : ∀ N : ℕ, 1 ≤ N → ∀ δ : Fin N → ℝ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
      θBar N δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar N δ) ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u))
    (hxCIO : ∀ N δ, xCIO N δ ∈
      (example2DProblem u).robustOptSet (sphericalCap (θBar N δ) α) ()) :
    Tendsto (fun N : ℕ ↦
        (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
          {δ | (example2DProblem u).perceivedOptGap example2DAngleMeasure example2DTheta
              (fun _ ↦ xCIO N δ)
              (fun γ ↦ if γ ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) <
            Real.pi / (2 * √2)})
      atTop (nhds 1) := by
  have hsub : ∀ N : ℕ,
      {δ | θBar N δ = example2DThetaU u} ⊆
        {δ | (example2DProblem u).perceivedOptGap example2DAngleMeasure example2DTheta
            (fun _ ↦ xCIO N δ)
            (fun γ ↦ if γ ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) <
          Real.pi / (2 * √2)} := by
    intro N δ hδ
    have hx_mem := hxCIO N δ
    rw [hδ, example2D_robustOptSet_eq hu hα0 hα, Set.mem_singleton_iff] at hx_mem
    change (example2DProblem u).perceivedOptGap example2DAngleMeasure example2DTheta
        (fun _ ↦ xCIO N δ) _ < _
    rw [hx_mem, example2D_robust_pog_eq hu]
    exact example2D_robust_pog_lt hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_example2D_io_est hu θBar hmin)
    tendsto_const_nhds ?_ ?_
  · filter_upwards with N
    exact measureReal_mono (hsub N)
  · filter_upwards with N
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)

/-- Combined repaired asymptotic AOG and POG convergence for the robustified conformal IO pipeline:
for every $u > 1$ and $\alpha \in (0, \pi]$, both
$\mathbb{P}[\mathrm{AOG}(x_{\mathrm{CIO}, N}) = \sqrt{2}(u - 1) / (2(1 + u^2)) < 1 / 4] \to 1$
and $\mathbb{P}[\mathrm{POG}(x_{\mathrm{CIO}, N}) < \pi / (2\sqrt{2})] \to 1$ as $N \to \infty$. -/
theorem tendsto_example2D_robust_aog_pog {u α : ℝ} (hu : 1 < u) (hα0 : 0 < α) (hα : α ≤ Real.pi)
    (θBar : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (xCIO : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (hmin : ∀ N : ℕ, 1 ≤ N → ∀ δ : Fin N → ℝ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
      θBar N δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar N δ) ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u))
    (hxCIO : ∀ N δ, xCIO N δ ∈
      (example2DProblem u).robustOptSet (sphericalCap (θBar N δ) α) ()) :
    Tendsto (fun N : ℕ ↦
        (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
          {δ | (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
              (fun _ ↦ xCIO N δ) (fun _ ↦ example2DX01) =
            √2 * (u - 1) / (2 * (1 + u ^ 2)) ∧
            (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
              (fun _ ↦ xCIO N δ) (fun _ ↦ example2DX01) < 1 / 4})
      atTop (nhds 1) ∧
    Tendsto (fun N : ℕ ↦
        (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
          {δ | (example2DProblem u).perceivedOptGap example2DAngleMeasure example2DTheta
              (fun _ ↦ xCIO N δ)
              (fun γ ↦ if γ ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) <
            Real.pi / (2 * √2)})
      atTop (nhds 1) :=
  ⟨tendsto_example2D_robust_aog hu hα0 hα θBar xCIO hmin hxCIO,
   tendsto_example2D_robust_pog hu hα0 hα θBar xCIO hmin hxCIO⟩

/-- Exact perceived optimality gap $(2 / \pi)(\sqrt{1 + u^2} - (1 + u^3) / (1 + u^2))$ of the
robust forward optimizer for $u > 1$ with respect to any `optSet`-valued observed decision policy
`xHat` (independent of tie-breaking at $\delta_u$). -/
theorem example2D_robust_pog_eq_of_mem_optSet {u : ℝ} (hu : 1 < u)
    {xHat : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxHat : ∀ δ ∈ Set.Ioo 0 (Real.pi / 2),
      xHat δ ∈ (example2DProblem u).optSet (example2DTheta δ) ()) :
    (example2DProblem u).perceivedOptGap example2DAngleMeasure example2DTheta
        (fun _ ↦ example2DRobustOpt u) xHat =
      (2 / Real.pi) * (√(1 + u ^ 2) - (1 + u ^ 3) / (1 + u ^ 2)) := by
  rw [← example2D_robust_pog_eq hu, ForwardProblem.perceivedOptGap_def,
    ForwardProblem.perceivedOptGap_def]
  refine integral_congr_ae ?_
  filter_upwards [example2DAngleMeasure_ae_ne_deltaU u] with δ ⟨hδ_mem, hδ_ne⟩
  have hx_eq : xHat δ = if δ ≤ example2DDeltaU u then example2DX01 else example2DXu0 u := by
    rcases lt_or_gt_of_ne hδ_ne with hlt | hgt
    · simp only [hlt.le, ↓reduceIte]
      have hmem := hxHat δ hδ_mem
      rwa [example2D_optSet_lt hu ⟨hδ_mem.1, hlt⟩, Set.mem_singleton_iff] at hmem
    · simp only [hgt.not_ge, ↓reduceIte]
      have hmem := hxHat δ hδ_mem
      rwa [example2D_optSet_gt hu ⟨hgt, hδ_mem.2⟩, Set.mem_singleton_iff] at hmem
  rw [hx_eq]

/-- Disproof of the asymptotic claim $\mathbb{P}[\mathrm{AOG}(\bar{x}_{\mathrm{CIO}}) = 0] \to 1$
under arbitrary `optSet`-valued training decisions `xTrain` and ground-truth optimal decisions
`xOptStar`: for any $u > 1$ and $\alpha \in (0, \pi]$, the probability that the actual optimality
gap vanishes tends to $0$ as $N \to \infty$. -/
theorem tendsto_example2D_robust_aog_eq_zero_eq_zero_of_mem_optSet {u α : ℝ} (hu : 1 < u)
    (hα0 : 0 < α) (hα : α ≤ Real.pi)
    (xTrain : ∀ N : ℕ, (Fin N → ℝ) → Fin N → EuclideanSpace ℝ (Fin 2))
    (hxTrain : ∀ N δ k, δ k ∈ Set.Ioo 0 (Real.pi / 2) →
      xTrain N δ k ∈ (example2DProblem u).optSet (example2DTheta (δ k)) ())
    (xOptStar : Unit → EuclideanSpace ℝ (Fin 2))
    (hxOptStar : ∀ ω, xOptStar ω ∈ (example2DProblem u).optSet example2DThetaStar ())
    (θBar : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (xCIO : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (hmin : ∀ N : ℕ, 1 ≤ N → ∀ δ : Fin N → ℝ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
      θBar N δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar N δ) ()
          (xTrain N δ k) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ () (xTrain N δ k))
    (hxCIO : ∀ N δ, xCIO N δ ∈
      (example2DProblem u).robustOptSet (sphericalCap (θBar N δ) α) ()) :
    Tendsto (fun N : ℕ ↦
        (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
          {δ | (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
            (fun _ ↦ xCIO N δ) xOptStar = 0})
      atTop (nhds 0) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hle_tail : ∀ N : ℕ, 1 ≤ N →
      (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
        {δ | (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
          (fun _ ↦ xCIO N δ) xOptStar = 0} ≤
      (2 * example2DDeltaU u / Real.pi) ^ N + (1 - 2 * example2DDeltaU u / Real.pi) ^ N := by
    intro N hN
    let μN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ example2DAngleMeasure
    let E : Set (Fin N → ℝ) := {δ | (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) ∧
      (∃ k, δ k ≤ example2DDeltaU u) ∧ (∃ k, example2DDeltaU u < δ k)}
    let Z : Set (Fin N → ℝ) := ⋃ k : Fin N, (fun δ : Fin N → ℝ ↦ δ k) ⁻¹' {example2DDeltaU u}
    obtain ⟨hE_meas, hE_eq⟩ := example2D_mixedSample_measureReal hu0 hN
    have hZ_meas : MeasurableSet Z :=
      MeasurableSet.iUnion fun k ↦ measurable_pi_apply k (measurableSet_singleton _)
    have hZ_null : μN Z = 0 := by
      refine measure_iUnion_null fun k ↦ ?_
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ example2DAngleMeasure) k
      rw [hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
      exact example2DAngleMeasure_singleton (example2DDeltaU u)
    have hEZ_meas : MeasurableSet (E \ Z) := hE_meas.diff hZ_meas
    have hEZ_eq : μN.real (E \ Z) = μN.real E := by
      rw [measureReal_def, measureReal_def, measure_sdiff_null hZ_null]
    have hsub_compl :
        {δ | (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
          (fun _ ↦ xCIO N δ) xOptStar = 0} ⊆ (E \ Z)ᶜ := by
      rintro δ h0 ⟨⟨hS, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩, hnotZ⟩
      have hne_k : ∀ k : Fin N, δ k ≠ example2DDeltaU u := fun k hk_eq ↦
        hnotZ (Set.mem_iUnion.mpr ⟨k, hk_eq⟩)
      obtain ⟨hθ_mem, hθ_min⟩ := hmin N hN δ hS
      have hest : θBar N δ = example2DThetaU u := by
        refine example2D_eq_thetaU_of_minimizes_sample hu hN ?_ ?_ ?_ hθ_mem hθ_min
        · intro k
          rcases lt_or_gt_of_ne (hne_k k) with hlt | hgt
          · left
            have hmem := hxTrain N δ k (hS k)
            rwa [example2D_optSet_lt hu ⟨(hS k).1, hlt⟩, Set.mem_singleton_iff] at hmem
          · right
            have hmem := hxTrain N δ k (hS k)
            rwa [example2D_optSet_gt hu ⟨hgt, (hS k).2⟩, Set.mem_singleton_iff] at hmem
        · refine ⟨k₁, ?_⟩
          have hlt : δ k₁ < example2DDeltaU u := lt_of_le_of_ne hk₁ (hne_k k₁)
          have hmem := hxTrain N δ k₁ (hS k₁)
          rwa [example2D_optSet_lt hu ⟨(hS k₁).1, hlt⟩, Set.mem_singleton_iff] at hmem
        · refine ⟨k₂, ?_⟩
          have hmem := hxTrain N δ k₂ (hS k₂)
          rwa [example2D_optSet_gt hu ⟨hk₂, (hS k₂).2⟩, Set.mem_singleton_iff] at hmem
      have hx_mem := hxCIO N δ
      rw [hest, example2D_robustOptSet_eq hu hα0 hα, Set.mem_singleton_iff] at hx_mem
      have haog : (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
          (fun _ ↦ xCIO N δ) xOptStar = √2 * (u - 1) / (2 * (1 + u ^ 2)) := by
        rw [hx_mem]
        exact example2D_robust_aog_eq_of_mem_optSet hu hxOptStar
      have hpos := example2D_robust_aog_pos hu
      exact hpos.ne' (haog.symm.trans h0)
    have hcompl : μN.real (E \ Z)ᶜ =
        (2 * example2DDeltaU u / Real.pi) ^ N + (1 - 2 * example2DDeltaU u / Real.pi) ^ N := by
      rw [measureReal_compl hEZ_meas, probReal_univ, hEZ_eq, hE_eq]
      ring
    exact (measureReal_mono hsub_compl).trans_eq hcompl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_example2D_tail_prob hu0) ?_ ?_
  · filter_upwards with N
    exact measureReal_nonneg
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact hle_tail N hN

/-- Combined repaired asymptotic AOG and POG convergence for the robustified conformal IO pipeline
under arbitrary `optSet`-valued training decisions `xTrain`, test decisions `xHat`, and ground-truth
optimal decisions `xOptStar`. -/
theorem tendsto_example2D_robust_aog_pog_of_mem_optSet {u α : ℝ} (hu : 1 < u)
    (hα0 : 0 < α) (hα : α ≤ Real.pi)
    (xTrain : ∀ N : ℕ, (Fin N → ℝ) → Fin N → EuclideanSpace ℝ (Fin 2))
    (hxTrain : ∀ N δ k, δ k ∈ Set.Ioo 0 (Real.pi / 2) →
      xTrain N δ k ∈ (example2DProblem u).optSet (example2DTheta (δ k)) ())
    (xOptStar : Unit → EuclideanSpace ℝ (Fin 2))
    (hxOptStar : ∀ ω, xOptStar ω ∈ (example2DProblem u).optSet example2DThetaStar ())
    (xHat : ℝ → EuclideanSpace ℝ (Fin 2))
    (hxHat : ∀ δ ∈ Set.Ioo 0 (Real.pi / 2),
      xHat δ ∈ (example2DProblem u).optSet (example2DTheta δ) ())
    (θBar : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (xCIO : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (hmin : ∀ N : ℕ, 1 ≤ N → ∀ δ : Fin N → ℝ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
      θBar N δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar N δ) ()
          (xTrain N δ k) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ () (xTrain N δ k))
    (hxCIO : ∀ N δ, xCIO N δ ∈
      (example2DProblem u).robustOptSet (sphericalCap (θBar N δ) α) ()) :
    Tendsto (fun N : ℕ ↦
        (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
          {δ | (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
              (fun _ ↦ xCIO N δ) xOptStar =
            √2 * (u - 1) / (2 * (1 + u ^ 2)) ∧
            (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
              (fun _ ↦ xCIO N δ) xOptStar < 1 / 4})
      atTop (nhds 1) ∧
    Tendsto (fun N : ℕ ↦
        (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
          {δ | (example2DProblem u).perceivedOptGap example2DAngleMeasure example2DTheta
              (fun _ ↦ xCIO N δ) xHat <
            Real.pi / (2 * √2)})
      atTop (nhds 1) := by
  have hest := tendsto_example2D_io_est_of_mem_optSet hu xTrain hxTrain θBar hmin
  constructor
  · have hsub : ∀ N : ℕ,
        {δ | θBar N δ = example2DThetaU u} ⊆
          {δ | (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
              (fun _ ↦ xCIO N δ) xOptStar =
            √2 * (u - 1) / (2 * (1 + u ^ 2)) ∧
            (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
              (fun _ ↦ xCIO N δ) xOptStar < 1 / 4} := by
      intro N δ hδ
      have hx_mem := hxCIO N δ
      rw [hδ, example2D_robustOptSet_eq hu hα0 hα, Set.mem_singleton_iff] at hx_mem
      have haog : (example2DProblem u).actualOptGap (Measure.dirac ()) example2DThetaStar
          (fun _ ↦ xCIO N δ) xOptStar = √2 * (u - 1) / (2 * (1 + u ^ 2)) := by
        rw [hx_mem]
        exact example2D_robust_aog_eq_of_mem_optSet hu hxOptStar
      exact ⟨haog, haog ▸ example2D_robust_aog_lt u⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hest tendsto_const_nhds ?_ ?_
    · filter_upwards with N
      exact measureReal_mono (hsub N)
    · filter_upwards with N
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
  · have hsub : ∀ N : ℕ,
        {δ | θBar N δ = example2DThetaU u} ⊆
          {δ | (example2DProblem u).perceivedOptGap example2DAngleMeasure example2DTheta
              (fun _ ↦ xCIO N δ) xHat <
            Real.pi / (2 * √2)} := by
      intro N δ hδ
      have hx_mem := hxCIO N δ
      rw [hδ, example2D_robustOptSet_eq hu hα0 hα, Set.mem_singleton_iff] at hx_mem
      change (example2DProblem u).perceivedOptGap example2DAngleMeasure example2DTheta
          (fun _ ↦ xCIO N δ) xHat < _
      rw [hx_mem, example2D_robust_pog_eq_of_mem_optSet hu hxHat]
      exact example2D_robust_pog_lt hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hest tendsto_const_nhds ?_ ?_
    · filter_upwards with N
      exact measureReal_mono (hsub N)
    · filter_upwards with N
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)

end Papers.arxiv_2402_01489
