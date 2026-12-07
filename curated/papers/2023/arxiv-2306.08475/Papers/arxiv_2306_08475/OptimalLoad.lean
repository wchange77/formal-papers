module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Crosara, Nicola Laurenti, Leonardo
   Badia, "It Is Rude to Ask a Sensor Its Age-of-Information: Status Updates Against an
   Eavesdropping Node", arXiv:2306.08475 (v1), https://arxiv.org/abs/2306.08475v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08475.Defs
public import Papers.arxiv_2306_08475.SmallEavesdropping

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Optimal Offered Load and Asymptotics for Confidentiality-Aware AoI

Existence, structural bounds, exact $\beta = 1$ solution, asymptotic limits, and errata
counterexamples for the confidentiality-aware status-update optimization problem of Crosara,
Laurenti, and Badia (`arXiv:2306.08475v1`):

1. **Existence and definition of optimal offered load**: continuity of the zero-extended Bergson
   objective on $[0, 1]$ implies existence of an interior maximizer
   $\rho^\star \in (0, 1)$, defining `optimalLoad β a`.
2. **Upper bound $\rho^\star \le \rho_{\mathrm{AoI}}^\star$ and exact $\beta = 1$ solution**:
   strict antitonicity of $f(\beta, a, \cdot)$ on $[\rho_{\mathrm{AoI}}^\star, 1)$ implies
   $\rho^\star \le \rho_{\mathrm{AoI}}^\star$ for all $\beta \in (0, 1]$ and $a > 0$, strict
   inequality $\rho^\star < \rho_{\mathrm{AoI}}^\star$ whenever $\beta < 1$, and exact equality
   $\rho^\star = \rho_{\mathrm{AoI}}^\star$ when $\beta = 1$.
3. **Asymptotic regimes in $a$ and $\beta$**:
   - $\lim_{a \to +\infty} f(\beta, a, \rho^\star) = 0$ and
     $\lim_{a \to +\infty} \rho^\star = \rho_{\mathrm{AoI}}^\star$ for $\beta \in (0, 1]$;
   - $\lim_{a \to 0^+} f(\beta, a, \rho^\star) = \beta^{-1}$ for $\beta \in (0, 1]$ and
     $\lim_{a \to 0^+} \rho^\star = 0$ for $\beta \in (0, 1)$;
   - $\lim_{\beta \to 0^+} \rho^\star(\beta, a) = \tilde{\rho}(a)$ for $a > 0$.
4. **Errata counterexamples**: explicit disproofs of three algebraic/numerical discrepancies in
   the source paper.

## Main declarations

- `Papers.arxiv_2306_08475.exists_optimalLoad`, `Papers.arxiv_2306_08475.optimalLoad`,
  `Papers.arxiv_2306_08475.optimalLoad_mem_Ioo`,
  `Papers.arxiv_2306_08475.isMaxOn_bergsonObjective_optimalLoad`.
- `Papers.arxiv_2306_08475.strictAntiOn_bergsonObjective_Ico`,
  `Papers.arxiv_2306_08475.optimalLoad_le_mm1NormOptLoad`,
  `Papers.arxiv_2306_08475.optimalLoad_lt_mm1NormOptLoad`,
  `Papers.arxiv_2306_08475.isMaxOn_bergsonObjective_one_iff`,
  `Papers.arxiv_2306_08475.optimalLoad_one_eq`.
- `Papers.arxiv_2306_08475.tendsto_bergsonObjective_optimalLoad_atTop`,
  `Papers.arxiv_2306_08475.tendsto_bergsonObjective_optimalLoad_zero_right`,
  `Papers.arxiv_2306_08475.tendsto_optimalLoad_atTop`,
  `Papers.arxiv_2306_08475.tendsto_optimalLoad_zero_right`,
  `Papers.arxiv_2306_08475.tendsto_optimalLoad_beta_zero_right`.
- `Papers.arxiv_2306_08475.errata_factored_sign_counterexample`,
  `Papers.arxiv_2306_08475.errata_unit_weight_poly_counterexample`,
  `Papers.arxiv_2306_08475.errata_opt_load_rounding_counterexample`.

## Source correspondence

`PaperBalkanCom.tex` (`arXiv:2306.08475v1`):
- `\label{eqn:objfun}` (Section IV-B, lines 224–229): existence and definition of $\rho^\star$.
- Section V, lines 276 and 317: $\rho^\star \le \rho_{\mathrm{AoI}}^\star$ and
  $\rho^\star = \rho_{\mathrm{AoI}}^\star$ at $\beta = 1$.
- Equations `(314)`, `(333)`, `(335)`, `(353)` (Section V): limits as $a \to +\infty$ and
  $a \to 0^+$.

## Formalization Notes

1. `PaperBalkanCom.tex:226`: factored expression has opposite sign on
   $(0, 1)$ (`errata_factored_sign_counterexample`).
2. `PaperBalkanCom.tex:256`: polynomial $3(\rho^2 - 2)(\rho^2 + 1) + 1$ for $a = 1$ disagrees with
   $g(\rho)$ in `(240)` (`errata_unit_weight_poly_counterexample`).
3. `PaperBalkanCom.tex:276, 283, 301, 314, 317, 355`: $\rho_{\mathrm{AoI}}^\star \approx 0.531$ is
   treated as exact equality (`errata_opt_load_rounding_counterexample`).
-/

public section

noncomputable section

open Filter Set Topology ProbabilityTheory

namespace Papers.arxiv_2306_08475

private lemma mul_lt_one_of_le_one_of_lt_one {β ρ : ℝ} (hβ1 : β ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : β * ρ < 1 := by
  nlinarith

/-! ### 1. Existence and Definition of Optimal Offered Load -/

section OptimalLoadExistence

private lemma continuousOn_extendZero_bergsonObjective {β a : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) :
    ContinuousOn (fun ρ ↦ if ρ ∈ Ioo (0 : ℝ) 1 then bergsonObjective β a ρ else 0)
      (Icc 0 1) := by
  intro ρ hρ
  rcases eq_or_lt_of_le hρ.1 with rfl | hρ0
  · rw [ContinuousWithinAt, ite_eq_right_iff.mpr (by simp), Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_bergsonObjective_zero_right hβ0 hβ1 ha) ε hε
    refine ⟨min δ 1, lt_min hδ0 zero_lt_one, ?_⟩
    intro x hx hdist
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [ite_eq_right_iff.mpr (by simp), dist_self]
      exact hε
    · have hx1 : x < 1 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hdist
        exact lt_of_lt_of_le hdist (min_le_right δ 1)
      rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot ⟨hx0, hx1⟩))]
      exact hδ hx0 (lt_of_lt_of_le hdist (min_le_left δ 1))
  · rcases eq_or_lt_of_le hρ.2 with rfl | hρ1
    · rw [ContinuousWithinAt, ite_eq_right_iff.mpr (by simp), Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_bergsonObjective_one_left hβ0 hβ1 ha) ε hε
      refine ⟨min δ 1, lt_min hδ0 zero_lt_one, ?_⟩
      intro x hx hdist
      rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · rw [ite_eq_right_iff.mpr (by simp), dist_self]
        exact hε
      · have hx0 : 0 < x := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx1)] at hdist
          linarith [min_le_right δ 1]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot ⟨hx0, hx1⟩))]
        exact hδ hx1 (lt_of_lt_of_le hdist (min_le_left δ 1))
    · have hcont_at : ContinuousAt (bergsonObjective β a) ρ :=
        (continuousOn_bergsonObjective hβ0 hβ1).continuousAt (Ioo_mem_nhds hρ0 hρ1)
      have heq : (fun x ↦ if x ∈ Ioo (0 : ℝ) 1 then bergsonObjective β a x else 0) =ᶠ[𝓝 ρ]
          bergsonObjective β a := by
        filter_upwards [Ioo_mem_nhds hρ0 hρ1] with x hx
        exact ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hx))
      exact (hcont_at.congr_of_eventuallyEq heq).continuousWithinAt

/-- Existence of an interior optimal offered load $\rho^\star \in (0, 1)$ maximizing
$f(\beta, a, \rho)$ for every $\beta \in (0, 1]$ and $a > 0$. -/
theorem exists_optimalLoad {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, IsMaxOn (bergsonObjective β a) (Ioo 0 1) ρ := by
  let F : ℝ → ℝ := fun ρ ↦ if ρ ∈ Ioo (0 : ℝ) 1 then bergsonObjective β a ρ else 0
  obtain ⟨ρ_opt, hρ_opt_mem, hρ_opt_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) (continuousOn_extendZero_bergsonObjective hβ0 hβ1 ha)
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_pos : 0 < F (1 / 2 : ℝ) := by
    dsimp only [F]
    rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hhalf_mem))]
    exact bergsonObjective_pos hβ0 hβ1 hhalf_mem.1 hhalf_mem.2
  have hFρ_opt_pos : 0 < F ρ_opt :=
    lt_of_lt_of_le hhalf_pos (hρ_opt_max (Ioo_subset_Icc_self hhalf_mem))
  have hρ_opt_Ioo : ρ_opt ∈ Ioo (0 : ℝ) 1 := by
    by_contra hnot
    have hzero : F ρ_opt = 0 := ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))
    linarith
  refine ⟨ρ_opt, hρ_opt_Ioo, ?_⟩
  intro ρ hρ
  have hle : F ρ ≤ F ρ_opt := hρ_opt_max (Ioo_subset_Icc_self hρ)
  have hFρ : F ρ = bergsonObjective β a ρ :=
    ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hρ))
  have hFρ_opt : F ρ_opt = bergsonObjective β a ρ_opt :=
    ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hρ_opt_Ioo))
  change bergsonObjective β a ρ ≤ bergsonObjective β a ρ_opt
  rw [← hFρ, ← hFρ_opt]
  exact hle

/-- An optimal normalized offered load $\rho^\star \in (0, 1)$ maximizing the confidentiality-aware
Bergson objective $f(\beta, a, \rho)$ for $\beta \in (0, 1]$ and $a > 0$
(defaulting to $\rho_{\mathrm{AoI}}^\star$ outside this domain). -/
def optimalLoad (β a : ℝ) : ℝ :=
  if h : 0 < β ∧ β ≤ 1 ∧ 0 < a then
    Classical.choose (exists_optimalLoad h.1 h.2.1 h.2.2)
  else
    mm1NormOptLoad

/-- For $\beta \in (0, 1]$ and $a > 0$, `optimalLoad β a` lies in $(0, 1)$. -/
theorem optimalLoad_mem_Ioo {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) :
    optimalLoad β a ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < β ∧ β ≤ 1 ∧ 0 < a := ⟨hβ0, hβ1, ha⟩
  dsimp only [optimalLoad]
  split_ifs
  exact (Classical.choose_spec (exists_optimalLoad hβ0 hβ1 ha)).1

lemma optimalLoad_pos {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) :
    0 < optimalLoad β a :=
  (optimalLoad_mem_Ioo hβ0 hβ1 ha).1

lemma optimalLoad_lt_one {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) :
    optimalLoad β a < 1 :=
  (optimalLoad_mem_Ioo hβ0 hβ1 ha).2

/-- For $\beta \in (0, 1]$ and $a > 0$, `optimalLoad β a` globally maximizes
`bergsonObjective β a` on $(0, 1)$. -/
theorem isMaxOn_bergsonObjective_optimalLoad {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) :
    IsMaxOn (bergsonObjective β a) (Ioo 0 1) (optimalLoad β a) := by
  have h : 0 < β ∧ β ≤ 1 ∧ 0 < a := ⟨hβ0, hβ1, ha⟩
  dsimp only [optimalLoad]
  split_ifs
  exact (Classical.choose_spec (exists_optimalLoad hβ0 hβ1 ha)).2

lemma bergsonObjective_le_optimalLoad {β a ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    bergsonObjective β a ρ ≤ bergsonObjective β a (optimalLoad β a) :=
  isMaxOn_bergsonObjective_optimalLoad hβ0 hβ1 ha ⟨hρ0, hρ1⟩

end OptimalLoadExistence

/-! ### 2. Upper Bound $\rho^\star \le \rho_{\mathrm{AoI}}^\star$ and Exact $\beta = 1$ Solution -/

section OptimalLoadBounds

private def aoiLogSlope (u : ℝ) : ℝ :=
  u * (-mm1AoIPoly u / (u ^ 2 * (1 - u) ^ 2)) / mm1NormAverageAoI u

private lemma aoiLogSlope_eq_one_add {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    aoiLogSlope u = 1 + (3 * u - 2) / ((1 - u) * (u ^ 3 - u ^ 2 + 1)) := by
  have hu_ne0 : u ≠ 0 := ne_of_gt hu0
  have hu_ne1 : u ≠ 1 := ne_of_lt hu1
  have h1u : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu1)
  have hcub : u ^ 3 - u ^ 2 + 1 ≠ 0 := by
    have : 0 < u ^ 3 - u ^ 2 + 1 := by nlinarith [sq_nonneg u]
    exact ne_of_gt this
  rw [aoiLogSlope, mm1NormAverageAoI_eq_div hu_ne0 hu_ne1, mm1AoIPoly_def]
  have hstep1 : u * (-(u ^ 4 - 2 * u ^ 3 + u ^ 2 - 2 * u + 1) / (u ^ 2 * (1 - u) ^ 2)) /
      ((u ^ 3 - u ^ 2 + 1) / (u * (1 - u))) =
      -(u ^ 4 - 2 * u ^ 3 + u ^ 2 - 2 * u + 1) / ((1 - u) * (u ^ 3 - u ^ 2 + 1)) := by
    rw [div_eq_div_iff (div_ne_zero (ne_of_gt (by nlinarith [sq_nonneg u]))
      (mul_ne_zero hu_ne0 h1u)) (mul_ne_zero h1u hcub)]
    have hden_ne : u ^ 2 * (1 - u) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hu_ne0) (pow_ne_zero 2 h1u)
    calc
      u * (-(u ^ 4 - 2 * u ^ 3 + u ^ 2 - 2 * u + 1) / (u ^ 2 * (1 - u) ^ 2)) *
          ((1 - u) * (u ^ 3 - u ^ 2 + 1))
        = (u * (1 - u) * (u ^ 3 - u ^ 2 + 1)) *
            (-(u ^ 4 - 2 * u ^ 3 + u ^ 2 - 2 * u + 1) / (u ^ 2 * (1 - u) ^ 2)) := by ring
      _ = -(u ^ 4 - 2 * u ^ 3 + u ^ 2 - 2 * u + 1) *
            ((u ^ 3 - u ^ 2 + 1) / (u * (1 - u))) := by
          field_simp [hu_ne0, h1u]
  rw [hstep1, one_add_div (mul_ne_zero h1u hcub)]
  congr 1
  ring

private lemma aoiLogSlope_nonpos_of_le {u : ℝ} (hu0 : 0 < u) (hu : u ≤ mm1NormOptLoad) :
    aoiLogSlope u ≤ 0 := by
  have hu1 : u < 1 := lt_of_le_of_lt hu mm1NormOptLoad_mem_Ioo.2
  have hpoly : 0 ≤ mm1AoIPoly u := by
    rcases eq_or_lt_of_le hu with rfl | hlt
    · rw [mm1AoIPoly_mm1NormOptLoad]
    · exact le_of_lt (mm1AoIPoly_pos_of_lt_mm1NormOptLoad (le_of_lt hu0) hlt)
  rw [aoiLogSlope]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu0)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpoly)
        (mul_nonneg (sq_nonneg u) (sq_nonneg (1 - u)))))
    (le_of_lt (mm1NormAverageAoI_pos hu0 hu1))

private lemma aoiLogSlope_neg_of_lt {u : ℝ} (hu0 : 0 < u) (hu : u < mm1NormOptLoad) :
    aoiLogSlope u < 0 := by
  have hu1 : u < 1 := lt_trans hu mm1NormOptLoad_mem_Ioo.2
  have hpoly : 0 < mm1AoIPoly u := mm1AoIPoly_pos_of_lt_mm1NormOptLoad (le_of_lt hu0) hu
  rw [aoiLogSlope]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hu0
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hpoly)
        (mul_pos (sq_pos_of_pos hu0) (sq_pos_of_pos (sub_pos.mpr hu1)))))
    (mm1NormAverageAoI_pos hu0 hu1)

private lemma aoiLogSlope_pos_of_gt {u : ℝ} (hu : mm1NormOptLoad < u) (hu1 : u < 1) :
    0 < aoiLogSlope u := by
  have hu0 : 0 < u := lt_trans mm1NormOptLoad_mem_Ioo.1 hu
  rw [aoiLogSlope]
  exact div_pos
    (mul_pos hu0
      (div_pos (neg_pos.mpr (mm1AoIPoly_neg_of_mm1NormOptLoad_lt hu (le_of_lt hu1)))
        (mul_pos (sq_pos_of_pos hu0) (sq_pos_of_pos (sub_pos.mpr hu1)))))
    (mm1NormAverageAoI_pos hu0 hu1)

private lemma aoiLogSlope_mm1NormOptLoad : aoiLogSlope mm1NormOptLoad = 0 := by
  simp [aoiLogSlope, mm1AoIPoly_mm1NormOptLoad]

private lemma aoiLogSlope_strictMonoOn :
    StrictMonoOn aoiLogSlope (Ioo (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro u hu
    rw [mem_Ioo] at hu
    have hu1 : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu.2)
    have hcub : u ^ 3 - u ^ 2 + 1 ≠ 0 := by
      have : 0 < u ^ 3 - u ^ 2 + 1 := by nlinarith [sq_nonneg u, hu.2]
      exact ne_of_gt this
    have hcont : ContinuousAt
        (fun x : ℝ ↦ 1 + (3 * x - 2) / ((1 - x) * (x ^ 3 - x ^ 2 + 1))) u := by
      fun_prop (disch := exact mul_ne_zero hu1 hcub)
    have heq : (fun x : ℝ ↦ 1 + (3 * x - 2) / ((1 - x) * (x ^ 3 - x ^ 2 + 1))) =ᶠ[𝓝 u]
        aoiLogSlope := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
      exact (aoiLogSlope_eq_one_add hx.1 hx.2).symm
    exact (hcont.congr_of_eventuallyEq heq.symm).continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    have hu1 : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu.2)
    have hcub : u ^ 3 - u ^ 2 + 1 ≠ 0 := by
      have : 0 < u ^ 3 - u ^ 2 + 1 := by nlinarith [sq_nonneg u, hu.1, hu.2]
      exact ne_of_gt this
    have hd_num : HasDerivAt (fun x : ℝ ↦ 3 * x - 2) 3 u := by
      simpa using ((hasDerivAt_id u).const_mul 3).sub_const 2
    have hd_1x : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hd_cub : HasDerivAt (fun x : ℝ ↦ x ^ 3 - x ^ 2 + 1) (3 * u ^ 2 - 2 * u) u := by
      have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * u ^ 2) u := by
        simpa using hasDerivAt_pow 3 u
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      convert (h3.sub h2).add_const (1 : ℝ) using 1
    have hd_den := hd_1x.mul hd_cub
    have hd_all := (hd_num.div hd_den (mul_ne_zero hu1 hcub)).const_add (1 : ℝ)
    have heq : (fun x : ℝ ↦ 1 + (3 * x - 2) / ((1 - x) * (x ^ 3 - x ^ 2 + 1))) =ᶠ[𝓝 u]
        aoiLogSlope := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
      exact (aoiLogSlope_eq_one_add hx.1 hx.2).symm
    rw [(hd_all.congr_of_eventuallyEq heq.symm).deriv]
    refine div_pos ?_ (sq_pos_of_pos (mul_pos (sub_pos.mpr hu.2)
      (by nlinarith [sq_nonneg u, hu.1, hu.2])))
    have hid : 3 * ((1 - u) * (u ^ 3 - u ^ 2 + 1)) -
        (3 * u - 2) * ((-1) * (u ^ 3 - u ^ 2 + 1) + (1 - u) * (3 * u ^ 2 - 2 * u)) =
        (3 * u ^ 2 - 3 * u + 1) ^ 2 + 2 * u * (1 - u ^ 2) := by
      ring
    dsimp only [Pi.mul_apply]
    rw [hid]
    have hsq : 0 ≤ (3 * u ^ 2 - 3 * u + 1) ^ 2 := sq_nonneg _
    have hpos2 : 0 < 2 * u * (1 - u ^ 2) := by nlinarith [hu.1, hu.2]
    linarith

private lemma hasDerivAt_bergsonObjective_logForm {β a ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (bergsonObjective β a)
      (mm1NormAverageAoI ρ ^ (-(a + 1)) * mm1NormAverageAoI (β * ρ) *
        (aoiLogSlope (β * ρ) - (a + 1) * aoiLogSlope ρ) / ρ) ρ := by
  have hβρ0 : 0 < β * ρ := mul_pos hβ0 hρ0
  have hβρ1 : β * ρ < 1 := mul_lt_one_of_le_one_of_lt_one hβ1 hρ0 hρ1
  have hΔB_pos : 0 < mm1NormAverageAoI ρ := mm1NormAverageAoI_pos hρ0 hρ1
  have hΔE_pos : 0 < mm1NormAverageAoI (β * ρ) := mm1NormAverageAoI_pos hβρ0 hβρ1
  have hd_B := hasDerivAt_mm1NormAverageAoI (ne_of_gt hρ0) (ne_of_lt hρ1)
  have hd_E := (hasDerivAt_mm1NormAverageAoI (ne_of_gt hβρ0) (ne_of_lt hβρ1)).comp ρ
    ((hasDerivAt_id ρ).const_mul β)
  have hd_pow : HasDerivAt (fun x ↦ mm1NormAverageAoI x ^ (-(a + 1)))
      ((-mm1AoIPoly ρ / (ρ ^ 2 * (1 - ρ) ^ 2)) * (-(a + 1)) *
        mm1NormAverageAoI ρ ^ (-(a + 1) - 1)) ρ :=
    hd_B.rpow_const (Or.inl (ne_of_gt hΔB_pos))
  have heq : (fun x ↦ mm1NormAverageAoI x ^ (-(a + 1)) * mm1NormAverageAoI (β * x)) =ᶠ[𝓝 ρ]
      bergsonObjective β a := by
    filter_upwards [Ioo_mem_nhds hρ0 hρ1] with x hx
    have hpos_x : 0 < mm1NormAverageAoI x := mm1NormAverageAoI_pos hx.1 hx.2
    rw [bergsonObjective_def, legitimateUtility_def, legitimateAoI_def,
      eavesdropperUtility_def, eavesdropperAoI_def, Real.inv_rpow (le_of_lt hpos_x),
      ← Real.rpow_neg (le_of_lt hpos_x)]
  refine (hd_pow.mul hd_E).congr_of_eventuallyEq heq.symm |>.congr_deriv ?_
  have hrpow_sub : mm1NormAverageAoI ρ ^ (-(a + 1) - 1) =
      mm1NormAverageAoI ρ ^ (-(a + 1)) * (mm1NormAverageAoI ρ)⁻¹ := by
    rw [Real.rpow_sub hΔB_pos, Real.rpow_one, div_eq_mul_inv]
  dsimp only [Function.comp_apply, id_eq]
  rw [hrpow_sub, aoiLogSlope, aoiLogSlope]
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ0
  have hΔE_ne : mm1NormAverageAoI (β * ρ) ≠ 0 := ne_of_gt hΔE_pos
  have h1 : mm1NormAverageAoI (β * ρ) *
      ((β * ρ) * (-mm1AoIPoly (β * ρ) / ((β * ρ) ^ 2 * (1 - β * ρ) ^ 2)) /
        mm1NormAverageAoI (β * ρ)) =
      (β * ρ) * (-mm1AoIPoly (β * ρ) / ((β * ρ) ^ 2 * (1 - β * ρ) ^ 2)) :=
    mul_div_cancel₀ _ hΔE_ne
  calc
    (-mm1AoIPoly ρ / (ρ ^ 2 * (1 - ρ) ^ 2) * -(a + 1) *
        (mm1NormAverageAoI ρ ^ (-(a + 1)) * (mm1NormAverageAoI ρ)⁻¹)) *
        mm1NormAverageAoI (β * ρ) +
      mm1NormAverageAoI ρ ^ (-(a + 1)) *
        (-mm1AoIPoly (β * ρ) / ((β * ρ) ^ 2 * (1 - β * ρ) ^ 2) * (β * 1))
      = mm1NormAverageAoI ρ ^ (-(a + 1)) *
          ((β * ρ) * (-mm1AoIPoly (β * ρ) / ((β * ρ) ^ 2 * (1 - β * ρ) ^ 2))) * ρ⁻¹ -
        mm1NormAverageAoI ρ ^ (-(a + 1)) * mm1NormAverageAoI (β * ρ) *
          ((a + 1) * (ρ * (-mm1AoIPoly ρ / (ρ ^ 2 * (1 - ρ) ^ 2)) /
            mm1NormAverageAoI ρ)) * ρ⁻¹ := by
        have hcancel1 : (β * ρ) *
            (-mm1AoIPoly (β * ρ) / ((β * ρ) ^ 2 * (1 - β * ρ) ^ 2)) * ρ⁻¹ =
            β * (-mm1AoIPoly (β * ρ) / ((β * ρ) ^ 2 * (1 - β * ρ) ^ 2)) := by
          calc
            (β * ρ) * (-mm1AoIPoly (β * ρ) / ((β * ρ) ^ 2 * (1 - β * ρ) ^ 2)) * ρ⁻¹
              = β * (-mm1AoIPoly (β * ρ) / ((β * ρ) ^ 2 * (1 - β * ρ) ^ 2)) * (ρ * ρ⁻¹) := by
                ring
            _ = β * (-mm1AoIPoly (β * ρ) / ((β * ρ) ^ 2 * (1 - β * ρ) ^ 2)) := by
                rw [mul_inv_cancel₀ hρ_ne, mul_one]
        have hcancel2 : ρ * (-mm1AoIPoly ρ / (ρ ^ 2 * (1 - ρ) ^ 2)) /
            mm1NormAverageAoI ρ * ρ⁻¹ =
            -mm1AoIPoly ρ / (ρ ^ 2 * (1 - ρ) ^ 2) * (mm1NormAverageAoI ρ)⁻¹ := by
          rw [div_eq_mul_inv]
          calc
            ρ * (-mm1AoIPoly ρ / (ρ ^ 2 * (1 - ρ) ^ 2)) * (mm1NormAverageAoI ρ)⁻¹ * ρ⁻¹
              = -mm1AoIPoly ρ / (ρ ^ 2 * (1 - ρ) ^ 2) * (mm1NormAverageAoI ρ)⁻¹ *
                  (ρ * ρ⁻¹) := by ring
            _ = -mm1AoIPoly ρ / (ρ ^ 2 * (1 - ρ) ^ 2) * (mm1NormAverageAoI ρ)⁻¹ := by
                rw [mul_inv_cancel₀ hρ_ne, mul_one]
        rw [mul_assoc (mm1NormAverageAoI ρ ^ (-(a + 1))), hcancel1]
        have hsub : mm1NormAverageAoI ρ ^ (-(a + 1)) * mm1NormAverageAoI (β * ρ) *
            ((a + 1) * (ρ * (-mm1AoIPoly ρ / (ρ ^ 2 * (1 - ρ) ^ 2)) /
              mm1NormAverageAoI ρ)) * ρ⁻¹ =
            mm1NormAverageAoI ρ ^ (-(a + 1)) * mm1NormAverageAoI (β * ρ) * (a + 1) *
              (ρ * (-mm1AoIPoly ρ / (ρ ^ 2 * (1 - ρ) ^ 2)) /
                mm1NormAverageAoI ρ * ρ⁻¹) := by ring
        rw [hsub, hcancel2]
        ring
    _ = mm1NormAverageAoI ρ ^ (-(a + 1)) * mm1NormAverageAoI (β * ρ) *
          ((β * ρ) * (-mm1AoIPoly (β * ρ) / ((β * ρ) ^ 2 * (1 - β * ρ) ^ 2)) /
              mm1NormAverageAoI (β * ρ) -
            (a + 1) * (ρ * (-mm1AoIPoly ρ / (ρ ^ 2 * (1 - ρ) ^ 2)) /
              mm1NormAverageAoI ρ)) / ρ := by
        rw [mul_sub, sub_div]
        conv_rhs =>
          lhs
          lhs
          rw [mul_assoc, h1]
        simp only [div_eq_mul_inv]

/-- For every $\beta \in (0, 1]$ and $a > 0$, the Bergson objective $f(\beta, a, \cdot)$ is
strictly decreasing on $[\rho_{\mathrm{AoI}}^\star, 1)$. -/
theorem strictAntiOn_bergsonObjective_Ico {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) :
    StrictAntiOn (bergsonObjective β a) (Ico mm1NormOptLoad 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico mm1NormOptLoad 1) ?_ ?_
  · exact (continuousOn_bergsonObjective hβ0 hβ1).mono
      (Ico_subset_Ioo_left mm1NormOptLoad_mem_Ioo.1)
  · intro ρ hρ
    rw [interior_Ico] at hρ
    have hρ0 : 0 < ρ := lt_trans mm1NormOptLoad_mem_Ioo.1 hρ.1
    have hβρ0 : 0 < β * ρ := mul_pos hβ0 hρ0
    have hβρ1 : β * ρ < 1 := mul_lt_one_of_le_one_of_lt_one hβ1 hρ0 hρ.2
    rw [(hasDerivAt_bergsonObjective_logForm (a := a) hβ0 hβ1 hρ0 hρ.2).deriv]
    have hpref : 0 < mm1NormAverageAoI ρ ^ (-(a + 1)) * mm1NormAverageAoI (β * ρ) :=
      mul_pos (Real.rpow_pos_of_pos (mm1NormAverageAoI_pos hρ0 hρ.2) _)
        (mm1NormAverageAoI_pos hβρ0 hβρ1)
    have hψρ : 0 < aoiLogSlope ρ := aoiLogSlope_pos_of_gt hρ.1 hρ.2
    have hdiff : aoiLogSlope (β * ρ) - (a + 1) * aoiLogSlope ρ < 0 := by
      rcases le_or_gt (β * ρ) mm1NormOptLoad with hle | hgt
      · have h1 := aoiLogSlope_nonpos_of_le hβρ0 hle
        nlinarith
      · have hβρ_le : β * ρ ≤ ρ := mul_le_of_le_one_left (le_of_lt hρ0) hβ1
        have hmono := aoiLogSlope_strictMonoOn.monotoneOn
          ⟨hβρ0, hβρ1⟩ ⟨hρ0, hρ.2⟩ hβρ_le
        nlinarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpref hdiff) hρ0

/-- Upper bound $\rho^\star \le \rho_{\mathrm{AoI}}^\star$ for every $\beta \in (0, 1]$ and
$a > 0$ (Section V, line 276). -/
theorem optimalLoad_le_mm1NormOptLoad {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) :
    optimalLoad β a ≤ mm1NormOptLoad := by
  by_contra hgt
  push Not at hgt
  have hopt_mem := optimalLoad_mem_Ioo hβ0 hβ1 ha
  have hlt := strictAntiOn_bergsonObjective_Ico hβ0 hβ1 ha
    ⟨le_rfl, mm1NormOptLoad_mem_Ioo.2⟩ ⟨le_of_lt hgt, hopt_mem.2⟩ hgt
  have hmax := bergsonObjective_le_optimalLoad hβ0 hβ1 ha
    mm1NormOptLoad_mem_Ioo.1 mm1NormOptLoad_mem_Ioo.2
  linarith

/-- Strict upper bound $\rho^\star < \rho_{\mathrm{AoI}}^\star$ whenever $0 < \beta < 1$ and
$a > 0$. -/
theorem optimalLoad_lt_mm1NormOptLoad {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) :
    optimalLoad β a < mm1NormOptLoad := by
  refine lt_of_le_of_ne (optimalLoad_le_mm1NormOptLoad hβ0 (le_of_lt hβ1) ha) ?_
  intro heq
  set ρ₀ := mm1NormOptLoad
  have hρ₀_mem : ρ₀ ∈ Ioo (0 : ℝ) 1 := mm1NormOptLoad_mem_Ioo
  have hβρ₀0 : 0 < β * ρ₀ := mul_pos hβ0 hρ₀_mem.1
  have hβρ₀_lt : β * ρ₀ < ρ₀ := mul_lt_of_lt_one_left hρ₀_mem.1 hβ1
  have hβρ₀1 : β * ρ₀ < 1 := lt_trans hβρ₀_lt hρ₀_mem.2
  have hd := hasDerivAt_bergsonObjective_logForm (a := a) hβ0 (le_of_lt hβ1) hρ₀_mem.1 hρ₀_mem.2
  have hd_neg : mm1NormAverageAoI ρ₀ ^ (-(a + 1)) * mm1NormAverageAoI (β * ρ₀) *
      (aoiLogSlope (β * ρ₀) - (a + 1) * aoiLogSlope ρ₀) / ρ₀ < 0 := by
    have hpref : 0 < mm1NormAverageAoI ρ₀ ^ (-(a + 1)) * mm1NormAverageAoI (β * ρ₀) :=
      mul_pos (Real.rpow_pos_of_pos (mm1NormAverageAoI_pos hρ₀_mem.1 hρ₀_mem.2) _)
        (mm1NormAverageAoI_pos hβρ₀0 hβρ₀1)
    have hψ0 : aoiLogSlope ρ₀ = 0 := aoiLogSlope_mm1NormOptLoad
    have hψβ : aoiLogSlope (β * ρ₀) < 0 := aoiLogSlope_neg_of_lt hβρ₀0 hβρ₀_lt
    rw [hψ0]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpref (by linarith)) hρ₀_mem.1
  have htend_left : Tendsto (fun t : ℝ ↦ t⁻¹ • (bergsonObjective β a (ρ₀ + t) -
      bergsonObjective β a ρ₀)) (nhdsWithin 0 (Iio 0))
      (𝓝 (mm1NormAverageAoI ρ₀ ^ (-(a + 1)) * mm1NormAverageAoI (β * ρ₀) *
        (aoiLogSlope (β * ρ₀) - (a + 1) * aoiLogSlope ρ₀) / ρ₀)) :=
    hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_lt hx))
  have hev1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Iio 0),
      t⁻¹ • (bergsonObjective β a (ρ₀ + t) - bergsonObjective β a ρ₀) < 0 :=
    htend_left.eventually (Iio_mem_nhds hd_neg)
  have hev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Iio 0), -ρ₀ < t :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hρ₀_mem.1))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hev1.and hev2)
  set t := -min (δ / 2) (ρ₀ / 2)
  have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (half_pos hδ0) (half_pos hρ₀_mem.1))
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht_neg]
    dsimp only [t]
    linarith [min_le_left (δ / 2) (ρ₀ / 2)]
  obtain ⟨ht_slope, ht_gt⟩ := hδ ⟨ht_ball, ht_neg⟩
  have hx_mem : ρ₀ + t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hρ₀_mem.2]⟩
  rw [smul_eq_mul] at ht_slope
  have hsub_pos : 0 < bergsonObjective β a (ρ₀ + t) - bergsonObjective β a ρ₀ := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ t⁻¹ * (bergsonObjective β a (ρ₀ + t) - bergsonObjective β a ρ₀) :=
      mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (le_of_lt ht_neg)) hle
    linarith
  have hmax := bergsonObjective_le_optimalLoad hβ0 (le_of_lt hβ1) ha hx_mem.1 hx_mem.2
  rw [heq] at hmax
  linarith

/-- At $\beta = 1$ and $a > 0$, $\rho \in (0, 1)$ maximizes $f(1, a, \cdot)$ on $(0, 1)$ if and
only if $\rho = \rho_{\mathrm{AoI}}^\star$. -/
theorem isMaxOn_bergsonObjective_one_iff {a ρ : ℝ} (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsMaxOn (bergsonObjective 1 a) (Ioo 0 1) ρ ↔ ρ = mm1NormOptLoad := by
  have hrpow_anti : StrictAntiOn (fun t : ℝ ↦ t ^ (-a)) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · intro t ht
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).deriv]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (Real.rpow_pos_of_pos ht _)
  constructor
  · intro hmax
    refine mm1NormOptLoad_eq_of_isMinOn ⟨hρ0, hρ1⟩ ?_
    intro x hx
    by_contra hlt
    have hlt' : mm1NormAverageAoI x < mm1NormAverageAoI ρ := not_le.mp hlt
    have h1 : mm1NormAverageAoI ρ ^ (-a) < mm1NormAverageAoI x ^ (-a) :=
      hrpow_anti (mm1NormAverageAoI_pos hx.1 hx.2) (mm1NormAverageAoI_pos hρ0 hρ1) hlt'
    have h2 : bergsonObjective 1 a x ≤ bergsonObjective 1 a ρ := hmax hx
    rw [bergsonObjective_one_left hx.1 hx.2 a, bergsonObjective_one_left hρ0 hρ1 a,
      legitimateAoI_def, legitimateAoI_def] at h2
    linarith
  · rintro rfl x hx
    change bergsonObjective 1 a x ≤ bergsonObjective 1 a mm1NormOptLoad
    rw [bergsonObjective_one_left hx.1 hx.2 a,
      bergsonObjective_one_left mm1NormOptLoad_mem_Ioo.1 mm1NormOptLoad_mem_Ioo.2 a,
      legitimateAoI_def, legitimateAoI_def]
    exact hrpow_anti.antitoneOn (mm1NormAverageAoI_pos mm1NormOptLoad_mem_Ioo.1
      mm1NormOptLoad_mem_Ioo.2) (mm1NormAverageAoI_pos hx.1 hx.2)
      (isMinOn_mm1NormAverageAoI_mm1NormOptLoad hx)

/-- Exact solution $\rho^\star = \rho_{\mathrm{AoI}}^\star$ at $\beta = 1$ for every $a > 0$
(Section V, line 317). -/
theorem optimalLoad_one_eq {a : ℝ} (ha : 0 < a) :
    optimalLoad 1 a = mm1NormOptLoad :=
  (isMaxOn_bergsonObjective_one_iff ha
    (optimalLoad_pos zero_lt_one le_rfl ha)
    (optimalLoad_lt_one zero_lt_one le_rfl ha)).mp
    (isMaxOn_bergsonObjective_optimalLoad zero_lt_one le_rfl ha)

end OptimalLoadBounds

/-! ### 3. Asymptotic Limits of Optimal Objective and Optimal Load -/

section AsymptoticLimits

private lemma tendsto_two_rpow_neg_atTop :
    Tendsto (fun a : ℝ ↦ (2 : ℝ) ^ (-a)) atTop (𝓝 0) := by
  have heq : (fun a : ℝ ↦ (2 : ℝ) ^ (-a)) = fun a ↦ Real.exp (-(Real.log 2 * a)) := by
    funext a
    rw [Real.rpow_def_of_pos zero_lt_two (-a)]
    ring_nf
  rw [heq]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlin : Tendsto (fun a : ℝ ↦ -(Real.log 2 * a)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlog)
  exact Real.tendsto_exp_atBot.comp hlin

private lemma tendsto_two_rpow_neg_zero_right :
    Tendsto (fun a : ℝ ↦ (2 : ℝ) ^ (-a)) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
  have heq : (fun a : ℝ ↦ (2 : ℝ) ^ (-a)) = fun a ↦ Real.exp (-(Real.log 2 * a)) := by
    funext a
    rw [Real.rpow_def_of_pos zero_lt_two (-a)]
    ring_nf
  rw [heq]
  have hcont : ContinuousAt (fun a : ℝ ↦ Real.exp (-(Real.log 2 * a))) 0 := by fun_prop
  have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [mul_zero, neg_zero] at h0
  rw [Real.exp_zero] at h0
  exact h0

private lemma tendsto_self_rpow_self_zero_right :
    Tendsto (fun a : ℝ ↦ a ^ a) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
  have hmul : Tendsto (fun a : ℝ ↦ a * Real.log a) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa [Real.rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hexp : Tendsto (fun a : ℝ ↦ Real.exp (a * Real.log a)) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    rw [← Real.exp_zero]
    exact (Real.continuous_exp.tendsto 0).comp hmul
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [mem_Ioi] at ha
  rw [Real.rpow_def_of_pos ha a, mul_comm]

/-- As $a \to +\infty$, $f(\beta, a, \rho^\star) \to 0$ for every $\beta \in (0, 1]$
(eq. `(335)`). -/
theorem tendsto_bergsonObjective_optimalLoad_atTop {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Tendsto (fun a ↦ bergsonObjective β a (optimalLoad β a)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun a : ℝ ↦ β⁻¹ * (2 : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa using tendsto_two_rpow_neg_atTop.const_mul β⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hopt := optimalLoad_mem_Ioo hβ0 hβ1 ha
    exact le_of_lt (bergsonObjective_pos hβ0 hβ1 hopt.1 hopt.2)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hopt := optimalLoad_mem_Ioo hβ0 hβ1 ha
    have h1 := bergsonObjective_le_inv_mul_rpow (a := a) hβ0 hβ1 hopt.1 hopt.2
    have h2 : legitimateAoI (optimalLoad β a) ^ (-a) ≤ (2 : ℝ) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_two
        (le_of_lt (two_lt_legitimateAoI hopt.1 hopt.2)) (by linarith)
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hβ0)))

/-- As $a \to 0^+$, $f(\beta, a, \rho^\star) \to \beta^{-1}$ for every $\beta \in (0, 1]$
(eq. `(333)`). -/
theorem tendsto_bergsonObjective_optimalLoad_zero_right {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Tendsto (fun a ↦ bergsonObjective β a (optimalLoad β a))
      (nhdsWithin 0 (Ioi 0)) (𝓝 β⁻¹) := by
  have hupper : Tendsto (fun a : ℝ ↦ β⁻¹ * (2 : ℝ) ^ (-a))
      (nhdsWithin 0 (Ioi 0)) (𝓝 β⁻¹) := by
    simpa using tendsto_two_rpow_neg_zero_right.const_mul β⁻¹
  have hpow_diag : Tendsto (fun a : ℝ ↦ mm1NormAverageAoI a ^ (-a))
      (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    have hlow : Tendsto (fun a : ℝ ↦ (2 : ℝ) ^ (-a) * a ^ a)
        (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
      simpa using tendsto_two_rpow_neg_zero_right.mul tendsto_self_rpow_self_zero_right
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_two_rpow_neg_zero_right ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with a ha0 ha_half
      rw [mem_Ioi] at ha0
      rw [mem_Iio] at ha_half
      have ha1 : a < 1 := by linarith
      have hΔ_pos : 0 < mm1NormAverageAoI a := mm1NormAverageAoI_pos ha0 ha1
      have hΔ_le : mm1NormAverageAoI a ≤ 2 * a⁻¹ := by
        rw [mm1NormAverageAoI_eq_div (ne_of_gt ha0) (ne_of_lt ha1)]
        have hnum : a ^ 3 - a ^ 2 + 1 ≤ 1 := by nlinarith [sq_nonneg a]
        have hden_pos : 0 < a * (1 - a) := mul_pos ha0 (sub_pos.mpr ha1)
        have h1 : (a ^ 3 - a ^ 2 + 1) / (a * (1 - a)) ≤ 1 / (a * (1 - a)) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
        have h2 : 1 / (a * (1 - a)) ≤ 2 * a⁻¹ := by
          rw [div_le_iff₀ hden_pos]
          have hmul_eq : 2 * a⁻¹ * (a * (1 - a)) = 2 * (1 - a) := by
            field_simp [ne_of_gt ha0]
          linarith
        linarith
      have hrpow := Real.rpow_le_rpow_of_nonpos hΔ_pos hΔ_le (by linarith : -a ≤ 0)
      have hmul_rpow : (2 * a⁻¹) ^ (-a) = (2 : ℝ) ^ (-a) * a ^ a := by
        rw [Real.mul_rpow zero_le_two (inv_nonneg.mpr (le_of_lt ha0)),
          Real.inv_rpow (le_of_lt ha0), ← Real.rpow_neg (le_of_lt ha0), neg_neg]
      linarith
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
        a ha0 ha1
      rw [mem_Ioi] at ha0
      rw [mem_Iio] at ha1
      exact Real.rpow_le_rpow_of_nonpos zero_lt_two
        (le_of_lt (two_lt_mm1NormAverageAoI ha0 ha1)) (by linarith)
  have hlower : Tendsto (fun a : ℝ ↦ bergsonObjective β a a)
      (nhdsWithin 0 (Ioi 0)) (𝓝 β⁻¹) := by
    have hmulβ : Tendsto (fun a : ℝ ↦ β * a) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun _ ha ↦ mul_pos hβ0 ha⟩
      have hcont : ContinuousAt (fun a : ℝ ↦ β * a) 0 := by fun_prop
      have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h0
    have hE := tendsto_mul_mm1NormAverageAoI_zero_right.comp hmulβ
    have hB_inv : Tendsto (fun a : ℝ ↦ (a * mm1NormAverageAoI a)⁻¹)
        (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
      simpa using tendsto_mul_mm1NormAverageAoI_zero_right.inv₀ one_ne_zero
    have hprod : Tendsto (fun a : ℝ ↦ β⁻¹ * ((β * a) * mm1NormAverageAoI (β * a)) *
        (a * mm1NormAverageAoI a)⁻¹ * mm1NormAverageAoI a ^ (-a))
        (nhdsWithin 0 (Ioi 0)) (𝓝 β⁻¹) := by
      simpa using (((hE.const_mul β⁻¹).mul hB_inv).mul hpow_diag)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      a ha0 ha1
    rw [mem_Ioi] at ha0
    rw [mem_Iio] at ha1
    have hΔ_pos : 0 < mm1NormAverageAoI a := mm1NormAverageAoI_pos ha0 ha1
    rw [bergsonObjective_def, legitimateUtility_def, legitimateAoI_def,
      eavesdropperUtility_def, eavesdropperAoI_def, Real.inv_rpow (le_of_lt hΔ_pos),
      ← Real.rpow_neg (le_of_lt hΔ_pos)]
    have hsub : -(a + 1) = -a + (-1 : ℝ) := by ring
    rw [hsub, Real.rpow_add hΔ_pos, Real.rpow_neg_one]
    have ha_ne : a ≠ 0 := ne_of_gt ha0
    have hβ_ne : β ≠ 0 := ne_of_gt hβ0
    have hΔ_ne : mm1NormAverageAoI a ≠ 0 := ne_of_gt hΔ_pos
    field_simp [ha_ne, hβ_ne, hΔ_ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      a ha0 ha1
    rw [mem_Ioi] at ha0
    rw [mem_Iio] at ha1
    exact bergsonObjective_le_optimalLoad hβ0 hβ1 ha0 ha0 ha1
  · filter_upwards [self_mem_nhdsWithin] with a ha0
    rw [mem_Ioi] at ha0
    have hopt := optimalLoad_mem_Ioo hβ0 hβ1 ha0
    have h1 := bergsonObjective_le_inv_mul_rpow (a := a) hβ0 hβ1 hopt.1 hopt.2
    have h2 : legitimateAoI (optimalLoad β a) ^ (-a) ≤ (2 : ℝ) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_two
        (le_of_lt (two_lt_legitimateAoI hopt.1 hopt.2)) (by linarith)
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hβ0)))

/-- As $a \to +\infty$, $\rho^\star \to \rho_{\mathrm{AoI}}^\star$ for every $\beta \in (0, 1]$
(eq. `(314)`). -/
theorem tendsto_optimalLoad_atTop {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Tendsto (fun a ↦ optimalLoad β a) atTop (𝓝 mm1NormOptLoad) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ρ₂ := mm1NormOptLoad
  have hρ₂_mem : ρ₂ ∈ Ioo (0 : ℝ) 1 := mm1NormOptLoad_mem_Ioo
  set δ := min (ε / 2) (ρ₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hρ₂_mem.1)
  set ρ₁ := ρ₂ - δ
  have hρ₁_pos : 0 < ρ₁ := by linarith [min_le_right (ε / 2) (ρ₂ / 2)]
  have hρ₁_lt_ρ₂ : ρ₁ < ρ₂ := by linarith
  have hρ₁_lt_one : ρ₁ < 1 := lt_trans hρ₁_lt_ρ₂ hρ₂_mem.2
  have hΔ_lt : legitimateAoI ρ₂ < legitimateAoI ρ₁ :=
    strictAntiOn_mm1NormAverageAoI_Ioc ⟨hρ₁_pos, le_of_lt hρ₁_lt_ρ₂⟩
      ⟨hρ₂_mem.1, le_rfl⟩ hρ₁_lt_ρ₂
  have hΔ₂_pos : 0 < legitimateAoI ρ₂ := legitimateAoI_pos hρ₂_mem.1 hρ₂_mem.2
  have hΔ₁_pos : 0 < legitimateAoI ρ₁ := legitimateAoI_pos hρ₁_pos hρ₁_lt_one
  set q := legitimateAoI ρ₂ / legitimateAoI ρ₁
  have hq0 : 0 < q := div_pos hΔ₂_pos hΔ₁_pos
  have hq1 : q < 1 := (div_lt_one hΔ₁_pos).mpr hΔ_lt
  set c := (legitimateAoI ρ₂)⁻¹ * eavesdropperAoI β ρ₂
  have hc_pos : 0 < c :=
    mul_pos (inv_pos.mpr hΔ₂_pos) (eavesdropperAoI_pos hβ0 hβ1 hρ₂_mem.1 hρ₂_mem.2)
  have hq_tendsto : Tendsto (fun a : ℝ ↦ β⁻¹ * q ^ a) atTop (𝓝 0) := by
    have heq : (fun a : ℝ ↦ β⁻¹ * q ^ a) = fun a ↦ β⁻¹ * Real.exp (Real.log q * a) := by
      funext a
      rw [Real.rpow_def_of_pos hq0 a]
    rw [heq]
    have hlog_neg : Real.log q < 0 := Real.log_neg hq0 hq1
    have hlin : Tendsto (fun a : ℝ ↦ Real.log q * a) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg hlog_neg
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul β⁻¹
  obtain ⟨N, hN⟩ := (eventually_atTop.mp
    ((hq_tendsto.eventually (Iio_mem_nhds hc_pos)).and (eventually_gt_atTop (0 : ℝ))))
  refine ⟨N, fun a ha ↦ ?_⟩
  obtain ⟨hqa_lt, ha_pos⟩ := hN a ha
  have hopt_le : optimalLoad β a ≤ ρ₂ := optimalLoad_le_mm1NormOptLoad hβ0 hβ1 ha_pos
  have hρ₁_lt_opt : ρ₁ < optimalLoad β a := by
    by_contra hle
    push Not at hle
    have hopt_pos : 0 < optimalLoad β a := optimalLoad_pos hβ0 hβ1 ha_pos
    have hΔ_le : legitimateAoI ρ₁ ≤ legitimateAoI (optimalLoad β a) :=
      strictAntiOn_mm1NormAverageAoI_Ioc.antitoneOn
        ⟨hopt_pos, hopt_le⟩ ⟨hρ₁_pos, le_of_lt hρ₁_lt_ρ₂⟩ hle
    have h1 := bergsonObjective_le_optimalLoad hβ0 hβ1 ha_pos hρ₂_mem.1 hρ₂_mem.2
    have h2 := bergsonObjective_le_inv_mul_rpow (a := a) hβ0 hβ1 hopt_pos
      (optimalLoad_lt_one hβ0 hβ1 ha_pos)
    have h3 : legitimateAoI (optimalLoad β a) ^ (-a) ≤ legitimateAoI ρ₁ ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos hΔ₁_pos hΔ_le (by linarith)
    have h4 : bergsonObjective β a ρ₂ ≤ β⁻¹ * legitimateAoI ρ₁ ^ (-a) :=
      le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (le_of_lt hβ0)))
    have hpow2_pos : 0 < legitimateAoI ρ₂ ^ a := Real.rpow_pos_of_pos hΔ₂_pos a
    have hmul := mul_le_mul_of_nonneg_right h4 (le_of_lt hpow2_pos)
    have hlhs : bergsonObjective β a ρ₂ * legitimateAoI ρ₂ ^ a = c := by
      rw [bergsonObjective_def, legitimateUtility_def, eavesdropperUtility_def,
        Real.inv_rpow (le_of_lt hΔ₂_pos), Real.rpow_add_one (ne_of_gt hΔ₂_pos)]
      have hΔ₂_ne : legitimateAoI ρ₂ ≠ 0 := ne_of_gt hΔ₂_pos
      have hpow2_ne : legitimateAoI ρ₂ ^ a ≠ 0 := ne_of_gt hpow2_pos
      dsimp only [c]
      field_simp [hΔ₂_ne, hpow2_ne]
    have hrhs : β⁻¹ * legitimateAoI ρ₁ ^ (-a) * legitimateAoI ρ₂ ^ a = β⁻¹ * q ^ a := by
      rw [Real.rpow_neg (le_of_lt hΔ₁_pos), ← Real.inv_rpow (le_of_lt hΔ₁_pos),
        mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr (le_of_lt hΔ₁_pos)) (le_of_lt hΔ₂_pos)]
      congr 2
      dsimp only [q]
      ring
    linarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hopt_le), neg_sub]
  linarith [min_le_left (ε / 2) (ρ₂ / 2)]

/-- As $a \to 0^+$, $\rho^\star \to 0$ for every $\beta \in (0, 1)$ (eq. `(353)`). -/
theorem tendsto_optimalLoad_zero_right {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun a ↦ optimalLoad β a) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set ε' := min (ε / 2) mm1NormOptLoad
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) mm1NormOptLoad_mem_Ioo.1
  have hε'_le_opt : ε' ≤ mm1NormOptLoad := min_le_right _ _
  have hIcc_sub : Icc ε' mm1NormOptLoad ⊆ Ioo (0 : ℝ) 1 := by
    intro ρ hρ
    exact ⟨lt_of_lt_of_le hε'_pos hρ.1, lt_of_le_of_lt hρ.2 mm1NormOptLoad_mem_Ioo.2⟩
  obtain ⟨ρ_max, hρ_max_mem, hρ_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨ε', le_rfl, hε'_le_opt⟩ (continuousOn_legitimateAoI.mono hIcc_sub)
  set M := legitimateAoI ρ_max
  have hM_pos : 0 < M :=
    legitimateAoI_pos (hIcc_sub hρ_max_mem).1 (hIcc_sub hρ_max_mem).2
  set γ := (1 - β) / (β * M)
  have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hβ1) (mul_pos hβ0 hM_pos)
  have hγ_lt_inv : γ < β⁻¹ := by
    dsimp only [γ]
    rw [inv_eq_one_div, div_lt_div_iff₀ (mul_pos hβ0 hM_pos) hβ0]
    nlinarith [two_lt_legitimateAoI (hIcc_sub hρ_max_mem).1 (hIcc_sub hρ_max_mem).2]
  have hupper_tendsto : Tendsto (fun a : ℝ ↦ (β⁻¹ - γ) * (2 : ℝ) ^ (-a))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (β⁻¹ - γ)) := by
    simpa using tendsto_two_rpow_neg_zero_right.const_mul (β⁻¹ - γ)
  have hev_upper : ∀ᶠ a in nhdsWithin (0 : ℝ) (Ioi 0),
      (β⁻¹ - γ) * (2 : ℝ) ^ (-a) < β⁻¹ - γ / 2 :=
    hupper_tendsto.eventually (Iio_mem_nhds (by linarith))
  have hev_opt : ∀ᶠ a in nhdsWithin (0 : ℝ) (Ioi 0),
      β⁻¹ - γ / 2 < bergsonObjective β a (optimalLoad β a) :=
    (tendsto_bergsonObjective_optimalLoad_zero_right hβ0 (le_of_lt hβ1)).eventually
      (Ioi_mem_nhds (by linarith))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hev_upper.and hev_opt)
  refine ⟨δ, hδ0, fun a ha hdist ↦ ?_⟩
  obtain ⟨hup_a, hopt_a⟩ := hδ ⟨by simpa using hdist, ha⟩
  rw [mem_Ioi] at ha
  have hopt_pos : 0 < optimalLoad β a := optimalLoad_pos hβ0 (le_of_lt hβ1) ha
  have hopt_le_mm1 : optimalLoad β a ≤ mm1NormOptLoad :=
    optimalLoad_le_mm1NormOptLoad hβ0 (le_of_lt hβ1) ha
  have hopt_lt_ε' : optimalLoad β a < ε' := by
    by_contra hle
    push Not at hle
    have hopt_Icc : optimalLoad β a ∈ Icc ε' mm1NormOptLoad := ⟨hle, hopt_le_mm1⟩
    have hopt_Ioo := hIcc_sub hopt_Icc
    have hΔB_pos := legitimateAoI_pos hopt_Ioo.1 hopt_Ioo.2
    have hΔB_le_M : legitimateAoI (optimalLoad β a) ≤ M := hρ_max hopt_Icc
    have hgap := legitimateAoI_sub_mul_eavesdropperAoI hβ0 (le_of_lt hβ1) hopt_Ioo.1 hopt_Ioo.2
    have hratio : eavesdropperAoI β (optimalLoad β a) / legitimateAoI (optimalLoad β a) ≤
        β⁻¹ - γ := by
      have h1 : γ ≤ (1 - β) / (β * legitimateAoI (optimalLoad β a)) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hβ1))
          (mul_pos hβ0 hΔB_pos) (mul_le_mul_of_nonneg_left hΔB_le_M (le_of_lt hβ0))
      have h2 : eavesdropperAoI β (optimalLoad β a) / legitimateAoI (optimalLoad β a) ≤
          β⁻¹ - (1 - β) / (β * legitimateAoI (optimalLoad β a)) := by
        have hdiv_le : (β * eavesdropperAoI β (optimalLoad β a)) /
            (β * legitimateAoI (optimalLoad β a)) ≤
            (legitimateAoI (optimalLoad β a) - (1 - β)) /
              (β * legitimateAoI (optimalLoad β a)) :=
          div_le_div_of_nonneg_right (by linarith)
            (le_of_lt (mul_pos hβ0 hΔB_pos))
        rw [mul_div_mul_left _ _ (ne_of_gt hβ0)] at hdiv_le
        have hsplit : (legitimateAoI (optimalLoad β a) - (1 - β)) /
            (β * legitimateAoI (optimalLoad β a)) =
            β⁻¹ - (1 - β) / (β * legitimateAoI (optimalLoad β a)) := by
          field_simp [ne_of_gt hβ0, ne_of_gt hΔB_pos]
        linarith
      linarith
    have hrpow_le : legitimateAoI (optimalLoad β a) ^ (-a) ≤ (2 : ℝ) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_two
        (le_of_lt (two_lt_legitimateAoI hopt_Ioo.1 hopt_Ioo.2)) (by linarith)
    have hobj_le : bergsonObjective β a (optimalLoad β a) ≤ (β⁻¹ - γ) * (2 : ℝ) ^ (-a) := by
      rw [bergsonObjective_eq_div hopt_Ioo.1 hopt_Ioo.2, div_eq_mul_inv,
        ← Real.rpow_neg (le_of_lt hΔB_pos)]
      have hsub : -(a + 1) = -a + (-1 : ℝ) := by ring
      rw [hsub, Real.rpow_add hΔB_pos, Real.rpow_neg_one]
      have hassoc : eavesdropperAoI β (optimalLoad β a) *
          (legitimateAoI (optimalLoad β a) ^ (-a) * (legitimateAoI (optimalLoad β a))⁻¹) =
          (eavesdropperAoI β (optimalLoad β a) / legitimateAoI (optimalLoad β a)) *
            legitimateAoI (optimalLoad β a) ^ (-a) := by
        ring
      rw [hassoc]
      exact mul_le_mul hratio hrpow_le (Real.rpow_nonneg (le_of_lt hΔB_pos) _) (by linarith)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hopt_pos]
  linarith [min_le_left (ε / 2) mm1NormOptLoad]

/-- As $\beta \to 0^+$, the optimal load factor $\rho^\star(\beta, a)$ converges to the unique
interior root $\tilde{\rho}(a) \in (0, 1)$ of `asymptoticLimitPoly a`. -/
theorem tendsto_optimalLoad_beta_zero_right {a : ℝ} (ha : 0 < a) :
    Tendsto (fun β ↦ optimalLoad β a) (nhdsWithin 0 (Ioi 0)) (𝓝 (asymptoticOptimalLoad a)) := by
  refine tendsto_asymptoticOptimalLoad_of_isMaxOn ha ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)] with
    β hβ0 hβ1
  exact ⟨optimalLoad_mem_Ioo hβ0 hβ1 ha, isMaxOn_bergsonObjective_optimalLoad hβ0 hβ1 ha⟩

end AsymptoticLimits

/-! ### 4. Counterexamples for Source Discrepancies -/

section SourceErrataCounterexamples

/-- Counterexample at $(\beta, a, \rho) = (1/2, 1, 1/2)$ showing that the factored rational-power
expression in `PaperBalkanCom.tex:226` carries the opposite sign to
$f(\beta, a, \rho)$. -/
theorem errata_factored_sign_counterexample :
    bergsonObjective (1 / 2) 1 (1 / 2) ≠
      (((1 / 2 : ℝ) ^ 3 * (1 / 2) ^ 3 - (1 / 2) ^ 2 * (1 / 2) ^ 2 + 1) *
        (1 / 2) ^ (1 : ℝ) * (1 / 2 - 1) ^ (2 : ℝ)) /
        ((1 / 2) * ((1 / 2) * (1 / 2) - 1) *
          ((1 / 2) ^ 3 - (1 / 2) ^ 2 + 1) ^ (2 : ℝ)) := by
  rw [bergsonObjective_eq_factored (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Counterexample at $\rho = 0$ showing that the $a = 1$ polynomial
$3(\rho^2 - 2)(\rho^2 + 1) + 1$ in `PaperBalkanCom.tex:256` disagrees with
$g(\rho) = (a + 2)(\rho^4 - 2\rho^3 + \rho^2) - (2a + 1)\rho + a$ from `(240)`. -/
theorem errata_unit_weight_poly_counterexample :
    (3 : ℝ) * (0 ^ 2 - 2) * (0 ^ 2 + 1) + 1 ≠
      (1 + 2) * (0 ^ 4 - 2 * 0 ^ 3 + 0 ^ 2) - (2 * 1 + 1) * 0 + 1 := by
  norm_num

/-- Strict inequality $\rho_{\mathrm{AoI}}^\star \ne 0.531$, showing that the three-digit decimal
approximation $0.531$ in `PaperBalkanCom.tex:276, 283, 301, 314, 317, 355` is not exact. -/
theorem errata_opt_load_rounding_counterexample :
    mm1NormOptLoad ≠ 531 / 1000 :=
  ne_of_gt mm1NormOptLoad_bounds.1

end SourceErrataCounterexamples

end Papers.arxiv_2306_08475

end
