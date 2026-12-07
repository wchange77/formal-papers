module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armin Moharrer, Khashayar Kamran, Edmund
   Yeh, Stratis Ioannidis, "Robust Regression via Model Based Methods", arXiv:2106.10759 (v1),
   https://arxiv.org/abs/2106.10759. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10759.InnerAdmmProx

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# $\ell_p$ Proximal Operator Bisection Method

This module formalizes the Liu--Ye bisection method for $\ell_p$ proximal operators ($p > 1$)
from Moharrer, Kamran, Yeh, and Ioannidis, *Robust Regression via Model Based Methods*
(`arXiv:2106.10759v1`), on canonical `EuclideanSpace` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10759.existsUnique_lpAuxRoot_eq`, `Papers.arxiv_2106_10759.lpAuxRoot`,
  `Papers.arxiv_2106_10759.lpAuxRoot_strictMono`, and
  `Papers.arxiv_2106_10759.lpAuxRoot_div_strictAnti`: auxiliary scalar root $g(\alpha)$ solving
  $(x / \alpha)^{p - 1} + x - 1 = 0$ and its monotonicity properties.
- `Papers.arxiv_2106_10759.lpAuxComp`, `Papers.arxiv_2106_10759.lpAuxComp_stationarity`,
  `Papers.arxiv_2106_10759.lpBisectionFun`,
  `Papers.arxiv_2106_10759.existsUnique_pos_lpBisectionFun_eq_zero`,
  `Papers.arxiv_2106_10759.lpBisectionFun_sign_and_bounds`, and
  `Papers.arxiv_2106_10759.isMinOn_lpAuxComp_lpProxNonnegObj`: coordinate maps $g_i(s)$,
  bisection root function $h(s)$, unique positive root $s^*$, and optimality of
  $\hat{u}^*_i = g_i(s^*)$.
- `Papers.arxiv_2106_10759.lpBisectionStep`, `Papers.arxiv_2106_10759.lpBisectionIter`,
  `Papers.arxiv_2106_10759.lpBisectionIter_mem_Icc_and_sub_eq`,
  `Papers.arxiv_2106_10759.lpBisectionIter_midpoint_error_le`, and
  `Papers.arxiv_2106_10759.lpProx_eq_of_bisection`: exact bracketing invariant, geometric
  midpoint convergence rate, and end-to-end correctness of Algorithm ``.

## Source correspondence

- Proximal operator bisection algorithm for $\ell_p$ norms ($p > 1$): `suppl.tex`, lines
  392--455 (``, ``, ``,
  ``, ``).
-/

public section

namespace Papers.arxiv_2106_10759

open Filter Topology
open scoped RealInnerProductSpace

/-! ### Internal Continuity and Inner-Product Helpers -/

private theorem euclidean_inner_eq_sum {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫ = ∑ i : Fin d, u i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuousAt_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Auxiliary Root $g(\alpha)$ and Bisection Algorithm for $p > 1$ -/

/-- Existence and uniqueness of $x \ge 0$ solving $(x / \alpha)^{p - 1} + x - 1 = 0$
(``) for $p > 1$ and $\alpha > 0$. -/
theorem existsUnique_lpAuxRoot_eq {p α : ℝ} (hp : 1 < p) (hα : 0 < α) :
    ∃! x : ℝ, 0 ≤ x ∧ (x / α) ^ (p - 1) + x - 1 = 0 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let f : ℝ → ℝ := fun x ↦ (x / α) ^ (p - 1) + x - 1
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    ((((continuous_id.div_const α).rpow_const fun _ ↦ Or.inr hp1.le).add continuous_id).sub
      continuous_const).continuousOn
  have hf0 : f 0 = -1 := by simp [f, Real.zero_rpow hp1.ne']
  have hf1 : 0 < f 1 := by
    dsimp only [f]; linarith [Real.rpow_pos_of_pos (div_pos zero_lt_one hα) (p - 1)]
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
    intermediate_value_Icc zero_le_one hf_cont ⟨by linarith, hf1.le⟩
  have hmono : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x < y → f x < f y := fun x y hx hxy ↦ by
    dsimp only [f]
    linarith [Real.rpow_lt_rpow (div_nonneg hx hα.le) (div_lt_div_of_pos_right hxy hα) hp1]
  refine ⟨x₀, ⟨hx₀_mem.1, hx₀_eq⟩, fun y ⟨hy0, hyeq⟩ ↦ ?_⟩
  rcases lt_trichotomy y x₀ with hlt | heq | hgt
  · exact ((ne_of_lt (hmono hy0 hlt)) (hyeq.trans hx₀_eq.symm)).elim
  · exact heq
  · exact ((ne_of_gt (hmono hx₀_mem.1 hgt)) (hyeq.trans hx₀_eq.symm)).elim

/-- Auxiliary scalar root $g(\alpha)$ solving $(x / \alpha)^{p - 1} + x - 1 = 0$ for $p > 1$ and
$\alpha > 0$, extended by $0$ for $\alpha \le 0$ or $p \le 1$. -/
noncomputable def lpAuxRoot (p α : ℝ) : ℝ := by
  classical
  exact if h : 1 < p ∧ 0 < α then (existsUnique_lpAuxRoot_eq h.1 h.2).exists.choose else 0

theorem lpAuxRoot_of_le_zero {p α : ℝ} (hα : α ≤ 0) : lpAuxRoot p α = 0 := by
  classical
  have hnot : ¬(1 < p ∧ 0 < α) := fun h ↦ not_lt_of_ge hα h.2
  change (if h : 1 < p ∧ 0 < α then (existsUnique_lpAuxRoot_eq h.1 h.2).exists.choose else 0) = 0
  simp [hnot]

theorem lpAuxRoot_of_le_one {p α : ℝ} (hp : p ≤ 1) : lpAuxRoot p α = 0 := by
  classical
  have hnot : ¬(1 < p ∧ 0 < α) := fun h ↦ not_lt_of_ge hp h.1
  change (if h : 1 < p ∧ 0 < α then (existsUnique_lpAuxRoot_eq h.1 h.2).exists.choose else 0) = 0
  simp [hnot]

theorem lpAuxRoot_eq {p α : ℝ} (hp : 1 < p) (hα : 0 < α) :
    (lpAuxRoot p α / α) ^ (p - 1) + lpAuxRoot p α - 1 = 0 := by
  classical
  have h : 1 < p ∧ 0 < α := ⟨hp, hα⟩
  change ((if h : 1 < p ∧ 0 < α then
      (existsUnique_lpAuxRoot_eq h.1 h.2).exists.choose else 0) / α) ^ (p - 1) +
      (if h : 1 < p ∧ 0 < α then
        (existsUnique_lpAuxRoot_eq h.1 h.2).exists.choose else 0) - 1 = 0
  simpa [h] using (existsUnique_lpAuxRoot_eq hp hα).exists.choose_spec.2

theorem lpAuxRoot_nonneg (p α : ℝ) : 0 ≤ lpAuxRoot p α := by
  classical
  change 0 ≤ if h : 1 < p ∧ 0 < α then (existsUnique_lpAuxRoot_eq h.1 h.2).exists.choose else 0
  by_cases h : 1 < p ∧ 0 < α
  · simpa [h] using (existsUnique_lpAuxRoot_eq h.1 h.2).exists.choose_spec.1
  · simp [h]

theorem lpAuxRoot_unique {p α x : ℝ} (hp : 1 < p) (hα : 0 < α) (hx : 0 ≤ x)
    (heq : (x / α) ^ (p - 1) + x - 1 = 0) : x = lpAuxRoot p α := by
  obtain ⟨_, _, huniq⟩ := existsUnique_lpAuxRoot_eq hp hα
  exact (huniq x ⟨hx, heq⟩).trans
    (huniq (lpAuxRoot p α) ⟨lpAuxRoot_nonneg p α, lpAuxRoot_eq hp hα⟩).symm

/-- Strict interior bounds $0 < g(\alpha) < 1$ for $p > 1$ and $\alpha > 0$. -/
theorem lpAuxRoot_mem_Ioo {p α : ℝ} (hp : 1 < p) (hα : 0 < α) :
    0 < lpAuxRoot p α ∧ lpAuxRoot p α < 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have heq := lpAuxRoot_eq hp hα
  have hpos : 0 < lpAuxRoot p α := by
    rcases eq_or_lt_of_le (lpAuxRoot_nonneg p α) with hz | hgt
    · rw [← hz, zero_div, Real.zero_rpow hp1.ne'] at heq; linarith
    · exact hgt
  exact ⟨hpos, by linarith [Real.rpow_pos_of_pos (div_pos hpos hα) (p - 1)]⟩

theorem lpAuxRoot_lt_self {p α : ℝ} (hp : 1 < p) (hα : 0 < α) : lpAuxRoot p α < α := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨hpos, _⟩ := lpAuxRoot_mem_Ioo hp hα
  by_contra hge; push Not at hge
  have hrpow : (1 : ℝ) ≤ (lpAuxRoot p α / α) ^ (p - 1) := by
    simpa using Real.rpow_le_rpow zero_le_one ((one_le_div hα).mpr hge) hp1.le
  linarith [lpAuxRoot_eq hp hα]

/-- Explicit ratio identity $g(\alpha) / \alpha = (1 - g(\alpha))^{1 / (p - 1)}$. -/
theorem lpAuxRoot_div_eq {p α : ℝ} (hp : 1 < p) (hα : 0 < α) :
    lpAuxRoot p α / α = (1 - lpAuxRoot p α) ^ (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨hpos, _⟩ := lpAuxRoot_mem_Ioo hp hα
  have heq : (lpAuxRoot p α / α) ^ (p - 1) = 1 - lpAuxRoot p α := by linarith [lpAuxRoot_eq hp hα]
  rw [← heq, ← Real.rpow_mul (div_nonneg hpos.le hα.le), mul_one_div_cancel hp1.ne',
    Real.rpow_one]

/-- Strict monotonicity of $\alpha \mapsto g(\alpha)$ on $(0, \infty)$. -/
theorem lpAuxRoot_strictMono {p α₁ α₂ : ℝ} (hp : 1 < p) (hα₁ : 0 < α₁) (hα : α₁ < α₂) :
    lpAuxRoot p α₁ < lpAuxRoot p α₂ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hα₂ : 0 < α₂ := hα₁.trans hα
  obtain ⟨hx₁_pos, _⟩ := lpAuxRoot_mem_Ioo hp hα₁
  have hrpow_lt : (lpAuxRoot p α₁ / α₂) ^ (p - 1) < (lpAuxRoot p α₁ / α₁) ^ (p - 1) :=
    Real.rpow_lt_rpow (div_nonneg hx₁_pos.le hα₂.le) (div_lt_div_of_pos_left hx₁_pos hα₁ hα) hp1
  by_contra hge; push Not at hge
  have hrpow_ge : (lpAuxRoot p α₂ / α₂) ^ (p - 1) ≤ (lpAuxRoot p α₁ / α₂) ^ (p - 1) :=
    Real.rpow_le_rpow (div_nonneg (lpAuxRoot_nonneg p α₂) hα₂.le)
      (div_le_div_of_nonneg_right hge hα₂.le) hp1.le
  linarith [lpAuxRoot_eq hp hα₁, lpAuxRoot_eq hp hα₂]

/-- Strict anti-monotonicity of $\alpha \mapsto g(\alpha) / \alpha$ on $(0, \infty)$. -/
theorem lpAuxRoot_div_strictAnti {p α₁ α₂ : ℝ} (hp : 1 < p) (hα₁ : 0 < α₁) (hα : α₁ < α₂) :
    lpAuxRoot p α₂ / α₂ < lpAuxRoot p α₁ / α₁ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hmono := lpAuxRoot_strictMono hp hα₁ hα
  obtain ⟨_, hlt2⟩ := lpAuxRoot_mem_Ioo hp (hα₁.trans hα)
  rw [lpAuxRoot_div_eq hp (hα₁.trans hα), lpAuxRoot_div_eq hp hα₁]
  exact Real.rpow_lt_rpow (by linarith) (by linarith) (by positivity)

private theorem continuousAt_lpAuxRoot {p α₀ : ℝ} (hp : 1 < p) (hα₀ : 0 < α₀) :
    ContinuousAt (lpAuxRoot p) α₀ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let invG : ℝ → ℝ := fun y ↦ y / (1 - y) ^ (1 / (p - 1))
  have hinv : ∀ {y : ℝ}, 0 < y → y < 1 → 0 < invG y ∧ lpAuxRoot p (invG y) = y := by
    intro y hy0 hy1
    have h1y : 0 < 1 - y := sub_pos.mpr hy1
    have hden : 0 < (1 - y) ^ (1 / (p - 1)) := Real.rpow_pos_of_pos h1y _
    have ha_pos : 0 < invG y := div_pos hy0 hden
    refine ⟨ha_pos, (lpAuxRoot_unique hp ha_pos hy0.le ?_).symm⟩
    have hdiv : y / invG y = (1 - y) ^ (1 / (p - 1)) := by
      dsimp only [invG]; field_simp [hy0.ne', hden.ne']
    rw [hdiv, ← Real.rpow_mul h1y.le, one_div_mul_cancel hp1.ne', Real.rpow_one]; ring
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨hy₀_pos, hy₀_lt⟩ := lpAuxRoot_mem_Ioo hp hα₀
  let y₁ := max (lpAuxRoot p α₀ / 2) (lpAuxRoot p α₀ - ε / 2)
  let y₂ := min ((lpAuxRoot p α₀ + 1) / 2) (lpAuxRoot p α₀ + ε / 2)
  have hy₁_pos : 0 < y₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hy₁_lt : y₁ < lpAuxRoot p α₀ := max_lt (by linarith) (by linarith)
  have hy₂_gt : lpAuxRoot p α₀ < y₂ := lt_min (by linarith) (by linarith)
  have hy₂_lt : y₂ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨hα₁_pos, hg₁⟩ := hinv hy₁_pos (hy₁_lt.trans hy₀_lt)
  obtain ⟨hα₂_pos, hg₂⟩ := hinv (hy₀_pos.trans hy₂_gt) hy₂_lt
  have hα₁_lt : invG y₁ < α₀ := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq, hg₁] at hy₁_lt; exact lt_irrefl _ hy₁_lt
    · linarith [hg₁ ▸ lpAuxRoot_strictMono hp hα₀ hgt]
  have hα₂_gt : α₀ < invG y₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hg₂] at hy₂_gt; exact lt_irrefl _ hy₂_gt
    · linarith [hg₂ ▸ lpAuxRoot_strictMono hp hα₂_pos hlt]
  refine ⟨min (α₀ - invG y₁) (invG y₂ - α₀),
    lt_min (sub_pos.mpr hα₁_lt) (sub_pos.mpr hα₂_gt), fun α hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hα_gt : invG y₁ < α := by linarith [min_le_left (α₀ - invG y₁) (invG y₂ - α₀)]
  have hα_lt : α < invG y₂ := by linarith [min_le_right (α₀ - invG y₁) (invG y₂ - α₀)]
  have hlow : y₁ < lpAuxRoot p α := hg₁ ▸ lpAuxRoot_strictMono hp hα₁_pos hα_gt
  have hhigh : lpAuxRoot p α < y₂ := hg₂ ▸ lpAuxRoot_strictMono hp (hα₁_pos.trans hα_gt) hα_lt
  constructor <;> linarith [le_max_right (lpAuxRoot p α₀ / 2) (lpAuxRoot p α₀ - ε / 2),
    min_le_right ((lpAuxRoot p α₀ + 1) / 2) (lpAuxRoot p α₀ + ε / 2)]

/-- Coordinate component map $g_i(s) = \hat{w}_i g(s \hat{w}_i^{(2 - p) / (p - 1)})$ (and $0$ for
$\hat{w}_i \le 0$) from Equation ``. -/
noncomputable def lpAuxComp (p : ℝ) {d : ℕ}
    (wHat : EuclideanSpace ℝ (Fin d)) (i : Fin d) (s : ℝ) : ℝ :=
  if wHat i ≤ 0 then 0 else wHat i * lpAuxRoot p (s * (wHat i) ^ ((2 - p) / (p - 1)))

theorem lpAuxComp_def (p : ℝ) {d : ℕ} (wHat : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    lpAuxComp p wHat i = fun s ↦
      if wHat i ≤ 0 then 0 else wHat i * lpAuxRoot p (s * (wHat i) ^ ((2 - p) / (p - 1))) := by
  rfl

@[simp]
theorem lpAuxComp_apply (p : ℝ) {d : ℕ} (wHat : EuclideanSpace ℝ (Fin d)) (i : Fin d) (s : ℝ) :
    lpAuxComp p wHat i s =
      if wHat i ≤ 0 then 0 else wHat i * lpAuxRoot p (s * (wHat i) ^ ((2 - p) / (p - 1))) := by
  rfl

theorem lpAuxComp_nonneg (p : ℝ) {d : ℕ} (wHat : EuclideanSpace ℝ (Fin d)) (i : Fin d) (s : ℝ) :
    0 ≤ lpAuxComp p wHat i s := by
  rw [lpAuxComp_apply]; split_ifs with hwi
  · exact le_rfl
  · exact mul_nonneg (not_le.mp hwi).le (lpAuxRoot_nonneg p _)

/-- Coordinate stationarity $(g_i(s) / s)^{p - 1} + g_i(s) - \hat{w}_i = 0$ for $p > 1$, $s > 0$,
and $\hat{w}_i > 0$. -/
theorem lpAuxComp_stationarity {p s : ℝ} (hp : 1 < p) (hs : 0 < s) {d : ℕ}
    (wHat : EuclideanSpace ℝ (Fin d)) {i : Fin d} (hwi : 0 < wHat i) :
    (lpAuxComp p wHat i s / s) ^ (p - 1) + lpAuxComp p wHat i s - wHat i = 0 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let c : ℝ := (wHat i) ^ ((2 - p) / (p - 1))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hwi _
  let α : ℝ := s * c
  have hα_pos : 0 < α := mul_pos hs hc_pos
  let x : ℝ := lpAuxRoot p α
  have hcomp : lpAuxComp p wHat i s = wHat i * x := by
    rw [lpAuxComp_apply, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hwi h).elim]
  have hwc : (wHat i * c) ^ (p - 1) = wHat i := by
    have hexp : 1 + (2 - p) / (p - 1) = 1 / (p - 1) := by
      have hden : p - 1 ≠ 0 := hp1.ne'
      field_simp [hden]; ring
    have hprod : wHat i * c = (wHat i) ^ (1 / (p - 1)) := by
      dsimp only [c]
      calc wHat i * (wHat i) ^ ((2 - p) / (p - 1))
          = (wHat i) ^ (1 : ℝ) * (wHat i) ^ ((2 - p) / (p - 1)) := by rw [Real.rpow_one]
        _ = (wHat i) ^ (1 + (2 - p) / (p - 1)) := (Real.rpow_add hwi _ _).symm
        _ = (wHat i) ^ (1 / (p - 1)) := by rw [hexp]
    rw [hprod, ← Real.rpow_mul hwi.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
  have h1 : wHat i * x / s = (wHat i * c) * (x / α) := by
    dsimp only [α]; field_simp [hs.ne', hc_pos.ne']
  have hdiv_eq : (wHat i * x / s) ^ (p - 1) = wHat i * (x / α) ^ (p - 1) := by
    rw [h1, Real.mul_rpow (mul_nonneg hwi.le hc_pos.le)
      (div_nonneg (lpAuxRoot_nonneg p α) hα_pos.le), hwc]
  rw [hcomp, hdiv_eq]
  have hroot := lpAuxRoot_eq hp hα_pos
  dsimp only [x] at *; nlinarith

/-- Bisection root function $h(s) = (\sum_{i=1}^d g_i(s)^p)^{1 / p} - s$ from Equation
``. -/
noncomputable def lpBisectionFun (p : ℝ) {d : ℕ}
    (wHat : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  (∑ i : Fin d, (lpAuxComp p wHat i s) ^ p) ^ (1 / p) - s

theorem lpBisectionFun_def (p : ℝ) {d : ℕ} (wHat : EuclideanSpace ℝ (Fin d)) :
    lpBisectionFun p wHat = fun s ↦ (∑ i : Fin d, (lpAuxComp p wHat i s) ^ p) ^ (1 / p) - s := by
  rfl

@[simp]
theorem lpBisectionFun_apply (p : ℝ) {d : ℕ} (wHat : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    lpBisectionFun p wHat s = (∑ i : Fin d, (lpAuxComp p wHat i s) ^ p) ^ (1 / p) - s := by rfl

private theorem lpAuxComp_div_strictAnti {p s₁ s₂ : ℝ} (hp : 1 < p) (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    {d : ℕ} (wHat : EuclideanSpace ℝ (Fin d)) {i : Fin d} (hwi : 0 < wHat i) :
    lpAuxComp p wHat i s₂ / s₂ < lpAuxComp p wHat i s₁ / s₁ := by
  let c : ℝ := (wHat i) ^ ((2 - p) / (p - 1))
  have hc : 0 < c := Real.rpow_pos_of_pos hwi _
  have hs₂ : 0 < s₂ := hs₁.trans hs
  have hrew : ∀ s : ℝ, s ≠ 0 →
      lpAuxComp p wHat i s / s =
        (wHat i * c) * (lpAuxRoot p (s * c) / (s * c)) := fun s hs_ne ↦ by
    rw [lpAuxComp_apply, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hwi h).elim]
    change wHat i * lpAuxRoot p (s * c) / s = _; field_simp [hs_ne, hc.ne']
  rw [hrew s₂ hs₂.ne', hrew s₁ hs₁.ne']
  exact mul_lt_mul_of_pos_left
    (lpAuxRoot_div_strictAnti hp (mul_pos hs₁ hc) (mul_lt_mul_of_pos_right hs hc))
    (mul_pos hwi hc)

private theorem ratioSum_strictAnti {p : ℝ} (hp : 1 < p) {d : ℕ}
    {wHat : EuclideanSpace ℝ (Fin d)} (hw : wHat ∈ nonnegOrthant d)
    (hgt : 1 < lpNorm (p / (p - 1)) wHat) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    (∑ i : Fin d, (lpAuxComp p wHat i s₂ / s₂) ^ p) ^ (1 / p) <
      (∑ i : Fin d, (lpAuxComp p wHat i s₁ / s₁) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs₂ : 0 < s₂ := hs₁.trans hs
  have hw_nn : ∀ i : Fin d, 0 ≤ wHat i := (mem_nonnegOrthant_iff wHat).mp hw
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, 0 < wHat i₀ := by
    by_contra hall; push Not at hall
    have hw0 : wHat = 0 := by ext i; exact le_antisymm (hall i) (hw_nn i)
    have hq0 : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
    rw [hw0, lpNorm_zero hq0] at hgt; linarith
  have hle : ∀ i : Fin d,
      (lpAuxComp p wHat i s₂ / s₂) ^ p ≤ (lpAuxComp p wHat i s₁ / s₁) ^ p := fun i ↦ by
    by_cases hwi : wHat i ≤ 0
    · simp [lpAuxComp_apply, hwi, Real.zero_rpow hp0.ne']
    · exact Real.rpow_le_rpow (div_nonneg (lpAuxComp_nonneg _ _ _ _) hs₂.le)
        (lpAuxComp_div_strictAnti hp hs₁ hs wHat (not_le.mp hwi)).le hp0.le
  have hlt_i₀ : (lpAuxComp p wHat i₀ s₂ / s₂) ^ p < (lpAuxComp p wHat i₀ s₁ / s₁) ^ p :=
    Real.rpow_lt_rpow (div_nonneg (lpAuxComp_nonneg _ _ _ _) hs₂.le)
      (lpAuxComp_div_strictAnti hp hs₁ hs wHat hi₀) hp0
  exact Real.rpow_lt_rpow
    (Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg (div_nonneg (lpAuxComp_nonneg _ _ _ _) hs₂.le) p)
    (Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩) (by positivity)

private theorem lpBisectionFun_eq_mul_ratio {p s : ℝ} (hp : 1 < p) (hs : 0 < s) {d : ℕ}
    (wHat : EuclideanSpace ℝ (Fin d)) :
    lpBisectionFun p wHat s =
      s * ((∑ i : Fin d, (lpAuxComp p wHat i s / s) ^ p) ^ (1 / p) - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [lpBisectionFun_apply]
  have hsum : ∑ i : Fin d, (lpAuxComp p wHat i s / s) ^ p =
      (1 / s ^ p) * ∑ i : Fin d, (lpAuxComp p wHat i s) ^ p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.div_rpow (lpAuxComp_nonneg p wHat i s) hs.le p]; ring
  rw [hsum, Real.mul_rpow (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (lpAuxComp_nonneg _ _ _ _) p),
    Real.div_rpow zero_le_one (Real.rpow_nonneg hs.le p), Real.one_rpow,
    ← Real.rpow_mul hs.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  field_simp [hs.ne']

/-- Existence and uniqueness of the positive root $s^*$ of `lpBisectionFun p wHat` when $p > 1$,
$\hat{w} \in \mathbb{R}_+^d$, and $\|\hat{w}\|_q > 1$. -/
theorem existsUnique_pos_lpBisectionFun_eq_zero {p : ℝ} (hp : 1 < p) {d : ℕ}
    {wHat : EuclideanSpace ℝ (Fin d)} (hw : wHat ∈ nonnegOrthant d)
    (hgt : 1 < lpNorm (p / (p - 1)) wHat) :
    ∃! sStar : ℝ, 0 < sStar ∧ lpBisectionFun p wHat sStar = 0 := by
  let q := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := div_pos hp0 hp1
  have hw_nn : ∀ i : Fin d, 0 ≤ wHat i := (mem_nonnegOrthant_iff wHat).mp hw
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, 0 < wHat i₀ := by
    by_contra hall; push Not at hall
    have hw0 : wHat = 0 := by ext i; exact le_antisymm (hall i) (hw_nn i)
    rw [hw0, lpNorm_zero hq0] at hgt; linarith
  let s₂ := lpNorm p wHat
  have hs₂_pos : 0 < s₂ := by
    dsimp only [s₂]; rw [lpNorm_eq_sum hp0]
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi₀.ne') p)
      (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i₀))) _
  have hs₂_neg : lpBisectionFun p wHat s₂ < 0 := by
    rw [lpBisectionFun_apply, sub_neg]
    have hle : ∀ i : Fin d, (lpAuxComp p wHat i s₂) ^ p ≤ |wHat i| ^ p := fun i ↦ by
      rw [abs_of_nonneg (hw_nn i), lpAuxComp_apply]; split_ifs with hwi
      · rw [le_antisymm hwi (hw_nn i)]
      · push Not at hwi
        have hlt1 := (lpAuxRoot_mem_Ioo hp
          (mul_pos hs₂_pos (Real.rpow_pos_of_pos hwi ((2 - p) / (p - 1))))).2
        exact Real.rpow_le_rpow (mul_nonneg hwi.le (lpAuxRoot_nonneg _ _)) (by nlinarith) hp0.le
    have hlt_i₀ : (lpAuxComp p wHat i₀ s₂) ^ p < |wHat i₀| ^ p := by
      rw [abs_of_nonneg (hw_nn i₀), lpAuxComp_apply,
        ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hi₀ h).elim]
      have hlt1 := (lpAuxRoot_mem_Ioo hp
        (mul_pos hs₂_pos (Real.rpow_pos_of_pos hi₀ ((2 - p) / (p - 1))))).2
      exact Real.rpow_lt_rpow (mul_nonneg hi₀.le (lpAuxRoot_nonneg _ _)) (by nlinarith) hp0
    calc (∑ i : Fin d, (lpAuxComp p wHat i s₂) ^ p) ^ (1 / p)
        < (∑ i : Fin d, |wHat i| ^ p) ^ (1 / p) := Real.rpow_lt_rpow
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (lpAuxComp_nonneg _ _ _ _) p)
          (Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩) (by positivity)
      _ = s₂ := (lpNorm_eq_sum hp0 wHat).symm
  obtain ⟨s₁, hs₁_pos, hs₁_le, hs₁_val⟩ :
      ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ s₂ ∧ 0 < lpBisectionFun p wHat s₁ := by
    let φ : ℝ → ℝ := fun s ↦
      ∑ i : Fin d, (max (wHat i - s * (wHat i * (wHat i) ^ ((2 - p) / (p - 1)))) 0) ^ q
    have hφ_cont : Continuous φ := continuous_finset_sum_real Finset.univ fun i _ ↦
      (((continuous_const.sub (continuous_id.mul continuous_const)).max
        continuous_const).rpow_const fun _ ↦ Or.inr hq0.le)
    have hφ0 : 1 < φ 0 := by
      have h1 : 1 < (lpNorm q wHat) ^ q := by simpa using Real.rpow_lt_rpow zero_le_one hgt hq0
      rw [lpNorm_eq_sum hq0, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) q), one_div_mul_cancel hq0.ne', Real.rpow_one] at h1
      have heq0 : φ 0 = ∑ i : Fin d, |wHat i| ^ q := Finset.sum_congr rfl fun i _ ↦ by
        simp [abs_of_nonneg (hw_nn i), max_eq_left (hw_nn i)]
      rwa [heq0]
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.continuousAt_iff.mp hφ_cont.continuousAt ((φ 0 - 1) / 2) (by linarith)
    let s₁ := min (s₂ / 2) (δ / 2)
    have hs₁_pos : 0 < s₁ := lt_min (by positivity) (by positivity)
    have hs₁_le : s₁ ≤ s₂ := (min_le_left _ _).trans (by linarith)
    have hφ_s₁ : 1 < φ s₁ := by
      have hd : dist s₁ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hb := hδ_ball hd; rw [Real.dist_eq, abs_lt] at hb; linarith
    have hle_sum : φ s₁ ≤ ∑ i : Fin d, (lpAuxComp p wHat i s₁ / s₁) ^ p := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hwi : wHat i ≤ 0
      · have hw0 : wHat i = 0 := le_antisymm hwi (hw_nn i)
        simp [lpAuxComp_apply, hw0, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
      · push Not at hwi
        have hstat : (lpAuxComp p wHat i s₁ / s₁) ^ (p - 1) = wHat i - lpAuxComp p wHat i s₁ := by
          linarith [lpAuxComp_stationarity hp hs₁_pos wHat hwi]
        have hqp : (p - 1) * q = p := by dsimp only [q]; field_simp [hp1.ne']
        have hid : (lpAuxComp p wHat i s₁ / s₁) ^ p = (wHat i - lpAuxComp p wHat i s₁) ^ q := by
          calc (lpAuxComp p wHat i s₁ / s₁) ^ p
              = (lpAuxComp p wHat i s₁ / s₁) ^ ((p - 1) * q) := by rw [hqp]
            _ = ((lpAuxComp p wHat i s₁ / s₁) ^ (p - 1)) ^ q :=
                Real.rpow_mul (div_nonneg (lpAuxComp_nonneg _ _ _ _) hs₁_pos.le) (p - 1) q
            _ = (wHat i - lpAuxComp p wHat i s₁) ^ q := by rw [hstat]
        rw [hid]
        have hlt := lpAuxRoot_lt_self hp
          (mul_pos hs₁_pos (Real.rpow_pos_of_pos hwi ((2 - p) / (p - 1))))
        have hcomp_le : lpAuxComp p wHat i s₁ ≤
            s₁ * (wHat i * (wHat i) ^ ((2 - p) / (p - 1))) := by
          rw [lpAuxComp_apply, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hwi h).elim]; nlinarith
        have hmax_le : max (wHat i - s₁ * (wHat i * (wHat i) ^ ((2 - p) / (p - 1)))) 0 ≤
            wHat i - lpAuxComp p wHat i s₁ := max_le (by linarith) (by
          rw [← hstat]
          exact Real.rpow_nonneg (div_nonneg (lpAuxComp_nonneg _ _ _ _) hs₁_pos.le) _)
        exact Real.rpow_le_rpow (le_max_right _ _) hmax_le hq0.le
    refine ⟨s₁, hs₁_pos, hs₁_le, ?_⟩
    rw [lpBisectionFun_eq_mul_ratio hp hs₁_pos]
    have hrpow_gt : 1 < (∑ i : Fin d, (lpAuxComp p wHat i s₁ / s₁) ^ p) ^ (1 / p) := by
      simpa using Real.rpow_lt_rpow zero_le_one (hφ_s₁.trans_le hle_sum) (by positivity)
    nlinarith
  have hcont_h : ContinuousOn (lpBisectionFun p wHat) (Set.Icc s₁ s₂) := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le hs₁_pos hs.1
    refine ContinuousAt.continuousWithinAt ?_
    rw [lpBisectionFun_def]
    refine ((continuousAt_finset_sum_real Finset.univ fun i _ ↦ ?_).rpow_const
      (Or.inr (by positivity))).sub continuousAt_id
    refine ContinuousAt.rpow_const ?_ (Or.inr hp0.le)
    rw [lpAuxComp_def]
    by_cases hwi : wHat i ≤ 0
    · simp [hwi, continuousAt_const]
    · push Not at hwi
      simp only [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hwi h).elim]
      let c_i : ℝ := (wHat i) ^ ((2 - p) / (p - 1))
      have harg : ContinuousAt (fun x : ℝ ↦ x * c_i) s := continuousAt_id.mul continuousAt_const
      have hcont_root : ContinuousAt (fun x : ℝ ↦ lpAuxRoot p (x * c_i)) s :=
        ContinuousAt.comp (g := lpAuxRoot p) (f := fun x : ℝ ↦ x * c_i)
          (continuousAt_lpAuxRoot hp (mul_pos hs_pos (Real.rpow_pos_of_pos hwi _))) harg
      exact continuousAt_const.mul hcont_root
  obtain ⟨sStar, hsStar_mem, hsStar_eq⟩ :=
    intermediate_value_Icc' hs₁_le hcont_h ⟨hs₂_neg.le, hs₁_val.le⟩
  have hsStar_pos : 0 < sStar := lt_of_lt_of_le hs₁_pos hsStar_mem.1
  refine ⟨sStar, ⟨hsStar_pos, hsStar_eq⟩, fun s ⟨hs_pos, hs_eq⟩ ↦ ?_⟩
  have hr_sStar : (∑ i : Fin d, (lpAuxComp p wHat i sStar / sStar) ^ p) ^ (1 / p) = 1 := by
    rw [lpBisectionFun_eq_mul_ratio hp hsStar_pos] at hsStar_eq
    rcases mul_eq_zero.mp hsStar_eq with h0 | h1; · exact (hsStar_pos.ne' h0).elim
    · linarith
  have hr_s : (∑ i : Fin d, (lpAuxComp p wHat i s / s) ^ p) ^ (1 / p) = 1 := by
    rw [lpBisectionFun_eq_mul_ratio hp hs_pos] at hs_eq
    rcases mul_eq_zero.mp hs_eq with h0 | h1; · exact (hs_pos.ne' h0).elim
    · linarith
  rcases lt_trichotomy s sStar with hs_lt | heq | hs_gt
  · linarith [ratioSum_strictAnti hp hw hgt hs_pos hs_lt]
  · exact heq
  · linarith [ratioSum_strictAnti hp hw hgt hsStar_pos hs_gt]

/-- Localization $s^* \in (0, \|\hat{w}\|_p]$ and strict sign separation of `lpBisectionFun`
around its unique positive root $s^*$. -/
theorem lpBisectionFun_sign_and_bounds {p sStar : ℝ} (hp : 1 < p) {d : ℕ}
    {wHat : EuclideanSpace ℝ (Fin d)} (hw : wHat ∈ nonnegOrthant d)
    (hgt : 1 < lpNorm (p / (p - 1)) wHat)
    (hsStar_pos : 0 < sStar) (hsStar_eq : lpBisectionFun p wHat sStar = 0) :
    sStar ∈ Set.Ioc 0 (lpNorm p wHat) ∧
      (∀ s ∈ Set.Ioo 0 sStar, 0 < lpBisectionFun p wHat s) ∧
      (∀ s, sStar < s → lpBisectionFun p wHat s < 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr_star : (∑ i : Fin d, (lpAuxComp p wHat i sStar / sStar) ^ p) ^ (1 / p) = 1 := by
    have h := lpBisectionFun_eq_mul_ratio hp hsStar_pos wHat; rw [hsStar_eq] at h
    rcases mul_eq_zero.mp h.symm with h0 | h1; · exact (hsStar_pos.ne' h0).elim
    · linarith
  have hpos_left : ∀ s ∈ Set.Ioo 0 sStar, 0 < lpBisectionFun p wHat s := fun s ⟨hs0, hslt⟩ ↦ by
    have hanti := ratioSum_strictAnti hp hw hgt hs0 hslt
    rw [hr_star] at hanti; rw [lpBisectionFun_eq_mul_ratio hp hs0]; nlinarith
  have hneg_right : ∀ s, sStar < s → lpBisectionFun p wHat s < 0 := fun s hsgt ↦ by
    have hs0 : 0 < s := hsStar_pos.trans hsgt
    have hanti := ratioSum_strictAnti hp hw hgt hsStar_pos hsgt
    rw [hr_star] at hanti; rw [lpBisectionFun_eq_mul_ratio hp hs0]; nlinarith
  have hsStar_le : sStar ≤ lpNorm p wHat := by
    have hw_nn : ∀ i : Fin d, 0 ≤ wHat i := (mem_nonnegOrthant_iff wHat).mp hw
    have hle : ∀ i : Fin d, (lpAuxComp p wHat i sStar) ^ p ≤ |wHat i| ^ p := fun i ↦ by
      rw [abs_of_nonneg (hw_nn i), lpAuxComp_apply]; split_ifs with hwi
      · rw [le_antisymm hwi (hw_nn i)]
      · push Not at hwi
        have hlt1 := (lpAuxRoot_mem_Ioo hp
          (mul_pos hsStar_pos (Real.rpow_pos_of_pos hwi ((2 - p) / (p - 1))))).2
        exact Real.rpow_le_rpow (mul_nonneg hwi.le (lpAuxRoot_nonneg _ _)) (by nlinarith) hp0.le
    have hsum_le : (∑ i : Fin d, (lpAuxComp p wHat i sStar) ^ p) ^ (1 / p) ≤ lpNorm p wHat := by
      rw [lpNorm_eq_sum hp0]
      exact Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (lpAuxComp_nonneg _ _ _ _) p)
        (Finset.sum_le_sum fun i _ ↦ hle i) (by positivity)
    rw [lpBisectionFun_apply] at hsStar_eq; linarith
  exact ⟨⟨hsStar_pos, hsStar_le⟩, hpos_left, hneg_right⟩

/-- Given the positive root $s^*$ of `lpBisectionFun p wHat`, the vector
$\hat{u}^*_i = g_i(s^*)$ satisfies $\|\hat{u}^*\|_p = s^*$ and is the unique minimizer of
`lpProxNonnegObj p wHat` on `nonnegOrthant d`. -/
theorem isMinOn_lpAuxComp_lpProxNonnegObj {p sStar : ℝ} (hp : 1 < p) {d : ℕ}
    {wHat : EuclideanSpace ℝ (Fin d)} (hw : wHat ∈ nonnegOrthant d)
    (hsStar_pos : 0 < sStar) (hsStar_eq : lpBisectionFun p wHat sStar = 0) :
    let uHatStar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ lpAuxComp p wHat i sStar)
    uHatStar ∈ nonnegOrthant d ∧ lpNorm p uHatStar = sStar ∧
      IsMinOn (lpProxNonnegObj p wHat) (nonnegOrthant d) uHatStar ∧
      ∀ u ∈ nonnegOrthant d, IsMinOn (lpProxNonnegObj p wHat) (nonnegOrthant d) u →
        u = uHatStar := by
  let q := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hw_nn : ∀ i : Fin d, 0 ≤ wHat i := (mem_nonnegOrthant_iff wHat).mp hw
  intro uHatStar
  have hu_nn : ∀ i : Fin d, 0 ≤ uHatStar i := fun i ↦ lpAuxComp_nonneg p wHat i sStar
  have hu_mem : uHatStar ∈ nonnegOrthant d := (mem_nonnegOrthant_iff uHatStar).mpr hu_nn
  have hu_norm : lpNorm p uHatStar = sStar := by
    rw [lpNorm_eq_sum hp0]
    have habs : ∀ i : Fin d, |uHatStar i| = lpAuxComp p wHat i sStar :=
      fun i ↦ abs_of_nonneg (hu_nn i)
    simp_rw [habs]; linarith [lpBisectionFun_apply p wHat sStar, hsStar_eq]
  let ξ : Fin d → ℝ := fun i ↦ (uHatStar i / sStar) ^ (p - 1)
  have hξ_nn : ∀ i : Fin d, 0 ≤ ξ i :=
    fun i ↦ Real.rpow_nonneg (div_nonneg (hu_nn i) hsStar_pos.le) _
  have hξ_eq : ∀ i : Fin d, ξ i = wHat i - uHatStar i := fun i ↦ by
    dsimp only [ξ]
    change (lpAuxComp p wHat i sStar / sStar) ^ (p - 1) = wHat i - lpAuxComp p wHat i sStar
    by_cases hwi : wHat i ≤ 0
    · have hw0 : wHat i = 0 := le_antisymm hwi (hw_nn i)
      simp [lpAuxComp_apply, hw0, Real.zero_rpow hp1.ne']
    · linarith [lpAuxComp_stationarity hp hsStar_pos wHat (not_le.mp hwi)]
  have hsum_up : ∑ i : Fin d, (uHatStar i) ^ p = sStar ^ p := by
    have h1 : (∑ i : Fin d, (uHatStar i) ^ p) ^ (1 / p) = sStar := by
      have habs : ∀ i : Fin d, |uHatStar i| = uHatStar i := fun i ↦ abs_of_nonneg (hu_nn i)
      rw [← hu_norm, lpNorm_eq_sum hp0]; simp_rw [habs]
    rw [← h1, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu_nn i) p),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hξ_qnorm : (∑ i : Fin d, |ξ i| ^ q) ^ (1 / q) = 1 := by
    have hqp : (p - 1) * q = p := by dsimp only [q]; field_simp [hp1.ne']
    have hsum : ∑ i : Fin d, |ξ i| ^ q = 1 := by
      have hterm : ∀ i : Fin d, |ξ i| ^ q = (uHatStar i) ^ p / sStar ^ p := fun i ↦ by
        rw [abs_of_nonneg (hξ_nn i)]; dsimp only [ξ]
        rw [← Real.rpow_mul (div_nonneg (hu_nn i) hsStar_pos.le), hqp,
          Real.div_rpow (hu_nn i) hsStar_pos.le p]
      simp_rw [hterm, ← Finset.sum_div, hsum_up]
      exact div_self (Real.rpow_pos_of_pos hsStar_pos p).ne'
    rw [hsum, Real.one_rpow]
  have hu_ξ : ∑ i : Fin d, uHatStar i * ξ i = sStar := by
    have hterm : ∀ i : Fin d, uHatStar i * ξ i = (uHatStar i) ^ p / sStar ^ (p - 1) := fun i ↦ by
      dsimp only [ξ]; rw [Real.div_rpow (hu_nn i) hsStar_pos.le (p - 1)]
      rcases eq_or_lt_of_le (hu_nn i) with hz | hpos
      · rw [← hz, zero_mul, Real.zero_rpow hp0.ne', zero_div]
      · rw [mul_div_assoc', mul_comm, ← Real.rpow_add_one hpos.ne' (p - 1), sub_add_cancel]
    simp_rw [hterm, ← Finset.sum_div, hsum_up]
    have hexp : p - (p - 1) = 1 := by ring
    rw [← Real.rpow_sub hsStar_pos, hexp, Real.rpow_one]
  have hmargin : ∀ u : EuclideanSpace ℝ (Fin d),
      lpProxNonnegObj p wHat uHatStar + (1 / 2) * ‖u - uHatStar‖ ^ 2 ≤
        lpProxNonnegObj p wHat u := fun u ↦ by
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ u ξ hpq
    rw [← lpNorm_eq_sum hp0, hξ_qnorm, mul_one] at hholder
    have hinner_diff : ⟪u - uHatStar, uHatStar - wHat⟫ =
        (∑ i : Fin d, uHatStar i * ξ i) - ∑ i : Fin d, u i * ξ i := by
      rw [euclidean_inner_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (u i - uHatStar i) * (uHatStar i - wHat i) = uHatStar i * ξ i - u i * ξ i
      rw [hξ_eq i]; ring
    have hnorm_split : ‖u - wHat‖ ^ 2 =
        ‖uHatStar - wHat‖ ^ 2 + 2 * ⟪u - uHatStar, uHatStar - wHat⟫ + ‖u - uHatStar‖ ^ 2 := by
      have h1 : u - wHat = (uHatStar - wHat) + (u - uHatStar) := by abel
      rw [h1, norm_add_sq_real, real_inner_comm]
    rw [lpProxNonnegObj_apply, lpProxNonnegObj_apply, hu_norm, hnorm_split, hinner_diff, hu_ξ]
    linarith [hholder]
  have hmin : IsMinOn (lpProxNonnegObj p wHat) (nonnegOrthant d) uHatStar := fun u _ ↦ by
    change lpProxNonnegObj p wHat uHatStar ≤ _; linarith [hmargin u, sq_nonneg ‖u - uHatStar‖]
  refine ⟨hu_mem, hu_norm, hmin, fun u _ hu_min ↦ ?_⟩
  have hle : lpProxNonnegObj p wHat u ≤ lpProxNonnegObj p wHat uHatStar := hu_min hu_mem
  have hsq_le : ‖u - uHatStar‖ ^ 2 ≤ 0 := by linarith [hmargin u]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))))

/-- Single bisection interval update of Algorithm ``. -/
noncomputable def lpBisectionStep (p : ℝ) {d : ℕ}
    (wHat : EuclideanSpace ℝ (Fin d)) (bounds : ℝ × ℝ) : ℝ × ℝ :=
  let sMid := (bounds.1 + bounds.2) / 2
  if (∑ i : Fin d, (lpAuxComp p wHat i sMid) ^ p) ^ (1 / p) < sMid then (bounds.1, sMid)
  else (sMid, bounds.2)

theorem lpBisectionStep_def (p : ℝ) {d : ℕ}
    (wHat : EuclideanSpace ℝ (Fin d)) (bounds : ℝ × ℝ) :
    lpBisectionStep p wHat bounds =
      let sMid := (bounds.1 + bounds.2) / 2
      if (∑ i : Fin d, (lpAuxComp p wHat i sMid) ^ p) ^ (1 / p) < sMid then (bounds.1, sMid)
      else (sMid, bounds.2) := by rfl

/-- Bisection interval sequence $(s_{L, k}, s_{U, k})$ of Algorithm `` initialized
at $(0, \|\hat{w}\|_p)$. -/
noncomputable def lpBisectionIter (p : ℝ) {d : ℕ}
    (wHat : EuclideanSpace ℝ (Fin d)) : ℕ → ℝ × ℝ
  | 0 => (0, lpNorm p wHat)
  | k + 1 => lpBisectionStep p wHat (lpBisectionIter p wHat k)

@[simp]
theorem lpBisectionIter_zero (p : ℝ) {d : ℕ} (wHat : EuclideanSpace ℝ (Fin d)) :
    lpBisectionIter p wHat 0 = (0, lpNorm p wHat) := by rfl

@[simp]
theorem lpBisectionIter_succ (p : ℝ) {d : ℕ} (wHat : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    lpBisectionIter p wHat (k + 1) = lpBisectionStep p wHat (lpBisectionIter p wHat k) := by rfl

/-- Exact bracketing invariant $s^* \in [s_{L, k}, s_{U, k}]$ and interval-halving identity
$s_{U, k} - s_{L, k} = \|\hat{w}\|_p / 2^k$ of Algorithm ``. -/
theorem lpBisectionIter_mem_Icc_and_sub_eq {p sStar : ℝ} (hp : 1 < p) {d : ℕ}
    {wHat : EuclideanSpace ℝ (Fin d)} (hw : wHat ∈ nonnegOrthant d)
    (hgt : 1 < lpNorm (p / (p - 1)) wHat)
    (hsStar_pos : 0 < sStar) (hsStar_eq : lpBisectionFun p wHat sStar = 0) (k : ℕ) :
    sStar ∈ Set.Icc (lpBisectionIter p wHat k).1 (lpBisectionIter p wHat k).2 ∧
      (lpBisectionIter p wHat k).2 - (lpBisectionIter p wHat k).1 = lpNorm p wHat / 2 ^ k := by
  obtain ⟨⟨_, hsStar_le⟩, hpos_left, hneg_right⟩ :=
    lpBisectionFun_sign_and_bounds hp hw hgt hsStar_pos hsStar_eq
  suffices hmain : ∀ n : ℕ, 0 ≤ (lpBisectionIter p wHat n).1 ∧
      sStar ∈ Set.Icc (lpBisectionIter p wHat n).1 (lpBisectionIter p wHat n).2 ∧
      (lpBisectionIter p wHat n).2 - (lpBisectionIter p wHat n).1 = lpNorm p wHat / 2 ^ n from
    (hmain k).2
  intro n; induction n with
  | zero => simp [hsStar_pos.le, hsStar_le]
  | succ n ih =>
    obtain ⟨hL0, ⟨hLs, hsU⟩, hlen⟩ := ih
    let sL := (lpBisectionIter p wHat n).1
    let sU := (lpBisectionIter p wHat n).2
    let sMid := (sL + sU) / 2
    have hdiff_pos : 0 < sU - sL := by
      change 0 < (lpBisectionIter p wHat n).2 - (lpBisectionIter p wHat n).1
      rw [hlen]; have : 0 < lpNorm p wHat := lt_of_lt_of_le hsStar_pos hsStar_le; positivity
    have hsMid_pos : 0 < sMid := by dsimp only [sMid]; linarith
    rw [lpBisectionIter_succ, lpBisectionStep_def]
    dsimp only; split_ifs with hcond
    · have hneg : lpBisectionFun p wHat sMid < 0 := by
        rw [lpBisectionFun_apply]; exact sub_neg.mpr hcond
      have hs_le_mid : sStar ≤ sMid := by
        by_contra hlt; push Not at hlt
        exact (not_lt_of_gt hneg) (hpos_left sMid ⟨hsMid_pos, hlt⟩)
      refine ⟨hL0, ⟨hLs, hs_le_mid⟩, ?_⟩
      calc sMid - sL = (sU - sL) / 2 := by dsimp only [sMid]; ring
        _ = lpNorm p wHat / 2 ^ (n + 1) := by rw [hlen, div_div, ← pow_succ]
    · have hnn : 0 ≤ lpBisectionFun p wHat sMid := by
        rw [lpBisectionFun_apply]; exact sub_nonneg.mpr (not_lt.mp hcond)
      have hmid_le_s : sMid ≤ sStar := by
        by_contra hgt_mid; push Not at hgt_mid
        exact (not_le_of_gt (hneg_right sMid hgt_mid)) hnn
      refine ⟨hsMid_pos.le, ⟨hmid_le_s, hsU⟩, ?_⟩
      calc sU - sMid = (sU - sL) / 2 := by dsimp only [sMid]; ring
        _ = lpNorm p wHat / 2 ^ (n + 1) := by rw [hlen, div_div, ← pow_succ]

/-- Midpoint error bound $|(s_{L, K} + s_{U, K}) / 2 - s^*| \le \|\hat{w}\|_p / 2^{K + 1}$ after
$K$ bisection rounds of Algorithm ``. -/
theorem lpBisectionIter_midpoint_error_le {p sStar : ℝ} (hp : 1 < p) {d : ℕ}
    {wHat : EuclideanSpace ℝ (Fin d)} (hw : wHat ∈ nonnegOrthant d)
    (hgt : 1 < lpNorm (p / (p - 1)) wHat)
    (hsStar_pos : 0 < sStar) (hsStar_eq : lpBisectionFun p wHat sStar = 0) (K : ℕ) :
    |((lpBisectionIter p wHat K).1 + (lpBisectionIter p wHat K).2) / 2 - sStar| ≤
      lpNorm p wHat / 2 ^ (K + 1) := by
  obtain ⟨⟨hLs, hsU⟩, hlen⟩ :=
    lpBisectionIter_mem_Icc_and_sub_eq hp hw hgt hsStar_pos hsStar_eq K
  calc |((lpBisectionIter p wHat K).1 + (lpBisectionIter p wHat K).2) / 2 - sStar|
      ≤ ((lpBisectionIter p wHat K).2 - (lpBisectionIter p wHat K).1) / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
    _ = lpNorm p wHat / 2 ^ (K + 1) := by rw [hlen, div_div, ← pow_succ]

/-- End-to-end correctness and convergence rate of Algorithm `` for computing
`lpProx p ρ w` when $p > 1$ and $\rho > 0$. -/
theorem lpProx_eq_of_bisection {p ρ : ℝ} (hp : 1 < p) (hρ : 0 < ρ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) :
    (lpNorm (p / (p - 1)) (rescaledNonnegVec ρ w) ≤ 1 → lpProx p ρ w = 0) ∧
    (1 < lpNorm (p / (p - 1)) (rescaledNonnegVec ρ w) →
      ∃! sStar : ℝ, 0 < sStar ∧ lpBisectionFun p (rescaledNonnegVec ρ w) sStar = 0 ∧
        lpProx p ρ w =
          WithLp.toLp 2 (fun i ↦ (Real.sign (w i) / ρ) *
            lpAuxComp p (rescaledNonnegVec ρ w) i sStar) ∧
        lpNorm p (lpProx p ρ w) = sStar / ρ ∧
        ∀ K : ℕ,
          |((lpBisectionIter p (rescaledNonnegVec ρ w) K).1 +
              (lpBisectionIter p (rescaledNonnegVec ρ w) K).2) / 2 - sStar| ≤
            lpNorm p (rescaledNonnegVec ρ w) / 2 ^ (K + 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let wHat := rescaledNonnegVec ρ w
  have hw : wHat ∈ nonnegOrthant d := rescaledNonnegVec_mem_nonnegOrthant hρ.le w
  constructor
  · intro hle
    have hmin0 : IsMinOn (lpProxNonnegObj p wHat) (nonnegOrthant d) 0 :=
      (isMinOn_zero_lpProxNonnegObj_iff hp hw).mpr hle
    obtain ⟨_, _, hprox⟩ :=
      lpProx_eq_of_isMinOn_lpProxNonnegObj hp.le hρ w
        ((mem_nonnegOrthant_iff (0 : EuclideanSpace ℝ (Fin d))).mpr fun _ ↦ le_rfl) hmin0
    rw [← hprox]
    ext i
    change (if 0 ≤ w i then (1 : ℝ) else -1) * (0 : EuclideanSpace ℝ (Fin d)) i / ρ = 0
    simp
  · intro hgt
    obtain ⟨sStar, ⟨hsStar_pos, hsStar_eq⟩, hsStar_uniq⟩ :=
      existsUnique_pos_lpBisectionFun_eq_zero hp hw hgt
    let uHatStar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ lpAuxComp p wHat i sStar)
    obtain ⟨hu_mem, hu_norm, hu_min, _⟩ :=
      isMinOn_lpAuxComp_lpProxNonnegObj hp hw hsStar_pos hsStar_eq
    obtain ⟨hsign, _, hprox⟩ :=
      lpProx_eq_of_isMinOn_lpProxNonnegObj hp.le hρ w hu_mem hu_min
    have hprox_eq : lpProx p ρ w =
        WithLp.toLp 2 (fun i ↦ (Real.sign (w i) / ρ) * lpAuxComp p wHat i sStar) := by
      ext i
      rw [← hprox, hsign i]
    have hnorm_eq : lpNorm p (lpProx p ρ w) = sStar / ρ := by
      have hscale : lpNorm p (ρ • lpProx p ρ w) = lpNorm p uHatStar := by
        rw [lpNorm_eq_sum hp0, lpNorm_eq_sum hp0]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (ρ • lpProx p ρ w) i = (if 0 ≤ w i then (1 : ℝ) else -1) * uHatStar i := by
          rw [← hprox]
          change ρ * ((if 0 ≤ w i then (1 : ℝ) else -1) * uHatStar i / ρ) = _
          field_simp [hρ.ne']
        rw [hi, abs_mul]
        split_ifs <;> simp
      rw [lpNorm_smul hp.le, abs_of_pos hρ, hu_norm] at hscale
      exact (eq_div_iff hρ.ne').mpr (by linarith)
    refine ⟨sStar, ⟨hsStar_pos, hsStar_eq, hprox_eq, hnorm_eq, fun K ↦
      lpBisectionIter_midpoint_error_le hp hw hgt hsStar_pos hsStar_eq K⟩,
      fun s ⟨hs_pos, hs_eq, _⟩ ↦ hsStar_uniq s ⟨hs_pos, hs_eq⟩⟩

end Papers.arxiv_2106_10759
