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

public import Papers.arxiv_2106_10759.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.Compact

/-!
# Model-Based Optimization Subproblems and Armijo Line Search

This module formalizes the model-based optimization (MBO) subproblem theory and the Armijo
backtracking line search algorithm for Moharrer, Kamran, Yeh, and Ioannidis, *Robust Regression via
Model Based Methods* (`arXiv:2106.10759v1`), under standard Lean axioms. The iterative MBO sequence
and Proposition 1 (``) are formalized in
`Papers.arxiv_2106_10759.MboConvergence`.

## Main declarations

- `Papers.arxiv_2106_10759.continuous_of_convexOn_univ`,
  `Papers.arxiv_2106_10759.convexOn_linearizedSampleLoss`,
  `Papers.arxiv_2106_10759.convexOn_modelFiniteObj`,
  `Papers.arxiv_2106_10759.strongConvexOn_proxModelFiniteObj`, and
  `Papers.arxiv_2106_10759.existsUnique_isMinOn_proxModelFiniteObj`: convexity, strong
  convexity, automatic continuity, and unique minimizer existence for the model subproblems.
- `Papers.arxiv_2106_10759.robustRegFiniteObj_sub_modelFiniteObj_isLittleO`,
  `Papers.arxiv_2106_10759.isStationaryPoint_iff_zero_mem_frechetSubdiff`,
  `Papers.arxiv_2106_10759.isStationaryPoint_iff_forall_modelFiniteObj_le`, and
  `Papers.arxiv_2106_10759.isStationaryPoint_iff_isMinOn_modelObj`: first-order Taylor
  approximation accuracy and equivalence between limiting stationarity, Fréchet stationarity,
  and optimality of the linearized model at the expansion point.
- `Papers.arxiv_2106_10759.exists_armijo_exponent`,
  `Papers.arxiv_2106_10759.lsaStepSize`, and
  `Papers.arxiv_2106_10759.mboUpdate`: finite termination of the Armijo backtracking line
  search and single-step MBO update properties.

## Source correspondence

- Convexity and strong convexity of the MBO model subproblems: `main.tex`, lines 354--365
  (``, ``, ``).
- Backtracking Armijo line search and finite termination: `suppl.tex`, lines 4--29
  (``, ``, ``).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_10759

open Asymptotics Filter Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Convexity, Strong Convexity, and Subproblem Solvability -/

/-- Any finite-valued convex function on `EuclideanSpace ℝ (Fin d)` is continuous everywhere. -/
theorem continuous_of_convexOn_univ {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : Continuous g :=
  continuousOn_univ.mp (hg.continuousOn isOpen_univ)

/-- Bound $\|v\|_p \le N^{1/p} \|v\|_2$ relating `lpNorm p` to the Euclidean norm for $p > 0$. -/
theorem lpNorm_le_rpow_card_mul_norm {p : ℝ} (hp : 0 < p) {N : ℕ}
    (v : EuclideanSpace ℝ (Fin N)) :
    lpNorm p v ≤ (N : ℝ) ^ (1 / p) * ‖v‖ := by
  refine lpNorm_le_rpow_card_mul hp (norm_nonneg v) fun i ↦ ?_
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v i

/-- Convexity of the per-sample linearized $\ell_p$ loss around $\bar{\theta}$ for $p \ge 1$. -/
theorem convexOn_linearizedSampleLoss {p : ℝ} (hp : 1 ≤ p) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θBar : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (linearizedSampleLoss p F θBar x) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  let L := fderiv ℝ (fun θ' ↦ F θ' x) θBar
  have haff : F θBar x + L ((a • θ₁ + b • θ₂) - θBar) =
      a • (F θBar x + L (θ₁ - θBar)) + b • (F θBar x + L (θ₂ - θBar)) := by
    have hsub : (a • θ₁ + b • θ₂) - θBar = a • (θ₁ - θBar) + b • (θ₂ - θBar) := by
      calc (a • θ₁ + b • θ₂) - θBar
          = (a • θ₁ + b • θ₂) - (a + b) • θBar := by rw [hab, one_smul]
        _ = a • (θ₁ - θBar) + b • (θ₂ - θBar) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
    have hconst : F θBar x = a • F θBar x + b • F θBar x := by
      rw [← add_smul, hab, one_smul]
    rw [hsub, map_add, map_smul, map_smul]
    conv_lhs => rw [hconst]
    simp only [smul_add]
    abel
  simp only [linearizedSampleLoss_apply]
  rw [haff]
  exact (convexOn_lpNorm hp N).2 trivial trivial ha hb hab

/-- Convexity of the finite-valued MBO model objective on $\mathcal{C}$ whenever $p \ge 1$ and
$g$ is convex on $\mathcal{C}$. -/
theorem convexOn_modelFiniteObj {p : ℝ} (hp : 1 ≤ p) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hg : ConvexOn ℝ C g) (θBar : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ C (modelFiniteObj p F x g θBar) := by
  refine ⟨hg.1, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
  have hsum : ∑ i : Fin n, linearizedSampleLoss p F θBar (x i) (a • θ₁ + b • θ₂) ≤
      a * (∑ i : Fin n, linearizedSampleLoss p F θBar (x i) θ₁) +
        b * (∑ i : Fin n, linearizedSampleLoss p F θBar (x i) θ₂) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [smul_eq_mul] using
        (convexOn_linearizedSampleLoss hp F θBar (x i)).2 trivial trivial ha hb hab
  have havg : (1 / (n : ℝ)) *
        (∑ i : Fin n, linearizedSampleLoss p F θBar (x i) (a • θ₁ + b • θ₂)) ≤
      a * ((1 / (n : ℝ)) * ∑ i : Fin n, linearizedSampleLoss p F θBar (x i) θ₁) +
        b * ((1 / (n : ℝ)) * ∑ i : Fin n, linearizedSampleLoss p F θBar (x i) θ₂) := by
    calc (1 / (n : ℝ)) * (∑ i : Fin n, linearizedSampleLoss p F θBar (x i) (a • θ₁ + b • θ₂))
        ≤ (1 / (n : ℝ)) * (a * (∑ i : Fin n, linearizedSampleLoss p F θBar (x i) θ₁) +
            b * (∑ i : Fin n, linearizedSampleLoss p F θBar (x i) θ₂)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = a * ((1 / (n : ℝ)) * ∑ i : Fin n, linearizedSampleLoss p F θBar (x i) θ₁) +
            b * ((1 / (n : ℝ)) * ∑ i : Fin n, linearizedSampleLoss p F θBar (x i) θ₂) := by
          ring
  have hg_ineq := hg.2 hθ₁ hθ₂ ha hb hab
  simp only [modelFiniteObj_apply, smul_eq_mul] at hg_ineq ⊢
  linarith

/-- Strong convexity with modulus $h$ of the proximal model objective
$F_{\bar{\theta}}(\theta) + \frac{h}{2}\|\theta - \bar{\theta}\|_2^2$ on $\mathcal{C}$. -/
theorem strongConvexOn_proxModelFiniteObj {p h : ℝ} (hp : 1 ≤ p) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hg : ConvexOn ℝ C g) (θBar : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn C h (proxModelFiniteObj p h F x g θBar) := by
  rw [strongConvexOn_iff_convex]
  have hmod := convexOn_modelFiniteObj hp F x hg θBar
  refine ⟨hg.1, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
  have h1 := hmod.2 hθ₁ hθ₂ ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  have hsq : ∀ θ : EuclideanSpace ℝ (Fin d),
      proxModelFiniteObj p h F x g θBar θ - h / 2 * ‖θ‖ ^ 2 =
        modelFiniteObj p F x g θBar θ - h * ⟪θ, θBar⟫ + (h / 2) * ‖θBar‖ ^ 2 := fun θ ↦ by
    simp only [proxModelFiniteObj_apply, norm_sub_sq_real]
    ring
  simp only [hsq, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  calc modelFiniteObj p F x g θBar (a • θ₁ + b • θ₂) -
        h * (a * ⟪θ₁, θBar⟫ + b * ⟪θ₂, θBar⟫) + (h / 2) * ‖θBar‖ ^ 2
      ≤ (a * modelFiniteObj p F x g θBar θ₁ + b * modelFiniteObj p F x g θBar θ₂) -
          h * (a * ⟪θ₁, θBar⟫ + b * ⟪θ₂, θBar⟫) + (a + b) * ((h / 2) * ‖θBar‖ ^ 2) := by
        rw [hab, one_mul]
        linarith
    _ = a * (modelFiniteObj p F x g θBar θ₁ - h * ⟪θ₁, θBar⟫ + (h / 2) * ‖θBar‖ ^ 2) +
          b * (modelFiniteObj p F x g θBar θ₂ - h * ⟪θ₂, θBar⟫ + (h / 2) * ‖θBar‖ ^ 2) := by
        ring

/-- Strict convexity of `proxModelFiniteObj` on $\mathcal{C}$ for $p \ge 1$ and $h > 0$. -/
theorem strictConvexOn_proxModelFiniteObj {p h : ℝ} (hp : 1 ≤ p) (hh : 0 < h) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hg : ConvexOn ℝ C g) (θBar : EuclideanSpace ℝ (Fin d)) :
    StrictConvexOn ℝ C (proxModelFiniteObj p h F x g θBar) :=
  (strongConvexOn_proxModelFiniteObj hp F x hg θBar).strictConvexOn hh

private lemma affine_minorant_of_convexOn_univ {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ A B : ℝ, 0 ≤ A ∧ ∀ θ, -A * ‖θ - θ₀‖ - B ≤ φ θ := by
  have hcont : Continuous φ := continuous_of_convexOn_univ hφ
  have hcomp : IsCompact (Metric.closedBall θ₀ 1) := isCompact_closedBall θ₀ 1
  obtain ⟨m, hm⟩ := hcomp.bddBelow_image hcont.continuousOn
  let A : ℝ := max (|φ θ₀ - m|) 0
  let B : ℝ := |φ θ₀| + |m|
  refine ⟨A, B, le_max_right _ _, fun θ ↦ ?_⟩
  by_cases hnorm : ‖θ - θ₀‖ ≤ 1
  · have hmem : θ ∈ Metric.closedBall θ₀ 1 := by rwa [Metric.mem_closedBall, dist_eq_norm]
    have hmθ : m ≤ φ θ := hm (Set.mem_image_of_mem φ hmem)
    have hA0 : 0 ≤ A * ‖θ - θ₀‖ := mul_nonneg (le_max_right _ _) (norm_nonneg _)
    have hmB : -B ≤ m := by
      dsimp [B]
      linarith [neg_abs_le m, abs_nonneg (φ θ₀)]
    linarith
  · push Not at hnorm
    have hpos : 0 < ‖θ - θ₀‖ := zero_lt_one.trans hnorm
    let t : ℝ := 1 / ‖θ - θ₀‖
    have ht_pos : 0 < t := div_pos zero_lt_one hpos
    have ht_le : t ≤ 1 := div_le_one_of_le₀ hnorm.le hpos.le
    let u : EuclideanSpace ℝ (Fin d) := (1 - t) • θ₀ + t • θ
    have hu_sub : u - θ₀ = t • (θ - θ₀) := by
      dsimp [u]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hu_mem : u ∈ Metric.closedBall θ₀ 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, hu_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      dsimp [t]
      rw [one_div_mul_cancel hpos.ne']
    have hmu : m ≤ φ u := hm (Set.mem_image_of_mem φ hu_mem)
    have hconv := hφ.2 (x := θ₀) trivial (y := θ) trivial
      (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    have hineq : m ≤ (1 - t) * φ θ₀ + t * φ θ := hmu.trans hconv
    have hmul : m * ‖θ - θ₀‖ ≤ (1 - t) * φ θ₀ * ‖θ - θ₀‖ + (t * ‖θ - θ₀‖) * φ θ := by
      have := mul_le_mul_of_nonneg_right hineq hpos.le
      linarith
    have ht_cancel : t * ‖θ - θ₀‖ = 1 := one_div_mul_cancel hpos.ne'
    have h1_cancel : (1 - t) * φ θ₀ * ‖θ - θ₀‖ = φ θ₀ * ‖θ - θ₀‖ - φ θ₀ := by
      calc (1 - t) * φ θ₀ * ‖θ - θ₀‖
          = φ θ₀ * ‖θ - θ₀‖ - (t * ‖θ - θ₀‖) * φ θ₀ := by ring
        _ = φ θ₀ * ‖θ - θ₀‖ - φ θ₀ := by rw [ht_cancel, one_mul]
    rw [ht_cancel, one_mul, h1_cancel] at hmul
    have hφ_sub : (m - φ θ₀) * ‖θ - θ₀‖ + φ θ₀ ≤ φ θ := by linarith
    have hA_le : -A ≤ m - φ θ₀ := by
      have : |φ θ₀ - m| ≤ A := le_max_left _ _
      linarith [le_abs_self (φ θ₀ - m)]
    have hA_mul : -A * ‖θ - θ₀‖ ≤ (m - φ θ₀) * ‖θ - θ₀‖ :=
      mul_le_mul_of_nonneg_right hA_le hpos.le
    have hB_le : -B ≤ φ θ₀ := by
      dsimp [B]
      linarith [neg_abs_le (φ θ₀), abs_nonneg m]
    linarith

/-- Existence and uniqueness of the minimizer of `proxModelFiniteObj` over any nonempty closed
convex constraint set $\mathcal{C}$ when $p \ge 1$, $h > 0$, and $g$ is convex on
$\mathbb{R}^d$. -/
theorem existsUnique_isMinOn_proxModelFiniteObj {p h : ℝ} (hp : 1 ≤ p) (hh : 0 < h)
    {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hg : ConvexOn ℝ Set.univ g) (θBar : EuclideanSpace ℝ (Fin d)) :
    ∃! θStar, θStar ∈ C ∧ IsMinOn (proxModelFiniteObj p h F x g θBar) C θStar := by
  obtain ⟨θ₀, hθ₀⟩ := hC_ne
  let ψ := proxModelFiniteObj p h F x g θBar
  have hmod_univ : ConvexOn ℝ Set.univ (modelFiniteObj p F x g θBar) :=
    convexOn_modelFiniteObj hp F x hg θBar
  have hψ_univ : ConvexOn ℝ Set.univ ψ :=
    (strongConvexOn_proxModelFiniteObj (h := h) hp F x hg θBar).convexOn fun r ↦ by
      change 0 ≤ h / 2 * r ^ 2
      positivity
  have hψ_cont : Continuous ψ := continuous_of_convexOn_univ hψ_univ
  obtain ⟨A, B, hA, hminor⟩ := affine_minorant_of_convexOn_univ hmod_univ θBar
  let M₀ : ℝ := max (ψ θ₀ + B) 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  let R : ℝ := max ‖θ₀ - θBar‖ (1 + (2 * A + 2 * M₀) / h)
  let K : Set (EuclideanSpace ℝ (Fin d)) := C ∩ Metric.closedBall θBar R
  have hK_comp : IsCompact K := (isCompact_closedBall θBar R).inter_left hC_closed
  have hθ₀_K : θ₀ ∈ K := ⟨hθ₀, by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_max_left _ _⟩
  obtain ⟨θStar, hθStar_K, hmin_K⟩ := hK_comp.exists_isMinOn ⟨θ₀, hθ₀_K⟩ hψ_cont.continuousOn
  have hmin_C : IsMinOn ψ C θStar := by
    rw [isMinOn_iff]
    intro θ hθ
    by_cases hball : θ ∈ Metric.closedBall θBar R
    · exact isMinOn_iff.mp hmin_K θ ⟨hθ, hball⟩
    · have hle₀ : ψ θStar ≤ ψ θ₀ := isMinOn_iff.mp hmin_K θ₀ hθ₀_K
      rw [Metric.mem_closedBall, dist_eq_norm] at hball
      push Not at hball
      let t : ℝ := ‖θ - θBar‖
      have ht_gt : 1 + (2 * A + 2 * M₀) / h < t := (le_max_right _ _).trans_lt hball
      have ht_gt1 : 1 < t := by
        have hdiv : 0 ≤ (2 * A + 2 * M₀) / h := by positivity
        linarith
      have ht_div : (2 * A + 2 * M₀) / h < t := by linarith
      have hlin_gt : A + M₀ < (h / 2) * t := by
        have hmul := (div_lt_iff₀ hh).mp ht_div
        linarith
      have hprod_gt : M₀ < ((h / 2) * t - A) * t := by
        have hpos_coeff : 0 < (h / 2) * t - A := by linarith
        nlinarith
      have hψ_lower : ((h / 2) * t - A) * t - B ≤ ψ θ := by
        have hm := hminor θ
        dsimp only [ψ]
        rw [proxModelFiniteObj_apply]
        change ((h / 2) * t - A) * t - B ≤
          modelFiniteObj p F x g θBar θ + (h / 2) * t ^ 2
        nlinarith
      have hM₀_ge : ψ θ₀ + B ≤ M₀ := le_max_left _ _
      linarith
  refine ⟨θStar, ⟨hθStar_K.1, hmin_C⟩, fun θ' ⟨hθ'_C, hmin'⟩ ↦ ?_⟩
  have hstrict := strictConvexOn_proxModelFiniteObj hp hh F x
    (hg.subset (Set.subset_univ C) hC_conv) θBar
  exact hstrict.eq_of_isMinOn hmin' hmin_C hθ'_C hθStar_K.1

/-! ### First-Order Taylor Error and Stationarity Characterizations -/

/-- First-order Taylor approximation property: the difference between the finite-valued robust
regression objective and the linearized MBO model around $\bar{\theta}$ is $o(\|\theta -
\bar{\theta}\|_2)$ as $\theta \to \bar{\theta}$. -/
theorem robustRegFiniteObj_sub_modelFiniteObj_isLittleO {p : ℝ} (hp : 1 ≤ p)
    {d m N n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {θBar : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun θ ↦ F θ (x i)) θBar) :
    (fun θ ↦ robustRegFiniteObj p F x g θ - modelFiniteObj p F x g θBar θ) =o[𝓝 θBar]
      (fun θ ↦ θ - θBar) := by
  rw [isLittleO_iff]
  intro c hc
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let K : ℝ := (N : ℝ) ^ (1 / p) + 1
  have hK_pos : 0 < K := by positivity
  have hε_pos : 0 < c / K := div_pos hc hK_pos
  have hev_all : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∀ᶠ θ in 𝓝 θBar,
        ‖F θ (x i) - F θBar (x i) -
            fderiv ℝ (fun θ' ↦ F θ' (x i)) θBar (θ - θBar)‖ ≤ (c / K) * ‖θ - θBar‖ :=
    fun i _ ↦ isLittleO_iff.mp (hdiff i).hasFDerivAt.isLittleO hε_pos
  filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr hev_all] with θ hθ
  have hterm : ∀ i : Fin n,
      |lpNorm p (F θ (x i)) - linearizedSampleLoss p F θBar (x i) θ| ≤
        c * ‖θ - θBar‖ := fun i ↦ by
    have h1 := abs_lpNorm_sub_lpNorm_le hp (F θ (x i))
      (F θBar (x i) + fderiv ℝ (fun θ' ↦ F θ' (x i)) θBar (θ - θBar))
    have hsub_eq : F θ (x i) -
        (F θBar (x i) + fderiv ℝ (fun θ' ↦ F θ' (x i)) θBar (θ - θBar)) =
        F θ (x i) - F θBar (x i) - fderiv ℝ (fun θ' ↦ F θ' (x i)) θBar (θ - θBar) := by
      abel
    rw [hsub_eq] at h1
    have h2 := lpNorm_le_rpow_card_mul_norm hp_pos
      (F θ (x i) - F θBar (x i) - fderiv ℝ (fun θ' ↦ F θ' (x i)) θBar (θ - θBar))
    have h3 := hθ i (Finset.mem_univ i)
    have hK_ge : (N : ℝ) ^ (1 / p) ≤ K := by dsimp [K]; linarith
    rw [linearizedSampleLoss_apply]
    calc |lpNorm p (F θ (x i)) -
            lpNorm p (F θBar (x i) + fderiv ℝ (fun θ' ↦ F θ' (x i)) θBar (θ - θBar))|
        ≤ (N : ℝ) ^ (1 / p) *
            ‖F θ (x i) - F θBar (x i) - fderiv ℝ (fun θ' ↦ F θ' (x i)) θBar (θ - θBar)‖ :=
          h1.trans h2
      _ ≤ K * ((c / K) * ‖θ - θBar‖) := by
          gcongr
      _ = c * ‖θ - θBar‖ := by field_simp [hK_pos.ne']
  have hdiff_eq : robustRegFiniteObj p F x g θ - modelFiniteObj p F x g θBar θ =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (lpNorm p (F θ (x i)) - linearizedSampleLoss p F θBar (x i) θ) := by
    simp only [robustRegFiniteObj_apply, modelFiniteObj_apply, Finset.sum_sub_distrib]
    ring
  rw [Real.norm_eq_abs, hdiff_eq, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
  calc (1 / (n : ℝ)) * |∑ i : Fin n,
          (lpNorm p (F θ (x i)) - linearizedSampleLoss p F θBar (x i) θ)|
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
          |lpNorm p (F θ (x i)) - linearizedSampleLoss p F θBar (x i) θ| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (c * ‖θ - θBar‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ = c * ‖θ - θBar‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

private lemma frechetSubdiff_congr_of_isLittleO {d : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (C : Set (EuclideanSpace ℝ (Fin d))) {θBar : EuclideanSpace ℝ (Fin d)}
    (hself : f₁ θBar = f₂ θBar)
    (ho : (fun θ ↦ f₁ θ - f₂ θ) =o[𝓝 θBar] (fun θ ↦ θ - θBar)) :
    VariationalAnalysis.frechetSubdiff
        (fun θ ↦ (f₁ θ : EReal) + VariationalAnalysis.charIndicator C θ) θBar =
      VariationalAnalysis.frechetSubdiff
        (fun θ ↦ (f₂ θ : EReal) + VariationalAnalysis.charIndicator C θ) θBar := by
  have hsub : ∀ {a b : EuclideanSpace ℝ (Fin d) → ℝ}, a θBar = b θBar →
      (fun θ ↦ a θ - b θ) =o[𝓝 θBar] (fun θ ↦ θ - θBar) →
      VariationalAnalysis.frechetSubdiff
          (fun θ ↦ (a θ : EReal) + VariationalAnalysis.charIndicator C θ) θBar ⊆
        VariationalAnalysis.frechetSubdiff
          (fun θ ↦ (b θ : EReal) + VariationalAnalysis.charIndicator C θ) θBar := by
    intro a b hab ho_ab ξ hξ
    by_cases hmem : θBar ∈ C
    · rw [VariationalAnalysis.mem_frechetSubdiff_iff] at hξ ⊢
      simp only [VariationalAnalysis.charIndicator_of_mem hmem, add_zero, ne_eq,
        EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe,
        true_and] at hξ ⊢
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      filter_upwards [hξ (ε / 2) hε2, isLittleO_iff.mp ho_ab hε2] with θ hθ₁ hθ₂
      by_cases hθC : θ ∈ C
      · simp only [VariationalAnalysis.charIndicator_of_mem hθC, add_zero,
          EReal.coe_le_coe_iff] at hθ₁ ⊢
        rw [Real.norm_eq_abs] at hθ₂
        have habs := (abs_le.mp hθ₂).2
        linarith
      · simp [VariationalAnalysis.charIndicator_of_notMem hθC]
    · exfalso
      exact hξ.2.1 (by simp [VariationalAnalysis.charIndicator_of_notMem hmem])
  refine Set.Subset.antisymm (hsub hself ho) (hsub hself.symm ?_)
  simpa [neg_sub] using ho.neg_left

/-- Equality of Fréchet subdifferentials of the robust regression objective and its linearized
MBO model at $\bar{\theta}$ whenever every sample residual is differentiable at $\bar{\theta}$. -/
theorem frechetSubdiff_robustRegObj_eq_modelObj {p : ℝ} (hp : 1 ≤ p)
    {d m N n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    {θBar : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun θ ↦ F θ (x i)) θBar) :
    VariationalAnalysis.frechetSubdiff (robustRegObj p F x g C) θBar =
      VariationalAnalysis.frechetSubdiff (modelObj p F x g C θBar) θBar := by
  rw [robustRegObj_def, modelObj_def]
  exact frechetSubdiff_congr_of_isLittleO C (modelFiniteObj_self p F x g θBar).symm
    (robustRegFiniteObj_sub_modelFiniteObj_isLittleO hp hn g hdiff)

private lemma convex_epigraph_modelObj {p : ℝ} (hp : 1 ≤ p) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hg : ConvexOn ℝ C g) (θBar : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin d) × ℝ |
      modelObj p F x g C θBar q.1 ≤ (q.2 : EReal)} := by
  have hmod := convexOn_modelFiniteObj hp F x hg θBar
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change modelObj p F x g C θBar q₁.1 ≤ (q₁.2 : EReal) at hq₁
  change modelObj p F x g C θBar q₂.1 ≤ (q₂.2 : EReal) at hq₂
  have hmem₁ : q₁.1 ∈ C := by
    by_contra hnot
    rw [modelObj_apply, VariationalAnalysis.charIndicator_of_notMem hnot,
      EReal.coe_add_top, top_le_iff] at hq₁
    exact EReal.coe_ne_top _ hq₁
  have hmem₂ : q₂.1 ∈ C := by
    by_contra hnot
    rw [modelObj_apply, VariationalAnalysis.charIndicator_of_notMem hnot,
      EReal.coe_add_top, top_le_iff] at hq₂
    exact EReal.coe_ne_top _ hq₂
  have hle₁ : modelFiniteObj p F x g θBar q₁.1 ≤ q₁.2 := by
    rw [modelObj_apply, VariationalAnalysis.charIndicator_of_mem hmem₁, add_zero,
      EReal.coe_le_coe_iff] at hq₁
    exact hq₁
  have hle₂ : modelFiniteObj p F x g θBar q₂.1 ≤ q₂.2 := by
    rw [modelObj_apply, VariationalAnalysis.charIndicator_of_mem hmem₂, add_zero,
      EReal.coe_le_coe_iff] at hq₂
    exact hq₂
  have hmem_comb : a • q₁.1 + b • q₂.1 ∈ C := hg.1 hmem₁ hmem₂ ha hb hab
  change modelObj p F x g C θBar (a • q₁.1 + b • q₂.1) ≤ ((a * q₁.2 + b * q₂.2 : ℝ) : EReal)
  simp only [modelObj_apply, VariationalAnalysis.charIndicator_of_mem hmem_comb, add_zero,
    EReal.coe_le_coe_iff]
  have hconv := hmod.2 hmem₁ hmem₂ ha hb hab
  simp only [smul_eq_mul] at hconv
  exact hconv.trans (add_le_add
    (mul_le_mul_of_nonneg_left hle₁ ha) (mul_le_mul_of_nonneg_left hle₂ hb))

private lemma mem_frechetSubdiff_modelObj_iff {p : ℝ} (hp : 1 ≤ p) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hg : ConvexOn ℝ C g) {θBar u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ C)
    (ξ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ξ ∈ VariationalAnalysis.frechetSubdiff (modelObj p F x g C θBar) u ↔
      ∀ θ ∈ C, modelFiniteObj p F x g θBar u + ξ (θ - u) ≤
        modelFiniteObj p F x g θBar θ := by
  rw [VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph
      (convex_epigraph_modelObj hp F x hg θBar),
    TauCeti.mem_subdifferential_iff]
  simp only [modelObj_apply, VariationalAnalysis.charIndicator_of_mem hu, add_zero, ne_eq,
    EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, VariationalAnalysis.evalPairing_apply,
    true_and]
  refine ⟨fun h θ hθ ↦ ?_, fun h θ ↦ ?_⟩
  · have hθ' := h θ
    rw [VariationalAnalysis.charIndicator_of_mem hθ, add_zero, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hθ'
    exact hθ'
  · by_cases hθ : θ ∈ C
    · rw [VariationalAnalysis.charIndicator_of_mem hθ, add_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact h θ hθ
    · rw [VariationalAnalysis.charIndicator_of_notMem hθ, EReal.coe_add_top]
      exact le_top

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

theorem continuous_uncurry_modelFiniteObj {p : ℝ} (hp : 1 ≤ p) {d m N n : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ConvexOn ℝ Set.univ g)
    (hF : ∀ i : Fin n, ContDiff ℝ 1 (fun θ ↦ F θ (x i))) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      modelFiniteObj p F x g q.1 q.2) := by
  have hg_cont : Continuous g := continuous_of_convexOn_univ hg
  have hlp_cont : Continuous (lpNorm p : EuclideanSpace ℝ (Fin N) → ℝ) :=
    continuous_of_convexOn_univ (convexOn_lpNorm hp N)
  have hloss : ∀ i : Fin n,
      Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        linearizedSampleLoss p F q.1 (x i) q.2) := fun i ↦ by
    have hFi : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F q.1 (x i)) := (hF i).continuous.comp continuous_fst
    have hDi : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun θ' ↦ F θ' (x i)) q.1) :=
      ((hF i).continuous_fderiv one_ne_zero).comp continuous_fst
    have happ : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun θ' ↦ F θ' (x i)) q.1 (q.2 - q.1)) :=
      isBoundedBilinearMap_apply.continuous.comp (hDi.prodMk (continuous_snd.sub continuous_fst))
    simp_rw [linearizedSampleLoss_apply]
    exact hlp_cont.comp (hFi.add happ)
  have hsum : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin n, linearizedSampleLoss p F q.1 (x i) q.2) :=
    continuous_finset_sum_real Finset.univ fun i _ ↦ hloss i
  simp_rw [modelFiniteObj_apply]
  exact (continuous_const.mul hsum).add (hg_cont.comp continuous_snd)

/-- Fréchet stationarity $0 \in \widehat{\partial} f(\theta^*)$ holds at
$\theta^* \in \mathcal{C}$ if and only if $\theta^*$ minimizes the linearized model
$F_{\theta^*}$ over $\mathcal{C}$. -/
theorem zero_mem_frechetSubdiff_robustRegObj_iff_forall_le {p : ℝ} (hp : 1 ≤ p)
    {d m N n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hg : ConvexOn ℝ C g) {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ C)
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun θ ↦ F θ (x i)) θStar) :
    (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∈
        VariationalAnalysis.frechetSubdiff (robustRegObj p F x g C) θStar ↔
      ∀ θ ∈ C, modelFiniteObj p F x g θStar θStar ≤ modelFiniteObj p F x g θStar θ := by
  rw [frechetSubdiff_robustRegObj_eq_modelObj hp hn g C hdiff,
    mem_frechetSubdiff_modelObj_iff hp F x hg hθStar 0]
  simp

/-- Equivalence between Mordukhovich limiting stationarity `IsStationaryPoint` and optimality of
the linearized model $F_{\theta^*}$ over $\mathcal{C}$ at $\theta^* \in \mathcal{C}$. -/
theorem isStationaryPoint_iff_forall_modelFiniteObj_le {p : ℝ} (hp : 1 ≤ p)
    {d m N n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) (hg : ConvexOn ℝ Set.univ g)
    (hF : ∀ i : Fin n, ContDiff ℝ 1 (fun θ ↦ F θ (x i)))
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ C) :
    IsStationaryPoint p F x g C θStar ↔
      ∀ θ ∈ C, modelFiniteObj p F x g θStar θStar ≤ modelFiniteObj p F x g θStar θ := by
  have hgC : ConvexOn ℝ C g := hg.subset (Set.subset_univ C) hC
  have hdiff_star : ∀ i : Fin n, DifferentiableAt ℝ (fun θ ↦ F θ (x i)) θStar :=
    fun i ↦ (hF i).differentiable one_ne_zero θStar
  refine ⟨fun hstat θ hθ ↦ ?_, fun hmin ↦ ?_⟩
  · rw [isStationaryPoint_def, VariationalAnalysis.mem_limitingSubdiff_iff] at hstat
    rcases hstat with ⟨_, _, u, η, hmem, hu, _, hη⟩
    have huC : ∀ k, u k ∈ C := fun k ↦ by
      by_contra hnot
      exact (hmem k).2.1 (robustRegObj_of_notMem p F x g hnot)
    have hineq : ∀ k, modelFiniteObj p F x g (u k) (u k) + η k (θ - u k) ≤
        modelFiniteObj p F x g (u k) θ := fun k ↦ by
      have hdiff_u : ∀ i : Fin n, DifferentiableAt ℝ (fun z ↦ F z (x i)) (u k) :=
        fun i ↦ (hF i).differentiable one_ne_zero (u k)
      have hmem' : η k ∈ VariationalAnalysis.frechetSubdiff (modelObj p F x g C (u k)) (u k) := by
        rw [← frechetSubdiff_robustRegObj_eq_modelObj hp hn g C hdiff_u]
        exact hmem k
      exact (mem_frechetSubdiff_modelObj_iff hp F x hgC (huC k) (η k)).mp hmem' θ hθ
    have hcont := continuous_uncurry_modelFiniteObj hp hg hF
    have hlim_diag : Tendsto (fun k ↦ modelFiniteObj p F x g (u k) (u k)) atTop
        (𝓝 (modelFiniteObj p F x g θStar θStar)) :=
      (hcont.tendsto (θStar, θStar)).comp (hu.prodMk_nhds hu)
    have hlim_rhs : Tendsto (fun k ↦ modelFiniteObj p F x g (u k) θ) atTop
        (𝓝 (modelFiniteObj p F x g θStar θ)) :=
      (hcont.tendsto (θStar, θ)).comp (hu.prodMk_nhds tendsto_const_nhds)
    have hlim_pair : Tendsto (fun k ↦ η k (θ - u k)) atTop
        (𝓝 ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (θ - θStar))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (0, θ - θStar)).comp
        (hη.prodMk_nhds (tendsto_const_nhds.sub hu))
    rw [zero_apply] at hlim_pair
    have hlim_lhs : Tendsto (fun k ↦ modelFiniteObj p F x g (u k) (u k) + η k (θ - u k)) atTop
        (𝓝 (modelFiniteObj p F x g θStar θStar + 0)) :=
      hlim_diag.add hlim_pair
    rw [add_zero] at hlim_lhs
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hineq)
  · rw [isStationaryPoint_def]
    exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _
      ((zero_mem_frechetSubdiff_robustRegObj_iff_forall_le hp hn hgC hθStar hdiff_star).mpr hmin)

/-- Equivalence between limiting stationarity `IsStationaryPoint` and Fréchet stationarity
$0 \in \widehat{\partial} f(\theta^*)$ at $\theta^* \in \mathcal{C}$. -/
theorem isStationaryPoint_iff_zero_mem_frechetSubdiff {p : ℝ} (hp : 1 ≤ p)
    {d m N n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) (hg : ConvexOn ℝ Set.univ g)
    (hF : ∀ i : Fin n, ContDiff ℝ 1 (fun θ ↦ F θ (x i)))
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ C) :
    IsStationaryPoint p F x g C θStar ↔
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∈
        VariationalAnalysis.frechetSubdiff (robustRegObj p F x g C) θStar := by
  rw [isStationaryPoint_iff_forall_modelFiniteObj_le hp hn hC hg hF hθStar,
    zero_mem_frechetSubdiff_robustRegObj_iff_forall_le hp hn
      (hg.subset (Set.subset_univ C) hC) hθStar
      (fun i ↦ (hF i).differentiable one_ne_zero θStar)]

/-- Equivalence between `IsStationaryPoint` at $\theta^* \in \mathcal{C}$ and global optimality
`IsMinOn (modelObj p F x g C θStar) Set.univ θStar`. -/
theorem isStationaryPoint_iff_isMinOn_modelObj {p : ℝ} (hp : 1 ≤ p)
    {d m N n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) (hg : ConvexOn ℝ Set.univ g)
    (hF : ∀ i : Fin n, ContDiff ℝ 1 (fun θ ↦ F θ (x i)))
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ C) :
    IsStationaryPoint p F x g C θStar ↔
      IsMinOn (modelObj p F x g C θStar) Set.univ θStar := by
  rw [isStationaryPoint_iff_forall_modelFiniteObj_le hp hn hC hg hF hθStar, isMinOn_iff]
  refine ⟨fun h θ _ ↦ ?_, fun h θ hθ ↦ ?_⟩
  · by_cases hθ : θ ∈ C
    · rw [modelObj_apply, modelObj_apply, VariationalAnalysis.charIndicator_of_mem hθStar,
        VariationalAnalysis.charIndicator_of_mem hθ, add_zero, add_zero, EReal.coe_le_coe_iff]
      exact h θ hθ
    · rw [modelObj_apply (θ := θ), VariationalAnalysis.charIndicator_of_notMem hθ,
        EReal.coe_add_top]
      exact le_top
  · have h' := h θ trivial
    rw [modelObj_apply, modelObj_apply, VariationalAnalysis.charIndicator_of_mem hθStar,
      VariationalAnalysis.charIndicator_of_mem hθ, add_zero, add_zero,
      EReal.coe_le_coe_iff] at h'
    exact h'

theorem exists_proxModelFiniteObj_lt_of_not_isStationaryPoint {p h : ℝ}
    (hp : 1 ≤ p) (hh : 0 ≤ h) {d m N n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) (hg : ConvexOn ℝ Set.univ g)
    (hF : ∀ i : Fin n, ContDiff ℝ 1 (fun θ ↦ F θ (x i)))
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ C)
    (hnot : ¬ IsStationaryPoint p F x g C θStar) :
    ∃ θHat ∈ C,
      proxModelFiniteObj p h F x g θStar θHat < modelFiniteObj p F x g θStar θStar := by
  rw [isStationaryPoint_iff_forall_modelFiniteObj_le hp hn hC hg hF hθStar] at hnot
  push Not at hnot
  obtain ⟨θ₁, hθ₁, hlt⟩ := hnot
  let d₀ : ℝ := modelFiniteObj p F x g θStar θStar - modelFiniteObj p F x g θStar θ₁
  have hd₀ : 0 < d₀ := sub_pos.mpr hlt
  let D : ℝ := h * ‖θ₁ - θStar‖ ^ 2 + 1
  have hD : 0 < D := by positivity
  let t : ℝ := min 1 (d₀ / D)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hd₀ hD)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_leD : t ≤ d₀ / D := min_le_right _ _
  let θHat : EuclideanSpace ℝ (Fin d) := (1 - t) • θStar + t • θ₁
  have hθHat_mem : θHat ∈ C :=
    hC hθStar hθ₁ (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
  have hθHat_sub : θHat - θStar = t • (θ₁ - θStar) := by
    dsimp [θHat]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hmod_conv := convexOn_modelFiniteObj hp F x (hg.subset (Set.subset_univ C) hC) θStar
  have hmod_le : modelFiniteObj p F x g θStar θHat ≤
      modelFiniteObj p F x g θStar θStar - t * d₀ := by
    have h1 := hmod_conv.2 hθStar hθ₁ (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at h1
    dsimp [θHat, d₀] at h1 ⊢
    linarith
  have hquad_le : (h / 2) * ‖θHat - θStar‖ ^ 2 ≤ t * (d₀ / 2) := by
    rw [hθHat_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have htD : t * (h * ‖θ₁ - θStar‖ ^ 2) ≤ d₀ := by
      calc t * (h * ‖θ₁ - θStar‖ ^ 2)
          ≤ t * D := by dsimp [D]; gcongr; linarith
        _ ≤ (d₀ / D) * D := mul_le_mul_of_nonneg_right ht_leD hD.le
        _ = d₀ := div_mul_cancel₀ d₀ hD.ne'
    nlinarith
  refine ⟨θHat, hθHat_mem, ?_⟩
  simp only [proxModelFiniteObj_apply]
  nlinarith

/-! ### Armijo Backtracking Line Search and Single-Step Update -/

theorem modelFiniteObj_mboStep_sub_self_le {p h : ℝ} (hp : 1 ≤ p) (hh : 0 ≤ h)
    {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hg : ConvexOn ℝ C g) {θk θTilde : EuclideanSpace ℝ (Fin d)}
    (hθk : θk ∈ C) (hθTilde : θTilde ∈ C) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    mboStep η θk θTilde ∈ C ∧
      modelFiniteObj p F x g θk (mboStep η θk θTilde) - modelFiniteObj p F x g θk θk ≤
        η * modelImprove p h F x g θk θTilde := by
  have hmem : mboStep η θk θTilde ∈ C := by
    rw [mboStep_def]
    exact hg.1 hθk hθTilde (sub_nonneg.mpr hη.2) hη.1 (sub_add_cancel 1 η)
  refine ⟨hmem, ?_⟩
  have hconv := (convexOn_modelFiniteObj hp F x hg θk).2 hθk hθTilde
    (sub_nonneg.mpr hη.2) hη.1 (sub_add_cancel 1 η)
  rw [← mboStep_def] at hconv
  simp only [smul_eq_mul] at hconv
  have hquad : 0 ≤ η * ((h / 2) * ‖θTilde - θk‖ ^ 2) :=
    mul_nonneg hη.1 (by positivity)
  rw [modelImprove_def, proxModelFiniteObj_apply]
  linarith

/-- Finite termination of the Armijo backtracking line search: whenever the model improvement
$\Delta_k < 0$, there exists an exponent $m \in \mathbb{N}$ such that
$\eta = \delta^m \tilde{\eta}$ satisfies `SatisfiesArmijo`. -/
theorem exists_armijo_exponent {p h δ γ ηTilde : ℝ} (hp : 1 ≤ p) (hh : 0 ≤ h)
    {d m N n : ℕ} (hn : 0 < n)
    (hδ : δ ∈ Set.Ioo 0 1) (hγ : γ ∈ Set.Ioo 0 1) (hηTilde : 0 < ηTilde)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) (hg : ConvexOn ℝ C g)
    {θk θTilde : EuclideanSpace ℝ (Fin d)} (hθk : θk ∈ C) (hθTilde : θTilde ∈ C)
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun θ ↦ F θ (x i)) θk)
    (himp : modelImprove p h F x g θk θTilde < 0) :
    ∃ mExp : ℕ, SatisfiesArmijo p h γ F x g C θk θTilde (δ ^ mExp * ηTilde) := by
  let Δ : ℝ := modelImprove p h F x g θk θTilde
  have hne : θTilde ≠ θk := by
    intro heq
    subst heq
    have hz : modelImprove p h F x g θTilde θTilde = 0 := by
      simp [modelImprove_def]
    linarith
  have hnorm_pos : 0 < ‖θTilde - θk‖ := norm_sub_pos_iff.mpr hne
  let ε : ℝ := (1 - γ) * (-Δ) / ‖θTilde - θk‖
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact div_pos (mul_pos (sub_pos.mpr hγ.2) (neg_pos.mpr himp)) hnorm_pos
  have ho := robustRegFiniteObj_sub_modelFiniteObj_isLittleO hp hn g hdiff
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (isLittleO_iff.mp ho hε_pos)
  let B : ℝ := min 1 (r / ‖θTilde - θk‖)
  have hB_pos : 0 < B := lt_min zero_lt_one (div_pos hr_pos hnorm_pos)
  have htend : Tendsto (fun mExp : ℕ ↦ δ ^ mExp * ηTilde) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ.1.le hδ.2).mul_const ηTilde
  obtain ⟨mExp, hmExp⟩ := Metric.tendsto_atTop.mp htend B hB_pos
  refine ⟨mExp, ?_⟩
  let η : ℝ := δ ^ mExp * ηTilde
  have hη_pos : 0 < η := mul_pos (pow_pos hδ.1 mExp) hηTilde
  have hη_ltB : η < B := by
    have hm0 := hmExp mExp (le_refl mExp)
    rwa [Real.dist_eq, sub_zero, abs_of_pos hη_pos] at hm0
  have hη_le1 : η ≤ 1 := hη_ltB.le.trans (min_le_left _ _)
  have hη_ltr : η * ‖θTilde - θk‖ < r :=
    (lt_div_iff₀ hnorm_pos).mp (hη_ltB.trans_le (min_le_right _ _))
  obtain ⟨hstep_mem, hmod_dec⟩ :=
    modelFiniteObj_mboStep_sub_self_le hp hh F x (hg.subset (le_refl C) hC)
      hθk hθTilde ⟨hη_pos.le, hη_le1⟩
  have hsub_step : mboStep η θk θTilde - θk = η • (θTilde - θk) := by
    rw [mboStep_eq_add_smul_sub, add_sub_cancel_left]
  have hnorm_step : ‖mboStep η θk θTilde - θk‖ = η * ‖θTilde - θk‖ := by
    rw [hsub_step, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
  have hdist_step : dist (mboStep η θk θTilde) θk < r := by
    rwa [dist_eq_norm, hnorm_step]
  have herr := hr hdist_step
  rw [Real.norm_eq_abs, hnorm_step] at herr
  have herr_up : robustRegFiniteObj p F x g (mboStep η θk θTilde) -
      modelFiniteObj p F x g θk (mboStep η θk θTilde) ≤ (1 - γ) * (-Δ) * η := by
    have h1 := (abs_le.mp herr).2
    have h2 : ε * (η * ‖θTilde - θk‖) = (1 - γ) * (-Δ) * η := by
      dsimp [ε]
      field_simp [hnorm_pos.ne']
    linarith
  rw [satisfiesArmijo_def]
  refine ⟨hstep_mem, ?_⟩
  rw [modelFiniteObj_self] at hmod_dec
  dsimp [Δ] at herr_up
  nlinarith

/-- Step size $\eta^k = \delta^{m_k} \tilde{\eta}$ returned by the Armijo backtracking line search
(using the smallest $m_k \in \mathbb{N}$ satisfying `SatisfiesArmijo` when $\Delta_k < 0$ and a
valid exponent exists, and $0$ otherwise). -/
noncomputable def lsaStepSize (p h δ γ ηTilde : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θk θTilde : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hcond : modelImprove p h F x g θk θTilde < 0 ∧
      ∃ mExp : ℕ, SatisfiesArmijo p h γ F x g C θk θTilde (δ ^ mExp * ηTilde) then
    δ ^ Nat.find hcond.2 * ηTilde
  else
    0

/-- When either $\Delta_k \ge 0$ or no Armijo exponent exists, `lsaStepSize` equals $0$. -/
theorem lsaStepSize_eq_zero_of_not {p h δ γ ηTilde : ℝ} {d m N n : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θTilde : EuclideanSpace ℝ (Fin d)}
    (hnot : ¬ (modelImprove p h F x g θk θTilde < 0 ∧
      ∃ mExp : ℕ, SatisfiesArmijo p h γ F x g C θk θTilde (δ ^ mExp * ηTilde))) :
    lsaStepSize p h δ γ ηTilde F x g C θk θTilde = 0 := by
  classical
  change (if hc : modelImprove p h F x g θk θTilde < 0 ∧
      ∃ mExp : ℕ, SatisfiesArmijo p h γ F x g C θk θTilde (δ ^ mExp * ηTilde) then
      δ ^ Nat.find hc.2 * ηTilde else 0) = 0
  simp [hnot]

/-- Exact characterization of the minimal backtracking exponent selected by `lsaStepSize` when
$\Delta_k < 0$ and an Armijo exponent exists. -/
theorem exists_nat_lsaStepSize_eq {p h δ γ ηTilde : ℝ} {d m N n : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θTilde : EuclideanSpace ℝ (Fin d)}
    (himp : modelImprove p h F x g θk θTilde < 0)
    (hex : ∃ mExp : ℕ, SatisfiesArmijo p h γ F x g C θk θTilde (δ ^ mExp * ηTilde)) :
    ∃ m₀ : ℕ,
      lsaStepSize p h δ γ ηTilde F x g C θk θTilde = δ ^ m₀ * ηTilde ∧
      SatisfiesArmijo p h γ F x g C θk θTilde (δ ^ m₀ * ηTilde) ∧
      ∀ k < m₀, ¬ SatisfiesArmijo p h γ F x g C θk θTilde (δ ^ k * ηTilde) := by
  classical
  have hcond : modelImprove p h F x g θk θTilde < 0 ∧
      ∃ mExp : ℕ, SatisfiesArmijo p h γ F x g C θk θTilde (δ ^ mExp * ηTilde) := ⟨himp, hex⟩
  refine ⟨Nat.find hcond.2, ?_, Nat.find_spec hcond.2, fun k hk ↦ Nat.find_min hcond.2 hk⟩
  change (if hc : modelImprove p h F x g θk θTilde < 0 ∧
      ∃ mExp : ℕ, SatisfiesArmijo p h γ F x g C θk θTilde (δ ^ mExp * ηTilde) then
      δ ^ Nat.find hc.2 * ηTilde else 0) = δ ^ Nat.find hcond.2 * ηTilde
  simp [himp, hex]

/-- Single-step MBO iterate $\theta^{k+1} = (1 - \eta^k)\theta^k + \eta^k \tilde{\theta}^k$ with
Armijo step size $\eta^k = \mathrm{lsaStepSize}(\theta^k, \tilde{\theta}^k)$. -/
noncomputable def mboUpdate (p h δ γ ηTilde : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θk θTilde : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  mboStep (lsaStepSize p h δ γ ηTilde F x g C θk θTilde) θk θTilde

theorem mboUpdate_def (p h δ γ ηTilde : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    mboUpdate p h δ γ ηTilde F x g C = fun θk θTilde ↦
      mboStep (lsaStepSize p h δ γ ηTilde F x g C θk θTilde) θk θTilde := by
  rfl

@[simp]
theorem mboUpdate_apply (p h δ γ ηTilde : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θk θTilde : EuclideanSpace ℝ (Fin d)) :
    mboUpdate p h δ γ ηTilde F x g C θk θTilde =
      mboStep (lsaStepSize p h δ γ ηTilde F x g C θk θTilde) θk θTilde := by
  rfl

/-- Nonnegativity of `lsaStepSize` when $\delta \ge 0$ and $\tilde{\eta} \ge 0$. -/
theorem lsaStepSize_nonneg (p h : ℝ) {δ : ℝ} (γ : ℝ) {ηTilde : ℝ}
    (hδ : 0 ≤ δ) (hηTilde : 0 ≤ ηTilde) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θk θTilde : EuclideanSpace ℝ (Fin d)) :
    0 ≤ lsaStepSize p h δ γ ηTilde F x g C θk θTilde := by
  by_cases hcond : modelImprove p h F x g θk θTilde < 0 ∧
      ∃ mExp : ℕ, SatisfiesArmijo p h γ F x g C θk θTilde (δ ^ mExp * ηTilde)
  · obtain ⟨m₀, heq, _, _⟩ := exists_nat_lsaStepSize_eq hcond.1 hcond.2
    rw [heq]
    positivity
  · rw [lsaStepSize_eq_zero_of_not hcond]

/-- Strict positivity and Armijo satisfaction of `lsaStepSize` whenever $\Delta_k < 0$ and an
Armijo exponent exists. -/
theorem satisfiesArmijo_lsaStepSize {p h δ γ ηTilde : ℝ} (hδ : 0 < δ) (hηTilde : 0 < ηTilde)
    {d m N n : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θTilde : EuclideanSpace ℝ (Fin d)}
    (himp : modelImprove p h F x g θk θTilde < 0)
    (hex : ∃ mExp : ℕ, SatisfiesArmijo p h γ F x g C θk θTilde (δ ^ mExp * ηTilde)) :
    0 < lsaStepSize p h δ γ ηTilde F x g C θk θTilde ∧
      SatisfiesArmijo p h γ F x g C θk θTilde
        (lsaStepSize p h δ γ ηTilde F x g C θk θTilde) := by
  obtain ⟨m₀, heq, hsat, _⟩ := exists_nat_lsaStepSize_eq himp hex
  rw [heq]
  exact ⟨mul_pos (pow_pos hδ m₀) hηTilde, hsat⟩

/-- Minimality of the Armijo backtracking step: whenever $\Delta_k < 0$, an Armijo exponent
exists, and the selected step size satisfies $\eta^k < \tilde{\eta}$, the preceding trial step
size $\eta^k / \delta$ fails `SatisfiesArmijo`. -/
theorem not_satisfiesArmijo_lsaStepSize_div {p h δ γ ηTilde : ℝ}
    (hδ : 0 < δ) (hηTilde : 0 < ηTilde) {d m N n : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θTilde : EuclideanSpace ℝ (Fin d)}
    (himp : modelImprove p h F x g θk θTilde < 0)
    (hex : ∃ mExp : ℕ, SatisfiesArmijo p h γ F x g C θk θTilde (δ ^ mExp * ηTilde))
    (hlt : lsaStepSize p h δ γ ηTilde F x g C θk θTilde < ηTilde) :
    ¬ SatisfiesArmijo p h γ F x g C θk θTilde
        (lsaStepSize p h δ γ ηTilde F x g C θk θTilde / δ) := by
  obtain ⟨m₀, heq, _, hmin⟩ := exists_nat_lsaStepSize_eq himp hex
  rw [heq] at hlt ⊢
  have hm₀_ne : m₀ ≠ 0 := by
    intro hm0
    have : δ ^ m₀ * ηTilde = ηTilde := by simp [hm0]
    linarith
  have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero hm₀_ne
  have hdiv_eq : (δ ^ m₀ * ηTilde) / δ = δ ^ (m₀ - 1) * ηTilde := by
    conv_lhs => rw [← Nat.sub_add_cancel hm₀_pos, pow_succ]
    field_simp [hδ.ne']
  rw [hdiv_eq]
  exact hmin (m₀ - 1) (Nat.sub_one_lt hm₀_ne)

/-- Feasibility and sufficient decrease of `mboUpdate` for any feasible trial point
$\tilde{\theta}^k \in \mathcal{C}$. -/
theorem mboUpdate_mem_and_decrease {p h δ γ ηTilde : ℝ} (hp : 1 ≤ p) (hh : 0 ≤ h)
    {d m N n : ℕ} (hn : 0 < n)
    (hδ : δ ∈ Set.Ioo 0 1) (hγ : γ ∈ Set.Ioo 0 1) (hηTilde : 0 < ηTilde)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) (hg : ConvexOn ℝ C g)
    {θk θTilde : EuclideanSpace ℝ (Fin d)} (hθk : θk ∈ C) (hθTilde : θTilde ∈ C)
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun θ ↦ F θ (x i)) θk) :
    mboUpdate p h δ γ ηTilde F x g C θk θTilde ∈ C ∧
      robustRegFiniteObj p F x g (mboUpdate p h δ γ ηTilde F x g C θk θTilde) -
        robustRegFiniteObj p F x g θk ≤
          γ * lsaStepSize p h δ γ ηTilde F x g C θk θTilde *
            min (modelImprove p h F x g θk θTilde) 0 := by
  by_cases himp : modelImprove p h F x g θk θTilde < 0
  · have hex := exists_armijo_exponent hp hh hn hδ hγ hηTilde hC hg hθk hθTilde hdiff himp
    obtain ⟨_, hsat⟩ := satisfiesArmijo_lsaStepSize hδ.1 hηTilde himp hex
    rw [satisfiesArmijo_def] at hsat
    rw [mboUpdate_apply, min_eq_left himp.le]
    exact hsat
  · have hstep0 : lsaStepSize p h δ γ ηTilde F x g C θk θTilde = 0 :=
      lsaStepSize_eq_zero_of_not fun hc ↦ himp hc.1
    rw [mboUpdate_apply, hstep0, mboStep_zero]
    exact ⟨hθk, by simp⟩

/-- Monotone decrease of the finite-valued robust regression objective across `mboUpdate`. -/
theorem robustRegFiniteObj_mboUpdate_le {p h δ γ ηTilde : ℝ} (hp : 1 ≤ p) (hh : 0 ≤ h)
    {d m N n : ℕ} (hn : 0 < n)
    (hδ : δ ∈ Set.Ioo 0 1) (hγ : γ ∈ Set.Ioo 0 1) (hηTilde : 0 < ηTilde)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) (hg : ConvexOn ℝ C g)
    {θk θTilde : EuclideanSpace ℝ (Fin d)} (hθk : θk ∈ C) (hθTilde : θTilde ∈ C)
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun θ ↦ F θ (x i)) θk) :
    robustRegFiniteObj p F x g (mboUpdate p h δ γ ηTilde F x g C θk θTilde) ≤
      robustRegFiniteObj p F x g θk := by
  have hdec := (mboUpdate_mem_and_decrease hp hh hn hδ hγ hηTilde hC hg hθk hθTilde hdiff).2
  have hη_nn := lsaStepSize_nonneg p h γ hδ.1.le hηTilde.le F x g C θk θTilde
  have hrhs_np : γ * lsaStepSize p h δ γ ηTilde F x g C θk θTilde *
      min (modelImprove p h F x g θk θTilde) 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ.1.le hη_nn) (min_le_right _ _)
  linarith

end Papers.arxiv_2106_10759
