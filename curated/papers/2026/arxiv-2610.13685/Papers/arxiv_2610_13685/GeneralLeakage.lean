module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirreza Zamani, Mohammad Amin Zarrabian,
   Parastoo Sadeghi, Mikael Skoglund, "On Privacy Mechanism Design Under a Bounded $α$-Lift
   Leakage Constraint with $χ^2$-Utility", arXiv:2610.13685 (v1),
   https://arxiv.org/abs/2610.13685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2610_13685.Mechanisms

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Cardinality Reduction, General Leakage Matrices, and Null-Space Decomposition

This module formalizes Proposition 1 (`\label{car1}`, Section II) and Section III.D
("General leakage matrices", Theorem 2 `\label{baghal5}` and Proposition 4
`\label{prop:null-space}`) of `arXiv:2610.13685v1`:
* Geometry of the exact feasible-posterior set
  $\mathcal{Q}_\epsilon^{\mathrm{ex}} = \{q \in \Delta_Y : \Phi_\alpha(q) \le e^{\alpha\epsilon}\}$:
  prior membership, nonemptiness, continuity and convexity of $\Phi_\alpha$, closedness,
  compactness, and convexity of $\mathcal{Q}_\epsilon^{\mathrm{ex}}$.
* Compact-graph Carathéodory reduction over arbitrary measurable posterior laws
  (`exists_posteriorMixture_of_isAlphaLiftFeasibleLaw`), linear-dependence support reduction
  (`exists_posteriorMixture_card_le`), and Proposition 1: sufficiency of output
  alphabets $|\mathcal{U}| \le |\mathcal{Y}|$ for finite mixtures, channels, and Borel posterior
  laws, and attainment of the maximum in Problem `\eqref{problem}`.
* Theorem 2: exact equivalence of Problem `\eqref{problem}` with the finite-
  dimensional convex-compact program `\eqref{generalproblem}` for any column-stochastic leakage
  matrix $A$, and existence of an optimal mechanism supported on the extreme points
  $\mathrm{ext}(\mathcal{Q}_\epsilon^{\mathrm{ex}})$ via `IsCompact.convexHull_extremePoints`.
* Proposition 4: Moore–Penrose pseudoinverse decomposition
  $q_u = P_Y + A^\dagger \Delta_u + z_u$ with $\Delta_u = A(q_u - P_Y)$ and
  $z_u \in \mathrm{null}(A)$, exact utility formula `\eqref{null-utility}`, and characterization
  of positive utility at perfect privacy ($\epsilon = 0$) by $\mathrm{null}(A) \neq \{0\}$.

## Main declarations

* `Papers.arxiv_2610_13685.mem_feasiblePosteriors_prior`,
  `Papers.arxiv_2610_13685.nonempty_feasiblePosteriors`,
  `Papers.arxiv_2610_13685.continuous_phiAlpha`,
  `Papers.arxiv_2610_13685.continuousOn_phiAlpha`,
  `Papers.arxiv_2610_13685.isClosed_feasiblePosteriors`,
  `Papers.arxiv_2610_13685.isCompact_feasiblePosteriors`,
  `Papers.arxiv_2610_13685.convexOn_phiAlpha`,
  `Papers.arxiv_2610_13685.convex_feasiblePosteriors`,
  `Papers.arxiv_2610_13685.convexOn_chiSqVec`
* `Papers.arxiv_2610_13685.exists_posteriorMixture_card_le`,
  `Papers.arxiv_2610_13685.support_reduction_posteriorMixture`,
  `Papers.arxiv_2610_13685.exists_posteriorMixture_of_isAlphaLiftFeasibleLaw`,
  `Papers.arxiv_2610_13685.prop_car1_cardinality_bound`,
  `Papers.arxiv_2610_13685.prop_car1_law_cardinality_bound`,
  `Papers.arxiv_2610_13685.prop_car1_channel_cardinality_bound`,
  `Papers.arxiv_2610_13685.prop_car1_maximum_attained`
* `Papers.arxiv_2610_13685.thm_baghal5_general_problem_equivalence`,
  `Papers.arxiv_2610_13685.thm_baghal5_exists_extreme_point_optimizer`
* `Papers.arxiv_2610_13685.nullSpaceDelta`, `Papers.arxiv_2610_13685.nullSpaceResidual`,
  `Papers.arxiv_2610_13685.prop_null_space_decomposition`,
  `Papers.arxiv_2610_13685.prop_null_space_utility`,
  `Papers.arxiv_2610_13685.nullSpaceBinaryMixture`,
  `Papers.arxiv_2610_13685.prop_null_space_perfect_privacy_achievable`,
  `Papers.arxiv_2610_13685.alphaLift_le_one_iff_eq`,
  `Papers.arxiv_2610_13685.exists_positive_utility_perfect_privacy_iff_null_ne_zero`

## Source correspondence

* Section II, Proposition 1 (`\label{car1}`, lines 218–261) and Section III.D, Theorem 2
  (`\label{baghal5}`, Eq. `\eqref{generalproblem}`, lines 1027–1107) and Proposition 4
  (`\label{prop:null-space}`, Eqs. `\eqref{null-decomposition}`–`\eqref{null-utility}`,
  lines 1109–1149) in `main.tex` (`arXiv:2610.13685v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13685

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Geometry of the exact feasible-posterior set $\mathcal{Q}_\epsilon^{\mathrm{ex}}$ -/

section FeasiblePosteriorsGeometry

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The prior $P_Y$ belongs to $\mathcal{Q}_\epsilon^{\mathrm{ex}}$ whenever $A P_Y = P_X$ and
$\alpha \epsilon \ge 0$, since $\Phi_\alpha(P_Y) = 1 \le e^{\alpha \epsilon}$. -/
theorem mem_feasiblePosteriors_prior {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {P_Y : Y → ℝ} (hPY : IsProbDist P_Y) {A : Matrix X Y ℝ} (hAPY : A *ᵥ P_Y = P_X)
    {α ε : ℝ} (hαε : 0 ≤ α * ε) : P_Y ∈ feasiblePosteriors P_X A α ε := by
  refine ⟨hPY, ?_⟩; rw [phiAlpha_eq_alphaLiftPow, hAPY, alphaLiftPow_self hPX]
  exact Real.one_le_exp hαε

/-- Nonemptiness of the exact feasible-posterior set $\mathcal{Q}_\epsilon^{\mathrm{ex}}$. -/
theorem nonempty_feasiblePosteriors {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {P_Y : Y → ℝ} (hPY : IsProbDist P_Y) {A : Matrix X Y ℝ} (hAPY : A *ᵥ P_Y = P_X)
    {α ε : ℝ} (hαε : 0 ≤ α * ε) : (feasiblePosteriors P_X A α ε).Nonempty :=
  ⟨P_Y, mem_feasiblePosteriors_prior hPX hPY hAPY hαε⟩

omit [Fintype X] in
private lemma continuous_mulVec_apply (A : Matrix X Y ℝ) (x : X) :
    Continuous (fun q : Y → ℝ ↦ (A *ᵥ q) x) := by
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum Finset.univ fun y _ ↦ continuous_const.mul (continuous_apply y)

/-- Continuity of the potential $\Phi_\alpha(q) = \sum_x P_X(x) ((Aq)(x)/P_X(x))^\alpha$ for
$\alpha \ge 0$. -/
theorem continuous_phiAlpha (P_X : X → ℝ) (A : Matrix X Y ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Continuous (phiAlpha P_X A α) := by
  rw [funext (phiAlpha_def P_X A α)]
  refine continuous_finsetSum Finset.univ fun x _ ↦ continuous_const.mul ?_
  exact ((continuous_mulVec_apply A x).div_const (P_X x)).rpow_const fun _ ↦ Or.inr hα

/-- Continuity of $\Phi_\alpha$ on the probability simplex $\Delta_Y$ for $\alpha \ge 0$. -/
theorem continuousOn_phiAlpha (P_X : X → ℝ) (A : Matrix X Y ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ContinuousOn (phiAlpha P_X A α) {q : Y → ℝ | IsProbDist q} :=
  (continuous_phiAlpha P_X A hα).continuousOn

/-- Closedness of the exact feasible-posterior set $\mathcal{Q}_\epsilon^{\mathrm{ex}}$ for
$\alpha \ge 0$. -/
theorem isClosed_feasiblePosteriors (P_X : X → ℝ) (A : Matrix X Y ℝ) {α : ℝ} (hα : 0 ≤ α)
    (ε : ℝ) : IsClosed (feasiblePosteriors P_X A α ε) :=
  PaperLib.Optimization.SimplexMixture.isClosed_isProbDist.inter
    (isClosed_le (continuous_phiAlpha P_X A hα) continuous_const)

/-- Compactness of the exact feasible-posterior set $\mathcal{Q}_\epsilon^{\mathrm{ex}}$ as a
closed subset of the compact probability simplex $\Delta_Y$. -/
theorem isCompact_feasiblePosteriors (P_X : X → ℝ) (A : Matrix X Y ℝ) {α : ℝ} (hα : 0 ≤ α)
    (ε : ℝ) : IsCompact (feasiblePosteriors P_X A α ε) :=
  PaperLib.Optimization.SimplexMixture.isCompact_isProbDist.of_isClosed_subset
    (isClosed_feasiblePosteriors P_X A hα ε) fun _ hq ↦ hq.1

/-- Convexity of the potential $\Phi_\alpha$ on the probability simplex $\Delta_Y$ for
$\alpha \ge 1$. -/
theorem convexOn_phiAlpha {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {A : Matrix X Y ℝ} (hA : IsColumnStochastic A) {α : ℝ} (hα : 1 ≤ α) :
    ConvexOn ℝ {q : Y → ℝ | IsProbDist q} (phiAlpha P_X A α) := by
  refine ⟨PaperLib.Optimization.SimplexMixture.convex_isProbDist,
    fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  have hAq₁ : IsProbDist (A *ᵥ q₁) := hA.isProbDist_mulVec hq₁
  have hAq₂ : IsProbDist (A *ᵥ q₂) := hA.isProbDist_mulVec hq₂
  simp only [phiAlpha_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hlin : (A *ᵥ (a • q₁ + b • q₂)) x / P_X x =
      a * ((A *ᵥ q₁) x / P_X x) + b * ((A *ᵥ q₂) x / P_X x) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have hrpow := (convexOn_rpow hα).2 (div_nonneg (hAq₁.1 x) (hPX.nonneg x))
    (div_nonneg (hAq₂.1 x) (hPX.nonneg x)) ha hb hab
  simp only [smul_eq_mul] at hrpow; rw [hlin]
  calc P_X x * (a * ((A *ᵥ q₁) x / P_X x) + b * ((A *ᵥ q₂) x / P_X x)) ^ α
      ≤ P_X x * (a * ((A *ᵥ q₁) x / P_X x) ^ α + b * ((A *ᵥ q₂) x / P_X x) ^ α) :=
          mul_le_mul_of_nonneg_left hrpow (hPX.nonneg x)
    _ = a * (P_X x * ((A *ᵥ q₁) x / P_X x) ^ α) + b * (P_X x * ((A *ᵥ q₂) x / P_X x) ^ α) := by
          ring

/-- Convexity of the exact feasible-posterior set $\mathcal{Q}_\epsilon^{\mathrm{ex}}$ for
$\alpha \ge 1$ (Section III.D, lines 1036–1037). -/
theorem convex_feasiblePosteriors {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {A : Matrix X Y ℝ} (hA : IsColumnStochastic A) {α : ℝ} (hα : 1 ≤ α) (ε : ℝ) :
    Convex ℝ (feasiblePosteriors P_X A α ε) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨PaperLib.Optimization.SimplexMixture.convex_isProbDist hq₁.1 hq₂.1 ha hb hab, ?_⟩
  have hconv := (convexOn_phiAlpha hPX hA hα).2 hq₁.1 hq₂.1 ha hb hab
  simp only [smul_eq_mul] at hconv
  calc phiAlpha P_X A α (a • q₁ + b • q₂)
      ≤ a * phiAlpha P_X A α q₁ + b * phiAlpha P_X A α q₂ := hconv
    _ ≤ a * Real.exp (α * ε) + b * Real.exp (α * ε) :=
        add_le_add (mul_le_mul_of_nonneg_left hq₁.2 ha) (mul_le_mul_of_nonneg_left hq₂.2 hb)
    _ = Real.exp (α * ε) := by rw [← add_mul, hab, one_mul]

/-- Convexity of the single-posterior utility contribution
$g(q) = \chi^2(q \Vert P_Y) = \sum_y (q(y) - P_Y(y))^2 / P_Y(y)$ on $Y \to \mathbb{R}$. -/
theorem convexOn_chiSqVec {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y) :
    ConvexOn ℝ Set.univ (fun q : Y → ℝ ↦ chiSqVec q P_Y) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  simp only [chiSqVec_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have h_diff : (a • q₁ + b • q₂) y - P_Y y = a * (q₁ y - P_Y y) + b * (q₂ y - P_Y y) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * q₁ y + b * q₂ y - P_Y y = a * q₁ y + b * q₂ y - (a + b) * P_Y y := by rw [hab, one_mul]
      _ = a * (q₁ y - P_Y y) + b * (q₂ y - P_Y y) := by ring
  have h_sq : (a * (q₁ y - P_Y y) + b * (q₂ y - P_Y y)) ^ 2 ≤
      a * (q₁ y - P_Y y) ^ 2 + b * (q₂ y - P_Y y) ^ 2 := by
    have h_nonneg : 0 ≤ a * b * (q₁ y - q₂ y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have h_eq : a * (q₁ y - P_Y y) ^ 2 + b * (q₂ y - P_Y y) ^ 2 -
        (a * (q₁ y - P_Y y) + b * (q₂ y - P_Y y)) ^ 2 = a * b * (q₁ y - q₂ y) ^ 2 := by
      rw [show b = 1 - a by linarith]; ring
    linarith
  rw [h_diff, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h_sq (hPY.nonneg y)

end FeasiblePosteriorsGeometry

/-! ### 2. Affine-dependence support reduction and Proposition 1 -/

section SupportReductionAndProp1

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma embed_sum_mul {U : Type*} [Fintype U] [DecidableEq Y] (e : U ↪ Y)
    (p : U → ℝ) (G : Y → ℝ) :
    (∑ y : Y, (if h : ∃ u, e u = y then p h.choose else 0) * G y) =
      ∑ u : U, p u * G (e u) := by
  classical
  have hsub : (∑ y : Y, (if h : ∃ u, e u = y then p h.choose else 0) * G y) =
      ∑ y ∈ Finset.univ.map e, (if h : ∃ u, e u = y then p h.choose else 0) * G y := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_).symm
    have hnot : ¬ ∃ u, e u = y := by simpa [Finset.mem_map] using hy
    simp [hnot]
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hex : ∃ u', e u' = e u := ⟨u, rfl⟩
  simp only [hex, ↓reduceDIte, e.injective hex.choose_spec]

private lemma exists_posteriorMixture_of_card_le {U : Type*} [Fintype U]
    (hcard : Fintype.card U ≤ Fintype.card Y) {P_Y : Y → ℝ} (M : PosteriorMixture Y U P_Y) :
    ∃ M' : PosteriorMixture Y Y P_Y,
      (∀ y, M'.q y ∈ Set.range M.q) ∧ chiSqInfo P_Y M.p M.q = chiSqInfo P_Y M'.p M'.q := by
  classical
  have hU_ne : Nonempty U := by
    by_contra h_empty
    have : IsEmpty U := not_nonempty_iff.mp h_empty
    linarith [M.p_prob.2, show ∑ u : U, M.p u = 0 by simp]
  obtain ⟨u₀⟩ := hU_ne
  let e : U ↪ Y := (Fintype.equivFin U).toEmbedding.trans
    ((Fin.castLEEmb hcard).trans (Fintype.equivFin Y).symm.toEmbedding)
  let p' : Y → ℝ := fun y ↦ if h : ∃ u, e u = y then M.p h.choose else 0
  let q' : Y → Y → ℝ := fun y ↦ if h : ∃ u, e u = y then M.q h.choose else M.q u₀
  have hq'_apply : ∀ u : U, q' (e u) = M.q u := fun u ↦ by
    have hex : ∃ u', e u' = e u := ⟨u, rfl⟩
    simp only [q', hex, ↓reduceDIte, e.injective hex.choose_spec]
  have hp'_prob : IsProbDist p' := ⟨fun y ↦ by
    dsimp [p']; split_ifs with h; exacts [M.p_prob.1 h.choose, le_rfl], by
    simpa [p'] using (embed_sum_mul e M.p (fun _ ↦ 1)).trans (by simp [M.p_prob.2])⟩
  have hq'_prob : ∀ y, IsProbDist (q' y) := fun y ↦ by
    dsimp [q']; split_ifs with h; exacts [M.q_prob h.choose, M.q_prob u₀]
  have hbary : ∀ y₀, ∑ y, p' y * q' y y₀ = P_Y y₀ := fun y₀ ↦ by
    rw [embed_sum_mul e M.p (fun y ↦ q' y y₀)]; simp only [hq'_apply, M.barycenter y₀]
  refine ⟨⟨p', q', hp'_prob, hq'_prob, hbary⟩, fun y ↦ ?_, ?_⟩
  · dsimp [q']; split_ifs with h; exacts [⟨h.choose, rfl⟩, ⟨u₀, rfl⟩]
  · symm; rw [chiSqInfo_def, embed_sum_mul e M.p (fun y ↦ chiSqVec (q' y) P_Y)]
    simp only [hq'_apply, chiSqInfo_def]

private lemma exists_zero_weight_of_card_lt {U : Type*} [Fintype U]
    (hcard : Fintype.card Y < Fintype.card U) {P_Y : Y → ℝ} (M : PosteriorMixture Y U P_Y) :
    ∃ M₁ : PosteriorMixture Y U P_Y,
      M₁.q = M.q ∧ chiSqInfo P_Y M.p M.q ≤ chiSqInfo P_Y M₁.p M₁.q ∧ ∃ u₀, M₁.p u₀ = 0 := by
  classical
  by_cases hzero : ∃ u₀, M.p u₀ = 0
  · exact ⟨M, rfl, le_rfl, hzero⟩
  have hnot_li : ¬ LinearIndependent ℝ M.q := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank; rw [Module.finrank_pi] at hle; exact hcard.not_ge hle
  rw [Fintype.linearIndependent_iff] at hnot_li; push Not at hnot_li
  obtain ⟨a, ha_q, u₁, hau₁⟩ := hnot_li
  have ha_q_apply : ∀ y, ∑ u, a u * M.q u y = 0 := fun y ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun ha_q y
  have ha_sum : ∑ u, a u = 0 := by
    calc ∑ u, a u = ∑ u, a u * ∑ y, M.q u y :=
          Finset.sum_congr rfl fun u _ ↦ by rw [(M.q_prob u).2, mul_one]
      _ = ∑ y, ∑ u, a u * M.q u y := by simp only [Finset.mul_sum]; exact Finset.sum_comm
      _ = 0 := by simp [ha_q_apply]
  let c : U → ℝ := if 0 ≤ ∑ u, a u * chiSqVec (M.q u) P_Y then a else -a
  have hc_q : ∀ y, ∑ u, c u * M.q u y = 0 := fun y ↦ by
    dsimp [c]; split_ifs
    exacts [ha_q_apply y, by simp [neg_mul, Finset.sum_neg_distrib, ha_q_apply y]]
  have hc_sum : ∑ u, c u = 0 := by
    dsimp [c]; split_ifs; exacts [ha_sum, by simp [Finset.sum_neg_distrib, ha_sum]]
  have hc_ne : c u₁ ≠ 0 := by dsimp [c]; split_ifs; exacts [hau₁, neg_ne_zero.mpr hau₁]
  have hc_obj : 0 ≤ ∑ u, c u * chiSqVec (M.q u) P_Y := by
    dsimp [c]; split_ifs with h
    · exact h
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Left.nonneg_neg_iff]
      exact le_of_not_ge h
  let NegSet : Finset U := Finset.univ.filter (fun u ↦ c u < 0)
  have hNeg_ne : NegSet.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hc_nonneg : ∀ u ∈ (Finset.univ : Finset U), 0 ≤ c u := fun u _ ↦ by
      by_contra hlt
      exact Finset.notMem_empty u
        (h_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, not_le.mp hlt⟩)
    exact hc_ne
      ((Finset.sum_eq_zero_iff_of_nonneg hc_nonneg).mp hc_sum u₁ (Finset.mem_univ u₁))
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    Finset.exists_min_image NegSet (fun u ↦ M.p u / (-c u)) hNeg_ne
  have hneg_cu₀_pos : 0 < -c u₀ := neg_pos.mpr (Finset.mem_filter.mp hu₀_mem).2
  let t : ℝ := M.p u₀ / (-c u₀)
  have ht_nonneg : 0 ≤ t := div_nonneg (M.p_prob.1 u₀) hneg_cu₀_pos.le
  let p₁ : U → ℝ := fun u ↦ M.p u + t * c u
  have hp₁_nonneg : ∀ u, 0 ≤ p₁ u := fun u ↦ by
    dsimp [p₁]
    rcases lt_or_ge (c u) 0 with hcu_lt | hcu_ge
    · have hu_mem : u ∈ NegSet := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu_lt⟩
      have hmul : t * (-c u) ≤ M.p u := (le_div_iff₀ (neg_pos.mpr hcu_lt)).mp (hu₀_min u hu_mem)
      linarith
    · exact add_nonneg (M.p_prob.1 u) (mul_nonneg ht_nonneg hcu_ge)
  have hp₁_sum : ∑ u, p₁ u = 1 := by
    dsimp [p₁]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, M.p_prob.2, hc_sum, mul_zero, add_zero]
  have hp₁_bary : ∀ y, ∑ u, p₁ u * M.q u y = P_Y y := fun y ↦ by
    calc ∑ u, (M.p u + t * c u) * M.q u y = ∑ u, M.p u * M.q u y + t * ∑ u, c u * M.q u y := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; ext u; ring
      _ = P_Y y := by rw [M.barycenter y, hc_q y, mul_zero, add_zero]
  have hp₁_u₀ : p₁ u₀ = 0 := by
    dsimp [p₁, t]
    calc M.p u₀ + M.p u₀ / -c u₀ * c u₀ = M.p u₀ - M.p u₀ / -c u₀ * (-c u₀) := by ring
      _ = 0 := by rw [div_mul_cancel₀ _ hneg_cu₀_pos.ne', sub_self]
  have hp₁_obj : chiSqInfo P_Y M.p M.q ≤ chiSqInfo P_Y p₁ M.q := by
    have heq : chiSqInfo P_Y p₁ M.q =
        chiSqInfo P_Y M.p M.q + t * ∑ u, c u * chiSqVec (M.q u) P_Y := by
      simp only [chiSqInfo_def, p₁]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [heq]; exact le_add_of_nonneg_right (mul_nonneg ht_nonneg hc_obj)
  exact ⟨⟨p₁, M.q, ⟨hp₁_nonneg, hp₁_sum⟩, M.q_prob, hp₁_bary⟩, rfl, hp₁_obj, u₀, hp₁_u₀⟩

private lemma exists_posteriorMixture_card_le_aux (n : ℕ) :
    ∀ {U : Type*} [Fintype U] {P_Y : Y → ℝ} (M : PosteriorMixture Y U P_Y),
      Fintype.card U = n →
      ∃ M' : PosteriorMixture Y Y P_Y,
        (∀ y, M'.q y ∈ Set.range M.q) ∧ chiSqInfo P_Y M.p M.q ≤ chiSqInfo P_Y M'.p M'.q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U _ P_Y M hn
    classical
    rcases le_or_gt (Fintype.card U) (Fintype.card Y) with hle | hgt
    · obtain ⟨M', hrange, heq⟩ := exists_posteriorMixture_of_card_le hle M
      exact ⟨M', hrange, heq.le⟩
    · obtain ⟨M₁, hq₁, hobj₁, u₀, hu₀⟩ := exists_zero_weight_of_card_lt hgt M
      let U' := {u : U // u ≠ u₀}
      have hsum_U' : ∀ G : U → ℝ, ∑ u : U', M₁.p u.1 * G u.1 = ∑ u : U, M₁.p u * G u :=
        fun G ↦ by
          rw [← Finset.sum_erase_add Finset.univ (fun u ↦ M₁.p u * G u) (Finset.mem_univ u₀),
            hu₀, zero_mul, add_zero]
          exact Finset.sum_bij (fun (u : U') _ ↦ u.1)
            (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ u.1⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun u hu ↦ ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
      let M_sub : PosteriorMixture Y U' P_Y :=
        { p := fun u ↦ M₁.p u.1
          q := fun u ↦ M₁.q u.1
          p_prob := ⟨fun u ↦ M₁.p_prob.1 u.1,
            by simpa using (hsum_U' (fun _ ↦ (1 : ℝ))).trans (by simp [M₁.p_prob.2])⟩
          q_prob := fun u ↦ M₁.q_prob u.1
          barycenter := fun y ↦ (hsum_U' (fun u ↦ M₁.q u y)).trans (M₁.barycenter y) }
      have hcard_U' : Fintype.card U' < n := by
        rw [← hn, Fintype.card_subtype, ← Finset.card_univ]
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h ↦ ?_⟩
        exact (Finset.mem_filter.mp (h (Finset.mem_univ u₀))).2 rfl
      obtain ⟨M', hrange', hobj'⟩ := ih (Fintype.card U') hcard_U' M_sub rfl
      refine ⟨M', fun y ↦ ?_, ?_⟩
      · obtain ⟨u, hu⟩ := hrange' y
        exact ⟨u.1, by simpa [M_sub, hq₁] using hu⟩
      · have hobj_sub : chiSqInfo P_Y M_sub.p M_sub.q = chiSqInfo P_Y M₁.p M₁.q :=
          hsum_U' (fun u ↦ chiSqVec (M₁.q u) P_Y)
        exact hobj₁.trans (hobj_sub ▸ hobj')

/-- **Linear-dependence support-reduction theorem** (Proposition 1 proof, lines 255–260):
for any finite output alphabet $U$ and any posterior mixture `M : PosteriorMixture Y U P_Y`,
there exists a posterior mixture `M' : PosteriorMixture Y Y P_Y` on the alphabet $Y$
($|\mathcal{U}'| \le |\mathcal{Y}|$) whose posteriors lie in the range of `M.q` and whose
$\chi^2$-information satisfies $\chi^2(Y; U)_M \le \chi^2(Y; Y)_{M'}$. -/
theorem exists_posteriorMixture_card_le {P_Y : Y → ℝ} {U : Type*} [Fintype U]
    (M : PosteriorMixture Y U P_Y) :
    ∃ M' : PosteriorMixture Y Y P_Y,
      (∀ y, M'.q y ∈ Set.range M.q) ∧ chiSqInfo P_Y M.p M.q ≤ chiSqInfo P_Y M'.p M'.q :=
  exists_posteriorMixture_card_le_aux (Fintype.card U) M rfl

/-- Support reduction preserving membership in any posterior constraint set $S \subseteq \Delta_Y$
(used both for $S = \mathcal{Q}_\epsilon^{\mathrm{ex}}$ in Proposition 1 and for
$S = \mathrm{ext}(\mathcal{Q}_\epsilon^{\mathrm{ex}})$ in Theorem 2). -/
theorem support_reduction_posteriorMixture {U : Type*} [Fintype U] {P_Y : Y → ℝ}
    (M : PosteriorMixture Y U P_Y) {S : Set (Y → ℝ)} (hS : ∀ u, M.q u ∈ S) :
    ∃ M' : PosteriorMixture Y Y P_Y,
      (∀ y, M'.q y ∈ S) ∧ chiSqInfo P_Y M.p M.q ≤ chiSqInfo P_Y M'.p M'.q := by
  obtain ⟨M', hrange, hobj⟩ := exists_posteriorMixture_card_le M
  refine ⟨M', fun y ↦ ?_, hobj⟩
  obtain ⟨u, hu⟩ := hrange y; exact hu ▸ hS u

omit [Fintype X] in
private lemma continuous_chiSqVec (P_Y : Y → ℝ) :
    Continuous (fun q : Y → ℝ ↦ chiSqVec q P_Y) := by
  have heq : (fun q : Y → ℝ ↦ chiSqVec q P_Y) =
      fun q ↦ ∑ y, (q y - P_Y y) ^ 2 / P_Y y := rfl
  rw [heq]
  refine continuous_finsetSum Finset.univ fun y _ ↦ ?_
  have hsub : Continuous (fun q : Y → ℝ ↦ (q y - P_Y y) ^ 2) :=
    ((continuous_apply y).sub continuous_const).pow 2
  exact hsub.div_const (P_Y y)

/-- **Compact-graph Carathéodory reduction (`\label{car1}`, `main.tex:246–254`)**:
for any $\alpha > 1$ and any $\alpha$-lift feasible Borel posterior law $\mu$ on `Y → ℝ`
(covering arbitrary finite and infinite output alphabets), there exists a finite feasible
release mechanism `M' : PosteriorMixture Y Y P_Y` on the output alphabet `Y` ($|\mathcal{U}'| \le
|\mathcal{Y}|$) achieving $\int \chi^2(q \Vert P_Y)\,d\mu(q) \le \chi^2(Y; Y)_{M'}$. -/
theorem exists_posteriorMixture_of_isAlphaLiftFeasibleLaw {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix X Y ℝ} (hA : IsColumnStochastic A) {α : ℝ} (hα : 1 < α) {ε : ℝ}
    {μ : Measure (Y → ℝ)} (hμ : IsAlphaLiftFeasibleLaw P_X P_Y A α ε μ) :
    ∃ M' : PosteriorMixture Y Y P_Y,
      IsAlphaLiftFeasible P_X A α ε M' ∧
        lawChiSqUtility P_Y μ ≤ chiSqInfo P_Y M'.p M'.q := by
  classical
  have : IsProbabilityMeasure μ := hμ.1
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  let K : Set (Y → ℝ) := feasiblePosteriors P_X A α ε
  let φ : (Y → ℝ) → (Y → ℝ) × ℝ := fun q ↦ (q, chiSqVec q P_Y)
  have hφ_cont : Continuous φ := continuous_id.prodMk (continuous_chiSqVec P_Y)
  have hK_comp : IsCompact K := isCompact_feasiblePosteriors P_X A hα0 ε
  let S : Set ((Y → ℝ) × ℝ) := φ '' K
  have hS_hull_comp : IsCompact (convexHull ℝ S) := (hK_comp.image hφ_cont).convexHull
  have hφ_int : Integrable φ μ := by
    refine Integrable.of_bound hφ_cont.aestronglyMeasurable (max 1 (∑ y, (P_Y y)⁻¹)) ?_
    filter_upwards [hμ.2.1] with q hq
    have hq_norm : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun y ↦ by
      rw [Real.norm_of_nonneg (hq.1.1 y)]
      exact hq.1.le_one y
    have hchi_norm : ‖chiSqVec q P_Y‖ ≤ ∑ y, (P_Y y)⁻¹ := by
      rw [Real.norm_of_nonneg (chiSqVec_nonneg hPY q)]
      exact chiSqVec_le_sum_inv hPY hq.1
    change ‖(q, chiSqVec q P_Y)‖ ≤ max 1 (∑ y, (P_Y y)⁻¹)
    rw [Prod.norm_mk]
    exact max_le_max hq_norm hchi_norm
  have hμ_K : ∀ᵐ q ∂μ, q ∈ K := by
    filter_upwards [hμ.2.1] with q ⟨hq_prob, hq_lift⟩
    exact ⟨hq_prob, (alphaLift_le_exp_iff_phiAlpha_le hPX hA hq_prob hα ε).mp hq_lift⟩
  have hφ_mem : ∀ᵐ q ∂μ, φ q ∈ convexHull ℝ S :=
    hμ_K.mono fun q hq ↦ subset_convexHull ℝ S (mem_image_of_mem φ hq)
  have hint_mem : (∫ q, φ q ∂μ) ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).integral_mem hS_hull_comp.isClosed hφ_mem hφ_int
  have hfst : (∫ q, φ q ∂μ).1 = P_Y := by
    have hcomm := (ContinuousLinearMap.fst ℝ (Y → ℝ) ℝ).integral_comp_comm hφ_int
    simpa [φ, hμ.2.2] using hcomm.symm
  have hsnd : (∫ q, φ q ∂μ).2 = lawChiSqUtility P_Y μ := by
    have hcomm := (ContinuousLinearMap.snd ℝ (Y → ℝ) ℝ).integral_comp_comm hφ_int
    change (∫ q, φ q ∂μ).2 = ∫ q, chiSqVec q P_Y ∂μ
    simpa [φ] using hcomm.symm
  have hint_eq : ∫ q, φ q ∂μ = (P_Y, lawChiSqUtility P_Y μ) := Prod.ext hfst hsnd
  rw [hint_eq] at hint_mem
  obtain ⟨J, hJ_fin, w, z, hw_nn, hw_sum1, hz_mem, hz_sum⟩ :=
    mem_convexHull_iff_exists_fintype.mp hint_mem
  let _ : Fintype J := hJ_fin
  have hq_mem : ∀ j : J, (z j).1 ∈ K := fun j ↦ by
    obtain ⟨q₀, hq₀_K, hq₀_eq⟩ := hz_mem j
    exact (congrArg Prod.fst hq₀_eq) ▸ hq₀_K
  have hq_chi : ∀ j : J, chiSqVec (z j).1 P_Y = (z j).2 := fun j ↦ by
    obtain ⟨q₀, _, hq₀_eq⟩ := hz_mem j
    have h1 : q₀ = (z j).1 := congrArg Prod.fst hq₀_eq
    have h2 : chiSqVec q₀ P_Y = (z j).2 := congrArg Prod.snd hq₀_eq
    exact h1 ▸ h2
  have hfst_sum : ∑ j, w j • (z j).1 = P_Y := by
    simpa [Prod.fst_sum] using congrArg Prod.fst hz_sum
  have hbary_fin : ∀ y, ∑ j, w j * (z j).1 y = P_Y y := fun y ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hfst_sum y
  have hsnd_sum : ∑ j, w j * chiSqVec (z j).1 P_Y = lawChiSqUtility P_Y μ := by
    simpa [Prod.snd_sum, smul_eq_mul, hq_chi] using congrArg Prod.snd hz_sum
  let M_fin : PosteriorMixture Y J P_Y :=
    ⟨w, fun j ↦ (z j).1, ⟨hw_nn, hw_sum1⟩, fun j ↦ (hq_mem j).1, hbary_fin⟩
  obtain ⟨M', hM'_K, hM'_obj⟩ := support_reduction_posteriorMixture M_fin (S := K) hq_mem
  refine ⟨M', (isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA hα ε M').mpr hM'_K, ?_⟩
  simpa [chiSqInfo_def, M_fin, hsnd_sum] using hM'_obj

/-- **Proposition 1 (`\label{car1}`, Cardinality bound for finite mixtures)**: for any finite
output alphabet $U$ and any feasible release mechanism `M : PosteriorMixture Y U P_Y`, there
exists a feasible mechanism `M' : PosteriorMixture Y Y P_Y` on the alphabet $Y$
($|\mathcal{U}'| \le |\mathcal{Y}|$) achieving at least as large $\chi^2$-utility, and
consequently $\chi^2(Y; U)_M \le V_{\chi^2}(\epsilon, \alpha)$. -/
theorem prop_car1_cardinality_bound {U : Type*} [Fintype U] {P_X : X → ℝ} {P_Y : Y → ℝ}
    (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix X Y ℝ} {α ε : ℝ}
    (M : PosteriorMixture Y U P_Y) (hM : IsAlphaLiftFeasible P_X A α ε M) :
    (∃ M' : PosteriorMixture Y Y P_Y,
      IsAlphaLiftFeasible P_X A α ε M' ∧ chiSqInfo P_Y M.p M.q ≤ chiSqInfo P_Y M'.p M'.q) ∧
      chiSqInfo P_Y M.p M.q ≤ optimalChiSqUtility P_X P_Y A ε α := by
  obtain ⟨M', hrange, hobj⟩ := exists_posteriorMixture_card_le M
  have hM' : IsAlphaLiftFeasible P_X A α ε M' := fun y ↦ by
    obtain ⟨u, hu⟩ := hrange y; simpa [PosteriorMixture.posteriorX_def, ← hu] using hM u
  exact ⟨⟨M', hM', hobj⟩, hobj.trans (chiSqInfo_le_optimalChiSqUtility hPY M' hM')⟩

/-- **Proposition 1 (`\label{car1}`, Cardinality bound for general posterior laws)**: for any
$\alpha > 1$ and any $\alpha$-lift feasible Borel posterior law `μ` on `Y → ℝ` (including
infinite output alphabets, `main.tex:246–251`), there exists a finite feasible mechanism
`M' : PosteriorMixture Y Y P_Y` with $|\mathcal{U}'| \le |\mathcal{Y}|$ achieving at least as
large $\chi^2$-utility, and hence `lawChiSqUtility P_Y μ ≤ optimalChiSqUtility P_X P_Y A ε α`.
-/
theorem prop_car1_law_cardinality_bound {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix X Y ℝ}
    (hA : IsColumnStochastic A) {α : ℝ} (hα : 1 < α) {ε : ℝ}
    {μ : Measure (Y → ℝ)} (hμ : IsAlphaLiftFeasibleLaw P_X P_Y A α ε μ) :
    (∃ M' : PosteriorMixture Y Y P_Y,
      IsAlphaLiftFeasible P_X A α ε M' ∧
        lawChiSqUtility P_Y μ ≤ chiSqInfo P_Y M'.p M'.q) ∧
      lawChiSqUtility P_Y μ ≤ optimalChiSqUtility P_X P_Y A ε α := by
  obtain ⟨M', hM', hle⟩ := exists_posteriorMixture_of_isAlphaLiftFeasibleLaw hPX hPY hA hα hμ
  exact ⟨⟨M', hM', hle⟩, hle.trans (chiSqInfo_le_optimalChiSqUtility hPY M' hM')⟩

/-- **Proposition 1 (`\label{car1}`, Cardinality bound for channels)**: for any finite output
alphabet $U$ and any $\alpha$-lift feasible column-stochastic channel `K : Matrix U Y ℝ`
(allowing zero-probability output symbols via `posteriorMixtureOfChannelRestricted`), there exists
a feasible mechanism `M' : PosteriorMixture Y Y P_Y` with $|\mathcal{U}'| \le |\mathcal{Y}|$
satisfying `channelChiSqInfo hPY hK ≤ chiSqInfo P_Y M'.p M'.q` and
`channelChiSqInfo hPY hK ≤ optimalChiSqUtility P_X P_Y A ε α`. -/
theorem prop_car1_channel_cardinality_bound {U : Type*} [Fintype U] {P_X : X → ℝ}
    {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix X Y ℝ} {α ε : ℝ}
    {K : Matrix U Y ℝ} (hK : IsColumnStochastic K)
    (hK_feas : IsAlphaLiftFeasibleChannel P_X P_Y A α ε K) :
    (∃ M' : PosteriorMixture Y Y P_Y,
      IsAlphaLiftFeasible P_X A α ε M' ∧
        channelChiSqInfo hPY hK ≤ chiSqInfo P_Y M'.p M'.q) ∧
      channelChiSqInfo hPY hK ≤ optimalChiSqUtility P_X P_Y A ε α := by
  classical
  let M := posteriorMixtureOfChannelRestricted hPY hK
  have hM : IsAlphaLiftFeasible P_X A α ε M :=
    (isAlphaLiftFeasibleChannel_iff hPY hK).mp hK_feas
  exact prop_car1_cardinality_bound hPY M hM

/-- **Proposition 1 (`\label{car1}`, Attainment of maximum)**: for $\alpha > 1$ and
$\epsilon \ge 0$, the supremum $V_{\chi^2}(\epsilon, \alpha)$ over all Borel feasible posterior
laws in Problem `\eqref{problem}` is attained by a finite feasible mechanism
`M : PosteriorMixture Y Y P_Y` with $|\mathcal{U}| \le |\mathcal{Y}|$. -/
theorem prop_car1_maximum_attained {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix X Y ℝ}
    (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X) {α : ℝ} (hα : 1 < α)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : PosteriorMixture Y Y P_Y,
      IsAlphaLiftFeasible P_X A α ε M ∧
        chiSqInfo P_Y M.p M.q = optimalChiSqUtility P_X P_Y A ε α := by
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  let Δ : Set (Y → ℝ) := {p | IsProbDist p}
  let K : Set (Y → ℝ) := feasiblePosteriors P_X A α ε
  let Bary : Set ((Y → ℝ) × (Y → Y → ℝ)) := {pq | ∀ y, ∑ u, pq.1 u * pq.2 u y = P_Y y}
  let Feas : Set ((Y → ℝ) × (Y → Y → ℝ)) := (Δ ×ˢ (Set.univ.pi fun _ : Y ↦ K)) ∩ Bary
  have hPi_comp : IsCompact (Set.univ.pi fun _ : Y ↦ K) :=
    isCompact_univ_pi fun _ ↦ isCompact_feasiblePosteriors P_X A hα0 ε
  have hp_cont : ∀ u : Y, Continuous (fun pq : (Y → ℝ) × (Y → Y → ℝ) ↦ pq.1 u) :=
    fun u ↦ (continuous_apply u).comp continuous_fst
  have hq_cont : ∀ u y : Y, Continuous (fun pq : (Y → ℝ) × (Y → Y → ℝ) ↦ pq.2 u y) :=
    fun u y ↦ (continuous_apply y).comp ((continuous_apply u).comp continuous_snd)
  have hBary_closed : IsClosed Bary := by
    have heq : Bary = ⋂ y : Y, {pq : (Y → ℝ) × (Y → Y → ℝ) | ∑ u, pq.1 u * pq.2 u y = P_Y y} := by
      ext pq; simp [Bary]
    rw [heq]
    refine isClosed_iInter fun y ↦ isClosed_eq ?_ continuous_const
    exact continuous_finsetSum Finset.univ fun u _ ↦ (hp_cont u).mul (hq_cont u y)
  have hFeas_comp : IsCompact Feas :=
    (PaperLib.Optimization.SimplexMixture.isCompact_isProbDist.prod hPi_comp).inter_right
      hBary_closed
  let M_triv := trivialPosteriorMixture hPY.1
  have htriv_feas : IsAlphaLiftFeasible P_X A α ε M_triv :=
    isAlphaLiftFeasible_trivialPosteriorMixture hPX hPY.1 hAPY α hε
  have hFeas_ne : Feas.Nonempty :=
    ⟨(M_triv.p, M_triv.q), ⟨M_triv.p_prob, fun u _ ↦
      (isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA hα ε M_triv).mp htriv_feas u⟩,
      M_triv.barycenter⟩
  let obj : (Y → ℝ) × (Y → Y → ℝ) → ℝ := fun pq ↦ chiSqInfo P_Y pq.1 pq.2
  have hobj_cont : Continuous obj := by
    simp only [obj, chiSqInfo_def, chiSqVec_def]
    refine continuous_finsetSum Finset.univ fun u _ ↦ (hp_cont u).mul ?_
    refine continuous_finsetSum Finset.univ fun y _ ↦ ?_
    exact (((hq_cont u y).sub continuous_const).pow 2).div_const (P_Y y)
  obtain ⟨pq₀, hpq₀_mem, hpq₀_max⟩ := hFeas_comp.exists_isMaxOn hFeas_ne hobj_cont.continuousOn
  let M₀ : PosteriorMixture Y Y P_Y :=
    ⟨pq₀.1, pq₀.2, hpq₀_mem.1.1, fun u ↦ (hpq₀_mem.1.2 u trivial).1, hpq₀_mem.2⟩
  have hM₀_feas : IsAlphaLiftFeasible P_X A α ε M₀ :=
    (isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA hα ε M₀).mpr
      fun u ↦ hpq₀_mem.1.2 u trivial
  refine ⟨M₀, hM₀_feas, le_antisymm ?_ ?_⟩
  · exact chiSqInfo_le_optimalChiSqUtility hPY M₀ hM₀_feas
  · refine csSup_le (nonempty_feasibleUtilitySet hPX hPY hAPY α hε) ?_
    rintro v ⟨μ, hμ_feas, rfl⟩
    obtain ⟨M', hM'_feas, hle⟩ :=
      exists_posteriorMixture_of_isAlphaLiftFeasibleLaw hPX hPY hA hα hμ_feas
    have hM'_mem : (M'.p, M'.q) ∈ Feas := ⟨⟨M'.p_prob, fun u _ ↦
      (isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA hα ε M').mp hM'_feas u⟩,
      M'.barycenter⟩
    exact hle.trans (hpq₀_max hM'_mem)

end SupportReductionAndProp1

/-! ### 3. Theorem 2: General leakage matrices and extreme-point optimizers -/

section GeneralLeakageTheorem2

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Theorem 2 (`\label{baghal5}`, Equivalence with Problem `\eqref{generalproblem}`)**:
for any column-stochastic leakage matrix $A$, Problem `\eqref{problem}` over arbitrary finite
mixtures, arbitrary column-stochastic channels $K$, and arbitrary Borel posterior laws $\mu$ is
equivalent to Problem `\eqref{generalproblem}` maximizing
$\sum_{u \in Y} P_U(u) \|D_Y^{-1/2}(q_u - P_Y)\|_2^2$ over
$q_u \in \mathcal{Q}_\epsilon^{\mathrm{ex}}$ and $P_U \in \Delta_Y$ with
$\sum_u P_U(u) q_u = P_Y$. Conversely, every feasible `PosteriorMixture Y Y P_Y` induces a valid
column-stochastic Bayes channel recovering $q_u$ and preserving feasibility and utility. -/
theorem thm_baghal5_general_problem_equivalence [DecidableEq Y] {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix X Y ℝ} (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X)
    {α : ℝ} (hα : 1 < α) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ (U : Type*) [Fintype U] (M : PosteriorMixture Y U P_Y),
      IsAlphaLiftFeasible P_X A α ε M →
        (∑ u, M.p u * ‖WithLp.toLp 2 (diagInvSqrt P_Y *ᵥ (M.q u - P_Y))‖ ^ 2) ≤
          optimalChiSqUtility P_X P_Y A ε α) ∧
    (∀ (U : Type*) [Fintype U] (K : Matrix U Y ℝ) (hK : IsColumnStochastic K),
      IsAlphaLiftFeasibleChannel P_X P_Y A α ε K →
        channelChiSqInfo hPY hK =
          chiSqInfo P_Y (posteriorMixtureOfChannelRestricted hPY hK).p
            (posteriorMixtureOfChannelRestricted hPY hK).q ∧
        (∀ u, (posteriorMixtureOfChannelRestricted hPY hK).q u ∈
          feasiblePosteriors P_X A α ε) ∧
        channelChiSqInfo hPY hK ≤ optimalChiSqUtility P_X P_Y A ε α) ∧
    (∀ μ : Measure (Y → ℝ),
      IsAlphaLiftFeasibleLaw P_X P_Y A α ε μ →
        lawChiSqUtility P_Y μ ≤ optimalChiSqUtility P_X P_Y A ε α) ∧
    (∀ M : PosteriorMixture Y Y P_Y,
      (∀ u, M.q u ∈ feasiblePosteriors P_X A α ε) →
        IsColumnStochastic (bayesChannel P_Y M.p M.q) ∧
        bayesChannel P_Y M.p M.q *ᵥ P_Y = M.p ∧
        (∀ u, M.p u ≠ 0 → ∀ y, bayesChannel P_Y M.p M.q u y * P_Y y / M.p u = M.q u y) ∧
        IsAlphaLiftFeasible P_X A α ε M ∧
        IsAlphaLiftFeasibleChannel P_X P_Y A α ε (bayesChannel P_Y M.p M.q) ∧
        channelChiSqInfo hPY (M.isColumnStochastic_bayesChannel hPY) =
          ∑ u, M.p u * ‖WithLp.toLp 2 (diagInvSqrt P_Y *ᵥ (M.q u - P_Y))‖ ^ 2) ∧
    ∃ M : PosteriorMixture Y Y P_Y,
      (∀ u, M.q u ∈ feasiblePosteriors P_X A α ε) ∧
        IsColumnStochastic (bayesChannel P_Y M.p M.q) ∧
        (∑ u, M.p u * ‖WithLp.toLp 2 (diagInvSqrt P_Y *ᵥ (M.q u - P_Y))‖ ^ 2) =
          optimalChiSqUtility P_X P_Y A ε α := by
  classical
  refine ⟨fun U _ M hM ↦ ?_, fun U _ K hK hK_feas ↦ ?_, fun μ hμ ↦ ?_, fun M hM ↦ ?_, ?_⟩
  · simp only [← chiSqVec_eq_norm_sq hPY]; exact (prop_car1_cardinality_bound hPY M hM).2
  · let M_K := posteriorMixtureOfChannelRestricted hPY hK
    have hM_K : IsAlphaLiftFeasible P_X A α ε M_K :=
      (isAlphaLiftFeasibleChannel_iff hPY hK).mp hK_feas
    refine ⟨rfl, ?_, (prop_car1_channel_cardinality_bound hPY hK hK_feas).2⟩
    exact (isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA hα ε M_K).mp hM_K
  · exact (prop_car1_law_cardinality_bound hPX hPY hA hα hμ).2
  · have hK_stoch := M.isColumnStochastic_bayesChannel hPY
    have hK_prior := M.bayesChannel_mulVec_prior hPY
    have hM_feas := (isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA hα ε M).mpr hM
    let K := bayesChannel P_Y M.p M.q
    have hp_eq : ∀ u : {u : Y // 0 < (K *ᵥ P_Y) u},
        (posteriorMixtureOfChannelRestricted hPY hK_stoch).p u = M.p u.1 := fun u ↦ by
      change (K *ᵥ P_Y) u.1 = M.p u.1
      exact congrFun hK_prior u.1
    have hq_eq : ∀ u : {u : Y // 0 < (K *ᵥ P_Y) u},
        (posteriorMixtureOfChannelRestricted hPY hK_stoch).q u = M.q u.1 := fun u ↦ by
      have hpu : M.p u.1 ≠ 0 := by
        have hu : 0 < (K *ᵥ P_Y) u.1 := u.2
        rw [congrFun hK_prior u.1] at hu
        exact hu.ne'
      ext y
      change K u.1 y * P_Y y / (K *ᵥ P_Y) u.1 = M.q u.1 y
      rw [congrFun hK_prior u.1]
      exact bayesChannel_mul_prior_div_eq hPY M hpu y
    have hK_feas : IsAlphaLiftFeasibleChannel P_X P_Y A α ε K := by
      intro u
      have hpu : M.p u.1 ≠ 0 := by
        have hu : 0 < (K *ᵥ P_Y) u.1 := u.2
        rw [congrFun hK_prior u.1] at hu
        exact hu.ne'
      have hq_eq' : (fun y ↦ K u.1 y * P_Y y / (K *ᵥ P_Y) u.1) = M.q u.1 := by
        ext y
        rw [congrFun hK_prior u.1]
        exact bayesChannel_mul_prior_div_eq hPY M hpu y
      rw [hq_eq']
      exact hM_feas u.1
    have hK_util : channelChiSqInfo hPY hK_stoch =
        ∑ u, M.p u * ‖WithLp.toLp 2 (diagInvSqrt P_Y *ᵥ (M.q u - P_Y))‖ ^ 2 := by
      simp only [← chiSqVec_eq_norm_sq hPY]
      change chiSqInfo P_Y (posteriorMixtureOfChannelRestricted hPY hK_stoch).p
        (posteriorMixtureOfChannelRestricted hPY hK_stoch).q = chiSqInfo P_Y M.p M.q
      rw [chiSqInfo_def, chiSqInfo_def]
      have hsum_pos :
          (∑ u : {u : Y // 0 < (K *ᵥ P_Y) u},
            (posteriorMixtureOfChannelRestricted hPY hK_stoch).p u *
              chiSqVec ((posteriorMixtureOfChannelRestricted hPY hK_stoch).q u) P_Y) =
            ∑ u : {u : Y // 0 < (K *ᵥ P_Y) u}, M.p u.1 * chiSqVec (M.q u.1) P_Y :=
        Finset.sum_congr rfl fun u _ ↦ by rw [hp_eq u, hq_eq u]
      have hsum_neg :
          ∑ u : {u : Y // ¬ 0 < (K *ᵥ P_Y) u}, M.p u.1 * chiSqVec (M.q u.1) P_Y = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hu : ¬ 0 < (K *ᵥ P_Y) u.1 := u.2
        rw [congrFun hK_prior u.1] at hu
        have hpu0 : M.p u.1 = 0 := le_antisymm (not_lt.mp hu) (M.p_prob.1 u.1)
        rw [hpu0, zero_mul]
      have hsplit := Fintype.sum_subtype_add_sum_subtype (fun u : Y ↦ 0 < (K *ᵥ P_Y) u)
        (fun u ↦ M.p u * chiSqVec (M.q u) P_Y)
      rw [hsum_pos]
      linarith [hsplit, hsum_neg]
    exact ⟨hK_stoch, hK_prior, fun u hpu y ↦ bayesChannel_mul_prior_div_eq hPY M hpu y,
      hM_feas, hK_feas, hK_util⟩
  · obtain ⟨M, hM_feas, hM_opt⟩ := prop_car1_maximum_attained hPX hPY hA hAPY hα hε
    refine ⟨M, (isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA hα ε M).mp hM_feas,
      M.isColumnStochastic_bayesChannel hPY, ?_⟩
    simp only [← chiSqVec_eq_norm_sq hPY]; exact hM_opt

/-- **Theorem 2 (`\label{baghal5}`, Extreme-point optimizer)**:
for any column-stochastic leakage matrix $A$, $\alpha > 1$, and $\epsilon \ge 0$, there exists an
optimal mechanism `M : PosteriorMixture Y Y P_Y` on output alphabet $Y$ attaining
$V_{\chi^2}(\epsilon, \alpha)$ such that every posterior $M.q(u)$ is an extreme point of the
compact convex feasible-posterior set $\mathcal{Q}_\epsilon^{\mathrm{ex}}$. -/
theorem thm_baghal5_exists_extreme_point_optimizer {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix X Y ℝ} (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X)
    {α : ℝ} (hα : 1 < α) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : PosteriorMixture Y Y P_Y,
      IsAlphaLiftFeasible P_X A α ε M ∧
        (∀ u, M.q u ∈ (feasiblePosteriors P_X A α ε).extremePoints ℝ) ∧
        chiSqInfo P_Y M.p M.q = optimalChiSqUtility P_X P_Y A ε α := by
  classical
  obtain ⟨M₀, hM₀_feas, hM₀_opt⟩ := prop_car1_maximum_attained hPX hPY hA hAPY hα hε
  let K : Set (Y → ℝ) := feasiblePosteriors P_X A α ε
  have hK_ext : convexHull ℝ (K.extremePoints ℝ) = K :=
    (isCompact_feasiblePosteriors P_X A (zero_lt_one.trans hα).le ε).convexHull_extremePoints
      (convex_feasiblePosteriors hPX hA hα.le ε)
  have hq₀_mem : ∀ u, M₀.q u ∈ convexHull ℝ (K.extremePoints ℝ) := fun u ↦
    hK_ext.symm ▸ (isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA hα ε M₀).mp hM₀_feas u
  have hex_decomp : ∀ u : Y, ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (e : J → Y → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, e j ∈ K.extremePoints ℝ) ∧
        ∑ j, w j • e j = M₀.q u := fun u ↦ mem_convexHull_iff_exists_fintype.mp (hq₀_mem u)
  choose J hJ_fin w e hw_nn hw_sum1 he_ext he_sum using hex_decomp
  let _ : ∀ u, Fintype (J u) := hJ_fin
  let U_split := Σ u : Y, J u
  let p_split : U_split → ℝ := fun ⟨u, j⟩ ↦ M₀.p u * w u j
  let q_split : U_split → Y → ℝ := fun ⟨u, j⟩ ↦ e u j
  have hp_split_prob : IsProbDist p_split := by
    refine ⟨fun ⟨u, j⟩ ↦ mul_nonneg (M₀.p_prob.1 u) (hw_nn u j), ?_⟩
    rw [Fintype.sum_sigma]
    calc ∑ u, ∑ j, M₀.p u * w u j = ∑ u, M₀.p u * ∑ j, w u j :=
          Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 1 := by simp [hw_sum1, M₀.p_prob.2]
  have h_sum_e_apply : ∀ (u y : Y), ∑ j, w u j * e u j y = M₀.q u y := fun u y ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (he_sum u) y
  have hbary_split : ∀ y, ∑ s : U_split, p_split s * q_split s y = P_Y y := fun y ↦ by
    rw [Fintype.sum_sigma]
    calc ∑ u, ∑ j, (M₀.p u * w u j) * e u j y = ∑ u, M₀.p u * ∑ j, w u j * e u j y := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = P_Y y := by simp only [h_sum_e_apply, M₀.barycenter y]
  let M_split : PosteriorMixture Y U_split P_Y :=
    ⟨p_split, q_split, hp_split_prob, fun ⟨u, j⟩ ↦ (extremePoints_subset (he_ext u j)).1,
      hbary_split⟩
  have h_jensen_u : ∀ u : Y,
      chiSqVec (M₀.q u) P_Y ≤ ∑ j, w u j * chiSqVec (e u j) P_Y := fun u ↦ by
    have hj := (convexOn_chiSqVec hPY).map_sum_le (t := Finset.univ) (w := w u) (p := e u)
      (fun j _ ↦ hw_nn u j) (hw_sum1 u) (fun _ _ ↦ trivial)
    simpa [he_sum u, smul_eq_mul] using hj
  have h_obj_split : chiSqInfo P_Y M₀.p M₀.q ≤ chiSqInfo P_Y M_split.p M_split.q := by
    change (∑ u, M₀.p u * chiSqVec (M₀.q u) P_Y) ≤
      ∑ s : U_split, p_split s * chiSqVec (q_split s) P_Y
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    calc M₀.p u * chiSqVec (M₀.q u) P_Y
        ≤ M₀.p u * ∑ j, w u j * chiSqVec (e u j) P_Y :=
            mul_le_mul_of_nonneg_left (h_jensen_u u) (M₀.p_prob.1 u)
      _ = ∑ j, (M₀.p u * w u j) * chiSqVec (e u j) P_Y := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨M, hM_ext, hM_obj⟩ :=
    support_reduction_posteriorMixture M_split (S := K.extremePoints ℝ) (fun ⟨u, j⟩ ↦ he_ext u j)
  have hM_feas : IsAlphaLiftFeasible P_X A α ε M :=
    (isAlphaLiftFeasible_iff_mem_feasiblePosteriors hPX hA hα ε M).mpr
      fun u ↦ extremePoints_subset (hM_ext u)
  refine ⟨M, hM_feas, hM_ext, le_antisymm ?_ ?_⟩
  · exact chiSqInfo_le_optimalChiSqUtility hPY M hM_feas
  · exact hM₀_opt ▸ h_obj_split.trans hM_obj

end GeneralLeakageTheorem2

/-! ### 4. Proposition 4: Null-space decomposition & perfect privacy -/

section NullSpaceDecomposition

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The $X$-space posterior perturbation $\Delta_u = A(q_u - P_Y)$ from Proposition 4. -/
def nullSpaceDelta (A : Matrix X Y ℝ) (P_Y q : Y → ℝ) : X → ℝ :=
  A *ᵥ (q - P_Y)

/-- The null-space residual $z_u = q_u - P_Y - A^\dagger \Delta_u \in \mathrm{null}(A)$ from
Proposition 4 (`\eqref{null-decomposition}`), using the canonical Moore–Penrose pseudoinverse
`Matrix.pinv`. -/
noncomputable def nullSpaceResidual (A : Matrix X Y ℝ) (P_Y q : Y → ℝ) : Y → ℝ :=
  q - P_Y - A.pinv *ᵥ nullSpaceDelta A P_Y q

/-- **Proposition 4 (`\label{prop:null-space}`, Decomposition `\eqref{null-decomposition}`)**:
every posterior $q$ decomposes as $q = P_Y + A^\dagger \Delta + z$ with $\Delta = A(q - P_Y)$ and
$z \in \mathrm{null}(A)$ ($A z = 0$). -/
theorem prop_null_space_decomposition (A : Matrix X Y ℝ) (P_Y q : Y → ℝ) :
    q = P_Y + A.pinv *ᵥ nullSpaceDelta A P_Y q + nullSpaceResidual A P_Y q ∧
      A *ᵥ nullSpaceResidual A P_Y q = 0 := by
  refine ⟨by ext y; simp only [nullSpaceResidual, Pi.add_apply, Pi.sub_apply]; ring, ?_⟩
  dsimp [nullSpaceResidual, nullSpaceDelta]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self,
    sub_self]

/-- **Proposition 4 (`\label{prop:null-space}`, Exact utility formula `\eqref{null-utility}`)**:
$\chi^2(q \Vert P_Y) = \|D_Y^{-1/2}(A^\dagger \Delta + z)\|_2^2$. -/
theorem prop_null_space_utility [DecidableEq Y] {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    (A : Matrix X Y ℝ) (q : Y → ℝ) :
    chiSqVec q P_Y = ‖WithLp.toLp 2
      (diagInvSqrt P_Y *ᵥ (A.pinv *ᵥ nullSpaceDelta A P_Y q + nullSpaceResidual A P_Y q))‖ ^ 2 := by
  rw [chiSqVec_eq_norm_sq hPY q]
  have hsum : A.pinv *ᵥ nullSpaceDelta A P_Y q + nullSpaceResidual A P_Y q = q - P_Y := by
    ext y; simp only [nullSpaceResidual, Pi.add_apply, Pi.sub_apply]; ring
  rw [hsum]

/-- Equiprobable binary mechanism on `Fin 2` with posteriors $q_0 = P_Y + t z$ and
$q_1 = P_Y - t z$ along a zero-sum direction $z$ ($\bm{1}^T z = 0$, Proposition 4 proof,
lines 1135–1136). -/
noncomputable def nullSpaceBinaryMixture {P_Y : Y → ℝ} (hPY : IsProbDist P_Y)
    {z : Y → ℝ} (hz_sum : ∑ y, z y = 0) {t : ℝ}
    (h_pos : ∀ y, 0 ≤ P_Y y + t * z y) (h_neg : ∀ y, 0 ≤ P_Y y - t * z y) :
    PosteriorMixture Y (Fin 2) P_Y where
  p := fun _ ↦ 1 / 2
  q := fun i y ↦ if i = 0 then P_Y y + t * z y else P_Y y - t * z y
  p_prob := ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  q_prob := fun i ↦ by
    fin_cases i
    · refine ⟨fun y ↦ by simpa using h_pos y, ?_⟩
      change ∑ y, (P_Y y + t * z y) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hPY.2, hz_sum, mul_zero, add_zero]
    · refine ⟨fun y ↦ by simpa using h_neg y, ?_⟩
      change ∑ y, (P_Y y - t * z y) = 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hPY.2, hz_sum, mul_zero, sub_zero]
  barycenter := fun y ↦ by
    rw [Fin.sum_univ_two]
    change 1 / 2 * (P_Y y + t * z y) + 1 / 2 * (P_Y y - t * z y) = P_Y y; ring

/-- **Proposition 4 (`\label{prop:null-space}`, Positive utility at perfect privacy)**:
if $z \in \mathrm{null}(A)$ is nonzero with $\bm{1}^T z = 0$ and $P_Y \pm t z \ge 0$ for some
$t > 0$, then the equiprobable binary mechanism `nullSpaceBinaryMixture` achieves perfect privacy
($P_{X|U=u} = P_X$ and $\mathcal{L}^\alpha(X \to u) = 1$ for all $u$) with strictly positive utility
$\chi^2(Y; U) = t^2 \|D_Y^{-1/2} z\|_2^2 > 0$. -/
theorem prop_null_space_perfect_privacy_achievable [DecidableEq Y] {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix X Y ℝ} (hAPY : A *ᵥ P_Y = P_X) {z : Y → ℝ} (hz_ne : z ≠ 0)
    (hz_null : A *ᵥ z = 0) (hz_sum : ∑ y, z y = 0) {t : ℝ} (ht : 0 < t)
    (h_pos : ∀ y, 0 ≤ P_Y y + t * z y) (h_neg : ∀ y, 0 ≤ P_Y y - t * z y) (α : ℝ) :
    let M := nullSpaceBinaryMixture hPY.1 hz_sum h_pos h_neg
    (∀ u, M.posteriorX A u = P_X) ∧
      (∀ u, alphaLift (M.posteriorX A u) P_X α = 1) ∧
      IsAlphaLiftFeasible P_X A α 0 M ∧
      chiSqInfo P_Y M.p M.q = t ^ 2 * ‖WithLp.toLp 2 (diagInvSqrt P_Y *ᵥ z)‖ ^ 2 ∧
      0 < chiSqInfo P_Y M.p M.q := by
  intro M
  have hpost : ∀ u : Fin 2, M.posteriorX A u = P_X := fun u ↦ by
    fin_cases u
    · change A *ᵥ (P_Y + t • z) = P_X
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAPY, hz_null, smul_zero, add_zero]
    · change A *ᵥ (P_Y - t • z) = P_X
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAPY, hz_null, smul_zero, sub_zero]
  have hlift : ∀ u : Fin 2, alphaLift (M.posteriorX A u) P_X α = 1 := fun u ↦ by
    rw [hpost u, alphaLift_self hPX]
  have hfeas : IsAlphaLiftFeasible P_X A α 0 M := fun u ↦ by rw [hlift u, Real.exp_zero]
  have hutil : chiSqInfo P_Y M.p M.q = t ^ 2 * ‖WithLp.toLp 2 (diagInvSqrt P_Y *ᵥ z)‖ ^ 2 := by
    simp only [M, nullSpaceBinaryMixture, chiSqInfo_def, chiSqVec_def]; rw [Fin.sum_univ_two]
    change 1 / 2 * (∑ y, (P_Y y + t * z y - P_Y y) ^ 2 / P_Y y) +
        1 / 2 * (∑ y, (P_Y y - t * z y - P_Y y) ^ 2 / P_Y y) =
      t ^ 2 * ‖WithLp.toLp 2 (diagInvSqrt P_Y *ᵥ z)‖ ^ 2
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [WithLp.ofLp_toLp, diagInvSqrt_mulVec, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt (hPY.nonneg y)]; ring
  have hpos_util : 0 < chiSqInfo P_Y M.p M.q := by
    rw [hutil]
    obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hz_ne
    have hvec_ne : WithLp.toLp 2 (diagInvSqrt P_Y *ᵥ z) ≠ 0 := fun h0 ↦ by
      have hy₀_0 : (diagInvSqrt P_Y *ᵥ z) y₀ = 0 := congrFun (congrArg WithLp.ofLp h0) y₀
      rw [diagInvSqrt_mulVec, mul_eq_zero, inv_eq_zero,
        Real.sqrt_eq_zero (hPY.nonneg y₀)] at hy₀_0
      exact hy₀ (hy₀_0.resolve_left (hPY.ne_zero y₀))
    exact mul_pos (sq_pos_of_pos ht) (sq_pos_of_pos (norm_pos_iff.mpr hvec_ne))
  exact ⟨hpost, hlift, hfeas, hutil, hpos_util⟩

/-- For $\alpha > 1$, $\mathcal{L}^\alpha(P \Vert P_X) \le 1$ holds if and only if $P = P_X$. -/
theorem alphaLift_le_one_iff_eq {P P_X : X → ℝ} (hP : IsProbDist P)
    (hPX : IsStrictlyPositiveDist P_X) {α : ℝ} (hα : 1 < α) :
    alphaLift P P_X α ≤ 1 ↔ P = P_X := by
  refine ⟨fun hL ↦ ?_, fun h ↦ by rw [h, alphaLift_self hPX]⟩
  rw [← Real.exp_zero] at hL
  have hrenyi : renyiDivVec α P P_X ≤ 0 := by
    simpa using (alphaLift_le_exp_iff_renyiDivVec_le hP hPX hα 0).mp hL
  have hkl : klDivVec P P_X ≤ 0 := (klDivVec_le_renyiDivVec hP hPX hα).trans hrenyi
  have hl1_sq : (∑ x, |P x - P_X x|) ^ 2 ≤ 0 :=
    (sq_l1_sub_le_two_mul_klDivVec hP hPX).trans (by linarith)
  have hl1_zero : ∑ x, |P x - P_X x| = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hl1_sq (sq_nonneg _))
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ abs_nonneg (P x - P_X x)).mp hl1_zero
  ext x; exact sub_eq_zero.mp (abs_eq_zero.mp (hterm x (Finset.mem_univ x)))

/-- **Proposition 4 (`\label{prop:null-space}`, Necessary and sufficient condition for positive
utility at perfect privacy, line 1146)**:
under strictly positive priors $P_X, P_Y$ with $A P_Y = P_X$ and $\alpha > 1$, positive optimal
$\chi^2$-utility at perfect privacy ($\epsilon = 0$) is achievable if and only if
$\mathrm{null}(A) \neq \{0\}$. -/
theorem exists_positive_utility_perfect_privacy_iff_null_ne_zero {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) {P_Y : Y → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix X Y ℝ} (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X)
    {α : ℝ} (hα : 1 < α) :
    0 < optimalChiSqUtility P_X P_Y A 0 α ↔ ∃ z : Y → ℝ, z ≠ 0 ∧ A *ᵥ z = 0 := by
  classical
  refine ⟨fun hpos ↦ ?_, fun ⟨z, hz_ne, hz_null⟩ ↦ ?_⟩
  · obtain ⟨M, hM_feas, hM_opt⟩ :=
      prop_car1_maximum_attained hPX hPY hA hAPY hα (le_refl (0 : ℝ))
    rw [← hM_opt] at hpos
    have hnot_zero : ¬ ∀ u, 0 < M.p u → M.q u = P_Y :=
      fun hall ↦ hpos.ne' ((chiSqInfo_eq_zero_iff hPY M.p_prob).mpr hall)
    push Not at hnot_zero; obtain ⟨u, _, hqu_ne⟩ := hnot_zero
    have hL_le : alphaLift (A *ᵥ M.q u) P_X α ≤ 1 := by
      simpa [PosteriorMixture.posteriorX_def] using hM_feas u
    have hAq_eq : A *ᵥ M.q u = P_X :=
      (alphaLift_le_one_iff_eq (hA.isProbDist_mulVec (M.q_prob u)) hPX hα).mp hL_le
    refine ⟨M.q u - P_Y, sub_ne_zero.mpr hqu_ne, ?_⟩
    rw [Matrix.mulVec_sub, hAq_eq, hAPY, sub_self]
  · obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hz_ne
    have hz_sum : ∑ y, z y = 0 := by rw [← hA.sum_mulVec z, hz_null]; simp
    let B : ℝ := ∑ y, |z y|
    have hB_pos : 0 < B := lt_of_lt_of_le (abs_pos.mpr hy₀)
      (Finset.single_le_sum (fun y _ ↦ abs_nonneg (z y)) (Finset.mem_univ y₀))
    let p_min : ℝ := Finset.univ.inf' ⟨y₀, Finset.mem_univ y₀⟩ P_Y
    have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff _).mpr fun y _ ↦ hPY.pos y
    let t : ℝ := p_min / B
    have ht_pos : 0 < t := div_pos hp_min_pos hB_pos
    have h_abs_le : ∀ y, t * |z y| ≤ P_Y y := fun y ↦ by
      have hz_le_B : |z y| ≤ B :=
        Finset.single_le_sum (fun y' _ ↦ abs_nonneg (z y')) (Finset.mem_univ y)
      calc p_min / B * |z y| ≤ p_min / B * B := mul_le_mul_of_nonneg_left hz_le_B ht_pos.le
        _ = p_min := div_mul_cancel₀ p_min hB_pos.ne'
        _ ≤ P_Y y := Finset.inf'_le P_Y (Finset.mem_univ y)
    have h_pos : ∀ y, 0 ≤ P_Y y + t * z y := fun y ↦ by
      have h1 : -(t * |z y|) ≤ t * z y := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le (z y)) ht_pos.le
      linarith [h_abs_le y]
    have h_neg : ∀ y, 0 ≤ P_Y y - t * z y := fun y ↦ by
      have h1 : t * z y ≤ t * |z y| := mul_le_mul_of_nonneg_left (le_abs_self (z y)) ht_pos.le
      linarith [h_abs_le y]
    have hach := prop_null_space_perfect_privacy_achievable hPX hPY hAPY hz_ne hz_null hz_sum
      ht_pos h_pos h_neg α
    let M := nullSpaceBinaryMixture hPY.1 hz_sum h_pos h_neg
    exact hach.2.2.2.2.trans_le (prop_car1_cardinality_bound hPY M hach.2.2.1).2

end NullSpaceDecomposition

end Papers.arxiv_2610_13685
