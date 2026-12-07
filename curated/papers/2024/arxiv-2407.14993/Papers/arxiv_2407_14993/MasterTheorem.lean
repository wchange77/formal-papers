module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14993.Reduction
public import Papers.arxiv_2407_14993.Smoothness

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.Variance

/-!
# Master Theorem for Regression-Type Minimax Lower Bounds

Abstract minimax lower-bound framework for regression-type observation models with additive
independent noise (`arXiv:2407.14993v1`, Appendix B.2): supremum seminorm `supNorm`, localized
observation quantities `psiMax`/`psiMaxOn` and `chiCount`/`chiCountOn`, inner ball packings
`HasInnerBallPacking` on `scaledCube` and `unitCube`, the probabilistic master theorem
(pointwise, supremum, and $L^p$ losses) with sharpness counterexample
`not_master_pointwise_of_chiCountAlt`, and the deterministic master theorem (`≥ 1 / 2` over all
estimators, `= 1` over constant estimators, and Gaussian counterexample).

## Main declarations

- `supNorm`, `psiMax`, `psiMaxOn`, `chiCount`, `chiCountOn`, `chiCountAlt`.
- `HasInnerBallPacking`, `hasInnerBallPacking_scaledCube`, `hasInnerBallPacking_unitCube`.
- `master_pointwise_lower_bound`, `master_sup_lower_bound`, `master_lp_lower_bound`,
  `not_master_pointwise_of_chiCountAlt`.
- `master_deterministic_pointwise`, `master_deterministic_pointwise_const_eq_one`,
  `master_deterministic_sup`, `master_deterministic_sup_const_eq_one`,
  `master_deterministic_lp`, `master_deterministic_lp_const_eq_one`,
  `not_master_deterministic_pointwise_eq_one_gaussian`.

## Source correspondence

From `sec_app_master.tex` (`arXiv:2407.14993v1`):
- Notation A.2(i) (`\label{not:analytical}`, `sec_app_kernel.tex`): `supNorm`.
- Assumption B.5: `psiMax`, `psiMaxOn`, `chiCount`, `chiCountOn`,
  `HasInnerBallPacking`, `hasInnerBallPacking_scaledCube`, `hasInnerBallPacking_unitCube`.
- Theorem B.6:
  `master_pointwise_lower_bound`, `master_sup_lower_bound`, `master_lp_lower_bound`.
- Theorem B.7:
  `master_deterministic_pointwise`, `master_deterministic_sup`, `master_deterministic_lp`.

## Formalization Notes

1. Assumption B.5(ii) (`sec_app_master.tex`, eq. (172)) defines $\chi_n(r)$ using perturbed
   locations $q_k(\theta_{z, r}) \in B(z, r)$, whereas Assumption B.5(i) guarantees
   $u_k(\theta_{z, r}) = u_k(\theta_0)$ only when $q_k(\theta_0) \notin B(z, r)$; moving
   $q_k(\theta_{z, r})$ outside $B(z, r)$ when $q_k(\theta_0) \in B(z, r)$ makes
   `chiCountAlt = 0` and refutes the $1/4$ bound (`not_master_pointwise_of_chiCountAlt`).
   Using $q_k(\theta_0)$ in `chiCount`/`chiCountOn` and closed `Set.Icc ρMinus ρPlus` repairs B.6.
2. In the proof of Theorem B.6(ii) (`sec_app_master.tex`, lines 305 and 337–341), with
   $C_{\mathrm{KL}} := \frac{d_q}{12 \gamma C_{\mathsf{noise}}}$, the bound
   $a_n \geq \exp(-C_{d_q, \gamma} \frac{4\gamma}{d_q})$ evaluates to
   $\left(\frac{d_q}{12 \gamma C_{\mathsf{noise}} C_{\mathsf{pack}}^{\gamma / d_q}}\right)^4$ rather
   than $\left(\frac{12 \gamma C_{\mathsf{noise}}}{d_q C_{\mathsf{pack}}^{\gamma / d_q}}\right)^4$
   (counterexample `not_master_sup_of_printed_conds` in `MasterTheoremErrata.lean`).
3. In Theorem B.7, the minimax tail probability over all
   estimators is $\geq 1/2$ (`master_deterministic_*`) rather than $= 1$
   (`not_master_deterministic_pointwise_eq_one_gaussian`), with $= 1$ over constant estimators.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2407_14993

noncomputable section

/-! ### 1. Supremum seminorm, observation quantities, and inner ball packings -/

section SupNormAndPacking

/-- Supremum norm `|g|_∞ = (⨆ x : α, ‖g x‖ₑ).toReal` of a map `g : α → E`. -/
noncomputable def supNorm {α E : Type*} [SeminormedAddCommGroup E] (g : α → E) : ℝ :=
  (⨆ x : α, ‖g x‖ₑ).toReal

lemma supNorm_def {α E : Type*} [SeminormedAddCommGroup E] (g : α → E) :
    supNorm g = (⨆ x : α, ‖g x‖ₑ).toReal := by rfl

/-- Nonnegativity of `supNorm g`. -/
lemma supNorm_nonneg {α E : Type*} [SeminormedAddCommGroup E] (g : α → E) : 0 ≤ supNorm g :=
  ENNReal.toReal_nonneg

@[simp, grind =]
lemma supNorm_zero {α E : Type*} [SeminormedAddCommGroup E] : supNorm (0 : α → E) = 0 := by
  simp [supNorm_def]

/-- Scalar multiplication law `supNorm (c • g) = |c| * supNorm g`. -/
lemma supNorm_const_smul {α E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (g : α → E) : supNorm (c • g) = |c| * supNorm g := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have h1 : (⨆ x : α, ‖(c • g) x‖ₑ) = ‖c‖ₑ * ⨆ x : α, ‖g x‖ₑ := by
      simp_rw [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
    rw [supNorm_def, supNorm_def, h1, ENNReal.toReal_mul]
    simp [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Pointwise bound `‖g x‖ ≤ supNorm g` when `g` is uniformly bounded in norm. -/
lemma norm_le_supNorm {α E : Type*} [SeminormedAddCommGroup E] {g : α → E}
    (hbdd : ∃ M : ℝ, ∀ y : α, ‖g y‖ ≤ M) (x : α) : ‖g x‖ ≤ supNorm g := by
  rcases hbdd with ⟨M, hM⟩
  have htop : (⨆ y : α, ‖g y‖ₑ) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max M 0))
    (iSup_le fun y ↦ ofReal_norm (g y) ▸ ENNReal.ofReal_le_ofReal ((hM y).trans (le_max_left M 0)))
  rw [supNorm_def, ← ENNReal.ofReal_le_iff_le_toReal htop, ofReal_norm]
  exact le_iSup (fun y : α ↦ ‖g y‖ₑ) x

/-- Upper bound `supNorm g ≤ C` (`0 ≤ C`) for any pointwise norm bound `∀ x, ‖g x‖ ≤ C`. -/
lemma supNorm_le_of_forall_le {α E : Type*} [SeminormedAddCommGroup E] {g : α → E} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x : α, ‖g x‖ ≤ C) : supNorm g ≤ C := by
  have hle : (⨆ x : α, ‖g x‖ₑ) ≤ ENNReal.ofReal C :=
    iSup_le fun x ↦ ofReal_norm (g x) ▸ ENNReal.ofReal_le_ofReal (h x)
  simpa [supNorm_def, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- A continuous map `g` supported inside `Metric.ball 0 1` on `EuclideanSpace ℝ (Fin dq)` is
uniformly bounded and attains `supNorm g` at a point of `Metric.closedBall 0 1`. -/
lemma exists_norm_eq_supNorm_of_support_ball {dq : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {g : EuclideanSpace ℝ (Fin dq) → E} (hg_cont : Continuous g)
    (hg_supp : Function.support g ⊆ Metric.ball 0 1) :
    ∃ w₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin dq)) 1,
      (∀ x, ‖g x‖ ≤ ‖g w₀‖) ∧ supNorm g = ‖g w₀‖ := by
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin dq)) 1
    ).exists_isMaxOn ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hg_cont.norm.continuousOn
  have hbound : ∀ x, ‖g x‖ ≤ ‖g w₀‖ := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall 0 1
    · exact isMaxOn_iff.mp hw₀_max x hx
    · have hx0 : g x = 0 := by
        by_contra hne
        exact hx (Metric.ball_subset_closedBall (hg_supp (Function.mem_support.mpr hne)))
      rw [hx0, norm_zero]; exact norm_nonneg _
  exact ⟨w₀, hw₀_mem, hbound, le_antisymm (supNorm_le_of_forall_le (norm_nonneg _) hbound)
    (norm_le_supNorm ⟨‖g w₀‖, hbound⟩ w₀)⟩

private lemma exists_center_norm_eq_supNorm {dq : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {X : Set (EuclideanSpace ℝ (Fin dq))} {g : EuclideanSpace ℝ (Fin dq) → E}
    (hg_cont : Continuous g) (hg_supp : Function.support g ⊆ Metric.ball 0 1)
    {x₀ : EuclideanSpace ℝ (Fin dq)} (hx₀ : x₀ ∈ X) {r : ℝ} (hr : 0 < r) :
    ∃ z : EuclideanSpace ℝ (Fin dq),
      (Metric.ball z r ∩ X).Nonempty ∧ ‖g (r⁻¹ • (x₀ - z))‖ = supNorm g := by
  obtain ⟨w₀, _, hbound, hsup⟩ := exists_norm_eq_supNorm_of_support_ball hg_cont hg_supp
  rcases eq_or_lt_of_le (norm_nonneg (g w₀)) with h0 | hpos
  · refine ⟨x₀, ⟨x₀, Metric.mem_ball_self hr, hx₀⟩, ?_⟩
    rw [le_antisymm ((hbound _).trans h0.symm.le) (norm_nonneg _), hsup, ← h0]
  · have hw₀_norm : ‖w₀‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using
        hg_supp (Function.mem_support.mpr fun hw ↦ by simp [hw] at hpos)
    refine ⟨x₀ - r • w₀, ⟨x₀, ?_, hx₀⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_self, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
    · rw [sub_sub_self, inv_smul_smul₀ hr.ne', hsup]

private lemma apply_inv_smul_eq_zero_of_notMem_ball {dq : ℕ} {E : Type*} [AddCommMonoid E]
    {g : EuclideanSpace ℝ (Fin dq) → E} (hg_supp : Function.support g ⊆ Metric.ball 0 1)
    {z x : EuclideanSpace ℝ (Fin dq)} {r : ℝ} (hr : 0 < r) (hx : x ∉ Metric.ball z r) :
    g (r⁻¹ • (x - z)) = 0 := by
  have hge : r ≤ ‖x - z‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hout : r⁻¹ • (x - z) ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin dq)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), not_lt]
    exact (one_le_inv_mul₀ hr).mpr hge
  by_contra hne; exact hout (hg_supp (Function.mem_support.mpr hne))

/-- Global maximum observed shift `⨆ z, ⨆ k, ‖u (θAlt z r) k - u θ₀ k‖ₑ` in `ℝ≥0∞`. -/
noncomputable def psiMax {Param : Type*} {n dq du : ℕ}
    (u : Param → Fin n → EuclideanSpace ℝ (Fin du)) (θ₀ : Param)
    (θAlt : EuclideanSpace ℝ (Fin dq) → ℝ → Param) (r : ℝ) : ℝ≥0∞ :=
  ⨆ z : EuclideanSpace ℝ (Fin dq), ⨆ k : Fin n, ‖u (θAlt z r) k - u θ₀ k‖ₑ

lemma psiMax_def {Param : Type*} {n dq du : ℕ} (u : Param → Fin n → EuclideanSpace ℝ (Fin du))
    (θ₀ : Param) (θAlt : EuclideanSpace ℝ (Fin dq) → ℝ → Param) (r : ℝ) :
    psiMax u θ₀ θAlt r = ⨆ z, ⨆ k, ‖u (θAlt z r) k - u θ₀ k‖ₑ := by rfl

/-- Domain-localized maximum observed shift over centers `z` whose `r`-ball meets `X`. -/
noncomputable def psiMaxOn {Param : Type*} {n dq du : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin dq))) (u : Param → Fin n → EuclideanSpace ℝ (Fin du))
    (θ₀ : Param) (θAlt : EuclideanSpace ℝ (Fin dq) → ℝ → Param) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (z : EuclideanSpace ℝ (Fin dq)) (_ : (Metric.ball z r ∩ X).Nonempty),
    ⨆ k : Fin n, ‖u (θAlt z r) k - u θ₀ k‖ₑ

lemma psiMaxOn_def {Param : Type*} {n dq du : ℕ} (X : Set (EuclideanSpace ℝ (Fin dq)))
    (u : Param → Fin n → EuclideanSpace ℝ (Fin du)) (θ₀ : Param)
    (θAlt : EuclideanSpace ℝ (Fin dq) → ℝ → Param) (r : ℝ) :
    psiMaxOn X u θ₀ θAlt r =
      ⨆ (z : EuclideanSpace ℝ (Fin dq)) (_ : (Metric.ball z r ∩ X).Nonempty),
        ⨆ k : Fin n, ‖u (θAlt z r) k - u θ₀ k‖ₑ := by rfl

/-- Monotonicity `psiMaxOn X u θ₀ θAlt r ≤ psiMax u θ₀ θAlt r`. -/
lemma psiMaxOn_le_psiMax {Param : Type*} {n dq du : ℕ} (X : Set (EuclideanSpace ℝ (Fin dq)))
    (u : Param → Fin n → EuclideanSpace ℝ (Fin du)) (θ₀ : Param)
    (θAlt : EuclideanSpace ℝ (Fin dq) → ℝ → Param) (r : ℝ) :
    psiMaxOn X u θ₀ θAlt r ≤ psiMax u θ₀ θAlt r :=
  iSup₂_le fun z _ ↦ le_iSup (fun w ↦ ⨆ k : Fin n, ‖u (θAlt w r) k - u θ₀ k‖ₑ) z

/-- Pointwise norm bound criterion for `psiMaxOn`. -/
lemma psiMaxOn_le_of_forall {Param : Type*} {n dq du : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin dq))} {u : Param → Fin n → EuclideanSpace ℝ (Fin du)}
    {θ₀ : Param} {θAlt : EuclideanSpace ℝ (Fin dq) → ℝ → Param} {r C : ℝ}
    (h : ∀ z, (Metric.ball z r ∩ X).Nonempty → ∀ k : Fin n, ‖u (θAlt z r) k - u θ₀ k‖ ≤ C) :
    psiMaxOn X u θ₀ θAlt r ≤ ENNReal.ofReal C :=
  iSup₂_le fun z hz ↦ iSup_le fun k ↦
    ofReal_norm (u (θAlt z r) k - u θ₀ k) ▸ ENNReal.ofReal_le_ofReal (h z hz k)

/-- Global null-location ball count `⨆ z, #{k | dist (q θ₀ k) z < r}` in `ℝ≥0∞`. -/
noncomputable def chiCount {Param : Type*} {n dq : ℕ}
    (q : Param → Fin n → EuclideanSpace ℝ (Fin dq)) (θ₀ : Param) (r : ℝ) : ℝ≥0∞ :=
  ⨆ z : EuclideanSpace ℝ (Fin dq),
    ((Finset.univ.filter fun k : Fin n ↦ dist (q θ₀ k) z < r).card : ℝ≥0∞)

lemma chiCount_def {Param : Type*} {n dq : ℕ}
    (q : Param → Fin n → EuclideanSpace ℝ (Fin dq)) (θ₀ : Param) (r : ℝ) :
    chiCount q θ₀ r = ⨆ z : EuclideanSpace ℝ (Fin dq),
      ((Finset.univ.filter fun k : Fin n ↦ dist (q θ₀ k) z < r).card : ℝ≥0∞) := by rfl

/-- Domain-localized null-location ball count over centers `z` whose `r`-ball meets `X`. -/
noncomputable def chiCountOn {Param : Type*} {n dq : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin dq))) (q : Param → Fin n → EuclideanSpace ℝ (Fin dq))
    (θ₀ : Param) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (z : EuclideanSpace ℝ (Fin dq)) (_ : (Metric.ball z r ∩ X).Nonempty),
    ((Finset.univ.filter fun k : Fin n ↦ dist (q θ₀ k) z < r).card : ℝ≥0∞)

lemma chiCountOn_def {Param : Type*} {n dq : ℕ} (X : Set (EuclideanSpace ℝ (Fin dq)))
    (q : Param → Fin n → EuclideanSpace ℝ (Fin dq)) (θ₀ : Param) (r : ℝ) :
    chiCountOn X q θ₀ r =
      ⨆ (z : EuclideanSpace ℝ (Fin dq)) (_ : (Metric.ball z r ∩ X).Nonempty),
        ((Finset.univ.filter fun k : Fin n ↦ dist (q θ₀ k) z < r).card : ℝ≥0∞) := by rfl

/-- Monotonicity `chiCountOn X q θ₀ r ≤ chiCount q θ₀ r`. -/
lemma chiCountOn_le_chiCount {Param : Type*} {n dq : ℕ} (X : Set (EuclideanSpace ℝ (Fin dq)))
    (q : Param → Fin n → EuclideanSpace ℝ (Fin dq)) (θ₀ : Param) (r : ℝ) :
    chiCountOn X q θ₀ r ≤ chiCount q θ₀ r :=
  iSup₂_le fun z _ ↦ le_iSup
    (fun w ↦ ((Finset.univ.filter fun k : Fin n ↦ dist (q θ₀ k) w < r).card : ℝ≥0∞)) z

/-- Ball-count bound criterion for `chiCountOn` via `2r`-balls centered in `X`: whenever every
`B(y, 2r)` (`y ∈ X`) contains at most `C` locations `q θ₀ k`, `chiCountOn X q θ₀ r ≤ ofReal C`. -/
lemma chiCountOn_le_of_ball_two_mul {Param : Type*} {n dq : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin dq))} {q : Param → Fin n → EuclideanSpace ℝ (Fin dq)}
    {θ₀ : Param} {r C : ℝ}
    (h : ∀ y ∈ X, ((Finset.univ.filter fun k : Fin n ↦ dist (q θ₀ k) y < 2 * r).card : ℝ) ≤
      C) :
    chiCountOn X q θ₀ r ≤ ENNReal.ofReal C := by
  refine iSup₂_le fun z ⟨y, hy_ball, hyX⟩ ↦ ?_
  have hsub : (Finset.univ.filter fun k : Fin n ↦ dist (q θ₀ k) z < r) ⊆
      Finset.univ.filter fun k : Fin n ↦ dist (q θ₀ k) y < 2 * r := fun k hk ↦ by
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    calc dist (q θ₀ k) y ≤ dist (q θ₀ k) z + dist z y := dist_triangle _ _ _
      _ < r + r := add_lt_add hk.2 (by rw [dist_comm]; exact Metric.mem_ball.mp hy_ball)
      _ = 2 * r := (two_mul r).symm
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal
    ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h y hyX))

/-- Un-repaired alternative-location ball count `⨆ z, #{k | dist (q (θAlt z r) k) z < r}`,
defined to state the sharpness counterexample `not_master_pointwise_of_chiCountAlt`. -/
noncomputable def chiCountAlt {Param : Type*} {n dq : ℕ}
    (q : Param → Fin n → EuclideanSpace ℝ (Fin dq))
    (θAlt : EuclideanSpace ℝ (Fin dq) → ℝ → Param) (r : ℝ) : ℝ≥0∞ :=
  ⨆ z : EuclideanSpace ℝ (Fin dq),
    ((Finset.univ.filter fun k : Fin n ↦ dist (q (θAlt z r) k) z < r).card : ℝ≥0∞)

/-- Inner Euclidean ball-packing condition on `X ⊆ ℝ^{dq}` over radii `r ∈ [ρMinus, ρPlus]`. -/
def HasInnerBallPacking {dq : ℕ} (X : Set (EuclideanSpace ℝ (Fin dq)))
    (Cpack ρMinus ρPlus : ℝ) : Prop :=
  0 < Cpack ∧ ∀ r ∈ Set.Icc ρMinus ρPlus,
    ∃ (η : ℕ) (z : Fin η → EuclideanSpace ℝ (Fin dq)),
      Cpack * r ^ (-(dq : ℝ)) ≤ (η : ℝ) ∧ (∀ j, Metric.ball (z j) r ⊆ X) ∧
      Pairwise fun i j ↦ 2 * r ≤ ‖z i - z j‖

lemma hasInnerBallPacking_def {dq : ℕ} (X : Set (EuclideanSpace ℝ (Fin dq)))
    (Cpack ρMinus ρPlus : ℝ) :
    HasInnerBallPacking X Cpack ρMinus ρPlus = (0 < Cpack ∧ ∀ r ∈ Set.Icc ρMinus ρPlus,
      ∃ (η : ℕ) (z : Fin η → EuclideanSpace ℝ (Fin dq)),
        Cpack * r ^ (-(dq : ℝ)) ≤ (η : ℝ) ∧ (∀ j, Metric.ball (z j) r ⊆ X) ∧
        Pairwise fun i j ↦ 2 * r ≤ ‖z i - z j‖) := by rfl

@[simp, grind =]
lemma hasInnerBallPacking_iff {dq : ℕ} {X : Set (EuclideanSpace ℝ (Fin dq))}
    {Cpack ρMinus ρPlus : ℝ} :
    HasInnerBallPacking X Cpack ρMinus ρPlus ↔ 0 < Cpack ∧ ∀ r ∈ Set.Icc ρMinus ρPlus,
      ∃ (η : ℕ) (z : Fin η → EuclideanSpace ℝ (Fin dq)),
        Cpack * r ^ (-(dq : ℝ)) ≤ (η : ℝ) ∧ (∀ j, Metric.ball (z j) r ⊆ X) ∧
        Pairwise fun i j ↦ 2 * r ≤ ‖z i - z j‖ := by rfl

/-- Positivity of `Cpack` under `HasInnerBallPacking X Cpack ρMinus ρPlus`. -/
lemma HasInnerBallPacking.pos {dq : ℕ} {X : Set (EuclideanSpace ℝ (Fin dq))}
    {Cpack ρMinus ρPlus : ℝ} (h : HasInnerBallPacking X Cpack ρMinus ρPlus) : 0 < Cpack := h.1

/-- Inner ball packing of `scaledCube dq R` (`[0, R]^{dq}`) with `Cpack = (R / 4) ^ dq` for
`0 < R`, `0 < ρMinus`, and `ρPlus ≤ R / 2`. -/
theorem hasInnerBallPacking_scaledCube (dq : ℕ) {R ρMinus ρPlus : ℝ} (hR : 0 < R)
    (hρMinus : 0 < ρMinus) (hρPlus : ρPlus ≤ R / 2) :
    HasInnerBallPacking (scaledCube dq R) ((R / 4) ^ dq) ρMinus ρPlus := by
  refine ⟨by positivity, fun r ⟨hr_lo, hr_hi⟩ ↦ ?_⟩
  have hr : 0 < r := hρMinus.trans_le hr_lo
  have h1_le : 1 ≤ R / (2 * r) := (one_le_div (by positivity)).mpr (by linarith)
  let k : ℕ := ⌊R / (2 * r)⌋₊
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.le_floor (by exact_mod_cast h1_le : ((1 : ℕ) : ℝ) ≤ R / (2 * r))
  have hk_le : (k : ℝ) ≤ R / (2 * r) := Nat.floor_le (by positivity)
  have hk_lt : R / (2 * r) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_ge : R / (4 * r) ≤ (k : ℝ) := by
    have : R / (4 * r) = (R / (2 * r)) / 2 := by ring
    linarith
  let e : Fin (k ^ dq) ≃ (Fin dq → Fin k) := (Fintype.equivFinOfCardEq (by simp)).symm
  let z : Fin (k ^ dq) → EuclideanSpace ℝ (Fin dq) :=
    fun j ↦ WithLp.toLp 2 fun l : Fin dq ↦ (2 * ((e j l).1 : ℝ) + 1) * r
  refine ⟨k ^ dq, z, ?_, ?_, ?_⟩
  · have hpow : (R / 4) ^ dq * r ^ (-(dq : ℝ)) = (R / (4 * r)) ^ dq := by
      rw [Real.rpow_neg hr.le, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]; congr 1; ring
    rw [hpow, Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hk_ge dq
  · intro j x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx; rw [mem_scaledCube_iff]; intro l
    have hc_le : |(x - z j).ofLp l| ≤ ‖x - z j‖ := by
      simpa only [coordProj_apply] using abs_coordProj_le l (x - z j)
    have hl := abs_lt.mp (hc_le.trans_lt hx)
    have hsub_l : (x - z j).ofLp l = x.ofLp l - (2 * ((e j l).1 : ℝ) + 1) * r := rfl
    rw [hsub_l] at hl
    have hjl_nn : (0 : ℝ) ≤ ((e j l).1 : ℝ) := Nat.cast_nonneg _
    have hjl_le : ((e j l).1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (e j l).2
    have hkr : 2 * (k : ℝ) * r ≤ R := by
      have := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ 2 * r)
      rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
    exact ⟨by nlinarith, by nlinarith⟩
  · intro i j hij
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (e.injective.ne hij)
    have h1 : (1 : ℝ) ≤ |((e i l).1 : ℝ) - ((e j l).1 : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with hlt | hgt
      · have hle : ((e i l).1 : ℝ) + 1 ≤ ((e j l).1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hle : ((e j l).1 : ℝ) + 1 ≤ ((e i l).1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hcoord : 2 * r ≤ |(z i - z j).ofLp l| := by
      have heq : (z i - z j).ofLp l = 2 * r * (((e i l).1 : ℝ) - ((e j l).1 : ℝ)) := by
        simp [z]; ring
      rw [heq, abs_mul, abs_of_pos (by positivity)]; nlinarith
    exact hcoord.trans (by simpa only [coordProj_apply] using abs_coordProj_le l (z i - z j))

/-- Inner ball packing of `unitCube dq` (`[0, 1]^{dq}`) with `Cpack = (1 / 4) ^ dq` for
`0 < ρMinus` and `ρPlus ≤ 1 / 2`. -/
theorem hasInnerBallPacking_unitCube (dq : ℕ) {ρMinus ρPlus : ℝ}
    (hρMinus : 0 < ρMinus) (hρPlus : ρPlus ≤ 1 / 2) :
    HasInnerBallPacking (unitCube dq) ((1 / 4) ^ dq) ρMinus ρPlus := by
  rw [unitCube_def]; exact hasInnerBallPacking_scaledCube dq zero_lt_one hρMinus (by linarith)

/-- Monotonicity of minimax risk when restricting from all functions `Y → E` to a nonempty
estimator class `Estim`. -/
lemma le_iInf_estim_of_le_iInf {Y E : Type*} {F : (Y → E) → ℝ} (hF : ∀ f, 0 ≤ F f)
    {Estim : Set (Y → E)} (hEstim : Estim.Nonempty) {c : ℝ} (hc : c ≤ ⨅ f : Y → E, F f) :
    c ≤ ⨅ f : Estim, F f.1 := by
  have : Nonempty Estim := hEstim.to_subtype
  exact le_ciInf fun f ↦ hc.trans (ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact hF g⟩ f.1)

end SupNormAndPacking

/-! ### 2. Probabilistic master theorem (pointwise, supremum, and $L^p$ losses) -/

section ProbabilisticMaster

private lemma radius_props_of_rpow {ρMinus ρPlus γ B : ℝ} (ζ : ℝ)
    (hρMinus : 0 < ρMinus) (hρPlus : 0 < ρPlus) (hγ : 0 < γ) (hB : 0 < B)
    (hlo : B ≤ ρMinus ^ (-γ)) (hhi : ρPlus ^ (-γ) ≤ B) :
    0 < B ^ (-(1 / γ)) ∧ B ^ (-(1 / γ)) ∈ Set.Icc ρMinus ρPlus ∧
      (B ^ (-(1 / γ))) ^ γ = B⁻¹ ∧ (B ^ (-(1 / γ))) ^ ζ = B ^ (-(ζ / γ)) := by
  have hexp : -(1 / γ) ≤ 0 := neg_nonpos.mpr (by positivity)
  have h1 := Real.rpow_le_rpow_of_nonpos hB hlo hexp
  have h2 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hρPlus (-γ)) hhi hexp
  rw [← Real.rpow_mul hρMinus.le, show (-γ) * -(1 / γ) = 1 by field_simp [hγ.ne'],
    Real.rpow_one] at h1
  rw [← Real.rpow_mul hρPlus.le, show (-γ) * -(1 / γ) = 1 by field_simp [hγ.ne'],
    Real.rpow_one] at h2
  refine ⟨Real.rpow_pos_of_pos hB _, ⟨h1, h2⟩, ?_, ?_⟩
  · rw [← Real.rpow_mul hB.le, show -(1 / γ) * γ = -1 by field_simp [hγ.ne'], Real.rpow_neg_one]
  · rw [← Real.rpow_mul hB.le, show -(1 / γ) * ζ = -(ζ / γ) by ring]

private lemma sum_norm_sq_obs_le {Param : Type*} {n dq du : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin dq))} {q : Param → Fin n → EuclideanSpace ℝ (Fin dq)}
    {u : Param → Fin n → EuclideanSpace ℝ (Fin du)} {θ₀ : Param}
    {θAlt : EuclideanSpace ℝ (Fin dq) → ℝ → Param} {r B : ℝ} (hB : 0 ≤ B)
    {z : EuclideanSpace ℝ (Fin dq)} (hz : (Metric.ball z r ∩ X).Nonempty)
    (hu_loc : ∀ k : Fin n, q θ₀ k ∉ Metric.ball z r → u (θAlt z r) k = u θ₀ k)
    (hobs : psiMaxOn X u θ₀ θAlt r ^ 2 * chiCountOn X q θ₀ r ≤ ENNReal.ofReal B) :
    ∑ k : Fin n, ‖u (θAlt z r) k - u θ₀ k‖ ^ 2 ≤ B := by
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ dist (q θ₀ k) z < r
  refine (ENNReal.ofReal_le_ofReal_iff hB).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  have hterm : ∀ k : Fin n, ENNReal.ofReal (‖u (θAlt z r) k - u θ₀ k‖ ^ 2) =
      ‖u (θAlt z r) k - u θ₀ k‖ₑ ^ 2 := fun k ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hterm]
  rw [(Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ by
    have hk' : q θ₀ k ∉ Metric.ball z r := by simpa [S, Metric.mem_ball] using hk
    simp [hu_loc k hk']).symm]
  have hpsi_le : ∀ k ∈ S, ‖u (θAlt z r) k - u θ₀ k‖ₑ ^ 2 ≤ psiMaxOn X u θ₀ θAlt r ^ 2 :=
    fun k _ ↦ pow_le_pow_left' (psiMaxOn_def X u θ₀ θAlt r ▸
      (le_iSup (fun i : Fin n ↦ ‖u (θAlt z r) i - u θ₀ i‖ₑ) k).trans
        (le_iSup₂ (f := fun w (_ : (Metric.ball w r ∩ X).Nonempty) ↦
          ⨆ i : Fin n, ‖u (θAlt w r) i - u θ₀ i‖ₑ) z hz)) 2
  have hchi_le : (S.card : ℝ≥0∞) ≤ chiCountOn X q θ₀ r := chiCountOn_def X q θ₀ r ▸
    le_iSup₂ (f := fun w (_ : (Metric.ball w r ∩ X).Nonempty) ↦
      ((Finset.univ.filter fun i : Fin n ↦ dist (q θ₀ i) w < r).card : ℝ≥0∞)) z hz
  calc ∑ k ∈ S, ‖u (θAlt z r) k - u θ₀ k‖ₑ ^ 2
      ≤ ∑ _k ∈ S, psiMaxOn X u θ₀ θAlt r ^ 2 := Finset.sum_le_sum hpsi_le
    _ = psiMaxOn X u θ₀ θAlt r ^ 2 * (S.card : ℝ≥0∞) := by simp [mul_comm]
    _ ≤ psiMaxOn X u θ₀ θAlt r ^ 2 * chiCountOn X q θ₀ r := by gcongr
    _ ≤ ENNReal.ofReal B := hobs

/-- **Pointwise master lower bound**: under localized single-bump alternatives and the quadratic
observation bound `psiMaxOn X u θ₀ θAlt r ^ 2 * chiCountOn X q θ₀ r ≤ ENNReal.ofReal (a_n * r ^ γ)`
on `Set.Icc ρMinus ρPlus`, every point `x₀ ∈ X` has minimax pointwise estimation error at least
`(1 / 2) * supNorm g * (2 * Cnoise * a_n) ^ (-(ζ / γ))` with probability at least `1 / 4`. -/
theorem master_pointwise_lower_bound {Param : Type*} {n dq du df : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin dq))} {Θ : Set Param}
    {q : Param → Fin n → EuclideanSpace ℝ (Fin dq)}
    {u : Param → Fin n → EuclideanSpace ℝ (Fin du)}
    {fTarget : Param → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    {P : Measure (EuclideanSpace ℝ (Fin du))} [IsProbabilityMeasure P] {Cnoise : ℝ}
    (hNoise : HasNoiseKLBound P Cnoise)
    {g : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)} (hg_cont : Continuous g)
    (hg_supp : Function.support g ⊆ Metric.ball 0 1) {v₀ : EuclideanSpace ℝ (Fin df)}
    {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ) (hf₀ : ∀ x ∈ X, fTarget θ₀ x = v₀)
    {ζ ρMinus ρPlus : ℝ} (hρMinus : 0 < ρMinus) (hρPlus : 0 < ρPlus)
    {θAlt : EuclideanSpace ℝ (Fin dq) → ℝ → Param}
    (hθAlt_mem : ∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ X).Nonempty → θAlt z r ∈ Θ)
    (hfAlt : ∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ X).Nonempty →
      ∀ x ∈ X, fTarget (θAlt z r) x = r ^ ζ • g (r⁻¹ • (x - z)) + v₀)
    (hu_loc : ∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ X).Nonempty →
      ∀ k : Fin n, q θ₀ k ∉ Metric.ball z r → u (θAlt z r) k = u θ₀ k)
    {a_n γ : ℝ} (ha_n : 0 < a_n) (hγ : 0 < γ)
    (hobs : ∀ r ∈ Set.Icc ρMinus ρPlus,
      psiMaxOn X u θ₀ θAlt r ^ 2 * chiCountOn X q θ₀ r ≤ ENNReal.ofReal (a_n * r ^ γ))
    (hr_lo : 2 * Cnoise * a_n ≤ ρMinus ^ (-γ)) (hr_hi : ρPlus ^ (-γ) ≤ 2 * Cnoise * a_n)
    {x₀ : EuclideanSpace ℝ (Fin dq)} (hx₀ : x₀ ∈ X) :
    (1 / 4 : ℝ) ≤
      ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin du)) →
          (EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)),
        ⨆ θ : Θ, (obsLaw (u θ.1) P).real
          {y | ENNReal.ofReal ((1 / 2 : ℝ) * supNorm g * (2 * Cnoise * a_n) ^ (-(ζ / γ))) ≤
            pointwiseLoss x₀ (fHat y) (fTarget θ.1)} := by
  have hCnoise : 0 < Cnoise := hNoise.pos
  obtain ⟨hr_n_pos, hr_mem, hr_γ, hr_ζ⟩ :=
    radius_props_of_rpow ζ hρMinus hρPlus hγ (by positivity) hr_lo hr_hi
  set r_n : ℝ := (2 * Cnoise * a_n) ^ (-(1 / γ))
  obtain ⟨z, hz_inter, hz_norm⟩ := exists_center_norm_eq_supNorm hg_cont hg_supp hx₀ hr_n_pos
  have hkl : klDiv (obsLaw (u (θAlt z r_n)) P) (obsLaw (u θ₀) P) ≤ ENNReal.ofReal (1 / 2) := by
    refine (klDiv_obsLaw_le hNoise _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    calc Cnoise * ∑ k : Fin n, ‖u (θAlt z r_n) k - u θ₀ k‖ ^ 2
        ≤ Cnoise * (a_n * r_n ^ γ) := mul_le_mul_of_nonneg_left
          (sum_norm_sq_obs_le (by positivity) hz_inter (hu_loc r_n hr_mem z hz_inter)
            (hobs r_n hr_mem)) hCnoise.le
      _ = 1 / 2 := by rw [hr_γ]; field_simp [hCnoise.ne', ha_n.ne']
  set d₀ : ℝ := supNorm g * (2 * Cnoise * a_n) ^ (-(ζ / γ))
  have hd₀ : 0 ≤ d₀ := mul_nonneg (supNorm_nonneg g) (Real.rpow_nonneg (by positivity) _)
  have hsep : ENNReal.ofReal d₀ ≤ pointwiseLoss x₀ (fTarget θ₀) (fTarget (θAlt z r_n)) := by
    rw [pointwiseLoss_comm, pointwiseLoss_eq_ofReal_norm,
      hfAlt r_n hr_mem z hz_inter x₀ hx₀, hf₀ x₀ hx₀, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_n_pos ζ), hz_norm, hr_ζ, mul_comm]
  rw [show (1 / 2 : ℝ) * supNorm g * (2 * Cnoise * a_n) ^ (-(ζ / γ)) = d₀ / 2 by dsimp [d₀]; ring]
  exact reduction_two_hypotheses (P := fun θ ↦ obsLaw (u θ) P)
    (pointwiseLoss_comm x₀) (pointwiseLoss_triangle x₀)
    (fun θ _ ↦ instIsProbabilityMeasureObsLaw (u θ) P) fTarget hθ₀
    (hθAlt_mem r_n hr_mem z hz_inter) hkl hd₀ hsep

private lemma half_log_lt_sub_log_log {x : ℝ} (hx : 1 < x) :
    (1 / 2 : ℝ) * Real.log x < Real.log x - Real.log (Real.log x) := by
  set t : ℝ := Real.log x / 2
  have ht : 0 < t := half_pos (Real.log_pos hx)
  have hquad : 2 * t < Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
    nlinarith [sq_nonneg (t - 1)]
  have hlog_lt : Real.log (Real.log x) < t := by
    rw [← Real.log_exp t, show Real.log x = 2 * t by dsimp [t]; ring]
    exact Real.log_lt_log (by positivity) hquad
  dsimp [t] at hlog_lt; linarith

/-- **Supremum-loss master lower bound**: under inner ball packing `HasInnerBallPacking` and
`max 2 (((dq : ℝ) / (12 * γ * Cnoise * Cpack ^ (γ / (dq : ℝ)))) ^ 4) ≤ a_n`, the minimax
supremum estimation error on `X` is at least
`(1 / 2) * supNorm g * ((12 * γ * Cnoise / dq) * a_n * (Real.log a_n)⁻¹) ^ (-(ζ / γ))` with
probability at least `1 / 4`. -/
theorem master_sup_lower_bound {Param : Type*} {n dq du df : ℕ} (hdq : 0 < dq)
    {X : Set (EuclideanSpace ℝ (Fin dq))} {Θ : Set Param}
    {q : Param → Fin n → EuclideanSpace ℝ (Fin dq)}
    {u : Param → Fin n → EuclideanSpace ℝ (Fin du)}
    {fTarget : Param → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    {P : Measure (EuclideanSpace ℝ (Fin du))} [IsProbabilityMeasure P] {Cnoise : ℝ}
    (hNoise : HasNoiseKLBound P Cnoise)
    {g : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)} (hg_cont : Continuous g)
    (hg_supp : Function.support g ⊆ Metric.ball 0 1) {v₀ : EuclideanSpace ℝ (Fin df)}
    {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ) (hf₀ : ∀ x ∈ X, fTarget θ₀ x = v₀)
    {ζ ρMinus ρPlus Cpack : ℝ} (hρMinus : 0 < ρMinus) (hρPlus : 0 < ρPlus)
    {θAlt : EuclideanSpace ℝ (Fin dq) → ℝ → Param}
    (hθAlt_mem : ∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ X).Nonempty → θAlt z r ∈ Θ)
    (hfAlt : ∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ X).Nonempty →
      ∀ x ∈ X, fTarget (θAlt z r) x = r ^ ζ • g (r⁻¹ • (x - z)) + v₀)
    (hu_loc : ∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ X).Nonempty →
      ∀ k : Fin n, q θ₀ k ∉ Metric.ball z r → u (θAlt z r) k = u θ₀ k)
    {a_n γ : ℝ} (hγ : 0 < γ)
    (hobs : ∀ r ∈ Set.Icc ρMinus ρPlus,
      psiMaxOn X u θ₀ θAlt r ^ 2 * chiCountOn X q θ₀ r ≤ ENNReal.ofReal (a_n * r ^ γ))
    (hPack : HasInnerBallPacking X Cpack ρMinus ρPlus)
    (ha_max : max 2 (((dq : ℝ) / (12 * γ * Cnoise * Cpack ^ (γ / (dq : ℝ)))) ^ 4) ≤ a_n)
    (hr_lo : (12 * γ * Cnoise / (dq : ℝ)) * a_n * (Real.log a_n)⁻¹ ≤ ρMinus ^ (-γ))
    (hr_hi : ρPlus ^ (-γ) ≤ (12 * γ * Cnoise / (dq : ℝ)) * a_n * (Real.log a_n)⁻¹) :
    (1 / 4 : ℝ) ≤
      ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin du)) →
          (EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)),
        ⨆ θ : Θ, (obsLaw (u θ.1) P).real
          {y | ENNReal.ofReal ((1 / 2 : ℝ) * supNorm g *
              ((12 * γ * Cnoise / (dq : ℝ)) * a_n * (Real.log a_n)⁻¹) ^ (-(ζ / γ))) ≤
            supLoss X (fHat y) (fTarget θ.1)} := by
  have hCnoise : 0 < Cnoise := hNoise.pos
  have hdq_pos : (0 : ℝ) < dq := Nat.cast_pos.mpr hdq
  have hCpack : 0 < Cpack := hPack.pos
  have ha1 : 1 < a_n := by linarith [(le_max_left _ _).trans ha_max]
  have ha_pos : 0 < a_n := by linarith
  have hloga_pos : 0 < Real.log a_n := Real.log_pos ha1
  set C₁ : ℝ := 12 * γ * Cnoise / (dq : ℝ)
  have hC₁_pos : 0 < C₁ := by positivity
  set B : ℝ := C₁ * a_n * (Real.log a_n)⁻¹
  have hB_pos : 0 < B := by positivity
  obtain ⟨hr_n_pos, hr_mem, hr_γ, hr_ζ⟩ :=
    radius_props_of_rpow ζ hρMinus hρPlus hγ hB_pos hr_lo hr_hi
  set r_n : ℝ := B ^ (-(1 / γ))
  obtain ⟨η, z, hη_ge, hball_sub, hsep_z⟩ := hPack.2 r_n hr_mem
  have hz_inter : ∀ j : Fin η, (Metric.ball (z j) r_n ∩ X).Nonempty :=
    fun j ↦ ⟨z j, Metric.mem_ball_self hr_n_pos, hball_sub j (Metric.mem_ball_self hr_n_pos)⟩
  have hlog_pack : ((dq : ℝ) / (4 * γ)) * Real.log a_n < Real.log (Cpack * r_n ^ (-(dq : ℝ))) := by
    have ha0 : ((C₁ * Cpack ^ (γ / (dq : ℝ)))⁻¹) ^ 4 ≤ a_n := by
      convert (le_max_right _ _).trans ha_max using 2
      dsimp [C₁]; field_simp [hdq_pos.ne', hγ.ne', hCnoise.ne']
    have hlog_a0 := Real.log_le_log (by positivity) ha0
    rw [Real.log_pow, Real.log_inv, Real.log_mul hC₁_pos.ne' (by positivity),
      Real.log_rpow hCpack] at hlog_a0
    have hC_ge : -(((dq : ℝ) / (4 * γ)) * Real.log a_n) ≤
        Real.log Cpack + ((dq : ℝ) / γ) * Real.log C₁ := by
      have hmul := mul_le_mul_of_nonneg_left hlog_a0 (by positivity : 0 ≤ (dq : ℝ) / (4 * γ))
      have hsimp : ((dq : ℝ) / (4 * γ)) *
          ((4 : ℕ) * -(Real.log C₁ + γ / (dq : ℝ) * Real.log Cpack)) =
          -(Real.log Cpack + ((dq : ℝ) / γ) * Real.log C₁) := by
        push_cast; field_simp [hdq_pos.ne', hγ.ne']; ring
      rw [hsimp] at hmul; linarith
    have hr_pow : r_n ^ (-(dq : ℝ)) = B ^ ((dq : ℝ) / γ) := by
      dsimp [r_n]; rw [← Real.rpow_mul hB_pos.le, show -(1 / γ) * -(dq : ℝ) = (dq : ℝ) / γ by ring]
    rw [hr_pow, Real.log_mul hCpack.ne' (by positivity), Real.log_rpow hB_pos]
    have hlogB : Real.log B = Real.log C₁ + (Real.log a_n - Real.log (Real.log a_n)) := by
      dsimp [B]; rw [Real.log_mul (mul_pos hC₁_pos ha_pos).ne' (inv_pos.mpr hloga_pos).ne',
        Real.log_mul hC₁_pos.ne' ha_pos.ne', Real.log_inv]; ring
    rw [hlogB, mul_add ((dq : ℝ) / γ)]
    have hlt_mul := mul_lt_mul_of_pos_left (half_log_lt_sub_log_log ha1)
      (by positivity : 0 < (dq : ℝ) / γ)
    have hhalf_eq : ((dq : ℝ) / γ) * ((1 / 2 : ℝ) * Real.log a_n) =
        2 * (((dq : ℝ) / (4 * γ)) * Real.log a_n) := by ring
    linarith [hlt_mul, hhalf_eq]
  have hpack_gt_one : 1 < Cpack * r_n ^ (-(dq : ℝ)) := by
    rw [← Real.exp_zero, ← Real.exp_log (by positivity : 0 < Cpack * r_n ^ (-(dq : ℝ)))]
    exact Real.exp_lt_exp.mpr (lt_trans (by positivity) hlog_pack)
  have hη_two : 2 ≤ η := by
    have hlt : 1 < η := by exact_mod_cast hpack_gt_one.trans_le hη_ge
    omega
  have hlog_η : ((dq : ℝ) / (4 * γ)) * Real.log a_n ≤ Real.log (η : ℝ) :=
    hlog_pack.le.trans (Real.log_le_log (by positivity) hη_ge)
  let θFam : Fin (η + 1) → Param := Fin.cases θ₀ (fun j ↦ θAlt (z j) r_n)
  have hkl_each : ∀ j : Fin η,
      (klDiv (obsLaw (u (θFam j.succ)) P) (obsLaw (u (θFam 0)) P)).toReal ≤
        (1 / 3 : ℝ) * Real.log (η : ℝ) := fun j ↦ by
    calc (klDiv (obsLaw (u (θAlt (z j) r_n)) P) (obsLaw (u θ₀) P)).toReal
        ≤ Cnoise * ∑ k : Fin n, ‖u (θAlt (z j) r_n) k - u θ₀ k‖ ^ 2 :=
          toReal_klDiv_obsLaw_le hNoise _ _
      _ ≤ Cnoise * (a_n * r_n ^ γ) := mul_le_mul_of_nonneg_left
          (sum_norm_sq_obs_le (by positivity) (hz_inter j)
            (hu_loc r_n hr_mem (z j) (hz_inter j)) (hobs r_n hr_mem)) hCnoise.le
      _ = (1 / 3 : ℝ) * (((dq : ℝ) / (4 * γ)) * Real.log a_n) := by
          rw [hr_γ]; dsimp [B, C₁]
          field_simp [hdq_pos.ne', hγ.ne', hCnoise.ne', ha_pos.ne', hloga_pos.ne']; ring
      _ ≤ (1 / 3 : ℝ) * Real.log (η : ℝ) := by linarith
  have hkl_avg : (∑ j : Fin η,
      (klDiv (obsLaw (u (θFam j.succ)) P) (obsLaw (u (θFam 0)) P)).toReal) / (η : ℝ) ≤
        (1 / 3 : ℝ) * Real.log η := by
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < η))]
    exact (Finset.sum_le_sum fun j _ ↦ hkl_each j).trans_eq (by simp [mul_comm])
  set d₀ : ℝ := supNorm g * B ^ (-(ζ / γ))
  have hd₀ : 0 ≤ d₀ := mul_nonneg (supNorm_nonneg g) (Real.rpow_nonneg hB_pos.le _)
  have hone_bump : ∀ (m : Fin η) (θ' : Param),
      (∀ x ∈ Metric.ball (z m) r_n, fTarget θ' x = v₀) →
      ENNReal.ofReal d₀ ≤ supLoss X (fTarget (θAlt (z m) r_n)) (fTarget θ') := by
    intro m θ' hθ'_vanish
    rcases eq_or_lt_of_le (supNorm_nonneg g) with hg0 | hg_pos
    · simp [d₀, ← hg0]
    · obtain ⟨w₀, _, _, hsup⟩ := exists_norm_eq_supNorm_of_support_ball hg_cont hg_supp
      have hw₀_pos : 0 < ‖g w₀‖ := hsup ▸ hg_pos
      have hw₀_norm : ‖w₀‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using
          hg_supp (Function.mem_support.mpr fun hw ↦ by simp [hw] at hw₀_pos)
      let xStar : EuclideanSpace ℝ (Fin dq) := z m + r_n • w₀
      have hx_ball : xStar ∈ Metric.ball (z m) r_n := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr_n_pos]; nlinarith
      rw [supLoss_def]
      refine le_trans ?_ (le_biSup (fun x ↦ edist (fTarget (θAlt (z m) r_n) x) (fTarget θ' x))
        (hball_sub m hx_ball))
      rw [edist_dist, dist_eq_norm, hfAlt r_n hr_mem (z m) (hz_inter m) xStar (hball_sub m hx_ball),
        hθ'_vanish xStar hx_ball, add_sub_cancel_right]
      have harg : r_n⁻¹ • (xStar - z m) = w₀ := by
        dsimp [xStar]; rw [add_sub_cancel_left, inv_smul_smul₀ hr_n_pos.ne']
      rw [harg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_n_pos ζ),
        ← hsup, hr_ζ, mul_comm]
  have hsep : ∀ j k : Fin (η + 1), j ≠ k →
      ENNReal.ofReal d₀ ≤ supLoss X (fTarget (θFam j)) (fTarget (θFam k)) := by
    intro j k hjk
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m₂, rfl⟩
    · exact absurd rfl hjk
    · rw [supLoss_comm]; exact hone_bump m₂ θ₀ fun x hx ↦ hf₀ x (hball_sub m₂ hx)
    · exact hone_bump m₁ θ₀ fun x hx ↦ hf₀ x (hball_sub m₁ hx)
    · have hm_ne : m₁ ≠ m₂ := fun h ↦ hjk (congrArg Fin.succ h)
      refine hone_bump m₁ (θAlt (z m₂) r_n) fun x hx ↦ ?_
      rw [hfAlt r_n hr_mem (z m₂) (hz_inter m₂) x (hball_sub m₁ hx)]
      have hx_not : x ∉ Metric.ball (z m₂) r_n := by
        rw [Metric.mem_ball, dist_eq_norm, not_lt]
        have hxm₁ : ‖x - z m₁‖ < r_n := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have htri := norm_add_le (z m₁ - x) (x - z m₂)
        rw [sub_add_sub_cancel, norm_sub_rev (z m₁) x] at htri; linarith [hsep_z hm_ne]
      rw [apply_inv_smul_eq_zero_of_notMem_ball hg_supp hr_n_pos hx_not, smul_zero, zero_add]
  rw [show (1 / 2 : ℝ) * supNorm g * B ^ (-(ζ / γ)) = d₀ / 2 by dsimp [d₀]; ring]
  exact reduction_many_hypotheses (P := fun θ ↦ obsLaw (u θ) P)
    (supLoss_comm X) (supLoss_triangle X) (fun θ _ ↦ instIsProbabilityMeasureObsLaw (u θ) P)
    fTarget hη_two (Fin.cases hθ₀ fun m ↦ hθAlt_mem r_n hr_mem (z m) (hz_inter m))
    (fun j ↦ klDiv_obsLaw_ne_top hNoise _ _) hkl_avg hd₀ hsep

private lemma lintegral_scaled_ball_eq {dq df : ℕ}
    {g : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)} (hg_cont : Continuous g)
    (hg_supp : Function.support g ⊆ Metric.ball 0 1) (z : EuclideanSpace ℝ (Fin dq))
    {r ζ p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    ∫⁻ x in Metric.ball z r, ‖r ^ ζ • g (r⁻¹ • (x - z))‖ₑ ^ p ∂volume =
      ENNReal.ofReal (r ^ (ζ * p + (dq : ℝ))) * ∫⁻ w, ‖g w‖ₑ ^ p ∂volume := by
  have hfull : ∫⁻ x in Metric.ball z r, ‖r ^ ζ • g (r⁻¹ • (x - z))‖ₑ ^ p ∂volume =
      ∫⁻ x, ‖r ^ ζ • g (r⁻¹ • (x - z))‖ₑ ^ p ∂volume := by
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]; congr 1; ext x
    by_cases hx : x ∈ Metric.ball z r
    · simp [hx]
    · simp [hx, apply_inv_smul_eq_zero_of_notMem_ball hg_supp hr hx, ENNReal.zero_rpow_of_pos hp]
  rw [hfull, lintegral_sub_right_eq_self (fun y ↦ ‖r ^ ζ • g (r⁻¹ • y)‖ₑ ^ p) z]
  have hmeas_g : Measurable fun w ↦ ‖r ^ ζ • g w‖ₑ ^ p :=
    ((hg_cont.const_smul (r ^ ζ)).eNorm.measurable).pow_const p
  rw [(lintegral_map hmeas_g (measurable_const_smul r⁻¹)).symm,
    Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'), lintegral_smul_measure,
    finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr dq),
    ← Real.rpow_natCast r dq, smul_eq_mul]
  have hfactor : ∀ w, ‖r ^ ζ • g w‖ₑ ^ p = ENNReal.ofReal (r ^ (ζ * p)) * ‖g w‖ₑ ^ p := fun w ↦ by
    have hrζ : 0 < r ^ ζ := Real.rpow_pos_of_pos hr ζ
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hrζ, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg hrζ.le hp.le, ← Real.rpow_mul hr.le]
  simp_rw [hfactor]
  rw [lintegral_const_mul _ (hg_cont.eNorm.measurable.pow_const p), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, add_comm (dq : ℝ)]

private lemma lp_multi_bump_sep_ge {Param : Type*} {dq df η : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin dq))}
    {fTarget : Param → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    {g : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)} (hg_cont : Continuous g)
    (hg_supp : Function.support g ⊆ Metric.ball 0 1) {v₀ : EuclideanSpace ℝ (Fin df)}
    {θ₀ : Param} (hf₀ : ∀ x ∈ X, fTarget θ₀ x = v₀)
    {θAlt : EuclideanSpace ℝ (Fin dq) → ℝ → Param} {z : Fin η → EuclideanSpace ℝ (Fin dq)}
    {r_n ζ p Cpack : ℝ} (hr_n_pos : 0 < r_n) (hp_pos : 0 < p) (hCpack : 0 < Cpack)
    (hη_ge : Cpack * r_n ^ (-(dq : ℝ)) ≤ (η : ℝ))
    (hball_sub : ∀ j, Metric.ball (z j) r_n ⊆ X)
    (hdisj_balls : Pairwise fun i j : Fin η ↦
      Disjoint (Metric.ball (z i) r_n) (Metric.ball (z j) r_n))
    (hfAlt_z : ∀ m : Fin η, ∀ x ∈ X,
      fTarget (θAlt (z m) r_n) x = r_n ^ ζ • g (r_n⁻¹ • (x - z m)) + v₀)
    {b₁ b₂ : Fin η → Bool} (hham : (η : ℝ) / 8 ≤ (hammingDist b₁ b₂ : ℝ)) {θ₁ θ₂ : Param}
    (hf₁ : ∀ x ∈ X, fTarget θ₁ x - fTarget θ₀ x =
      ∑ κ : Fin η, if b₁ κ then fTarget (θAlt (z κ) r_n) x - fTarget θ₀ x else 0)
    (hf₂ : ∀ x ∈ X, fTarget θ₂ x - fTarget θ₀ x =
      ∑ κ : Fin η, if b₂ κ then fTarget (θAlt (z κ) r_n) x - fTarget θ₀ x else 0) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(3 / p)) * Cpack ^ (1 / p) *
      lpNorm g (ENNReal.ofReal p) volume * r_n ^ ζ) ≤
      euclideanLpLoss X p (fTarget θ₁) (fTarget θ₂) := by
  set glp : ℝ := lpNorm g (ENNReal.ofReal p) volume
  set d₀ : ℝ := (2 : ℝ) ^ (-(3 / p)) * Cpack ^ (1 / p) * glp * r_n ^ ζ
  have hd₀ : 0 ≤ d₀ := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
    lpNorm_nonneg) (Real.rpow_nonneg hr_n_pos.le ζ)
  by_cases haes : AEStronglyMeasurable (fun x ↦ fTarget θ₁ x - fTarget θ₂ x) (volume.restrict X)
  · have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    rw [euclideanLpLoss_def, eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top haes,
      ENNReal.toReal_ofReal hp_pos.le, eLpNorm'_eq_lintegral_eNorm]
    have hg_memLp : MemLp g (ENNReal.ofReal p) volume := hg_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
        (hg_supp.trans Metric.ball_subset_closedBall))
    have hglp_p : ENNReal.ofReal (glp ^ p) = ∫⁻ w, ‖g w‖ₑ ^ p ∂volume := by
      have heq := eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hg_memLp.aestronglyMeasurable
      rw [ENNReal.toReal_ofReal hp_pos.le, eLpNorm'_eq_lintegral_eNorm] at heq
      rw [← ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg hp_pos.le]
      dsimp only [glp, lpNorm]
      rw [ENNReal.ofReal_toReal hg_memLp.eLpNorm_lt_top.ne, heq, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    let Sdiff : Finset (Fin η) := Finset.univ.filter fun κ ↦ b₁ κ ≠ b₂ κ
    have hon_ball : ∀ κ ∈ Sdiff, ∀ x ∈ Metric.ball (z κ) r_n,
        ‖fTarget θ₁ x - fTarget θ₂ x‖ₑ ^ p = ‖r_n ^ ζ • g (r_n⁻¹ • (x - z κ))‖ₑ ^ p := by
      intro κ hκ x hx
      have hxX : x ∈ X := hball_sub κ hx
      have hvanish : ∀ m : Fin η, m ≠ κ → fTarget (θAlt (z m) r_n) x - fTarget θ₀ x = 0 := by
        intro m hm
        rw [hfAlt_z m x hxX, hf₀ x hxX, apply_inv_smul_eq_zero_of_notMem_ball hg_supp hr_n_pos
          (Set.disjoint_left.mp (hdisj_balls hm.symm) hx), smul_zero, zero_add, sub_self]
      rw [show fTarget θ₁ x - fTarget θ₂ x =
          (fTarget θ₁ x - fTarget θ₀ x) - (fTarget θ₂ x - fTarget θ₀ x) by abel,
        hf₁ x hxX, hf₂ x hxX,
        Finset.sum_eq_single κ (fun m _ hm ↦ by simp [hvanish m hm]) (by simp),
        Finset.sum_eq_single κ (fun m _ hm ↦ by simp [hvanish m hm]) (by simp),
        hfAlt_z κ x hxX, hf₀ x hxX, add_sub_cancel_right]
      have hne_b : b₁ κ ≠ b₂ κ := (Finset.mem_filter.mp hκ).2
      cases hb₁ : b₁ κ <;> cases hb₂ : b₂ κ <;> simp_all
    have hdisj_S : (Sdiff : Set (Fin η)).PairwiseDisjoint (fun κ ↦ Metric.ball (z κ) r_n) :=
      fun _ _ _ _ hne ↦ hdisj_balls hne
    have hlint_ge : ENNReal.ofReal (d₀ ^ p) ≤
        ∫⁻ x in X, ‖fTarget θ₁ x - fTarget θ₂ x‖ₑ ^ p ∂volume := by
      refine le_trans ?_
        (lintegral_mono_set (iUnion₂_subset fun κ (_ : κ ∈ Sdiff) ↦ hball_sub κ))
      rw [lintegral_biUnion_finset hdisj_S (fun _ _ ↦ Metric.isOpen_ball.measurableSet),
        Finset.sum_congr rfl fun κ hκ ↦
          (setLIntegral_congr_fun Metric.isOpen_ball.measurableSet (hon_ball κ hκ)).trans
            (lintegral_scaled_ball_eq hg_cont hg_supp (z κ) hr_n_pos hp_pos),
        Finset.sum_const, nsmul_eq_mul, ← hglp_p, ← mul_assoc,
        ← ENNReal.ofReal_natCast Sdiff.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpack_mul : (2 : ℝ) ^ (-3 : ℝ) * Cpack * r_n ^ (ζ * p) ≤
          (Sdiff.card : ℝ) * r_n ^ (ζ * p + (dq : ℝ)) := by
        have hcard : Sdiff.card = hammingDist b₁ b₂ := rfl
        have h1 : (1 / 8 : ℝ) * (Cpack * r_n ^ (-(dq : ℝ))) ≤ (Sdiff.card : ℝ) := by
          rw [hcard]; linarith [hη_ge, hham]
        have hr_cancel : r_n ^ (-(dq : ℝ)) * r_n ^ (ζ * p + (dq : ℝ)) = r_n ^ (ζ * p) := by
          rw [← Real.rpow_add hr_n_pos]; congr 1; ring
        have h2_neg3 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
          rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]; norm_num
        rw [h2_neg3, ← hr_cancel, show (1 / 8 : ℝ) * Cpack *
          (r_n ^ (-(dq : ℝ)) * r_n ^ (ζ * p + (dq : ℝ))) =
          (1 / 8 : ℝ) * (Cpack * r_n ^ (-(dq : ℝ))) * r_n ^ (ζ * p + (dq : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr_n_pos.le _)
      have hglp_nn : 0 ≤ glp := lpNorm_nonneg
      have hd₀_pow : d₀ ^ p = (2 : ℝ) ^ (-3 : ℝ) * Cpack * r_n ^ (ζ * p) * glp ^ p := by
        dsimp [d₀]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr_n_pos.le ζ),
          Real.mul_rpow (by positivity) hglp_nn,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hCpack.le, ← Real.rpow_mul hr_n_pos.le,
          show -(3 / p) * p = -3 by field_simp [hp_pos.ne'],
          show 1 / p * p = 1 by field_simp [hp_pos.ne'], Real.rpow_one]
        ring
      rw [hd₀_pow]
      exact mul_le_mul_of_nonneg_right hpack_mul (Real.rpow_nonneg hglp_nn p)
    have hrpow := ENNReal.rpow_le_rpow hlint_ge (by positivity : 0 ≤ 1 / p)
    rwa [← ENNReal.ofReal_rpow_of_nonneg hd₀ hp_pos.le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hrpow
  · rw [euclideanLpLoss_def, eLpNorm_of_not_aestronglyMeasurable haes]; exact le_top

/-- **$L^p$-loss master lower bound**: under inner ball packing `HasInnerBallPacking`, additive
multi-bump superposition on `2r`-separated balls, `1 ≤ p`, and
`((1 / 8) * Cpack) ^ (-(γ / dq)) ≤ 36 * Cnoise * a_n`, the minimax $L^p(X)$ estimation error is at
least `(2 : ℝ) ^ (-1 - 3 / p) * Cpack ^ (1 / p) * lpNorm g (ENNReal.ofReal p) volume *
(36 * Cnoise * a_n) ^ (-(ζ / γ))` with probability at least `1 / 4`. -/
theorem master_lp_lower_bound {Param : Type*} {n dq du df : ℕ} (hdq : 0 < dq)
    {X : Set (EuclideanSpace ℝ (Fin dq))} {Θ : Set Param}
    {q : Param → Fin n → EuclideanSpace ℝ (Fin dq)}
    {u : Param → Fin n → EuclideanSpace ℝ (Fin du)}
    {fTarget : Param → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    {P : Measure (EuclideanSpace ℝ (Fin du))} [IsProbabilityMeasure P] {Cnoise : ℝ}
    (hNoise : HasNoiseKLBound P Cnoise)
    {g : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)} (hg_cont : Continuous g)
    (hg_supp : Function.support g ⊆ Metric.ball 0 1) {v₀ : EuclideanSpace ℝ (Fin df)}
    {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ) (hf₀ : ∀ x ∈ X, fTarget θ₀ x = v₀)
    {ζ ρMinus ρPlus Cpack p : ℝ} (hp : 1 ≤ p) (hρMinus : 0 < ρMinus) (hρPlus : 0 < ρPlus)
    {θAlt : EuclideanSpace ℝ (Fin dq) → ℝ → Param}
    (hfAlt : ∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ X).Nonempty →
      ∀ x ∈ X, fTarget (θAlt z r) x = r ^ ζ • g (r⁻¹ • (x - z)) + v₀)
    (hu_loc : ∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ X).Nonempty →
      ∀ k : Fin n, q θ₀ k ∉ Metric.ball z r → u (θAlt z r) k = u θ₀ k)
    {a_n γ : ℝ} (ha_n : 0 < a_n) (hγ : 0 < γ)
    (hobs : ∀ r ∈ Set.Icc ρMinus ρPlus,
      psiMaxOn X u θ₀ θAlt r ^ 2 * chiCountOn X q θ₀ r ≤ ENNReal.ofReal (a_n * r ^ γ))
    (hPack : HasInnerBallPacking X Cpack ρMinus ρPlus)
    (hAdd : ∀ r ∈ Set.Icc ρMinus ρPlus, ∀ (J : ℕ) (z : Fin J → EuclideanSpace ℝ (Fin dq)),
      (∀ j, Metric.ball (z j) r ⊆ X) → (Pairwise fun i j ↦ 2 * r ≤ ‖z i - z j‖) →
      ∃ θ ∈ Θ,
        (∀ x ∈ X, fTarget θ x - fTarget θ₀ x =
          ∑ j : Fin J, (fTarget (θAlt (z j) r) x - fTarget θ₀ x)) ∧
        (∀ k : Fin n, u θ k - u θ₀ k = ∑ j : Fin J, (u (θAlt (z j) r) k - u θ₀ k)))
    (hr_lo : 36 * Cnoise * a_n ≤ ρMinus ^ (-γ)) (hr_hi : ρPlus ^ (-γ) ≤ 36 * Cnoise * a_n)
    (ha_pack : ((1 / 8 : ℝ) * Cpack) ^ (-(γ / (dq : ℝ))) ≤ 36 * Cnoise * a_n) :
    (1 / 4 : ℝ) ≤
      ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin du)) →
          (EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)),
        ⨆ θ : Θ, (obsLaw (u θ.1) P).real
          {y | ENNReal.ofReal ((2 : ℝ) ^ (-1 - 3 / p) * Cpack ^ (1 / p) *
              lpNorm g (ENNReal.ofReal p) volume * (36 * Cnoise * a_n) ^ (-(ζ / γ))) ≤
            euclideanLpLoss X p (fHat y) (fTarget θ.1)} := by
  have hCnoise : 0 < Cnoise := hNoise.pos
  have hdq_pos : (0 : ℝ) < dq := Nat.cast_pos.mpr hdq
  have hCpack : 0 < Cpack := hPack.pos
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set B : ℝ := 36 * Cnoise * a_n
  have hB_pos : 0 < B := by positivity
  obtain ⟨hr_n_pos, hr_mem, hr_γ, hr_ζ⟩ :=
    radius_props_of_rpow ζ hρMinus hρPlus hγ hB_pos hr_lo hr_hi
  set r_n : ℝ := B ^ (-(1 / γ))
  obtain ⟨η, z, hη_ge, hball_sub, hsep_z⟩ := hPack.2 r_n hr_mem
  have hz_inter : ∀ j : Fin η, (Metric.ball (z j) r_n ∩ X).Nonempty :=
    fun j ↦ ⟨z j, Metric.mem_ball_self hr_n_pos, hball_sub j (Metric.mem_ball_self hr_n_pos)⟩
  have hdisj_balls : Pairwise fun i j : Fin η ↦
      Disjoint (Metric.ball (z i) r_n) (Metric.ball (z j) r_n) := by
    intro i j hij; rw [Set.disjoint_left]; intro w hwi hwj
    have h1 : ‖w - z i‖ < r_n := by simpa [Metric.mem_ball, dist_eq_norm] using hwi
    have h2 : ‖w - z j‖ < r_n := by simpa [Metric.mem_ball, dist_eq_norm] using hwj
    have h3 := norm_add_le (z i - w) (w - z j)
    rw [sub_add_sub_cancel, norm_sub_rev (z i) w] at h3; linarith [hsep_z hij]
  have hη_eight : 8 ≤ η := by
    have h1 := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos (by positivity) (-(γ / (dq : ℝ)))) ha_pack
      (neg_nonpos.mpr (by positivity : 0 ≤ (dq : ℝ) / γ))
    rw [← Real.rpow_mul (by positivity),
      show -(γ / (dq : ℝ)) * -((dq : ℝ) / γ) = 1 by field_simp [hdq_pos.ne', hγ.ne'],
      Real.rpow_one, show B ^ (-((dq : ℝ) / γ)) = r_n ^ (dq : ℝ) by
        dsimp [r_n]; rw [← Real.rpow_mul hB_pos.le,
          show -(1 / γ) * (dq : ℝ) = -((dq : ℝ) / γ) by ring]] at h1
    have h8 : (8 : ℝ) ≤ Cpack * r_n ^ (-(dq : ℝ)) := by
      rw [Real.rpow_neg hr_n_pos.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hr_n_pos _)]; linarith
    exact_mod_cast h8.trans hη_ge
  obtain ⟨Bset, hz₀B, hM_ge_two, _, hη_le_log, hB_sep⟩ := exists_varshamovGilbert_hypercube hη_eight
  set z₀Bool : Fin η → Bool := fun _ ↦ false
  let Bnz : Finset (Fin η → Bool) := Bset.erase z₀Bool
  let M : ℕ := Bnz.card
  let eB : Fin M ≃ Bnz := (Fintype.equivFinOfCardEq (by simp [M])).symm
  have hsub_add : ∀ b : Fin η → Bool, ∃ θ ∈ Θ,
      (∀ x ∈ X, fTarget θ x - fTarget θ₀ x =
        ∑ κ : Fin η, if b κ then fTarget (θAlt (z κ) r_n) x - fTarget θ₀ x else 0) ∧
      (∀ k : Fin n, u θ k - u θ₀ k =
        ∑ κ : Fin η, if b κ then u (θAlt (z κ) r_n) k - u θ₀ k else 0) := fun b ↦ by
    let S : Finset (Fin η) := Finset.univ.filter fun κ ↦ b κ = true
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    obtain ⟨θ, hθ_mem, hf_sum, hu_sum⟩ := hAdd r_n hr_mem S.card (fun j ↦ z (eS j).1)
      (fun j ↦ hball_sub (eS j).1)
      (fun i j hij ↦ hsep_z (Subtype.val_injective.ne (eS.injective.ne hij)))
    refine ⟨θ, hθ_mem, fun x hx ↦ ?_, fun k ↦ ?_⟩
    · rw [hf_sum x hx, eS.sum_comp (fun κ : S ↦ fTarget (θAlt (z κ.1) r_n) x - fTarget θ₀ x),
        Finset.sum_coe_sort S (fun κ ↦ fTarget (θAlt (z κ) r_n) x - fTarget θ₀ x)]
      simp only [S, Finset.sum_filter]
    · rw [hu_sum k, eS.sum_comp (fun κ : S ↦ u (θAlt (z κ.1) r_n) k - u θ₀ k),
        Finset.sum_coe_sort S (fun κ ↦ u (θAlt (z κ) r_n) k - u θ₀ k)]
      simp only [S, Finset.sum_filter]
  let bFam : Fin (M + 1) → (Fin η → Bool) := Fin.cases z₀Bool (fun j ↦ (eB j).1)
  have hbFam_mem : ∀ j, bFam j ∈ Bset := Fin.cases hz₀B fun j ↦ Finset.mem_of_mem_erase (eB j).2
  have hbFam_inj : Function.Injective bFam := fun i j hij ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rfl
    · exact absurd hij.symm (Finset.ne_of_mem_erase (eB j').2)
    · exact absurd hij (Finset.ne_of_mem_erase (eB i').2)
    · exact congrArg Fin.succ (eB.injective (Subtype.ext hij))
  let θFam : Fin (M + 1) → Param :=
    Fin.cases θ₀ (fun j ↦ Classical.choose (hsub_add (bFam j.succ)))
  have hθFam_spec : ∀ j : Fin (M + 1), θFam j ∈ Θ ∧
      (∀ x ∈ X, fTarget (θFam j) x - fTarget θ₀ x =
        ∑ κ : Fin η, if bFam j κ then fTarget (θAlt (z κ) r_n) x - fTarget θ₀ x else 0) ∧
      (∀ k : Fin n, u (θFam j) k - u θ₀ k =
        ∑ κ : Fin η, if bFam j κ then u (θAlt (z κ) r_n) k - u θ₀ k else 0) :=
    Fin.cases ⟨hθ₀, fun _ _ ↦ by simp [θFam, bFam, z₀Bool], fun _ ↦ by simp [θFam, bFam, z₀Bool]⟩
      fun j ↦ Classical.choose_spec (hsub_add (bFam j.succ))
  have hkl_each : ∀ j : Fin M,
      (klDiv (obsLaw (u (θFam j.succ)) P) (obsLaw (u (θFam 0)) P)).toReal ≤
        (1 / 3 : ℝ) * Real.log (M : ℝ) := fun j ↦ by
    have hu_sq_pt : ∀ k : Fin n, ‖u (θFam j.succ) k - u θ₀ k‖ ^ 2 ≤
        ∑ κ : Fin η, ‖u (θAlt (z κ) r_n) k - u θ₀ k‖ ^ 2 := fun k ↦ by
      rw [(hθFam_spec j.succ).2.2 k]
      by_cases hex : ∃ κ₀ : Fin η, q θ₀ k ∈ Metric.ball (z κ₀) r_n
      · rcases hex with ⟨κ₀, hκ₀⟩
        rw [Finset.sum_eq_single κ₀ (fun κ _ hκ ↦ by
          simp [hu_loc r_n hr_mem (z κ) (hz_inter κ) k
            (Set.disjoint_left.mp (hdisj_balls hκ.symm) hκ₀)]) (by simp)]
        split_ifs
        · exact Finset.single_le_sum (f := fun κ : Fin η ↦ ‖u (θAlt (z κ) r_n) k - u θ₀ k‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ κ₀)
        · simpa using Finset.sum_nonneg fun κ (_ : κ ∈ Finset.univ) ↦
            sq_nonneg ‖u (θAlt (z κ) r_n) k - u θ₀ k‖
      · push Not at hex
        rw [Finset.sum_eq_zero fun κ _ ↦ by simp [hu_loc r_n hr_mem (z κ) (hz_inter κ) k (hex κ)],
          norm_zero, sq, zero_mul]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_all : ∑ k : Fin n, ‖u (θFam j.succ) k - u θ₀ k‖ ^ 2 ≤ (η : ℝ) * (a_n * r_n ^ γ) :=
      calc ∑ k : Fin n, ‖u (θFam j.succ) k - u θ₀ k‖ ^ 2
          ≤ ∑ k : Fin n, ∑ κ : Fin η, ‖u (θAlt (z κ) r_n) k - u θ₀ k‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hu_sq_pt k
        _ = ∑ κ : Fin η, ∑ k : Fin n, ‖u (θAlt (z κ) r_n) k - u θ₀ k‖ ^ 2 := Finset.sum_comm
        _ ≤ ∑ _κ : Fin η, a_n * r_n ^ γ := Finset.sum_le_sum fun κ _ ↦
            sum_norm_sq_obs_le (by positivity) (hz_inter κ)
              (hu_loc r_n hr_mem (z κ) (hz_inter κ)) (hobs r_n hr_mem)
        _ = (η : ℝ) * (a_n * r_n ^ γ) := by simp
    calc (klDiv (obsLaw (u (θFam j.succ)) P) (obsLaw (u θ₀) P)).toReal
        ≤ Cnoise * ∑ k : Fin n, ‖u (θFam j.succ) k - u θ₀ k‖ ^ 2 :=
          toReal_klDiv_obsLaw_le hNoise _ _
      _ ≤ Cnoise * ((η : ℝ) * (a_n * r_n ^ γ)) := mul_le_mul_of_nonneg_left hsum_all hCnoise.le
      _ = (η : ℝ) / 36 := by rw [hr_γ]; dsimp [B]; field_simp [hCnoise.ne', ha_n.ne']
      _ ≤ (12 * Real.log (M : ℝ)) / 36 := by linarith
      _ = (1 / 3 : ℝ) * Real.log (M : ℝ) := by ring
  have hM_pos : (0 : ℝ) < M := by
    have : 2 ≤ M := hM_ge_two
    exact_mod_cast (by omega : 0 < M)
  have hkl_avg : (∑ j : Fin M,
      (klDiv (obsLaw (u (θFam j.succ)) P) (obsLaw (u (θFam 0)) P)).toReal) / (M : ℝ) ≤
        (1 / 3 : ℝ) * Real.log M := by
    rw [div_le_iff₀ hM_pos]
    exact (Finset.sum_le_sum fun j _ ↦ hkl_each j).trans_eq (by simp [mul_comm])
  set d₀ : ℝ :=
    (2 : ℝ) ^ (-(3 / p)) * Cpack ^ (1 / p) * lpNorm g (ENNReal.ofReal p) volume * r_n ^ ζ
  have hd₀ : 0 ≤ d₀ := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
    lpNorm_nonneg) (Real.rpow_nonneg hr_n_pos.le ζ)
  have hhalf : (2 : ℝ) ^ (-1 - 3 / p) * Cpack ^ (1 / p) *
      lpNorm g (ENNReal.ofReal p) volume * B ^ (-(ζ / γ)) = d₀ / 2 := by
    dsimp [d₀]; rw [hr_ζ, show -1 - 3 / p = -(3 / p) + (-1 : ℝ) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg_one]; ring
  rw [hhalf]
  exact reduction_many_hypotheses (P := fun θ ↦ obsLaw (u θ) P)
    (euclideanLpLoss_comm X p) (euclideanLpLoss_triangle X hp)
    (fun θ _ ↦ instIsProbabilityMeasureObsLaw (u θ) P) fTarget hM_ge_two
    (fun j ↦ (hθFam_spec j).1) (fun j ↦ klDiv_obsLaw_ne_top hNoise _ _) hkl_avg hd₀
    fun j k hjk ↦ lp_multi_bump_sep_ge hg_cont hg_supp hf₀ hr_n_pos hp_pos hCpack hη_ge
      hball_sub hdisj_balls (fun m ↦ hfAlt r_n hr_mem (z m) (hz_inter m))
      (hB_sep (bFam j) (hbFam_mem j) (bFam k) (hbFam_mem k) (hbFam_inj.ne hjk))
      (hθFam_spec j).2.1 (hθFam_spec k).2.1

/-- **Counterexample to the un-repaired `chiCountAlt` formulation**: on 1D standard Gaussian
observations `P = multivariateGaussian 0 1` (`Cnoise = 1 / 2`) over `unitCube 1`, there exist a
parameter family `Θ`, continuous compactly supported reference bump `g` (`0 < supNorm g`), null
parameter `θ₀`, and alternatives `θAlt` satisfying every hypothesis of Assumption B.5(i) and
`psiMax u θ₀ θAlt r ^ 2 * chiCountAlt q θAlt r ≤ ENNReal.ofReal (a_n * r ^ γ)` (`chiCountAlt = 0`),
for which a linear estimator achieves worst-case pointwise tail probability `< 1 / 4`. -/
theorem not_master_pointwise_of_chiCountAlt :
    ∃ (Θ : Set (Option (EuclideanSpace ℝ (Fin 1) × ℝ)))
      (q u : Option (EuclideanSpace ℝ (Fin 1) × ℝ) → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (fTarget : Option (EuclideanSpace ℝ (Fin 1) × ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (θ₀ : Option (EuclideanSpace ℝ (Fin 1) × ℝ))
      (θAlt : EuclideanSpace ℝ (Fin 1) → ℝ → Option (EuclideanSpace ℝ (Fin 1) × ℝ)),
      let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1
      let Cnoise : ℝ := 1 / 2
      let ρMinus : ℝ := 1 / 4
      let ρPlus : ℝ := 1 / 2
      let a_n : ℝ := 3
      HasNoiseKLBound P Cnoise ∧ Continuous g ∧ Function.support g ⊆ Metric.ball 0 1 ∧
      0 < supNorm g ∧ θ₀ ∈ Θ ∧ (∀ x ∈ unitCube 1, fTarget θ₀ x = 0) ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, θAlt z r ∈ Θ) ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, ∀ x ∈ unitCube 1,
        fTarget (θAlt z r) x = r ^ (1 : ℝ) • g (r⁻¹ • (x - z)) + 0) ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, ∀ k : Fin 1, q θ₀ k ∉ Metric.ball z r →
        q (θAlt z r) k = q θ₀ k ∧ u (θAlt z r) k = u θ₀ k) ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus,
        psiMax u θ₀ θAlt r ^ 2 * chiCountAlt q θAlt r ≤ ENNReal.ofReal (a_n * r ^ (1 : ℝ))) ∧
      2 * Cnoise * a_n ≤ ρMinus ^ (-(1 : ℝ)) ∧ ρPlus ^ (-(1 : ℝ)) ≤ 2 * Cnoise * a_n ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitCube 1 ∧
      (⨅ fHat : (Fin 1 → EuclideanSpace ℝ (Fin 1)) →
          (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
        ⨆ θ : Θ, (obsLaw (u θ.1) P).real
          {y | ENNReal.ofReal ((1 / 2 : ℝ) * supNorm g *
              (2 * Cnoise * a_n) ^ (-((1 : ℝ) / 1))) ≤
            pointwiseLoss 0 (fHat y) (fTarget θ.1)}) < 1 / 4 := by
  classical
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun w ↦ max 0 (1 - ‖w‖) • basisVec 0
  have hg_cont : Continuous g :=
    (continuous_const.max (continuous_const.sub continuous_norm)).smul continuous_const
  have hg_supp : Function.support g ⊆ Metric.ball 0 1 := fun w hw ↦ by
    rw [Function.mem_support] at hw; by_contra hnot
    have hge : 1 ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_right] using hnot
    exact hw (by simp [g, max_eq_left (by linarith : 1 - ‖w‖ ≤ 0)])
  have hg_le1 : ∀ w, ‖g w‖ ≤ 1 := fun w ↦ by
    rw [norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [norm_nonneg w])
  have hsup_g : supNorm g = 1 := le_antisymm (supNorm_le_of_forall_le zero_le_one hg_le1)
    ((by simp [g, norm_basisVec] : (1 : ℝ) = ‖g 0‖).trans_le (norm_le_supNorm ⟨1, hg_le1⟩ 0))
  let Param := Option (EuclideanSpace ℝ (Fin 1) × ℝ)
  let Θ : Set Param := {none} ∪ {p | ∃ z r, p = some (z, r) ∧ r ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)}
  let fTarget : Param → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun θ x ↦
    match θ with | none => 0 | some (z, r) => r ^ (1 : ℝ) • g (r⁻¹ • (x - z))
  let q : Param → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun θ _ ↦
    match θ with
    | none => 0
    | some (z, r) =>
        if (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball z r then z + (2 * r) • basisVec 0 else 0
  let u : Param → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun θ _ ↦ (18 : ℝ) • fTarget θ 0
  let θAlt : EuclideanSpace ℝ (Fin 1) → ℝ → Param := fun z r ↦ some (z, r)
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1
  refine ⟨Θ, q, u, fTarget, g, none, θAlt, hasNoiseKLBound_multivariateGaussian_one 1,
    hg_cont, hg_supp, by rw [hsup_g]; norm_num, Or.inl rfl, fun _ _ ↦ rfl,
    fun r hr z ↦ Or.inr ⟨z, r, rfl, hr⟩, fun _ _ _ _ _ ↦ by simp [fTarget, θAlt],
    ?_, ?_, by rw [Real.rpow_neg_one]; norm_num, by rw [Real.rpow_neg_one]; norm_num,
    mem_unitCube_iff.mpr fun _ ↦ by simp, ?_⟩
  · intro r hr z k hk
    have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    have hk0 : (0 : EuclideanSpace ℝ (Fin 1)) ∉ Metric.ball z r := hk
    have hg0 := apply_inv_smul_eq_zero_of_notMem_ball hg_supp hr_pos hk0
    exact ⟨by dsimp [q, θAlt]; simp only [hk0, ↓reduceIte],
      by dsimp [u, fTarget, θAlt]; rw [hg0, smul_zero, smul_zero]⟩
  · intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    have hchi0 : chiCountAlt q θAlt r = 0 := by
      rw [chiCountAlt, ENNReal.iSup_eq_zero]; intro z
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball z r
      · have hq_eq : q (θAlt z r) k = z + (2 * r) • basisVec 0 := by
          dsimp [q, θAlt]; simp only [h0, ↓reduceIte]
        rw [hq_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_basisVec,
          mul_one, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * r), not_lt]
        linarith
      · have hq_eq : q (θAlt z r) k = 0 := by
          dsimp [q, θAlt]; simp only [h0, ↓reduceIte]
        rw [hq_eq]; simpa [Metric.mem_ball] using h0
    rw [hchi0, mul_zero]; exact bot_le
  · let fHat₀ : (Fin 1 → EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y _ ↦ (18 : ℝ)⁻¹ • y 0
    rw [show (1 / 2 : ℝ) * supNorm g * (2 * (1 / 2 : ℝ) * 3) ^ (-((1 : ℝ) / 1)) = 1 / 6 by
      rw [hsup_g, div_one, Real.rpow_neg_one]; norm_num]
    have hmp_coord : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) P
        (gaussianReal 0 1) := by
      convert measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
        (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosDef.one.posSemidef (i := (0 : Fin 1))
        using 2 <;> simp
    have htail_le : ∀ θ : Θ, (obsLaw (u θ.1) P).real
        {y | ENNReal.ofReal (1 / 6 : ℝ) ≤ pointwiseLoss 0 (fHat₀ y) (fTarget θ.1)} ≤ 1 / 9 := by
      intro θ
      have hev : {y : Fin 1 → EuclideanSpace ℝ (Fin 1) |
          ENNReal.ofReal (1 / 6 : ℝ) ≤ pointwiseLoss 0 (fHat₀ y) (fTarget θ.1)} =
          (fun y ↦ y 0) ⁻¹' {w | (3 : ℝ) ≤ ‖w - u θ.1 0‖} := by
        ext y; rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq,
          pointwiseLoss_eq_ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
        have hvec : fHat₀ y 0 - fTarget θ.1 0 = (18 : ℝ)⁻¹ • (y 0 - u θ.1 0) := by
          simp [fHat₀, u, smul_sub, inv_smul_smul₀ (by norm_num : (18 : ℝ) ≠ 0)]
        rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (18 : ℝ)⁻¹)]
        constructor <;> intro h <;> linarith
      have hmeas_S : MeasurableSet {w : EuclideanSpace ℝ (Fin 1) | (3 : ℝ) ≤ ‖w - u θ.1 0‖} :=
        isClosed_Ici.measurableSet.preimage ((continuous_id.sub continuous_const).norm.measurable)
      have hm1 : (obsLaw (u θ.1) P)
          {y | ENNReal.ofReal (1 / 6 : ℝ) ≤ pointwiseLoss 0 (fHat₀ y) (fTarget θ.1)} =
          P {z | (3 : ℝ) ≤ ‖z‖} := by
        rw [hev, obsLaw_def, (measurePreserving_eval (fun k ↦ shiftMeasure (u θ.1 k) P) 0
          ).measure_preimage hmeas_S.nullMeasurableSet, shiftMeasure_def,
          Measure.map_apply (measurable_const_add _) hmeas_S]
        congr 1; ext z; simp [add_sub_cancel_left]
      have hm2 : P {z : EuclideanSpace ℝ (Fin 1) | (3 : ℝ) ≤ ‖z‖} =
          (gaussianReal 0 1) {t : ℝ | (3 : ℝ) ≤ |t|} := by
        have heq_set : {z : EuclideanSpace ℝ (Fin 1) | (3 : ℝ) ≤ ‖z‖} =
            (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) ⁻¹' {t : ℝ | (3 : ℝ) ≤ |t|} := by
          ext z; simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
        rw [heq_set]
        exact hmp_coord.measure_preimage
          (isClosed_Ici.measurableSet.preimage continuous_abs.measurable).nullMeasurableSet
      have hcheb : (gaussianReal 0 1) {t : ℝ | (3 : ℝ) ≤ |t|} ≤ ENNReal.ofReal (1 / 9) := by
        have h := meas_ge_le_variance_div_sq (μ := gaussianReal 0 1) (memLp_id_gaussianReal 2)
          (by norm_num : (0 : ℝ) < 3)
        dsimp only [id] at h
        rw [integral_id_gaussianReal, variance_id_gaussianReal] at h
        convert h using 2
        · ext t; simp
        · norm_num
      rw [measureReal_def, hm1, hm2]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    have : Nonempty Θ := ⟨⟨none, Or.inl rfl⟩⟩
    have hbdd_inf : BddBelow (range fun fHat : (Fin 1 → EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) ↦
        ⨆ θ : Θ, (obsLaw (u θ.1) P).real
          {y | ENNReal.ofReal (1 / 6 : ℝ) ≤ pointwiseLoss 0 (fHat y) (fTarget θ.1)}) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
    exact lt_of_le_of_lt (ciInf_le_of_le hbdd_inf fHat₀ (ciSup_le htail_le)) (by norm_num)

end ProbabilisticMaster

/-! ### 3. Deterministic (unidentifiable) master theorem and Gaussian counterexample -/

section DeterministicMaster

/-- **Deterministic master lower bound (pointwise loss)**: if `θ₀, θ₁ ∈ Θ` yield identical
noiseless observations `∀ k, u θ₀ k = u θ₁ k`, the minimax pointwise tail probability at threshold
`‖fTarget θ₀ x₀ - fTarget θ₁ x₀‖ / 2` is at least `1 / 2` over all estimators. -/
theorem master_deterministic_pointwise {Param : Type*} {n dq du df : ℕ}
    {Θ : Set Param} {u : Param → Fin n → EuclideanSpace ℝ (Fin du)}
    {fTarget : Param → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    {P : Measure (EuclideanSpace ℝ (Fin du))} [IsProbabilityMeasure P]
    {θ₀ θ₁ : Param} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) (hu : ∀ k : Fin n, u θ₀ k = u θ₁ k)
    (x₀ : EuclideanSpace ℝ (Fin dq)) :
    (1 / 2 : ℝ) ≤
      ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin du)) →
          (EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)),
        ⨆ θ : Θ, (obsLaw (u θ.1) P).real
          {y | ENNReal.ofReal (‖fTarget θ₀ x₀ - fTarget θ₁ x₀‖ / 2) ≤
            pointwiseLoss x₀ (fHat y) (fTarget θ.1)} :=
  reduction_deterministic (P := fun θ ↦ obsLaw (u θ) P)
    (pointwiseLoss_comm x₀) (pointwiseLoss_triangle x₀)
    (fun θ _ ↦ instIsProbabilityMeasureObsLaw (u θ) P) fTarget hθ₀ hθ₁
    (by rw [funext hu]) (norm_nonneg _) (by rw [pointwiseLoss_eq_ofReal_norm])

/-- Over constant observation-independent estimators, any `θ₀, θ₁ ∈ Θ` force exact pointwise
minimax tail probability `1` at threshold `‖fTarget θ₀ x₀ - fTarget θ₁ x₀‖ / 2`. -/
theorem master_deterministic_pointwise_const_eq_one {Param : Type*} {n dq du df : ℕ}
    {Θ : Set Param} {u : Param → Fin n → EuclideanSpace ℝ (Fin du)}
    {fTarget : Param → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    {P : Measure (EuclideanSpace ℝ (Fin du))} [IsProbabilityMeasure P]
    {θ₀ θ₁ : Param} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) (x₀ : EuclideanSpace ℝ (Fin dq)) :
    let ConstEstim : Set ((Fin n → EuclideanSpace ℝ (Fin du)) →
      (EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df))) := Set.range (Function.const _)
    (⨅ fHat : ConstEstim, ⨆ θ : Θ, (obsLaw (u θ.1) P).real
      {y | ENNReal.ofReal (‖fTarget θ₀ x₀ - fTarget θ₁ x₀‖ / 2) ≤
        pointwiseLoss x₀ (fHat.1 y) (fTarget θ.1)}) = 1 :=
  reduction_deterministic_const_eq_one (P := fun θ ↦ obsLaw (u θ) P)
    (pointwiseLoss_comm x₀) (pointwiseLoss_triangle x₀)
    (fun θ _ ↦ instIsProbabilityMeasureObsLaw (u θ) P) fTarget hθ₀ hθ₁ (norm_nonneg _)
    (by rw [pointwiseLoss_eq_ofReal_norm])

/-- **Deterministic master lower bound (supremum loss)**: if `θ₀, θ₁ ∈ Θ` satisfy
`∀ k, u θ₀ k = u θ₁ k` and `ENNReal.ofReal a ≤ supLoss X (fTarget θ₀) (fTarget θ₁)` (`0 ≤ a`), the
minimax supremum-loss tail probability at threshold `a / 2` is at least `1 / 2`. -/
theorem master_deterministic_sup {Param : Type*} {n dq du df : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin dq))} {Θ : Set Param}
    {u : Param → Fin n → EuclideanSpace ℝ (Fin du)}
    {fTarget : Param → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    {P : Measure (EuclideanSpace ℝ (Fin du))} [IsProbabilityMeasure P]
    {θ₀ θ₁ : Param} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) (hu : ∀ k : Fin n, u θ₀ k = u θ₁ k)
    {a : ℝ} (ha : 0 ≤ a) (hsep : ENNReal.ofReal a ≤ supLoss X (fTarget θ₀) (fTarget θ₁)) :
    (1 / 2 : ℝ) ≤
      ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin du)) →
          (EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)),
        ⨆ θ : Θ, (obsLaw (u θ.1) P).real
          {y | ENNReal.ofReal (a / 2) ≤ supLoss X (fHat y) (fTarget θ.1)} :=
  reduction_deterministic (P := fun θ ↦ obsLaw (u θ) P)
    (supLoss_comm X) (supLoss_triangle X)
    (fun θ _ ↦ instIsProbabilityMeasureObsLaw (u θ) P) fTarget hθ₀ hθ₁
    (by rw [funext hu]) ha hsep

/-- Over constant estimators, any `θ₀, θ₁ ∈ Θ` with
`ENNReal.ofReal a ≤ supLoss X (fTarget θ₀) (fTarget θ₁)` (`0 ≤ a`) force exact supremum-loss
minimax tail probability `1` at threshold `a / 2`. -/
theorem master_deterministic_sup_const_eq_one {Param : Type*} {n dq du df : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin dq))} {Θ : Set Param}
    {u : Param → Fin n → EuclideanSpace ℝ (Fin du)}
    {fTarget : Param → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    {P : Measure (EuclideanSpace ℝ (Fin du))} [IsProbabilityMeasure P]
    {θ₀ θ₁ : Param} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ)
    {a : ℝ} (ha : 0 ≤ a) (hsep : ENNReal.ofReal a ≤ supLoss X (fTarget θ₀) (fTarget θ₁)) :
    let ConstEstim : Set ((Fin n → EuclideanSpace ℝ (Fin du)) →
      (EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df))) := Set.range (Function.const _)
    (⨅ fHat : ConstEstim, ⨆ θ : Θ, (obsLaw (u θ.1) P).real
      {y | ENNReal.ofReal (a / 2) ≤ supLoss X (fHat.1 y) (fTarget θ.1)}) = 1 :=
  reduction_deterministic_const_eq_one (P := fun θ ↦ obsLaw (u θ) P)
    (supLoss_comm X) (supLoss_triangle X)
    (fun θ _ ↦ instIsProbabilityMeasureObsLaw (u θ) P) fTarget hθ₀ hθ₁ ha hsep

/-- **Deterministic master lower bound ($L^p$ loss)**: if `θ₀, θ₁ ∈ Θ` satisfy
`∀ k, u θ₀ k = u θ₁ k`, `1 ≤ p`, and
`ENNReal.ofReal a ≤ euclideanLpLoss X p (fTarget θ₀) (fTarget θ₁)` (`0 ≤ a`), the minimax $L^p$
tail probability at threshold `a / 2` is at least `1 / 2`. -/
theorem master_deterministic_lp {Param : Type*} {n dq du df : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin dq))} {Θ : Set Param}
    {u : Param → Fin n → EuclideanSpace ℝ (Fin du)}
    {fTarget : Param → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    {P : Measure (EuclideanSpace ℝ (Fin du))} [IsProbabilityMeasure P]
    {θ₀ θ₁ : Param} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) (hu : ∀ k : Fin n, u θ₀ k = u θ₁ k)
    {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a)
    (hsep : ENNReal.ofReal a ≤ euclideanLpLoss X p (fTarget θ₀) (fTarget θ₁)) :
    (1 / 2 : ℝ) ≤
      ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin du)) →
          (EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)),
        ⨆ θ : Θ, (obsLaw (u θ.1) P).real
          {y | ENNReal.ofReal (a / 2) ≤ euclideanLpLoss X p (fHat y) (fTarget θ.1)} :=
  reduction_deterministic (P := fun θ ↦ obsLaw (u θ) P)
    (euclideanLpLoss_comm X p) (euclideanLpLoss_triangle X hp)
    (fun θ _ ↦ instIsProbabilityMeasureObsLaw (u θ) P) fTarget hθ₀ hθ₁
    (by rw [funext hu]) ha hsep

/-- Over constant estimators, any `θ₀, θ₁ ∈ Θ` with `1 ≤ p` and
`ENNReal.ofReal a ≤ euclideanLpLoss X p (fTarget θ₀) (fTarget θ₁)` (`0 ≤ a`) force exact $L^p$
minimax tail probability `1` at threshold `a / 2`. -/
theorem master_deterministic_lp_const_eq_one {Param : Type*} {n dq du df : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin dq))} {Θ : Set Param}
    {u : Param → Fin n → EuclideanSpace ℝ (Fin du)}
    {fTarget : Param → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    {P : Measure (EuclideanSpace ℝ (Fin du))} [IsProbabilityMeasure P]
    {θ₀ θ₁ : Param} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a)
    (hsep : ENNReal.ofReal a ≤ euclideanLpLoss X p (fTarget θ₀) (fTarget θ₁)) :
    let ConstEstim : Set ((Fin n → EuclideanSpace ℝ (Fin du)) →
      (EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df))) := Set.range (Function.const _)
    (⨅ fHat : ConstEstim, ⨆ θ : Θ, (obsLaw (u θ.1) P).real
      {y | ENNReal.ofReal (a / 2) ≤ euclideanLpLoss X p (fHat.1 y) (fTarget θ.1)}) = 1 :=
  reduction_deterministic_const_eq_one (P := fun θ ↦ obsLaw (u θ) P)
    (euclideanLpLoss_comm X p) (euclideanLpLoss_triangle X hp)
    (fun θ _ ↦ instIsProbabilityMeasureObsLaw (u θ) P) fTarget hθ₀ hθ₁ ha hsep

/-- **Gaussian observation counterexample to `= 1` in the deterministic master theorem**: on
`obsLaw u (multivariateGaussian 0 1)` (`n = 1`, `du = 1`, `dq = 1`, `df = 1`) with `u false = 0 =
u true` and `‖fTarget false 0 - fTarget true 0‖ = 1`, a measurable estimator achieves worst-case
pointwise tail probability `1 / 2`, so the minimax tail probability equals `1 / 2 ≠ 1`. -/
theorem not_master_deterministic_pointwise_eq_one_gaussian :
    let Θ : Set Bool := Set.univ
    let u : Bool → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let fTarget : Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun b _ ↦ if b then basisVec 0 else 0
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1
    let a := ‖fTarget false 0 - fTarget true 0‖
    (∀ k : Fin 1, u false k = u true k) ∧ a = 1 ∧
    (⨅ fHat : (Fin 1 → EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      ⨆ θ : Θ, (obsLaw (u θ.1) P).real
        {y | ENNReal.ofReal (a / 2) ≤ pointwiseLoss 0 (fHat y) (fTarget θ.1)}) = 1 / 2 ∧
    (⨅ fHat : (Fin 1 → EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      ⨆ θ : Θ, (obsLaw (u θ.1) P).real
        {y | ENNReal.ofReal (a / 2) ≤ pointwiseLoss 0 (fHat y) (fTarget θ.1)}) ≠ 1 := by
  intro Θ u fTarget P a
  have ha1 : a = 1 := by simp [a, fTarget, norm_basisVec]
  obtain ⟨_, _, hsup_real, _, _, _⟩ := not_deterministic_general_eq_one_gaussian
  dsimp only at hsup_real
  let proj : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ := fun y ↦ (y 0).ofLp 0
  have hmp : MeasurePreserving proj (obsLaw (fun _ : Fin 1 ↦ 0) P) (gaussianReal 0 1) := by
    have h1 := measurePreserving_eval
      (fun _ : Fin 1 ↦ shiftMeasure (0 : EuclideanSpace ℝ (Fin 1)) P) 0
    rw [obsLaw_def]
    simp_rw [shiftMeasure_zero] at h1 ⊢
    have h2 : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) P
        (gaussianReal 0 1) := by
      convert measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
        (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosDef.one.posSemidef (i := (0 : Fin 1))
        using 2 <;> simp
    exact h2.comp h1
  let fHat₀ : (Fin 1 → EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y _ ↦ if 0 ≤ proj y then basisVec 0 else 0
  have hb1 : ‖(basisVec 0 : EuclideanSpace ℝ (Fin 1))‖ₑ = 1 := by
    rw [← ofReal_norm, norm_basisVec, ENNReal.ofReal_one]
  have hprob_eq : ∀ b : Bool, (obsLaw (u b) P).real
      {y | ENNReal.ofReal (a / 2) ≤ pointwiseLoss 0 (fHat₀ y) (fTarget b)} ≤ 1 / 2 := by
    intro b
    let θr : ℝ := if b then 1 else 0
    have hθr_mem : θr ∈ ({0, 1} : Set ℝ) := by cases b <;> simp [θr]
    have hev : {y | ENNReal.ofReal (a / 2) ≤ pointwiseLoss 0 (fHat₀ y) (fTarget b)} =
        proj ⁻¹' {t : ℝ | (1 / 2 : ℝ) * dist (0 : ℝ) 1 ≤
          dist (if 0 ≤ t then (1 : ℝ) else 0) θr} := by
      ext y; cases b <;> by_cases hy : 0 ≤ proj y <;>
        simp [ha1, pointwiseLoss_eq_ofReal_norm, fHat₀, fTarget, θr, hy, Real.dist_eq, hb1] <;>
        norm_num
    have hmeas_S : MeasurableSet {t : ℝ | (1 / 2 : ℝ) * dist (0 : ℝ) 1 ≤
        dist (if 0 ≤ t then (1 : ℝ) else 0) θr} :=
      isClosed_Ici.measurableSet.preimage (continuous_dist.measurable.comp
        ((Measurable.ite measurableSet_Ici measurable_const measurable_const).prodMk
          measurable_const))
    have hm : (obsLaw (u b) P).real
        {y | ENNReal.ofReal (a / 2) ≤ pointwiseLoss 0 (fHat₀ y) (fTarget b)} =
        (gaussianReal 0 1).real {t : ℝ | (1 / 2 : ℝ) * dist (0 : ℝ) 1 ≤
          dist (if 0 ≤ t then (1 : ℝ) else 0) θr} := by
      rw [measureReal_def, measureReal_def, hev]
      exact congrArg ENNReal.toReal (hmp.measure_preimage hmeas_S.nullMeasurableSet)
    have hbdd_g : BddAbove (range fun θ' : ({0, 1} : Set ℝ) ↦
        (gaussianReal 0 1).real {t : ℝ | (1 / 2 : ℝ) * dist (0 : ℝ) 1 ≤
          dist (if 0 ≤ t then (1 : ℝ) else 0) θ'.1}) :=
      ⟨1, by rintro _ ⟨_, rfl⟩; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
    exact hm.trans_le ((le_ciSup hbdd_g ⟨θr, hθr_mem⟩).trans_eq hsup_real)
  have hbdd_inf : BddBelow (range fun fHat : (Fin 1 → EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) ↦
      ⨆ θ : Θ, (obsLaw (u θ.1) P).real
        {y | ENNReal.ofReal (a / 2) ≤ pointwiseLoss 0 (fHat y) (fTarget θ.1)}) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
  have hinf_eq : (⨅ fHat : (Fin 1 → EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      ⨆ θ : Θ, (obsLaw (u θ.1) P).real
        {y | ENNReal.ofReal (a / 2) ≤ pointwiseLoss 0 (fHat y) (fTarget θ.1)}) = 1 / 2 :=
    le_antisymm (ciInf_le_of_le hbdd_inf fHat₀ (ciSup_le fun θ ↦ hprob_eq θ.1))
      (master_deterministic_pointwise (mem_univ false) (mem_univ true) (fun _ ↦ rfl) 0)
  exact ⟨fun _ ↦ rfl, ha1, hinf_eq, by rw [hinf_eq]; norm_num⟩

end DeterministicMaster

end

end Papers.arxiv_2407_14993
