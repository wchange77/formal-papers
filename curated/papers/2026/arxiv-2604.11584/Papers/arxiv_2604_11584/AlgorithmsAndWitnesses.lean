module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Meng, Andrés Gómez, Rahul Mazumder,
   "Computation of Least Trimmed Squares: A Branch-and-Bound framework with Hyperplane
   Arrangement Enhancements", arXiv:2604.11584 (v1), https://arxiv.org/abs/2604.11584. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11584.Incumbent

import Mathlib.Tactic.FinCases

/-!
# Relaxation Equivalence, Sign-Domain Counterexample, First-Order Steps, and Domain Witness

This module formalizes the multi-datapoint continuous-relaxation value and optimal-solution
coincidence between the standard perspective formulation and the hyperplane-arrangement perspective
formulation (together with strict tightening at branched nodes), the signed-$w$ domain
counterexample, Armijo backtracking line-search termination, step execution, and augmented
Lagrangian dual-bound iteration, and a joint intended-domain non-vacuity witness on a
full-column-rank `4 × 2` (`n > p ≥ 2`) dataset in affine threshold general position with mixed-sign
outliers, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11584.IsPerspRelaxFeasible`,
  `Papers.arxiv_2604_11584.IsPerspRelaxOptimal`,
  `Papers.arxiv_2604_11584.corollary_persp_perspHA_relax_eq`,
  `Papers.arxiv_2604_11584.corollary_persp_perspHA_relax_sol_iff`,
  `Papers.arxiv_2604_11584.branched_strict_tightening`: global continuous-relaxation value and
  optimal-solution coincidence between `(5)` and `(9)` (Corollary 2) and strict tightening on
  fixed-zero nodes.
* `Papers.arxiv_2604_11584.IsLiteralNonnegWIntFeasible`,
  `Papers.arxiv_2604_11584.erratum2_nonneg_w_counterexample`,
  `Papers.arxiv_2604_11584.erratum2_nonneg_w_relax_counterexample`: full-column-rank `2 × 1`
  counterexamples showing the literal `w ∈ ℝ_+^n` domain forces `perspHAObj ≥ 1` globally and
  `perspHAObj = ⊤` (and infeasibility in the relaxation `(11)`) at `β = 0`.
* `Papers.arxiv_2604_11584.exists_armijo_step_nodeAugLag`,
  `Papers.arxiv_2604_11584.armijoStep`, `Papers.arxiv_2604_11584.alg1GDStep`,
  `Papers.arxiv_2604_11584.alg1GDStep_armijo_decrease`,
  `Papers.arxiv_2604_11584.alg1GDStep_dual_bound`, `Papers.arxiv_2604_11584.almNu1Update`,
  `Papers.arxiv_2604_11584.almNu2Update`, `Papers.arxiv_2604_11584.almNuMinusUpdate`,
  `Papers.arxiv_2604_11584.almNuPlusUpdate`, `Papers.arxiv_2604_11584.almDualUpdate_nonneg`,
  `Papers.arxiv_2604_11584.alg2MultiplierStep`, `Papers.arxiv_2604_11584.alg2Iter`,
  `Papers.arxiv_2604_11584.alg2MultiplierStep_nonneg`,
  `Papers.arxiv_2604_11584.alg2Iter_nonneg`,
  `Papers.arxiv_2604_11584.alg2Iter_dual_bound_le_relax`: finite Armijo step-size existence,
  gradient-descent step decrease and dual bounds (`alg:gd`), and augmented Lagrangian dual
  multiplier updates, nonnegativity preservation, and node relaxation lower bounds (`alg:alm`).
* `Papers.arxiv_2604_11584.jointWitnessX`, `Papers.arxiv_2604_11584.jointWitnessY`,
  `Papers.arxiv_2604_11584.joint_intended_domain_witness`: non-degenerate `4 × 2` witness
  satisfying full column rank, threshold general position, dual bounds, global LTS optimality with
  mixed-sign outliers, and `alg:incumbent` convergence simultaneously.

## Source correspondence

Read against `Sections/Mathemetical_Formulation.tex` (lines
220–225) and `Sections/Optimization.tex` (lines 12–26, 224–264):
* `Mathemetical_Formulation.tex`, Corollary 2 (lines 220–225):
  `IsPerspRelaxFeasible`, `IsPerspRelaxOptimal`, `corollary_persp_perspHA_relax_eq`,
  `corollary_persp_perspHA_relax_sol_iff`, `branched_strict_tightening`.
* `Optimization.tex`, lines 14, 24: `IsLiteralNonnegWIntFeasible`,
  `erratum2_nonneg_w_counterexample`, `erratum2_nonneg_w_relax_counterexample`.
* `Optimization.tex`, `alg:gd`–`alg:alm` (Algorithms 1–2, lines 224–264):
  `exists_armijo_step_nodeAugLag`, `armijoStep`, `alg1GDStep`, `alg1GDStep_armijo_decrease`,
  `alg1GDStep_dual_bound`, `almNu1Update`, `almNu2Update`, `almNuMinusUpdate`,
  `almNuPlusUpdate`, `almDualUpdate_nonneg`, `alg2MultiplierStep`, `alg2Iter`,
  `alg2MultiplierStep_nonneg`, `alg2Iter_nonneg`, `alg2Iter_dual_bound_le_relax`.

## Formalization Notes

* In `Sections/Optimization.tex` lines 14 and 24, the domain constraint writes
  $w, w^-, w^+ \in \mathbb{R}_+^n$ instead of $w \in \mathbb{R}^n$, $w^-, w^+ \in \mathbb{R}_+^n$
  (`README.md#formalization-notes` §2). `erratum2_nonneg_w_counterexample` and
  `erratum2_nonneg_w_relax_counterexample` prove on a full-column-rank $2 \times 1$
  instance that imposing $w \in \mathbb{R}_+^n$ forces `perspHAObj ≥ 1` globally (strictly above
  the true optimum `1/2`) and infeasibility (`⊤`) at `β = 0` in both the integer problem and the
  continuous relaxation `(11)`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2604_11584

/-! ### Corollary 2: Global equivalence of the convex relaxations of (5) and (9) -/

/-- Continuous relaxation feasibility for the standard perspective formulation `(5)`:
`z_i ∈ [0, 1]`. -/
def IsPerspRelaxFeasible {n : ℕ} (z : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ z i ∧ z i ≤ 1

/-- Global optimality predicate for the continuous relaxation of the standard perspective
formulation `(5)`: `z ∈ [0, 1]^n`, `perspObj ≠ ⊤`, and `perspObj` is globally minimal over all
`z' ∈ [0, 1]^n` and `w' : Fin n → ℝ`. -/
def IsPerspRelaxOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (w z : Fin n → ℝ) : Prop :=
  IsPerspRelaxFeasible z ∧ perspObj X y lam μ d β w z ≠ ⊤ ∧
    ∀ (β' : EuclideanSpace ℝ (Fin p)) (w' z' : Fin n → ℝ),
      IsPerspRelaxFeasible z' → perspObj X y lam μ d β w z ≤ perspObj X y lam μ d β' w' z'

private lemma ereal_coe_sum_aw {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_coe_mul_add_aw {d : ℝ} (hd : 0 ≤ d) (a b : EReal) :
    (d : EReal) * (a + b) = (d : EReal) * a + (d : EReal) * b :=
  EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hd) (EReal.coe_ne_top d) a b

private lemma persp1D_term_strict_gap {r μ d w z : ℝ} (hμ : 0 < μ) (hd0 : 0 < d)
    (hd1 : d < 1 / 2) (hz : 0 ≤ z ∧ z ≤ 1) (hw0 : z = 0 → w = 0) :
    let z0 := min z (|w| / Real.sqrt (2 * μ))
    let wP := if 0 ≤ w then w else 0
    let wM := if 0 ≤ w then 0 else -w
    let zP := if 0 ≤ w then z0 else 0
    let zM := if 0 ≤ w then 0 else z0
    (phiBar μ d r ≤
        (1 / 2 : ℝ) * (r - w) ^ 2 + μ * z - d * w ^ 2 +
          d * (if z = 0 then 0 else w ^ 2 / z)) ∧
      ((1 / 2 : ℝ) * (r - w) ^ 2 + μ * z - d * w ^ 2 +
          d * (if z = 0 then 0 else w ^ 2 / z) ≤ phiBar μ d r →
        z0 = z ∧ wP - wM = w ∧ zM + zP = z ∧
          IsPhi1DNoCutsFeasible wM wP zM zP ∧
          phi1DObj r μ d wM wP zM zP = (phiBar μ d r : EReal)) := by
  intro z0 wP wM zP zM
  have hsqrt : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by positivity)
  have hz0_nn : 0 ≤ z0 := le_min hz.1 (div_nonneg (abs_nonneg w) hsqrt.le)
  have hz0_le_z : z0 ≤ z := min_le_left _ _
  have hz0_le1 : z0 ≤ 1 := hz0_le_z.trans hz.2
  have hz0_bd : Real.sqrt (2 * μ) * z0 ≤ |w| := by
    calc Real.sqrt (2 * μ) * z0
        ≤ Real.sqrt (2 * μ) * (|w| / Real.sqrt (2 * μ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hsqrt.le
      _ = |w| := mul_div_cancel₀ _ hsqrt.ne'
  have hnb : IsPhi1DNoBandFeasible μ 0 0 1 1 wM wP zM zP := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [wM]; split_ifs <;> linarith
    · dsimp [wP]; split_ifs <;> linarith
    · dsimp [wM, zM]; split_ifs with hw'
      · simp
      · simpa [abs_of_neg (not_le.mp hw')] using hz0_bd
    · dsimp [wP, zP]; split_ifs with hw'
      · simpa [abs_of_nonneg hw'] using hz0_bd
      · simp
    · dsimp [zM]; split_ifs <;> linarith
    · dsimp [zM]; split_ifs <;> linarith
    · dsimp [zP]; split_ifs <;> linarith
    · dsimp [zP]; split_ifs <;> linarith
    · dsimp [zM]; split_ifs <;> linarith
    · dsimp [zP]; split_ifs <;> linarith
    · dsimp [zM, zP]; split_ifs <;> linarith
  have hwdiff : wP - wM = w := by dsimp [wP, wM]; split_ifs <;> ring
  have hzsum : zM + zP = z0 := by dsimp [zM, zP]; split_ifs <;> ring
  have hphi_eq : phi1DObj r μ d wM wP zM zP =
      (((1 / 2 : ℝ) * (r - w) ^ 2 + μ * z0 - d * w ^ 2 +
        d * (if z0 = 0 then 0 else w ^ 2 / z0) : ℝ) : EReal) := by
    have hp_eq : perspSq wP zP + perspSq wM zM =
        ((if z0 = 0 then 0 else w ^ 2 / z0 : ℝ) : EReal) := by
      by_cases hw' : 0 ≤ w
      · simp only [wP, wM, zP, zM, hw', ↓reduceIte, perspSq_zero_zero, add_zero]
        rcases eq_or_lt_of_le hz0_nn with h0 | hp
        · have h0' : w = 0 := by
            have : |w| / Real.sqrt (2 * μ) = 0 ∨ z = 0 := by
              rcases min_cases z (|w| / Real.sqrt (2 * μ)) with ⟨h, _⟩ | ⟨h, _⟩
              · exact Or.inr (by linarith)
              · exact Or.inl (by linarith)
            rcases this with h1 | h1
            · rw [div_eq_zero_iff] at h1; exact abs_eq_zero.mp (h1.resolve_right hsqrt.ne')
            · exact hw0 h1
          simp [← h0, h0']
        · simp [hp.ne', perspSq_of_pos hp]
      · simp only [wP, wM, zP, zM, hw', ↓reduceIte, perspSq_zero_zero, zero_add]
        rcases eq_or_lt_of_le hz0_nn with h0 | hp
        · have h0' : w = 0 := by
            have : |w| / Real.sqrt (2 * μ) = 0 ∨ z = 0 := by
              rcases min_cases z (|w| / Real.sqrt (2 * μ)) with ⟨h, _⟩ | ⟨h, _⟩
              · exact Or.inr (by linarith)
              · exact Or.inl (by linarith)
            rcases this with h1 | h1
            · rw [div_eq_zero_iff] at h1; exact abs_eq_zero.mp (h1.resolve_right hsqrt.ne')
            · exact hw0 h1
          simp [← h0, h0']
        · simp [hp.ne', perspSq_of_pos hp]
    rw [phi1DObj_def]
    have hsub1 : r - wP + wM = r - w := by linarith [hwdiff]
    rw [hsub1, hwdiff, hzsum, add_assoc, ← ereal_coe_mul_add_aw hd0.le, hp_eq]
    norm_cast
  have hlb0 : phiBar μ d r ≤
      (1 / 2 : ℝ) * (r - w) ^ 2 + μ * z0 - d * w ^ 2 +
        d * (if z0 = 0 then 0 else w ^ 2 / z0) := by
    have hlb : (phiBar μ d r : EReal) ≤ phi1DObj r μ d wM wP zM zP := by
      rw [← prop_relaxationHA (r := r) hμ hd0 hd1]
      exact sInf_le ⟨wM, wP, zM, zP, hnb, rfl⟩
    rwa [hphi_eq, EReal.coe_le_coe_iff] at hlb
  have hmono : μ * z0 + d * (if z0 = 0 then 0 else w ^ 2 / z0) ≤
      μ * z + d * (if z = 0 then 0 else w ^ 2 / z) := by
    by_cases hw_z : w = 0
    · have hz0_0 : z0 = 0 := by simp [z0, hw_z, hz.1]
      rw [hz0_0, hw_z]
      simp only [mul_zero, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]
      split_ifs <;> · simp only [mul_zero, add_zero]; exact mul_nonneg hμ.le hz.1
    · have hw_abs_pos : 0 < |w| := abs_pos.mpr hw_z
      have hz_pos : 0 < z := lt_of_le_of_ne hz.1 (fun h ↦ hw_z (hw0 h.symm))
      have hz0_pos : 0 < z0 := lt_min hz_pos (div_pos hw_abs_pos hsqrt)
      simp only [hz0_pos.ne', hz_pos.ne', ↓reduceIte]
      rcases eq_or_lt_of_le hz0_le_z with heq | hlt
      · rw [heq]
      · have hz0_eq : z0 = |w| / Real.sqrt (2 * μ) := by
          rcases min_cases z (|w| / Real.sqrt (2 * μ)) with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h hlt.ne
          · exact h
        have hw_sq : w ^ 2 = 2 * μ * z0 ^ 2 := by
          have h1' : |w| = Real.sqrt (2 * μ) * z0 := by rw [hz0_eq, mul_div_cancel₀ _ hsqrt.ne']
          calc w ^ 2 = |w| ^ 2 := (sq_abs w).symm
            _ = (Real.sqrt (2 * μ) * z0) ^ 2 := by rw [h1']
            _ = Real.sqrt (2 * μ) ^ 2 * z0 ^ 2 := by ring
            _ = 2 * μ * z0 ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        have hdiff : (μ * z + d * (w ^ 2 / z)) - (μ * z0 + d * (w ^ 2 / z0)) =
            ((z - z0) / (z * z0)) * (μ * z0 * (z - 2 * d * z0)) := by
          rw [hw_sq]; field_simp [hz_pos.ne', hz0_pos.ne']; ring
        have hpos1 : 0 ≤ (z - z0) / (z * z0) :=
          div_nonneg (by linarith) (mul_nonneg hz_pos.le hz0_pos.le)
        have hpos2 : 0 ≤ μ * z0 * (z - 2 * d * z0) := by
          have h2dz : 2 * d * z0 < z0 := by nlinarith
          exact mul_nonneg (mul_nonneg hμ.le hz0_pos.le) (by linarith)
        linarith [mul_nonneg hpos1 hpos2]
  refine ⟨by linarith, fun hle ↦ ?_⟩
  have hz0_eq_z : z0 = z := by
    by_contra hne
    have hlt : z0 < z := lt_of_le_of_ne hz0_le_z hne
    by_cases hw_z : w = 0
    · have hz0_0 : z0 = 0 := by simp [z0, hw_z, hz.1]
      have hz_pos : 0 < z := by linarith
      have hrhs : μ * z + d * (if z = 0 then 0 else w ^ 2 / z) = μ * z := by
        simp [hz_pos.ne', hw_z]
      have hlhs : μ * z0 + d * (if z0 = 0 then 0 else w ^ 2 / z0) = 0 := by simp [hz0_0]
      nlinarith [mul_pos hμ hz_pos]
    · have hw_abs_pos : 0 < |w| := abs_pos.mpr hw_z
      have hz_pos : 0 < z := lt_of_le_of_ne hz.1 (fun h ↦ hw_z (hw0 h.symm))
      have hz0_pos : 0 < z0 := lt_min hz_pos (div_pos hw_abs_pos hsqrt)
      have hz0_eq : z0 = |w| / Real.sqrt (2 * μ) := by
        rcases min_cases z (|w| / Real.sqrt (2 * μ)) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hlt.ne
        · exact h
      have hw_sq : w ^ 2 = 2 * μ * z0 ^ 2 := by
        have h1' : |w| = Real.sqrt (2 * μ) * z0 := by rw [hz0_eq, mul_div_cancel₀ _ hsqrt.ne']
        calc w ^ 2 = |w| ^ 2 := (sq_abs w).symm
          _ = (Real.sqrt (2 * μ) * z0) ^ 2 := by rw [h1']
          _ = Real.sqrt (2 * μ) ^ 2 * z0 ^ 2 := by ring
          _ = 2 * μ * z0 ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      have hdiff : (μ * z + d * (w ^ 2 / z)) - (μ * z0 + d * (w ^ 2 / z0)) =
          ((z - z0) / (z * z0)) * (μ * z0 * (z - 2 * d * z0)) := by
        rw [hw_sq]; field_simp [hz_pos.ne', hz0_pos.ne']; ring
      have hpos1 : 0 < (z - z0) / (z * z0) :=
        div_pos (by linarith) (mul_pos hz_pos hz0_pos)
      have hpos2 : 0 < μ * z0 * (z - 2 * d * z0) := by
        have h2dz : 2 * d * z0 < z0 := by nlinarith
        exact mul_pos (mul_pos hμ hz0_pos) (by linarith)
      have hstrict := mul_pos hpos1 hpos2
      simp only [hz0_pos.ne', hz_pos.ne', ↓reduceIte] at hlb0 hle
      linarith
  have hval_eq : (1 / 2 : ℝ) * (r - w) ^ 2 + μ * z0 - d * w ^ 2 +
      d * (if z0 = 0 then 0 else w ^ 2 / z0) = phiBar μ d r := by
    rw [hz0_eq_z] at hlb0 ⊢
    exact le_antisymm hle hlb0
  refine ⟨hz0_eq_z, hwdiff, by linarith,
    ⟨hnb.1, hnb.2.1, hnb.2.2.2.2.2.2.2.2.1, hnb.2.2.2.2.2.2.2.2.2.1,
      hnb.2.2.2.2.2.2.2.2.2.2⟩, ?_⟩
  rw [hphi_eq, hval_eq]

private lemma persp1D_eq_phiBar {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    sInf {v : EReal | ∃ w z : ℝ, (0 ≤ z ∧ z ≤ 1) ∧
      v = (((1 / 2 : ℝ) * (r - w) ^ 2 + μ * z - d * w ^ 2 : ℝ) : EReal) +
        (d : EReal) * perspSq w z} = (phiBar μ d r : EReal) := by
  apply le_antisymm
  · rw [← prop_perspectiveLoss hμ hd0 hd1, phi1D_def]
    refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ ?_
    have hz : 0 ≤ zM + zP ∧ zM + zP ≤ 1 :=
      ⟨add_nonneg hf.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1,
        hf.2.2.2.2.2.2.2.2.2.2.2⟩
    by_cases hp : perspSq wP zP = ⊤
    · rw [hv, phi1DObj_def, hp, EReal.coe_mul_top_of_pos hd0, EReal.coe_add_top,
        EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
          (EReal.mul_nonneg (EReal.coe_nonneg.mpr hd0.le) (perspSq_nonneg _ _)))]
      exact le_top
    by_cases hm : perspSq wM zM = ⊤
    · rw [hv, phi1DObj_def, hm, EReal.coe_mul_top_of_pos hd0, EReal.add_top_of_ne_bot
        (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, ne_bot_of_le_ne_bot EReal.zero_ne_bot
          (EReal.mul_nonneg (EReal.coe_nonneg.mpr hd0.le) (perspSq_nonneg _ _))⟩)]
      exact le_top
    have hP0 : zP = 0 → wP = 0 := fun h0 ↦ by
      by_contra hne; exact hp (h0 ▸ perspSq_zero_right_of_ne hne)
    have hM0 : zM = 0 → wM = 0 := fun h0 ↦ by
      by_contra hne; exact hm (h0 ▸ perspSq_zero_right_of_ne hne)
    have hpersp_le : perspSq (wP - wM) (zM + zP) ≤ perspSq wP zP + perspSq wM zM := by
      rcases eq_or_lt_of_le hf.2.2.2.2.2.2.2.2.2.2.1 with hzP0 | hzP_pos
      · have hwP0 := hP0 hzP0.symm
        rw [← hzP0, hwP0, zero_sub, add_zero, perspSq_zero_zero, zero_add]
        rcases eq_or_lt_of_le hf.2.2.2.2.2.2.2.2.2.1 with hzM0 | hzM_pos
        · simp [← hzM0, hM0 hzM0.symm]
        · rw [perspSq_of_pos hzM_pos, perspSq_of_pos hzM_pos, neg_sq]
      · rcases eq_or_lt_of_le hf.2.2.2.2.2.2.2.2.2.1 with hzM0 | hzM_pos
        · have hwM0 := hM0 hzM0.symm
          rw [← hzM0, hwM0, sub_zero, zero_add, perspSq_zero_zero, add_zero]
        · have hzsum_pos : 0 < zM + zP := add_pos hzM_pos hzP_pos
          rw [perspSq_of_pos hzsum_pos, perspSq_of_pos hzP_pos, perspSq_of_pos hzM_pos,
            ← EReal.coe_add, EReal.coe_le_coe_iff, div_le_iff₀ hzsum_pos]
          have h1' : (wP - wM) ^ 2 * (zP * zM) ≤ (wP ^ 2 * zM + wM ^ 2 * zP) * (zM + zP) := by
            nlinarith [sq_nonneg (wP * zM + wM * zP), mul_nonneg hzM_pos.le hzP_pos.le]
          calc (wP - wM) ^ 2 = ((wP - wM) ^ 2 * (zP * zM)) / (zP * zM) := by
                field_simp [hzP_pos.ne', hzM_pos.ne']
            _ ≤ ((wP ^ 2 * zM + wM ^ 2 * zP) * (zM + zP)) / (zP * zM) :=
                div_le_div_of_nonneg_right h1' (mul_nonneg hzP_pos.le hzM_pos.le)
            _ = (wP ^ 2 / zP + wM ^ 2 / zM) * (zM + zP) := by
                field_simp [hzP_pos.ne', hzM_pos.ne']
    have hmem : (((1 / 2 : ℝ) * (r - (wP - wM)) ^ 2 + μ * (zM + zP) -
          d * (wP - wM) ^ 2 : ℝ) : EReal) + (d : EReal) * perspSq (wP - wM) (zM + zP) ∈
        {v : EReal | ∃ w z : ℝ, (0 ≤ z ∧ z ≤ 1) ∧
          v = (((1 / 2 : ℝ) * (r - w) ^ 2 + μ * z - d * w ^ 2 : ℝ) : EReal) +
            (d : EReal) * perspSq w z} := ⟨wP - wM, zM + zP, hz, rfl⟩
    refine (sInf_le hmem).trans ?_
    rw [hv, phi1DObj_def]
    have h1 : (((1 / 2 : ℝ) * (r - (wP - wM)) ^ 2 + μ * (zM + zP) -
          d * (wP - wM) ^ 2 : ℝ) : EReal) =
        (((1 / 2 : ℝ) * (r - wP + wM) ^ 2 + μ * (zM + zP) - d * (wP - wM) ^ 2 : ℝ) : EReal) := by
      congr 1; ring
    rw [h1, add_assoc]
    refine add_le_add_right ?_ _
    calc (d : EReal) * perspSq (wP - wM) (zM + zP)
        ≤ (d : EReal) * (perspSq wP zP + perspSq wM zM) :=
          mul_le_mul_of_nonneg_left hpersp_le (EReal.coe_nonneg.mpr hd0.le)
      _ = (d : EReal) * perspSq wP zP + (d : EReal) * perspSq wM zM :=
          ereal_coe_mul_add_aw hd0.le _ _
  · refine le_sInf fun v ⟨w, z, hz, hv⟩ ↦ ?_
    rw [hv]
    by_cases htop : perspSq w z = ⊤
    · rw [htop, EReal.coe_mul_top_of_pos hd0, EReal.coe_add_top]
      exact le_top
    have hw0 : z = 0 → w = 0 := fun h0 ↦ by
      by_contra hne; exact htop (h0 ▸ perspSq_zero_right_of_ne hne)
    have hpersp_eq : perspSq w z = ((if z = 0 then 0 else w ^ 2 / z : ℝ) : EReal) := by
      rcases eq_or_lt_of_le hz.1 with h0 | hp
      · simp [← h0, hw0 h0.symm]
      · simp [hp.ne', perspSq_of_pos hp]
    rw [hpersp_eq, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact (persp1D_term_strict_gap hμ hd0 hd1 hz hw0).1

private lemma perspHAObj_eq_top_of_term_top {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) (hμ : 0 ≤ μ) {d : Fin n → ℝ} (hd0 : ∀ i, 0 < d i)
    (β : EuclideanSpace ℝ (Fin p)) (w z wM wP zM zP : Fin n → ℝ)
    (hz : ∀ i, 0 ≤ z i) (i : Fin n)
    (htop : perspSq (wP i) (zP i) = ⊤ ∨ perspSq (wM i) (zM i) = ⊤) :
    perspHAObj X y lam μ d β w z wM wP zM zP = ⊤ := by
  have hterm_top : (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) +
      (d i : EReal) * perspSq (wM i) (zM i)) = ⊤ := by
    rcases htop with hP | hM
    · rw [hP, EReal.coe_mul_top_of_pos (hd0 i), EReal.coe_add_top,
        EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
          (EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd0 i).le) (perspSq_nonneg _ _)))]
    · rw [hM, EReal.coe_mul_top_of_pos (hd0 i), EReal.add_top_of_ne_bot
        (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, ne_bot_of_le_ne_bot EReal.zero_ne_bot
          (EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd0 i).le) (perspSq_nonneg _ _))⟩)]
  have hbig : ∑ j, (((μ * z j : ℝ) : EReal) + (d j : EReal) * perspSq (wP j) (zP j) +
      (d j : EReal) * perspSq (wM j) (zM j)) = ⊤ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hterm_top]
    refine EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
      (Finset.sum_nonneg fun j _ ↦ ?_))
    have h1 := EReal.coe_nonneg.mpr (mul_nonneg hμ (hz j))
    have h2 := EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd0 j).le)
      (perspSq_nonneg (wP j) (zP j))
    have h3 := EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd0 j).le)
      (perspSq_nonneg (wM j) (zM j))
    exact add_nonneg (add_nonneg h1 h2) h3
  rw [perspHAObj_def, hbig, EReal.coe_add_top]

private lemma perspObj_eq_top_of_term_top {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) (hμ : 0 ≤ μ) {d : Fin n → ℝ} (hd0 : ∀ i, 0 < d i)
    (β : EuclideanSpace ℝ (Fin p)) (w z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) (i : Fin n)
    (htop : perspSq (w i) (z i) = ⊤) :
    perspObj X y lam μ d β w z = ⊤ := by
  have hterm_top : (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (w i) (z i)) = ⊤ := by
    rw [htop, EReal.coe_mul_top_of_pos (hd0 i), EReal.coe_add_top]
  have hbig : ∑ j, (((μ * z j : ℝ) : EReal) + (d j : EReal) * perspSq (w j) (z j)) = ⊤ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hterm_top]
    refine EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
      (Finset.sum_nonneg fun j _ ↦ ?_))
    exact add_nonneg (EReal.coe_nonneg.mpr (mul_nonneg hμ (hz j)))
      (EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd0 j).le) (perspSq_nonneg (w j) (z j)))
  rw [perspObj_def, hbig, EReal.coe_add_top]

private lemma perspObj_le_perspHAObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (hμ : 0 < μ) {d : Fin n → ℝ} (hd0 : ∀ i, 0 < d i)
    (β : EuclideanSpace ℝ (Fin p)) (w z wM wP zM zP : Fin n → ℝ)
    (hf : IsPerspHARelaxFeasible X y μ β w z wM wP zM zP) :
    perspObj X y lam μ d β w z ≤ perspHAObj X y lam μ d β w z wM wP zM zP := by
  by_cases htop : ∃ i, perspSq (wP i) (zP i) = ⊤ ∨ perspSq (wM i) (zM i) = ⊤
  · obtain ⟨i, hi⟩ := htop
    rw [perspHAObj_eq_top_of_term_top X y lam μ hμ.le hd0 β w z wM wP zM zP
      (fun j ↦ (hf.1 j).1.1) i hi]
    exact le_top
  · push Not at htop
    have hP0 : ∀ i, zP i = 0 → wP i = 0 := fun i hi ↦ by
      by_contra hne; exact (htop i).1 (hi ▸ perspSq_zero_right_of_ne hne)
    have hM0 : ∀ i, zM i = 0 → wM i = 0 := fun i hi ↦ by
      by_contra hne; exact (htop i).2 (hi ▸ perspSq_zero_right_of_ne hne)
    have hpersp_le : ∀ i,
        perspSq (w i) (z i) ≤ perspSq (wP i) (zP i) + perspSq (wM i) (zM i) := by
      intro i
      rw [(hf.2.2.2.2 i).1, (hf.2.2.2.2 i).2]
      rcases eq_or_lt_of_le (hf.1 i).2.2.1 with hzP0 | hzP_pos
      · rw [← hzP0, hP0 i hzP0.symm, zero_sub, zero_add, perspSq_zero_zero, zero_add]
        rcases eq_or_lt_of_le (hf.1 i).2.1.1 with hzM0 | hzM_pos
        · simp [← hzM0, hM0 i hzM0.symm]
        · rw [perspSq_of_pos hzM_pos, perspSq_of_pos hzM_pos, neg_sq]
      · rcases eq_or_lt_of_le (hf.1 i).2.1.1 with hzM0 | hzM_pos
        · rw [← hzM0, hM0 i hzM0.symm, sub_zero, add_zero, perspSq_zero_zero, add_zero]
        · have hzsum_pos : 0 < zP i + zM i := add_pos hzP_pos hzM_pos
          rw [perspSq_of_pos hzsum_pos, perspSq_of_pos hzP_pos, perspSq_of_pos hzM_pos,
            ← EReal.coe_add, EReal.coe_le_coe_iff, div_le_iff₀ hzsum_pos]
          have h1' : (wP i - wM i) ^ 2 * (zP i * zM i) ≤
              (wP i ^ 2 * zM i + wM i ^ 2 * zP i) * (zP i + zM i) := by
            nlinarith [sq_nonneg (wP i * zM i + wM i * zP i),
              mul_nonneg hzM_pos.le hzP_pos.le]
          calc (wP i - wM i) ^ 2
              = ((wP i - wM i) ^ 2 * (zP i * zM i)) / (zP i * zM i) := by
                field_simp [hzP_pos.ne', hzM_pos.ne']
            _ ≤ ((wP i ^ 2 * zM i + wM i ^ 2 * zP i) * (zP i + zM i)) / (zP i * zM i) :=
                div_le_div_of_nonneg_right h1' (mul_nonneg hzP_pos.le hzM_pos.le)
            _ = (wP i ^ 2 / zP i + wM i ^ 2 / zM i) * (zP i + zM i) := by
                field_simp [hzP_pos.ne', hzM_pos.ne']
    rw [perspObj_def, perspHAObj_def]
    refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
    rw [add_assoc]
    refine add_le_add_right ?_ _
    calc (d i : EReal) * perspSq (w i) (z i)
        ≤ (d i : EReal) * (perspSq (wP i) (zP i) + perspSq (wM i) (zM i)) :=
          mul_le_mul_of_nonneg_left (hpersp_le i) (EReal.coe_nonneg.mpr (hd0 i).le)
      _ = (d i : EReal) * perspSq (wP i) (zP i) + (d i : EReal) * perspSq (wM i) (zM i) :=
          ereal_coe_mul_add_aw (hd0 i).le _ _

/-- Global root-node continuous-relaxation equivalence: for `0 < μ` and `∀ i, 0 < d i < 1/2`, the
projected continuous relaxation of `perspObj` over `z ∈ [0, 1]^n` equals `fR X y lam μ 0 0 1 1 d β`
at every `β`, and both coincide with `(λ/2)‖β‖² + ∑ i, φ̄(y_i - ⟨x_i, β⟩; μ, d_i)`. -/
theorem corollary_persp_perspHA_relax_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) {d : Fin n → ℝ} (hd0 : ∀ i, 0 < d i)
    (hd1 : ∀ i, d i < 1 / 2) :
    (∀ β : EuclideanSpace ℝ (Fin p),
      sInf {v : EReal | ∃ w z : Fin n → ℝ,
        IsPerspRelaxFeasible z ∧ v = perspObj X y lam μ d β w z} =
        fR X y lam μ 0 0 1 1 d β ∧
      fR X y lam μ 0 0 1 1 d β =
        (((lam / 2) * ‖β‖ ^ 2 + ∑ i, phiBar μ (d i) (residual X y β i) : ℝ) : EReal)) ∧
    sInf {v : EReal | ∃ (β : EuclideanSpace ℝ (Fin p)) (w z : Fin n → ℝ),
      IsPerspRelaxFeasible z ∧ v = perspObj X y lam μ d β w z} =
    sInf {v : EReal | ∃ (β : EuclideanSpace ℝ (Fin p)) (w z wM wP zM zP : Fin n → ℝ),
      IsPerspHARelaxFeasible X y μ β w z wM wP zM zP ∧
        v = perspHAObj X y lam μ d β w z wM wP zM zP} := by
  classical
  have hpoint : ∀ β : EuclideanSpace ℝ (Fin p),
      sInf {v : EReal | ∃ w z : Fin n → ℝ,
        IsPerspRelaxFeasible z ∧ v = perspObj X y lam μ d β w z} =
        fR X y lam μ 0 0 1 1 d β ∧
      fR X y lam μ 0 0 1 1 d β =
        (((lam / 2) * ‖β‖ ^ 2 + ∑ i, phiBar μ (d i) (residual X y β i) : ℝ) : EReal) := by
    intro β
    have hfR : fR X y lam μ 0 0 1 1 d β =
        (((lam / 2) * ‖β‖ ^ 2 + ∑ i, phiBar μ (d i) (residual X y β i) : ℝ) : EReal) := by
      rw [fR_def]
      have hsum : ∑ i, phi1D (residual X y β i) μ ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i)
            ((1 : Fin n → ℝ) i) ((1 : Fin n → ℝ) i) (d i) =
          ((∑ i, phiBar μ (d i) (residual X y β i) : ℝ) : EReal) := by
        rw [ereal_coe_sum_aw]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simpa using prop_perspectiveLoss (r := residual X y β i) hμ (hd0 i) (hd1 i)
      rw [hsum, ← EReal.coe_add]
    refine ⟨?_, hfR⟩
    rw [hfR]
    apply le_antisymm
    · rw [← hfR, prop_fR_separable X y lam μ hμ.le 0 0 1 1 d (fun i ↦ (hd0 i).le) β]
      refine le_sInf fun v ⟨w, z, wM, wP, zM, zP, hf, _, hv⟩ ↦ ?_
      have hmem : perspObj X y lam μ d β w z ∈
          {v : EReal | ∃ w z : Fin n → ℝ, IsPerspRelaxFeasible z ∧
            v = perspObj X y lam μ d β w z} := ⟨w, z, fun i ↦ (hf.1 i).1, rfl⟩
      exact (sInf_le hmem).trans (hv ▸ perspObj_le_perspHAObj X y lam μ hμ hd0 β w z wM wP zM zP hf)
    · refine le_sInf fun v ⟨w, z, hz, hv⟩ ↦ ?_
      have htq : tildeQuadPart X y lam d β w =
          (lam / 2) * ‖β‖ ^ 2 + (1 / 2 : ℝ) * ∑ i, (residual X y β i - w i) ^ 2 -
            ∑ i, d i * (w i) ^ 2 := by
        linarith [tildeQuadPart_add_sum_sq X y lam d β w]
      rw [hv, perspObj_def, htq]
      have hterm : (((lam / 2) * ‖β‖ ^ 2 +
            (1 / 2 : ℝ) * ∑ i, (residual X y β i - w i) ^ 2 - ∑ i, d i * (w i) ^ 2 : ℝ) : EReal) +
          ∑ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (w i) (z i)) =
          (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) +
            ∑ i, ((((1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 + μ * z i -
              d i * (w i) ^ 2 : ℝ) : EReal) + (d i : EReal) * perspSq (w i) (z i)) := by
        have h2' : (lam / 2) * ‖β‖ ^ 2 +
            (1 / 2 : ℝ) * ∑ i, (residual X y β i - w i) ^ 2 - ∑ i, d i * (w i) ^ 2 =
            (lam / 2) * ‖β‖ ^ 2 +
              ∑ i, ((1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 - d i * (w i) ^ 2) := by
          rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
        have h1' : (((lam / 2) * ‖β‖ ^ 2 + ∑ i, ((1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 -
              d i * (w i) ^ 2) : ℝ) : EReal) =
            (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) +
              ∑ i, (((1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 -
                d i * (w i) ^ 2 : ℝ) : EReal) := by
          rw [EReal.coe_add, ereal_coe_sum_aw]
        rw [h2', h1', add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← add_assoc, ← EReal.coe_add]
        congr 2; ring
      rw [hterm, EReal.coe_add, ereal_coe_sum_aw]
      refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
      rw [← persp1D_eq_phiBar hμ (hd0 i) (hd1 i)]
      exact sInf_le ⟨w i, z i, hz i, rfl⟩
  refine ⟨hpoint, ?_⟩
  apply le_antisymm
  · refine le_sInf fun v ⟨β, w, z, wM, wP, zM, zP, hf, hv⟩ ↦ ?_
    have hle1 : fR X y lam μ 0 0 1 1 d β ≤ v := by
      rw [prop_fR_separable X y lam μ hμ.le 0 0 1 1 d (fun i ↦ (hd0 i).le) β]
      exact sInf_le ⟨w, z, wM, wP, zM, zP, hf, fun i ↦
        ⟨(hf.1 i).2.1.1, (hf.1 i).2.1.2, (hf.1 i).2.2.1, (hf.1 i).2.2.2⟩, hv⟩
    rw [← (hpoint β).1] at hle1
    refine le_trans ?_ hle1
    refine le_sInf fun u ⟨w', z', hz', hu⟩ ↦ sInf_le ⟨β, w', z', hz', hu⟩
  · refine le_sInf fun v ⟨β, w, z, hz, hv⟩ ↦ ?_
    have hle1 : fR X y lam μ 0 0 1 1 d β ≤ v := by
      rw [← (hpoint β).1]
      exact sInf_le ⟨w, z, hz, hv⟩
    rw [prop_fR_separable X y lam μ hμ.le 0 0 1 1 d (fun i ↦ (hd0 i).le) β] at hle1
    refine le_trans ?_ hle1
    refine le_sInf fun u ⟨w', z', wM, wP, zM, zP, hf, _, hu⟩ ↦
      sInf_le ⟨β, w', z', wM, wP, zM, zP, hf, hu⟩

/-- Optimal-solution coincidence in Corollary 2: under `0 < μ` and `∀ i, 0 < d i < 1/2`, a
tuple `(β, w, z)` is globally optimal for the continuous relaxation of `(5)` if and only if
there exist `(wM, wP, zM, zP)` making `(β, w, z, wM, wP, zM, zP)` globally optimal for the
continuous relaxation of `(9)` (`eq:LTS_perspHA`). -/
theorem corollary_persp_perspHA_relax_sol_iff {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) {d : Fin n → ℝ}
    (hd0 : ∀ i, 0 < d i) (hd1 : ∀ i, d i < 1 / 2)
    (β : EuclideanSpace ℝ (Fin p)) (w z : Fin n → ℝ) :
    IsPerspRelaxOptimal X y lam μ d β w z ↔
      ∃ wM wP zM zP : Fin n → ℝ,
        IsPerspHARelaxOptimal X y lam μ d β w z wM wP zM zP := by
  classical
  constructor
  · rintro ⟨hz, hfin, hopt⟩
    have hw0 : ∀ i, z i = 0 → w i = 0 := fun i hi ↦ by
      by_contra hne
      exact hfin (perspObj_eq_top_of_term_top X y lam μ hμ.le hd0 β w z
        (fun j ↦ (hz j).1) i (hi ▸ perspSq_zero_right_of_ne hne))
    have hpersp_coe : perspObj X y lam μ d β w z =
        (((lam / 2) * ‖β‖ ^ 2 + ∑ i, ((1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 +
          μ * z i - d i * (w i) ^ 2 +
          d i * (if z i = 0 then 0 else (w i) ^ 2 / z i)) : ℝ) : EReal) := by
      have htq : tildeQuadPart X y lam d β w =
          (lam / 2) * ‖β‖ ^ 2 + (1 / 2 : ℝ) * ∑ i, (residual X y β i - w i) ^ 2 -
            ∑ i, d i * (w i) ^ 2 := by
        linarith [tildeQuadPart_add_sum_sq X y lam d β w]
      have hpsq : ∀ i, perspSq (w i) (z i) =
          ((if z i = 0 then 0 else (w i) ^ 2 / z i : ℝ) : EReal) := fun i ↦ by
        rcases eq_or_lt_of_le (hz i).1 with h0 | hp
        · simp [← h0, hw0 i h0.symm]
        · simp [hp.ne', perspSq_of_pos hp]
      rw [perspObj_def, htq]
      have h2' : (lam / 2) * ‖β‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ i, (residual X y β i - w i) ^ 2 - ∑ i, d i * (w i) ^ 2 =
          (lam / 2) * ‖β‖ ^ 2 +
            ∑ i, ((1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 - d i * (w i) ^ 2) := by
        rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
      rw [h2', EReal.coe_add, EReal.coe_add, ereal_coe_sum_aw, ereal_coe_sum_aw, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hpsq i, ← EReal.coe_mul, ← add_assoc, ← EReal.coe_add, ← EReal.coe_add]
      congr 1; ring
    have hle_sInf : perspObj X y lam μ d β w z ≤
        sInf {v : EReal | ∃ w' z' : Fin n → ℝ,
          IsPerspRelaxFeasible z' ∧ v = perspObj X y lam μ d β w' z'} :=
      le_sInf fun v ⟨w', z', hz', hv⟩ ↦ hv ▸ hopt β w' z' hz'
    rw [((corollary_persp_perspHA_relax_eq X y lam hμ hd0 hd1).1 β).1,
      ((corollary_persp_perspHA_relax_eq X y lam hμ hd0 hd1).1 β).2,
      hpersp_coe, EReal.coe_le_coe_iff] at hle_sInf
    have hsum_le : ∑ i, ((1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 +
        μ * z i - d i * (w i) ^ 2 +
        d i * (if z i = 0 then 0 else (w i) ^ 2 / z i)) ≤
        ∑ i, phiBar μ (d i) (residual X y β i) := by linarith
    have hi_le : ∀ i, (1 / 2 : ℝ) * (residual X y β i - w i) ^ 2 +
        μ * z i - d i * (w i) ^ 2 +
        d i * (if z i = 0 then 0 else (w i) ^ 2 / z i) ≤
        phiBar μ (d i) (residual X y β i) := fun i ↦ by
      by_contra! hgt
      have hlt := Finset.sum_lt_sum
        (fun j _ ↦ (persp1D_term_strict_gap hμ (hd0 j) (hd1 j) (hz j) (hw0 j)).1)
        ⟨i, Finset.mem_univ i, hgt⟩
      linarith
    let z0 : Fin n → ℝ := fun i ↦ min (z i) (|w i| / Real.sqrt (2 * μ))
    let wP : Fin n → ℝ := fun i ↦ if 0 ≤ w i then w i else 0
    let wM : Fin n → ℝ := fun i ↦ if 0 ≤ w i then 0 else -w i
    let zP : Fin n → ℝ := fun i ↦ if 0 ≤ w i then z0 i else 0
    let zM : Fin n → ℝ := fun i ↦ if 0 ≤ w i then 0 else z0 i
    have hgap : ∀ i, z0 i = z i ∧ wP i - wM i = w i ∧ zM i + zP i = z i ∧
        IsPhi1DNoCutsFeasible (wM i) (wP i) (zM i) (zP i) ∧
        phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i) =
          (phiBar μ (d i) (residual X y β i) : EReal) := fun i ↦
      (persp1D_term_strict_gap hμ (hd0 i) (hd1 i) (hz i) (hw0 i)).2 (hi_le i)
    have h1d : ∀ i,
        IsPhi1DFeasible (residual X y β i) μ 0 0 1 1 (wM i) (wP i) (zM i) (zP i) := fun i ↦
      isPhi1DFeasible_of_noCuts_opt hμ (hd0 i) (hd1 i) (hgap i).2.2.2.1 (hgap i).2.2.2.2.le
    have hfeas_ha : IsPerspHARelaxFeasible X y μ β w z wM wP zM zP := by
      refine ⟨fun i ↦ ⟨hz i, ⟨(h1d i).2.2.2.2.2.2.2.2.2.1, (h1d i).2.2.2.2.2.2.1⟩,
        ⟨(h1d i).2.2.2.2.2.2.2.2.2.2.1, (h1d i).2.2.2.2.2.2.2.2.1⟩⟩,
        fun i ↦ ⟨(h1d i).1, (h1d i).2.1⟩,
        fun i ↦ ⟨(h1d i).2.2.1, (h1d i).2.2.2.1⟩,
        fun i ↦ ?_,
        fun i ↦ ⟨by linarith [(hgap i).2.2.1], (hgap i).2.1.symm⟩⟩
      have h5 := (h1d i).2.2.2.2.1
      rwa [show residual X y β i - wP i + wM i = residual X y β i - w i by
        rw [← (hgap i).2.1]; ring] at h5
    have hobj_eq : perspHAObj X y lam μ d β w z wM wP zM zP = perspObj X y lam μ d β w z := by
      rw [perspHAObj_def, perspObj_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_assoc, ← ereal_coe_mul_add_aw (hd0 i).le]
      congr 2
      by_cases hw_nn : 0 ≤ w i
      · simp [wP, wM, zP, zM, hw_nn, (hgap i).1]
      · have hneg_sq : perspSq (-w i) (z i) = perspSq (w i) (z i) := by
          simp only [perspSq_def, neg_sq, neg_eq_zero]
        simp [wP, wM, zP, zM, hw_nn, (hgap i).1, hneg_sq]
    refine ⟨wM, wP, zM, zP, hfeas_ha, ?_, fun β' w' z' wM' wP' zM' zP' hf' ↦ ?_⟩
    · rwa [hobj_eq]
    · rw [hobj_eq]
      exact (hopt β' w' z' fun i ↦ (hf'.1 i).1).trans
        (perspObj_le_perspHAObj X y lam μ hμ hd0 β' w' z' wM' wP' zM' zP' hf')
  · rintro ⟨wM, wP, zM, zP, hfeas_ha, hfin_ha, hopt_ha⟩
    have hle_obj := perspObj_le_perspHAObj X y lam μ hμ hd0 β w z wM wP zM zP hfeas_ha
    refine ⟨fun i ↦ (hfeas_ha.1 i).1,
      (hle_obj.trans_lt (lt_top_iff_ne_top.mpr hfin_ha)).ne,
      fun β' w' z' hz' ↦ ?_⟩
    have hle_sInf : perspHAObj X y lam μ d β w z wM wP zM zP ≤
        sInf {v : EReal | ∃ (β'' : EuclideanSpace ℝ (Fin p)) (w'' z'' wM'' wP'' zM'' zP'' :
          Fin n → ℝ), IsPerspHARelaxFeasible X y μ β'' w'' z'' wM'' wP'' zM'' zP'' ∧
            v = perspHAObj X y lam μ d β'' w'' z'' wM'' wP'' zM'' zP''} :=
      le_sInf fun v ⟨β'', w'', z'', wM'', wP'', zM'', zP'', hf'', hv''⟩ ↦
        hv'' ▸ hopt_ha β'' w'' z'' wM'' wP'' zM'' zP'' hf''
    rw [← (corollary_persp_perspHA_relax_eq X y lam hμ hd0 hd1).2] at hle_sInf
    exact hle_obj.trans (hle_sInf.trans (sInf_le ⟨β', w', z', hz', rfl⟩))

/-- Strict branching tightening: when a node variable is branched to zero (`z^- = z^+ = 0`) at
residual `r = 2`, `μ = 1/2`, `d = 1/4` (`|r| > √(2μ)`), the standard perspective subproblem
`z = 0` remains finite (`2`), whereas the hyperplane-arrangement subproblem `phi1D` detects
infeasibility (`⊤`). -/
theorem branched_strict_tightening :
    phi1D 2 (1 / 2) 0 0 0 0 (1 / 4) = ⊤ ∧
      (((1 / 2 : ℝ) * (2 - 0) ^ 2 + (1 / 2 : ℝ) * 0 - (1 / 4 : ℝ) * 0 ^ 2 : ℝ) : EReal) +
        ((1 / 4 : ℝ) : EReal) * perspSq 0 0 = ((2 : ℝ) : EReal) := by
  constructor
  · rw [phi1D_def, sInf_eq_top]
    rintro v ⟨wM, wP, zM, zP, hf, rfl⟩
    have hzM0 : zM = 0 := le_antisymm hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.1
    have hzP0 : zP = 0 := le_antisymm hf.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1
    have hband := hf.2.2.2.2.1
    rw [hzM0, hzP0] at hband
    have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
    rw [hsqrt] at hband
    have hw_ne : wP ≠ 0 ∨ wM ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [h0.1, h0.2] at hband
      norm_num at hband
    have hd : (0 : ℝ) < 1 / 4 := by norm_num
    rcases hw_ne with hwP | hwM
    · have hnb : ((1 / 4 : ℝ) : EReal) * perspSq wM zM ≠ ⊥ := by
        have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr hd.le) (perspSq_nonneg wM zM)
        intro hb; rw [hb] at h0; exact absurd h0 (by decide)
      rw [phi1DObj_def, hzP0, perspSq_zero_right_of_ne hwP, EReal.coe_mul_top_of_pos hd,
        EReal.coe_add_top, EReal.top_add_of_ne_bot hnb]
    · have hnb : ((1 / 4 : ℝ) : EReal) * perspSq wP zP ≠ ⊥ := by
        have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr hd.le) (perspSq_nonneg wP zP)
        intro hb; rw [hb] at h0; exact absurd h0 (by decide)
      rw [phi1DObj_def, hzM0, perspSq_zero_right_of_ne hwM, EReal.coe_mul_top_of_pos hd]
      exact EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hnb⟩)
  · simp only [perspSq_zero_zero, mul_zero, add_zero, sub_zero]
    congr 1; norm_num

/-! ### Literal `w ∈ ℝ_+^n` nonnegativity counterexample -/

/-- Literal integer feasibility when the auxiliary residual vector `w` is restricted to `ℝ_+^n`. -/
def IsLiteralNonnegWIntFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (μ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (w z wM wP zM zP : Fin n → ℝ) : Prop :=
  IsPerspHAIntFeasible X y μ β w z wM wP zM zP ∧ ∀ i, 0 ≤ w i

/-- Full-column-rank `2 × 1` design matrix for the `w ∈ ℝ_+^n` domain counterexample. -/
def erratum2X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]

/-- Response vector with a negative outlier for the `w ∈ ℝ_+^n` domain counterexample. -/
def erratum2Y : Fin 2 → ℝ := ![-2, 0]

/-- Positive perspective diagonal weights for the `w ∈ ℝ_+^n` domain counterexample. -/
def erratum2D : Fin 2 → ℝ := ![1 / 6, 1 / 6]

private lemma erratum2_perspHAObj_top_of_not_hfin {β : EuclideanSpace ℝ (Fin 1)}
    {w z wM wP zM zP : Fin 2 → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hfin : ¬ ((∀ i, zP i = 0 → wP i = 0) ∧ (∀ i, zM i = 0 → wM i = 0))) :
    perspHAObj erratum2X erratum2Y 2 (1 / 2) erratum2D β w z wM wP zM zP = ⊤ := by
  have hd_pos : ∀ i : Fin 2, 0 < erratum2D i := fun i ↦ by fin_cases i <;> simp [erratum2D]
  push Not at hfin
  have hex : ∃ i, perspSq (wP i) (zP i) = ⊤ ∨ perspSq (wM i) (zM i) = ⊤ := by
    by_cases h1 : ∀ i, zP i = 0 → wP i = 0
    · obtain ⟨i, hz0, hw0⟩ := hfin h1
      exact ⟨i, Or.inr (hz0 ▸ perspSq_zero_right_of_ne hw0)⟩
    · push Not at h1; obtain ⟨i, hz0, hw0⟩ := h1
      exact ⟨i, Or.inl (hz0 ▸ perspSq_zero_right_of_ne hw0)⟩
  obtain ⟨i, hi⟩ := hex
  exact perspHAObj_eq_top_of_term_top erratum2X erratum2Y 2 (1 / 2) (by norm_num) hd_pos
    β w z wM wP zM zP hz i hi

private lemma erratum2_beta_le_neg_one_of_hfin {β : EuclideanSpace ℝ (Fin 1)}
    {w z wM wP zM zP : Fin 2 → ℝ}
    (hfeas : IsLiteralNonnegWIntFeasible erratum2X erratum2Y (1 / 2) β w z wM wP zM zP)
    (hfin : (∀ i, zP i = 0 → wP i = 0) ∧ (∀ i, zM i = 0 → wM i = 0)) :
    β 0 ≤ -1 := by
  rcases hfeas with ⟨hf, hw_nn⟩
  have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have hP0_or_1 := hf.2.2.1 0
  have hM0_or_1 := hf.2.1 0
  have hz0_or_1 := hf.1 0
  have hz_sum := (hf.2.2.2.2.2.2 0).1
  have hw_eq := (hf.2.2.2.2.2.2 0).2
  have hlinM := (hf.2.2.2.2.1 0).1
  have hband := hf.2.2.2.2.2.1 0
  rw [hsqrt] at hlinM hband
  have hw0_nn := hw_nn 0
  have hres0 : residual erratum2X erratum2Y β 0 = -2 - β 0 := by
    simp [residual_def, erratum2X, erratum2Y]
  rcases hP0_or_1 with hzP0 | hzP1 <;> rcases hM0_or_1 with hzM0 | hzM1
  · have hwP0 := hfin.1 0 hzP0
    have hwM0 := hfin.2 0 hzM0
    rw [hzP0, hzM0, hw_eq, hwP0, hwM0, hres0] at hband
    simp only [sub_zero, sub_self, mul_one] at hband
    linarith [(abs_le.mp hband).1]
  · have hwP0 := hfin.1 0 hzP0
    have hwM1 : 1 ≤ wM 0 := by linarith
    linarith
  · have hwM0 := hfin.2 0 hzM0
    rw [hzP1, hzM0, sub_zero, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero, hres0] at hband
    linarith
  · exfalso; rcases hz0_or_1 with hz0 | hz1 <;> linarith

/-- On the full-column-rank `2 × 1` instance `erratum2X = Matrix.of ![![1], ![1]]`,
`erratum2Y = ![-2, 0]` with `lam = 2`, `μ = 1/2`, `d = ![1/6, 1/6]`, the unique negative-outlier
LTS minimizer `(β = 0, z = ![1, 0])` has finite optimal objective `1/2` in the signed-`w`
formulation, whereas imposing `0 ≤ w i` forces `perspHAObj ≥ 1` globally over all
`(β, w, z, wM, wP, zM, zP)` and `perspHAObj = ⊤` at `β = 0` for every `z`. -/
theorem erratum2_nonneg_w_counterexample :
    Function.Injective erratum2X.mulVec ∧
    IsLTSOptimal erratum2X erratum2Y 2 (1 / 2) 0 ![1, 0] ∧
    ltsObj erratum2X erratum2Y 2 (1 / 2) 0 ![1, 0] = 1 / 2 ∧
    (∃ w z wM wP zM zP : Fin 2 → ℝ,
      z = ![1, 0] ∧
      IsPerspHAIntFeasible erratum2X erratum2Y (1 / 2) 0 w z wM wP zM zP ∧
      perspHAObj erratum2X erratum2Y 2 (1 / 2) erratum2D 0 w z wM wP zM zP =
        ((1 / 2 : ℝ) : EReal)) ∧
    (∀ (β : EuclideanSpace ℝ (Fin 1)) (w z wM wP zM zP : Fin 2 → ℝ),
      IsLiteralNonnegWIntFeasible erratum2X erratum2Y (1 / 2) β w z wM wP zM zP →
      ((1 : ℝ) : EReal) ≤ perspHAObj erratum2X erratum2Y 2 (1 / 2) erratum2D β w z wM wP zM zP) ∧
    (∀ (w z wM wP zM zP : Fin 2 → ℝ),
      IsLiteralNonnegWIntFeasible erratum2X erratum2Y (1 / 2) 0 w z wM wP zM zP →
      perspHAObj erratum2X erratum2Y 2 (1 / 2) erratum2D 0 w z wM wP zM zP = ⊤) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have h0 := congrFun huv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, erratum2X, Matrix.of_apply,
      Matrix.cons_val_zero, one_mul] at h0
    ext i; fin_cases i; exact h0
  · refine ⟨fun i ↦ by fin_cases i <;> simp, fun β' z' hz' ↦ ?_⟩
    have hopt_val : ltsObj erratum2X erratum2Y 2 (1 / 2) 0 ![1, 0] = 1 / 2 := by
      simp [ltsObj_def, residual_def, erratum2X, erratum2Y, Fin.sum_univ_two]
    rw [hopt_val, ltsObj_def]
    have hnorm : ‖β'‖ ^ 2 = (β' 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [sq]
    have hres0 : residual erratum2X erratum2Y β' 0 = -2 - β' 0 := by
      simp [residual_def, erratum2X, erratum2Y]
    have hres1 : residual erratum2X erratum2Y β' 1 = -β' 0 := by
      simp [residual_def, erratum2X, erratum2Y]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hnorm, hres0, hres1]
    rcases hz' 0 with hz0 | hz0 <;> rcases hz' 1 with hz1 | hz1 <;> rw [hz0, hz1] <;>
      nlinarith [sq_nonneg (β' 0 + 2), sq_nonneg (β' 0 + 1), sq_nonneg (β' 0)]
  · simp [ltsObj_def, residual_def, erratum2X, erratum2Y, Fin.sum_univ_two]
  · refine ⟨![-2, 0], ![1, 0], ![2, 0], ![0, 0], ![1, 0], ![0, 0], rfl, ?_, ?_⟩
    · refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp,
        fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
      · intro i; fin_cases i
        · simp [residual_def, erratum2X, erratum2Y]
        · simp [residual_def, erratum2X, erratum2Y]
      · intro i; fin_cases i <;> norm_num
    · have htq : tildeQuadPart erratum2X erratum2Y 2 erratum2D 0 ![-2, 0] = -(2 / 3) := by
        have h1 := tildeQuadPart_add_sum_sq erratum2X erratum2Y 2 erratum2D 0 ![-2, 0]
        have hres : ∑ i : Fin 2, (residual erratum2X erratum2Y 0 i - ![-2, 0] i) ^ 2 = 0 := by
          simp [residual_def, erratum2X, erratum2Y]
        have hd : ∑ i : Fin 2, erratum2D i * ((![-2, 0] : Fin 2 → ℝ) i) ^ 2 = 2 / 3 := by
          simp [Fin.sum_univ_two, erratum2D]; norm_num
        rw [hres, hd] at h1
        simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h1
        linarith
      rw [perspHAObj_def, htq, Fin.sum_univ_two]
      simp only [erratum2D, Matrix.cons_val_zero, Matrix.cons_val_one, perspSq_zero_zero,
        perspSq_of_pos zero_lt_one, mul_zero, add_zero]
      norm_cast; norm_num
  · intro β w z wM wP zM zP hfeas
    have hrelax := hfeas.1.isPerspHARelaxFeasible
    by_cases hfin : (∀ i, zP i = 0 → wP i = 0) ∧ (∀ i, zM i = 0 → wM i = 0)
    · have hβ := erratum2_beta_le_neg_one_of_hfin hfeas hfin
      have hd_nn : ∀ i : Fin 2, 0 ≤ erratum2D i := fun i ↦ by fin_cases i <;> simp [erratum2D]
      rw [perspHAObj_eq_coe_real erratum2X erratum2Y 2 (1 / 2) erratum2D β w z wM wP zM zP
        (fun i ↦ (hrelax.1 i).2.2.1) (fun i ↦ (hrelax.1 i).2.1.1) hfin.1 hfin.2,
        EReal.coe_le_coe_iff]
      have htq : tildeQuadPart erratum2X erratum2Y 2 erratum2D β w =
          ‖β‖ ^ 2 + (1 / 2 : ℝ) * ∑ i, (residual erratum2X erratum2Y β i - w i) ^ 2 -
            ∑ i, erratum2D i * (w i) ^ 2 := by
        linarith [tildeQuadPart_add_sum_sq erratum2X erratum2Y 2 erratum2D β w]
      have hquad_sub : ∀ i : Fin 2,
          erratum2D i * (w i) ^ 2 ≤
            erratum2D i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
              erratum2D i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i) := fun i ↦ by
        have hzP_nn : 0 ≤ zP i := (hrelax.1 i).2.2.1
        have hzM_nn : 0 ≤ zM i := (hrelax.1 i).2.1.1
        have hzsum : zM i + zP i ≤ 1 := by
          linarith [(hrelax.2.2.2.2 i).1, (hrelax.1 i).1.2]
        have hq := (real_persp_quad_sub_nonneg_shared (hd_nn i) hzM_nn hzP_nn hzsum
          (hfin.2 i) (hfin.1 i)).1
        rwa [← (hrelax.2.2.2.2 i).2] at hq
      have hnorm : ‖β‖ ^ 2 = (β 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [sq]
      have hβ_sq : 1 ≤ (β 0) ^ 2 := by nlinarith
      have hres_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i, (residual erratum2X erratum2Y β i - w i) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hz_nn : ∀ i : Fin 2, 0 ≤ (1 / 2 : ℝ) * z i := fun i ↦
        mul_nonneg (by norm_num) (hrelax.1 i).1.1
      rw [perspHAObjReal_def, htq, hnorm]
      have hsum_ge : ∑ i : Fin 2, erratum2D i * (w i) ^ 2 ≤
          ∑ i : Fin 2, ((1 / 2 : ℝ) * z i +
            erratum2D i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
            erratum2D i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        linarith [hquad_sub i, hz_nn i]
      linarith
    · rw [erratum2_perspHAObj_top_of_not_hfin (fun i ↦ (hrelax.1 i).1.1) hfin]
      exact le_top
  · intro w z wM wP zM zP hfeas
    by_cases hfin : (∀ i, zP i = 0 → wP i = 0) ∧ (∀ i, zM i = 0 → wM i = 0)
    · have hβ := erratum2_beta_le_neg_one_of_hfin hfeas hfin
      rw [PiLp.zero_apply] at hβ
      norm_num at hβ
    · exact erratum2_perspHAObj_top_of_not_hfin (β := 0)
        (fun i ↦ (hfeas.1.isPerspHARelaxFeasible.1 i).1.1) hfin

/-- Continuous-relaxation (`eq:LTS_perspHA_relax`, Eq. `(11)`) counterpart of
`erratum2_nonneg_w_counterexample`: on `(erratum2X, erratum2Y, lam = 2, μ = 1/2, erratum2D)`,
the repaired Eq. `(11)` value `fR ... 0` at `β = 0` is `1/2`, whereas imposing `0 ≤ w i` forces
`perspHAObj ≥ 1` over all continuous relaxation feasible tuples and makes `β = 0` strictly
infeasible in Eq. `(11)`. -/
theorem erratum2_nonneg_w_relax_counterexample :
    Function.Injective erratum2X.mulVec ∧
    fR erratum2X erratum2Y 2 (1 / 2) 0 0 1 1 erratum2D 0 = ((1 / 2 : ℝ) : EReal) ∧
    (∀ (β : EuclideanSpace ℝ (Fin 1)) (w z wM wP zM zP : Fin 2 → ℝ),
      IsPerspHARelaxFeasible erratum2X erratum2Y (1 / 2) β w z wM wP zM zP →
      (∀ i, 0 ≤ w i) →
      ((1 : ℝ) : EReal) ≤
        perspHAObj erratum2X erratum2Y 2 (1 / 2) erratum2D β w z wM wP zM zP) ∧
    (¬ ∃ (w z wM wP zM zP : Fin 2 → ℝ),
      IsPerspHARelaxFeasible erratum2X erratum2Y (1 / 2) 0 w z wM wP zM zP ∧
      ∀ i, 0 ≤ w i) := by
  have hd_nn : ∀ i : Fin 2, 0 ≤ erratum2D i := fun i ↦ by fin_cases i <;> simp [erratum2D]
  have hd_pos : ∀ i : Fin 2, 0 < erratum2D i := fun i ↦ by fin_cases i <;> simp [erratum2D]
  have hd_lt : ∀ i : Fin 2, erratum2D i < 1 / 2 := fun i ↦ by
    fin_cases i <;> norm_num [erratum2D]
  have hband_imp : ∀ (β : EuclideanSpace ℝ (Fin 1)) (w z wM wP zM zP : Fin 2 → ℝ),
      IsPerspHARelaxFeasible erratum2X erratum2Y (1 / 2) β w z wM wP zM zP →
      (∀ i, 0 ≤ w i) → β 0 ≤ -1 := by
    intro β w z wM wP zM zP hrelax hw_nn
    have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
    have hband := hrelax.2.2.2.1 0
    rw [hsqrt] at hband
    have hres0 : residual erratum2X erratum2Y β 0 = -2 - β 0 := by
      simp [residual_def, erratum2X, erratum2Y]
    have hlo := (abs_le.mp hband).1
    rw [hres0] at hlo
    have hzM0 := (hrelax.1 0).2.1.1
    have hzP0 := (hrelax.1 0).2.2.1
    have hw0 := hw_nn 0
    nlinarith
  refine ⟨erratum2_nonneg_w_counterexample.1, ?_, ?_, ?_⟩
  · rw [fR_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      EReal.coe_zero, zero_add, Pi.zero_apply, Pi.one_apply]
    rw [Fin.sum_univ_two, prop_perspectiveLoss (μ := 1 / 2) (by norm_num) (hd_pos 0) (hd_lt 0),
      prop_perspectiveLoss (μ := 1 / 2) (by norm_num) (hd_pos 1) (hd_lt 1)]
    have hr0 : residual erratum2X erratum2Y 0 0 = -2 := by
      simp [residual_def, erratum2X, erratum2Y]
    have hr1 : residual erratum2X erratum2Y 0 1 = 0 := by
      simp [residual_def, erratum2X, erratum2Y]
    have hphi0 : phiBar (1 / 2) (erratum2D 0) (-2) = 1 / 2 := by
      have hsq1 : ¬ |-2| ≤ 2 * Real.sqrt ((1 / 2 : ℝ) * erratum2D 0) := by
        rw [abs_neg, abs_of_pos zero_lt_two, not_le]
        have hsq : (2 * Real.sqrt ((1 / 2 : ℝ) * erratum2D 0)) ^ 2 < 2 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (hd_nn 0))]
          norm_num [erratum2D]
        nlinarith [Real.sqrt_nonneg ((1 / 2 : ℝ) * erratum2D 0)]
      have hsq2 : ¬ |-2| ≤ Real.sqrt ((1 / 2 : ℝ) / erratum2D 0) := by
        rw [abs_neg, abs_of_pos zero_lt_two, not_le]
        have hsq : (Real.sqrt ((1 / 2 : ℝ) / erratum2D 0)) ^ 2 < 2 ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg (by norm_num) (hd_nn 0))]
          norm_num [erratum2D]
        nlinarith [Real.sqrt_nonneg ((1 / 2 : ℝ) / erratum2D 0)]
      rw [phiBar_def, ite_eq_right hsq1, ite_eq_right hsq2]
    have hphi1 : phiBar (1 / 2) (erratum2D 1) 0 = 0 := by
      have h0 : |(0 : ℝ)| ≤ 2 * Real.sqrt ((1 / 2 : ℝ) * erratum2D 1) := by
        rw [abs_zero]; positivity
      rw [phiBar_def, ite_eq_left h0]; norm_num
    rw [hr0, hr1, hphi0, hphi1, ← EReal.coe_add]
    congr 1; norm_num
  · intro β w z wM wP zM zP hrelax hw_nn
    by_cases hfin : (∀ i, zP i = 0 → wP i = 0) ∧ (∀ i, zM i = 0 → wM i = 0)
    · have hβ := hband_imp β w z wM wP zM zP hrelax hw_nn
      rw [perspHAObj_eq_coe_real erratum2X erratum2Y 2 (1 / 2) erratum2D β w z wM wP zM zP
        (fun i ↦ (hrelax.1 i).2.2.1) (fun i ↦ (hrelax.1 i).2.1.1) hfin.1 hfin.2,
        EReal.coe_le_coe_iff]
      have htq : tildeQuadPart erratum2X erratum2Y 2 erratum2D β w =
          ‖β‖ ^ 2 + (1 / 2 : ℝ) * ∑ i, (residual erratum2X erratum2Y β i - w i) ^ 2 -
            ∑ i, erratum2D i * (w i) ^ 2 := by
        linarith [tildeQuadPart_add_sum_sq erratum2X erratum2Y 2 erratum2D β w]
      have hquad_sub : ∀ i : Fin 2,
          erratum2D i * (w i) ^ 2 ≤
            erratum2D i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
              erratum2D i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i) := fun i ↦ by
        have hzP_nn : 0 ≤ zP i := (hrelax.1 i).2.2.1
        have hzM_nn : 0 ≤ zM i := (hrelax.1 i).2.1.1
        have hzsum : zM i + zP i ≤ 1 := by
          linarith [(hrelax.2.2.2.2 i).1, (hrelax.1 i).1.2]
        have hq := (real_persp_quad_sub_nonneg_shared (hd_nn i) hzM_nn hzP_nn hzsum
          (hfin.2 i) (hfin.1 i)).1
        rwa [← (hrelax.2.2.2.2 i).2] at hq
      have hnorm : ‖β‖ ^ 2 = (β 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [sq]
      have hβ_sq : 1 ≤ (β 0) ^ 2 := by nlinarith
      have hres_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i, (residual erratum2X erratum2Y β i - w i) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hz_nn : ∀ i : Fin 2, 0 ≤ (1 / 2 : ℝ) * z i := fun i ↦
        mul_nonneg (by norm_num) (hrelax.1 i).1.1
      rw [perspHAObjReal_def, htq, hnorm]
      have hsum_ge : ∑ i : Fin 2, erratum2D i * (w i) ^ 2 ≤
          ∑ i : Fin 2, ((1 / 2 : ℝ) * z i +
            erratum2D i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
            erratum2D i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        linarith [hquad_sub i, hz_nn i]
      linarith
    · rw [erratum2_perspHAObj_top_of_not_hfin (fun i ↦ (hrelax.1 i).1.1) hfin]
      exact le_top
  · rintro ⟨w, z, wM, wP, zM, zP, hrelax, hw_nn⟩
    have hβ := hband_imp 0 w z wM wP zM zP hrelax hw_nn
    rw [PiLp.zero_apply] at hβ
    norm_num at hβ

/-! ### Algorithms `alg:gd` and `alg:alm` (`Optimization.tex:224–264`) -/

/-- Finite Armijo backtracking termination: whenever the node augmented Lagrangian gradient
`g := nodeAugLagGrad ... β` is nonzero and `c₁ < 1`, there exists a finite backtracking iteration
`k : ℕ` with step size `α = γ ^ k α₀` satisfying `L_ρ(β - α g) ≤ L_ρ(β) - c₁ α ‖g‖²`. -/
theorem exists_armijo_step_nodeAugLag {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) (F0 Fm Fp : Finset (Fin n)) (d ν₁ ν₂ ν : Fin n → ℝ)
    (hd0 : ∀ i, 0 < d i) (hd1 : ∀ i, d i < 1 / 2) (ρ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) {c₁ γ α₀ : ℝ} (hc₁ : c₁ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hα₀ : 0 < α₀)
    (hg : nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β ≠ 0) :
    ∃ k : ℕ,
      let α := γ ^ k * α₀
      nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ
          (β - α • nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β) ≤
        nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β -
          c₁ * α * ‖nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β‖ ^ 2 := by
  let g := nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β
  let Φ := nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ
  have hgrad := hasGradientAt_nodeAugLag X y lam μ hμ F0 Fm Fp d ν₁ ν₂ ν hd0 hd1 ρ β
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have heps : 0 < (1 - c₁) / 2 * ‖g‖ :=
    mul_pos (div_pos (sub_pos.mpr hc₁) zero_lt_two) hg_pos
  have hlim : Tendsto (fun t : ℝ ↦ β - t • g) (𝓝 0) (𝓝 β) := by
    have h1 : Tendsto (fun t : ℝ ↦ t • g) (𝓝 0) (𝓝 ((0 : ℝ) • g)) :=
      tendsto_id.smul_const g
    simpa [zero_smul, sub_zero] using tendsto_const_nhds.sub h1
  have hlo := hlim.eventually (Asymptotics.isLittleO_iff.mp hgrad.hasFDerivAt.isLittleO heps)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hlo
  have hpow_lim : Tendsto (fun k : ℕ ↦ γ ^ k * α₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).mul_const α₀
  obtain ⟨k, hk⟩ := (hpow_lim.eventually (Metric.ball_mem_nhds 0 hδ)).exists
  refine ⟨k, ?_⟩
  let α := γ ^ k * α₀
  have hα_pos : 0 < α := mul_pos (pow_pos hγ0 k) hα₀
  have hbound := hball hk
  simp only [sub_sub_cancel_left, map_neg, ContinuousLinearMap.map_smul, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, norm_neg, norm_smul, Real.norm_eq_abs] at hbound
  have hgg : ⟪nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β, g⟫_ℝ = ‖g‖ ^ 2 :=
    real_inner_self_eq_norm_sq g
  have hα_abs : |γ ^ k * α₀| = α := abs_of_pos hα_pos
  rw [hgg, hα_abs] at hbound
  have hle_abs : Φ (β - α • g) - Φ β + α * ‖g‖ ^ 2 ≤ (1 - c₁) / 2 * ‖g‖ * (α * ‖g‖) := by
    simpa [Φ, α] using (abs_le.mp hbound).2
  have h1c : c₁ * α * ‖g‖ ^ 2 ≤ (1 + c₁) / 2 * α * ‖g‖ ^ 2 := by
    have hcoeff : c₁ ≤ (1 + c₁) / 2 := by linarith [hc₁]
    have hnonneg : 0 ≤ α * ‖g‖ ^ 2 := mul_nonneg hα_pos.le (sq_nonneg _)
    calc c₁ * α * ‖g‖ ^ 2 = c₁ * (α * ‖g‖ ^ 2) := by ring
      _ ≤ ((1 + c₁) / 2) * (α * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_right hcoeff hnonneg
      _ = (1 + c₁) / 2 * α * ‖g‖ ^ 2 := by ring
  linarith [hle_abs, h1c]

/-- Projected augmented Lagrangian dual multiplier update for the lower inlier constraint. -/
def almNu1Update (μ ρ r ν₁ : ℝ) : ℝ := max 0 (ν₁ + ρ * (-r - Real.sqrt (2 * μ)))
/-- Projected augmented Lagrangian dual multiplier update for the upper inlier constraint. -/
def almNu2Update (μ ρ r ν₂ : ℝ) : ℝ := max 0 (ν₂ + ρ * (r - Real.sqrt (2 * μ)))
/-- Projected augmented Lagrangian dual multiplier update for the negative-outlier constraint. -/
def almNuMinusUpdate (μ ρ r ν : ℝ) : ℝ := max 0 (ν + ρ * (r + Real.sqrt (2 * μ)))
/-- Projected augmented Lagrangian dual multiplier update for the positive-outlier constraint. -/
def almNuPlusUpdate (μ ρ r ν : ℝ) : ℝ := max 0 (ν + ρ * (-r + Real.sqrt (2 * μ)))

theorem almDualUpdate_nonneg (μ ρ r ν₁ ν₂ ν : ℝ) :
    0 ≤ almNu1Update μ ρ r ν₁ ∧
      0 ≤ almNu2Update μ ρ r ν₂ ∧
      0 ≤ almNuMinusUpdate μ ρ r ν ∧
      0 ≤ almNuPlusUpdate μ ρ r ν :=
  ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩

/-- Armijo backtracking step size `α = γ ^ k * t₀` selected by Algorithm 1 (`alg:gd`) when the
node augmented Lagrangian gradient is nonzero (and `0` at stationary points or outside the valid
parameter regime). -/
def armijoStep {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (F0 Fm Fp : Finset (Fin n)) (d ν₁ ν₂ ν : Fin n → ℝ) (ρ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c₁ γ t₀ : ℝ) : ℝ :=
  if h : 0 < μ ∧ (∀ i, 0 < d i) ∧ (∀ i, d i < 1 / 2) ∧ c₁ < 1 ∧ 0 < γ ∧ γ < 1 ∧ 0 < t₀ ∧
      nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β ≠ 0 then
    γ ^ (Classical.choose (exists_armijo_step_nodeAugLag X y lam h.1 F0 Fm Fp d ν₁ ν₂ ν
      h.2.1 h.2.2.1 ρ β h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2)) * t₀
  else 0

/-- Single gradient-descent step with Armijo backtracking line search and warm-started step size
`t_next = α / γ` from Algorithm 1 (`alg:gd`, lines 229–234 of `Optimization.tex`). -/
def alg1GDStep {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (F0 Fm Fp : Finset (Fin n)) (d ν₁ ν₂ ν : Fin n → ℝ) (ρ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c₁ γ t₀ : ℝ) : EuclideanSpace ℝ (Fin p) × ℝ :=
  let α := armijoStep X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β c₁ γ t₀
  (β - α • nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β, α / γ)

/-- Sufficient Armijo decrease for `alg1GDStep`: whenever `0 < μ`, `∀ i, 0 < d i < 1/2`,
`c₁ < 1`, `0 < γ < 1`, `0 < t₀`, and `g := nodeAugLagGrad ... β ≠ 0`, the step size
`α := armijoStep ...` is strictly positive and `alg1GDStep` decreases `nodeAugLag` by at least
`c₁ * α * ‖g‖ ^ 2`. -/
theorem alg1GDStep_armijo_decrease {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) (F0 Fm Fp : Finset (Fin n)) (d ν₁ ν₂ ν : Fin n → ℝ)
    (hd0 : ∀ i, 0 < d i) (hd1 : ∀ i, d i < 1 / 2) (ρ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) {c₁ γ t₀ : ℝ} (hc₁ : c₁ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ht₀ : 0 < t₀) (hg : nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β ≠ 0) :
    let α := armijoStep X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β c₁ γ t₀
    let g := nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β
    0 < α ∧
      nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ
          (alg1GDStep X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β c₁ γ t₀).1 ≤
        nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β - c₁ * α * ‖g‖ ^ 2 := by
  have hcond : 0 < μ ∧ (∀ i, 0 < d i) ∧ (∀ i, d i < 1 / 2) ∧ c₁ < 1 ∧ 0 < γ ∧ γ < 1 ∧ 0 < t₀ ∧
      nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β ≠ 0 :=
    ⟨hμ, hd0, hd1, hc₁, hγ0, hγ1, ht₀, hg⟩
  have hα : armijoStep X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β c₁ γ t₀ =
      γ ^ (Classical.choose (exists_armijo_step_nodeAugLag X y lam hμ F0 Fm Fp d ν₁ ν₂ ν
        hd0 hd1 ρ β hc₁ hγ0 hγ1 ht₀ hg)) * t₀ := by
    dsimp only [armijoStep]
    exact dite_eq_left_of_eq_true (eq_true hcond)
  dsimp only [alg1GDStep]
  rw [hα]
  exact ⟨mul_pos (pow_pos hγ0 _) ht₀,
    Classical.choose_spec (exists_armijo_step_nodeAugLag X y lam hμ F0 Fm Fp d ν₁ ν₂ ν
      hd0 hd1 ρ β hc₁ hγ0 hγ1 ht₀ hg)⟩

/-- Dual bound at the updated iterate of `alg1GDStep`: for `[NeZero n]`, `X ≠ 0`, `0 < μ`,
`0 < tildeLam < lam`, `0 ≤ ρ`, `ν₁, ν₂, ν ≥ 0`, and `d := minEigWeight X lam tildeLam`, the
gradient-gap quantity evaluated at `(alg1GDStep ...).1` lower-bounds both `nodeAugLag ... β'` and
the node projected relaxation `fR X y lam μ b.lM b.lP b.uM b.uP d β'` for every `β'`. -/
theorem alg1GDStep_dual_bound {n p : ℕ} [NeZero n] {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ≠ 0)
    (y : Fin n → ℝ) {lam tildeLam μ : ℝ} (hμ : 0 < μ) (hpos : 0 < tildeLam)
    (hlt : tildeLam < lam) (F0 Fm Fp : Finset (Fin n)) (h0m : Disjoint F0 Fm)
    (h0p : Disjoint F0 Fp) (hmp : Disjoint Fm Fp) (ν₁ ν₂ ν : Fin n → ℝ)
    (hν₁ : ∀ i, 0 ≤ ν₁ i) (hν₂ : ∀ i, 0 ≤ ν₂ i) (hν : ∀ i, 0 ≤ ν i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (β : EuclideanSpace ℝ (Fin p)) (c₁ γ t₀ : ℝ) (β' : EuclideanSpace ℝ (Fin p)) :
    let d := minEigWeight X lam tildeLam
    let b := nodeBoxOfSets F0 Fm Fp
    let β₁ := (alg1GDStep X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β c₁ γ t₀).1
    nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β₁ -
        1 / (2 * tildeLam) * ‖nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β₁‖ ^ 2 ≤
      nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β' ∧
    ((nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β₁ -
        1 / (2 * tildeLam) * ‖nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β₁‖ ^ 2 : ℝ) :
        EReal) ≤
      fR X y lam μ b.lM b.lP b.uM b.uP d β' :=
  ⟨thm_dual_bound hX y hμ hpos hlt F0 Fm Fp ν₁ ν₂ ν hρ _ β',
    node_dual_bound_le_relax hX y hμ hpos hlt F0 Fm Fp h0m h0p hmp ν₁ ν₂ ν hν₁ hν₂ hν hρ _ β'⟩

/-- Single outer-loop dual multiplier update step of the augmented Lagrangian method (`alg:alm`,
lines 250–254 of `Optimization.tex`). -/
def alg2MultiplierStep {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (F0 Fm Fp : Finset (Fin n)) (ρ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (ν₁ ν₂ ν : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i ↦ if i ∈ F0 then almNu1Update μ ρ (residual X y β i) (ν₁ i) else ν₁ i,
    fun i ↦ if i ∈ F0 then almNu2Update μ ρ (residual X y β i) (ν₂ i) else ν₂ i,
    fun i ↦ if i ∈ Fm then almNuMinusUpdate μ ρ (residual X y β i) (ν i)
      else if i ∈ Fp then almNuPlusUpdate μ ρ (residual X y β i) (ν i) else ν i)

/-- Outer-loop dual multiplier trajectory `(ν₁^(k), ν₂^(k), ν^(k))` generated by Algorithm 2
(`alg:alm`, lines 248–259 of `Optimization.tex`) along a primal sequence `βSeq`. -/
def alg2Iter {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (F0 Fm Fp : Finset (Fin n)) (ρ : ℝ) (βSeq : ℕ → EuclideanSpace ℝ (Fin p))
    (ν₁₀ ν₂₀ ν₀ : Fin n → ℝ) : ℕ → (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (ν₁₀, ν₂₀, ν₀)
  | k + 1 =>
    let cur := alg2Iter X y μ F0 Fm Fp ρ βSeq ν₁₀ ν₂₀ ν₀ k
    alg2MultiplierStep X y μ F0 Fm Fp ρ (βSeq (k + 1)) cur.1 cur.2.1 cur.2.2

/-- Nonnegativity preservation of a single ALM dual multiplier update (`alg2MultiplierStep`). -/
theorem alg2MultiplierStep_nonneg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (μ : ℝ) (F0 Fm Fp : Finset (Fin n)) (ρ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (ν₁ ν₂ ν : Fin n → ℝ) (hν : ∀ i, 0 ≤ ν₁ i ∧ 0 ≤ ν₂ i ∧ 0 ≤ ν i) :
    let res := alg2MultiplierStep X y μ F0 Fm Fp ρ β ν₁ ν₂ ν
    ∀ i, 0 ≤ res.1 i ∧ 0 ≤ res.2.1 i ∧ 0 ≤ res.2.2 i := by
  intro res i
  have hup := almDualUpdate_nonneg μ ρ (residual X y β i) (ν₁ i) (ν₂ i) (ν i)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [res, alg2MultiplierStep]
    split_ifs
    · exact hup.1
    · exact (hν i).1
  · dsimp only [res, alg2MultiplierStep]
    split_ifs
    · exact hup.2.1
    · exact (hν i).2.1
  · dsimp only [res, alg2MultiplierStep]
    split_ifs
    · exact hup.2.2.1
    · exact hup.2.2.2
    · exact (hν i).2.2

/-- Nonnegativity preservation across all outer iterations of the augmented Lagrangian method
(`alg2Iter`). -/
theorem alg2Iter_nonneg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (F0 Fm Fp : Finset (Fin n)) (ρ : ℝ) (βSeq : ℕ → EuclideanSpace ℝ (Fin p))
    (ν₁₀ ν₂₀ ν₀ : Fin n → ℝ) (hν₀ : ∀ i, 0 ≤ ν₁₀ i ∧ 0 ≤ ν₂₀ i ∧ 0 ≤ ν₀ i) :
    ∀ k i,
      0 ≤ (alg2Iter X y μ F0 Fm Fp ρ βSeq ν₁₀ ν₂₀ ν₀ k).1 i ∧
        0 ≤ (alg2Iter X y μ F0 Fm Fp ρ βSeq ν₁₀ ν₂₀ ν₀ k).2.1 i ∧
        0 ≤ (alg2Iter X y μ F0 Fm Fp ρ βSeq ν₁₀ ν₂₀ ν₀ k).2.2 i := by
  intro k
  induction k with
  | zero => exact hν₀
  | succ k ih =>
    exact alg2MultiplierStep_nonneg X y μ F0 Fm Fp ρ (βSeq (k + 1)) _ _ _ ih

/-- Valid node relaxation lower bound at every iteration `k` of Algorithm 2 (`alg:alm`): for
pairwise disjoint `(F0, Fm, Fp)`, `[NeZero n]`, `X ≠ 0`, `0 < μ`, `0 < tildeLam < lam`, `0 ≤ ρ`,
and nonnegative initial multipliers `(ν₁₀, ν₂₀, ν₀)`, the gradient-gap dual bound at
`(βSeq (k + 1), alg2Iter ... k)` lower-bounds `fR X y lam μ b.lM b.lP b.uM b.uP d β` for all `β`.
-/
theorem alg2Iter_dual_bound_le_relax {n p : ℕ} [NeZero n] {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ≠ 0) (y : Fin n → ℝ) {lam tildeLam μ : ℝ} (hμ : 0 < μ) (hpos : 0 < tildeLam)
    (hlt : tildeLam < lam) (F0 Fm Fp : Finset (Fin n)) (h0m : Disjoint F0 Fm)
    (h0p : Disjoint F0 Fp) (hmp : Disjoint Fm Fp) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (βSeq : ℕ → EuclideanSpace ℝ (Fin p)) (ν₁₀ ν₂₀ ν₀ : Fin n → ℝ)
    (hν₀ : ∀ i, 0 ≤ ν₁₀ i ∧ 0 ≤ ν₂₀ i ∧ 0 ≤ ν₀ i) (k : ℕ)
    (β : EuclideanSpace ℝ (Fin p)) :
    let b := nodeBoxOfSets F0 Fm Fp
    let res := alg2Iter X y μ F0 Fm Fp ρ βSeq ν₁₀ ν₂₀ ν₀ k
    let ν₁ := res.1
    let ν₂ := res.2.1
    let ν := res.2.2
    let d := minEigWeight X lam tildeLam
    ((nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ (βSeq (k + 1)) -
        1 / (2 * tildeLam) *
          ‖nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ (βSeq (k + 1))‖ ^ 2 : ℝ) : EReal) ≤
      fR X y lam μ b.lM b.lP b.uM b.uP d β := by
  intro b res ν₁ ν₂ ν d
  have hnonneg := alg2Iter_nonneg X y μ F0 Fm Fp ρ βSeq ν₁₀ ν₂₀ ν₀ hν₀ k
  exact node_dual_bound_le_relax hX y hμ hpos hlt F0 Fm Fp h0m h0p hmp ν₁ ν₂ ν
    (fun i ↦ (hnonneg i).1) (fun i ↦ (hnonneg i).2.1) (fun i ↦ (hnonneg i).2.2) hρ
    (βSeq (k + 1)) β

/-! ### Joint intended-domain non-vacuity witness (`n = 4 > p = 2`, full column rank,
    affine threshold general position, dual bounds, mixed-sign outliers, and `alg:incumbent`) -/

/-- Non-degenerate `4 × 2` (`n > p ≥ 2`) design matrix for the joint intended-domain witness:
rows `![1, 0], ![0, 1], ![1, 1], ![1, -1]`. -/
def jointWitnessX : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

/-- Response vector `![0, 0, 10, -20]` giving two exact inliers (`i = 0, 1`), one positive outlier
(`i = 2`), and one negative outlier (`i = 3`) at `β = 0`. -/
def jointWitnessY : Fin 4 → ℝ := ![0, 0, 10, -20]

/-- **Joint intended-domain non-vacuity witness**: on `(jointWitnessX, jointWitnessY)` (`n = 4 >
p = 2`), `μ = 1/2`, `tildeLam = 1`, `lam = 100`, all hypotheses of the main theorems hold
simultaneously:
1. `jointWitnessX` has full column rank (`Injective mulVec`), hence `jointWitnessX ≠ 0`;
2. `(jointWitnessX, jointWitnessY, 1/2)` satisfies `IsThresholdGeneralPosition`, so
   `prop_complexity` bounds every `IsValidBnBTree` non-vacuously;
3. `0 < d i < 1/2` holds everywhere for `d = minEigWeight jointWitnessX 100 1`, so
   `thm_dual_bound` and `node_dual_bound_le_relax` hold non-vacuously;
4. `(0, ![0, 0, 1, 1])` is globally `IsLTSOptimal` with both a positive outlier (`y₂ = 10`) and a
   negative outlier (`y₃ = -20`);
5. alternating minimization reaches and stabilizes at `S = {2, 3}` with `weightedRidgeSol = 0`. -/
theorem joint_intended_domain_witness :
    let X := jointWitnessX
    let y := jointWitnessY
    let μ : ℝ := 1 / 2
    let tildeLam : ℝ := 1
    let lam : ℝ := 100
    let d := minEigWeight X lam tildeLam
    Function.Injective X.mulVec ∧
    X ≠ 0 ∧
    IsThresholdGeneralPosition X y μ ∧
    (∀ i, 0 < d i ∧ d i < 1 / 2) ∧
    IsLTSOptimal X y lam μ 0 ![0, 0, 1, 1] ∧
    altMinSeq X y lam μ 1 = ({2, 3} : Finset (Fin 4)) ∧
    (∀ m ≥ 1, altMinSeq X y lam μ m = ({2, 3} : Finset (Fin 4))) ∧
    weightedRidgeSol X y lam ({2, 3} : Finset (Fin 4)) = 0 := by
  intro X y μ tildeLam lam d
  have hinj : Function.Injective X.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, X, jointWitnessX, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
    ext i; fin_cases i <;> assumption
  have hX_ne : X ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp [X, jointWitnessX] at this
  have hgp : IsThresholdGeneralPosition X y μ := by
    rw [isThresholdGeneralPosition_def]
    intro β
    have hsqrt : Real.sqrt (2 * μ) = 1 := by dsimp [μ]; norm_num
    have hres_simp :
        residual X y β 0 = -β 0 ∧
        residual X y β 1 = -β 1 ∧
        residual X y β 2 = 10 - (β 0 + β 1) ∧
        residual X y β 3 = -20 - (β 0 - β 1) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [residual_def, Fin.sum_univ_two, X, jointWitnessX, y, jointWitnessY]
      · simp [residual_def, Fin.sum_univ_two, X, jointWitnessX, y, jointWitnessY]
      · simp [residual_def, Fin.sum_univ_two, X, jointWitnessX, y, jointWitnessY]
      · simp [residual_def, Fin.sum_univ_two, X, jointWitnessX, y, jointWitnessY]; ring
    let A := {i : Fin 4 // |residual X y β i| = Real.sqrt (2 * μ)}
    have hcard_le2 : Fintype.card A ≤ 2 := by
      have h_no012 : ¬ (|residual X y β 0| = 1 ∧ |residual X y β 1| = 1 ∧
          |residual X y β 2| = 1) := by
        rintro ⟨h0, h1, h2⟩
        rw [hres_simp.1] at h0; rw [hres_simp.2.1] at h1; rw [hres_simp.2.2.1] at h2
        rw [abs_neg] at h0 h1
        rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h0 with hb0 | hb0 <;>
          rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h1 with hb1 | hb1 <;>
          rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h2 with hb2 | hb2 <;> linarith
      have h_no013 : ¬ (|residual X y β 0| = 1 ∧ |residual X y β 1| = 1 ∧
          |residual X y β 3| = 1) := by
        rintro ⟨h0, h1, h3⟩
        rw [hres_simp.1] at h0; rw [hres_simp.2.1] at h1; rw [hres_simp.2.2.2] at h3
        rw [abs_neg] at h0 h1
        rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h0 with hb0 | hb0 <;>
          rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h1 with hb1 | hb1 <;>
          rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h3 with hb3 | hb3 <;> linarith
      have h_no023 : ¬ (|residual X y β 0| = 1 ∧ |residual X y β 2| = 1 ∧
          |residual X y β 3| = 1) := by
        rintro ⟨h0, h2, h3⟩
        rw [hres_simp.1] at h0; rw [hres_simp.2.2.1] at h2; rw [hres_simp.2.2.2] at h3
        rw [abs_neg] at h0
        rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h0 with hb0 | hb0 <;>
          rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h2 with hb2 | hb2 <;>
          rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h3 with hb3 | hb3 <;> linarith
      have h_no123 : ¬ (|residual X y β 1| = 1 ∧ |residual X y β 2| = 1 ∧
          |residual X y β 3| = 1) := by
        rintro ⟨h1, h2, h3⟩
        rw [hres_simp.2.1] at h1; rw [hres_simp.2.2.1] at h2; rw [hres_simp.2.2.2] at h3
        rw [abs_neg] at h1
        rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h1 with hb1 | hb1 <;>
          rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h2 with hb2 | hb2 <;>
          rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h3 with hb3 | hb3 <;> linarith
      have hsub : ∀ s : Finset (Fin 4),
          (∀ i ∈ s, |residual X y β i| = 1) → s.card ≤ 2 := by
        intro s hs
        by_contra hgt
        have h3 : 3 ≤ s.card := by omega
        by_cases hm0 : (0 : Fin 4) ∈ s <;> by_cases hm1 : (1 : Fin 4) ∈ s <;>
          by_cases hm2 : (2 : Fin 4) ∈ s <;> by_cases hm3 : (3 : Fin 4) ∈ s
        · exact h_no012 ⟨hs 0 hm0, hs 1 hm1, hs 2 hm2⟩
        · exact h_no012 ⟨hs 0 hm0, hs 1 hm1, hs 2 hm2⟩
        · exact h_no013 ⟨hs 0 hm0, hs 1 hm1, hs 3 hm3⟩
        · have hle : s ⊆ {0, 1} := fun i hi ↦ by fin_cases i <;> simp_all
          have := Finset.card_le_card hle; simp at this; omega
        · exact h_no023 ⟨hs 0 hm0, hs 2 hm2, hs 3 hm3⟩
        · have hle : s ⊆ {0, 2} := fun i hi ↦ by fin_cases i <;> simp_all
          have := Finset.card_le_card hle; simp at this; omega
        · have hle : s ⊆ {0, 3} := fun i hi ↦ by fin_cases i <;> simp_all
          have := Finset.card_le_card hle; simp at this; omega
        · have hle : s ⊆ {0} := fun i hi ↦ by fin_cases i <;> simp_all
          have := Finset.card_le_card hle; simp at this; omega
        · exact h_no123 ⟨hs 1 hm1, hs 2 hm2, hs 3 hm3⟩
        · have hle : s ⊆ {1, 2} := fun i hi ↦ by fin_cases i <;> simp_all
          have := Finset.card_le_card hle; simp at this; omega
        · have hle : s ⊆ {1, 3} := fun i hi ↦ by fin_cases i <;> simp_all
          have := Finset.card_le_card hle; simp at this; omega
        · have hle : s ⊆ {1} := fun i hi ↦ by fin_cases i <;> simp_all
          have := Finset.card_le_card hle; simp at this; omega
        · have hle : s ⊆ {2, 3} := fun i hi ↦ by fin_cases i <;> simp_all
          have := Finset.card_le_card hle; simp at this; omega
        · have hle : s ⊆ {2} := fun i hi ↦ by fin_cases i <;> simp_all
          have := Finset.card_le_card hle; simp at this; omega
        · have hle : s ⊆ {3} := fun i hi ↦ by fin_cases i <;> simp_all
          have := Finset.card_le_card hle; simp at this; omega
        · have hle : s = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦ by
            fin_cases i <;> simp_all
          rw [hle] at h3; simp at h3
      rw [Fintype.card_subtype]
      exact hsub _ fun i hi ↦ by
        rw [Finset.mem_filter] at hi; simpa [hsqrt] using hi.2
    rw [linearIndependent_iff']
    intro s g hs i hi
    have hcard_s : s.card ≤ 2 := (Finset.card_le_univ s).trans hcard_le2
    have hpair_indep : ∀ (a b : Fin 4), a ≠ b → ∀ ca cb : ℝ,
        ca • rowVec X a + cb • rowVec X b = 0 → ca = 0 ∧ cb = 0 := by
      intro a b hab ca cb hcomb
      have hc0 := congrFun (congrArg WithLp.ofLp hcomb) 0
      have hc1 := congrFun (congrArg WithLp.ofLp hcomb) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        ofLp_rowVec, X, jointWitnessX, Matrix.of_apply] at hc0 hc1
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd rfl hab
        | (simp at hc0 hc1; constructor <;> linarith)
    rcases Nat.lt_or_eq_of_le hcard_s with hlt2 | heq2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | heq1
      · have : s = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt1)
        subst this; exact (Finset.notMem_empty _ hi).elim
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp heq1
        rw [Finset.mem_singleton] at hi
        rw [Finset.sum_singleton] at hs
        rw [hi]
        have hnz : rowVec X a.1 ≠ 0 := fun h0 ↦ by
          have hc0 := congrFun (congrArg WithLp.ofLp h0) 0
          have hc1 := congrFun (congrArg WithLp.ofLp h0) 1
          rcases a with ⟨aval, _⟩
          fin_cases aval <;> simp [X, jointWitnessX] at hc0 hc1
        exact (smul_eq_zero.mp hs).resolve_right hnz
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp heq2
      rw [Finset.sum_pair hab] at hs
      have hne_val : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      have h00 := hpair_indep a.1 b.1 hne_val (g a) (g b) hs
      rcases Finset.mem_insert.mp hi with rfl | hb
      · exact h00.1
      · rw [Finset.mem_singleton.mp hb]; exact h00.2
  have hd_bd : ∀ i, 0 < d i ∧ d i < 1 / 2 := fun i ↦
    ⟨minEigWeight_pos X (by norm_num) i,
      minEigWeight_lt_half_of_ne_zero hX_ne (by norm_num) i⟩
  have hlts : IsLTSOptimal X y lam μ 0 ![0, 0, 1, 1] := by
    refine ⟨fun i ↦ by fin_cases i <;> simp, fun β' z' hz' ↦ ?_⟩
    have h0_val : ltsObj X y lam μ 0 ![0, 0, 1, 1] = 1 := by
      simp [ltsObj_def, residual_def, X, jointWitnessX, y, jointWitnessY, Fin.sum_univ_four, μ]
      norm_num
    have hcap_le : cappedLTSObj X y lam μ β' ≤ ltsObj X y lam μ β' z' := by
      rw [cappedLTSObj_def, ltsObj_def]
      have hsum_le : ∑ i : Fin 4, cappedLoss μ (residual X y β' i) ≤
          ∑ i : Fin 4,
            ((1 / 2 : ℝ) * ((residual X y β' i) ^ 2 * (1 - z' i)) + μ * z' i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases hz' i with hz0 | hz1
        · rw [hz0]; simpa using cappedLoss_le_half_sq μ (residual X y β' i)
        · rw [hz1]; simpa using cappedLoss_le_mu μ (residual X y β' i)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
      linarith
    have hcap_ge : 1 ≤ cappedLTSObj X y lam μ β' := by
      rw [cappedLTSObj_def]
      have hnorm : ‖β'‖ ^ 2 = (β' 0) ^ 2 + (β' 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
      by_cases hnorm_ge : 1 / 2 ≤ ‖β'‖ ^ 2
      · have hs : 0 ≤ ∑ i : Fin 4, cappedLoss μ (residual X y β' i) :=
          Finset.sum_nonneg fun i _ ↦ by
            rw [cappedLoss_def]; exact le_min (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
        dsimp [lam]; linarith
      · push Not at hnorm_ge
        have hb0 : |β' 0| < 1 := by
          have : (β' 0) ^ 2 ≤ ‖β'‖ ^ 2 := by linarith [sq_nonneg (β' 1), hnorm]
          exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
        have hb1 : |β' 1| < 1 := by
          have : (β' 1) ^ 2 ≤ ‖β'‖ ^ 2 := by linarith [sq_nonneg (β' 0), hnorm]
          exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
        have hr2 : 8 < residual X y β' 2 := by
          simp [residual_def, Fin.sum_univ_two, X, jointWitnessX, y, jointWitnessY]
          linarith [(abs_lt.mp hb0).2, (abs_lt.mp hb1).2]
        have hr3 : residual X y β' 3 < -18 := by
          simp [residual_def, Fin.sum_univ_two, X, jointWitnessX, y, jointWitnessY]
          linarith [(abs_lt.mp hb0).1, (abs_lt.mp hb1).2]
        have hc2 : cappedLoss μ (residual X y β' 2) = 1 / 2 := by
          rw [cappedLoss_def, min_eq_right]; dsimp [μ]; nlinarith
        have hc3 : cappedLoss μ (residual X y β' 3) = 1 / 2 := by
          rw [cappedLoss_def, min_eq_right]; dsimp [μ]; nlinarith
        have hc0 : 0 ≤ cappedLoss μ (residual X y β' 0) := by
          rw [cappedLoss_def]; exact le_min (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
        have hc1 : 0 ≤ cappedLoss μ (residual X y β' 1) := by
          rw [cappedLoss_def]; exact le_min (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
        rw [Fin.sum_univ_four, hc2, hc3]
        have hlam_nn : 0 ≤ (lam / 2) * ‖β'‖ ^ 2 := by dsimp [lam]; positivity
        linarith
    linarith
  have hbeta0_eq : ∀ b : EuclideanSpace ℝ (Fin 2),
      weightedRidgeMatrix X lam ∅ *ᵥ b.ofLp = weightedRidgeRhs X y ∅ →
      b 0 = -10 / 103 ∧ b 1 = 30 / 103 := by
    intro b hsol
    rw [weightedRidgeMatrix_def, weightedRidgeRhs_def] at hsol
    have hc0 := congrFun hsol 0
    have hc1 := congrFun hsol 1
    simp only [Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two, X, jointWitnessX, y, jointWitnessY, lam,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Finset.notMem_empty, ↓reduceIte,
      smul_eq_mul] at hc0 hc1
    norm_num at hc0 hc1
    exact ⟨by linarith, by linarith⟩
  have hsol_empty : (weightedRidgeSol X y lam ∅) 0 = -10 / 103 ∧
      (weightedRidgeSol X y lam ∅) 1 = 30 / 103 :=
    hbeta0_eq _ (weightedRidgeMatrix_mulVec_sol X y (by norm_num : (0 : ℝ) < lam) ∅)
  have halt1 : altMinSeq X y lam μ 1 = ({2, 3} : Finset (Fin 4)) := by
    rw [altMinSeq_succ, altMinSeq_zero, altMinStep_def]
    ext i
    simp only [mem_altMinSupport_iff, Finset.mem_insert, Finset.mem_singleton, residual_def,
      inner_rowVec_left, Fin.sum_univ_two]
    rw [hsol_empty.1, hsol_empty.2]
    dsimp only [X, jointWitnessX, y, jointWitnessY, μ, Matrix.of_apply]
    fin_cases i <;> simp <;> norm_num
  have hsol23 : weightedRidgeSol X y lam ({2, 3} : Finset (Fin 4)) = 0 := by
    have hpd := posDef_weightedRidgeMatrix X (by norm_num : (0 : ℝ) < lam) ({2, 3} : Finset (Fin 4))
    have hrhs : weightedRidgeRhs X y ({2, 3} : Finset (Fin 4)) = 0 := by
      ext j
      rw [weightedRidgeRhs_def]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, y, jointWitnessY]
    have hmv := weightedRidgeMatrix_mulVec_sol X y (by norm_num : (0 : ℝ) < lam)
      ({2, 3} : Finset (Fin 4))
    rw [hrhs] at hmv
    by_contra hne
    have hne' : (weightedRidgeSol X y lam ({2, 3} : Finset (Fin 4))).ofLp ≠ 0 := fun h ↦
      hne (WithLp.ofLp_injective 2 h)
    have hpos := hpd.dotProduct_mulVec_pos hne'
    rw [hmv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have halt2 : altMinStep X y lam μ ({2, 3} : Finset (Fin 4)) = ({2, 3} : Finset (Fin 4)) := by
    rw [altMinStep_def, hsol23]
    ext i
    simp only [mem_altMinSupport_iff, Finset.mem_insert, Finset.mem_singleton, residual_def,
      inner_rowVec_left, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, y,
      jointWitnessY, μ]
    fin_cases i <;> norm_num
  have hstab : ∀ m ≥ 1, altMinSeq X y lam μ m = ({2, 3} : Finset (Fin 4)) := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction k with
    | zero => simpa using halt1
    | succ k ih =>
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
      rw [altMinSeq_succ, ih (by omega), halt2]
  exact ⟨hinj, hX_ne, hgp, hd_bd, hlts, halt1, hstab, hsol23⟩

attribute [nolint defsWithUnderscore] IsLiteralNonnegWIntFeasible IsPerspRelaxFeasible
  IsPerspRelaxOptimal alg1GDStep alg2Iter alg2MultiplierStep almNu1Update almNu2Update
  almNuMinusUpdate almNuPlusUpdate armijoStep erratum2D erratum2X erratum2Y jointWitnessX
  jointWitnessY

end Papers.arxiv_2604_11584

