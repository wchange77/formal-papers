module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Lei, Aimin Tang, Xudong Wang,
   "Achieving Scalable Capacity in Wireless Mesh Networks", arXiv:2310.20227 (v1),
   https://arxiv.org/abs/2310.20227. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20227.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Multi-Tier Hierarchical Architecture & Routing Probabilities (Section III & Section IV.C.1)

This module formalizes Section III and the routing flow-traversal probability derivation in
Section IV.C.1 of Lei, Tang, and Wang, *Achieving Scalable Capacity in Wireless Mesh Networks*
(`arXiv:2310.20227v1`), under standard Lean axioms:
1. Multi-tier cell area and radius scaling `A_l = n / n_l = l^k` and
   `a_l = a₁ * √(A_l) = a₁ * l^(k / 2)` (`tierCellArea_eq_div`, `tierCellRadius_eq_sqrt_area`,
   Section III.B.2, Eq. (13)).
2. Finiteness of the total node count across `L` tiers (`∑_{l=1}^L n_l ≤ 2 n` for `k ≥ 2`,
   `totalNodes_le_two_mul_n`) and total tier count scaling `L = Θ(n^(1 / k))` from
   `n / L^k = Θ(1)` (`tierCount_isTheta_rpow`, Eq. (14)).
3. Cumulative system resource scaling laws (Section III.B.2, lines 463–492):
   - Total bandwidth `W_tot = ∑_{l=1}^L W_l = Θ(W₁ L^(ψ + 1)) = Θ(n^((ψ + 1) / k))`
     (`totalBandwidth_bounds`, `totalBandwidth_isTheta`, `totalBandwidth_comp_isTheta`).
   - Maximum antenna count `M_max = M_L = Θ(M₁ L^υ) = Θ(n^(υ / k))`
     (`maxAntennaCount_isTheta`, `maxAntennaCount_comp_isTheta`).
   - Adjacent-tier neighbor distance ratio `d_{l+1} / d_l = (1 + 1 / l)^(k / 2)`
     (`tierNeighborDist_ratio`, Eq. (16)) and highest-tier minimum transmit power
     scaling `P_L = Θ(L^(k α_L / 2)) = Θ(n^(α_L / 2))` (`tierMinPower_isTheta`,
     `tierMinPower_highest_isTheta`, `tierMinPower_highest_isBigOmega`, Eqs. (15), (17)).
4. $D$-hop maximum routing flow-traversal probabilities (Section III.B.3 & Section IV.C.1,
   lines 682–713):
   - Ring-averaged hop-distance probability `P_h(h_l = x) = 6 x / (n_l - 1)` in the interior
     regime `b_i(n_l, x) = 6 x` (`tierHopDistanceProb_of_uniform_rings`).
   - Closed-form product `Q_l = ∏_{i=1}^{l-1} (1 - ξ_i)` (`tierTraversalProb_eq_prod`),
     probability bounds `0 ≤ Q_l ≤ 1`, antitonicity `Q_{l+1} ≤ Q_l`, and strict positivity when
     `ξ_i < 1` (`tierTraversalProb_nonneg`, `tierTraversalProb_le_one`,
     `tierTraversalProb_antitone`, `tierTraversalProb_pos_of_lt_one`).

## Main declarations

* `tierCellArea_eq_div`, `tierCellRadius_eq_sqrt_area`, `totalNodes_le_two_mul_n`,
  `tierCount_isTheta_rpow_of_tierNodeCount`, `tierCount_isTheta_rpow`.
* `tendsto_of_isTheta_tierCountReal`, `rpow_comp_isTheta_of_tierCount`.
* `totalBandwidth_bounds`, `totalBandwidth_isTheta`, `totalBandwidth_comp_isTheta`,
  `maxAntennaCount_isTheta`, `maxAntennaCount_comp_isTheta`.
* `tierNeighborDist_ratio`, `tierMinPower_isTheta`, `tierMinPower_highest_isTheta`,
  `tierMinPower_highest_isBigOmega`.
* `tierHopDistanceProb_of_uniform_rings`, `tierLocalFinishProb_of_uniform_rings`,
  `tierTraversalProb_eq_prod`, `tierTraversalProb_nonneg`, `tierTraversalProb_le_one`,
  `tierTraversalProb_antitone`, `tierTraversalProb_anti_of_le`,
  `tierTraversalProb_pos_of_lt_one`, `tierTraversalProb_sub_succ`.

## Source correspondence

* `main.tex` (`arXiv:2310.20227v1`):
  * Section III.B.2 (`Scaling of Network Parameters`, Table I, Eqs. (13)–(17)):
    `tierCellArea_eq_div`, `tierCellRadius_eq_sqrt_area`, `totalNodes_le_two_mul_n`,
    `tierCount_isTheta_rpow_of_tierNodeCount`, `tierCount_isTheta_rpow`, `totalBandwidth_bounds`,
    `totalBandwidth_isTheta`, `totalBandwidth_comp_isTheta`, `maxAntennaCount_isTheta`,
    `maxAntennaCount_comp_isTheta`, `tierNeighborDist_ratio`, `tierMinPower_isTheta`,
    `tierMinPower_highest_isTheta`, `tierMinPower_highest_isBigOmega`.
  * Section III.B.3 & Section IV.C.1 (`$D$-hop Maximum Routing Policy`, lines 682–713):
    `tierHopDistanceProb_of_uniform_rings`, `tierLocalFinishProb_of_uniform_rings`,
    `tierTraversalProb_eq_prod`, `tierTraversalProb_nonneg`, `tierTraversalProb_le_one`,
    `tierTraversalProb_antitone`, `tierTraversalProb_anti_of_le`,
    `tierTraversalProb_pos_of_lt_one`, `tierTraversalProb_sub_succ`.
-/

public section

namespace Papers.arxiv_2310_20227

open Asymptotics Filter Finset

/-! ### 1. Multi-Tier Parameter Scaling Laws (Section III.B.2, Table I, Eqs. (6)–(10)) -/

/-- Normalized tier-`l` cell area equals the ratio `n / n_l` of total data nodes to tier-`l`
nodes for `n > 0` and `l ≥ 1` (Section III.B.2, line 447). -/
theorem tierCellArea_eq_div {n : ℝ} (hn : 0 < n) (k : ℝ) {l : ℕ} (_hl : 1 ≤ l) :
    n / tierNodeCount n k l = tierCellArea k l := by
  rw [tierNodeCount_def, tierCellArea_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hn.ne']

/-- Tier-`l` cell radius scales as the square root of the normalized cell area:
`a_l = a₁ * √(A_l) = a₁ * l^(k / 2)` for `l ≥ 1` (Section III.B.2, Eq. (13)). -/
theorem tierCellRadius_eq_sqrt_area (a₁ k : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    tierCellRadius a₁ k l = a₁ * Real.sqrt (tierCellArea k l) := by
  rw [tierCellRadius_def, tierCellArea_def]
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl_pos.le, mul_one_div]

/-- Private helper: partial sums of inverse squares satisfy `∑_{l=1}^L 1 / l^2 ≤ 2 - 1 / L`
for all `L ≥ 1`. -/
private lemma sum_Icc_inv_sq_le {L : ℕ} (hL : 1 ≤ L) :
    ∑ l ∈ Finset.Icc 1 L, (1 : ℝ) / (l : ℝ) ^ (2 : ℕ) ≤ 2 - 1 / (L : ℝ) := by
  induction L, hL using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤
        1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
          1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hm_pos.ne']
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos) ?_
      push_cast
      nlinarith
    linarith

/-- For `k ≥ 2` and `n ≥ 0`, the total number of nodes across any `L ≥ 1` tiers is bounded above
by `2 n` (Section III.B.2, line 445). -/
theorem totalNodes_le_two_mul_n {n k : ℝ} (hn : 0 ≤ n) (hk : 2 ≤ k) {L : ℕ} (hL : 1 ≤ L) :
    ∑ l ∈ Finset.Icc 1 L, tierNodeCount n k l ≤ 2 * n := by
  have hsum_eq : ∑ l ∈ Finset.Icc 1 L, tierNodeCount n k l =
      n * ∑ l ∈ Finset.Icc 1 L, (1 : ℝ) / (l : ℝ) ^ k := by
    simp only [tierNodeCount_def, div_eq_mul_inv, ← Finset.mul_sum]
    ring
  rw [hsum_eq]
  have hterm : ∀ l ∈ Finset.Icc 1 L,
      (1 : ℝ) / (l : ℝ) ^ k ≤ (1 : ℝ) / (l : ℝ) ^ (2 : ℕ) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hl_one : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl.1
    have hpos2 : (0 : ℝ) < (l : ℝ) ^ (2 : ℕ) := pow_pos (by positivity) 2
    refine one_div_le_one_div_of_le hpos2 ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl_one (by exact_mod_cast hk)
  have hsum_le : ∑ l ∈ Finset.Icc 1 L, (1 : ℝ) / (l : ℝ) ^ k ≤ 2 := by
    calc
      ∑ l ∈ Finset.Icc 1 L, (1 : ℝ) / (l : ℝ) ^ k
          ≤ ∑ l ∈ Finset.Icc 1 L, (1 : ℝ) / (l : ℝ) ^ (2 : ℕ) := Finset.sum_le_sum hterm
      _ ≤ 2 - 1 / (L : ℝ) := sum_Icc_inv_sq_le hL
      _ ≤ 2 := by
        have : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
        linarith
  calc
    n * ∑ l ∈ Finset.Icc 1 L, (1 : ℝ) / (l : ℝ) ^ k ≤ n * 2 :=
      mul_le_mul_of_nonneg_left hsum_le hn
    _ = 2 * n := by ring

/-- If `k > 0`, `L n ≥ 1`, and the top-tier node count `tierNodeCount n k (L n)` is `Θ(1)`, then
the number of tiers scales as `L(n) = Θ(n^(1 / k))` (Section III.B.2, Eq. (14)). -/
theorem tierCount_isTheta_rpow_of_tierNodeCount {k : ℝ} (hk : 0 < k) {L : ℕ → ℕ}
    (hL : ∀ n, 1 ≤ L n)
    (hΘ : (fun n : ℕ ↦ tierNodeCount (n : ℝ) k (L n)) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (L n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ tierCountReal (n : ℝ) k) := by
  have hΘ' : (fun n : ℕ ↦ (n : ℝ) / ((L n : ℝ) ^ k)) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa [tierNodeCount_def] using hΘ
  have hnonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) / ((L n : ℝ) ^ k) :=
    Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg n)
      (Real.rpow_nonneg (Nat.cast_nonneg _) k)
  have hone_nonneg : ∀ᶠ _ : ℕ in atTop, (0 : ℝ) ≤ 1 := Eventually.of_forall fun _ ↦ zero_le_one
  have hrpow : (fun n : ℕ ↦ ((n : ℝ) / ((L n : ℝ) ^ k)) ^ (1 / k)) =Θ[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa [Real.one_rpow] using hΘ'.rpow (r := 1 / k) hnonneg hone_nonneg
  have hdiv_eq : ∀ n : ℕ,
      ((n : ℝ) / ((L n : ℝ) ^ k)) ^ (1 / k) = (n : ℝ) ^ (1 / k) / (L n : ℝ) := by
    intro n
    have hLn_nonneg : (0 : ℝ) ≤ (L n : ℝ) := Nat.cast_nonneg (L n)
    rw [Real.div_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hLn_nonneg k),
      ← Real.rpow_mul hLn_nonneg, mul_one_div_cancel hk.ne', Real.rpow_one]
  have hdiv : (fun n : ℕ ↦ (n : ℝ) ^ (1 / k) / (L n : ℝ)) =Θ[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
    ⟨hrpow.1.congr' (Eventually.of_forall hdiv_eq) EventuallyEq.rfl,
      hrpow.2.congr' EventuallyEq.rfl (Eventually.of_forall hdiv_eq)⟩
  have hmul : (fun n : ℕ ↦ (L n : ℝ) * ((n : ℝ) ^ (1 / k) / (L n : ℝ))) =Θ[atTop]
      (fun n : ℕ ↦ (L n : ℝ) * 1) :=
    (isTheta_refl (fun n : ℕ ↦ (L n : ℝ)) atTop).mul hdiv
  have hmul_eq : ∀ n : ℕ, (L n : ℝ) * ((n : ℝ) ^ (1 / k) / (L n : ℝ)) = (n : ℝ) ^ (1 / k) := by
    intro n
    have hLn_ne : (L n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hL n; omega)
    exact mul_div_cancel₀ _ hLn_ne
  have hL_rpow : (fun n : ℕ ↦ (n : ℝ) ^ (1 / k)) =Θ[atTop] (fun n : ℕ ↦ (L n : ℝ)) :=
    ⟨hmul.1.congr' (Eventually.of_forall hmul_eq) (Eventually.of_forall fun _ ↦ mul_one _),
      hmul.2.congr' (Eventually.of_forall fun _ ↦ mul_one _) (Eventually.of_forall hmul_eq)⟩
  simpa [tierCountReal_def] using hL_rpow.symm

/-- If `k > 0`, `L n ≥ 1`, and `n / (L n)^k = Θ(1)`, then `L(n) = Θ(n^(1 / k))`
(Section III.B.2, Eq. (14)). -/
theorem tierCount_isTheta_rpow {k : ℝ} (hk : 0 < k) {L : ℕ → ℕ} (hL : ∀ n, 1 ≤ L n)
    (hΘ : (fun n : ℕ ↦ (n : ℝ) / ((L n : ℝ) ^ k)) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (L n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ tierCountReal (n : ℝ) k) :=
  tierCount_isTheta_rpow_of_tierNodeCount hk hL (by simpa [tierNodeCount_def] using hΘ)

/-- Any tier-count schedule satisfying `L(n) = Θ(n^(1 / k))` with `k > 0` diverges to `+∞`. -/
theorem tendsto_of_isTheta_tierCountReal {k : ℝ} (hk : 0 < k) {L : ℕ → ℕ}
    (hLΘ : (fun n : ℕ ↦ (L n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ tierCountReal (n : ℝ) k)) :
    Tendsto L atTop atTop := by
  have hrpow_top : Tendsto (fun n : ℕ ↦ tierCountReal (n : ℝ) k) atTop atTop := by
    simp_rw [tierCountReal_def]
    exact (tendsto_rpow_atTop (one_div_pos.mpr hk)).comp tendsto_natCast_atTop_atTop
  obtain ⟨c, hc, hbound⟩ := hLΘ.2.exists_pos
  have hc_top : Tendsto (fun n : ℕ ↦ c⁻¹ * tierCountReal (n : ℝ) k) atTop atTop :=
    hrpow_top.const_mul_atTop (inv_pos.mpr hc)
  have hL_real_top : Tendsto (fun n : ℕ ↦ (L n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hc_top
    filter_upwards [hbound.bound] with n hn
    have htr_nonneg : 0 ≤ tierCountReal (n : ℝ) k := by
      rw [tierCountReal_def]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    have h1 : c⁻¹ * ‖tierCountReal (n : ℝ) k‖ ≤ ‖(L n : ℝ)‖ := (inv_mul_le_iff₀ hc).mpr hn
    rwa [Real.norm_of_nonneg htr_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg (L n))] at h1
  exact tendsto_natCast_atTop_iff.mp hL_real_top

/-- If `L(n) = Θ(n^(1 / k))`, then `(L n)^r = Θ(n^(r / k))` for every real exponent `r`. -/
theorem rpow_comp_isTheta_of_tierCount {k : ℝ} {L : ℕ → ℕ}
    (hLΘ : (fun n : ℕ ↦ (L n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ tierCountReal (n : ℝ) k)) (r : ℝ) :
    (fun n : ℕ ↦ (L n : ℝ) ^ r) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (r / k)) := by
  have hL_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ (L n : ℝ) :=
    Eventually.of_forall fun n ↦ Nat.cast_nonneg (L n)
  have htr_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ tierCountReal (n : ℝ) k :=
    Eventually.of_forall fun n ↦ by
      rw [tierCountReal_def]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hrpow := hLΘ.rpow (r := r) hL_nonneg htr_nonneg
  have hrhs_eq : ∀ n : ℕ, tierCountReal (n : ℝ) k ^ r = (n : ℝ) ^ (r / k) := by
    intro n
    rw [tierCountReal_def, ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_eq_div]
  exact ⟨hrpow.1.congr' EventuallyEq.rfl (Eventually.of_forall hrhs_eq),
    hrpow.2.congr' (Eventually.of_forall hrhs_eq) EventuallyEq.rfl⟩

/-- Private helper: Bernoulli lower bound `(x + 1)^(ψ + 1) ≤ x^(ψ + 1) + (ψ + 1) * (x + 1)^ψ`
for `x ≥ 1` and `ψ ≥ 0`. -/
private lemma rpow_succ_le_add_mul_rpow {x ψ : ℝ} (hx : 1 ≤ x) (hψ : 0 ≤ ψ) :
    (x + 1) ^ (ψ + 1) ≤ x ^ (ψ + 1) + (ψ + 1) * (x + 1) ^ ψ := by
  have hy_pos : 0 < x + 1 := by linarith
  have hs_ge : -1 ≤ -1 / (x + 1) := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_one_of_le₀ (by linarith) hy_pos.le
  have hbern := one_add_mul_self_le_rpow_one_add hs_ge (by linarith : (1 : ℝ) ≤ ψ + 1)
  have hbase : 1 + -1 / (x + 1) = x / (x + 1) := by
    field_simp [hy_pos.ne']
    ring
  rw [hbase, Real.div_rpow (by linarith) hy_pos.le] at hbern
  have hmul := mul_le_mul_of_nonneg_left hbern (Real.rpow_pos_of_pos hy_pos (ψ + 1)).le
  have hlhs : (x + 1) ^ (ψ + 1) * (1 + (ψ + 1) * (-1 / (x + 1))) =
      (x + 1) ^ (ψ + 1) - (ψ + 1) * (x + 1) ^ ψ := by
    have hsplit : (x + 1) ^ (ψ + 1) = (x + 1) ^ ψ * (x + 1) := by
      rw [Real.rpow_add hy_pos, Real.rpow_one]
    calc
      (x + 1) ^ (ψ + 1) * (1 + (ψ + 1) * (-1 / (x + 1)))
          = (x + 1) ^ (ψ + 1) - (ψ + 1) * ((x + 1) ^ ψ * (x + 1) / (x + 1)) := by
            rw [hsplit]
            ring
      _ = (x + 1) ^ (ψ + 1) - (ψ + 1) * (x + 1) ^ ψ := by
            rw [mul_div_cancel_right₀ _ hy_pos.ne']
  have hrhs : (x + 1) ^ (ψ + 1) * (x ^ (ψ + 1) / (x + 1) ^ (ψ + 1)) = x ^ (ψ + 1) :=
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy_pos (ψ + 1)).ne'
  rw [hlhs, hrhs] at hmul
  linarith

/-- Two-sided polynomial bounds on total system bandwidth `W_tot = ∑_{l=1}^L W₁ l^ψ` for
`W₁ > 0`, `ψ ≥ 0`, and `L ≥ 1`:
`W₁ * (L^(ψ + 1) / (ψ + 1)) ≤ totalBandwidth W₁ ψ L ≤ W₁ * L^(ψ + 1)`
(Section III.B.2, line 465). -/
theorem totalBandwidth_bounds {W₁ ψ : ℝ} (hW₁ : 0 < W₁) (hψ : 0 ≤ ψ) {L : ℕ} (hL : 1 ≤ L) :
    W₁ * ((L : ℝ) ^ (ψ + 1) / (ψ + 1)) ≤ totalBandwidth W₁ ψ L ∧
      totalBandwidth W₁ ψ L ≤ W₁ * (L : ℝ) ^ (ψ + 1) := by
  have hlower_sum : (L : ℝ) ^ (ψ + 1) ≤ (ψ + 1) * ∑ l ∈ Finset.Icc 1 L, (l : ℝ) ^ ψ := by
    induction L, hL using Nat.le_induction with
    | base =>
      simp [hψ]
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add]
      have hstep := rpow_succ_le_add_mul_rpow (Nat.one_le_cast.mpr hm) hψ
      push_cast
      linarith
  have hupper_sum : ∑ l ∈ Finset.Icc 1 L, (l : ℝ) ^ ψ ≤ (L : ℝ) ^ (ψ + 1) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      ∑ l ∈ Finset.Icc 1 L, (l : ℝ) ^ ψ
          ≤ ∑ _l ∈ Finset.Icc 1 L, (L : ℝ) ^ ψ := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            rw [Finset.mem_Icc] at hl
            exact Real.rpow_le_rpow (Nat.cast_nonneg l) (Nat.cast_le.mpr hl.2) hψ
      _ = (L : ℝ) * (L : ℝ) ^ ψ := by
            simp [Nat.card_Icc]
      _ = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ ψ := by
            rw [Real.rpow_one]
      _ = (L : ℝ) ^ (ψ + 1) := by
            rw [← Real.rpow_add hL_pos, add_comm]
  rw [totalBandwidth_def]
  have hsum_eq : ∑ l ∈ Finset.Icc 1 L, tierBandwidth W₁ ψ l =
      W₁ * ∑ l ∈ Finset.Icc 1 L, (l : ℝ) ^ ψ := by
    simp only [tierBandwidth_def, ← Finset.mul_sum]
  rw [hsum_eq]
  refine ⟨mul_le_mul_of_nonneg_left ((div_le_iff₀' (by linarith)).mpr hlower_sum) hW₁.le,
    mul_le_mul_of_nonneg_left hupper_sum hW₁.le⟩

/-- Total system bandwidth scales as `W_tot = Θ(W₁ * L^(ψ + 1))` as `L → ∞` for `W₁ > 0` and
`ψ ≥ 0` (Section III.B.2, line 465). -/
theorem totalBandwidth_isTheta {W₁ ψ : ℝ} (hW₁ : 0 < W₁) (hψ : 0 ≤ ψ) :
    (fun L : ℕ ↦ totalBandwidth W₁ ψ L) =Θ[atTop] (fun L : ℕ ↦ W₁ * (L : ℝ) ^ (ψ + 1)) := by
  refine IsBigO.antisymm ?_ ?_
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    obtain ⟨hlo, hhi⟩ := totalBandwidth_bounds hW₁ hψ hL
    have hnonneg : 0 ≤ totalBandwidth W₁ ψ L := by
      have : 0 ≤ W₁ * ((L : ℝ) ^ (ψ + 1) / (ψ + 1)) := by positivity
      linarith
    have hrhs_nonneg : 0 ≤ W₁ * (L : ℝ) ^ (ψ + 1) := by positivity
    rw [one_mul, Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrhs_nonneg]
    exact hhi
  · refine IsBigO.of_bound (ψ + 1) ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    obtain ⟨hlo, _⟩ := totalBandwidth_bounds hW₁ hψ hL
    have hnonneg : 0 ≤ totalBandwidth W₁ ψ L := by
      have : 0 ≤ W₁ * ((L : ℝ) ^ (ψ + 1) / (ψ + 1)) := by positivity
      linarith
    have hrhs_nonneg : 0 ≤ W₁ * (L : ℝ) ^ (ψ + 1) := by positivity
    rw [Real.norm_of_nonneg hrhs_nonneg, Real.norm_of_nonneg hnonneg]
    have hmul := mul_le_mul_of_nonneg_left hlo (by linarith : 0 ≤ ψ + 1)
    have hcancel : (ψ + 1) * (W₁ * ((L : ℝ) ^ (ψ + 1) / (ψ + 1))) =
        W₁ * (L : ℝ) ^ (ψ + 1) := by
      field_simp [(by linarith : ψ + 1 ≠ 0)]
    linarith

/-- Composing `totalBandwidth` with `L(n) = Θ(n^(1 / k))` yields
`W_tot = Θ(n^((ψ + 1) / k))` for `W₁ > 0`, `ψ ≥ 0`, and `k > 0` (Section III.B.2, line 465). -/
theorem totalBandwidth_comp_isTheta {W₁ ψ k : ℝ} (hW₁ : 0 < W₁) (hψ : 0 ≤ ψ) (hk : 0 < k)
    {L : ℕ → ℕ}
    (hLΘ : (fun n : ℕ ↦ (L n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ tierCountReal (n : ℝ) k)) :
    (fun n : ℕ ↦ totalBandwidth W₁ ψ (L n)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((ψ + 1) / k)) := by
  have hL_top := tendsto_of_isTheta_tierCountReal hk hLΘ
  have h1 := (totalBandwidth_isTheta hW₁ hψ).comp_tendsto hL_top
  have h2 : (fun n : ℕ ↦ W₁ * (L n : ℝ) ^ (ψ + 1)) =Θ[atTop]
      (fun n : ℕ ↦ (L n : ℝ) ^ (ψ + 1)) :=
    (isTheta_const_mul_left hW₁.ne' (f := fun n : ℕ ↦ (L n : ℝ) ^ (ψ + 1)) (l := atTop)).mpr
      (isTheta_refl _ _)
  exact (h1.trans h2).trans (rpow_comp_isTheta_of_tierCount hLΘ (ψ + 1))

/-- Maximum per-node antenna count scales as `M_max = Θ(M₁ * L^υ)` as `L → ∞`
(Section III.B.2, line 469). -/
theorem maxAntennaCount_isTheta (M₁ υ : ℝ) :
    (fun L : ℕ ↦ maxAntennaCount M₁ υ L) =Θ[atTop] (fun L : ℕ ↦ M₁ * (L : ℝ) ^ υ) := by
  simpa [maxAntennaCount_def, tierAntennaCount_def] using
    isTheta_refl (fun L : ℕ ↦ M₁ * (L : ℝ) ^ υ) atTop

/-- Composing `maxAntennaCount` with `L(n) = Θ(n^(1 / k))` yields `M_max = Θ(n^(υ / k))` for
`M₁ > 0` and `k > 0` (Section III.B.2, line 469). -/
theorem maxAntennaCount_comp_isTheta {M₁ k : ℝ} (hM₁ : 0 < M₁) (υ : ℝ) (hk : 0 < k)
    {L : ℕ → ℕ}
    (hLΘ : (fun n : ℕ ↦ (L n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ tierCountReal (n : ℝ) k)) :
    (fun n : ℕ ↦ maxAntennaCount M₁ υ (L n)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (υ / k)) := by
  have hL_top := tendsto_of_isTheta_tierCountReal hk hLΘ
  have h1 := (maxAntennaCount_isTheta M₁ υ).comp_tendsto hL_top
  have h2 : (fun n : ℕ ↦ M₁ * (L n : ℝ) ^ υ) =Θ[atTop] (fun n : ℕ ↦ (L n : ℝ) ^ υ) :=
    (isTheta_const_mul_left hM₁.ne' (f := fun n : ℕ ↦ (L n : ℝ) ^ υ) (l := atTop)).mpr
      (isTheta_refl _ _)
  exact (h1.trans h2).trans (rpow_comp_isTheta_of_tierCount hLΘ υ)

/-- Adjacent-tier neighbor distance ratio `d_{l+1} / d_l = (1 + 1 / l)^(k / 2)` for `d₁ > 0` and
`l ≥ 1` (Section III.B.2, Eq. (16)). -/
theorem tierNeighborDist_ratio {d₁ : ℝ} (hd₁ : 0 < d₁) (k : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    tierNeighborDist d₁ k (l + 1) / tierNeighborDist d₁ k l = (1 + 1 / (l : ℝ)) ^ (k / 2) := by
  rw [tierNeighborDist_def, tierNeighborDist_def, mul_div_mul_left _ _ hd₁.ne']
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase : ((l + 1 : ℕ) : ℝ) / (l : ℝ) = 1 + 1 / (l : ℝ) := by
    push_cast
    field_simp [hl_pos.ne']
  rw [← Real.div_rpow (by positivity) hl_pos.le, hbase]

/-- Minimum required per-antenna transmit power scales as `P_L = Θ(L^(k * α_L / 2))` as `L → ∞`
for `P₀ > 0`, `d₁ > 0`, and `C_L > 0` (Section III.B.2, Eq. (15)). -/
theorem tierMinPower_isTheta {P₀ d₁ C_L : ℝ} (hP₀ : 0 < P₀) (hd₁ : 0 < d₁) (hC_L : 0 < C_L)
    (α_L k : ℝ) :
    (fun L : ℕ ↦ tierMinPower P₀ d₁ α_L C_L k L) =Θ[atTop]
      (fun L : ℕ ↦ (L : ℝ) ^ (k * α_L / 2)) := by
  have hc_pos : 0 < P₀ * d₁ ^ α_L / C_L := by positivity
  have heq : ∀ L : ℕ, tierMinPower P₀ d₁ α_L C_L k L =
      (P₀ * d₁ ^ α_L / C_L) * (L : ℝ) ^ (k * α_L / 2) := by
    intro L
    rw [tierMinPower_def, tierNeighborDist_def,
      Real.mul_rpow hd₁.le (Real.rpow_nonneg (Nat.cast_nonneg L) _),
      ← Real.rpow_mul (Nat.cast_nonneg L)]
    have hexp : k / 2 * α_L = k * α_L / 2 := by ring
    rw [hexp]
    ring
  simp_rw [heq]
  exact (isTheta_const_mul_left hc_pos.ne'
    (f := fun L : ℕ ↦ (L : ℝ) ^ (k * α_L / 2)) (l := atTop)).mpr (isTheta_refl _ _)

/-- Composing `tierMinPower` with `L(n) = Θ(n^(1 / k))` yields
`P_{L(n)} = Θ(n^(α_L / 2))` for `P₀ > 0`, `d₁ > 0`, `C_L > 0`, and `k > 0`
(Section III.B.2, Eq. (17)). -/
theorem tierMinPower_highest_isTheta {P₀ d₁ C_L k : ℝ} (hP₀ : 0 < P₀) (hd₁ : 0 < d₁)
    (hC_L : 0 < C_L) (α_L : ℝ) (hk : 0 < k) {L : ℕ → ℕ}
    (hLΘ : (fun n : ℕ ↦ (L n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ tierCountReal (n : ℝ) k)) :
    (fun n : ℕ ↦ tierMinPower P₀ d₁ α_L C_L k (L n)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α_L / 2)) := by
  have hL_top := tendsto_of_isTheta_tierCountReal hk hLΘ
  have h1 := (tierMinPower_isTheta hP₀ hd₁ hC_L α_L k).comp_tendsto hL_top
  have h2 := rpow_comp_isTheta_of_tierCount hLΘ (k * α_L / 2)
  have hexp : (k * α_L / 2) / k = α_L / 2 := by
    field_simp [hk.ne']
  have h12 := h1.trans h2
  have hcongr : ∀ n : ℕ, (n : ℝ) ^ ((k * α_L / 2) / k) = (n : ℝ) ^ (α_L / 2) :=
    fun n ↦ by rw [hexp]
  exact ⟨h12.1.congr' EventuallyEq.rfl (Eventually.of_forall hcongr),
    h12.2.congr' (Eventually.of_forall hcongr) EventuallyEq.rfl⟩

/-- Highest-tier minimum required transmit power satisfies the lower asymptotic bound
`P_{L(n)} = Ω(n^(α_L / 2))` whenever `L(n) = Θ(n^(1 / k))`
(Section III.B.2, Eq. (17)). -/
theorem tierMinPower_highest_isBigOmega {P₀ d₁ C_L k : ℝ} (hP₀ : 0 < P₀) (hd₁ : 0 < d₁)
    (hC_L : 0 < C_L) (α_L : ℝ) (hk : 0 < k) {L : ℕ → ℕ}
    (hLΘ : (fun n : ℕ ↦ (L n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ tierCountReal (n : ℝ) k)) :
    (fun n : ℕ ↦ (n : ℝ) ^ (α_L / 2)) =O[atTop]
      (fun n : ℕ ↦ tierMinPower P₀ d₁ α_L C_L k (L n)) :=
  (tierMinPower_highest_isTheta hP₀ hd₁ hC_L α_L hk hLΘ).2

/-! ### 2. $D$-Hop Maximum Routing Flow-Traversal Probabilities (Section III.B.3 & IV.C.1) -/

/-- When edge effects are negligible so that every node has `b_i(n_l, x) = 6 x` nodes at hop
distance `x`, the empirical hop-distance probability simplifies to `P_h(h_l = x) = 6 x / (n_l - 1)`
for `n_l ≥ 2` (Section IV.C.1, line 683). -/
theorem tierHopDistanceProb_of_uniform_rings {n_l : ℕ} (hn : 2 ≤ n_l) {b : Fin n_l → ℕ → ℕ}
    {x : ℕ} (hb : ∀ i : Fin n_l, b i x = 6 * x) :
    tierHopDistanceProb n_l b x = 6 * (x : ℝ) / ((n_l : ℝ) - 1) := by
  rw [tierHopDistanceProb_def]
  have hn_pos : (0 : ℝ) < (n_l : ℝ) := Nat.cast_pos.mpr (by omega)
  simp_rw [hb, Nat.cast_mul, Nat.cast_ofNat]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div,
    inv_mul_cancel_left₀ hn_pos.ne']

/-- Private helper: `2 * ∑_{x=1}^D (x : ℝ) = D * (D + 1)` for all `D : ℕ`. -/
private lemma two_mul_sum_Icc_natCast (D : ℕ) :
    2 * ∑ x ∈ Finset.Icc 1 D, (x : ℝ) = (D : ℝ) * ((D : ℝ) + 1) := by
  induction D with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

/-- Under the uniform-ring approximation `b_i(n_l, x) = 6 x` (`n_l ≥ 2`), the local completion
probability within `D_l` hops evaluates to `ξ_l = 3 D_l (D_l + 1) / (n_l - 1)`
(Section IV.C.1, lines 683–699). -/
theorem tierLocalFinishProb_of_uniform_rings {n_l : ℕ} (hn : 2 ≤ n_l) {b : Fin n_l → ℕ → ℕ}
    (hb : ∀ (i : Fin n_l) (x : ℕ), b i x = 6 * x) (D_l : ℕ) :
    tierLocalFinishProb n_l b D_l =
      3 * (D_l : ℝ) * ((D_l : ℝ) + 1) / ((n_l : ℝ) - 1) := by
  rw [tierLocalFinishProb_def]
  have hterm : ∀ x ∈ Finset.Icc 1 D_l,
      tierHopDistanceProb n_l b x = 6 * (x : ℝ) / ((n_l : ℝ) - 1) :=
    fun x _ ↦ tierHopDistanceProb_of_uniform_rings hn (fun i ↦ hb i x)
  rw [Finset.sum_congr rfl hterm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum := two_mul_sum_Icc_natCast D_l
  calc
    6 * (∑ x ∈ Finset.Icc 1 D_l, (x : ℝ)) * ((n_l : ℝ) - 1)⁻¹
        = 3 * (2 * ∑ x ∈ Finset.Icc 1 D_l, (x : ℝ)) * ((n_l : ℝ) - 1)⁻¹ := by ring
    _ = 3 * ((D_l : ℝ) * ((D_l : ℝ) + 1)) * ((n_l : ℝ) - 1)⁻¹ := by rw [hsum]
    _ = 3 * (D_l : ℝ) * ((D_l : ℝ) + 1) / ((n_l : ℝ) - 1) := by ring

/-- Closed-form product formula `Q_l = ∏_{i=1}^{l-1} (1 - ξ_i)` for the tier-`l` flow-traversal
probability for all `l ≥ 1` (Section IV.C.1, line 711). -/
theorem tierTraversalProb_eq_prod (ξ : ℕ → ℝ) {l : ℕ} (hl : 1 ≤ l) :
    tierTraversalProb ξ l = ∏ i ∈ Finset.Icc 1 (l - 1), (1 - ξ i) := by
  induction l, hl using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [tierTraversalProb_succ hm ξ, ih, Nat.add_sub_cancel]
    have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnotmem]

/-- When local completion probabilities satisfy `0 ≤ ξ_i ≤ 1`, the flow-traversal probability
`Q_l` is nonnegative for every tier `l ≥ 1`. -/
theorem tierTraversalProb_nonneg {ξ : ℕ → ℝ} (hξ : ∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) {l : ℕ} (hl : 1 ≤ l) :
    0 ≤ tierTraversalProb ξ l := by
  rw [tierTraversalProb_eq_prod ξ hl]
  exact Finset.prod_nonneg fun i _ ↦ by linarith [(hξ i).2]

/-- When local completion probabilities satisfy `0 ≤ ξ_i ≤ 1`, the flow-traversal probability
`Q_l` is bounded above by `1` for every tier `l ≥ 1`. -/
theorem tierTraversalProb_le_one {ξ : ℕ → ℝ} (hξ : ∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) {l : ℕ} (hl : 1 ≤ l) :
    tierTraversalProb ξ l ≤ 1 := by
  rw [tierTraversalProb_eq_prod ξ hl]
  refine (Finset.prod_induction (fun i ↦ 1 - ξ i) (fun x ↦ 0 ≤ x ∧ x ≤ 1) ?_
    ⟨zero_le_one, le_rfl⟩ ?_).2
  · intro a b ha hb
    exact ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩
  · intro i _
    exact ⟨by linarith [(hξ i).2], by linarith [(hξ i).1]⟩

/-- When `0 ≤ ξ_i ≤ 1`, the tier traversal probabilities are antitone across adjacent tiers:
`Q_{l+1} ≤ Q_l` for all `l ≥ 1`. -/
theorem tierTraversalProb_antitone {ξ : ℕ → ℝ} (hξ : ∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) {l : ℕ} (hl : 1 ≤ l) :
    tierTraversalProb ξ (l + 1) ≤ tierTraversalProb ξ l := by
  rw [tierTraversalProb_succ hl ξ]
  have hQ_nonneg := tierTraversalProb_nonneg hξ hl
  have h1_le : 1 - ξ l ≤ 1 := by linarith [(hξ l).1]
  calc
    (1 - ξ l) * tierTraversalProb ξ l ≤ 1 * tierTraversalProb ξ l :=
      mul_le_mul_of_nonneg_right h1_le hQ_nonneg
    _ = tierTraversalProb ξ l := one_mul _

/-- When `0 ≤ ξ_i ≤ 1`, the tier traversal probabilities are antitone across all tiers
`1 ≤ l₁ ≤ l₂`: `Q_{l₂} ≤ Q_{l₁}`. -/
theorem tierTraversalProb_anti_of_le {ξ : ℕ → ℝ} (hξ : ∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1)
    {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hle : l₁ ≤ l₂) :
    tierTraversalProb ξ l₂ ≤ tierTraversalProb ξ l₁ := by
  induction l₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    exact (tierTraversalProb_antitone hξ (le_trans hl₁ hm)).trans ih

/-- If `ξ_i < 1` for every tier `i`, then `Q_l > 0` for every tier `l ≥ 1`. -/
theorem tierTraversalProb_pos_of_lt_one {ξ : ℕ → ℝ} (hξ : ∀ i, ξ i < 1) {l : ℕ} (hl : 1 ≤ l) :
    0 < tierTraversalProb ξ l := by
  rw [tierTraversalProb_eq_prod ξ hl]
  exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hξ i)

/-- The difference `Q_l - Q_{l+1}` equals `ξ_l * Q_l`, representing the fraction of S-D flows
completed locally at tier `l` (Section IV.C.1, line 722). -/
theorem tierTraversalProb_sub_succ (ξ : ℕ → ℝ) {l : ℕ} (hl : 1 ≤ l) :
    tierTraversalProb ξ l - tierTraversalProb ξ (l + 1) = ξ l * tierTraversalProb ξ l := by
  rw [tierTraversalProb_succ hl ξ]
  ring

end Papers.arxiv_2310_20227
