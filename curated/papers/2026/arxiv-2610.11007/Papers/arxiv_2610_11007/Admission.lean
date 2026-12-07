module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexuan Liu, Yuning Yang, Tiancheng Zhao,
   "Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
   Feedback", arXiv:2610.11007 (v1), https://arxiv.org/abs/2610.11007. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2610_11007.Admission.Bounds
public import Papers.arxiv_2610_11007.Admission.Process

import PaperLib.Probability.Concentration.SequentialChernoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sliding-Window Admission Thresholds under Censored Sightings

This module formalizes the sliding-window candidate admission model, false-inclusion probability
bounds, expected admission delay bounds, and optimality of the two-sighting threshold from
Section 4.3 and Appendix C.4 of Zexuan Liu, Yuning Yang, and Tiancheng Zhao,
*Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
Feedback* (`arXiv:2610.11007v1`), under standard Lean axioms.

## Main declarations

- `binomial_tail_le_choose_mul_pow`, `binomial_tail_le_pow_div_factorial`,
  `binomial_tail_le_mul_pow_div_factorial`: upper tail bounds for the binomial distribution via
  a union bound over $j$-element subsets.
- `sightingMeasure`, `sightingWindow`, `windowSightings`, `admissionTime`: i.i.d. Bernoulli
  sighting process on `ℕ → Bool`, sliding window of $W$ sessions, window sighting count, and
  1-indexed stopping time $\tau_k \in \mathbb{N}^\infty$ for reaching $k$ sightings in a window.
- `falseInclusionProb`, `expectedDelayENNReal`, `expectedDelayReal`, `admissionLossENNReal`,
  `admissionLossReal`: false inclusion probability $P_{\mathrm{FI}}(k)$, expected admission delay
  $\mathbb{E}_\pi[\tau_k]$ in `ℝ≥0∞` and `ℝ`, and expected admission loss $\mathcal{L}(k)$.
- `falseInclusionProb_one`, `falseInclusionProb_le_mul_binomial_tail`,
  `falseInclusionProb_le_mul_choose_mul_pow`, `falseInclusionProb_le_mul_pow_div_factorial`:
  exact false-inclusion probability for $k = 1$ and binomial upper bounds for general $k \ge 1$.
- `expectedDelayENNReal_ge_div`, `expectedDelayReal_ge_div`, `twoSightingWindowProb_pos`,
  `expectedDelayENNReal_one`, `expectedDelayReal_one`, `expectedDelayENNReal_two`,
  `expectedDelayReal_two`: general lower bound $\mathbb{E}_\pi[\tau_k] \ge k/\pi$ and exact
  expected-delay formulas for $k = 1$ and $k = 2$.
- `admission_two_optimal_of_conditions`, `admission_two_optimal_real_of_conditions`,
  `admission_two_optimal`, `admission_two_optimal_real`,
  `exists_admission_two_optimal_witness`: unique optimality of $k = 2$ over all $k \ge 1$ under
  both the sharp two-condition criterion and the explicit parameter band, together with a
  concrete non-degenerate parameter witness.

## Source correspondence

- Binomial tail inequality: Appendix C.4, Lemma C.7.
- Sliding-window admission policy $\tau_k$, false inclusion $P_{\mathrm{FI}}(k)$, and expected
  loss $\mathcal{L}(k)$: Section 4.3 and Appendix C.4.
- False inclusion bounds: Appendix C.4, Lemma C.8.
- Expected delay bounds: Appendix C.4, Lemma C.9.
- Unique optimality of $k = 2$: Section 4.3, Theorem 1, and Appendix C.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2610_11007

/-! ### Optimal Admission Threshold -/

private lemma one_sub_pow_le_mul (ε : unitInterval) (n : ℕ) :
    1 - (1 - (ε : ℝ)) ^ n ≤ (n : ℝ) * (ε : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 - (n : ℝ) * (ε : ℝ)) * (1 - (ε : ℝ)) ≤ (1 - (ε : ℝ)) ^ n * (1 - (ε : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ε.2.2)
    have h2 : (1 - (n : ℝ) * (ε : ℝ)) * (1 - (ε : ℝ)) =
        1 - ((n + 1 : ℕ) : ℝ) * (ε : ℝ) + (n : ℝ) * (ε : ℝ) ^ 2 := by push_cast; ring
    have hsq : 0 ≤ (n : ℝ) * (ε : ℝ) ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (ε : ℝ))
    rw [pow_succ]; linarith

private lemma admission_two_optimal_real_of_ennreal
    {π ε : unitInterval} (hπ : 0 < (π : ℝ)) {W T : ℕ} (hW : 2 ≤ W)
    {Λ_F c_D : ℝ} (hΛF : 0 ≤ Λ_F) (hcD : 0 < c_D)
    (henn : ∀ k : ℕ, 1 ≤ k → k ≠ 2 →
      admissionLossENNReal π ε W T Λ_F c_D 2 <
        admissionLossENNReal π ε W T Λ_F c_D k) :
    ∀ k : ℕ, 1 ≤ k → k ≤ W → k ≠ 2 →
      admissionLossReal π ε W T Λ_F c_D 2 <
        admissionLossReal π ε W T Λ_F c_D k := by
  intro k hk1 hkW hk2
  have hlt := henn k hk1 hk2
  have hfin₂ := expectedDelayENNReal_ne_top π hπ (by decide : 1 ≤ 2) hW
  have hfink := expectedDelayENNReal_ne_top π hπ hk1 hkW
  rw [admissionLossENNReal_eq_ofReal hΛF hcD.le hfin₂,
    admissionLossENNReal_eq_ofReal hΛF hcD.le hfink] at hlt
  have hLk_pos : 0 < admissionLossReal π ε W T Λ_F c_D k := by
    have hne : ENNReal.ofReal (admissionLossReal π ε W T Λ_F c_D k) ≠ 0 := by
      intro hzero; rw [hzero] at hlt; exact not_lt_zero hlt
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le] at hne; exact hne
  exact (ENNReal.ofReal_lt_ofReal_iff hLk_pos).mp hlt

/-- Sharp two-condition optimality of the two-sighting threshold `k = 2` in `ℝ≥0∞`:
under conditions `(A)` and `(B)`, `k = 2` strictly minimizes `admissionLossENNReal` over all
`k ≥ 1` (including `k > W` where the expected delay is `⊤`). -/
theorem admission_two_optimal_of_conditions
    (π ε : unitInterval) (hπ : 0 < (π : ℝ)) {W T : ℕ} (hW : 2 ≤ W)
    {Λ_F c_D : ℝ} (hΛF : 0 ≤ Λ_F) (hcD : 0 < c_D)
    (hA : Λ_F * (1 - (1 - (ε : ℝ)) ^ T -
        (T : ℝ) * (ε : ℝ) * (1 - (1 - (ε : ℝ)) ^ (W - 1))) >
      (c_D / (π : ℝ)) / (1 - (1 - (π : ℝ)) ^ (W - 1)))
    (hB : Λ_F * (T : ℝ) * (ε : ℝ) * (1 - (1 - (ε : ℝ)) ^ (W - 1)) <
      (c_D / (π : ℝ)) * (2 - 1 / (1 - (1 - (π : ℝ)) ^ (W - 1)))) :
    ∀ k : ℕ, 1 ≤ k → k ≠ 2 →
      admissionLossENNReal π ε W T Λ_F c_D 2 <
        admissionLossENNReal π ε W T Λ_F c_D k := by
  have hW1 : 1 ≤ W := by omega
  let ψ : ℝ := 1 - (1 - (π : ℝ)) ^ (W - 1)
  have hψ_pos : 0 < ψ := twoSightingWindowProb_pos π hπ hW
  let β : ℝ := 1 - (1 - (ε : ℝ)) ^ (W - 1)
  let Λ_D : ℝ := c_D / (π : ℝ)
  have hΛD_pos : 0 < Λ_D := div_pos hcD hπ
  let U₂ : ℝ := Λ_F * (T : ℝ) * (ε : ℝ) * β + Λ_D * (1 + 1 / ψ)
  have hFI₂ : falseInclusionProb ε 2 W T ≤ (T : ℝ) * (ε : ℝ) * β := by
    have hbin := falseInclusionProb_le_mul_binomial_tail ε (k := 2) (W := W) (by decide) hW1 T
    have htail_eq :
        (ProbabilityTheory.binomial (W - 1) ε).real {m | 2 - 1 ≤ m} = β := by
      have hset : {m : ℕ | 2 - 1 ≤ m} = ({0} : Set ℕ)ᶜ := by
        ext m; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]; omega
      rw [hset, probReal_compl_eq_one_sub (measurableSet_singleton 0),
        ProbabilityTheory.binomial_real_zero]
    rw [htail_eq] at hbin; linarith
  have hdelay₂ : expectedDelayReal π 2 W = (1 / (π : ℝ)) * (1 + 1 / ψ) :=
    expectedDelayReal_two π hπ hW
  have hfin₂ := expectedDelayENNReal_ne_top π hπ (by decide : 1 ≤ 2) hW
  have hL₂_le : admissionLossReal π ε W T Λ_F c_D 2 ≤ U₂ := by
    rw [admissionLossReal_def, hdelay₂]
    have h1 := mul_le_mul_of_nonneg_left hFI₂ hΛF
    have h2 : c_D * ((1 / (π : ℝ)) * (1 + 1 / ψ)) = Λ_D * (1 + 1 / ψ) := by
      dsimp only [Λ_D]; ring
    linarith
  have hL₂_eq :
      admissionLossENNReal π ε W T Λ_F c_D 2 =
        ENNReal.ofReal (admissionLossReal π ε W T Λ_F c_D 2) :=
    admissionLossENNReal_eq_ofReal hΛF hcD.le hfin₂
  intro k hk1 hk2
  rcases eq_or_ne k 1 with rfl | hk1'
  · have hfin₁ := expectedDelayENNReal_ne_top π hπ le_rfl hW1
    have hL₁_eq :
        admissionLossENNReal π ε W T Λ_F c_D 1 =
          ENNReal.ofReal (admissionLossReal π ε W T Λ_F c_D 1) :=
      admissionLossENNReal_eq_ofReal hΛF hcD.le hfin₁
    have hL₁_val :
        admissionLossReal π ε W T Λ_F c_D 1 =
          Λ_F * (1 - (1 - (ε : ℝ)) ^ T) + Λ_D := by
      rw [admissionLossReal_def, falseInclusionProb_one ε hW1 T, expectedDelayReal_one π hπ hW1]
      dsimp only [Λ_D]; ring
    have hU₂_lt_L₁ : U₂ < admissionLossReal π ε W T Λ_F c_D 1 := by
      rw [hL₁_val]; dsimp only [U₂, β, ψ, Λ_D] at hA ⊢
      have hdiv : c_D / (π : ℝ) * (1 + 1 / (1 - (1 - (π : ℝ)) ^ (W - 1))) =
          c_D / (π : ℝ) + (c_D / (π : ℝ)) / (1 - (1 - (π : ℝ)) ^ (W - 1)) := by ring
      linarith
    have hL₂_lt_L₁ := lt_of_le_of_lt hL₂_le hU₂_lt_L₁
    have hL₁_pos : 0 < admissionLossReal π ε W T Λ_F c_D 1 := by
      have h0 : 0 ≤ admissionLossReal π ε W T Λ_F c_D 2 := by
        rw [admissionLossReal_def]
        exact add_nonneg (mul_nonneg hΛF (falseInclusionProb_nonneg ε 2 W T))
          (mul_nonneg hcD.le (expectedDelayReal_nonneg π 2 W))
      exact lt_of_le_of_lt h0 hL₂_lt_L₁
    rw [hL₂_eq, hL₁_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hL₁_pos).mpr hL₂_lt_L₁
  · have hk3 : 3 ≤ k := by omega
    have hU₂_lt_3 : U₂ < 3 * Λ_D := by dsimp only [U₂, β, ψ, Λ_D] at hB ⊢; linarith
    have hL₂_lt_3 := lt_of_le_of_lt hL₂_le hU₂_lt_3
    have henn_lt : admissionLossENNReal π ε W T Λ_F c_D 2 < ENNReal.ofReal (3 * Λ_D) := by
      rw [hL₂_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hL₂_lt_3
    have hdelay_k := expectedDelayENNReal_ge_div π hπ k W
    have h3_div : (3 : ℝ≥0∞) / ENNReal.ofReal (π : ℝ) ≤ expectedDelayENNReal π k W :=
      (ENNReal.div_le_div_right (by exact_mod_cast hk3) _).trans hdelay_k
    have h3_eq :
        ENNReal.ofReal (3 * Λ_D) =
          ENNReal.ofReal c_D * ((3 : ℝ≥0∞) / ENNReal.ofReal (π : ℝ)) := by
      rw [show 3 * Λ_D = c_D * ((3 : ℝ) / (π : ℝ)) by dsimp only [Λ_D]; ring,
        ENNReal.ofReal_mul hcD.le, ENNReal.ofReal_div_of_pos hπ]
      simp
    have h3_le_Lk : ENNReal.ofReal (3 * Λ_D) ≤ admissionLossENNReal π ε W T Λ_F c_D k := by
      rw [h3_eq, admissionLossENNReal_def]
      exact le_add_of_le_right (mul_le_mul_of_nonneg_left h3_div (by positivity))
    exact lt_of_lt_of_le henn_lt h3_le_Lk

/-- Sharp two-condition optimality of the two-sighting threshold `k = 2` in `ℝ` over `1 ≤ k ≤ W`. -/
theorem admission_two_optimal_real_of_conditions
    (π ε : unitInterval) (hπ : 0 < (π : ℝ)) {W T : ℕ} (hW : 2 ≤ W)
    {Λ_F c_D : ℝ} (hΛF : 0 ≤ Λ_F) (hcD : 0 < c_D)
    (hA : Λ_F * (1 - (1 - (ε : ℝ)) ^ T -
        (T : ℝ) * (ε : ℝ) * (1 - (1 - (ε : ℝ)) ^ (W - 1))) >
      (c_D / (π : ℝ)) / (1 - (1 - (π : ℝ)) ^ (W - 1)))
    (hB : Λ_F * (T : ℝ) * (ε : ℝ) * (1 - (1 - (ε : ℝ)) ^ (W - 1)) <
      (c_D / (π : ℝ)) * (2 - 1 / (1 - (1 - (π : ℝ)) ^ (W - 1)))) :
    ∀ k : ℕ, 1 ≤ k → k ≤ W → k ≠ 2 →
      admissionLossReal π ε W T Λ_F c_D 2 <
        admissionLossReal π ε W T Λ_F c_D k :=
  admission_two_optimal_real_of_ennreal hπ hW hΛF hcD
    (admission_two_optimal_of_conditions π ε hπ hW hΛF hcD hA hB)

/-- **Optimal admission threshold**: when $\pi, \varepsilon \in (0, 1]$, $W \ge 2$, $\Lambda_F > 0$,
$c_D > 0$, $T \ge 1$, and the normalized delay-to-false-inclusion ratio
$\omega = (c_D / \pi) / (\Lambda_F \varepsilon T)$ lies in the band
$x < \omega (2 - 1/\psi_W)$ and $\omega / \psi_W < 1 - x_T / 2 - x$
(with $\psi_W = 1 - (1 - \pi)^{W - 1}$, $x = \varepsilon W$, and $x_T = \varepsilon T$),
the threshold $k = 2$ uniquely minimizes $\mathcal{L}(k)$ over all $k \ge 1$. -/
theorem admission_two_optimal
    (π ε : unitInterval) (hπ : 0 < (π : ℝ)) (hε : 0 < (ε : ℝ))
    {W T : ℕ} (hW : 2 ≤ W) (hT : 1 ≤ T)
    {Λ_F c_D : ℝ} (hΛF : 0 < Λ_F) (hcD : 0 < c_D)
    (hband1 : (ε : ℝ) * (W : ℝ) <
      ((c_D / (π : ℝ)) / (Λ_F * (ε : ℝ) * (T : ℝ))) *
        (2 - 1 / (1 - (1 - (π : ℝ)) ^ (W - 1))))
    (hband2 : ((c_D / (π : ℝ)) / (Λ_F * (ε : ℝ) * (T : ℝ))) /
        (1 - (1 - (π : ℝ)) ^ (W - 1)) <
      1 - ((ε : ℝ) * (T : ℝ)) / 2 - (ε : ℝ) * (W : ℝ)) :
    ∀ k : ℕ, 1 ≤ k → k ≠ 2 →
      admissionLossENNReal π ε W T Λ_F c_D 2 <
        admissionLossENNReal π ε W T Λ_F c_D k := by
  let ψ : ℝ := 1 - (1 - (π : ℝ)) ^ (W - 1)
  let β : ℝ := 1 - (1 - (ε : ℝ)) ^ (W - 1)
  let x : ℝ := (ε : ℝ) * (W : ℝ)
  let x_T : ℝ := (ε : ℝ) * (T : ℝ)
  let Λ_D : ℝ := c_D / (π : ℝ)
  let ω : ℝ := Λ_D / (Λ_F * (ε : ℝ) * (T : ℝ))
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdenom_pos : 0 < Λ_F * (ε : ℝ) * (T : ℝ) := by positivity
  have hβ_le_x : β ≤ x := by
    have h1 := one_sub_pow_le_mul ε (W - 1)
    have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.sub_le W 1)) ε.2.1
    exact (h1.trans h2).trans_eq (by ring)
  have hB : Λ_F * (T : ℝ) * (ε : ℝ) * β < Λ_D * (2 - 1 / ψ) := by
    have h1 := mul_le_mul_of_nonneg_left hβ_le_x (by positivity : 0 ≤ Λ_F * (T : ℝ) * (ε : ℝ))
    have h2 := mul_lt_mul_of_pos_left hband1 (by positivity : 0 < Λ_F * (T : ℝ) * (ε : ℝ))
    have h3 : Λ_F * (T : ℝ) * (ε : ℝ) * (ω * (2 - 1 / ψ)) = Λ_D * (2 - 1 / ψ) := by
      dsimp only [ω]; field_simp [hdenom_pos.ne']
    exact (h1.trans_lt h2).trans_eq h3
  have hexp_pow : (1 - (ε : ℝ)) ^ T ≤ Real.exp (-x_T) := by
    have h1 : 1 - (ε : ℝ) ≤ Real.exp (-(ε : ℝ)) := by linarith [Real.add_one_le_exp (-(ε : ℝ))]
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr ε.2.2) h1 T
    exact hpow.trans_eq (by rw [← Real.exp_nat_mul]; congr 1; dsimp only [x_T]; ring)
  have hexp_quad := ProbabilityTheory.exp_neg_le_one_sub_add_sq_div_two
    (mul_nonneg ε.2.1 hT_pos.le)
  have hlow : x_T * (1 - x_T / 2 - x) ≤ 1 - (1 - (ε : ℝ)) ^ T - (T : ℝ) * (ε : ℝ) * β := by
    have hprod : (T : ℝ) * (ε : ℝ) * β ≤ x_T * x := by
      rw [show (T : ℝ) * (ε : ℝ) = x_T by dsimp only [x_T]; ring]
      exact mul_le_mul_of_nonneg_left hβ_le_x (mul_nonneg ε.2.1 hT_pos.le)
    have halg : x_T * (1 - x_T / 2 - x) = 1 - (1 - x_T + x_T ^ 2 / 2) - x_T * x := by ring
    linarith
  have hA : Λ_F * (1 - (1 - (ε : ℝ)) ^ T - (T : ℝ) * (ε : ℝ) * β) > Λ_D / ψ := by
    have h1 := mul_lt_mul_of_pos_left hband2 (by positivity : 0 < Λ_F * x_T)
    have h2 : Λ_F * x_T * (1 - x_T / 2 - x) ≤
        Λ_F * (1 - (1 - (ε : ℝ)) ^ T - (T : ℝ) * (ε : ℝ) * β) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow hΛF.le
    have h3 : Λ_F * x_T * (ω / ψ) = Λ_D / ψ := by
      dsimp only [ω, x_T]; field_simp [hdenom_pos.ne']
    exact (h3.symm.trans_lt h1).trans_le h2
  exact admission_two_optimal_of_conditions π ε hπ hW hΛF.le hcD hA hB

/-- Real-valued optimal admission threshold over `1 ≤ k ≤ W` under the parameter band of
Theorem 1. -/
theorem admission_two_optimal_real
    (π ε : unitInterval) (hπ : 0 < (π : ℝ)) (hε : 0 < (ε : ℝ))
    {W T : ℕ} (hW : 2 ≤ W) (hT : 1 ≤ T)
    {Λ_F c_D : ℝ} (hΛF : 0 < Λ_F) (hcD : 0 < c_D)
    (hband1 : (ε : ℝ) * (W : ℝ) <
      ((c_D / (π : ℝ)) / (Λ_F * (ε : ℝ) * (T : ℝ))) *
        (2 - 1 / (1 - (1 - (π : ℝ)) ^ (W - 1))))
    (hband2 : ((c_D / (π : ℝ)) / (Λ_F * (ε : ℝ) * (T : ℝ))) /
        (1 - (1 - (π : ℝ)) ^ (W - 1)) <
      1 - ((ε : ℝ) * (T : ℝ)) / 2 - (ε : ℝ) * (W : ℝ)) :
    ∀ k : ℕ, 1 ≤ k → k ≤ W → k ≠ 2 →
      admissionLossReal π ε W T Λ_F c_D 2 <
        admissionLossReal π ε W T Λ_F c_D k :=
  admission_two_optimal_real_of_ennreal hπ hW hΛF.le hcD
    (admission_two_optimal π ε hπ hε hW hT hΛF hcD hband1 hband2)

/-- Concrete non-degenerate parameter witness showing the optimality band is nonempty and
`k = 2` uniquely minimizes both `admissionLossENNReal` (over all `k ≥ 1`) and
`admissionLossReal` (over `1 ≤ k ≤ W`). -/
theorem exists_admission_two_optimal_witness :
    ∃ (π ε : unitInterval) (W T : ℕ) (Λ_F c_D : ℝ),
      0 < (π : ℝ) ∧ (π : ℝ) < 1 ∧ 0 < (ε : ℝ) ∧ (ε : ℝ) < 1 ∧
      2 ≤ W ∧ 1 ≤ T ∧ 0 < Λ_F ∧ 0 < c_D ∧
      (∀ k : ℕ, 1 ≤ k → k ≠ 2 →
        admissionLossENNReal π ε W T Λ_F c_D 2 <
          admissionLossENNReal π ε W T Λ_F c_D k) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ W → k ≠ 2 →
        admissionLossReal π ε W T Λ_F c_D 2 <
          admissionLossReal π ε W T Λ_F c_D k) := by
  let π : unitInterval := ⟨1 / 2, by norm_num⟩
  let ε : unitInterval := ⟨1 / 20, by norm_num⟩
  have hπ : 0 < (π : ℝ) := by norm_num [π]
  have hπ1 : (π : ℝ) < 1 := by norm_num [π]
  have hε : 0 < (ε : ℝ) := by norm_num [ε]
  have hε1 : (ε : ℝ) < 1 := by norm_num [ε]
  have hband1 :
      (ε : ℝ) * (5 : ℕ) <
        ((1 / (π : ℝ)) / (12 * (ε : ℝ) * (10 : ℕ))) *
          (2 - 1 / (1 - (1 - (π : ℝ)) ^ (5 - 1))) := by norm_num [π, ε]
  have hband2 :
      ((1 / (π : ℝ)) / (12 * (ε : ℝ) * (10 : ℕ))) /
          (1 - (1 - (π : ℝ)) ^ (5 - 1)) <
        1 - ((ε : ℝ) * (10 : ℕ)) / 2 - (ε : ℝ) * (5 : ℕ) := by norm_num [π, ε]
  exact ⟨π, ε, 5, 10, 12, 1, hπ, hπ1, hε, hε1, by decide, by decide, by norm_num, by norm_num,
    admission_two_optimal π ε hπ hε (by decide) (by decide) (by norm_num) (by norm_num)
      hband1 hband2,
    admission_two_optimal_real π ε hπ hε (by decide) (by decide) (by norm_num) (by norm_num)
      hband1 hband2⟩

end Papers.arxiv_2610_11007
