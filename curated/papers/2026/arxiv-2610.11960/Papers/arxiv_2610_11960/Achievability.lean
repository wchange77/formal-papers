module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Wetterwald, Ofer Shayevitz, Michèle
   Wigger, "Estimation with Quantized Parameter Side-Information", arXiv:2610.11960 (v1),
   https://arxiv.org/abs/2610.11960, DOI: https://doi.org/10.1109/ISIT62367.2026.11653704.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2610_11960.Scheme
public import Papers.arxiv_2610_11960.Setup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Achievability Bounds on the Minimax Risk

This module proves the general and Bernoulli-`θ` achievability upper bounds on the minimax
quadratic risk `R_{n,k}^⋆` from Mathis Wetterwald, Ofer Shayevitz, and Michèle Wigger,
"Estimation with Quantized Parameter Side-Information" (`arXiv:2610.11960v1`),
on canonical `PMF` carriers (`PMF (Fin m)`, `PMF.pi`, `InformationTheory.pmfL1Dist`,
`InformationTheory.empiricalType`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.11960».achievability_minimaxRisk_le`: general achievability upper bound on
  `R_{n,k}^⋆` (Theorem 2, Eq. (9)) under local upper and lower `ℓ₁`-Lipschitz assumptions over any
  bounded parameter interval `J ⊆ ℝ` with `(a, b) ⊆ J ⊆ [a, b]`.
* `Papers.«arxiv-2610.11960».bernoulliSchemeLength`: modified subinterval length
  `L = √(2 ln k / n) (k / 2 - 1)⁻¹` for the refined Bernoulli-`θ` scheme (`k > 2`).
* `Papers.«arxiv-2610.11960».empiricalType_bernoulli_zero_sub_eq_one_sub`,
  `Papers.«arxiv-2610.11960».pmfL1Dist_empiricalType_bernoulliPMF`: binary empirical coordinate
  deviation identity and `ℓ₁` distance formula `2 |π_{x^n}(1) - θ|`.
* `Papers.«arxiv-2610.11960».abs_minDistIndex_sub_intervalIndex_le_bernoulli`,
  `Papers.«arxiv-2610.11960».abs_minDistEstimator_sub_le_bernoulli`: shell index and estimation
  error bounds for the Bernoulli-`θ` scheme.
* `Papers.«arxiv-2610.11960».tsum_bernoulli_shell_le`,
  `Papers.«arxiv-2610.11960».achievability_bernoulli_minimaxRisk_le`: geometric-Gaussian shell
  series bound `≤ 3 / k²` and refined `321 ln(k²) / (n (k / 2 - 1)²)` minimax risk upper bound
  (Theorem 2, Eq. (10)) for `bernoulliPMF` on `[0, 1]`.
* `Papers.«arxiv-2610.11960».achievability_bernoulliPMF_general`,
  `Papers.«arxiv-2610.11960».achievability_fig2PMF`: concrete instantiations of Theorem 2 Eq. (9)
  on `bernoulliPMF` (`m = 2`, `D = 2`, `F = 2`) and `fig2PMF` (`m = 3`, `D = 4`, `F = 1`).

## Source correspondence

* Section II, Theorem 2, Eqs. (9)–(10) (`final_version.tex:191-202`): general and Bernoulli-`θ`
  achievability upper bounds on `R_{n,k}^⋆`.
* Section III-B, Eqs. (22)–(24) (`final_version.tex:281-290`): general expected squared error bound
  and choice of subinterval length `L`.
* Section III-B, Eqs. (25)–(36) (`final_version.tex:297-366`): modified subinterval length, binary
  empirical deviation identity, shell error decomposition, summation by parts, and series bound for
  the Bernoulli-`θ` family.
-/

public section

namespace Papers.arxiv_2610_11960

open InformationTheory PaperLib.InformationTheory

/-! ### General Achievability Bound (Theorem 2, Eq. (9)) -/

private theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx), Real.log_sqrt (le_of_lt hx)]

private theorem exists_nat_log_div_le (k : ℕ) (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, Real.log ((n : ℝ) * (k : ℝ) ^ 2) / (n : ℝ) ≤ η := by
  refine ⟨max 1 ⌈(2 * (k : ℝ) / η) ^ 2⌉₊, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlog : Real.log ((n : ℝ) * (k : ℝ) ^ 2) ≤ 2 * (k : ℝ) * Real.sqrt (n : ℝ) := by
    calc
      Real.log ((n : ℝ) * (k : ℝ) ^ 2) ≤ 2 * Real.sqrt ((n : ℝ) * (k : ℝ) ^ 2) :=
        log_le_two_mul_sqrt (by positivity)
      _ = 2 * (k : ℝ) * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_mul (le_of_lt hn_pos), Real.sqrt_sq (le_of_lt hk_pos)]; ring
  have hceil : (⌈(2 * (k : ℝ) / η) ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right 1 ⌈(2 * (k : ℝ) / η) ^ 2⌉₊).trans hn
  have hsqrt_ge : 2 * (k : ℝ) / η ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (k : ℝ) / η)]
    exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans hceil)
  have hdiv :
      2 * (k : ℝ) * Real.sqrt (n : ℝ) / (n : ℝ) = 2 * (k : ℝ) / Real.sqrt (n : ℝ) := by
    rw [div_eq_div_iff (ne_of_gt hn_pos) (ne_of_gt (Real.sqrt_pos.mpr hn_pos))]
    calc
      2 * (k : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)
          = 2 * (k : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 2 * (k : ℝ) * (n : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hn_pos)]
  calc
    Real.log ((n : ℝ) * (k : ℝ) ^ 2) / (n : ℝ)
        ≤ 2 * (k : ℝ) * Real.sqrt (n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hlog (le_of_lt hn_pos)
    _ = 2 * (k : ℝ) / Real.sqrt (n : ℝ) := hdiv
    _ ≤ η := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      linarith [(div_le_iff₀ hη).mp hsqrt_ge]

/-- **General Achievability Bound** (Theorem 2, Eq. (9)): under `HasAssumption1` and
`HasAssumption2` on a bounded interval `J` with `(a, b) ⊆ J ⊆ [a, b]`, if
`k > (D + F) / (2 F)`, then for all sufficiently large sample sizes `n`,
`R_{n,k}^⋆ ≤ 8 m (b - a)² / (n k²) + m² ln(n k²) / (n ((k - 1/2) F - D / 2)²)`. -/
theorem achievability_minimaxRisk_le {m : ℕ} {J : Set ℝ} {a b D F aI bI : ℝ}
    {P : ℝ → PMF (Fin m)} (hA1 : HasAssumption1 m J a b P D aI bI)
    (hA2 : HasAssumption2 m J P F) {k : ℕ} (hk : (D + F) / (2 * F) < (k : ℝ)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      minimaxRisk J P n k ≤
        8 * (m : ℝ) * (b - a) ^ 2 / ((n : ℝ) * (k : ℝ) ^ 2) +
          (m : ℝ) ^ 2 * Real.log ((n : ℝ) * (k : ℝ) ^ 2) /
            ((n : ℝ) * (((k : ℝ) - 1 / 2) * F - D / 2) ^ 2) := by
  have hk_ge : 2 ≤ k := hA1.two_le_of_lt_k hA2 hk
  rcases hA1.exists_lipschitz with ⟨δ₁, hδ₁_pos, hD_lip⟩
  rcases hA2.exists_lower_lipschitz with ⟨ε₂, hε₂_pos, hF_lip⟩
  have hab_lt : a < b := hA1.hab_lt
  have hk_pos : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < 2) hk_ge
  have hk_ge1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk_ge
  have hk_ge_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hk_half_pos : 0 < (k : ℝ) - 1 / 2 := by linarith
  have hden_pos : 0 < ((k : ℝ) - 1 / 2) * (F / 2) - D / 4 := by
    linarith [(div_lt_iff₀ (by linarith [hA2.hF_pos] : 0 < 2 * F)).mp hk]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hA1.hm
  set C₀ : ℝ := (m : ℝ) / (((k : ℝ) - 1 / 2) * (F / 2) - D / 4)
  have hC₀_pos : 0 < C₀ := div_pos hm_pos hden_pos
  set L_max : ℝ := min (2 * δ₁) (ε₂ / (F * ((k : ℝ) - 1 / 2)))
  have hF_prod_pos : 0 < F * ((k : ℝ) - 1 / 2) := mul_pos hA2.hF_pos hk_half_pos
  have hL_max_pos : 0 < L_max := lt_min (by positivity) (div_pos hε₂_pos hF_prod_pos)
  rcases exists_nat_log_div_le k hk_ge1 (sq_pos_of_pos (div_pos hL_max_pos hC₀_pos)) with
    ⟨N₀, hN₀_ge1, hN₀⟩
  refine ⟨N₀, hN₀_ge1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.one_pos (hN₀_ge1.trans hn)
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set L : ℝ := schemeLength m n k D F
  have hL_pos : 0 < L := schemeLength_pos hA1.hm hn_pos hk_ge hA2.hF_pos hk
  have hL_le_max : L ≤ L_max := by
    dsimp [L]
    rw [schemeLength_def]
    have hsqrt_le : Real.sqrt (Real.log ((n : ℝ) * (k : ℝ) ^ 2) / (n : ℝ)) ≤ L_max / C₀ := by
      rw [← Real.sqrt_sq (le_of_lt (div_pos hL_max_pos hC₀_pos))]
      exact Real.sqrt_le_sqrt (hN₀ n hn)
    calc
      Real.sqrt (Real.log ((n : ℝ) * (k : ℝ) ^ 2) / (n : ℝ)) * C₀
          ≤ (L_max / C₀) * C₀ := mul_le_mul_of_nonneg_right hsqrt_le (le_of_lt hC₀_pos)
      _ = L_max := div_mul_cancel₀ L_max (ne_of_gt hC₀_pos)
  have hL_δ₁ : L / 2 ≤ δ₁ := by linarith [hL_le_max.trans (min_le_left _ _)]
  have hL_ε₂ : L * F * ((k : ℝ) - 1 / 2) ≤ ε₂ := by
    linarith [(le_div_iff₀ hF_prod_pos).mp (hL_le_max.trans (min_le_right _ _))]
  refine minimaxRisk_le_of_scheme hA1.nonempty hA1.hJ_cc P
    (cyclicHelper a b L k hk_pos) (minDistEstimator a b L P k) (fun θ hθ ↦ ?_)
  have hθ_cc : θ ∈ Set.Icc a b := hA1.hJ_cc hθ
  set δ : ℝ := L * (((k : ℝ) - 1 / 2) / 2) * F - L * D / 4
  have hδ_eq : δ = L * (((k : ℝ) - 1 / 2) * (F / 2) - D / 4) := by ring
  have hδ_pos : 0 ≤ δ := by rw [hδ_eq]; exact mul_nonneg (le_of_lt hL_pos) (le_of_lt hden_pos)
  have hpoint : ∀ x : Fin n → Fin m,
      (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal *
          (θ - minDistEstimator a b L P k (cyclicHelper a b L k hk_pos θ) x) ^ 2 ≤
        (if δ ≤ pmfL1Dist (empiricalType x) (P θ) then
          (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal * (b - a) ^ 2 else 0) +
          (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal * (L ^ 2 / 4) := by
    intro x
    have hprob_nonneg : 0 ≤ (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal := ENNReal.toReal_nonneg
    split_ifs with hbad
    · have habs := abs_sub_minDistEstimator_le_sub hab_lt hL_pos P hk_pos hθ_cc x
      have hsq : (θ - minDistEstimator a b L P k (cyclicHelper a b L k hk_pos θ) x) ^ 2 ≤
          (b - a) ^ 2 := by
        refine sq_le_sq.mpr ?_
        rwa [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hab_lt))]
      have hmul := mul_le_mul_of_nonneg_left hsq hprob_nonneg
      have hL2_nonneg : 0 ≤ (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal * (L ^ 2 / 4) := by positivity
      linarith
    · rw [zero_add]; push Not at hbad
      have habs := abs_minDistEstimator_sub_le hA1.hJ_oo hA1.hJ_cc hab_lt hL_pos hk_pos hθ
        (hD_lip θ hθ) (hF_lip θ hθ) (le_of_lt hA1.hD_pos) (le_of_lt hA2.hF_pos)
        hL_δ₁ hL_ε₂ hbad
      have hsq : (θ - minDistEstimator a b L P k (cyclicHelper a b L k hk_pos θ) x) ^ 2 ≤
          L ^ 2 / 4 := by
        have h1 : (θ - minDistEstimator a b L P k (cyclicHelper a b L k hk_pos θ) x) ^ 2 ≤
            (L / 2) ^ 2 := by
          refine sq_le_sq.mpr ?_; rw [abs_sub_comm, abs_of_pos (half_pos hL_pos)]; exact habs
        linarith
      exact mul_le_mul_of_nonneg_left hsq hprob_nonneg
  rw [quadraticRisk_def]
  calc
    ∑ x : Fin n → Fin m,
        (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal *
          (θ - minDistEstimator a b L P k (cyclicHelper a b L k hk_pos θ) x) ^ 2
        ≤ ∑ x : Fin n → Fin m,
            ((if δ ≤ pmfL1Dist (empiricalType x) (P θ) then
              (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal * (b - a) ^ 2 else 0) +
              (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal * (L ^ 2 / 4)) :=
      Finset.sum_le_sum (fun x _ ↦ hpoint x)
    _ = (∑ x ∈ Finset.univ.filter
            (fun x : Fin n → Fin m ↦ δ ≤ pmfL1Dist (empiricalType x) (P θ)),
          (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal) * (b - a) ^ 2 +
        (∑ x : Fin n → Fin m, (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal) * (L ^ 2 / 4) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter, ← Finset.sum_mul]
    _ ≤ (8 * (m : ℝ) * Real.exp (-(n : ℝ) * δ ^ 2 / (m : ℝ) ^ 2)) * (b - a) ^ 2 + L ^ 2 / 4 := by
      rw [sum_toReal_pmfPi_eq_one, one_mul]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sq_nonneg (b - a))) le_rfl
      refine (sum_pmfPi_pmfL1Dist_ge_le (P θ) hδ_pos).trans ?_
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hexp_pos : 0 < Real.exp (-(n : ℝ) * δ ^ 2 / (m : ℝ) ^ 2) := Real.exp_pos _
      nlinarith
    _ = 8 * (m : ℝ) * (b - a) ^ 2 / ((n : ℝ) * (k : ℝ) ^ 2) +
          (m : ℝ) ^ 2 * Real.log ((n : ℝ) * (k : ℝ) ^ 2) /
            ((n : ℝ) * (((k : ℝ) - 1 / 2) * F - D / 2) ^ 2) := by
      rw [schemeLength_sq_div_four hn_pos hk_ge1 D F]
      have hδ_div_m : δ / (m : ℝ) =
          Real.sqrt (Real.log ((n : ℝ) * (k : ℝ) ^ 2) / (n : ℝ)) := by
        rw [hδ_eq]
        dsimp [L]
        rw [schemeLength_def]
        rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden_pos),
          mul_div_cancel_right₀ _ (ne_of_gt hm_pos)]
      have hnk_ge1 : 1 ≤ (n : ℝ) * (k : ℝ) ^ 2 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        nlinarith
      have hnk_pos : 0 < (n : ℝ) * (k : ℝ) ^ 2 := by positivity
      have hexp_val :
          Real.exp (-(n : ℝ) * δ ^ 2 / (m : ℝ) ^ 2) = ((n : ℝ) * (k : ℝ) ^ 2)⁻¹ := by
        rw [(by ring : -(n : ℝ) * δ ^ 2 / (m : ℝ) ^ 2 = -(n : ℝ) * (δ / (m : ℝ)) ^ 2),
          hδ_div_m, Real.sq_sqrt (div_nonneg (Real.log_nonneg hnk_ge1) (le_of_lt hn_real_pos)),
          neg_mul, mul_div_cancel₀ _ (ne_of_gt hn_real_pos), Real.exp_neg, Real.exp_log hnk_pos]
      rw [hexp_val]; ring

/-! ### Section III-B: Refined Analysis for the Bernoulli-`θ` Family -/

/-- The modified subinterval length `L = √(2 ln k / n) (k / 2 - 1)⁻¹` used in the refined
Bernoulli-`θ` quantization scheme for `k > 2`. -/
noncomputable def bernoulliSchemeLength (n k : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log (k : ℝ) / (n : ℝ)) * ((k : ℝ) / 2 - 1)⁻¹

theorem bernoulliSchemeLength_def (n k : ℕ) :
    bernoulliSchemeLength n k =
      Real.sqrt (2 * Real.log (k : ℝ) / (n : ℝ)) * ((k : ℝ) / 2 - 1)⁻¹ := by
  rfl

/-- For `n ≥ 1` and `k > 2`, `bernoulliSchemeLength n k` is strictly positive. -/
theorem bernoulliSchemeLength_pos {n k : ℕ} (hn : 0 < n) (hk : 2 < k) :
    0 < bernoulliSchemeLength n k := by
  rw [bernoulliSchemeLength_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_gt : (2 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hden_pos : 0 < (k : ℝ) / 2 - 1 := by linarith
  positivity

/-- Algebraic identity for `(bernoulliSchemeLength n k)²`:
`L² = ln(k²) / (n (k / 2 - 1)²)`. -/
theorem bernoulliSchemeLength_sq {n k : ℕ} (hn : 0 < n) (hk : 2 < k) :
    (bernoulliSchemeLength n k) ^ 2 =
      Real.log ((k : ℝ) ^ 2) / ((n : ℝ) * ((k : ℝ) / 2 - 1) ^ 2) := by
  rw [bernoulliSchemeLength_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_gt : (2 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hdiv_nonneg : 0 ≤ 2 * Real.log (k : ℝ) / (n : ℝ) := by positivity
  rw [mul_pow, Real.sq_sqrt hdiv_nonneg, inv_pow, ← div_eq_mul_inv, div_div,
    Real.log_pow, Nat.cast_ofNat]

/-- For binary observations `x : Fin n → Fin 2` (`n ≠ 0`) and `θ ∈ [0, 1]`, the empirical
coordinate deviations from `bernoulliPMF θ` satisfy `|π_{x^n}(0) - (1 - θ)| = |π_{x^n}(1) - θ|`. -/
theorem empiricalType_bernoulli_zero_sub_eq_one_sub {n : ℕ} [NeZero n] (x : Fin n → Fin 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    |(empiricalType x 0).toReal - (1 - θ)| = |(empiricalType x 1).toReal - θ| := by
  have h := abs_sub_toReal_fin_two_zero_eq_one (empiricalType x) (bernoulliPMF θ)
  rwa [toReal_bernoulliPMF_zero hθ, toReal_bernoulliPMF_one hθ] at h

/-- For binary observations `x : Fin n → Fin 2` (`n ≠ 0`) and `θ ∈ [0, 1]`, the `ℓ₁` distance
between the empirical type `π_{x^n}` and `bernoulliPMF θ` equals `2 |π_{x^n}(1) - θ|`. -/
theorem pmfL1Dist_empiricalType_bernoulliPMF {n : ℕ} [NeZero n] (x : Fin n → Fin 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    pmfL1Dist (empiricalType x) (bernoulliPMF θ) = 2 * |(empiricalType x 1).toReal - θ| := by
  rw [pmfL1Dist_fin_two_eq_two_mul_abs, toReal_bernoulliPMF_one hθ]

private theorem nat_step_of_mod_eq_of_abs_gt {j₁ j₂ k i : ℕ} (hmod : j₁ % k = j₂ % k)
    (hgt : (i : ℝ) * (k : ℝ) < |(j₁ : ℝ) - (j₂ : ℝ)|) :
    j₂ + (i + 1) * k ≤ j₁ ∨ j₁ + (i + 1) * k ≤ j₂ := by
  rcases le_total j₂ j₁ with hle | hle
  · left
    rw [← Nat.cast_sub hle, abs_of_nonneg (Nat.cast_nonneg _)] at hgt
    have hlt_nat : i * k < j₁ - j₂ := by exact_mod_cast hgt
    rcases (Nat.modEq_iff_dvd' hle).mp hmod.symm with ⟨q, hq⟩
    rw [hq, mul_comm k q] at hlt_nat
    have hk_pos : 0 < k := by by_contra hk0; simp [Nat.eq_zero_of_not_pos hk0] at hlt_nat
    have hi1_le_q : (i + 1) * k ≤ j₁ - j₂ := by
      rw [hq, mul_comm k q]
      exact Nat.mul_le_mul_right k (Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hk_pos).mp hlt_nat))
    omega
  · right
    rw [abs_sub_comm, ← Nat.cast_sub hle, abs_of_nonneg (Nat.cast_nonneg _)] at hgt
    have hlt_nat : i * k < j₂ - j₁ := by exact_mod_cast hgt
    rcases (Nat.modEq_iff_dvd' hle).mp hmod with ⟨q, hq⟩
    rw [hq, mul_comm k q] at hlt_nat
    have hk_pos : 0 < k := by by_contra hk0; simp [Nat.eq_zero_of_not_pos hk0] at hlt_nat
    have hi1_le_q : (i + 1) * k ≤ j₂ - j₁ := by
      rw [hq, mul_comm k q]
      exact Nat.mul_le_mul_right k (Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hk_pos).mp hlt_nat))
    omega

/-- **Bernoulli Shell Index Bound**: for `θ ∈ [0, 1]`, `L > 0`, `k > 2`, and `i : ℕ`, if
`|π_{x^n}(1) - θ| ≤ L (k - 2) / 2 + i L k`, then the minimum-distance index
`j* = minDistIndex 0 1 L bernoulliPMF k (cyclicHelper 0 1 L k hk_pos θ) x` is at most `i` cycles
away from the true subinterval `j₀ = intervalIndex 0 1 L θ`: `|j* - j₀| ≤ i k`. -/
theorem abs_minDistIndex_sub_intervalIndex_le_bernoulli {n k : ℕ} [NeZero n] (hk : 2 < k)
    {L : ℝ} (hL : 0 < L) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {x : Fin n → Fin 2} {i : ℕ}
    (hemp : |(empiricalType x 1).toReal - θ| ≤ L * ((k : ℝ) - 2) / 2 + (i : ℝ) * L * (k : ℝ)) :
    |((minDistIndex 0 1 L bernoulliPMF k
        (cyclicHelper 0 1 L k (Nat.lt_trans (by decide : 0 < 2) hk) θ) x : ℕ) : ℝ) -
      (intervalIndex 0 1 L θ : ℝ)| ≤ (i : ℝ) * (k : ℝ) := by
  have hk_pos : 0 < k := Nat.lt_trans (by decide : 0 < 2) hk
  have hk_real : (2 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set M := cyclicHelper 0 1 L k hk_pos θ
  set j₀ := intervalIndex 0 1 L θ
  set j_star := minDistIndex 0 1 L bernoulliPMF k M x
  have hj₀_cand : j₀ ∈ candidateIndices (numIntervals 0 1 L) k M :=
    intervalIndex_mem_candidateIndices zero_lt_one hL hk_pos θ
  have hj_star_cand : j_star ∈ candidateIndices (numIntervals 0 1 L) k M :=
    minDistIndex_mem_candidateIndices bernoulliPMF ⟨j₀, hj₀_cand⟩ x
  rw [mem_candidateIndices_iff] at hj₀_cand hj_star_cand
  have hj_star_mem : intervalMidpoint 0 1 L j_star ∈ Set.Icc (0 : ℝ) 1 :=
    intervalMidpoint_mem_Icc zero_lt_one hL hj_star_cand.1
  have hmod : j_star % k = j₀ % k := hj_star_cand.2.trans hj₀_cand.2.symm
  have hj₀_mid := abs_intervalMidpoint_sub_le zero_lt_one hL hθ
  by_contra hgt; push Not at hgt
  rcases nat_step_of_mod_eq_of_abs_gt hmod hgt with hcase1 | hcase2
  · have hk_le : k ≤ j_star := by
      have h1 : k ≤ (i + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos i); omega
    set j' : ℕ := j_star - k
    have hj'_add : j' + k = j_star := Nat.sub_add_cancel hk_le
    have hj'_lt : j' < numIntervals 0 1 L := by omega
    have hj'_cand : j' ∈ candidateIndices (numIntervals 0 1 L) k M := by
      rw [mem_candidateIndices_iff]
      refine ⟨hj'_lt, ?_⟩
      rw [← Nat.add_mod_right j' k, hj'_add]; exact hj_star_cand.2
    have hj'_mem : intervalMidpoint 0 1 L j' ∈ Set.Icc (0 : ℝ) 1 :=
      intervalMidpoint_mem_Icc zero_lt_one hL hj'_lt
    have hmin_le := pmfL1Dist_minDistIndex_le bernoulliPMF hj'_cand x
    change pmfL1Dist (empiricalType x) (bernoulliPMF (intervalMidpoint 0 1 L j_star)) ≤
      pmfL1Dist (empiricalType x) (bernoulliPMF (intervalMidpoint 0 1 L j')) at hmin_le
    rw [pmfL1Dist_empiricalType_bernoulliPMF x hj_star_mem,
      pmfL1Dist_empiricalType_bernoulliPMF x hj'_mem] at hmin_le
    have hj_star_real : (j_star : ℝ) = (j' : ℝ) + (k : ℝ) := by exact_mod_cast hj'_add.symm
    have hj'_ge : (j₀ : ℝ) + (i : ℝ) * (k : ℝ) ≤ (j' : ℝ) := by
      have hnat : j₀ + i * k ≤ j' := by
        have h1 : (i + 1) * k = i * k + k := Nat.succ_mul i k; omega
      exact_mod_cast hnat
    have hmid_step : intervalMidpoint 0 1 L j_star = intervalMidpoint 0 1 L j' + (k : ℝ) * L := by
      rw [intervalMidpoint_def, intervalMidpoint_def, hj_star_real]; ring
    have hmid_ge :
        intervalMidpoint 0 1 L j₀ + (i : ℝ) * (k : ℝ) * L ≤ intervalMidpoint 0 1 L j' := by
      rw [intervalMidpoint_def, intervalMidpoint_def]; nlinarith
    have hθ_le : θ ≤ intervalMidpoint 0 1 L j₀ + L / 2 := by linarith [(abs_le.mp hj₀_mid).1]
    have hemp_le :
        (empiricalType x 1).toReal ≤ θ + L * ((k : ℝ) - 2) / 2 + (i : ℝ) * L * (k : ℝ) := by
      linarith [(abs_le.mp hemp).2]
    have habs_star : |(empiricalType x 1).toReal - intervalMidpoint 0 1 L j_star| =
        intervalMidpoint 0 1 L j_star - (empiricalType x 1).toReal := by
      rw [abs_of_neg (by nlinarith)]; ring
    have habs_j' : |(empiricalType x 1).toReal - intervalMidpoint 0 1 L j'| <
        intervalMidpoint 0 1 L j_star - (empiricalType x 1).toReal :=
      abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    linarith
  · set j' : ℕ := j_star + k
    have hj'_le_j₀ : j' + i * k ≤ j₀ := by
      have : (i + 1) * k = k + i * k := by ring
      omega
    have hj'_lt : j' < numIntervals 0 1 L := by omega
    have hj'_cand : j' ∈ candidateIndices (numIntervals 0 1 L) k M := by
      rw [mem_candidateIndices_iff]
      refine ⟨hj'_lt, ?_⟩
      dsimp [j']; rw [Nat.add_mod_right]; exact hj_star_cand.2
    have hj'_mem : intervalMidpoint 0 1 L j' ∈ Set.Icc (0 : ℝ) 1 :=
      intervalMidpoint_mem_Icc zero_lt_one hL hj'_lt
    have hmin_le := pmfL1Dist_minDistIndex_le bernoulliPMF hj'_cand x
    change pmfL1Dist (empiricalType x) (bernoulliPMF (intervalMidpoint 0 1 L j_star)) ≤
      pmfL1Dist (empiricalType x) (bernoulliPMF (intervalMidpoint 0 1 L j')) at hmin_le
    rw [pmfL1Dist_empiricalType_bernoulliPMF x hj_star_mem,
      pmfL1Dist_empiricalType_bernoulliPMF x hj'_mem] at hmin_le
    have hj'_real : (j' : ℝ) = (j_star : ℝ) + (k : ℝ) := by dsimp [j']; push_cast; rfl
    have hj'_le_real : (j' : ℝ) + (i : ℝ) * (k : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj'_le_j₀
    have hmid_step : intervalMidpoint 0 1 L j' = intervalMidpoint 0 1 L j_star + (k : ℝ) * L := by
      rw [intervalMidpoint_def, intervalMidpoint_def, hj'_real]; ring
    have hmid_le :
        intervalMidpoint 0 1 L j' + (i : ℝ) * (k : ℝ) * L ≤ intervalMidpoint 0 1 L j₀ := by
      rw [intervalMidpoint_def, intervalMidpoint_def]; nlinarith
    have hθ_ge : intervalMidpoint 0 1 L j₀ - L / 2 ≤ θ := by linarith [(abs_le.mp hj₀_mid).2]
    have hemp_ge :
        θ - (L * ((k : ℝ) - 2) / 2 + (i : ℝ) * L * (k : ℝ)) ≤ (empiricalType x 1).toReal := by
      linarith [(abs_le.mp hemp).1]
    have habs_star : |(empiricalType x 1).toReal - intervalMidpoint 0 1 L j_star| =
        (empiricalType x 1).toReal - intervalMidpoint 0 1 L j_star := abs_of_pos (by nlinarith)
    have habs_j' : |(empiricalType x 1).toReal - intervalMidpoint 0 1 L j'| <
        (empiricalType x 1).toReal - intervalMidpoint 0 1 L j_star :=
      abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    linarith

/-- **Bernoulli Shell Estimation Error Bound**: if `|π_{x^n}(1) - θ| ≤ L (k - 2) / 2 + i L k`,
then `|θ̂ - θ| ≤ L / 2 + i L k`. -/
theorem abs_minDistEstimator_sub_le_bernoulli {n k : ℕ} [NeZero n] (hk : 2 < k)
    {L : ℝ} (hL : 0 < L) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {x : Fin n → Fin 2} {i : ℕ}
    (hemp : |(empiricalType x 1).toReal - θ| ≤ L * ((k : ℝ) - 2) / 2 + (i : ℝ) * L * (k : ℝ)) :
    |minDistEstimator 0 1 L bernoulliPMF k
        (cyclicHelper 0 1 L k (Nat.lt_trans (by decide : 0 < 2) hk) θ) x - θ| ≤
      L / 2 + (i : ℝ) * L * (k : ℝ) := by
  have hk_pos : 0 < k := Nat.lt_trans (by decide : 0 < 2) hk
  set j₀ := intervalIndex 0 1 L θ
  set j_star := minDistIndex 0 1 L bernoulliPMF k (cyclicHelper 0 1 L k hk_pos θ) x
  have hidx := abs_minDistIndex_sub_intervalIndex_le_bernoulli hk hL hθ hemp
  have hmid_diff := abs_intervalMidpoint_sub_intervalMidpoint (a := 0) (b := 1) hL j_star j₀
  have hj₀_mid := abs_intervalMidpoint_sub_le zero_lt_one hL hθ
  have htri := abs_sub_le (intervalMidpoint 0 1 L j_star) (intervalMidpoint 0 1 L j₀) θ
  have hmul := mul_le_mul_of_nonneg_right hidx (le_of_lt hL)
  rw [minDistEstimator_def]
  linarith

private theorem nat_add_two_le_two_mul_pow : ∀ l : ℕ, ((l : ℝ) + 2) ≤ 2 * (2 : ℝ) ^ l
  | 0 => by norm_num
  | l + 1 => by
    have ih := nat_add_two_le_two_mul_pow l
    have hpow : (2 : ℝ) ^ (l + 1) = 2 * (2 : ℝ) ^ l := pow_succ' (2 : ℝ) l
    have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast; linarith

private theorem bernoulli_shell_term_le {n k : ℕ} (hn : 0 < n) (hk : 2 < k) (l : ℕ) :
    ((l : ℝ) + 2) *
        Real.exp (-(n : ℝ) * (bernoulliSchemeLength n k) ^ 2 *
          ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2) ≤
      (2 / (k : ℝ) ^ 2) * (1 / 8 : ℝ) ^ l := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hden_pos : 0 < (k : ℝ) / 2 - 1 := by linarith
  have hratio_ge1 : 1 ≤ (k : ℝ) ^ 2 / ((k : ℝ) / 2 - 1) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hden_pos), one_mul]
    exact sq_le_sq.mpr (by rw [abs_of_pos hden_pos, abs_of_pos hk_pos]; linarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_le : Real.log 4 ≤ Real.log ((k : ℝ) ^ 2) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hl_nonneg : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hlog16 : Real.log 16 = 2 * Real.log 4 := by
    rw [(by norm_num : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ)), Real.log_pow, Nat.cast_ofNat]
  have hexp_ge : Real.log ((k : ℝ) ^ 2) + (l : ℝ) * Real.log 16 ≤
      (n : ℝ) * (bernoulliSchemeLength n k) ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 := by
    rw [bernoulliSchemeLength_sq hn hk]
    have hsimp : (n : ℝ) * (Real.log ((k : ℝ) ^ 2) / ((n : ℝ) * ((k : ℝ) / 2 - 1) ^ 2)) *
        ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 =
        Real.log ((k : ℝ) ^ 2) * ((l : ℝ) + 1) ^ 2 * ((k : ℝ) ^ 2 / ((k : ℝ) / 2 - 1) ^ 2) := by
      have : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have : ((k : ℝ) / 2 - 1) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hden_pos)
      field_simp
    rw [hsimp]
    have hlog_k2_nonneg : 0 ≤ Real.log ((k : ℝ) ^ 2) :=
      le_of_lt (lt_of_lt_of_le hlog4_pos hlog4_le)
    have h1 := mul_le_mul_of_nonneg_left hratio_ge1
      (by positivity : 0 ≤ Real.log ((k : ℝ) ^ 2) * ((l : ℝ) + 1) ^ 2)
    have h2 : Real.log ((k : ℝ) ^ 2) + (l : ℝ) * Real.log 16 ≤
        Real.log ((k : ℝ) ^ 2) * ((l : ℝ) + 1) ^ 2 := by
      rw [hlog16]; nlinarith [sq_nonneg (l : ℝ)]
    linarith
  have hexp_le : Real.exp (-(n : ℝ) * (bernoulliSchemeLength n k) ^ 2 *
      ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2) ≤ (1 / (k : ℝ) ^ 2) * (1 / 16 : ℝ) ^ l := by
    calc
      Real.exp (-(n : ℝ) * (bernoulliSchemeLength n k) ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)
          ≤ Real.exp (-(Real.log ((k : ℝ) ^ 2) + (l : ℝ) * Real.log 16)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log ((k : ℝ) ^ 2)))⁻¹ * (Real.exp ((l : ℝ) * Real.log 16))⁻¹ := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
      _ = (1 / (k : ℝ) ^ 2) * (1 / 16 : ℝ) ^ l := by
        rw [Real.exp_log hk2_pos, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 16),
          one_div, one_div, inv_pow]
  calc
    ((l : ℝ) + 2) * Real.exp (-(n : ℝ) * (bernoulliSchemeLength n k) ^ 2 *
        ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)
        ≤ (2 * (2 : ℝ) ^ l) * ((1 / (k : ℝ) ^ 2) * (1 / 16 : ℝ) ^ l) :=
      mul_le_mul (nat_add_two_le_two_mul_pow l) hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
    _ = (2 / (k : ℝ) ^ 2) * ((2 : ℝ) ^ l * (1 / 16 : ℝ) ^ l) := by ring
    _ = (2 / (k : ℝ) ^ 2) * (1 / 8 : ℝ) ^ l := by rw [← mul_pow]; norm_num

private theorem summable_bernoulli_shell {n k : ℕ} (hn : 0 < n) (hk : 2 < k) :
    Summable (fun l : ℕ ↦ ((l : ℝ) + 2) *
      Real.exp (-(n : ℝ) * (bernoulliSchemeLength n k) ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (bernoulli_shell_term_le hn hk)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / (k : ℝ) ^ 2))

/-- **Bernoulli Shell Series Bound**: for `n ≥ 1`, `k > 2`, and `L = bernoulliSchemeLength n k`,
`∑'_{i=0}^∞ (i + 2) exp(-n L² (i + 1)² k²) ≤ 3 / k²`. -/
theorem tsum_bernoulli_shell_le {n k : ℕ} (hn : 0 < n) (hk : 2 < k) :
    (∑' i : ℕ, ((i : ℝ) + 2) *
      Real.exp (-(n : ℝ) * (bernoulliSchemeLength n k) ^ 2 * ((i : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)) ≤
      3 / (k : ℝ) ^ 2 := by
  have hhasSum : HasSum (fun l : ℕ ↦ (2 / (k : ℝ) ^ 2) * (1 / 8 : ℝ) ^ l)
      ((2 / (k : ℝ) ^ 2) * (1 - (1 / 8 : ℝ))⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / (k : ℝ) ^ 2)
  have hle : (∑' i : ℕ, ((i : ℝ) + 2) *
      Real.exp (-(n : ℝ) * (bernoulliSchemeLength n k) ^ 2 * ((i : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)) ≤
      (2 / (k : ℝ) ^ 2) * (1 - (1 / 8 : ℝ))⁻¹ := by
    rw [← hhasSum.tsum_eq]
    exact (summable_bernoulli_shell hn hk).tsum_le_tsum
      (bernoulli_shell_term_le hn hk) hhasSum.summable
  refine hle.trans ?_
  rw [(by ring : (2 / (k : ℝ) ^ 2) * (1 - (1 / 8 : ℝ))⁻¹ = (16 / 7) / (k : ℝ) ^ 2)]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- **Bernoulli-`θ` Achievability Bound** (Theorem 2, Eq. (10)): for the canonical Bernoulli-`θ`
family `bernoulliPMF` on `[0, 1]`, for every `n ≥ 1` and `k > 2`,
`R_{n,k}^⋆ ≤ 321 ln(k²) / (n (k / 2 - 1)²)`. -/
theorem achievability_bernoulli_minimaxRisk_le {n k : ℕ} (hn : 0 < n) (hk : 2 < k) :
    minimaxRisk (Set.Icc (0 : ℝ) 1) bernoulliPMF n k ≤
      321 * Real.log ((k : ℝ) ^ 2) / ((n : ℝ) * ((k : ℝ) / 2 - 1) ^ 2) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hk_pos : 0 < k := Nat.lt_trans (by decide : 0 < 2) hk
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set L : ℝ := bernoulliSchemeLength n k
  have hL_pos : 0 < L := bernoulliSchemeLength_pos hn hk
  refine minimaxRisk_le_of_scheme (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    Set.Subset.rfl bernoulliPMF (cyclicHelper 0 1 L k hk_pos)
    (minDistEstimator 0 1 L bernoulliPMF k) (fun θ hθ ↦ ?_)
  set N : ℕ := numIntervals 0 1 L
  set r : ℕ → ℝ := fun i ↦ L * ((k : ℝ) - 2) / 2 + (i : ℝ) * L * (k : ℝ)
  set w : ℕ → ℝ := fun i ↦ (L / 2 + (i : ℝ) * L * (k : ℝ)) ^ 2
  have hk2_nonneg : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith [hk_ge3]
  have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith [hk_ge3]
  have hw_mono : ∀ i : ℕ, 0 ≤ w (i + 1) - w i := by
    intro i; dsimp [w]; push_cast
    rw [(by ring : (L / 2 + ((i : ℝ) + 1) * L * (k : ℝ)) ^ 2 -
      (L / 2 + (i : ℝ) * L * (k : ℝ)) ^ 2 =
      L ^ 2 * (k : ℝ) * (1 + (2 * (i : ℝ) + 1) * (k : ℝ)))]; positivity
  have hr_nonneg : ∀ i : ℕ, 0 ≤ r i := by intro i; dsimp [r]; positivity
  have hpoint : ∀ x : Fin n → Fin 2,
      (θ - minDistEstimator 0 1 L bernoulliPMF k (cyclicHelper 0 1 L k hk_pos θ) x) ^ 2 ≤
        w 0 + ∑ i ∈ Finset.range (N - 1),
          (if r i < |(empiricalType x 1).toReal - θ| then w (i + 1) - w i else 0) := by
    intro x
    set M := cyclicHelper 0 1 L k hk_pos θ
    set j₀ := intervalIndex 0 1 L θ
    set j_star := minDistIndex 0 1 L bernoulliPMF k M x
    have hj₀_cand : j₀ ∈ candidateIndices N k M :=
      intervalIndex_mem_candidateIndices zero_lt_one hL_pos hk_pos θ
    have hj_star_cand : j_star ∈ candidateIndices N k M :=
      minDistIndex_mem_candidateIndices bernoulliPMF ⟨j₀, hj₀_cand⟩ x
    rw [mem_candidateIndices_iff] at hj₀_cand hj_star_cand
    have hmod : j_star % k = j₀ % k := hj_star_cand.2.trans hj₀_cand.2.symm
    set d_idx : ℕ := max j_star j₀ - min j_star j₀
    have hd_dvd : k ∣ d_idx := by
      dsimp [d_idx]; rcases le_total j₀ j_star with hle | hle
      · rw [max_eq_left hle, min_eq_right hle]; exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
      · rw [max_eq_right hle, min_eq_left hle]; exact (Nat.modEq_iff_dvd' hle).mp hmod
    set i_star : ℕ := d_idx / k
    have hi_star_mul : i_star * k = d_idx := Nat.div_mul_cancel hd_dvd
    have hi_star_le : i_star ≤ N - 1 := by
      have hd_le : d_idx ≤ N - 1 := by
        dsimp [d_idx]; have := hj₀_cand.1; have := hj_star_cand.1; omega
      exact (Nat.div_le_self d_idx k).trans hd_le
    have habs_idx : |(j_star : ℝ) - (j₀ : ℝ)| = (i_star : ℝ) * (k : ℝ) := by
      have hd_real : (d_idx : ℝ) = |(j_star : ℝ) - (j₀ : ℝ)| := by
        dsimp [d_idx]; rcases le_total j₀ j_star with hle | hle
        · rw [max_eq_left hle, min_eq_right hle, Nat.cast_sub hle,
            abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
        · rw [max_eq_right hle, min_eq_left hle, Nat.cast_sub hle, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
      rw [← hd_real]; exact_mod_cast hi_star_mul.symm
    have herr_abs : |minDistEstimator 0 1 L bernoulliPMF k M x - θ| ≤
        L / 2 + (i_star : ℝ) * L * (k : ℝ) := by
      rw [minDistEstimator_def]
      have hmid_diff := abs_intervalMidpoint_sub_intervalMidpoint (a := 0) (b := 1) hL_pos j_star j₀
      have hj₀_mid := abs_intervalMidpoint_sub_le zero_lt_one hL_pos hθ
      have htri := abs_sub_le (intervalMidpoint 0 1 L j_star) (intervalMidpoint 0 1 L j₀) θ
      rw [habs_idx] at hmid_diff; linarith
    have herr_sq : (θ - minDistEstimator 0 1 L bernoulliPMF k M x) ^ 2 ≤ w i_star := by
      dsimp [w]; refine sq_le_sq.mpr ?_
      have hpos : 0 ≤ L / 2 + (i_star : ℝ) * L * (k : ℝ) := by positivity
      rw [abs_sub_comm, abs_of_nonneg hpos]; exact herr_abs
    have hactive : ∀ i ∈ Finset.range i_star, r i < |(empiricalType x 1).toReal - θ| := by
      intro i hi; rw [Finset.mem_range] at hi; by_contra hnot; push Not at hnot
      have hle_i := abs_minDistIndex_sub_intervalIndex_le_bernoulli hk hL_pos hθ hnot
      change |(j_star : ℝ) - (j₀ : ℝ)| ≤ (i : ℝ) * (k : ℝ) at hle_i
      have hi_lt : (i : ℝ) < (i_star : ℝ) := Nat.cast_lt.mpr hi
      rw [habs_idx] at hle_i; nlinarith [hi_lt, hk_ge3]
    have htele : w i_star = w 0 + ∑ i ∈ Finset.range i_star, (w (i + 1) - w i) := by
      rw [Finset.sum_range_sub w i_star]; ring
    have hsum_eq : ∑ i ∈ Finset.range i_star, (w (i + 1) - w i) =
        ∑ i ∈ Finset.range i_star,
          (if r i < |(empiricalType x 1).toReal - θ| then w (i + 1) - w i else 0) := by
      refine Finset.sum_congr rfl (fun i hi ↦ ?_); have := hactive i hi; split_ifs; rfl
    have hsum_le : ∑ i ∈ Finset.range i_star,
          (if r i < |(empiricalType x 1).toReal - θ| then w (i + 1) - w i else 0) ≤
        ∑ i ∈ Finset.range (N - 1),
          (if r i < |(empiricalType x 1).toReal - θ| then w (i + 1) - w i else 0) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi_star_le) (fun i _ _ ↦ ?_)
      split_ifs
      · exact hw_mono i
      · exact le_rfl
    linarith
  have hrisk_le : quadraticRisk (n := n) bernoulliPMF (cyclicHelper 0 1 L k hk_pos)
      (minDistEstimator 0 1 L bernoulliPMF k) θ ≤
      w 0 + ∑ i ∈ Finset.range (N - 1),
        (w (i + 1) - w i) * (2 * Real.exp (-(n : ℝ) * (r i) ^ 2)) := by
    rw [quadraticRisk_def]
    calc
      ∑ x : Fin n → Fin 2, (PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) x).toReal *
          (θ - minDistEstimator 0 1 L bernoulliPMF k (cyclicHelper 0 1 L k hk_pos θ) x) ^ 2
          ≤ ∑ x : Fin n → Fin 2, (PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) x).toReal *
              (w 0 + ∑ i ∈ Finset.range (N - 1),
                (if r i < |(empiricalType x 1).toReal - θ| then w (i + 1) - w i else 0)) :=
        Finset.sum_le_sum
          (fun x _ ↦ mul_le_mul_of_nonneg_left (hpoint x) ENNReal.toReal_nonneg)
      _ = (∑ x : Fin n → Fin 2, (PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) x).toReal) * w 0 +
            ∑ i ∈ Finset.range (N - 1), (w (i + 1) - w i) *
              ∑ x ∈ Finset.univ.filter
                  (fun x : Fin n → Fin 2 ↦ r i < |(empiricalType x 1).toReal - θ|),
                (PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) x).toReal := by
        simp_rw [mul_add, Finset.mul_sum]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun x _ ↦ by split_ifs <;> ring)
      _ ≤ w 0 + ∑ i ∈ Finset.range (N - 1),
            (w (i + 1) - w i) * (2 * Real.exp (-(n : ℝ) * (r i) ^ 2)) := by
        rw [sum_toReal_pmfPi_eq_one, one_mul]
        refine add_le_add le_rfl (Finset.sum_le_sum (fun i _ ↦ ?_))
        refine mul_le_mul_of_nonneg_left ?_ (hw_mono i)
        have hhoeff :=
          sum_pmfPi_abs_empiricalType_sub_gt_le (n := n) (bernoulliPMF θ) 1 (hr_nonneg i)
        rw [toReal_bernoulliPMF_one hθ] at hhoeff
        exact hhoeff
  have hsum_bound : ∀ M : ℕ, w 0 + ∑ i ∈ Finset.range M,
      (w (i + 1) - w i) * (2 * Real.exp (-(n : ℝ) * (r i) ^ 2)) ≤ 321 * L ^ 2 := by
    intro M
    have hw0 : w 0 ≤ L ^ 2 := by dsimp [w]; nlinarith [hL_pos]
    rcases M with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero]; nlinarith [hL_pos]
    · rw [Finset.sum_range_succ']
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hden_pos : 0 < (k : ℝ) / 2 - 1 := by linarith
      have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      have hexp0 : Real.exp (-(n : ℝ) * (r 0) ^ 2) = 1 / (k : ℝ) ^ 2 := by
        have hr0 : -(n : ℝ) * (r 0) ^ 2 = -((n : ℝ) * L ^ 2 * ((k : ℝ) / 2 - 1) ^ 2) := by
          dsimp [r]; ring
        have hprod : (n : ℝ) * L ^ 2 * ((k : ℝ) / 2 - 1) ^ 2 = Real.log ((k : ℝ) ^ 2) := by
          dsimp [L]; rw [bernoulliSchemeLength_sq hn hk]
          have hne : (n : ℝ) * ((k : ℝ) / 2 - 1) ^ 2 ≠ 0 :=
            ne_of_gt (mul_pos hn_pos (sq_pos_of_pos hden_pos))
          calc
            (n : ℝ) * (Real.log ((k : ℝ) ^ 2) / ((n : ℝ) * ((k : ℝ) / 2 - 1) ^ 2)) *
                ((k : ℝ) / 2 - 1) ^ 2
                = (Real.log ((k : ℝ) ^ 2) / ((n : ℝ) * ((k : ℝ) / 2 - 1) ^ 2)) *
                    ((n : ℝ) * ((k : ℝ) / 2 - 1) ^ 2) := by ring
            _ = Real.log ((k : ℝ) ^ 2) := div_mul_cancel₀ _ hne
        rw [hr0, hprod, Real.exp_neg, Real.exp_log hk2_pos, one_div]
      have hterm0 : (w 1 - w 0) * (2 * Real.exp (-(n : ℝ) * (r 0) ^ 2)) ≤ 128 * L ^ 2 := by
        rw [hexp0]; dsimp [w]; push_cast
        rw [(by ring : ((L / 2 + 1 * L * (k : ℝ)) ^ 2 - (L / 2 + 0 * L * (k : ℝ)) ^ 2) *
            (2 * (1 / (k : ℝ) ^ 2)) =
            2 * L ^ 2 * ((k : ℝ) * ((k : ℝ) + 1) / (k : ℝ) ^ 2))]
        have hrat : (k : ℝ) * ((k : ℝ) + 1) / (k : ℝ) ^ 2 ≤ 2 := by
          rw [div_le_iff₀ hk2_pos]; nlinarith [hk_ge3]
        nlinarith [hL_pos, hrat]
      have htail_term : ∀ l : ℕ,
          (w (l + 1 + 1) - w (l + 1)) * (2 * Real.exp (-(n : ℝ) * (r (l + 1)) ^ 2)) ≤
            64 * L ^ 2 * (k : ℝ) ^ 2 * (((l : ℝ) + 2) *
              Real.exp (-(n : ℝ) * L ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)) := by
        intro l
        have hw_step : w (l + 1 + 1) - w (l + 1) ≤ 2 * ((l : ℝ) + 2) * L ^ 2 * (k : ℝ) ^ 2 := by
          dsimp [w]; push_cast
          have hfac : 2 * ((l : ℝ) + 2) * L ^ 2 * (k : ℝ) ^ 2 -
              ((L / 2 + ((l : ℝ) + 1 + 1) * L * (k : ℝ)) ^ 2 -
                (L / 2 + ((l : ℝ) + 1) * L * (k : ℝ)) ^ 2) =
              L ^ 2 * (k : ℝ) * ((k : ℝ) - 1) := by ring
          have hpos : 0 ≤ L ^ 2 * (k : ℝ) * ((k : ℝ) - 1) := by positivity
          linarith
        have hr_step : L * ((l : ℝ) + 1) * (k : ℝ) ≤ r (l + 1) := by
          dsimp [r]; push_cast
          have hpos : 0 ≤ L * ((k : ℝ) - 2) / 2 := by positivity
          linarith
        have hr_sq : (L * ((l : ℝ) + 1) * (k : ℝ)) ^ 2 ≤ (r (l + 1)) ^ 2 := by
          refine sq_le_sq.mpr ?_
          have hpos1 : 0 ≤ L * ((l : ℝ) + 1) * (k : ℝ) := by positivity
          rw [abs_of_nonneg hpos1, abs_of_nonneg (hr_nonneg (l + 1))]; exact hr_step
        have hexp_step : Real.exp (-(n : ℝ) * (r (l + 1)) ^ 2) ≤
            Real.exp (-(n : ℝ) * L ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [hn_pos, hr_sq])
        calc
          (w (l + 1 + 1) - w (l + 1)) * (2 * Real.exp (-(n : ℝ) * (r (l + 1)) ^ 2))
              ≤ (2 * ((l : ℝ) + 2) * L ^ 2 * (k : ℝ) ^ 2) *
                  (2 * Real.exp (-(n : ℝ) * L ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)) :=
            mul_le_mul hw_step (mul_le_mul_of_nonneg_left hexp_step (by norm_num))
              (by positivity) (by positivity)
          _ ≤ 64 * L ^ 2 * (k : ℝ) ^ 2 * (((l : ℝ) + 2) *
                Real.exp (-(n : ℝ) * L ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)) := by
            have hdiff : 64 * L ^ 2 * (k : ℝ) ^ 2 * (((l : ℝ) + 2) *
                  Real.exp (-(n : ℝ) * L ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)) -
                (2 * ((l : ℝ) + 2) * L ^ 2 * (k : ℝ) ^ 2) *
                  (2 * Real.exp (-(n : ℝ) * L ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)) =
                60 * L ^ 2 * (k : ℝ) ^ 2 * ((l : ℝ) + 2) *
                  Real.exp (-(n : ℝ) * L ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2) := by ring
            have hpos : 0 ≤ 60 * L ^ 2 * (k : ℝ) ^ 2 * ((l : ℝ) + 2) *
                Real.exp (-(n : ℝ) * L ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2) := by positivity
            linarith
      have htail_sum : ∑ l ∈ Finset.range m,
          (w (l + 1 + 1) - w (l + 1)) * (2 * Real.exp (-(n : ℝ) * (r (l + 1)) ^ 2)) ≤
          192 * L ^ 2 := by
        calc
          ∑ l ∈ Finset.range m,
              (w (l + 1 + 1) - w (l + 1)) * (2 * Real.exp (-(n : ℝ) * (r (l + 1)) ^ 2))
              ≤ ∑ l ∈ Finset.range m, (64 * L ^ 2 * (k : ℝ) ^ 2 * (((l : ℝ) + 2) *
                  Real.exp (-(n : ℝ) * L ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2))) :=
            Finset.sum_le_sum (fun l _ ↦ htail_term l)
          _ = 64 * L ^ 2 * (k : ℝ) ^ 2 * ∑ l ∈ Finset.range m, (((l : ℝ) + 2) *
                Real.exp (-(n : ℝ) * L ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)) := by
            rw [← Finset.mul_sum]
          _ ≤ 64 * L ^ 2 * (k : ℝ) ^ 2 * ∑' l : ℕ, (((l : ℝ) + 2) *
                Real.exp (-(n : ℝ) * L ^ 2 * ((l : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              ((summable_bernoulli_shell hn hk).sum_le_tsum (Finset.range m)
                (fun _ _ ↦ by positivity)) (by positivity)
          _ ≤ 64 * L ^ 2 * (k : ℝ) ^ 2 * (3 / (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (tsum_bernoulli_shell_le hn hk) (by positivity)
          _ = 192 * L ^ 2 := by have : (k : ℝ) ^ 2 ≠ 0 := ne_of_gt hk2_pos; field_simp; ring
      linarith
  refine (hrisk_le.trans (hsum_bound (N - 1))).trans_eq ?_
  dsimp [L]; rw [bernoulliSchemeLength_sq hn hk]; ring

/-! ### Concrete Benchmark Instantiations -/

/-- Concrete instantiation of the Theorem 2 general achievability bound (Eq. (9)) on the canonical
Bernoulli-`θ` family `bernoulliPMF` on `[0, 1]` (`m = 2`, `D = 2`, `F = 2`) for any `k ≥ 2`. -/
theorem achievability_bernoulliPMF_general {k : ℕ} (hk : 2 ≤ k) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      minimaxRisk (Set.Icc (0 : ℝ) 1) bernoulliPMF n k ≤
        8 * (2 : ℝ) * (1 - 0) ^ 2 / ((n : ℝ) * (k : ℝ) ^ 2) +
          (2 : ℝ) ^ 2 * Real.log ((n : ℝ) * (k : ℝ) ^ 2) /
            ((n : ℝ) * (((k : ℝ) - 1 / 2) * 2 - 2 / 2) ^ 2) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact achievability_minimaxRisk_le hasAssumption1_bernoulliPMF hasAssumption2_bernoulliPMF
    (by linarith)

/-- Concrete instantiation of the Theorem 2 general achievability bound (Eq. (9)) on the trinomial
family `P_θ = (θ, θ - θ², (1 - θ)²)` on `[0, 1]` from Figure 2 (`m = 3`, `D = 4`, `F = 1`) for
any `k ≥ 3`. -/
theorem achievability_fig2PMF {k : ℕ} (hk : 3 ≤ k) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      minimaxRisk (Set.Icc (0 : ℝ) 1) fig2PMF n k ≤
        8 * (3 : ℝ) * (1 - 0) ^ 2 / ((n : ℝ) * (k : ℝ) ^ 2) +
          (3 : ℝ) ^ 2 * Real.log ((n : ℝ) * (k : ℝ) ^ 2) /
            ((n : ℝ) * (((k : ℝ) - 1 / 2) * 1 - 4 / 2) ^ 2) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact achievability_minimaxRisk_le hasAssumption1_fig2PMF hasAssumption2_fig2PMF
    (by linarith)

end Papers.arxiv_2610_11960
