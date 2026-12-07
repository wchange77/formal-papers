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

public import Papers.arxiv_2610_11960.Setup
public import Papers.arxiv_2610_11960.TypeRegionCard

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Converse Minimax Quadratic Risk Lower Bound

This module formalizes the pigeonhole helper-message collision pair selection, the modified
two-point Le Cam risk lower bound over empirical `ℓ₁`-type regions on canonical `PMF (Fin m)`
distributions, the general minimax quadratic risk converse bound (Theorem 1), and its concrete
instantiations on the canonical Bernoulli-`θ` and trinomial benchmark families from
Mathis Wetterwald, Ofer Shayevitz, and Michèle Wigger,
"Estimation with Quantized Parameter Side-Information" (`arXiv:2610.11960v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.11960».exists_same_message_pair_ge`: pigeonhole existence of
  `θ₁, θ₂ ∈ [u, v]` with identical helper message `g θ₁ = g θ₂` and `|θ₁ - θ₂| ≥ (v - u) / k`.
* `Papers.«arxiv-2610.11960».converse_minimaxRisk_ge`: converse minimax quadratic risk lower bound
  `C_lower / (n k²) ≤ R_{n,k}^⋆` over a bounded interval `J` under `HasAssumption1`.
* `Papers.«arxiv-2610.11960».converse_bernoulliPMF`,
  `Papers.«arxiv-2610.11960».converse_fig2PMF`: concrete instantiations of Theorem 1 on
  `bernoulliPMF` (`m = 2, D = 2`) and `fig2PMF` (`m = 3, D = 4`).

## Source correspondence

* Section II, Theorem 1, Eqs. (7)–(8) (`final_version.tex:179-189`): minimax quadratic risk
  converse lower bound `C_lower / (n k²) ≤ R_{n,k}^⋆`.
* Section IV, Eqs. (42)–(47) (`final_version.tex:415-431`): pigeonhole parameter pair selection
  and modified two-point Le Cam derivation restricted to the type region `R_I`.
-/

public section

namespace Papers.arxiv_2610_11960

open InformationTheory

/-! ### Elementary Analytic Helpers -/

private theorem le_sqrt_of_ceil_sq_add_one_le {B : ℝ} {n : ℕ} (hB : 0 ≤ B)
    (hn : ⌈B ^ 2⌉₊ + 1 ≤ n) : B ≤ Real.sqrt (n : ℝ) := by
  have h1 : B ^ 2 ≤ (⌈B ^ 2⌉₊ : ℝ) := Nat.le_ceil (B ^ 2)
  have h2 : (⌈B ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_succ ⌈B ^ 2⌉₊).trans hn
  rw [← Real.sqrt_sq hB]
  exact Real.sqrt_le_sqrt (h1.trans h2)

private theorem one_sub_mul_le_pow {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ d : ℕ, 1 - (d : ℝ) * ε ≤ (1 - ε) ^ d
  | 0 => by simp
  | d + 1 => by
    have hmul := mul_le_mul_of_nonneg_right (one_sub_mul_le_pow hε0 hε1 d) (sub_nonneg.mpr hε1)
    have hsq : 0 ≤ (d : ℝ) * ε ^ 2 := by positivity
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem rpow_neg_sub_one_mul_pow_eq_div_pow {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    ((m : ℝ) - 1) ^ (-((m : ℝ) - 1)) * x ^ (m - 1) = (x / ((m : ℝ) - 1)) ^ (m - 1) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [Real.rpow_neg (by linarith), ← hm1_cast, Real.rpow_natCast, div_pow, inv_mul_eq_div]

/-! ### Pigeonhole Parameter Pair and Theorem 1 Converse -/

/-- By the pigeonhole principle, for any `k > 0`, `u ≤ v`, and quantizer `g : ℝ → Fin k`,
among the `k + 1` equally spaced points `u + r (v - u) / k` (`r = 0, ..., k`) in `[u, v]`, there
exist two parameters `θ₁, θ₂ ∈ [u, v]` with `g θ₁ = g θ₂` and `|θ₁ - θ₂| ≥ (v - u) / k`. -/
theorem exists_same_message_pair_ge {k : ℕ} (hk : 0 < k) {u v : ℝ} (huv : u ≤ v)
    (g : ℝ → Fin k) :
    ∃ θ₁ ∈ Set.Icc u v, ∃ θ₂ ∈ Set.Icc u v,
      g θ₁ = g θ₂ ∧ (v - u) / (k : ℝ) ≤ |θ₁ - θ₂| := by
  let pt (r : Fin (k + 1)) : ℝ := u + (r.1 : ℝ) * (v - u) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpt_mem : ∀ r : Fin (k + 1), pt r ∈ Set.Icc u v := by
    intro r
    have hr_le : (r.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ r.2)
    have h1 : 0 ≤ (r.1 : ℝ) * (v - u) / (k : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr huv)) (le_of_lt hk_pos)
    have h2 : (r.1 : ℝ) * (v - u) / (k : ℝ) ≤ v - u := by
      rw [div_le_iff₀ hk_pos]
      nlinarith [sub_nonneg.mpr huv]
    dsimp [pt]
    exact ⟨by linarith, by linarith⟩
  have hcard_lt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (k + 1) ↦ g (pt r)) hcard_lt with
    ⟨r₁, r₂, hne, hgeq⟩
  refine ⟨pt r₁, hpt_mem r₁, pt r₂, hpt_mem r₂, hgeq, ?_⟩
  have hr_diff : (1 : ℝ) ≤ |(r₁.1 : ℝ) - (r₂.1 : ℝ)| := by
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have h1 : (r₁.1 : ℝ) + 1 ≤ (r₂.1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h1 : (r₂.1 : ℝ) + 1 ≤ (r₁.1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have heq : pt r₁ - pt r₂ = ((r₁.1 : ℝ) - (r₂.1 : ℝ)) * ((v - u) / (k : ℝ)) := by
    dsimp [pt]
    ring
  rw [heq, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr huv) (le_of_lt hk_pos))]
  exact le_mul_of_one_le_left (div_nonneg (sub_nonneg.mpr huv) (le_of_lt hk_pos)) hr_diff

private theorem two_point_typeRegion_risk_bound {m n k : ℕ} [NeZero n]
    {P : ℝ → PMF (Fin m)} {θ₁ θ₂ p_min' : ℝ}
    {g : ℝ → Fin k} (hg : g θ₁ = g θ₂) (φ : Fin k → (Fin n → Fin m) → ℝ)
    {R : Finset (PMF (Fin m))} (hR : R ⊆ nTypes m n) (hp_nonneg : 0 ≤ p_min')
    (hp₁ : ∀ π ∈ R, p_min' ≤ typeProb (n := n) P θ₁ π)
    (hp₂ : ∀ π ∈ R, p_min' ≤ typeProb (n := n) P θ₂ π) :
    (R.card : ℝ) * p_min' * ((θ₁ - θ₂) ^ 2 / 4) ≤
      max (quadraticRisk P g φ θ₁) (quadraticRisk P g φ θ₂) := by
  classical
  have hclass_sum : ∀ π ∈ R, p_min' * ((θ₁ - θ₂) ^ 2 / 2) ≤
      ∑ x ∈ typeClass (n := n) π,
        ((PMF.pi (fun _ : Fin n ↦ P θ₁) x).toReal * (θ₁ - φ (g θ₁) x) ^ 2 +
          (PMF.pi (fun _ : Fin n ↦ P θ₂) x).toReal * (θ₂ - φ (g θ₂) x) ^ 2) := by
    intro π hπ
    rcases (mem_nTypes_iff m n π).mp (hR hπ) with ⟨x₀, hx₀⟩
    have hcard_pos : (0 : ℝ) < ((typeClass (n := n) π).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos (nonempty_typeClass_of_mem_nTypes (hR hπ)))
    have hpt : ∀ x ∈ typeClass (n := n) π,
        (p_min' / ((typeClass (n := n) π).card : ℝ)) * ((θ₁ - θ₂) ^ 2 / 2) ≤
          (PMF.pi (fun _ : Fin n ↦ P θ₁) x).toReal * (θ₁ - φ (g θ₁) x) ^ 2 +
            (PMF.pi (fun _ : Fin n ↦ P θ₂) x).toReal * (θ₂ - φ (g θ₂) x) ^ 2 := by
      intro x hx
      have hs₁ : p_min' / ((typeClass (n := n) π).card : ℝ) ≤
          (PMF.pi (fun _ : Fin n ↦ P θ₁) x).toReal := by
        rw [div_le_iff₀ hcard_pos, mul_comm, toReal_pmfPi_eq_of_mem_typeClass P θ₁ hx₀ hx,
          ← typeProb_eq_card_typeClass_mul_prod P θ₁ hx₀]
        exact hp₁ π hπ
      have hs₂ : p_min' / ((typeClass (n := n) π).card : ℝ) ≤
          (PMF.pi (fun _ : Fin n ↦ P θ₂) x).toReal := by
        rw [div_le_iff₀ hcard_pos, mul_comm, toReal_pmfPi_eq_of_mem_typeClass P θ₂ hx₀ hx,
          ← typeProb_eq_card_typeClass_mul_prod P θ₂ hx₀]
        exact hp₂ π hπ
      have hquad : (θ₁ - θ₂) ^ 2 / 2 ≤ (θ₁ - φ (g θ₁) x) ^ 2 + (θ₂ - φ (g θ₂) x) ^ 2 := by
        rw [hg]
        linarith [sq_nonneg ((θ₁ - φ (g θ₂) x) + (θ₂ - φ (g θ₂) x))]
      have h1 := mul_le_mul_of_nonneg_right hs₁ (sq_nonneg (θ₁ - φ (g θ₁) x))
      have h2 := mul_le_mul_of_nonneg_right hs₂ (sq_nonneg (θ₂ - φ (g θ₂) x))
      have h3 := mul_le_mul_of_nonneg_left hquad (div_nonneg hp_nonneg (le_of_lt hcard_pos))
      linarith
    calc
      p_min' * ((θ₁ - θ₂) ^ 2 / 2)
          = ∑ _x ∈ typeClass (n := n) π,
              ((p_min' / ((typeClass (n := n) π).card : ℝ)) * ((θ₁ - θ₂) ^ 2 / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp [ne_of_gt hcard_pos]
      _ ≤ ∑ x ∈ typeClass (n := n) π,
            ((PMF.pi (fun _ : Fin n ↦ P θ₁) x).toReal * (θ₁ - φ (g θ₁) x) ^ 2 +
              (PMF.pi (fun _ : Fin n ↦ P θ₂) x).toReal * (θ₂ - φ (g θ₂) x) ^ 2) :=
        Finset.sum_le_sum hpt
  have hdisj : Set.PairwiseDisjoint (R : Set (PMF (Fin m))) (fun π ↦ typeClass (n := n) π) := by
    intro π₁ _ π₂ _ hne
    change Disjoint (typeClass (n := n) π₁) (typeClass (n := n) π₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_typeClass_iff] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  have hsum_R : (R.card : ℝ) * (p_min' * ((θ₁ - θ₂) ^ 2 / 2)) ≤
      quadraticRisk P g φ θ₁ + quadraticRisk P g φ θ₂ := by
    calc
      (R.card : ℝ) * (p_min' * ((θ₁ - θ₂) ^ 2 / 2))
          = ∑ _π ∈ R, (p_min' * ((θ₁ - θ₂) ^ 2 / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ π ∈ R, ∑ x ∈ typeClass (n := n) π,
            ((PMF.pi (fun _ : Fin n ↦ P θ₁) x).toReal * (θ₁ - φ (g θ₁) x) ^ 2 +
              (PMF.pi (fun _ : Fin n ↦ P θ₂) x).toReal * (θ₂ - φ (g θ₂) x) ^ 2) :=
        Finset.sum_le_sum hclass_sum
      _ = ∑ x ∈ R.biUnion (fun π ↦ typeClass (n := n) π),
            ((PMF.pi (fun _ : Fin n ↦ P θ₁) x).toReal * (θ₁ - φ (g θ₁) x) ^ 2 +
              (PMF.pi (fun _ : Fin n ↦ P θ₂) x).toReal * (θ₂ - φ (g θ₂) x) ^ 2) :=
        (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ x : Fin n → Fin m,
            ((PMF.pi (fun _ : Fin n ↦ P θ₁) x).toReal * (θ₁ - φ (g θ₁) x) ^ 2 +
              (PMF.pi (fun _ : Fin n ↦ P θ₂) x).toReal * (θ₂ - φ (g θ₂) x) ^ 2) :=
        Finset.sum_le_univ_sum_of_nonneg (fun x ↦
          add_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
            (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)))
      _ = quadraticRisk P g φ θ₁ + quadraticRisk P g φ θ₂ := by
        rw [Finset.sum_add_distrib, ← quadraticRisk_def, ← quadraticRisk_def]
  linarith [le_max_left (quadraticRisk P g φ θ₁) (quadraticRisk P g φ θ₂),
    le_max_right (quadraticRisk P g φ θ₁) (quadraticRisk P g φ θ₂)]

private theorem card_typeRegion_mul_exp_half_pMin_ge {m : ℕ} {J : Set ℝ} {a b D aI bI : ℝ}
    {P : ℝ → PMF (Fin m)} (hA1 : HasAssumption1 m J a b P D aI bI) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ (n : ℕ) [NeZero n], N₁ ≤ n → ∀ I : Set ℝ,
      I.Nonempty → I ⊆ Set.Ioo aI bI →
        4 * cLower m D (minProbOn P (Set.Ioo aI bI)) ≤
          ((typeRegion m n P I).card : ℝ) *
            (Real.exp (1 / 2) * pMin m n D (minProbOn P (Set.Ioo aI bI))) := by
  set p0 : ℝ := minProbOn P (Set.Ioo aI bI)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hA1.hm) with rfl | hm2
  · rcases lemma1_part1_of_ne_two hA1 (by decide : (1 : ℕ) ≠ 2) with ⟨N₀, hN₀_one, hN₀⟩
    refine ⟨N₀, hN₀_one, fun n _ hn I hne hI ↦ ?_⟩
    have hcard := hN₀ n hn I hne hI
    simp only [Nat.cast_one, sub_self, neg_zero, Real.rpow_zero, Nat.sub_self, pow_zero,
      mul_one] at hcard
    have hpmin : pMin 1 n D p0 = cLemma1 1 D p0 := by rw [pMin_def]; simp
    have hclow : 4 * cLower 1 D p0 = cLemma1 1 D p0 := by
      rw [cLower_eq_quarter_mul_cLemma1]; simp
    have hexp : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
    have hc_pos : 0 < cLemma1 1 D p0 := cLemma1_pos Nat.one_pos D p0
    rw [hclow, hpmin]
    have hmul1 := mul_le_mul_of_nonneg_right hexp (le_of_lt hc_pos)
    have hmul2 := mul_le_mul hcard hmul1 (by positivity) (by positivity)
    linarith
  · rcases lemma1_part1_floor hA1 hm2 with ⟨N₀, _, hN₀⟩
    have hm2_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    set B : ℝ := 4 * ((m : ℝ) - 1) ^ 2
    refine ⟨max N₀ (⌈B ^ 2⌉₊ + 1), le_trans (Nat.succ_pos _) (le_max_right _ _),
      fun n _ hn I hne hI ↦ ?_⟩
    have hn_N₀ : N₀ ≤ n := le_of_max_le_left hn
    have hn_B : ⌈B ^ 2⌉₊ + 1 ≤ n := le_of_max_le_right hn
    have hn_pos_nat : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos _) hn_B
    have hB_le_sqrt : B ≤ Real.sqrt (n : ℝ) :=
      le_sqrt_of_ceil_sq_add_one_le (by dsimp [B]; positivity) hn_B
    set R₀ : ℝ := Real.sqrt (n : ℝ) / ((m : ℝ) - 1)
    have hR₀_ge : 4 * ((m : ℝ) - 1) ≤ R₀ := by
      dsimp [R₀]; rw [le_div_iff₀ hm1_pos]; dsimp [B] at hB_le_sqrt; nlinarith
    have hcard := hN₀ n hn_N₀ I hne hI
    have hexp_inv : Real.exp (-1 / 2) ≤ 3 / 4 := by
      have h1 := Real.add_one_le_exp (1 / 2 : ℝ)
      have h2 : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-1 / 2)]
    have hbern := one_sub_mul_le_pow (ε := 1 / R₀) (by positivity)
      (by rw [div_le_one (by linarith)]; linarith) (m - 1)
    have h34 : (3 / 4 : ℝ) ≤ 1 - ((m - 1 : ℕ) : ℝ) * (1 / R₀) := by
      rw [Nat.cast_sub hA1.hm, Nat.cast_one]
      have h1 : ((m : ℝ) - 1) / R₀ ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h2 : ((m : ℝ) - 1) * (1 / R₀) = ((m : ℝ) - 1) / R₀ := by ring
      linarith
    have hpow_fl : Real.exp (-1 / 2) * R₀ ^ (m - 1) ≤ (⌊R₀⌋₊ : ℝ) ^ (m - 1) := by
      have hpow1 : (R₀ - 1) ^ (m - 1) ≤ (⌊R₀⌋₊ : ℝ) ^ (m - 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Nat.sub_one_lt_floor R₀]) (m - 1)
      have hmul := mul_le_mul_of_nonneg_right ((hexp_inv.trans h34).trans hbern)
        (pow_nonneg (by linarith : (0 : ℝ) ≤ R₀) (m - 1))
      have hrew : (1 - 1 / R₀) ^ (m - 1) * R₀ ^ (m - 1) = (R₀ - 1) ^ (m - 1) := by
        rw [← mul_pow]; congr 1; field_simp [show R₀ ≠ 0 by linarith]
      rw [hrew] at hmul; exact hmul.trans hpow1
    have hR₀_pow_eq : R₀ ^ (m - 1) =
        ((m : ℝ) - 1) ^ ((1 : ℝ) - (m : ℝ)) * (Real.sqrt (n : ℝ)) ^ (m - 1) := by
      have hneg : (1 : ℝ) - (m : ℝ) = -((m : ℝ) - 1) := by ring
      rw [hneg, rpow_neg_sub_one_mul_pow_eq_div_pow hm2 (Real.sqrt (n : ℝ))]
    have hpmin_pos : 0 ≤ Real.exp (1 / 2) * pMin m n D p0 :=
      le_of_lt (mul_pos (Real.exp_pos _) (pMin_pos hA1.hm hn_pos_nat D p0))
    have hmul_card := mul_le_mul_of_nonneg_right (hpow_fl.trans hcard) hpmin_pos
    have hcancel : (Real.exp (-1 / 2) * R₀ ^ (m - 1)) * (Real.exp (1 / 2) * pMin m n D p0) =
        4 * cLower m D p0 := by
      rw [hR₀_pow_eq, pMin_def, cLower_eq_quarter_mul_cLemma1]
      have hexp_c : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      have hsqrt_ne : (Real.sqrt (n : ℝ)) ^ (m - 1) ≠ 0 := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat; positivity
      calc
        (Real.exp (-1 / 2) *
            (((m : ℝ) - 1) ^ ((1 : ℝ) - (m : ℝ)) * (Real.sqrt (n : ℝ)) ^ (m - 1))) *
          (Real.exp (1 / 2) * (cLemma1 m D p0 / (Real.sqrt (n : ℝ)) ^ (m - 1)))
            = (Real.exp (-1 / 2) * Real.exp (1 / 2)) *
              (((Real.sqrt (n : ℝ)) ^ (m - 1)) / ((Real.sqrt (n : ℝ)) ^ (m - 1))) *
              (((m : ℝ) - 1) ^ ((1 : ℝ) - (m : ℝ)) * cLemma1 m D p0) := by ring
        _ = 4 * (1 / 4 * ((m : ℝ) - 1) ^ ((1 : ℝ) - (m : ℝ)) * cLemma1 m D p0) := by
          rw [hexp_c, div_self hsqrt_ne]; ring
    rwa [hcancel] at hmul_card

/-- Theorem 1 (Converse): under `HasAssumption1`, there exists `N₀ ≥ 1` such that for all
`n ≥ N₀` and all `k > 0`, the minimax quadratic risk satisfies
`C_lower / (n k²) ≤ R_{n,k}^⋆`. -/
theorem converse_minimaxRisk_ge {m : ℕ} {J : Set ℝ} {a b D aI bI : ℝ}
    {P : ℝ → PMF (Fin m)} (hA1 : HasAssumption1 m J a b P D aI bI) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ k : ℕ, 0 < k →
      cLower m D (minProbOn P (Set.Ioo aI bI)) * (1 / ((n : ℝ) * (k : ℝ) ^ 2)) ≤
        minimaxRisk J P n k := by
  set p0 : ℝ := minProbOn P (Set.Ioo aI bI)
  rcases card_typeRegion_mul_exp_half_pMin_ge hA1 with ⟨N₁, _, hN₁⟩
  rcases lemma1_part2_exp_half hA1 with ⟨N₂, _, hN₂⟩
  have hI_len : 0 < bI - aI := sub_pos.mpr hA1.hI_lt
  set B : ℝ := 4 / (bI - aI)
  refine ⟨max (max N₁ N₂) (⌈B ^ 2⌉₊ + 1), le_trans (Nat.succ_pos _) (le_max_right _ _),
    fun n hn k hk ↦ ?_⟩
  have hn_N₁ : N₁ ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hn_N₂ : N₂ ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hn_B : ⌈B ^ 2⌉₊ + 1 ≤ n := le_of_max_le_right hn
  have hn_pos_nat : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos _) hn_B
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos_nat⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hB_le_sqrt : B ≤ Real.sqrt (n : ℝ) :=
    le_sqrt_of_ceil_sq_add_one_le (by dsimp [B]; positivity) hn_B
  have hinv_sqrt_le : 1 / Real.sqrt (n : ℝ) ≤ (bI - aI) / 4 := by
    rw [div_le_iff₀ hsqrt_pos]; linarith [(div_le_iff₀ hI_len).mp hB_le_sqrt]
  set mid : ℝ := (aI + bI) / 2
  set u : ℝ := mid - 1 / (2 * Real.sqrt (n : ℝ))
  set v : ℝ := mid + 1 / (2 * Real.sqrt (n : ℝ))
  have hvu_len : v - u = 1 / Real.sqrt (n : ℝ) := by dsimp [u, v]; ring
  have huv : u ≤ v := by linarith [show 0 < 1 / Real.sqrt (n : ℝ) by positivity]
  have hI_sub : Set.Icc u v ⊆ Set.Ioo aI bI := by
    intro z hz
    dsimp [u, v, mid] at hz
    exact ⟨by linarith [hz.1, hinv_sqrt_le, hI_len], by linarith [hz.2, hinv_sqrt_le, hI_len]⟩
  have hI_J : Set.Icc u v ⊆ J := hI_sub.trans hA1.hI_sub
  refine le_minimaxRisk_of_forall_scheme hA1.hJ_cc hk P (fun g φ ↦ ?_)
  rcases exists_same_message_pair_ge hk huv g with ⟨θ₁, hθ₁, θ₂, hθ₂, hg, hdist_θ⟩
  have hθ₁_J : θ₁ ∈ J := hI_J hθ₁
  have hθ₂_J : θ₂ ∈ J := hI_J hθ₂
  have hsq_θ : 1 / ((n : ℝ) * (k : ℝ) ^ 2) ≤ (θ₁ - θ₂) ^ 2 := by
    rw [hvu_len, div_div] at hdist_θ
    have hsq := pow_le_pow_left₀ (by positivity) hdist_θ 2
    rwa [sq_abs, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos), one_pow] at hsq
  set p_min' : ℝ := Real.exp (1 / 2) * pMin m n D p0
  have hp_min'_pos : 0 < p_min' := mul_pos (Real.exp_pos _) (pMin_pos hA1.hm hn_pos_nat D p0)
  have hle_max := two_point_typeRegion_risk_bound
    hg φ (typeRegion_subset_nTypes m n P (Set.Icc u v)) (le_of_lt hp_min'_pos)
    (fun π hπ ↦ hN₂ n hn_N₂ u v hI_sub hvu_len θ₁ hθ₁ π hπ)
    (fun π hπ ↦ hN₂ n hn_N₂ u v hI_sub hvu_len θ₂ hθ₂ π hπ)
  have hcard_pmin := hN₁ n hn_N₁ (Set.Icc u v) (Set.nonempty_Icc.mpr huv) hI_sub
  have hbound : cLower m D p0 * (1 / ((n : ℝ) * (k : ℝ) ^ 2)) ≤
      max (quadraticRisk P g φ θ₁) (quadraticRisk P g φ θ₂) := by
    have h1 := mul_le_mul hcard_pmin (div_le_div_of_nonneg_right hsq_θ (by norm_num : (0 : ℝ) ≤ 4))
      (by positivity) (by positivity)
    linarith
  rcases le_max_iff.mp hbound with h1 | h2
  · exact ⟨θ₁, hθ₁_J, h1⟩
  · exact ⟨θ₂, hθ₂_J, h2⟩

/-- Concrete instantiation of the Theorem 1 converse bound on the canonical Bernoulli-`θ` family
`bernoulliPMF` on `[0, 1]` with `D = 2` and interior subinterval `(1/4, 3/4)`. -/
theorem converse_bernoulliPMF :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ k : ℕ, 0 < k →
      cLower 2 2 (minProbOn bernoulliPMF (Set.Ioo (1 / 4) (3 / 4))) *
        (1 / ((n : ℝ) * (k : ℝ) ^ 2)) ≤
          minimaxRisk (Set.Icc (0 : ℝ) 1) bernoulliPMF n k :=
  converse_minimaxRisk_ge hasAssumption1_bernoulliPMF

/-- Concrete instantiation of the Theorem 1 converse bound on the trinomial family
`P_θ = (θ, θ - θ², (1 - θ)²)` on `[0, 1]` from Figure 2 with `D = 4` and interior subinterval
`(1/4, 3/4)`. -/
theorem converse_fig2PMF :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ k : ℕ, 0 < k →
      cLower 3 4 (minProbOn fig2PMF (Set.Ioo (1 / 4) (3 / 4))) *
        (1 / ((n : ℝ) * (k : ℝ) ^ 2)) ≤
          minimaxRisk (Set.Icc (0 : ℝ) 1) fig2PMF n k :=
  converse_minimaxRisk_ge hasAssumption1_fig2PMF

end Papers.arxiv_2610_11960
