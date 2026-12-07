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

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2610_11960.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multinomial Type Probabilities and Uniform Type Probability Lower Bound

This module establishes the multinomial cardinality and probability formulas for empirical type
classes `T(π)` on canonical `PMF (Fin m)` distributions and proves Lemma 1, Part 2 (the uniform
lower bound `P_{θ'}^⊗n(T(π)) ≥ P_min` over the type region `R_I`) from Mathis Wetterwald,
Ofer Shayevitz, and Michèle Wigger, "Estimation with Quantized Parameter Side-Information"
(`arXiv:2610.11960v1`), using `PaperLib.Analysis.SpecialFunctions.StirlingBinet` under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.11960».exists_seq_empiricalCount_eq`,
  `Papers.«arxiv-2610.11960».mem_nTypes_iff_exists_count`: characterization of empirical `n`-types
  via integer count vectors summing to `n`.
* `Papers.«arxiv-2610.11960».card_typeClass_mul_prod_factorial`,
  `Papers.«arxiv-2610.11960».card_typeClass_eq_multinomial`,
  `Papers.«arxiv-2610.11960».toReal_pmfPi_eq_of_mem_typeClass`,
  `Papers.«arxiv-2610.11960».typeProb_eq_card_typeClass_mul_prod`,
  `Papers.«arxiv-2610.11960».typeProb_eq_multinomial_mul_prod`: multinomial cardinality of type
  classes and exact type probability formula.
* `Papers.«arxiv-2610.11960».prod_toReal_pmf_le_inv_pow`: simplex AM-GM upper bound
  `∏_i π(i) ≤ m^{-m}`.
* `Papers.«arxiv-2610.11960».pmfL1Dist_le_of_mem_typeRegion`,
  `Papers.«arxiv-2610.11960».sum_sq_sub_le_pmfL1Dist_sq`,
  `Papers.«arxiv-2610.11960».sum_mul_log_div_le_sq_div`: triangle-Lipschitz `ℓ₁` bound and
  chi-square logarithmic divergence bound on `R_I`.
* `Papers.«arxiv-2610.11960».lemma1_part2_exp_half`,
  `Papers.«arxiv-2610.11960».lemma1_part2`: uniform lower bound `P_{θ'}^⊗n(T(π)) ≥ P_min` (and
  with exponential slack `e^{1/2}`) for all `θ' ∈ I` and `π ∈ R_I`.

## Source correspondence

* Section IV, Lemma 1, Part 2, Eq. (41) (`final_version.tex:391-408`): uniform lower bound on
  type probabilities over `R_I`.
* Appendix A, Eqs. (49)–(65) (`final_version.tex:460-524`): proof of Lemma 1, Part 2 via
  multinomial type probabilities, Stirling-Robbins factorial bounds, simplex AM-GM inequality,
  and chi-square log-likelihood bound.
-/

public section

namespace Papers.arxiv_2610_11960

open InformationTheory PaperLib.InformationTheory

/-! ### Empirical Count Realization and Multinomial Type Class Cardinality -/

private theorem empiricalCount_cons {m n : ℕ} (a : Fin m) (y : Fin n → Fin m) (s : Fin m) :
    empiricalCount (Fin.cons a y : Fin (n + 1) → Fin m) s =
      (if a = s then 1 else 0) + empiricalCount y s := by
  rw [empiricalCount_def, empiricalCount_def]
  exact Fin.card_filter_univ_succ'
    (fun t : Fin (n + 1) ↦ (Fin.cons a y : Fin (n + 1) → Fin m) t = s)

private theorem sum_update_pred_eq {m n : ℕ} {c : Fin m → ℕ} (hc : ∑ s : Fin m, c s = n + 1)
    {a : Fin m} (ha : 0 < c a) : ∑ s : Fin m, Function.update c a (c a - 1) s = n := by
  classical
  set c' : Fin m → ℕ := Function.update c a (c a - 1)
  have hadd : (∑ s : Fin m, c' s) + 1 = ∑ s : Fin m, c s := by
    rw [← Finset.sum_erase_add Finset.univ c' (Finset.mem_univ a),
      ← Finset.sum_erase_add Finset.univ c (Finset.mem_univ a)]
    have hcongr : ∑ s ∈ Finset.univ.erase a, c' s = ∑ s ∈ Finset.univ.erase a, c s :=
      Finset.sum_congr rfl (fun s hs ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hs) (c a - 1) c)
    have ha' : c' a = c a - 1 := Function.update_self a (c a - 1) c
    rw [hcongr, ha']; omega
  omega

/-- Every symbol-count vector `c : Fin m → ℕ` summing to `n` is realized as the empirical count
vector `empiricalCount x` of some length-`n` sequence `x : Fin n → Fin m`. -/
theorem exists_seq_empiricalCount_eq {m : ℕ} :
    ∀ {n : ℕ} (c : Fin m → ℕ), ∑ s : Fin m, c s = n →
      ∃ x : Fin n → Fin m, empiricalCount x = c
  | 0, c, hc => by
    refine ⟨Fin.elim0, funext (fun s ↦ ?_)⟩
    have hcs : c s = 0 := (Finset.sum_eq_zero_iff.mp hc) s (Finset.mem_univ s)
    simp [empiricalCount_def, hcs]
  | n + 1, c, hc => by
    classical
    have hex : ∃ s₀ : Fin m, 0 < c s₀ := by
      by_contra h; push Not at h
      have := Finset.sum_eq_zero (s := Finset.univ) (fun s _ ↦ Nat.eq_zero_of_le_zero (h s))
      omega
    rcases hex with ⟨s₀, hs₀⟩
    rcases exists_seq_empiricalCount_eq (Function.update c s₀ (c s₀ - 1))
      (sum_update_pred_eq hc hs₀) with ⟨y, hy⟩
    refine ⟨Fin.cons s₀ y, funext (fun s ↦ ?_)⟩
    rw [empiricalCount_cons, hy]
    by_cases h : s = s₀
    · subst h; simp [Function.update_self]; omega
    · simp [Ne.symm h, h, Function.update_of_ne]

/-- A probability mass function `π : PMF (Fin m)` is an `n`-type if and only if there exists a
count vector `c : Fin m → ℕ` with `∑ s, c s = n` and `(π s).toReal = c s / n` for all `s`. -/
theorem mem_nTypes_iff_exists_count {m n : ℕ} [NeZero n] (π : PMF (Fin m)) :
    π ∈ nTypes m n ↔
      ∃ c : Fin m → ℕ, (∑ s : Fin m, c s = n) ∧
        ∀ s : Fin m, (π s).toReal = (c s : ℝ) / (n : ℝ) := by
  rw [mem_nTypes_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨empiricalCount x, sum_empiricalCount x, fun s ↦ by
    rw [← hx, toReal_empiricalType_apply]⟩, ?_⟩
  rintro ⟨c, hsum, hπ⟩
  rcases exists_seq_empiricalCount_eq c hsum with ⟨x, hx⟩
  refine ⟨x, PMF.ext (fun s ↦ ?_)⟩
  have hreal : (empiricalType x s).toReal = (π s).toReal := by
    rw [toReal_empiricalType_apply, hx, hπ s]
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ s) (PMF.apply_ne_top _ s)).mp hreal

private noncomputable def countClass {m : ℕ} (n : ℕ) (c : Fin m → ℕ) :
    Finset (Fin n → Fin m) := by
  classical exact Finset.univ.filter (fun x : Fin n → Fin m ↦ empiricalCount x = c)

private theorem card_countClass_mul_prod_factorial {m : ℕ} :
    ∀ {n : ℕ} (c : Fin m → ℕ), ∑ s : Fin m, c s = n →
      (countClass n c).card * ∏ s : Fin m, (c s).factorial = n.factorial
  | 0, c, hc => by
    classical
    have hcs : ∀ s : Fin m, c s = 0 :=
      fun s ↦ (Finset.sum_eq_zero_iff.mp hc) s (Finset.mem_univ s)
    have hcard : (countClass 0 c).card = 1 := by
      have heq : countClass 0 c = {Fin.elim0} := by
        ext x
        simp only [countClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext (fun i ↦ Fin.elim0 i),
          fun _ ↦ funext (fun s ↦ by simp [empiricalCount_def, hcs s])⟩
      rw [heq, Finset.card_singleton]
    have hprod : ∏ s : Fin m, (c s).factorial = 1 :=
      Finset.prod_eq_one (fun s _ ↦ by rw [hcs s, Nat.factorial_zero])
    rw [hcard, hprod, mul_one, Nat.factorial_zero]
  | n + 1, c, hc => by
    classical
    have hbij : (countClass (n + 1) c).card =
        ∑ a : Fin m, (Finset.univ.filter (fun y : Fin n → Fin m ↦
          empiricalCount (Fin.cons a y : Fin (n + 1) → Fin m) = c)).card := by
      dsimp [countClass]; simp_rw [Finset.card_filter]
      have heq := (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin m)).sum_comp
        (fun x : Fin (n + 1) → Fin m ↦ if empiricalCount x = c then (1 : ℕ) else 0)
      rw [← heq, Fintype.sum_prod_type]; rfl
    rw [hbij, Finset.sum_mul]
    have hterm : ∀ a : Fin m,
        (Finset.univ.filter (fun y : Fin n → Fin m ↦
          empiricalCount (Fin.cons a y : Fin (n + 1) → Fin m) = c)).card *
          (∏ s : Fin m, (c s).factorial) = c a * n.factorial := by
      intro a
      by_cases hca : c a = 0
      · have hempty : Finset.univ.filter (fun y : Fin n → Fin m ↦
            empiricalCount (Fin.cons a y : Fin (n + 1) → Fin m) = c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro y _ hcy
          have hval := congrFun hcy a; rw [empiricalCount_cons] at hval; simp at hval; omega
        rw [hempty, Finset.card_empty, hca, zero_mul, zero_mul]
      · let c' : Fin m → ℕ := Function.update c a (c a - 1)
        have hiff : ∀ y : Fin n → Fin m,
            empiricalCount (Fin.cons a y : Fin (n + 1) → Fin m) = c ↔
              empiricalCount y = c' := by
          intro y; constructor <;> intro hy <;> ext s <;> have hys := congrFun hy s
          · rw [empiricalCount_cons] at hys; dsimp [c']
            by_cases hsa : s = a
            · subst hsa; simp [Function.update_self] at hys ⊢; omega
            · simp [Ne.symm hsa, hsa, Function.update_of_ne] at hys ⊢; omega
          · rw [empiricalCount_cons, hys]; dsimp [c']
            by_cases hsa : s = a
            · subst hsa; simp [Function.update_self]; omega
            · simp [Ne.symm hsa, hsa, Function.update_of_ne]
        have hfilter : Finset.univ.filter (fun y : Fin n → Fin m ↦
            empiricalCount (Fin.cons a y : Fin (n + 1) → Fin m) = c) = countClass n c' := by
          ext y; simp only [countClass, Finset.mem_filter, Finset.mem_univ, true_and, hiff y]
        have hsum' : ∑ s : Fin m, c' s = n := sum_update_pred_eq hc (Nat.pos_of_ne_zero hca)
        have hprod' : ∏ s : Fin m, (c s).factorial = c a * ∏ s : Fin m, (c' s).factorial := by
          rw [← Finset.prod_erase_mul Finset.univ (fun s ↦ (c s).factorial) (Finset.mem_univ a),
            ← Finset.prod_erase_mul Finset.univ (fun s ↦ (c' s).factorial) (Finset.mem_univ a)]
          have hcongr : ∏ s ∈ Finset.univ.erase a, (c s).factorial =
              ∏ s ∈ Finset.univ.erase a, (c' s).factorial :=
            Finset.prod_congr rfl (fun s hs ↦ by
              dsimp [c']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)])
          have ha' : c' a = c a - 1 := Function.update_self a (c a - 1) c
          have hfac : (c a).factorial = c a * (c a - 1).factorial := by
            cases h : c a with | zero => omega | succ k => simp [Nat.factorial_succ]
          rw [hcongr, ha', hfac]; ring
        rw [hfilter, hprod', ← mul_assoc, mul_comm (countClass n c').card (c a), mul_assoc,
          card_countClass_mul_prod_factorial c' hsum']
    simp_rw [hterm]; rw [← Finset.sum_mul, hc, Nat.factorial_succ]

/-- For any sequence `x : Fin n → Fin m` of empirical type `π = empiricalType x`, the type class
`typeClass π` satisfies `|T(π)| * ∏_s N(s | x)! = n!`. -/
theorem card_typeClass_mul_prod_factorial {m n : ℕ} [NeZero n] (x : Fin n → Fin m) :
    (typeClass (n := n) (empiricalType x)).card * ∏ s : Fin m, (empiricalCount x s).factorial =
      n.factorial := by
  classical
  have htype : typeClass (n := n) (empiricalType x) = countClass n (empiricalCount x) := by
    ext y
    simp only [mem_typeClass_iff, countClass, Finset.mem_filter, Finset.mem_univ, true_and,
      empiricalType_eq_iff, funext_iff]
  rw [htype]
  exact card_countClass_mul_prod_factorial (empiricalCount x) (sum_empiricalCount x)

/-- The cardinality of the type class `T(π)` of a sequence `x : Fin n → Fin m` equals the
multinomial coefficient `Nat.multinomial Finset.univ (empiricalCount x)`. -/
theorem card_typeClass_eq_multinomial {m n : ℕ} [NeZero n] (x : Fin n → Fin m) :
    (typeClass (n := n) (empiricalType x)).card =
      Nat.multinomial Finset.univ (empiricalCount x) := by
  have h1 := card_typeClass_mul_prod_factorial x
  have h2 := Nat.multinomial_spec Finset.univ (empiricalCount x)
  rw [sum_empiricalCount x, mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_right
    (Finset.prod_pos (fun s _ ↦ Nat.factorial_pos (empiricalCount x s))) (h1.trans h2.symm)

/-- For any sequence `x : Fin n → Fin m` with `empiricalType x = π`, every sequence
`y ∈ typeClass π` has identical product probability `∏_s P_θ(s)^{N(s | x)}`. -/
theorem toReal_pmfPi_eq_of_mem_typeClass {m n : ℕ} [NeZero n] (P : ℝ → PMF (Fin m)) (θ : ℝ)
    {x y : Fin n → Fin m} {π : PMF (Fin m)} (hx : empiricalType x = π)
    (hy : y ∈ typeClass (n := n) π) :
    (PMF.pi (fun _ : Fin n ↦ P θ) y).toReal =
      ∏ s : Fin m, (P θ s).toReal ^ (empiricalCount x s) := by
  rw [mem_typeClass_iff, ← hx, empiricalType_eq_iff] at hy
  rw [toReal_pmfPi_eq_prod_pow_empiricalCount]
  exact Finset.prod_congr rfl (fun s _ ↦ by rw [hy s])

/-- For `x : Fin n → Fin m` with `empiricalType x = π`, the type probability `P_θ^⊗n(T(π))`
equals `|T(π)| * ∏_s P_θ(s)^{N(s | x)}`. -/
theorem typeProb_eq_card_typeClass_mul_prod {m n : ℕ} [NeZero n] (P : ℝ → PMF (Fin m))
    (θ : ℝ) {x : Fin n → Fin m} {π : PMF (Fin m)} (hx : empiricalType x = π) :
    typeProb (n := n) P θ π =
      ((typeClass (n := n) π).card : ℝ) * ∏ s : Fin m, (P θ s).toReal ^ (empiricalCount x s) := by
  rw [typeProb_def,
    Finset.sum_congr rfl (fun y hy ↦ toReal_pmfPi_eq_of_mem_typeClass P θ hx hy),
    Finset.sum_const, nsmul_eq_mul]

/-- Multinomial type probability formula: for `x : Fin n → Fin m` with `empiricalType x = π`,
`P_θ^⊗n(T(π)) = multinomial(N(· | x)) * ∏_s P_θ(s)^{N(s | x)}`. -/
theorem typeProb_eq_multinomial_mul_prod {m n : ℕ} [NeZero n] (P : ℝ → PMF (Fin m))
    (θ : ℝ) {x : Fin n → Fin m} {π : PMF (Fin m)} (hx : empiricalType x = π) :
    typeProb (n := n) P θ π =
      (Nat.multinomial Finset.univ (empiricalCount x) : ℝ) *
        ∏ s : Fin m, (P θ s).toReal ^ (empiricalCount x s) := by
  rw [typeProb_eq_card_typeClass_mul_prod P θ hx, ← hx, card_typeClass_eq_multinomial x]

/-! ### Simplex AM-GM Inequality and Chi-Square Log-Likelihood Bound -/

/-- By the AM-GM inequality, any probability mass function `π : PMF (Fin m)` with `m > 0`
satisfies `∏_i π(i) ≤ m^{-m}`. -/
theorem prod_toReal_pmf_le_inv_pow {m : ℕ} (hm : 0 < m) (π : PMF (Fin m)) :
    ∏ i : Fin m, (π i).toReal ≤ ((m : ℝ) ^ m)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  let w : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w i :=
    fun _ _ ↦ by dsimp [w]; positivity
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin m)), w i = 1 := by dsimp [w]; simp [hm_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun i ↦ (π i).toReal)
    hw_nonneg hw_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
  have hrhs : ∑ i ∈ (Finset.univ : Finset (Fin m)), w i * (π i).toReal = 1 / (m : ℝ) := by
    dsimp [w]; rw [← Finset.mul_sum, PMF.sum_toReal_eq_one π, mul_one]
  have hlhs : ∏ i ∈ (Finset.univ : Finset (Fin m)), (π i).toReal ^ w i =
      (∏ i : Fin m, (π i).toReal) ^ (1 / (m : ℝ)) := by
    dsimp [w]
    rw [← Real.finsetProd_rpow Finset.univ (fun i ↦ (π i).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (1 / (m : ℝ))]
  rw [hrhs, hlhs] at hamgm
  have hprod_nonneg : 0 ≤ ∏ i : Fin m, (π i).toReal :=
    Finset.prod_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nonneg _) hamgm m
  have hcancel : ((∏ i : Fin m, (π i).toReal) ^ (1 / (m : ℝ))) ^ m =
      ∏ i : Fin m, (π i).toReal := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nonneg, one_div_mul_cancel hm_ne,
      Real.rpow_one]
  rwa [hcancel, one_div, inv_pow] at hpow

/-- Triangle and Lipschitz `ℓ₁` bound on `R_I`: if `I = [u, v] ⊆ J` has length `v - u ≤ 1 / √n`
with `v - u ≤ δ₁` (the Lipschitz radius), then for every `θ ∈ [u, v]` and `π ∈ R_I`,
`‖P_θ - π‖₁ ≤ (1 + D) / √n`. -/
theorem pmfL1Dist_le_of_mem_typeRegion {m n : ℕ} [NeZero n] {J : Set ℝ} {D δ₁ u v : ℝ}
    {P : ℝ → PMF (Fin m)} (hI_J : Set.Icc u v ⊆ J)
    (hlip : ∀ θ ∈ J, ∀ θ' ∈ J, |θ - θ'| ≤ δ₁ → pmfL1Dist (P θ) (P θ') ≤ D * |θ - θ'|)
    (hD_nonneg : 0 ≤ D) (hlen : v - u ≤ 1 / Real.sqrt (n : ℝ)) (hδ : v - u ≤ δ₁)
    {θ : ℝ} (hθ : θ ∈ Set.Icc u v) {π : PMF (Fin m)}
    (hπ : π ∈ typeRegion m n P (Set.Icc u v)) :
    pmfL1Dist (P θ) π ≤ (1 + D) / Real.sqrt (n : ℝ) := by
  rcases (mem_typeRegion_iff m n P (Set.Icc u v) π).mp hπ with ⟨_, θ', hθ', hdist'⟩
  have hdiff_le : |θ - θ'| ≤ v - u :=
    abs_le.mpr ⟨by linarith [hθ.1, hθ'.2], by linarith [hθ.2, hθ'.1]⟩
  have hP_lip : pmfL1Dist (P θ) (P θ') ≤ D * (v - u) :=
    (hlip θ (hI_J hθ) θ' (hI_J hθ') (hdiff_le.trans hδ)).trans
      (mul_le_mul_of_nonneg_left hdiff_le hD_nonneg)
  have htri := pmfL1Dist_triangle (P θ) (P θ') π
  have hlen_D := mul_le_mul_of_nonneg_left hlen hD_nonneg
  have hring : D * (1 / Real.sqrt (n : ℝ)) + 1 / Real.sqrt (n : ℝ) =
      (1 + D) / Real.sqrt (n : ℝ) := by ring
  linarith

/-- The `ℓ₂²` distance `∑_i (p(i) - q(i))²` between probability mass functions is bounded above
by `(‖p - q‖₁)²`. -/
theorem sum_sq_sub_le_pmfL1Dist_sq {m : ℕ} (p q : PMF (Fin m)) :
    ∑ i : Fin m, ((p i).toReal - (q i).toReal) ^ 2 ≤ (pmfL1Dist p q) ^ 2 := by
  calc
    ∑ i : Fin m, ((p i).toReal - (q i).toReal) ^ 2
        = ∑ i : Fin m, |(p i).toReal - (q i).toReal| * |(p i).toReal - (q i).toReal| :=
      Finset.sum_congr rfl (fun i _ ↦ by rw [← sq_abs, sq])
    _ ≤ ∑ i : Fin m, |(p i).toReal - (q i).toReal| * pmfL1Dist p q :=
      Finset.sum_le_sum (fun i _ ↦
        mul_le_mul_of_nonneg_left (abs_sub_toReal_le_pmfL1Dist p q i) (abs_nonneg _))
    _ = (pmfL1Dist p q) ^ 2 := by rw [← Finset.sum_mul, ← pmfL1Dist_def, sq]

/-- Chi-square upper bound on the scaled Kullback-Leibler sum: when `p(i) ≥ p₀ > 0`, `π(i) > 0`,
and `‖p - π‖₁ ≤ (1 + D) / √n`, we have `∑_i n π(i) log(π(i) / p(i)) ≤ (1 + D)² / p₀`. -/
theorem sum_mul_log_div_le_sq_div {m n : ℕ} (hn : 0 < n) {p0 D : ℝ} (hp0 : 0 < p0)
    {p π : PMF (Fin m)} (hp_min : ∀ i : Fin m, p0 ≤ (p i).toReal)
    (hπ_pos : ∀ i : Fin m, 0 < (π i).toReal)
    (hdist : pmfL1Dist p π ≤ (1 + D) / Real.sqrt (n : ℝ)) :
    ∑ i : Fin m, (n : ℝ) * (π i).toReal * Real.log ((π i).toReal / (p i).toReal) ≤
      (1 + D) ^ 2 / p0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm : ∀ i : Fin m,
      (n : ℝ) * (π i).toReal * Real.log ((π i).toReal / (p i).toReal) ≤
        (n : ℝ) * ((π i).toReal - (p i).toReal) +
          ((n : ℝ) / p0) * ((p i).toReal - (π i).toReal) ^ 2 := by
    intro i
    have hpi_pos : 0 < (p i).toReal := lt_of_lt_of_le hp0 (hp_min i)
    have hπi_pos : 0 < (π i).toReal := hπ_pos i
    have h1 := Real.log_le_sub_one_of_pos (div_pos hπi_pos hpi_pos)
    have h2 : (π i).toReal / (p i).toReal - 1 = ((π i).toReal - (p i).toReal) / (p i).toReal := by
      field_simp
    have hmul : (n : ℝ) * (π i).toReal * Real.log ((π i).toReal / (p i).toReal) ≤
        (n : ℝ) * (π i).toReal * (((π i).toReal - (p i).toReal) / (p i).toReal) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hid : (n : ℝ) * (π i).toReal * (((π i).toReal - (p i).toReal) / (p i).toReal) =
        (n : ℝ) * ((π i).toReal - (p i).toReal) +
          (n : ℝ) * (((p i).toReal - (π i).toReal) ^ 2 / (p i).toReal) := by
      field_simp; ring
    have hdiv : ((p i).toReal - (π i).toReal) ^ 2 / (p i).toReal ≤
        ((p i).toReal - (π i).toReal) ^ 2 / p0 :=
      div_le_div_of_nonneg_left (sq_nonneg _) hp0 (hp_min i)
    have hmul2 := mul_le_mul_of_nonneg_left hdiv (le_of_lt hn_pos)
    have hring : (n : ℝ) * (((p i).toReal - (π i).toReal) ^ 2 / p0) =
        ((n : ℝ) / p0) * ((p i).toReal - (π i).toReal) ^ 2 := by ring
    linarith
  have hsum_diff : ∑ i : Fin m, (n : ℝ) * ((π i).toReal - (p i).toReal) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one π,
      PMF.sum_toReal_eq_one p, sub_self, mul_zero]
  have hsq_dist : (pmfL1Dist p π) ^ 2 ≤ ((1 + D) / Real.sqrt (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (pmfL1Dist_nonneg p π) hdist 2
  calc
    ∑ i : Fin m, (n : ℝ) * (π i).toReal * Real.log ((π i).toReal / (p i).toReal)
        ≤ ∑ i : Fin m, ((n : ℝ) * ((π i).toReal - (p i).toReal) +
            ((n : ℝ) / p0) * ((p i).toReal - (π i).toReal) ^ 2) :=
      Finset.sum_le_sum (fun i _ ↦ hterm i)
    _ = ((n : ℝ) / p0) * ∑ i : Fin m, ((p i).toReal - (π i).toReal) ^ 2 := by
      rw [Finset.sum_add_distrib, hsum_diff, zero_add, ← Finset.mul_sum]
    _ ≤ ((n : ℝ) / p0) * ((1 + D) / Real.sqrt (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left ((sum_sq_sub_le_pmfL1Dist_sq p π).trans hsq_dist) (by positivity)
    _ = (1 + D) ^ 2 / p0 := by rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)]; field_simp

/-! ### Lemma 1, Part 2: Uniform Type Probability Lower Bound on `R_I` -/

private theorem le_sqrt_of_ceil_sq_add_one_le {B : ℝ} {n : ℕ} (hB : 0 ≤ B)
    (hn : ⌈B ^ 2⌉₊ + 1 ≤ n) : B ≤ Real.sqrt (n : ℝ) := by
  have h1 : B ^ 2 ≤ (⌈B ^ 2⌉₊ : ℝ) := Nat.le_ceil (B ^ 2)
  have h2 : (⌈B ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_succ ⌈B ^ 2⌉₊).trans hn
  rw [← Real.sqrt_sq hB]; exact Real.sqrt_le_sqrt (h1.trans h2)

/-- For every positive natural number `n`, `√n / n = 1 / √n`. -/
theorem sqrt_div_self_eq_one_div_sqrt {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n : ℝ) / (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_sq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
    (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
  conv_lhs => arg 2; rw [hn_sq]
  field_simp

private theorem sqrt_pow_eq_rpow_half (m : ℕ) :
    Real.sqrt ((m : ℝ) ^ m) = (m : ℝ) ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 1; ring

private theorem sqrt_two_pi_pow_sub_one {m : ℕ} (hm : 0 < m) :
    (Real.sqrt (2 * Real.pi)) ^ (m - 1) = (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) := by
  have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos, hm1]
  congr 1; ring

private theorem prod_sqrt_toReal_le_inv_rpow_half {m : ℕ} (hm : 0 < m) (π : PMF (Fin m)) :
    ∏ i : Fin m, Real.sqrt (π i).toReal ≤ ((m : ℝ) ^ ((m : ℝ) / 2))⁻¹ := by
  have hprod : ∏ i : Fin m, Real.sqrt (π i).toReal = Real.sqrt (∏ i : Fin m, (π i).toReal) := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [← Real.finsetProd_rpow Finset.univ (fun i ↦ (π i).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (1 / 2 : ℝ)]
  rw [hprod, ← sqrt_pow_eq_rpow_half m, ← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt (prod_toReal_pmf_le_inv_pow hm π)

private theorem prod_pow_le_exp_mul_prod_pow {m n : ℕ} {p π : PMF (Fin m)} {c : Fin m → ℕ}
    {B : ℝ} (hc : ∀ i : Fin m, (c i : ℝ) = (n : ℝ) * (π i).toReal)
    (hp : ∀ i : Fin m, 0 < (p i).toReal) (hπ : ∀ i : Fin m, 0 < (π i).toReal)
    (hkl : ∑ i : Fin m, (n : ℝ) * (π i).toReal * Real.log ((π i).toReal / (p i).toReal) ≤ B) :
    ∏ i : Fin m, (π i).toReal ^ (c i) ≤ Real.exp B * ∏ i : Fin m, (p i).toReal ^ (c i) := by
  have hsplit : ∏ i : Fin m, (π i).toReal ^ (c i) =
      (∏ i : Fin m, ((π i).toReal / (p i).toReal) ^ (c i)) *
        ∏ i : Fin m, (p i).toReal ^ (c i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ ↦ by rw [← mul_pow, div_mul_cancel₀ _ (ne_of_gt (hp i))])
  have hexp : ∏ i : Fin m, ((π i).toReal / (p i).toReal) ^ (c i) =
      Real.exp (∑ i : Fin m, (n : ℝ) * (π i).toReal * Real.log ((π i).toReal / (p i).toReal)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun i _ ↦ by
      rw [← hc i, Real.exp_nat_mul, Real.exp_log (div_pos (hπ i) (hp i))])
  rw [hsplit, hexp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hkl)
    (Finset.prod_nonneg (fun i _ ↦ pow_nonneg (le_of_lt (hp i)) _))

private theorem typeProb_ge_exp_half_mul_pMin_of_counts {m n : ℕ} [NeZero n] (hm : 0 < m)
    {P : ℝ → PMF (Fin m)} {θ' D p0 : ℝ} {x : Fin n → Fin m} {π : PMF (Fin m)}
    (hx : empiricalType x = π) (hc1 : ∀ i : Fin m, 1 ≤ empiricalCount x i)
    (hsum12 : ∑ i : Fin m, 1 / (12 * (empiricalCount x i : ℝ)) ≤ 1 / 2)
    (hp_pos : ∀ i : Fin m, 0 < (P θ' i).toReal)
    (hkl : ∑ i : Fin m, (n : ℝ) * (π i).toReal * Real.log ((π i).toReal / (P θ' i).toReal) ≤
      (1 + D) ^ 2 / p0) :
    Real.exp (1 / 2) * pMin m n D p0 ≤ typeProb (n := n) P θ' π := by
  let c : Fin m → ℕ := empiricalCount x
  have hn_pos_nat : 0 < n := NeZero.pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc_eq : ∀ i : Fin m, (c i : ℝ) = (n : ℝ) * (π i).toReal := fun i ↦ by
    dsimp [c]; rw [← hx, mul_toReal_empiricalType_eq x i]
  have hπ_pos : ∀ i : Fin m, 0 < (π i).toReal := fun i ↦ by
    have hci_pos : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (hc1 i)
    exact pos_of_mul_pos_right (by linarith [hc_eq i]) (le_of_lt hn_pos)
  have hfac_eq : typeProb (n := n) P θ' π * (∏ i : Fin m, ((c i).factorial : ℝ)) =
      (n.factorial : ℝ) * ∏ i : Fin m, (P θ' i).toReal ^ (c i) := by
    rw [typeProb_eq_card_typeClass_mul_prod P θ' hx]
    have hcard : ((typeClass (n := n) π).card : ℝ) * (∏ i : Fin m, ((c i).factorial : ℝ)) =
        (n.factorial : ℝ) := by
      rw [← hx]; exact_mod_cast card_typeClass_mul_prod_factorial x
    linear_combination (∏ i : Fin m, (P θ' i).toReal ^ (c i)) * hcard
  have hterm_ub : ∀ i : Fin m, ((c i).factorial : ℝ) ≤
      Real.exp (1 / (12 * (c i : ℝ))) *
        (Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.sqrt (π i).toReal) *
        (((n : ℝ) / Real.exp 1) ^ (c i) * (π i).toReal ^ (c i)) := by
    intro i
    have hst : ((c i).factorial : ℝ) ≤
        Real.exp (1 / (12 * (c i : ℝ))) * Real.sqrt (2 * Real.pi * (c i : ℝ)) *
          ((c i : ℝ) / Real.exp 1) ^ (c i) := by
      have := le_of_lt (Real.factorial_lt_stirling_robbins (hc1 i))
      linarith [show Real.sqrt (2 * Real.pi * (c i : ℝ)) * ((c i : ℝ) / Real.exp 1) ^ (c i) *
          Real.exp (1 / (12 * (c i : ℝ))) =
          Real.exp (1 / (12 * (c i : ℝ))) * Real.sqrt (2 * Real.pi * (c i : ℝ)) *
            ((c i : ℝ) / Real.exp 1) ^ (c i) by ring]
    have hsqrt : Real.sqrt (2 * Real.pi * (c i : ℝ)) =
        Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.sqrt (π i).toReal := by
      rw [hc_eq i, ← mul_assoc, Real.sqrt_mul (by positivity)]
    have hpow : ((c i : ℝ) / Real.exp 1) ^ (c i) =
        ((n : ℝ) / Real.exp 1) ^ (c i) * (π i).toReal ^ (c i) := by
      rw [hc_eq i, mul_div_right_comm, mul_pow]
    rwa [hsqrt, hpow] at hst
  have hprod_ub1 : ∏ i : Fin m, ((c i).factorial : ℝ) ≤
      Real.exp (∑ i : Fin m, 1 / (12 * (c i : ℝ))) *
        ((Real.sqrt (2 * Real.pi * (n : ℝ))) ^ m * ∏ i : Fin m, Real.sqrt (π i).toReal) *
        (((n : ℝ) / Real.exp 1) ^ n * ∏ i : Fin m, (π i).toReal ^ (c i)) := by
    refine (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin m)))
      (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hterm_ub i)).trans (le_of_eq ?_)
    simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    dsimp [c]; rw [sum_empiricalCount x]
  have hsqrt_pow_m : (Real.sqrt (2 * Real.pi * (n : ℝ))) ^ m =
      Real.sqrt (2 * Real.pi * (n : ℝ)) *
        ((2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (Real.sqrt (n : ℝ)) ^ (m - 1)) := by
    have hm_split : m = 1 + (m - 1) := (Nat.add_sub_of_le hm).symm
    conv_lhs => rw [hm_split, pow_add, pow_one]
    congr 1; rw [Real.sqrt_mul (by positivity), mul_pow, sqrt_two_pi_pow_sub_one hm]
  have hexp_le : Real.exp (∑ i : Fin m, 1 / (12 * (c i : ℝ))) ≤ Real.exp (1 / 2) :=
    Real.exp_le_exp.mpr hsum12
  have hsqrt_π_le : ∏ i : Fin m, Real.sqrt (π i).toReal ≤ ((m : ℝ) ^ ((m : ℝ) / 2))⁻¹ :=
    prod_sqrt_toReal_le_inv_rpow_half hm π
  have hpow_π_le : ∏ i : Fin m, (π i).toReal ^ (c i) ≤
      Real.exp ((1 + D) ^ 2 / p0) * ∏ i : Fin m, (P θ' i).toReal ^ (c i) :=
    prod_pow_le_exp_mul_prod_pow hc_eq hp_pos hπ_pos hkl
  have hstirl_lb : Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≤
      (n.factorial : ℝ) := by
    have hrobb := le_of_lt (Real.stirling_robbins_lt_factorial hn_pos_nat)
    have hexp1 : (1 : ℝ) ≤ Real.exp (1 / (12 * (n : ℝ) + 1)) := Real.one_le_exp (by positivity)
    have hbase : 0 ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
      positivity
    nlinarith
  set A : ℝ := Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
    ∏ i : Fin m, (P θ' i).toReal ^ (c i)
  have hA_le_rhs : A ≤ (n.factorial : ℝ) * ∏ i : Fin m, (P θ' i).toReal ^ (c i) :=
    mul_le_mul_of_nonneg_right hstirl_lb
      (Finset.prod_nonneg (fun i _ ↦ pow_nonneg (le_of_lt (hp_pos i)) _))
  have hprod_ub2 : ∏ i : Fin m, ((c i).factorial : ℝ) ≤
      Real.exp (1 / 2) *
        ((Real.sqrt (2 * Real.pi * (n : ℝ))) ^ m * ((m : ℝ) ^ ((m : ℝ) / 2))⁻¹) *
        (((n : ℝ) / Real.exp 1) ^ n *
          (Real.exp ((1 + D) ^ 2 / p0) * ∏ i : Fin m, (P θ' i).toReal ^ (c i))) := by
    have hsqrt_prod_nonneg : 0 ≤ ∏ i : Fin m, Real.sqrt (π i).toReal :=
      Finset.prod_nonneg (fun i _ ↦ Real.sqrt_nonneg _)
    have hpow_prod_nonneg : 0 ≤ ∏ i : Fin m, (π i).toReal ^ (c i) :=
      Finset.prod_nonneg (fun i _ ↦ pow_nonneg (le_of_lt (hπ_pos i)) _)
    refine hprod_ub1.trans (mul_le_mul
      (mul_le_mul hexp_le (mul_le_mul_of_nonneg_left hsqrt_π_le (by positivity))
        (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left hpow_π_le (by positivity))
      (by positivity) (by positivity))
  have hprod_ub3 :
      (Real.exp (1 / 2) * pMin m n D p0) * ∏ i : Fin m, ((c i).factorial : ℝ) ≤ A := by
    have hinv : (Real.exp (1 / 2) * pMin m n D p0) *
        (Real.exp (1 / 2) *
          ((Real.sqrt (2 * Real.pi * (n : ℝ))) ^ m * ((m : ℝ) ^ ((m : ℝ) / 2))⁻¹) *
          (((n : ℝ) / Real.exp 1) ^ n *
            (Real.exp ((1 + D) ^ 2 / p0) * ∏ i : Fin m, (P θ' i).toReal ^ (c i)))) = A := by
      rw [pMin_def, cLemma1_def, hsqrt_pow_m]
      have hexp_cancel : Real.exp (-(1 + D) ^ 2 / p0 - 1) * Real.exp (1 / 2) *
          Real.exp (1 / 2) * Real.exp ((1 + D) ^ 2 / p0) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        have hzero : (-(1 + D) ^ 2 / p0 - 1) + (1 / 2) + (1 / 2) + ((1 + D) ^ 2 / p0) = 0 := by
          ring
        rw [hzero, Real.exp_zero]
      have hm_cancel : (m : ℝ) ^ ((m : ℝ) / 2) * ((m : ℝ) ^ ((m : ℝ) / 2))⁻¹ = 1 :=
        mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hm_pos _))
      have hpi_ne : (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
      have hsqrtn_ne : (Real.sqrt (n : ℝ)) ^ (m - 1) ≠ 0 := by positivity
      calc
        Real.exp (1 / 2) *
            (Real.exp (-(1 + D) ^ 2 / p0 - 1) * (m : ℝ) ^ ((m : ℝ) / 2) *
              (1 / (2 * Real.pi) ^ (((m : ℝ) - 1) / 2)) / (Real.sqrt (n : ℝ)) ^ (m - 1)) *
            (Real.exp (1 / 2) *
              (Real.sqrt (2 * Real.pi * (n : ℝ)) *
                ((2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (Real.sqrt (n : ℝ)) ^ (m - 1)) *
                ((m : ℝ) ^ ((m : ℝ) / 2))⁻¹) *
              (((n : ℝ) / Real.exp 1) ^ n *
                (Real.exp ((1 + D) ^ 2 / p0) * ∏ i : Fin m, (P θ' i).toReal ^ (c i))))
            = (Real.exp (-(1 + D) ^ 2 / p0 - 1) * Real.exp (1 / 2) *
                Real.exp (1 / 2) * Real.exp ((1 + D) ^ 2 / p0)) *
              ((m : ℝ) ^ ((m : ℝ) / 2) * ((m : ℝ) ^ ((m : ℝ) / 2))⁻¹) *
              (((2 * Real.pi) ^ (((m : ℝ) - 1) / 2) / (2 * Real.pi) ^ (((m : ℝ) - 1) / 2)) *
                ((Real.sqrt (n : ℝ)) ^ (m - 1) / (Real.sqrt (n : ℝ)) ^ (m - 1))) *
              (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
                ∏ i : Fin m, (P θ' i).toReal ^ (c i)) := by ring
        _ = A := by
          dsimp [A]; rw [hexp_cancel, hm_cancel, div_self hpi_ne, div_self hsqrtn_ne]; ring
    have hpmin_pos : 0 ≤ Real.exp (1 / 2) * pMin m n D p0 :=
      le_of_lt (mul_pos (Real.exp_pos _) (pMin_pos hm hn_pos_nat D p0))
    exact (mul_le_mul_of_nonneg_left hprod_ub2 hpmin_pos).trans (le_of_eq hinv)
  have hfac_pos : 0 < ∏ i : Fin m, ((c i).factorial : ℝ) :=
    Finset.prod_pos (fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (c i)))
  refine le_of_mul_le_mul_right ?_ hfac_pos
  rw [hfac_eq]; exact hprod_ub3.trans hA_le_rhs

/-- Uniform lower bound on type probabilities over `R_I` with exponential slack `e^{1/2}`:
under `HasAssumption1`, for all sufficiently large `n`, any subinterval `[u, v] ⊆ (a_I, b_I)` of
length `v - u = 1 / √n`, any `θ' ∈ [u, v]`, and any `π ∈ R_{[u, v]}`,
`e^{1/2} P_min ≤ P_{θ'}^⊗n(T(π))`. -/
theorem lemma1_part2_exp_half {m : ℕ} {J : Set ℝ} {a b D aI bI : ℝ} {P : ℝ → PMF (Fin m)}
    (hA1 : HasAssumption1 m J a b P D aI bI) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ) [NeZero n], N₀ ≤ n → ∀ u v : ℝ,
      Set.Icc u v ⊆ Set.Ioo aI bI →
      v - u = 1 / Real.sqrt (n : ℝ) →
      ∀ θ' ∈ Set.Icc u v, ∀ π ∈ typeRegion m n P (Set.Icc u v),
        Real.exp (1 / 2) * pMin m n D (minProbOn P (Set.Ioo aI bI)) ≤
          typeProb (n := n) P θ' π := by
  rcases hA1.exists_lipschitz with ⟨δ₁, hδ₁_pos, hlip⟩
  set p0 : ℝ := minProbOn P (Set.Ioo aI bI)
  have hp0_pos : 0 < p0 := hA1.hp0_pos
  set B : ℝ := max 2 (max (1 / δ₁) (max (2 / p0) ((m : ℝ) / 6)))
  have hB_ge_two : 2 ≤ B := le_max_left _ _
  have hB_ge_δ : 1 / δ₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB_ge_p0 : 2 / p0 ≤ B :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hB_ge_m : (m : ℝ) / 6 ≤ B :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨⌈B ^ 2⌉₊ + 1, by omega, fun n _ hn u v hI hlen θ' hθ' π hπ ↦ ?_⟩
  have hn_pos_nat : 0 < n := NeZero.pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hB_le_sqrt : B ≤ Real.sqrt (n : ℝ) := le_sqrt_of_ceil_sq_add_one_le (by linarith) hn
  have hlen_le_δ : v - u ≤ δ₁ := by
    rw [hlen, div_le_iff₀ hsqrt_pos]
    nlinarith [(div_le_iff₀ hδ₁_pos).mp hB_ge_δ, hB_le_sqrt, hδ₁_pos]
  have hdist_θ' : pmfL1Dist (P θ') π ≤ (1 + D) / Real.sqrt (n : ℝ) :=
    pmfL1Dist_le_of_mem_typeRegion (hI.trans hA1.hI_sub) hlip (le_of_lt hA1.hD_pos)
      (le_of_eq hlen) hlen_le_δ hθ' hπ
  rcases (mem_typeRegion_iff m n P (Set.Icc u v) π).mp hπ with ⟨hπ_nTypes, θ₁, hθ₁, hdist₁⟩
  rcases (mem_nTypes_iff m n π).mp hπ_nTypes with ⟨x, hx⟩
  have hc_ge : ∀ i : Fin m, Real.sqrt (n : ℝ) ≤ (empiricalCount x i : ℝ) := by
    intro i
    have hp0_le : p0 ≤ (P θ₁ i).toReal := minProbOn_le_apply P (hI hθ₁) i
    have habs : |(P θ₁ i).toReal - (π i).toReal| ≤ 1 / Real.sqrt (n : ℝ) :=
      (abs_sub_toReal_le_pmfL1Dist (P θ₁) π i).trans hdist₁
    have hπ_ge : p0 - 1 / Real.sqrt (n : ℝ) ≤ (π i).toReal := by linarith [(abs_le.mp habs).2]
    have hcount_eq : (empiricalCount x i : ℝ) = (n : ℝ) * (π i).toReal := by
      rw [← hx, mul_toReal_empiricalType_eq x i]
    have hmul_ge : (n : ℝ) * (p0 - 1 / Real.sqrt (n : ℝ)) ≤ (empiricalCount x i : ℝ) := by
      rw [hcount_eq]; exact mul_le_mul_of_nonneg_left hπ_ge (le_of_lt hn_pos)
    have hn_eq_sq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
    have hsqrt_p0 : 2 ≤ Real.sqrt (n : ℝ) * p0 := by
      nlinarith [(div_le_iff₀ hp0_pos).mp hB_ge_p0, hB_le_sqrt, hp0_pos]
    have hsimp : (n : ℝ) * (p0 - 1 / Real.sqrt (n : ℝ)) =
        Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * p0 - 1) := by
      conv_lhs => arg 1; rw [hn_eq_sq]
      field_simp [ne_of_gt hsqrt_pos]
    nlinarith [hmul_ge, hsimp, hsqrt_p0, hsqrt_pos]
  have hc1 : ∀ i : Fin m, 1 ≤ empiricalCount x i := fun i ↦ by
    have h1 : (1 : ℝ) ≤ (empiricalCount x i : ℝ) := by linarith [hB_ge_two, hB_le_sqrt, hc_ge i]
    exact_mod_cast h1
  have hsum12 : ∑ i : Fin m, 1 / (12 * (empiricalCount x i : ℝ)) ≤ 1 / 2 := by
    calc
      ∑ i : Fin m, 1 / (12 * (empiricalCount x i : ℝ))
          ≤ ∑ _i : Fin m, 1 / (12 * Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum (fun i _ ↦ one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (hc_ge i) (by norm_num)))
      _ = (m : ℝ) / (12 * Real.sqrt (n : ℝ)) := by simp [div_eq_mul_inv]
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [hB_ge_m, hB_le_sqrt]
  have hp_min : ∀ i : Fin m, p0 ≤ (P θ' i).toReal := fun i ↦ minProbOn_le_apply P (hI hθ') i
  have hp_pos : ∀ i : Fin m, 0 < (P θ' i).toReal := fun i ↦ lt_of_lt_of_le hp0_pos (hp_min i)
  have hπ_pos : ∀ i : Fin m, 0 < (π i).toReal := fun i ↦ by
    have hci_pos : (0 : ℝ) < (empiricalCount x i : ℝ) := Nat.cast_pos.mpr (hc1 i)
    have hcount_eq : (empiricalCount x i : ℝ) = (n : ℝ) * (π i).toReal := by
      rw [← hx, mul_toReal_empiricalType_eq x i]
    exact pos_of_mul_pos_right (by linarith) (le_of_lt hn_pos)
  have hkl : ∑ i : Fin m, (n : ℝ) * (π i).toReal * Real.log ((π i).toReal / (P θ' i).toReal) ≤
      (1 + D) ^ 2 / p0 :=
    sum_mul_log_div_le_sq_div hn_pos_nat hp0_pos hp_min hπ_pos hdist_θ'
  exact typeProb_ge_exp_half_mul_pMin_of_counts hA1.hm hx hc1 hsum12 hp_pos hkl

/-- Lemma 1, Part 2: under `HasAssumption1`, for all sufficiently large `n`, any subinterval
`[u, v] ⊆ (a_I, b_I)` of length `v - u = 1 / √n`, any `θ' ∈ [u, v]`, and any `π ∈ R_{[u, v]}`,
`P_min = C / √n^{m-1} ≤ P_{θ'}^⊗n(T(π))`. -/
theorem lemma1_part2 {m : ℕ} {J : Set ℝ} {a b D aI bI : ℝ} {P : ℝ → PMF (Fin m)}
    (hA1 : HasAssumption1 m J a b P D aI bI) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ) [NeZero n], N₀ ≤ n → ∀ u v : ℝ,
      Set.Icc u v ⊆ Set.Ioo aI bI →
      v - u = 1 / Real.sqrt (n : ℝ) →
      ∀ θ' ∈ Set.Icc u v, ∀ π ∈ typeRegion m n P (Set.Icc u v),
        pMin m n D (minProbOn P (Set.Ioo aI bI)) ≤ typeProb (n := n) P θ' π := by
  rcases lemma1_part2_exp_half hA1 with ⟨N₀, hN₀_one, hN₀⟩
  refine ⟨N₀, hN₀_one, fun n _ hn u v hI hlen θ' hθ' π hπ ↦ ?_⟩
  have hn_pos : 0 < n := NeZero.pos n
  have hle := hN₀ n hn u v hI hlen θ' hθ' π hπ
  have hpmin_pos : 0 ≤ pMin m n D (minProbOn P (Set.Ioo aI bI)) :=
    le_of_lt (pMin_pos hA1.hm hn_pos D _)
  have hexp_ge_one : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
  nlinarith

end Papers.arxiv_2610_11960
