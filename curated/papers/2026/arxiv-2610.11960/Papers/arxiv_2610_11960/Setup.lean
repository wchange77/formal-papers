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

public import Papers.arxiv_2610_11960.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Parametric Families and Baseline Minimax Risk Bounds

This module constructs the canonical Bernoulli and trinomial benchmark parametric families on
`PMF (Fin 2)` and `PMF (Fin 3)`, verifies Assumptions 1 and 2 for both families, and proves the
helper-only and data-only baseline minimax risk bounds from Mathis Wetterwald, Ofer Shayevitz,
and Michèle Wigger, "Estimation with Quantized Parameter Side-Information" (`arXiv:2610.11960v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.11960».bernoulliPMF`: canonical Bernoulli-`θ` family on `PMF (Fin 2)`
  (clamped outside `[0, 1]`), with `HasAssumption1` (`D = 2`) and `HasAssumption2` (`F = 2`).
* `Papers.«arxiv-2610.11960».fig2PMF`: trinomial benchmark family `P_θ = (θ, θ - θ², (1 - θ)²)`
  on `PMF (Fin 3)` (clamped outside `[0, 1]`), with `HasAssumption1` (`D = 4`) and
  `HasAssumption2` (`F = 1`).
* `Papers.«arxiv-2610.11960».uniformHelper`, `Papers.«arxiv-2610.11960».uniformMidpointEstimator`,
  `Papers.«arxiv-2610.11960».minimaxRisk_le_helper_only_div_four`,
  `Papers.«arxiv-2610.11960».minimaxRisk_le_helper_only`: helper-only uniform quantization
  achieving minimax quadratic risk `≤ (b - a)² / (4 k²) ≤ (b - a)² / k²`.
* `Papers.«arxiv-2610.11960».quadraticRisk_bernoulliPMF_empiricalType`,
  `Papers.«arxiv-2610.11960».minimaxRisk_bernoulliPMF_le_data_only_div_four`,
  `Papers.«arxiv-2610.11960».minimaxRisk_bernoulliPMF_le_data_only`: data-only empirical-mean
  estimation for the Bernoulli family achieving minimax quadratic risk `≤ 1 / (4 n) ≤ 1 / n`.

## Source correspondence

* Section II, Remark 1 (`final_version.tex:210-214`): helper-only uniform quantization `O(1 / k²)`
  bound and data-only `O(1 / n)` sample-mean bound.
* Section III-A, Figure 2 caption (`final_version.tex:256`) and binary `ℓ₁` model: Bernoulli-`θ`
  and trinomial `P_θ = (θ, θ - θ², (1 - θ)²)` benchmark families satisfying Assumptions 1 and 2.
-/

public section

namespace Papers.arxiv_2610_11960

open InformationTheory PaperLib.InformationTheory

/-! ### Bernoulli-`θ` Benchmark Family -/

/-- Canonical Bernoulli-`θ` distribution on `Fin 2`, clamping `θ` into `[0, 1]` via
`p = max 0 (min 1 θ)` so that `bernoulliPMF θ : PMF (Fin 2)` is defined for every `θ : ℝ` and
matches `(1 - θ, θ)` on `[0, 1]`. -/
noncomputable def bernoulliPMF (θ : ℝ) : PMF (Fin 2) :=
  let p := max 0 (min 1 θ)
  PMF.ofFintype
    (fun x : Fin 2 ↦
      match x with
      | ⟨0, _⟩ => ENNReal.ofReal (1 - p)
      | ⟨1, _⟩ => ENNReal.ofReal p)
    (by
      rw [Fin.sum_univ_two]
      have hp0 : 0 ≤ p := le_max_left _ _
      have hp1 : p ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
      simp)

private theorem clamp01_eq_self {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    max 0 (min 1 θ) = θ := by
  rw [min_eq_right hθ.2, max_eq_right hθ.1]

/-- For `θ ∈ [0, 1]`, `bernoulliPMF θ` assigns probability `1 - θ` to symbol `0`. -/
theorem toReal_bernoulliPMF_zero {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliPMF θ 0).toReal = 1 - θ := by
  change (ENNReal.ofReal (1 - max 0 (min 1 θ))).toReal = 1 - θ
  rw [clamp01_eq_self hθ, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ.2)]

/-- For `θ ∈ [0, 1]`, `bernoulliPMF θ` assigns probability `θ` to symbol `1`. -/
theorem toReal_bernoulliPMF_one {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliPMF θ 1).toReal = θ := by
  change (ENNReal.ofReal (max 0 (min 1 θ))).toReal = θ
  rw [clamp01_eq_self hθ, ENNReal.toReal_ofReal hθ.1]

/-- The `ℓ₁` distance between `bernoulliPMF θ` and `bernoulliPMF θ'` on `[0, 1]` equals
`2 * |θ - θ'|`. -/
theorem pmfL1Dist_bernoulliPMF {θ θ' : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hθ' : θ' ∈ Set.Icc (0 : ℝ) 1) :
    pmfL1Dist (bernoulliPMF θ) (bernoulliPMF θ') = 2 * |θ - θ'| := by
  rw [pmfL1Dist_fin_two_eq_two_mul_abs, toReal_bernoulliPMF_one hθ, toReal_bernoulliPMF_one hθ']

/-- On `(1 / 4, 3 / 4)`, every entry of `bernoulliPMF θ` is at least `1 / 4`. -/
theorem minProbOn_bernoulliPMF_ge :
    (1 / 4 : ℝ) ≤ minProbOn bernoulliPMF (Set.Ioo (1 / 4) (3 / 4)) := by
  rw [minProbOn_def]
  have hne : {q : ℝ | ∃ θ ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4),
      ∃ x : Fin 2, (bernoulliPMF θ x).toReal = q}.Nonempty :=
    ⟨1 / 2, 1 / 2, ⟨by norm_num, by norm_num⟩, 1,
      toReal_bernoulliPMF_one ⟨by norm_num, by norm_num⟩⟩
  refine le_csInf hne ?_
  rintro q ⟨θ, hθ, x, rfl⟩
  have hθ01 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  fin_cases x
  · change (1 / 4 : ℝ) ≤ (bernoulliPMF θ 0).toReal
    rw [toReal_bernoulliPMF_zero hθ01]; linarith [hθ.2]
  · change (1 / 4 : ℝ) ≤ (bernoulliPMF θ 1).toReal
    rw [toReal_bernoulliPMF_one hθ01]; linarith [hθ.1]

/-- The canonical Bernoulli-`θ` family on `[0, 1]` satisfies `HasAssumption1` with Lipschitz
constant `D = 2` and interior subinterval `(1 / 4, 3 / 4)`. -/
theorem hasAssumption1_bernoulliPMF :
    HasAssumption1 2 (Set.Icc (0 : ℝ) 1) 0 1 bernoulliPMF 2 (1 / 4) (3 / 4) where
  hJ_oo := Set.Ioo_subset_Icc_self
  hJ_cc := Set.Subset.rfl
  hm := by decide
  hD_pos := by norm_num
  exists_lipschitz := ⟨1, by norm_num, fun _ hθ _ hθ' _ ↦ (pmfL1Dist_bernoulliPMF hθ hθ').le⟩
  hI_lt := by norm_num
  hI_sub := fun _ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  hp0_pos := lt_of_lt_of_le (by norm_num) minProbOn_bernoulliPMF_ge

/-- The canonical Bernoulli-`θ` family on `[0, 1]` satisfies `HasAssumption2` with lower Lipschitz
constant `F = 2`. -/
theorem hasAssumption2_bernoulliPMF :
    HasAssumption2 2 (Set.Icc (0 : ℝ) 1) bernoulliPMF 2 where
  hF_pos := by norm_num
  exists_lower_lipschitz := ⟨1, by norm_num, fun _ hθ _ hθ' _ ↦ (pmfL1Dist_bernoulliPMF hθ hθ').ge⟩

/-! ### Trinomial Benchmark Family -/

/-- Trinomial benchmark family `P_θ = (θ, θ - θ², (1 - θ)²)` on `Fin 3`, clamping `θ` into `[0, 1]`
via `p = max 0 (min 1 θ)` so that `fig2PMF θ : PMF (Fin 3)` is defined for every `θ : ℝ`. -/
noncomputable def fig2PMF (θ : ℝ) : PMF (Fin 3) :=
  let p := max 0 (min 1 θ)
  PMF.ofFintype
    (fun x : Fin 3 ↦
      match x with
      | ⟨0, _⟩ => ENNReal.ofReal p
      | ⟨1, _⟩ => ENNReal.ofReal (p - p ^ 2)
      | ⟨2, _⟩ => ENNReal.ofReal ((1 - p) ^ 2))
    (by
      rw [Fin.sum_univ_three]
      have hp0 : 0 ≤ p := le_max_left _ _
      have hp1 : p ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hmid : 0 ≤ p - p ^ 2 := by nlinarith
      rw [← ENNReal.ofReal_add hp0 hmid,
        ← ENNReal.ofReal_add (add_nonneg hp0 hmid) (sq_nonneg (1 - p))]
      rw [show p + (p - p ^ 2) + (1 - p) ^ 2 = 1 by ring, ENNReal.ofReal_one])

/-- For `θ ∈ [0, 1]`, `fig2PMF θ` assigns probability `θ` to symbol `0`. -/
theorem toReal_fig2PMF_zero {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (fig2PMF θ 0).toReal = θ := by
  change (ENNReal.ofReal (max 0 (min 1 θ))).toReal = θ
  rw [clamp01_eq_self hθ, ENNReal.toReal_ofReal hθ.1]

/-- For `θ ∈ [0, 1]`, `fig2PMF θ` assigns probability `θ - θ²` to symbol `1`. -/
theorem toReal_fig2PMF_one {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (fig2PMF θ 1).toReal = θ - θ ^ 2 := by
  change (ENNReal.ofReal (max 0 (min 1 θ) - (max 0 (min 1 θ)) ^ 2)).toReal = θ - θ ^ 2
  rw [clamp01_eq_self hθ, ENNReal.toReal_ofReal (by nlinarith [hθ.1, hθ.2])]

/-- For `θ ∈ [0, 1]`, `fig2PMF θ` assigns probability `(1 - θ)²` to symbol `2`. -/
theorem toReal_fig2PMF_two {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (fig2PMF θ 2).toReal = (1 - θ) ^ 2 := by
  change (ENNReal.ofReal ((1 - max 0 (min 1 θ)) ^ 2)).toReal = (1 - θ) ^ 2
  rw [clamp01_eq_self hθ, ENNReal.toReal_ofReal (sq_nonneg (1 - θ))]

/-- Upper `ℓ₁`-Lipschitz bound `‖fig2PMF θ - fig2PMF θ'‖₁ ≤ 4 |θ - θ'|` on `[0, 1]`. -/
theorem pmfL1Dist_fig2PMF_le {θ θ' : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hθ' : θ' ∈ Set.Icc (0 : ℝ) 1) :
    pmfL1Dist (fig2PMF θ) (fig2PMF θ') ≤ 4 * |θ - θ'| := by
  rw [pmfL1Dist_def, Fin.sum_univ_three, toReal_fig2PMF_zero hθ, toReal_fig2PMF_zero hθ',
    toReal_fig2PMF_one hθ, toReal_fig2PMF_one hθ', toReal_fig2PMF_two hθ, toReal_fig2PMF_two hθ']
  have h1 : (θ - θ ^ 2) - (θ' - θ' ^ 2) = (θ - θ') * (1 - (θ + θ')) := by ring
  have h2 : (1 - θ) ^ 2 - (1 - θ') ^ 2 = (θ - θ') * ((θ + θ') - 2) := by ring
  rw [h1, h2, abs_mul, abs_mul]
  have habs1 : |1 - (θ + θ')| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hθ.2, hθ'.2], by linarith [hθ.1, hθ'.1]⟩
  have habs2 : |(θ + θ') - 2| ≤ 2 :=
    abs_le.mpr ⟨by linarith [hθ.1, hθ'.1], by linarith [hθ.2, hθ'.2]⟩
  have hm1 := mul_le_mul_of_nonneg_left habs1 (abs_nonneg (θ - θ'))
  have hm2 := mul_le_mul_of_nonneg_left habs2 (abs_nonneg (θ - θ'))
  linarith

/-- Lower `ℓ₁`-Lipschitz bound `|θ - θ'| ≤ ‖fig2PMF θ - fig2PMF θ'‖₁` on `[0, 1]`. -/
theorem pmfL1Dist_fig2PMF_ge {θ θ' : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hθ' : θ' ∈ Set.Icc (0 : ℝ) 1) :
    |θ - θ'| ≤ pmfL1Dist (fig2PMF θ) (fig2PMF θ') := by
  have h := abs_sub_toReal_le_pmfL1Dist (fig2PMF θ) (fig2PMF θ') 0
  rwa [toReal_fig2PMF_zero hθ, toReal_fig2PMF_zero hθ'] at h

/-- On `(1 / 4, 3 / 4)`, every entry of `fig2PMF θ` is at least `1 / 16`. -/
theorem minProbOn_fig2PMF_ge :
    (1 / 16 : ℝ) ≤ minProbOn fig2PMF (Set.Ioo (1 / 4) (3 / 4)) := by
  rw [minProbOn_def]
  have hne : {q : ℝ | ∃ θ ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4),
      ∃ x : Fin 3, (fig2PMF θ x).toReal = q}.Nonempty :=
    ⟨1 / 2, 1 / 2, ⟨by norm_num, by norm_num⟩, 0,
      toReal_fig2PMF_zero ⟨by norm_num, by norm_num⟩⟩
  refine le_csInf hne ?_
  rintro q ⟨θ, hθ, x, rfl⟩
  have hθ01 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  fin_cases x
  · change (1 / 16 : ℝ) ≤ (fig2PMF θ 0).toReal
    rw [toReal_fig2PMF_zero hθ01]; linarith [hθ.1]
  · change (1 / 16 : ℝ) ≤ (fig2PMF θ 1).toReal
    rw [toReal_fig2PMF_one hθ01]
    have hsq : (θ - 1 / 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    linarith
  · change (1 / 16 : ℝ) ≤ (fig2PMF θ 2).toReal
    rw [toReal_fig2PMF_two hθ01]
    nlinarith [hθ.2]

/-- The trinomial family `fig2PMF` on `[0, 1]` satisfies `HasAssumption1` with Lipschitz constant
`D = 4` and interior subinterval `(1 / 4, 3 / 4)`. -/
theorem hasAssumption1_fig2PMF :
    HasAssumption1 3 (Set.Icc (0 : ℝ) 1) 0 1 fig2PMF 4 (1 / 4) (3 / 4) where
  hJ_oo := Set.Ioo_subset_Icc_self
  hJ_cc := Set.Subset.rfl
  hm := by decide
  hD_pos := by norm_num
  exists_lipschitz := ⟨1, by norm_num, fun θ hθ θ' hθ' _ ↦ pmfL1Dist_fig2PMF_le hθ hθ'⟩
  hI_lt := by norm_num
  hI_sub := fun _ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  hp0_pos := lt_of_lt_of_le (by norm_num) minProbOn_fig2PMF_ge

/-- The trinomial family `fig2PMF` on `[0, 1]` satisfies `HasAssumption2` with lower Lipschitz
constant `F = 1`. -/
theorem hasAssumption2_fig2PMF :
    HasAssumption2 3 (Set.Icc (0 : ℝ) 1) fig2PMF 1 where
  hF_pos := by norm_num
  exists_lower_lipschitz := ⟨1, by norm_num, fun θ hθ θ' hθ' _ ↦ by
    simpa using pmfL1Dist_fig2PMF_ge hθ hθ'⟩

/-! ### Baseline Minimax Risk Bounds (Helper-Only and Data-Only Strategies) -/

/-- Helper-only uniform quantizer partitioning `[a, b]` into `k` equal subintervals of length
`(b - a) / k`. -/
noncomputable def uniformHelper (a b : ℝ) (k : ℕ) (hk : 0 < k) (θ : ℝ) : Fin k :=
  ⟨min (k - 1) ⌊(θ - a) * (k : ℝ) / (b - a)⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hk Nat.one_pos)⟩

/-- Helper-only midpoint estimator returning the midpoint of the `j`-th uniform subinterval of
`[a, b]`, ignoring the sample sequence `x`. -/
noncomputable def uniformMidpointEstimator {m n : ℕ} (a b : ℝ) (k : ℕ) (j : Fin k)
    (_x : Fin n → Fin m) : ℝ :=
  a + ((j.1 : ℝ) + 1 / 2) * ((b - a) / (k : ℝ))

/-- The midpoint of the subinterval selected by `uniformHelper` approximates every `θ ∈ [a, b]`
within `(b - a) / (2 * k)`. -/
theorem abs_sub_uniformMidpointEstimator_le {m n k : ℕ} {a b : ℝ} (hab : a ≤ b) (hk : 0 < k)
    {θ : ℝ} (hθ : θ ∈ Set.Icc a b) (x : Fin n → Fin m) :
    |θ - uniformMidpointEstimator a b k (uniformHelper a b k hk θ) x| ≤
      (b - a) / (2 * (k : ℝ)) := by
  dsimp [uniformMidpointEstimator, uniformHelper]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hlt : a < b
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    set t : ℝ := (θ - a) * (k : ℝ) / (b - a)
    have ht_nonneg : 0 ≤ t := by
      dsimp [t]; have := sub_nonneg.mpr hθ.1; positivity
    have ht_le : t ≤ (k : ℝ) := by
      dsimp [t]; rw [div_le_iff₀ hba_pos]; nlinarith [hθ.2]
    set j : ℕ := min (k - 1) ⌊t⌋₊
    have hj_le_t : (j : ℝ) ≤ t :=
      (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le ht_nonneg)
    have ht_le_j1 : t ≤ (j : ℝ) + 1 := by
      by_cases hcase : ⌊t⌋₊ ≤ k - 1
      · rw [show j = ⌊t⌋₊ from Nat.min_eq_right hcase]
        exact le_of_lt (Nat.lt_floor_add_one t)
      · push Not at hcase
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
        rw [show j = k - 1 from Nat.min_eq_left (le_of_lt hcase), hcast]
        exact ht_le
    have hθ_eq : θ = a + t * ((b - a) / (k : ℝ)) := by
      dsimp [t]; field_simp [ne_of_gt hk_pos, ne_of_gt hba_pos]; ring
    have hdiff : θ - (a + ((j : ℝ) + 1 / 2) * ((b - a) / (k : ℝ))) =
        (t - ((j : ℝ) + 1 / 2)) * ((b - a) / (k : ℝ)) := by
      nth_rw 1 [hθ_eq]; ring
    change |θ - (a + ((j : ℝ) + 1 / 2) * ((b - a) / (k : ℝ)))| ≤ (b - a) / (2 * (k : ℝ))
    rw [hdiff, abs_mul, abs_of_pos (div_pos hba_pos hk_pos)]
    have habs_t : |t - ((j : ℝ) + 1 / 2)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |t - ((j : ℝ) + 1 / 2)| * ((b - a) / (k : ℝ))
          ≤ (1 / 2) * ((b - a) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right habs_t (le_of_lt (div_pos hba_pos hk_pos))
      _ = (b - a) / (2 * (k : ℝ)) := by ring
  · have hab_eq : a = b := le_antisymm hab (not_lt.mp hlt)
    have hθ_eq : θ = a := le_antisymm (hθ.2.trans hab_eq.symm.le) hθ.1
    simp [hab_eq, hθ_eq]

/-- Ignoring the observed samples `X^n`, uniform quantization of `[a, b]` into `k` subintervals
achieves minimax quadratic risk at most `(b - a)² / (4 k²)`. -/
theorem minimaxRisk_le_helper_only_div_four {m : ℕ} {J : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ_ne : J.Nonempty) (hJ_cc : J ⊆ Set.Icc a b) (P : ℝ → PMF (Fin m)) (n : ℕ) {k : ℕ}
    (hk : 0 < k) :
    minimaxRisk J P n k ≤ (b - a) ^ 2 / (4 * (k : ℝ) ^ 2) := by
  refine minimaxRisk_le_of_scheme hJ_ne hJ_cc P (uniformHelper a b k hk)
    (uniformMidpointEstimator a b k) (fun θ hθ ↦ ?_)
  rw [quadraticRisk_def]
  have hbound : ∀ x : Fin n → Fin m,
      (θ - uniformMidpointEstimator a b k (uniformHelper a b k hk θ) x) ^ 2 ≤
        (b - a) ^ 2 / (4 * (k : ℝ) ^ 2) := fun x ↦ by
    have habs := abs_sub_uniformMidpointEstimator_le hab hk (hJ_cc hθ) x
    have hpos : 0 ≤ (b - a) / (2 * (k : ℝ)) := by have := sub_nonneg.mpr hab; positivity
    have hsq := sq_le_sq.mpr (by rwa [abs_of_nonneg hpos] :
      |θ - uniformMidpointEstimator a b k (uniformHelper a b k hk θ) x| ≤
        |(b - a) / (2 * (k : ℝ))|)
    calc
      (θ - uniformMidpointEstimator a b k (uniformHelper a b k hk θ) x) ^ 2
          ≤ ((b - a) / (2 * (k : ℝ))) ^ 2 := hsq
      _ = (b - a) ^ 2 / (4 * (k : ℝ) ^ 2) := by ring
  calc
    ∑ x : Fin n → Fin m, (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal *
        (θ - uniformMidpointEstimator a b k (uniformHelper a b k hk θ) x) ^ 2
        ≤ ∑ x : Fin n → Fin m,
            (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal * ((b - a) ^ 2 / (4 * (k : ℝ) ^ 2)) :=
      Finset.sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_left (hbound x) ENNReal.toReal_nonneg)
    _ = (∑ x : Fin n → Fin m, (PMF.pi (fun _ : Fin n ↦ P θ) x).toReal) *
          ((b - a) ^ 2 / (4 * (k : ℝ) ^ 2)) := (Finset.sum_mul ..).symm
    _ = (b - a) ^ 2 / (4 * (k : ℝ) ^ 2) := by rw [sum_toReal_pmfPi_eq_one, one_mul]

/-- Ignoring the observed samples `X^n`, uniform quantization of `[a, b]` into `k` subintervals
achieves minimax quadratic risk at most `(b - a)² / k²`. -/
theorem minimaxRisk_le_helper_only {m : ℕ} {J : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ_ne : J.Nonempty) (hJ_cc : J ⊆ Set.Icc a b) (P : ℝ → PMF (Fin m)) (n : ℕ) {k : ℕ}
    (hk : 0 < k) :
    minimaxRisk J P n k ≤ (b - a) ^ 2 / (k : ℝ) ^ 2 := by
  refine (minimaxRisk_le_helper_only_div_four hab hJ_ne hJ_cc P n hk).trans ?_
  have h1 : (b - a) ^ 2 / (4 * (k : ℝ) ^ 2) = ((b - a) ^ 2 / (k : ℝ) ^ 2) / 4 := by ring
  have hpos : 0 ≤ (b - a) ^ 2 / (k : ℝ) ^ 2 := by positivity
  linarith

private theorem empiricalCount_cons_one {n : ℕ} (a : Fin 2) (y : Fin n → Fin 2) :
    (empiricalCount (Fin.cons a y : Fin (n + 1) → Fin 2) 1 : ℝ) =
      (if a = 1 then (1 : ℝ) else 0) + (empiricalCount y 1 : ℝ) := by
  rw [empiricalCount_def, empiricalCount_def]
  let z : Fin (n + 1) → Fin 2 := Fin.cons a y
  have hcard : (Finset.univ.filter (fun t : Fin (n + 1) ↦ z t = 1)).card =
      (if a = 1 then 1 else 0) + (Finset.univ.filter (fun t : Fin n ↦ y t = 1)).card := by
    rw [Fin.card_filter_univ_succ' (fun t : Fin (n + 1) ↦ z t = 1)]
    dsimp [z]
    by_cases ha : a = 1 <;> simp [ha]
  exact_mod_cast hcard

private theorem toReal_pmfPi_cons {m n : ℕ} (p : PMF (Fin m)) (a : Fin m) (y : Fin n → Fin m) :
    (PMF.pi (fun _ : Fin (n + 1) ↦ p) (Fin.cons a y : Fin (n + 1) → Fin m)).toReal =
      (p a).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal := by
  rw [toReal_pmfPi_apply, toReal_pmfPi_apply, Fin.prod_univ_succ]; rfl

private theorem sum_bernoulliPMF_centered_eq_zero {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ n : ℕ, ∑ x : Fin n → Fin 2, (PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) x).toReal *
      ((empiricalCount x 1 : ℝ) - (n : ℝ) * θ) = 0
  | 0 => by simp [empiricalCount_def]
  | n + 1 => by
    have heq := (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)).sum_comp
      (fun x : Fin (n + 1) → Fin 2 ↦
        (PMF.pi (fun _ : Fin (n + 1) ↦ bernoulliPMF θ) x).toReal *
          ((empiricalCount x 1 : ℝ) - ((n + 1 : ℕ) : ℝ) * θ))
    rw [← heq, Fintype.sum_prod_type]
    have hstep : ∀ a : Fin 2,
        ∑ y : Fin n → Fin 2, (PMF.pi (fun _ : Fin (n + 1) ↦ bernoulliPMF θ)
            (Fin.cons a y : Fin (n + 1) → Fin 2)).toReal *
            ((empiricalCount (Fin.cons a y : Fin (n + 1) → Fin 2) 1 : ℝ) -
              ((n + 1 : ℕ) : ℝ) * θ) =
        (bernoulliPMF θ a).toReal * ((if a = 1 then (1 : ℝ) else 0) - θ) *
          (∑ y : Fin n → Fin 2, (PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) y).toReal) +
        (bernoulliPMF θ a).toReal * (∑ y : Fin n → Fin 2,
            (PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) y).toReal *
              ((empiricalCount y 1 : ℝ) - (n : ℝ) * θ)) := fun a ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      rw [toReal_pmfPi_cons, empiricalCount_cons_one a y, Nat.cast_add, Nat.cast_one]; ring
    simp_rw [Fin.consEquiv_apply, hstep, sum_toReal_pmfPi_eq_one,
      sum_bernoulliPMF_centered_eq_zero hθ n, mul_zero, add_zero, Fin.sum_univ_two,
      toReal_bernoulliPMF_zero hθ, toReal_bernoulliPMF_one hθ]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [h01]; ring

private theorem sum_bernoulliPMF_centered_sq {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ n : ℕ, ∑ x : Fin n → Fin 2, (PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) x).toReal *
      ((empiricalCount x 1 : ℝ) - (n : ℝ) * θ) ^ 2 = (n : ℝ) * θ * (1 - θ)
  | 0 => by simp [empiricalCount_def]
  | n + 1 => by
    have heq := (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)).sum_comp
      (fun x : Fin (n + 1) → Fin 2 ↦
        (PMF.pi (fun _ : Fin (n + 1) ↦ bernoulliPMF θ) x).toReal *
          ((empiricalCount x 1 : ℝ) - ((n + 1 : ℕ) : ℝ) * θ) ^ 2)
    rw [← heq, Fintype.sum_prod_type]
    have hstep : ∀ a : Fin 2,
        ∑ y : Fin n → Fin 2, (PMF.pi (fun _ : Fin (n + 1) ↦ bernoulliPMF θ)
            (Fin.cons a y : Fin (n + 1) → Fin 2)).toReal *
            ((empiricalCount (Fin.cons a y : Fin (n + 1) → Fin 2) 1 : ℝ) -
              ((n + 1 : ℕ) : ℝ) * θ) ^ 2 =
        (bernoulliPMF θ a).toReal * ((if a = 1 then (1 : ℝ) else 0) - θ) ^ 2 *
          (∑ y : Fin n → Fin 2, (PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) y).toReal) +
        2 * (bernoulliPMF θ a).toReal * ((if a = 1 then (1 : ℝ) else 0) - θ) *
          (∑ y : Fin n → Fin 2, (PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) y).toReal *
              ((empiricalCount y 1 : ℝ) - (n : ℝ) * θ)) +
        (bernoulliPMF θ a).toReal * (∑ y : Fin n → Fin 2,
            (PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) y).toReal *
              ((empiricalCount y 1 : ℝ) - (n : ℝ) * θ) ^ 2) := fun a ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      rw [toReal_pmfPi_cons, empiricalCount_cons_one a y, Nat.cast_add, Nat.cast_one]; ring
    simp_rw [Fin.consEquiv_apply, hstep, sum_toReal_pmfPi_eq_one,
      sum_bernoulliPMF_centered_eq_zero hθ n, sum_bernoulliPMF_centered_sq hθ n,
      Fin.sum_univ_two, toReal_bernoulliPMF_zero hθ, toReal_bernoulliPMF_one hθ]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [h01, Nat.cast_add, Nat.cast_one]; ring

/-- The quadratic risk of the data-only empirical-mean estimator `φ(M, X^n) = π_{X^n}(1)` for the
Bernoulli-`θ` family equals `θ (1 - θ) / n`. -/
theorem quadraticRisk_bernoulliPMF_empiricalType {n k : ℕ} [NeZero n] (g : ℝ → Fin k)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    quadraticRisk bernoulliPMF g (fun _ (x : Fin n → Fin 2) ↦ (empiricalType x 1).toReal) θ =
      θ * (1 - θ) / (n : ℝ) := by
  rw [quadraticRisk_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hterm : ∀ x : Fin n → Fin 2,
      (PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) x).toReal *
          (θ - (empiricalType x 1).toReal) ^ 2 =
        ((PMF.pi (fun _ : Fin n ↦ bernoulliPMF θ) x).toReal *
          ((empiricalCount x 1 : ℝ) - (n : ℝ) * θ) ^ 2) * ((n : ℝ) ^ 2)⁻¹ := fun x ↦ by
    rw [toReal_empiricalType_apply]; field_simp; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, sum_bernoulliPMF_centered_sq hθ n]
  field_simp

/-- Ignoring the helper information `M`, the sample-mean estimator `π_{X^n}(1)` for the
Bernoulli-`θ` family on `[0, 1]` achieves minimax quadratic risk at most `1 / (4 n)`. -/
theorem minimaxRisk_bernoulliPMF_le_data_only_div_four {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    minimaxRisk (Set.Icc (0 : ℝ) 1) bernoulliPMF n k ≤ 1 / (4 * (n : ℝ)) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let g₀ : ℝ → Fin k := fun _ ↦ ⟨0, hk⟩
  refine minimaxRisk_le_of_scheme (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    Set.Subset.rfl bernoulliPMF g₀
    (fun _ (x : Fin n → Fin 2) ↦ (empiricalType x 1).toReal) (fun θ hθ ↦ ?_)
  rw [quadraticRisk_bernoulliPMF_empiricalType g₀ hθ]
  have hquad : θ * (1 - θ) ≤ 1 / 4 := by have := sq_nonneg (θ - 1 / 2); linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    θ * (1 - θ) / (n : ℝ) ≤ (1 / 4) / (n : ℝ) := div_le_div_of_nonneg_right hquad hn_pos.le
    _ = 1 / (4 * (n : ℝ)) := by ring

/-- Ignoring the helper information `M`, the sample-mean estimator `π_{X^n}(1)` for the
Bernoulli-`θ` family on `[0, 1]` achieves minimax quadratic risk at most `1 / n`. -/
theorem minimaxRisk_bernoulliPMF_le_data_only {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    minimaxRisk (Set.Icc (0 : ℝ) 1) bernoulliPMF n k ≤ 1 / (n : ℝ) := by
  refine (minimaxRisk_bernoulliPMF_le_data_only_div_four hn hk).trans ?_
  have h1 : (1 : ℝ) / (4 * (n : ℝ)) = (1 / (n : ℝ)) / 4 := by ring
  have hpos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  linarith

end Papers.arxiv_2610_11960
