module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kapil Vaidya, Eric Knorr, Tim Kraska,
   Michael Mitzenmacher, "Partitioned Learned Bloom Filter", arXiv:2006.03176,
   https://arxiv.org/abs/2006.03176. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_03176.FilterModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal False Positive Rates for Fixed Thresholds (Algorithm 1)

This module formalizes Appendix B (`main.tex:608–678`) of Vaidya, Knorr, Kraska, and
Mitzenmacher, *Partitioned Learned Bloom Filters* (`arXiv:2006.03176`):

- Exact formalization of Algorithm 1 (`OptimalFPR`, `appendix:alg:fpr_optimal`, `main.tex:646–675`),
  which iteratively caps regions whose relaxed FPR exceeds `1` and rescales the remaining regions
  to satisfy `∑_i h_i f_i = F`.
- Exact termination proof within at most `k` iterations (no early cutoff) and strict monotonicity
  of the scaling multiplier `α` across iterations.
- Water-filling / KKT characterization: the output `f* = optimalFPR g h F` satisfies
  `f*_i = min 1 (α * (g_i / h_i))` for a strictly positive multiplier `α > 0`, with
  `overallFPR h f* = F` and `0 < f*_i ≤ 1`.
- Global optimality and uniqueness of `optimalFPR g h F` for the constrained fixed-threshold
  optimization problem Eq. `appendix:eq:fpr_optimal` (`main.tex:614–627`), together with the
  strong Lagrangian inequality used in the global optimality analysis of Algorithm 3.

## Main definitions

- `optimalFPRStep`: one iteration of the `while` loop of Algorithm 1 (`main.tex:653–667`).
- `optimalFPRLoop`: fuel-bounded iteration of `optimalFPRStep`.
- `optimalFPR`: Algorithm 1 (`OptimalFPR`, `main.tex:646–675`).

## Main results

- `optimalFPR_spec`: Algorithm 1 terminates at a water-filling vector
  `f*_i = min 1 (α * (g_i / h_i))` with `α > 0`, `0 < f*_i ≤ 1`, and `overallFPR h f* = F`.
- `optimalFPR_feasible`: `optimalFPR g h F` satisfies `IsGeneralFeasible h F`.
- `waterfilling_lagrangian_le`: strong Lagrangian inequality for arbitrary `f ∈ (0, 1]^k`.
- `backupSpace_optimalFPR_le`, `backupSpace_optimalFPR_eq_iff`: exact global optimality and
  uniqueness of Algorithm 1 for Eq. `appendix:eq:fpr_optimal`.
- `optimalFPR_mono_of_ratio_le`: monotonicity of `optimalFPR` in the likelihood ratio `g_i / h_i`.
-/

public section

namespace Papers.arxiv_2006_03176

open scoped BigOperators

/-! ### Algorithm 1 (`appendix:alg:fpr_optimal`, `main.tex:646–675`) -/

/-- One iteration of the `while` loop of Algorithm 1 (`main.tex:653–667`):
cap all entries `f i > 1` to `1`, sum key and non-key densities over capped regions `f' i = 1`,
and update uncapped entries `f' i < 1` to `g i * (F - H_sum) / (h i * (1 - G_sum))`. -/
noncomputable def optimalFPRStep {k : ℕ} (g h : Fin k → ℝ) (F : ℝ) (f : Fin k → ℝ) :
    Fin k → ℝ := by
  classical
  let fCap : Fin k → ℝ := fun i ↦ if 1 < f i then 1 else f i
  let G_sum : ℝ := ∑ i ∈ Finset.univ.filter (fun j : Fin k ↦ fCap j = 1), g i
  let H_sum : ℝ := ∑ i ∈ Finset.univ.filter (fun j : Fin k ↦ fCap j = 1), h i
  exact fun i ↦
    if fCap i < 1 then g i * (F - H_sum) / (h i * (1 - G_sum)) else fCap i

/-- Bounded iteration of the `while` loop of Algorithm 1 (`main.tex:652–673`). -/
noncomputable def optimalFPRLoop {k : ℕ} :
    ℕ → (Fin k → ℝ) → (Fin k → ℝ) → ℝ → (Fin k → ℝ) → (Fin k → ℝ)
  | 0, _, _, _, f => f
  | fuel + 1, g, h, F, f => by
    classical
    exact if ∃ i : Fin k, 1 < f i then
      optimalFPRLoop fuel g h F (optimalFPRStep g h F f)
    else
      f

/-- Algorithm 1 (`OptimalFPR`, `appendix:alg:fpr_optimal`, `main.tex:646–675`):
computes the optimal constrained false positive rates for fixed region densities `g, h` and
target overall FPR `F`. -/
noncomputable def optimalFPR {k : ℕ} (g h : Fin k → ℝ) (F : ℝ) : Fin k → ℝ :=
  optimalFPRLoop k g h F (fun i ↦ g i * F / h i)

/-! ### Loop Invariant, Termination, and Water-Filling Characterization -/

private def OptimalFPRInv {k : ℕ} (g h : Fin k → ℝ) (F : ℝ) (f : Fin k → ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧
    (∀ i, f i = 1 → 1 ≤ α * (g i / h i)) ∧
    (∀ i, f i ≠ 1 → f i = α * (g i / h i)) ∧
    overallFPR h f = F

private theorem optimalFPRInv_init {k : ℕ} {g h : Fin k → ℝ} {F : ℝ}
    (hF : 0 < F) (hh : ∀ i, 0 < h i) (hsumg : ∑ i : Fin k, g i = 1) :
    OptimalFPRInv g h F (fun i ↦ g i * F / h i) := by
  refine ⟨F, hF, fun i hi ↦ ?_, fun i _ ↦ by ring, ?_⟩
  · have : F * (g i / h i) = g i * F / h i := by ring
    linarith
  · rw [overallFPR_eq_sum]
    have hterm : ∀ i : Fin k, h i * (g i * F / h i) = F * g i := fun i ↦ by
      have hhi_ne : h i ≠ 0 := ne_of_gt (hh i)
      field_simp
    simp_rw [hterm, ← Finset.mul_sum, hsumg, mul_one]

private theorem optimalFPRStep_preserves {k : ℕ} {g h f : Fin k → ℝ} {F : ℝ}
    (hF1 : F ≤ 1) (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1)
    (hinv : OptimalFPRInv g h F f) (hgt : ∃ i : Fin k, 1 < f i) :
    OptimalFPRInv g h F (optimalFPRStep g h F f) ∧
      ∀ i : Fin k, f i = 1 ∨ 1 < f i → optimalFPRStep g h F f i = 1 := by
  classical
  obtain ⟨α, hα_pos, hcap_ge, huncap_eq, hbudget⟩ := hinv
  obtain ⟨i₀, hi₀⟩ := hgt
  let fCap : Fin k → ℝ := fun i ↦ if 1 < f i then 1 else f i
  let A : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ fCap j = 1
  let U : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ ¬ fCap j = 1
  let G_sum : ℝ := ∑ i ∈ A, g i
  let H_sum : ℝ := ∑ i ∈ A, h i
  have hA_iff : ∀ i : Fin k, i ∈ A ↔ 1 ≤ f i := by
    intro i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, fCap]
    split_ifs with hlt
    · exact ⟨fun _ ↦ le_of_lt hlt, fun _ ↦ rfl⟩
    · constructor
      · intro heq; linarith
      · intro hle; linarith
  have hU_iff : ∀ i : Fin k, i ∈ U ↔ f i < 1 := by
    intro i
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hA_iff i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this
    rw [this, not_le]
  have hfCap_lt_iff : ∀ i : Fin k, fCap i < 1 ↔ i ∈ U := by
    intro i
    rw [hU_iff]
    simp only [fCap]
    split_ifs with hlt
    · constructor <;> intro h <;> linarith
    · rfl
  have hstep_eq : ∀ i : Fin k, optimalFPRStep g h F f i =
      if i ∈ U then g i * (F - H_sum) / (h i * (1 - G_sum)) else 1 := by
    intro i
    unfold optimalFPRStep
    dsimp only
    by_cases hiU : i ∈ U
    · have hlt : fCap i < 1 := (hfCap_lt_iff i).mpr hiU
      simp only [fCap, A, G_sum, H_sum] at hlt ⊢
      simp only [hiU, hlt, ↓reduceIte]
    · have hnotlt : ¬ fCap i < 1 := fun h ↦ hiU ((hfCap_lt_iff i).mp h)
      have hiA : i ∈ A := by
        rw [hA_iff]
        have := (hU_iff i).not.mp hiU
        linarith
      have hfCap1 : fCap i = 1 := (Finset.mem_filter.mp hiA).2
      simp only [fCap, A, G_sum, H_sum] at hfCap1 ⊢
      simp only [hiU, hfCap1, lt_self_iff_false, ↓reduceIte]
  have hG_compl : ∑ i ∈ U, g i = 1 - G_sum := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ fCap j = 1) g
    linarith [hsplit, hsumg]
  have hH_compl : ∑ i ∈ U, h i = 1 - H_sum := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ fCap j = 1) h
    linarith [hsplit, hsumh]
  have hF_split : F = (∑ i ∈ A, h i * f i) + ∑ i ∈ U, h i * f i := by
    rw [← hbudget, overallFPR_eq_sum]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin k ↦ fCap j = 1) (fun i ↦ h i * f i)).symm
  have hU_sum : ∑ i ∈ U, h i * f i = α * (1 - G_sum) := by
    rw [← hG_compl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : f i < 1 := (hU_iff i).mp hi
    rw [huncap_eq i (ne_of_lt hlt)]
    have hhi_ne : h i ≠ 0 := ne_of_gt (hh i)
    field_simp
  have hA_strict : H_sum < ∑ i ∈ A, h i * f i := by
    have hi₀A : i₀ ∈ A := (hA_iff i₀).mpr (le_of_lt hi₀)
    refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀A, ?_⟩
    · have hle : 1 ≤ f i := (hA_iff i).mp hi
      have := mul_le_mul_of_nonneg_left hle (le_of_lt (hh i))
      linarith
    · have := mul_lt_mul_of_pos_left hi₀ (hh i₀)
      linarith
  have hU_nonempty : U.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hH1 : H_sum = 1 := by
      have : ∑ i ∈ U, h i = 0 := by rw [hEmpty, Finset.sum_empty]
      linarith
    have hU0 : ∑ i ∈ U, h i * f i = 0 := by rw [hEmpty, Finset.sum_empty]
    linarith
  have h1mG_pos : 0 < 1 - G_sum := by
    rw [← hG_compl]
    exact Finset.sum_pos (fun i _ ↦ hg i) hU_nonempty
  have hFmH_gt : α * (1 - G_sum) < F - H_sum := by linarith
  let α' : ℝ := (F - H_sum) / (1 - G_sum)
  have hα_lt : α < α' := (lt_div_iff₀ h1mG_pos).mpr hFmH_gt
  have hα'_pos : 0 < α' := lt_trans hα_pos hα_lt
  have hA_ratio_ge : ∀ i ∈ A, 1 ≤ α * (g i / h i) := by
    intro i hi
    have hle : 1 ≤ f i := (hA_iff i).mp hi
    by_cases h1 : f i = 1
    · exact hcap_ge i h1
    · rw [← huncap_eq i h1]
      exact hle
  have hU_step_eq : ∀ i ∈ U, optimalFPRStep g h F f i = α' * (g i / h i) := by
    intro i hi
    rw [hstep_eq i]
    simp only [hi, ↓reduceIte]
    dsimp only [α']
    have hhi_ne : h i ≠ 0 := ne_of_gt (hh i)
    have h1mG_ne : 1 - G_sum ≠ 0 := ne_of_gt h1mG_pos
    field_simp
  refine ⟨⟨α', hα'_pos, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi1
    by_cases hiU : i ∈ U
    · rw [← hU_step_eq i hiU, hi1]
    · have hiA : i ∈ A := by
        rw [hA_iff]
        have := (hU_iff i).not.mp hiU
        linarith
      have h1 := hA_ratio_ge i hiA
      have hpos : 0 < g i / h i := div_pos (hg i) (hh i)
      nlinarith
  · intro i hine
    by_cases hiU : i ∈ U
    · exact hU_step_eq i hiU
    · exfalso
      have h1 : optimalFPRStep g h F f i = 1 := by
        rw [hstep_eq i]
        simp only [hiU, ↓reduceIte]
      exact hine h1
  · rw [overallFPR_eq_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ fCap j = 1)]
    have hpartA : ∑ i ∈ A, h i * optimalFPRStep g h F f i = H_sum := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnotU : i ∉ U := by
        rw [hU_iff, not_lt]
        exact (hA_iff i).mp hi
      rw [hstep_eq i]
      simp only [hnotU, ↓reduceIte, mul_one]
    have hpartU : ∑ i ∈ U, h i * optimalFPRStep g h F f i = F - H_sum := by
      have hterm : ∀ i ∈ U, h i * optimalFPRStep g h F f i = α' * g i := fun i hi ↦ by
        rw [hU_step_eq i hi]
        have hhi_ne : h i ≠ 0 := ne_of_gt (hh i)
        field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hG_compl]
      dsimp only [α']
      have h1mG_ne : 1 - G_sum ≠ 0 := ne_of_gt h1mG_pos
      field_simp
    change (∑ i ∈ A, h i * optimalFPRStep g h F f i) +
      (∑ i ∈ U, h i * optimalFPRStep g h F f i) = F
    linarith
  · intro i hi
    have hnotU : i ∉ U := by
      rw [hU_iff, not_lt]
      rcases hi with h1 | hgt'
      · exact le_of_eq h1.symm
      · exact le_of_lt hgt'
    rw [hstep_eq i]
    simp only [hnotU, ↓reduceIte]

private theorem optimalFPRLoop_spec {k : ℕ} {g h : Fin k → ℝ} {F : ℝ}
    (hF1 : F ≤ 1) (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1) :
    ∀ (fuel : ℕ) (f : Fin k → ℝ),
      OptimalFPRInv g h F f →
      (Finset.univ.filter fun i : Fin k ↦ f i ≠ 1).card ≤ fuel →
      OptimalFPRInv g h F (optimalFPRLoop fuel g h F f) ∧
        ∀ i : Fin k, optimalFPRLoop fuel g h F f i ≤ 1
  | 0, f, hinv, hcard => by
    unfold optimalFPRLoop
    have hEmpty : Finset.univ.filter (fun i : Fin k ↦ f i ≠ 1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨hinv, fun i ↦ ?_⟩
    by_contra hgt
    have hmem : i ∈ Finset.univ.filter (fun j : Fin k ↦ f j ≠ 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    rw [hEmpty] at hmem
    exact Finset.notMem_empty i hmem
  | fuel + 1, f, hinv, hcard => by
    classical
    unfold optimalFPRLoop
    by_cases hgt : ∃ i : Fin k, 1 < f i
    · simp only [hgt, ↓reduceIte]
      obtain ⟨hinv', hfix⟩ := optimalFPRStep_preserves hF1 hg hh hsumg hsumh hinv hgt
      obtain ⟨i₀, hi₀⟩ := hgt
      have hssub :
          (Finset.univ.filter fun j : Fin k ↦ optimalFPRStep g h F f j ≠ 1) ⊂
          (Finset.univ.filter fun j : Fin k ↦ f j ≠ 1) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨i₀, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ne_of_gt hi₀
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            exact hfix i₀ (Or.inr hi₀)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          intro h1
          exact hj (hfix j (Or.inl h1))
      have hlt : (Finset.univ.filter fun j : Fin k ↦ optimalFPRStep g h F f j ≠ 1).card <
          (Finset.univ.filter fun j : Fin k ↦ f j ≠ 1).card := Finset.card_lt_card hssub
      exact optimalFPRLoop_spec hF1 hg hh hsumg hsumh fuel (optimalFPRStep g h F f) hinv'
        (by omega)
    · simp only [hgt, ↓reduceIte]
      refine ⟨hinv, fun i ↦ ?_⟩
      by_contra hlt
      exact hgt ⟨i, lt_of_not_ge hlt⟩

/-- Water-filling / KKT specification of Algorithm 1 (`OptimalFPR`, `main.tex:633–675`):
for positive region distributions `g, h` summing to `1` and target FPR `0 < F ≤ 1`,
`optimalFPR g h F` terminates at a unique water-filling vector `f*_i = min 1 (α * (g_i / h_i))`
with `α > 0`, `0 < f*_i ≤ 1`, and `overallFPR h f* = F`. -/
theorem optimalFPR_spec {k : ℕ} {g h : Fin k → ℝ} {F : ℝ}
    (hF0 : 0 < F) (hF1 : F ≤ 1) (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1) :
    ∃ α : ℝ, 0 < α ∧
      (∀ i : Fin k, optimalFPR g h F i = min 1 (α * (g i / h i))) ∧
      (∀ i : Fin k, 0 < optimalFPR g h F i ∧ optimalFPR g h F i ≤ 1) ∧
      overallFPR h (optimalFPR g h F) = F := by
  have hinit := optimalFPRInv_init hF0 hh hsumg
  have hcard : (Finset.univ.filter fun i : Fin k ↦ g i * F / h i ≠ 1).card ≤ k := by
    calc
      (Finset.univ.filter fun i : Fin k ↦ g i * F / h i ≠ 1).card ≤
          (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := Fintype.card_fin k
  obtain ⟨⟨α, hα_pos, hcap_ge, huncap_eq, hbudget⟩, hle1⟩ :=
    optimalFPRLoop_spec hF1 hg hh hsumg hsumh k (fun i ↦ g i * F / h i) hinit hcard
  change ∀ i : Fin k, optimalFPR g h F i = 1 → 1 ≤ α * (g i / h i) at hcap_ge
  change ∀ i : Fin k, optimalFPR g h F i ≠ 1 → optimalFPR g h F i = α * (g i / h i) at huncap_eq
  change overallFPR h (optimalFPR g h F) = F at hbudget
  change ∀ i : Fin k, optimalFPR g h F i ≤ 1 at hle1
  refine ⟨α, hα_pos, fun i ↦ ?_, fun i ↦ ?_, hbudget⟩
  · by_cases h1 : optimalFPR g h F i = 1
    · rw [h1, eq_comm, min_eq_left (hcap_ge i h1)]
    · have hlt : optimalFPR g h F i < 1 := lt_of_le_of_ne (hle1 i) h1
      have heq : optimalFPR g h F i = α * (g i / h i) := huncap_eq i h1
      rw [heq, eq_comm, min_eq_right (by linarith)]
  · constructor
    · by_cases h1 : optimalFPR g h F i = 1
      · rw [h1]; norm_num
      · rw [huncap_eq i h1]
        exact mul_pos hα_pos (div_pos (hg i) (hh i))
    · exact hle1 i

/-- `optimalFPR g h F` is feasible for the general constrained problem Eq. `appendix:eq:fpr_optimal`
and achieves exact target FPR `F`. -/
theorem optimalFPR_feasible {k : ℕ} {g h : Fin k → ℝ} {F : ℝ}
    (hF0 : 0 < F) (hF1 : F ≤ 1) (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1) :
    IsGeneralFeasible h F (optimalFPR g h F) := by
  obtain ⟨_, _, _, hbounds, hbudget⟩ := optimalFPR_spec hF0 hF1 hg hh hsumg hsumh
  exact ⟨fun i ↦ (hbounds i).1, fun i ↦ (hbounds i).2, le_of_eq hbudget⟩

/-! ### Strong Lagrangian Inequality, Global Optimality, and Monotonicity -/

private theorem waterfilling_linear_le {g h α x y : ℝ}
    (hα : 0 < α) (hg : 0 < g) (hh : 0 < h) (hy1 : y ≤ 1)
    (hx : x = min 1 (α * (g / h))) :
    h * (x - y) / α ≤ g * (1 - y / x) := by
  by_cases hcap : 1 ≤ α * (g / h)
  · have hx1 : x = 1 := by rw [hx, min_eq_left hcap]
    rw [hx1, div_one]
    have hmul : h ≤ α * g := by
      have h1 := mul_le_mul_of_nonneg_right hcap (le_of_lt hh)
      have h2 : α * (g / h) * h = α * g := by
        have hh_ne : h ≠ 0 := ne_of_gt hh
        field_simp
      linarith
    have hhi_le : h / α ≤ g := (div_le_iff₀ hα).mpr (by linarith)
    have h1my : 0 ≤ 1 - y := by linarith
    have hprod := mul_le_mul_of_nonneg_right hhi_le h1my
    have hrew : h / α * (1 - y) = h * (1 - y) / α := by ring
    linarith
  · push Not at hcap
    have hx' : x = α * (g / h) := by rw [hx, min_eq_right (le_of_lt hcap)]
    rw [hx']
    have hα_ne : α ≠ 0 := ne_of_gt hα
    have hg_ne : g ≠ 0 := ne_of_gt hg
    have hh_ne : h ≠ 0 := ne_of_gt hh
    have heq : h * (α * (g / h) - y) / α = g * (1 - y / (α * (g / h))) := by field_simp
    linarith

private theorem waterfilling_term_le {g h α x y : ℝ}
    (hα : 0 < α) (hg : 0 < g) (hh : 0 < h) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hx : x = min 1 (α * (g / h))) :
    h * (x - y) / α ≤ g * Real.log (1 / y) - g * Real.log (1 / x) := by
  have hx0 : 0 < x := by
    rw [hx]
    exact lt_min zero_lt_one (mul_pos hα (div_pos hg hh))
  have hlog_eq : g * Real.log (1 / y) - g * Real.log (1 / x) = -(g * Real.log (y / x)) := by
    rw [one_div, Real.log_inv, one_div, Real.log_inv,
      Real.log_div (ne_of_gt hy0) (ne_of_gt hx0)]
    ring
  rw [hlog_eq]
  have hgibbs : g * (1 - y / x) ≤ -(g * Real.log (y / x)) := by
    have hle := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hg)
    linarith
  exact le_trans (waterfilling_linear_le hα hg hh hy1 hx) hgibbs

private theorem waterfilling_term_lt {g h α x y : ℝ}
    (hα : 0 < α) (hg : 0 < g) (hh : 0 < h) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hx : x = min 1 (α * (g / h))) (hne : y ≠ x) :
    h * (x - y) / α < g * Real.log (1 / y) - g * Real.log (1 / x) := by
  have hx0 : 0 < x := by
    rw [hx]
    exact lt_min zero_lt_one (mul_pos hα (div_pos hg hh))
  have hlog_eq : g * Real.log (1 / y) - g * Real.log (1 / x) = -(g * Real.log (y / x)) := by
    rw [one_div, Real.log_inv, one_div, Real.log_inv,
      Real.log_div (ne_of_gt hy0) (ne_of_gt hx0)]
    ring
  rw [hlog_eq]
  have hratio_ne : y / x ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq (ne_of_gt hx0)).mp h1)
  have hgibbs : g * (1 - y / x) < -(g * Real.log (y / x)) := by
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hy0 hx0) hratio_ne
    have hmul := mul_lt_mul_of_pos_left hlt hg
    linarith
  exact lt_of_le_of_lt (waterfilling_linear_le hα hg hh hy1 hx) hgibbs

/-- Strong Lagrangian inequality for any water-filling vector `f*_i = min 1 (α * (g_i / h_i))`:
for EVERY `f : Fin k → ℝ` with `0 < f i ≤ 1` (without assuming `overallFPR h f ≤ F`),
`∑ i, g_i log(1 / f_i) - ∑ i, g_i log(1 / f*_i) ≥ (overallFPR h f* - overallFPR h f) / α`. -/
theorem waterfilling_lagrangian_le {k : ℕ} {g h fStar f : Fin k → ℝ} {α : ℝ}
    (hα : 0 < α) (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i)
    (hfStar : ∀ i, fStar i = min 1 (α * (g i / h i)))
    (hf0 : ∀ i, 0 < f i) (hf1 : ∀ i, f i ≤ 1) :
    (overallFPR h fStar - overallFPR h f) / α ≤
      (∑ i : Fin k, g i * Real.log (1 / f i)) -
        ∑ i : Fin k, g i * Real.log (1 / fStar i) := by
  rw [overallFPR_eq_sum, overallFPR_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrew : (h i * fStar i - h i * f i) / α = h i * (fStar i - f i) / α := by ring
  rw [hrew]
  exact waterfilling_term_le hα (hg i) (hh i) (hf0 i) (hf1 i) (hfStar i)

/-- Exact global optimality of Algorithm 1 (`OptimalFPR`, Appendix B, `main.tex:614–675`):
for fixed positive region densities `g, h` summing to `1` and target `0 < F ≤ 1`,
every general-feasible `f` (`0 < f_i ≤ 1`, `overallFPR h f ≤ F`) uses at least as much
backup Bloom filter space as `optimalFPR g h F`. -/
theorem backupSpace_optimalFPR_le {k : ℕ} {S_size c F : ℝ} {g h f : Fin k → ℝ}
    (hS : 0 ≤ S_size) (hc : 0 < c) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1)
    (hf : IsGeneralFeasible h F f) :
    backupSpace S_size c g (optimalFPR g h F) ≤ backupSpace S_size c g f := by
  obtain ⟨α, hα_pos, hα_min, _, hbudget⟩ := optimalFPR_spec hF0 hF1 hg hh hsumg hsumh
  have hlag := waterfilling_lagrangian_le hα_pos hg hh hα_min hf.pos hf.le_one
  rw [hbudget] at hlag
  have hnonneg : 0 ≤ (F - overallFPR h f) / α :=
    div_nonneg (sub_nonneg.mpr hf.fpr_le) (le_of_lt hα_pos)
  rw [backupSpace_eq_mul_sum_log, backupSpace_eq_mul_sum_log]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : 0 ≤ S_size * c / Real.log 2 := by positivity
  refine mul_le_mul_of_nonneg_left (by linarith) hcoeff

/-- Strict uniqueness of the global minimizer of Eq. `appendix:eq:fpr_optimal`:
when `|S| > 0` and `c > 0`, a general-feasible `f` achieves the optimal backup space if and only
if `f = optimalFPR g h F`. -/
theorem backupSpace_optimalFPR_eq_iff {k : ℕ} {S_size c F : ℝ} {g h f : Fin k → ℝ}
    (hS : 0 < S_size) (hc : 0 < c) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1)
    (hf : IsGeneralFeasible h F f) :
    backupSpace S_size c g f = backupSpace S_size c g (optimalFPR g h F) ↔
      f = optimalFPR g h F := by
  constructor
  · intro heq
    obtain ⟨α, hα_pos, hα_min, _, hbudget⟩ := optimalFPR_spec hF0 hF1 hg hh hsumg hsumh
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcoeff : 0 < S_size * c / Real.log 2 := by positivity
    rw [backupSpace_eq_mul_sum_log, backupSpace_eq_mul_sum_log] at heq
    have hsum_eq : ∑ i : Fin k, g i * Real.log (1 / f i) =
        ∑ i : Fin k, g i * Real.log (1 / optimalFPR g h F i) :=
      mul_left_cancel₀ (ne_of_gt hcoeff) heq
    by_contra hne
    have hex : ∃ j : Fin k, f j ≠ optimalFPR g h F j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j, hjne⟩ := hex
    have hrew : (F - overallFPR h f) / α =
        ∑ i : Fin k, h i * (optimalFPR g h F i - f i) / α := by
      calc
        (F - overallFPR h f) / α = (overallFPR h (optimalFPR g h F) - overallFPR h f) / α := by
          rw [hbudget]
        _ = ∑ i : Fin k, (h i * optimalFPR g h F i - h i * f i) / α := by
          rw [overallFPR_eq_sum, overallFPR_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        _ = ∑ i : Fin k, h i * (optimalFPR g h F i - f i) / α :=
          Finset.sum_congr rfl fun i _ ↦ by ring
    have hstrict :
        (F - overallFPR h f) / α <
          (∑ i : Fin k, g i * Real.log (1 / f i)) -
            ∑ i : Fin k, g i * Real.log (1 / optimalFPR g h F i) := by
      rw [hrew, ← Finset.sum_sub_distrib]
      exact Finset.sum_lt_sum
        (fun i _ ↦ waterfilling_term_le hα_pos (hg i) (hh i) (hf.pos i) (hf.le_one i) (hα_min i))
        ⟨j, Finset.mem_univ j,
          waterfilling_term_lt hα_pos (hg j) (hh j) (hf.pos j) (hf.le_one j) (hα_min j) hjne⟩
    have hnonneg : 0 ≤ (F - overallFPR h f) / α :=
      div_nonneg (sub_nonneg.mpr hf.fpr_le) (le_of_lt hα_pos)
    linarith
  · intro heq
    rw [heq]

/-- Monotonicity of `optimalFPR` with respect to the key-to-non-key density ratio `g_i / h_i`
(`main.tex:454–457`): regions with higher likelihood ratio receive higher (or equal) optimal FPRs.
In particular, under monotone likelihood ratio, the capped regions (`f_i = 1`) form an upper suffix.
-/
theorem optimalFPR_mono_of_ratio_le {k : ℕ} {g h : Fin k → ℝ} {F : ℝ}
    (hF0 : 0 < F) (hF1 : F ≤ 1) (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1)
    {i j : Fin k} (hratio : g i / h i ≤ g j / h j) :
    optimalFPR g h F i ≤ optimalFPR g h F j := by
  obtain ⟨α, hα_pos, hα_min, _, _⟩ := optimalFPR_spec hF0 hF1 hg hh hsumg hsumh
  rw [hα_min i, hα_min j]
  exact min_le_min_left 1 (mul_le_mul_of_nonneg_left hratio (le_of_lt hα_pos))

/-- If the relaxed optimal FPRs all satisfy `F · (g_i / h_i) ≤ 1`, Algorithm 1 returns the
relaxed solution directly without entering the capping loop (`main.tex:441–442, 652`). -/
theorem optimalFPR_eq_relaxed_of_le_one {k : ℕ} {g h : Fin k → ℝ} {F : ℝ}
    (hk : 0 < k) (hle1 : ∀ i, g i * F / h i ≤ 1) :
    optimalFPR g h F = fun i ↦ g i * F / h i := by
  classical
  cases k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k' =>
    unfold optimalFPR optimalFPRLoop
    have hnot : ¬ ∃ i : Fin (k' + 1), 1 < g i * F / h i := by
      push Not
      exact hle1
    simp only [hnot, ↓reduceIte]

end Papers.arxiv_2006_03176
