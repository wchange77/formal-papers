module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Candelier, "Graph matching based on
   similarities in structure and attributes", arXiv:2409.20212,
   https://arxiv.org/abs/2409.20212. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2409_20212.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field

/-!
# Attribute Distance Matrices and Hadamard Combination

This module formalizes the analytical properties of categorical and measurable attribute distance
matrices and their Hadamard product combination from Section 3.1
(`\label{eq:nm_attr_matrix_noerror}`, `main.tex:186-230`) of Raphaël Candelier, *Graph matching
based on
similarities in structure and attributes* (`arXiv:2409.20212`).

## Main results

* `categoricalAttrMatrixNoError_mem_Icc`, `categoricalAttrMatrix_mem_Ioc`,
  `categoricalAttrMatrix_eq_one_iff`, `categoricalAttrMatrix_mono_rho`.
* `categoricalAttrMatrix_tendsto_zero`, `categoricalAttrMatrix_tendsto_atTop`:
  exact limits as `ρ → 0⁺` (Kronecker delta) and `ρ → +∞` (all-ones matrix).
* `measurableAttrMatrix_mem_Ioc`, `measurableAttrMatrix_eq_one_iff`,
  `measurableAttrMatrix_antitone_abs_sub`, `measurableAttrMatrix_mono_rho`.
* `measurableAttrMatrix_tendsto_zero`, `measurableAttrMatrix_tendsto_atTop`:
  exact limits as `ρ → 0⁺` (Kronecker delta) and `ρ → +∞` (all-ones matrix).
* `hadamardProd_mem_Icc`, `hadamardProd_mem_Ioc`: the global vertex and edge distance matrices
  `V` and `E` stay bounded in `[0, 1]` (and `(0, 1]` when all factors are strictly positive).
-/

public section

namespace Papers.arxiv_2409_20212

open Filter Topology

section AttributeProperties

variable {α β γ : Type*}

/-! ### Helper limits for Gaussian kernels `exp(-c / (2 * ρ ^ 2))` -/

private theorem tendsto_exp_neg_div_two_sq_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ ↦ Real.exp (-(c / (2 * ρ ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
  have hsq : Tendsto (fun ρ : ℝ ↦ 2 * ρ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun ρ : ℝ ↦ 2 * ρ ^ 2) := by fun_prop
      have h0 : Tendsto (fun ρ : ℝ ↦ 2 * ρ ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using hcont.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      have hρ' : (0 : ℝ) < ρ := hρ
      change (0 : ℝ) < 2 * ρ ^ 2
      positivity
  have hinv : Tendsto (fun ρ : ℝ ↦ (2 * ρ ^ 2)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq
  have hdiv : Tendsto (fun ρ : ℝ ↦ c / (2 * ρ ^ 2)) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hc hinv
  have hneg : Tendsto (fun ρ : ℝ ↦ -(c / (2 * ρ ^ 2))) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp hdiv
  exact Real.tendsto_exp_atBot.comp hneg

private theorem tendsto_exp_neg_div_two_sq_atTop (c : ℝ) :
    Tendsto (fun ρ : ℝ ↦ Real.exp (-(c / (2 * ρ ^ 2)))) atTop (𝓝 1) := by
  have hsq : Tendsto (fun ρ : ℝ ↦ 2 * ρ ^ 2) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num))
  have hdiv : Tendsto (fun ρ : ℝ ↦ c / (2 * ρ ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hneg : Tendsto (fun ρ : ℝ ↦ -(c / (2 * ρ ^ 2))) atTop (𝓝 0) := by
    simpa using hdiv.neg
  have hexp : Tendsto Real.exp (𝓝 0) (𝓝 1) := by
    simpa using Real.continuous_exp.tendsto 0
  exact hexp.comp hneg

/-! ### Categorical attribute distance matrices -/

/-- Every entry of the noiseless categorical attribute matrix lies in `[0, 1]`. -/
theorem categoricalAttrMatrixNoError_mem_Icc [DecidableEq γ] (aA : α → γ) (aB : β → γ)
    (u : α) (v : β) : categoricalAttrMatrixNoError aA aB u v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [categoricalAttrMatrixNoError_apply]
  split_ifs <;> simp

/-- Every entry of the noisy categorical attribute matrix lies in `(0, 1]` for `ρ > 0`. -/
theorem categoricalAttrMatrix_mem_Ioc [DecidableEq γ] (aA : α → γ) (aB : β → γ)
    {ρ : ℝ} (hρ : 0 < ρ) (u : α) (v : β) :
    categoricalAttrMatrix aA aB ρ u v ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [categoricalAttrMatrix_apply]
  split_ifs
  · exact ⟨zero_lt_one, le_rfl⟩
  · refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
    have hpos : 0 < 1 / (2 * ρ ^ 2) := by positivity
    linarith

/-- Every entry of the noisy categorical attribute matrix lies in `[0, 1]` for `ρ > 0`. -/
theorem categoricalAttrMatrix_mem_Icc [DecidableEq γ] (aA : α → γ) (aB : β → γ)
    {ρ : ℝ} (hρ : 0 < ρ) (u : α) (v : β) :
    categoricalAttrMatrix aA aB ρ u v ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioc_subset_Icc_self (categoricalAttrMatrix_mem_Ioc aA aB hρ u v)

/-- For `ρ > 0`, `[A]_{u, v} = 1` iff the categorical attributes agree. -/
theorem categoricalAttrMatrix_eq_one_iff [DecidableEq γ] (aA : α → γ) (aB : β → γ)
    {ρ : ℝ} (hρ : 0 < ρ) (u : α) (v : β) :
    categoricalAttrMatrix aA aB ρ u v = 1 ↔ aA u = aB v := by
  rw [categoricalAttrMatrix_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · constructor
    · intro hexp
      have hpos : 0 < 1 / (2 * ρ ^ 2) := by positivity
      have hlt : Real.exp (-(1 / (2 * ρ ^ 2))) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    · intro heq
      exact absurd heq h

/-- Larger error parameter `ρ` increases off-match similarity (reduces contrast) in the
categorical attribute matrix (`main.tex:202-212`). -/
theorem categoricalAttrMatrix_mono_rho [DecidableEq γ] (aA : α → γ) (aB : β → γ)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hle : ρ₁ ≤ ρ₂) (u : α) (v : β) :
    categoricalAttrMatrix aA aB ρ₁ u v ≤ categoricalAttrMatrix aA aB ρ₂ u v := by
  rw [categoricalAttrMatrix_apply, categoricalAttrMatrix_apply]
  split_ifs
  · exact le_rfl
  · apply Real.exp_le_exp.mpr
    have hsq : 2 * ρ₁ ^ 2 ≤ 2 * ρ₂ ^ 2 := by nlinarith
    have hpos : 0 < 2 * ρ₁ ^ 2 := by positivity
    have hdiv : 1 / (2 * ρ₂ ^ 2) ≤ 1 / (2 * ρ₁ ^ 2) := one_div_le_one_div_of_le hpos hsq
    linarith

/-- Zero-error limit (`ρ → 0⁺`) of the categorical attribute matrix (`main.tex:202`):
recovers the Kronecker delta matrix. -/
theorem categoricalAttrMatrix_tendsto_zero [DecidableEq γ] (aA : α → γ) (aB : β → γ)
    (u : α) (v : β) :
    Tendsto (fun ρ : ℝ ↦ categoricalAttrMatrix aA aB ρ u v) (𝓝[>] 0)
      (𝓝 (categoricalAttrMatrixNoError aA aB u v)) := by
  simp only [categoricalAttrMatrix_apply, categoricalAttrMatrixNoError_apply]
  split_ifs
  · exact tendsto_const_nhds
  · exact tendsto_exp_neg_div_two_sq_zero zero_lt_one

/-- Infinite-error limit (`ρ → +∞`) of the categorical attribute matrix (`main.tex:202`):
every entry converges to `1`. -/
theorem categoricalAttrMatrix_tendsto_atTop [DecidableEq γ] (aA : α → γ) (aB : β → γ)
    (u : α) (v : β) :
    Tendsto (fun ρ : ℝ ↦ categoricalAttrMatrix aA aB ρ u v) atTop (𝓝 1) := by
  simp only [categoricalAttrMatrix_apply]
  split_ifs
  · exact tendsto_const_nhds
  · exact tendsto_exp_neg_div_two_sq_atTop 1

/-! ### Measurable attribute distance matrices -/

/-- Every entry of the measurable attribute distance matrix lies in `(0, 1]` for `ρ > 0`
(`main.tex:214-218`). -/
theorem measurableAttrMatrix_mem_Ioc (aA : α → ℝ) (aB : β → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (u : α) (v : β) :
    measurableAttrMatrix aA aB ρ u v ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [measurableAttrMatrix_apply]
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  have hnn : 0 ≤ (aA u - aB v) ^ 2 / (2 * ρ ^ 2) := by positivity
  linarith

/-- Every entry of the measurable attribute distance matrix lies in `[0, 1]` for `ρ > 0`. -/
theorem measurableAttrMatrix_mem_Icc (aA : α → ℝ) (aB : β → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (u : α) (v : β) :
    measurableAttrMatrix aA aB ρ u v ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioc_subset_Icc_self (measurableAttrMatrix_mem_Ioc aA aB hρ u v)

/-- For `ρ > 0`, a measurable attribute matrix entry equals `1` iff the attribute values
coincide. -/
theorem measurableAttrMatrix_eq_one_iff (aA : α → ℝ) (aB : β → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (u : α) (v : β) :
    measurableAttrMatrix aA aB ρ u v = 1 ↔ aA u = aB v := by
  rw [measurableAttrMatrix_apply, ← Real.exp_zero, Real.exp_eq_exp, neg_eq_zero, div_eq_zero_iff]
  have hden : 2 * ρ ^ 2 ≠ 0 := by positivity
  simp [hden, sub_eq_zero]

/-- Measurable attribute similarity is antitone in the distance `|a(u) - a(v)|`. -/
theorem measurableAttrMatrix_antitone_abs_sub (aA : α → ℝ) (aB : β → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {u₁ u₂ : α} {v₁ v₂ : β}
    (hdist : |aA u₁ - aB v₁| ≤ |aA u₂ - aB v₂|) :
    measurableAttrMatrix aA aB ρ u₂ v₂ ≤ measurableAttrMatrix aA aB ρ u₁ v₁ := by
  rw [measurableAttrMatrix_apply, measurableAttrMatrix_apply]
  apply Real.exp_le_exp.mpr
  have hsq : (aA u₁ - aB v₁) ^ 2 ≤ (aA u₂ - aB v₂) ^ 2 := sq_le_sq.mpr hdist
  have hden : 0 < 2 * ρ ^ 2 := by positivity
  have hdiv : (aA u₁ - aB v₁) ^ 2 / (2 * ρ ^ 2) ≤ (aA u₂ - aB v₂) ^ 2 / (2 * ρ ^ 2) :=
    div_le_div_of_nonneg_right hsq hden.le
  linarith

/-- Larger error parameter `ρ` increases measurable attribute similarity (reduces contrast). -/
theorem measurableAttrMatrix_mono_rho (aA : α → ℝ) (aB : β → ℝ)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hle : ρ₁ ≤ ρ₂) (u : α) (v : β) :
    measurableAttrMatrix aA aB ρ₁ u v ≤ measurableAttrMatrix aA aB ρ₂ u v := by
  rw [measurableAttrMatrix_apply, measurableAttrMatrix_apply]
  apply Real.exp_le_exp.mpr
  have hsq : 2 * ρ₁ ^ 2 ≤ 2 * ρ₂ ^ 2 := by nlinarith
  have hpos : 0 < 2 * ρ₁ ^ 2 := by positivity
  have hnum : 0 ≤ (aA u - aB v) ^ 2 := sq_nonneg _
  have hdiv : (aA u - aB v) ^ 2 / (2 * ρ₂ ^ 2) ≤ (aA u - aB v) ^ 2 / (2 * ρ₁ ^ 2) :=
    div_le_div_of_nonneg_left hnum hpos hsq
  linarith

/-- Zero-error limit (`ρ → 0⁺`) of the measurable attribute matrix (`main.tex:220`):
recovers the Kronecker delta matrix. -/
theorem measurableAttrMatrix_tendsto_zero (aA : α → ℝ) (aB : β → ℝ) (u : α) (v : β) :
    Tendsto (fun ρ : ℝ ↦ measurableAttrMatrix aA aB ρ u v) (𝓝[>] 0)
      (𝓝 (categoricalAttrMatrixNoError aA aB u v)) := by
  simp only [measurableAttrMatrix_apply, categoricalAttrMatrixNoError_apply]
  split_ifs with h
  · simp [h]
  · have hc : 0 < (aA u - aB v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    exact tendsto_exp_neg_div_two_sq_zero hc

/-- Infinite-error limit (`ρ → +∞`) of the measurable attribute matrix: every entry converges
to `1`. -/
theorem measurableAttrMatrix_tendsto_atTop (aA : α → ℝ) (aB : β → ℝ) (u : α) (v : β) :
    Tendsto (fun ρ : ℝ ↦ measurableAttrMatrix aA aB ρ u v) atTop (𝓝 1) := by
  simpa only [measurableAttrMatrix_apply] using
    tendsto_exp_neg_div_two_sq_atTop ((aA u - aB v) ^ 2)

/-! ### Hadamard Product Bounds (`\label{eq:attributes_prod}`, `main.tex:224-229`) -/

/-- If all factor distance matrices take values in `[0, 1]`, their Hadamard product
`J ⊙ A_1 ⊙ ⋯ ⊙ A_r` also takes values in `[0, 1]` (`main.tex:229`). -/
theorem hadamardProd_mem_Icc (As : List (Matrix α β ℝ))
    (hAs : ∀ A ∈ As, ∀ u v, A u v ∈ Set.Icc (0 : ℝ) 1) (u : α) (v : β) :
    hadamardProd As u v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hadamardProd_apply]
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [List.map_cons, List.prod_cons]
    have hA := hAs A List.mem_cons_self u v
    have htl := ih (fun B hB ↦ hAs B (List.mem_cons_of_mem A hB))
    refine ⟨mul_nonneg hA.1 htl.1, ?_⟩
    calc A u v * (As.map fun B ↦ B u v).prod
        ≤ 1 * 1 := mul_le_mul hA.2 htl.2 htl.1 zero_le_one
      _ = 1 := one_mul 1

/-- If all factor distance matrices take values in `(0, 1]`, their Hadamard product also takes
values in `(0, 1]`. -/
theorem hadamardProd_mem_Ioc (As : List (Matrix α β ℝ))
    (hAs : ∀ A ∈ As, ∀ u v, A u v ∈ Set.Ioc (0 : ℝ) 1) (u : α) (v : β) :
    hadamardProd As u v ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [hadamardProd_apply]
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [List.map_cons, List.prod_cons]
    have hA := hAs A List.mem_cons_self u v
    have htl := ih (fun B hB ↦ hAs B (List.mem_cons_of_mem A hB))
    refine ⟨mul_pos hA.1 htl.1, ?_⟩
    calc A u v * (As.map fun B ↦ B u v).prod
        ≤ 1 * 1 := mul_le_mul hA.2 htl.2 htl.1.le zero_le_one
      _ = 1 := one_mul 1

end AttributeProperties

end Papers.arxiv_2409_20212
