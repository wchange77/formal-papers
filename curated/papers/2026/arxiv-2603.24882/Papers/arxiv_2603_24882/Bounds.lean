module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Torres Ramos, Vihan Lakshman, Chen
   Luo, Todd Treangen, Benjamin Coleman, "AutoCSF: Provably Space-Efficient Indexing of Skewed
   Key-Value Workloads via Filter-Augmented Compressed Static Functions", arXiv:2603.24882,
   https://arxiv.org/abs/2603.24882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2603_24882.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2603_24882.HuffmanDepth
import Papers.arxiv_2603_24882.HuffmanEntropy

/-!
# AutoCSF: BCSF Warmup, Main Lower and Upper Bounds, and Witnesses

Formalizes the main analytical results of *AutoCSF: Provably Space-Efficient Indexing of Skewed
Key-Value Workloads via Filter-Augmented Compressed Static Functions* (`arXiv:2603.24882`):

* **Section 3 (BCSF Warmup, `main.tex:193-201`)**: `bcsf_space_lt_iff`, `bcsf_reduced_min_le`,
  `bcsf_optFpr_lt_one_iff`, and `bcsf_decision_criterion`.
* **Theorem 4.2 & Algorithm 1 (`thm:lower_bound`, `main.tex:224-244, 260-345`)**:
  `autocsf_lower_bound`, `autocsf_decision_saves_space`, `autocsf_argmax_optimal`, and the
  end-to-end key-value filter bridge `autocsf_lower_bound_of_filter`.
* **Theorem 4.4 (`thm:upper-bound`, `main.tex:359-460`)**: Topsøe's logarithmic inequality
  `topsoe_neg_log_one_add_le`, the entropy-difference convexity bound, `autocsf_upper_bound_strong`,
  `autocsf_upper_bound_tight` (`main.tex:443-444`), the normalized Theorem 4.4 `autocsf_upper_bound`
  (`main.tex:446-447`), `autocsf_upper_bound_of_filter`, and bound-gap positivity
  `autocsf_bound_gap_pos` (`main.tex:458-460`).
* **Joint Non-Vacuity & Formalization-Note Counterexamples**:
  `autocsf_joint_nonvacuity_witness`, `autocsf_upper_bound_literal_false` (`main.tex:362-363`),
  and `autocsf_intermediate_coeff_false` (`main.tex:445-447`).
-/

public section

namespace Papers.arxiv_2603_24882

open Cslib.Algorithms.Lean.Huffman MeasureTheory

/-! ### Part 1: Section 3 — BCSF Warmup (`main.tex:193-201`) -/

section BCSFWarmup

/-- Equivalence between BCSF space reduction `bcsfTotalSpace < C_CSF * K` and the reduced
inequality `bcsfReducedObjective < 1` (`main.tex:195-197`). -/
theorem bcsf_space_lt_iff {C_BF C_CSF α K ε : ℝ} (hK : 0 < K) (hCSF : 0 < C_CSF) (hα : 0 < α) :
    bcsfTotalSpace C_BF C_CSF α K ε < C_CSF * K ↔
      bcsfReducedObjective C_BF C_CSF α ε < 1 := by
  have hden : 0 < C_CSF * K * α := by positivity
  have hlhs := bcsfTotalSpace_sub_csf (C_BF := C_BF) (ε := ε)
    (ne_of_gt hCSF) (ne_of_gt hK) (ne_of_gt hα)
  constructor
  · intro h
    have hneg : (C_CSF * K * α) * (bcsfReducedObjective C_BF C_CSF α ε - 1) < 0 := by linarith
    have hfac : bcsfReducedObjective C_BF C_CSF α ε - 1 < 0 :=
      (mul_neg_iff.mp hneg).resolve_right (fun ⟨h1, _⟩ ↦ by linarith) |>.2
    linarith
  · intro h
    have hneg : (C_CSF * K * α) * (bcsfReducedObjective C_BF C_CSF α ε - 1) < 0 :=
      mul_neg_of_pos_of_neg hden (by linarith)
    linarith

/-- Global optimality of `ε* = bcsfOptFpr C_BF C_CSF α` for the reduced BCSF objective over
`ε > 0` (`main.tex:199`). -/
theorem bcsf_reduced_min_le {C_BF C_CSF α ε : ℝ} (hBF : 0 < C_BF) (hCSF : 0 < C_CSF)
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    bcsfReducedObjective C_BF C_CSF α (bcsfOptFpr C_BF C_CSF α) ≤
      bcsfReducedObjective C_BF C_CSF α ε := by
  rw [bcsfReducedObjective_eq_optFpr, bcsfReducedObjective_eq_optFpr]
  set c := bcsfOptFpr C_BF C_CSF α
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by
    have : c = (C_BF / C_CSF) * ((1 - α) / α) / Real.log 2 := bcsfOptFpr_eq_div_log_two ..
    rw [this]
    have h1 : 0 < 1 - α := by linarith
    positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hε hc)
  rw [Real.log_div (ne_of_gt hε) (ne_of_gt hc)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hc)
  have hrhs : c * (ε / c - 1) = ε - c := by field_simp [ne_of_gt hc]
  linarith

/-- Complete BCSF decision criterion (`main.tex:195-201`): there exists a valid false-positive
rate `ε ∈ (0, 1)` for which BCSF beats a plain CSF if and only if `ε* < 1`, equivalently
`α > bcsfAlphaThreshold C_BF C_CSF`. -/
theorem bcsf_decision_criterion {C_BF C_CSF α K : ℝ} (hBF : 0 < C_BF) (hCSF : 0 < C_CSF)
    (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 < K) :
    ((∃ ε ∈ Set.Ioo (0 : ℝ) 1, bcsfTotalSpace C_BF C_CSF α K ε < C_CSF * K) ↔
      bcsfOptFpr C_BF C_CSF α < 1) ∧
    ((∃ ε ∈ Set.Ioo (0 : ℝ) 1, bcsfTotalSpace C_BF C_CSF α K ε < C_CSF * K) ↔
      bcsfAlphaThreshold C_BF C_CSF < α) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := bcsfOptFpr C_BF C_CSF α
  have hc : 0 < c := by
    have : c = (C_BF / C_CSF) * ((1 - α) / α) / Real.log 2 := bcsfOptFpr_eq_div_log_two ..
    rw [this]
    have h1 : 0 < 1 - α := by linarith
    positivity
  have hmain : (∃ ε ∈ Set.Ioo (0 : ℝ) 1, bcsfTotalSpace C_BF C_CSF α K ε < C_CSF * K) ↔
      c < 1 := by
    constructor
    · rintro ⟨ε, ⟨hε0, hε1⟩, hlt⟩
      rw [bcsf_space_lt_iff hK hCSF hα0, bcsfReducedObjective_eq_optFpr] at hlt
      have hlog : Real.log ε < ε - 1 := Real.log_lt_sub_one_of_pos hε0 (ne_of_lt hε1)
      have hmul : c * (1 - ε) < c * (-Real.log ε) :=
        mul_lt_mul_of_pos_left (by linarith) hc
      have hsub : c * (1 - ε) < 1 - ε := by linarith
      nlinarith
    · intro hc1
      refine ⟨c, ⟨hc, hc1⟩, ?_⟩
      rw [bcsf_space_lt_iff hK hCSF hα0, bcsfReducedObjective_eq_optFpr]
      have hinv_ne : c⁻¹ ≠ 1 := by
        intro h
        have : c = 1 := by simpa using congrArg Inv.inv h
        linarith
      have hlog : Real.log c⁻¹ < c⁻¹ - 1 :=
        Real.log_lt_sub_one_of_pos (inv_pos.mpr hc) hinv_ne
      rw [Real.log_inv] at hlog
      have hmul := mul_lt_mul_of_pos_left hlog hc
      have hrhs : c * (c⁻¹ - 1) = 1 - c := by field_simp [ne_of_gt hc]
      linarith
  exact ⟨hmain, hmain.trans (bcsf_optFpr_lt_one_iff hBF hCSF hα0)⟩

end BCSFWarmup

/-! ### Part 2: Theorem 4.2 — Lower Bound and Algorithm 1 (`main.tex:224-244, 260-345`) -/

section LowerBound

private lemma list_sum_map_update_mul {α : Type} [DecidableEq α] (f : α → ℕ) (g : α → ℕ)
    {syms : List α} (hnodup : syms.Nodup) {v₀ : α} (hv₀ : v₀ ∈ syms) (x : ℕ) :
    (syms.map fun v ↦ Function.update f v₀ x v * g v).sum + f v₀ * g v₀ =
      (syms.map fun v ↦ f v * g v).sum + x * g v₀ := by
  have hperm : syms.Perm (v₀ :: syms.erase v₀) := List.perm_cons_erase hv₀
  have h1 := (hperm.map fun v ↦ Function.update f v₀ x v * g v).sum_eq
  have h2 := (hperm.map fun v ↦ f v * g v).sum_eq
  have herase : (syms.erase v₀).map (fun v ↦ Function.update f v₀ x v * g v) =
      (syms.erase v₀).map (fun v ↦ f v * g v) := by
    refine List.map_congr_left fun a ha ↦ ?_
    have hne : a ≠ v₀ := fun h ↦ by
      subst h
      exact (List.nodup_cons.mp (hperm.nodup_iff.mp hnodup)).1 ha
    rw [Function.update_of_ne hne]
  rw [h1, h2]
  simp only [List.map_cons, List.sum_cons, Function.update_self, herase]
  omega

/-- Exact Huffman weighted-length savings from reducing symbol `v₀`'s frequency from `f v₀` to
`f'₀ ≤ f v₀`, keeping the explicit codeword length `l₀ = codeTreeLen T v₀` (`main.tex:303-310`). -/
theorem huffmanWeightedLen_sub_update_ge_mul_len {α : Type} [DecidableEq α] (f : α → ℕ)
    {syms : List α} (hnodup : syms.Nodup) {v₀ : α} (hv₀ : v₀ ∈ syms) (f'₀ : ℕ)
    {T : CodeTree α} (hT : huffman f syms = some T) :
    ((f v₀ : ℝ) - (f'₀ : ℝ)) * (codeTreeLen T v₀ : ℝ) ≤
      (huffmanWeightedLen f syms : ℝ) -
        (huffmanWeightedLen (Function.update f v₀ f'₀) syms : ℝ) := by
  have hne : syms ≠ [] := List.ne_nil_of_mem hv₀
  obtain ⟨T₀, hT₀, hbuild₀, _⟩ := huffman_spec (w := f) hne (fun _ _ ↦ Nat.zero_le _)
  have hTeq : T₀ = T := Option.some.inj (hT₀.symm.trans hT)
  subst hTeq
  have hperm : T₀.leaves.Perm syms := hbuild₀.leaves_perm
  let f' := Function.update f v₀ f'₀
  obtain ⟨T', hT', _, _⟩ := huffman_spec (w := f') hne (fun _ _ ↦ Nat.zero_le _)
  have hopt : T'.weightedPathLength f' ≤ T₀.weightedPathLength f' :=
    huffman_optimal (w := f') (fun _ _ ↦ Nat.zero_le _) hT' T₀ hperm
  have hwpl_f := weightedPathLength_eq_sum_codeTreeLen hnodup hperm f
  have hwpl_f' := weightedPathLength_eq_sum_codeTreeLen hnodup hperm f'
  have hdiff_nat := list_sum_map_update_mul f (codeTreeLen T₀) hnodup hv₀ f'₀
  have hnat_ineq : T'.weightedPathLength f' + f v₀ * codeTreeLen T₀ v₀ ≤
      T₀.weightedPathLength f + f'₀ * codeTreeLen T₀ v₀ := by
    have : T₀.weightedPathLength f' + f v₀ * codeTreeLen T₀ v₀ =
        T₀.weightedPathLength f + f'₀ * codeTreeLen T₀ v₀ := by
      rw [hwpl_f, hwpl_f']; exact hdiff_nat
    omega
  rw [huffmanWeightedLen_eq_of_huffman hT, huffmanWeightedLen_eq_of_huffman hT']
  have hcast : ((T'.weightedPathLength f' : ℕ) : ℝ) + (f v₀ : ℝ) * (codeTreeLen T₀ v₀ : ℝ) ≤
      ((T₀.weightedPathLength f : ℕ) : ℝ) + (f'₀ : ℝ) * (codeTreeLen T₀ v₀ : ℝ) := by
    exact_mod_cast hnat_ineq
  linarith

/-- Huffman weighted-length savings on `n ≥ 2` distinct symbols (where `l₀ ≥ 1`):
`huffmanWeightedLen f syms - huffmanWeightedLen f' syms ≥ f v₀ - f'₀`. -/
theorem huffmanWeightedLen_sub_update_ge {α : Type} [DecidableEq α] (f : α → ℕ)
    {syms : List α} (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length) {v₀ : α} (hv₀ : v₀ ∈ syms)
    {f'₀ : ℕ} (hle : f'₀ ≤ f v₀) :
    (f v₀ : ℝ) - (f'₀ : ℝ) ≤
      (huffmanWeightedLen f syms : ℝ) -
        (huffmanWeightedLen (Function.update f v₀ f'₀) syms : ℝ) := by
  have hne : syms ≠ [] := List.ne_nil_of_mem hv₀
  obtain ⟨T, hT, hbuild, _⟩ := huffman_spec (w := f) hne (fun _ _ ↦ Nat.zero_le _)
  have hperm : T.leaves.Perm syms := hbuild.leaves_perm
  have hlen : 2 ≤ T.leaves.length := by rwa [hperm.length_eq]
  have hmem : v₀ ∈ T.leaves := hperm.symm.subset hv₀
  have hl0_nat : 1 ≤ codeTreeLen T v₀ := one_le_codeTreeLen_of_two_le_leaves hlen hmem
  have hl0 : (1 : ℝ) ≤ (codeTreeLen T v₀ : ℝ) := by exact_mod_cast hl0_nat
  have hdiff : (0 : ℝ) ≤ (f v₀ : ℝ) - (f'₀ : ℝ) := by
    have : (f'₀ : ℝ) ≤ (f v₀ : ℝ) := Nat.cast_le.mpr hle
    linarith
  have hmul := huffmanWeightedLen_sub_update_ge_mul_len f hnodup hv₀ f'₀ hT
  nlinarith

/-- Pointwise deterministic lower bound on `C_CSF - C_FSF` (`main.tex:324-326`):
for `n ≥ 2` distinct symbols, `0 ≤ δ`, and `f'₀ ≤ f v₀`,
`C_CSF - C_FSF ≥ δ * (f v₀ - f'₀) - n - bε * (N - f v₀)`. -/
theorem csfCost_sub_fsfCost_ge {α : Type} [DecidableEq α] {δ D_V bε : ℝ} (hδ : 0 ≤ δ)
    (f : α → ℕ) {syms : List α} (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length)
    {v₀ : α} (hv₀ : v₀ ∈ syms) {f'₀ : ℕ} (hle : f'₀ ≤ f v₀) :
    δ * ((f v₀ : ℝ) - (f'₀ : ℝ)) - (syms.length : ℝ) -
        bε * (((syms.map f).sum : ℝ) - (f v₀ : ℝ)) ≤
      csfCost δ D_V f syms - fsfCost δ D_V bε f syms v₀ f'₀ := by
  rw [csfCost_sub_fsfCost]
  have hw := huffmanWeightedLen_sub_update_ge f hnodup h2 hv₀ hle
  have hδw := mul_le_mul_of_nonneg_left hw hδ
  have hcb := codebookCost_update_sub_le f hnodup h2 hv₀ hle
  linarith

/-- Automatic Bochner integrability of `fsfCost ... (f'₀ ω)` on any probability space whenever
`f'₀ : Ω → ℕ` is measurable and bounded by `f v₀`. -/
theorem integrable_fsfCost_of_le {α : Type} [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (δ D_V bε : ℝ) (f : α → ℕ) (syms : List α) (v₀ : α)
    {f'₀ : Ω → ℕ} (hf'₀_meas : Measurable f'₀) (hf'₀_le : ∀ ω, f'₀ ω ≤ f v₀) :
    Integrable (fun ω ↦ fsfCost δ D_V bε f syms v₀ (f'₀ ω)) μ := by
  let g : ℕ → ℝ := fun k ↦ fsfCost δ D_V bε f syms v₀ k
  have hmeas : Measurable (fun ω ↦ g (f'₀ ω)) := (measurable_from_top (f := g)).comp hf'₀_meas
  let C : ℝ := (Finset.range (f v₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun k ↦ ‖g k‖)
  refine Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact Finset.le_sup' (f := fun k ↦ ‖g k‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hf'₀_le ω)))

private lemma integrable_natCast_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {B : ℕ} {f'₀ : Ω → ℕ}
    (hf'₀_meas : Measurable f'₀) (hf'₀_le : ∀ ω, f'₀ ω ≤ B) :
    Integrable (fun ω ↦ (f'₀ ω : ℝ)) μ := by
  have hmeas : Measurable (fun ω ↦ (f'₀ ω : ℝ)) := measurable_from_top.comp hf'₀_meas
  refine Integrable.of_bound hmeas.aestronglyMeasurable (B : ℝ)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (hf'₀_le ω)

/-- **Theorem 4.2 (`thm:lower_bound`, `main.tex:260-265`)**: expected bits-per-key space savings
lower bound for filter-augmented compressed static functions. For `n ≥ 2` distinct symbols with
total frequency `N > 0`, CSF overhead `δ ≥ 0`, and any randomized filter producing `f'₀ ω ≤ f v₀`
majority false positives with `𝔼[f'₀] = ε * f v₀`,
`(C_CSF - 𝔼[C_FSF]) / N ≥ α * δ * (1 - ε) - (1 - α) * b(ε) - n / N`. -/
theorem autocsf_lower_bound {α : Type} [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {syms : List α} (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length) (f : α → ℕ)
    (hN : 0 < (syms.map f).sum) {v₀ : α} (hv₀ : v₀ ∈ syms)
    {δ D_V ε : ℝ} (hδ : 0 ≤ δ) (b : ℝ → ℝ)
    {f'₀ : Ω → ℕ} (hf'₀_meas : Measurable f'₀) (hf'₀_le : ∀ ω, f'₀ ω ≤ f v₀)
    (hE : ∫ ω, (f'₀ ω : ℝ) ∂μ = ε * (f v₀ : ℝ)) :
    let N := (syms.map f).sum
    let α₀ : ℝ := (f v₀ : ℝ) / (N : ℝ)
    autocsfLowerBound α₀ δ ε (b ε) syms.length N ≤
      (csfCost δ D_V f syms - ∫ ω, fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω) ∂μ) / (N : ℝ) := by
  intro N α₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hint_fsf := integrable_fsfCost_of_le (μ := μ) δ D_V (b ε) f syms v₀ hf'₀_meas hf'₀_le
  have hint_f' := integrable_natCast_of_le (μ := μ) hf'₀_meas hf'₀_le
  have hpt : ∀ ω,
      δ * ((f v₀ : ℝ) - (f'₀ ω : ℝ)) - (syms.length : ℝ) -
        b ε * ((N : ℝ) - (f v₀ : ℝ)) ≤
      csfCost δ D_V f syms - fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω) :=
    fun ω ↦ csfCost_sub_fsfCost_ge hδ f hnodup h2 hv₀ (hf'₀_le ω)
  have hint_lhs : Integrable (fun ω ↦
      δ * ((f v₀ : ℝ) - (f'₀ ω : ℝ)) - (syms.length : ℝ) -
        b ε * ((N : ℝ) - (f v₀ : ℝ))) μ :=
    (((integrable_const _).sub hint_f').const_mul δ).sub (integrable_const _) |>.sub
      (integrable_const _)
  have hint_rhs : Integrable (fun ω ↦
      csfCost δ D_V f syms - fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω)) μ :=
    (integrable_const _).sub hint_fsf
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  have hcalc_lhs :
      ∫ ω, (δ * ((f v₀ : ℝ) - (f'₀ ω : ℝ)) - (syms.length : ℝ) -
        b ε * ((N : ℝ) - (f v₀ : ℝ))) ∂μ =
      δ * ((f v₀ : ℝ) - ε * (f v₀ : ℝ)) - (syms.length : ℝ) -
        b ε * ((N : ℝ) - (f v₀ : ℝ)) := by
    have h1 : Integrable (fun ω ↦ δ * ((f v₀ : ℝ) - (f'₀ ω : ℝ))) μ :=
      ((integrable_const _).sub hint_f').const_mul δ
    have h2' : Integrable (fun ω ↦ δ * ((f v₀ : ℝ) - (f'₀ ω : ℝ)) - (syms.length : ℝ)) μ :=
      h1.sub (integrable_const _)
    rw [integral_sub h2' (integrable_const _), integral_sub h1 (integrable_const _),
      integral_const_mul, integral_sub (integrable_const _) hint_f',
      integral_const, integral_const, integral_const, probReal_univ, hE]
    simp only [one_smul]
  have hcalc_rhs :
      ∫ ω, (csfCost δ D_V f syms - fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω)) ∂μ =
      csfCost δ D_V f syms - ∫ ω, fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω) ∂μ := by
    rw [integral_sub (integrable_const _) hint_fsf, integral_const, probReal_univ, one_smul]
  rw [hcalc_lhs, hcalc_rhs] at hint_le
  have hdiv := div_le_div_of_nonneg_right hint_le (le_of_lt hN_pos)
  have halg :
      (δ * ((f v₀ : ℝ) - ε * (f v₀ : ℝ)) - (syms.length : ℝ) -
        b ε * ((N : ℝ) - (f v₀ : ℝ))) / (N : ℝ) =
      autocsfLowerBound α₀ δ ε (b ε) syms.length N :=
    autocsfLowerBound_eq_div (ne_of_gt hN_pos)
  linarith

/-- **Algorithm 1 Soundness (`main.tex:236-240`)**: whenever AutoCSF's decision predicate holds
(`autocsfLowerBound > 0`), the filter-augmented CSF achieves strictly lower expected memory than
the standard CSF. -/
theorem autocsf_decision_saves_space {α : Type} [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {syms : List α} (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length) (f : α → ℕ)
    (hN : 0 < (syms.map f).sum) {v₀ : α} (hv₀ : v₀ ∈ syms)
    {δ D_V ε : ℝ} (hδ : 0 ≤ δ) (b : ℝ → ℝ)
    {f'₀ : Ω → ℕ} (hf'₀_meas : Measurable f'₀) (hf'₀_le : ∀ ω, f'₀ ω ≤ f v₀)
    (hE : ∫ ω, (f'₀ ω : ℝ) ∂μ = ε * (f v₀ : ℝ))
    (hdec : autocsfDecision ((f v₀ : ℝ) / ((syms.map f).sum : ℝ)) δ ε (b ε) syms.length
      (syms.map f).sum) :
    ∫ ω, fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω) ∂μ < csfCost δ D_V f syms := by
  have hlb := autocsf_lower_bound (D_V := D_V) hnodup h2 f hN hv₀ hδ b hf'₀_meas hf'₀_le hE
  have hN_pos : (0 : ℝ) < ((syms.map f).sum : ℝ) := Nat.cast_pos.mpr hN
  have hpos : 0 < (csfCost δ D_V f syms - ∫ ω, fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω) ∂μ) /
      ((syms.map f).sum : ℝ) := lt_of_lt_of_le ((autocsfDecision_iff ..).mp hdec) hlb
  have hdiff : 0 < csfCost δ D_V f syms - ∫ ω, fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω) ∂μ :=
    (div_pos_iff_of_pos_right hN_pos).mp hpos
  linarith

/-- **Algorithm 1 Parameter Selection (`main.tex:230-234`)**: maximizing
`ε ↦ α * δ * (1 - ε) - (1 - α) * b ε` is equivalent to maximizing `autocsfLowerBound`. -/
theorem autocsf_argmax_optimal {α δ : ℝ} {b : ℝ → ℝ} {n N : ℕ} {ε₁ ε₂ : ℝ}
    (h : α * δ * (1 - ε₁) - (1 - α) * b ε₁ ≤ α * δ * (1 - ε₂) - (1 - α) * b ε₂) :
    autocsfLowerBound α δ ε₁ (b ε₁) n N ≤ autocsfLowerBound α δ ε₂ (b ε₂) n N :=
  autocsfLowerBound_mono_obj h

end LowerBound

/-! ### Part 3: Theorem 4.4 — Upper Bound, Topsøe's Inequality, and Gap (`main.tex:359-460`) -/

section UpperBound

/-- **Topsøe's logarithmic inequality (`main.tex:407`)**: for every `z ≥ 0`,
`-log (1 + z) ≤ -(2 * z) / (2 + z)`. -/
theorem topsoe_neg_log_one_add_le {z : ℝ} (hz : 0 ≤ z) :
    -Real.log (1 + z) ≤ -(2 * z) / (2 + z) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - 2 * x / (2 + x)
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (x ^ 2 / ((1 + x) * (2 + x) ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h1 : 1 + x ≠ 0 := by linarith
    have h2 : 2 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1
    have hd2 : HasDerivAt (fun t ↦ 2 * t / (2 + t)) (4 / (2 + x) ^ 2) x := by
      have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun t : ℝ ↦ 2 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (2 : ℝ)
      have hq := hnum.div hden h2
      convert hq using 1
      ring
    have hsub := hd1.sub hd2
    convert hsub using 1
    field_simp [h1, h2]
    ring
  have hcont : ContinuousOn g (Set.Ici 0) :=
    fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici (0 : ℝ))) := fun x hx ↦
    (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g x := by
    intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    rw [(hg_deriv x hx').deriv]
    have h1 : 0 < 1 + x := by linarith
    have h2 : 0 < 2 + x := by linarith
    positivity
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hnonneg
  have h0le := hmono (Set.mem_Ici.mpr (le_refl 0)) hz hz
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0le
  dsimp only [g] at h0le
  rw [neg_div]
  linarith

/-- Entropy-difference function `Φ(α, q) = 1 - α log₂ α + q log₂ q - (1 - α + q) log₂(1 - α + q)`
arising from `H(f) + 1 - (N'/N) H(f')` in Theorem 4.4. -/
private noncomputable def entropyDiffPhi (α q : ℝ) : ℝ :=
  1 - α * Real.logb 2 α + q * Real.logb 2 q - (1 - α + q) * Real.logb 2 (1 - α + q)

/-- Convexity bound on `entropyDiffPhi`: for `0 < α < 1` and `q ∈ [0, α]`,
`Φ(α, q) ≤ 2 - q / α ≤ 2 - q`. This simultaneously implies both the `2(1 - α)/(3 - α)` bound
(`main.tex:443`) and the `1/2` bound (`main.tex:446-447`). -/
private lemma entropyDiffPhi_le {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 ≤ q) (hqα : q ≤ α) :
    entropyDiffPhi α q ≤ 2 - q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hphi_eq : ∀ x : ℝ, entropyDiffPhi α x =
      (1 - α * Real.logb 2 α) +
        (x * Real.log x - (1 - α + x) * Real.log (1 - α + x)) / Real.log 2 := by
    intro x
    unfold entropyDiffPhi
    simp only [Real.logb]
    field_simp [ne_of_gt hlog2]
    ring
  have hcont : ContinuousOn (entropyDiffPhi α) (Set.Icc 0 α) := by
    have hfun : entropyDiffPhi α = fun x ↦
        (1 - α * Real.logb 2 α) +
          (x * Real.log x - (1 - α + x) * Real.log (1 - α + x)) / Real.log 2 :=
      funext hphi_eq
    rw [hfun]
    have hc1 : Continuous (fun x : ℝ ↦ x * Real.log x) := Real.continuous_mul_log
    have hc2 : Continuous (fun x : ℝ ↦ (1 - α + x) * Real.log (1 - α + x)) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    exact (continuous_const.add ((hc1.sub hc2).div_const _)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo 0 α,
      HasDerivAt (entropyDiffPhi α)
        ((Real.log x - Real.log (1 - α + x)) / Real.log 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1x : 1 - α + x ≠ 0 := by linarith [hx.1]
    have hd1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x :=
      Real.hasDerivAt_mul_log hx0
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - α + t) * Real.log (1 - α + t))
        (Real.log (1 - α + x) + 1) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - α + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 - α)
      have hcomp := (Real.hasDerivAt_mul_log h1x).comp x hlin
      simpa [Function.comp_def] using hcomp
    have hd : HasDerivAt (fun t : ℝ ↦
        (1 - α * Real.logb 2 α) +
          (t * Real.log t - (1 - α + t) * Real.log (1 - α + t)) / Real.log 2)
        (((Real.log x + 1) - (Real.log (1 - α + x) + 1)) / Real.log 2) x := by
      simpa using ((hd1.sub hd2).div_const (Real.log 2)).const_add (1 - α * Real.logb 2 α)
    have hfun : entropyDiffPhi α = fun t ↦
        (1 - α * Real.logb 2 α) +
          (t * Real.log t - (1 - α + t) * Real.log (1 - α + t)) / Real.log 2 :=
      funext hphi_eq
    rw [hfun]
    convert hd using 1
    ring
  have hdiff : DifferentiableOn ℝ (entropyDiffPhi α) (interior (Set.Icc 0 α)) := by
    rw [interior_Icc]
    exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  have hmono_deriv : MonotoneOn (deriv (entropyDiffPhi α)) (interior (Set.Icc 0 α)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2)
    have hx_pos : 0 < x := hx.1
    have hy_pos : 0 < y := hy.1
    have h1x_pos : 0 < 1 - α + x := by linarith
    have h1y_pos : 0 < 1 - α + y := by linarith
    rw [← Real.log_div (ne_of_gt hx_pos) (ne_of_gt h1x_pos),
      ← Real.log_div (ne_of_gt hy_pos) (ne_of_gt h1y_pos)]
    refine Real.log_le_log (div_pos hx_pos h1x_pos) ?_
    rw [div_le_div_iff₀ h1x_pos h1y_pos]
    nlinarith
  have hconv : ConvexOn ℝ (Set.Icc 0 α) (entropyDiffPhi α) :=
    hmono_deriv.convexOn_of_deriv (convex_Icc 0 α) hcont hdiff
  have ha_nonneg : 0 ≤ 1 - q / α := by
    have : q / α ≤ 1 := (div_le_one hα0).mpr hqα
    linarith
  have hb_nonneg : 0 ≤ q / α := div_nonneg hq0 (le_of_lt hα0)
  have hab_sum : (1 - q / α) + q / α = 1 := by ring
  have hcomb : (1 - q / α) • (0 : ℝ) + (q / α) • α = q := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp [ne_of_gt hα0]
  have hcvx := hconv.2 ⟨le_refl 0, le_of_lt hα0⟩ ⟨le_of_lt hα0, le_refl α⟩
    ha_nonneg hb_nonneg hab_sum
  rw [hcomb] at hcvx
  simp only [smul_eq_mul] at hcvx
  have hphi0 : entropyDiffPhi α 0 ≤ 2 := by
    unfold entropyDiffPhi
    simp only [zero_mul, add_zero, Real.logb]
    have hbin : -(α * Real.log α) - (1 - α) * Real.log (1 - α) = Real.binEntropy α := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      dsimp only
      ring
    have hble : Real.binEntropy α ≤ Real.log 2 := Real.binEntropy_le_log_two
    have heq : 1 - α * (Real.log α / Real.log 2) - (1 - α) * (Real.log (1 - α) / Real.log 2) =
        1 + Real.binEntropy α / Real.log 2 := by
      rw [← hbin]; field_simp [ne_of_gt hlog2]; ring
    rw [heq]
    have hdiv : Real.binEntropy α / Real.log 2 ≤ 1 := (div_le_one hlog2).mpr hble
    linarith
  have hphiα : entropyDiffPhi α α = 1 := by
    unfold entropyDiffPhi
    have h1 : 1 - α + α = 1 := by ring
    rw [h1, Real.logb_one]
    ring
  rw [hphiα] at hcvx
  have hq_le_div : q ≤ q / α := by
    rw [le_div_iff₀ hα0]
    nlinarith
  have hstep : (1 - q / α) * entropyDiffPhi α 0 + (q / α) * 1 ≤ (1 - q / α) * 2 + (q / α) * 1 := by
    nlinarith
  linarith

private lemma list_sum_map_update_nat {α : Type} [DecidableEq α] (f : α → ℕ)
    {syms : List α} (hnodup : syms.Nodup) {v₀ : α} (hv₀ : v₀ ∈ syms) (x : ℕ) :
    (syms.map (Function.update f v₀ x)).sum + f v₀ = (syms.map f).sum + x := by
  simpa using list_sum_map_update_mul f (fun _ ↦ 1) hnodup hv₀ x

private lemma sum_erase_eq_sub {α : Type} [DecidableEq α] (f : α → ℕ)
    {syms : List α} {v₀ : α} (hv₀ : v₀ ∈ syms) :
    ((syms.erase v₀).map f).sum + f v₀ = (syms.map f).sum := by
  have hperm : syms.Perm (v₀ :: syms.erase v₀) := List.perm_cons_erase hv₀
  have h := (hperm.map f).sum_eq
  simp only [List.map_cons, List.sum_cons] at h
  omega

private lemma list_sum_map_nat_cast {γ : Type*} (l : List γ) (g : γ → ℕ) :
    (l.map fun x ↦ (g x : ℝ)).sum = ((l.map g).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma list_sum_map_mul_const {γ : Type*} (l : List γ) (c : ℝ) (g : γ → ℝ) :
    (l.map fun x ↦ c * g x).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma list_sum_map_sub_real {γ : Type*} (l : List γ) (g₁ g₂ : γ → ℝ) :
    (l.map fun x ↦ g₁ x - g₂ x).sum = (l.map g₁).sum - (l.map g₂).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

/-- Pointwise weighted-length difference upper bound (`Z / N ≤ 2 - q`):
for `syms.Nodup`, `N = (syms.map f).sum > 0`, `v₀ ∈ syms`, `f'₀ ≤ f v₀`,
`((huffmanWeightedLen f syms : ℝ) - (huffmanWeightedLen (Function.update f v₀ f'₀) syms : ℝ)) / N
  ≤ 2 - (f'₀ : ℝ) / N`. -/
theorem huffmanWeightedLen_sub_update_div_le {α : Type} [DecidableEq α] (f : α → ℕ)
    {syms : List α} (hnodup : syms.Nodup) (hN : 0 < (syms.map f).sum)
    {v₀ : α} (hv₀ : v₀ ∈ syms) {f'₀ : ℕ} (hle : f'₀ ≤ f v₀) :
    let N : ℝ := ((syms.map f).sum : ℝ)
    ((huffmanWeightedLen f syms : ℝ) -
      (huffmanWeightedLen (Function.update f v₀ f'₀) syms : ℝ)) / N ≤
      2 - (f'₀ : ℝ) / N := by
  intro N
  let f' := Function.update f v₀ f'₀
  let fR : α → ℝ := fun v ↦ (f v : ℝ)
  let f'R : α → ℝ := fun v ↦ (f' v : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hN
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hf₀_le_N_nat : f v₀ ≤ (syms.map f).sum := by
    have := sum_erase_eq_sub f hv₀; omega
  have hf₀_le_N : (f v₀ : ℝ) ≤ N := Nat.cast_le.mpr hf₀_le_N_nat
  set α₀ : ℝ := (f v₀ : ℝ) / N
  set q : ℝ := (f'₀ : ℝ) / N
  have hα₀_nonneg : 0 ≤ α₀ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)
  have hα₀_le_one : α₀ ≤ 1 := (div_le_one hN_pos).mpr hf₀_le_N
  have hq_nonneg : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)
  have hq_le_α₀ : q ≤ α₀ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (le_of_lt hN_pos)
  have hN'_nat : (syms.map f').sum + f v₀ = (syms.map f).sum + f'₀ :=
    list_sum_map_update_nat f hnodup hv₀ f'₀
  have hN'_real : ((syms.map f').sum : ℝ) = N * (1 - α₀ + q) := by
    have hcast : ((syms.map f').sum : ℝ) + (f v₀ : ℝ) = N + (f'₀ : ℝ) := by
      dsimp only [N]; exact_mod_cast hN'_nat
    dsimp only [α₀, q]
    field_simp [hN_ne]
    linarith
  have hperm : syms.Perm (v₀ :: syms.erase v₀) := List.perm_cons_erase hv₀
  have hfv_erase_eq : ∀ v ∈ syms.erase v₀, f' v = f v := fun v hv ↦ by
    have hne : v ≠ v₀ := fun h ↦ by
      subst h
      exact (List.nodup_cons.mp (hperm.nodup_iff.mp hnodup)).1 hv
    exact Function.update_of_ne hne f'₀ f
  have hupper_f := (huffman_entropy_bounds_nat hnodup f hN).2
  by_cases hα1 : α₀ = 1
  · -- Edge case `f v₀ = N` (all other frequencies are `0`), so `H(f) = 0` and `Z / N ≤ 1 ≤ 2 - q`.
    have hf₀_eq_N : f v₀ = (syms.map f).sum := by
      have : (f v₀ : ℝ) = ((syms.map f).sum : ℝ) := (div_eq_one_iff_eq hN_ne).mp hα1
      exact_mod_cast this
    have herase_zero : ∀ v ∈ syms.erase v₀, f v = 0 := by
      have hsum0 : ((syms.erase v₀).map f).sum = 0 := by
        have := sum_erase_eq_sub f hv₀; omega
      intro v hv
      have hmem : f v ∈ (syms.erase v₀).map f := List.mem_map.mpr ⟨v, hv, rfl⟩
      exact List.sum_eq_zero_iff.mp hsum0 (f v) hmem
    have hent_zero : empiricalEntropy fR syms = 0 := by
      have hsum_fR : (syms.map fR).sum = N := list_sum_map_nat_cast syms f
      exact empiricalEntropy_eq_zero_of_concentrated hv₀ (by rw [hsum_fR]; exact hN_ne)
        (by rw [hsum_fR]; dsimp only [fR, N]; exact_mod_cast hf₀_eq_N)
        (fun v hv ↦ by simp [fR, herase_zero v hv])
    rw [hent_zero, add_zero] at hupper_f
    have hnonneg : (0 : ℝ) ≤ (huffmanWeightedLen f' syms : ℝ) / N :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)
    have hq_le_one : q ≤ 1 := by linarith
    rw [sub_div]
    linarith
  · -- Main case `α₀ < 1`, so `N' = N * (1 - α₀ + q) > 0`.
    have hα_lt_one : α₀ < 1 := lt_of_le_of_ne hα₀_le_one hα1
    by_cases hα0 : α₀ = 0
    · -- Edge case `f v₀ = 0`, so `f'₀ = 0`, `f' = f`, `Z = 0`.
      have hf₀_zero : f v₀ = 0 := by
        have : (f v₀ : ℝ) = 0 := by
          have := (div_eq_zero_iff.mp hα0).resolve_right hN_ne
          exact this
        exact_mod_cast this
      have hf'₀_zero : f'₀ = 0 := by omega
      have hf'_eq : f' = f := by
        change Function.update f v₀ f'₀ = f
        rw [hf'₀_zero, ← hf₀_zero, Function.update_eq_self]
      have hq0 : q = 0 := by simp [q, hf'₀_zero]
      rw [show Function.update f v₀ f'₀ = f from hf'_eq, sub_self, zero_div]
      change (0 : ℝ) ≤ 2 - q
      linarith
    · have hα_pos : 0 < α₀ := lt_of_le_of_ne hα₀_nonneg (Ne.symm hα0)
      have hN'_pos_real : (0 : ℝ) < ((syms.map f').sum : ℝ) := by
        rw [hN'_real]
        have : 0 < 1 - α₀ + q := by linarith
        positivity
      have hN'_pos : 0 < (syms.map f').sum := Nat.cast_pos.mp hN'_pos_real
      have hlower_f' := (huffman_entropy_bounds_nat hnodup f' hN'_pos).1
      set N' : ℝ := ((syms.map f').sum : ℝ)
      have hN'_ne : N' ≠ 0 := ne_of_gt hN'_pos_real
      have hwpl_f : (huffmanWeightedLen f syms : ℝ) ≤ N * (1 + empiricalEntropy fR syms) := by
        rwa [div_le_iff₀ hN_pos, mul_comm] at hupper_f
      have hwpl_f' : N' * empiricalEntropy f'R syms ≤ (huffmanWeightedLen f' syms : ℝ) := by
        rwa [le_div_iff₀ hN'_pos_real, mul_comm] at hlower_f'
      -- Exact entropy difference identity: `(N * (1 + H(f)) - N' * H(f')) / N = Φ(α₀, q)`.
      have hsum_fR : (syms.map fR).sum = N := list_sum_map_nat_cast syms f
      have hsum_f'R : (syms.map f'R).sum = N' := list_sum_map_nat_cast syms f'
      have hNf : N * empiricalEntropy fR syms =
          -(f v₀ : ℝ) * Real.logb 2 α₀ -
            ((syms.erase v₀).map fun v ↦ (f v : ℝ) * Real.logb 2 ((f v : ℝ) / N)).sum := by
        have hsp := mul_empiricalEntropy_split (f := fR) hv₀ (by rw [hsum_fR]; exact hN_ne)
        simpa [hsum_fR, fR, α₀] using hsp
      have hNf' : N' * empiricalEntropy f'R syms =
          -(f'₀ : ℝ) * Real.logb 2 ((f'₀ : ℝ) / N') -
            ((syms.erase v₀).map fun v ↦ (f v : ℝ) * Real.logb 2 ((f v : ℝ) / N')).sum := by
        have hsp := mul_empiricalEntropy_split (f := f'R) hv₀ (by rw [hsum_f'R]; exact hN'_ne)
        have hcongr :
            ((syms.erase v₀).map fun v ↦ f'R v * Real.logb 2 (f'R v / N')) =
            ((syms.erase v₀).map fun v ↦ (f v : ℝ) * Real.logb 2 ((f v : ℝ) / N')) := by
          refine List.map_congr_left fun v hv ↦ ?_
          dsimp only [f'R]
          rw [hfv_erase_eq v hv]
        have hf'0 : f'R v₀ = (f'₀ : ℝ) := by simp [f'R, f']
        simpa [hsum_f'R, hf'0, hcongr] using hsp
      have herase_diff :
          ((syms.erase v₀).map fun v ↦ (f v : ℝ) * Real.logb 2 ((f v : ℝ) / N')).sum -
            ((syms.erase v₀).map fun v ↦ (f v : ℝ) * Real.logb 2 ((f v : ℝ) / N)).sum =
          -(N - (f v₀ : ℝ)) * Real.logb 2 (N' / N) := by
        rw [← list_sum_map_sub_real]
        have hcongr :
            ((syms.erase v₀).map fun v ↦
              (f v : ℝ) * Real.logb 2 ((f v : ℝ) / N') -
                (f v : ℝ) * Real.logb 2 ((f v : ℝ) / N)) =
            (syms.erase v₀).map fun v ↦ (-Real.logb 2 (N' / N)) * (f v : ℝ) := by
          refine List.map_congr_left fun v _ ↦ ?_
          rcases Nat.eq_zero_or_pos (f v) with hv0 | hv_pos
          · simp [hv0]
          · have hfv_ne : (f v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv_pos)
            rw [Real.logb_div hfv_ne hN'_ne, Real.logb_div hfv_ne hN_ne,
              Real.logb_div hN'_ne hN_ne]
            ring
        rw [hcongr, list_sum_map_mul_const, list_sum_map_nat_cast]
        have hsum_er : (((syms.erase v₀).map f).sum : ℝ) = N - (f v₀ : ℝ) := by
          have hnat := sum_erase_eq_sub f hv₀
          have hcast : (((syms.erase v₀).map f).sum : ℝ) + (f v₀ : ℝ) = N := by
            dsimp only [N]; exact_mod_cast hnat
          linarith
        rw [hsum_er]
        ring
      have hent_diff : (N * (1 + empiricalEntropy fR syms) - N' * empiricalEntropy f'R syms) / N =
          entropyDiffPhi α₀ q := by
        have hratio : N' / N = 1 - α₀ + q := by
          rw [hN'_real]; field_simp [hN_ne]
        have hq_term : (f'₀ : ℝ) * Real.logb 2 ((f'₀ : ℝ) / N') =
            N * (q * Real.logb 2 q - q * Real.logb 2 (1 - α₀ + q)) := by
          rcases Nat.eq_zero_or_pos f'₀ with hf0 | hf0_pos
          · simp [q, hf0]
          · have hf0_ne : (f'₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hf0_pos)
            have hq_ne : q ≠ 0 := div_ne_zero hf0_ne hN_ne
            have h1_ne : 1 - α₀ + q ≠ 0 := by linarith
            have hdiv : (f'₀ : ℝ) / N' = q / (1 - α₀ + q) := by
              rw [hN'_real]; dsimp only [q]; field_simp [hN_ne, h1_ne]
            rw [hdiv, Real.logb_div hq_ne h1_ne]
            dsimp only [q]
            field_simp [hN_ne]
        have hcomb_num :
            N * (1 + empiricalEntropy fR syms) - N' * empiricalEntropy f'R syms =
            N * entropyDiffPhi α₀ q := by
          have h1 : N * (1 + empiricalEntropy fR syms) - N' * empiricalEntropy f'R syms =
              N + N * empiricalEntropy fR syms - N' * empiricalEntropy f'R syms := by ring
          rw [h1, hNf, hNf']
          have h2 :
              N + (-(f v₀ : ℝ) * Real.logb 2 α₀ -
                  ((syms.erase v₀).map fun v ↦ (f v : ℝ) * Real.logb 2 ((f v : ℝ) / N)).sum) -
                (-(f'₀ : ℝ) * Real.logb 2 ((f'₀ : ℝ) / N') -
                  ((syms.erase v₀).map fun v ↦ (f v : ℝ) * Real.logb 2 ((f v : ℝ) / N')).sum) =
              N - (f v₀ : ℝ) * Real.logb 2 α₀ + (f'₀ : ℝ) * Real.logb 2 ((f'₀ : ℝ) / N') +
                (((syms.erase v₀).map fun v ↦ (f v : ℝ) * Real.logb 2 ((f v : ℝ) / N')).sum -
                  ((syms.erase v₀).map fun v ↦ (f v : ℝ) * Real.logb 2 ((f v : ℝ) / N)).sum) := by
            ring
          rw [h2, herase_diff, hratio, hq_term]
          unfold entropyDiffPhi
          have hf0_eq : (f v₀ : ℝ) = N * α₀ := by dsimp only [α₀]; field_simp [hN_ne]
          rw [hf0_eq]
          ring
        rw [hcomb_num]
        field_simp [hN_ne]
      have hZ_le_phi : ((huffmanWeightedLen f syms : ℝ) - (huffmanWeightedLen f' syms : ℝ)) / N ≤
          entropyDiffPhi α₀ q := by
        rw [← hent_diff]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hN_pos)
      exact le_trans hZ_le_phi (entropyDiffPhi_le hα_pos hα_lt_one hq_nonneg hq_le_α₀)

/-- Pointwise deterministic upper bound on `(C_CSF - C_FSF) / N`:
`(C_CSF - C_FSF) / N ≤ 2 * δ - δ * (f'₀ / N) + n / N - bε * (1 - α₀)`. -/
theorem csfCost_sub_fsfCost_div_le {α : Type} [DecidableEq α] {δ D_V bε : ℝ} (hδ : 0 ≤ δ)
    (f : α → ℕ) {syms : List α} (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length)
    (hN : 0 < (syms.map f).sum) {v₀ : α} (hv₀ : v₀ ∈ syms) {f'₀ : ℕ} (hle : f'₀ ≤ f v₀) :
    let N : ℝ := ((syms.map f).sum : ℝ)
    let α₀ : ℝ := (f v₀ : ℝ) / N
    (csfCost δ D_V f syms - fsfCost δ D_V bε f syms v₀ f'₀) / N ≤
      2 * δ - δ * ((f'₀ : ℝ) / N) + (syms.length : ℝ) / N - bε * (1 - α₀) := by
  intro N α₀
  have hN_pos : 0 < N := Nat.cast_pos.mpr hN
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  rw [csfCost_sub_fsfCost]
  have hw := huffmanWeightedLen_sub_update_div_le f hnodup hN hv₀ hle
  have hδw := mul_le_mul_of_nonneg_left hw hδ
  have hcb := div_le_div_of_nonneg_right (codebookCost_sub_update_le f hnodup h2 hv₀ hle)
    (le_of_lt hN_pos)
  have hfilt : bε * (N - (f v₀ : ℝ)) / N = bε * (1 - α₀) := by
    dsimp only [α₀]; field_simp [hN_ne]
  have hsplit :
      (δ * ((huffmanWeightedLen f syms : ℝ) -
          (huffmanWeightedLen (Function.update f v₀ f'₀) syms : ℝ)) +
        (codebookCost syms.length (huffmanMaxDepth f syms) -
          codebookCost syms.length (huffmanMaxDepth (Function.update f v₀ f'₀) syms)) -
        bε * (N - (f v₀ : ℝ))) / N =
      δ * (((huffmanWeightedLen f syms : ℝ) -
          (huffmanWeightedLen (Function.update f v₀ f'₀) syms : ℝ)) / N) +
        (codebookCost syms.length (huffmanMaxDepth f syms) -
          codebookCost syms.length (huffmanMaxDepth (Function.update f v₀ f'₀) syms)) / N -
        bε * (1 - α₀) := by
    rw [← hfilt]; ring
  rw [hsplit]
  linarith

/-- Sharp expected upper bound (`2 * δ - α * δ * ε + n / N - b(ε) * (1 - α)`), from which both
`main.tex:443-444` and `main.tex:446-447` follow immediately. -/
theorem autocsf_upper_bound_strong {α : Type} [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {syms : List α} (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length) (f : α → ℕ)
    (hN : 0 < (syms.map f).sum) {v₀ : α} (hv₀ : v₀ ∈ syms)
    {δ D_V ε : ℝ} (hδ : 0 ≤ δ) (b : ℝ → ℝ)
    {f'₀ : Ω → ℕ} (hf'₀_meas : Measurable f'₀) (hf'₀_le : ∀ ω, f'₀ ω ≤ f v₀)
    (hE : ∫ ω, (f'₀ ω : ℝ) ∂μ = ε * (f v₀ : ℝ)) :
    let N := (syms.map f).sum
    let α₀ : ℝ := (f v₀ : ℝ) / (N : ℝ)
    (∫ ω, (csfCost δ D_V f syms - fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω)) ∂μ) / (N : ℝ) ≤
      2 * δ - α₀ * δ * ε + (syms.length : ℝ) / (N : ℝ) - b ε * (1 - α₀) := by
  intro N α₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hint_fsf := integrable_fsfCost_of_le (μ := μ) δ D_V (b ε) f syms v₀ hf'₀_meas hf'₀_le
  have hint_f' := integrable_natCast_of_le (μ := μ) hf'₀_meas hf'₀_le
  have hpt : ∀ ω,
      (csfCost δ D_V f syms - fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω)) / (N : ℝ) ≤
      2 * δ - δ * ((f'₀ ω : ℝ) / (N : ℝ)) + (syms.length : ℝ) / (N : ℝ) - b ε * (1 - α₀) :=
    fun ω ↦ csfCost_sub_fsfCost_div_le hδ f hnodup h2 hN hv₀ (hf'₀_le ω)
  have hint_lhs : Integrable (fun ω ↦
      (csfCost δ D_V f syms - fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω)) / (N : ℝ)) μ :=
    ((integrable_const _).sub hint_fsf).div_const _
  have hint_rhs : Integrable (fun ω ↦
      2 * δ - δ * ((f'₀ ω : ℝ) / (N : ℝ)) + (syms.length : ℝ) / (N : ℝ) - b ε * (1 - α₀)) μ :=
    (((integrable_const _).sub ((hint_f'.div_const _).const_mul δ)).add (integrable_const _)).sub
      (integrable_const _)
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_div] at hint_le
  have hcalc_rhs :
      ∫ ω, (2 * δ - δ * ((f'₀ ω : ℝ) / (N : ℝ)) + (syms.length : ℝ) / (N : ℝ) -
        b ε * (1 - α₀)) ∂μ =
      2 * δ - α₀ * δ * ε + (syms.length : ℝ) / (N : ℝ) - b ε * (1 - α₀) := by
    have h1 : Integrable (fun ω ↦ δ * ((f'₀ ω : ℝ) / (N : ℝ))) μ :=
      (hint_f'.div_const _).const_mul δ
    have h2' : Integrable (fun ω ↦ 2 * δ - δ * ((f'₀ ω : ℝ) / (N : ℝ))) μ :=
      (integrable_const _).sub h1
    have h3 : Integrable
        (fun ω ↦ 2 * δ - δ * ((f'₀ ω : ℝ) / (N : ℝ)) + (syms.length : ℝ) / (N : ℝ)) μ :=
      h2'.add (integrable_const _)
    rw [integral_sub h3 (integrable_const _), integral_add h2' (integrable_const _),
      integral_sub (integrable_const _) h1, integral_const, integral_const, integral_const,
      integral_const_mul, integral_div, probReal_univ, hE]
    simp only [one_smul]
    dsimp only [α₀]
    field_simp [hN_ne]
  linarith

/-- **Theorem 4.4 (Intermediate Tight Form, `main.tex:443-444`)**:
`𝔼[C_CSF - C_FSF] / N ≤ 2 * δ - 2 * α * δ * ε * ((1 - α) / (3 - α)) + n / N - b(ε) * (1 - α)`. -/
theorem autocsf_upper_bound_tight {α : Type} [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {syms : List α} (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length) (f : α → ℕ)
    (hN : 0 < (syms.map f).sum) {v₀ : α} (hv₀ : v₀ ∈ syms)
    {δ D_V ε : ℝ} (hδ : 0 ≤ δ) (b : ℝ → ℝ)
    {f'₀ : Ω → ℕ} (hf'₀_meas : Measurable f'₀) (hf'₀_le : ∀ ω, f'₀ ω ≤ f v₀)
    (hE : ∫ ω, (f'₀ ω : ℝ) ∂μ = ε * (f v₀ : ℝ)) :
    let N := (syms.map f).sum
    let α₀ : ℝ := (f v₀ : ℝ) / (N : ℝ)
    (∫ ω, (csfCost δ D_V f syms - fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω)) ∂μ) / (N : ℝ) ≤
      2 * δ - 2 * α₀ * δ * ε * ((1 - α₀) / (3 - α₀)) +
        (syms.length : ℝ) / (N : ℝ) - b ε * (1 - α₀) := by
  intro N α₀
  have hstrong := autocsf_upper_bound_strong (D_V := D_V) hnodup h2 f hN hv₀ hδ b
    hf'₀_meas hf'₀_le hE
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hf₀_le_N : (f v₀ : ℝ) ≤ (N : ℝ) := by
    have := sum_erase_eq_sub f hv₀; exact_mod_cast (show f v₀ ≤ N by omega)
  have hα₀_nonneg : 0 ≤ α₀ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)
  have hα₀_le_one : α₀ ≤ 1 := (div_le_one hN_pos).mpr hf₀_le_N
  have hεα_nonneg : 0 ≤ α₀ * ε := by
    have hE_nonneg : 0 ≤ ∫ ω, (f'₀ ω : ℝ) ∂μ := integral_nonneg fun ω ↦ Nat.cast_nonneg _
    rw [hE] at hE_nonneg
    have : α₀ * ε = (ε * (f v₀ : ℝ)) / (N : ℝ) := by dsimp only [α₀]; ring
    rw [this]
    exact div_nonneg hE_nonneg (le_of_lt hN_pos)
  have hcoeff : 2 * ((1 - α₀) / (3 - α₀)) ≤ 1 := by
    have hden : 0 < 3 - α₀ := by linarith
    rw [mul_div_assoc', div_le_one hden]
    linarith
  have hmul : 2 * α₀ * δ * ε * ((1 - α₀) / (3 - α₀)) ≤ α₀ * δ * ε := by
    have h1 : 2 * α₀ * δ * ε * ((1 - α₀) / (3 - α₀)) =
        (α₀ * ε) * δ * (2 * ((1 - α₀) / (3 - α₀))) := by ring
    have h2' : α₀ * δ * ε = (α₀ * ε) * δ * 1 := by ring
    rw [h1, h2']
    exact mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hεα_nonneg hδ)
  linarith

/-- **Theorem 4.4 (`thm:upper-bound`, normalized form `main.tex:446-447`)**: expected bits-per-key
space savings upper bound for filter-augmented compressed static functions:
`𝔼[C_CSF - C_FSF] / N ≤ 2 * δ - (1 / 2) * α * δ * ε + n / N - b(ε) * (1 - α)`.
(See `autocsf_upper_bound_literal_false` regarding the omitted `/ N` factor on the filter term in
the theorem statement at `main.tex:362-363`.) -/
theorem autocsf_upper_bound {α : Type} [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {syms : List α} (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length) (f : α → ℕ)
    (hN : 0 < (syms.map f).sum) {v₀ : α} (hv₀ : v₀ ∈ syms)
    {δ D_V ε : ℝ} (hδ : 0 ≤ δ) (b : ℝ → ℝ)
    {f'₀ : Ω → ℕ} (hf'₀_meas : Measurable f'₀) (hf'₀_le : ∀ ω, f'₀ ω ≤ f v₀)
    (hE : ∫ ω, (f'₀ ω : ℝ) ∂μ = ε * (f v₀ : ℝ)) :
    let N := (syms.map f).sum
    let α₀ : ℝ := (f v₀ : ℝ) / (N : ℝ)
    (∫ ω, (csfCost δ D_V f syms - fsfCost δ D_V (b ε) f syms v₀ (f'₀ ω)) ∂μ) / (N : ℝ) ≤
      autocsfUpperBound α₀ δ ε (b ε) syms.length N := by
  intro N α₀
  have hstrong := autocsf_upper_bound_strong (D_V := D_V) hnodup h2 f hN hv₀ hδ b
    hf'₀_meas hf'₀_le hE
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hεα_nonneg : 0 ≤ α₀ * ε := by
    have hE_nonneg : 0 ≤ ∫ ω, (f'₀ ω : ℝ) ∂μ := integral_nonneg fun ω ↦ Nat.cast_nonneg _
    rw [hE] at hE_nonneg
    have : α₀ * ε = (ε * (f v₀ : ℝ)) / (N : ℝ) := by dsimp only [α₀]; ring
    rw [this]
    exact div_nonneg hE_nonneg (le_of_lt hN_pos)
  exact le_trans hstrong (autocsfUpperBound_ge_of_strong hεα_nonneg hδ)

/-- Positivity of the bound gap (`main.tex:458-460`): for `δ > 0`, `α ∈ [0, 1]`, and `ε ≥ 0`,
both the asymptotic gap `2δ + (1/2)αδε - αδ` and the full gap
`autocsfUpperBound - autocsfLowerBound` are strictly positive. -/
theorem autocsf_bound_gap_pos {α δ ε b : ℝ} {n N : ℕ}
    (hδ : 0 < δ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hε : 0 ≤ ε) :
    0 < 2 * δ + (1 / 2 : ℝ) * α * δ * ε - α * δ ∧
      autocsfLowerBound α δ ε b n N < autocsfUpperBound α δ ε b n N := by
  have h1 : 0 < 2 * δ + (1 / 2 : ℝ) * α * δ * ε - α * δ := by
    have h2 : 0 ≤ (1 / 2 : ℝ) * α * δ * ε := by positivity
    nlinarith
  have h2 : 0 ≤ 2 * ((n : ℝ) / (N : ℝ)) := by positivity
  have hsub := autocsfUpperBound_sub_autocsfLowerBound α δ ε b n N
  exact ⟨h1, by linarith⟩

end UpperBound

/-! ### Part 4: Key-Value Filter-Oracle Bridge (`main.tex:150, 260-265, 286, 329`) -/

section FilterOracleBridge

/-- Frequency of value `v` in a finite key-value dataset `kv : K → V`. -/
def valueFreq {K V : Type*} [Fintype K] [DecidableEq V] (kv : K → V) (v : V) : ℕ :=
  (Finset.univ.filter fun k ↦ kv k = v).card

/-- The value frequencies summed over a duplicate-free alphabet covering `kv` equal `|K|`. -/
theorem sum_valueFreq_eq_card {K V : Type*} [Fintype K] [DecidableEq V]
    (kv : K → V) {syms : List V} (hnodup : syms.Nodup) (hcov : ∀ k : K, kv k ∈ syms) :
    (syms.map (valueFreq kv)).sum = Fintype.card K := by
  have h1 : (syms.map (valueFreq kv)).sum = ∑ v ∈ syms.toFinset, valueFreq kv v := by
    rw [← List.sum_toFinset _ hnodup]
  rw [h1]
  have hmaps : ((Finset.univ : Finset K) : Set K).MapsTo kv (syms.toFinset : Set V) := fun k _ ↦
    List.mem_toFinset.mpr (hcov k)
  simpa [valueFreq] using (Finset.card_eq_sum_card_fiberwise hmaps).symm

/-- Measurability of the false-positive count `falsePositiveCount kv v₀ inFilter` when each
key's filter-positive event is measurable. -/
theorem measurable_falsePositiveCount {K V Ω : Type*} [Fintype K] [DecidableEq V]
    [MeasurableSpace Ω] (kv : K → V) (v₀ : V) {inFilter : Ω → K → Bool}
    (hmeas : ∀ k, MeasurableSet {ω | inFilter ω k = true}) :
    Measurable (falsePositiveCount kv v₀ inFilter) := by
  have heq : falsePositiveCount kv v₀ inFilter = fun ω ↦
      ∑ k ∈ Finset.univ.filter (fun k ↦ kv k = v₀),
        ({ω' | inFilter ω' k = true}).indicator (fun _ ↦ (1 : ℕ)) ω :=
    funext fun ω ↦ falsePositiveCount_eq_sum_indicator kv v₀ inFilter ω
  rw [heq]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact measurable_const.indicator (hmeas k)

/-- Linearity of expectation for majority false positives (`main.tex:331`): if every majority key
has false-positive probability `ε`, then `𝔼[falsePositiveCount] = ε * valueFreq kv v₀`. -/
theorem integral_falsePositiveCount {K V Ω : Type*} [Fintype K] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (kv : K → V) (v₀ : V) {inFilter : Ω → K → Bool} {ε : ℝ}
    (hmeas : ∀ k, MeasurableSet {ω | inFilter ω k = true})
    (hfpr : ∀ k, kv k = v₀ → μ.real {ω | inFilter ω k = true} = ε) :
    ∫ ω, (falsePositiveCount kv v₀ inFilter ω : ℝ) ∂μ = ε * (valueFreq kv v₀ : ℝ) := by
  have hsum_eq : (fun ω ↦ (falsePositiveCount kv v₀ inFilter ω : ℝ)) = fun ω ↦
      ∑ k ∈ Finset.univ.filter (fun k ↦ kv k = v₀),
        ({ω' | inFilter ω' k = true}).indicator (fun _ ↦ (1 : ℝ)) ω :=
    funext fun ω ↦ falsePositiveCount_cast_eq_sum_indicator kv v₀ inFilter ω
  rw [hsum_eq, integral_finsetSum]
  · have hcongr : ∑ k ∈ Finset.univ.filter (fun k ↦ kv k = v₀),
        ∫ ω, ({ω' | inFilter ω' k = true}).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
        ∑ _k ∈ Finset.univ.filter (fun k ↦ kv k = v₀), ε := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_indicator_const (1 : ℝ) (hmeas k), smul_eq_mul, mul_one]
      exact hfpr k (Finset.mem_filter.mp hk).2
    rw [hcongr]
    simp [valueFreq, mul_comm]
  · intro k _
    exact (integrable_const (1 : ℝ)).indicator (hmeas k)

/-- End-to-end **Theorem 4.2** directly on a finite key-value dataset `kv : K → V` and a
randomized set-membership filter `inFilter : Ω → K → Bool` with per-key false-positive rate `ε`. -/
theorem autocsf_lower_bound_of_filter {K : Type*} {V : Type} [Fintype K] [Nonempty K]
    [DecidableEq V] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (kv : K → V) {syms : List V} (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length)
    (hcov : ∀ k : K, kv k ∈ syms) {v₀ : V} (hv₀ : v₀ ∈ syms)
    {δ D_V ε : ℝ} (hδ : 0 ≤ δ) (b : ℝ → ℝ) {inFilter : Ω → K → Bool}
    (hmeas : ∀ k, MeasurableSet {ω | inFilter ω k = true})
    (hfpr : ∀ k, kv k = v₀ → μ.real {ω | inFilter ω k = true} = ε) :
    let f := valueFreq kv
    let N := Fintype.card K
    let α₀ : ℝ := (f v₀ : ℝ) / (N : ℝ)
    autocsfLowerBound α₀ δ ε (b ε) syms.length N ≤
      (csfCost δ D_V f syms -
        ∫ ω, fsfCost δ D_V (b ε) f syms v₀ (falsePositiveCount kv v₀ inFilter ω) ∂μ) / (N : ℝ) := by
  intro f N α₀
  have hsum : (syms.map f).sum = N := sum_valueFreq_eq_card kv hnodup hcov
  have hN_pos : 0 < (syms.map f).sum := by rw [hsum]; exact Fintype.card_pos
  have hlb := autocsf_lower_bound (μ := μ) (D_V := D_V) hnodup h2 f hN_pos hv₀ hδ b
    (measurable_falsePositiveCount kv v₀ hmeas)
    (fun ω ↦ falsePositiveCount_le kv v₀ inFilter ω)
    (integral_falsePositiveCount kv v₀ hmeas hfpr)
  simpa [f, N, α₀, hsum] using hlb

/-- End-to-end **Theorem 4.4** (normalized form) directly on a finite key-value dataset
`kv : K → V` and a randomized set-membership filter `inFilter : Ω → K → Bool`. -/
theorem autocsf_upper_bound_of_filter {K : Type*} {V : Type} [Fintype K] [Nonempty K]
    [DecidableEq V] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (kv : K → V) {syms : List V} (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length)
    (hcov : ∀ k : K, kv k ∈ syms) {v₀ : V} (hv₀ : v₀ ∈ syms)
    {δ D_V ε : ℝ} (hδ : 0 ≤ δ) (b : ℝ → ℝ) {inFilter : Ω → K → Bool}
    (hmeas : ∀ k, MeasurableSet {ω | inFilter ω k = true})
    (hfpr : ∀ k, kv k = v₀ → μ.real {ω | inFilter ω k = true} = ε) :
    let f := valueFreq kv
    let N := Fintype.card K
    let α₀ : ℝ := (f v₀ : ℝ) / (N : ℝ)
    (∫ ω, (csfCost δ D_V f syms -
      fsfCost δ D_V (b ε) f syms v₀ (falsePositiveCount kv v₀ inFilter ω)) ∂μ) / (N : ℝ) ≤
      autocsfUpperBound α₀ δ ε (b ε) syms.length N := by
  intro f N α₀
  have hsum : (syms.map f).sum = N := sum_valueFreq_eq_card kv hnodup hcov
  have hN_pos : 0 < (syms.map f).sum := by rw [hsum]; exact Fintype.card_pos
  have hub := autocsf_upper_bound (μ := μ) (D_V := D_V) hnodup h2 f hN_pos hv₀ hδ b
    (measurable_falsePositiveCount kv v₀ hmeas)
    (fun ω ↦ falsePositiveCount_le kv v₀ inFilter ω)
    (integral_falsePositiveCount kv v₀ hmeas hfpr)
  simpa [f, N, α₀, hsum] using hub

end FilterOracleBridge

/-! ### Part 5: Joint Non-Vacuity Witness and Formalization-Note Counterexamples -/

section WitnessesAndCounterexamples

/-- **Joint Non-Vacuity Witness**: concrete non-degenerate intended-domain instance (`20` keys,
`3` distinct values with dominant ratio `α = 9/10`, `δ = 1.089` for 3-hash CSF, randomized filter
on `Ω = Bool` with uniform probability measure and `ε = 1/2`, filter cost `b = 1`) simultaneously
inhabiting exact filter query recovery (`fsfQuery_eq`), Algorithm 1's strict savings criterion
(`autocsfDecision`), and Theorems 4.1–4.4. -/
theorem autocsf_joint_nonvacuity_witness :
    let kv : Fin 20 → Fin 3 := fun k ↦ if k.1 < 18 then 0 else if k.1 < 19 then 1 else 2
    let syms : List (Fin 3) := List.finRange 3
    let inFilter : Bool → Fin 20 → Bool := fun ω k ↦ if kv k ≠ 0 then true else ω
    let μ : Measure Bool :=
      (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
    let δ : ℝ := 1089 / 1000
    let b : ℝ → ℝ := fun _ ↦ 1
    IsProbabilityMeasure μ ∧
      syms.Nodup ∧ 2 ≤ syms.length ∧ (∀ k, kv k ∈ syms) ∧ (0 : Fin 3) ∈ syms ∧
      (∀ ω k, fsfQuery (inFilter ω) kv 0 k = kv k) ∧
      (∀ k, kv k = 0 → μ.real {ω | inFilter ω k = true} = 1 / 2) ∧
      autocsfDecision ((valueFreq kv 0 : ℝ) / (Fintype.card (Fin 20) : ℝ)) δ (1 / 2) (b (1 / 2))
        syms.length (Fintype.card (Fin 20)) ∧
      ∫ ω, fsfCost δ 0 (b (1 / 2)) (valueFreq kv) syms 0
          (falsePositiveCount kv 0 inFilter ω) ∂μ <
        csfCost δ 0 (valueFreq kv) syms := by
  intro kv syms inFilter μ δ b
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hnodup : syms.Nodup := List.nodup_finRange 3
  have h2 : 2 ≤ syms.length := by decide
  have hcov : ∀ k, kv k ∈ syms := fun k ↦ List.mem_finRange (kv k)
  have hv₀ : (0 : Fin 3) ∈ syms := List.mem_finRange 0
  have hquery : ∀ ω k, fsfQuery (inFilter ω) kv 0 k = kv k := fun ω k ↦
    fsfQuery_eq (fun k' hk' ↦ by simp [inFilter, hk']) (fun _ _ ↦ rfl) k
  have hfpr : ∀ k, kv k = 0 → μ.real {ω | inFilter ω k = true} = 1 / 2 := by
    intro k hk
    have hset : {ω : Bool | inFilter ω k = true} = {true} := by
      ext ω
      simp [inFilter, hk]
    rw [hset, Measure.real]
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton true), Set.indicator_singleton,
      smul_eq_mul]
    norm_num
  have hfreq0 : valueFreq kv 0 = 18 := by decide
  have hcard : Fintype.card (Fin 20) = 20 := Fintype.card_fin 20
  have hlen : syms.length = 3 := by decide
  have hdec : autocsfDecision ((valueFreq kv 0 : ℝ) / (Fintype.card (Fin 20) : ℝ)) δ (1 / 2)
      (b (1 / 2)) syms.length (Fintype.card (Fin 20)) := by
    rw [autocsfDecision_pos_iff, hfreq0, hcard, hlen]
    norm_num [δ, b]
  have hsum : (syms.map (valueFreq kv)).sum = 20 := by
    simpa [hcard] using sum_valueFreq_eq_card kv hnodup hcov
  have hN_pos : 0 < (syms.map (valueFreq kv)).sum := by omega
  have hmeas : ∀ k, MeasurableSet {ω : Bool | inFilter ω k = true} := fun _ ↦
    MeasurableSet.of_discrete
  have hdec' : autocsfDecision ((valueFreq kv 0 : ℝ) / ((syms.map (valueFreq kv)).sum : ℝ))
      δ (1 / 2) (b (1 / 2)) syms.length (syms.map (valueFreq kv)).sum := by
    simpa [hsum, hcard] using hdec
  have hsaves : ∫ ω, fsfCost δ 0 (b (1 / 2)) (valueFreq kv) syms 0
      (falsePositiveCount kv 0 inFilter ω) ∂μ < csfCost δ 0 (valueFreq kv) syms :=
    autocsf_decision_saves_space (μ := μ) hnodup h2 (valueFreq kv) hN_pos hv₀
      (by norm_num [δ]) b (measurable_falsePositiveCount kv 0 hmeas)
      (fun ω ↦ falsePositiveCount_le kv 0 inFilter ω)
      (integral_falsePositiveCount kv 0 hmeas hfpr) hdec'
  exact ⟨hprob, hnodup, h2, hcov, hv₀, hquery, hfpr, hdec, hsaves⟩

private lemma one_le_leaves_length {α : Type*} (T : CodeTree α) : 1 ≤ T.leaves.length := by
  induction T with
  | leaf _ => simp [CodeTree.leaves]
  | branch _ _ ih _ => simp [CodeTree.leaves]; omega

/-- Helper computing exact Huffman weighted path length and max depth on any `2`-symbol
distribution `g : Fin 2 → ℕ`. -/
private lemma huffman_fin2 (g : Fin 2 → ℕ) :
    huffmanWeightedLen g (List.finRange 2) = g 0 + g 1 ∧
      huffmanMaxDepth g (List.finRange 2) = 1 := by
  have hne : List.finRange 2 ≠ [] := by decide
  obtain ⟨T, hT, hbuild, _⟩ := huffman_spec (w := g) hne (fun _ _ ↦ Nat.zero_le _)
  have hperm : T.leaves.Perm [0, 1] := by
    simpa [List.finRange] using hbuild.leaves_perm
  have hlen : T.leaves.length = 2 := by simpa using hperm.length_eq
  cases T with
  | leaf a => simp [CodeTree.leaves] at hlen
  | branch l r =>
    have hl_pos : 1 ≤ l.leaves.length := one_le_leaves_length l
    have hr_pos : 1 ≤ r.leaves.length := one_le_leaves_length r
    simp only [CodeTree.leaves, List.length_append] at hlen
    cases l with
    | branch l₁ l₂ =>
      have := one_le_leaves_length l₁
      have := one_le_leaves_length l₂
      simp [CodeTree.leaves] at hlen; omega
    | leaf a =>
      cases r with
      | branch r₁ r₂ =>
        have := one_le_leaves_length r₁
        have := one_le_leaves_length r₂
        simp [CodeTree.leaves] at hlen; omega
      | leaf b =>
        have hsum : g a + g b = g 0 + g 1 := by
          have h := (hperm.map g).sum_eq
          simpa [CodeTree.leaves] using h
        rw [huffmanWeightedLen_eq_of_huffman hT, huffmanMaxDepth_eq_of_huffman hT]
        simp [CodeTree.weightedPathLength, CodeTree.weight, CodeTree.maxDepth, hsum]

/-- **Formalization-Note Counterexample (`main.tex:362-363`)**: refutes the literal unnormalized
right-hand side of Theorem 4.4 (`autocsfLiteralUpperBound`, which writes `- b(ε) (N - f₀)` instead
of `- b(ε) (1 - α)`). On `n = 2`, `N = 100`, `f = ![80, 20]` (`α = 4/5`), `δ = 1`, `ε = 1/2`,
`b(ε) = 1`, and deterministic `f'₀ = 40`, the exact expected bits-per-key savings is `1 / 5` while
`autocsfLiteralUpperBound` evaluates to `-909 / 50 < 1 / 5`. -/
theorem autocsf_upper_bound_literal_false :
    let f : Fin 2 → ℕ := ![80, 20]
    let syms : List (Fin 2) := List.finRange 2
    let μ : Measure Unit := Measure.dirac ()
    let f'₀ : Unit → ℕ := fun _ ↦ 40
    let N := (syms.map f).sum
    let α₀ : ℝ := (f 0 : ℝ) / (N : ℝ)
    IsProbabilityMeasure μ ∧
      syms.Nodup ∧ 2 ≤ syms.length ∧ (0 : Fin 2) ∈ syms ∧ 0 < N ∧
      (∀ i : Fin 2, f i ≤ f 0) ∧ (∀ ω, f'₀ ω ≤ f 0) ∧
      (∫ ω, (f'₀ ω : ℝ) ∂μ = (1 / 2 : ℝ) * (f 0 : ℝ)) ∧
      autocsfLiteralUpperBound α₀ 1 (1 / 2) 1 syms.length N (f 0) <
        (∫ ω, (csfCost 1 0 f syms - fsfCost 1 0 1 f syms 0 (f'₀ ω)) ∂μ) / (N : ℝ) := by
  intro f syms μ f'₀ N α₀
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hN_eq : N = 100 := by decide
  have hf0_eq : f 0 = 80 := by decide
  have hlen_eq : syms.length = 2 := by decide
  have h1 := huffman_fin2 f
  have h2 := huffman_fin2 (Function.update f 0 40)
  have hwpl_f : huffmanWeightedLen f syms = 100 := by
    rw [h1.1]; decide
  have hdep_f : huffmanMaxDepth f syms = 1 := h1.2
  have hwpl_f' : huffmanWeightedLen (Function.update f 0 40) syms = 60 := by
    rw [h2.1]; decide
  have hdep_f' : huffmanMaxDepth (Function.update f 0 40) syms = 1 := h2.2
  have hcsf : csfCost 1 0 f syms = 100 := by
    rw [csfCost_eq_clog, hwpl_f, hdep_f, hlen_eq]
    norm_num
  have hfsf : fsfCost 1 0 1 f syms 0 40 = 80 := by
    rw [fsfCost_eq_clog, hwpl_f', hdep_f', hlen_eq, show (syms.map f).sum = 100 from hN_eq, hf0_eq]
    norm_num
  have hE : ∫ ω, (f'₀ ω : ℝ) ∂μ = (1 / 2 : ℝ) * (f 0 : ℝ) := by
    simp only [f'₀, integral_const, probReal_univ, one_smul, hf0_eq]
    norm_num
  have hgap : autocsfLiteralUpperBound α₀ 1 (1 / 2) 1 syms.length N (f 0) <
      (∫ ω, (csfCost 1 0 f syms - fsfCost 1 0 1 f syms 0 (f'₀ ω)) ∂μ) / (N : ℝ) := by
    simp only [f'₀, hcsf, hfsf, integral_const, probReal_univ, one_smul]
    have hlit := autocsfLiteralUpperBound_add_filter α₀ 1 (1 / 2) 1 syms.length N (f 0)
    dsimp only [α₀] at hlit ⊢
    rw [hN_eq, hf0_eq, hlen_eq] at hlit ⊢
    norm_num at hlit ⊢
    linarith
  exact ⟨hprob, List.nodup_finRange 2, by decide, List.mem_finRange 0, by omega,
    by decide, fun _ ↦ by decide, hE, hgap⟩

/-- **Formalization-Note Counterexample (`main.tex:445-447`)**: the direct algebraic simplification
from `2 * ((1 - α) / (3 - α))` to `1 / 2` used to pass from `main.tex:443` to `main.tex:446` does
not hold in the needed direction whenever `α ∈ (1 / 3, 3)` (for instance at `α = 1 / 2`, where
`2 * ((1 - 1 / 2) / (3 - 1 / 2)) = 2 / 5 < 1 / 2`). Theorem `autocsf_upper_bound` proves the
conclusion via `entropyDiffPhi_le` (`Φ(α, q) ≤ 2 - q`). -/
theorem autocsf_intermediate_coeff_false :
    (∀ α : ℝ, 1 / 3 < α → α < 3 → 2 * ((1 - α) / (3 - α)) < 1 / 2) ∧
      2 * ((1 - (1 / 2 : ℝ)) / (3 - (1 / 2 : ℝ))) < 1 / 2 := by
  constructor
  · intro α h1 h3
    have hden : 0 < 3 - α := by linarith
    rw [mul_div_assoc', div_lt_iff₀ hden]
    linarith
  · norm_num

end WitnessesAndCounterexamples

end Papers.arxiv_2603_24882
