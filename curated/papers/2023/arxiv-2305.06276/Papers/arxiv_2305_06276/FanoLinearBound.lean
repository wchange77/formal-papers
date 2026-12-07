/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot, Yi Liu, Olivier Rioul, Wei
   Cheng, Sylvain Guilley, "Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma
   for Min-Entropy", arXiv:2305.06276 (v1), https://arxiv.org/abs/2305.06276. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2305_06276.Defs

import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Generalized Fano's Equality at Order $\infty$ and the Linear Bound

Formalizes Sections 2.3 and 3 and Appendices B–C of Béguinot, Liu, Rioul, Cheng, and Guilley
(`arXiv:2305.06276v1`) under standard Lean axioms: Sibson/max-information identities,
Generalized Fano's inequality (Theorem 1), Lemmas 1–2 and Proposition 1, Generalized Fano's
equality at $\alpha = +\infty$ (Theorem 2), DPI, i.i.d. additivity, the linear bound
(Theorem 3), and Remarks 1–2.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Filter

namespace Papers.arxiv_2305_06276

section Helpers

private lemma ite_t {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_f {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma measurable_sup' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · simpa [Finset.sup'_insert ht] using (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aestronglyMeasurable_sup' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have h : AEStronglyMeasurable (fun ω ↦ max (f a ω) (t.sup' ht fun i ↦ f i ω)) μ :=
        (hf a (Finset.mem_insert_self a t)).sup
          (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sup'_insert ht] using h

private lemma integrable_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_sum_fun t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma mul_sup'_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : c * s.sup' hs f = s.sup' hs (fun i ↦ c * f i) := by
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' (f := f) hi) hc)
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hfi]; exact Finset.le_sup' (f := fun j ↦ c * f j) hi

private lemma prod_rpow_nn {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma sup'_ite_nn {ι : Type*} [Fintype ι] [Nonempty ι] (P : ι → Prop) [DecidablePred P]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ if P i then f i else 0) :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  le_trans (by split_ifs <;> [exact hf i₀; exact le_rfl])
    (Finset.le_sup' (f := fun i ↦ if P i then f i else 0) (Finset.mem_univ i₀))

private lemma integrable_prod_of_norm_one {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]
    {μT : Measure T} [IsProbabilityMeasure μT] {μY : Measure Y} [SigmaFinite μY]
    {f : T × Y → ℝ} (hmeas : Measurable f) (hnn : ∀ p, 0 ≤ f p)
    (hint : ∀ t, Integrable (fun y ↦ f (t, y)) μY) (hnorm : ∀ t, ∫ y, f (t, y) ∂μY = 1) :
    Integrable f (μT.prod μY) := by
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hint, ?_⟩
  have : (fun t ↦ ∫ y, ‖f (t, y)‖ ∂μY) = fun _ ↦ (1 : ℝ) := by
    ext t; simp_rw [Real.norm_of_nonneg (hnn (t, _))]; exact hnorm t
  rw [this]; exact integrable_const 1

private lemma integrable_sup'_ite {Ω ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (P : ι → Prop) [DecidablePred P] (f : ι → Ω → ℝ)
    (hnn : ∀ i ω, 0 ≤ f i ω) (hint : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ if P i then f i ω else 0)) μ :=
  (integrable_sum_fun Finset.univ fun i _ ↦ hint i).mono'
    (aestronglyMeasurable_sup' Finset.univ_nonempty fun i _ ↦ by
      split_ifs <;> [exact (hint i).aestronglyMeasurable; exact aestronglyMeasurable_const])
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sup'_ite_nn P (fun i ↦ f i ω) (fun i ↦ hnn i ω))]
      exact Finset.sup'_le _ _ fun i _ ↦ by
        split_ifs
        · exact Finset.single_le_sum (fun j _ ↦ hnn j ω) (Finset.mem_univ i)
        · exact Finset.sum_nonneg fun j _ ↦ hnn j ω)

private lemma one_le_integral_sup'_ite {X Y : Type*} [Fintype X] [Nonempty X] [MeasurableSpace Y]
    {μY : Measure Y} (p : PMF X) (f : X → Y → ℝ) (hnn : ∀ x y, 0 ≤ f x y)
    (hint : ∀ x, Integrable (f x) μY) (hnorm : ∀ x, ∫ y, f x y ∂μY = 1) :
    (1 : ℝ) ≤ ∫ y, Finset.univ.sup' Finset.univ_nonempty
      (fun x ↦ if 0 < (p x).toReal then f x y else 0) ∂μY := by
  obtain ⟨x₀, hx₀⟩ := exists_eq_maxProb p
  have hx₀p : 0 < (p x₀).toReal := hx₀.symm ▸ maxProb_pos p
  rw [← hnorm x₀]
  exact integral_mono (hint x₀)
    (integrable_sup'_ite (fun x ↦ 0 < (p x).toReal) f hnn hint) fun y ↦ by
      have := Finset.le_sup' (f := fun x ↦ if 0 < (p x).toReal then f x y else 0)
        (Finset.mem_univ x₀)
      rwa [ite_t hx₀p] at this

private lemma rpow_weighted_sum_le_sup' {X : Type*} [Fintype X] [Nonempty X] (p : PMF X)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) {α : ℝ} (hα : 0 < α) :
    (∑ x : X, (p x).toReal * f x ^ α) ^ α⁻¹ ≤ Finset.univ.sup' Finset.univ_nonempty f := by
  set M := Finset.univ.sup' Finset.univ_nonempty f
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hM : 0 ≤ M := (hf x₀).trans (Finset.le_sup' (f := f) (Finset.mem_univ x₀))
  have hsum : ∑ x : X, (p x).toReal * f x ^ α ≤ M ^ α := calc
    ∑ x : X, (p x).toReal * f x ^ α
      ≤ ∑ x : X, (p x).toReal * M ^ α := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hf x)
          (Finset.le_sup' (f := f) (Finset.mem_univ x)) hα.le) ENNReal.toReal_nonneg
    _ = M ^ α := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
  calc
    (∑ x : X, (p x).toReal * f x ^ α) ^ α⁻¹ ≤ (M ^ α) ^ α⁻¹ :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hf x) _)) hsum (inv_pos.mpr hα).le
    _ = M := by rw [← Real.rpow_mul hM, mul_inv_cancel₀ hα.ne', Real.rpow_one]

private lemma pmf_rpow_jensen {X : Type*} [Fintype X] (p : PMF X) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) {α : ℝ} (hα₀ : 0 < α) :
    (1 ≤ α → (∑ x : X, (p x).toReal * f x) ^ α ≤ ∑ x : X, (p x).toReal * f x ^ α) ∧
    (α ≤ 1 → ∑ x : X, (p x).toReal * f x ^ α ≤ (∑ x : X, (p x).toReal * f x) ^ α) :=
  ⟨fun h ↦ by
    have hle : (∑ x : X, (p x).toReal • f x) ^ α ≤ ∑ x : X, (p x).toReal • f x ^ α :=
      (convexOn_rpow h).map_sum_le (fun _ _ ↦ ENNReal.toReal_nonneg) (sum_pmf_toReal p)
        (fun x _ ↦ hf x)
    simpa [smul_eq_mul] using hle,
   fun h ↦ by
    have hle : ∑ x : X, (p x).toReal • f x ^ α ≤ (∑ x : X, (p x).toReal • f x) ^ α :=
      (Real.concaveOn_rpow hα₀.le h).le_map_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (sum_pmf_toReal p) (fun x _ ↦ hf x)
    simpa [smul_eq_mul] using hle⟩

private lemma pmf_bind_toReal {U X : Type*} [Fintype U] (pU : PMF U) (pXU : U → PMF X) (x : X) :
    ((pU.bind pXU) x).toReal = ∑ u : U, (pU u).toReal * (pXU u x).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun u _ ↦ ENNReal.mul_ne_top (pU.apply_ne_top u) ((pXU u).apply_ne_top x)]
  exact Finset.sum_congr rfl fun u _ ↦ ENNReal.toReal_mul

private lemma sum_ite_pos_rpow {A : Type*} [Fintype A] (p : PMF A) (f : A → ℝ) (α : ℝ) :
    (∑ a : A, if 0 < (p a).toReal then f a ^ α * (p a).toReal else 0) =
      ∑ a : A, (p a).toReal * f a ^ α :=
  Finset.sum_congr rfl fun a _ ↦ by
    split_ifs with ha
    · ring
    · simp [le_antisymm (not_lt.mp ha) ENNReal.toReal_nonneg]

private lemma tendsto_div_sub_one : Tendsto (fun α : ℝ ↦ α / (α - 1)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun α : ℝ ↦ (1 - α⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_inv_atTop_zero).inv₀ (by norm_num)
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
  field_simp [show α ≠ 0 by linarith, show α - 1 ≠ 0 by linarith]

private lemma rpow_scale_pow {a q α : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hα : α ≠ 0) :
    (a * q ^ ((1 - α) / α)) ^ α = a ^ α * q ^ (1 - α) := by
  rw [Real.mul_rpow ha (Real.rpow_nonneg hq _), ← Real.rpow_mul hq, div_mul_cancel₀ _ hα]

private lemma integrable_rpow_wsum {A Ω : Type*} [Fintype A] [Nonempty A] [MeasurableSpace Ω]
    {μ : Measure Ω} (p : Ω → PMF A) (hp : ∀ a, AEMeasurable (fun ω ↦ (p ω a).toReal) μ)
    (f : A → Ω → ℝ) (hf_nn : ∀ a ω, 0 ≤ f a ω) (hf_i : ∀ a, Integrable (f a) μ)
    {α : ℝ} (hα₀ : 0 < α) :
    Integrable (fun ω ↦ (∑ a : A, (p ω a).toReal * f a ω ^ α) ^ α⁻¹) μ :=
  (integrable_sum_fun Finset.univ fun a _ ↦ hf_i a).mono'
    ((Finset.aemeasurable_fun_sum Finset.univ fun a _ ↦
      (hp a).mul ((hf_i a).aemeasurable.pow_const α)).pow_const α⁻¹).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun a _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hf_nn a ω) _)) _)]
      exact (rpow_weighted_sum_le_sup' (p ω) (fun a ↦ f a ω) (fun a ↦ hf_nn a ω) hα₀).trans
        (Finset.sup'_le _ _ fun a _ ↦ Finset.single_le_sum (fun b _ ↦ hf_nn b ω)
          (Finset.mem_univ a)))

private lemma inv_card_rpow_le_integral_wsum {A Y : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace Y] {μY : Measure Y} (p : PMF A) (f : A → Y → ℝ)
    (hnn : ∀ a y, 0 ≤ f a y) (hint : ∀ a, Integrable (f a) μY)
    (hnorm : ∀ a, ∫ y, f a y ∂μY = 1) {α : ℝ} (hα₀ : 0 < α) :
    ((Fintype.card A : ℝ)⁻¹) ^ α⁻¹ ≤ ∫ y, (∑ a : A, (p a).toReal * f a y ^ α) ^ α⁻¹ ∂μY := by
  obtain ⟨a₀, ha₀⟩ := exists_eq_maxProb p
  have hM : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha₀_ge : (Fintype.card A : ℝ)⁻¹ ≤ (p a₀).toReal := ha₀ ▸ inv_card_le_maxProb p
  have hle := integral_mono ((hint a₀).const_mul (((Fintype.card A : ℝ)⁻¹) ^ α⁻¹))
    (integrable_rpow_wsum (fun _ ↦ p) (fun _ ↦ aemeasurable_const) f hnn hint hα₀) fun y ↦ by
      have h1 : ((Fintype.card A : ℝ)⁻¹) ^ α⁻¹ * f a₀ y =
          ((Fintype.card A : ℝ)⁻¹ * f a₀ y ^ α) ^ α⁻¹ := by
        rw [Real.mul_rpow (inv_pos.mpr hM).le (Real.rpow_nonneg (hnn a₀ y) _),
          ← Real.rpow_mul (hnn a₀ y), mul_inv_cancel₀ hα₀.ne', Real.rpow_one]
      rw [h1]
      exact Real.rpow_le_rpow (mul_nonneg (inv_pos.mpr hM).le (Real.rpow_nonneg (hnn a₀ y) _))
        ((mul_le_mul_of_nonneg_right ha₀_ge (Real.rpow_nonneg (hnn a₀ y) _)).trans
          (Finset.single_le_sum (f := fun a ↦ (p a).toReal * f a y ^ α)
            (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hnn a y) _))
            (Finset.mem_univ a₀))) (inv_pos.mpr hα₀).le
  rwa [MeasureTheory.integral_const_mul, hnorm a₀, mul_one] at hle

private lemma integral_rpow_wsum_prod_pos {A T Y : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace T] [MeasurableSpace Y] {μT : Measure T} [IsProbabilityMeasure μT]
    {μY : Measure Y} [SigmaFinite μY] (p : T → PMF A) (f : A → T → Y → ℝ)
    (hfn : ∀ a t y, 0 ≤ f a t y) (hfi : ∀ a t, Integrable (f a t) μY)
    (hfo : ∀ a t, ∫ y, f a t y ∂μY = 1) {α : ℝ} (hα₀ : 0 < α)
    (hgi : Integrable (fun q : T × Y ↦ (∑ a : A, (p q.1 a).toReal * f a q.1 q.2 ^ α) ^ α⁻¹)
      (μT.prod μY)) :
    0 < ∫ q : T × Y, (∑ a : A, (p q.1 a).toReal * f a q.1 q.2 ^ α) ^ α⁻¹ ∂(μT.prod μY) := by
  rw [MeasureTheory.integral_prod _ hgi]
  have hge := integral_mono (integrable_const (((Fintype.card A : ℝ)⁻¹) ^ α⁻¹))
    hgi.integral_prod_left fun t ↦ inv_card_rpow_le_integral_wsum (p t) (fun a y ↦ f a t y)
      (fun a y ↦ hfn a t y) (fun a ↦ hfi a t) (fun a ↦ hfo a t) hα₀
  simp only [integral_const, probReal_univ, one_smul] at hge
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos
    (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _) hge

private lemma sibson_dpi_core {U X Ω : Type*} [Fintype U] [Fintype X]
    [MeasurableSpace Ω] {μ : Measure Ω} (pU : Ω → PMF U) (pXU : Ω → U → PMF X) (f : X → Ω → ℝ)
    (hf_nn : ∀ x ω, 0 ≤ f x ω) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hgU_i : Integrable (fun ω ↦ (∑ u : U, (pU ω u).toReal *
      (∑ x : X, (pXU ω u x).toReal * f x ω) ^ α) ^ α⁻¹) μ)
    (hgX_i : Integrable (fun ω ↦ (∑ x : X, ((pU ω).bind (pXU ω) x).toReal * f x ω ^ α) ^ α⁻¹) μ)
    (hgU_p : 0 < ∫ ω, (∑ u : U, (pU ω u).toReal *
      (∑ x : X, (pXU ω u x).toReal * f x ω) ^ α) ^ α⁻¹ ∂μ)
    (hgX_p : 0 < ∫ ω, (∑ x : X, ((pU ω).bind (pXU ω) x).toReal * f x ω ^ α) ^ α⁻¹ ∂μ) :
    (α / (α - 1)) * Real.log (∫ ω, (∑ u : U, (pU ω u).toReal *
        (∑ x : X, (pXU ω u x).toReal * f x ω) ^ α) ^ α⁻¹ ∂μ) ≤
      (α / (α - 1)) * Real.log (∫ ω, (∑ x : X,
        ((pU ω).bind (pXU ω) x).toReal * f x ω ^ α) ^ α⁻¹ ∂μ) := by
  have hswap : ∀ ω, ∑ u : U, (pU ω u).toReal * (∑ x : X, (pXU ω u x).toReal * f x ω ^ α) =
      ∑ x : X, ((pU ω).bind (pXU ω) x).toReal * f x ω ^ α := fun ω ↦ by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pmf_bind_toReal (pU ω) (pXU ω) x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rcases lt_or_gt_of_ne hα₁ with hαlt | hαgt
  · have hle := integral_mono hgX_i hgU_i fun ω ↦ by
      have hin : ∑ x : X, ((pU ω).bind (pXU ω) x).toReal * f x ω ^ α ≤
          ∑ u : U, (pU ω u).toReal * (∑ x : X, (pXU ω u x).toReal * f x ω) ^ α := by
        rw [← hswap ω]
        exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
          ((pmf_rpow_jensen (pXU ω u) (fun x ↦ f x ω) (fun x ↦ hf_nn x ω) hα₀).2 hαlt.le)
          ENNReal.toReal_nonneg
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hf_nn x ω) _)) hin (inv_pos.mpr hα₀).le
    exact mul_le_mul_of_nonpos_left (Real.log_le_log hgX_p hle)
      (div_nonpos_of_nonneg_of_nonpos hα₀.le (by linarith))
  · have hle := integral_mono hgU_i hgX_i fun ω ↦ by
      have hin : ∑ u : U, (pU ω u).toReal * (∑ x : X, (pXU ω u x).toReal * f x ω) ^ α ≤
          ∑ x : X, ((pU ω).bind (pXU ω) x).toReal * f x ω ^ α := by
        rw [← hswap ω]
        exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
          ((pmf_rpow_jensen (pXU ω u) (fun x ↦ f x ω) (fun x ↦ hf_nn x ω) hα₀).1 hαgt.le)
          ENNReal.toReal_nonneg
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦
          mul_nonneg ENNReal.toReal_nonneg (hf_nn x ω)) _)) hin (inv_pos.mpr hα₀).le
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hgU_p hle)
      (div_nonneg hα₀.le (by linarith))

end Helpers

/-! ### Section 1: Sibson Information, Max-Information, and Bayes' Rule Identities -/

section Identities

variable {X Y Z : Type*}

/-- Bridge between `sibsonInfoDensity` with counting measure on finite spaces and canonical
`InformationTheory.sibsonMutualInfo`. -/
theorem sibsonInfoDensity_eq_sibsonMutualInfo
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pX : PMF X) (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    ENNReal.ofReal (sibsonInfoDensity α pX (fun x y ↦ (κ x {y}).toReal) Measure.count) =
      InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) pX.toMeasure κ := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [InformationTheory.sibsonMutualInfo_ofReal_eq pX.toMeasure κ hα₀ hα₁,
    sibsonInfoDensity_def, InformationTheory.sibsonPartition_def]
  congr 3; rw [MeasureTheory.integral_count]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton pX x (measurableSet_singleton x)]
  split_ifs with hx
  · ring
  · simp [le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg]

/-- Discrete max-information coincides with `maxInfo` under the counting measure. -/
theorem maxInfoDiscrete_eq_maxInfo_count
    [Fintype X] [Nonempty X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pX : PMF X) (pYX : X → Y → ℝ) :
    maxInfoDiscrete pX pYX = maxInfo pX pYX Measure.count := by
  rw [maxInfoDiscrete_def, maxInfo_def, MeasureTheory.integral_count]

/-- For a uniform prior `pX` on a finite nonempty alphabet `X` and posterior `post` obeying
Bayes' rule, maximal leakage equals $\log |X| - H_\infty(X|Y)$ (`main.tex:375`). -/
theorem maxInfo_eq_log_card_sub_condMinEntropy
    [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (pX : PMF X) (hunif : ∀ x, (pX x).toReal = (Fintype.card X : ℝ)⁻¹)
    (pYX : X → Y → ℝ) (μY : Measure Y)
    (hnn : ∀ x y, 0 ≤ pYX x y) (hint : ∀ x, Integrable (pYX x) μY)
    (hnorm : ∀ x, ∫ y, pYX x y ∂μY = 1) (post : Y → PMF X)
    (hbayes : ∀ y x, (post y x).toReal * (∑ x', (pX x').toReal * pYX x' y) =
      (pX x).toReal * pYX x y) :
    let pY : Y → ℝ := fun y ↦ ∑ x : X, (pX x).toReal * pYX x y
    maxInfo pX pYX μY =
      Real.log (Fintype.card X) -
        condMinEntropy (μY.withDensity fun y ↦ ENNReal.ofReal (pY y)) post := by
  intro pY
  have hinv : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hpY_nn : ∀ y, 0 ≤ pY y := fun y ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hnn x y)
  have hsup_eq : ∀ y, pY y * maxProb (post y) =
      (Fintype.card X : ℝ)⁻¹ * Finset.univ.sup' Finset.univ_nonempty (fun x ↦ pYX x y) := fun y ↦ by
    rw [maxProb_def, mul_sup'_eq Finset.univ_nonempty (hpY_nn y),
      mul_sup'_eq Finset.univ_nonempty hinv.le]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun x _ ↦ by rw [mul_comm, hbayes y x, hunif x]
  have hif : (fun y ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun x ↦ if 0 < (pX x).toReal then pYX x y else 0)) =
      fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ pYX x y) := by
    ext y; exact Finset.sup'_congr Finset.univ_nonempty rfl fun x _ ↦ by rw [hunif x, ite_t hinv]
  have hsup_pos : 0 < ∫ y, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ pYX x y) ∂μY := by
    have := one_le_integral_sup'_ite pX pYX hnn hint hnorm; rw [hif] at this; linarith
  have hpY_int : Integrable pY μY := integrable_sum_fun Finset.univ fun x _ ↦ (hint x).const_mul _
  have hmap : mapSuccessProb (μY.withDensity fun y ↦ ENNReal.ofReal (pY y)) post =
      (Fintype.card X : ℝ)⁻¹ *
        ∫ y, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ pYX x y) ∂μY := by
    rw [mapSuccessProb_def,
      integral_withDensity_eq_integral_toReal_smul₀ hpY_int.aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hpY_nn _), smul_eq_mul, hsup_eq,
      MeasureTheory.integral_const_mul]
  rw [maxInfo_def, condMinEntropy_def, hmap, hif, sub_neg_eq_add,
    Real.log_mul hinv.ne' hsup_pos.ne', Real.log_inv]; ring

end Identities

/-! ### Section 2: Theorem 1 — Generalized Fano's Inequality -/

section Theorem1

private lemma bool_prob_false (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (μ {false}).toReal = 1 - (μ {true}).toReal := by
  have h := congr_arg ENNReal.toReal (show μ {true} + μ {false} = 1 by
    rw [← measure_union (by simp) (measurableSet_singleton _),
      show ({true} : Set Bool) ∪ {false} = Set.univ by ext b; cases b <;> simp, measure_univ])
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h
  linarith

private lemma renyiDiv_bool_eq_binaryRenyiDiv (μ ν : Measure Bool)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hq₀ : 0 < (ν {true}).toReal) (hq₁ : (ν {true}).toReal < 1) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν =
      ENNReal.ofReal (binaryRenyiDiv α (μ {true}).toReal (ν {true}).toReal) := by
  set p := (μ {true}).toReal; set q := (ν {true}).toReal
  have hpf : (μ {false}).toReal = 1 - p := bool_prob_false μ
  have hqf : (ν {false}).toReal = 1 - q := bool_prob_false ν
  have hνp : ∀ b : Bool, 0 < ν {b} := fun b ↦ by
    cases b <;> exact (ENNReal.toReal_pos_iff.mp (by first | exact hq₀ | rw [hqf]; linarith)).1
  have hμν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ by
    by_contra hne
    obtain ⟨b, hb⟩ : s.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hs ↦ hne (by rw [hs, measure_empty])
    exact (lt_of_lt_of_le (hνp b) (measure_mono (Set.singleton_subset_iff.mpr hb))).ne' hνs
  have hterm : ∀ b : Bool, μ {b} ^ α * ν {b} ^ (1 - α) =
      ENNReal.ofReal ((μ {b}).toReal ^ α * (ν {b}).toReal ^ (1 - α)) := fun b ↦ by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le,
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos (hνp b).ne' (measure_ne_top _ _)),
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hH : InformationTheory.hellingerIntegral α μ ν =
      ENNReal.ofReal (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)) := by
    rw [InformationTheory.hellingerIntegral_fintype_of_ac hα₀ hμν,
      show Finset.univ.filter (fun b : Bool ↦ 0 < ν {b}) = Finset.univ by ext b; simp [hνp b],
      Fintype.sum_bool, hterm true, hterm false, hpf, hqf,
      ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (by rw [← hpf]; exact ENNReal.toReal_nonneg) _)
          (Real.rpow_nonneg (by linarith) _))]
  have hS : 0 < p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α) := by
    have hp_nn : 0 ≤ p := ENNReal.toReal_nonneg
    rcases hp_nn.eq_or_lt with hpz | hpp
    · rw [← hpz, sub_zero]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg le_rfl _)
        (Real.rpow_nonneg hq₀.le _)) (mul_pos (by simp) (Real.rpow_pos_of_pos (by linarith) _))
    · exact add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos hpp _)
        (Real.rpow_pos_of_pos hq₀ _)) (mul_nonneg (Real.rpow_nonneg (by
          rw [← hpf]; exact ENNReal.toReal_nonneg) _) (Real.rpow_nonneg (by linarith) _))
  rw [InformationTheory.renyiDiv_ofReal hα₀ hα₁, hH, ENNReal.log_ofReal_of_pos hS,
    ← EReal.coe_mul, EReal.real_coe_toENNReal, binaryRenyiDiv_def]

/-- **Theorem 1 (Generalized Fano's Inequality, Variational Form)** (`main.tex:264-272`):
for a uniform secret $K$ of size $M \ge 2$ independent of $T$, any measurable estimator
$\hat{K}(Y, T)$, and any $\alpha > 0$ ($\alpha \ne 1$),
$d_\alpha(P_s \| 1/M) \le I_\alpha(K; Y | T)$. -/
theorem thm1_generalizedFano_var
    {K Y T : Type*} [Fintype K] [Nonempty K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    [MeasurableSpace Y] [MeasurableSpace T]
    (hcard : 2 ≤ Fintype.card K) (P : Measure (K × Y × T)) [IsProbabilityMeasure P]
    (pK : PMF K) (hunif : ∀ k, (pK k).toReal = (Fintype.card K : ℝ)⁻¹)
    (kHat : Y → T → K) (hkHat : Measurable (Function.uncurry kHat))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    ENNReal.ofReal (binaryRenyiDiv α
        (P {p : K × Y × T | p.1 = kHat p.2.1 p.2.2}).toReal (maxProb pK)) ≤
      condSibsonInfoVar (ENNReal.ofReal α) P (ProbabilityTheory.Kernel.const T pK.toMeasure) := by
  classical
  have h2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hcard
  have hq : maxProb pK = (Fintype.card K : ℝ)⁻¹ := by
    rw [maxProb_def]; simp_rw [hunif]; exact Finset.sup'_const _ _
  have hq_lt1 : maxProb pK < 1 := by
    rw [hq]; exact lt_of_le_of_lt (inv_anti₀ (by norm_num) h2) (by norm_num)
  let g : K × Y × T → Bool := fun p ↦ decide (p.1 = kHat p.2.1 p.2.2)
  have heq : MeasurableSet {p : K × Y × T | p.1 = kHat p.2.1 p.2.2} :=
    (show MeasurableSet (Set.diagonal K) by
      rw [show Set.diagonal K = ⋃ k : K, ({k} : Set K) ×ˢ ({k} : Set K) by
        ext ⟨a, b⟩; simp [Set.mem_diagonal_iff]]
      exact MeasurableSet.iUnion fun k ↦
        (measurableSet_singleton k).prod (measurableSet_singleton k)).preimage
      (measurable_fst.prodMk (hkHat.comp measurable_snd))
  have hg : Measurable g := fun s _ ↦ by
    rw [show g ⁻¹' s = (if true ∈ s then {p : K × Y × T | p.1 = kHat p.2.1 p.2.2} else ∅) ∪
        (if false ∈ s then {p : K × Y × T | p.1 = kHat p.2.1 p.2.2}ᶜ else ∅) by
      ext p; by_cases hp : p.1 = kHat p.2.1 p.2.2 <;> simp [g, hp]]
    refine MeasurableSet.union ?_ ?_ <;>
      (split_ifs <;> first | exact heq | exact heq.compl | exact MeasurableSet.empty)
  have hPg : P.map g {true} = P {p : K × Y × T | p.1 = kHat p.2.1 p.2.2} := by
    rw [Measure.map_apply hg (measurableSet_singleton true)]; congr 1; ext p; simp [g]
  rw [condSibsonInfoVar_def]; refine le_sInf ?_; rintro _ ⟨QYT, hQYT, rfl⟩
  have : IsProbabilityMeasure QYT := hQYT
  let κT : ProbabilityTheory.Kernel T K := ProbabilityTheory.Kernel.const T pK.toMeasure
  let φ : (Y × T) × K → K × Y × T := fun p ↦ (p.2, p.1.1, p.1.2)
  have hφ : Measurable φ := measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.comp measurable_fst))
  let R : Measure (K × Y × T) := (QYT.compProd (κT.comap Prod.snd measurable_snd)).map φ
  have : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (R.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hRg : (R.map g {true}).toReal = maxProb pK := by
    have h1 : R.map g {true} = ENNReal.ofReal (maxProb pK) := by
      rw [Measure.map_apply hg (measurableSet_singleton true),
        Measure.map_apply hφ (hg (measurableSet_singleton true)),
        Measure.compProd_apply (hφ (hg (measurableSet_singleton true)))]
      calc
        ∫⁻ yt, (κT.comap Prod.snd measurable_snd) yt (Prod.mk yt ⁻¹' (φ ⁻¹' (g ⁻¹' {true}))) ∂QYT
          = ∫⁻ _yt, ENNReal.ofReal (maxProb pK) ∂QYT := lintegral_congr fun yt ↦ by
            rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.const_apply,
              show Prod.mk yt ⁻¹' (φ ⁻¹' (g ⁻¹' {true})) = {kHat yt.1 yt.2} by ext k; simp [φ, g],
              PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
              ← ENNReal.ofReal_toReal (pK.apply_ne_top _), hunif _, hq]
        _ = ENNReal.ofReal (maxProb pK) := by simp
    rw [h1, ENNReal.toReal_ofReal (maxProb_pos pK).le]
  refine le_trans ?_ (InformationTheory.renyiDiv_map_le (ENNReal.ofReal α) hg)
  rw [renyiDiv_bool_eq_binaryRenyiDiv (P.map g) (R.map g) hα₀ hα₁ (hRg ▸ maxProb_pos pK)
    (hRg ▸ hq_lt1), hPg, hRg]

private lemma lalpha_dual_ineq {α x0 y0 u v : ℝ} (hα : 1 < α)
    (hx0 : 0 < x0) (hy0 : 0 ≤ y0) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let R := (x0 ^ α + y0 ^ α) ^ α⁻¹
    (x0 / R) ^ (α - 1) * u + (y0 / R) ^ (α - 1) * v ≤ (u ^ α + v ^ α) ^ α⁻¹ := by
  intro R
  have hα₀ : 0 < α := by linarith
  have hR : 0 < R := Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx0 α) (Real.rpow_nonneg hy0 α)) α⁻¹
  set M := (u ^ α + v ^ α) ^ α⁻¹
  have hMnn : 0 ≤ M :=
    Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hu α) (Real.rpow_nonneg hv α)) _
  rcases hMnn.eq_or_lt with hM0 | hMp
  · have hu0 : u = 0 := by
      by_contra h
      exact (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg
        (Real.rpow_pos_of_pos (lt_of_le_of_ne hu (Ne.symm h)) α)
        (Real.rpow_nonneg hv α)) α⁻¹).ne' hM0.symm
    have hv0 : v = 0 := by
      by_contra h
      exact (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hu α)
        (Real.rpow_pos_of_pos (lt_of_le_of_ne hv (Ne.symm h)) α)) α⁻¹).ne' hM0.symm
    rw [hu0, hv0, mul_zero, mul_zero, add_zero, ← hM0]
  · have hw1 : 0 ≤ α⁻¹ := inv_nonneg.mpr hα₀.le
    have hw2 : 0 ≤ 1 - α⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hα.le)
    have hw : α⁻¹ + (1 - α⁻¹) = 1 := by ring
    have hexp : α * (1 - α⁻¹) = α - 1 := by field_simp [hα₀.ne']
    have hy1 := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.rpow_nonneg (div_nonneg hu hMp.le) α) (Real.rpow_nonneg (div_nonneg hx0.le hR.le) α) hw
    have hy2 := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.rpow_nonneg (div_nonneg hv hMp.le) α) (Real.rpow_nonneg (div_nonneg hy0 hR.le) α) hw
    rw [← Real.rpow_mul (div_nonneg hu hMp.le), mul_inv_cancel₀ hα₀.ne', Real.rpow_one,
      ← Real.rpow_mul (div_nonneg hx0.le hR.le), hexp] at hy1
    rw [← Real.rpow_mul (div_nonneg hv hMp.le), mul_inv_cancel₀ hα₀.ne', Real.rpow_one,
      ← Real.rpow_mul (div_nonneg hy0 hR.le), hexp] at hy2
    have hnorm : ∀ {a b N : ℝ}, 0 ≤ a → 0 ≤ b → 0 < N → N = (a ^ α + b ^ α) ^ α⁻¹ →
        (a / N) ^ α + (b / N) ^ α = 1 := fun {a b N} ha hb hN hNeq ↦ by
      have hNp : N ^ α = a ^ α + b ^ α := by
        rw [hNeq, ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg ha α) (Real.rpow_nonneg hb α)),
          inv_mul_cancel₀ hα₀.ne', Real.rpow_one]
      rw [Real.div_rpow ha hN.le, Real.div_rpow hb hN.le, ← add_div, ← hNp,
        div_self (Real.rpow_pos_of_pos hN α).ne']
    have h1 := hnorm hu hv hMp rfl; have h2 := hnorm hx0.le hy0 hR rfl
    have hcomb : u / M * (x0 / R) ^ (α - 1) + v / M * (y0 / R) ^ (α - 1) ≤
        α⁻¹ * ((u / M) ^ α + (v / M) ^ α) + (1 - α⁻¹) * ((x0 / R) ^ α + (y0 / R) ^ α) := by
      linarith
    rw [h1, h2, mul_one, mul_one, hw] at hcomb
    refine (div_le_one hMp).mp ?_
    have : ((x0 / R) ^ (α - 1) * u + (y0 / R) ^ (α - 1) * v) / M =
        u / M * (x0 / R) ^ (α - 1) + v / M * (y0 / R) ^ (α - 1) := by ring
    linarith

/-- **Theorem 1 (Generalized Fano's Inequality, Density Form)** (`main.tex:264-272`):
for a uniform secret $K$ of size $M \ge 2$ independent of $T$ and $\alpha > 1$,
$d_\alpha(\mathbb{P}_s \| 1/M) \le I_\alpha(K; Y | T)$. -/
theorem thm1_generalizedFano_density
    {K Y T : Type*} [Fintype K] [Nonempty K] [MeasurableSpace Y] [MeasurableSpace T]
    (hcard : 2 ≤ Fintype.card K) (μT : Measure T) [IsProbabilityMeasure μT]
    (μY : Measure Y) [SigmaFinite μY]
    (pK : PMF K) (hunif : ∀ k, (pK k).toReal = (Fintype.card K : ℝ)⁻¹)
    (pYKT : K → T → Y → ℝ) (hnn : ∀ k t y, 0 ≤ pYKT k t y)
    (hmeas : ∀ k, Measurable (fun p : T × Y ↦ pYKT k p.1 p.2))
    (hint : ∀ k t, Integrable (pYKT k t) μY) (hnorm : ∀ k t, ∫ y, pYKT k t y ∂μY = 1)
    {α : ℝ} (hα : 1 < α) :
    let Ps := (Fintype.card K : ℝ)⁻¹ *
      ∫ t, ∫ y, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ pYKT k t y) ∂μY ∂μT
    binaryRenyiDiv α Ps (maxProb pK) ≤ condSibsonInfoDensity α μT (fun _ ↦ pK) pYKT μY := by
  classical
  intro Ps
  have hα₀ : 0 < α := by linarith
  have h2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hcard
  have hM : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  set q : ℝ := (Fintype.card K : ℝ)⁻¹
  have hq : maxProb pK = q := by rw [maxProb_def]; simp_rw [hunif]; exact Finset.sup'_const _ _
  have hqp : 0 < q := inv_pos.mpr hM
  have h1q : 0 < 1 - q := by linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2]
  let S : T × Y → ℝ := fun p ↦ (∑ k : K, (pK k).toReal * pYKT k p.1 p.2 ^ α) ^ α⁻¹
  let a : T × Y → ℝ := fun p ↦ q * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ pYKT k p.1 p.2)
  let b : T × Y → ℝ := fun p ↦ (∑ k : K, q * pYKT k p.1 p.2) - a p
  have hki : ∀ k, Integrable (fun p : T × Y ↦ pYKT k p.1 p.2) (μT.prod μY) := fun k ↦
    integrable_prod_of_norm_one (hmeas k) (fun p ↦ hnn k p.1 p.2) (hint k) (hnorm k)
  have hSi : Integrable S (μT.prod μY) := integrable_rpow_wsum (fun _ ↦ pK)
    (fun _ ↦ aemeasurable_const) (fun k (p : T × Y) ↦ pYKT k p.1 p.2) (fun k p ↦ hnn k p.1 p.2)
    hki hα₀
  have hai : Integrable a (μT.prod μY) := by
    simpa [a] using (integrable_sup'_ite (fun _ : K ↦ True) (fun k (p : T × Y) ↦ pYKT k p.1 p.2)
      (fun k p ↦ hnn k p.1 p.2) hki).const_mul q
  have hbi : Integrable b (μT.prod μY) :=
    (integrable_sum_fun Finset.univ fun k _ ↦ (hki k).const_mul q).sub hai
  have ha0 : ∀ p, 0 ≤ a p := fun p ↦ mul_nonneg hqp.le
    (by simpa using sup'_ite_nn (fun _ : K ↦ True) (fun k ↦ pYKT k p.1 p.2) (fun k ↦ hnn k p.1 p.2))
  have hb0 : ∀ p, 0 ≤ b p := fun p ↦ by
    obtain ⟨ks, _, hks⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ pYKT k p.1 p.2)
    dsimp only [b, a]; rw [hks]
    linarith [Finset.single_le_sum (fun k _ ↦ mul_nonneg hqp.le (hnn k p.1 p.2))
      (Finset.mem_univ ks)]
  have hae : ∫ p, a p ∂(μT.prod μY) = Ps := by
    rw [MeasureTheory.integral_prod a hai]; dsimp only [a, Ps, q]
    simp_rw [MeasureTheory.integral_const_mul]
  have hbe : ∫ p, b p ∂(μT.prod μY) = 1 - Ps := by
    have htot : ∫ p, (a p + b p) ∂(μT.prod μY) = 1 := by
      have hk1 : ∀ k : K, ∫ p, pYKT k p.1 p.2 ∂(μT.prod μY) = 1 := fun k ↦ by
        rw [MeasureTheory.integral_prod _ (hki k)]; simp [hnorm k]
      rw [show (fun p ↦ a p + b p) = fun p ↦ q * ∑ k : K, pYKT k p.1 p.2 by
          ext p; dsimp only [a, b]; rw [Finset.mul_sum]; ring,
        MeasureTheory.integral_const_mul, integral_sum_fun Finset.univ fun k _ ↦ hki k]
      simp_rw [hk1]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hM.ne']
    rw [integral_add hai hbi, hae] at htot; linarith
  have hPsp : 0 < Ps := by
    obtain ⟨k₀⟩ := ‹Nonempty K›
    have hle := integral_mono ((hki k₀).const_mul q) hai fun p ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun k ↦ pYKT k p.1 p.2) (Finset.mem_univ k₀))
        hqp.le
    rw [hae, MeasureTheory.integral_const_mul, MeasureTheory.integral_prod _ (hki k₀)] at hle
    simp_rw [hnorm k₀] at hle; simp only [integral_const, probReal_univ, one_smul, mul_one] at hle
    linarith
  have h1Ps : 0 ≤ 1 - Ps := by rw [← hbe]; exact integral_nonneg hb0
  set x0 := Ps * q ^ ((1 - α) / α); set y0 := (1 - Ps) * (1 - q) ^ ((1 - α) / α)
  have hx0 : 0 < x0 := mul_pos hPsp (Real.rpow_pos_of_pos hqp _)
  have hy0 : 0 ≤ y0 := mul_nonneg h1Ps (Real.rpow_nonneg h1q.le _)
  set R := (x0 ^ α + y0 ^ α) ^ α⁻¹
  have hR : 0 < R := Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx0 α) (Real.rpow_nonneg hy0 α)) α⁻¹
  set s := (x0 / R) ^ (α - 1); set t := (y0 / R) ^ (α - 1)
  have hpt : ∀ p : T × Y, s * (a p * q ^ ((1 - α) / α)) + t * (b p * (1 - q) ^ ((1 - α) / α)) ≤
      S p := fun p ↦ by
    obtain ⟨ks, _, hks⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ pYKT k p.1 p.2)
    have hak : a p = q * pYKT ks p.1 p.2 := by dsimp only [a]; rw [hks]
    have hbk : b p = ∑ k ∈ Finset.univ.erase ks, q * pYKT k p.1 p.2 := by
      dsimp only [b]; rw [hak, ← Finset.add_sum_erase _ _ (Finset.mem_univ ks)]; ring
    have hM1 : (0 : ℝ) < (Fintype.card K - 1 : ℕ) := by
      exact_mod_cast (by omega : 0 < Fintype.card K - 1)
    have h1qe : 1 - q = ((Fintype.card K - 1 : ℕ) : ℝ) * q := by
      dsimp only [q]; rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one]
      field_simp [hM.ne']
    have hrest : b p ^ α * (1 - q) ^ (1 - α) ≤
        ∑ k ∈ Finset.univ.erase ks, q * pYKT k p.1 p.2 ^ α := by
      have hj : (∑ k ∈ Finset.univ.erase ks,
            ((Fintype.card K - 1 : ℕ) : ℝ)⁻¹ • pYKT k p.1 p.2) ^ α ≤
          ∑ k ∈ Finset.univ.erase ks, ((Fintype.card K - 1 : ℕ) : ℝ)⁻¹ • pYKT k p.1 p.2 ^ α :=
        (convexOn_rpow hα.le).map_sum_le (fun _ _ ↦ inv_nonneg.mpr hM1.le)
          (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ ks), Finset.card_univ,
                nsmul_eq_mul, mul_inv_cancel₀ hM1.ne']) (fun k _ ↦ hnn k p.1 p.2)
      simp only [smul_eq_mul] at hj
      have hsc := mul_le_mul_of_nonneg_left hj h1q.le
      have havg : ∑ k ∈ Finset.univ.erase ks, ((Fintype.card K - 1 : ℕ) : ℝ)⁻¹ * pYKT k p.1 p.2 =
          b p / (1 - q) := by
        rw [hbk, h1qe, ← Finset.mul_sum, ← Finset.mul_sum]; field_simp [hM1.ne', hqp.ne']
      rw [havg, Real.div_rpow (hb0 p) h1q.le] at hsc
      rw [Real.rpow_sub h1q, Real.rpow_one]
      have hr : (1 - q) * ∑ k ∈ Finset.univ.erase ks, ((Fintype.card K - 1 : ℕ) : ℝ)⁻¹ *
          pYKT k p.1 p.2 ^ α = ∑ k ∈ Finset.univ.erase ks, q * pYKT k p.1 p.2 ^ α := by
        rw [h1qe, ← Finset.mul_sum, ← Finset.mul_sum]; field_simp [hM1.ne']
      have hl : (1 - q) * (b p ^ α / (1 - q) ^ α) = b p ^ α * ((1 - q) / (1 - q) ^ α) := by ring
      linarith
    have hfirst : a p ^ α * q ^ (1 - α) = q * pYKT ks p.1 p.2 ^ α := by
      rw [hak, Real.mul_rpow hqp.le (hnn ks p.1 p.2), Real.rpow_sub hqp, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hqp α).ne']
    have hu0 : 0 ≤ a p * q ^ ((1 - α) / α) := mul_nonneg (ha0 p) (Real.rpow_nonneg hqp.le _)
    have hv0 : 0 ≤ b p * (1 - q) ^ ((1 - α) / α) := mul_nonneg (hb0 p) (Real.rpow_nonneg h1q.le _)
    refine (lalpha_dual_ineq hα hx0 hy0 hu0 hv0).trans (Real.rpow_le_rpow
      (add_nonneg (Real.rpow_nonneg hu0 _) (Real.rpow_nonneg hv0 _)) ?_ (inv_pos.mpr hα₀).le)
    rw [rpow_scale_pow (ha0 p) hqp.le hα₀.ne', rpow_scale_pow (hb0 p) h1q.le hα₀.ne', hfirst,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ks)]
    simp_rw [hunif]; linarith
  have hadd_i : Integrable (fun p ↦ s * (a p * q ^ ((1 - α) / α)) +
      t * (b p * (1 - q) ^ ((1 - α) / α))) (μT.prod μY) :=
    ((hai.mul_const _).const_mul s).add ((hbi.mul_const _).const_mul t)
  have hint_le := integral_mono hadd_i hSi hpt
  rw [integral_add ((hai.mul_const _).const_mul s) ((hbi.mul_const _).const_mul t),
    integral_const_mul, integral_const_mul, integral_mul_const, integral_mul_const,
    hae, hbe] at hint_le
  have hlhs : s * x0 + t * y0 = R := by
    have hRp : R ^ α = x0 ^ α + y0 ^ α := by
      dsimp only [R]; rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg hx0.le α)
        (Real.rpow_nonneg hy0 α)), inv_mul_cancel₀ hα₀.ne', Real.rpow_one]
    have hx1 : x0 ^ (α - 1) * x0 = x0 ^ α := by
      rw [Real.rpow_sub hx0, Real.rpow_one, div_mul_cancel₀ _ hx0.ne']
    have hy1 : y0 ^ (α - 1) * y0 = y0 ^ α := by
      rcases hy0.eq_or_lt with h0 | hp
      · rw [← h0, mul_zero, Real.zero_rpow hα₀.ne']
      · rw [Real.rpow_sub hp, Real.rpow_one, div_mul_cancel₀ _ hp.ne']
    dsimp only [s, t]
    rw [Real.div_rpow hx0.le hR.le, Real.div_rpow hy0 hR.le, div_mul_eq_mul_div,
      div_mul_eq_mul_div, hx1, hy1, ← add_div, ← hRp, Real.rpow_sub hR, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hR α).ne']
  rw [hq, binaryRenyiDiv_def, condSibsonInfoDensity_def,
    show ∫ t, ∫ y, (∑ k : K, if 0 < (pK k).toReal then pYKT k t y ^ α * (pK k).toReal else 0) ^ α⁻¹
      ∂μY ∂μT = ∫ p, S p ∂(μT.prod μY) by
        rw [MeasureTheory.integral_prod S hSi]
        exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ integral_congr_ae
          (Filter.Eventually.of_forall fun y ↦ by dsimp only [S]; rw [sum_ite_pos_rpow]))]
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_log hR (by linarith : R ≤ ∫ p, S p ∂(μT.prod μY)))
    (div_nonneg hα₀.le (by linarith : 0 ≤ α - 1))
  rw [show Real.log R = α⁻¹ * Real.log (Ps ^ α * q ^ (1 - α) + (1 - Ps) ^ α * (1 - q) ^ (1 - α)) by
    dsimp only [R]; rw [Real.log_rpow (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx0 α)
      (Real.rpow_nonneg hy0 α)), rpow_scale_pow hPsp.le hqp.le hα₀.ne',
      rpow_scale_pow h1Ps h1q.le hα₀.ne']] at hlog
  have : α / (α - 1) * (α⁻¹ * Real.log (Ps ^ α * q ^ (1 - α) + (1 - Ps) ^ α * (1 - q) ^ (1 - α))) =
      (α - 1)⁻¹ * Real.log (Ps ^ α * q ^ (1 - α) + (1 - Ps) ^ α * (1 - q) ^ (1 - α)) := by
    field_simp [hα₀.ne']
  linarith

end Theorem1

/-! ### Section 3: Lemma 1, Lemma 2, and Proposition 1 -/

section LimitResults

variable {X Y Z : Type*}

/-- Algebraic rewrite in the proof of Lemma 1 (`appendix.tex:74-76`). -/
theorem lemma1_algebraic_rewrite [Fintype X] (pXZ : PMF X) (pYXZ : X → ℝ)
    (hnn : ∀ x, 0 ≤ pYXZ x) {α : ℝ} (hα : 0 < α) :
    let pYZ := ∑ x : X, (pXZ x).toReal * pYXZ x
    let pX_YZ : X → ℝ := fun x ↦
      if pYZ = 0 then (pXZ x).toReal else (pXZ x).toReal * pYXZ x / pYZ
    pYZ * finAlphaPairing α pX_YZ (fun x ↦ (pXZ x).toReal) =
      (∑ x : X, if 0 < (pXZ x).toReal then pYXZ x ^ α * (pXZ x).toReal else 0) ^ α⁻¹ := by
  intro pYZ pX_YZ; rw [finAlphaPairing_def]
  have hpYZ_nn : 0 ≤ pYZ :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hnn x)
  rcases hpYZ_nn.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    have hall : ∀ x : X, (if 0 < (pXZ x).toReal then pYXZ x ^ α * (pXZ x).toReal else 0) = 0 :=
      fun x ↦ by
        split_ifs with hx
        · have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
            mul_nonneg ENNReal.toReal_nonneg (hnn x')).mp hz.symm x (Finset.mem_univ x)
          simp [(mul_eq_zero.mp hx0).resolve_left hx.ne', Real.zero_rpow hα.ne']
        · rfl
    simp [hall, Real.zero_rpow (inv_pos.mpr hα).ne']
  · conv_lhs =>
      rw [show pYZ = (pYZ ^ α) ^ α⁻¹ by
        rw [← Real.rpow_mul hp.le, mul_inv_cancel₀ hα.ne', Real.rpow_one]]
    rw [← Real.mul_rpow (Real.rpow_nonneg hp.le α) (Finset.sum_nonneg fun x _ ↦ by
      split_ifs with hx
      · exact mul_nonneg (Real.rpow_nonneg (by
          dsimp only [pX_YZ]; rw [ite_f hp.ne']
          exact div_nonneg (mul_nonneg hx.le (hnn x)) hp.le) _) (Real.rpow_nonneg hx.le _)
      · exact le_rfl), Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · dsimp only [pX_YZ]
      rw [ite_f hp.ne', Real.div_rpow (mul_nonneg hx.le (hnn x)) hp.le, Real.mul_rpow hx.le (hnn x)]
      have hq : (pXZ x).toReal ^ α * (pXZ x).toReal ^ (1 - α) = (pXZ x).toReal := by
        rw [← Real.rpow_add hx, show α + (1 - α) = 1 by ring, Real.rpow_one]
      calc
        pYZ ^ α * ((pXZ x).toReal ^ α * pYXZ x ^ α / pYZ ^ α * (pXZ x).toReal ^ (1 - α))
          = pYXZ x ^ α * ((pXZ x).toReal ^ α * (pXZ x).toReal ^ (1 - α)) := by
            field_simp [(Real.rpow_pos_of_pos hp α).ne']
        _ = pYXZ x ^ α * (pXZ x).toReal := by rw [hq]
    · simp

/-- Core pointwise limit for the $\alpha$-power sum as $\alpha \to +\infty$. -/
theorem lemma1_rpow_sum_limit [Fintype X] [Nonempty X] (pXZ : PMF X) (pYXZ : X → ℝ)
    (hnn : ∀ x, 0 ≤ pYXZ x) :
    Tendsto (fun α : ℝ ↦
        (∑ x : X, if 0 < (pXZ x).toReal then pYXZ x ^ α * (pXZ x).toReal else 0) ^ α⁻¹)
      atTop (𝓝 (Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ if 0 < (pXZ x).toReal then pYXZ x else 0))) := by
  set M := Finset.univ.sup' Finset.univ_nonempty
    (fun x ↦ if 0 < (pXZ x).toReal then pYXZ x else 0)
  have hMnn : 0 ≤ M := sup'_ite_nn (fun x ↦ 0 < (pXZ x).toReal) pYXZ hnn
  rcases hMnn.eq_or_lt with hM0 | hMp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    have hall : ∀ x : X, (if 0 < (pXZ x).toReal then pYXZ x ^ α * (pXZ x).toReal else 0) = 0 :=
      fun x ↦ by
        split_ifs with hx
        · have hle : pYXZ x ≤ M := by
            have h := Finset.le_sup' (f := fun x' ↦
              if 0 < (pXZ x').toReal then pYXZ x' else 0) (Finset.mem_univ x)
            rwa [ite_t hx] at h
          rw [← hM0] at hle; simp [le_antisymm hle (hnn x), Real.zero_rpow hα.ne']
        · rfl
    simp_rw [hall]; rw [Finset.sum_const_zero, Real.zero_rpow (inv_pos.mpr hα).ne', ← hM0]
  · obtain ⟨xs, _, hxs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun x ↦ if 0 < (pXZ x).toReal then pYXZ x else 0)
    have hxsp : 0 < (pXZ xs).toReal := by by_contra h; rw [ite_f h] at hxs; linarith
    have hfxs : pYXZ xs = M := by rw [ite_t hxsp] at hxs; exact hxs.symm
    have hlow : Tendsto (fun α : ℝ ↦ M * (pXZ xs).toReal ^ α⁻¹) atTop (𝓝 M) := by
      simpa [Function.comp_def] using tendsto_const_nhds.mul
        ((Real.continuousAt_const_rpow hxsp.ne').tendsto.comp tendsto_inv_atTop_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      have hmem := Finset.single_le_sum (f := fun x ↦
          if 0 < (pXZ x).toReal then pYXZ x ^ α * (pXZ x).toReal else 0)
        (fun x _ ↦ by split_ifs with hx; · exact mul_nonneg (Real.rpow_nonneg (hnn x) _) hx.le
                      · exact le_rfl) (Finset.mem_univ xs)
      rw [ite_t hxsp, hfxs] at hmem
      calc
        M * (pXZ xs).toReal ^ α⁻¹ = (M ^ α * (pXZ xs).toReal) ^ α⁻¹ := by
          rw [Real.mul_rpow (Real.rpow_nonneg hMp.le α) hxsp.le, ← Real.rpow_mul hMp.le,
            mul_inv_cancel₀ hα.ne', Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hMp.le α) hxsp.le)
          hmem (inv_pos.mpr hα).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      rw [show (∑ x : X, if 0 < (pXZ x).toReal then pYXZ x ^ α * (pXZ x).toReal else 0) =
          ∑ x : X, (pXZ x).toReal * (if 0 < (pXZ x).toReal then pYXZ x else 0) ^ α from
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> [ring; simp [Real.zero_rpow hα.ne']]]
      exact rpow_weighted_sum_le_sup' pXZ (fun x ↦ if 0 < (pXZ x).toReal then pYXZ x else 0)
        (fun x ↦ by split_ifs <;> [exact hnn x; exact le_rfl]) hα

/-- **Lemma 1 (Pointwise Limit)** (`main.tex:296-301`, `appendix.tex:62-88`):
$\lim_{\alpha \to \infty} p_{Y|Z} \cdot \langle p_{X|YZ} \| p_{X|Z} \rangle_\alpha =
\max_{x : p_{X|Z}(x|z) > 0} p_{Y|XZ}$. -/
theorem lemma1_pointwise_limit [Fintype X] [Nonempty X] (pXZ : PMF X) (pYXZ : X → ℝ)
    (hnn : ∀ x, 0 ≤ pYXZ x) :
    let pYZ := ∑ x : X, (pXZ x).toReal * pYXZ x
    let pX_YZ : X → ℝ := fun x ↦
      if pYZ = 0 then (pXZ x).toReal else (pXZ x).toReal * pYXZ x / pYZ
    Tendsto (fun α : ℝ ↦ pYZ * finAlphaPairing α pX_YZ (fun x ↦ (pXZ x).toReal))
      atTop (𝓝 (Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ if 0 < (pXZ x).toReal then pYXZ x else 0))) := by
  intro pYZ pX_YZ
  refine (lemma1_rpow_sum_limit pXZ pYXZ hnn).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  exact (lemma1_algebraic_rewrite pXZ pYXZ hnn hα).symm

/-- **Lemma 2 (Limit Interchange)** (`main.tex:303-307`, `appendix.tex:89-97`):
interchange of $\lim_{\alpha \to \infty}$ with $\log$, $\mathbb{E}_Z$, and $\int_y$ via
dominated convergence. -/
theorem lemma2_limit_interchange
    [Fintype X] [Nonempty X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (pXZ : Z → PMF X) (hpXZ_meas : ∀ x, Measurable (fun z ↦ (pXZ z x).toReal))
    (pYXZ : X → Z → Y → ℝ) (μY : Measure Y) [SigmaFinite μY]
    (hnn : ∀ x z y, 0 ≤ pYXZ x z y)
    (hmeas : ∀ x, Measurable (fun p : Z × Y ↦ pYXZ x p.1 p.2))
    (hint : ∀ x z, Integrable (pYXZ x z) μY) (hnorm : ∀ x z, ∫ y, pYXZ x z y ∂μY = 1) :
    Tendsto (fun α : ℝ ↦ Real.log (∫ z, ∫ y,
        (∑ x : X, if 0 < (pXZ z x).toReal then
          pYXZ x z y ^ α * (pXZ z x).toReal else 0) ^ α⁻¹ ∂μY ∂μZ))
      atTop (𝓝 (condMaxInfo μZ pXZ pYXZ μY)) := by
  let g : ℝ → Z → Y → ℝ := fun α z y ↦
    (∑ x : X, if 0 < (pXZ z x).toReal then pYXZ x z y ^ α * (pXZ z x).toReal else 0) ^ α⁻¹
  let M : Z → Y → ℝ := fun z y ↦
    Finset.univ.sup' Finset.univ_nonempty (fun x ↦ if 0 < (pXZ z x).toReal then pYXZ x z y else 0)
  have hg0 : ∀ α z y, 0 ≤ g α z y := fun α z y ↦ Real.rpow_nonneg
    (Finset.sum_nonneg fun x _ ↦ by
      split_ifs with hx
      · exact mul_nonneg (Real.rpow_nonneg (hnn x z y) _) hx.le
      · exact le_rfl) _
  have hMle : ∀ z y, M z y ≤ ∑ x : X, pYXZ x z y := fun z y ↦ Finset.sup'_le _ _ fun x _ ↦ by
    split_ifs
    · exact Finset.single_le_sum (fun x' _ ↦ hnn x' z y) (Finset.mem_univ x)
    · exact Finset.sum_nonneg fun x' _ ↦ hnn x' z y
  have hgle : ∀ α > 0, ∀ z y, g α z y ≤ ∑ x : X, pYXZ x z y := fun α hα z y ↦ by
    refine le_trans ?_ (hMle z y)
    rw [show g α z y = (∑ x : X, (pXZ z x).toReal *
        (if 0 < (pXZ z x).toReal then pYXZ x z y else 0) ^ α) ^ α⁻¹ by
      dsimp only [g]; congr 1; exact Finset.sum_congr rfl fun x _ ↦ by
        split_ifs <;> [ring; simp [Real.zero_rpow hα.ne']]]
    exact rpow_weighted_sum_le_sup' (pXZ z) (fun x ↦ if 0 < (pXZ z x).toReal then pYXZ x z y else 0)
      (fun x ↦ by split_ifs <;> [exact hnn x z y; exact le_rfl]) hα
  have hgm : ∀ α : ℝ, Measurable (fun p : Z × Y ↦ g α p.1 p.2) := fun α ↦
    (Finset.measurable_sum _ fun x _ ↦
      Measurable.ite (measurableSet_lt measurable_const ((hpXZ_meas x).comp measurable_fst))
        (((hmeas x).pow_const α).mul ((hpXZ_meas x).comp measurable_fst))
        measurable_const).pow_const _
  have hMm : Measurable (fun p : Z × Y ↦ M p.1 p.2) :=
    measurable_sup' Finset.univ_nonempty fun x _ ↦
      Measurable.ite (measurableSet_lt measurable_const ((hpXZ_meas x).comp measurable_fst))
        (hmeas x) measurable_const
  have hcard : ∀ (z : Z) (h : Y → ℝ), (∀ y, 0 ≤ h y) → AEStronglyMeasurable h μY →
      (∀ y, h y ≤ ∑ x : X, pYXZ x z y) → ‖∫ y, h y ∂μY‖ ≤ (Fintype.card X : ℝ) :=
    fun z h h0 hm hle ↦ by
      have hi := (integrable_sum_fun Finset.univ fun x _ ↦ hint x z).mono' hm
        (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (h0 y)]; exact hle y)
      rw [Real.norm_of_nonneg (integral_nonneg h0)]
      exact (integral_mono hi (integrable_sum_fun Finset.univ fun x _ ↦ hint x z) hle).trans_eq
        (by rw [integral_sum_fun Finset.univ fun x _ ↦ hint x z]; simp [hnorm])
  have hinner : ∀ z : Z,
      Tendsto (fun α : ℝ ↦ ∫ y, g α z y ∂μY) atTop (𝓝 (∫ y, M z y ∂μY)) := fun z ↦
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun y ↦ ∑ x : X, pYXZ x z y)
      (Filter.Eventually.of_forall fun α ↦
        ((hgm α).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
          exact Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (hg0 α z y)]; exact hgle α hα z y)
      (integrable_sum_fun Finset.univ fun x _ ↦ hint x z)
      (Filter.Eventually.of_forall fun y ↦
        lemma1_rpow_sum_limit (pXZ z) (fun x ↦ pYXZ x z y) (fun x ↦ hnn x z y))
  have houter : Tendsto (fun α : ℝ ↦ ∫ z, ∫ y, g α z y ∂μY ∂μZ)
      atTop (𝓝 (∫ z, ∫ y, M z y ∂μY ∂μZ)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (Fintype.card X : ℝ))
      (Filter.Eventually.of_forall fun α ↦
        (hgm α).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
          exact Filter.Eventually.of_forall fun z ↦ hcard z (g α z) (hg0 α z)
            ((hgm α).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (hgle α hα z))
      (integrable_const _) (Filter.Eventually.of_forall hinner)
  have hMp : 0 < ∫ z, ∫ y, M z y ∂μY ∂μZ := by
    have hMo : Integrable (fun z ↦ ∫ y, M z y ∂μY) μZ :=
      (integrable_const (Fintype.card X : ℝ)).mono'
        hMm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ hcard z (M z)
          (fun y ↦ sup'_ite_nn (fun x ↦ 0 < (pXZ z x).toReal)
            (fun x ↦ pYXZ x z y) (fun x ↦ hnn x z y))
          (integrable_sup'_ite (fun x ↦ 0 < (pXZ z x).toReal) (fun x y ↦ pYXZ x z y)
            (fun x y ↦ hnn x z y) (fun x ↦ hint x z)).aestronglyMeasurable (hMle z))
    have h1 := integral_mono (integrable_const (1 : ℝ)) hMo fun z ↦
      one_le_integral_sup'_ite (pXZ z) (fun x y ↦ pYXZ x z y) (fun x y ↦ hnn x z y)
        (fun x ↦ hint x z) (fun x ↦ hnorm x z)
    simp only [integral_const, probReal_univ, one_smul] at h1; linarith
  rw [condMaxInfo_def]
  exact (Real.continuousAt_log hMp.ne').tendsto.comp houter

/-- **Proposition 1 (Conditional Max-Information)** (`main.tex:288-293`):
$\lim_{\alpha \to \infty} I_\alpha(X; Y | Z) = I_\infty(X; Y | Z)$. -/
theorem prop1_condMaxInfo_limit
    [Fintype X] [Nonempty X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (pXZ : Z → PMF X) (hpXZ_meas : ∀ x, Measurable (fun z ↦ (pXZ z x).toReal))
    (pYXZ : X → Z → Y → ℝ) (μY : Measure Y) [SigmaFinite μY]
    (hnn : ∀ x z y, 0 ≤ pYXZ x z y)
    (hmeas : ∀ x, Measurable (fun p : Z × Y ↦ pYXZ x p.1 p.2))
    (hint : ∀ x z, Integrable (pYXZ x z) μY) (hnorm : ∀ x z, ∫ y, pYXZ x z y ∂μY = 1) :
    Tendsto (fun α : ℝ ↦ condSibsonInfoDensity α μZ pXZ pYXZ μY)
      atTop (𝓝 (condMaxInfo μZ pXZ pYXZ μY)) := by
  have hlim := tendsto_div_sub_one.mul
    (lemma2_limit_interchange μZ pXZ hpXZ_meas pYXZ μY hnn hmeas hint hnorm)
  rw [one_mul] at hlim
  exact hlim.congr fun α ↦ (condSibsonInfoDensity_def α μZ pXZ pYXZ μY).symm

end LimitResults

/-! ### Section 4: Theorem 2 — Generalized Fano's Inequality at $\alpha = +\infty$ -/

section Theorem2

/-- Limit of the binary $\alpha$-divergence as $\alpha \to +\infty$ (`main.tex:284`). -/
theorem tendsto_binaryRenyiDiv_eq_binaryMaxDiv {p q : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    Tendsto (fun α : ℝ ↦ binaryRenyiDiv α p q) atTop (𝓝 (binaryMaxDiv p q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  set r₁ := p / q; set r₂ := (1 - p) / (1 - q); set M := max r₁ r₂; set c := min q (1 - q)
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one (by
    by_cases hpq : q ≤ p
    · exact ((one_le_div hq₀).mpr hpq).trans (le_max_left r₁ r₂)
    · exact ((one_le_div h1q).mpr (by linarith)).trans (le_max_right r₁ r₂))
  have hcp : 0 < c := lt_min hq₀ h1q
  rw [show binaryMaxDiv p q = Real.log M by rw [binaryMaxDiv_def, ite_t hq₀, ite_t h1q]]
  have hrew : ∀ α : ℝ, p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α) =
      q * r₁ ^ α + (1 - q) * r₂ ^ α := fun α ↦ by
    dsimp only [r₁, r₂]
    rw [Real.div_rpow hp₀ hq₀.le, Real.div_rpow (sub_nonneg.mpr hp₁) h1q.le,
      Real.rpow_sub hq₀, Real.rpow_one, Real.rpow_sub h1q, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hq₀ α).ne', (Real.rpow_pos_of_pos h1q α).ne']
  have hinv : Tendsto (fun α : ℝ ↦ (α - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (hinv.mul tendsto_const_nhds).add (tendsto_div_sub_one.mul tendsto_const_nhds) :
      Tendsto (fun α : ℝ ↦ (α - 1)⁻¹ * Real.log c + (α / (α - 1)) * Real.log M)
        atTop (𝓝 (Real.log M)))
    (by simpa using tendsto_div_sub_one.mul tendsto_const_nhds :
      Tendsto (fun α : ℝ ↦ (α / (α - 1)) * Real.log M) atTop (𝓝 (Real.log M))) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    rw [binaryRenyiDiv_def, hrew α]
    have hcm : c * M ^ α ≤ q * r₁ ^ α + (1 - q) * r₂ ^ α := by
      rcases le_total r₁ r₂ with h | h
      · rw [show M = r₂ from max_eq_right h]
        nlinarith [min_le_right q (1 - q), Real.rpow_nonneg (div_nonneg hp₀ hq₀.le) α,
          Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hp₁) h1q.le) α]
      · rw [show M = r₁ from max_eq_left h]
        nlinarith [min_le_left q (1 - q), Real.rpow_nonneg (div_nonneg hp₀ hq₀.le) α,
          Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hp₁) h1q.le) α]
    have hlog := Real.log_le_log (mul_pos hcp (Real.rpow_pos_of_pos hMp α)) hcm
    rw [Real.log_mul hcp.ne' (Real.rpow_pos_of_pos hMp α).ne', Real.log_rpow hMp] at hlog
    have := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr (by linarith : 0 < α - 1)).le
    have : (α - 1)⁻¹ * (Real.log c + α * Real.log M) =
        (α - 1)⁻¹ * Real.log c + α / (α - 1) * Real.log M := by ring
    linarith
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    rw [binaryRenyiDiv_def, hrew α]
    have hle : q * r₁ ^ α + (1 - q) * r₂ ^ α ≤ M ^ α := by
      have h1 := Real.rpow_le_rpow (div_nonneg hp₀ hq₀.le) (le_max_left r₁ r₂) (by linarith : 0 ≤ α)
      have h2 := Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr hp₁) h1q.le) (le_max_right r₁ r₂)
        (by linarith : 0 ≤ α)
      nlinarith
    have hpos : 0 < q * r₁ ^ α + (1 - q) * r₂ ^ α := lt_of_lt_of_le
      (mul_pos hcp (Real.rpow_pos_of_pos hMp α)) (by
        rcases le_total r₁ r₂ with h | h
        · rw [show M = r₂ from max_eq_right h]
          nlinarith [min_le_right q (1 - q), Real.rpow_nonneg (div_nonneg hp₀ hq₀.le) α,
            Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hp₁) h1q.le) α]
        · rw [show M = r₁ from max_eq_left h]
          nlinarith [min_le_left q (1 - q), Real.rpow_nonneg (div_nonneg hp₀ hq₀.le) α,
            Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hp₁) h1q.le) α])
    have hlog := Real.log_le_log hpos hle; rw [Real.log_rpow hMp] at hlog
    have := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr (by linarith : 0 < α - 1)).le
    have : (α - 1)⁻¹ * (α * Real.log M) = α / (α - 1) * Real.log M := by ring
    linarith

/-- MAP success probability formula for a uniform secret independent of $T$ (`main.tex:312-317`). -/
theorem mapSuccessProb_eq_inv_card_mul_integral
    {G Y T : Type*} [Fintype G] [Nonempty G] [MeasurableSpace Y] [MeasurableSpace T]
    (μT : Measure T) [IsProbabilityMeasure μT] (μY : Measure Y) [SigmaFinite μY]
    (pYKT : G → T → Y → ℝ) (hnn : ∀ k t y, 0 ≤ pYKT k t y)
    (hmeas : ∀ k, Measurable (fun p : T × Y ↦ pYKT k p.1 p.2))
    (hint : ∀ k t, Integrable (pYKT k t) μY) (hnorm : ∀ k t, ∫ y, pYKT k t y ∂μY = 1)
    (post : T × Y → PMF G)
    (hbayes : ∀ t y k,
      (post (t, y) k).toReal * (∑ k' : G, (Fintype.card G : ℝ)⁻¹ * pYKT k' t y) =
        (Fintype.card G : ℝ)⁻¹ * pYKT k t y) :
    let pYT : T × Y → ℝ := fun p ↦ ∑ k : G, (Fintype.card G : ℝ)⁻¹ * pYKT k p.1 p.2
    mapSuccessProb ((μT.prod μY).withDensity fun p ↦ ENNReal.ofReal (pYT p)) post =
      (Fintype.card G : ℝ)⁻¹ *
        ∫ t, ∫ y, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ pYKT k t y) ∂μY ∂μT := by
  intro pYT
  have hinv : (0 : ℝ) < (Fintype.card G : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hp0 : ∀ p, 0 ≤ pYT p := fun p ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg hinv.le (hnn k p.1 p.2)
  have hsup_eq : ∀ p : T × Y, pYT p * maxProb (post p) =
      (Fintype.card G : ℝ)⁻¹ * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ pYKT k p.1 p.2) := by
    intro ⟨t, y⟩
    rw [maxProb_def, mul_sup'_eq Finset.univ_nonempty (hp0 (t, y)),
      mul_sup'_eq Finset.univ_nonempty hinv.le]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ by rw [mul_comm, hbayes t y k]
  have hsi : Integrable (fun p : T × Y ↦
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ pYKT k p.1 p.2)) (μT.prod μY) := by
    simpa using integrable_sup'_ite (fun _ : G ↦ True) (fun k (p : T × Y) ↦ pYKT k p.1 p.2)
      (fun k p ↦ hnn k p.1 p.2)
      (fun k ↦ integrable_prod_of_norm_one (hmeas k) (fun p ↦ hnn k p.1 p.2) (hint k) (hnorm k))
  have hpYT_meas : Measurable (fun p ↦ ENNReal.ofReal (pYT p)) :=
    (Finset.measurable_sum _ fun k _ ↦ (hmeas k).const_mul _).ennreal_ofReal
  rw [mapSuccessProb_def, integral_withDensity_eq_integral_toReal_smul hpYT_meas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hp0 _), smul_eq_mul, hsup_eq]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_prod _ hsi]

/-- **Theorem 2 (Generalized Fano's Inequality at $\alpha = +\infty$)** (`main.tex:276-286`):
for a uniformly distributed secret $K$ on a finite nonempty alphabet of size $M$ independent of
$T$, $I_\infty(K; Y | T) = d_\infty(\mathbb{P}_s \| 1/M) = \log(M \mathbb{P}_s)$. -/
theorem thm2_fano_equality_infty
    {G Y T : Type*} [Fintype G] [Nonempty G] [MeasurableSpace Y] [MeasurableSpace T]
    (μT : Measure T) [IsProbabilityMeasure μT] (μY : Measure Y) [SigmaFinite μY]
    (pK : PMF G) (hunif : ∀ k, (pK k).toReal = (Fintype.card G : ℝ)⁻¹)
    (pYKT : G → T → Y → ℝ) (hnn : ∀ k t y, 0 ≤ pYKT k t y)
    (hmeas : ∀ k, Measurable (fun p : T × Y ↦ pYKT k p.1 p.2))
    (hint : ∀ k t, Integrable (pYKT k t) μY) (hnorm : ∀ k t, ∫ y, pYKT k t y ∂μY = 1) :
    let Ps := (Fintype.card G : ℝ)⁻¹ *
      ∫ t, ∫ y, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ pYKT k t y) ∂μY ∂μT
    condMaxInfo μT (fun _ ↦ pK) pYKT μY = binaryMaxDiv Ps (Fintype.card G : ℝ)⁻¹ ∧
      binaryMaxDiv Ps (Fintype.card G : ℝ)⁻¹ = Real.log ((Fintype.card G : ℝ) * Ps) := by
  intro Ps
  have hM : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : (0 : ℝ) < (Fintype.card G : ℝ)⁻¹ := inv_pos.mpr hM
  have hMPs : (Fintype.card G : ℝ) * Ps =
      ∫ t, ∫ y, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ pYKT k t y) ∂μY ∂μT := by
    dsimp only [Ps]; rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  have hcond : condMaxInfo μT (fun _ ↦ pK) pYKT μY = Real.log ((Fintype.card G : ℝ) * Ps) := by
    rw [condMaxInfo_def, hMPs]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ integral_congr_ae
      (Filter.Eventually.of_forall fun y ↦ Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ by
        rw [hunif k, ite_t hinv]))
  have hge1 : 1 ≤ (Fintype.card G : ℝ) * Ps := by
    rw [hMPs]; obtain ⟨k₀⟩ := ‹Nonempty G›
    have hki : ∀ k, Integrable (fun p : T × Y ↦ pYKT k p.1 p.2) (μT.prod μY) := fun k ↦
      integrable_prod_of_norm_one (hmeas k) (fun p ↦ hnn k p.1 p.2) (hint k) (hnorm k)
    have hsi : Integrable (fun p : T × Y ↦
        Finset.univ.sup' Finset.univ_nonempty (fun k ↦ pYKT k p.1 p.2)) (μT.prod μY) := by
      simpa using integrable_sup'_ite (fun _ : G ↦ True) (fun k (p : T × Y) ↦ pYKT k p.1 p.2)
        (fun k p ↦ hnn k p.1 p.2) hki
    have hle := integral_mono (hki k₀) hsi fun p ↦
      Finset.le_sup' (f := fun k ↦ pYKT k p.1 p.2) (Finset.mem_univ k₀)
    rw [MeasureTheory.integral_prod _ (hki k₀), MeasureTheory.integral_prod _ hsi] at hle
    simpa [hnorm] using hle
  have hbd : binaryMaxDiv Ps (Fintype.card G : ℝ)⁻¹ = Real.log ((Fintype.card G : ℝ) * Ps) := by
    rw [binaryMaxDiv_def, ite_t hinv, div_inv_eq_mul, mul_comm]; congr 1
    by_cases h1q : 0 < 1 - (Fintype.card G : ℝ)⁻¹
    · rw [ite_t h1q]
      exact max_eq_left (((div_le_one h1q).mpr
        (by linarith [(inv_le_iff_one_le_mul₀' hM).mpr hge1])).trans hge1)
    · rw [ite_f h1q]; exact max_eq_left (by linarith)
  exact ⟨hcond.trans hbd.symm, hbd⟩

end Theorem2

/-! ### Section 5: Theorem 3 (Linear Bound) and Remarks 1 & 2 -/

section Theorem3

/-- Inequality (18) (`main.tex:342-346`): for finite `T`,
$I_\infty(K; Y | T) \le I_\infty(K, T; Y)$. -/
theorem condMaxInfo_le_maxInfo
    {K T Y : Type*} [Fintype K] [Nonempty K] [Fintype T] [Nonempty T]
    [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace Y]
    (pK : PMF K) (pT : PMF T) (pKT : PMF (K × T))
    (hprod : ∀ k t, (pKT (k, t)).toReal = (pK k).toReal * (pT t).toReal)
    (pYKT : K → T → Y → ℝ) (μY : Measure Y)
    (hnn : ∀ k t y, 0 ≤ pYKT k t y) (hint : ∀ k t, Integrable (pYKT k t) μY)
    (hnorm : ∀ k t, ∫ y, pYKT k t y ∂μY = 1) :
    condMaxInfo pT.toMeasure (fun _ ↦ pK) pYKT μY ≤
      maxInfo pKT (fun kt y ↦ pYKT kt.1 kt.2 y) μY := by
  let gK : T → Y → ℝ := fun t y ↦
    Finset.univ.sup' Finset.univ_nonempty (fun k ↦ if 0 < (pK k).toReal then pYKT k t y else 0)
  let gKT : Y → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty
    (fun kt : K × T ↦ if 0 < (pKT kt).toReal then pYKT kt.1 kt.2 y else 0)
  have hgKi : ∀ t, Integrable (gK t) μY := fun t ↦
    integrable_sup'_ite (fun k ↦ 0 < (pK k).toReal) (fun k y ↦ pYKT k t y)
      (fun k y ↦ hnn k t y) (fun k ↦ hint k t)
  have hgKTi : Integrable gKT μY :=
    integrable_sup'_ite (fun kt : K × T ↦ 0 < (pKT kt).toReal) (fun kt y ↦ pYKT kt.1 kt.2 y)
      (fun kt y ↦ hnn kt.1 kt.2 y) (fun kt ↦ hint kt.1 kt.2)
  have hpt : ∀ y, ∑ t : T, (pT t).toReal * gK t y ≤ gKT y := fun y ↦ calc
    ∑ t : T, (pT t).toReal * gK t y
      ≤ ∑ t : T, (pT t).toReal * gKT y := Finset.sum_le_sum fun t _ ↦ by
        rcases (ENNReal.toReal_nonneg (a := pT t)).eq_or_lt with h0 | htp
        · simp [← h0]
        · refine mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun k _ ↦ ?_) htp.le
          split_ifs with hk
          · have h := Finset.le_sup' (f := fun kt : K × T ↦
              if 0 < (pKT kt).toReal then pYKT kt.1 kt.2 y else 0) (Finset.mem_univ (k, t))
            rwa [ite_t (by rw [hprod k t]; exact mul_pos hk htp)] at h
          · exact sup'_ite_nn (fun kt : K × T ↦ 0 < (pKT kt).toReal) (fun kt ↦ pYKT kt.1 kt.2 y)
              (fun kt ↦ hnn kt.1 kt.2 y)
    _ = gKT y := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
  have hfin : Integrable (fun t ↦ ∫ y, gK t y ∂μY) pT.toMeasure := Integrable.of_finite
  have hpos : 0 < ∫ t, ∫ y, gK t y ∂μY ∂pT.toMeasure := by
    rw [MeasureTheory.integral_fintype hfin]
    have hge : (1 : ℝ) ≤ ∑ t : T, (pT.toMeasure.real {t}) • ∫ y, gK t y ∂μY := calc
      (1 : ℝ) = ∑ t : T, (pT t).toReal * 1 := by simp [sum_pmf_toReal]
      _ ≤ _ := Finset.sum_le_sum fun t _ ↦ by
        rw [smul_eq_mul, Measure.real_def,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        exact mul_le_mul_of_nonneg_left
          (one_le_integral_sup'_ite pK (fun k y ↦ pYKT k t y) (fun k y ↦ hnn k t y)
            (fun k ↦ hint k t) (fun k ↦ hnorm k t)) ENNReal.toReal_nonneg
    linarith
  rw [condMaxInfo_def, maxInfo_def]
  refine Real.log_le_log hpos ?_
  change ∫ t, ∫ y, gK t y ∂μY ∂pT.toMeasure ≤ ∫ y, gKT y ∂μY
  rw [MeasureTheory.integral_fintype hfin,
    show (∑ t : T, (pT.toMeasure.real {t}) • ∫ y, gK t y ∂μY) =
        ∫ y, ∑ t : T, (pT t).toReal * gK t y ∂μY by
      rw [integral_sum_fun Finset.univ fun t _ ↦ (hgKi t).const_mul _]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [smul_eq_mul, Measure.real_def,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          MeasureTheory.integral_const_mul]]
  exact integral_mono (integrable_sum_fun Finset.univ fun t _ ↦ (hgKi t).const_mul _) hgKTi hpt

/-- **Data Processing Inequality for Sibson's $\alpha$-Information** (`main.tex:348-351`, eq. 19):
for a Markov chain $U \to X \to Y$ and $\alpha > 0$ ($\alpha \ne 1$),
$I_\alpha(U; Y) \le I_\alpha(X; Y)$. -/
theorem sibsonInfoDensity_dpi
    {U X Y : Type*} [Fintype U] [Nonempty U] [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (pU : PMF U) (pXU : U → PMF X) (pYX : X → Y → ℝ) (μY : Measure Y)
    (hnn : ∀ x y, 0 ≤ pYX x y) (hint : ∀ x, Integrable (pYX x) μY)
    (hnorm : ∀ x, ∫ y, pYX x y ∂μY = 1) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    let pX : PMF X := pU.bind pXU
    let pYU : U → Y → ℝ := fun u y ↦ ∑ x : X, (pXU u x).toReal * pYX x y
    sibsonInfoDensity α pU pYU μY ≤ sibsonInfoDensity α pX pYX μY := by
  intro pX pYU
  have hp0 : ∀ u y, 0 ≤ pYU u y := fun u y ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hnn x y)
  have hpi : ∀ u, Integrable (pYU u) μY := fun u ↦
    integrable_sum_fun Finset.univ fun x _ ↦ (hint x).const_mul _
  have hpn : ∀ u, ∫ y, pYU u y ∂μY = 1 := fun u ↦ by
    rw [integral_sum_fun Finset.univ fun x _ ↦ (hint x).const_mul _]
    simp_rw [MeasureTheory.integral_const_mul, hnorm, mul_one]; exact sum_pmf_toReal (pXU u)
  rw [sibsonInfoDensity_def, sibsonInfoDensity_def]
  simp_rw [sum_ite_pos_rpow pU (fun u ↦ pYU u _), sum_ite_pos_rpow pX (fun x ↦ pYX x _)]
  exact sibson_dpi_core (fun _ ↦ pU) (fun _ ↦ pXU) pYX hnn hα₀ hα₁
    (integrable_rpow_wsum (fun _ ↦ pU) (fun _ ↦ aemeasurable_const) pYU hp0 hpi hα₀)
    (integrable_rpow_wsum (fun _ ↦ pX) (fun _ ↦ aemeasurable_const) pYX hnn hint hα₀)
    (lt_of_lt_of_le (Real.rpow_pos_of_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _)
      (inv_card_rpow_le_integral_wsum pU pYU hp0 hpi hpn hα₀))
    (lt_of_lt_of_le (Real.rpow_pos_of_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _)
      (inv_card_rpow_le_integral_wsum pX pYX hnn hint hnorm hα₀))

/-- **Data Processing Inequality for Max-Information** (`main.tex:348-356`):
for a Markov chain $U \to X \to Y$, $I_\infty(U; Y) \le I_\infty(X; Y)$. -/
theorem maxInfo_dpi
    {U X Y : Type*} [Fintype U] [Nonempty U] [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (pU : PMF U) (pXU : U → PMF X) (pYX : X → Y → ℝ) (μY : Measure Y)
    (hnn : ∀ x y, 0 ≤ pYX x y) (hint : ∀ x, Integrable (pYX x) μY)
    (hnorm : ∀ x, ∫ y, pYX x y ∂μY = 1) :
    let pX : PMF X := pU.bind pXU
    let pYU : U → Y → ℝ := fun u y ↦ ∑ x : X, (pXU u x).toReal * pYX x y
    maxInfo pU pYU μY ≤ maxInfo pX pYX μY := by
  intro pX pYU
  have hp0 : ∀ u y, 0 ≤ pYU u y := fun u y ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hnn x y)
  have hpi : ∀ u, Integrable (pYU u) μY := fun u ↦
    integrable_sum_fun Finset.univ fun x _ ↦ (hint x).const_mul _
  have hpn : ∀ u, ∫ y, pYU u y ∂μY = 1 := fun u ↦ by
    rw [integral_sum_fun Finset.univ fun x _ ↦ (hint x).const_mul _]
    simp_rw [MeasureTheory.integral_const_mul, hnorm, mul_one]; exact sum_pmf_toReal (pXU u)
  rw [maxInfo_def, maxInfo_def]
  refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_integral_sup'_ite pU pYU hp0 hpi hpn))
    (integral_mono (integrable_sup'_ite (fun u ↦ 0 < (pU u).toReal) pYU hp0 hpi)
      (integrable_sup'_ite (fun x ↦ 0 < (pX x).toReal) pYX hnn hint) fun y ↦
        Finset.sup'_le _ _ fun u _ ↦ by
          split_ifs with hu
          · calc
              pYU u y ≤ ∑ x : X, (pXU u x).toReal * Finset.univ.sup' Finset.univ_nonempty
                  (fun x' ↦ if 0 < (pX x').toReal then pYX x' y else 0) :=
                Finset.sum_le_sum fun x _ ↦ by
                  rcases (ENNReal.toReal_nonneg (a := pXU u x)).eq_or_lt with h0 | hxp
                  · simp [← h0]
                  · have hpx : 0 < (pX x).toReal := by
                      rw [pmf_bind_toReal pU pXU x]
                      exact lt_of_lt_of_le (mul_pos hu hxp)
                        (Finset.single_le_sum (f := fun u' ↦ (pU u').toReal * (pXU u' x).toReal)
                          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                          (Finset.mem_univ u))
                    have h := Finset.le_sup' (f := fun x' ↦
                      if 0 < (pX x').toReal then pYX x' y else 0) (Finset.mem_univ x)
                    rw [ite_t hpx] at h; exact mul_le_mul_of_nonneg_left h hxp.le
              _ = _ := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
          · exact sup'_ite_nn (fun x ↦ 0 < (pX x).toReal) (fun x ↦ pYX x y) (fun x ↦ hnn x y))

/-- **i.i.d. Additivity of Sibson's $\alpha$-Information** (`main.tex:352-355`, eq. 20). -/
theorem sibsonInfoDensity_iid
    {X Y : Type*} [Fintype X] [MeasurableSpace Y]
    (m : ℕ) (pX : PMF X) (pX_prod : PMF (Fin m → X))
    (hprod : ∀ xm, (pX_prod xm).toReal = ∏ j : Fin m, (pX (xm j)).toReal)
    (pYX : X → Y → ℝ) (μY : Measure Y) [SigmaFinite μY]
    (hnn : ∀ x y, 0 ≤ pYX x y) (α : ℝ) :
    sibsonInfoDensity α pX_prod (fun xm ym ↦ ∏ j : Fin m, pYX (xm j) (ym j))
      (Measure.pi fun _ : Fin m ↦ μY) = (m : ℝ) * sibsonInfoDensity α pX pYX μY := by
  rw [sibsonInfoDensity_def, sibsonInfoDensity_def]
  let φ : Y → ℝ := fun y ↦
    (∑ x : X, if 0 < (pX x).toReal then pYX x y ^ α * (pX x).toReal else 0) ^ α⁻¹
  have hfac : ∀ ym : Fin m → Y,
      (∑ xm : Fin m → X, if 0 < (pX_prod xm).toReal then
          (∏ j : Fin m, pYX (xm j) (ym j)) ^ α * (pX_prod xm).toReal else 0) ^ α⁻¹ =
        ∏ j : Fin m, φ (ym j) := fun ym ↦ by
    rw [show (∑ xm : Fin m → X, if 0 < (pX_prod xm).toReal then
          (∏ j : Fin m, pYX (xm j) (ym j)) ^ α * (pX_prod xm).toReal else 0) =
        ∏ j : Fin m, ∑ x : X, if 0 < (pX x).toReal then
          pYX x (ym j) ^ α * (pX x).toReal else 0 by
      rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun xm _ ↦ ?_; rw [hprod xm]
      by_cases hall : ∀ j : Fin m, 0 < (pX (xm j)).toReal
      · rw [ite_t (Finset.prod_pos fun j _ ↦ hall j),
          prod_rpow_nn Finset.univ _ (fun j _ ↦ hnn (xm j) (ym j)), ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ (ite_t (hall j)).symm
      · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (le_antisymm hj₀ ENNReal.toReal_nonneg),
          ite_f (lt_irrefl _)]
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_f (not_lt.mpr hj₀))).symm,
      prod_rpow_nn Finset.univ _ fun j _ ↦ Finset.sum_nonneg fun x _ ↦ by
        split_ifs with hx; · exact mul_nonneg (Real.rpow_nonneg (hnn x (ym j)) _) hx.le
        · exact le_rfl]
  simp_rw [hfac]
  rw [MeasureTheory.integral_fintype_prod_eq_pow φ, Fintype.card_fin, Real.log_pow]; ring

/-- **i.i.d. Additivity of Max-Information** (`main.tex:352-356`). -/
theorem maxInfo_iid
    {X Y : Type*} [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (m : ℕ) (pX : PMF X) (pX_prod : PMF (Fin m → X))
    (hprod : ∀ xm, (pX_prod xm).toReal = ∏ j : Fin m, (pX (xm j)).toReal)
    (pYX : X → Y → ℝ) (μY : Measure Y) [SigmaFinite μY] (hnn : ∀ x y, 0 ≤ pYX x y) :
    maxInfo pX_prod (fun xm ym ↦ ∏ j : Fin m, pYX (xm j) (ym j))
      (Measure.pi fun _ : Fin m ↦ μY) = (m : ℝ) * maxInfo pX pYX μY := by
  rw [maxInfo_def, maxInfo_def]
  let φ : Y → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty
    (fun x : X ↦ if 0 < (pX x).toReal then pYX x y else 0)
  have hφ0 : ∀ y, 0 ≤ φ y := fun y ↦
    sup'_ite_nn (fun x ↦ 0 < (pX x).toReal) (fun x ↦ pYX x y) (fun x ↦ hnn x y)
  have hfac : ∀ ym : Fin m → Y,
      Finset.univ.sup' Finset.univ_nonempty (fun xm : Fin m → X ↦
          if 0 < (pX_prod xm).toReal then ∏ j : Fin m, pYX (xm j) (ym j) else 0) =
        ∏ j : Fin m, φ (ym j) := fun ym ↦ le_antisymm
    (Finset.sup'_le _ _ fun xm _ ↦ by
      split_ifs with hxm
      · rw [hprod xm] at hxm
        have hall : ∀ j : Fin m, 0 < (pX (xm j)).toReal := fun j ↦ by
          by_contra h
          rw [Finset.prod_eq_zero (Finset.mem_univ j)
            (le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg)] at hxm
          exact lt_irrefl _ hxm
        exact prod_le_prod_nn Finset.univ (fun j _ ↦ hnn (xm j) (ym j)) fun j _ ↦ by
          have h := Finset.le_sup' (f := fun x ↦ if 0 < (pX x).toReal then pYX x (ym j) else 0)
            (Finset.mem_univ (xm j))
          rwa [ite_t (hall j)] at h
      · exact Finset.prod_nonneg fun j _ ↦ hφ0 (ym j))
    (by
      by_cases hpos : ∀ j : Fin m, 0 < φ (ym j)
      · have hex : ∀ j : Fin m, ∃ x : X, 0 < (pX x).toReal ∧ pYX x (ym j) = φ (ym j) := fun j ↦ by
          obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun x : X ↦ if 0 < (pX x).toReal then pYX x (ym j) else 0)
          have hxp : 0 < (pX x).toReal := by by_contra h; rw [ite_f h] at hx; linarith [hpos j]
          rw [ite_t hxp] at hx; exact ⟨x, hxp, hx.symm⟩
        choose xm hxm_p hxm_e using hex
        have hle := Finset.le_sup' (f := fun xm' : Fin m → X ↦
          if 0 < (pX_prod xm').toReal then ∏ j : Fin m, pYX (xm' j) (ym j) else 0)
          (Finset.mem_univ xm)
        rw [ite_t (by rw [hprod xm]; exact Finset.prod_pos fun j _ ↦ hxm_p j)] at hle
        rw [Finset.prod_congr rfl fun j _ ↦ (hxm_e j).symm]; exact hle
      · push Not at hpos; obtain ⟨j₀, hj₀⟩ := hpos
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (le_antisymm hj₀ (hφ0 (ym j₀)))]
        exact sup'_ite_nn (fun xm ↦ 0 < (pX_prod xm).toReal)
          (fun xm ↦ ∏ j : Fin m, pYX (xm j) (ym j))
          (fun xm ↦ Finset.prod_nonneg fun j _ ↦ hnn (xm j) (ym j)))
  simp_rw [hfac]
  rw [MeasureTheory.integral_fintype_prod_eq_pow φ, Fintype.card_fin, Real.log_pow]

/-- **Theorem 3 (Linear Bound)** (`main.tex:330-357`):
for a uniform secret $K$ on $G$ of size $M$, independent of $T^m$, Markov chain
$(K, T^m) \to X^m \to Y^m$ with i.i.d. sensitive shares and memoryless side channel,
$\log(M \mathbb{P}_s) \le m I_\infty(X; Y)$. -/
theorem thm3_linear_bound
    {G T X Y : Type*} [Fintype G] [Nonempty G] [Finite T] [Nonempty T]
    [Fintype X] [Nonempty X]
    [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace Y]
    (m : ℕ) (pK : PMF G) (hunif : ∀ k, (pK k).toReal = (Fintype.card G : ℝ)⁻¹)
    (pT : PMF (Fin m → T)) (pKT : PMF (G × (Fin m → T)))
    (hKT_prod : ∀ k tm, (pKT (k, tm)).toReal = (pK k).toReal * (pT tm).toReal)
    (pX_of_KT : G × (Fin m → T) → PMF (Fin m → X)) (pX : PMF X)
    (hX_iid : ∀ xm, ((pKT.bind pX_of_KT) xm).toReal = ∏ j : Fin m, (pX (xm j)).toReal)
    (pYX : X → Y → ℝ) (μY : Measure Y) [SigmaFinite μY]
    (hnn : ∀ x y, 0 ≤ pYX x y) (hmeas : ∀ x, Measurable (pYX x))
    (hint : ∀ x, Integrable (pYX x) μY) (hnorm : ∀ x, ∫ y, pYX x y ∂μY = 1) :
    let μY_prod : Measure (Fin m → Y) := Measure.pi fun _ : Fin m ↦ μY
    let pYX_prod : (Fin m → X) → (Fin m → Y) → ℝ := fun xm ym ↦ ∏ j : Fin m, pYX (xm j) (ym j)
    let pYKT : G → (Fin m → T) → (Fin m → Y) → ℝ :=
      fun k tm ym ↦ ∑ xm : Fin m → X, (pX_of_KT (k, tm) xm).toReal * pYX_prod xm ym
    let Ps := (Fintype.card G : ℝ)⁻¹ *
      ∫ tm, ∫ ym, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ pYKT k tm ym) ∂μY_prod
        ∂pT.toMeasure
    Real.log ((Fintype.card G : ℝ) * Ps) ≤ (m : ℝ) * maxInfo pX pYX μY := by
  let _ : Fintype T := Fintype.ofFinite T
  intro μY_prod pYX_prod pYKT Ps
  have hp0 : ∀ xm ym, 0 ≤ pYX_prod xm ym := fun xm ym ↦
    Finset.prod_nonneg fun j _ ↦ hnn (xm j) (ym j)
  have hpi : ∀ xm, Integrable (pYX_prod xm) μY_prod := fun xm ↦
    MeasureTheory.Integrable.fintype_prod fun j ↦ hint (xm j)
  have hpn : ∀ xm, ∫ ym, pYX_prod xm ym ∂μY_prod = 1 := fun xm ↦ by
    dsimp only [pYX_prod, μY_prod]; rw [MeasureTheory.integral_fintype_prod_eq_prod]; simp [hnorm]
  have h0 : ∀ k tm ym, 0 ≤ pYKT k tm ym := fun k tm ym ↦
    Finset.sum_nonneg fun xm _ ↦ mul_nonneg ENNReal.toReal_nonneg (hp0 xm ym)
  have hi : ∀ k tm, Integrable (pYKT k tm) μY_prod := fun k tm ↦
    integrable_sum_fun Finset.univ fun xm _ ↦ (hpi xm).const_mul _
  have hn : ∀ k tm, ∫ ym, pYKT k tm ym ∂μY_prod = 1 := fun k tm ↦ by
    dsimp only [pYKT]; rw [integral_sum_fun Finset.univ fun xm _ ↦ (hpi xm).const_mul _]
    simp_rw [MeasureTheory.integral_const_mul, hpn, mul_one]
    exact sum_pmf_toReal (pX_of_KT (k, tm))
  have hm : ∀ k, Measurable (fun p : (Fin m → T) × (Fin m → Y) ↦ pYKT k p.1 p.2) := fun k ↦
    Finset.measurable_sum _ fun xm _ ↦
      ((measurable_of_countable (fun tm : Fin m → T ↦ (pX_of_KT (k, tm) xm).toReal)).comp
        measurable_fst).mul (Finset.measurable_prod _ fun j _ ↦
          (hmeas (xm j)).comp ((measurable_pi_apply j).comp measurable_snd))
  have h2 := thm2_fano_equality_infty pT.toMeasure μY_prod pK hunif pYKT h0 hm hi hn
  calc
    Real.log ((Fintype.card G : ℝ) * Ps)
      = condMaxInfo pT.toMeasure (fun _ ↦ pK) pYKT μY_prod := (h2.1.trans h2.2).symm
    _ ≤ maxInfo pKT (fun kt ym ↦ pYKT kt.1 kt.2 ym) μY_prod :=
      condMaxInfo_le_maxInfo pK pT pKT hKT_prod pYKT μY_prod h0 hi hn
    _ ≤ maxInfo (pKT.bind pX_of_KT) pYX_prod μY_prod :=
      maxInfo_dpi pKT pX_of_KT pYX_prod μY_prod hp0 hpi hpn
    _ = (m : ℝ) * maxInfo pX pYX μY := maxInfo_iid m pX (pKT.bind pX_of_KT) hX_iid pYX μY hnn

/-- **Remark 1 (Conditional DPI)** (`main.tex:359-361`):
for a conditional Markov chain $K \to X \to Y$ given $T$ and $\alpha > 0$ ($\alpha \ne 1$),
$I_\alpha(K; Y | T) \le I_\alpha(X; Y | T)$. -/
theorem condSibsonInfoDensity_dpi
    {K X Y T : Type*} [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableSpace T]
    (μT : Measure T) [IsProbabilityMeasure μT]
    (pKT : T → PMF K) (hpKT_meas : ∀ k, Measurable (fun t ↦ (pKT t k).toReal))
    (pXKT : T → K → PMF X) (hpXKT_meas : ∀ k x, Measurable (fun t ↦ (pXKT t k x).toReal))
    (pYXT : X → T → Y → ℝ) (μY : Measure Y) [SigmaFinite μY]
    (hnn : ∀ x t y, 0 ≤ pYXT x t y) (hmeas : ∀ x, Measurable (fun p : T × Y ↦ pYXT x p.1 p.2))
    (hint : ∀ x t, Integrable (pYXT x t) μY) (hnorm : ∀ x t, ∫ y, pYXT x t y ∂μY = 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    let pXT : T → PMF X := fun t ↦ (pKT t).bind (pXKT t)
    let pYKT : K → T → Y → ℝ := fun k t y ↦ ∑ x : X, (pXKT t k x).toReal * pYXT x t y
    condSibsonInfoDensity α μT pKT pYKT μY ≤ condSibsonInfoDensity α μT pXT pYXT μY := by
  intro pXT pYKT
  have h0 : ∀ k t y, 0 ≤ pYKT k t y := fun k t y ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hnn x t y)
  have hm : ∀ k, Measurable (fun p : T × Y ↦ pYKT k p.1 p.2) := fun k ↦
    Finset.measurable_sum _ fun x _ ↦ ((hpXKT_meas k x).comp measurable_fst).mul (hmeas x)
  have hi : ∀ k t, Integrable (pYKT k t) μY := fun k t ↦
    integrable_sum_fun Finset.univ fun x _ ↦ (hint x t).const_mul _
  have hn : ∀ k t, ∫ y, pYKT k t y ∂μY = 1 := fun k t ↦ by
    dsimp only [pYKT]; rw [integral_sum_fun Finset.univ fun x _ ↦ (hint x t).const_mul _]
    simp_rw [MeasureTheory.integral_const_mul, hnorm, mul_one]; exact sum_pmf_toReal (pXKT t k)
  have hpXm : ∀ x, Measurable (fun t ↦ (pXT t x).toReal) := fun x ↦ by
    dsimp only [pXT]; simp_rw [pmf_bind_toReal]
    exact Finset.measurable_sum _ fun k _ ↦ (hpKT_meas k).mul (hpXKT_meas k x)
  have hgKi := integrable_rpow_wsum (μ := μT.prod μY) (fun p : T × Y ↦ pKT p.1)
    (fun k ↦ ((hpKT_meas k).comp measurable_fst).aemeasurable)
    (fun k (p : T × Y) ↦ pYKT k p.1 p.2) (fun k p ↦ h0 k p.1 p.2)
    (fun k ↦ integrable_prod_of_norm_one (hm k) (fun p ↦ h0 k p.1 p.2) (hi k) (hn k)) hα₀
  have hgXi := integrable_rpow_wsum (μ := μT.prod μY) (fun p : T × Y ↦ pXT p.1)
    (fun x ↦ ((hpXm x).comp measurable_fst).aemeasurable)
    (fun x (p : T × Y) ↦ pYXT x p.1 p.2) (fun x p ↦ hnn x p.1 p.2)
    (fun x ↦ integrable_prod_of_norm_one (hmeas x) (fun p ↦ hnn x p.1 p.2) (hint x) (hnorm x)) hα₀
  rw [condSibsonInfoDensity_def, condSibsonInfoDensity_def]
  simp_rw [sum_ite_pos_rpow (pKT _) (fun k ↦ pYKT k _ _),
    sum_ite_pos_rpow (pXT _) (fun x ↦ pYXT x _ _)]
  rw [← MeasureTheory.integral_prod _ hgKi, ← MeasureTheory.integral_prod _ hgXi]
  exact sibson_dpi_core (fun p : T × Y ↦ pKT p.1) (fun p : T × Y ↦ pXKT p.1)
    (fun x (p : T × Y) ↦ pYXT x p.1 p.2) (fun x p ↦ hnn x p.1 p.2) hα₀ hα₁ hgKi hgXi
    (integral_rpow_wsum_prod_pos (μT := μT) (μY := μY) pKT pYKT h0 hi hn hα₀ hgKi)
    (integral_rpow_wsum_prod_pos (μT := μT) (μY := μY) pXT pYXT hnn hint hnorm hα₀ hgXi)

/-- **Remark 2 (Monotonicity in Observed Side Information)** (`main.tex:362-369`):
$I_\infty(X; Y) \le I_\infty(X; Y, T)$. -/
theorem maxInfo_le_maxInfo_with_side
    {X Y T : Type*} [Fintype X] [Nonempty X] [MeasurableSpace Y] [MeasurableSpace T]
    (pX : PMF X) (pYX : X → Y → ℝ) (pYTX : X → Y × T → ℝ)
    (μY : Measure Y) [SigmaFinite μY] (μT : Measure T) [SigmaFinite μT]
    (hnn : ∀ x p, 0 ≤ pYTX x p) (hint : ∀ x, Integrable (pYTX x) (μY.prod μT))
    (hmarg : ∀ x y, ∫ t, pYTX x (y, t) ∂μT = pYX x y)
    (hnorm : ∀ x, ∫ p, pYTX x p ∂(μY.prod μT) = 1) :
    maxInfo pX pYX μY ≤ maxInfo pX pYTX (μY.prod μT) := by
  let gYT : Y × T → ℝ := fun p ↦
    Finset.univ.sup' Finset.univ_nonempty (fun x ↦ if 0 < (pX x).toReal then pYTX x p else 0)
  have hp0 : ∀ x y, 0 ≤ pYX x y := fun x y ↦ by
    rw [← hmarg x y]; exact integral_nonneg fun t ↦ hnn x (y, t)
  have hpi : ∀ x, Integrable (pYX x) μY := fun x ↦
    (hint x).integral_prod_left.congr (Filter.Eventually.of_forall (hmarg x))
  have hpn : ∀ x, ∫ y, pYX x y ∂μY = 1 := fun x ↦ by
    have h := MeasureTheory.integral_prod (pYTX x) (hint x)
    simp_rw [hmarg x] at h; rw [← h, hnorm x]
  have hgYTi : Integrable gYT (μY.prod μT) :=
    integrable_sup'_ite (fun x ↦ 0 < (pX x).toReal) pYTX hnn hint
  rw [maxInfo_def, maxInfo_def, MeasureTheory.integral_prod gYT hgYTi]
  refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_integral_sup'_ite pX pYX hp0 hpi hpn))
    (integral_mono_ae (integrable_sup'_ite (fun x ↦ 0 < (pX x).toReal) pYX hp0 hpi)
      hgYTi.integral_prod_left ?_)
  filter_upwards [((integrable_prod_iff hgYTi.aestronglyMeasurable).mp hgYTi).1,
    ae_all_iff.mpr fun x ↦ ((integrable_prod_iff (hint x).aestronglyMeasurable).mp (hint x)).1]
    with y hy_g hy_p
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  split_ifs with hx
  · rw [← hmarg x y]
    exact integral_mono (hy_p x) hy_g fun t ↦ by
      have h := Finset.le_sup' (f := fun x' ↦ if 0 < (pX x').toReal then pYTX x' (y, t) else 0)
        (Finset.mem_univ x)
      rwa [ite_t hx] at h
  · exact integral_nonneg fun t ↦
      sup'_ite_nn (fun x' ↦ 0 < (pX x').toReal) (fun x' ↦ pYTX x' (y, t)) (fun x' ↦ hnn x' (y, t))

end Theorem3

end Papers.arxiv_2305_06276
