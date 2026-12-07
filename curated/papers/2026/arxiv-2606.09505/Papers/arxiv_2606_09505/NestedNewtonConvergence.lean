module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, "Guaranteed Fast Implementation of
   the Split Covariance Intersection Filter: Nested Newton Method Thanks to the Fourth-Order
   Convexity of w-Optimization", arXiv:2606.09505 (v1), https://arxiv.org/abs/2606.09505v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2606_09505.NestedNewton

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Nested Newton Method: Multi-Step Convergence and Error Bounds

Formalization of multi-step convergence, uniqueness, a posteriori bracket error bounds, and
sharpness witnesses for the Nested Newton method from Section 4 (`sec:nested_newton`,
Subsections 4.2 and 4.3) of Hao Li, *"Guaranteed Fast Implementation of the Split Covariance
Intersection Filter: Nested Newton Method Thanks to the Fourth-Order Convexity of
$w$-Optimization"*, `arXiv:2606.09505v1`.

## Main declarations

* Multi-step invariance and bracket monotonicity: `nestedNewtonIter_nested`.
* Global convergence and minimizer attainment: `tendsto_nestedNewtonIter_left_and_right`,
  `tendsto_nestedNewtonIter_eq_of_pos_second_deriv`.
* A posteriori bracket error bound: `abs_sub_root_le_width`.
* Non-trivial intended-domain and fourth-order-convexity sharpness witnesses:
  `quarticWitness`, `negQuarticCounterexample`.

## Source correspondence

* `LI_Hao_EFISCIF.tex`:
  * `\label{sec:proof_nestedness}`, `\label{eq:nestedness}`: `nestedNewtonIter_nested`,
    `tendsto_nestedNewtonIter_left_and_right`,
    `tendsto_nestedNewtonIter_eq_of_pos_second_deriv`, `abs_sub_root_le_width`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_09505

open Filter Topology

/-! ### Multi-Step Iteration Convergence and Error Bounds -/

section Convergence

private def swapNeg (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, -p.1)

private lemma nestedNewtonStep_swapNeg (f : ℝ → ℝ) (p : ℝ × ℝ) :
    nestedNewtonStep (fun t ↦ f (-t)) (swapNeg p) = swapNeg (nestedNewtonStep f p) := by
  rcases p with ⟨a, b⟩
  by_cases hab : a < b <;> by_cases hda : deriv f a < 0 <;> by_cases hdb : 0 < deriv f b <;>
    simp [swapNeg, nestedNewtonStep_def, hab, hda, hdb, deriv_comp_neg_eq,
      nestedNewtonLeft_comp_neg, nestedNewtonRight_comp_neg]

private lemma nestedNewtonIter_swapNeg (f : ℝ → ℝ) (p : ℝ × ℝ) (m : ℕ) :
    nestedNewtonIter (fun t ↦ f (-t)) (swapNeg p) m = swapNeg (nestedNewtonIter f p m) := by
  induction m with
  | zero => simp [nestedNewtonIter_zero]
  | succ m ih =>
    rw [nestedNewtonIter_succ, nestedNewtonIter_succ, ih, nestedNewtonStep_swapNeg]

private lemma neg_deriv_neg_pos {f : ℝ → ℝ} {b : ℝ} (hb : 0 < deriv f b) :
    deriv (fun t ↦ f (-t)) (-b) < 0 := by
  rw [deriv_comp_neg_eq, neg_neg]; exact neg_lt_zero.mpr hb

private lemma contDiffAt_deriv_of_contDiffAt {f : ℝ → ℝ} {a b x : ℝ} (n : ℕ)
    (hC : ∀ y ∈ Set.Icc a b, ContDiffAt ℝ (n + 1 : ℕ) f y) (hx : x ∈ Set.Icc a b) :
    ContDiffAt ℝ n (deriv f) x :=
  (hC x hx).derivWithin (by norm_cast)

private lemma contDiffAt_iteratedDeriv_two_of_contDiffAt4 {f : ℝ → ℝ} {a b x : ℝ}
    (hC4 : ∀ y ∈ Set.Icc a b, ContDiffAt ℝ 4 f y) (hx : x ∈ Set.Icc a b) :
    ContDiffAt ℝ 2 (iteratedDeriv 2 f) x := by
  have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2]
  exact contDiffAt_deriv_of_contDiffAt 2
    (fun y hy ↦ (hC4 y hy).derivWithin (by norm_cast)) hx

private lemma step_left_props {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a ≤ 0) (hb : 0 ≤ deriv f b) :
    let a1 := (nestedNewtonStep f (a, b)).1
    a ≤ a1 ∧ deriv f a1 ≤ 0 ∧
      (∀ xstar ∈ Set.Icc a b, deriv f xstar = 0 → a1 ≤ xstar) := by
  simp only [nestedNewtonStep_def, hab, ↓reduceIte]
  by_cases hneg : deriv f a < 0
  · simp only [hneg, ↓reduceIte]
    have hgt := nestedNewtonLeft_gt_left hab hC4 h2 h4 hneg hb
    have hmem : nestedNewtonLeft f a b ∈ Set.Icc a b :=
      ⟨hgt.le, nestedNewtonLeft_le_right hab hC4 h2 h4 hneg hb⟩
    refine ⟨hgt.le, ?_, nestedNewtonLeft_le_root hab hC4 h2 h4 hneg hb⟩
    calc deriv f (nestedNewtonLeft f a b)
        ≤ nestedNewtonMajorant f a b (nestedNewtonLeft f a b) :=
          deriv_le_nestedNewtonMajorant hab hC4 h4 hmem
      _ = 0 := nestedNewtonMajorant_nestedNewtonLeft_eq_zero hab hC4 h2 h4 hneg hb
  · simp only [hneg, ↓reduceIte]
    exact ⟨le_rfl, ha, fun _ hx _ ↦ hx.1⟩

private lemma step_right_props {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a ≤ 0) (hb : 0 ≤ deriv f b) :
    let b1 := (nestedNewtonStep f (a, b)).2
    b1 ≤ b ∧ 0 ≤ deriv f b1 ∧
      (∀ xstar ∈ Set.Icc a b, deriv f xstar = 0 → xstar ≤ b1) := by
  simp only [nestedNewtonStep_def, hab, ↓reduceIte]
  by_cases hpos : 0 < deriv f b
  · simp only [hpos, ↓reduceIte]
    have hlt := nestedNewtonRight_lt_right hab hC4 h2 h4 ha hpos
    have hmem : nestedNewtonRight f a b ∈ Set.Icc a b :=
      ⟨left_le_nestedNewtonRight hab hC4 h2 h4 ha hpos, hlt.le⟩
    refine ⟨hlt.le, ?_, root_le_nestedNewtonRight hab hC4 h2 h4 ha hpos⟩
    calc (0 : ℝ)
        = nestedNewtonMinorant f a b (nestedNewtonRight f a b) :=
          (nestedNewtonMinorant_nestedNewtonRight_eq_zero hab hC4 h2 h4 ha hpos).symm
      _ ≤ deriv f (nestedNewtonRight f a b) :=
          nestedNewtonMinorant_le_deriv hab hC4 h4 hmem
  · simp only [hpos, ↓reduceIte]
    exact ⟨le_rfl, hb, fun _ hx _ ↦ hx.2⟩

private lemma nestedNewtonIter_invariant {f : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hab0 : a₀ < b₀) (ha0 : deriv f a₀ < 0) (hb0 : 0 < deriv f b₀)
    (hC4 : ∀ x ∈ Set.Icc a₀ b₀, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a₀ b₀))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a₀ b₀)) (m : ℕ) :
    let am := (nestedNewtonIter f (a₀, b₀) m).1
    let bm := (nestedNewtonIter f (a₀, b₀) m).2
    a₀ ≤ am ∧ am ≤ bm ∧ bm ≤ b₀ ∧ deriv f am ≤ 0 ∧ 0 ≤ deriv f bm ∧
      (∀ xstar ∈ Set.Icc a₀ b₀, deriv f xstar = 0 → am ≤ xstar ∧ xstar ≤ bm) := by
  obtain ⟨x₀, hx₀_mem, hx₀_root⟩ := exists_root_Ioo_of_deriv_neg_pos hab0 hC4 ha0 hb0
  have hx₀_Icc : x₀ ∈ Set.Icc a₀ b₀ := Set.Ioo_subset_Icc_self hx₀_mem
  induction m with
  | zero =>
    simp only [nestedNewtonIter_zero]
    exact ⟨le_rfl, hab0.le, le_rfl, ha0.le, hb0.le, fun _ hx _ ↦ hx⟩
  | succ m ih =>
    rcases ih with ⟨ha0m, ham_bm, hbm0, hdam, hdbm, hroots⟩
    set am := (nestedNewtonIter f (a₀, b₀) m).1
    set bm := (nestedNewtonIter f (a₀, b₀) m).2
    rw [nestedNewtonIter_succ]
    by_cases hlt : am < bm
    · have hsub : Set.Icc am bm ⊆ Set.Icc a₀ b₀ := Set.Icc_subset_Icc ha0m hbm0
      have hC4m : ∀ x ∈ Set.Icc am bm, ContDiffAt ℝ 4 f x := fun x hx ↦ hC4 x (hsub hx)
      have h2m : IsSecondOrderConvexOn f (Set.Icc am bm) := IsOrderConvexOn.mono h2 hsub
      have h4m : IsFourthOrderConvexOn f (Set.Icc am bm) := IsOrderConvexOn.mono h4 hsub
      obtain ⟨ha1_ge, hda1, hroots_l⟩ := step_left_props hlt hC4m h2m h4m hdam hdbm
      obtain ⟨hb1_le, hdb1, hroots_r⟩ := step_right_props hlt hC4m h2m h4m hdam hdbm
      have hx0_m := hroots x₀ hx₀_Icc hx₀_root
      refine ⟨ha0m.trans ha1_ge, (hroots_l x₀ hx0_m hx₀_root).trans (hroots_r x₀ hx0_m hx₀_root),
        hb1_le.trans hbm0, hda1, hdb1, fun xstar hxstar hroot ↦ ?_⟩
      have hxm := hroots xstar hxstar hroot
      exact ⟨hroots_l xstar hxm hroot, hroots_r xstar hxm hroot⟩
    · dsimp only [am, bm] at hlt
      simp only [nestedNewtonStep_def, hlt, ↓reduceIte]
      exact ⟨ha0m, ham_bm, hbm0, hdam, hdbm, hroots⟩

/-- Multi-step Nested Newton bracket invariance and monotonicity: every iterate `(am, bm)`
remains nested inside `[a₀, b₀]`, shrinks monotonically, preserves opposite endpoint derivative
signs, and encloses every stationary point of `f` in `[a₀, b₀]`. -/
theorem nestedNewtonIter_nested {f : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hab0 : a₀ < b₀) (ha0 : deriv f a₀ < 0) (hb0 : 0 < deriv f b₀)
    (hC4 : ∀ x ∈ Set.Icc a₀ b₀, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a₀ b₀))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a₀ b₀)) :
    ∀ m : ℕ,
      let am := (nestedNewtonIter f (a₀, b₀) m).1
      let bm := (nestedNewtonIter f (a₀, b₀) m).2
      a₀ ≤ am ∧
      am ≤ (nestedNewtonIter f (a₀, b₀) (m + 1)).1 ∧
      (nestedNewtonIter f (a₀, b₀) (m + 1)).2 ≤ bm ∧
      bm ≤ b₀ ∧
      deriv f am ≤ 0 ∧
      0 ≤ deriv f bm ∧
      (∀ xstar ∈ Set.Icc a₀ b₀, deriv f xstar = 0 → am ≤ xstar ∧ xstar ≤ bm) := by
  intro m
  obtain ⟨ha0m, _, hbm0, hdam, hdbm, hroots⟩ :=
    nestedNewtonIter_invariant hab0 ha0 hb0 hC4 h2 h4 m
  set am := (nestedNewtonIter f (a₀, b₀) m).1
  set bm := (nestedNewtonIter f (a₀, b₀) m).2
  have hstep : am ≤ (nestedNewtonIter f (a₀, b₀) (m + 1)).1 ∧
      (nestedNewtonIter f (a₀, b₀) (m + 1)).2 ≤ bm := by
    rw [nestedNewtonIter_succ]
    by_cases hlt : am < bm
    · have hsub : Set.Icc am bm ⊆ Set.Icc a₀ b₀ := Set.Icc_subset_Icc ha0m hbm0
      exact ⟨(step_left_props hlt (fun x hx ↦ hC4 x (hsub hx))
        (IsOrderConvexOn.mono h2 hsub) (IsOrderConvexOn.mono h4 hsub) hdam hdbm).1,
        (step_right_props hlt (fun x hx ↦ hC4 x (hsub hx))
          (IsOrderConvexOn.mono h2 hsub) (IsOrderConvexOn.mono h4 hsub) hdam hdbm).1⟩
    · dsimp only [am, bm] at hlt
      simp only [nestedNewtonStep_def, hlt, ↓reduceIte]
      exact ⟨le_rfl, le_rfl⟩
  exact ⟨ha0m, hstep.1, hstep.2, hbm0, hdam, hdbm, hroots⟩

private lemma tendsto_left_limit_root {f : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hab0 : a₀ < b₀) (ha0 : deriv f a₀ < 0) (hb0 : 0 < deriv f b₀)
    (hC4 : ∀ x ∈ Set.Icc a₀ b₀, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a₀ b₀))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a₀ b₀)) :
    ∃ La ∈ Set.Icc a₀ b₀,
      Tendsto (fun m ↦ (nestedNewtonIter f (a₀, b₀) m).1) atTop (𝓝 La) ∧
      deriv f La = 0 ∧
      (∀ m : ℕ, (nestedNewtonIter f (a₀, b₀) m).1 ≤ La) := by
  let a : ℕ → ℝ := fun m ↦ (nestedNewtonIter f (a₀, b₀) m).1
  let b : ℕ → ℝ := fun m ↦ (nestedNewtonIter f (a₀, b₀) m).2
  have hnest := fun m ↦ nestedNewtonIter_nested hab0 ha0 hb0 hC4 h2 h4 m
  have hinv := fun m ↦ nestedNewtonIter_invariant hab0 ha0 hb0 hC4 h2 h4 m
  have hmono : Monotone a := monotone_nat_of_le_succ fun m ↦ (hnest m).2.1
  have hbdd : BddAbove (Set.range a) :=
    ⟨b₀, by rintro _ ⟨m, rfl⟩; exact (hinv m).2.1.trans (hinv m).2.2.1⟩
  set La : ℝ := ⨆ m, a m
  have htend_a : Tendsto a atTop (𝓝 La) := tendsto_atTop_ciSup hmono hbdd
  have hle_La : ∀ m : ℕ, a m ≤ La := fun m ↦ le_ciSup hbdd m
  have hLa_mem : La ∈ Set.Icc a₀ b₀ :=
    ⟨(hinv 0).1.trans (hle_La 0), ciSup_le fun m ↦ (hinv m).2.1.trans (hinv m).2.2.1⟩
  have hcont1 : ContinuousOn (deriv f) (Set.Icc a₀ b₀) :=
    fun x hx ↦ (contDiffAt_deriv_of_contDiffAt 3 hC4 hx).continuousAt.continuousWithinAt
  have htend_da : Tendsto (fun m ↦ deriv f (a m)) atTop (𝓝 (deriv f La)) :=
    (hcont1.continuousWithinAt hLa_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a htend_a
        (Eventually.of_forall fun m ↦ ⟨(hinv m).1, (hinv m).2.1.trans (hinv m).2.2.1⟩))
  have hda_le : deriv f La ≤ 0 :=
    le_of_tendsto htend_da (Eventually.of_forall fun m ↦ (hinv m).2.2.2.1)
  have hda_eq : deriv f La = 0 := by
    by_contra hne
    have hda_neg : deriv f La < 0 := lt_of_le_of_ne hda_le hne
    set η : ℝ := -deriv f La
    have hη : 0 < η := neg_pos.mpr hda_neg
    have hmono_df : MonotoneOn (deriv f) (Set.Icc a₀ b₀) :=
      monotoneOn_deriv_of_isSecondOrderConvexOn
        (fun x hx ↦ (hC4 x hx).of_le (by norm_num)) h2
    have hdam_neg : ∀ m : ℕ, deriv f (a m) ≤ -η := fun m ↦ by
      have h1 := hmono_df ⟨(hinv m).1, (hinv m).2.1.trans (hinv m).2.2.1⟩ hLa_mem (hle_La m)
      dsimp only [a, η]
      linarith
    have hanti_b : Antitone b := antitone_nat_of_succ_le fun m ↦ (hnest m).2.2.1
    have hbdd_b : BddBelow (Set.range b) :=
      ⟨a₀, by rintro _ ⟨m, rfl⟩; exact (hinv m).1.trans (hinv m).2.1⟩
    set Lb : ℝ := ⨅ m, b m
    have htend_b : Tendsto b atTop (𝓝 Lb) := tendsto_atTop_ciInf hanti_b hbdd_b
    have hLb_le : ∀ m : ℕ, Lb ≤ b m := fun m ↦ ciInf_le hbdd_b m
    have hLb_mem : Lb ∈ Set.Icc a₀ b₀ :=
      ⟨le_ciInf fun m ↦ (hinv m).1.trans (hinv m).2.1, (ciInf_le hbdd_b 0).trans (hinv 0).2.2.1⟩
    have htend_db : Tendsto (fun m ↦ deriv f (b m)) atTop (𝓝 (deriv f Lb)) :=
      (hcont1.continuousWithinAt hLb_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b htend_b
          (Eventually.of_forall fun m ↦ ⟨(hinv m).1.trans (hinv m).2.1, (hinv m).2.2.1⟩))
    have hdb_ge : 0 ≤ deriv f Lb :=
      ge_of_tendsto htend_db (Eventually.of_forall fun m ↦ (hinv m).2.2.2.2.1)
    have hLa_lt_Lb : La < Lb := lt_of_le_of_ne
      (le_of_tendsto_of_tendsto htend_a htend_b (Eventually.of_forall fun m ↦ (hinv m).2.1))
      fun heq ↦ by rw [heq] at hda_neg; linarith
    set w : ℝ := Lb - La
    have hw : 0 < w := sub_pos.mpr hLa_lt_Lb
    have hcont2 : ContinuousOn (iteratedDeriv 2 f) (Set.Icc a₀ b₀) := fun x hx ↦
      (contDiffAt_iteratedDeriv_two_of_contDiffAt4 hC4 hx).continuousAt.continuousWithinAt
    obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2
    set M₂ : ℝ := max C2 0
    have hM2_nonneg : 0 ≤ M₂ := le_max_right C2 0
    have hM2 : ∀ x ∈ Set.Icc a₀ b₀, |iteratedDeriv 2 f x| ≤ M₂ := fun x hx ↦ by
      have h1 := hC2 x hx
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left C2 0)
    set Dmax : ℝ := M₂ ^ 2 + 2 * (-deriv f a₀) * ((2 * M₂) / w)
    have hDmax_nonneg : 0 ≤ Dmax := by
      have h1 : 0 ≤ -deriv f a₀ := neg_nonneg.mpr ha0.le
      have h2' : 0 ≤ w := hw.le
      positivity
    set Bden : ℝ := M₂ + √Dmax + 1
    have hBden : 0 < Bden := by positivity
    set δ : ℝ := (2 * η) / Bden
    have hδ : 0 < δ := div_pos (mul_pos (by norm_num) hη) hBden
    have hstep_lb : ∀ m : ℕ, δ ≤ a (m + 1) - a m := by
      intro m
      have ham_bm : a m < b m := (hle_La m).trans_lt (hLa_lt_Lb.trans_le (hLb_le m))
      have hdam_lt : deriv f (a m) < 0 := lt_of_le_of_lt (hdam_neg m) (neg_lt_zero.mpr hη)
      have ha_succ_eq : a (m + 1) = nestedNewtonLeft f (a m) (b m) := by
        dsimp only [a, b] at ham_bm hdam_lt ⊢
        simp only [nestedNewtonIter_succ, nestedNewtonStep_def, ham_bm, hdam_lt, ↓reduceIte]
      have ham_mem : a m ∈ Set.Icc a₀ b₀ := ⟨(hinv m).1, (hinv m).2.1.trans (hinv m).2.2.1⟩
      have hbm_mem : b m ∈ Set.Icc a₀ b₀ := ⟨(hinv m).1.trans (hinv m).2.1, (hinv m).2.2.1⟩
      have hsub : Set.Icc (a m) (b m) ⊆ Set.Icc a₀ b₀ :=
        Set.Icc_subset_Icc (hinv m).1 (hinv m).2.2.1
      have hden_pos : 0 < iteratedDeriv 2 f (a m) +
          √(iteratedDeriv 2 f (a m) ^ 2 -
            2 * deriv f (a m) * nestedNewtonSlope f (a m) (b m)) :=
        denom_left_pos ham_bm (fun x hx ↦ hC4 x (hsub hx))
          (IsOrderConvexOn.mono h2 hsub) (IsOrderConvexOn.mono h4 hsub)
          hdam_lt (hinv m).2.2.2.2.1
      have hslope_bd : |nestedNewtonSlope f (a m) (b m)| ≤ (2 * M₂) / w := by
        rw [nestedNewtonSlope_def, abs_div]
        have hnum : |iteratedDeriv 2 f (b m) - iteratedDeriv 2 f (a m)| ≤ 2 * M₂ :=
          (abs_sub _ _).trans (by linarith [hM2 _ hbm_mem, hM2 _ ham_mem])
        have hden_w : w ≤ |b m - a m| := by
          rw [abs_of_pos (sub_pos.mpr ham_bm)]; linarith [hle_La m, hLb_le m]
        exact div_le_div₀ (by positivity) hnum hw hden_w
      have hda_bd : |deriv f (a m)| ≤ -deriv f a₀ := by
        have hge : deriv f a₀ ≤ deriv f (a m) :=
          hmono_df (Set.left_mem_Icc.2 hab0.le) ham_mem (hinv m).1
        rw [abs_of_neg hdam_lt]
        linarith
      have hD_ub : iteratedDeriv 2 f (a m) ^ 2 -
          2 * deriv f (a m) * nestedNewtonSlope f (a m) (b m) ≤ Dmax := by
        have h1 : iteratedDeriv 2 f (a m) ^ 2 ≤ M₂ ^ 2 := by
          simpa [sq_abs] using sq_le_sq' (neg_le_of_abs_le (hM2 _ ham_mem))
            (le_of_abs_le (hM2 _ ham_mem))
        have h2' : -2 * deriv f (a m) * nestedNewtonSlope f (a m) (b m) ≤
            2 * (-deriv f a₀) * ((2 * M₂) / w) := by
          calc -2 * deriv f (a m) * nestedNewtonSlope f (a m) (b m)
              ≤ |-2 * deriv f (a m) * nestedNewtonSlope f (a m) (b m)| := le_abs_self _
            _ = 2 * |deriv f (a m)| * |nestedNewtonSlope f (a m) (b m)| := by
                rw [abs_mul, abs_mul]; norm_num
            _ ≤ 2 * (-deriv f a₀) * ((2 * M₂) / w) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hda_bd (by norm_num))
                  hslope_bd (abs_nonneg _) (mul_nonneg (by norm_num) (neg_nonneg.mpr ha0.le))
        linarith
      have hden_ub : iteratedDeriv 2 f (a m) +
          √(iteratedDeriv 2 f (a m) ^ 2 -
            2 * deriv f (a m) * nestedNewtonSlope f (a m) (b m)) ≤ Bden := by
        linarith [le_of_abs_le (hM2 _ ham_mem), Real.sqrt_le_sqrt hD_ub]
      rw [ha_succ_eq, nestedNewtonLeft_def]
      have hdiff_eq : a m - 2 * deriv f (a m) /
          (iteratedDeriv 2 f (a m) +
            √(iteratedDeriv 2 f (a m) ^ 2 -
              2 * deriv f (a m) * nestedNewtonSlope f (a m) (b m))) - a m =
          -(2 * deriv f (a m)) /
            (iteratedDeriv 2 f (a m) +
              √(iteratedDeriv 2 f (a m) ^ 2 -
                2 * deriv f (a m) * nestedNewtonSlope f (a m) (b m))) := by
        ring
      rw [hdiff_eq]
      exact div_le_div₀ (by linarith [hη]) (by linarith [hdam_neg m]) hden_pos hden_ub
    have ha_linear : ∀ m : ℕ, a₀ + (m : ℝ) * δ ≤ a m := by
      intro m
      induction m with
      | zero => simp [a]
      | succ m ihm => push_cast; linarith [hstep_lb m]
    obtain ⟨m, hm⟩ := exists_nat_gt ((b₀ - a₀) / δ)
    have hmul_gt : b₀ - a₀ < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
    linarith [ha_linear m, (hinv m).2.1, (hinv m).2.2.1]
  exact ⟨La, hLa_mem, htend_a, hda_eq, hle_La⟩

private lemma isMinOn_of_deriv_eq_zero {f : ℝ → ℝ} {a₀ b₀ c : ℝ}
    (hC4 : ∀ x ∈ Set.Icc a₀ b₀, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a₀ b₀))
    (hc_mem : c ∈ Set.Icc a₀ b₀) (hc_root : deriv f c = 0) :
    IsMinOn f (Set.Icc a₀ b₀) c := by
  have hmono : MonotoneOn (deriv f) (Set.Icc a₀ b₀) :=
    monotoneOn_deriv_of_isSecondOrderConvexOn (fun x hx ↦ (hC4 x hx).of_le (by norm_num)) h2
  have hcont : ContinuousOn f (Set.Icc a₀ b₀) :=
    fun x hx ↦ (hC4 x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Icc a₀ b₀) :=
    fun x hx ↦ ((hC4 x hx).differentiableAt (by norm_num)).differentiableWithinAt
  intro x hx
  rcases le_total x c with hxc | hcx
  · have hanti : AntitoneOn f (Set.Icc a₀ c) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a₀ c)
        (hcont.mono (Set.Icc_subset_Icc le_rfl hc_mem.2))
        (hdiff.mono (interior_subset.trans (Set.Icc_subset_Icc le_rfl hc_mem.2)))
        fun y hy ↦ ?_
      rw [← hc_root]
      exact hmono ((Set.Icc_subset_Icc le_rfl hc_mem.2) (interior_subset hy)) hc_mem
        (interior_subset hy).2
    exact hanti ⟨hx.1, hxc⟩ ⟨hc_mem.1, le_rfl⟩ hxc
  · have hmono_r : MonotoneOn f (Set.Icc c b₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc c b₀)
        (hcont.mono (Set.Icc_subset_Icc hc_mem.1 le_rfl))
        (hdiff.mono (interior_subset.trans (Set.Icc_subset_Icc hc_mem.1 le_rfl)))
        fun y hy ↦ ?_
      rw [← hc_root]
      exact hmono hc_mem ((Set.Icc_subset_Icc hc_mem.1 le_rfl) (interior_subset hy))
        (interior_subset hy).1
    exact hmono_r ⟨le_rfl, hc_mem.2⟩ ⟨hcx, hx.2⟩ hcx

/-- Convergence of both Nested Newton sequences `(am)` and `(bm)` to stationary global
minimizers `La ≤ Lb` in `[a₀, b₀]` enclosing all roots of `deriv f` in `[a₀, b₀]`. -/
theorem tendsto_nestedNewtonIter_left_and_right {f : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hab0 : a₀ < b₀) (ha0 : deriv f a₀ < 0) (hb0 : 0 < deriv f b₀)
    (hC4 : ∀ x ∈ Set.Icc a₀ b₀, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a₀ b₀))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a₀ b₀)) :
    ∃ La Lb : ℝ,
      La ≤ Lb ∧
      La ∈ Set.Icc a₀ b₀ ∧
      Lb ∈ Set.Icc a₀ b₀ ∧
      Tendsto (fun m ↦ (nestedNewtonIter f (a₀, b₀) m).1) atTop (𝓝 La) ∧
      Tendsto (fun m ↦ (nestedNewtonIter f (a₀, b₀) m).2) atTop (𝓝 Lb) ∧
      deriv f La = 0 ∧
      deriv f Lb = 0 ∧
      IsMinOn f (Set.Icc a₀ b₀) La ∧
      IsMinOn f (Set.Icc a₀ b₀) Lb ∧
      (∀ xstar ∈ Set.Icc a₀ b₀, deriv f xstar = 0 → La ≤ xstar ∧ xstar ≤ Lb) := by
  obtain ⟨La, hLa_mem, htend_a, hda_eq, _⟩ :=
    tendsto_left_limit_root hab0 ha0 hb0 hC4 h2 h4
  obtain ⟨Lg, hLg_mem, htend_g, hdg_eq, _⟩ :=
    tendsto_left_limit_root (neg_lt_neg hab0) (neg_deriv_neg_pos hb0)
      (by rw [deriv_comp_neg_eq, neg_neg]; exact neg_pos.mpr ha0)
      (contDiffAt4_comp_neg hC4) (isOrderConvexOn_comp_neg (by decide) h2)
      (isOrderConvexOn_comp_neg (by decide) h4)
  set Lb : ℝ := -Lg
  have hLb_mem : Lb ∈ Set.Icc a₀ b₀ := ⟨by linarith [hLg_mem.2], by linarith [hLg_mem.1]⟩
  have htend_b : Tendsto (fun m ↦ (nestedNewtonIter f (a₀, b₀) m).2) atTop (𝓝 Lb) := by
    have hrew : (fun m ↦ (nestedNewtonIter f (a₀, b₀) m).2) =
        fun m ↦ -(nestedNewtonIter (fun t ↦ f (-t)) (-b₀, -a₀) m).1 := by
      ext m
      have hsw := congrArg Prod.fst (nestedNewtonIter_swapNeg f (a₀, b₀) m)
      simp only [swapNeg] at hsw
      linarith
    rw [hrew]
    exact htend_g.neg
  have hdb_eq : deriv f Lb = 0 := by
    have h1 := deriv_comp_neg_eq f Lg
    rw [hdg_eq] at h1
    linarith
  have hinv := fun m ↦ nestedNewtonIter_invariant hab0 ha0 hb0 hC4 h2 h4 m
  have hLa_le_Lb : La ≤ Lb :=
    le_of_tendsto_of_tendsto htend_a htend_b (Eventually.of_forall fun m ↦ (hinv m).2.1)
  have hroots : ∀ xstar ∈ Set.Icc a₀ b₀, deriv f xstar = 0 → La ≤ xstar ∧ xstar ≤ Lb := by
    intro xstar hxstar hroot
    refine ⟨le_of_tendsto htend_a (Eventually.of_forall fun m ↦
      (hinv m).2.2.2.2.2 xstar hxstar hroot |>.1),
      ge_of_tendsto htend_b (Eventually.of_forall fun m ↦
      (hinv m).2.2.2.2.2 xstar hxstar hroot |>.2)⟩
  exact ⟨La, Lb, hLa_le_Lb, hLa_mem, hLb_mem, htend_a, htend_b, hda_eq, hdb_eq,
    isMinOn_of_deriv_eq_zero hC4 h2 hLa_mem hda_eq,
    isMinOn_of_deriv_eq_zero hC4 h2 hLb_mem hdb_eq, hroots⟩

/-- When `0 < iteratedDeriv 2 f x` on `(a₀, b₀)`, both Nested Newton endpoint sequences converge
to the unique minimizer `xstar ∈ (a₀, b₀)` of `f` on `[a₀, b₀]`. -/
theorem tendsto_nestedNewtonIter_eq_of_pos_second_deriv {f : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hab0 : a₀ < b₀) (ha0 : deriv f a₀ < 0) (hb0 : 0 < deriv f b₀)
    (hC4 : ∀ x ∈ Set.Icc a₀ b₀, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a₀ b₀))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a₀ b₀))
    (hpos2 : ∀ x ∈ Set.Ioo a₀ b₀, 0 < iteratedDeriv 2 f x) :
    ∃ xstar ∈ Set.Ioo a₀ b₀,
      IsMinOn f (Set.Icc a₀ b₀) xstar ∧
      (∀ y ∈ Set.Icc a₀ b₀, IsMinOn f (Set.Icc a₀ b₀) y → y = xstar) ∧
      Tendsto (fun m ↦ (nestedNewtonIter f (a₀, b₀) m).1) atTop (𝓝 xstar) ∧
      Tendsto (fun m ↦ (nestedNewtonIter f (a₀, b₀) m).2) atTop (𝓝 xstar) := by
  obtain ⟨La, Lb, hLa_Lb, hLa_mem, hLb_mem, htend_a, htend_b, hda_eq, hdb_eq,
    hmin_a, _, _⟩ := tendsto_nestedNewtonIter_left_and_right hab0 ha0 hb0 hC4 h2 h4
  have hcont1 : ContinuousOn (deriv f) (Set.Icc a₀ b₀) :=
    fun x hx ↦ (contDiffAt_deriv_of_contDiffAt 3 hC4 hx).continuousAt.continuousWithinAt
  have hsmono : StrictMonoOn (deriv f) (Set.Icc a₀ b₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a₀ b₀) hcont1 fun x hx ↦ ?_
    rw [show deriv (deriv f) x = iteratedDeriv 2 f x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    rw [interior_Icc] at hx
    exact hpos2 x hx
  have hLa_eq_Lb : La = Lb := by
    by_contra hne
    have hlt_d := hsmono hLa_mem hLb_mem (lt_of_le_of_ne hLa_Lb hne)
    linarith
  rw [← hLa_eq_Lb] at htend_b
  have hLa_Ioo : La ∈ Set.Ioo a₀ b₀ :=
    ⟨lt_of_le_of_ne hLa_mem.1 (fun heq ↦ by rw [heq] at ha0; linarith),
      lt_of_le_of_ne hLa_mem.2 (fun heq ↦ by rw [← heq] at hb0; linarith)⟩
  have hsconv : StrictConvexOn ℝ (Set.Icc a₀ b₀) f :=
    (hsmono.mono interior_subset).strictConvexOn_of_deriv (convex_Icc a₀ b₀)
      (fun x hx ↦ (hC4 x hx).continuousAt.continuousWithinAt)
  have huniq : ∀ y ∈ Set.Icc a₀ b₀, IsMinOn f (Set.Icc a₀ b₀) y → y = La := by
    intro y hy hminy
    by_contra hne
    have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • La ∈ Set.Icc a₀ b₀ :=
      hsconv.1 hy hLa_mem (by norm_num) (by norm_num) (by norm_num)
    have hlt := hsconv.2 hy hLa_mem hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    have h1 := hmin_a hmid
    have h2' := hminy hmid
    simp only [smul_eq_mul] at h1 h2'
    change f La ≤ f (1 / 2 * y + 1 / 2 * La) at h1
    change f y ≤ f (1 / 2 * y + 1 / 2 * La) at h2'
    linarith
  exact ⟨La, hLa_Ioo, hmin_a, huniq, htend_a, htend_b⟩

/-- A posteriori error bound: at every iteration `m`, the distance from either bracket endpoint to
any stationary point `xstar ∈ [a₀, b₀]` is bounded by the bracket width `bm - am`. -/
theorem abs_sub_root_le_width {f : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hab0 : a₀ < b₀) (ha0 : deriv f a₀ < 0) (hb0 : 0 < deriv f b₀)
    (hC4 : ∀ x ∈ Set.Icc a₀ b₀, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a₀ b₀))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a₀ b₀)) (m : ℕ) :
    ∀ xstar ∈ Set.Icc a₀ b₀, deriv f xstar = 0 →
      |(nestedNewtonIter f (a₀, b₀) m).1 - xstar| ≤
        (nestedNewtonIter f (a₀, b₀) m).2 - (nestedNewtonIter f (a₀, b₀) m).1 ∧
      |(nestedNewtonIter f (a₀, b₀) m).2 - xstar| ≤
        (nestedNewtonIter f (a₀, b₀) m).2 - (nestedNewtonIter f (a₀, b₀) m).1 := by
  intro xstar hxstar hroot
  obtain ⟨hax, hxb⟩ :=
    (nestedNewtonIter_invariant hab0 ha0 hb0 hC4 h2 h4 m).2.2.2.2.2 xstar hxstar hroot
  constructor <;> rw [abs_le] <;> constructor <;> linarith

end Convergence

/-! ### Non-Trivial Intended-Domain and Sharpness Witnesses -/

section Witnesses

private lemma quartic_iteratedDeriv (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ 4 + t ^ 2 - 2 * t) x =
      (4 : ℕ).descFactorial k * x ^ (4 - k) + (2 : ℕ).descFactorial k * x ^ (2 - k) -
        2 * ((1 : ℕ).descFactorial k * x ^ (1 - k)) := by
  rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  have h1 : iteratedDeriv k (fun t : ℝ ↦ 2 * t) x =
      2 * ((1 : ℕ).descFactorial k * x ^ (1 - k)) := by
    have hmul : (fun t : ℝ ↦ 2 * t) = (fun t : ℝ ↦ 2 * t ^ 1) := by ext t; ring
    rw [hmul, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  rw [h1, iteratedDeriv_pow, iteratedDeriv_pow]

private lemma quartic_deriv (x : ℝ) :
    deriv (fun t : ℝ ↦ t ^ 4 + t ^ 2 - 2 * t) x = 4 * x ^ 3 + 2 * x - 2 := by
  rw [← iteratedDeriv_one, quartic_iteratedDeriv]; norm_num

private lemma quartic_iteratedDeriv_two (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4 + t ^ 2 - 2 * t) x = 12 * x ^ 2 + 2 := by
  rw [quartic_iteratedDeriv]; norm_num

private lemma quartic_iteratedDeriv_four (x : ℝ) :
    iteratedDeriv 4 (fun t : ℝ ↦ t ^ 4 + t ^ 2 - 2 * t) x = 24 := by
  rw [quartic_iteratedDeriv]; norm_num

/-- Non-trivial intended-domain witness: `f(x) = x ^ 4 + x ^ 2 - 2 * x` on `[0, 1]` satisfies
both second- and fourth-order convexity with non-zero second-derivative secant slope
`nestedNewtonSlope f 0 1 = 12`, strict bracket nesting, and convergence of both Nested Newton
endpoint sequences to the unique minimizer on `[0, 1]`. -/
theorem quarticWitness :
    let f : ℝ → ℝ := fun x ↦ x ^ 4 + x ^ 2 - 2 * x
    IsSecondOrderConvexOn f (Set.Icc 0 1) ∧
    IsFourthOrderConvexOn f (Set.Icc 0 1) ∧
    nestedNewtonSlope f 0 1 = 12 ∧
    (∃ xstar ∈ Set.Ioo (0 : ℝ) 1,
      IsMinOn f (Set.Icc 0 1) xstar ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, IsMinOn f (Set.Icc 0 1) y → y = xstar) ∧
      0 < nestedNewtonLeft f 0 1 ∧
      nestedNewtonLeft f 0 1 ≤ xstar ∧
      xstar ≤ nestedNewtonRight f 0 1 ∧
      nestedNewtonRight f 0 1 < 1 ∧
      Tendsto (fun m ↦ (nestedNewtonIter f (0, 1) m).1) atTop (𝓝 xstar) ∧
      Tendsto (fun m ↦ (nestedNewtonIter f (0, 1) m).2) atTop (𝓝 xstar)) := by
  intro f
  have hC4 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 4 f x := fun _ _ ↦ by fun_prop
  have h2 : IsSecondOrderConvexOn f (Set.Icc 0 1) := fun x _ ↦ by
    rw [quartic_iteratedDeriv_two]; positivity
  have h4 : IsFourthOrderConvexOn f (Set.Icc 0 1) := fun x _ ↦ by
    rw [quartic_iteratedDeriv_four]; norm_num
  have hslope : nestedNewtonSlope f 0 1 = 12 := by
    rw [nestedNewtonSlope_def, quartic_iteratedDeriv_two, quartic_iteratedDeriv_two]; norm_num
  have ha0 : deriv f 0 < 0 := by rw [quartic_deriv]; norm_num
  have hb0 : 0 < deriv f 1 := by rw [quartic_deriv]; norm_num
  have hpos2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < iteratedDeriv 2 f x := fun x _ ↦ by
    rw [quartic_iteratedDeriv_two]; positivity
  obtain ⟨xstar, hxstar, hmin, huniq, htend1, htend2⟩ :=
    tendsto_nestedNewtonIter_eq_of_pos_second_deriv zero_lt_one ha0 hb0 hC4 h2 h4 hpos2
  have hroot : deriv f xstar = 0 :=
    hmin.isLocalMin (Icc_mem_nhds hxstar.1 hxstar.2) |>.deriv_eq_zero
  obtain ⟨h1, h2', h3, h4'⟩ :=
    nestedNewton_mem_Icc zero_lt_one hC4 h2 h4 ha0 hb0 xstar (Set.Ioo_subset_Icc_self hxstar) hroot
  exact ⟨h2, h4, hslope, xstar, hxstar, hmin, huniq, h1, h2', h3, h4', htend1, htend2⟩

/-- Sharpness counterexample: `f(x) = -x ^ 4` on `[0, 1]` fails fourth-order convexity and
violates the quadratic majorant inequality at `x = 1 / 2`. -/
theorem negQuarticCounterexample :
    let f : ℝ → ℝ := fun x ↦ -x ^ 4
    ¬ IsFourthOrderConvexOn f (Set.Icc 0 1) ∧
    ¬ (deriv f (1 / 2) ≤ nestedNewtonMajorant f 0 1 (1 / 2)) := by
  intro f
  have hd : ∀ x : ℝ, deriv f x = -4 * x ^ 3 := fun x ↦ by
    rw [← iteratedDeriv_one]
    simp only [f, iteratedDeriv_fun_neg, iteratedDeriv_pow]
    norm_num
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 f x = -12 * x ^ 2 := fun x ↦ by
    simp only [f, iteratedDeriv_fun_neg, iteratedDeriv_pow]
    norm_num
  have hd4 : iteratedDeriv 4 f 0 = -24 := by
    simp only [f, iteratedDeriv_fun_neg, iteratedDeriv_pow]
    norm_num
  constructor
  · intro h4
    have h0 := h4 0 ⟨le_rfl, zero_le_one⟩
    linarith
  · have hmaj : nestedNewtonMajorant f 0 1 (1 / 2) = -3 / 2 := by
      rw [nestedNewtonMajorant_def, nestedNewtonSlope_def, hd, hd2, hd2]
      norm_num
    have hd_half : deriv f (1 / 2) = -1 / 2 := by rw [hd]; norm_num
    linarith

end Witnesses

end Papers.arxiv_2606_09505
