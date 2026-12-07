module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gorski, Xin Liang, Hanqi Guo, Bei
   Wang, "FeatureZ: A General Framework for Feature-Preserving Compression via Pointwise Bounds
   and Star Classification", arXiv:2610.12371 (v1), https://arxiv.org/abs/2610.12371. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Papers.arxiv_2610_12371.DomainConnectivity
public import Papers.arxiv_2610_12371.Features
public import Papers.arxiv_2610_12371.MergeTree
public import Papers.arxiv_2610_12371.Quantization
public import Papers.arxiv_2610_12371.SimplicialField
public import Papers.arxiv_2610_12371.SimulationOfSimplicity
public import Papers.arxiv_2610_12371.StarCorrection
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Intended-Domain Non-Vacuity Witness for 3D Feature Preservation

Constructs a non-degenerate intended-domain joint non-vacuity witness on the unit 3D
Freudenthal–Kuhn tetrahedral complex (`structuredGrid3D 1 1 1`) with non-grid-aligned injective
scalar field `f3Fn`, nonzero predictor `g`, nontrivial star-correction passes and precision
increments, all 5 criticality/Morse types, 3 distinct Morse–Smale cells, isocontours, empirical
quantiles, and simultaneous multi-feature preservation (`witness_3d_kuhn_features_nonvacuous`).

## Main declarations

- `Papers.arxiv_2610_12371.witness_3d_kuhn_features_nonvacuous`: joint non-vacuity witness on
  `structuredGrid3D 1 1 1` instantiating all feature-preservation pipeline theorems simultaneously.
-/

@[expose] public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section IntendedFeatureWitness

private lemma initQuant_eq_of_half_window {V : Type*} (L U f g : V → ℝ) (P : ℕ) {x : V} {n : ℤ}
    (hL : L x < g x + (n : ℝ)) (hU : g x + (n : ℝ) < U x)
    (herr : |g x + (n : ℝ) - f x| < (1 / 2 : ℝ)) :
    (initQuantState L U f g (1 / 2) P).val x = g x + (n : ℝ) ∧
      (initQuantState L U f g (1 / 2) P).prec x = 0 := by
  refine initQuant_eq_of_unique_int L U f g P hL hU herr.le fun m _ _ hm ↦ ?_
  have hdiff : |(m : ℝ) - n| < 1 := by
    rw [show (m : ℝ) - n = (g x + m - f x) - (g x + n - f x) by ring]
    exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
  have hzi : |m - n| < 1 := by exact_mod_cast hdiff
  rcases abs_lt.mp hzi with ⟨_, _⟩
  omega

private lemma forwardStep_eq_of_unique_max {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ} {x y : V}
    (hy : y ∈ aboveLinkVertices K f x) (hmax : ∀ w ∈ aboveLinkVertices K f x, w ≠ y → f w < f y) :
    forwardStep K e f x = y := by
  have hne : (aboveLinkVertices K f x).Nonempty := ⟨y, hy⟩
  rw [forwardStep_of_nonempty K e hne]
  by_contra hnot
  have hmem := @Finset.max'_mem V (ascentLinearOrder e f) (aboveLinkVertices K f x) hne
  have hle : (ascentLinearOrder e f).le y
      (@Finset.max' V (ascentLinearOrder e f) (aboveLinkVertices K f x) hne) :=
    @Finset.le_max' V (ascentLinearOrder e f) (aboveLinkVertices K f x) y hy
  have hlt := hmax _ hmem hnot
  rcases hle with h1 | ⟨h1, _⟩
  · exact lt_asymm h1 hlt
  · exact lt_irrefl _ (h1 ▸ hlt)

private lemma backwardStep_eq_of_unique_min {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ} {x y : V}
    (hy : y ∈ belowLinkVertices K f x) (hmin : ∀ w ∈ belowLinkVertices K f x, w ≠ y → f y < f w) :
    backwardStep K e f x = y := by
  refine forwardStep_eq_of_unique_max K (e.trans Fin.revPerm) (f := fun z ↦ -f z) ?_ ?_
  · rw [mem_aboveLinkVertices_iff]; exact ⟨((mem_belowLinkVertices_iff K).mp hy).1,
      neg_lt_neg_iff.mpr ((mem_belowLinkVertices_iff K).mp hy).2⟩
  · intro w hw hne
    rw [mem_aboveLinkVertices_iff] at hw
    exact neg_lt_neg_iff.mpr (hmin w ((mem_belowLinkVertices_iff K).mpr
      ⟨hw.1, neg_lt_neg_iff.mp hw.2⟩) hne)

private lemma forwardTerminal_eq_of_step_localMax {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ} {x y : V}
    (hstep : forwardStep K e f x = y) (hmax : IsLocalMax K f y) :
    forwardTerminal K e f x = y := by
  have hfix : forwardStep K e f y = y := by
    rw [forwardStep_eq_self_iff]
    ext w
    simp only [mem_aboveLinkVertices_iff, Finset.notMem_empty, iff_false, not_and]
    intro hw
    exact not_lt_of_gt (hmax w hw)
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [forwardTerminal_def, forwardIntegralLine_def, hk, Function.iterate_succ_apply, hstep]
  exact Function.iterate_fixed hfix k

private lemma backwardTerminal_eq_of_localMin {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ} {y : V}
    (hmin : IsLocalMin K f y) : backwardTerminal K e f y = y := by
  have hfix : backwardStep K e f y = y := by
    rw [backwardStep_eq_self_iff]
    ext w
    simp only [mem_belowLinkVertices_iff, Finset.notMem_empty, iff_false, not_and]
    intro hw
    exact not_lt_of_gt (hmin w hw)
  exact Function.iterate_fixed hfix (Fintype.card V)

private lemma backwardTerminal_eq_of_step_localMin {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ} {x y : V}
    (hstep : backwardStep K e f x = y) (hmin : IsLocalMin K f y) :
    backwardTerminal K e f x = y :=
  forwardTerminal_eq_of_step_localMax K (e.trans Fin.revPerm) (f := fun z ↦ -f z) hstep
    fun w hw ↦ neg_lt_neg_iff.mpr (hmin w hw)

private lemma grid111_not_bad_010 {L U : GridPoint3D 1 1 1 → ℝ}
    (hL : ∀ z, f3Fn z - 1 / 2 ≤ L z) (hU : ∀ z, U z ≤ f3Fn z + 1 / 2) :
    (∀ f' : GridPoint3D 1 1 1 → ℝ, (∀ z, IsInBounds L U f3Fn f' z) →
      ∀ x ∈ closedStarVertices (structuredGrid3D 1 1 1) (0, 1, 0),
        ¬ (criticalPointClassifier (structuredGrid3D 1 1 1)).isBad f3Fn f' x (0, 1, 0)) ∧
    (∀ f' : GridPoint3D 1 1 1 → ℝ, (∀ z, IsInBounds L U f3Fn f' z) →
      ∀ x ∈ closedStarVertices (structuredGrid3D 1 1 1) (0, 1, 0),
        ¬ (localOrderClassifier (structuredGrid3D 1 1 1)).isBad f3Fn f' x (0, 1, 0)) ∧
    (∀ f' : GridPoint3D 1 1 1 → ℝ, (∀ z, IsInBounds L U f3Fn f' z) →
      ∀ x ∈ closedStarVertices (structuredGrid3D 1 1 1) (0, 1, 0),
        ¬ (morseSmaleClassifier (structuredGrid3D 1 1 1) (columnMajorEquiv3D 1 1 1)).isBad
          f3Fn f' x (0, 1, 0)) := by
  let K := structuredGrid3D 1 1 1
  let e := columnMajorEquiv3D 1 1 1
  have herr_all : ∀ f' : GridPoint3D 1 1 1 → ℝ, (∀ z, IsInBounds L U f3Fn f' z) →
      ∀ z, |f' z - f3Fn z| ≤ (1 / 2 : ℝ) := fun f' hin z ↦
    abs_sub_le_of_isInBounds (by norm_num) (hL z) (hU z) (hin z)
  have hlt_010 : ∀ f' : GridPoint3D 1 1 1 → ℝ, (∀ z, IsInBounds L U f3Fn f' z) →
      ∀ z : GridPoint3D 1 1 1, z ≠ (0, 1, 0) → f' z < f' (0, 1, 0) := by
    intro f' hin z hne
    have hgap : f3Val z ≤ 102 := (by decide : ∀ w : GridPoint3D 1 1 1, w ≠ (0, 1, 0) →
      f3Val w ≤ 102) z hne
    have hfz : f3Fn z ≤ 102 / 10 := by
      have : (f3Val z : ℝ) ≤ 102 := Int.cast_le.mpr hgap
      rw [f3Fn_def]; linarith
    have hf0 : f3Fn (0, 1, 0) = 122 / 10 := grid111_f3Fn_val_eq.2.2.2.2.2.2.2
    have h1 := (abs_sub_le_iff.mp (herr_all f' hin z)).1
    have h2 := (abs_sub_le_iff.mp (herr_all f' hin (0, 1, 0))).2
    linarith
  have hcmp_010 : ∀ f' : GridPoint3D 1 1 1 → ℝ, (∀ z, IsInBounds L U f3Fn f' z) →
      ∀ z ∈ linkVertices K (0, 1, 0),
        (f3Fn (0, 1, 0) < f3Fn z ↔ f' (0, 1, 0) < f' z) ∧
        (f3Fn z < f3Fn (0, 1, 0) ↔ f' z < f' (0, 1, 0)) := by
    intro f' hin z hz
    have hne : z ≠ (0, 1, 0) := ((mem_linkVertices_iff K).mp hz).1
    have h1 : f3Fn z < f3Fn (0, 1, 0) := (f3Fn_lt_iff z (0, 1, 0)).mpr
      ((by decide : ∀ w : GridPoint3D 1 1 1, w ≠ (0, 1, 0) → f3Val w < f3Val (0, 1, 0)) z hne)
    have h2 : f' z < f' (0, 1, 0) := hlt_010 f' hin z hne
    exact ⟨⟨fun h ↦ absurd h (lt_asymm h1), fun h ↦ absurd h (lt_asymm h2)⟩,
      ⟨fun _ ↦ h2, fun _ ↦ h1⟩⟩
  have hcrit010 : ∀ f' : GridPoint3D 1 1 1 → ℝ, (∀ z, IsInBounds L U f3Fn f' z) →
      criticalitySignature K f3Fn (0, 1, 0) = criticalitySignature K f' (0, 1, 0) := by
    intro f' hin
    have hup : upperLink K f3Fn (0, 1, 0) = upperLink K f' (0, 1, 0) :=
      upperLink_eq_of_lt_iff K fun w hw ↦ (hcmp_010 f' hin w hw).1
    have hlo : lowerLink K f3Fn (0, 1, 0) = lowerLink K f' (0, 1, 0) := by
      refine SetLike.ext fun σ ↦ ?_
      simp only [mem_lowerLink_iff, PreAbstractSimplicialComplex.mem_link,
        mem_toPreAbstractSimplicialComplex, Finset.disjoint_singleton_right]
      refine and_congr_right fun ⟨_, h0σ, hσ0K⟩ ↦ forall₂_congr fun w hw ↦ ?_
      have hw_lk : w ∈ linkVertices K (0, 1, 0) :=
        (mem_linkVertices_iff K).mpr ⟨fun h ↦ h0σ (h ▸ hw),
          (K.isRelLowerSet_faces hσ0K).2 (Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_right σ (Finset.mem_singleton_self (0, 1, 0)),
             Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hw)⟩)
            (Finset.insert_nonempty _ _)⟩
      exact (hcmp_010 f' hin w hw_lk).2
    exact criticalitySignature_eq_of_links_eq K hup hlo
  refine ⟨?_, ?_, ?_⟩
  · intro f' hin x _ ⟨hsig, hord⟩
    rcases hord with rfl | ⟨hx_lk, hneg⟩
    · exact hsig (hcrit010 f' hin)
    · have h0_lk : x ∈ linkVertices K (0, 1, 0) := (linkVertices_symm K).mpr hx_lk
      rcases hneg with h1 | h2
      · exact h1 (hcmp_010 f' hin x h0_lk).2
      · exact h2 (hcmp_010 f' hin x h0_lk).1
  · intro f' hin x _ hbad
    rcases hbad with ⟨hx_lk, hneg⟩ | ⟨rfl, z, hz_lk, hneg⟩
    · have h0_lk : x ∈ linkVertices K (0, 1, 0) := (linkVertices_symm K).mpr hx_lk
      rcases hneg with h1 | h2
      · exact h1 (hcmp_010 f' hin x h0_lk).2
      · exact h2 (hcmp_010 f' hin x h0_lk).1
    · rcases hneg with h1 | h2
      · exact h1 (hcmp_010 f' hin z hz_lk).1
      · exact h2 (hcmp_010 f' hin z hz_lk).2
  · intro f' hin x hx hbad
    have hmin_lk : (1, 1, 0) ∈ belowLinkVertices K f3Fn (0, 1, 0) :=
      (mem_belowLinkVertices_iff K).mpr ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩,
        (f3Fn_lt_iff _ _).mpr (by decide)⟩
    have hmin_lk' : (1, 1, 0) ∈ belowLinkVertices K f' (0, 1, 0) :=
      (mem_belowLinkVertices_iff K).mpr ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩,
        hlt_010 f' hin (1, 1, 0) (by decide)⟩
    rcases hbad with ⟨hfwd, hx0 | hfx | hfx'⟩ | ⟨hbwd, hx0 | hbx | hbx'⟩
    · subst hx0
      have h0max : IsLocalMax K f3Fn (0, 1, 0) := isLocalMax_f3Fn_iff.mpr (Or.inr rfl)
      have h0max' : IsLocalMax K f' (0, 1, 0) := fun w hw ↦
        hlt_010 f' hin w ((mem_linkVertices_iff K).mp hw).1
      have hf1 : forwardStep K e f3Fn (0, 1, 0) = (0, 1, 0) := (forwardStep_eq_self_iff K e _ _).mpr
        (by ext w; simp only [mem_aboveLinkVertices_iff, Finset.notMem_empty, iff_false, not_and]
            intro hw; exact not_lt_of_gt (h0max w hw))
      have hf2 : forwardStep K e f' (0, 1, 0) = (0, 1, 0) := (forwardStep_eq_self_iff K e _ _).mpr
        (by ext w; simp only [mem_aboveLinkVertices_iff, Finset.notMem_empty, iff_false, not_and]
            intro hw; exact not_lt_of_gt (h0max' w hw))
      exact hfwd (hf1.trans hf2.symm)
    · by_cases hx0 : x = (0, 1, 0)
      · subst hx0
        have h1 : forwardStep K e f3Fn (0, 1, 0) = (0, 1, 0) :=
          (forwardStep_eq_self_iff K e _ _).mpr (by
            ext w; simp only [mem_aboveLinkVertices_iff, Finset.notMem_empty, iff_false, not_and]
            intro hw; exact not_lt_of_gt (isLocalMax_f3Fn_iff.mpr (Or.inr rfl) w hw))
        have h2 : forwardStep K e f' (0, 1, 0) = (0, 1, 0) :=
          (forwardStep_eq_self_iff K e _ _).mpr (by
            ext w; simp only [mem_aboveLinkVertices_iff, Finset.notMem_empty, iff_false, not_and]
            intro hw; exact not_lt_of_gt (hlt_010 f' hin w ((mem_linkVertices_iff K).mp hw).1))
        exact hfwd (h1.trans h2.symm)
      · have h0_lk : (0, 1, 0) ∈ linkVertices K x :=
          (mem_linkVertices_iff K).mpr ⟨fun h ↦ hx0 h.symm,
            Finset.pair_comm (0, 1, 0) x ▸ (mem_closedStarVertices_iff K).mp hx⟩
        have h1 : forwardStep K e f3Fn x = (0, 1, 0) :=
          forwardStep_eq_of_unique_max K e ((mem_aboveLinkVertices_iff K).mpr ⟨h0_lk,
            (f3Fn_lt_iff x (0, 1, 0)).mpr ((by decide : ∀ w : GridPoint3D 1 1 1,
              w ≠ (0, 1, 0) → f3Val w < f3Val (0, 1, 0)) x hx0)⟩)
            fun w _ hne ↦ (f3Fn_lt_iff w (0, 1, 0)).mpr
              ((by decide : ∀ a : GridPoint3D 1 1 1, a ≠ (0, 1, 0) →
                f3Val a < f3Val (0, 1, 0)) w hne)
        have h2 : forwardStep K e f' x = (0, 1, 0) :=
          forwardStep_eq_of_unique_max K e
            ((mem_aboveLinkVertices_iff K).mpr ⟨h0_lk, hlt_010 f' hin x hx0⟩)
            fun w _ hne ↦ hlt_010 f' hin w hne
        exact hfwd (h1.trans h2.symm)
    · by_cases hx0 : x = (0, 1, 0)
      · subst hx0
        have h1 : forwardStep K e f3Fn (0, 1, 0) = (0, 1, 0) :=
          (forwardStep_eq_self_iff K e _ _).mpr (by
            ext w; simp only [mem_aboveLinkVertices_iff, Finset.notMem_empty, iff_false, not_and]
            intro hw; exact not_lt_of_gt (isLocalMax_f3Fn_iff.mpr (Or.inr rfl) w hw))
        have h2 : forwardStep K e f' (0, 1, 0) = (0, 1, 0) :=
          (forwardStep_eq_self_iff K e _ _).mpr (by
            ext w; simp only [mem_aboveLinkVertices_iff, Finset.notMem_empty, iff_false, not_and]
            intro hw; exact not_lt_of_gt (hlt_010 f' hin w ((mem_linkVertices_iff K).mp hw).1))
        exact hfwd (h1.trans h2.symm)
      · have h0_lk : (0, 1, 0) ∈ linkVertices K x :=
          (mem_linkVertices_iff K).mpr ⟨fun h ↦ hx0 h.symm,
            Finset.pair_comm (0, 1, 0) x ▸ (mem_closedStarVertices_iff K).mp hx⟩
        have h1 : forwardStep K e f3Fn x = (0, 1, 0) :=
          forwardStep_eq_of_unique_max K e ((mem_aboveLinkVertices_iff K).mpr ⟨h0_lk,
            (f3Fn_lt_iff x (0, 1, 0)).mpr ((by decide : ∀ w : GridPoint3D 1 1 1,
              w ≠ (0, 1, 0) → f3Val w < f3Val (0, 1, 0)) x hx0)⟩)
            fun w _ hne ↦ (f3Fn_lt_iff w (0, 1, 0)).mpr
              ((by decide : ∀ a : GridPoint3D 1 1 1, a ≠ (0, 1, 0) →
                f3Val a < f3Val (0, 1, 0)) w hne)
        have h2 : forwardStep K e f' x = (0, 1, 0) :=
          forwardStep_eq_of_unique_max K e
            ((mem_aboveLinkVertices_iff K).mpr ⟨h0_lk, hlt_010 f' hin x hx0⟩)
            fun w _ hne ↦ hlt_010 f' hin w hne
        exact hfwd (h1.trans h2.symm)
    · subst hx0
      have hsep_nbr : ∀ w ∈ linkVertices K (0, 1, 0), w ≠ (1, 1, 0) →
          f3Val (1, 1, 0) + 10 < f3Val w := by
        intro w hw hne
        rw [mem_linkVertices_grid111_iff] at hw
        exact (by decide : ∀ a : GridPoint3D 1 1 1,
          (a ≠ (0, 1, 0) ∧ grid111Adj (0, 1, 0) a = true) → a ≠ (1, 1, 0) →
          f3Val (1, 1, 0) + 10 < f3Val a) w hw hne
      have hb1 : backwardStep K e f3Fn (0, 1, 0) = (1, 1, 0) :=
        backwardStep_eq_of_unique_min K e hmin_lk fun w hw hne ↦ by
          have := hsep_nbr w ((mem_belowLinkVertices_iff K).mp hw).1 hne
          exact (f3Fn_lt_iff _ _).mpr (by omega)
      have hb2 : backwardStep K e f' (0, 1, 0) = (1, 1, 0) :=
        backwardStep_eq_of_unique_min K e hmin_lk' fun w hw hne ↦ by
          have hgap := hsep_nbr w ((mem_belowLinkVertices_iff K).mp hw).1 hne
          have hf110 : (f3Val (1, 1, 0) : ℝ) + 10 < (f3Val w : ℝ) := by exact_mod_cast hgap
          have h1 := (abs_sub_le_iff.mp (herr_all f' hin (1, 1, 0))).1
          have h2 := (abs_sub_le_iff.mp (herr_all f' hin w)).2
          rw [f3Fn_def] at h1 h2; linarith
      exact hbwd (hb1.trans hb2.symm)
    · have hne : x ≠ (0, 1, 0) := by
        rintro rfl
        have hempty := (backwardStep_eq_self_iff K e f3Fn (0, 1, 0)).mp hbx.symm
        rw [hempty] at hmin_lk
        exact Finset.notMem_empty _ hmin_lk
      have hlt := backwardStep_lt_of_ne K e (f := f3Fn) (by rw [← hbx]; exact hne.symm)
      rw [← hbx] at hlt
      exact absurd hlt (not_lt_of_gt ((f3Fn_lt_iff x (0, 1, 0)).mpr
        ((by decide : ∀ w : GridPoint3D 1 1 1, w ≠ (0, 1, 0) →
          f3Val w < f3Val (0, 1, 0)) x hne)))
    · have hne : x ≠ (0, 1, 0) := by
        rintro rfl
        have hempty := (backwardStep_eq_self_iff K e f' (0, 1, 0)).mp hbx'.symm
        rw [hempty] at hmin_lk'
        exact Finset.notMem_empty _ hmin_lk'
      have hlt := backwardStep_lt_of_ne K e (f := f') (by rw [← hbx']; exact hne.symm)
      rw [← hbx'] at hlt
      exact absurd hlt (not_lt_of_gt (hlt_010 f' hin x hne))

/-- **Joint Non-Vacuity Witness (3D Kuhn Grid Features)**: on `K = structuredGrid3D 1 1 1`
(which has contractible, simply connected realization) with non-grid-aligned injective scalar field
`f3Fn`, nonzero predictor `g p = (p.1 : ℝ) / 8 + 1 / 4`, `ξ = 1 / 2`, `P = 4`, column-major
SOS order `e = columnMajorEquiv3D 1 1 1`, isovalues `iso = ![3 / 2, 17 / 2]`, and quantile
`quant = ![7 / 2]`, all feature preservation theorems (`criticalPoints_preserved_featureZ`,
`morseSmaleSegmentation_preserved_featureZ`, `localOrder_preserved_featureZ`,
`isocontours_sublevel_superlevel_preserved_featureZ`, `quantiles_preserved_featureZ`, and
`combinedFeatures_preserved_featureZ`) apply jointly; all 5 criticality/Morse types (local min,
local max, ordinary, 1-saddle, 2-saddle) and 3 distinct Morse–Smale cells are realized; initial
misclassification at `(1, 0, 1)` triggers nontrivial star-correction passes and precision
increments across all three classifiers; and the pipeline produces lossy non-trivial values
`49 / 4 ≠ 122 / 10` at `(0, 1, 0)`. -/
theorem witness_3d_kuhn_features_nonvacuous :
    let K := structuredGrid3D 1 1 1
    let f := f3Fn
    let g : GridPoint3D 1 1 1 → ℝ := fun p ↦ (p.1 : ℝ) / 8 + 1 / 4
    let ξ : ℝ := 1 / 2
    let P : ℕ := 4
    let e := columnMajorEquiv3D 1 1 1
    let iso : Fin 2 → ℝ := ![3 / 2, 17 / 2]
    let quant : Fin 1 → ℝ := ![7 / 2]
    let L₀ : GridPoint3D 1 1 1 → ℝ := fun x ↦ f x - ξ
    let U₀ : GridPoint3D 1 1 1 → ℝ := fun x ↦ f x + ξ
    let st_cp := featureZPipeline K (criticalPointClassifier K) L₀ U₀ f g ξ P
    let st_ms := featureZPipeline K (morseSmaleClassifier K e) L₀ U₀ f g ξ P
    let st_lo := featureZPipeline K (localOrderClassifier K) L₀ U₀ f g ξ P
    let st_comb := featureZPipeline K
      (finStarClassifier ![criticalPointClassifier K, morseSmaleClassifier K e,
        localOrderClassifier K])
      (finLowerBound L₀ ![isocontourLowerBound iso f, quantileLowerBound quant f])
      (finUpperBound U₀ ![isocontourUpperBound iso f, quantileUpperBound quant f])
      f g ξ P
    ContractibleSpace (Realization K) ∧ SimplyConnectedSpace (Realization K) ∧
      Function.Injective f ∧ (∀ x, g x ≠ 0) ∧
      (criticalityTypeOf K f (0, 0, 1) = .localMin ∧
        plMorseIndex3D K f (0, 0, 1) = some 0) ∧
      (criticalityTypeOf K f (0, 1, 0) = .localMax ∧
        plMorseIndex3D K f (0, 1, 0) = some 3) ∧
      (criticalityTypeOf K f (0, 1, 1) = .ordinary ∧
        plMorseIndex3D K f (0, 1, 1) = none) ∧
      (criticalityTypeOf K f (0, 0, 0) = .saddle ∧
        plMorseIndex3D K f (0, 0, 0) = some 1) ∧
      (criticalityTypeOf K f (1, 1, 1) = .saddle ∧
        plMorseIndex3D K f (1, 1, 1) = some 2) ∧
      (¬ SameMorseSmaleCell K e f (0, 0, 1) (1, 1, 0) ∧
        ¬ SameMorseSmaleCell K e f (0, 0, 1) (1, 0, 1) ∧
        ¬ SameMorseSmaleCell K e f (1, 1, 0) (1, 0, 1)) ∧
      (simplexIntersectsIsocontour K f (iso 0) {(0, 0, 1), (0, 0, 0)} ∧
        simplexIntersectsIsocontour K f (iso 1) {(1, 0, 1), (1, 0, 0)} ∧
        IsEmpiricalQuantileThreshold f 2 (quant 0)) ∧
      (2 ≤ featureZPasses K (criticalPointClassifier K) L₀ U₀ f g ξ P ∧
        1 ≤ featureZInnerSteps K (criticalPointClassifier K) L₀ U₀ f g ξ P ∧
        8 < featureZStarVisits K (criticalPointClassifier K) L₀ U₀ f g ξ P) ∧
      (2 ≤ featureZPasses K (morseSmaleClassifier K e) L₀ U₀ f g ξ P ∧
        1 ≤ featureZInnerSteps K (morseSmaleClassifier K e) L₀ U₀ f g ξ P ∧
        8 < featureZStarVisits K (morseSmaleClassifier K e) L₀ U₀ f g ξ P) ∧
      (2 ≤ featureZPasses K (localOrderClassifier K) L₀ U₀ f g ξ P ∧
        1 ≤ featureZInnerSteps K (localOrderClassifier K) L₀ U₀ f g ξ P ∧
        8 < featureZStarVisits K (localOrderClassifier K) L₀ U₀ f g ξ P) ∧
      (st_cp.val (0, 1, 0) = 49 / 4 ∧ st_cp.prec (0, 1, 0) = 0 ∧
        st_cp.val (0, 1, 0) ≠ f (0, 1, 0)) ∧
      (st_ms.val (0, 1, 0) = 49 / 4 ∧ st_ms.prec (0, 1, 0) = 0 ∧
        st_ms.val (0, 1, 0) ≠ f (0, 1, 0)) ∧
      (st_lo.val (0, 1, 0) = 49 / 4 ∧ st_lo.prec (0, 1, 0) = 0 ∧
        st_lo.val (0, 1, 0) ≠ f (0, 1, 0)) ∧
      ((∀ x, |st_cp.val x - f x| ≤ ξ) ∧
        (∀ x, criticalityTypeOf K st_cp.val x = criticalityTypeOf K f x) ∧
        (∀ x, plMorseIndex3D K st_cp.val x = plMorseIndex3D K f x)) ∧
      ((∀ x, |st_ms.val x - f x| ≤ ξ) ∧
        (∀ x y, SameMorseSmaleCell K e st_ms.val x y ↔ SameMorseSmaleCell K e f x y)) ∧
      ((∀ x, |st_lo.val x - f x| ≤ ξ) ∧
        ∀ x, ∀ y ∈ linkVertices K x,
          (f x < f y ↔ st_lo.val x < st_lo.val y) ∧
          (f y < f x ↔ st_lo.val y < st_lo.val x)) ∧
      ((∀ x, |st_comb.val x - f x| ≤ ξ) ∧
        (∀ i : Fin 2, ∀ σ ∈ K,
          simplexIntersectsIsocontour K st_comb.val (iso i) σ ↔
            simplexIntersectsIsocontour K f (iso i) σ) ∧
        (∀ i : Fin 1, ∀ m,
          IsEmpiricalQuantileThreshold st_comb.val m (quant i) ↔
            IsEmpiricalQuantileThreshold f m (quant i)) ∧
        (∀ x, criticalityTypeOf K st_comb.val x = criticalityTypeOf K f x) ∧
        (∀ x y, SameMorseSmaleCell K e st_comb.val x y ↔ SameMorseSmaleCell K e f x y) ∧
        (∀ x, ∀ y ∈ linkVertices K x,
          (f x < f y ↔ st_comb.val x < st_comb.val y) ∧
          (f y < f x ↔ st_comb.val y < st_comb.val x))) := by
  classical
  intro K f g ξ P e iso quant L₀ U₀ st_cp st_ms st_lo st_comb
  obtain ⟨h001, h110, h000, h111, h101, h100, h011, h010⟩ := grid111_f3Fn_val_eq
  have hc : ContractibleSpace (Realization K) := contractibleSpace_realization_structuredGrid3D_one
  have hsc : SimplyConnectedSpace (Realization K) :=
    simplyConnectedSpace_realization_structuredGrid3D_one
  have hg : ∀ x : GridPoint3D 1 1 1, g x ≠ 0 := fun x ↦ by
    have : (0 : ℝ) ≤ (x.1 : ℝ) := Nat.cast_nonneg _
    dsimp only [g]; linarith
  have hlink_ne : ∀ {u v : GridPoint3D 1 1 1}, u ≠ v → grid111Adj u v = true →
      ({v} : Finset (GridPoint3D 1 1 1)) ∈
        PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {u} :=
    fun {u v} huv hadj ↦
      PreAbstractSimplicialComplex.mem_link_nonempty.mpr ⟨Finset.singleton_nonempty v,
        Finset.disjoint_singleton.mpr huv.symm, by
          change ({v} ∪ {u} : Finset (GridPoint3D 1 1 1)) ∈ structuredGrid3D 1 1 1
          rw [Finset.singleton_union, Finset.pair_comm, pair_mem_grid111_iff]
          exact hadj⟩
  have hf_ne : ∀ (x w : GridPoint3D 1 1 1), w ∈ linkVertices K x → f w ≠ f x := fun x w hw h ↦
    ((mem_linkVertices_iff K).mp hw).1 (f3Fn_inj h)
  have h001_lo : lowerLink K f (0, 0, 1) = ⊥ :=
    (lowerLink_eq_bot_iff_isLocalMin K (hf_ne (0, 0, 1))).mpr (isLocalMin_f3Fn_iff.mpr (Or.inl rfl))
  have h001_up : upperLink K f (0, 0, 1) ≠ ⊥ := by
    intro h
    have hmem : ({(0, 0, 0)} : Finset (GridPoint3D 1 1 1)) ∈ upperLink K f (0, 0, 1) :=
      (mem_upperLink_iff K).mpr ⟨hlink_ne (by decide) (by decide),
        fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; norm_num [f, h001, h000]⟩
    rw [h] at hmem; exact hmem
  have h001_crit : IsCriticalVertex K f (0, 0, 1) := fun hord ↦
    (nonempty_realization_linkSubcomplex_iff _).mp hord.2.2.1 h001_lo
  have h001_type : criticalityTypeOf K f (0, 0, 1) = .localMin :=
    (criticalityTypeOf_eq_localMin_iff K f (0, 0, 1)).mpr h001_lo
  have h001_idx : plMorseIndex3D K f (0, 0, 1) = some 0 :=
    plMorseIndex3D_eq_zero_of_lowerLink_eq_bot K h001_crit h001_lo
  have h010_up : upperLink K f (0, 1, 0) = ⊥ :=
    (upperLink_eq_bot_iff_isLocalMax K (hf_ne (0, 1, 0))).mpr (isLocalMax_f3Fn_iff.mpr (Or.inr rfl))
  have h010_lo : lowerLink K f (0, 1, 0) ≠ ⊥ := by
    intro h
    have hmem : ({(0, 0, 0)} : Finset (GridPoint3D 1 1 1)) ∈ lowerLink K f (0, 1, 0) :=
      (mem_lowerLink_iff K).mpr ⟨hlink_ne (by decide) (by decide),
        fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; norm_num [f, h000, h010]⟩
    rw [h] at hmem; exact hmem
  have h010_crit : IsCriticalVertex K f (0, 1, 0) := fun hord ↦
    (nonempty_realization_linkSubcomplex_iff _).mp hord.1 h010_up
  have h010_type : criticalityTypeOf K f (0, 1, 0) = .localMax :=
    (criticalityTypeOf_eq_localMax_iff K f (0, 1, 0)).mpr ⟨h010_up, h010_lo⟩
  have h010_idx : plMorseIndex3D K f (0, 1, 0) = some 3 :=
    plMorseIndex3D_eq_three_of_upperLink_eq_bot K h010_crit h010_lo h010_up
  have h011_up_mem : ({(0, 1, 0)} : Finset (GridPoint3D 1 1 1)) ∈ upperLink K f (0, 1, 1) :=
    (mem_upperLink_iff K).mpr ⟨hlink_ne (by decide) (by decide),
      fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; norm_num [f, h011, h010]⟩
  have h011_up_cone : ∀ σ ∈ upperLink K f (0, 1, 1),
      insert (0, 1, 0) σ ∈ upperLink K f (0, 1, 1) := by
    intro σ hσ
    obtain ⟨w, hw⟩ := ((upperLink K f (0, 1, 1)).isRelLowerSet_faces hσ).1
    have hlt := (f3Fn_lt_iff (0, 1, 1) w).mp (((mem_upperLink_iff K).mp hσ).2 w hw)
    have hweq : w = (0, 1, 0) := (by decide : ∀ x, f3Val (0, 1, 1) < f3Val x → x = (0, 1, 0))
      w hlt
    rwa [Finset.insert_eq_of_mem (hweq ▸ hw)]
  have h011_lo_mem : ({(0, 0, 0)} : Finset (GridPoint3D 1 1 1)) ∈ lowerLink K f (0, 1, 1) :=
    (mem_lowerLink_iff K).mpr ⟨hlink_ne (by decide) (by decide),
      fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; norm_num [f, h000, h011]⟩
  have h011_lo_cone : ∀ σ ∈ lowerLink K f (0, 1, 1),
      insert (0, 0, 0) σ ∈ lowerLink K f (0, 1, 1) := by
    intro σ hσ
    rw [mem_lowerLink_iff] at hσ ⊢
    rw [PreAbstractSimplicialComplex.mem_link_nonempty] at hσ ⊢
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.disjoint_insert_left.mpr ⟨by decide, hσ.1.2.1⟩, ?_⟩,
      fun w hw ↦ ?_⟩
    · have hcone :=
        (isCone_structuredGrid3D_zero 1 1 1 ⟨le_rfl, le_rfl, le_rfl⟩).insert_mem hσ.1.2.2
      change insert (0, 0, 0) (σ ∪ {(0, 1, 1)}) ∈ K at hcone
      have hsub : insert (0, 0, 0) σ ∪ {(0, 1, 1)} ⊆ insert (0, 0, 0) (σ ∪ {(0, 1, 1)}) := by
        intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
      exact K.isRelLowerSet_faces hcone |>.2 hsub
        ⟨(0, 1, 1), Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    · rcases Finset.mem_insert.mp hw with rfl | hwσ
      · norm_num [f, h000, h011]
      · exact hσ.2 w hwσ
  have h011_up_sc := simplyConnected_of_linkCone (upperLink K f (0, 1, 1)) (0, 1, 0)
    h011_up_mem h011_up_cone
  have h011_lo_sc := simplyConnected_of_linkCone (lowerLink K f (0, 1, 1)) (0, 0, 0)
    h011_lo_mem h011_lo_cone
  have h011_ord : IsOrdinaryVertex K f (0, 1, 1) :=
    ⟨(nonempty_realization_linkSubcomplex_iff _).mpr
        (fun h ↦ by rw [h] at h011_up_mem; exact h011_up_mem),
      h011_up_sc,
      (nonempty_realization_linkSubcomplex_iff _).mpr
        (fun h ↦ by rw [h] at h011_lo_mem; exact h011_lo_mem),
      h011_lo_sc⟩
  have h011_type : criticalityTypeOf K f (0, 1, 1) = .ordinary :=
    (criticalityTypeOf_eq_ordinary_iff K f (0, 1, 1)).mpr h011_ord
  have h011_idx : plMorseIndex3D K f (0, 1, 1) = none :=
    plMorseIndex3D_eq_none_of_isOrdinary K h011_ord
  have h000_lo01 : ({(0, 0, 1)} : Finset (GridPoint3D 1 1 1)) ∈ lowerLink K f (0, 0, 0) :=
    (mem_lowerLink_iff K).mpr ⟨hlink_ne (by decide) (by decide),
      fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; norm_num [f, h001, h000]⟩
  have h000_lo10 : ({(1, 1, 0)} : Finset (GridPoint3D 1 1 1)) ∈ lowerLink K f (0, 0, 0) :=
    (mem_lowerLink_iff K).mpr ⟨hlink_ne (by decide) (by decide),
      fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; norm_num [f, h110, h000]⟩
  have h000_up : upperLink K f (0, 0, 0) ≠ ⊥ := by
    intro h
    have hmem : ({(0, 1, 0)} : Finset (GridPoint3D 1 1 1)) ∈ upperLink K f (0, 0, 0) :=
      (mem_upperLink_iff K).mpr ⟨hlink_ne (by decide) (by decide),
        fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; norm_num [f, h000, h010]⟩
    rw [h] at hmem; exact hmem
  let C000 := linkSubcomplex (lowerLink K f (0, 0, 0))
  let v0_000 : {w : GridPoint3D 1 1 1 // ({w} : Finset _) ∈ lowerLink K f (0, 0, 0)} :=
    ⟨(0, 0, 1), h000_lo01⟩
  let v1_000 : {w : GridPoint3D 1 1 1 // ({w} : Finset _) ∈ lowerLink K f (0, 0, 0)} :=
    ⟨(1, 1, 0), h000_lo10⟩
  let b000 : {w : GridPoint3D 1 1 1 // ({w} : Finset _) ∈ lowerLink K f (0, 0, 0)} → ℝ :=
    fun w ↦ if w.1 = (0, 0, 1) then 0 else 1
  have h000_face_cases : ∀ σ ∈ C000, σ = {v0_000} ∨ σ = {v1_000} := by
    intro σ hσ
    rw [mem_linkSubcomplex_iff] at hσ
    have hmem_only : ∀ w ∈ σ, w = v0_000 ∨ w = v1_000 := fun w hw ↦ by
      have hwlt := (f3Fn_lt_iff w.1 (0, 0, 0)).mp
        (((mem_lowerLink_iff K).mp hσ).2 w.1 (Finset.mem_image_of_mem _ hw))
      rcases (by decide : ∀ x : GridPoint3D 1 1 1, f3Val x < f3Val (0, 0, 0) →
          x = (0, 0, 1) ∨ x = (1, 1, 0)) w.1 hwlt with heq | heq
      · exact Or.inl (Subtype.ext heq)
      · exact Or.inr (Subtype.ext heq)
    have hnot_both : ¬ (v0_000 ∈ σ ∧ v1_000 ∈ σ) := by
      rintro ⟨h0, h1⟩
      have hsub : ({(0, 0, 1), (1, 1, 0)} : Finset (GridPoint3D 1 1 1)) ⊆ σ.image Subtype.val := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_image_of_mem _ h0
        · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_image_of_mem _ h1
      have hKσ := (PreAbstractSimplicialComplex.mem_link_nonempty.mp
        ((mem_lowerLink_iff K).mp hσ).1).2.2
      have hsubK : ({(0, 0, 1), (1, 1, 0)} : Finset (GridPoint3D 1 1 1)) ⊆
          σ.image Subtype.val ∪ {(0, 0, 0)} :=
        hsub.trans Finset.subset_union_left
      have hmemK := K.isRelLowerSet_faces hKσ |>.2 hsubK (Finset.insert_nonempty _ _)
      change ({(0, 0, 1), (1, 1, 0)} : Finset _) ∈ structuredGrid3D 1 1 1 at hmemK
      rw [pair_mem_grid111_iff] at hmemK
      exact absurd hmemK (by decide)
    obtain ⟨w, hw⟩ := (C000.isRelLowerSet_faces hσ).1
    rcases hmem_only w hw with rfl | rfl
    · left; ext u; refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
      · rw [Finset.mem_singleton]
        rcases hmem_only u hu with rfl | rfl
        · rfl
        · exact False.elim (hnot_both ⟨hw, hu⟩)
      · rw [Finset.mem_singleton.mp hu]; exact hw
    · right; ext u; refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
      · rw [Finset.mem_singleton]
        rcases hmem_only u hu with rfl | rfl
        · exact False.elim (hnot_both ⟨hu, hw⟩)
        · rfl
      · rw [Finset.mem_singleton.mp hu]; exact hw
  have hb000_const : ∀ σ ∈ C000, ∀ u ∈ σ, ∀ v ∈ σ, b000 u = b000 v := fun σ hσ u hu v hv ↦ by
    rcases h000_face_cases σ hσ with rfl | rfl <;>
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
  have hb000_01 : ∀ w, b000 w = 0 ∨ b000 w = 1 := fun w ↦ by
    dsimp [b000]; split_ifs <;> simp
  have h000_not_sc : ¬ SimplyConnectedSpace (Realization C000) :=
    not_simplyConnected_of_two_val_pl C000 b000 hb000_const hb000_01 v0_000 v1_000
      (by simp [b000, v0_000]) (by simp [b000, v1_000])
  have h000_cc2 : Nat.card (ConnectedComponents (Realization C000)) = 2 := by
    refine card_cc_two_of_two_pts C000 b000 hb000_const hb000_01 v0_000 v1_000
      (by simp [b000, v0_000]) (by simp [b000, v1_000]) fun p ↦ ?_
    rcases h000_face_cases p.1.support (support_mem C000 p) with h | h
    · exact Or.inl (Realization.eq_vertex_of_support_eq C000 p h)
    · exact Or.inr (Realization.eq_vertex_of_support_eq C000 p h)
  have h000_lo_ne : lowerLink K f (0, 0, 0) ≠ ⊥ := fun h ↦ by rw [h] at h000_lo01; exact h000_lo01
  have h000_crit : IsCriticalVertex K f (0, 0, 0) := fun hord ↦ h000_not_sc hord.2.2.2
  have h000_type : criticalityTypeOf K f (0, 0, 0) = .saddle :=
    (criticalityTypeOf_eq_saddle_iff K f (0, 0, 0)).mpr ⟨h000_crit, h000_lo_ne, h000_up⟩
  have h000_idx : plMorseIndex3D K f (0, 0, 0) = some 1 :=
    plMorseIndex3D_eq_one_of_saddle K h000_crit h000_lo_ne h000_up h000_cc2
  have h111_lo_mem : ({(0, 0, 0)} : Finset (GridPoint3D 1 1 1)) ∈ lowerLink K f (1, 1, 1) :=
    (mem_lowerLink_iff K).mpr ⟨hlink_ne (by decide) (by decide),
      fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; norm_num [f, h000, h111]⟩
  have h111_lo_cone : ∀ σ ∈ lowerLink K f (1, 1, 1),
      insert (0, 0, 0) σ ∈ lowerLink K f (1, 1, 1) := by
    intro σ hσ
    rw [mem_lowerLink_iff] at hσ ⊢
    rw [PreAbstractSimplicialComplex.mem_link_nonempty] at hσ ⊢
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.disjoint_insert_left.mpr ⟨by decide, hσ.1.2.1⟩, ?_⟩,
      fun w hw ↦ ?_⟩
    · have hcone :=
        (isCone_structuredGrid3D_zero 1 1 1 ⟨le_rfl, le_rfl, le_rfl⟩).insert_mem hσ.1.2.2
      change insert (0, 0, 0) (σ ∪ {(1, 1, 1)}) ∈ K at hcone
      have hsub : insert (0, 0, 0) σ ∪ {(1, 1, 1)} ⊆ insert (0, 0, 0) (σ ∪ {(1, 1, 1)}) := by
        intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
      exact K.isRelLowerSet_faces hcone |>.2 hsub
        ⟨(1, 1, 1), Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    · rcases Finset.mem_insert.mp hw with rfl | hwσ
      · norm_num [f, h000, h111]
      · exact hσ.2 w hwσ
  have h111_lo_cc1 :
      Nat.card (ConnectedComponents (Realization (linkSubcomplex (lowerLink K f (1, 1, 1))))) = 1 :=
    card_cc_eq_one_of_contractible _
      (contractible_of_linkCone (lowerLink K f (1, 1, 1)) (0, 0, 0) h111_lo_mem h111_lo_cone)
  have h111_up100 : ({(1, 0, 0)} : Finset (GridPoint3D 1 1 1)) ∈ upperLink K f (1, 1, 1) :=
    (mem_upperLink_iff K).mpr ⟨hlink_ne (by decide) (by decide),
      fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; norm_num [f, h111, h100]⟩
  have h111_up010 : ({(0, 1, 0)} : Finset (GridPoint3D 1 1 1)) ∈ upperLink K f (1, 1, 1) :=
    (mem_upperLink_iff K).mpr ⟨hlink_ne (by decide) (by decide),
      fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; norm_num [f, h111, h010]⟩
  let C111 := linkSubcomplex (upperLink K f (1, 1, 1))
  let b111 : {w : GridPoint3D 1 1 1 // ({w} : Finset _) ∈ upperLink K f (1, 1, 1)} → ℝ :=
    fun w ↦ if w.1.1 = 1 then 0 else 1
  have hb111_const : ∀ σ ∈ C111, ∀ u ∈ σ, ∀ v ∈ σ, b111 u = b111 v := fun σ hσ u hu v hv ↦ by
    rw [mem_linkSubcomplex_iff] at hσ
    have hσK := (PreAbstractSimplicialComplex.mem_link_nonempty.mp
      ((mem_upperLink_iff K).mp hσ).1).2.2
    have hpairK : ({u.1, v.1} : Finset (GridPoint3D 1 1 1)) ∈ K :=
      K.isRelLowerSet_faces hσK |>.2
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu),
          Finset.singleton_subset_iff.mpr (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ hv))⟩) (Finset.insert_nonempty _ _)
    change ({u.1, v.1} : Finset (GridPoint3D 1 1 1)) ∈ structuredGrid3D 1 1 1 at hpairK
    rw [pair_mem_grid111_iff] at hpairK
    have hu_gt := (f3Fn_lt_iff (1, 1, 1) u.1).mp
      (((mem_upperLink_iff K).mp hσ).2 u.1 (Finset.mem_image_of_mem _ hu))
    have hv_gt := (f3Fn_lt_iff (1, 1, 1) v.1).mp
      (((mem_upperLink_iff K).mp hσ).2 v.1 (Finset.mem_image_of_mem _ hv))
    have heq1 : u.1.1 = v.1.1 :=
      (by decide : ∀ a b : GridPoint3D 1 1 1, f3Val (1, 1, 1) < f3Val a →
        f3Val (1, 1, 1) < f3Val b → grid111Adj a b = true → a.1 = b.1) u.1 v.1 hu_gt hv_gt hpairK
    dsimp [b111]; rw [heq1]
  have h111_not_sc : ¬ SimplyConnectedSpace (Realization C111) :=
    not_simplyConnected_of_two_val_pl C111 b111 hb111_const
      (fun w ↦ by dsimp [b111]; split_ifs <;> simp)
      ⟨(1, 0, 0), h111_up100⟩ ⟨(0, 1, 0), h111_up010⟩
      (by simp [b111]) (by simp [b111])
  have h111_crit : IsCriticalVertex K f (1, 1, 1) := fun hord ↦ h111_not_sc hord.2.1
  have h111_lo_ne : lowerLink K f (1, 1, 1) ≠ ⊥ :=
    fun h ↦ by rw [h] at h111_lo_mem; exact h111_lo_mem
  have h111_up_ne : upperLink K f (1, 1, 1) ≠ ⊥ := fun h ↦ by rw [h] at h111_up100; exact h111_up100
  have h111_type : criticalityTypeOf K f (1, 1, 1) = .saddle :=
    (criticalityTypeOf_eq_saddle_iff K f (1, 1, 1)).mpr ⟨h111_crit, h111_lo_ne, h111_up_ne⟩
  have h111_idx : plMorseIndex3D K f (1, 1, 1) = some 2 :=
    plMorseIndex3D_eq_two_of_saddle K h111_crit h111_lo_ne h111_up_ne
      (by rw [h111_lo_cc1]; decide)
  have hm_001 : backwardTerminal K e f (0, 0, 1) = (0, 0, 1) :=
    backwardTerminal_eq_of_localMin K e (isLocalMin_f3Fn_iff.mpr (Or.inl rfl))
  have hm_110 : backwardTerminal K e f (1, 1, 0) = (1, 1, 0) :=
    backwardTerminal_eq_of_localMin K e (isLocalMin_f3Fn_iff.mpr (Or.inr rfl))
  have hm_101 : backwardTerminal K e f (1, 0, 1) = (0, 0, 1) := by
    refine backwardTerminal_eq_of_step_localMin K e ?_ (isLocalMin_f3Fn_iff.mpr (Or.inl rfl))
    exact backwardStep_eq_of_unique_min K e ((mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩, by norm_num [f, h001, h101]⟩)
      fun w hw hne ↦ (f3Fn_lt_iff (0, 0, 1) w).mpr
        ((by decide : ∀ x : GridPoint3D 1 1 1, x ≠ (0, 0, 1) → f3Val (0, 0, 1) < f3Val x) w hne)
  have hf_101 : forwardTerminal K e f (1, 0, 1) = (1, 0, 0) := by
    refine forwardTerminal_eq_of_step_localMax K e ?_ (isLocalMax_f3Fn_iff.mpr (Or.inl rfl))
    refine forwardStep_eq_of_unique_max K e ((mem_aboveLinkVertices_iff K).mpr
      ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩, by norm_num [f, h101, h100]⟩)
      fun w hw hne ↦ by
        rw [mem_aboveLinkVertices_iff, mem_linkVertices_grid111_iff] at hw
        exact (f3Fn_lt_iff w (1, 0, 0)).mpr
          ((by decide : ∀ a : GridPoint3D 1 1 1,
            (a ≠ (1, 0, 1) ∧ grid111Adj (1, 0, 1) a = true) → f3Val (1, 0, 1) < f3Val a →
            a ≠ (1, 0, 0) → f3Val a < f3Val (1, 0, 0))
            w hw.1 ((f3Fn_lt_iff (1, 0, 1) w).mp hw.2) hne)
  have hf_001 : forwardTerminal K e f (0, 0, 1) = (0, 1, 0) := by
    have hstep1 : forwardStep K e f (0, 0, 1) = (0, 1, 1) :=
      forwardStep_eq_of_unique_max K e ((mem_aboveLinkVertices_iff K).mpr
        ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩, by norm_num [f, h001, h011]⟩)
        fun w hw hne ↦ by
          rw [mem_aboveLinkVertices_iff, mem_linkVertices_grid111_iff] at hw
          exact (f3Fn_lt_iff w (0, 1, 1)).mpr
            ((by decide : ∀ a : GridPoint3D 1 1 1,
              (a ≠ (0, 0, 1) ∧ grid111Adj (0, 0, 1) a = true) → f3Val (0, 0, 1) < f3Val a →
              a ≠ (0, 1, 1) → f3Val a < f3Val (0, 1, 1))
              w hw.1 ((f3Fn_lt_iff (0, 0, 1) w).mp hw.2) hne)
    have hstep2 : forwardStep K e f (0, 1, 1) = (0, 1, 0) :=
      forwardStep_eq_of_unique_max K e ((mem_aboveLinkVertices_iff K).mpr
        ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩, by norm_num [f, h011, h010]⟩)
        fun w _ hne ↦ (f3Fn_lt_iff w (0, 1, 0)).mpr
          ((by decide : ∀ a : GridPoint3D 1 1 1, a ≠ (0, 1, 0) → f3Val a < f3Val (0, 1, 0)) w hne)
    have hfix : forwardStep K e f (0, 1, 0) = (0, 1, 0) := (forwardStep_eq_self_iff K e _ _).mpr
      (by ext w; simp only [mem_aboveLinkVertices_iff, Finset.notMem_empty, iff_false, not_and]
          intro hw; exact not_lt_of_gt (isLocalMax_f3Fn_iff.mpr (Or.inr rfl) w hw))
    change ((forwardStep K e f)^[8] (0, 0, 1)) = (0, 1, 0)
    rw [show (8 : ℕ) = 6 + 1 + 1 by rfl, Function.iterate_succ_apply, hstep1,
      Function.iterate_succ_apply, hstep2]
    exact Function.iterate_fixed hfix 6
  have hms_cells : ¬ SameMorseSmaleCell K e f (0, 0, 1) (1, 1, 0) ∧
      ¬ SameMorseSmaleCell K e f (0, 0, 1) (1, 0, 1) ∧
      ¬ SameMorseSmaleCell K e f (1, 1, 0) (1, 0, 1) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := h.1; rw [hm_001, hm_110] at this; exact absurd this (by decide)
    · have := h.2; rw [hf_001, hf_101] at this; exact absurd this (by decide)
    · have := h.1; rw [hm_110, hm_101] at this; exact absurd this (by decide)
  have hiso0 : simplexIntersectsIsocontour K f (iso 0) {(0, 0, 1), (0, 0, 0)} := by
    rw [simplexIntersectsIsocontour_def, exists_mem_simplex_plExtension_eq_iff K f
      (pair_mem_grid111_iff.mpr (by decide))]
    exact ⟨⟨(0, 0, 1), by simp, by norm_num [f, h001, iso]⟩,
      ⟨(0, 0, 0), by simp, by norm_num [f, h000, iso]⟩⟩
  have hiso1 : simplexIntersectsIsocontour K f (iso 1) {(1, 0, 1), (1, 0, 0)} := by
    rw [simplexIntersectsIsocontour_def, exists_mem_simplex_plExtension_eq_iff K f
      (pair_mem_grid111_iff.mpr (by decide))]
    exact ⟨⟨(1, 0, 1), by simp, by norm_num [f, h101, iso]⟩,
      ⟨(1, 0, 0), by simp, by norm_num [f, h100, iso]⟩⟩
  have hquant0 : IsEmpiricalQuantileThreshold f 2 (quant 0) := by
    rw [isEmpiricalQuantileThreshold_def]
    have hflt : (Finset.univ : Finset (GridPoint3D 1 1 1)).filter (fun x ↦ f x < quant 0) =
        {(0, 0, 1), (1, 1, 0)} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases x <;> norm_num [f, quant, h001, h110, h000, h111, h101, h100, h011, h010]
    rw [hflt, Finset.card_pair (by decide)]
  let init := initQuantState L₀ U₀ f g ξ P
  have hinit_101 : init.val (1, 0, 1) = 67 / 8 := by
    have h := initQuant_eq_of_half_window L₀ U₀ f g P (x := (1, 0, 1)) (n := 8)
      (by norm_num [L₀, f, h101, g]) (by norm_num [U₀, f, h101, g])
      (by norm_num [f, h101, g])
    dsimp only [init]; rw [h.1]; norm_num [g]
  have hinit_100 : init.val (1, 0, 0) = 67 / 8 := by
    have h := initQuant_eq_of_half_window L₀ U₀ f g P (x := (1, 0, 0)) (n := 8)
      (by norm_num [L₀, f, h100, g]) (by norm_num [U₀, f, h100, g])
      (by norm_num [f, h100, g])
    dsimp only [init]; rw [h.1]; norm_num [g]
  have hinit_000 : init.val (0, 0, 0) = 17 / 4 := by
    have h := initQuant_eq_of_half_window L₀ U₀ f g P (x := (0, 0, 0)) (n := 4)
      (by norm_num [L₀, f, h000, g]) (by norm_num [U₀, f, h000, g])
      (by norm_num [f, h000, g])
    dsimp only [init]; rw [h.1]; norm_num [g]
  have hinit_001 : init.val (0, 0, 1) = 1 / 4 := by
    have h := initQuant_eq_of_half_window L₀ U₀ f g P (x := (0, 0, 1)) (n := 0)
      (by norm_num [L₀, f, h001, g]) (by norm_num [U₀, f, h001, g])
      (by norm_num [f, h001, g])
    dsimp only [init]; rw [h.1]; norm_num [g]
  have hinit_111 : init.val (1, 1, 1) = 51 / 8 := by
    have h := initQuant_eq_of_half_window L₀ U₀ f g P (x := (1, 1, 1)) (n := 6)
      (by norm_num [L₀, f, h111, g]) (by norm_num [U₀, f, h111, g])
      (by norm_num [f, h111, g])
    dsimp only [init]; rw [h.1]; norm_num [g]
  have hinit_010 : init.val (0, 1, 0) = 49 / 4 ∧ init.prec (0, 1, 0) = 0 := by
    have h := initQuant_eq_of_half_window L₀ U₀ f g P (x := (0, 1, 0)) (n := 12)
      (by norm_num [L₀, f, h010, g]) (by norm_num [U₀, f, h010, g])
      (by norm_num [f, h010, g])
    refine ⟨?_, h.2⟩; dsimp only [init]; rw [h.1]; norm_num [g]
  have hmis_lo : (localOrderClassifier K).label f (1, 0, 1) ≠
      (localOrderClassifier K).label init.val (1, 0, 1) := by
    intro h
    have h1 := ((localOrderClassifier_label_eq_iff K f init.val (1, 0, 1)).mp h (1, 0, 0)
      (mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩)).1.mp
      (by norm_num [f, h101, h100])
    rw [hinit_101, hinit_100] at h1; exact lt_irrefl _ h1
  have hmis_cp : (criticalPointClassifier K).label f (1, 0, 1) ≠
      (criticalPointClassifier K).label init.val (1, 0, 1) := by
    intro h
    have h101_up_mem : ({(1, 0, 0)} : Finset (GridPoint3D 1 1 1)) ∈ upperLink K f (1, 0, 1) :=
      (mem_upperLink_iff K).mpr ⟨hlink_ne (by decide) (by decide),
        fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; norm_num [f, h101, h100]⟩
    have h101_up_cone : ∀ σ ∈ upperLink K f (1, 0, 1),
        insert (1, 0, 0) σ ∈ upperLink K f (1, 0, 1) := fun σ hσ ↦ by
      obtain ⟨w, hw⟩ := ((upperLink K f (1, 0, 1)).isRelLowerSet_faces hσ).1
      have hlt := (f3Fn_lt_iff (1, 0, 1) w).mp (((mem_upperLink_iff K).mp hσ).2 w hw)
      have hσK := (PreAbstractSimplicialComplex.mem_link_nonempty.mp
        ((mem_upperLink_iff K).mp hσ).1).2.2
      have hadj : grid111Adj (1, 0, 1) w = true := by
        rw [← pair_mem_grid111_iff]
        exact K.isRelLowerSet_faces hσK |>.2
          (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _),
            Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hw)⟩)
          (Finset.insert_nonempty _ _)
      have hweq : w = (1, 0, 0) :=
        (by decide : ∀ a : GridPoint3D 1 1 1,
          grid111Adj (1, 0, 1) a = true → f3Val (1, 0, 1) < f3Val a → a = (1, 0, 0))
          w hadj hlt
      rwa [Finset.insert_eq_of_mem (hweq ▸ hw)]
    have h101_lo_mem : ({(0, 0, 0)} : Finset (GridPoint3D 1 1 1)) ∈ lowerLink K f (1, 0, 1) :=
      (mem_lowerLink_iff K).mpr ⟨hlink_ne (by decide) (by decide),
        fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; norm_num [f, h000, h101]⟩
    have h101_lo_cone : ∀ σ ∈ lowerLink K f (1, 0, 1),
        insert (0, 0, 0) σ ∈ lowerLink K f (1, 0, 1) := by
      intro σ hσ
      rw [mem_lowerLink_iff] at hσ ⊢
      rw [PreAbstractSimplicialComplex.mem_link_nonempty] at hσ ⊢
      refine ⟨⟨Finset.insert_nonempty _ _, Finset.disjoint_insert_left.mpr ⟨by decide, hσ.1.2.1⟩,
        ?_⟩, fun w hw ↦ ?_⟩
      · have hcone := (isCone_structuredGrid3D_zero 1 1 1 ⟨le_rfl, le_rfl, le_rfl⟩).insert_mem
          hσ.1.2.2
        change insert (0, 0, 0) (σ ∪ {(1, 0, 1)}) ∈ K at hcone
        have hsub : insert (0, 0, 0) σ ∪ {(1, 0, 1)} ⊆ insert (0, 0, 0) (σ ∪ {(1, 0, 1)}) := by
          intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto
        exact K.isRelLowerSet_faces hcone |>.2 hsub
          ⟨(1, 0, 1), Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
      · rcases Finset.mem_insert.mp hw with rfl | hwσ
        · norm_num [f, h000, h101]
        · exact hσ.2 w hwσ
    have h101_ord : IsOrdinaryVertex K f (1, 0, 1) :=
      ⟨(nonempty_realization_linkSubcomplex_iff _).mpr
          (fun he ↦ by rw [he] at h101_up_mem; exact h101_up_mem),
        simplyConnected_of_linkCone _ (1, 0, 0) h101_up_mem h101_up_cone,
        (nonempty_realization_linkSubcomplex_iff _).mpr
          (fun he ↦ by rw [he] at h101_lo_mem; exact h101_lo_mem),
        simplyConnected_of_linkCone _ (0, 0, 0) h101_lo_mem h101_lo_cone⟩
    have hinit_up_bot : upperLink K init.val (1, 0, 1) = ⊥ := by
      refine PreAbstractSimplicialComplex.ext (Set.eq_empty_of_forall_notMem fun σ hσ ↦ ?_)
      change σ ∈ upperLink K init.val (1, 0, 1) at hσ
      obtain ⟨w, hw⟩ := ((upperLink K init.val (1, 0, 1)).isRelLowerSet_faces hσ).1
      rw [mem_upperLink_iff, PreAbstractSimplicialComplex.mem_link_nonempty,
        Finset.disjoint_singleton_right] at hσ
      have hσK := hσ.1.2.2
      have hneq : w ≠ (1, 0, 1) := fun heq ↦ hσ.1.2.1 (heq ▸ hw)
      have hadj : grid111Adj (1, 0, 1) w = true := by
        rw [← pair_mem_grid111_iff]
        exact K.isRelLowerSet_faces hσK |>.2
          (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _),
            Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hw)⟩)
          (Finset.insert_nonempty _ _)
      have hlt := hσ.2 w hw
      have hcases : w = (1, 0, 0) ∨ w = (0, 0, 0) ∨ w = (0, 0, 1) ∨ w = (1, 1, 1) :=
        (by decide : ∀ a : GridPoint3D 1 1 1, a ≠ (1, 0, 1) →
          grid111Adj (1, 0, 1) a = true →
          a = (1, 0, 0) ∨ a = (0, 0, 0) ∨ a = (0, 0, 1) ∨ a = (1, 1, 1)) w hneq hadj
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [hinit_101, hinit_100] at hlt; norm_num at hlt
      · rw [hinit_101, hinit_000] at hlt; norm_num at hlt
      · rw [hinit_101, hinit_001] at hlt; norm_num at hlt
      · rw [hinit_101, hinit_111] at hlt; norm_num at hlt
    have hinit_not_ord : ¬ IsOrdinaryVertex K init.val (1, 0, 1) := fun ho ↦
      (nonempty_realization_linkSubcomplex_iff _).mp ho.1 hinit_up_bot
    have hct := criticalityTypeOf_eq_of_label_eq K h
    rw [(criticalityTypeOf_eq_ordinary_iff K f (1, 0, 1)).mpr h101_ord] at hct
    exact hinit_not_ord ((criticalityTypeOf_eq_ordinary_iff K init.val (1, 0, 1)).mp hct.symm)
  have hmis_ms : (morseSmaleClassifier K e).label f (1, 0, 1) ≠
      (morseSmaleClassifier K e).label init.val (1, 0, 1) := by
    intro h
    have hfwd := ((morseSmaleClassifier_label_eq_iff K e f init.val (1, 0, 1)).mp h).1
    have h1 : forwardStep K e f (1, 0, 1) = (1, 0, 0) :=
      forwardStep_eq_of_unique_max K e ((mem_aboveLinkVertices_iff K).mpr
        ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩, by norm_num [f, h101, h100]⟩)
        fun w hw hne ↦ by
          rw [mem_aboveLinkVertices_iff, mem_linkVertices_grid111_iff] at hw
          exact (f3Fn_lt_iff w (1, 0, 0)).mpr
            ((by decide : ∀ a : GridPoint3D 1 1 1,
              (a ≠ (1, 0, 1) ∧ grid111Adj (1, 0, 1) a = true) → f3Val (1, 0, 1) < f3Val a →
              a ≠ (1, 0, 0) → f3Val a < f3Val (1, 0, 0))
              w hw.1 ((f3Fn_lt_iff (1, 0, 1) w).mp hw.2) hne)
    have h2 : forwardStep K e init.val (1, 0, 1) = (1, 0, 1) := by
      rw [forwardStep_eq_self_iff]
      ext w
      simp only [mem_aboveLinkVertices_iff, Finset.notMem_empty, iff_false, not_and]
      intro hw hlt
      change w ∈ linkVertices (structuredGrid3D 1 1 1) (1, 0, 1) at hw
      rw [mem_linkVertices_grid111_iff] at hw
      have hcases : w = (1, 0, 0) ∨ w = (0, 0, 0) ∨ w = (0, 0, 1) ∨ w = (1, 1, 1) :=
        (by decide : ∀ a : GridPoint3D 1 1 1, a ≠ (1, 0, 1) →
          grid111Adj (1, 0, 1) a = true →
          a = (1, 0, 0) ∨ a = (0, 0, 0) ∨ a = (0, 0, 1) ∨ a = (1, 1, 1)) w hw.1 hw.2
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [hinit_101, hinit_100] at hlt; norm_num at hlt
      · rw [hinit_101, hinit_000] at hlt; norm_num at hlt
      · rw [hinit_101, hinit_001] at hlt; norm_num at hlt
      · rw [hinit_101, hinit_111] at hlt; norm_num at hlt
    rw [h1, h2] at hfwd; exact absurd hfwd (by decide)
  have hnt_cp := featureZPipeline_nontrivial_of_init_misclassified K (criticalPointClassifier K)
    g ξ (P := P) hmis_cp
  have hnt_ms := featureZPipeline_nontrivial_of_init_misclassified K (morseSmaleClassifier K e)
    g ξ (P := P) hmis_ms
  have hnt_lo := featureZPipeline_nontrivial_of_init_misclassified K (localOrderClassifier K)
    g ξ (P := P) hmis_lo
  have hnb := grid111_not_bad_010 (L := L₀) (U := U₀) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hfix_cp := featureZPipeline_eq_init_of_not_bad K (criticalPointClassifier K) g ξ (0, 1, 0)
    (P := P) hnb.1
  have hfix_lo := featureZPipeline_eq_init_of_not_bad K (localOrderClassifier K) g ξ (0, 1, 0)
    (P := P) hnb.2.1
  have hfix_ms := featureZPipeline_eq_init_of_not_bad K (morseSmaleClassifier K e) g ξ (0, 1, 0)
    (P := P) hnb.2.2
  have hcardK : Fintype.card (GridPoint3D 1 1 1) = 8 := by decide
  have hcp := criticalPoints_preserved_featureZ K (L := L₀) (U := U₀) g (P := P) (by norm_num)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hms := morseSmaleSegmentation_preserved_featureZ K e (L := L₀) (U := U₀) g (P := P)
    (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hlo := localOrder_preserved_featureZ K (L := L₀) (U := U₀) g (P := P) (by norm_num)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hcomb := combinedFeatures_preserved_featureZ K
    (L := ![isocontourLowerBound iso f, quantileLowerBound quant f])
    (U := ![isocontourUpperBound iso f, quantileUpperBound quant f])
    (C := ![criticalPointClassifier K, morseSmaleClassifier K e, localOrderClassifier K])
    f g (ξ := ξ) (P := P) (by norm_num)
  have hiso_comb := isocontours_preserved_of_isInBounds K iso
    (fun x ↦ hcomb.2.2.1 0 x)
  have hquant_comb := quantiles_preserved_of_isInBounds quant
    (fun x ↦ hcomb.2.2.1 1 x)
  exact ⟨hc, hsc, f3Fn_inj, hg, ⟨h001_type, h001_idx⟩, ⟨h010_type, h010_idx⟩,
    ⟨h011_type, h011_idx⟩, ⟨h000_type, h000_idx⟩, ⟨h111_type, h111_idx⟩,
    hms_cells, ⟨hiso0, hiso1, hquant0⟩,
    ⟨hnt_cp.2.2.1, hnt_cp.2.2.2.1, hcardK ▸ hnt_cp.2.2.2.2⟩,
    ⟨hnt_ms.2.2.1, hnt_ms.2.2.2.1, hcardK ▸ hnt_ms.2.2.2.2⟩,
    ⟨hnt_lo.2.2.1, hnt_lo.2.2.2.1, hcardK ▸ hnt_lo.2.2.2.2⟩,
    ⟨hfix_cp.1.trans hinit_010.1, hfix_cp.2.trans hinit_010.2,
      by rw [hfix_cp.1, hinit_010.1]; norm_num [f, h010]⟩,
    ⟨hfix_ms.1.trans hinit_010.1, hfix_ms.2.trans hinit_010.2,
      by rw [hfix_ms.1, hinit_010.1]; norm_num [f, h010]⟩,
    ⟨hfix_lo.1.trans hinit_010.1, hfix_lo.2.trans hinit_010.2,
      by rw [hfix_lo.1, hinit_010.1]; norm_num [f, h010]⟩,
    ⟨hcp.1, hcp.2.2.1, hcp.2.2.2.2.2⟩, ⟨hms.1, hms.2.2.2.2⟩, ⟨hlo.1, hlo.2.2⟩,
    ⟨hcomb.1, hiso_comb.1, hquant_comb.2.2.2.2,
      fun x ↦ (criticalityTypeOf_eq_of_label_eq K (hcomb.2.2.2 0 x)).symm,
      fun x y ↦ by
        dsimp only [st_comb, L₀, U₀]
        simp only [sameMorseSmaleCell_def,
          backwardTerminal_eq_of_label_eq K e (hcomb.2.2.2 1),
          forwardTerminal_eq_of_label_eq K e (hcomb.2.2.2 1)],
      fun x ↦ (localOrderClassifier_label_eq_iff K f _ x).mp (hcomb.2.2.2 2 x)⟩⟩

end IntendedFeatureWitness

end Papers.arxiv_2610_12371
