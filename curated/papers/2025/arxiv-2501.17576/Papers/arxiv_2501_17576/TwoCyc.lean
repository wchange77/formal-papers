module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Bouyer, B Srivathsan, Vaishnavi
   Vishwanath, "Model-checking real-time systems: revisiting the alternating automaton route",
   arXiv:2501.17576, https://arxiv.org/abs/2501.17576. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17576.Entailment
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pairwise Negative-Cycle Criterion (`lem:2cyc`) and Quadratic Zone Decomposition of `N_r`

This module formalizes valuation-level region equivalence `ValRegionEquiv`, the region distance
graph `regionDistGraph`, Lemma C.6 (`lem:2cyc`, `main.tex:1625-1631`) with its literal
counterexample (`twoCyc_literal_counterexample`) and sharp repair (`twoCyc_iff`), and the exact
quadratic union-of-zones representation of `N_r` (`nonEntailedSet_eq_iUnion_zones`,
`main.tex:1633-1643`).
-/

public section

namespace Papers.arxiv_2501_17576

/-! ### Valuation-Level Region Equivalence and Region Distance Graph `G_{reg(v')}` -/

/-- Valuation-level `M`-region equivalence `v ≃_M v'` on a variable set `V`. -/
@[expose] def ValRegionEquiv {V : Type*} (M : ℕ) (v v' : V → ℝ) : Prop :=
  (∀ x, 0 ≤ v x ∧ 0 ≤ v' x) ∧
  (∀ x, v x ≤ (M : ℝ) ↔ v' x ≤ (M : ℝ)) ∧
  (∀ x, v x ≤ (M : ℝ) → ⌊v x⌋ = ⌊v' x⌋ ∧ (Int.fract (v x) = 0 ↔ Int.fract (v' x) = 0)) ∧
  (∀ x y, v x ≤ (M : ℝ) → v y ≤ (M : ℝ) →
    (Int.fract (v x) ≤ Int.fract (v y) ↔ Int.fract (v' x) ≤ Int.fract (v' y)))

theorem ValRegionEquiv.refl {V : Type*} (M : ℕ) {v : V → ℝ} (hv : ∀ x, 0 ≤ v x) :
    ValRegionEquiv M v v :=
  ⟨fun x ↦ ⟨hv x, hv x⟩, fun _ ↦ Iff.rfl, fun _ _ ↦ ⟨rfl, Iff.rfl⟩, fun _ _ _ _ ↦ Iff.rfl⟩

theorem ValRegionEquiv.symm {V : Type*} {M : ℕ} {v v' : V → ℝ} (h : ValRegionEquiv M v v') :
    ValRegionEquiv M v' v := by
  refine ⟨fun x ↦ ⟨(h.1 x).2, (h.1 x).1⟩, fun x ↦ (h.2.1 x).symm, fun x hx ↦ ?_,
    fun x y hx hy ↦ ?_⟩
  · have hx' := (h.2.1 x).2 hx
    exact ⟨(h.2.2.1 x hx').1.symm, (h.2.2.1 x hx').2.symm⟩
  · exact (h.2.2.2 x y ((h.2.1 x).2 hx) ((h.2.1 y).2 hy)).symm

/-- Distance graph `G_{reg(v')}` characterizing the `M`-region of a non-negative valuation `v'`. -/
noncomputable def regionDistGraph {V : Type*} (M : ℕ) (v' : V → ℝ) : DistGraph V := by
  classical
  let u' : Option V → ℝ := DistGraph.evalVal v'
  refine ⟨fun a b ↦
    if u' a ≤ (M : ℝ) ∧ u' b ≤ (M : ℝ) then
      if Int.fract (u' b) = Int.fract (u' a) then .finite .le (⌊u' b⌋ - ⌊u' a⌋)
      else if Int.fract (u' b) < Int.fract (u' a) then .finite .lt (⌊u' b⌋ - ⌊u' a⌋)
      else .finite .lt (⌊u' b⌋ - ⌊u' a⌋ + 1)
    else if (M : ℝ) < u' a ∧ b = none then
      .finite .lt (-(M : ℤ))
    else .infty⟩

private theorem evalVal_nonneg {V : Type*} {v : V → ℝ} (hv : ∀ x, 0 ≤ v x) (a : Option V) :
    0 ≤ DistGraph.evalVal v a := by
  cases a with
  | none => simp [DistGraph.evalVal_none]
  | some x => simp [DistGraph.evalVal_some, hv x]

/-- Exact semantics of `regionDistGraph M v'`: a valuation `v` satisfies `G_{reg(v')}` iff
`ValRegionEquiv M v v'`. -/
theorem regionDistGraph_sat_iff {V : Type*} (M : ℕ) {v' : V → ℝ} (hv' : ∀ x, 0 ≤ v' x)
    (v : V → ℝ) :
    (regionDistGraph M v').Sat v ↔ ValRegionEquiv M v v' := by
  classical
  rw [DistGraph.sat_iff]
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := by positivity
  constructor
  · intro h
    -- Extract boundedness, floor, zero-fract, and non-negativity for every variable `x`.
    have hpt : ∀ x, 0 ≤ v x ∧ (v x ≤ (M : ℝ) ↔ v' x ≤ (M : ℝ)) ∧
        (v x ≤ (M : ℝ) → ⌊v x⌋ = ⌊v' x⌋ ∧ (Int.fract (v x) = 0 ↔ Int.fract (v' x) = 0)) := by
      intro x
      by_cases hxM : v' x ≤ (M : ℝ)
      · have h0x := h none (some x)
        have hx0 := h (some x) none
        simp only [regionDistGraph, DistGraph.evalVal_none, DistGraph.evalVal_some, hM0, hxM,
          and_self, ↓reduceIte, Int.floor_zero, Int.fract_zero, sub_zero, zero_sub] at h0x hx0
        by_cases hfz : Int.fract (v' x) = 0
        · simp only [hfz, ↓reduceIte, Bound.sat_finite_le, Int.cast_neg] at h0x hx0
          have hvEq : v x = (⌊v' x⌋ : ℝ) := by linarith
          have hv'Eq : v' x = (⌊v' x⌋ : ℝ) := by
            have := Int.floor_add_fract (v' x); linarith
          have hvEqv' : v x = v' x := hvEq.trans hv'Eq.symm
          rw [hvEqv']
          exact ⟨hv' x, Iff.rfl, fun _ ↦ ⟨rfl, Iff.rfl⟩⟩
        · have hfpos : 0 < Int.fract (v' x) :=
            lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hfz)
          have hnotlt : ¬ (Int.fract (v' x) < 0) := not_lt.2 (Int.fract_nonneg _)
          have hne0 : (0 : ℝ) ≠ Int.fract (v' x) := Ne.symm hfz
          simp only [hfz, hnotlt, hne0, hfpos, ↓reduceIte, Bound.sat_finite_lt, Int.cast_add,
            Int.cast_one, Int.cast_neg] at h0x hx0
          have hfl_nn : (0 : ℤ) ≤ ⌊v' x⌋ := Int.floor_nonneg.2 (hv' x)
          have hfl_ltM : ⌊v' x⌋ < (M : ℤ) := by
            have hdec := Int.floor_add_fract (v' x)
            have hlt : (⌊v' x⌋ : ℝ) < (M : ℝ) := by linarith
            exact_mod_cast hlt
          have hfl_leM1 : ⌊v' x⌋ + 1 ≤ (M : ℤ) := Int.add_one_le_iff.2 hfl_ltM
          have hv_pos : 0 ≤ v x := by
            have : (0 : ℝ) ≤ (⌊v' x⌋ : ℝ) := by exact_mod_cast hfl_nn
            linarith
          have hv_leM : v x ≤ (M : ℝ) := by
            have : (⌊v' x⌋ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hfl_leM1
            linarith
          have hv_fl : ⌊v x⌋ = ⌊v' x⌋ := by
            rw [Int.floor_eq_iff]; constructor <;> linarith
          have hv_frne : Int.fract (v x) ≠ 0 := by
            rw [Int.fract, hv_fl]; linarith
          refine ⟨hv_pos, by simp [hv_leM, hxM], fun _ ↦ ⟨hv_fl, by simp [hv_frne, hfz]⟩⟩
      · have hgt : (M : ℝ) < v' x := lt_of_not_ge hxM
        have hx0 := h (some x) none
        simp only [regionDistGraph, DistGraph.evalVal_none, DistGraph.evalVal_some, hxM, false_and,
          hgt, and_self, ↓reduceIte, zero_sub, Bound.sat_finite_lt, Int.cast_neg,
          Int.cast_natCast] at hx0
        have hvgt : (M : ℝ) < v x := by linarith
        refine ⟨by linarith, by simp [not_le.2 hvgt, hxM],
          fun hle ↦ (not_le.2 hvgt hle).elim⟩
    refine ⟨fun x ↦ ⟨(hpt x).1, hv' x⟩, fun x ↦ (hpt x).2.1, fun x hx ↦ (hpt x).2.2 hx, ?_⟩
    intro x y hx hy
    have hx' : v' x ≤ (M : ℝ) := (hpt x).2.1.1 hx
    have hy' : v' y ≤ (M : ℝ) := (hpt y).2.1.1 hy
    have hflx : ⌊v x⌋ = ⌊v' x⌋ := ((hpt x).2.2 hx).1
    have hfly : ⌊v y⌋ = ⌊v' y⌋ := ((hpt y).2.2 hy).1
    have hdx : v x = (⌊v' x⌋ : ℝ) + Int.fract (v x) := by
      rw [← hflx, Int.floor_add_fract]
    have hdy : v y = (⌊v' y⌋ : ℝ) + Int.fract (v y) := by
      rw [← hfly, Int.floor_add_fract]
    have hxy := h (some x) (some y)
    have hyx := h (some y) (some x)
    simp only [regionDistGraph, DistGraph.evalVal_some, hx', hy', and_self, ↓reduceIte] at hxy hyx
    rcases lt_trichotomy (Int.fract (v' x)) (Int.fract (v' y)) with hlt | hEq | hgt
    · have hne1 : Int.fract (v' x) ≠ Int.fract (v' y) := ne_of_lt hlt
      simp only [hne1, hlt, ↓reduceIte, Bound.sat_finite_lt, Int.cast_sub] at hyx
      have hfrlt : Int.fract (v x) < Int.fract (v y) := by linarith
      simp [le_of_lt hlt, le_of_lt hfrlt]
    · simp only [hEq, ↓reduceIte, Bound.sat_finite_le, Int.cast_sub] at hxy hyx
      have hfrEq : Int.fract (v x) = Int.fract (v y) := by linarith
      simp [hEq, hfrEq]
    · have hne1 : Int.fract (v' y) ≠ Int.fract (v' x) := ne_of_lt hgt
      simp only [hne1, hgt, ↓reduceIte, Bound.sat_finite_lt, Int.cast_sub] at hxy
      have hfrgt : Int.fract (v y) < Int.fract (v x) := by linarith
      simp [not_le.2 hgt, not_le.2 hfrgt]
  · intro h a b
    -- Lift `ValRegionEquiv` to `Option V` via `evalVal`.
    have hev_le : ∀ z : Option V, DistGraph.evalVal v z ≤ (M : ℝ) ↔
        DistGraph.evalVal v' z ≤ (M : ℝ) := by
      intro z
      cases z with
      | none => simp [DistGraph.evalVal_none, hM0]
      | some x => simp [DistGraph.evalVal_some, h.2.1 x]
    have hev_fl : ∀ z : Option V, DistGraph.evalVal v' z ≤ (M : ℝ) →
        ⌊DistGraph.evalVal v z⌋ = ⌊DistGraph.evalVal v' z⌋ ∧
        (Int.fract (DistGraph.evalVal v z) = 0 ↔ Int.fract (DistGraph.evalVal v' z) = 0) := by
      intro z hz
      cases z with
      | none => simp [DistGraph.evalVal_none]
      | some x =>
        simp only [DistGraph.evalVal_some] at hz ⊢
        exact h.2.2.1 x ((h.2.1 x).2 hz)
    have hev_ord : ∀ z₁ z₂ : Option V,
        DistGraph.evalVal v' z₁ ≤ (M : ℝ) → DistGraph.evalVal v' z₂ ≤ (M : ℝ) →
        (Int.fract (DistGraph.evalVal v z₁) ≤ Int.fract (DistGraph.evalVal v z₂) ↔
         Int.fract (DistGraph.evalVal v' z₁) ≤ Int.fract (DistGraph.evalVal v' z₂)) := by
      intro z₁ z₂ hz₁ hz₂
      cases z₁ with
      | none =>
        simp only [DistGraph.evalVal_none, Int.fract_zero, Int.fract_nonneg]
      | some x =>
        cases z₂ with
        | none =>
          simp only [DistGraph.evalVal_none, DistGraph.evalVal_some, Int.fract_zero] at hz₁ ⊢
          have hfr := (h.2.2.1 x ((h.2.1 x).2 hz₁)).2
          constructor <;> intro hle
          · exact le_of_eq (hfr.1 (le_antisymm hle (Int.fract_nonneg _)))
          · exact le_of_eq (hfr.2 (le_antisymm hle (Int.fract_nonneg _)))
        | some y =>
          simp only [DistGraph.evalVal_some] at hz₁ hz₂ ⊢
          exact h.2.2.2 x y ((h.2.1 x).2 hz₁) ((h.2.1 y).2 hz₂)
    dsimp only [regionDistGraph]
    split_ifs with hbb hfeq hflt hgt
    · rcases hbb with ⟨ha, hb⟩
      have hfla := (hev_fl a ha).1
      have hflb := (hev_fl b hb).1
      have hord1 := (hev_ord a b ha hb).2 (le_of_eq hfeq.symm)
      have hord2 := (hev_ord b a hb ha).2 (le_of_eq hfeq)
      have hfeq_v : Int.fract (DistGraph.evalVal v b) = Int.fract (DistGraph.evalVal v a) :=
        le_antisymm hord2 hord1
      have hda := Int.floor_add_fract (DistGraph.evalVal v a)
      have hdb := Int.floor_add_fract (DistGraph.evalVal v b)
      simp only [Bound.sat_finite_le, Int.cast_sub]
      rw [hfla] at hda; rw [hflb] at hdb
      linarith
    · rcases hbb with ⟨ha, hb⟩
      have hfla := (hev_fl a ha).1
      have hflb := (hev_fl b hb).1
      have hflt_v : Int.fract (DistGraph.evalVal v b) < Int.fract (DistGraph.evalVal v a) := by
        rw [← not_le]; exact mt (hev_ord a b ha hb).1 (not_le.2 hflt)
      have hda := Int.floor_add_fract (DistGraph.evalVal v a)
      have hdb := Int.floor_add_fract (DistGraph.evalVal v b)
      simp only [Bound.sat_finite_lt, Int.cast_sub]
      rw [hfla] at hda; rw [hflb] at hdb
      linarith
    · rcases hbb with ⟨ha, hb⟩
      have hfla := (hev_fl a ha).1
      have hflb := (hev_fl b hb).1
      have hda := Int.floor_add_fract (DistGraph.evalVal v a)
      have hdb := Int.floor_add_fract (DistGraph.evalVal v b)
      have hf1 : Int.fract (DistGraph.evalVal v b) < 1 := Int.fract_lt_one _
      have hf0 : 0 ≤ Int.fract (DistGraph.evalVal v a) := Int.fract_nonneg _
      simp only [Bound.sat_finite_lt, Int.cast_add, Int.cast_sub, Int.cast_one]
      rw [hfla] at hda; rw [hflb] at hdb
      linarith
    · rcases hgt with ⟨ha, rfl⟩
      have hva : (M : ℝ) < DistGraph.evalVal v a :=
        lt_of_not_ge (mt (hev_le a).1 (not_le.2 ha))
      simp only [DistGraph.evalVal_none, zero_sub, Bound.sat_finite_lt, Int.cast_neg,
        Int.cast_natCast]
      linarith
    · exact Bound.sat_infty _

/-! ### Sharp Repaired Lemma C.6 (`lem:2cyc`, `main.tex:1625-1631`) -/

/-- The sharp repaired pairwise negative-cycle condition for `G_Z ∩ G_{reg(v')}` on canonical
non-empty `G` (`main.tex:1625-1631`):
* `evalVal v' y ≤ M`, and
* either `evalVal v' y' > M` and `(<, -M) + (≤, ⌈evalVal v' y⌉) + G.weight y y' < 0`,
* or `evalVal v' y' ≤ M` and `¬ (G.weight y y').Sat (evalVal v' y' - evalVal v' y)`. -/
def twoCycCond {V : Type*} (M : ℕ) (G : DistGraph V) (v' : V → ℝ) (y y' : Option V) : Prop :=
  DistGraph.evalVal v' y ≤ (M : ℝ) ∧
  (((M : ℝ) < DistGraph.evalVal v' y' ∧
      Bound.finite .lt (-(M : ℤ)) + Bound.finite .le ⌈DistGraph.evalVal v' y⌉ +
        G.weight y y' < 0) ∨
   (DistGraph.evalVal v' y' ≤ (M : ℝ) ∧
      ¬ (G.weight y y').Sat (DistGraph.evalVal v' y' - DistGraph.evalVal v' y)))

/-- Triangle inequality of a canonical distance graph lifted to arbitrary walks. -/
private theorem isCanonical_le_walkWeight {V : Type*} {G : DistGraph V} (hcan : G.IsCanonical)
    (u v : Option V) (ms : List (Option V)) : G.weight u v ≤ G.walkWeight u ms v := by
  rw [DistGraph.isCanonical_iff] at hcan
  induction ms generalizing u with
  | nil => simp [DistGraph.walkWeight_nil]
  | cons x xs ih =>
    rw [DistGraph.walkWeight_cons]
    exact le_trans (hcan.2 u x v) (Bound.add_le_add le_rfl (ih x))

/-- Rotating a real-weighted closed walk preserves its weight. -/
private theorem realWalkWeight_rotate {U : Type*} (W : U → U → WithTop ℝ)
    (u x : U) (pre post : List U) :
    realWalkWeight W u (pre ++ x :: post) u = realWalkWeight W x (post ++ u :: pre) x := by
  rw [realWalkWeight_append W u x u pre post, realWalkWeight_append W x u x post pre, add_comm]

/-- Helper for finite infimum attainment over a nonempty `Fintype`. -/
private theorem finset_inf_attained {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → WithTop ℝ) :
    ∃ i : ι, Finset.univ.inf f = f i := by
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf (s := (Finset.univ : Finset ι)) hne f
  exact ⟨i, hi⟩

/-- **Sharp Repaired Lemma C.6 (`lem:2cyc`, `main.tex:1625-1631`)**:
For any canonical non-empty distance graph `G` over a finite variable set `V` and any non-negative
valuation `v' : V → ℝ`, `G ∩ G_{reg(v')}` has a negative cycle if and only if `twoCycCond M G v'`
holds for some pair `y, y' : Option V`. -/
theorem twoCyc_iff {V : Type*} [Finite V] (M : ℕ) {G : DistGraph V}
    (hcan : G.IsCanonical) (hno : ¬ G.HasNegCycle)
    {v' : V → ℝ} (hv' : ∀ x, 0 ≤ v' x) :
    (G.inter (regionDistGraph M v')).HasNegCycle ↔
      ∃ y y' : Option V, twoCycCond M G v' y y' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [DistGraph.hasNegCycle_iff_semantics_empty]
  -- Reformulate as: `(G ∩ G_{reg(v')}).semantics = ∅ ↔ ∃ y y', twoCycCond M G v' y y'`.
  let u' : Option V → ℝ := DistGraph.evalVal v'
  constructor
  · -- Contrapositive: if `∀ y y', ¬ twoCycCond`, construct `v ∈ ⟦G⟧ ∩ ⟦G_{reg(v')}⟧`!
    contrapose!
    intro hnot
    let B := {y : Option V // u' y ≤ (M : ℝ)}
    let U := {x : V // (M : ℝ) < v' x}
    have hBne : Nonempty B := ⟨⟨none, by simp [u', DistGraph.evalVal_none]⟩⟩
    -- Collect positive slack margins for every strict `(B, B)` edge and every finite `(B, U)` edge.
    let gapBB : B × B → ℝ := fun p ↦
      match G.weight p.1.1 p.2.1 with
      | .finite .lt c => (c : ℝ) - (u' p.2.1 - u' p.1.1)
      | _ => 1
    let gapBU : B × U → ℝ := fun p ↦
      match G.weight p.1.1 (some p.2.1) with
      | .finite _ c => u' p.1.1 + (c : ℝ) - (M : ℝ)
      | .infty => 1
    have hgapBB_pos : ∀ p : B × B, 0 < gapBB p := by
      intro p
      dsimp only [gapBB]
      cases hw : G.weight p.1.1 p.2.1 with
      | infty => norm_num
      | finite s c =>
        cases s with
        | le => norm_num
        | lt =>
          have hns := hnot p.1.1 p.2.1
          have hsat : (G.weight p.1.1 p.2.1).Sat (u' p.2.1 - u' p.1.1) := by
            by_contra hnsat
            exact hns ⟨p.1.2, Or.inr ⟨p.2.2, hnsat⟩⟩
          rw [hw, Bound.sat_finite_lt] at hsat
          linarith
    have hgapBU_pos : ∀ p : B × U, 0 < gapBU p := by
      intro p
      dsimp only [gapBU]
      cases hw : G.weight p.1.1 (some p.2.1) with
      | infty => norm_num
      | finite s c =>
        have hns := hnot p.1.1 (some p.2.1)
        have hgt : (M : ℝ) < u' (some p.2.1) := by simpa [u', DistGraph.evalVal_some] using p.2.2
        have hnotlt : ¬ (Bound.finite .lt (-(M : ℤ)) + Bound.finite .le ⌈u' p.1.1⌉ +
            Bound.finite s c < 0) := by
          intro hlt
          exact hns ⟨p.1.2, Or.inl ⟨hgt, by rw [hw]; exact hlt⟩⟩
        rw [Bound.finite_add_finite, Strictness.lt_add, Bound.finite_add_finite,
          Strictness.lt_add, Bound.zero_eq, Bound.finite_lt_finite_iff] at hnotlt
        have hge1 : (1 : ℤ) ≤ -(M : ℤ) + ⌈u' p.1.1⌉ + c := by
          have : ¬ (-(M : ℤ) + ⌈u' p.1.1⌉ + c ≤ 0) := by
            intro hle
            rcases lt_or_eq_of_le hle with hlt | hEq
            · exact hnotlt (Or.inl hlt)
            · exact hnotlt (Or.inr ⟨hEq, by simp [Strictness.toNat_lt, Strictness.toNat_le]⟩)
          omega
        have hge1r : (1 : ℝ) ≤ -(M : ℝ) + (⌈u' p.1.1⌉ : ℝ) + (c : ℝ) := by exact_mod_cast hge1
        have hceil : (⌈u' p.1.1⌉ : ℝ) < u' p.1.1 + 1 := Int.ceil_lt_add_one (u' p.1.1)
        linarith
    let S_pos : Finset ℝ :=
      insert 1 ((Finset.univ.image gapBB) ∪ (Finset.univ.image gapBU))
    have hS_ne : S_pos.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    let δ : ℝ := S_pos.min' hS_ne
    have hδ_pos : 0 < δ := by
      have hmem : δ ∈ S_pos := Finset.min'_mem S_pos hS_ne
      simp only [S_pos, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hmem
      rcases hmem with h1 | ⟨p, hp⟩ | ⟨p, hp⟩
      · rw [h1]; norm_num
      · rw [← hp]; exact hgapBB_pos p
      · rw [← hp]; exact hgapBU_pos p
    have hδ_le1 : δ ≤ 1 := Finset.min'_le S_pos 1 (Finset.mem_insert_self _ _)
    have hδ_leBB : ∀ p : B × B, δ ≤ gapBB p := fun p ↦
      Finset.min'_le S_pos _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))))
    have hδ_leBU : ∀ p : B × U, δ ≤ gapBU p := fun p ↦
      Finset.min'_le S_pos _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))))
    let N : ℕ := Fintype.card U + 3
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let ε : ℝ := δ / (N : ℝ)
    have hε_pos : 0 < ε := div_pos hδ_pos hN_pos
    have hε_nn : 0 ≤ ε := le_of_lt hε_pos
    have hNε : (N : ℝ) * ε = δ := mul_div_cancel₀ δ (ne_of_gt hN_pos)
    -- Build the real-weighted potential graph `W` on `Option U`.
    let W : Option U → Option U → WithTop ℝ := fun a b ↦
      match a, b with
      | none, none => WithTop.some 0
      | some x₁, some x₂ => (G.weight (some x₁.1) (some x₂.1)).toRealWithEps ε
      | none, some x =>
          Finset.univ.inf fun y : B ↦
            WithTop.some (u' y.1) + (G.weight y.1 (some x.1)).toRealWithEps ε
      | some x, none =>
          min (WithTop.some (-(M : ℝ) - ε))
            (Finset.univ.inf fun y : B ↦
              WithTop.some (-u' y.1) + (G.weight (some x.1) y.1).toRealWithEps ε)
    -- Prove `W` has no negative simple cycle.
    have hW_simple : ∀ (a : Option U) (ms : List (Option U)),
        (a :: ms).Nodup → (0 : WithTop ℝ) ≤ realWalkWeight W a ms a := by
      intro a ms hnd
      by_cases hnone : none ∈ a :: ms
      · -- Rotate the simple cycle so it starts and ends at `none`.
        have hrot : ∃ xs : List U, xs.Nodup ∧
            realWalkWeight W a ms a = realWalkWeight W none (xs.map some) none := by
          rcases List.mem_cons.1 hnone with rfl | hmem
          · have hnotin : none ∉ ms := (List.nodup_cons.1 hnd).1
            have hxs : ∃ xs : List U, xs.map some = ms := by
              clear hnd hnone
              induction ms with
              | nil => exact ⟨[], rfl⟩
              | cons z zs ih =>
                have hz : z ≠ none := fun h ↦ hnotin (List.mem_cons.2 (Or.inl h.symm))
                have hzs : none ∉ zs := fun h ↦ hnotin (List.mem_cons.2 (Or.inr h))
                cases z with
                | none => exact (hz rfl).elim
                | some x =>
                  obtain ⟨xs, hxs⟩ := ih hzs
                  exact ⟨x :: xs, by simp [hxs]⟩
            rcases hxs with ⟨xs, hxs⟩
            have hxs_nd : xs.Nodup := by
              have hms_nd : ms.Nodup := (List.nodup_cons.1 hnd).2
              rw [← hxs] at hms_nd
              exact hms_nd.of_map some
            exact ⟨xs, hxs_nd, by rw [hxs]⟩
          · obtain ⟨pre, post, hmsEq⟩ := List.append_of_mem hmem
            subst hmsEq
            have hrotEq := realWalkWeight_rotate W a none pre post
            have hnd' : (none :: (post ++ a :: pre)).Nodup := by
              have hperm : (a :: (pre ++ none :: post)).Perm (none :: (post ++ a :: pre)) := by
                have h1 : (a :: (pre ++ none :: post)).Perm (pre ++ a :: none :: post) :=
                  List.perm_middle.symm
                have h2 : (pre ++ a :: none :: post).Perm (none :: post ++ pre ++ [a]) := by
                  have h2a : (pre ++ [a] ++ (none :: post)).Perm (none :: post ++ (pre ++ [a])) :=
                    List.perm_append_comm
                  simpa [List.append_assoc] using h2a
                have h3 : (none :: post ++ pre ++ [a]).Perm (none :: (post ++ a :: pre)) := by
                  apply List.Perm.cons
                  have h4 : (post ++ pre ++ [a]).Perm (post ++ (a :: pre)) := by
                    rw [List.append_assoc]
                    exact List.Perm.append_left post (by simp)
                  exact h4
                exact h1.trans (h2.trans h3)
              exact hperm.nodup_iff.1 hnd
            have hnotin : none ∉ post ++ a :: pre := (List.nodup_cons.1 hnd').1
            have hxs : ∃ xs : List U, xs.map some = post ++ a :: pre := by
              generalize hL : post ++ a :: pre = L at hnotin
              clear hnd hnd' hrotEq hL
              induction L with
              | nil => exact ⟨[], rfl⟩
              | cons z zs ih =>
                have hz : z ≠ none := fun h ↦ hnotin (List.mem_cons.2 (Or.inl h.symm))
                have hzs : none ∉ zs := fun h ↦ hnotin (List.mem_cons.2 (Or.inr h))
                cases z with
                | none => exact (hz rfl).elim
                | some x =>
                  obtain ⟨xs, hxs⟩ := ih hzs
                  exact ⟨x :: xs, by simp [hxs]⟩
            rcases hxs with ⟨xs, hxs⟩
            have hxs_nd : xs.Nodup := by
              have hms_nd : (post ++ a :: pre).Nodup := (List.nodup_cons.1 hnd').2
              rw [← hxs] at hms_nd
              exact hms_nd.of_map some
            exact ⟨xs, hxs_nd, by rw [hrotEq, hxs]⟩
        rcases hrot with ⟨xs, hxs_nd, hEq⟩
        rw [hEq]
        cases xs with
        | nil =>
          simp only [List.map_nil, realWalkWeight_nil, W]
          exact le_rfl
        | cons x₁ rest =>
          -- Split `x₁ :: rest` into `init ++ [x_k]`.
          have hlen_le : (x₁ :: rest).length ≤ Fintype.card U := hxs_nd.length_le_card
          have hrev : ∃ (mid : List U) (xk : U), x₁ :: rest = mid ++ [xk] ∧
              mid.length + 1 = (x₁ :: rest).length := by
            cases hr : (x₁ :: rest).reverse with
            | nil => simp at hr
            | cons xk midRev =>
              refine ⟨midRev.reverse, xk, ?_, ?_⟩
              · have := congrArg List.reverse hr; simpa using this
              · have h1 := congrArg List.length hr
                simp only [List.length_reverse, List.length_cons] at h1 ⊢
                omega
          -- Rewrite `realWalkWeight W none ((x₁ :: rest).map some) none`.
          have hchain : ∀ (u₁ : U) (zs : List U),
              realWalkWeight W (some u₁) (zs.map some) none =
                match zs.reverse with
                | [] => W (some u₁) none
                | xk :: _ =>
                    realWalkWeight (fun p q ↦ (G.weight p q).toRealWithEps ε)
                      (some u₁.1) (zs.dropLast.map fun z ↦ some z.1) (some xk.1) +
                      W (some xk) none := by
            intro u₁ zs
            induction zs generalizing u₁ with
            | nil => simp [realWalkWeight_nil]
            | cons z zs' ih =>
              cases zs' with
              | nil =>
                simp only [List.map_cons, List.map_nil, realWalkWeight_cons, realWalkWeight_nil,
                  List.reverse_cons, List.reverse_nil, List.nil_append, List.dropLast_singleton,
                  W]
              | cons z₂ zs'' =>
                specialize ih z
                simp only [List.map_cons, realWalkWeight_cons] at ih ⊢
                have hrev_ne : (z :: z₂ :: zs'').reverse =
                    (z₂ :: zs'').reverse ++ [z] := by simp
                cases hrev2 : (z₂ :: zs'').reverse with
                | nil => simp at hrev2
                | cons xk midRev =>
                  rw [hrev2] at ih
                  have hrev1 : (z :: z₂ :: zs'').reverse = xk :: (midRev ++ [z]) := by
                    rw [hrev_ne, hrev2]; rfl
                  rw [hrev1]
                  simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.map_cons,
                    realWalkWeight_cons, W]
                  rw [ih, add_assoc]
          -- Obtain attaining `y ∈ B` for `W none (some x₁)`.
          obtain ⟨y, hy⟩ := finset_inf_attained (fun y : B ↦
            WithTop.some (u' y.1) + (G.weight y.1 (some x₁.1)).toRealWithEps ε)
          have hW_in : W none (some x₁) =
              WithTop.some (u' y.1) + (G.weight y.1 (some x₁.1)).toRealWithEps ε := hy
          -- Set `(midV, xk)` uniformly for both `rest = []` and `rest ≠ []`.
          have hwalk_form : ∃ (midV : List (Option V)) (xk : U),
              midV.length + 1 ≤ Fintype.card U ∧
              realWalkWeight W none ((x₁ :: rest).map some) none =
                WithTop.some (u' y.1) +
                realWalkWeight (fun p q ↦ (G.weight p q).toRealWithEps ε) y.1 midV (some xk.1) +
                W (some xk) none := by
            cases hrr : rest.reverse with
            | nil =>
              have hrest : rest = [] := List.reverse_eq_nil_iff.1 hrr
              subst hrest
              refine ⟨[], x₁, by simp at hlen_le ⊢; omega, ?_⟩
              simp only [List.map_cons, List.map_nil, realWalkWeight_cons, realWalkWeight_nil,
                hW_in]
            | cons xk midRev =>
              refine ⟨some x₁.1 :: (rest.dropLast.map fun z ↦ some z.1), xk, ?_, ?_⟩
              · simp only [List.length_cons, List.length_map, List.length_dropLast,
                  List.length_cons] at hlen_le ⊢
                have hpos : 0 < rest.length := by
                  have := congrArg List.length hrr
                  simp only [List.length_reverse, List.length_cons] at this; omega
                omega
              · rw [List.map_cons, realWalkWeight_cons, hchain x₁ rest, hrr, hW_in,
                  realWalkWeight_cons]
                dsimp only
                ac_rfl
          rcases hwalk_form with ⟨midV, xk, hmid_len, hwf⟩
          -- Now inspect `W (some xk) none`: either `-M - ε` (Subcase B2) or `y' ∈ B` (Subcase B1).
          obtain ⟨y', hy'⟩ := finset_inf_attained (fun y' : B ↦
            WithTop.some (-u' y'.1) + (G.weight (some xk.1) y'.1).toRealWithEps ε)
          have hW_out : W (some xk) none = WithTop.some (-(M : ℝ) - ε) ∨
              W (some xk) none =
                WithTop.some (-u' y'.1) + (G.weight (some xk.1) y'.1).toRealWithEps ε := by
            dsimp only [W]
            rw [hy']
            rcases le_total (WithTop.some (-(M : ℝ) - ε))
                (WithTop.some (-u' y'.1) + (G.weight (some xk.1) y'.1).toRealWithEps ε) with h | h
            · exact Or.inl (min_eq_left h)
            · exact Or.inr (min_eq_right h)
          rw [hwf]
          rcases hW_out with hB2 | hB1
          · -- Subcase B2: `W (some xk) none = -(M + ε)`.
            rw [hB2]
            have hgeG := DistGraph.realWalkWeight_toRealWithEps_ge G hε_nn y.1 (some xk.1) midV
            have hcan_le := isCanonical_le_walkWeight hcan y.1 (some xk.1) midV
            cases hgw : G.walkWeight y.1 midV (some xk.1) with
            | infty =>
              rw [hgw] at hgeG; rw [hgeG]; simp
            | finite s c =>
              rw [hgw] at hgeG hcan_le
              have hGfin : ∃ s₀ c₀, G.weight y.1 (some xk.1) = .finite s₀ c₀ ∧ (c₀ : ℤ) ≤ c := by
                cases hwy : G.weight y.1 (some xk.1) with
                | infty =>
                  rw [hwy] at hcan_le; exact (Bound.not_infty_le_finite _ _ hcan_le).elim
                | finite s₀ c₀ =>
                  rw [hwy, Bound.finite_le_finite_iff] at hcan_le
                  rcases hcan_le with hlt | ⟨rfl, _⟩
                  · exact ⟨s₀, c₀, rfl, le_of_lt hlt⟩
                  · exact ⟨s₀, c₀, rfl, le_rfl⟩
              rcases hGfin with ⟨s₀, c₀, hwy, hc0le⟩
              have hgap : δ ≤ u' y.1 + (c₀ : ℝ) - (M : ℝ) := by
                have := hδ_leBU (y, xk); dsimp only [gapBU] at this; rwa [hwy] at this
              have hc0ler : (c₀ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc0le
              cases s with
              | le =>
                rw [hgeG]
                change (WithTop.some (0 : ℝ)) ≤ WithTop.some (u' y.1 + (c : ℝ) + (-(M : ℝ) - ε))
                rw [WithTop.coe_le_coe]
                have hε_le_δ : ε ≤ δ := by
                  have h1 : (1 : ℝ) ≤ (N : ℝ) := by
                    exact_mod_cast (show 1 ≤ N by omega)
                  have := mul_le_mul_of_nonneg_right h1 hε_nn
                  linarith
                linarith
              | lt =>
                rcases hgeG with ⟨r, hr, hrge⟩
                rw [hr]
                change (WithTop.some (0 : ℝ)) ≤ WithTop.some (u' y.1 + r + (-(M : ℝ) - ε))
                rw [WithTop.coe_le_coe]
                have hlenN : ((midV.length + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
                  exact_mod_cast (show midV.length + 1 + 1 ≤ N by omega)
                have hmul : (((midV.length + 1 : ℕ) : ℝ) + 1) * ε ≤ δ := by
                  have := mul_le_mul_of_nonneg_right hlenN hε_nn
                  linarith
                linarith
          · -- Subcase B1: `W (some xk) none = -u' y' + G.weight (some xk) y'`.
            rw [hB1]
            let midFull : List (Option V) := midV ++ [some xk.1]
            have hwalkFull :
                realWalkWeight (fun p q ↦ (G.weight p q).toRealWithEps ε) y.1 midV (some xk.1) +
                (G.weight (some xk.1) y'.1).toRealWithEps ε =
                realWalkWeight (fun p q ↦ (G.weight p q).toRealWithEps ε) y.1 midFull y'.1 := by
              simpa [midFull, realWalkWeight_nil] using
                (realWalkWeight_append (fun p q ↦ (G.weight p q).toRealWithEps ε)
                  y.1 (some xk.1) y'.1 midV []).symm
            have hrearr :
                WithTop.some (u' y.1) +
                  realWalkWeight (fun p q ↦ (G.weight p q).toRealWithEps ε) y.1 midV (some xk.1) +
                  (WithTop.some (-u' y'.1) + (G.weight (some xk.1) y'.1).toRealWithEps ε) =
                WithTop.some (u' y.1 - u' y'.1) +
                  realWalkWeight (fun p q ↦ (G.weight p q).toRealWithEps ε) y.1 midFull y'.1 := by
              rw [← hwalkFull]
              have hsub : WithTop.some (u' y.1) + WithTop.some (-u' y'.1) =
                  WithTop.some (u' y.1 - u' y'.1) := by
                change WithTop.some (u' y.1 + -u' y'.1) = _; ring_nf
              calc WithTop.some (u' y.1) +
                    realWalkWeight (fun p q ↦ (G.weight p q).toRealWithEps ε) y.1 midV (some xk.1) +
                    (WithTop.some (-u' y'.1) + (G.weight (some xk.1) y'.1).toRealWithEps ε)
                  = (WithTop.some (u' y.1) + WithTop.some (-u' y'.1)) +
                    (realWalkWeight (fun p q ↦ (G.weight p q).toRealWithEps ε)
                      y.1 midV (some xk.1) +
                     (G.weight (some xk.1) y'.1).toRealWithEps ε) := by ac_rfl
                _ = _ := by rw [hsub]
            rw [hrearr]
            have hgeG := DistGraph.realWalkWeight_toRealWithEps_ge G hε_nn y.1 y'.1 midFull
            have hcan_le := isCanonical_le_walkWeight hcan y.1 y'.1 midFull
            have hsatBB : (G.weight y.1 y'.1).Sat (u' y'.1 - u' y.1) := by
              by_contra hnsat
              exact hnot y.1 y'.1 ⟨y.2, Or.inr ⟨y'.2, hnsat⟩⟩
            cases hgw : G.walkWeight y.1 midFull y'.1 with
            | infty =>
              rw [hgw] at hgeG; rw [hgeG]; simp
            | finite s c =>
              rw [hgw] at hgeG hcan_le
              cases s with
              | le =>
                rw [hgeG]
                have hsatC : (Bound.finite .le c).Sat (u' y'.1 - u' y.1) :=
                  Bound.sat_mono hcan_le hsatBB
                rw [Bound.sat_finite_le] at hsatC
                change (WithTop.some (0 : ℝ)) ≤ WithTop.some ((u' y.1 - u' y'.1) + (c : ℝ))
                rw [WithTop.coe_le_coe]
                linarith
              | lt =>
                rcases hgeG with ⟨r, hr, hrge⟩
                rw [hr]
                change (WithTop.some (0 : ℝ)) ≤ WithTop.some ((u' y.1 - u' y'.1) + r)
                rw [WithTop.coe_le_coe]
                have hlenN : ((midFull.length + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
                  have hml : midFull.length = midV.length + 1 := by simp [midFull]
                  exact_mod_cast (show midFull.length + 1 ≤ N by omega)
                have hmul : ((midFull.length + 1 : ℕ) : ℝ) * ε ≤ δ := by
                  have := mul_le_mul_of_nonneg_right hlenN hε_nn
                  linarith
                -- Bound `(c : ℝ) - (u' y' - u' y) ≥ δ` using `G.weight y y' ≤ .finite .lt c`.
                have hmargin : δ ≤ (c : ℝ) - (u' y'.1 - u' y.1) := by
                  cases hwy : G.weight y.1 y'.1 with
                  | infty =>
                    rw [hwy] at hcan_le; exact (Bound.not_infty_le_finite _ _ hcan_le).elim
                  | finite s₀ c₀ =>
                    rw [hwy] at hcan_le hsatBB
                    rw [Bound.finite_le_finite_iff] at hcan_le
                    cases s₀ with
                    | le =>
                      rw [Bound.sat_finite_le] at hsatBB
                      have hlt : c₀ < c := by
                        rcases hcan_le with hlt | ⟨_, hle⟩
                        · exact hlt
                        · simp [Strictness.toNat_le, Strictness.toNat_lt] at hle
                      have h1 : (c₀ : ℝ) + 1 ≤ (c : ℝ) := by
                        exact_mod_cast (Int.add_one_le_iff.2 hlt)
                      linarith
                    | lt =>
                      have hle : c₀ ≤ c := by
                        rcases hcan_le with hlt | ⟨rfl, _⟩
                        · exact le_of_lt hlt
                        · exact le_rfl
                      have hler : (c₀ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle
                      have hgb := hδ_leBB (y, y')
                      dsimp only [gapBB] at hgb
                      rw [hwy] at hgb
                      linarith
                linarith
      · -- Cycle avoids `none`: every vertex is `some x` with `x : U`.
        have haU : ∃ x₀ : U, a = some x₀ := by
          cases a with
          | none => exact (hnone (List.mem_cons_self)).elim
          | some x₀ => exact ⟨x₀, rfl⟩
        rcases haU with ⟨x₀, rfl⟩
        have hnotin : none ∉ ms := fun h ↦ hnone (List.mem_cons_of_mem _ h)
        have hxs : ∃ xs : List U, xs.map some = ms := by
          clear hnd hnone
          induction ms with
          | nil => exact ⟨[], rfl⟩
          | cons z zs ih =>
            have hz : z ≠ none := fun h ↦ hnotin (List.mem_cons.2 (Or.inl h.symm))
            have hzs : none ∉ zs := fun h ↦ hnotin (List.mem_cons.2 (Or.inr h))
            cases z with
            | none => exact (hz rfl).elim
            | some x =>
              obtain ⟨xs, hxs⟩ := ih hzs
              exact ⟨x :: xs, by simp [hxs]⟩
        rcases hxs with ⟨xs, rfl⟩
        have hxs_nd : (x₀ :: xs).Nodup := by
          have : ((x₀ :: xs).map some).Nodup := by simpa using hnd
          exact this.of_map some
        have hlen_le : (x₀ :: xs).length ≤ Fintype.card U := hxs_nd.length_le_card
        have hEqW_gen : ∀ (u₀ v₀ : U) (zs : List U),
            realWalkWeight W (some u₀) (zs.map some) (some v₀) =
            realWalkWeight (fun p q ↦ (G.weight p q).toRealWithEps ε)
              (some u₀.1) (zs.map fun z ↦ some z.1) (some v₀.1) := by
          intro u₀ v₀ zs
          induction zs generalizing u₀ with
          | nil => simp [realWalkWeight_nil, W]
          | cons z zs' ih =>
            simp only [List.map_cons, realWalkWeight_cons, W]
            congr 1
            exact ih z
        rw [hEqW_gen x₀ x₀ xs]
        have hgeG := DistGraph.realWalkWeight_toRealWithEps_ge G hε_nn
          (some x₀.1) (some x₀.1) (xs.map fun z ↦ some z.1)
        have hnn_walk : 0 ≤ G.walkWeight (some x₀.1) (xs.map fun z ↦ some z.1) (some x₀.1) := by
          by_contra hlt
          exact hno ((DistGraph.hasNegCycle_iff G).2
            ⟨some x₀.1, xs.map fun z ↦ some z.1, lt_of_not_ge hlt⟩)
        cases hgw : G.walkWeight (some x₀.1) (xs.map fun z ↦ some z.1) (some x₀.1) with
        | infty => rw [hgw] at hgeG; rw [hgeG]; exact le_top
        | finite s c =>
          rw [hgw] at hgeG hnn_walk
          rw [Bound.zero_eq, Bound.finite_le_finite_iff] at hnn_walk
          cases s with
          | le =>
            rw [hgeG]
            have hc0 : (0 : ℤ) ≤ c := by
              rcases hnn_walk with hlt | ⟨rfl, _⟩
              · exact le_of_lt hlt
              · exact le_rfl
            have hc0r : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc0
            exact WithTop.coe_le_coe.2 hc0r
          | lt =>
            rcases hgeG with ⟨r, hr, hrge⟩
            rw [hr]
            have hc1 : (1 : ℤ) ≤ c := by
              rcases hnn_walk with hlt | ⟨_, hle⟩
              · exact Int.add_one_le_iff.2 hlt
              · simp [Strictness.toNat_le, Strictness.toNat_lt] at hle
            have hc1r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
            have hlenN : (((xs.map fun z : U ↦ some z.1).length + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
              simp only [List.length_map, List.length_cons] at hlen_le ⊢
              exact_mod_cast (show xs.length + 1 ≤ N by omega)
            have hmul : (((xs.map fun z : U ↦ some z.1).length + 1 : ℕ) : ℝ) * ε ≤ δ := by
              have := mul_le_mul_of_nonneg_right hlenN hε_nn
              linarith
            exact WithTop.coe_le_coe.2 (by linarith)
    -- Apply Bellman–Ford potential theorem normalized at `none`!
    obtain ⟨φ, hφ0, hφ⟩ := exists_potential_zero_at none W hW_simple
    let v : V → ℝ := fun x ↦ if hx : (M : ℝ) < v' x then φ (some ⟨x, hx⟩) else v' x
    have hv_gt : ∀ x : U, (M : ℝ) < v x.1 := by
      intro x
      have hvx : v x.1 = φ (some x) := by simp [v, x.2]
      have hle : W (some x) none ≤ WithTop.some (-(M : ℝ) - ε) := min_le_left _ _
      cases hwx : W (some x) none with
      | top => rw [hwx] at hle; exact (not_le_of_gt (WithTop.coe_lt_top _) hle).elim
      | coe r =>
        rw [hwx, WithTop.coe_le_coe] at hle
        have hpot := hφ (some x) none r hwx
        rw [hφ0] at hpot
        linarith
    have hv_reg : ValRegionEquiv M v v' := by
      refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x y hx hy ↦ ?_⟩
      · by_cases hgt : (M : ℝ) < v' x
        · have := hv_gt ⟨x, hgt⟩; exact ⟨by linarith, hv' x⟩
        · simp [v, hgt, hv' x]
      · by_cases hgt : (M : ℝ) < v' x
        · have := hv_gt ⟨x, hgt⟩; simp [not_le.2 hgt, not_le.2 this]
        · simp [v, hgt]
      · have hnot : ¬ (M : ℝ) < v' x := by
          intro hgt; exact not_le.2 (hv_gt ⟨x, hgt⟩) hx
        simp [v, hnot]
      · have hnotx : ¬ (M : ℝ) < v' x := by
          intro hgt; exact not_le.2 (hv_gt ⟨x, hgt⟩) hx
        have hnoty : ¬ (M : ℝ) < v' y := by
          intro hgt; exact not_le.2 (hv_gt ⟨y, hgt⟩) hy
        simp [v, hnotx, hnoty]
    have hv_G : G.Sat v := by
      rw [DistGraph.sat_iff]
      have hevB : ∀ y : B, DistGraph.evalVal v y.1 = u' y.1 := by
        intro y
        cases hy : y.1 with
        | none => simp [u', DistGraph.evalVal_none]
        | some x =>
          have hle : v' x ≤ (M : ℝ) := by simpa [u', hy, DistGraph.evalVal_some] using y.2
          simp [u', v, not_lt.2 hle, DistGraph.evalVal_some]
      intro a b
      by_cases ha : u' a ≤ (M : ℝ) <;> by_cases hb : u' b ≤ (M : ℝ)
      · let y₁ : B := ⟨a, ha⟩
        let y₂ : B := ⟨b, hb⟩
        rw [hevB y₁, hevB y₂]
        by_contra hnsat
        exact hnot a b ⟨ha, Or.inr ⟨hb, hnsat⟩⟩
      · have hbgt : (M : ℝ) < u' b := lt_of_not_ge hb
        cases b with
        | none =>
          simp only [u', DistGraph.evalVal_none] at hbgt
          linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
        | some xb =>
          have hxb : (M : ℝ) < v' xb := by simpa [u', DistGraph.evalVal_some] using hbgt
          let y₁ : B := ⟨a, ha⟩
          let x₂ : U := ⟨xb, hxb⟩
          rw [hevB y₁, DistGraph.evalVal_some]
          have hvx : v xb = φ (some x₂) := by simp [v, hxb, x₂]
          rw [hvx]
          cases hw : G.weight a (some xb) with
          | infty => exact Bound.sat_infty _
          | finite s c =>
            have hleW : W none (some x₂) ≤
                WithTop.some (u' y₁.1) + (G.weight y₁.1 (some x₂.1)).toRealWithEps ε :=
              Finset.inf_le (Finset.mem_univ y₁)
            cases hwn : W none (some x₂) with
            | top =>
              rw [hwn] at hleW
              have hfin : (G.weight y₁.1 (some x₂.1)).toRealWithEps ε ≠ ⊤ := by
                dsimp only [y₁, x₂]
                rw [hw]
                cases s <;> simp
              cases hge : (G.weight y₁.1 (some x₂.1)).toRealWithEps ε with
              | top => exact (hfin hge).elim
              | coe r₀ =>
                rw [hge] at hleW
                exact (not_le_of_gt (WithTop.coe_lt_top (u' y₁.1 + r₀)) hleW).elim
            | coe r =>
              rw [hwn] at hleW
              have hpot := hφ none (some x₂) r hwn
              rw [hφ0, sub_zero] at hpot
              cases s with
              | le =>
                rw [hw, Bound.toRealWithEps_finite_le] at hleW
                have hleR : r ≤ u' y₁.1 + (c : ℝ) := WithTop.coe_le_coe.1 hleW
                rw [Bound.sat_finite_le]; linarith
              | lt =>
                rw [hw, Bound.toRealWithEps_finite_lt] at hleW
                have hleR : r ≤ u' y₁.1 + ((c : ℝ) - ε) := WithTop.coe_le_coe.1 hleW
                rw [Bound.sat_finite_lt]; linarith
      · have hagt : (M : ℝ) < u' a := lt_of_not_ge ha
        cases a with
        | none =>
          simp only [u', DistGraph.evalVal_none] at hagt
          linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
        | some xa =>
          have hxa : (M : ℝ) < v' xa := by simpa [u', DistGraph.evalVal_some] using hagt
          let x₁ : U := ⟨xa, hxa⟩
          let y₂ : B := ⟨b, hb⟩
          rw [hevB y₂, DistGraph.evalVal_some]
          have hvx : v xa = φ (some x₁) := by simp [v, hxa, x₁]
          rw [hvx]
          cases hw : G.weight (some xa) b with
          | infty => exact Bound.sat_infty _
          | finite s c =>
            have hleW : W (some x₁) none ≤
                WithTop.some (-u' y₂.1) + (G.weight (some x₁.1) y₂.1).toRealWithEps ε :=
              le_trans (min_le_right _ _) (Finset.inf_le (Finset.mem_univ y₂))
            cases hwn : W (some x₁) none with
            | top =>
              rw [hwn] at hleW
              have hfin : (G.weight (some x₁.1) y₂.1).toRealWithEps ε ≠ ⊤ := by
                dsimp only [x₁, y₂]
                rw [hw]
                cases s <;> simp
              cases hge : (G.weight (some x₁.1) y₂.1).toRealWithEps ε with
              | top => exact (hfin hge).elim
              | coe r₀ =>
                rw [hge] at hleW
                exact (not_le_of_gt (WithTop.coe_lt_top (-u' y₂.1 + r₀)) hleW).elim
            | coe r =>
              rw [hwn] at hleW
              have hpot := hφ (some x₁) none r hwn
              rw [hφ0, zero_sub] at hpot
              cases s with
              | le =>
                rw [hw, Bound.toRealWithEps_finite_le] at hleW
                have hleR : r ≤ -u' y₂.1 + (c : ℝ) := WithTop.coe_le_coe.1 hleW
                rw [Bound.sat_finite_le]; linarith
              | lt =>
                rw [hw, Bound.toRealWithEps_finite_lt] at hleW
                have hleR : r ≤ -u' y₂.1 + ((c : ℝ) - ε) := WithTop.coe_le_coe.1 hleW
                rw [Bound.sat_finite_lt]; linarith
      · have hagt : (M : ℝ) < u' a := lt_of_not_ge ha
        have hbgt : (M : ℝ) < u' b := lt_of_not_ge hb
        cases a with
        | none =>
          simp only [u', DistGraph.evalVal_none] at hagt
          linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
        | some xa =>
          cases b with
          | none =>
            simp only [u', DistGraph.evalVal_none] at hbgt
            linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
          | some xb =>
            have hxa : (M : ℝ) < v' xa := by simpa [u', DistGraph.evalVal_some] using hagt
            have hxb : (M : ℝ) < v' xb := by simpa [u', DistGraph.evalVal_some] using hbgt
            let x₁ : U := ⟨xa, hxa⟩
            let x₂ : U := ⟨xb, hxb⟩
            simp only [DistGraph.evalVal_some]
            have hv1 : v xa = φ (some x₁) := by simp [v, hxa, x₁]
            have hv2 : v xb = φ (some x₂) := by simp [v, hxb, x₂]
            rw [hv1, hv2]
            cases hw : G.weight (some xa) (some xb) with
            | infty => exact Bound.sat_infty _
            | finite s c =>
              cases s with
              | le =>
                have hpot := hφ (some x₁) (some x₂) (c : ℝ)
                  (by simp [W, x₁, x₂, hw])
                rw [Bound.sat_finite_le]; exact hpot
              | lt =>
                have hpot := hφ (some x₁) (some x₂) ((c : ℝ) - ε)
                  (by simp [W, x₁, x₂, hw])
                rw [Bound.sat_finite_lt]; linarith
    refine ⟨v, (DistGraph.mem_semantics_iff _ _).2 ?_⟩
    rw [DistGraph.inter_sat_iff, regionDistGraph_sat_iff M hv']
    exact ⟨hv_G, hv_reg⟩
  · -- Direction `←`: if `twoCycCond M G v' y y'` holds, show `⟦G ∩ G_{reg(v')}⟧ = ∅`!
    rintro ⟨y, y', hyM, hcase⟩
    apply Set.eq_empty_iff_forall_notMem.2
    intro v hv
    rw [DistGraph.mem_semantics_iff, DistGraph.inter_sat_iff,
      regionDistGraph_sat_iff M hv'] at hv
    rcases hv with ⟨hGv, hreg⟩
    have hv_e := (DistGraph.sat_iff G v).1 hGv y y'
    rcases hcase with ⟨hy'gt, hneg⟩ | ⟨hy'le, hnsat⟩
    · -- Branch 1: `evalVal v' y' > M`.
      have hv_y_le : DistGraph.evalVal v y ≤ (⌈u' y⌉ : ℝ) := by
        cases y with
        | none => simp [u', DistGraph.evalVal_none]
        | some x =>
          simp only [u', DistGraph.evalVal_some] at hyM ⊢
          have hfl := (hreg.2.2.1 x ((hreg.2.1 x).2 hyM)).1
          have hfr := (hreg.2.2.1 x ((hreg.2.1 x).2 hyM)).2
          by_cases hfz : Int.fract (v' x) = 0
          · have hfz' : Int.fract (v x) = 0 := hfr.2 hfz
            have hvEq : v x = (⌊v' x⌋ : ℝ) := by
              have := Int.floor_add_fract (v x); rw [hfl, hfz'] at this; linarith
            have hv'Eq : v' x = (⌊v' x⌋ : ℝ) := by
              have := Int.floor_add_fract (v' x); rw [hfz] at this; linarith
            have hceil : ⌈v' x⌉ = ⌊v' x⌋ := by
              conv_lhs => rw [hv'Eq]
              exact Int.ceil_intCast _
            rw [hceil, hvEq]
          · have hfpos : 0 < Int.fract (v' x) :=
              lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hfz)
            have hlt : (⌊v' x⌋ : ℝ) < v' x := by
              have := Int.floor_add_fract (v' x); linarith
            have hceil : ⌊v' x⌋ + 1 ≤ ⌈v' x⌉ := by
              have : (⌊v' x⌋ : ℝ) < (⌈v' x⌉ : ℝ) := lt_of_lt_of_le hlt (Int.le_ceil _)
              exact Int.add_one_le_iff.2 (by exact_mod_cast this)
            have hv_lt : v x < (⌊v' x⌋ : ℝ) + 1 := by
              have := Int.floor_add_fract (v x)
              have := Int.fract_lt_one (v x)
              rw [hfl] at *; linarith
            have hceilR : (⌊v' x⌋ : ℝ) + 1 ≤ (⌈v' x⌉ : ℝ) := by exact_mod_cast hceil
            linarith
      have hv_y'_gt : (M : ℝ) < DistGraph.evalVal v y' := by
        cases y' with
        | none =>
          simp only [DistGraph.evalVal_none] at hy'gt
          linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
        | some x' =>
          simp only [DistGraph.evalVal_some] at hy'gt ⊢
          exact lt_of_not_ge (mt (hreg.2.1 x').1 (not_le.2 hy'gt))
      cases hgw : G.weight y y' with
      | infty =>
        rw [hgw, Bound.add_infty] at hneg
        exact Bound.not_infty_lt 0 hneg
      | finite s c =>
        rw [hgw] at hneg hv_e
        rw [Bound.finite_add_finite, Strictness.lt_add, Bound.finite_add_finite,
          Strictness.lt_add, Bound.zero_eq, Bound.finite_lt_finite_iff] at hneg
        have hle0 : -(M : ℤ) + ⌈u' y⌉ + c ≤ 0 := by
          rcases hneg with hlt | ⟨hEq, _⟩
          · exact le_of_lt hlt
          · exact le_of_eq hEq
        have hle0r : -(M : ℝ) + (⌈u' y⌉ : ℝ) + (c : ℝ) ≤ 0 := by exact_mod_cast hle0
        have hv_diff : DistGraph.evalVal v y' - DistGraph.evalVal v y ≤ (c : ℝ) := by
          cases s with
          | le => exact (Bound.sat_finite_le c _).1 hv_e
          | lt => exact le_of_lt ((Bound.sat_finite_lt c _).1 hv_e)
        linarith
    · -- Branch 2: `evalVal v' y' ≤ M` and `¬ (G.weight y y').Sat (u' y' - u' y)`.
      cases hgw : G.weight y y' with
      | infty => exact hnsat (by rw [hgw]; exact Bound.sat_infty _)
      | finite s c =>
        rw [hgw] at hnsat hv_e
        -- Use `regionDistGraph` weight `(y', y)` or direct `ValRegionEquiv`!
        have hev_fl : ∀ z : Option V, u' z ≤ (M : ℝ) →
            ⌊DistGraph.evalVal v z⌋ = ⌊u' z⌋ ∧
            (Int.fract (DistGraph.evalVal v z) = 0 ↔ Int.fract (u' z) = 0) := by
          intro z hz
          cases z with
          | none => simp [u', DistGraph.evalVal_none]
          | some x =>
            simp only [u', DistGraph.evalVal_some] at hz ⊢
            exact hreg.2.2.1 x ((hreg.2.1 x).2 hz)
        have hev_ord : ∀ z₁ z₂ : Option V, u' z₁ ≤ (M : ℝ) → u' z₂ ≤ (M : ℝ) →
            (Int.fract (DistGraph.evalVal v z₁) ≤ Int.fract (DistGraph.evalVal v z₂) ↔
             Int.fract (u' z₁) ≤ Int.fract (u' z₂)) := by
          intro z₁ z₂ hz₁ hz₂
          cases z₁ with
          | none => simp [u', DistGraph.evalVal_none, Int.fract_nonneg]
          | some x =>
            cases z₂ with
            | none =>
              simp only [u', DistGraph.evalVal_none, DistGraph.evalVal_some, Int.fract_zero]
                at hz₁ ⊢
              have hfr := (hreg.2.2.1 x ((hreg.2.1 x).2 hz₁)).2
              constructor <;> intro hle
              · exact le_of_eq (hfr.1 (le_antisymm hle (Int.fract_nonneg _)))
              · exact le_of_eq (hfr.2 (le_antisymm hle (Int.fract_nonneg _)))
            | some x' =>
              simp only [u', DistGraph.evalVal_some] at hz₁ hz₂ ⊢
              exact hreg.2.2.2 x x' ((hreg.2.1 x).2 hz₁) ((hreg.2.1 x').2 hz₂)
        have hfl1 := (hev_fl y hyM).1
        have hfl2 := (hev_fl y' hy'le).1
        have hdv1 := Int.floor_add_fract (DistGraph.evalVal v y)
        have hdv2 := Int.floor_add_fract (DistGraph.evalVal v y')
        have hdu1 := Int.floor_add_fract (u' y)
        have hdu2 := Int.floor_add_fract (u' y')
        rw [hfl1] at hdv1; rw [hfl2] at hdv2
        -- Compare fractional parts of `u' y` and `u' y'` in 3 cases.
        rcases lt_trichotomy (Int.fract (u' y)) (Int.fract (u' y')) with hlt | hEq | hgt
        · have hvlt : Int.fract (DistGraph.evalVal v y) < Int.fract (DistGraph.evalVal v y') := by
            rw [← not_le]; exact mt (hev_ord y' y hy'le hyM).1 (not_le.2 hlt)
          have hdv_gt : ((⌊u' y'⌋ - ⌊u' y⌋ : ℤ) : ℝ) <
              DistGraph.evalVal v y' - DistGraph.evalVal v y := by push_cast; linarith
          have hdu_lt : u' y' - u' y < ((⌊u' y'⌋ - ⌊u' y⌋ + 1 : ℤ) : ℝ) := by
            have := Int.fract_lt_one (u' y')
            have := Int.fract_nonneg (u' y)
            push_cast; linarith
          have hcle : c ≤ ⌊u' y'⌋ - ⌊u' y⌋ := by
            by_contra hnotle
            have h1 : ⌊u' y'⌋ - ⌊u' y⌋ + 1 ≤ c := Int.add_one_le_iff.2 (lt_of_not_ge hnotle)
            have h1r : ((⌊u' y'⌋ - ⌊u' y⌋ + 1 : ℤ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1
            apply hnsat
            cases s with
            | le => rw [Bound.sat_finite_le]; linarith
            | lt => rw [Bound.sat_finite_lt]; linarith
          have hcler : (c : ℝ) ≤ ((⌊u' y'⌋ - ⌊u' y⌋ : ℤ) : ℝ) := by exact_mod_cast hcle
          cases s with
          | le => rw [Bound.sat_finite_le] at hv_e; linarith
          | lt => rw [Bound.sat_finite_lt] at hv_e; linarith
        · have hvEq : Int.fract (DistGraph.evalVal v y) = Int.fract (DistGraph.evalVal v y') :=
            le_antisymm ((hev_ord y y' hyM hy'le).2 (le_of_eq hEq))
              ((hev_ord y' y hy'le hyM).2 (le_of_eq hEq.symm))
          have hdiffEq : DistGraph.evalVal v y' - DistGraph.evalVal v y = u' y' - u' y := by
            linarith
          rw [hdiffEq] at hv_e
          exact hnsat hv_e
        · have hvgt : Int.fract (DistGraph.evalVal v y') < Int.fract (DistGraph.evalVal v y) := by
            rw [← not_le]; exact mt (hev_ord y y' hyM hy'le).1 (not_le.2 hgt)
          have hdv_gt : ((⌊u' y'⌋ - ⌊u' y⌋ - 1 : ℤ) : ℝ) <
              DistGraph.evalVal v y' - DistGraph.evalVal v y := by
            have := Int.fract_lt_one (DistGraph.evalVal v y)
            have := Int.fract_nonneg (DistGraph.evalVal v y')
            push_cast; linarith
          have hdu_lt : u' y' - u' y < ((⌊u' y'⌋ - ⌊u' y⌋ : ℤ) : ℝ) := by push_cast; linarith
          have hcle : c ≤ ⌊u' y'⌋ - ⌊u' y⌋ - 1 := by
            by_contra hnotle
            have h1 : ⌊u' y'⌋ - ⌊u' y⌋ ≤ c := by omega
            have h1r : ((⌊u' y'⌋ - ⌊u' y⌋ : ℤ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1
            apply hnsat
            cases s with
            | le => rw [Bound.sat_finite_le]; linarith
            | lt => rw [Bound.sat_finite_lt]; linarith
          have hcler : (c : ℝ) ≤ ((⌊u' y'⌋ - ⌊u' y⌋ - 1 : ℤ) : ℝ) := by exact_mod_cast hcle
          cases s with
          | le => rw [Bound.sat_finite_le] at hv_e; linarith
          | lt => rw [Bound.sat_finite_lt] at hv_e; linarith

/-! ### Counterexample to Literal Lemma C.6 (`main.tex:1629`) -/

/-- Literal pairwise condition from `main.tex:1629` (which uses `⌈v'(y)⌉ - ⌊v'(y')⌋` when
`v'(y') ≤ M`). -/
def literalTwoCycCond {V : Type*} (M : ℕ) (G : DistGraph V) (v' : V → ℝ)
    (y y' : Option V) : Prop :=
  DistGraph.evalVal v' y ≤ (M : ℝ) ∧
  (((M : ℝ) < DistGraph.evalVal v' y' ∧
      Bound.finite .lt (-(M : ℤ)) + Bound.finite .le ⌈DistGraph.evalVal v' y⌉ +
        G.weight y y' < 0) ∨
   (DistGraph.evalVal v' y' ≤ (M : ℝ) ∧
      Bound.finite .le (⌈DistGraph.evalVal v' y⌉ - ⌊DistGraph.evalVal v' y'⌋) +
        G.weight y y' < 0))

/-- **Counterexample to literal Lemma C.6 (`lem:2cyc`, `main.tex:1629`)**:
For `V = Fin 2`, `M = 2`, the canonical non-empty distance graph `G` representing
`{0 ≤ y' ≤ y}`, and `v' = (0.2, 0.8)`, `G ∩ G_{reg(v')}` has a negative cycle (since `y' - y > 0`
across `reg(v')`), yet `literalTwoCycCond 2 G v' y y'` is false for EVERY pair `y, y'`. -/
theorem twoCyc_literal_counterexample :
    ∃ (G : DistGraph (Fin 2)) (v' : Fin 2 → ℝ),
      G.IsCanonical ∧ ¬ G.HasNegCycle ∧ (∀ x, 0 ≤ v' x) ∧
      (G.inter (regionDistGraph 2 v')).HasNegCycle ∧
      ∀ y y' : Option (Fin 2), ¬ literalTwoCycCond 2 G v' y y' := by
  classical
  let G : DistGraph (Fin 2) :=
    ⟨fun a b ↦
      if a = b ∨ b = none ∨ (a = some 0 ∧ b = some 1) then 0 else .infty⟩
  let v' : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 5 : ℝ) else (4 / 5 : ℝ)
  have hcan : G.IsCanonical := by
    rw [DistGraph.isCanonical_iff]
    refine ⟨fun x ↦ by simp [G], fun x y z ↦ ?_⟩
    dsimp only [G]
    by_cases h1 : x = z ∨ z = none ∨ (x = some 0 ∧ z = some 1)
    · by_cases h2 : x = y ∨ y = none ∨ (x = some 0 ∧ y = some 1) <;>
        by_cases h3 : y = z ∨ z = none ∨ (y = some 0 ∧ z = some 1) <;>
        simp only [h1, h2, h3, ↓reduceIte, Bound.add_infty, Bound.le_infty, add_zero, le_refl]
    · by_cases h2 : x = y ∨ y = none ∨ (x = some 0 ∧ y = some 1)
      · by_cases h3 : y = z ∨ z = none ∨ (y = some 0 ∧ z = some 1)
        · exfalso
          apply h1
          rcases h2 with rfl | rfl | ⟨rfl, rfl⟩
          · exact h3
          · rcases h3 with rfl | rfl | ⟨h, _⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · cases h
          · rcases h3 with rfl | rfl | ⟨h, _⟩
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl rfl)
            · exact False.elim (by simp at h)
        · simp only [h1, h2, h3, ↓reduceIte, Bound.add_infty, le_refl]
      · simp only [h1, h2, ↓reduceIte, Bound.infty_add, le_refl]
  have hno : ¬ G.HasNegCycle := by
    rw [DistGraph.hasNegCycle_iff_semantics_empty]
    refine Set.nonempty_iff_ne_empty.1 ⟨fun _ ↦ 0, (DistGraph.mem_semantics_iff G _).2 ?_⟩
    rw [DistGraph.sat_iff]
    intro a b
    have h0 : DistGraph.evalVal (fun _ : Fin 2 ↦ (0 : ℝ)) b -
        DistGraph.evalVal (fun _ : Fin 2 ↦ (0 : ℝ)) a = 0 := by
      cases a <;> cases b <;> simp [DistGraph.evalVal_none, DistGraph.evalVal_some]
    rw [h0]
    dsimp only [G]
    split_ifs
    · simp
    · exact Bound.sat_infty _
  have hv'nn : ∀ x, 0 ≤ v' x := by
    intro x; dsimp [v']; split_ifs <;> norm_num
  have hv'lt1 : ∀ z : Option (Fin 2), DistGraph.evalVal v' z < 1 := by
    intro z
    cases z with
    | none => simp [DistGraph.evalVal_none]
    | some x => simp only [DistGraph.evalVal_some, v']; split_ifs <;> norm_num
  have hv'ge0 : ∀ z : Option (Fin 2), 0 ≤ DistGraph.evalVal v' z := by
    intro z
    cases z with
    | none => simp [DistGraph.evalVal_none]
    | some x => simp only [DistGraph.evalVal_some]; exact hv'nn x
  have hneg : (G.inter (regionDistGraph 2 v')).HasNegCycle := by
    rw [twoCyc_iff 2 hcan hno hv'nn]
    refine ⟨some 0, some 1, ?_, Or.inr ⟨?_, ?_⟩⟩
    · have := hv'lt1 (some 0); push_cast; linarith
    · have := hv'lt1 (some 1); push_cast; linarith
    · have hw : G.weight (some 0) (some 1) = 0 := by simp [G]
      rw [hw, DistGraph.evalVal_some, DistGraph.evalVal_some, Bound.sat_zero_iff]
      simp only [v', ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      norm_num
  refine ⟨G, v', hcan, hno, hv'nn, hneg, fun y y' hlit ↦ ?_⟩
  rcases hlit with ⟨_, ⟨hgt, _⟩ | ⟨_, hneg'⟩⟩
  · have := hv'lt1 y'; push_cast at hgt; linarith
  · have hceil0 : (0 : ℤ) ≤ ⌈DistGraph.evalVal v' y⌉ := Int.ceil_nonneg (hv'ge0 y)
    have hfl0 : ⌊DistGraph.evalVal v' y'⌋ = 0 :=
      Int.floor_eq_zero_iff.2 ⟨hv'ge0 y', hv'lt1 y'⟩
    rw [hfl0, sub_zero] at hneg'
    dsimp only [G] at hneg'
    split_ifs at hneg'
    · rw [add_zero, Bound.zero_eq, Bound.finite_lt_finite_iff] at hneg'
      rcases hneg' with hlt | ⟨_, hlt⟩
      · omega
      · exact lt_irrefl _ hlt
    · rw [Bound.add_infty] at hneg'
      exact Bound.not_infty_lt 0 hneg'

/-! ### Quadratic Union of Zones Decomposition of `N_r` (`main.tex:1633-1643`) -/

/-- Contradictory distance graph with empty semantics (used for infeasible `(y, y')` pieces). -/
private def emptyDistGraph (V : Type*) : DistGraph V where
  weight a b := match a, b with
    | none, none => .finite .lt 0
    | _, _ => .infty

private theorem emptyDistGraph_not_sat {V : Type*} (v : V → ℝ) : ¬ (emptyDistGraph V).Sat v := by
  intro h
  have h0 := (DistGraph.sat_iff _ v).1 h none none
  simp [emptyDistGraph, DistGraph.evalVal_none] at h0

/-- Single DBM piece for `N_r` indexed by `((y, y'), isUnbounded)`:
* `isUnbounded = true`: encodes `evalVal v' y ≤ min M (M - c)` and `evalVal v' y' > M` when
  `G.weight y y' = .finite _ c` (empty if `.infty`);
* `isUnbounded = false`: encodes `evalVal v' y ≤ M`, `evalVal v' y' ≤ M`, and
  `evalVal v' y - evalVal v' y' ⋖_{s.dual} -c` when `G.weight y y' = .finite s c`
  (empty if `.infty`). -/
noncomputable def nonEntailedPiece {V : Type*} (M : ℕ) (G : DistGraph V)
    (p : (Option V × Option V) × Bool) : DistGraph V := by
  classical
  let y := p.1.1
  let y' := p.1.2
  exact match p.2, G.weight y y' with
  | _, .infty => emptyDistGraph V
  | true, .finite _ c =>
      if y' = none then emptyDistGraph V
      else
        ⟨fun a b ↦
          min (if a = none ∧ b = y then Bound.finite .le (min (M : ℤ) ((M : ℤ) - c)) else .infty)
              (if a = y' ∧ b = none then Bound.finite .lt (-(M : ℤ)) else .infty)⟩
  | false, .finite s c =>
      ⟨fun a b ↦
        min (if a = none ∧ b = y then Bound.finite .le (M : ℤ) else .infty)
          (min (if a = none ∧ b = y' then Bound.finite .le (M : ℤ) else .infty)
            (if a = y' ∧ b = y then Bound.finite s.dual (-c) else .infty))⟩

private theorem nonEntailedPiece_sat_iff {V : Type*} (M : ℕ) (G : DistGraph V)
    (y y' : Option V) (b : Bool) (v' : V → ℝ) :
    (nonEntailedPiece M G ((y, y'), b)).Sat v' ↔
      if b then
        DistGraph.evalVal v' y ≤ (M : ℝ) ∧ (M : ℝ) < DistGraph.evalVal v' y' ∧
        Bound.finite .lt (-(M : ℤ)) + Bound.finite .le ⌈DistGraph.evalVal v' y⌉ +
          G.weight y y' < 0
      else
        DistGraph.evalVal v' y ≤ (M : ℝ) ∧ DistGraph.evalVal v' y' ≤ (M : ℝ) ∧
        ¬ (G.weight y y').Sat (DistGraph.evalVal v' y' - DistGraph.evalVal v' y) := by
  classical
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := by positivity
  unfold nonEntailedPiece
  cases b with
  | true =>
    simp only [↓reduceIte]
    cases hw : G.weight y y' with
    | infty =>
      simp only [emptyDistGraph_not_sat, Bound.add_infty, Bound.not_infty_lt, and_false]
    | finite s c =>
      by_cases hy'n : y' = none
      · subst hy'n
        simp only [↓reduceIte, emptyDistGraph_not_sat, DistGraph.evalVal_none, false_iff]
        rintro ⟨_, hgt, _⟩; linarith
      · simp only [hy'n, ↓reduceIte, DistGraph.sat_iff]
        have hminSat : ∀ (b₁ b₂ : Bound) (r : ℝ), (min b₁ b₂).Sat r ↔ b₁.Sat r ∧ b₂.Sat r := by
          intro b₁ b₂ r
          rcases le_total b₁ b₂ with h | h
          · rw [min_eq_left h]; exact ⟨fun h1 ↦ ⟨h1, Bound.sat_mono h h1⟩, And.left⟩
          · rw [min_eq_right h]; exact ⟨fun h2 ↦ ⟨Bound.sat_mono h h2, h2⟩, And.right⟩
        simp only [hminSat]
        have hceil_iff :
            Bound.finite .lt (-(M : ℤ)) + Bound.finite .le ⌈DistGraph.evalVal v' y⌉ +
              Bound.finite s c < 0 ↔
            DistGraph.evalVal v' y ≤ ((M : ℤ) - c : ℤ) := by
          rw [Bound.finite_add_finite, Strictness.lt_add, Bound.finite_add_finite,
            Strictness.lt_add, Bound.zero_eq, Bound.finite_lt_finite_iff]
          have h1 : (-(M : ℤ) + ⌈DistGraph.evalVal v' y⌉ + c < 0 ∨
              -(M : ℤ) + ⌈DistGraph.evalVal v' y⌉ + c = 0 ∧
                Strictness.lt.toNat < Strictness.le.toNat) ↔
              ⌈DistGraph.evalVal v' y⌉ ≤ (M : ℤ) - c := by
            simp only [Strictness.toNat_lt, Strictness.toNat_le, Nat.zero_lt_one, and_true]
            omega
          rw [h1, Int.ceil_le]
        rw [hceil_iff]
        constructor
        · intro h
          have h1 := (h none y).1
          have h2 := (h y' none).2
          simp only [and_self, ↓reduceIte, DistGraph.evalVal_none, sub_zero, zero_sub,
            Bound.sat_finite_le, Bound.sat_finite_lt, Int.cast_min, Int.cast_sub,
            Int.cast_natCast, Int.cast_neg] at h1 h2
          have h1a : DistGraph.evalVal v' y ≤ (M : ℝ) := le_trans h1 (min_le_left _ _)
          have h1b : DistGraph.evalVal v' y ≤ (M : ℝ) - (c : ℝ) := le_trans h1 (min_le_right _ _)
          refine ⟨h1a, by linarith, by push_cast; exact h1b⟩
        · rintro ⟨hyM, hy'gt, hceil⟩ u w
          constructor
          · split_ifs with h1
            · rcases h1 with ⟨rfl, rfl⟩
              simp only [DistGraph.evalVal_none, sub_zero, Bound.sat_finite_le, Int.cast_min,
                Int.cast_sub, Int.cast_natCast]
              push_cast at hceil
              exact le_min hyM hceil
            · exact Bound.sat_infty _
          · split_ifs with h2
            · rcases h2 with ⟨rfl, rfl⟩
              simp only [DistGraph.evalVal_none, zero_sub, Bound.sat_finite_lt, Int.cast_neg,
                Int.cast_natCast]
              linarith
            · exact Bound.sat_infty _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hw : G.weight y y' with
    | infty =>
      simp only [emptyDistGraph_not_sat, Bound.sat_infty, not_true_eq_false, and_false]
    | finite s c =>
      rw [DistGraph.sat_iff]
      have hminSat : ∀ (b₁ b₂ : Bound) (r : ℝ), (min b₁ b₂).Sat r ↔ b₁.Sat r ∧ b₂.Sat r := by
        intro b₁ b₂ r
        rcases le_total b₁ b₂ with h | h
        · rw [min_eq_left h]; exact ⟨fun h1 ↦ ⟨h1, Bound.sat_mono h h1⟩, And.left⟩
        · rw [min_eq_right h]; exact ⟨fun h2 ↦ ⟨Bound.sat_mono h h2, h2⟩, And.right⟩
      simp only [hminSat]
      have hdual : ¬ (Bound.finite s c).Sat (DistGraph.evalVal v' y' - DistGraph.evalVal v' y) ↔
          (Bound.finite s.dual (-c)).Sat (DistGraph.evalVal v' y - DistGraph.evalVal v' y') := by
        have h := Bound.neg_dual_sat_iff s c (DistGraph.evalVal v' y' - DistGraph.evalVal v' y)
        simpa [neg_sub] using h
      rw [hdual]
      constructor
      · intro h
        have h1 := (h none y).1
        have h2 := (h none y').2.1
        have h3 := (h y' y).2.2
        simp only [and_self, ↓reduceIte, DistGraph.evalVal_none, sub_zero, Bound.sat_finite_le,
          Int.cast_natCast] at h1 h2 h3
        exact ⟨h1, h2, h3⟩
      · rintro ⟨hyM, hy'M, hneg⟩ u w
        refine ⟨?_, ?_, ?_⟩
        · split_ifs with h1
          · rcases h1 with ⟨rfl, rfl⟩
            simp [DistGraph.evalVal_none, hyM]
          · exact Bound.sat_infty _
        · split_ifs with h2
          · rcases h2 with ⟨rfl, rfl⟩
            simp [DistGraph.evalVal_none, hy'M]
          · exact Bound.sat_infty _
        · split_ifs with h3
          · rcases h3 with ⟨rfl, rfl⟩; exact hneg
          · exact Bound.sat_infty _

/-- **Quadratic Finite-Union-of-Zones Representation of `N_r` (`main.tex:1633-1643`)**:
For canonical non-empty `Z_r` and non-negative `Z'_r` over a finite variable set `V`,
`N_r = {v' ∈ Z'_r | ∀ v ∈ Z_r, v ≄_M v'}` equals the union of the `2 * (|V| + 1)^2` zones
`Z'_r ∩ nonEntailedPiece M Z_r p`. -/
theorem nonEntailedSet_eq_iUnion_zones {V : Type*} [Finite V] (M : ℕ)
    {Z_r Z'_r : DistGraph V} (hcan : Z_r.IsCanonical) (hno : ¬ Z_r.HasNegCycle)
    (hnn' : ∀ v', Z'_r.Sat v' → ∀ x, 0 ≤ v' x) :
    {v' : V → ℝ | Z'_r.Sat v' ∧ ∀ v, Z_r.Sat v → ¬ ValRegionEquiv M v v'} =
      ⋃ p : (Option V × Option V) × Bool, (Z'_r.inter (nonEntailedPiece M Z_r p)).semantics := by
  ext v'
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, DistGraph.mem_semantics_iff,
    DistGraph.inter_sat_iff]
  constructor
  · rintro ⟨hv', hnoeq⟩
    have hv'nn := hnn' v' hv'
    have hcyc : (Z_r.inter (regionDistGraph M v')).HasNegCycle := by
      rw [DistGraph.hasNegCycle_iff_semantics_empty]
      apply Set.eq_empty_iff_forall_notMem.2
      intro v hv
      rw [DistGraph.mem_semantics_iff, DistGraph.inter_sat_iff,
        regionDistGraph_sat_iff M hv'nn] at hv
      exact hnoeq v hv.1 hv.2
    obtain ⟨y, y', hyM, hcase⟩ := (twoCyc_iff M hcan hno hv'nn).1 hcyc
    rcases hcase with ⟨hy'gt, hlt⟩ | ⟨hy'le, hnsat⟩
    · refine ⟨((y, y'), true), hv', ?_⟩
      rw [nonEntailedPiece_sat_iff]
      exact ⟨hyM, hy'gt, hlt⟩
    · refine ⟨((y, y'), false), hv', ?_⟩
      rw [nonEntailedPiece_sat_iff]
      exact ⟨hyM, hy'le, hnsat⟩
  · rintro ⟨⟨⟨y, y'⟩, b⟩, hv', hpiece⟩
    have hv'nn := hnn' v' hv'
    rw [nonEntailedPiece_sat_iff] at hpiece
    have hcond : twoCycCond M Z_r v' y y' := by
      cases b with
      | true =>
        simp only [↓reduceIte] at hpiece
        exact ⟨hpiece.1, Or.inl ⟨hpiece.2.1, hpiece.2.2⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hpiece
        exact ⟨hpiece.1, Or.inr ⟨hpiece.2.1, hpiece.2.2⟩⟩
    have hcyc : (Z_r.inter (regionDistGraph M v')).HasNegCycle :=
      (twoCyc_iff M hcan hno hv'nn).2 ⟨y, y', hcond⟩
    rw [DistGraph.hasNegCycle_iff_semantics_empty] at hcyc
    refine ⟨hv', fun v hv hreq ↦ ?_⟩
    have hmem : v ∈ (Z_r.inter (regionDistGraph M v')).semantics := by
      rw [DistGraph.mem_semantics_iff, DistGraph.inter_sat_iff, regionDistGraph_sat_iff M hv'nn]
      exact ⟨hv, hreq⟩
    rw [hcyc] at hmem
    exact hmem

end Papers.arxiv_2501_17576
