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

public import Papers.arxiv_2501_17576.ComplexityGadget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Hardness of 1-ATA Zone Non-Entailment: Lemmas C.7–C.11 and Theorem 5.3

This module proves the correctness of the reduction `monotone3SATToZones` from
`MonotoneThreeSAT` to `OneATAZoneNonEntailment` (`main.tex:962-964, 1677-1797`) of Patricia
Bouyer, B Srivathsan, and Vaishnavi Vishwanath, *"Model-checking real-time systems: revisiting the
alternating automaton route"* (`arXiv:2501.17576`):

## Main results

* **Lemma C.7 (`lem:assignval`, `main.tex:1740-1745`)**: `assignval_wellDefined`, proving that
  every valuation `v' ∈ ⟦Z'_φ⟧` defines a consistent Boolean assignment `α_{v'}`.
* **Lemma C.8 (`lem:oneclause`, `main.tex:1747-1762`)**: `oneclause_contains_clause`, proving that
  any location-preserving projection of `v' ∈ ⟦Z'_φ⟧` satisfying `Z_φ` must select all six
  variables of at least one real clause `C_i` of `φ`.
* **Lemma C.9 (`lem:zfalcl`, `main.tex:1764-1775`)**: `zfalcl_iff`, proving that `v' ∈ ⟦Z'_φ⟧` is
  entailed by `Z_φ` (at `M_φ = 14(m + 2)`) iff `α_{v'}` falsifies at least one clause of `φ`.
* **Lemma C.10 (`lem:z'assign`, `main.tex:1777-1788`)**: `z'assign_exists`, constructing for every
  Boolean assignment `α` a valuation `v' ∈ ⟦Z'_φ⟧` whose decoded assignment agrees with `α` on all
  variables of `φ`.
* **Lemma C.11 (`main.tex:1791-1797`)**: `monotone3SAT_iff_nonEntails` and
  `mem_OneATAZoneNonEntailment_monotone3SATToZones_iff`, establishing exact equisatisfiability for
  literal `NodeEntails`.
* **Theorem 5.3 (`main.tex:962-964`)**: `oneATAZoneNonEntailment_npHard`, proving that
  `OneATAZoneNonEntailment` is `NP`-hard under `encZoneNonEntailmentInstance`.
-/

public section

namespace Papers.arxiv_2501_17576

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Variable Membership and Constraint Extraction for `Z_φ` and `Z'_φ` -/

/-- Active variable `(q, i)` in `Z_φ` for `q ∈ {0, 1}` and `1 ≤ i ≤ 6`. -/
@[expose] def zVar (k m : ℕ) (q i : ℕ) (hq : q = 0 ∨ q = 1) (h1 : 1 ≤ i) (h6 : i ≤ 6) :
    {x // x ∈ (gadgetZSpec k m).toZoneNode.zone.vars} :=
  ⟨(q, i), (mem_gadgetZSpec_vars_iff k m _).2 ⟨hq, h1, h6⟩⟩

/-- Active variable `(q, 3 * b + j)` in `Z'_φ` for `q ∈ {0, 1}`, `b < m + 2`, `j < 3`. -/
@[expose] def z'Var (ordered : CNF ℕ) (q b j : ℕ) (hq : q = 0 ∨ q = 1)
    (hb : b < ordered.length + 2) (hj : j < 3) :
    {y // y ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars} :=
  ⟨(q, 3 * b + j), (mem_gadgetZ'Spec_vars_iff ordered _).2 ⟨hq, by omega⟩⟩

/-- Extract a single constraint `dst - src ≤ c` from `ZoneNodeSpec.satVal_iff`. -/
private theorem sat_le_of_mem {spec : ZoneNodeSpec}
    {v : {x // x ∈ spec.toZoneNode.zone.vars} → ℝ}
    (hsat : spec.toZoneNode.zone.SatVal v)
    {a b : Option {x // x ∈ spec.toZoneNode.zone.vars}} {c : ℤ}
    (hmem : (a.map Subtype.val, b.map Subtype.val, false, c) ∈ spec.2.2) :
    DistGraph.evalVal v b - DistGraph.evalVal v a ≤ (c : ℝ) := by
  have h := ((ZoneNodeSpec.satVal_iff spec v).1 hsat).2 _ hmem a b rfl rfl
  simpa only [diffConstraintBound_false, Bound.sat_finite_le] using h

/-- Extract a single strict constraint `dst - src < c` from `ZoneNodeSpec.satVal_iff`. -/
private theorem sat_lt_of_mem {spec : ZoneNodeSpec}
    {v : {x // x ∈ spec.toZoneNode.zone.vars} → ℝ}
    (hsat : spec.toZoneNode.zone.SatVal v)
    {a b : Option {x // x ∈ spec.toZoneNode.zone.vars}} {c : ℤ}
    (hmem : (a.map Subtype.val, b.map Subtype.val, true, c) ∈ spec.2.2) :
    DistGraph.evalVal v b - DistGraph.evalVal v a < (c : ℝ) := by
  have h := ((ZoneNodeSpec.satVal_iff spec v).1 hsat).2 _ hmem a b rfl rfl
  simpa only [diffConstraintBound_true, Bound.sat_finite_lt] using h

/-- Exact algebraic inequalities satisfied by any valuation `v` of `Z_φ`. -/
private structure GadgetZProps (k m : ℕ)
    (v : {x // x ∈ (gadgetZSpec k m).toZoneNode.zone.vars} → ℝ) : Prop where
  x_le_y_pos : ∀ j (h1 : 1 ≤ j) (h3 : j ≤ 3),
    0 ≤ v (zVar k m 1 j (Or.inr rfl) h1 (by omega)) -
      v (zVar k m 0 j (Or.inl rfl) h1 (by omega)) ∧
    v (zVar k m 1 j (Or.inr rfl) h1 (by omega)) -
      v (zVar k m 0 j (Or.inl rfl) h1 (by omega)) ≤ 1
  x_lt_y_neg : ∀ j (h4 : 4 ≤ j) (h6 : j ≤ 6),
    1 < v (zVar k m 1 j (Or.inr rfl) (by omega) h6) -
      v (zVar k m 0 j (Or.inl rfl) (by omega) h6) ∧
    v (zVar k m 1 j (Or.inr rfl) (by omega) h6) -
      v (zVar k m 0 j (Or.inl rfl) (by omega) h6) ≤ 2
  gap_pos : ∀ j (h1 : 1 ≤ j) (h2 : j ≤ 2),
    1 ≤ v (zVar k m 0 (j + 1) (Or.inl rfl) (by omega) (by omega)) -
      v (zVar k m 1 j (Or.inr rfl) h1 (by omega)) ∧
    v (zVar k m 0 (j + 1) (Or.inl rfl) (by omega) (by omega)) -
      v (zVar k m 1 j (Or.inr rfl) h1 (by omega)) ≤ 5
  gap_neg : ∀ j (h4 : 4 ≤ j) (h5 : j ≤ 5),
    1 ≤ v (zVar k m 0 (j + 1) (Or.inl rfl) (by omega) (by omega)) -
      v (zVar k m 1 j (Or.inr rfl) (by omega) (by omega)) ∧
    v (zVar k m 0 (j + 1) (Or.inl rfl) (by omega) (by omega)) -
      v (zVar k m 1 j (Or.inr rfl) (by omega) (by omega)) ≤ 5
  sep_pos : v (zVar k m 1 3 (Or.inr rfl) (by omega) (by omega)) < 14 * ((k + 1 : ℕ) : ℝ) - 2
  sep_neg : 14 * ((k + 1 : ℕ) : ℝ) - 2 < v (zVar k m 0 4 (Or.inl rfl) (by omega) (by omega))
  span : v (zVar k m 1 6 (Or.inr rfl) (by omega) (by omega)) -
    v (zVar k m 0 1 (Or.inl rfl) (by omega) (by omega)) < 14 * ((m + 2 : ℕ) : ℝ) - 6

private theorem gadgetZ_props_of_satVal {k m : ℕ}
    {v : {x // x ∈ (gadgetZSpec k m).toZoneNode.zone.vars} → ℝ}
    (hsat : (gadgetZSpec k m).toZoneNode.zone.SatVal v) : GadgetZProps k m v := by
  have hle : ∀ (a b : Option {x // x ∈ (gadgetZSpec k m).toZoneNode.zone.vars}) (c : ℤ),
      (a.map Subtype.val, b.map Subtype.val, false, c) ∈ (gadgetZSpec k m).2.2 →
      DistGraph.evalVal v b - DistGraph.evalVal v a ≤ (c : ℝ) :=
    fun a b c hm ↦ sat_le_of_mem hsat hm
  have hlt : ∀ (a b : Option {x // x ∈ (gadgetZSpec k m).toZoneNode.zone.vars}) (c : ℤ),
      (a.map Subtype.val, b.map Subtype.val, true, c) ∈ (gadgetZSpec k m).2.2 →
      DistGraph.evalVal v b - DistGraph.evalVal v a < (c : ℝ) :=
    fun a b c hm ↦ sat_lt_of_mem hsat hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h1 h3
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;>
    · have ha := hle (some (zVar k m 1 _ (Or.inr rfl) h1 (by omega)))
        (some (zVar k m 0 _ (Or.inl rfl) h1 (by omega))) 0
        (by rw [mem_gadgetZSpec_edges_iff]; simp [zVar])
      have hb := hle (some (zVar k m 0 _ (Or.inl rfl) h1 (by omega)))
        (some (zVar k m 1 _ (Or.inr rfl) h1 (by omega))) 1
        (by rw [mem_gadgetZSpec_edges_iff]; simp [zVar])
      simp only [DistGraph.evalVal_some, Int.cast_zero, Int.cast_one] at ha hb
      constructor <;> linarith
  · intro j h4 h6
    rcases (show j = 4 ∨ j = 5 ∨ j = 6 by omega) with rfl | rfl | rfl <;>
    · have ha := hlt (some (zVar k m 1 _ (Or.inr rfl) (by omega) h6))
        (some (zVar k m 0 _ (Or.inl rfl) (by omega) h6)) (-1)
        (by rw [mem_gadgetZSpec_edges_iff]; simp [zVar])
      have hb := hle (some (zVar k m 0 _ (Or.inl rfl) (by omega) h6))
        (some (zVar k m 1 _ (Or.inr rfl) (by omega) h6)) 2
        (by rw [mem_gadgetZSpec_edges_iff]; simp [zVar])
      simp only [DistGraph.evalVal_some] at ha hb; push_cast at ha hb
      constructor <;> linarith
  · intro j h1 h2
    rcases (show j = 1 ∨ j = 2 by omega) with h | h <;>
    · have ha := hle (some (zVar k m 0 (j + 1) (Or.inl rfl) (by omega) (by omega)))
        (some (zVar k m 1 j (Or.inr rfl) h1 (by omega))) (-1)
        (by subst h; rw [mem_gadgetZSpec_edges_iff]; simp [zVar])
      have hb := hle (some (zVar k m 1 j (Or.inr rfl) h1 (by omega)))
        (some (zVar k m 0 (j + 1) (Or.inl rfl) (by omega) (by omega))) 5
        (by subst h; rw [mem_gadgetZSpec_edges_iff]; simp [zVar])
      simp only [DistGraph.evalVal_some] at ha hb; push_cast at ha hb
      constructor <;> linarith
  · intro j h4 h5
    rcases (show j = 4 ∨ j = 5 by omega) with h | h <;>
    · have ha := hle (some (zVar k m 0 (j + 1) (Or.inl rfl) (by omega) (by omega)))
        (some (zVar k m 1 j (Or.inr rfl) (by omega) (by omega))) (-1)
        (by subst h; rw [mem_gadgetZSpec_edges_iff]; simp [zVar])
      have hb := hle (some (zVar k m 1 j (Or.inr rfl) (by omega) (by omega)))
        (some (zVar k m 0 (j + 1) (Or.inl rfl) (by omega) (by omega))) 5
        (by subst h; rw [mem_gadgetZSpec_edges_iff]; simp [zVar])
      simp only [DistGraph.evalVal_some] at ha hb; push_cast at ha hb
      constructor <;> linarith
  · have h := hlt none (some (zVar k m 1 3 (Or.inr rfl) (by omega) (by omega)))
      (14 * ((k + 1 : ℕ) : ℤ) - 2) (by rw [mem_gadgetZSpec_edges_iff]; simp [zVar])
    simp only [DistGraph.evalVal_none, DistGraph.evalVal_some, sub_zero] at h
    push_cast at h ⊢; linarith
  · have h := hlt (some (zVar k m 0 4 (Or.inl rfl) (by omega) (by omega))) none
      (-(14 * ((k + 1 : ℕ) : ℤ) - 2)) (by rw [mem_gadgetZSpec_edges_iff]; simp [zVar])
    simp only [DistGraph.evalVal_none, DistGraph.evalVal_some, zero_sub] at h
    push_cast at h ⊢; linarith
  · have h := hlt (some (zVar k m 0 1 (Or.inl rfl) (by omega) (by omega)))
      (some (zVar k m 1 6 (Or.inr rfl) (by omega) (by omega)))
      (14 * ((m + 2 : ℕ) : ℤ) - 6) (by rw [mem_gadgetZSpec_edges_iff]; simp [zVar])
    simp only [DistGraph.evalVal_some] at h
    push_cast at h ⊢; linarith

private theorem gadgetZ_satVal_of_props {k m : ℕ}
    {v : {x // x ∈ (gadgetZSpec k m).toZoneNode.zone.vars} → ℝ}
    (hnn : ∀ x, 0 ≤ v x) (hp : GadgetZProps k m v) :
    (gadgetZSpec k m).toZoneNode.zone.SatVal v := by
  rw [ZoneNodeSpec.satVal_iff]
  refine ⟨hnn, fun c hc a b ha hb ↦ ?_⟩
  have heqOpt : ∀ (z : Option {x // x ∈ (gadgetZSpec k m).toZoneNode.zone.vars})
      (q i : ℕ) (hq : q = 0 ∨ q = 1) (h1 : 1 ≤ i) (h6 : i ≤ 6),
      z.map Subtype.val = some (q, i) → z = some (zVar k m q i hq h1 h6) := by
    intro z q i hq h1 h6 hz
    cases z with
    | none => cases hz
    | some u =>
      simp only [Option.map_some, Option.some.injEq] at hz
      exact congrArg some (Subtype.ext hz)
  have hnoneOpt : ∀ (z : Option {x // x ∈ (gadgetZSpec k m).toZoneNode.zone.vars}),
      z.map Subtype.val = none → z = none := by
    intro z hz; cases z <;> simp_all
  have hle2 : ∀ {q₁ i₁ q₂ i₂ : ℕ} {hq₁ : q₁ = 0 ∨ q₁ = 1} {h1₁ : 1 ≤ i₁} {h6₁ : i₁ ≤ 6}
      {hq₂ : q₂ = 0 ∨ q₂ = 1} {h1₂ : 1 ≤ i₂} {h6₂ : i₂ ≤ 6} {c : ℤ},
      a.map Subtype.val = some (q₁, i₁) → b.map Subtype.val = some (q₂, i₂) →
      v (zVar k m q₂ i₂ hq₂ h1₂ h6₂) - v (zVar k m q₁ i₁ hq₁ h1₁ h6₁) ≤ (c : ℝ) →
      (diffConstraintBound false c).Sat
        (DistGraph.evalVal v b - DistGraph.evalVal v a) := by
    intro q₁ i₁ q₂ i₂ hq₁ h1₁ h6₁ hq₂ h1₂ h6₂ c ha' hb' h
    rw [heqOpt a q₁ i₁ hq₁ h1₁ h6₁ ha', heqOpt b q₂ i₂ hq₂ h1₂ h6₂ hb',
      diffConstraintBound_false, DistGraph.evalVal_some, DistGraph.evalVal_some,
      Bound.sat_finite_le]
    exact h
  have hlt2 : ∀ {q₁ i₁ q₂ i₂ : ℕ} {hq₁ : q₁ = 0 ∨ q₁ = 1} {h1₁ : 1 ≤ i₁} {h6₁ : i₁ ≤ 6}
      {hq₂ : q₂ = 0 ∨ q₂ = 1} {h1₂ : 1 ≤ i₂} {h6₂ : i₂ ≤ 6} {c : ℤ},
      a.map Subtype.val = some (q₁, i₁) → b.map Subtype.val = some (q₂, i₂) →
      v (zVar k m q₂ i₂ hq₂ h1₂ h6₂) - v (zVar k m q₁ i₁ hq₁ h1₁ h6₁) < (c : ℝ) →
      (diffConstraintBound true c).Sat
        (DistGraph.evalVal v b - DistGraph.evalVal v a) := by
    intro q₁ i₁ q₂ i₂ hq₁ h1₁ h6₁ hq₂ h1₂ h6₂ c ha' hb' h
    rw [heqOpt a q₁ i₁ hq₁ h1₁ h6₁ ha', heqOpt b q₂ i₂ hq₂ h1₂ h6₂ hb',
      diffConstraintBound_true, DistGraph.evalVal_some, DistGraph.evalVal_some,
      Bound.sat_finite_lt]
    exact h
  rw [mem_gadgetZSpec_edges_iff] at hc
  rcases hc with
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)
  · exact hle2 ha hb (by push_cast; linarith [(hp.x_le_y_pos 1 (by omega) (by omega)).1])
  · exact hle2 ha hb (by push_cast; linarith [(hp.x_le_y_pos 1 (by omega) (by omega)).2])
  · exact hle2 ha hb (by push_cast; linarith [(hp.x_le_y_pos 2 (by omega) (by omega)).1])
  · exact hle2 ha hb (by push_cast; linarith [(hp.x_le_y_pos 2 (by omega) (by omega)).2])
  · exact hle2 ha hb (by push_cast; linarith [(hp.x_le_y_pos 3 (by omega) (by omega)).1])
  · exact hle2 ha hb (by push_cast; linarith [(hp.x_le_y_pos 3 (by omega) (by omega)).2])
  · exact hlt2 ha hb (by push_cast; linarith [(hp.x_lt_y_neg 4 (by omega) (by omega)).1])
  · exact hle2 ha hb (by push_cast; linarith [(hp.x_lt_y_neg 4 (by omega) (by omega)).2])
  · exact hlt2 ha hb (by push_cast; linarith [(hp.x_lt_y_neg 5 (by omega) (by omega)).1])
  · exact hle2 ha hb (by push_cast; linarith [(hp.x_lt_y_neg 5 (by omega) (by omega)).2])
  · exact hlt2 ha hb (by push_cast; linarith [(hp.x_lt_y_neg 6 (by omega) (by omega)).1])
  · exact hle2 ha hb (by push_cast; linarith [(hp.x_lt_y_neg 6 (by omega) (by omega)).2])
  · exact hle2 ha hb (by push_cast; linarith [(hp.gap_pos 1 (by omega) (by omega)).1])
  · exact hle2 ha hb (by push_cast; linarith [(hp.gap_pos 1 (by omega) (by omega)).2])
  · exact hle2 ha hb (by push_cast; linarith [(hp.gap_pos 2 (by omega) (by omega)).1])
  · exact hle2 ha hb (by push_cast; linarith [(hp.gap_pos 2 (by omega) (by omega)).2])
  · exact hle2 ha hb (by push_cast; linarith [(hp.gap_neg 4 (by omega) (by omega)).1])
  · exact hle2 ha hb (by push_cast; linarith [(hp.gap_neg 4 (by omega) (by omega)).2])
  · exact hle2 ha hb (by push_cast; linarith [(hp.gap_neg 5 (by omega) (by omega)).1])
  · exact hle2 ha hb (by push_cast; linarith [(hp.gap_neg 5 (by omega) (by omega)).2])
  · rw [hnoneOpt a ha, heqOpt b 1 3 (Or.inr rfl) (by omega) (by omega) hb,
      diffConstraintBound_true, DistGraph.evalVal_none, DistGraph.evalVal_some, sub_zero,
      Bound.sat_finite_lt]
    have h := hp.sep_pos; push_cast at h ⊢; linarith
  · rw [heqOpt a 0 4 (Or.inl rfl) (by omega) (by omega) ha, hnoneOpt b hb,
      diffConstraintBound_true, DistGraph.evalVal_none, DistGraph.evalVal_some, zero_sub,
      Bound.sat_finite_lt]
    have h := hp.sep_neg; push_cast at h ⊢; linarith
  · exact hlt2 ha hb (by have h := hp.span; push_cast at h ⊢; linarith)

/-- `Z_φ` separates same-location variables (`x⁺₁ < x⁺₂ < x⁺₃ < x⁻₁ < x⁻₂ < x⁻₃`, same for `y`). -/
private theorem gadgetZ_separatesSameLoc (k m : ℕ) :
    (gadgetZSpec k m).toZoneNode.zone.SeparatesSameLoc := by
  intro v hsat u₁ u₂ hloc hvEq
  have hp := gadgetZ_props_of_satVal hsat
  have hu₁ := (mem_gadgetZSpec_vars_iff k m u₁.1).1 u₁.2
  have hu₂ := (mem_gadgetZSpec_vars_iff k m u₂.1).1 u₂.2
  let xv (i : ℕ) (h1 : 1 ≤ i) (h6 : i ≤ 6) := v (zVar k m 0 i (Or.inl rfl) h1 h6)
  let yv (i : ℕ) (h1 : 1 ≤ i) (h6 : i ≤ 6) := v (zVar k m 1 i (Or.inr rfl) h1 h6)
  have hx12 : xv 1 (by omega) (by omega) < xv 2 (by omega) (by omega) := by
    linarith [(hp.x_le_y_pos 1 (by omega) (by omega)).1, (hp.gap_pos 1 (by omega) (by omega)).1]
  have hx23 : xv 2 (by omega) (by omega) < xv 3 (by omega) (by omega) := by
    linarith [(hp.x_le_y_pos 2 (by omega) (by omega)).1, (hp.gap_pos 2 (by omega) (by omega)).1]
  have hx34 : xv 3 (by omega) (by omega) < xv 4 (by omega) (by omega) := by
    linarith [(hp.x_le_y_pos 3 (by omega) (by omega)).1, hp.sep_pos, hp.sep_neg]
  have hx45 : xv 4 (by omega) (by omega) < xv 5 (by omega) (by omega) := by
    linarith [(hp.x_lt_y_neg 4 (by omega) (by omega)).1, (hp.gap_neg 4 (by omega) (by omega)).1]
  have hx56 : xv 5 (by omega) (by omega) < xv 6 (by omega) (by omega) := by
    linarith [(hp.x_lt_y_neg 5 (by omega) (by omega)).1, (hp.gap_neg 5 (by omega) (by omega)).1]
  have hy12 : yv 1 (by omega) (by omega) < yv 2 (by omega) (by omega) := by
    linarith [(hp.x_le_y_pos 2 (by omega) (by omega)).1, (hp.gap_pos 1 (by omega) (by omega)).1]
  have hy23 : yv 2 (by omega) (by omega) < yv 3 (by omega) (by omega) := by
    linarith [(hp.x_le_y_pos 3 (by omega) (by omega)).1, (hp.gap_pos 2 (by omega) (by omega)).1]
  have hy34 : yv 3 (by omega) (by omega) < yv 4 (by omega) (by omega) := by
    linarith [(hp.x_lt_y_neg 4 (by omega) (by omega)).1, hp.sep_pos, hp.sep_neg]
  have hy45 : yv 4 (by omega) (by omega) < yv 5 (by omega) (by omega) := by
    linarith [(hp.x_lt_y_neg 5 (by omega) (by omega)).1, (hp.gap_neg 4 (by omega) (by omega)).1]
  have hy56 : yv 5 (by omega) (by omega) < yv 6 (by omega) (by omega) := by
    linarith [(hp.x_lt_y_neg 6 (by omega) (by omega)).1, (hp.gap_neg 5 (by omega) (by omega)).1]
  have hstrict : ∀ (q : ℕ) (hq : q = 0 ∨ q = 1) (i₁ i₂ : ℕ) (h1₁ : 1 ≤ i₁) (h6₁ : i₁ ≤ 6)
      (h1₂ : 1 ≤ i₂) (h6₂ : i₂ ≤ 6), i₁ < i₂ →
      v (zVar k m q i₁ hq h1₁ h6₁) < v (zVar k m q i₂ hq h1₂ h6₂) := by
    intro q hq i₁ i₂ h1₁ h6₁ h1₂ h6₂ hlt
    rcases hq with rfl | rfl <;>
      rcases (show i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3 ∨ i₁ = 4 ∨ i₁ = 5 ∨ i₁ = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (show i₂ = 1 ∨ i₂ = 2 ∨ i₂ = 3 ∨ i₂ = 4 ∨ i₂ = 5 ∨ i₂ = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | omega | linarith
  apply Subtype.ext
  apply Prod.ext hloc
  by_contra hne
  have hu₁Eq : u₁ = zVar k m u₁.1.1 u₁.1.2 hu₁.1 hu₁.2.1 hu₁.2.2 := Subtype.ext rfl
  have hu₂Eq : u₂ = zVar k m u₁.1.1 u₂.1.2 hu₁.1 hu₂.2.1 hu₂.2.2 :=
    Subtype.ext (Prod.ext hloc.symm rfl)
  rw [hu₁Eq, hu₂Eq] at hvEq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hstrict u₁.1.1 hu₁.1 u₁.1.2 u₂.1.2 hu₁.2.1 hu₁.2.2 hu₂.2.1 hu₂.2.2 hlt]
  · linarith [hstrict u₁.1.1 hu₁.1 u₂.1.2 u₁.1.2 hu₂.2.1 hu₂.2.2 hu₁.2.1 hu₁.2.2 hgt]

/-! ### Exact Inequalities of `Z'_φ` -/

private structure GadgetZ'Props (ordered : CNF ℕ)
    (v' : {y // y ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars} → ℝ) : Prop where
  dummy_pos : ∀ j (hj : j < 3),
    v' (z'Var ordered 0 0 j (Or.inl rfl) (by omega) hj) = (3 * j : ℝ) ∧
    v' (z'Var ordered 1 0 j (Or.inr rfl) (by omega) hj) = (3 * j : ℝ)
  dummy_neg : ∀ j (hj : j < 3),
    v' (z'Var ordered 0 (ordered.length + 1) j (Or.inl rfl) (by omega) hj) =
      14 * ((ordered.length + 1 : ℕ) : ℝ) + (3 * j : ℝ) ∧
    v' (z'Var ordered 1 (ordered.length + 1) j (Or.inr rfl) (by omega) hj) =
      14 * ((ordered.length + 1 : ℕ) : ℝ) + (3 * j : ℝ) + 2
  box : ∀ (b j : ℕ) (hb : b < ordered.length + 2) (hj : j < 3),
    14 * (b : ℝ) + 3 * (j : ℝ) ≤ v' (z'Var ordered 0 b j (Or.inl rfl) hb hj) ∧
    v' (z'Var ordered 0 b j (Or.inl rfl) hb hj) ≤ v' (z'Var ordered 1 b j (Or.inr rfl) hb hj) ∧
    v' (z'Var ordered 1 b j (Or.inr rfl) hb hj) ≤ 14 * (b : ℝ) + 3 * (j : ℝ) + 2
  link : ∀ (i₁ i₂ : ℕ) (hi₁ : i₁ < ordered.length) (hi₂ : i₂ < ordered.length)
      (j₁ j₂ : ℕ) (hj₁ : j₁ < ordered[i₁].length) (hj₂ : j₂ < ordered[i₂].length)
      (hj₁' : j₁ < 3) (hj₂' : j₂ < 3),
      (ordered[i₁][j₁]).1 = (ordered[i₂][j₂]).1 →
      v' (z'Var ordered 1 (i₁ + 1) j₁ (Or.inr rfl) (by omega) hj₁') -
        v' (z'Var ordered 0 (i₁ + 1) j₁ (Or.inl rfl) (by omega) hj₁') =
      v' (z'Var ordered 1 (i₂ + 1) j₂ (Or.inr rfl) (by omega) hj₂') -
        v' (z'Var ordered 0 (i₂ + 1) j₂ (Or.inl rfl) (by omega) hj₂')

private theorem gadgetZ'_props_of_satVal {ordered : CNF ℕ}
    {v' : {y // y ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars} → ℝ}
    (hsat : (gadgetZ'Spec ordered).toZoneNode.zone.SatVal v') :
    GadgetZ'Props ordered v' := by
  have hle : ∀ (a b : Option {y // y ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars}) (c : ℤ),
      (a.map Subtype.val, b.map Subtype.val, false, c) ∈ (gadgetZ'Spec ordered).2.2 →
      DistGraph.evalVal v' b - DistGraph.evalVal v' a ≤ (c : ℝ) :=
    fun a b c hm ↦ sat_le_of_mem hsat hm
  have hdposMem : ∀ e, e ∈ gadgetZ'DummyPosEdges → e ∈ (gadgetZ'Spec ordered).2.2 :=
    fun e he ↦ (mem_gadgetZ'Spec_edges_iff ordered e).2 (Or.inl (Or.inl (Or.inl he)))
  have hdpos : ∀ j (hj : j < 3),
      v' (z'Var ordered 0 0 j (Or.inl rfl) (by omega) hj) = (3 * j : ℝ) ∧
      v' (z'Var ordered 1 0 j (Or.inr rfl) (by omega) hj) = (3 * j : ℝ) := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · have h1 := hle none (some (z'Var ordered 0 0 0 (Or.inl rfl) (by omega) hj)) 0
        (hdposMem _ ((mem_gadgetZ'DummyPosEdges_iff _).2 (by simp [z'Var])))
      have h2 := hle (some (z'Var ordered 0 0 0 (Or.inl rfl) (by omega) hj)) none 0
        (hdposMem _ ((mem_gadgetZ'DummyPosEdges_iff _).2 (by simp [z'Var])))
      have h3 := hle none (some (z'Var ordered 1 0 0 (Or.inr rfl) (by omega) hj)) 0
        (hdposMem _ ((mem_gadgetZ'DummyPosEdges_iff _).2 (by simp [z'Var])))
      have h4 := hle (some (z'Var ordered 1 0 0 (Or.inr rfl) (by omega) hj)) none 0
        (hdposMem _ ((mem_gadgetZ'DummyPosEdges_iff _).2 (by simp [z'Var])))
      simp only [DistGraph.evalVal_none, DistGraph.evalVal_some, sub_zero, zero_sub] at h1 h2 h3 h4
      push_cast at h1 h2 h3 h4 ⊢; constructor <;> linarith
    · have h1 := hle none (some (z'Var ordered 0 0 1 (Or.inl rfl) (by omega) hj)) 3
        (hdposMem _ ((mem_gadgetZ'DummyPosEdges_iff _).2 (by simp [z'Var])))
      have h2 := hle (some (z'Var ordered 0 0 1 (Or.inl rfl) (by omega) hj)) none (-3)
        (hdposMem _ ((mem_gadgetZ'DummyPosEdges_iff _).2 (by simp [z'Var])))
      have h3 := hle none (some (z'Var ordered 1 0 1 (Or.inr rfl) (by omega) hj)) 3
        (hdposMem _ ((mem_gadgetZ'DummyPosEdges_iff _).2 (by simp [z'Var])))
      have h4 := hle (some (z'Var ordered 1 0 1 (Or.inr rfl) (by omega) hj)) none (-3)
        (hdposMem _ ((mem_gadgetZ'DummyPosEdges_iff _).2 (by simp [z'Var])))
      simp only [DistGraph.evalVal_none, DistGraph.evalVal_some, sub_zero, zero_sub] at h1 h2 h3 h4
      push_cast at h1 h2 h3 h4 ⊢; constructor <;> linarith
    · have h1 := hle none (some (z'Var ordered 0 0 2 (Or.inl rfl) (by omega) hj)) 6
        (hdposMem _ ((mem_gadgetZ'DummyPosEdges_iff _).2 (by simp [z'Var])))
      have h2 := hle (some (z'Var ordered 0 0 2 (Or.inl rfl) (by omega) hj)) none (-6)
        (hdposMem _ ((mem_gadgetZ'DummyPosEdges_iff _).2 (by simp [z'Var])))
      have h3 := hle none (some (z'Var ordered 1 0 2 (Or.inr rfl) (by omega) hj)) 6
        (hdposMem _ ((mem_gadgetZ'DummyPosEdges_iff _).2 (by simp [z'Var])))
      have h4 := hle (some (z'Var ordered 1 0 2 (Or.inr rfl) (by omega) hj)) none (-6)
        (hdposMem _ ((mem_gadgetZ'DummyPosEdges_iff _).2 (by simp [z'Var])))
      simp only [DistGraph.evalVal_none, DistGraph.evalVal_some, sub_zero, zero_sub] at h1 h2 h3 h4
      push_cast at h1 h2 h3 h4 ⊢; constructor <;> linarith
  have hdneg : ∀ j (hj : j < 3),
      v' (z'Var ordered 0 (ordered.length + 1) j (Or.inl rfl) (by omega) hj) =
        14 * ((ordered.length + 1 : ℕ) : ℝ) + (3 * j : ℝ) ∧
      v' (z'Var ordered 1 (ordered.length + 1) j (Or.inr rfl) (by omega) hj) =
        14 * ((ordered.length + 1 : ℕ) : ℝ) + (3 * j : ℝ) + 2 := by
    intro j hj
    set b := ordered.length + 1
    have hslot : ∀ e ∈ gadgetZ'DummyNegSlotEdges b j, e ∈ (gadgetZ'Spec ordered).2.2 :=
      fun e he ↦ (mem_gadgetZ'Spec_edges_iff ordered e).2
        (Or.inl (Or.inl (Or.inr ((mem_gadgetZ'DummyNegEdges_iff ordered.length e).2 ⟨j, hj, he⟩))))
    have h1 := hle none (some (z'Var ordered 0 b j (Or.inl rfl) (by omega) hj))
      ((14 * b + 3 * j : ℕ) : ℤ)
      (hslot _ ((mem_gadgetZ'DummyNegSlotEdges_iff b j _).2 (by simp [z'Var])))
    have h2 := hle (some (z'Var ordered 0 b j (Or.inl rfl) (by omega) hj)) none
      (-((14 * b + 3 * j : ℕ) : ℤ))
      (hslot _ ((mem_gadgetZ'DummyNegSlotEdges_iff b j _).2 (by simp [z'Var])))
    have h3 := hle none (some (z'Var ordered 1 b j (Or.inr rfl) (by omega) hj))
      ((14 * b + 3 * j + 2 : ℕ) : ℤ)
      (hslot _ ((mem_gadgetZ'DummyNegSlotEdges_iff b j _).2 (by simp [z'Var])))
    have h4 := hle (some (z'Var ordered 1 b j (Or.inr rfl) (by omega) hj)) none
      (-((14 * b + 3 * j + 2 : ℕ) : ℤ))
      (hslot _ ((mem_gadgetZ'DummyNegSlotEdges_iff b j _).2 (by simp [z'Var])))
    simp only [DistGraph.evalVal_none, DistGraph.evalVal_some, sub_zero, zero_sub] at h1 h2 h3 h4
    push_cast [b] at h1 h2 h3 h4 ⊢
    constructor <;> linarith
  refine ⟨hdpos, hdneg, ?_, ?_⟩
  · intro b j hb hj
    by_cases hb0 : b = 0
    · subst hb0
      obtain ⟨hx, hy⟩ := hdpos j hj
      simp only [Nat.cast_zero, mul_zero, zero_add]
      refine ⟨by linarith, by linarith, by linarith⟩
    · by_cases hbm : b = ordered.length + 1
      · subst hbm
        obtain ⟨hx, hy⟩ := hdneg j hj
        refine ⟨by linarith, by linarith, by linarith⟩
      · have hiLt : b - 1 < ordered.length := by omega
        have hbEq : b - 1 + 1 = b := by omega
        have hslot : ∀ e ∈ gadgetZ'ClauseSlotEdges b j, e ∈ (gadgetZ'Spec ordered).2.2 := by
          intro e he
          refine (mem_gadgetZ'Spec_edges_iff ordered e).2 (Or.inl (Or.inr ?_))
          exact (mem_gadgetZ'AllClauseEdges_iff ordered.length e).2
            ⟨b - 1, hiLt, j, hj, hbEq.symm ▸ he⟩
        have h1 := hle none (some (z'Var ordered 0 b j (Or.inl rfl) hb hj))
          ((14 * b + 3 * j + 2 : ℕ) : ℤ)
          (hslot _ ((mem_gadgetZ'ClauseSlotEdges_iff b j _).2 (by simp [z'Var])))
        have h2 := hle (some (z'Var ordered 0 b j (Or.inl rfl) hb hj)) none
          (-((14 * b + 3 * j : ℕ) : ℤ))
          (hslot _ ((mem_gadgetZ'ClauseSlotEdges_iff b j _).2 (by simp [z'Var])))
        have h3 := hle none (some (z'Var ordered 1 b j (Or.inr rfl) hb hj))
          ((14 * b + 3 * j + 2 : ℕ) : ℤ)
          (hslot _ ((mem_gadgetZ'ClauseSlotEdges_iff b j _).2 (by simp [z'Var])))
        have h4 := hle (some (z'Var ordered 1 b j (Or.inr rfl) hb hj)) none
          (-((14 * b + 3 * j : ℕ) : ℤ))
          (hslot _ ((mem_gadgetZ'ClauseSlotEdges_iff b j _).2 (by simp [z'Var])))
        have h5 := hle (some (z'Var ordered 1 b j (Or.inr rfl) hb hj))
          (some (z'Var ordered 0 b j (Or.inl rfl) hb hj)) 0
          (hslot _ ((mem_gadgetZ'ClauseSlotEdges_iff b j _).2 (by simp [z'Var])))
        simp only [DistGraph.evalVal_none, DistGraph.evalVal_some, sub_zero, zero_sub]
          at h1 h2 h3 h4 h5
        push_cast at h1 h2 h3 h4 h5 ⊢
        refine ⟨by linarith, by linarith, by linarith⟩
  · intro i₁ i₂ hi₁ hi₂ j₁ j₂ hj₁ hj₂ hj₁' hj₂' hvarEq
    let o₁ : GadgetOcc := ((i₁ + 1, j₁), (ordered[i₁][j₁]).1)
    let o₂ : GadgetOcc := ((i₂ + 1, j₂), (ordered[i₂][j₂]).1)
    have ho₁ : o₁ ∈ gadgetOccurrences ordered :=
      (mem_gadgetOccurrences_iff ordered o₁).2 ⟨i₁, hi₁, j₁, hj₁, rfl⟩
    have ho₂ : o₂ ∈ gadgetOccurrences ordered :=
      (mem_gadgetOccurrences_iff ordered o₂).2 ⟨i₂, hi₂, j₂, hj₂, rfl⟩
    have hlink : ∀ e ∈ gadgetZ'PairLinkEdges (o₁, o₂), e ∈ (gadgetZ'Spec ordered).2.2 :=
      fun e he ↦ (mem_gadgetZ'Spec_edges_iff ordered e).2
        (Or.inr ((mem_gadgetZ'LinkEdges_iff ordered e).2 ⟨o₁, ho₁, o₂, ho₂, he⟩))
    set delta : ℤ :=
      ((14 * (i₂ + 1) + 3 * j₂ : ℕ) : ℤ) - ((14 * (i₁ + 1) + 3 * j₁ : ℕ) : ℤ)
    have hx1 := hle (some (z'Var ordered 0 (i₁ + 1) j₁ (Or.inl rfl) (by omega) hj₁'))
      (some (z'Var ordered 0 (i₂ + 1) j₂ (Or.inl rfl) (by omega) hj₂')) delta
      (hlink _ ((mem_gadgetZ'PairLinkEdges_iff o₁ o₂ _).2 ⟨hvarEq, by simp [o₁, o₂, delta, z'Var]⟩))
    have hx2 := hle (some (z'Var ordered 0 (i₂ + 1) j₂ (Or.inl rfl) (by omega) hj₂'))
      (some (z'Var ordered 0 (i₁ + 1) j₁ (Or.inl rfl) (by omega) hj₁')) (-delta)
      (hlink _ ((mem_gadgetZ'PairLinkEdges_iff o₁ o₂ _).2 ⟨hvarEq, by simp [o₁, o₂, delta, z'Var]⟩))
    have hy1 := hle (some (z'Var ordered 1 (i₁ + 1) j₁ (Or.inr rfl) (by omega) hj₁'))
      (some (z'Var ordered 1 (i₂ + 1) j₂ (Or.inr rfl) (by omega) hj₂')) delta
      (hlink _ ((mem_gadgetZ'PairLinkEdges_iff o₁ o₂ _).2 ⟨hvarEq, by simp [o₁, o₂, delta, z'Var]⟩))
    have hy2 := hle (some (z'Var ordered 1 (i₂ + 1) j₂ (Or.inr rfl) (by omega) hj₂'))
      (some (z'Var ordered 1 (i₁ + 1) j₁ (Or.inr rfl) (by omega) hj₁')) (-delta)
      (hlink _ ((mem_gadgetZ'PairLinkEdges_iff o₁ o₂ _).2 ⟨hvarEq, by simp [o₁, o₂, delta, z'Var]⟩))
    simp only [DistGraph.evalVal_some, Int.cast_neg] at hx1 hx2 hy1 hy2
    linarith

/-- Every coordinate of any valuation satisfying `Z'_φ` is strictly bounded by `M_φ = 14(m + 2)`. -/
private theorem gadgetZ'_bounded {ordered : CNF ℕ}
    {v' : {y // y ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars} → ℝ}
    (hsat : (gadgetZ'Spec ordered).toZoneNode.zone.SatVal v') :
    ∀ y, v' y ≤ ((14 * (ordered.length + 2) : ℕ) : ℝ) := by
  intro y
  have hp := gadgetZ'_props_of_satVal hsat
  have hy := (mem_gadgetZ'Spec_vars_iff ordered y.1).1 y.2
  let b := y.1.2 / 3
  let j := y.1.2 % 3
  have hb : b < ordered.length + 2 := by omega
  have hj : j < 3 := by omega
  have hbox := hp.box b j hb hj
  have h1 : (b : ℝ) ≤ ((ordered.length + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show b ≤ ordered.length + 1 by omega)
  have h2 : (j : ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
  rcases hy.1 with hq | hq
  · have hyEq : y = z'Var ordered 0 b j (Or.inl rfl) hb hj :=
      Subtype.ext (Prod.ext hq (by dsimp [z'Var, b, j]; omega))
    rw [hyEq]; push_cast at h1 ⊢; linarith
  · have hyEq : y = z'Var ordered 1 b j (Or.inr rfl) hb hj :=
      Subtype.ext (Prod.ext hq (by dsimp [z'Var, b, j]; omega))
    rw [hyEq]; push_cast at h1 ⊢; linarith

/-- `Z'_φ` separates same-location variables (disjoint intervals `[14b+3j, 14b+3j+2]`). -/
private theorem gadgetZ'_separatesSameLoc (ordered : CNF ℕ) :
    (gadgetZ'Spec ordered).toZoneNode.zone.SeparatesSameLoc := by
  intro v' hsat y₁ y₂ hloc hvEq
  have hp := gadgetZ'_props_of_satVal hsat
  have hy₁ := (mem_gadgetZ'Spec_vars_iff ordered y₁.1).1 y₁.2
  have hy₂ := (mem_gadgetZ'Spec_vars_iff ordered y₂.1).1 y₂.2
  let b₁ := y₁.1.2 / 3; let j₁ := y₁.1.2 % 3
  let b₂ := y₂.1.2 / 3; let j₂ := y₂.1.2 % 3
  have hb₁ : b₁ < ordered.length + 2 := by omega
  have hj₁ : j₁ < 3 := by omega
  have hb₂ : b₂ < ordered.length + 2 := by omega
  have hj₂ : j₂ < 3 := by omega
  have hbox₁ := hp.box b₁ j₁ hb₁ hj₁
  have hbox₂ := hp.box b₂ j₂ hb₂ hj₂
  have hlo₁ : 14 * (b₁ : ℝ) + 3 * (j₁ : ℝ) ≤ v' y₁ ∧ v' y₁ ≤ 14 * (b₁ : ℝ) + 3 * (j₁ : ℝ) + 2 := by
    rcases hy₁.1 with hq | hq
    · have hEq : y₁ = z'Var ordered 0 b₁ j₁ (Or.inl rfl) hb₁ hj₁ :=
        Subtype.ext (Prod.ext hq (by dsimp [z'Var, b₁, j₁]; omega))
      rw [hEq]; exact ⟨hbox₁.1, le_trans hbox₁.2.1 hbox₁.2.2⟩
    · have hEq : y₁ = z'Var ordered 1 b₁ j₁ (Or.inr rfl) hb₁ hj₁ :=
        Subtype.ext (Prod.ext hq (by dsimp [z'Var, b₁, j₁]; omega))
      rw [hEq]; exact ⟨le_trans hbox₁.1 hbox₁.2.1, hbox₁.2.2⟩
  have hlo₂ : 14 * (b₂ : ℝ) + 3 * (j₂ : ℝ) ≤ v' y₂ ∧ v' y₂ ≤ 14 * (b₂ : ℝ) + 3 * (j₂ : ℝ) + 2 := by
    rcases hy₂.1 with hq | hq
    · have hEq : y₂ = z'Var ordered 0 b₂ j₂ (Or.inl rfl) hb₂ hj₂ :=
        Subtype.ext (Prod.ext hq (by dsimp [z'Var, b₂, j₂]; omega))
      rw [hEq]; exact ⟨hbox₂.1, le_trans hbox₂.2.1 hbox₂.2.2⟩
    · have hEq : y₂ = z'Var ordered 1 b₂ j₂ (Or.inr rfl) hb₂ hj₂ :=
        Subtype.ext (Prod.ext hq (by dsimp [z'Var, b₂, j₂]; omega))
      rw [hEq]; exact ⟨le_trans hbox₂.1 hbox₂.2.1, hbox₂.2.2⟩
  have hdiff1 : (14 * b₁ + 3 * j₁ : ℤ) ≤ (14 * b₂ + 3 * j₂ : ℤ) + 2 := by
    have : (14 * (b₁ : ℝ) + 3 * (j₁ : ℝ)) ≤ 14 * (b₂ : ℝ) + 3 * (j₂ : ℝ) + 2 := by linarith
    exact_mod_cast this
  have hdiff2 : (14 * b₂ + 3 * j₂ : ℤ) ≤ (14 * b₁ + 3 * j₁ : ℤ) + 2 := by
    have : (14 * (b₂ : ℝ) + 3 * (j₂ : ℝ)) ≤ 14 * (b₁ : ℝ) + 3 * (j₁ : ℝ) + 2 := by linarith
    exact_mod_cast this
  have hbEq : b₁ = b₂ := by omega
  have hjEq : j₁ = j₂ := by omega
  have hidxEq : y₁.1.2 = y₂.1.2 := by dsimp only [b₁, j₁, b₂, j₂] at hbEq hjEq; omega
  exact Subtype.ext (Prod.ext hloc hidxEq)

/-! ### Lemma C.7 (`lem:assignval`), Lemma C.8 (`lem:oneclause`), Lemma C.9 (`lem:zfalcl`),
    and Lemma C.10 (`lem:z'assign`) -/

/-- Decoded Boolean assignment `α_{v'}` extracted from a valuation `v'` of `Z'_φ`
(`main.tex:1734-1738`): `α_{v'}(p) = true` iff some occurrence of `p` has `y^i_j - x^i_j > 1`. -/
noncomputable def assignOfVal (ordered : CNF ℕ)
    (v' : {y // y ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars} → ℝ) (p : ℕ) : Bool := by
  classical
  exact decide (∃ (i : ℕ) (hi : i < ordered.length) (j : ℕ) (hj : j < ordered[i].length)
    (hj3 : j < 3), (ordered[i][j]).1 = p ∧
      1 < v' (z'Var ordered 1 (i + 1) j (Or.inr rfl) (by omega) hj3) -
          v' (z'Var ordered 0 (i + 1) j (Or.inl rfl) (by omega) hj3))

/-- **Lemma C.7 (`lem:assignval`, `main.tex:1740-1745`)**: for every valuation `v' ∈ ⟦Z'_φ⟧`,
the assignment `α_{v'}` is consistent across all occurrences of every variable: for every clause
`i` and literal position `j`, `α_{v'}(var(l^i_j)) = true ↔ y^i_j - x^i_j > 1`. -/
theorem assignval_wellDefined {ordered : CNF ℕ}
    {v' : {y // y ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars} → ℝ}
    (hsat : (gadgetZ'Spec ordered).toZoneNode.zone.SatVal v')
    {i j : ℕ} (hi : i < ordered.length) (hj : j < ordered[i].length) (hj3 : j < 3) :
    assignOfVal ordered v' (ordered[i][j]).1 = true ↔
      1 < v' (z'Var ordered 1 (i + 1) j (Or.inr rfl) (by omega) hj3) -
          v' (z'Var ordered 0 (i + 1) j (Or.inl rfl) (by omega) hj3) := by
  classical
  have hp := gadgetZ'_props_of_satVal hsat
  simp only [assignOfVal, decide_eq_true_eq]
  constructor
  · rintro ⟨i', hi', j', hj', hj3', hvarEq, hgt⟩
    have hlink := hp.link i' i hi' hi j' j hj' hj hj3' hj3 hvarEq
    linarith
  · intro hgt
    exact ⟨i, hi, j, hj, hj3, rfl, hgt⟩

/-- Half-chain rigidity helper for Lemma C.8: any six variables `(b_r, j_r), (b'_r, j'_r)`
(`r = 1, 2, 3`) of `Z'_φ` satisfying `0 ≤ y_r - x_r ≤ 2` and `1 ≤ x_{r+1} - y_r ≤ 5` must come
from a single block `b` in exact order `j = 0, 1, 2`. -/
private theorem oneclause_half_rigid {ordered : CNF ℕ}
    {v' : {y // y ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars} → ℝ}
    (hp : GadgetZ'Props ordered v')
    {b₁ b'₁ b₂ b'₂ b₃ b'₃ j₁ j'₁ j₂ j'₂ j₃ j'₃ : ℕ}
    (hb₁ : b₁ < ordered.length + 2) (hb'₁ : b'₁ < ordered.length + 2)
    (hb₂ : b₂ < ordered.length + 2) (hb'₂ : b'₂ < ordered.length + 2)
    (hb₃ : b₃ < ordered.length + 2) (hb'₃ : b'₃ < ordered.length + 2)
    (hj₁ : j₁ < 3) (hj'₁ : j'₁ < 3) (hj₂ : j₂ < 3) (hj'₂ : j'₂ < 3)
    (hj₃ : j₃ < 3) (hj'₃ : j'₃ < 3)
    (hd₁ : 0 ≤ v' (z'Var ordered 1 b'₁ j'₁ (Or.inr rfl) hb'₁ hj'₁) -
        v' (z'Var ordered 0 b₁ j₁ (Or.inl rfl) hb₁ hj₁) ∧
      v' (z'Var ordered 1 b'₁ j'₁ (Or.inr rfl) hb'₁ hj'₁) -
        v' (z'Var ordered 0 b₁ j₁ (Or.inl rfl) hb₁ hj₁) ≤ 2)
    (hd₂ : 0 ≤ v' (z'Var ordered 1 b'₂ j'₂ (Or.inr rfl) hb'₂ hj'₂) -
        v' (z'Var ordered 0 b₂ j₂ (Or.inl rfl) hb₂ hj₂) ∧
      v' (z'Var ordered 1 b'₂ j'₂ (Or.inr rfl) hb'₂ hj'₂) -
        v' (z'Var ordered 0 b₂ j₂ (Or.inl rfl) hb₂ hj₂) ≤ 2)
    (hd₃ : 0 ≤ v' (z'Var ordered 1 b'₃ j'₃ (Or.inr rfl) hb'₃ hj'₃) -
        v' (z'Var ordered 0 b₃ j₃ (Or.inl rfl) hb₃ hj₃) ∧
      v' (z'Var ordered 1 b'₃ j'₃ (Or.inr rfl) hb'₃ hj'₃) -
        v' (z'Var ordered 0 b₃ j₃ (Or.inl rfl) hb₃ hj₃) ≤ 2)
    (hg₁ : 1 ≤ v' (z'Var ordered 0 b₂ j₂ (Or.inl rfl) hb₂ hj₂) -
        v' (z'Var ordered 1 b'₁ j'₁ (Or.inr rfl) hb'₁ hj'₁) ∧
      v' (z'Var ordered 0 b₂ j₂ (Or.inl rfl) hb₂ hj₂) -
        v' (z'Var ordered 1 b'₁ j'₁ (Or.inr rfl) hb'₁ hj'₁) ≤ 5)
    (hg₂ : 1 ≤ v' (z'Var ordered 0 b₃ j₃ (Or.inl rfl) hb₃ hj₃) -
        v' (z'Var ordered 1 b'₂ j'₂ (Or.inr rfl) hb'₂ hj'₂) ∧
      v' (z'Var ordered 0 b₃ j₃ (Or.inl rfl) hb₃ hj₃) -
        v' (z'Var ordered 1 b'₂ j'₂ (Or.inr rfl) hb'₂ hj'₂) ≤ 5) :
    b'₁ = b₁ ∧ b₂ = b₁ ∧ b'₂ = b₁ ∧ b₃ = b₁ ∧ b'₃ = b₁ ∧
    j₁ = 0 ∧ j'₁ = 0 ∧ j₂ = 1 ∧ j'₂ = 1 ∧ j₃ = 2 ∧ j'₃ = 2 := by
  have hpair : ∀ {b b' j j' : ℕ} (hb : b < ordered.length + 2) (hb' : b' < ordered.length + 2)
      (hj : j < 3) (hj' : j' < 3),
      0 ≤ v' (z'Var ordered 1 b' j' (Or.inr rfl) hb' hj') -
          v' (z'Var ordered 0 b j (Or.inl rfl) hb hj) →
      v' (z'Var ordered 1 b' j' (Or.inr rfl) hb' hj') -
          v' (z'Var ordered 0 b j (Or.inl rfl) hb hj) ≤ 2 →
      b' = b ∧ j ≤ j' := by
    intro b b' j j' hb hb' hj hj' hlo hhi
    have hbx := hp.box b j hb hj
    have hby := hp.box b' j' hb' hj'
    have h1 : (14 * b' + 3 * j' : ℤ) ≤ (14 * b + 3 * j : ℤ) + 4 := by
      have : 14 * (b' : ℝ) + 3 * (j' : ℝ) ≤ 14 * (b : ℝ) + 3 * (j : ℝ) + 4 := by linarith
      exact_mod_cast this
    have h2 : (14 * b + 3 * j : ℤ) ≤ (14 * b' + 3 * j' : ℤ) + 2 := by
      have : 14 * (b : ℝ) + 3 * (j : ℝ) ≤ 14 * (b' : ℝ) + 3 * (j' : ℝ) + 2 := by linarith
      exact_mod_cast this
    have hbEq : b' = b := by omega
    subst hbEq
    exact ⟨rfl, by omega⟩
  have hstep : ∀ {b' b j' j : ℕ} (hb' : b' < ordered.length + 2) (hb : b < ordered.length + 2)
      (hj' : j' < 3) (hj : j < 3),
      1 ≤ v' (z'Var ordered 0 b j (Or.inl rfl) hb hj) -
          v' (z'Var ordered 1 b' j' (Or.inr rfl) hb' hj') →
      v' (z'Var ordered 0 b j (Or.inl rfl) hb hj) -
          v' (z'Var ordered 1 b' j' (Or.inr rfl) hb' hj') ≤ 5 →
      b = b' ∧ j' < j := by
    intro b' b j' j hb' hb hj' hj hlo hhi
    have hby := hp.box b' j' hb' hj'
    have hbx := hp.box b j hb hj
    have h1 : (14 * b + 3 * j : ℤ) ≤ (14 * b' + 3 * j' : ℤ) + 7 := by
      have : 14 * (b : ℝ) + 3 * (j : ℝ) ≤ 14 * (b' : ℝ) + 3 * (j' : ℝ) + 7 := by linarith
      exact_mod_cast this
    have h2 : (14 * b' + 3 * j' : ℤ) ≤ (14 * b + 3 * j : ℤ) + 1 := by
      have : 14 * (b' : ℝ) + 3 * (j' : ℝ) ≤ 14 * (b : ℝ) + 3 * (j : ℝ) + 1 := by linarith
      exact_mod_cast this
    have hbEq : b = b' := by omega
    subst hbEq
    have hjLe : j' ≤ j := by omega
    have hjNe : j' ≠ j := by
      rintro rfl
      have hsame := hp.box b j' hb hj'
      linarith
    exact ⟨rfl, lt_of_le_of_ne hjLe hjNe⟩
  obtain ⟨hb1', hj1Le⟩ := hpair hb₁ hb'₁ hj₁ hj'₁ hd₁.1 hd₁.2
  obtain ⟨hb2, hj12⟩ := hstep hb'₁ hb₂ hj'₁ hj₂ hg₁.1 hg₁.2
  obtain ⟨hb2', hj2Le⟩ := hpair hb₂ hb'₂ hj₂ hj'₂ hd₂.1 hd₂.2
  obtain ⟨hb3, hj23⟩ := hstep hb'₂ hb₃ hj'₂ hj₃ hg₂.1 hg₂.2
  obtain ⟨hb3', hj3Le⟩ := hpair hb₃ hb'₃ hj₃ hj'₃ hd₃.1 hd₃.2
  omega

/-- **Lemma C.8 (`lem:oneclause`, `main.tex:1747-1762`)**: if a location-preserving injection
`r : Var(Z_φ) ↪ Var(Z'_φ)` sends a valuation `v' ∈ ⟦Z'_φ⟧` into `⟦Z_φ⟧`, then either the positive
6-tuple of `Z_φ` maps onto a real positive clause `1 ≤ b⁺ ≤ k` or the negative 6-tuple maps onto
a real negative clause `k + 1 ≤ b⁻ ≤ m` (in exact slot order `j = 0, 1, 2`). -/
theorem oneclause_contains_clause {ordered : CNF ℕ} {k : ℕ}
    {v' : {y // y ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars} → ℝ}
    (hsat' : (gadgetZ'Spec ordered).toZoneNode.zone.SatVal v')
    (r : LocPresInj (gadgetZSpec k ordered.length).toZoneNode (gadgetZ'Spec ordered).toZoneNode)
    (hsatZ : (gadgetZSpec k ordered.length).toZoneNode.zone.SatVal (fun x ↦ v' (r.1 x))) :
    (∃ b, 1 ≤ b ∧ b ≤ k ∧ b < ordered.length + 2 ∧
      ∀ (j : ℕ) (hj : j < 3),
        (r.1 (zVar k ordered.length 0 (j + 1) (Or.inl rfl) (by omega) (by omega))).1 =
          (0, 3 * b + j) ∧
        (r.1 (zVar k ordered.length 1 (j + 1) (Or.inr rfl) (by omega) (by omega))).1 =
          (1, 3 * b + j)) ∨
    (∃ b, k + 1 ≤ b ∧ b ≤ ordered.length ∧ b < ordered.length + 2 ∧
      ∀ (j : ℕ) (hj : j < 3),
        (r.1 (zVar k ordered.length 0 (j + 4) (Or.inl rfl) (by omega) (by omega))).1 =
          (0, 3 * b + j) ∧
        (r.1 (zVar k ordered.length 1 (j + 4) (Or.inr rfl) (by omega) (by omega))).1 =
          (1, 3 * b + j)) := by
  have hpZ := gadgetZ_props_of_satVal hsatZ
  have hpZ' := gadgetZ'_props_of_satVal hsat'
  let m := ordered.length
  let blk (x : {x // x ∈ (gadgetZSpec k m).toZoneNode.zone.vars}) : ℕ := (r.1 x).1.2 / 3
  let slt (x : {x // x ∈ (gadgetZSpec k m).toZoneNode.zone.vars}) : ℕ := (r.1 x).1.2 % 3
  have hblkLt : ∀ x, blk x < m + 2 := fun x ↦ by
    have := (mem_gadgetZ'Spec_vars_iff ordered (r.1 x).1).1 (r.1 x).2
    dsimp only [blk, m]; omega
  have hsltLt : ∀ x, slt x < 3 := fun x ↦ by dsimp only [slt]; omega
  have hrEq : ∀ (q i : ℕ) (hq : q = 0 ∨ q = 1) (h1 : 1 ≤ i) (h6 : i ≤ 6),
      r.1 (zVar k m q i hq h1 h6) =
        z'Var ordered q (blk (zVar k m q i hq h1 h6)) (slt (zVar k m q i hq h1 h6)) hq
          (hblkLt _) (hsltLt _) := by
    intro q i hq h1 h6
    apply Subtype.ext
    apply Prod.ext
    · exact r.2 (zVar k m q i hq h1 h6)
    · dsimp only [blk, slt, z'Var]; omega
  let x1 := zVar k m 0 1 (Or.inl rfl) (by omega) (by omega)
  let y1 := zVar k m 1 1 (Or.inr rfl) (by omega) (by omega)
  let x2 := zVar k m 0 2 (Or.inl rfl) (by omega) (by omega)
  let y2 := zVar k m 1 2 (Or.inr rfl) (by omega) (by omega)
  let x3 := zVar k m 0 3 (Or.inl rfl) (by omega) (by omega)
  let y3 := zVar k m 1 3 (Or.inr rfl) (by omega) (by omega)
  let x4 := zVar k m 0 4 (Or.inl rfl) (by omega) (by omega)
  let y4 := zVar k m 1 4 (Or.inr rfl) (by omega) (by omega)
  let x5 := zVar k m 0 5 (Or.inl rfl) (by omega) (by omega)
  let y5 := zVar k m 1 5 (Or.inr rfl) (by omega) (by omega)
  let x6 := zVar k m 0 6 (Or.inl rfl) (by omega) (by omega)
  let y6 := zVar k m 1 6 (Or.inr rfl) (by omega) (by omega)
  have hposR := oneclause_half_rigid hpZ'
    (hblkLt x1) (hblkLt y1) (hblkLt x2) (hblkLt y2) (hblkLt x3) (hblkLt y3)
    (hsltLt x1) (hsltLt y1) (hsltLt x2) (hsltLt y2) (hsltLt x3) (hsltLt y3)
    (by rw [← hrEq 0 1, ← hrEq 1 1]; have h := hpZ.x_le_y_pos 1 (by omega) (by omega)
        exact ⟨h.1, by linarith [h.2]⟩)
    (by rw [← hrEq 0 2, ← hrEq 1 2]; have h := hpZ.x_le_y_pos 2 (by omega) (by omega)
        exact ⟨h.1, by linarith [h.2]⟩)
    (by rw [← hrEq 0 3, ← hrEq 1 3]; have h := hpZ.x_le_y_pos 3 (by omega) (by omega)
        exact ⟨h.1, by linarith [h.2]⟩)
    (by rw [← hrEq 1 1, ← hrEq 0 2]; exact hpZ.gap_pos 1 (by omega) (by omega))
    (by rw [← hrEq 1 2, ← hrEq 0 3]; exact hpZ.gap_pos 2 (by omega) (by omega))
  have hnegR := oneclause_half_rigid hpZ'
    (hblkLt x4) (hblkLt y4) (hblkLt x5) (hblkLt y5) (hblkLt x6) (hblkLt y6)
    (hsltLt x4) (hsltLt y4) (hsltLt x5) (hsltLt y5) (hsltLt x6) (hsltLt y6)
    (by rw [← hrEq 0 4, ← hrEq 1 4]; have h := hpZ.x_lt_y_neg 4 (by omega) (by omega)
        exact ⟨by linarith [h.1], h.2⟩)
    (by rw [← hrEq 0 5, ← hrEq 1 5]; have h := hpZ.x_lt_y_neg 5 (by omega) (by omega)
        exact ⟨by linarith [h.1], h.2⟩)
    (by rw [← hrEq 0 6, ← hrEq 1 6]; have h := hpZ.x_lt_y_neg 6 (by omega) (by omega)
        exact ⟨by linarith [h.1], h.2⟩)
    (by rw [← hrEq 1 4, ← hrEq 0 5]; exact hpZ.gap_neg 4 (by omega) (by omega))
    (by rw [← hrEq 1 5, ← hrEq 0 6]; exact hpZ.gap_neg 5 (by omega) (by omega))
  rcases hposR with ⟨hby1, hbx2, hby2, hbx3, hby3, hsx1, hsy1, hsx2, hsy2, hsx3, hsy3⟩
  rcases hnegR with ⟨hby4, hbx5, hby5, hbx6, hby6, hsx4, hsy4, hsx5, hsy5, hsx6, hsy6⟩
  set bp := blk x1
  set bn := blk x4
  -- Bound `bp ≤ k` from `y⁺₃ < 14(k+1) - 2`.
  have hbpLe : bp ≤ k := by
    have hsep := hpZ.sep_pos
    change v' (r.1 y3) < _ at hsep
    rw [hrEq 1 3] at hsep
    have hbox := hpZ'.box (blk y3) (slt y3) (hblkLt y3) (hsltLt y3)
    have h1 : 14 * (bp : ℝ) + 6 < 14 * ((k + 1 : ℕ) : ℝ) - 2 := by
      have : (blk y3 : ℝ) = (bp : ℝ) := by exact_mod_cast hby3
      have : (slt y3 : ℝ) = 2 := by exact_mod_cast hsy3
      linarith [hbox.1, hbox.2.1]
    have h2 : (14 * bp + 6 : ℤ) < 14 * (k + 1 : ℤ) - 2 := by
      push_cast at h1 ⊢; exact_mod_cast h1
    omega
  -- Bound `k + 1 ≤ bn` from `14(k+1) - 2 < x⁻₁`.
  have hbnGe : k + 1 ≤ bn := by
    have hsep := hpZ.sep_neg
    change _ < v' (r.1 x4) at hsep
    rw [hrEq 0 4] at hsep
    have hbox := hpZ'.box (blk x4) (slt x4) (hblkLt x4) (hsltLt x4)
    have h1 : 14 * ((k + 1 : ℕ) : ℝ) - 2 < 14 * (bn : ℝ) + 2 := by
      have : (slt x4 : ℝ) = 0 := by exact_mod_cast hsx4
      linarith [hbox.2.1, hbox.2.2]
    have h2 : 14 * (k + 1 : ℤ) - 2 < 14 * (bn : ℤ) + 2 := by
      push_cast at h1 ⊢; exact_mod_cast h1
    omega
  -- Rule out both dummy clauses (`bp = 0 ∧ bn = m + 1`) via `y⁻₃ - x⁺₁ < 14(m+2) - 6`.
  have hnotBothDummy : ¬ (bp = 0 ∧ bn = m + 1) := by
    rintro ⟨hbp0, hbnm⟩
    have hspan := hpZ.span
    change v' (r.1 y6) - v' (r.1 x1) < _ at hspan
    rw [hrEq 1 6, hrEq 0 1] at hspan
    have hpx := (hpZ'.dummy_pos 0 (by omega)).1
    have hny := (hpZ'.dummy_neg 2 (by omega)).2
    have hx1Eq : z'Var ordered 0 (blk x1) (slt x1) (Or.inl rfl) (hblkLt x1) (hsltLt x1) =
        z'Var ordered 0 0 0 (Or.inl rfl) (by omega) (by omega) := by
      apply Subtype.ext; dsimp only [z'Var]; exact Prod.ext rfl (by omega)
    have hy6Eq : z'Var ordered 1 (blk y6) (slt y6) (Or.inr rfl) (hblkLt y6) (hsltLt y6) =
        z'Var ordered 1 (m + 1) 2 (Or.inr rfl) (by omega) (by omega) := by
      apply Subtype.ext; dsimp only [z'Var]; exact Prod.ext rfl (by omega)
    rw [hx1Eq, hy6Eq, hpx, hny] at hspan
    push_cast at hspan
    linarith
  have hbnLt : bn < m + 2 := hblkLt x4
  have hvalAt : ∀ {q i b s : ℕ} (hq : q = 0 ∨ q = 1) (h1 : 1 ≤ i) (h6 : i ≤ 6),
      blk (zVar k m q i hq h1 h6) = b → slt (zVar k m q i hq h1 h6) = s →
      (r.1 (zVar k m q i hq h1 h6)).1 = (q, 3 * b + s) := by
    intro q i b s hq h1 h6 hB hS
    simpa [z'Var, hB, hS] using congrArg Subtype.val (hrEq q i hq h1 h6)
  by_cases hbp0 : bp = 0
  · right
    refine ⟨bn, hbnGe, by omega, hbnLt, fun j hj ↦ ?_⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact ⟨hvalAt (Or.inl rfl) (by omega) (by omega) rfl hsx4,
             hvalAt (Or.inr rfl) (by omega) (by omega) hby4 hsy4⟩
    · exact ⟨hvalAt (Or.inl rfl) (by omega) (by omega) hbx5 hsx5,
             hvalAt (Or.inr rfl) (by omega) (by omega) hby5 hsy5⟩
    · exact ⟨hvalAt (Or.inl rfl) (by omega) (by omega) hbx6 hsx6,
             hvalAt (Or.inr rfl) (by omega) (by omega) hby6 hsy6⟩
  · left
    refine ⟨bp, by omega, hbpLe, hblkLt x1, fun j hj ↦ ?_⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact ⟨hvalAt (Or.inl rfl) (by omega) (by omega) rfl hsx1,
             hvalAt (Or.inr rfl) (by omega) (by omega) hby1 hsy1⟩
    · exact ⟨hvalAt (Or.inl rfl) (by omega) (by omega) hbx2 hsx2,
             hvalAt (Or.inr rfl) (by omega) (by omega) hby2 hsy2⟩
    · exact ⟨hvalAt (Or.inl rfl) (by omega) (by omega) hbx3 hsx3,
             hvalAt (Or.inr rfl) (by omega) (by omega) hby3 hsy3⟩

/-- **Lemma C.9 (`lem:zfalcl`, `main.tex:1764-1775`)**: for any partitioned monotone 3-CNF
`ordered = pos ++ neg` (`k = pos.length`, `m = ordered.length`, `M = 14(m + 2)`) and any valuation
`v' ∈ ⟦Z'_φ⟧`, `v'` is entailed by `Z_φ` iff `α_{v'}` falsifies at least one clause of `ordered`. -/
theorem zfalcl_iff {pos neg : CNF ℕ}
    (hpos : ∀ c ∈ pos, c.length = 3 ∧ IsPositiveClause c)
    (hneg : ∀ c ∈ neg, c.length = 3 ∧ IsNegativeClause c)
    {v' : {y // y ∈ (gadgetZ'Spec (pos ++ neg)).toZoneNode.zone.vars} → ℝ}
    (hsat' : (gadgetZ'Spec (pos ++ neg)).toZoneNode.zone.SatVal v') :
    (∃ (r : LocPresInj (gadgetZSpec pos.length (pos ++ neg).length).toZoneNode
              (gadgetZ'Spec (pos ++ neg)).toZoneNode)
       (v : {x // x ∈ (gadgetZSpec pos.length (pos ++ neg).length).toZoneNode.zone.vars} → ℝ),
        (gadgetZSpec pos.length (pos ++ neg).length).toZoneNode.zone.SatVal v ∧
        ValRegionEquiv (14 * ((pos ++ neg).length + 2)) v (fun x ↦ v' (r.1 x))) ↔
      (pos ++ neg).eval (assignOfVal (pos ++ neg) v') = false := by
  let ordered := pos ++ neg
  let k := pos.length
  let m := ordered.length
  let M := 14 * (m + 2)
  have hlen3 : ∀ i (hi : i < m), ordered[i].length = 3 := by
    intro i hi
    have hmem : ordered[i] ∈ pos ∨ ordered[i] ∈ neg :=
      List.mem_append.1 (List.getElem_mem hi)
    rcases hmem with hp | hn
    · exact (hpos _ hp).1
    · exact (hneg _ hn).1
  have hpolPos : ∀ i (hi : i < k),
      IsPositiveClause (ordered[i]'(by dsimp [ordered, m, k]; simp; omega)) := by
    intro i hi
    have heq : ordered[i]'(by dsimp [ordered, m, k]; simp; omega) = pos[i] :=
      List.getElem_append_left hi
    rw [heq]
    exact (hpos _ (List.getElem_mem hi)).2
  have hpolNeg : ∀ i (hk : k ≤ i) (hi : i < m), IsNegativeClause ordered[i] := by
    intro i hk hi
    have heq : ordered[i] = neg[i - k]'(by dsimp [ordered, m, k] at hi ⊢; simp at hi; omega) :=
      List.getElem_append_right (by omega)
    rw [heq]
    exact (hneg _ (List.getElem_mem _)).2
  constructor
  · rintro ⟨r, v, hsatV, hreg⟩
    -- By region-closedness on `M`-bounded valuations, `v' ∘ r` itself satisfies `Z_φ`!
    have hsatZ : (gadgetZSpec k m).toZoneNode.zone.SatVal (fun x ↦ v' (r.1 x)) := by
      rw [Zone.satVal_iff] at hsatV ⊢
      refine ⟨fun x ↦ (hreg.1 x).2, ?_⟩
      exact (hreg.sat_distGraph_iff (fun x ↦ gadgetZ'_bounded hsat' (r.1 x)) _).1 hsatV.2
    have hpZ := gadgetZ_props_of_satVal hsatZ
    rcases oneclause_contains_clause hsat' r hsatZ with
      ⟨b, hb1, hbk, hbm, hmap⟩ | ⟨b, hbk, hbm, hbm2, hmap⟩
    · -- Real positive clause `i = b - 1 < k` is falsified!
      have hiLt : b - 1 < m := by dsimp [ordered, m, k]; simp; omega
      have hik : b - 1 < k := by omega
      have hbf : ¬ Clause.eval (assignOfVal ordered v') ordered[b - 1] = true := by
        rw [Clause.eval_eq_true_iff]
        rintro ⟨l, hl, heq⟩
        obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.1 hl
        have hj3 : j < 3 := by rw [← hlen3 (b - 1) hiLt]; exact hjLt
        have hlPos : (ordered[b - 1][j]).2 = true := hpolPos (b - 1) hik _ (List.getElem_mem hjLt)
        rw [hlPos, assignval_wellDefined hsat' hiLt hjLt hj3] at heq
        have hdiff := (hpZ.x_le_y_pos (j + 1) (by omega) (by omega)).2
        have hrx : r.1 (zVar k m 0 (j + 1) (Or.inl rfl) (by omega) (by omega)) =
            z'Var ordered 0 (b - 1 + 1) j (Or.inl rfl) (by omega) hj3 := by
          apply Subtype.ext
          simpa [z'Var, show b - 1 + 1 = b by omega] using (hmap j hj3).1
        have hry : r.1 (zVar k m 1 (j + 1) (Or.inr rfl) (by omega) (by omega)) =
            z'Var ordered 1 (b - 1 + 1) j (Or.inr rfl) (by omega) hj3 := by
          apply Subtype.ext
          simpa [z'Var, show b - 1 + 1 = b by omega] using (hmap j hj3).2
        change v' (r.1 _) - v' (r.1 _) ≤ 1 at hdiff
        rw [hrx, hry] at hdiff
        linarith
      cases hev : ordered.eval (assignOfVal ordered v')
      · rfl
      · exfalso
        exact hbf ((CNF.eval_eq_true_iff _ _).1 hev _ (List.getElem_mem hiLt))
    · -- Real negative clause `i = b - 1` (`k ≤ i < m`) is falsified!
      have hiLt : b - 1 < m := by dsimp only [m, ordered]; omega
      have hik : k ≤ b - 1 := by dsimp only [k]; omega
      have hbf : ¬ Clause.eval (assignOfVal ordered v') ordered[b - 1] = true := by
        rw [Clause.eval_eq_true_iff]
        rintro ⟨l, hl, heq⟩
        obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.1 hl
        have hj3 : j < 3 := by rw [← hlen3 (b - 1) hiLt]; exact hjLt
        have hlNeg : (ordered[b - 1][j]).2 = false :=
          hpolNeg (b - 1) hik hiLt _ (List.getElem_mem hjLt)
        rw [hlNeg] at heq
        have hgt := (hpZ.x_lt_y_neg (j + 4) (by omega) (by omega)).1
        have hrx : r.1 (zVar k m 0 (j + 4) (Or.inl rfl) (by omega) (by omega)) =
            z'Var ordered 0 (b - 1 + 1) j (Or.inl rfl) (by omega) hj3 := by
          apply Subtype.ext
          simpa [z'Var, show b - 1 + 1 = b by omega] using (hmap j hj3).1
        have hry : r.1 (zVar k m 1 (j + 4) (Or.inr rfl) (by omega) (by omega)) =
            z'Var ordered 1 (b - 1 + 1) j (Or.inr rfl) (by omega) hj3 := by
          apply Subtype.ext
          simpa [z'Var, show b - 1 + 1 = b by omega] using (hmap j hj3).2
        change 1 < v' (r.1 _) - v' (r.1 _) at hgt
        rw [hrx, hry] at hgt
        have htrue : assignOfVal ordered v' (ordered[b - 1][j]).1 = true :=
          (assignval_wellDefined hsat' hiLt hjLt hj3).2 hgt
        simp [htrue] at heq
      cases hev : ordered.eval (assignOfVal ordered v')
      · rfl
      · exfalso
        exact hbf ((CNF.eval_eq_true_iff _ _).1 hev _ (List.getElem_mem hiLt))
  · -- Converse: some clause `ordered[i]` is falsified by `assignOfVal ordered v'`.
    intro hfalse
    have hexF : ∃ (i : ℕ) (hi : i < (pos ++ neg).length),
        Clause.eval (assignOfVal ordered v') (pos ++ neg)[i] = false := by
      by_contra hall
      push Not at hall
      have htrue : (pos ++ neg).eval (assignOfVal ordered v') = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
        cases h : Clause.eval (assignOfVal ordered v') (pos ++ neg)[i]
        · exact (hall i hi h).elim
        · rfl
      change (pos ++ neg).eval (assignOfVal ordered v') = false at hfalse
      rw [htrue] at hfalse; cases hfalse
    rcases hexF with ⟨i, hi, hclF⟩
    have hpZ' := gadgetZ'_props_of_satVal hsat'
    have hv'nn := ((Zone.satVal_iff _ v').1 hsat').1
    -- Helper constructing a `LocPresInj` mapping `+` to block `bp` and `-` to block `bn`.
    let mkInj (bp bn : ℕ) (hbp : bp < m + 2) (hbn : bn < m + 2) (hne : bp ≠ bn) :
        LocPresInj (gadgetZSpec k m).toZoneNode (gadgetZ'Spec ordered).toZoneNode :=
      ⟨⟨fun x ↦
          let idx := if x.1.2 ≤ 3 then 3 * bp + (x.1.2 - 1) else 3 * bn + (x.1.2 - 4)
          ⟨(x.1.1, idx), by
            have hx := (mem_gadgetZSpec_vars_iff k m x.1).1 x.2
            exact (mem_gadgetZ'Spec_vars_iff ordered _).2
              ⟨hx.1, by dsimp [idx, m]; split_ifs <;> omega⟩⟩,
        fun a b hEq ↦ by
          have ha := (mem_gadgetZSpec_vars_iff k m a.1).1 a.2
          have hb := (mem_gadgetZSpec_vars_iff k m b.1).1 b.2
          have h1 : a.1.1 = b.1.1 := congrArg (fun u ↦ u.1.1) hEq
          have h2 := congrArg (fun u ↦ u.1.2) hEq
          dsimp only at h2
          apply Subtype.ext
          apply Prod.ext h1
          split_ifs at h2 <;> omega⟩,
       fun _ ↦ rfl⟩
    have hmkPos : ∀ (bp bn q j : ℕ) (hbp : bp < m + 2) (hbn : bn < m + 2) (hne : bp ≠ bn)
        (hq : q = 0 ∨ q = 1) (h1 : 1 ≤ j) (h3 : j ≤ 3),
        (mkInj bp bn hbp hbn hne).1 (zVar k m q j hq h1 (by omega)) =
          z'Var (pos ++ neg) q bp (j - 1) hq hbp (by omega) := by
      intro bp bn q j hbp hbn hne hq h1 h3
      apply Subtype.ext
      change (q, if j ≤ 3 then 3 * bp + (j - 1) else 3 * bn + (j - 4)) = (q, 3 * bp + (j - 1))
      simp [h3]
    have hmkNeg : ∀ (bp bn q j : ℕ) (hbp : bp < m + 2) (hbn : bn < m + 2) (hne : bp ≠ bn)
        (hq : q = 0 ∨ q = 1) (h4 : 4 ≤ j) (h6 : j ≤ 6),
        (mkInj bp bn hbp hbn hne).1 (zVar k m q j hq (by omega) h6) =
          z'Var (pos ++ neg) q bn (j - 4) hq hbn (by omega) := by
      intro bp bn q j hbp hbn hne hq h4 h6
      apply Subtype.ext
      change (q, if j ≤ 3 then 3 * bp + (j - 1) else 3 * bn + (j - 4)) = (q, 3 * bn + (j - 4))
      simp [show ¬ j ≤ 3 by omega]
    by_cases hik : i < k
    · -- Case 1: positive clause `i < k` falsified -> use `bp = i + 1`, `bn = m + 1` (dummy neg).
      have hbp1 : i + 1 < m + 2 := by dsimp [m, ordered]; omega
      have hbn1 : m + 1 < m + 2 := by omega
      have hne1 : i + 1 ≠ m + 1 := by dsimp [m, ordered]; omega
      let r := mkInj (i + 1) (m + 1) hbp1 hbn1 hne1
      have hrP := fun q j hq h1 h3 ↦ hmkPos (i + 1) (m + 1) q j hbp1 hbn1 hne1 hq h1 h3
      have hrN := fun q j hq h4 h6 ↦ hmkNeg (i + 1) (m + 1) q j hbp1 hbn1 hne1 hq h4 h6
      have hsatR : (gadgetZSpec k m).toZoneNode.zone.SatVal (fun x ↦ v' (r.1 x)) := by
        apply gadgetZ_satVal_of_props (fun x ↦ hv'nn (r.1 x))
        have hposF : ∀ (j : ℕ) (hj : j < 3),
            v' (z'Var (pos ++ neg) 1 (i + 1) j (Or.inr rfl) (by omega) hj) -
              v' (z'Var (pos ++ neg) 0 (i + 1) j (Or.inl rfl) (by omega) hj) ≤ 1 := by
          intro j hj
          by_contra hgt; push Not at hgt
          have hjLt : j < (pos ++ neg)[i].length := by rw [hlen3 i hi]; exact hj
          have htr := (assignval_wellDefined hsat' hi hjLt hj).2 hgt
          have hlPos := hpolPos i hik _ (List.getElem_mem hjLt)
          have hsatCl : Clause.eval (assignOfVal ordered v') (pos ++ neg)[i] = true :=
            (Clause.eval_eq_true_iff _ _).2
              ⟨(pos ++ neg)[i][j], List.getElem_mem hjLt, by rw [htr, hlPos]⟩
          simp [hsatCl] at hclF
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j h1 h3
          have hj : j - 1 < 3 := by omega
          have hbox := hpZ'.box (i + 1) (j - 1) (by omega) hj
          rw [hrP 0 j (Or.inl rfl) h1 h3, hrP 1 j (Or.inr rfl) h1 h3]
          exact ⟨by linarith [hbox.2.1], hposF (j - 1) hj⟩
        · intro j h4 h6
          have hdn := hpZ'.dummy_neg (j - 4) (by omega)
          rw [hrN 0 j (Or.inl rfl) h4 h6, hrN 1 j (Or.inr rfl) h4 h6, hdn.1, hdn.2]
          constructor <;> linarith
        · intro j h1 h2
          have hbox1 := hpZ'.box (i + 1) (j - 1) (by omega) (by omega)
          have hbox2 := hpZ'.box (i + 1) j (by omega) (by omega)
          rw [hrP 1 j (Or.inr rfl) h1 (by omega),
              hrP 0 (j + 1) (Or.inl rfl) (by omega) (by omega)]
          have hsub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
          simp only [hsub]
          have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
            exact_mod_cast (show j - 1 + 1 = j by omega)
          constructor <;> linarith [hbox1.1, hbox1.2.1, hbox1.2.2, hbox2.1, hbox2.2.1, hbox2.2.2]
        · intro j h4 h5
          have hdn1 := hpZ'.dummy_neg (j - 4) (by omega)
          have hdn2 := hpZ'.dummy_neg (j - 3) (by omega)
          rw [hrN 1 j (Or.inr rfl) h4 (by omega),
              hrN 0 (j + 1) (Or.inl rfl) (by omega) (by omega)]
          have hsub : j + 1 - 4 = j - 3 := by omega
          simp only [hsub]
          have hcast : ((j - 4 : ℕ) : ℝ) + 1 = ((j - 3 : ℕ) : ℝ) := by
            exact_mod_cast (show j - 4 + 1 = j - 3 by omega)
          constructor <;> linarith [hdn1.2, hdn2.1]
        · rw [hrP 1 3 (Or.inr rfl) (by omega) (by omega)]
          have hbox := hpZ'.box (i + 1) 2 (by omega) (by omega)
          have hikR : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show i + 1 ≤ k by omega)
          push_cast at hbox hikR ⊢; linarith [hbox.2.2]
        · rw [hrN 0 4 (Or.inl rfl) (by omega) (by omega), (hpZ'.dummy_neg 0 (by omega)).1]
          have hkm : (k : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (show k ≤ m by dsimp [ordered, m, k]; simp)
          push_cast at hkm ⊢; linarith
        · rw [hrP 0 1 (Or.inl rfl) (by omega) (by omega),
              hrN 1 6 (Or.inr rfl) (by omega) (by omega), (hpZ'.dummy_neg 2 (by omega)).2]
          have hbox := hpZ'.box (i + 1) 0 (by omega) (by omega)
          have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i + 1 by omega)
          push_cast at hbox hi1 ⊢; linarith [hbox.1]
      exact ⟨r, fun x ↦ v' (r.1 x), hsatR, ValRegionEquiv.refl M fun x ↦ hv'nn (r.1 x)⟩
    · -- Case 2: negative clause `k ≤ i < m` falsified -> use `bp = 0` (dummy pos), `bn = i + 1`.
      have hbp2 : 0 < m + 2 := by omega
      have hbn2 : i + 1 < m + 2 := by dsimp [m, ordered]; omega
      have hne2 : 0 ≠ i + 1 := by omega
      let r := mkInj 0 (i + 1) hbp2 hbn2 hne2
      have hrP := fun q j hq h1 h3 ↦ hmkPos 0 (i + 1) q j hbp2 hbn2 hne2 hq h1 h3
      have hrN := fun q j hq h4 h6 ↦ hmkNeg 0 (i + 1) q j hbp2 hbn2 hne2 hq h4 h6
      have hsatR : (gadgetZSpec k m).toZoneNode.zone.SatVal (fun x ↦ v' (r.1 x)) := by
        apply gadgetZ_satVal_of_props (fun x ↦ hv'nn (r.1 x))
        have hnegF : ∀ (j : ℕ) (hj : j < 3),
            1 < v' (z'Var (pos ++ neg) 1 (i + 1) j (Or.inr rfl) (by omega) hj) -
              v' (z'Var (pos ++ neg) 0 (i + 1) j (Or.inl rfl) (by omega) hj) := by
          intro j hj
          by_contra hle; push Not at hle
          have hjLt : j < (pos ++ neg)[i].length := by rw [hlen3 i hi]; exact hj
          have hfl : assignOfVal ordered v' ((pos ++ neg)[i][j]).1 = false := by
            cases hb : assignOfVal ordered v' ((pos ++ neg)[i][j]).1
            · rfl
            · exact (not_lt_of_ge hle ((assignval_wellDefined hsat' hi hjLt hj).1 hb)).elim
          have hlNeg := hpolNeg i (by omega) hi _ (List.getElem_mem hjLt)
          have hsatCl : Clause.eval (assignOfVal ordered v') (pos ++ neg)[i] = true :=
            (Clause.eval_eq_true_iff _ _).2
              ⟨(pos ++ neg)[i][j], List.getElem_mem hjLt, by rw [hfl, hlNeg]⟩
          simp [hsatCl] at hclF
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j h1 h3
          have hdp := hpZ'.dummy_pos (j - 1) (by omega)
          rw [hrP 0 j (Or.inl rfl) h1 h3, hrP 1 j (Or.inr rfl) h1 h3, hdp.1, hdp.2]
          constructor <;> linarith
        · intro j h4 h6
          have hj : j - 4 < 3 := by omega
          have hbox := hpZ'.box (i + 1) (j - 4) (by omega) hj
          rw [hrN 0 j (Or.inl rfl) h4 h6, hrN 1 j (Or.inr rfl) h4 h6]
          exact ⟨hnegF (j - 4) hj, by linarith [hbox.1, hbox.2.2]⟩
        · intro j h1 h2
          have hdp1 := hpZ'.dummy_pos (j - 1) (by omega)
          have hdp2 := hpZ'.dummy_pos j (by omega)
          rw [hrP 1 j (Or.inr rfl) h1 (by omega),
              hrP 0 (j + 1) (Or.inl rfl) (by omega) (by omega)]
          have hsub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
          simp only [hsub, hdp1.2, hdp2.1]
          have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
            exact_mod_cast (show j - 1 + 1 = j by omega)
          constructor <;> linarith
        · intro j h4 h5
          have hbox1 := hpZ'.box (i + 1) (j - 4) (by omega) (by omega)
          have hbox2 := hpZ'.box (i + 1) (j - 3) (by omega) (by omega)
          rw [hrN 1 j (Or.inr rfl) h4 (by omega),
              hrN 0 (j + 1) (Or.inl rfl) (by omega) (by omega)]
          have hsub : j + 1 - 4 = j - 3 := by omega
          simp only [hsub]
          have hcast : ((j - 4 : ℕ) : ℝ) + 1 = ((j - 3 : ℕ) : ℝ) := by
            exact_mod_cast (show j - 4 + 1 = j - 3 by omega)
          constructor <;> linarith [hbox1.1, hbox1.2.1, hbox1.2.2, hbox2.1, hbox2.2.1, hbox2.2.2]
        · rw [hrP 1 3 (Or.inr rfl) (by omega) (by omega), (hpZ'.dummy_pos 2 (by omega)).2]
          push_cast; linarith
        · rw [hrN 0 4 (Or.inl rfl) (by omega) (by omega)]
          have hbox := hpZ'.box (i + 1) 0 (by omega) (by omega)
          have hki : ((k + 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show k + 1 ≤ i + 1 by omega)
          push_cast at hbox hki ⊢; linarith [hbox.1]
        · rw [hrP 0 1 (Or.inl rfl) (by omega) (by omega),
              hrN 1 6 (Or.inr rfl) (by omega) (by omega), (hpZ'.dummy_pos 0 (by omega)).1]
          have hbox := hpZ'.box (i + 1) 2 (by omega) (by omega)
          have him : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (show i + 1 ≤ m by dsimp [m, ordered]; omega)
          push_cast at hbox him ⊢; linarith [hbox.2.2]
      exact ⟨r, fun x ↦ v' (r.1 x), hsatR, ValRegionEquiv.refl M fun x ↦ hv'nn (r.1 x)⟩

/-- Constructive valuation `v'_α ∈ ⟦Z'_φ⟧` realizing a Boolean assignment `α : ℕ → Bool`
(`main.tex:1781-1788`). -/
def valOfAssign (ordered : CNF ℕ) (α : ℕ → Bool)
    (y : {y // y ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars}) : ℝ :=
  let b := y.1.2 / 3
  let j := y.1.2 % 3
  if y.1.1 = 0 then
    (14 * b + 3 * j : ℝ)
  else if b = 0 then
    (3 * j : ℝ)
  else if b = ordered.length + 1 then
    (14 * b + 3 * j + 2 : ℝ)
  else
    let p := ((ordered.getD (b - 1) []).getD j (0, true)).1
    if α p then (14 * b + 3 * j + 2 : ℝ) else (14 * b + 3 * j : ℝ)

/-- **Lemma C.10 (`lem:z'assign`, `main.tex:1777-1788`)**: for every Boolean assignment `α`,
`valOfAssign ordered α` satisfies `Z'_φ` and decodes back to `α` on every variable appearing in
`ordered`. -/
theorem z'assign_exists {ordered : CNF ℕ} (hlen3 : ∀ c ∈ ordered, c.length = 3) (α : ℕ → Bool) :
    (gadgetZ'Spec ordered).toZoneNode.zone.SatVal (valOfAssign ordered α) ∧
    ∀ i (hi : i < ordered.length) (j : ℕ) (hj : j < ordered[i].length),
      assignOfVal ordered (valOfAssign ordered α) (ordered[i][j]).1 = α (ordered[i][j]).1 := by
  let m := ordered.length
  have hval_x : ∀ (b j : ℕ) (hb : b < m + 2) (hj : j < 3),
      valOfAssign ordered α (z'Var ordered 0 b j (Or.inl rfl) hb hj) = (14 * b + 3 * j : ℝ) := by
    intro b j hb hj
    simp [valOfAssign, z'Var, show (3 * b + j) / 3 = b by omega, show (3 * b + j) % 3 = j by omega]
  have hval_y0 : ∀ (j : ℕ) (hj : j < 3),
      valOfAssign ordered α (z'Var ordered 1 0 j (Or.inr rfl) (by omega) hj) = (3 * j : ℝ) := by
    intro j hj
    simp [valOfAssign, z'Var, show j / 3 = 0 by omega, show j % 3 = j by omega]
  have hval_yn : ∀ (j : ℕ) (hj : j < 3),
      valOfAssign ordered α (z'Var ordered 1 (m + 1) j (Or.inr rfl) (by omega) hj) =
        (14 * ((m + 1 : ℕ) : ℝ) + 3 * j + 2 : ℝ) := by
    intro j hj
    simp [valOfAssign, z'Var, m,
      show (3 * (ordered.length + 1) + j) / 3 = ordered.length + 1 by omega,
      show (3 * (ordered.length + 1) + j) % 3 = j by omega]
  have hval_yi : ∀ (i j : ℕ) (hi : i < m) (hj : j < 3),
      valOfAssign ordered α (z'Var ordered 1 (i + 1) j (Or.inr rfl) (by omega) hj) =
        if α ((ordered[i][j]'(by rw [hlen3 _ (List.getElem_mem hi)]; exact hj)).1)
        then (14 * ((i + 1 : ℕ) : ℝ) + 3 * j + 2 : ℝ)
        else (14 * ((i + 1 : ℕ) : ℝ) + 3 * j : ℝ) := by
    intro i j hi hj
    have hjLt : j < ordered[i].length := by rw [hlen3 _ (List.getElem_mem hi)]; exact hj
    simp only [valOfAssign, z'Var, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      show (3 * (i + 1) + j) / 3 = i + 1 by omega, show (3 * (i + 1) + j) % 3 = j by omega,
      show i + 1 ≠ 0 by omega, show i + 1 ≠ ordered.length + 1 by omega, Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.getElem?_eq_getElem hjLt]
  have hsat : (gadgetZ'Spec ordered).toZoneNode.zone.SatVal (valOfAssign ordered α) := by
    rw [ZoneNodeSpec.satVal_iff]
    refine ⟨fun y ↦ ?_, fun c hc a b ha hb ↦ ?_⟩
    · dsimp only [valOfAssign]; split_ifs <;> positivity
    · have hOpt : ∀ (z : Option {y // y ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars})
          (q b0 j0 : ℕ) (hq : q = 0 ∨ q = 1) (hb0 : b0 < m + 2) (hj0 : j0 < 3),
          z.map Subtype.val = some (q, 3 * b0 + j0) →
          z = some (z'Var ordered q b0 j0 hq hb0 hj0) := by
        intro z q b0 j0 hq hb0 hj0 hz
        cases z with
        | none => cases hz
        | some u =>
          simp only [Option.map_some, Option.some.injEq] at hz
          exact congrArg some (Subtype.ext hz)
      have hNone : ∀ (z : Option {y // y ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars}),
          z.map Subtype.val = none → z = none := fun z hz ↦ by cases z <;> simp_all
      have hUB : ∀ {q b0 j0 : ℕ} {hq : q = 0 ∨ q = 1} {hb0 : b0 < m + 2} {hj0 : j0 < 3} {k0 : ℤ},
          a.map Subtype.val = none → b.map Subtype.val = some (q, 3 * b0 + j0) →
          valOfAssign ordered α (z'Var ordered q b0 j0 hq hb0 hj0) ≤ (k0 : ℝ) →
          (diffConstraintBound false k0).Sat
            (DistGraph.evalVal (valOfAssign ordered α) b -
              DistGraph.evalVal (valOfAssign ordered α) a) := by
        intro q b0 j0 hq hb0 hj0 k0 ha' hb' h
        rw [hNone a ha', hOpt b q b0 j0 hq hb0 hj0 hb', diffConstraintBound_false,
          DistGraph.evalVal_none, DistGraph.evalVal_some, sub_zero, Bound.sat_finite_le]
        exact h
      have hLB : ∀ {q b0 j0 : ℕ} {hq : q = 0 ∨ q = 1} {hb0 : b0 < m + 2} {hj0 : j0 < 3} {k0 : ℤ},
          a.map Subtype.val = some (q, 3 * b0 + j0) → b.map Subtype.val = none →
          -(valOfAssign ordered α (z'Var ordered q b0 j0 hq hb0 hj0)) ≤ (k0 : ℝ) →
          (diffConstraintBound false k0).Sat
            (DistGraph.evalVal (valOfAssign ordered α) b -
              DistGraph.evalVal (valOfAssign ordered α) a) := by
        intro q b0 j0 hq hb0 hj0 k0 ha' hb' h
        rw [hOpt a q b0 j0 hq hb0 hj0 ha', hNone b hb', diffConstraintBound_false,
          DistGraph.evalVal_none, DistGraph.evalVal_some, zero_sub, Bound.sat_finite_le]
        exact h
      have hDF : ∀ {q₁ b₁ j₁ q₂ b₂ j₂ : ℕ} {hq₁ : q₁ = 0 ∨ q₁ = 1} {hb₁ : b₁ < m + 2} {hj₁ : j₁ < 3}
          {hq₂ : q₂ = 0 ∨ q₂ = 1} {hb₂ : b₂ < m + 2} {hj₂ : j₂ < 3} {k0 : ℤ},
          a.map Subtype.val = some (q₁, 3 * b₁ + j₁) →
          b.map Subtype.val = some (q₂, 3 * b₂ + j₂) →
          valOfAssign ordered α (z'Var ordered q₂ b₂ j₂ hq₂ hb₂ hj₂) -
            valOfAssign ordered α (z'Var ordered q₁ b₁ j₁ hq₁ hb₁ hj₁) ≤ (k0 : ℝ) →
          (diffConstraintBound false k0).Sat
            (DistGraph.evalVal (valOfAssign ordered α) b -
              DistGraph.evalVal (valOfAssign ordered α) a) := by
        intro q₁ b₁ j₁ q₂ b₂ j₂ hq₁ hb₁ hj₁ hq₂ hb₂ hj₂ k0 ha' hb' h
        rw [hOpt a q₁ b₁ j₁ hq₁ hb₁ hj₁ ha', hOpt b q₂ b₂ j₂ hq₂ hb₂ hj₂ hb',
          diffConstraintBound_false, DistGraph.evalVal_some, DistGraph.evalVal_some,
          Bound.sat_finite_le]
        exact h
      rw [mem_gadgetZ'Spec_edges_iff] at hc
      rcases hc with ((hc1 | hc2) | hc3) | hc4
      · -- Dummy positive edges
        rw [mem_gadgetZ'DummyPosEdges_iff] at hc1
        rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hUB (b0 := 0) (j0 := 0) (hq := Or.inl rfl) (hb0 := by omega) (hj0 := by omega)
            ha hb (by rw [hval_x]; norm_num)
        · exact hLB (b0 := 0) (j0 := 0) (hq := Or.inl rfl) (hb0 := by omega) (hj0 := by omega)
            ha hb (by rw [hval_x]; norm_num)
        · exact hUB (b0 := 0) (j0 := 0) (hq := Or.inr rfl) (hb0 := by omega) (hj0 := by omega)
            ha hb (by rw [hval_y0]; norm_num)
        · exact hLB (b0 := 0) (j0 := 0) (hq := Or.inr rfl) (hb0 := by omega) (hj0 := by omega)
            ha hb (by rw [hval_y0]; norm_num)
        · exact hUB (b0 := 0) (j0 := 1) (hq := Or.inl rfl) (hb0 := by omega) (hj0 := by omega)
            ha hb (by rw [hval_x]; norm_num)
        · exact hLB (b0 := 0) (j0 := 1) (hq := Or.inl rfl) (hb0 := by omega) (hj0 := by omega)
            ha hb (by rw [hval_x]; norm_num)
        · exact hUB (b0 := 0) (j0 := 1) (hq := Or.inr rfl) (hb0 := by omega) (hj0 := by omega)
            ha hb (by rw [hval_y0]; norm_num)
        · exact hLB (b0 := 0) (j0 := 1) (hq := Or.inr rfl) (hb0 := by omega) (hj0 := by omega)
            ha hb (by rw [hval_y0]; norm_num)
        · exact hUB (b0 := 0) (j0 := 2) (hq := Or.inl rfl) (hb0 := by omega) (hj0 := by omega)
            ha hb (by rw [hval_x]; norm_num)
        · exact hLB (b0 := 0) (j0 := 2) (hq := Or.inl rfl) (hb0 := by omega) (hj0 := by omega)
            ha hb (by rw [hval_x]; norm_num)
        · exact hUB (b0 := 0) (j0 := 2) (hq := Or.inr rfl) (hb0 := by omega) (hj0 := by omega)
            ha hb (by rw [hval_y0]; norm_num)
        · exact hLB (b0 := 0) (j0 := 2) (hq := Or.inr rfl) (hb0 := by omega) (hj0 := by omega)
            ha hb (by rw [hval_y0]; norm_num)
      · -- Dummy negative edges
        rcases (mem_gadgetZ'DummyNegEdges_iff m c).1 hc2 with ⟨j, hj, hc2'⟩
        rw [mem_gadgetZ'DummyNegSlotEdges_iff] at hc2'
        rcases hc2' with rfl | rfl | rfl | rfl
        · exact hUB (hq := Or.inl rfl) (hb0 := by omega) (hj0 := hj) ha hb
            (by rw [hval_x]; push_cast; linarith)
        · exact hLB (hq := Or.inl rfl) (hb0 := by omega) (hj0 := hj) ha hb
            (by rw [hval_x]; push_cast; linarith)
        · exact hUB (hq := Or.inr rfl) (hb0 := by omega) (hj0 := hj) ha hb
            (by rw [hval_yn]; push_cast; linarith)
        · exact hLB (hq := Or.inr rfl) (hb0 := by omega) (hj0 := hj) ha hb
            (by rw [hval_yn]; push_cast; linarith)
      · -- Clause box edges
        rcases (mem_gadgetZ'AllClauseEdges_iff m c).1 hc3 with ⟨i, hi, j, hj, hc3''⟩
        rw [mem_gadgetZ'ClauseSlotEdges_iff] at hc3''
        rcases hc3'' with rfl | rfl | rfl | rfl | rfl
        · exact hUB (hq := Or.inl rfl) (hb0 := by omega) (hj0 := hj) ha hb
            (by rw [hval_x]; push_cast; linarith)
        · exact hLB (hq := Or.inl rfl) (hb0 := by omega) (hj0 := hj) ha hb
            (by rw [hval_x]; push_cast; linarith)
        · exact hUB (hq := Or.inr rfl) (hb0 := by omega) (hj0 := hj) ha hb
            (by rw [hval_yi i j hi hj]; split_ifs <;> (push_cast; linarith))
        · exact hLB (hq := Or.inr rfl) (hb0 := by omega) (hj0 := hj) ha hb
            (by rw [hval_yi i j hi hj]; split_ifs <;> (push_cast; linarith))
        · exact hDF (hq₁ := Or.inr rfl) (hb₁ := by omega) (hj₁ := hj) (hq₂ := Or.inl rfl)
            (hb₂ := by omega) (hj₂ := hj) ha hb
            (by rw [hval_x, hval_yi i j hi hj]; split_ifs <;> (push_cast; linarith))
      · -- Equal-variable link edges
        rcases (mem_gadgetZ'LinkEdges_iff ordered c).1 hc4 with ⟨o₁, ho₁, o₂, ho₂, hc4'⟩
        rcases (mem_gadgetOccurrences_iff ordered o₁).1 ho₁ with ⟨i₁, hi₁, j₁, hj₁Lt, rfl⟩
        rcases (mem_gadgetOccurrences_iff ordered o₂).1 ho₂ with ⟨i₂, hi₂, j₂, hj₂Lt, rfl⟩
        have hj₁ : j₁ < 3 := by rw [← hlen3 _ (List.getElem_mem hi₁)]; exact hj₁Lt
        have hj₂ : j₂ < 3 := by rw [← hlen3 _ (List.getElem_mem hi₂)]; exact hj₂Lt
        rcases (mem_gadgetZ'PairLinkEdges_iff _ _ c).1 hc4' with ⟨hvarEq, hdisj⟩
        dsimp only at hvarEq hdisj
        rcases hdisj with rfl | rfl | rfl | rfl <;> dsimp only at ha hb ⊢
        · exact hDF (hq₁ := Or.inl rfl) (hb₁ := by omega) (hj₁ := hj₁) (hq₂ := Or.inl rfl)
            (hb₂ := by omega) (hj₂ := hj₂) ha hb (by rw [hval_x, hval_x]; push_cast; linarith)
        · exact hDF (hq₁ := Or.inl rfl) (hb₁ := by omega) (hj₁ := hj₂) (hq₂ := Or.inl rfl)
            (hb₂ := by omega) (hj₂ := hj₁) ha hb (by rw [hval_x, hval_x]; push_cast; linarith)
        · exact hDF (hq₁ := Or.inr rfl) (hb₁ := by omega) (hj₁ := hj₁) (hq₂ := Or.inr rfl)
            (hb₂ := by omega) (hj₂ := hj₂) ha hb
            (by rw [hval_yi i₁ j₁ hi₁ hj₁, hval_yi i₂ j₂ hi₂ hj₂, hvarEq]
                split_ifs <;> (push_cast; linarith))
        · exact hDF (hq₁ := Or.inr rfl) (hb₁ := by omega) (hj₁ := hj₂) (hq₂ := Or.inr rfl)
            (hb₂ := by omega) (hj₂ := hj₁) ha hb
            (by rw [hval_yi i₁ j₁ hi₁ hj₁, hval_yi i₂ j₂ hi₂ hj₂, hvarEq]
                split_ifs <;> (push_cast; linarith))
  refine ⟨hsat, fun i hi j hj ↦ ?_⟩
  have hj3 : j < 3 := by rw [← hlen3 _ (List.getElem_mem hi)]; exact hj
  rw [Bool.eq_iff_iff, assignval_wellDefined hsat hi hj hj3, hval_yi i j hi hj3, hval_x]
  cases α (ordered[i][j]).1 <;> simp

/-! ### Lemma C.11 (`main.tex:1791-1797`) and Theorem 5.3 (`main.tex:962-964`) -/

/-- **Lemma C.11 (`main.tex:1791-1797`)**: a partitioned monotone 3-CNF `ordered = pos ++ neg` is
satisfiable iff `(Z_φ, ∅) ⋢_{M_φ} (Z'_φ, ∅)` (for literal set-based `NodeEntails`). -/
theorem monotone3SAT_iff_nonEntails {pos neg : CNF ℕ}
    (hpos : ∀ c ∈ pos, c.length = 3 ∧ IsPositiveClause c)
    (hneg : ∀ c ∈ neg, c.length = 3 ∧ IsNegativeClause c) :
    (pos ++ neg).Satisfiable ↔
      ¬ NodeEntails (14 * ((pos ++ neg).length + 2))
          (gadgetZSpec pos.length (pos ++ neg).length).toZoneNode
          (gadgetZ'Spec (pos ++ neg)).toZoneNode := by
  let ordered := pos ++ neg
  let k := pos.length
  let m := ordered.length
  let M := 14 * (m + 2)
  have hlen3 : ∀ c ∈ ordered, c.length = 3 := fun c hc ↦ by
    rcases List.mem_append.1 hc with hp | hn
    · exact (hpos c hp).1
    · exact (hneg c hn).1
  have hne' : (gadgetZ'Spec ordered).toZoneNode.zone.IsNonempty :=
    ⟨valOfAssign ordered (fun _ ↦ false), (z'assign_exists hlen3 (fun _ ↦ false)).1⟩
  rw [nodeEntails_iff_valNodeEntails_of_separated M hne'
        (gadgetZ_separatesSameLoc k m) (gadgetZ'_separatesSameLoc ordered),
      valNodeEntails_iff]
  have hIA :
      (gadgetZSpec k m).toZoneNode.inactive ⊆ (gadgetZ'Spec ordered).toZoneNode.inactive := by
    simp only [gadgetZSpec_toZoneNode_inactive, gadgetZ'Spec_toZoneNode_inactive, Finset.Subset.rfl]
  simp only [hIA, true_and, not_forall, not_exists]
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨hsat', hdec⟩ := z'assign_exists hlen3 α
    refine ⟨valOfAssign ordered α, hsat', fun r v ⟨hsatV, hreg⟩ ↦ ?_⟩
    have hfalse := (zfalcl_iff hpos hneg hsat').1 ⟨r, v, hsatV, hreg⟩
    have htrue : ordered.eval (assignOfVal ordered (valOfAssign ordered α)) = true := by
      rw [CNF.eval_eq_true_iff] at hα ⊢
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      obtain ⟨l, hl, hlEq⟩ := (Clause.eval_eq_true_iff α _).1 (hα _ hc)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
      exact (Clause.eval_eq_true_iff _ _).2 ⟨ordered[i][j], List.getElem_mem hj, by
        rw [hdec i hi j hj, hlEq]⟩
    change ordered.eval (assignOfVal ordered (valOfAssign ordered α)) = false at hfalse
    rw [htrue] at hfalse; cases hfalse
  · rintro ⟨v', hsat', hno⟩
    have hnotFalse : ¬ ordered.eval (assignOfVal ordered v') = false := by
      intro hfalse
      obtain ⟨r, v, hsatV, hreg⟩ := (zfalcl_iff hpos hneg hsat').2 hfalse
      exact hno r v ⟨hsatV, hreg⟩
    refine ⟨assignOfVal ordered v', ?_⟩
    cases hev : ordered.eval (assignOfVal ordered v')
    · exact (hnotFalse hev).elim
    · rfl

/-- Exact membership equivalence for the reduction `monotone3SATToZones`:
`monotone3SATToZones φ ∈ OneATAZoneNonEntailment ↔ φ ∈ MonotoneThreeSAT`. -/
theorem mem_OneATAZoneNonEntailment_monotone3SATToZones_iff (φ : CNF ℕ) :
    monotone3SATToZones φ ∈ OneATAZoneNonEntailment ↔ φ ∈ MonotoneThreeSAT := by
  rw [mem_MonotoneThreeSAT_iff]
  cases hvalid : φ.all isMonotoneThreeClauseBool
  · rw [monotone3SATToZones_of_invalid hvalid]
    constructor
    · intro h; exact (trivialEntailedInstance_not_mem h).elim
    · rintro ⟨hwf, _⟩
      have hall : φ.all isMonotoneThreeClauseBool = true :=
        List.all_eq_true.2 fun c hc ↦ (isMonotoneThreeClauseBool_eq_true_iff c).2 (hwf c hc)
      rw [hall] at hvalid; cases hvalid
  · rw [monotone3SATToZones_of_valid hvalid, mem_OneATAZoneNonEntailment_iff]
    have hwf : ∀ c ∈ φ, c.length = 3 ∧ IsMonotoneClause c := fun c hc ↦
      (isMonotoneThreeClauseBool_eq_true_iff c).1 (List.all_eq_true.1 hvalid c hc)
    let pos := φ.filter (fun c ↦ c.all (fun l ↦ l.2))
    let neg := φ.filter (fun c ↦ c.all (fun l ↦ !l.2))
    have hpos : ∀ c ∈ pos, c.length = 3 ∧ IsPositiveClause c := by
      intro c hc
      rcases List.mem_filter.1 hc with ⟨hcφ, hall⟩
      exact ⟨(hwf c hcφ).1, fun l hl ↦ List.all_eq_true.1 hall l hl⟩
    have hneg : ∀ c ∈ neg, c.length = 3 ∧ IsNegativeClause c := by
      intro c hc
      rcases List.mem_filter.1 hc with ⟨hcφ, hall⟩
      exact ⟨(hwf c hcφ).1, fun l hl ↦ by simpa using List.all_eq_true.1 hall l hl⟩
    have hmemIff : ∀ c, c ∈ pos ++ neg ↔ c ∈ φ := by
      intro c
      simp only [pos, neg, List.mem_append, List.mem_filter, List.all_eq_true, Bool.not_eq_true']
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hcφ
        rcases (hwf c hcφ).2 with hp | hn
        · exact Or.inl ⟨hcφ, hp⟩
        · exact Or.inr ⟨hcφ, hn⟩
    have hsatIff : CNF.Satisfiable (pos ++ neg) ↔ φ.Satisfiable := by
      constructor <;> rintro ⟨α, hα⟩ <;> refine ⟨α, (CNF.eval_eq_true_iff _ _).2 fun c hc ↦ ?_⟩
      · exact (CNF.eval_eq_true_iff _ _).1 hα c ((hmemIff c).2 hc)
      · exact (CNF.eval_eq_true_iff _ _).1 hα c ((hmemIff c).1 hc)
    change ¬ NodeEntails (14 * ((pos ++ neg).length + 2))
        (gadgetZSpec pos.length (pos ++ neg).length).toZoneNode
        (gadgetZ'Spec (pos ++ neg)).toZoneNode ↔ _
    rw [← monotone3SAT_iff_nonEntails hpos hneg, hsatIff]
    exact ⟨fun hs ↦ ⟨hwf, hs⟩, fun h ↦ h.2⟩

/-- `MonotoneThreeSAT` reduces to `OneATAZoneNonEntailment` in polynomial time. -/
theorem polyTimeReducible_MonotoneThreeSAT_OneATAZoneNonEntailment :
    PolyTimeReducible encCNF encZoneNonEntailmentInstance
      MonotoneThreeSAT OneATAZoneNonEntailment :=
  ⟨monotone3SATToZones, computableInPolyTime_monotone3SATToZones,
    fun φ ↦ (mem_OneATAZoneNonEntailment_monotone3SATToZones_iff φ).symm⟩

/-- **Theorem 5.3 (`main.tex:962-964`)**: 1-ATA Zone Non-Entailment is `NP`-hard. -/
theorem oneATAZoneNonEntailment_npHard :
    NPHard encZoneNonEntailmentInstance OneATAZoneNonEntailment :=
  monotoneThreeSAT_npHard.trans polyTimeReducible_MonotoneThreeSAT_OneATAZoneNonEntailment

end Papers.arxiv_2501_17576
