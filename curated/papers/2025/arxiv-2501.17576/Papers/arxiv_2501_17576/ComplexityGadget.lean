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

public import Papers.arxiv_2501_17576.EntailmentAlgo
public import Papers.arxiv_2501_17576.Monotone3SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# 1-ATA Zone Non-Entailment Problem and Polynomial-Time Reduction Gadget

This module defines the concrete binary-encoded decision problem `OneATAZoneNonEntailment`
(`main.tex:957-964`) over finite 1-ATA zone nodes (`ZoneNode ℕ`) with arbitrary difference
constraints and maximum constant `M`, proves region-equivalence invariance of integer difference
constraints on `M`-bounded valuations (`ValRegionEquiv.sat_distGraph_iff`), and constructs the
polynomial-time reduction `monotone3SATToZones` from `MonotoneThreeSAT` (`main.tex:1677-1732`).

## Main definitions

* `DiffConstraint`, `ZoneNodeSpec`, `ZoneNonEntailmentInstance`: concrete finite specification of
  a pair of 1-ATA zone nodes and constant `M`, together with canonical binary encodings
  `encDiffConstraint`, `encZoneNodeSpec`, `encZoneNonEntailmentInstance`.
* `ZoneNodeSpec.toZoneNode`: interpretation of a specification into a genuine `ZoneNode ℕ`.
* `OneATAZoneNonEntailment`: the decision problem `{inst | ¬ NodeEntails M N N'}`.
* `gadgetZSpec`, `gadgetZ'Spec`, `monotone3SATToZones`: the NP-hardness gadget construction
  `Z_φ, Z'_φ, M_φ = 14(m + 2)` from `main.tex:1677-1732`.

## Main results

* `ZoneNodeSpec.satVal_iff`: exact characterization of valuations satisfying `spec.toZoneNode`.
* `ValRegionEquiv.sat_distGraph_iff`: integer difference constraints on `M`-bounded valuations are
  invariant under `ValRegionEquiv M`.
* `computableInPolyTime_monotone3SATToZones`: `monotone3SATToZones` is computable in polynomial
  time under `encCNF` and `encZoneNonEntailmentInstance`.
-/

public section

namespace Papers.arxiv_2501_17576

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### General Finite Representation of 1-ATA Zone Non-Entailment Instances -/

/-- A single finite difference constraint `dst - src ⊴ val`, where `none` denotes the reference
clock `0`, `some (q, i)` denotes variable `x_{q,i}`, `strict = true` denotes `<`, and
`strict = false` denotes `≤`. -/
abbrev DiffConstraint : Type :=
  Option (ℕ × ℕ) × Option (ℕ × ℕ) × Bool × ℤ

/-- Standard binary encoding of a difference constraint. -/
def encDiffConstraint : DiffConstraint ↪ List Bool :=
  encPair (encOption (encPair encNat encNat))
    (encPair (encOption (encPair encNat encNat)) (encPair encBool encIntBin))

/-- A finite specification of a 1-ATA zone node `(Z, IA)` over locations `ℕ`: active variables,
inactive locations, and difference constraints. -/
abbrev ZoneNodeSpec : Type :=
  List (ℕ × ℕ) × List ℕ × List DiffConstraint

/-- Standard binary encoding of a finite zone-node specification. -/
def encZoneNodeSpec : ZoneNodeSpec ↪ List Bool :=
  encPair (encList (encPair encNat encNat))
    (encPair (encList encNat) (encList encDiffConstraint))

/-- An instance of the 1-ATA Zone Non-Entailment decision problem (`main.tex:957-960`):
two zone-node specifications `(Z, IA)` and `(Z', IA')` and a maximum constant `M ∈ ℕ`. -/
abbrev ZoneNonEntailmentInstance : Type :=
  ZoneNodeSpec × ZoneNodeSpec × ℕ

/-- Standard binary encoding of a 1-ATA Zone Non-Entailment instance. -/
def encZoneNonEntailmentInstance : ZoneNonEntailmentInstance ↪ List Bool :=
  encPair encZoneNodeSpec (encPair encZoneNodeSpec encNat)

/-- Convert a constraint flag and integer constant to a `Bound`. -/
@[expose] def diffConstraintBound (strict : Bool) (c : ℤ) : Bound :=
  if strict then .finite .lt c else .finite .le c

@[simp] theorem diffConstraintBound_false (c : ℤ) :
    diffConstraintBound false c = .finite .le c := by rfl

@[simp] theorem diffConstraintBound_true (c : ℤ) :
    diffConstraintBound true c = .finite .lt c := by rfl

/-- Tightest bound imposed by a list of constraints on an ordered pair of vertices `(a, b)`. -/
def foldEdgeWeight (edges : List DiffConstraint) (a b : Option (ℕ × ℕ)) : Bound :=
  edges.foldl
    (fun acc c ↦
      if c.1 = a ∧ c.2.1 = b then min acc (diffConstraintBound c.2.2.1 c.2.2.2) else acc)
    .infty

private theorem bound_min_sat_iff (b₁ b₂ : Bound) (x : ℝ) :
    (min b₁ b₂).Sat x ↔ b₁.Sat x ∧ b₂.Sat x := by
  by_cases h : b₁ ≤ b₂
  · rw [min_eq_left h]
    exact ⟨fun h1 ↦ ⟨h1, Bound.sat_mono h h1⟩, fun h12 ↦ h12.1⟩
  · have h2 : b₂ ≤ b₁ := le_of_not_ge h
    rw [min_eq_right h2]
    exact ⟨fun h2' ↦ ⟨Bound.sat_mono h2 h2', h2'⟩, fun h12 ↦ h12.2⟩

private theorem foldEdgeWeight_sat_aux (edges : List DiffConstraint) (a b : Option (ℕ × ℕ))
    (init : Bound) (x : ℝ) :
    (edges.foldl
      (fun acc c ↦
        if c.1 = a ∧ c.2.1 = b then min acc (diffConstraintBound c.2.2.1 c.2.2.2) else acc)
      init).Sat x ↔
      init.Sat x ∧
      ∀ c ∈ edges, c.1 = a → c.2.1 = b → (diffConstraintBound c.2.2.1 c.2.2.2).Sat x := by
  induction edges generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    split_ifs with h
    · rw [bound_min_sat_iff]
      constructor
      · rintro ⟨⟨hi, hc⟩, hcs⟩
        exact ⟨hi, fun _ _ ↦ hc, hcs⟩
      · rintro ⟨hi, hc, hcs⟩
        exact ⟨⟨hi, hc h.1 h.2⟩, hcs⟩
    · constructor
      · rintro ⟨hi, hcs⟩
        exact ⟨hi, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim, hcs⟩
      · rintro ⟨hi, _, hcs⟩
        exact ⟨hi, hcs⟩

/-- Interpret a `ZoneNodeSpec` as a genuine `ZoneNode ℕ`. -/
def ZoneNodeSpec.toZoneNode (spec : ZoneNodeSpec) : ZoneNode ℕ where
  zone :=
    { vars := spec.1.toFinset
      graph := ⟨fun a b ↦ foldEdgeWeight spec.2.2 (a.map Subtype.val) (b.map Subtype.val)⟩ }
  inactive := spec.2.1.toFinset

@[simp]
theorem ZoneNodeSpec.toZoneNode_vars (spec : ZoneNodeSpec) :
    spec.toZoneNode.zone.vars = spec.1.toFinset := by
  unfold toZoneNode; rfl

@[simp]
theorem ZoneNodeSpec.toZoneNode_inactive (spec : ZoneNodeSpec) :
    spec.toZoneNode.inactive = spec.2.1.toFinset := by
  unfold toZoneNode; rfl

/-- Exact semantic characterization of valuations satisfying `spec.toZoneNode`. -/
theorem ZoneNodeSpec.satVal_iff (spec : ZoneNodeSpec)
    (v : {x // x ∈ spec.toZoneNode.zone.vars} → ℝ) :
    spec.toZoneNode.zone.SatVal v ↔
      (∀ x, 0 ≤ v x) ∧
      ∀ c ∈ spec.2.2,
        ∀ (a b : Option {x // x ∈ spec.toZoneNode.zone.vars}),
          a.map Subtype.val = c.1 → b.map Subtype.val = c.2.1 →
          (diffConstraintBound c.2.2.1 c.2.2.2).Sat
            (DistGraph.evalVal v b - DistGraph.evalVal v a) := by
  rw [Zone.satVal_iff, DistGraph.sat_iff]
  constructor
  · rintro ⟨hnn, hG⟩
    refine ⟨hnn, fun c hc a b ha hb ↦ ?_⟩
    have hsat := hG a b
    change (foldEdgeWeight spec.2.2 (a.map Subtype.val) (b.map Subtype.val)).Sat _ at hsat
    rw [foldEdgeWeight, foldEdgeWeight_sat_aux] at hsat
    exact hsat.2 c hc ha.symm hb.symm
  · rintro ⟨hnn, hall⟩
    refine ⟨hnn, fun a b ↦ ?_⟩
    change (foldEdgeWeight spec.2.2 (a.map Subtype.val) (b.map Subtype.val)).Sat _
    rw [foldEdgeWeight, foldEdgeWeight_sat_aux]
    exact ⟨Bound.sat_infty _, fun c hc ha hb ↦ hall c hc a b ha.symm hb.symm⟩

/-- **1-ATA Zone Non-Entailment** (`main.tex:957-960`): the set of instances `(Z, IA), (Z', IA'), M`
for which `(Z, IA) ⋢_M (Z', IA')`. -/
@[expose] def OneATAZoneNonEntailment : Set ZoneNonEntailmentInstance :=
  {inst | ¬ NodeEntails inst.2.2 inst.1.toZoneNode inst.2.1.toZoneNode}

/-- Membership characterization for `OneATAZoneNonEntailment`. -/
theorem mem_OneATAZoneNonEntailment_iff (inst : ZoneNonEntailmentInstance) :
    inst ∈ OneATAZoneNonEntailment ↔
      ¬ NodeEntails inst.2.2 inst.1.toZoneNode inst.2.1.toZoneNode :=
  Iff.rfl

/-! ### Region-Equivalence Invariance of Integer Difference Constraints on Bounded Valuations -/

private theorem int_diff_le_iff_of_floor_fract {u₁ u₂ v₁ v₂ : ℝ} {c : ℤ}
    (hfl₁ : ⌊u₁⌋ = ⌊v₁⌋) (hfl₂ : ⌊u₂⌋ = ⌊v₂⌋)
    (hle : Int.fract u₂ ≤ Int.fract u₁ ↔ Int.fract v₂ ≤ Int.fract v₁) :
    u₂ - u₁ ≤ (c : ℝ) ↔ v₂ - v₁ ≤ (c : ℝ) := by
  have hu₁ := Int.floor_add_fract u₁
  have hu₂ := Int.floor_add_fract u₂
  have hv₁ := Int.floor_add_fract v₁
  have hv₂ := Int.floor_add_fract v₂
  have hfu₁0 := Int.fract_nonneg u₁
  have hfu₁1 := Int.fract_lt_one u₁
  have hfu₂0 := Int.fract_nonneg u₂
  have hfu₂1 := Int.fract_lt_one u₂
  have hfv₁0 := Int.fract_nonneg v₁
  have hfv₁1 := Int.fract_lt_one v₁
  have hfv₂0 := Int.fract_nonneg v₂
  have hfv₂1 := Int.fract_lt_one v₂
  have hchar : ∀ (a b : ℝ) (c : ℤ),
      (b - a ≤ (c : ℝ)) ↔
        (Int.fract b ≤ Int.fract a ∧ ⌊b⌋ - ⌊a⌋ ≤ c) ∨
        (Int.fract a < Int.fract b ∧ ⌊b⌋ - ⌊a⌋ < c) := by
    intro a b c
    have ha := Int.floor_add_fract a
    have hb := Int.floor_add_fract b
    have hfa0 := Int.fract_nonneg a
    have hfa1 := Int.fract_lt_one a
    have hfb0 := Int.fract_nonneg b
    have hfb1 := Int.fract_lt_one b
    constructor
    · intro h
      by_cases hfr : Int.fract b ≤ Int.fract a
      · left
        refine ⟨hfr, ?_⟩
        by_contra hgt
        have hge : c + 1 ≤ ⌊b⌋ - ⌊a⌋ := by omega
        have hgeR : (c : ℝ) + 1 ≤ (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) := by exact_mod_cast hge
        linarith
      · right
        push Not at hfr
        refine ⟨hfr, ?_⟩
        by_contra hge
        have hleI : c ≤ ⌊b⌋ - ⌊a⌋ := by omega
        have hleR : (c : ℝ) ≤ (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) := by exact_mod_cast hleI
        linarith
    · rintro (⟨hfr, hI⟩ | ⟨_, hI⟩)
      · have hR : (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hI
        linarith
      · have hI' : ⌊b⌋ - ⌊a⌋ + 1 ≤ c := by omega
        have hR : (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hI'
        linarith
  simp only [hchar, hfl₁, hfl₂, ← not_le, hle]

private theorem int_diff_lt_iff_of_floor_fract {u₁ u₂ v₁ v₂ : ℝ} {c : ℤ}
    (hfl₁ : ⌊u₁⌋ = ⌊v₁⌋) (hfl₂ : ⌊u₂⌋ = ⌊v₂⌋)
    (hle : Int.fract u₁ ≤ Int.fract u₂ ↔ Int.fract v₁ ≤ Int.fract v₂) :
    u₂ - u₁ < (c : ℝ) ↔ v₂ - v₁ < (c : ℝ) := by
  have hchar : ∀ (a b : ℝ) (c : ℤ),
      (b - a < (c : ℝ)) ↔
        (Int.fract b < Int.fract a ∧ ⌊b⌋ - ⌊a⌋ ≤ c) ∨
        (Int.fract a ≤ Int.fract b ∧ ⌊b⌋ - ⌊a⌋ < c) := by
    intro a b c
    have ha := Int.floor_add_fract a
    have hb := Int.floor_add_fract b
    have hfa0 := Int.fract_nonneg a
    have hfa1 := Int.fract_lt_one a
    have hfb0 := Int.fract_nonneg b
    have hfb1 := Int.fract_lt_one b
    constructor
    · intro h
      by_cases hfr : Int.fract a ≤ Int.fract b
      · right
        refine ⟨hfr, ?_⟩
        by_contra hge
        have hleI : c ≤ ⌊b⌋ - ⌊a⌋ := by omega
        have hleR : (c : ℝ) ≤ (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) := by exact_mod_cast hleI
        linarith
      · left
        push Not at hfr
        refine ⟨hfr, ?_⟩
        by_contra hgt
        have hge : c + 1 ≤ ⌊b⌋ - ⌊a⌋ := by omega
        have hgeR : (c : ℝ) + 1 ≤ (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) := by exact_mod_cast hge
        linarith
    · rintro (⟨hfr, hI⟩ | ⟨_, hI⟩)
      · have hR : (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hI
        linarith
      · have hI' : ⌊b⌋ - ⌊a⌋ + 1 ≤ c := by omega
        have hR : (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hI'
        linarith
  simp only [hchar, hfl₁, hfl₂, ← not_le, hle]

/-- **Region-equivalence invariance of integer difference graphs on `M`-bounded valuations**
(`main.tex:1679-1682`): if `v ≃_M w` and every coordinate of `w` is bounded by `M`, then `v` and
`w` satisfy the exact same distance graphs (hence the exact same zones). -/
theorem ValRegionEquiv.sat_distGraph_iff {V : Type*} {M : ℕ} {v w : V → ℝ}
    (hreg : ValRegionEquiv M v w) (hbnd : ∀ x, w x ≤ (M : ℝ)) (G : DistGraph V) :
    G.Sat v ↔ G.Sat w := by
  have hbndV : ∀ x, v x ≤ (M : ℝ) := fun x ↦ (hreg.2.1 x).2 (hbnd x)
  have hevFl : ∀ a : Option V, ⌊DistGraph.evalVal v a⌋ = ⌊DistGraph.evalVal w a⌋ := by
    intro a
    cases a with
    | none => simp [DistGraph.evalVal_none]
    | some x =>
      simp only [DistGraph.evalVal_some]
      exact (hreg.2.2.1 x (hbndV x)).1
  have hevFr : ∀ a b : Option V,
      Int.fract (DistGraph.evalVal v a) ≤ Int.fract (DistGraph.evalVal v b) ↔
      Int.fract (DistGraph.evalVal w a) ≤ Int.fract (DistGraph.evalVal w b) := by
    intro a b
    cases a with
    | none => simp [DistGraph.evalVal_none, Int.fract_nonneg]
    | some x =>
      cases b with
      | none =>
        simp only [DistGraph.evalVal_none, DistGraph.evalVal_some, Int.fract_zero]
        have h0 := (hreg.2.2.1 x (hbndV x)).2
        constructor <;> intro hle
        · exact le_of_eq (h0.1 (le_antisymm hle (Int.fract_nonneg _)))
        · exact le_of_eq (h0.2 (le_antisymm hle (Int.fract_nonneg _)))
      | some y =>
        simp only [DistGraph.evalVal_some]
        exact hreg.2.2.2 x y (hbndV x) (hbndV y)
  rw [DistGraph.sat_iff, DistGraph.sat_iff]
  apply forall₂_congr
  intro a b
  cases hw : G.weight a b with
  | infty => simp
  | finite s c =>
    cases s with
    | le =>
      simp only [Bound.sat_finite_le]
      exact int_diff_le_iff_of_floor_fract (hevFl a) (hevFl b) (hevFr b a)
    | lt =>
      simp only [Bound.sat_finite_lt]
      exact int_diff_lt_iff_of_floor_fract (hevFl a) (hevFl b) (hevFr a b)

/-! ### Reduction Gadget Construction (`main.tex:1677-1732`) -/

/-- Constant list of 12 active variables of `Z_φ`:
`x⁺₁..₃ = (0, 1..3)`, `y⁺₁..₃ = (1, 1..3)`, `x⁻₁..₃ = (0, 4..6)`, `y⁻₁..₃ = (1, 4..6)`. -/
@[expose] def gadgetZVars : List (ℕ × ℕ) :=
  [(0, 1), (1, 1), (0, 2), (1, 2), (0, 3), (1, 3),
   (0, 4), (1, 4), (0, 5), (1, 5), (0, 6), (1, 6)]

/-- Constant prefix of constraints of `Z_φ` independent of `(k, m)` (constraints 1, 2, 3). -/
@[expose] def gadgetZStaticEdges : List DiffConstraint :=
  [ -- Constraint 1: `0 ≤ y⁺_j - x⁺_j ≤ 1` for `j = 1, 2, 3`
    (some (1, 1), some (0, 1), false, 0), (some (0, 1), some (1, 1), false, 1),
    (some (1, 2), some (0, 2), false, 0), (some (0, 2), some (1, 2), false, 1),
    (some (1, 3), some (0, 3), false, 0), (some (0, 3), some (1, 3), false, 1),
    -- Constraint 2: `1 < y⁻_j - x⁻_j ≤ 2` for `j = 1, 2, 3`
    (some (1, 4), some (0, 4), true, -1), (some (0, 4), some (1, 4), false, 2),
    (some (1, 5), some (0, 5), true, -1), (some (0, 5), some (1, 5), false, 2),
    (some (1, 6), some (0, 6), true, -1), (some (0, 6), some (1, 6), false, 2),
    -- Constraint 3: `1 ≤ x^~_{j+1} - y^~_j ≤ 5` for `~ ∈ {+, -}` and `j = 1, 2`
    (some (0, 2), some (1, 1), false, -1), (some (1, 1), some (0, 2), false, 5),
    (some (0, 3), some (1, 2), false, -1), (some (1, 2), some (0, 3), false, 5),
    (some (0, 5), some (1, 4), false, -1), (some (1, 4), some (0, 5), false, 5),
    (some (0, 6), some (1, 5), false, -1), (some (1, 5), some (0, 6), false, 5) ]

/-- Dynamic constraints of `Z_φ` depending on `(k, m)` (constraints 4 and 5, `main.tex:1708-1717`):
`y⁺₃ < 14(k+1) - 2`, `14(k+1) - 2 < x⁻₁`, and `y⁻₃ - x⁺₁ < 14(m+2) - 6`. -/
@[expose] def gadgetZDynamicEdges (k m : ℕ) : List DiffConstraint :=
  let sep : ℤ := 14 * ((k + 1 : ℕ) : ℤ) - 2
  let span : ℤ := 14 * ((m + 2 : ℕ) : ℤ) - 6
  [ (none, some (1, 3), true, sep),
    (some (0, 4), none, true, -sep),
    (some (0, 1), some (1, 6), true, span) ]

/-- Specification of the left-hand zone node `(Z_φ, ∅)` (`main.tex:1684-1718`). -/
@[expose] def gadgetZSpec (k m : ℕ) : ZoneNodeSpec :=
  (gadgetZVars, [], gadgetZStaticEdges ++ gadgetZDynamicEdges k m)

/-- Six active variables `(x_{b,j}, y_{b,j})` for block `b ∈ {0, ..., m+1}` (`j = 0, 1, 2`). -/
@[expose] def gadgetZ'BlockVars (b : ℕ) : List (ℕ × ℕ) :=
  [(0, 3 * b), (1, 3 * b), (0, 3 * b + 1), (1, 3 * b + 1), (0, 3 * b + 2), (1, 3 * b + 2)]

/-- Active variables of `Z'_φ`: dummy positive (`b = 0`), `m` clauses (`b = 1..m`), and dummy
negative (`b = m+1`). -/
@[expose] def gadgetZ'Vars (m : ℕ) : List (ℕ × ℕ) :=
  (List.range (m + 2)).flatMap gadgetZ'BlockVars

/-- Dummy positive clause constraints (`1'`, `main.tex:1727`): `px_j = py_j = 3j` (`j = 0..2`). -/
@[expose] def gadgetZ'DummyPosEdges : List DiffConstraint :=
  [ (none, some (0, 0), false, 0), (some (0, 0), none, false, 0),
    (none, some (1, 0), false, 0), (some (1, 0), none, false, 0),
    (none, some (0, 1), false, 3), (some (0, 1), none, false, -3),
    (none, some (1, 1), false, 3), (some (1, 1), none, false, -3),
    (none, some (0, 2), false, 6), (some (0, 2), none, false, -6),
    (none, some (1, 2), false, 6), (some (1, 2), none, false, -6) ]

/-- Pin constraints for one dummy negative slot `j ∈ {0, 1, 2}` at block `b = m + 1`:
`nx_j = 14b + 3j` and `ny_j = 14b + 3j + 2`. -/
@[expose] def gadgetZ'DummyNegSlotEdges (b j : ℕ) : List DiffConstraint :=
  let idx := 3 * b + j
  let base : ℤ := ((14 * b + 3 * j : ℕ) : ℤ)
  let base2 : ℤ := ((14 * b + 3 * j + 2 : ℕ) : ℤ)
  [ (none, some (0, idx), false, base), (some (0, idx), none, false, -base),
    (none, some (1, idx), false, base2), (some (1, idx), none, false, -base2) ]

/-- Dummy negative clause constraints (`2'`, `main.tex:1728`). -/
@[expose] def gadgetZ'DummyNegEdges (m : ℕ) : List DiffConstraint :=
  gadgetZ'DummyNegSlotEdges (m + 1) 0 ++
  gadgetZ'DummyNegSlotEdges (m + 1) 1 ++
  gadgetZ'DummyNegSlotEdges (m + 1) 2

/-- Clause box constraints for one literal slot `(b, j)` (`3'`, `main.tex:1729`):
`14b + 3j ≤ x_{b,j} ≤ 14b + 3j + 2`, `14b + 3j ≤ y_{b,j} ≤ 14b + 3j + 2`, `y_{b,j} ≥ x_{b,j}`. -/
@[expose] def gadgetZ'ClauseSlotEdges (b j : ℕ) : List DiffConstraint :=
  let idx := 3 * b + j
  let lo : ℤ := ((14 * b + 3 * j : ℕ) : ℤ)
  let hi : ℤ := ((14 * b + 3 * j + 2 : ℕ) : ℤ)
  [ (none, some (0, idx), false, hi), (some (0, idx), none, false, -lo),
    (none, some (1, idx), false, hi), (some (1, idx), none, false, -lo),
    (some (1, idx), some (0, idx), false, 0) ]

/-- Clause box constraints for clause block `b = i + 1` across slots `j = 0, 1, 2`. -/
@[expose] def gadgetZ'ClauseBlockEdges (i : ℕ) : List DiffConstraint :=
  gadgetZ'ClauseSlotEdges (i + 1) 0 ++
  gadgetZ'ClauseSlotEdges (i + 1) 1 ++
  gadgetZ'ClauseSlotEdges (i + 1) 2

/-- All clause box constraints (`3'`, `main.tex:1729`) for clauses `0..m-1`. -/
@[expose] def gadgetZ'AllClauseEdges (m : ℕ) : List DiffConstraint :=
  (List.range m).flatMap gadgetZ'ClauseBlockEdges

/-- Occurrence record `((b, j), var)` for the `j`-th literal of the `(b-1)`-th ordered clause. -/
abbrev GadgetOcc : Type := (ℕ × ℕ) × ℕ

/-- Enumerate all literal occurrences `((i + 1, j), l.1)` of an ordered clause list. -/
@[expose] def gadgetOccurrences (ordered : CNF ℕ) : List GadgetOcc :=
  ordered.zipIdx.flatMap fun p ↦
    p.1.zipIdx.map fun q ↦ ((p.2 + 1, q.2), q.1.1)

/-- Link constraints (`4'`, `main.tex:1730`) for a pair of occurrences of the same variable:
`x_{b',j'} - x_{b,j} = y_{b',j'} - y_{b,j} = 14(b' - b) + 3(j' - j)`. -/
@[expose] def gadgetZ'PairLinkEdges (p : GadgetOcc × GadgetOcc) : List DiffConstraint :=
  if p.1.2 == p.2.2 then
    let b₁ := p.1.1.1
    let j₁ := p.1.1.2
    let b₂ := p.2.1.1
    let j₂ := p.2.1.2
    let idx₁ := 3 * b₁ + j₁
    let idx₂ := 3 * b₂ + j₂
    let delta : ℤ := ((14 * b₂ + 3 * j₂ : ℕ) : ℤ) - ((14 * b₁ + 3 * j₁ : ℕ) : ℤ)
    [ (some (0, idx₁), some (0, idx₂), false, delta),
      (some (0, idx₂), some (0, idx₁), false, -delta),
      (some (1, idx₁), some (1, idx₂), false, delta),
      (some (1, idx₂), some (1, idx₁), false, -delta) ]
  else []

/-- All equal-variable link constraints (`4'`, `main.tex:1730`). -/
@[expose] def gadgetZ'LinkEdges (ordered : CNF ℕ) : List DiffConstraint :=
  let occs := gadgetOccurrences ordered
  occs.flatMap fun o₁ ↦ occs.flatMap fun o₂ ↦ gadgetZ'PairLinkEdges (o₁, o₂)

/-- Specification of the right-hand zone node `(Z'_φ, ∅)` (`main.tex:1720-1731`). -/
@[expose] def gadgetZ'Spec (ordered : CNF ℕ) : ZoneNodeSpec :=
  let m := ordered.length
  (gadgetZ'Vars m, [],
    gadgetZ'DummyPosEdges ++ gadgetZ'DummyNegEdges m ++
    gadgetZ'AllClauseEdges m ++ gadgetZ'LinkEdges ordered)

/-- Canonical trivial entailed instance used when an input CNF is not a valid monotone 3-CNF. -/
@[expose] def trivialEntailedInstance : ZoneNonEntailmentInstance :=
  (([(0, 1)], [], []), ([(0, 1)], [], []), 0)

theorem trivialEntailedInstance_not_mem :
    trivialEntailedInstance ∉ OneATAZoneNonEntailment := by
  intro h
  apply h
  intro γ' hγ'
  exact ⟨γ', hγ', ConfigEntails.of_subset 0 Finset.Subset.rfl⟩

/-- Partition a CNF formula into positive clauses followed by negative clauses. -/
@[expose] def partitionMonotoneClauses (φ : CNF ℕ) : CNF ℕ × CNF ℕ :=
  (φ.filter (fun c ↦ c.all (fun l ↦ l.2)), φ.filter (fun c ↦ c.all (fun l ↦ !l.2)))

/-- Build the gadget instance `(Z_φ, Z'_φ, M_φ)` from partitioned `(pos, neg)` clauses. -/
@[expose] def gadgetFromPartition (p : CNF ℕ × CNF ℕ) : ZoneNonEntailmentInstance :=
  let ordered := p.1 ++ p.2
  (gadgetZSpec p.1.length ordered.length, gadgetZ'Spec ordered, 14 * (ordered.length + 2))

/-- **Polynomial-time reduction from `MonotoneThreeSAT` to `OneATAZoneNonEntailment`**
(`main.tex:1677-1732`). -/
@[expose] def monotone3SATToZones (φ : CNF ℕ) : ZoneNonEntailmentInstance :=
  if φ.all isMonotoneThreeClauseBool then
    gadgetFromPartition (partitionMonotoneClauses φ)
  else
    trivialEntailedInstance

/-! ### Semantic API Lemmas for `Z_φ`, `Z'_φ`, and `monotone3SATToZones` -/

/-- When every clause of `φ` is a monotone 3-clause, `monotone3SATToZones φ` builds the gadget
instance `(Z_φ, Z'_φ, 14(m + 2))` from the positive/negative partition of `φ`. -/
theorem monotone3SATToZones_of_valid {φ : CNF ℕ}
    (h : φ.all isMonotoneThreeClauseBool = true) :
    monotone3SATToZones φ =
      let pos := φ.filter (fun c ↦ c.all (fun l ↦ l.2))
      let neg := φ.filter (fun c ↦ c.all (fun l ↦ !l.2))
      (gadgetZSpec pos.length (pos ++ neg).length,
        gadgetZ'Spec (pos ++ neg), 14 * ((pos ++ neg).length + 2)) := by
  simp [monotone3SATToZones, h, gadgetFromPartition, partitionMonotoneClauses]

/-- When `φ` fails the monotone 3-clause check, `monotone3SATToZones φ` returns the trivial
entailed instance. -/
theorem monotone3SATToZones_of_invalid {φ : CNF ℕ}
    (h : φ.all isMonotoneThreeClauseBool = false) :
    monotone3SATToZones φ = trivialEntailedInstance := by
  simp [monotone3SATToZones, h]

/-- Variable membership characterization for `Z_φ`. -/
theorem mem_gadgetZSpec_vars_iff (k m : ℕ) (p : ℕ × ℕ) :
    p ∈ (gadgetZSpec k m).toZoneNode.zone.vars ↔ (p.1 = 0 ∨ p.1 = 1) ∧ 1 ≤ p.2 ∧ p.2 ≤ 6 := by
  rw [ZoneNodeSpec.toZoneNode_vars]
  simp only [gadgetZSpec, gadgetZVars, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  · rintro ⟨hq, h1, h6⟩
    rcases p with ⟨q, i⟩
    dsimp only at hq h1 h6
    rcases hq with rfl | rfl <;>
      (rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

/-- Variable membership characterization for `Z'_φ`. -/
theorem mem_gadgetZ'Spec_vars_iff (ordered : CNF ℕ) (p : ℕ × ℕ) :
    p ∈ (gadgetZ'Spec ordered).toZoneNode.zone.vars ↔
      (p.1 = 0 ∨ p.1 = 1) ∧ p.2 < 3 * (ordered.length + 2) := by
  rw [ZoneNodeSpec.toZoneNode_vars]
  simp only [gadgetZ'Spec, gadgetZ'Vars, List.mem_toFinset, List.mem_flatMap, List.mem_range,
    gadgetZ'BlockVars, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨b, hb, h⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
  · rintro ⟨hq, hidx⟩
    refine ⟨p.2 / 3, by omega, ?_⟩
    have hrem : p.2 % 3 = 0 ∨ p.2 % 3 = 1 ∨ p.2 % 3 = 2 := by omega
    rcases hq with h0 | h1 <;> rcases hrem with hr | hr | hr
    · left; exact Prod.ext h0 (by omega)
    · right; right; left; exact Prod.ext h0 (by omega)
    · right; right; right; right; left; exact Prod.ext h0 (by omega)
    · right; left; exact Prod.ext h1 (by omega)
    · right; right; right; left; exact Prod.ext h1 (by omega)
    · right; right; right; right; right; exact Prod.ext h1 (by omega)

/-- The zone node `Z_φ` has no inactive states. -/
theorem gadgetZSpec_toZoneNode_inactive (k m : ℕ) :
    (gadgetZSpec k m).toZoneNode.inactive = ∅ := by
  simp [gadgetZSpec]

/-- The zone node `Z'_φ` has no inactive states. -/
theorem gadgetZ'Spec_toZoneNode_inactive (ordered : CNF ℕ) :
    (gadgetZ'Spec ordered).toZoneNode.inactive = ∅ := by
  simp [gadgetZ'Spec]

/-- Constraint membership characterization for `Z_φ`. -/
theorem mem_gadgetZSpec_edges_iff (k m : ℕ) (c : DiffConstraint) :
    c ∈ (gadgetZSpec k m).2.2 ↔
      (c = (some (1, 1), some (0, 1), false, 0) ∨ c = (some (0, 1), some (1, 1), false, 1) ∨
       c = (some (1, 2), some (0, 2), false, 0) ∨ c = (some (0, 2), some (1, 2), false, 1) ∨
       c = (some (1, 3), some (0, 3), false, 0) ∨ c = (some (0, 3), some (1, 3), false, 1) ∨
       c = (some (1, 4), some (0, 4), true, -1) ∨ c = (some (0, 4), some (1, 4), false, 2) ∨
       c = (some (1, 5), some (0, 5), true, -1) ∨ c = (some (0, 5), some (1, 5), false, 2) ∨
       c = (some (1, 6), some (0, 6), true, -1) ∨ c = (some (0, 6), some (1, 6), false, 2) ∨
       c = (some (0, 2), some (1, 1), false, -1) ∨ c = (some (1, 1), some (0, 2), false, 5) ∨
       c = (some (0, 3), some (1, 2), false, -1) ∨ c = (some (1, 2), some (0, 3), false, 5) ∨
       c = (some (0, 5), some (1, 4), false, -1) ∨ c = (some (1, 4), some (0, 5), false, 5) ∨
       c = (some (0, 6), some (1, 5), false, -1) ∨ c = (some (1, 5), some (0, 6), false, 5)) ∨
      (c = (none, some (1, 3), true, 14 * ((k + 1 : ℕ) : ℤ) - 2) ∨
       c = (some (0, 4), none, true, -(14 * ((k + 1 : ℕ) : ℤ) - 2)) ∨
       c = (some (0, 1), some (1, 6), true, 14 * ((m + 2 : ℕ) : ℤ) - 6)) := by
  simp only [gadgetZSpec, gadgetZStaticEdges, gadgetZDynamicEdges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false]

/-- Top-level constraint membership characterization for `Z'_φ`. -/
theorem mem_gadgetZ'Spec_edges_iff (ordered : CNF ℕ) (c : DiffConstraint) :
    c ∈ (gadgetZ'Spec ordered).2.2 ↔
      ((c ∈ gadgetZ'DummyPosEdges ∨ c ∈ gadgetZ'DummyNegEdges ordered.length) ∨
        c ∈ gadgetZ'AllClauseEdges ordered.length) ∨
      c ∈ gadgetZ'LinkEdges ordered := by
  simp only [gadgetZ'Spec, List.mem_append]

/-- Dummy positive constraint membership characterization for `Z'_φ`. -/
theorem mem_gadgetZ'DummyPosEdges_iff (c : DiffConstraint) :
    c ∈ gadgetZ'DummyPosEdges ↔
      c = (none, some (0, 0), false, 0) ∨ c = (some (0, 0), none, false, 0) ∨
      c = (none, some (1, 0), false, 0) ∨ c = (some (1, 0), none, false, 0) ∨
      c = (none, some (0, 1), false, 3) ∨ c = (some (0, 1), none, false, -3) ∨
      c = (none, some (1, 1), false, 3) ∨ c = (some (1, 1), none, false, -3) ∨
      c = (none, some (0, 2), false, 6) ∨ c = (some (0, 2), none, false, -6) ∨
      c = (none, some (1, 2), false, 6) ∨ c = (some (1, 2), none, false, -6) := by
  simp only [gadgetZ'DummyPosEdges, List.mem_cons, List.not_mem_nil, or_false]

/-- Dummy negative slot constraint membership characterization for `Z'_φ`. -/
theorem mem_gadgetZ'DummyNegSlotEdges_iff (b j : ℕ) (c : DiffConstraint) :
    c ∈ gadgetZ'DummyNegSlotEdges b j ↔
      c = (none, some (0, 3 * b + j), false, ((14 * b + 3 * j : ℕ) : ℤ)) ∨
      c = (some (0, 3 * b + j), none, false, -((14 * b + 3 * j : ℕ) : ℤ)) ∨
      c = (none, some (1, 3 * b + j), false, ((14 * b + 3 * j + 2 : ℕ) : ℤ)) ∨
      c = (some (1, 3 * b + j), none, false, -((14 * b + 3 * j + 2 : ℕ) : ℤ)) := by
  simp only [gadgetZ'DummyNegSlotEdges, List.mem_cons, List.not_mem_nil, or_false]

/-- Dummy negative constraint membership characterization for `Z'_φ`. -/
theorem mem_gadgetZ'DummyNegEdges_iff (m : ℕ) (c : DiffConstraint) :
    c ∈ gadgetZ'DummyNegEdges m ↔ ∃ j < 3, c ∈ gadgetZ'DummyNegSlotEdges (m + 1) j := by
  simp only [gadgetZ'DummyNegEdges, List.mem_append]
  constructor
  · rintro ((h0 | h1) | h2)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
  · rintro ⟨j, hj, hc⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> tauto

/-- Clause slot box constraint membership characterization for `Z'_φ`. -/
theorem mem_gadgetZ'ClauseSlotEdges_iff (b j : ℕ) (c : DiffConstraint) :
    c ∈ gadgetZ'ClauseSlotEdges b j ↔
      c = (none, some (0, 3 * b + j), false, ((14 * b + 3 * j + 2 : ℕ) : ℤ)) ∨
      c = (some (0, 3 * b + j), none, false, -((14 * b + 3 * j : ℕ) : ℤ)) ∨
      c = (none, some (1, 3 * b + j), false, ((14 * b + 3 * j + 2 : ℕ) : ℤ)) ∨
      c = (some (1, 3 * b + j), none, false, -((14 * b + 3 * j : ℕ) : ℤ)) ∨
      c = (some (1, 3 * b + j), some (0, 3 * b + j), false, 0) := by
  simp only [gadgetZ'ClauseSlotEdges, List.mem_cons, List.not_mem_nil, or_false]

/-- All clause box constraint membership characterization for `Z'_φ`. -/
theorem mem_gadgetZ'AllClauseEdges_iff (m : ℕ) (c : DiffConstraint) :
    c ∈ gadgetZ'AllClauseEdges m ↔
      ∃ i < m, ∃ j < 3, c ∈ gadgetZ'ClauseSlotEdges (i + 1) j := by
  simp only [gadgetZ'AllClauseEdges, List.mem_flatMap, List.mem_range, gadgetZ'ClauseBlockEdges,
    List.mem_append]
  constructor
  · rintro ⟨i, hi, (h0 | h1) | h2⟩
    · exact ⟨i, hi, 0, by omega, h0⟩
    · exact ⟨i, hi, 1, by omega, h1⟩
    · exact ⟨i, hi, 2, by omega, h2⟩
  · rintro ⟨i, hi, j, hj, hc⟩
    refine ⟨i, hi, ?_⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> tauto

/-- Literal occurrence membership characterization for `gadgetOccurrences`. -/
theorem mem_gadgetOccurrences_iff (ordered : CNF ℕ) (o : GadgetOcc) :
    o ∈ gadgetOccurrences ordered ↔
      ∃ (i : ℕ) (hi : i < ordered.length) (j : ℕ) (hj : j < ordered[i].length),
        o = ((i + 1, j), (ordered[i][j]).1) := by
  simp only [gadgetOccurrences, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨cl, i⟩, hclMem, ⟨l, j⟩, hlMem, rfl⟩
    rcases List.mem_iff_getElem.1 hclMem with ⟨i', hi', hEq1⟩
    simp only [List.length_zipIdx] at hi'
    simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hEq1
    rcases hEq1 with ⟨rfl, rfl⟩
    rcases List.mem_iff_getElem.1 hlMem with ⟨j', hj', hEq2⟩
    simp only [List.length_zipIdx] at hj'
    simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hEq2
    rcases hEq2 with ⟨rfl, rfl⟩
    exact ⟨i', hi', j', hj', rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    refine ⟨(ordered[i], i), ?_, (ordered[i][j], j), ?_, rfl⟩
    · rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi], by simp⟩
    · rw [List.mem_iff_getElem]; exact ⟨j, by simp [hj], by simp⟩

/-- Equal-variable link constraint membership characterization for `Z'_φ`. -/
theorem mem_gadgetZ'LinkEdges_iff (ordered : CNF ℕ) (c : DiffConstraint) :
    c ∈ gadgetZ'LinkEdges ordered ↔
      ∃ o₁ ∈ gadgetOccurrences ordered, ∃ o₂ ∈ gadgetOccurrences ordered,
        c ∈ gadgetZ'PairLinkEdges (o₁, o₂) := by
  simp only [gadgetZ'LinkEdges, List.mem_flatMap]

/-- Pair link constraint membership characterization for `gadgetZ'PairLinkEdges`. -/
theorem mem_gadgetZ'PairLinkEdges_iff (o₁ o₂ : GadgetOcc) (c : DiffConstraint) :
    c ∈ gadgetZ'PairLinkEdges (o₁, o₂) ↔
      let b₁ := o₁.1.1; let j₁ := o₁.1.2; let b₂ := o₂.1.1; let j₂ := o₂.1.2
      let delta : ℤ := ((14 * b₂ + 3 * j₂ : ℕ) : ℤ) - ((14 * b₁ + 3 * j₁ : ℕ) : ℤ)
      o₁.2 = o₂.2 ∧
      (c = (some (0, 3 * b₁ + j₁), some (0, 3 * b₂ + j₂), false, delta) ∨
       c = (some (0, 3 * b₂ + j₂), some (0, 3 * b₁ + j₁), false, -delta) ∨
       c = (some (1, 3 * b₁ + j₁), some (1, 3 * b₂ + j₂), false, delta) ∨
       c = (some (1, 3 * b₂ + j₂), some (1, 3 * b₁ + j₁), false, -delta)) := by
  dsimp only [gadgetZ'PairLinkEdges]
  split_ifs with hbeq
  · have hEq : o₁.2 = o₂.2 := by simpa using hbeq
    simp only [List.mem_cons, List.not_mem_nil, or_false, hEq, true_and]
  · have hNe : o₁.2 ≠ o₂.2 := by simpa using hbeq
    simp only [List.not_mem_nil, hNe, false_and]

/-! ### Polynomial-Time Computability of `monotone3SATToZones` -/

open ComputableInPolyTime in
private theorem computableInPolyTime_mkDiffConstraint
    {α : Type} {encIn : α ↪ List Bool}
    {src dst : α → Option (ℕ × ℕ)} {strict : α → Bool} {val : α → ℤ}
    (hsrc : ComputableInPolyTime src encIn (encOption (encPair encNat encNat)))
    (hdst : ComputableInPolyTime dst encIn (encOption (encPair encNat encNat)))
    (hstrict : ComputableInPolyTime strict encIn encBool)
    (hval : ComputableInPolyTime val encIn encIntBin) :
    ComputableInPolyTime (fun x ↦ (src x, dst x, strict x, val x)) encIn encDiffConstraint := by
  unfold encDiffConstraint
  exact hsrc.prod (hdst.prod (hstrict.prod hval))

open ComputableInPolyTime in
private theorem computableInPolyTime_someVar
    {α : Type} {encIn : α ↪ List Bool} {q idx : α → ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hidx : ComputableInPolyTime idx encIn encNat) :
    ComputableInPolyTime (fun x ↦ (some (q x, idx x) : Option (ℕ × ℕ)))
      encIn (encOption (encPair encNat encNat)) :=
  (optionSome (encPair encNat encNat)).comp (hq.prod hidx)

open ComputableInPolyTime in
attribute [local irreducible] ComputableInPolyTime encList encPair encNat encUnary encBool
  encOption encIntBin encDiffConstraint in
private theorem computableInPolyTime_gadgetZSpec :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ gadgetZSpec p.1 p.2)
      (encPair encUnary encUnary) encZoneNodeSpec := by
  unfold encZoneNodeSpec
  let encP := encPair encUnary encUnary
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) encP encUnary := fst encUnary encUnary
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) encP encUnary := snd encUnary encUnary
  have hsep : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (14 : ℤ) * ((p.1 + 1 : ℕ) : ℤ) - 2)
      encP encIntBin :=
    intBin_sub' (intBin_mul' (const 14) (intBin_natCast_unary.comp (unary_add' hk (const 1))))
      (const 2)
  have hspan : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (14 : ℤ) * ((p.2 + 2 : ℕ) : ℤ) - 6)
      encP encIntBin :=
    intBin_sub' (intBin_mul' (const 14) (intBin_natCast_unary.comp (unary_add' hm (const 2))))
      (const 6)
  have he1 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ ((none, some (1, 3), true, (14 : ℤ) * ((p.1 + 1 : ℕ) : ℤ) - 2) :
        DiffConstraint)) encP encDiffConstraint :=
    computableInPolyTime_mkDiffConstraint (const none) (const (some (1, 3))) (const true) hsep
  have he2 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ ((some (0, 4), none, true, -((14 : ℤ) * ((p.1 + 1 : ℕ) : ℤ) - 2)) :
        DiffConstraint)) encP encDiffConstraint :=
    computableInPolyTime_mkDiffConstraint (const (some (0, 4))) (const none) (const true)
      (intBin_neg.comp hsep)
  have he3 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ ((some (0, 1), some (1, 6), true, (14 : ℤ) * ((p.2 + 2 : ℕ) : ℤ) - 6) :
        DiffConstraint)) encP encDiffConstraint :=
    computableInPolyTime_mkDiffConstraint (const (some (0, 1))) (const (some (1, 6))) (const true)
      hspan
  have hconsD : ∀ {f : ℕ × ℕ → DiffConstraint} {g : ℕ × ℕ → List DiffConstraint},
      ComputableInPolyTime f encP encDiffConstraint →
      ComputableInPolyTime g encP (encList encDiffConstraint) →
      ComputableInPolyTime (fun p ↦ f p :: g p) encP (encList encDiffConstraint) :=
    fun hf hg ↦ (cons encDiffConstraint).comp (hf.prod hg)
  have hdyn : ComputableInPolyTime (fun p : ℕ × ℕ ↦ gadgetZDynamicEdges p.1 p.2)
      encP (encList encDiffConstraint) :=
    (hconsD he1 (hconsD he2 (hconsD he3 (const [])))).of_enc_eq fun _ ↦ rfl
  have hedges : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ gadgetZStaticEdges ++ gadgetZDynamicEdges p.1 p.2)
      encP (encList encDiffConstraint) :=
    (listAppend encDiffConstraint).comp ((const gadgetZStaticEdges).prod hdyn)
  have hres : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        (gadgetZVars, ([] : List ℕ), gadgetZStaticEdges ++ gadgetZDynamicEdges p.1 p.2))
      encP (encPair (encList (encPair encNat encNat))
        (encPair (encList encNat) (encList encDiffConstraint))) :=
    (const gadgetZVars).prod ((const ([] : List ℕ)).prod hedges)
  exact hres.of_enc_eq fun _ ↦ rfl

open ComputableInPolyTime in
attribute [local irreducible] ComputableInPolyTime encList encPair encNat encUnary encBool in
private theorem computableInPolyTime_gadgetZ'BlockVars :
    ComputableInPolyTime gadgetZ'BlockVars encUnary (encList (encPair encNat encNat)) := by
  let encV := encPair encNat encNat
  have h3b : ComputableInPolyTime (fun b : ℕ ↦ 3 * b) encUnary encNat :=
    unary_to_binary.comp (unary_mul' (const 3) id')
  have h3b1 : ComputableInPolyTime (fun b : ℕ ↦ 3 * b + 1) encUnary encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 3) id') (const 1))
  have h3b2 : ComputableInPolyTime (fun b : ℕ ↦ 3 * b + 2) encUnary encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 3) id') (const 2))
  have hconsV : ∀ {f : ℕ → ℕ × ℕ} {g : ℕ → List (ℕ × ℕ)},
      ComputableInPolyTime f encUnary encV →
      ComputableInPolyTime g encUnary (encList encV) →
      ComputableInPolyTime (fun b ↦ f b :: g b) encUnary (encList encV) :=
    fun hf hg ↦ (cons encV).comp (hf.prod hg)
  exact (hconsV ((const 0).prod h3b) (hconsV ((const 1).prod h3b)
    (hconsV ((const 0).prod h3b1) (hconsV ((const 1).prod h3b1)
    (hconsV ((const 0).prod h3b2) (hconsV ((const 1).prod h3b2) (const []))))))).of_enc_eq
    fun _ ↦ rfl

open ComputableInPolyTime in
attribute [local irreducible] ComputableInPolyTime encList encPair encNat encUnary encBool
  encOption encIntBin in
private theorem computableInPolyTime_gadgetZ'DummyNegSlotEdges (j : ℕ) :
    ComputableInPolyTime (fun b : ℕ ↦ gadgetZ'DummyNegSlotEdges b j)
      encUnary (encList encDiffConstraint) := by
  have hidx : ComputableInPolyTime (fun b : ℕ ↦ 3 * b + j) encUnary encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 3) id') (const j))
  have hbase : ComputableInPolyTime (fun b : ℕ ↦ ((14 * b + 3 * j : ℕ) : ℤ)) encUnary encIntBin :=
    intBin_natCast_unary.comp (unary_add' (unary_mul' (const 14) id') (const (3 * j)))
  have hbase2 : ComputableInPolyTime (fun b : ℕ ↦ ((14 * b + 3 * j + 2 : ℕ) : ℤ))
      encUnary encIntBin :=
    intBin_natCast_unary.comp
      (unary_add' (unary_add' (unary_mul' (const 14) id') (const (3 * j))) (const 2))
  have hv0 := computableInPolyTime_someVar (const 0) hidx
  have hv1 := computableInPolyTime_someVar (const 1) hidx
  have he1 := computableInPolyTime_mkDiffConstraint (const none) hv0 (const false) hbase
  have he2 := computableInPolyTime_mkDiffConstraint hv0 (const none) (const false)
    (intBin_neg.comp hbase)
  have he3 := computableInPolyTime_mkDiffConstraint (const none) hv1 (const false) hbase2
  have he4 := computableInPolyTime_mkDiffConstraint hv1 (const none) (const false)
    (intBin_neg.comp hbase2)
  have hconsD : ∀ {f : ℕ → DiffConstraint} {g : ℕ → List DiffConstraint},
      ComputableInPolyTime f encUnary encDiffConstraint →
      ComputableInPolyTime g encUnary (encList encDiffConstraint) →
      ComputableInPolyTime (fun b ↦ f b :: g b) encUnary (encList encDiffConstraint) :=
    fun hf hg ↦ (cons encDiffConstraint).comp (hf.prod hg)
  exact (hconsD he1 (hconsD he2 (hconsD he3 (hconsD he4 (const []))))).of_enc_eq fun _ ↦ rfl

open ComputableInPolyTime in
attribute [local irreducible] ComputableInPolyTime encList encPair encNat encUnary encBool
  encOption encIntBin in
private theorem computableInPolyTime_gadgetZ'ClauseSlotEdges (j : ℕ) :
    ComputableInPolyTime (fun b : ℕ ↦ gadgetZ'ClauseSlotEdges b j)
      encUnary (encList encDiffConstraint) := by
  have hidx : ComputableInPolyTime (fun b : ℕ ↦ 3 * b + j) encUnary encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 3) id') (const j))
  have hlo : ComputableInPolyTime (fun b : ℕ ↦ ((14 * b + 3 * j : ℕ) : ℤ)) encUnary encIntBin :=
    intBin_natCast_unary.comp (unary_add' (unary_mul' (const 14) id') (const (3 * j)))
  have hhi : ComputableInPolyTime (fun b : ℕ ↦ ((14 * b + 3 * j + 2 : ℕ) : ℤ))
      encUnary encIntBin :=
    intBin_natCast_unary.comp
      (unary_add' (unary_add' (unary_mul' (const 14) id') (const (3 * j))) (const 2))
  have hv0 := computableInPolyTime_someVar (const 0) hidx
  have hv1 := computableInPolyTime_someVar (const 1) hidx
  have he1 := computableInPolyTime_mkDiffConstraint (const none) hv0 (const false) hhi
  have he2 := computableInPolyTime_mkDiffConstraint hv0 (const none) (const false)
    (intBin_neg.comp hlo)
  have he3 := computableInPolyTime_mkDiffConstraint (const none) hv1 (const false) hhi
  have he4 := computableInPolyTime_mkDiffConstraint hv1 (const none) (const false)
    (intBin_neg.comp hlo)
  have he5 := computableInPolyTime_mkDiffConstraint hv1 hv0 (const false) (const (0 : ℤ))
  have hconsD : ∀ {f : ℕ → DiffConstraint} {g : ℕ → List DiffConstraint},
      ComputableInPolyTime f encUnary encDiffConstraint →
      ComputableInPolyTime g encUnary (encList encDiffConstraint) →
      ComputableInPolyTime (fun b ↦ f b :: g b) encUnary (encList encDiffConstraint) :=
    fun hf hg ↦ (cons encDiffConstraint).comp (hf.prod hg)
  exact (hconsD he1 (hconsD he2 (hconsD he3 (hconsD he4 (hconsD he5 (const [])))))).of_enc_eq
    fun _ ↦ rfl

open ComputableInPolyTime in
attribute [local irreducible] ComputableInPolyTime encList encPair encNat encUnary encBool
  encOption encIntBin in
private theorem computableInPolyTime_gadgetZ'ClauseBlockEdges :
    ComputableInPolyTime gadgetZ'ClauseBlockEdges encUnary (encList encDiffConstraint) := by
  have hb : ComputableInPolyTime (fun i : ℕ ↦ i + 1) encUnary encUnary :=
    unary_add' id' (const 1)
  have h0 := (computableInPolyTime_gadgetZ'ClauseSlotEdges 0).comp hb
  have h1 := (computableInPolyTime_gadgetZ'ClauseSlotEdges 1).comp hb
  have h2 := (computableInPolyTime_gadgetZ'ClauseSlotEdges 2).comp hb
  have h12 := (listAppend encDiffConstraint).comp (h0.prod h1)
  exact ((listAppend encDiffConstraint).comp (h12.prod h2)).of_enc_eq fun _ ↦ rfl

open ComputableInPolyTime in
attribute [local irreducible] ComputableInPolyTime encList encPair encNat encUnary encBool
  encOption encIntBin in
private theorem computableInPolyTime_gadgetZ'PairLinkEdges :
    ComputableInPolyTime gadgetZ'PairLinkEdges
      (encPair (encPair (encPair encUnary encUnary) encNat)
        (encPair (encPair encUnary encUnary) encNat))
      (encList encDiffConstraint) := by
  let encO := encPair (encPair encUnary encUnary) encNat
  let encPP := encPair encO encO
  have ho1 : ComputableInPolyTime (fun p : GadgetOcc × GadgetOcc ↦ p.1) encPP encO :=
    fst encO encO
  have ho2 : ComputableInPolyTime (fun p : GadgetOcc × GadgetOcc ↦ p.2) encPP encO :=
    snd encO encO
  have hb1 : ComputableInPolyTime (fun p : GadgetOcc × GadgetOcc ↦ p.1.1.1) encPP encUnary :=
    (fst encUnary encUnary).comp ((fst (encPair encUnary encUnary) encNat).comp ho1)
  have hj1 : ComputableInPolyTime (fun p : GadgetOcc × GadgetOcc ↦ p.1.1.2) encPP encUnary :=
    (snd encUnary encUnary).comp ((fst (encPair encUnary encUnary) encNat).comp ho1)
  have hb2 : ComputableInPolyTime (fun p : GadgetOcc × GadgetOcc ↦ p.2.1.1) encPP encUnary :=
    (fst encUnary encUnary).comp ((fst (encPair encUnary encUnary) encNat).comp ho2)
  have hj2 : ComputableInPolyTime (fun p : GadgetOcc × GadgetOcc ↦ p.2.1.2) encPP encUnary :=
    (snd encUnary encUnary).comp ((fst (encPair encUnary encUnary) encNat).comp ho2)
  have hv1 : ComputableInPolyTime (fun p : GadgetOcc × GadgetOcc ↦ p.1.2) encPP encNat :=
    (snd (encPair encUnary encUnary) encNat).comp ho1
  have hv2 : ComputableInPolyTime (fun p : GadgetOcc × GadgetOcc ↦ p.2.2) encPP encNat :=
    (snd (encPair encUnary encUnary) encNat).comp ho2
  have hcond : ComputableInPolyTime (fun p : GadgetOcc × GadgetOcc ↦ p.1.2 == p.2.2)
      encPP encBool :=
    ComputableInPolyTime.beq hv1 hv2
  have hidx1 : ComputableInPolyTime (fun p : GadgetOcc × GadgetOcc ↦ 3 * p.1.1.1 + p.1.1.2)
      encPP encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 3) hb1) hj1)
  have hidx2 : ComputableInPolyTime (fun p : GadgetOcc × GadgetOcc ↦ 3 * p.2.1.1 + p.2.1.2)
      encPP encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 3) hb2) hj2)
  have hpos1 : ComputableInPolyTime
      (fun p : GadgetOcc × GadgetOcc ↦ ((14 * p.1.1.1 + 3 * p.1.1.2 : ℕ) : ℤ))
      encPP encIntBin :=
    intBin_natCast_unary.comp
      (unary_add' (unary_mul' (const 14) hb1) (unary_mul' (const 3) hj1))
  have hpos2 : ComputableInPolyTime
      (fun p : GadgetOcc × GadgetOcc ↦ ((14 * p.2.1.1 + 3 * p.2.1.2 : ℕ) : ℤ))
      encPP encIntBin :=
    intBin_natCast_unary.comp
      (unary_add' (unary_mul' (const 14) hb2) (unary_mul' (const 3) hj2))
  have hdelta : ComputableInPolyTime
      (fun p : GadgetOcc × GadgetOcc ↦
        ((14 * p.2.1.1 + 3 * p.2.1.2 : ℕ) : ℤ) - ((14 * p.1.1.1 + 3 * p.1.1.2 : ℕ) : ℤ))
      encPP encIntBin :=
    intBin_sub' hpos2 hpos1
  have hx1 := computableInPolyTime_someVar (const 0) hidx1
  have hx2 := computableInPolyTime_someVar (const 0) hidx2
  have hy1 := computableInPolyTime_someVar (const 1) hidx1
  have hy2 := computableInPolyTime_someVar (const 1) hidx2
  have he1 := computableInPolyTime_mkDiffConstraint hx1 hx2 (const false) hdelta
  have he2 := computableInPolyTime_mkDiffConstraint hx2 hx1 (const false) (intBin_neg.comp hdelta)
  have he3 := computableInPolyTime_mkDiffConstraint hy1 hy2 (const false) hdelta
  have he4 := computableInPolyTime_mkDiffConstraint hy2 hy1 (const false) (intBin_neg.comp hdelta)
  have hconsD : ∀ {f : GadgetOcc × GadgetOcc → DiffConstraint}
      {g : GadgetOcc × GadgetOcc → List DiffConstraint},
      ComputableInPolyTime f encPP encDiffConstraint →
      ComputableInPolyTime g encPP (encList encDiffConstraint) →
      ComputableInPolyTime (fun p ↦ f p :: g p) encPP (encList encDiffConstraint) :=
    fun hf hg ↦ (cons encDiffConstraint).comp (hf.prod hg)
  have hthen := hconsD he1 (hconsD he2 (hconsD he3 (hconsD he4 (const []))))
  exact (hcond.ite' hthen (const [])).of_enc_eq fun _ ↦ rfl

open ComputableInPolyTime in
attribute [local irreducible] ComputableInPolyTime encList encPair encNat encUnary encBool in
private theorem computableInPolyTime_gadgetOccurrences :
    ComputableInPolyTime gadgetOccurrences (encList (encList (encPair encNat encBool)))
      (encList (encPair (encPair encUnary encUnary) encNat)) := by
  let encL := encPair encNat encBool
  let encC := encList encL
  let encO := encPair (encPair encUnary encUnary) encNat
  have hzipC : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.zipIdx)
      (encList encC) (encList (encPair encC encUnary)) := zipIdx encC
  have hinner : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦ p.1.zipIdx.map fun q ↦ ((p.2 + 1, q.2), q.1.1))
      (encPair encC encUnary) (encList encO) := by
    have hzipL : ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦ p.1.zipIdx)
        (encPair encC encUnary) (encList (encPair encL encUnary)) :=
      (zipIdx encL).comp (fst encC encUnary)
    have hbody : ComputableInPolyTime
        (fun x : (Clause ℕ × ℕ) × (Literal ℕ × ℕ) ↦ ((x.1.2 + 1, x.2.2), x.2.1.1))
        (encPair (encPair encC encUnary) (encPair encL encUnary)) encO := by
      let encX := encPair (encPair encC encUnary) (encPair encL encUnary)
      have hp2 : ComputableInPolyTime (fun x : (Clause ℕ × ℕ) × (Literal ℕ × ℕ) ↦ x.1.2)
          encX encUnary :=
        (snd encC encUnary).comp (fst (encPair encC encUnary) (encPair encL encUnary))
      have hq2 : ComputableInPolyTime (fun x : (Clause ℕ × ℕ) × (Literal ℕ × ℕ) ↦ x.2.2)
          encX encUnary :=
        (snd encL encUnary).comp (snd (encPair encC encUnary) (encPair encL encUnary))
      have hq1 : ComputableInPolyTime (fun x : (Clause ℕ × ℕ) × (Literal ℕ × ℕ) ↦ x.2.1.1)
          encX encNat :=
        (fst encNat encBool).comp
          ((fst encL encUnary).comp (snd (encPair encC encUnary) (encPair encL encUnary)))
      exact ((unary_add' hp2 (const 1)).prod hq2).prod hq1
    exact mapWithInput hzipL hbody
  have hflat : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        (φ.zipIdx.map fun p ↦ p.1.zipIdx.map fun q ↦ ((p.2 + 1, q.2), q.1.1)).flatten)
      (encList encC) (encList encO) :=
    (flatten encO).comp ((map hinner).comp hzipC)
  exact hflat.of_enc_eq fun φ ↦ by simp [gadgetOccurrences, List.flatMap, encO]

open ComputableInPolyTime in
attribute [local irreducible] ComputableInPolyTime encList encPair encNat encUnary encBool
  encOption encIntBin encDiffConstraint in
private theorem computableInPolyTime_gadgetZ'Spec :
    ComputableInPolyTime gadgetZ'Spec (encList (encList (encPair encNat encBool)))
      encZoneNodeSpec := by
  unfold encZoneNodeSpec
  let encL := encPair encNat encBool
  let encC := encList encL
  let encO := encPair (encPair encUnary encUnary) encNat
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) (encList encC) encUnary :=
    length_list encC
  have hvars : ComputableInPolyTime (fun φ : CNF ℕ ↦ gadgetZ'Vars φ.length)
      (encList encC) (encList (encPair encNat encNat)) := by
    have hr := unary_range' (unary_add' hm (const 2))
    have hf := (flatten (encPair encNat encNat)).comp
      ((map computableInPolyTime_gadgetZ'BlockVars).comp hr)
    exact hf.of_enc_eq fun φ ↦ by simp [gadgetZ'Vars, List.flatMap]
  have hdneg : ComputableInPolyTime (fun φ : CNF ℕ ↦ gadgetZ'DummyNegEdges φ.length)
      (encList encC) (encList encDiffConstraint) := by
    have hm1 := unary_add' hm (const 1)
    have h0 := (computableInPolyTime_gadgetZ'DummyNegSlotEdges 0).comp hm1
    have h1 := (computableInPolyTime_gadgetZ'DummyNegSlotEdges 1).comp hm1
    have h2 := (computableInPolyTime_gadgetZ'DummyNegSlotEdges 2).comp hm1
    have h01 := (listAppend encDiffConstraint).comp (h0.prod h1)
    exact ((listAppend encDiffConstraint).comp (h01.prod h2)).of_enc_eq fun _ ↦ rfl
  have hcls : ComputableInPolyTime (fun φ : CNF ℕ ↦ gadgetZ'AllClauseEdges φ.length)
      (encList encC) (encList encDiffConstraint) := by
    have hr := unary_range' hm
    have hf := (flatten encDiffConstraint).comp
      ((map computableInPolyTime_gadgetZ'ClauseBlockEdges).comp hr)
    exact hf.of_enc_eq fun φ ↦ by simp [gadgetZ'AllClauseEdges, List.flatMap]
  have hlinks : ComputableInPolyTime gadgetZ'LinkEdges
      (encList encC) (encList encDiffConstraint) := by
    have hoccs : ComputableInPolyTime gadgetOccurrences (encList encC) (encList encO) :=
      computableInPolyTime_gadgetOccurrences
    have hinner : ComputableInPolyTime
        (fun x : CNF ℕ × GadgetOcc ↦
          (gadgetOccurrences x.1).flatMap fun o₂ ↦ gadgetZ'PairLinkEdges (x.2, o₂))
        (encPair (encList encC) encO) (encList encDiffConstraint) := by
      have hlist : ComputableInPolyTime (fun x : CNF ℕ × GadgetOcc ↦ gadgetOccurrences x.1)
          (encPair (encList encC) encO) (encList encO) :=
        hoccs.comp (fst (encList encC) encO)
      have hbody : ComputableInPolyTime
          (fun y : (CNF ℕ × GadgetOcc) × GadgetOcc ↦ gadgetZ'PairLinkEdges (y.1.2, y.2))
          (encPair (encPair (encList encC) encO) encO) (encList encDiffConstraint) := by
        have hpair : ComputableInPolyTime
            (fun y : (CNF ℕ × GadgetOcc) × GadgetOcc ↦ (y.1.2, y.2))
            (encPair (encPair (encList encC) encO) encO) (encPair encO encO) :=
          ((snd (encList encC) encO).comp (fst (encPair (encList encC) encO) encO)).prod
            (snd (encPair (encList encC) encO) encO)
        exact computableInPolyTime_gadgetZ'PairLinkEdges.comp hpair
      exact flatMapWithInput hlist hbody
    exact (flatMapWithInput hoccs hinner).of_enc_eq fun _ ↦ rfl
  have ha1 := (listAppend encDiffConstraint).comp ((const gadgetZ'DummyPosEdges).prod hdneg)
  have ha2 := (listAppend encDiffConstraint).comp (ha1.prod hcls)
  have ha3 := (listAppend encDiffConstraint).comp (ha2.prod hlinks)
  have hres : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (gadgetZ'Vars φ.length, ([] : List ℕ),
        gadgetZ'DummyPosEdges ++ gadgetZ'DummyNegEdges φ.length ++
        gadgetZ'AllClauseEdges φ.length ++ gadgetZ'LinkEdges φ))
      (encList encC)
      (encPair (encList (encPair encNat encNat))
        (encPair (encList encNat) (encList encDiffConstraint))) :=
    hvars.prod ((const ([] : List ℕ)).prod ha3)
  exact hres.of_enc_eq fun _ ↦ rfl

open ComputableInPolyTime in
attribute [local irreducible] ComputableInPolyTime encList encPair encNat encUnary encBool
  encOption encIntBin in
private theorem computableInPolyTime_partitionMonotoneClauses :
    ComputableInPolyTime partitionMonotoneClauses
      (encList (encList (encPair encNat encBool)))
      (encPair (encList (encList (encPair encNat encBool)))
        (encList (encList (encPair encNat encBool)))) := by
  let encL := encPair encNat encBool
  let encC := encList encL
  have hposC : ComputableInPolyTime (fun c : Clause ℕ ↦ c.all (fun l ↦ l.2)) encC encBool :=
    allWithInput id' ((snd encNat encBool).comp (snd encC encL))
  have hnegC : ComputableInPolyTime (fun c : Clause ℕ ↦ c.all (fun l ↦ !l.2)) encC encBool :=
    allWithInput id' ((bool_not.comp (snd encNat encBool)).comp (snd encC encL))
  exact ((filter hposC).prod (filter hnegC)).of_enc_eq fun _ ↦ rfl

open ComputableInPolyTime in
attribute [local irreducible] ComputableInPolyTime encList encPair encNat encUnary encBool
  encOption encIntBin encDiffConstraint encZoneNodeSpec gadgetZSpec gadgetZ'Spec in
private theorem computableInPolyTime_gadgetFromPartition :
    ComputableInPolyTime gadgetFromPartition
      (encPair (encList (encList (encPair encNat encBool)))
        (encList (encList (encPair encNat encBool))))
      encZoneNonEntailmentInstance := by
  unfold encZoneNonEntailmentInstance
  let encL := encPair encNat encBool
  let encC := encList encL
  let encF := encList encC
  let encPP := encPair encF encF
  have hp1 : ComputableInPolyTime (fun p : CNF ℕ × CNF ℕ ↦ p.1) encPP encF := fst encF encF
  have hord : ComputableInPolyTime (fun p : CNF ℕ × CNF ℕ ↦ p.1 ++ p.2) encPP encF :=
    listAppend encC
  have hk : ComputableInPolyTime (fun p : CNF ℕ × CNF ℕ ↦ p.1.length) encPP encUnary :=
    (length_list encC).comp hp1
  have hm : ComputableInPolyTime (fun p : CNF ℕ × CNF ℕ ↦ (p.1 ++ p.2).length) encPP encUnary :=
    (length_list encC).comp hord
  have hZ : ComputableInPolyTime
      (fun p : CNF ℕ × CNF ℕ ↦ gadgetZSpec p.1.length (p.1 ++ p.2).length)
      encPP encZoneNodeSpec :=
    computableInPolyTime_gadgetZSpec.comp (hk.prod hm)
  have hZ' : ComputableInPolyTime
      (fun p : CNF ℕ × CNF ℕ ↦ gadgetZ'Spec (p.1 ++ p.2)) encPP encZoneNodeSpec :=
    computableInPolyTime_gadgetZ'Spec.comp hord
  have hM : ComputableInPolyTime
      (fun p : CNF ℕ × CNF ℕ ↦ 14 * ((p.1 ++ p.2).length + 2)) encPP encNat :=
    unary_to_binary.comp (unary_mul' (const 14) (unary_add' hm (const 2)))
  have hres : ComputableInPolyTime
      (fun p : CNF ℕ × CNF ℕ ↦
        (gadgetZSpec p.1.length (p.1 ++ p.2).length,
          gadgetZ'Spec (p.1 ++ p.2), 14 * ((p.1 ++ p.2).length + 2)))
      encPP (encPair encZoneNodeSpec (encPair encZoneNodeSpec encNat)) :=
    hZ.prod (hZ'.prod hM)
  exact hres.of_enc_eq fun _ ↦ rfl

open ComputableInPolyTime in
attribute [local irreducible] ComputableInPolyTime encList encPair encNat encUnary encBool
  encOption encIntBin encDiffConstraint encZoneNodeSpec encZoneNonEntailmentInstance
  gadgetFromPartition partitionMonotoneClauses trivialEntailedInstance
  isMonotoneThreeClauseBool in
/-- **Polynomial-time reduction from `MonotoneThreeSAT` to `OneATAZoneNonEntailment`**
(`main.tex:966-979, 1677-1732`). -/
@[fun_prop]
theorem computableInPolyTime_monotone3SATToZones :
    ComputableInPolyTime monotone3SATToZones encCNF encZoneNonEntailmentInstance := by
  unfold encCNF
  let encL := encPair encNat encBool
  let encC := encList encL
  have hcond : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.all isMonotoneThreeClauseBool)
      (encList encC) encBool :=
    allWithInput id' (computableInPolyTime_isMonotoneThreeClauseBool.comp (snd (encList encC) encC))
  have hthen : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ gadgetFromPartition (partitionMonotoneClauses φ))
      (encList encC) encZoneNonEntailmentInstance :=
    computableInPolyTime_gadgetFromPartition.comp computableInPolyTime_partitionMonotoneClauses
  exact (hcond.ite' hthen (const trivialEntailedInstance)).of_enc_eq fun _ ↦ rfl

end Papers.arxiv_2501_17576
