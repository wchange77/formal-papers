module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Maderbacher, Roderick Bloem,
   "Reactive Synthesis Modulo Theories Using Abstraction Refinement", arXiv:2108.00090,
   https://arxiv.org/abs/2108.00090. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2108_00090.TSL
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructive Linear Rational Arithmetic Theory Solver (`LRALang`, `ℚ`)

This module constructs a verified first-order theory of Linear Rational Arithmetic (`LRALang`, `ℚ`)
equipped with a constructive Fourier–Motzkin quantifier-elimination and satisfiability procedure
(`lraSolver : TheorySolver LRALang ℚ`), substantiating the paper's theory assumptions
(`main.tex:165, 179-180`) unconditionally under standard Lean axioms.

## Main definitions

* `LRALang`, `LRALang.instStructureRat`: first-order language and structure of linear rational
  arithmetic over `ℚ`.
* `lraSolver`: constructive `TheorySolver LRALang ℚ` via Fourier–Motzkin elimination.
* `lraConst`, `lraAdd`, `lraLe`, `lraLt`, `lraEq`: term and formula constructors over `LRALang`.

## Main results

* `realize_lraConst`, `realize_lraAdd`, `realize_lraLe`, `realize_lraLt`, `realize_lraEq`:
  semantic realization lemmas for `LRALang` constructors.
-/

public section

namespace Papers.arxiv_2108_00090

open FirstOrder FirstOrder.Language

/-! ### Constructive Linear Rational Arithmetic (`LRALang`, `ℚ`) -/

/-- First-order signature of Linear Rational Arithmetic: rational constants (arity 0), unary scalar
multiplication by `q : ℚ` (arity 1), binary addition (arity 2), and binary ordering `≤` (arity 2).
-/
abbrev LRALang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => ℚ
    | 1 => ℚ
    | 2 => Unit
    | _ + 3 => Empty
  Relations
    | 2 => Unit
    | 0 => Empty
    | 1 => Empty
    | _ + 3 => Empty

/-- Standard interpretation of `LRALang` over `ℚ`. -/
instance LRALang.instStructureRat : LRALang.Structure ℚ where
  funMap {n} f v :=
    match n, f with
    | 0, q => q
    | 1, c => c * v 0
    | 2, () => v 0 + v 1
    | _ + 3, e => e.elim
  RelMap {n} r v :=
    match n, r with
    | 2, () => v 0 ≤ v 1
    | 0, e => e.elim
    | 1, e => e.elim
    | _ + 3, e => e.elim

/-! ### Fourier–Motzkin Quantifier Elimination and Satisfiability over `ℚ` -/

private structure Aff (n : ℕ) where
  coeff : Fin n → ℚ
  const : ℚ

private def Aff.eval {n : ℕ} (a : Aff n) (v : Fin n → ℚ) : ℚ :=
  (∑ i : Fin n, a.coeff i * v i) + a.const

private def Aff.ofConst {n : ℕ} (q : ℚ) : Aff n := ⟨fun _ ↦ 0, q⟩

private def Aff.ofVar {n : ℕ} (i : Fin n) : Aff n := ⟨fun j ↦ if j = i then 1 else 0, 0⟩

private def Aff.smul {n : ℕ} (c : ℚ) (a : Aff n) : Aff n := ⟨fun i ↦ c * a.coeff i, c * a.const⟩

private def Aff.add {n : ℕ} (a b : Aff n) : Aff n :=
  ⟨fun i ↦ a.coeff i + b.coeff i, a.const + b.const⟩

private def Aff.sub {n : ℕ} (a b : Aff n) : Aff n :=
  ⟨fun i ↦ a.coeff i - b.coeff i, a.const - b.const⟩

private def Aff.dropLast {n : ℕ} (a : Aff (n + 1)) : Aff n :=
  ⟨fun i ↦ a.coeff i.castSucc, a.const⟩

private theorem Aff.eval_ofConst {n : ℕ} (q : ℚ) (v : Fin n → ℚ) :
    (Aff.ofConst q).eval v = q := by
  simp [Aff.eval, Aff.ofConst]

private theorem Aff.eval_ofVar {n : ℕ} (i : Fin n) (v : Fin n → ℚ) :
    (Aff.ofVar i).eval v = v i := by
  simp [Aff.eval, Aff.ofVar]

private theorem Aff.eval_smul {n : ℕ} (c : ℚ) (a : Aff n) (v : Fin n → ℚ) :
    (a.smul c).eval v = c * a.eval v := by
  simp only [Aff.eval, Aff.smul, mul_add, Finset.mul_sum, mul_assoc]

private theorem Aff.eval_add {n : ℕ} (a b : Aff n) (v : Fin n → ℚ) :
    (a.add b).eval v = a.eval v + b.eval v := by
  simp only [Aff.eval, Aff.add, add_mul, Finset.sum_add_distrib]
  ring

private theorem Aff.eval_sub {n : ℕ} (a b : Aff n) (v : Fin n → ℚ) :
    (a.sub b).eval v = a.eval v - b.eval v := by
  simp only [Aff.eval, Aff.sub, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem Aff.eval_snoc {n : ℕ} (a : Aff (n + 1)) (v : Fin n → ℚ) (x : ℚ) :
    a.eval (Fin.snoc v x) = a.dropLast.eval v + a.coeff (Fin.last n) * x := by
  simp only [Aff.eval, Aff.dropLast, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private theorem fin_append_snoc {α : Type*} {n k : ℕ} (v : Fin n → α) (xs : Fin k → α) (x : α) :
    Fin.append v (Fin.snoc xs x) = Fin.snoc (Fin.append v xs) x := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have h1 : Fin.last (n.add k) = Fin.natAdd n (Fin.last k) := by ext; simp [Nat.add_eq]
    have h2 : Fin.last (n.add k) = Fin.last (n + k) := by ext; simp [Nat.add_eq]
    rw [h1, Fin.append_right, Fin.snoc_last, ← h1, h2]
    simp [Fin.snoc]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · have h1 : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := by ext; simp
      rw [h1, Fin.append_left, Fin.append_left]
    · have h1 : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := by ext; simp
      rw [h1, Fin.append_right, Fin.snoc_castSucc, Fin.append_right]

private def termToAff {n k : ℕ} : LRALang.Term (Fin n ⊕ Fin k) → Aff (n + k)
  | .var (.inl i) => Aff.ofVar (Fin.castAdd k i)
  | .var (.inr j) => Aff.ofVar (Fin.natAdd n j)
  | .func (l := 0) q _ => Aff.ofConst q
  | .func (l := 1) c ts => (termToAff (ts 0)).smul c
  | .func (l := 2) () ts => (termToAff (ts 0)).add (termToAff (ts 1))
  | .func (l := _ + 3) e _ => e.elim

private theorem termToAff_eval {n k : ℕ} (t : LRALang.Term (Fin n ⊕ Fin k))
    (v : Fin n → ℚ) (xs : Fin k → ℚ) :
    (termToAff t).eval (Fin.append v xs) = t.realize (Sum.elim v xs) := by
  induction t with
  | var x =>
    rcases x with i | j
    · simp [termToAff, Aff.eval_ofVar, Fin.append_left]
    · simp [termToAff, Aff.eval_ofVar, Fin.append_right]
  | func f ts ih =>
    rename_i l
    match l, f with
    | 0, q => simp only [termToAff, Aff.eval_ofConst]; rfl
    | 1, c =>
      simp only [termToAff, Aff.eval_smul, ih 0]
      rfl
    | 2, () =>
      simp only [termToAff, Aff.eval_add, ih 0, ih 1]
      rfl
    | _ + 3, e => exact e.elim

private structure LinAtom (n : ℕ) where
  aff : Aff n
  strict : Bool

private def LinAtom.Holds {n : ℕ} (a : LinAtom n) (v : Fin n → ℚ) : Prop :=
  if a.strict then 0 < a.aff.eval v else 0 ≤ a.aff.eval v

private def LinAtom.neg {n : ℕ} (a : LinAtom n) : LinAtom n :=
  ⟨a.aff.smul (-1), !a.strict⟩

private theorem LinAtom.holds_neg_iff {n : ℕ} (a : LinAtom n) (v : Fin n → ℚ) :
    a.neg.Holds v ↔ ¬ a.Holds v := by
  cases hs : a.strict <;>
    simp only [LinAtom.Holds, LinAtom.neg, hs, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Aff.eval_smul] <;>
    constructor <;> intro h <;> linarith

private abbrev LinDNF (n : ℕ) := List (List (LinAtom n))

private def LinDNF.Holds {n : ℕ} (d : LinDNF n) (v : Fin n → ℚ) : Prop :=
  ∃ c ∈ d, ∀ a ∈ c, a.Holds v

private def dnfOr {n : ℕ} (d₁ d₂ : LinDNF n) : LinDNF n := d₁ ++ d₂

private def dnfAnd {n : ℕ} (d₁ d₂ : LinDNF n) : LinDNF n :=
  d₁.flatMap fun c₁ ↦ d₂.map fun c₂ ↦ c₁ ++ c₂

private def dnfNot {n : ℕ} : LinDNF n → LinDNF n
  | [] => [ [] ]
  | c :: rest => dnfAnd (c.map fun a ↦ [a.neg]) (dnfNot rest)

private theorem dnfOr_holds_iff {n : ℕ} (d₁ d₂ : LinDNF n) (v : Fin n → ℚ) :
    (dnfOr d₁ d₂).Holds v ↔ d₁.Holds v ∨ d₂.Holds v := by
  simp only [dnfOr, LinDNF.Holds, List.mem_append]
  constructor
  · rintro ⟨c, hc | hc, h⟩
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, Or.inl hc, h⟩
    · exact ⟨c, Or.inr hc, h⟩

private theorem dnfAnd_holds_iff {n : ℕ} (d₁ d₂ : LinDNF n) (v : Fin n → ℚ) :
    (dnfAnd d₁ d₂).Holds v ↔ d₁.Holds v ∧ d₂.Holds v := by
  simp only [dnfAnd, LinDNF.Holds, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, h⟩
    exact ⟨⟨c₁, hc₁, fun a ha ↦ h a (List.mem_append_left c₂ ha)⟩,
      ⟨c₂, hc₂, fun a ha ↦ h a (List.mem_append_right c₁ ha)⟩⟩
  · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
    refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun a ha ↦ ?_⟩
    rcases List.mem_append.mp ha with h | h
    · exact h₁ a h
    · exact h₂ a h

private theorem dnfNot_holds_iff {n : ℕ} (d : LinDNF n) (v : Fin n → ℚ) :
    (dnfNot d).Holds v ↔ ¬ d.Holds v := by
  induction d with
  | nil => simp [dnfNot, LinDNF.Holds]
  | cons c rest ih =>
    rw [dnfNot, dnfAnd_holds_iff, ih]
    have hc : LinDNF.Holds (c.map fun a ↦ [a.neg]) v ↔ ¬ ∀ a ∈ c, a.Holds v := by
      simp only [LinDNF.Holds, List.mem_map]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩ hall
        exact (LinAtom.holds_neg_iff a v).mp (h a.neg (List.mem_singleton_self _)) (hall a ha)
      · intro h
        rw [Classical.not_forall] at h
        rcases h with ⟨a, ha⟩
        rw [Classical.not_imp] at ha
        refine ⟨[a.neg], ⟨a, ha.1, rfl⟩, fun b hb ↦ ?_⟩
        rw [List.mem_singleton.mp hb]
        exact (LinAtom.holds_neg_iff a v).mpr ha.2
    rw [hc]
    simp only [LinDNF.Holds, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ ⟨c', rfl | hmem, hall⟩
      · exact h1 hall
      · exact h2 ⟨c', hmem, hall⟩
    · intro h
      exact ⟨fun hall ↦ h ⟨c, Or.inl rfl, hall⟩,
        fun ⟨c', hmem, hall⟩ ↦ h ⟨c', Or.inr hmem, hall⟩⟩

/-! #### Single-Variable Fourier–Motzkin Elimination -/

private def fmBound {n : ℕ} (a : LinAtom (n + 1)) : Aff n :=
  a.aff.dropLast.smul (-(a.aff.coeff (Fin.last n))⁻¹)

private def fmZeroAtoms {n : ℕ} (c : List (LinAtom (n + 1))) : List (LinAtom n) :=
  (c.filter fun a ↦ decide (a.aff.coeff (Fin.last n) = 0)).map fun a ↦
    ⟨a.aff.dropLast, a.strict⟩

private def fmPosAtoms {n : ℕ} (c : List (LinAtom (n + 1))) : List (LinAtom (n + 1)) :=
  c.filter fun a ↦ decide (0 < a.aff.coeff (Fin.last n))

private def fmNegAtoms {n : ℕ} (c : List (LinAtom (n + 1))) : List (LinAtom (n + 1)) :=
  c.filter fun a ↦ decide (a.aff.coeff (Fin.last n) < 0)

private def elimLastConj {n : ℕ} (c : List (LinAtom (n + 1))) : List (LinAtom n) :=
  fmZeroAtoms c ++
    (fmPosAtoms c).flatMap fun l ↦
      (fmNegAtoms c).map fun u ↦
        ⟨(fmBound u).sub (fmBound l), l.strict || u.strict⟩

private theorem holds_pos_iff {n : ℕ} (a : LinAtom (n + 1)) (v : Fin n → ℚ) (x : ℚ)
    (hk : 0 < a.aff.coeff (Fin.last n)) :
    a.Holds (Fin.snoc v x) ↔
      if a.strict then (fmBound a).eval v < x else (fmBound a).eval v ≤ x := by
  have hk_ne : a.aff.coeff (Fin.last n) ≠ 0 := ne_of_gt hk
  have hrew : a.aff.eval (Fin.snoc v x) =
      a.aff.coeff (Fin.last n) * (x - (fmBound a).eval v) := by
    rw [Aff.eval_snoc, fmBound, Aff.eval_smul]
    have hmul : a.aff.coeff (Fin.last n) * (-(a.aff.coeff (Fin.last n))⁻¹ * a.aff.dropLast.eval v) =
        -a.aff.dropLast.eval v := by
      calc a.aff.coeff (Fin.last n) * (-(a.aff.coeff (Fin.last n))⁻¹ * a.aff.dropLast.eval v)
        _ = -(a.aff.coeff (Fin.last n) * (a.aff.coeff (Fin.last n))⁻¹) * a.aff.dropLast.eval v := by
            ring
        _ = -1 * a.aff.dropLast.eval v := by rw [mul_inv_cancel₀ hk_ne]
        _ = -a.aff.dropLast.eval v := by ring
    linarith
  cases hs : a.strict <;> simp only [LinAtom.Holds, hs, Bool.false_eq_true, ↓reduceIte, hrew]
  · constructor
    · intro h
      have : 0 ≤ x - (fmBound a).eval v := nonneg_of_mul_nonneg_right h hk
      linarith
    · intro h
      exact mul_nonneg (le_of_lt hk) (sub_nonneg.mpr h)
  · constructor
    · intro h
      have : 0 < x - (fmBound a).eval v := pos_of_mul_pos_right h (le_of_lt hk)
      linarith
    · intro h
      exact mul_pos hk (sub_pos.mpr h)

private theorem holds_neg_coeff_iff {n : ℕ} (a : LinAtom (n + 1)) (v : Fin n → ℚ) (x : ℚ)
    (hk : a.aff.coeff (Fin.last n) < 0) :
    a.Holds (Fin.snoc v x) ↔
      if a.strict then x < (fmBound a).eval v else x ≤ (fmBound a).eval v := by
  have hk_ne : a.aff.coeff (Fin.last n) ≠ 0 := ne_of_lt hk
  have hpos : 0 < -a.aff.coeff (Fin.last n) := neg_pos.mpr hk
  have hrew : a.aff.eval (Fin.snoc v x) =
      (-a.aff.coeff (Fin.last n)) * ((fmBound a).eval v - x) := by
    rw [Aff.eval_snoc, fmBound, Aff.eval_smul]
    have hmul : (-a.aff.coeff (Fin.last n)) *
        (-(a.aff.coeff (Fin.last n))⁻¹ * a.aff.dropLast.eval v) = a.aff.dropLast.eval v := by
      calc (-a.aff.coeff (Fin.last n)) * (-(a.aff.coeff (Fin.last n))⁻¹ * a.aff.dropLast.eval v)
        _ = (a.aff.coeff (Fin.last n) * (a.aff.coeff (Fin.last n))⁻¹) * a.aff.dropLast.eval v := by
            ring
        _ = 1 * a.aff.dropLast.eval v := by rw [mul_inv_cancel₀ hk_ne]
        _ = a.aff.dropLast.eval v := by ring
    linarith
  cases hs : a.strict <;> simp only [LinAtom.Holds, hs, Bool.false_eq_true, ↓reduceIte, hrew]
  · constructor
    · intro h
      have : 0 ≤ (fmBound a).eval v - x := nonneg_of_mul_nonneg_right h hpos
      linarith
    · intro h
      exact mul_nonneg (le_of_lt hpos) (sub_nonneg.mpr h)
  · constructor
    · intro h
      have : 0 < (fmBound a).eval v - x := pos_of_mul_pos_right h (le_of_lt hpos)
      linarith
    · intro h
      exact mul_pos hpos (sub_pos.mpr h)

private def maxLower : List (ℚ × Bool) → Option (ℚ × Bool)
  | [] => none
  | p :: rest =>
    match maxLower rest with
    | none => some p
    | some q =>
      if p.1 > q.1 then some p
      else if p.1 < q.1 then some q
      else some (p.1, p.2 || q.2)

private theorem maxLower_spec (ls : List (ℚ × Bool)) :
    match maxLower ls with
    | none => ls = []
    | some m =>
      m ∈ ls ∧ ∀ p ∈ ls, p.1 < m.1 ∨ (p.1 = m.1 ∧ (p.2 = true → m.2 = true)) := by
  induction ls with
  | nil => rfl
  | cons p rest ih =>
    unfold maxLower
    cases hm : maxLower rest with
    | none =>
      rw [hm] at ih; subst ih
      exact ⟨List.mem_cons_self .., fun q hq ↦ by
        rw [List.mem_singleton.mp hq]; exact Or.inr ⟨rfl, id⟩⟩
    | some q =>
      rw [hm] at ih
      rcases ih with ⟨hq_mem, hq_max⟩
      by_cases hgt : p.1 > q.1
      · simp only [hgt, ↓reduceIte]
        refine ⟨List.mem_cons_self .., fun r hr ↦ ?_⟩
        rcases List.mem_cons.mp hr with rfl | hrm
        · exact Or.inr ⟨rfl, id⟩
        · rcases hq_max r hrm with hlt | ⟨heq, _⟩
          · exact Or.inl (lt_trans hlt hgt)
          · exact Or.inl (heq ▸ hgt)
      · simp only [hgt, ↓reduceIte]
        by_cases hlt : p.1 < q.1
        · simp only [hlt, ↓reduceIte]
          refine ⟨List.mem_cons_of_mem _ hq_mem, fun r hr ↦ ?_⟩
          rcases List.mem_cons.mp hr with rfl | hrm
          · exact Or.inl hlt
          · exact hq_max r hrm
        · simp only [hlt, ↓reduceIte]
          have hpq : p.1 = q.1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          have hmem : (p.1, p.2 || q.2) ∈ p :: rest := by
            cases hp2 : p.2
            · simp only [Bool.false_or]
              exact List.mem_cons_of_mem _ (by rwa [hpq])
            · simp only [Bool.true_or]
              have hp_eq : (p.1, true) = p := Prod.ext rfl hp2.symm
              rw [hp_eq]
              exact List.mem_cons_self ..
          refine ⟨hmem, fun r hr ↦ ?_⟩
          rcases List.mem_cons.mp hr with rfl | hrm
          · exact Or.inr ⟨rfl, fun h ↦ by simp [h]⟩
          · rcases hq_max r hrm with hlt' | ⟨heq, hst⟩
            · exact Or.inl (hpq ▸ hlt')
            · exact Or.inr ⟨heq.trans hpq.symm, fun h ↦ by simp [hst h]⟩

private def minUpper : List (ℚ × Bool) → Option (ℚ × Bool)
  | [] => none
  | p :: rest =>
    match minUpper rest with
    | none => some p
    | some q =>
      if p.1 < q.1 then some p
      else if p.1 > q.1 then some q
      else some (p.1, p.2 || q.2)

private theorem minUpper_spec (us : List (ℚ × Bool)) :
    match minUpper us with
    | none => us = []
    | some m =>
      m ∈ us ∧ ∀ p ∈ us, m.1 < p.1 ∨ (p.1 = m.1 ∧ (p.2 = true → m.2 = true)) := by
  induction us with
  | nil => rfl
  | cons p rest ih =>
    unfold minUpper
    cases hm : minUpper rest with
    | none =>
      rw [hm] at ih; subst ih
      exact ⟨List.mem_cons_self .., fun q hq ↦ by
        rw [List.mem_singleton.mp hq]; exact Or.inr ⟨rfl, id⟩⟩
    | some q =>
      rw [hm] at ih
      rcases ih with ⟨hq_mem, hq_min⟩
      by_cases hlt : p.1 < q.1
      · simp only [hlt, ↓reduceIte]
        refine ⟨List.mem_cons_self .., fun r hr ↦ ?_⟩
        rcases List.mem_cons.mp hr with rfl | hrm
        · exact Or.inr ⟨rfl, id⟩
        · rcases hq_min r hrm with hgt' | ⟨heq, _⟩
          · exact Or.inl (lt_trans hlt hgt')
          · exact Or.inl (heq ▸ hlt)
      · simp only [hlt, ↓reduceIte]
        by_cases hgt : p.1 > q.1
        · simp only [hgt, ↓reduceIte]
          refine ⟨List.mem_cons_of_mem _ hq_mem, fun r hr ↦ ?_⟩
          rcases List.mem_cons.mp hr with rfl | hrm
          · exact Or.inl hgt
          · exact hq_min r hrm
        · simp only [hgt, ↓reduceIte]
          have hpq : p.1 = q.1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          have hmem : (p.1, p.2 || q.2) ∈ p :: rest := by
            cases hp2 : p.2
            · simp only [Bool.false_or]
              exact List.mem_cons_of_mem _ (by rwa [hpq])
            · simp only [Bool.true_or]
              have hp_eq : (p.1, true) = p := Prod.ext rfl hp2.symm
              rw [hp_eq]
              exact List.mem_cons_self ..
          refine ⟨hmem, fun r hr ↦ ?_⟩
          rcases List.mem_cons.mp hr with rfl | hrm
          · exact Or.inr ⟨rfl, fun h ↦ by simp [h]⟩
          · rcases hq_min r hrm with hgt' | ⟨heq, hst⟩
            · exact Or.inl (hpq ▸ hgt')
            · exact Or.inr ⟨heq.trans hpq.symm, fun h ↦ by simp [hst h]⟩

private theorem exists_between_bounds (ls us : List (ℚ × Bool))
    (hcompat : ∀ l ∈ ls, ∀ u ∈ us, if l.2 || u.2 then l.1 < u.1 else l.1 ≤ u.1) :
    ∃ x : ℚ,
      (∀ l ∈ ls, if l.2 then l.1 < x else l.1 ≤ x) ∧
      (∀ u ∈ us, if u.2 then x < u.1 else x ≤ u.1) := by
  have hL := maxLower_spec ls
  have hU := minUpper_spec us
  cases hml : maxLower ls with
  | none =>
    rw [hml] at hL; subst hL
    cases hmu : minUpper us with
    | none => rw [hmu] at hU; subst hU; exact ⟨0, by simp, by simp⟩
    | some u =>
      rw [hmu] at hU; rcases hU with ⟨_, hu_min⟩
      refine ⟨u.1 - 1, by simp, fun p hp ↦ ?_⟩
      rcases hu_min p hp with hlt | ⟨heq, _⟩
      · cases p.2 <;> simp <;> linarith
      · cases p.2 <;> simp <;> linarith
  | some l =>
    rw [hml] at hL; rcases hL with ⟨hl_mem, hl_max⟩
    cases hmu : minUpper us with
    | none =>
      rw [hmu] at hU; subst hU
      refine ⟨l.1 + 1, fun p hp ↦ ?_, by simp⟩
      rcases hl_max p hp with hlt | ⟨heq, _⟩
      · cases p.2 <;> simp <;> linarith
      · cases p.2 <;> simp <;> linarith
    | some u =>
      rw [hmu] at hU; rcases hU with ⟨hu_mem, hu_min⟩
      have hlu := hcompat l hl_mem u hu_mem
      by_cases hlt : l.1 < u.1
      · refine ⟨(l.1 + u.1) / 2, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
        · rcases hl_max p hp with h | ⟨heq, _⟩ <;> cases p.2 <;> simp <;> linarith
        · rcases hu_min p hp with h | ⟨heq, _⟩ <;> cases p.2 <;> simp <;> linarith
      · have heq_lu : l.1 = u.1 := by
          cases hst : l.2 || u.2 <;>
            simp only [hst, Bool.false_eq_true, ↓reduceIte] at hlu <;> linarith
        have hl2 : l.2 = false := by
          by_contra h
          have : l.2 = true := Bool.eq_true_of_not_eq_false h
          simp only [this, Bool.true_or, ↓reduceIte] at hlu
          exact hlt hlu
        have hu2 : u.2 = false := by
          by_contra h
          have : u.2 = true := Bool.eq_true_of_not_eq_false h
          simp only [this, Bool.or_true, ↓reduceIte] at hlu
          exact hlt hlu
        refine ⟨l.1, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
        · rcases hl_max p hp with h | ⟨heq, hst⟩
          · cases p.2 <;> simp <;> linarith
          · cases hp2 : p.2
            · simp [heq]
            · exact absurd (hst hp2) (by simp [hl2])
        · rcases hu_min p hp with h | ⟨heq, hst⟩
          · cases p.2 <;> simp <;> linarith
          · cases hp2 : p.2
            · simp [heq, heq_lu]
            · exact absurd (hst hp2) (by simp [hu2])

private theorem elimLastConj_holds_iff {n : ℕ} (c : List (LinAtom (n + 1))) (v : Fin n → ℚ) :
    (∀ a ∈ elimLastConj c, a.Holds v) ↔ ∃ x : ℚ, ∀ a ∈ c, a.Holds (Fin.snoc v x) := by
  constructor
  · intro hall
    have hzeros : ∀ a ∈ c, a.aff.coeff (Fin.last n) = 0 →
        if a.strict then 0 < a.aff.dropLast.eval v else 0 ≤ a.aff.dropLast.eval v := by
      intro a ha hk0
      have hmem : (⟨a.aff.dropLast, a.strict⟩ : LinAtom n) ∈ elimLastConj c := by
        refine List.mem_append_left _ (List.mem_map.mpr ⟨a, ?_, rfl⟩)
        exact List.mem_filter.mpr ⟨ha, decide_eq_true hk0⟩
      exact hall _ hmem
    let ls : List (ℚ × Bool) := (fmPosAtoms c).map fun a ↦ ((fmBound a).eval v, a.strict)
    let us : List (ℚ × Bool) := (fmNegAtoms c).map fun a ↦ ((fmBound a).eval v, a.strict)
    have hcompat : ∀ l ∈ ls, ∀ u ∈ us, if l.2 || u.2 then l.1 < u.1 else l.1 ≤ u.1 := by
      rintro l hl u hu
      rcases List.mem_map.mp hl with ⟨a, ha_pos, rfl⟩
      rcases List.mem_map.mp hu with ⟨b, hb_neg, rfl⟩
      have hmem : (⟨(fmBound b).sub (fmBound a), a.strict || b.strict⟩ : LinAtom n) ∈
          elimLastConj c := by
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha_pos, ?_⟩)
        exact List.mem_map.mpr ⟨b, hb_neg, rfl⟩
      have hh := hall _ hmem
      simp only [LinAtom.Holds, Aff.eval_sub] at hh
      cases hst : a.strict || b.strict <;>
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hh ⊢ <;> linarith
    obtain ⟨x, hxL, hxU⟩ := exists_between_bounds ls us hcompat
    refine ⟨x, fun a ha ↦ ?_⟩
    rcases lt_trichotomy (a.aff.coeff (Fin.last n)) 0 with hneg | hzero | hpos
    · rw [holds_neg_coeff_iff a v x hneg]
      exact hxU _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true hneg⟩, rfl⟩)
    · have hz := hzeros a ha hzero
      simp only [LinAtom.Holds, Aff.eval_snoc, hzero, zero_mul, add_zero]
      exact hz
    · rw [holds_pos_iff a v x hpos]
      exact hxL _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true hpos⟩, rfl⟩)
  · rintro ⟨x, hx⟩ a ha
    rcases List.mem_append.mp ha with hz | hlu
    · rcases List.mem_map.mp hz with ⟨b, hb_f, rfl⟩
      rcases List.mem_filter.mp hb_f with ⟨hb_c, hb0⟩
      have hk0 : b.aff.coeff (Fin.last n) = 0 := of_decide_eq_true hb0
      have hbx := hx b hb_c
      simp only [LinAtom.Holds, Aff.eval_snoc, hk0, zero_mul, add_zero] at hbx
      exact hbx
    · rcases List.mem_flatMap.mp hlu with ⟨l, hl_f, hmu⟩
      rcases List.mem_map.mp hmu with ⟨u, hu_f, rfl⟩
      rcases List.mem_filter.mp hl_f with ⟨hl_c, hl_p⟩
      rcases List.mem_filter.mp hu_f with ⟨hu_c, hu_n⟩
      have h1 := (holds_pos_iff l v x (of_decide_eq_true hl_p)).mp (hx l hl_c)
      have h2 := (holds_neg_coeff_iff u v x (of_decide_eq_true hu_n)).mp (hx u hu_c)
      simp only [LinAtom.Holds, Aff.eval_sub]
      cases hl : l.strict <;> cases hu : u.strict <;>
        simp only [hl, hu, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_eq_true,
          ↓reduceIte] at h1 h2 ⊢ <;>
        linarith

private def elimLastDNF {n : ℕ} (d : LinDNF (n + 1)) : LinDNF n := d.map elimLastConj

private theorem elimLastDNF_holds_iff {n : ℕ} (d : LinDNF (n + 1)) (v : Fin n → ℚ) :
    (elimLastDNF d).Holds v ↔ ∃ x : ℚ, d.Holds (Fin.snoc v x) := by
  simp only [elimLastDNF, LinDNF.Holds, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hall⟩
    obtain ⟨x, hx⟩ := (elimLastConj_holds_iff c v).mp hall
    exact ⟨x, c, hc, hx⟩
  · rintro ⟨x, c, hc, hx⟩
    exact ⟨elimLastConj c, ⟨c, hc, rfl⟩, (elimLastConj_holds_iff c v).mpr ⟨x, hx⟩⟩

private def bformToDNF {n : ℕ} : ∀ {k : ℕ}, LRALang.BoundedFormula (Fin n) k → LinDNF (n + k)
  | _, .falsum => []
  | _, .equal t₁ t₂ =>
    [ [⟨(termToAff t₁).sub (termToAff t₂), false⟩, ⟨(termToAff t₂).sub (termToAff t₁), false⟩] ]
  | _, .rel (l := 2) () ts => [ [⟨(termToAff (ts 1)).sub (termToAff (ts 0)), false⟩] ]
  | _, .rel (l := 0) e _ => e.elim
  | _, .rel (l := 1) e _ => e.elim
  | _, .rel (l := _ + 3) e _ => e.elim
  | _, .imp φ ψ => dnfOr (dnfNot (bformToDNF φ)) (bformToDNF ψ)
  | k, .all φ => dnfNot (elimLastDNF (n := n + k) (dnfNot (bformToDNF (k := k + 1) φ)))

private theorem bformToDNF_holds_iff {n k : ℕ} (φ : LRALang.BoundedFormula (Fin n) k)
    (v : Fin n → ℚ) (xs : Fin k → ℚ) :
    (bformToDNF φ).Holds (Fin.append v xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => simp [bformToDNF, LinDNF.Holds, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [bformToDNF, LinDNF.Holds, exists_eq_left, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LinAtom.Holds, Bool.false_eq_true,
      ↓reduceIte, Aff.eval_sub, termToAff_eval, BoundedFormula.Realize]
    constructor
    · rintro ⟨h1, h2⟩; linarith
    · intro h; rw [h, sub_self]; exact ⟨le_refl _, le_refl _⟩
  | rel r ts =>
    rename_i l
    match l, r with
    | 0, e => exact e.elim
    | 1, e => exact e.elim
    | 2, () =>
      simp only [bformToDNF, LinDNF.Holds, List.mem_singleton, exists_eq_left, forall_eq,
        LinAtom.Holds, Bool.false_eq_true, ↓reduceIte, Aff.eval_sub, termToAff_eval,
        sub_nonneg]
      rfl
    | _ + 3, e => exact e.elim
  | imp φ ψ ih₁ ih₂ =>
    rw [bformToDNF, dnfOr_holds_iff, dnfNot_holds_iff, ih₁, ih₂, BoundedFormula.realize_imp]
    tauto
  | all φ ih =>
    rw [bformToDNF, dnfNot_holds_iff, elimLastDNF_holds_iff, BoundedFormula.realize_all]
    simp only [dnfNot_holds_iff, ← fin_append_snoc, ih, not_exists, not_not]

/-! #### Reification of `LinDNF` to Quantifier-Free `LRALang.Formula` and Satisfiability -/

private def affToTerm {n : ℕ} (a : Aff n) : LRALang.Term (Fin n) :=
  (List.finRange n).foldr
    (fun i acc ↦ Term.func (l := 2) () ![Term.func (l := 1) (a.coeff i) ![Term.var i], acc])
    (Term.func (l := 0) a.const Fin.elim0)

private theorem affToTerm_realize {n : ℕ} (a : Aff n) (v : Fin n → ℚ) :
    (affToTerm a).realize v = a.eval v := by
  unfold affToTerm Aff.eval
  have hfold : ∀ (ls : List (Fin n)),
      (ls.foldr
        (fun i acc ↦ Term.func (L := LRALang) (l := 2) ()
          ![Term.func (L := LRALang) (l := 1) (a.coeff i) ![Term.var i], acc])
        (Term.func (L := LRALang) (l := 0) a.const Fin.elim0)).realize v =
      (ls.map fun i ↦ a.coeff i * v i).sum + a.const := by
    intro ls
    induction ls with
    | nil =>
      change a.const = 0 + a.const
      ring
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons]
      change a.coeff i * v i +
        (rest.foldr
          (fun i acc ↦ Term.func (L := LRALang) (l := 2) ()
            ![Term.func (L := LRALang) (l := 1) (a.coeff i) ![Term.var i], acc])
          (Term.func (L := LRALang) (l := 0) a.const Fin.elim0)).realize v = _
      rw [ih, add_assoc]
  rw [hfold]
  rfl

private def atomToFormula {n : ℕ} (a : LinAtom n) : LRALang.Formula (Fin n) :=
  let zeroT : LRALang.Term (Fin n ⊕ Fin 0) := Term.func (l := 0) (0 : ℚ) Fin.elim0
  let affT : LRALang.Term (Fin n ⊕ Fin 0) := (affToTerm a.aff).relabel Sum.inl
  if a.strict then
    (BoundedFormula.rel (l := 2) () ![affT, zeroT]).not
  else
    BoundedFormula.rel (l := 2) () ![zeroT, affT]

private theorem atomToFormula_isQF {n : ℕ} (a : LinAtom n) : (atomToFormula a).IsQF := by
  unfold atomToFormula
  split_ifs
  · exact BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.isQF (.rel _ _)) .falsum
  · exact BoundedFormula.IsAtomic.isQF (.rel _ _)

private theorem atomToFormula_realize_iff {n : ℕ} (a : LinAtom n) (v : Fin n → ℚ) :
    (atomToFormula a).Realize v ↔ a.Holds v := by
  unfold atomToFormula LinAtom.Holds
  have haff : ∀ (xs : Fin 0 → ℚ),
      ((affToTerm a.aff).relabel Sum.inl : LRALang.Term (Fin n ⊕ Fin 0)).realize
        (Sum.elim v xs) = a.aff.eval v := by
    intro xs
    rw [Term.realize_relabel, ← affToTerm_realize]
    rfl
  cases hs : a.strict <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Formula.Realize, BoundedFormula.Realize]
    change (0 : ℚ) ≤
      ((affToTerm a.aff).relabel Sum.inl : LRALang.Term (Fin n ⊕ Fin 0)).realize
        (Sum.elim v _) ↔ 0 ≤ a.aff.eval v
    rw [haff]
  · rw [Formula.realize_not, Formula.Realize, BoundedFormula.Realize]
    change ¬ (((affToTerm a.aff).relabel Sum.inl : LRALang.Term (Fin n ⊕ Fin 0)).realize
        (Sum.elim v _) ≤ 0) ↔ 0 < a.aff.eval v
    rw [haff, not_le]

private def conjToFormula {n : ℕ} : List (LinAtom n) → LRALang.Formula (Fin n)
  | [] => ⊤
  | a :: rest => atomToFormula a ⊓ conjToFormula rest

private theorem conjToFormula_isQF {n : ℕ} (c : List (LinAtom n)) : (conjToFormula c).IsQF := by
  induction c with
  | nil => exact BoundedFormula.IsQF.not .falsum
  | cons a rest ih => exact BoundedFormula.IsQF.inf (atomToFormula_isQF a) ih

private theorem conjToFormula_realize_iff {n : ℕ} (c : List (LinAtom n)) (v : Fin n → ℚ) :
    (conjToFormula c).Realize v ↔ ∀ a ∈ c, a.Holds v := by
  induction c with
  | nil => simp [conjToFormula]
  | cons a rest ih => simp [conjToFormula, atomToFormula_realize_iff, ih]

private def dnfToFormula {n : ℕ} : LinDNF n → LRALang.Formula (Fin n)
  | [] => ⊥
  | c :: rest => conjToFormula c ⊔ dnfToFormula rest

private theorem dnfToFormula_isQF {n : ℕ} (d : LinDNF n) : (dnfToFormula d).IsQF := by
  induction d with
  | nil => exact .falsum
  | cons c rest ih => exact BoundedFormula.IsQF.sup (conjToFormula_isQF c) ih

private theorem dnfToFormula_realize_iff {n : ℕ} (d : LinDNF n) (v : Fin n → ℚ) :
    (dnfToFormula d).Realize v ↔ d.Holds v := by
  induction d with
  | nil => simp [dnfToFormula, LinDNF.Holds]
  | cons c rest ih =>
    simp only [dnfToFormula, Formula.realize_sup, conjToFormula_realize_iff, ih, LinDNF.Holds,
      List.mem_cons]
    constructor
    · rintro (h | ⟨c', hc', h⟩)
      · exact ⟨c, Or.inl rfl, h⟩
      · exact ⟨c', Or.inr hc', h⟩
    · rintro ⟨c', rfl | hc', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨c', hc', h⟩

private def elimAllDNF : ∀ {n : ℕ}, LinDNF n → LinDNF 0
  | 0, d => d
  | _ + 1, d => elimAllDNF (elimLastDNF d)

private theorem elimAllDNF_holds_iff :
    ∀ {n : ℕ} (d : LinDNF n), (elimAllDNF d).Holds Fin.elim0 ↔ ∃ v : Fin n → ℚ, d.Holds v
  | 0, d => by
    constructor
    · intro h; exact ⟨Fin.elim0, h⟩
    · rintro ⟨v, hv⟩
      have : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      rwa [← this]
  | n + 1, d => by
    rw [elimAllDNF, elimAllDNF_holds_iff]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨x, hx⟩ := (elimLastDNF_holds_iff d v).mp hv
      exact ⟨Fin.snoc v x, hx⟩
    · rintro ⟨v, hv⟩
      refine ⟨Fin.init v, (elimLastDNF_holds_iff d (Fin.init v)).mpr ⟨v (Fin.last n), ?_⟩⟩
      simpa [Fin.snoc_init_self] using hv

private def evalDNF0 (d : LinDNF 0) : Bool :=
  d.any fun c ↦ c.all fun a ↦
    if a.strict then decide (0 < a.aff.const) else decide (0 ≤ a.aff.const)

private theorem evalDNF0_eq_true_iff (d : LinDNF 0) :
    evalDNF0 d = true ↔ d.Holds Fin.elim0 := by
  simp only [evalDNF0, List.any_eq_true, List.all_eq_true, LinDNF.Holds, LinAtom.Holds, Aff.eval,
    Fin.sum_univ_zero, zero_add]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ forall_congr' fun a ↦
    imp_congr_right fun _ ↦ ?_
  cases a.strict <;> simp

/-- Constructive `TheorySolver` for Linear Rational Arithmetic (`LRALang`, `ℚ`) via Fourier–Motzkin
quantifier elimination (`main.tex:165, 179-180`). -/
def lraSolver : TheorySolver LRALang ℚ where
  sat {n} φ := evalDNF0 (elimAllDNF (bformToDNF (k := 0) φ))
  sat_eq_true_iff {n} φ := by
    rw [evalDNF0_eq_true_iff, elimAllDNF_holds_iff]
    refine exists_congr fun v ↦ ?_
    have h1 := bformToDNF_holds_iff (k := 0) φ v Fin.elim0
    have happ : Fin.append v (Fin.elim0 : Fin 0 → ℚ) = v := by
      funext i
      have : i = Fin.castAdd 0 i := by ext; rfl
      conv_lhs => rw [this]
      exact Fin.append_left v Fin.elim0 i
    rwa [happ] at h1
  quantElim {n} φ := dnfToFormula (bformToDNF (k := 0) φ)
  quantElim_isQF {n} φ := dnfToFormula_isQF _
  quantElim_realize_iff {n} φ v := by
    rw [dnfToFormula_realize_iff]
    have h1 := bformToDNF_holds_iff (k := 0) φ v Fin.elim0
    have happ : Fin.append v (Fin.elim0 : Fin 0 → ℚ) = v := by
      funext i
      have : i = Fin.castAdd 0 i := by ext; rfl
      conv_lhs => rw [this]
      exact Fin.append_left v Fin.elim0 i
    rwa [happ] at h1


/-! ### Term and Formula Constructors for `LRALang` -/

/-- Rational constant term `q` in `LRALang`. -/
def lraConst {V : Type*} (q : ℚ) : LRALang.Term V := .func (l := 0) q Fin.elim0

/-- Addition term `t₁ + t₂` in `LRALang`. -/
def lraAdd {V : Type*} (t₁ t₂ : LRALang.Term V) : LRALang.Term V :=
  .func (l := 2) () ![t₁, t₂]

/-- Non-strict inequality formula `t₁ ≤ t₂` in `LRALang`. -/
def lraLe {V : Type*} (t₁ t₂ : LRALang.Term V) : LRALang.Formula V :=
  BoundedFormula.rel (l := 2) () ![t₁.relabel Sum.inl, t₂.relabel Sum.inl]

/-- Strict inequality formula `t₁ < t₂` (`¬(t₂ ≤ t₁)`) in `LRALang`. -/
def lraLt {V : Type*} (t₁ t₂ : LRALang.Term V) : LRALang.Formula V :=
  (lraLe t₂ t₁).not

/-- Equality formula `t₁ = t₂` in `LRALang`. -/
def lraEq {V : Type*} (t₁ t₂ : LRALang.Term V) : LRALang.Formula V :=
  t₁.equal t₂

theorem realize_lraConst {V : Type*} (q : ℚ) (val : V → ℚ) :
    (lraConst q).realize val = q := by rfl

theorem realize_lraAdd {V : Type*} (t₁ t₂ : LRALang.Term V) (val : V → ℚ) :
    (lraAdd t₁ t₂).realize val = t₁.realize val + t₂.realize val := by rfl

theorem lraAdd_ne_var {V : Type*} (t₁ t₂ : LRALang.Term V) (x : V) :
    lraAdd t₁ t₂ ≠ .var x := by intro h; cases h

theorem realize_lraLe {V : Type*} (t₁ t₂ : LRALang.Term V) (val : V → ℚ) :
    (lraLe t₁ t₂).Realize val ↔ t₁.realize val ≤ t₂.realize val := by
  rw [lraLe, Formula.Realize, BoundedFormula.Realize]
  change (t₁.relabel Sum.inl : LRALang.Term (V ⊕ Fin 0)).realize (Sum.elim val _) ≤
      (t₂.relabel Sum.inl : LRALang.Term (V ⊕ Fin 0)).realize (Sum.elim val _) ↔
    t₁.realize val ≤ t₂.realize val
  simp only [Term.realize_relabel]
  rfl

theorem realize_lraLt {V : Type*} (t₁ t₂ : LRALang.Term V) (val : V → ℚ) :
    (lraLt t₁ t₂).Realize val ↔ t₁.realize val < t₂.realize val := by
  rw [lraLt, Formula.realize_not, realize_lraLe, not_le]

theorem realize_lraEq {V : Type*} (t₁ t₂ : LRALang.Term V) (val : V → ℚ) :
    (lraEq t₁ t₂).Realize val ↔ t₁.realize val = t₂.realize val := by
  simp [lraEq, Term.equal, Formula.Realize]

end Papers.arxiv_2108_00090
