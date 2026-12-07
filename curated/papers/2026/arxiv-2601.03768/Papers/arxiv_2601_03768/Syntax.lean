module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Xu, Martin Odersky, "Agentic Proof
   Automation: A Case Study", arXiv:2601.03768, https://arxiv.org/abs/2601.03768. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Context
public import Mathlib.Data.Finset.Union

/-!
# System Capless: Abstract Syntax, Variables, Captures, Types, and Terms

This module formalizes the abstract syntax of System Capless from Appendix A.1 (`fig:syntax`,
`main.tex:996-1046`) of Yichen Xu and Martin Odersky, *Agentic Proof Automation: A Case Study*
(`arXiv:2601.03768`), using a locally nameless representation over a universe-polymorphic variable
type `Var` and reusing `Cslib.LambdaCalculus.LocallyNameless.Context`.

## Main definitions

* `TmVar`: locally nameless term variables (`bvar` / `fvar`).
* `Capture`, `CaptureSet`, `CaptureBound`: captures `θ`, finite capture sets `C, D`, and
  capture bounds `B ::= * | C`.
* `ShapeType`, `CaptType`, `ExistType`: shape types `R, S`, capturing types `T, U ::= S ∧ C`,
  and existential types `E, F ::= ∃ c. T | T`.
* `Term`, `Term.IsVal`, `Term.IsAns`: ANF terms, values, and answers.
* `Binding`, `Env`: typing contexts `Γ, Δ` via `Cslib.LambdaCalculus.LocallyNameless.Context`.
-/

public section

namespace Papers.arxiv_2601_03768

universe u

variable {Var : Type u}

/-! ### Term Variables -/

/-- Locally nameless term variable: either a bound de Bruijn index (`bvar`) or a free name (`fvar`).
-/
inductive TmVar (Var : Type u) : Type u
  /-- Bound term variable (de Bruijn index). -/
  | bvar (idx : ℕ)
  /-- Free term variable. -/
  | fvar (name : Var)
  deriving DecidableEq, Repr

namespace TmVar

/-- Open bound term variable index `k` with free variable `y`. -/
@[expose] def openTmVar (v : TmVar Var) (k : ℕ) (y : Var) : TmVar Var :=
  match v with
  | .bvar i => if i = k then .fvar y else .bvar i
  | .fvar x => .fvar x

/-- Substitute free term variable `x` with free variable `y`. -/
@[expose] def substTmVar [DecidableEq Var] (v : TmVar Var) (x y : Var) : TmVar Var :=
  match v with
  | .bvar i => .bvar i
  | .fvar z => if z = x then .fvar y else .fvar z

/-- Free term variables of a `TmVar`. -/
@[expose] def fvTm : TmVar Var → Finset Var
  | .bvar _ => ∅
  | .fvar x => {x}

/-- Depth-indexed local closure of a `TmVar` at term-binder depth `kt`. -/
@[expose] def LCAt (kt : ℕ) : TmVar Var → Prop
  | .bvar i => i < kt
  | .fvar _ => True

/-- Local closure of a `TmVar` (no dangling bound indices). -/
abbrev LC (v : TmVar Var) : Prop := v.LCAt 0

@[simp] theorem openTmVar_bvar (i k : ℕ) (y : Var) :
    (TmVar.bvar i).openTmVar k y = if i = k then .fvar y else .bvar i := rfl

@[simp] theorem openTmVar_fvar (x y : Var) (k : ℕ) :
    (TmVar.fvar x).openTmVar k y = .fvar x := rfl

@[simp] theorem substTmVar_bvar [DecidableEq Var] (i : ℕ) (x y : Var) :
    (TmVar.bvar i).substTmVar x y = .bvar i := rfl

@[simp] theorem substTmVar_fvar [DecidableEq Var] (z x y : Var) :
    (TmVar.fvar z).substTmVar x y = if z = x then .fvar y else .fvar z := rfl

@[simp] theorem fvTm_bvar (i : ℕ) :
    (TmVar.bvar i : TmVar Var).fvTm = ∅ := rfl

@[simp] theorem fvTm_fvar (x : Var) :
    (TmVar.fvar x).fvTm = {x} := rfl

@[simp] theorem lcAt_fvar (kt : ℕ) (x : Var) : (TmVar.fvar x).LCAt kt := trivial

@[simp] theorem lcAt_bvar (kt i : ℕ) : (TmVar.bvar i : TmVar Var).LCAt kt ↔ i < kt := Iff.rfl

/-- Opening a `TmVar` beyond its local-closure depth is the identity. -/
theorem openTmVar_of_lcAt {v : TmVar Var} {kt k : ℕ} {y : Var}
    (hlc : v.LCAt kt) (hk : kt ≤ k) : v.openTmVar k y = v := by
  cases v with
  | bvar i =>
    have hne : i ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlc hk)
    simp [openTmVar, hne]
  | fvar _ => rfl

/-- Substituting a non-free variable in a `TmVar` is the identity. -/
theorem substTmVar_of_notMem_fvTm [DecidableEq Var] {v : TmVar Var} {x y : Var}
    (hx : x ∉ v.fvTm) : v.substTmVar x y = v := by
  cases v with
  | bvar _ => rfl
  | fvar z =>
    have hne : z ≠ x := by
      intro h
      subst h
      exact hx (Finset.mem_singleton_self z)
    simp [hne]

/-- Opening at `k` with fresh `x` then renaming `x` to `y` equals opening at `k` with `y`. -/
theorem substTmVar_openTmVar_intro [DecidableEq Var] {v : TmVar Var} {k : ℕ} {x y : Var}
    (hx : x ∉ v.fvTm) : (v.openTmVar k x).substTmVar x y = v.openTmVar k y := by
  cases v with
  | bvar i =>
    by_cases h : i = k <;> simp [openTmVar, h]
  | fvar z =>
    have hne : z ≠ x := by
      intro h
      subst h
      exact hx (Finset.mem_singleton_self z)
    simp [hne]

/-- Renaming commutes with term opening on `TmVar`. -/
theorem substTmVar_openTmVar_comm [DecidableEq Var] (v : TmVar Var) (k : ℕ) (x y z : Var) :
    (v.openTmVar k z).substTmVar x y =
      (v.substTmVar x y).openTmVar k (if z = x then y else z) := by
  cases v with
  | bvar i =>
    by_cases h : i = k <;> by_cases hz : z = x <;> simp [openTmVar, h, hz]
  | fvar w =>
    by_cases h : w = x <;> simp [h]

/-- Opening decrements term local-closure depth on `TmVar`. -/
theorem openTmVar_lcAt {v : TmVar Var} {kt : ℕ} {y : Var}
    (hlc : v.LCAt (kt + 1)) : (v.openTmVar kt y).LCAt kt := by
  cases v with
  | bvar i =>
    by_cases h : i = kt
    · simp [openTmVar, h]
    · simp only [openTmVar, h, ↓reduceIte, lcAt_bvar]
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlc) h
  | fvar _ => trivial

/-- Inverse local-closure step for `TmVar.openTmVar`. -/
theorem lcAt_of_openTmVar {v : TmVar Var} {kt : ℕ} {y : Var}
    (hlc : (v.openTmVar kt y).LCAt kt) : v.LCAt (kt + 1) := by
  cases v with
  | bvar i =>
    by_cases h : i = kt
    · subst h; exact Nat.lt_succ_self i
    · simp only [openTmVar, h, ↓reduceIte, lcAt_bvar] at hlc
      exact Nat.lt_succ_of_lt hlc
  | fvar _ => trivial

/-- Term renaming preserves `TmVar.LCAt`. -/
theorem substTmVar_lcAt [DecidableEq Var] {v : TmVar Var} {kt : ℕ} {x y : Var}
    (hlc : v.LCAt kt) : (v.substTmVar x y).LCAt kt := by
  cases v with
  | bvar i => exact hlc
  | fvar z => by_cases h : z = x <;> simp [h]

/-- Monotonicity of `TmVar.LCAt` in depth. -/
theorem lcAt_mono {v : TmVar Var} {kt₁ kt₂ : ℕ} (h : kt₁ ≤ kt₂)
    (hlc : v.LCAt kt₁) : v.LCAt kt₂ := by
  cases v with
  | bvar i => exact Nat.lt_of_lt_of_le hlc h
  | fvar _ => trivial

end TmVar

/-! ### Captures, Capture Sets, and Capture Bounds -/

/-- An atomic capture `θ` in System Capless (`fig:syntax`): free/bound term or capture variable. -/
inductive Capture (Var : Type u) : Type u
  /-- Free term variable capture `x`. -/
  | tvar (x : Var)
  /-- Bound term variable capture (de Bruijn index). -/
  | tbvar (idx : ℕ)
  /-- Free capture variable `c`. -/
  | cvar (c : Var)
  /-- Bound capture variable (de Bruijn index). -/
  | cbvar (idx : ℕ)
  deriving DecidableEq, Repr

/-- A finite capture set `C, D ::= {θ₁, ..., θₙ}` (`fig:syntax`). -/
abbrev CaptureSet (Var : Type u) : Type u := Finset (Capture Var)

namespace Capture

/-- Free term variables of a single capture element. -/
@[expose] def fvTm : Capture Var → Finset Var
  | .tvar x => {x}
  | _ => ∅

/-- Free capture variables of a single capture element. -/
@[expose] def fvCapt : Capture Var → Finset Var
  | .cvar c => {c}
  | _ => ∅

/-- Depth-indexed local closure of a single capture element. -/
@[expose] def LCAt (kt kc : ℕ) : Capture Var → Prop
  | .tvar _ => True
  | .tbvar i => i < kt
  | .cvar _ => True
  | .cbvar i => i < kc

@[simp] theorem fvTm_tvar (x : Var) : (Capture.tvar x).fvTm = {x} := rfl
@[simp] theorem fvTm_tbvar (i : ℕ) : (Capture.tbvar i : Capture Var).fvTm = ∅ := rfl
@[simp] theorem fvTm_cvar (c : Var) : (Capture.cvar c).fvTm = ∅ := rfl
@[simp] theorem fvTm_cbvar (i : ℕ) : (Capture.cbvar i : Capture Var).fvTm = ∅ := rfl
@[simp] theorem fvCapt_tvar (x : Var) : (Capture.tvar x).fvCapt = ∅ := rfl
@[simp] theorem fvCapt_tbvar (i : ℕ) : (Capture.tbvar i : Capture Var).fvCapt = ∅ := rfl
@[simp] theorem fvCapt_cvar (c : Var) : (Capture.cvar c).fvCapt = {c} := rfl
@[simp] theorem fvCapt_cbvar (i : ℕ) : (Capture.cbvar i : Capture Var).fvCapt = ∅ := rfl
@[simp] theorem lcAt_tvar (kt kc : ℕ) (x : Var) : (Capture.tvar x).LCAt kt kc := trivial
@[simp] theorem lcAt_tbvar (kt kc i : ℕ) : (Capture.tbvar i : Capture Var).LCAt kt kc ↔ i < kt :=
  Iff.rfl
@[simp] theorem lcAt_cvar (kt kc : ℕ) (c : Var) : (Capture.cvar c).LCAt kt kc := trivial
@[simp] theorem lcAt_cbvar (kt kc i : ℕ) : (Capture.cbvar i : Capture Var).LCAt kt kc ↔ i < kc :=
  Iff.rfl

/-- Local closure of a single capture element (no bound indices). -/
abbrev LC (θ : Capture Var) : Prop := θ.LCAt 0 0

/-- Monotonicity of `Capture.LCAt` in depths. -/
theorem lcAt_mono {θ : Capture Var} {kt₁ kt₂ kc₁ kc₂ : ℕ}
    (hkt : kt₁ ≤ kt₂) (hkc : kc₁ ≤ kc₂) (hlc : θ.LCAt kt₁ kc₁) : θ.LCAt kt₂ kc₂ := by
  cases θ with
  | tvar _ | cvar _ => trivial
  | tbvar _ => exact Nat.lt_of_lt_of_le hlc hkt
  | cbvar _ => exact Nat.lt_of_lt_of_le hlc hkc

end Capture

namespace CaptureSet

/-- Depth-indexed local closure of a capture set. -/
@[expose] def LCAt (kt kc : ℕ) (C : CaptureSet Var) : Prop :=
  ∀ θ ∈ C, θ.LCAt kt kc

/-- Local closure of a capture set (all elements are free term or capture variables). -/
abbrev LC (C : CaptureSet Var) : Prop := C.LCAt 0 0

/-- Monotonicity of `CaptureSet.LCAt` in depths. -/
theorem lcAt_mono {C : CaptureSet Var} {kt₁ kt₂ kc₁ kc₂ : ℕ}
    (hkt : kt₁ ≤ kt₂) (hkc : kc₁ ≤ kc₂) (hlc : C.LCAt kt₁ kc₁) : C.LCAt kt₂ kc₂ :=
  fun θ hθ => Capture.lcAt_mono hkt hkc (hlc θ hθ)

variable [DecidableEq Var]

/-- Free term variables occurring in a capture set. -/
@[expose] def fvTm (C : CaptureSet Var) : Finset Var :=
  C.biUnion Capture.fvTm

/-- Free capture variables occurring in a capture set. -/
@[expose] def fvCapt (C : CaptureSet Var) : Finset Var :=
  C.biUnion Capture.fvCapt

/-- Open bound term variable index `k` with free term variable `y`. -/
@[expose] def openTmVar (C : CaptureSet Var) (k : ℕ) (y : Var) : CaptureSet Var :=
  C.biUnion fun θ =>
    match θ with
    | .tbvar i => if i = k then {.tvar y} else {.tbvar i}
    | _ => {θ}

/-- Open bound capture variable index `k` with capture set `D`. -/
@[expose] def openCapt (C : CaptureSet Var) (k : ℕ) (D : CaptureSet Var) : CaptureSet Var :=
  C.biUnion fun θ =>
    match θ with
    | .cbvar i => if i = k then D else {.cbvar i}
    | _ => {θ}

/-- Open bound capture variable index `k` with a single free capture variable `c`. -/
abbrev openCaptVar (C : CaptureSet Var) (k : ℕ) (c : Var) : CaptureSet Var :=
  C.openCapt k {.cvar c}

/-- Rename free term variable `x` to `y` throughout a capture set. -/
@[expose] def substTmVar (C : CaptureSet Var) (x y : Var) : CaptureSet Var :=
  C.biUnion fun θ =>
    match θ with
    | .tvar z => if z = x then {.tvar y} else {.tvar z}
    | _ => {θ}

/-- Substitute free capture variable `c` with capture set `D` throughout a capture set. -/
@[expose] def substCapt (C : CaptureSet Var) (c : Var) (D : CaptureSet Var) : CaptureSet Var :=
  C.biUnion fun θ =>
    match θ with
    | .cvar d => if d = c then D else {.cvar d}
    | _ => {θ}

theorem mem_fvTm_iff {C : CaptureSet Var} {x : Var} :
    x ∈ C.fvTm ↔ Capture.tvar x ∈ C := by
  simp only [fvTm, Finset.mem_biUnion]
  constructor
  · rintro ⟨θ, hθ, hx⟩
    cases θ with
    | tvar z =>
      simp only [Capture.fvTm, Finset.mem_singleton] at hx
      subst hx
      exact hθ
    | tbvar _ | cvar _ | cbvar _ => simp [Capture.fvTm] at hx
  · intro hx
    exact ⟨.tvar x, hx, Finset.mem_singleton_self x⟩

theorem mem_fvCapt_iff {C : CaptureSet Var} {c : Var} :
    c ∈ C.fvCapt ↔ Capture.cvar c ∈ C := by
  simp only [fvCapt, Finset.mem_biUnion]
  constructor
  · rintro ⟨θ, hθ, hc⟩
    cases θ with
    | cvar d =>
      simp only [Capture.fvCapt, Finset.mem_singleton] at hc
      subst hc
      exact hθ
    | tvar _ | tbvar _ | cbvar _ => simp [Capture.fvCapt] at hc
  · intro hc
    exact ⟨.cvar c, hc, Finset.mem_singleton_self c⟩

@[simp] theorem fvTm_empty : (∅ : CaptureSet Var).fvTm = ∅ := rfl
@[simp] theorem fvCapt_empty : (∅ : CaptureSet Var).fvCapt = ∅ := rfl
@[simp] theorem fvTm_union (C₁ C₂ : CaptureSet Var) :
    (C₁ ∪ C₂).fvTm = C₁.fvTm ∪ C₂.fvTm := Finset.union_biUnion ..
@[simp] theorem fvCapt_union (C₁ C₂ : CaptureSet Var) :
    (C₁ ∪ C₂).fvCapt = C₁.fvCapt ∪ C₂.fvCapt := Finset.union_biUnion ..
@[simp] theorem fvTm_singleton_tvar (x : Var) : ({.tvar x} : CaptureSet Var).fvTm = {x} := rfl
@[simp] theorem fvTm_singleton_tbvar (i : ℕ) : ({.tbvar i} : CaptureSet Var).fvTm = ∅ := rfl
@[simp] theorem fvTm_singleton_cvar (c : Var) : ({.cvar c} : CaptureSet Var).fvTm = ∅ := rfl
@[simp] theorem fvTm_singleton_cbvar (i : ℕ) : ({.cbvar i} : CaptureSet Var).fvTm = ∅ := rfl
@[simp] theorem fvCapt_singleton_tvar (x : Var) : ({.tvar x} : CaptureSet Var).fvCapt = ∅ := rfl
@[simp] theorem fvCapt_singleton_tbvar (i : ℕ) : ({.tbvar i} : CaptureSet Var).fvCapt = ∅ := rfl
@[simp] theorem fvCapt_singleton_cvar (c : Var) : ({.cvar c} : CaptureSet Var).fvCapt = {c} := rfl
@[simp] theorem fvCapt_singleton_cbvar (i : ℕ) : ({.cbvar i} : CaptureSet Var).fvCapt = ∅ := rfl

@[simp] theorem openTmVar_empty (k : ℕ) (y : Var) :
    (∅ : CaptureSet Var).openTmVar k y = ∅ := rfl
@[simp] theorem openCapt_empty (k : ℕ) (D : CaptureSet Var) :
    (∅ : CaptureSet Var).openCapt k D = ∅ := rfl
@[simp] theorem substTmVar_empty (x y : Var) :
    (∅ : CaptureSet Var).substTmVar x y = ∅ := rfl
@[simp] theorem substCapt_empty (c : Var) (D : CaptureSet Var) :
    (∅ : CaptureSet Var).substCapt c D = ∅ := rfl

@[simp] theorem openTmVar_union (C₁ C₂ : CaptureSet Var) (k : ℕ) (y : Var) :
    (C₁ ∪ C₂).openTmVar k y = C₁.openTmVar k y ∪ C₂.openTmVar k y :=
  Finset.union_biUnion ..

@[simp] theorem openCapt_union (C₁ C₂ : CaptureSet Var) (k : ℕ) (D : CaptureSet Var) :
    (C₁ ∪ C₂).openCapt k D = C₁.openCapt k D ∪ C₂.openCapt k D :=
  Finset.union_biUnion ..

@[simp] theorem substTmVar_union (C₁ C₂ : CaptureSet Var) (x y : Var) :
    (C₁ ∪ C₂).substTmVar x y = C₁.substTmVar x y ∪ C₂.substTmVar x y :=
  Finset.union_biUnion ..

@[simp] theorem substCapt_union (C₁ C₂ : CaptureSet Var) (c : Var) (D : CaptureSet Var) :
    (C₁ ∪ C₂).substCapt c D = C₁.substCapt c D ∪ C₂.substCapt c D :=
  Finset.union_biUnion ..

@[simp] theorem openTmVar_singleton_tvar (x : Var) (k : ℕ) (y : Var) :
    ({.tvar x} : CaptureSet Var).openTmVar k y = {.tvar x} := rfl

@[simp] theorem openTmVar_singleton_tbvar (i k : ℕ) (y : Var) :
    ({.tbvar i} : CaptureSet Var).openTmVar k y =
      if i = k then {.tvar y} else {.tbvar i} := by simp [openTmVar]

@[simp] theorem openTmVar_singleton_cvar (c : Var) (k : ℕ) (y : Var) :
    ({.cvar c} : CaptureSet Var).openTmVar k y = {.cvar c} := rfl

@[simp] theorem openTmVar_singleton_cbvar (i k : ℕ) (y : Var) :
    ({.cbvar i} : CaptureSet Var).openTmVar k y = {.cbvar i} := rfl

@[simp] theorem openCapt_singleton_tvar (x : Var) (k : ℕ) (D : CaptureSet Var) :
    ({.tvar x} : CaptureSet Var).openCapt k D = {.tvar x} := rfl

@[simp] theorem openCapt_singleton_tbvar (i k : ℕ) (D : CaptureSet Var) :
    ({.tbvar i} : CaptureSet Var).openCapt k D = {.tbvar i} := rfl

@[simp] theorem openCapt_singleton_cvar (c : Var) (k : ℕ) (D : CaptureSet Var) :
    ({.cvar c} : CaptureSet Var).openCapt k D = {.cvar c} := rfl

@[simp] theorem openCapt_singleton_cbvar (i k : ℕ) (D : CaptureSet Var) :
    ({.cbvar i} : CaptureSet Var).openCapt k D = if i = k then D else {.cbvar i} := by
  simp [openCapt]

/-- Membership characterization for `CaptureSet.openTmVar`. -/
theorem mem_openTmVar_iff {C : CaptureSet Var} {k : ℕ} {y : Var} {θ : Capture Var} :
    θ ∈ C.openTmVar k y ↔ ∃ θ' ∈ C, θ ∈ (match θ' with
      | .tbvar i => if i = k then {.tvar y} else {.tbvar i}
      | _ => {θ'} : CaptureSet Var) := Finset.mem_biUnion

/-- Membership characterization for `CaptureSet.openCapt`. -/
theorem mem_openCapt_iff {C D : CaptureSet Var} {k : ℕ} {θ : Capture Var} :
    θ ∈ C.openCapt k D ↔ ∃ θ' ∈ C, θ ∈ (match θ' with
      | .cbvar i => if i = k then D else {.cbvar i}
      | _ => {θ'} : CaptureSet Var) := Finset.mem_biUnion

/-- Membership characterization for `CaptureSet.substTmVar`. -/
theorem mem_substTmVar_iff {C : CaptureSet Var} {x y : Var} {θ : Capture Var} :
    θ ∈ C.substTmVar x y ↔ ∃ θ' ∈ C, θ ∈ (match θ' with
      | .tvar z => if z = x then {.tvar y} else {.tvar z}
      | _ => {θ'} : CaptureSet Var) := Finset.mem_biUnion

/-- Membership characterization for `CaptureSet.substCapt`. -/
theorem mem_substCapt_iff {C D : CaptureSet Var} {c : Var} {θ : Capture Var} :
    θ ∈ C.substCapt c D ↔ ∃ θ' ∈ C, θ ∈ (match θ' with
      | .cvar d => if d = c then D else {.cvar d}
      | _ => {θ'} : CaptureSet Var) := Finset.mem_biUnion

/-- Bind law for `Finset.biUnion` composed with `CaptureSet.openTmVar`. -/
theorem biUnion_openTmVar {α : Type*} [DecidableEq α] (f : Capture Var → Finset α)
    (C : CaptureSet Var) (k : ℕ) (y : Var) :
    (C.openTmVar k y).biUnion f = C.biUnion fun θ =>
      match θ with | .tbvar i => if i = k then f (.tvar y) else f (.tbvar i) | _ => f θ := by
  unfold openTmVar; rw [Finset.biUnion_biUnion]; apply Finset.biUnion_congr rfl; intro θ _
  cases θ with | tbvar i => by_cases h : i = k <;> simp [h] | tvar _ | cvar _ | cbvar _ => simp

/-- Bind law for `Finset.biUnion` composed with `CaptureSet.openCapt`. -/
theorem biUnion_openCapt {α : Type*} [DecidableEq α] (f : Capture Var → Finset α)
    (C D : CaptureSet Var) (k : ℕ) :
    (C.openCapt k D).biUnion f = C.biUnion fun θ =>
      match θ with | .cbvar i => if i = k then D.biUnion f else f (.cbvar i) | _ => f θ := by
  unfold openCapt; rw [Finset.biUnion_biUnion]; apply Finset.biUnion_congr rfl; intro θ _
  cases θ with | cbvar i => by_cases h : i = k <;> simp [h] | tvar _ | tbvar _ | cvar _ => simp

/-- Bind law for `Finset.biUnion` composed with `CaptureSet.substTmVar`. -/
theorem biUnion_substTmVar {α : Type*} [DecidableEq α] (f : Capture Var → Finset α)
    (C : CaptureSet Var) (x y : Var) :
    (C.substTmVar x y).biUnion f = C.biUnion fun θ =>
      match θ with | .tvar z => if z = x then f (.tvar y) else f (.tvar z) | _ => f θ := by
  unfold substTmVar; rw [Finset.biUnion_biUnion]; apply Finset.biUnion_congr rfl; intro θ _
  cases θ with | tvar z => by_cases h : z = x <;> simp [h] | tbvar _ | cvar _ | cbvar _ => simp

/-- Bind law for `Finset.biUnion` composed with `CaptureSet.substCapt`. -/
theorem biUnion_substCapt {α : Type*} [DecidableEq α] (f : Capture Var → Finset α)
    (C D : CaptureSet Var) (c : Var) :
    (C.substCapt c D).biUnion f = C.biUnion fun θ =>
      match θ with | .cvar d => if d = c then D.biUnion f else f (.cvar d) | _ => f θ := by
  unfold substCapt; rw [Finset.biUnion_biUnion]; apply Finset.biUnion_congr rfl; intro θ _
  cases θ with | cvar d => by_cases h : d = c <;> simp [h] | tvar _ | tbvar _ | cbvar _ => simp

@[simp] theorem substTmVar_singleton_tvar (z x y : Var) :
    ({.tvar z} : CaptureSet Var).substTmVar x y = if z = x then {.tvar y} else {.tvar z} := by
  simp [substTmVar]

@[simp] theorem substTmVar_singleton_cvar (c x y : Var) :
    ({.cvar c} : CaptureSet Var).substTmVar x y = {.cvar c} := by
  simp [substTmVar]

@[simp] theorem substCapt_singleton_cvar (d c : Var) (D : CaptureSet Var) :
    ({.cvar d} : CaptureSet Var).substCapt c D = if d = c then D else {.cvar d} := by
  simp [substCapt]

@[simp] theorem substCapt_singleton_tvar (x c : Var) (D : CaptureSet Var) :
    ({.tvar x} : CaptureSet Var).substCapt c D = {.tvar x} := by
  simp [substCapt]

@[simp] theorem substTmVar_insert_tvar (z : Var) (C : CaptureSet Var) (x y : Var) :
    (insert (.tvar z) C).substTmVar x y =
      insert (.tvar (if z = x then y else z)) (C.substTmVar x y) := by
  rw [Finset.insert_eq, substTmVar_union, substTmVar_singleton_tvar]
  by_cases h : z = x <;> simp [h]

@[simp] theorem substCapt_insert_tvar (z : Var) (C : CaptureSet Var) (c : Var)
    (D : CaptureSet Var) :
    (insert (.tvar z) C).substCapt c D = insert (.tvar z) (C.substCapt c D) := by
  rw [Finset.insert_eq, substCapt_union, substCapt_singleton_tvar, Finset.singleton_union]

/-- Monotonicity of `substTmVar` with respect to subset inclusion. -/
theorem substTmVar_mono {C₁ C₂ : CaptureSet Var} (h : C₁ ⊆ C₂) (x y : Var) :
    C₁.substTmVar x y ⊆ C₂.substTmVar x y :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- Monotonicity of `substCapt` with respect to subset inclusion. -/
theorem substCapt_mono {C₁ C₂ : CaptureSet Var} (h : C₁ ⊆ C₂) (c : Var) (D : CaptureSet Var) :
    C₁.substCapt c D ⊆ C₂.substCapt c D :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

private theorem biUnion_eq_self_of_singleton {C : CaptureSet Var}
    {f : Capture Var → CaptureSet Var} (hf : ∀ θ ∈ C, f θ = {θ}) :
    C.biUnion f = C := by
  ext θ
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨θ', hθ', hmem⟩
    rw [hf θ' hθ', Finset.mem_singleton] at hmem
    exact hmem ▸ hθ'
  · intro hθ
    exact ⟨θ, hθ, by rw [hf θ hθ]; exact Finset.mem_singleton_self θ⟩

/-- Opening term index `k ≥ kt` on a `LCAt kt kc` capture set is the identity. -/
theorem openTmVar_of_lcAt {C : CaptureSet Var} {kt kc k : ℕ} {y : Var}
    (hlc : C.LCAt kt kc) (hk : kt ≤ k) : C.openTmVar k y = C := by
  apply biUnion_eq_self_of_singleton
  intro θ hθ
  cases θ with
  | tbvar i =>
    have hne : i ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hlc _ hθ) hk)
    simp [hne]
  | tvar _ | cvar _ | cbvar _ => rfl

/-- Opening capture index `k ≥ kc` on a `LCAt kt kc` capture set is the identity. -/
theorem openCapt_of_lcAt {C D : CaptureSet Var} {kt kc k : ℕ}
    (hlc : C.LCAt kt kc) (hk : kc ≤ k) : C.openCapt k D = C := by
  apply biUnion_eq_self_of_singleton
  intro θ hθ
  cases θ with
  | cbvar i =>
    have hne : i ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hlc _ hθ) hk)
    simp [hne]
  | tvar _ | tbvar _ | cvar _ => rfl

/-- Renaming a non-free term variable in a capture set is the identity. -/
theorem substTmVar_of_notMem_fvTm {C : CaptureSet Var} {x y : Var}
    (hx : x ∉ C.fvTm) : C.substTmVar x y = C := by
  have hnot : Capture.tvar x ∉ C := fun h => hx (mem_fvTm_iff.mpr h)
  apply biUnion_eq_self_of_singleton
  intro θ hθ
  cases θ with
  | tvar z =>
    have hne : z ≠ x := fun h => hnot (h ▸ hθ)
    simp [hne]
  | tbvar _ | cvar _ | cbvar _ => rfl

/-- Substituting a non-free capture variable in a capture set is the identity. -/
theorem substCapt_of_notMem_fvCapt {C D : CaptureSet Var} {c : Var}
    (hc : c ∉ C.fvCapt) : C.substCapt c D = C := by
  have hnot : Capture.cvar c ∉ C := fun h => hc (mem_fvCapt_iff.mpr h)
  apply biUnion_eq_self_of_singleton
  intro θ hθ
  cases θ with
  | cvar d =>
    have hne : d ≠ c := fun h => hnot (h ▸ hθ)
    simp [hne]
  | tvar _ | tbvar _ | cbvar _ => rfl

/-- Term opening-substitution introduction on capture sets. -/
theorem substTmVar_openTmVar_intro {C : CaptureSet Var} {k : ℕ} {x y : Var}
    (hx : x ∉ C.fvTm) : (C.openTmVar k x).substTmVar x y = C.openTmVar k y := by
  have hnot : Capture.tvar x ∉ C := fun h => hx (mem_fvTm_iff.mpr h)
  unfold openTmVar substTmVar
  rw [Finset.biUnion_biUnion]
  apply Finset.biUnion_congr rfl
  intro θ hθ
  cases θ with
  | tvar z =>
    have hne : z ≠ x := fun h => hnot (h ▸ hθ)
    simp [hne]
  | tbvar i =>
    by_cases h : i = k <;> simp [h]
  | cvar _ | cbvar _ => simp

/-- Capture opening-substitution introduction on capture sets. -/
theorem substCapt_openCaptVar_intro {C D : CaptureSet Var} {k : ℕ} {c : Var}
    (hc : c ∉ C.fvCapt) : (C.openCaptVar k c).substCapt c D = C.openCapt k D := by
  have hnot : Capture.cvar c ∉ C := fun h => hc (mem_fvCapt_iff.mpr h)
  unfold openCaptVar openCapt substCapt
  rw [Finset.biUnion_biUnion]
  apply Finset.biUnion_congr rfl
  intro θ hθ
  cases θ with
  | cvar d =>
    have hne : d ≠ c := fun h => hnot (h ▸ hθ)
    simp [hne]
  | cbvar i =>
    by_cases h : i = k <;> simp [h]
  | tvar _ | tbvar _ => simp

/-- Term renaming commutes with term opening on capture sets. -/
theorem substTmVar_openTmVar_comm (C : CaptureSet Var) (k : ℕ) (x y z : Var) :
    (C.openTmVar k z).substTmVar x y =
      (C.substTmVar x y).openTmVar k (if z = x then y else z) := by
  unfold openTmVar substTmVar
  rw [Finset.biUnion_biUnion, Finset.biUnion_biUnion]
  apply Finset.biUnion_congr rfl
  intro θ _
  cases θ with
  | tvar w => by_cases h : w = x <;> simp [h]
  | tbvar i =>
    by_cases hi : i = k
    · by_cases hz : z = x <;> simp [hi, hz]
    · simp [hi]
  | cvar _ | cbvar _ => simp

/-- Term renaming commutes with capture opening on capture sets. -/
theorem substTmVar_openCapt_comm (C D : CaptureSet Var) (k : ℕ) (x y : Var) :
    (C.openCapt k D).substTmVar x y = (C.substTmVar x y).openCapt k (D.substTmVar x y) := by
  unfold openCapt substTmVar
  rw [Finset.biUnion_biUnion, Finset.biUnion_biUnion]
  apply Finset.biUnion_congr rfl
  intro θ _
  cases θ with
  | tvar w => by_cases h : w = x <;> simp [h]
  | cbvar i => by_cases hi : i = k <;> simp [hi]
  | tbvar _ | cvar _ => simp

/-- Capture substitution with an `LC` capture set commutes with term opening. -/
theorem substCapt_openTmVar_comm (C : CaptureSet Var) {D : CaptureSet Var} (k : ℕ)
    (c y : Var) (hD : D.LC) :
    (C.openTmVar k y).substCapt c D = (C.substCapt c D).openTmVar k y := by
  unfold openTmVar substCapt
  rw [Finset.biUnion_biUnion, Finset.biUnion_biUnion]
  apply Finset.biUnion_congr rfl
  intro θ _
  cases θ with
  | cvar d =>
    by_cases h : d = c
    · simp only [Finset.singleton_biUnion, h, ↓reduceIte]
      exact (openTmVar_of_lcAt (y := y) hD (Nat.zero_le k)).symm
    · simp [h]
  | tbvar i => by_cases hi : i = k <;> simp [hi]
  | tvar _ | cbvar _ => simp

/-- Capture substitution with an `LC` capture set commutes with capture opening. -/
theorem substCapt_openCapt_comm (C C' : CaptureSet Var) {D : CaptureSet Var} (k : ℕ)
    (c : Var) (hD : D.LC) :
    (C.openCapt k C').substCapt c D = (C.substCapt c D).openCapt k (C'.substCapt c D) := by
  unfold openCapt substCapt
  rw [Finset.biUnion_biUnion, Finset.biUnion_biUnion]
  apply Finset.biUnion_congr rfl
  intro θ _
  cases θ with
  | cvar d =>
    by_cases h : d = c
    · simp only [Finset.singleton_biUnion, h, ↓reduceIte]
      exact (openCapt_of_lcAt (D := C'.substCapt c D) hD (Nat.zero_le k)).symm
    · simp [h]
  | cbvar i => by_cases hi : i = k <;> simp [hi]
  | tvar _ | tbvar _ => simp

/-- Term opening commutes with capture opening for an `LC` capture set. -/
theorem openTmVar_openCapt_comm (C : CaptureSet Var) {D : CaptureSet Var}
    (kt kc : ℕ) (y : Var) (hD : D.LC) :
    (C.openCapt kc D).openTmVar kt y = (C.openTmVar kt y).openCapt kc D := by
  unfold openCapt openTmVar
  rw [Finset.biUnion_biUnion, Finset.biUnion_biUnion]
  apply Finset.biUnion_congr rfl
  intro θ _
  cases θ with
  | cbvar i =>
    by_cases h : i = kc
    · simp only [Finset.singleton_biUnion, h, ↓reduceIte]
      exact openTmVar_of_lcAt (y := y) hD (Nat.zero_le kt)
    · simp [h]
  | tbvar j => by_cases hj : j = kt <;> simp [hj]
  | tvar _ | cvar _ => simp

/-- Term opening decrements term local-closure depth on capture sets. -/
theorem openTmVar_lcAt {C : CaptureSet Var} {kt kc : ℕ} {y : Var}
    (hlc : C.LCAt (kt + 1) kc) : (C.openTmVar kt y).LCAt kt kc := by
  intro θ hθ
  simp only [openTmVar, Finset.mem_biUnion] at hθ
  rcases hθ with ⟨θ', hθ', hmem⟩
  cases θ' with
  | tbvar i =>
    by_cases h : i = kt
    · simp only [h, ↓reduceIte, Finset.mem_singleton] at hmem
      subst hmem; trivial
    · simp only [h, ↓reduceIte, Finset.mem_singleton] at hmem
      subst hmem
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hlc _ hθ')) h
  | tvar _ | cvar _ | cbvar _ =>
    simp only [Finset.mem_singleton] at hmem
    subst hmem; exact hlc _ hθ'

/-- Inverse local-closure step for `CaptureSet.openTmVar`. -/
theorem lcAt_of_openTmVar {C : CaptureSet Var} {kt kc : ℕ} {y : Var}
    (hlc : (C.openTmVar kt y).LCAt kt kc) : C.LCAt (kt + 1) kc := by
  intro θ hθ
  cases θ with
  | tbvar i =>
    by_cases h : i = kt
    · subst h; exact Nat.lt_succ_self i
    · have hmem : Capture.tbvar i ∈ C.openTmVar kt y := by
        simp only [openTmVar, Finset.mem_biUnion]
        exact ⟨.tbvar i, hθ, by simp [h]⟩
      exact Nat.lt_succ_of_lt (hlc _ hmem)
  | tvar _ | cvar _ => trivial
  | cbvar i =>
    have hmem : Capture.cbvar i ∈ C.openTmVar kt y := by
      simp only [openTmVar, Finset.mem_biUnion]
      exact ⟨.cbvar i, hθ, by simp⟩
    exact hlc _ hmem

/-- Capture opening decrements capture local-closure depth on capture sets. -/
theorem openCapt_lcAt {C D : CaptureSet Var} {kt kc : ℕ}
    (hlc : C.LCAt kt (kc + 1)) (hD : D.LC) : (C.openCapt kc D).LCAt kt kc := by
  intro θ hθ
  simp only [openCapt, Finset.mem_biUnion] at hθ
  rcases hθ with ⟨θ', hθ', hmem⟩
  cases θ' with
  | cbvar i =>
    by_cases h : i = kc
    · simp only [h, ↓reduceIte] at hmem
      exact Capture.lcAt_mono (Nat.zero_le kt) (Nat.zero_le kc) (hD _ hmem)
    · simp only [h, ↓reduceIte, Finset.mem_singleton] at hmem
      subst hmem
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hlc _ hθ')) h
  | tvar _ | tbvar _ | cvar _ =>
    simp only [Finset.mem_singleton] at hmem
    subst hmem; exact hlc _ hθ'

/-- Inverse local-closure step for `CaptureSet.openCaptVar`. -/
theorem lcAt_of_openCaptVar {C : CaptureSet Var} {kt kc : ℕ} {c : Var}
    (hlc : (C.openCaptVar kc c).LCAt kt kc) : C.LCAt kt (kc + 1) := by
  intro θ hθ
  cases θ with
  | cbvar i =>
    by_cases h : i = kc
    · subst h; exact Nat.lt_succ_self i
    · have hmem : Capture.cbvar i ∈ C.openCaptVar kc c := by
        simp only [openCaptVar, openCapt, Finset.mem_biUnion]
        exact ⟨.cbvar i, hθ, by simp [h]⟩
      exact Nat.lt_succ_of_lt (hlc _ hmem)
  | tvar _ | cvar _ => trivial
  | tbvar i =>
    have hmem : Capture.tbvar i ∈ C.openCaptVar kc c := by
      simp only [openCaptVar, openCapt, Finset.mem_biUnion]
      exact ⟨.tbvar i, hθ, by simp⟩
    exact hlc _ hmem

/-- Term renaming preserves `CaptureSet.LCAt`. -/
theorem substTmVar_lcAt {C : CaptureSet Var} {kt kc : ℕ} {x y : Var}
    (hlc : C.LCAt kt kc) : (C.substTmVar x y).LCAt kt kc := by
  intro θ hθ
  simp only [substTmVar, Finset.mem_biUnion] at hθ
  rcases hθ with ⟨θ', hθ', hmem⟩
  cases θ' with
  | tvar z =>
    by_cases h : z = x <;> simp only [h, ↓reduceIte, Finset.mem_singleton] at hmem <;>
      subst hmem <;> trivial
  | tbvar _ | cvar _ | cbvar _ =>
    simp only [Finset.mem_singleton] at hmem
    subst hmem; exact hlc _ hθ'

/-- Capture substitution with an `LC` capture set preserves `CaptureSet.LCAt`. -/
theorem substCapt_lcAt {C D : CaptureSet Var} {kt kc : ℕ} {c : Var}
    (hlc : C.LCAt kt kc) (hD : D.LC) : (C.substCapt c D).LCAt kt kc := by
  intro θ hθ
  simp only [substCapt, Finset.mem_biUnion] at hθ
  rcases hθ with ⟨θ', hθ', hmem⟩
  cases θ' with
  | cvar d =>
    by_cases h : d = c
    · simp only [h, ↓reduceIte] at hmem
      exact Capture.lcAt_mono (Nat.zero_le kt) (Nat.zero_le kc) (hD _ hmem)
    · simp only [h, ↓reduceIte, Finset.mem_singleton] at hmem
      subst hmem; trivial
  | tvar _ | tbvar _ | cbvar _ =>
    simp only [Finset.mem_singleton] at hmem
    subst hmem; exact hlc _ hθ'

end CaptureSet

/-- A capture bound `B ::= * | C` (`fig:syntax`). -/
inductive CaptureBound (Var : Type u) : Type u
  /-- Universal capture bound `*`. -/
  | star
  /-- Concrete capture-set bound `C`. -/
  | set (C : CaptureSet Var)
  deriving DecidableEq

namespace CaptureBound

/-- Depth-indexed local closure of a capture bound. -/
@[expose] def LCAt (kt kc : ℕ) : CaptureBound Var → Prop
  | .star => True
  | .set C => C.LCAt kt kc

@[simp] theorem lcAt_star (kt kc : ℕ) : (CaptureBound.star : CaptureBound Var).LCAt kt kc :=
  trivial
@[simp] theorem lcAt_set (kt kc : ℕ) (C : CaptureSet Var) :
    (CaptureBound.set C).LCAt kt kc ↔ C.LCAt kt kc := Iff.rfl

/-- Local closure of a capture bound. -/
abbrev LC (B : CaptureBound Var) : Prop := B.LCAt 0 0

/-- Monotonicity of `CaptureBound.LCAt` in depths. -/
theorem lcAt_mono {B : CaptureBound Var} {kt₁ kt₂ kc₁ kc₂ : ℕ}
    (hkt : kt₁ ≤ kt₂) (hkc : kc₁ ≤ kc₂) (hlc : B.LCAt kt₁ kc₁) : B.LCAt kt₂ kc₂ := by
  cases B with
  | star => trivial
  | set C => exact C.lcAt_mono hkt hkc hlc

variable [DecidableEq Var]

/-- Free term variables of a capture bound. -/
@[expose] def fvTm : CaptureBound Var → Finset Var
  | .star => ∅
  | .set C => C.fvTm

/-- Free capture variables of a capture bound. -/
@[expose] def fvCapt : CaptureBound Var → Finset Var
  | .star => ∅
  | .set C => C.fvCapt

/-- Open bound term variable index `k` with free variable `y`. -/
@[expose] def openTmVar : CaptureBound Var → ℕ → Var → CaptureBound Var
  | .star, _, _ => .star
  | .set C, k, y => .set (C.openTmVar k y)

/-- Open bound capture variable index `k` with capture set `D`. -/
@[expose] def openCapt : CaptureBound Var → ℕ → CaptureSet Var → CaptureBound Var
  | .star, _, _ => .star
  | .set C, k, D => .set (C.openCapt k D)

/-- Open bound capture variable index `k` with free capture variable `c`. -/
abbrev openCaptVar (B : CaptureBound Var) (k : ℕ) (c : Var) : CaptureBound Var :=
  B.openCapt k {.cvar c}

/-- Rename free term variable `x` to `y` in a capture bound. -/
@[expose] def substTmVar : CaptureBound Var → Var → Var → CaptureBound Var
  | .star, _, _ => .star
  | .set C, x, y => .set (C.substTmVar x y)

/-- Substitute free capture variable `c` with capture set `D` in a capture bound. -/
@[expose] def substCapt : CaptureBound Var → Var → CaptureSet Var → CaptureBound Var
  | .star, _, _ => .star
  | .set C, c, D => .set (C.substCapt c D)

@[simp] theorem fvTm_star : (CaptureBound.star : CaptureBound Var).fvTm = ∅ := rfl
@[simp] theorem fvTm_set (C : CaptureSet Var) : (CaptureBound.set C).fvTm = C.fvTm := rfl
@[simp] theorem fvCapt_star : (CaptureBound.star : CaptureBound Var).fvCapt = ∅ := rfl
@[simp] theorem fvCapt_set (C : CaptureSet Var) : (CaptureBound.set C).fvCapt = C.fvCapt := rfl
@[simp] theorem openTmVar_star (k : ℕ) (y : Var) :
    (CaptureBound.star : CaptureBound Var).openTmVar k y = .star := rfl
@[simp] theorem openTmVar_set (C : CaptureSet Var) (k : ℕ) (y : Var) :
    (CaptureBound.set C).openTmVar k y = .set (C.openTmVar k y) := rfl
@[simp] theorem openCapt_star (k : ℕ) (D : CaptureSet Var) :
    (CaptureBound.star : CaptureBound Var).openCapt k D = .star := rfl
@[simp] theorem openCapt_set (C : CaptureSet Var) (k : ℕ) (D : CaptureSet Var) :
    (CaptureBound.set C).openCapt k D = .set (C.openCapt k D) := rfl
@[simp] theorem substTmVar_star (x y : Var) :
    (CaptureBound.star : CaptureBound Var).substTmVar x y = .star := rfl
@[simp] theorem substTmVar_set (C : CaptureSet Var) (x y : Var) :
    (CaptureBound.set C).substTmVar x y = .set (C.substTmVar x y) := rfl
@[simp] theorem substCapt_star (c : Var) (D : CaptureSet Var) :
    (CaptureBound.star : CaptureBound Var).substCapt c D = .star := rfl
@[simp] theorem substCapt_set (C : CaptureSet Var) (c : Var) (D : CaptureSet Var) :
    (CaptureBound.set C).substCapt c D = .set (C.substCapt c D) := rfl

end CaptureBound

/-! ### Shape Types, Capturing Types, and Existential Types -/

mutual

/-- Shape types `R, S` of System Capless (`fig:syntax`). -/
inductive ShapeType (Var : Type u) : Type u
  /-- Top shape type `⊤`. -/
  | top
  /-- Bound type variable (de Bruijn index). -/
  | bvar (idx : ℕ)
  /-- Free type variable `X`. -/
  | fvar (X : Var)
  /-- Dependent term function shape `∀(x : T) E`. -/
  | allTerm (T : CaptType Var) (E : ExistType Var)
  /-- Type-polymorphic function shape `∀[X <: S] E`. -/
  | allType (S : ShapeType Var) (E : ExistType Var)
  /-- Capture-polymorphic function shape `∀[c <: B] E`. -/
  | allCapt (B : CaptureBound Var) (E : ExistType Var)

/-- Capturing types `T, U ::= S ∧ C` of System Capless (`fig:syntax`).
Pure types `S` are represented as `CaptType.pure S = .mk S ∅`. -/
inductive CaptType (Var : Type u) : Type u
  /-- Capturing type `S ∧ C`. -/
  | mk (shape : ShapeType Var) (capt : CaptureSet Var)

/-- Existential types `E, F ::= ∃ c. T | T` of System Capless (`fig:syntax`). -/
inductive ExistType (Var : Type u) : Type u
  /-- Non-existential capturing type `T`. -/
  | ty (T : CaptType Var)
  /-- Existential capture type `∃ c. T`. -/
  | ex (T : CaptType Var)

end

namespace CaptType

/-- Pure capturing type `S ∧ ∅` (`fig:syntax`). -/
@[expose] def pure (S : ShapeType Var) : CaptType Var := .mk S ∅

/-- Underlying shape type of `S ∧ C`. -/
@[expose] def shape : CaptType Var → ShapeType Var
  | .mk S _ => S

/-- Capture set of `S ∧ C`. -/
@[expose] def capt : CaptType Var → CaptureSet Var
  | .mk _ C => C

@[ext] theorem ext {T₁ T₂ : CaptType Var}
    (hs : T₁.shape = T₂.shape) (hc : T₁.capt = T₂.capt) : T₁ = T₂ := by
  cases T₁; cases T₂; simp_all [shape, capt]

@[simp] theorem shape_mk (S : ShapeType Var) (C : CaptureSet Var) :
    (CaptType.mk S C).shape = S := rfl

@[simp] theorem capt_mk (S : ShapeType Var) (C : CaptureSet Var) :
    (CaptType.mk S C).capt = C := rfl

end CaptType

/-! #### Type Operations -/

mutual
  /-- Depth-indexed local closure of a shape type at term/type/capture depths `(kt, ky, kc)`. -/
  @[simp, expose] def ShapeType.LCAt (kt ky kc : ℕ) : ShapeType Var → Prop
    | .top | .fvar _ => True
    | .bvar i => i < ky
    | .allTerm T E => T.LCAt kt ky kc ∧ E.LCAt (kt + 1) ky kc
    | .allType S E => S.LCAt kt ky kc ∧ E.LCAt kt (ky + 1) kc
    | .allCapt B E => B.LCAt kt kc ∧ E.LCAt kt ky (kc + 1)

  /-- Depth-indexed local closure of a capturing type. -/
  @[simp, expose] def CaptType.LCAt (kt ky kc : ℕ) : CaptType Var → Prop
    | .mk S C => S.LCAt kt ky kc ∧ C.LCAt kt kc

  /-- Depth-indexed local closure of an existential type. -/
  @[simp, expose] def ExistType.LCAt (kt ky kc : ℕ) : ExistType Var → Prop
    | .ty T => T.LCAt kt ky kc
    | .ex T => T.LCAt kt ky (kc + 1)
end

/-- Local closure of a shape type. -/
abbrev ShapeType.LC (S : ShapeType Var) : Prop := S.LCAt 0 0 0

/-- Local closure of a capturing type. -/
abbrev CaptType.LC (T : CaptType Var) : Prop := T.LCAt 0 0 0

/-- Local closure of an existential type. -/
abbrev ExistType.LC (E : ExistType Var) : Prop := E.LCAt 0 0 0

mutual
  /-- Open bound type variable `k` with shape type `S₀` in a shape type. -/
  @[simp, expose] def ShapeType.openTy : ShapeType Var → ℕ → ShapeType Var → ShapeType Var
    | .top, _, _ => .top
    | .bvar i, k, S₀ => if i = k then S₀ else .bvar i
    | .fvar X, _, _ => .fvar X
    | .allTerm T E, k, S₀ => .allTerm (T.openTy k S₀) (E.openTy k S₀)
    | .allType S E, k, S₀ => .allType (S.openTy k S₀) (E.openTy (k + 1) S₀)
    | .allCapt B E, k, S₀ => .allCapt B (E.openTy k S₀)

  /-- Open bound type variable `k` with shape type `S₀` in a capturing type. -/
  @[simp, expose] def CaptType.openTy : CaptType Var → ℕ → ShapeType Var → CaptType Var
    | .mk S C, k, S₀ => .mk (S.openTy k S₀) C

  /-- Open bound type variable `k` with shape type `S₀` in an existential type. -/
  @[simp, expose] def ExistType.openTy : ExistType Var → ℕ → ShapeType Var → ExistType Var
    | .ty T, k, S₀ => .ty (T.openTy k S₀)
    | .ex T, k, S₀ => .ex (T.openTy k S₀)
end

/-- Open bound type variable `k` with free type variable `X` in a shape type. -/
abbrev ShapeType.openTyVar (S : ShapeType Var) (k : ℕ) (X : Var) : ShapeType Var :=
  S.openTy k (.fvar X)

/-- Open bound type variable `k` with free type variable `X` in a capturing type. -/
abbrev CaptType.openTyVar (T : CaptType Var) (k : ℕ) (X : Var) : CaptType Var :=
  T.openTy k (.fvar X)

/-- Open bound type variable `k` with free type variable `X` in an existential type. -/
abbrev ExistType.openTyVar (E : ExistType Var) (k : ℕ) (X : Var) : ExistType Var :=
  E.openTy k (.fvar X)

section TypeDecEqOps

variable [DecidableEq Var]

mutual
  /-- Free term variables of a shape type. -/
  @[simp, expose] def ShapeType.fvTm : ShapeType Var → Finset Var
    | .top | .bvar _ | .fvar _ => ∅
    | .allTerm T E => T.fvTm ∪ E.fvTm
    | .allType S E => S.fvTm ∪ E.fvTm
    | .allCapt B E => B.fvTm ∪ E.fvTm

  /-- Free term variables of a capturing type. -/
  @[simp, expose] def CaptType.fvTm : CaptType Var → Finset Var
    | .mk S C => S.fvTm ∪ C.fvTm

  /-- Free term variables of an existential type. -/
  @[simp, expose] def ExistType.fvTm : ExistType Var → Finset Var
    | .ty T => T.fvTm
    | .ex T => T.fvTm
end

mutual
  /-- Free type variables of a shape type. -/
  @[simp, expose] def ShapeType.fvTy : ShapeType Var → Finset Var
    | .top | .bvar _ => ∅
    | .fvar X => {X}
    | .allTerm T E => T.fvTy ∪ E.fvTy
    | .allType S E => S.fvTy ∪ E.fvTy
    | .allCapt _ E => E.fvTy

  /-- Free type variables of a capturing type. -/
  @[simp, expose] def CaptType.fvTy : CaptType Var → Finset Var
    | .mk S _ => S.fvTy

  /-- Free type variables of an existential type. -/
  @[simp, expose] def ExistType.fvTy : ExistType Var → Finset Var
    | .ty T => T.fvTy
    | .ex T => T.fvTy
end

mutual
  /-- Free capture variables of a shape type. -/
  @[simp, expose] def ShapeType.fvCapt : ShapeType Var → Finset Var
    | .top | .bvar _ | .fvar _ => ∅
    | .allTerm T E => T.fvCapt ∪ E.fvCapt
    | .allType S E => S.fvCapt ∪ E.fvCapt
    | .allCapt B E => B.fvCapt ∪ E.fvCapt

  /-- Free capture variables of a capturing type. -/
  @[simp, expose] def CaptType.fvCapt : CaptType Var → Finset Var
    | .mk S C => S.fvCapt ∪ C.fvCapt

  /-- Free capture variables of an existential type. -/
  @[simp, expose] def ExistType.fvCapt : ExistType Var → Finset Var
    | .ty T => T.fvCapt
    | .ex T => T.fvCapt
end

mutual
  /-- Open bound term variable `k` with free variable `y` in a shape type. -/
  @[simp, expose] def ShapeType.openTmVar : ShapeType Var → ℕ → Var → ShapeType Var
    | .top, _, _ => .top
    | .bvar i, _, _ => .bvar i
    | .fvar X, _, _ => .fvar X
    | .allTerm T E, k, y => .allTerm (T.openTmVar k y) (E.openTmVar (k + 1) y)
    | .allType S E, k, y => .allType (S.openTmVar k y) (E.openTmVar k y)
    | .allCapt B E, k, y => .allCapt (B.openTmVar k y) (E.openTmVar k y)

  /-- Open bound term variable `k` with free variable `y` in a capturing type. -/
  @[simp, expose] def CaptType.openTmVar : CaptType Var → ℕ → Var → CaptType Var
    | .mk S C, k, y => .mk (S.openTmVar k y) (C.openTmVar k y)

  /-- Open bound term variable `k` with free variable `y` in an existential type. -/
  @[simp, expose] def ExistType.openTmVar : ExistType Var → ℕ → Var → ExistType Var
    | .ty T, k, y => .ty (T.openTmVar k y)
    | .ex T, k, y => .ex (T.openTmVar k y)
end

mutual
  /-- Open bound capture variable `k` with capture set `C₀` in a shape type. -/
  @[simp, expose] def ShapeType.openCapt : ShapeType Var → ℕ → CaptureSet Var → ShapeType Var
    | .top, _, _ => .top
    | .bvar i, _, _ => .bvar i
    | .fvar X, _, _ => .fvar X
    | .allTerm T E, k, C₀ => .allTerm (T.openCapt k C₀) (E.openCapt k C₀)
    | .allType S E, k, C₀ => .allType (S.openCapt k C₀) (E.openCapt k C₀)
    | .allCapt B E, k, C₀ => .allCapt (B.openCapt k C₀) (E.openCapt (k + 1) C₀)

  /-- Open bound capture variable `k` with capture set `C₀` in a capturing type. -/
  @[simp, expose] def CaptType.openCapt : CaptType Var → ℕ → CaptureSet Var → CaptType Var
    | .mk S C, k, C₀ => .mk (S.openCapt k C₀) (C.openCapt k C₀)

  /-- Open bound capture variable `k` with capture set `C₀` in an existential type. -/
  @[simp, expose] def ExistType.openCapt : ExistType Var → ℕ → CaptureSet Var → ExistType Var
    | .ty T, k, C₀ => .ty (T.openCapt k C₀)
    | .ex T, k, C₀ => .ex (T.openCapt (k + 1) C₀)
end

/-- Open bound capture variable `k` with free capture variable `c` in a shape type. -/
abbrev ShapeType.openCaptVar (S : ShapeType Var) (k : ℕ) (c : Var) : ShapeType Var :=
  S.openCapt k {.cvar c}

/-- Open bound capture variable `k` with free capture variable `c` in a capturing type. -/
abbrev CaptType.openCaptVar (T : CaptType Var) (k : ℕ) (c : Var) : CaptType Var :=
  T.openCapt k {.cvar c}

/-- Open bound capture variable `k` with free capture variable `c` in an existential type. -/
abbrev ExistType.openCaptVar (E : ExistType Var) (k : ℕ) (c : Var) : ExistType Var :=
  E.openCapt k {.cvar c}

mutual
  /-- Rename free term variable `x` to `y` in a shape type. -/
  @[simp, expose] def ShapeType.substTmVar : ShapeType Var → Var → Var → ShapeType Var
    | .top, _, _ => .top
    | .bvar i, _, _ => .bvar i
    | .fvar X, _, _ => .fvar X
    | .allTerm T E, x, y => .allTerm (T.substTmVar x y) (E.substTmVar x y)
    | .allType S E, x, y => .allType (S.substTmVar x y) (E.substTmVar x y)
    | .allCapt B E, x, y => .allCapt (B.substTmVar x y) (E.substTmVar x y)

  /-- Rename free term variable `x` to `y` in a capturing type. -/
  @[simp, expose] def CaptType.substTmVar : CaptType Var → Var → Var → CaptType Var
    | .mk S C, x, y => .mk (S.substTmVar x y) (C.substTmVar x y)

  /-- Rename free term variable `x` to `y` in an existential type. -/
  @[simp, expose] def ExistType.substTmVar : ExistType Var → Var → Var → ExistType Var
    | .ty T, x, y => .ty (T.substTmVar x y)
    | .ex T, x, y => .ex (T.substTmVar x y)
end

mutual
  /-- Substitute free type variable `X` with shape type `S₀` in a shape type. -/
  @[simp, expose] def ShapeType.substTy : ShapeType Var → Var → ShapeType Var → ShapeType Var
    | .top, _, _ => .top
    | .bvar i, _, _ => .bvar i
    | .fvar Y, X, S₀ => if Y = X then S₀ else .fvar Y
    | .allTerm T E, X, S₀ => .allTerm (T.substTy X S₀) (E.substTy X S₀)
    | .allType S E, X, S₀ => .allType (S.substTy X S₀) (E.substTy X S₀)
    | .allCapt B E, X, S₀ => .allCapt B (E.substTy X S₀)

  /-- Substitute free type variable `X` with shape type `S₀` in a capturing type. -/
  @[simp, expose] def CaptType.substTy : CaptType Var → Var → ShapeType Var → CaptType Var
    | .mk S C, X, S₀ => .mk (S.substTy X S₀) C

  /-- Substitute free type variable `X` with shape type `S₀` in an existential type. -/
  @[simp, expose] def ExistType.substTy : ExistType Var → Var → ShapeType Var → ExistType Var
    | .ty T, X, S₀ => .ty (T.substTy X S₀)
    | .ex T, X, S₀ => .ex (T.substTy X S₀)
end

mutual
  /-- Substitute free capture variable `c` with capture set `C₀` in a shape type. -/
  @[simp, expose] def ShapeType.substCapt : ShapeType Var → Var → CaptureSet Var → ShapeType Var
    | .top, _, _ => .top
    | .bvar i, _, _ => .bvar i
    | .fvar X, _, _ => .fvar X
    | .allTerm T E, c, C₀ => .allTerm (T.substCapt c C₀) (E.substCapt c C₀)
    | .allType S E, c, C₀ => .allType (S.substCapt c C₀) (E.substCapt c C₀)
    | .allCapt B E, c, C₀ => .allCapt (B.substCapt c C₀) (E.substCapt c C₀)

  /-- Substitute free capture variable `c` with capture set `C₀` in a capturing type. -/
  @[simp, expose] def CaptType.substCapt : CaptType Var → Var → CaptureSet Var → CaptType Var
    | .mk S C, c, C₀ => .mk (S.substCapt c C₀) (C.substCapt c C₀)

  /-- Substitute free capture variable `c` with capture set `C₀` in an existential type. -/
  @[simp, expose] def ExistType.substCapt : ExistType Var → Var → CaptureSet Var → ExistType Var
    | .ty T, c, C₀ => .ty (T.substCapt c C₀)
    | .ex T, c, C₀ => .ex (T.substCapt c C₀)
end

end TypeDecEqOps

/-! ### Terms, Values, Answers, and Typing Contexts -/

/-- ANF terms `s, t, u` of System Capless (`fig:syntax`, `main.tex:1004-1017`), with capture
application taking a capture set `C` matching `fig:all-typing` (`capp`) and `fig:reduction`
(`capply`). -/
inductive Term (Var : Type u) : Type u
  /-- Variable `x`. -/
  | var (x : TmVar Var)
  /-- Term lambda value `λ(x : T) t`. -/
  | abs (T : CaptType Var) (t : Term Var)
  /-- Type lambda value `λ[X <: S] t`. -/
  | tabs (S : ShapeType Var) (t : Term Var)
  /-- Capture lambda value `λ[c <: B] t`. -/
  | cabs (B : CaptureBound Var) (t : Term Var)
  /-- Existential pack value `⟨C, x⟩`. -/
  | pack (C : CaptureSet Var) (x : TmVar Var)
  /-- Term application `x y`. -/
  | app (x y : TmVar Var)
  /-- Type application `x[S]`. -/
  | tapp (x : TmVar Var) (S : ShapeType Var)
  /-- Capture application `x[C]`. -/
  | capp (x : TmVar Var) (C : CaptureSet Var)
  /-- Let-binding `let x = t in u`. -/
  | letin (t u : Term Var)
  /-- Existential unpack `let ⟨c, x⟩ = t in u`. -/
  | unpack (t u : Term Var)

namespace Term

/-- Value predicate `v ::= λ(x:T)t | λ[X<:S]t | λ[c<:B]t | ⟨C, x⟩` (`fig:syntax`). -/
inductive IsVal : Term Var → Prop
  /-- Term lambda is a value. -/
  | abs (T : CaptType Var) (t : Term Var) : IsVal (.abs T t)
  /-- Type lambda is a value. -/
  | tabs (S : ShapeType Var) (t : Term Var) : IsVal (.tabs S t)
  /-- Capture lambda is a value. -/
  | cabs (B : CaptureBound Var) (t : Term Var) : IsVal (.cabs B t)
  /-- Existential pack is a value. -/
  | pack (C : CaptureSet Var) (x : TmVar Var) : IsVal (.pack C x)

/-- Answer predicate `a ::= x | v` (`fig:syntax`). -/
inductive IsAns : Term Var → Prop
  /-- Variable is an answer. -/
  | var (x : TmVar Var) : IsAns (.var x)
  /-- Value is an answer. -/
  | val {v : Term Var} (hv : IsVal v) : IsAns v

/-- Depth-indexed local closure of a term at term/type/capture depths `(kt, ky, kc)`. -/
@[simp, expose] def LCAt (kt ky kc : ℕ) : Term Var → Prop
  | .var x => x.LCAt kt
  | .abs T t => T.LCAt kt ky kc ∧ t.LCAt (kt + 1) ky kc
  | .tabs S t => S.LCAt kt ky kc ∧ t.LCAt kt (ky + 1) kc
  | .cabs B t => B.LCAt kt kc ∧ t.LCAt kt ky (kc + 1)
  | .pack C x => C.LCAt kt kc ∧ x.LCAt kt
  | .app x y => x.LCAt kt ∧ y.LCAt kt
  | .tapp x S => x.LCAt kt ∧ S.LCAt kt ky kc
  | .capp x C => x.LCAt kt ∧ C.LCAt kt kc
  | .letin t u => t.LCAt kt ky kc ∧ u.LCAt (kt + 1) ky kc
  | .unpack t u => t.LCAt kt ky kc ∧ u.LCAt (kt + 1) ky (kc + 1)

/-- Local closure of a term (no dangling bound indices). -/
abbrev LC (t : Term Var) : Prop := t.LCAt 0 0 0

/-- Open bound type variable index `k` with shape type `S₀`. -/
@[simp, expose] def openTy : Term Var → ℕ → ShapeType Var → Term Var
  | .var x, _, _ => .var x
  | .abs T t, k, S₀ => .abs (T.openTy k S₀) (t.openTy k S₀)
  | .tabs S t, k, S₀ => .tabs (S.openTy k S₀) (t.openTy (k + 1) S₀)
  | .cabs B t, k, S₀ => .cabs B (t.openTy k S₀)
  | .pack C x, _, _ => .pack C x
  | .app x z, _, _ => .app x z
  | .tapp x S, k, S₀ => .tapp x (S.openTy k S₀)
  | .capp x C, _, _ => .capp x C
  | .letin t u, k, S₀ => .letin (t.openTy k S₀) (u.openTy k S₀)
  | .unpack t u, k, S₀ => .unpack (t.openTy k S₀) (u.openTy k S₀)

/-- Open bound type variable index `k` with free type variable `X`. -/
abbrev openTyVar (t : Term Var) (k : ℕ) (X : Var) : Term Var :=
  t.openTy k (.fvar X)

variable [DecidableEq Var]

/-- Free term variables of a term. -/
@[simp, expose] def fvTm : Term Var → Finset Var
  | .var x => x.fvTm
  | .abs T t => T.fvTm ∪ t.fvTm
  | .tabs S t => S.fvTm ∪ t.fvTm
  | .cabs B t => B.fvTm ∪ t.fvTm
  | .pack C x => C.fvTm ∪ x.fvTm
  | .app x y => x.fvTm ∪ y.fvTm
  | .tapp x S => x.fvTm ∪ S.fvTm
  | .capp x C => x.fvTm ∪ C.fvTm
  | .letin t u => t.fvTm ∪ u.fvTm
  | .unpack t u => t.fvTm ∪ u.fvTm

/-- Free type variables of a term. -/
@[simp, expose] def fvTy : Term Var → Finset Var
  | .var _ | .pack _ _ | .app _ _ | .capp _ _ => ∅
  | .abs T t => T.fvTy ∪ t.fvTy
  | .tabs S t => S.fvTy ∪ t.fvTy
  | .cabs _ t => t.fvTy
  | .tapp _ S => S.fvTy
  | .letin t u => t.fvTy ∪ u.fvTy
  | .unpack t u => t.fvTy ∪ u.fvTy

/-- Free capture variables of a term. -/
@[simp, expose] def fvCapt : Term Var → Finset Var
  | .var _ | .app _ _ => ∅
  | .abs T t => T.fvCapt ∪ t.fvCapt
  | .tabs S t => S.fvCapt ∪ t.fvCapt
  | .cabs B t => B.fvCapt ∪ t.fvCapt
  | .pack C _ => C.fvCapt
  | .tapp _ S => S.fvCapt
  | .capp _ C => C.fvCapt
  | .letin t u => t.fvCapt ∪ u.fvCapt
  | .unpack t u => t.fvCapt ∪ u.fvCapt

/-- Open bound term variable index `k` with free variable `y`. -/
@[simp, expose] def openTmVar : Term Var → ℕ → Var → Term Var
  | .var x, k, y => .var (x.openTmVar k y)
  | .abs T t, k, y => .abs (T.openTmVar k y) (t.openTmVar (k + 1) y)
  | .tabs S t, k, y => .tabs (S.openTmVar k y) (t.openTmVar k y)
  | .cabs B t, k, y => .cabs (B.openTmVar k y) (t.openTmVar k y)
  | .pack C x, k, y => .pack (C.openTmVar k y) (x.openTmVar k y)
  | .app x z, k, y => .app (x.openTmVar k y) (z.openTmVar k y)
  | .tapp x S, k, y => .tapp (x.openTmVar k y) (S.openTmVar k y)
  | .capp x C, k, y => .capp (x.openTmVar k y) (C.openTmVar k y)
  | .letin t u, k, y => .letin (t.openTmVar k y) (u.openTmVar (k + 1) y)
  | .unpack t u, k, y => .unpack (t.openTmVar k y) (u.openTmVar (k + 1) y)

/-- Open bound capture variable index `k` with capture set `C₀`. -/
@[simp, expose] def openCapt : Term Var → ℕ → CaptureSet Var → Term Var
  | .var x, _, _ => .var x
  | .abs T t, k, C₀ => .abs (T.openCapt k C₀) (t.openCapt k C₀)
  | .tabs S t, k, C₀ => .tabs (S.openCapt k C₀) (t.openCapt k C₀)
  | .cabs B t, k, C₀ => .cabs (B.openCapt k C₀) (t.openCapt (k + 1) C₀)
  | .pack C x, k, C₀ => .pack (C.openCapt k C₀) x
  | .app x z, _, _ => .app x z
  | .tapp x S, k, C₀ => .tapp x (S.openCapt k C₀)
  | .capp x C, k, C₀ => .capp x (C.openCapt k C₀)
  | .letin t u, k, C₀ => .letin (t.openCapt k C₀) (u.openCapt k C₀)
  | .unpack t u, k, C₀ => .unpack (t.openCapt k C₀) (u.openCapt (k + 1) C₀)

/-- Open bound capture variable index `k` with free capture variable `c`. -/
abbrev openCaptVar (t : Term Var) (k : ℕ) (c : Var) : Term Var :=
  t.openCapt k {.cvar c}

/-- Rename free term variable `x` to `y` in a term. -/
@[simp, expose] def substTmVar : Term Var → Var → Var → Term Var
  | .var z, x, y => .var (z.substTmVar x y)
  | .abs T t, x, y => .abs (T.substTmVar x y) (t.substTmVar x y)
  | .tabs S t, x, y => .tabs (S.substTmVar x y) (t.substTmVar x y)
  | .cabs B t, x, y => .cabs (B.substTmVar x y) (t.substTmVar x y)
  | .pack C z, x, y => .pack (C.substTmVar x y) (z.substTmVar x y)
  | .app z w, x, y => .app (z.substTmVar x y) (w.substTmVar x y)
  | .tapp z S, x, y => .tapp (z.substTmVar x y) (S.substTmVar x y)
  | .capp z C, x, y => .capp (z.substTmVar x y) (C.substTmVar x y)
  | .letin t u, x, y => .letin (t.substTmVar x y) (u.substTmVar x y)
  | .unpack t u, x, y => .unpack (t.substTmVar x y) (u.substTmVar x y)

/-- Substitute free type variable `X` with shape type `S₀` in a term. -/
@[simp, expose] def substTy : Term Var → Var → ShapeType Var → Term Var
  | .var z, _, _ => .var z
  | .abs T t, X, S₀ => .abs (T.substTy X S₀) (t.substTy X S₀)
  | .tabs S t, X, S₀ => .tabs (S.substTy X S₀) (t.substTy X S₀)
  | .cabs B t, X, S₀ => .cabs B (t.substTy X S₀)
  | .pack C z, _, _ => .pack C z
  | .app z w, _, _ => .app z w
  | .tapp z S, X, S₀ => .tapp z (S.substTy X S₀)
  | .capp z C, _, _ => .capp z C
  | .letin t u, X, S₀ => .letin (t.substTy X S₀) (u.substTy X S₀)
  | .unpack t u, X, S₀ => .unpack (t.substTy X S₀) (u.substTy X S₀)

/-- Substitute free capture variable `c` with capture set `C₀` in a term. -/
@[simp, expose] def substCapt : Term Var → Var → CaptureSet Var → Term Var
  | .var z, _, _ => .var z
  | .abs T t, c, C₀ => .abs (T.substCapt c C₀) (t.substCapt c C₀)
  | .tabs S t, c, C₀ => .tabs (S.substCapt c C₀) (t.substCapt c C₀)
  | .cabs B t, c, C₀ => .cabs (B.substCapt c C₀) (t.substCapt c C₀)
  | .pack C z, c, C₀ => .pack (C.substCapt c C₀) z
  | .app z w, _, _ => .app z w
  | .tapp z S, c, C₀ => .tapp z (S.substCapt c C₀)
  | .capp z C, c, C₀ => .capp z (C.substCapt c C₀)
  | .letin t u, c, C₀ => .letin (t.substCapt c C₀) (u.substCapt c C₀)
  | .unpack t u, c, C₀ => .unpack (t.substCapt c C₀) (u.substCapt c C₀)

end Term

/-! ### Context Bindings and Environments -/

/-- Typing context bindings of System Capless (`fig:syntax`):
term binding `x : T`, type binding `X <: S`, and capture binding `c <: B`. -/
inductive Binding (Var : Type u) : Type u
  /-- Term variable binding `x : T`. -/
  | ty (T : CaptType Var)
  /-- Type variable binding `X <: S`. -/
  | sub (S : ShapeType Var)
  /-- Capture variable binding `c <: B`. -/
  | capt (B : CaptureBound Var)

namespace Binding

variable [DecidableEq Var]

/-- Rename free term variable `x` to `y` inside a context binding. -/
@[expose] def substTmVar : Binding Var → Var → Var → Binding Var
  | .ty T, x, y => .ty (T.substTmVar x y)
  | .sub S, x, y => .sub (S.substTmVar x y)
  | .capt B, x, y => .capt (B.substTmVar x y)

/-- Substitute free type variable `X` with shape type `S₀` inside a context binding. -/
@[expose] def substTy : Binding Var → Var → ShapeType Var → Binding Var
  | .ty T, X, S₀ => .ty (T.substTy X S₀)
  | .sub S, X, S₀ => .sub (S.substTy X S₀)
  | .capt B, _, _ => .capt B

/-- Substitute free capture variable `c` with capture set `C₀` inside a context binding. -/
@[expose] def substCapt : Binding Var → Var → CaptureSet Var → Binding Var
  | .ty T, c, C₀ => .ty (T.substCapt c C₀)
  | .sub S, c, C₀ => .sub (S.substCapt c C₀)
  | .capt B, c, C₀ => .capt (B.substCapt c C₀)

@[simp] theorem substTmVar_ty (T : CaptType Var) (x y : Var) :
    (Binding.ty T).substTmVar x y = .ty (T.substTmVar x y) := rfl
@[simp] theorem substTmVar_sub (S : ShapeType Var) (x y : Var) :
    (Binding.sub S).substTmVar x y = .sub (S.substTmVar x y) := rfl
@[simp] theorem substTmVar_capt (B : CaptureBound Var) (x y : Var) :
    (Binding.capt B).substTmVar x y = .capt (B.substTmVar x y) := rfl
@[simp] theorem substTy_ty (T : CaptType Var) (X : Var) (S₀ : ShapeType Var) :
    (Binding.ty T).substTy X S₀ = .ty (T.substTy X S₀) := rfl
@[simp] theorem substTy_sub (S : ShapeType Var) (X : Var) (S₀ : ShapeType Var) :
    (Binding.sub S).substTy X S₀ = .sub (S.substTy X S₀) := rfl
@[simp] theorem substTy_capt (B : CaptureBound Var) (X : Var) (S₀ : ShapeType Var) :
    (Binding.capt B).substTy X S₀ = .capt B := rfl
@[simp] theorem substCapt_ty (T : CaptType Var) (c : Var) (C₀ : CaptureSet Var) :
    (Binding.ty T).substCapt c C₀ = .ty (T.substCapt c C₀) := rfl
@[simp] theorem substCapt_sub (S : ShapeType Var) (c : Var) (C₀ : CaptureSet Var) :
    (Binding.sub S).substCapt c C₀ = .sub (S.substCapt c C₀) := rfl
@[simp] theorem substCapt_capt (B : CaptureBound Var) (c : Var) (C₀ : CaptureSet Var) :
    (Binding.capt B).substCapt c C₀ = .capt (B.substCapt c C₀) := rfl

end Binding

/-- Typing contexts `Γ, Δ` of System Capless (`fig:syntax`), reusing
`Cslib.LambdaCalculus.LocallyNameless.Context`. -/
abbrev Env (Var : Type u) : Type u :=
  Cslib.LambdaCalculus.LocallyNameless.Context Var (Binding Var)

end Papers.arxiv_2601_03768
