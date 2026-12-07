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

public import Papers.arxiv_2601_03768.Syntax

/-!
# System Capless: Opening, Substitution, and Local-Closure Lemmas

This module proves the locally nameless opening, substitution, commutation, and local-closure
infrastructure for System Capless types (`ShapeType`, `CaptType`, `ExistType`) and terms (`Term`).
-/

public section

namespace Papers.arxiv_2601_03768

universe u

variable {Var : Type u}

/-! ### Capture-Bound Opening, Substitution, and Local-Closure Lemmas -/

namespace CaptureBound

section DecEq

variable [DecidableEq Var]

theorem openTmVar_of_lcAt {B : CaptureBound Var} {kt kc k : ℕ} {y : Var}
    (hlc : B.LCAt kt kc) (hk : kt ≤ k) : B.openTmVar k y = B := by
  cases B with
  | star => rfl
  | set C => simp [C.openTmVar_of_lcAt hlc hk]

theorem openCapt_of_lcAt {B : CaptureBound Var} {D : CaptureSet Var} {kt kc k : ℕ}
    (hlc : B.LCAt kt kc) (hk : kc ≤ k) : B.openCapt k D = B := by
  cases B with
  | star => rfl
  | set C => simp [C.openCapt_of_lcAt hlc hk]

theorem substTmVar_of_notMem_fvTm {B : CaptureBound Var} {x y : Var}
    (hx : x ∉ B.fvTm) : B.substTmVar x y = B := by
  cases B with
  | star => rfl
  | set C => simp [C.substTmVar_of_notMem_fvTm hx]

theorem substCapt_of_notMem_fvCapt {B : CaptureBound Var} {D : CaptureSet Var} {c : Var}
    (hc : c ∉ B.fvCapt) : B.substCapt c D = B := by
  cases B with
  | star => rfl
  | set C => simp [C.substCapt_of_notMem_fvCapt hc]

theorem substTmVar_openTmVar_intro {B : CaptureBound Var} {k : ℕ} {x y : Var}
    (hx : x ∉ B.fvTm) : (B.openTmVar k x).substTmVar x y = B.openTmVar k y := by
  cases B with
  | star => rfl
  | set C => simp [C.substTmVar_openTmVar_intro hx]

theorem substCapt_openCaptVar_intro {B : CaptureBound Var} {D : CaptureSet Var}
    {k : ℕ} {c : Var} (hc : c ∉ B.fvCapt) :
    (B.openCaptVar k c).substCapt c D = B.openCapt k D := by
  cases B with
  | star => rfl
  | set C => simp [C.substCapt_openCaptVar_intro hc]

theorem substTmVar_openTmVar_comm (B : CaptureBound Var) (k : ℕ) (x y z : Var) :
    (B.openTmVar k z).substTmVar x y =
      (B.substTmVar x y).openTmVar k (if z = x then y else z) := by
  cases B with
  | star => rfl
  | set C => simp [C.substTmVar_openTmVar_comm]

theorem substTmVar_openCapt_comm (B : CaptureBound Var) (D : CaptureSet Var)
    (k : ℕ) (x y : Var) :
    (B.openCapt k D).substTmVar x y = (B.substTmVar x y).openCapt k (D.substTmVar x y) := by
  cases B with
  | star => rfl
  | set C => simp [C.substTmVar_openCapt_comm]

theorem substCapt_openTmVar_comm (B : CaptureBound Var) {D : CaptureSet Var}
    (k : ℕ) (c y : Var) (hD : D.LC) :
    (B.openTmVar k y).substCapt c D = (B.substCapt c D).openTmVar k y := by
  cases B with
  | star => rfl
  | set C => simp [C.substCapt_openTmVar_comm k c y hD]

theorem substCapt_openCapt_comm (B : CaptureBound Var) {D : CaptureSet Var}
    (C' : CaptureSet Var) (k : ℕ) (c : Var) (hD : D.LC) :
    (B.openCapt k C').substCapt c D = (B.substCapt c D).openCapt k (C'.substCapt c D) := by
  cases B with
  | star => rfl
  | set C => simp [C.substCapt_openCapt_comm C' k c hD]

theorem openTmVar_openCapt_comm (B : CaptureBound Var) {D : CaptureSet Var}
    (kt kc : ℕ) (y : Var) (hD : D.LC) :
    (B.openCapt kc D).openTmVar kt y = (B.openTmVar kt y).openCapt kc D := by
  cases B with
  | star => rfl
  | set C => simp [C.openTmVar_openCapt_comm kt kc y hD]

theorem openTmVar_lcAt {B : CaptureBound Var} {kt kc : ℕ} {y : Var}
    (hlc : B.LCAt (kt + 1) kc) : (B.openTmVar kt y).LCAt kt kc := by
  cases B with
  | star => trivial
  | set C => exact C.openTmVar_lcAt hlc

theorem lcAt_of_openTmVar {B : CaptureBound Var} {kt kc : ℕ} {y : Var}
    (hlc : (B.openTmVar kt y).LCAt kt kc) : B.LCAt (kt + 1) kc := by
  cases B with
  | star => trivial
  | set C => exact C.lcAt_of_openTmVar hlc

theorem openCapt_lcAt {B : CaptureBound Var} {D : CaptureSet Var} {kt kc : ℕ}
    (hlc : B.LCAt kt (kc + 1)) (hD : D.LC) : (B.openCapt kc D).LCAt kt kc := by
  cases B with
  | star => trivial
  | set C => exact C.openCapt_lcAt hlc hD

theorem lcAt_of_openCaptVar {B : CaptureBound Var} {kt kc : ℕ} {c : Var}
    (hlc : (B.openCaptVar kc c).LCAt kt kc) : B.LCAt kt (kc + 1) := by
  cases B with
  | star => trivial
  | set C => exact C.lcAt_of_openCaptVar hlc

theorem substTmVar_lcAt {B : CaptureBound Var} {kt kc : ℕ} {x y : Var}
    (hlc : B.LCAt kt kc) : (B.substTmVar x y).LCAt kt kc := by
  cases B with
  | star => trivial
  | set C => exact C.substTmVar_lcAt hlc

theorem substCapt_lcAt {B : CaptureBound Var} {D : CaptureSet Var} {kt kc : ℕ} {c : Var}
    (hlc : B.LCAt kt kc) (hD : D.LC) : (B.substCapt c D).LCAt kt kc := by
  cases B with
  | star => trivial
  | set C => exact C.substCapt_lcAt hlc hD

end DecEq

end CaptureBound

/-! ### Local-Closure Monotonicity and Type-Opening Lemmas (No `DecidableEq`) -/

mutual
  /-- Monotonicity of `ShapeType.LCAt` in binder depths. -/
  theorem ShapeType.lcAt_mono {S : ShapeType Var} {kt₁ kt₂ ky₁ ky₂ kc₁ kc₂ : ℕ}
      (ht : kt₁ ≤ kt₂) (hy : ky₁ ≤ ky₂) (hc : kc₁ ≤ kc₂)
      (hlc : S.LCAt kt₁ ky₁ kc₁) : S.LCAt kt₂ ky₂ kc₂ := by
    cases S with
    | top | fvar _ => trivial
    | bvar _ => exact Nat.lt_of_lt_of_le hlc hy
    | allTerm T E =>
      exact ⟨T.lcAt_mono ht hy hc hlc.1,
        E.lcAt_mono (Nat.add_le_add_right ht 1) hy hc hlc.2⟩
    | allType S E =>
      exact ⟨S.lcAt_mono ht hy hc hlc.1,
        E.lcAt_mono ht (Nat.add_le_add_right hy 1) hc hlc.2⟩
    | allCapt B E =>
      exact ⟨B.lcAt_mono ht hc hlc.1,
        E.lcAt_mono ht hy (Nat.add_le_add_right hc 1) hlc.2⟩

  /-- Monotonicity of `CaptType.LCAt` in binder depths. -/
  theorem CaptType.lcAt_mono {T : CaptType Var} {kt₁ kt₂ ky₁ ky₂ kc₁ kc₂ : ℕ}
      (ht : kt₁ ≤ kt₂) (hy : ky₁ ≤ ky₂) (hc : kc₁ ≤ kc₂)
      (hlc : T.LCAt kt₁ ky₁ kc₁) : T.LCAt kt₂ ky₂ kc₂ := by
    cases T with
    | mk S C => exact ⟨S.lcAt_mono ht hy hc hlc.1, C.lcAt_mono ht hc hlc.2⟩

  /-- Monotonicity of `ExistType.LCAt` in binder depths. -/
  theorem ExistType.lcAt_mono {E : ExistType Var} {kt₁ kt₂ ky₁ ky₂ kc₁ kc₂ : ℕ}
      (ht : kt₁ ≤ kt₂) (hy : ky₁ ≤ ky₂) (hc : kc₁ ≤ kc₂)
      (hlc : E.LCAt kt₁ ky₁ kc₁) : E.LCAt kt₂ ky₂ kc₂ := by
    cases E with
    | ty T => exact T.lcAt_mono ht hy hc hlc
    | ex T => exact T.lcAt_mono ht hy (Nat.add_le_add_right hc 1) hlc
end

mutual
  /-- Type opening beyond type local-closure depth is the identity on shape types. -/
  theorem ShapeType.openTy_of_lcAt {S S₀ : ShapeType Var} {kt ky kc k : ℕ}
      (hlc : S.LCAt kt ky kc) (hk : ky ≤ k) : S.openTy k S₀ = S := by
    cases S with
    | top | fvar _ => rfl
    | bvar i =>
      have hne : i ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlc hk)
      simp [hne]
    | allTerm T E =>
      simp [T.openTy_of_lcAt hlc.1 hk, E.openTy_of_lcAt hlc.2 hk]
    | allType S E =>
      simp [S.openTy_of_lcAt hlc.1 hk, E.openTy_of_lcAt hlc.2 (Nat.add_le_add_right hk 1)]
    | allCapt B E =>
      simp [E.openTy_of_lcAt hlc.2 hk]

  /-- Type opening beyond type local-closure depth is the identity on capturing types. -/
  theorem CaptType.openTy_of_lcAt {T : CaptType Var} {S₀ : ShapeType Var} {kt ky kc k : ℕ}
      (hlc : T.LCAt kt ky kc) (hk : ky ≤ k) : T.openTy k S₀ = T := by
    cases T with
    | mk S C => simp [S.openTy_of_lcAt hlc.1 hk]

  /-- Type opening beyond type local-closure depth is the identity on existential types. -/
  theorem ExistType.openTy_of_lcAt {E : ExistType Var} {S₀ : ShapeType Var} {kt ky kc k : ℕ}
      (hlc : E.LCAt kt ky kc) (hk : ky ≤ k) : E.openTy k S₀ = E := by
    cases E with
    | ty T => simp [T.openTy_of_lcAt hlc hk]
    | ex T => simp [T.openTy_of_lcAt hlc hk]
end

mutual
  /-- Type opening decrements type local-closure depth on shape types. -/
  theorem ShapeType.openTy_lcAt {S S₀ : ShapeType Var} {kt ky kc : ℕ}
      (hlc : S.LCAt kt (ky + 1) kc) (hS₀ : S₀.LC) : (S.openTy ky S₀).LCAt kt ky kc := by
    cases S with
    | top | fvar _ => trivial
    | bvar i =>
      by_cases h : i = ky
      · simp only [ShapeType.openTy, h, ↓reduceIte]
        exact ShapeType.lcAt_mono (Nat.zero_le kt) (Nat.zero_le ky) (Nat.zero_le kc) hS₀
      · simp only [ShapeType.openTy, h, ↓reduceIte, ShapeType.LCAt]
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlc) h
    | allTerm T E => exact ⟨T.openTy_lcAt hlc.1 hS₀, E.openTy_lcAt hlc.2 hS₀⟩
    | allType S E => exact ⟨S.openTy_lcAt hlc.1 hS₀, E.openTy_lcAt hlc.2 hS₀⟩
    | allCapt B E => exact ⟨hlc.1, E.openTy_lcAt hlc.2 hS₀⟩

  /-- Type opening decrements type local-closure depth on capturing types. -/
  theorem CaptType.openTy_lcAt {T : CaptType Var} {S₀ : ShapeType Var} {kt ky kc : ℕ}
      (hlc : T.LCAt kt (ky + 1) kc) (hS₀ : S₀.LC) : (T.openTy ky S₀).LCAt kt ky kc := by
    cases T with
    | mk S C => exact ⟨S.openTy_lcAt hlc.1 hS₀, hlc.2⟩

  /-- Type opening decrements type local-closure depth on existential types. -/
  theorem ExistType.openTy_lcAt {E : ExistType Var} {S₀ : ShapeType Var} {kt ky kc : ℕ}
      (hlc : E.LCAt kt (ky + 1) kc) (hS₀ : S₀.LC) : (E.openTy ky S₀).LCAt kt ky kc := by
    cases E with
    | ty T => exact T.openTy_lcAt hlc hS₀
    | ex T => exact T.openTy_lcAt hlc hS₀
end

mutual
  /-- Inverse local-closure step for `ShapeType.openTyVar`. -/
  theorem ShapeType.lcAt_of_openTyVar {S : ShapeType Var} {kt ky kc : ℕ} {X : Var}
      (hlc : (S.openTyVar ky X).LCAt kt ky kc) : S.LCAt kt (ky + 1) kc := by
    cases S with
    | top | fvar _ => trivial
    | bvar i =>
      by_cases h : i = ky
      · subst h; exact Nat.lt_succ_self i
      · simp only [ShapeType.openTyVar, ShapeType.openTy, h, ↓reduceIte, ShapeType.LCAt] at hlc
        exact Nat.lt_succ_of_lt hlc
    | allTerm T E => exact ⟨T.lcAt_of_openTyVar hlc.1, E.lcAt_of_openTyVar hlc.2⟩
    | allType S E => exact ⟨S.lcAt_of_openTyVar hlc.1, E.lcAt_of_openTyVar hlc.2⟩
    | allCapt B E => exact ⟨hlc.1, E.lcAt_of_openTyVar hlc.2⟩

  /-- Inverse local-closure step for `CaptType.openTyVar`. -/
  theorem CaptType.lcAt_of_openTyVar {T : CaptType Var} {kt ky kc : ℕ} {X : Var}
      (hlc : (T.openTyVar ky X).LCAt kt ky kc) : T.LCAt kt (ky + 1) kc := by
    cases T with
    | mk S C => exact ⟨S.lcAt_of_openTyVar hlc.1, hlc.2⟩

  /-- Inverse local-closure step for `ExistType.openTyVar`. -/
  theorem ExistType.lcAt_of_openTyVar {E : ExistType Var} {kt ky kc : ℕ} {X : Var}
      (hlc : (E.openTyVar ky X).LCAt kt ky kc) : E.LCAt kt (ky + 1) kc := by
    cases E with
    | ty T => exact T.lcAt_of_openTyVar hlc
    | ex T => exact T.lcAt_of_openTyVar hlc
end

/-! ### Type Opening, Substitution, and Commutation Lemmas (`DecidableEq Var`) -/

section TypeLemmas

variable [DecidableEq Var]

mutual
  /-- Term opening beyond term local-closure depth is the identity on shape types. -/
  theorem ShapeType.openTmVar_of_lcAt {S : ShapeType Var} {kt ky kc k : ℕ} {y : Var}
      (hlc : S.LCAt kt ky kc) (hk : kt ≤ k) : S.openTmVar k y = S := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [T.openTmVar_of_lcAt hlc.1 hk, E.openTmVar_of_lcAt hlc.2 (Nat.add_le_add_right hk 1)]
    | allType S E =>
      simp [S.openTmVar_of_lcAt hlc.1 hk, E.openTmVar_of_lcAt hlc.2 hk]
    | allCapt B E =>
      simp [B.openTmVar_of_lcAt hlc.1 hk, E.openTmVar_of_lcAt hlc.2 hk]

  /-- Term opening beyond term local-closure depth is the identity on capturing types. -/
  theorem CaptType.openTmVar_of_lcAt {T : CaptType Var} {kt ky kc k : ℕ} {y : Var}
      (hlc : T.LCAt kt ky kc) (hk : kt ≤ k) : T.openTmVar k y = T := by
    cases T with
    | mk S C =>
      simp [S.openTmVar_of_lcAt hlc.1 hk, C.openTmVar_of_lcAt hlc.2 hk]

  /-- Term opening beyond term local-closure depth is the identity on existential types. -/
  theorem ExistType.openTmVar_of_lcAt {E : ExistType Var} {kt ky kc k : ℕ} {y : Var}
      (hlc : E.LCAt kt ky kc) (hk : kt ≤ k) : E.openTmVar k y = E := by
    cases E with
    | ty T => simp [T.openTmVar_of_lcAt hlc hk]
    | ex T => simp [T.openTmVar_of_lcAt hlc hk]
end

mutual
  /-- Capture opening beyond capture local-closure depth is the identity on shape types. -/
  theorem ShapeType.openCapt_of_lcAt {S : ShapeType Var} {C₀ : CaptureSet Var} {kt ky kc k : ℕ}
      (hlc : S.LCAt kt ky kc) (hk : kc ≤ k) : S.openCapt k C₀ = S := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [T.openCapt_of_lcAt hlc.1 hk, E.openCapt_of_lcAt hlc.2 hk]
    | allType S E =>
      simp [S.openCapt_of_lcAt hlc.1 hk, E.openCapt_of_lcAt hlc.2 hk]
    | allCapt B E =>
      simp [B.openCapt_of_lcAt hlc.1 hk, E.openCapt_of_lcAt hlc.2 (Nat.add_le_add_right hk 1)]

  /-- Capture opening beyond capture local-closure depth is the identity on capturing types. -/
  theorem CaptType.openCapt_of_lcAt {T : CaptType Var} {C₀ : CaptureSet Var} {kt ky kc k : ℕ}
      (hlc : T.LCAt kt ky kc) (hk : kc ≤ k) : T.openCapt k C₀ = T := by
    cases T with
    | mk S C => simp [S.openCapt_of_lcAt hlc.1 hk, C.openCapt_of_lcAt hlc.2 hk]

  /-- Capture opening beyond capture local-closure depth is the identity on existential types. -/
  theorem ExistType.openCapt_of_lcAt {E : ExistType Var} {C₀ : CaptureSet Var} {kt ky kc k : ℕ}
      (hlc : E.LCAt kt ky kc) (hk : kc ≤ k) : E.openCapt k C₀ = E := by
    cases E with
    | ty T => simp [T.openCapt_of_lcAt hlc hk]
    | ex T => simp [T.openCapt_of_lcAt hlc (Nat.add_le_add_right hk 1)]
end

mutual
  /-- Renaming a non-free term variable is the identity on shape types. -/
  theorem ShapeType.substTmVar_of_notMem_fvTm {S : ShapeType Var} {x y : Var}
      (hx : x ∉ S.fvTm) : S.substTmVar x y = S := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp only [ShapeType.fvTm, Finset.mem_union, not_or] at hx
      simp [T.substTmVar_of_notMem_fvTm hx.1, E.substTmVar_of_notMem_fvTm hx.2]
    | allType S E =>
      simp only [ShapeType.fvTm, Finset.mem_union, not_or] at hx
      simp [S.substTmVar_of_notMem_fvTm hx.1, E.substTmVar_of_notMem_fvTm hx.2]
    | allCapt B E =>
      simp only [ShapeType.fvTm, Finset.mem_union, not_or] at hx
      simp [B.substTmVar_of_notMem_fvTm hx.1, E.substTmVar_of_notMem_fvTm hx.2]

  /-- Renaming a non-free term variable is the identity on capturing types. -/
  theorem CaptType.substTmVar_of_notMem_fvTm {T : CaptType Var} {x y : Var}
      (hx : x ∉ T.fvTm) : T.substTmVar x y = T := by
    cases T with
    | mk S C =>
      simp only [CaptType.fvTm, Finset.mem_union, not_or] at hx
      simp [S.substTmVar_of_notMem_fvTm hx.1, C.substTmVar_of_notMem_fvTm hx.2]

  /-- Renaming a non-free term variable is the identity on existential types. -/
  theorem ExistType.substTmVar_of_notMem_fvTm {E : ExistType Var} {x y : Var}
      (hx : x ∉ E.fvTm) : E.substTmVar x y = E := by
    cases E with
    | ty T => simp [T.substTmVar_of_notMem_fvTm hx]
    | ex T => simp [T.substTmVar_of_notMem_fvTm hx]
end

mutual
  /-- Substituting a non-free type variable is the identity on shape types. -/
  theorem ShapeType.substTy_of_notMem_fvTy {S S₀ : ShapeType Var} {X : Var}
      (hX : X ∉ S.fvTy) : S.substTy X S₀ = S := by
    cases S with
    | top | bvar _ => rfl
    | fvar Y =>
      have hne : Y ≠ X := by
        intro h; subst h; exact hX (Finset.mem_singleton_self Y)
      simp [hne]
    | allTerm T E =>
      simp only [ShapeType.fvTy, Finset.mem_union, not_or] at hX
      simp [T.substTy_of_notMem_fvTy hX.1, E.substTy_of_notMem_fvTy hX.2]
    | allType S E =>
      simp only [ShapeType.fvTy, Finset.mem_union, not_or] at hX
      simp [S.substTy_of_notMem_fvTy hX.1, E.substTy_of_notMem_fvTy hX.2]
    | allCapt B E =>
      simp [E.substTy_of_notMem_fvTy hX]

  /-- Substituting a non-free type variable is the identity on capturing types. -/
  theorem CaptType.substTy_of_notMem_fvTy {T : CaptType Var} {S₀ : ShapeType Var} {X : Var}
      (hX : X ∉ T.fvTy) : T.substTy X S₀ = T := by
    cases T with
    | mk S C => simp [S.substTy_of_notMem_fvTy hX]

  /-- Substituting a non-free type variable is the identity on existential types. -/
  theorem ExistType.substTy_of_notMem_fvTy {E : ExistType Var} {S₀ : ShapeType Var} {X : Var}
      (hX : X ∉ E.fvTy) : E.substTy X S₀ = E := by
    cases E with
    | ty T => simp [T.substTy_of_notMem_fvTy hX]
    | ex T => simp [T.substTy_of_notMem_fvTy hX]
end

mutual
  /-- Substituting a non-free capture variable is the identity on shape types. -/
  theorem ShapeType.substCapt_of_notMem_fvCapt {S : ShapeType Var} {C₀ : CaptureSet Var} {c : Var}
      (hc : c ∉ S.fvCapt) : S.substCapt c C₀ = S := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp only [ShapeType.fvCapt, Finset.mem_union, not_or] at hc
      simp [T.substCapt_of_notMem_fvCapt hc.1, E.substCapt_of_notMem_fvCapt hc.2]
    | allType S E =>
      simp only [ShapeType.fvCapt, Finset.mem_union, not_or] at hc
      simp [S.substCapt_of_notMem_fvCapt hc.1, E.substCapt_of_notMem_fvCapt hc.2]
    | allCapt B E =>
      simp only [ShapeType.fvCapt, Finset.mem_union, not_or] at hc
      simp [B.substCapt_of_notMem_fvCapt hc.1, E.substCapt_of_notMem_fvCapt hc.2]

  /-- Substituting a non-free capture variable is the identity on capturing types. -/
  theorem CaptType.substCapt_of_notMem_fvCapt {T : CaptType Var} {C₀ : CaptureSet Var} {c : Var}
      (hc : c ∉ T.fvCapt) : T.substCapt c C₀ = T := by
    cases T with
    | mk S C =>
      simp only [CaptType.fvCapt, Finset.mem_union, not_or] at hc
      simp [S.substCapt_of_notMem_fvCapt hc.1, C.substCapt_of_notMem_fvCapt hc.2]

  /-- Substituting a non-free capture variable is the identity on existential types. -/
  theorem ExistType.substCapt_of_notMem_fvCapt {E : ExistType Var} {C₀ : CaptureSet Var} {c : Var}
      (hc : c ∉ E.fvCapt) : E.substCapt c C₀ = E := by
    cases E with
    | ty T => simp [T.substCapt_of_notMem_fvCapt hc]
    | ex T => simp [T.substCapt_of_notMem_fvCapt hc]
end

mutual
  /-- Term opening-substitution introduction on shape types. -/
  theorem ShapeType.substTmVar_openTmVar_intro {S : ShapeType Var} {k : ℕ} {x y : Var}
      (hx : x ∉ S.fvTm) : (S.openTmVar k x).substTmVar x y = S.openTmVar k y := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp only [ShapeType.fvTm, Finset.mem_union, not_or] at hx
      simp [T.substTmVar_openTmVar_intro hx.1, E.substTmVar_openTmVar_intro hx.2]
    | allType S E =>
      simp only [ShapeType.fvTm, Finset.mem_union, not_or] at hx
      simp [S.substTmVar_openTmVar_intro hx.1, E.substTmVar_openTmVar_intro hx.2]
    | allCapt B E =>
      simp only [ShapeType.fvTm, Finset.mem_union, not_or] at hx
      simp [B.substTmVar_openTmVar_intro hx.1, E.substTmVar_openTmVar_intro hx.2]

  /-- Term opening-substitution introduction on capturing types. -/
  theorem CaptType.substTmVar_openTmVar_intro {T : CaptType Var} {k : ℕ} {x y : Var}
      (hx : x ∉ T.fvTm) : (T.openTmVar k x).substTmVar x y = T.openTmVar k y := by
    cases T with
    | mk S C =>
      simp only [CaptType.fvTm, Finset.mem_union, not_or] at hx
      simp [S.substTmVar_openTmVar_intro hx.1, C.substTmVar_openTmVar_intro hx.2]

  /-- Term opening-substitution introduction on existential types. -/
  theorem ExistType.substTmVar_openTmVar_intro {E : ExistType Var} {k : ℕ} {x y : Var}
      (hx : x ∉ E.fvTm) : (E.openTmVar k x).substTmVar x y = E.openTmVar k y := by
    cases E with
    | ty T => simp [T.substTmVar_openTmVar_intro hx]
    | ex T => simp [T.substTmVar_openTmVar_intro hx]
end

mutual
  /-- Type opening-substitution introduction on shape types. -/
  theorem ShapeType.substTy_openTyVar_intro {S S₀ : ShapeType Var} {k : ℕ} {X : Var}
      (hX : X ∉ S.fvTy) : (S.openTyVar k X).substTy X S₀ = S.openTy k S₀ := by
    cases S with
    | top => rfl
    | bvar i =>
      by_cases h : i = k <;> simp [h]
    | fvar Y =>
      have hne : Y ≠ X := by
        intro h; subst h; exact hX (Finset.mem_singleton_self Y)
      simp [hne]
    | allTerm T E =>
      simp only [ShapeType.fvTy, Finset.mem_union, not_or] at hX
      simp [T.substTy_openTyVar_intro hX.1, E.substTy_openTyVar_intro hX.2]
    | allType S E =>
      simp only [ShapeType.fvTy, Finset.mem_union, not_or] at hX
      simp [S.substTy_openTyVar_intro hX.1, E.substTy_openTyVar_intro hX.2]
    | allCapt B E =>
      simp [E.substTy_openTyVar_intro hX]

  /-- Type opening-substitution introduction on capturing types. -/
  theorem CaptType.substTy_openTyVar_intro {T : CaptType Var} {S₀ : ShapeType Var} {k : ℕ} {X : Var}
      (hX : X ∉ T.fvTy) : (T.openTyVar k X).substTy X S₀ = T.openTy k S₀ := by
    cases T with
    | mk S C =>
      simp [S.substTy_openTyVar_intro hX]

  /-- Type opening-substitution introduction on existential types. -/
  theorem ExistType.substTy_openTyVar_intro {E : ExistType Var} {S₀ : ShapeType Var}
      {k : ℕ} {X : Var} (hX : X ∉ E.fvTy) :
      (E.openTyVar k X).substTy X S₀ = E.openTy k S₀ := by
    cases E with
    | ty T =>
      simp [T.substTy_openTyVar_intro hX]
    | ex T =>
      simp [T.substTy_openTyVar_intro hX]
end

mutual
  /-- Capture opening-substitution introduction on shape types. -/
  theorem ShapeType.substCapt_openCaptVar_intro {S : ShapeType Var} {C₀ : CaptureSet Var}
      {k : ℕ} {c : Var} (hc : c ∉ S.fvCapt) :
      (S.openCaptVar k c).substCapt c C₀ = S.openCapt k C₀ := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp only [ShapeType.fvCapt, Finset.mem_union, not_or] at hc
      simp [T.substCapt_openCaptVar_intro hc.1, E.substCapt_openCaptVar_intro hc.2]
    | allType S E =>
      simp only [ShapeType.fvCapt, Finset.mem_union, not_or] at hc
      simp [S.substCapt_openCaptVar_intro hc.1, E.substCapt_openCaptVar_intro hc.2]
    | allCapt B E =>
      simp only [ShapeType.fvCapt, Finset.mem_union, not_or] at hc
      simp [B.substCapt_openCaptVar_intro hc.1, E.substCapt_openCaptVar_intro hc.2]

  /-- Capture opening-substitution introduction on capturing types. -/
  theorem CaptType.substCapt_openCaptVar_intro {T : CaptType Var} {C₀ : CaptureSet Var}
      {k : ℕ} {c : Var} (hc : c ∉ T.fvCapt) :
      (T.openCaptVar k c).substCapt c C₀ = T.openCapt k C₀ := by
    cases T with
    | mk S C =>
      simp only [CaptType.fvCapt, Finset.mem_union, not_or] at hc
      simp [S.substCapt_openCaptVar_intro hc.1, C.substCapt_openCaptVar_intro hc.2]

  /-- Capture opening-substitution introduction on existential types. -/
  theorem ExistType.substCapt_openCaptVar_intro {E : ExistType Var} {C₀ : CaptureSet Var}
      {k : ℕ} {c : Var} (hc : c ∉ E.fvCapt) :
      (E.openCaptVar k c).substCapt c C₀ = E.openCapt k C₀ := by
    cases E with
    | ty T =>
      simp [T.substCapt_openCaptVar_intro hc]
    | ex T =>
      simp [T.substCapt_openCaptVar_intro hc]
end

mutual
  /-- Term renaming commutes with term opening on shape types. -/
  theorem ShapeType.substTmVar_openTmVar_comm (S : ShapeType Var) (k : ℕ) (x y z : Var) :
      (S.openTmVar k z).substTmVar x y =
        (S.substTmVar x y).openTmVar k (if z = x then y else z) := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [T.substTmVar_openTmVar_comm, E.substTmVar_openTmVar_comm]
    | allType S E =>
      simp [S.substTmVar_openTmVar_comm, E.substTmVar_openTmVar_comm]
    | allCapt B E =>
      simp [B.substTmVar_openTmVar_comm, E.substTmVar_openTmVar_comm]

  /-- Term renaming commutes with term opening on capturing types. -/
  theorem CaptType.substTmVar_openTmVar_comm (T : CaptType Var) (k : ℕ) (x y z : Var) :
      (T.openTmVar k z).substTmVar x y =
        (T.substTmVar x y).openTmVar k (if z = x then y else z) := by
    cases T with
    | mk S C =>
      simp [S.substTmVar_openTmVar_comm, C.substTmVar_openTmVar_comm]

  /-- Term renaming commutes with term opening on existential types. -/
  theorem ExistType.substTmVar_openTmVar_comm (E : ExistType Var) (k : ℕ) (x y z : Var) :
      (E.openTmVar k z).substTmVar x y =
        (E.substTmVar x y).openTmVar k (if z = x then y else z) := by
    cases E with
    | ty T => simp [T.substTmVar_openTmVar_comm]
    | ex T => simp [T.substTmVar_openTmVar_comm]
end

mutual
  /-- Term renaming commutes with type opening on shape types. -/
  theorem ShapeType.substTmVar_openTy_comm (S S₀ : ShapeType Var) (k : ℕ) (x y : Var) :
      (S.openTy k S₀).substTmVar x y = (S.substTmVar x y).openTy k (S₀.substTmVar x y) := by
    cases S with
    | top | fvar _ => rfl
    | bvar i => by_cases h : i = k <;> simp [h]
    | allTerm T E =>
      simp [T.substTmVar_openTy_comm, E.substTmVar_openTy_comm]
    | allType S E =>
      simp [S.substTmVar_openTy_comm, E.substTmVar_openTy_comm]
    | allCapt B E =>
      simp [E.substTmVar_openTy_comm]

  /-- Term renaming commutes with type opening on capturing types. -/
  theorem CaptType.substTmVar_openTy_comm (T : CaptType Var) (S₀ : ShapeType Var)
      (k : ℕ) (x y : Var) :
      (T.openTy k S₀).substTmVar x y = (T.substTmVar x y).openTy k (S₀.substTmVar x y) := by
    cases T with
    | mk S C => simp [S.substTmVar_openTy_comm]

  /-- Term renaming commutes with type opening on existential types. -/
  theorem ExistType.substTmVar_openTy_comm (E : ExistType Var) (S₀ : ShapeType Var)
      (k : ℕ) (x y : Var) :
      (E.openTy k S₀).substTmVar x y = (E.substTmVar x y).openTy k (S₀.substTmVar x y) := by
    cases E with
    | ty T => simp [T.substTmVar_openTy_comm]
    | ex T => simp [T.substTmVar_openTy_comm]
end

mutual
  /-- Term renaming commutes with capture opening on shape types. -/
  theorem ShapeType.substTmVar_openCapt_comm (S : ShapeType Var) (C₀ : CaptureSet Var)
      (k : ℕ) (x y : Var) :
      (S.openCapt k C₀).substTmVar x y = (S.substTmVar x y).openCapt k (C₀.substTmVar x y) := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [T.substTmVar_openCapt_comm, E.substTmVar_openCapt_comm]
    | allType S E =>
      simp [S.substTmVar_openCapt_comm, E.substTmVar_openCapt_comm]
    | allCapt B E =>
      simp [B.substTmVar_openCapt_comm, E.substTmVar_openCapt_comm]

  /-- Term renaming commutes with capture opening on capturing types. -/
  theorem CaptType.substTmVar_openCapt_comm (T : CaptType Var) (C₀ : CaptureSet Var)
      (k : ℕ) (x y : Var) :
      (T.openCapt k C₀).substTmVar x y = (T.substTmVar x y).openCapt k (C₀.substTmVar x y) := by
    cases T with
    | mk S C =>
      simp [S.substTmVar_openCapt_comm, C.substTmVar_openCapt_comm]

  /-- Term renaming commutes with capture opening on existential types. -/
  theorem ExistType.substTmVar_openCapt_comm (E : ExistType Var) (C₀ : CaptureSet Var)
      (k : ℕ) (x y : Var) :
      (E.openCapt k C₀).substTmVar x y = (E.substTmVar x y).openCapt k (C₀.substTmVar x y) := by
    cases E with
    | ty T => simp [T.substTmVar_openCapt_comm]
    | ex T => simp [T.substTmVar_openCapt_comm]
end

mutual
  /-- Type substitution with an `LC` shape type commutes with term opening. -/
  theorem ShapeType.substTy_openTmVar_comm (S : ShapeType Var) {S₀ : ShapeType Var}
      (k : ℕ) (X y : Var) (hS₀ : S₀.LC) :
      (S.openTmVar k y).substTy X S₀ = (S.substTy X S₀).openTmVar k y := by
    cases S with
    | top | bvar _ => rfl
    | fvar Y =>
      by_cases h : Y = X
      · simp only [ShapeType.openTmVar, ShapeType.substTy, h, ↓reduceIte]
        exact (ShapeType.openTmVar_of_lcAt hS₀ (Nat.zero_le k)).symm
      · simp [h]
    | allTerm T E =>
      simp [T.substTy_openTmVar_comm _ _ _ hS₀, E.substTy_openTmVar_comm _ _ _ hS₀]
    | allType S E =>
      simp [S.substTy_openTmVar_comm _ _ _ hS₀, E.substTy_openTmVar_comm _ _ _ hS₀]
    | allCapt B E =>
      simp [E.substTy_openTmVar_comm _ _ _ hS₀]

  /-- Type substitution with an `LC` shape type commutes with term opening on capturing types. -/
  theorem CaptType.substTy_openTmVar_comm (T : CaptType Var) {S₀ : ShapeType Var}
      (k : ℕ) (X y : Var) (hS₀ : S₀.LC) :
      (T.openTmVar k y).substTy X S₀ = (T.substTy X S₀).openTmVar k y := by
    cases T with
    | mk S C => simp [S.substTy_openTmVar_comm _ _ _ hS₀]

  /-- Type substitution with an `LC` shape type commutes with term opening on existential types. -/
  theorem ExistType.substTy_openTmVar_comm (E : ExistType Var) {S₀ : ShapeType Var}
      (k : ℕ) (X y : Var) (hS₀ : S₀.LC) :
      (E.openTmVar k y).substTy X S₀ = (E.substTy X S₀).openTmVar k y := by
    cases E with
    | ty T => simp [T.substTy_openTmVar_comm _ _ _ hS₀]
    | ex T => simp [T.substTy_openTmVar_comm _ _ _ hS₀]
end

mutual
  /-- Type substitution with an `LC` shape type commutes with type opening. -/
  theorem ShapeType.substTy_openTy_comm (S S' : ShapeType Var) {S₀ : ShapeType Var}
      (k : ℕ) (X : Var) (hS₀ : S₀.LC) :
      (S.openTy k S').substTy X S₀ = (S.substTy X S₀).openTy k (S'.substTy X S₀) := by
    cases S with
    | top => rfl
    | bvar i => by_cases h : i = k <;> simp [h]
    | fvar Y =>
      by_cases h : Y = X
      · simp only [ShapeType.openTy, ShapeType.substTy, h, ↓reduceIte]
        exact (ShapeType.openTy_of_lcAt hS₀ (Nat.zero_le k)).symm
      · simp [h]
    | allTerm T E =>
      simp [T.substTy_openTy_comm _ _ _ hS₀, E.substTy_openTy_comm _ _ _ hS₀]
    | allType S E =>
      simp [S.substTy_openTy_comm _ _ _ hS₀, E.substTy_openTy_comm _ _ _ hS₀]
    | allCapt B E =>
      simp [E.substTy_openTy_comm _ _ _ hS₀]

  /-- Type substitution with an `LC` shape type commutes with type opening on capturing types. -/
  theorem CaptType.substTy_openTy_comm (T : CaptType Var) {S₀ : ShapeType Var}
      (S' : ShapeType Var) (k : ℕ) (X : Var) (hS₀ : S₀.LC) :
      (T.openTy k S').substTy X S₀ = (T.substTy X S₀).openTy k (S'.substTy X S₀) := by
    cases T with
    | mk S C => simp [S.substTy_openTy_comm _ _ _ hS₀]

  /-- Type substitution with an `LC` shape type commutes with type opening on existential types. -/
  theorem ExistType.substTy_openTy_comm (E : ExistType Var) {S₀ : ShapeType Var}
      (S' : ShapeType Var) (k : ℕ) (X : Var) (hS₀ : S₀.LC) :
      (E.openTy k S').substTy X S₀ = (E.substTy X S₀).openTy k (S'.substTy X S₀) := by
    cases E with
    | ty T => simp [T.substTy_openTy_comm _ _ _ hS₀]
    | ex T => simp [T.substTy_openTy_comm _ _ _ hS₀]
end

mutual
  /-- Type substitution with an `LC` shape type commutes with capture opening. -/
  theorem ShapeType.substTy_openCapt_comm (S : ShapeType Var) {S₀ : ShapeType Var}
      (C₀ : CaptureSet Var) (k : ℕ) (X : Var) (hS₀ : S₀.LC) :
      (S.openCapt k C₀).substTy X S₀ = (S.substTy X S₀).openCapt k C₀ := by
    cases S with
    | top | bvar _ => rfl
    | fvar Y =>
      by_cases h : Y = X
      · simp only [ShapeType.openCapt, ShapeType.substTy, h, ↓reduceIte]
        exact (ShapeType.openCapt_of_lcAt hS₀ (Nat.zero_le k)).symm
      · simp [h]
    | allTerm T E =>
      simp [T.substTy_openCapt_comm _ _ _ hS₀, E.substTy_openCapt_comm _ _ _ hS₀]
    | allType S E =>
      simp [S.substTy_openCapt_comm _ _ _ hS₀, E.substTy_openCapt_comm _ _ _ hS₀]
    | allCapt B E =>
      simp [E.substTy_openCapt_comm _ _ _ hS₀]

  /-- Type substitution with an `LC` shape type commutes with capture opening on capturing types.
  -/
  theorem CaptType.substTy_openCapt_comm (T : CaptType Var) {S₀ : ShapeType Var}
      (C₀ : CaptureSet Var) (k : ℕ) (X : Var) (hS₀ : S₀.LC) :
      (T.openCapt k C₀).substTy X S₀ = (T.substTy X S₀).openCapt k C₀ := by
    cases T with
    | mk S C => simp [S.substTy_openCapt_comm _ _ _ hS₀]

  /-- Type substitution with an `LC` shape type commutes with capture opening on existential types.
  -/
  theorem ExistType.substTy_openCapt_comm (E : ExistType Var) {S₀ : ShapeType Var}
      (C₀ : CaptureSet Var) (k : ℕ) (X : Var) (hS₀ : S₀.LC) :
      (E.openCapt k C₀).substTy X S₀ = (E.substTy X S₀).openCapt k C₀ := by
    cases E with
    | ty T => simp [T.substTy_openCapt_comm _ _ _ hS₀]
    | ex T => simp [T.substTy_openCapt_comm _ _ _ hS₀]
end

mutual
  /-- Capture substitution with an `LC` capture set commutes with term opening on shape types. -/
  theorem ShapeType.substCapt_openTmVar_comm (S : ShapeType Var) {D : CaptureSet Var}
      (k : ℕ) (c y : Var) (hD : D.LC) :
      (S.openTmVar k y).substCapt c D = (S.substCapt c D).openTmVar k y := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [T.substCapt_openTmVar_comm k c y hD, E.substCapt_openTmVar_comm (k + 1) c y hD]
    | allType S E =>
      simp [S.substCapt_openTmVar_comm k c y hD, E.substCapt_openTmVar_comm k c y hD]
    | allCapt B E =>
      simp [B.substCapt_openTmVar_comm k c y hD, E.substCapt_openTmVar_comm k c y hD]

  /-- Capture substitution with an `LC` capture set commutes with term opening on capturing types.
  -/
  theorem CaptType.substCapt_openTmVar_comm (T : CaptType Var) {D : CaptureSet Var}
      (k : ℕ) (c y : Var) (hD : D.LC) :
      (T.openTmVar k y).substCapt c D = (T.substCapt c D).openTmVar k y := by
    cases T with
    | mk S C =>
      simp [S.substCapt_openTmVar_comm k c y hD, C.substCapt_openTmVar_comm k c y hD]

  /-- Capture substitution with an `LC` capture set commutes with term opening on existential
  types. -/
  theorem ExistType.substCapt_openTmVar_comm (E : ExistType Var) {D : CaptureSet Var}
      (k : ℕ) (c y : Var) (hD : D.LC) :
      (E.openTmVar k y).substCapt c D = (E.substCapt c D).openTmVar k y := by
    cases E with
    | ty T => simp [T.substCapt_openTmVar_comm k c y hD]
    | ex T => simp [T.substCapt_openTmVar_comm k c y hD]
end

mutual
  /-- Capture substitution commutes with type opening on shape types. -/
  theorem ShapeType.substCapt_openTy_comm (S S₀ : ShapeType Var)
      (k : ℕ) (c : Var) (D : CaptureSet Var) :
      (S.openTy k S₀).substCapt c D = (S.substCapt c D).openTy k (S₀.substCapt c D) := by
    cases S with
    | top | fvar _ => rfl
    | bvar i => by_cases h : i = k <;> simp [h]
    | allTerm T E =>
      simp [T.substCapt_openTy_comm, E.substCapt_openTy_comm]
    | allType S E =>
      simp [S.substCapt_openTy_comm, E.substCapt_openTy_comm]
    | allCapt B E =>
      simp [E.substCapt_openTy_comm]

  /-- Capture substitution commutes with type opening on capturing types. -/
  theorem CaptType.substCapt_openTy_comm (T : CaptType Var) (S₀ : ShapeType Var)
      (k : ℕ) (c : Var) (D : CaptureSet Var) :
      (T.openTy k S₀).substCapt c D = (T.substCapt c D).openTy k (S₀.substCapt c D) := by
    cases T with
    | mk S C => simp [S.substCapt_openTy_comm]

  /-- Capture substitution commutes with type opening on existential types. -/
  theorem ExistType.substCapt_openTy_comm (E : ExistType Var) (S₀ : ShapeType Var)
      (k : ℕ) (c : Var) (D : CaptureSet Var) :
      (E.openTy k S₀).substCapt c D = (E.substCapt c D).openTy k (S₀.substCapt c D) := by
    cases E with
    | ty T => simp [T.substCapt_openTy_comm]
    | ex T => simp [T.substCapt_openTy_comm]
end

mutual
  /-- Capture substitution with an `LC` capture set commutes with capture opening on shape types.
  -/
  theorem ShapeType.substCapt_openCapt_comm (S : ShapeType Var) {D : CaptureSet Var}
      (C' : CaptureSet Var) (k : ℕ) (c : Var) (hD : D.LC) :
      (S.openCapt k C').substCapt c D = (S.substCapt c D).openCapt k (C'.substCapt c D) := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [T.substCapt_openCapt_comm C' k c hD, E.substCapt_openCapt_comm C' k c hD]
    | allType S E =>
      simp [S.substCapt_openCapt_comm C' k c hD, E.substCapt_openCapt_comm C' k c hD]
    | allCapt B E =>
      simp [B.substCapt_openCapt_comm C' k c hD, E.substCapt_openCapt_comm C' (k + 1) c hD]

  /-- Capture substitution with an `LC` capture set commutes with capture opening on capturing
  types. -/
  theorem CaptType.substCapt_openCapt_comm (T : CaptType Var) {D : CaptureSet Var}
      (C' : CaptureSet Var) (k : ℕ) (c : Var) (hD : D.LC) :
      (T.openCapt k C').substCapt c D = (T.substCapt c D).openCapt k (C'.substCapt c D) := by
    cases T with
    | mk S C =>
      simp [S.substCapt_openCapt_comm C' k c hD, C.substCapt_openCapt_comm C' k c hD]

  /-- Capture substitution with an `LC` capture set commutes with capture opening on existential
  types. -/
  theorem ExistType.substCapt_openCapt_comm (E : ExistType Var) {D : CaptureSet Var}
      (C' : CaptureSet Var) (k : ℕ) (c : Var) (hD : D.LC) :
      (E.openCapt k C').substCapt c D = (E.substCapt c D).openCapt k (C'.substCapt c D) := by
    cases E with
    | ty T => simp [T.substCapt_openCapt_comm C' k c hD]
    | ex T =>
      simp [T.substCapt_openCapt_comm C' (k + 1) c hD]
end

mutual
  /-- Term opening decrements term local-closure depth on shape types. -/
  theorem ShapeType.openTmVar_lcAt {S : ShapeType Var} {kt ky kc : ℕ} {y : Var}
      (hlc : S.LCAt (kt + 1) ky kc) : (S.openTmVar kt y).LCAt kt ky kc := by
    cases S with
    | top | bvar _ | fvar _ => exact hlc
    | allTerm T E => exact ⟨T.openTmVar_lcAt hlc.1, E.openTmVar_lcAt hlc.2⟩
    | allType S E => exact ⟨S.openTmVar_lcAt hlc.1, E.openTmVar_lcAt hlc.2⟩
    | allCapt B E => exact ⟨B.openTmVar_lcAt hlc.1, E.openTmVar_lcAt hlc.2⟩

  /-- Term opening decrements term local-closure depth on capturing types. -/
  theorem CaptType.openTmVar_lcAt {T : CaptType Var} {kt ky kc : ℕ} {y : Var}
      (hlc : T.LCAt (kt + 1) ky kc) : (T.openTmVar kt y).LCAt kt ky kc := by
    cases T with
    | mk S C => exact ⟨S.openTmVar_lcAt hlc.1, C.openTmVar_lcAt hlc.2⟩

  /-- Term opening decrements term local-closure depth on existential types. -/
  theorem ExistType.openTmVar_lcAt {E : ExistType Var} {kt ky kc : ℕ} {y : Var}
      (hlc : E.LCAt (kt + 1) ky kc) : (E.openTmVar kt y).LCAt kt ky kc := by
    cases E with
    | ty T => exact T.openTmVar_lcAt hlc
    | ex T => exact T.openTmVar_lcAt hlc
end

mutual
  /-- Inverse local-closure step for `ShapeType.openTmVar`. -/
  theorem ShapeType.lcAt_of_openTmVar {S : ShapeType Var} {kt ky kc : ℕ} {y : Var}
      (hlc : (S.openTmVar kt y).LCAt kt ky kc) : S.LCAt (kt + 1) ky kc := by
    cases S with
    | top | bvar _ | fvar _ => exact hlc
    | allTerm T E => exact ⟨T.lcAt_of_openTmVar hlc.1, E.lcAt_of_openTmVar hlc.2⟩
    | allType S E => exact ⟨S.lcAt_of_openTmVar hlc.1, E.lcAt_of_openTmVar hlc.2⟩
    | allCapt B E => exact ⟨B.lcAt_of_openTmVar hlc.1, E.lcAt_of_openTmVar hlc.2⟩

  /-- Inverse local-closure step for `CaptType.openTmVar`. -/
  theorem CaptType.lcAt_of_openTmVar {T : CaptType Var} {kt ky kc : ℕ} {y : Var}
      (hlc : (T.openTmVar kt y).LCAt kt ky kc) : T.LCAt (kt + 1) ky kc := by
    cases T with
    | mk S C => exact ⟨S.lcAt_of_openTmVar hlc.1, C.lcAt_of_openTmVar hlc.2⟩

  /-- Inverse local-closure step for `ExistType.openTmVar`. -/
  theorem ExistType.lcAt_of_openTmVar {E : ExistType Var} {kt ky kc : ℕ} {y : Var}
      (hlc : (E.openTmVar kt y).LCAt kt ky kc) : E.LCAt (kt + 1) ky kc := by
    cases E with
    | ty T => exact T.lcAt_of_openTmVar hlc
    | ex T => exact T.lcAt_of_openTmVar hlc
end

mutual
  /-- Capture opening decrements capture local-closure depth on shape types. -/
  theorem ShapeType.openCapt_lcAt {S : ShapeType Var} {C₀ : CaptureSet Var} {kt ky kc : ℕ}
      (hlc : S.LCAt kt ky (kc + 1)) (hC₀ : C₀.LC) : (S.openCapt kc C₀).LCAt kt ky kc := by
    cases S with
    | top | bvar _ | fvar _ => exact hlc
    | allTerm T E => exact ⟨T.openCapt_lcAt hlc.1 hC₀, E.openCapt_lcAt hlc.2 hC₀⟩
    | allType S E => exact ⟨S.openCapt_lcAt hlc.1 hC₀, E.openCapt_lcAt hlc.2 hC₀⟩
    | allCapt B E => exact ⟨B.openCapt_lcAt hlc.1 hC₀, E.openCapt_lcAt hlc.2 hC₀⟩

  /-- Capture opening decrements capture local-closure depth on capturing types. -/
  theorem CaptType.openCapt_lcAt {T : CaptType Var} {C₀ : CaptureSet Var} {kt ky kc : ℕ}
      (hlc : T.LCAt kt ky (kc + 1)) (hC₀ : C₀.LC) : (T.openCapt kc C₀).LCAt kt ky kc := by
    cases T with
    | mk S C => exact ⟨S.openCapt_lcAt hlc.1 hC₀, C.openCapt_lcAt hlc.2 hC₀⟩

  /-- Capture opening decrements capture local-closure depth on existential types. -/
  theorem ExistType.openCapt_lcAt {E : ExistType Var} {C₀ : CaptureSet Var} {kt ky kc : ℕ}
      (hlc : E.LCAt kt ky (kc + 1)) (hC₀ : C₀.LC) : (E.openCapt kc C₀).LCAt kt ky kc := by
    cases E with
    | ty T => exact T.openCapt_lcAt hlc hC₀
    | ex T => exact T.openCapt_lcAt hlc hC₀
end

mutual
  /-- Inverse local-closure step for `ShapeType.openCaptVar`. -/
  theorem ShapeType.lcAt_of_openCaptVar {S : ShapeType Var} {kt ky kc : ℕ} {c : Var}
      (hlc : (S.openCaptVar kc c).LCAt kt ky kc) : S.LCAt kt ky (kc + 1) := by
    cases S with
    | top | bvar _ | fvar _ => exact hlc
    | allTerm T E => exact ⟨T.lcAt_of_openCaptVar hlc.1, E.lcAt_of_openCaptVar hlc.2⟩
    | allType S E => exact ⟨S.lcAt_of_openCaptVar hlc.1, E.lcAt_of_openCaptVar hlc.2⟩
    | allCapt B E => exact ⟨B.lcAt_of_openCaptVar hlc.1, E.lcAt_of_openCaptVar hlc.2⟩

  /-- Inverse local-closure step for `CaptType.openCaptVar`. -/
  theorem CaptType.lcAt_of_openCaptVar {T : CaptType Var} {kt ky kc : ℕ} {c : Var}
      (hlc : (T.openCaptVar kc c).LCAt kt ky kc) : T.LCAt kt ky (kc + 1) := by
    cases T with
    | mk S C => exact ⟨S.lcAt_of_openCaptVar hlc.1, C.lcAt_of_openCaptVar hlc.2⟩

  /-- Inverse local-closure step for `ExistType.openCaptVar`. -/
  theorem ExistType.lcAt_of_openCaptVar {E : ExistType Var} {kt ky kc : ℕ} {c : Var}
      (hlc : (E.openCaptVar kc c).LCAt kt ky kc) : E.LCAt kt ky (kc + 1) := by
    cases E with
    | ty T => exact T.lcAt_of_openCaptVar hlc
    | ex T => exact T.lcAt_of_openCaptVar hlc
end

mutual
  /-- Term renaming preserves `ShapeType.LCAt`. -/
  theorem ShapeType.substTmVar_lcAt {S : ShapeType Var} {kt ky kc : ℕ} {x y : Var}
      (hlc : S.LCAt kt ky kc) : (S.substTmVar x y).LCAt kt ky kc := by
    cases S with
    | top | bvar _ | fvar _ => exact hlc
    | allTerm T E => exact ⟨T.substTmVar_lcAt hlc.1, E.substTmVar_lcAt hlc.2⟩
    | allType S E => exact ⟨S.substTmVar_lcAt hlc.1, E.substTmVar_lcAt hlc.2⟩
    | allCapt B E => exact ⟨B.substTmVar_lcAt hlc.1, E.substTmVar_lcAt hlc.2⟩

  /-- Term renaming preserves `CaptType.LCAt`. -/
  theorem CaptType.substTmVar_lcAt {T : CaptType Var} {kt ky kc : ℕ} {x y : Var}
      (hlc : T.LCAt kt ky kc) : (T.substTmVar x y).LCAt kt ky kc := by
    cases T with
    | mk S C => exact ⟨S.substTmVar_lcAt hlc.1, C.substTmVar_lcAt hlc.2⟩

  /-- Term renaming preserves `ExistType.LCAt`. -/
  theorem ExistType.substTmVar_lcAt {E : ExistType Var} {kt ky kc : ℕ} {x y : Var}
      (hlc : E.LCAt kt ky kc) : (E.substTmVar x y).LCAt kt ky kc := by
    cases E with
    | ty T => exact T.substTmVar_lcAt hlc
    | ex T => exact T.substTmVar_lcAt hlc
end

mutual
  /-- Type substitution with an `LC` shape type preserves `ShapeType.LCAt`. -/
  theorem ShapeType.substTy_lcAt {S S₀ : ShapeType Var} {kt ky kc : ℕ} {X : Var}
      (hlc : S.LCAt kt ky kc) (hS₀ : S₀.LC) : (S.substTy X S₀).LCAt kt ky kc := by
    cases S with
    | top | bvar _ => exact hlc
    | fvar Y =>
      by_cases h : Y = X
      · simp only [ShapeType.substTy, h, ↓reduceIte]
        exact ShapeType.lcAt_mono (Nat.zero_le kt) (Nat.zero_le ky) (Nat.zero_le kc) hS₀
      · simp [h]
    | allTerm T E => exact ⟨T.substTy_lcAt hlc.1 hS₀, E.substTy_lcAt hlc.2 hS₀⟩
    | allType S E => exact ⟨S.substTy_lcAt hlc.1 hS₀, E.substTy_lcAt hlc.2 hS₀⟩
    | allCapt B E => exact ⟨hlc.1, E.substTy_lcAt hlc.2 hS₀⟩

  /-- Type substitution with an `LC` shape type preserves `CaptType.LCAt`. -/
  theorem CaptType.substTy_lcAt {T : CaptType Var} {S₀ : ShapeType Var} {kt ky kc : ℕ} {X : Var}
      (hlc : T.LCAt kt ky kc) (hS₀ : S₀.LC) : (T.substTy X S₀).LCAt kt ky kc := by
    cases T with
    | mk S C => exact ⟨S.substTy_lcAt hlc.1 hS₀, hlc.2⟩

  /-- Type substitution with an `LC` shape type preserves `ExistType.LCAt`. -/
  theorem ExistType.substTy_lcAt {E : ExistType Var} {S₀ : ShapeType Var} {kt ky kc : ℕ} {X : Var}
      (hlc : E.LCAt kt ky kc) (hS₀ : S₀.LC) : (E.substTy X S₀).LCAt kt ky kc := by
    cases E with
    | ty T => exact T.substTy_lcAt hlc hS₀
    | ex T => exact T.substTy_lcAt hlc hS₀
end

mutual
  /-- Capture substitution with an `LC` capture set preserves `ShapeType.LCAt`. -/
  theorem ShapeType.substCapt_lcAt {S : ShapeType Var} {D : CaptureSet Var} {kt ky kc : ℕ} {c : Var}
      (hlc : S.LCAt kt ky kc) (hD : D.LC) : (S.substCapt c D).LCAt kt ky kc := by
    cases S with
    | top | bvar _ | fvar _ => exact hlc
    | allTerm T E => exact ⟨T.substCapt_lcAt hlc.1 hD, E.substCapt_lcAt hlc.2 hD⟩
    | allType S E => exact ⟨S.substCapt_lcAt hlc.1 hD, E.substCapt_lcAt hlc.2 hD⟩
    | allCapt B E => exact ⟨B.substCapt_lcAt hlc.1 hD, E.substCapt_lcAt hlc.2 hD⟩

  /-- Capture substitution with an `LC` capture set preserves `CaptType.LCAt`. -/
  theorem CaptType.substCapt_lcAt {T : CaptType Var} {D : CaptureSet Var} {kt ky kc : ℕ} {c : Var}
      (hlc : T.LCAt kt ky kc) (hD : D.LC) : (T.substCapt c D).LCAt kt ky kc := by
    cases T with
    | mk S C => exact ⟨S.substCapt_lcAt hlc.1 hD, C.substCapt_lcAt hlc.2 hD⟩

  /-- Capture substitution with an `LC` capture set preserves `ExistType.LCAt`. -/
  theorem ExistType.substCapt_lcAt {E : ExistType Var} {D : CaptureSet Var} {kt ky kc : ℕ} {c : Var}
      (hlc : E.LCAt kt ky kc) (hD : D.LC) : (E.substCapt c D).LCAt kt ky kc := by
    cases E with
    | ty T => exact T.substCapt_lcAt hlc hD
    | ex T => exact T.substCapt_lcAt hlc hD
end

end TypeLemmas

/-! ### Term Opening, Substitution, and Local-Closure Lemmas -/

namespace Term

/-- Type opening decrements type local-closure depth on terms. -/
theorem openTy_lcAt {t : Term Var} {S₀ : ShapeType Var} {kt ky kc : ℕ}
    (hlc : t.LCAt kt (ky + 1) kc) (hS₀ : S₀.LC) : (t.openTy ky S₀).LCAt kt ky kc := by
  induction t generalizing kt ky kc with
  | var _ | pack _ _ | app _ _ | capp _ _ => exact hlc
  | abs T t ih => exact ⟨T.openTy_lcAt hlc.1 hS₀, ih hlc.2⟩
  | tabs S t ih => exact ⟨S.openTy_lcAt hlc.1 hS₀, ih hlc.2⟩
  | cabs B t ih => exact ⟨hlc.1, ih hlc.2⟩
  | tapp x S => exact ⟨hlc.1, S.openTy_lcAt hlc.2 hS₀⟩
  | letin t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩
  | unpack t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩

/-- Inverse local-closure step for `Term.openTyVar`. -/
theorem lcAt_of_openTyVar {t : Term Var} {kt ky kc : ℕ} {X : Var}
    (hlc : (t.openTyVar ky X).LCAt kt ky kc) : t.LCAt kt (ky + 1) kc := by
  induction t generalizing kt ky kc with
  | var _ | pack _ _ | app _ _ | capp _ _ => exact hlc
  | abs T t ih => exact ⟨T.lcAt_of_openTyVar hlc.1, ih hlc.2⟩
  | tabs S t ih => exact ⟨S.lcAt_of_openTyVar hlc.1, ih hlc.2⟩
  | cabs B t ih => exact ⟨hlc.1, ih hlc.2⟩
  | tapp x S => exact ⟨hlc.1, S.lcAt_of_openTyVar hlc.2⟩
  | letin t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩
  | unpack t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩

/-- Type opening does not change `Term.IsVal`. -/
theorem isVal_openTy {v : Term Var} (hv : v.IsVal) (k : ℕ) (S₀ : ShapeType Var) :
    (v.openTy k S₀).IsVal := by
  cases hv <;> constructor

variable [DecidableEq Var]

/-- Term opening-substitution introduction on terms. -/
theorem substTmVar_openTmVar_intro {t : Term Var} {k : ℕ} {x y : Var}
    (hx : x ∉ t.fvTm) : (t.openTmVar k x).substTmVar x y = t.openTmVar k y := by
  induction t generalizing k with
  | var z =>
    simp [TmVar.substTmVar_openTmVar_intro hx]
  | abs T t ih =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [T.substTmVar_openTmVar_intro hx.1, ih hx.2]
  | tabs S t ih =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [S.substTmVar_openTmVar_intro hx.1, ih hx.2]
  | cabs B t ih =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [B.substTmVar_openTmVar_intro hx.1, ih hx.2]
  | pack C z =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [C.substTmVar_openTmVar_intro hx.1, TmVar.substTmVar_openTmVar_intro hx.2]
  | app z w =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [TmVar.substTmVar_openTmVar_intro hx.1, TmVar.substTmVar_openTmVar_intro hx.2]
  | tapp z S =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [TmVar.substTmVar_openTmVar_intro hx.1, S.substTmVar_openTmVar_intro hx.2]
  | capp z C =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [TmVar.substTmVar_openTmVar_intro hx.1, C.substTmVar_openTmVar_intro hx.2]
  | letin t u iht ihu =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [iht hx.1, ihu hx.2]
  | unpack t u iht ihu =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [iht hx.1, ihu hx.2]

/-- Type opening-substitution introduction on terms. -/
theorem substTy_openTyVar_intro {t : Term Var} {S₀ : ShapeType Var} {k : ℕ} {X : Var}
    (hX : X ∉ t.fvTy) : (t.openTyVar k X).substTy X S₀ = t.openTy k S₀ := by
  induction t generalizing k with
  | var _ | pack _ _ | app _ _ | capp _ _ => rfl
  | abs T t ih =>
    have hX := not_or.mp (mt Finset.mem_union.mpr hX)
    simp [T.substTy_openTyVar_intro hX.1, ih hX.2]
  | tabs S t ih =>
    have hX := not_or.mp (mt Finset.mem_union.mpr hX)
    simp [S.substTy_openTyVar_intro hX.1, ih hX.2]
  | cabs B t ih =>
    simp [ih hX]
  | tapp z S =>
    simp [S.substTy_openTyVar_intro hX]
  | letin t u iht ihu =>
    have hX := not_or.mp (mt Finset.mem_union.mpr hX)
    simp [iht hX.1, ihu hX.2]
  | unpack t u iht ihu =>
    have hX := not_or.mp (mt Finset.mem_union.mpr hX)
    simp [iht hX.1, ihu hX.2]

/-- Capture opening-substitution introduction on terms. -/
theorem substCapt_openCaptVar_intro {t : Term Var} {C₀ : CaptureSet Var} {k : ℕ} {c : Var}
    (hc : c ∉ t.fvCapt) : (t.openCaptVar k c).substCapt c C₀ = t.openCapt k C₀ := by
  induction t generalizing k with
  | var _ | app _ _ => rfl
  | abs T t ih =>
    have hc := not_or.mp (mt Finset.mem_union.mpr hc)
    simp [T.substCapt_openCaptVar_intro hc.1, ih hc.2]
  | tabs S t ih =>
    have hc := not_or.mp (mt Finset.mem_union.mpr hc)
    simp [S.substCapt_openCaptVar_intro hc.1, ih hc.2]
  | cabs B t ih =>
    have hc := not_or.mp (mt Finset.mem_union.mpr hc)
    simp [B.substCapt_openCaptVar_intro hc.1, ih hc.2]
  | pack C z =>
    simp [C.substCapt_openCaptVar_intro hc]
  | tapp z S =>
    simp [S.substCapt_openCaptVar_intro hc]
  | capp z C =>
    simp [C.substCapt_openCaptVar_intro hc]
  | letin t u iht ihu =>
    have hc := not_or.mp (mt Finset.mem_union.mpr hc)
    simp [iht hc.1, ihu hc.2]
  | unpack t u iht ihu =>
    have hc := not_or.mp (mt Finset.mem_union.mpr hc)
    simp [iht hc.1, ihu hc.2]

/-- Term renaming commutes with term opening on terms. -/
theorem substTmVar_openTmVar_comm (t : Term Var) (k : ℕ) (x y z : Var) :
    (t.openTmVar k z).substTmVar x y =
      (t.substTmVar x y).openTmVar k (if z = x then y else z) := by
  induction t generalizing k with
  | var w => simp [TmVar.substTmVar_openTmVar_comm]
  | abs T t ih => simp [T.substTmVar_openTmVar_comm, ih]
  | tabs S t ih => simp [S.substTmVar_openTmVar_comm, ih]
  | cabs B t ih => simp [B.substTmVar_openTmVar_comm, ih]
  | pack C w =>
    simp [C.substTmVar_openTmVar_comm, TmVar.substTmVar_openTmVar_comm]
  | app w₁ w₂ => simp [TmVar.substTmVar_openTmVar_comm]
  | tapp w S =>
    simp [TmVar.substTmVar_openTmVar_comm, S.substTmVar_openTmVar_comm]
  | capp w C =>
    simp [TmVar.substTmVar_openTmVar_comm, C.substTmVar_openTmVar_comm]
  | letin t u iht ihu => simp [iht, ihu]
  | unpack t u iht ihu => simp [iht, ihu]

/-- Term renaming commutes with type opening on terms. -/
theorem substTmVar_openTy_comm (t : Term Var) (S₀ : ShapeType Var) (k : ℕ) (x y : Var) :
    (t.openTy k S₀).substTmVar x y = (t.substTmVar x y).openTy k (S₀.substTmVar x y) := by
  induction t generalizing k with
  | var _ | pack _ _ | app _ _ | capp _ _ => rfl
  | abs T t ih => simp [T.substTmVar_openTy_comm, ih]
  | tabs S t ih => simp [S.substTmVar_openTy_comm, ih]
  | cabs B t ih => simp [ih]
  | tapp w S => simp [S.substTmVar_openTy_comm]
  | letin t u iht ihu => simp [iht, ihu]
  | unpack t u iht ihu => simp [iht, ihu]

/-- Term renaming commutes with capture opening on terms. -/
theorem substTmVar_openCapt_comm (t : Term Var) (C₀ : CaptureSet Var) (k : ℕ) (x y : Var) :
    (t.openCapt k C₀).substTmVar x y = (t.substTmVar x y).openCapt k (C₀.substTmVar x y) := by
  induction t generalizing k with
  | var _ | app _ _ => rfl
  | abs T t ih => simp [T.substTmVar_openCapt_comm, ih]
  | tabs S t ih => simp [S.substTmVar_openCapt_comm, ih]
  | cabs B t ih => simp [B.substTmVar_openCapt_comm, ih]
  | pack C w => simp [C.substTmVar_openCapt_comm]
  | tapp w S => simp [S.substTmVar_openCapt_comm]
  | capp w C => simp [C.substTmVar_openCapt_comm]
  | letin t u iht ihu => simp [iht, ihu]
  | unpack t u iht ihu => simp [iht, ihu]

/-- Type substitution with an `LC` shape type commutes with term opening on terms. -/
theorem substTy_openTmVar_comm (t : Term Var) {S₀ : ShapeType Var}
    (k : ℕ) (X y : Var) (hS₀ : S₀.LC) :
    (t.openTmVar k y).substTy X S₀ = (t.substTy X S₀).openTmVar k y := by
  induction t generalizing k with
  | var _ | pack _ _ | app _ _ | capp _ _ => rfl
  | abs T t ih => simp [T.substTy_openTmVar_comm k X y hS₀, ih]
  | tabs S t ih => simp [S.substTy_openTmVar_comm k X y hS₀, ih]
  | cabs B t ih => simp [ih]
  | tapp w S => simp [S.substTy_openTmVar_comm k X y hS₀]
  | letin t u iht ihu => simp [iht, ihu]
  | unpack t u iht ihu => simp [iht, ihu]

/-- Type substitution with an `LC` shape type commutes with type opening on terms. -/
theorem substTy_openTy_comm (t : Term Var) {S₀ : ShapeType Var} (S' : ShapeType Var)
    (k : ℕ) (X : Var) (hS₀ : S₀.LC) :
    (t.openTy k S').substTy X S₀ = (t.substTy X S₀).openTy k (S'.substTy X S₀) := by
  induction t generalizing k with
  | var _ | pack _ _ | app _ _ | capp _ _ => rfl
  | abs T t ih => simp [T.substTy_openTy_comm S' k X hS₀, ih]
  | tabs S t ih => simp [S.substTy_openTy_comm S' k X hS₀, ih]
  | cabs B t ih => simp [ih]
  | tapp w S => simp [S.substTy_openTy_comm S' k X hS₀]
  | letin t u iht ihu => simp [iht, ihu]
  | unpack t u iht ihu => simp [iht, ihu]

/-- Type substitution with an `LC` shape type commutes with capture opening on terms. -/
theorem substTy_openCapt_comm (t : Term Var) {S₀ : ShapeType Var} (C₀ : CaptureSet Var)
    (k : ℕ) (X : Var) (hS₀ : S₀.LC) :
    (t.openCapt k C₀).substTy X S₀ = (t.substTy X S₀).openCapt k C₀ := by
  induction t generalizing k with
  | var _ | pack _ _ | app _ _ | capp _ _ => rfl
  | abs T t ih => simp [T.substTy_openCapt_comm C₀ k X hS₀, ih]
  | tabs S t ih => simp [S.substTy_openCapt_comm C₀ k X hS₀, ih]
  | cabs B t ih => simp [ih]
  | tapp w S => simp [S.substTy_openCapt_comm C₀ k X hS₀]
  | letin t u iht ihu => simp [iht, ihu]
  | unpack t u iht ihu => simp [iht, ihu]

/-- Capture substitution with an `LC` capture set commutes with term opening on terms. -/
theorem substCapt_openTmVar_comm (t : Term Var) {D : CaptureSet Var}
    (k : ℕ) (c y : Var) (hD : D.LC) :
    (t.openTmVar k y).substCapt c D = (t.substCapt c D).openTmVar k y := by
  induction t generalizing k with
  | var _ | app _ _ => rfl
  | abs T t ih => simp [T.substCapt_openTmVar_comm k c y hD, ih]
  | tabs S t ih => simp [S.substCapt_openTmVar_comm k c y hD, ih]
  | cabs B t ih => simp [B.substCapt_openTmVar_comm k c y hD, ih]
  | pack C w => simp [C.substCapt_openTmVar_comm k c y hD]
  | tapp w S => simp [S.substCapt_openTmVar_comm k c y hD]
  | capp w C => simp [C.substCapt_openTmVar_comm k c y hD]
  | letin t u iht ihu => simp [iht, ihu]
  | unpack t u iht ihu => simp [iht, ihu]

/-- Capture substitution commutes with type opening on terms. -/
theorem substCapt_openTy_comm (t : Term Var) (S₀ : ShapeType Var)
    (k : ℕ) (c : Var) (D : CaptureSet Var) :
    (t.openTy k S₀).substCapt c D = (t.substCapt c D).openTy k (S₀.substCapt c D) := by
  induction t generalizing k with
  | var _ | pack _ _ | app _ _ | capp _ _ => rfl
  | abs T t ih => simp [T.substCapt_openTy_comm, ih]
  | tabs S t ih => simp [S.substCapt_openTy_comm, ih]
  | cabs B t ih => simp [ih]
  | tapp w S => simp [S.substCapt_openTy_comm]
  | letin t u iht ihu => simp [iht, ihu]
  | unpack t u iht ihu => simp [iht, ihu]

/-- Capture substitution with an `LC` capture set commutes with capture opening on terms. -/
theorem substCapt_openCapt_comm (t : Term Var) {D : CaptureSet Var} (C' : CaptureSet Var)
    (k : ℕ) (c : Var) (hD : D.LC) :
    (t.openCapt k C').substCapt c D = (t.substCapt c D).openCapt k (C'.substCapt c D) := by
  induction t generalizing k with
  | var _ | app _ _ => rfl
  | abs T t ih => simp [T.substCapt_openCapt_comm C' k c hD, ih]
  | tabs S t ih => simp [S.substCapt_openCapt_comm C' k c hD, ih]
  | cabs B t ih => simp [B.substCapt_openCapt_comm C' k c hD, ih]
  | pack C w => simp [C.substCapt_openCapt_comm C' k c hD]
  | tapp w S => simp [S.substCapt_openCapt_comm C' k c hD]
  | capp w C => simp [C.substCapt_openCapt_comm C' k c hD]
  | letin t u iht ihu => simp [iht, ihu]
  | unpack t u iht ihu => simp [iht, ihu]

/-- Term opening decrements term local-closure depth on terms. -/
theorem openTmVar_lcAt {t : Term Var} {kt ky kc : ℕ} {y : Var}
    (hlc : t.LCAt (kt + 1) ky kc) : (t.openTmVar kt y).LCAt kt ky kc := by
  induction t generalizing kt ky kc with
  | var x => exact x.openTmVar_lcAt hlc
  | abs T t ih => exact ⟨T.openTmVar_lcAt hlc.1, ih hlc.2⟩
  | tabs S t ih => exact ⟨S.openTmVar_lcAt hlc.1, ih hlc.2⟩
  | cabs B t ih => exact ⟨B.openTmVar_lcAt hlc.1, ih hlc.2⟩
  | pack C x => exact ⟨C.openTmVar_lcAt hlc.1, x.openTmVar_lcAt hlc.2⟩
  | app x z => exact ⟨x.openTmVar_lcAt hlc.1, z.openTmVar_lcAt hlc.2⟩
  | tapp x S => exact ⟨x.openTmVar_lcAt hlc.1, S.openTmVar_lcAt hlc.2⟩
  | capp x C => exact ⟨x.openTmVar_lcAt hlc.1, C.openTmVar_lcAt hlc.2⟩
  | letin t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩
  | unpack t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩

/-- Inverse local-closure step for `Term.openTmVar`. -/
theorem lcAt_of_openTmVar {t : Term Var} {kt ky kc : ℕ} {y : Var}
    (hlc : (t.openTmVar kt y).LCAt kt ky kc) : t.LCAt (kt + 1) ky kc := by
  induction t generalizing kt ky kc with
  | var x => exact x.lcAt_of_openTmVar hlc
  | abs T t ih => exact ⟨T.lcAt_of_openTmVar hlc.1, ih hlc.2⟩
  | tabs S t ih => exact ⟨S.lcAt_of_openTmVar hlc.1, ih hlc.2⟩
  | cabs B t ih => exact ⟨B.lcAt_of_openTmVar hlc.1, ih hlc.2⟩
  | pack C x => exact ⟨C.lcAt_of_openTmVar hlc.1, x.lcAt_of_openTmVar hlc.2⟩
  | app x z => exact ⟨x.lcAt_of_openTmVar hlc.1, z.lcAt_of_openTmVar hlc.2⟩
  | tapp x S => exact ⟨x.lcAt_of_openTmVar hlc.1, S.lcAt_of_openTmVar hlc.2⟩
  | capp x C => exact ⟨x.lcAt_of_openTmVar hlc.1, C.lcAt_of_openTmVar hlc.2⟩
  | letin t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩
  | unpack t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩

/-- Capture opening decrements capture local-closure depth on terms. -/
theorem openCapt_lcAt {t : Term Var} {C₀ : CaptureSet Var} {kt ky kc : ℕ}
    (hlc : t.LCAt kt ky (kc + 1)) (hC₀ : C₀.LC) : (t.openCapt kc C₀).LCAt kt ky kc := by
  induction t generalizing kt ky kc with
  | var _ | app _ _ => exact hlc
  | abs T t ih => exact ⟨T.openCapt_lcAt hlc.1 hC₀, ih hlc.2⟩
  | tabs S t ih => exact ⟨S.openCapt_lcAt hlc.1 hC₀, ih hlc.2⟩
  | cabs B t ih => exact ⟨B.openCapt_lcAt hlc.1 hC₀, ih hlc.2⟩
  | pack C x => exact ⟨C.openCapt_lcAt hlc.1 hC₀, hlc.2⟩
  | tapp x S => exact ⟨hlc.1, S.openCapt_lcAt hlc.2 hC₀⟩
  | capp x C => exact ⟨hlc.1, C.openCapt_lcAt hlc.2 hC₀⟩
  | letin t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩
  | unpack t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩

/-- Inverse local-closure step for `Term.openCaptVar`. -/
theorem lcAt_of_openCaptVar {t : Term Var} {kt ky kc : ℕ} {c : Var}
    (hlc : (t.openCaptVar kc c).LCAt kt ky kc) : t.LCAt kt ky (kc + 1) := by
  induction t generalizing kt ky kc with
  | var _ | app _ _ => exact hlc
  | abs T t ih => exact ⟨T.lcAt_of_openCaptVar hlc.1, ih hlc.2⟩
  | tabs S t ih => exact ⟨S.lcAt_of_openCaptVar hlc.1, ih hlc.2⟩
  | cabs B t ih => exact ⟨B.lcAt_of_openCaptVar hlc.1, ih hlc.2⟩
  | pack C x => exact ⟨C.lcAt_of_openCaptVar hlc.1, hlc.2⟩
  | tapp x S => exact ⟨hlc.1, S.lcAt_of_openCaptVar hlc.2⟩
  | capp x C => exact ⟨hlc.1, C.lcAt_of_openCaptVar hlc.2⟩
  | letin t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩
  | unpack t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩

/-- Term opening does not change `Term.IsVal`. -/
theorem isVal_openTmVar {v : Term Var} (hv : v.IsVal) (k : ℕ) (y : Var) :
    (v.openTmVar k y).IsVal := by
  cases hv <;> constructor

/-- Capture opening does not change `Term.IsVal`. -/
theorem isVal_openCapt {v : Term Var} (hv : v.IsVal) (k : ℕ) (C₀ : CaptureSet Var) :
    (v.openCapt k C₀).IsVal := by
  cases hv <;> constructor

/-- Term renaming preserves `Term.IsVal`. -/
theorem isVal_substTmVar {v : Term Var} (hv : v.IsVal) (x y : Var) :
    (v.substTmVar x y).IsVal := by
  cases hv <;> constructor

/-- Type substitution preserves `Term.IsVal`. -/
theorem isVal_substTy {v : Term Var} (hv : v.IsVal) (X : Var) (S₀ : ShapeType Var) :
    (v.substTy X S₀).IsVal := by
  cases hv <;> constructor

/-- Capture substitution preserves `Term.IsVal`. -/
theorem isVal_substCapt {v : Term Var} (hv : v.IsVal) (c : Var) (C₀ : CaptureSet Var) :
    (v.substCapt c C₀).IsVal := by
  cases hv <;> constructor

end Term

end Papers.arxiv_2601_03768
