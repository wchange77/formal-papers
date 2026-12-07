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

public import Papers.arxiv_2601_03768.EvalSemantics

/-!
# System Capless: Simultaneous Closing Substitution and Type Size

This module defines simultaneous one-pass substitution (`msubst`) across terms, capture sets,
capture bounds, and types—used by the logical-relations semantics in `SemanticSoundness.lean`—as
well as structural type sizes (`ShapeType.size`, `ExistType.size`) invariant under variable
opening.

## Main definitions

* `ShapeType.size`, `ExistType.size`: structural sizes of System Capless types.
* `TmVar.msubst`, `CaptureSet.msubst`, `CaptureBound.msubst`, `ShapeType.msubst`,
  `CaptType.msubst`, `ExistType.msubst`, `Term.msubst`: simultaneous substitution of free term,
  type, and capture variables.

## Main results

* Opening invariance of `ShapeType.size` and `ExistType.size` (`openTmVar_size`, `openTyVar_size`,
  `openCapt_size`).
* Identity, local-closure preservation, value preservation, and opening-update commutation laws
  for `Term.msubst` (`msubst_id`, `msubst_isVal`, `msubst_lcAt`, `msubst_openTmVar_intro`,
  `msubst_openTyVar_intro`, `msubst_openCaptVar_intro`).
-/

public section

namespace Papers.arxiv_2601_03768

universe u

variable {Var : Type u}

/-! ### Structural Type Sizes -/

mutual
  /-- Structural size of a shape type (used for well-founded recursion in logical relations). -/
  @[expose] def ShapeType.size : ShapeType Var → ℕ
    | .top | .bvar _ | .fvar _ => 1
    | .allTerm T E => 1 + T.size + E.size
    | .allType S E => 1 + S.size + E.size
    | .allCapt _ E => 1 + E.size

  /-- Structural size of a capturing type. -/
  @[expose] def CaptType.size : CaptType Var → ℕ
    | .mk S _ => 1 + S.size

  /-- Structural size of an existential type. -/
  @[expose] def ExistType.size : ExistType Var → ℕ
    | .ty T => 1 + T.size
    | .ex T => 1 + T.size
end

mutual
  /-- Type-variable opening with a free variable preserves `ShapeType.size`. -/
  theorem ShapeType.openTyVar_size (S : ShapeType Var) (k : ℕ) (X : Var) :
      (S.openTyVar k X).size = S.size := by
    cases S with
    | top | fvar _ => rfl
    | bvar i =>
      by_cases h : i = k <;> simp [h, ShapeType.size]
    | allTerm T E =>
      simp [ShapeType.size, T.openTyVar_size k X, E.openTyVar_size k X]
    | allType S₁ E =>
      simp [ShapeType.size, S₁.openTyVar_size k X, E.openTyVar_size (k + 1) X]
    | allCapt B E =>
      simp [ShapeType.size, E.openTyVar_size k X]

  /-- Type-variable opening with a free variable preserves `CaptType.size`. -/
  theorem CaptType.openTyVar_size (T : CaptType Var) (k : ℕ) (X : Var) :
      (T.openTyVar k X).size = T.size := by
    cases T with
    | mk S C =>
      simp [CaptType.size, S.openTyVar_size k X]

  /-- Type-variable opening with a free variable preserves `ExistType.size`. -/
  theorem ExistType.openTyVar_size (E : ExistType Var) (k : ℕ) (X : Var) :
      (E.openTyVar k X).size = E.size := by
    cases E with
    | ty T =>
      simp [ExistType.size, T.openTyVar_size k X]
    | ex T =>
      simp [ExistType.size, T.openTyVar_size k X]
end

section SizeDecEq

variable [DecidableEq Var]

mutual
  /-- Term-variable opening preserves `ShapeType.size`. -/
  theorem ShapeType.openTmVar_size (S : ShapeType Var) (k : ℕ) (y : Var) :
      (S.openTmVar k y).size = S.size := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [ShapeType.size, T.openTmVar_size k y, E.openTmVar_size (k + 1) y]
    | allType S₁ E =>
      simp [ShapeType.size, S₁.openTmVar_size k y, E.openTmVar_size k y]
    | allCapt B E =>
      simp [ShapeType.size, E.openTmVar_size k y]

  /-- Term-variable opening preserves `CaptType.size`. -/
  theorem CaptType.openTmVar_size (T : CaptType Var) (k : ℕ) (y : Var) :
      (T.openTmVar k y).size = T.size := by
    cases T with
    | mk S C => simp [CaptType.size, S.openTmVar_size k y]

  /-- Term-variable opening preserves `ExistType.size`. -/
  theorem ExistType.openTmVar_size (E : ExistType Var) (k : ℕ) (y : Var) :
      (E.openTmVar k y).size = E.size := by
    cases E with
    | ty T => simp [ExistType.size, T.openTmVar_size k y]
    | ex T => simp [ExistType.size, T.openTmVar_size k y]
end

mutual
  /-- Capture opening preserves `ShapeType.size`. -/
  theorem ShapeType.openCapt_size (S : ShapeType Var) (k : ℕ) (D : CaptureSet Var) :
      (S.openCapt k D).size = S.size := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [ShapeType.size, T.openCapt_size k D, E.openCapt_size k D]
    | allType S₁ E =>
      simp [ShapeType.size, S₁.openCapt_size k D, E.openCapt_size k D]
    | allCapt B E =>
      simp [ShapeType.size, E.openCapt_size (k + 1) D]

  /-- Capture opening preserves `CaptType.size`. -/
  theorem CaptType.openCapt_size (T : CaptType Var) (k : ℕ) (D : CaptureSet Var) :
      (T.openCapt k D).size = T.size := by
    cases T with
    | mk S C => simp [CaptType.size, S.openCapt_size k D]

  /-- Capture opening preserves `ExistType.size`. -/
  theorem ExistType.openCapt_size (E : ExistType Var) (k : ℕ) (D : CaptureSet Var) :
      (E.openCapt k D).size = E.size := by
    cases E with
    | ty T => simp [ExistType.size, T.openCapt_size k D]
    | ex T => simp [ExistType.size, T.openCapt_size (k + 1) D]
end

end SizeDecEq

/-! ### Simultaneous Substitution (`msubst`) -/

/-- Simultaneous free term-variable substitution on `TmVar`. -/
@[expose] def TmVar.msubst (fTm : Var → Var) : TmVar Var → TmVar Var
  | .bvar i => .bvar i
  | .fvar x => .fvar (fTm x)

/-- Identity law for `TmVar.msubst`. -/
theorem TmVar.msubst_id (v : TmVar Var) : v.msubst id = v := by
  cases v <;> rfl

/-- Local closure preservation for `TmVar.msubst`. -/
theorem TmVar.msubst_lcAt {v : TmVar Var} {kt : ℕ} (fTm : Var → Var)
    (hlc : v.LCAt kt) : (v.msubst fTm).LCAt kt := by
  cases v <;> exact hlc

/-- Opening-update commutation for `TmVar.msubst`. -/
theorem TmVar.msubst_openTmVar_intro [DecidableEq Var] {v : TmVar Var} {k : ℕ} {x y : Var}
    {fTm : Var → Var} (hx : x ∉ v.fvTm) :
    (v.openTmVar k x).msubst (Function.update fTm x y) = (v.msubst fTm).openTmVar k y := by
  cases v with
  | bvar i =>
    by_cases h : i = k <;> simp [TmVar.msubst, h]
  | fvar z =>
    have hzx : z ≠ x := fun heq => hx (by simp [heq])
    simp [TmVar.msubst, Function.update, hzx]

section MSubstDecEq

variable [DecidableEq Var]

/-- Simultaneous substitution on `CaptureSet`. -/
@[expose] def CaptureSet.msubst (fTm : Var → Var) (fCapt : Var → CaptureSet Var)
    (C : CaptureSet Var) : CaptureSet Var :=
  C.biUnion fun θ =>
    match θ with
    | .tvar x => {.tvar (fTm x)}
    | .tbvar i => {.tbvar i}
    | .cvar c => fCapt c
    | .cbvar i => {.cbvar i}

/-- Identity law for `CaptureSet.msubst`. -/
theorem CaptureSet.msubst_id (C : CaptureSet Var) :
    C.msubst id (fun c => {.cvar c}) = C := by
  ext θ
  simp only [CaptureSet.msubst, Finset.mem_biUnion]
  constructor
  · rintro ⟨θ', hθ', hmem⟩
    cases θ' <;> simp only [id, Finset.mem_singleton] at hmem <;> subst hmem <;> exact hθ'
  · intro hθ
    refine ⟨θ, hθ, ?_⟩
    cases θ <;> simp

/-- Local closure preservation for `CaptureSet.msubst`. -/
theorem CaptureSet.msubst_lcAt {C : CaptureSet Var} {kt kc : ℕ}
    {fTm : Var → Var} {fCapt : Var → CaptureSet Var}
    (hlc : C.LCAt kt kc) (hC : ∀ c, (fCapt c).LC) :
    (C.msubst fTm fCapt).LCAt kt kc := by
  intro θ hθ
  simp only [CaptureSet.msubst, Finset.mem_biUnion] at hθ
  rcases hθ with ⟨θ', hθ', hmem⟩
  cases θ' with
  | tvar x =>
    simp only [Finset.mem_singleton] at hmem; subst hmem; trivial
  | tbvar i =>
    simp only [Finset.mem_singleton] at hmem; subst hmem; exact hlc _ hθ'
  | cvar c =>
    exact Capture.lcAt_mono (Nat.zero_le kt) (Nat.zero_le kc) (hC c θ hmem)
  | cbvar i =>
    simp only [Finset.mem_singleton] at hmem; subst hmem; exact hlc _ hθ'

private theorem openTmVar_biUnion {α : Type*} (s : Finset α)
    (g : α → CaptureSet Var) (k : ℕ) (y : Var) :
    CaptureSet.openTmVar (s.biUnion g) k y = s.biUnion fun a => (g a).openTmVar k y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => simp [Finset.biUnion_insert, ih]

private theorem openCapt_biUnion {α : Type*} (s : Finset α)
    (g : α → CaptureSet Var) (k : ℕ) (D : CaptureSet Var) :
    CaptureSet.openCapt (s.biUnion g) k D = s.biUnion fun a => (g a).openCapt k D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => simp [Finset.biUnion_insert, ih]

/-- Term opening-update commutation for `CaptureSet.msubst`. -/
theorem CaptureSet.msubst_openTmVar_intro {C : CaptureSet Var} {k : ℕ} {x y : Var}
    {fTm : Var → Var} {fCapt : Var → CaptureSet Var}
    (hx : x ∉ C.fvTm) (hC : ∀ c, (fCapt c).LC) :
    (C.openTmVar k x).msubst (Function.update fTm x y) fCapt =
      (C.msubst fTm fCapt).openTmVar k y := by
  have hnot : Capture.tvar x ∉ C := fun h => hx (CaptureSet.mem_fvTm_iff.mpr h)
  unfold CaptureSet.msubst
  rw [CaptureSet.biUnion_openTmVar, openTmVar_biUnion]
  apply Finset.biUnion_congr rfl
  intro θ hθ
  cases θ with
  | tvar z =>
    have hzx : z ≠ x := fun h => hnot (h ▸ hθ)
    simp [Function.update, hzx]
  | tbvar i => by_cases h : i = k <;> simp [h]
  | cvar c => exact (CaptureSet.openTmVar_of_lcAt (y := y) (hC c) (Nat.zero_le k)).symm
  | cbvar i => simp

/-- Capture opening-update commutation for `CaptureSet.msubst`. -/
theorem CaptureSet.msubst_openCaptVar_intro {C C₀ : CaptureSet Var} {k : ℕ} {c : Var}
    {fTm : Var → Var} {fCapt : Var → CaptureSet Var}
    (hc : c ∉ C.fvCapt) (hC : ∀ d, (fCapt d).LC) :
    (C.openCaptVar k c).msubst fTm (Function.update fCapt c C₀) =
      (C.msubst fTm fCapt).openCapt k C₀ := by
  have hnot : Capture.cvar c ∉ C := fun h => hc (CaptureSet.mem_fvCapt_iff.mpr h)
  unfold CaptureSet.msubst
  rw [CaptureSet.biUnion_openCapt, openCapt_biUnion]
  apply Finset.biUnion_congr rfl
  intro θ hθ
  cases θ with
  | tvar z => simp
  | tbvar i => simp
  | cvar d =>
    have hdc : d ≠ c := fun h => hnot (h ▸ hθ)
    simp only [Function.update, hdc, ↓reduceDIte]
    exact (CaptureSet.openCapt_of_lcAt (D := C₀) (hC d) (Nat.zero_le k)).symm
  | cbvar i => by_cases h : i = k <;> simp [h]

/-- Simultaneous substitution on `CaptureBound`. -/
@[expose] def CaptureBound.msubst (fTm : Var → Var) (fCapt : Var → CaptureSet Var) :
    CaptureBound Var → CaptureBound Var
  | .star => .star
  | .set C => .set (C.msubst fTm fCapt)

/-- Identity law for `CaptureBound.msubst`. -/
theorem CaptureBound.msubst_id (B : CaptureBound Var) :
    B.msubst id (fun c => {.cvar c}) = B := by
  cases B with
  | star => rfl
  | set C => simp [CaptureBound.msubst, C.msubst_id]

/-- Local closure preservation for `CaptureBound.msubst`. -/
theorem CaptureBound.msubst_lcAt {B : CaptureBound Var} {kt kc : ℕ}
    {fTm : Var → Var} {fCapt : Var → CaptureSet Var}
    (hlc : B.LCAt kt kc) (hC : ∀ c, (fCapt c).LC) :
    (B.msubst fTm fCapt).LCAt kt kc := by
  cases B with
  | star => trivial
  | set C => exact C.msubst_lcAt hlc hC

/-- Term opening-update commutation for `CaptureBound.msubst`. -/
theorem CaptureBound.msubst_openTmVar_intro {B : CaptureBound Var} {k : ℕ} {x y : Var}
    {fTm : Var → Var} {fCapt : Var → CaptureSet Var}
    (hx : x ∉ B.fvTm) (hC : ∀ c, (fCapt c).LC) :
    (B.openTmVar k x).msubst (Function.update fTm x y) fCapt =
      (B.msubst fTm fCapt).openTmVar k y := by
  cases B with
  | star => rfl
  | set C => simp [CaptureBound.msubst, C.msubst_openTmVar_intro hx hC]

/-- Capture opening-update commutation for `CaptureBound.msubst`. -/
theorem CaptureBound.msubst_openCaptVar_intro {B : CaptureBound Var} {C₀ : CaptureSet Var}
    {k : ℕ} {c : Var} {fTm : Var → Var} {fCapt : Var → CaptureSet Var}
    (hc : c ∉ B.fvCapt) (hC : ∀ d, (fCapt d).LC) :
    (B.openCaptVar k c).msubst fTm (Function.update fCapt c C₀) =
      (B.msubst fTm fCapt).openCapt k C₀ := by
  cases B with
  | star => rfl
  | set C =>
    simp [CaptureBound.msubst, C.msubst_openCaptVar_intro hc hC]

mutual
  /-- Simultaneous substitution on `ShapeType`. -/
  @[expose] def ShapeType.msubst (fTm : Var → Var) (fTy : Var → ShapeType Var)
      (fCapt : Var → CaptureSet Var) : ShapeType Var → ShapeType Var
    | .top => .top
    | .bvar i => .bvar i
    | .fvar X => fTy X
    | .allTerm T E => .allTerm (T.msubst fTm fTy fCapt) (E.msubst fTm fTy fCapt)
    | .allType S E => .allType (S.msubst fTm fTy fCapt) (E.msubst fTm fTy fCapt)
    | .allCapt B E => .allCapt (B.msubst fTm fCapt) (E.msubst fTm fTy fCapt)

  /-- Simultaneous substitution on `CaptType`. -/
  @[expose] def CaptType.msubst (fTm : Var → Var) (fTy : Var → ShapeType Var)
      (fCapt : Var → CaptureSet Var) : CaptType Var → CaptType Var
    | .mk S C => .mk (S.msubst fTm fTy fCapt) (C.msubst fTm fCapt)

  /-- Simultaneous substitution on `ExistType`. -/
  @[expose] def ExistType.msubst (fTm : Var → Var) (fTy : Var → ShapeType Var)
      (fCapt : Var → CaptureSet Var) : ExistType Var → ExistType Var
    | .ty T => .ty (T.msubst fTm fTy fCapt)
    | .ex T => .ex (T.msubst fTm fTy fCapt)
end

mutual
  /-- Identity law for `ShapeType.msubst`. -/
  theorem ShapeType.msubst_id (S : ShapeType Var) :
      S.msubst id ShapeType.fvar (fun c => {.cvar c}) = S := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E => simp [ShapeType.msubst, T.msubst_id, E.msubst_id]
    | allType S₁ E => simp [ShapeType.msubst, S₁.msubst_id, E.msubst_id]
    | allCapt B E => simp [ShapeType.msubst, B.msubst_id, E.msubst_id]

  /-- Identity law for `CaptType.msubst`. -/
  theorem CaptType.msubst_id (T : CaptType Var) :
      T.msubst id ShapeType.fvar (fun c => {.cvar c}) = T := by
    cases T with
    | mk S C => simp [CaptType.msubst, S.msubst_id, C.msubst_id]

  /-- Identity law for `ExistType.msubst`. -/
  theorem ExistType.msubst_id (E : ExistType Var) :
      E.msubst id ShapeType.fvar (fun c => {.cvar c}) = E := by
    cases E with
    | ty T => simp [ExistType.msubst, T.msubst_id]
    | ex T => simp [ExistType.msubst, T.msubst_id]
end

mutual
  /-- Local closure preservation for `ShapeType.msubst`. -/
  theorem ShapeType.msubst_lcAt {S : ShapeType Var} {kt ky kc : ℕ}
      {fTm : Var → Var} {fTy : Var → ShapeType Var} {fCapt : Var → CaptureSet Var}
      (hlc : S.LCAt kt ky kc) (hTy : ∀ X, (fTy X).LC) (hC : ∀ c, (fCapt c).LC) :
      (S.msubst fTm fTy fCapt).LCAt kt ky kc := by
    cases S with
    | top | bvar _ => exact hlc
    | fvar X => exact ShapeType.lcAt_mono (Nat.zero_le kt) (Nat.zero_le ky) (Nat.zero_le kc) (hTy X)
    | allTerm T E => exact ⟨T.msubst_lcAt hlc.1 hTy hC, E.msubst_lcAt hlc.2 hTy hC⟩
    | allType S₁ E => exact ⟨S₁.msubst_lcAt hlc.1 hTy hC, E.msubst_lcAt hlc.2 hTy hC⟩
    | allCapt B E => exact ⟨B.msubst_lcAt hlc.1 hC, E.msubst_lcAt hlc.2 hTy hC⟩

  /-- Local closure preservation for `CaptType.msubst`. -/
  theorem CaptType.msubst_lcAt {T : CaptType Var} {kt ky kc : ℕ}
      {fTm : Var → Var} {fTy : Var → ShapeType Var} {fCapt : Var → CaptureSet Var}
      (hlc : T.LCAt kt ky kc) (hTy : ∀ X, (fTy X).LC) (hC : ∀ c, (fCapt c).LC) :
      (T.msubst fTm fTy fCapt).LCAt kt ky kc := by
    cases T with
    | mk S C => exact ⟨S.msubst_lcAt hlc.1 hTy hC, C.msubst_lcAt hlc.2 hC⟩

  /-- Local closure preservation for `ExistType.msubst`. -/
  theorem ExistType.msubst_lcAt {E : ExistType Var} {kt ky kc : ℕ}
      {fTm : Var → Var} {fTy : Var → ShapeType Var} {fCapt : Var → CaptureSet Var}
      (hlc : E.LCAt kt ky kc) (hTy : ∀ X, (fTy X).LC) (hC : ∀ c, (fCapt c).LC) :
      (E.msubst fTm fTy fCapt).LCAt kt ky kc := by
    cases E with
    | ty T => exact T.msubst_lcAt hlc hTy hC
    | ex T => exact T.msubst_lcAt hlc hTy hC
end

mutual
  /-- Term opening-update commutation for `ShapeType.msubst`. -/
  theorem ShapeType.msubst_openTmVar_intro {S : ShapeType Var} {k : ℕ} {x y : Var}
      {fTm : Var → Var} {fTy : Var → ShapeType Var} {fCapt : Var → CaptureSet Var}
      (hx : x ∉ S.fvTm) (hTy : ∀ X, (fTy X).LC) (hC : ∀ c, (fCapt c).LC) :
      (S.openTmVar k x).msubst (Function.update fTm x y) fTy fCapt =
        (S.msubst fTm fTy fCapt).openTmVar k y := by
    cases S with
    | top | bvar _ => rfl
    | fvar X =>
      simp only [ShapeType.openTmVar, ShapeType.msubst]
      exact (ShapeType.openTmVar_of_lcAt (y := y) (hTy X) (Nat.zero_le k)).symm
    | allTerm T E =>
      simp only [ShapeType.fvTm, Finset.mem_union, not_or] at hx
      simp [ShapeType.msubst, T.msubst_openTmVar_intro hx.1 hTy hC,
        E.msubst_openTmVar_intro hx.2 hTy hC]
    | allType S₁ E =>
      simp only [ShapeType.fvTm, Finset.mem_union, not_or] at hx
      simp [ShapeType.msubst, S₁.msubst_openTmVar_intro hx.1 hTy hC,
        E.msubst_openTmVar_intro hx.2 hTy hC]
    | allCapt B E =>
      simp only [ShapeType.fvTm, Finset.mem_union, not_or] at hx
      simp [ShapeType.msubst, B.msubst_openTmVar_intro hx.1 hC,
        E.msubst_openTmVar_intro hx.2 hTy hC]

  /-- Term opening-update commutation for `CaptType.msubst`. -/
  theorem CaptType.msubst_openTmVar_intro {T : CaptType Var} {k : ℕ} {x y : Var}
      {fTm : Var → Var} {fTy : Var → ShapeType Var} {fCapt : Var → CaptureSet Var}
      (hx : x ∉ T.fvTm) (hTy : ∀ X, (fTy X).LC) (hC : ∀ c, (fCapt c).LC) :
      (T.openTmVar k x).msubst (Function.update fTm x y) fTy fCapt =
        (T.msubst fTm fTy fCapt).openTmVar k y := by
    cases T with
    | mk S C =>
      simp only [CaptType.fvTm, Finset.mem_union, not_or] at hx
      simp [CaptType.msubst, S.msubst_openTmVar_intro hx.1 hTy hC, C.msubst_openTmVar_intro hx.2 hC]

  /-- Term opening-update commutation for `ExistType.msubst`. -/
  theorem ExistType.msubst_openTmVar_intro {E : ExistType Var} {k : ℕ} {x y : Var}
      {fTm : Var → Var} {fTy : Var → ShapeType Var} {fCapt : Var → CaptureSet Var}
      (hx : x ∉ E.fvTm) (hTy : ∀ X, (fTy X).LC) (hC : ∀ c, (fCapt c).LC) :
      (E.openTmVar k x).msubst (Function.update fTm x y) fTy fCapt =
        (E.msubst fTm fTy fCapt).openTmVar k y := by
    cases E with
    | ty T => simp [ExistType.msubst, T.msubst_openTmVar_intro hx hTy hC]
    | ex T => simp [ExistType.msubst, T.msubst_openTmVar_intro hx hTy hC]
end

mutual
  /-- Type opening-update commutation for `ShapeType.msubst`. -/
  theorem ShapeType.msubst_openTyVar_intro {S S₀ : ShapeType Var} {k : ℕ} {X : Var}
      {fTm : Var → Var} {fTy : Var → ShapeType Var} {fCapt : Var → CaptureSet Var}
      (hX : X ∉ S.fvTy) (hTy : ∀ Z, (fTy Z).LC) :
      (S.openTyVar k X).msubst fTm (Function.update fTy X S₀) fCapt =
        (S.msubst fTm fTy fCapt).openTy k S₀ := by
    cases S with
    | top => rfl
    | bvar i =>
      by_cases h : i = k <;> simp [ShapeType.msubst, h]
    | fvar Y =>
      have hYX : Y ≠ X := fun heq => hX (by simp [heq])
      simp only [ShapeType.openTyVar, ShapeType.openTy, ShapeType.msubst,
        Function.update, hYX, ↓reduceDIte]
      exact (ShapeType.openTy_of_lcAt (S₀ := S₀) (hTy Y) (Nat.zero_le k)).symm
    | allTerm T E =>
      simp only [ShapeType.fvTy, Finset.mem_union, not_or] at hX
      simp [ShapeType.msubst, T.msubst_openTyVar_intro hX.1 hTy, E.msubst_openTyVar_intro hX.2 hTy]
    | allType S₁ E =>
      simp only [ShapeType.fvTy, Finset.mem_union, not_or] at hX
      simp [ShapeType.msubst, S₁.msubst_openTyVar_intro hX.1 hTy, E.msubst_openTyVar_intro hX.2 hTy]
    | allCapt B E =>
      simp [ShapeType.msubst, E.msubst_openTyVar_intro hX hTy]

  /-- Type opening-update commutation for `CaptType.msubst`. -/
  theorem CaptType.msubst_openTyVar_intro {T : CaptType Var} {S₀ : ShapeType Var} {k : ℕ} {X : Var}
      {fTm : Var → Var} {fTy : Var → ShapeType Var} {fCapt : Var → CaptureSet Var}
      (hX : X ∉ T.fvTy) (hTy : ∀ Z, (fTy Z).LC) :
      (T.openTyVar k X).msubst fTm (Function.update fTy X S₀) fCapt =
        (T.msubst fTm fTy fCapt).openTy k S₀ := by
    cases T with
    | mk S C =>
      simp [CaptType.msubst, S.msubst_openTyVar_intro hX hTy]

  /-- Type opening-update commutation for `ExistType.msubst`. -/
  theorem ExistType.msubst_openTyVar_intro {E : ExistType Var} {S₀ : ShapeType Var}
      {k : ℕ} {X : Var} {fTm : Var → Var} {fTy : Var → ShapeType Var}
      {fCapt : Var → CaptureSet Var} (hX : X ∉ E.fvTy) (hTy : ∀ Z, (fTy Z).LC) :
      (E.openTyVar k X).msubst fTm (Function.update fTy X S₀) fCapt =
        (E.msubst fTm fTy fCapt).openTy k S₀ := by
    cases E with
    | ty T =>
      simp [ExistType.msubst, T.msubst_openTyVar_intro hX hTy]
    | ex T =>
      simp [ExistType.msubst, T.msubst_openTyVar_intro hX hTy]
end

mutual
  /-- Capture opening-update commutation for `ShapeType.msubst`. -/
  theorem ShapeType.msubst_openCaptVar_intro {S : ShapeType Var} {C₀ : CaptureSet Var}
      {k : ℕ} {c : Var} {fTm : Var → Var} {fTy : Var → ShapeType Var}
      {fCapt : Var → CaptureSet Var}
      (hc : c ∉ S.fvCapt) (hTy : ∀ Z, (fTy Z).LC) (hC : ∀ d, (fCapt d).LC) :
      (S.openCaptVar k c).msubst fTm fTy (Function.update fCapt c C₀) =
        (S.msubst fTm fTy fCapt).openCapt k C₀ := by
    cases S with
    | top | bvar _ => rfl
    | fvar Y =>
      simp only [ShapeType.openCaptVar, ShapeType.openCapt, ShapeType.msubst]
      exact (ShapeType.openCapt_of_lcAt (C₀ := C₀) (hTy Y) (Nat.zero_le k)).symm
    | allTerm T E =>
      simp only [ShapeType.fvCapt, Finset.mem_union, not_or] at hc
      simp [ShapeType.msubst, T.msubst_openCaptVar_intro hc.1 hTy hC,
        E.msubst_openCaptVar_intro hc.2 hTy hC]
    | allType S₁ E =>
      simp only [ShapeType.fvCapt, Finset.mem_union, not_or] at hc
      simp [ShapeType.msubst, S₁.msubst_openCaptVar_intro hc.1 hTy hC,
        E.msubst_openCaptVar_intro hc.2 hTy hC]
    | allCapt B E =>
      simp only [ShapeType.fvCapt, Finset.mem_union, not_or] at hc
      simp [ShapeType.msubst, B.msubst_openCaptVar_intro hc.1 hC,
        E.msubst_openCaptVar_intro hc.2 hTy hC]

  /-- Capture opening-update commutation for `CaptType.msubst`. -/
  theorem CaptType.msubst_openCaptVar_intro {T : CaptType Var} {C₀ : CaptureSet Var}
      {k : ℕ} {c : Var} {fTm : Var → Var} {fTy : Var → ShapeType Var}
      {fCapt : Var → CaptureSet Var}
      (hc : c ∉ T.fvCapt) (hTy : ∀ Z, (fTy Z).LC) (hC : ∀ d, (fCapt d).LC) :
      (T.openCaptVar k c).msubst fTm fTy (Function.update fCapt c C₀) =
        (T.msubst fTm fTy fCapt).openCapt k C₀ := by
    cases T with
    | mk S C =>
      simp only [CaptType.fvCapt, Finset.mem_union, not_or] at hc
      simp [CaptType.msubst, S.msubst_openCaptVar_intro hc.1 hTy hC,
        C.msubst_openCaptVar_intro hc.2 hC]

  /-- Capture opening-update commutation for `ExistType.msubst`. -/
  theorem ExistType.msubst_openCaptVar_intro {E : ExistType Var} {C₀ : CaptureSet Var}
      {k : ℕ} {c : Var} {fTm : Var → Var} {fTy : Var → ShapeType Var}
      {fCapt : Var → CaptureSet Var}
      (hc : c ∉ E.fvCapt) (hTy : ∀ Z, (fTy Z).LC) (hC : ∀ d, (fCapt d).LC) :
      (E.openCaptVar k c).msubst fTm fTy (Function.update fCapt c C₀) =
        (E.msubst fTm fTy fCapt).openCapt k C₀ := by
    cases E with
    | ty T =>
      simp [ExistType.msubst, T.msubst_openCaptVar_intro hc hTy hC]
    | ex T =>
      simp [ExistType.msubst, T.msubst_openCaptVar_intro hc hTy hC]
end

/-- Simultaneous substitution on `Term`. -/
@[expose] def Term.msubst (fTm : Var → Var) (fTy : Var → ShapeType Var)
    (fCapt : Var → CaptureSet Var) : Term Var → Term Var
  | .var x => .var (x.msubst fTm)
  | .abs T t => .abs (T.msubst fTm fTy fCapt) (t.msubst fTm fTy fCapt)
  | .tabs S t => .tabs (S.msubst fTm fTy fCapt) (t.msubst fTm fTy fCapt)
  | .cabs B t => .cabs (B.msubst fTm fCapt) (t.msubst fTm fTy fCapt)
  | .pack C x => .pack (C.msubst fTm fCapt) (x.msubst fTm)
  | .app x y => .app (x.msubst fTm) (y.msubst fTm)
  | .tapp x S => .tapp (x.msubst fTm) (S.msubst fTm fTy fCapt)
  | .capp x C => .capp (x.msubst fTm) (C.msubst fTm fCapt)
  | .letin t u => .letin (t.msubst fTm fTy fCapt) (u.msubst fTm fTy fCapt)
  | .unpack t u => .unpack (t.msubst fTm fTy fCapt) (u.msubst fTm fTy fCapt)

/-- Identity law for `Term.msubst`. -/
theorem Term.msubst_id (t : Term Var) :
    t.msubst id ShapeType.fvar (fun c => {.cvar c}) = t := by
  induction t with
  | var x => simp [Term.msubst, x.msubst_id]
  | abs T t ih => simp [Term.msubst, T.msubst_id, ih]
  | tabs S t ih => simp [Term.msubst, S.msubst_id, ih]
  | cabs B t ih => simp [Term.msubst, B.msubst_id, ih]
  | pack C x => simp [Term.msubst, C.msubst_id, x.msubst_id]
  | app x y => simp [Term.msubst, x.msubst_id, y.msubst_id]
  | tapp x S => simp [Term.msubst, x.msubst_id, S.msubst_id]
  | capp x C => simp [Term.msubst, x.msubst_id, C.msubst_id]
  | letin t u iht ihu => simp [Term.msubst, iht, ihu]
  | unpack t u iht ihu => simp [Term.msubst, iht, ihu]

/-- Value preservation for `Term.msubst`. -/
theorem Term.msubst_isVal {v : Term Var} (fTm : Var → Var) (fTy : Var → ShapeType Var)
    (fCapt : Var → CaptureSet Var) (hv : v.IsVal) : (v.msubst fTm fTy fCapt).IsVal := by
  cases hv <;> constructor

/-- Local closure preservation for `Term.msubst`. -/
theorem Term.msubst_lcAt {t : Term Var} {kt ky kc : ℕ}
    {fTm : Var → Var} {fTy : Var → ShapeType Var} {fCapt : Var → CaptureSet Var}
    (hlc : t.LCAt kt ky kc) (hTy : ∀ X, (fTy X).LC) (hC : ∀ c, (fCapt c).LC) :
    (t.msubst fTm fTy fCapt).LCAt kt ky kc := by
  induction t generalizing kt ky kc with
  | var x => exact x.msubst_lcAt fTm hlc
  | abs T t ih => exact ⟨T.msubst_lcAt hlc.1 hTy hC, ih hlc.2⟩
  | tabs S t ih => exact ⟨S.msubst_lcAt hlc.1 hTy hC, ih hlc.2⟩
  | cabs B t ih => exact ⟨B.msubst_lcAt hlc.1 hC, ih hlc.2⟩
  | pack C x => exact ⟨C.msubst_lcAt hlc.1 hC, x.msubst_lcAt fTm hlc.2⟩
  | app x y => exact ⟨x.msubst_lcAt fTm hlc.1, y.msubst_lcAt fTm hlc.2⟩
  | tapp x S => exact ⟨x.msubst_lcAt fTm hlc.1, S.msubst_lcAt hlc.2 hTy hC⟩
  | capp x C => exact ⟨x.msubst_lcAt fTm hlc.1, C.msubst_lcAt hlc.2 hC⟩
  | letin t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩
  | unpack t u iht ihu => exact ⟨iht hlc.1, ihu hlc.2⟩

/-- Term opening-update commutation for `Term.msubst`. -/
theorem Term.msubst_openTmVar_intro {t : Term Var} {k : ℕ} {x y : Var}
    {fTm : Var → Var} {fTy : Var → ShapeType Var} {fCapt : Var → CaptureSet Var}
    (hx : x ∉ t.fvTm) (hTy : ∀ X, (fTy X).LC) (hC : ∀ c, (fCapt c).LC) :
    (t.openTmVar k x).msubst (Function.update fTm x y) fTy fCapt =
      (t.msubst fTm fTy fCapt).openTmVar k y := by
  induction t generalizing k with
  | var z => simp [Term.msubst, z.msubst_openTmVar_intro hx]
  | abs T t ih =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [Term.msubst, T.msubst_openTmVar_intro hx.1 hTy hC, ih hx.2]
  | tabs S t ih =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [Term.msubst, S.msubst_openTmVar_intro hx.1 hTy hC, ih hx.2]
  | cabs B t ih =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [Term.msubst, B.msubst_openTmVar_intro hx.1 hC, ih hx.2]
  | pack C z =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [Term.msubst, C.msubst_openTmVar_intro hx.1 hC, z.msubst_openTmVar_intro hx.2]
  | app z w =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [Term.msubst, z.msubst_openTmVar_intro hx.1, w.msubst_openTmVar_intro hx.2]
  | tapp z S =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [Term.msubst, z.msubst_openTmVar_intro hx.1, S.msubst_openTmVar_intro hx.2 hTy hC]
  | capp z C =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [Term.msubst, z.msubst_openTmVar_intro hx.1, C.msubst_openTmVar_intro hx.2 hC]
  | letin t u iht ihu =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [Term.msubst, iht hx.1, ihu hx.2]
  | unpack t u iht ihu =>
    have hx := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [Term.msubst, iht hx.1, ihu hx.2]

/-- Type opening-update commutation for `Term.msubst`. -/
theorem Term.msubst_openTyVar_intro {t : Term Var} {S₀ : ShapeType Var} {k : ℕ} {X : Var}
    {fTm : Var → Var} {fTy : Var → ShapeType Var} {fCapt : Var → CaptureSet Var}
    (hX : X ∉ t.fvTy) (hTy : ∀ Z, (fTy Z).LC) :
    (t.openTyVar k X).msubst fTm (Function.update fTy X S₀) fCapt =
      (t.msubst fTm fTy fCapt).openTy k S₀ := by
  induction t generalizing k with
  | var _ | pack _ _ | app _ _ | capp _ _ => rfl
  | abs T t ih =>
    have hX := not_or.mp (mt Finset.mem_union.mpr hX)
    simp [Term.msubst, T.msubst_openTyVar_intro hX.1 hTy, ih hX.2]
  | tabs S t ih =>
    have hX := not_or.mp (mt Finset.mem_union.mpr hX)
    simp [Term.msubst, S.msubst_openTyVar_intro hX.1 hTy, ih hX.2]
  | cabs B t ih => simp [Term.msubst, ih hX]
  | tapp z S => simp [Term.msubst, S.msubst_openTyVar_intro hX hTy]
  | letin t u iht ihu =>
    have hX := not_or.mp (mt Finset.mem_union.mpr hX)
    simp [Term.msubst, iht hX.1, ihu hX.2]
  | unpack t u iht ihu =>
    have hX := not_or.mp (mt Finset.mem_union.mpr hX)
    simp [Term.msubst, iht hX.1, ihu hX.2]

/-- Capture opening-update commutation for `Term.msubst`. -/
theorem Term.msubst_openCaptVar_intro {t : Term Var} {C₀ : CaptureSet Var} {k : ℕ} {c : Var}
    {fTm : Var → Var} {fTy : Var → ShapeType Var} {fCapt : Var → CaptureSet Var}
    (hc : c ∉ t.fvCapt) (hTy : ∀ Z, (fTy Z).LC) (hC : ∀ d, (fCapt d).LC) :
    (t.openCaptVar k c).msubst fTm fTy (Function.update fCapt c C₀) =
      (t.msubst fTm fTy fCapt).openCapt k C₀ := by
  induction t generalizing k with
  | var _ | app _ _ => rfl
  | abs T t ih =>
    have hc := not_or.mp (mt Finset.mem_union.mpr hc)
    simp [Term.msubst, T.msubst_openCaptVar_intro hc.1 hTy hC, ih hc.2]
  | tabs S t ih =>
    have hc := not_or.mp (mt Finset.mem_union.mpr hc)
    simp [Term.msubst, S.msubst_openCaptVar_intro hc.1 hTy hC, ih hc.2]
  | cabs B t ih =>
    have hc := not_or.mp (mt Finset.mem_union.mpr hc)
    simp [Term.msubst, B.msubst_openCaptVar_intro hc.1 hC, ih hc.2]
  | pack C z =>
    simp [Term.msubst, C.msubst_openCaptVar_intro hc hC]
  | tapp z S =>
    simp [Term.msubst, S.msubst_openCaptVar_intro hc hTy hC]
  | capp z C =>
    simp [Term.msubst, C.msubst_openCaptVar_intro hc hC]
  | letin t u iht ihu =>
    have hc := not_or.mp (mt Finset.mem_union.mpr hc)
    simp [Term.msubst, iht hc.1, ihu hc.2]
  | unpack t u iht ihu =>
    have hc := not_or.mp (mt Finset.mem_union.mpr hc)
    simp [Term.msubst, iht hc.1, ihu hc.2]

/-- Opening a bound capture variable with a single free capture variable does not introduce free
term variables into a term. -/
theorem Term.fvTm_openCaptVar (t : Term Var) (k : ℕ) (c : Var) :
    (t.openCaptVar k c).fvTm = t.fvTm := by
  have h0 : ({Capture.cvar c} : CaptureSet Var).fvTm = ∅ := by simp
  induction t generalizing k with
  | var _ | app _ _ => rfl
  | abs T t ih =>
    have hT : (T.openCaptVar k c).fvTm = T.fvTm := by
      have hsub₁ := CaptType.fvTm_openCapt_subset T {.cvar c} k
      have hsub₂ := CaptType.subset_fvTm_openCapt T {.cvar c} k
      rw [h0, Finset.union_empty] at hsub₁
      exact Finset.Subset.antisymm hsub₁ hsub₂
    simp [hT, ih]
  | tabs S t ih =>
    have hS : (S.openCaptVar k c).fvTm = S.fvTm := by
      have hsub₁ := ShapeType.fvTm_openCapt_subset S {.cvar c} k
      have hsub₂ := ShapeType.subset_fvTm_openCapt S {.cvar c} k
      rw [h0, Finset.union_empty] at hsub₁
      exact Finset.Subset.antisymm hsub₁ hsub₂
    simp [hS, ih]
  | cabs B t ih =>
    have hB : (B.openCaptVar k c).fvTm = B.fvTm := by
      have hsub₁ := CaptureBound.fvTm_openCapt_subset B {.cvar c} k
      have hsub₂ := CaptureBound.subset_fvTm_openCapt B {.cvar c} k
      rw [h0, Finset.union_empty] at hsub₁
      exact Finset.Subset.antisymm hsub₁ hsub₂
    simp [hB, ih]
  | pack C z =>
    have hC : (C.openCaptVar k c).fvTm = C.fvTm := by
      have hsub₁ := CaptureSet.fvTm_openCapt_subset C {.cvar c} k
      have hsub₂ := CaptureSet.subset_fvTm_openCapt C {.cvar c} k
      rw [h0, Finset.union_empty] at hsub₁
      exact Finset.Subset.antisymm hsub₁ hsub₂
    simp [hC]
  | tapp z S =>
    have hS : (S.openCaptVar k c).fvTm = S.fvTm := by
      have hsub₁ := ShapeType.fvTm_openCapt_subset S {.cvar c} k
      have hsub₂ := ShapeType.subset_fvTm_openCapt S {.cvar c} k
      rw [h0, Finset.union_empty] at hsub₁
      exact Finset.Subset.antisymm hsub₁ hsub₂
    simp [hS]
  | capp z C =>
    have hC : (C.openCaptVar k c).fvTm = C.fvTm := by
      have hsub₁ := CaptureSet.fvTm_openCapt_subset C {.cvar c} k
      have hsub₂ := CaptureSet.subset_fvTm_openCapt C {.cvar c} k
      rw [h0, Finset.union_empty] at hsub₁
      exact Finset.Subset.antisymm hsub₁ hsub₂
    simp [hC]
  | letin t u iht ihu => simp [iht, ihu]
  | unpack t u iht ihu => simp [iht, ihu]

end MSubstDecEq

end Papers.arxiv_2601_03768
