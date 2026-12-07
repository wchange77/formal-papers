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

public import Papers.arxiv_2601_03768.Opening

/-!
# System Capless: Free-Variable Bounds Under Opening and Substitution

This module establishes free-variable inclusion and preservation lemmas for `CaptureSet`,
`CaptureBound`, `ShapeType`, `CaptType`, and `ExistType` under opening and substitution.
-/

public section

namespace Papers.arxiv_2601_03768

universe u

variable {Var : Type u} [DecidableEq Var]

private theorem erase_union_subset_left {s₁ s₂ : Finset Var} (x : Var) :
    s₁.erase x ⊆ (s₁ ∪ s₂).erase x :=
  Finset.erase_subset_erase x Finset.subset_union_left

private theorem erase_union_subset_right {s₁ s₂ : Finset Var} (x : Var) :
    s₂.erase x ⊆ (s₁ ∪ s₂).erase x :=
  Finset.erase_subset_erase x Finset.subset_union_right

/-! ### `CaptureSet` Free-Variable Lemmas -/

namespace CaptureSet

theorem fvTm_openTmVar_subset (C : CaptureSet Var) (k : ℕ) (y : Var) :
    (C.openTmVar k y).fvTm ⊆ insert y C.fvTm := by
  intro z hz
  rw [mem_fvTm_iff, mem_openTmVar_iff] at hz
  rcases hz with ⟨θ, hθ, hmem⟩
  cases θ with
  | tvar w =>
    simp only [Finset.mem_singleton, Capture.tvar.injEq] at hmem
    subst hmem; exact Finset.mem_insert_of_mem (mem_fvTm_iff.mpr hθ)
  | tbvar i =>
    by_cases hi : i = k
    · simp only [hi, ↓reduceIte, Finset.mem_singleton, Capture.tvar.injEq] at hmem
      subst hmem; exact Finset.mem_insert_self _ _
    · simp [hi] at hmem
  | cvar _ | cbvar _ => simp at hmem

theorem subset_fvTm_openTmVar (C : CaptureSet Var) (k : ℕ) (y : Var) :
    C.fvTm ⊆ (C.openTmVar k y).fvTm := by
  intro z hz
  rw [mem_fvTm_iff] at hz ⊢
  rw [mem_openTmVar_iff]
  exact ⟨.tvar z, hz, by simp⟩

theorem fvCapt_openTmVar_eq (C : CaptureSet Var) (k : ℕ) (y : Var) :
    (C.openTmVar k y).fvCapt = C.fvCapt := by
  ext c
  simp only [mem_fvCapt_iff, mem_openTmVar_iff]
  constructor
  · rintro ⟨θ, hθ, hmem⟩
    cases θ with
    | cvar d =>
      simp only [Finset.mem_singleton, Capture.cvar.injEq] at hmem
      subst hmem; exact hθ
    | tbvar i => by_cases hi : i = k <;> simp [hi] at hmem
    | tvar _ | cbvar _ => simp at hmem
  · intro hc; exact ⟨.cvar c, hc, by simp⟩

theorem fvTm_openCapt_subset (C D : CaptureSet Var) (k : ℕ) :
    (C.openCapt k D).fvTm ⊆ C.fvTm ∪ D.fvTm := by
  intro x hx
  rw [mem_fvTm_iff, mem_openCapt_iff] at hx
  rcases hx with ⟨θ, hθ, hmem⟩
  cases θ with
  | tvar w =>
    simp only [Finset.mem_singleton, Capture.tvar.injEq] at hmem
    subst hmem; exact Finset.mem_union_left _ (mem_fvTm_iff.mpr hθ)
  | cbvar i =>
    by_cases hi : i = k
    · simp only [hi, ↓reduceIte] at hmem
      exact Finset.mem_union_right _ (mem_fvTm_iff.mpr hmem)
    · simp [hi] at hmem
  | tbvar _ | cvar _ => simp at hmem

theorem subset_fvTm_openCapt (C D : CaptureSet Var) (k : ℕ) :
    C.fvTm ⊆ (C.openCapt k D).fvTm := by
  intro x hx
  rw [mem_fvTm_iff] at hx ⊢
  rw [mem_openCapt_iff]
  exact ⟨.tvar x, hx, by simp⟩

theorem fvCapt_openCapt_subset (C D : CaptureSet Var) (k : ℕ) :
    (C.openCapt k D).fvCapt ⊆ C.fvCapt ∪ D.fvCapt := by
  intro c hc
  rw [mem_fvCapt_iff, mem_openCapt_iff] at hc
  rcases hc with ⟨θ, hθ, hmem⟩
  cases θ with
  | cvar d =>
    simp only [Finset.mem_singleton, Capture.cvar.injEq] at hmem
    subst hmem; exact Finset.mem_union_left _ (mem_fvCapt_iff.mpr hθ)
  | cbvar i =>
    by_cases hi : i = k
    · simp only [hi, ↓reduceIte] at hmem
      exact Finset.mem_union_right _ (mem_fvCapt_iff.mpr hmem)
    · simp [hi] at hmem
  | tvar _ | tbvar _ => simp at hmem

theorem subset_fvCapt_openCapt (C D : CaptureSet Var) (k : ℕ) :
    C.fvCapt ⊆ (C.openCapt k D).fvCapt := by
  intro c hc
  rw [mem_fvCapt_iff] at hc ⊢
  rw [mem_openCapt_iff]
  exact ⟨.cvar c, hc, by simp⟩

theorem fvTm_substTmVar_subset (C : CaptureSet Var) (x y : Var) :
    (C.substTmVar x y).fvTm ⊆ insert y (C.fvTm.erase x) := by
  intro z hz
  rw [mem_fvTm_iff, mem_substTmVar_iff] at hz
  rcases hz with ⟨θ, hθ, hmem⟩
  cases θ with
  | tvar w =>
    by_cases hw : w = x
    · simp only [hw, ↓reduceIte, Finset.mem_singleton, Capture.tvar.injEq] at hmem
      subst hmem; exact Finset.mem_insert_self _ _
    · simp only [hw, ↓reduceIte, Finset.mem_singleton, Capture.tvar.injEq] at hmem
      subst hmem
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw, mem_fvTm_iff.mpr hθ⟩)
  | tbvar _ | cvar _ | cbvar _ => simp at hmem

theorem fvCapt_substTmVar_eq (C : CaptureSet Var) (x y : Var) :
    (C.substTmVar x y).fvCapt = C.fvCapt := by
  ext c
  simp only [mem_fvCapt_iff, mem_substTmVar_iff]
  constructor
  · rintro ⟨θ, hθ, hmem⟩
    cases θ with
    | cvar d =>
      simp only [Finset.mem_singleton, Capture.cvar.injEq] at hmem
      subst hmem; exact hθ
    | tvar w => by_cases hw : w = x <;> simp [hw] at hmem
    | tbvar _ | cbvar _ => simp at hmem
  · intro hc; exact ⟨.cvar c, hc, by simp⟩

theorem fvTm_substCapt_subset (C D : CaptureSet Var) (c : Var) :
    (C.substCapt c D).fvTm ⊆ C.fvTm ∪ D.fvTm := by
  intro x hx
  rw [mem_fvTm_iff, mem_substCapt_iff] at hx
  rcases hx with ⟨θ, hθ, hmem⟩
  cases θ with
  | tvar w =>
    simp only [Finset.mem_singleton, Capture.tvar.injEq] at hmem
    subst hmem; exact Finset.mem_union_left _ (mem_fvTm_iff.mpr hθ)
  | cvar d =>
    by_cases hd : d = c
    · simp only [hd, ↓reduceIte] at hmem
      exact Finset.mem_union_right _ (mem_fvTm_iff.mpr hmem)
    · simp [hd] at hmem
  | tbvar _ | cbvar _ => simp at hmem

theorem fvCapt_substCapt_subset (C D : CaptureSet Var) (c : Var) :
    (C.substCapt c D).fvCapt ⊆ C.fvCapt.erase c ∪ D.fvCapt := by
  intro d hd
  rw [mem_fvCapt_iff, mem_substCapt_iff] at hd
  rcases hd with ⟨θ, hθ, hmem⟩
  cases θ with
  | cvar e =>
    by_cases he : e = c
    · simp only [he, ↓reduceIte] at hmem
      exact Finset.mem_union_right _ (mem_fvCapt_iff.mpr hmem)
    · simp only [he, ↓reduceIte, Finset.mem_singleton, Capture.cvar.injEq] at hmem
      subst hmem
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he, mem_fvCapt_iff.mpr hθ⟩)
  | tvar _ | tbvar _ | cbvar _ => simp at hmem

end CaptureSet

/-! ### `CaptureBound` Free-Variable Lemmas -/

namespace CaptureBound

theorem fvTm_openTmVar_subset (B : CaptureBound Var) (k : ℕ) (y : Var) :
    (B.openTmVar k y).fvTm ⊆ insert y B.fvTm := by
  cases B with
  | star => simp
  | set C => exact C.fvTm_openTmVar_subset k y

theorem subset_fvTm_openTmVar (B : CaptureBound Var) (k : ℕ) (y : Var) :
    B.fvTm ⊆ (B.openTmVar k y).fvTm := by
  cases B with
  | star => simp
  | set C => exact C.subset_fvTm_openTmVar k y

theorem fvCapt_openTmVar_eq (B : CaptureBound Var) (k : ℕ) (y : Var) :
    (B.openTmVar k y).fvCapt = B.fvCapt := by
  cases B with
  | star => rfl
  | set C => exact C.fvCapt_openTmVar_eq k y

theorem fvTm_openCapt_subset (B : CaptureBound Var) (D : CaptureSet Var) (k : ℕ) :
    (B.openCapt k D).fvTm ⊆ B.fvTm ∪ D.fvTm := by
  cases B with
  | star => simp
  | set C => exact C.fvTm_openCapt_subset D k

theorem subset_fvTm_openCapt (B : CaptureBound Var) (D : CaptureSet Var) (k : ℕ) :
    B.fvTm ⊆ (B.openCapt k D).fvTm := by
  cases B with
  | star => simp
  | set C => exact C.subset_fvTm_openCapt D k

theorem fvCapt_openCapt_subset (B : CaptureBound Var) (D : CaptureSet Var) (k : ℕ) :
    (B.openCapt k D).fvCapt ⊆ B.fvCapt ∪ D.fvCapt := by
  cases B with
  | star => simp
  | set C => exact C.fvCapt_openCapt_subset D k

theorem subset_fvCapt_openCapt (B : CaptureBound Var) (D : CaptureSet Var) (k : ℕ) :
    B.fvCapt ⊆ (B.openCapt k D).fvCapt := by
  cases B with
  | star => simp
  | set C => exact C.subset_fvCapt_openCapt D k

theorem fvTm_substTmVar_subset (B : CaptureBound Var) (x y : Var) :
    (B.substTmVar x y).fvTm ⊆ insert y (B.fvTm.erase x) := by
  cases B with
  | star => simp
  | set C => exact C.fvTm_substTmVar_subset x y

theorem fvCapt_substTmVar_eq (B : CaptureBound Var) (x y : Var) :
    (B.substTmVar x y).fvCapt = B.fvCapt := by
  cases B with
  | star => rfl
  | set C => exact C.fvCapt_substTmVar_eq x y

theorem fvTm_substCapt_subset (B : CaptureBound Var) (D : CaptureSet Var) (c : Var) :
    (B.substCapt c D).fvTm ⊆ B.fvTm ∪ D.fvTm := by
  cases B with
  | star => simp
  | set C => exact C.fvTm_substCapt_subset D c

theorem fvCapt_substCapt_subset (B : CaptureBound Var) (D : CaptureSet Var) (c : Var) :
    (B.substCapt c D).fvCapt ⊆ B.fvCapt.erase c ∪ D.fvCapt := by
  cases B with
  | star => simp
  | set C => exact C.fvCapt_substCapt_subset D c

end CaptureBound

/-! ### Type Free-Variable Lemmas -/

mutual
  theorem ShapeType.fvTm_openTmVar_subset (S : ShapeType Var) (k : ℕ) (y : Var) :
      (S.openTmVar k y).fvTm ⊆ insert y S.fvTm := by
    cases S with
    | top | bvar _ | fvar _ => simp
    | allTerm T E =>
      exact Finset.union_subset
        ((T.fvTm_openTmVar_subset k y).trans
          (Finset.insert_subset_insert y Finset.subset_union_left))
        ((E.fvTm_openTmVar_subset (k + 1) y).trans
          (Finset.insert_subset_insert y Finset.subset_union_right))
    | allType S E =>
      exact Finset.union_subset
        ((S.fvTm_openTmVar_subset k y).trans
          (Finset.insert_subset_insert y Finset.subset_union_left))
        ((E.fvTm_openTmVar_subset k y).trans
          (Finset.insert_subset_insert y Finset.subset_union_right))
    | allCapt B E =>
      exact Finset.union_subset
        ((B.fvTm_openTmVar_subset k y).trans
          (Finset.insert_subset_insert y Finset.subset_union_left))
        ((E.fvTm_openTmVar_subset k y).trans
          (Finset.insert_subset_insert y Finset.subset_union_right))

  theorem CaptType.fvTm_openTmVar_subset (T : CaptType Var) (k : ℕ) (y : Var) :
      (T.openTmVar k y).fvTm ⊆ insert y T.fvTm := by
    cases T with
    | mk S C =>
      exact Finset.union_subset
        ((S.fvTm_openTmVar_subset k y).trans
          (Finset.insert_subset_insert y Finset.subset_union_left))
        ((C.fvTm_openTmVar_subset k y).trans
          (Finset.insert_subset_insert y Finset.subset_union_right))

  theorem ExistType.fvTm_openTmVar_subset (E : ExistType Var) (k : ℕ) (y : Var) :
      (E.openTmVar k y).fvTm ⊆ insert y E.fvTm := by
    cases E with
    | ty T => exact T.fvTm_openTmVar_subset k y
    | ex T => exact T.fvTm_openTmVar_subset k y
end

mutual
  theorem ShapeType.subset_fvTm_openTmVar (S : ShapeType Var) (k : ℕ) (y : Var) :
      S.fvTm ⊆ (S.openTmVar k y).fvTm := by
    cases S with
    | top | bvar _ | fvar _ => simp
    | allTerm T E =>
      exact Finset.union_subset_union
        (T.subset_fvTm_openTmVar k y) (E.subset_fvTm_openTmVar (k + 1) y)
    | allType S E =>
      exact Finset.union_subset_union
        (S.subset_fvTm_openTmVar k y) (E.subset_fvTm_openTmVar k y)
    | allCapt B E =>
      exact Finset.union_subset_union
        (B.subset_fvTm_openTmVar k y) (E.subset_fvTm_openTmVar k y)

  theorem CaptType.subset_fvTm_openTmVar (T : CaptType Var) (k : ℕ) (y : Var) :
      T.fvTm ⊆ (T.openTmVar k y).fvTm := by
    cases T with
    | mk S C =>
      exact Finset.union_subset_union
        (S.subset_fvTm_openTmVar k y) (C.subset_fvTm_openTmVar k y)

  theorem ExistType.subset_fvTm_openTmVar (E : ExistType Var) (k : ℕ) (y : Var) :
      E.fvTm ⊆ (E.openTmVar k y).fvTm := by
    cases E with
    | ty T => exact T.subset_fvTm_openTmVar k y
    | ex T => exact T.subset_fvTm_openTmVar k y
end

mutual
  theorem ShapeType.fvTy_openTmVar_eq (S : ShapeType Var) (k : ℕ) (y : Var) :
      (S.openTmVar k y).fvTy = S.fvTy := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [T.fvTy_openTmVar_eq, E.fvTy_openTmVar_eq]
    | allType S E =>
      simp [S.fvTy_openTmVar_eq, E.fvTy_openTmVar_eq]
    | allCapt B E =>
      simp [E.fvTy_openTmVar_eq]

  theorem CaptType.fvTy_openTmVar_eq (T : CaptType Var) (k : ℕ) (y : Var) :
      (T.openTmVar k y).fvTy = T.fvTy := by
    cases T with
    | mk S C => simp [S.fvTy_openTmVar_eq]

  theorem ExistType.fvTy_openTmVar_eq (E : ExistType Var) (k : ℕ) (y : Var) :
      (E.openTmVar k y).fvTy = E.fvTy := by
    cases E with
    | ty T => exact T.fvTy_openTmVar_eq k y
    | ex T => exact T.fvTy_openTmVar_eq k y
end

mutual
  theorem ShapeType.fvCapt_openTmVar_eq (S : ShapeType Var) (k : ℕ) (y : Var) :
      (S.openTmVar k y).fvCapt = S.fvCapt := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [T.fvCapt_openTmVar_eq, E.fvCapt_openTmVar_eq]
    | allType S E =>
      simp [S.fvCapt_openTmVar_eq, E.fvCapt_openTmVar_eq]
    | allCapt B E =>
      simp [B.fvCapt_openTmVar_eq, E.fvCapt_openTmVar_eq]

  theorem CaptType.fvCapt_openTmVar_eq (T : CaptType Var) (k : ℕ) (y : Var) :
      (T.openTmVar k y).fvCapt = T.fvCapt := by
    cases T with
    | mk S C =>
      simp [S.fvCapt_openTmVar_eq, C.fvCapt_openTmVar_eq]

  theorem ExistType.fvCapt_openTmVar_eq (E : ExistType Var) (k : ℕ) (y : Var) :
      (E.openTmVar k y).fvCapt = E.fvCapt := by
    cases E with
    | ty T => exact T.fvCapt_openTmVar_eq k y
    | ex T => exact T.fvCapt_openTmVar_eq k y
end

mutual
  theorem ShapeType.fvTm_openTy_subset (S S₀ : ShapeType Var) (k : ℕ) :
      (S.openTy k S₀).fvTm ⊆ S.fvTm ∪ S₀.fvTm := by
    cases S with
    | top | fvar _ => simp
    | bvar i => by_cases h : i = k <;> simp [h]
    | allTerm T E =>
      exact Finset.union_subset
        ((T.fvTm_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvTm_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allType S E =>
      exact Finset.union_subset
        ((S.fvTm_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvTm_openTy_subset S₀ (k + 1)).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allCapt B E =>
      exact Finset.union_subset
        (Finset.subset_union_left.trans Finset.subset_union_left)
        ((E.fvTm_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_right))

  theorem CaptType.fvTm_openTy_subset (T : CaptType Var) (S₀ : ShapeType Var) (k : ℕ) :
      (T.openTy k S₀).fvTm ⊆ T.fvTm ∪ S₀.fvTm := by
    cases T with
    | mk S C =>
      exact Finset.union_subset
        ((S.fvTm_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        (Finset.subset_union_right.trans Finset.subset_union_left)

  theorem ExistType.fvTm_openTy_subset (E : ExistType Var) (S₀ : ShapeType Var) (k : ℕ) :
      (E.openTy k S₀).fvTm ⊆ E.fvTm ∪ S₀.fvTm := by
    cases E with
    | ty T => exact T.fvTm_openTy_subset S₀ k
    | ex T => exact T.fvTm_openTy_subset S₀ k
end

mutual
  theorem ShapeType.subset_fvTm_openTy (S S₀ : ShapeType Var) (k : ℕ) :
      S.fvTm ⊆ (S.openTy k S₀).fvTm := by
    cases S with
    | top | bvar _ | fvar _ => simp
    | allTerm T E =>
      exact Finset.union_subset_union (T.subset_fvTm_openTy S₀ k) (E.subset_fvTm_openTy S₀ k)
    | allType S E =>
      exact Finset.union_subset_union
        (S.subset_fvTm_openTy S₀ k) (E.subset_fvTm_openTy S₀ (k + 1))
    | allCapt B E =>
      exact Finset.union_subset_union Finset.Subset.rfl (E.subset_fvTm_openTy S₀ k)

  theorem CaptType.subset_fvTm_openTy (T : CaptType Var) (S₀ : ShapeType Var) (k : ℕ) :
      T.fvTm ⊆ (T.openTy k S₀).fvTm := by
    cases T with
    | mk S C => exact Finset.union_subset_union (S.subset_fvTm_openTy S₀ k) Finset.Subset.rfl

  theorem ExistType.subset_fvTm_openTy (E : ExistType Var) (S₀ : ShapeType Var) (k : ℕ) :
      E.fvTm ⊆ (E.openTy k S₀).fvTm := by
    cases E with
    | ty T => exact T.subset_fvTm_openTy S₀ k
    | ex T => exact T.subset_fvTm_openTy S₀ k
end

mutual
  theorem ShapeType.fvTy_openTy_subset (S S₀ : ShapeType Var) (k : ℕ) :
      (S.openTy k S₀).fvTy ⊆ S.fvTy ∪ S₀.fvTy := by
    cases S with
    | top | fvar _ => simp
    | bvar i => by_cases h : i = k <;> simp [h]
    | allTerm T E =>
      exact Finset.union_subset
        ((T.fvTy_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvTy_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allType S E =>
      exact Finset.union_subset
        ((S.fvTy_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvTy_openTy_subset S₀ (k + 1)).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allCapt B E => exact E.fvTy_openTy_subset S₀ k

  theorem CaptType.fvTy_openTy_subset (T : CaptType Var) (S₀ : ShapeType Var) (k : ℕ) :
      (T.openTy k S₀).fvTy ⊆ T.fvTy ∪ S₀.fvTy := by
    cases T with
    | mk S C => exact S.fvTy_openTy_subset S₀ k

  theorem ExistType.fvTy_openTy_subset (E : ExistType Var) (S₀ : ShapeType Var) (k : ℕ) :
      (E.openTy k S₀).fvTy ⊆ E.fvTy ∪ S₀.fvTy := by
    cases E with
    | ty T => exact T.fvTy_openTy_subset S₀ k
    | ex T => exact T.fvTy_openTy_subset S₀ k
end

mutual
  theorem ShapeType.subset_fvTy_openTy (S S₀ : ShapeType Var) (k : ℕ) :
      S.fvTy ⊆ (S.openTy k S₀).fvTy := by
    cases S with
    | top | bvar _ | fvar _ => simp
    | allTerm T E =>
      exact Finset.union_subset_union (T.subset_fvTy_openTy S₀ k) (E.subset_fvTy_openTy S₀ k)
    | allType S E =>
      exact Finset.union_subset_union
        (S.subset_fvTy_openTy S₀ k) (E.subset_fvTy_openTy S₀ (k + 1))
    | allCapt B E => exact E.subset_fvTy_openTy S₀ k

  theorem CaptType.subset_fvTy_openTy (T : CaptType Var) (S₀ : ShapeType Var) (k : ℕ) :
      T.fvTy ⊆ (T.openTy k S₀).fvTy := by
    cases T with
    | mk S C => exact S.subset_fvTy_openTy S₀ k

  theorem ExistType.subset_fvTy_openTy (E : ExistType Var) (S₀ : ShapeType Var) (k : ℕ) :
      E.fvTy ⊆ (E.openTy k S₀).fvTy := by
    cases E with
    | ty T => exact T.subset_fvTy_openTy S₀ k
    | ex T => exact T.subset_fvTy_openTy S₀ k
end

mutual
  theorem ShapeType.fvCapt_openTy_subset (S S₀ : ShapeType Var) (k : ℕ) :
      (S.openTy k S₀).fvCapt ⊆ S.fvCapt ∪ S₀.fvCapt := by
    cases S with
    | top | fvar _ => simp
    | bvar i => by_cases h : i = k <;> simp [h]
    | allTerm T E =>
      exact Finset.union_subset
        ((T.fvCapt_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvCapt_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allType S E =>
      exact Finset.union_subset
        ((S.fvCapt_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvCapt_openTy_subset S₀ (k + 1)).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allCapt B E =>
      exact Finset.union_subset
        (Finset.subset_union_left.trans Finset.subset_union_left)
        ((E.fvCapt_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_right))

  theorem CaptType.fvCapt_openTy_subset (T : CaptType Var) (S₀ : ShapeType Var) (k : ℕ) :
      (T.openTy k S₀).fvCapt ⊆ T.fvCapt ∪ S₀.fvCapt := by
    cases T with
    | mk S C =>
      exact Finset.union_subset
        ((S.fvCapt_openTy_subset S₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        (Finset.subset_union_right.trans Finset.subset_union_left)

  theorem ExistType.fvCapt_openTy_subset (E : ExistType Var) (S₀ : ShapeType Var) (k : ℕ) :
      (E.openTy k S₀).fvCapt ⊆ E.fvCapt ∪ S₀.fvCapt := by
    cases E with
    | ty T => exact T.fvCapt_openTy_subset S₀ k
    | ex T => exact T.fvCapt_openTy_subset S₀ k
end

mutual
  theorem ShapeType.subset_fvCapt_openTy (S S₀ : ShapeType Var) (k : ℕ) :
      S.fvCapt ⊆ (S.openTy k S₀).fvCapt := by
    cases S with
    | top | bvar _ | fvar _ => simp
    | allTerm T E =>
      exact Finset.union_subset_union (T.subset_fvCapt_openTy S₀ k) (E.subset_fvCapt_openTy S₀ k)
    | allType S E =>
      exact Finset.union_subset_union
        (S.subset_fvCapt_openTy S₀ k) (E.subset_fvCapt_openTy S₀ (k + 1))
    | allCapt B E =>
      exact Finset.union_subset_union Finset.Subset.rfl (E.subset_fvCapt_openTy S₀ k)

  theorem CaptType.subset_fvCapt_openTy (T : CaptType Var) (S₀ : ShapeType Var) (k : ℕ) :
      T.fvCapt ⊆ (T.openTy k S₀).fvCapt := by
    cases T with
    | mk S C => exact Finset.union_subset_union (S.subset_fvCapt_openTy S₀ k) Finset.Subset.rfl

  theorem ExistType.subset_fvCapt_openTy (E : ExistType Var) (S₀ : ShapeType Var) (k : ℕ) :
      E.fvCapt ⊆ (E.openTy k S₀).fvCapt := by
    cases E with
    | ty T => exact T.subset_fvCapt_openTy S₀ k
    | ex T => exact T.subset_fvCapt_openTy S₀ k
end

mutual
  theorem ShapeType.fvTm_openCapt_subset (S : ShapeType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      (S.openCapt k C₀).fvTm ⊆ S.fvTm ∪ C₀.fvTm := by
    cases S with
    | top | bvar _ | fvar _ => simp
    | allTerm T E =>
      exact Finset.union_subset
        ((T.fvTm_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvTm_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allType S E =>
      exact Finset.union_subset
        ((S.fvTm_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvTm_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allCapt B E =>
      exact Finset.union_subset
        ((B.fvTm_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvTm_openCapt_subset C₀ (k + 1)).trans
          (Finset.union_subset_union_left Finset.subset_union_right))

  theorem CaptType.fvTm_openCapt_subset (T : CaptType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      (T.openCapt k C₀).fvTm ⊆ T.fvTm ∪ C₀.fvTm := by
    cases T with
    | mk S C =>
      exact Finset.union_subset
        ((S.fvTm_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((C.fvTm_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_right))

  theorem ExistType.fvTm_openCapt_subset (E : ExistType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      (E.openCapt k C₀).fvTm ⊆ E.fvTm ∪ C₀.fvTm := by
    cases E with
    | ty T => exact T.fvTm_openCapt_subset C₀ k
    | ex T => exact T.fvTm_openCapt_subset C₀ (k + 1)
end

mutual
  theorem ShapeType.subset_fvTm_openCapt (S : ShapeType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      S.fvTm ⊆ (S.openCapt k C₀).fvTm := by
    cases S with
    | top | bvar _ | fvar _ => simp
    | allTerm T E =>
      exact Finset.union_subset_union (T.subset_fvTm_openCapt C₀ k) (E.subset_fvTm_openCapt C₀ k)
    | allType S E =>
      exact Finset.union_subset_union (S.subset_fvTm_openCapt C₀ k) (E.subset_fvTm_openCapt C₀ k)
    | allCapt B E =>
      exact Finset.union_subset_union
        (B.subset_fvTm_openCapt C₀ k) (E.subset_fvTm_openCapt C₀ (k + 1))

  theorem CaptType.subset_fvTm_openCapt (T : CaptType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      T.fvTm ⊆ (T.openCapt k C₀).fvTm := by
    cases T with
    | mk S C =>
      exact Finset.union_subset_union (S.subset_fvTm_openCapt C₀ k) (C.subset_fvTm_openCapt C₀ k)

  theorem ExistType.subset_fvTm_openCapt (E : ExistType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      E.fvTm ⊆ (E.openCapt k C₀).fvTm := by
    cases E with
    | ty T => exact T.subset_fvTm_openCapt C₀ k
    | ex T => exact T.subset_fvTm_openCapt C₀ (k + 1)
end

mutual
  theorem ShapeType.fvTy_openCapt_eq (S : ShapeType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      (S.openCapt k C₀).fvTy = S.fvTy := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [T.fvTy_openCapt_eq, E.fvTy_openCapt_eq]
    | allType S E =>
      simp [S.fvTy_openCapt_eq, E.fvTy_openCapt_eq]
    | allCapt B E =>
      simp [E.fvTy_openCapt_eq]

  theorem CaptType.fvTy_openCapt_eq (T : CaptType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      (T.openCapt k C₀).fvTy = T.fvTy := by
    cases T with
    | mk S C => simp [S.fvTy_openCapt_eq]

  theorem ExistType.fvTy_openCapt_eq (E : ExistType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      (E.openCapt k C₀).fvTy = E.fvTy := by
    cases E with
    | ty T => exact T.fvTy_openCapt_eq C₀ k
    | ex T => exact T.fvTy_openCapt_eq C₀ (k + 1)
end

mutual
  theorem ShapeType.fvCapt_openCapt_subset (S : ShapeType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      (S.openCapt k C₀).fvCapt ⊆ S.fvCapt ∪ C₀.fvCapt := by
    cases S with
    | top | bvar _ | fvar _ => simp
    | allTerm T E =>
      exact Finset.union_subset
        ((T.fvCapt_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvCapt_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allType S E =>
      exact Finset.union_subset
        ((S.fvCapt_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvCapt_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allCapt B E =>
      exact Finset.union_subset
        ((B.fvCapt_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvCapt_openCapt_subset C₀ (k + 1)).trans
          (Finset.union_subset_union_left Finset.subset_union_right))

  theorem CaptType.fvCapt_openCapt_subset (T : CaptType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      (T.openCapt k C₀).fvCapt ⊆ T.fvCapt ∪ C₀.fvCapt := by
    cases T with
    | mk S C =>
      exact Finset.union_subset
        ((S.fvCapt_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((C.fvCapt_openCapt_subset C₀ k).trans
          (Finset.union_subset_union_left Finset.subset_union_right))

  theorem ExistType.fvCapt_openCapt_subset (E : ExistType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      (E.openCapt k C₀).fvCapt ⊆ E.fvCapt ∪ C₀.fvCapt := by
    cases E with
    | ty T => exact T.fvCapt_openCapt_subset C₀ k
    | ex T => exact T.fvCapt_openCapt_subset C₀ (k + 1)
end

mutual
  theorem ShapeType.subset_fvCapt_openCapt (S : ShapeType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      S.fvCapt ⊆ (S.openCapt k C₀).fvCapt := by
    cases S with
    | top | bvar _ | fvar _ => simp
    | allTerm T E =>
      exact Finset.union_subset_union
        (T.subset_fvCapt_openCapt C₀ k) (E.subset_fvCapt_openCapt C₀ k)
    | allType S E =>
      exact Finset.union_subset_union
        (S.subset_fvCapt_openCapt C₀ k) (E.subset_fvCapt_openCapt C₀ k)
    | allCapt B E =>
      exact Finset.union_subset_union
        (B.subset_fvCapt_openCapt C₀ k) (E.subset_fvCapt_openCapt C₀ (k + 1))

  theorem CaptType.subset_fvCapt_openCapt (T : CaptType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      T.fvCapt ⊆ (T.openCapt k C₀).fvCapt := by
    cases T with
    | mk S C =>
      exact Finset.union_subset_union
        (S.subset_fvCapt_openCapt C₀ k) (C.subset_fvCapt_openCapt C₀ k)

  theorem ExistType.subset_fvCapt_openCapt (E : ExistType Var) (C₀ : CaptureSet Var) (k : ℕ) :
      E.fvCapt ⊆ (E.openCapt k C₀).fvCapt := by
    cases E with
    | ty T => exact T.subset_fvCapt_openCapt C₀ k
    | ex T => exact T.subset_fvCapt_openCapt C₀ (k + 1)
end

mutual
  theorem ShapeType.fvTm_substTmVar_subset (S : ShapeType Var) (x y : Var) :
      (S.substTmVar x y).fvTm ⊆ insert y (S.fvTm.erase x) := by
    cases S with
    | top | bvar _ | fvar _ => simp
    | allTerm T E =>
      exact Finset.union_subset
        ((T.fvTm_substTmVar_subset x y).trans
          (Finset.insert_subset_insert y (erase_union_subset_left x)))
        ((E.fvTm_substTmVar_subset x y).trans
          (Finset.insert_subset_insert y (erase_union_subset_right x)))
    | allType S E =>
      exact Finset.union_subset
        ((S.fvTm_substTmVar_subset x y).trans
          (Finset.insert_subset_insert y (erase_union_subset_left x)))
        ((E.fvTm_substTmVar_subset x y).trans
          (Finset.insert_subset_insert y (erase_union_subset_right x)))
    | allCapt B E =>
      exact Finset.union_subset
        ((B.fvTm_substTmVar_subset x y).trans
          (Finset.insert_subset_insert y (erase_union_subset_left x)))
        ((E.fvTm_substTmVar_subset x y).trans
          (Finset.insert_subset_insert y (erase_union_subset_right x)))

  theorem CaptType.fvTm_substTmVar_subset (T : CaptType Var) (x y : Var) :
      (T.substTmVar x y).fvTm ⊆ insert y (T.fvTm.erase x) := by
    cases T with
    | mk S C =>
      exact Finset.union_subset
        ((S.fvTm_substTmVar_subset x y).trans
          (Finset.insert_subset_insert y (erase_union_subset_left x)))
        ((C.fvTm_substTmVar_subset x y).trans
          (Finset.insert_subset_insert y (erase_union_subset_right x)))

  theorem ExistType.fvTm_substTmVar_subset (E : ExistType Var) (x y : Var) :
      (E.substTmVar x y).fvTm ⊆ insert y (E.fvTm.erase x) := by
    cases E with
    | ty T => exact T.fvTm_substTmVar_subset x y
    | ex T => exact T.fvTm_substTmVar_subset x y
end

mutual
  theorem ShapeType.fvTy_substTmVar_eq (S : ShapeType Var) (x y : Var) :
      (S.substTmVar x y).fvTy = S.fvTy := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [T.fvTy_substTmVar_eq, E.fvTy_substTmVar_eq]
    | allType S E =>
      simp [S.fvTy_substTmVar_eq, E.fvTy_substTmVar_eq]
    | allCapt B E =>
      simp [E.fvTy_substTmVar_eq]

  theorem CaptType.fvTy_substTmVar_eq (T : CaptType Var) (x y : Var) :
      (T.substTmVar x y).fvTy = T.fvTy := by
    cases T with
    | mk S C => simp [S.fvTy_substTmVar_eq]

  theorem ExistType.fvTy_substTmVar_eq (E : ExistType Var) (x y : Var) :
      (E.substTmVar x y).fvTy = E.fvTy := by
    cases E with
    | ty T => exact T.fvTy_substTmVar_eq x y
    | ex T => exact T.fvTy_substTmVar_eq x y
end

mutual
  theorem ShapeType.fvCapt_substTmVar_eq (S : ShapeType Var) (x y : Var) :
      (S.substTmVar x y).fvCapt = S.fvCapt := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [T.fvCapt_substTmVar_eq, E.fvCapt_substTmVar_eq]
    | allType S E =>
      simp [S.fvCapt_substTmVar_eq, E.fvCapt_substTmVar_eq]
    | allCapt B E =>
      simp [B.fvCapt_substTmVar_eq, E.fvCapt_substTmVar_eq]

  theorem CaptType.fvCapt_substTmVar_eq (T : CaptType Var) (x y : Var) :
      (T.substTmVar x y).fvCapt = T.fvCapt := by
    cases T with
    | mk S C =>
      simp [S.fvCapt_substTmVar_eq, C.fvCapt_substTmVar_eq]

  theorem ExistType.fvCapt_substTmVar_eq (E : ExistType Var) (x y : Var) :
      (E.substTmVar x y).fvCapt = E.fvCapt := by
    cases E with
    | ty T => exact T.fvCapt_substTmVar_eq x y
    | ex T => exact T.fvCapt_substTmVar_eq x y
end

mutual
  theorem ShapeType.fvTm_substTy_subset (S S₀ : ShapeType Var) (X : Var) :
      (S.substTy X S₀).fvTm ⊆ S.fvTm ∪ S₀.fvTm := by
    cases S with
    | top | bvar _ => simp
    | fvar Y => by_cases h : Y = X <;> simp [h]
    | allTerm T E =>
      exact Finset.union_subset
        ((T.fvTm_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvTm_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allType S E =>
      exact Finset.union_subset
        ((S.fvTm_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvTm_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allCapt B E =>
      exact Finset.union_subset
        (Finset.subset_union_left.trans Finset.subset_union_left)
        ((E.fvTm_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left Finset.subset_union_right))

  theorem CaptType.fvTm_substTy_subset (T : CaptType Var) (S₀ : ShapeType Var) (X : Var) :
      (T.substTy X S₀).fvTm ⊆ T.fvTm ∪ S₀.fvTm := by
    cases T with
    | mk S C =>
      exact Finset.union_subset
        ((S.fvTm_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        (Finset.subset_union_right.trans Finset.subset_union_left)

  theorem ExistType.fvTm_substTy_subset (E : ExistType Var) (S₀ : ShapeType Var) (X : Var) :
      (E.substTy X S₀).fvTm ⊆ E.fvTm ∪ S₀.fvTm := by
    cases E with
    | ty T => exact T.fvTm_substTy_subset S₀ X
    | ex T => exact T.fvTm_substTy_subset S₀ X
end

mutual
  theorem ShapeType.fvTy_substTy_subset (S S₀ : ShapeType Var) (X : Var) :
      (S.substTy X S₀).fvTy ⊆ S.fvTy.erase X ∪ S₀.fvTy := by
    cases S with
    | top | bvar _ => simp
    | fvar Y =>
      by_cases h : Y = X
      · simp [h]
      · intro Z hZ
        simp only [ShapeType.substTy, h, ↓reduceIte, ShapeType.fvTy, Finset.mem_singleton] at hZ
        subst hZ
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, Finset.mem_singleton_self _⟩)
    | allTerm T E =>
      exact Finset.union_subset
        ((T.fvTy_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left (erase_union_subset_left X)))
        ((E.fvTy_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left (erase_union_subset_right X)))
    | allType S E =>
      exact Finset.union_subset
        ((S.fvTy_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left (erase_union_subset_left X)))
        ((E.fvTy_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left (erase_union_subset_right X)))
    | allCapt B E => exact E.fvTy_substTy_subset S₀ X

  theorem CaptType.fvTy_substTy_subset (T : CaptType Var) (S₀ : ShapeType Var) (X : Var) :
      (T.substTy X S₀).fvTy ⊆ T.fvTy.erase X ∪ S₀.fvTy := by
    cases T with
    | mk S C => exact S.fvTy_substTy_subset S₀ X

  theorem ExistType.fvTy_substTy_subset (E : ExistType Var) (S₀ : ShapeType Var) (X : Var) :
      (E.substTy X S₀).fvTy ⊆ E.fvTy.erase X ∪ S₀.fvTy := by
    cases E with
    | ty T => exact T.fvTy_substTy_subset S₀ X
    | ex T => exact T.fvTy_substTy_subset S₀ X
end

mutual
  theorem ShapeType.fvCapt_substTy_subset (S S₀ : ShapeType Var) (X : Var) :
      (S.substTy X S₀).fvCapt ⊆ S.fvCapt ∪ S₀.fvCapt := by
    cases S with
    | top | bvar _ => simp
    | fvar Y => by_cases h : Y = X <;> simp [h]
    | allTerm T E =>
      exact Finset.union_subset
        ((T.fvCapt_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvCapt_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allType S E =>
      exact Finset.union_subset
        ((S.fvCapt_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvCapt_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allCapt B E =>
      exact Finset.union_subset
        (Finset.subset_union_left.trans Finset.subset_union_left)
        ((E.fvCapt_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left Finset.subset_union_right))

  theorem CaptType.fvCapt_substTy_subset (T : CaptType Var) (S₀ : ShapeType Var) (X : Var) :
      (T.substTy X S₀).fvCapt ⊆ T.fvCapt ∪ S₀.fvCapt := by
    cases T with
    | mk S C =>
      exact Finset.union_subset
        ((S.fvCapt_substTy_subset S₀ X).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        (Finset.subset_union_right.trans Finset.subset_union_left)

  theorem ExistType.fvCapt_substTy_subset (E : ExistType Var) (S₀ : ShapeType Var) (X : Var) :
      (E.substTy X S₀).fvCapt ⊆ E.fvCapt ∪ S₀.fvCapt := by
    cases E with
    | ty T => exact T.fvCapt_substTy_subset S₀ X
    | ex T => exact T.fvCapt_substTy_subset S₀ X
end

mutual
  theorem ShapeType.fvTm_substCapt_subset (S : ShapeType Var) (C₀ : CaptureSet Var) (c : Var) :
      (S.substCapt c C₀).fvTm ⊆ S.fvTm ∪ C₀.fvTm := by
    cases S with
    | top | bvar _ | fvar _ => simp
    | allTerm T E =>
      exact Finset.union_subset
        ((T.fvTm_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvTm_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allType S E =>
      exact Finset.union_subset
        ((S.fvTm_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvTm_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
    | allCapt B E =>
      exact Finset.union_subset
        ((B.fvTm_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((E.fvTm_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left Finset.subset_union_right))

  theorem CaptType.fvTm_substCapt_subset (T : CaptType Var) (C₀ : CaptureSet Var) (c : Var) :
      (T.substCapt c C₀).fvTm ⊆ T.fvTm ∪ C₀.fvTm := by
    cases T with
    | mk S C =>
      exact Finset.union_subset
        ((S.fvTm_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((C.fvTm_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left Finset.subset_union_right))

  theorem ExistType.fvTm_substCapt_subset (E : ExistType Var) (C₀ : CaptureSet Var) (c : Var) :
      (E.substCapt c C₀).fvTm ⊆ E.fvTm ∪ C₀.fvTm := by
    cases E with
    | ty T => exact T.fvTm_substCapt_subset C₀ c
    | ex T => exact T.fvTm_substCapt_subset C₀ c
end

mutual
  theorem ShapeType.fvTy_substCapt_eq (S : ShapeType Var) (C₀ : CaptureSet Var) (c : Var) :
      (S.substCapt c C₀).fvTy = S.fvTy := by
    cases S with
    | top | bvar _ | fvar _ => rfl
    | allTerm T E =>
      simp [T.fvTy_substCapt_eq, E.fvTy_substCapt_eq]
    | allType S E =>
      simp [S.fvTy_substCapt_eq, E.fvTy_substCapt_eq]
    | allCapt B E =>
      simp [E.fvTy_substCapt_eq]

  theorem CaptType.fvTy_substCapt_eq (T : CaptType Var) (C₀ : CaptureSet Var) (c : Var) :
      (T.substCapt c C₀).fvTy = T.fvTy := by
    cases T with
    | mk S C => simp [S.fvTy_substCapt_eq]

  theorem ExistType.fvTy_substCapt_eq (E : ExistType Var) (C₀ : CaptureSet Var) (c : Var) :
      (E.substCapt c C₀).fvTy = E.fvTy := by
    cases E with
    | ty T => exact T.fvTy_substCapt_eq C₀ c
    | ex T => exact T.fvTy_substCapt_eq C₀ c
end

mutual
  theorem ShapeType.fvCapt_substCapt_subset (S : ShapeType Var) (C₀ : CaptureSet Var) (c : Var) :
      (S.substCapt c C₀).fvCapt ⊆ S.fvCapt.erase c ∪ C₀.fvCapt := by
    cases S with
    | top | bvar _ | fvar _ => simp
    | allTerm T E =>
      exact Finset.union_subset
        ((T.fvCapt_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left (erase_union_subset_left c)))
        ((E.fvCapt_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left (erase_union_subset_right c)))
    | allType S E =>
      exact Finset.union_subset
        ((S.fvCapt_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left (erase_union_subset_left c)))
        ((E.fvCapt_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left (erase_union_subset_right c)))
    | allCapt B E =>
      exact Finset.union_subset
        ((B.fvCapt_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left (erase_union_subset_left c)))
        ((E.fvCapt_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left (erase_union_subset_right c)))

  theorem CaptType.fvCapt_substCapt_subset (T : CaptType Var) (C₀ : CaptureSet Var) (c : Var) :
      (T.substCapt c C₀).fvCapt ⊆ T.fvCapt.erase c ∪ C₀.fvCapt := by
    cases T with
    | mk S C =>
      exact Finset.union_subset
        ((S.fvCapt_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left (erase_union_subset_left c)))
        ((C.fvCapt_substCapt_subset C₀ c).trans
          (Finset.union_subset_union_left (erase_union_subset_right c)))

  theorem ExistType.fvCapt_substCapt_subset (E : ExistType Var) (C₀ : CaptureSet Var) (c : Var) :
      (E.substCapt c C₀).fvCapt ⊆ E.fvCapt.erase c ∪ C₀.fvCapt := by
    cases E with
    | ty T => exact T.fvCapt_substCapt_subset C₀ c
    | ex T => exact T.fvCapt_substCapt_subset C₀ c
end

end Papers.arxiv_2601_03768
