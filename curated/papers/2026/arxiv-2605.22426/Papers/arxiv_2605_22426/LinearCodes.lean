module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Bammert, Annalisa Cimatti, Orestis
   Alpos, Giuliano Losa, Christian Cachin, "Monotone Erasure Codes", arXiv:2605.22426 (v1),
   https://arxiv.org/abs/2605.22426v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2605_22426.AccessStructures

import Mathlib.Data.Nat.Choose.Basic

/-!
# Linear Monotone Erasure Codes, Threshold Optimality, and Reed–Solomon Realizations

This module formalizes Section 4 of Vivien Bammert, Annalisa Cimatti, Orestis Alpos, Giuliano Losa,
and Christian Cachin, *"Monotone Erasure Codes"*, `arXiv:2605.22426v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_22426.LinearMonotoneErasureCode`: `[m, k]`-linear monotone erasure codes
  with `NodeCols`, `fragSize`, `sum_fragSize`, `nodeSubmatrix`, `setSubmatrix`, `encode`, `decode`,
  `toMonotoneErasureCode`, `IsSufficient`, `IsComplete`, `toLinearCode`, and `overhead`.
* `Papers.arxiv_2605_22426.LinearMonotoneErasureCode.isSufficient_iff_rank_setSubmatrix_eq`:
  Theorem 1 characterizing sufficiency of `B ⊆ P` by `(C.setSubmatrix B).rank = k`, universal
  decoder impossibility when `(C.setSubmatrix B).rank < k`, monotonicity, and superset decoding.
* `Papers.arxiv_2605_22426.thresholdAccessStructure`,
  `Papers.arxiv_2605_22426.LinearMonotoneErasureCode.IsThresholdCode`,
  `Papers.arxiv_2605_22426.threshold_overhead_le_of_isComplete`: `w`-threshold access structures,
  linear threshold erasure codes, and double-counting overhead optimality.
* `Papers.arxiv_2605_22426.rank_submatrix_eq_of_isMDS`,
  `Papers.arxiv_2605_22426.linearCodeOfMDS`, `Papers.arxiv_2605_22426.reedSolomonLinearCode`,
  `Papers.arxiv_2605_22426.reedSolomonThresholdCode`: MDS generator-column rank bridge and
  explicit Vandermonde / Reed–Solomon linear threshold erasure codes.

## Source correspondence

* Section 4, Definition 4: `LinearMonotoneErasureCode`, `fragSize`,
  `sum_fragSize`, `nodeSubmatrix`, `setSubmatrix`, `encode`, `decode`, `toMonotoneErasureCode`.
* Section 4, Theorem 1:
  `injective_vecMul_setSubmatrix_iff_rank_eq`, `isSufficient_iff_rank_setSubmatrix_eq`,
  `not_forall_decode_restrictFragments_of_rank_lt`, `isComplete_iff_forall_rank_setSubmatrix_eq`.
* Section 4, Overhead & Definition 5: `LinearMonotoneErasureCode.overhead`,
  `codeOverhead_eq_overhead`, `thresholdAccessStructure`, `IsThresholdCode`,
  `threshold_overhead_le_of_isComplete`.
* Section 4, Definition 6 & Vandermonde codes: `rank_submatrix_eq_of_isMDS`, `linearCodeOfMDS`,
  `isSufficient_linearCodeOfMDS_iff`, `reedSolomonThresholdCode`,
  `isThresholdCode_reedSolomonThresholdCode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_22426

open scoped Matrix

/-- Scoped classical membership decidability on `Set`, enabling `(C.setSubmatrix B).rank` and
subset indicator sums across `Papers.arxiv_2605_22426` without `[DecidablePred (· ∈ B)]`
binders. -/
noncomputable scoped instance (priority := low) instDecidableMemSet {α : Type*} (x : α)
    (s : Set α) : Decidable (x ∈ s) :=
  Classical.propDecidable (x ∈ s)

/-! ### Definition 4: `[m, k]`-linear monotone erasure codes -/

/-- An `[m, k]`-linear monotone erasure code over a field `F` and node set `P`, specified by a
full-rank `k × m` generator matrix `generator` and column assignment `colAssign`. -/
structure LinearMonotoneErasureCode (F : Type*) [Field F] (P : Type*) (k m : ℕ) where
  /-- The `k × m` generator matrix over `F`. -/
  generator : Matrix (Fin k) (Fin m) F
  /-- Full row-rank hypothesis `rank(G) = k`. -/
  full_rank : generator.rank = k
  /-- Column-to-node assignment `ϕ : Fin m → P`. -/
  colAssign : Fin m → P

namespace LinearMonotoneErasureCode

section Basic

variable {F : Type*} [Field F] {P : Type*} {k m : ℕ}

/-- Subtype of column indices of `C.generator` assigned to node `p : P`. -/
abbrev NodeCols (C : LinearMonotoneErasureCode F P k m) (p : P) : Type _ :=
  {j : Fin m // C.colAssign j = p}

/-- Number `m_p` of generator columns (field symbols per fragment) assigned to node `p`. -/
@[expose] noncomputable def fragSize (C : LinearMonotoneErasureCode F P k m) (p : P) : ℕ :=
  Nat.card (C.NodeCols p)

theorem fragSize_def (C : LinearMonotoneErasureCode F P k m) (p : P) :
    C.fragSize p = Nat.card (C.NodeCols p) := rfl

/-- Over a finite node set `P`, the sum of per-node fragment sizes equals total code length `m`. -/
theorem sum_fragSize [Fintype P] (C : LinearMonotoneErasureCode F P k m) :
    ∑ p : P, C.fragSize p = m := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv C.colAssign)
  simp only [Fintype.card_sigma, Fintype.card_fin] at h
  simpa [fragSize, Nat.card_eq_fintype_card] using h

/-- Node submatrix `G_p` formed by the columns of `C.generator` assigned to node `p`. -/
@[expose] def nodeSubmatrix (C : LinearMonotoneErasureCode F P k m) (p : P) :
    Matrix (Fin k) (C.NodeCols p) F := C.generator.submatrix id Subtype.val

@[simp] theorem nodeSubmatrix_apply (C : LinearMonotoneErasureCode F P k m) (p : P) (r : Fin k)
    (j : C.NodeCols p) : C.nodeSubmatrix p r j = C.generator r j.1 := rfl

/-- Set submatrix `G_B` formed by the columns of `C.generator` assigned to nodes in `B ⊆ P`. -/
@[expose] def setSubmatrix (C : LinearMonotoneErasureCode F P k m) (B : Set P) :
    Matrix (Fin k) {j : Fin m // C.colAssign j ∈ B} F := C.generator.submatrix id Subtype.val

@[simp] theorem setSubmatrix_apply (C : LinearMonotoneErasureCode F P k m) (B : Set P) (r : Fin k)
    (j : {j : Fin m // C.colAssign j ∈ B}) : C.setSubmatrix B r j = C.generator r j.1 := rfl

/-- Linear encoding of `f : Fin k → F` at node `p : P`, returning `none` (`⊥`) when no columns are
assigned to `p` and `some (f ᵥ* G_p)` otherwise. -/
@[expose] noncomputable def encode (C : LinearMonotoneErasureCode F P k m) (f : Fin k → F) (p : P) :
    Option (C.NodeCols p → F) :=
  @ite _ (IsEmpty (C.NodeCols p)) (Classical.propDecidable _) none (some (f ᵥ* C.nodeSubmatrix p))

@[simp] theorem encode_of_isEmpty (C : LinearMonotoneErasureCode F P k m) (f : Fin k → F) (p : P)
    [IsEmpty (C.NodeCols p)] : C.encode f p = none := by
  dsimp [encode]; split_ifs; rfl

@[simp] theorem encode_of_nonempty (C : LinearMonotoneErasureCode F P k m) (f : Fin k → F) (p : P)
    [Nonempty (C.NodeCols p)] : C.encode f p = some (f ᵥ* C.nodeSubmatrix p) := by
  dsimp [encode]; split_ifs with h
  · exact absurd h (not_isEmpty_of_nonempty _)
  · rfl

/-- Every node `C.colAssign j` receiving column `j` encodes `f` to `some (f ᵥ* G_{colAssign j})`. -/
theorem encode_colAssign (C : LinearMonotoneErasureCode F P k m) (f : Fin k → F) (j : Fin m) :
    C.encode f (C.colAssign j) = some (f ᵥ* C.nodeSubmatrix (C.colAssign j)) :=
  have : Nonempty (C.NodeCols (C.colAssign j)) := ⟨⟨j, rfl⟩⟩
  C.encode_of_nonempty f (C.colAssign j)

/-- Canonical linear decoder: extracts observed symbols on active columns
`S = {j : Fin m | (u (C.colAssign j)).isSome}` and returns `some f` iff `f` uniquely solves
`f ᵥ* G|_S = w`. -/
@[expose] noncomputable def decode (C : LinearMonotoneErasureCode F P k m)
    (u : ∀ p : P, Option (C.NodeCols p → F)) : Option (Fin k → F) :=
  let S : Set (Fin m) := {j : Fin m | (u (C.colAssign j)).isSome}
  let w : S → F := fun j ↦ (u (C.colAssign j.1)).get j.2 ⟨j.1, rfl⟩
  @dite _ (∃! f : Fin k → F, f ᵥ* C.generator.submatrix id Subtype.val = w)
    (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)

/-- `C.decode u = some f` holds iff `f` uniquely reproduces the observed active column symbols. -/
theorem decode_eq_some_iff (C : LinearMonotoneErasureCode F P k m)
    (u : ∀ p : P, Option (C.NodeCols p → F)) (f : Fin k → F) :
    C.decode u = some f ↔
      let S : Set (Fin m) := {j : Fin m | (u (C.colAssign j)).isSome}
      let w : S → F := fun j ↦ (u (C.colAssign j.1)).get j.2 ⟨j.1, rfl⟩
      f ᵥ* C.generator.submatrix id Subtype.val = w ∧
        ∀ f' : Fin k → F, f' ᵥ* C.generator.submatrix id Subtype.val = w → f' = f := by
  classical
  dsimp only [decode]; split_ifs with h
  · obtain ⟨hf_eq, hf_uniq⟩ := h.choose_spec
    simp only [Option.some.injEq]
    exact ⟨fun hEq ↦ hEq ▸ ⟨hf_eq, fun f' hf' ↦ hf_uniq f' hf'⟩,
      fun ⟨hfeq, _⟩ ↦ (hf_uniq f hfeq).symm⟩
  · exact ⟨(fun hEq ↦ by cases hEq), fun ⟨hfeq, hfuniq⟩ ↦ False.elim (h ⟨f, hfeq, hfuniq⟩)⟩

/-- Underlying `MonotoneErasureCode` `(encode, decode)` associated with `C`. -/
@[expose] noncomputable def toMonotoneErasureCode (C : LinearMonotoneErasureCode F P k m) :
    MonotoneErasureCode P (Fin k → F) (fun p ↦ C.NodeCols p → F) := ⟨C.encode, C.decode⟩

@[simp] theorem toMonotoneErasureCode_encode (C : LinearMonotoneErasureCode F P k m) :
    C.toMonotoneErasureCode.encode = C.encode := rfl

@[simp] theorem toMonotoneErasureCode_decode (C : LinearMonotoneErasureCode F P k m) :
    C.toMonotoneErasureCode.decode = C.decode := rfl

/-- Sufficiency of a node subset `B ⊆ P` for the linear monotone erasure code `C`. -/
@[expose] def IsSufficient (C : LinearMonotoneErasureCode F P k m) (B : Set P) : Prop :=
  C.toMonotoneErasureCode.IsSufficient B

theorem isSufficient_def (C : LinearMonotoneErasureCode F P k m) (B : Set P) :
    C.IsSufficient B ↔ ∀ f : Fin k → F, C.decode (restrictFragments (C.encode f) B) = some f :=
  Iff.rfl

/-- Completeness of `C` for an access structure `𝒜` on `P`. -/
@[expose] def IsComplete (C : LinearMonotoneErasureCode F P k m) (𝒜 : Set (Set P)) : Prop :=
  C.toMonotoneErasureCode.IsComplete 𝒜

theorem isComplete_iff_forall_isSufficient (C : LinearMonotoneErasureCode F P k m)
    (𝒜 : Set (Set P)) : C.IsComplete 𝒜 ↔ ∀ A ∈ 𝒜, C.IsSufficient A := Iff.rfl

/-- Ambient `[m, k]`-linear block code `C.generator.generatedBy ≤ Fin m → F` generated by `C`. -/
@[expose] def toLinearCode (C : LinearMonotoneErasureCode F P k m) :
    TauCeti.LinearCode F (Fin m) := C.generator.generatedBy

/-- `C.generator` is a generator matrix of `C.toLinearCode`. -/
theorem isGeneratorMatrix_toLinearCode (C : LinearMonotoneErasureCode F P k m) :
    C.toLinearCode.IsGeneratorMatrix C.generator := C.generator.isGeneratorMatrix_generatedBy

/-- The rows of `C.generator` are linearly independent over `F`. -/
theorem linearIndependent_row_generator (C : LinearMonotoneErasureCode F P k m) :
    LinearIndependent F C.generator.row := by
  have hrk := C.full_rank
  rw [Matrix.rank_eq_finrank_span_row] at hrk
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  exact hrk.symm

/-- Dimension `k` never exceeds total fragment symbol length `m`. -/
theorem k_le_m (C : LinearMonotoneErasureCode F P k m) : k ≤ m :=
  C.full_rank ▸ C.generator.rank_le_width

/-- The ambient linear code `C.toLinearCode` has exact dimension `k`. -/
@[simp] theorem finrank_toLinearCode (C : LinearMonotoneErasureCode F P k m) :
    Module.finrank F C.toLinearCode = k := by
  rw [toLinearCode, Matrix.finrank_generatedBy, C.full_rank]

/-! ### Theorem 1: Rank characterization of sufficient node sets -/

/-- Two files yield identical restricted fragments on `B` iff their products with `G_B` agree. -/
theorem restrictFragments_encode_eq_iff (C : LinearMonotoneErasureCode F P k m) (B : Set P)
    (f₁ f₂ : Fin k → F) :
    restrictFragments (C.encode f₁) B = restrictFragments (C.encode f₂) B ↔
      f₁ ᵥ* C.setSubmatrix B = f₂ ᵥ* C.setSubmatrix B := by
  refine ⟨fun h ↦ ?_, fun h ↦ funext fun p ↦ ?_⟩
  · ext ⟨j, hj⟩
    have hp := congrFun h (C.colAssign j)
    rw [restrictFragments_of_mem _ hj, restrictFragments_of_mem _ hj,
      C.encode_colAssign, C.encode_colAssign, Option.some.injEq] at hp
    simpa [Matrix.vecMul, dotProduct] using congrFun hp ⟨j, rfl⟩
  · by_cases hp : p ∈ B
    · rw [restrictFragments_of_mem _ hp, restrictFragments_of_mem _ hp]
      by_cases hemp : IsEmpty (C.NodeCols p)
      · simp
      · have : Nonempty (C.NodeCols p) := not_isEmpty_iff.mp hemp
        rw [C.encode_of_nonempty, C.encode_of_nonempty, Option.some.injEq]
        ext ⟨j, hj⟩
        simpa [Matrix.vecMul, dotProduct] using congrFun h ⟨j, hj ▸ hp⟩
    · rw [restrictFragments_of_not_mem _ hp, restrictFragments_of_not_mem _ hp]

/-- Right multiplication by `C.setSubmatrix B` is injective iff `(C.setSubmatrix B).rank = k`. -/
theorem injective_vecMul_setSubmatrix_iff_rank_eq (C : LinearMonotoneErasureCode F P k m)
    (B : Set P) :
    Function.Injective (fun f : Fin k → F ↦ f ᵥ* C.setSubmatrix B) ↔
      (C.setSubmatrix B).rank = k := by
  let M := C.setSubmatrix B
  change Function.Injective M.vecMulLinear ↔ M.rank = k
  have hdim := M.vecMulLinear.finrank_range_add_finrank_ker
  rw [← Matrix.generatedBy_def, Matrix.finrank_generatedBy, Module.finrank_fin_fun] at hdim
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega

/-- Rank characterization of sufficiency: a set of nodes `B ⊆ P` is sufficient for `C` if and only
if `(C.setSubmatrix B).rank = k`. -/
theorem isSufficient_iff_rank_setSubmatrix_eq (C : LinearMonotoneErasureCode F P k m) (B : Set P) :
    C.IsSufficient B ↔ (C.setSubmatrix B).rank = k := by
  rw [← C.injective_vecMul_setSubmatrix_iff_rank_eq B, isSufficient_def]
  refine ⟨fun hSuff f₁ f₂ hf ↦ ?_, fun hInj f ↦ ?_⟩
  · have hEq := (C.restrictFragments_encode_eq_iff B f₁ f₂).mpr hf
    have h₁ := hSuff f₁; rw [hEq, hSuff f₂] at h₁
    exact (Option.some.inj h₁).symm
  · rw [C.decode_eq_some_iff]
    let u := restrictFragments (C.encode f) B
    have hmem : ∀ j : Fin m, (u (C.colAssign j)).isSome = true ↔ C.colAssign j ∈ B := fun j ↦ by
      by_cases hj : C.colAssign j ∈ B
      · rw [show u (C.colAssign j) = restrictFragments (C.encode f) B (C.colAssign j) from rfl,
          restrictFragments_of_mem _ hj, C.encode_colAssign]; simp [hj]
      · rw [show u (C.colAssign j) = restrictFragments (C.encode f) B (C.colAssign j) from rfl,
          restrictFragments_of_not_mem _ hj]; simp [hj]
    have hw : ∀ j : {j : Fin m | (u (C.colAssign j)).isSome},
        (f ᵥ* C.generator.submatrix id Subtype.val) j =
          (u (C.colAssign j.1)).get j.2 ⟨j.1, rfl⟩ := by
      rintro ⟨j, hj⟩
      have hu : u (C.colAssign j) = some (f ᵥ* C.nodeSubmatrix (C.colAssign j)) := by
        rw [show u (C.colAssign j) = restrictFragments (C.encode f) B (C.colAssign j) from rfl,
          restrictFragments_of_mem _ ((hmem j).mp hj), C.encode_colAssign]
      have hget : ∀ (o : Option (C.NodeCols (C.colAssign j) → F)) (ho : o.isSome)
          (hEq : o = some (f ᵥ* C.nodeSubmatrix (C.colAssign j))),
          o.get ho ⟨j, rfl⟩ = (f ᵥ* C.nodeSubmatrix (C.colAssign j)) ⟨j, rfl⟩ := by
        rintro _ _ rfl; rfl
      rw [hget _ hj hu]; simp [Matrix.vecMul, dotProduct]
    refine ⟨funext hw, fun f' hf' ↦ hInj (funext fun ⟨j, hjB⟩ ↦ ?_)⟩
    have hjS : (u (C.colAssign j)).isSome = true := (hmem j).mpr hjB
    have h1 := congrFun hf' ⟨j, hjS⟩; rw [← hw ⟨j, hjS⟩] at h1
    simpa [Matrix.vecMul, dotProduct] using h1

/-- Explicit nonzero kernel witness: when `(C.setSubmatrix B).rank < k`, some nonzero
`x : Fin k → F` satisfies `x ᵥ* G_B = 0`, so `x + f` and `f` agree on `B`. -/
theorem exists_ne_zero_vecMul_setSubmatrix_eq_zero_of_rank_lt
    (C : LinearMonotoneErasureCode F P k m) {B : Set P} (hrk : (C.setSubmatrix B).rank < k) :
    ∃ x : Fin k → F, x ≠ 0 ∧ x ᵥ* C.setSubmatrix B = 0 ∧
      ∀ f : Fin k → F, x + f ≠ f ∧
        restrictFragments (C.encode (x + f)) B = restrictFragments (C.encode f) B := by
  have hNotInj : ¬ Function.Injective (C.setSubmatrix B).vecMulLinear := fun hInj ↦ by
    have hEq := (C.injective_vecMul_setSubmatrix_iff_rank_eq B).mp hInj; omega
  rw [injective_iff_map_eq_zero] at hNotInj; push Not at hNotInj
  obtain ⟨x, hx0, hxne⟩ := hNotInj
  change x ᵥ* C.setSubmatrix B = 0 at hx0
  refine ⟨x, hxne, hx0, fun f ↦ ⟨fun hEq ↦ hxne (by simpa using congrArg (· - f) hEq), ?_⟩⟩
  rw [C.restrictFragments_encode_eq_iff, Matrix.add_vecMul, hx0, zero_add]

/-- Universal decoder impossibility: when `(C.setSubmatrix B).rank < k`, no decoder `dec` can
reconstruct every file `f : Fin k → F` from `restrictFragments (C.encode f) B`. -/
theorem not_forall_decode_restrictFragments_of_rank_lt (C : LinearMonotoneErasureCode F P k m)
    {B : Set P} (hrk : (C.setSubmatrix B).rank < k)
    (dec : (∀ p : P, Option (C.NodeCols p → F)) → Option (Fin k → F)) :
    ¬ ∀ f : Fin k → F, dec (restrictFragments (C.encode f) B) = some f := by
  intro hdec
  obtain ⟨x, _, _, hxf⟩ := C.exists_ne_zero_vecMul_setSubmatrix_eq_zero_of_rank_lt hrk
  obtain ⟨hne, hfrag⟩ := hxf 0
  have h1 := hdec (x + 0); rw [hfrag, hdec 0] at h1
  exact hne (Option.some.inj h1).symm

/-- Monotonicity of sufficiency under node-set inclusion `B₁ ⊆ B₂`. -/
theorem IsSufficient.mono {C : LinearMonotoneErasureCode F P k m} {B₁ B₂ : Set P}
    (hsub : B₁ ⊆ B₂) (hB₁ : C.IsSufficient B₁) : C.IsSufficient B₂ := by
  rw [isSufficient_iff_rank_setSubmatrix_eq, ← injective_vecMul_setSubmatrix_iff_rank_eq] at hB₁ ⊢
  exact fun f₁ f₂ hf ↦ hB₁ <| funext fun ⟨j, hj₁⟩ ↦ by
    simpa [Matrix.vecMul, dotProduct] using congrFun hf ⟨j, hsub hj₁⟩

/-- Decoding on supersets of sufficient sets: if `B` is sufficient, `B ⊆ S`, and `u` agrees with
`C.encode f` on `S` and is `none` outside `S`, then `C.decode u = some f`. -/
theorem decode_of_agree_on_superset (C : LinearMonotoneErasureCode F P k m) {B S : Set P}
    (hB : C.IsSufficient B) (hsub : B ⊆ S) (f : Fin k → F)
    {u : ∀ p : P, Option (C.NodeCols p → F)}
    (hu_mem : ∀ p ∈ S, u p = C.encode f p) (hu_notMem : ∀ p ∉ S, u p = none) :
    C.decode u = some f := by
  have hu : u = restrictFragments (C.encode f) S := funext fun p ↦ by
    by_cases hp : p ∈ S
    · rw [hu_mem p hp, restrictFragments_of_mem _ hp]
    · rw [hu_notMem p hp, restrictFragments_of_not_mem _ hp]
  exact hu ▸ IsSufficient.mono hsub hB f

/-- Variant of `decode_of_agree_on_superset` when every non-`none` entry in `u` matches
`C.encode f` and `u` agrees with `C.encode f` across a sufficient set `B`. -/
theorem decode_of_valid_of_isSufficient (C : LinearMonotoneErasureCode F P k m) {B : Set P}
    (hB : C.IsSufficient B) (f : Fin k → F) {u : ∀ p : P, Option (C.NodeCols p → F)}
    (huB : ∀ p ∈ B, u p = C.encode f p)
    (hu_valid : ∀ p : P, u p = none ∨ u p = C.encode f p) : C.decode u = some f :=
  C.decode_of_agree_on_superset hB (S := B ∪ {p | (u p).isSome}) Set.subset_union_left f
    (fun p hp ↦ hp.elim (huB p) fun hps ↦
      (hu_valid p).resolve_left fun hnone ↦ by simp [hnone] at hps)
    (fun p hp ↦ Option.not_isSome_iff_eq_none.mp fun hs ↦ hp (Or.inr hs))

/-- Rank characterization of completeness across an access structure `𝒜`. -/
@[simp] theorem isComplete_iff_forall_rank_setSubmatrix_eq (C : LinearMonotoneErasureCode F P k m)
    (𝒜 : Set (Set P)) : C.IsComplete 𝒜 ↔ ∀ A ∈ 𝒜, (C.setSubmatrix A).rank = k :=
  (C.isComplete_iff_forall_isSufficient 𝒜).trans <|
    forall₂_congr fun A _ ↦ C.isSufficient_iff_rank_setSubmatrix_eq A

/-- Every sufficient node set `B` receives at least `k` columns of `C.generator`. -/
theorem k_le_card_cols_of_isSufficient (C : LinearMonotoneErasureCode F P k m) {B : Set P}
    (hB : C.IsSufficient B) : k ≤ Nat.card {j : Fin m // C.colAssign j ∈ B} := by
  have hrk := (C.isSufficient_iff_rank_setSubmatrix_eq B).mp hB
  have hle := (C.setSubmatrix B).rank_le_card_width
  rwa [hrk, ← Nat.card_eq_fintype_card] at hle

/-- Over finite `P`, the column count on `B ⊆ P` equals the fragment-size sum over `B`. -/
theorem card_cols_eq_sum_fragSize [Fintype P] (C : LinearMonotoneErasureCode F P k m) (B : Set P) :
    Nat.card {j : Fin m // C.colAssign j ∈ B} = ∑ p : P, if p ∈ B then C.fragSize p else 0 := by
  classical
  let e : {j : Fin m // C.colAssign j ∈ B} ≃ Σ p : B, C.NodeCols p.1 :=
    { toFun := fun j ↦ ⟨⟨C.colAssign j.1, j.2⟩, ⟨j.1, rfl⟩⟩
      invFun := fun ⟨p, j⟩ ↦ ⟨j.1, j.2.symm ▸ p.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨p, hp⟩, ⟨j, hj⟩⟩ ↦ by dsimp at hj; subst hj; rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, ← fragSize_def]; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (p : B) _ ↦ p.1) (fun p _ ↦ by simp [p.2])
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, by simp, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Every sufficient node set `B` over a finite `P` stores at least `k` field symbols in total. -/
theorem k_le_sum_fragSize_of_isSufficient [Fintype P] (C : LinearMonotoneErasureCode F P k m)
    {B : Set P} (hB : C.IsSufficient B) : k ≤ ∑ p : P, if p ∈ B then C.fragSize p else 0 :=
  C.card_cols_eq_sum_fragSize B ▸ C.k_le_card_cols_of_isSufficient hB

/-! ### Storage overhead of linear monotone erasure codes -/

/-- Symbol-level storage overhead `(m - k) / k` of an `[m, k]`-linear monotone erasure code `C`. -/
@[expose] noncomputable def overhead (_C : LinearMonotoneErasureCode F P k m) : ℝ :=
  ((m : ℝ) - (k : ℝ)) / (k : ℝ)

theorem overhead_def (C : LinearMonotoneErasureCode F P k m) :
    C.overhead = ((m : ℝ) - (k : ℝ)) / (k : ℝ) := rfl

/-- `C.overhead` agrees with `codeOverhead k m`. -/
theorem overhead_eq_codeOverhead (C : LinearMonotoneErasureCode F P k m) :
    C.overhead = codeOverhead k m := by rw [overhead_def, codeOverhead_def]

/-- The storage overhead of any linear monotone erasure code is nonnegative. -/
theorem overhead_nonneg (C : LinearMonotoneErasureCode F P k m) : 0 ≤ C.overhead :=
  C.overhead_eq_codeOverhead ▸ codeOverhead_nonneg C.k_le_m

/-- Adding `1` to `C.overhead` yields the expansion ratio `m / k` when `0 < k`. -/
theorem overhead_add_one (C : LinearMonotoneErasureCode F P k m) (hk : 0 < k) :
    C.overhead + 1 = (m : ℝ) / (k : ℝ) :=
  C.overhead_eq_codeOverhead ▸ codeOverhead_add_one hk

/-- Scaling file and fragment lengths by any positive bit-width `b` preserves overhead. -/
theorem codeOverhead_eq_overhead (C : LinearMonotoneErasureCode F P k m) {b : ℕ}
    (hk : 0 < k) (hb : 0 < b) : codeOverhead (k * b) (m * b) = C.overhead := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  apply add_right_cancel (b := 1)
  rw [codeOverhead_add_one (Nat.mul_pos hk hb), C.overhead_add_one hk]
  push_cast; exact mul_div_mul_right (m : ℝ) (k : ℝ) hb0

/-- Over any finite field `F`, bit-level storage overhead with `κ = k ⌈log₂ |F|⌉` and
`μ = m ⌈log₂ |F|⌉` equals `(m - k) / k`. -/
theorem codeOverhead_clog_card_eq_overhead [Fintype F] (C : LinearMonotoneErasureCode F P k m)
    (hk : 0 < k) :
    codeOverhead (k * Nat.clog 2 (Fintype.card F)) (m * Nat.clog 2 (Fintype.card F)) =
      C.overhead :=
  C.codeOverhead_eq_overhead hk (Nat.clog_pos (by omega) Fintype.one_lt_card)

end Basic

end LinearMonotoneErasureCode

/-! ### Definition 5: Linear threshold erasure codes and overhead optimality -/

/-- The `w`-out-of-`P` threshold access structure `{A ⊆ P | A.Finite ∧ A.ncard = w}`. -/
@[expose] def thresholdAccessStructure (P : Type*) (w : ℕ) : Set (Set P) :=
  {A : Set P | A.Finite ∧ A.ncard = w}

theorem mem_thresholdAccessStructure {P : Type*} {w : ℕ} {A : Set P} :
    A ∈ thresholdAccessStructure P w ↔ A.Finite ∧ A.ncard = w := Iff.rfl

@[simp] theorem mem_thresholdAccessStructure_of_finite {P : Type*} [Finite P] {w : ℕ} {A : Set P} :
    A ∈ thresholdAccessStructure P w ↔ A.ncard = w := by
  simp [thresholdAccessStructure, Set.toFinite]

/-- For every `P` and `w`, `thresholdAccessStructure P w` is an access structure (`⊆`-antichain). -/
theorem isAccessStructure_thresholdAccessStructure (P : Type*) (w : ℕ) :
    IsAccessStructure (thresholdAccessStructure P w) := by
  rw [isAccessStructure_iff]
  exact fun _ h₁ _ h₂ hne hsub ↦ hne (Set.eq_of_subset_of_ncard_le hsub (by rw [h₁.2, h₂.2]) h₂.1)

/-- Over finite `P` with `1 ≤ w ≤ Nat.card P`, `thresholdAccessStructure P w` is nontrivial. -/
theorem isNontrivialAccessStructure_thresholdAccessStructure {P : Type*} [Finite P] {w : ℕ}
    (hw1 : 1 ≤ w) (hwn : w ≤ Nat.card P) :
    IsNontrivialAccessStructure (thresholdAccessStructure P w) := by
  rw [isNontrivialAccessStructure_iff]
  refine ⟨isAccessStructure_thresholdAccessStructure P w, ?_, ?_⟩
  · obtain ⟨A, _, hAc⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set P)) (by simpa using hwn)
    exact ⟨A, mem_thresholdAccessStructure_of_finite.mpr hAc⟩
  · rw [mem_thresholdAccessStructure_of_finite, Set.ncard_empty]; omega

/-- An `[m, k]`-linear monotone erasure code `C` over finite `P` is a linear threshold erasure code
for `w` when `k = w`, `m = Fintype.card P`, `C.colAssign` is bijective, and `C` is complete for
`thresholdAccessStructure P w`. -/
@[expose] def LinearMonotoneErasureCode.IsThresholdCode {F : Type*} [Field F] {P : Type*}
    [Fintype P] {k m : ℕ} (C : LinearMonotoneErasureCode F P k m) (w : ℕ) : Prop :=
  k = w ∧ m = Fintype.card P ∧ Function.Bijective C.colAssign ∧
    C.IsComplete (thresholdAccessStructure P w)

/-- Every node in a linear threshold erasure code stores a single field element (`fragSize = 1`). -/
theorem LinearMonotoneErasureCode.IsThresholdCode.fragSize_eq_one {F : Type*} [Field F]
    {P : Type*} [Fintype P] {k m w : ℕ} {C : LinearMonotoneErasureCode F P k m}
    (hC : C.IsThresholdCode w) (p : P) : C.fragSize p = 1 := by
  obtain ⟨_, _, hbij, _⟩ := hC
  obtain ⟨j, hj, huniq⟩ := hbij.existsUnique p
  rw [fragSize_def, Nat.card_eq_one_iff_exists]
  exact ⟨⟨j, hj⟩, fun ⟨j', hj'⟩ ↦ Subtype.ext (huniq j' hj')⟩

/-- A linear threshold erasure code for threshold `w` has storage overhead `(|P| - w) / w`. -/
theorem LinearMonotoneErasureCode.IsThresholdCode.overhead_eq {F : Type*} [Field F]
    {P : Type*} [Fintype P] {k m w : ℕ} {C : LinearMonotoneErasureCode F P k m}
    (hC : C.IsThresholdCode w) : C.overhead = ((Fintype.card P : ℝ) - (w : ℝ)) / (w : ℝ) := by
  rcases hC with ⟨rfl, rfl, _, _⟩; rfl

/-- Double-counting optimality of linear threshold erasure codes: for `1 ≤ w ≤ Fintype.card P` and
any complete `[m', k']`-linear monotone erasure code `C'` (`0 < k'`) over any field `F'` for
`thresholdAccessStructure P w`, `(|P| - w) / w ≤ C'.overhead`. -/
theorem threshold_overhead_le_of_isComplete {F' P : Type*} [Field F'] [Fintype P]
    {w k' m' : ℕ} (hw1 : 1 ≤ w) (hwn : w ≤ Fintype.card P)
    (C' : LinearMonotoneErasureCode F' P k' m') (hk' : 0 < k')
    (hcomp : C'.IsComplete (thresholdAccessStructure P w)) :
    ((Fintype.card P : ℝ) - (w : ℝ)) / (w : ℝ) ≤ C'.overhead := by
  let n := Fintype.card P
  let 𝒲 : Finset (Finset P) := (Finset.univ : Finset P).powersetCard w
  have hsum_s : ∀ s ∈ 𝒲, k' ≤ ∑ p ∈ s, C'.fragSize p := fun s hs ↦ by
    have hs_card : (s : Set P).ncard = w :=
      (Set.ncard_coe_finset s).trans (Finset.mem_powersetCard.mp hs).2
    have hle := C'.k_le_sum_fragSize_of_isSufficient <|
      (C'.isComplete_iff_forall_isSufficient _).mp hcomp (s : Set P)
        (mem_thresholdAccessStructure_of_finite.mpr hs_card)
    have hite : (∑ p : P, if p ∈ (s : Set P) then C'.fragSize p else 0) =
        ∑ p ∈ s, C'.fragSize p := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext p; simp
    rwa [hite] at hle
  classical
  have hdouble1 : 𝒲.card * k' ≤ ∑ s ∈ 𝒲, ∑ p ∈ s, C'.fragSize p := by
    simpa using Finset.sum_le_sum hsum_s
  have hswap : (∑ s ∈ 𝒲, ∑ p ∈ s, C'.fragSize p) =
      ∑ p : P, (𝒲.filter (p ∈ ·)).card * C'.fragSize p := by
    have hs_eq : ∀ s : Finset P,
        (∑ p ∈ s, C'.fragSize p) = ∑ p : P, if p ∈ s then C'.fragSize p else 0 :=
      fun s ↦ by simp [Finset.sum_ite_mem]
    simp_rw [hs_eq]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [Finset.sum_ite]
  have hfiber : ∀ p : P, (𝒲.filter (p ∈ ·)).card = (n - 1).choose (w - 1) := fun p ↦ by
    have hbij : (𝒲.filter (p ∈ ·)).card = ((Finset.univ.erase p).powersetCard (w - 1)).card := by
      refine Finset.card_bij (fun s _ ↦ s.erase p)
        (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_) (fun t ht ↦ ?_)
      · rcases Finset.mem_filter.mp hs with ⟨hsW, hps⟩
        rw [Finset.mem_powersetCard]
        exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩,
          (Finset.card_erase_of_mem hps).trans
            (congrArg (· - 1) (Finset.mem_powersetCard.mp hsW).2)⟩
      · rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2, hEq,
          Finset.insert_erase (Finset.mem_filter.mp hs₂).2]
      · rcases Finset.mem_powersetCard.mp ht with ⟨htsub, htc⟩
        have hpt : p ∉ t := fun hp ↦ (Finset.mem_erase.mp (htsub hp)).1 rfl
        refine ⟨insert p t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self p t⟩, Finset.erase_insert hpt⟩
        rw [Finset.card_insert_of_notMem hpt, htc]; omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ]
  have hWcard : 𝒲.card = n.choose w := by simp [𝒲, n]
  rw [hswap, hWcard] at hdouble1; simp_rw [hfiber] at hdouble1
  rw [← Finset.mul_sum, C'.sum_fragSize] at hdouble1
  have hchoose : n * (n - 1).choose (w - 1) = n.choose w * w := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (w - 1)
    have hn1 : n - 1 + 1 = n := by omega
    have hw1' : w - 1 + 1 = w := by omega
    simpa [hn1, hw1'] using h
  have hmul : (n - 1).choose (w - 1) * (n * k') ≤ (n - 1).choose (w - 1) * (m' * w) :=
    calc (n - 1).choose (w - 1) * (n * k')
        = (n * (n - 1).choose (w - 1)) * k' := by ring
      _ = (n.choose w * k') * w := by rw [hchoose]; ring
      _ ≤ ((n - 1).choose (w - 1) * m') * w := Nat.mul_le_mul_right w hdouble1
      _ = (n - 1).choose (w - 1) * (m' * w) := by ring
  have hnat : n * k' ≤ m' * w := Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos (by omega))
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'
  have hreal : (n : ℝ) / (w : ℝ) ≤ (m' : ℝ) / (k' : ℝ) := by
    rw [div_le_div_iff₀ hw_pos hk'_pos]; exact_mod_cast hnat
  have h1 : ((n : ℝ) - (w : ℝ)) / (w : ℝ) + 1 = (n : ℝ) / (w : ℝ) := by
    rw [sub_div, div_self hw_pos.ne', sub_add_cancel]
  linarith [C'.overhead_add_one hk', h1, hreal]

/-! ### Definition 6: MDS codes, Vandermonde matrices, and Reed–Solomon threshold codes -/

/-- Column-rank property of MDS generator matrices: for any `k`-dimensional MDS linear code `C_mds`
with generator matrix `G : Matrix (Fin k) (Fin m) F` (`LinearIndependent F G.row`) and any subset
`S ⊆ Fin m` of cardinality at least `k`, `(G.submatrix id Subtype.val).rank = k`. -/
theorem rank_submatrix_eq_of_isMDS {F : Type*} [Field F] [DecidableEq F] {k m : ℕ}
    {C_mds : TauCeti.LinearCode F (Fin m)} (hMDS : TauCeti.IsMDS C_mds)
    (hdim : Module.finrank F C_mds = k) {G : Matrix (Fin k) (Fin m) F}
    (hG : C_mds.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    {S : Set (Fin m)} (hS : k ≤ S.ncard) :
    (G.submatrix id (Subtype.val : S → Fin m)).rank = k := by
  obtain ⟨S₀, hS₀S, hS₀c⟩ := Set.exists_subset_card_eq hS
  have hli₀ : LinearIndependent F (fun j : S₀ ↦ G.col j.1) :=
    (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      hMDS.ne_bot hG hli).mp hMDS S₀ (hS₀c.trans hdim.symm)
  let M : Matrix (Fin k) S F := G.submatrix id Subtype.val
  have hub : M.rank ≤ k := M.rank_transpose ▸ Mᵀ.rank_le_card_width.trans_eq (Fintype.card_fin k)
  have hspan_le : Submodule.span F (Set.range fun j : S₀ ↦ G.col j.1) ≤
      Submodule.span F (Set.range M.col) :=
    Submodule.span_mono fun _ ⟨j, hj⟩ ↦ hj ▸ ⟨⟨j.1, hS₀S j.2⟩, rfl⟩
  have hlb : k ≤ M.rank := by
    have hcard : Fintype.card S₀ = k := (Set.fintypeCard_eq_ncard S₀).trans hS₀c
    calc k = Fintype.card S₀ := hcard.symm
      _ = Module.finrank F (Submodule.span F (Set.range fun j : S₀ ↦ G.col j.1)) :=
          (finrank_span_eq_card hli₀).symm
      _ ≤ Module.finrank F (Submodule.span F (Set.range M.col)) := Submodule.finrank_mono hspan_le
      _ = Mᵀ.rank := Mᵀ.rank_eq_finrank_span_row.symm
      _ = M.rank := M.rank_transpose
  exact le_antisymm hub hlb

/-- Equips a full-row-rank generator matrix `G : Matrix (Fin k) (Fin m) F` with a column-to-node
assignment `φ : Fin m → P` to form an `[m, k]`-linear monotone erasure code. -/
@[expose] def linearCodeOfMDS {F : Type*} [Field F] {P : Type*} {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) F) (hli : LinearIndependent F G.row) (φ : Fin m → P) :
    LinearMonotoneErasureCode F P k m where
  generator := G
  full_rank := by rw [hli.rank_matrix, Fintype.card_fin]
  colAssign := φ

/-- For a generator matrix `G` of an `[m, k]`-MDS code `C_mds` equipped with `φ : Fin m → P`, a
node subset `B ⊆ P` is sufficient iff `B` receives at least `k` columns. -/
theorem isSufficient_linearCodeOfMDS_iff {F : Type*} [Field F] [DecidableEq F] {P : Type*}
    {k m : ℕ} {C_mds : TauCeti.LinearCode F (Fin m)} (hMDS : TauCeti.IsMDS C_mds)
    (hdim : Module.finrank F C_mds = k) {G : Matrix (Fin k) (Fin m) F}
    (hG : C_mds.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (φ : Fin m → P) (B : Set P) :
    (linearCodeOfMDS G hli φ).IsSufficient B ↔ k ≤ {j : Fin m | φ j ∈ B}.ncard := by
  refine ⟨fun hSuff ↦ Nat.card_coe_set_eq {j : Fin m | φ j ∈ B} ▸
    (linearCodeOfMDS G hli φ).k_le_card_cols_of_isSufficient hSuff, fun hcard ↦ ?_⟩
  rw [(linearCodeOfMDS G hli φ).isSufficient_iff_rank_setSubmatrix_eq]
  have hrk := rank_submatrix_eq_of_isMDS hMDS hdim hG hli hcard
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row] at hrk ⊢
  exact hrk

/-- Completeness criterion for `linearCodeOfMDS`: complete for `𝒜` iff every `A ∈ 𝒜` receives at
least `k` columns under `φ`. -/
theorem isComplete_linearCodeOfMDS_iff {F : Type*} [Field F] [DecidableEq F] {P : Type*}
    {k m : ℕ} {C_mds : TauCeti.LinearCode F (Fin m)} (hMDS : TauCeti.IsMDS C_mds)
    (hdim : Module.finrank F C_mds = k) {G : Matrix (Fin k) (Fin m) F}
    (hG : C_mds.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (φ : Fin m → P) (𝒜 : Set (Set P)) :
    (linearCodeOfMDS G hli φ).IsComplete 𝒜 ↔ ∀ A ∈ 𝒜, k ≤ {j : Fin m | φ j ∈ A}.ncard :=
  ((linearCodeOfMDS G hli φ).isComplete_iff_forall_isSufficient 𝒜).trans <|
    forall₂_congr fun A _ ↦ isSufficient_linearCodeOfMDS_iff hMDS hdim hG hli φ A

/-- The `k × m` unweighted Vandermonde matrix `TauCeti.grsVandermonde α 1 k` (`k ≤ m`) has full
rank `k`. -/
theorem rank_grsVandermonde_one {F : Type*} [Field F] {k m : ℕ} (hk : k ≤ m) (α : Fin m ↪ F) :
    (TauCeti.grsVandermonde α 1 k).rank = k := by
  have hli := TauCeti.linearIndependent_row_grsVandermonde α.injective 1 (by simpa using hk)
  rw [hli.rank_matrix, Fintype.card_fin]

/-- `[m, k]`-linear monotone erasure code built from the Reed–Solomon Vandermonde generator matrix
`TauCeti.grsVandermonde α 1 k` (`k ≤ m`, `α : Fin m ↪ F`) and column assignment `φ : Fin m → P`. -/
@[expose] def reedSolomonLinearCode {F : Type*} [Field F] {P : Type*} {k m : ℕ}
    (hk : k ≤ m) (α : Fin m ↪ F) (φ : Fin m → P) : LinearMonotoneErasureCode F P k m :=
  linearCodeOfMDS (TauCeti.grsVandermonde α 1 k)
    (TauCeti.linearIndependent_row_grsVandermonde α.injective 1 (by simpa using hk)) φ

/-- The ambient linear code of `reedSolomonLinearCode hk α φ` is `TauCeti.reedSolomonCode α k`. -/
@[simp] theorem toLinearCode_reedSolomonLinearCode {F : Type*} [Field F] {P : Type*} {k m : ℕ}
    (hk : k ≤ m) (α : Fin m ↪ F) (φ : Fin m → P) :
    (reedSolomonLinearCode hk α φ).toLinearCode = TauCeti.reedSolomonCode α k := by
  rw [LinearMonotoneErasureCode.toLinearCode, reedSolomonLinearCode, linearCodeOfMDS,
    TauCeti.generatedBy_grsVandermonde, TauCeti.reedSolomonCode_def]

/-- For `1 ≤ k ≤ m`, `B ⊆ P` is sufficient for `reedSolomonLinearCode hk α φ` iff `B` receives at
least `k` columns under `φ`. -/
theorem isSufficient_reedSolomonLinearCode_iff {F : Type*} [Field F] {P : Type*} {k m : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ m) (α : Fin m ↪ F) (φ : Fin m → P) (B : Set P) :
    (reedSolomonLinearCode hk α φ).IsSufficient B ↔ k ≤ {j : Fin m | φ j ∈ B}.ncard := by
  classical
  have hk' : k ≤ Fintype.card (Fin m) := by simpa using hk
  exact isSufficient_linearCodeOfMDS_iff
    (TauCeti.isMDS_reedSolomonCode α.injective hk1 hk')
    (TauCeti.finrank_reedSolomonCode α.injective hk')
    (TauCeti.isGeneratorMatrix_reedSolomonCode α k)
    (TauCeti.linearIndependent_row_grsVandermonde α.injective 1 hk') φ B

/-- Complete `[m, k]`-linear threshold erasure code built from `TauCeti.grsVandermonde α 1 k` and
a node bijection `e : Fin m ≃ P`. -/
@[expose] def reedSolomonThresholdCode {F : Type*} [Field F] {P : Type*} {k m : ℕ}
    (hk : k ≤ m) (α : Fin m ↪ F) (e : Fin m ≃ P) : LinearMonotoneErasureCode F P k m :=
  reedSolomonLinearCode hk α e

/-- The ambient linear code of `reedSolomonThresholdCode hk α e` is
`TauCeti.reedSolomonCode α k`. -/
@[simp] theorem toLinearCode_reedSolomonThresholdCode {F : Type*} [Field F] {P : Type*} {k m : ℕ}
    (hk : k ≤ m) (α : Fin m ↪ F) (e : Fin m ≃ P) :
    (reedSolomonThresholdCode hk α e).toLinearCode = TauCeti.reedSolomonCode α k :=
  toLinearCode_reedSolomonLinearCode hk α e

/-- For `1 ≤ k ≤ m`, `α : Fin m ↪ F`, and `e : Fin m ≃ P`, `reedSolomonThresholdCode hk α e` is a
complete `[m, k]`-linear threshold erasure code for `thresholdAccessStructure P k`. -/
theorem isThresholdCode_reedSolomonThresholdCode {F : Type*} [Field F] {P : Type*} [Fintype P]
    {k m : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : Fin m ↪ F) (e : Fin m ≃ P) :
    (reedSolomonThresholdCode hk α e).IsThresholdCode k := by
  refine ⟨rfl, by simpa using Fintype.card_congr e, e.bijective, ?_⟩
  rw [(reedSolomonThresholdCode hk α e).isComplete_iff_forall_isSufficient]
  intro A hA; rw [mem_thresholdAccessStructure_of_finite] at hA
  rw [reedSolomonThresholdCode, isSufficient_reedSolomonLinearCode_iff hk1 hk α e A]
  have hpre : {j : Fin m | e j ∈ A} = e.symm '' A := by ext j; simp
  rw [hpre, Set.ncard_image_of_injective A e.symm.injective, hA]

/-- Completeness of `reedSolomonThresholdCode hk α e` for `thresholdAccessStructure P k`. -/
theorem isComplete_reedSolomonThresholdCode {F : Type*} [Field F] {P : Type*} [Finite P]
    {k m : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : Fin m ↪ F) (e : Fin m ≃ P) :
    (reedSolomonThresholdCode hk α e).IsComplete (thresholdAccessStructure P k) := by
  have := Fintype.ofFinite P
  exact (isThresholdCode_reedSolomonThresholdCode hk1 hk α e).2.2.2

/-- Local primality witness for `5`, enabling `Field (ZMod 5)` in the concrete non-vacuity check. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete non-vacuity witness: the `[5, 3]` Reed–Solomon threshold erasure code over `ZMod 5`
on `Fin 5` is a valid linear threshold erasure code of optimal overhead `2 / 3`. -/
theorem exists_reedSolomonThresholdCode_fin_five :
    ∃ C : LinearMonotoneErasureCode (ZMod 5) (Fin 5) 3 5,
      C.IsThresholdCode 3 ∧ C.overhead = (2 : ℝ) / 3 := by
  let α : Fin 5 ↪ ZMod 5 := ⟨fun i ↦ (i.1 : ZMod 5), fun i j hij ↦ Fin.ext (by
    have hval := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at hval)⟩
  refine ⟨reedSolomonThresholdCode (by omega) α (Equiv.refl (Fin 5)),
    isThresholdCode_reedSolomonThresholdCode (by omega) (by omega) α (Equiv.refl (Fin 5)), ?_⟩
  norm_num [LinearMonotoneErasureCode.overhead]

end Papers.arxiv_2605_22426
