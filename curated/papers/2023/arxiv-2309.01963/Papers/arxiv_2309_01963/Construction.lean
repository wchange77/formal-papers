module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyi Jiang, Hao Shi, Zhongyi Huang, Bo
   Bai, Gong Zhang, Hanxu Hou, "Generalized Simple Regenerating Codes: Trading Sub-packetization
   and Fault Tolerance", arXiv:2309.01963 (v1), https://arxiv.org/abs/2309.01963v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ArrayCode
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.LocallyRepairableCode.MaximalRecoverability

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FinCases

/-!
# Generalized Simple Regenerating Codes: Construction and Core API

This module formalizes the construction of `(n, k, m, a)` Generalized Simple Regenerating Codes
(GSRCs) from Section 2.1 of Jiang, Shi, Huang, Bai, Zhang, and Hou (`arXiv:2309.01963v1`) on top
of canonical `TauCeti` linear array codes, linear codes, MDS predicates, and Reed--Solomon
Vandermonde matrices.

## Main declarations

* `Papers.arxiv_2309_01963.gsrcShiftFwd`, `Papers.arxiv_2309_01963.gsrcShiftBack`: cyclic node
  shifts modulo `n`.
* `Papers.arxiv_2309_01963.gsrcParitySymbol`, `Papers.arxiv_2309_01963.gsrcArrayCode`,
  `Papers.arxiv_2309_01963.gsrcLinearCode`: the `(n, k, m, a)`-GSRC array code and its
  flattened symbol-level linear code.
* `Papers.arxiv_2309_01963.eq2ParityMatrix`, `Papers.arxiv_2309_01963.eq2Code`: the
  `(m + a, m)` diagonal-parity linear code of Eq. (2), proved MDS unconditionally for `a = 1`
  (`isMDS_eq2Code_one`) and for `a = 2` whenever `α ≠ 0` and `t ↦ α ^ t` is injective
  (`isMDS_eq2Code_two`).
* `Papers.arxiv_2309_01963.vandermondeParityMatrix`,
  `Papers.arxiv_2309_01963.vandermondeColCode`: the explicit `(n, k, 1)` Vandermonde MDS column
  code from the remark in Section 2.1.
* `Papers.arxiv_2309_01963.generalGsrcArrayCode`: generalized `(n, k, m, a)` array code with
  arbitrary column codes and diagonal-parity block codes, bridged to `gsrcArrayCode`.
* `Papers.arxiv_2309_01963.IsCorrectableNodeErasure`,
  `Papers.arxiv_2309_01963.HasNodeFaultTolerance`,
  `Papers.arxiv_2309_01963.finrank_gsrcArrayCode`: node-erasure recoverability, fault tolerance,
  and exact dimension `k * m` of GSRCs.

## Source correspondence

* `GSRC.tex` (`arXiv:2309.01963v1`), Section 2.1:
  Eq. (1), Eq. (2), and Remark.

## Formalization Notes

See `README.md#formalization-notes` regarding the claim in Section 2.1
that `eq2Code α m a` is MDS for general `a ≥ 3` and arbitrary primitive `α`.
-/

public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2309_01963

/-! ### Cyclic node shifts modulo `n` -/

section CyclicShifts

variable {n : ℕ} [NeZero n]

private def ofZModFin (x : ZMod n) : Fin n :=
  ⟨x.val, ZMod.val_lt x⟩

private lemma ofZModFin_valCast (j : Fin n) : ofZModFin ((j : ℕ) : ZMod n) = j := by
  ext
  simp [ofZModFin, Nat.mod_eq_of_lt j.isLt]

private lemma valCast_ofZModFin (x : ZMod n) : ((ofZModFin x : ℕ) : ZMod n) = x := by
  simp [ofZModFin]

private lemma ofZModFin_inj : Function.Injective (ofZModFin (n := n)) := by
  intro x y h
  have := congrArg (fun k : Fin n ↦ ((k : ℕ) : ZMod n)) h
  simpa [valCast_ofZModFin] using this

/-- Forward cyclic node shift `⟨j + d⟩` modulo `n`. -/
def gsrcShiftFwd (j : Fin n) (d : ℕ) : Fin n :=
  ofZModFin (((j : ℕ) : ZMod n) + d)

/-- Defining formula for `gsrcShiftFwd`. -/
theorem gsrcShiftFwd_def (j : Fin n) (d : ℕ) :
    gsrcShiftFwd j d = ⟨(((j : ℕ) : ZMod n) + d).val, ZMod.val_lt _⟩ := by
  rfl

/-- Backward cyclic node shift `⟨j - d⟩` modulo `n`. -/
def gsrcShiftBack (j : Fin n) (d : ℕ) : Fin n :=
  ofZModFin (((j : ℕ) : ZMod n) - d)

/-- Defining formula for `gsrcShiftBack`. -/
theorem gsrcShiftBack_def (j : Fin n) (d : ℕ) :
    gsrcShiftBack j d = ⟨(((j : ℕ) : ZMod n) - d).val, ZMod.val_lt _⟩ := by
  rfl

private lemma valCast_gsrcShiftFwd (j : Fin n) (d : ℕ) :
    ((gsrcShiftFwd j d : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + d :=
  valCast_ofZModFin _

private lemma valCast_gsrcShiftBack (j : Fin n) (d : ℕ) :
    ((gsrcShiftBack j d : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) - d :=
  valCast_ofZModFin _

@[simp, grind =]
theorem gsrcShiftFwd_zero (j : Fin n) : gsrcShiftFwd j 0 = j := by
  rw [gsrcShiftFwd, Nat.cast_zero, add_zero, ofZModFin_valCast]

@[simp, grind =]
theorem gsrcShiftBack_zero (j : Fin n) : gsrcShiftBack j 0 = j := by
  rw [gsrcShiftBack, Nat.cast_zero, sub_zero, ofZModFin_valCast]

@[simp]
theorem gsrcShiftFwd_add (j : Fin n) (a b : ℕ) :
    gsrcShiftFwd j (a + b) = gsrcShiftFwd (gsrcShiftFwd j a) b := by
  rw [gsrcShiftFwd, gsrcShiftFwd, valCast_gsrcShiftFwd, Nat.cast_add, add_assoc]

@[simp]
theorem gsrcShiftBack_add (j : Fin n) (a b : ℕ) :
    gsrcShiftBack j (a + b) = gsrcShiftBack (gsrcShiftBack j a) b := by
  rw [gsrcShiftBack, gsrcShiftBack, valCast_gsrcShiftBack, Nat.cast_add, sub_add_eq_sub_sub]

@[simp]
theorem gsrcShiftBack_gsrcShiftFwd (j : Fin n) (d : ℕ) :
    gsrcShiftBack (gsrcShiftFwd j d) d = j := by
  rw [gsrcShiftBack, valCast_gsrcShiftFwd, add_sub_cancel_right, ofZModFin_valCast]

@[simp]
theorem gsrcShiftFwd_gsrcShiftBack (j : Fin n) (d : ℕ) :
    gsrcShiftFwd (gsrcShiftBack j d) d = j := by
  rw [gsrcShiftFwd, valCast_gsrcShiftBack, sub_add_cancel, ofZModFin_valCast]

theorem gsrcShiftFwd_comm_back (j : Fin n) (a b : ℕ) :
    gsrcShiftBack (gsrcShiftFwd j a) b = gsrcShiftFwd (gsrcShiftBack j b) a := by
  simp only [gsrcShiftFwd, gsrcShiftBack, valCast_ofZModFin, add_sub_right_comm]

theorem gsrcShiftFwd_injective (d : ℕ) :
    Function.Injective (fun j : Fin n ↦ gsrcShiftFwd j d) := by
  intro j₁ j₂ h
  have h' := congrArg (fun k : Fin n ↦ ((k : ℕ) : ZMod n)) h
  rw [valCast_gsrcShiftFwd, valCast_gsrcShiftFwd, add_left_inj] at h'
  have := congrArg (ofZModFin (n := n)) h'
  simpa [ofZModFin_valCast] using this

theorem gsrcShiftBack_injective (d : ℕ) :
    Function.Injective (fun j : Fin n ↦ gsrcShiftBack j d) := by
  intro j₁ j₂ h
  have h' := congrArg (fun k : Fin n ↦ ((k : ℕ) : ZMod n)) h
  rw [valCast_gsrcShiftBack, valCast_gsrcShiftBack, sub_left_inj] at h'
  have := congrArg (ofZModFin (n := n)) h'
  simpa [ofZModFin_valCast] using this

omit [NeZero n] in
theorem zmodCast_eq_iff_of_lt {a b : ℕ} (ha : a < n) (hb : b < n) :
    (a : ZMod n) = (b : ZMod n) ↔ a = b := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv
  · rintro rfl; rfl

theorem gsrcShiftFwd_eq_iff_of_lt (j : Fin n) {a b : ℕ} (ha : a < n) (hb : b < n) :
    gsrcShiftFwd j a = gsrcShiftFwd j b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg (fun k : Fin n ↦ ((k : ℕ) : ZMod n)) h
    rw [valCast_gsrcShiftFwd, valCast_gsrcShiftFwd, add_right_inj] at h'
    exact (zmodCast_eq_iff_of_lt ha hb).mp h'
  · rintro rfl; rfl

theorem gsrcShiftBack_eq_iff_of_lt (j : Fin n) {a b : ℕ} (ha : a < n) (hb : b < n) :
    gsrcShiftBack j a = gsrcShiftBack j b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg (fun k : Fin n ↦ ((k : ℕ) : ZMod n)) h
    rw [valCast_gsrcShiftBack, valCast_gsrcShiftBack, sub_right_inj] at h'
    exact (zmodCast_eq_iff_of_lt ha hb).mp h'
  · rintro rfl; rfl

theorem gsrcShiftFwd_ne_self {j : Fin n} {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    gsrcShiftFwd j d ≠ j := by
  intro h
  have h1 : gsrcShiftFwd j d = gsrcShiftFwd j 0 := by simpa using h
  rw [gsrcShiftFwd_eq_iff_of_lt j hdn (NeZero.pos n)] at h1
  omega

theorem gsrcShiftBack_ne_self {j : Fin n} {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    gsrcShiftBack j d ≠ j := by
  intro h
  have h1 : gsrcShiftBack j d = gsrcShiftBack j 0 := by simpa using h
  rw [gsrcShiftBack_eq_iff_of_lt j hdn (NeZero.pos n)] at h1
  omega

theorem gsrcShiftFwd_ne_gsrcShiftBack {j : Fin n} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b < n) :
    gsrcShiftFwd j a ≠ gsrcShiftBack j b := by
  intro h
  have h1 : gsrcShiftFwd (gsrcShiftFwd j a) b = gsrcShiftFwd (gsrcShiftBack j b) b :=
    congrArg (fun x ↦ gsrcShiftFwd x b) h
  rw [← gsrcShiftFwd_add, gsrcShiftFwd_gsrcShiftBack] at h1
  exact gsrcShiftFwd_ne_self (by omega) hab h1

end CyclicShifts

/-! ### Construction of `(n, k, m, a)`-GSRC -/

section GSRCConstruction

/-- Row parity symbol `p_{j, i}` from Eq. (1) of Section 2.1:
`p_{j, i} = ∑_{t=0}^{m-1} α^{i t} x_{⟨j - t - 1 - i⟩, t}`. -/
def gsrcParitySymbol {F : Type*} [CommRing F] {n m a : ℕ} [NeZero n]
    (α : F) (x : Fin n → Fin m → F) (j : Fin n) (i : Fin a) : F :=
  ∑ t : Fin m, α ^ ((i : ℕ) * (t : ℕ)) * x (gsrcShiftBack j ((t : ℕ) + 1 + (i : ℕ))) t

/-- Defining formula for `gsrcParitySymbol`. -/
theorem gsrcParitySymbol_def {F : Type*} [CommRing F] {n m a : ℕ} [NeZero n]
    (α : F) (x : Fin n → Fin m → F) (j : Fin n) (i : Fin a) :
    gsrcParitySymbol α x j i =
      ∑ t : Fin m, α ^ ((i : ℕ) * (t : ℕ)) * x (gsrcShiftBack j ((t : ℕ) + 1 + (i : ℕ))) t := by
  rfl

@[simp]
theorem gsrcParitySymbol_zero {F : Type*} [CommRing F] {n m a : ℕ} [NeZero n]
    (α : F) (j : Fin n) (i : Fin a) :
    gsrcParitySymbol α (0 : Fin n → Fin m → F) j i = 0 := by
  simp [gsrcParitySymbol_def]

@[simp]
theorem gsrcParitySymbol_add {F : Type*} [CommRing F] {n m a : ℕ} [NeZero n]
    (α : F) (x y : Fin n → Fin m → F) (j : Fin n) (i : Fin a) :
    gsrcParitySymbol α (x + y) j i =
      gsrcParitySymbol α x j i + gsrcParitySymbol α y j i := by
  simp [gsrcParitySymbol_def, mul_add, Finset.sum_add_distrib]

@[simp]
theorem gsrcParitySymbol_smul {F : Type*} [CommRing F] {n m a : ℕ} [NeZero n]
    (α c : F) (x : Fin n → Fin m → F) (j : Fin n) (i : Fin a) :
    gsrcParitySymbol α (c • x) j i = c * gsrcParitySymbol α x j i := by
  simp only [gsrcParitySymbol_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- The `(n, k, m, a)` Generalized Simple Regenerating Code over a field `F`, formed from column
code `C_col : LinearCode F (Fin n)` and row parity parameter `α : F`, as a `LinearArrayCode`
on `Fin n` nodes with sub-packetization `m + a`. -/
def gsrcArrayCode {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    (C_col : LinearCode F (Fin n)) (α : F) : LinearArrayCode F (Fin n) (Fin (m + a)) where
  carrier :=
    { c | (∀ t : Fin m, (fun j ↦ c j (Fin.castAdd a t)) ∈ C_col) ∧
      (∀ (j : Fin n) (i : Fin a),
        c j (Fin.natAdd m i) = gsrcParitySymbol α (fun r t ↦ c r (Fin.castAdd a t)) j i) }
  zero_mem' := by
    refine ⟨fun _ ↦ C_col.zero_mem, fun j i ↦ ?_⟩
    change (0 : F) = gsrcParitySymbol α (0 : Fin n → Fin m → F) j i
    simp
  add_mem' := by
    rintro c₁ c₂ ⟨hc₁, hp₁⟩ ⟨hc₂, hp₂⟩
    refine ⟨fun t ↦ C_col.add_mem (hc₁ t) (hc₂ t), fun j i ↦ ?_⟩
    change c₁ j (Fin.natAdd m i) + c₂ j (Fin.natAdd m i) =
      gsrcParitySymbol α ((fun r t ↦ c₁ r (Fin.castAdd a t)) +
        (fun r t ↦ c₂ r (Fin.castAdd a t))) j i
    rw [gsrcParitySymbol_add, hp₁ j i, hp₂ j i]
  smul_mem' := by
    rintro s c ⟨hc, hp⟩
    refine ⟨fun t ↦ C_col.smul_mem s (hc t), fun j i ↦ ?_⟩
    change s * c j (Fin.natAdd m i) =
      gsrcParitySymbol α (s • fun r t ↦ c r (Fin.castAdd a t)) j i
    rw [hp j i, gsrcParitySymbol_smul]

/-- Defining carrier characterization of `gsrcArrayCode`. -/
theorem gsrcArrayCode_def {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    (C_col : LinearCode F (Fin n)) (α : F) (c : Fin n → (Fin (m + a) → F)) :
    c ∈ gsrcArrayCode C_col α ↔
      (∀ t : Fin m, (fun j ↦ c j (Fin.castAdd a t)) ∈ C_col) ∧
        (∀ (j : Fin n) (i : Fin a),
          c j (Fin.natAdd m i) = gsrcParitySymbol α (fun r t ↦ c r (Fin.castAdd a t)) j i) := by
  rfl

@[simp, grind =]
theorem mem_gsrcArrayCode_iff {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    {C_col : LinearCode F (Fin n)} {α : F} {c : Fin n → (Fin (m + a) → F)} :
    c ∈ gsrcArrayCode C_col α ↔
      (∀ t : Fin m, (fun j ↦ c j (Fin.castAdd a t)) ∈ C_col) ∧
        (∀ (j : Fin n) (i : Fin a),
          c j (Fin.natAdd m i) =
            ∑ t : Fin m, α ^ ((i : ℕ) * (t : ℕ)) *
              c (gsrcShiftBack j ((t : ℕ) + 1 + (i : ℕ))) (Fin.castAdd a t)) := by
  simp only [gsrcArrayCode_def, gsrcParitySymbol_def]

theorem mem_gsrcArrayCode_col {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    {C_col : LinearCode F (Fin n)} {α : F} {c : Fin n → (Fin (m + a) → F)}
    (hc : c ∈ gsrcArrayCode C_col α) (t : Fin m) :
    (fun j ↦ c j (Fin.castAdd a t)) ∈ C_col :=
  (mem_gsrcArrayCode_iff.mp hc).1 t

theorem mem_gsrcArrayCode_parity {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    {C_col : LinearCode F (Fin n)} {α : F} {c : Fin n → (Fin (m + a) → F)}
    (hc : c ∈ gsrcArrayCode C_col α) (j : Fin n) (i : Fin a) :
    c j (Fin.natAdd m i) =
      ∑ t : Fin m, α ^ ((i : ℕ) * (t : ℕ)) *
        c (gsrcShiftBack j ((t : ℕ) + 1 + (i : ℕ))) (Fin.castAdd a t) :=
  (mem_gsrcArrayCode_iff.mp hc).2 j i

/-- Flattened symbol-level linear code on `Fin n × Fin (m + a)` associated to `gsrcArrayCode`. -/
noncomputable def gsrcLinearCode {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    (C_col : LinearCode F (Fin n)) (α : F) : LinearCode F (Fin n × Fin (m + a)) :=
  (gsrcArrayCode C_col α).map (arrayFlattenLinearEquiv F (Fin n) (Fin (m + a))).toLinearMap

/-- Defining formula for `gsrcLinearCode`. -/
theorem gsrcLinearCode_def {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    (C_col : LinearCode F (Fin n)) (α : F) :
    gsrcLinearCode C_col α =
      (gsrcArrayCode C_col α).map
        (arrayFlattenLinearEquiv F (Fin n) (Fin (m + a))).toLinearMap := by
  rfl

@[simp, grind =]
theorem mem_gsrcLinearCode_iff {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    {C_col : LinearCode F (Fin n)} {α : F} {w : Fin n × Fin (m + a) → F} :
    w ∈ gsrcLinearCode C_col α ↔
      (fun j c ↦ w (j, c)) ∈ gsrcArrayCode C_col α := by
  rw [gsrcLinearCode_def, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact hc
  · intro hw
    exact ⟨fun j c ↦ w (j, c), hw, by ext ⟨j, c⟩; rfl⟩

end GSRCConstruction

/-! ### Eq. (2) diagonal-parity code and generalized GSRC -/

section Eq2AndGeneral

/-- The `a × m` parity matrix `V_{i, t} = α^{i t}` from Eq. (2). -/
def eq2ParityMatrix {F : Type*} [CommRing F] (α : F) (m a : ℕ) : Matrix (Fin a) (Fin m) F :=
  Matrix.of fun (i : Fin a) (t : Fin m) ↦ α ^ ((i : ℕ) * (t : ℕ))

/-- Defining formula for `eq2ParityMatrix`. -/
theorem eq2ParityMatrix_def {F : Type*} [CommRing F] (α : F) (m a : ℕ) :
    eq2ParityMatrix α m a = Matrix.of fun (i : Fin a) (t : Fin m) ↦ α ^ ((i : ℕ) * (t : ℕ)) := by
  rfl

@[simp, grind =]
theorem eq2ParityMatrix_apply {F : Type*} [CommRing F] (α : F) (m a : ℕ)
    (i : Fin a) (t : Fin m) :
    eq2ParityMatrix α m a i t = α ^ ((i : ℕ) * (t : ℕ)) := by
  rw [eq2ParityMatrix_def]; rfl

/-- Systematic parity-check matrix `[-V | I_a]` on `Fin (m + a)` for the Eq. (2) code. -/
def eq2ParityCheckMatrix {F : Type*} [CommRing F] (α : F) (m a : ℕ) :
    Matrix (Fin a) (Fin (m + a)) F :=
  Matrix.of fun (i : Fin a) (c : Fin (m + a)) ↦
    Fin.addCases (fun t : Fin m ↦ -(α ^ ((i : ℕ) * (t : ℕ))))
      (fun i' : Fin a ↦ if i = i' then 1 else 0) c

/-- Defining formula for `eq2ParityCheckMatrix`. -/
theorem eq2ParityCheckMatrix_def {F : Type*} [CommRing F] (α : F) (m a : ℕ) :
    eq2ParityCheckMatrix α m a =
      Matrix.of fun (i : Fin a) (c : Fin (m + a)) ↦
        Fin.addCases (fun t : Fin m ↦ -(α ^ ((i : ℕ) * (t : ℕ))))
          (fun i' : Fin a ↦ if i = i' then 1 else 0) c := by
  rfl

@[simp, grind =]
theorem eq2ParityCheckMatrix_castAdd {F : Type*} [CommRing F] (α : F) (m a : ℕ)
    (i : Fin a) (t : Fin m) :
    eq2ParityCheckMatrix α m a i (Fin.castAdd a t) = -(α ^ ((i : ℕ) * (t : ℕ))) := by
  rw [eq2ParityCheckMatrix_def, Matrix.of_apply, Fin.addCases_left]

@[simp, grind =]
theorem eq2ParityCheckMatrix_natAdd {F : Type*} [CommRing F] (α : F) (m a : ℕ)
    (i i' : Fin a) :
    eq2ParityCheckMatrix α m a i (Fin.natAdd m i') = if i = i' then 1 else 0 := by
  rw [eq2ParityCheckMatrix_def, Matrix.of_apply, Fin.addCases_right]

/-- The `(m + a, m)` linear code of Eq. (2), defined as the kernel of
`eq2ParityCheckMatrix α m a`. -/
def eq2Code {F : Type*} [Field F] (α : F) (m a : ℕ) : LinearCode F (Fin (m + a)) :=
  (eq2ParityCheckMatrix α m a).checkedBy

/-- Defining formula for `eq2Code`. -/
theorem eq2Code_def {F : Type*} [Field F] (α : F) (m a : ℕ) :
    eq2Code α m a = (eq2ParityCheckMatrix α m a).checkedBy := by
  rfl

theorem isParityCheckMatrix_eq2Code {F : Type*} [Field F] (α : F) (m a : ℕ) :
    (eq2Code α m a).IsParityCheckMatrix (eq2ParityCheckMatrix α m a) := by
  rw [eq2Code_def]
  exact Matrix.isParityCheckMatrix_checkedBy (eq2ParityCheckMatrix α m a)

@[simp, grind =]
theorem mem_eq2Code_iff {F : Type*} [Field F] {α : F} {m a : ℕ} {w : Fin (m + a) → F} :
    w ∈ eq2Code α m a ↔
      ∀ i : Fin a, w (Fin.natAdd m i) =
        ∑ t : Fin m, α ^ ((i : ℕ) * (t : ℕ)) * w (Fin.castAdd a t) := by
  rw [eq2Code_def, Matrix.mem_checkedBy_iff]
  constructor
  · intro hw i
    have hrow := congrFun hw i
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_add] at hrow
    simp only [Matrix.row_apply, eq2ParityCheckMatrix_castAdd, eq2ParityCheckMatrix_natAdd,
      neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hrow
    linear_combination hrow
  · intro hw
    ext i
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_add]
    simp only [Matrix.row_apply, eq2ParityCheckMatrix_castAdd, eq2ParityCheckMatrix_natAdd,
      neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    rw [hw i]
    abel

theorem finrank_eq2Code {F : Type*} [Field F] (α : F) (m a : ℕ) :
    Module.finrank F (eq2Code α m a) = m := by
  have hrow : LinearIndependent F (eq2ParityCheckMatrix α m a).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg (Fin.natAdd m i)
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, eq2ParityCheckMatrix_natAdd,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.zero_apply] at hi
    exact hi
  have hrk : (eq2ParityCheckMatrix α m a).rank = a := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hrow, Fintype.card_fin]
  rw [eq2Code_def, Matrix.finrank_checkedBy, hrk, Fintype.card_fin]
  omega

theorem eq2Code_ne_bot {F : Type*} [Field F] (α : F) {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    eq2Code α m a ≠ ⊥ := by
  intro h
  have hd := finrank_eq2Code (F := F) α m a
  rw [h, finrank_bot] at hd
  omega

/-- For `a = 1`, `eq2Code α m 1` is unconditionally an `(m + 1, m)` MDS linear code over any field
`F` (when `1 ≤ m`). -/
theorem isMDS_eq2Code_one {F : Type*} [Field F] [DecidableEq F] (α : F) {m : ℕ} (hm : 1 ≤ m) :
    IsMDS (eq2Code α m 1) := by
  have hne := eq2Code_ne_bot (F := F) α hm 1
  rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hne
    (isParityCheckMatrix_eq2Code α m 1)]
  intro t ht
  rw [finrank_eq2Code, Fintype.card_fin] at ht
  have hcard1 : t.ncard = 1 := by omega
  obtain ⟨c, rfl⟩ := Set.ncard_eq_one.mp hcard1
  rw [linearIndepOn_singleton_iff]
  intro hcol
  have h0 := congrFun hcol 0
  rw [Matrix.col_apply, Pi.zero_apply] at h0
  revert h0
  refine Fin.addCases ?_ ?_ c
  · intro u hu
    simp [eq2ParityCheckMatrix_castAdd] at hu
  · intro u hu
    fin_cases u
    simp [eq2ParityCheckMatrix_natAdd] at hu

/-- For `a = 2`, `eq2Code α m 2` is an `(m + 2, m)` MDS linear code whenever `α ≠ 0` and
`t ↦ α ^ t` is injective on `Fin m`. -/
theorem isMDS_eq2Code_two {F : Type*} [Field F] [DecidableEq F] {α : F} (hα0 : α ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (hinj : Function.Injective (fun t : Fin m ↦ α ^ (t : ℕ))) :
    IsMDS (eq2Code α m 2) := by
  have hne := eq2Code_ne_bot (F := F) α hm 2
  rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hne
    (isParityCheckMatrix_eq2Code α m 2)]
  intro t ht
  rw [finrank_eq2Code, Fintype.card_fin] at ht
  have hcard2 : t.ncard = 2 := by omega
  obtain ⟨c₁, c₂, hne_c, rfl⟩ := Set.ncard_eq_two.mp hcard2
  rw [linearIndepOn_iff']
  intro s g hs hsum x hx
  have hpair : s ⊆ ({c₁, c₂} : Finset (Fin (m + 2))) := by
    intro u hu
    simpa using hs hu
  let g' : Fin (m + 2) → F := fun u ↦ if u ∈ s then g u else 0
  have hsum' : g' c₁ • (eq2ParityCheckMatrix α m 2).col c₁ +
      g' c₂ • (eq2ParityCheckMatrix α m 2).col c₂ = 0 := by
    rw [← Finset.sum_pair hne_c (f := fun u ↦ g' u • (eq2ParityCheckMatrix α m 2).col u)]
    have hs1 : ∑ u ∈ ({c₁, c₂} : Finset (Fin (m + 2))),
        g' u • (eq2ParityCheckMatrix α m 2).col u =
        ∑ u ∈ s, g' u • (eq2ParityCheckMatrix α m 2).col u := by
      symm
      exact Finset.sum_subset hpair fun u _ hu ↦ by simp [g', hu]
    rw [hs1]
    calc
      ∑ u ∈ s, g' u • (eq2ParityCheckMatrix α m 2).col u =
          ∑ u ∈ s, g u • (eq2ParityCheckMatrix α m 2).col u :=
        Finset.sum_congr rfl fun u hu ↦ by simp [g', hu]
      _ = 0 := hsum
  have hdet_nonzero : ∀ a b : Fin (m + 2), a ≠ b →
      eq2ParityCheckMatrix α m 2 0 a * eq2ParityCheckMatrix α m 2 1 b -
        eq2ParityCheckMatrix α m 2 0 b * eq2ParityCheckMatrix α m 2 1 a ≠ 0 := by
    intro a b hab
    revert hab
    refine Fin.addCases (fun t₁ ↦ Fin.addCases (fun t₂ hab' ↦ ?_) (fun i₂ _ ↦ ?_) b)
      (fun i₁ ↦ Fin.addCases (fun t₂ _ ↦ ?_) (fun i₂ hab' ↦ ?_) b) a
    · simp only [eq2ParityCheckMatrix_castAdd, Fin.val_zero, zero_mul, pow_zero, Fin.val_one,
        one_mul, neg_mul, mul_neg, neg_neg]
      have hne_t : t₁ ≠ t₂ := fun ht' ↦ hab' (by subst ht'; rfl)
      have hp : α ^ (t₁ : ℕ) ≠ α ^ (t₂ : ℕ) := fun hp' ↦ hne_t (hinj hp')
      intro h0
      apply hp
      linear_combination -h0
    · fin_cases i₂ <;> simp [eq2ParityCheckMatrix_castAdd, eq2ParityCheckMatrix_natAdd, hα0]
    · fin_cases i₁ <;> simp [eq2ParityCheckMatrix_castAdd, eq2ParityCheckMatrix_natAdd, hα0]
    · fin_cases i₁ <;> fin_cases i₂ <;>
        simp [eq2ParityCheckMatrix_natAdd] at *
  have h0 : g' c₁ * eq2ParityCheckMatrix α m 2 0 c₁ +
      g' c₂ * eq2ParityCheckMatrix α m 2 0 c₂ = 0 := by
    simpa [Matrix.col_apply] using congrFun hsum' 0
  have h1 : g' c₁ * eq2ParityCheckMatrix α m 2 1 c₁ +
      g' c₂ * eq2ParityCheckMatrix α m 2 1 c₂ = 0 := by
    simpa [Matrix.col_apply] using congrFun hsum' 1
  have hd := hdet_nonzero c₁ c₂ hne_c
  have hg1 : g' c₁ = 0 := by
    have hmul : (eq2ParityCheckMatrix α m 2 0 c₁ * eq2ParityCheckMatrix α m 2 1 c₂ -
        eq2ParityCheckMatrix α m 2 0 c₂ * eq2ParityCheckMatrix α m 2 1 c₁) * g' c₁ = 0 := by
      linear_combination eq2ParityCheckMatrix α m 2 1 c₂ * h0 -
        eq2ParityCheckMatrix α m 2 0 c₂ * h1
    exact (mul_eq_zero.mp hmul).resolve_left hd
  have hg2 : g' c₂ = 0 := by
    have hmul : (eq2ParityCheckMatrix α m 2 0 c₁ * eq2ParityCheckMatrix α m 2 1 c₂ -
        eq2ParityCheckMatrix α m 2 0 c₂ * eq2ParityCheckMatrix α m 2 1 c₁) * g' c₂ = 0 := by
      linear_combination eq2ParityCheckMatrix α m 2 0 c₁ * h1 -
        eq2ParityCheckMatrix α m 2 1 c₁ * h0
    exact (mul_eq_zero.mp hmul).resolve_left hd
  rcases hs hx with rfl | rfl
  · simpa [g', hx] using hg1
  · simpa [g', hx] using hg2

/-- Generalized `(n, k, m, a)` array code with column codes `C_col t` (`t : Fin m`) and
diagonal-parity block codes `C_diag j` (`j : Fin n`). -/
def generalGsrcArrayCode {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    (C_col : Fin m → LinearCode F (Fin n)) (C_diag : Fin n → LinearCode F (Fin (m + a))) :
    LinearArrayCode F (Fin n) (Fin (m + a)) where
  carrier :=
    { c | (∀ t : Fin m, (fun j ↦ c j (Fin.castAdd a t)) ∈ C_col t) ∧
      (∀ j : Fin n, Fin.addCases
        (fun t : Fin m ↦ c (gsrcShiftBack j ((t : ℕ) + 1)) (Fin.castAdd a t))
        (fun i : Fin a ↦ c (gsrcShiftFwd j (i : ℕ)) (Fin.natAdd m i)) ∈ C_diag j) }
  zero_mem' := by
    refine ⟨fun t ↦ (C_col t).zero_mem, fun j ↦ ?_⟩
    convert (C_diag j).zero_mem using 1
    ext x
    refine Fin.addCases (fun t ↦ ?_) (fun i ↦ ?_) x <;> simp
  add_mem' := by
    rintro c₁ c₂ ⟨hc₁, hd₁⟩ ⟨hc₂, hd₂⟩
    refine ⟨fun t ↦ (C_col t).add_mem (hc₁ t) (hc₂ t), fun j ↦ ?_⟩
    convert (C_diag j).add_mem (hd₁ j) (hd₂ j) using 1
    ext x
    refine Fin.addCases (fun t ↦ ?_) (fun i ↦ ?_) x <;> simp
  smul_mem' := by
    rintro s c ⟨hc, hd⟩
    refine ⟨fun t ↦ (C_col t).smul_mem s (hc t), fun j ↦ ?_⟩
    convert (C_diag j).smul_mem s (hd j) using 1
    ext x
    refine Fin.addCases (fun t ↦ ?_) (fun i ↦ ?_) x <;> simp

@[simp, grind =]
theorem mem_generalGsrcArrayCode_iff {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    {C_col : Fin m → LinearCode F (Fin n)} {C_diag : Fin n → LinearCode F (Fin (m + a))}
    {c : Fin n → (Fin (m + a) → F)} :
    c ∈ generalGsrcArrayCode C_col C_diag ↔
      (∀ t : Fin m, (fun j ↦ c j (Fin.castAdd a t)) ∈ C_col t) ∧
        (∀ j : Fin n, Fin.addCases
          (fun t : Fin m ↦ c (gsrcShiftBack j ((t : ℕ) + 1)) (Fin.castAdd a t))
          (fun i : Fin a ↦ c (gsrcShiftFwd j (i : ℕ)) (Fin.natAdd m i)) ∈ C_diag j) := by
  rfl

/-- `gsrcArrayCode C_col α` coincides with `generalGsrcArrayCode` instantiated at
`fun _ ↦ C_col` and `fun _ ↦ eq2Code α m a`. -/
theorem gsrcArrayCode_eq_generalGsrcArrayCode {F : Type*} [Field F] {n m a : ℕ} [NeZero n]
    (C_col : LinearCode F (Fin n)) (α : F) :
    (gsrcArrayCode C_col α : LinearArrayCode F (Fin n) (Fin (m + a))) =
      generalGsrcArrayCode (fun _ ↦ C_col) (fun _ ↦ eq2Code α m a) := by
  ext c
  rw [mem_gsrcArrayCode_iff, mem_generalGsrcArrayCode_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [mem_eq2Code_iff, Fin.addCases_right, Fin.addCases_left]
  constructor
  · intro hp j i
    rw [hp (gsrcShiftFwd j (i : ℕ)) i]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 2
    rw [add_comm ((t : ℕ) + 1) (i : ℕ), gsrcShiftBack_add, gsrcShiftBack_gsrcShiftFwd]
  · intro hd j i
    have hj := hd (gsrcShiftBack j (i : ℕ)) i
    rw [gsrcShiftFwd_gsrcShiftBack] at hj
    rw [hj]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 2
    rw [← gsrcShiftBack_add, Nat.add_comm (i : ℕ) ((t : ℕ) + 1)]

end Eq2AndGeneral

/-! ### Explicit Vandermonde MDS column code from Section 2.1 Remark -/

section VandermondeColumn

/-- Parity-check matrix `H_{r, n}` (`(H_{r,n})_{u, j} = α^{u j}`) from Eq. (2) Remark in
Section 2.1, instantiated directly via `TauCeti.grsVandermonde`. -/
def vandermondeParityMatrix {F : Type*} [Field F] (α : F) (r n : ℕ) :
    Matrix (Fin r) (Fin n) F :=
  grsVandermonde (fun j : Fin n ↦ α ^ (j : ℕ)) 1 r

/-- Defining formula for `vandermondeParityMatrix`. -/
theorem vandermondeParityMatrix_def {F : Type*} [Field F] (α : F) (r n : ℕ) :
    vandermondeParityMatrix α r n = grsVandermonde (fun j : Fin n ↦ α ^ (j : ℕ)) 1 r := by
  rfl

@[simp, grind =]
theorem vandermondeParityMatrix_apply {F : Type*} [Field F] (α : F) (r n : ℕ)
    (u : Fin r) (j : Fin n) :
    vandermondeParityMatrix α r n u j = α ^ ((u : ℕ) * (j : ℕ)) := by
  rw [vandermondeParityMatrix_def, grsVandermonde_apply, Pi.one_apply, Units.val_one, one_mul,
    ← pow_mul, mul_comm (j : ℕ) (u : ℕ)]

/-- The `(n, n - r)` column linear code checked by `vandermondeParityMatrix α r n`. -/
def vandermondeColCode {F : Type*} [Field F] (α : F) (r n : ℕ) : LinearCode F (Fin n) :=
  (vandermondeParityMatrix α r n).checkedBy

/-- Defining formula for `vandermondeColCode`. -/
theorem vandermondeColCode_def {F : Type*} [Field F] (α : F) (r n : ℕ) :
    vandermondeColCode α r n = (vandermondeParityMatrix α r n).checkedBy := by
  rfl

theorem isParityCheckMatrix_vandermondeColCode {F : Type*} [Field F] (α : F) (r n : ℕ) :
    (vandermondeColCode α r n).IsParityCheckMatrix (vandermondeParityMatrix α r n) := by
  rw [vandermondeColCode_def]
  exact Matrix.isParityCheckMatrix_checkedBy (vandermondeParityMatrix α r n)

theorem injective_pow_of_isPrimitiveRoot {F : Type*} [CommMonoidWithZero F]
    {α : F} {q₁ n : ℕ} (hα : IsPrimitiveRoot α q₁) (hq : n ≤ q₁) :
    Function.Injective (fun j : Fin n ↦ α ^ (j : ℕ)) := by
  intro i j hij
  exact Fin.ext (hα.pow_inj (Nat.lt_of_lt_of_le i.isLt hq) (Nat.lt_of_lt_of_le j.isLt hq) hij)

theorem vandermondeColCode_eq_euclideanDual_reedSolomonCode {F : Type*} [Field F]
    (α : F) (r n : ℕ) :
    vandermondeColCode α r n =
      Submodule.euclideanDual (reedSolomonCode (fun j : Fin n ↦ α ^ (j : ℕ)) r) := by
  rw [vandermondeColCode_def, vandermondeParityMatrix_def,
    Matrix.checkedBy_eq_euclideanDual_generatedBy, generatedBy_grsVandermonde, reedSolomonCode_def]

theorem finrank_vandermondeColCode {F : Type*} [Field F] {α : F} {n : ℕ}
    (hinj : Function.Injective (fun j : Fin n ↦ α ^ (j : ℕ)))
    {r : ℕ} (hrn : r ≤ n) :
    Module.finrank F (vandermondeColCode α r n) = n - r := by
  rw [vandermondeColCode_eq_euclideanDual_reedSolomonCode]
  have hdim := Submodule.finrank_add_finrank_euclideanDual
    (reedSolomonCode (fun j : Fin n ↦ α ^ (j : ℕ)) r)
  rw [Fintype.card_fin, finrank_reedSolomonCode hinj (by simpa using hrn)] at hdim
  omega

theorem isMDS_vandermondeColCode {F : Type*} [Field F] [DecidableEq F] {α : F} {n : ℕ}
    (hinj : Function.Injective (fun j : Fin n ↦ α ^ (j : ℕ)))
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    IsMDS (vandermondeColCode α r n) := by
  rw [vandermondeColCode_eq_euclideanDual_reedSolomonCode]
  have hrs := isMDS_reedSolomonCode hinj hr1 (by simpa using hrn.le)
  have hne_top : reedSolomonCode (fun j : Fin n ↦ α ^ (j : ℕ)) r ≠ ⊤ := by
    intro htop
    have h1 := finrank_reedSolomonCode hinj (by simpa using hrn.le)
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    omega
  exact hrs.euclideanDual hne_top

end VandermondeColumn

/-! ### Node erasure recoverability, fault tolerance, and dimension -/

section ErasureAndDimension

/-- A node erasure pattern `E : Set ν` is **correctable** by a linear array code
`C : LinearArrayCode F ν α` if every codeword vanishing off `E` is identically zero. -/
def IsCorrectableNodeErasure {F ν α : Type*} [Semiring F]
    (C : LinearArrayCode F ν α) (E : Set ν) : Prop :=
  ∀ c ∈ C, (∀ i ∉ E, c i = 0) → c = 0

/-- Defining formula for `IsCorrectableNodeErasure`. -/
theorem isCorrectableNodeErasure_def {F ν α : Type*} [Semiring F]
    (C : LinearArrayCode F ν α) (E : Set ν) :
    IsCorrectableNodeErasure C E = (∀ c ∈ C, (∀ i ∉ E, c i = 0) → c = 0) := by
  rfl

@[simp, grind =]
theorem isCorrectableNodeErasure_iff {F ν α : Type*} [Semiring F]
    {C : LinearArrayCode F ν α} {E : Set ν} :
    IsCorrectableNodeErasure C E ↔ ∀ c ∈ C, (∀ i ∉ E, c i = 0) → c = 0 := by
  rfl

theorem IsCorrectableNodeErasure.mono {F ν α : Type*} [Semiring F]
    {C : LinearArrayCode F ν α} {E E' : Set ν} (hsub : E' ⊆ E)
    (h : IsCorrectableNodeErasure C E) : IsCorrectableNodeErasure C E' :=
  fun c hc hc0 ↦ h c hc fun i hi ↦ hc0 i fun hi' ↦ hi (hsub hi')

/-- Bridge between node erasure recoverability on `C` and symbol-level `IsCorrectableErasure` on
the flattened code. -/
theorem isCorrectableNodeErasure_iff_isCorrectableErasure_flatten {F ν α : Type*} [Field F]
    (C : LinearArrayCode F ν α) (E : Set ν) :
    IsCorrectableNodeErasure C E ↔
      LinearCode.IsCorrectableErasure
        (C.map (arrayFlattenLinearEquiv F ν α).toLinearMap) (E ×ˢ Set.univ) := by
  simp only [isCorrectableNodeErasure_iff, LinearCode.isCorrectableErasure_iff, Submodule.mem_map]
  constructor
  · rintro h _ ⟨c, hc, rfl⟩ hc0
    have h0 : c = 0 := h c hc fun i hi ↦ funext fun a ↦
      hc0 (i, a) (fun hmem ↦ hi hmem.1)
    rw [h0, map_zero]
  · intro h c hc hc0
    have hflat : arrayFlattenLinearEquiv F ν α c = 0 :=
      h (arrayFlattenLinearEquiv F ν α c) ⟨c, hc, rfl⟩ fun p hp ↦ by
        have hp1 : p.1 ∉ E := fun h1 ↦ hp ⟨h1, trivial⟩
        simpa [arrayFlattenLinearEquiv_apply] using congrFun (hc0 p.1 hp1) p.2
    exact (arrayFlattenLinearEquiv F ν α).injective (by simpa using hflat)

/-- If a node erasure pattern `E` is correctable, then surviving coordinates `Eᶜ` injectively
determine every codeword, so a linear recovery map `(Eᶜ → α → F) →ₗ[F] C` exists. -/
theorem IsCorrectableNodeErasure.exists_linear_recover {F ν α : Type*} [Field F]
    {C : LinearArrayCode F ν α} {E : Set ν} (h : IsCorrectableNodeErasure C E) :
    ∃ rec : ((↥Eᶜ) → (α → F)) →ₗ[F] C,
      ∀ c : C, rec (fun i ↦ c.1 i.1) = c := by
  let rest : C →ₗ[F] ((↥Eᶜ) → (α → F)) :=
    (LinearMap.funLeft F (α → F) (Subtype.val : ↥Eᶜ → ν)).domRestrict C
  have hker : LinearMap.ker rest = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    refine Subtype.ext (h c.1 c.2 fun i hi ↦ ?_)
    exact congrFun hc ⟨i, hi⟩
  obtain ⟨rec, hrec⟩ := rest.exists_leftInverse_of_injective hker
  exact ⟨rec, fun c ↦ DFunLike.congr_fun hrec c⟩

/-- An array code `C` has **node fault tolerance** `t` if every erasure of at most `t` nodes is
correctable, while some erasure of `t + 1` nodes is not correctable. -/
def HasNodeFaultTolerance {F ν α : Type*} [Semiring F]
    (C : LinearArrayCode F ν α) (t : ℕ) : Prop :=
  (∀ E : Set ν, E.ncard ≤ t → IsCorrectableNodeErasure C E) ∧
    (∃ E : Set ν, E.ncard = t + 1 ∧ ¬ IsCorrectableNodeErasure C E)

/-- Defining formula for `HasNodeFaultTolerance`. -/
theorem hasNodeFaultTolerance_def {F ν α : Type*} [Semiring F]
    (C : LinearArrayCode F ν α) (t : ℕ) :
    HasNodeFaultTolerance C t ↔
      (∀ E : Set ν, E.ncard ≤ t → IsCorrectableNodeErasure C E) ∧
        (∃ E : Set ν, E.ncard = t + 1 ∧ ¬ IsCorrectableNodeErasure C E) := by
  rfl

/-- Exact `F`-linear encoding isomorphism `(Fin k → Fin m → F) ≃ₗ[F] gsrcArrayCode C_col α`
from the `k × m` data symbols when `C_col` is an `(n, k)` MDS linear code with `k ≤ n`. -/
noncomputable def gsrcEncodingEquiv {F : Type*} [Field F] [DecidableEq F] {n k m a : ℕ}
    [NeZero n] {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col)
    (hfin : Module.finrank F C_col = k) (hkn : k ≤ n) (α : F) :
    (Fin k → Fin m → F) ≃ₗ[F] (gsrcArrayCode (m := m) (a := a) C_col α) := by
  have hk_pos : 1 ≤ k := by
    have hne := hmds.ne_bot
    by_contra hlt
    have hk0 : k = 0 := by omega
    rw [hk0] at hfin
    exact hne (Submodule.finrank_eq_zero.mp hfin)
  let s : Set (Fin n) := { j : Fin n | (j : ℕ) < k }
  have hs_card : s.ncard = k := by
    have hs_eq : s = (Fin.castLE hkn '' Set.univ : Set (Fin n)) := by
      ext j
      simp only [s, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · intro hj
        exact ⟨⟨j.1, hj⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact x.isLt
    rw [hs_eq, Set.ncard_image_of_injective _ (Fin.castLE_injective hkn),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hinfo : IsInformationSet C_col s :=
    (isMDS_iff_forall_isInformationSet hmds.ne_bot).mp hmds s (by rw [hfin, hs_card])
  let e_s : Fin k ≃ s :=
    { toFun := fun i ↦ ⟨Fin.castLE hkn i, by simp [s]⟩
      invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  let colEnc : (Fin k → F) ≃ₗ[F] C_col :=
    (LinearEquiv.funCongrLeft F F e_s.symm).trans hinfo.equiv.symm
  let encodeData : (Fin k → Fin m → F) →ₗ[F] (Fin n → (Fin (m + a) → F)) :=
    { toFun := fun x j c ↦
        Fin.addCases (fun t : Fin m ↦ (colEnc (fun i ↦ x i t) : Fin n → F) j)
          (fun i : Fin a ↦ gsrcParitySymbol α
            (fun r t ↦ (colEnc (fun u ↦ x u t) : Fin n → F) r) j i) c
      map_add' := fun x y ↦ by
        ext j c
        refine Fin.addCases (fun t ↦ ?_) (fun i ↦ ?_) c
        · have hcol : colEnc (fun i ↦ (x + y) i t) =
              colEnc (fun i ↦ x i t) + colEnc (fun i ↦ y i t) :=
            map_add colEnc (fun i ↦ x i t) (fun i ↦ y i t)
          simp only [Fin.addCases_left, Pi.add_apply]
          exact congrFun (congrArg Subtype.val hcol) j
        · have heq : (fun r t ↦ (colEnc (fun u ↦ (x + y) u t) : Fin n → F) r) =
              (fun r t ↦ (colEnc (fun u ↦ x u t) : Fin n → F) r) +
                (fun r t ↦ (colEnc (fun u ↦ y u t) : Fin n → F) r) := by
            ext r t
            have hcol : colEnc (fun u ↦ (x + y) u t) =
                colEnc (fun u ↦ x u t) + colEnc (fun u ↦ y u t) :=
              map_add colEnc (fun u ↦ x u t) (fun u ↦ y u t)
            exact congrFun (congrArg Subtype.val hcol) r
          simp only [Fin.addCases_right, Pi.add_apply]
          change gsrcParitySymbol α (fun r t ↦ (colEnc (fun u ↦ (x + y) u t) : Fin n → F) r) j i =
            gsrcParitySymbol α (fun r t ↦ (colEnc (fun u ↦ x u t) : Fin n → F) r) j i +
              gsrcParitySymbol α (fun r t ↦ (colEnc (fun u ↦ y u t) : Fin n → F) r) j i
          rw [heq, gsrcParitySymbol_add]
      map_smul' := fun r x ↦ by
        ext j c
        refine Fin.addCases (fun t ↦ ?_) (fun i ↦ ?_) c
        · have hcol : colEnc (fun i ↦ (r • x) i t) = r • colEnc (fun i ↦ x i t) :=
            map_smul colEnc r (fun i ↦ x i t)
          simp only [Fin.addCases_left, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          exact congrFun (congrArg Subtype.val hcol) j
        · have heq : (fun row t ↦ (colEnc (fun u ↦ (r • x) u t) : Fin n → F) row) =
              r • (fun row t ↦ (colEnc (fun u ↦ x u t) : Fin n → F) row) := by
            ext row t
            have hcol : colEnc (fun u ↦ (r • x) u t) = r • colEnc (fun u ↦ x u t) :=
              map_smul colEnc r (fun u ↦ x u t)
            exact congrFun (congrArg Subtype.val hcol) row
          simp only [Fin.addCases_right, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          change gsrcParitySymbol α
              (fun row t ↦ (colEnc (fun u ↦ (r • x) u t) : Fin n → F) row) j i =
            r * gsrcParitySymbol α (fun row t ↦ (colEnc (fun u ↦ x u t) : Fin n → F) row) j i
          rw [heq, gsrcParitySymbol_smul] }
  have hmem : ∀ x : Fin k → Fin m → F, encodeData x ∈ gsrcArrayCode C_col α := by
    intro x
    rw [mem_gsrcArrayCode_iff]
    refine ⟨fun t ↦ ?_, fun j i ↦ ?_⟩
    · simp only [encodeData, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left]
      exact (colEnc (fun i ↦ x i t)).2
    · simp only [encodeData, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right,
        Fin.addCases_left, gsrcParitySymbol_def]
  let encSub : (Fin k → Fin m → F) →ₗ[F] gsrcArrayCode C_col α :=
    encodeData.codRestrict (gsrcArrayCode C_col α) hmem
  have hbij : Function.Bijective encSub := by
    constructor
    · intro x y hxy
      ext i t
      have hcol := congrArg (fun (c : gsrcArrayCode C_col α) ↦
        hinfo.equiv ⟨fun j ↦ c.1 j (Fin.castAdd a t), mem_gsrcArrayCode_col c.2 t⟩ (e_s i)) hxy
      have hcol' : ∀ z : Fin k → Fin m → F,
          hinfo.equiv ⟨fun j ↦ (encSub z).1 j (Fin.castAdd a t),
            mem_gsrcArrayCode_col (encSub z).2 t⟩ (e_s i) = z i t := by
        intro z
        have heq : (⟨fun j ↦ (encSub z).1 j (Fin.castAdd a t),
            mem_gsrcArrayCode_col (encSub z).2 t⟩ : C_col) = colEnc (fun u ↦ z u t) := by
          ext j
          simp only [encSub, LinearMap.codRestrict_apply, encodeData, LinearMap.coe_mk,
            AddHom.coe_mk, Fin.addCases_left]
        rw [heq]
        simp only [colEnc, LinearEquiv.trans_apply]
        rw [hinfo.equiv.apply_symm_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
          e_s.symm_apply_apply]
      rw [hcol' x, hcol' y] at hcol
      exact hcol
    · rintro ⟨c, hc⟩
      refine ⟨fun i t ↦ c (Fin.castLE hkn i) (Fin.castAdd a t), Subtype.ext ?_⟩
      ext j col_idx
      have hcol_eq : ∀ t : Fin m, colEnc (fun u ↦ c (Fin.castLE hkn u) (Fin.castAdd a t)) =
          ⟨fun r ↦ c r (Fin.castAdd a t), mem_gsrcArrayCode_col hc t⟩ := by
        intro t
        apply hinfo.equiv.injective
        ext ⟨r, hr⟩
        simp only [colEnc, LinearEquiv.trans_apply]
        rw [hinfo.equiv.apply_symm_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
          IsInformationSet.equiv_apply]
        rfl
      refine Fin.addCases (fun t ↦ ?_) (fun i ↦ ?_) col_idx
      · have := congrArg (fun (v : C_col) ↦ v.1 j) (hcol_eq t)
        simpa [encSub, encodeData] using this
      · have hpar := mem_gsrcArrayCode_parity hc j i
        simp only [encSub, LinearMap.codRestrict_apply, encodeData, LinearMap.coe_mk,
          AddHom.coe_mk, Fin.addCases_right, gsrcParitySymbol_def]
        rw [hpar]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hj' := congrArg (fun (v : C_col) ↦
          v.1 (gsrcShiftBack j ((t : ℕ) + 1 + (i : ℕ)))) (hcol_eq t)
        rw [hj']
  exact LinearEquiv.ofBijective encSub hbij

/-- Dimension of `(n, k, m, a)`-GSRC over `F` is `k * m` whenever `C_col` is an `(n, k)` MDS
linear code with `k ≤ n`. -/
theorem finrank_gsrcArrayCode {F : Type*} [Field F] [DecidableEq F] {n k m a : ℕ} [NeZero n]
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (hkn : k ≤ n) (α : F) :
    Module.finrank F (gsrcArrayCode C_col α : LinearArrayCode F (Fin n) (Fin (m + a))) = k * m := by
  rw [← (gsrcEncodingEquiv (m := m) (a := a) hmds hfin hkn α).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end ErasureAndDimension

end Papers.arxiv_2309_01963
