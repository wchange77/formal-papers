module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12295.Defs

/-!
# Single-Layer BaseConv Implementations of Linear Algebra Primitives

This module formalizes the single-layer `BaseConv` implementations of the `Read`, `Linear`,
`Multiply`, and `Square` linear algebra primitives, together with the `TruncPrimExpr`,
`PrimProg`, and `FullBCProg` program abstractions from `arXiv:2503.12295v1`, proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.12295».posEncode`, `Papers.«arxiv-2503.12295».readBaseConvLayer`,
  `Papers.«arxiv-2503.12295».readBaseConvLayer_evalResidualCyclic`: single-layer residual cyclic
  `FullBaseConvLayer` implementation of `readPrim` using one-hot positional encodings.
* `Papers.«arxiv-2503.12295».readSlicePrim`, `Papers.«arxiv-2503.12295».readSliceBaseConvLayer`,
  `Papers.«arxiv-2503.12295».readSliceBaseConvLayer_evalResidualCyclic`: in-place slice update
  `readSlicePrim` preserving all entries outside row `j` and columns `[a, a + dOut)`, realized in
  one `FullBaseConvLayer` residual cyclic layer; plus `truncPrimExpr_single_row` showing why
  column-truncating `readPrim` cannot aggregate `N ≥ 2` input rows.
* `Papers.«arxiv-2503.12295».linearBaseConvLayer`,
  `Papers.«arxiv-2503.12295».multiplyBaseConvLayer`,
  `Papers.«arxiv-2503.12295».squareBaseConvLayer`: single-layer causal and cyclic
  `FullBaseConvLayer` implementations of `linearPrim`, `multiplyPrim`, and `squarePrim`.
* `Papers.«arxiv-2503.12295».PrimProg`, `Papers.«arxiv-2503.12295».FullBCProg`,
  `Papers.«arxiv-2503.12295».posEncodeBaseConvLayer`,
  `Papers.«arxiv-2503.12295».PrimProg.toFullBCProg_eval`: compilation of primitive programs into
  equivalent sequences of `FullBaseConvLayer` layers.

## Source correspondence

* `sections/attn_expressivity.tex` (`sec:3.3_linalg_primitives`),
* `appendix/primitives.tex` (`app:baseconv_constructions_primitives`, lines 27–102).

## Formalization notes

* In `appendix/primitives.tex` (`app:baseconv_construction_read`, lines 32–74), the text states that
  `Read(i, j, a, b)` maps `ℝ^{N × d}` to `ℝ^{N × d}` while writing `u[k, a:b]` and
  `W_out = proj(a:b)`, which truncates columns outside `[a, b)` (making multi-row aggregation in
  `app:primitives_gd` and `app:primitives_newtons` impossible from `readPrim` alone, as proved in
  `truncPrimExpr_single_row`). Both `readPrim` (`readBaseConvLayer`) and the intended in-place
  slice update `readSlicePrim` (`readSliceBaseConvLayer`) are formalized.
-/

public section

namespace Papers.arxiv_2503_12295

open Matrix
open scoped Matrix

/-! ### 1. Single-Layer BaseConv Implementations of Read, Linear, Multiply, Square -/

/-- Prepends `N` one-hot positional encoding columns `I_N` to an `N × D` matrix `u`. -/
def posEncode {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin (N + D)) ℝ :=
  Matrix.of fun k c ↦
    if hc : c.1 < N then (if k.1 = c.1 then 1 else 0)
    else u k ⟨c.1 - N, by have := c.isLt; omega⟩

theorem posEncode_def {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    posEncode u = Matrix.of fun k c ↦
      if hc : c.1 < N then (if k.1 = c.1 then 1 else 0)
      else u k ⟨c.1 - N, by have := c.isLt; omega⟩ := by rfl

@[simp, grind =] theorem posEncode_apply {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ)
    (k : Fin N) (c : Fin (N + D)) :
    posEncode u k c = if hc : c.1 < N then (if k.1 = c.1 then 1 else 0)
      else u k ⟨c.1 - N, by have := c.isLt; omega⟩ := by rfl

private theorem cyclicConv_shiftReadKernel {N D' : ℕ} (i j : Fin N)
    (X : Matrix (Fin N) (Fin D') ℝ) (k : Fin N) (c : Fin D') :
    let h : Matrix (Fin N) (Fin D') ℝ :=
      Matrix.of fun m _ ↦ (if m.1 = (N + j.1 - i.1) % N then (1 : ℝ) else 0) -
        (if m.1 = 0 then 1 else 0)
    cyclicConv h X k c = X ⟨(k.1 + N - (N + j.1 - i.1) % N) % N,
      Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ c - X k c := by
  intro h
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  let s : Fin N := ⟨(N + j.1 - i.1) % N, Nat.mod_lt _ hN⟩
  let z : Fin N := ⟨0, hN⟩
  rw [cyclicConv_apply, cyclicVecConv_apply]
  have hsplit : ∀ m : Fin N, h m c * X ⟨(k.1 + N - m.1) % N, Nat.mod_lt _ hN⟩ c =
      (if m.1 = s.1 then 1 else 0) * X ⟨(k.1 + N - m.1) % N, Nat.mod_lt _ hN⟩ c -
        (if m.1 = z.1 then 1 else 0) * X ⟨(k.1 + N - m.1) % N, Nat.mod_lt _ hN⟩ c := by
    intro m; simp only [h, Matrix.of_apply, s, z]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h1 : (∑ m : Fin N, (if m.1 = s.1 then (1 : ℝ) else 0) *
      X ⟨(k.1 + N - m.1) % N, Nat.mod_lt _ hN⟩ c) =
      X ⟨(k.1 + N - s.1) % N, Nat.mod_lt _ hN⟩ c := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro m _ hm
      rw [ite_eq_right (fun h ↦ hm (Fin.ext h)), zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have h2 : (∑ m : Fin N, (if m.1 = z.1 then (1 : ℝ) else 0) *
      X ⟨(k.1 + N - m.1) % N, Nat.mod_lt _ hN⟩ c) = X k c := by
    rw [Finset.sum_eq_single z]
    · simp only [↓reduceIte, one_mul, z, Nat.sub_zero, Nat.add_mod_right]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
    · intro m _ hm
      rw [ite_eq_right (fun h ↦ hm (Fin.ext h)), zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [h1, h2]

private theorem mod_shiftRead_self {N : ℕ} (i j : Fin N) :
    (j.1 + N - (N + j.1 - i.1) % N) % N = i.1 := by
  have hi := i.isLt; have hj := j.isLt
  by_cases hij : i.1 ≤ j.1
  · have hlt : j.1 - i.1 < N := by omega
    have heq : (N + j.1 - i.1) % N = j.1 - i.1 := by
      rw [show N + j.1 - i.1 = N + (j.1 - i.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    rw [heq, show j.1 + N - (j.1 - i.1) = i.1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · have hlt : N + j.1 - i.1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt, show j.1 + N - (N + j.1 - i.1) = i.1 by omega,
      Nat.mod_eq_of_lt hi]

/-- Single-layer `FullBaseConvLayer` implementing `readPrim i j a dOut ha` via residual cyclic
evaluation on `posEncode u` (`app:baseconv_construction_read`). -/
def readBaseConvLayer (N D : ℕ) (i j : Fin N) (a dOut : ℕ) (_ha : a + dOut ≤ D) :
    FullBaseConvLayer N (N + D) (N + D) dOut where
  wGate := Matrix.of fun r _ ↦ if r.1 = j.1 then 1 else 0
  bGate := 0
  wIn := 1
  bIn := 0
  h := Matrix.of fun m _ ↦
    (if m.1 = (N + j.1 - i.1) % N then (1 : ℝ) else 0) - (if m.1 = 0 then 1 else 0)
  bConv := 0
  wOut := Matrix.of fun r c ↦ if r.1 = N + a + c.1 then 1 else 0
  bOut := 0

/-- Single-layer residual cyclic `BaseConv` exactly realizes `readPrim` on `posEncode u`. -/
theorem readBaseConvLayer_evalResidualCyclic {N D : ℕ} (i j : Fin N) (a dOut : ℕ)
    (ha : a + dOut ≤ D) (u : Matrix (Fin N) (Fin D) ℝ) :
    (readBaseConvLayer N D i j a dOut ha).evalResidualCyclic (posEncode u) =
      readPrim i j a dOut ha u := by
  ext k c
  rw [FullBaseConvLayer.evalResidualCyclic_apply, readPrim_apply]
  dsimp only [readBaseConvLayer]
  rw [Matrix.zero_apply, add_zero, Matrix.mul_apply]
  have hidx : N + a + c.1 < N + D := by have := c.isLt; omega
  let r₀ : Fin (N + D) := ⟨N + a + c.1, hidx⟩
  rw [Finset.sum_eq_single r₀]
  · simp only [Matrix.add_apply, Matrix.hadamard_apply, add_zero, Matrix.mul_one,
      Matrix.of_apply, r₀, ↓reduceIte, mul_one]
    have hGate : (posEncode u * Matrix.of fun (r _ : Fin (N + D)) ↦
        if r.1 = j.1 then (1 : ℝ) else 0) k r₀ = if k = j then 1 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩]
      · simp only [posEncode_apply, j.isLt, ↓reduceDIte, Matrix.of_apply, ↓reduceIte, mul_one]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
          simp [hkj, hne]
      · intro r _ hr
        have hne : r.1 ≠ j.1 := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hConv := cyclicConv_shiftReadKernel i j (posEncode u) k r₀
    dsimp only at hConv
    rw [hGate, hConv]
    have hnot : ¬ r₀.1 < N := by dsimp [r₀]; omega
    by_cases hkj : k = j
    · subst hkj
      have hmod : (⟨(k.1 + N - (N + k.1 - i.1) % N) % N,
          Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ : Fin N) = i :=
        Fin.ext (mod_shiftRead_self i k)
      rw [ite_eq_left rfl, ite_eq_left rfl, hmod, one_mul, sub_add_cancel, posEncode_apply,
        dite_eq_right hnot]
      congr 1; ext; dsimp [r₀]; omega
    · rw [ite_eq_right hkj, ite_eq_right hkj, zero_mul, zero_add, posEncode_apply,
        dite_eq_right hnot]
      congr 1; ext; dsimp [r₀]; omega
  · intro r _ hr
    have hne : r.1 ≠ N + a + c.1 := fun h ↦ hr (Fin.ext h)
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- In-place slice `Read` primitive mapping `u : Matrix (Fin N) (Fin D) ℝ` to itself with row `j`
on columns `[a, a + dOut)` overwritten by row `i`'s entries on `[a, a + dOut)`. -/
def readSlicePrim {N D : ℕ} (i j : Fin N) (a dOut : ℕ) (_ha : a + dOut ≤ D)
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun k c ↦ if k = j ∧ a ≤ c.1 ∧ c.1 < a + dOut then u i c else u k c

theorem readSlicePrim_def {N D : ℕ} (i j : Fin N) (a dOut : ℕ) (ha : a + dOut ≤ D)
    (u : Matrix (Fin N) (Fin D) ℝ) :
    readSlicePrim i j a dOut ha u =
      Matrix.of fun k c ↦ if k = j ∧ a ≤ c.1 ∧ c.1 < a + dOut then u i c else u k c := by rfl

@[simp, grind =] theorem readSlicePrim_apply {N D : ℕ} (i j : Fin N) (a dOut : ℕ)
    (ha : a + dOut ≤ D) (u : Matrix (Fin N) (Fin D) ℝ) (k : Fin N) (c : Fin D) :
    readSlicePrim i j a dOut ha u k c =
      if k = j ∧ a ≤ c.1 ∧ c.1 < a + dOut then u i c else u k c := by rfl

/-- Single-layer `FullBaseConvLayer` implementing in-place `readSlicePrim i j a dOut ha` via
residual cyclic evaluation on `posEncode u`. -/
def readSliceBaseConvLayer (N D : ℕ) (i j : Fin N) (a dOut : ℕ) (_ha : a + dOut ≤ D) :
    FullBaseConvLayer N (N + D) (N + D) D where
  wGate := Matrix.of fun r c ↦ if r.1 = j.1 ∧ N + a ≤ c.1 ∧ c.1 < N + a + dOut then 1 else 0
  bGate := 0
  wIn := 1
  bIn := 0
  h := Matrix.of fun m _ ↦
    (if m.1 = (N + j.1 - i.1) % N then (1 : ℝ) else 0) - (if m.1 = 0 then 1 else 0)
  bConv := 0
  wOut := Matrix.of fun r c ↦ if r.1 = N + c.1 then 1 else 0
  bOut := 0

/-- Single-layer residual cyclic `BaseConv` exactly realizes `readSlicePrim` on `posEncode u`. -/
theorem readSliceBaseConvLayer_evalResidualCyclic {N D : ℕ} (i j : Fin N) (a dOut : ℕ)
    (ha : a + dOut ≤ D) (u : Matrix (Fin N) (Fin D) ℝ) :
    (readSliceBaseConvLayer N D i j a dOut ha).evalResidualCyclic (posEncode u) =
      readSlicePrim i j a dOut ha u := by
  ext k c
  rw [FullBaseConvLayer.evalResidualCyclic_apply, readSlicePrim_apply]
  dsimp only [readSliceBaseConvLayer]
  rw [Matrix.zero_apply, add_zero, Matrix.mul_apply]
  have hidx : N + c.1 < N + D := by have := c.isLt; omega
  let r₀ : Fin (N + D) := ⟨N + c.1, hidx⟩
  rw [Finset.sum_eq_single r₀]
  · simp only [Matrix.add_apply, Matrix.hadamard_apply, add_zero, Matrix.mul_one,
      Matrix.of_apply, r₀, ↓reduceIte, mul_one]
    have hGate : (posEncode u * Matrix.of fun (r col : Fin (N + D)) ↦
        if r.1 = j.1 ∧ N + a ≤ col.1 ∧ col.1 < N + a + dOut then (1 : ℝ) else 0) k r₀ =
        if k = j ∧ a ≤ c.1 ∧ c.1 < a + dOut then 1 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩]
      · simp only [posEncode_apply, j.isLt, ↓reduceDIte, Matrix.of_apply, r₀]
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte, true_and, one_mul]
          have hiff : (N + a ≤ N + c.1 ∧ N + c.1 < N + a + dOut) ↔
              (a ≤ c.1 ∧ c.1 < a + dOut) := by omega
          by_cases hcnd : a ≤ c.1 ∧ c.1 < a + dOut
          · rw [ite_eq_left (hiff.mpr hcnd), ite_eq_left hcnd]
          · rw [ite_eq_right (fun h ↦ hcnd (hiff.mp h)), ite_eq_right hcnd]
        · have hne : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
          simp [hkj, hne]
      · intro r _ hr
        have hne : r.1 ≠ j.1 := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hConv := cyclicConv_shiftReadKernel i j (posEncode u) k r₀
    dsimp only at hConv
    rw [hGate, hConv]
    have hnot : ¬ r₀.1 < N := by dsimp [r₀]; omega
    have hc_eq : (⟨r₀.1 - N, by dsimp [r₀]; have := c.isLt; omega⟩ : Fin D) = c :=
      Fin.ext (by dsimp [r₀]; omega)
    by_cases hcnd : k = j ∧ a ≤ c.1 ∧ c.1 < a + dOut
    · rcases hcnd with ⟨hkj, hca, hcb⟩
      subst hkj
      have hmod : (⟨(k.1 + N - (N + k.1 - i.1) % N) % N,
          Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ : Fin N) = i :=
        Fin.ext (mod_shiftRead_self i k)
      rw [ite_eq_left ⟨rfl, hca, hcb⟩, ite_eq_left ⟨rfl, hca, hcb⟩, hmod, one_mul,
        sub_add_cancel, posEncode_apply, dite_eq_right hnot, hc_eq]
    · rw [ite_eq_right hcnd, ite_eq_right hcnd, zero_mul, zero_add, posEncode_apply,
        dite_eq_right hnot, hc_eq]
  · intro r _ hr
    have hne : r.1 ≠ N + c.1 := fun h ↦ hr (Fin.ext h)
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Composite sequence-model expressions built from column-truncating `readPrim`, `linearPrim`,
and `multiplyPrim`. -/
inductive TruncPrimExpr (N D₀ : ℕ) : ℕ → Type where
  | id : TruncPrimExpr N D₀ D₀
  | read {D : ℕ} (i j : Fin N) (a dOut : ℕ) (ha : a + dOut ≤ D)
      (e : TruncPrimExpr N D₀ D) : TruncPrimExpr N D₀ dOut
  | linear {dIn dOut : ℕ} (H : Matrix (Fin dIn) (Fin dOut) ℝ)
      (e : TruncPrimExpr N D₀ dIn) : TruncPrimExpr N D₀ dOut
  | mul {D : ℕ} (a b dOut : ℕ) (ha : a + dOut ≤ D) (hb : b + dOut ≤ D)
      (e : TruncPrimExpr N D₀ D) : TruncPrimExpr N D₀ dOut

/-- Evaluates a `TruncPrimExpr` on an input matrix `u`. -/
def TruncPrimExpr.eval {N D₀ : ℕ} : {D : ℕ} → TruncPrimExpr N D₀ D →
    Matrix (Fin N) (Fin D₀) ℝ → Matrix (Fin N) (Fin D) ℝ
  | _, .id => fun u ↦ u
  | _, .read i j a dOut ha e => fun u ↦ readPrim i j a dOut ha (e.eval u)
  | _, .linear H e => fun u ↦ linearPrim H (e.eval u)
  | _, .mul a b dOut ha hb e => fun u ↦ multiplyPrim a b dOut ha hb (e.eval u)

/-- Every row `k` of a composition of `readPrim`, `linearPrim`, and `multiplyPrim` depends on at
most one input row `ρ k`, showing why column-truncating `readPrim` alone cannot sum across
`N ≥ 2` distinct input rows. -/
theorem truncPrimExpr_single_row {N D₀ D : ℕ} (e : TruncPrimExpr N D₀ D) :
    ∃ ρ : Fin N → Fin N, ∀ u v : Matrix (Fin N) (Fin D₀) ℝ, ∀ k : Fin N,
      u (ρ k) = v (ρ k) → e.eval u k = e.eval v k := by
  induction e with
  | id => exact ⟨fun k ↦ k, fun _ _ _ h ↦ h⟩
  | read i j a dOut ha e ih =>
      obtain ⟨ρ, hρ⟩ := ih
      refine ⟨fun k ↦ if k = j then ρ i else ρ k, fun u v k huv ↦ ?_⟩
      ext c
      dsimp only [TruncPrimExpr.eval]
      rw [readPrim_apply, readPrim_apply]
      by_cases hkj : k = j
      · subst hkj
        dsimp only at huv
        simp only [↓reduceIte] at huv
        simp [hρ u v i huv]
      · dsimp only at huv
        simp only [hkj, ↓reduceIte] at huv
        simp [hkj, hρ u v k huv]
  | linear H e ih =>
      obtain ⟨ρ, hρ⟩ := ih
      refine ⟨ρ, fun u v k huv ↦ ?_⟩
      ext c
      dsimp only [TruncPrimExpr.eval]
      rw [linearPrim_apply, linearPrim_apply, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hρ u v k huv]
  | mul a b dOut ha hb e ih =>
      obtain ⟨ρ, hρ⟩ := ih
      refine ⟨ρ, fun u v k huv ↦ ?_⟩
      ext c
      dsimp only [TruncPrimExpr.eval]
      rw [multiplyPrim_apply, multiplyPrim_apply, hρ u v k huv]

/-- Corollary of `truncPrimExpr_single_row`: when `2 ≤ N` and `1 ≤ D₀`, no `TruncPrimExpr` can
equal `u ↦ fun _ _ ↦ u 0 0 + u 1 0`. -/
theorem truncPrimExpr_ne_two_row_sum {N D₀ D : ℕ} (hN : 2 ≤ N) (hD₀ : 1 ≤ D₀) (hD : 1 ≤ D)
    (e : TruncPrimExpr N D₀ D) :
    ∃ u : Matrix (Fin N) (Fin D₀) ℝ,
      e.eval u ⟨0, by omega⟩ ⟨0, hD⟩ ≠ u ⟨0, by omega⟩ ⟨0, hD₀⟩ + u ⟨1, by omega⟩ ⟨0, hD₀⟩ := by
  obtain ⟨ρ, hρ⟩ := truncPrimExpr_single_row e
  let r₀ : Fin N := ⟨0, by omega⟩
  let r₁ : Fin N := ⟨1, by omega⟩
  let c₀ : Fin D₀ := ⟨0, hD₀⟩
  let k₀ : Fin N := ⟨0, by omega⟩
  let d₀ : Fin D := ⟨0, hD⟩
  by_cases h0 : ρ k₀ = r₀
  · let u : Matrix (Fin N) (Fin D₀) ℝ := 0
    let v : Matrix (Fin N) (Fin D₀) ℝ := Matrix.of fun r c ↦ if r = r₁ ∧ c = c₀ then 1 else 0
    have huv : u (ρ k₀) = v (ρ k₀) := by
      ext c; simp [u, v, h0, show r₀ ≠ r₁ from by simp [r₀, r₁, Fin.ext_iff]]
    have heq := congrFun (hρ u v k₀ huv) d₀
    by_cases hval : e.eval u k₀ d₀ = u r₀ c₀ + u r₁ c₀
    · refine ⟨v, fun hv ↦ ?_⟩
      rw [← heq, hval] at hv
      simp [u, v, r₀, r₁, c₀, Fin.ext_iff] at hv
    · exact ⟨u, hval⟩
  · let u : Matrix (Fin N) (Fin D₀) ℝ := 0
    let v : Matrix (Fin N) (Fin D₀) ℝ := Matrix.of fun r c ↦ if r = r₀ ∧ c = c₀ then 1 else 0
    have huv : u (ρ k₀) = v (ρ k₀) := by ext c; simp [u, v, h0]
    have heq := congrFun (hρ u v k₀ huv) d₀
    by_cases hval : e.eval u k₀ d₀ = u r₀ c₀ + u r₁ c₀
    · refine ⟨v, fun hv ↦ ?_⟩
      rw [← heq, hval] at hv
      simp [u, v, r₀, r₁, c₀, Fin.ext_iff] at hv
    · exact ⟨u, hval⟩

/-- Single-layer `FullBaseConvLayer` implementing `linearPrim H`
(`app:baseconv_construction_affine`). -/
def linearBaseConvLayer (N dIn dOut : ℕ) (H : Matrix (Fin dIn) (Fin dOut) ℝ) :
    FullBaseConvLayer N dIn dIn dOut where
  wGate := 1
  bGate := 0
  wIn := 0
  bIn := 0
  h := 0
  bConv := Matrix.of fun _ _ ↦ 1
  wOut := H
  bOut := 0

/-- Causal evaluation of `linearBaseConvLayer` equals `linearPrim H`. -/
theorem linearBaseConvLayer_evalCausal {N dIn dOut : ℕ} (H : Matrix (Fin dIn) (Fin dOut) ℝ)
    (u : Matrix (Fin N) (Fin dIn) ℝ) :
    (linearBaseConvLayer N dIn dOut H).evalCausal u = linearPrim H u := by
  rw [FullBaseConvLayer.evalCausal_def, linearPrim_def]
  dsimp only [linearBaseConvLayer]
  have h1 : Matrix.hadamard (u * (1 : Matrix (Fin dIn) (Fin dIn) ℝ) + 0)
      (acyclicConv (0 : Matrix (Fin N) (Fin dIn) ℝ) (u * (0 : Matrix (Fin dIn) (Fin dIn) ℝ) + 0) +
        Matrix.of fun _ _ ↦ (1 : ℝ)) = u := by
    ext i j; simp [Matrix.hadamard_apply]
  rw [h1, add_zero]

/-- Cyclic evaluation of `linearBaseConvLayer` equals `linearPrim H`. -/
theorem linearBaseConvLayer_evalCyclic {N dIn dOut : ℕ} (H : Matrix (Fin dIn) (Fin dOut) ℝ)
    (u : Matrix (Fin N) (Fin dIn) ℝ) :
    (linearBaseConvLayer N dIn dOut H).evalCyclic u = linearPrim H u := by
  rw [FullBaseConvLayer.evalCyclic_def, linearPrim_def]
  dsimp only [linearBaseConvLayer]
  have h1 : Matrix.hadamard (u * (1 : Matrix (Fin dIn) (Fin dIn) ℝ) + 0)
      (cyclicConv (0 : Matrix (Fin N) (Fin dIn) ℝ) (u * (0 : Matrix (Fin dIn) (Fin dIn) ℝ) + 0) +
        Matrix.of fun _ _ ↦ (1 : ℝ)) = u := by
    ext i j; simp [Matrix.hadamard_apply]
  rw [h1, add_zero]

private theorem acyclicConv_rowZero {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) :
    acyclicConv (Matrix.of fun (m : Fin N) (_ : Fin D) ↦ if m.1 = 0 then (1 : ℝ) else 0) X = X := by
  ext i j
  rw [acyclicConv_apply, acyclicVecConv_apply,
    Finset.sum_eq_single ⟨0, Nat.succ_pos i.1⟩]
  · simp
  · intro k _ hk
    have hne : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private theorem cyclicConv_rowZero {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) :
    cyclicConv (Matrix.of fun (m : Fin N) (_ : Fin D) ↦ if m.1 = 0 then (1 : ℝ) else 0) X = X := by
  ext i j
  rw [cyclicConv_apply, cyclicVecConv_apply, Finset.sum_eq_single ⟨0, Nat.zero_lt_of_lt i.isLt⟩]
  · simp [Nat.mod_eq_of_lt i.isLt]
  · intro k _ hk
    have hne : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Single-layer `FullBaseConvLayer` implementing `multiplyPrim a b dOut ha hb`
(`app:baseconv_construction_multiply`). -/
def multiplyBaseConvLayer (N dIn a b dOut : ℕ) (_ha : a + dOut ≤ dIn) (_hb : b + dOut ≤ dIn) :
    FullBaseConvLayer N dIn dOut dOut where
  wGate := Matrix.of fun r c ↦ if r.1 = b + c.1 then 1 else 0
  bGate := 0
  wIn := Matrix.of fun r c ↦ if r.1 = a + c.1 then 1 else 0
  bIn := 0
  h := Matrix.of fun m _ ↦ if m.1 = 0 then 1 else 0
  bConv := 0
  wOut := 1
  bOut := 0

private theorem mul_proj_cols {N dIn a dOut : ℕ} (ha : a + dOut ≤ dIn)
    (u : Matrix (Fin N) (Fin dIn) ℝ) (i : Fin N) (c : Fin dOut) :
    (u * Matrix.of fun (r : Fin dIn) (col : Fin dOut) ↦ if r.1 = a + col.1 then (1 : ℝ) else 0)
        i c = u i ⟨a + c.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt a) ha⟩ := by
  rw [Matrix.mul_apply,
    Finset.sum_eq_single ⟨a + c.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt a) ha⟩]
  · simp
  · intro r _ hr
    have hne : r.1 ≠ a + c.1 := fun h ↦ hr (Fin.ext h)
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Causal evaluation of `multiplyBaseConvLayer` equals `multiplyPrim a b dOut ha hb`. -/
theorem multiplyBaseConvLayer_evalCausal {N dIn : ℕ} (a b dOut : ℕ) (ha : a + dOut ≤ dIn)
    (hb : b + dOut ≤ dIn) (u : Matrix (Fin N) (Fin dIn) ℝ) :
    (multiplyBaseConvLayer N dIn a b dOut ha hb).evalCausal u = multiplyPrim a b dOut ha hb u := by
  ext i c
  rw [FullBaseConvLayer.evalCausal_def, multiplyPrim_apply]
  dsimp only [multiplyBaseConvLayer]
  rw [Matrix.mul_one, add_zero, add_zero, add_zero, add_zero, acyclicConv_rowZero,
    Matrix.hadamard_apply, mul_proj_cols hb, mul_proj_cols ha, mul_comm]

/-- Cyclic evaluation of `multiplyBaseConvLayer` equals `multiplyPrim a b dOut ha hb`. -/
theorem multiplyBaseConvLayer_evalCyclic {N dIn : ℕ} (a b dOut : ℕ) (ha : a + dOut ≤ dIn)
    (hb : b + dOut ≤ dIn) (u : Matrix (Fin N) (Fin dIn) ℝ) :
    (multiplyBaseConvLayer N dIn a b dOut ha hb).evalCyclic u = multiplyPrim a b dOut ha hb u := by
  ext i c
  rw [FullBaseConvLayer.evalCyclic_def, multiplyPrim_apply]
  dsimp only [multiplyBaseConvLayer]
  rw [Matrix.mul_one, add_zero, add_zero, add_zero, add_zero, cyclicConv_rowZero,
    Matrix.hadamard_apply, mul_proj_cols hb, mul_proj_cols ha, mul_comm]

/-- Single-layer `FullBaseConvLayer` implementing `squarePrim` on `N × D` matrices. -/
def squareBaseConvLayer (N D : ℕ) : FullBaseConvLayer N D D D :=
  multiplyBaseConvLayer N D 0 0 D (Nat.zero_add D).le (Nat.zero_add D).le

/-- Causal evaluation of `squareBaseConvLayer` equals `squarePrim`. -/
theorem squareBaseConvLayer_evalCausal {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    (squareBaseConvLayer N D).evalCausal u = squarePrim u := by
  rw [squarePrim_eq_multiplyPrim]
  exact multiplyBaseConvLayer_evalCausal 0 0 D (Nat.zero_add D).le (Nat.zero_add D).le u

/-- Cyclic evaluation of `squareBaseConvLayer` equals `squarePrim`. -/
theorem squareBaseConvLayer_evalCyclic {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    (squareBaseConvLayer N D).evalCyclic u = squarePrim u := by
  rw [squarePrim_eq_multiplyPrim]
  exact multiplyBaseConvLayer_evalCyclic 0 0 D (Nat.zero_add D).le (Nat.zero_add D).le u

/-! ### 2. Primitive Programs and Full BaseConv Layer Programs -/

/-- Sequence-model primitive program built from `readSlicePrim`, `linearPrim`, and `multiplyPrim`.
-/
inductive PrimProg (N : ℕ) : ℕ → ℕ → Type where
  | nil (D : ℕ) : PrimProg N D D
  | readSlice {dIn dMid dOut : ℕ} (i j : Fin N) (a d : ℕ) (ha : a + d ≤ dIn)
      (rest : PrimProg N dIn dOut) (h : dIn = dMid) : PrimProg N dMid dOut
  | linear {dIn dMid dOut : ℕ} (H : Matrix (Fin dIn) (Fin dMid) ℝ)
      (rest : PrimProg N dMid dOut) : PrimProg N dIn dOut
  | mul {dIn dMid dOut : ℕ} (a b d : ℕ) (ha : a + d ≤ dIn) (hb : b + d ≤ dIn)
      (rest : PrimProg N d dOut) (h : d = dMid) : PrimProg N dIn dOut

/-- Evaluates a `PrimProg` on an input matrix `u`. -/
def PrimProg.eval {N : ℕ} : {dIn dOut : ℕ} → PrimProg N dIn dOut →
    Matrix (Fin N) (Fin dIn) ℝ → Matrix (Fin N) (Fin dOut) ℝ
  | _, _, .nil _ => fun u ↦ u
  | _, _, .readSlice i j a d ha rest h => fun u ↦
      rest.eval (readSlicePrim i j a d ha (h ▸ u))
  | _, _, .linear H rest => fun u ↦ rest.eval (linearPrim H u)
  | _, _, .mul a b d ha hb rest _ => fun u ↦ rest.eval (multiplyPrim a b d ha hb u)

@[simp] theorem PrimProg.eval_nil {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    (PrimProg.nil D).eval u = u := by rfl

@[simp] theorem PrimProg.eval_readSlice {N dIn dMid dOut : ℕ} (i j : Fin N) (a d : ℕ)
    (ha : a + d ≤ dIn) (rest : PrimProg N dIn dOut) (h : dIn = dMid)
    (u : Matrix (Fin N) (Fin dMid) ℝ) :
    (PrimProg.readSlice i j a d ha rest h).eval u =
      rest.eval (readSlicePrim i j a d ha (h ▸ u)) := by rfl

@[simp] theorem PrimProg.eval_linear {N dIn dMid dOut : ℕ} (H : Matrix (Fin dIn) (Fin dMid) ℝ)
    (rest : PrimProg N dMid dOut) (u : Matrix (Fin N) (Fin dIn) ℝ) :
    (PrimProg.linear H rest).eval u = rest.eval (linearPrim H u) := by rfl

@[simp] theorem PrimProg.eval_mul {N dIn dMid dOut : ℕ} (a b d : ℕ) (ha : a + d ≤ dIn)
    (hb : b + d ≤ dIn) (rest : PrimProg N d dOut) (h : d = dMid)
    (u : Matrix (Fin N) (Fin dIn) ℝ) :
    (PrimProg.mul a b d ha hb rest h).eval u = rest.eval (multiplyPrim a b d ha hb u) := by rfl

/-- Concatenates two compatible `PrimProg` programs. -/
def PrimProg.comp {N : ℕ} : {d₁ d₂ d₃ : ℕ} → PrimProg N d₁ d₂ → PrimProg N d₂ d₃ →
    PrimProg N d₁ d₃
  | _, _, _, .nil _, q => q
  | _, _, _, .readSlice i j a d ha rest h, q => .readSlice i j a d ha (rest.comp q) h
  | _, _, _, .linear H rest, q => .linear H (rest.comp q)
  | _, _, _, .mul a b d ha hb rest h, q => .mul a b d ha hb (rest.comp q) h

@[simp] theorem PrimProg.eval_comp {N d₁ d₂ d₃ : ℕ} (p : PrimProg N d₁ d₂)
    (q : PrimProg N d₂ d₃) (u : Matrix (Fin N) (Fin d₁) ℝ) :
    (p.comp q).eval u = q.eval (p.eval u) := by
  induction p with
  | nil _ => rfl
  | readSlice i j a d ha rest h ih => exact ih q (readSlicePrim i j a d ha (h ▸ u))
  | linear H rest ih => exact ih q (linearPrim H u)
  | mul a b d ha hb rest h ih => exact ih q (multiplyPrim a b d ha hb u)

/-- Iterates a square-dimension `PrimProg` `k` times. -/
def PrimProg.iterate {N D : ℕ} (step : PrimProg N D D) : ℕ → PrimProg N D D
  | 0 => .nil D
  | k + 1 => step.comp (step.iterate k)

@[simp] theorem PrimProg.iterate_zero {N D : ℕ} (step : PrimProg N D D) :
    step.iterate 0 = .nil D := by rfl

@[simp] theorem PrimProg.iterate_succ {N D : ℕ} (step : PrimProg N D D) (k : ℕ) :
    step.iterate (k + 1) = step.comp (step.iterate k) := by rfl

theorem PrimProg.eval_iterate {N D : ℕ} (step : PrimProg N D D) (k : ℕ)
    (u : Matrix (Fin N) (Fin D) ℝ) :
    (step.iterate k).eval u = (step.eval)^[k] u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [PrimProg.iterate, PrimProg.eval_comp, ih, Function.iterate_succ_apply]

/-- Sequence of `FullBaseConvLayer` operations (causal and residual-cyclic). -/
inductive FullBCProg (N : ℕ) : ℕ → ℕ → Type where
  | nil (D : ℕ) : FullBCProg N D D
  | causalOut {dIn dMid dOut dFinal : ℕ} (L : FullBaseConvLayer N dIn dMid dOut)
      (rest : FullBCProg N dOut dFinal) : FullBCProg N dIn dFinal
  | residualCyclic {dIn dOut dFinal : ℕ} (L : FullBaseConvLayer N dIn dIn dOut)
      (rest : FullBCProg N dOut dFinal) : FullBCProg N dIn dFinal

/-- Evaluates a `FullBCProg` on an input matrix `u`. -/
def FullBCProg.eval {N : ℕ} : {dIn dOut : ℕ} → FullBCProg N dIn dOut →
    Matrix (Fin N) (Fin dIn) ℝ → Matrix (Fin N) (Fin dOut) ℝ
  | _, _, .nil _ => fun u ↦ u
  | _, _, .causalOut L rest => fun u ↦ rest.eval (L.evalCausal u)
  | _, _, .residualCyclic L rest => fun u ↦ rest.eval (L.evalResidualCyclic u)

@[simp] theorem FullBCProg.eval_nil {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    (FullBCProg.nil D).eval u = u := by rfl

@[simp] theorem FullBCProg.eval_causalOut {N dIn dMid dOut dFinal : ℕ}
    (L : FullBaseConvLayer N dIn dMid dOut) (rest : FullBCProg N dOut dFinal)
    (u : Matrix (Fin N) (Fin dIn) ℝ) :
    (FullBCProg.causalOut L rest).eval u = rest.eval (L.evalCausal u) := by rfl

@[simp] theorem FullBCProg.eval_residualCyclic {N dIn dOut dFinal : ℕ}
    (L : FullBaseConvLayer N dIn dIn dOut) (rest : FullBCProg N dOut dFinal)
    (u : Matrix (Fin N) (Fin dIn) ℝ) :
    (FullBCProg.residualCyclic L rest).eval u = rest.eval (L.evalResidualCyclic u) := by rfl

/-- Single `FullBaseConvLayer` prepending one-hot positional encodings (`u ↦ posEncode u`). -/
def posEncodeBaseConvLayer (N D : ℕ) : FullBaseConvLayer N D D (N + D) where
  wGate := 1
  bGate := 0
  wIn := 0
  bIn := 0
  h := 0
  bConv := Matrix.of fun _ _ ↦ 1
  wOut := Matrix.of fun r c ↦ if c.1 = N + r.1 then 1 else 0
  bOut := Matrix.of fun k c ↦ if c.1 < N then (if k.1 = c.1 then 1 else 0) else 0

theorem posEncodeBaseConvLayer_evalCausal {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    (posEncodeBaseConvLayer N D).evalCausal u = posEncode u := by
  ext k c
  rw [FullBaseConvLayer.evalCausal_apply, posEncode_apply]
  dsimp only [posEncodeBaseConvLayer]
  have h1 : Matrix.hadamard (u * (1 : Matrix (Fin D) (Fin D) ℝ) + 0)
      (acyclicConv (0 : Matrix (Fin N) (Fin D) ℝ) (u * (0 : Matrix (Fin D) (Fin D) ℝ) + 0) +
        Matrix.of fun _ _ ↦ (1 : ℝ)) = u := by
    ext i j; simp [Matrix.hadamard_apply]
  rw [h1, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  by_cases hc : c.1 < N
  · simp only [hc, ↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_eq_zero (fun r _ ↦ by simp [show c.1 ≠ N + r.1 by omega]), zero_add]
  · simp only [hc, ↓reduceDIte, ↓reduceIte, add_zero]
    let r₀ : Fin D := ⟨c.1 - N, by have := c.isLt; omega⟩
    rw [Finset.sum_eq_single r₀]
    · rw [ite_eq_left (by dsimp [r₀]; omega), mul_one]
    · intro r _ hr
      have hne : c.1 ≠ N + r.1 := fun h ↦ hr (Fin.ext (by dsimp [r₀]; omega))
      simp [hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Compiles any `PrimProg` into an equivalent sequence of `FullBaseConvLayer` layers. -/
def PrimProg.toFullBCProg {N : ℕ} : {dIn dOut : ℕ} → PrimProg N dIn dOut → FullBCProg N dIn dOut
  | _, _, .nil D => .nil D
  | _, _, .readSlice (dIn := dIn) i j a d ha rest h =>
      h ▸ (.causalOut (posEncodeBaseConvLayer N dIn)
        (.residualCyclic (readSliceBaseConvLayer N dIn i j a d ha)
          rest.toFullBCProg))
  | _, _, .linear (dIn := dIn) (dMid := dMid) H rest =>
      .causalOut (linearBaseConvLayer N dIn dMid H) rest.toFullBCProg
  | _, _, .mul (dIn := dIn) a b d ha hb rest _ =>
      .causalOut (multiplyBaseConvLayer N dIn a b d ha hb) rest.toFullBCProg

/-- Evaluating the compiled `FullBCProg` agrees identically with `PrimProg.eval`. -/
theorem PrimProg.toFullBCProg_eval {N dIn dOut : ℕ} (p : PrimProg N dIn dOut)
    (u : Matrix (Fin N) (Fin dIn) ℝ) :
    p.toFullBCProg.eval u = p.eval u := by
  induction p with
  | nil _ => dsimp only [PrimProg.toFullBCProg, FullBCProg.eval, PrimProg.eval]
  | readSlice i j a d ha rest h ih =>
      subst h
      dsimp only [PrimProg.toFullBCProg, FullBCProg.eval, PrimProg.eval]
      rw [posEncodeBaseConvLayer_evalCausal, readSliceBaseConvLayer_evalResidualCyclic, ih]
  | linear H rest ih =>
      dsimp only [PrimProg.toFullBCProg, FullBCProg.eval, PrimProg.eval]
      rw [linearBaseConvLayer_evalCausal, ih]
  | mul a b d ha hb rest h ih =>
      dsimp only [PrimProg.toFullBCProg, FullBCProg.eval, PrimProg.eval]
      rw [multiplyBaseConvLayer_evalCausal, ih]

end Papers.arxiv_2503_12295
