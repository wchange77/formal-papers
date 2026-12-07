module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ning Kang, Shanzhao Qiu, Shifeng Zhang,
Zhenguo Li, Shutao Xia, "PILC: Practical Image Lossless Compression with an End-to-end GPU
Oriented Neural Framework", arXiv:2206.05279 (v1), https://arxiv.org/abs/2206.05279.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Core Carriers and Cumulative Distributions for PILC (`arXiv:2206.05279v1`)

Core data structures and cumulative distribution primitives for Ning Kang, Shanzhao Qiu,
Shifeng Zhang, Zhenguo Li, and Shutao Xia, *PILC: Practical Image Lossless Compression with an
End-to-end GPU Oriented Neural Framework* (`arXiv:2206.05279v1`):

1. **RGB channel carrier (`RgbChannel`)** and **12-parameter Three-Way Auto-regressive (TWAR)
   parameter bundle (`TwarParams`)** with explicit equivalence `twarParamsEquivFin12` to
   `Fin 12 → R` (Section 3.1, Equations –).
2. **Quantized probability mass functions (`QuantizedPmf`)** with $P_x \ge 1$ and
   $\sum_x P_x = 2^M$, together with the cumulative distribution function $C_x = \sum_{i < x} P_i$
   (`cdf`) and its monotonicity and upper-bound properties (Section 3.2).

## Main declarations

- `Papers.arxiv_2206_05279.RgbChannel`, `Papers.arxiv_2206_05279.card_rgbChannel`.
- `Papers.arxiv_2206_05279.TwarParams`, `Papers.arxiv_2206_05279.twarParamsEquivFin12`,
  `Papers.arxiv_2206_05279.twarParamsEquivFin12_apply`,
  `Papers.arxiv_2206_05279.twarParamsEquivFin12_symm_apply`.
- `Papers.arxiv_2206_05279.QuantizedPmf`, `Papers.arxiv_2206_05279.cdf`,
  `Papers.arxiv_2206_05279.cdf_def`, `Papers.arxiv_2206_05279.cdf_zero`,
  `Papers.arxiv_2206_05279.cdf_add_le_cdf_of_lt`, `Papers.arxiv_2206_05279.cdf_lt_cdf_of_lt`,
  `Papers.arxiv_2206_05279.cdf_add_le_sum`, `Papers.arxiv_2206_05279.cdf_add_le_two_pow`.

## Source correspondence

In `arxiv.tex`:
- Section 3.1 (, Equations –
  , lines 335–346): `RgbChannel`, `TwarParams`, `twarParamsEquivFin12`.
- Section 3.2 (line 420): `QuantizedPmf`, `cdf`, `cdf_zero`, `cdf_add_le_cdf_of_lt`,
  `cdf_add_le_sum`, `cdf_add_le_two_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_05279

open scoped BigOperators
open Finset

/-! ### RGB Channels and Three-Way Auto-regressive (TWAR) Parameters -/

/-- The three color channels $(r, g, b)$ of an RGB image in the Three-Way Auto-regressive (TWAR)
model (Section 3.1, Equations –). -/
inductive RgbChannel : Type
  | r : RgbChannel
  | g : RgbChannel
  | b : RgbChannel
  deriving DecidableEq, Repr

/-- Finite enumeration of the three RGB color channels. -/
instance : Fintype RgbChannel where
  elems := {.r, .g, .b}
  complete := fun c ↦ by cases c <;> decide

/-- `RgbChannel` has cardinality $3$. -/
@[simp, grind =]
theorem card_rgbChannel : Fintype.card RgbChannel = 3 := rfl

/-- The 12 learnable parameters of the Three-Way Auto-regressive (TWAR) model over a carrier `R`:
3 weights and 1 bias for each of the red, green, and blue channels (Section 3.1, lines 335–346,
and Section 4.1). -/
@[ext]
structure TwarParams (R : Type*) where
  /-- Upper-left weight $w_{r,1}$ in Equation . -/
  wR1 : R
  /-- Upper weight $w_{r,2}$ in Equation . -/
  wR2 : R
  /-- Left weight $w_{r,3}$ in Equation . -/
  wR3 : R
  /-- Red channel bias $b_r$ in Equation . -/
  bR : R
  /-- Left green weight $w_{g,1}$ in Equation . -/
  wG1 : R
  /-- Left red weight $w_{g,2}$ in Equation . -/
  wG2 : R
  /-- Current-pixel red weight $w_{g,3}$ in Equation . -/
  wG3 : R
  /-- Green channel bias $b_g$ in Equation . -/
  bG : R
  /-- Left blue weight $w_{b,1}$ in Equation . -/
  wB1 : R
  /-- Left green weight $w_{b,2}$ in Equation . -/
  wB2 : R
  /-- Current-pixel green weight $w_{b,3}$ in Equation . -/
  wB3 : R
  /-- Blue channel bias $b_b$ in Equation . -/
  bB : R
  deriving DecidableEq, Repr

/-- Explicit equivalence between `TwarParams R` and `Fin 12 → R`, witnessing that the TWAR model
has exactly 12 scalar parameters (Section 3.1, line 346: "only has 12 parameters (with a bias in
each channel)"). -/
def twarParamsEquivFin12 (R : Type*) : TwarParams R ≃ (Fin 12 → R) where
  toFun p := fun
    | ⟨0, _⟩ => p.wR1
    | ⟨1, _⟩ => p.wR2
    | ⟨2, _⟩ => p.wR3
    | ⟨3, _⟩ => p.bR
    | ⟨4, _⟩ => p.wG1
    | ⟨5, _⟩ => p.wG2
    | ⟨6, _⟩ => p.wG3
    | ⟨7, _⟩ => p.bG
    | ⟨8, _⟩ => p.wB1
    | ⟨9, _⟩ => p.wB2
    | ⟨10, _⟩ => p.wB3
    | ⟨11, _⟩ => p.bB
  invFun v :=
    ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11⟩
  left_inv p := by cases p; rfl
  right_inv v := by
    ext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
    | ⟨6, _⟩ => rfl
    | ⟨7, _⟩ => rfl
    | ⟨8, _⟩ => rfl
    | ⟨9, _⟩ => rfl
    | ⟨10, _⟩ => rfl
    | ⟨11, _⟩ => rfl

/-- Pointwise evaluation of `twarParamsEquivFin12 R p`. -/
lemma twarParamsEquivFin12_apply {R : Type*} (p : TwarParams R) :
    twarParamsEquivFin12 R p = fun
      | ⟨0, _⟩ => p.wR1
      | ⟨1, _⟩ => p.wR2
      | ⟨2, _⟩ => p.wR3
      | ⟨3, _⟩ => p.bR
      | ⟨4, _⟩ => p.wG1
      | ⟨5, _⟩ => p.wG2
      | ⟨6, _⟩ => p.wG3
      | ⟨7, _⟩ => p.bG
      | ⟨8, _⟩ => p.wB1
      | ⟨9, _⟩ => p.wB2
      | ⟨10, _⟩ => p.wB3
      | ⟨11, _⟩ => p.bB := by
  unfold twarParamsEquivFin12
  rfl

/-- Pointwise evaluation of `(twarParamsEquivFin12 R).symm v`. -/
@[simp, grind =]
lemma twarParamsEquivFin12_symm_apply {R : Type*} (v : Fin 12 → R) :
    (twarParamsEquivFin12 R).symm v =
      ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11⟩ := by
  unfold twarParamsEquivFin12
  rfl

/-! ### Quantized Probability Mass Functions and Cumulative Distributions -/

/-- A quantized probability mass function over `Fin X` at resolution `M`, assigning to each symbol
`x : Fin X` an integer weight `1 ≤ pmf x` such that `∑ x, pmf x = 2 ^ M` (Section 3.2). -/
@[ext]
structure QuantizedPmf (M X : ℕ) where
  /-- The quantized integer probability mass assigned to each symbol `x : Fin X`. -/
  pmf : Fin X → ℕ
  /-- Every symbol has strictly positive integer mass (`1 ≤ P_x`). -/
  pos : ∀ x : Fin X, 1 ≤ pmf x
  /-- The quantized masses sum to `2 ^ M`. -/
  sum_eq : ∑ x : Fin X, pmf x = 2 ^ M

/-- Cumulative distribution function $C_x = \sum_{i < x} P_i$ of a symbol weight function
`P : Fin X → ℕ` (Section 3.2). -/
def cdf {X : ℕ} (P : Fin X → ℕ) (x : Fin X) : ℕ :=
  ∑ i ∈ univ.filter (· < x), P i

/-- Definitional unfolding of `cdf`. -/
lemma cdf_def {X : ℕ} (P : Fin X → ℕ) (x : Fin X) :
    cdf P x = ∑ i ∈ univ.filter (· < x), P i := by
  unfold cdf
  rfl

/-- The cumulative distribution at any symbol with `x.val = 0` is `0`. -/
lemma cdf_eq_zero_of_val_eq_zero {X : ℕ} (P : Fin X → ℕ) {x : Fin X} (hx : x.val = 0) :
    cdf P x = 0 := by
  rw [cdf_def]
  apply sum_eq_zero
  intro i hi
  rw [mem_filter] at hi
  exact False.elim (Nat.not_lt_zero i.val (hx ▸ hi.2))

/-- The cumulative distribution at `0 : Fin (X + 1)` is `0`. -/
@[simp, grind =]
lemma cdf_zero {X : ℕ} (P : Fin (X + 1) → ℕ) : cdf P 0 = 0 :=
  cdf_eq_zero_of_val_eq_zero P rfl

/-- If `x < y`, then `cdf P x + P x ≤ cdf P y`. -/
theorem cdf_add_le_cdf_of_lt {X : ℕ} (P : Fin X → ℕ) {x y : Fin X} (hxy : x < y) :
    cdf P x + P x ≤ cdf P y := by
  rw [cdf_def, cdf_def, Nat.add_comm]
  have hx_not_mem : x ∉ univ.filter (· < x) := by simp
  rw [← sum_insert hx_not_mem]
  apply sum_le_sum_of_subset
  intro i hi
  rw [mem_insert, mem_filter] at hi
  rw [mem_filter]
  refine ⟨mem_univ i, ?_⟩
  rcases hi with rfl | ⟨_, hix⟩
  · exact hxy
  · exact lt_trans hix hxy

/-- If every symbol has positive weight and `x < y`, then `cdf P x < cdf P y`. -/
theorem cdf_lt_cdf_of_lt {X : ℕ} {P : Fin X → ℕ} (hP : ∀ i, 1 ≤ P i) {x y : Fin X}
    (hxy : x < y) : cdf P x < cdf P y := by
  have h1 := cdf_add_le_cdf_of_lt P hxy
  have h2 := hP x
  omega

/-- For every symbol `x : Fin X`, `cdf P x + P x ≤ ∑ i : Fin X, P i`. -/
theorem cdf_add_le_sum {X : ℕ} (P : Fin X → ℕ) (x : Fin X) :
    cdf P x + P x ≤ ∑ i : Fin X, P i := by
  rw [cdf_def, Nat.add_comm]
  have hx_not_mem : x ∉ univ.filter (· < x) := by simp
  rw [← sum_insert hx_not_mem]
  exact sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- For a quantized PMF summing to `2 ^ M`, `cdf P x + P x ≤ 2 ^ M`. -/
theorem cdf_add_le_two_pow {M X : ℕ} {P : Fin X → ℕ} (hsum : ∑ i : Fin X, P i = 2 ^ M)
    (x : Fin X) : cdf P x + P x ≤ 2 ^ M :=
  hsum ▸ cdf_add_le_sum P x

end Papers.arxiv_2206_05279
