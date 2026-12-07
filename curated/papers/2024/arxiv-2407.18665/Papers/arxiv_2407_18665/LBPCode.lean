module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeinab Sedaghatjoo, Hossein Hosseinzadeh,
   Bahram Sadeghi Bigham, "Local Binary Pattern(LBP) Optimization for Feature Extraction",
   arXiv:2407.18665 (v1), https://arxiv.org/abs/2407.18665. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Local Binary Pattern (LBP) Encoding, Inversion, and Dyadic Histogram Restriction

This module formalizes the Local Binary Pattern (LBP) thresholding and 8-bit encoding operators,
uniform binary patterns, the greedy top-down inverse algorithm (`lbp⁻¹`), the bijection between
8-bit binary vectors and `{0, ..., 255}`, and the dyadic histogram bit-truncation property from
Sections 1 and 2 of Zeinab Sedaghatjoo, Hossein Hosseinzadeh, and Bahram Sadeghi Bigham,
*Local Binary Pattern(LBP) Optimization for Feature Extraction* (`arXiv:2407.18665v1`).

## Main declarations

* `Papers.arxiv_2407_18665.thresholdBit`: binary threshold function $S(p, c) \in \{0, 1\}$
  comparing a neighbor intensity $g(p)$ against the center intensity $g(c)$.
* `Papers.arxiv_2407_18665.lbpOffsets`, `Papers.arxiv_2407_18665.lbpCode`,
  `Papers.arxiv_2407_18665.lbpPatch3x3`: clockwise $3 \times 3$ neighborhood offsets and 8-bit
  LBP encoding $\mathrm{lbp}(c) = \sum_{i=0}^{7} 2^i S(p_{i+1}, c) \in \mathrm{Fin}\,256$.
* `Papers.arxiv_2407_18665.circularTransitions`, `Papers.arxiv_2407_18665.IsUniformLBP`:
  circular bit-transition count and uniform LBP pattern predicate (at most $2$ transitions).
* `Papers.arxiv_2407_18665.encodeBits`, `Papers.arxiv_2407_18665.alg1Step`,
  `Papers.arxiv_2407_18665.inverseLBP`, `Papers.arxiv_2407_18665.lbpBitsEquiv`: 8-bit binary
  encoding, top-down greedy subtraction inverse (`Algorithm 1`), and explicit equivalence
  $(\mathrm{Fin}\,8 \to \mathrm{Fin}\,2) \simeq \mathrm{Fin}\,256$.
* `Papers.arxiv_2407_18665.dyadicBin`,
  `Papers.arxiv_2407_18665.dyadicBin_eq_iff_top_bits_eq`,
  `Papers.arxiv_2407_18665.dyadicBin_le_sixteen_invariant_low_bits`: dyadic histogram bin
  indexing for $m = 2^k$ equal subintervals and invariance under the $8 - k$ least significant
  bits.

## Source correspondence

Corresponds to `latex3.tex` (`arXiv:2407.18665v1`):
- Section 1 (`\section{Introduction}`, line 90): `circularTransitions`, `IsUniformLBP`,
  `isUniformLBP_example`, `not_isUniformLBP_example`.
- Section 2 (`\section{LBP}\label{Sec2}`, equations `\eqref{s}`, `\eqref{lbp}`, Figure `\ref{im11}`,
  lines 115–151): `thresholdBit`, `lbpOffsets`, `lbpCode`, `lbpPatch3x3`,
  `lbpPatch3x3_example_53`.
- Subsection 2.1 (`\subsection{Inverse of $lbp$}`, `Algorithm \ref{alg1}`, lines 153–176):
  `encodeBits`, `alg1Step`, `inverseLBP`, `encodeBits_inverseLBP`, `inverseLBP_encodeBits`,
  `lbpBitsEquiv`, `inverseLBP_zero`, `inverseLBP_max`, `inverseLBP_seven_eq_one_iff`,
  `inverseLBP_six_eq_one_iff_of_lt`, `inverseLBP_six_eq_one_iff_of_le`.
- Subsection 2.2 (`\subsection{Histogram and its restriction}\label{Sec31}`, Figure `\ref{fig1}`,
  lines 178–191): `dyadicBin`, `dyadicBin_eq_sum_top_bits`, `dyadicBin_eq_iff_top_bits_eq`,
  `dyadicBin_le_sixteen_invariant_low_bits`.
-/

@[expose] public section

namespace Papers.arxiv_2407_18665

/-! ### 1. Threshold Function and 8-Bit LBP Encoding -/

section LBPDef

/-- Binary threshold indicator $S(p, c) \in \{0, 1\}$, returning `1` when `gc ≤ gp` and `0` when
`gp < gc`. -/
def thresholdBit {α : Type*} [LinearOrder α] (gp gc : α) : Fin 2 :=
  if gc ≤ gp then 1 else 0

/-- Definitional expansion of `thresholdBit`. -/
theorem thresholdBit_def {α : Type*} [LinearOrder α] (gp gc : α) :
    thresholdBit gp gc = if gc ≤ gp then 1 else 0 := rfl

@[simp, grind =]
theorem thresholdBit_of_le {α : Type*} [LinearOrder α] {gp gc : α} (h : gc ≤ gp) :
    thresholdBit gp gc = 1 := by
  simp [thresholdBit_def, h]

@[simp, grind =]
theorem thresholdBit_of_lt {α : Type*} [LinearOrder α] {gp gc : α} (h : gp < gc) :
    thresholdBit gp gc = 0 := by
  simp [thresholdBit_def, not_le.mpr h]

/-- Sum of `2 ^ i.val * (a i).val` over `i : Fin 8` is strictly less than `256`. -/
theorem sum_two_pow_mul_bit_lt (a : Fin 8 → Fin 2) :
    ∑ i : Fin 8, 2 ^ (i : ℕ) * (a i : ℕ) < 256 := by
  calc
    ∑ i : Fin 8, 2 ^ (i : ℕ) * (a i : ℕ)
        ≤ ∑ i : Fin 8, 2 ^ (i : ℕ) * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (a i).2)
    _ < 256 := by decide

/-- Encode an 8-bit binary vector `a : Fin 8 → Fin 2` as an integer in `Fin 256` via
$\sum_{i=0}^{7} 2^i a_i$. -/
def encodeBits (a : Fin 8 → Fin 2) : Fin 256 :=
  ⟨∑ i : Fin 8, 2 ^ (i : ℕ) * (a i : ℕ), sum_two_pow_mul_bit_lt a⟩

/-- Definitional expansion of `encodeBits`. -/
theorem encodeBits_def (a : Fin 8 → Fin 2) :
    (encodeBits a : ℕ) = ∑ i : Fin 8, 2 ^ (i : ℕ) * (a i : ℕ) := rfl

/-- Standard clockwise row-column offsets `(Δrow, Δcol)` of the 8 neighbors around the center
pixel `(1, 1)` of a $3 \times 3$ image block, starting from the top-left neighbor `(-1, -1)`. -/
def lbpOffsets : Fin 8 → ℤ × ℤ
  | 0 => (-1, -1)
  | 1 => (-1, 0)
  | 2 => (-1, 1)
  | 3 => (0, 1)
  | 4 => (1, 1)
  | 5 => (1, 0)
  | 6 => (1, -1)
  | 7 => (0, -1)

/-- 8-bit Local Binary Pattern code $\mathrm{lbp}(c) = \sum_{i=0}^{7} 2^i S(p_{i+1}, c) \in
\mathrm{Fin}\,256$ computed from a center pixel value `center` and its 8 clockwise neighbor values
`neighbors`. -/
def lbpCode {α : Type*} [LinearOrder α] (center : α) (neighbors : Fin 8 → α) : Fin 256 :=
  encodeBits fun i ↦ thresholdBit (neighbors i) center

/-- Definitional expansion of `lbpCode`. -/
theorem lbpCode_def {α : Type*} [LinearOrder α] (center : α) (neighbors : Fin 8 → α) :
    (lbpCode center neighbors : ℕ) =
      ∑ i : Fin 8, 2 ^ (i : ℕ) * (thresholdBit (neighbors i) center : ℕ) := rfl

/-- Extract the 8 clockwise neighbors of the center `(1, 1)` of a $3 \times 3$ pixel matrix. -/
def patchNeighbors {α : Type*} (patch : Matrix (Fin 3) (Fin 3) α) : Fin 8 → α
  | 0 => patch 0 0
  | 1 => patch 0 1
  | 2 => patch 0 2
  | 3 => patch 1 2
  | 4 => patch 2 2
  | 5 => patch 2 1
  | 6 => patch 2 0
  | 7 => patch 1 0

/-- 8-bit Local Binary Pattern code of the center pixel `(1, 1)` of a $3 \times 3$ pixel block. -/
def lbpPatch3x3 {α : Type*} [LinearOrder α] (patch : Matrix (Fin 3) (Fin 3) α) : Fin 256 :=
  lbpCode (patch 1 1) (patchNeighbors patch)

/-- Concrete $3 \times 3$ pixel patch `[[7, 1, 12], [2, 5, 0], [3, 5, 15]]` produces LBP code
`53` (`1 + 4 + 16 + 32 = 53`). -/
theorem lbpPatch3x3_example_53 :
    lbpPatch3x3
      (Matrix.of fun i j : Fin 3 ↦
        (![![(7 : ℕ), 1, 12], ![2, 5, 0], ![3, 5, 15]] i j)) = ⟨53, by decide⟩ := by
  decide

end LBPDef

/-! ### 2. Uniform LBP Patterns -/

section UniformPatterns

/-- Number of circular bit transitions (`0 → 1` or `1 → 0`) around an 8-bit cyclic binary
pattern `a : Fin 8 → Fin 2`. -/
def circularTransitions (a : Fin 8 → Fin 2) : ℕ :=
  ∑ i : Fin 8, if a i = a (i + 1) then 0 else 1

/-- An 8-bit binary pattern is uniform if it has at most two circular transitions between `0` and
`1`. -/
def IsUniformLBP (a : Fin 8 → Fin 2) : Prop :=
  circularTransitions a ≤ 2

/-- Definitional characterization of `IsUniformLBP`. -/
theorem isUniformLBP_iff (a : Fin 8 → Fin 2) :
    IsUniformLBP a ↔ circularTransitions a ≤ 2 := Iff.rfl

/-- The 8-bit binary pattern `00011110` has 2 circular transitions and is uniform. -/
theorem isUniformLBP_example :
    IsUniformLBP ![0, 0, 0, 1, 1, 1, 1, 0] := by
  rw [isUniformLBP_iff]
  decide

/-- The 8-bit binary pattern `01011100` has 4 circular transitions and is not uniform. -/
theorem not_isUniformLBP_example :
    ¬ IsUniformLBP ![0, 1, 0, 1, 1, 1, 0, 0] := by
  rw [isUniformLBP_iff]
  decide

end UniformPatterns

/-! ### 3. Greedy Top-Down Inverse Algorithm (`lbp⁻¹`) -/

section InverseLBP

/-- Single step of the top-down greedy subtraction loop (`Algorithm 1`) at bit index `k`: if
`2 ^ k ≤ r`, emit bit `1` and subtract `2 ^ k`; otherwise emit bit `0` and leave `r` unchanged. -/
def alg1Step (r k : ℕ) : Fin 2 × ℕ :=
  if 2 ^ k ≤ r then (1, r - 2 ^ k) else (0, r)

/-- Exact remainder decomposition `r % (2 * d) = d * ((r / d) % 2) + r % d` for any `r, d : ℕ`. -/
private lemma mod_two_mul_eq (r d : ℕ) :
    r % (2 * d) = d * ((r / d) % 2) + r % d := by
  have h1 : 2 * (r / d / 2) + (r / d) % 2 = r / d := Nat.div_add_mod (r / d) 2
  have h2 : d * (r / d) + r % d = r := Nat.div_add_mod r d
  have h3 : 2 * d * (r / (2 * d)) + r % (2 * d) = r := Nat.div_add_mod r (2 * d)
  rw [Nat.div_div_eq_div_mul, mul_comm d 2] at h1
  generalize r / (2 * d) = q at h1 h3
  generalize (r / d) % 2 = b at h1
  generalize r % d = rem at h2
  generalize r % (2 * d) = rem2 at h3
  have hrel : 2 * d * q + rem2 = 2 * d * q + (d * b + rem) := by
    calc
      2 * d * q + rem2 = r := h3
      _ = d * (r / d) + rem := h2.symm
      _ = d * (2 * q + b) + rem := by rw [← h1]
      _ = 2 * d * q + (d * b + rem) := by ring
  omega

/-- Action of `alg1Step` on `r₀ % 2 ^ (k + 1)` at bit `k`. -/
private lemma alg1Step_mod_two_pow (r₀ k : ℕ) :
    alg1Step (r₀ % 2 ^ (k + 1)) k =
      (⟨(r₀ / 2 ^ k) % 2, Nat.mod_lt _ (by decide)⟩, r₀ % 2 ^ k) := by
  dsimp only [alg1Step]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hdecomp : r₀ % 2 ^ (k + 1) = 2 ^ k * ((r₀ / 2 ^ k) % 2) + r₀ % 2 ^ k := by
    rw [hpow, mod_two_mul_eq]
  have hrem_lt : r₀ % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hb_cases : (r₀ / 2 ^ k) % 2 = 0 ∨ (r₀ / 2 ^ k) % 2 = 1 := by
    have hb2 : (r₀ / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  rcases hb_cases with hb0 | hb1
  · have hrem_eq : r₀ % 2 ^ (k + 1) = r₀ % 2 ^ k := by rw [hdecomp, hb0]; simp
    have hlt : ¬ 2 ^ k ≤ r₀ % 2 ^ (k + 1) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    refine Prod.ext ?_ hrem_eq
    ext
    exact hb0.symm
  · have hrem_eq : r₀ % 2 ^ (k + 1) = 2 ^ k + r₀ % 2 ^ k := by rw [hdecomp, hb1]; ring
    have hle : 2 ^ k ≤ r₀ % 2 ^ (k + 1) := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    refine Prod.ext ?_ (by omega)
    ext
    exact hb1.symm

/-- Exact state after `m` descending steps `k = 7, 6, ..., 8 - m` of `alg1Step` starting from
remainder `r₀ < 256` is `(r₀ / 2 ^ (8 - m), r₀ % 2 ^ (8 - m))`. -/
private lemma alg1_loop_invariant (r₀ : ℕ) (hr₀ : r₀ < 256) :
    ∀ m ≤ 8,
      (List.range m).foldl
        (fun (acc : (Fin 8 → Fin 2) × ℕ) step ↦
          let k := 7 - step
          let res := alg1Step acc.2 k
          (Function.update acc.1 ⟨k, by omega⟩ res.1, res.2))
        (fun _ ↦ 0, r₀) =
      (fun i : Fin 8 ↦
        if 8 - m ≤ (i : ℕ) then ⟨(r₀ / 2 ^ (i : ℕ)) % 2, Nat.mod_lt _ (by decide)⟩ else 0,
        r₀ % 2 ^ (8 - m))
  | 0, _ => by
      refine Prod.ext ?_ (by simp [Nat.mod_eq_of_lt hr₀])
      funext i
      have hi : ¬ (8 ≤ (i : ℕ)) := not_le.mpr i.2
      simp [hi]
  | m + 1, hm => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        alg1_loop_invariant r₀ hr₀ m (by omega)]
      dsimp only
      have hk : 7 - m = 8 - (m + 1) := by omega
      have hsucc : 8 - m = (7 - m) + 1 := by omega
      rw [hsucc, alg1Step_mod_two_pow]
      refine Prod.ext ?_ ?_
      · funext i
        dsimp only
        rw [Function.update_apply]
        by_cases hi : i = ⟨7 - m, by omega⟩
        · subst hi
          have hk_le : 8 - (m + 1) ≤ 7 - m := by omega
          simp only [↓reduceIte, hk_le]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
          have hne : (i : ℕ) ≠ 7 - m := fun h ↦ hi (Fin.ext h)
          by_cases hge : 8 - m ≤ (i : ℕ)
          · have hge' : 8 - (m + 1) ≤ (i : ℕ) := by omega
            rw [hsucc] at hge
            simp only [hge, hge', ↓reduceIte]
          · have hge' : ¬ (8 - (m + 1) ≤ (i : ℕ)) := by omega
            rw [hsucc] at hge
            simp only [hge, hge', ↓reduceIte]
      · dsimp only
        exact congrArg (r₀ % 2 ^ ·) hk

/-- Top-down greedy binary expansion `lbp⁻¹ : Fin 256 → (Fin 8 → Fin 2)` implemented via the
8-step subtraction loop from `i = 7` down to `i = 0`. -/
def inverseLBP (x : Fin 256) : Fin 8 → Fin 2 :=
  ((List.range 8).foldl
    (fun (acc : (Fin 8 → Fin 2) × ℕ) step ↦
      let k := 7 - step
      let res := alg1Step acc.2 k
      (Function.update acc.1 ⟨k, by omega⟩ res.1, res.2))
    (fun _ ↦ 0, x.1)).1

/-- Closed-form binary digit expression for `inverseLBP`: bit `i` of `inverseLBP x` equals
`(x.1 / 2 ^ i.1) % 2`. -/
theorem inverseLBP_apply_eq_div_mod (x : Fin 256) (i : Fin 8) :
    (inverseLBP x i : ℕ) = (x.1 / 2 ^ (i : ℕ)) % 2 := by
  have h := congrArg (fun p ↦ (p.1 i : ℕ)) (alg1_loop_invariant x.1 x.2 8 le_rfl)
  simpa [inverseLBP] using h

/-- Right-inverse property: `encodeBits (inverseLBP x) = x` for every `x : Fin 256`. -/
@[simp]
theorem encodeBits_inverseLBP (x : Fin 256) : encodeBits (inverseLBP x) = x := by
  ext
  rw [encodeBits_def]
  simp_rw [inverseLBP_apply_eq_div_mod]
  have hrec : ∀ m ≤ 8,
      ∑ i ∈ Finset.range m, 2 ^ i * ((x.1 / 2 ^ i) % 2) = x.1 % 2 ^ m := by
    intro m
    induction m with
    | zero => intro _; simp [Nat.mod_one]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), pow_succ', mod_two_mul_eq, add_comm]
  have h8 := hrec 8 le_rfl
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i * ((x.1 / 2 ^ i) % 2)) 8, h8]
  exact Nat.mod_eq_of_lt x.2

/-- Surjectivity of `encodeBits` onto `Fin 256`. -/
theorem surjective_encodeBits : Function.Surjective encodeBits :=
  fun x ↦ ⟨inverseLBP x, encodeBits_inverseLBP x⟩

/-- Bijectivity of `encodeBits` between 8-bit binary vectors and `Fin 256`. -/
theorem bijective_encodeBits : Function.Bijective encodeBits := by
  have hcard : Fintype.card (Fin 8 → Fin 2) = Fintype.card (Fin 256) := by simp
  exact (Fintype.bijective_iff_surjective_and_card encodeBits).mpr ⟨surjective_encodeBits, hcard⟩

/-- Left-inverse property: `inverseLBP (encodeBits a) = a` for every 8-bit vector `a`. -/
@[simp]
theorem inverseLBP_encodeBits (a : Fin 8 → Fin 2) : inverseLBP (encodeBits a) = a := by
  have h : encodeBits (inverseLBP (encodeBits a)) = encodeBits a :=
    encodeBits_inverseLBP (encodeBits a)
  exact bijective_encodeBits.1 h

/-- Explicit equivalence between 8-bit binary patterns `Fin 8 → Fin 2` and LBP codes in `Fin 256`
given by `encodeBits` and `inverseLBP`. -/
def lbpBitsEquiv : (Fin 8 → Fin 2) ≃ Fin 256 where
  toFun := encodeBits
  invFun := inverseLBP
  left_inv := inverseLBP_encodeBits
  right_inv := encodeBits_inverseLBP

@[simp]
theorem lbpBitsEquiv_apply (a : Fin 8 → Fin 2) : lbpBitsEquiv a = encodeBits a := rfl

@[simp]
theorem lbpBitsEquiv_symm_apply (x : Fin 256) : lbpBitsEquiv.symm x = inverseLBP x := rfl

/-- Boundary value at `0`: `inverseLBP 0` is the all-zeros 8-bit vector. -/
theorem inverseLBP_zero : inverseLBP 0 = fun _ ↦ 0 := by
  funext i
  ext
  simp [inverseLBP_apply_eq_div_mod]

/-- Boundary value at `255`: `inverseLBP 255` is the all-ones 8-bit vector. -/
theorem inverseLBP_max : inverseLBP ⟨255, by decide⟩ = fun _ ↦ 1 := by
  funext i
  have h255 : encodeBits (fun _ : Fin 8 ↦ (1 : Fin 2)) = ⟨255, by decide⟩ := by decide
  rw [← h255, inverseLBP_encodeBits]

/-- The eighth (most significant) bit `inverseLBP x 7` equals `1` if and only if `2 ^ 7 ≤ x.1`. -/
theorem inverseLBP_seven_eq_one_iff (x : Fin 256) :
    inverseLBP x 7 = 1 ↔ 2 ^ 7 ≤ x.1 := by
  have hx : x.1 < 256 := x.2
  rw [Fin.ext_iff, inverseLBP_apply_eq_div_mod]
  change (x.1 / 128) % 2 = 1 ↔ 128 ≤ x.1
  omega

/-- When `x.1 < 2 ^ 7`, the seventh bit `inverseLBP x 6` equals `1` if and only if `2 ^ 6 ≤ x.1`. -/
theorem inverseLBP_six_eq_one_iff_of_lt {x : Fin 256} (hx : x.1 < 2 ^ 7) :
    inverseLBP x 6 = 1 ↔ 2 ^ 6 ≤ x.1 := by
  rw [Fin.ext_iff, inverseLBP_apply_eq_div_mod]
  change (x.1 / 64) % 2 = 1 ↔ 64 ≤ x.1
  have hx128 : x.1 < 128 := hx
  omega

/-- When `2 ^ 7 ≤ x.1`, the seventh bit `inverseLBP x 6` equals `1` if and only if
`2 ^ 6 ≤ x.1 - 2 ^ 7`. -/
theorem inverseLBP_six_eq_one_iff_of_le {x : Fin 256} (hx : 2 ^ 7 ≤ x.1) :
    inverseLBP x 6 = 1 ↔ 2 ^ 6 ≤ x.1 - 2 ^ 7 := by
  have hx256 : x.1 < 256 := x.2
  rw [Fin.ext_iff, inverseLBP_apply_eq_div_mod]
  change (x.1 / 64) % 2 = 1 ↔ 64 ≤ x.1 - 128
  have hx128 : 128 ≤ x.1 := hx
  omega

end InverseLBP

/-! ### 4. Dyadic Histogram Subinterval Bit-Truncation Property -/

section DyadicHistogram

/-- Equal-width dyadic histogram bin index in `Fin (2 ^ k)` when `[0, 255]` is partitioned into
`m = 2 ^ k` subintervals of width `2 ^ (8 - k)` (`k ≤ 8`). -/
def dyadicBin (k : ℕ) (hk : k ≤ 8) (x : Fin 256) : Fin (2 ^ k) :=
  ⟨x.1 / 2 ^ (8 - k), by
    have hx : x.1 < 2 ^ (8 - k) * 2 ^ k := by
      rw [← pow_add, show 8 - k + k = 8 by omega]
      exact x.2
    exact Nat.div_lt_of_lt_mul hx⟩

/-- Definitional expansion of `dyadicBin`. -/
theorem dyadicBin_def (k : ℕ) (hk : k ≤ 8) (x : Fin 256) :
    (dyadicBin k hk x : ℕ) = x.1 / 2 ^ (8 - k) := rfl

/-- The dyadic histogram bin index `dyadicBin k hk x` for `m = 2 ^ k` equal subintervals
(`k ≤ 8`) is determined solely by the `k` most significant bits of `inverseLBP x`. -/
theorem dyadicBin_eq_sum_top_bits {k : ℕ} (hk : k ≤ 8) (x : Fin 256) :
    (dyadicBin k hk x : ℕ) =
      ∑ j : Fin k,
        2 ^ (j : ℕ) * (inverseLBP x ⟨8 - k + (j : ℕ), by omega⟩ : ℕ) := by
  rw [dyadicBin_def]
  simp_rw [inverseLBP_apply_eq_div_mod]
  have hrec : ∀ m ≤ k,
      ∑ j ∈ Finset.range m, 2 ^ j * ((x.1 / 2 ^ (8 - k + j)) % 2) =
        (x.1 / 2 ^ (8 - k)) % 2 ^ m := by
    intro m
    induction m with
    | zero => intro _; simp [Nat.mod_one]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), pow_succ', mod_two_mul_eq,
        pow_add, ← Nat.div_div_eq_div_mul, add_comm]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ 2 ^ j * ((x.1 / 2 ^ (8 - k + j)) % 2)) k, hrec k le_rfl]
  exact (Nat.mod_eq_of_lt (dyadicBin k hk x).2).symm

/-- Two LBP codes `x, y : Fin 256` fall into the same dyadic histogram bin (`m = 2 ^ k`, `k ≤ 8`)
if and only if their `k` most significant bits (`i ≥ 8 - k`) coincide. -/
theorem dyadicBin_eq_iff_top_bits_eq {k : ℕ} (hk : k ≤ 8) (x y : Fin 256) :
    dyadicBin k hk x = dyadicBin k hk y ↔
      ∀ i : Fin 8, 8 - k ≤ (i : ℕ) → inverseLBP x i = inverseLBP y i := by
  constructor
  · intro hbin i hi
    have hval := congrArg (Fin.val : Fin (2 ^ k) → ℕ) hbin
    rw [dyadicBin_def, dyadicBin_def] at hval
    ext
    rw [inverseLBP_apply_eq_div_mod, inverseLBP_apply_eq_div_mod]
    have hpow : 2 ^ (i : ℕ) = 2 ^ (8 - k) * 2 ^ ((i : ℕ) - (8 - k)) := by
      rw [← pow_add, Nat.add_sub_of_le hi]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hval]
  · intro hbits
    ext
    rw [dyadicBin_eq_sum_top_bits hk, dyadicBin_eq_sum_top_bits hk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbits ⟨8 - k + (j : ℕ), by omega⟩ (by simp)]

/-- When `m = 2 ^ k ≤ 16` (`k ≤ 4`), the dyadic histogram bin of `encodeBits a` depends only on
bits `4, 5, 6, 7` and is completely invariant under arbitrary modifications to the first four bits
`0, 1, 2, 3`. -/
theorem dyadicBin_le_sixteen_invariant_low_bits {k : ℕ} (hk : k ≤ 4) (a b : Fin 8 → Fin 2)
    (htop : ∀ i : Fin 8, 4 ≤ (i : ℕ) → a i = b i) :
    dyadicBin k (by omega) (encodeBits a) = dyadicBin k (by omega) (encodeBits b) := by
  rw [dyadicBin_eq_iff_top_bits_eq (by omega)]
  intro i hi
  rw [inverseLBP_encodeBits, inverseLBP_encodeBits]
  exact htop i (by omega)

end DyadicHistogram

end Papers.arxiv_2407_18665
