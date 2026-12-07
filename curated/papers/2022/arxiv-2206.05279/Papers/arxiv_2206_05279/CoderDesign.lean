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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2206_05279.Defs

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulative Interval Partitions, Original rANS, and ANS-AI Tables (`arXiv:2206.05279v1`)

Formalization of the cumulative interval partitions, original rANS single-step encoder/decoder,
and ANS-AI precomputed lookup table invariants from Section 3.2 and Appendix A of Ning Kang,
Shanzhao Qiu, Shifeng Zhang, Zhenguo Li, and Shutao Xia, *PILC: Practical Image Lossless
Compression with an End-to-end GPU Oriented Neural Framework* (`arXiv:2206.05279v1`):

1. **Cumulative interval partitions and binary search symbol lookup (Section 3.2)**:
   For any quantized symbol weight function $P : \mathrm{Fin}\, X \to \mathbb{N}$ with
   $\sum_{x} P_x = 2^M$, the intervals $[C_x, C_x + P_x)$ form a pairwise disjoint partition of
   $[0, 2^M)$ (`disjoint_Ico_cdf`, `biUnion_Ico_cdf_eq_Iio_sum`), uniquely determining the symbol
   `ransSymbolLookup` for every slot $s < 2^M$ (`existsUnique_cdf_le_and_lt`).
2. **Original rANS single-step encoding and decoding (Appendix A, Equations (12)–(13))**:
   Formalization of `ransEncode` ($S \mapsto 2^M \lfloor S / P_x \rfloor + C_x + S \bmod P_x$) and
   `ransDecodeState` ($S' \mapsto P_x \lfloor S' / 2^M \rfloor + S' \bmod 2^M - C_x$), proving exact
   symbol recovery from $S' \bmod 2^M$ and two-sided round-trip invertibility
   (`ransDecodeState_ransEncode`, `ransEncode_ransDecodeState`).
3. **ANS-AI lookup tables $\delta$ and $\phi$, Equation (11), and Equation (17)**:
   Formalization of the unique scaling exponent $k = M - \lfloor \log_2 P_x \rfloor$ with
   $P_x 2^k \in [2^M, 2^{M+1})$ (`ansAiShiftExp`), the offset table $\delta = k \cdot 2^M -
   P_x \cdot 2^k$ (`ansAiDelta`, `ansAiDeltaNat`), and the merged post-addition table
   $\phi = 2^M - P_x + C_x$ (`ansAiPhi`). Proof of the two-branch floor-quotient identity
   (, Equation (17)), the dyadic normalization invariant
   $S / 2^b \in [P_x, 2 P_x)$ (Section 3.2, Equation (11)), and the bit-count
   identity $b = \lfloor \log_2 (S / P_x) \rfloor$ (`ansAiBitCount_eq_log`).

## Main declarations

- `Papers.arxiv_2206_05279.disjoint_Ico_cdf`,
  `Papers.arxiv_2206_05279.biUnion_Ico_cdf_eq_Iio_sum`,
  `Papers.arxiv_2206_05279.existsUnique_cdf_le_and_lt`,
  `Papers.arxiv_2206_05279.ransSymbolLookup`.
- `Papers.arxiv_2206_05279.ransEncode`, `Papers.arxiv_2206_05279.ransDecodeState`,
  `Papers.arxiv_2206_05279.ransDecodeState_ransEncode`,
  `Papers.arxiv_2206_05279.ransEncode_ransDecodeState`.
- `Papers.arxiv_2206_05279.ansAiShiftExp`, `Papers.arxiv_2206_05279.ansAiDelta`,
  `Papers.arxiv_2206_05279.ansAiDeltaNat`, `Papers.arxiv_2206_05279.ansAiPhi`,
  `Papers.arxiv_2206_05279.ansAiDelta_add_ediv_eq_of_ge`,
  `Papers.arxiv_2206_05279.ansAiDelta_add_ediv_eq_sub_one_of_lt`,
  `Papers.arxiv_2206_05279.ansAiBitCount`, `Papers.arxiv_2206_05279.ansAiBitCount_eq_log`,
  `Papers.arxiv_2206_05279.ansAi_div_two_pow_mem_Ico`,
  `Papers.arxiv_2206_05279.ansAi_real_div_two_pow_mem_Ico`.

## Source correspondence

In `arxiv.tex`:
- Section 3.2 (line 420): `disjoint_Ico_cdf`, `biUnion_Ico_cdf_eq_Iio_sum`,
  `existsUnique_cdf_le_and_lt`, `ransSymbolLookup`.
- Appendix A (, , lines
  1063–1068): `ransEncode`, `ransDecodeState`, `ransEncode_mod_two_pow`, `ransEncode_div_two_pow`,
  `ransDecodeState_ransEncode`, `ransEncode_ransDecodeState`.
- Appendix A.2 (, Equation (17), lines 1125–1139): `ansAiShiftExp`,
  `ansAiDelta`, `ansAiDeltaNat`, `ansAiDelta_add_ediv_eq_of_ge`,
  `ansAiDelta_add_ediv_eq_sub_one_of_lt`, `ansAiDelta_add_ediv_eq_ite`,
  `ansAiDeltaNat_add_div_eq_of_ge`, `ansAiDeltaNat_add_div_eq_sub_one_of_lt`.
- Section 3.2 (Equation (11), lines 460–465): `ansAiPhi`, `ansAiBitCount`,
  `ansAi_div_two_pow_mem_Ico`, `ansAi_real_div_two_pow_mem_Ico`, `ansAiBitCount_eq_log`,
  `ansAiBitCount_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_05279

open scoped BigOperators
open Finset

/-! ### Section 3.2: Cumulative Interval Partition and Binary Search Lookup -/

/-- Distinct symbols `x ≠ y` have disjoint cumulative intervals `[cdf P x, cdf P x + P x)` and
`[cdf P y, cdf P y + P y)`. -/
theorem disjoint_Ico_cdf {X : ℕ} (P : Fin X → ℕ) {x y : Fin X} (hxy : x ≠ y) :
    Disjoint (Finset.Ico (cdf P x) (cdf P x + P x))
      (Finset.Ico (cdf P y) (cdf P y + P y)) := by
  rw [Finset.disjoint_left]
  intro s hsx hsy
  rw [Finset.mem_Ico] at hsx hsy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hle := cdf_add_le_cdf_of_lt P hlt
    omega
  · exact hxy rfl
  · have hle := cdf_add_le_cdf_of_lt P hgt
    omega

/-- The symbol intervals `[cdf P x, cdf P x + P x)` partition `[0, ∑ i, P i)`. -/
theorem biUnion_Ico_cdf_eq_Iio_sum {X : ℕ} (P : Fin X → ℕ) :
    univ.biUnion (fun x : Fin X ↦ Finset.Ico (cdf P x) (cdf P x + P x)) =
      Finset.Iio (∑ i : Fin X, P i) := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    rw [Finset.mem_biUnion] at hs
    rcases hs with ⟨x, _, hsx⟩
    rw [Finset.mem_Ico] at hsx
    rw [Finset.mem_Iio]
    have hle := cdf_add_le_sum P x
    omega
  · rw [Nat.card_Iio, Finset.card_biUnion]
    · simp_rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      exact le_rfl
    · intro x _ y _ hxy
      exact disjoint_Ico_cdf P hxy

/-- For any slot `s < ∑ i, P i`, there exists a unique symbol `x : Fin X` such that
`cdf P x ≤ s ∧ s < cdf P x + P x`. -/
theorem existsUnique_cdf_le_and_lt_of_lt_sum {X : ℕ} (P : Fin X → ℕ) {s : ℕ}
    (hs : s < ∑ i : Fin X, P i) :
    ∃! x : Fin X, cdf P x ≤ s ∧ s < cdf P x + P x := by
  have hmem : s ∈ univ.biUnion (fun x : Fin X ↦ Finset.Ico (cdf P x) (cdf P x + P x)) := by
    rw [biUnion_Ico_cdf_eq_Iio_sum, Finset.mem_Iio]
    exact hs
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨x, _, hx⟩
  rw [Finset.mem_Ico] at hx
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  by_contra hne
  have hdisj := Finset.disjoint_left.mp (disjoint_Ico_cdf P hne)
  exact hdisj (Finset.mem_Ico.mpr hy) (Finset.mem_Ico.mpr hx)

/-- Binary-search symbol lookup theorem (, Step 1): when
`∑ i : Fin X, P i = 2 ^ M`, every slot `s < 2 ^ M` belongs to `[cdf P x, cdf P x + P x)` for a
unique symbol `x : Fin X`. -/
theorem existsUnique_cdf_le_and_lt {M X : ℕ} {P : Fin X → ℕ}
    (hsum : ∑ i : Fin X, P i = 2 ^ M) {s : ℕ} (hs : s < 2 ^ M) :
    ∃! x : Fin X, cdf P x ≤ s ∧ s < cdf P x + P x :=
  existsUnique_cdf_le_and_lt_of_lt_sum P (hsum.symm ▸ hs)

/-- The unique symbol `x : Fin X` whose cumulative interval `[cdf P x, cdf P x + P x)` contains
`s < 2 ^ M` when `∑ i, P i = 2 ^ M`. -/
noncomputable def ransSymbolLookup {M X : ℕ} (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (s : ℕ) (hs : s < 2 ^ M) : Fin X :=
  (existsUnique_cdf_le_and_lt hsum hs).choose

/-- Specification of `ransSymbolLookup`: the returned symbol `x` satisfies
`cdf P x ≤ s ∧ s < cdf P x + P x`. -/
theorem ransSymbolLookup_spec {M X : ℕ} (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (s : ℕ) (hs : s < 2 ^ M) :
    cdf P (ransSymbolLookup P hsum s hs) ≤ s ∧
      s < cdf P (ransSymbolLookup P hsum s hs) + P (ransSymbolLookup P hsum s hs) :=
  (existsUnique_cdf_le_and_lt hsum hs).choose_spec.1

/-- Uniqueness characterization of `ransSymbolLookup`: `ransSymbolLookup P hsum s hs = x` if and
only if `cdf P x ≤ s ∧ s < cdf P x + P x`. -/
theorem ransSymbolLookup_eq_iff {M X : ℕ} (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (s : ℕ) (hs : s < 2 ^ M) (x : Fin X) :
    ransSymbolLookup P hsum s hs = x ↔ cdf P x ≤ s ∧ s < cdf P x + P x := by
  constructor
  · rintro rfl
    exact ransSymbolLookup_spec P hsum s hs
  · intro hx
    exact ((existsUnique_cdf_le_and_lt hsum hs).choose_spec.2 x hx).symm

/-! ### Appendix A: Original rANS Encoding and Decoding (Equations (12)–(13)) -/

/-- Original rANS single-symbol encoding step (, Equation (12)):
$$S \mapsto 2^M \lfloor S / P_x \rfloor + C_x + (S \bmod P_x).$$ -/
def ransEncode {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S : ℕ) : ℕ :=
  2 ^ M * (S / P x) + cdf P x + S % P x

/-- Definitional unfolding of `ransEncode`. -/
lemma ransEncode_def {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S : ℕ) :
    ransEncode M P x S = 2 ^ M * (S / P x) + cdf P x + S % P x := by
  unfold ransEncode
  rfl

/-- Pointwise evaluation of `ransEncode`. -/
@[simp, grind =]
lemma ransEncode_apply {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S : ℕ) :
    ransEncode M P x S = 2 ^ M * (S / P x) + cdf P x + S % P x := by
  unfold ransEncode
  rfl

/-- Original rANS state decoding step (, Equation (13)):
$$S' \mapsto P_x \lfloor S' / 2^M \rfloor + (S' \bmod 2^M) - C_x.$$ -/
def ransDecodeState {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S' : ℕ) : ℕ :=
  P x * (S' / 2 ^ M) + S' % 2 ^ M - cdf P x

/-- Definitional unfolding of `ransDecodeState`. -/
lemma ransDecodeState_def {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S' : ℕ) :
    ransDecodeState M P x S' = P x * (S' / 2 ^ M) + S' % 2 ^ M - cdf P x := by
  unfold ransDecodeState
  rfl

/-- Pointwise evaluation of `ransDecodeState`. -/
@[simp, grind =]
lemma ransDecodeState_apply {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S' : ℕ) :
    ransDecodeState M P x S' = P x * (S' / 2 ^ M) + S' % 2 ^ M - cdf P x := by
  unfold ransDecodeState
  rfl

/-- When `1 ≤ P x` and `cdf P x + P x ≤ 2 ^ M`, the residue `ransEncode M P x S % 2 ^ M` equals
`cdf P x + S % P x`. -/
theorem ransEncode_mod_two_pow {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S : ℕ)
    (hPx : 1 ≤ P x) (hcdf : cdf P x + P x ≤ 2 ^ M) :
    ransEncode M P x S % 2 ^ M = cdf P x + S % P x := by
  have hlt : cdf P x + S % P x < 2 ^ M := by
    have hmod : S % P x < P x := Nat.mod_lt S (by omega)
    omega
  rw [ransEncode_def, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- When `1 ≤ P x` and `cdf P x + P x ≤ 2 ^ M`, the encoded residue `ransEncode M P x S % 2 ^ M`
falls strictly inside the symbol interval `[cdf P x, cdf P x + P x)`. -/
theorem ransEncode_mod_mem_Ico_cdf {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S : ℕ)
    (hPx : 1 ≤ P x) (hcdf : cdf P x + P x ≤ 2 ^ M) :
    cdf P x ≤ ransEncode M P x S % 2 ^ M ∧ ransEncode M P x S % 2 ^ M < cdf P x + P x := by
  rw [ransEncode_mod_two_pow M P x S hPx hcdf]
  have hmod : S % P x < P x := Nat.mod_lt S (by omega)
  omega

/-- Binary search on `ransEncode M P x S % 2 ^ M` uniquely recovers the encoded symbol `x`. -/
theorem ransSymbolLookup_ransEncode_mod {M X : ℕ} (P : Fin X → ℕ)
    (hP : ∀ i, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M) (x : Fin X) (S : ℕ) :
    ransSymbolLookup P hsum (ransEncode M P x S % 2 ^ M)
      (Nat.mod_lt _ (Nat.two_pow_pos M)) = x := by
  rw [ransSymbolLookup_eq_iff]
  exact ransEncode_mod_mem_Ico_cdf M P x S (hP x) (cdf_add_le_two_pow hsum x)

/-- When `1 ≤ P x` and `cdf P x + P x ≤ 2 ^ M`, the quotient `ransEncode M P x S / 2 ^ M` equals
`S / P x`. -/
theorem ransEncode_div_two_pow {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S : ℕ)
    (hPx : 1 ≤ P x) (hcdf : cdf P x + P x ≤ 2 ^ M) :
    ransEncode M P x S / 2 ^ M = S / P x := by
  have hlt : cdf P x + S % P x < 2 ^ M := by
    have hmod : S % P x < P x := Nat.mod_lt S (by omega)
    omega
  rw [ransEncode_def, Nat.add_assoc, Nat.mul_add_div (Nat.two_pow_pos M),
    Nat.div_eq_zero_iff.mpr (Or.inr hlt), Nat.add_zero]

/-- Exact round-trip invertibility of original rANS: decoding `ransEncode M P x S` recovers `S`. -/
theorem ransDecodeState_ransEncode {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S : ℕ)
    (hPx : 1 ≤ P x) (hcdf : cdf P x + P x ≤ 2 ^ M) :
    ransDecodeState M P x (ransEncode M P x S) = S := by
  rw [ransDecodeState_def, ransEncode_div_two_pow M P x S hPx hcdf,
    ransEncode_mod_two_pow M P x S hPx hcdf]
  have hdiv := Nat.div_add_mod S (P x)
  omega

/-- Converse round-trip invertibility of original rANS: for any encoded state `S'` whose residue
`S' % 2 ^ M` lies in `[cdf P x, cdf P x + P x)`, re-encoding `ransDecodeState M P x S'` with `x`
recovers `S'`. -/
theorem ransEncode_ransDecodeState {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S' : ℕ)
    (hlo : cdf P x ≤ S' % 2 ^ M) (hhi : S' % 2 ^ M < cdf P x + P x) :
    ransEncode M P x (ransDecodeState M P x S') = S' := by
  rw [ransDecodeState_def, ransEncode_def]
  have hPx : 1 ≤ P x := by omega
  have hrem_lt : S' % 2 ^ M - cdf P x < P x := by omega
  have hdiv : (P x * (S' / 2 ^ M) + S' % 2 ^ M - cdf P x) / P x = S' / 2 ^ M := by
    have heq : P x * (S' / 2 ^ M) + S' % 2 ^ M - cdf P x =
        P x * (S' / 2 ^ M) + (S' % 2 ^ M - cdf P x) := by omega
    rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt), Nat.add_zero]
  have hmod :
      (P x * (S' / 2 ^ M) + S' % 2 ^ M - cdf P x) % P x = S' % 2 ^ M - cdf P x := by
    have heq : P x * (S' / 2 ^ M) + S' % 2 ^ M - cdf P x =
        P x * (S' / 2 ^ M) + (S' % 2 ^ M - cdf P x) := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rw [hdiv, hmod]
  have hS' := Nat.div_add_mod S' (2 ^ M)
  omega

/-- State-growth bounds for original rANS encoding: for `1 ≤ P x` and
`cdf P x + P x ≤ 2 ^ M`, the encoded state satisfies
`(2 ^ M / P x) * S - 2 ^ M < ransEncode M P x S` and
`ransEncode M P x S < (2 ^ M / P x) * S + 2 ^ M`. -/
theorem ransEncode_real_bounds {X : ℕ} (M : ℕ) (P : Fin X → ℕ) (x : Fin X) (S : ℕ)
    (hPx : 1 ≤ P x) (hcdf : cdf P x + P x ≤ 2 ^ M) :
    (2 : ℝ) ^ M / (P x : ℝ) * (S : ℝ) - (2 : ℝ) ^ M < (ransEncode M P x S : ℝ) ∧
      (ransEncode M P x S : ℝ) < (2 : ℝ) ^ M / (P x : ℝ) * (S : ℝ) + (2 : ℝ) ^ M := by
  have hPx_pos : (0 : ℝ) < (P x : ℝ) := by exact_mod_cast hPx
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hdiv_mod : (P x : ℝ) * ((S / P x : ℕ) : ℝ) + ((S % P x : ℕ) : ℝ) = (S : ℝ) := by
    exact_mod_cast Nat.div_add_mod S (P x)
  have hrem_nn : (0 : ℝ) ≤ ((S % P x : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrem_lt : ((S % P x : ℕ) : ℝ) < (P x : ℝ) := by
    exact_mod_cast Nat.mod_lt S (by omega)
  have hcdf_nn : (0 : ℝ) ≤ (cdf P x : ℝ) := Nat.cast_nonneg _
  have hcdf_rem : (cdf P x : ℝ) + ((S % P x : ℕ) : ℝ) < (2 : ℝ) ^ M := by
    have : cdf P x + S % P x < 2 ^ M := by
      have := Nat.mod_lt S (by omega : 0 < P x)
      omega
    exact_mod_cast this
  have henc : (ransEncode M P x S : ℝ) =
      (2 : ℝ) ^ M * ((S / P x : ℕ) : ℝ) + (cdf P x : ℝ) + ((S % P x : ℕ) : ℝ) := by
    rw [ransEncode_def]
    push_cast
    rfl
  have hratio : (2 : ℝ) ^ M / (P x : ℝ) * (S : ℝ) =
      (2 : ℝ) ^ M * ((S / P x : ℕ) : ℝ) + (2 : ℝ) ^ M * (((S % P x : ℕ) : ℝ) / (P x : ℝ)) := by
    rw [← hdiv_mod]
    field_simp [hPx_pos.ne']
  have hfrac_lt : (2 : ℝ) ^ M * (((S % P x : ℕ) : ℝ) / (P x : ℝ)) < (2 : ℝ) ^ M := by
    have : ((S % P x : ℕ) : ℝ) / (P x : ℝ) < 1 := (div_lt_one hPx_pos).mpr hrem_lt
    nlinarith
  have hfrac_nn : 0 ≤ (2 : ℝ) ^ M * (((S % P x : ℕ) : ℝ) / (P x : ℝ)) := by positivity
  constructor <;> linarith

/-! ### Section 3.2 & Appendix A.2: ANS-AI Tables $\delta$ and $\phi$, Eqs. (11) & (17) -/

/-- The unique dyadic shift exponent $k = M - \lfloor \log_2 P_x \rfloor$ scaling $P_x \in [1, 2^M]$
into $[2^M, 2^{M+1})$ (, line 1125). -/
def ansAiShiftExp (M Px : ℕ) : ℕ :=
  M - Nat.log 2 Px

/-- Definitional unfolding of `ansAiShiftExp`. -/
lemma ansAiShiftExp_def (M Px : ℕ) : ansAiShiftExp M Px = M - Nat.log 2 Px := by
  unfold ansAiShiftExp
  rfl

/-- Pointwise evaluation of `ansAiShiftExp`. -/
@[simp, grind =]
lemma ansAiShiftExp_apply (M Px : ℕ) : ansAiShiftExp M Px = M - Nat.log 2 Px := by
  unfold ansAiShiftExp
  rfl

/-- When `1 ≤ Px` and `Px ≤ 2 ^ M`, the exponent `k = ansAiShiftExp M Px` satisfies
`2 ^ M ≤ Px * 2 ^ k ∧ Px * 2 ^ k < 2 ^ (M + 1)`. -/
theorem ansAiShiftExp_spec {M Px : ℕ} (hPx_pos : 1 ≤ Px) (hPx_le : Px ≤ 2 ^ M) :
    2 ^ M ≤ Px * 2 ^ ansAiShiftExp M Px ∧ Px * 2 ^ ansAiShiftExp M Px < 2 ^ (M + 1) := by
  rw [ansAiShiftExp_def]
  have hlog_le : Nat.log 2 Px ≤ M := by
    calc Nat.log 2 Px ≤ Nat.log 2 (2 ^ M) := Nat.log_mono_right hPx_le
      _ = M := Nat.log_pow (by decide) M
  have hlo : 2 ^ Nat.log 2 Px ≤ Px := Nat.pow_log_le_self 2 (by omega)
  have hhi : Px < 2 ^ (Nat.log 2 Px + 1) := Nat.lt_pow_succ_log_self (by decide) Px
  constructor
  · calc 2 ^ M = 2 ^ Nat.log 2 Px * 2 ^ (M - Nat.log 2 Px) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hlog_le]
      _ ≤ Px * 2 ^ (M - Nat.log 2 Px) := Nat.mul_le_mul_right _ hlo
  · calc Px * 2 ^ (M - Nat.log 2 Px)
        < 2 ^ (Nat.log 2 Px + 1) * 2 ^ (M - Nat.log 2 Px) :=
          Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
      _ = 2 ^ (M + 1) := by
          rw [← Nat.pow_add]
          congr 1
          omega

/-- Any `k : ℕ` satisfying `2 ^ M ≤ Px * 2 ^ k` and `Px * 2 ^ k < 2 ^ (M + 1)` with `1 ≤ Px`
satisfies `k ≤ M` and equals `ansAiShiftExp M Px`. -/
theorem eq_ansAiShiftExp_of_mem_Ico {M Px k : ℕ} (hlo : 2 ^ M ≤ Px * 2 ^ k)
    (hhi : Px * 2 ^ k < 2 ^ (M + 1)) :
    k = ansAiShiftExp M Px := by
  have hPx_pos : 1 ≤ Px := by
    by_contra h0
    have : Px = 0 := by omega
    subst this
    simp at hlo
  have hk_le : k ≤ M := by
    by_contra hgt
    have h1 : 2 ^ (M + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ k ≤ Px * 2 ^ k := Nat.le_mul_of_pos_left _ hPx_pos
    omega
  have hlog : Nat.log 2 Px = M - k := by
    apply (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr
    have hpow1 : 2 ^ M = 2 ^ (M - k) * 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hk_le]
    have hpow2 : 2 ^ (M + 1) = 2 ^ (M - k + 1) * 2 ^ k := by
      rw [← Nat.pow_add]
      congr 1
      omega
    constructor
    · exact Nat.le_of_mul_le_mul_right (hpow1 ▸ hlo) (Nat.two_pow_pos k)
    · exact Nat.lt_of_mul_lt_mul_right (hpow2 ▸ hhi)
  rw [ansAiShiftExp_def, hlog]
  omega

/-- Signed integer ANS-AI offset table entry (, line 1133):
$$\delta[d, x] = k \cdot 2^M - P_x \cdot 2^k.$$ -/
def ansAiDelta (M k Px : ℕ) : ℤ :=
  (k : ℤ) * (2 : ℤ) ^ M - (Px : ℤ) * (2 : ℤ) ^ k

/-- Definitional unfolding of `ansAiDelta`. -/
lemma ansAiDelta_def (M k Px : ℕ) :
    ansAiDelta M k Px = (k : ℤ) * (2 : ℤ) ^ M - (Px : ℤ) * (2 : ℤ) ^ k := by
  unfold ansAiDelta
  rfl

/-- Pointwise evaluation of `ansAiDelta`. -/
@[simp, grind =]
lemma ansAiDelta_apply (M k Px : ℕ) :
    ansAiDelta M k Px = (k : ℤ) * (2 : ℤ) ^ M - (Px : ℤ) * (2 : ℤ) ^ k := by
  unfold ansAiDelta
  rfl

/-- Natural-number ANS-AI offset table entry $\delta[d, x] = k \cdot 2^M - P_x \cdot 2^k$
(used when $k \ge 2$ so $P_x \cdot 2^k < 2^{M+1} \le k \cdot 2^M$). -/
def ansAiDeltaNat (M k Px : ℕ) : ℕ :=
  k * 2 ^ M - Px * 2 ^ k

/-- Definitional unfolding of `ansAiDeltaNat`. -/
lemma ansAiDeltaNat_def (M k Px : ℕ) :
    ansAiDeltaNat M k Px = k * 2 ^ M - Px * 2 ^ k := by
  unfold ansAiDeltaNat
  rfl

/-- Pointwise evaluation of `ansAiDeltaNat`. -/
@[simp, grind =]
lemma ansAiDeltaNat_apply (M k Px : ℕ) :
    ansAiDeltaNat M k Px = k * 2 ^ M - Px * 2 ^ k := by
  unfold ansAiDeltaNat
  rfl

/-- Merged post-addition table entry (, line 464):
$$\phi[d, x] = 2^M - P_x + C_x.$$ -/
def ansAiPhi (M Px Cx : ℕ) : ℕ :=
  2 ^ M - Px + Cx

/-- Definitional unfolding of `ansAiPhi`. -/
lemma ansAiPhi_def (M Px Cx : ℕ) : ansAiPhi M Px Cx = 2 ^ M - Px + Cx := by
  unfold ansAiPhi
  rfl

/-- Pointwise evaluation of `ansAiPhi`. -/
@[simp, grind =]
lemma ansAiPhi_apply (M Px Cx : ℕ) : ansAiPhi M Px Cx = 2 ^ M - Px + Cx := by
  unfold ansAiPhi
  rfl

/-- Equation (17), upper branch (, line 1128): if
$2^M \le P_x \cdot 2^k < 2^{M+1}$ and $S \in [P_x \cdot 2^k, 2^{M+1})$, then
$\lfloor (\delta[d, x] + S) / 2^M \rfloor = k$. -/
theorem ansAiDelta_add_ediv_eq_of_ge {M k Px S : ℕ}
    (hk_lo : 2 ^ M ≤ Px * 2 ^ k) (hS_lo : Px * 2 ^ k ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    (ansAiDelta M k Px + (S : ℤ)) / (2 : ℤ) ^ M = (k : ℤ) := by
  rw [ansAiDelta_def]
  have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
  have h1 : (2 : ℤ) ^ M ≤ (Px : ℤ) * (2 : ℤ) ^ k := by exact_mod_cast hk_lo
  have hS_lo' : (Px : ℤ) * (2 : ℤ) ^ k ≤ (S : ℤ) := by exact_mod_cast hS_lo
  have h2 : (S : ℤ) < 2 * (2 : ℤ) ^ M := by
    have : S < 2 ^ M * 2 := by simpa [Nat.pow_succ] using hS_hi
    linarith [show (S : ℤ) < (2 : ℤ) ^ M * 2 by exact_mod_cast this]
  have hrem_nonneg : 0 ≤ (S : ℤ) - (Px : ℤ) * (2 : ℤ) ^ k := by linarith
  have hrem_lt : (S : ℤ) - (Px : ℤ) * (2 : ℤ) ^ k < (2 : ℤ) ^ M := by linarith
  have hrew : (k : ℤ) * (2 : ℤ) ^ M - (Px : ℤ) * (2 : ℤ) ^ k + (S : ℤ) =
      ((S : ℤ) - (Px : ℤ) * (2 : ℤ) ^ k) + (k : ℤ) * (2 : ℤ) ^ M := by ring
  rw [hrew, Int.add_mul_ediv_right _ _ (ne_of_gt h2M_pos),
    Int.ediv_eq_zero_of_lt hrem_nonneg hrem_lt, zero_add]

/-- Equation (17), lower branch (, line 1129): if
$2^M \le P_x \cdot 2^k < 2^{M+1}$ and $S \in [2^M, P_x \cdot 2^k)$, then
$\lfloor (\delta[d, x] + S) / 2^M \rfloor = k - 1$. -/
theorem ansAiDelta_add_ediv_eq_sub_one_of_lt {M k Px S : ℕ}
    (hk_hi : Px * 2 ^ k < 2 ^ (M + 1)) (hS_lo : 2 ^ M ≤ S) (hS_hi : S < Px * 2 ^ k) :
    (ansAiDelta M k Px + (S : ℤ)) / (2 : ℤ) ^ M = (k : ℤ) - 1 := by
  rw [ansAiDelta_def]
  have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
  have h1 : (Px : ℤ) * (2 : ℤ) ^ k < 2 * (2 : ℤ) ^ M := by
    have : Px * 2 ^ k < 2 ^ M * 2 := by simpa [Nat.pow_succ] using hk_hi
    linarith [show (Px : ℤ) * (2 : ℤ) ^ k < (2 : ℤ) ^ M * 2 by exact_mod_cast this]
  have h2 : (2 : ℤ) ^ M ≤ (S : ℤ) := by exact_mod_cast hS_lo
  have h3 : (S : ℤ) < (Px : ℤ) * (2 : ℤ) ^ k := by exact_mod_cast hS_hi
  have hrem_nonneg : 0 ≤ (2 : ℤ) ^ M + (S : ℤ) - (Px : ℤ) * (2 : ℤ) ^ k := by linarith
  have hrem_lt : (2 : ℤ) ^ M + (S : ℤ) - (Px : ℤ) * (2 : ℤ) ^ k < (2 : ℤ) ^ M := by linarith
  have hrew : (k : ℤ) * (2 : ℤ) ^ M - (Px : ℤ) * (2 : ℤ) ^ k + (S : ℤ) =
      ((2 : ℤ) ^ M + (S : ℤ) - (Px : ℤ) * (2 : ℤ) ^ k) + ((k : ℤ) - 1) * (2 : ℤ) ^ M := by ring
  rw [hrew, Int.add_mul_ediv_right _ _ (ne_of_gt h2M_pos),
    Int.ediv_eq_zero_of_lt hrem_nonneg hrem_lt, zero_add]

/-- Combined Equation (17) (, lines 1126–1131): for all
$S \in [2^M, 2^{M+1})$, $\lfloor (\delta[d, x] + S) / 2^M \rfloor$ equals $k$ if
$P_x \cdot 2^k \le S$ and $k - 1$ if $S < P_x \cdot 2^k$. -/
theorem ansAiDelta_add_ediv_eq_ite {M k Px S : ℕ}
    (hk_lo : 2 ^ M ≤ Px * 2 ^ k) (hk_hi : Px * 2 ^ k < 2 ^ (M + 1))
    (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    (ansAiDelta M k Px + (S : ℤ)) / (2 : ℤ) ^ M =
      if Px * 2 ^ k ≤ S then (k : ℤ) else (k : ℤ) - 1 := by
  split_ifs with h
  · exact ansAiDelta_add_ediv_eq_of_ge hk_lo h hS_hi
  · exact ansAiDelta_add_ediv_eq_sub_one_of_lt hk_hi hS_lo (Nat.lt_of_not_le h)

/-- Natural-number version of Equation (17), upper branch: when
$2 \le k$ and $2^M \le P_x \cdot 2^k < 2^{M+1}$, $(ansAiDeltaNat M k Px + S) / 2^M = k$ for all
$S \in [P_x \cdot 2^k, 2^{M+1})$. -/
theorem ansAiDeltaNat_add_div_eq_of_ge {M k Px S : ℕ}
    (hk2 : 2 ≤ k) (hk_lo : 2 ^ M ≤ Px * 2 ^ k) (hk_hi : Px * 2 ^ k < 2 ^ (M + 1))
    (hS_lo : Px * 2 ^ k ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    (ansAiDeltaNat M k Px + S) / 2 ^ M = k := by
  have hle : Px * 2 ^ k ≤ k * 2 ^ M := by
    have : 2 * 2 ^ M ≤ k * 2 ^ M := Nat.mul_le_mul_right _ hk2
    rw [Nat.pow_succ] at hk_hi
    omega
  have hz := ansAiDelta_add_ediv_eq_of_ge hk_lo hS_lo hS_hi
  have hcast : (ansAiDelta M k Px + (S : ℤ)) = ((ansAiDeltaNat M k Px + S : ℕ) : ℤ) := by
    rw [ansAiDelta_def, ansAiDeltaNat_def, Nat.cast_add, Nat.cast_sub hle]
    push_cast
    rfl
  rw [hcast] at hz
  exact_mod_cast hz

/-- Natural-number version of Equation (17), lower branch: when
$2 \le k$ and $2^M \le P_x \cdot 2^k < 2^{M+1}$, $(ansAiDeltaNat M k Px + S) / 2^M = k - 1$ for
all $S \in [2^M, P_x \cdot 2^k)$. -/
theorem ansAiDeltaNat_add_div_eq_sub_one_of_lt {M k Px S : ℕ}
    (hk2 : 2 ≤ k) (hk_hi : Px * 2 ^ k < 2 ^ (M + 1))
    (hS_lo : 2 ^ M ≤ S) (hS_hi : S < Px * 2 ^ k) :
    (ansAiDeltaNat M k Px + S) / 2 ^ M = k - 1 := by
  have hle : Px * 2 ^ k ≤ k * 2 ^ M := by
    have : 2 * 2 ^ M ≤ k * 2 ^ M := Nat.mul_le_mul_right _ hk2
    rw [Nat.pow_succ] at hk_hi
    omega
  have hz := ansAiDelta_add_ediv_eq_sub_one_of_lt hk_hi hS_lo hS_hi
  have hcast : (ansAiDelta M k Px + (S : ℤ)) = ((ansAiDeltaNat M k Px + S : ℕ) : ℤ) := by
    rw [ansAiDelta_def, ansAiDeltaNat_def, Nat.cast_add, Nat.cast_sub hle]
    push_cast
    rfl
  rw [hcast] at hz
  have hk1 : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hk1] at hz
  exact_mod_cast hz

/-- Number of bits pushed by ANS-AI encoding (, Step 1, line 472):
$$b = \left\lfloor \frac{\delta[d, x] + S}{2^M} \right\rfloor.$$ -/
def ansAiBitCount (M Px S : ℕ) : ℕ :=
  ((ansAiDelta M (ansAiShiftExp M Px) Px + (S : ℤ)) / (2 : ℤ) ^ M).toNat

/-- Definitional unfolding of `ansAiBitCount`. -/
lemma ansAiBitCount_def (M Px S : ℕ) :
    ansAiBitCount M Px S =
      ((ansAiDelta M (ansAiShiftExp M Px) Px + (S : ℤ)) / (2 : ℤ) ^ M).toNat := by
  unfold ansAiBitCount
  rfl

/-- Pointwise evaluation of `ansAiBitCount`. -/
@[simp, grind =]
lemma ansAiBitCount_apply (M Px S : ℕ) :
    ansAiBitCount M Px S =
      ((ansAiDelta M (ansAiShiftExp M Px) Px + (S : ℤ)) / (2 : ℤ) ^ M).toNat := by
  unfold ansAiBitCount
  rfl

/-- When $2 \le k$ (in particular when $P_x \in [1, 2^{M-1})$), `ansAiBitCount M Px S` is given by
unsigned natural-number division `(ansAiDeltaNat M (ansAiShiftExp M Px) Px + S) / 2 ^ M`. -/
theorem ansAiBitCount_eq_ansAiDeltaNat_div {M Px S : ℕ}
    (hPx_pos : 1 ≤ Px) (hPx_hi : Px < 2 ^ (M - 1))
    (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    ansAiBitCount M Px S = (ansAiDeltaNat M (ansAiShiftExp M Px) Px + S) / 2 ^ M := by
  have hPx_le : Px ≤ 2 ^ M := by
    have : 2 ^ (M - 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.sub_le M 1)
    omega
  obtain ⟨hk_lo, hk_hi⟩ := ansAiShiftExp_spec hPx_pos hPx_le
  have hk2 : 2 ≤ ansAiShiftExp M Px := by
    by_contra hlt
    have hk_le1 : ansAiShiftExp M Px ≤ 1 := by omega
    have hpow : 2 ^ ansAiShiftExp M Px ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hk_le1
    have hM1 : 1 ≤ M := by
      by_contra h0
      have : M - 1 = 0 := by omega
      rw [this] at hPx_hi
      omega
    have hmul : Px * 2 ^ ansAiShiftExp M Px < 2 ^ M := by
      calc Px * 2 ^ ansAiShiftExp M Px ≤ Px * 2 := Nat.mul_le_mul_left _ hpow
        _ < 2 ^ (M - 1) * 2 := Nat.mul_lt_mul_of_pos_right hPx_hi (by decide)
        _ = 2 ^ M := by rw [← Nat.pow_add_one, Nat.sub_add_cancel hM1]
    omega
  rw [ansAiBitCount_def]
  by_cases hge : Px * 2 ^ ansAiShiftExp M Px ≤ S
  · rw [ansAiDelta_add_ediv_eq_of_ge hk_lo hge hS_hi,
      ansAiDeltaNat_add_div_eq_of_ge hk2 hk_lo hk_hi hge hS_hi]
    omega
  · have hlt : S < Px * 2 ^ ansAiShiftExp M Px := Nat.lt_of_not_le hge
    rw [ansAiDelta_add_ediv_eq_sub_one_of_lt hk_hi hS_lo hlt,
      ansAiDeltaNat_add_div_eq_sub_one_of_lt hk2 hk_hi hS_lo hlt]
    omega

/-- Fundamental dyadic scaling bounds for `b = ansAiBitCount M Px S`: when $1 \le P_x \le 2^M$ and
$S \in [2^M, 2^{M+1})$, we have $P_x \cdot 2^b \le S < (P_x \cdot 2) \cdot 2^b$. -/
theorem ansAi_mul_two_pow_bitCount_bounds {M Px S : ℕ}
    (hPx_pos : 1 ≤ Px) (hPx_le : Px ≤ 2 ^ M)
    (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    Px * 2 ^ ansAiBitCount M Px S ≤ S ∧ S < (Px * 2) * 2 ^ ansAiBitCount M Px S := by
  obtain ⟨hk_lo, hk_hi⟩ := ansAiShiftExp_spec hPx_pos hPx_le
  set k := ansAiShiftExp M Px
  rw [ansAiBitCount_def]
  by_cases hge : Px * 2 ^ k ≤ S
  · rw [ansAiDelta_add_ediv_eq_of_ge hk_lo hge hS_hi, Int.toNat_natCast]
    refine ⟨hge, ?_⟩
    calc S < 2 ^ (M + 1) := hS_hi
      _ = 2 ^ M * 2 := by rw [Nat.pow_succ]
      _ ≤ (Px * 2 ^ k) * 2 := Nat.mul_le_mul_right 2 hk_lo
      _ = (Px * 2) * 2 ^ k := by ring
  · have hlt : S < Px * 2 ^ k := Nat.lt_of_not_le hge
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hlt
      simp at hlt
      omega
    rw [ansAiDelta_add_ediv_eq_sub_one_of_lt hk_hi hS_lo hlt]
    have htoNat : ((k : ℤ) - 1).toNat = k - 1 := by omega
    rw [htoNat]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, Nat.pow_succ, Nat.mul_comm]
    constructor
    · have h1 : Px * 2 ^ (k - 1) * 2 < 2 ^ M * 2 := by
        calc Px * 2 ^ (k - 1) * 2 = Px * (2 * 2 ^ (k - 1)) := by ring
          _ = Px * 2 ^ k := by rw [← hpow]
          _ < 2 ^ (M + 1) := hk_hi
          _ = 2 ^ M * 2 := by rw [Nat.pow_succ]
      omega
    · calc S < Px * 2 ^ k := hlt
        _ = Px * (2 * 2 ^ (k - 1)) := by rw [hpow]
        _ = (Px * 2) * 2 ^ (k - 1) := by ring

/-- Equation (11) in natural-number division (Section 3.2, line 462): for any $S \in [2^M, 2^{M+1})$
and $1 \le P_x \le 2^M$, with $b = \lfloor (\delta[d, x] + S) / 2^M \rfloor$,
$$P_x \le \lfloor S / 2^b \rfloor < P_x \cdot 2.$$ -/
theorem ansAi_div_two_pow_mem_Ico {M Px S : ℕ}
    (hPx_pos : 1 ≤ Px) (hPx_le : Px ≤ 2 ^ M)
    (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    Px ≤ S / 2 ^ ansAiBitCount M Px S ∧ S / 2 ^ ansAiBitCount M Px S < Px * 2 := by
  obtain ⟨hlo, hhi⟩ := ansAi_mul_two_pow_bitCount_bounds hPx_pos hPx_le hS_lo hS_hi
  have hpow_pos : 0 < 2 ^ ansAiBitCount M Px S := Nat.two_pow_pos _
  exact ⟨(Nat.le_div_iff_mul_le hpow_pos).mpr hlo, (Nat.div_lt_iff_lt_mul hpow_pos).mpr hhi⟩

/-- Equation (11) in real division (Section 3.2, line 462): for any $S \in [2^M, 2^{M+1})$ and
$1 \le P_x \le 2^M$, with $b = \lfloor (\delta[d, x] + S) / 2^M \rfloor$,
$$P_x \le \frac{S}{2^b} < P_x \cdot 2.$$ -/
theorem ansAi_real_div_two_pow_mem_Ico {M Px S : ℕ}
    (hPx_pos : 1 ≤ Px) (hPx_le : Px ≤ 2 ^ M)
    (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    (Px : ℝ) ≤ (S : ℝ) / (2 : ℝ) ^ ansAiBitCount M Px S ∧
      (S : ℝ) / (2 : ℝ) ^ ansAiBitCount M Px S < (Px : ℝ) * 2 := by
  obtain ⟨hlo, hhi⟩ := ansAi_mul_two_pow_bitCount_bounds hPx_pos hPx_le hS_lo hS_hi
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ansAiBitCount M Px S := by positivity
  constructor
  · rw [le_div_iff₀ hpow_pos]
    exact_mod_cast hlo
  · rw [div_lt_iff₀ hpow_pos]
    exact_mod_cast hhi

/-- The ANS-AI bit count $b = \lfloor (\delta[d, x] + S) / 2^M \rfloor$ equals the binary logarithm
$\lfloor \log_2 (S / P_x) \rfloor = \mathrm{Nat.log}\, 2\, (S / P_x)$, which is the exact number of
`while S ≥ P_x * 2` loop iterations in Modified rANS. -/
theorem ansAiBitCount_eq_log {M Px S : ℕ}
    (hPx_pos : 1 ≤ Px) (hPx_le : Px ≤ 2 ^ M)
    (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    ansAiBitCount M Px S = Nat.log 2 (S / Px) := by
  obtain ⟨hlo, hhi⟩ := ansAi_mul_two_pow_bitCount_bounds hPx_pos hPx_le hS_lo hS_hi
  have hdiv_pos : S / Px ≠ 0 := by
    have : Px ≤ S := le_trans hPx_le hS_lo
    exact Nat.ne_of_gt (Nat.div_pos this hPx_pos)
  symm
  rw [Nat.log_eq_iff (Or.inr ⟨by decide, hdiv_pos⟩)]
  constructor
  · rw [Nat.le_div_iff_mul_le hPx_pos, Nat.mul_comm]
    exact hlo
  · rw [Nat.div_lt_iff_lt_mul hPx_pos]
    calc S < (Px * 2) * 2 ^ ansAiBitCount M Px S := hhi
      _ = 2 ^ (ansAiBitCount M Px S + 1) * Px := by
        rw [Nat.pow_succ]
        ring

/-- The ANS-AI bit count satisfies $b \le M$. -/
theorem ansAiBitCount_le {M Px S : ℕ}
    (hPx_pos : 1 ≤ Px) (hPx_le : Px ≤ 2 ^ M)
    (hS_lo : 2 ^ M ≤ S) (hS_hi : S < 2 ^ (M + 1)) :
    ansAiBitCount M Px S ≤ M := by
  obtain ⟨hlo, _⟩ := ansAi_mul_two_pow_bitCount_bounds hPx_pos hPx_le hS_lo hS_hi
  have h1 : 2 ^ ansAiBitCount M Px S ≤ Px * 2 ^ ansAiBitCount M Px S :=
    Nat.le_mul_of_pos_left _ hPx_pos
  have h2 : 2 ^ ansAiBitCount M Px S < 2 ^ (M + 1) := lt_of_le_of_lt (le_trans h1 hlo) hS_hi
  have h3 : ansAiBitCount M Px S < M + 1 := (Nat.pow_lt_pow_iff_right (by decide)).mp h2
  omega

end Papers.arxiv_2206_05279
