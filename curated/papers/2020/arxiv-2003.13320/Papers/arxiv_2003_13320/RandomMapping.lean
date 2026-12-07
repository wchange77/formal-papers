module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Niu, Yan Li, "Polar Coded Diversity on
   Block Fading Channels via Polar Spectrum", arXiv:2003.13320 (v1),
   https://arxiv.org/abs/2003.13320, DOI: https://doi.org/10.1109/TSP.2021.3094652. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2003_13320.ScDecodingBounds

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Random Mapping Performance Analysis and Combinatorics of Uniform Interleaving

This module formalizes Section V of Kai Niu and Yan Li, "Polar Coded Diversity on Block Fading
Channels via Polar Spectrum" (`arXiv:2003.13320v1`), under standard Lean axioms.

## Main declarations

* **Weight patterns and constraints**: `wordSupport`, `blockCardVec`, `weightPattern`,
  `blockWeightPattern`, `IsValidWeightPattern`, `validWeightPatterns`, `patternCoord`,
  `patternUpperBound`, `constrainedWeightPatterns`, support bounds
  `ceilDiv_le_sub_zero_of_isValidWeightPattern`, `sub_zero_le_min_of_isValidWeightPattern`,
  and `le_patternUpperBound_of_isValidWeightPattern`.
* **Uniform interleaving combinatorics (Eq. (32))**: `fadingPatternBinom` ($B(L, \mathbf{f}, d)$),
  `fadingPatternProb` ($P_d(\mathbf{f})$), `card_perm_wordSupport_eq`,
  `card_powersetCard_weightPattern_eq`, `card_perm_blockWeightPattern_eq`,
  `prob_perm_blockWeightPattern_eq`, and `sum_fadingPatternProb_eq_one`.
* **Random-mapping upper bounds (Theorem 4 & Corollary 3)**: `randomMappingPolarizedErrorProb`,
  `randomMappingScBlockErrorProb`, `condPEP_zero_le_prod_exp_pattern` (Eq. (30)),
  `avgPEP_zero_le_prod_inv_pattern` (Eq. (31)), `randomMappingPolarizedErrorProb_le`,
  `randomMappingPolarizedErrorProb_le_constrained` (Eq. (28)), and
  `randomMappingScBlockErrorProb_le` (Eq. (33)).
* **High-SNR approximation and optimal uniform pattern (Section V.B)**:
  `avgPEP_pattern_bound_le_highSNR` (Eq. (34)), `prod_pattern_le_div_pow`,
  `uniformWeightPattern`, `prod_uniformWeightPattern_eq`, and `prod_pattern_eq_div_pow_iff`.

## Source correspondence

* `TSP_Block_Fading_Polar_Spectrum.tex` (`arXiv:2003.13320v1`):
  * Section V.A (Theorem 4, Eqs. (28), (30)–(32)): `validWeightPatterns`, `fadingPatternBinom`,
    `fadingPatternProb`, `prob_perm_blockWeightPattern_eq`,
    `condPEP_zero_le_prod_exp_pattern`, `avgPEP_zero_le_prod_inv_pattern`,
    `randomMappingPolarizedErrorProb_le`, `randomMappingPolarizedErrorProb_le_constrained`.
  * Section V.A (Corollary 3, Eq. (33)):
    `randomMappingScBlockErrorProb_le`.
  * Section V.B (Eq. (34)): `avgPEP_pattern_bound_le_highSNR`,
    `prod_pattern_le_div_pow`, `uniformWeightPattern`, `prod_pattern_eq_div_pow_iff`.

## Formalization notes

* In Theorem 4 (Eq. (28), line 539), the outer summation over the number of nonzero
  fading blocks $F = L - f_0$ is written as $\sum_{F = \lceil d/M \rceil}^d$. When $d > L$,
  values $F > L$ would force $f_0 = L - F < 0$, which is impossible for nonnegative block counts
  summing to $L$; the exact upper limit is $\min(d, L)$
  (`sub_zero_le_min_of_isValidWeightPattern`, `eq34_upper_bound_exceeds_L_example`).
-/

public section

namespace Papers.arxiv_2003_13320

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti

/-! ### 1. Weight Patterns and Constraints on Valid Patterns -/

/-- Support of a binary word `x : Fin N → ZMod 2` as a finset of coordinates. -/
def wordSupport {N : ℕ} (x : Fin N → ZMod 2) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ x i ≠ 0

/-- Definitional formula for `wordSupport`. -/
theorem wordSupport_def {N : ℕ} (x : Fin N → ZMod 2) :
    wordSupport x = Finset.univ.filter fun i ↦ x i ≠ 0 := by rfl

@[simp, grind =]
theorem mem_wordSupport_iff {N : ℕ} {x : Fin N → ZMod 2} {i : Fin N} :
    i ∈ wordSupport x ↔ x i ≠ 0 := by
  simp [wordSupport_def]

/-- Cardinality of `wordSupport x` equals `hammingNorm x`. -/
theorem card_wordSupport_eq_hammingNorm {N : ℕ} (x : Fin N → ZMod 2) :
    (wordSupport x).card = hammingNorm x := by rfl

private lemma hammingNorm_interleavedWord {N : ℕ} (π : Equiv.Perm (Fin N))
    (c : Fin N → ZMod 2) : hammingNorm (interleavedWord π c) = hammingNorm c := by
  rw [interleavedWord_def]
  exact Equiv.hammingNorm_comp π c

/-- Support of an interleaved binary word `interleavedWord π c`. -/
theorem wordSupport_interleavedWord {N : ℕ} (π : Equiv.Perm (Fin N)) (c : Fin N → ZMod 2) :
    wordSupport (interleavedWord π c) = (wordSupport c).map π.symm.toEmbedding := by
  ext i
  simp only [mem_wordSupport_iff, interleavedWord_apply, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun h ↦ ⟨π i, h, π.symm_apply_apply i⟩,
    fun ⟨a, ha, heq⟩ ↦ by simpa [← heq, π.apply_symm_apply] using ha⟩

/-- Per-block coordinate cardinality vector of a subset `S : Finset (Fin N)` under `L * M = N`. -/
def blockCardVec {L M N : ℕ} (hN : L * M = N) (S : Finset (Fin N)) : Fin L → ℕ :=
  fun l ↦ #{ k : Fin M | blockCoordEquiv hN (l, k) ∈ S }

/-- Definitional formula for `blockCardVec`. -/
theorem blockCardVec_def {L M N : ℕ} (hN : L * M = N) (S : Finset (Fin N)) :
    blockCardVec hN S = fun l ↦ #{ k : Fin M | blockCoordEquiv hN (l, k) ∈ S } := by rfl

@[simp, grind =]
theorem blockCardVec_apply {L M N : ℕ} (hN : L * M = N) (S : Finset (Fin N)) (l : Fin L) :
    blockCardVec hN S l = #{ k : Fin M | blockCoordEquiv hN (l, k) ∈ S } := by rfl

/-- `blockCardVec` of `wordSupport x` agrees with `blockWeightVec hN x`. -/
theorem blockCardVec_wordSupport {L M N : ℕ} (hN : L * M = N) (x : Fin N → ZMod 2) :
    blockCardVec hN (wordSupport x) = blockWeightVec hN x := by
  ext l
  simp [blockCardVec_apply, blockWeightVec_apply, blockSlice_apply, hammingNorm]

/-- Frequency pattern `f : Fin k → ℕ` of a length-`L` block-weight vector `wvec`. -/
def weightPattern {L : ℕ} (k : ℕ) (wvec : Fin L → ℕ) : Fin k → ℕ :=
  fun v ↦ #{ l : Fin L | wvec l = v.1 }

/-- Definitional formula for `weightPattern`. -/
theorem weightPattern_def {L : ℕ} (k : ℕ) (wvec : Fin L → ℕ) :
    weightPattern k wvec = fun v ↦ #{ l : Fin L | wvec l = v.1 } := by rfl

@[simp, grind =]
theorem weightPattern_apply {L : ℕ} (k : ℕ) (wvec : Fin L → ℕ) (v : Fin k) :
    weightPattern k wvec v = #{ l : Fin L | wvec l = v.1 } := by rfl

/-- Weight pattern $\mathbf{f} = (f_0, f_1, \dots, f_w)$ ($w = \min(d, M)$) of a codeword `x`. -/
def blockWeightPattern {L M N : ℕ} (hN : L * M = N) (d : ℕ) (x : Fin N → ZMod 2) :
    Fin (min d M + 1) → ℕ :=
  weightPattern (min d M + 1) (blockWeightVec hN x)

/-- Definitional formula for `blockWeightPattern`. -/
theorem blockWeightPattern_def {L M N : ℕ} (hN : L * M = N) (d : ℕ) (x : Fin N → ZMod 2) :
    blockWeightPattern hN d x = weightPattern (min d M + 1) (blockWeightVec hN x) := by rfl

/-- Pointwise formula for `blockWeightPattern`. -/
theorem blockWeightPattern_apply {L M N : ℕ} (hN : L * M = N) (d : ℕ) (x : Fin N → ZMod 2)
    (v : Fin (min d M + 1)) :
    blockWeightPattern hN d x v = #{ l : Fin L | blockWeightVec hN x l = v.1 } := by rfl

private lemma blockWeightVec_lt_min_succ {L M N d : ℕ} (hN : L * M = N) {x : Fin N → ZMod 2}
    (hx : hammingNorm x = d) (l : Fin L) : blockWeightVec hN x l < min d M + 1 := by
  have hl1 : blockWeightVec hN x l ≤ d := by
    rw [← hx, ← sum_blockWeightVec hN x]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
  have hl2 : blockWeightVec hN x l ≤ M := blockWeightVec_le hN x l
  omega

/-- Predicate specifying valid weight patterns $\mathbf{f} = (f_0, \dots, f_w)$ for `L` blocks of
size `M` and total Hamming weight `d`: $\sum_{v=0}^w f_v = L$ and $\sum_{v=0}^w v f_v = d$. -/
def IsValidWeightPattern (L M d : ℕ) (f : Fin (min d M + 1) → ℕ) : Prop :=
  (∑ v : Fin (min d M + 1), f v = L) ∧ (∑ v : Fin (min d M + 1), v.1 * f v = d)

/-- Definitional formula for `IsValidWeightPattern`. -/
theorem isValidWeightPattern_def (L M d : ℕ) (f : Fin (min d M + 1) → ℕ) :
    IsValidWeightPattern L M d f =
      ((∑ v : Fin (min d M + 1), f v = L) ∧ (∑ v : Fin (min d M + 1), v.1 * f v = d)) := by rfl

/-- Characterization of `IsValidWeightPattern`. -/
theorem isValidWeightPattern_iff (L M d : ℕ) (f : Fin (min d M + 1) → ℕ) :
    IsValidWeightPattern L M d f ↔
      (∑ v : Fin (min d M + 1), f v = L) ∧ (∑ v : Fin (min d M + 1), v.1 * f v = d) := by rfl

/-- Finite set of all valid weight patterns $\mathbf{f}$ associated with weight `d`. -/
def validWeightPatterns (L M d : ℕ) : Finset (Fin (min d M + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (min d M + 1) ↦ Finset.range (L + 1)).filter fun f ↦
    ∑ v : Fin (min d M + 1), f v = L ∧ ∑ v : Fin (min d M + 1), v.1 * f v = d

/-- Definitional formula for `validWeightPatterns`. -/
theorem validWeightPatterns_def (L M d : ℕ) :
    validWeightPatterns L M d =
      (Fintype.piFinset fun _ : Fin (min d M + 1) ↦ Finset.range (L + 1)).filter fun f ↦
        ∑ v : Fin (min d M + 1), f v = L ∧ ∑ v : Fin (min d M + 1), v.1 * f v = d := by rfl

@[simp, grind =]
theorem mem_validWeightPatterns_iff {L M d : ℕ} {f : Fin (min d M + 1) → ℕ} :
    f ∈ validWeightPatterns L M d ↔ IsValidWeightPattern L M d f := by
  rw [validWeightPatterns_def, isValidWeightPattern_def]
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun v ↦ ?_, h1, h2⟩⟩
  rw [← h1]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

/-- Every codeword `x` of Hamming weight `d` induces a valid weight pattern. -/
theorem blockWeightPattern_mem_validWeightPatterns {L M N : ℕ} (hN : L * M = N) {d : ℕ}
    {x : Fin N → ZMod 2} (hx : hammingNorm x = d) :
    blockWeightPattern hN d x ∈ validWeightPatterns L M d := by
  rw [mem_validWeightPatterns_iff, isValidWeightPattern_iff]
  let g : Fin L → Fin (min d M + 1) :=
    fun l ↦ ⟨blockWeightVec hN x l, blockWeightVec_lt_min_succ hN hx l⟩
  have hcard (v : Fin (min d M + 1)) :
      blockWeightPattern hN d x v = #{ l : Fin L | g l = v } := by
    rw [blockWeightPattern_apply]
    exact congrArg Finset.card (Finset.ext fun l ↦ by simp [g, Fin.ext_iff])
  constructor
  · simp_rw [hcard]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := g) (s := (Finset.univ : Finset (Fin L)))
      (t := (Finset.univ : Finset (Fin (min d M + 1)))) (fun _ _ ↦ Finset.mem_univ _)
    simpa [Finset.card_univ, Fintype.card_fin] using hsum.symm
  · simp_rw [hcard]
    have hwt : ∑ v : Fin (min d M + 1), v.1 * #{ l : Fin L | g l = v } =
        ∑ v : Fin (min d M + 1), ∑ _ ∈ Finset.univ.filter (fun l : Fin L ↦ g l = v), v.1 :=
      Finset.sum_congr rfl fun v _ ↦ by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hwt, Finset.sum_fiberwise' (Finset.univ : Finset (Fin L)) g Fin.val]
    simpa [g] using (sum_blockWeightVec hN x).trans hx

/-- Natural-number indexing into a weight pattern `f : Fin (w + 1) → ℕ`, returning `0` above
`w`. -/
def patternCoord {w : ℕ} (f : Fin (w + 1) → ℕ) (r : ℕ) : ℕ :=
  if hr : r < w + 1 then f ⟨r, hr⟩ else 0

/-- Definitional formula for `patternCoord`. -/
theorem patternCoord_def {w : ℕ} (f : Fin (w + 1) → ℕ) :
    patternCoord f = fun r ↦ if hr : r < w + 1 then f ⟨r, hr⟩ else 0 := by rfl

/-- Pointwise formula for `patternCoord`. -/
theorem patternCoord_apply {w : ℕ} (f : Fin (w + 1) → ℕ) (r : ℕ) :
    patternCoord f r = if hr : r < w + 1 then f ⟨r, hr⟩ else 0 := by rfl

@[simp, grind =]
theorem patternCoord_val {w : ℕ} (f : Fin (w + 1) → ℕ) (v : Fin (w + 1)) :
    patternCoord f v.1 = f v := by
  rw [patternCoord_apply, dite_eq_left v.2]

@[to_additive]
private lemma prod_Icc_eq_prod_fin {M : Type*} [CommMonoid M] (w : ℕ) (g : ℕ → M) :
    ∏ r ∈ Finset.Icc 1 w, g r = ∏ v : Fin w, g (v.1 + 1) := by
  refine Finset.prod_bij (fun r hr ↦ ⟨r - 1, by rw [Finset.mem_Icc] at hr; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by
      rw [Finset.mem_Icc] at hr₁ hr₂
      have hv := congrArg Fin.val h
      simp only at hv
      omega)
    (fun v _ ↦ ⟨v.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩)
    (fun r hr ↦ by
      rw [Finset.mem_Icc] at hr
      exact congrArg g (Nat.sub_add_cancel hr.1).symm)

private lemma sum_Icc_patternCoord_eq_sum_succ {w : ℕ} (f : Fin (w + 1) → ℕ) :
    ∑ r ∈ Finset.Icc 1 w, patternCoord f r = ∑ v : Fin w, f v.succ := by
  rw [sum_Icc_eq_sum_fin]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simpa [Fin.val_succ] using patternCoord_val f v.succ

private lemma sum_Icc_mul_patternCoord_eq_sum_succ {w : ℕ} (f : Fin (w + 1) → ℕ) :
    ∑ r ∈ Finset.Icc 1 w, r * patternCoord f r = ∑ v : Fin w, (v.1 + 1) * f v.succ := by
  rw [sum_Icc_eq_sum_fin]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simpa [Fin.val_succ] using congrArg ((v.1 + 1) * ·) (patternCoord_val f v.succ)

/-- For a valid weight pattern, the number of nonzero-weight blocks equals `L - f 0`. -/
theorem sum_succ_of_isValidWeightPattern {L M d : ℕ} {f : Fin (min d M + 1) → ℕ}
    (hf : IsValidWeightPattern L M d f) :
    ∑ v : Fin (min d M), f v.succ = L - f 0 := by
  have hsum := hf.1
  rw [Fin.sum_univ_succ] at hsum
  omega

/-- For a valid weight pattern, `∑ r ∈ Icc 1 (min d M), patternCoord f r = L - f 0`. -/
theorem sum_Icc_patternCoord_of_isValidWeightPattern {L M d : ℕ} {f : Fin (min d M + 1) → ℕ}
    (hf : IsValidWeightPattern L M d f) :
    ∑ r ∈ Finset.Icc 1 (min d M), patternCoord f r = L - f 0 := by
  rw [sum_Icc_patternCoord_eq_sum_succ]
  exact sum_succ_of_isValidWeightPattern hf

/-- For a valid weight pattern, `∑ r ∈ Icc 1 (min d M), r * patternCoord f r = d`. -/
theorem sum_Icc_mul_patternCoord_of_isValidWeightPattern {L M d : ℕ} {f : Fin (min d M + 1) → ℕ}
    (hf : IsValidWeightPattern L M d f) :
    ∑ r ∈ Finset.Icc 1 (min d M), r * patternCoord f r = d := by
  rw [sum_Icc_mul_patternCoord_eq_sum_succ]
  have h := hf.2
  rw [Fin.sum_univ_succ] at h
  simpa using h

/-- Lower bound $F \ge \lceil d / M \rceil$ on $F = L - f_0$ when `0 < M` (Eq. (28)). -/
theorem ceilDiv_le_sub_zero_of_isValidWeightPattern {L M d : ℕ} (hM : 0 < M)
    {f : Fin (min d M + 1) → ℕ} (hf : IsValidWeightPattern L M d f) :
    d ⌈/⌉ M ≤ L - f 0 := by
  rw [ceilDiv_le_iff_le_mul hM, ← sum_succ_of_isValidWeightPattern hf, Finset.mul_sum]
  have hd : d = ∑ v : Fin (min d M), (v.1 + 1) * f v.succ := by
    have h := hf.2
    rw [Fin.sum_univ_succ] at h
    simpa using h.symm
  calc d = ∑ v : Fin (min d M), (v.1 + 1) * f v.succ := hd
    _ ≤ ∑ v : Fin (min d M), M * f v.succ := Finset.sum_le_sum fun v _ ↦ by
        have := v.2; exact Nat.mul_le_mul_right (f v.succ) (by omega)

/-- Corrected upper bound $F \le \min(d, L)$ on $F = L - f_0$ (fixing `d` in Eq. (28)). -/
theorem sub_zero_le_min_of_isValidWeightPattern {L M d : ℕ} {f : Fin (min d M + 1) → ℕ}
    (hf : IsValidWeightPattern L M d f) :
    L - f 0 ≤ min d L := by
  refine le_min ?_ (Nat.sub_le L (f 0))
  rw [← sum_succ_of_isValidWeightPattern hf]
  have hd : d = ∑ v : Fin (min d M), (v.1 + 1) * f v.succ := by
    have h := hf.2
    rw [Fin.sum_univ_succ] at h
    simpa using h.symm
  calc ∑ v : Fin (min d M), f v.succ
      ≤ ∑ v : Fin (min d M), (v.1 + 1) * f v.succ :=
        Finset.sum_le_sum fun v _ ↦ Nat.le_mul_of_pos_left (f v.succ) (Nat.succ_pos v.1)
    _ = d := hd.symm

/-- Sequential coordinate upper bound $F_v$ from Eq. (28) (line 543):
$F_v = \min\{ F - \sum_{r=1}^{v-1} f_r, \lfloor (d - \sum_{r=1}^{v-1} r f_r) / v \rfloor \}$. -/
def patternUpperBound (F d : ℕ) {w : ℕ} (f : Fin (w + 1) → ℕ) (v : ℕ) : ℕ :=
  min (F - ∑ r ∈ Finset.Ico 1 v, patternCoord f r)
    ((d - ∑ r ∈ Finset.Ico 1 v, r * patternCoord f r) / v)

/-- Definitional formula for `patternUpperBound`. -/
theorem patternUpperBound_def (F d : ℕ) {w : ℕ} (f : Fin (w + 1) → ℕ) :
    patternUpperBound F d f = fun v ↦
      min (F - ∑ r ∈ Finset.Ico 1 v, patternCoord f r)
        ((d - ∑ r ∈ Finset.Ico 1 v, r * patternCoord f r) / v) := by rfl

/-- Pointwise formula for `patternUpperBound`. -/
theorem patternUpperBound_apply (F d : ℕ) {w : ℕ} (f : Fin (w + 1) → ℕ) (v : ℕ) :
    patternUpperBound F d f v =
      min (F - ∑ r ∈ Finset.Ico 1 v, patternCoord f r)
        ((d - ∑ r ∈ Finset.Ico 1 v, r * patternCoord f r) / v) := by rfl

/-- Every valid weight pattern satisfies $f_v \le F_v$ for all $1 \le v \le w$. -/
theorem le_patternUpperBound_of_isValidWeightPattern {L M d : ℕ} {f : Fin (min d M + 1) → ℕ}
    (hf : IsValidWeightPattern L M d f) {v : Fin (min d M + 1)} (hv : 1 ≤ v.1) :
    f v ≤ patternUpperBound (L - f 0) d f v.1 := by
  rw [patternUpperBound_apply]
  have hsub : insert v.1 (Finset.Ico 1 v.1) ⊆ Finset.Icc 1 (min d M) := by
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨hv, by omega⟩, fun r hr ↦ ?_⟩
    rw [Finset.mem_Ico] at hr
    exact Finset.mem_Icc.mpr ⟨hr.1, by have := v.2; omega⟩
  have hnot : v.1 ∉ Finset.Ico 1 v.1 := by simp
  refine le_min ?_ ?_
  · have hle := Finset.sum_le_sum_of_subset (f := patternCoord f) hsub
    rw [Finset.sum_insert hnot, patternCoord_val,
      sum_Icc_patternCoord_of_isValidWeightPattern hf] at hle
    omega
  · rw [Nat.le_div_iff_mul_le hv]
    have hle := Finset.sum_le_sum_of_subset (f := fun r ↦ r * patternCoord f r) hsub
    rw [Finset.sum_insert hnot, patternCoord_val,
      sum_Icc_mul_patternCoord_of_isValidWeightPattern hf] at hle
    rw [mul_comm]
    omega

/-- Valid weight patterns with fixed nonzero-block count `F = L - f 0`,
via `patternUpperBound`. -/
def constrainedWeightPatterns (L M d F : ℕ) : Finset (Fin (min d M + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (min d M + 1) ↦ Finset.Iic L).filter fun f ↦
    f 0 = L - F ∧
      (∀ v : Fin (min d M + 1), 1 ≤ v.1 → f v ≤ patternUpperBound F d f v.1) ∧
      ∑ r ∈ Finset.Icc 1 (min d M), patternCoord f r = F ∧
      ∑ r ∈ Finset.Icc 1 (min d M), r * patternCoord f r = d

/-- Definitional formula for `constrainedWeightPatterns`. -/
theorem constrainedWeightPatterns_def (L M d F : ℕ) :
    constrainedWeightPatterns L M d F =
      (Fintype.piFinset fun _ : Fin (min d M + 1) ↦ Finset.Iic L).filter fun f ↦
        f 0 = L - F ∧
          (∀ v : Fin (min d M + 1), 1 ≤ v.1 → f v ≤ patternUpperBound F d f v.1) ∧
          ∑ r ∈ Finset.Icc 1 (min d M), patternCoord f r = F ∧
          ∑ r ∈ Finset.Icc 1 (min d M), r * patternCoord f r = d := by rfl

/-- Characterization of `constrainedWeightPatterns` for `F ∈ [d ⌈/⌉ M, min d L]`. -/
theorem constrainedWeightPatterns_eq_filter {L M d F : ℕ}
    (hF : F ∈ Finset.Icc (d ⌈/⌉ M) (min d L)) :
    constrainedWeightPatterns L M d F =
      (validWeightPatterns L M d).filter (fun f ↦ L - f 0 = F) := by
  rw [Finset.mem_Icc] at hF
  have hFL : F ≤ L := hF.2.trans (min_le_right d L)
  ext f
  rw [constrainedWeightPatterns_def]
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic, mem_validWeightPatterns_iff,
    isValidWeightPattern_iff]
  constructor
  · rintro ⟨_, hf0, _, hsum1, hsum2⟩
    have hL : ∑ v : Fin (min d M + 1), f v = L := by
      rw [Fin.sum_univ_succ, ← sum_Icc_patternCoord_eq_sum_succ, hsum1, hf0]
      exact Nat.sub_add_cancel hFL
    have hd : ∑ v : Fin (min d M + 1), v.1 * f v = d := by
      rw [Fin.sum_univ_succ, Fin.val_zero, zero_mul, zero_add]
      simpa [← sum_Icc_mul_patternCoord_eq_sum_succ] using hsum2
    refine ⟨⟨hL, hd⟩, ?_⟩
    rw [hf0]
    exact Nat.sub_sub_self hFL
  · rintro ⟨hf, hsub⟩
    have hf0_le : f 0 ≤ L := by
      rw [← hf.1]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    refine ⟨fun v ↦ ?_, by omega, fun v hv ↦ ?_, ?_, ?_⟩
    · rw [← hf.1]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    · rw [← hsub]; exact le_patternUpperBound_of_isValidWeightPattern hf hv
    · rw [← hsub]; exact sum_Icc_patternCoord_of_isValidWeightPattern hf
    · exact sum_Icc_mul_patternCoord_of_isValidWeightPattern hf

/-- Exact partition of `validWeightPatterns L M d` over `F ∈ [d ⌈/⌉ M, min d L]` when `0 < M`. -/
theorem sum_validWeightPatterns_eq_sum_constrained {L M d : ℕ} (hM : 0 < M)
    (g : (Fin (min d M + 1) → ℕ) → ℝ) :
    ∑ f ∈ validWeightPatterns L M d, g f =
      ∑ F ∈ Finset.Icc (d ⌈/⌉ M) (min d L), ∑ f ∈ constrainedWeightPatterns L M d F, g f := by
  have hmaps : ∀ f ∈ validWeightPatterns L M d, L - f 0 ∈ Finset.Icc (d ⌈/⌉ M) (min d L) :=
    fun f hf ↦ by
      rw [mem_validWeightPatterns_iff] at hf
      exact Finset.mem_Icc.mpr ⟨ceilDiv_le_sub_zero_of_isValidWeightPattern hM hf,
        sub_zero_le_min_of_isValidWeightPattern hf⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun F hF ↦ by rw [constrainedWeightPatterns_eq_filter hF]

/-! ### 2. Combinatorics of Uniform Interleaving (Eq. (32)) -/

/-- Multinomial scaling coefficient $B(L, \mathbf{f}, d) =
\binom{L}{f_0,\dots,f_w} / \binom{N}{d}$ appearing in Eq. (32). -/
noncomputable def fadingPatternBinom (_L M N d : ℕ) (f : Fin (min d M + 1) → ℕ) : ℝ :=
  (Nat.multinomial Finset.univ f : ℝ) / (Nat.choose N d : ℝ)

/-- Definitional formula for `fadingPatternBinom`. -/
theorem fadingPatternBinom_def (_L M N d : ℕ) (f : Fin (min d M + 1) → ℕ) :
    fadingPatternBinom _L M N d f =
      (Nat.multinomial Finset.univ f : ℝ) / (Nat.choose N d : ℝ) := by rfl

/-- `fadingPatternBinom` is nonnegative. -/
theorem fadingPatternBinom_nonneg (L M N d : ℕ) (f : Fin (min d M + 1) → ℕ) :
    0 ≤ fadingPatternBinom L M N d f := by
  rw [fadingPatternBinom_def]
  positivity

/-- Probability $P_d(\mathbf{f})$ of fading block weight pattern $\mathbf{f}$ for a weight-`d`
codeword under uniform interleaving (Eq. (32)). -/
noncomputable def fadingPatternProb (L M N d : ℕ) (f : Fin (min d M + 1) → ℕ) : ℝ :=
  (∏ v : Fin (min d M + 1),
    if v.1 = 0 then 1 else ((Nat.choose M v.1 : ℝ) ^ f v)) * fadingPatternBinom L M N d f

/-- Definitional formula for `fadingPatternProb`. -/
theorem fadingPatternProb_def (L M N d : ℕ) (f : Fin (min d M + 1) → ℕ) :
    fadingPatternProb L M N d f =
      (∏ v : Fin (min d M + 1),
        if v.1 = 0 then 1 else ((Nat.choose M v.1 : ℝ) ^ f v)) *
        fadingPatternBinom L M N d f := by
  rfl

/-- `fadingPatternProb` is nonnegative. -/
theorem fadingPatternProb_nonneg (L M N d : ℕ) (f : Fin (min d M + 1) → ℕ) :
    0 ≤ fadingPatternProb L M N d f := by
  rw [fadingPatternProb_def]
  refine mul_nonneg (Finset.prod_nonneg fun v _ ↦ ?_) (fadingPatternBinom_nonneg L M N d f)
  split_ifs <;> positivity

/-- Equivalence with the full product including `v = 0` (since `M.choose 0 = 1`). -/
theorem fadingPatternProb_eq_prod_choose (L M N d : ℕ) (f : Fin (min d M + 1) → ℕ) :
    fadingPatternProb L M N d f =
      (∏ v : Fin (min d M + 1), (Nat.choose M v.1 : ℝ) ^ f v) * fadingPatternBinom L M N d f := by
  rw [fadingPatternProb_def]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  split_ifs with h
  · rw [h, Nat.choose_zero_right, Nat.cast_one, one_pow]
  · rfl

/-- First equality of Eq. (32): $P_d(\mathbf{f}) =
\frac{\prod_{v=1}^w \binom{M}{v}^{f_v}}{\binom{N}{d}} \cdot \frac{L!}{\prod_{v=0}^w f_v!}$. -/
theorem fadingPatternProb_eq_factorial_div {L M N d : ℕ} {f : Fin (min d M + 1) → ℕ}
    (hf : IsValidWeightPattern L M d f) :
    fadingPatternProb L M N d f =
      ((∏ v : Fin (min d M + 1),
          if v.1 = 0 then 1 else ((Nat.choose M v.1 : ℝ) ^ f v)) / (Nat.choose N d : ℝ)) *
        ((Nat.factorial L : ℝ) / ∏ v : Fin (min d M + 1), (Nat.factorial (f v) : ℝ)) := by
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin (min d M + 1))) f
  rw [hf.1] at hspec
  have hprod_ne : (∏ v : Fin (min d M + 1), (Nat.factorial (f v) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (f v))
  have hm : (Nat.multinomial Finset.univ f : ℝ) =
      (Nat.factorial L : ℝ) / ∏ v : Fin (min d M + 1), (Nat.factorial (f v) : ℝ) := by
    rw [eq_div_iff hprod_ne, mul_comm]
    exact_mod_cast hspec
  rw [fadingPatternProb_def, fadingPatternBinom_def, hm]
  ring

/-- Every `d`-element subset `S : Finset (Fin N)` has `d ! * (N - d)!` permutations sending `S`
onto `wordSupport c` when `hammingNorm c = d`. -/
theorem card_perm_wordSupport_eq {N : ℕ} (c : Fin N → ZMod 2) (S : Finset (Fin N))
    (hS : S.card = hammingNorm c) :
    #{ π : Equiv.Perm (Fin N) | wordSupport (interleavedWord π c) = S } =
      Nat.factorial (hammingNorm c) * Nat.factorial (N - hammingNorm c) := by
  classical
  let T : Finset (Fin N) := wordSupport c
  have hST : S.card = T.card := hS.trans (card_wordSupport_eq_hammingNorm c).symm
  have hcS : Fintype.card { i : Fin N // i ∈ S } = S.card := Fintype.card_coe S
  have hcT : Fintype.card { j : Fin N // j ∈ T } = T.card := Fintype.card_coe T
  have hcSc : Fintype.card { i : Fin N // i ∉ S } = N - S.card := by
    rw [Fintype.card_of_subtype Sᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl,
      Fintype.card_fin]
  have hcTc : Fintype.card { j : Fin N // j ∉ T } = N - T.card := by
    rw [Fintype.card_of_subtype Tᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl,
      Fintype.card_fin]
  let e₁ : { i : Fin N // i ∈ S } ≃ { j : Fin N // j ∈ T } :=
    Fintype.equivOfCardEq (by rw [hcS, hcT, hST])
  let e₂ : { i : Fin N // i ∉ S } ≃ { j : Fin N // j ∉ T } :=
    Fintype.equivOfCardEq (by rw [hcSc, hcTc, hST])
  let π₀ : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ T)))
  have hπ₀ (i : Fin N) : π₀ i ∈ T ↔ i ∈ S := by
    by_cases hi : i ∈ S
    · simp [π₀, Equiv.sumCompl_symm_apply_of_pos hi, (e₁ ⟨i, hi⟩).2, hi]
    · simp [π₀, Equiv.sumCompl_symm_apply_of_neg hi, (e₂ ⟨i, hi⟩).2, hi]
  have hπ₀_symm (j : Fin N) : π₀.symm j ∈ S ↔ j ∈ T := by
    simpa [π₀.apply_symm_apply] using (hπ₀ (π₀.symm j)).symm
  let combine : Equiv.Perm { i : Fin N // i ∈ S } × Equiv.Perm { i : Fin N // i ∉ S } →
      Equiv.Perm (Fin N) := fun p ↦
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr p.1 p.2).trans (Equiv.sumCompl (· ∈ S)))
  have hcombine_mem (p : Equiv.Perm { i : Fin N // i ∈ S } × Equiv.Perm { i : Fin N // i ∉ S })
      (i : Fin N) : combine p i ∈ S ↔ i ∈ S := by
    by_cases hi : i ∈ S
    · simp [combine, Equiv.sumCompl_symm_apply_of_pos hi, (p.1 ⟨i, hi⟩).2, hi]
    · simp [combine, Equiv.sumCompl_symm_apply_of_neg hi, (p.2 ⟨i, hi⟩).2, hi]
  have hiff (π : Equiv.Perm (Fin N)) :
      wordSupport (interleavedWord π c) = S ↔ ∀ i : Fin N, π i ∈ T ↔ i ∈ S :=
    ⟨fun h i ↦ by
      simpa [T, mem_wordSupport_iff, interleavedWord_apply] using (Finset.ext_iff.mp h i),
     fun h ↦ Finset.ext fun i ↦ by
      simpa [T, mem_wordSupport_iff, interleavedWord_apply] using h i⟩
  have heq_card : #{ π : Equiv.Perm (Fin N) | wordSupport (interleavedWord π c) = S } =
      Fintype.card { π : Equiv.Perm (Fin N) // ∀ i : Fin N, π i ∈ T ↔ i ∈ S } :=
    (Fintype.card_of_subtype (Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
      wordSupport (interleavedWord π c) = S) (fun π ↦ by simp [hiff π])).symm
  let equivProd : { π : Equiv.Perm (Fin N) // ∀ i : Fin N, π i ∈ T ↔ i ∈ S } ≃
      Equiv.Perm { i : Fin N // i ∈ S } × Equiv.Perm { i : Fin N // i ∉ S } :=
    { toFun := fun π ↦
        let σ : Equiv.Perm (Fin N) := π₀⁻¹ * π.1
        have hσ (i : Fin N) : σ i ∈ S ↔ i ∈ S :=
          (hπ₀_symm (π.1 i)).trans (π.2 i)
        (σ.subtypePerm hσ, σ.subtypePerm fun i ↦ not_congr (hσ i))
      invFun := fun p ↦
        ⟨π₀ * combine p, fun i ↦ (hπ₀ (combine p i)).trans (hcombine_mem p i)⟩
      left_inv := fun π ↦ Subtype.ext <| by
        have hcomb : combine
            ((π₀⁻¹ * π.1).subtypePerm fun i ↦ (hπ₀_symm (π.1 i)).trans (π.2 i),
             (π₀⁻¹ * π.1).subtypePerm fun i ↦ not_congr ((hπ₀_symm (π.1 i)).trans (π.2 i))) =
            π₀⁻¹ * π.1 := by
          refine Equiv.ext fun i ↦ ?_
          by_cases hi : i ∈ S
          · dsimp only [combine, Equiv.Perm.subtypePerm]
            simp [Equiv.sumCompl_symm_apply_of_pos hi]
          · dsimp only [combine, Equiv.Perm.subtypePerm]
            simp [Equiv.sumCompl_symm_apply_of_neg hi]
        dsimp only
        rw [hcomb, mul_inv_cancel_left]
      right_inv := fun p ↦ Prod.ext
        (Equiv.ext fun i ↦ Subtype.ext
          (by simp [combine, Equiv.sumCompl_symm_apply_of_pos i.2]))
        (Equiv.ext fun i ↦ Subtype.ext
          (by simp [combine, Equiv.sumCompl_symm_apply_of_neg i.2])) }
  rw [heq_card, Fintype.card_congr equivProd, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, hcS, hcSc, hS]

private lemma card_fun_weightPattern_eq :
    ∀ (k L : ℕ) (f : Fin k → ℕ), ∑ v : Fin k, f v = L →
      #{ w : Fin L → Fin k | (fun v : Fin k ↦ #{ l : Fin L | w l = v }) = f } =
        Nat.multinomial Finset.univ f
  | 0, L, f, hf => by
    have hL : L = 0 := by simpa using hf.symm
    subst hL
    have huniv : Finset.univ.filter
        (fun w : Fin 0 → Fin 0 ↦ (fun v : Fin 0 ↦ #{ l : Fin 0 | w l = v }) = f) =
        Finset.univ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact funext fun v ↦ Fin.elim0 v
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, zero_pow_eq]
    simp [Nat.multinomial]
  | k + 1, L, f, hf => by
    classical
    let S := Finset.univ.filter fun w : Fin L → Fin (k + 1) ↦
      (fun v : Fin (k + 1) ↦ #{ l : Fin L | w l = v }) = f
    have hmaps : ∀ w ∈ S, Finset.univ.filter (fun l : Fin L ↦ w l = 0) ∈
        (Finset.univ : Finset (Fin L)).powersetCard (f 0) := fun w hw ↦ by
      rw [Finset.mem_filter] at hw
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, congrFun hw.2 0⟩
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    have hsum_succ : ∑ v : Fin k, f v.succ = L - f 0 := by
      rw [Fin.sum_univ_succ] at hf; omega
    have ih := card_fun_weightPattern_eq k (L - f 0) (fun v ↦ f v.succ) hsum_succ
    have hT_card (T : Finset (Fin L))
        (hT : T ∈ (Finset.univ : Finset (Fin L)).powersetCard (f 0)) :
        #{ w ∈ S | Finset.univ.filter (fun l : Fin L ↦ w l = 0) = T } =
          Nat.multinomial Finset.univ (fun v : Fin k ↦ f v.succ) := by
      rw [Finset.mem_powersetCard] at hT
      have hcard_compl : Fintype.card { l : Fin L // l ∉ T } = L - f 0 := by
        rw [Fintype.card_of_subtype Tᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl,
          Fintype.card_fin, hT.2]
      let eT : { l : Fin L // l ∉ T } ≃ Fin (L - f 0) :=
        Fintype.equivOfCardEq (by rw [hcard_compl, Fintype.card_fin])
      let build : (Fin (L - f 0) → Fin k) → (Fin L → Fin (k + 1)) :=
        fun w' l ↦ if hl : l ∈ T then 0 else (w' (eT ⟨l, hl⟩)).succ
      have hbuild_zero (w' : Fin (L - f 0) → Fin k) :
          Finset.univ.filter (fun l : Fin L ↦ build w' l = 0) = T := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, build]
        split_ifs with hl <;> simp [hl, Fin.succ_ne_zero]
      have hbuild_succ (w' : Fin (L - f 0) → Fin k) (v : Fin k) :
          #{ l : Fin L | build w' l = v.succ } = #{ i : Fin (L - f 0) | w' i = v } :=
        Finset.card_bij
          (fun l hl ↦ eT ⟨l, fun hmem ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, build,
              dite_eq_left hmem] at hl
            exact Fin.succ_ne_zero v hl.symm⟩)
          (fun l hl ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, build] at hl ⊢
            split_ifs at hl with hmem
            · exact absurd hl.symm (Fin.succ_ne_zero v)
            · exact Fin.succ_inj.mp hl)
          (fun _ _ _ _ h ↦ congrArg Subtype.val (eT.injective h))
          (fun i hi ↦ ⟨(eT.symm i).1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            simp [build, (eT.symm i).2, hi], by simp⟩)
      rw [← ih]
      refine (Finset.card_bij (fun w' _ ↦ build w') ?_ ?_ ?_).symm
      · intro w' hw'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hw' ⊢
        refine ⟨funext fun v ↦ ?_, hbuild_zero w'⟩
        induction v using Fin.cases with
        | zero => rw [hbuild_zero w', hT.2]
        | succ v' => rw [hbuild_succ w' v']; exact congrFun hw' v'
      · intro w₁' _ w₂' _ h
        funext i
        have hi := congrFun h (eT.symm i).1
        simpa [build, (eT.symm i).2] using hi
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hw
        have hw_ne (i : Fin (L - f 0)) : w (eT.symm i).1 ≠ 0 := fun h0 ↦ by
          have hmem : (eT.symm i).1 ∈ Finset.univ.filter (fun l : Fin L ↦ w l = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          rw [hw.2] at hmem
          exact (eT.symm i).2 hmem
        let w' : Fin (L - f 0) → Fin k := fun i ↦ (w (eT.symm i).1).pred (hw_ne i)
        refine ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun v ↦ ?_⟩,
          funext fun l ↦ ?_⟩
        · rw [← congrFun hw.1 v.succ]
          refine Finset.card_bij (fun i _ ↦ (eT.symm i).1)
            (fun i hi ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, w'] at hi ⊢
              rw [← Fin.succ_pred (w (eT.symm i).1) (hw_ne i), hi])
            (fun _ _ _ _ h ↦ eT.symm.injective (Subtype.ext h))
            (fun l hl ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
              have hl_not : l ∉ T := fun hmem ↦ by
                rw [← hw.2, Finset.mem_filter] at hmem
                exact Fin.succ_ne_zero v (hmem.2.symm.trans hl).symm
              exact ⟨eT ⟨l, hl_not⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simp [w', (Fin.pred_eq_iff_eq_succ _).mpr hl]⟩, by simp⟩)
        · simp only [build]
          split_ifs with hl
          · have hl' := hl
            rw [← hw.2] at hl'
            exact (Finset.mem_filter.mp hl').2.symm
          · simp [w']
    have hmul_eq : Nat.multinomial Finset.univ f =
        Nat.choose L (f 0) * Nat.multinomial Finset.univ (fun v : Fin k ↦ f v.succ) := by
      conv_lhs => rw [Fin.univ_succ k, Nat.multinomial_cons]
      have hfL : f 0 + ∑ i ∈ Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩, f i = L := by
        rw [Finset.sum_map]; simpa [Fin.sum_univ_succ] using hf
      have hm_eq : Nat.multinomial (Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩) f =
          Nat.multinomial Finset.univ (fun v : Fin k ↦ f v.succ) := by
        simp [Nat.multinomial, Finset.sum_map, Finset.prod_map]
      rw [hfL, hm_eq]
    rw [show #{ w : Fin L → Fin (k + 1) | (fun v : Fin (k + 1) ↦ #{ l : Fin L | w l = v }) = f } =
        S.card by rfl, hfib, Finset.sum_congr rfl hT_card, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hmul_eq]

/-- Number of `d`-element subsets `S ⊆ Fin N` whose block-size pattern equals `f`. -/
theorem card_powersetCard_weightPattern_eq {L M N d : ℕ} (hN : L * M = N)
    {f : Fin (min d M + 1) → ℕ} (hf : f ∈ validWeightPatterns L M d) :
    #{ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d |
        weightPattern (min d M + 1) (blockCardVec hN S) = f } =
      Nat.multinomial Finset.univ f *
        ∏ v : Fin (min d M + 1), (Nat.choose M v.1) ^ f v := by
  classical
  rw [mem_validWeightPatterns_iff] at hf
  let blockSubset : Finset (Fin N) → (Fin L → Finset (Fin M)) :=
    fun S l ↦ Finset.univ.filter fun k : Fin M ↦ blockCoordEquiv hN (l, k) ∈ S
  let unblockSubset : (Fin L → Finset (Fin M)) → Finset (Fin N) :=
    fun B ↦ Finset.univ.filter fun r : Fin N ↦
      ((blockCoordEquiv hN).symm r).2 ∈ B ((blockCoordEquiv hN).symm r).1
  have hbu (B : Fin L → Finset (Fin M)) : blockSubset (unblockSubset B) = B := by
    ext l k; simp [blockSubset, unblockSubset]
  have hub (S : Finset (Fin N)) : unblockSubset (blockSubset S) = S := by
    ext r; simp [blockSubset, unblockSubset]
  have hcard_unblock (B : Fin L → Finset (Fin M)) :
      (unblockSubset B).card = ∑ l : Fin L, (B l).card := by
    have heq : (unblockSubset B).card = #{ p : Fin L × Fin M | p.2 ∈ B p.1 } :=
      Finset.card_bij (fun r _ ↦ (blockCoordEquiv hN).symm r)
        (fun _ hr ↦ by simpa [unblockSubset] using hr)
        (fun _ _ _ _ h ↦ (blockCoordEquiv hN).symm.injective h)
        (fun p hp ↦ ⟨blockCoordEquiv hN p, by simpa [unblockSubset] using hp, by simp⟩)
    rw [heq, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := (Finset.univ : Finset (Fin L))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp.2] at hp
        exact hp.1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h)
      (fun k hk ↦ ⟨(l, k), by simp [hk], rfl⟩)
  let allB : Finset (Fin L → Finset (Fin M)) :=
    Finset.univ.filter fun B ↦ weightPattern (min d M + 1) (fun l ↦ (B l).card) = f
  have hauto_card (B : Fin L → Finset (Fin M)) (hB : B ∈ allB) :
      ∑ l : Fin L, (B l).card = d ∧ ∀ l : Fin L, (B l).card < min d M + 1 := by
    rw [Finset.mem_filter] at hB
    have hfilt : (Finset.univ.filter fun l : Fin L ↦ (B l).card < min d M + 1).card = L := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun l : Fin L ↦ if h : (B l).card < min d M + 1 then
          (⟨(B l).card, h⟩ : Fin (min d M + 1)) else 0)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      trans ∑ v : Fin (min d M + 1), weightPattern (min d M + 1) (fun l ↦ (B l).card) v
      · refine Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card (Finset.ext fun l ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hl, hval⟩
          rw [dite_eq_left hl] at hval
          exact congrArg Fin.val hval
        · intro hval
          have hlt : (B l).card < min d M + 1 := hval ▸ v.2
          exact ⟨hlt, by rw [dite_eq_left hlt]; exact Fin.ext hval⟩
      · rw [hB.2, hf.1]
    have huniv := Finset.eq_univ_of_card _ (hfilt.trans (Fintype.card_fin L).symm)
    have hlt (l : Fin L) : (B l).card < min d M + 1 := by
      have hl : l ∈ Finset.univ.filter (fun l : Fin L ↦ (B l).card < min d M + 1) := by
        rw [huniv]; exact Finset.mem_univ l
      exact (Finset.mem_filter.mp hl).2
    refine ⟨?_, hlt⟩
    let g : Fin L → Fin (min d M + 1) := fun l ↦ ⟨(B l).card, hlt l⟩
    have hsum_d : ∑ v : Fin (min d M + 1), v.1 * #{ l : Fin L | g l = v } = d := by
      trans ∑ v : Fin (min d M + 1), v.1 * f v
      · refine Finset.sum_congr rfl fun v _ ↦ congrArg (v.1 * ·) ?_
        rw [← congrFun hB.2 v, weightPattern_apply]
        exact congrArg Finset.card (Finset.ext fun l ↦ by simp [g, Fin.ext_iff])
      · exact hf.2
    have hwt : ∑ v : Fin (min d M + 1), v.1 * #{ l : Fin L | g l = v } =
        ∑ v : Fin (min d M + 1), ∑ _ ∈ Finset.univ.filter (fun l : Fin L ↦ g l = v), v.1 :=
      Finset.sum_congr rfl fun v _ ↦ by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hsum_d, hwt, Finset.sum_fiberwise' (Finset.univ : Finset (Fin L)) g Fin.val]
  have hbij_S :
      #{ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d |
          weightPattern (min d M + 1) (blockCardVec hN S) = f } = allB.card :=
    Finset.card_bij (fun S _ ↦ blockSubset S)
      (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hcards : (fun l ↦ (blockSubset S l).card) = blockCardVec hN S :=
          funext fun l ↦ (blockCardVec_apply hN S l).symm
        rw [hcards]
        exact (Finset.mem_filter.mp hS).2⟩)
      (fun S₁ _ S₂ _ h ↦ by rw [← hub S₁, ← hub S₂, h])
      (fun B hB ↦ ⟨unblockSubset B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (hcard_unblock B).trans (hauto_card B hB).1⟩, by
          change weightPattern (min d M + 1) (fun l ↦ (blockSubset (unblockSubset B) l).card) = f
          rw [hbu B]; exact (Finset.mem_filter.mp hB).2⟩, hbu B⟩)
  rw [hbij_S]
  let Wf : Finset (Fin L → Fin (min d M + 1)) :=
    Finset.univ.filter fun w ↦ (fun v : Fin (min d M + 1) ↦ #{ l : Fin L | w l = v }) = f
  let toW (B : Fin L → Finset (Fin M)) : Fin L → Fin (min d M + 1) :=
    fun l ↦ if h : (B l).card < min d M + 1 then ⟨(B l).card, h⟩ else 0
  have hmaps_W : ∀ B ∈ allB, toW B ∈ Wf := fun B hB ↦ by
    have hlt := (hauto_card B hB).2
    rw [Finset.mem_filter] at hB
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun v ↦ ?_⟩
    rw [← congrFun hB.2 v, weightPattern_apply]
    exact congrArg Finset.card (Finset.ext fun l ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [toW]
      rw [dite_eq_left (hlt l), Fin.ext_iff])
  rw [Finset.card_eq_sum_card_fiberwise hmaps_W]
  have hfib_card (w : Fin L → Fin (min d M + 1)) (hw : w ∈ Wf) :
      #{ B ∈ allB | toW B = w } = ∏ v : Fin (min d M + 1), (Nat.choose M v.1) ^ f v := by
    rw [Finset.mem_filter] at hw
    let box : Finset (Fin L → Finset (Fin M)) :=
      Fintype.piFinset fun l : Fin L ↦ (Finset.univ : Finset (Fin M)).powersetCard (w l).1
    have hbox_eq : allB.filter (fun B ↦ toW B = w) = box := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, allB, box, Fintype.mem_piFinset,
        Finset.mem_powersetCard, Finset.subset_univ]
      refine ⟨fun ⟨hpat, htoW⟩ l ↦ ?_, fun hcard ↦ ⟨funext fun v ↦ ?_, funext fun l ↦ ?_⟩⟩
      · have hlt := (hauto_card B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpat⟩)).2 l
        have hval := congrArg Fin.val (congrFun htoW l)
        dsimp only [toW] at hval
        rwa [dite_eq_left hlt] at hval
      · rw [weightPattern_apply, ← congrFun hw.2 v]
        exact congrArg Finset.card (Finset.ext fun l ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hcard l, Fin.ext_iff])
      · dsimp only [toW]
        rw [dite_eq_left (by rw [hcard l]; exact (w l).2)]
        exact Fin.ext (hcard l)
    rw [hbox_eq, Fintype.card_piFinset]
    have hprod_choose : ∏ l : Fin L, ((Finset.univ : Finset (Fin M)).powersetCard (w l).1).card =
        ∏ l : Fin L, Nat.choose M (w l).1 :=
      Finset.prod_congr rfl fun l _ ↦ by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hprod_choose,
      ← Finset.prod_fiberwise' (Finset.univ : Finset (Fin L)) w (fun v ↦ M.choose v.1)]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [Finset.prod_const, congrFun hw.2 v]
  rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
  exact congrArg (· * _) (card_fun_weightPattern_eq (min d M + 1) L f hf.1)

/-- Exact uniform-interleaving permutation count for weight pattern `f` (Eq. (32)). -/
theorem card_perm_blockWeightPattern_eq {L M N d : ℕ} (hN : L * M = N)
    {c : Fin N → ZMod 2} (hc : hammingNorm c = d)
    {f : Fin (min d M + 1) → ℕ} (hf : f ∈ validWeightPatterns L M d) :
    #{ π : Equiv.Perm (Fin N) | blockWeightPattern hN d (interleavedWord π c) = f } =
      Nat.factorial d * Nat.factorial (N - d) * Nat.multinomial Finset.univ f *
        ∏ v : Fin (min d M + 1), (Nat.choose M v.1) ^ f v := by
  classical
  let P := Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
    blockWeightPattern hN d (interleavedWord π c) = f
  let Tf := ((Finset.univ : Finset (Fin N)).powersetCard d).filter fun S ↦
    weightPattern (min d M + 1) (blockCardVec hN S) = f
  have hmaps : ∀ π ∈ P, wordSupport (interleavedWord π c) ∈ Tf := fun π hπ ↦ by
    rw [Finset.mem_filter] at hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [card_wordSupport_eq_hammingNorm, hammingNorm_interleavedWord, hc]⟩,
      by rw [blockCardVec_wordSupport]; exact hπ.2⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hS_card (S : Finset (Fin N)) (hS : S ∈ Tf) :
      #{ π ∈ P | wordSupport (interleavedWord π c) = S } =
        Nat.factorial d * Nat.factorial (N - d) := by
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    have hfilt : P.filter (fun π ↦ wordSupport (interleavedWord π c) = S) =
        Finset.univ.filter (fun π ↦ wordSupport (interleavedWord π c) = S) := by
      ext π
      refine ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩,
        fun h ↦ ?_⟩
      have hsup := (Finset.mem_filter.mp h).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsup⟩
      rw [blockWeightPattern_def, ← blockCardVec_wordSupport hN, hsup]
      exact hS.2
    rw [hfilt, card_perm_wordSupport_eq c S (hS.1.2.trans hc.symm), hc]
  rw [show #{ π : Equiv.Perm (Fin N) | blockWeightPattern hN d (interleavedWord π c) = f } =
      P.card by rfl, hfib, Finset.sum_congr rfl hS_card, Finset.sum_const, smul_eq_mul,
    card_powersetCard_weightPattern_eq hN hf]
  ring

/-- Uniform-interleaving probability identity (Eq. (32)): the fraction of permutations `π`
producing weight pattern `f` equals `fadingPatternProb L M N d f`. -/
theorem prob_perm_blockWeightPattern_eq {L M N d : ℕ} (hN : L * M = N)
    {c : Fin N → ZMod 2} (hc : hammingNorm c = d)
    {f : Fin (min d M + 1) → ℕ} (hf : f ∈ validWeightPatterns L M d) :
    (#{ π : Equiv.Perm (Fin N) | blockWeightPattern hN d (interleavedWord π c) = f } : ℝ) /
        (Nat.factorial N : ℝ) = fadingPatternProb L M N d f := by
  have hdN : d ≤ N := by rw [← hc]; simpa using hammingNorm_le_card_fintype (x := c)
  have hfact := Nat.choose_mul_factorial_mul_factorial hdN
  have hNpos : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hchpos : (Nat.choose N d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdN).ne'
  rw [card_perm_blockWeightPattern_eq hN hc hf, fadingPatternProb_eq_prod_choose,
    fadingPatternBinom_def]
  push_cast
  rw [mul_div_assoc', div_eq_div_iff hNpos hchpos]
  have hfactR : (Nat.choose N d : ℝ) * (d.factorial : ℝ) * ((N - d).factorial : ℝ) =
      (N.factorial : ℝ) := by exact_mod_cast hfact
  calc ((d.factorial : ℝ) * ((N - d).factorial : ℝ) * (Nat.multinomial Finset.univ f : ℝ) *
          ∏ v : Fin (min d M + 1), (Nat.choose M v.1 : ℝ) ^ f v) * (Nat.choose N d : ℝ)
      = ((Nat.choose N d : ℝ) * (d.factorial : ℝ) * ((N - d).factorial : ℝ)) *
          ((Nat.multinomial Finset.univ f : ℝ) *
            ∏ v : Fin (min d M + 1), (Nat.choose M v.1 : ℝ) ^ f v) := by ring
    _ = _ := by rw [hfactR]; ring

/-- Normalization of `fadingPatternProb` over all valid weight patterns for `d ≤ N`. -/
theorem sum_fadingPatternProb_eq_one {L M N d : ℕ} (hN : L * M = N) (hd : d ≤ N) :
    ∑ f ∈ validWeightPatterns L M d, fadingPatternProb L M N d f = 1 := by
  let c : Fin N → ZMod 2 := fun i ↦ if i.1 < d then 1 else 0
  have hc : hammingNorm c = d := by
    rw [hammingNorm]
    have hfilt : (Finset.univ.filter fun i : Fin N ↦ c i ≠ 0).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range d := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range, c]
      exact ⟨fun ⟨i, hi, heq⟩ ↦ by subst heq; by_contra! hle; simp [not_lt.mpr hle] at hi,
        fun hm ↦ ⟨⟨m, hm.trans_le hd⟩, by simp [hm], rfl⟩⟩
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hfilt, Finset.card_range]
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
      blockWeightPattern hN d (interleavedWord π c) ∈ validWeightPatterns L M d :=
    fun π _ ↦ blockWeightPattern_mem_validWeightPatterns hN
      ((hammingNorm_interleavedWord π c).trans hc)
  have htot := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at htot
  have hNpos : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  calc ∑ f ∈ validWeightPatterns L M d, fadingPatternProb L M N d f
      = ∑ f ∈ validWeightPatterns L M d,
          (#{ π : Equiv.Perm (Fin N) | blockWeightPattern hN d (interleavedWord π c) = f } : ℝ) /
            (Nat.factorial N : ℝ) :=
          Finset.sum_congr rfl fun f hf ↦ (prob_perm_blockWeightPattern_eq hN hc hf).symm
    _ = (∑ f ∈ validWeightPatterns L M d,
          (#{ π : Equiv.Perm (Fin N) |
            blockWeightPattern hN d (interleavedWord π c) = f } : ℝ)) /
          (Nat.factorial N : ℝ) := (Finset.sum_div _ _ _).symm
    _ = (Nat.factorial N : ℝ) / (Nat.factorial N : ℝ) := by
          congr 1; exact_mod_cast htot.symm
    _ = 1 := div_self hNpos

/-! ### 3. Random Mapping Upper Bounds (Theorem 4 and Corollary 3) -/

/-- Random-mapping polarized channel error probability averaged uniformly over all `N!`
interleaving permutations $\Pi$. -/
noncomputable def randomMappingPolarizedErrorProb {n L M : ℕ} (hN : L * M = 2 ^ n)
    (Es N0 : ℝ) (j : Fin (2 ^ n)) : ℝ :=
  ((Nat.factorial (2 ^ n) : ℝ)⁻¹) *
    ∑ perm : Equiv.Perm (Fin (2 ^ n)), interleavedPolarizedErrorProb hN perm Es N0 j

/-- Definitional formula for `randomMappingPolarizedErrorProb`. -/
theorem randomMappingPolarizedErrorProb_def {n L M : ℕ} (hN : L * M = 2 ^ n)
    (Es N0 : ℝ) (j : Fin (2 ^ n)) :
    randomMappingPolarizedErrorProb hN Es N0 j =
      ((Nat.factorial (2 ^ n) : ℝ)⁻¹) *
        ∑ perm : Equiv.Perm (Fin (2 ^ n)), interleavedPolarizedErrorProb hN perm Es N0 j := by rfl

/-- Random-mapping SC block error probability $P_e(N, K, \mathcal{A})$ averaged uniformly over
all `N!` interleaving permutations $\Pi$. -/
noncomputable def randomMappingScBlockErrorProb {n L M : ℕ} (hN : L * M = 2 ^ n)
    (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ) : ℝ :=
  ((Nat.factorial (2 ^ n) : ℝ)⁻¹) *
    ∑ perm : Equiv.Perm (Fin (2 ^ n)), interleavedScBlockErrorProb hN perm A Es N0

/-- Definitional formula for `randomMappingScBlockErrorProb`. -/
theorem randomMappingScBlockErrorProb_def {n L M : ℕ} (hN : L * M = 2 ^ n)
    (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ) :
    randomMappingScBlockErrorProb hN A Es N0 =
      ((Nat.factorial (2 ^ n) : ℝ)⁻¹) *
        ∑ perm : Equiv.Perm (Fin (2 ^ n)), interleavedScBlockErrorProb hN perm A Es N0 := by rfl

private lemma prod_blockWeightVec_eq_pattern {M' : Type*} [CommMonoid M'] {L M N d : ℕ}
    (hN : L * M = N) {x : Fin N → ZMod 2} (hx : hammingNorm x = d) (g : ℕ → M') (hg0 : g 0 = 1) :
    ∏ l : Fin L, g (blockWeightVec hN x l) =
      ∏ v : Fin (min d M + 1),
        if v.1 = 0 then 1 else (g v.1) ^ (blockWeightPattern hN d x v) := by
  let phi : Fin L → Fin (min d M + 1) :=
    fun l ↦ ⟨blockWeightVec hN x l, blockWeightVec_lt_min_succ hN hx l⟩
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := phi)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hfilt : Finset.univ.filter (fun l : Fin L ↦ phi l = v) =
      Finset.univ.filter (fun l : Fin L ↦ blockWeightVec hN x l = v.1) :=
    Finset.ext fun l ↦ by simp [phi, Fin.ext_iff]
  rw [hfilt, Finset.prod_congr rfl (fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]),
    Finset.prod_const, blockWeightPattern_apply]
  split_ifs with hv0
  · simp [hv0, hg0]
  · rfl

/-- **Eq. (30)** (line 553): grouping the conditional PEP Chernoff bound
over fading blocks sharing the same block Hamming weight `v`. -/
theorem condPEP_zero_le_prod_exp_pattern {L M N d : ℕ} (hN : L * M = N) {Es N0 : ℝ}
    (hEs : 0 ≤ Es) (hN0 : 0 < N0) (α : Fin L → ℝ) {c : Fin N → ZMod 2}
    (hc : hammingNorm c = d) :
    condPEP hN Es N0 α 0 c ≤
      ∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else
        ∏ l ∈ Finset.univ.filter (fun l : Fin L ↦ blockWeightVec hN c l = v.1),
          Real.exp (-(α l) ^ 2 * (v.1 : ℝ) * (Es / N0)) := by
  have h1 := condPEP_le_prod_exp hN hEs hN0 α 0 c
  rw [blockHammingDistVec_zero_left] at h1
  refine h1.trans (le_of_eq ?_)
  let phi : Fin L → Fin (min d M + 1) :=
    fun l ↦ ⟨blockWeightVec hN c l, blockWeightVec_lt_min_succ hN hc l⟩
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := phi)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun l ↦ Real.exp (-(α l) ^ 2 * (blockWeightVec hN c l : ℝ) * (Es / N0)))]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hfilt : Finset.univ.filter (fun l : Fin L ↦ phi l = v) =
      Finset.univ.filter (fun l : Fin L ↦ blockWeightVec hN c l = v.1) :=
    Finset.ext fun l ↦ by simp [phi, Fin.ext_iff]
  rw [hfilt]
  split_ifs with hv0
  · exact Finset.prod_eq_one fun l hl ↦ by
      have hbv : blockWeightVec hN c l = 0 := (Finset.mem_filter.mp hl).2.trans hv0
      rw [hbv]
      simp
  · exact Finset.prod_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]

/-- **Eq. (31)** (line 558): Rayleigh-averaged PEP bound in terms of the
weight pattern `blockWeightPattern hN d c`. -/
theorem avgPEP_zero_le_prod_inv_pattern {L M N d : ℕ} (hN : L * M = N) {Es N0 : ℝ}
    (hEs : 0 ≤ Es) (hN0 : 0 < N0) {c : Fin N → ZMod 2} (hc : hammingNorm c = d) :
    avgPEP hN Es N0 0 c ≤
      ∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else
        (1 / (1 + (v.1 : ℝ) * (Es / N0))) ^ (blockWeightPattern hN d c v) := by
  refine (avgPEP_zero_le_prod_inv hN hEs hN0 c).trans (le_of_eq ?_)
  exact prod_blockWeightVec_eq_pattern hN hc
    (fun w : ℕ ↦ (1 : ℝ) / (1 + (w : ℝ) * (Es / N0))) (by simp)

/-- **Theorem 4** (Eq. (28)): random-mapping upper bound on
$P(W_N^{(i)})$ summed over weight `d ∈ [d_min, N]` and valid weight patterns
`f ∈ validWeightPatterns L M d`. -/
theorem randomMappingPolarizedErrorProb_le {n L M : ℕ} (hN : L * M = 2 ^ n)
    {Es N0 : ℝ} (hEs : 0 ≤ Es) (hN0 : 0 < N0) (j : Fin (2 ^ n)) :
    randomMappingPolarizedErrorProb hN Es N0 j ≤
      ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n),
        ∑ f ∈ validWeightPatterns L M d,
          (polarSpectrum n j d : ℝ) * fadingPatternProb L M (2 ^ n) d f *
            ∏ v : Fin (min d M + 1),
              if v.1 = 0 then 1 else (1 / ((v.1 : ℝ) * (Es / N0) + 1)) ^ (f v) := by
  let D : Finset (Fin (2 ^ n) → ZMod 2) := (Set.toFinite (polarCosetSubcode n j)).toFinset
  let term : (Fin (2 ^ n) → ZMod 2) → Equiv.Perm (Fin (2 ^ n)) → ℝ := fun c perm ↦
    ∏ l : Fin L, (1 / ((blockWeightVec hN (interleavedWord perm c) l : ℝ) * (Es / N0) + 1))
  have hstep1 : randomMappingPolarizedErrorProb hN Es N0 j ≤
      ((Nat.factorial (2 ^ n) : ℝ)⁻¹) *
        ∑ perm : Equiv.Perm (Fin (2 ^ n)), ∑ c ∈ D, term c perm := by
    rw [randomMappingPolarizedErrorProb_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun perm _ ↦
        interleavedPolarizedErrorProb_le_sum_prod_inv hN perm hEs hN0 j)
      (by positivity)
  refine hstep1.trans (le_of_eq ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  have hmaps_D : ∀ c ∈ D, hammingNorm c ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n) :=
    fun c hc ↦ Finset.mem_Icc.mpr
      ⟨polarSubcodeMinWeight_le_of_mem ((Set.Finite.mem_toFinset _).mp hc),
       by simpa using hammingNorm_le_card_fintype (x := c)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_D]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hc_term (c : Fin (2 ^ n) → ZMod 2) (hc : hammingNorm c = d) :
      ((Nat.factorial (2 ^ n) : ℝ)⁻¹) * ∑ perm : Equiv.Perm (Fin (2 ^ n)), term c perm =
        ∑ f ∈ validWeightPatterns L M d, fadingPatternProb L M (2 ^ n) d f *
          ∏ v : Fin (min d M + 1),
            if v.1 = 0 then 1 else (1 / ((v.1 : ℝ) * (Es / N0) + 1)) ^ (f v) := by
    have hmaps_P : ∀ perm ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 ^ n)))),
        blockWeightPattern hN d (interleavedWord perm c) ∈ validWeightPatterns L M d :=
      fun perm _ ↦ blockWeightPattern_mem_validWeightPatterns hN
        ((hammingNorm_interleavedWord perm c).trans hc)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hperm_val (perm : Equiv.Perm (Fin (2 ^ n)))
        (hperm : blockWeightPattern hN d (interleavedWord perm c) = f) :
        term c perm = ∏ v : Fin (min d M + 1),
          if v.1 = 0 then 1 else (1 / ((v.1 : ℝ) * (Es / N0) + 1)) ^ (f v) := by
      have hc' := (hammingNorm_interleavedWord perm c).trans hc
      simpa [term, hperm] using prod_blockWeightVec_eq_pattern hN hc'
        (fun w : ℕ ↦ (1 : ℝ) / ((w : ℝ) * (Es / N0) + 1)) (by simp)
    rw [Finset.sum_congr rfl (fun perm hperm ↦ hperm_val perm (Finset.mem_filter.mp hperm).2),
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_eq_div,
      prob_perm_blockWeightPattern_eq hN hc hf]
  rw [Finset.sum_congr rfl (fun c hc ↦ hc_term c (Finset.mem_filter.mp hc).2),
    Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, polarSpectrum_def,
    Set.weightDistribution_eq_card_filter (Set.toFinite _)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  change (#{ c ∈ D | hammingNorm c = d } : ℝ) * _ = _
  ring

/-- **Theorem 4** (Eq. (28)), nested-sum constrained form over
$F \in [\lceil d/M \rceil, \min(d, L)]$ and sequential upper bounds `patternUpperBound`. -/
theorem randomMappingPolarizedErrorProb_le_constrained {n L M : ℕ} (hN : L * M = 2 ^ n)
    {Es N0 : ℝ} (hEs : 0 ≤ Es) (hN0 : 0 < N0) (j : Fin (2 ^ n)) :
    randomMappingPolarizedErrorProb hN Es N0 j ≤
      ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n),
        ∑ F ∈ Finset.Icc (d ⌈/⌉ M) (min d L),
          ∑ f ∈ constrainedWeightPatterns L M d F,
            (polarSpectrum n j d : ℝ) * fadingPatternProb L M (2 ^ n) d f *
              ∏ v : Fin (min d M + 1),
                if v.1 = 0 then 1 else (1 / ((v.1 : ℝ) * (Es / N0) + 1)) ^ (f v) := by
  have hM : 0 < M := Nat.pos_of_mul_pos_left (by rw [hN]; exact Nat.two_pow_pos n)
  refine (randomMappingPolarizedErrorProb_le hN hEs hN0 j).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun d _ ↦ sum_validWeightPatterns_eq_sum_constrained hM _

/-- Boundary witness for Eq. (28) (line 539): at `n = 2, L = 2, M = 2`,
`polarCosetSubcode 2 0` contains a codeword of weight `d = 3` (`0 < polarSpectrum 2 0 3`), so
the paper's outer range `F ∈ [⌈3/2⌉, 3]` reaches `F = 3 > L = 2`, for which `f 0 = L - F`
would be negative and no valid pattern exists (`min 3 2 = 2`). -/
theorem eq34_upper_bound_exceeds_L_example :
    0 < polarSpectrum 2 0 3 ∧ 2 < 3 ∧
      3 ∈ Finset.Icc (3 ⌈/⌉ 2) 3 ∧
      (∀ f : Fin (min 3 2 + 1) → ℕ, ¬ (IsValidWeightPattern 2 2 3 f ∧ 2 - f 0 = 3)) := by
  let u : Fin 4 → ZMod 2 := ![1, 1, 1, 0]
  let c : Fin 4 → ZMod 2 := u ᵥ* polarMatrix 2
  have hc_mem : c ∈ polarCosetSubcode 2 0 := by
    rw [mem_polarCosetSubcode_iff_exists_vecMul]
    exact ⟨u, fun r (hr : r.1 < (0 : Fin 4).1) ↦ absurd hr (Nat.not_lt_zero _), rfl, rfl⟩
  have hc_eq : c = ![1, 1, 1, 0] := by
    ext k
    fin_cases k <;>
      · simp only [c, u, Matrix.vecMul, dotProduct, Fin.sum_univ_four, polarMatrix_apply,
          Fin.prod_univ_two, arikanKernel_apply, bitIndexEquiv_apply]
        decide
  have hwt : hammingNorm c = 3 := by rw [hc_eq]; decide
  refine ⟨?_, by omega, ?_, fun f ⟨_, hsub⟩ ↦ by omega⟩
  · rw [polarSpectrum_def]
    exact Nat.pos_of_ne_zero ((Set.weightDistribution_ne_zero_iff
      (Set.toFinite (polarCosetSubcode 2 0))).mpr ⟨c, hc_mem, hwt⟩)
  · rw [Finset.mem_Icc, Nat.ceilDiv_eq_add_pred_div]
    norm_num

/-- **Corollary 3** (Eq. (33)): random-mapping upper bound
on the SC block error probability $P_e(N, K, \mathcal{A})$. -/
theorem randomMappingScBlockErrorProb_le {n L M : ℕ} (hN : L * M = 2 ^ n)
    (A : Finset (Fin (2 ^ n))) {Es N0 : ℝ} (hEs : 0 ≤ Es) (hN0 : 0 < N0) :
    randomMappingScBlockErrorProb hN A Es N0 ≤
      ∑ j ∈ A, ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n),
        ∑ f ∈ validWeightPatterns L M d,
          (polarSpectrum n j d : ℝ) * fadingPatternProb L M (2 ^ n) d f *
            ∏ v : Fin (min d M + 1),
              if v.1 = 0 then 1 else (1 / (1 + (v.1 : ℝ) * (Es / N0))) ^ (f v) := by
  have havg : randomMappingScBlockErrorProb hN A Es N0 ≤
      ∑ j ∈ A, randomMappingPolarizedErrorProb hN Es N0 j := by
    rw [randomMappingScBlockErrorProb_def]
    calc ((Nat.factorial (2 ^ n) : ℝ)⁻¹) *
          ∑ perm : Equiv.Perm (Fin (2 ^ n)), interleavedScBlockErrorProb hN perm A Es N0
        ≤ ((Nat.factorial (2 ^ n) : ℝ)⁻¹) *
            ∑ perm : Equiv.Perm (Fin (2 ^ n)),
              ∑ j ∈ A, interleavedPolarizedErrorProb hN perm Es N0 j :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun perm _ ↦ interleavedScBlockErrorProb_le_sum hN perm A Es N0)
            (by positivity)
      _ = ∑ j ∈ A, randomMappingPolarizedErrorProb hN Es N0 j := by
          rw [Finset.sum_comm, Finset.mul_sum]; rfl
  refine havg.trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (randomMappingPolarizedErrorProb_le hN hEs hN0 j).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  split_ifs with hv0
  · rfl
  · rw [add_comm ((v.1 : ℝ) * (Es / N0)) 1]

/-! ### 4. High-SNR Approximation and Optimal Uniform Pattern (Section V.B) -/

/-- **Eq. (34)** (lines 584–587): high-SNR bound on the weight-pattern
PEP product, showing diversity order `L - f 0`. -/
theorem avgPEP_pattern_bound_le_highSNR {L M d : ℕ} {f : Fin (min d M + 1) → ℕ}
    (hf : IsValidWeightPattern L M d f) {Es N0 : ℝ} (hEs : 0 < Es) (hN0 : 0 < N0) :
    (∏ v : Fin (min d M + 1),
        if v.1 = 0 then 1 else (1 / (1 + (v.1 : ℝ) * (Es / N0))) ^ (f v)) ≤
      (∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else ((v.1 : ℝ) ^ (f v)))⁻¹ *
        (Es / N0) ^ (-((L - f 0 : ℕ) : ℝ)) := by
  have hsnr : 0 < Es / N0 := div_pos hEs hN0
  have hstep : (∏ v : Fin (min d M + 1),
        if v.1 = 0 then 1 else (1 / (1 + (v.1 : ℝ) * (Es / N0))) ^ (f v)) ≤
      ∏ v : Fin (min d M + 1),
        if v.1 = 0 then 1 else (1 / ((v.1 : ℝ) * (Es / N0))) ^ (f v) := by
    refine Finset.prod_le_prod₀ (fun v _ ↦ by split_ifs <;> positivity) fun v _ ↦ ?_
    split_ifs with hv0
    · exact le_rfl
    · refine pow_le_pow_left₀ (by positivity) ?_ (f v)
      have hvpos : (0 : ℝ) < (v.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv0)
      exact one_div_le_one_div_of_le (mul_pos hvpos hsnr) (by linarith)
  refine hstep.trans (le_of_eq ?_)
  have hsplit : (∏ v : Fin (min d M + 1),
        if v.1 = 0 then 1 else (1 / ((v.1 : ℝ) * (Es / N0))) ^ (f v)) =
      (∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else ((v.1 : ℝ) ^ (f v))⁻¹) *
        (∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else ((Es / N0) ^ (f v))⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    split_ifs
    · ring
    · rw [one_div, mul_inv, mul_pow, inv_pow, inv_pow]
  have hsum_nz : ∑ v : Fin (min d M + 1), (if v.1 = 0 then 0 else f v) = L - f 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, zero_add]
    exact sum_succ_of_isValidWeightPattern hf
  have hpow_snr : (∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else ((Es / N0) ^ (f v))⁻¹) =
      (Es / N0) ^ (-((L - f 0 : ℕ) : ℝ)) := by
    have heq : (∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else ((Es / N0) ^ (f v))⁻¹) =
        ∏ v : Fin (min d M + 1), (Es / N0) ^ (-(if v.1 = 0 then 0 else f v : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      split_ifs with hv0
      · simp
      · rw [Real.rpow_neg hsnr.le, Real.rpow_natCast]
    rw [heq, ← Real.rpow_sum_of_pos hsnr]
    congr 1
    rw [Finset.sum_neg_distrib]
    congr 1
    exact_mod_cast hsum_nz
  have hinv_prod : (∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else ((v.1 : ℝ) ^ (f v))⁻¹) =
      (∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else (v.1 : ℝ) ^ (f v))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  rw [hsplit, hinv_prod, hpow_snr]

/-- Combined Eq. (31) and Eq. (34) high-SNR bound on `avgPEP` for a fixed codeword pattern. -/
theorem avgPEP_zero_le_highSNR_pattern {L M N d : ℕ} (hN : L * M = N)
    {Es N0 : ℝ} (hEs : 0 < Es) (hN0 : 0 < N0) {c : Fin N → ZMod 2} (hc : hammingNorm c = d) :
    avgPEP hN Es N0 0 c ≤
      (∏ v : Fin (min d M + 1),
          if v.1 = 0 then 1 else ((v.1 : ℝ) ^ (blockWeightPattern hN d c v)))⁻¹ *
        (Es / N0) ^ (-((L - blockWeightPattern hN d c 0 : ℕ) : ℝ)) := by
  have hf : IsValidWeightPattern L M d (blockWeightPattern hN d c) :=
    mem_validWeightPatterns_iff.mp (blockWeightPattern_mem_validWeightPatterns hN hc)
  exact (avgPEP_zero_le_prod_inv_pattern hN hEs.le hN0 hc).trans
    (avgPEP_pattern_bound_le_highSNR hf hEs hN0)

private lemma amgm_pattern_data {L M d : ℕ} (hL : 0 < L) {f : Fin (min d M + 1) → ℕ}
    (hf : IsValidWeightPattern L M d f) (hf0 : f 0 = 0) :
    (∑ v ∈ Finset.univ.erase (0 : Fin (min d M + 1)), f v = L) ∧
      (∑ v ∈ Finset.univ.erase (0 : Fin (min d M + 1)), (f v : ℝ) / (L : ℝ) = 1) ∧
      (∑ v ∈ Finset.univ.erase (0 : Fin (min d M + 1)),
        ((f v : ℝ) / (L : ℝ)) * (v.1 : ℝ) = (d : ℝ) / L) ∧
      ((∏ v ∈ Finset.univ.erase (0 : Fin (min d M + 1)),
        (v.1 : ℝ) ^ ((f v : ℝ) / (L : ℝ))) ^ L =
        ∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else (v.1 : ℝ) ^ (f v)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let s : Finset (Fin (min d M + 1)) := Finset.univ.erase 0
  have hsum_s : ∑ v ∈ s, f v = L := by
    have h := hf.1
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0), hf0, zero_add] at h
    exact h
  have hw_sum : ∑ v ∈ s, (f v : ℝ) / (L : ℝ) = 1 := by
    rw [← Finset.sum_div]
    have hcast : ∑ v ∈ s, (f v : ℝ) = (L : ℝ) := by exact_mod_cast hsum_s
    rw [hcast, div_self hLpos.ne']
  have hsum_d : ∑ v ∈ s, ((f v : ℝ) / (L : ℝ)) * (v.1 : ℝ) = (d : ℝ) / L := by
    have hd : ∑ v ∈ s, v.1 * f v = d := by
      have h := hf.2
      rw [← Finset.add_sum_erase Finset.univ (fun v ↦ v.1 * f v) (Finset.mem_univ 0),
        Fin.val_zero, zero_mul, zero_add] at h
      exact h
    have heq : ∑ v ∈ s, ((f v : ℝ) / (L : ℝ)) * (v.1 : ℝ) =
        (∑ v ∈ s, ((v.1 * f v : ℕ) : ℝ)) / L := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ ↦ by push_cast; ring
    rw [heq]
    exact congrArg (· / (L : ℝ)) (by exact_mod_cast hd)
  have hlhs : (∏ v ∈ s, (v.1 : ℝ) ^ ((f v : ℝ) / (L : ℝ))) ^ L =
      ∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else (v.1 : ℝ) ^ (f v) := by
    rw [← Finset.prod_pow]
    have hprod_s : ∏ v ∈ s, ((v.1 : ℝ) ^ ((f v : ℝ) / (L : ℝ))) ^ L =
        ∏ v ∈ s, (v.1 : ℝ) ^ (f v) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        div_mul_cancel₀ _ hLpos.ne', Real.rpow_natCast]
    rw [hprod_s, ← Finset.mul_prod_erase Finset.univ (fun v : Fin (min d M + 1) ↦
      if v.1 = 0 then 1 else (v.1 : ℝ) ^ (f v)) (Finset.mem_univ 0), Fin.val_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    exact (ite_eq_right_iff.mpr fun h0 ↦ absurd (Fin.ext h0) (Finset.mem_erase.mp hv).1).symm
  exact ⟨hsum_s, hw_sum, hsum_d, hlhs⟩

/-- AM-GM product-distance upper bound for full-diversity (`f 0 = 0`) weight patterns:
$\prod_{v=1}^w v^{f_v} \le (d / L)^L$. -/
theorem prod_pattern_le_div_pow {L M d : ℕ} (hL : 0 < L) {f : Fin (min d M + 1) → ℕ}
    (hf : IsValidWeightPattern L M d f) (hf0 : f 0 = 0) :
    (∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else (v.1 : ℝ) ^ (f v)) ≤ ((d : ℝ) / L) ^ L := by
  obtain ⟨_, hw_sum, hsum_d, hlhs⟩ := amgm_pattern_data hL hf hf0
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ.erase 0)
    (fun v ↦ (f v : ℝ) / (L : ℝ)) (fun v ↦ (v.1 : ℝ))
    (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ Nat.cast_nonneg _)
  rw [hsum_d] at hamgm
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hamgm L
  rwa [hlhs] at hpow

/-- `Icc 1 w` real-exponent formulation of `prod_pattern_le_div_pow`. -/
theorem prod_Icc_pattern_le_div_pow {L M d : ℕ} (hL : 0 < L) {f : Fin (min d M + 1) → ℕ}
    (hf : IsValidWeightPattern L M d f) (hf0 : f 0 = 0) :
    (∏ v ∈ Finset.Icc 1 (min d M), (v : ℝ) ^ (patternCoord f v : ℝ)) ≤ ((d : ℝ) / L) ^ L := by
  have heq : (∏ v ∈ Finset.Icc 1 (min d M), (v : ℝ) ^ (patternCoord f v : ℝ)) =
      ∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else (v.1 : ℝ) ^ (f v) := by
    rw [Fin.prod_univ_succ, Fin.val_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
      prod_Icc_eq_prod_fin]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hval := patternCoord_val f v.succ
    rw [Fin.val_succ] at hval ⊢
    rw [hval, Real.rpow_natCast, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _))]
  rw [heq]
  exact prod_pattern_le_div_pow hL hf hf0

/-- Uniform weight pattern placing all `L` blocks at weight `d / L`. -/
def uniformWeightPattern (L M d : ℕ) : Fin (min d M + 1) → ℕ :=
  fun v ↦ if v.1 = d / L then L else 0

/-- Definitional formula for `uniformWeightPattern`. -/
theorem uniformWeightPattern_def (L M d : ℕ) :
    uniformWeightPattern L M d = fun v ↦ if v.1 = d / L then L else 0 := by rfl

@[simp, grind =]
theorem uniformWeightPattern_apply (L M d : ℕ) (v : Fin (min d M + 1)) :
    uniformWeightPattern L M d v = if v.1 = d / L then L else 0 := by rfl

/-- When `0 < L`, `L ∣ d`, and `d ≤ L * M`, `uniformWeightPattern L M d` is valid. -/
theorem uniformWeightPattern_mem_validWeightPatterns {L M d : ℕ} (hL : 0 < L)
    (hdvd : L ∣ d) (hdLM : d ≤ L * M) :
    uniformWeightPattern L M d ∈ validWeightPatterns L M d := by
  rw [mem_validWeightPatterns_iff, isValidWeightPattern_iff]
  have hq_le_M : d / L ≤ M := (Nat.div_le_iff_le_mul_add_pred hL).mpr (by omega)
  have hq_le_d : d / L ≤ d := Nat.div_le_self d L
  let q : Fin (min d M + 1) := ⟨d / L, by omega⟩
  have heq (v : Fin (min d M + 1)) : uniformWeightPattern L M d v = if v = q then L else 0 := by
    simp [uniformWeightPattern_apply, q, Fin.ext_iff]
  simp_rw [heq]
  refine ⟨by simp, ?_⟩
  rw [Finset.sum_eq_single q (fun v _ hv ↦ by simp [hv]) (fun h ↦ absurd (Finset.mem_univ q) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  simpa [q, mul_comm] using Nat.mul_div_cancel' hdvd

/-- When `0 < d` and `L ∣ d`, `uniformWeightPattern L M d` has zero weight-0 blocks
(`f 0 = 0`). -/
theorem uniformWeightPattern_zero_eq_zero {L M d : ℕ} (hd : 0 < d) (hdvd : L ∣ d) :
    uniformWeightPattern L M d 0 = 0 := by
  rw [uniformWeightPattern_apply, Fin.val_zero]
  have hq : d / L ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk] at hd h0
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp at hd
    · rw [Nat.mul_div_cancel_left k hL] at h0; subst h0; simp at hd
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hq)

/-- `uniformWeightPattern L M d` achieves exact equality $\prod v^{f_v} = (d / L)^L$. -/
theorem prod_uniformWeightPattern_eq {L M d : ℕ} (hL : 0 < L) (hd : 0 < d) (hdvd : L ∣ d)
    (hdLM : d ≤ L * M) :
    (∏ v : Fin (min d M + 1),
        if v.1 = 0 then 1 else (v.1 : ℝ) ^ (uniformWeightPattern L M d v)) =
      ((d : ℝ) / L) ^ L := by
  have hq_le_M : d / L ≤ M := (Nat.div_le_iff_le_mul_add_pred hL).mpr (by omega)
  have hq_le_d : d / L ≤ d := Nat.div_le_self d L
  let q : Fin (min d M + 1) := ⟨d / L, by omega⟩
  have hq_ne : q.1 ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hL.ne', Nat.le_of_dvd hd hdvd⟩
  rw [Finset.prod_eq_single q]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq_ne), uniformWeightPattern_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    congr 1
    obtain ⟨k, hk⟩ := hdvd
    have hq_eq : q.1 = k := by change d / L = k; rw [hk, Nat.mul_div_cancel_left k hL]
    rw [hq_eq, hk]
    push_cast
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hL.ne')]
  · intro v _ hv
    have hvq : v.1 ≠ d / L := fun h ↦ hv (Fin.ext h)
    split_ifs <;> simp [uniformWeightPattern_apply, hvq]
  · intro h; exact absurd (Finset.mem_univ q) h

/-- Exact equality characterization for AM-GM product distance: equality holds iff `L ∣ d` and `f`
is the uniform pattern `uniformWeightPattern L M d`. -/
theorem prod_pattern_eq_div_pow_iff {L M d : ℕ} (hL : 0 < L) {f : Fin (min d M + 1) → ℕ}
    (hf : IsValidWeightPattern L M d f) (hf0 : f 0 = 0) :
    (∏ v : Fin (min d M + 1), if v.1 = 0 then 1 else (v.1 : ℝ) ^ (f v)) = ((d : ℝ) / L) ^ L ↔
      L ∣ d ∧ f = uniformWeightPattern L M d := by
  have hd_pos : 0 < d := by
    by_contra! hd0
    have h0 : d = 0 := Nat.le_zero.mp hd0
    have hsum := hf.1
    have hf_zero : ∑ v : Fin (min d M + 1), f v = f 0 := by
      subst h0
      exact Finset.sum_eq_single 0
        (fun v _ hv ↦ absurd (Fin.ext (by have := v.2; omega)) hv)
        (fun h ↦ absurd (Finset.mem_univ 0) h)
    rw [hf_zero, hf0] at hsum
    omega
  have hdLM : d ≤ L * M := by
    calc d = ∑ v : Fin (min d M + 1), v.1 * f v := hf.2.symm
      _ ≤ ∑ v : Fin (min d M + 1), M * f v :=
          Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_right (f v) (by have := v.2; omega)
      _ = M * ∑ v : Fin (min d M + 1), f v := (Finset.mul_sum _ _ _).symm
      _ = L * M := by rw [hf.1, mul_comm]
  constructor
  · intro heq
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    let s : Finset (Fin (min d M + 1)) := Finset.univ.erase 0
    let w : Fin (min d M + 1) → ℝ := fun v ↦ (f v : ℝ) / (L : ℝ)
    let z : Fin (min d M + 1) → ℝ := fun v ↦ (v.1 : ℝ)
    obtain ⟨hsum_s, hw_sum, hsum_d, hlhs⟩ := amgm_pattern_data hL hf hf0
    have hpow_eq : (∏ v ∈ s, z v ^ w v) ^ L = (∑ v ∈ s, w v * z v) ^ L := by
      rw [hlhs, hsum_d, heq]
    have hgm_eq : ∏ v ∈ s, z v ^ w v = ∑ v ∈ s, w v * z v :=
      pow_left_inj₀ (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _))
        hL.ne' |>.mp hpow_eq
    have hconst := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' s w z
      (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ Nat.cast_nonneg _)).mp hgm_eq
    obtain ⟨v₀, hv₀s, hv₀ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hsum_s]; exact hL.ne' : ∑ v ∈ s, f v ≠ 0)
    have hv₀_eq : (v₀.1 : ℝ) = (d : ℝ) / L := by
      simpa [s, w, z, hsum_d] using
        hconst v₀ hv₀s (div_ne_zero (Nat.cast_ne_zero.mpr hv₀ne) hLpos.ne')
    have hdvd : L ∣ d := ⟨v₀.1, by
      exact_mod_cast (show (d : ℝ) = L * v₀.1 by rw [hv₀_eq, mul_div_cancel₀ _ hLpos.ne'])⟩
    have hv₀_val : v₀.1 = d / L := by
      obtain ⟨k, hk⟩ := hdvd
      have hk_eq : v₀.1 = k := by
        exact_mod_cast (show (v₀.1 : ℝ) = k by
          rw [hv₀_eq, hk]; push_cast; rw [mul_div_cancel_left₀ _ hLpos.ne'])
      rw [hk_eq]
      exact (Nat.mul_div_cancel_left k hL).symm.trans (congrArg (· / L) hk.symm)
    have hother (v : Fin (min d M + 1)) (hv : v ≠ v₀) : f v = 0 := by
      by_cases hv0 : v = 0
      · subst hv0; exact hf0
      · by_contra hfv
        have hv_eq : (v.1 : ℝ) = (v₀.1 : ℝ) := by
          simpa [s, w, z, hsum_d, hv₀_eq] using hconst v
            (Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ v⟩)
            (div_ne_zero (Nat.cast_ne_zero.mpr hfv) hLpos.ne')
        exact hv (Fin.ext (by exact_mod_cast hv_eq))
    have hfv₀ : f v₀ = L := by
      have hsum := hf.1
      rwa [Finset.sum_eq_single v₀ (fun v _ hv ↦ hother v hv)
        (fun h ↦ absurd (Finset.mem_univ v₀) h)] at hsum
    refine ⟨hdvd, funext fun v ↦ ?_⟩
    rw [uniformWeightPattern_apply]
    by_cases hv : v = v₀
    · subst hv; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv₀_val h), hfv₀]
    · rw [ite_eq_right_iff.mpr (fun hval ↦ absurd (Fin.ext (hval.trans hv₀_val.symm)) hv),
        hother v hv]
  · rintro ⟨hdvd, rfl⟩
    exact prod_uniformWeightPattern_eq hL hd_pos hdvd hdLM

end Papers.arxiv_2003_13320
