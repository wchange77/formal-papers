module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, "On Streaming Codes for
Simultaneously Correcting Burst and Random Erasures", arXiv:2405.06621 (v1),
https://arxiv.org/abs/2405.06621v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2405_06621.CyclicReciprocalMatrix
public import Papers.arxiv_2405_06621.TwoBurstBasic

import Mathlib.Algebra.Field.ZMod
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Minimum Distance Upper Bound for Cyclic Codes (`arXiv:2405.06621v1`)

Formalization of the cyclic-code minimum distance upper bound (Theorem 6) and its
burst-plus-random erasure characterization (Theorem 7) from Shobhit Bhatnagar, Biswadip
Chakraborty, and P. Vijay Kumar, *On Streaming Codes for Simultaneously Correcting Burst and Random
Erasures* (`arXiv:2405.06621v1`, `extended_v1.tex`, Section V,
lines 461–496), building on `Papers.arxiv_2405_06621.CyclicReciprocalMatrix`.

## Main declarations

* `Papers.arxiv_2405_06621.hammingMinDist_cyclicCode_le_sub_maxZeroRun`,
  `Papers.arxiv_2405_06621.hammingMinDist_cyclicCode_le_sub_maxZeroRun_of_dvd`,
  `Papers.arxiv_2405_06621.hammingMinDist_le_sub_maxZeroRun_of_isCyclicCode`:
  Theorem 6 for generator-polynomial
  codes and arbitrary `TauCeti.IsCyclicCode C`.
* `Papers.arxiv_2405_06621.cyclicCodeBurstSet`,
  `Papers.arxiv_2405_06621.isSubsetRecoverableFromCompl_cyclicCode_burst`,
  `Papers.arxiv_2405_06621.isSubsetRecoverableFromCompl_burst_of_isCyclicCode`,
  `Papers.arxiv_2405_06621.isSubsetRecoverableFromCompl_cyclicBurstSet_of_isCyclicCode`,
  `Papers.arxiv_2405_06621.hammingMinDist_cyclicCode_eq_sub_maxZeroRun_iff`,
  `Papers.arxiv_2405_06621.hammingMinDist_cyclicCode_eq_sub_maxZeroRun_iff_of_dvd`,
  `Papers.arxiv_2405_06621.hammingMinDist_eq_sub_maxZeroRun_iff_of_isCyclicCode`:
  burst-erasure recovery (line 486) and Theorem 7 (lines 488–496) for generator-polynomial codes
  and arbitrary `TauCeti.IsCyclicCode C`.
* Concrete `ZMod 2` witnesses: `Papers.arxiv_2405_06621.zmodTwoOrderFourCode`,
  `Papers.arxiv_2405_06621.hammingMinDist_zmodTwoOrderFourCode`,
  `Papers.arxiv_2405_06621.not_isMDS_zmodTwoOrderFourCode`,
  `Papers.arxiv_2405_06621.zmodTwoLengthSixCode`,
  `Papers.arxiv_2405_06621.hammingMinDist_zmodTwoLengthSixCode`.

## Source correspondence

* `extended_v1.tex` (`arXiv:2405.06621v1`):
  Section V (lines 461–496, Theorem 6, Theorem 7).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_06621

open Finset Polynomial InformationTheory PaperLib.InformationTheory
open scoped Matrix

/-! ### 1. Upper bound on cyclic-code minimum distance (Theorem 6) -/

section CyclicDistanceBound

variable {F : Type*} [Field F] [DecidableEq F]

private lemma ncard_lt_fin {n m : ℕ} (hm : m ≤ n) :
    ({c : Fin n | c.1 < m} : Set (Fin n)).ncard = m := by
  have hrange : Set.range (Fin.castLE hm) = {c : Fin n | c.1 < m} := by
    ext c
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact i.2
    · intro hc
      exact ⟨⟨c.1, hc⟩, rfl⟩
  rw [← hrange, Set.ncard_range_of_injective (Fin.castLE_injective hm), Nat.card_fin]

/-- Upper bound on the minimum Hamming distance of a cyclic code `TauCeti.cyclicCodeOfGenPoly n g`
with `0 < k < n`, `f * g = X ^ n - 1`, and `f.natDegree = k`:
`d ≤ (n - k + 1) - maxZeroRun f.reverse`. -/
theorem hammingMinDist_cyclicCode_le_sub_maxZeroRun {n k : ℕ} [NeZero n]
    (hk0 : 0 < k) (hkn : k < n) {f g : F[X]} (hfg : f * g = X ^ n - 1)
    (hfdeg : f.natDegree = k) :
    (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist ≤
      (n - k + 1) - maxZeroRun f.reverse := by
  let C := TauCeti.cyclicCodeOfGenPoly n g
  let h := f.reverse
  let H := cyclicReciprocalParityCheck n k h
  have hH : C.IsParityCheckMatrix H := isParityCheckMatrix_cyclicReciprocalParityCheck hfg hfdeg
  have hZ : maxZeroRun h < n - k := maxZeroRun_reverse_lt_sub hk0 hkn hfg hfdeg
  have hdeg : h.natDegree = k :=
    (TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one ⟨g, hfg.symm⟩).trans hfdeg
  have hc0 : h.coeff 0 ≠ 0 := coeff_zero_reverse_ne_zero_of_mul_eq hfg
  have hck : h.coeff k ≠ 0 := coeff_natDegree_reverse_ne_zero_of_mul_eq hfg hfdeg
  let m : ℕ := (n - k) - maxZeroRun h
  have hm_le : m ≤ n - k := Nat.sub_le (n - k) (maxZeroRun h)
  have hsle : (n - k) - m ≤ maxZeroRun h := by omega
  obtain ⟨j, hmj, hjzero⟩ :=
    (exists_col_zero_suffix_iff_le_maxZeroRun hk0 hdeg hc0 hck hm_le).mpr hsle
  have hj_span : H.col j ∈ Submodule.span F (H.col '' {c : Fin n | c.1 < m}) :=
    (mem_span_col_cyclicReciprocalParityCheck_lt_iff hc0 hm_le (H.col j)).mpr hjzero
  have hj_not_mem : j ∉ {c : Fin n | c.1 < m} := by
    simp only [Set.mem_ofPred_eq, not_lt]
    exact hmj
  have hdep : ¬ LinearIndepOn F H.col (insert j {c : Fin n | c.1 < m}) := by
    rw [linearIndepOn_insert hj_not_mem]
    exact fun hpair ↦ hpair.2 hj_span
  have hcard : (insert j {c : Fin n | c.1 < m}).ncard = (n - k + 1) - maxZeroRun h := by
    rw [Set.ncard_insert_of_notMem hj_not_mem (Set.toFinite _),
      ncard_lt_fin (hm_le.trans (Nat.sub_le n k))]
    omega
  obtain ⟨x, hxC, hx0, hwt⟩ :=
    (TauCeti.LinearCode.exists_ne_zero_mem_and_hammingNorm_le_iff hH
      ((n - k + 1) - maxZeroRun h)).mpr ⟨insert j {c : Fin n | c.1 < m}, hcard.le, hdep⟩
  exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0).trans hwt

/-- Upper bound on the minimum Hamming distance of `TauCeti.cyclicCodeOfGenPoly n g` expressed
directly in terms of `g ∣ X ^ n - 1` and `Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g)`. -/
theorem hammingMinDist_cyclicCode_le_sub_maxZeroRun_of_dvd {n : ℕ} [NeZero n] {g : F[X]}
    (hg : g ∣ X ^ n - 1)
    (hk0 : 0 < Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g))
    (hkn : Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) < n) :
    (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist ≤
      (n - Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) + 1) -
        maxZeroRun ((X ^ n - 1) / g).reverse := by
  let f : F[X] := (X ^ n - 1) / g
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg
  have hfg : f * g = X ^ n - 1 := by
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' hg0 hg
  have hf0 : f ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨g, hfg.symm⟩
  have hfdeg_sum : f.natDegree + g.natDegree = n := by
    rw [← Polynomial.natDegree_mul hf0 hg0, hfg, ← Polynomial.C_1,
      Polynomial.natDegree_X_pow_sub_C]
  have hdim : Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) = f.natDegree := by
    rw [TauCeti.finrank_cyclicCodeOfGenPoly hg]
    have hgn : g.natDegree ≤ n := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hg
    omega
  rw [hdim]
  exact hammingMinDist_cyclicCode_le_sub_maxZeroRun (hdim ▸ hk0) (hdim ▸ hkn) hfg rfl

/-- **Theorem 6 (`\label{thm:cyclic_dmin_bound}`, lines 464–470) for any
proper nonzero cyclic code `C`**: if `C : TauCeti.LinearCode F (Fin n)` satisfies
`TauCeti.IsCyclicCode C` with `0 < Module.finrank F C < n`, then
`d ≤ (n - Module.finrank F C + 1) - maxZeroRun (cyclicCodeReciprocalPoly hC)`. -/
theorem hammingMinDist_le_sub_maxZeroRun_of_isCyclicCode {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C)
    (hk0 : 0 < Module.finrank F C) (hkn : Module.finrank F C < n) :
    (C : Set (Fin n → F)).hammingMinDist ≤
      (n - Module.finrank F C + 1) - maxZeroRun (cyclicCodeReciprocalPoly hC) := by
  have hdim : Module.finrank F C = (cyclicCodeCheckPoly hC).natDegree :=
    (natDegree_cyclicCodeCheckPoly hC).symm
  conv_lhs => rw [← cyclicCodeOfGenPoly_cyclicCodeGenPoly hC]
  rw [hdim]
  exact hammingMinDist_cyclicCode_le_sub_maxZeroRun (hdim ▸ hk0) (hdim ▸ hkn)
    (cyclicCodeCheckPoly_mul_cyclicCodeGenPoly hC) rfl

end CyclicDistanceBound

/-! ### 2. Burst erasure recovery and equality characterization (Theorem 7) -/

section BurstAndCharacterization

/-- Contiguous burst erasure pattern `{i : Fin n | i₀ ≤ i.1 ∧ i.1 < i₀ + L}` of length `L`
starting at index `i₀`. -/
def cyclicCodeBurstSet (n i₀ L : ℕ) : Set (Fin n) :=
  {i : Fin n | i₀ ≤ i.1 ∧ i.1 < i₀ + L}

/-- Defining equation for `cyclicCodeBurstSet`. -/
theorem cyclicCodeBurstSet_def (n i₀ L : ℕ) :
    cyclicCodeBurstSet n i₀ L = {i : Fin n | i₀ ≤ i.1 ∧ i.1 < i₀ + L} :=
  rfl

/-- Membership characterization for `cyclicCodeBurstSet`. -/
@[simp, grind =]
theorem mem_cyclicCodeBurstSet {n i₀ L : ℕ} {i : Fin n} :
    i ∈ cyclicCodeBurstSet n i₀ L ↔ i₀ ≤ i.1 ∧ i.1 < i₀ + L :=
  Iff.rfl

/-- Zero-offset `cyclicCodeBurstSet n 0 L` equals `{i : Fin n | i.1 < L}`. -/
theorem cyclicCodeBurstSet_zero_left (n L : ℕ) :
    cyclicCodeBurstSet n 0 L = {i : Fin n | i.1 < L} := by
  ext i
  simp [cyclicCodeBurstSet]

/-- Cardinality of a non-wrapping burst `cyclicCodeBurstSet n i₀ L` (`i₀ + L ≤ n`). -/
theorem ncard_cyclicCodeBurstSet {n i₀ L : ℕ} (hiL : i₀ + L ≤ n) :
    (cyclicCodeBurstSet n i₀ L).ncard = L := by
  let φ : Fin L → Fin n := fun r ↦ ⟨i₀ + r.1, by have := r.2; omega⟩
  have hφ_inj : Function.Injective φ := fun r₁ r₂ hr ↦ Fin.ext (by
    have hval := congr_arg Fin.val hr
    dsimp only [φ] at hval
    omega)
  have hrange : Set.range φ = cyclicCodeBurstSet n i₀ L := by
    ext i
    simp only [Set.mem_range, mem_cyclicCodeBurstSet]
    constructor
    · rintro ⟨r, rfl⟩
      dsimp only [φ]
      exact ⟨Nat.le_add_right i₀ r.1, by have := r.2; omega⟩
    · rintro ⟨hi0, hilt⟩
      exact ⟨⟨i.1 - i₀, by omega⟩, Fin.ext (by dsimp [φ]; omega)⟩
  rw [← hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_fin]

private lemma cyclicShiftEquiv_pow_mem_of_isCyclicCode {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) (m : ℕ)
    {v : Fin n → F} (hv : v ∈ C) :
    ((TauCeti.cyclicShiftEquiv F n) ^ m) v ∈ C := by
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hC _ ih

private lemma cyclicShiftEquiv_pow_apply {F : Type*} [Field F] {n : ℕ} (m : ℕ)
    (v : Fin n → F) (i : Fin n) :
    (((TauCeti.cyclicShiftEquiv F n) ^ m) v) i = v (((TauCeti.cyclicShiftPerm n) ^ m).symm i) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, TauCeti.cyclicShiftEquiv_apply, ih]
    rfl

/-- Cyclic shift invariance of `IsSubsetRecoverableFromCompl` for cyclic linear codes. -/
theorem isSubsetRecoverableFromCompl_cyclicShiftPerm_image {F : Type*} [Field F] {n : ℕ}
    [NeZero n] {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C)
    (m : ℕ) (A : Set (Fin n)) :
    IsSubsetRecoverableFromCompl C (((TauCeti.cyclicShiftPerm n) ^ m) '' A) ↔
      IsSubsetRecoverableFromCompl C A := by
  let σ : Equiv.Perm (Fin n) := (TauCeti.cyclicShiftPerm n) ^ m
  have hmem : ∀ {v : Fin n → F}, v ∈ C → ((TauCeti.cyclicShiftEquiv F n) ^ m) v ∈ C :=
    fun hv ↦ cyclicShiftEquiv_pow_mem_of_isCyclicCode hC m hv
  let k : ℕ := n - m % n
  let τ : Equiv.Perm (Fin n) := (TauCeti.cyclicShiftPerm n) ^ k
  have hm_add_k : m + k = n * (m / n + 1) := by
    have hdiv : n * (m / n) + m % n = m := Nat.div_add_mod m n
    have hlt : m % n < n := Nat.mod_lt m (NeZero.pos n)
    dsimp only [k]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hinv_equiv : ∀ v : Fin n → F,
      ((TauCeti.cyclicShiftEquiv F n) ^ k) (((TauCeti.cyclicShiftEquiv F n) ^ m) v) = v := by
    intro v
    rw [← mul_apply_eq_comp, ← pow_add, add_comm k m, hm_add_k, pow_mul,
      TauCeti.cyclicShiftEquiv_pow_self, one_pow]
    rfl
  have hinv_perm : ∀ x : Fin n, τ (σ x) = x := by
    intro x
    change ((TauCeti.cyclicShiftPerm n) ^ k) (((TauCeti.cyclicShiftPerm n) ^ m) x) = x
    rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm k m, hm_add_k, pow_mul,
      TauCeti.cyclicShiftPerm_pow_self, one_pow, Equiv.Perm.one_apply]
  have hinv_perm' : ∀ x : Fin n, σ (τ x) = x := by
    intro x
    change ((TauCeti.cyclicShiftPerm n) ^ m) (((TauCeti.cyclicShiftPerm n) ^ k) x) = x
    rw [← Equiv.Perm.mul_apply, ← pow_add, hm_add_k, pow_mul,
      TauCeti.cyclicShiftPerm_pow_self, one_pow, Equiv.Perm.one_apply]
  rw [isSubsetRecoverableFromCompl_iff_ker, isSubsetRecoverableFromCompl_iff_ker]
  constructor
  · intro hrec v hv hcompl
    have hv' : ((TauCeti.cyclicShiftEquiv F n) ^ m) v ∈ C := hmem hv
    have hcompl' : ∀ i, i ∉ σ '' A → ((TauCeti.cyclicShiftEquiv F n) ^ m) v i = 0 := by
      intro i hi
      rw [cyclicShiftEquiv_pow_apply]
      refine hcompl _ fun ha ↦ hi ⟨_, ha, ?_⟩
      change σ (σ.symm i) = i
      exact σ.apply_symm_apply i
    have hzero := hrec hv' hcompl'
    have hzero' := congrArg ((TauCeti.cyclicShiftEquiv F n) ^ k) hzero
    rw [hinv_equiv, map_zero] at hzero'
    exact hzero'
  · intro hrec v hv hcompl
    have hv' : ((TauCeti.cyclicShiftEquiv F n) ^ k) v ∈ C :=
      cyclicShiftEquiv_pow_mem_of_isCyclicCode hC k hv
    have hcompl' : ∀ i, i ∉ A → ((TauCeti.cyclicShiftEquiv F n) ^ k) v i = 0 := by
      intro i hi
      rw [cyclicShiftEquiv_pow_apply]
      refine hcompl _ ?_
      rintro ⟨a, ha, heq⟩
      apply hi
      have ha_eq : a = i := by
        calc a = τ (σ a) := (hinv_perm a).symm
          _ = τ (τ.symm i) := congrArg τ heq
          _ = i := τ.apply_symm_apply i
      exact ha_eq ▸ ha
    have hzero := hrec hv' hcompl'
    have hzero' := congrArg ((TauCeti.cyclicShiftEquiv F n) ^ m) hzero
    have hmk : ∀ w : Fin n → F,
        ((TauCeti.cyclicShiftEquiv F n) ^ m) (((TauCeti.cyclicShiftEquiv F n) ^ k) w) = w := by
      intro w
      rw [← mul_apply_eq_comp, ← pow_add, hm_add_k, pow_mul,
        TauCeti.cyclicShiftEquiv_pow_self, one_pow]
      rfl
    rw [hmk, map_zero] at hzero'
    exact hzero'

private lemma cyclicShiftPerm_pow_apply_val' {n m : ℕ} [NeZero n] (x : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ m) x : ℕ) = (x.1 + m) % n := by
  induction m with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, add_zero]
    exact (Nat.mod_eq_of_lt x.2).symm
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma cyclicShiftPerm_image_burst {n i₀ L : ℕ} [NeZero n] (hiL : i₀ + L ≤ n) :
    ((TauCeti.cyclicShiftPerm n) ^ (n - i₀)) '' cyclicCodeBurstSet n i₀ L =
      cyclicCodeBurstSet n 0 L := by
  ext y
  simp only [Set.mem_image, mem_cyclicCodeBurstSet, zero_le, true_and]
  constructor
  · rintro ⟨x, ⟨hi0, hxlt⟩, rfl⟩
    rw [cyclicShiftPerm_pow_apply_val']
    have hx_lt_n : x.1 < n := x.2
    rw [show x.1 + (n - i₀) = (x.1 - i₀) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · intro hylt
    have hy_lt_n : i₀ + y.1 < n := by omega
    refine ⟨⟨i₀ + y.1, hy_lt_n⟩, ⟨by dsimp; omega, by dsimp; omega⟩, Fin.ext ?_⟩
    rw [cyclicShiftPerm_pow_apply_val']
    dsimp only
    rw [show i₀ + y.1 + (n - i₀) = y.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt y.2]

/-- Every `[n, k]` cyclic code `TauCeti.cyclicCodeOfGenPoly n g` (`f * g = X ^ n - 1`,
`f.natDegree = k`) recovers from every burst erasure of length `L ≤ n - k`. -/
theorem isSubsetRecoverableFromCompl_cyclicCode_burst {F : Type*} [Field F] {n k : ℕ} [NeZero n]
    {f g : F[X]} (hfg : f * g = X ^ n - 1) (hfdeg : f.natDegree = k)
    {i₀ L : ℕ} (hiL : i₀ + L ≤ n) (hL : L ≤ n - k) :
    IsSubsetRecoverableFromCompl (TauCeti.cyclicCodeOfGenPoly n g) (cyclicCodeBurstSet n i₀ L) := by
  let C := TauCeti.cyclicCodeOfGenPoly n g
  change IsSubsetRecoverableFromCompl C (cyclicCodeBurstSet n i₀ L)
  have hC : TauCeti.IsCyclicCode C :=
    TauCeti.isCyclicCode_cyclicCodeOfGenPoly ⟨f, by rw [← hfg, mul_comm]⟩
  rw [← isSubsetRecoverableFromCompl_cyclicShiftPerm_image hC (n - i₀),
    cyclicShiftPerm_image_burst hiL, cyclicCodeBurstSet_zero_left]
  have hH : C.IsParityCheckMatrix (cyclicReciprocalParityCheck n k f.reverse) :=
    isParityCheckMatrix_cyclicReciprocalParityCheck hfg hfdeg
  rw [← (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp hH,
    isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col]
  have hc0 : f.reverse.coeff 0 ≠ 0 := coeff_zero_reverse_ne_zero_of_mul_eq hfg
  exact (linearIndepOn_col_cyclicReciprocalParityCheck_lt hc0 (le_refl (n - k))).mono
    fun c hc ↦ lt_of_lt_of_le hc hL

/-- **Burst-erasure recovery for any cyclic code (Section V, line 486)**: every cyclic linear code
`C : TauCeti.LinearCode F (Fin n)` recovers from every contiguous burst erasure of length
`L ≤ n - Module.finrank F C`. -/
theorem isSubsetRecoverableFromCompl_burst_of_isCyclicCode {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C)
    {i₀ L : ℕ} (hiL : i₀ + L ≤ n) (hL : L ≤ n - Module.finrank F C) :
    IsSubsetRecoverableFromCompl C (cyclicCodeBurstSet n i₀ L) := by
  rw [← cyclicCodeOfGenPoly_cyclicCodeGenPoly hC]
  exact isSubsetRecoverableFromCompl_cyclicCode_burst
    (cyclicCodeCheckPoly_mul_cyclicCodeGenPoly hC) (natDegree_cyclicCodeCheckPoly hC) hiL hL

/-- Wrap-around burst-erasure recovery for any cyclic code `C : TauCeti.LinearCode F (Fin n)`
against any cyclic burst of length `L ≤ n - Module.finrank F C`. -/
theorem isSubsetRecoverableFromCompl_cyclicBurstSet_of_isCyclicCode {F : Type*} [Field F] {n : ℕ}
    [NeZero n] {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C)
    {i₀ L : ℕ} (hL : L ≤ n - Module.finrank F C) :
    IsSubsetRecoverableFromCompl C (cyclicBurstSet n i₀ L) := by
  let m : ℕ := i₀ % n
  have hm_lt : m < n := Nat.mod_lt i₀ (NeZero.pos n)
  have h0_rec := isSubsetRecoverableFromCompl_burst_of_isCyclicCode hC
    (show 0 + L ≤ n by omega) hL
  rw [← isSubsetRecoverableFromCompl_cyclicShiftPerm_image hC m,
    cyclicCodeBurstSet_zero_left] at h0_rec
  rw [isSubsetRecoverableFromCompl_iff_ker] at h0_rec ⊢
  intro c hc hcompl
  refine h0_rec hc fun x hx ↦ hcompl x fun hx' ↦ hx ?_
  rcases hx' with ⟨t, ht, hxt⟩
  refine ⟨⟨t, by omega⟩, ht, Fin.ext ?_⟩
  rw [cyclicShiftPerm_pow_apply_val']
  dsimp only [m]
  rw [hxt, Nat.add_mod_mod]
  exact Nat.add_comm t i₀ ▸ rfl

/-- Characterization of cyclic codes achieving equality in the distance bound: for a proper
nonzero cyclic code `C = TauCeti.cyclicCodeOfGenPoly n g` (`0 < k < n`, `f * g = X ^ n - 1`,
`f.natDegree = k`) of minimum distance `d`, we have `d = (n - k + 1) - maxZeroRun f.reverse` iff
there exists a burst erasure of length `d - 1` together with one random erasure outside it from
which `C` cannot recover. -/
theorem hammingMinDist_cyclicCode_eq_sub_maxZeroRun_iff {F : Type*} [Field F] [DecidableEq F]
    {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k < n) {f g : F[X]}
    (hfg : f * g = X ^ n - 1) (hfdeg : f.natDegree = k) :
    (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist =
        (n - k + 1) - maxZeroRun f.reverse ↔
      ∃ i₀ : ℕ, ∃ j : Fin n,
        i₀ + ((TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist - 1) ≤ n ∧
          j ∉ cyclicCodeBurstSet n i₀
            ((TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist - 1) ∧
          ¬ IsSubsetRecoverableFromCompl (TauCeti.cyclicCodeOfGenPoly n g)
              (insert j (cyclicCodeBurstSet n i₀
                ((TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist - 1))) := by
  let C := TauCeti.cyclicCodeOfGenPoly n g
  let d := (C : Set (Fin n → F)).hammingMinDist
  let h := f.reverse
  let H := cyclicReciprocalParityCheck n k h
  change d = (n - k + 1) - maxZeroRun h ↔
    ∃ i₀ : ℕ, ∃ j : Fin n,
      i₀ + (d - 1) ≤ n ∧ j ∉ cyclicCodeBurstSet n i₀ (d - 1) ∧
        ¬ IsSubsetRecoverableFromCompl C (insert j (cyclicCodeBurstSet n i₀ (d - 1)))
  have hC : TauCeti.IsCyclicCode C :=
    TauCeti.isCyclicCode_cyclicCodeOfGenPoly ⟨f, by rw [← hfg, mul_comm]⟩
  have hH : C.IsParityCheckMatrix H := isParityCheckMatrix_cyclicReciprocalParityCheck hfg hfdeg
  have hZ : maxZeroRun h < n - k := maxZeroRun_reverse_lt_sub hk0 hkn hfg hfdeg
  have hdeg : h.natDegree = k :=
    (TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one ⟨g, hfg.symm⟩).trans hfdeg
  have hc0 : h.coeff 0 ≠ 0 := coeff_zero_reverse_ne_zero_of_mul_eq hfg
  have hck : h.coeff k ≠ 0 := coeff_natDegree_reverse_ne_zero_of_mul_eq hfg hfdeg
  have hd_bound : d ≤ (n - k + 1) - maxZeroRun h :=
    hammingMinDist_cyclicCode_le_sub_maxZeroRun hk0 hkn hfg hfdeg
  have hd_ge_two : 2 ≤ d := two_le_hammingMinDist_cyclicCode hk0 hkn hfg hfdeg
  have hd1_le : d - 1 ≤ n - k := by omega
  constructor
  · intro hd_eq
    have hsle : (n - k) - (d - 1) ≤ maxZeroRun h := by omega
    obtain ⟨j, hdj, hjzero⟩ :=
      (exists_col_zero_suffix_iff_le_maxZeroRun hk0 hdeg hc0 hck hd1_le).mpr hsle
    refine ⟨0, j, by omega, ?_, ?_⟩
    · simp only [mem_cyclicCodeBurstSet, zero_le, zero_add, true_and, not_lt]
      exact hdj
    · rw [← (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp hH,
        isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col]
      have hj_not_mem : j ∉ cyclicCodeBurstSet n 0 (d - 1) := by
        simp only [mem_cyclicCodeBurstSet, zero_le, zero_add, true_and, not_lt]
        exact hdj
      rw [linearIndepOn_insert hj_not_mem]
      intro hpair
      rw [cyclicCodeBurstSet_zero_left] at hpair
      exact hpair.2 ((mem_span_col_cyclicReciprocalParityCheck_lt_iff hc0 hd1_le (H.col j)).mpr
        hjzero)
  · rintro ⟨i₀, j, hiL, hjB, hnot⟩
    let σ : Equiv.Perm (Fin n) := (TauCeti.cyclicShiftPerm n) ^ (n - i₀)
    let j' : Fin n := σ j
    have hj'_not_mem : j' ∉ cyclicCodeBurstSet n 0 (d - 1) := by
      rw [← cyclicShiftPerm_image_burst hiL]
      rintro ⟨x, hxB, hxeq⟩
      exact hjB ((σ.injective hxeq) ▸ hxB)
    have hnot' : ¬ IsSubsetRecoverableFromCompl C (insert j' (cyclicCodeBurstSet n 0 (d - 1))) := by
      have himg : σ '' insert j (cyclicCodeBurstSet n i₀ (d - 1)) =
          insert j' (cyclicCodeBurstSet n 0 (d - 1)) := by
        rw [Set.image_insert_eq, cyclicShiftPerm_image_burst hiL]
      rwa [← himg, isSubsetRecoverableFromCompl_cyclicShiftPerm_image hC (n - i₀)]
    rw [← (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp hH,
      isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col,
      linearIndepOn_insert hj'_not_mem] at hnot'
    rw [cyclicCodeBurstSet_zero_left] at hj'_not_mem hnot'
    have hli_burst : LinearIndepOn F H.col {c : Fin n | c.1 < d - 1} :=
      linearIndepOn_col_cyclicReciprocalParityCheck_lt hc0 hd1_le
    have hj'_span : H.col j' ∈ Submodule.span F (H.col '' {c : Fin n | c.1 < d - 1}) := by
      by_contra hnot_span
      exact hnot' ⟨hli_burst, hnot_span⟩
    have hj'_zero : ∀ r : Fin (n - k), d - 1 ≤ r.1 → H r j' = 0 :=
      (mem_span_col_cyclicReciprocalParityCheck_lt_iff hc0 hd1_le (H.col j')).mp hj'_span
    have hj'_ge : d - 1 ≤ j'.1 := by
      simpa only [Set.mem_ofPred_eq, not_lt] using hj'_not_mem
    have hsle : (n - k) - (d - 1) ≤ maxZeroRun h :=
      (exists_col_zero_suffix_iff_le_maxZeroRun hk0 hdeg hc0 hck hd1_le).mp ⟨j', hj'_ge, hj'_zero⟩
    omega

/-- Quotient-polynomial formulation of the equality characterization for
`TauCeti.cyclicCodeOfGenPoly n g` (`g ∣ X ^ n - 1`). -/
theorem hammingMinDist_cyclicCode_eq_sub_maxZeroRun_iff_of_dvd {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} [NeZero n] {g : F[X]} (hg : g ∣ X ^ n - 1)
    (hk0 : 0 < Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g))
    (hkn : Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) < n) :
    (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist =
        (n - Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) + 1) -
          maxZeroRun ((X ^ n - 1) / g).reverse ↔
      ∃ i₀ : ℕ, ∃ j : Fin n,
        i₀ + ((TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist - 1) ≤ n ∧
          j ∉ cyclicCodeBurstSet n i₀
            ((TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist - 1) ∧
          ¬ IsSubsetRecoverableFromCompl (TauCeti.cyclicCodeOfGenPoly n g)
              (insert j (cyclicCodeBurstSet n i₀
                ((TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist - 1))) := by
  let f : F[X] := (X ^ n - 1) / g
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg
  have hfg : f * g = X ^ n - 1 := by
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' hg0 hg
  have hf0 : f ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨g, hfg.symm⟩
  have hfdeg_sum : f.natDegree + g.natDegree = n := by
    rw [← Polynomial.natDegree_mul hf0 hg0, hfg, ← Polynomial.C_1,
      Polynomial.natDegree_X_pow_sub_C]
  have hdim : Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) = f.natDegree := by
    rw [TauCeti.finrank_cyclicCodeOfGenPoly hg]
    have hgn : g.natDegree ≤ n := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hg
    omega
  rw [hdim]
  exact hammingMinDist_cyclicCode_eq_sub_maxZeroRun_iff (hdim ▸ hk0) (hdim ▸ hkn) hfg rfl

/-- **Theorem 7 (lines 488–496) for any proper nonzero cyclic code `C`**: a cyclic code
`C : TauCeti.LinearCode F (Fin n)` (`0 < Module.finrank F C < n`) achieves equality
`d = (n - k + 1) - maxZeroRun (cyclicCodeReciprocalPoly hC)` iff there exists a burst of length
`d - 1` plus one random erasure outside it from which `C` cannot recover. -/
theorem hammingMinDist_eq_sub_maxZeroRun_iff_of_isCyclicCode {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} [NeZero n] {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C)
    (hk0 : 0 < Module.finrank F C) (hkn : Module.finrank F C < n) :
    (C : Set (Fin n → F)).hammingMinDist =
        (n - Module.finrank F C + 1) - maxZeroRun (cyclicCodeReciprocalPoly hC) ↔
      ∃ i₀ : ℕ, ∃ j : Fin n,
        i₀ + ((C : Set (Fin n → F)).hammingMinDist - 1) ≤ n ∧
          j ∉ cyclicCodeBurstSet n i₀
            ((C : Set (Fin n → F)).hammingMinDist - 1) ∧
          ¬ IsSubsetRecoverableFromCompl C
              (insert j (cyclicCodeBurstSet n i₀
                ((C : Set (Fin n → F)).hammingMinDist - 1))) := by
  have hfg := cyclicCodeCheckPoly_mul_cyclicCodeGenPoly hC
  have hfdeg : (cyclicCodeCheckPoly hC).natDegree = Module.finrank F C :=
    natDegree_cyclicCodeCheckPoly hC
  have hiff := hammingMinDist_cyclicCode_eq_sub_maxZeroRun_iff hk0 hkn hfg hfdeg
  rwa [cyclicCodeOfGenPoly_cyclicCodeGenPoly hC] at hiff

end BurstAndCharacterization

/-! ### 3. Concrete non-vacuity and sharpness witnesses over `ZMod 2` -/

section ConcreteWitnesses

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zmodTwo_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  rw [show (2 : (ZMod 2)[X]) = (1 : (ZMod 2)[X]) + 1 by ring, ← Polynomial.C_1, ← map_add,
    show (1 + 1 : ZMod 2) = 0 by decide, map_zero]

private lemma zmodTwo_neg_one_eq_one : (-1 : (ZMod 2)[X]) = 1 := by
  rw [← Polynomial.C_1, ← map_neg, show (-1 : ZMod 2) = 1 by decide, Polynomial.C_1]

private lemma natDegree_X_sq_add_one_zmodTwo :
    (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by
  have hlt : (1 : (ZMod 2)[X]).natDegree < (X ^ 2 : (ZMod 2)[X]).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private lemma X_sq_add_one_mul_self_zmodTwo :
    (X ^ 2 + 1 : (ZMod 2)[X]) * (X ^ 2 + 1) = X ^ 4 - 1 := by
  calc (X ^ 2 + 1 : (ZMod 2)[X]) * (X ^ 2 + 1)
      = X ^ 4 + 2 * X ^ 2 + 1 := by ring
    _ = X ^ 4 - 1 := by rw [zmodTwo_two_eq_zero, zero_mul, add_zero, sub_eq_add_neg,
        zmodTwo_neg_one_eq_one]

/-- The `[4, 2]` binary cyclic code generated by `X ^ 2 + 1 = X ^ 2 - 1` over `ZMod 2`. -/
noncomputable def zmodTwoOrderFourCode : TauCeti.LinearCode (ZMod 2) (Fin 4) :=
  TauCeti.cyclicCodeOfGenPoly 4 (X ^ 2 + 1 : (ZMod 2)[X])

/-- Defining equation for `zmodTwoOrderFourCode`. -/
theorem zmodTwoOrderFourCode_def :
    zmodTwoOrderFourCode = TauCeti.cyclicCodeOfGenPoly 4 (X ^ 2 + 1 : (ZMod 2)[X]) :=
  rfl

/-- The reciprocal polynomial `(X ^ 2 + 1 : (ZMod 2)[X]).reverse` has `maxZeroRun = 1`. -/
theorem maxZeroRun_reverse_X_sq_add_one_zmodTwo :
    maxZeroRun (X ^ 2 + 1 : (ZMod 2)[X]).reverse = 1 := by
  have hfg := X_sq_add_one_mul_self_zmodTwo
  have hfdeg : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := natDegree_X_sq_add_one_zmodTwo
  have hrev_deg : (X ^ 2 + 1 : (ZMod 2)[X]).reverse.natDegree = 2 :=
    (TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one ⟨_, hfg.symm⟩).trans hfdeg
  have hrun : IsZeroCoeffRun (X ^ 2 + 1 : (ZMod 2)[X]).reverse 0 1 := by
    refine ⟨by omega, fun m hm0 hm1 ↦ ?_⟩
    have hm : m = 1 := by omega
    subst hm
    rw [Polynomial.coeff_reverse, hfdeg, Polynomial.revAt_le (by omega), show 2 - 1 = 1 by rfl,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    simp
  have h1 : 1 ≤ maxZeroRun (X ^ 2 + 1 : (ZMod 2)[X]).reverse :=
    le_maxZeroRun_of_isZeroCoeffRun hrun
  have h2 : maxZeroRun (X ^ 2 + 1 : (ZMod 2)[X]).reverse < 2 := by
    have hlt := maxZeroRun_lt_natDegree (p := (X ^ 2 + 1 : (ZMod 2)[X]).reverse) (by omega)
    rwa [hrev_deg] at hlt
  omega

/-- Dimension `2` of `zmodTwoOrderFourCode`. -/
theorem finrank_zmodTwoOrderFourCode :
    Module.finrank (ZMod 2) zmodTwoOrderFourCode = 2 := by
  rw [zmodTwoOrderFourCode_def,
    TauCeti.finrank_cyclicCodeOfGenPoly ⟨X ^ 2 + 1, X_sq_add_one_mul_self_zmodTwo.symm⟩,
    natDegree_X_sq_add_one_zmodTwo]

/-- Exact minimum distance `2` of `zmodTwoOrderFourCode`, attaining equality in the cyclic distance
bound strictly below the Singleton bound (`2 = (4 - 2 + 1) - 1 < 3`). -/
theorem hammingMinDist_zmodTwoOrderFourCode :
    (zmodTwoOrderFourCode : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 := by
  have hfg := X_sq_add_one_mul_self_zmodTwo
  have hfdeg : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := natDegree_X_sq_add_one_zmodTwo
  have hge : 2 ≤ (zmodTwoOrderFourCode : Set (Fin 4 → ZMod 2)).hammingMinDist :=
    two_le_hammingMinDist_cyclicCode (by omega) (by omega) hfg hfdeg
  have hle : (zmodTwoOrderFourCode : Set (Fin 4 → ZMod 2)).hammingMinDist ≤ 2 := by
    have hb := hammingMinDist_cyclicCode_le_sub_maxZeroRun (by omega) (by omega) hfg hfdeg
    rw [maxZeroRun_reverse_X_sq_add_one_zmodTwo] at hb
    exact hb
  omega

/-- `zmodTwoOrderFourCode` is not MDS (`2 < 4 - 2 + 1`), separating the cyclic-code distance bound
from the Singleton bound. -/
theorem not_isMDS_zmodTwoOrderFourCode : ¬ TauCeti.IsMDS zmodTwoOrderFourCode := by
  intro hmds
  have hsum := hmds.finrank_add_hammingMinDist
  rw [finrank_zmodTwoOrderFourCode, hammingMinDist_zmodTwoOrderFourCode, Fintype.card_fin] at hsum
  omega

/-- `zmodTwoOrderFourCode` recovers from every burst erasure of length at most `2`, yet fails to
recover from the length-`1` burst `{0}` together with the random erasure `2`. -/
theorem burst_recovery_and_unrecoverable_zmodTwoOrderFourCode :
    (∀ i₀ L : ℕ, i₀ + L ≤ 4 → L ≤ 2 →
      IsSubsetRecoverableFromCompl zmodTwoOrderFourCode (cyclicCodeBurstSet 4 i₀ L)) ∧
    ¬ IsSubsetRecoverableFromCompl zmodTwoOrderFourCode
        (insert (2 : Fin 4) (cyclicCodeBurstSet 4 0 1)) := by
  refine ⟨fun i₀ L hiL hL ↦ isSubsetRecoverableFromCompl_cyclicCode_burst
    X_sq_add_one_mul_self_zmodTwo natDegree_X_sq_add_one_zmodTwo hiL hL, ?_⟩
  intro hrec
  let w : Fin 4 → ZMod 2 := ![1, 0, 1, 0]
  have hw_poly : TauCeti.codewordToPoly w = (X ^ 2 + 1 : (ZMod 2)[X]) := by
    ext m
    rcases lt_or_ge m 4 with hm | hm
    · have heq : (TauCeti.codewordToPoly w).coeff m = w ⟨m, hm⟩ :=
        TauCeti.coeff_codewordToPoly w ⟨m, hm⟩
      rw [heq]
      interval_cases m <;> simp [w, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    · rw [TauCeti.coeff_codewordToPoly_of_ge w hm]
      have hdeg : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := natDegree_X_sq_add_one_zmodTwo
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hw_mem : w ∈ zmodTwoOrderFourCode := by
    rw [zmodTwoOrderFourCode_def, TauCeti.mem_cyclicCodeOfGenPoly, hw_poly]
  have hw_compl : ∀ i : Fin 4, i ∉ insert (2 : Fin 4) (cyclicCodeBurstSet 4 0 1) → w i = 0 := by
    intro i hi
    fin_cases i <;> simp [w, cyclicCodeBurstSet] at hi ⊢
  have hw0 : w = 0 := hrec.eq_zero hw_mem hw_compl
  have h0 : w 0 = 0 := congrFun hw0 0
  simp [w] at h0

private lemma natDegree_f6_zmodTwo :
    (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  have h1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le X 1).trans (max_le Polynomial.natDegree_X_le (by simp))
  have hlt : (X + 1 : (ZMod 2)[X]).natDegree < (X ^ 2 : (ZMod 2)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [show (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 2 + (X + 1) by ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private lemma f6_mul_g6_zmodTwo :
    (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 4 + X ^ 3 + X + 1) = X ^ 6 - 1 := by
  calc (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 4 + X ^ 3 + X + 1)
      = X ^ 6 + 2 * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) + 1 := by ring
    _ = X ^ 6 - 1 := by
      rw [zmodTwo_two_eq_zero, zero_mul, add_zero, sub_eq_add_neg, zmodTwo_neg_one_eq_one]

/-- The `[6, 2]` binary cyclic code generated by `X ^ 4 + X ^ 3 + X + 1` over `ZMod 2`. -/
noncomputable def zmodTwoLengthSixCode : TauCeti.LinearCode (ZMod 2) (Fin 6) :=
  TauCeti.cyclicCodeOfGenPoly 6 (X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X])

/-- Defining equation for `zmodTwoLengthSixCode`. -/
theorem zmodTwoLengthSixCode_def :
    zmodTwoLengthSixCode =
      TauCeti.cyclicCodeOfGenPoly 6 (X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) :=
  rfl

/-- The reciprocal polynomial `(X ^ 2 + X + 1 : (ZMod 2)[X]).reverse` has `maxZeroRun = 0`. -/
theorem maxZeroRun_reverse_f6_zmodTwo :
    maxZeroRun (X ^ 2 + X + 1 : (ZMod 2)[X]).reverse = 0 := by
  have hfg := f6_mul_g6_zmodTwo
  have hfdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := natDegree_f6_zmodTwo
  have hrev_deg : (X ^ 2 + X + 1 : (ZMod 2)[X]).reverse.natDegree = 2 :=
    (TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one ⟨_, hfg.symm⟩).trans hfdeg
  rw [maxZeroRun_eq_zero_iff (by omega), hrev_deg]
  intro m hm0 hmlt
  have hm : m = 1 := by omega
  subst hm
  rw [Polynomial.coeff_reverse, hfdeg, Polynomial.revAt_le (by omega), show 2 - 1 = 1 by rfl,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one]
  simp

/-- Exact minimum distance `4` of `zmodTwoLengthSixCode`, showing strict inequality
`4 < (6 - 2 + 1) - 0 = 5` in the cyclic-code distance bound and universal recovery of every
length-`3` burst plus one random erasure. -/
theorem hammingMinDist_zmodTwoLengthSixCode :
    (zmodTwoLengthSixCode : Set (Fin 6 → ZMod 2)).hammingMinDist = 4 ∧
      (∀ i₀ : ℕ, ∀ j : Fin 6, i₀ + 3 ≤ 6 → j ∉ cyclicCodeBurstSet 6 i₀ 3 →
        IsSubsetRecoverableFromCompl zmodTwoLengthSixCode
          (insert j (cyclicCodeBurstSet 6 i₀ 3))) := by
  have hfg := f6_mul_g6_zmodTwo
  have hfdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := natDegree_f6_zmodTwo
  have hg_deg : (X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by
    have h1 : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree ≤ 3 := by
      have h12 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le X 1).trans (max_le Polynomial.natDegree_X_le (by simp))
      rw [show (X ^ 3 + X + 1 : (ZMod 2)[X]) = X ^ 3 + (X + 1) by ring]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le 3) (by omega))
    have hlt : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree <
        (X ^ 4 : (ZMod 2)[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      omega
    rw [show (X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) = X ^ 4 + (X ^ 3 + X + 1) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  let g : (ZMod 2)[X] := X ^ 4 + X ^ 3 + X + 1
  let w₀ : Fin 6 → ZMod 2 := TauCeti.polyToCodeword 6 g
  have hw₀_mem : w₀ ∈ zmodTwoLengthSixCode := by
    rw [zmodTwoLengthSixCode_def]
    refine TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt ?_ (dvd_refl g)
    rw [Polynomial.degree_eq_natDegree (TauCeti.ne_zero_of_dvd_X_pow_sub_one
      ⟨X ^ 2 + X + 1, by rw [← hfg, mul_comm]⟩), hg_deg]
    exact Nat.cast_lt.mpr (by omega)
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    simp only [w₀, TauCeti.polyToCodeword_apply, Pi.zero_apply, g, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one] at hval
    norm_num at hval
  have hw₀_wt : hammingNorm w₀ = 4 := by
    have hflt : (Finset.univ.filter fun i : Fin 6 ↦ w₀ i ≠ 0) = {0, 1, 3, 4} := by
      ext i
      fin_cases i <;>
        simp [w₀, TauCeti.polyToCodeword_apply, g, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          Polynomial.coeff_one]
    rw [hammingNorm, hflt]
    decide
  have hC_ne : zmodTwoLengthSixCode.toAddSubgroup ≠ ⊥ := fun hbot ↦
    hw₀_ne (by
      have : w₀ ∈ (⊥ : AddSubgroup (Fin 6 → ZMod 2)) := hbot ▸ hw₀_mem
      simpa using this)
  have hd_le : (zmodTwoLengthSixCode : Set (Fin 6 → ZMod 2)).hammingMinDist ≤ 4 :=
    hw₀_wt ▸ Set.hammingMinDist_le_hammingNorm zmodTwoLengthSixCode.zero_mem hw₀_mem hw₀_ne
  have hd_ge : 4 ≤ (zmodTwoLengthSixCode : Set (Fin 6 → ZMod 2)).hammingMinDist := by
    have hiff := Set.le_hammingMinDist_iff_hammingNorm
      (E := zmodTwoLengthSixCode.toAddSubgroup) hC_ne (d := 4)
    simp only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] at hiff
    rw [hiff]
    intro v hv hv0
    rw [zmodTwoLengthSixCode_def, TauCeti.mem_cyclicCodeOfGenPoly] at hv
    obtain ⟨q, hq⟩ := hv
    have hq_deg : q.natDegree < 2 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hvdeg := TauCeti.natDegree_codewordToPoly_lt v
        have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one
          ⟨X ^ 2 + X + 1, by rw [← hfg, mul_comm]⟩
        rw [hq, Polynomial.natDegree_mul hg0 hq0, hg_deg] at hvdeg
        omega
    have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X := by
      ext m
      rcases lt_or_ge m 2 with hm | hm
      · interval_cases m <;> simp [Polynomial.coeff_X]
      · have h0 : q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hm0 : m ≠ 0 := by omega
        have hm1 : 1 ≠ m := by omega
        rw [h0, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
          Polynomial.coeff_X]
        simp only [hm0, hm1, ↓reduceIte, mul_zero, add_zero]
    obtain ⟨a, ha⟩ : ∃ a : ZMod 2, q.coeff 0 = a := ⟨q.coeff 0, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ZMod 2, q.coeff 1 = b := ⟨q.coeff 1, rfl⟩
    have hv_eval : ∀ i : Fin 6,
        v i = a * (X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]).coeff i.1 +
          b * (X ^ 5 + X ^ 4 + X ^ 2 + X : (ZMod 2)[X]).coeff i.1 := by
      intro i
      rw [← ha, ← hb, ← TauCeti.coeff_codewordToPoly v i, hq]
      have hmul : g * q =
          C (q.coeff 0) * (X ^ 4 + X ^ 3 + X + 1) +
            C (q.coeff 1) * (X ^ 5 + X ^ 4 + X ^ 2 + X) := by
        calc g * q = g * (C (q.coeff 0) + C (q.coeff 1) * X) := congrArg (g * ·) hq_eq
          _ = C (q.coeff 0) * (X ^ 4 + X ^ 3 + X + 1) +
                C (q.coeff 1) * (X ^ 5 + X ^ 4 + X ^ 2 + X) := by dsimp [g]; ring
      rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hab : ¬ (a = 0 ∧ b = 0) := by
      rintro ⟨ha0, hb0⟩
      apply hv0
      ext i
      rw [hv_eval i, ha0, hb0]
      simp
    fin_cases a <;> fin_cases b
    · exact absurd ⟨rfl, rfl⟩ hab
    · have hflt : (Finset.univ.filter fun i : Fin 6 ↦ v i ≠ 0) = {1, 2, 4, 5} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hv_eval]
        fin_cases i <;>
          simp only [Fin.isValue, Fin.reduceFinMk, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_one, Fin.reduceEq, or_self, or_false, or_true] <;>
          decide
      rw [hammingNorm, hflt]
      decide
    · have hflt : (Finset.univ.filter fun i : Fin 6 ↦ v i ≠ 0) = {0, 1, 3, 4} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hv_eval]
        fin_cases i <;>
          simp only [Fin.isValue, Fin.reduceFinMk, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_one, Fin.reduceEq, or_self, or_false, or_true] <;>
          decide
      rw [hammingNorm, hflt]
      decide
    · have hflt : (Finset.univ.filter fun i : Fin 6 ↦ v i ≠ 0) = {0, 2, 3, 5} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hv_eval]
        fin_cases i <;>
          simp only [Fin.isValue, Fin.reduceFinMk, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_one, Fin.reduceEq, or_self, or_false, or_true] <;>
          decide
      rw [hammingNorm, hflt]
      decide
  have hd_eq : (zmodTwoLengthSixCode : Set (Fin 6 → ZMod 2)).hammingMinDist = 4 := by omega
  refine ⟨hd_eq, ?_⟩
  intro i₀ j hiL hjB
  by_contra hnot
  have heq : (zmodTwoLengthSixCode : Set (Fin 6 → ZMod 2)).hammingMinDist =
      (6 - 2 + 1) - maxZeroRun (X ^ 2 + X + 1 : (ZMod 2)[X]).reverse := by
    rw [zmodTwoLengthSixCode_def,
      hammingMinDist_cyclicCode_eq_sub_maxZeroRun_iff (by omega) (by omega) hfg hfdeg]
    rw [← zmodTwoLengthSixCode_def, hd_eq]
    exact ⟨i₀, j, hiL, hjB, hnot⟩
  rw [maxZeroRun_reverse_f6_zmodTwo, hd_eq] at heq
  omega

end ConcreteWitnesses

end Papers.arxiv_2405_06621
