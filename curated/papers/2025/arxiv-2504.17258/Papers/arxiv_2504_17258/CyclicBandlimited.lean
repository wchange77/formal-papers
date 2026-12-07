module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Ashiqur Rahman, Raymond A. Yeh, "Group
   Downsampling with Equivariant Anti-aliasing", arXiv:2504.17258 (v1),
   https://arxiv.org/abs/2504.17258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17258.FourierSampling
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cyclic Group Bandlimitedness, Real Fourier Basis Errata, and Non-Vacuity Witnesses

Formalization under standard Lean axioms of cyclic-group bandlimited sampling
(`exp:bandlimitedness`, `src/method.tex:279-313`), the real Fourier basis normalization and
Nyquist scaling errata (`src/method.tex:281-295`), the Peter–Weyl normalization note
(`src/prelim.tex:54,59` vs `src/supp.tex:289`), and a concrete non-vacuous subgroup sampling
witness on `Multiplicative (ZMod 4)` from *Group Downsampling with Equivariant Anti-aliasing*
(`arXiv:2504.17258v1`).

## Main definitions

* `cyclicSubsamplingMatrix`, `cyclicDftMatrix`, `cyclicInvDftMatrix`, `cyclicLowpassMap`:
  factor-2 cyclic subsampling, unitary complex DFT matrices on `ZMod N`, and low-pass spectral
  transfer map `√2 [I_M; 0_M]`.
* `cyclicRealInvFft`, `cyclicRealInvFftC`, `cyclicRealFourRepairedMap`: orthonormal real
  Fourier bases and the repaired `C_4 → C_2` spectral transfer map with Nyquist scaling `1`.

## Main statements

* `cyclicDftMatrix_mul_inv`, `cyclicInvDftMatrix_mul`, `conjTranspose_cyclicInvDftMatrix_eq`,
  `isPerfectSubsamplingMap_cyclicLowpassMap`, `fourierBandProj_cyclicLowpassMap`,
  `cyclic_bandlimited_perfect_reconstruction`: complex unitary DFT inversion, Eq. (10)
  bandlimited projector, and perfect reconstruction via `perfect_reconstruction_of_mem_eigenspace`.
* `cyclicRealInvFft_6_reconstruction`: perfect reconstruction for `N = 6` (`M = 3`) using
  `cyclicLowpassMap 3`.
* `cyclicRealUnnormCos_norm_sq_ne_one`, `cyclicRealFour_naive_M_ne`,
  `isPerfectSubsamplingMap_cyclicRealFourRepairedMap`, `fourierBandProj_cyclicRealFourRepairedMap`:
  errata witnesses on `C_4` (`src/method.tex:281-285`) and their repair.
* `invFourierMatrix_conjTranspose_ne_fourierMatrix_zmod2`,
  `exists_nonvacuous_subgroup_sampling_witness`: Peter–Weyl adjoint normalization separation on
  `C_2` and a non-constant bandlimited witness for `subgroup_sampling_theorem` on `C_4`.
-/

public section

namespace Papers.arxiv_2504_17258

open MeasureTheory TauCeti
open scoped Matrix ComplexOrder

/-! ### 1. Cyclic group complex unitary DFT (`exp:bandlimitedness`) -/

section CyclicDft

/-- Factor-2 uniform subsampling matrix `𝒮 : Matrix (ZMod M) (ZMod (2 * M)) ℂ` retaining even
elements `2 * m` of `ZMod (2 * M)`. -/
def cyclicSubsamplingMatrix (M : ℕ) : Matrix (ZMod M) (ZMod (2 * M)) ℂ :=
  Matrix.of fun m n ↦ if (2 * m.val : ℕ) = n.val then 1 else 0

/-- Definitional unfolding of `cyclicSubsamplingMatrix`. -/
theorem cyclicSubsamplingMatrix_def (M : ℕ) :
    cyclicSubsamplingMatrix M = Matrix.of fun (m : ZMod M) (n : ZMod (2 * M)) ↦
      if (2 * m.val : ℕ) = n.val then (1 : ℂ) else 0 :=
  (rfl)

/-- Entrywise formula for `cyclicSubsamplingMatrix`. -/
@[simp]
theorem cyclicSubsamplingMatrix_apply (M : ℕ) (m : ZMod M) (n : ZMod (2 * M)) :
    cyclicSubsamplingMatrix M m n = if (2 * m.val : ℕ) = n.val then 1 else 0 :=
  (rfl)

/-- Unitary forward discrete Fourier transform matrix `ℱ_{C_N}` on `ZMod N`. -/
noncomputable def cyclicDftMatrix (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun k n ↦
    (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((k.val * n.val : ℕ) : ℂ) / N)

/-- Definitional unfolding of `cyclicDftMatrix`. -/
theorem cyclicDftMatrix_def (N : ℕ) :
    cyclicDftMatrix N =
      Matrix.of fun (k n : ZMod N) ↦
        (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((k.val * n.val : ℕ) : ℂ) / N) :=
  (rfl)

/-- Entrywise formula for `cyclicDftMatrix`. -/
@[simp]
theorem cyclicDftMatrix_apply (N : ℕ) (k n : ZMod N) :
    cyclicDftMatrix N k n =
      (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k.val * n.val : ℕ) : ℂ) / N) :=
  (rfl)

/-- Unitary inverse discrete Fourier transform matrix `ℱ_{C_N}⁻¹` on `ZMod N`. -/
noncomputable def cyclicInvDftMatrix (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun n k ↦
    (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((n.val * k.val : ℕ) : ℂ) / N)

/-- Definitional unfolding of `cyclicInvDftMatrix`. -/
theorem cyclicInvDftMatrix_def (N : ℕ) :
    cyclicInvDftMatrix N =
      Matrix.of fun (n k : ZMod N) ↦
        (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n.val * k.val : ℕ) : ℂ) / N) :=
  (rfl)

/-- Entrywise formula for `cyclicInvDftMatrix`. -/
@[simp]
theorem cyclicInvDftMatrix_apply (N : ℕ) (n k : ZMod N) :
    cyclicInvDftMatrix N n k =
      (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n.val * k.val : ℕ) : ℂ) / N) :=
  (rfl)

/-- The conjugate transpose of `cyclicInvDftMatrix N` equals `cyclicDftMatrix N`. -/
theorem conjTranspose_cyclicInvDftMatrix_eq (N : ℕ) :
    (cyclicInvDftMatrix N)ᴴ = cyclicDftMatrix N := by
  ext k n
  rw [Matrix.conjTranspose_apply, cyclicInvDftMatrix_apply, cyclicDftMatrix_apply, star_mul,
    mul_comm (star (Complex.exp _)), Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  rw [Nat.mul_comm n.val k.val]
  ring

private lemma rpow_neg_half_mul_self (N : ℕ) [NeZero N] :
    (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hr : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_add hN]
    norm_num
    exact Real.rpow_neg_one (N : ℝ)
  simpa [Complex.ofReal_mul] using congrArg Complex.ofReal hr

private lemma sum_exp_zmod_mul_eq (N : ℕ) [NeZero N] (k₁ k₂ : ZMod N) :
    (∑ n : ZMod N,
      Complex.exp (-2 * Real.pi * Complex.I * ((k₁.val * n.val : ℕ) : ℂ) / N) *
        Complex.exp (2 * Real.pi * Complex.I * ((n.val * k₂.val : ℕ) : ℂ) / N)) =
      if k₁ = k₂ then (N : ℂ) else 0 := by
  have hterm (n : ZMod N) :
      Complex.exp (-2 * Real.pi * Complex.I * ((k₁.val * n.val : ℕ) : ℂ) / N) *
        Complex.exp (2 * Real.pi * Complex.I * ((n.val * k₂.val : ℕ) : ℂ) / N) =
        ZMod.stdAddChar (N := N) ((k₂ - k₁) * n) := by
    rw [← Complex.exp_add]
    have hcoe :
        (((((k₂.val : ℤ) - (k₁.val : ℤ)) * (n.val : ℤ)) : ℤ) : ZMod N) = (k₂ - k₁) * n := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
    rw [← hcoe, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases h : k₂ - k₁ = 0
  · have heq : k₁ = k₂ := (sub_eq_zero.mp h).symm
    simp [heq, ZMod.card]
  · have hne : k₁ ≠ k₂ := fun heq ↦ h (by rw [heq, sub_self])
    rw [ite_eq_right_iff.mpr (fun heq ↦ (hne heq).elim)]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

/-- Left-invertibility of `cyclicInvDftMatrix N`: `ℱ_{C_N} * ℱ_{C_N}⁻¹ = 1`. -/
theorem cyclicDftMatrix_mul_inv (N : ℕ) [NeZero N] :
    cyclicDftMatrix N * cyclicInvDftMatrix N = 1 := by
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  calc
    ∑ n : ZMod N, cyclicDftMatrix N k₁ n * cyclicInvDftMatrix N n k₂
      = ∑ n : ZMod N,
          ((((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (Complex.exp (-2 * Real.pi * Complex.I * ((k₁.val * n.val : ℕ) : ℂ) / N) *
              Complex.exp (2 * Real.pi * Complex.I * ((n.val * k₂.val : ℕ) : ℂ) / N)) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [cyclicDftMatrix_apply, cyclicInvDftMatrix_apply]
          ring
    _ = (N : ℂ)⁻¹ * if k₁ = k₂ then (N : ℂ) else 0 := by
          rw [← Finset.mul_sum, rpow_neg_half_mul_self, sum_exp_zmod_mul_eq]
    _ = if k₁ = k₂ then 1 else 0 := by
          split_ifs with h
          · exact inv_mul_cancel₀ hN
          · exact mul_zero _

/-- Right-invertibility of `cyclicInvDftMatrix N`: `ℱ_{C_N}⁻¹ * ℱ_{C_N} = 1`. -/
theorem cyclicInvDftMatrix_mul (N : ℕ) [NeZero N] :
    cyclicInvDftMatrix N * cyclicDftMatrix N = 1 :=
  mul_eq_one_comm.mp (cyclicDftMatrix_mul_inv N)

/-- Low-pass spectral transfer matrix `ℳ = √2 [I_M; 0_M] : Matrix (ZMod (2 * M)) (ZMod M) ℂ`. -/
noncomputable def cyclicLowpassMap (M : ℕ) : Matrix (ZMod (2 * M)) (ZMod M) ℂ :=
  Matrix.of fun k j ↦ if k.val = j.val then (Real.sqrt 2 : ℂ) else 0

/-- Definitional unfolding of `cyclicLowpassMap`. -/
theorem cyclicLowpassMap_def (M : ℕ) :
    cyclicLowpassMap M =
      Matrix.of fun (k : ZMod (2 * M)) (j : ZMod M) ↦
        if k.val = j.val then (Real.sqrt 2 : ℂ) else 0 :=
  (rfl)

/-- Entrywise formula for `cyclicLowpassMap`. -/
@[simp]
theorem cyclicLowpassMap_apply (M : ℕ) (k : ZMod (2 * M)) (j : ZMod M) :
    cyclicLowpassMap M k j = if k.val = j.val then (Real.sqrt 2 : ℂ) else 0 :=
  (rfl)

private lemma two_mul_rpow_neg_half_mul_sqrt_two (M : ℕ) [NeZero M] :
    (((2 * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * Real.sqrt 2 = (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
    mul_right_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- `cyclicLowpassMap M` satisfies the perfect subsampling condition
`ℱ_{C_M}⁻¹ = 𝒮 * (ℱ_{C_{2M}}⁻¹ * ℳ)`. -/
theorem isPerfectSubsamplingMap_cyclicLowpassMap (M : ℕ) [NeZero M] :
    IsPerfectSubsamplingMap (cyclicSubsamplingMatrix M) (cyclicInvDftMatrix (2 * M))
      (cyclicInvDftMatrix M) (cyclicLowpassMap M) := by
  rw [isPerfectSubsamplingMap_iff]
  ext m j
  have hm2 : 2 * m.val < 2 * M := Nat.mul_lt_mul_of_pos_left m.val_lt two_pos
  have hjlt : j.val < M := j.val_lt
  have hj2 : j.val < 2 * M := lt_trans hjlt (by omega)
  let n₀ : ZMod (2 * M) := ((2 * m.val : ℕ) : ZMod (2 * M))
  let k₀ : ZMod (2 * M) := (j.val : ZMod (2 * M))
  have hn₀ : n₀.val = 2 * m.val := ZMod.val_natCast_of_lt hm2
  have hk₀ : k₀.val = j.val := ZMod.val_natCast_of_lt hj2
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single n₀]
  · rw [cyclicSubsamplingMatrix_apply, hn₀, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      one_mul, Matrix.mul_apply, Finset.sum_eq_single k₀]
    · rw [cyclicLowpassMap_apply, hk₀, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        cyclicInvDftMatrix_apply, cyclicInvDftMatrix_apply, hn₀, hk₀]
      rw [mul_right_comm _ (Complex.exp _) (Real.sqrt 2 : ℂ), ← Complex.ofReal_mul,
        two_mul_rpow_neg_half_mul_sqrt_two M]
      congr 2
      have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
      have h2M : (2 * M : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hM
      push_cast
      field_simp [h2M, hM]
    · intro k _ hk
      have hne : k.val ≠ j.val := fun h ↦ hk (ZMod.val_injective (2 * M) (h.trans hk₀.symm))
      simp [cyclicLowpassMap_apply, hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro n _ hn
    have hne : 2 * m.val ≠ n.val := fun h ↦ hn (ZMod.val_injective (2 * M) (h.symm.trans hn₀.symm))
    simp [cyclicSubsamplingMatrix_apply, hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma conjTranspose_cyclicLowpassMap_mul (M : ℕ) [NeZero M] :
    (cyclicLowpassMap M)ᴴ * cyclicLowpassMap M = (2 : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have halt : a.val < M := a.val_lt
  let k₀ : ZMod (2 * M) := (a.val : ZMod (2 * M))
  have hk₀ : k₀.val = a.val := ZMod.val_natCast_of_lt (lt_trans halt (by omega))
  rw [Finset.sum_eq_single k₀]
  · rw [Matrix.conjTranspose_apply, cyclicLowpassMap_apply, cyclicLowpassMap_apply, hk₀]
    simp only [↓reduceIte]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal]
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    · have hne : a.val ≠ b.val := fun h ↦ hab (ZMod.val_injective M h)
      simp [hab, hne]
  · intro k _ hk
    have hne : k.val ≠ a.val := fun h ↦ hk (ZMod.val_injective (2 * M) (h.trans hk₀.symm))
    simp [Matrix.conjTranspose_apply, cyclicLowpassMap_apply, hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma two_smul_one_inv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ((2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ = (2 : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  norm_num

/-- Exact entrywise formula for the Fourier-domain bandlimited projector
`fourierBandProj (cyclicLowpassMap M)` (Eq. (10), `src/method.tex:289-294`). -/
theorem fourierBandProj_cyclicLowpassMap (M : ℕ) [NeZero M] (i j : ZMod (2 * M)) :
    fourierBandProj (cyclicLowpassMap M) i j = if i = j ∧ i.val < M then 1 else 0 := by
  rw [fourierBandProj_apply, conjTranspose_cyclicLowpassMap_mul, two_smul_one_inv,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul]
  by_cases hi : i.val < M
  · let a₀ : ZMod M := (i.val : ZMod M)
    have ha₀ : a₀.val = i.val := ZMod.val_natCast_of_lt hi
    rw [Finset.sum_eq_single a₀]
    · rw [Matrix.conjTranspose_apply, cyclicLowpassMap_apply, cyclicLowpassMap_apply, ha₀]
      simp only [↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, hi, and_self, Complex.star_def, Complex.conj_ofReal]
        norm_cast
        rw [Real.mul_self_sqrt (by norm_num)]
        norm_num
      · have hne : j.val ≠ i.val := fun h ↦ hij (ZMod.val_injective (2 * M) h.symm)
        simp [hij, hne]
    · intro a _ ha
      have hne : i.val ≠ a.val := fun h ↦ ha (ZMod.val_injective M (h.symm.trans ha₀.symm))
      simp [cyclicLowpassMap_apply, hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · have hzero :
        (∑ a : ZMod M, cyclicLowpassMap M i a * (cyclicLowpassMap M)ᴴ a j) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : i.val ≠ a.val := fun h ↦ hi (h ▸ a.val_lt)
      simp [cyclicLowpassMap_apply, hne]
    rw [hzero, mul_zero, ite_eq_right_iff.mpr (fun h ↦ (hi h.2).elim)]

/-- A Fourier coefficient vector `y : ZMod (2 * M) → ℂ` lies in the 1-eigenspace of
`fourierBandProj (cyclicLowpassMap M)` iff all high-frequency modes `M ≤ i.val` vanish. -/
theorem mem_one_eigenspace_fourierBandProj_cyclicLowpassMap_iff (M : ℕ) [NeZero M]
    (y : ZMod (2 * M) → ℂ) :
    fourierBandProj (cyclicLowpassMap M) *ᵥ y = y ↔
      ∀ i : ZMod (2 * M), M ≤ i.val → y i = 0 := by
  have hproj (i : ZMod (2 * M)) :
      (fourierBandProj (cyclicLowpassMap M) *ᵥ y) i = if i.val < M then y i else 0 := by
    rw [Matrix.mulVec, dotProduct]
    by_cases hi : i.val < M
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), Finset.sum_eq_single i]
      · simp only [fourierBandProj_cyclicLowpassMap, hi, and_self, ↓reduceIte, one_mul]
      · intro j _ hj
        simp only [fourierBandProj_cyclicLowpassMap, hj.symm, false_and, ↓reduceIte, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [fourierBandProj_cyclicLowpassMap, hi, and_false, ↓reduceIte, zero_mul]
  constructor
  · intro hy i hi
    have hhi : ¬ i.val < M := Nat.not_lt.mpr hi
    have hval := congrFun hy i
    rw [hproj i, ite_eq_right_iff.mpr (fun h ↦ (hhi h).elim)] at hval
    exact hval.symm
  · intro hy
    ext i
    rw [hproj i]
    split_ifs with hi
    · rfl
    · exact (hy i (Nat.not_lt.mp hi)).symm

/-- Subgroup Sampling Theorem specialized to the cyclic group `ZMod (2 * M)` and its factor-2
even subgroup `ZMod M` via `perfect_reconstruction_of_mem_eigenspace`. -/
theorem cyclic_bandlimited_perfect_reconstruction (M : ℕ) [NeZero M]
    (x : ZMod (2 * M) → ℂ)
    (hx : ∀ k : ZMod (2 * M), M ≤ k.val → (cyclicDftMatrix (2 * M) *ᵥ x) k = 0) :
    interpMatrix (bandlimitedBasis (cyclicInvDftMatrix (2 * M)) (cyclicLowpassMap M))
        (cyclicDftMatrix M) *ᵥ
        (cyclicSubsamplingMatrix M *ᵥ x) = x := by
  refine perfect_reconstruction_of_mem_eigenspace
    (c := (1 : ℂ)) one_ne_zero
    (cyclicDftMatrix_mul_inv (2 * M))
    (cyclicInvDftMatrix_mul (2 * M))
    ((conjTranspose_cyclicInvDftMatrix_eq (2 * M)).trans (one_smul _ _).symm)
    (isPerfectSubsamplingMap_cyclicLowpassMap M)
    (cyclicDftMatrix_mul_inv M)
    ((mem_one_eigenspace_fourierBandProj_cyclicLowpassMap_iff M _).mpr hx)

end CyclicDft

/-! ### 2. Real Fourier basis (`src/method.tex:281-295`) and formal errata witnesses -/

section RealFourier

/-- Orthonormal real inverse Fourier basis matrix `ℱ_{C_N,ℝ}⁻¹ : Matrix (ZMod N) (ZMod N) ℝ`:
constant mode `1/√N`, cosine/sine pairs `√(2/N) cos(2πkn/N)` and `√(2/N) sin(2πkn/N)` for
`1 ≤ k ≤ ⌊(N - 1)/2⌋`, and for even `N` the Nyquist mode `(1/√N) cos(πn)`. -/
noncomputable def cyclicRealInvFft (N : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun n j ↦
    if j.val = 0 then 1 / Real.sqrt N
    else if j.val ≤ 2 * ((N - 1) / 2) then
      if j.val % 2 = 1 then
        Real.sqrt (2 / N) *
          Real.cos (2 * Real.pi * (((j.val + 1) / 2 : ℕ) : ℝ) * (n.val : ℝ) / N)
      else
        Real.sqrt (2 / N) *
          Real.sin (2 * Real.pi * ((j.val / 2 : ℕ) : ℝ) * (n.val : ℝ) / N)
    else
      (1 / Real.sqrt N) *
        Real.cos (2 * Real.pi * ((N / 2 : ℕ) : ℝ) * (n.val : ℝ) / N)

/-- Definitional unfolding of `cyclicRealInvFft`. -/
theorem cyclicRealInvFft_def (N : ℕ) :
    cyclicRealInvFft N =
      Matrix.of fun (n j : ZMod N) ↦
        if j.val = 0 then 1 / Real.sqrt N
        else if j.val ≤ 2 * ((N - 1) / 2) then
          if j.val % 2 = 1 then
            Real.sqrt (2 / N) *
              Real.cos (2 * Real.pi * (((j.val + 1) / 2 : ℕ) : ℝ) * (n.val : ℝ) / N)
          else
            Real.sqrt (2 / N) *
              Real.sin (2 * Real.pi * ((j.val / 2 : ℕ) : ℝ) * (n.val : ℝ) / N)
        else
          (1 / Real.sqrt N) *
            Real.cos (2 * Real.pi * ((N / 2 : ℕ) : ℝ) * (n.val : ℝ) / N) :=
  (rfl)

/-- Entrywise formula for `cyclicRealInvFft`. -/
@[simp]
theorem cyclicRealInvFft_apply (N : ℕ) (n j : ZMod N) :
    cyclicRealInvFft N n j =
      if j.val = 0 then 1 / Real.sqrt N
      else if j.val ≤ 2 * ((N - 1) / 2) then
        if j.val % 2 = 1 then
          Real.sqrt (2 / N) *
            Real.cos (2 * Real.pi * (((j.val + 1) / 2 : ℕ) : ℝ) * (n.val : ℝ) / N)
        else
          Real.sqrt (2 / N) *
            Real.sin (2 * Real.pi * ((j.val / 2 : ℕ) : ℝ) * (n.val : ℝ) / N)
      else
        (1 / Real.sqrt N) *
          Real.cos (2 * Real.pi * ((N / 2 : ℕ) : ℝ) * (n.val : ℝ) / N) :=
  (rfl)

/-- Complex-valued lift of the orthonormal real inverse Fourier basis `cyclicRealInvFft N`. -/
noncomputable def cyclicRealInvFftC (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  (cyclicRealInvFft N).map Complex.ofReal

/-- Definitional unfolding of `cyclicRealInvFftC`. -/
theorem cyclicRealInvFftC_def (N : ℕ) :
    cyclicRealInvFftC N = (cyclicRealInvFft N).map Complex.ofReal :=
  (rfl)

/-- Entrywise formula for `cyclicRealInvFftC`. -/
@[simp]
theorem cyclicRealInvFftC_apply (N : ℕ) (n j : ZMod N) :
    cyclicRealInvFftC N n j = (cyclicRealInvFft N n j : ℂ) :=
  (rfl)

private lemma conjTranspose_cyclicRealInvFftC (N : ℕ) :
    (cyclicRealInvFftC N)ᴴ = (cyclicRealInvFftC N)ᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma cyclicRealInvFftC_transpose_mul_self (N : ℕ) [NeZero N]
    (h : (cyclicRealInvFft N)ᵀ * cyclicRealInvFft N = 1) :
    (cyclicRealInvFftC N)ᵀ * cyclicRealInvFftC N = 1 := by
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij ⊢
  have hcast := congrArg Complex.ofReal hij
  push_cast at hcast
  rw [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] at hcast
  simpa [cyclicRealInvFftC_apply] using hcast

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_three]

private lemma cos_five_pi_div_three : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    cos_two_pi_div_three]
  norm_num

private lemma sin_five_pi_div_three : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
    sin_two_pi_div_three]

private lemma cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_two, neg_zero]

private lemma sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_two]

private lemma cos_add_nat_two_pi (x : ℝ) (q : ℕ) :
    Real.cos (x + (q : ℝ) * (2 * Real.pi)) = Real.cos x := by
  induction q with
  | zero => simp
  | succ q ih =>
    push_cast
    rw [show x + ((q : ℝ) + 1) * (2 * Real.pi) =
        (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, ih]

private lemma sin_add_nat_two_pi (x : ℝ) (q : ℕ) :
    Real.sin (x + (q : ℝ) * (2 * Real.pi)) = Real.sin x := by
  induction q with
  | zero => simp
  | succ q ih =>
    push_cast
    rw [show x + ((q : ℝ) + 1) * (2 * Real.pi) =
        (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, ih]

private def cosPi2 (m : ℕ) : ℝ :=
  if m % 4 = 0 then 1
  else if m % 4 = 1 then 0
  else if m % 4 = 2 then -1
  else 0

private def sinPi2 (m : ℕ) : ℝ :=
  if m % 4 = 0 then 0
  else if m % 4 = 1 then 1
  else if m % 4 = 2 then 0
  else -1

private lemma cos_nat_mul_pi_div_two (m : ℕ) :
    Real.cos ((m : ℝ) * (Real.pi / 2)) = cosPi2 m := by
  have hmod : (m : ℝ) * (Real.pi / 2) =
      ((m % 4 : ℕ) : ℝ) * (Real.pi / 2) + ((m / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
    have hm : m = m % 4 + 4 * (m / 4) := by omega
    conv_lhs => rw [hm]
    push_cast
    ring
  rw [hmod, cos_add_nat_two_pi]
  have hm4 : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  interval_cases h : m % 4
  · rw [show ((0 : ℕ) : ℝ) * (Real.pi / 2) = 0 by push_cast; ring, Real.cos_zero]
    dsimp [cosPi2]; rw [h]; norm_num
  · rw [show ((1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
    dsimp [cosPi2]; rw [h]; norm_num
  · rw [show ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by push_cast; ring, Real.cos_pi]
    dsimp [cosPi2]; rw [h]; norm_num
  · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 2) = 3 * Real.pi / 2 by push_cast; ring,
      cos_three_pi_div_two]
    dsimp [cosPi2]; rw [h]; norm_num

private lemma sin_nat_mul_pi_div_two (m : ℕ) :
    Real.sin ((m : ℝ) * (Real.pi / 2)) = sinPi2 m := by
  have hmod : (m : ℝ) * (Real.pi / 2) =
      ((m % 4 : ℕ) : ℝ) * (Real.pi / 2) + ((m / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
    have hm : m = m % 4 + 4 * (m / 4) := by omega
    conv_lhs => rw [hm]
    push_cast
    ring
  rw [hmod, sin_add_nat_two_pi]
  have hm4 : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  interval_cases h : m % 4
  · rw [show ((0 : ℕ) : ℝ) * (Real.pi / 2) = 0 by push_cast; ring, Real.sin_zero]
    dsimp [sinPi2]; rw [h]; norm_num
  · rw [show ((1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two]
    dsimp [sinPi2]; rw [h]; norm_num
  · rw [show ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by push_cast; ring, Real.sin_pi]
    dsimp [sinPi2]; rw [h]; norm_num
  · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 2) = 3 * Real.pi / 2 by push_cast; ring,
      sin_three_pi_div_two]
    dsimp [sinPi2]; rw [h]; norm_num

private noncomputable def cosPi3 (m : ℕ) : ℝ :=
  if m % 6 = 0 then 1
  else if m % 6 = 1 then 1 / 2
  else if m % 6 = 2 then -(1 / 2)
  else if m % 6 = 3 then -1
  else if m % 6 = 4 then -(1 / 2)
  else 1 / 2

private noncomputable def sinPi3 (m : ℕ) : ℝ :=
  if m % 6 = 0 then 0
  else if m % 6 = 1 then Real.sqrt 3 / 2
  else if m % 6 = 2 then Real.sqrt 3 / 2
  else if m % 6 = 3 then 0
  else if m % 6 = 4 then -(Real.sqrt 3 / 2)
  else -(Real.sqrt 3 / 2)

private lemma cos_nat_mul_pi_div_three (m : ℕ) :
    Real.cos ((m : ℝ) * (Real.pi / 3)) = cosPi3 m := by
  have hmod : (m : ℝ) * (Real.pi / 3) =
      ((m % 6 : ℕ) : ℝ) * (Real.pi / 3) + ((m / 6 : ℕ) : ℝ) * (2 * Real.pi) := by
    have hm : m = m % 6 + 6 * (m / 6) := by omega
    conv_lhs => rw [hm]
    push_cast
    ring
  rw [hmod, cos_add_nat_two_pi]
  have hm6 : m % 6 < 6 := Nat.mod_lt m (by norm_num)
  interval_cases h : m % 6
  · rw [show ((0 : ℕ) : ℝ) * (Real.pi / 3) = 0 by push_cast; ring, Real.cos_zero]
    dsimp [cosPi3]; rw [h]; norm_num
  · rw [show ((1 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 by push_cast; ring,
      Real.cos_pi_div_three]
    dsimp [cosPi3]; rw [h]; norm_num
  · rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi / 3 by push_cast; ring,
      cos_two_pi_div_three]
    dsimp [cosPi3]; rw [h]; norm_num
  · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring, Real.cos_pi]
    dsimp [cosPi3]; rw [h]; norm_num
  · rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) = 4 * Real.pi / 3 by push_cast; ring,
      cos_four_pi_div_three]
    dsimp [cosPi3]; rw [h]; norm_num
  · rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 5 * Real.pi / 3 by push_cast; ring,
      cos_five_pi_div_three]
    dsimp [cosPi3]; rw [h]; norm_num

private lemma sin_nat_mul_pi_div_three (m : ℕ) :
    Real.sin ((m : ℝ) * (Real.pi / 3)) = sinPi3 m := by
  have hmod : (m : ℝ) * (Real.pi / 3) =
      ((m % 6 : ℕ) : ℝ) * (Real.pi / 3) + ((m / 6 : ℕ) : ℝ) * (2 * Real.pi) := by
    have hm : m = m % 6 + 6 * (m / 6) := by omega
    conv_lhs => rw [hm]
    push_cast
    ring
  rw [hmod, sin_add_nat_two_pi]
  have hm6 : m % 6 < 6 := Nat.mod_lt m (by norm_num)
  interval_cases h : m % 6
  · rw [show ((0 : ℕ) : ℝ) * (Real.pi / 3) = 0 by push_cast; ring, Real.sin_zero]
    dsimp [sinPi3]; rw [h]; norm_num
  · rw [show ((1 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 by push_cast; ring,
      Real.sin_pi_div_three]
    dsimp [sinPi3]; rw [h]; norm_num
  · rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi / 3 by push_cast; ring,
      sin_two_pi_div_three]
    dsimp [sinPi3]; rw [h]; norm_num
  · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring, Real.sin_pi]
    dsimp [sinPi3]; rw [h]; norm_num
  · rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) = 4 * Real.pi / 3 by push_cast; ring,
      sin_four_pi_div_three]
    dsimp [sinPi3]; rw [h]; norm_num
  · rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 5 * Real.pi / 3 by push_cast; ring,
      sin_five_pi_div_three]
    dsimp [sinPi3]; rw [h]; norm_num

private noncomputable def mat2Entry (a : ℝ) (n j : ℕ) : ℝ :=
  if j = 0 then a
  else if n = 0 then a else -a

private noncomputable def mat3Entry (a b c : ℝ) (n j : ℕ) : ℝ :=
  if j = 0 then a
  else if j = 1 then (if n = 0 then b else -(b / 2))
  else if n = 0 then 0 else if n = 1 then c else -c

private noncomputable def mat4Entry (b : ℝ) (n j : ℕ) : ℝ :=
  if j = 0 then 1 / 2
  else if j = 1 then (if n = 0 then b else if n = 1 then 0 else if n = 2 then -b else 0)
  else if j = 2 then (if n = 0 then 0 else if n = 1 then b else if n = 2 then 0 else -b)
  else if n = 0 then 1 / 2 else if n = 1 then -(1 / 2) else if n = 2 then 1 / 2 else -(1 / 2)

private noncomputable def mat6Entry (a b : ℝ) (n j : ℕ) : ℝ :=
  if j = 0 then a
  else if j = 1 then
    (if n = 0 then b else if n = 1 then b / 2 else if n = 2 then -(b / 2)
     else if n = 3 then -b else if n = 4 then -(b / 2) else b / 2)
  else if j = 2 then
    (if n = 0 then 0 else if n = 1 then 1 / 2 else if n = 2 then 1 / 2
     else if n = 3 then 0 else if n = 4 then -(1 / 2) else -(1 / 2))
  else if j = 3 then
    (if n = 0 then b else if n = 1 then -(b / 2) else if n = 2 then -(b / 2)
     else if n = 3 then b else if n = 4 then -(b / 2) else -(b / 2))
  else if j = 4 then
    (if n = 0 then 0 else if n = 1 then 1 / 2 else if n = 2 then -(1 / 2)
     else if n = 3 then 0 else if n = 4 then 1 / 2 else -(1 / 2))
  else if n = 0 then a else if n = 1 then -a else if n = 2 then a
       else if n = 3 then -a else if n = 4 then a else -a

private lemma sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ i : ZMod 2, f i = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma sum_zmod3 {α : Type*} [AddCommMonoid α] (f : ZMod 3 → α) :
    ∑ i : ZMod 3, f i = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma sum_zmod4 {α : Type*} [AddCommMonoid α] (f : ZMod 4 → α) :
    ∑ i : ZMod 4, f i = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

private lemma sum_zmod22 {α : Type*} [AddCommMonoid α] (f : ZMod (2 * 2) → α) :
    ∑ i : ZMod (2 * 2), f i = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

private lemma sum_zmod6 {α : Type*} [AddCommMonoid α] (f : ZMod 6 → α) :
    ∑ i : ZMod 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 :=
  Fin.sum_univ_six f

private lemma zmod2_val0 : (0 : ZMod 2).val = 0 := rfl
private lemma zmod2_val1 : (1 : ZMod 2).val = 1 := rfl
private lemma zmod3_val0 : (0 : ZMod 3).val = 0 := rfl
private lemma zmod3_val1 : (1 : ZMod 3).val = 1 := rfl
private lemma zmod3_val2 : (2 : ZMod 3).val = 2 := rfl
private lemma zmod4_val0 : (0 : ZMod 4).val = 0 := rfl
private lemma zmod4_val1 : (1 : ZMod 4).val = 1 := rfl
private lemma zmod4_val2 : (2 : ZMod 4).val = 2 := rfl
private lemma zmod4_val3 : (3 : ZMod 4).val = 3 := rfl
private lemma zmod22_val0 : (0 : ZMod (2 * 2)).val = 0 := rfl
private lemma zmod22_val1 : (1 : ZMod (2 * 2)).val = 1 := rfl
private lemma zmod22_val2 : (2 : ZMod (2 * 2)).val = 2 := rfl
private lemma zmod22_val3 : (3 : ZMod (2 * 2)).val = 3 := rfl
private lemma zmod6_val0 : (0 : ZMod 6).val = 0 := rfl
private lemma zmod6_val1 : (1 : ZMod 6).val = 1 := rfl
private lemma zmod6_val2 : (2 : ZMod 6).val = 2 := rfl
private lemma zmod6_val3 : (3 : ZMod 6).val = 3 := rfl
private lemma zmod6_val4 : (4 : ZMod 6).val = 4 := rfl
private lemma zmod6_val5 : (5 : ZMod 6).val = 5 := rfl

private lemma ite_t {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_f {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma cyclicRealInvFft_2_eq (n j : ZMod 2) :
    cyclicRealInvFft 2 n j = mat2Entry (1 / Real.sqrt 2) n.val j.val := by
  rw [cyclicRealInvFft_apply]
  simp only [Nat.cast_ofNat]
  have hc : Real.cos (2 * Real.pi * ((2 / 2 : ℕ) : ℝ) * (n.val : ℝ) / 2) =
      cosPi2 (2 * n.val) := by
    rw [show 2 * Real.pi * ((2 / 2 : ℕ) : ℝ) * (n.val : ℝ) / 2 =
        ((2 * n.val : ℕ) : ℝ) * (Real.pi / 2) by push_cast; ring,
      cos_nat_mul_pi_div_two]
  have hn := n.val_lt
  have hj := j.val_lt
  interval_cases hjv : j.val
  · rw [ite_t rfl]; dsimp [mat2Entry]
  · rw [ite_f (by decide), ite_f (by decide), hc]
    interval_cases hnv : n.val <;> dsimp [mat2Entry, cosPi2] <;> norm_num

private lemma cyclicRealInvFft_3_eq (n j : ZMod 3) :
    cyclicRealInvFft 3 n j =
      mat3Entry (1 / Real.sqrt 3) (Real.sqrt (2 / 3)) (Real.sqrt 2 / 2) n.val j.val := by
  rw [cyclicRealInvFft_apply]
  simp only [Nat.cast_ofNat]
  have hc : Real.cos (2 * Real.pi * (1 : ℝ) * (n.val : ℝ) / 3) = cosPi3 (2 * n.val) := by
    rw [show 2 * Real.pi * (1 : ℝ) * (n.val : ℝ) / 3 =
        ((2 * n.val : ℕ) : ℝ) * (Real.pi / 3) by push_cast; ring,
      cos_nat_mul_pi_div_three]
  have hs : Real.sin (2 * Real.pi * (1 : ℝ) * (n.val : ℝ) / 3) = sinPi3 (2 * n.val) := by
    rw [show 2 * Real.pi * (1 : ℝ) * (n.val : ℝ) / 3 =
        ((2 * n.val : ℕ) : ℝ) * (Real.pi / 3) by push_cast; ring,
      sin_nat_mul_pi_div_three]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hn := n.val_lt
  have hj := j.val_lt
  interval_cases hjv : j.val
  · rw [ite_t rfl]; dsimp [mat3Entry]
  · rw [ite_f (by decide), ite_t (by decide), ite_t (by decide)]
    rw [show (((1 + 1) / 2 : ℕ) : ℝ) = 1 by norm_num, hc]
    interval_cases hnv : n.val <;> dsimp [mat3Entry, cosPi3] <;> norm_num <;> ring
  · rw [ite_f (by decide), ite_t (by decide), ite_f (by decide)]
    rw [show ((2 / 2 : ℕ) : ℝ) = 1 by norm_num, hs]
    interval_cases hnv : n.val <;> dsimp [mat3Entry, sinPi3] <;> norm_num <;>
      field_simp [hs3]

private lemma cyclicRealInvFft_4_eq (n j : ZMod 4) :
    cyclicRealInvFft 4 n j = mat4Entry (Real.sqrt (1 / 2)) n.val j.val := by
  rw [cyclicRealInvFft_apply]
  simp only [Nat.cast_ofNat]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h24 : Real.sqrt (2 / 4 : ℝ) = Real.sqrt (1 / 2) := by norm_num
  have hc (k : ℕ) :
      Real.cos (2 * Real.pi * (k : ℝ) * (n.val : ℝ) / 4) = cosPi2 (k * n.val) := by
    rw [show 2 * Real.pi * (k : ℝ) * (n.val : ℝ) / 4 =
        ((k * n.val : ℕ) : ℝ) * (Real.pi / 2) by push_cast; ring,
      cos_nat_mul_pi_div_two]
  have hs (k : ℕ) :
      Real.sin (2 * Real.pi * (k : ℝ) * (n.val : ℝ) / 4) = sinPi2 (k * n.val) := by
    rw [show 2 * Real.pi * (k : ℝ) * (n.val : ℝ) / 4 =
        ((k * n.val : ℕ) : ℝ) * (Real.pi / 2) by push_cast; ring,
      sin_nat_mul_pi_div_two]
  have h1d : (((1 + 1) / 2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  have h2d : ((2 / 2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  have h4d : ((4 / 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  have hn := n.val_lt
  have hj := j.val_lt
  interval_cases hjv : j.val
  · rw [ite_t rfl, h4]
    dsimp [mat4Entry]
  · rw [ite_f (by decide), ite_t (by decide), ite_t (by decide), h24, h1d, hc 1]
    interval_cases hnv : n.val <;> dsimp [mat4Entry, cosPi2] <;> norm_num
  · rw [ite_f (by decide), ite_t (by decide), ite_f (by decide), h24, h2d, hs 1]
    interval_cases hnv : n.val <;> dsimp [mat4Entry, sinPi2] <;> norm_num
  · rw [ite_f (by decide), ite_f (by decide), h4, h4d, hc 2]
    interval_cases hnv : n.val <;> dsimp [mat4Entry, cosPi2] <;> norm_num

private lemma cyclicRealInvFft_6_eq (n j : ZMod 6) :
    cyclicRealInvFft 6 n j = mat6Entry (1 / Real.sqrt 6) (Real.sqrt (1 / 3)) n.val j.val := by
  rw [cyclicRealInvFft_apply]
  simp only [Nat.cast_ofNat]
  have h26 : Real.sqrt (2 / 6 : ℝ) = Real.sqrt (1 / 3) := by norm_num
  have hc (k : ℕ) :
      Real.cos (2 * Real.pi * (k : ℝ) * (n.val : ℝ) / 6) = cosPi3 (k * n.val) := by
    rw [show 2 * Real.pi * (k : ℝ) * (n.val : ℝ) / 6 =
        ((k * n.val : ℕ) : ℝ) * (Real.pi / 3) by push_cast; ring,
      cos_nat_mul_pi_div_three]
  have hs (k : ℕ) :
      Real.sin (2 * Real.pi * (k : ℝ) * (n.val : ℝ) / 6) = sinPi3 (k * n.val) := by
    rw [show 2 * Real.pi * (k : ℝ) * (n.val : ℝ) / 6 =
        ((k * n.val : ℕ) : ℝ) * (Real.pi / 3) by push_cast; ring,
      sin_nat_mul_pi_div_three]
  have h1d : (((1 + 1) / 2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  have h2d : ((2 / 2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  have h3d : (((3 + 1) / 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  have h4d : ((4 / 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  have h6d : ((6 / 2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hn := n.val_lt
  have hj := j.val_lt
  interval_cases hjv : j.val
  · rw [ite_t rfl]; dsimp [mat6Entry]
  · rw [ite_f (by decide), ite_t (by decide), ite_t (by decide), h26, h1d, hc 1]
    interval_cases hnv : n.val <;> dsimp [mat6Entry, cosPi3] <;> norm_num <;> ring
  · rw [ite_f (by decide), ite_t (by decide), ite_f (by decide), h26, h2d, hs 1]
    interval_cases hnv : n.val <;> dsimp [mat6Entry, sinPi3] <;> norm_num <;>
      field_simp [hs3]
  · rw [ite_f (by decide), ite_t (by decide), ite_t (by decide), h26, h3d, hc 2]
    interval_cases hnv : n.val <;> dsimp [mat6Entry, cosPi3] <;> norm_num <;> ring
  · rw [ite_f (by decide), ite_t (by decide), ite_f (by decide), h26, h4d, hs 2]
    interval_cases hnv : n.val <;> dsimp [mat6Entry, sinPi3] <;> norm_num <;>
      field_simp [hs3]
  · rw [ite_f (by decide), ite_f (by decide), h6d, hc 3]
    interval_cases hnv : n.val <;> dsimp [mat6Entry, cosPi3] <;> norm_num

private lemma mat2Entry_orth (a : ℝ) (ha : a ^ 2 = 1 / 2) {i j : ℕ} (hi : i < 2) (hj : j < 2) :
    mat2Entry a 0 i * mat2Entry a 0 j + mat2Entry a 1 i * mat2Entry a 1 j =
      if i = j then 1 else 0 := by
  interval_cases i <;> interval_cases j <;>
    (first | rw [ite_t rfl] | rw [ite_f (by decide)]) <;>
    dsimp [mat2Entry] <;> norm_num <;> ring_nf <;> rw [ha] <;> ring

private lemma mat3Entry_orth (a b c : ℝ) (ha : a ^ 2 = 1 / 3) (hb : b ^ 2 = 2 / 3)
    (hc : c ^ 2 = 1 / 2) {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    mat3Entry a b c 0 i * mat3Entry a b c 0 j + mat3Entry a b c 1 i * mat3Entry a b c 1 j +
      mat3Entry a b c 2 i * mat3Entry a b c 2 j = if i = j then 1 else 0 := by
  interval_cases i <;> interval_cases j <;>
    (first | rw [ite_t rfl] | rw [ite_f (by decide)]) <;>
    dsimp [mat3Entry] <;> norm_num <;> ring_nf <;>
    (try rw [ha]) <;> (try rw [hb]) <;> (try rw [hc]) <;> ring

private lemma mat4Entry_orth (b : ℝ) (hb : b ^ 2 = 1 / 2) {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    mat4Entry b 0 i * mat4Entry b 0 j + mat4Entry b 1 i * mat4Entry b 1 j +
      mat4Entry b 2 i * mat4Entry b 2 j + mat4Entry b 3 i * mat4Entry b 3 j =
      if i = j then 1 else 0 := by
  interval_cases i <;> interval_cases j <;>
    (first | rw [ite_t rfl] | rw [ite_f (by decide)]) <;>
    dsimp [mat4Entry] <;> norm_num <;> ring_nf <;> rw [hb] <;> ring

private def vec6Z (n j : ℕ) : ℤ :=
  if j = 0 then 2
  else if j = 1 then
    (if n = 0 then 2 else if n = 1 then 1 else if n = 2 then -1
     else if n = 3 then -2 else if n = 4 then -1 else 1)
  else if j = 2 then
    (if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 1
     else if n = 3 then 0 else if n = 4 then -1 else -1)
  else if j = 3 then
    (if n = 0 then 2 else if n = 1 then -1 else if n = 2 then -1
     else if n = 3 then 2 else if n = 4 then -1 else -1)
  else if j = 4 then
    (if n = 0 then 0 else if n = 1 then 1 else if n = 2 then -1
     else if n = 3 then 0 else if n = 4 then 1 else -1)
  else if n = 0 then 2 else if n = 1 then -2 else if n = 2 then 2
       else if n = 3 then -2 else if n = 4 then 2 else -2

private noncomputable def scale6 (a b : ℝ) (j : ℕ) : ℝ :=
  if j = 0 ∨ j = 5 then a / 2
  else if j = 1 ∨ j = 3 then b / 2
  else 1 / 2

private lemma mat6Entry_eq (a b : ℝ) {n j : ℕ} (hn : n < 6) (hj : j < 6) :
    mat6Entry a b n j = scale6 a b j * (vec6Z n j : ℝ) := by
  interval_cases j <;> interval_cases n <;> dsimp [mat6Entry, scale6, vec6Z] <;> norm_num

private lemma vec6Z_dot_fin (i j : Fin 6) :
    vec6Z 0 i.1 * vec6Z 0 j.1 + vec6Z 1 i.1 * vec6Z 1 j.1 + vec6Z 2 i.1 * vec6Z 2 j.1 +
      vec6Z 3 i.1 * vec6Z 3 j.1 + vec6Z 4 i.1 * vec6Z 4 j.1 + vec6Z 5 i.1 * vec6Z 5 j.1 =
      if i.1 = j.1 then
        (if i.1 = 0 ∨ i.1 = 5 then (24 : ℤ) else if i.1 = 1 ∨ i.1 = 3 then 12 else 4)
      else 0 := by
  revert i j
  decide

private lemma mat6Entry_orth (a b : ℝ) (ha : a ^ 2 = 1 / 6) (hb : b ^ 2 = 1 / 3)
    {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    mat6Entry a b 0 i * mat6Entry a b 0 j + mat6Entry a b 1 i * mat6Entry a b 1 j +
      mat6Entry a b 2 i * mat6Entry a b 2 j + mat6Entry a b 3 i * mat6Entry a b 3 j +
      mat6Entry a b 4 i * mat6Entry a b 4 j + mat6Entry a b 5 i * mat6Entry a b 5 j =
      if i = j then 1 else 0 := by
  have hdot := congrArg (Int.cast (R := ℝ)) (vec6Z_dot_fin ⟨i, hi⟩ ⟨j, hj⟩)
  push_cast at hdot
  simp only [mat6Entry_eq a b (by decide : 0 < 6) hi, mat6Entry_eq a b (by decide : 0 < 6) hj,
    mat6Entry_eq a b (by decide : 1 < 6) hi, mat6Entry_eq a b (by decide : 1 < 6) hj,
    mat6Entry_eq a b (by decide : 2 < 6) hi, mat6Entry_eq a b (by decide : 2 < 6) hj,
    mat6Entry_eq a b (by decide : 3 < 6) hi, mat6Entry_eq a b (by decide : 3 < 6) hj,
    mat6Entry_eq a b (by decide : 4 < 6) hi, mat6Entry_eq a b (by decide : 4 < 6) hj,
    mat6Entry_eq a b (by decide : 5 < 6) hi, mat6Entry_eq a b (by decide : 5 < 6) hj]
  have hfac :
      (scale6 a b i * (vec6Z 0 i : ℝ)) * (scale6 a b j * (vec6Z 0 j : ℝ)) +
      (scale6 a b i * (vec6Z 1 i : ℝ)) * (scale6 a b j * (vec6Z 1 j : ℝ)) +
      (scale6 a b i * (vec6Z 2 i : ℝ)) * (scale6 a b j * (vec6Z 2 j : ℝ)) +
      (scale6 a b i * (vec6Z 3 i : ℝ)) * (scale6 a b j * (vec6Z 3 j : ℝ)) +
      (scale6 a b i * (vec6Z 4 i : ℝ)) * (scale6 a b j * (vec6Z 4 j : ℝ)) +
      (scale6 a b i * (vec6Z 5 i : ℝ)) * (scale6 a b j * (vec6Z 5 j : ℝ)) =
      scale6 a b i * scale6 a b j *
        ((vec6Z 0 i : ℝ) * vec6Z 0 j + (vec6Z 1 i : ℝ) * vec6Z 1 j +
          (vec6Z 2 i : ℝ) * vec6Z 2 j + (vec6Z 3 i : ℝ) * vec6Z 3 j +
          (vec6Z 4 i : ℝ) * vec6Z 4 j + (vec6Z 5 i : ℝ) * vec6Z 5 j) := by
    ring
  rw [hfac, hdot]
  by_cases hij : i = j
  · subst hij
    rw [ite_t rfl, ite_t rfl]
    interval_cases i <;> dsimp [scale6] <;> norm_num <;> ring_nf <;>
      (first | (rw [ha]; norm_num) | (rw [hb]; norm_num))
  · rw [ite_f hij, ite_f hij, mul_zero]

/-- Orthonormality of `cyclicRealInvFft 2`. -/
theorem cyclicRealInvFft_2_orth :
    (cyclicRealInvFft 2)ᵀ * cyclicRealInvFft 2 = 1 := by
  have ha : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, sum_zmod2]
  simp only [Matrix.transpose_apply, cyclicRealInvFft_2_eq, zmod2_val0, zmod2_val1]
  rw [mat2Entry_orth _ ha i.val_lt j.val_lt]
  simp [(ZMod.val_injective 2).eq_iff]

/-- Orthonormality of `cyclicRealInvFft 3`. -/
theorem cyclicRealInvFft_3_orth :
    (cyclicRealInvFft 3)ᵀ * cyclicRealInvFft 3 = 1 := by
  have ha : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hb : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hc : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, sum_zmod3]
  simp only [Matrix.transpose_apply, cyclicRealInvFft_3_eq, zmod3_val0, zmod3_val1, zmod3_val2]
  rw [mat3Entry_orth _ _ _ ha hb hc i.val_lt j.val_lt]
  simp [(ZMod.val_injective 3).eq_iff]

/-- Orthonormality of `cyclicRealInvFft 4`. -/
theorem cyclicRealInvFft_4_orth :
    (cyclicRealInvFft 4)ᵀ * cyclicRealInvFft 4 = 1 := by
  have hb : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, sum_zmod4]
  simp only [Matrix.transpose_apply, cyclicRealInvFft_4_eq, zmod4_val0, zmod4_val1, zmod4_val2,
    zmod4_val3]
  rw [mat4Entry_orth _ hb i.val_lt j.val_lt]
  simp [(ZMod.val_injective 4).eq_iff]

/-- Orthonormality of `cyclicRealInvFft 6`. -/
theorem cyclicRealInvFft_6_orth :
    (cyclicRealInvFft 6)ᵀ * cyclicRealInvFft 6 = 1 := by
  have ha : (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hb : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, sum_zmod6]
  simp only [Matrix.transpose_apply, cyclicRealInvFft_6_eq, zmod6_val0, zmod6_val1, zmod6_val2,
    zmod6_val3, zmod6_val4, zmod6_val5]
  rw [mat6Entry_orth _ _ ha hb i.val_lt j.val_lt]
  simp [(ZMod.val_injective 6).eq_iff]

/-- `cyclicLowpassMap 3` (`√2 [I_3; 0_3]`) is a valid spectral transfer map between the real
Fourier bases of `C_6` and `C_3` (`N = 6 ≡ 2 mod 4`). -/
theorem isPerfectSubsamplingMap_cyclicLowpassMap_real_6 :
    IsPerfectSubsamplingMap (cyclicSubsamplingMatrix 3) (cyclicRealInvFftC (2 * 3))
      (cyclicRealInvFftC 3) (cyclicLowpassMap 3) := by
  rw [isPerfectSubsamplingMap_iff]
  have h6 : cyclicRealInvFft (2 * 3) = cyclicRealInvFft 6 := rfl
  have hr6 : (1 / Real.sqrt 6) * Real.sqrt 2 = 1 / Real.sqrt 3 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity), one_mul,
      show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    ring
  have h13 : Real.sqrt (1 / 3) * Real.sqrt 2 = Real.sqrt (2 / 3) := by
    rw [← Real.sqrt_mul (by norm_num)]
    ring_nf
  norm_num at hr6 h13
  ext m j
  rw [Matrix.mul_apply]
  have hm := m.val_lt
  have hj := j.val_lt
  have hm2 : 2 * m.val < 2 * 3 := by omega
  let n₀ : ZMod (2 * 3) := ((2 * m.val : ℕ) : ZMod (2 * 3))
  let k₀ : ZMod (2 * 3) := (j.val : ZMod (2 * 3))
  have hn₀ : n₀.val = 2 * m.val := ZMod.val_natCast_of_lt hm2
  have hk₀ : k₀.val = j.val := ZMod.val_natCast_of_lt (lt_trans hj (by omega))
  rw [Finset.sum_eq_single n₀]
  · rw [cyclicSubsamplingMatrix_apply, hn₀, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      one_mul, Matrix.mul_apply, Finset.sum_eq_single k₀]
    · rw [cyclicLowpassMap_apply, hk₀, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        cyclicRealInvFftC_apply, cyclicRealInvFftC_apply, h6, cyclicRealInvFft_6_eq,
        cyclicRealInvFft_3_eq, hn₀, hk₀, ← Complex.ofReal_mul]
      refine congrArg Complex.ofReal ?_
      interval_cases hm' : m.val <;> interval_cases hj' : j.val <;>
        dsimp [mat3Entry, mat6Entry] <;> norm_num <;>
        (first | exact hr6.symm | (rw [← h13]; ring) | ring)
    · intro k _ hk
      have hne : k.val ≠ j.val := fun h ↦ hk (ZMod.val_injective (2 * 3) (h.trans hk₀.symm))
      simp [cyclicLowpassMap_apply, hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro n _ hn
    have hne : 2 * m.val ≠ n.val :=
      fun h ↦ hn (ZMod.val_injective (2 * 3) (h.symm.trans hn₀.symm))
    simp [cyclicSubsamplingMatrix_apply, hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Perfect reconstruction for `N = 6` (`M = 3`, `N ≡ 2 mod 4`) in the orthonormal real Fourier
basis with `cyclicLowpassMap 3` (`√2 [I_3; 0_3]`). -/
theorem cyclicRealInvFft_6_reconstruction (x : ZMod (2 * 3) → ℂ)
    (hx : ∀ k : ZMod (2 * 3), 3 ≤ k.val → ((cyclicRealInvFftC (2 * 3))ᵀ *ᵥ x) k = 0) :
    interpMatrix (bandlimitedBasis (cyclicRealInvFftC (2 * 3)) (cyclicLowpassMap 3))
        (cyclicRealInvFftC 3)ᵀ *ᵥ
        (cyclicSubsamplingMatrix 3 *ᵥ x) = x := by
  have h3 := cyclicRealInvFftC_transpose_mul_self 3 cyclicRealInvFft_3_orth
  have h6 : (cyclicRealInvFftC (2 * 3))ᵀ * cyclicRealInvFftC (2 * 3) = 1 :=
    cyclicRealInvFftC_transpose_mul_self (2 * 3) cyclicRealInvFft_6_orth
  refine perfect_reconstruction_of_mem_eigenspace
    (c := (1 : ℂ)) one_ne_zero
    h6
    (mul_eq_one_comm.mp h6)
    ((conjTranspose_cyclicRealInvFftC (2 * 3)).trans (one_smul _ _).symm)
    isPerfectSubsamplingMap_cyclicLowpassMap_real_6
    h3
    ((mem_one_eigenspace_fourierBandProj_cyclicLowpassMap_iff 3 _).mpr hx)

/-- Squared `ℓ²`-norm of the unnormalized `1 / √N` cosine mode on `C_4` (`src/method.tex:281`):
its value is `1 / 2`. -/
theorem cyclicRealUnnormCos_norm_sq :
    ∑ n : Fin 4,
      ((1 / Real.sqrt 4) * Real.cos (2 * Real.pi * 1 * (n : ℝ) / 4)) ^ 2 = 1 / 2 := by
  rw [Fin.sum_univ_four]
  have h3 : Real.cos (2 * Real.pi * 3 / 4) = 0 := by
    rw [show 2 * Real.pi * 3 / 4 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc0 : ((0 : Fin 4) : ℝ) = 0 := by norm_num
  have hc1 : ((1 : Fin 4) : ℝ) = 1 := by norm_num
  have hc2 : ((2 : Fin 4) : ℝ) = 2 := by norm_num
  have hc3 : ((3 : Fin 4) : ℝ) = 3 := by norm_num
  rw [hc0, hc1, hc2, hc3, h4]
  rw [show 2 * Real.pi * 1 * 0 / 4 = 0 by ring,
    show 2 * Real.pi * 1 * 1 / 4 = Real.pi / 2 by ring,
    show 2 * Real.pi * 1 * 2 / 4 = Real.pi by ring,
    show 2 * Real.pi * 1 * 3 / 4 = 2 * Real.pi * 3 / 4 by ring,
    Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, h3]
  norm_num

/-- Erratum witness (`src/method.tex:281`): the unnormalized `(1 / √4) cos(2πn/4)` basis vector
on `C_4` does not have unit norm (`1 / 2 ≠ 1`), omitting the `√2` factor. -/
theorem cyclicRealUnnormCos_norm_sq_ne_one :
    ∑ n : Fin 4,
      ((1 / Real.sqrt 4) * Real.cos (2 * Real.pi * 1 * (n : ℝ) / 4)) ^ 2 ≠ 1 := by
  rw [cyclicRealUnnormCos_norm_sq]
  norm_num

/-- Erratum witness (`src/method.tex:285`): for the orthonormal real Fourier bases on `C_4` and
`C_2`, the naive map `cyclicLowpassMap 2 = √2 [I_2; 0_2]` fails
`ℱ_{C_2,ℝ}⁻¹ = 𝒮 * ℱ_{C_4,ℝ}⁻¹ * ℳ_naive` because the Nyquist column differs by `√2`. -/
theorem cyclicRealFour_naive_M_ne :
    cyclicRealInvFftC 2 ≠
      cyclicSubsamplingMatrix 2 * (cyclicRealInvFftC (2 * 2) * cyclicLowpassMap 2) := by
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  have h4 : cyclicRealInvFft (2 * 2) = cyclicRealInvFft 4 := rfl
  rw [Matrix.mul_apply, sum_zmod22] at h01
  have hmul (n : ZMod (2 * 2)) :
      (cyclicRealInvFftC (2 * 2) * cyclicLowpassMap 2) n 1 =
        ∑ k : ZMod (2 * 2), cyclicRealInvFftC (2 * 2) n k * cyclicLowpassMap 2 k 1 := by
    rw [Matrix.mul_apply]
  simp only [hmul, sum_zmod22, cyclicRealInvFftC_apply, cyclicSubsamplingMatrix_apply,
    cyclicLowpassMap_apply, h4, cyclicRealInvFft_4_eq, cyclicRealInvFft_2_eq,
    zmod22_val0, zmod22_val1, zmod22_val2, zmod22_val3, zmod2_val0, zmod2_val1] at h01
  dsimp [mat4Entry, mat2Entry] at h01
  norm_num at h01

/-- Repaired spectral transfer map for `C_4 → C_2` in the orthonormal real Fourier basis, with
`√2` on the constant mode `(0, 0)` and `1` on the Nyquist mode `(1, 1)`. -/
noncomputable def cyclicRealFourRepairedMap : Matrix (ZMod (2 * 2)) (ZMod 2) ℂ :=
  Matrix.of fun k j ↦
    if k.val = 0 ∧ j.val = 0 then (Real.sqrt 2 : ℂ)
    else if k.val = 1 ∧ j.val = 1 then 1
    else 0

/-- Definitional unfolding of `cyclicRealFourRepairedMap`. -/
theorem cyclicRealFourRepairedMap_def :
    cyclicRealFourRepairedMap =
      Matrix.of fun (k : ZMod (2 * 2)) (j : ZMod 2) ↦
        if k.val = 0 ∧ j.val = 0 then (Real.sqrt 2 : ℂ)
        else if k.val = 1 ∧ j.val = 1 then 1
        else 0 :=
  (rfl)

/-- Entrywise formula for `cyclicRealFourRepairedMap`. -/
@[simp]
theorem cyclicRealFourRepairedMap_apply (k : ZMod (2 * 2)) (j : ZMod 2) :
    cyclicRealFourRepairedMap k j =
      if k.val = 0 ∧ j.val = 0 then (Real.sqrt 2 : ℂ)
      else if k.val = 1 ∧ j.val = 1 then 1
      else 0 :=
  (rfl)

/-- The repaired map `cyclicRealFourRepairedMap` satisfies
`ℱ_{C_2,ℝ}⁻¹ = 𝒮 * (ℱ_{C_4,ℝ}⁻¹ * ℳ_repaired)`. -/
theorem isPerfectSubsamplingMap_cyclicRealFourRepairedMap :
    IsPerfectSubsamplingMap (cyclicSubsamplingMatrix 2) (cyclicRealInvFftC (2 * 2))
      (cyclicRealInvFftC 2) cyclicRealFourRepairedMap := by
  rw [isPerfectSubsamplingMap_iff]
  have h4 : cyclicRealInvFft (2 * 2) = cyclicRealInvFft 4 := rfl
  have h2 : (1 / 2 : ℝ) * Real.sqrt 2 = 1 / Real.sqrt 2 := by
    rw [div_eq_mul_inv, eq_div_iff (by positivity), mul_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h2C : (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
    simpa [Complex.ofReal_mul] using congrArg Complex.ofReal h2
  ext m j
  rw [Matrix.mul_apply]
  have hm := m.val_lt
  have hj := j.val_lt
  have hm2 : 2 * m.val < 2 * 2 := by omega
  let n₀ : ZMod (2 * 2) := ((2 * m.val : ℕ) : ZMod (2 * 2))
  let k₀ : ZMod (2 * 2) := (j.val : ZMod (2 * 2))
  have hn₀ : n₀.val = 2 * m.val := ZMod.val_natCast_of_lt hm2
  have hk₀ : k₀.val = j.val := ZMod.val_natCast_of_lt (lt_trans hj (by omega))
  rw [Finset.sum_eq_single n₀]
  · rw [cyclicSubsamplingMatrix_apply, hn₀, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      one_mul, Matrix.mul_apply, Finset.sum_eq_single k₀]
    · rw [cyclicRealFourRepairedMap_apply, hk₀, cyclicRealInvFftC_apply, cyclicRealInvFftC_apply,
        h4, cyclicRealInvFft_4_eq, cyclicRealInvFft_2_eq, hn₀, hk₀]
      interval_cases hm' : m.val <;> interval_cases hj' : j.val <;>
        dsimp [mat4Entry, mat2Entry] <;> norm_num <;> exact h2C.symm
    · intro k _ hk
      have hne : k.val ≠ j.val := fun h ↦ hk (ZMod.val_injective (2 * 2) (h.trans hk₀.symm))
      have hk0 : ¬ (k.val = 0 ∧ j.val = 0) := fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)
      have hk1 : ¬ (k.val = 1 ∧ j.val = 1) := fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)
      rw [cyclicRealFourRepairedMap_apply, ite_f hk0, ite_f hk1, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro n _ hn
    have hne : 2 * m.val ≠ n.val :=
      fun h ↦ hn (ZMod.val_injective (2 * 2) (h.symm.trans hn₀.symm))
    simp [cyclicSubsamplingMatrix_apply, hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- The Fourier-domain projector of `cyclicRealFourRepairedMap` is still `diag(1, 1, 0, 0)`. -/
theorem fourierBandProj_cyclicRealFourRepairedMap (i j : ZMod (2 * 2)) :
    fourierBandProj cyclicRealFourRepairedMap i j = if i = j ∧ i.val < 2 then 1 else 0 := by
  let D : Matrix (ZMod 2) (ZMod 2) ℂ :=
    Matrix.diagonal fun k ↦ if k.val = 0 then (2 : ℂ) else 1
  let Dinv : Matrix (ZMod 2) (ZMod 2) ℂ :=
    Matrix.diagonal fun k ↦ if k.val = 0 then (2 : ℂ)⁻¹ else 1
  have hgram : cyclicRealFourRepairedMapᴴ * cyclicRealFourRepairedMap = D := by
    ext a b
    rw [Matrix.mul_apply, sum_zmod22]
    simp only [Matrix.conjTranspose_apply, cyclicRealFourRepairedMap_apply, D,
      Matrix.diagonal_apply, zmod22_val0, zmod22_val1, zmod22_val2, zmod22_val3]
    by_cases hab : a = b
    · subst hab
      have ha := a.val_lt
      interval_cases a.val
      · simp only [↓reduceIte, Nat.reduceEqDiff, and_self, and_false, Complex.star_def,
          Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      · simp
    · have ha := a.val_lt
      have hb := b.val_lt
      have hne : a.val ≠ b.val := fun h ↦ hab (ZMod.val_injective 2 h)
      simp only [hab, ↓reduceIte]
      interval_cases a.val <;> interval_cases b.val <;> simp_all
  have hinv : D⁻¹ = Dinv := by
    refine Matrix.inv_eq_left_inv ?_
    change Dinv * D = 1
    dsimp [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      split_ifs <;> norm_num
    · simp [hab]
  rw [fourierBandProj_apply, hgram, hinv]
  have hprod (r : ZMod (2 * 2)) :
      (cyclicRealFourRepairedMap * Dinv) r =
        fun c ↦ ∑ k : ZMod 2, cyclicRealFourRepairedMap r k * Dinv k c :=
    funext fun c ↦ by rw [Matrix.mul_apply]
  rw [Matrix.mul_apply, sum_zmod2]
  simp only [hprod, sum_zmod2, Matrix.conjTranspose_apply, cyclicRealFourRepairedMap_apply,
    Dinv, Matrix.diagonal_apply, zmod2_val0, zmod2_val1, Nat.reduceEqDiff, ↓reduceIte,
    mul_one]
  have hi := i.val_lt
  have hj := j.val_lt
  have hval : (if i = j ∧ i.val < 2 then (1 : ℂ) else 0) =
      if i.val = j.val ∧ i.val < 2 then 1 else 0 := by
    simp only [(ZMod.val_injective (2 * 2)).eq_iff]
  rw [hval]
  interval_cases i.val <;> interval_cases j.val <;> norm_num
  rw [mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Repaired perfect reconstruction for `N = 4` (`M = 2`) in the orthonormal real Fourier basis
using `cyclicRealFourRepairedMap`. -/
theorem cyclicRealInvFft_4_repaired_reconstruction (x : ZMod (2 * 2) → ℂ)
    (hx : ∀ k : ZMod (2 * 2), 2 ≤ k.val → ((cyclicRealInvFftC (2 * 2))ᵀ *ᵥ x) k = 0) :
    interpMatrix (bandlimitedBasis (cyclicRealInvFftC (2 * 2)) cyclicRealFourRepairedMap)
        (cyclicRealInvFftC 2)ᵀ *ᵥ
        (cyclicSubsamplingMatrix 2 *ᵥ x) = x := by
  have h2 := cyclicRealInvFftC_transpose_mul_self 2 cyclicRealInvFft_2_orth
  have h4 : (cyclicRealInvFftC (2 * 2))ᵀ * cyclicRealInvFftC (2 * 2) = 1 :=
    cyclicRealInvFftC_transpose_mul_self (2 * 2) cyclicRealInvFft_4_orth
  have heig :
      fourierBandProj cyclicRealFourRepairedMap *ᵥ ((cyclicRealInvFftC (2 * 2))ᵀ *ᵥ x) =
        (cyclicRealInvFftC (2 * 2))ᵀ *ᵥ x := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    by_cases hi : i.val < 2
    · rw [Finset.sum_eq_single i]
      · simp only [fourierBandProj_cyclicRealFourRepairedMap, hi, and_self, ↓reduceIte, one_mul]
      · intro j _ hj
        simp only [fourierBandProj_cyclicRealFourRepairedMap, hj.symm, false_and, ↓reduceIte,
          zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hzero : ((cyclicRealInvFftC (2 * 2))ᵀ *ᵥ x) i = 0 := hx i (Nat.not_lt.mp hi)
      rw [hzero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [fourierBandProj_cyclicRealFourRepairedMap, hi, and_false, ↓reduceIte, zero_mul]
  refine perfect_reconstruction_of_mem_eigenspace
    (c := (1 : ℂ)) one_ne_zero
    h4
    (mul_eq_one_comm.mp h4)
    ((conjTranspose_cyclicRealInvFftC (2 * 2)).trans (one_smul _ _).symm)
    isPerfectSubsamplingMap_cyclicRealFourRepairedMap
    h2
    heig

end RealFourier

/-! ### 3. Peter–Weyl normalization note and non-vacuous subgroup sampling witness -/

section NonVacuousWitness

/-- Normalization separation on `G = Multiplicative (ZMod 2)` (`src/prelim.tex:54,59` vs
`src/supp.tex:289`): `(invFourierMatrix G)ᴴ ≠ fourierMatrix G` because
`(invFourierMatrix G)ᴴ = 2 • fourierMatrix G`. -/
theorem invFourierMatrix_conjTranspose_ne_fourierMatrix_zmod2 :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let _ : DiscreteTopology G := ⟨rfl⟩
    let _ : MeasurableSpace G := borel G
    let _ : BorelSpace G := ⟨rfl⟩
    (invFourierMatrix G)ᴴ ≠ fourierMatrix G := by
  intro G _ _ _ _ heq
  classical
  have _ : Finite (IrrepClass ℂ G) := TauCeti.finite_irrepClass ℂ G
  let _ : Fintype (IrrepClass ℂ G) := Fintype.ofFinite _
  have hcard : Fintype.card G = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have h2 : (2 : ℂ) • fourierMatrix G = (1 : ℂ) • fourierMatrix G := by
    calc
      (2 : ℂ) • fourierMatrix G
        = (Fintype.card G : ℂ) • fourierMatrix G := by rw [hcard]; norm_num
      _ = (invFourierMatrix G)ᴴ := (conjTranspose_invFourierMatrix G).symm
      _ = (1 : ℂ) • fourierMatrix G := by rw [heq, one_smul]
  have hzero : fourierMatrix G = 0 := by
    have hsub := sub_eq_zero.mpr h2
    rw [← sub_smul] at hsub
    norm_num at hsub
    exact hsub
  have hmul := fourierMatrix_mul_invFourierMatrix G
  rw [hzero, Matrix.zero_mul] at hmul
  have hirr : 0 < Fintype.card (IrrepIndex G) := by
    rw [card_irrepIndex_eq_card G, hcard]
    decide
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hirr
  have hx := congrFun (congrFun hmul x) x
  simp at hx

/-- Non-vacuous witness for `subgroup_sampling_theorem` on `G = Multiplicative (ZMod 4)` and the
proper subgroup `H = Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))` of order `2`: there
exist a spectral transfer map `M` and a non-constant signal `x : G → ℂ` in the 1-eigenspace of
`fourierBandProj M` that is perfectly reconstructed from `subsamplingMatrix G H *ᵥ x`. -/
theorem exists_nonvacuous_subgroup_sampling_witness :
    let G := Multiplicative (ZMod 4)
    let _ : TopologicalSpace G := ⊥
    let _ : DiscreteTopology G := ⟨rfl⟩
    let _ : MeasurableSpace G := borel G
    let _ : BorelSpace G := ⟨rfl⟩
    let H : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    let _ : Finite (IrrepClass ℂ G) := TauCeti.finite_irrepClass ℂ G
    let _ : Fintype (IrrepClass ℂ G) := Fintype.ofFinite _
    let _ : Finite H := Subtype.finite
    let _ : Fintype H := Fintype.ofFinite _
    let _ : Finite (IrrepClass ℂ H) := TauCeti.finite_irrepClass ℂ H
    let _ : Fintype (IrrepClass ℂ H) := Fintype.ofFinite _
    let _ : DecidableEq (IrrepIndex H) := Classical.decEq _
    Fintype.card H = 2 ∧ H < ⊤ ∧
      ∃ (M : Matrix (IrrepIndex G) (IrrepIndex H) ℂ) (x : G → ℂ),
        IsPerfectSubsamplingMap (subsamplingMatrix G H) (invFourierMatrix G)
          (invFourierMatrix H) M ∧
        (∃ g₁ g₂ : G, x g₁ ≠ x g₂) ∧
        fourierBandProj M *ᵥ (fourierMatrix G *ᵥ x) = fourierMatrix G *ᵥ x ∧
        interpMatrix (bandlimitedBasis (invFourierMatrix G) M) (fourierMatrix H) *ᵥ
            (subsamplingMatrix G H *ᵥ x) = x := by
  intro G _ _ _ _ H _ _ _ _ _ _ _
  classical
  let g₂ : G := Multiplicative.ofAdd (2 : ZMod 4)
  have hord : orderOf g₂ = 2 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩
    · change Multiplicative.ofAdd ((2 : ZMod 4) + (2 : ZMod 4)) = 1
      decide
    · intro m hm0 hm2
      interval_cases m
      decide
  have hcardH : Fintype.card H = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord]
  have hcardG : Fintype.card G = 4 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hHlt : H < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hnat : Nat.card H = Nat.card (⊤ : Subgroup G) :=
      congrArg (fun K : Subgroup G ↦ Nat.card K) htop
    have hEq : Fintype.card H = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, hnat, Nat.card_eq_fintype_card]
      exact Fintype.card_congr Subgroup.topEquiv.toEquiv
    omega
  obtain ⟨M, hM⟩ := exists_isPerfectSubsamplingMap G H
  let B := bandlimitedBasis (invFourierMatrix G) M
  let h₀ : H := ⟨g₂, Subgroup.mem_zpowers g₂⟩
  have hh₀ : h₀ ≠ 1 := by
    intro h
    have hv := congrArg Subtype.val h
    exact absurd hv (by decide)
  let fH : H → ℂ := fun h ↦ if h = 1 then 1 else 0
  let x : G → ℂ := B *ᵥ (fourierMatrix H *ᵥ fH)
  have hsub : subsamplingMatrix G H *ᵥ x = fH := by
    dsimp only [x, B]
    rw [Matrix.mulVec_mulVec, bandlimitedBasis_def, ← isPerfectSubsamplingMap_iff.mp hM,
      Matrix.mulVec_mulVec, invFourierMatrix_mul_fourierMatrix H, Matrix.one_mulVec]
  have hx1 : x 1 = 1 := by
    have := congrFun hsub 1
    simpa [subsamplingMatrix_mulVec, fH] using this
  have hx0 : x g₂ = 0 := by
    have := congrFun hsub h₀
    simpa [subsamplingMatrix_mulVec, fH, hh₀, h₀] using this
  have hxnc : ∃ a b : G, x a ≠ x b := ⟨1, g₂, by rw [hx1, hx0]; exact one_ne_zero⟩
  have hU : IsUnit (Bᴴ * B) :=
    (isUnit_conjTranspose_mul_of_isPerfectSubsamplingMap hM
      (fourierMatrix_mul_invFourierMatrix H)).2
  have hdet : IsUnit (Bᴴ * B).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hproj : signalBandProj B *ᵥ x = x := by
    dsimp only [x]
    rw [signalBandProj_def, Matrix.mulVec_mulVec]
    have hB3 : (B * (Bᴴ * B)⁻¹ * Bᴴ) * B = B := by
      calc
        (B * (Bᴴ * B)⁻¹ * Bᴴ) * B
          = B * ((Bᴴ * B)⁻¹ * (Bᴴ * B)) := by simp only [Matrix.mul_assoc]
        _ = B * (1 : Matrix (IrrepIndex H) (IrrepIndex H) ℂ) := by
            rw [Matrix.nonsing_inv_mul _ hdet]
        _ = B := Matrix.mul_one B
    rw [hB3]
  have hx_eig : fourierBandProj M *ᵥ (fourierMatrix G *ᵥ x) = fourierMatrix G *ᵥ x := by
    have hstep := fourierBandProj_mulVec_fourierMatrix_signalBandProj G hM x
    dsimp only at hstep
    rwa [show bandlimitedBasis (invFourierMatrix G) M = B from rfl, hproj] at hstep
  exact ⟨hcardH, hHlt, M, x, hM, hxnc, hx_eig, subgroup_sampling_theorem G hM hx_eig⟩

end NonVacuousWitness

end Papers.arxiv_2504_17258
