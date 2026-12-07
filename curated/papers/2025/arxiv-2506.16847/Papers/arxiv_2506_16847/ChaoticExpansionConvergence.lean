module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Hybrid Zernike-Lyapunov
   Framework for Aberration-Based Statistical Wavefront Reconstruction of Chaotic Optical
   Surfaces", arXiv:2506.16847 (v1), https://arxiv.org/abs/2506.16847v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike
public import PaperLib.Analysis.OrthogonalPolynomials.ZernikeFourier
public import PaperLib.Analysis.OrthogonalPolynomials.ZernikeHilbertBasis
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2506_16847.ChaoticExpansion

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chaotic Zernike OSA Enumeration, $L^2$ Truncation, and Appendix E Convergence Proofs

Continuation of `Papers.arxiv_2506_16847.ChaoticExpansion` formalizing under standard Lean
axioms the single-index OSA/ANSI enumeration, Section 3.3 $L^2$ truncation convergence, and Appendix
E decay and uniform convergence theorems (together with compiled errata counterexamples) from Moriya
(`arXiv:2506.16847v1`):
1. **OSA/ANSI Single-Index Enumeration** (`ACH_16.tex:1831–1832`, `1870`): `zernikeOSAIndex`,
   `zernikeOSADecode`, `zernikeOSAEquiv : Polynomial.ValidZernikeIndex ≃ ℕ`, quadratic radial
   bounds, `zernikeDiskOSA`, and `chaoticZernikePartialSum`.
2. **Section 3.3 Fractal Decay & $L^2$ Truncation Convergence** (`\ref{eq:truncation_error}`–
   `\ref{eq:absolute_convergence}`): `chaoticDecayExponent`, `summable_chaotic_rpow_decay`,
   `chaotic_truncation_l2_sq_le`, `chaotic_truncation_l2_le_sqrt`, and
   `erratum_chaotic_truncation_l2_unsquared` (`ACH_16.tex:656` omits the square on the $L^2$ norm).
3. **Appendix E Theorems 1–2 & Errata** (`\ref{eq:decay_theorem}`, `\ref{eq:uniform_convergence}`):
   `erratum_zernike_fourier_appendix_e` (`ACH_16.tex:1835–1845` prefactor/phase/normalization),
   `chaoticWeight_le_osa_rpow`, `plancherelChaoticWeight_le_osa_rpow`,
   `pupilChaoticWeight_le_osa_rpow`, `tendstoUniformlyOn_chaoticZernike_of_rpow_gt_five_halves`,
   `tendstoUniformlyOn_chaoticZernike_of_boundedFreq`, `erratum_zernike_sup_norm_gt_one`, and
   `erratum_chaotic_uniform_convergence_gamma_three_halves` (`ACH_16.tex:1892–1898`).

Source: `ACH_16.tex` (Sec. 3.3 L647–679, App. E L1808–1900).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_16847

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Real Topology

/-! ### Section 3: Standard OSA/ANSI Single-Index Enumeration Bijection -/

section OSAEnumeration

/-- Standard OSA/ANSI zero-based single-index enumeration:
$j = \frac{n(n+2) + m}{2} = \frac{n(n+1)}{2} + \frac{n+m}{2}$ (`ACH_16.tex:1831–1832`, `1870`). -/
def zernikeOSAIndex (k : Polynomial.ValidZernikeIndex) : ℕ :=
  k.1.1 * (k.1.1 + 1) / 2 + ((k.1.1 : ℤ) + k.1.2).toNat / 2

/-- Definitional equation for `zernikeOSAIndex`. -/
theorem zernikeOSAIndex_def (k : Polynomial.ValidZernikeIndex) :
    zernikeOSAIndex k = k.1.1 * (k.1.1 + 1) / 2 + ((k.1.1 : ℤ) + k.1.2).toNat / 2 := by rfl

/-- Exact algebraic OSA/ANSI relation `(2 * zernikeOSAIndex k : ℤ) = n * (n + 2) + m`. -/
theorem zernikeOSAIndex_eq_formula (k : Polynomial.ValidZernikeIndex) :
    (2 * zernikeOSAIndex k : ℤ) = (k.1.1 : ℤ) * ((k.1.1 : ℤ) + 2) + k.1.2 := by
  rcases k with ⟨⟨n, m⟩, hk⟩
  rw [Polynomial.validZernikeIndex_iff] at hk
  dsimp only [zernikeOSAIndex]
  have htri : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  have hnm_nn : 0 ≤ (n : ℤ) + m := by omega
  have hnm_div : 2 * (((n : ℤ) + m).toNat / 2) = ((n : ℤ) + m).toNat := by omega
  have hnat : 2 * (n * (n + 1) / 2 + ((n : ℤ) + m).toNat / 2) =
      n * (n + 1) + ((n : ℤ) + m).toNat := by rw [mul_add, htri, hnm_div]
  have hz : ((2 * (n * (n + 1) / 2 + ((n : ℤ) + m).toNat / 2) : ℕ) : ℤ) =
      (n : ℤ) * ((n : ℤ) + 1) + ((n : ℤ) + m) := by
    rw [hnat]; push_cast; rw [Int.toNat_of_nonneg hnm_nn]
  push_cast at hz ⊢; linarith

/-- Recursive inverse decoding `ℕ → ℕ × ℤ` of the OSA/ANSI single-index ordering. -/
def zernikeOSADecode : ℕ → ℕ × ℤ
  | 0 => (0, 0)
  | j + 1 =>
    let p := zernikeOSADecode j
    if p.2 < (p.1 : ℤ) then (p.1, p.2 + 2) else (p.1 + 1, -((p.1 + 1 : ℕ) : ℤ))

/-- Every decoded pair `zernikeOSADecode j` is a valid Zernike index. -/
theorem zernikeOSADecode_valid (j : ℕ) :
    Polynomial.validZernikeIndex (zernikeOSADecode j).1 (zernikeOSADecode j).2 := by
  induction j with
  | zero => simp [zernikeOSADecode, Polynomial.validZernikeIndex_iff]
  | succ j ih =>
    simp only [Polynomial.validZernikeIndex_iff] at ih ⊢
    rcases hp : zernikeOSADecode j with ⟨n, m⟩
    rw [hp] at ih
    simp only [zernikeOSADecode, hp]
    split_ifs with hlt
    · exact ⟨by omega, by omega⟩
    · refine ⟨?_, ?_⟩
      · rw [Int.natAbs_neg, Int.natAbs_natCast]
      · rw [Int.natAbs_neg, Int.natAbs_natCast, Nat.sub_self, Nat.zero_mod]

/-- Right-inverse identity: `zernikeOSAIndex` recovers `j` on `zernikeOSADecode j`. -/
theorem zernikeOSAIndex_decode (j : ℕ) :
    zernikeOSAIndex ⟨zernikeOSADecode j, zernikeOSADecode_valid j⟩ = j := by
  induction j with
  | zero => simp [zernikeOSAIndex, zernikeOSADecode]
  | succ j ih =>
    have hval := zernikeOSADecode_valid j
    rw [Polynomial.validZernikeIndex_iff] at hval
    rcases hp : zernikeOSADecode j with ⟨n, m⟩
    rw [hp] at hval
    have hih : n * (n + 1) / 2 + ((n : ℤ) + m).toNat / 2 = j := by
      simpa [zernikeOSAIndex, hp] using ih
    have htri : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
    have htri_succ : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
      have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
      omega
    simp only [zernikeOSAIndex, zernikeOSADecode, hp]
    split_ifs with hlt
    · have htoNat : ((n : ℤ) + (m + 2)).toNat = ((n : ℤ) + m).toNat + 2 := by omega
      dsimp only; rw [htoNat]; omega
    · dsimp only
      rw [show (((n + 1 : ℕ) : ℤ) + -((n + 1 : ℕ) : ℤ)) = 0 by ring]
      simp only [Int.toNat_zero, Nat.zero_div, add_zero, htri_succ]; omega

private lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

/-- Injectivity of `zernikeOSAIndex` on `Polynomial.ValidZernikeIndex`. -/
theorem zernikeOSAIndex_injective : Function.Injective zernikeOSAIndex := by
  intro k₁ k₂ heq
  have hn_eq : k₁.1.1 = k₂.1.1 := by
    have hlt_absurd : ∀ a b : Polynomial.ValidZernikeIndex,
        a.1.1 < b.1.1 → zernikeOSAIndex a < zernikeOSAIndex b := fun a b hlt ↦ by
      rcases a with ⟨⟨n₁, m₁⟩, ha⟩; rcases b with ⟨⟨n₂, m₂⟩, hb⟩
      rw [Polynomial.validZernikeIndex_iff] at ha hb; dsimp only at hlt
      have htri_succ : (n₁ + 1) * (n₁ + 2) / 2 = n₁ * (n₁ + 1) / 2 + (n₁ + 1) := by
        have h1 : (n₁ + 1) * (n₁ + 2) = n₁ * (n₁ + 1) + 2 * (n₁ + 1) := by ring
        omega
      have hmono : (n₁ + 1) * (n₁ + 2) / 2 ≤ n₂ * (n₂ + 1) / 2 := tri_mono hlt
      dsimp only [zernikeOSAIndex]; omega
    rcases lt_trichotomy k₁.1.1 k₂.1.1 with hlt | hEq | hgt
    · exact absurd heq (hlt_absurd k₁ k₂ hlt).ne
    · exact hEq
    · exact absurd heq.symm (hlt_absurd k₂ k₁ hgt).ne
  have hf1 := zernikeOSAIndex_eq_formula k₁; have hf2 := zernikeOSAIndex_eq_formula k₂
  rw [heq, hn_eq] at hf1
  exact Subtype.ext (Prod.ext hn_eq (by linarith))

/-- Canonical OSA/ANSI single-index bijection `Polynomial.ValidZernikeIndex ≃ ℕ`. -/
def zernikeOSAEquiv : Polynomial.ValidZernikeIndex ≃ ℕ where
  toFun := zernikeOSAIndex
  invFun j := ⟨zernikeOSADecode j, zernikeOSADecode_valid j⟩
  left_inv k := zernikeOSAIndex_injective (zernikeOSAIndex_decode (zernikeOSAIndex k))
  right_inv := zernikeOSAIndex_decode

/-- Forward evaluation of `zernikeOSAEquiv`. -/
@[simp, grind =] theorem zernikeOSAEquiv_apply (k : Polynomial.ValidZernikeIndex) :
    zernikeOSAEquiv k = zernikeOSAIndex k := by rfl

/-- Inverse evaluation of `zernikeOSAEquiv`. -/
@[simp, grind =] theorem zernikeOSAEquiv_symm_apply (j : ℕ) :
    (zernikeOSAEquiv.symm j).1 = zernikeOSADecode j := by rfl

/-- Triangular lower bound `n * (n + 1) / 2 ≤ zernikeOSAIndex k`. -/
theorem tri_le_zernikeOSAIndex (k : Polynomial.ValidZernikeIndex) :
    k.1.1 * (k.1.1 + 1) / 2 ≤ zernikeOSAIndex k := Nat.le_add_right _ _

/-- Quadratic upper bound `zernikeOSAIndex k + 1 ≤ (n + 1) ^ 2`. -/
theorem zernikeOSAIndex_add_one_le_sq (k : Polynomial.ValidZernikeIndex) :
    zernikeOSAIndex k + 1 ≤ (k.1.1 + 1) ^ 2 := by
  rcases k with ⟨⟨n, m⟩, hk⟩
  rw [Polynomial.validZernikeIndex_iff] at hk; dsimp only [zernikeOSAIndex]
  have hs : ((n : ℤ) + m).toNat / 2 ≤ n := by omega
  have htri : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  have h2 : 2 * (n * (n + 1) / 2 + ((n : ℤ) + m).toNat / 2 + 1) ≤ 2 * (n + 1) ^ 2 := by nlinarith
  omega

/-- Real square-root radial lower bound `√(zernikeOSAIndex k + 1) ≤ n + 1`. -/
theorem sqrt_zernikeOSAIndex_add_one_le (k : Polynomial.ValidZernikeIndex) :
    Real.sqrt ((zernikeOSAIndex k : ℝ) + 1) ≤ (k.1.1 : ℝ) + 1 := by
  rw [Real.sqrt_le_iff]; exact ⟨by positivity, by exact_mod_cast zernikeOSAIndex_add_one_le_sq k⟩

/-- Radial-order quadratic upper bound `(n + 1) ^ 2 ≤ 4 * (zernikeOSAIndex k + 1)`. -/
theorem radial_add_one_sq_le_four_mul_zernikeOSAIndex_add_one
    (k : Polynomial.ValidZernikeIndex) :
    (k.1.1 + 1) ^ 2 ≤ 4 * (zernikeOSAIndex k + 1) := by
  have htri : 2 * (k.1.1 * (k.1.1 + 1) / 2) = k.1.1 * (k.1.1 + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k.1.1))
  have hle := tri_le_zernikeOSAIndex k; nlinarith

/-- Quarter-power OSA bound `Polynomial.zernikeNormConst k.1.1 k.1.2 ≤ 2 * (j + 1) ^ (1 / 4)`. -/
theorem zernikeNormConst_le_two_mul_osa_rpow (k : Polynomial.ValidZernikeIndex) :
    Polynomial.zernikeNormConst k.1.1 k.1.2 ≤
      2 * ((zernikeOSAIndex k : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  set n := k.1.1; set j := zernikeOSAIndex k
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ (2 * Real.sqrt ((j : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hj_pos.le]
    have hnat : ((n + 1) ^ 2 : ℝ) ≤ (4 * (j + 1) : ℝ) := by
      exact_mod_cast radial_add_one_sq_le_four_mul_zernikeOSAIndex_add_one k
    linarith
  have hn_le : (n : ℝ) + 1 ≤ 2 * Real.sqrt ((j : ℝ) + 1) := by
    nlinarith [Real.sqrt_nonneg ((j : ℝ) + 1)]
  have hnc_le : Polynomial.zernikeNormConst k.1.1 k.1.2 ≤ Real.sqrt (2 * ((n : ℝ) + 1)) := by
    rw [Polynomial.zernikeNormConst_def]
    exact Real.sqrt_le_sqrt (by split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) n])
  calc Polynomial.zernikeNormConst k.1.1 k.1.2
      ≤ Real.sqrt (2 * ((n : ℝ) + 1)) := hnc_le
    _ ≤ Real.sqrt (4 * Real.sqrt ((j : ℝ) + 1)) := Real.sqrt_le_sqrt (by linarith)
    _ = 2 * Real.sqrt (Real.sqrt ((j : ℝ) + 1)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    _ = 2 * ((j : ℝ) + 1) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow (Real.sqrt _), Real.sqrt_eq_rpow ((j : ℝ) + 1),
          ← Real.rpow_mul hj_pos.le]; norm_num

/-- Real Cartesian Zernike mode indexed by its OSA/ANSI single index `j : ℕ`. -/
def zernikeDiskOSA (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Polynomial.zernikeDisk (zernikeOSAEquiv.symm j).1.1 (zernikeOSAEquiv.symm j).1.2 x

/-- Definitional equation for `zernikeDiskOSA`. -/
theorem zernikeDiskOSA_def (j : ℕ) :
    zernikeDiskOSA j =
      Polynomial.zernikeDisk (zernikeOSAEquiv.symm j).1.1 (zernikeOSAEquiv.symm j).1.2 :=
  by rfl

/-- Pointwise evaluation of `zernikeDiskOSA`. -/
@[simp, grind =] theorem zernikeDiskOSA_apply (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDiskOSA j x =
      Polynomial.zernikeDisk (zernikeOSAEquiv.symm j).1.1 (zernikeOSAEquiv.symm j).1.2 x :=
  by rfl

/-- Continuity of `zernikeDiskOSA j` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem continuous_zernikeDiskOSA (j : ℕ) : Continuous (zernikeDiskOSA j) :=
  Polynomial.continuous_zernikeDisk _ _

/-- Truncated chaotic Zernike partial sum $\sum_{j=0}^{N-1} C_j Z_j(\mathbf{x})$
(`ACH_16.tex` Section 2.3, `\ref{eq:chaotic_zernike}`, L435). -/
def chaoticZernikePartialSum (N : ℕ) (C : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j ∈ Finset.range N, C j * zernikeDiskOSA j x

/-- Definitional equation for `chaoticZernikePartialSum`. -/
theorem chaoticZernikePartialSum_def (N : ℕ) (C : ℕ → ℝ) :
    chaoticZernikePartialSum N C = fun x ↦ ∑ j ∈ Finset.range N, C j * zernikeDiskOSA j x :=
  by rfl

/-- Pointwise evaluation of `chaoticZernikePartialSum`. -/
@[simp, grind =] theorem chaoticZernikePartialSum_apply (N : ℕ) (C : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    chaoticZernikePartialSum N C x = ∑ j ∈ Finset.range N, C j * zernikeDiskOSA j x := by rfl

/-- Continuity of every finite partial sum `chaoticZernikePartialSum N C`. -/
@[fun_prop] theorem continuous_chaoticZernikePartialSum (N : ℕ) (C : ℕ → ℝ) :
    Continuous (chaoticZernikePartialSum N C) :=
  continuous_finsetSum (Finset.range N) fun j _ ↦ continuous_const.mul (continuous_zernikeDiskOSA j)

end OSAEnumeration

/-! ### Section 4: Section 3.3 Fractal Decay & $L^2$ Truncation Convergence + Erratum -/

section Section33Convergence

/-- Fractal decay exponent $\gamma(D_f) = 1 + D_f / 2$ (`ACH_16.tex` `\ref{eq:polynomial_decay}`,
L669). -/
def chaoticDecayExponent (D_f : ℝ) : ℝ := 1 + D_f / 2

/-- Definitional equation for `chaoticDecayExponent`. -/
theorem chaoticDecayExponent_def : chaoticDecayExponent = fun D_f ↦ 1 + D_f / 2 := by rfl

/-- Pointwise evaluation of `chaoticDecayExponent`. -/
@[simp, grind =] theorem chaoticDecayExponent_apply (D_f : ℝ) :
    chaoticDecayExponent D_f = 1 + D_f / 2 := by rfl

/-- Lower bound `3 / 2 ≤ chaoticDecayExponent D_f` whenever `1 ≤ D_f` (L669). -/
theorem three_halves_le_chaoticDecayExponent {D_f : ℝ} (hD : 1 ≤ D_f) :
    3 / 2 ≤ chaoticDecayExponent D_f := by rw [chaoticDecayExponent_apply]; linarith

/-- Absolute convergence of polynomial-decay weights (`ACH_16.tex` `\ref{eq:absolute_convergence}`,
L673): for `1 < γ`, `j ↦ C₀ * (j + 1) ^ (-γ)` is summable. -/
theorem summable_chaotic_rpow_decay (C₀ : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    Summable (fun j : ℕ ↦ C₀ * ((j : ℝ) + 1) ^ (-γ)) := by
  have hshift : Summable (fun j : ℕ ↦ ((((j + 1 : ℕ) : ℝ) ^ γ)⁻¹)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hγ)
  refine (hshift.mul_left C₀).congr fun j ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

private lemma normSq_tail_hilbertBasis {C : ℕ → ℝ} (hC : Summable (fun j : ℕ ↦ C j ^ 2)) :
    ∃ Φ : Lp ℝ 2 Polynomial.zernikeDiskMeasure,
      HasSum (fun j : ℕ ↦
        C j • Polynomial.zernikeDiskHilbertBasis ℝ (zernikeOSAEquiv.symm j)) Φ ∧
      ∀ N : ℕ, ‖Φ - ∑ j ∈ Finset.range N,
          C j • Polynomial.zernikeDiskHilbertBasis ℝ (zernikeOSAEquiv.symm j)‖ ^ 2 =
        ∑' j : ℕ, (if N ≤ j then C j ^ 2 else 0) := by
  let b₀ := Polynomial.zernikeDiskHilbertBasis ℝ
  let C' : Polynomial.ValidZernikeIndex → ℝ := fun k ↦ C (zernikeOSAEquiv k)
  have hC' : Summable (fun k : Polynomial.ValidZernikeIndex ↦ C' k ^ 2) :=
    (zernikeOSAEquiv.summable_iff).mpr hC
  have hmem : Memℓp C' 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [Real.rpow_two] using hC'
  let c : lp (fun _ : Polynomial.ValidZernikeIndex ↦ ℝ) 2 := ⟨C', hmem⟩
  let Φ : Lp ℝ 2 Polynomial.zernikeDiskMeasure := b₀.repr.symm c
  have hreprΦ : b₀.repr Φ = c := b₀.repr.apply_symm_apply c
  have hhasSum : HasSum (fun j : ℕ ↦ C j • b₀ (zernikeOSAEquiv.symm j)) Φ := by
    refine ((zernikeOSAEquiv.symm.hasSum_iff).mpr (b₀.hasSum_repr Φ)).congr_fun fun j ↦ ?_
    dsimp [Function.comp_def]; rw [hreprΦ]
    have hcj : (c (zernikeOSAEquiv.symm j) : ℝ) = C j := by
      dsimp only [c, C']; rw [zernikeOSAEquiv.apply_symm_apply]
    rw [hcj]
  refine ⟨Φ, hhasSum, fun N ↦ ?_⟩
  let S_N : Lp ℝ 2 Polynomial.zernikeDiskMeasure :=
    ∑ j ∈ Finset.range N, C j • b₀ (zernikeOSAEquiv.symm j)
  have horth := orthonormal_iff_ite.mp b₀.orthonormal
  have hrepr_sub : ∀ k : Polynomial.ValidZernikeIndex,
      b₀.repr (Φ - S_N) k = if N ≤ zernikeOSAEquiv k then C' k else 0 := fun k ↦ by
    have hSN : b₀.repr S_N k = if zernikeOSAEquiv k ∈ Finset.range N then C' k else 0 := by
      rw [b₀.repr_apply_apply, inner_sum]
      have hterm : ∀ j ∈ Finset.range N,
          inner ℝ (b₀ k) (C j • b₀ (zernikeOSAEquiv.symm j)) =
            if j = zernikeOSAEquiv k then C' k else 0 := fun j _ ↦ by
        rw [real_inner_smul_right, horth k (zernikeOSAEquiv.symm j)]
        by_cases hkj : j = zernikeOSAEquiv k
        · have hk' : k = zernikeOSAEquiv.symm j :=
            zernikeOSAEquiv.injective (by rw [zernikeOSAEquiv.apply_symm_apply, hkj])
          rw [← hk', ← hkj]; simp only [↓reduceIte, mul_one, C', hkj]
        · have hk' : k ≠ zernikeOSAEquiv.symm j := fun h ↦
            hkj (by rw [h, zernikeOSAEquiv.apply_symm_apply])
          simp only [hk', hkj, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hreprΦ, hSN]
    by_cases hlt : zernikeOSAEquiv k < N
    · have hmem' : zernikeOSAEquiv k ∈ Finset.range N := Finset.mem_range.mpr hlt
      have hnle : ¬ N ≤ zernikeOSAIndex k := by
        simpa only [zernikeOSAEquiv_apply] using Nat.not_le_of_lt hlt
      change C' k - (if zernikeOSAEquiv k ∈ Finset.range N then C' k else 0) =
        if N ≤ zernikeOSAIndex k then C' k else 0
      simp only [hmem', hnle, ↓reduceIte, sub_self]
    · have hnmem' : zernikeOSAEquiv k ∉ Finset.range N := fun hm ↦ hlt (Finset.mem_range.mp hm)
      have hle : N ≤ zernikeOSAIndex k := by
        simpa only [zernikeOSAEquiv_apply] using Nat.le_of_not_lt hlt
      change C' k - (if zernikeOSAEquiv k ∈ Finset.range N then C' k else 0) =
        if N ≤ zernikeOSAIndex k then C' k else 0
      simp only [hnmem', hle, ↓reduceIte, sub_zero]
  have hnorm_sq := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b₀.repr (Φ - S_N))
  rw [ENNReal.toReal_ofNat, Real.rpow_two, b₀.repr.norm_map (Φ - S_N)] at hnorm_sq
  have hcongr : (fun k : Polynomial.ValidZernikeIndex ↦ ‖b₀.repr (Φ - S_N) k‖ ^ (2 : ℝ)) =
      fun k ↦ if N ≤ zernikeOSAEquiv k then C (zernikeOSAEquiv k) ^ 2 else 0 := by
    ext k; rw [hrepr_sub k, Real.rpow_two, Real.norm_eq_abs, sq_abs]; split_ifs <;> simp [C']
  rw [hcongr] at hnorm_sq; rw [← hnorm_sq.tsum_eq]
  have hsum_eq := zernikeOSAEquiv.symm.tsum_eq
    (fun k ↦ if N ≤ zernikeOSAEquiv k then C (zernikeOSAEquiv k) ^ 2 else 0)
  simpa only [Function.comp_def, zernikeOSAEquiv.apply_symm_apply] using hsum_eq.symm

/-- **Repaired Section 3.3 $L^2$ Truncation Bound (squared form)**: for summable nonnegative
weights `ω` and bounded `|ξ j| ≤ 1`, the chaotic Zernike expansion converges in
`Lp ℝ 2 Polynomial.zernikeDiskMeasure` to `Φ` with squared $L^2$ truncation error at most
`∑' j, if N ≤ j then ω j else 0`. -/
theorem chaotic_truncation_l2_sq_le {ω ξ : ℕ → ℝ} (hω_nn : ∀ j, 0 ≤ ω j) (hω_sum : Summable ω)
    (hξ : ∀ j, |ξ j| ≤ 1) :
    let b : ℕ → Lp ℝ 2 Polynomial.zernikeDiskMeasure :=
      fun j ↦ Polynomial.zernikeDiskHilbertBasis ℝ (zernikeOSAEquiv.symm j)
    let C : ℕ → ℝ := fun j ↦ chaoticModalCoeff (ω j) (ξ j)
    ∃ Φ : Lp ℝ 2 Polynomial.zernikeDiskMeasure,
      HasSum (fun j : ℕ ↦ C j • b j) Φ ∧
      ∀ N : ℕ, ‖Φ - ∑ j ∈ Finset.range N, C j • b j‖ ^ 2 ≤
        ∑' j : ℕ, (if N ≤ j then ω j else 0) := by
  dsimp only; let C : ℕ → ℝ := fun j ↦ chaoticModalCoeff (ω j) (ξ j)
  have hC_sq_le : ∀ j, C j ^ 2 ≤ ω j := fun j ↦ chaoticModalCoeff_sq_le (hω_nn j) (hξ j)
  have hC_sum : Summable (fun j : ℕ ↦ C j ^ 2) :=
    hω_sum.of_nonneg_of_le (fun j ↦ sq_nonneg _) hC_sq_le
  obtain ⟨Φ, hhas, htail⟩ := normSq_tail_hilbertBasis hC_sum
  refine ⟨Φ, hhas, fun N ↦ ?_⟩; rw [htail N]
  have hs1 : Summable (fun j : ℕ ↦ if N ≤ j then C j ^ 2 else 0) :=
    hC_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
  have hs2 : Summable (fun j : ℕ ↦ if N ≤ j then ω j else 0) :=
    hω_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> [exact hω_nn j; exact le_rfl])
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact hω_nn j])
  exact hs1.tsum_le_tsum (fun j ↦ by split_ifs <;> [exact hC_sq_le j; exact le_rfl]) hs2

/-- **Repaired Section 3.3 $L^2$ Truncation Bound (square-root form)**: the $L^2$ truncation error
is bounded by `√(∑' j, if N ≤ j then ω j else 0)`. -/
theorem chaotic_truncation_l2_le_sqrt {ω ξ : ℕ → ℝ} (hω_nn : ∀ j, 0 ≤ ω j) (hω_sum : Summable ω)
    (hξ : ∀ j, |ξ j| ≤ 1) :
    let b : ℕ → Lp ℝ 2 Polynomial.zernikeDiskMeasure :=
      fun j ↦ Polynomial.zernikeDiskHilbertBasis ℝ (zernikeOSAEquiv.symm j)
    let C : ℕ → ℝ := fun j ↦ chaoticModalCoeff (ω j) (ξ j)
    ∃ Φ : Lp ℝ 2 Polynomial.zernikeDiskMeasure,
      HasSum (fun j : ℕ ↦ C j • b j) Φ ∧
      ∀ N : ℕ, ‖Φ - ∑ j ∈ Finset.range N, C j • b j‖ ≤
        Real.sqrt (∑' j : ℕ, if N ≤ j then ω j else 0) := by
  obtain ⟨Φ, hhas, hsq⟩ := chaotic_truncation_l2_sq_le hω_nn hω_sum hξ
  exact ⟨Φ, hhas, fun N ↦ Real.le_sqrt_of_sq_le (hsq N)⟩

/-- **Section 3.3 Erratum Counterexample (`ACH_16.tex:656`, `\ref{eq:truncation_error}`)**: with
`ω j = if j = 1 then 1 / 4 else 0` and `ξ j = 1`, at `N = 1` the $L^2$ truncation error is
`1 / 2`, strictly exceeding the tail weight sum `1 / 4`, refuting the unsquared bound. -/
theorem erratum_chaotic_truncation_l2_unsquared :
    let b : ℕ → Lp ℝ 2 Polynomial.zernikeDiskMeasure :=
      fun j ↦ Polynomial.zernikeDiskHilbertBasis ℝ (zernikeOSAEquiv.symm j)
    let ω : ℕ → ℝ := fun j ↦ if j = 1 then (1 / 4 : ℝ) else 0
    let ξ : ℕ → ℝ := fun _ ↦ 1
    let C : ℕ → ℝ := fun j ↦ chaoticModalCoeff (ω j) (ξ j)
    ∃ Φ : Lp ℝ 2 Polynomial.zernikeDiskMeasure,
      HasSum (fun j : ℕ ↦ C j • b j) Φ ∧
      ‖Φ - ∑ j ∈ Finset.range 1, C j • b j‖ = 1 / 2 ∧
      (∑' j : ℕ, if 1 ≤ j then ω j else 0) = 1 / 4 ∧
      (∑' j : ℕ, if 1 ≤ j then ω j else 0) < ‖Φ - ∑ j ∈ Finset.range 1, C j • b j‖ := by
  dsimp only
  let b : ℕ → Lp ℝ 2 Polynomial.zernikeDiskMeasure :=
    fun j ↦ Polynomial.zernikeDiskHilbertBasis ℝ (zernikeOSAEquiv.symm j)
  let ω : ℕ → ℝ := fun j ↦ if j = 1 then (1 / 4 : ℝ) else 0
  let ξ : ℕ → ℝ := fun _ ↦ 1
  let C : ℕ → ℝ := fun j ↦ chaoticModalCoeff (ω j) (ξ j)
  have hC : ∀ j, C j = if j = 1 then (1 / 2 : ℝ) else 0 := fun j ↦ by
    dsimp only [C, ω, ξ]; rw [chaoticModalCoeff_def]; split_ifs
    · rw [mul_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · simp
  have hsum0 : ∑ j ∈ Finset.range 1, C j • b j = 0 := by simp [Finset.range_one, hC]
  have hb1 : ‖b 1‖ = 1 :=
    (Polynomial.zernikeDiskHilbertBasis ℝ).orthonormal.1 (zernikeOSAEquiv.symm 1)
  have hnorm_eq : ‖(1 / 2 : ℝ) • b 1 - ∑ j ∈ Finset.range 1, C j • b j‖ = 1 / 2 := by
    rw [hsum0, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), hb1, mul_one]
  have htail_eq : (∑' j : ℕ, if 1 ≤ j then ω j else 0) = 1 / 4 := by
    have hfun : (fun j : ℕ ↦ if 1 ≤ j then ω j else 0) =
        fun j ↦ if j = 1 then (1 / 4 : ℝ) else 0 := by
      ext j; dsimp only [ω]; split_ifs <;> first | rfl | omega
    rw [hfun, tsum_ite_eq]
  refine ⟨(1 / 2 : ℝ) • b 1, ?_, hnorm_eq, htail_eq, ?_⟩
  · have hfun : (fun j : ℕ ↦ C j • b j) = fun j ↦ if j = 1 then (1 / 2 : ℝ) • b 1 else 0 := by
      ext j; rw [hC j]; split_ifs with h <;> [subst h; skip] <;> simp
    rw [hfun]; exact hasSum_ite_eq 1 ((1 / 2 : ℝ) • b 1)
  · rw [hnorm_eq, htail_eq]; norm_num

end Section33Convergence

/-! ### Section 5: Appendix E Theorems 1–2 & Erratum Counterexamples -/

section AppendixE

private lemma besselJ_pos_of_lt_pi_div_two {ν x : ℝ} (hν : 1 / 2 < ν) (hx0 : 0 < x)
    (hxpi : x < Real.pi / 2) : 0 < Real.besselJ ν x := by
  rw [Real.besselJ_eq_poisson_integral (by linarith) hx0]
  refine mul_pos (div_pos (Real.rpow_pos_of_pos (half_pos hx0) ν)
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith)))) ?_
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t)
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
    (((continuous_const.sub (continuous_id.pow 2)).rpow_const fun _ ↦ Or.inr (by linarith)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have hf_nn : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).le
  exact intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hf_cont
    (fun t ht ↦ hf_nn t (Set.Ioc_subset_Icc_self ht)) ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩

/-- **Appendix E Zernike–Fourier Prefactor, Phase, and Normalization Erratum
(`ACH_16.tex:1835–1845`)**: at `ξ = !₂[(4π)⁻¹, 0]`, Appendix E's formula differs from the exact
unit-disk integral in the missing `π` factor at `(0, 0)`, the phase sign `-i` vs `i` and missing
`π` at `(1, 1)`, and the omitted `√(n + 1) = √2` normalization on the LHS. -/
theorem erratum_zernike_fourier_appendix_e :
    let ξ : EuclideanSpace ℝ (Fin 2) := !₂[(4 * Real.pi)⁻¹, 0]
    let appendixEFormula : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun n m f ↦
      Complex.I ^ m * (-1 : ℂ) ^ ((n - m) / 2) * Real.sqrt ((n : ℝ) + 1) *
        (Real.besselJ ((n : ℝ) + 1) (2 * Real.pi * ‖f‖) / (Real.pi * ‖f‖)) *
        Complex.exp ((m : ℂ) * Complex.arg ⟨f 0, f 1⟩ * Complex.I)
    0 < Real.besselJ 1 (1 / 2) ∧
    0 < Real.besselJ 2 (1 / 2) ∧
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeComplex 0 0 x * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) =
      (4 * Real.pi * Real.besselJ 1 (1 / 2) : ℝ) ∧
    appendixEFormula 0 0 ξ = (4 * Real.besselJ 1 (1 / 2) : ℝ) ∧
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeComplex 0 0 x * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) ≠
      appendixEFormula 0 0 ξ ∧
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeComplex 1 1 x * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) =
      -Complex.I * Real.sqrt 2 * (4 * Real.pi * Real.besselJ 2 (1 / 2) : ℝ) ∧
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeComplex 1 1 x * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) ≠
      appendixEFormula 1 1 ξ ∧
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeComplex 1 1 x * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) ≠
      Complex.I * Real.sqrt 2 * (4 * Real.pi * Real.besselJ 2 (1 / 2) : ℝ) ∧
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((Real.sqrt 2 : ℂ)⁻¹ * Polynomial.zernikeComplex 1 1 x) *
        Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) ≠
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Polynomial.zernikeComplex 1 1 x *
          Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) := by
  dsimp only; set ξ : EuclideanSpace ℝ (Fin 2) := !₂[(4 * Real.pi)⁻¹, 0]
  let appendixEFormula : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun n m f ↦
    Complex.I ^ m * (-1 : ℂ) ^ ((n - m) / 2) * Real.sqrt ((n : ℝ) + 1) *
      (Real.besselJ ((n : ℝ) + 1) (2 * Real.pi * ‖f‖) / (Real.pi * ‖f‖)) *
      Complex.exp ((m : ℂ) * Complex.arg ⟨f 0, f 1⟩ * Complex.I)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hJ1 : 0 < Real.besselJ 1 (1 / 2) :=
    besselJ_pos_of_lt_pi_div_two (by norm_num) (by norm_num) (by linarith)
  have hJ2 : 0 < Real.besselJ 2 (1 / 2) :=
    besselJ_pos_of_lt_pi_div_two (by norm_num) (by norm_num) (by linarith)
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [ξ, Real.pi_ne_zero] at h00
  have hξ_norm : ‖ξ‖ = (4 * Real.pi)⁻¹ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [ξ, Real.pi_pos.le]
  have h2piξ : 2 * Real.pi * ‖ξ‖ = 1 / 2 := by
    rw [hξ_norm]; field_simp [Real.pi_ne_zero]; norm_num
  have hpiξ : Real.pi * ‖ξ‖ = (4 : ℝ)⁻¹ := by rw [hξ_norm]; field_simp [Real.pi_ne_zero]
  have harg : Complex.arg ⟨ξ 0, ξ 1⟩ = 0 := by
    rw [show (⟨ξ 0, ξ 1⟩ : ℂ) = ((4 * Real.pi)⁻¹ : ℝ) by apply Complex.ext <;> simp [ξ]]
    exact Complex.arg_ofReal_of_nonneg (by positivity)
  have hI00 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeComplex 0 0 x * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I) =
      ((4 * Real.pi * Real.besselJ 1 (1 / 2) : ℝ) : ℂ) := by
    rw [Polynomial.integral_zernikeComplex_mul_cexp (by decide) (by decide) hξ_ne,
      h2piξ, hξ_norm, harg]
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one,
      zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat, div_inv_eq_mul]; ring
  have hA00 : appendixEFormula 0 0 ξ = ((4 * Real.besselJ 1 (1 / 2) : ℝ) : ℂ) := by
    dsimp only [appendixEFormula]
    rw [h2piξ, harg, show (Real.pi : ℂ) * (‖ξ‖ : ℂ) = (4 : ℂ)⁻¹ by
      rw [← Complex.ofReal_mul, hpiξ]; push_cast; rfl]
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one,
      zero_mul, Complex.exp_zero, mul_one, div_inv_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]; ring
  have hne00 : ((4 * Real.pi * Real.besselJ 1 (1 / 2) : ℝ) : ℂ) ≠
      ((4 * Real.besselJ 1 (1 / 2) : ℝ) : ℂ) := fun h ↦ by
    have hr := Complex.ofReal_injective h; nlinarith
  have hI11 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeComplex 1 1 x * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I) =
      -Complex.I * Real.sqrt 2 * ((4 * Real.pi * Real.besselJ 2 (1 / 2) : ℝ) : ℂ) := by
    rw [Polynomial.integral_zernikeComplex_mul_cexp (by decide) (by decide) hξ_ne,
      h2piξ, hξ_norm, harg]
    simp only [pow_one, Nat.sub_self, Nat.zero_div, pow_zero, mul_one, Nat.cast_one,
      show (1 : ℝ) + 1 = 2 by norm_num, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
      div_inv_eq_mul]; ring
  have hA11 : appendixEFormula 1 1 ξ =
      Complex.I * Real.sqrt 2 * ((4 * Real.besselJ 2 (1 / 2) : ℝ) : ℂ) := by
    dsimp only [appendixEFormula]
    rw [h2piξ, harg, show (Real.pi : ℂ) * (‖ξ‖ : ℂ) = (4 : ℂ)⁻¹ by
      rw [← Complex.ofReal_mul, hpiξ]; push_cast; rfl]
    simp only [pow_one, Nat.sub_self, Nat.zero_div, pow_zero, mul_one, Nat.cast_one,
      show (1 : ℝ) + 1 = 2 by norm_num, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, div_inv_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  have hne11_A : -Complex.I * Real.sqrt 2 * ((4 * Real.pi * Real.besselJ 2 (1 / 2) : ℝ) : ℂ) ≠
      Complex.I * Real.sqrt 2 * ((4 * Real.besselJ 2 (1 / 2) : ℝ) : ℂ) := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add] at him
    nlinarith [mul_pos (Real.sqrt_pos.mpr two_pos) hJ2]
  have hne11_sign : -Complex.I * Real.sqrt 2 * ((4 * Real.pi * Real.besselJ 2 (1 / 2) : ℝ) : ℂ) ≠
      Complex.I * Real.sqrt 2 * ((4 * Real.pi * Real.besselJ 2 (1 / 2) : ℝ) : ℂ) := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add] at him
    nlinarith [mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) Real.pi_pos) hJ2]
  have hne11_norm : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((Real.sqrt 2 : ℂ)⁻¹ * Polynomial.zernikeComplex 1 1 x) *
        Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) ≠
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Polynomial.zernikeComplex 1 1 x *
          Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) := by
    have hfactor : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((Real.sqrt 2 : ℂ)⁻¹ * Polynomial.zernikeComplex 1 1 x) *
          Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) =
        (Real.sqrt 2 : ℂ)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Polynomial.zernikeComplex 1 1 x *
            Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I) := by
      simp_rw [mul_assoc, integral_const_mul]
    rw [hfactor, hI11]; intro h; have him := congrArg Complex.im h
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hinv_cancel : (Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I * Real.sqrt 2 *
        ((4 * Real.pi * Real.besselJ 2 (1 / 2) : ℝ) : ℂ)) =
        -Complex.I * ((4 * Real.pi * Real.besselJ 2 (1 / 2) : ℝ) : ℂ) := by
      field_simp [Complex.ofReal_ne_zero.mpr hs2.ne']
    rw [hinv_cancel] at him
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him
    have hs2_gt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    nlinarith [mul_pos Real.pi_pos hJ2]
  refine ⟨hJ1, hJ2, hI00, hA00, ?_, hI11, ?_, ?_, hne11_norm⟩
  · change _ ≠ appendixEFormula 0 0 ξ; rw [hI00, hA00]; exact hne00
  · change _ ≠ appendixEFormula 1 1 ξ; rw [hI11, hA11]; exact hne11_A
  · rw [hI11]; exact hne11_sign

/-- **Appendix E Theorem 1 (`ACH_16.tex` L1812–1878, raw Zernike–Fourier integral)**:
for bandlimit `F > 0`, nonnegative integrable `S_chaos` vanishing outside `Metric.closedBall 0 F`,
bounded measurable `lam_f` (`‖lam_f f‖ ≤ Λ_max`, `0 < Λ_max`), and `0 ≤ γ`, the chaotic weight
integral is bounded by `C₀ * ((j : ℝ) + 1) ^ (-γ)`. -/
theorem chaoticWeight_le_osa_rpow {F Λ_max γ : ℝ} (hF : 0 < F) (hΛ : 0 < Λ_max) (hγ : 0 ≤ γ)
    {S_chaos : EuclideanSpace ℝ (Fin 2) → ℝ} (hS_nn : ∀ f, 0 ≤ S_chaos f)
    (hS_int : Integrable S_chaos volume)
    (hS_supp : ∀ f, f ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) F → S_chaos f = 0)
    {lam_f : EuclideanSpace ℝ (Fin 2) → ℂ} (hlam_meas : AEStronglyMeasurable lam_f volume)
    (hlam_le : ∀ f, ‖lam_f f‖ ≤ Λ_max) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ j : ℕ,
      let k := zernikeOSAEquiv.symm j
      ∫ f : EuclideanSpace ℝ (Fin 2),
        ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (Polynomial.zernikeDisk k.1.1 k.1.2 x : ℂ) *
            Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖ ^ 2 *
          S_chaos f * ‖lam_f f‖ ≤ C₀ * ((j : ℝ) + 1) ^ (-γ) := by
  obtain ⟨C, hC_pos, hC⟩ := Polynomial.exists_norm_integral_zernikeDisk_mul_cexp_le_rpow hF γ
  have hS_add : 0 < (∫ f, S_chaos f) + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg hS_nn) zero_lt_one
  refine ⟨C ^ 2 * Λ_max * ((∫ f, S_chaos f) + 1),
    mul_pos (mul_pos (sq_pos_of_pos hC_pos) hΛ) hS_add, fun j ↦ ?_⟩
  dsimp only; set k := zernikeOSAEquiv.symm j
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hsqrt_le : Real.sqrt ((j : ℝ) + 1) ≤ (k.1.1 : ℝ) + 1 := by
    have h := sqrt_zernikeOSAIndex_add_one_le k
    rwa [← zernikeOSAEquiv_apply k,
      show zernikeOSAEquiv k = j from zernikeOSAEquiv.apply_symm_apply j] at h
  have hrpow_le : (((k.1.1 : ℝ) + 1) ^ (-γ)) ^ 2 ≤ ((j : ℝ) + 1) ^ (-γ) := by
    have hn_pos : (0 : ℝ) < (k.1.1 : ℝ) + 1 := by positivity
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]
    exact (Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hj_pos) hsqrt_le (by linarith)).trans_eq
      (by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hj_pos.le]; congr 1; ring)
  have hae_bound : ∀ᵐ f : EuclideanSpace ℝ (Fin 2) ∂volume,
      ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (Polynomial.zernikeDisk k.1.1 k.1.2 x : ℂ) *
            Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖ ^ 2 *
        S_chaos f * ‖lam_f f‖ ≤ (C ^ 2 * Λ_max * ((j : ℝ) + 1) ^ (-γ)) * S_chaos f := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 2)))]
      with f hf0
    by_cases hfF : f ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) F
    · have hft_sq := (pow_le_pow_left₀ (norm_nonneg _)
          (hC k.1.1 k.1.2 hf0 (mem_closedBall_zero_iff.mp hfF)) 2).trans
          ((mul_pow _ _ 2).le.trans (mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg C)))
      calc _ ≤ (C ^ 2 * ((j : ℝ) + 1) ^ (-γ)) * S_chaos f * ‖lam_f f‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hft_sq (hS_nn f)) (norm_nonneg _)
        _ ≤ (C ^ 2 * ((j : ℝ) + 1) ^ (-γ)) * S_chaos f * Λ_max :=
            mul_le_mul_of_nonneg_left (hlam_le f) (mul_nonneg (by positivity) (hS_nn f))
        _ = (C ^ 2 * Λ_max * ((j : ℝ) + 1) ^ (-γ)) * S_chaos f := by ring
    · rw [hS_supp f hfF, mul_zero, zero_mul, mul_zero]
  have hft_cont : Continuous (fun f : EuclideanSpace ℝ (Fin 2) ↦
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Polynomial.zernikeDisk k.1.1 k.1.2 x : ℂ) *
          Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)) := by
    rw [show (fun f : EuclideanSpace ℝ (Fin 2) ↦ ∫ x in Metric.ball 0 1,
          (Polynomial.zernikeDisk k.1.1 k.1.2 x : ℂ) *
            Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)) =
        fun f ↦ (Real.sqrt Real.pi : ℂ) * plancherelZernikeFT k.1.1 k.1.2 f from by
      ext f; rw [plancherelZernikeFT_apply, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'), one_mul]]
    exact continuous_const.mul (continuous_plancherelZernikeFT k.1.1 k.1.2)
  have hlhs_int : Integrable (fun f : EuclideanSpace ℝ (Fin 2) ↦
      ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (Polynomial.zernikeDisk k.1.1 k.1.2 x : ℂ) *
            Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖ ^ 2 *
        S_chaos f * ‖lam_f f‖) volume := by
    refine (hS_int.const_mul (C ^ 2 * Λ_max * ((j : ℝ) + 1) ^ (-γ))).mono'
      (((hft_cont.norm.pow 2).aestronglyMeasurable.mul hS_int.aestronglyMeasurable).mul
        hlam_meas.norm) ?_
    filter_upwards [hae_bound] with f hf
    rwa [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hS_nn f)) (norm_nonneg _))]
  have hmono := integral_mono_ae hlhs_int
    (hS_int.const_mul (C ^ 2 * Λ_max * ((j : ℝ) + 1) ^ (-γ))) hae_bound
  rw [integral_const_mul] at hmono
  have hS_le : ∫ f, S_chaos f ≤ (∫ f, S_chaos f) + 1 := le_add_of_nonneg_right zero_le_one
  exact hmono.trans ((by ring : (C ^ 2 * Λ_max * ((j : ℝ) + 1) ^ (-γ)) * ∫ f, S_chaos f =
      (C ^ 2 * Λ_max * ∫ f, S_chaos f) * ((j : ℝ) + 1) ^ (-γ)).le.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le (by positivity)) (by positivity)))

/-- **Appendix E Theorem 1 (Plancherel-normalized modal weights)**: `plancherelChaoticWeight`
satisfies `ω_j ≤ C₀ (j + 1)^(-γ)` under bounded-frequency chaotic surface hypotheses. -/
theorem plancherelChaoticWeight_le_osa_rpow (σ_chaos : ℝ) {F Λ_max γ : ℝ} (hF : 0 < F)
    (hΛ : 0 < Λ_max) (hγ : 0 ≤ γ) {S_chaos : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS_nn : ∀ f, 0 ≤ S_chaos f) (hS_int : Integrable S_chaos volume)
    (hS_supp : ∀ f, f ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) F → S_chaos f = 0)
    {lam_f : EuclideanSpace ℝ (Fin 2) → ℂ} (hlam_meas : AEStronglyMeasurable lam_f volume)
    (hlam_le : ∀ f, ‖lam_f f‖ ≤ Λ_max) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ j : ℕ,
      plancherelChaoticWeight σ_chaos S_chaos lam_f Λ_max (zernikeOSAEquiv.symm j) ≤
        C₀ * ((j : ℝ) + 1) ^ (-γ) := by
  obtain ⟨C₁, _, hC₁⟩ :=
    chaoticWeight_le_osa_rpow hF hΛ hγ hS_nn hS_int hS_supp hlam_meas hlam_le
  refine ⟨(σ_chaos ^ 2 + 1) * (Real.pi * Λ_max)⁻¹ * C₁, by positivity, fun j ↦ ?_⟩
  set k := zernikeOSAEquiv.symm j
  have hrew : plancherelChaoticWeight σ_chaos S_chaos lam_f Λ_max k =
      σ_chaos ^ 2 * (Real.pi * Λ_max)⁻¹ * ∫ f : EuclideanSpace ℝ (Fin 2),
        ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (Polynomial.zernikeDisk k.1.1 k.1.2 x : ℂ) *
            Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖ ^ 2 *
          S_chaos f * ‖lam_f f‖ := by
    rw [plancherelChaoticWeight_apply, chaoticModalWeight_def]
    have hfun : (fun f : EuclideanSpace ℝ (Fin 2) ↦
        ‖plancherelZernikeFT k.1.1 k.1.2 f‖ ^ 2 * S_chaos f * (‖lam_f f‖ / Λ_max)) =
        fun f ↦ (Real.pi * Λ_max)⁻¹ * (‖∫ x in Metric.ball 0 1,
          (Polynomial.zernikeDisk k.1.1 k.1.2 x : ℂ) *
            Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖ ^ 2 *
          S_chaos f * ‖lam_f f‖) := by
      ext f; rw [plancherelZernikeFT_apply, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt Real.pi_pos.le, mul_inv, div_eq_mul_inv]; ring
    rw [hfun, integral_const_mul]; ring
  rw [hrew]
  have hint_nn := integral_nonneg (μ := volume) fun f : EuclideanSpace ℝ (Fin 2) ↦
    mul_nonneg (mul_nonneg (sq_nonneg
      ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Polynomial.zernikeDisk k.1.1 k.1.2 x : ℂ) *
          Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖) (hS_nn f)) (norm_nonneg (lam_f f))
  calc σ_chaos ^ 2 * (Real.pi * Λ_max)⁻¹ * _
      ≤ (σ_chaos ^ 2 + 1) * (Real.pi * Λ_max)⁻¹ * _ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hint_nn
    _ ≤ (σ_chaos ^ 2 + 1) * (Real.pi * Λ_max)⁻¹ * (C₁ * ((j : ℝ) + 1) ^ (-γ)) :=
        mul_le_mul_of_nonneg_left (hC₁ j) (by positivity)
    _ = ((σ_chaos ^ 2 + 1) * (Real.pi * Λ_max)⁻¹ * C₁) * ((j : ℝ) + 1) ^ (-γ) := by ring

/-- **Appendix E Theorem 1 (pupil-normalized modal weights)**: `pupilChaoticWeight` satisfies
`ω_j ≤ C₀ (j + 1)^(-γ)` under bounded-frequency chaotic surface hypotheses. -/
theorem pupilChaoticWeight_le_osa_rpow (σ_chaos : ℝ) {F Λ_max γ : ℝ} (hF : 0 < F)
    (hΛ : 0 < Λ_max) (hγ : 0 ≤ γ) {S_chaos : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS_nn : ∀ f, 0 ≤ S_chaos f) (hS_int : Integrable S_chaos volume)
    (hS_supp : ∀ f, f ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) F → S_chaos f = 0)
    {lam_f : EuclideanSpace ℝ (Fin 2) → ℂ} (hlam_meas : AEStronglyMeasurable lam_f volume)
    (hlam_le : ∀ f, ‖lam_f f‖ ≤ Λ_max) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ j : ℕ,
      pupilChaoticWeight σ_chaos S_chaos lam_f Λ_max (zernikeOSAEquiv.symm j) ≤
        C₀ * ((j : ℝ) + 1) ^ (-γ) := by
  obtain ⟨C₁, _, hC₁⟩ :=
    plancherelChaoticWeight_le_osa_rpow σ_chaos hF hΛ hγ hS_nn hS_int hS_supp hlam_meas hlam_le
  refine ⟨Real.pi⁻¹ * C₁, by positivity, fun j ↦ ?_⟩
  set k := zernikeOSAEquiv.symm j
  have hrel : pupilChaoticWeight σ_chaos S_chaos lam_f Λ_max k =
      Real.pi⁻¹ * plancherelChaoticWeight σ_chaos S_chaos lam_f Λ_max k := by
    rw [pupilChaoticWeight_apply, plancherelChaoticWeight_apply, chaoticModalWeight_def,
      chaoticModalWeight_def]
    have hfun : (fun f : EuclideanSpace ℝ (Fin 2) ↦
        ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2 * S_chaos f * (‖lam_f f‖ / Λ_max)) =
        fun f ↦ Real.pi⁻¹ *
          (‖plancherelZernikeFT k.1.1 k.1.2 f‖ ^ 2 * S_chaos f * (‖lam_f f‖ / Λ_max)) := by
      ext f
      rw [pupilZernikeFT_eq_inv_sqrt_pi_mul_plancherel, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt Real.pi_pos.le]; ring
    rw [hfun, integral_const_mul]; ring
  rw [hrel]; exact (mul_le_mul_of_nonneg_left (hC₁ j) (by positivity)).trans_eq (by ring)

/-- **Repaired Appendix E Theorem 2 (`ACH_16.tex` L1880–1899)**: if `ω j ≤ C₀ (j + 1)^(-γ)` with
`5 / 2 < γ` and `|ξ j| ≤ M`, then the truncated chaotic Zernike expansion converges uniformly on
`Metric.closedBall 0 1` to a continuous limit. -/
theorem tendstoUniformlyOn_chaoticZernike_of_rpow_gt_five_halves
    {ω ξ : ℕ → ℝ} {C₀ γ M : ℝ} (hC₀ : 0 ≤ C₀) (hγ : 5 / 2 < γ) (hM : 0 ≤ M)
    (hω_le : ∀ j, ω j ≤ C₀ * ((j : ℝ) + 1) ^ (-γ))
    (hξ : ∀ j, |ξ j| ≤ M) :
    let C : ℕ → ℝ := fun j ↦ chaoticModalCoeff (ω j) (ξ j)
    TendstoUniformlyOn (fun N x ↦ chaoticZernikePartialSum N C x)
      (fun x ↦ ∑' j : ℕ, C j * zernikeDiskOSA j x) atTop
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    ContinuousOn (fun x ↦ ∑' j : ℕ, C j * zernikeDiskOSA j x)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  dsimp only; let C : ℕ → ℝ := fun j ↦ chaoticModalCoeff (ω j) (ξ j)
  let u : ℕ → ℝ := fun j ↦ (2 * Real.sqrt C₀ * M) * ((j : ℝ) + 1) ^ (-(γ / 2 - 1 / 4))
  have hu_sum : Summable u := summable_chaotic_rpow_decay (2 * Real.sqrt C₀ * M) (by linarith)
  have hbound : ∀ (j : ℕ), ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖C j * zernikeDiskOSA j x‖ ≤ u j := fun j x hx ↦ by
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hsq : Real.sqrt (ω j) ≤ Real.sqrt C₀ * ((j : ℝ) + 1) ^ (-(γ / 2)) :=
      (Real.sqrt_le_sqrt (hω_le j)).trans_eq (by
        rw [Real.sqrt_mul hC₀, Real.sqrt_eq_rpow (((j : ℝ) + 1) ^ (-γ)),
          ← Real.rpow_mul hj_pos.le]; congr 2; ring)
    have hCj : |C j| ≤ Real.sqrt C₀ * M * ((j : ℝ) + 1) ^ (-(γ / 2)) := by
      rw [abs_chaoticModalCoeff]
      exact (mul_le_mul hsq (hξ j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hZj : |zernikeDiskOSA j x| ≤ 2 * ((j : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      have h2 := zernikeNormConst_le_two_mul_osa_rpow (zernikeOSAEquiv.symm j)
      rw [← zernikeOSAEquiv_apply (zernikeOSAEquiv.symm j),
        zernikeOSAEquiv.apply_symm_apply j] at h2
      exact (Polynomial.abs_zernikeDisk_le _ _ hx).trans h2
    rw [Real.norm_eq_abs, abs_mul]
    calc |C j| * |zernikeDiskOSA j x|
        ≤ (Real.sqrt C₀ * M * ((j : ℝ) + 1) ^ (-(γ / 2))) * (2 * ((j : ℝ) + 1) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hCj hZj (abs_nonneg _) (by positivity)
      _ = (2 * Real.sqrt C₀ * M) *
            (((j : ℝ) + 1) ^ (-(γ / 2)) * ((j : ℝ) + 1) ^ (1 / 4 : ℝ)) := by ring
      _ = u j := by dsimp only [u]; rw [← Real.rpow_add hj_pos]; congr 2; ring
  have htend : TendstoUniformlyOn (fun N x ↦ chaoticZernikePartialSum N C x)
      (fun x ↦ ∑' j : ℕ, C j * zernikeDiskOSA j x) atTop
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    tendstoUniformlyOn_tsum_nat hu_sum hbound
  refine ⟨htend, htend.continuousOn ?_⟩
  exact (Eventually.of_forall fun N ↦
    (continuous_chaoticZernikePartialSum N C).continuousOn).frequently

/-- **Bounded-Frequency Uniform Convergence Corollary**: combining Appendix E Theorem 1 (`γ = 3`)
and repaired Theorem 2, the Plancherel-weighted chaotic Zernike expansion of any bandlimited chaotic
surface with bounded `|ξ j| ≤ M` converges uniformly on `Metric.closedBall 0 1`. -/
theorem tendstoUniformlyOn_chaoticZernike_of_boundedFreq (σ_chaos : ℝ) {F Λ_max M : ℝ}
    (hF : 0 < F) (hΛ : 0 < Λ_max) (hM : 0 ≤ M)
    {S_chaos : EuclideanSpace ℝ (Fin 2) → ℝ} (hS_nn : ∀ f, 0 ≤ S_chaos f)
    (hS_int : Integrable S_chaos volume)
    (hS_supp : ∀ f, f ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) F → S_chaos f = 0)
    {lam_f : EuclideanSpace ℝ (Fin 2) → ℂ} (hlam_meas : AEStronglyMeasurable lam_f volume)
    (hlam_le : ∀ f, ‖lam_f f‖ ≤ Λ_max) {ξ : ℕ → ℝ} (hξ : ∀ j, |ξ j| ≤ M) :
    let ω : ℕ → ℝ := fun j ↦
      plancherelChaoticWeight σ_chaos S_chaos lam_f Λ_max (zernikeOSAEquiv.symm j)
    let C : ℕ → ℝ := fun j ↦ chaoticModalCoeff (ω j) (ξ j)
    TendstoUniformlyOn (fun N x ↦ chaoticZernikePartialSum N C x)
      (fun x ↦ ∑' j : ℕ, C j * zernikeDiskOSA j x) atTop
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    ContinuousOn (fun x ↦ ∑' j : ℕ, C j * zernikeDiskOSA j x)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  dsimp only
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := plancherelChaoticWeight_le_osa_rpow σ_chaos hF hΛ
    (by norm_num : (0 : ℝ) ≤ 3) hS_nn hS_int hS_supp hlam_meas hlam_le
  exact tendstoUniformlyOn_chaoticZernike_of_rpow_gt_five_halves hC₀_pos.le
    (by norm_num : (5 / 2 : ℝ) < 3) hM hC₀ hξ

/-- **Appendix E Theorem 2 Sup-Norm Erratum (`ACH_16.tex:1892`)**: the orthonormal defocus mode
`Z_2^0` satisfies `Z_2^0(!₂[1, 0]) = √3 > 1` on `Metric.closedBall 0 1`, refuting `‖Z_j‖_∞ ≤ 1`. -/
theorem erratum_zernike_sup_norm_gt_one :
    (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      Polynomial.zernikeDisk 2 0 !₂[(1 : ℝ), 0] = Real.sqrt 3 ∧
      1 < Polynomial.zernikeDisk 2 0 !₂[(1 : ℝ), 0] := by
  have hmem : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hval : Polynomial.zernikeDisk 2 0 !₂[(1 : ℝ), 0] = Real.sqrt 3 := by
    rw [Polynomial.zernikeDisk_two_zero]; simp; norm_num
  refine ⟨hmem, hval, ?_⟩
  rw [hval, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

private def axisymValidIndex (s : ℕ) : Polynomial.ValidZernikeIndex :=
  ⟨(2 * s, 0), by simp [Polynomial.validZernikeIndex_iff]⟩

private def axisymOSA (s : ℕ) : ℕ := zernikeOSAIndex (axisymValidIndex s)

private lemma axisymOSA_eq (s : ℕ) : axisymOSA s = 2 * s * (s + 1) := by
  dsimp only [axisymOSA, axisymValidIndex, zernikeOSAIndex]
  have h1 : 2 * s * (2 * s + 1) / 2 = s * (2 * s + 1) := by
    rw [show 2 * s * (2 * s + 1) = 2 * (s * (2 * s + 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  simp only [add_zero, Int.toNat_natCast, Nat.mul_div_cancel_left _ two_pos, h1]; ring

private lemma axisymOSA_strictMono : StrictMono axisymOSA := fun a b hab ↦ by
  rw [axisymOSA_eq, axisymOSA_eq]; nlinarith

private lemma zernikeDiskOSA_axisymOSA_e1 (s : ℕ) :
    zernikeDiskOSA (axisymOSA s) !₂[(1 : ℝ), 0] = Real.sqrt ((2 * s : ℝ) + 1) := by
  have hsymm : zernikeOSAEquiv.symm (axisymOSA s) = axisymValidIndex s :=
    zernikeOSAEquiv.symm_apply_apply (axisymValidIndex s)
  rw [zernikeDiskOSA_apply, hsymm]; dsimp only [axisymValidIndex]
  rw [Polynomial.zernikeDisk_def, Polynomial.zernikePolar_eq (by simp) (by simp),
    show ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp,
    Polynomial.zernikeNormConst_zero, Polynomial.zernikeAngular_zero, mul_one,
    Int.natAbs_zero, Polynomial.eval_one_zernikeRadial (Nat.zero_le _) (by simp), mul_one]
  push_cast; rfl

/-- **Appendix E Theorem 2 Boundary Divergence Erratum (`ACH_16.tex:1892–1898`)**: at `γ = 3 / 2`
(and hence also for `γ > 1`), there exist nonnegative summable weights `ω` satisfying
`ω j ≤ ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))` and unit factors `ξ j = 1` for which the partial sums
diverge to `+∞` at `!₂[1, 0] ∈ Metric.closedBall 0 1`, precluding uniform convergence. -/
theorem erratum_chaotic_uniform_convergence_gamma_three_halves :
    ∃ ω : ℕ → ℝ,
      (∀ j, 0 ≤ ω j ∧ ω j ≤ ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ∧
      Summable ω ∧
      (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      Tendsto (fun N ↦ chaoticZernikePartialSum N (fun j ↦ chaoticModalCoeff (ω j) 1)
          !₂[(1 : ℝ), 0]) atTop atTop ∧
      ¬ ∃ Φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        TendstoUniformlyOn (fun N x ↦ chaoticZernikePartialSum N
            (fun j ↦ chaoticModalCoeff (ω j) 1) x)
          Φ atTop (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  classical
  let ω : ℕ → ℝ := fun j ↦
    if h : ∃ s : ℕ, axisymOSA s = j then
      ((2 * ((Classical.choose h : ℕ) : ℝ)) + 1) ^ (-3 : ℝ)
    else 0
  have hω_at : ∀ s : ℕ, ω (axisymOSA s) = ((2 * (s : ℝ)) + 1) ^ (-3 : ℝ) := fun s ↦ by
    dsimp only [ω]; split_ifs with h
    · rw [axisymOSA_strictMono.injective (Classical.choose_spec h)]
    · exact absurd ⟨s, rfl⟩ h
  have hω_bounds : ∀ j, 0 ≤ ω j ∧ ω j ≤ ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := fun j ↦ by
    dsimp only [ω]; split_ifs with h
    · set s := Classical.choose h
      have hj : j = 2 * s * (s + 1) := by rw [← Classical.choose_spec h, axisymOSA_eq]
      have hpos : (0 : ℝ) < (2 * (s : ℝ)) + 1 := by positivity
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hle_sq : (j : ℝ) + 1 ≤ ((2 * (s : ℝ)) + 1) ^ 2 := by rw [hj]; push_cast; nlinarith
      refine ⟨Real.rpow_nonneg hpos.le _, ?_⟩
      calc ((2 * (s : ℝ)) + 1) ^ (-3 : ℝ)
          = (((2 * (s : ℝ)) + 1) ^ 2) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; norm_num
        _ ≤ ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hj_pos hle_sq (by norm_num)
    · exact ⟨le_rfl, Real.rpow_nonneg (by positivity) _⟩
  have hω_sum : Summable ω :=
    (summable_chaotic_rpow_decay 1 (by norm_num : (1 : ℝ) < 3 / 2)).of_nonneg_of_le
      (fun j ↦ (hω_bounds j).1) (fun j ↦ by simpa using (hω_bounds j).2)
  have hterm_at : ∀ s : ℕ,
      chaoticModalCoeff (ω (axisymOSA s)) 1 * zernikeDiskOSA (axisymOSA s) !₂[(1 : ℝ), 0] =
        1 / (2 * (s : ℝ) + 1) := fun s ↦ by
    rw [chaoticModalCoeff_def, mul_one, hω_at s, zernikeDiskOSA_axisymOSA_e1 s]
    have hpos : (0 : ℝ) < 2 * (s : ℝ) + 1 := by positivity
    rw [Real.sqrt_eq_rpow (_ ^ _), Real.sqrt_eq_rpow (2 * (s : ℝ) + 1),
      ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    norm_num [Real.rpow_neg_one, one_div]
  have hterm_nn : ∀ j : ℕ,
      0 ≤ chaoticModalCoeff (ω j) 1 * zernikeDiskOSA j !₂[(1 : ℝ), 0] := fun j ↦ by
    by_cases h : ∃ s : ℕ, axisymOSA s = j
    · rcases h with ⟨s, rfl⟩; rw [hterm_at s]; positivity
    · dsimp only [ω]; simp [h, chaoticModalCoeff_def]
  have hdiv_harm : Tendsto (fun K : ℕ ↦ ∑ s ∈ Finset.range K, (1 / (2 * (s : ℝ) + 1)))
      atTop atTop := by
    refine tendsto_atTop_mono (fun K ↦ ?_) (Filter.Tendsto.const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2) Real.tendsto_sum_range_one_div_nat_succ_atTop)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
    have h1 : (0 : ℝ) < 2 * (s : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    rw [one_div_mul_one_div, one_div_le_one_div (by positivity) h1]; linarith
  have hdiv_partial : Tendsto (fun N ↦ chaoticZernikePartialSum N
      (fun j ↦ chaoticModalCoeff (ω j) 1) !₂[(1 : ℝ), 0]) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at hdiv_harm ⊢
    intro B; obtain ⟨K, hK⟩ := hdiv_harm B; refine ⟨axisymOSA K + 1, fun N hN ↦ ?_⟩
    have hsub : (Finset.range K).image axisymOSA ⊆ Finset.range N := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨s, hs, rfl⟩
      exact Finset.mem_range.mpr
        ((axisymOSA_strictMono (Finset.mem_range.mp hs)).trans_le (by omega))
    have hsum_img : ∑ j ∈ (Finset.range K).image axisymOSA,
        chaoticModalCoeff (ω j) 1 * zernikeDiskOSA j !₂[(1 : ℝ), 0] =
        ∑ s ∈ Finset.range K, (1 / (2 * (s : ℝ) + 1)) := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ axisymOSA_strictMono.injective hab)]
      exact Finset.sum_congr rfl fun s _ ↦ hterm_at s
    calc B ≤ ∑ s ∈ Finset.range K, (1 / (2 * (s : ℝ) + 1)) := hK K le_rfl
      _ = ∑ j ∈ (Finset.range K).image axisymOSA,
            chaoticModalCoeff (ω j) 1 * zernikeDiskOSA j !₂[(1 : ℝ), 0] := hsum_img.symm
      _ ≤ chaoticZernikePartialSum N (fun j ↦ chaoticModalCoeff (ω j) 1) !₂[(1 : ℝ), 0] := by
          rw [chaoticZernikePartialSum_apply]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hterm_nn j
  refine ⟨ω, hω_bounds, hω_sum, erratum_zernike_sup_norm_gt_one.1, hdiv_partial, ?_⟩
  rintro ⟨Φ, hΦ⟩
  exact not_tendsto_nhds_of_tendsto_atTop hdiv_partial (Φ !₂[(1 : ℝ), 0])
    (hΦ.tendsto_at erratum_zernike_sup_norm_gt_one.1)

end AppendixE

end Papers.arxiv_2506_16847

end
