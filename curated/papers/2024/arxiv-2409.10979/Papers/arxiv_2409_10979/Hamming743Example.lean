module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vatsal Pramod Jha, Udaya Parampalli, Abhay
   Kumar Singh, "A Symbol-Pair Decoder for CSS Codes", arXiv:2409.10979 (v1),
   https://arxiv.org/abs/2409.10979. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BSymbol
public import PaperLib.InformationTheory.Coding.CyclicCode
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The `[7, 4, 3]` / `[7, 4, 5]` Dual-Containing Binary Cyclic Hamming Code Example

This module formalizes the concrete dual-containing binary cyclic Hamming code example from
Section II (`section2.tex`, line 95) of V. P. Jha, U. Parampalli, and A. K. Singh,
*"A Symbol-Pair Decoder for CSS Codes"*, arXiv:2409.10979v1, under standard Lean axioms:

1. **Generator, check, and dual generator polynomials over $\mathbb{F}_2$**:
   * $g(x) = 1 + x + x^3 \in \mathbb{F}_2[x]$ (`hamming743GenPoly`), monic of degree $3$.
   * $f(x) = 1 + x + x^2 + x^4 \in \mathbb{F}_2[x]$ (`hamming743CheckPoly`), satisfying
     $g(x) f(x) = x^7 - 1$ (`hamming743GenPoly_mul_checkPoly`).
   * $h(x) = f^{\mathrm{rev}}(x) = 1 + x^2 + x^3 + x^4 = g(x)(1 + x)$ (`hamming743DualGenPoly`),
     monic of degree $4$, divisible by $g(x)$, and dividing $x^7 - 1$.
2. **The binary cyclic Hamming code $C$ and its Euclidean dual $C^{\perp_{\mathrm{Euc}}}$**:
   * `hamming743Code := TauCeti.cyclicCodeOfGenPoly 7 hamming743GenPoly` and
     `hamming743DualCode := TauCeti.cyclicCodeOfGenPoly 7 hamming743DualGenPoly`.
   * Cyclicity (`isCyclicCode_hamming743Code`), dimension $\dim_{\mathbb{F}_2} C = 4$
     (`finrank_hamming743Code`), Euclidean dual identification $C^{\perp_{\mathrm{Euc}}} = C_h$
     (`euclideanDual_hamming743Code_eq`) of dimension $3$ (`finrank_euclideanDual_hamming743Code`),
     and the dual-containing property $C^{\perp_{\mathrm{Euc}}} \subseteq C$
     (`euclideanDual_hamming743Code_le`).
3. **Explicit parity-check matrix and exact Hamming and symbol-pair minimum distances**:
   * The $3 \times 7$ cyclic parity-check matrix `hamming743ParityCheckMatrix` whose rows are the
     three cyclic shifts of $h(x)$, together with `isParityCheckMatrix_hamming743ParityCheckMatrix`
     and the decidable syndrome characterization `mem_hamming743Code_iff_mulVec_eq_zero`.
   * Exact minimum Hamming distance $d_{\mathrm{H}}(C) = 3$ (`hammingMinDist_hamming743Code`) and
     exact minimum symbol-pair distance $d_{\mathrm{p}}(C) = 5$
     (`bSymbolMinDist_two_hamming743Code`), establishing that $C$ is a $[7, 4, 3]$ code in the
     Hamming metric and a $[7, 4, 5]$ code in the symbol-pair metric.
4. **Concrete error patterns $(x \mid y) = (1100000 \mid 0100000)$ and
   $(1000000 \mid 1000000)$**:
   * `hamming743ExampleX`, `hamming743ExampleY`, `hamming743ExampleError`, and
     `hamming743SingleYError`, together with the neighbour-error weight identities
     `hammingNorm_neighbour_hamming743ExampleError` ($\mathrm{wt}_{\mathrm{H}}(y + R(x)) = 1$)
     and `hammingNorm_neighbour_hamming743SingleYError` ($\mathrm{wt}_{\mathrm{H}}(y + R(x)) = 2$).

## Main declarations

* `Papers.arxiv_2409_10979.hamming743GenPoly`,
  `Papers.arxiv_2409_10979.hamming743CheckPoly`,
  `Papers.arxiv_2409_10979.hamming743DualGenPoly`,
  `Papers.arxiv_2409_10979.monic_hamming743GenPoly`,
  `Papers.arxiv_2409_10979.natDegree_hamming743GenPoly`,
  `Papers.arxiv_2409_10979.monic_hamming743DualGenPoly`,
  `Papers.arxiv_2409_10979.natDegree_hamming743DualGenPoly`,
  `Papers.arxiv_2409_10979.hamming743GenPoly_mul_checkPoly`,
  `Papers.arxiv_2409_10979.hamming743GenPoly_dvd_X_pow_seven_sub_one`,
  `Papers.arxiv_2409_10979.reverse_hamming743CheckPoly`,
  `Papers.arxiv_2409_10979.hamming743DualGenPoly_eq_mul`,
  `Papers.arxiv_2409_10979.hamming743GenPoly_dvd_dualGenPoly`,
  `Papers.arxiv_2409_10979.hamming743DualGenPoly_dvd_X_pow_seven_sub_one`.
* `Papers.arxiv_2409_10979.hamming743Code`,
  `Papers.arxiv_2409_10979.hamming743DualCode`,
  `Papers.arxiv_2409_10979.isCyclicCode_hamming743Code`,
  `Papers.arxiv_2409_10979.finrank_hamming743Code`,
  `Papers.arxiv_2409_10979.euclideanDual_hamming743Code_eq`,
  `Papers.arxiv_2409_10979.finrank_euclideanDual_hamming743Code`,
  `Papers.arxiv_2409_10979.euclideanDual_hamming743Code_le`,
  `Papers.arxiv_2409_10979.hamming743Code_ne_bot`.
* `Papers.arxiv_2409_10979.hamming743ParityCheckMatrix`,
  `Papers.arxiv_2409_10979.isParityCheckMatrix_hamming743ParityCheckMatrix`,
  `Papers.arxiv_2409_10979.mem_hamming743Code_iff_mulVec_eq_zero`,
  `Papers.arxiv_2409_10979.hammingMinDist_hamming743Code`,
  `Papers.arxiv_2409_10979.bSymbolMinDist_two_hamming743Code`.
* `Papers.arxiv_2409_10979.hamming743ExampleX`,
  `Papers.arxiv_2409_10979.hamming743ExampleY`,
  `Papers.arxiv_2409_10979.hamming743ExampleError`,
  `Papers.arxiv_2409_10979.hamming743SingleYError`,
  `Papers.arxiv_2409_10979.hammingNorm_neighbour_hamming743ExampleError`,
  `Papers.arxiv_2409_10979.hammingNorm_neighbour_hamming743SingleYError`.

## Source correspondence

* `section2.tex` (line 95, binary cyclic $[7, 4, 3]$ / $[7, 4, 5]$
  Hamming code illustration following Theorem 4 / `\label{improvised CSS correction}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_10979

open Matrix Polynomial

/-! ### Generator, check, and dual generator polynomials over `ZMod 2` -/

/-- The generator polynomial $g(x) = 1 + x + x^3 \in \mathbb{F}_2[x]$ of the binary cyclic
$[7, 4, 3]$ Hamming code. -/
noncomputable def hamming743GenPoly : Polynomial (ZMod 2) :=
  1 + Polynomial.X + Polynomial.X ^ 3

/-- Definitional expansion of `hamming743GenPoly`. -/
theorem hamming743GenPoly_def :
    hamming743GenPoly = 1 + Polynomial.X + Polynomial.X ^ 3 := by rfl

/-- The check polynomial $f(x) = 1 + x + x^2 + x^4 \in \mathbb{F}_2[x]$ satisfying
$g(x) f(x) = x^7 - 1$. -/
noncomputable def hamming743CheckPoly : Polynomial (ZMod 2) :=
  1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4

/-- Definitional expansion of `hamming743CheckPoly`. -/
theorem hamming743CheckPoly_def :
    hamming743CheckPoly = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4 := by rfl

/-- The Euclidean-dual generator polynomial $h(x) = 1 + x^2 + x^3 + x^4 \in \mathbb{F}_2[x]$ of the
binary cyclic $[7, 4, 3]$ Hamming code. -/
noncomputable def hamming743DualGenPoly : Polynomial (ZMod 2) :=
  1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4

/-- Definitional expansion of `hamming743DualGenPoly`. -/
theorem hamming743DualGenPoly_def :
    hamming743DualGenPoly = 1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by rfl

private lemma two_eq_zero_poly_zmod2 : (2 : Polynomial (ZMod 2)) = 0 := by
  change Polynomial.C (2 : ZMod 2) = 0
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, map_zero]

private lemma one_eq_neg_one_poly_zmod2 : (1 : Polynomial (ZMod 2)) = -1 := by
  rw [eq_neg_iff_add_eq_zero, one_add_one_eq_two, two_eq_zero_poly_zmod2]

private lemma coeff_hamming743GenPoly (n : ℕ) :
    hamming743GenPoly.coeff n =
      (if n = 0 then 1 else 0) + (if 1 = n then 1 else 0) + (if n = 3 then 1 else 0) := by
  simp [hamming743GenPoly, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]

private lemma coeff_hamming743CheckPoly (n : ℕ) :
    hamming743CheckPoly.coeff n =
      (if n = 0 then 1 else 0) + (if 1 = n then 1 else 0) +
        (if n = 2 then 1 else 0) + (if n = 4 then 1 else 0) := by
  simp [hamming743CheckPoly, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
    add_assoc]

private lemma coeff_hamming743DualGenPoly (n : ℕ) :
    hamming743DualGenPoly.coeff n =
      (if n = 0 then 1 else 0) + (if n = 2 then 1 else 0) +
        (if n = 3 then 1 else 0) + (if n = 4 then 1 else 0) := by
  simp [hamming743DualGenPoly, Polynomial.coeff_one, Polynomial.coeff_X_pow, add_assoc]

/-- The generator polynomial $g(x) = 1 + x + x^3$ has `natDegree` equal to $3$. -/
@[simp]
theorem natDegree_hamming743GenPoly : hamming743GenPoly.natDegree = 3 := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  · rw [coeff_hamming743GenPoly]
    have h0 : n ≠ 0 := by omega
    have h1 : 1 ≠ n := by omega
    have h3 : n ≠ 3 := by omega
    simp [h0, h1, h3]
  · rw [coeff_hamming743GenPoly]
    decide

/-- The generator polynomial $g(x) = 1 + x + x^3$ is monic. -/
theorem monic_hamming743GenPoly : hamming743GenPoly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_hamming743GenPoly,
    coeff_hamming743GenPoly]
  rfl

private lemma natDegree_hamming743CheckPoly : hamming743CheckPoly.natDegree = 4 := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  · rw [coeff_hamming743CheckPoly]
    have h0 : n ≠ 0 := by omega
    have h1 : 1 ≠ n := by omega
    have h2 : n ≠ 2 := by omega
    have h4 : n ≠ 4 := by omega
    simp [h0, h1, h2, h4]
  · rw [coeff_hamming743CheckPoly]
    decide

/-- The dual generator polynomial $h(x) = 1 + x^2 + x^3 + x^4$ has `natDegree` equal to $4$. -/
@[simp]
theorem natDegree_hamming743DualGenPoly : hamming743DualGenPoly.natDegree = 4 := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  · rw [coeff_hamming743DualGenPoly]
    have h0 : n ≠ 0 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    simp [h0, h2, h3, h4]
  · rw [coeff_hamming743DualGenPoly]
    decide

/-- The dual generator polynomial $h(x) = 1 + x^2 + x^3 + x^4$ is monic. -/
theorem monic_hamming743DualGenPoly : hamming743DualGenPoly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_hamming743DualGenPoly,
    coeff_hamming743DualGenPoly]
  rfl

/-- Over $\mathbb{F}_2[x]$, $(1 + x + x^3)(1 + x + x^2 + x^4) = x^7 - 1$. -/
theorem hamming743GenPoly_mul_checkPoly :
    hamming743GenPoly * hamming743CheckPoly = Polynomial.X ^ 7 - 1 := by
  have hexpand : hamming743GenPoly * hamming743CheckPoly =
      Polynomial.X ^ 7 + 1 +
        2 * (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 +
          Polynomial.X ^ 4 + Polynomial.X ^ 5) := by
    rw [hamming743GenPoly_def, hamming743CheckPoly_def]
    ring
  rw [hexpand, two_eq_zero_poly_zmod2, zero_mul, add_zero, sub_eq_add_neg,
    ← one_eq_neg_one_poly_zmod2]

/-- The generator polynomial $g(x) = 1 + x + x^3$ divides $x^7 - 1$ in $\mathbb{F}_2[x]$. -/
theorem hamming743GenPoly_dvd_X_pow_seven_sub_one :
    hamming743GenPoly ∣ Polynomial.X ^ 7 - 1 :=
  ⟨hamming743CheckPoly, hamming743GenPoly_mul_checkPoly.symm⟩

/-- The reciprocal polynomial of $f(x) = 1 + x + x^2 + x^4$ is
$h(x) = 1 + x^2 + x^3 + x^4$. -/
theorem reverse_hamming743CheckPoly :
    hamming743CheckPoly.reverse = hamming743DualGenPoly := by
  ext n
  rw [Polynomial.coeff_reverse, natDegree_hamming743CheckPoly]
  obtain _ | _ | _ | _ | _ | m := n
  · change hamming743CheckPoly.coeff 4 = hamming743DualGenPoly.coeff 0
    rw [coeff_hamming743CheckPoly, coeff_hamming743DualGenPoly]
    decide
  · change hamming743CheckPoly.coeff 3 = hamming743DualGenPoly.coeff 1
    rw [coeff_hamming743CheckPoly, coeff_hamming743DualGenPoly]
    decide
  · change hamming743CheckPoly.coeff 2 = hamming743DualGenPoly.coeff 2
    rw [coeff_hamming743CheckPoly, coeff_hamming743DualGenPoly]
    decide
  · change hamming743CheckPoly.coeff 1 = hamming743DualGenPoly.coeff 3
    rw [coeff_hamming743CheckPoly, coeff_hamming743DualGenPoly]
    decide
  · change hamming743CheckPoly.coeff 0 = hamming743DualGenPoly.coeff 4
    rw [coeff_hamming743CheckPoly, coeff_hamming743DualGenPoly]
    decide
  · rw [Polynomial.revAt_eq_self_of_lt (by omega), coeff_hamming743CheckPoly,
      coeff_hamming743DualGenPoly]
    have h2 : m + 5 ≠ 2 := by omega
    have h3 : m + 5 ≠ 3 := by omega
    have h4 : m + 5 ≠ 4 := by omega
    simp [h2, h3, h4]

/-- The dual generator polynomial factors as $h(x) = g(x)(1 + x)$ in $\mathbb{F}_2[x]$. -/
theorem hamming743DualGenPoly_eq_mul :
    hamming743DualGenPoly = hamming743GenPoly * (1 + Polynomial.X) := by
  have hexpand : hamming743GenPoly * (1 + Polynomial.X) =
      hamming743DualGenPoly + 2 * Polynomial.X := by
    rw [hamming743GenPoly_def, hamming743DualGenPoly_def]
    ring
  rw [hexpand, two_eq_zero_poly_zmod2, zero_mul, add_zero]

/-- The generator polynomial $g(x)$ divides the dual generator polynomial $h(x)$. -/
theorem hamming743GenPoly_dvd_dualGenPoly :
    hamming743GenPoly ∣ hamming743DualGenPoly :=
  ⟨1 + Polynomial.X, hamming743DualGenPoly_eq_mul⟩

/-- The dual generator polynomial $h(x) = 1 + x^2 + x^3 + x^4$ divides $x^7 - 1$ in
$\mathbb{F}_2[x]$. -/
theorem hamming743DualGenPoly_dvd_X_pow_seven_sub_one :
    hamming743DualGenPoly ∣ Polynomial.X ^ 7 - 1 := by
  rw [← reverse_hamming743CheckPoly]
  exact TauCeti.reverse_dvd_X_pow_sub_one
    (by rw [mul_comm, hamming743GenPoly_mul_checkPoly])

/-! ### The binary cyclic Hamming code `hamming743Code` and its Euclidean dual -/

/-- The binary cyclic $[7, 4, 3]$ Hamming code $C \subseteq \mathbb{F}_2^7$ generated by
$g(x) = 1 + x + x^3$. -/
noncomputable def hamming743Code : TauCeti.LinearCode (ZMod 2) (Fin 7) :=
  TauCeti.cyclicCodeOfGenPoly 7 hamming743GenPoly

/-- Definitional expansion of `hamming743Code`. -/
theorem hamming743Code_def :
    hamming743Code = TauCeti.cyclicCodeOfGenPoly 7 hamming743GenPoly := by rfl

/-- The Euclidean dual code $C^{\perp_{\mathrm{Euc}}} \subseteq \mathbb{F}_2^7$, generated by
$h(x) = 1 + x^2 + x^3 + x^4$. -/
noncomputable def hamming743DualCode : TauCeti.LinearCode (ZMod 2) (Fin 7) :=
  TauCeti.cyclicCodeOfGenPoly 7 hamming743DualGenPoly

/-- Definitional expansion of `hamming743DualCode`. -/
theorem hamming743DualCode_def :
    hamming743DualCode = TauCeti.cyclicCodeOfGenPoly 7 hamming743DualGenPoly := by rfl

/-- The binary Hamming code `hamming743Code` is a cyclic linear code. -/
theorem isCyclicCode_hamming743Code : TauCeti.IsCyclicCode hamming743Code :=
  TauCeti.isCyclicCode_cyclicCodeOfGenPoly hamming743GenPoly_dvd_X_pow_seven_sub_one

/-- The dual code `hamming743DualCode` is a cyclic linear code. -/
theorem isCyclicCode_hamming743DualCode : TauCeti.IsCyclicCode hamming743DualCode :=
  TauCeti.isCyclicCode_cyclicCodeOfGenPoly hamming743DualGenPoly_dvd_X_pow_seven_sub_one

/-- The binary Hamming code `hamming743Code` has dimension $4$ over $\mathbb{F}_2$. -/
@[simp]
theorem finrank_hamming743Code : Module.finrank (ZMod 2) hamming743Code = 4 := by
  rw [hamming743Code_def,
    TauCeti.finrank_cyclicCodeOfGenPoly hamming743GenPoly_dvd_X_pow_seven_sub_one,
    natDegree_hamming743GenPoly]

/-- The dual code `hamming743DualCode` has dimension $3$ over $\mathbb{F}_2$. -/
@[simp]
theorem finrank_hamming743DualCode : Module.finrank (ZMod 2) hamming743DualCode = 3 := by
  rw [hamming743DualCode_def,
    TauCeti.finrank_cyclicCodeOfGenPoly hamming743DualGenPoly_dvd_X_pow_seven_sub_one,
    natDegree_hamming743DualGenPoly]

/-- The Euclidean dual of `hamming743Code` is `hamming743DualCode`. -/
theorem euclideanDual_hamming743Code_eq :
    hamming743Code.euclideanDual = hamming743DualCode := by
  rw [hamming743Code_def, hamming743DualCode_def, ← reverse_hamming743CheckPoly]
  exact TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq
    (by rw [mul_comm, hamming743GenPoly_mul_checkPoly])

/-- The Euclidean dual of `hamming743Code` has dimension $3$ over $\mathbb{F}_2$. -/
@[simp]
theorem finrank_euclideanDual_hamming743Code :
    Module.finrank (ZMod 2) hamming743Code.euclideanDual = 3 := by
  rw [euclideanDual_hamming743Code_eq, finrank_hamming743DualCode]

/-- The binary cyclic Hamming code `hamming743Code` is Euclidean dual-containing:
$C^{\perp_{\mathrm{Euc}}} \subseteq C$. -/
theorem euclideanDual_hamming743Code_le :
    hamming743Code.euclideanDual ≤ hamming743Code := by
  rw [euclideanDual_hamming743Code_eq, hamming743DualCode_def, hamming743Code_def]
  exact TauCeti.cyclicCodeOfGenPoly_antitone hamming743GenPoly_dvd_dualGenPoly

/-- The binary cyclic Hamming code `hamming743Code` is nonzero. -/
theorem hamming743Code_ne_bot : hamming743Code ≠ ⊥ := by
  intro hbot
  have hdim := finrank_hamming743Code
  rw [hbot] at hdim
  exact absurd hdim (by simp)

/-! ### Explicit parity-check matrix and exact Hamming and symbol-pair minimum distances -/

/-- The explicit $3 \times 7$ cyclic parity-check matrix of `hamming743Code` whose rows are the
three cyclic shifts of the dual generator polynomial $h(x) = 1 + x^2 + x^3 + x^4$. -/
def hamming743ParityCheckMatrix : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of
    ![![1, 0, 1, 1, 1, 0, 0],
      ![0, 1, 0, 1, 1, 1, 0],
      ![0, 0, 1, 0, 1, 1, 1]]

/-- Definitional expansion of `hamming743ParityCheckMatrix`. -/
theorem hamming743ParityCheckMatrix_def :
    hamming743ParityCheckMatrix =
      Matrix.of
        ![![1, 0, 1, 1, 1, 0, 0],
          ![0, 1, 0, 1, 1, 1, 0],
          ![0, 0, 1, 0, 1, 1, 1]] := by rfl

private lemma row_zero_hamming743ParityCheckMatrix :
    hamming743ParityCheckMatrix.row 0 = TauCeti.polyToCodeword 7 hamming743DualGenPoly := by
  ext i
  rw [TauCeti.polyToCodeword_apply, coeff_hamming743DualGenPoly]
  fin_cases i <;> rfl

private lemma row_zero_mem_hamming743DualCode :
    hamming743ParityCheckMatrix.row 0 ∈ hamming743DualCode := by
  rw [row_zero_hamming743ParityCheckMatrix, hamming743DualCode_def,
    TauCeti.mem_cyclicCodeOfGenPoly,
    TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt
      (by rw [natDegree_hamming743DualGenPoly]; omega)]

private lemma row_one_eq_cyclicShift_row_zero :
    hamming743ParityCheckMatrix.row 1 =
      TauCeti.cyclicShift (ZMod 2) 7 (hamming743ParityCheckMatrix.row 0) := by
  decide

private lemma row_two_eq_cyclicShift_row_one :
    hamming743ParityCheckMatrix.row 2 =
      TauCeti.cyclicShift (ZMod 2) 7 (hamming743ParityCheckMatrix.row 1) := by
  decide

private lemma generatedBy_hamming743ParityCheckMatrix_le :
    hamming743ParityCheckMatrix.generatedBy ≤ hamming743DualCode := by
  rw [Matrix.generatedBy_le_iff]
  intro r
  have h0 : hamming743ParityCheckMatrix.row 0 ∈ hamming743DualCode :=
    row_zero_mem_hamming743DualCode
  have h1 : hamming743ParityCheckMatrix.row 1 ∈ hamming743DualCode := by
    rw [row_one_eq_cyclicShift_row_zero]
    exact isCyclicCode_hamming743DualCode _ h0
  have h2 : hamming743ParityCheckMatrix.row 2 ∈ hamming743DualCode := by
    rw [row_two_eq_cyclicShift_row_one]
    exact isCyclicCode_hamming743DualCode _ h1
  fin_cases r
  · exact h0
  · exact h1
  · exact h2

private lemma linearIndependent_row_hamming743ParityCheckMatrix :
    LinearIndependent (ZMod 2) hamming743ParityCheckMatrix.row := by
  rw [Fintype.linearIndependent_iff]
  exact (by decide : ∀ c : Fin 3 → ZMod 2,
    ∑ r : Fin 3, c r • hamming743ParityCheckMatrix.row r = 0 → ∀ i : Fin 3, c i = 0)

private lemma generatedBy_hamming743ParityCheckMatrix_eq :
    hamming743ParityCheckMatrix.generatedBy = hamming743DualCode := by
  refine Submodule.eq_of_le_of_finrank_eq generatedBy_hamming743ParityCheckMatrix_le ?_
  rw [Matrix.generatedBy_eq_span_rows,
    finrank_span_eq_card linearIndependent_row_hamming743ParityCheckMatrix,
    Fintype.card_fin, finrank_hamming743DualCode]

/-- `hamming743ParityCheckMatrix` is a parity-check matrix for `hamming743Code`. -/
theorem isParityCheckMatrix_hamming743ParityCheckMatrix :
    hamming743Code.IsParityCheckMatrix hamming743ParityCheckMatrix := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def, Matrix.checkedBy_eq_euclideanDual_generatedBy,
    generatedBy_hamming743ParityCheckMatrix_eq, ← euclideanDual_hamming743Code_eq,
    Submodule.euclideanDual_euclideanDual]

/-- A word $v \in \mathbb{F}_2^7$ belongs to `hamming743Code` if and only if its syndrome under
`hamming743ParityCheckMatrix` vanishes. -/
theorem mem_hamming743Code_iff_mulVec_eq_zero (v : Fin 7 → ZMod 2) :
    v ∈ hamming743Code ↔ hamming743ParityCheckMatrix *ᵥ v = 0 :=
  TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp
    isParityCheckMatrix_hamming743ParityCheckMatrix v

private lemma genWord_mem_hamming743Code :
    (![1, 1, 0, 1, 0, 0, 0] : Fin 7 → ZMod 2) ∈ hamming743Code := by
  rw [mem_hamming743Code_iff_mulVec_eq_zero]
  decide

private lemma genWord_ne_zero :
    (![1, 1, 0, 1, 0, 0, 0] : Fin 7 → ZMod 2) ≠ 0 := by
  decide

private lemma nontrivial_hamming743Code_set :
    (hamming743Code : Set (Fin 7 → ZMod 2)).Nontrivial :=
  ⟨0, hamming743Code.zero_mem, ![1, 1, 0, 1, 0, 0, 0], genWord_mem_hamming743Code,
    genWord_ne_zero.symm⟩

private lemma eq_vec_of_mulVec_hamming743ParityCheckMatrix_eq_zero {z : Fin 7 → ZMod 2}
    (hz : hamming743ParityCheckMatrix *ᵥ z = 0) :
    z = ![z 3 + z 5 + z 6, z 3 + z 4 + z 5, z 4 + z 5 + z 6, z 3, z 4, z 5, z 6] := by
  have h0 : z 0 + z 2 + z 3 + z 4 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_seven, hamming743ParityCheckMatrix, add_assoc] using
      congrFun hz 0
  have h1 : z 1 + z 3 + z 4 + z 5 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_seven, hamming743ParityCheckMatrix, add_assoc] using
      congrFun hz 1
  have h2 : z 2 + z 4 + z 5 + z 6 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_seven, hamming743ParityCheckMatrix, add_assoc] using
      congrFun hz 2
  have hz2 : z 2 = z 4 + z 5 + z 6 := by
    revert h2
    generalize z 2 = a2, z 4 = a4, z 5 = a5, z 6 = a6
    decide +revert
  have hz1 : z 1 = z 3 + z 4 + z 5 := by
    revert h1
    generalize z 1 = a1, z 3 = a3, z 4 = a4, z 5 = a5
    decide +revert
  have hz0 : z 0 = z 3 + z 5 + z 6 := by
    rw [hz2] at h0
    revert h0
    generalize z 0 = a0, z 3 = a3, z 4 = a4, z 5 = a5, z 6 = a6
    decide +revert
  ext i
  fin_cases i
  · exact hz0
  · exact hz1
  · exact hz2
  · rfl
  · rfl
  · rfl
  · rfl

private lemma three_le_hammingNorm_of_mem_hamming743Code {z : Fin 7 → ZMod 2}
    (hz : z ∈ hamming743Code) (hz0 : z ≠ 0) :
    3 ≤ hammingNorm z := by
  rw [mem_hamming743Code_iff_mulVec_eq_zero] at hz
  have hvec := eq_vec_of_mulVec_hamming743ParityCheckMatrix_eq_zero hz
  generalize z 3 = a, z 4 = b, z 5 = c, z 6 = d at hvec
  rw [hvec] at hz0 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  · exact absurd (by decide) hz0
  all_goals decide

private lemma five_le_bSymbolWeight_two_of_mem_hamming743Code {z : Fin 7 → ZMod 2}
    (hz : z ∈ hamming743Code) (hz0 : z ≠ 0) :
    5 ≤ TauCeti.bSymbolWeight 2 z := by
  rw [mem_hamming743Code_iff_mulVec_eq_zero] at hz
  have hvec := eq_vec_of_mulVec_hamming743ParityCheckMatrix_eq_zero hz
  generalize z 3 = a, z 4 = b, z 5 = c, z 6 = d at hvec
  rw [hvec] at hz0 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  · exact absurd (by decide) hz0
  all_goals decide

/-- The binary cyclic Hamming code `hamming743Code` has exact minimum Hamming distance
$d_{\mathrm{H}}(C) = 3$. -/
@[simp]
theorem hammingMinDist_hamming743Code :
    (hamming743Code : Set (Fin 7 → ZMod 2)).hammingMinDist = 3 := by
  have hne : hamming743Code.toAddSubgroup ≠ ⊥ := by
    intro hbot
    exact genWord_ne_zero (AddSubgroup.mem_bot.mp (hbot ▸ genWord_mem_hamming743Code))
  obtain ⟨x, hx, hx0, hd⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne
  have hcoe : (hamming743Code.toAddSubgroup : Set (Fin 7 → ZMod 2)) =
      (hamming743Code : Set (Fin 7 → ZMod 2)) := rfl
  rw [hcoe] at hd
  refine le_antisymm ?_ ?_
  · have hle := Set.hammingMinDist_le_hammingNorm hamming743Code.zero_mem
      genWord_mem_hamming743Code genWord_ne_zero
    have hnorm : hammingNorm (![1, 1, 0, 1, 0, 0, 0] : Fin 7 → ZMod 2) = 3 := by decide
    exact hnorm ▸ hle
  · rw [← hd]
    exact three_le_hammingNorm_of_mem_hamming743Code hx hx0

/-- The binary cyclic Hamming code `hamming743Code` has exact minimum symbol-pair distance
$d_{\mathrm{p}}(C) = 5$. -/
@[simp]
theorem bSymbolMinDist_two_hamming743Code :
    TauCeti.bSymbolMinDist 2 (hamming743Code : Set (Fin 7 → ZMod 2)) = 5 := by
  refine le_antisymm ?_ ?_
  · have hle := TauCeti.bSymbolMinDist_le (b := 2) hamming743Code.zero_mem
      genWord_mem_hamming743Code genWord_ne_zero.symm
    have hdist : TauCeti.bSymbolDist 2 (0 : Fin 7 → ZMod 2) ![1, 1, 0, 1, 0, 0, 0] = 5 := by
      decide
    exact hdist ▸ hle
  · rw [TauCeti.le_bSymbolMinDist_iff nontrivial_hamming743Code_set]
    intro x hx y hy hxy
    rw [TauCeti.bSymbolDist_eq_bSymbolWeight_sub]
    exact five_le_bSymbolWeight_two_of_mem_hamming743Code
      (hamming743Code.sub_mem hx hy) (sub_ne_zero.mpr hxy)

/-! ### Concrete error patterns `(1100000 | 0100000)` and `(1000000 | 1000000)` -/

/-- The $X$-component $x = (1, 1, 0, 0, 0, 0, 0) \in \mathbb{F}_2^7$ of the concrete error
$(x \mid y) = (1100000 \mid 0100000)$ in Section II of the paper. -/
def hamming743ExampleX : Fin 7 → ZMod 2 :=
  ![1, 1, 0, 0, 0, 0, 0]

/-- Definitional expansion of `hamming743ExampleX`. -/
theorem hamming743ExampleX_def :
    hamming743ExampleX = ![1, 1, 0, 0, 0, 0, 0] := by rfl

/-- The $Z$-component $y = (0, 1, 0, 0, 0, 0, 0) \in \mathbb{F}_2^7$ of the concrete error
$(x \mid y) = (1100000 \mid 0100000)$ in Section II of the paper. -/
def hamming743ExampleY : Fin 7 → ZMod 2 :=
  ![0, 1, 0, 0, 0, 0, 0]

/-- Definitional expansion of `hamming743ExampleY`. -/
theorem hamming743ExampleY_def :
    hamming743ExampleY = ![0, 1, 0, 0, 0, 0, 0] := by rfl

/-- The paired error vector $(x \mid y) = (1100000 \mid 0100000) \in \mathbb{F}_2^7 \times
\mathbb{F}_2^7$ from Section II of the paper. -/
def hamming743ExampleError : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2) :=
  (hamming743ExampleX, hamming743ExampleY)

/-- Definitional expansion of `hamming743ExampleError`. -/
theorem hamming743ExampleError_def :
    hamming743ExampleError = (hamming743ExampleX, hamming743ExampleY) := by rfl

/-- The single-qubit combined Pauli-$Y$ error pattern
$(1000000 \mid 1000000) \in \mathbb{F}_2^7 \times \mathbb{F}_2^7$ of Hamming weight $1$ whose
neighbour error $y + R(x)$ has Hamming weight $2$. -/
def hamming743SingleYError : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2) :=
  (![1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0])

/-- Definitional expansion of `hamming743SingleYError`. -/
theorem hamming743SingleYError_def :
    hamming743SingleYError = (![1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0]) := by rfl

/-- For the example error $(x \mid y) = (1100000 \mid 0100000)$, the neighbour error
$y + R(x)$ has Hamming weight $1 \le \lfloor (d_{\mathrm{H}}(C) - 1) / 2 \rfloor$. -/
@[simp]
theorem hammingNorm_neighbour_hamming743ExampleError :
    hammingNorm (hamming743ExampleY + TauCeti.cyclicShiftEquiv (ZMod 2) 7 hamming743ExampleX) =
      1 := by
  decide

/-- For the single-qubit combined error $(x \mid y) = (1000000 \mid 1000000)$, the neighbour error
$y + R(x) = (1, 1, 0, 0, 0, 0, 0)$ has Hamming weight
$2 > \lfloor (d_{\mathrm{H}}(C) - 1) / 2 \rfloor = 1$. -/
@[simp]
theorem hammingNorm_neighbour_hamming743SingleYError :
    hammingNorm
        (hamming743SingleYError.2 +
          TauCeti.cyclicShiftEquiv (ZMod 2) 7 hamming743SingleYError.1) =
      2 := by
  decide

end Papers.arxiv_2409_10979
