module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sk. Safique Ahmad, Neha Bhadala, "On the
   specific solutions of reduced biquaternion equality constrained least squares problem and
   their relative forward error bound", arXiv:2412.11059, https://arxiv.org/abs/2412.11059.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Reduced Biquaternion Algebra, Norms, and Real and Complex Matrix Representations

This module formalizes Sections 1 and 2 (up to Lemma 2.3) of `arXiv:2412.11059` in Lean with
standard axioms. Reduced biquaternions are modeled on `SplitComplex ℂ = QuadraticAlgebra ℂ 1 0`,
with basis `{1, unitI, unitJ, unitK}`, idempotents `idemE1` and `idemE2`, zero divisors, non-units,
Euclidean and Frobenius norms, matrix embeddings `ofRealMat` and `ofComplexMat`, real and complex
representations `realRep` and `complexRep`, first block columns `realColRep` and `complexColRep`,
orthogonal/unitary generators `symmQ`, `symmR`, `symmS`, `symmP`, equal-norm concatenation scaling,
and RBLSE reduction bridges.

## Main declarations

- `Papers.«arxiv-2412.11059».ReducedBiquat`, `Papers.«arxiv-2412.11059».unitI`,
  `Papers.«arxiv-2412.11059».unitJ`, `Papers.«arxiv-2412.11059».unitK`,
  `Papers.«arxiv-2412.11059».idemE1`, `Papers.«arxiv-2412.11059».idemE2`: reduced biquaternion
  carrier, basis units $\mathbf{i}, \mathbf{j}, \mathbf{k}$, and orthogonal idempotents $e_1, e_2$.
- `Papers.«arxiv-2412.11059».instNormedAddCommGroupReducedBiquat`,
  `Papers.«arxiv-2412.11059».instNormedSpaceRealReducedBiquat`,
  `Papers.«arxiv-2412.11059».instNormedSpaceComplexReducedBiquat`: scoped Euclidean norm instances.
- `Papers.«arxiv-2412.11059».ofRealMat`, `Papers.«arxiv-2412.11059».ofComplexMat`,
  `Papers.«arxiv-2412.11059».hCat`, `Papers.«arxiv-2412.11059».hCat4`,
  `Papers.«arxiv-2412.11059».blockCols4`, `Papers.«arxiv-2412.11059».blockCols2`,
  `Papers.«arxiv-2412.11059».blockDiag4`, `Papers.«arxiv-2412.11059».blockDiag2`: matrix embeddings
  and block constructors.
- `Papers.«arxiv-2412.11059».realRep`, `Papers.«arxiv-2412.11059».realColRep`,
  `Papers.«arxiv-2412.11059».symmQ`, `Papers.«arxiv-2412.11059».symmR`,
  `Papers.«arxiv-2412.11059».symmS`, `Papers.«arxiv-2412.11059».complexRep`,
  `Papers.«arxiv-2412.11059».complexColRep`, `Papers.«arxiv-2412.11059».symmP`: real and complex
  matrix representations and orthogonal/unitary block-column generators.
- `Papers.«arxiv-2412.11059».frobenius_eq_half_hCat4`,
  `Papers.«arxiv-2412.11059».frobenius_eq_inv_sqrt_two_hCat`,
  `Papers.«arxiv-2412.11059».realRep_mul`, `Papers.«arxiv-2412.11059».complexRep_mul`,
  `Papers.«arxiv-2412.11059».frobenius_mul_ofRealMat_sub`,
  `Papers.«arxiv-2412.11059».mul_ofRealMat_eq_iff`,
  `Papers.«arxiv-2412.11059».frobenius_mul_ofComplexMat_sub`,
  `Papers.«arxiv-2412.11059».mul_ofComplexMat_eq_iff`: norm scaling, homomorphism laws, and RBLSE
  reduction bridges.

## Source correspondence

Source: `RBLSE_Revision_cleaned.tex` (`arXiv:2412.11059`).

- `\label{sec1}`: `idemE1`, `idemE2`, `idemE1_add_idemE2`, `idemE1_mul_idemE2`, `idemE1_sq`,
  `idemE2_sq`, `smul_idemE1_mul_idemE2`, `smul_idemE2_mul_idemE1`, `smul_idemE1_ne_zero`,
  `smul_idemE2_ne_zero`, `not_isUnit_idemE1`, `not_isUnit_idemE2`, `exists_ne_zero_not_isUnit`.
- `\label{sec2}`: `ReducedBiquat`, `unitI`, `unitJ`, `unitK`, `coord0`, `coord1`, `coord2`,
  `coord3`, `cFst`, `cSnd`, `mkReal`, `mkComplex`, `eq_real_basis`, `eq_complex_add_mul_unitJ`,
  `unitI_sq`, `unitK_sq`, `unitJ_sq`, `unitI_mul_unitJ`, `unitJ_mul_unitI`, `unitJ_mul_unitK`,
  `unitK_mul_unitJ`, `unitK_mul_unitI`, `unitI_mul_unitK`,
  `norm_reducedBiquat_eq_sqrt_coords`, `norm_reducedBiquat_eq_sqrt_complex`.
- `\label{eq2.1}`: `frobenius_norm_reducedBiquat_eq_sqrt`, `frobenius_norm_sq_reducedBiquat`.
- `\label{eq2.2}`: `realRep`, `complexRep`.
- `\label{eq2.3}`: `realColRep`, `realRep_eq_blockCols4`.
- `\label{Qm}`: `symmQ`, `symmR`, `symmS`, `symmQ_mem_orthogonalGroup`,
  `symmR_mem_orthogonalGroup`, `symmS_mem_orthogonalGroup`.
- `\label{ec}`: `frobenius_eq_half_realRep`, `frobenius_eq_realColRep`.
- `\label{lem2}`: `frobenius_eq_half_hCat4`, `frobenius_eq_half_blockCols4`.
- `\label{eq2.4}`: `complexColRep`, `complexRep_eq_blockCols2`.
- `\label{Pm}`: `symmP`, `symmP_mem_unitaryGroup`.
- `\label{er}`: `frobenius_eq_inv_sqrt_two_complexRep`, `frobenius_eq_complexColRep`.
- `\label{lem22}`: `frobenius_eq_inv_sqrt_two_hCat`, `frobenius_eq_inv_sqrt_two_blockCols2`.
- `\label{lem2.3}`: `eq_iff_complexRep_eq`, `complexRep_eq_iff_realRep_eq`, `realRep_add`,
  `complexRep_add`, `realRep_smul`, `complexRep_smul`, `realRep_mul`, `complexRep_mul`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_11059

open scoped Matrix Matrix.Norms.Frobenius QuadraticAlgebra

/-! ### 1. Canonical Reduced Biquaternion Carrier, Basis Units, and Idempotents -/

/-- The commutative algebra of reduced biquaternions $\mathbb{Q}_{\mathbb{R}}$, realized as the
split-complex quadratic algebra `SplitComplex ℂ = QuadraticAlgebra ℂ 1 0`. -/
abbrev ReducedBiquat : Type := SplitComplex ℂ

/-- First imaginary basis unit $\mathbf{i} = \langle i, 0 \rangle$ of `ReducedBiquat`. -/
def unitI : ReducedBiquat := ⟨Complex.I, 0⟩

/-- Second imaginary basis unit $\mathbf{j} = \omega = \langle 0, 1 \rangle$ of `ReducedBiquat`. -/
def unitJ : ReducedBiquat := QuadraticAlgebra.omega

/-- Third imaginary basis unit $\mathbf{k} = \langle 0, i \rangle$ of `ReducedBiquat`. -/
def unitK : ReducedBiquat := ⟨0, Complex.I⟩

/-- Zeroth real coordinate $p_0$ of
$\zeta = p_0 + p_1\mathbf{i} + p_2\mathbf{j} + p_3\mathbf{k}$. -/
def coord0 (ζ : ReducedBiquat) : ℝ := ζ.re.re

/-- First real coordinate $p_1$ of $\zeta = p_0 + p_1\mathbf{i} + p_2\mathbf{j} + p_3\mathbf{k}$. -/
def coord1 (ζ : ReducedBiquat) : ℝ := ζ.re.im

/-- Second real coordinate $p_2$ of
$\zeta = p_0 + p_1\mathbf{i} + p_2\mathbf{j} + p_3\mathbf{k}$. -/
def coord2 (ζ : ReducedBiquat) : ℝ := ζ.im.re

/-- Third real coordinate $p_3$ of $\zeta = p_0 + p_1\mathbf{i} + p_2\mathbf{j} + p_3\mathbf{k}$. -/
def coord3 (ζ : ReducedBiquat) : ℝ := ζ.im.im

/-- First complex component $r_1$ of $\zeta = r_1 + r_2\mathbf{j}$. -/
def cFst (ζ : ReducedBiquat) : ℂ := ζ.re

/-- Second complex component $r_2$ of $\zeta = r_1 + r_2\mathbf{j}$. -/
def cSnd (ζ : ReducedBiquat) : ℂ := ζ.im

/-- Constructs $p_0 + p_1\mathbf{i} + p_2\mathbf{j} + p_3\mathbf{k}$ from four real coordinates. -/
def mkReal (p₀ p₁ p₂ p₃ : ℝ) : ReducedBiquat := ⟨⟨p₀, p₁⟩, ⟨p₂, p₃⟩⟩

/-- Constructs $r_1 + r_2\mathbf{j}$ from two complex components. -/
def mkComplex (r₁ r₂ : ℂ) : ReducedBiquat := ⟨r₁, r₂⟩

lemma unitI_def : unitI = (⟨Complex.I, 0⟩ : ReducedBiquat) := rfl
lemma unitJ_def : unitJ = (QuadraticAlgebra.omega : ReducedBiquat) := rfl
lemma unitK_def : unitK = (⟨0, Complex.I⟩ : ReducedBiquat) := rfl
lemma coord0_def (ζ : ReducedBiquat) : coord0 ζ = ζ.re.re := rfl
lemma coord1_def (ζ : ReducedBiquat) : coord1 ζ = ζ.re.im := rfl
lemma coord2_def (ζ : ReducedBiquat) : coord2 ζ = ζ.im.re := rfl
lemma coord3_def (ζ : ReducedBiquat) : coord3 ζ = ζ.im.im := rfl
lemma cFst_def (ζ : ReducedBiquat) : cFst ζ = ζ.re := rfl
lemma cSnd_def (ζ : ReducedBiquat) : cSnd ζ = ζ.im := rfl
lemma mkReal_def (p₀ p₁ p₂ p₃ : ℝ) : mkReal p₀ p₁ p₂ p₃ = ⟨⟨p₀, p₁⟩, ⟨p₂, p₃⟩⟩ := rfl
lemma mkComplex_def (r₁ r₂ : ℂ) : mkComplex r₁ r₂ = ⟨r₁, r₂⟩ := rfl

/-- Two reduced biquaternions are equal if and only if their two complex components agree. -/
theorem ext_complex {ζ ξ : ReducedBiquat} (h₁ : cFst ζ = cFst ξ) (h₂ : cSnd ζ = cSnd ξ) :
    ζ = ξ := QuadraticAlgebra.ext h₁ h₂

/-- Two reduced biquaternions are equal if and only if all four real coordinates agree. -/
@[ext]
theorem ext_real {ζ ξ : ReducedBiquat} (h₀ : coord0 ζ = coord0 ξ) (h₁ : coord1 ζ = coord1 ξ)
    (h₂ : coord2 ζ = coord2 ξ) (h₃ : coord3 ζ = coord3 ξ) : ζ = ξ :=
  QuadraticAlgebra.ext (Complex.ext h₀ h₁) (Complex.ext h₂ h₃)

@[simp, grind =] lemma cFst_mkComplex (r₁ r₂ : ℂ) : cFst (mkComplex r₁ r₂) = r₁ := rfl
@[simp, grind =] lemma cSnd_mkComplex (r₁ r₂ : ℂ) : cSnd (mkComplex r₁ r₂) = r₂ := rfl
@[simp, grind =] lemma coord0_mkReal (p₀ p₁ p₂ p₃ : ℝ) : coord0 (mkReal p₀ p₁ p₂ p₃) = p₀ := rfl
@[simp, grind =] lemma coord1_mkReal (p₀ p₁ p₂ p₃ : ℝ) : coord1 (mkReal p₀ p₁ p₂ p₃) = p₁ := rfl
@[simp, grind =] lemma coord2_mkReal (p₀ p₁ p₂ p₃ : ℝ) : coord2 (mkReal p₀ p₁ p₂ p₃) = p₂ := rfl
@[simp, grind =] lemma coord3_mkReal (p₀ p₁ p₂ p₃ : ℝ) : coord3 (mkReal p₀ p₁ p₂ p₃) = p₃ := rfl

@[simp, grind =] lemma cFst_zero : cFst 0 = 0 := rfl
@[simp, grind =] lemma cSnd_zero : cSnd 0 = 0 := rfl
@[simp, grind =] lemma cFst_one : cFst 1 = 1 := rfl
@[simp, grind =] lemma cSnd_one : cSnd 1 = 0 := rfl
@[simp, grind =] lemma cFst_unitI : cFst unitI = Complex.I := rfl
@[simp, grind =] lemma cSnd_unitI : cSnd unitI = 0 := rfl
@[simp, grind =] lemma cFst_unitJ : cFst unitJ = 0 := rfl
@[simp, grind =] lemma cSnd_unitJ : cSnd unitJ = 1 := rfl
@[simp, grind =] lemma cFst_unitK : cFst unitK = 0 := rfl
@[simp, grind =] lemma cSnd_unitK : cSnd unitK = Complex.I := rfl
@[simp, grind =] lemma cFst_add (ζ ξ : ReducedBiquat) : cFst (ζ + ξ) = cFst ζ + cFst ξ := rfl
@[simp, grind =] lemma cSnd_add (ζ ξ : ReducedBiquat) : cSnd (ζ + ξ) = cSnd ζ + cSnd ξ := rfl
@[simp, grind =] lemma cFst_sub (ζ ξ : ReducedBiquat) : cFst (ζ - ξ) = cFst ζ - cFst ξ := rfl
@[simp, grind =] lemma cSnd_sub (ζ ξ : ReducedBiquat) : cSnd (ζ - ξ) = cSnd ζ - cSnd ξ := rfl
@[simp, grind =] lemma cFst_neg (ζ : ReducedBiquat) : cFst (-ζ) = -cFst ζ := rfl
@[simp, grind =] lemma cSnd_neg (ζ : ReducedBiquat) : cSnd (-ζ) = -cSnd ζ := rfl
@[simp, grind =] lemma cFst_smul_complex (c : ℂ) (ζ : ReducedBiquat) :
    cFst (c • ζ) = c * cFst ζ := rfl
@[simp, grind =] lemma cSnd_smul_complex (c : ℂ) (ζ : ReducedBiquat) :
    cSnd (c • ζ) = c * cSnd ζ := rfl
@[simp, grind =] lemma cFst_smul_real (r : ℝ) (ζ : ReducedBiquat) :
    cFst (r • ζ) = r • cFst ζ := rfl
@[simp, grind =] lemma cSnd_smul_real (r : ℝ) (ζ : ReducedBiquat) :
    cSnd (r • ζ) = r • cSnd ζ := rfl
@[simp, grind =] lemma cFst_mul (ζ ξ : ReducedBiquat) :
    cFst (ζ * ξ) = cFst ζ * cFst ξ + cSnd ζ * cSnd ξ := by simp [cFst, cSnd]
@[simp, grind =] lemma cSnd_mul (ζ ξ : ReducedBiquat) :
    cSnd (ζ * ξ) = cFst ζ * cSnd ξ + cSnd ζ * cFst ξ := by simp [cFst, cSnd]
@[simp, grind =] lemma cFst_algebraMap (c : ℂ) : cFst (algebraMap ℂ ReducedBiquat c) = c := rfl
@[simp, grind =] lemma cSnd_algebraMap (c : ℂ) : cSnd (algebraMap ℂ ReducedBiquat c) = 0 := rfl

@[simp, grind =] lemma coord0_algebraMap_complex (c : ℂ) :
    coord0 (algebraMap ℂ ReducedBiquat c) = c.re := rfl
@[simp, grind =] lemma coord1_algebraMap_complex (c : ℂ) :
    coord1 (algebraMap ℂ ReducedBiquat c) = c.im := rfl
@[simp, grind =] lemma coord2_algebraMap_complex (c : ℂ) :
    coord2 (algebraMap ℂ ReducedBiquat c) = 0 := rfl
@[simp, grind =] lemma coord3_algebraMap_complex (c : ℂ) :
    coord3 (algebraMap ℂ ReducedBiquat c) = 0 := rfl

@[simp, grind =] lemma coord0_zero : coord0 0 = 0 := rfl
@[simp, grind =] lemma coord1_zero : coord1 0 = 0 := rfl
@[simp, grind =] lemma coord2_zero : coord2 0 = 0 := rfl
@[simp, grind =] lemma coord3_zero : coord3 0 = 0 := rfl
@[simp, grind =] lemma coord0_one : coord0 1 = 1 := rfl
@[simp, grind =] lemma coord1_one : coord1 1 = 0 := rfl
@[simp, grind =] lemma coord2_one : coord2 1 = 0 := rfl
@[simp, grind =] lemma coord3_one : coord3 1 = 0 := rfl
@[simp, grind =] lemma coord0_unitI : coord0 unitI = 0 := rfl
@[simp, grind =] lemma coord1_unitI : coord1 unitI = 1 := rfl
@[simp, grind =] lemma coord2_unitI : coord2 unitI = 0 := rfl
@[simp, grind =] lemma coord3_unitI : coord3 unitI = 0 := rfl
@[simp, grind =] lemma coord0_unitJ : coord0 unitJ = 0 := rfl
@[simp, grind =] lemma coord1_unitJ : coord1 unitJ = 0 := rfl
@[simp, grind =] lemma coord2_unitJ : coord2 unitJ = 1 := rfl
@[simp, grind =] lemma coord3_unitJ : coord3 unitJ = 0 := rfl
@[simp, grind =] lemma coord0_unitK : coord0 unitK = 0 := rfl
@[simp, grind =] lemma coord1_unitK : coord1 unitK = 0 := rfl
@[simp, grind =] lemma coord2_unitK : coord2 unitK = 0 := rfl
@[simp, grind =] lemma coord3_unitK : coord3 unitK = 1 := rfl

@[simp, grind =] lemma coord0_add (x y : ReducedBiquat) :
    coord0 (x + y) = coord0 x + coord0 y := rfl
@[simp, grind =] lemma coord1_add (x y : ReducedBiquat) :
    coord1 (x + y) = coord1 x + coord1 y := rfl
@[simp, grind =] lemma coord2_add (x y : ReducedBiquat) :
    coord2 (x + y) = coord2 x + coord2 y := rfl
@[simp, grind =] lemma coord3_add (x y : ReducedBiquat) :
    coord3 (x + y) = coord3 x + coord3 y := rfl
@[simp, grind =] lemma coord0_sub (x y : ReducedBiquat) :
    coord0 (x - y) = coord0 x - coord0 y := rfl
@[simp, grind =] lemma coord1_sub (x y : ReducedBiquat) :
    coord1 (x - y) = coord1 x - coord1 y := rfl
@[simp, grind =] lemma coord2_sub (x y : ReducedBiquat) :
    coord2 (x - y) = coord2 x - coord2 y := rfl
@[simp, grind =] lemma coord3_sub (x y : ReducedBiquat) :
    coord3 (x - y) = coord3 x - coord3 y := rfl
@[simp, grind =] lemma coord0_neg (ζ : ReducedBiquat) : coord0 (-ζ) = -coord0 ζ := rfl
@[simp, grind =] lemma coord1_neg (ζ : ReducedBiquat) : coord1 (-ζ) = -coord1 ζ := rfl
@[simp, grind =] lemma coord2_neg (ζ : ReducedBiquat) : coord2 (-ζ) = -coord2 ζ := rfl
@[simp, grind =] lemma coord3_neg (ζ : ReducedBiquat) : coord3 (-ζ) = -coord3 ζ := rfl
@[simp, grind =] lemma coord0_smul_real (r : ℝ) (ζ : ReducedBiquat) :
    coord0 (r • ζ) = r * coord0 ζ := by simp [coord0]
@[simp, grind =] lemma coord1_smul_real (r : ℝ) (ζ : ReducedBiquat) :
    coord1 (r • ζ) = r * coord1 ζ := by simp [coord1]
@[simp, grind =] lemma coord2_smul_real (r : ℝ) (ζ : ReducedBiquat) :
    coord2 (r • ζ) = r * coord2 ζ := by simp [coord2]
@[simp, grind =] lemma coord3_smul_real (r : ℝ) (ζ : ReducedBiquat) :
    coord3 (r • ζ) = r * coord3 ζ := by simp [coord3]

@[simp, grind =] lemma coord0_mul (ζ ξ : ReducedBiquat) :
    coord0 (ζ * ξ) =
      coord0 ζ * coord0 ξ - coord1 ζ * coord1 ξ + coord2 ζ * coord2 ξ - coord3 ζ * coord3 ξ := by
  simp only [coord0, coord1, coord2, coord3, QuadraticAlgebra.re_mul, one_mul, Complex.add_re,
    Complex.mul_re]; ring

@[simp, grind =] lemma coord1_mul (ζ ξ : ReducedBiquat) :
    coord1 (ζ * ξ) =
      coord0 ζ * coord1 ξ + coord1 ζ * coord0 ξ + coord2 ζ * coord3 ξ + coord3 ζ * coord2 ξ := by
  simp only [coord0, coord1, coord2, coord3, QuadraticAlgebra.re_mul, one_mul, Complex.add_im,
    Complex.mul_im]; ring

@[simp, grind =] lemma coord2_mul (ζ ξ : ReducedBiquat) :
    coord2 (ζ * ξ) =
      coord0 ζ * coord2 ξ - coord1 ζ * coord3 ξ + coord2 ζ * coord0 ξ - coord3 ζ * coord1 ξ := by
  simp only [coord0, coord1, coord2, coord3, QuadraticAlgebra.im_mul, zero_mul, add_zero,
    Complex.add_re, Complex.mul_re]; ring

@[simp, grind =] lemma coord3_mul (ζ ξ : ReducedBiquat) :
    coord3 (ζ * ξ) =
      coord0 ζ * coord3 ξ + coord1 ζ * coord2 ξ + coord2 ζ * coord1 ξ + coord3 ζ * coord0 ξ := by
  simp only [coord0, coord1, coord2, coord3, QuadraticAlgebra.im_mul, zero_mul, add_zero,
    Complex.add_im, Complex.mul_im]; ring

/-- Every reduced biquaternion is reconstructed from its four real coordinates via `mkReal`. -/
@[simp] theorem eq_mkReal_coords (ζ : ReducedBiquat) :
    mkReal (coord0 ζ) (coord1 ζ) (coord2 ζ) (coord3 ζ) = ζ := by ext <;> rfl

/-- Every reduced biquaternion is reconstructed from its two complex components via `mkComplex`. -/
@[simp] theorem eq_mkComplex_coords (ζ : ReducedBiquat) : mkComplex (cFst ζ) (cSnd ζ) = ζ := rfl

/-- Canonical real basis expansion
$\zeta = p_0 \cdot 1 + p_1 \mathbf{i} + p_2 \mathbf{j} + p_3 \mathbf{k}$. -/
theorem eq_real_basis (ζ : ReducedBiquat) :
    ζ = coord0 ζ • 1 + coord1 ζ • unitI + coord2 ζ • unitJ + coord3 ζ • unitK := by ext <;> simp

/-- Canonical complex decomposition $\zeta = r_1 + r_2 \mathbf{j}$ in `ReducedBiquat`. -/
theorem eq_complex_add_mul_unitJ (ζ : ReducedBiquat) :
    ζ = algebraMap ℂ ReducedBiquat (cFst ζ) + algebraMap ℂ ReducedBiquat (cSnd ζ) * unitJ := by
  apply ext_complex <;> simp

/-- In `ReducedBiquat`, the basis element $\mathbf{i}$ satisfies $\mathbf{i}^2 = -1$. -/
@[simp] theorem unitI_sq : unitI ^ 2 = -1 := by ext <;> simp [sq]

/-- In `ReducedBiquat`, the basis element $\mathbf{k}$ satisfies $\mathbf{k}^2 = -1$. -/
@[simp] theorem unitK_sq : unitK ^ 2 = -1 := by ext <;> simp [sq]

/-- In `ReducedBiquat`, the basis element $\mathbf{j}$ satisfies $\mathbf{j}^2 = 1$. -/
@[simp] theorem unitJ_sq : unitJ ^ 2 = 1 := SplitComplex.omega_sq

/-- Multiplication rule $\mathbf{i}\mathbf{j} = \mathbf{k}$ in `ReducedBiquat`. -/
@[simp] theorem unitI_mul_unitJ : unitI * unitJ = unitK := by ext <;> simp

/-- Multiplication rule $\mathbf{j}\mathbf{i} = \mathbf{k}$ in `ReducedBiquat`. -/
@[simp] theorem unitJ_mul_unitI : unitJ * unitI = unitK := by rw [mul_comm, unitI_mul_unitJ]

/-- Multiplication rule $\mathbf{j}\mathbf{k} = \mathbf{i}$ in `ReducedBiquat`. -/
@[simp] theorem unitJ_mul_unitK : unitJ * unitK = unitI := by ext <;> simp

/-- Multiplication rule $\mathbf{k}\mathbf{j} = \mathbf{i}$ in `ReducedBiquat`. -/
@[simp] theorem unitK_mul_unitJ : unitK * unitJ = unitI := by rw [mul_comm, unitJ_mul_unitK]

/-- Multiplication rule $\mathbf{k}\mathbf{i} = -\mathbf{j}$ in `ReducedBiquat`. -/
@[simp] theorem unitK_mul_unitI : unitK * unitI = -unitJ := by ext <;> simp

/-- Multiplication rule $\mathbf{i}\mathbf{k} = -\mathbf{j}$ in `ReducedBiquat`. -/
@[simp] theorem unitI_mul_unitK : unitI * unitK = -unitJ := by rw [mul_comm, unitK_mul_unitI]

/-- First orthogonal idempotent $e_1 = \frac{1 + \mathbf{j}}{2}$ in `ReducedBiquat`. -/
def idemE1 : ReducedBiquat := (2⁻¹ : ℂ) • (1 + unitJ)

/-- Second orthogonal idempotent $e_2 = \frac{1 - \mathbf{j}}{2}$ in `ReducedBiquat`. -/
def idemE2 : ReducedBiquat := (2⁻¹ : ℂ) • (1 - unitJ)

lemma idemE1_def : idemE1 = (2⁻¹ : ℂ) • (1 + unitJ) := rfl
lemma idemE2_def : idemE2 = (2⁻¹ : ℂ) • (1 - unitJ) := rfl

/-- Identification of `idemE1` with `SplitComplex.ePlus`. -/
theorem idemE1_eq_ePlus : idemE1 = (SplitComplex.ePlus : ReducedBiquat) := by
  apply ext_complex <;> simp [idemE1, unitJ, cFst_def, cSnd_def, invOf_eq_inv]

/-- Identification of `idemE2` with `SplitComplex.eMinus`. -/
theorem idemE2_eq_eMinus : idemE2 = (SplitComplex.eMinus : ReducedBiquat) := by
  apply ext_complex <;> simp [idemE2, unitJ, cFst_def, cSnd_def, invOf_eq_inv]

/-- Presentation of `idemE1` via scalar multiplication by $\frac{1}{2} \in \mathbb{R}$. -/
theorem idemE1_eq_real_smul : idemE1 = (1 / 2 : ℝ) • (1 + unitJ) := by
  apply ext_complex <;> simp [idemE1, Complex.real_smul]

/-- Presentation of `idemE2` via scalar multiplication by $\frac{1}{2} \in \mathbb{R}$. -/
theorem idemE2_eq_real_smul : idemE2 = (1 / 2 : ℝ) • (1 - unitJ) := by
  apply ext_complex <;> simp [idemE2, Complex.real_smul]

/-- Presentation of `idemE1` via the algebraic inverse of $2$ in `ℂ`. -/
theorem idemE1_eq_mul_inv_two :
    idemE1 = (1 + unitJ) * algebraMap ℂ ReducedBiquat (2 : ℂ)⁻¹ := by
  rw [idemE1_def, Algebra.smul_def, mul_comm]

/-- Presentation of `idemE2` via the algebraic inverse of $2$ in `ℂ`. -/
theorem idemE2_eq_mul_inv_two :
    idemE2 = (1 - unitJ) * algebraMap ℂ ReducedBiquat (2 : ℂ)⁻¹ := by
  rw [idemE2_def, Algebra.smul_def, mul_comm]

/-- The complementary idempotents satisfy $e_1 + e_2 = 1$. -/
@[simp] theorem idemE1_add_idemE2 : idemE1 + idemE2 = 1 := by
  rw [idemE1_eq_ePlus, idemE2_eq_eMinus, add_comm, SplitComplex.eMinus_add_ePlus]

/-- Orthogonality $e_1 e_2 = 0$ of the reduced biquaternion idempotents. -/
@[simp] theorem idemE1_mul_idemE2 : idemE1 * idemE2 = 0 := by
  rw [idemE1_eq_ePlus, idemE2_eq_eMinus, SplitComplex.ePlus_mul_eMinus]

/-- Orthogonality $e_2 e_1 = 0$ of the reduced biquaternion idempotents. -/
@[simp] theorem idemE2_mul_idemE1 : idemE2 * idemE1 = 0 := by rw [mul_comm, idemE1_mul_idemE2]

/-- Idempotency $e_1^2 = e_1$ in `ReducedBiquat`. -/
@[simp] theorem idemE1_sq : idemE1 ^ 2 = idemE1 := by
  rw [sq, idemE1_eq_ePlus]; exact SplitComplex.isIdempotentElem_ePlus

/-- Idempotency $e_2^2 = e_2$ in `ReducedBiquat`. -/
@[simp] theorem idemE2_sq : idemE2 ^ 2 = idemE2 := by
  rw [sq, idemE2_eq_eMinus]; exact SplitComplex.isIdempotentElem_eMinus

/-- The idempotent $e_1$ is nonzero. -/
theorem idemE1_ne_zero : idemE1 ≠ 0 := by
  intro h; have h0 : cFst idemE1 = 0 := by rw [h, cFst_zero]
  norm_num [idemE1] at h0

/-- The idempotent $e_2$ is nonzero. -/
theorem idemE2_ne_zero : idemE2 ≠ 0 := by
  intro h; have h0 : cFst idemE2 = 0 := by rw [h, cFst_zero]
  norm_num [idemE2] at h0

/-- Every complex multiple $c_1 e_1$ annihilates $e_2$. -/
theorem smul_idemE1_mul_idemE2 (c : ℂ) : (c • idemE1) * idemE2 = 0 := by
  rw [smul_mul_assoc, idemE1_mul_idemE2, smul_zero]

/-- Every complex multiple $c_2 e_2$ annihilates $e_1$. -/
theorem smul_idemE2_mul_idemE1 (c : ℂ) : (c • idemE2) * idemE1 = 0 := by
  rw [smul_mul_assoc, idemE2_mul_idemE1, smul_zero]

/-- For any nonzero complex scalar $c \neq 0$, the element $c e_1$ is nonzero. -/
theorem smul_idemE1_ne_zero {c : ℂ} (hc : c ≠ 0) : c • idemE1 ≠ 0 :=
  smul_ne_zero hc idemE1_ne_zero

/-- For any nonzero complex scalar $c \neq 0$, the element $c e_2$ is nonzero. -/
theorem smul_idemE2_ne_zero {c : ℂ} (hc : c ≠ 0) : c • idemE2 ≠ 0 :=
  smul_ne_zero hc idemE2_ne_zero

/-- The idempotent $e_1$ is not a multiplicative unit in `ReducedBiquat`. -/
theorem not_isUnit_idemE1 : ¬ IsUnit idemE1 := by
  rintro ⟨u, hu⟩
  have h : idemE2 = 0 := by
    calc idemE2 = ↑u⁻¹ * (↑u * idemE2) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * (idemE1 * idemE2) := by rw [hu]
      _ = 0 := by rw [idemE1_mul_idemE2, mul_zero]
  exact idemE2_ne_zero h

/-- The idempotent $e_2$ is not a multiplicative unit in `ReducedBiquat`. -/
theorem not_isUnit_idemE2 : ¬ IsUnit idemE2 := by
  rintro ⟨u, hu⟩
  have h : idemE1 = 0 := by
    calc idemE1 = ↑u⁻¹ * (↑u * idemE1) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * (idemE2 * idemE1) := by rw [hu]
      _ = 0 := by rw [idemE2_mul_idemE1, mul_zero]
  exact idemE1_ne_zero h

/-- Not every nonzero element of `ReducedBiquat` is a unit. -/
theorem exists_ne_zero_not_isUnit : ∃ r : ReducedBiquat, r ≠ 0 ∧ ¬ IsUnit r :=
  ⟨idemE1, idemE1_ne_zero, not_isUnit_idemE1⟩

/-! ### 2. Euclidean Norm on `ReducedBiquat` and Matrix Frobenius Norm -/

/-- Complex-linear equivalence sending $\zeta \in \mathrm{SplitComplex}\,\mathbb{C}$ to
$\mathrm{WithLp.toLp}\,2\,(\zeta.\mathrm{re}, \zeta.\mathrm{im})$. -/
def toComplexProdL2 : SplitComplex ℂ ≃ₗ[ℂ] WithLp 2 (ℂ × ℂ) where
  toFun ζ := WithLp.toLp 2 (ζ.re, ζ.im)
  invFun p := ⟨p.fst, p.snd⟩
  left_inv _ := rfl
  right_inv p := by
    change WithLp.toLp 2 (WithLp.ofLp p) = p
    exact WithLp.toLp_ofLp 2 p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toComplexProdL2_def (ζ : ReducedBiquat) :
    toComplexProdL2 ζ = WithLp.toLp 2 (ζ.re, ζ.im) := rfl
@[simp] lemma toComplexProdL2_fst (ζ : ReducedBiquat) : (toComplexProdL2 ζ).fst = cFst ζ := rfl
@[simp] lemma toComplexProdL2_snd (ζ : ReducedBiquat) : (toComplexProdL2 ζ).snd = cSnd ζ := rfl

/-- Scoped Euclidean `NormedAddCommGroup` structure on `SplitComplex ℂ`, pulled back from
`WithLp 2 (ℂ × ℂ)`. -/
@[instance_reducible]
def instNormedAddCommGroupReducedBiquat : NormedAddCommGroup (SplitComplex ℂ) :=
  NormedAddCommGroup.induced (SplitComplex ℂ) (WithLp 2 (ℂ × ℂ))
    toComplexProdL2.toAddMonoidHom toComplexProdL2.injective

attribute [scoped instance] instNormedAddCommGroupReducedBiquat

/-- Scoped `NormedSpace ℝ` structure on `SplitComplex ℂ` for the Euclidean norm. -/
@[instance_reducible]
def instNormedSpaceRealReducedBiquat : NormedSpace ℝ (SplitComplex ℂ) :=
  NormedSpace.induced ℝ (SplitComplex ℂ) (WithLp 2 (ℂ × ℂ))
    (toComplexProdL2.toLinearMap.restrictScalars ℝ)

attribute [scoped instance] instNormedSpaceRealReducedBiquat

/-- Scoped `NormedSpace ℂ` structure on `SplitComplex ℂ` for the Euclidean norm. -/
@[instance_reducible]
def instNormedSpaceComplexReducedBiquat : NormedSpace ℂ (SplitComplex ℂ) :=
  NormedSpace.induced ℂ (SplitComplex ℂ) (WithLp 2 (ℂ × ℂ)) toComplexProdL2.toLinearMap

attribute [scoped instance] instNormedSpaceComplexReducedBiquat

lemma norm_eq_norm_toComplexProdL2 (ζ : ReducedBiquat) : ‖ζ‖ = ‖toComplexProdL2 ζ‖ := rfl

/-- The squared Euclidean norm of $\zeta = r_1 + r_2\mathbf{j}$ equals $|r_1|^2 + |r_2|^2$. -/
theorem norm_sq_reducedBiquat_complex (ζ : ReducedBiquat) :
    ‖ζ‖ ^ 2 = ‖cFst ζ‖ ^ 2 + ‖cSnd ζ‖ ^ 2 := by
  rw [norm_eq_norm_toComplexProdL2, WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity)]; rfl

/-- The squared Euclidean norm of $\zeta = p_0 + p_1\mathbf{i} + p_2\mathbf{j} + p_3\mathbf{k}$
equals $p_0^2 + p_1^2 + p_2^2 + p_3^2$. -/
theorem norm_sq_reducedBiquat (ζ : ReducedBiquat) :
    ‖ζ‖ ^ 2 = coord0 ζ ^ 2 + coord1 ζ ^ 2 + coord2 ζ ^ 2 + coord3 ζ ^ 2 := by
  rw [norm_sq_reducedBiquat_complex, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [cFst, cSnd, coord0, coord1, coord2, coord3, sq]; ring

/-- The Euclidean norm of $\zeta = r_1 + r_2\mathbf{j}$ is $\sqrt{|r_1|^2 + |r_2|^2}$. -/
theorem norm_reducedBiquat_eq_sqrt_complex (ζ : ReducedBiquat) :
    ‖ζ‖ = √(‖cFst ζ‖ ^ 2 + ‖cSnd ζ‖ ^ 2) := by
  rw [← norm_sq_reducedBiquat_complex, Real.sqrt_sq (norm_nonneg ζ)]

/-- The Euclidean norm of $\zeta = p_0 + p_1\mathbf{i} + p_2\mathbf{j} + p_3\mathbf{k}$ is
$\sqrt{p_0^2 + p_1^2 + p_2^2 + p_3^2}$. -/
theorem norm_reducedBiquat_eq_sqrt_coords (ζ : ReducedBiquat) :
    ‖ζ‖ = √(coord0 ζ ^ 2 + coord1 ζ ^ 2 + coord2 ζ ^ 2 + coord3 ζ ^ 2) := by
  rw [← norm_sq_reducedBiquat, Real.sqrt_sq (norm_nonneg ζ)]

@[simp] theorem norm_algebraMap_complex (c : ℂ) : ‖algebraMap ℂ ReducedBiquat c‖ = ‖c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg c)).mp ?_
  rw [norm_sq_reducedBiquat_complex, cFst_algebraMap, cSnd_algebraMap, norm_zero, sq (0 : ℝ),
    mul_zero, add_zero]

private lemma norm_algebraMap_real (r : ℝ) : ‖algebraMap ℂ ReducedBiquat (r : ℂ)‖ = ‖r‖ := by
  rw [norm_algebraMap_complex, Complex.norm_real]

/-- Entrywise formula for the Frobenius norm of an $m \times n$ reduced biquaternion matrix:
$\|M\|_F = \sqrt{\sum_i \sum_j \|M_{ij}\|^2}$. -/
theorem frobenius_norm_reducedBiquat_eq_sqrt {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    ‖M‖ = √(∑ i, ∑ j, ‖M i j‖ ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp only [Real.rpow_two]

/-- Squared Frobenius norm of an $m \times n$ reduced biquaternion matrix:
$\|M\|_F^2 = \sum_i \sum_j \|M_{ij}\|^2$. -/
theorem frobenius_norm_sq_reducedBiquat {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [frobenius_norm_reducedBiquat_eq_sqrt,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma frobenius_norm_sq_eq_sum {α ι κ : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup α] (A : Matrix ι κ α) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp only [Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma frobenius_norm_unitary_mul_local {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] [Fintype κ] {U : Matrix ι ι 𝕜} (hU : U ∈ Matrix.unitaryGroup ι 𝕜)
    (A : Matrix ι κ 𝕜) : ‖U * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜),
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hU' : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU', Matrix.one_mul]

/-! ### 3. Matrix Component Extractors, Embeddings, and Block Builders -/

/-- Extracts the $p_0$-component real matrix $M_0$ of a reduced biquaternion matrix $M$. -/
def matCoord0 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) : Matrix (Fin m) (Fin n) ℝ :=
  M.map coord0

/-- Extracts the $p_1$-component real matrix $M_1$ of a reduced biquaternion matrix $M$. -/
def matCoord1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) : Matrix (Fin m) (Fin n) ℝ :=
  M.map coord1

/-- Extracts the $p_2$-component real matrix $M_2$ of a reduced biquaternion matrix $M$. -/
def matCoord2 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) : Matrix (Fin m) (Fin n) ℝ :=
  M.map coord2

/-- Extracts the $p_3$-component real matrix $M_3$ of a reduced biquaternion matrix $M$. -/
def matCoord3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) : Matrix (Fin m) (Fin n) ℝ :=
  M.map coord3

/-- Extracts the first complex component matrix $N_1$ of $M = N_1 + N_2\mathbf{j}$. -/
def matCFst {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) : Matrix (Fin m) (Fin n) ℂ :=
  M.map cFst

/-- Extracts the second complex component matrix $N_2$ of $M = N_1 + N_2\mathbf{j}$. -/
def matCSnd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) : Matrix (Fin m) (Fin n) ℂ :=
  M.map cSnd

@[simp, grind =] lemma matCoord0_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat)
    (i : Fin m) (j : Fin n) : matCoord0 M i j = coord0 (M i j) := rfl
@[simp, grind =] lemma matCoord1_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat)
    (i : Fin m) (j : Fin n) : matCoord1 M i j = coord1 (M i j) := rfl
@[simp, grind =] lemma matCoord2_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat)
    (i : Fin m) (j : Fin n) : matCoord2 M i j = coord2 (M i j) := rfl
@[simp, grind =] lemma matCoord3_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat)
    (i : Fin m) (j : Fin n) : matCoord3 M i j = coord3 (M i j) := rfl
@[simp, grind =] lemma matCFst_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat)
    (i : Fin m) (j : Fin n) : matCFst M i j = cFst (M i j) := rfl
@[simp, grind =] lemma matCSnd_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat)
    (i : Fin m) (j : Fin n) : matCSnd M i j = cSnd (M i j) := rfl

/-- Canonical embedding of a real matrix $X \in \mathbb{R}^{m \times n}$ into
$\mathbb{Q}_{\mathbb{R}}^{m \times n}$. -/
def ofRealMat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ReducedBiquat :=
  X.map (fun r : ℝ ↦ algebraMap ℂ ReducedBiquat (r : ℂ))

/-- Canonical embedding of a complex matrix $X \in \mathbb{C}^{m \times n}$ into
$\mathbb{Q}_{\mathbb{R}}^{m \times n}$. -/
def ofComplexMat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ReducedBiquat :=
  X.map (algebraMap ℂ ReducedBiquat)

lemma ofRealMat_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ofRealMat X = X.map (fun r : ℝ ↦ algebraMap ℂ ReducedBiquat (r : ℂ)) := rfl
lemma ofComplexMat_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ofComplexMat X = X.map (algebraMap ℂ ReducedBiquat) := rfl

@[simp, grind =] lemma ofRealMat_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (j : Fin n) : ofRealMat X i j = algebraMap ℂ ReducedBiquat (X i j : ℂ) := rfl
@[simp, grind =] lemma ofComplexMat_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (i : Fin m)
    (j : Fin n) : ofComplexMat X i j = algebraMap ℂ ReducedBiquat (X i j) := rfl

@[simp] theorem ofRealMat_zero {m n : ℕ} : ofRealMat (0 : Matrix (Fin m) (Fin n) ℝ) = 0 :=
  Matrix.ext fun _ _ ↦ by simp
@[simp] theorem ofComplexMat_zero {m n : ℕ} : ofComplexMat (0 : Matrix (Fin m) (Fin n) ℂ) = 0 :=
  Matrix.ext fun _ _ ↦ by simp
@[simp] theorem ofRealMat_one {n : ℕ} : ofRealMat (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]
@[simp] theorem ofComplexMat_one {n : ℕ} : ofComplexMat (1 : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]
@[simp] theorem ofRealMat_add {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) :
    ofRealMat (X + Y) = ofRealMat X + ofRealMat Y := Matrix.ext fun _ _ ↦ by simp
@[simp] theorem ofComplexMat_add {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) :
    ofComplexMat (X + Y) = ofComplexMat X + ofComplexMat Y := Matrix.ext fun _ _ ↦ by simp
@[simp] theorem ofRealMat_sub {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) :
    ofRealMat (X - Y) = ofRealMat X - ofRealMat Y := Matrix.ext fun _ _ ↦ by simp
@[simp] theorem ofComplexMat_sub {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) :
    ofComplexMat (X - Y) = ofComplexMat X - ofComplexMat Y := Matrix.ext fun _ _ ↦ by simp
@[simp] theorem ofRealMat_neg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ofRealMat (-X) = -ofRealMat X := Matrix.ext fun _ _ ↦ by simp
@[simp] theorem ofComplexMat_neg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ofComplexMat (-X) = -ofComplexMat X := Matrix.ext fun _ _ ↦ by simp
@[simp] theorem ofRealMat_smul {m n : ℕ} (r : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    ofRealMat (r • X) = r • ofRealMat X := Matrix.ext fun _ _ ↦ by ext <;> simp
@[simp] theorem ofComplexMat_smul {m n : ℕ} (c : ℂ) (X : Matrix (Fin m) (Fin n) ℂ) :
    ofComplexMat (c • X) = c • ofComplexMat X :=
  Matrix.ext fun _ _ ↦ by apply ext_complex <;> simp

@[simp] theorem ofRealMat_mul {m n d : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin d) ℝ) : ofRealMat (X * Y) = ofRealMat X * ofRealMat Y := by
  have hhom : ofRealMat (m := m) (n := d) (X * Y) =
      (X * Y).map ((algebraMap ℂ ReducedBiquat).comp Complex.ofRealHom) := rfl
  rw [hhom, Matrix.map_mul]; rfl

@[simp] theorem ofComplexMat_mul {m n d : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (Y : Matrix (Fin n) (Fin d) ℂ) : ofComplexMat (X * Y) = ofComplexMat X * ofComplexMat Y :=
  Matrix.map_mul

/-- The real matrix embedding `ofRealMat` is injective. -/
theorem ofRealMat_injective {m n : ℕ} : Function.Injective (ofRealMat (m := m) (n := n)) := by
  intro X Y h; ext i j; simpa [ofRealMat_apply, coord0] using congrArg (fun M ↦ coord0 (M i j)) h

@[simp] theorem ofRealMat_inj {m n : ℕ} {X Y : Matrix (Fin m) (Fin n) ℝ} :
    ofRealMat X = ofRealMat Y ↔ X = Y := ofRealMat_injective.eq_iff

/-- The complex matrix embedding `ofComplexMat` is injective. -/
theorem ofComplexMat_injective {m n : ℕ} :
    Function.Injective (ofComplexMat (m := m) (n := n)) := by
  intro X Y h; ext i j; simpa [ofComplexMat_apply] using congrArg (fun M ↦ cFst (M i j)) h

@[simp] theorem ofComplexMat_inj {m n : ℕ} {X Y : Matrix (Fin m) (Fin n) ℂ} :
    ofComplexMat X = ofComplexMat Y ↔ X = Y := ofComplexMat_injective.eq_iff

/-- `ofRealMat` preserves the Frobenius norm. -/
@[simp] theorem norm_ofRealMat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ‖ofRealMat X‖ = ‖X‖ :=
  Matrix.frobenius_norm_map_eq X _ norm_algebraMap_real

/-- `ofComplexMat` preserves the Frobenius norm. -/
@[simp] theorem norm_ofComplexMat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖ofComplexMat X‖ = ‖X‖ := Matrix.frobenius_norm_map_eq X _ norm_algebraMap_complex

/-- Horizontal concatenation $[P, Q] \in \alpha^{m \times (n + d)}$ via `finSumFinEquiv`. -/
def hCat {m n d : ℕ} {α : Type*} (P : Matrix (Fin m) (Fin n) α) (Q : Matrix (Fin m) (Fin d) α) :
    Matrix (Fin m) (Fin (n + d)) α :=
  (Matrix.fromCols P Q).submatrix id finSumFinEquiv.symm

/-- Four-block horizontal concatenation $[P, Q, R, S] \in \alpha^{m \times (n + d + p + q)}$. -/
def hCat4 {m n d p q : ℕ} {α : Type*} (P : Matrix (Fin m) (Fin n) α)
    (Q : Matrix (Fin m) (Fin d) α) (R : Matrix (Fin m) (Fin p) α)
    (S : Matrix (Fin m) (Fin q) α) : Matrix (Fin m) (Fin (n + d + p + q)) α :=
  hCat (hCat (hCat P Q) R) S

/-- Equal-width four-column block matrix $[B_0, B_1, B_2, B_3] \in \alpha^{r \times 4n}$. -/
def blockCols4 {r n : ℕ} {α : Type*} (B₀ B₁ B₂ B₃ : Matrix (Fin r) (Fin n) α) :
    Matrix (Fin r) (Fin (4 * n)) α :=
  Matrix.of fun i j ↦ ![B₀, B₁, B₂, B₃] (finProdFinEquiv.symm j).1 i (finProdFinEquiv.symm j).2

/-- Equal-width two-column block matrix $[B_0, B_1] \in \alpha^{r \times 2n}$. -/
def blockCols2 {r n : ℕ} {α : Type*} (B₀ B₁ : Matrix (Fin r) (Fin n) α) :
    Matrix (Fin r) (Fin (2 * n)) α :=
  Matrix.of fun i j ↦ ![B₀, B₁] (finProdFinEquiv.symm j).1 i (finProdFinEquiv.symm j).2

/-- Four-fold block-diagonal lift $\mathrm{diag}(X, X, X, X) \in \alpha^{4m \times 4n}$. -/
def blockDiag4 {m n : ℕ} {α : Type*} [Zero α] (X : Matrix (Fin m) (Fin n) α) :
    Matrix (Fin (4 * m)) (Fin (4 * n)) α :=
  Matrix.of fun i j ↦
    if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
      X (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    else 0

/-- Two-fold block-diagonal lift $\mathrm{diag}(X, X) \in \alpha^{2m \times 2n}$. -/
def blockDiag2 {m n : ℕ} {α : Type*} [Zero α] (X : Matrix (Fin m) (Fin n) α) :
    Matrix (Fin (2 * m)) (Fin (2 * n)) α :=
  Matrix.of fun i j ↦
    if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
      X (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    else 0

@[simp, grind =] lemma blockCols4_apply_finProdFinEquiv {r n : ℕ} {α : Type*}
    (B₀ B₁ B₂ B₃ : Matrix (Fin r) (Fin n) α) (i : Fin r) (b : Fin 4) (j : Fin n) :
    blockCols4 B₀ B₁ B₂ B₃ i (finProdFinEquiv (b, j)) = ![B₀, B₁, B₂, B₃] b i j := by
  unfold blockCols4; rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply]

@[simp, grind =] lemma blockCols2_apply_finProdFinEquiv {r n : ℕ} {α : Type*}
    (B₀ B₁ : Matrix (Fin r) (Fin n) α) (i : Fin r) (b : Fin 2) (j : Fin n) :
    blockCols2 B₀ B₁ i (finProdFinEquiv (b, j)) = ![B₀, B₁] b i j := by
  unfold blockCols2; rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply]

@[simp, grind =] lemma blockDiag4_apply_finProdFinEquiv {m n : ℕ} {α : Type*} [Zero α]
    (X : Matrix (Fin m) (Fin n) α) (a b : Fin 4) (i : Fin m) (j : Fin n) :
    blockDiag4 X (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      if a = b then X i j else 0 := by
  unfold blockDiag4
  rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

@[simp, grind =] lemma blockDiag2_apply_finProdFinEquiv {m n : ℕ} {α : Type*} [Zero α]
    (X : Matrix (Fin m) (Fin n) α) (a b : Fin 2) (i : Fin m) (j : Fin n) :
    blockDiag2 X (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      if a = b then X i j else 0 := by
  unfold blockDiag2
  rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

/-- Squared Frobenius norm of `hCat P Q` equals `‖P‖ ^ 2 + ‖Q‖ ^ 2`. -/
theorem frobenius_norm_sq_hCat {m n d : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (P : Matrix (Fin m) (Fin n) α) (Q : Matrix (Fin m) (Fin d) α) :
    ‖hCat P Q‖ ^ 2 = ‖P‖ ^ 2 + ‖Q‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp finSumFinEquiv]; simp [hCat, Fintype.sum_sum_type]

/-- Squared Frobenius norm of `hCat4 P Q R S` is the sum of the four squared Frobenius norms. -/
theorem frobenius_norm_sq_hCat4 {m n d p q : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (P : Matrix (Fin m) (Fin n) α) (Q : Matrix (Fin m) (Fin d) α)
    (R : Matrix (Fin m) (Fin p) α) (S : Matrix (Fin m) (Fin q) α) :
    ‖hCat4 P Q R S‖ ^ 2 = ‖P‖ ^ 2 + ‖Q‖ ^ 2 + ‖R‖ ^ 2 + ‖S‖ ^ 2 := by
  rw [hCat4, frobenius_norm_sq_hCat, frobenius_norm_sq_hCat, frobenius_norm_sq_hCat]

/-- Squared Frobenius norm of `blockCols4 B₀ B₁ B₂ B₃` is the sum of the four block squared
norms. -/
theorem frobenius_norm_sq_blockCols4 {r n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (B₀ B₁ B₂ B₃ : Matrix (Fin r) (Fin n) α) :
    ‖blockCols4 B₀ B₁ B₂ B₃‖ ^ 2 = ‖B₀‖ ^ 2 + ‖B₁‖ ^ 2 + ‖B₂‖ ^ 2 + ‖B₃‖ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_sum]
  have hrow (i : Fin r) :
      ∑ j : Fin (4 * n), ‖blockCols4 B₀ B₁ B₂ B₃ i j‖ ^ 2 =
        (∑ j, ‖B₀ i j‖ ^ 2) + (∑ j, ‖B₁ i j‖ ^ 2) + (∑ j, ‖B₂ i j‖ ^ 2) +
          (∑ j, ‖B₃ i j‖ ^ 2) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp [Fin.sum_univ_four, add_assoc]
  simp_rw [hrow, Finset.sum_add_distrib]

/-- Squared Frobenius norm of `blockCols2 B₀ B₁` is the sum of the two block squared norms. -/
theorem frobenius_norm_sq_blockCols2 {r n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (B₀ B₁ : Matrix (Fin r) (Fin n) α) :
    ‖blockCols2 B₀ B₁‖ ^ 2 = ‖B₀‖ ^ 2 + ‖B₁‖ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_sum]
  have hrow (i : Fin r) :
      ∑ j : Fin (2 * n), ‖blockCols2 B₀ B₁ i j‖ ^ 2 =
        (∑ j, ‖B₀ i j‖ ^ 2) + (∑ j, ‖B₁ i j‖ ^ 2) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]; simp [Fin.sum_univ_two]
  simp_rw [hrow, Finset.sum_add_distrib]

/-- Equal-width `blockCols4` and `hCat4` have identical Frobenius norms. -/
theorem norm_blockCols4_eq_norm_hCat4 {r n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (B₀ B₁ B₂ B₃ : Matrix (Fin r) (Fin n) α) :
    ‖blockCols4 B₀ B₁ B₂ B₃‖ = ‖hCat4 B₀ B₁ B₂ B₃‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_blockCols4, frobenius_norm_sq_hCat4]

/-- Equal-width `blockCols2` and `hCat` have identical Frobenius norms. -/
theorem norm_blockCols2_eq_norm_hCat {r n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (B₀ B₁ : Matrix (Fin r) (Fin n) α) :
    ‖blockCols2 B₀ B₁‖ = ‖hCat B₀ B₁‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_blockCols2, frobenius_norm_sq_hCat]

/-- Right-multiplying `blockCols4` by `blockDiag4 X` multiplies each column block by `X`. -/
theorem blockCols4_mul_blockDiag4 {r n d : ℕ} {α : Type*} [Semiring α]
    (B₀ B₁ B₂ B₃ : Matrix (Fin r) (Fin n) α) (X : Matrix (Fin n) (Fin d) α) :
    blockCols4 B₀ B₁ B₂ B₃ * blockDiag4 X =
      blockCols4 (B₀ * X) (B₁ * X) (B₂ * X) (B₃ * X) := by
  ext i j; obtain ⟨⟨b, j'⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    blockCols4_apply_finProdFinEquiv]
  simp only [blockCols4_apply_finProdFinEquiv, blockDiag4_apply_finProdFinEquiv, mul_ite, mul_zero]
  rw [Finset.sum_eq_single b]
  · fin_cases b <;> simp [Matrix.mul_apply]
  · intro a _ hab; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hab]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Right-multiplying `blockCols2` by `blockDiag2 X` multiplies each column block by `X`. -/
theorem blockCols2_mul_blockDiag2 {r n d : ℕ} {α : Type*} [Semiring α]
    (B₀ B₁ : Matrix (Fin r) (Fin n) α) (X : Matrix (Fin n) (Fin d) α) :
    blockCols2 B₀ B₁ * blockDiag2 X = blockCols2 (B₀ * X) (B₁ * X) := by
  ext i j; obtain ⟨⟨b, j'⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    blockCols2_apply_finProdFinEquiv]
  simp only [blockCols2_apply_finProdFinEquiv, blockDiag2_apply_finProdFinEquiv, mul_ite, mul_zero]
  rw [Finset.sum_eq_single b]
  · fin_cases b <;> simp [Matrix.mul_apply]
  · intro a _ hab; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hab]
  · intro hb; exact absurd (Finset.mem_univ b) hb

@[simp] theorem blockCols4_sub {r n : ℕ} {α : Type*} [Sub α]
    (A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : Matrix (Fin r) (Fin n) α) :
    blockCols4 A₀ A₁ A₂ A₃ - blockCols4 B₀ B₁ B₂ B₃ =
      blockCols4 (A₀ - B₀) (A₁ - B₁) (A₂ - B₂) (A₃ - B₃) := by
  ext i j; obtain ⟨⟨b, _⟩, rfl⟩ := finProdFinEquiv.surjective j; fin_cases b <;> simp

@[simp] theorem blockCols2_sub {r n : ℕ} {α : Type*} [Sub α]
    (A₀ A₁ B₀ B₁ : Matrix (Fin r) (Fin n) α) :
    blockCols2 A₀ A₁ - blockCols2 B₀ B₁ = blockCols2 (A₀ - B₀) (A₁ - B₁) := by
  ext i j; obtain ⟨⟨b, _⟩, rfl⟩ := finProdFinEquiv.surjective j; fin_cases b <;> simp

/-! ### 4. Real Matrix Representation, Orthogonal Block Generators, and Lemma 2.1 -/

/-- Entry $(a, b) \in \mathrm{Fin}\,4 \times \mathrm{Fin}\,4$ of the $4 \times 4$ real matrix
representation of a single reduced biquaternion $\zeta$. -/
def realRepEntry (ζ : ReducedBiquat) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => coord0 ζ | 0, 1 => -coord1 ζ | 0, 2 => coord2 ζ | 0, 3 => -coord3 ζ
  | 1, 0 => coord1 ζ | 1, 1 => coord0 ζ | 1, 2 => coord3 ζ | 1, 3 => coord2 ζ
  | 2, 0 => coord2 ζ | 2, 1 => -coord3 ζ | 2, 2 => coord0 ζ | 2, 3 => -coord1 ζ
  | 3, 0 => coord3 ζ | 3, 1 => coord2 ζ | 3, 2 => coord1 ζ | 3, 3 => coord0 ζ

/-- The $4m \times 4n$ real matrix representation $M^R$ of
$M = M_0 + M_1\mathbf{i} + M_2\mathbf{j} + M_3\mathbf{k} \in \mathbb{Q}_{\mathbb{R}}^{m \times n}$,
indexed via `finProdFinEquiv : Fin 4 × Fin m ≃ Fin (4 * m)`. -/
def realRep {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    Matrix (Fin (4 * m)) (Fin (4 * n)) ℝ :=
  Matrix.of fun i j ↦
    realRepEntry (M (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)
      (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1

/-- The first block column $M_c^R = [M_0^T, M_1^T, M_2^T, M_3^T]^T \in \mathbb{R}^{4m \times n}$ of
the real matrix representation $M^R$. -/
def realColRep {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    Matrix (Fin (4 * m)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ![coord0 (M (finProdFinEquiv.symm i).2 j), coord1 (M (finProdFinEquiv.symm i).2 j),
      coord2 (M (finProdFinEquiv.symm i).2 j), coord3 (M (finProdFinEquiv.symm i).2 j)]
      (finProdFinEquiv.symm i).1

/-- Scalar $4 \times 4$ block pattern of the orthogonal generator $Q_m$. -/
def symmQCoef : Fin 4 → Fin 4 → ℝ
  | 0, 1 => -1 | 1, 0 => 1 | 2, 3 => -1 | 3, 2 => 1 | _, _ => 0

/-- Scalar $4 \times 4$ block pattern of the orthogonal generator $R_m$. -/
def symmRCoef : Fin 4 → Fin 4 → ℝ
  | 0, 2 => 1 | 1, 3 => 1 | 2, 0 => 1 | 3, 1 => 1 | _, _ => 0

/-- Scalar $4 \times 4$ block pattern of the orthogonal generator $S_m$. -/
def symmSCoef : Fin 4 → Fin 4 → ℝ
  | 0, 3 => -1 | 1, 2 => 1 | 2, 1 => -1 | 3, 0 => 1 | _, _ => 0

/-- Orthogonal block-signed permutation matrix $Q_m \in \mathbb{R}^{4m \times 4m}$ generating the
second block column $Q_m M_c^R$ of $M^R$. -/
def symmQ (m : ℕ) : Matrix (Fin (4 * m)) (Fin (4 * m)) ℝ :=
  Matrix.of fun i j ↦
    if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 then
      symmQCoef (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 else 0

/-- Orthogonal block-permutation matrix $R_m \in \mathbb{R}^{4m \times 4m}$ generating the third
block column $R_m M_c^R$ of $M^R$. -/
def symmR (m : ℕ) : Matrix (Fin (4 * m)) (Fin (4 * m)) ℝ :=
  Matrix.of fun i j ↦
    if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 then
      symmRCoef (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 else 0

/-- Orthogonal block-signed permutation matrix $S_m \in \mathbb{R}^{4m \times 4m}$ generating the
fourth block column $S_m M_c^R$ of $M^R$. -/
def symmS (m : ℕ) : Matrix (Fin (4 * m)) (Fin (4 * m)) ℝ :=
  Matrix.of fun i j ↦
    if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 then
      symmSCoef (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 else 0

@[simp, grind =] lemma realRep_apply_finProdFinEquiv {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ReducedBiquat) (a b : Fin 4) (i : Fin m) (j : Fin n) :
    realRep M (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) = realRepEntry (M i j) a b := by
  unfold realRep
  rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

@[simp, grind =] lemma realColRep_apply_finProdFinEquiv {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ReducedBiquat) (a : Fin 4) (i : Fin m) (j : Fin n) :
    realColRep M (finProdFinEquiv (a, i)) j =
      ![coord0 (M i j), coord1 (M i j), coord2 (M i j), coord3 (M i j)] a := by
  unfold realColRep; rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply]

@[simp, grind =] lemma symmQ_apply_finProdFinEquiv (m : ℕ) (a b : Fin 4) (i j : Fin m) :
    symmQ m (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      if i = j then symmQCoef a b else 0 := by
  unfold symmQ
  rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

@[simp, grind =] lemma symmR_apply_finProdFinEquiv (m : ℕ) (a b : Fin 4) (i j : Fin m) :
    symmR m (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      if i = j then symmRCoef a b else 0 := by
  unfold symmR
  rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

@[simp, grind =] lemma symmS_apply_finProdFinEquiv (m : ℕ) (a b : Fin 4) (i j : Fin m) :
    symmS m (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      if i = j then symmSCoef a b else 0 := by
  unfold symmS
  rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

private lemma liftCoef_orthogonal {m : ℕ} {C : Fin 4 → Fin 4 → ℝ}
    (hC : ∀ a b : Fin 4, ∑ c : Fin 4, C a c * C b c = if a = b then 1 else 0)
    (A : Matrix (Fin (4 * m)) (Fin (4 * m)) ℝ)
    (hA : ∀ a b : Fin 4, ∀ i j : Fin m,
      A (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) = if i = j then C a b else 0) :
    A ∈ Matrix.orthogonalGroup (Fin (4 * m)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext r s
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hsum : ∑ c : Fin 4, ∑ k : Fin m,
        A (finProdFinEquiv (a, i)) (finProdFinEquiv (c, k)) *
          Aᵀ (finProdFinEquiv (c, k)) (finProdFinEquiv (b, j)) =
      ∑ c : Fin 4, if i = j then C a c * C b c else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [Matrix.transpose_apply, hA]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans (by simp [hij])
      by_cases hik : i = k
      · subst hik; have hji : j ≠ i := Ne.symm hij; simp [hji]
      · simp [hik]
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, hC a b, Matrix.one_apply, finProdFinEquiv.injective.eq_iff,
      Prod.mk.injEq, and_true]
  · simp only [hij, ↓reduceIte, Finset.sum_const_zero, Matrix.one_apply,
      finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, and_false]

/-- The matrix $Q_m$ is orthogonal: $Q_m \in O(4m)$. -/
theorem symmQ_mem_orthogonalGroup (m : ℕ) : symmQ m ∈ Matrix.orthogonalGroup (Fin (4 * m)) ℝ := by
  refine liftCoef_orthogonal (fun a b ↦ ?_) (symmQ m) (symmQ_apply_finProdFinEquiv m)
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four, symmQCoef]

/-- The matrix $R_m$ is orthogonal: $R_m \in O(4m)$. -/
theorem symmR_mem_orthogonalGroup (m : ℕ) : symmR m ∈ Matrix.orthogonalGroup (Fin (4 * m)) ℝ := by
  refine liftCoef_orthogonal (fun a b ↦ ?_) (symmR m) (symmR_apply_finProdFinEquiv m)
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four, symmRCoef]

/-- The matrix $S_m$ is orthogonal: $S_m \in O(4m)$. -/
theorem symmS_mem_orthogonalGroup (m : ℕ) : symmS m ∈ Matrix.orthogonalGroup (Fin (4 * m)) ℝ := by
  refine liftCoef_orthogonal (fun a b ↦ ?_) (symmS m) (symmS_apply_finProdFinEquiv m)
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four, symmSCoef]

/-- Left-multiplication by $Q_m$ preserves the Frobenius norm of any $4m \times n$ real matrix. -/
@[simp] theorem frobenius_norm_symmQ_mul {m n : ℕ} (X : Matrix (Fin (4 * m)) (Fin n) ℝ) :
    ‖symmQ m * X‖ = ‖X‖ := frobenius_norm_unitary_mul_local (symmQ_mem_orthogonalGroup m) X

/-- Left-multiplication by $R_m$ preserves the Frobenius norm of any $4m \times n$ real matrix. -/
@[simp] theorem frobenius_norm_symmR_mul {m n : ℕ} (X : Matrix (Fin (4 * m)) (Fin n) ℝ) :
    ‖symmR m * X‖ = ‖X‖ := frobenius_norm_unitary_mul_local (symmR_mem_orthogonalGroup m) X

/-- Left-multiplication by $S_m$ preserves the Frobenius norm of any $4m \times n$ real matrix. -/
@[simp] theorem frobenius_norm_symmS_mul {m n : ℕ} (X : Matrix (Fin (4 * m)) (Fin n) ℝ) :
    ‖symmS m * X‖ = ‖X‖ := frobenius_norm_unitary_mul_local (symmS_mem_orthogonalGroup m) X

private lemma mul_realColRep_apply {m n : ℕ} {C : Fin 4 → Fin 4 → ℝ}
    (A : Matrix (Fin (4 * m)) (Fin (4 * m)) ℝ)
    (hA : ∀ a b : Fin 4, ∀ i j : Fin m,
      A (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) = if i = j then C a b else 0)
    (M : Matrix (Fin m) (Fin n) ReducedBiquat) (a : Fin 4) (i : Fin m) (j : Fin n) :
    (A * realColRep M) (finProdFinEquiv (a, i)) j =
      ∑ c : Fin 4, C a c *
        ![coord0 (M i j), coord1 (M i j), coord2 (M i j), coord3 (M i j)] c := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [hA]
  · intro k _ hki; simp [hA, hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Block-column decomposition $M^R = [M_c^R, Q_m M_c^R, R_m M_c^R, S_m M_c^R]$. -/
theorem realRep_eq_blockCols4 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    realRep M =
      blockCols4 (realColRep M) (symmQ m * realColRep M)
        (symmR m * realColRep M) (symmS m * realColRep M) := by
  ext r s
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [realRep_apply_finProdFinEquiv, blockCols4_apply_finProdFinEquiv]
  fin_cases b
  · fin_cases a <;> simp [realRepEntry]
  · change realRepEntry (M i j) a 1 = (symmQ m * realColRep M) (finProdFinEquiv (a, i)) j
    rw [mul_realColRep_apply (symmQ m) (symmQ_apply_finProdFinEquiv m)]
    fin_cases a <;> simp [Fin.sum_univ_four, symmQCoef, realRepEntry]
  · change realRepEntry (M i j) a 2 = (symmR m * realColRep M) (finProdFinEquiv (a, i)) j
    rw [mul_realColRep_apply (symmR m) (symmR_apply_finProdFinEquiv m)]
    fin_cases a <;> simp [Fin.sum_univ_four, symmRCoef, realRepEntry]
  · change realRepEntry (M i j) a 3 = (symmS m * realColRep M) (finProdFinEquiv (a, i)) j
    rw [mul_realColRep_apply (symmS m) (symmS_apply_finProdFinEquiv m)]
    fin_cases a <;> simp [Fin.sum_univ_four, symmSCoef, realRepEntry]

/-- If four real matrices $P, Q, R, S$ with $m$ rows have equal Frobenius norms, then
$\|P\|_F = \frac{1}{2}\|[P, Q, R, S]\|_F$. -/
theorem frobenius_eq_half_hCat4 {m n d p q : ℕ} (P : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin d) ℝ) (R : Matrix (Fin m) (Fin p) ℝ)
    (S : Matrix (Fin m) (Fin q) ℝ) (hPQ : ‖P‖ = ‖Q‖) (hQR : ‖Q‖ = ‖R‖) (hRS : ‖R‖ = ‖S‖) :
    ‖P‖ = (1 / 2 : ℝ) * ‖hCat4 P Q R S‖ := by
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖hCat4 P Q R S‖ := by positivity
  refine (sq_eq_sq₀ (norm_nonneg P) hnonneg).mp ?_
  rw [mul_pow, frobenius_norm_sq_hCat4, ← hRS, ← hQR, ← hPQ]; ring

/-- Equal-width `blockCols4` version of the equal-norm four-block Frobenius identity. -/
theorem frobenius_eq_half_blockCols4 {r n : ℕ} (B₀ B₁ B₂ B₃ : Matrix (Fin r) (Fin n) ℝ)
    (h01 : ‖B₀‖ = ‖B₁‖) (h12 : ‖B₁‖ = ‖B₂‖) (h23 : ‖B₂‖ = ‖B₃‖) :
    ‖B₀‖ = (1 / 2 : ℝ) * ‖blockCols4 B₀ B₁ B₂ B₃‖ := by
  rw [norm_blockCols4_eq_norm_hCat4]; exact frobenius_eq_half_hCat4 B₀ B₁ B₂ B₃ h01 h12 h23

/-- The Frobenius norm of $M \in \mathbb{Q}_{\mathbb{R}}^{m \times n}$ equals $\|M_c^R\|_F$. -/
theorem frobenius_eq_realColRep {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    ‖M‖ = ‖realColRep M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_reducedBiquat, frobenius_norm_sq_eq_sum,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [realColRep_apply_finProdFinEquiv, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs, norm_sq_reducedBiquat, Finset.sum_add_distrib]

/-- The Frobenius norm of $M \in \mathbb{Q}_{\mathbb{R}}^{m \times n}$ equals
$\frac{1}{2}\|M^R\|_F$. -/
theorem frobenius_eq_half_realRep {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    ‖M‖ = (1 / 2 : ℝ) * ‖realRep M‖ := by
  rw [frobenius_eq_realColRep, realRep_eq_blockCols4]
  refine frobenius_eq_half_blockCols4 _ _ _ _ ?_ ?_ ?_
  · rw [frobenius_norm_symmQ_mul]
  · rw [frobenius_norm_symmQ_mul, frobenius_norm_symmR_mul]
  · rw [frobenius_norm_symmR_mul, frobenius_norm_symmS_mul]

/-- Equivalence of Frobenius norms between `realRep M` and its `hCat4` block-column form. -/
theorem norm_realRep_eq_norm_hCat4 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    ‖realRep M‖ =
      ‖hCat4 (realColRep M) (symmQ m * realColRep M)
        (symmR m * realColRep M) (symmS m * realColRep M)‖ := by
  rw [realRep_eq_blockCols4, norm_blockCols4_eq_norm_hCat4]

/-! ### 5. Complex Matrix Representation, Unitary Block Generator, and Lemma 2.2 -/

/-- Entry $(a, b) \in \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ of the $2 \times 2$ complex matrix
representation of a single reduced biquaternion $\zeta$. -/
def complexRepEntry (ζ : ReducedBiquat) : Fin 2 → Fin 2 → ℂ
  | 0, 0 => cFst ζ | 0, 1 => cSnd ζ | 1, 0 => cSnd ζ | 1, 1 => cFst ζ

/-- The $2m \times 2n$ complex matrix representation $M^C = \begin{bmatrix} N_1 & N_2 \\ N_2 & N_1
\end{bmatrix}$ of $M = N_1 + N_2\mathbf{j} \in \mathbb{Q}_{\mathbb{R}}^{m \times n}$. -/
def complexRep {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    Matrix (Fin (2 * m)) (Fin (2 * n)) ℂ :=
  Matrix.of fun i j ↦
    complexRepEntry (M (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)
      (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1

/-- The first block column $M_c^C = [N_1^T, N_2^T]^T \in \mathbb{C}^{2m \times n}$ of $M^C$. -/
def complexColRep {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    Matrix (Fin (2 * m)) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    ![cFst (M (finProdFinEquiv.symm i).2 j), cSnd (M (finProdFinEquiv.symm i).2 j)]
      (finProdFinEquiv.symm i).1

/-- Scalar $2 \times 2$ block pattern of the unitary swap generator $P_m$. -/
def symmPCoef : Fin 2 → Fin 2 → ℂ | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0

/-- Unitary block-swap matrix $P_m = \begin{bmatrix} 0 & I_m \\ I_m & 0 \end{bmatrix} \in
\mathbb{C}^{2m \times 2m}$ generating the second block column $P_m M_c^C$ of $M^C$. -/
def symmP (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun i j ↦
    if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 then
      symmPCoef (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 else 0

@[simp, grind =] lemma complexRep_apply_finProdFinEquiv {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ReducedBiquat) (a b : Fin 2) (i : Fin m) (j : Fin n) :
    complexRep M (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      complexRepEntry (M i j) a b := by
  unfold complexRep
  rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

@[simp, grind =] lemma complexColRep_apply_finProdFinEquiv {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ReducedBiquat) (a : Fin 2) (i : Fin m) (j : Fin n) :
    complexColRep M (finProdFinEquiv (a, i)) j = ![cFst (M i j), cSnd (M i j)] a := by
  unfold complexColRep; rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply]

@[simp, grind =] lemma symmP_apply_finProdFinEquiv (m : ℕ) (a b : Fin 2) (i j : Fin m) :
    symmP m (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      if i = j then symmPCoef a b else 0 := by
  unfold symmP
  rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

/-- The block-swap matrix $P_m$ is unitary: $P_m \in U(2m)$. -/
theorem symmP_mem_unitaryGroup (m : ℕ) : symmP m ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext r s
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hsum : ∑ c : Fin 2, ∑ k : Fin m,
        symmP m (finProdFinEquiv (a, i)) (finProdFinEquiv (c, k)) *
          (star (symmP m)) (finProdFinEquiv (c, k)) (finProdFinEquiv (b, j)) =
      ∑ c : Fin 2, if i = j then symmPCoef a c * star (symmPCoef b c) else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, symmP_apply_finProdFinEquiv]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans (by simp [hij])
      by_cases hik : i = k
      · subst hik; have hji : j ≠ i := Ne.symm hij; simp [hji]
      · simp [hik]
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.one_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
      and_true]
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, symmPCoef]
  · simp only [hij, ↓reduceIte, Finset.sum_const_zero, Matrix.one_apply,
      finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, and_false]

/-- Left-multiplication by $P_m$ preserves the Frobenius norm of any $2m \times n$ complex
matrix. -/
@[simp] theorem frobenius_norm_symmP_mul {m n : ℕ} (X : Matrix (Fin (2 * m)) (Fin n) ℂ) :
    ‖symmP m * X‖ = ‖X‖ := frobenius_norm_unitary_mul_local (symmP_mem_unitaryGroup m) X

/-- Block-column decomposition $M^C = [M_c^C, P_m M_c^C]$. -/
theorem complexRep_eq_blockCols2 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    complexRep M = blockCols2 (complexColRep M) (symmP m * complexColRep M) := by
  ext r s
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [complexRep_apply_finProdFinEquiv, blockCols2_apply_finProdFinEquiv]
  fin_cases b
  · fin_cases a <;> simp [complexRepEntry]
  · change complexRepEntry (M i j) a 1 = (symmP m * complexColRep M) (finProdFinEquiv (a, i)) j
    rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hsum : ∑ c : Fin 2, ∑ k : Fin m,
          symmP m (finProdFinEquiv (a, i)) (finProdFinEquiv (c, k)) *
            complexColRep M (finProdFinEquiv (c, k)) j =
        ∑ c : Fin 2, symmPCoef a c * ![cFst (M i j), cSnd (M i j)] c := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]; fin_cases a <;> simp [Fin.sum_univ_two, symmPCoef, complexRepEntry]

/-- If two complex matrices $P \in \mathbb{C}^{m \times n}$ and $Q \in \mathbb{C}^{m \times d}$ have
equal Frobenius norms, then $\|P\|_F = \frac{1}{\sqrt{2}}\|[P, Q]\|_F$. -/
theorem frobenius_eq_inv_sqrt_two_hCat {m n d : ℕ} (P : Matrix (Fin m) (Fin n) ℂ)
    (Q : Matrix (Fin m) (Fin d) ℂ) (hPQ : ‖P‖ = ‖Q‖) :
    ‖P‖ = (1 / √2) * ‖hCat P Q‖ := by
  have hnonneg : 0 ≤ (1 / √2) * ‖hCat P Q‖ := by positivity
  refine (sq_eq_sq₀ (norm_nonneg P) hnonneg).mp ?_
  rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity), frobenius_norm_sq_hCat, ← hPQ]; ring

/-- Equal-width `blockCols2` version of the equal-norm two-block Frobenius identity. -/
theorem frobenius_eq_inv_sqrt_two_blockCols2 {r n : ℕ} (B₀ B₁ : Matrix (Fin r) (Fin n) ℂ)
    (h01 : ‖B₀‖ = ‖B₁‖) : ‖B₀‖ = (1 / √2) * ‖blockCols2 B₀ B₁‖ := by
  rw [norm_blockCols2_eq_norm_hCat]; exact frobenius_eq_inv_sqrt_two_hCat B₀ B₁ h01

/-- The Frobenius norm of $M \in \mathbb{Q}_{\mathbb{R}}^{m \times n}$ equals $\|M_c^C\|_F$. -/
theorem frobenius_eq_complexColRep {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    ‖M‖ = ‖complexColRep M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_reducedBiquat, frobenius_norm_sq_eq_sum,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [complexColRep_apply_finProdFinEquiv, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_sq_reducedBiquat_complex, Finset.sum_add_distrib]

/-- The Frobenius norm of $M \in \mathbb{Q}_{\mathbb{R}}^{m \times n}$ equals
$\frac{1}{\sqrt{2}}\|M^C\|_F$. -/
theorem frobenius_eq_inv_sqrt_two_complexRep {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ReducedBiquat) : ‖M‖ = (1 / √2) * ‖complexRep M‖ := by
  rw [frobenius_eq_complexColRep, complexRep_eq_blockCols2]
  exact frobenius_eq_inv_sqrt_two_blockCols2 _ _ (frobenius_norm_symmP_mul _).symm

/-- Equivalence of Frobenius norms between `complexRep M` and its `hCat` block-column form. -/
theorem norm_complexRep_eq_norm_hCat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ReducedBiquat) :
    ‖complexRep M‖ = ‖hCat (complexColRep M) (symmP m * complexColRep M)‖ := by
  rw [complexRep_eq_blockCols2, norm_blockCols2_eq_norm_hCat]

/-! ### 6. Algebraic Properties of `realRep` and `complexRep` (Lemma 2.3) -/

/-- `realColRep` is injective on $m \times n$ reduced biquaternion matrices. -/
theorem realColRep_injective {m n : ℕ} : Function.Injective (realColRep (m := m) (n := n)) := by
  intro P Q h; refine Matrix.ext fun i j ↦ ?_; ext
  · simpa using congrArg (fun M ↦ M (finProdFinEquiv (0, i)) j) h
  · simpa using congrArg (fun M ↦ M (finProdFinEquiv (1, i)) j) h
  · simpa using congrArg (fun M ↦ M (finProdFinEquiv (2, i)) j) h
  · simpa using congrArg (fun M ↦ M (finProdFinEquiv (3, i)) j) h

@[simp] theorem realColRep_inj {m n : ℕ} {P Q : Matrix (Fin m) (Fin n) ReducedBiquat} :
    realColRep P = realColRep Q ↔ P = Q := realColRep_injective.eq_iff

/-- `complexColRep` is injective on $m \times n$ reduced biquaternion matrices. -/
theorem complexColRep_injective {m n : ℕ} :
    Function.Injective (complexColRep (m := m) (n := n)) := by
  intro P Q h; refine Matrix.ext fun i j ↦ ext_complex ?_ ?_
  · simpa using congrArg (fun M ↦ M (finProdFinEquiv (0, i)) j) h
  · simpa using congrArg (fun M ↦ M (finProdFinEquiv (1, i)) j) h

@[simp] theorem complexColRep_inj {m n : ℕ} {P Q : Matrix (Fin m) (Fin n) ReducedBiquat} :
    complexColRep P = complexColRep Q ↔ P = Q := complexColRep_injective.eq_iff

/-- `realRep` is injective on $m \times n$ reduced biquaternion matrices. -/
theorem realRep_injective {m n : ℕ} : Function.Injective (realRep (m := m) (n := n)) := by
  intro P Q h; refine Matrix.ext fun i j ↦ ?_; ext
  · simpa [realRepEntry] using
      congrArg (fun M ↦ M (finProdFinEquiv (0, i)) (finProdFinEquiv (0, j))) h
  · simpa [realRepEntry] using
      congrArg (fun M ↦ M (finProdFinEquiv (1, i)) (finProdFinEquiv (0, j))) h
  · simpa [realRepEntry] using
      congrArg (fun M ↦ M (finProdFinEquiv (2, i)) (finProdFinEquiv (0, j))) h
  · simpa [realRepEntry] using
      congrArg (fun M ↦ M (finProdFinEquiv (3, i)) (finProdFinEquiv (0, j))) h

@[simp] theorem realRep_inj {m n : ℕ} {P Q : Matrix (Fin m) (Fin n) ReducedBiquat} :
    realRep P = realRep Q ↔ P = Q := realRep_injective.eq_iff

/-- `complexRep` is injective on $m \times n$ reduced biquaternion matrices. -/
theorem complexRep_injective {m n : ℕ} : Function.Injective (complexRep (m := m) (n := n)) := by
  intro P Q h; refine Matrix.ext fun i j ↦ ext_complex ?_ ?_
  · simpa [complexRepEntry] using
      congrArg (fun M ↦ M (finProdFinEquiv (0, i)) (finProdFinEquiv (0, j))) h
  · simpa [complexRepEntry] using
      congrArg (fun M ↦ M (finProdFinEquiv (1, i)) (finProdFinEquiv (0, j))) h

@[simp] theorem complexRep_inj {m n : ℕ} {P Q : Matrix (Fin m) (Fin n) ReducedBiquat} :
    complexRep P = complexRep Q ↔ P = Q := complexRep_injective.eq_iff

/-- Two reduced biquaternion matrices are equal iff their complex representations agree. -/
theorem eq_iff_complexRep_eq {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) ReducedBiquat) :
    P = Q ↔ complexRep P = complexRep Q := complexRep_inj.symm

/-- Two reduced biquaternion matrices have equal complex representations iff they have equal real
representations. -/
theorem complexRep_eq_iff_realRep_eq {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) ReducedBiquat) :
    complexRep P = complexRep Q ↔ realRep P = realRep Q :=
  complexRep_inj.trans realRep_inj.symm

@[simp] theorem realRep_zero {m n : ℕ} : realRep (0 : Matrix (Fin m) (Fin n) ReducedBiquat) = 0 :=
  Matrix.ext fun r s ↦ by
    obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨b, _⟩, rfl⟩ := finProdFinEquiv.surjective s
    fin_cases a <;> fin_cases b <;> simp [realRepEntry]

@[simp] theorem complexRep_zero {m n : ℕ} :
    complexRep (0 : Matrix (Fin m) (Fin n) ReducedBiquat) = 0 :=
  Matrix.ext fun r s ↦ by
    obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨b, _⟩, rfl⟩ := finProdFinEquiv.surjective s
    fin_cases a <;> fin_cases b <;> simp [complexRepEntry]

@[simp] theorem realColRep_zero {m n : ℕ} :
    realColRep (0 : Matrix (Fin m) (Fin n) ReducedBiquat) = 0 :=
  Matrix.ext fun r _ ↦ by obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r; fin_cases a <;> simp

@[simp] theorem complexColRep_zero {m n : ℕ} :
    complexColRep (0 : Matrix (Fin m) (Fin n) ReducedBiquat) = 0 :=
  Matrix.ext fun r _ ↦ by obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r; fin_cases a <;> simp

/-- Additivity of the real matrix representation: $(P + Q)^R = P^R + Q^R$. -/
@[simp] theorem realRep_add {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) ReducedBiquat) :
    realRep (P + Q) = realRep P + realRep Q :=
  Matrix.ext fun r s ↦ by
    obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨b, _⟩, rfl⟩ := finProdFinEquiv.surjective s
    fin_cases a <;> fin_cases b <;> simp [realRepEntry] <;> ring

/-- Additivity of the complex matrix representation: $(P + Q)^C = P^C + Q^C$. -/
@[simp] theorem complexRep_add {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) ReducedBiquat) :
    complexRep (P + Q) = complexRep P + complexRep Q :=
  Matrix.ext fun r s ↦ by
    obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨b, _⟩, rfl⟩ := finProdFinEquiv.surjective s
    fin_cases a <;> fin_cases b <;> simp [complexRepEntry]

@[simp] theorem realRep_neg {m n : ℕ} (P : Matrix (Fin m) (Fin n) ReducedBiquat) :
    realRep (-P) = -realRep P :=
  Matrix.ext fun r s ↦ by
    obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨b, _⟩, rfl⟩ := finProdFinEquiv.surjective s
    fin_cases a <;> fin_cases b <;> simp [realRepEntry]

@[simp] theorem complexRep_neg {m n : ℕ} (P : Matrix (Fin m) (Fin n) ReducedBiquat) :
    complexRep (-P) = -complexRep P :=
  Matrix.ext fun r s ↦ by
    obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨b, _⟩, rfl⟩ := finProdFinEquiv.surjective s
    fin_cases a <;> fin_cases b <;> simp [complexRepEntry]

@[simp] theorem realRep_sub {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) ReducedBiquat) :
    realRep (P - Q) = realRep P - realRep Q := by
  rw [sub_eq_add_neg, realRep_add, realRep_neg, ← sub_eq_add_neg]

@[simp] theorem complexRep_sub {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) ReducedBiquat) :
    complexRep (P - Q) = complexRep P - complexRep Q := by
  rw [sub_eq_add_neg, complexRep_add, complexRep_neg, ← sub_eq_add_neg]

@[simp] theorem realColRep_add {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) ReducedBiquat) :
    realColRep (P + Q) = realColRep P + realColRep Q :=
  Matrix.ext fun r _ ↦ by obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r; fin_cases a <;> simp

@[simp] theorem complexColRep_add {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) ReducedBiquat) :
    complexColRep (P + Q) = complexColRep P + complexColRep Q :=
  Matrix.ext fun r _ ↦ by obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r; fin_cases a <;> simp

@[simp] theorem realColRep_neg {m n : ℕ} (P : Matrix (Fin m) (Fin n) ReducedBiquat) :
    realColRep (-P) = -realColRep P :=
  Matrix.ext fun r _ ↦ by obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r; fin_cases a <;> simp

@[simp] theorem complexColRep_neg {m n : ℕ} (P : Matrix (Fin m) (Fin n) ReducedBiquat) :
    complexColRep (-P) = -complexColRep P :=
  Matrix.ext fun r _ ↦ by obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r; fin_cases a <;> simp

@[simp] theorem realColRep_sub {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) ReducedBiquat) :
    realColRep (P - Q) = realColRep P - realColRep Q := by
  rw [sub_eq_add_neg, realColRep_add, realColRep_neg, ← sub_eq_add_neg]

@[simp] theorem complexColRep_sub {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) ReducedBiquat) :
    complexColRep (P - Q) = complexColRep P - complexColRep Q := by
  rw [sub_eq_add_neg, complexColRep_add, complexColRep_neg, ← sub_eq_add_neg]

/-- Real scalar homogeneity of `realRep`: $(\alpha P)^R = \alpha P^R$ for
$\alpha \in \mathbb{R}$. -/
@[simp] theorem realRep_smul {m n : ℕ} (α : ℝ) (P : Matrix (Fin m) (Fin n) ReducedBiquat) :
    realRep (α • P) = α • realRep P :=
  Matrix.ext fun r s ↦ by
    obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨b, _⟩, rfl⟩ := finProdFinEquiv.surjective s
    fin_cases a <;> fin_cases b <;> simp [realRepEntry, mul_neg]

/-- Complex scalar homogeneity of `complexRep`: $(\beta P)^C = \beta P^C$ for
$\beta \in \mathbb{C}$. -/
@[simp] theorem complexRep_smul {m n : ℕ} (β : ℂ) (P : Matrix (Fin m) (Fin n) ReducedBiquat) :
    complexRep (β • P) = β • complexRep P :=
  Matrix.ext fun r s ↦ by
    obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨b, _⟩, rfl⟩ := finProdFinEquiv.surjective s
    fin_cases a <;> fin_cases b <;> simp [complexRepEntry]

@[simp] theorem realColRep_smul {m n : ℕ} (α : ℝ) (P : Matrix (Fin m) (Fin n) ReducedBiquat) :
    realColRep (α • P) = α • realColRep P :=
  Matrix.ext fun r _ ↦ by obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r; fin_cases a <;> simp

@[simp] theorem complexColRep_smul {m n : ℕ} (β : ℂ) (P : Matrix (Fin m) (Fin n) ReducedBiquat) :
    complexColRep (β • P) = β • complexColRep P :=
  Matrix.ext fun r _ ↦ by obtain ⟨⟨a, _⟩, rfl⟩ := finProdFinEquiv.surjective r; fin_cases a <;> simp

private lemma cFst_sum {ι : Type*} (s : Finset ι) (f : ι → ReducedBiquat) :
    cFst (∑ k ∈ s, f k) = ∑ k ∈ s, cFst (f k) := map_sum (QuadraticAlgebra.reₗ 1 0) f s

private lemma cSnd_sum {ι : Type*} (s : Finset ι) (f : ι → ReducedBiquat) :
    cSnd (∑ k ∈ s, f k) = ∑ k ∈ s, cSnd (f k) := map_sum (QuadraticAlgebra.imₗ 1 0) f s

private lemma coord0_sum {ι : Type*} (s : Finset ι) (f : ι → ReducedBiquat) :
    coord0 (∑ k ∈ s, f k) = ∑ k ∈ s, coord0 (f k) := by
  change (cFst (∑ k ∈ s, f k)).re = _; rw [cFst_sum, Complex.re_sum]; rfl

private lemma coord1_sum {ι : Type*} (s : Finset ι) (f : ι → ReducedBiquat) :
    coord1 (∑ k ∈ s, f k) = ∑ k ∈ s, coord1 (f k) := by
  change (cFst (∑ k ∈ s, f k)).im = _; rw [cFst_sum, Complex.im_sum]; rfl

private lemma coord2_sum {ι : Type*} (s : Finset ι) (f : ι → ReducedBiquat) :
    coord2 (∑ k ∈ s, f k) = ∑ k ∈ s, coord2 (f k) := by
  change (cSnd (∑ k ∈ s, f k)).re = _; rw [cSnd_sum, Complex.re_sum]; rfl

private lemma coord3_sum {ι : Type*} (s : Finset ι) (f : ι → ReducedBiquat) :
    coord3 (∑ k ∈ s, f k) = ∑ k ∈ s, coord3 (f k) := by
  change (cSnd (∑ k ∈ s, f k)).im = _; rw [cSnd_sum, Complex.im_sum]; rfl

private lemma realRepEntry_sum {n : ℕ} (f : Fin n → ReducedBiquat) (a b : Fin 4) :
    realRepEntry (∑ k, f k) a b = ∑ k, realRepEntry (f k) a b := by
  fin_cases a <;> fin_cases b <;>
    simp [realRepEntry, coord0_sum, coord1_sum, coord2_sum, coord3_sum]

private lemma realRepEntry_mul (ζ ξ : ReducedBiquat) (a b : Fin 4) :
    realRepEntry (ζ * ξ) a b = ∑ c : Fin 4, realRepEntry ζ a c * realRepEntry ξ c b := by
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four, realRepEntry] <;> ring

private lemma complexRepEntry_sum {n : ℕ} (f : Fin n → ReducedBiquat) (a b : Fin 2) :
    complexRepEntry (∑ k, f k) a b = ∑ k, complexRepEntry (f k) a b := by
  fin_cases a <;> fin_cases b <;> simp [complexRepEntry, cFst_sum, cSnd_sum]

private lemma complexRepEntry_mul (ζ ξ : ReducedBiquat) (a b : Fin 2) :
    complexRepEntry (ζ * ξ) a b = ∑ c : Fin 2, complexRepEntry ζ a c * complexRepEntry ξ c b := by
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, complexRepEntry] <;> ring

/-- Multiplicativity of the real matrix representation: $(P R)^R = P^R R^R$. -/
@[simp] theorem realRep_mul {m n t : ℕ} (P : Matrix (Fin m) (Fin n) ReducedBiquat)
    (R : Matrix (Fin n) (Fin t) ReducedBiquat) :
    realRep (P * R) = realRep P * realRep R := by
  refine Matrix.ext fun r s ↦ ?_
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [realRep_apply_finProdFinEquiv, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, realRepEntry_sum]
  simp_rw [realRepEntry_mul, realRep_apply_finProdFinEquiv]; exact Finset.sum_comm

/-- Multiplicativity of the complex matrix representation: $(P R)^C = P^C R^C$. -/
@[simp] theorem complexRep_mul {m n t : ℕ} (P : Matrix (Fin m) (Fin n) ReducedBiquat)
    (R : Matrix (Fin n) (Fin t) ReducedBiquat) :
    complexRep (P * R) = complexRep P * complexRep R := by
  refine Matrix.ext fun r s ↦ ?_
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [complexRep_apply_finProdFinEquiv, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, complexRepEntry_sum]
  simp_rw [complexRepEntry_mul, complexRep_apply_finProdFinEquiv]; exact Finset.sum_comm

/-! ### 7. Downstream Real and Complex RBLSE Reduction Bridges -/

/-- The real representation of `ofRealMat X` is the four-fold block diagonal `blockDiag4 X`. -/
@[simp] theorem realRep_ofRealMat {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    realRep (ofRealMat X) = blockDiag4 X := by
  refine Matrix.ext fun r s ↦ ?_
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [realRep_apply_finProdFinEquiv, blockDiag4_apply_finProdFinEquiv, ofRealMat_apply]
  fin_cases a <;> fin_cases b <;> simp [realRepEntry]

/-- Right-multiplying by `ofRealMat X` commutes with `realColRep`: $(A X)^R_c = A^R_c X$. -/
@[simp] theorem realColRep_mul_ofRealMat {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℝ) : realColRep (A * ofRealMat X) = realColRep A * X := by
  have hrep : realRep (A * ofRealMat X) =
      blockCols4 (realColRep A * X) ((symmQ m * realColRep A) * X)
        ((symmR m * realColRep A) * X) ((symmS m * realColRep A) * X) := by
    rw [realRep_mul, realRep_ofRealMat, realRep_eq_blockCols4 A, blockCols4_mul_blockDiag4]
  rw [realRep_eq_blockCols4 (A * ofRealMat X)] at hrep
  refine Matrix.ext fun r j ↦ ?_
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  simpa using congrArg (fun M ↦ M (finProdFinEquiv (a, i)) (finProdFinEquiv (0, j))) hrep

/-- Frobenius residual reduction for a real unknown matrix $X \in \mathbb{R}^{n \times d}$:
$\|A X - B\|_F = \|A^R_c X - B^R_c\|_F$. -/
theorem frobenius_mul_ofRealMat_sub {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ReducedBiquat)
    (B : Matrix (Fin m) (Fin d) ReducedBiquat) (X : Matrix (Fin n) (Fin d) ℝ) :
    ‖A * ofRealMat X - B‖ = ‖realColRep A * X - realColRep B‖ := by
  rw [frobenius_eq_realColRep, realColRep_sub, realColRep_mul_ofRealMat]

/-- Equality constraint reduction for a real unknown matrix $X \in \mathbb{R}^{n \times d}$:
$C X = D \iff C^R_c X = D^R_c$. -/
theorem mul_ofRealMat_eq_iff {p n d : ℕ} (C : Matrix (Fin p) (Fin n) ReducedBiquat)
    (D : Matrix (Fin p) (Fin d) ReducedBiquat) (X : Matrix (Fin n) (Fin d) ℝ) :
    C * ofRealMat X = D ↔ realColRep C * X = realColRep D := by
  rw [← realColRep_inj, realColRep_mul_ofRealMat]

/-- The complex representation of `ofComplexMat X` is `blockDiag2 X`. -/
@[simp] theorem complexRep_ofComplexMat {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℂ) :
    complexRep (ofComplexMat X) = blockDiag2 X := by
  refine Matrix.ext fun r s ↦ ?_
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [complexRep_apply_finProdFinEquiv, blockDiag2_apply_finProdFinEquiv, ofComplexMat_apply]
  fin_cases a <;> fin_cases b <;> simp [complexRepEntry]

/-- Right-multiplying by `ofComplexMat X` commutes with `complexColRep`: $(A X)^C_c = A^C_c X$. -/
@[simp] theorem complexColRep_mul_ofComplexMat {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (X : Matrix (Fin n) (Fin d) ℂ) :
    complexColRep (A * ofComplexMat X) = complexColRep A * X := by
  have hrep : complexRep (A * ofComplexMat X) =
      blockCols2 (complexColRep A * X) ((symmP m * complexColRep A) * X) := by
    rw [complexRep_mul, complexRep_ofComplexMat, complexRep_eq_blockCols2 A,
      blockCols2_mul_blockDiag2]
  rw [complexRep_eq_blockCols2 (A * ofComplexMat X)] at hrep
  refine Matrix.ext fun r j ↦ ?_
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  simpa using congrArg (fun M ↦ M (finProdFinEquiv (a, i)) (finProdFinEquiv (0, j))) hrep

/-- Frobenius residual reduction for a complex unknown matrix $X \in \mathbb{C}^{n \times d}$:
$\|A X - B\|_F = \|A^C_c X - B^C_c\|_F$. -/
theorem frobenius_mul_ofComplexMat_sub {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ReducedBiquat)
    (B : Matrix (Fin m) (Fin d) ReducedBiquat) (X : Matrix (Fin n) (Fin d) ℂ) :
    ‖A * ofComplexMat X - B‖ = ‖complexColRep A * X - complexColRep B‖ := by
  rw [frobenius_eq_complexColRep, complexColRep_sub, complexColRep_mul_ofComplexMat]

/-- Equality constraint reduction for a complex unknown matrix $X \in \mathbb{C}^{n \times d}$:
$C X = D \iff C^C_c X = D^C_c$. -/
theorem mul_ofComplexMat_eq_iff {p n d : ℕ} (C : Matrix (Fin p) (Fin n) ReducedBiquat)
    (D : Matrix (Fin p) (Fin d) ReducedBiquat) (X : Matrix (Fin n) (Fin d) ℂ) :
    C * ofComplexMat X = D ↔ complexColRep C * X = complexColRep D := by
  rw [← complexColRep_inj, complexColRep_mul_ofComplexMat]

end Papers.arxiv_2412_11059
