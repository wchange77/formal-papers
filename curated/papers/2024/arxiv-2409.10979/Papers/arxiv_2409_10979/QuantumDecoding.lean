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

public import Papers.arxiv_2409_10979.SymbolPairSyndrome
public import Papers.arxiv_2409_10979.CSSCodeParameters
public import Papers.arxiv_2409_10979.Hamming743Example

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Symbol-Pair Syndrome Decoding for CSS Codes (Theorem 4) and the `[7, 4, 3]` Illustration

This module formalizes Section 2.3 of V. P. Jha, U. Parampalli, and A. K. Singh,
*"A Symbol-Pair Decoder for CSS Codes"* (`arXiv:2409.10979v1`), on canonical Hilbert-space CSS
stabilizer carriers under standard Lean axioms:

1. **CSS syndromes, row-transformed syndromes, and canonical `QuantumCode.cssSyndrome`**:
   `cssFlip`, `cssSyndrome`, `transformedCssSyndrome`, `twoCodeCssSyndrome`,
   `twoCodeCssSyndrome_eq_swap_cssSyndrome`, `transformedCssSyndrome_fst_eq`,
   `transformedCssSyndrome_fst_eq_neighbourSymbolSyndrome`,
   `transformedCssSyndrome_eq_zero_iff_cssSyndrome_eq_zero`, and
   `transformedCssSyndrome_eq_iff_cssSyndrome_eq`.
2. **Theorem 4 (`\label{improvised CSS correction}`, `section2.tex:3–73`)**:
   - Syndrome-uniqueness forms: `improvised_css_correction_two_codes`,
     `css_two_codes_selfOrthogonal_and_improvised_css_correction`, `improvised_css_correction`,
     `css_selfOrthogonal_and_improvised_css_correction`, and
     `improvised_css_correction_of_transformedCssSyndrome_eq`.
   - Genuine Hilbert-space Knill–Laflamme quantum error correction on
     `QuantumCode.cssStabilizerSubgroup`: `improvised_css_quantum_error_correction_two_codes`
     and `improvised_css_quantum_error_correction`.
3. **Bit-flip and phase-flip inclusion and combined-error counterexample (Erratum #3)**:
   `bitFlip_satisfies_improvised_css_bounds`, `phaseFlip_satisfies_improvised_css_bounds`,
   `improvised_css_correction_of_symplecticWeight_le_hamming_radius`, and
   `combined_error_neighbour_weight_counterexample_hamming743`.
4. **End-to-end `[7, 4, 3]` / `[7, 4, 5]` cyclic Hamming code illustration and Erratum #1
   concrete Steane `[[7, 1, 3]]` witness**:
   `symbolPairMinDist_hamming743Code`, `symplecticWeight_hamming743ExampleError`,
   `hamming743ExampleError_satisfies_improvised_css_bounds`,
   `hamming743_improvised_css_correction_unique`, `hamming743_css_stabilizer_parameters`, and
   `hamming743_css_codespace_dim_counterexample`.

## Main declarations

* `Papers.arxiv_2409_10979.cssFlip`, `Papers.arxiv_2409_10979.cssSyndrome`,
  `Papers.arxiv_2409_10979.transformedCssSyndrome`,
  `Papers.arxiv_2409_10979.twoCodeCssSyndrome`,
  `Papers.arxiv_2409_10979.twoCodeCssSyndrome_eq_swap_cssSyndrome`,
  `Papers.arxiv_2409_10979.fromBlocks_rowOp_mul_quantumCssCheckMatrix`,
  `Papers.arxiv_2409_10979.transformedCssSyndrome_fst_eq`,
  `Papers.arxiv_2409_10979.transformedCssSyndrome_fst_eq_neighbourSymbolSyndrome`,
  `Papers.arxiv_2409_10979.cssSyndrome_eq_zero_iff_mem_symplecticDual`,
  `Papers.arxiv_2409_10979.transformedCssSyndrome_eq_zero_iff_cssSyndrome_eq_zero`,
  `Papers.arxiv_2409_10979.transformedCssSyndrome_eq_iff_cssSyndrome_eq`.
* `Papers.arxiv_2409_10979.improvised_css_correction_two_codes`,
  `Papers.arxiv_2409_10979.css_two_codes_selfOrthogonal_and_improvised_css_correction`,
  `Papers.arxiv_2409_10979.improvised_css_correction`,
  `Papers.arxiv_2409_10979.css_selfOrthogonal_and_improvised_css_correction`,
  `Papers.arxiv_2409_10979.improvised_css_correction_of_transformedCssSyndrome_eq`,
  `Papers.arxiv_2409_10979.improvised_css_quantum_error_correction_two_codes`,
  `Papers.arxiv_2409_10979.improvised_css_quantum_error_correction`.
* `Papers.arxiv_2409_10979.bitFlip_satisfies_improvised_css_bounds`,
  `Papers.arxiv_2409_10979.phaseFlip_satisfies_improvised_css_bounds`,
  `Papers.arxiv_2409_10979.improvised_css_correction_of_symplecticWeight_le_hamming_radius`,
  `Papers.arxiv_2409_10979.combined_error_neighbour_weight_counterexample_hamming743`.
* `Papers.arxiv_2409_10979.symbolPairMinDist_hamming743Code`,
  `Papers.arxiv_2409_10979.symplecticWeight_hamming743ExampleError`,
  `Papers.arxiv_2409_10979.hamming743ExampleError_satisfies_improvised_css_bounds`,
  `Papers.arxiv_2409_10979.hamming743_improvised_css_correction_unique`,
  `Papers.arxiv_2409_10979.hamming743_css_stabilizer_parameters`,
  `Papers.arxiv_2409_10979.hamming743_css_codespace_dim_counterexample`.
-/

namespace Papers.arxiv_2409_10979

open PaperLib
open scoped Matrix

public section

/-! ### 1. CSS syndromes and row-transformed syndromes -/

/-- The component-flip involution $e_{\mathrm{flip}} = (b \mid a)$ of an error vector
$e = (a \mid b) \in (\mathbb{F}_2^n)^2$. -/
def cssFlip {n : ℕ} (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (e.2, e.1)

/-- The standard single-code CSS syndrome
$\begin{bmatrix} H & 0 \\ 0 & H \end{bmatrix} e_{\mathrm{flip}}^T = (H b, H a)$
of an error vector $e = (a \mid b) \in (\mathbb{F}_2^n)^2$. -/
def cssSyndrome {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : (ρ → ZMod 2) × (ρ → ZMod 2) :=
  (H *ᵥ e.2, H *ᵥ e.1)

/-- The row-transformed CSS syndrome
$\begin{bmatrix} H & L(H) \\ 0 & H \end{bmatrix} e_{\mathrm{flip}}^T =
(H b + L(H) a, H a)$
of an error vector $e = (a \mid b) \in (\mathbb{F}_2^n)^2$. -/
def transformedCssSyndrome {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : (ρ → ZMod 2) × (ρ → ZMod 2) :=
  (H *ᵥ e.2 + leftShiftMatrix H *ᵥ e.1, H *ᵥ e.1)

/-- The two-code CSS syndrome
$\begin{bmatrix} H_1 & 0 \\ 0 & H_2 \end{bmatrix} e_{\mathrm{flip}}^T = (H_1 b, H_2 a)$
of an error vector $e = (a \mid b) \in (\mathbb{F}_2^n)^2$. -/
def twoCodeCssSyndrome {n : ℕ} {ρ₁ ρ₂ : Type*}
    (H₁ : Matrix ρ₁ (Fin n) (ZMod 2)) (H₂ : Matrix ρ₂ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : (ρ₁ → ZMod 2) × (ρ₂ → ZMod 2) :=
  (H₁ *ᵥ e.2, H₂ *ᵥ e.1)

/-- Definitional expansion of `cssFlip`. -/
theorem cssFlip_def {n : ℕ} (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    cssFlip e = (e.2, e.1) := by rfl

/-- First component of `cssFlip e`. -/
@[simp, grind =]
theorem cssFlip_fst {n : ℕ} (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (cssFlip e).1 = e.2 := by rfl

/-- Second component of `cssFlip e`. -/
@[simp, grind =]
theorem cssFlip_snd {n : ℕ} (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (cssFlip e).2 = e.1 := by rfl

/-- `cssFlip` is an involution. -/
@[simp]
theorem cssFlip_cssFlip {n : ℕ} (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    cssFlip (cssFlip e) = e := by rfl

/-- `cssFlip` preserves symplectic weight. -/
@[simp]
theorem symplecticWeight_cssFlip {n : ℕ} (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symplecticWeight (cssFlip e) = symplecticWeight e :=
  symplecticWeight_comm e.2 e.1

/-- Definitional expansion of `cssSyndrome`. -/
theorem cssSyndrome_def {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    cssSyndrome H e = (H *ᵥ e.2, H *ᵥ e.1) := by rfl

/-- First component of `cssSyndrome H e`. -/
@[simp, grind =]
theorem cssSyndrome_fst {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (cssSyndrome H e).1 = H *ᵥ e.2 := by rfl

/-- Second component of `cssSyndrome H e`. -/
@[simp, grind =]
theorem cssSyndrome_snd {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (cssSyndrome H e).2 = H *ᵥ e.1 := by rfl

/-- Definitional expansion of `transformedCssSyndrome`. -/
theorem transformedCssSyndrome_def {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    transformedCssSyndrome H e = (H *ᵥ e.2 + leftShiftMatrix H *ᵥ e.1, H *ᵥ e.1) := by rfl

/-- Definitional expansion of `twoCodeCssSyndrome`. -/
theorem twoCodeCssSyndrome_def {n : ℕ} {ρ₁ ρ₂ : Type*}
    (H₁ : Matrix ρ₁ (Fin n) (ZMod 2)) (H₂ : Matrix ρ₂ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    twoCodeCssSyndrome H₁ H₂ e = (H₁ *ᵥ e.2, H₂ *ᵥ e.1) := by rfl

/-- First component of `twoCodeCssSyndrome H₁ H₂ e`. -/
@[simp, grind =]
theorem twoCodeCssSyndrome_fst {n : ℕ} {ρ₁ ρ₂ : Type*}
    (H₁ : Matrix ρ₁ (Fin n) (ZMod 2)) (H₂ : Matrix ρ₂ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (twoCodeCssSyndrome H₁ H₂ e).1 = H₁ *ᵥ e.2 := by rfl

/-- Second component of `twoCodeCssSyndrome H₁ H₂ e`. -/
@[simp, grind =]
theorem twoCodeCssSyndrome_snd {n : ℕ} {ρ₁ ρ₂ : Type*}
    (H₁ : Matrix ρ₁ (Fin n) (ZMod 2)) (H₂ : Matrix ρ₂ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (twoCodeCssSyndrome H₁ H₂ e).2 = H₂ *ᵥ e.1 := by rfl

/-- `twoCodeCssSyndrome H₁ H₂ e` equals the swapped canonical `QuantumCode.cssSyndrome H₁ H₂ e`.
-/
theorem twoCodeCssSyndrome_eq_swap_cssSyndrome {n : ℕ} {ρ₁ ρ₂ : Type*}
    (H₁ : Matrix ρ₁ (Fin n) (ZMod 2)) (H₂ : Matrix ρ₂ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    twoCodeCssSyndrome H₁ H₂ e = Prod.swap (QuantumCode.cssSyndrome H₁ H₂ e) := by
  rw [twoCodeCssSyndrome_def, QuantumCode.cssSyndrome_def, Prod.swap_prod_mk]

/-- Left-multiplying the canonical CSS check matrix `QuantumCode.cssCheckMatrix H₁ H₂` by the
row-operation block matrix $\begin{bmatrix} I & A \\ 0 & I \end{bmatrix}$ with $A H_2 = L(H_1)$
produces the transformed CSS parity-check matrix
$\begin{bmatrix} H_1 & L(H_1) \\ 0 & H_2 \end{bmatrix}$ (`section2.tex:12–21, 73`). -/
theorem fromBlocks_rowOp_mul_quantumCssCheckMatrix {n : ℕ} {ρ₁ ρ₂ : Type*}
    [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
    {H₁ : Matrix ρ₁ (Fin n) (ZMod 2)} {H₂ : Matrix ρ₂ (Fin n) (ZMod 2)}
    {A : Matrix ρ₁ ρ₂ (ZMod 2)} (hA : A * H₂ = leftShiftMatrix H₁) :
    Matrix.fromBlocks (1 : Matrix ρ₁ ρ₁ (ZMod 2)) A 0 (1 : Matrix ρ₂ ρ₂ (ZMod 2)) *
        QuantumCode.cssCheckMatrix H₁ H₂ =
      Matrix.fromBlocks H₁ (leftShiftMatrix H₁) 0 H₂ := by
  rw [QuantumCode.cssCheckMatrix_def]
  exact (fromBlocks_rowOp_mul_cssCheckMatrix H₁ H₂ A hA).2

/-- The first sub-syndrome $s' = \begin{bmatrix} H & L(H) \end{bmatrix} e_{\mathrm{flip}}^T$ of
`transformedCssSyndrome` equals $H (b + R(a))$. -/
theorem transformedCssSyndrome_fst_eq {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (transformedCssSyndrome H e).1 = H *ᵥ (e.2 + rightCyclicShift n e.1) :=
  mulVec_add_leftShiftMatrix_mulVec H e.1 e.2

/-- The first sub-syndrome $s'$ of `transformedCssSyndrome` is the classical syndrome under $H$ of
the neighbour-symbol syndrome $s^n(e_{\mathrm{flip}}) = b + R(a)$. -/
theorem transformedCssSyndrome_fst_eq_neighbourSymbolSyndrome {n : ℕ} {ρ : Type*}
    (H : Matrix ρ (Fin n) (ZMod 2)) (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (transformedCssSyndrome H e).1 = H *ᵥ neighbourSymbolSyndrome n (cssFlip e) := by
  rw [transformedCssSyndrome_fst_eq, neighbourSymbolSyndrome_def]
  rfl

/-- The second sub-syndrome $s'' = \begin{bmatrix} 0 & H \end{bmatrix} e_{\mathrm{flip}}^T$ of
`transformedCssSyndrome` equals $H a$. -/
@[simp, grind =]
theorem transformedCssSyndrome_snd_eq {n : ℕ} {ρ : Type*} (H : Matrix ρ (Fin n) (ZMod 2))
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (transformedCssSyndrome H e).2 = H *ᵥ e.1 := by rfl

/-- If $H$ is a parity-check matrix for $C$, then `cssSyndrome H e = 0` if and only if
$e \in S^{\perp_{\mathrm{symp}}}$ for the CSS stabilizer $S = \mathrm{cssStabilizer}\,C\,C^\perp$.
-/
theorem cssSyndrome_eq_zero_iff_mem_symplecticDual {n : ℕ} {ρ : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} {H : Matrix ρ (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    cssSyndrome H e = 0 ↔ e ∈ symplecticDual (cssStabilizer C C.euclideanDual) := by
  rw [cssSyndrome_def, Prod.mk_eq_zero, symplecticDual_cssStabilizer,
    Submodule.euclideanDual_euclideanDual, Submodule.mem_prod,
    ← TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH e.2,
    ← TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH e.1, and_comm]

/-- For a cyclic code $C$ checked by $H$, the transformed CSS matrix
$\begin{bmatrix} H & L(H) \\ 0 & H \end{bmatrix}$ has the same null space as
$\begin{bmatrix} H & 0 \\ 0 & H \end{bmatrix}$:
`transformedCssSyndrome H e = 0 ↔ cssSyndrome H e = 0`. -/
theorem transformedCssSyndrome_eq_zero_iff_cssSyndrome_eq_zero {n : ℕ} {ρ : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : TauCeti.IsCyclicCode C)
    {H : Matrix ρ (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    transformedCssSyndrome H e = 0 ↔ cssSyndrome H e = 0 := by
  rw [transformedCssSyndrome_def, cssSyndrome_def, Prod.mk_eq_zero, Prod.mk_eq_zero]
  refine and_congr_left fun he1 ↦ ?_
  have hmem : e.1 ∈ C := (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH e.1).mpr he1
  have hshift_mem : rightCyclicShift n e.1 ∈ C := IsCyclicCode.rightCyclicShift_mem hC hmem
  have hshift_zero : leftShiftMatrix H *ᵥ e.1 = 0 := by
    rw [leftShiftMatrix_mulVec]
    exact (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH (rightCyclicShift n e.1)).mp
      hshift_mem
  rw [hshift_zero, add_zero]

/-- For a cyclic code $C$ checked by $H$, two errors have the same transformed CSS syndrome if and
only if they have the same standard CSS syndrome. -/
theorem transformedCssSyndrome_eq_iff_cssSyndrome_eq {n : ℕ} {ρ : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : TauCeti.IsCyclicCode C)
    {H : Matrix ρ (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    (e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    transformedCssSyndrome H e₁ = transformedCssSyndrome H e₂ ↔
      cssSyndrome H e₁ = cssSyndrome H e₂ := by
  have h1 :
      transformedCssSyndrome H e₁ = transformedCssSyndrome H e₂ ↔
        transformedCssSyndrome H (e₁ - e₂) = 0 := by
    rw [← sub_eq_zero]
    simp [transformedCssSyndrome_def, Matrix.mulVec_sub, sub_add_sub_comm]
  have h2 :
      cssSyndrome H e₁ = cssSyndrome H e₂ ↔ cssSyndrome H (e₁ - e₂) = 0 := by
    rw [← sub_eq_zero]
    simp [cssSyndrome_def, Matrix.mulVec_sub]
  rw [h1, h2, transformedCssSyndrome_eq_zero_iff_cssSyndrome_eq_zero hC hH]

/-! ### 2. Theorem 4: syndrome and Hilbert-space forms -/

private lemma sub_mem_iff_mulVec_eq {n : ℕ} {ρ : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} {H : Matrix ρ (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (u₁ u₂ : Fin n → ZMod 2) :
    u₁ - u₂ ∈ C ↔ H *ᵥ u₁ = H *ᵥ u₂ := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH, Matrix.mulVec_sub, sub_eq_zero]

private lemma eq_of_mulVec_eq_of_hammingNorm_le {n : ℕ} {ρ : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} {H : Matrix ρ (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) {u₁ u₂ : Fin n → ZMod 2}
    (hu₁ : hammingNorm u₁ ≤ ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2)
    (hu₂ : hammingNorm u₂ ≤ ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2)
    (hmul : H *ᵥ u₁ = H *ᵥ u₂) :
    u₁ = u₂ := by
  have hmem : u₁ - u₂ ∈ C := (sub_mem_iff_mulVec_eq hH u₁ u₂).mpr hmul
  by_contra hne
  have hsub_ne : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < hammingNorm (u₁ - u₂) := hammingNorm_pos_iff.mpr hsub_ne
  have hd_le : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm (u₁ - u₂) :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem hmem hsub_ne
  have hnorm_le : hammingNorm (u₁ - u₂) ≤ hammingNorm u₁ + hammingNorm u₂ := by
    rw [← TauCeti.hammingDist_eq_hammingNorm_sub]
    exact (hammingDist_triangle u₁ 0 u₂).trans
      (by simp [hammingDist_zero_right, hammingDist_zero_left])
  omega

/-- **Theorem 4 (two-code CSS symbol-pair syndrome form, `section2.tex:73`)**: for a binary cyclic
code $C_1 \subseteq \mathbb{F}_2^n$ and a binary linear code $C_2 \subseteq \mathbb{F}_2^n$
satisfying $C_1^{\perp_{\mathrm{Euc}}} \subseteq C_2$, with parity-check matrices $H_1$ for $C_1$
and $H_2$ for $C_2^{\perp_{\mathrm{Euc}}}$, the two-code CSS syndrome uniquely identifies every
error $e = (a \mid b) \in (\mathbb{F}_2^n)^2$ satisfying
$\mathrm{wt}_{\mathrm{symp}}(a \mid b) \le \lfloor (d_{\mathrm{p}}(C_1) - 1) / 2 \rfloor$ and
$\mathrm{wt}_{\mathrm{H}}(b + R(a)) \le \lfloor (d_{\mathrm{H}}(C_1) - 1) / 2 \rfloor$. -/
theorem improvised_css_correction_two_codes {n : ℕ} {ρ₁ ρ₂ : Type*}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hC₁ : TauCeti.IsCyclicCode C₁)
    (hdual : C₁.euclideanDual ≤ C₂)
    {H₁ : Matrix ρ₁ (Fin n) (ZMod 2)} {H₂ : Matrix ρ₂ (Fin n) (ZMod 2)}
    (hH₁ : C₁.IsParityCheckMatrix H₁)
    (hH₂ : TauCeti.LinearCode.IsParityCheckMatrix C₂.euclideanDual H₂)
    {e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (he₁_sp : symplecticWeight e₁ ≤ (symbolPairMinDist (C₁ : Set (Fin n → ZMod 2)) - 1) / 2)
    (he₁_H : hammingNorm (e₁.2 + rightCyclicShift n e₁.1) ≤
      ((C₁ : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2)
    (he₂_sp : symplecticWeight e₂ ≤ (symbolPairMinDist (C₁ : Set (Fin n → ZMod 2)) - 1) / 2)
    (he₂_H : hammingNorm (e₂.2 + rightCyclicShift n e₂.1) ≤
      ((C₁ : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2)
    (hsyn : twoCodeCssSyndrome H₁ H₂ e₁ = twoCodeCssSyndrome H₁ H₂ e₂) :
    e₁ = e₂ := by
  have hsyn1 : H₁ *ᵥ e₁.2 = H₁ *ᵥ e₂.2 := (Prod.mk.injEq _ _ _ _).mp hsyn |>.1
  have hsyn2 : H₂ *ᵥ e₁.1 = H₂ *ᵥ e₂.1 := (Prod.mk.injEq _ _ _ _).mp hsyn |>.2
  have hC₂_dual_le_C₁ : C₂.euclideanDual ≤ C₁ := by
    simpa only [Submodule.euclideanDual_euclideanDual] using
      Submodule.euclideanDual_antitone hdual
  have hmem_C₂_dual : e₁.1 - e₂.1 ∈ C₂.euclideanDual :=
    (sub_mem_iff_mulVec_eq hH₂ e₁.1 e₂.1).mpr hsyn2
  have hmem_C₁ : e₁.1 - e₂.1 ∈ C₁ := hC₂_dual_le_C₁ hmem_C₂_dual
  have hshift_C₁ : rightCyclicShift n e₁.1 - rightCyclicShift n e₂.1 ∈ C₁ := by
    rw [← map_sub]
    exact IsCyclicCode.rightCyclicShift_mem hC₁ hmem_C₁
  have hL : leftShiftMatrix H₁ *ᵥ e₁.1 = leftShiftMatrix H₁ *ᵥ e₂.1 := by
    rw [leftShiftMatrix_mulVec, leftShiftMatrix_mulVec]
    exact (sub_mem_iff_mulVec_eq hH₁ (rightCyclicShift n e₁.1) (rightCyclicShift n e₂.1)).mp
      hshift_C₁
  have hsp : symbolPairSyndrome H₁ (cssFlip e₁) = symbolPairSyndrome H₁ (cssFlip e₂) := by
    rw [symbolPairSyndrome_def, symbolPairSyndrome_def]
    exact Prod.ext hsyn1 hL
  have hsn_mul :
      H₁ *ᵥ neighbourSymbolSyndrome n (cssFlip e₁) =
        H₁ *ᵥ neighbourSymbolSyndrome n (cssFlip e₂) := by
    rw [← transformedCssSyndrome_fst_eq_neighbourSymbolSyndrome,
      ← transformedCssSyndrome_fst_eq_neighbourSymbolSyndrome,
      transformedCssSyndrome_def, transformedCssSyndrome_def, hsyn1, hL]
  have he₁_H' : hammingNorm (neighbourSymbolSyndrome n (cssFlip e₁)) ≤
      ((C₁ : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2 := by
    rwa [neighbourSymbolSyndrome_def]
  have he₂_H' : hammingNorm (neighbourSymbolSyndrome n (cssFlip e₂)) ≤
      ((C₁ : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2 := by
    rwa [neighbourSymbolSyndrome_def]
  have hsn :
      neighbourSymbolSyndrome n (cssFlip e₁) = neighbourSymbolSyndrome n (cssFlip e₂) :=
    eq_of_mulVec_eq_of_hammingNorm_le hH₁ he₁_H' he₂_H' hsn_mul
  have hflip : cssFlip e₁ = cssFlip e₂ :=
    symbolPair_syndrome_neighbour_syndrome_unique hH₁ le_rfl
      ((symplecticWeight_cssFlip e₁).le.trans he₁_sp)
      ((symplecticWeight_cssFlip e₂).le.trans he₂_sp) hsp hsn
  simpa only [cssFlip_cssFlip] using congrArg cssFlip hflip

/-- Two-code CSS self-orthogonality and symbol-pair syndrome error correction for
$C_1^{\perp_{\mathrm{Euc}}} \subseteq C_2 \subseteq C_1$. -/
theorem css_two_codes_selfOrthogonal_and_improvised_css_correction {n : ℕ} {ρ₁ ρ₂ : Type*}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hC₁ : TauCeti.IsCyclicCode C₁)
    (hdual : C₁.euclideanDual ≤ C₂) (hsub : C₂ ≤ C₁)
    {H₁ : Matrix ρ₁ (Fin n) (ZMod 2)} {H₂ : Matrix ρ₂ (Fin n) (ZMod 2)}
    (hH₁ : C₁.IsParityCheckMatrix H₁)
    (hH₂ : TauCeti.LinearCode.IsParityCheckMatrix C₂.euclideanDual H₂) :
    IsSymplecticSelfOrthogonal (cssStabilizer C₁ C₂) ∧
      ∀ e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        symplecticWeight e₁ ≤ (symbolPairMinDist (C₁ : Set (Fin n → ZMod 2)) - 1) / 2 →
        hammingNorm (e₁.2 + rightCyclicShift n e₁.1) ≤
          ((C₁ : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2 →
        symplecticWeight e₂ ≤ (symbolPairMinDist (C₁ : Set (Fin n → ZMod 2)) - 1) / 2 →
        hammingNorm (e₂.2 + rightCyclicShift n e₂.1) ≤
          ((C₁ : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2 →
        twoCodeCssSyndrome H₁ H₂ e₁ = twoCodeCssSyndrome H₁ H₂ e₂ →
        e₁ = e₂ :=
  ⟨isSymplecticSelfOrthogonal_cssStabilizer_iff.mpr hsub,
    fun _ _ he₁_sp he₁_H he₂_sp he₂_H hsyn ↦
      improvised_css_correction_two_codes hC₁ hdual hH₁ hH₂ he₁_sp he₁_H he₂_sp he₂_H hsyn⟩

/-- **Theorem 4 (`\label{improvised CSS correction}`, single-code syndrome form)**: for a binary
cyclic code $C \subseteq \mathbb{F}_2^n$ with parity-check matrix $H$, the CSS syndrome
`(H b, H a)` uniquely identifies every error $e = (a \mid b) \in (\mathbb{F}_2^n)^2$ satisfying
$\mathrm{wt}_{\mathrm{symp}}(a \mid b) \le \lfloor (d_{\mathrm{p}}(C) - 1) / 2 \rfloor$ and
$\mathrm{wt}_{\mathrm{H}}(b + R(a)) \le \lfloor (d_{\mathrm{H}}(C) - 1) / 2 \rfloor$. -/
theorem improvised_css_correction {n : ℕ} {ρ : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hC : TauCeti.IsCyclicCode C)
    {H : Matrix ρ (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    {e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (he₁_sp : symplecticWeight e₁ ≤ (symbolPairMinDist (C : Set (Fin n → ZMod 2)) - 1) / 2)
    (he₁_H : hammingNorm (e₁.2 + rightCyclicShift n e₁.1) ≤
      ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2)
    (he₂_sp : symplecticWeight e₂ ≤ (symbolPairMinDist (C : Set (Fin n → ZMod 2)) - 1) / 2)
    (he₂_H : hammingNorm (e₂.2 + rightCyclicShift n e₂.1) ≤
      ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2)
    (hsyn : cssSyndrome H e₁ = cssSyndrome H e₂) :
    e₁ = e₂ :=
  improvised_css_correction_two_codes hC le_rfl hH
    ((Submodule.euclideanDual_euclideanDual C).symm ▸ hH) he₁_sp he₁_H he₂_sp he₂_H hsyn

/-- Dual-containing CSS self-orthogonality and symbol-pair syndrome error correction for
$C^{\perp_{\mathrm{Euc}}} \subseteq C$. -/
theorem css_selfOrthogonal_and_improvised_css_correction {n : ℕ} {ρ : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hC : TauCeti.IsCyclicCode C) (hdual : C.euclideanDual ≤ C)
    {H : Matrix ρ (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H) :
    IsSymplecticSelfOrthogonal (cssStabilizer C C.euclideanDual) ∧
      ∀ e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        symplecticWeight e₁ ≤ (symbolPairMinDist (C : Set (Fin n → ZMod 2)) - 1) / 2 →
        hammingNorm (e₁.2 + rightCyclicShift n e₁.1) ≤
          ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2 →
        symplecticWeight e₂ ≤ (symbolPairMinDist (C : Set (Fin n → ZMod 2)) - 1) / 2 →
        hammingNorm (e₂.2 + rightCyclicShift n e₂.1) ≤
          ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2 →
        cssSyndrome H e₁ = cssSyndrome H e₂ →
        e₁ = e₂ :=
  ⟨isSymplecticSelfOrthogonal_cssStabilizer_iff.mpr hdual,
    fun _ _ he₁_sp he₁_H he₂_sp he₂_H hsyn ↦
      improvised_css_correction hC hH he₁_sp he₁_H he₂_sp he₂_H hsyn⟩

/-- **Theorem 4 (transformed CSS syndrome form)**: the row-transformed CSS syndrome
$\begin{bmatrix} H & L(H) \\ 0 & H \end{bmatrix} e_{\mathrm{flip}}^T$ uniquely identifies every
error $e = (a \mid b)$ within the symbol-pair and neighbour-error radii. -/
theorem improvised_css_correction_of_transformedCssSyndrome_eq {n : ℕ} {ρ : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hC : TauCeti.IsCyclicCode C)
    {H : Matrix ρ (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    {e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (he₁_sp : symplecticWeight e₁ ≤ (symbolPairMinDist (C : Set (Fin n → ZMod 2)) - 1) / 2)
    (he₁_H : hammingNorm (e₁.2 + rightCyclicShift n e₁.1) ≤
      ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2)
    (he₂_sp : symplecticWeight e₂ ≤ (symbolPairMinDist (C : Set (Fin n → ZMod 2)) - 1) / 2)
    (he₂_H : hammingNorm (e₂.2 + rightCyclicShift n e₂.1) ≤
      ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2)
    (hsyn : transformedCssSyndrome H e₁ = transformedCssSyndrome H e₂) :
    e₁ = e₂ :=
  improvised_css_correction hC hH he₁_sp he₁_H he₂_sp he₂_H
    ((transformedCssSyndrome_eq_iff_cssSyndrome_eq hC hH e₁ e₂).mp hsyn)

/-- **Theorem 4 (genuine Hilbert-space Knill–Laflamme two-code form)**: for a binary cyclic code
$C_1$ and linear code $C_2$ with $C_1^{\perp_{\mathrm{Euc}}} \subseteq C_2 \subseteq C_1$, with
parity-check matrices $H_1$ for $C_1$ and $H_2$ for $C_2^{\perp_{\mathrm{Euc}}}$, any two Pauli
errors $E_1, E_2 \in \mathcal{P}_n$ whose symplectic labels $e_i = \mathrm{repr}(E_i)$ satisfy
$\mathrm{wt}_{\mathrm{symp}}(e_i) \le \lfloor (d_{\mathrm{p}}(C_1) - 1) / 2 \rfloor$ and
$\mathrm{wt}_{\mathrm{H}}(e_i.2 + R(e_i.1)) \le \lfloor (d_{\mathrm{H}}(C_1) - 1) / 2 \rfloor$
satisfy the exact Knill–Laflamme error-correction condition on the canonical Hilbert-space CSS
codespace `QuantumCode.stabilizerCodespace (QuantumCode.cssStabilizerSubgroup H₁ H₂)`. -/
theorem improvised_css_quantum_error_correction_two_codes {n : ℕ} {ρ₁ ρ₂ : Type*}
    [Finite ρ₁] [Finite ρ₂]
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hC₁ : TauCeti.IsCyclicCode C₁)
    (hdual : C₁.euclideanDual ≤ C₂) (hsub : C₂ ≤ C₁)
    {H₁ : Matrix ρ₁ (Fin n) (ZMod 2)} {H₂ : Matrix ρ₂ (Fin n) (ZMod 2)}
    (hH₁ : C₁.IsParityCheckMatrix H₁)
    (hH₂ : TauCeti.LinearCode.IsParityCheckMatrix C₂.euclideanDual H₂)
    {E₁ E₂ : Matrix.pauliGroup (Fin n)}
    (hE₁_sp : QuantumCode.pauliWeight E₁ ≤
      (symbolPairMinDist (C₁ : Set (Fin n → ZMod 2)) - 1) / 2)
    (hE₁_H : hammingNorm ((Matrix.pauliSymplecticRepr E₁).2 +
        rightCyclicShift n (Matrix.pauliSymplecticRepr E₁).1) ≤
      ((C₁ : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2)
    (hE₂_sp : QuantumCode.pauliWeight E₂ ≤
      (symbolPairMinDist (C₁ : Set (Fin n → ZMod 2)) - 1) / 2)
    (hE₂_H : hammingNorm ((Matrix.pauliSymplecticRepr E₂).2 +
        rightCyclicShift n (Matrix.pauliSymplecticRepr E₂).1) ≤
      ((C₁ : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2) :
    let G := QuantumCode.cssStabilizerSubgroup H₁ H₂
    ∃ lam : ℂ, ∀ ψ ∈ QuantumCode.stabilizerCodespace G,
      ∀ φ ∈ QuantumCode.stabilizerCodespace G,
        star ψ ⬝ᵥ ((E₁⁻¹ * E₂).1.1 *ᵥ φ) = lam * (star ψ ⬝ᵥ φ) := by
  cases nonempty_fintype ρ₁
  cases nonempty_fintype ρ₂
  dsimp only
  set G := QuantumCode.cssStabilizerSubgroup H₁ H₂
  have hcss : QuantumCode.IsCSSPair H₁ H₂ :=
    (css_parityCheck_mul_transpose_eq_zero_iff hH₁ hH₂).mpr hsub
  have hstab := QuantumCode.isStabilizerSubgroup_cssStabilizerSubgroup hcss
  by_cases hnorm : E₁⁻¹ * E₂ ∈ Subgroup.normalizer
      (G.subgroupOf (Matrix.pauliGroup (Fin n)) : Set (Matrix.pauliGroup (Fin n)))
  · set E := E₁⁻¹ * E₂
    set e₁ := Matrix.pauliSymplecticRepr E₁
    set e₂ := Matrix.pauliSymplecticRepr E₂
    have hrepr : Matrix.pauliSymplecticRepr E = e₁ + e₂ := by
      have hinv : Matrix.pauliSymplecticRepr E₁⁻¹ = e₁ := by
        have h0 := Matrix.pauliSymplecticRepr_mul E₁⁻¹ E₁
        rw [inv_mul_cancel, Matrix.pauliSymplecticRepr_one] at h0
        ext i
        · exact CharTwo.add_eq_zero.mp (congrFun (congrArg Prod.fst h0) i).symm
        · exact CharTwo.add_eq_zero.mp (congrFun (congrArg Prod.snd h0) i).symm
      rw [show E = E₁⁻¹ * E₂ from rfl, Matrix.pauliSymplecticRepr_mul, hinv]
    have hcomm := hstab.mem_normalizer_iff_commute.mp hnorm
    have hsyn1 : H₁ *ᵥ e₁.2 = H₁ *ᵥ e₂.2 := by
      ext i
      have hmemX : Matrix.pauliOpUnitary (H₁.row i) 0 ∈ G :=
        (QuantumCode.mem_cssStabilizerSubgroup_iff hcss).mpr
          ⟨H₁.row i,
            by rw [Matrix.generatedBy_eq_span_rows]; exact Submodule.subset_span ⟨i, rfl⟩,
            0, H₂.generatedBy.zero_mem, rfl⟩
      have hci : Commute E ⟨Matrix.pauliOpUnitary (H₁.row i) 0,
          Matrix.pauliOpUnitary_mem_pauliGroup (H₁.row i) 0⟩ :=
        Subtype.ext (hcomm _ hmemX)
      have hp := (Matrix.mem_pauliGroup_comm_iff _ _).mp hci
      rw [hrepr, Matrix.pauliSymplecticRepr_pauliOp, QuantumCode.symplecticPairing_def] at hp
      have hp' : H₁.row i ⬝ᵥ (e₁.2 + e₂.2) = 0 := by
        simpa [dotProduct_comm] using hp
      have hadd : (H₁ *ᵥ e₁.2) i + (H₁ *ᵥ e₂.2) i = 0 := by
        simpa [Matrix.mulVec, Matrix.row, dotProduct_add] using hp'
      exact CharTwo.add_eq_zero.mp hadd
    have hsyn2 : H₂ *ᵥ e₁.1 = H₂ *ᵥ e₂.1 := by
      ext j
      have hmemZ : Matrix.pauliOpUnitary 0 (H₂.row j) ∈ G :=
        (QuantumCode.mem_cssStabilizerSubgroup_iff hcss).mpr
          ⟨0, H₁.generatedBy.zero_mem, H₂.row j,
            by rw [Matrix.generatedBy_eq_span_rows]; exact Submodule.subset_span ⟨j, rfl⟩, rfl⟩
      have hcj : Commute E ⟨Matrix.pauliOpUnitary 0 (H₂.row j),
          Matrix.pauliOpUnitary_mem_pauliGroup 0 (H₂.row j)⟩ :=
        Subtype.ext (hcomm _ hmemZ)
      have hp := (Matrix.mem_pauliGroup_comm_iff _ _).mp hcj
      rw [hrepr, Matrix.pauliSymplecticRepr_pauliOp, QuantumCode.symplecticPairing_def] at hp
      have hp' : H₂.row j ⬝ᵥ (e₁.1 + e₂.1) = 0 := by
        simpa [dotProduct_comm] using hp
      have hadd : (H₂ *ᵥ e₁.1) j + (H₂ *ᵥ e₂.1) j = 0 := by
        simpa [Matrix.mulVec, Matrix.row, dotProduct_add] using hp'
      exact CharTwo.add_eq_zero.mp hadd
    have he₁_sp : symplecticWeight e₁ ≤
        (symbolPairMinDist (C₁ : Set (Fin n → ZMod 2)) - 1) / 2 := by
      rwa [← pauliSymplecticWeight_eq_symplecticWeight, ← QuantumCode.pauliWeight_def]
    have he₂_sp : symplecticWeight e₂ ≤
        (symbolPairMinDist (C₁ : Set (Fin n → ZMod 2)) - 1) / 2 := by
      rwa [← pauliSymplecticWeight_eq_symplecticWeight, ← QuantumCode.pauliWeight_def]
    have heq : e₁ = e₂ :=
      improvised_css_correction_two_codes hC₁ hdual hH₁ hH₂ he₁_sp hE₁_H he₂_sp hE₂_H
        (Prod.ext hsyn1 hsyn2)
    have hrepr0 : Matrix.pauliSymplecticRepr E = (0, 0) := by
      rw [hrepr, heq]
      ext i
      · exact CharTwo.add_self_eq_zero _
      · exact CharTwo.add_self_eq_zero _
    refine ⟨Complex.I ^ (Matrix.pauliPhase E).val, fun ψ _ φ _ ↦ ?_⟩
    have hEmat := Matrix.pauliGroup_coe_eq_phase_smul_pauliOp E
    have hfst : (Matrix.pauliSymplecticRepr E).1 = 0 := congrArg Prod.fst hrepr0
    have hsnd : (Matrix.pauliSymplecticRepr E).2 = 0 := congrArg Prod.snd hrepr0
    change star ψ ⬝ᵥ (E.1.1 *ᵥ φ) = _
    rw [hEmat, hfst, hsnd, Matrix.pauliOp_zero_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  · refine ⟨0, fun ψ hψ φ hφ ↦ ?_⟩
    rw [zero_mul]
    exact QuantumCode.error_detection_stabilizerCodespace hstab hnorm hψ hφ

/-- **Theorem 4 (genuine Hilbert-space Knill–Laflamme single-code form)**: specialization of
`improvised_css_quantum_error_correction_two_codes` to a dual-containing binary cyclic code
$C^{\perp_{\mathrm{Euc}}} \subseteq C$ with parity-check matrix $H$. -/
theorem improvised_css_quantum_error_correction {n : ℕ} {ρ : Type*} [Finite ρ]
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hC : TauCeti.IsCyclicCode C) (hdual : C.euclideanDual ≤ C)
    {H : Matrix ρ (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    {E₁ E₂ : Matrix.pauliGroup (Fin n)}
    (hE₁_sp : QuantumCode.pauliWeight E₁ ≤
      (symbolPairMinDist (C : Set (Fin n → ZMod 2)) - 1) / 2)
    (hE₁_H : hammingNorm ((Matrix.pauliSymplecticRepr E₁).2 +
        rightCyclicShift n (Matrix.pauliSymplecticRepr E₁).1) ≤
      ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2)
    (hE₂_sp : QuantumCode.pauliWeight E₂ ≤
      (symbolPairMinDist (C : Set (Fin n → ZMod 2)) - 1) / 2)
    (hE₂_H : hammingNorm ((Matrix.pauliSymplecticRepr E₂).2 +
        rightCyclicShift n (Matrix.pauliSymplecticRepr E₂).1) ≤
      ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2) :
    let G := QuantumCode.cssStabilizerSubgroup H H
    ∃ lam : ℂ, ∀ ψ ∈ QuantumCode.stabilizerCodespace G,
      ∀ φ ∈ QuantumCode.stabilizerCodespace G,
        star ψ ⬝ᵥ ((E₁⁻¹ * E₂).1.1 *ᵥ φ) = lam * (star ψ ⬝ᵥ φ) :=
  improvised_css_quantum_error_correction_two_codes hC le_rfl hdual hH
    ((Submodule.euclideanDual_euclideanDual C).symm ▸ hH) hE₁_sp hE₁_H hE₂_sp hE₂_H

/-! ### 3. Bit-flip and phase-flip inclusion and combined-error counterexample (Erratum #3) -/

private lemma symplecticWeight_fst_zero {n : ℕ} (a : Fin n → ZMod 2) :
    symplecticWeight (a, (0 : Fin n → ZMod 2)) = hammingNorm a := by
  rw [symplecticWeight_eq_card_filter, hammingNorm]
  congr 1
  ext i
  simp [Prod.mk.injEq]

private lemma symplecticWeight_snd_zero {n : ℕ} (b : Fin n → ZMod 2) :
    symplecticWeight ((0 : Fin n → ZMod 2), b) = hammingNorm b := by
  rw [symplecticWeight_comm, symplecticWeight_fst_zero]

/-- Every pure bit-flip error $(x \mid 0)$ with
$\mathrm{wt}_{\mathrm{H}}(x) \le \lfloor (d_{\mathrm{H}}(C) - 1) / 2 \rfloor$ satisfies both the
symplectic symbol-pair radius bound and the neighbour-error Hamming radius bound of the CSS
symbol-pair decoder. -/
theorem bitFlip_satisfies_improvised_css_bounds {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) {x : Fin n → ZMod 2}
    (hx : hammingNorm x ≤ ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2) :
    symplecticWeight (x, (0 : Fin n → ZMod 2)) ≤
        (symbolPairMinDist (C : Set (Fin n → ZMod 2)) - 1) / 2 ∧
      hammingNorm ((0 : Fin n → ZMod 2) + rightCyclicShift n x) ≤
        ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2 := by
  have hd : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤
      symbolPairMinDist (C : Set (Fin n → ZMod 2)) :=
    hammingMinDist_le_symbolPairMinDist (C : Set (Fin n → ZMod 2))
  refine ⟨?_, ?_⟩
  · rw [symplecticWeight_fst_zero]
    omega
  · rw [zero_add, hammingNorm_rightCyclicShift]
    exact hx

/-- Every pure phase-flip error $(0 \mid z)$ with
$\mathrm{wt}_{\mathrm{H}}(z) \le \lfloor (d_{\mathrm{H}}(C) - 1) / 2 \rfloor$ satisfies both the
symplectic symbol-pair radius bound and the neighbour-error Hamming radius bound of the CSS
symbol-pair decoder. -/
theorem phaseFlip_satisfies_improvised_css_bounds {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) {z : Fin n → ZMod 2}
    (hz : hammingNorm z ≤ ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2) :
    symplecticWeight ((0 : Fin n → ZMod 2), z) ≤
        (symbolPairMinDist (C : Set (Fin n → ZMod 2)) - 1) / 2 ∧
      hammingNorm (z + rightCyclicShift n (0 : Fin n → ZMod 2)) ≤
        ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2 := by
  have hd : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤
      symbolPairMinDist (C : Set (Fin n → ZMod 2)) :=
    hammingMinDist_le_symbolPairMinDist (C : Set (Fin n → ZMod 2))
  refine ⟨?_, ?_⟩
  · rw [symplecticWeight_snd_zero]
    omega
  · rw [map_zero, add_zero]
    exact hz

/-- Combining `bitFlip_satisfies_improvised_css_bounds`,
`phaseFlip_satisfies_improvised_css_bounds`, `improvised_css_correction`, and
`folklore_css_syndrome_correction`: every error $e = (a \mid b)$ of symplectic weight at most
$\lfloor (d_{\mathrm{H}}(C) - 1) / 2 \rfloor$ is uniquely identified by its CSS syndrome. -/
theorem improvised_css_correction_of_symplecticWeight_le_hamming_radius {n : ℕ} {ρ : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hC : TauCeti.IsCyclicCode C)
    {H : Matrix ρ (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    {e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (he₁ : symplecticWeight e₁ ≤ ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2)
    (he₂ : symplecticWeight e₂ ≤ ((C : Set (Fin n → ZMod 2)).hammingMinDist - 1) / 2)
    (hsyn : cssSyndrome H e₁ = cssSyndrome H e₂) :
    e₁ = e₂ := by
  have h1 : H *ᵥ e₁.2 = H *ᵥ e₂.2 := (Prod.mk.injEq _ _ _ _).mp hsyn |>.1
  have h2 : H *ᵥ e₁.1 = H *ᵥ e₂.1 := (Prod.mk.injEq _ _ _ _).mp hsyn |>.2
  refine folklore_css_syndrome_correction H H
    (fun a₁ a₂ ha₁ ha₂ hsyn_a ↦ ?_)
    (fun b₁ b₂ hb₁ hb₂ hsyn_b ↦ ?_)
    he₁ he₂ h1 h2
  · have hb₁ := bitFlip_satisfies_improvised_css_bounds C ha₁
    have hb₂ := bitFlip_satisfies_improvised_css_bounds C ha₂
    exact congrArg Prod.fst
      (improvised_css_correction hC hH hb₁.1 hb₁.2 hb₂.1 hb₂.2 (Prod.ext rfl hsyn_a))
  · have hp₁ := phaseFlip_satisfies_improvised_css_bounds C hb₁
    have hp₂ := phaseFlip_satisfies_improvised_css_bounds C hb₂
    exact congrArg Prod.snd
      (improvised_css_correction hC hH hp₁.1 hp₁.2 hp₂.1 hp₂.2 (Prod.ext hsyn_b rfl))

/-- **Counterexample to the literal combined-error neighbour-weight assertion (Erratum #3)**: for
the binary cyclic $[7, 4, 3]$ Hamming code $C$, the single-qubit combined error
$e = (1000000 \mid 1000000)$ has $\mathrm{wt}_{\mathrm{symp}}(e) = 1 \le
\lfloor (d_{\mathrm{H}}(C) - 1) / 2 \rfloor = 1$, but its neighbour error $z + R(x)$ has Hamming
weight $2 > \lfloor (d_{\mathrm{H}}(C) - 1) / 2 \rfloor = 1$. -/
theorem combined_error_neighbour_weight_counterexample_hamming743 :
    symplecticWeight hamming743SingleYError = 1 ∧
      symplecticWeight hamming743SingleYError ≤
        ((hamming743Code : Set (Fin 7 → ZMod 2)).hammingMinDist - 1) / 2 ∧
      ¬ (hammingNorm
          (hamming743SingleYError.2 + rightCyclicShift 7 hamming743SingleYError.1) ≤
        ((hamming743Code : Set (Fin 7 → ZMod 2)).hammingMinDist - 1) / 2) := by
  have hwt : symplecticWeight hamming743SingleYError = 1 := by
    rw [symplecticWeight_eq_card_filter, hamming743SingleYError_def]
    decide
  have hneigh :
      hammingNorm (hamming743SingleYError.2 + rightCyclicShift 7 hamming743SingleYError.1) =
        2 := by
    rw [rightCyclicShift_def, hammingNorm_neighbour_hamming743SingleYError]
  rw [hwt, hneigh, hammingMinDist_hamming743Code]
  decide

/-! ### 4. End-to-end `[7, 4, 3]` / `[7, 4, 5]` cyclic Hamming illustration & Erratum #1 witness -/

/-- The minimum symbol-pair distance of `hamming743Code` is `5`:
$d_{\mathrm{p}}(C) = 5$. -/
theorem symbolPairMinDist_hamming743Code :
    symbolPairMinDist (hamming743Code : Set (Fin 7 → ZMod 2)) = 5 := by
  rw [symbolPairMinDist_def, bSymbolMinDist_two_hamming743Code]

/-- The concrete paired error $(x \mid y) = (1100000 \mid 0100000)$ has symplectic weight `2`:
$\mathrm{wt}_{\mathrm{symp}}(x \mid y) = 2$. -/
@[simp]
theorem symplecticWeight_hamming743ExampleError :
    symplecticWeight hamming743ExampleError = 2 := by
  rw [symplecticWeight_eq_card_filter, hamming743ExampleError_def, hamming743ExampleX_def,
    hamming743ExampleY_def]
  decide

/-- The concrete paired error $(x \mid y) = (1100000 \mid 0100000)$ satisfies both bounds of the
symbol-pair CSS decoder ($\mathrm{wt}_{\mathrm{symp}}(x \mid y) = 2 \le
\lfloor (d_{\mathrm{p}}(C) - 1) / 2 \rfloor = 2$ and $\mathrm{wt}_{\mathrm{H}}(y + R(x)) = 1 \le
\lfloor (d_{\mathrm{H}}(C) - 1) / 2 \rfloor = 1$), while strictly exceeding the classical CSS
Hamming correction radius $\lfloor (d_{\mathrm{H}}(C) - 1) / 2 \rfloor = 1$. -/
theorem hamming743ExampleError_satisfies_improvised_css_bounds :
    symplecticWeight hamming743ExampleError ≤
        (symbolPairMinDist (hamming743Code : Set (Fin 7 → ZMod 2)) - 1) / 2 ∧
      hammingNorm (hamming743ExampleError.2 + rightCyclicShift 7 hamming743ExampleError.1) ≤
        ((hamming743Code : Set (Fin 7 → ZMod 2)).hammingMinDist - 1) / 2 ∧
      ((hamming743Code : Set (Fin 7 → ZMod 2)).hammingMinDist - 1) / 2 <
        symplecticWeight hamming743ExampleError := by
  have hneigh :
      hammingNorm (hamming743ExampleError.2 + rightCyclicShift 7 hamming743ExampleError.1) =
        1 := by
    rw [hamming743ExampleError_def, rightCyclicShift_def,
      hammingNorm_neighbour_hamming743ExampleError]
  rw [symplecticWeight_hamming743ExampleError, symbolPairMinDist_hamming743Code,
    hammingMinDist_hamming743Code, hneigh]
  decide

/-- **End-to-end unique decodability of the weight-`2` error `(1100000 | 0100000)` on the
`[7, 4, 3]` / `[7, 4, 5]` cyclic Hamming CSS code**: any error $e \in (\mathbb{F}_2^7)^2$ within
the symbol-pair CSS decoder bounds that has the same CSS syndrome under
`hamming743ParityCheckMatrix` as `hamming743ExampleError` is equal to `hamming743ExampleError`. -/
theorem hamming743_improvised_css_correction_unique
    {e : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)}
    (he_sp : symplecticWeight e ≤
      (symbolPairMinDist (hamming743Code : Set (Fin 7 → ZMod 2)) - 1) / 2)
    (he_H : hammingNorm (e.2 + rightCyclicShift 7 e.1) ≤
      ((hamming743Code : Set (Fin 7 → ZMod 2)).hammingMinDist - 1) / 2)
    (hsyn : cssSyndrome hamming743ParityCheckMatrix e =
      cssSyndrome hamming743ParityCheckMatrix hamming743ExampleError) :
    e = hamming743ExampleError :=
  (css_selfOrthogonal_and_improvised_css_correction isCyclicCode_hamming743Code
    euclideanDual_hamming743Code_le isParityCheckMatrix_hamming743ParityCheckMatrix).2
    e hamming743ExampleError he_sp he_H
    hamming743ExampleError_satisfies_improvised_css_bounds.1
    hamming743ExampleError_satisfies_improvised_css_bounds.2.1 hsyn

/-- **Joint non-vacuity and Steane `[[7, 1, ≥ 3]]` CSS parameters of `hamming743Code`**:
the CSS stabilizer code associated to $(C, C^{\perp_{\mathrm{Euc}}})$ for $C =$ `hamming743Code` is
symplectic self-orthogonal of stabilizer dimension $6$, encodes $1$ logical qubit, and has
symplectic minimum distance at least $3$. -/
theorem hamming743_css_stabilizer_parameters :
    let S := cssStabilizer hamming743Code hamming743Code.euclideanDual
    IsSymplecticSelfOrthogonal S ∧
      Module.finrank (ZMod 2) S = 6 ∧
      7 - Module.finrank (ZMod 2) S = 1 ∧
      3 ≤ symplecticCodeDist S := by
  dsimp only
  have hlt : hamming743Code.euclideanDual < hamming743Code := by
    refine lt_of_le_of_ne euclideanDual_hamming743Code_le fun heq ↦ ?_
    have hdim :
        Module.finrank (ZMod 2) hamming743Code.euclideanDual =
          Module.finrank (ZMod 2) hamming743Code :=
      congrArg (fun T : Submodule (ZMod 2) (Fin 7 → ZMod 2) ↦ Module.finrank (ZMod 2) T) heq
    rw [finrank_euclideanDual_hamming743Code, finrank_hamming743Code] at hdim
    omega
  have hcss := css_correction (k₁ := 4) (k₂ := 3) euclideanDual_hamming743Code_le
    finrank_hamming743Code
    (by rw [Submodule.euclideanDual_euclideanDual, finrank_hamming743Code])
  refine ⟨hcss.1, hcss.2.1, hcss.2.2.1, ?_⟩
  have hd := hcss.2.2.2.2 hlt
  simpa only [Submodule.euclideanDual_euclideanDual, hammingMinDist_hamming743Code,
    min_self] using hd

/-- **Concrete Steane `[[7, 1, 3]]` Hilbert-space witness and Erratum #1 counterexample**:
for $C_1 = \mathrm{hamming743Code}$ ($n = 7, k_1 = 4, d_{\mathrm{H}} = 3$) and
$C_2 = C_1^{\perp_{\mathrm{Euc}}}$ ($k_2 = 3$), the genuine Hilbert-space CSS stabilizer subgroup
$G = \mathrm{QuantumCode.cssStabilizerSubgroup}\ H\ H$ has $|G| = 2^6$, true codespace dimension
$\dim_{\mathbb{C}} C(G) = 2^1 = 2 \ne 2^{n + k_2 - k_1} = 2^6$ (refuting the typographical
$[[n, n + k_2 - k_1, \dots]]$ formula in Theorem 2 / `introduction.tex:72–76`), and minimum
distance at least `3`. -/
theorem hamming743_css_codespace_dim_counterexample :
    let G := QuantumCode.cssStabilizerSubgroup
      hamming743ParityCheckMatrix hamming743ParityCheckMatrix
    QuantumCode.IsStabilizerSubgroup G ∧
      Nat.card G = 2 ^ 6 ∧
      Module.finrank ℂ (QuantumCode.stabilizerCodespace G) = 2 ^ 1 ∧
      Module.finrank ℂ (QuantumCode.stabilizerCodespace G) ≠ 2 ^ (7 + 3 - 4) ∧
      3 ≤ QuantumCode.stabilizerMinDist G := by
  dsimp only
  have hlt : hamming743Code.euclideanDual < hamming743Code := by
    refine lt_of_le_of_ne euclideanDual_hamming743Code_le fun heq ↦ ?_
    have hdim :
        Module.finrank (ZMod 2) hamming743Code.euclideanDual =
          Module.finrank (ZMod 2) hamming743Code :=
      congrArg (fun T : Submodule (ZMod 2) (Fin 7 → ZMod 2) ↦ Module.finrank (ZMod 2) T) heq
    rw [finrank_euclideanDual_hamming743Code, finrank_hamming743Code] at hdim
    omega
  have hH₂ : TauCeti.LinearCode.IsParityCheckMatrix hamming743Code.euclideanDual.euclideanDual
      hamming743ParityCheckMatrix := by
    rw [Submodule.euclideanDual_euclideanDual]
    exact isParityCheckMatrix_hamming743ParityCheckMatrix
  have hq := css_quantum_code_parameters (k₁ := 4) (k₂ := 3) euclideanDual_hamming743Code_le
    finrank_hamming743Code
    (by rw [Submodule.euclideanDual_euclideanDual, finrank_hamming743Code])
    (hk₂_le := by omega)
    isParityCheckMatrix_hamming743ParityCheckMatrix hH₂
  refine ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1, ?_, ?_⟩
  · rw [hq.2.2.2.1]
    norm_num
  · have hd := hq.2.2.2.2 hlt
    simpa only [Submodule.euclideanDual_euclideanDual, hammingMinDist_hamming743Code,
      min_self] using hd

end

end Papers.arxiv_2409_10979
