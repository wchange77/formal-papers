module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, "Diagonalization
   of skew-Hermitian dual quaternion matrices and $\phi$-Hermitian dual quaternion matrices",
   arXiv:2610.14692, https://arxiv.org/abs/2610.14692. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AutonneTakagi
public import PaperLib.LinearAlgebra.Quaternion.DualSpectral
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum

import TauCeti.Algebra.Quaternion.ComplexSubfield

/-!
# Preliminaries for Skew-Hermitian and $\phi$-Hermitian Dual Quaternion Matrices

This module establishes the foundational definitions and auxiliary lemmas from Sections 2 and 3 of
Cailing Yao and Bingzhe Hou, *Diagonalization of skew-Hermitian dual quaternion matrices and
$\phi$-Hermitian dual quaternion matrices* (`arXiv:2610.14692`).

## Main declarations

* `Papers.arxiv_2610_14692.quatI`, `Papers.arxiv_2610_14692.quatJ`,
  `Papers.arxiv_2610_14692.quatK`, `Papers.arxiv_2610_14692.dualQuatI`,
  `Papers.arxiv_2610_14692.dualQuatJ`, `Papers.arxiv_2610_14692.dualQuatK`,
  `Papers.arxiv_2610_14692.dualQuatIEps`, `Papers.arxiv_2610_14692.dualQuatJEps`:
  standard quaternion and dual-quaternion imaginary units.
* `Papers.arxiv_2610_14692.unitQuatSphere`, `Papers.arxiv_2610_14692.unitPureImagQuatSphere`,
  `Papers.arxiv_2610_14692.nonrealNonpureUnitQuatSphere`,
  `Papers.arxiv_2610_14692.unitQuatSphere_trichotomy`: the unit quaternion $3$-sphere
  $\mathbb{S}^3$, the pure imaginary unit sphere $\mathbb{S}$, and the complement
  $\mathbb{S}' = \mathbb{S}^3 \setminus (\mathbb{S} \cup \{\pm 1\})$.
* `Papers.arxiv_2610_14692.complexMatToQuat`,
  `Papers.arxiv_2610_14692.isSymm_iff_quatJ_smul_skewHermitian`,
  `Papers.arxiv_2610_14692.complexMatToQuat_mul_quatJ_eq_quatJ_mul_map_star`:
  decomposition $Q = M + \boldsymbol{j} N$ of quaternion matrices into complex blocks,
  symmetry criterion for $\boldsymbol{j} N$, and the commutation identity
  $C \boldsymbol{j} = \boldsymbol{j} \overline{C}$.
* `Papers.arxiv_2610_14692.exists_quatUnitary_conj_eq_iff_re_eq_and_norm_eq`,
  `Papers.arxiv_2610_14692.exists_dualQuatUnitary_conj_mem_dualComplex`:
  unitary equivalence of quaternions and reduction of $a \boldsymbol{i} + (b \boldsymbol{i} +
  c \boldsymbol{j})\varepsilon$ to dual complex form.
* `Papers.arxiv_2610_14692.exists_quatUnitary_skewHermitian_blockDiag`,
  `Papers.arxiv_2610_14692.exists_complexUnitary_autonneTakagi`,
  `Papers.arxiv_2610_14692.mem_unitary_dualQuat_iff`: block-diagonal skew-Hermitian
  quaternionic spectral form, complex Autonne--Takagi factorization, and dual-quaternion unitary
  characterization.

## Source correspondence

* `DiagonalizationofskewHermitiandual.tex` (`arXiv:2610.14692`):
  - Section 2 (`Preliminaries`): `unitQuatSphere`, `unitPureImagQuatSphere`,
    `nonrealNonpureUnitQuatSphere`, `unitQuatSphere_trichotomy`.
  - Lemma 3.1: `isSymm_iff_quatJ_smul_skewHermitian`.
  - Lemma 3.2: `exists_quatUnitary_skewHermitian_blockDiag`.
  - Lemma 3.3: `exists_complexUnitary_autonneTakagi`.
  - Lemma 3.4: `complexMatToQuat_mul_quatJ_eq_quatJ_mul_map_star`.
  - Lemma 3.5: `exists_quatUnitary_conj_eq_iff_re_eq_and_norm_eq`.
  - Lemma 3.6: `exists_dualQuatUnitary_conj_eq_of_fst_eq_zero`,
    `exists_dualQuatUnitary_conj_eq_of_fst_ne_zero`,
    `exists_dualQuatUnitary_conj_mem_dualComplex`.
  - Lemma 3.7: `mem_unitary_dualQuat_iff`.

## Formalization Notes

None.
-/

public section

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix

namespace Papers.arxiv_2610_14692

/-! ### 1. Quaternion and dual-quaternion imaginary units -/

section Units

/-- Standard quaternion imaginary unit $\boldsymbol{i} \in \mathbb{H}$. -/
@[expose] def quatI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- Standard quaternion imaginary unit $\boldsymbol{j} \in \mathbb{H}$. -/
@[expose] def quatJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- Standard quaternion imaginary unit $\boldsymbol{k} \in \mathbb{H}$. -/
@[expose] def quatK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- Standard dual-quaternion imaginary unit
$\boldsymbol{i} \in \mathbb{H}[\mathbb{R}[\varepsilon]]$. -/
@[expose] def dualQuatI : ℍ[ℝ[ε]] := ⟨0, 1, 0, 0⟩

/-- Standard dual-quaternion imaginary unit
$\boldsymbol{j} \in \mathbb{H}[\mathbb{R}[\varepsilon]]$. -/
@[expose] def dualQuatJ : ℍ[ℝ[ε]] := ⟨0, 0, 1, 0⟩

/-- Standard dual-quaternion imaginary unit
$\boldsymbol{k} \in \mathbb{H}[\mathbb{R}[\varepsilon]]$. -/
@[expose] def dualQuatK : ℍ[ℝ[ε]] := ⟨0, 0, 0, 1⟩

/-- Infinitesimal dual-quaternion unit
$\boldsymbol{i}\varepsilon \in \mathbb{H}[\mathbb{R}[\varepsilon]]$. -/
@[expose] def dualQuatIEps : ℍ[ℝ[ε]] := ⟨0, inr 1, 0, 0⟩

/-- Infinitesimal dual-quaternion unit
$\boldsymbol{j}\varepsilon \in \mathbb{H}[\mathbb{R}[\varepsilon]]$. -/
@[expose] def dualQuatJEps : ℍ[ℝ[ε]] := ⟨0, 0, inr 1, 0⟩

@[simp] theorem quatI_re : quatI.re = 0 := rfl
@[simp] theorem quatI_imI : quatI.imI = 1 := rfl
@[simp] theorem quatI_imJ : quatI.imJ = 0 := rfl
@[simp] theorem quatI_imK : quatI.imK = 0 := rfl

@[simp] theorem quatJ_re : quatJ.re = 0 := rfl
@[simp] theorem quatJ_imI : quatJ.imI = 0 := rfl
@[simp] theorem quatJ_imJ : quatJ.imJ = 1 := rfl
@[simp] theorem quatJ_imK : quatJ.imK = 0 := rfl

@[simp] theorem quatK_re : quatK.re = 0 := rfl
@[simp] theorem quatK_imI : quatK.imI = 0 := rfl
@[simp] theorem quatK_imJ : quatK.imJ = 0 := rfl
@[simp] theorem quatK_imK : quatK.imK = 1 := rfl

@[simp] theorem dualQuatI_re : dualQuatI.re = 0 := rfl
@[simp] theorem dualQuatI_imI : dualQuatI.imI = 1 := rfl
@[simp] theorem dualQuatI_imJ : dualQuatI.imJ = 0 := rfl
@[simp] theorem dualQuatI_imK : dualQuatI.imK = 0 := rfl

@[simp] theorem dualQuatJ_re : dualQuatJ.re = 0 := rfl
@[simp] theorem dualQuatJ_imI : dualQuatJ.imI = 0 := rfl
@[simp] theorem dualQuatJ_imJ : dualQuatJ.imJ = 1 := rfl
@[simp] theorem dualQuatJ_imK : dualQuatJ.imK = 0 := rfl

@[simp] theorem dualQuatK_re : dualQuatK.re = 0 := rfl
@[simp] theorem dualQuatK_imI : dualQuatK.imI = 0 := rfl
@[simp] theorem dualQuatK_imJ : dualQuatK.imJ = 0 := rfl
@[simp] theorem dualQuatK_imK : dualQuatK.imK = 1 := rfl

@[simp] theorem dualQuatIEps_re : dualQuatIEps.re = 0 := rfl
@[simp] theorem dualQuatIEps_imI : dualQuatIEps.imI = inr 1 := rfl
@[simp] theorem dualQuatIEps_imJ : dualQuatIEps.imJ = 0 := rfl
@[simp] theorem dualQuatIEps_imK : dualQuatIEps.imK = 0 := rfl

@[simp] theorem dualQuatJEps_re : dualQuatJEps.re = 0 := rfl
@[simp] theorem dualQuatJEps_imI : dualQuatJEps.imI = 0 := rfl
@[simp] theorem dualQuatJEps_imJ : dualQuatJEps.imJ = inr 1 := rfl
@[simp] theorem dualQuatJEps_imK : dualQuatJEps.imK = 0 := rfl

@[simp] theorem ofComplex_I : Quaternion.ofComplex Complex.I = quatI := by
  ext <;> simp [Quaternion.coe_ofComplex, Quaternion.coeComplex, quatI]

@[simp] theorem quatI_mul_quatI : quatI * quatI = -1 := by ext <;> simp [quatI]
@[simp] theorem quatJ_mul_quatJ : quatJ * quatJ = -1 := by ext <;> simp [quatJ]
@[simp] theorem quatK_mul_quatK : quatK * quatK = -1 := by ext <;> simp [quatK]
@[simp] theorem quatI_mul_quatJ : quatI * quatJ = quatK := by ext <;> simp [quatI, quatJ, quatK]
@[simp] theorem quatJ_mul_quatI : quatJ * quatI = -quatK := by ext <;> simp [quatI, quatJ, quatK]
@[simp] theorem quatI_mul_quatK : quatI * quatK = -quatJ := by ext <;> simp [quatI, quatJ, quatK]
@[simp] theorem quatK_mul_quatI : quatK * quatI = quatJ := by ext <;> simp [quatI, quatJ, quatK]
@[simp] theorem quatJ_mul_quatK : quatJ * quatK = quatI := by ext <;> simp [quatI, quatJ, quatK]
@[simp] theorem quatK_mul_quatJ : quatK * quatJ = -quatI := by ext <;> simp [quatI, quatJ, quatK]
@[simp] theorem star_quatI : star quatI = -quatI := by ext <;> simp [quatI]
@[simp] theorem star_quatJ : star quatJ = -quatJ := by ext <;> simp [quatJ]
@[simp] theorem star_quatK : star quatK = -quatK := by ext <;> simp [quatK]

@[simp] theorem dualQuatI_mul_dualQuatI : dualQuatI * dualQuatI = -1 := by
  ext <;> simp [dualQuatI]
@[simp] theorem dualQuatJ_mul_dualQuatJ : dualQuatJ * dualQuatJ = -1 := by
  ext <;> simp [dualQuatJ]
@[simp] theorem dualQuatK_mul_dualQuatK : dualQuatK * dualQuatK = -1 := by
  ext <;> simp [dualQuatK]
@[simp] theorem dualQuatI_mul_dualQuatJ : dualQuatI * dualQuatJ = dualQuatK := by
  ext <;> simp [dualQuatI, dualQuatJ, dualQuatK]
@[simp] theorem dualQuatJ_mul_dualQuatI : dualQuatJ * dualQuatI = -dualQuatK := by
  ext <;> simp [dualQuatI, dualQuatJ, dualQuatK]
@[simp] theorem dualQuatI_mul_dualQuatK : dualQuatI * dualQuatK = -dualQuatJ := by
  ext <;> simp [dualQuatI, dualQuatJ, dualQuatK]
@[simp] theorem dualQuatK_mul_dualQuatI : dualQuatK * dualQuatI = dualQuatJ := by
  ext <;> simp [dualQuatI, dualQuatJ, dualQuatK]
@[simp] theorem dualQuatJ_mul_dualQuatK : dualQuatJ * dualQuatK = dualQuatI := by
  ext <;> simp [dualQuatI, dualQuatJ, dualQuatK]
@[simp] theorem dualQuatK_mul_dualQuatJ : dualQuatK * dualQuatJ = -dualQuatI := by
  ext <;> simp [dualQuatI, dualQuatJ, dualQuatK]
@[simp] theorem star_dualQuatI : star dualQuatI = -dualQuatI := by ext <;> simp [dualQuatI]
@[simp] theorem star_dualQuatJ : star dualQuatJ = -dualQuatJ := by ext <;> simp [dualQuatJ]
@[simp] theorem star_dualQuatK : star dualQuatK = -dualQuatK := by ext <;> simp [dualQuatK]
@[simp] theorem star_dualQuatIEps : star dualQuatIEps = -dualQuatIEps := by
  ext <;> simp [dualQuatIEps]
@[simp] theorem star_dualQuatJEps : star dualQuatJEps = -dualQuatJEps := by
  ext <;> simp [dualQuatJEps]

/-- Primal part of `Quaternion.dualNumberEquiv.symm (a, b)`. -/
@[simp] theorem fst_dualNumberEquiv_symm (a b : ℍ[ℝ]) :
    (Quaternion.dualNumberEquiv (Quaternion.dualNumberEquiv.symm (a, b))).fst = a := rfl

/-- Infinitesimal part of `Quaternion.dualNumberEquiv.symm (a, b)`. -/
@[simp] theorem snd_dualNumberEquiv_symm (a b : ℍ[ℝ]) :
    (Quaternion.dualNumberEquiv (Quaternion.dualNumberEquiv.symm (a, b))).snd = b := rfl

/-- Star of `Quaternion.dualNumberEquiv.symm (a, b)`. -/
@[simp] theorem star_dualNumberEquiv_symm (a b : ℍ[ℝ]) :
    star (Quaternion.dualNumberEquiv.symm (a, b)) =
      Quaternion.dualNumberEquiv.symm (star a, star b) := by
  apply Quaternion.dualNumberEquiv.injective
  ext <;> simp <;> rfl

/-- Product of two `Quaternion.dualNumberEquiv.symm` elements. -/
@[simp] theorem dualNumberEquiv_symm_mul_dualNumberEquiv_symm (a₁ b₁ a₂ b₂ : ℍ[ℝ]) :
    Quaternion.dualNumberEquiv.symm (a₁, b₁) * Quaternion.dualNumberEquiv.symm (a₂, b₂) =
      Quaternion.dualNumberEquiv.symm (a₁ * a₂, a₁ * b₂ + b₁ * a₂) := by
  apply Quaternion.dualNumberEquiv.injective
  ext <;> simp

/-- Coercion of `quatI` into `ℍ[ℝ[ε]]` equals `dualQuatI`. -/
@[simp] theorem dualNumberEquiv_symm_quatI :
    Quaternion.dualNumberEquiv.symm (quatI, 0) = dualQuatI := by
  ext <;> rfl

/-- Infinitesimal embedding of `quatI` into `ℍ[ℝ[ε]]` equals `dualQuatIEps`. -/
@[simp] theorem dualNumberEquiv_symm_zero_quatI :
    Quaternion.dualNumberEquiv.symm (0, quatI) = dualQuatIEps := by
  ext <;> rfl

/-- Infinitesimal embedding of `quatJ` into `ℍ[ℝ[ε]]` equals `dualQuatJEps`. -/
@[simp] theorem dualNumberEquiv_symm_zero_quatJ :
    Quaternion.dualNumberEquiv.symm (0, quatJ) = dualQuatJEps := by
  ext <;> rfl

end Units

/-! ### 2. Unit quaternion spheres $\mathbb{S}^3$, $\mathbb{S}$, and $\mathbb{S}'$ -/

section Spheres

/-- The unit quaternion $3$-sphere $\mathbb{S}^3 = \{\phi \in \mathbb{H} : |\phi| = 1\}$. -/
@[expose] def unitQuatSphere : Set ℍ[ℝ] := { φ | ‖φ‖ = 1 }

/-- The sphere of unit pure imaginary quaternions
$\mathbb{S} = \{\phi \in \mathbb{H} : |\phi| = 1,\; \phi_0 = 0\}$. -/
@[expose] def unitPureImagQuatSphere : Set ℍ[ℝ] := { φ | ‖φ‖ = 1 ∧ φ.re = 0 }

/-- The complement $\mathbb{S}' = \mathbb{S}^3 \setminus (\mathbb{S} \cup \{\pm 1\})$ of unit
quaternions with nonzero real part and nonzero imaginary part. -/
@[expose] def nonrealNonpureUnitQuatSphere : Set ℍ[ℝ] :=
  unitQuatSphere \ (unitPureImagQuatSphere ∪ {1, -1})

/-- Membership in `unitQuatSphere` is equivalent to membership in `unitary ℍ[ℝ]`. -/
theorem mem_unitQuatSphere_iff_mem_unitary (φ : ℍ[ℝ]) :
    φ ∈ unitQuatSphere ↔ φ ∈ unitary ℍ[ℝ] := by
  rw [unitQuatSphere, Set.mem_ofPred_eq, Unitary.mem_iff, Quaternion.star_mul_self,
    Quaternion.self_mul_star, and_self, ← Quaternion.coe_one, Quaternion.coe_inj,
    Quaternion.normSq_eq_norm_mul_self]
  constructor
  · intro h; rw [h, mul_one]
  · intro h; nlinarith [norm_nonneg φ]

/-- A quaternion lies in `unitPureImagQuatSphere` iff $\phi^2 = -1$. -/
theorem mem_unitPureImagQuatSphere_iff_sq_eq_neg_one (φ : ℍ[ℝ]) :
    φ ∈ unitPureImagQuatSphere ↔ φ * φ = -1 := by
  rw [unitPureImagQuatSphere, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hnorm, hre⟩
    have hns : Quaternion.normSq φ = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hnorm, mul_one]
    rw [← sq, Quaternion.sq_eq_neg_normSq.mpr hre, hns, Quaternion.coe_one]
  · intro hsq
    have hns : Quaternion.normSq φ = 1 := by
      have h1 := congrArg Quaternion.normSq hsq
      rw [map_mul Quaternion.normSq, Quaternion.normSq_neg, map_one Quaternion.normSq] at h1
      nlinarith [Quaternion.normSq_nonneg (a := φ)]
    have hnorm : ‖φ‖ = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self] at hns
      nlinarith [norm_nonneg φ]
    have hre : φ.re = 0 := by
      have hre0 := congrArg QuaternionAlgebra.re hsq
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_neg,
        QuaternionAlgebra.re_one] at hre0
      have him : φ.imI ^ 2 + φ.imJ ^ 2 + φ.imK ^ 2 = 1 - φ.re ^ 2 := by
        rw [Quaternion.normSq_def'] at hns; linarith
      nlinarith
    exact ⟨hnorm, hre⟩

/-- Membership in `nonrealNonpureUnitQuatSphere` is equivalent to `φ ∈ unitQuatSphere`,
`φ.re ≠ 0`, and `φ.im ≠ 0`. -/
theorem mem_nonrealNonpureUnitQuatSphere_iff (φ : ℍ[ℝ]) :
    φ ∈ nonrealNonpureUnitQuatSphere ↔ φ ∈ unitQuatSphere ∧ φ.re ≠ 0 ∧ φ.im ≠ 0 := by
  simp only [nonrealNonpureUnitQuatSphere, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or, unitPureImagQuatSphere, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hS3, hnotS, hne1, hnem1⟩
    refine ⟨hS3, fun hre ↦ hnotS ⟨hS3, hre⟩, fun him ↦ ?_⟩
    have hi : φ.imI = 0 := congrArg QuaternionAlgebra.imI him
    have hj : φ.imJ = 0 := congrArg QuaternionAlgebra.imJ him
    have hk : φ.imK = 0 := congrArg QuaternionAlgebra.imK him
    have hre_sq : φ.re ^ 2 = 1 := by
      have h1 : ‖φ‖ = 1 := hS3
      have hns : Quaternion.normSq φ = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, h1, mul_one]
      rw [Quaternion.normSq_def', hi, hj, hk] at hns; linarith
    have hcases : φ.re = 1 ∨ φ.re = -1 := by
      have : (φ.re - 1) * (φ.re + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hcases with h1 | hm1
    · exact hne1 (by ext <;> simp [h1, hi, hj, hk])
    · exact hnem1 (by ext <;> simp [hm1, hi, hj, hk])
  · rintro ⟨hS3, hre, him⟩
    refine ⟨hS3, fun ⟨_, hre0⟩ ↦ hre hre0, ?_, ?_⟩
    · rintro rfl; simp at him
    · rintro rfl; simp at him

/-- Exhaustive trichotomy on $\mathbb{S}^3$: every unit quaternion $\phi \in \mathbb{S}^3$ satisfies
$\phi = 1$, $\phi = -1$, $\phi \in \mathbb{S}$, or $\phi \in \mathbb{S}'$. -/
theorem unitQuatSphere_trichotomy {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuatSphere) :
    φ = 1 ∨ φ = -1 ∨ φ ∈ unitPureImagQuatSphere ∨ φ ∈ nonrealNonpureUnitQuatSphere := by
  by_cases h1 : φ = 1
  · exact Or.inl h1
  · by_cases hm1 : φ = -1
    · exact Or.inr (Or.inl hm1)
    · by_cases hS : φ ∈ unitPureImagQuatSphere
      · exact Or.inr (Or.inr (Or.inl hS))
      · refine Or.inr (Or.inr (Or.inr ?_))
        simp [nonrealNonpureUnitQuatSphere, hφ, hS, h1, hm1]

end Spheres

/-! ### 3. Complex-part decomposition of quaternion matrices (Lemmas 3.1 and 3.4) -/

section ComplexParts

/-- Embed a complex matrix $C \in M_{m \times n}(\mathbb{C})$ into $M_{m \times n}(\mathbb{H})$
via $a + b i \mapsto a + b \boldsymbol{i}$. -/
@[expose] def complexMatToQuat {m n : Type*} (C : Matrix m n ℂ) : Matrix m n ℍ[ℝ] :=
  C.map Quaternion.ofComplex

/-- First complex matrix part $M \in M_{m \times n}(\mathbb{C})$ in $Q = M + \boldsymbol{j} N$. -/
@[expose] def quatMatComplexFst {m n : Type*} (Q : Matrix m n ℍ[ℝ]) : Matrix m n ℂ :=
  Q.map Quaternion.cFst

/-- Second complex matrix part $N \in M_{m \times n}(\mathbb{C})$ in $Q = M + \boldsymbol{j} N$. -/
@[expose] def quatMatComplexSnd {m n : Type*} (Q : Matrix m n ℍ[ℝ]) : Matrix m n ℂ :=
  Q.map fun q ↦ star (Quaternion.cSnd q)

@[simp] theorem complexMatToQuat_apply {m n : Type*} (C : Matrix m n ℂ) (i : m) (j : n) :
    complexMatToQuat C i j = Quaternion.ofComplex (C i j) := rfl

@[simp] theorem quatMatComplexFst_apply {m n : Type*} (Q : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    quatMatComplexFst Q i j = Quaternion.cFst (Q i j) := rfl

@[simp] theorem quatMatComplexSnd_apply {m n : Type*} (Q : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    quatMatComplexSnd Q i j = star (Quaternion.cSnd (Q i j)) := rfl

private theorem ofComplex_injective : Function.Injective (Quaternion.ofComplex : ℂ → ℍ[ℝ]) := by
  intro z₁ z₂ h
  apply Complex.ext
  · simpa [Quaternion.coe_ofComplex, Quaternion.coeComplex] using
      congrArg QuaternionAlgebra.re h
  · simpa [Quaternion.coe_ofComplex, Quaternion.coeComplex] using
      congrArg QuaternionAlgebra.imI h

/-- Star of an embedded complex number equals the embedding of its complex conjugate. -/
theorem star_ofComplex (z : ℂ) :
    star (Quaternion.ofComplex z) = Quaternion.ofComplex (star z) := by
  ext <;> simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]

/-- Commutation of $\boldsymbol{j}$ with embedded complex numbers:
$\mathrm{ofComplex}(z) \cdot \boldsymbol{j} =
\boldsymbol{j} \cdot \mathrm{ofComplex}(\overline{z})$. -/
theorem ofComplex_mul_quatJ (z : ℂ) :
    Quaternion.ofComplex z * quatJ = quatJ * Quaternion.ofComplex (star z) := by
  ext <;> simp [Quaternion.coe_ofComplex, Quaternion.coeComplex, quatJ]

/-- **Lemma 3.4**: For any complex matrix $C \in M_{m \times n}(\mathbb{C})$,
$C \boldsymbol{j} = \boldsymbol{j} \overline{C}$. -/
theorem complexMatToQuat_mul_quatJ_eq_quatJ_mul_map_star {m n : Type*} (C : Matrix m n ℂ) :
    MulOpposite.op (quatJ : ℍ[ℝ]) • complexMatToQuat C =
      quatJ • complexMatToQuat (C.map star) := by
  ext i j : 1
  exact ofComplex_mul_quatJ (C i j)

/-- Every quaternion matrix $Q \in M_{m \times n}(\mathbb{H})$ decomposes as
$Q = M + \boldsymbol{j} N$ with $M, N \in M_{m \times n}(\mathbb{C})$. -/
theorem eq_complexMatToQuat_add_quatJ_smul {m n : Type*} (Q : Matrix m n ℍ[ℝ]) :
    Q = complexMatToQuat (quatMatComplexFst Q) +
      quatJ • complexMatToQuat (quatMatComplexSnd Q) := by
  ext i j : 1
  ext <;>
    simp [complexMatToQuat, quatMatComplexFst, quatMatComplexSnd,
      Quaternion.cFst_def, Quaternion.cSnd_def, Quaternion.coe_ofComplex, Quaternion.coeComplex,
      quatJ]

/-- Uniqueness of the complex parts in $Q = M + \boldsymbol{j} N$. -/
theorem complexMatToQuat_add_quatJ_smul_injective {m n : Type*} {M₁ N₁ M₂ N₂ : Matrix m n ℂ}
    (h : complexMatToQuat M₁ + quatJ • complexMatToQuat N₁ =
      complexMatToQuat M₂ + quatJ • complexMatToQuat N₂) :
    M₁ = M₂ ∧ N₁ = N₂ := by
  have hentry (i : m) (j : n) :
      Quaternion.ofComplex (M₁ i j) + quatJ * Quaternion.ofComplex (N₁ i j) =
        Quaternion.ofComplex (M₂ i j) + quatJ * Quaternion.ofComplex (N₂ i j) :=
    congr_fun₂ h i j
  constructor <;> ext i j : 1
  · have h1 := congrArg Quaternion.cFst (hentry i j)
    simpa [Quaternion.cFst_def, Quaternion.coe_ofComplex, Quaternion.coeComplex, quatJ] using h1
  · have h2 := congrArg Quaternion.cSnd (hentry i j)
    apply star_injective
    have h2' : Quaternion.cSnd (Quaternion.ofComplex (M₁ i j) +
          quatJ * Quaternion.ofComplex (N₁ i j)) =
        Quaternion.cSnd (Quaternion.ofComplex (M₂ i j) +
          quatJ * Quaternion.ofComplex (N₂ i j)) := h2
    simp only [Quaternion.cSnd_def, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, Quaternion.coe_ofComplex,
      Quaternion.coeComplex, quatJ] at h2'
    apply Complex.ext
    · have hre := congrArg Complex.re h2'; dsimp only at hre
      simp only [Complex.star_def, Complex.conj_re]; linarith
    · have him := congrArg Complex.im h2'; dsimp only at him
      simp only [Complex.star_def, Complex.conj_im]; linarith

/-- **Lemma 3.1**: A complex square matrix $N \in M_{n \times n}(\mathbb{C})$ is
symmetric ($N^T = N$) if and only if $\boldsymbol{j} N$ is a skew-Hermitian quaternion matrix. -/
theorem isSymm_iff_quatJ_smul_skewHermitian {n : Type*} (N : Matrix n n ℂ) :
    N.IsSymm ↔ (quatJ • complexMatToQuat N)ᴴ = -(quatJ • complexMatToQuat N) := by
  constructor
  · intro hN
    ext i j : 1
    have hji : N j i = N i j := hN.apply i j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      complexMatToQuat_apply, star_mul, star_quatJ, star_ofComplex, hji]
    rw [mul_neg, ofComplex_mul_quatJ, star_star, ← neg_mul]
  · intro hskew
    ext i j : 1
    have hij := congr_fun₂ hskew j i
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      complexMatToQuat_apply, star_mul, star_quatJ, star_ofComplex] at hij
    rw [mul_neg, ofComplex_mul_quatJ, star_star, ← neg_mul] at hij
    have hmul := congrArg (fun q ↦ (-quatJ) * q) hij
    simp only [← mul_assoc, neg_mul, quatJ_mul_quatJ, neg_neg, one_mul, mul_neg] at hmul
    exact (ofComplex_injective (neg_inj.mp hmul)).symm

/-- A quaternion matrix $Q = M + \boldsymbol{j} N$ is skew-Hermitian if and only if $M$ is complex
skew-Hermitian ($M^* = -M$) and $N$ is complex symmetric ($N^T = N$). -/
theorem conjTranspose_eq_neg_iff_complexParts {n : Type*} (Q : Matrix n n ℍ[ℝ]) :
    Qᴴ = -Q ↔ (quatMatComplexFst Q)ᴴ = -(quatMatComplexFst Q) ∧ (quatMatComplexSnd Q).IsSymm := by
  set M := quatMatComplexFst Q
  set N := quatMatComplexSnd Q
  have hQ_decomp : Q = complexMatToQuat M + quatJ • complexMatToQuat N :=
    eq_complexMatToQuat_add_quatJ_smul Q
  have hM_conj : (complexMatToQuat M)ᴴ = complexMatToQuat Mᴴ := by
    ext i j : 1
    simp only [Matrix.conjTranspose_apply, complexMatToQuat_apply, star_ofComplex]
  have hN_conj : (quatJ • complexMatToQuat N)ᴴ = quatJ • complexMatToQuat (-Nᵀ) := by
    ext i j : 1
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, complexMatToQuat_apply,
      Matrix.neg_apply, Matrix.transpose_apply, star_mul, star_quatJ, star_ofComplex, map_neg]
    rw [mul_neg, ofComplex_mul_quatJ, star_star, mul_neg]
  have hneg : -Q = complexMatToQuat (-M) + quatJ • complexMatToQuat (-N) := by
    rw [hQ_decomp]
    ext i j : 1
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      complexMatToQuat_apply, map_neg]
    rw [neg_add, mul_neg]
  constructor
  · intro hQ
    have h1 := hQ
    rw [hQ_decomp, Matrix.conjTranspose_add, hM_conj, hN_conj, ← hQ_decomp, hneg] at h1
    obtain ⟨hM, hN⟩ := complexMatToQuat_add_quatJ_smul_injective h1
    exact ⟨hM, neg_inj.mp hN⟩
  · rintro ⟨hM, hN⟩
    rw [hQ_decomp, Matrix.conjTranspose_add, hM_conj, hN_conj, hM, hN.eq, ← hQ_decomp, hneg]

end ComplexParts

/-! ### 4. Quaternionic unitary equivalence and dual-quaternion reduction (Lemmas 3.5 & 3.6) -/

section UnitaryEquivalence

/-- **Lemma 3.5**: Two quaternions $p, q \in \mathbb{H}$ are unitarily equivalent
($\exists u \in \mathrm{U}_1(\mathbb{H}),\; u p u^* = q$) if and only if $\mathrm{Re}(p) =
\mathrm{Re}(q)$ and $|p| = |q|$. -/
theorem exists_quatUnitary_conj_eq_iff_re_eq_and_norm_eq (p q : ℍ[ℝ]) :
    (∃ u ∈ unitary ℍ[ℝ], u * p * star u = q) ↔ p.re = q.re ∧ ‖p‖ = ‖q‖ := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hnorm_u : ‖u‖ = 1 := (mem_unitQuatSphere_iff_mem_unitary u).mpr hu
    refine ⟨?_, ?_⟩
    · have hsim : Quaternion.IsQuatSimilar p (u * p * star u) := by
        rw [Quaternion.isQuatSimilar_iff]
        have hunit : IsUnit u := by
          rw [isUnit_iff_ne_zero]; intro h0; simp [h0] at hnorm_u
        refine ⟨u⁻¹, inv_ne_zero hunit.ne_zero, ?_⟩
        have hstar : star u = u⁻¹ := by
          apply eq_inv_of_mul_eq_one_right
          exact Unitary.mul_star_self_of_mem hu
        rw [inv_inv, hstar]
      exact ((Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq p _).mp hsim).1
    · rw [norm_mul, norm_mul, norm_star, hnorm_u, one_mul, mul_one]
  · rintro ⟨hre, hnorm⟩
    have hns : Quaternion.normSq p = Quaternion.normSq q := by
      rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self, hnorm]
    have hsim := (Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq p q).mpr ⟨hre, hns⟩
    rw [Quaternion.isQuatSimilar_iff] at hsim
    obtain ⟨w, hw0, hwpw⟩ := hsim
    let r : ℝ := ‖w‖
    have hr : r ≠ 0 := norm_ne_zero_iff.mpr hw0
    let u : ℍ[ℝ] := r⁻¹ • star w
    have hw_ns : Quaternion.normSq w = r ^ 2 := by
      rw [Quaternion.normSq_eq_norm_mul_self, sq]
    have hstar_mul : star w * w = (r ^ 2 : ℝ) • (1 : ℍ[ℝ]) := by
      rw [Quaternion.star_mul_self, hw_ns, ← Algebra.algebraMap_eq_smul_one]; rfl
    have hmul_star : w * star w = (r ^ 2 : ℝ) • (1 : ℍ[ℝ]) := by
      rw [Quaternion.self_mul_star, hw_ns, ← Algebra.algebraMap_eq_smul_one]; rfl
    have hu_mem : u ∈ unitary ℍ[ℝ] := by
      rw [Unitary.mem_iff]
      dsimp only [u]
      have hsc : r⁻¹ * r⁻¹ * r ^ 2 = 1 := by field_simp [hr]
      constructor
      · simp only [star_star, Quaternion.star_smul, smul_mul_smul_comm, hmul_star, smul_smul,
          hsc, one_smul]
      · simp only [star_star, Quaternion.star_smul, smul_mul_smul_comm, hstar_mul, smul_smul,
          hsc, one_smul]
    refine ⟨u, hu_mem, ?_⟩
    have hstar_eq : star w = (r ^ 2 : ℝ) • w⁻¹ := by
      have h1 := congrArg (w⁻¹ * ·) hmul_star
      simpa [← mul_assoc, inv_mul_cancel₀ hw0, Algebra.mul_smul_comm] using h1
    dsimp only [u]
    have hsc : r⁻¹ * r⁻¹ * r ^ 2 = 1 := by field_simp [hr]
    simp only [star_star, Quaternion.star_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    rw [hstar_eq, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_smul, smul_smul,
      hsc, one_smul, ← hwpw]

/-- **Lemma 3.6 (, case $a = 0$)**: $(b \boldsymbol{i} + c \boldsymbol{j})\varepsilon$
is unitarily equivalent to $\sqrt{b^2 + c^2}\boldsymbol{i}\varepsilon$. -/
theorem exists_dualQuatUnitary_conj_eq_of_fst_eq_zero (b c : ℝ) :
    ∃ v ∈ unitary ℍ[ℝ[ε]],
      v * Quaternion.dualNumberEquiv.symm (0, b • quatI + c • quatJ) * star v =
        Quaternion.dualNumberEquiv.symm (0, Real.sqrt (b ^ 2 + c ^ 2) • quatI) := by
  let p₀ : ℍ[ℝ] := b • quatI + c • quatJ
  let q₀ : ℍ[ℝ] := Real.sqrt (b ^ 2 + c ^ 2) • quatI
  have hre : p₀.re = q₀.re := by simp [p₀, q₀, quatI, quatJ]
  have hnorm : ‖p₀‖ = ‖q₀‖ := by
    have hns_p : Quaternion.normSq p₀ = b ^ 2 + c ^ 2 := by
      simp only [p₀, Quaternion.normSq_def', QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul,
        QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
        quatI, quatJ]
      ring
    have hns_q : Quaternion.normSq q₀ = b ^ 2 + c ^ 2 := by
      simp only [q₀, Quaternion.normSq_def', QuaternionAlgebra.re_smul,
        QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
        quatI, smul_eq_mul]
      have hsq : Real.sqrt (b ^ 2 + c ^ 2) ^ 2 = b ^ 2 + c ^ 2 :=
        Real.sq_sqrt (by positivity)
      nlinarith
    have hns_eq : Quaternion.normSq p₀ = Quaternion.normSq q₀ := hns_p.trans hns_q.symm
    rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self] at hns_eq
    nlinarith [norm_nonneg p₀, norm_nonneg q₀]
  obtain ⟨s, hs, hconj⟩ := (exists_quatUnitary_conj_eq_iff_re_eq_and_norm_eq p₀ q₀).mpr ⟨hre, hnorm⟩
  let v : ℍ[ℝ[ε]] := Quaternion.dualNumberEquiv.symm (s, 0)
  have hv : v ∈ unitary ℍ[ℝ[ε]] := by
    rw [Unitary.mem_iff] at hs ⊢
    simp [v, hs.1, hs.2]; rfl
  refine ⟨v, hv, ?_⟩
  simp [v, p₀, q₀, hconj]

/-- **Lemma 3.6 (, case $a \ne 0$)**: For $a \ne 0$,
$a \boldsymbol{i} + (b \boldsymbol{i} + c \boldsymbol{j})\varepsilon$ is unitarily equivalent to
$a \boldsymbol{i} + b \boldsymbol{i} \varepsilon$. -/
theorem exists_dualQuatUnitary_conj_eq_of_fst_ne_zero {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    ∃ v ∈ unitary ℍ[ℝ[ε]],
      v * Quaternion.dualNumberEquiv.symm (a • quatI, b • quatI + c • quatJ) * star v =
        Quaternion.dualNumberEquiv.symm (a • quatI, b • quatI) := by
  let v : ℍ[ℝ[ε]] := Quaternion.dualNumberEquiv.symm (1, (-(c / (2 * a))) • quatK)
  have hv : v ∈ unitary ℍ[ℝ[ε]] := by
    rw [Unitary.mem_iff]
    simp [v]; rfl
  have h1 : (1 : ℍ[ℝ]) * (a • quatI) * (1 : ℍ[ℝ]) = a • quatI := by simp
  have hc : c + -(c / (2 * a) * a) + a * -(c / (2 * a)) = 0 := by
    field_simp [ha]
    ring
  have hstarK : star ((-(c / (2 * a))) • quatK) = (c / (2 * a)) • quatK := by
    ext <;> simp [quatK]
  have h2 :
      (1 : ℍ[ℝ]) * (b • quatI + c • quatJ) * (1 : ℍ[ℝ]) +
        (1 : ℍ[ℝ]) * (a • quatI) * star ((-(c / (2 * a))) • quatK) +
        ((-(c / (2 * a))) • quatK) * (a • quatI) * (1 : ℍ[ℝ]) = b • quatI := by
    rw [hstarK]
    simp only [one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      smul_neg, quatI_mul_quatK, quatK_mul_quatI]
    rw [← neg_smul, add_assoc (b • quatI), add_assoc (b • quatI), ← add_smul, ← add_smul, hc,
      zero_smul, add_zero]
  refine ⟨v, hv, ?_⟩
  simp only [v, star_dualNumberEquiv_symm, dualNumberEquiv_symm_mul_dualNumberEquiv_symm, star_one,
    h1]
  congr 1
  exact TrivSqZeroExt.ext rfl (by
    simp only [TrivSqZeroExt.snd_mk, add_mul]
    rw [add_left_comm, ← add_assoc]
    exact h2)

/-- **Lemma 3.6**: Every dual quaternion of the form
$p = a \boldsymbol{i} + (b \boldsymbol{i} + c \boldsymbol{j})\varepsilon$ ($a, b, c \in \mathbb{R}$)
is unitarily equivalent to a dual complex number (having zero $\boldsymbol{j}$ and $\boldsymbol{k}$
parts). -/
theorem exists_dualQuatUnitary_conj_mem_dualComplex (a b c : ℝ) :
    ∃ (v : ℍ[ℝ[ε]]) (b' : ℝ), v ∈ unitary ℍ[ℝ[ε]] ∧
      v * Quaternion.dualNumberEquiv.symm (a • quatI, b • quatI + c • quatJ) * star v =
        Quaternion.dualNumberEquiv.symm (a • quatI, b' • quatI) := by
  by_cases ha : a = 0
  · subst ha
    obtain ⟨v, hv, hconj⟩ := exists_dualQuatUnitary_conj_eq_of_fst_eq_zero b c
    refine ⟨v, Real.sqrt (b ^ 2 + c ^ 2), hv, ?_⟩
    simpa using hconj
  · obtain ⟨v, hv, hconj⟩ := exists_dualQuatUnitary_conj_eq_of_fst_ne_zero ha b c
    exact ⟨v, b, hv, hconj⟩

end UnitaryEquivalence

/-! ### 5. Packaged spectral & unitary characterizations (Lemmas 3.2, 3.3, 3.7) -/

section SpectralPackaging

/-- **Lemma 3.2**: Every skew-Hermitian quaternion matrix
$A \in M_{n \times n}(\mathbb{H})$ is unitarily equivalent to a block-scalar diagonal matrix
$\mathrm{diag}(r_1 I_{k_1}\boldsymbol{i}, \dots, r_r I_{k_r}\boldsymbol{i})$ with
$0 \le r_1 < \dots < r_r$ and $\sum_{j=1}^r k_j = n$. -/
theorem exists_quatUnitary_skewHermitian_blockDiag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA : Aᴴ = -A) :
    ∃ (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (r : ℕ) (k : Fin r → ℕ)
      (rVal : Fin r → ℝ) (e : (Σ i : Fin r, Fin (k i)) ≃ Fin n),
      (∀ i, 0 < k i) ∧ (∑ i, k i = n) ∧ (∀ i, 0 ≤ rVal i) ∧ StrictMono rVal ∧
        U.1 * A * U.1ᴴ = Matrix.diagImI (fun m ↦ rVal (e.symm m).1) := by
  obtain ⟨U, d, hd_mono, hd_nonneg, hdiag⟩ :=
    Matrix.exists_quatUnitary_mul_mul_conjTranspose_eq_diagImI_monotone hA
  obtain ⟨r, k, rVal, hk_pos, hk_sum, hr_strict, e, _, he_val⟩ :=
    Fin.exists_monotone_blockPartition hd_mono
  refine ⟨U, r, k, rVal, e, hk_pos, hk_sum, fun i ↦ ?_, hr_strict, ?_⟩
  · have h0 := hd_nonneg (e ⟨i, ⟨0, hk_pos i⟩⟩)
    rwa [he_val] at h0
  · rw [hdiag]
    congr 1
    funext m
    have hm := he_val (e.symm m)
    simp only [Equiv.apply_symm_apply] at hm
    exact hm

/-- **Lemma 3.3**: Complex Autonne--Takagi factorization for symmetric complex
matrices. -/
theorem exists_complexUnitary_autonneTakagi {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsSymm) :
    ∃ (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ),
      (∀ i, 0 ≤ d i) ∧
        (U : Matrix n n ℂ)ᵀ * A * (U : Matrix n n ℂ) = Matrix.diagonal (fun i ↦ (d i : ℂ)) :=
  hA.exists_unitaryGroup_transpose_mul_mul_eq_diagonal

/-- **Lemma 3.7**: A dual-quaternion matrix $P = P_{st} + P_{\mathcal{I}}\varepsilon$
is unitary if and only if $P_{st}$ is unitary and $P_{st} P_{\mathcal{I}}^*$ is skew-Hermitian. -/
theorem mem_unitary_dualQuat_iff {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℍ[ℝ[ε]]) :
    P ∈ unitary (Matrix n n ℍ[ℝ[ε]]) ↔
      Matrix.quatDualFst P ∈ unitary (Matrix n n ℍ[ℝ]) ∧
        (Matrix.quatDualFst P * (Matrix.quatDualSnd P)ᴴ)ᴴ =
          -(Matrix.quatDualFst P * (Matrix.quatDualSnd P)ᴴ) := by
  rw [Matrix.mem_unitary_quatDual_iff, skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]

end SpectralPackaging

end Papers.arxiv_2610_14692
