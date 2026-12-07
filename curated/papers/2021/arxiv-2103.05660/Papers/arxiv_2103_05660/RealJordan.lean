module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xing Qiu, Tao Xu, Babak Soltanalizadeh,
   Hulin Wu, "Identifiability Analysis of Linear Ordinary Differential Equation Systems with a
   Single Trajectory", arXiv:2103.05660v1, https://arxiv.org/abs/2103.05660v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05660.RealJordanCore

import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Block Invariant Subspaces, ICIS, and Fundamental Solutions

This module builds on `Papers.«arxiv-2103.05660».RealJordanCore` to prove the remaining main
results of Section 2 and Supplementary Section S4 of Qiu, Xu, Soltanalizadeh, and Wu
(`arXiv:2103.05660v1`):

1. **Order-isomorphism of invariant subspaces, cardinality, and Lebesgue measure zero**:
   `RealJordanDecomp.invtSubmoduleOrderIso`,
   `RealJordanDecomp.card_proper_invtSubmodule`, and
   `RealJordanDecomp.volume_iUnion_proper_invtSubmodule`.
2. **Initial Condition-based Identifiability Score (ICIS)**:
   `RealJordanDecomp.tildeInit`, `RealJordanDecomp.blockWeightNorm`,
   `RealJordanDecomp.icis`, `RealJordanDecomp.blockComponent`,
   `RealJordanDecomp.sum_blockComponent`,
   `RealJordanDecomp.icis_eq_of_isComplexUnitNormalized`,
   `RealJordanDecomp.icis_eq_of_orthogonal_real`,
   `RealJordanDecomp.exists_proper_invtSubmodule_mem_iff_exists_blockWeightNorm_eq_zero`, and
   `RealJordanDecomp.exists_blockWeightNorm_eq_zero_iff_icis_eq_zero`.
3. **Matrix exponential and linear independence of fundamental solutions on `[0, T]`**:
   `RealJordanDecomp.fundamentalSolutions`,
   `RealJordanDecomp.exp_smul_jordanMatrix_eq`, and
   `RealJordanDecomp.linearIndependent_fundamentalSolutions_iff`.

## Main declarations

- `RealJordanDecomp.invtSubmoduleOrderIso`: order isomorphism
  `Finset (Fin D.numBlocks) ≃o Module.End.invtSubmodule A.mulVecLin`.
- `RealJordanDecomp.card_proper_invtSubmodule`: exact count `2 ^ D.numBlocks - 1` of proper
  `A`-invariant subspaces when `D.HasDistinctEigenvalues`.
- `RealJordanDecomp.volume_iUnion_proper_invtSubmodule`: Lebesgue nullity of the union of
  all proper `A`-invariant subspaces.
- `RealJordanDecomp.tildeInit`, `RealJordanDecomp.blockWeightNorm`,
  `RealJordanDecomp.icis`, `RealJordanDecomp.blockComponent`: oblique initial-state
  weights and ICIS functional.
- `RealJordanDecomp.icis_eq_of_isComplexUnitNormalized`,
  `RealJordanDecomp.icis_eq_of_orthogonal_real`: invariance of ICIS under complex-unit
  normalized re-decompositions and identity `ICIS = min_i |(Qᵀ x₀)_i|` in the real orthogonal case.
- `RealJordanDecomp.exists_proper_invtSubmodule_mem_iff_exists_blockWeightNorm_eq_zero`,
  `RealJordanDecomp.exists_blockWeightNorm_eq_zero_iff_icis_eq_zero`: Lemma 2.3.
- `RealJordanDecomp.fundamentalSolutions`,
  `RealJordanDecomp.exp_smul_jordanMatrix_eq`,
  `RealJordanDecomp.linearIndependent_fundamentalSolutions_iff`: explicit exponential of
  `t • D.jordanMatrix` and Lemma S3 (Section S4) on `[0, T]`.

## Source correspondence

- Section 2.1, Theorem 2.2 (Eq. (9)): `RealJordanDecomp.invtSubmoduleOrderIso`,
  `RealJordanDecomp.card_proper_invtSubmodule`,
  `RealJordanDecomp.volume_iUnion_proper_invtSubmodule`.
- Section 2.2, Definition 2.3 (Eqs. (10)–(11)), Lemma 2.3: `RealJordanDecomp.tildeInit`,
  `RealJordanDecomp.blockWeightNorm`, `RealJordanDecomp.icis`,
  `RealJordanDecomp.blockComponent`, `RealJordanDecomp.sum_blockComponent`,
  `RealJordanDecomp.icis_eq_of_isComplexUnitNormalized`,
  `RealJordanDecomp.icis_eq_of_orthogonal_real`,
  `RealJordanDecomp.exists_proper_invtSubmodule_mem_iff_exists_blockWeightNorm_eq_zero`,
  `RealJordanDecomp.exists_blockWeightNorm_eq_zero_iff_icis_eq_zero`.
- Section S4, Lemma S3 (Eq. (S.15)):
  `RealJordanDecomp.fundamentalSolutions`,
  `RealJordanDecomp.exp_smul_jordanMatrix_eq`,
  `RealJordanDecomp.linearIndependent_fundamentalSolutions_iff`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2103_05660

open Matrix

namespace RealJordanDecomp

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}

/-! ### Invariant Subspace Lattice Isomorphism, Cardinality, and Measure Zero -/

private lemma eq_zero_or_one' (s : Fin 2) : s = 0 ∨ s = 1 := by omega

private lemma coordBlockSubspace_biSup_le_iff (D : RealJordanDecomp A)
    (S₁ S₂ : Finset (Fin D.numBlocks)) :
    (⨆ k ∈ S₁, D.coordBlockSubspace k) ≤ (⨆ k ∈ S₂, D.coordBlockSubspace k) ↔ S₁ ⊆ S₂ := by
  constructor
  · intro hle k hk
    obtain ⟨r, hr⟩ := D.blockOfDim_surjective k
    have her : Pi.single r (1 : ℝ) ∈ D.coordBlockSubspace k := by
      rw [D.coordBlockSubspace_def]; exact Submodule.subset_span ⟨r, hr, rfl⟩
    have her1 : Pi.single r (1 : ℝ) ∈ ⨆ k' ∈ S₁, D.coordBlockSubspace k' :=
      (le_trans (le_iSup (fun (_ : k ∈ S₁) ↦ D.coordBlockSubspace k) hk)
        (le_iSup (fun k' ↦ ⨆ (_ : k' ∈ S₁), D.coordBlockSubspace k') k)) her
    have her2 : Pi.single r (1 : ℝ) ∈ ⨆ k' ∈ S₂, D.coordBlockSubspace k' := hle her1
    have hproj : ∀ v ∈ ⨆ k' ∈ S₂, D.coordBlockSubspace k', k ∉ S₂ → D.coordProj k v = 0 := by
      intro v hv hkS₂
      refine Submodule.iSup_induction (motive := fun w ↦ D.coordProj k w = 0)
        (fun k' ↦ ⨆ (_ : k' ∈ S₂), D.coordBlockSubspace k') hv
        (fun k' y hy ↦ ?_) (by simp) (fun _ _ hx hy ↦ by simp [hx, hy])
      refine Submodule.iSup_induction (motive := fun w ↦ D.coordProj k w = 0)
        (fun (_ : k' ∈ S₂) ↦ D.coordBlockSubspace k') hy
        (fun hk' z hz ↦ ?_) (by simp) (fun _ _ hx hy ↦ by simp [hx, hy])
      have hne : k' ≠ k := fun heq ↦ hkS₂ (heq ▸ hk')
      ext s; simp only [coordProj_apply, Pi.zero_apply]
      split_ifs with hs
      · exact mem_coordBlockSubspace_iff.mp hz s (hs ▸ hne.symm)
      · rfl
    by_contra hkS₂
    have h0 := congrFun (hproj _ her2 hkS₂) r
    simp [coordProj_apply, hr] at h0
  · intro hsub
    refine iSup_le fun k ↦ iSup_le fun hk ↦ ?_
    exact le_trans (le_iSup (fun (_ : k ∈ S₂) ↦ D.coordBlockSubspace k) (hsub hk))
      (le_iSup (fun k' ↦ ⨆ (_ : k' ∈ S₂), D.coordBlockSubspace k') k)

private lemma blockSubspace_biSup_le_iff (D : RealJordanDecomp A)
    (S₁ S₂ : Finset (Fin D.numBlocks)) :
    (⨆ k ∈ S₁, D.blockSubspace k) ≤ (⨆ k ∈ S₂, D.blockSubspace k) ↔ S₁ ⊆ S₂ := by
  have hmap : ∀ S : Finset (Fin D.numBlocks),
      (⨆ k ∈ S, D.blockSubspace k) =
        (⨆ k ∈ S, D.coordBlockSubspace k).map D.qLinearEquiv.toLinearMap := by
    intro S; rw [Submodule.map_iSup]; refine iSup_congr fun k ↦ ?_
    rw [Submodule.map_iSup]
    exact iSup_congr fun _ ↦ D.blockSubspace_eq_map_qLinearEquiv k
  rw [hmap S₁, hmap S₂]
  have hinj : Function.Injective D.qLinearEquiv.toLinearMap := D.qLinearEquiv.injective
  rw [← D.coordBlockSubspace_biSup_le_iff S₁ S₂]
  constructor
  · intro h x hx
    have hx' : D.qLinearEquiv x ∈
        (⨆ k ∈ S₂, D.coordBlockSubspace k).map D.qLinearEquiv.toLinearMap :=
      h (Submodule.mem_map_of_mem hx)
    obtain ⟨y, hy, hyx⟩ := hx'
    exact (hinj hyx) ▸ hy
  · exact Submodule.map_mono

/-- Order isomorphism between `Finset (Fin D.numBlocks)` (ordered by inclusion) and the lattice of
`A`-invariant subspaces `Module.End.invtSubmodule A.mulVecLin`. -/
def invtSubmoduleOrderIso (D : RealJordanDecomp A) (hdist : D.HasDistinctEigenvalues) :
    Finset (Fin D.numBlocks) ≃o Module.End.invtSubmodule A.mulVecLin where
  toFun S := ⟨⨆ k ∈ S, D.blockSubspace k, (D.mem_invtSubmodule_iff hdist _).mpr ⟨S, rfl⟩⟩
  invFun L := Classical.choose ((D.mem_invtSubmodule_iff hdist L.1).mp L.2)
  left_inv S := by
    let h := Classical.choose_spec
      ((D.mem_invtSubmodule_iff hdist (⨆ k ∈ S, D.blockSubspace k)).mp
        ((D.mem_invtSubmodule_iff hdist _).mpr ⟨S, rfl⟩))
    exact le_antisymm ((D.blockSubspace_biSup_le_iff _ S).mp h.symm.le)
      ((D.blockSubspace_biSup_le_iff S _).mp h.le)
  right_inv L :=
    Subtype.ext (Classical.choose_spec ((D.mem_invtSubmodule_iff hdist L.1).mp L.2)).symm
  map_rel_iff' {S₁ S₂} := D.blockSubspace_biSup_le_iff S₁ S₂

@[simp, grind =] theorem invtSubmoduleOrderIso_apply (D : RealJordanDecomp A)
    (hdist : D.HasDistinctEigenvalues) (S : Finset (Fin D.numBlocks)) :
    (D.invtSubmoduleOrderIso hdist S : Submodule ℝ (Fin d → ℝ)) = ⨆ k ∈ S, D.blockSubspace k := by
  rfl

theorem biSup_blockSubspace_univ (D : RealJordanDecomp A) :
    (⨆ k ∈ (Finset.univ : Finset (Fin D.numBlocks)), D.blockSubspace k) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  let y : Fin d → ℝ := D.Q⁻¹ *ᵥ x
  have hx : x = D.Q *ᵥ y := by simp [y, mulVec_mulVec]
  rw [hx, ← D.sum_coordProj y, mulVec_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have hmem : D.Q *ᵥ D.coordProj k y ∈ D.blockSubspace k := by
    rw [D.blockSubspace_def]
    exact ⟨D.coordProj k y, D.coordProj_mem_coordBlockSubspace k y, rfl⟩
  exact (le_trans (le_iSup (fun (_ : k ∈ Finset.univ) ↦ D.blockSubspace k) (Finset.mem_univ k))
    (le_iSup (fun k' ↦ ⨆ (_ : k' ∈ Finset.univ), D.blockSubspace k') k)) hmem

theorem invtSubmoduleOrderIso_univ (D : RealJordanDecomp A) (hdist : D.HasDistinctEigenvalues) :
    (D.invtSubmoduleOrderIso hdist Finset.univ : Submodule ℝ (Fin d → ℝ)) = ⊤ :=
  D.biSup_blockSubspace_univ

/-- Exact count `2 ^ K - 1` of proper `A`-invariant subspaces of `ℝ^d` when `A` has distinct
complex eigenvalues. -/
theorem card_proper_invtSubmodule (D : RealJordanDecomp A) (hdist : D.HasDistinctEigenvalues) :
    Nat.card {L : Submodule ℝ (Fin d → ℝ) //
      L ∈ Module.End.invtSubmodule A.mulVecLin ∧ L ≠ ⊤} = 2 ^ D.numBlocks - 1 := by
  classical
  let e : {L : Submodule ℝ (Fin d → ℝ) //
      L ∈ Module.End.invtSubmodule A.mulVecLin ∧ L ≠ ⊤} ≃
      {S : Finset (Fin D.numBlocks) // S ≠ Finset.univ} :=
    { toFun L :=
        ⟨(D.invtSubmoduleOrderIso hdist).symm ⟨L.1, L.2.1⟩, fun huniv ↦ by
          apply L.2.2
          have h1 : (⟨L.1, L.2.1⟩ : Module.End.invtSubmodule A.mulVecLin) =
              D.invtSubmoduleOrderIso hdist Finset.univ := by
            rw [← huniv, OrderIso.apply_symm_apply]
          exact (congrArg Subtype.val h1).trans D.biSup_blockSubspace_univ⟩
      invFun S :=
        ⟨(D.invtSubmoduleOrderIso hdist S.1).1, (D.invtSubmoduleOrderIso hdist S.1).2, fun htop ↦ by
          apply S.2
          have htop' : (D.invtSubmoduleOrderIso hdist S.1).1 =
              (D.invtSubmoduleOrderIso hdist Finset.univ).1 := by
            rw [htop, D.invtSubmoduleOrderIso_univ hdist]
          exact (D.invtSubmoduleOrderIso hdist).injective (Subtype.ext htop')⟩
      left_inv L := by
        ext1; simp only
        exact congrArg Subtype.val
          ((D.invtSubmoduleOrderIso hdist).apply_symm_apply ⟨L.1, L.2.1⟩)
      right_inv S := Subtype.ext ((D.invtSubmoduleOrderIso hdist).symm_apply_apply S.1) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have hsub := Fintype.card_subtype_compl (fun S : Finset (Fin D.numBlocks) ↦ S = Finset.univ)
  rw [Fintype.card_subtype_eq, Fintype.card_finset, Fintype.card_fin] at hsub
  omega

/-- The union of all proper `A`-invariant subspaces has Lebesgue measure zero in `Fin d → ℝ`. -/
theorem volume_iUnion_proper_invtSubmodule (D : RealJordanDecomp A)
    (hdist : D.HasDistinctEigenvalues) :
    MeasureTheory.volume
      (⋃ (L : Submodule ℝ (Fin d → ℝ)) (_ : L ∈ Module.End.invtSubmodule A.mulVecLin ∧ L ≠ ⊤),
        (L : Set (Fin d → ℝ))) = 0 := by
  have hunion :
      (⋃ (L : Submodule ℝ (Fin d → ℝ)) (_ : L ∈ Module.End.invtSubmodule A.mulVecLin ∧ L ≠ ⊤),
        (L : Set (Fin d → ℝ))) =
      ⋃ (S : {S : Finset (Fin D.numBlocks) // S ≠ Finset.univ}),
        ((D.invtSubmoduleOrderIso hdist S.1 : Submodule ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    ext x; simp only [Set.mem_iUnion, SetLike.mem_coe]
    constructor
    · rintro ⟨L, ⟨hL_inv, hL_ne⟩, hx⟩
      let S := (D.invtSubmoduleOrderIso hdist).symm ⟨L, hL_inv⟩
      have hSne : S ≠ Finset.univ := fun huniv ↦ hL_ne (by
        have h1 : (⟨L, hL_inv⟩ : Module.End.invtSubmodule A.mulVecLin) =
            D.invtSubmoduleOrderIso hdist Finset.univ := by
          rw [← huniv]; exact ((D.invtSubmoduleOrderIso hdist).apply_symm_apply _).symm
        exact (congrArg Subtype.val h1).trans D.biSup_blockSubspace_univ)
      refine ⟨⟨S, hSne⟩, ?_⟩
      have hL_eq : (D.invtSubmoduleOrderIso hdist S : Submodule ℝ (Fin d → ℝ)) = L :=
        congrArg Subtype.val ((D.invtSubmoduleOrderIso hdist).apply_symm_apply ⟨L, hL_inv⟩)
      rwa [hL_eq]
    · rintro ⟨⟨S, hSne⟩, hx⟩
      refine ⟨D.invtSubmoduleOrderIso hdist S, ⟨(D.invtSubmoduleOrderIso hdist S).2, ?_⟩, hx⟩
      intro htop
      apply hSne
      exact (D.invtSubmoduleOrderIso hdist).injective
        (Subtype.ext (htop.trans D.biSup_blockSubspace_univ.symm))
  rw [hunion]
  refine MeasureTheory.measure_iUnion_null fun ⟨S, hSne⟩ ↦ ?_
  refine MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ fun htop ↦ ?_
  apply hSne
  exact (D.invtSubmoduleOrderIso hdist).injective
    (Subtype.ext (htop.trans D.biSup_blockSubspace_univ.symm))

/-! ### Initial-State Decomposition and ICIS -/

/-- Oblique spectral initial-state coordinate vector `x̃₀ = Q⁻¹ x₀`. -/
def tildeInit (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : Fin d → ℝ := D.Q⁻¹ *ᵥ x₀

theorem tildeInit_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    D.tildeInit x₀ = D.Q⁻¹ *ᵥ x₀ := by rfl

@[simp, grind =] theorem Q_mulVec_tildeInit (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    D.Q *ᵥ D.tildeInit x₀ = x₀ := by
  rw [tildeInit_def, mulVec_mulVec, D.mul_Q_inv, one_mulVec]

/-- Block-wise weight norm `‖w₀*(k)‖` for block `k : Fin D.numBlocks`:
`|x̃₀(i)|` for real blocks and `√(x̃₀(kReal + 2j)² + x̃₀(kReal + 2j + 1)²)` for complex blocks. -/
def blockWeightNorm (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) (k : Fin D.numBlocks) : ℝ :=
  match D.blockEquiv.symm k with
  | Sum.inl i => |D.tildeInit x₀ (D.realCol i)|
  | Sum.inr j =>
      Real.sqrt (D.tildeInit x₀ (D.complexColFst j) ^ 2 + D.tildeInit x₀ (D.complexColSnd j) ^ 2)

theorem blockWeightNorm_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) (k : Fin D.numBlocks) :
    D.blockWeightNorm x₀ k =
      match D.blockEquiv.symm k with
      | Sum.inl i => |D.tildeInit x₀ (D.realCol i)|
      | Sum.inr j => Real.sqrt
          (D.tildeInit x₀ (D.complexColFst j) ^ 2 + D.tildeInit x₀ (D.complexColSnd j) ^ 2) := by
  rfl

@[simp, grind =] theorem blockWeightNorm_realBlock (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    (i : Fin D.kReal) :
    D.blockWeightNorm x₀ (D.realBlock i) = |D.tildeInit x₀ (D.realCol i)| := by
  rw [blockWeightNorm_def, ← D.blockEquiv_inl i, Equiv.symm_apply_apply]

@[simp, grind =] theorem blockWeightNorm_complexBlock (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    (j : Fin D.kComplex) :
    D.blockWeightNorm x₀ (D.complexBlock j) = Real.sqrt
      (D.tildeInit x₀ (D.complexColFst j) ^ 2 + D.tildeInit x₀ (D.complexColSnd j) ^ 2) := by
  rw [blockWeightNorm_def, ← D.blockEquiv_inr j, Equiv.symm_apply_apply]

theorem blockWeightNorm_nonneg (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) (k : Fin D.numBlocks) :
    0 ≤ D.blockWeightNorm x₀ k := by
  obtain ⟨x, rfl⟩ := D.blockEquiv.surjective k
  rcases x with i | j
  · rw [blockEquiv_inl, blockWeightNorm_realBlock]; exact abs_nonneg _
  · rw [blockEquiv_inr, blockWeightNorm_complexBlock]; exact Real.sqrt_nonneg _

/-- Initial Condition-based Identifiability Score `ICIS(x₀; A) = min_{1 ≤ k ≤ K} ‖w₀*(k)‖`.
Returns `0` when `D.numBlocks = 0` (`d = 0`). -/
def icis (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin D.numBlocks)).Nonempty then
    Finset.univ.inf' h (fun k ↦ D.blockWeightNorm x₀ k)
  else 0

theorem icis_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    D.icis x₀ =
      if h : (Finset.univ : Finset (Fin D.numBlocks)).Nonempty then
        Finset.univ.inf' h (fun k ↦ D.blockWeightNorm x₀ k)
      else 0 := by rfl

theorem icis_nonneg (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : 0 ≤ D.icis x₀ := by
  rw [icis_def]
  split_ifs with h
  · exact Finset.le_inf' h _ fun k _ ↦ D.blockWeightNorm_nonneg x₀ k
  · exact le_rfl

theorem icis_eq_inf' [NeZero d] (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    D.icis x₀ =
      Finset.univ.inf' ⟨D.blockOfDim ⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
        (fun k ↦ D.blockWeightNorm x₀ k) := by
  have hne : (Finset.univ : Finset (Fin D.numBlocks)).Nonempty :=
    ⟨D.blockOfDim ⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
  rw [icis_def, dite_eq_left hne]

/-- The `k`-th oblique modal component `w₀*(k) ∈ D.blockSubspace k` of `x₀`
(`eq:linear-decomp-x0`). -/
def blockComponent (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) (k : Fin D.numBlocks) : Fin d → ℝ :=
  D.Q *ᵥ D.coordProj k (D.tildeInit x₀)

theorem blockComponent_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) (k : Fin D.numBlocks) :
    D.blockComponent x₀ k = D.Q *ᵥ D.coordProj k (D.tildeInit x₀) := by rfl

theorem blockComponent_mem_blockSubspace (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    (k : Fin D.numBlocks) : D.blockComponent x₀ k ∈ D.blockSubspace k := by
  rw [blockComponent_def, D.blockSubspace_def]
  exact ⟨D.coordProj k (D.tildeInit x₀), D.coordProj_mem_coordBlockSubspace k (D.tildeInit x₀), rfl⟩

theorem sum_blockComponent (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    ∑ k : Fin D.numBlocks, D.blockComponent x₀ k = x₀ := by
  simp only [blockComponent_def, ← mulVec_sum, D.sum_coordProj, D.Q_mulVec_tildeInit]

theorem blockComponent_eq_zero_iff (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    (k : Fin D.numBlocks) : D.blockComponent x₀ k = 0 ↔ D.blockWeightNorm x₀ k = 0 := by
  have hinj : D.blockComponent x₀ k = 0 ↔ D.coordProj k (D.tildeInit x₀) = 0 := by
    constructor
    · intro h
      have h' := congrArg (D.Q⁻¹ *ᵥ ·) h
      rwa [blockComponent_def, mulVec_mulVec, D.Q_inv_mul, one_mulVec, mulVec_zero] at h'
    · intro h; rw [blockComponent_def, h, mulVec_zero]
  rw [hinj]
  obtain ⟨u, rfl⟩ := D.blockEquiv.surjective k
  rcases u with i | j
  · rw [blockEquiv_inl, blockWeightNorm_realBlock, abs_eq_zero]
    constructor
    · intro h; have h' := congrFun h (D.realCol i); simpa [coordProj_apply] using h'
    · intro h; ext r; simp only [coordProj_apply, Pi.zero_apply]
      split_ifs with hr
      · rw [(D.blockOfDim_eq_realBlock_iff r i).mp hr, h]
      · rfl
  · rw [blockEquiv_inr, blockWeightNorm_complexBlock]
    constructor
    · intro h
      have h1 : D.tildeInit x₀ (D.complexColFst j) = 0 := by
        simpa [coordProj_apply] using congrFun h (D.complexColFst j)
      have h2 : D.tildeInit x₀ (D.complexColSnd j) = 0 := by
        simpa [coordProj_apply] using congrFun h (D.complexColSnd j)
      simp [h1, h2]
    · intro h
      have hsq : D.tildeInit x₀ (D.complexColFst j) ^ 2 +
          D.tildeInit x₀ (D.complexColSnd j) ^ 2 = 0 :=
        (Real.sqrt_eq_zero (by positivity)).mp h
      have h1 : D.tildeInit x₀ (D.complexColFst j) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm
          (by linarith [sq_nonneg (D.tildeInit x₀ (D.complexColSnd j))]) (sq_nonneg _))
      have h2 : D.tildeInit x₀ (D.complexColSnd j) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm
          (by linarith [sq_nonneg (D.tildeInit x₀ (D.complexColFst j))]) (sq_nonneg _))
      ext r; simp only [coordProj_apply, Pi.zero_apply]
      split_ifs with hr
      · rcases (D.blockOfDim_eq_complexBlock_iff r j).mp hr with rfl | rfl <;> assumption
      · rfl

/-- `x₀` lies in some proper `A`-invariant subspace if and only if at least one block weight
norm `‖w₀*(k)‖` vanishes. -/
theorem exists_proper_invtSubmodule_mem_iff_exists_blockWeightNorm_eq_zero
    (D : RealJordanDecomp A) (hdist : D.HasDistinctEigenvalues) (x₀ : Fin d → ℝ) :
    (∃ L : Submodule ℝ (Fin d → ℝ),
        L ∈ Module.End.invtSubmodule A.mulVecLin ∧ L ≠ ⊤ ∧ x₀ ∈ L) ↔
      ∃ k : Fin D.numBlocks, D.blockWeightNorm x₀ k = 0 := by
  constructor
  · rintro ⟨L, hL_inv, hL_ne, hxL⟩
    obtain ⟨S, rfl⟩ := (D.mem_invtSubmodule_iff hdist L).mp hL_inv
    have hSne : S ≠ Finset.univ := fun huniv ↦ hL_ne (huniv ▸ D.biSup_blockSubspace_univ)
    obtain ⟨k, hkS⟩ : ∃ k : Fin D.numBlocks, k ∉ S := by
      by_contra h; push Not at h; exact hSne (Finset.eq_univ_iff_forall.mpr h)
    refine ⟨k, (D.blockComponent_eq_zero_iff x₀ k).mp ?_⟩
    have hx_coord : D.tildeInit x₀ ∈ ⨆ k' ∈ S, D.coordBlockSubspace k' := by
      have hx' : D.qLinearEquiv (D.tildeInit x₀) ∈ ⨆ k' ∈ S, D.blockSubspace k' := by
        simpa [qLinearEquiv_apply, Q_mulVec_tildeInit] using hxL
      have hmap : (⨆ k' ∈ S, D.blockSubspace k') =
          (⨆ k' ∈ S, D.coordBlockSubspace k').map D.qLinearEquiv.toLinearMap := by
        rw [Submodule.map_iSup]; refine iSup_congr fun k' ↦ ?_
        rw [Submodule.map_iSup]
        exact iSup_congr fun _ ↦ D.blockSubspace_eq_map_qLinearEquiv k'
      rw [hmap] at hx'
      obtain ⟨y, hy, hyx⟩ := hx'
      exact (D.qLinearEquiv.injective hyx) ▸ hy
    have hproj0 : ∀ v ∈ ⨆ k' ∈ S, D.coordBlockSubspace k', D.coordProj k v = 0 := by
      intro v hv
      refine Submodule.iSup_induction (motive := fun w ↦ D.coordProj k w = 0)
        (fun k' ↦ ⨆ (_ : k' ∈ S), D.coordBlockSubspace k') hv
        (fun k' y hy ↦ ?_) (by simp) (fun _ _ ha hb ↦ by simp [ha, hb])
      refine Submodule.iSup_induction (motive := fun w ↦ D.coordProj k w = 0)
        (fun (_ : k' ∈ S) ↦ D.coordBlockSubspace k') hy
        (fun hk' z hz ↦ ?_) (by simp) (fun _ _ ha hb ↦ by simp [ha, hb])
      have hne : k' ≠ k := fun heq ↦ hkS (heq ▸ hk')
      ext r; simp only [coordProj_apply, Pi.zero_apply]
      split_ifs with hr
      · exact mem_coordBlockSubspace_iff.mp hz r (hr ▸ hne.symm)
      · rfl
    rw [blockComponent_def, hproj0 _ hx_coord, mulVec_zero]
  · rintro ⟨k, hk0⟩
    let S : Finset (Fin D.numBlocks) := Finset.univ.erase k
    refine ⟨⨆ k' ∈ S, D.blockSubspace k',
      (D.mem_invtSubmodule_iff hdist _).mpr ⟨S, rfl⟩, ?_, ?_⟩
    · intro htop
      have heq : S = Finset.univ :=
        (D.invtSubmoduleOrderIso hdist).injective
          (Subtype.ext (htop.trans D.biSup_blockSubspace_univ.symm))
      have hkS : k ∈ S := heq.symm ▸ Finset.mem_univ k
      exact Finset.notMem_erase k Finset.univ hkS
    · have hsum_split :
          D.blockComponent x₀ k + ∑ k' ∈ S, D.blockComponent x₀ k' =
            ∑ k' : Fin D.numBlocks, D.blockComponent x₀ k' :=
        Finset.add_sum_erase Finset.univ (fun k' ↦ D.blockComponent x₀ k') (Finset.mem_univ k)
      rw [← D.sum_blockComponent x₀, ← hsum_split,
        (D.blockComponent_eq_zero_iff x₀ k).mpr hk0, zero_add]
      refine Submodule.sum_mem _ fun k' hk' ↦ ?_
      exact (le_trans (le_iSup (fun (_ : k' ∈ S) ↦ D.blockSubspace k') hk')
        (le_iSup (fun k'' ↦ ⨆ (_ : k'' ∈ S), D.blockSubspace k'') k'))
        (D.blockComponent_mem_blockSubspace x₀ k')

/-- At least one block weight norm vanishes if and only if `ICIS(x₀; A) = 0`. -/
theorem exists_blockWeightNorm_eq_zero_iff_icis_eq_zero [NeZero d] (D : RealJordanDecomp A)
    (x₀ : Fin d → ℝ) :
    (∃ k : Fin D.numBlocks, D.blockWeightNorm x₀ k = 0) ↔ D.icis x₀ = 0 := by
  have hne : (Finset.univ : Finset (Fin D.numBlocks)).Nonempty :=
    ⟨D.blockOfDim ⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
  rw [icis_def, dite_eq_left hne]
  constructor
  · rintro ⟨k, hk0⟩
    exact le_antisymm
      ((Finset.inf'_le (fun k' ↦ D.blockWeightNorm x₀ k') (Finset.mem_univ k)).trans hk0.le)
      (Finset.le_inf' hne _ fun k' _ ↦ D.blockWeightNorm_nonneg x₀ k')
  · intro hicis
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hne (fun k' ↦ D.blockWeightNorm x₀ k')
    exact ⟨k, hk.symm.trans hicis⟩

private lemma exists_unique_block_eq (D₁ D₂ : RealJordanDecomp A)
    (hdist₁ : D₁.HasDistinctEigenvalues) (hdist₂ : D₂.HasDistinctEigenvalues)
    (k₁ : Fin D₁.numBlocks) :
    ∃! k₂ : Fin D₂.numBlocks, D₁.blockSubspace k₁ = D₂.blockSubspace k₂ := by
  classical
  obtain ⟨S₂, hS₂⟩ := (D₂.mem_invtSubmodule_iff hdist₂ (D₁.blockSubspace k₁)).mp
    (D₁.blockSubspace_mem_invtSubmodule k₁)
  have hL_pos : 0 < Module.finrank ℝ (D₁.blockSubspace k₁) := by
    obtain ⟨u, hu⟩ := D₁.blockEquiv.surjective k₁
    rw [← hu]; rcases u with i | j
    · rw [D₁.blockEquiv_inl, D₁.finrank_blockSubspace_realBlock i]; omega
    · rw [D₁.blockEquiv_inr, D₁.finrank_blockSubspace_complexBlock j]; omega
  have hS₂_ne : S₂.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [h0] at hS₂
    have hbot : D₁.blockSubspace k₁ = ⊥ := by simpa using hS₂
    rw [hbot, finrank_bot] at hL_pos; exact Nat.lt_irrefl 0 hL_pos
  obtain ⟨k₂, hk₂S⟩ := hS₂_ne
  have hS2_sub : ∀ k' ∈ S₂, k' = k₂ := by
    intro k' hk'
    have hle' : D₂.blockSubspace k' ≤ D₁.blockSubspace k₁ := by
      rw [hS₂]; exact le_trans (le_iSup (fun (_ : k' ∈ S₂) ↦ D₂.blockSubspace k') hk')
        (le_iSup (fun k'' ↦ ⨆ (_ : k'' ∈ S₂), D₂.blockSubspace k'') k')
    obtain ⟨S₁', hS₁'⟩ := (D₁.mem_invtSubmodule_iff hdist₁ (D₂.blockSubspace k')).mp
      (D₂.blockSubspace_mem_invtSubmodule k')
    have hk'pos : 0 < Module.finrank ℝ (D₂.blockSubspace k') := by
      obtain ⟨u, hu⟩ := D₂.blockEquiv.surjective k'
      rw [← hu]; rcases u with i | j
      · rw [D₂.blockEquiv_inl, D₂.finrank_blockSubspace_realBlock i]; omega
      · rw [D₂.blockEquiv_inr, D₂.finrank_blockSubspace_complexBlock j]; omega
    have hS₁'_ne : S₁'.Nonempty := by
      by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
      rw [h0] at hS₁'
      have hbot : D₂.blockSubspace k' = ⊥ := by simpa using hS₁'
      rw [hbot, finrank_bot] at hk'pos; exact Nat.lt_irrefl 0 hk'pos
    obtain ⟨m, hmS⟩ := hS₁'_ne
    have hm_le : D₁.blockSubspace m ≤ D₂.blockSubspace k' := by
      rw [hS₁']; exact le_trans (le_iSup (fun (_ : m ∈ S₁') ↦ D₁.blockSubspace m) hmS)
        (le_iSup (fun m' ↦ ⨆ (_ : m' ∈ S₁'), D₁.blockSubspace m') m)
    have hm_eq : m = k₁ := by
      have hsub : (⨆ r ∈ ({m} : Finset _), D₁.blockSubspace r) ≤
          (⨆ r ∈ ({k₁} : Finset _), D₁.blockSubspace r) := by simpa using hm_le.trans hle'
      exact Finset.mem_singleton.mp ((D₁.blockSubspace_biSup_le_iff {m} {k₁}).mp hsub
        (Finset.mem_singleton_self m))
    have hL_eq : D₁.blockSubspace k₁ = D₂.blockSubspace k' := le_antisymm (hm_eq ▸ hm_le) hle'
    have hle2 : D₂.blockSubspace k₂ ≤ D₂.blockSubspace k' := by
      rw [← hL_eq, hS₂]
      exact le_trans (le_iSup (fun (_ : k₂ ∈ S₂) ↦ D₂.blockSubspace k₂) hk₂S)
        (le_iSup (fun k'' ↦ ⨆ (_ : k'' ∈ S₂), D₂.blockSubspace k'') k₂)
    have hsub2 : (⨆ r ∈ ({k₂} : Finset _), D₂.blockSubspace r) ≤
        (⨆ r ∈ ({k'} : Finset _), D₂.blockSubspace r) := by simpa using hle2
    exact (Finset.mem_singleton.mp ((D₂.blockSubspace_biSup_le_iff {k₂} {k'}).mp hsub2
      (Finset.mem_singleton_self k₂))).symm
  have hS₂_eq : S₂ = {k₂} := by
    ext k'; exact ⟨fun hk' ↦ Finset.mem_singleton.mpr (hS2_sub k' hk'),
      fun hk' ↦ (Finset.mem_singleton.mp hk') ▸ hk₂S⟩
  have heq : D₁.blockSubspace k₁ = D₂.blockSubspace k₂ := by rw [hS₂, hS₂_eq]; simp
  refine ⟨k₂, heq, fun k₂' hk₂' ↦ ?_⟩
  have hle : D₂.blockSubspace k₂' ≤ D₂.blockSubspace k₂ := (hk₂'.symm.trans heq).le
  have hsub : (⨆ r ∈ ({k₂'} : Finset _), D₂.blockSubspace r) ≤
      (⨆ r ∈ ({k₂} : Finset _), D₂.blockSubspace r) := by simpa using hle
  exact Finset.mem_singleton.mp ((D₂.blockSubspace_biSup_le_iff {k₂'} {k₂}).mp hsub
    (Finset.mem_singleton_self k₂'))

private lemma blockComponent_eq_of_blockSubspace_eq (D₁ D₂ : RealJordanDecomp A)
    (e : Fin D₁.numBlocks ≃ Fin D₂.numBlocks)
    (he : ∀ k₁ : Fin D₁.numBlocks, D₁.blockSubspace k₁ = D₂.blockSubspace (e k₁))
    (x₀ : Fin d → ℝ) (k₁ : Fin D₁.numBlocks) :
    D₁.blockComponent x₀ k₁ = D₂.blockComponent x₀ (e k₁) := by
  have hsum2 : ∑ k₂ : Fin D₂.numBlocks, D₂.blockComponent x₀ k₂ =
      ∑ k₁' : Fin D₁.numBlocks, D₂.blockComponent x₀ (e k₁') :=
    (Fintype.sum_equiv e (fun k₁' ↦ D₂.blockComponent x₀ (e k₁'))
      (fun k₂ ↦ D₂.blockComponent x₀ k₂) fun _ ↦ rfl).symm
  have hdiff : ∑ k₁' : Fin D₁.numBlocks,
      (D₁.blockComponent x₀ k₁' - D₂.blockComponent x₀ (e k₁')) = 0 := by
    rw [Finset.sum_sub_distrib, D₁.sum_blockComponent, ← hsum2, D₂.sum_blockComponent, sub_self]
  let z : Fin D₁.numBlocks → Fin d → ℝ :=
    fun k₁' ↦ D₁.blockComponent x₀ k₁' - D₂.blockComponent x₀ (e k₁')
  have hz_mem : ∀ k₁', z k₁' ∈ D₁.blockSubspace k₁' := fun k₁' ↦
    Submodule.sub_mem _ (D₁.blockComponent_mem_blockSubspace x₀ k₁')
      ((he k₁') ▸ D₂.blockComponent_mem_blockSubspace x₀ (e k₁'))
  have hz_coord : ∀ k₁', D₁.Q⁻¹ *ᵥ z k₁' ∈ D₁.coordBlockSubspace k₁' := fun k₁' ↦ by
    have hmem := hz_mem k₁'
    rw [D₁.blockSubspace_def] at hmem
    obtain ⟨y, hy, hyz⟩ := hmem
    have hy_eq : D₁.Q⁻¹ *ᵥ z k₁' = y := by
      rw [← hyz, mulVecLin_apply, mulVec_mulVec, D₁.Q_inv_mul, one_mulVec]
    rwa [hy_eq]
  have hsum_coord : ∑ k₁' : Fin D₁.numBlocks, D₁.Q⁻¹ *ᵥ z k₁' = 0 := by
    rw [← mulVec_sum, show ∑ k₁', z k₁' = 0 from hdiff, mulVec_zero]
  have hproj := congrArg (D₁.coordProj k₁) hsum_coord
  rw [map_sum, map_zero, Finset.sum_eq_single k₁] at hproj
  · have hself : D₁.coordProj k₁ (D₁.Q⁻¹ *ᵥ z k₁) = D₁.Q⁻¹ *ᵥ z k₁ := by
      ext r; simp only [coordProj_apply]; split_ifs with hr
      · rfl
      · exact (mem_coordBlockSubspace_iff.mp (hz_coord k₁) r hr).symm
    rw [hself] at hproj
    have hz0 : z k₁ = 0 := by
      have h' := congrArg (D₁.Q *ᵥ ·) hproj
      rwa [mulVec_mulVec, D₁.mul_Q_inv, one_mulVec, mulVec_zero] at h'
    exact sub_eq_zero.mp hz0
  · intro k₁' _ hk₁'
    ext r; simp only [coordProj_apply, Pi.zero_apply]; split_ifs with hr
    · exact mem_coordBlockSubspace_iff.mp (hz_coord k₁') r (hr ▸ hk₁'.symm)
    · rfl
  · intro hm; exact absurd (Finset.mem_univ k₁) hm

private lemma blockWeightNorm_eq_norm_blockComponent_real (D : RealJordanDecomp A)
    (i : Fin D.kReal) (hq : ∑ r : Fin d, (D.Q r (D.realCol i)) ^ 2 = 1) (x₀ : Fin d → ℝ) :
    D.blockWeightNorm x₀ (D.realBlock i) =
      Real.sqrt (∑ r : Fin d, (D.blockComponent x₀ (D.realBlock i) r) ^ 2) := by
  have hcomp : ∀ r : Fin d, D.blockComponent x₀ (D.realBlock i) r =
      D.tildeInit x₀ (D.realCol i) * D.Q r (D.realCol i) := by
    intro r
    rw [blockComponent_def, mulVec, dotProduct, Finset.sum_eq_single (D.realCol i)]
    · simp [coordProj_apply, mul_comm]
    · intro s _ hs
      have hne : D.blockOfDim s ≠ D.realBlock i := fun h ↦
        hs ((D.blockOfDim_eq_realBlock_iff s i).mp h)
      simp [coordProj_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [blockWeightNorm_realBlock]
  have hsum : ∑ r : Fin d, (D.blockComponent x₀ (D.realBlock i) r) ^ 2 =
      (D.tildeInit x₀ (D.realCol i)) ^ 2 := by
    calc
      ∑ r : Fin d, (D.blockComponent x₀ (D.realBlock i) r) ^ 2 =
          ∑ r : Fin d, (D.tildeInit x₀ (D.realCol i)) ^ 2 * (D.Q r (D.realCol i)) ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hcomp r]; ring
      _ = (D.tildeInit x₀ (D.realCol i)) ^ 2 * ∑ r : Fin d, (D.Q r (D.realCol i)) ^ 2 := by
        rw [Finset.mul_sum]
      _ = (D.tildeInit x₀ (D.realCol i)) ^ 2 := by rw [hq, mul_one]
  rw [hsum, Real.sqrt_sq_eq_abs]

private lemma complexCol_action (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    A *ᵥ D.Q.col (D.complexColFst j) =
      D.complexRe j • D.Q.col (D.complexColFst j) +
        D.complexIm j • D.Q.col (D.complexColSnd j) ∧
    A *ᵥ D.Q.col (D.complexColSnd j) =
      (-D.complexIm j) • D.Q.col (D.complexColFst j) +
        D.complexRe j • D.Q.col (D.complexColSnd j) := by
  have hAQ := D.mul_Q_eq
  constructor
  · ext r
    have h1 := congrFun (congrFun hAQ r) (D.complexColFst j)
    rw [Matrix.mul_apply, Matrix.mul_apply] at h1
    rw [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [col_apply] at h1 ⊢
    rw [h1, Finset.sum_eq_add_of_mem (D.complexColFst j) (D.complexColSnd j)
      (Finset.mem_univ _) (Finset.mem_univ _) (D.complexColFst_ne_complexColSnd j j)
      (fun s _ h ↦ by
        have hne : D.blockOfDim s ≠ D.blockOfDim (D.complexColFst j) := by
          rw [D.blockOfDim_complexColFst]
          exact fun hb ↦ ((D.blockOfDim_eq_complexBlock_iff s j).mp hb).elim h.1 h.2
        rw [D.jordanMatrix_apply_of_blockOfDim_ne hne, mul_zero])]
    simp; ring
  · ext r
    have h1 := congrFun (congrFun hAQ r) (D.complexColSnd j)
    rw [Matrix.mul_apply, Matrix.mul_apply] at h1
    rw [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [col_apply] at h1 ⊢
    rw [h1, Finset.sum_eq_add_of_mem (D.complexColFst j) (D.complexColSnd j)
      (Finset.mem_univ _) (Finset.mem_univ _) (D.complexColFst_ne_complexColSnd j j)
      (fun s _ h ↦ by
        have hne : D.blockOfDim s ≠ D.blockOfDim (D.complexColSnd j) := by
          rw [D.blockOfDim_complexColSnd]
          exact fun hb ↦ ((D.blockOfDim_eq_complexBlock_iff s j).mp hb).elim h.1 h.2
        rw [D.jordanMatrix_apply_of_blockOfDim_ne hne, mul_zero])]
    simp; ring

private lemma blockComponent_complexBlock_eq (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    (j : Fin D.kComplex) :
    D.blockComponent x₀ (D.complexBlock j) =
      D.tildeInit x₀ (D.complexColFst j) • D.Q.col (D.complexColFst j) +
        D.tildeInit x₀ (D.complexColSnd j) • D.Q.col (D.complexColSnd j) := by
  ext r
  rw [blockComponent_def, mulVec, dotProduct, Finset.sum_eq_add_of_mem (D.complexColFst j)
    (D.complexColSnd j) (Finset.mem_univ _) (Finset.mem_univ _)
    (D.complexColFst_ne_complexColSnd j j) (fun s _ h ↦ by
      have hne : D.blockOfDim s ≠ D.complexBlock j := fun hb ↦
        ((D.blockOfDim_eq_complexBlock_iff s j).mp hb).elim h.1 h.2
      simp [coordProj_apply, hne])]
  simp [coordProj_apply]; ring

private lemma complex_blockWeightNorm_eq (D₁ D₂ : RealJordanDecomp A)
    (j₁ : Fin D₁.kComplex) (j₂ : Fin D₂.kComplex)
    (hb₂ : D₂.complexIm j₂ ≠ 0)
    (hn₁ : ∑ r : Fin d, ((D₁.Q r (D₁.complexColFst j₁)) ^ 2 +
      (D₁.Q r (D₁.complexColSnd j₁)) ^ 2) = 1)
    (hn₂ : ∑ r : Fin d, ((D₂.Q r (D₂.complexColFst j₂)) ^ 2 +
      (D₂.Q r (D₂.complexColSnd j₂)) ^ 2) = 1)
    (hsub : D₁.blockSubspace (D₁.complexBlock j₁) = D₂.blockSubspace (D₂.complexBlock j₂))
    {x₀ : Fin d → ℝ}
    (hcomp : D₁.blockComponent x₀ (D₁.complexBlock j₁) =
      D₂.blockComponent x₀ (D₂.complexBlock j₂)) :
    D₁.blockWeightNorm x₀ (D₁.complexBlock j₁) = D₂.blockWeightNorm x₀ (D₂.complexBlock j₂) := by
  let u₁ := D₁.Q.col (D₁.complexColFst j₁); let v₁ := D₁.Q.col (D₁.complexColSnd j₁)
  let u₂ := D₂.Q.col (D₂.complexColFst j₂); let v₂ := D₂.Q.col (D₂.complexColSnd j₂)
  have hu₂_mem : u₂ ∈ Submodule.span ℝ {u₁, v₁} := by
    rw [← D₁.blockSubspace_complexBlock j₁, hsub, D₂.blockSubspace_complexBlock j₂]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hv₂_mem : v₂ ∈ Submodule.span ℝ {u₁, v₁} := by
    rw [← D₁.blockSubspace_complexBlock j₁, hsub, D₂.blockSubspace_complexBlock j₂]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨α, β, hu₂_eq⟩ : ∃ α β : ℝ, u₂ = α • u₁ + β • v₁ := by
    rw [Submodule.mem_span_pair] at hu₂_mem; rcases hu₂_mem with ⟨α, β, h⟩; exact ⟨α, β, h.symm⟩
  obtain ⟨γ, δ, hv₂_eq⟩ : ∃ γ δ : ℝ, v₂ = γ • u₁ + δ • v₁ := by
    rw [Submodule.mem_span_pair] at hv₂_mem; rcases hv₂_mem with ⟨γ, δ, h⟩; exact ⟨γ, δ, h.symm⟩
  have hlin1 : ∀ p q : ℝ, p • u₁ + q • v₁ = 0 → p = 0 ∧ q = 0 := by
    intro p q hpq
    have h' := congrArg (D₁.Q⁻¹ *ᵥ ·) hpq
    rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_zero] at h'
    have hq1 : D₁.Q⁻¹ *ᵥ u₁ = Pi.single (D₁.complexColFst j₁) 1 := by
      have : u₁ = D₁.Q *ᵥ Pi.single (D₁.complexColFst j₁) 1 := by ext s; simp [u₁]
      rw [this, mulVec_mulVec, D₁.Q_inv_mul, one_mulVec]
    have hq2 : D₁.Q⁻¹ *ᵥ v₁ = Pi.single (D₁.complexColSnd j₁) 1 := by
      have : v₁ = D₁.Q *ᵥ Pi.single (D₁.complexColSnd j₁) 1 := by ext s; simp [v₁]
      rw [this, mulVec_mulVec, D₁.Q_inv_mul, one_mulVec]
    rw [hq1, hq2] at h'
    exact ⟨by simpa [(D₁.complexColFst_ne_complexColSnd j₁ j₁).symm] using
        congrFun h' (D₁.complexColFst j₁),
      by simpa [D₁.complexColFst_ne_complexColSnd j₁ j₁] using
        congrFun h' (D₁.complexColSnd j₁)⟩
  obtain ⟨hAu₁, hAv₁⟩ := D₁.complexCol_action j₁
  obtain ⟨hAu₂, hAv₂⟩ := D₂.complexCol_action j₂
  have hcomm1 : (D₁.complexRe j₁ * α - D₁.complexIm j₁ * β - D₂.complexRe j₂ * α -
      D₂.complexIm j₂ * γ) • u₁ +
      (D₁.complexIm j₁ * α + D₁.complexRe j₁ * β - D₂.complexRe j₂ * β -
      D₂.complexIm j₂ * δ) • v₁ = 0 := by
    have h1 : A *ᵥ u₂ = (D₁.complexRe j₁ * α - D₁.complexIm j₁ * β) • u₁ +
        (D₁.complexIm j₁ * α + D₁.complexRe j₁ * β) • v₁ := by
      rw [hu₂_eq, mulVec_add, mulVec_smul, mulVec_smul]
      change α • (A *ᵥ D₁.Q.col (D₁.complexColFst j₁)) +
        β • (A *ᵥ D₁.Q.col (D₁.complexColSnd j₁)) = _
      rw [hAu₁, hAv₁]; ext r; simp [u₁, v₁]; ring
    have h2 : A *ᵥ u₂ = (D₂.complexRe j₂ * α + D₂.complexIm j₂ * γ) • u₁ +
        (D₂.complexRe j₂ * β + D₂.complexIm j₂ * δ) • v₁ := by
      change A *ᵥ D₂.Q.col (D₂.complexColFst j₂) = _
      rw [hAu₂]; change D₂.complexRe j₂ • u₂ + D₂.complexIm j₂ • v₂ = _
      rw [hu₂_eq, hv₂_eq]; ext r; simp; ring
    ext r; have hr := congrFun (h1.symm.trans h2) r; simp at hr ⊢; linarith
  have hcomm2 : (D₁.complexRe j₁ * γ - D₁.complexIm j₁ * δ + D₂.complexIm j₂ * α -
      D₂.complexRe j₂ * γ) • u₁ +
      (D₁.complexIm j₁ * γ + D₁.complexRe j₁ * δ + D₂.complexIm j₂ * β -
      D₂.complexRe j₂ * δ) • v₁ = 0 := by
    have h1 : A *ᵥ v₂ = (D₁.complexRe j₁ * γ - D₁.complexIm j₁ * δ) • u₁ +
        (D₁.complexIm j₁ * γ + D₁.complexRe j₁ * δ) • v₁ := by
      rw [hv₂_eq, mulVec_add, mulVec_smul, mulVec_smul]
      change γ • (A *ᵥ D₁.Q.col (D₁.complexColFst j₁)) +
        δ • (A *ᵥ D₁.Q.col (D₁.complexColSnd j₁)) = _
      rw [hAu₁, hAv₁]; ext r; simp [u₁, v₁]; ring
    have h2 : A *ᵥ v₂ = (-D₂.complexIm j₂ * α + D₂.complexRe j₂ * γ) • u₁ +
        (-D₂.complexIm j₂ * β + D₂.complexRe j₂ * δ) • v₁ := by
      change A *ᵥ D₂.Q.col (D₂.complexColSnd j₂) = _
      rw [hAv₂]; change (-D₂.complexIm j₂) • u₂ + D₂.complexRe j₂ • v₂ = _
      rw [hu₂_eq, hv₂_eq]; ext r; simp; ring
    ext r; have hr := congrFun (h1.symm.trans h2) r; simp at hr ⊢; linarith
  obtain ⟨e1, e2⟩ := hlin1 _ _ hcomm1
  obtain ⟨e3, e4⟩ := hlin1 _ _ hcomm2
  have hdet_ne : α * δ - β * γ ≠ 0 := by
    intro h0
    have hlin2 : ∀ p q : ℝ, p • u₂ + q • v₂ = 0 → p = 0 ∧ q = 0 := by
      intro p q hpq
      have h' := congrArg (D₂.Q⁻¹ *ᵥ ·) hpq
      rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_zero] at h'
      have hq1 : D₂.Q⁻¹ *ᵥ u₂ = Pi.single (D₂.complexColFst j₂) 1 := by
        have : u₂ = D₂.Q *ᵥ Pi.single (D₂.complexColFst j₂) 1 := by ext s; simp [u₂]
        rw [this, mulVec_mulVec, D₂.Q_inv_mul, one_mulVec]
      have hq2 : D₂.Q⁻¹ *ᵥ v₂ = Pi.single (D₂.complexColSnd j₂) 1 := by
        have : v₂ = D₂.Q *ᵥ Pi.single (D₂.complexColSnd j₂) 1 := by ext s; simp [v₂]
        rw [this, mulVec_mulVec, D₂.Q_inv_mul, one_mulVec]
      rw [hq1, hq2] at h'
      exact ⟨by simpa [(D₂.complexColFst_ne_complexColSnd j₂ j₂).symm] using
          congrFun h' (D₂.complexColFst j₂),
        by simpa [D₂.complexColFst_ne_complexColSnd j₂ j₂] using
          congrFun h' (D₂.complexColSnd j₂)⟩
    have hα0 : α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
      have h1 : δ • u₂ + (-β) • v₂ = 0 := by
        rw [hu₂_eq, hv₂_eq]; ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, neg_mul]
        linear_combination u₁ r * h0
      have h2 : (-γ) • u₂ + α • v₂ = 0 := by
        rw [hu₂_eq, hv₂_eq]; ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, neg_mul]
        linear_combination v₁ r * h0
      obtain ⟨hδ, hβ⟩ := hlin2 _ _ h1
      obtain ⟨hγ, hα⟩ := hlin2 _ _ h2
      exact ⟨hα, neg_eq_zero.mp hβ, neg_eq_zero.mp hγ, hδ⟩
    have hu₂0 : u₂ = 0 := by rw [hu₂_eq, hα0.1, hα0.2.1]; simp
    have hv₂0 : v₂ = 0 := by rw [hv₂_eq, hα0.2.2.1, hα0.2.2.2]; simp
    have hzero : ∑ r : Fin d, ((D₂.Q r (D₂.complexColFst j₂)) ^ 2 +
        (D₂.Q r (D₂.complexColSnd j₂)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        have h1 : D₂.Q r (D₂.complexColFst j₂) = 0 := congrFun hu₂0 r
        have h2 : D₂.Q r (D₂.complexColSnd j₂) = 0 := congrFun hv₂0 r
        simp [h1, h2]
    linarith [hn₂]
  have htr : (D₁.complexRe j₁ - D₂.complexRe j₂) * (α * δ - β * γ) = 0 := by
    have hsum_tr : 2 * (D₁.complexRe j₁ - D₂.complexRe j₂) * (α * δ - β * γ) = 0 := by
      linear_combination δ * e1 - γ * e2 - β * e3 + α * e4
    linarith
  have ha_eq : D₁.complexRe j₁ = D₂.complexRe j₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp htr).resolve_right hdet_ne)
  rw [ha_eq] at e1 e2 e3 e4
  have hb_sq : (D₁.complexIm j₁ ^ 2 - D₂.complexIm j₂ ^ 2) * (α * δ - β * γ) = 0 := by
    have h1 : D₁.complexIm j₁ * β = -D₂.complexIm j₂ * γ := by linarith [e1]
    have h2 : D₁.complexIm j₁ * α = D₂.complexIm j₂ * δ := by linarith [e2]
    have h3 : D₁.complexIm j₁ * δ = D₂.complexIm j₂ * α := by linarith [e3]
    have h4 : D₁.complexIm j₁ * γ = -D₂.complexIm j₂ * β := by linarith [e4]
    have hdet1 : D₁.complexIm j₁ ^ 2 * (α * δ - β * γ) =
        (D₁.complexIm j₁ * α) * (D₁.complexIm j₁ * δ) -
          (D₁.complexIm j₁ * β) * (D₁.complexIm j₁ * γ) := by ring
    have hdet2 : (D₁.complexIm j₁ * α) * (D₁.complexIm j₁ * δ) -
          (D₁.complexIm j₁ * β) * (D₁.complexIm j₁ * γ) =
        D₂.complexIm j₂ ^ 2 * (α * δ - β * γ) := by rw [h1, h2, h3, h4]; ring
    linarith [hdet1, hdet2]
  have hb_cases : D₁.complexIm j₁ = D₂.complexIm j₂ ∨ D₁.complexIm j₁ = -D₂.complexIm j₂ := by
    have hsq0 : (D₁.complexIm j₁ - D₂.complexIm j₂) * (D₁.complexIm j₁ + D₂.complexIm j₂) = 0 := by
      have := (mul_eq_zero.mp hb_sq).resolve_right hdet_ne; linarith
    rcases mul_eq_zero.mp hsq0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hconf : (δ = α ∧ γ = -β) ∨ (δ = -α ∧ γ = β) := by
    rcases hb_cases with hbeq | hbneg
    · left
      have h1 : D₂.complexIm j₂ * (β + γ) = 0 := by rw [hbeq] at e1; linarith
      have h2 : D₂.complexIm j₂ * (α - δ) = 0 := by rw [hbeq] at e2; linarith
      exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hb₂)).symm,
        eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h1).resolve_left hb₂)⟩
    · right
      have h1 : D₂.complexIm j₂ * (β - γ) = 0 := by rw [hbneg] at e1; linarith
      have h2 : D₂.complexIm j₂ * (α + δ) = 0 := by rw [hbneg] at e2; linarith
      exact ⟨eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h2).resolve_left hb₂),
        (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hb₂)).symm⟩
  -- Norm preservation: `‖u₂‖² + ‖v₂‖² = (α² + β²)(‖u₁‖² + ‖v₁‖²)` so `α² + β² = 1`!
  have hnorm_scale : α ^ 2 + β ^ 2 = 1 := by
    have hpt : ∀ r : Fin d, (u₂ r) ^ 2 + (v₂ r) ^ 2 =
        (α ^ 2 + β ^ 2) * ((u₁ r) ^ 2 + (v₁ r) ^ 2) := by
      intro r
      have hu2r : u₂ r = α * u₁ r + β * v₁ r := by simpa using congrFun hu₂_eq r
      have hv2r : v₂ r = γ * u₁ r + δ * v₁ r := by simpa using congrFun hv₂_eq r
      rcases hconf with ⟨hδ, hγ⟩ | ⟨hδ, hγ⟩ <;> rw [hu2r, hv2r, hδ, hγ] <;> ring
    have hsum : ∑ r : Fin d, ((u₂ r) ^ 2 + (v₂ r) ^ 2) =
        (α ^ 2 + β ^ 2) * ∑ r : Fin d, ((u₁ r) ^ 2 + (v₁ r) ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ hpt r
    have h1 : ∑ r : Fin d, ((u₁ r) ^ 2 + (v₁ r) ^ 2) = 1 := hn₁
    have h2 : ∑ r : Fin d, ((u₂ r) ^ 2 + (v₂ r) ^ 2) = 1 := hn₂
    rw [h1, h2, mul_one] at hsum; exact hsum.symm
  -- Now compare the coordinates of `blockComponent`:
  rw [D₁.blockComponent_complexBlock_eq x₀ j₁, D₂.blockComponent_complexBlock_eq x₀ j₂] at hcomp
  let c₁ := D₁.tildeInit x₀ (D₁.complexColFst j₁); let s₁ := D₁.tildeInit x₀ (D₁.complexColSnd j₁)
  let c₂ := D₂.tildeInit x₀ (D₂.complexColFst j₂); let s₂ := D₂.tildeInit x₀ (D₂.complexColSnd j₂)
  have hrel : (c₁ - (α * c₂ + γ * s₂)) • u₁ + (s₁ - (β * c₂ + δ * s₂)) • v₁ = 0 := by
    have hcomp' : c₁ • u₁ + s₁ • v₁ = c₂ • u₂ + s₂ • v₂ := hcomp
    rw [hu₂_eq, hv₂_eq] at hcomp'
    ext r; have hr := congrFun hcomp' r; simp at hr ⊢; linarith
  obtain ⟨hc1, hs1⟩ := hlin1 _ _ hrel
  have hc1_eq : c₁ = α * c₂ + γ * s₂ := sub_eq_zero.mp hc1
  have hs1_eq : s₁ = β * c₂ + δ * s₂ := sub_eq_zero.mp hs1
  rw [blockWeightNorm_complexBlock, blockWeightNorm_complexBlock]
  congr 1
  change c₁ ^ 2 + s₁ ^ 2 = c₂ ^ 2 + s₂ ^ 2
  rcases hconf with ⟨hδ, hγ⟩ | ⟨hδ, hγ⟩
  · rw [hc1_eq, hs1_eq, hδ, hγ]
    calc
      (α * c₂ + -β * s₂) ^ 2 + (β * c₂ + α * s₂) ^ 2 = (α ^ 2 + β ^ 2) * (c₂ ^ 2 + s₂ ^ 2) := by
        ring
      _ = c₂ ^ 2 + s₂ ^ 2 := by rw [hnorm_scale, one_mul]
  · rw [hc1_eq, hs1_eq, hδ, hγ]
    calc
      (α * c₂ + β * s₂) ^ 2 + (β * c₂ + -α * s₂) ^ 2 = (α ^ 2 + β ^ 2) * (c₂ ^ 2 + s₂ ^ 2) := by
        ring
      _ = c₂ ^ 2 + s₂ ^ 2 := by rw [hnorm_scale, one_mul]

/-- Invariance of `ICIS` under complex-unit normalized real Jordan decompositions of `A`. -/
theorem icis_eq_of_isComplexUnitNormalized (D₁ D₂ : RealJordanDecomp A)
    (hdist₁ : D₁.HasDistinctEigenvalues) (hdist₂ : D₂.HasDistinctEigenvalues)
    (hn₁ : D₁.IsComplexUnitNormalized) (hn₂ : D₂.IsComplexUnitNormalized)
    (x₀ : Fin d → ℝ) : D₁.icis x₀ = D₂.icis x₀ := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    have hk1 : D₁.numBlocks = 0 := by have := D₁.dim_eq; rw [numBlocks_def]; omega
    have hk2 : D₂.numBlocks = 0 := by have := D₂.dim_eq; rw [numBlocks_def]; omega
    have hn1 : ¬ (Finset.univ : Finset (Fin D₁.numBlocks)).Nonempty := fun ⟨k, _⟩ ↦ by
      have hk := k.2; omega
    have hn2 : ¬ (Finset.univ : Finset (Fin D₂.numBlocks)).Nonempty := fun ⟨k, _⟩ ↦ by
      have hk := k.2; omega
    rw [icis_def, icis_def, dite_eq_right hn1, dite_eq_right hn2]
  · have hne : NeZero d := ⟨hd0⟩
    have hex1 := fun k₁ ↦ exists_unique_block_eq D₁ D₂ hdist₁ hdist₂ k₁
    have hex2 := fun k₂ ↦ exists_unique_block_eq D₂ D₁ hdist₂ hdist₁ k₂
    choose f hf _ using hex1
    choose g hg _ using hex2
    have hgf : ∀ k₁, g (f k₁) = k₁ := fun k₁ ↦ by
      have h1 : D₁.blockSubspace k₁ = D₁.blockSubspace (g (f k₁)) := (hf k₁).trans (hg (f k₁))
      have hle : (⨆ r ∈ ({k₁} : Finset _), D₁.blockSubspace r) ≤
          (⨆ r ∈ ({g (f k₁)} : Finset _), D₁.blockSubspace r) := by simpa using h1.le
      exact (Finset.mem_singleton.mp ((D₁.blockSubspace_biSup_le_iff {k₁} {g (f k₁)}).mp hle
        (Finset.mem_singleton_self k₁))).symm
    have hfg : ∀ k₂, f (g k₂) = k₂ := fun k₂ ↦ by
      have h1 : D₂.blockSubspace k₂ = D₂.blockSubspace (f (g k₂)) := (hg k₂).trans (hf (g k₂))
      have hle : (⨆ r ∈ ({k₂} : Finset _), D₂.blockSubspace r) ≤
          (⨆ r ∈ ({f (g k₂)} : Finset _), D₂.blockSubspace r) := by simpa using h1.le
      exact (Finset.mem_singleton.mp ((D₂.blockSubspace_biSup_le_iff {k₂} {f (g k₂)}).mp hle
        (Finset.mem_singleton_self k₂))).symm
    let e : Fin D₁.numBlocks ≃ Fin D₂.numBlocks := ⟨f, g, hgf, hfg⟩
    have hcomp_eq : ∀ k₁, D₁.blockComponent x₀ k₁ = D₂.blockComponent x₀ (e k₁) :=
      fun k₁ ↦ blockComponent_eq_of_blockSubspace_eq D₁ D₂ e hf x₀ k₁
    have hnorm_eq : ∀ k₁ : Fin D₁.numBlocks,
        D₁.blockWeightNorm x₀ k₁ = D₂.blockWeightNorm x₀ (e k₁) := by
      intro k₁
      have hsub_k : D₁.blockSubspace k₁ = D₂.blockSubspace (e k₁) := hf k₁
      have hfin_eq : Module.finrank ℝ (D₁.blockSubspace k₁) =
          Module.finrank ℝ (D₂.blockSubspace (e k₁)) := by rw [hsub_k]
      obtain ⟨u₁, hu₁⟩ := D₁.blockEquiv.surjective k₁
      obtain ⟨u₂, hu₂⟩ := D₂.blockEquiv.surjective (e k₁)
      rw [← hu₂, ← hu₁] at hfin_eq hsub_k
      rcases u₁ with i₁ | j₁ <;> rcases u₂ with i₂ | j₂
      · rw [D₁.blockEquiv_inl] at hu₁; rw [D₂.blockEquiv_inl] at hu₂
        have hc := hcomp_eq k₁
        rw [← hu₂, ← hu₁] at hc
        rw [← hu₂, ← hu₁,
          D₁.blockWeightNorm_eq_norm_blockComponent_real i₁
            ((isComplexUnitNormalized_iff.mp hn₁).1 i₁) x₀,
          D₂.blockWeightNorm_eq_norm_blockComponent_real i₂
            ((isComplexUnitNormalized_iff.mp hn₂).1 i₂) x₀, hc]
      · rw [D₁.blockEquiv_inl, D₁.finrank_blockSubspace_realBlock,
          D₂.blockEquiv_inr, D₂.finrank_blockSubspace_complexBlock] at hfin_eq
        omega
      · rw [D₁.blockEquiv_inr, D₁.finrank_blockSubspace_complexBlock,
          D₂.blockEquiv_inl, D₂.finrank_blockSubspace_realBlock] at hfin_eq
        omega
      · rw [D₁.blockEquiv_inr] at hu₁ hsub_k; rw [D₂.blockEquiv_inr] at hu₂ hsub_k
        have hc := hcomp_eq k₁
        rw [← hu₂, ← hu₁] at hc
        rw [← hu₂, ← hu₁]
        exact complex_blockWeightNorm_eq D₁ D₂ j₁ j₂
          ((hasDistinctEigenvalues_iff.mp hdist₂).2.1 j₂)
          ((isComplexUnitNormalized_iff.mp hn₁).2 j₁)
          ((isComplexUnitNormalized_iff.mp hn₂).2 j₂) hsub_k hc
    have hne1 : (Finset.univ : Finset (Fin D₁.numBlocks)).Nonempty :=
      ⟨D₁.blockOfDim ⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
    have hne2 : (Finset.univ : Finset (Fin D₂.numBlocks)).Nonempty :=
      ⟨e (D₁.blockOfDim ⟨0, NeZero.pos d⟩), Finset.mem_univ _⟩
    rw [icis_def, icis_def, dite_eq_left hne1, dite_eq_left hne2]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' hne2 _ fun k₂ _ ↦ ?_
      have hegk : e (g k₂) = k₂ := hfg k₂
      rw [← hegk, ← hnorm_eq (g k₂)]
      exact Finset.inf'_le (fun k₁ ↦ D₁.blockWeightNorm x₀ k₁) (Finset.mem_univ (g k₂))
    · refine Finset.le_inf' hne1 _ fun k₁ _ ↦ ?_
      rw [hnorm_eq k₁]
      exact Finset.inf'_le (fun k₂ ↦ D₂.blockWeightNorm x₀ k₂) (Finset.mem_univ (e k₁))

/-- In the purely real orthogonal case (`kComplex = 0` and `Q ∈ orthogonalGroup (Fin d) ℝ`),
`ICIS(x₀; A)` equals `min_i |(Qᵀ x₀)_i|`. -/
theorem icis_eq_of_orthogonal_real [NeZero d] (D : RealJordanDecomp A) (hk : D.kComplex = 0)
    (hQ : D.Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    D.icis x₀ =
      Finset.univ.inf' ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
        (fun i : Fin d ↦ |(D.Qᵀ *ᵥ x₀) i|) := by
  have hQinv : D.Q⁻¹ = D.Qᵀ := Matrix.inv_eq_right_inv ((mem_orthogonalGroup_iff _ _).mp hQ)
  have hk_eq : D.kReal = d := by have := D.dim_eq; omega
  have hnum_eq : D.numBlocks = d := by rw [numBlocks_def, hk, hk_eq, add_zero]
  let e : Fin d ≃ Fin D.numBlocks := finCongr hnum_eq.symm
  let eR : Fin d ≃ Fin D.kReal := finCongr hk_eq.symm
  have hneB : (Finset.univ : Finset (Fin D.numBlocks)).Nonempty :=
    ⟨e ⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
  have hneD : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
  rw [icis_def, dite_eq_left hneB]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hneD _ fun i _ ↦ ?_
    let k : Fin D.numBlocks := D.realBlock (eR i)
    refine (Finset.inf'_le (fun k' ↦ D.blockWeightNorm x₀ k') (Finset.mem_univ k)).trans ?_
    rw [blockWeightNorm_realBlock, tildeInit_def, hQinv]
    have hcol : D.realCol (eR i) = i := by ext; simp [eR]
    rw [hcol]
  · refine Finset.le_inf' hneB _ fun k _ ↦ ?_
    obtain ⟨u, rfl⟩ := D.blockEquiv.surjective k
    rcases u with i | j
    · rw [blockEquiv_inl, blockWeightNorm_realBlock, tildeInit_def, hQinv]
      exact Finset.inf'_le (fun r : Fin d ↦ |(D.Qᵀ *ᵥ x₀) r|) (Finset.mem_univ (D.realCol i))
    · exact Fin.elim0 (hk ▸ j)

/-! ### Matrix Exponential and Linear Independence of Fundamental Solutions -/

/-- The `d` real modal fundamental solution functions `ψ₁, …, ψ_d : ℝ → ℝ`:
`exp (realEig i * t)` for real blocks, `exp (complexRe j * t) * cos (complexIm j * t)` for the
first coordinate of a complex block, and `exp (complexRe j * t) * sin (complexIm j * t)` for the
second coordinate. -/
def fundamentalSolutions (D : RealJordanDecomp A) (r : Fin d) (t : ℝ) : ℝ :=
  match D.dimEquiv.symm r with
  | Sum.inl i => Real.exp (D.realEig i * t)
  | Sum.inr (j, 0) => Real.exp (D.complexRe j * t) * Real.cos (D.complexIm j * t)
  | Sum.inr (j, 1) => Real.exp (D.complexRe j * t) * Real.sin (D.complexIm j * t)

theorem fundamentalSolutions_def (D : RealJordanDecomp A) (r : Fin d) (t : ℝ) :
    D.fundamentalSolutions r t =
      match D.dimEquiv.symm r with
      | Sum.inl i => Real.exp (D.realEig i * t)
      | Sum.inr (j, 0) => Real.exp (D.complexRe j * t) * Real.cos (D.complexIm j * t)
      | Sum.inr (j, 1) => Real.exp (D.complexRe j * t) * Real.sin (D.complexIm j * t) := by rfl

@[simp, grind =] theorem fundamentalSolutions_realCol (D : RealJordanDecomp A) (i : Fin D.kReal)
    (t : ℝ) : D.fundamentalSolutions (D.realCol i) t = Real.exp (D.realEig i * t) := by
  rw [← D.dimEquiv_inl i, fundamentalSolutions_def, Equiv.symm_apply_apply]

@[simp, grind =] theorem fundamentalSolutions_complexColFst (D : RealJordanDecomp A)
    (j : Fin D.kComplex) (t : ℝ) :
    D.fundamentalSolutions (D.complexColFst j) t =
      Real.exp (D.complexRe j * t) * Real.cos (D.complexIm j * t) := by
  rw [← D.dimEquiv_inr_zero j, fundamentalSolutions_def, Equiv.symm_apply_apply]

@[simp, grind =] theorem fundamentalSolutions_complexColSnd (D : RealJordanDecomp A)
    (j : Fin D.kComplex) (t : ℝ) :
    D.fundamentalSolutions (D.complexColSnd j) t =
      Real.exp (D.complexRe j * t) * Real.sin (D.complexIm j * t) := by
  rw [← D.dimEquiv_inr_one j, fundamentalSolutions_def, Equiv.symm_apply_apply]

/-- Explicit matrix exponential `exp (t • D.jordanMatrix)` into scalar exponentials and `2 × 2`
scaled rotation blocks `exp (a_j * t) • planarRot (-b_j * t)`. -/
theorem exp_smul_jordanMatrix_eq (D : RealJordanDecomp A) (t : ℝ) :
    NormedSpace.exp (t • D.jordanMatrix) =
      reindex D.dimEquiv D.dimEquiv
        (fromBlocks (diagonal fun i ↦ Real.exp (D.realEig i * t)) 0 0
          (Matrix.of fun p q : Fin D.kComplex × Fin 2 ↦
            if p.1 = q.1 then
              (Real.exp (D.complexRe p.1 * t) • planarRot (-D.complexIm p.1 * t)) p.2 q.2
            else 0)) := by
  let M : Matrix (Fin D.kReal ⊕ Fin D.kComplex × Fin 2)
      (Fin D.kReal ⊕ Fin D.kComplex × Fin 2) ℝ :=
    fromBlocks (diagonal fun i ↦ D.realEig i) 0 0
      (modalDampedMatrix (fun j ↦ -D.complexRe j) (fun j ↦ -D.complexIm j))
  have hJ : D.jordanMatrix = reindex D.dimEquiv D.dimEquiv M := by
    rw [jordanMatrix_def, mkJordanMatrix_def, ← D.dimEquiv_def]
  have hsmul_reindex : t • reindex D.dimEquiv D.dimEquiv M =
      reindex D.dimEquiv D.dimEquiv (t • M) := by ext i j; simp
  have hreindex_pow : ∀ n : ℕ, (t • reindex D.dimEquiv D.dimEquiv M) ^ n =
      reindex D.dimEquiv D.dimEquiv ((t • M) ^ n) := by
    intro n; rw [hsmul_reindex]
    exact ((Matrix.reindexRingEquiv ℝ D.dimEquiv).map_pow (t • M) n).symm
  have hexp_reindex : NormedSpace.exp (t • D.jordanMatrix) =
      reindex D.dimEquiv D.dimEquiv (NormedSpace.exp (t • M)) := by
    rw [hJ]; ext i j
    exact exp_apply_eq_of_forall_pow_apply_eq _ _ i j (D.dimEquiv.symm i) (D.dimEquiv.symm j)
      fun n ↦ congrArg (fun N ↦ N i j) (hreindex_pow n)
  rw [hexp_reindex]
  have hM_smul : t • M = fromBlocks (t • diagonal D.realEig) 0 0
      (t • modalDampedMatrix (fun j ↦ -D.complexRe j) (fun j ↦ -D.complexIm j)) := by
    simp [M, fromBlocks_smul]
  rw [hM_smul, exp_fromBlocks_diagonal]
  congr 1; congr 1
  · rw [← diagonal_smul, exp_diagonal]
    congr 1; ext i; rw [Pi.coe_exp]; simp [Real.exp_eq_exp_ℝ, mul_comm]
  · rw [exp_smul_modalDampedMatrix]
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    simp [mul_comm]

private lemma iteratedDeriv_cexp_mul_ofReal (z : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ Complex.exp (z * (t : ℂ))) =
      fun t : ℝ ↦ z ^ n * Complex.exp (z * (t : ℂ)) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun t : ℝ ↦ Complex.exp (z * (t : ℂ))) =
        fun t : ℝ ↦ z * Complex.exp (z * (t : ℂ)) := by
      ext t
      have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have h2 : HasDerivAt (fun y : ℝ ↦ z * (y : ℂ)) z t := by
        simpa [mul_one] using h1.const_mul z
      simpa [mul_comm] using h2.cexp.deriv
    rw [hderiv]
    ext t
    rw [iteratedDeriv_const_mul_field, ih]
    ring

private lemma contDiff_cexp_mul_ofReal (z : ℂ) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ ↦ Complex.exp (z * (t : ℂ))) := by
  have hlin : ContDiff ℝ n (fun t : ℝ ↦ z * (t : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact hlin.cexp

/-- On any nondegenerate time interval `[0, T]` with `0 < T`, the `d` fundamental solution
functions `fun t ↦ D.fundamentalSolutions r t` restricted to `Set.Icc 0 T` are linearly
independent over `ℝ` if and only if `D.HasDistinctEigenvalues`. -/
theorem linearIndependent_fundamentalSolutions_iff (D : RealJordanDecomp A) {T : ℝ} (hT : 0 < T) :
    LinearIndependent ℝ (fun r : Fin d ↦ Set.domRestrict (Set.Icc 0 T) (D.fundamentalSolutions r)) ↔
      D.HasDistinctEigenvalues := by
  constructor
  · intro hlin
    rw [← D.injective_eigenvalue_iff]
    by_contra hnot
    have hex : ∃ r₁ r₂ : Fin d, r₁ ≠ r₂ ∧ D.eigenvalue r₁ = D.eigenvalue r₂ := by
      unfold Function.Injective at hnot; push Not at hnot
      rcases hnot with ⟨r₁, r₂, heq, hne⟩; exact ⟨r₁, r₂, hne, heq⟩
    rcases hex with ⟨r₁, r₂, hne, heq⟩
    obtain ⟨x₁, rfl⟩ := D.dimEquiv.surjective r₁
    obtain ⟨x₂, rfl⟩ := D.dimEquiv.surjective r₂
    have hdep : ∀ c : Fin d → ℝ,
        (∑ r : Fin d, c r • Set.domRestrict (Set.Icc 0 T) (D.fundamentalSolutions r) = 0) →
        ∀ r, c r = 0 := Fintype.linearIndependent_iff.mp hlin
    have hzero_im : ∀ j : Fin D.kComplex, D.complexIm j = 0 → False := fun j him ↦ by
      let c : Fin d → ℝ := Pi.single (D.complexColSnd j) 1
      have hc0 := hdep c (by
        ext ⟨t, _⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Set.domRestrict,
          c, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, fundamentalSolutions_complexColSnd, him, zero_mul, Real.sin_zero, mul_zero])
        (D.complexColSnd j)
      simp [c] at hc0
    rcases x₁ with i₁ | ⟨j₁, s₁⟩ <;> rcases x₂ with i₂ | ⟨j₂, s₂⟩
    · have hi_eq : D.realEig i₁ = D.realEig i₂ := by
        simpa [dimEquiv_inl, eigenvalue_realCol] using heq
      have hcol_ne : D.realCol i₁ ≠ D.realCol i₂ := by simpa using hne
      let c : Fin d → ℝ := Pi.single (D.realCol i₁) 1 - Pi.single (D.realCol i₂) 1
      have hc0 := hdep c (by
        ext ⟨t, _⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Set.domRestrict,
          c, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, fundamentalSolutions_realCol,
          hi_eq, sub_self]) (D.realCol i₁)
      simp [c, hcol_ne] at hc0
    · rcases eq_zero_or_one' s₂ with rfl | rfl
      · exact hzero_im j₂ (by
          have := congrArg Complex.im heq; simpa [dimEquiv_inl, dimEquiv_inr_zero] using this.symm)
      · exact hzero_im j₂ (by
          have := congrArg Complex.im heq; simpa [dimEquiv_inl, dimEquiv_inr_one] using this)
    · rcases eq_zero_or_one' s₁ with rfl | rfl
      · exact hzero_im j₁ (by
          have := congrArg Complex.im heq; simpa [dimEquiv_inl, dimEquiv_inr_zero] using this)
      · exact hzero_im j₁ (by
          have := congrArg Complex.im heq; simpa [dimEquiv_inl, dimEquiv_inr_one] using this)
    · by_cases hj : j₁ = j₂
      · subst hj
        have hne_s : s₁ ≠ s₂ := fun h ↦ hne (by rw [h])
        refine hzero_im j₁ ?_
        rcases eq_zero_or_one' s₁ with rfl | rfl <;> rcases eq_zero_or_one' s₂ with rfl | rfl
        · exact absurd rfl hne_s
        · have h := congrArg Complex.im heq; simp at h; linarith
        · have h := congrArg Complex.im heq; simp at h; linarith
        · exact absurd rfl hne_s
      · have hre : D.complexRe j₁ = D.complexRe j₂ := by
          rcases eq_zero_or_one' s₁ with rfl | rfl <;> rcases eq_zero_or_one' s₂ with rfl | rfl <;>
            (have h := congrArg Complex.re heq; simpa using h)
        have him : D.complexIm j₁ = D.complexIm j₂ ∨ D.complexIm j₁ = -D.complexIm j₂ := by
          rcases eq_zero_or_one' s₁ with rfl | rfl <;> rcases eq_zero_or_one' s₂ with rfl | rfl
          · left; have h := congrArg Complex.im heq; simpa using h
          · right; have h := congrArg Complex.im heq; simpa using h
          · right; have h := congrArg Complex.im heq; simp at h; linarith
          · left; have h := congrArg Complex.im heq; simp at h; linarith
        have hcol_ne : D.complexColFst j₁ ≠ D.complexColFst j₂ :=
          fun h ↦ hj (D.complexColFst_injective h)
        let c : Fin d → ℝ := Pi.single (D.complexColFst j₁) 1 - Pi.single (D.complexColFst j₂) 1
        have hc0 := hdep c (by
          ext ⟨t, _⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Set.domRestrict,
            c, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            fundamentalSolutions_complexColFst, hre]
          rcases him with h | h <;> simp [h]) (D.complexColFst j₁)
        simp [c, hcol_ne] at hc0
  · intro hdist
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero_Icc :
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∑ r : Fin d, c r * D.fundamentalSolutions r t = 0 := by
      intro t ht
      have h := congrFun hc ⟨t, ht⟩
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.domRestrict] using h
    let α : Fin d → ℂ := fun r ↦
      match D.dimEquiv.symm r with
      | Sum.inl i => (c (D.realCol i) : ℂ)
      | Sum.inr (j, 0) =>
          ((c (D.complexColFst j) : ℂ) - (c (D.complexColSnd j) : ℂ) * Complex.I) / 2
      | Sum.inr (j, 1) =>
          ((c (D.complexColFst j) : ℂ) + (c (D.complexColSnd j) : ℂ) * Complex.I) / 2
    let F : ℝ → ℂ := fun t ↦ ∑ r : Fin d, α r * Complex.exp (D.eigenvalue r * (t : ℂ))
    have hF_eq : ∀ t : ℝ, F t = ((∑ r : Fin d, c r * D.fundamentalSolutions r t : ℝ) : ℂ) := by
      intro t
      change (∑ r : Fin d, α r * Complex.exp (D.eigenvalue r * (t : ℂ))) = _
      rw [Complex.ofReal_sum, ← D.dimEquiv.sum_comp, ← D.dimEquiv.sum_comp,
        Fintype.sum_sum_type, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hαi : α (D.dimEquiv (Sum.inl i)) = (c (D.realCol i) : ℂ) := by
          simp only [α, Equiv.symm_apply_apply]
        rw [hαi]; simp [Complex.ofReal_exp]
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        have hα0 : α (D.dimEquiv (Sum.inr (j, 0))) =
            ((c (D.complexColFst j) : ℂ) - (c (D.complexColSnd j) : ℂ) * Complex.I) / 2 := by
          simp only [α, Equiv.symm_apply_apply]
        have hα1 : α (D.dimEquiv (Sum.inr (j, 1))) =
            ((c (D.complexColFst j) : ℂ) + (c (D.complexColSnd j) : ℂ) * Complex.I) / 2 := by
          simp only [α, Equiv.symm_apply_apply]
        rw [hα0, hα1]
        simp only [dimEquiv_inr_zero, dimEquiv_inr_one, eigenvalue_complexColFst,
          eigenvalue_complexColSnd, fundamentalSolutions_complexColFst,
          fundamentalSolutions_complexColSnd, Complex.ofReal_mul, Complex.ofReal_exp,
          Complex.ofReal_cos, Complex.ofReal_sin]
        have he1 : Complex.exp (((D.complexRe j : ℂ) + D.complexIm j * Complex.I) * (t : ℂ)) =
            Complex.exp (D.complexRe j * t) *
              (Complex.cos (D.complexIm j * t) + Complex.sin (D.complexIm j * t) * Complex.I) := by
          rw [add_mul, Complex.exp_add, mul_right_comm, Complex.exp_mul_I]
        have he2 : Complex.exp (((D.complexRe j : ℂ) - D.complexIm j * Complex.I) * (t : ℂ)) =
            Complex.exp (D.complexRe j * t) *
              (Complex.cos (D.complexIm j * t) - Complex.sin (D.complexIm j * t) * Complex.I) := by
          rw [show ((D.complexRe j : ℂ) - D.complexIm j * Complex.I) * (t : ℂ) =
              (D.complexRe j : ℂ) * t + (-(D.complexIm j * t)) * Complex.I by ring,
            Complex.exp_add, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
        rw [he1, he2]
        have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
        have : ((c (D.complexColFst j) : ℂ) - c (D.complexColSnd j) * Complex.I) / 2 *
              (Complex.exp (D.complexRe j * t) *
                (Complex.cos (D.complexIm j * t) + Complex.sin (D.complexIm j * t) * Complex.I)) +
            ((c (D.complexColFst j) : ℂ) + c (D.complexColSnd j) * Complex.I) / 2 *
              (Complex.exp (D.complexRe j * t) *
                (Complex.cos (D.complexIm j * t) - Complex.sin (D.complexIm j * t) * Complex.I)) =
            (c (D.complexColFst j) : ℂ) *
              (Complex.exp (D.complexRe j * t) * Complex.cos (D.complexIm j * t)) -
            (c (D.complexColSnd j) : ℂ) *
              (Complex.exp (D.complexRe j * t) * Complex.sin (D.complexIm j * t)) *
                Complex.I ^ 2 := by ring
        rw [this, hI2]; ring
    have hF_zero_Icc : Set.EqOn F (fun _ ↦ 0) (Set.Icc 0 T) := fun t ht ↦ by
      rw [hF_eq t, hzero_Icc t ht, Complex.ofReal_zero]
    have hderiv0 : ∀ n : ℕ, ∑ r : Fin d, α r * D.eigenvalue r ^ n = 0 := by
      intro n
      have hcd : ContDiff ℝ n F := ContDiff.sum fun r _ ↦
        contDiff_const.mul (contDiff_cexp_mul_ofReal (D.eigenvalue r) n)
      have hEq : iteratedDerivWithin n F (Set.Icc 0 T) 0 =
          iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℂ)) (Set.Icc 0 T) 0 :=
        iteratedDerivWithin_congr hF_zero_Icc (Set.left_mem_Icc.mpr hT.le)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) hcd.contDiffAt
        (Set.left_mem_Icc.mpr hT.le), iteratedDerivWithin_const] at hEq
      have hzero_val : (if n = 0 then (0 : ℂ) else 0) = 0 := by split_ifs <;> rfl
      rw [hzero_val] at hEq
      have hiter : iteratedDeriv n F 0 = ∑ r : Fin d, α r * D.eigenvalue r ^ n := by
        have hsum := iteratedDeriv_fun_sum (I := Finset.univ)
          (f := fun r (t : ℝ) ↦ α r * Complex.exp (D.eigenvalue r * (t : ℂ))) (n := n) (x := 0)
          (fun r _ ↦ (contDiff_const.mul (contDiff_cexp_mul_ofReal (D.eigenvalue r) n)).contDiffAt)
        rw [hsum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_mul_ofReal]
        simp
      rwa [hiter] at hEq
    have hα0 : α = 0 :=
      eq_zero_of_forall_pow_sum_mul_pow_eq_zero (D.injective_eigenvalue_iff.mpr hdist)
        fun i : Fin d ↦ hderiv0 i.1
    intro r
    obtain ⟨x, rfl⟩ := D.dimEquiv.surjective r
    rcases x with i | ⟨j, s⟩
    · have h0 := congrFun hα0 (D.dimEquiv (Sum.inl i))
      simp only [α, Equiv.symm_apply_apply, Pi.zero_apply, Complex.ofReal_eq_zero] at h0
      simpa [dimEquiv_inl] using h0
    · have h0 := congrFun hα0 (D.dimEquiv (Sum.inr (j, 0)))
      have h1 := congrFun hα0 (D.dimEquiv (Sum.inr (j, 1)))
      simp only [α, Equiv.symm_apply_apply, Pi.zero_apply, div_eq_zero_iff,
        OfNat.ofNat_ne_zero, or_false] at h0 h1
      rcases eq_zero_or_one' s with rfl | rfl
      · have hsum : (2 : ℂ) * (c (D.complexColFst j) : ℂ) = 0 := by linear_combination h0 + h1
        have hcf : (c (D.complexColFst j) : ℂ) = 0 :=
          (mul_eq_zero.mp hsum).resolve_left two_ne_zero
        simpa [dimEquiv_inr_zero] using Complex.ofReal_eq_zero.mp hcf
      · have hdiff : (2 : ℂ) * Complex.I * (c (D.complexColSnd j) : ℂ) = 0 := by
          linear_combination h1 - h0
        have hcs : (c (D.complexColSnd j) : ℂ) = 0 :=
          (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        simpa [dimEquiv_inr_one] using Complex.ofReal_eq_zero.mp hcs

end RealJordanDecomp

end Papers.arxiv_2103_05660
