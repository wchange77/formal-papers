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

public import TauCeti.RepresentationTheory.Compact.DegreeSum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.Tannaka
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Group Fourier Transform, Subgroup Sampling, and Bandlimited Reconstruction

This module formalizes the finite-group Fourier transform, regular-representation block
equivariance, subgroup subsampling, and the Subgroup Sampling Theorem (Claim 2) from Sections 3,
4.2, and Appendices A.1.2 and A.3.4 of Rahman and Yeh, *Group Downsampling with Equivariant
Anti-aliasing* (`arXiv:2504.17258v1`), under standard Lean axioms.

## Main definitions

* `regularRep`, `IrrepIndex`, `invFourierMatrix`, `fourierMatrix`, `irrepRepMatrix`,
  `fourierBlock`: the left regular representation, canonical unitary dual index type, inverse
  and forward group Fourier transform matrices from `TauCeti.peterWeylFunBasis`, unitary irrep
  matrices, and Fourier coefficient blocks.
* `subsamplingMatrix`, `IsPerfectSubsamplingMap`, `bandlimitedBasis`, `interpMatrix`,
  `fourierBandProj`, `signalBandProj`: subgroup restriction, spectral transfer maps, bandlimited
  basis, interpolation matrix, and orthogonal projectors.

## Main statements

* `invFourierMatrix_mul_fourierMatrix`, `fourierMatrix_mul_invFourierMatrix`,
  `conjTranspose_invFourierMatrix`, `card_irrepIndex_eq_card`, `fourierBlock_regularRep`:
  Peter–Weyl inversion, orthogonality, cardinality identity, and regular-representation
  equivariance (`irrepRepMatrix_{one,mul,conjTranspose}`).
* `exists_isPerfectSubsamplingMap`, `isUnit_conjTranspose_mul_of_isPerfectSubsamplingMap`,
  `signalBandProj_eq_conj_fourierBandProj`, `perfect_reconstruction_of_signalBandProj`,
  `perfect_reconstruction_of_mem_eigenspace`: general matrix Claim 2 and projector properties.
* `subgroup_sampling_theorem`, `subgroup_sampling_theorem_real`,
  `subgroup_sampling_theorem_real_re`: Claim 2 specialized to `G` and a subgroup `H`.
-/

public section

namespace Papers.arxiv_2504_17258

open MeasureTheory TauCeti
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### 1. Signals, regular representation, and group Fourier transform -/

section GroupFourier

/-- The left regular representation of a group `G` on complex-valued signals `G → ℂ`. -/
def regularRep (G : Type) [Group G] : Representation ℂ G (G → ℂ) :=
  TannakaDuality.FiniteGroup.leftRegular (k := ℂ) (G := G)

/-- Definitional unfolding of `regularRep`. -/
theorem regularRep_def (G : Type) [Group G] :
    regularRep G = TannakaDuality.FiniteGroup.leftRegular (k := ℂ) (G := G) :=
  (rfl)

/-- Evaluation of the left regular representation on a signal. -/
@[simp]
theorem regularRep_apply (G : Type) [Group G] (g u : G) (x : G → ℂ) :
    (regularRep G g x) u = x (g⁻¹ * u) :=
  (rfl)

/-- Matrix-entry index type for the canonical unitary dual skeleton of a topological group `G`. -/
abbrev IrrepIndex (G : Type*) [Group G] [TopologicalSpace G] : Type _ :=
  Σ i : IrrepClass ℂ G, Fin (IrrepClass.model i).dim × Fin (IrrepClass.model i).dim

section

variable (G : Type*) [Group G] [Fintype G] [TopologicalSpace G]
  [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The inverse group Fourier transform matrix `ℱ_G⁻¹ : Matrix G (IrrepIndex G) ℂ`, whose
columns are the normalized Peter–Weyl matrix-coefficient basis vectors. -/
noncomputable def invFourierMatrix : Matrix G (IrrepIndex G) ℂ :=
  Matrix.of fun g x ↦ TauCeti.peterWeylFunBasis (TauCeti.isIrrepSkeleton_model ℂ G) x g

/-- Definitional unfolding of `invFourierMatrix`. -/
theorem invFourierMatrix_def :
    invFourierMatrix G =
      Matrix.of fun g x ↦ TauCeti.peterWeylFunBasis (TauCeti.isIrrepSkeleton_model ℂ G) x g :=
  (rfl)

/-- Entrywise formula for `invFourierMatrix` in terms of the canonical irreducible models. -/
@[simp]
theorem invFourierMatrix_apply (g : G) (x : IrrepIndex G) :
    invFourierMatrix G g x =
      (Real.sqrt (IrrepClass.model x.1).dim : ℂ) *
        ⟪(IrrepClass.model x.1).rep g ((IrrepClass.model x.1).basis x.2.1),
          (IrrepClass.model x.1).basis x.2.2⟫_ℂ :=
  TauCeti.peterWeylFunBasis_apply (TauCeti.isIrrepSkeleton_model ℂ G) x g

/-- The forward group Fourier transform matrix `ℱ_G : Matrix (IrrepIndex G) G ℂ`, normalized by
`|G|⁻¹`. -/
noncomputable def fourierMatrix : Matrix (IrrepIndex G) G ℂ :=
  Matrix.of fun x g ↦ (Fintype.card G : ℂ)⁻¹ * star (invFourierMatrix G g x)

/-- Definitional unfolding of `fourierMatrix`. -/
theorem fourierMatrix_def :
    fourierMatrix G =
      Matrix.of fun x g ↦ (Fintype.card G : ℂ)⁻¹ * star (invFourierMatrix G g x) :=
  (rfl)

/-- Entrywise relation between `fourierMatrix` and `invFourierMatrix`. -/
theorem fourierMatrix_apply_eq_inv_mul_star (x : IrrepIndex G) (g : G) :
    fourierMatrix G x g = (Fintype.card G : ℂ)⁻¹ * star (invFourierMatrix G g x) :=
  (rfl)

/-- Entrywise formula for `fourierMatrix` in terms of the canonical irreducible models. -/
@[simp]
theorem fourierMatrix_apply (x : IrrepIndex G) (g : G) :
    fourierMatrix G x g =
      (Fintype.card G : ℂ)⁻¹ *
        ((Real.sqrt (IrrepClass.model x.1).dim : ℂ) *
          ⟪(IrrepClass.model x.1).basis x.2.2,
            (IrrepClass.model x.1).rep g ((IrrepClass.model x.1).basis x.2.1)⟫_ℂ) := by
  rw [fourierMatrix_apply_eq_inv_mul_star, invFourierMatrix_apply, star_mul]
  simp [inner_conj_symm, mul_comm]

/-- Relation between `(invFourierMatrix G)ᴴ` and `fourierMatrix G`: `(ℱ_G⁻¹)ᴴ = |G| • ℱ_G`. -/
theorem conjTranspose_invFourierMatrix :
    (invFourierMatrix G)ᴴ = (Fintype.card G : ℂ) • fourierMatrix G := by
  ext x g
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    fourierMatrix_apply_eq_inv_mul_star, mul_inv_cancel_left₀ hcard]

/-- Expressing `fourierMatrix G` via `(invFourierMatrix G)ᴴ`. -/
theorem fourierMatrix_eq_inv_card_smul_conjTranspose :
    fourierMatrix G = (Fintype.card G : ℂ)⁻¹ • (invFourierMatrix G)ᴴ :=
  (rfl)

private lemma coeFn_peterWeylFamily_std (x : IrrepIndex G) :
    ⇑(TauCeti.peterWeylFamily (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) x) =
      fun g ↦ invFourierMatrix G g x := by
  have hae := TauCeti.coeFn_peterWeylFamily
    (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) x
  funext g
  simpa [invFourierMatrix_apply] using congrFun (TauCeti.eq_of_ae_eq_haarProb G hae) g

/-- The forward Fourier transform `fourierMatrix G *ᵥ f` agrees with the Peter–Weyl Fourier
coefficients `TauCeti.peterWeylCoeff`. -/
theorem fourierMatrix_mulVec_eq_peterWeylCoeff (f : G → ℂ) (x : IrrepIndex G) :
    (fourierMatrix G *ᵥ f) x =
      TauCeti.peterWeylCoeff (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G))
        ((TauCeti.lpHaarProbEquivFun G ℂ 2).symm f) x := by
  rw [TauCeti.peterWeylCoeff_eq_inner, TauCeti.inner_Lp_haarProb_eq_inv_mul_sum,
    Nat.card_eq_fintype_card, Matrix.mulVec, dotProduct]
  simp only [TauCeti.coeFn_lpHaarProbEquivFun_symm, coeFn_peterWeylFamily_std,
    fourierMatrix_apply_eq_inv_mul_star, starRingEnd_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  ring

/-- Left-invertibility of `invFourierMatrix G`: `ℱ_G * ℱ_G⁻¹ = 1`. -/
theorem fourierMatrix_mul_invFourierMatrix [DecidableEq (IrrepIndex G)] :
    fourierMatrix G * invFourierMatrix G = 1 := by
  have horth : Orthonormal ℂ
      (TauCeti.peterWeylFamily (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G))) :=
    (TauCeti.isIrrepSkeleton_model ℂ G).orthonormal_peterWeylFamily
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner :
      (∑ g : G, fourierMatrix G x g * invFourierMatrix G g y) =
        ⟪TauCeti.peterWeylFamily (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) x,
          TauCeti.peterWeylFamily (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) y⟫_ℂ := by
    rw [TauCeti.inner_Lp_haarProb_eq_inv_mul_sum, Nat.card_eq_fintype_card, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [coeFn_peterWeylFamily_std, coeFn_peterWeylFamily_std,
      fourierMatrix_apply_eq_inv_mul_star, starRingEnd_apply]
    ring
  rw [hinner, orthonormal_iff_ite.mp horth x y]

/-- Fourier reconstruction at the vector level: `ℱ_G⁻¹ *ᵥ (ℱ_G *ᵥ f) = f`. -/
theorem invFourierMatrix_mulVec_fourierMatrix_mulVec [Fintype (IrrepClass ℂ G)] (f : G → ℂ) :
    invFourierMatrix G *ᵥ (fourierMatrix G *ᵥ f) = f := by
  let F : Lp ℂ 2 (haarProb G) := (TauCeti.lpHaarProbEquivFun G ℂ 2).symm f
  have hsum :
      (∑ x : IrrepIndex G,
        TauCeti.peterWeylCoeff (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) F x •
          TauCeti.peterWeylFamily (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) x) = F :=
    (tsum_eq_sum fun _ hmem ↦ (hmem (Finset.mem_univ _)).elim).symm.trans
      (TauCeti.hasSum_peterWeyl_expansion (TauCeti.isIrrepSkeleton_model ℂ G) F).tsum_eq
  have hfun := congrArg (TauCeti.lpHaarProbEquivFun G ℂ 2) hsum
  rw [LinearEquiv.apply_symm_apply, map_sum] at hfun
  ext g
  have hg := congrFun hfun g
  rw [Finset.sum_apply] at hg
  rw [← hg, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, Pi.smul_apply, TauCeti.lpHaarProbEquivFun_apply, coeFn_peterWeylFamily_std,
    ← fourierMatrix_mulVec_eq_peterWeylCoeff, smul_eq_mul, mul_comm]

/-- Right-invertibility of `invFourierMatrix G`: `ℱ_G⁻¹ * ℱ_G = 1`. -/
theorem invFourierMatrix_mul_fourierMatrix [DecidableEq G] [Fintype (IrrepClass ℂ G)] :
    invFourierMatrix G * fourierMatrix G = 1 := by
  ext g₁ g₂
  have h := congrFun (invFourierMatrix_mulVec_fourierMatrix_mulVec G (Pi.single g₂ (1 : ℂ))) g₁
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply] at h
  rw [h, Matrix.one_apply]
  by_cases h12 : g₁ = g₂ <;> simp [h12]

/-- The Peter–Weyl matrix-entry index type has cardinality equal to `|G|`. -/
theorem card_irrepIndex_eq_card [Fintype (IrrepClass ℂ G)] :
    Fintype.card (IrrepIndex G) = Fintype.card G := by
  simpa [Nat.card_eq_fintype_card] using
    (TauCeti.isIrrepSkeleton_model ℂ G).natCard_sigma_eq_natCard

end

/-- Unitary matrix of an irreducible representation model in its canonical orthonormal basis. -/
noncomputable def irrepRepMatrix (G : Type*) [Group G] [TopologicalSpace G]
    (i : IrrepClass ℂ G) (g : G) :
    Matrix (Fin (IrrepClass.model i).dim) (Fin (IrrepClass.model i).dim) ℂ :=
  Matrix.of fun b c ↦
    ⟪(IrrepClass.model i).basis b,
      (IrrepClass.model i).rep g ((IrrepClass.model i).basis c)⟫_ℂ

/-- Definitional unfolding of `irrepRepMatrix`. -/
theorem irrepRepMatrix_def (G : Type*) [Group G] [TopologicalSpace G]
    (i : IrrepClass ℂ G) (g : G) :
    irrepRepMatrix G i g =
      Matrix.of fun b c ↦
        ⟪(IrrepClass.model i).basis b,
          (IrrepClass.model i).rep g ((IrrepClass.model i).basis c)⟫_ℂ :=
  (rfl)

/-- Entrywise formula for `irrepRepMatrix`. -/
@[simp]
theorem irrepRepMatrix_apply (G : Type*) [Group G] [TopologicalSpace G]
    (i : IrrepClass ℂ G) (g : G) (b c : Fin (IrrepClass.model i).dim) :
    irrepRepMatrix G i g b c =
      ⟪(IrrepClass.model i).basis b,
        (IrrepClass.model i).rep g ((IrrepClass.model i).basis c)⟫_ℂ :=
  (rfl)

/-- The identity element acts as the identity matrix under `irrepRepMatrix`. -/
theorem irrepRepMatrix_one (G : Type*) [Group G] [TopologicalSpace G] (i : IrrepClass ℂ G) :
    irrepRepMatrix G i 1 = 1 := by
  ext b c
  rw [irrepRepMatrix_apply, map_one, one_apply_eq_self, Matrix.one_apply,
    orthonormal_iff_ite.mp (IrrepClass.model i).basis.orthonormal b c]

/-- Multiplicativity of `irrepRepMatrix`. -/
theorem irrepRepMatrix_mul (G : Type*) [Group G] [TopologicalSpace G]
    (i : IrrepClass ℂ G) (g h : G) :
    irrepRepMatrix G i (g * h) = irrepRepMatrix G i g * irrepRepMatrix G i h := by
  ext b a
  let m := IrrepClass.model (𝕜 := ℂ) (G := G) i
  let e := m.basis
  have hbasis : m.rep h (e a) = ∑ c : Fin m.dim, ⟪e c, m.rep h (e a)⟫_ℂ • e c :=
    (e.sum_repr' (m.rep h (e a))).symm
  rw [irrepRepMatrix_apply, Matrix.mul_apply, map_mul, mul_apply_eq_comp]
  conv_lhs => rw [hbasis, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, inner_smul_right, mul_comm, irrepRepMatrix_apply, irrepRepMatrix_apply]

/-- Unitarity of `irrepRepMatrix`: `(irrepRepMatrix G i g)ᴴ = irrepRepMatrix G i g⁻¹`. -/
theorem irrepRepMatrix_conjTranspose (G : Type*) [Group G] [TopologicalSpace G]
    (i : IrrepClass ℂ G) (g : G) :
    (irrepRepMatrix G i g)ᴴ = irrepRepMatrix G i g⁻¹ := by
  ext b c
  rw [Matrix.conjTranspose_apply, irrepRepMatrix_apply, irrepRepMatrix_apply]
  simp [inner_conj_symm, (IrrepClass.model i).isUnitary.inner_map_left]

/-- The block of Fourier coefficients of `f` corresponding to irreducible class `i`, with
`(b, a)` entry `(ℱ_G f) ⟨i, (a, b)⟩`. -/
noncomputable def fourierBlock (G : Type*) [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (f : G → ℂ) (i : IrrepClass ℂ G) :
    Matrix (Fin (IrrepClass.model i).dim) (Fin (IrrepClass.model i).dim) ℂ :=
  Matrix.of fun b a ↦ (fourierMatrix G *ᵥ f) ⟨i, (a, b)⟩

/-- Definitional unfolding of `fourierBlock`. -/
theorem fourierBlock_def (G : Type*) [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (f : G → ℂ) (i : IrrepClass ℂ G) :
    fourierBlock G f i = Matrix.of fun b a ↦ (fourierMatrix G *ᵥ f) ⟨i, (a, b)⟩ :=
  (rfl)

/-- Entrywise formula for `fourierBlock`. -/
@[simp]
theorem fourierBlock_apply (G : Type*) [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (f : G → ℂ) (i : IrrepClass ℂ G) (b a : Fin (IrrepClass.model i).dim) :
    fourierBlock G f i b a = (fourierMatrix G *ᵥ f) ⟨i, (a, b)⟩ :=
  (rfl)

/-- Equivariance of the group Fourier transform under the left regular representation:
the `i`-th Fourier block of `regularRep G g f` equals
`irrepRepMatrix G i g * fourierBlock G f i`. -/
theorem fourierBlock_regularRep (G : Type) [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (g : G) (f : G → ℂ) (i : IrrepClass ℂ G) :
    fourierBlock G (regularRep G g f) i = irrepRepMatrix G i g * fourierBlock G f i := by
  ext b a
  let m := IrrepClass.model (𝕜 := ℂ) (G := G) i
  let e := m.basis
  rw [fourierBlock_apply, Matrix.mulVec, dotProduct]
  have hshift :
      (∑ u : G, fourierMatrix G ⟨i, (a, b)⟩ u * (regularRep G g f) u) =
        ∑ v : G, fourierMatrix G ⟨i, (a, b)⟩ (g * v) * f v := by
    refine (Fintype.sum_equiv (Equiv.mulLeft g)
      (fun v ↦ fourierMatrix G ⟨i, (a, b)⟩ (g * v) * f v)
      (fun u ↦ fourierMatrix G ⟨i, (a, b)⟩ u * (regularRep G g f) u) fun v ↦ ?_).symm
    simp [regularRep_apply]
  rw [hshift]
  have hexpand : ∀ v : G,
      fourierMatrix G ⟨i, (a, b)⟩ (g * v) =
        ∑ c : Fin m.dim, irrepRepMatrix G i g b c * fourierMatrix G ⟨i, (a, c)⟩ v := by
    intro v
    rw [fourierMatrix_apply]
    have hrep : m.rep (g * v) (e a) = m.rep g (m.rep v (e a)) := by
      simp [map_mul]
    have hbasis : m.rep v (e a) = ∑ c : Fin m.dim, ⟪e c, m.rep v (e a)⟫_ℂ • e c :=
      (e.sum_repr' (m.rep v (e a))).symm
    have hlin :
        ⟪e b, m.rep (g * v) (e a)⟫_ℂ =
          ∑ c : Fin m.dim, ⟪e b, m.rep g (e c)⟫_ℂ * ⟪e c, m.rep v (e a)⟫_ℂ := by
      conv_lhs => rw [hrep, hbasis, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, inner_smul_right, mul_comm]
    rw [hlin, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [fourierMatrix_apply, irrepRepMatrix_apply]
    ring
  calc
    (∑ v : G, fourierMatrix G ⟨i, (a, b)⟩ (g * v) * f v)
      = ∑ v : G, (∑ c : Fin m.dim, irrepRepMatrix G i g b c * fourierMatrix G ⟨i, (a, c)⟩ v) *
          f v := Finset.sum_congr rfl fun v _ ↦ by rw [hexpand v]
    _ = ∑ v : G, ∑ c : Fin m.dim,
          irrepRepMatrix G i g b c * (fourierMatrix G ⟨i, (a, c)⟩ v * f v) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ mul_assoc _ _ _
    _ = ∑ c : Fin m.dim, irrepRepMatrix G i g b c *
          ∑ v : G, fourierMatrix G ⟨i, (a, c)⟩ v * f v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (irrepRepMatrix G i g * fourierBlock G f i) b a := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [fourierBlock_apply, Matrix.mulVec, dotProduct]

end GroupFourier

/-! ### 2. Subgroup sampling, spectral interpolation, and Claim 2 -/

section SubgroupSampling

/-- Subgroup restriction (subsampling) matrix `𝒮 : Matrix H G ℂ` given by
`𝒮 h g = 1` if `(h : G) = g` and `0` otherwise. -/
def subsamplingMatrix (G : Type*) [Group G] (H : Subgroup G) [DecidableEq G] : Matrix H G ℂ :=
  Matrix.of fun h g ↦ if (h : G) = g then 1 else 0

/-- Definitional unfolding of `subsamplingMatrix`. -/
theorem subsamplingMatrix_def (G : Type*) [Group G] (H : Subgroup G) [DecidableEq G] :
    subsamplingMatrix G H = Matrix.of fun (h : H) (g : G) ↦ if (h : G) = g then 1 else 0 :=
  (rfl)

/-- Entrywise formula for `subsamplingMatrix`. -/
@[simp]
theorem subsamplingMatrix_apply (G : Type*) [Group G] (H : Subgroup G) [DecidableEq G]
    (h : H) (g : G) :
    subsamplingMatrix G H h g = if (h : G) = g then 1 else 0 :=
  (rfl)

/-- Applying `subsamplingMatrix G H` restricts a signal on `G` to `H`. -/
@[simp]
theorem subsamplingMatrix_mulVec (G : Type*) [Group G] (H : Subgroup G) [Fintype G]
    [DecidableEq G] (x : G → ℂ) (h : H) :
    (subsamplingMatrix G H *ᵥ x) h = x h := by
  rw [Matrix.mulVec, dotProduct]
  simp [subsamplingMatrix_apply]

/-- Row orthonormality of the subgroup restriction matrix: `𝒮 * 𝒮ᴴ = 1`. -/
theorem subsamplingMatrix_mul_conjTranspose (G : Type*) [Group G] (H : Subgroup G) [Fintype G]
    [DecidableEq G] [DecidableEq H] :
    subsamplingMatrix G H * (subsamplingMatrix G H)ᴴ = 1 := by
  ext h₁ h₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ g : G, subsamplingMatrix G H h₁ g * (subsamplingMatrix G H)ᴴ g h₂) =
        if (h₁ : G) = (h₂ : G) then (1 : ℂ) else 0 := by
    simp [Matrix.conjTranspose_apply, subsamplingMatrix_apply]
  rw [hsum]
  by_cases hh : h₁ = h₂
  · subst hh; simp
  · simp [hh, Subtype.coe_injective.ne hh]

/-- Condition `ℱ_H⁻¹ = 𝒮 * (ℱ_G⁻¹ * M)` defining a valid spectral transfer matrix `M` between
the Fourier bases of `G` and `H`. -/
def IsPerfectSubsamplingMap {G H ιG ιH : Type*} [Fintype ιG] [Fintype G]
    (S : Matrix H G ℂ) (FG_inv : Matrix G ιG ℂ) (FH_inv : Matrix H ιH ℂ)
    (M : Matrix ιG ιH ℂ) : Prop :=
  FH_inv = S * (FG_inv * M)

/-- Definitional unfolding of `IsPerfectSubsamplingMap`. -/
theorem isPerfectSubsamplingMap_def {G H ιG ιH : Type*} [Fintype ιG] [Fintype G]
    (S : Matrix H G ℂ) (FG_inv : Matrix G ιG ℂ) (FH_inv : Matrix H ιH ℂ)
    (M : Matrix ιG ιH ℂ) :
    IsPerfectSubsamplingMap S FG_inv FH_inv M ↔ FH_inv = S * (FG_inv * M) :=
  (Iff.rfl)

/-- Simplification characterization of `IsPerfectSubsamplingMap`. -/
@[simp]
theorem isPerfectSubsamplingMap_iff {G H ιG ιH : Type*} [Fintype ιG] [Fintype G]
    {S : Matrix H G ℂ} {FG_inv : Matrix G ιG ℂ} {FH_inv : Matrix H ιH ℂ}
    {M : Matrix ιG ιH ℂ} :
    IsPerfectSubsamplingMap S FG_inv FH_inv M ↔ FH_inv = S * (FG_inv * M) :=
  (Iff.rfl)

/-- Existence of a spectral transfer matrix `M` satisfying `IsPerfectSubsamplingMap` for any
finite discrete Borel group `G` and subgroup `H`. -/
theorem exists_isPerfectSubsamplingMap (G : Type*) [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq G]
    [Fintype (IrrepClass ℂ G)] (H : Subgroup G) [Fintype H] :
    ∃ M : Matrix (IrrepIndex G) (IrrepIndex H) ℂ,
      IsPerfectSubsamplingMap (subsamplingMatrix G H) (invFourierMatrix G)
        (invFourierMatrix H) M := by
  classical
  refine ⟨(fourierMatrix G * (subsamplingMatrix G H)ᴴ) * invFourierMatrix H, ?_⟩
  rw [isPerfectSubsamplingMap_iff]
  calc
    invFourierMatrix H
      = (1 : Matrix H H ℂ) * invFourierMatrix H := (Matrix.one_mul _).symm
    _ = (subsamplingMatrix G H * (subsamplingMatrix G H)ᴴ) * invFourierMatrix H := by
        rw [subsamplingMatrix_mul_conjTranspose]
    _ = subsamplingMatrix G H *
          ((1 : Matrix G G ℂ) * ((subsamplingMatrix G H)ᴴ * invFourierMatrix H)) := by
        rw [Matrix.one_mul, Matrix.mul_assoc]
    _ = subsamplingMatrix G H *
          ((invFourierMatrix G * fourierMatrix G) *
            ((subsamplingMatrix G H)ᴴ * invFourierMatrix H)) := by
        rw [invFourierMatrix_mul_fourierMatrix]
    _ = subsamplingMatrix G H *
          (invFourierMatrix G *
            ((fourierMatrix G * (subsamplingMatrix G H)ᴴ) * invFourierMatrix H)) := by
        simp only [Matrix.mul_assoc]

/-- Bandlimited spatial basis `ℬ = ℱ_G⁻¹ * M`. -/
def bandlimitedBasis {G ιG ιH : Type*} [Fintype ιG]
    (FG_inv : Matrix G ιG ℂ) (M : Matrix ιG ιH ℂ) : Matrix G ιH ℂ :=
  FG_inv * M

/-- Definitional unfolding of `bandlimitedBasis`. -/
theorem bandlimitedBasis_def {G ιG ιH : Type*} [Fintype ιG]
    (FG_inv : Matrix G ιG ℂ) (M : Matrix ιG ιH ℂ) :
    bandlimitedBasis FG_inv M = FG_inv * M :=
  (rfl)

/-- Entrywise formula for `bandlimitedBasis`. -/
@[simp]
theorem bandlimitedBasis_apply {G ιG ιH : Type*} [Fintype ιG]
    (FG_inv : Matrix G ιG ℂ) (M : Matrix ιG ιH ℂ) (g : G) (j : ιH) :
    bandlimitedBasis FG_inv M g j = (FG_inv * M) g j :=
  (rfl)

/-- Interpolation matrix `ℐ = ℬ * ℱ_H`. -/
def interpMatrix {G H ιH : Type*} [Fintype ιH]
    (B : Matrix G ιH ℂ) (FH : Matrix ιH H ℂ) : Matrix G H ℂ :=
  B * FH

/-- Definitional unfolding of `interpMatrix`. -/
theorem interpMatrix_def {G H ιH : Type*} [Fintype ιH]
    (B : Matrix G ιH ℂ) (FH : Matrix ιH H ℂ) :
    interpMatrix B FH = B * FH :=
  (rfl)

/-- Entrywise formula for `interpMatrix`. -/
@[simp]
theorem interpMatrix_apply {G H ιH : Type*} [Fintype ιH]
    (B : Matrix G ιH ℂ) (FH : Matrix ιH H ℂ) (g : G) (h : H) :
    interpMatrix B FH g h = (B * FH) g h :=
  (rfl)

/-- Orthogonal projector in the Fourier domain `M̄ = M (Mᴴ M)⁻¹ Mᴴ`. -/
noncomputable def fourierBandProj {ιG ιH : Type*} [Fintype ιG] [Fintype ιH] [DecidableEq ιH]
    (M : Matrix ιG ιH ℂ) : Matrix ιG ιG ℂ :=
  M * (Mᴴ * M)⁻¹ * Mᴴ

/-- Definitional unfolding of `fourierBandProj`. -/
theorem fourierBandProj_def {ιG ιH : Type*} [Fintype ιG] [Fintype ιH] [DecidableEq ιH]
    (M : Matrix ιG ιH ℂ) :
    fourierBandProj M = M * (Mᴴ * M)⁻¹ * Mᴴ :=
  (rfl)

/-- Entrywise formula for `fourierBandProj`. -/
@[simp]
theorem fourierBandProj_apply {ιG ιH : Type*} [Fintype ιG] [Fintype ιH] [DecidableEq ιH]
    (M : Matrix ιG ιH ℂ) (i j : ιG) :
    fourierBandProj M i j = (M * (Mᴴ * M)⁻¹ * Mᴴ) i j :=
  (rfl)

/-- Orthogonal projector in the signal domain `𝒫_M = ℬ (ℬᴴ ℬ)⁻¹ ℬᴴ`. -/
noncomputable def signalBandProj {G ιH : Type*} [Fintype G] [Fintype ιH] [DecidableEq ιH]
    (B : Matrix G ιH ℂ) : Matrix G G ℂ :=
  B * (Bᴴ * B)⁻¹ * Bᴴ

/-- Definitional unfolding of `signalBandProj`. -/
theorem signalBandProj_def {G ιH : Type*} [Fintype G] [Fintype ιH] [DecidableEq ιH]
    (B : Matrix G ιH ℂ) :
    signalBandProj B = B * (Bᴴ * B)⁻¹ * Bᴴ :=
  (rfl)

/-- Entrywise formula for `signalBandProj`. -/
@[simp]
theorem signalBandProj_apply {G ιH : Type*} [Fintype G] [Fintype ιH] [DecidableEq ιH]
    (B : Matrix G ιH ℂ) (g₁ g₂ : G) :
    signalBandProj B g₁ g₂ = (B * (Bᴴ * B)⁻¹ * Bᴴ) g₁ g₂ :=
  (rfl)

/-- Full column rank of `bandlimitedBasis FG_inv M` under `IsPerfectSubsamplingMap`. -/
theorem mulVec_injective_bandlimitedBasis_of_isPerfectSubsamplingMap {G H ιG ιH : Type*}
    [Fintype G] [Fintype H] [Fintype ιG] [Fintype ιH] [DecidableEq ιH]
    {S : Matrix H G ℂ} {FG_inv : Matrix G ιG ℂ} {FH : Matrix ιH H ℂ} {FH_inv : Matrix H ιH ℂ}
    {M : Matrix ιG ιH ℂ} (hM : IsPerfectSubsamplingMap S FG_inv FH_inv M)
    (hFH : FH * FH_inv = 1) :
    Function.Injective (bandlimitedBasis FG_inv M).mulVec := by
  intro x y hxy
  have hL : (FH * S) * bandlimitedBasis FG_inv M = 1 := by
    rw [Matrix.mul_assoc, bandlimitedBasis_def, ← isPerfectSubsamplingMap_iff.mp hM, hFH]
  have hmul (z : ιH → ℂ) : (FH * S) *ᵥ (bandlimitedBasis FG_inv M *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
  calc
    x = (FH * S) *ᵥ (bandlimitedBasis FG_inv M *ᵥ x) := (hmul x).symm
    _ = (FH * S) *ᵥ (bandlimitedBasis FG_inv M *ᵥ y) := by rw [hxy]
    _ = y := hmul y

/-- Full column rank of `M` under `IsPerfectSubsamplingMap`. -/
theorem mulVec_injective_of_isPerfectSubsamplingMap {G H ιG ιH : Type*}
    [Fintype G] [Fintype H] [Fintype ιG] [Fintype ιH] [DecidableEq ιH]
    {S : Matrix H G ℂ} {FG_inv : Matrix G ιG ℂ} {FH : Matrix ιH H ℂ} {FH_inv : Matrix H ιH ℂ}
    {M : Matrix ιG ιH ℂ} (hM : IsPerfectSubsamplingMap S FG_inv FH_inv M)
    (hFH : FH * FH_inv = 1) :
    Function.Injective M.mulVec := by
  have hB := mulVec_injective_bandlimitedBasis_of_isPerfectSubsamplingMap hM hFH
  intro x y hxy
  apply hB
  rw [bandlimitedBasis_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]

/-- Invertibility of `Mᴴ * M` and `ℬᴴ * ℬ` under `IsPerfectSubsamplingMap`. -/
theorem isUnit_conjTranspose_mul_of_isPerfectSubsamplingMap {G H ιG ιH : Type*}
    [Fintype G] [Fintype H] [Fintype ιG] [Fintype ιH] [DecidableEq ιH]
    {S : Matrix H G ℂ} {FG_inv : Matrix G ιG ℂ} {FH : Matrix ιH H ℂ} {FH_inv : Matrix H ιH ℂ}
    {M : Matrix ιG ιH ℂ} (hM : IsPerfectSubsamplingMap S FG_inv FH_inv M)
    (hFH : FH * FH_inv = 1) :
    IsUnit (Mᴴ * M) ∧
      IsUnit ((bandlimitedBasis FG_inv M)ᴴ * bandlimitedBasis FG_inv M) :=
  ⟨(Matrix.posDef_conjTranspose_mul_self_of_mulVec_injective
      (mulVec_injective_of_isPerfectSubsamplingMap hM hFH)).isUnit,
   (Matrix.posDef_conjTranspose_mul_self_of_mulVec_injective
      (mulVec_injective_bandlimitedBasis_of_isPerfectSubsamplingMap hM hFH)).isUnit⟩

private lemma nonsing_inv_smul_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) (A : Matrix ι ι ℂ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul A hA]
  · have hcA : ¬ IsUnit (c • A).det := by
      simp only [Matrix.det_smul, isUnit_iff_ne_zero, ne_eq, mul_eq_zero,
        pow_eq_zero_iff', hc, false_and, false_or, not_not] at hA ⊢
      exact hA
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

/-- Conjugacy between the signal-domain bandlimited projector `𝒫_M` and the Fourier-domain
projector `M̄`: `signalBandProj (ℱ_G⁻¹ * M) = ℱ_G⁻¹ * fourierBandProj M * ℱ_G`. -/
theorem signalBandProj_eq_conj_fourierBandProj {G ιG ιH : Type*}
    [Fintype G] [Fintype ιG] [Fintype ιH] [DecidableEq ιG] [DecidableEq ιH]
    {FG : Matrix ιG G ℂ} {FG_inv : Matrix G ιG ℂ} {M : Matrix ιG ιH ℂ}
    {c : ℂ} (hc : c ≠ 0) (hFG : FG * FG_inv = 1) (hFG_herm : FG_invᴴ = c • FG) :
    signalBandProj (bandlimitedBasis FG_inv M) = FG_inv * fourierBandProj M * FG := by
  rw [signalBandProj_def, fourierBandProj_def, bandlimitedBasis_def]
  have hgram : (FG_inv * M)ᴴ * (FG_inv * M) = c • (Mᴴ * M) := by
    calc
      (FG_inv * M)ᴴ * (FG_inv * M)
        = Mᴴ * (FG_invᴴ * FG_inv) * M := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Mᴴ * (c • (FG * FG_inv)) * M := by
          rw [hFG_herm, Matrix.smul_mul]
      _ = c • (Mᴴ * M) := by
          rw [hFG, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hgram, nonsing_inv_smul_of_ne_zero hc, Matrix.conjTranspose_mul, hFG_herm]
  calc
    (FG_inv * M) * (c⁻¹ • (Mᴴ * M)⁻¹) * (Mᴴ * (c • FG))
      = (c⁻¹ * c) • (FG_inv * (M * (Mᴴ * M)⁻¹ * Mᴴ) * FG) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm c⁻¹ c, Matrix.mul_assoc]
    _ = FG_inv * (M * (Mᴴ * M)⁻¹ * Mᴴ) * FG := by
        rw [inv_mul_cancel₀ hc, one_smul]

/-- Idempotence of the Fourier-domain projector `fourierBandProj M` when `IsUnit (Mᴴ * M)`. -/
theorem fourierBandProj_mul_self_of_isUnit {ιG ιH : Type*} [Fintype ιG] [Fintype ιH]
    [DecidableEq ιH] {M : Matrix ιG ιH ℂ} (hU : IsUnit (Mᴴ * M)) :
    fourierBandProj M * fourierBandProj M = fourierBandProj M := by
  have hdet : IsUnit (Mᴴ * M).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  rw [fourierBandProj_def]
  calc
    M * (Mᴴ * M)⁻¹ * Mᴴ * (M * (Mᴴ * M)⁻¹ * Mᴴ)
      = M * ((Mᴴ * M)⁻¹ * (Mᴴ * M)) * (Mᴴ * M)⁻¹ * Mᴴ := by
        simp only [Matrix.mul_assoc]
    _ = M * (Mᴴ * M)⁻¹ * Mᴴ := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Idempotence of the signal-domain projector `signalBandProj B` when `IsUnit (Bᴴ * B)`. -/
theorem signalBandProj_mul_self_of_isUnit {G ιH : Type*} [Fintype G] [Fintype ιH]
    [DecidableEq ιH] {B : Matrix G ιH ℂ} (hU : IsUnit (Bᴴ * B)) :
    signalBandProj B * signalBandProj B = signalBandProj B :=
  fourierBandProj_mul_self_of_isUnit hU

/-- The Fourier-domain projector `fourierBandProj M` is Hermitian. -/
theorem isHermitian_fourierBandProj {ιG ιH : Type*} [Fintype ιG] [Fintype ιH]
    [DecidableEq ιH] (M : Matrix ιG ιH ℂ) : (fourierBandProj M).IsHermitian := by
  rw [Matrix.IsHermitian, fourierBandProj_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    (Matrix.isHermitian_conjTranspose_mul_self M).eq, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- The signal-domain projector `signalBandProj B` is Hermitian. -/
theorem isHermitian_signalBandProj {G ιH : Type*} [Fintype G] [Fintype ιH]
    [DecidableEq ιH] (B : Matrix G ιH ℂ) : (signalBandProj B).IsHermitian :=
  isHermitian_fourierBandProj B

/-- The Fourier-domain conjugation of `signalBandProj (FG_inv * M)` equals `fourierBandProj M`. -/
theorem mul_signalBandProj_mul_of_conjTranspose {G ιG ιH : Type*}
    [Fintype G] [Fintype ιG] [Fintype ιH] [DecidableEq ιG] [DecidableEq ιH]
    {FG : Matrix ιG G ℂ} {FG_inv : Matrix G ιG ℂ} {M : Matrix ιG ιH ℂ}
    {c : ℂ} (hc : c ≠ 0) (hFG : FG * FG_inv = 1) (hFG_herm : FG_invᴴ = c • FG) :
    FG * signalBandProj (bandlimitedBasis FG_inv M) * FG_inv = fourierBandProj M := by
  rw [signalBandProj_eq_conj_fourierBandProj hc hFG hFG_herm]
  calc
    FG * (FG_inv * fourierBandProj M * FG) * FG_inv
      = (FG * FG_inv) * fourierBandProj M * (FG * FG_inv) := by
        simp only [Matrix.mul_assoc]
    _ = fourierBandProj M := by rw [hFG, Matrix.one_mul, Matrix.mul_one]

/-- Any signal in the range of `signalBandProj (bandlimitedBasis FG_inv M)` is perfectly
reconstructed from its subsampled restriction by `interpMatrix (bandlimitedBasis FG_inv M) FH`. -/
theorem perfect_reconstruction_of_signalBandProj {G H ιG ιH : Type*}
    [Fintype G] [Fintype H] [Fintype ιG] [Fintype ιH] [DecidableEq ιH]
    {S : Matrix H G ℂ} {FG_inv : Matrix G ιG ℂ} {FH : Matrix ιH H ℂ} {FH_inv : Matrix H ιH ℂ}
    {M : Matrix ιG ιH ℂ} (hM : IsPerfectSubsamplingMap S FG_inv FH_inv M)
    (hFH : FH * FH_inv = 1) (x : G → ℂ) :
    interpMatrix (bandlimitedBasis FG_inv M) FH *ᵥ
        (S *ᵥ (signalBandProj (bandlimitedBasis FG_inv M) *ᵥ x)) =
      signalBandProj (bandlimitedBasis FG_inv M) *ᵥ x := by
  rw [signalBandProj_def, interpMatrix_def]
  set B := bandlimitedBasis FG_inv M
  set xc : ιH → ℂ := ((Bᴴ * B)⁻¹ * Bᴴ) *ᵥ x
  have hBx : (B * (Bᴴ * B)⁻¹ * Bᴴ) *ᵥ x = B *ᵥ xc := by
    simp only [xc, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hSB : S * B = FH_inv := by
    dsimp only [B]
    rw [bandlimitedBasis_def, ← isPerfectSubsamplingMap_iff.mp hM]
  rw [hBx]
  calc
    (B * FH) *ᵥ (S *ᵥ (B *ᵥ xc))
      = B *ᵥ ((FH * (S * B)) *ᵥ xc) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = B *ᵥ ((FH * FH_inv) *ᵥ xc) := by rw [hSB]
    _ = B *ᵥ xc := by rw [hFH, Matrix.one_mulVec]

/-- General matrix form of the subgroup sampling theorem: if `FG *ᵥ x` lies in the
1-eigenspace of `fourierBandProj M`, then `(ℬ * FH) *ᵥ (S *ᵥ x) = x`. -/
theorem perfect_reconstruction_of_mem_eigenspace {G H ιG ιH : Type*}
    [Fintype G] [Fintype H] [Fintype ιG] [Fintype ιH]
    [DecidableEq G] [DecidableEq ιG] [DecidableEq ιH]
    {S : Matrix H G ℂ} {FG : Matrix ιG G ℂ} {FG_inv : Matrix G ιG ℂ}
    {FH : Matrix ιH H ℂ} {FH_inv : Matrix H ιH ℂ} {M : Matrix ιG ιH ℂ}
    {c : ℂ} (hc : c ≠ 0) (hFG : FG * FG_inv = 1) (hFG' : FG_inv * FG = 1)
    (hFG_herm : FG_invᴴ = c • FG) (hM : IsPerfectSubsamplingMap S FG_inv FH_inv M)
    (hFH : FH * FH_inv = 1) {x : G → ℂ}
    (hx : fourierBandProj M *ᵥ (FG *ᵥ x) = FG *ᵥ x) :
    interpMatrix (bandlimitedBasis FG_inv M) FH *ᵥ (S *ᵥ x) = x := by
  have hproj : signalBandProj (bandlimitedBasis FG_inv M) *ᵥ x = x := by
    calc
      signalBandProj (bandlimitedBasis FG_inv M) *ᵥ x
        = (FG_inv * fourierBandProj M * FG) *ᵥ x := by
          rw [signalBandProj_eq_conj_fourierBandProj hc hFG hFG_herm]
      _ = FG_inv *ᵥ (fourierBandProj M *ᵥ (FG *ᵥ x)) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = FG_inv *ᵥ (FG *ᵥ x) := by rw [hx]
      _ = x := by rw [Matrix.mulVec_mulVec, hFG', Matrix.one_mulVec]
  simpa only [hproj] using perfect_reconstruction_of_signalBandProj hM hFH x

section Specializations

variable (G : Type*) [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G] [DecidableEq G] [Fintype (IrrepClass ℂ G)]
  {H : Subgroup G} [Fintype H] [Fintype (IrrepClass ℂ H)] [DecidableEq (IrrepIndex H)]

/-- Anti-aliasing a signal by `signalBandProj` places its Fourier transform into the
1-eigenspace of `fourierBandProj M`. -/
theorem fourierBandProj_mulVec_fourierMatrix_signalBandProj
    {M : Matrix (IrrepIndex G) (IrrepIndex H) ℂ}
    (hM : IsPerfectSubsamplingMap (subsamplingMatrix G H) (invFourierMatrix G)
      (invFourierMatrix H) M)
    (x : G → ℂ) :
    let xaa := signalBandProj (bandlimitedBasis (invFourierMatrix G) M) *ᵥ x
    fourierBandProj M *ᵥ (fourierMatrix G *ᵥ xaa) = fourierMatrix G *ᵥ xaa := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hFG : fourierMatrix G * invFourierMatrix G = 1 :=
    fourierMatrix_mul_invFourierMatrix G
  have hFH : fourierMatrix H * invFourierMatrix H = 1 :=
    fourierMatrix_mul_invFourierMatrix H
  have hU : IsUnit (Mᴴ * M) :=
    (isUnit_conjTranspose_mul_of_isPerfectSubsamplingMap hM hFH).1
  have hproj :
      fourierMatrix G *ᵥ (signalBandProj (bandlimitedBasis (invFourierMatrix G) M) *ᵥ x) =
        fourierBandProj M *ᵥ (fourierMatrix G *ᵥ x) := by
    rw [signalBandProj_eq_conj_fourierBandProj hc hFG (conjTranspose_invFourierMatrix G)]
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hFG, Matrix.one_mul]
  dsimp only
  rw [hproj, Matrix.mulVec_mulVec, fourierBandProj_mul_self_of_isUnit hU]

/-- Subgroup Sampling Theorem for complex-valued signals on a finite group `G` and subgroup
`H`: if `fourierMatrix G *ᵥ x` lies in the 1-eigenspace of `fourierBandProj M`, then `x` is
perfectly reconstructed from `subsamplingMatrix G H *ᵥ x` via
`interpMatrix (bandlimitedBasis (invFourierMatrix G) M) (fourierMatrix H)`. -/
theorem subgroup_sampling_theorem {M : Matrix (IrrepIndex G) (IrrepIndex H) ℂ}
    (hM : IsPerfectSubsamplingMap (subsamplingMatrix G H) (invFourierMatrix G)
      (invFourierMatrix H) M)
    {x : G → ℂ}
    (hx : fourierBandProj M *ᵥ (fourierMatrix G *ᵥ x) = fourierMatrix G *ᵥ x) :
    interpMatrix (bandlimitedBasis (invFourierMatrix G) M) (fourierMatrix H) *ᵥ
        (subsamplingMatrix G H *ᵥ x) = x := by
  classical
  exact perfect_reconstruction_of_mem_eigenspace
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (fourierMatrix_mul_invFourierMatrix G)
    (invFourierMatrix_mul_fourierMatrix G)
    (conjTranspose_invFourierMatrix G)
    hM
    (fourierMatrix_mul_invFourierMatrix H)
    hx

/-- Subgroup Sampling Theorem for real-valued signals `x : G → ℝ` lifted to `G → ℂ`. -/
theorem subgroup_sampling_theorem_real {M : Matrix (IrrepIndex G) (IrrepIndex H) ℂ}
    (hM : IsPerfectSubsamplingMap (subsamplingMatrix G H) (invFourierMatrix G)
      (invFourierMatrix H) M)
    {x : G → ℝ}
    (hx : fourierBandProj M *ᵥ (fourierMatrix G *ᵥ (fun g ↦ (x g : ℂ))) =
      fourierMatrix G *ᵥ (fun g ↦ (x g : ℂ))) :
    interpMatrix (bandlimitedBasis (invFourierMatrix G) M) (fourierMatrix H) *ᵥ
        (subsamplingMatrix G H *ᵥ (fun g ↦ (x g : ℂ))) =
      fun g ↦ (x g : ℂ) :=
  subgroup_sampling_theorem G hM hx

/-- Real-part pointwise recovery corollary of the Subgroup Sampling Theorem for real signals. -/
theorem subgroup_sampling_theorem_real_re {M : Matrix (IrrepIndex G) (IrrepIndex H) ℂ}
    (hM : IsPerfectSubsamplingMap (subsamplingMatrix G H) (invFourierMatrix G)
      (invFourierMatrix H) M)
    {x : G → ℝ}
    (hx : fourierBandProj M *ᵥ (fourierMatrix G *ᵥ (fun g ↦ (x g : ℂ))) =
      fourierMatrix G *ᵥ (fun g ↦ (x g : ℂ)))
    (g : G) :
    ((interpMatrix (bandlimitedBasis (invFourierMatrix G) M) (fourierMatrix H) *ᵥ
        (subsamplingMatrix G H *ᵥ (fun g' ↦ (x g' : ℂ)))) g).re = x g := by
  rw [subgroup_sampling_theorem_real G hM hx]
  exact Complex.ofReal_re (x g)

end Specializations

end SubgroupSampling

end Papers.arxiv_2504_17258
