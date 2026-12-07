module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. P. Ferreira, M. L. N. Goncalves, P. R.
   Oliveira, "Local convergence analysis of inexact Gauss-Newton like methods under majorant
   condition", arXiv:1008.1916v1, https://arxiv.org/abs/1008.1916. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Bounded Moore–Penrose Pseudoinverses and Operator Perturbation Lemmas

Self-contained Hilbert-space Moore–Penrose pseudoinverse construction, totalized operator
condition number, normal-equation identities, Banach perturbation around the identity, and
Wedin–Stewart pseudoinverse perturbation bounds supporting Section 1.1 (Lemmas 1–3) of Ferreira,
Goncalves, and Oliveira, *Local convergence analysis of inexact Gauss-Newton like methods under
majorant condition* (`arXiv:1008.1916v1`, 2010), built directly on `Mathlib` and `TauCeti`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.«arxiv-1008.1916».moorePenrose`: bounded Moore–Penrose pseudoinverse of a closed-range
  continuous linear operator between complete Hilbert spaces, built from
  `ContinuousLinearMap.orthogonalKerEquivRange`.
* `Papers.«arxiv-1008.1916».opCond`: totalized operator condition number `‖T‖ * ‖T.inverse‖`.

## Main results

* Projection and Penrose characterization: `comp_moorePenrose_eq_starProjection_range`,
  `apply_moorePenrose_eq_starProjection`, `apply_moorePenrose_of_mem_range`,
  `moorePenrose_comp_eq_starProjection_ker_orthogonal`, `isMoorePenroseInverse_moorePenrose`,
  `eq_moorePenrose_iff_isMoorePenroseInverse`.
* Banach perturbation (Section 1.1, Lemma 1): `isInvertible_of_norm_sub_one_lt`,
  `norm_inverse_le_of_norm_sub_one_lt`.
* Normal-equation representation `A† = (A* A)⁻¹ A*`:
  `moorePenrose_comp_self_eq_one`, `moorePenrose_apply_self`,
  `norm_le_norm_moorePenrose_mul_norm_apply`, `one_le_norm_mul_norm_moorePenrose`,
  `norm_moorePenrose_pos`, `isInvertible_adjoint_comp_of_injective`,
  `inverse_adjoint_comp_eq_moorePenrose_comp_adjoint`,
  `inverse_adjoint_comp_comp_adjoint_eq_moorePenrose`,
  `adjoint_comp_comp_moorePenrose_eq_adjoint`, `moorePenrose_eq_inverse_of_isInvertible`.
* Closed-range persistence and Wedin–Stewart perturbation bounds (Section 1.1, Lemmas 2–3):
  `injective_and_isClosed_range_of_norm_comp_moorePenrose_lt`,
  `injective_and_isClosed_range_of_norm_moorePenrose_mul_lt`,
  `norm_moorePenrose_le_of_norm_mul_lt`, `norm_moorePenrose_sub_le_of_norm_mul_lt`.
-/

public section

open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_1008_1916

/-! ### Bounded closed-range Moore–Penrose pseudoinverse -/

section MoorePenrose

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The bounded **Moore–Penrose pseudoinverse** of a continuous linear operator `A : H₁ →L[𝕜] H₂`
with closed range between complete Hilbert spaces. It projects orthogonally onto `A.range`, applies
the inverse of `A.orthogonalKerEquivRange hA : A.kerᗮ ≃L[𝕜] A.range`, and embeds `A.kerᗮ` into
`H₁`. -/
noncomputable def moorePenrose (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    H₂ →L[𝕜] H₁ :=
  have : CompleteSpace A.range := hA.completeSpace_coe
  A.kerᗮ.subtypeL.comp
    ((A.orthogonalKerEquivRange hA).symm.toContinuousLinearMap.comp
      A.range.orthogonalProjectionOnto)

/-- Explicit composition formula for `moorePenrose`. -/
theorem moorePenrose_def (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    [A.range.HasOrthogonalProjection] :
    moorePenrose A hA =
      A.kerᗮ.subtypeL.comp
        ((A.orthogonalKerEquivRange hA).symm.toContinuousLinearMap.comp
          A.range.orthogonalProjectionOnto) := by rfl

/-- The Moore–Penrose pseudoinverse maps every vector into `A.kerᗮ`. -/
@[simp]
theorem moorePenrose_apply_mem_ker_orthogonal (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (y : H₂) :
    moorePenrose A hA y ∈ A.kerᗮ := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  rw [moorePenrose_def]
  exact Subtype.coe_prop _

/-- The Moore–Penrose pseudoinverse vanishes on `A.rangeᗮ`. -/
theorem moorePenrose_apply_of_mem_orthogonal_range (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) {y : H₂} (hy : y ∈ A.rangeᗮ) :
    moorePenrose A hA y = 0 := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  rw [moorePenrose_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    A.range.orthogonalProjectionOnto_apply_of_mem_orthogonal hy, map_zero, map_zero]

/-- `A ∘L A⁺` is the orthogonal projection onto `A.range`. -/
@[simp]
theorem comp_moorePenrose_eq_starProjection_range (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) [A.range.HasOrthogonalProjection] :
    A ∘L moorePenrose A hA = A.range.starProjection := by
  ext y
  simp only [ContinuousLinearMap.comp_apply, moorePenrose_def, Submodule.subtypeL_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.orthogonalKerEquivRange_symm_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- Pointwise form of `A ∘L A⁺ = P_{ran A}`. -/
theorem apply_moorePenrose_eq_starProjection (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) [A.range.HasOrthogonalProjection] (y : H₂) :
    A (moorePenrose A hA y) = A.range.starProjection y :=
  DFunLike.congr_fun (comp_moorePenrose_eq_starProjection_range A hA) y

/-- On `A.range`, `moorePenrose A hA` is a right inverse of `A`. -/
theorem apply_moorePenrose_of_mem_range (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) {y : H₂} (hy : y ∈ A.range) :
    A (moorePenrose A hA y) = y := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  rw [apply_moorePenrose_eq_starProjection, Submodule.starProjection_eq_self_iff.mpr hy]

/-- `A⁺ ∘L A` is the orthogonal projection onto `A.kerᗮ`. -/
@[simp]
theorem moorePenrose_comp_eq_starProjection_ker_orthogonal (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    moorePenrose A hA ∘L A = A.kerᗮ.starProjection := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  have hkerClosed : IsClosed (A.ker : Set H₁) := isClosed_singleton.preimage A.continuous
  have : CompleteSpace A.ker := hkerClosed.completeSpace_coe
  ext x
  rw [ContinuousLinearMap.comp_apply, moorePenrose_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ContinuousLinearEquiv.coe_coe]
  have hAx : A (A.kerᗮ.orthogonalProjectionOnto x : H₁) = A x := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
      map_sub]
    have hmem : A.ker.starProjection x ∈ A.ker := A.ker.starProjection_apply_mem x
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
    rw [hmem, sub_zero]
  have hproj : A.range.orthogonalProjectionOnto (A x) =
      A.orthogonalKerEquivRange hA (A.kerᗮ.orthogonalProjectionOnto x) := by
    have hxA : A x ∈ A.range := ⟨x, rfl⟩
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      A.range.starProjection_eq_self_iff.mpr hxA,
      ContinuousLinearMap.orthogonalKerEquivRange_apply, hAx]
  rw [hproj, ContinuousLinearEquiv.symm_apply_apply, Submodule.coe_orthogonalProjectionOnto_apply]

/-- The bounded Moore–Penrose pseudoinverse satisfies all four Penrose equations in
`TauCeti`'s `LinearMap.IsMoorePenroseInverse`. -/
@[simp]
theorem isMoorePenroseInverse_moorePenrose (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    LinearMap.IsMoorePenroseInverse (A : H₁ →ₗ[𝕜] H₂) (moorePenrose A hA : H₂ →ₗ[𝕜] H₁) where
  comp_comp_self := LinearMap.ext fun x ↦ by
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using
      apply_moorePenrose_of_mem_range A hA (LinearMap.mem_range_self _ x)
  comp_comp_self' := LinearMap.ext fun y ↦ by
    have hcomp := DFunLike.congr_fun
      (moorePenrose_comp_eq_starProjection_ker_orthogonal A hA) (moorePenrose A hA y)
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      Submodule.starProjection_eq_self_iff.mpr (moorePenrose_apply_mem_ker_orthogonal A hA y)]
      using hcomp
  isSymmetric_comp := by
    have : CompleteSpace A.range := hA.completeSpace_coe
    have hcomp : (A : H₁ →ₗ[𝕜] H₂) ∘ₗ (moorePenrose A hA : H₂ →ₗ[𝕜] H₁) =
        (A.range.starProjection : H₂ →ₗ[𝕜] H₂) :=
      congrArg ContinuousLinearMap.toLinearMap (comp_moorePenrose_eq_starProjection_range A hA)
    rw [hcomp]
    exact A.range.starProjection_isSymmetric
  isSymmetric_comp' := by
    have hcomp : (moorePenrose A hA : H₂ →ₗ[𝕜] H₁) ∘ₗ (A : H₁ →ₗ[𝕜] H₂) =
        (A.kerᗮ.starProjection : H₁ →ₗ[𝕜] H₁) :=
      congrArg ContinuousLinearMap.toLinearMap
        (moorePenrose_comp_eq_starProjection_ker_orthogonal A hA)
    rw [hcomp]
    exact A.kerᗮ.starProjection_isSymmetric

/-- A bounded linear operator `B : H₂ →L[𝕜] H₁` satisfies the four Penrose equations for a
closed-range operator `A : H₁ →L[𝕜] H₂` if and only if `B = moorePenrose A hA`. -/
theorem eq_moorePenrose_iff_isMoorePenroseInverse (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (B : H₂ →L[𝕜] H₁) :
    LinearMap.IsMoorePenroseInverse (A : H₁ →ₗ[𝕜] H₂) (B : H₂ →ₗ[𝕜] H₁) ↔
      B = moorePenrose A hA :=
  ⟨fun h ↦ ContinuousLinearMap.coe_injective
      (h.unique (isMoorePenroseInverse_moorePenrose A hA)),
    fun h ↦ h ▸ isMoorePenroseInverse_moorePenrose A hA⟩

end MoorePenrose

/-! ### Totalized operator condition number -/

section ConditionNumber

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The totalized **condition number** `‖T‖ * ‖T.inverse‖` of a continuous linear map
`T : E →L[𝕜] F`. When `T` is not invertible, `T.inverse = 0` so `opCond T = 0`. -/
noncomputable def opCond (T : E →L[𝕜] F) : ℝ :=
  ‖T‖ * ‖T.inverse‖

/-- Definitional unfolding of `opCond`. -/
theorem opCond_def (T : E →L[𝕜] F) : opCond T = ‖T‖ * ‖T.inverse‖ := by
  rfl

/-- The condition number of any continuous linear map is nonnegative. -/
theorem opCond_nonneg (T : E →L[𝕜] F) : 0 ≤ opCond T :=
  mul_nonneg (norm_nonneg T) (norm_nonneg T.inverse)

/-- The condition number of the zero operator is `0`. -/
@[simp]
theorem opCond_zero : opCond (0 : E →L[𝕜] F) = 0 := by
  simp [opCond_def]

/-- The condition number of a non-invertible operator is `0` under totalized inversion. -/
theorem opCond_eq_zero_of_not_isInvertible {T : E →L[𝕜] F} (hT : ¬ T.IsInvertible) :
    opCond T = 0 := by
  simp [opCond_def, ContinuousLinearMap.inverse_of_not_isInvertible hT]

/-- On a nontrivial normed space, the identity operator has condition number `1`. -/
@[simp]
theorem opCond_one [Nontrivial E] : opCond (1 : E →L[𝕜] E) = 1 := by
  rw [opCond_def, show (1 : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E from rfl,
    ContinuousLinearMap.inverse_id, ContinuousLinearMap.norm_id, mul_one]

/-- On a nontrivial domain, every invertible continuous linear map has condition number at least
`1`. -/
theorem one_le_opCond_of_isInvertible [Nontrivial E] {T : E →L[𝕜] F} (hT : T.IsInvertible) :
    1 ≤ opCond T := by
  calc
    (1 : ℝ) = ‖ContinuousLinearMap.id 𝕜 E‖ := ContinuousLinearMap.norm_id.symm
    _ = ‖T.inverse ∘L T‖ := by rw [hT.inverse_comp_self]
    _ ≤ ‖T.inverse‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = opCond T := mul_comm _ _

/-- Scaling a continuous linear map by a nonzero scalar preserves its condition number. -/
@[simp]
theorem opCond_smul {c : 𝕜} (hc : c ≠ 0) (T : E →L[𝕜] F) : opCond (c • T) = opCond T := by
  rw [opCond_def, opCond_def, norm_smul, ContinuousLinearMap.inverse_smul c T, norm_smul,
    norm_inv]
  have hc0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  calc
    ‖c‖ * ‖T‖ * (‖c‖⁻¹ * ‖T.inverse‖) = ‖c‖ * ‖c‖⁻¹ * (‖T‖ * ‖T.inverse‖) := by ring
    _ = ‖T‖ * ‖T.inverse‖ := by rw [mul_inv_cancel₀ hc0, one_mul]

/-- Commuted product identity `‖T.inverse‖ * ‖T‖ = opCond T`. -/
theorem norm_inverse_mul_norm (T : E →L[𝕜] F) : ‖T.inverse‖ * ‖T‖ = opCond T :=
  mul_comm _ _

/-- Taking totalized inverses preserves the condition number. -/
@[simp]
theorem opCond_inverse (T : E →L[𝕜] F) : opCond T.inverse = opCond T := by
  by_cases hT : T.IsInvertible
  · rw [opCond_def, opCond_def, hT.inverse_inverse, mul_comm]
  · rw [ContinuousLinearMap.inverse_of_not_isInvertible hT, opCond_zero,
      opCond_eq_zero_of_not_isInvertible hT]

end ConditionNumber

/-! ### Banach perturbation around the identity (Section 1.1, Lemma 1) -/

section BanachPerturbation

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem isInvertible_one_clm : (1 : E →L[𝕜] E).IsInvertible :=
  ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl 𝕜 E)

private theorem norm_inverse_one_clm_le : ‖(1 : E →L[𝕜] E).inverse‖ ≤ 1 := by
  rw [show (1 : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E from rfl,
    ContinuousLinearMap.inverse_id]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

variable [CompleteSpace E]

/-- **Banach perturbation lemma around the identity**: on a Banach space `E`, every continuous
linear endomorphism `B` with `‖B - 1‖ < 1` is invertible. -/
theorem isInvertible_of_norm_sub_one_lt {B : E →L[𝕜] E} (hB : ‖B - 1‖ < 1) :
    B.IsInvertible :=
  (isInvertible_one_clm (𝕜 := 𝕜) (E := E)).of_mul_norm_sub_lt norm_inverse_one_clm_le
    (by simpa only [one_mul] using hB)

/-- **Banach perturbation norm bound around the identity**: if `‖B - 1‖ < 1` on a Banach space `E`,
then `‖B.inverse‖ ≤ 1 / (1 - ‖B - 1‖)`. -/
theorem norm_inverse_le_of_norm_sub_one_lt {B : E →L[𝕜] E} (hB : ‖B - 1‖ < 1) :
    ‖B.inverse‖ ≤ 1 / (1 - ‖B - 1‖) := by
  simpa only [one_mul] using
    (isInvertible_one_clm (𝕜 := 𝕜) (E := E)).norm_inverse_le_of_mul_norm_sub_lt
      norm_inverse_one_clm_le (by simpa only [one_mul] using hB)

end BanachPerturbation

/-! ### Normal equations and Moore–Penrose pseudoinverses -/

section NormalEquations

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- For an injective closed-range operator `A : H₁ →L[𝕜] H₂`, `A⁺ ∘L A` equals the identity `1`. -/
theorem moorePenrose_comp_self_eq_one (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    (hinj : Function.Injective A) :
    moorePenrose A hA ∘L A = 1 := by
  ext x
  have hcomp := DFunLike.congr_fun (moorePenrose_comp_eq_starProjection_ker_orthogonal A hA) x
  have hker : A.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have horth : A.kerᗮ = ⊤ := eq_top_iff.mpr fun z _ ↦
    (A.ker.mem_orthogonal z).mpr fun u hu ↦ by
      rw [hker, Submodule.mem_bot] at hu
      simp [hu]
  have hmem : x ∈ A.kerᗮ := horth ▸ Submodule.mem_top
  rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hmem] at hcomp
  exact hcomp

/-- Pointwise left-inverse identity `moorePenrose A hA (A x) = x` when `A` is injective with
closed range. -/
@[simp]
theorem moorePenrose_apply_self (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    (hinj : Function.Injective A) (x : H₁) :
    moorePenrose A hA (A x) = x :=
  DFunLike.congr_fun (moorePenrose_comp_self_eq_one A hA hinj) x

/-- Lower norm bound `‖x‖ ≤ ‖moorePenrose A hA‖ * ‖A x‖` for an injective closed-range operator
`A`. -/
theorem norm_le_norm_moorePenrose_mul_norm_apply (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) (x : H₁) :
    ‖x‖ ≤ ‖moorePenrose A hA‖ * ‖A x‖ := by
  calc
    ‖x‖ = ‖moorePenrose A hA (A x)‖ := by rw [moorePenrose_apply_self A hA hinj x]
    _ ≤ ‖moorePenrose A hA‖ * ‖A x‖ := ContinuousLinearMap.le_opNorm _ _

/-- On a nontrivial domain `H₁`, an injective closed-range operator satisfies
`1 ≤ ‖A‖ * ‖moorePenrose A hA‖`. -/
theorem one_le_norm_mul_norm_moorePenrose [Nontrivial H₁] (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    1 ≤ ‖A‖ * ‖moorePenrose A hA‖ := by
  calc
    (1 : ℝ) = ‖ContinuousLinearMap.id 𝕜 H₁‖ := ContinuousLinearMap.norm_id.symm
    _ = ‖moorePenrose A hA ∘L A‖ := by rw [moorePenrose_comp_self_eq_one A hA hinj]; rfl
    _ ≤ ‖moorePenrose A hA‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖A‖ * ‖moorePenrose A hA‖ := mul_comm _ _

/-- On a nontrivial Hilbert space `H₁`, the Moore–Penrose pseudoinverse of an injective
closed-range operator has strictly positive operator norm. -/
theorem norm_moorePenrose_pos [Nontrivial H₁] (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    0 < ‖moorePenrose A hA‖ := by
  by_contra! hle
  have h0 : ‖moorePenrose A hA‖ = 0 := le_antisymm hle (norm_nonneg _)
  have h1 := one_le_norm_mul_norm_moorePenrose A hA hinj
  rw [h0, mul_zero] at h1
  linarith

private theorem adjoint_comp_moorePenrose_eq_self (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    (A ∘L moorePenrose A hA).adjoint = A ∘L moorePenrose A hA := by
  have hsymm : (A ∘L moorePenrose A hA).IsSymmetric :=
    (isMoorePenroseInverse_moorePenrose A hA).isSymmetric_comp
  exact hsymm.clm_adjoint_eq

private theorem moorePenrose_adjoint_comp_adjoint_eq_comp_moorePenrose (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    (moorePenrose A hA).adjoint ∘L A.adjoint = A ∘L moorePenrose A hA := by
  rw [← ContinuousLinearMap.adjoint_comp, adjoint_comp_moorePenrose_eq_self A hA]

private theorem moorePenrose_comp_adjoint_comp_adjoint_comp_self (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    (moorePenrose A hA ∘L (moorePenrose A hA).adjoint) ∘L (A.adjoint ∘L A) = 1 := by
  calc
    (moorePenrose A hA ∘L (moorePenrose A hA).adjoint) ∘L (A.adjoint ∘L A)
        = moorePenrose A hA ∘L ((moorePenrose A hA).adjoint ∘L A.adjoint) ∘L A := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = moorePenrose A hA ∘L (A ∘L moorePenrose A hA) ∘L A := by
      rw [moorePenrose_adjoint_comp_adjoint_eq_comp_moorePenrose A hA]
    _ = (moorePenrose A hA ∘L A) ∘L (moorePenrose A hA ∘L A) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = 1 := by
      rw [moorePenrose_comp_self_eq_one A hA hinj]
      ext x
      simp

private theorem adjoint_comp_comp_moorePenrose_comp_adjoint (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    (A.adjoint ∘L A) ∘L (moorePenrose A hA ∘L (moorePenrose A hA).adjoint) = 1 := by
  have hcomp_adj : A.adjoint ∘L (moorePenrose A hA).adjoint = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, moorePenrose_comp_self_eq_one A hA hinj,
      ContinuousLinearMap.adjoint_one]
  calc
    (A.adjoint ∘L A) ∘L (moorePenrose A hA ∘L (moorePenrose A hA).adjoint)
        = A.adjoint ∘L (A ∘L moorePenrose A hA) ∘L (moorePenrose A hA).adjoint := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = A.adjoint ∘L ((moorePenrose A hA).adjoint ∘L A.adjoint) ∘L
          (moorePenrose A hA).adjoint := by
      rw [moorePenrose_adjoint_comp_adjoint_eq_comp_moorePenrose A hA]
    _ = (A.adjoint ∘L (moorePenrose A hA).adjoint) ∘L
          (A.adjoint ∘L (moorePenrose A hA).adjoint) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = 1 := by
      rw [hcomp_adj]
      ext x
      simp

/-- When `A : H₁ →L[𝕜] H₂` is injective with closed range, the normal operator `A.adjoint ∘L A`
is invertible (with two-sided inverse `A⁺ ∘L (A⁺)†`). -/
theorem isInvertible_adjoint_comp_of_injective (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    (A.adjoint ∘L A).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse
    (adjoint_comp_comp_moorePenrose_comp_adjoint A hA hinj)
    (moorePenrose_comp_adjoint_comp_adjoint_comp_self A hA hinj)

/-- For an injective closed-range operator `A : H₁ →L[𝕜] H₂`, the inverse of the normal operator
`A† ∘L A` equals `A⁺ ∘L (A⁺)†`. -/
theorem inverse_adjoint_comp_eq_moorePenrose_comp_adjoint (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    (A.adjoint ∘L A).inverse = moorePenrose A hA ∘L (moorePenrose A hA).adjoint :=
  ContinuousLinearMap.inverse_eq
    (adjoint_comp_comp_moorePenrose_comp_adjoint A hA hinj)
    (moorePenrose_comp_adjoint_comp_adjoint_comp_self A hA hinj)

private theorem moorePenrose_comp_adjoint_comp_adjoint (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    (moorePenrose A hA ∘L (moorePenrose A hA).adjoint) ∘L A.adjoint = moorePenrose A hA := by
  calc
    (moorePenrose A hA ∘L (moorePenrose A hA).adjoint) ∘L A.adjoint
        = moorePenrose A hA ∘L ((moorePenrose A hA).adjoint ∘L A.adjoint) :=
      ContinuousLinearMap.comp_assoc _ _ _
    _ = moorePenrose A hA ∘L (A ∘L moorePenrose A hA) := by
      rw [moorePenrose_adjoint_comp_adjoint_eq_comp_moorePenrose A hA]
    _ = moorePenrose A hA :=
      ContinuousLinearMap.coe_injective (isMoorePenroseInverse_moorePenrose A hA).comp_comp_self'

/-- Normal-equation representation of the Moore–Penrose pseudoinverse of an injective closed-range
operator: `(A† ∘L A).inverse ∘L A† = A⁺`. -/
theorem inverse_adjoint_comp_comp_adjoint_eq_moorePenrose (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    (A.adjoint ∘L A).inverse ∘L A.adjoint = moorePenrose A hA := by
  rw [inverse_adjoint_comp_eq_moorePenrose_comp_adjoint A hA hinj,
    moorePenrose_comp_adjoint_comp_adjoint A hA]

/-- Normal-equation cancellation `(A† ∘L A) ∘L A⁺ = A†` for every closed-range operator `A`
(without requiring injectivity). -/
theorem adjoint_comp_comp_moorePenrose_eq_adjoint (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    (A.adjoint ∘L A) ∘L moorePenrose A hA = A.adjoint := by
  have hABA : (A ∘L moorePenrose A hA) ∘L A = A := by
    rw [ContinuousLinearMap.comp_assoc]
    exact ContinuousLinearMap.coe_injective (isMoorePenroseInverse_moorePenrose A hA).comp_comp_self
  calc
    (A.adjoint ∘L A) ∘L moorePenrose A hA
        = A.adjoint ∘L (A ∘L moorePenrose A hA) := ContinuousLinearMap.comp_assoc _ _ _
    _ = A.adjoint ∘L (A ∘L moorePenrose A hA).adjoint := by
      rw [adjoint_comp_moorePenrose_eq_self A hA]
    _ = ((A ∘L moorePenrose A hA) ∘L A).adjoint := by rw [← ContinuousLinearMap.adjoint_comp]
    _ = A.adjoint := by rw [hABA]

/-- For an invertible operator between complete Hilbert spaces,
`moorePenrose A hA = A.inverse`. -/
theorem moorePenrose_eq_inverse_of_isInvertible (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinv : A.IsInvertible) :
    moorePenrose A hA = A.inverse := by
  symm
  refine (eq_moorePenrose_iff_isMoorePenroseInverse A hA A.inverse).mp ?_
  exact LinearMap.IsMoorePenroseInverse.of_comp_eq_id
    (congrArg ContinuousLinearMap.toLinearMap hinv.inverse_comp_self)
    (congrArg ContinuousLinearMap.toLinearMap hinv.self_comp_inverse)

end NormalEquations

/-! ### Closed-range persistence and Wedin–Stewart perturbation (Section 1.1, Lemmas 2–3) -/

section WedinStewart

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **Closed-range persistence under operator-product smallness**: if `A : H₁ →L[𝕜] H₂` is
injective with closed range `hA` and `‖(B - A) ∘L moorePenrose A hA‖ < 1`, then `B` is injective
and has closed range. -/
theorem injective_and_isClosed_range_of_norm_comp_moorePenrose_lt (A B : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A)
    (hE : ‖(B - A) ∘L moorePenrose A hA‖ < 1) :
    Function.Injective B ∧ IsClosed (B.range : Set H₂) := by
  let U : H₂ →L[𝕜] H₂ := 1 + (B - A) ∘L moorePenrose A hA
  have hU_norm : ‖U - 1‖ < 1 := by
    simpa only [U, add_sub_cancel_left] using hE
  obtain ⟨e, he⟩ := isInvertible_of_norm_sub_one_lt hU_norm
  have hUA : U ∘L A = B := by
    have hone : (1 : H₂ →L[𝕜] H₂) ∘L A = A := by ext x; simp
    have hcomp1 : (B - A) ∘L (1 : H₁ →L[𝕜] H₁) = B - A := by ext x; simp
    calc
      U ∘L A = (1 : H₂ →L[𝕜] H₂) ∘L A + ((B - A) ∘L moorePenrose A hA) ∘L A := by
        simp only [U, ContinuousLinearMap.add_comp]
      _ = A + (B - A) ∘L (moorePenrose A hA ∘L A) := by
        rw [hone, ContinuousLinearMap.comp_assoc]
      _ = A + (B - A) := by rw [moorePenrose_comp_self_eq_one A hA hinj, hcomp1]
      _ = B := add_sub_cancel _ _
  have heA : (B : H₁ → H₂) = fun x ↦ e (A x) := by
    funext x
    have hx := DFunLike.congr_fun hUA x
    rw [ContinuousLinearMap.comp_apply, ← he] at hx
    exact hx.symm
  refine ⟨?_, ?_⟩
  · rw [heA]
    exact e.injective.comp hinj
  · have hrange : (B.range : Set H₂) = (e.symm : H₂ → H₂) ⁻¹' (A.range : Set H₂) := by
      ext y
      simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        Set.mem_preimage, heA]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, (e.symm_apply_apply (A x)).symm⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, (congrArg e hx).trans (e.apply_symm_apply y)⟩
    rw [hrange]
    exact hA.preimage e.symm.continuous

/-- **Closed-range persistence under norm-product smallness**: if `A : H₁ →L[𝕜] H₂` is injective
with closed range `hA` and `‖moorePenrose A hA‖ * ‖B - A‖ < 1`, then `B` is injective and has
closed range. -/
theorem injective_and_isClosed_range_of_norm_moorePenrose_mul_lt (A B : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A)
    (hE : ‖moorePenrose A hA‖ * ‖B - A‖ < 1) :
    Function.Injective B ∧ IsClosed (B.range : Set H₂) := by
  refine injective_and_isClosed_range_of_norm_comp_moorePenrose_lt A B hA hinj ?_
  calc
    ‖(B - A) ∘L moorePenrose A hA‖ ≤ ‖B - A‖ * ‖moorePenrose A hA‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖moorePenrose A hA‖ * ‖B - A‖ := mul_comm _ _
    _ < 1 := hE

/-- **Wedin–Stewart pseudoinverse norm bound**: if `A : H₁ →L[𝕜] H₂` is injective with closed
range `hA`, `B` has closed range `hB`, and `‖moorePenrose A hA‖ * ‖B - A‖ < 1`, then
`‖moorePenrose B hB‖ ≤ ‖moorePenrose A hA‖ / (1 - ‖moorePenrose A hA‖ * ‖B - A‖)`. -/
theorem norm_moorePenrose_le_of_norm_mul_lt (A B : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hB : IsClosed (B.range : Set H₂))
    (hinjA : Function.Injective A) (hE : ‖moorePenrose A hA‖ * ‖B - A‖ < 1) :
    ‖moorePenrose B hB‖ ≤ ‖moorePenrose A hA‖ / (1 - ‖moorePenrose A hA‖ * ‖B - A‖) := by
  have hδ : 0 < 1 - ‖moorePenrose A hA‖ * ‖B - A‖ := sub_pos.mpr hE
  have : CompleteSpace B.range := hB.completeSpace_coe
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hδ.le) fun y ↦ ?_
  set x : H₁ := moorePenrose B hB y
  have hx_id : x = moorePenrose A hA (B x) - moorePenrose A hA ((B - A) x) := by
    have hAx : moorePenrose A hA (A x) = x := moorePenrose_apply_self A hA hinjA x
    have hsub : B x - (B - A) x = A x := by simp only [sub_apply, sub_sub_cancel]
    rw [← map_sub, hsub, hAx]
  have hBx : B x = B.range.starProjection y := apply_moorePenrose_eq_starProjection B hB y
  have hBx_le : ‖B x‖ ≤ ‖y‖ := by
    rw [hBx]
    exact B.range.norm_starProjection_apply_le y
  have hx_le : ‖x‖ ≤ ‖moorePenrose A hA‖ * ‖y‖ + ‖moorePenrose A hA‖ * ‖B - A‖ * ‖x‖ := by
    calc
      ‖x‖ = ‖moorePenrose A hA (B x) - moorePenrose A hA ((B - A) x)‖ := congrArg norm hx_id
      _ ≤ ‖moorePenrose A hA (B x)‖ + ‖moorePenrose A hA ((B - A) x)‖ := norm_sub_le _ _
      _ ≤ ‖moorePenrose A hA‖ * ‖B x‖ + ‖moorePenrose A hA‖ * ‖(B - A) x‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ ‖moorePenrose A hA‖ * ‖y‖ + ‖moorePenrose A hA‖ * (‖B - A‖ * ‖x‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖moorePenrose A hA‖ * ‖y‖ + ‖moorePenrose A hA‖ * ‖B - A‖ * ‖x‖ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  nlinarith

/-- **Wedin–Stewart pseudoinverse perturbation bound**: if `A : H₁ →L[𝕜] H₂` is injective with
closed range `hA`, `B` has closed range `hB`, and `‖moorePenrose A hA‖ * ‖B - A‖ < 1`, then
`‖moorePenrose B hB - moorePenrose A hA‖ ≤
  √2 * ‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ / (1 - ‖moorePenrose A hA‖ * ‖B - A‖)`. -/
theorem norm_moorePenrose_sub_le_of_norm_mul_lt (A B : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hB : IsClosed (B.range : Set H₂))
    (hinjA : Function.Injective A) (hE : ‖moorePenrose A hA‖ * ‖B - A‖ < 1) :
    ‖moorePenrose B hB - moorePenrose A hA‖ ≤
      Real.sqrt 2 * ‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ /
        (1 - ‖moorePenrose A hA‖ * ‖B - A‖) := by
  set δ : ℝ := 1 - ‖moorePenrose A hA‖ * ‖B - A‖
  have hδ_pos : 0 < δ := sub_pos.mpr hE
  have hδ_le_one : δ ≤ 1 := sub_le_self _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hB_norm : ‖moorePenrose B hB‖ ≤ ‖moorePenrose A hA‖ / δ :=
    norm_moorePenrose_le_of_norm_mul_lt A B hA hB hinjA hE
  have : CompleteSpace B.range := hB.completeSpace_coe
  have hC_nn : 0 ≤ Real.sqrt 2 * ‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ / δ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun y ↦ ?_
  let y₁ : H₂ := B.range.starProjection y
  let y₂ : H₂ := B.rangeᗮ.starProjection y
  have hy_split : y₁ + y₂ = y := B.range.starProjection_add_starProjection_orthogonal y
  have hy_orth : ⟪y₁, y₂⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal B.range y₂).mp (B.rangeᗮ.starProjection_apply_mem y) y₁
      (B.range.starProjection_apply_mem y)
  have hy_pyth : ‖y‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y₁ y₂ hy_orth
    rw [hy_split] at hadd
    simpa only [sq] using hadd
  have hy₁_mem : y₁ ∈ B.range := B.range.starProjection_apply_mem y
  have hy₂_mem : y₂ ∈ B.rangeᗮ := B.rangeᗮ.starProjection_apply_mem y
  have hpart1 : ‖(moorePenrose B hB - moorePenrose A hA) y₁‖ ≤
      (‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y₁‖ := by
    have hBy₁ : B (moorePenrose B hB y₁) = y₁ := apply_moorePenrose_of_mem_range B hB hy₁_mem
    have hid1 : (moorePenrose B hB - moorePenrose A hA) y₁ =
        -(moorePenrose A hA ((B - A) (moorePenrose B hB y₁))) := by
      rw [sub_apply]
      calc
        moorePenrose B hB y₁ - moorePenrose A hA y₁
            = moorePenrose A hA (A (moorePenrose B hB y₁)) -
                moorePenrose A hA (B (moorePenrose B hB y₁)) := by
          rw [moorePenrose_apply_self A hA hinjA, hBy₁]
        _ = -(moorePenrose A hA (B (moorePenrose B hB y₁) - A (moorePenrose B hB y₁))) := by
          rw [map_sub, neg_sub]
        _ = -(moorePenrose A hA ((B - A) (moorePenrose B hB y₁))) := by
          simp only [sub_apply]
    calc
      ‖(moorePenrose B hB - moorePenrose A hA) y₁‖
          = ‖moorePenrose A hA ((B - A) (moorePenrose B hB y₁))‖ := by rw [hid1, norm_neg]
      _ ≤ ‖moorePenrose A hA‖ * ‖(B - A) (moorePenrose B hB y₁)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖moorePenrose A hA‖ * (‖B - A‖ * ‖moorePenrose B hB y₁‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖moorePenrose A hA‖ * (‖B - A‖ * (‖moorePenrose B hB‖ * ‖y₁‖)) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖moorePenrose A hA‖ * (‖B - A‖ * ((‖moorePenrose A hA‖ / δ) * ‖y₁‖)) := by
        gcongr
      _ = (‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y₁‖ := by ring
  have hpart2 : ‖(moorePenrose B hB - moorePenrose A hA) y₂‖ ≤
      (‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y₂‖ := by
    have hBy₂ : moorePenrose B hB y₂ = 0 :=
      moorePenrose_apply_of_mem_orthogonal_range B hB hy₂_mem
    have hBadj : B.adjoint y₂ = 0 := by
      have hker : y₂ ∈ B.adjoint.ker := by simpa only [← B.orthogonal_range] using hy₂_mem
      exact LinearMap.mem_ker.mp hker
    have hAadj : A.adjoint y₂ = -((B - A).adjoint y₂) := by
      have hsub : A = B - (B - A) := (sub_sub_cancel B A).symm
      calc
        A.adjoint y₂ = (B - (B - A)).adjoint y₂ := by rw [← hsub]
        _ = B.adjoint y₂ - (B - A).adjoint y₂ := by
          rw [map_sub, sub_apply]
        _ = -((B - A).adjoint y₂) := by rw [hBadj, zero_sub]
    have hnorm_eq : moorePenrose A hA y₂ =
        moorePenrose A hA ((moorePenrose A hA).adjoint (-((B - A).adjoint y₂))) := by
      have hfac := DFunLike.congr_fun (moorePenrose_comp_adjoint_comp_adjoint A hA) y₂
      simpa only [ContinuousLinearMap.comp_apply, hAadj] using hfac.symm
    have hid2 : (moorePenrose B hB - moorePenrose A hA) y₂ =
        moorePenrose A hA ((moorePenrose A hA).adjoint ((B - A).adjoint y₂)) := by
      rw [sub_apply, hBy₂, zero_sub, hnorm_eq, map_neg, map_neg, neg_neg]
    have hbase : ‖moorePenrose A hA ((moorePenrose A hA).adjoint ((B - A).adjoint y₂))‖ ≤
        ‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ * ‖y₂‖ := by
      calc
        ‖moorePenrose A hA ((moorePenrose A hA).adjoint ((B - A).adjoint y₂))‖
            ≤ ‖moorePenrose A hA‖ * ‖(moorePenrose A hA).adjoint ((B - A).adjoint y₂)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖moorePenrose A hA‖ *
              (‖(moorePenrose A hA).adjoint‖ * ‖(B - A).adjoint y₂‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖moorePenrose A hA‖ * (‖(moorePenrose A hA).adjoint‖ *
              (‖(B - A).adjoint‖ * ‖y₂‖)) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ * ‖y₂‖ := by
          rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
          ring
    have hdiv_le : ‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ * ‖y₂‖ ≤
        (‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y₂‖ := by
      have hnn : 0 ≤ ‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ * ‖y₂‖ := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
      exact mul_le_of_le_one_right hnn hδ_le_one
    exact (congrArg norm hid2).trans_le (hbase.trans hdiv_le)
  have hsum_norm : ‖y₁‖ + ‖y₂‖ ≤ Real.sqrt 2 * ‖y‖ := by
    have hsq : (‖y₁‖ + ‖y₂‖) ^ 2 ≤ (Real.sqrt 2 * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hy_pyth]
      nlinarith [sq_nonneg (‖y₁‖ - ‖y₂‖)]
    exact (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  calc
    ‖(moorePenrose B hB - moorePenrose A hA) y‖
        = ‖(moorePenrose B hB - moorePenrose A hA) y₁ +
            (moorePenrose B hB - moorePenrose A hA) y₂‖ := by
      rw [← map_add, hy_split]
    _ ≤ ‖(moorePenrose B hB - moorePenrose A hA) y₁‖ +
          ‖(moorePenrose B hB - moorePenrose A hA) y₂‖ := norm_add_le _ _
    _ ≤ (‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y₁‖ +
          (‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y₂‖ := add_le_add hpart1 hpart2
    _ = (‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ / δ) * (‖y₁‖ + ‖y₂‖) := by ring
    _ ≤ (‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ / δ) * (Real.sqrt 2 * ‖y‖) := by
      gcongr
    _ = (Real.sqrt 2 * ‖moorePenrose A hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y‖ := by ring

end WedinStewart

end Papers.arxiv_1008_1916
