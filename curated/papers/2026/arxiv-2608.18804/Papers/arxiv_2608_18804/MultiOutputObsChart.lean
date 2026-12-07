module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Haotian, Xinquan Shao, Liu Shuai,
   "Simple Verification and Implementation of Observer Error Dynamics Linearization: A Pascal's
   Triangle--Hessian Matrix Criterion", arXiv:2608.18804 (v1), https://arxiv.org/abs/2608.18804.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18804.MultiOutputLieBracketEquiv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Multi-Output Observability Coordinate Charts and Kronecker OCF Triangularity

Formalizes the local multi-output observability chart `Ψ(χ) = multiObsTransformMap ω v hv f h χ`,
its conjugation of general systems `(f, h)` into multi-output observer form, the pushforward of the
repaired recursive Lie-bracket frame `multiGeneralTauVec`, and the block anti-triangular
observability matrix and frame-pullback lemmas in Kronecker multi-output OCF.

## Main declarations

- `Papers.arxiv_2608_18804.exists_multiObsTransform_chart`: local smooth `OpenPartialHomeomorph`
  realizing `multiObsTransformMap ω v hv f h` under `HasFullMultiObservabilityRank`.
- `Papers.arxiv_2608_18804.multiObsTransform_conjugates_vectorField`: conjugation of `(f, h)`
  into `(multiObserverVectorField ω v hv p, multiOutputProj ω v hv)` on `Ψ`.
- `Papers.arxiv_2608_18804.multiObsTransform_pushforward_generalTauVec`: pushforward identity
  `DΨ(χ) τ_{i, k}(χ) = τ_{i, k}^{obs}(Ψ(χ))`.
- `Papers.arxiv_2608_18804.det_multiObsCodistributionMatrix_ocf_ne_zero`: nonvanishing of the
  Kronecker OCF observability codistribution determinant.
- `Papers.arxiv_2608_18804.multi_pullback_ocf_frame_eq_observerTauVec`: pullback of the
  Kronecker OCF coordinate basis to `multiObserverTauVec`.

## Source correspondence

- `FMCF_arXiv.tex` §4 (`mspan`, `(663)`) and Appendix C (`app3`, line 1128 repair).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix Topology

private lemma fderiv_multiObsTransformMap_eq_mulVec {ω v : ℕ} (hv : 0 < v)
    {U : Set (Fin (ω * v) → ℝ)} (hU : IsOpen U)
    {f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    {h : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    (hh : ∀ a, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h a) U)
    {χ : Fin (ω * v) → ℝ} (hχ : χ ∈ U) (w : Fin (ω * v) → ℝ) :
    fderiv ℝ (multiObsTransformMap ω v hv f h) χ w =
      multiObsCodistributionMatrix ω v hv f h χ *ᵥ w := by
  have hdiff : DifferentiableAt ℝ (multiObsTransformMap ω v hv f h) χ := by
    refine differentiableAt_pi.mpr fun r ↦ ?_
    have hfun : (fun x ↦ multiObsTransformMap ω v hv f h x r) =
        iterLieDeriv (r.val % v) f
          (h ⟨r.val / v, (Nat.div_lt_iff_lt_mul hv).mpr r.isLt⟩) :=
      funext fun x ↦ multiObsTransformMap_apply ω v hv f h x r
    rw [hfun]
    exact ((contDiffOn_iterLieDeriv hU hf (hh _) (r.val % v)).contDiffAt
      (hU.mem_nhds hχ)).differentiableAt (by simp)
  ext r
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) r
  have hcomp := (proj.hasFDerivAt.comp χ hdiff.hasFDerivAt).fderiv
  have hcoord : proj ∘ multiObsTransformMap ω v hv f h =
      iterLieDeriv (r.val % v) f
        (h ⟨r.val / v, (Nat.div_lt_iff_lt_mul hv).mpr r.isLt⟩) :=
    funext fun y ↦ multiObsTransformMap_apply ω v hv f h y r
  rw [hcoord] at hcomp
  have heval :
      fderiv ℝ (iterLieDeriv (r.val % v) f
        (h ⟨r.val / v, (Nat.div_lt_iff_lt_mul hv).mpr r.isLt⟩)) χ w =
      (fderiv ℝ (multiObsTransformMap ω v hv f h) χ w) r :=
    DFunLike.congr_fun hcomp w
  rw [← heval]
  have hw_sum : w = ∑ j : Fin (ω * v), w j • Pi.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  nth_rw 1 [hw_sum]
  rw [map_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← partialCoord_def, multiObsCodistributionMatrix_apply, mul_comm]

private noncomputable def nonsingMatrixCLM_multi {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdet : M.det ≠ 0) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  { toLinearEquiv :=
    { toFun := fun v ↦ M *ᵥ v
      map_add' := fun u v ↦ Matrix.mulVec_add M u v
      map_smul' := fun c v ↦ Matrix.mulVec_smul M c v
      invFun := fun w ↦ M⁻¹ *ᵥ w
      left_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
      right_inv := fun w ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec] }
    continuous_toFun := M.toLin'.toContinuousLinearMap.continuous
    continuous_invFun := M⁻¹.toLin'.toContinuousLinearMap.continuous }

/-- Under full multi-output observability rank on an open set `U`, `multiObsTransformMap ω v hv f h`
restricts around any `χ₀ ∈ U` to a smooth `OpenPartialHomeomorph` `Ψ` whose source lies in `U`. -/
theorem exists_multiObsTransform_chart {ω v : ℕ} (hv : 0 < v)
    {U : Set (Fin (ω * v) → ℝ)} (hU : IsOpen U)
    {f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    {h : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    (hh : ∀ a, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h a) U)
    (hObs : HasFullMultiObservabilityRank ω v hv f h U)
    {χ₀ : Fin (ω * v) → ℝ} (hχ₀ : χ₀ ∈ U) :
    ∃ Ψ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ),
      (Ψ : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)) = multiObsTransformMap ω v hv f h ∧
      χ₀ ∈ Ψ.source ∧
      Ψ.source ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ Ψ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ.symm Ψ.target := by
  have hΨ_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiObsTransformMap ω v hv f h) U := by
    refine contDiffOn_pi.mpr fun r ↦ ?_
    have hfun : (fun x ↦ multiObsTransformMap ω v hv f h x r) =
        iterLieDeriv (r.val % v) f
          (h ⟨r.val / v, (Nat.div_lt_iff_lt_mul hv).mpr r.isLt⟩) :=
      funext fun x ↦ multiObsTransformMap_apply ω v hv f h x r
    rw [hfun]
    exact contDiffOn_iterLieDeriv hU hf (hh _) (r.val % v)
  have hdet : (multiObsCodistributionMatrix ω v hv f h χ₀).det ≠ 0 :=
    (hasFullMultiObservabilityRank_def ω v hv f h U).mp hObs χ₀ hχ₀
  let e := nonsingMatrixCLM_multi (multiObsCodistributionMatrix ω v hv f h χ₀) hdet
  have he : (e : (Fin (ω * v) → ℝ) →L[ℝ] (Fin (ω * v) → ℝ)) =
      fderiv ℝ (multiObsTransformMap ω v hv f h) χ₀ := by
    ext w : 1
    exact (fderiv_multiObsTransformMap_eq_mulVec hv hU hf hh hχ₀ w).symm
  obtain ⟨Ψ, hΨ_eq, hχ₀_Ψ, hΨ_sub, hΨ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΨ_smooth hU hχ₀
      (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) he
  exact ⟨Ψ, hΨ_eq, hχ₀_Ψ, hΨ_sub, hΨ_eq ▸ hΨ_smooth.mono hΨ_sub, hΨ_symm⟩

/-- Conjugation of a general multi-output system `(f, h)` into multi-output observer form
`(multiObserverVectorField ω v hv p, multiOutputProj ω v hv)` on a chart `Ψ`, where
`p a x = iterLieDeriv v f (h a) (Ψ.symm x)`. -/
theorem multiObsTransform_conjugates_vectorField {ω v : ℕ} (hv : 0 < v)
    {f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)} {h : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    {Ψ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ)}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f Ψ.source)
    (hh : ∀ a, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h a) Ψ.source)
    (hΨ_eq : (Ψ : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)) = multiObsTransformMap ω v hv f h)
    (hΨ_symm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ.symm Ψ.target) :
    let p : Fin ω → (Fin (ω * v) → ℝ) → ℝ := fun a x ↦ iterLieDeriv v f (h a) (Ψ.symm x)
    (∀ a, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p a) Ψ.target) ∧
    (∀ χ ∈ Ψ.source, fderiv ℝ Ψ χ (f χ) = multiObserverVectorField ω v hv p (Ψ χ)) ∧
    (∀ χ ∈ Ψ.source, ∀ a : Fin ω, h a χ = multiOutputProj ω v hv (Ψ χ) a) := by
  intro p
  refine ⟨fun a ↦ (contDiffOn_iterLieDeriv Ψ.open_source hf (hh a) v).comp hΨ_symm
    (fun _ hx ↦ Ψ.map_target hx), ?_, ?_⟩
  · intro χ hχ
    have hdiff : DifferentiableAt ℝ (multiObsTransformMap ω v hv f h) χ := by
      refine differentiableAt_pi.mpr fun r ↦ ?_
      have hfun : (fun x ↦ multiObsTransformMap ω v hv f h x r) =
          iterLieDeriv (r.val % v) f
            (h ⟨r.val / v, (Nat.div_lt_iff_lt_mul hv).mpr r.isLt⟩) :=
        funext fun x ↦ multiObsTransformMap_apply ω v hv f h x r
      rw [hfun]
      exact ((contDiffOn_iterLieDeriv Ψ.open_source hf (hh _) (r.val % v)).contDiffAt
        (Ψ.open_source.mem_nhds hχ)).differentiableAt (by simp)
    rw [hΨ_eq]
    ext r
    let a : Fin ω := ⟨r.val / v, (Nat.div_lt_iff_lt_mul hv).mpr r.isLt⟩
    let ℓ := r.val % v
    let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) r
    have hcomp := (proj.hasFDerivAt.comp χ hdiff.hasFDerivAt).fderiv
    have hcoord : proj ∘ multiObsTransformMap ω v hv f h = iterLieDeriv ℓ f (h a) :=
      funext fun y ↦ multiObsTransformMap_apply ω v hv f h y r
    rw [hcoord] at hcomp
    have heval : fderiv ℝ (iterLieDeriv ℓ f (h a)) χ (f χ) =
        (fderiv ℝ (multiObsTransformMap ω v hv f h) χ (f χ)) r :=
      DFunLike.congr_fun hcomp (f χ)
    rw [← heval]
    by_cases hr : r.val % v + 1 < v
    · rw [multiObserverVectorField_apply_lt hv p (multiObsTransformMap ω v hv f h χ) r hr,
        multiObsTransformMap_apply]
      have hr1_div : (r.val + 1) / v = a.val := by
        have hdm := Nat.div_add_mod r.val v
        have h1 : r.val + 1 = v * a.val + (ℓ + 1) := by dsimp [a, ℓ]; omega
        rw [h1, block_div_eq hv hr]
      have hr1_mod : (r.val + 1) % v = ℓ + 1 := by
        have hdm := Nat.div_add_mod r.val v
        have h1 : r.val + 1 = v * a.val + (ℓ + 1) := by dsimp [a, ℓ]; omega
        rw [h1, block_mod_eq a.val hr]
      have ha_eq : (⟨(r.val + 1) / v,
          (Nat.div_lt_iff_lt_mul hv).mpr (by
            have hdm := Nat.div_add_mod r.val v
            have ha' : r.val / v < ω := (Nat.div_lt_iff_lt_mul hv).mpr r.isLt
            calc r.val + 1 = v * (r.val / v) + (r.val % v + 1) := by omega
              _ < v * (r.val / v) + v := by omega
              _ = v * (r.val / v + 1) := by ring
              _ ≤ v * ω := Nat.mul_le_mul_left v ha'
              _ = ω * v := Nat.mul_comm v ω)⟩ : Fin ω) = a := Fin.ext hr1_div
      rw [ha_eq, hr1_mod, iterLieDeriv_succ, lieDeriv_def]
    · have hmod : r.val % v = v - 1 := by have := Nat.mod_lt r.val hv; omega
      have hr_eq : r = ⟨v * a.val + (v - 1),
          block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
        ext; have hdm := Nat.div_add_mod r.val v; dsimp [a]; omega
      rw [hr_eq, multiObserverVectorField_apply_last hv p (multiObsTransformMap ω v hv f h χ) a]
      dsimp [p]
      have hleft : Ψ.symm (multiObsTransformMap ω v hv f h χ) = χ := by
        rw [← hΨ_eq]; exact Ψ.left_inv hχ
      rw [hleft, ← lieDeriv_def, ← iterLieDeriv_succ]
      have hsucc : ℓ + 1 = v := by dsimp [ℓ]; omega
      rw [hsucc]
  · intro χ _ a
    rw [hΨ_eq, multiOutputProj_apply, multiObsTransformMap_apply]
    have hdiv : (⟨(v * a.val) / v,
        (Nat.div_lt_iff_lt_mul hv).mpr (block_start_lt hv a.isLt)⟩ : Fin ω) = a :=
      Fin.ext (Nat.mul_div_cancel_left a.val hv)
    have hmod : (v * a.val) % v = 0 := Nat.mul_mod_right v a.val
    rw [hdiv, hmod, iterLieDeriv_zero]

/-- Pushforward of the repaired recursive Lie-bracket vector fields `multiGeneralTauVec` under a
local observability chart `Ψ` to `multiObserverTauVec`. -/
theorem multiObsTransform_pushforward_generalTauVec {ω v : ℕ} (hv : 0 < v)
    {U : Set (Fin (ω * v) → ℝ)} (hU : IsOpen U)
    {f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    {h : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    (hh : ∀ a, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h a) U)
    (hObs : HasFullMultiObservabilityRank ω v hv f h U)
    {Ψ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ)}
    (hΨ_eq : (Ψ : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)) = multiObsTransformMap ω v hv f h)
    (hΨ_src : Ψ.source ⊆ U)
    (hΨ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ Ψ.source)
    (hΨ_symm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ.symm Ψ.target) :
    let p : Fin ω → (Fin (ω * v) → ℝ) → ℝ := fun a x ↦ iterLieDeriv v f (h a) (Ψ.symm x)
    ∀ (i : Fin ω) (k : ℕ) (χ : Fin (ω * v) → ℝ), χ ∈ Ψ.source →
      fderiv ℝ Ψ χ (multiGeneralTauVec ω v hv f h i k χ) =
        multiObserverTauVec ω v hv p i k (Ψ χ) := by
  intro p
  have hconj := multiObsTransform_conjugates_vectorField hv (hf.mono hΨ_src)
    (fun a ↦ (hh a).mono hΨ_src) hΨ_eq hΨ_symm
  have hp_smooth : ∀ a, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p a) Ψ.target := hconj.1
  have hfp_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (multiObserverVectorField ω v hv p) Ψ.target :=
    contDiffOn_multiObserverVectorField hv hp_smooth
  have hobs_tau_smooth : ∀ (i : Fin ω) (k : ℕ),
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiObserverTauVec ω v hv p i k) Ψ.target :=
    fun i k ↦ contDiffOn_multiObserverTauVec hv Ψ.open_target hp_smooth i k
  intro i k; induction k with
  | zero =>
    intro χ hχ
    rw [multiGeneralTauVec_zero, multiObserverTauVec_zero, hΨ_eq,
      fderiv_multiObsTransformMap_eq_mulVec hv hU hf hh (hΨ_src hχ)]
    have hdet : (multiObsCodistributionMatrix ω v hv f h χ).det ≠ 0 :=
      (hasFullMultiObservabilityRank_def ω v hv f h U).mp hObs χ (hΨ_src hχ)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  | succ k ih =>
    intro χ hχ
    rw [multiGeneralTauVec_succ, multiObserverTauVec_succ]
    exact fderiv_lieBracket_of_pushforward hΨ hΨ_symm hχ
      ((hobs_tau_smooth i k).contDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source hχ)))
      (hfp_smooth.contDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source hχ)))
      ih hconj.2.1

private lemma contDiff_multiOcfDot {ω v : ℕ} (a : Fin ω) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : Fin (ω * v) → ℝ ↦ (multiOcfMatrixC ω v *ᵥ w) a) := by
  have hsum : (fun w : Fin (ω * v) → ℝ ↦ (multiOcfMatrixC ω v *ᵥ w) a) =
      fun w ↦ ∑ j : Fin (ω * v), multiOcfMatrixC ω v a j *
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) j) w := rfl
  rw [hsum]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) j).contDiff

private lemma partialCoord_mul_obs {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁)
    (hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂)
    (j : Fin n) (z : Fin n → ℝ) :
    partialCoord j (fun w ↦ g₁ w * g₂ w) z =
      partialCoord j g₁ z * g₂ z + g₁ z * partialCoord j g₂ z := by
  rw [partialCoord_def, partialCoord_def, partialCoord_def]
  have hd1 := ((hg₁.contDiffAt.differentiableAt (by simp)).hasFDerivAt (x := z))
  have hd2 := ((hg₂.contDiffAt.differentiableAt (by simp)).hasFDerivAt (x := z))
  have hd := hd1.mul hd2
  change HasFDerivAt (fun w ↦ g₁ w * g₂ w) _ z at hd
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Block anti-triangular structure of the iterated Lie derivatives `L_f^r (C z)_a` (`r < v`) in
Kronecker multi-output OCF `(I_ω ⊗ A_0, I_ω ⊗ C_0)`. -/
theorem multi_ocf_iterLieDeriv_triangular {ω v : ℕ} (hv : 0 < v)
    {α : (Fin ω → ℝ) → (Fin (ω * v) → ℝ)}
    (hα : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α)
    (a : Fin ω) (r : ℕ) (hr : r < v) (z : Fin (ω * v) → ℝ) :
    (∀ b : Fin ω,
      partialCoord ⟨v * b.val + (v - 1 - r), block_offset_lt b.isLt (by omega)⟩
        (iterLieDeriv r (multiOcfVectorField ω v α)
          (fun w ↦ (multiOcfMatrixC ω v *ᵥ w) a)) z =
        if b = a then 1 else 0) ∧
    (∀ (b : Fin ω) (ℓ : Fin v), ℓ.val < v - 1 - r →
      partialCoord ⟨v * b.val + ℓ.val, block_offset_lt b.isLt ℓ.isLt⟩
        (iterLieDeriv r (multiOcfVectorField ω v α)
          (fun w ↦ (multiOcfMatrixC ω v *ᵥ w) a)) z = 0) := by
  induction r generalizing z with
  | zero =>
    have hfun : (fun w : Fin (ω * v) → ℝ ↦ (multiOcfMatrixC ω v *ᵥ w) a) =
        fun w ↦ w ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
      ext w
      let last_a : Fin (ω * v) :=
        ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single last_a]
      · rw [multiOcfMatrixC_apply]
        have hdiv : last_a.val / v = a.val := block_div_eq hv (Nat.sub_lt hv Nat.one_pos)
        have hmod : last_a.val % v = v - 1 := block_mod_eq a.val (Nat.sub_lt hv Nat.one_pos)
        have hcond : last_a.val / v = a.val ∧ last_a.val % v + 1 = v := ⟨hdiv, by omega⟩
        simp only [hcond, and_self, ↓reduceIte, one_mul]; rfl
      · intro j _ hne
        rw [multiOcfMatrixC_apply, ite_eq_right_iff.mpr, zero_mul]
        rintro ⟨hdiv, hmod⟩; exfalso
        apply hne; ext
        have hdm := Nat.div_add_mod j.val v
        dsimp [last_a]; rw [← hdm, hdiv]; omega
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [iterLieDeriv_zero, hfun]
    refine ⟨fun b ↦ ?_, fun b ℓ hℓ ↦ ?_⟩
    · rw [partialCoord_coordProj]
      by_cases hba : b = a
      · have heq : (⟨v * b.val + (v - 1 - 0), block_offset_lt b.isLt (by omega)⟩ :
            Fin (ω * v)) =
            ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
          ext; dsimp; rw [hba]
        rw [heq]; simp [hba]
      · have hne : (⟨v * b.val + (v - 1 - 0), block_offset_lt b.isLt (by omega)⟩ :
            Fin (ω * v)) ≠
            ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
          intro h; apply hba; ext
          have h1 := congrArg (· / v) (congrArg Fin.val h)
          dsimp at h1
          rwa [block_div_eq hv (by omega),
            block_div_eq hv (Nat.sub_lt hv Nat.one_pos)] at h1
        simp only [hba, hne, ↓reduceIte]
    · rw [partialCoord_coordProj]
      have hne : (⟨v * b.val + ℓ.val, block_offset_lt b.isLt ℓ.isLt⟩ : Fin (ω * v)) ≠
          ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
        intro h
        have h1 := congrArg (· % v) (congrArg Fin.val h)
        dsimp at h1
        rw [block_mod_eq b.val ℓ.isLt, block_mod_eq a.val (Nat.sub_lt hv Nat.one_pos)] at h1
        omega
      simp only [hne, ↓reduceIte]
  | succ r ih =>
    have hr' : r < v := by omega
    let g := iterLieDeriv r (multiOcfVectorField ω v α)
      (fun w ↦ (multiOcfMatrixC ω v *ᵥ w) a)
    have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
      contDiff_iterLieDeriv (contDiff_multiOcfVectorField hα) (contDiff_multiOcfDot a) r
    have hnext_eq :
        iterLieDeriv (r + 1) (multiOcfVectorField ω v α)
          (fun w ↦ (multiOcfMatrixC ω v *ᵥ w) a) =
        fun w ↦ ∑ m : Fin (ω * v),
          multiOcfVectorField ω v α w m * partialCoord m g w := by
      ext w
      rw [iterLieDeriv_succ, lieDeriv_def]
      have hf_sum : multiOcfVectorField ω v α w =
          ∑ m : Fin (ω * v), multiOcfVectorField ω v α w m • Pi.single m (1 : ℝ) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      nth_rw 1 [hf_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← partialCoord_def]
    have hocf_coord : ∀ (m : Fin (ω * v)) (w : Fin (ω * v) → ℝ),
        multiOcfVectorField ω v α w m =
          (if hm : 0 < m.val % v then w ⟨m.val - 1, by omega⟩ else 0) +
            α (multiOcfMatrixC ω v *ᵥ w) m := by
      intro m w
      rw [multiOcfVectorField_def, Pi.add_apply]
      congr 1
      let c : Fin ω := ⟨m.val / v, (Nat.div_lt_iff_lt_mul hv).mpr m.isLt⟩
      let s := m.val % v
      rw [Matrix.mulVec, dotProduct]
      by_cases hm : 0 < s
      · have hs_lt : s < v := Nat.mod_lt _ hv
        let m1 : Fin (ω * v) := ⟨v * c.val + (s - 1), block_offset_lt c.isLt (by omega)⟩
        have hm1_eq : m1 = ⟨m.val - 1, by omega⟩ := by
          ext; have hdm := Nat.div_add_mod m.val v; dsimp [m1, c, s]; omega
        rw [dite_eq_left hm, Finset.sum_eq_single m1]
        · rw [multiOcfMatrixA_apply]
          have hdiv : m.val / v = m1.val / v := by
            dsimp [m1, c]; rw [block_div_eq hv (by omega)]
          have hmod : m.val % v = m1.val % v + 1 := by
            dsimp [m1, s]; rw [block_mod_eq c.val (by omega)]; omega
          have hcond : m.val / v = m1.val / v ∧ m.val % v = m1.val % v + 1 := ⟨hdiv, hmod⟩
          simp only [hcond, and_self, ↓reduceIte, one_mul, hm1_eq]
        · intro j _ hne
          rw [multiOcfMatrixA_apply, ite_eq_right_iff.mpr, zero_mul]
          rintro ⟨hdiv, hmod⟩; exfalso
          apply hne; ext
          have hdm1 := Nat.div_add_mod m.val v
          have hdm2 := Nat.div_add_mod j.val v
          dsimp [m1, c, s]; rw [← hdm2, ← hdiv]; omega
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dite_eq_right hm, Finset.sum_eq_zero]
        intro j _
        rw [multiOcfMatrixA_apply, ite_eq_right_iff.mpr, zero_mul]
        rintro ⟨_, hmod⟩
        dsimp [s] at hm; omega
    have hcoeff_const : ∀ (m : Fin (ω * v)) (b : Fin ω) (ℓ : ℕ) (hℓ : ℓ ≤ v - 1 - (r + 1)),
        partialCoord ⟨v * b.val + ℓ, block_offset_lt b.isLt (by omega)⟩
          (fun w ↦ multiOcfVectorField ω v α w m) z =
          if m.val / v = b.val ∧ m.val % v = ℓ + 1 then 1 else 0 := by
      intro m b ℓ hℓ
      let j : Fin (ω * v) := ⟨v * b.val + ℓ, block_offset_lt b.isLt (by omega)⟩
      have hj_mod : j.val % v = ℓ := block_mod_eq b.val (by omega)
      have hj_div : j.val / v = b.val := block_div_eq hv (by omega)
      have hfun : (fun w ↦ multiOcfVectorField ω v α w m) =
          fun w ↦ (if hm : 0 < m.val % v then w ⟨m.val - 1, by omega⟩ else 0) +
            α (multiOcfMatrixC ω v *ᵥ w) m :=
        funext fun w ↦ hocf_coord m w
      have hC_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun w : Fin (ω * v) → ℝ ↦ multiOcfMatrixC ω v *ᵥ w) :=
        contDiff_pi.mpr contDiff_multiOcfDot
      have hα_comp_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun w : Fin (ω * v) → ℝ ↦ α (multiOcfMatrixC ω v *ᵥ w) m) :=
        (contDiff_pi.mp hα m).comp hC_smooth
      have hα_deriv0 : partialCoord j
          (fun w : Fin (ω * v) → ℝ ↦ α (multiOcfMatrixC ω v *ᵥ w) m) z = 0 := by
        have hline : (fun t : ℝ ↦
            multiOcfMatrixC ω v *ᵥ (z + t • Pi.single j (1 : ℝ))) =
            fun _ ↦ multiOcfMatrixC ω v *ᵥ z := by
          funext t
          rw [Matrix.mulVec_add, Matrix.mulVec_smul]
          have hCj : multiOcfMatrixC ω v *ᵥ Pi.single j (1 : ℝ) = 0 := by
            ext u
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
            · have hC_ij : multiOcfMatrixC ω v u j = 0 := by
                rw [multiOcfMatrixC_apply]
                exact ite_eq_right_iff.mpr fun ⟨_, hmod⟩ ↦ by exfalso; rw [hj_mod] at hmod; omega
              rw [hC_ij, zero_mul, Pi.zero_apply]
            · intro q _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hCj, smul_zero, add_zero]
        have hd : HasDerivAt
            (fun t : ℝ ↦ α (multiOcfMatrixC ω v *ᵥ (z + t • Pi.single j (1 : ℝ))) m)
            (partialCoord j (fun w ↦ α (multiOcfMatrixC ω v *ᵥ w) m) z) 0 := by
          have hl : HasDerivAt (fun t : ℝ ↦ z + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add z
          have h0 := ((hα_comp_smooth.contDiffAt.differentiableAt
            (by simp)).hasFDerivAt).comp_hasDerivAt 0 hl
          change HasDerivAt (fun t : ℝ ↦
            α (multiOcfMatrixC ω v *ᵥ (z + t • Pi.single j (1 : ℝ))) m) _ 0 at h0
          simpa [partialCoord_def] using h0
        have hline' : (fun t : ℝ ↦ α (multiOcfMatrixC ω v *ᵥ (z + t • Pi.single j (1 : ℝ))) m) =
            fun _ ↦ α (multiOcfMatrixC ω v *ᵥ z) m :=
          funext fun t ↦ by rw [congrFun hline t]
        exact hd.unique (by rw [hline']; exact hasDerivAt_const 0 _)
      rw [hfun]
      by_cases hm_pos : 0 < m.val % v
      · have hfun2 : (fun w : Fin (ω * v) → ℝ ↦
            (if hm : 0 < m.val % v then w ⟨m.val - 1, by omega⟩ else 0) +
              α (multiOcfMatrixC ω v *ᵥ w) m) =
            (fun w ↦ w ⟨m.val - 1, by omega⟩) +
              (fun w ↦ α (multiOcfMatrixC ω v *ᵥ w) m) :=
          funext fun w ↦ by rw [dite_eq_left hm_pos]; rfl
        have hadd := partialCoord_add
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ)
            ⟨m.val - 1, by omega⟩).contDiff
          hα_comp_smooth j z
        change partialCoord j
          ((fun w : Fin (ω * v) → ℝ ↦ w ⟨m.val - 1, by omega⟩) +
            (fun w : Fin (ω * v) → ℝ ↦ α (multiOcfMatrixC ω v *ᵥ w) m)) z = _ at hadd
        have hproj_val : partialCoord j
            (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ)
              ⟨m.val - 1, by omega⟩)) z =
            if j = ⟨m.val - 1, by omega⟩ then 1 else 0 :=
          partialCoord_coordProj j ⟨m.val - 1, by omega⟩ z
        rw [hfun2, hadd, hα_deriv0, add_zero, hproj_val]
        by_cases hcond : m.val / v = b.val ∧ m.val % v = ℓ + 1
        · have hjeq : j = ⟨m.val - 1, by omega⟩ := by
            ext; have hdm := Nat.div_add_mod m.val v; dsimp [j]; rw [← hdm, hcond.1, hcond.2]; omega
          rw [hjeq]; simp [hcond]
        · have hjne : j ≠ ⟨m.val - 1, by omega⟩ := by
            intro h; apply hcond
            have hval := congrArg Fin.val h
            dsimp [j] at hval
            have hdm := Nat.div_add_mod m.val v
            have hdiv_m1 : (m.val - 1) / v = m.val / v := by
              have hc : m.val - 1 = v * (m.val / v) + (m.val % v - 1) := by omega
              rw [hc, block_div_eq hv (by have := Nat.mod_lt m.val hv; omega)]
            have hmod_m1 : (m.val - 1) % v = m.val % v - 1 := by
              have hc : m.val - 1 = v * (m.val / v) + (m.val % v - 1) := by omega
              rw [hc, block_mod_eq (m.val / v) (by have := Nat.mod_lt m.val hv; omega)]
            have hv1 := congrArg (· / v) hval
            have hv2 := congrArg (· % v) hval
            rw [hj_div, hdiv_m1] at hv1
            rw [hj_mod, hmod_m1] at hv2
            exact ⟨hv1.symm, by omega⟩
          simp [hcond, hjne]
      · have hfun2 : (fun w : Fin (ω * v) → ℝ ↦
            (if hm : 0 < m.val % v then w ⟨m.val - 1, by omega⟩ else 0) +
              α (multiOcfMatrixC ω v *ᵥ w) m) =
            fun w ↦ α (multiOcfMatrixC ω v *ᵥ w) m :=
          funext fun w ↦ by rw [dite_eq_right hm_pos, zero_add]
        rw [hfun2, hα_deriv0]
        have hnot : ¬ (m.val / v = b.val ∧ m.val % v = ℓ + 1) := by omega
        simp only [hnot, ↓reduceIte]
    have hderiv_j : ∀ (b : Fin ω) (ℓ : ℕ) (hℓ : ℓ ≤ v - 1 - (r + 1)),
        partialCoord ⟨v * b.val + ℓ, block_offset_lt b.isLt (by omega)⟩
          (iterLieDeriv (r + 1) (multiOcfVectorField ω v α)
            (fun w ↦ (multiOcfMatrixC ω v *ᵥ w) a)) z =
          if b = a ∧ ℓ = v - 1 - (r + 1) then 1 else 0 := by
      intro b ℓ hℓ
      let j : Fin (ω * v) := ⟨v * b.val + ℓ, block_offset_lt b.isLt (by omega)⟩
      let m₀ : Fin (ω * v) := ⟨v * a.val + (v - 1 - r), block_offset_lt a.isLt (by omega)⟩
      have hj_lt_ih : ℓ < v - 1 - r := by omega
      have hgj_zero : partialCoord j g = fun _ ↦ 0 := funext fun w ↦
        (ih hr' w).2 b ⟨ℓ, by omega⟩ (by dsimp; exact hj_lt_ih)
      rw [hnext_eq, partialCoord_finset_sum Finset.univ fun m _ ↦
        ((contDiff_pi.mp (contDiff_multiOcfVectorField hα) m).mul
          (contDiff_partialCoord hg_smooth m))]
      have hterm_all : ∀ m : Fin (ω * v),
          partialCoord j (fun w ↦ multiOcfVectorField ω v α w m * partialCoord m g w) z =
            if m = m₀ then (if b = a ∧ ℓ = v - 1 - (r + 1) then 1 else 0) else 0 := by
        intro m
        let c : Fin ω := ⟨m.val / v, (Nat.div_lt_iff_lt_mul hv).mpr m.isLt⟩
        let s := m.val % v
        have hm_eq : m = ⟨v * c.val + s, block_offset_lt c.isLt (Nat.mod_lt _ hv)⟩ := by
          ext; exact (Nat.div_add_mod m.val v).symm
        by_cases hs_lt : s < v - 1 - r
        · have hev0 : partialCoord m g = fun _ ↦ 0 := funext fun w ↦ by
            rw [hm_eq]
            exact (ih hr' w).2 c ⟨s, Nat.mod_lt _ hv⟩ (by dsimp; exact hs_lt)
          have hprod0 : (fun w ↦ multiOcfVectorField ω v α w m * partialCoord m g w) =
              fun _ ↦ 0 := by ext w; rw [hev0]; simp
          rw [hprod0, partialCoord_def, fderiv_const_apply]
          have hne : m ≠ m₀ := by
            intro h; have h1 := congrArg (· % v) (congrArg Fin.val h)
            dsimp [m₀, s] at h1; rw [block_mod_eq a.val (by omega)] at h1; omega
          simp only [hne, zero_apply, ↓reduceIte]
        · have hterm_smooth1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
              (fun w ↦ multiOcfVectorField ω v α w m) :=
            contDiff_pi.mp (contDiff_multiOcfVectorField hα) m
          have hterm_smooth2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialCoord m g) :=
            contDiff_partialCoord hg_smooth m
          have hpg0 : partialCoord j (partialCoord m g) z = 0 := by
            rw [← secondPartialCoord_def, partialCoord_comm hg_smooth j m z,
              secondPartialCoord_def, partialCoord_def, hgj_zero, fderiv_const_apply]
            simp
          rw [partialCoord_mul_obs hterm_smooth1 hterm_smooth2, hpg0, mul_zero, add_zero,
            hcoeff_const m b ℓ hℓ]
          by_cases hm₀ : m = m₀
          · subst hm₀
            have hdiag : partialCoord m₀ g z = 1 := by simpa using (ih hr' z).1 a
            have hdiv_m0 : m₀.val / v = a.val := block_div_eq hv (by omega)
            have hmod_m0 : m₀.val % v = v - 1 - r := block_mod_eq a.val (by omega)
            rw [hdiag, mul_one, hdiv_m0, hmod_m0]
            simp only [↓reduceIte]
            by_cases hcond : a.val = b.val ∧ v - 1 - r = ℓ + 1
            · have hcond' : b = a ∧ ℓ = v - 1 - (r + 1) := ⟨Fin.ext hcond.1.symm, by omega⟩
              simp [hcond, hcond']
            · have hcond' : ¬ (b = a ∧ ℓ = v - 1 - (r + 1)) := by
                rintro ⟨rfl, rfl⟩; apply hcond; exact ⟨rfl, by omega⟩
              simp [hcond, hcond']
          · simp only [hm₀, ↓reduceIte]
            by_cases hs_eq : s = v - 1 - r
            · have hca : c ≠ a := by
                intro hca; apply hm₀; ext
                have hdm := Nat.div_add_mod m.val v
                have hca_val : m.val / v = a.val := congrArg Fin.val hca
                dsimp [m₀, s] at hs_eq ⊢; rw [← hdm, hca_val, hs_eq]
              have hgm0 : partialCoord m g z = 0 := by
                have hdiag := (ih hr' z).1 c
                have hidx : (⟨v * c.val + (v - 1 - r), block_offset_lt c.isLt (by omega)⟩ :
                    Fin (ω * v)) = m := by
                  ext; have hdm := Nat.div_add_mod m.val v; dsimp [c, s] at hs_eq ⊢; omega
                rw [hidx] at hdiag
                rw [hdiag]; simp [hca]
              rw [hgm0, mul_zero]
            · have hs_gt : v - 1 - r < s := by omega
              have hnot : ¬ (m.val / v = b.val ∧ m.val % v = ℓ + 1) := by
                rintro ⟨_, hm1⟩; dsimp [s] at hs_gt; omega
              simp [hnot]
      rw [Finset.sum_congr rfl fun m _ ↦ hterm_all m]; simp
    refine ⟨fun b ↦ ?_, fun b ℓ hℓ ↦ ?_⟩
    · have h1 := hderiv_j b (v - 1 - (r + 1)) le_rfl
      simp only [and_true] at h1
      exact h1
    · have h1 := hderiv_j b ℓ.val (by omega)
      have hne : ℓ.val ≠ v - 1 - (r + 1) := by omega
      simp only [hne, and_false, ↓reduceIte] at h1
      exact h1

/-- Invertibility of the Kronecker OCF observability codistribution matrix at every point. -/
theorem det_multiObsCodistributionMatrix_ocf_ne_zero {ω v : ℕ} (hv : 0 < v)
    {α : (Fin ω → ℝ) → (Fin (ω * v) → ℝ)}
    (hα : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α) (z : Fin (ω * v) → ℝ) :
    (multiObsCodistributionMatrix ω v hv (multiOcfVectorField ω v α)
      (fun a w ↦ (multiOcfMatrixC ω v *ᵥ w) a) z).det ≠ 0 := by
  intro hdet
  obtain ⟨u, hu_ne, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hzero : ∀ (d : ℕ) (b : Fin ω) (ℓ : Fin v), v - 1 - d ≤ ℓ.val →
      u ⟨v * b.val + ℓ.val, block_offset_lt b.isLt ℓ.isLt⟩ = 0 := by
    intro d; induction d with
    | zero =>
      intro b ℓ hℓ
      have hℓ_eq : ℓ = ⟨v - 1, Nat.sub_lt hv Nat.one_pos⟩ := by ext; dsimp; have := ℓ.isLt; omega
      let row0 : Fin (ω * v) := ⟨v * b.val + 0, block_offset_lt b.isLt hv⟩
      have heval := congrFun hu row0
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply,
        Finset.sum_eq_single ⟨v * b.val + ℓ.val, block_offset_lt b.isLt ℓ.isLt⟩] at heval
      · rw [multiObsCodistributionMatrix_apply] at heval
        have hdiv : (⟨row0.val / v, (Nat.div_lt_iff_lt_mul hv).mpr row0.isLt⟩ : Fin ω) = b :=
          Fin.ext (Nat.mul_div_cancel_left b.val hv)
        have hmod : row0.val % v = 0 := Nat.mul_mod_right v b.val
        rw [hdiv, hmod] at heval
        have hdiag := (multi_ocf_iterLieDeriv_triangular hv hα b 0 hv z).1 b
        have hidx : (⟨v * b.val + (v - 1 - 0), block_offset_lt b.isLt (by omega)⟩ :
            Fin (ω * v)) = ⟨v * b.val + ℓ.val, block_offset_lt b.isLt ℓ.isLt⟩ := by
          ext; dsimp; rw [hℓ_eq]
        rw [hidx] at hdiag
        simp only [↓reduceIte] at hdiag
        rw [hdiag, one_mul] at heval
        exact heval
      · intro j _ hj_ne
        let c : Fin ω := ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩
        let s : Fin v := ⟨j.val % v, Nat.mod_lt _ hv⟩
        have hj_eq : j = ⟨v * c.val + s.val, block_offset_lt c.isLt s.isLt⟩ := by
          ext; exact (Nat.div_add_mod j.val v).symm
        rw [multiObsCodistributionMatrix_apply]
        have hdiv : (⟨row0.val / v, (Nat.div_lt_iff_lt_mul hv).mpr row0.isLt⟩ : Fin ω) = b :=
          Fin.ext (Nat.mul_div_cancel_left b.val hv)
        have hmod : row0.val % v = 0 := Nat.mul_mod_right v b.val
        rw [hdiv, hmod, hj_eq]
        by_cases hs_last : s.val = v - 1
        · have hcb : c ≠ b := by
            intro hcb; apply hj_ne; rw [hj_eq]; ext; dsimp; rw [hcb, hs_last, hℓ_eq]
          have htri := (multi_ocf_iterLieDeriv_triangular hv hα b 0 hv z).1 c
          have hidx : (⟨v * c.val + (v - 1 - 0), block_offset_lt c.isLt (by omega)⟩ :
              Fin (ω * v)) = ⟨v * c.val + s.val, block_offset_lt c.isLt s.isLt⟩ := by
            ext; dsimp; omega
          rw [hidx] at htri
          simp only [hcb, ↓reduceIte] at htri
          rw [htri, zero_mul]
        · have hs_lt : s.val < v - 1 - 0 := by have := s.isLt; omega
          have htri := (multi_ocf_iterLieDeriv_triangular hv hα b 0 hv z).2 c s hs_lt
          rw [htri, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | succ d ih =>
      intro b ℓ hℓ
      by_cases hℓ_prev : v - 1 - d ≤ ℓ.val
      · exact ih b ℓ hℓ_prev
      · have hℓ_eq : ℓ.val = v - 1 - (d + 1) := by omega
        let r := v - 1 - ℓ.val
        have hr_lt : r < v := by omega
        let rowR : Fin (ω * v) := ⟨v * b.val + r, block_offset_lt b.isLt hr_lt⟩
        have heval := congrFun hu rowR
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply,
          Finset.sum_eq_single ⟨v * b.val + ℓ.val, block_offset_lt b.isLt ℓ.isLt⟩] at heval
        · rw [multiObsCodistributionMatrix_apply] at heval
          have hdiv : (⟨rowR.val / v, (Nat.div_lt_iff_lt_mul hv).mpr rowR.isLt⟩ : Fin ω) = b :=
            Fin.ext (block_div_eq hv hr_lt)
          have hmod : rowR.val % v = r := block_mod_eq b.val hr_lt
          rw [hdiv, hmod] at heval
          have hdiag := (multi_ocf_iterLieDeriv_triangular hv hα b r hr_lt z).1 b
          have hidx : (⟨v * b.val + (v - 1 - r), block_offset_lt b.isLt (by omega)⟩ :
              Fin (ω * v)) = ⟨v * b.val + ℓ.val, block_offset_lt b.isLt ℓ.isLt⟩ := by
            ext; dsimp [r]; omega
          rw [hidx] at hdiag
          simp only [↓reduceIte] at hdiag
          rw [hdiag, one_mul] at heval
          exact heval
        · intro j _ hj_ne
          let c : Fin ω := ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩
          let s : Fin v := ⟨j.val % v, Nat.mod_lt _ hv⟩
          have hj_eq : j = ⟨v * c.val + s.val, block_offset_lt c.isLt s.isLt⟩ := by
            ext; exact (Nat.div_add_mod j.val v).symm
          by_cases hs_gt : ℓ.val < s.val
          · have hs_ge : v - 1 - d ≤ s.val := by omega
            rw [hj_eq, ih c s hs_ge, mul_zero]
          · rw [multiObsCodistributionMatrix_apply]
            have hdiv : (⟨rowR.val / v, (Nat.div_lt_iff_lt_mul hv).mpr rowR.isLt⟩ : Fin ω) =
                b := Fin.ext (block_div_eq hv hr_lt)
            have hmod : rowR.val % v = r := block_mod_eq b.val hr_lt
            rw [hdiv, hmod, hj_eq]
            by_cases hs_eq : s.val = ℓ.val
            · have hcb : c ≠ b := by
                intro hcb; apply hj_ne; rw [hj_eq]; ext; dsimp; rw [hcb, hs_eq]
              have htri := (multi_ocf_iterLieDeriv_triangular hv hα b r hr_lt z).1 c
              have hidx : (⟨v * c.val + (v - 1 - r), block_offset_lt c.isLt (by omega)⟩ :
                  Fin (ω * v)) = ⟨v * c.val + s.val, block_offset_lt c.isLt s.isLt⟩ := by
                ext; dsimp [r]; omega
              rw [hidx] at htri
              simp only [hcb, ↓reduceIte] at htri
              rw [htri, zero_mul]
            · have hs_lt : s.val < v - 1 - r := by dsimp [r]; omega
              have htri := (multi_ocf_iterLieDeriv_triangular hv hα b r hr_lt z).2 c s hs_lt
              rw [htri, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
  apply hu_ne; ext q
  let b : Fin ω := ⟨q.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q.isLt⟩
  let ℓ : Fin v := ⟨q.val % v, Nat.mod_lt _ hv⟩
  have hq_eq : q = ⟨v * b.val + ℓ.val, block_offset_lt b.isLt ℓ.isLt⟩ := by
    ext; exact (Nat.div_add_mod q.val v).symm
  rw [hq_eq]
  exact hzero v b ℓ (by omega)

/-- Under any local diffeomorphism `Θ` conjugating `(multiObserverVectorField ω v hv p,
multiOutputProj ω v hv)` into Kronecker multi-output OCF, pulling back the coordinate vector
fields `∂/∂z_{v i + k}` recovers `multiObserverTauVec ω v hv p i k`. -/
theorem multi_pullback_ocf_frame_eq_observerTauVec {ω v : ℕ} (hv : 0 < v)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ} {α : (Fin ω → ℝ) → (Fin (ω * v) → ℝ)}
    (hα : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α)
    {Θ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ)}
    (hΘ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ Θ.source)
    (hΘ_symm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ.symm Θ.target)
    (hp_smooth : ∀ a, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p a) Θ.source)
    (hpush_f : ∀ x ∈ Θ.source,
      fderiv ℝ Θ x (multiObserverVectorField ω v hv p x) = multiOcfVectorField ω v α (Θ x))
    (hout : ∀ x ∈ Θ.source, ∀ a : Fin ω,
      multiOutputProj ω v hv x a = (multiOcfMatrixC ω v *ᵥ Θ x) a) :
    ∀ (i : Fin ω) (k : ℕ) (hk : k < v), ∀ x ∈ Θ.source,
      fderiv ℝ Θ.symm (Θ x) (Pi.single ⟨v * i.val + k, block_offset_lt i.isLt hk⟩ 1) =
        multiObserverTauVec ω v hv p i k x := by
  have hbase : ∀ (i : Fin ω), ∀ x ∈ Θ.source,
      fderiv ℝ Θ.symm (Θ x) (Pi.single ⟨v * i.val + 0, block_offset_lt i.isLt hv⟩ 1) =
        multiObserverTauVec ω v hv p i 0 x := by
    intro i x hx
    rw [multiObserverTauVec_zero]
    let e_i0 : Fin (ω * v) := ⟨v * i.val + 0, block_offset_lt i.isLt hv⟩
    have hcoeff : ∀ (a : Fin ω) (r : ℕ) (hr : r < v) (y : Fin (ω * v) → ℝ), y ∈ Θ.source →
        fderiv ℝ (fun w ↦ iterLieDeriv r (multiOcfVectorField ω v α)
            (fun u ↦ (multiOcfMatrixC ω v *ᵥ u) a) (Θ w)) y
          (fderiv ℝ Θ.symm (Θ y) (Pi.single e_i0 1)) =
        if a = i ∧ r = v - 1 then 1 else 0 := by
      intro a r hr y hy
      let g_ar := iterLieDeriv r (multiOcfVectorField ω v α)
        (fun u ↦ (multiOcfMatrixC ω v *ᵥ u) a)
      have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_ar :=
        contDiff_iterLieDeriv (contDiff_multiOcfVectorField hα) (contDiff_multiOcfDot a) r
      have hΘ_diff := (hΘ.contDiffAt (Θ.open_source.mem_nhds hy)).differentiableAt (by simp)
      have hc := ((hg_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp y
        hΘ_diff.hasFDerivAt).fderiv
      change fderiv ℝ (g_ar ∘ Θ) y (fderiv ℝ Θ.symm (Θ y) (Pi.single e_i0 1)) = _
      rw [hc, ContinuousLinearMap.comp_apply,
        openPartialHomeomorph_fderiv_symm_right hΘ hΘ_symm hy, ← partialCoord_def]
      by_cases hr_last : r = v - 1
      · subst hr_last
        have hdiag := (multi_ocf_iterLieDeriv_triangular hv hα a (v - 1) hr (Θ y)).1 i
        have hidx : (⟨v * i.val + (v - 1 - (v - 1)), block_offset_lt i.isLt (by omega)⟩ :
            Fin (ω * v)) = e_i0 := by ext; dsimp [e_i0]; omega
        rw [hidx] at hdiag
        rw [hdiag]
        by_cases hia : i = a
        · simp [hia]
        · have hai : a ≠ i := fun h ↦ hia h.symm
          simp [hia, hai]
      · have htri := (multi_ocf_iterLieDeriv_triangular hv hα a r hr (Θ y)).2 i ⟨0, hv⟩
          (by dsimp; omega)
        have hidx : (⟨v * i.val + (⟨0, hv⟩ : Fin v).val,
            block_offset_lt i.isLt hv⟩ : Fin (ω * v)) = e_i0 := rfl
        rw [hidx] at htri
        dsimp only [g_ar]
        rw [htri]
        simp [hr_last]
    have hcomp_id : ∀ (a : Fin ω) (r : ℕ) (hr : r < v) (y : Fin (ω * v) → ℝ), y ∈ Θ.source →
        iterLieDeriv r (multiOcfVectorField ω v α)
          (fun u ↦ (multiOcfMatrixC ω v *ᵥ u) a) (Θ y) =
          y ⟨v * a.val + r, block_offset_lt a.isLt hr⟩ := by
      intro a r; induction r with
      | zero =>
        intro _ y hy
        rw [iterLieDeriv_zero, ← hout y hy a, multiOutputProj_apply]
        congr 1
      | succ r ih =>
        intro hr y hy
        rw [iterLieDeriv_succ, lieDeriv_def, ← hpush_f y hy]
        have hev : (fun w ↦ iterLieDeriv r (multiOcfVectorField ω v α)
              (fun u ↦ (multiOcfMatrixC ω v *ᵥ u) a) (Θ w)) =ᶠ[𝓝 y]
            fun w ↦ w ⟨v * a.val + r, block_offset_lt a.isLt (by omega)⟩ := by
          filter_upwards [Θ.open_source.mem_nhds hy] with w hw
          exact ih (by omega) w hw
        have hΘ_diff := (hΘ.contDiffAt (Θ.open_source.mem_nhds hy)).differentiableAt (by simp)
        let g_ar := iterLieDeriv r (multiOcfVectorField ω v α)
          (fun u ↦ (multiOcfMatrixC ω v *ᵥ u) a)
        have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_ar :=
          contDiff_iterLieDeriv (contDiff_multiOcfVectorField hα) (contDiff_multiOcfDot a) r
        have hc := ((hg_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp y
          hΘ_diff.hasFDerivAt).fderiv
        change fderiv ℝ g_ar (Θ y) (fderiv ℝ Θ y (multiObserverVectorField ω v hv p y)) = _
        rw [← ContinuousLinearMap.comp_apply, ← hc]
        change fderiv ℝ (fun w ↦ g_ar (Θ w)) y (multiObserverVectorField ω v hv p y) = _
        rw [hev.fderiv_eq]
        let qR : Fin (ω * v) := ⟨v * a.val + r, block_offset_lt a.isLt (by omega)⟩
        let projR := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) qR
        have hpR : (fun w : Fin (ω * v) → ℝ ↦ w qR) = projR := rfl
        rw [hpR, projR.fderiv, ContinuousLinearMap.proj_apply,
          multiObserverVectorField_apply_lt hv p y qR (by
            dsimp [qR]; rw [block_mod_eq a.val (by omega)]; exact hr)]
        exact congrArg y (Fin.ext (by dsimp [qR]; omega))
    ext q
    let a : Fin ω := ⟨q.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q.isLt⟩
    let r := q.val % v
    have hr_lt : r < v := Nat.mod_lt _ hv
    have hq_eq : q = ⟨v * a.val + r, block_offset_lt a.isLt hr_lt⟩ := by
      ext; exact (Nat.div_add_mod q.val v).symm
    have hc := hcoeff a r hr_lt x hx
    have hev : (fun w ↦ iterLieDeriv r (multiOcfVectorField ω v α)
          (fun u ↦ (multiOcfMatrixC ω v *ᵥ u) a) (Θ w)) =ᶠ[𝓝 x]
        fun w ↦ w q := by
      filter_upwards [Θ.open_source.mem_nhds hx] with w hw
      rw [hq_eq]; exact hcomp_id a r hr_lt w hw
    rw [hev.fderiv_eq] at hc
    let projQ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) q
    have hpQ : (fun w : Fin (ω * v) → ℝ ↦ w q) = projQ := rfl
    rw [hpQ, projQ.fderiv, ContinuousLinearMap.proj_apply] at hc
    rw [hc, Pi.single_apply]
    by_cases hcond : a = i ∧ r = v - 1
    · have heq : q = ⟨v * i.val + (v - 1),
          block_offset_lt i.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
        ext; rw [hq_eq]; dsimp; rw [hcond.1, hcond.2]
      rw [heq]; simp [hcond]
    · have hne : q ≠ ⟨v * i.val + (v - 1),
          block_offset_lt i.isLt (Nat.sub_lt hv Nat.one_pos)⟩ := by
        intro h; apply hcond
        have hv1 := congrArg (· / v) (congrArg Fin.val h)
        have hv2 := congrArg (· % v) (congrArg Fin.val h)
        dsimp [a, r] at hv1 hv2 ⊢
        rw [block_div_eq hv (Nat.sub_lt hv Nat.one_pos)] at hv1
        rw [block_mod_eq i.val (Nat.sub_lt hv Nat.one_pos)] at hv2
        exact ⟨Fin.ext hv1, hv2⟩
      simp only [hcond, hne, ↓reduceIte]
  have hfp_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (multiObserverVectorField ω v hv p) Θ.source :=
    contDiffOn_multiObserverVectorField hv hp_smooth
  intro i k; induction k with
  | zero => intro hk x hx; exact hbase i x hx
  | succ k ih =>
    intro hk x hx
    have hpush_k : ∀ y ∈ Θ.source,
        fderiv ℝ Θ y (multiObserverTauVec ω v hv p i k y) =
          Pi.single ⟨v * i.val + k, block_offset_lt i.isLt (by omega)⟩ 1 := by
      intro y hy
      rw [← ih (by omega) y hy, openPartialHomeomorph_fderiv_symm_right hΘ hΘ_symm hy]
    have hbr := fderiv_lieBracket_of_pushforward hΘ hΘ_symm hx
      (contDiff_const.contDiffAt)
      ((contDiff_multiOcfVectorField hα).contDiffAt)
      hpush_k hpush_f
    rw [lieBracket_piSingle_multiOcfVectorField hv hα i k hk (Θ x),
      ← multiObserverTauVec_succ] at hbr
    have hinv := congrArg (fderiv ℝ Θ.symm (Θ x)) hbr
    rw [openPartialHomeomorph_fderiv_symm_left hΘ hΘ_symm hx] at hinv
    exact hinv.symm

end Papers.arxiv_2608_18804
