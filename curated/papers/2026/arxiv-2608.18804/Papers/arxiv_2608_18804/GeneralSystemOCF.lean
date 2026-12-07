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

public import Papers.arxiv_2608_18804.LieBracketEquiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# General Nonlinear System OCF Linearization: Lemma 1 and Theorem 2

Formalizes the local observability coordinate chart `x = Ψ(χ)`, the vector-field and recursive
Lie-bracket pushforward identities between `(f, h, τ_k)` and `(f_p, x_1, τ_k^{obs})`, Section 2
Lemma 1, and Section 3.3 Theorem 2 of `arXiv:2608.18804v1`:

- `Papers.arxiv_2608_18804.exists_obsTransform_chart`: under `HasFullObservabilityRank n f h U`,
  `obsTransformMap n f h` restricts around any `χ₀ ∈ U` to a smooth `OpenPartialHomeomorph` `Ψ`
  conjugating `(f, h)` to `(observerVectorField n p, fun x ↦ x ⟨0, hn⟩)` with
  `p x = iterLieDeriv n f h (Ψ.symm x)`.
- `Papers.arxiv_2608_18804.obsTransform_pushforward_generalTauVec`: pushforward identity
  `DΨ(χ) τ_k(χ) = τ_k^{obs}(Ψ(χ))` (`k : ℕ`).
- `lem_ocf_iff_observability_and_commuting`: Section 2 Lemma 1, proving `IsTransformableToOCF n
  f h U ↔ HasFullObservabilityRank n f h U ∧
  ∀ i j : Fin n, ∀ χ ∈ U, [τ_i, τ_j](χ) = 0`.
- `thm_general_system_ocf_iff_pascalHessian`: Section 3.3 Theorem 2, proving
  `IsTransformableToOCF n f h U ↔ HasFullObservabilityRank n f h U`
  together with `SatisfiesPascalHessian` on local `obsTransformMap` charts.

## Source correspondence

- `FMCF_arXiv.tex` §2.2 (`Lie-bracket`, `lem:ocf`, `ocf`, `observerform-trans`, `eq:chain`) and
  §3.3 (`thm:gene`).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix Topology

/-! ### Local Observability Chart and Pushforward of `f` and `τ_k` -/

private lemma fderiv_obsTransformMap_eq_mulVec {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    {h : (Fin n → ℝ) → ℝ} (hh : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h U)
    {χ : Fin n → ℝ} (hχ : χ ∈ U) (v : Fin n → ℝ) :
    fderiv ℝ (obsTransformMap n f h) χ v = obsCodistributionMatrix n f h χ *ᵥ v := by
  have hdiff : DifferentiableAt ℝ (obsTransformMap n f h) χ := by
    refine differentiableAt_pi.mpr fun r ↦ ?_
    have hfun : (fun x ↦ obsTransformMap n f h x r) = iterLieDeriv r.val f h :=
      funext fun x ↦ obsTransformMap_apply n f h x r
    rw [hfun]
    exact ((contDiffOn_iterLieDeriv hU hf hh r.val).contDiffAt (hU.mem_nhds hχ)).differentiableAt
      (by simp)
  ext r
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r
  have hcomp := (proj.hasFDerivAt.comp χ hdiff.hasFDerivAt).fderiv
  have hcoord : proj ∘ obsTransformMap n f h = iterLieDeriv r.val f h :=
    funext fun y ↦ obsTransformMap_apply n f h y r
  rw [hcoord] at hcomp
  have heval : fderiv ℝ (iterLieDeriv r.val f h) χ v =
      (fderiv ℝ (obsTransformMap n f h) χ v) r :=
    DFunLike.congr_fun hcomp v
  rw [← heval]
  have hv_sum : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  nth_rw 1 [hv_sum]
  rw [map_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← partialCoord_def, obsCodistributionMatrix_apply, mul_comm]

private noncomputable def nonsingMatrixCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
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

/-- Under full observability rank on an open set `U`, `obsTransformMap n f h` restricts around any
`χ₀ ∈ U` to a smooth `OpenPartialHomeomorph` `Ψ` whose source lies in `U`. -/
theorem exists_obsTransform_chart {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    {h : (Fin n → ℝ) → ℝ} (hh : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h U)
    (hObs : HasFullObservabilityRank n f h U)
    {χ₀ : Fin n → ℝ} (hχ₀ : χ₀ ∈ U) :
    ∃ Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      (Ψ : (Fin n → ℝ) → (Fin n → ℝ)) = obsTransformMap n f h ∧
      χ₀ ∈ Ψ.source ∧
      Ψ.source ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ Ψ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ.symm Ψ.target := by
  have hΨ_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (obsTransformMap n f h) U := by
    refine contDiffOn_pi.mpr fun r ↦ ?_
    have hfun : (fun x ↦ obsTransformMap n f h x r) = iterLieDeriv r.val f h :=
      funext fun x ↦ obsTransformMap_apply n f h x r
    rw [hfun]
    exact contDiffOn_iterLieDeriv hU hf hh r.val
  have hdet : (obsCodistributionMatrix n f h χ₀).det ≠ 0 :=
    (hasFullObservabilityRank_def n f h U).mp hObs χ₀ hχ₀
  let e := nonsingMatrixCLM (obsCodistributionMatrix n f h χ₀) hdet
  have he : (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ (obsTransformMap n f h) χ₀ := by
    ext v : 1
    exact (fderiv_obsTransformMap_eq_mulVec hU hf hh hχ₀ v).symm
  obtain ⟨Ψ, hΨ_eq, hχ₀_Ψ, hΨ_sub, hΨ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΨ_smooth hU hχ₀
      (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) he
  exact ⟨Ψ, hΨ_eq, hχ₀_Ψ, hΨ_sub, hΨ_eq ▸ hΨ_smooth.mono hΨ_sub, hΨ_symm⟩

/-- Conjugation of `(f, h)` into observer form `(observerVectorField n p, fun x ↦ x ⟨0, hn⟩)`
on an `obsTransformMap` chart `Ψ`, where `p x = iterLieDeriv n f h (Ψ.symm x)`. -/
theorem obsTransform_conjugates_vectorField {n : ℕ} (hn : 0 < n)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f Ψ.source)
    (hh : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h Ψ.source)
    (hΨ_eq : (Ψ : (Fin n → ℝ) → (Fin n → ℝ)) = obsTransformMap n f h)
    (hΨ_symm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ.symm Ψ.target) :
    let p : (Fin n → ℝ) → ℝ := fun x ↦ iterLieDeriv n f h (Ψ.symm x)
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p Ψ.target ∧
    (∀ χ ∈ Ψ.source, fderiv ℝ Ψ χ (f χ) = observerVectorField n p (Ψ χ)) ∧
    (∀ χ ∈ Ψ.source, h χ = Ψ χ ⟨0, hn⟩) := by
  intro p
  refine ⟨(contDiffOn_iterLieDeriv Ψ.open_source hf hh n).comp hΨ_symm
    (fun _ hx ↦ Ψ.map_target hx), ?_, ?_⟩
  · intro χ hχ
    have hdiff : DifferentiableAt ℝ (obsTransformMap n f h) χ := by
      refine differentiableAt_pi.mpr fun r ↦ ?_
      have hfun : (fun x ↦ obsTransformMap n f h x r) = iterLieDeriv r.val f h :=
        funext fun x ↦ obsTransformMap_apply n f h x r
      rw [hfun]
      exact ((contDiffOn_iterLieDeriv Ψ.open_source hf hh r.val).contDiffAt
        (Ψ.open_source.mem_nhds hχ)).differentiableAt (by simp)
    rw [hΨ_eq]
    ext r
    let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r
    have hcomp := (proj.hasFDerivAt.comp χ hdiff.hasFDerivAt).fderiv
    have hcoord : proj ∘ obsTransformMap n f h = iterLieDeriv r.val f h :=
      funext fun y ↦ obsTransformMap_apply n f h y r
    rw [hcoord] at hcomp
    have heval : fderiv ℝ (iterLieDeriv r.val f h) χ (f χ) =
        (fderiv ℝ (obsTransformMap n f h) χ (f χ)) r :=
      DFunLike.congr_fun hcomp (f χ)
    rw [← heval]
    by_cases hr : r.val + 1 < n
    · rw [observerVectorField_apply_lt p (obsTransformMap n f h χ) r hr,
        obsTransformMap_apply n f h χ ⟨r.val + 1, hr⟩, iterLieDeriv_succ, lieDeriv_def]
    · have hr_eq : r = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; simp; omega
      rw [hr_eq, observerVectorField_apply_last hn p (obsTransformMap n f h χ)]
      dsimp [p]
      have hleft : Ψ.symm (obsTransformMap n f h χ) = χ := by
        rw [← hΨ_eq]; exact Ψ.left_inv hχ
      rw [hleft, ← lieDeriv_def, ← iterLieDeriv_succ]
      have hsucc : n - 1 + 1 = n := by omega
      rw [hsucc]
  · intro χ hχ
    rw [hΨ_eq, obsTransformMap_apply n f h χ ⟨0, hn⟩, iterLieDeriv_zero]

/-- Pushforward of the recursive Lie-bracket vector fields `generalTauVec n f h k` under a local
observability chart `Ψ` to `observerTauVec n p k`. -/
theorem obsTransform_pushforward_generalTauVec {n : ℕ} (hn : 0 < n)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    {h : (Fin n → ℝ) → ℝ} (hh : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h U)
    (hObs : HasFullObservabilityRank n f h U)
    {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    (hΨ_eq : (Ψ : (Fin n → ℝ) → (Fin n → ℝ)) = obsTransformMap n f h)
    (hΨ_src : Ψ.source ⊆ U)
    (hΨ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ Ψ.source)
    (hΨ_symm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ.symm Ψ.target) :
    let p : (Fin n → ℝ) → ℝ := fun x ↦ iterLieDeriv n f h (Ψ.symm x)
    ∀ (k : ℕ) (χ : Fin n → ℝ), χ ∈ Ψ.source →
      fderiv ℝ Ψ χ (generalTauVec n f h k χ) = observerTauVec n p k (Ψ χ) := by
  intro p
  have hconj := obsTransform_conjugates_vectorField hn (hf.mono hΨ_src) (hh.mono hΨ_src)
    hΨ_eq hΨ_symm
  have hp_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p Ψ.target := hconj.1
  have hfp_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (observerVectorField n p) Ψ.target := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    by_cases hi : i.val + 1 < n
    · have hfun : Set.EqOn (fun x ↦ observerVectorField n p x i)
          (fun x ↦ x ⟨i.val + 1, hi⟩) Ψ.target :=
        fun x _ ↦ observerVectorField_apply_lt p x i hi
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        ⟨i.val + 1, hi⟩).contDiff.contDiffOn.congr hfun
    · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; simp; omega
      have hfun : Set.EqOn (fun x ↦ observerVectorField n p x i) p Ψ.target :=
        fun x _ ↦ by dsimp only; rw [hi_eq, observerVectorField_apply_last hn p x]
      exact hp_smooth.congr hfun
  have hobs_tau_smooth : ∀ k : ℕ,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (observerTauVec n p k) Ψ.target := by
    intro k; induction k with
    | zero =>
      have hfun : observerTauVec n p 0 =
          fun _ ↦ Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1 :=
        funext fun x ↦ by rw [observerTauVec_zero, dite_eq_left hn]
      rw [hfun]; exact contDiffOn_const
    | succ k ih =>
      rw [observerTauVec_succ_fn]
      intro x hx
      exact ((ih.contDiffAt (Ψ.open_target.mem_nhds hx)).lieBracket_vectorField
        (hfp_smooth.contDiffAt (Ψ.open_target.mem_nhds hx)) le_rfl).contDiffWithinAt
  intro k; induction k with
  | zero =>
    intro χ hχ
    rw [generalTauVec_zero, observerTauVec_zero, dite_eq_left hn, dite_eq_left hn, hΨ_eq,
      fderiv_obsTransformMap_eq_mulVec hU hf hh (hΨ_src hχ)]
    have hdet : (obsCodistributionMatrix n f h χ).det ≠ 0 :=
      (hasFullObservabilityRank_def n f h U).mp hObs χ (hΨ_src hχ)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  | succ k ih =>
    intro χ hχ
    rw [generalTauVec_succ, observerTauVec_succ]
    exact fderiv_lieBracket_of_pushforward hΨ hΨ_symm hχ
      ((hobs_tau_smooth k).contDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source hχ)))
      (hfp_smooth.contDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source hχ)))
      ih hconj.2.1

/-! ### Anti-Triangular Observability Matrix in Observer Canonical Form -/

private lemma partialCoord_mul {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ}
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

private lemma ocf_iterLieDeriv_triangular {n : ℕ} {α : ℝ → (Fin n → ℝ)}
    (hα : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α) (r : ℕ) (hr : r < n) (z : Fin n → ℝ) :
    partialCoord ⟨n - 1 - r, by omega⟩
        (iterLieDeriv r (ocfVectorField n α) (fun w ↦ ocfRowC n ⬝ᵥ w)) z = 1 ∧
      ∀ j : Fin n, j.val < n - 1 - r →
        partialCoord j (iterLieDeriv r (ocfVectorField n α) (fun w ↦ ocfRowC n ⬝ᵥ w)) z = 0 := by
  have hn : 0 < n := by omega
  have hC_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ w) := by
    have hsum : (fun w : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ w) =
        fun w ↦ ∑ j : Fin n, ocfRowC n j *
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) w := rfl
    rw [hsum]; exact ContDiff.sum fun j _ ↦ contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff
  induction r generalizing z with
  | zero =>
    rw [iterLieDeriv_zero]
    have hfun : (fun w : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ w) =
        fun w ↦ w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      ext w; rw [dotProduct, Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
      · simp [ocfRowC_apply, Nat.sub_add_cancel hn]
      · intro j _ hne
        have hj_lt := j.isLt
        have hj : j.val + 1 ≠ n := fun h ↦ hne (Fin.ext (by dsimp; omega))
        simp [ocfRowC_apply, hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hfun]
    have hidx : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      ext; simp
    refine ⟨by rw [hidx, partialCoord_coordProj]; simp, fun j hj ↦ ?_⟩
    rw [partialCoord_coordProj]
    have hne : j ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  | succ r ih =>
    have hr' : r < n := by omega
    let g := iterLieDeriv r (ocfVectorField n α) (fun w ↦ ocfRowC n ⬝ᵥ w)
    have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
      contDiff_iterLieDeriv (contDiff_ocfVectorField hα) hC_smooth r
    have hnext_eq : iterLieDeriv (r + 1) (ocfVectorField n α) (fun w ↦ ocfRowC n ⬝ᵥ w) =
        fun w ↦ ∑ m : Fin n, ocfVectorField n α w m * partialCoord m g w := by
      ext w
      rw [iterLieDeriv_succ, lieDeriv_def]
      have hf_sum : ocfVectorField n α w =
          ∑ m : Fin n, ocfVectorField n α w m • Pi.single m (1 : ℝ) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      nth_rw 1 [hf_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← partialCoord_def]
    have hocf_coord : ∀ (m : Fin n) (w : Fin n → ℝ),
        ocfVectorField n α w m =
          (if hm : 0 < m.val then w ⟨m.val - 1, by omega⟩ else 0) +
            α (w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) m := by
      intro m w
      rw [ocfVectorField_def, Pi.add_apply]
      congr 1
      · rw [Matrix.mulVec, dotProduct]
        by_cases hm : 0 < m.val
        · rw [dite_eq_left hm, Finset.sum_eq_single ⟨m.val - 1, by omega⟩]
          · rw [ocfMatrixA_apply, ite_eq_left_iff.mpr (by dsimp; omega), one_mul]
          · intro j _ hne
            have hj : m.val ≠ j.val + 1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
            rw [ocfMatrixA_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dite_eq_right hm, Finset.sum_eq_zero]
          intro j _
          have hj : m.val ≠ j.val + 1 := by omega
          rw [ocfMatrixA_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul]
      · congr 1
        rw [dotProduct, Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
        · simp [ocfRowC_apply, Nat.sub_add_cancel hn]
        · intro j _ hne
          have hj_lt := j.isLt
          have hj : j.val + 1 ≠ n := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp [ocfRowC_apply, hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hcoeff_const : ∀ (m : Fin n) (j : Fin n),
        n - 1 - r ≤ m.val → j.val ≤ n - 1 - (r + 1) →
        partialCoord j (fun w ↦ ocfVectorField n α w m) z =
          if m.val = n - 1 - r ∧ j.val = n - 1 - (r + 1) then 1 else 0 := by
      intro m j hm_ge hj_le
      have hfun : (fun w ↦ ocfVectorField n α w m) =
          fun w ↦ (if hm : 0 < m.val then w ⟨m.val - 1, by omega⟩ else 0) +
            α (w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) m :=
        funext fun w ↦ hocf_coord m w
      have hα_comp_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun w : Fin n → ℝ ↦ α (w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) m) :=
        ((contDiff_pi.mp hα m).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).contDiff)
      have hα_deriv0 : partialCoord j
          (fun w : Fin n → ℝ ↦ α (w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) m) z = 0 := by
        have hline : (fun t : ℝ ↦
            α (((z + t • Pi.single j (1 : ℝ)) : Fin n → ℝ)
              ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) m) =
            fun _ ↦ α (z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) m := by
          funext t
          have hj_ne : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ≠ j := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj_ne, smul_zero, add_zero]
        have hd : HasDerivAt
            (fun t : ℝ ↦
              α (((z + t • Pi.single j (1 : ℝ)) : Fin n → ℝ)
                ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) m)
            (partialCoord j (fun w ↦ α (w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) m) z) 0 := by
          have hl : HasDerivAt (fun t : ℝ ↦ z + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add z
          have h0 := ((hα_comp_smooth.contDiffAt.differentiableAt
            (by simp)).hasFDerivAt).comp_hasDerivAt 0 hl
          change HasDerivAt (fun t : ℝ ↦
            α (((z + t • Pi.single j (1 : ℝ)) : Fin n → ℝ)
              ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) m) _ 0 at h0
          simpa [partialCoord_def] using h0
        exact hd.unique (by rw [hline]; exact hasDerivAt_const 0 _)
      rw [hfun]
      have hm_pos : 0 < m.val := by omega
      have hfun2 : (fun w : Fin n → ℝ ↦
          (if hm : 0 < m.val then w ⟨m.val - 1, by omega⟩ else 0) +
            α (w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) m) =
          (fun w ↦ w ⟨m.val - 1, by omega⟩) +
            (fun w ↦ α (w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) m) :=
        funext fun w ↦ by rw [dite_eq_left hm_pos]; rfl
      have hadd := partialCoord_add
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨m.val - 1, by omega⟩).contDiff
        hα_comp_smooth j z
      change partialCoord j
        ((fun w : Fin n → ℝ ↦ w ⟨m.val - 1, by omega⟩) +
          (fun w : Fin n → ℝ ↦ α (w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) m)) z = _ at hadd
      have hproj_val : partialCoord j
          (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨m.val - 1, by omega⟩)) z =
          if j = ⟨m.val - 1, by omega⟩ then 1 else 0 :=
        partialCoord_coordProj j ⟨m.val - 1, by omega⟩ z
      rw [hfun2, hadd, hα_deriv0, add_zero, hproj_val]
      by_cases hcond : m.val = n - 1 - r ∧ j.val = n - 1 - (r + 1)
      · have hjeq : j = ⟨m.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        split_ifs <;> rfl
      · have hjne : j ≠ ⟨m.val - 1, by omega⟩ := fun h ↦ hcond ⟨by
          have := congrArg Fin.val h; dsimp at this; omega, by
          have := congrArg Fin.val h; dsimp at this; omega⟩
        simp [hcond, hjne]
    have hderiv_j : ∀ (j : Fin n), j.val ≤ n - 1 - (r + 1) →
        partialCoord j (iterLieDeriv (r + 1) (ocfVectorField n α) (fun w ↦ ocfRowC n ⬝ᵥ w)) z =
          if j.val = n - 1 - (r + 1) then 1 else 0 := by
      intro j hj_le
      rw [hnext_eq, partialCoord_finset_sum Finset.univ fun m _ ↦
        ((contDiff_pi.mp (contDiff_ocfVectorField hα) m).mul (contDiff_partialCoord hg_smooth m))]
      rw [Finset.sum_eq_single ⟨n - 1 - r, by omega⟩]
      · have hterm_smooth1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun w ↦ ocfVectorField n α w ⟨n - 1 - r, by omega⟩) :=
          contDiff_pi.mp (contDiff_ocfVectorField hα) _
        have hterm_smooth2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (partialCoord ⟨n - 1 - r, by omega⟩ g) :=
          contDiff_partialCoord hg_smooth _
        rw [partialCoord_mul hterm_smooth1 hterm_smooth2, hcoeff_const _ j (le_refl _) hj_le,
          (ih hr' z).1]
        have hpg_const : partialCoord j (partialCoord ⟨n - 1 - r, by omega⟩ g) z = 0 := by
          rw [← secondPartialCoord_def, partialCoord_comm hg_smooth j _ z]
          have hline : (fun t : ℝ ↦ partialCoord j g (z + t • Pi.single ⟨n - 1 - r, by omega⟩ 1)) =
              fun _ ↦ 0 := by
            funext t
            exact (ih hr' (z + t • Pi.single ⟨n - 1 - r, by omega⟩ 1)).2 j (by omega)
          have hd : HasDerivAt
              (fun t : ℝ ↦ partialCoord j g (z + t • Pi.single ⟨n - 1 - r, by omega⟩ 1))
              (partialCoord ⟨n - 1 - r, by omega⟩ (partialCoord j g) z) 0 := by
            have hl : HasDerivAt
                (fun t : ℝ ↦ z + t • Pi.single ⟨n - 1 - r, by omega⟩ (1 : ℝ))
                (Pi.single ⟨n - 1 - r, by omega⟩ 1) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
                (Pi.single ⟨n - 1 - r, by omega⟩ (1 : ℝ))).const_add z
            have h0 := (((contDiff_partialCoord hg_smooth j).contDiffAt.differentiableAt
              (by simp)).hasFDerivAt).comp_hasDerivAt 0 hl
            change HasDerivAt
              (fun t : ℝ ↦ partialCoord j g (z + t • Pi.single ⟨n - 1 - r, by omega⟩ 1)) _ 0 at h0
            rw [zero_smul, add_zero] at h0
            rw [partialCoord_def]
            exact h0
          rw [secondPartialCoord_def]
          exact hd.unique (by rw [hline]; exact hasDerivAt_const 0 _)
        rw [hpg_const, mul_zero, add_zero]
        by_cases hjeq : j.val = n - 1 - (r + 1)
        · simp [hjeq]
        · simp [hjeq]
      · intro m _ hne
        have hm_ne : m.val ≠ n - 1 - r := fun h ↦ hne (Fin.ext h)
        by_cases hm_lt : m.val < n - 1 - r
        · have hev0 : partialCoord m g = fun _ ↦ 0 := funext fun w ↦ (ih hr' w).2 m hm_lt
          have hprod0 : (fun w ↦ ocfVectorField n α w m * partialCoord m g w) = fun _ ↦ 0 := by
            ext w; rw [hev0]; simp
          rw [hprod0, partialCoord_def, fderiv_const_apply]; simp
        · have hm_gt : n - 1 - r < m.val := by omega
          have hterm_smooth1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
              (fun w ↦ ocfVectorField n α w m) :=
            contDiff_pi.mp (contDiff_ocfVectorField hα) m
          have hterm_smooth2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialCoord m g) :=
            contDiff_partialCoord hg_smooth m
          have hpg0 : partialCoord j (partialCoord m g) z = 0 := by
            rw [← secondPartialCoord_def, partialCoord_comm hg_smooth j m z,
              secondPartialCoord_def, partialCoord_def]
            have hev0 : partialCoord j g = fun _ ↦ 0 :=
              funext fun w ↦ (ih hr' w).2 j (by omega)
            rw [hev0, fderiv_const_apply]; simp
          rw [partialCoord_mul hterm_smooth1 hterm_smooth2,
            hcoeff_const m j (le_of_lt hm_gt) hj_le, hpg0, mul_zero, add_zero]
          have hcond_false : ¬ (m.val = n - 1 - r ∧ j.val = n - 1 - (r + 1)) := fun h ↦ hm_ne h.1
          simp [hcond_false]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    exact ⟨by simpa using hderiv_j ⟨n - 1 - (r + 1), by omega⟩ (le_refl _),
      fun j hj ↦ by
        have hne : j.val ≠ n - 1 - (r + 1) := by omega
        simpa [hne] using hderiv_j j (le_of_lt hj)⟩

private lemma det_obsCodistributionMatrix_ocf_ne_zero {n : ℕ} {α : ℝ → (Fin n → ℝ)}
    (hα : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α) (z : Fin n → ℝ) :
    (obsCodistributionMatrix n (ocfVectorField n α) (fun w ↦ ocfRowC n ⬝ᵥ w) z).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hzero : ∀ (d : ℕ) (j : Fin n), n - 1 - d ≤ j.val → v j = 0 := by
    intro d; induction d with
    | zero =>
      intro j hj
      have hn : 0 < n := Fin.pos j
      have hn1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
      have hj_lt : j.val < n := j.isLt
      have hj_last : j = ⟨n - 1, hn1⟩ := Fin.ext (by dsimp; omega)
      have heval := congrFun hv ⟨0, hn⟩
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply,
        Finset.sum_eq_single ⟨n - 1, hn1⟩] at heval
      · rw [obsCodistributionMatrix_apply] at heval
        have hdiag := (ocf_iterLieDeriv_triangular hα 0 hn z).1
        have hidx : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, hn1⟩ := by ext; simp
        rw [hidx] at hdiag
        rw [hdiag, one_mul] at heval
        rwa [hj_last]
      · intro m _ hm_ne
        have hm_lt : m.val < n := m.isLt
        have hm_ne_val : m.val ≠ n - 1 := fun h0 ↦ hm_ne (Fin.ext h0)
        rw [obsCodistributionMatrix_apply]
        have htri := (ocf_iterLieDeriv_triangular hα 0 hn z).2 m (by omega)
        rw [htri, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | succ d ih =>
      intro j hj
      have hn : 0 < n := Fin.pos j
      by_cases hj_prev : n - 1 - d ≤ j.val
      · exact ih j hj_prev
      · have hj_eq : j.val = n - 1 - (d + 1) := by omega
        have hd_lt : d + 1 < n := by omega
        let r : Fin n := ⟨d + 1, hd_lt⟩
        have heval := congrFun hv r
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_eq_single j] at heval
        · rw [obsCodistributionMatrix_apply] at heval
          have hdiag := (ocf_iterLieDeriv_triangular hα (d + 1) hd_lt z).1
          have hidx : (⟨n - 1 - (d + 1), by omega⟩ : Fin n) = j := by ext; dsimp; omega
          rw [hidx] at hdiag
          rw [hdiag, one_mul] at heval
          exact heval
        · intro m _ hm_ne
          have hm_ne_val : m.val ≠ j.val := fun h ↦ hm_ne (Fin.ext h)
          by_cases hm_lt : m.val < j.val
          · rw [obsCodistributionMatrix_apply,
              (ocf_iterLieDeriv_triangular hα (d + 1) hd_lt z).2 m (by omega), zero_mul]
          · have hm_ge : n - 1 - d ≤ m.val := by omega
            rw [ih m hm_ge, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
  apply hne
  ext j
  exact hzero n j (by omega)

/-! ### Section 2 Lemma 1 and Section 3.3 Theorem 2 -/

private lemma pullback_ocf_frame_eq_observerTauVec {n : ℕ} (hn : 0 < n)
    {p : (Fin n → ℝ) → ℝ} {α : ℝ → (Fin n → ℝ)}
    (hα : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α)
    {Θ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    (hΘ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ Θ.source)
    (hΘ_symm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ.symm Θ.target)
    (hp_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p Θ.source)
    (hpush_f : ∀ x ∈ Θ.source, fderiv ℝ Θ x (observerVectorField n p x) = ocfVectorField n α (Θ x))
    (hout : ∀ x ∈ Θ.source, x ⟨0, hn⟩ = ocfRowC n ⬝ᵥ Θ x) :
    ∀ (k : ℕ) (hk : k < n), ∀ x ∈ Θ.source,
      fderiv ℝ Θ.symm (Θ x) (Pi.single ⟨k, hk⟩ 1) = observerTauVec n p k x := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hbase : ∀ x ∈ Θ.source,
      fderiv ℝ Θ.symm (Θ x) (Pi.single ⟨0, hn⟩ 1) = observerTauVec n p 0 x := by
    intro x hx
    rw [observerTauVec_zero, dite_eq_left hn]
    have hcoeff : ∀ (r : ℕ) (hr : r < n) (y : Fin n → ℝ), y ∈ Θ.source →
        fderiv ℝ (fun w ↦ iterLieDeriv r (ocfVectorField n α) (fun u ↦ ocfRowC n ⬝ᵥ u) (Θ w)) y
          (fderiv ℝ Θ.symm (Θ y) (Pi.single ⟨0, hn⟩ 1)) =
        if r = n - 1 then 1 else 0 := by
      intro r hr y hy
      let g_r := iterLieDeriv r (ocfVectorField n α) (fun u ↦ ocfRowC n ⬝ᵥ u)
      have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_r :=
        contDiff_iterLieDeriv (contDiff_ocfVectorField hα)
          (by
            have hsum : (fun u : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ u) =
                fun u ↦ ∑ j : Fin n, ocfRowC n j *
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) u := rfl
            rw [hsum]; exact ContDiff.sum fun j _ ↦ contDiff_const.mul
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff) r
      have hΘ_diff := (hΘ.contDiffAt (Θ.open_source.mem_nhds hy)).differentiableAt (by simp)
      have hc := ((hg_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp y
        hΘ_diff.hasFDerivAt).fderiv
      change fderiv ℝ (g_r ∘ Θ) y (fderiv ℝ Θ.symm (Θ y) (Pi.single ⟨0, hn⟩ 1)) = _
      rw [hc, ContinuousLinearMap.comp_apply,
        openPartialHomeomorph_fderiv_symm_right hΘ hΘ_symm hy, ← partialCoord_def]
      by_cases hr_last : r = n - 1
      · subst hr_last
        simp only [↓reduceIte]
        have hdiag := (ocf_iterLieDeriv_triangular hα (n - 1) hr (Θ y)).1
        have hidx : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, hn⟩ := by ext; simp
        rw [hidx] at hdiag
        exact hdiag
      · simp only [hr_last, ↓reduceIte]
        exact (ocf_iterLieDeriv_triangular hα r hr (Θ y)).2 ⟨0, hn⟩ (by dsimp; omega)
    have hcomp_id : ∀ (r : ℕ) (hr : r < n) (y : Fin n → ℝ), y ∈ Θ.source →
        iterLieDeriv r (ocfVectorField n α) (fun u ↦ ocfRowC n ⬝ᵥ u) (Θ y) = y ⟨r, hr⟩ := by
      intro r; induction r with
      | zero =>
        intro hr y hy
        rw [iterLieDeriv_zero]
        exact (hout y hy).symm
      | succ r ih =>
        intro hr y hy
        rw [iterLieDeriv_succ, lieDeriv_def, ← hpush_f y hy]
        have hev :
            (fun w ↦ iterLieDeriv r (ocfVectorField n α) (fun u ↦ ocfRowC n ⬝ᵥ u) (Θ w)) =ᶠ[𝓝 y]
            fun w ↦ w ⟨r, by omega⟩ := by
          filter_upwards [Θ.open_source.mem_nhds hy] with w hw
          exact ih (by omega) w hw
        have hΘ_diff := (hΘ.contDiffAt (Θ.open_source.mem_nhds hy)).differentiableAt (by simp)
        let g_r := iterLieDeriv r (ocfVectorField n α) (fun u ↦ ocfRowC n ⬝ᵥ u)
        have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_r :=
          contDiff_iterLieDeriv (contDiff_ocfVectorField hα)
            (by
              have hsum : (fun u : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ u) =
                  fun u ↦ ∑ j : Fin n, ocfRowC n j *
                    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) u := rfl
              rw [hsum]; exact ContDiff.sum fun j _ ↦ contDiff_const.mul
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff) r
        have hc := ((hg_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp y
          hΘ_diff.hasFDerivAt).fderiv
        change fderiv ℝ g_r (Θ y) (fderiv ℝ Θ y (observerVectorField n p y)) = _
        rw [← ContinuousLinearMap.comp_apply, ← hc]
        change fderiv ℝ (fun w ↦ g_r (Θ w)) y (observerVectorField n p y) = _
        rw [hev.fderiv_eq]
        let projR := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨r, by omega⟩
        have hpR : (fun w : Fin n → ℝ ↦ w ⟨r, by omega⟩) = projR := rfl
        rw [hpR, projR.fderiv, ContinuousLinearMap.proj_apply,
          observerVectorField_apply_lt p y ⟨r, by omega⟩ hr]
    ext r
    have hc := hcoeff r.val r.isLt x hx
    have hev :
        (fun w ↦ iterLieDeriv r.val (ocfVectorField n α) (fun u ↦ ocfRowC n ⬝ᵥ u) (Θ w)) =ᶠ[𝓝 x]
        fun w ↦ w r := by
      filter_upwards [Θ.open_source.mem_nhds hx] with w hw
      exact hcomp_id r.val r.isLt w hw
    rw [hev.fderiv_eq] at hc
    let projR := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r
    have hpR : (fun w : Fin n → ℝ ↦ w r) = projR := rfl
    rw [hpR, projR.fderiv, ContinuousLinearMap.proj_apply] at hc
    rw [hc, Pi.single_apply]
    by_cases hrl : r = last
    · subst hrl; simp [last]
    · have hrne : (r : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := hrl
      have hrne' : r.val ≠ n - 1 := fun h ↦ hrne (Fin.ext h)
      simp [hrne, hrne']
  have hfp_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (observerVectorField n p) Θ.source := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    by_cases hi : i.val + 1 < n
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        ⟨i.val + 1, hi⟩).contDiff.contDiffOn.congr
        fun x _ ↦ observerVectorField_apply_lt p x i hi
    · have hi_eq : i = last := by ext; simp [last]; omega
      exact hp_smooth.congr fun x _ ↦ by rw [hi_eq, observerVectorField_apply_last hn p x]
  have hobs_tau_smooth : ∀ k : ℕ,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (observerTauVec n p k) Θ.source := by
    intro k; induction k with
    | zero =>
      have hfun : observerTauVec n p 0 = fun _ ↦ Pi.single last 1 :=
        funext fun x ↦ by rw [observerTauVec_zero, dite_eq_left hn]
      rw [hfun]; exact contDiffOn_const
    | succ k ih =>
      rw [observerTauVec_succ_fn]
      intro x hx
      exact ((ih.contDiffAt (Θ.open_source.mem_nhds hx)).lieBracket_vectorField
        (hfp_smooth.contDiffAt (Θ.open_source.mem_nhds hx)) le_rfl).contDiffWithinAt
  intro k; induction k with
  | zero => intro hk x hx; exact hbase x hx
  | succ k ih =>
    intro hk x hx
    have hpush_k : ∀ y ∈ Θ.source,
        fderiv ℝ Θ y (observerTauVec n p k y) = Pi.single ⟨k, by omega⟩ 1 := by
      intro y hy
      rw [← ih (by omega) y hy, openPartialHomeomorph_fderiv_symm_right hΘ hΘ_symm hy]
    have hbr := fderiv_lieBracket_of_pushforward hΘ hΘ_symm hx
      (contDiff_const.contDiffAt)
      ((contDiff_ocfVectorField hα).contDiffAt)
      hpush_k hpush_f
    rw [lieBracket_piSingle_ocfVectorField hα ⟨k, by omega⟩ hk, ← observerTauVec_succ] at hbr
    have hinv := congrArg (fderiv ℝ Θ.symm (Θ x)) hbr
    rw [openPartialHomeomorph_fderiv_symm_left hΘ hΘ_symm hx] at hinv
    exact hinv.symm

private theorem contDiff_observerTauVec_on {n : ℕ} {p : (Fin n → ℝ) → ℝ} {V : Set (Fin n → ℝ)}
    (hp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p V) (hV : IsOpen V) (k : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (observerTauVec n p k) V := by
  have hfp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (observerVectorField n p) V := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    by_cases hi : i.val + 1 < n
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        ⟨i.val + 1, hi⟩).contDiff.contDiffOn.congr
        fun x _ ↦ observerVectorField_apply_lt p x i hi
    · have hi_eq : i = ⟨n - 1, Nat.sub_lt i.pos Nat.one_pos⟩ := by ext; simp; omega
      exact hp.congr fun x _ ↦ by rw [hi_eq, observerVectorField_apply_last i.pos p x]
  induction k with
  | zero =>
    have hfun : observerTauVec n p 0 =
        fun _ ↦ if hn : 0 < n then Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1 else 0 :=
      funext fun x ↦ observerTauVec_zero n p x
    rw [hfun]; exact contDiffOn_const
  | succ k ih =>
    rw [observerTauVec_succ_fn]
    intro x hx
    exact ((ih.contDiffAt (hV.mem_nhds hx)).lieBracket_vectorField
      (hfp.contDiffAt (hV.mem_nhds hx)) le_rfl).contDiffWithinAt

private theorem continuousOn_ocfDot {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {s : Set (Fin n → ℝ)} (hg : ContinuousOn g s) :
    ContinuousOn (fun χ ↦ ocfRowC n ⬝ᵥ g χ) s := by
  have hsum : ∀ F : Finset (Fin n),
      ContinuousOn (fun χ ↦ ∑ j ∈ F, ocfRowC n j * g χ j) s := by
    intro F; induction F using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousOn_const
    | @insert a F ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuousOn_const.mul ((continuous_apply a).comp_continuousOn hg)).add ih
  exact hsum Finset.univ

/-- **Section 2 Lemma 1**: on an open set `U ⊆ ℝⁿ` (`n > 0`), a smooth
single-output nonlinear system `(f, h)` is locally transformable into Observer Canonical Form
(`IsTransformableToOCF n f h U`) if and only if `(f, h)` has full observability rank on `U`
(`HasFullObservabilityRank n f h U`) and the recursive Lie-bracket vector fields
`generalTauVec n f h k` (`0 ≤ k < n`) commute pairwise on `U`. -/
theorem lem_ocf_iff_observability_and_commuting {n : ℕ} (hn : 0 < n)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    {h : (Fin n → ℝ) → ℝ} (hh : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h U) :
    IsTransformableToOCF n f h U ↔
      HasFullObservabilityRank n f h U ∧
      ∀ i j : Fin n, ∀ χ ∈ U,
        VectorField.lieBracket ℝ (generalTauVec n f h i.val) (generalTauVec n f h j.val) χ = 0 := by
  constructor
  · intro hOCF
    rw [isTransformableToOCF_def] at hOCF
    have hObs : HasFullObservabilityRank n f h U := by
      rw [hasFullObservabilityRank_def]
      intro χ₀ hχ₀
      obtain ⟨Φ, α, hχ₀_Φ, _, hΦ, hΦ_symm, hα, hpush, hout⟩ := hOCF χ₀ hχ₀
      let y₀ : ℝ := ocfRowC n ⬝ᵥ Φ χ₀
      have hy₀_nhds : ((fun z : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ z) '' Φ.target) ∈ nhds y₀ := by
        let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        let lift : ℝ → Fin n → ℝ := fun s ↦ Φ χ₀ + Pi.single last (s - y₀)
        have hlift_cont : Continuous lift :=
          continuous_const.add
            ((continuous_pi fun j ↦ by
              simp only [Function.update_apply, Pi.zero_apply]
              split_ifs
              · exact continuous_id
              · exact continuous_const).comp
              ((continuous_id (X := ℝ)).sub continuous_const))
        have hlift_0 : lift y₀ = Φ χ₀ := by simp [lift]
        refine Filter.mem_of_superset
          (hlift_cont.continuousAt.preimage_mem_nhds
            (by rw [hlift_0]; exact Φ.open_target.mem_nhds (Φ.map_source hχ₀_Φ))) ?_
        intro s hs
        refine ⟨lift s, hs, ?_⟩
        dsimp [lift]
        rw [dotProduct_add, dotProduct_single]
        simp only [y₀, last, ocfRowC_apply, Nat.sub_add_cancel hn, ↓reduceIte]
        ring
      obtain ⟨ρ, hρ, hball_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hy₀_nhds
      choose α_ext hα_ext_smooth hα_ext_eq using fun m : Fin n ↦
        exists_smooth_extension_from_ball_1d y₀ hρ ((contDiffOn_pi.mp hα m).mono hball_sub)
      let α_fn : ℝ → Fin n → ℝ := fun y m ↦ α_ext m y
      have hα_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α_fn := contDiff_pi.mpr hα_ext_smooth
      let V : Set (Fin n → ℝ) :=
        Φ.source ∩ (fun χ ↦ ocfRowC n ⬝ᵥ Φ χ) ⁻¹' Metric.ball y₀ (ρ / 4)
      have hV_open : IsOpen V :=
        (continuousOn_ocfDot Φ.continuousOn_toFun).isOpen_inter_preimage
          Φ.open_source Metric.isOpen_ball
      have hχ₀_V : χ₀ ∈ V := ⟨hχ₀_Φ, Metric.mem_ball_self (by positivity)⟩
      have hiter_eq : ∀ (r : ℕ) (χ : Fin n → ℝ), χ ∈ V →
          iterLieDeriv r f h χ =
            iterLieDeriv r (ocfVectorField n α_fn) (fun z ↦ ocfRowC n ⬝ᵥ z) (Φ χ) := by
        intro r; induction r with
        | zero => intro χ hχ; rw [iterLieDeriv_zero, iterLieDeriv_zero]; exact hout χ hχ.1
        | succ r ih =>
          intro χ hχ
          rw [iterLieDeriv_succ, iterLieDeriv_succ, lieDeriv_def, lieDeriv_def]
          have hev : iterLieDeriv r f h =ᶠ[nhds χ]
              fun w ↦ iterLieDeriv r (ocfVectorField n α_fn) (fun z ↦ ocfRowC n ⬝ᵥ z) (Φ w) := by
            filter_upwards [hV_open.mem_nhds hχ] with w hw; exact ih w hw
          let g_r := iterLieDeriv r (ocfVectorField n α_fn) (fun z ↦ ocfRowC n ⬝ᵥ z)
          have hC_s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ z) := by
            have hsum : (fun z : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ z) =
                fun z ↦ ∑ j : Fin n, ocfRowC n j *
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) z := rfl
            rw [hsum]; exact ContDiff.sum fun j _ ↦ contDiff_const.mul
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff
          have hg_s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_r :=
            contDiff_iterLieDeriv (contDiff_ocfVectorField hα_smooth) hC_s r
          have hΦ_diff := (hΦ.contDiffAt (Φ.open_source.mem_nhds hχ.1)).differentiableAt (by simp)
          have hc := ((hg_s.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp χ
            hΦ_diff.hasFDerivAt).fderiv
          rw [hev.fderiv_eq]
          change fderiv ℝ (g_r ∘ Φ) χ (f χ) = _
          rw [hc, ContinuousLinearMap.comp_apply, hpush χ hχ.1,
            ocfVectorField_def, ocfVectorField_def]
          congr 2
          ext m
          exact (hα_ext_eq m (ocfRowC n ⬝ᵥ Φ χ) hχ.2).symm
      have hmat_prod : obsCodistributionMatrix n f h χ₀ =
          obsCodistributionMatrix n (ocfVectorField n α_fn) (fun z ↦ ocfRowC n ⬝ᵥ z) (Φ χ₀) *
            LinearMap.toMatrix' (fderiv ℝ Φ χ₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
        ext r j
        rw [obsCodistributionMatrix_apply, Matrix.mul_apply]
        have hev : iterLieDeriv r.val f h =ᶠ[nhds χ₀]
            fun w ↦ iterLieDeriv r.val (ocfVectorField n α_fn) (fun z ↦ ocfRowC n ⬝ᵥ z) (Φ w) := by
          filter_upwards [hV_open.mem_nhds hχ₀_V] with w hw; exact hiter_eq r.val w hw
        let g_r := iterLieDeriv r.val (ocfVectorField n α_fn) (fun z ↦ ocfRowC n ⬝ᵥ z)
        have hC_s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ z) := by
          have hsum : (fun z : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ z) =
              fun z ↦ ∑ m : Fin n, ocfRowC n m *
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) m) z := rfl
          rw [hsum]; exact ContDiff.sum fun m _ ↦ contDiff_const.mul
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) m).contDiff
        have hg_s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_r :=
          contDiff_iterLieDeriv (contDiff_ocfVectorField hα_smooth) hC_s r.val
        have hΦ_diff := (hΦ.contDiffAt (Φ.open_source.mem_nhds hχ₀_Φ)).differentiableAt (by simp)
        have hc := ((hg_s.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp χ₀
          hΦ_diff.hasFDerivAt).fderiv
        rw [partialCoord_def, hev.fderiv_eq]
        change fderiv ℝ (g_r ∘ Φ) χ₀ (Pi.single j 1) = _
        rw [hc, ContinuousLinearMap.comp_apply]
        let v := fderiv ℝ Φ χ₀ (Pi.single j 1)
        have hv_sum : fderiv ℝ Φ χ₀ (Pi.single j 1) =
            ∑ m : Fin n, v m • Pi.single m (1 : ℝ) := by
          ext m; simp [v, Finset.sum_apply, Pi.single_apply]
        nth_rw 1 [hv_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_smul, smul_eq_mul, ← partialCoord_def, obsCodistributionMatrix_apply,
          LinearMap.toMatrix'_apply, mul_comm]
        rfl
      rw [hmat_prod, Matrix.det_mul]
      refine mul_ne_zero (det_obsCodistributionMatrix_ocf_ne_zero hα_smooth (Φ χ₀)) ?_
      intro hdet
      obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hv0 : fderiv ℝ Φ χ₀ v = 0 := by
        ext m
        have heval := congrFun hv m
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at heval
        have hsum : fderiv ℝ Φ χ₀ v =
            fderiv ℝ Φ χ₀ (∑ j : Fin n, v j • Pi.single j (1 : ℝ)) := by
          congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hsum, map_sum, Finset.sum_apply]
        simp only [Pi.zero_apply]
        rw [← heval]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.toMatrix'_apply, mul_comm]
        rfl
      have hvinj := congrArg (fderiv ℝ Φ.symm (Φ χ₀)) hv0
      rw [openPartialHomeomorph_fderiv_symm_left hΦ hΦ_symm hχ₀_Φ, map_zero] at hvinj
      exact hv_ne hvinj
    refine ⟨hObs, ?_⟩
    intro i j χ₀ hχ₀
    obtain ⟨Ψ, hΨ_eq, hχ₀_Ψ, hΨ_sub, hΨ, hΨ_symm⟩ :=
      exists_obsTransform_chart hU hf hh hObs hχ₀
    obtain ⟨Φ, α, hχ₀_Φ, _, hΦ, hΦ_symm, hα, hpush, hout⟩ := hOCF χ₀ hχ₀
    let y₀ : ℝ := ocfRowC n ⬝ᵥ Φ χ₀
    have hy₀_nhds : ((fun z : Fin n → ℝ ↦ ocfRowC n ⬝ᵥ z) '' Φ.target) ∈ nhds y₀ := by
      let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      let lift : ℝ → Fin n → ℝ := fun s ↦ Φ χ₀ + Pi.single last (s - y₀)
      have hlift_cont : Continuous lift :=
        continuous_const.add
          ((continuous_pi fun q ↦ by
            simp only [Function.update_apply, Pi.zero_apply]
            split_ifs
            · exact continuous_id
            · exact continuous_const).comp
            ((continuous_id (X := ℝ)).sub continuous_const))
      have hlift_0 : lift y₀ = Φ χ₀ := by simp [lift]
      refine Filter.mem_of_superset
        (hlift_cont.continuousAt.preimage_mem_nhds
          (by rw [hlift_0]; exact Φ.open_target.mem_nhds (Φ.map_source hχ₀_Φ))) ?_
      intro s hs
      refine ⟨lift s, hs, ?_⟩
      dsimp [lift]
      rw [dotProduct_add, dotProduct_single]
      simp only [y₀, last, ocfRowC_apply, Nat.sub_add_cancel hn, ↓reduceIte]
      ring
    obtain ⟨ρ, hρ, hball_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hy₀_nhds
    choose α_ext hα_ext_smooth hα_ext_eq using fun m : Fin n ↦
      exists_smooth_extension_from_ball_1d y₀ hρ ((contDiffOn_pi.mp hα m).mono hball_sub)
    let α_fn : ℝ → Fin n → ℝ := fun y m ↦ α_ext m y
    have hα_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α_fn := contDiff_pi.mpr hα_ext_smooth
    let W : Set (Fin n → ℝ) :=
      Ψ.source ∩ Φ.source ∩ (fun χ ↦ ocfRowC n ⬝ᵥ Φ χ) ⁻¹' Metric.ball y₀ (ρ / 4)
    have hW_open : IsOpen W := by
      have h1 : IsOpen (Φ.source ∩ (fun χ ↦ ocfRowC n ⬝ᵥ Φ χ) ⁻¹' Metric.ball y₀ (ρ / 4)) :=
        (continuousOn_ocfDot Φ.continuousOn_toFun).isOpen_inter_preimage
          Φ.open_source Metric.isOpen_ball
      have hW_eq : W =
          Ψ.source ∩ (Φ.source ∩ (fun χ ↦ ocfRowC n ⬝ᵥ Φ χ) ⁻¹' Metric.ball y₀ (ρ / 4)) := by
        ext χ; simp [W, and_assoc]
      rw [hW_eq]
      exact Ψ.open_source.inter h1
    have hχ₀_W : χ₀ ∈ W := ⟨⟨hχ₀_Ψ, hχ₀_Φ⟩, Metric.mem_ball_self (by positivity)⟩
    let Φ₁ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) := Φ.restrOpen W hW_open
    have hΦ₁_src : Φ₁.source = W := by ext χ; simp [Φ₁, W]; tauto
    let Θ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) := Ψ.symm.trans Φ₁
    have hΨχ₀_Θ : Ψ χ₀ ∈ Θ.source := by
      rw [OpenPartialHomeomorph.trans_source, hΦ₁_src]
      refine ⟨Ψ.map_source hχ₀_Ψ, ?_⟩
      change Ψ.symm (Ψ χ₀) ∈ W
      rw [Ψ.left_inv hχ₀_Ψ]
      exact hχ₀_W
    have hΘ_src_sub : Θ.source ⊆ Ψ.target := by
      intro x hx
      rw [OpenPartialHomeomorph.trans_source] at hx
      exact hx.1
    have hΘ_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ Θ.source := by
      have hΦ₁_sub : Φ₁.source ⊆ Φ.source := by rw [hΦ₁_src]; exact fun _ h ↦ h.1.2
      exact (hΦ.mono hΦ₁_sub).comp (hΨ_symm.mono hΘ_src_sub)
        (fun x hx ↦ (OpenPartialHomeomorph.trans_source Ψ.symm Φ₁ ▸ hx).2)
    have hΘ_tgt_mem : ∀ z ∈ Θ.target, z ∈ Φ₁.target ∧ Φ₁.symm z ∈ Ψ.source := by
      intro z hz
      rw [OpenPartialHomeomorph.trans_target] at hz
      exact hz
    have hΘ_tgt_sub : Θ.target ⊆ Φ.target := by
      intro z hz
      have hz_sym : Φ₁.symm z ∈ W := hΦ₁_src ▸ Φ₁.map_target (hΘ_tgt_mem z hz).1
      rw [← Φ₁.right_inv (hΘ_tgt_mem z hz).1]
      exact Φ.map_source hz_sym.1.2
    have hΘ_symm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ.symm Θ.target := by
      have hΘ_symm_fn : (Θ.symm : (Fin n → ℝ) → (Fin n → ℝ)) = Ψ ∘ Φ₁.symm := rfl
      rw [hΘ_symm_fn]
      exact hΨ.comp (hΦ_symm.mono hΘ_tgt_sub) (fun z hz ↦ (hΘ_tgt_mem z hz).2)
    have hconj := obsTransform_conjugates_vectorField hn (hf.mono hΨ_sub) (hh.mono hΨ_sub)
      hΨ_eq hΨ_symm
    let p : (Fin n → ℝ) → ℝ := fun x ↦ iterLieDeriv n f h (Ψ.symm x)
    have hpush_Θ : ∀ x ∈ Θ.source,
        fderiv ℝ Θ x (observerVectorField n p x) = ocfVectorField n α_fn (Θ x) := by
      intro x hx
      rw [OpenPartialHomeomorph.trans_source, hΦ₁_src] at hx
      have hΨs_diff := (hΨ_symm.contDiffAt (Ψ.open_target.mem_nhds hx.1)).differentiableAt (by simp)
      have hΦ_diff := (hΦ.contDiffAt (Φ.open_source.mem_nhds hx.2.1.2)).differentiableAt (by simp)
      have hc := (hΦ_diff.hasFDerivAt.comp x hΨs_diff.hasFDerivAt).fderiv
      change fderiv ℝ (Φ ∘ Ψ.symm) x (observerVectorField n p x) = _
      rw [hc, ContinuousLinearMap.comp_apply]
      have hobs_rw : observerVectorField n p x =
          observerVectorField n (fun y ↦ iterLieDeriv n f h (Ψ.symm y)) (Ψ (Ψ.symm x)) :=
        congrArg (observerVectorField n p) (Ψ.right_inv hx.1).symm
      have hsym_x : fderiv ℝ Ψ.symm x = fderiv ℝ Ψ.symm (Ψ (Ψ.symm x)) :=
        congrArg (fderiv ℝ Ψ.symm) (Ψ.right_inv hx.1).symm
      rw [hobs_rw, ← hconj.2.1 (Ψ.symm x) hx.2.1.1, hsym_x,
        openPartialHomeomorph_fderiv_symm_left hΨ hΨ_symm hx.2.1.1,
        hpush (Ψ.symm x) hx.2.1.2, ocfVectorField_def, ocfVectorField_def]
      congr 2
      ext m
      exact (hα_ext_eq m (ocfRowC n ⬝ᵥ Φ (Ψ.symm x)) hx.2.2).symm
    have hout_Θ : ∀ x ∈ Θ.source, x ⟨0, hn⟩ = ocfRowC n ⬝ᵥ Θ x := by
      intro x hx
      rw [OpenPartialHomeomorph.trans_source, hΦ₁_src] at hx
      have h1 := hout (Ψ.symm x) hx.2.1.2
      have h2 := hconj.2.2 (Ψ.symm x) hx.2.1.1
      rw [Ψ.right_inv hx.1] at h2
      rw [← h2, h1]; rfl
    have hpb := pullback_ocf_frame_eq_observerTauVec hn hα_smooth hΘ_smooth hΘ_symm
      (hconj.1.mono hΘ_src_sub) hpush_Θ hout_Θ
    have hobs_comm : VectorField.lieBracket ℝ
        (observerTauVec n p i.val) (observerTauVec n p j.val) (Ψ χ₀) = 0 := by
      have hpush_i : ∀ x ∈ Θ.source,
          fderiv ℝ Θ x (observerTauVec n p i.val x) = Pi.single i 1 := by
        intro x hx
        rw [← hpb i.val i.isLt x hx, openPartialHomeomorph_fderiv_symm_right hΘ_smooth hΘ_symm hx]
      have hpush_j : ∀ x ∈ Θ.source,
          fderiv ℝ Θ x (observerTauVec n p j.val x) = Pi.single j 1 := by
        intro x hx
        rw [← hpb j.val j.isLt x hx, openPartialHomeomorph_fderiv_symm_right hΘ_smooth hΘ_symm hx]
      have hbr := fderiv_lieBracket_of_pushforward hΘ_smooth hΘ_symm hΨχ₀_Θ
        (contDiff_const.contDiffAt) (contDiff_const.contDiffAt) hpush_i hpush_j
      have hbr0 : VectorField.lieBracket ℝ (fun _ : Fin n → ℝ ↦ Pi.single i (1 : ℝ))
          (fun _ : Fin n → ℝ ↦ Pi.single j (1 : ℝ)) (Θ (Ψ χ₀)) = 0 := by
        rw [VectorField.lieBracket_eq]; dsimp only
        rw [fderiv_const_apply, fderiv_const_apply]; simp
      rw [hbr0] at hbr
      have hinv := congrArg (fderiv ℝ Θ.symm (Θ (Ψ χ₀))) hbr
      rw [openPartialHomeomorph_fderiv_symm_left hΘ_smooth hΘ_symm hΨχ₀_Θ, map_zero] at hinv
      exact hinv
    have htau_push := obsTransform_pushforward_generalTauVec hn hU hf hh hObs hΨ_eq hΨ_sub
      hΨ hΨ_symm
    have hbr_push := fderiv_lieBracket_of_pushforward hΨ hΨ_symm hχ₀_Ψ
      ((contDiff_observerTauVec_on hconj.1 Ψ.open_target i.val).contDiffAt
        (Ψ.open_target.mem_nhds (Ψ.map_source hχ₀_Ψ)))
      ((contDiff_observerTauVec_on hconj.1 Ψ.open_target j.val).contDiffAt
        (Ψ.open_target.mem_nhds (Ψ.map_source hχ₀_Ψ)))
      (htau_push i.val) (htau_push j.val)
    rw [hobs_comm] at hbr_push
    have hinv := congrArg (fderiv ℝ Ψ.symm (Ψ χ₀)) hbr_push
    rw [openPartialHomeomorph_fderiv_symm_left hΨ hΨ_symm hχ₀_Ψ, map_zero] at hinv
    exact hinv
  · rintro ⟨hObs, hComm⟩
    rw [isTransformableToOCF_def]
    intro χ₀ hχ₀
    obtain ⟨Ψ, hΨ_eq, hχ₀_Ψ, hΨ_sub, hΨ, hΨ_symm⟩ :=
      exists_obsTransform_chart hU hf hh hObs hχ₀
    have hconj := obsTransform_conjugates_vectorField hn (hf.mono hΨ_sub) (hh.mono hΨ_sub)
      hΨ_eq hΨ_symm
    let p : (Fin n → ℝ) → ℝ := fun x ↦ iterLieDeriv n f h (Ψ.symm x)
    have htau_push := obsTransform_pushforward_generalTauVec hn hU hf hh hObs hΨ_eq hΨ_sub
      hΨ hΨ_symm
    have hobs_comm : ∀ i j : Fin n, ∀ x ∈ Ψ.target,
        VectorField.lieBracket ℝ (observerTauVec n p i.val) (observerTauVec n p j.val) x = 0 := by
      intro i j x hx
      have hbr := fderiv_lieBracket_of_pushforward hΨ hΨ_symm (Ψ.map_target hx)
        ((contDiff_observerTauVec_on hconj.1 Ψ.open_target i.val).contDiffAt
          (by rw [Ψ.right_inv hx]; exact Ψ.open_target.mem_nhds hx))
        ((contDiff_observerTauVec_on hconj.1 Ψ.open_target j.val).contDiffAt
          (by rw [Ψ.right_inv hx]; exact Ψ.open_target.mem_nhds hx))
        (htau_push i.val) (htau_push j.val)
      rw [hComm i j (Ψ.symm x) (hΨ_sub (Ψ.map_target hx)), map_zero, Ψ.right_inv hx] at hbr
      exact hbr.symm
    have hPH := (thm_lieBracket_commute_iff_pascalHessian hn Ψ.open_target hconj.1).mp hobs_comm
    obtain ⟨ρ, hρ, hball_tgt⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (Ψ.open_target.mem_nhds (Ψ.map_source hχ₀_Ψ))
    obtain ⟨p_ext, hp_ext_smooth, hp_ext_eq⟩ :=
      exists_smooth_extension_from_ball (Ψ χ₀) hρ (hconj.1.mono hball_tgt)
    have hPH_ball : SatisfiesPascalHessian n p_ext (Metric.ball (Ψ χ₀) (ρ / 4)) := by
      rw [satisfiesPascalHessian_def] at hPH ⊢
      intro x hx a b
      have hsec : ∀ u v : Fin n, secondPartialCoord u v p_ext x = secondPartialCoord u v p x := by
        intro u v
        have hev_v : partialCoord v p_ext =ᶠ[nhds x] partialCoord v p := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
          have hev_y : p_ext =ᶠ[nhds y] p :=
            Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ hp_ext_eq z hz
          rw [partialCoord_def, partialCoord_def, hev_y.fderiv_eq]
        rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def, partialCoord_def,
          hev_v.fderiv_eq]
      have hx_tgt : x ∈ Ψ.target := hball_tgt (Metric.mem_ball.mpr
        (by have := Metric.mem_ball.mp hx; linarith))
      have h1 := hPH x hx_tgt a b
      split_ifs at h1 ⊢ with h
      · rw [hsec a b, hsec ⟨0, by omega⟩ ⟨a.val + b.val, h⟩, h1]
      · rw [hsec a b, h1]
    obtain ⟨B, hB_smooth, hp_ext_sum⟩ :=
      exists_local_fms_decomposition_of_pascalHessian hn (by positivity : 0 < ρ / 4)
        hp_ext_smooth hPH_ball
    have hp_ball_sum : ∀ x ∈ Metric.ball (Ψ χ₀) (ρ / 4),
        p x = ∑ r : Fin n, iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩)) x := by
      intro x hx
      dsimp [p]
      rw [← hp_ext_eq x hx, hp_ext_sum x hx]
    obtain ⟨Φ_ocf, hΨχ₀_ocf, hΦ_ocf_sub, _, hΦ_ocf, hΦ_ocf_symm, _, hpush_ocf, hout_ocf⟩ :=
      exists_fmsToOcfLocalHomeomorph hn Metric.isOpen_ball isOpen_univ
        (fun r ↦ (hB_smooth r).contDiffOn) hp_ball_sum
        (Metric.mem_ball_self (by positivity : 0 < ρ / 4)) (Set.mem_univ _)
    let Φ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) := Ψ.trans Φ_ocf
    have hΦ_src_sub : Φ.source ⊆ Ψ.source := fun χ hχ ↦
      (OpenPartialHomeomorph.trans_source Ψ Φ_ocf ▸ hχ).1
    have hΦ_tgt_mem : ∀ z ∈ Φ.target, z ∈ Φ_ocf.target ∧ Φ_ocf.symm z ∈ Ψ.target := by
      intro z hz
      rw [OpenPartialHomeomorph.trans_target] at hz
      exact hz
    refine ⟨Φ, fun y r ↦ B r y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hχ₀_Ψ, hΨχ₀_ocf⟩
    · exact hΦ_src_sub.trans hΨ_sub
    · exact hΦ_ocf.comp (hΨ.mono hΦ_src_sub)
        (fun χ hχ ↦ (OpenPartialHomeomorph.trans_source Ψ Φ_ocf ▸ hχ).2)
    · have hΦ_symm_fn : (Φ.symm : (Fin n → ℝ) → (Fin n → ℝ)) = Ψ.symm ∘ Φ_ocf.symm := rfl
      rw [hΦ_symm_fn]
      exact hΨ_symm.comp (hΦ_ocf_symm.mono fun z hz ↦ (hΦ_tgt_mem z hz).1)
        (fun z hz ↦ (hΦ_tgt_mem z hz).2)
    · exact (contDiff_pi.mpr hB_smooth).contDiffOn
    · intro χ hχ
      rw [OpenPartialHomeomorph.trans_source] at hχ
      have hΨ_diff := (hΨ.contDiffAt (Ψ.open_source.mem_nhds hχ.1)).differentiableAt (by simp)
      have hΦo_diff :=
        (hΦ_ocf.contDiffAt (Φ_ocf.open_source.mem_nhds hχ.2)).differentiableAt (by simp)
      have hc := (hΦo_diff.hasFDerivAt.comp χ hΨ_diff.hasFDerivAt).fderiv
      change fderiv ℝ (Φ_ocf ∘ Ψ) χ (f χ) = _
      rw [hc, ContinuousLinearMap.comp_apply, hconj.2.1 χ hχ.1, hpush_ocf (Ψ χ) hχ.2]
      rfl
    · intro χ hχ
      rw [OpenPartialHomeomorph.trans_source] at hχ
      rw [hconj.2.2 χ hχ.1, hout_ocf (Ψ χ) hχ.2]
      rfl

/-- **Section 3.3 Theorem 2**: on an open set `U ⊆ ℝⁿ` (`n > 0`), a smooth
single-output nonlinear system `(f, h)` is locally transformable into Observer Canonical Form
(`IsTransformableToOCF n f h U`) if and only if `(f, h)` has full observability rank on `U`
(`HasFullObservabilityRank n f h U`) and around every `χ₀ ∈ U`, on the local observability chart
`Ψ` (`Ψ χ = obsTransformMap n f h χ`), the observer-form nonlinearity
`p x = iterLieDeriv n f h (Ψ.symm x)` satisfies the Pascal--Hessian condition
(`SatisfiesPascalHessian n p Ψ.target`). -/
theorem thm_general_system_ocf_iff_pascalHessian {n : ℕ} (hn : 0 < n)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    {h : (Fin n → ℝ) → ℝ} (hh : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h U) :
    IsTransformableToOCF n f h U ↔
      HasFullObservabilityRank n f h U ∧
      ∀ χ₀ ∈ U, ∃ Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
        χ₀ ∈ Ψ.source ∧
        Ψ.source ⊆ U ∧
        (∀ χ ∈ Ψ.source, Ψ χ = obsTransformMap n f h χ) ∧
        SatisfiesPascalHessian n (fun x ↦ iterLieDeriv n f h (Ψ.symm x)) Ψ.target := by
  rw [lem_ocf_iff_observability_and_commuting hn hU hf hh]
  constructor
  · rintro ⟨hObs, hComm⟩
    refine ⟨hObs, fun χ₀ hχ₀ ↦ ?_⟩
    obtain ⟨Ψ, hΨ_eq, hχ₀_Ψ, hΨ_sub, hΨ, hΨ_symm⟩ :=
      exists_obsTransform_chart hU hf hh hObs hχ₀
    have hconj := obsTransform_conjugates_vectorField hn (hf.mono hΨ_sub) (hh.mono hΨ_sub)
      hΨ_eq hΨ_symm
    let p : (Fin n → ℝ) → ℝ := fun x ↦ iterLieDeriv n f h (Ψ.symm x)
    have htau_push := obsTransform_pushforward_generalTauVec hn hU hf hh hObs hΨ_eq hΨ_sub
      hΨ hΨ_symm
    have hobs_comm : ∀ i j : Fin n, ∀ x ∈ Ψ.target,
        VectorField.lieBracket ℝ (observerTauVec n p i.val) (observerTauVec n p j.val) x = 0 := by
      intro i j x hx
      have hbr := fderiv_lieBracket_of_pushforward hΨ hΨ_symm (Ψ.map_target hx)
        ((contDiff_observerTauVec_on hconj.1 Ψ.open_target i.val).contDiffAt
          (by rw [Ψ.right_inv hx]; exact Ψ.open_target.mem_nhds hx))
        ((contDiff_observerTauVec_on hconj.1 Ψ.open_target j.val).contDiffAt
          (by rw [Ψ.right_inv hx]; exact Ψ.open_target.mem_nhds hx))
        (htau_push i.val) (htau_push j.val)
      rw [hComm i j (Ψ.symm x) (hΨ_sub (Ψ.map_target hx)), map_zero, Ψ.right_inv hx] at hbr
      exact hbr.symm
    refine ⟨Ψ, hχ₀_Ψ, hΨ_sub, fun χ _ ↦ by rw [hΨ_eq], ?_⟩
    exact (thm_lieBracket_commute_iff_pascalHessian hn Ψ.open_target hconj.1).mp hobs_comm
  · rintro ⟨hObs, hCharts⟩
    refine ⟨hObs, fun i j χ₀ hχ₀ ↦ ?_⟩
    obtain ⟨Ψ, hχ₀_Ψ, hΨ_sub, hΨ_on, hPH⟩ := hCharts χ₀ hχ₀
    obtain ⟨Ψ', hΨ'_eq, hχ₀_Ψ', hΨ'_sub, hΨ', hΨ'_symm⟩ :=
      exists_obsTransform_chart hU hf hh hObs hχ₀
    let W : Set (Fin n → ℝ) := Ψ.source ∩ Ψ'.source
    have hW_open : IsOpen W := Ψ.open_source.inter Ψ'.open_source
    have hχ₀_W : χ₀ ∈ W := ⟨hχ₀_Ψ, hχ₀_Ψ'⟩
    let Φ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) := Ψ'.restrOpen W hW_open
    have hΦ_src : Φ.source = W := by ext χ; simp [Φ, W]
    have hΦ_eq : (Φ : (Fin n → ℝ) → (Fin n → ℝ)) = obsTransformMap n f h := hΨ'_eq
    have hΦ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ Φ.source :=
      hΨ'.mono (by rw [hΦ_src]; exact Set.inter_subset_right)
    have hΦ_tgt_sub' : Φ.target ⊆ Ψ'.target := by
      intro z hz
      have hm : Φ.symm z ∈ W := hΦ_src ▸ Φ.map_target hz
      rw [← Φ.right_inv hz]
      exact Ψ'.map_source hm.2
    have hΦ_symm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ.symm Φ.target :=
      hΨ'_symm.mono hΦ_tgt_sub'
    have hconj := obsTransform_conjugates_vectorField hn
      (hf.mono (by rw [hΦ_src]; exact Set.inter_subset_right.trans hΨ'_sub))
      (hh.mono (by rw [hΦ_src]; exact Set.inter_subset_right.trans hΨ'_sub)) hΦ_eq hΦ_symm
    let p : (Fin n → ℝ) → ℝ := fun x ↦ iterLieDeriv n f h (Φ.symm x)
    have hΦ_tgt_sub : Φ.target ⊆ Ψ.target := by
      intro x hx
      have hmem : Φ.symm x ∈ W := hΦ_src ▸ Φ.map_target hx
      have heq_x : Ψ (Φ.symm x) = x := by
        rw [hΨ_on _ hmem.1, ← hΦ_eq]
        exact Φ.right_inv hx
      rw [← heq_x]
      exact Ψ.map_source hmem.1
    have hPH_Φ : SatisfiesPascalHessian n p Φ.target := by
      rw [satisfiesPascalHessian_def] at hPH ⊢
      intro x hx a b
      have hp_eq : ∀ y ∈ Φ.target,
          p y = iterLieDeriv n f h (Ψ.symm y) := by
        intro y hy
        have hmem : Φ.symm y ∈ W := hΦ_src ▸ Φ.map_target hy
        have heq_y : Ψ (Φ.symm y) = y := by
          rw [hΨ_on _ hmem.1, ← hΦ_eq]
          exact Φ.right_inv hy
        dsimp [p]
        nth_rw 2 [← heq_y]
        rw [Ψ.left_inv hmem.1]
      have hsec : ∀ u v : Fin n,
          secondPartialCoord u v p x =
            secondPartialCoord u v (fun y ↦ iterLieDeriv n f h (Ψ.symm y)) x := by
        intro u v
        have hev_v : partialCoord v p =ᶠ[nhds x]
            partialCoord v (fun y ↦ iterLieDeriv n f h (Ψ.symm y)) := by
          filter_upwards [Φ.open_target.mem_nhds hx] with y hy
          have hev_y : p =ᶠ[nhds y] fun z ↦ iterLieDeriv n f h (Ψ.symm z) :=
            Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hy) fun z hz ↦ hp_eq z hz
          rw [partialCoord_def, partialCoord_def, hev_y.fderiv_eq]
        rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def, partialCoord_def,
          hev_v.fderiv_eq]
      have h1 := hPH x (hΦ_tgt_sub hx) a b
      split_ifs at h1 ⊢ with h
      · rw [hsec a b, hsec ⟨0, by omega⟩ ⟨a.val + b.val, h⟩, h1]
      · rw [hsec a b, h1]
    have hobs_comm := (thm_lieBracket_commute_iff_pascalHessian hn Φ.open_target hconj.1).mpr hPH_Φ
    have htau_push := obsTransform_pushforward_generalTauVec hn hU hf hh hObs hΦ_eq
      ((by rw [hΦ_src]; exact Set.inter_subset_right.trans hΨ'_sub) : Φ.source ⊆ U)
      hΦ hΦ_symm
    have hχ₀_Φ : χ₀ ∈ Φ.source := by rw [hΦ_src]; exact hχ₀_W
    have hbr_push := fderiv_lieBracket_of_pushforward hΦ hΦ_symm hχ₀_Φ
      ((contDiff_observerTauVec_on hconj.1 Φ.open_target i.val).contDiffAt
        (Φ.open_target.mem_nhds (Φ.map_source hχ₀_Φ)))
      ((contDiff_observerTauVec_on hconj.1 Φ.open_target j.val).contDiffAt
        (Φ.open_target.mem_nhds (Φ.map_source hχ₀_Φ)))
      (htau_push i.val) (htau_push j.val)
    rw [hobs_comm i j (Φ χ₀) (Φ.map_source hχ₀_Φ)] at hbr_push
    have hinv := congrArg (fderiv ℝ Φ.symm (Φ χ₀)) hbr_push
    rw [openPartialHomeomorph_fderiv_symm_left hΦ hΦ_symm hχ₀_Φ, map_zero] at hinv
    exact hinv

end Papers.arxiv_2608_18804
