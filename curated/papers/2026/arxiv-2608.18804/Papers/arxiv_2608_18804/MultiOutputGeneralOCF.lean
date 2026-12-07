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

public import Papers.arxiv_2608_18804.MultiOutputObsChart

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Multi-Output General OCF Equivalence and Repaired Appendix C Criterion

Formalizes the repaired Appendix C necessary and sufficient criterion for transformability of
general equal-observability-index multi-output nonlinear systems `(f, h)` (`n = ω * v`) into
Kronecker-structured multi-output Observer Canonical Form (`IsTransformableToMultiOCF`), closes
the full OCF characterization of Theorem 3 (`thm:PHm`) for multi-output observer systems, and
proves the multi-output general-system Pascal--Hessian characterization (`thm:gene` multi-output
analog).

## Main declarations

- `Papers.arxiv_2608_18804.lem_multi_ocf_iff_observability_and_commuting`: repaired Appendix C
  (`app3`, line 1128) characterization `IsTransformableToMultiOCF ω v f h U ↔
  HasFullMultiObservabilityRank ω v hv f h U ∧ ∀ i j k m, ∀ χ ∈ U, [τ_{i,k}, τ_{j,m}](χ) = 0`.
- `Papers.arxiv_2608_18804.thm_multiObserver_ocf_iff_pascalHessian`: full OCF transformability
  equivalence `IsTransformableToMultiOCF ↔ SatisfiesMultiPascalHessian` closing `thm:PHm`.
- `Papers.arxiv_2608_18804.thm_multiPascalHessian_iff_fms_and_ocf`: combined Theorem 3 (`thm:PHm`)
  three-way equivalence between `IsFullyMeasuredMultiOutput`, `SatisfiesMultiPascalHessian`, and
  `IsTransformableToMultiOCF`.
- `Papers.arxiv_2608_18804.thm_general_multi_system_ocf_iff_pascalHessian`: general multi-output
  characterization via local observability charts and `SatisfiesMultiPascalHessian`.

## Source correspondence

- `FMCF_arXiv.tex` §4 (`thm:PHm`, line 720) and Appendix C (`app3`, line 1128 repair).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix Topology

private lemma continuousOn_multiOcfDot {ω v : ℕ}
    {g : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)} {s : Set (Fin (ω * v) → ℝ)}
    (hg : ContinuousOn g s) :
    ContinuousOn (fun χ ↦ multiOcfMatrixC ω v *ᵥ g χ) s := by
  let L_C : (Fin (ω * v) → ℝ) →L[ℝ] (Fin ω → ℝ) :=
    (multiOcfMatrixC ω v).toLin'.toContinuousLinearMap
  exact L_C.continuous.comp_continuousOn hg

private lemma contDiff_multiOcfDot_vec {ω v : ℕ} (a : Fin ω) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : Fin (ω * v) → ℝ ↦ (multiOcfMatrixC ω v *ᵥ z) a) := by
  have hsum : (fun z : Fin (ω * v) → ℝ ↦ (multiOcfMatrixC ω v *ᵥ z) a) =
      fun z ↦ ∑ j : Fin (ω * v), multiOcfMatrixC ω v a j *
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) j) z := rfl
  rw [hsum]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) j).contDiff

private lemma multiOcfMatrixC_mulVec_single_last {ω v : ℕ} (hv : 0 < v) (a : Fin ω) :
    multiOcfMatrixC ω v *ᵥ
      Pi.single ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩
        (1 : ℝ) = Pi.single a (1 : ℝ) := by
  let last_a : Fin (ω * v) :=
    ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩
  ext b
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single last_a]
  · change multiOcfMatrixC ω v b last_a * (Pi.single last_a (1 : ℝ) : Fin (ω * v) → ℝ) last_a =
      (Pi.single a (1 : ℝ) : Fin ω → ℝ) b
    rw [multiOcfMatrixC_apply, Pi.single_apply, Pi.single_apply]
    have hdiv : last_a.val / v = a.val := block_div_eq hv (Nat.sub_lt hv Nat.one_pos)
    have hmod : last_a.val % v = v - 1 := block_mod_eq a.val (Nat.sub_lt hv Nat.one_pos)
    have hcond : last_a.val / v = b.val ∧ last_a.val % v + 1 = v ↔ b = a := by
      rw [hdiv, hmod]
      constructor
      · rintro ⟨hab, _⟩; exact Fin.ext hab.symm
      · intro hab; rw [hab]; exact ⟨rfl, by omega⟩
    by_cases hba : b = a
    · have h1 : last_a.val / v = b.val ∧ last_a.val % v + 1 = v := hcond.mpr hba
      simp [hba, h1]
    · have hne : ¬ (last_a.val / v = b.val ∧ last_a.val % v + 1 = v) := by
        intro h; exact hba (hcond.mp h)
      simp [hba, hne]
  · intro j _ hne
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma multiOcf_image_mem_nhds {ω v : ℕ} (hv : 0 < v)
    {Φ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ)}
    {χ₀ : Fin (ω * v) → ℝ} (hχ₀ : χ₀ ∈ Φ.source) :
    ((fun z : Fin (ω * v) → ℝ ↦ multiOcfMatrixC ω v *ᵥ z) '' Φ.target) ∈
      𝓝 (multiOcfMatrixC ω v *ᵥ Φ χ₀) := by
  let y₀ : Fin ω → ℝ := multiOcfMatrixC ω v *ᵥ Φ χ₀
  let lift : (Fin ω → ℝ) → (Fin (ω * v) → ℝ) := fun s ↦
    Φ χ₀ + ∑ a : Fin ω, (s a - y₀ a) •
      Pi.single ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩
        (1 : ℝ)
  have hlift_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) lift :=
    contDiff_const.add (ContDiff.sum fun (a : Fin ω) _ ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ω ↦ ℝ) a).contDiff.sub
        contDiff_const).smul contDiff_const))
  have hlift_cont : Continuous lift := hlift_cd.continuous
  have hlift_0 : lift y₀ = Φ χ₀ := by simp [lift]
  refine Filter.mem_of_superset
    (hlift_cont.continuousAt.preimage_mem_nhds
      (by rw [hlift_0]; exact Φ.open_target.mem_nhds (Φ.map_source hχ₀))) ?_
  intro s hs
  refine ⟨lift s, hs, ?_⟩
  let L_C : (Fin (ω * v) → ℝ) →L[ℝ] (Fin ω → ℝ) :=
    (multiOcfMatrixC ω v).toLin'.toContinuousLinearMap
  change L_C (lift s) = s
  dsimp only [lift]
  rw [map_add, map_sum]
  have hterm : ∀ a : Fin ω,
      L_C ((s a - y₀ a) •
        Pi.single ⟨v * a.val + (v - 1), block_offset_lt a.isLt (Nat.sub_lt hv Nat.one_pos)⟩
          (1 : ℝ)) = (s a - y₀ a) • Pi.single a (1 : ℝ) := by
    intro a
    rw [map_smul]
    congr 1
    exact multiOcfMatrixC_mulVec_single_last hv a
  simp_rw [hterm]
  ext b
  rw [Pi.add_apply, Finset.sum_apply]
  change y₀ b + ∑ a : Fin ω, ((s a - y₀ a) • Pi.single a (1 : ℝ)) b = s b
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ b]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

private lemma satisfiesMultiPascalHessian_congr_chart {ω v : ℕ} (hv : 0 < v)
    {p₁ p₂ : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    {V₁ V₂ : Set (Fin (ω * v) → ℝ)} (hV₁ : IsOpen V₁) (hsub : V₁ ⊆ V₂)
    (heq : ∀ a, ∀ x ∈ V₁, p₁ a x = p₂ a x)
    (hPH : SatisfiesMultiPascalHessian ω v hv p₂ V₂) :
    SatisfiesMultiPascalHessian ω v hv p₁ V₁ := by
  rw [satisfiesMultiPascalHessian_def] at hPH ⊢
  intro a x hx i j
  have hsec : ∀ α β : Fin (ω * v),
      secondPartialCoord α β (p₁ a) x = secondPartialCoord α β (p₂ a) x := by
    intro α β
    have hev_β : partialCoord β (p₁ a) =ᶠ[𝓝 x] partialCoord β (p₂ a) := by
      filter_upwards [hV₁.mem_nhds hx] with y hy
      have hev_y : p₁ a =ᶠ[𝓝 y] p₂ a :=
        Filter.eventuallyEq_of_mem (hV₁.mem_nhds hy) fun z hz ↦ heq a z hz
      rw [partialCoord_def, partialCoord_def, hev_y.fderiv_eq]
    rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def, partialCoord_def,
      hev_β.fderiv_eq]
  have h1 := hPH a x (hsub hx) i j
  dsimp only at h1 ⊢
  split_ifs at h1 ⊢ with h
  · rw [hsec i j, hsec _ _, h1]
  · rw [hsec i j, h1]

/-- **Repaired Appendix C Multi-Output OCF Criterion (`app3`, `FMCF_arXiv.tex:1128`)**: on an
open set `U ⊆ ℝ^{ω v}` (`0 < v`), a smooth multi-output system `(f, h)` is locally transformable
into Kronecker Observer Canonical Form (`IsTransformableToMultiOCF ω v f h U`) if and only if
`(f, h)` has full multi-output observability rank on `U` (`HasFullMultiObservabilityRank`) and
all recursive Lie-bracket vector fields `multiGeneralTauVec ω v hv f h i k.val` (`i : Fin ω`,
`k : Fin v`) commute pairwise across all channels and levels on `U` (with `τ_{i, 0}` uniquely
determined by the full `n × n` cross-channel orthogonality system
`multiGeneralTauVec_zero_spec`). -/
theorem lem_multi_ocf_iff_observability_and_commuting {ω v : ℕ} (hv : 0 < v)
    {U : Set (Fin (ω * v) → ℝ)} (hU : IsOpen U)
    {f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    {h : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    (hh : ∀ a, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h a) U) :
    IsTransformableToMultiOCF ω v f h U ↔
      HasFullMultiObservabilityRank ω v hv f h U ∧
      ∀ (i j : Fin ω) (k m : Fin v), ∀ χ ∈ U,
        VectorField.lieBracket ℝ
          (multiGeneralTauVec ω v hv f h i k.val)
          (multiGeneralTauVec ω v hv f h j m.val) χ = 0 := by
  constructor
  · intro hOCF
    rw [isTransformableToMultiOCF_def] at hOCF
    have hObs : HasFullMultiObservabilityRank ω v hv f h U := by
      rw [hasFullMultiObservabilityRank_def]
      intro χ₀ hχ₀
      obtain ⟨Φ, α, hχ₀_Φ, _, hΦ, hΦ_symm, hα, hpush, hout⟩ := hOCF χ₀ hχ₀
      let y₀ : Fin ω → ℝ := multiOcfMatrixC ω v *ᵥ Φ χ₀
      have hy₀_nhds := multiOcf_image_mem_nhds hv hχ₀_Φ
      obtain ⟨ρ, hρ, hball_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hy₀_nhds
      choose α_ext hα_ext_smooth hα_ext_eq using fun m : Fin (ω * v) ↦
        exists_smooth_extension_from_ball y₀ hρ ((contDiffOn_pi.mp hα m).mono hball_sub)
      let α_fn : (Fin ω → ℝ) → (Fin (ω * v) → ℝ) := fun y m ↦ α_ext m y
      have hα_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α_fn :=
        contDiff_pi.mpr hα_ext_smooth
      let V : Set (Fin (ω * v) → ℝ) :=
        Φ.source ∩ (fun χ ↦ multiOcfMatrixC ω v *ᵥ Φ χ) ⁻¹' Metric.ball y₀ (ρ / 4)
      have hV_open : IsOpen V :=
        (continuousOn_multiOcfDot Φ.continuousOn_toFun).isOpen_inter_preimage
          Φ.open_source Metric.isOpen_ball
      have hχ₀_V : χ₀ ∈ V := ⟨hχ₀_Φ, Metric.mem_ball_self (by positivity)⟩
      have hiter_eq : ∀ (a : Fin ω) (r : ℕ) (χ : Fin (ω * v) → ℝ), χ ∈ V →
          iterLieDeriv r f (h a) χ =
            iterLieDeriv r (multiOcfVectorField ω v α_fn)
              (fun z ↦ (multiOcfMatrixC ω v *ᵥ z) a) (Φ χ) := by
        intro a r; induction r with
        | zero =>
          intro χ hχ
          rw [iterLieDeriv_zero, iterLieDeriv_zero]
          exact hout χ hχ.1 a
        | succ r ih =>
          intro χ hχ
          rw [iterLieDeriv_succ, iterLieDeriv_succ, lieDeriv_def, lieDeriv_def]
          have hev : iterLieDeriv r f (h a) =ᶠ[𝓝 χ]
              fun w ↦ iterLieDeriv r (multiOcfVectorField ω v α_fn)
                (fun z ↦ (multiOcfMatrixC ω v *ᵥ z) a) (Φ w) := by
            filter_upwards [hV_open.mem_nhds hχ] with w hw
            exact ih w hw
          let g_r := iterLieDeriv r (multiOcfVectorField ω v α_fn)
            (fun z ↦ (multiOcfMatrixC ω v *ᵥ z) a)
          have hg_s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_r :=
            contDiff_iterLieDeriv (contDiff_multiOcfVectorField hα_smooth)
              (contDiff_multiOcfDot_vec a) r
          have hΦ_diff := (hΦ.contDiffAt (Φ.open_source.mem_nhds hχ.1)).differentiableAt (by simp)
          have hc := ((hg_s.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp χ
            hΦ_diff.hasFDerivAt).fderiv
          rw [hev.fderiv_eq]
          change fderiv ℝ (g_r ∘ Φ) χ (f χ) = _
          rw [hc, ContinuousLinearMap.comp_apply, hpush χ hχ.1,
            multiOcfVectorField_def, multiOcfVectorField_def]
          congr 2
          ext m
          exact (hα_ext_eq m (multiOcfMatrixC ω v *ᵥ Φ χ) hχ.2).symm
      have hmat_prod : multiObsCodistributionMatrix ω v hv f h χ₀ =
          multiObsCodistributionMatrix ω v hv (multiOcfVectorField ω v α_fn)
            (fun a z ↦ (multiOcfMatrixC ω v *ᵥ z) a) (Φ χ₀) *
            LinearMap.toMatrix' (fderiv ℝ Φ χ₀ :
              (Fin (ω * v) → ℝ) →ₗ[ℝ] (Fin (ω * v) → ℝ)) := by
        ext r j
        rw [multiObsCodistributionMatrix_apply, Matrix.mul_apply]
        let a : Fin ω := ⟨r.val / v, (Nat.div_lt_iff_lt_mul hv).mpr r.isLt⟩
        have hev : iterLieDeriv (r.val % v) f (h a) =ᶠ[𝓝 χ₀]
            fun w ↦ iterLieDeriv (r.val % v) (multiOcfVectorField ω v α_fn)
              (fun z ↦ (multiOcfMatrixC ω v *ᵥ z) a) (Φ w) := by
          filter_upwards [hV_open.mem_nhds hχ₀_V] with w hw
          exact hiter_eq a (r.val % v) w hw
        let g_r := iterLieDeriv (r.val % v) (multiOcfVectorField ω v α_fn)
          (fun z ↦ (multiOcfMatrixC ω v *ᵥ z) a)
        have hg_s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_r :=
          contDiff_iterLieDeriv (contDiff_multiOcfVectorField hα_smooth)
            (contDiff_multiOcfDot_vec a) (r.val % v)
        have hΦ_diff := (hΦ.contDiffAt (Φ.open_source.mem_nhds hχ₀_Φ)).differentiableAt (by simp)
        have hc := ((hg_s.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp χ₀
          hΦ_diff.hasFDerivAt).fderiv
        rw [partialCoord_def, hev.fderiv_eq]
        change fderiv ℝ (g_r ∘ Φ) χ₀ (Pi.single j 1) = _
        rw [hc, ContinuousLinearMap.comp_apply]
        let v_j := fderiv ℝ Φ χ₀ (Pi.single j 1)
        have hv_sum : fderiv ℝ Φ χ₀ (Pi.single j 1) =
            ∑ m : Fin (ω * v), v_j m • Pi.single m (1 : ℝ) := by
          ext m; simp [v_j, Finset.sum_apply, Pi.single_apply]
        nth_rw 1 [hv_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_smul, smul_eq_mul, ← partialCoord_def, multiObsCodistributionMatrix_apply,
          LinearMap.toMatrix'_apply, mul_comm]
        rfl
      rw [hmat_prod, Matrix.det_mul]
      refine mul_ne_zero (det_multiObsCodistributionMatrix_ocf_ne_zero hv hα_smooth (Φ χ₀)) ?_
      intro hdet
      obtain ⟨u, hu_ne, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hu0 : fderiv ℝ Φ χ₀ u = 0 := by
        ext m
        have heval := congrFun hu m
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at heval
        have hsum : fderiv ℝ Φ χ₀ u =
            fderiv ℝ Φ χ₀ (∑ j : Fin (ω * v), u j • Pi.single j (1 : ℝ)) := by
          congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hsum, map_sum, Finset.sum_apply]
        simp only [Pi.zero_apply]
        rw [← heval]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.toMatrix'_apply, mul_comm]
        rfl
      have hu_inj := congrArg (fderiv ℝ Φ.symm (Φ χ₀)) hu0
      rw [openPartialHomeomorph_fderiv_symm_left hΦ hΦ_symm hχ₀_Φ, map_zero] at hu_inj
      exact hu_ne hu_inj
    refine ⟨hObs, ?_⟩
    intro i j k m χ₀ hχ₀
    obtain ⟨Ψ, hΨ_eq, hχ₀_Ψ, hΨ_sub, hΨ, hΨ_symm⟩ :=
      exists_multiObsTransform_chart hv hU hf hh hObs hχ₀
    obtain ⟨Φ, α, hχ₀_Φ, _, hΦ, hΦ_symm, hα, hpush, hout⟩ := hOCF χ₀ hχ₀
    let y₀ : Fin ω → ℝ := multiOcfMatrixC ω v *ᵥ Φ χ₀
    have hy₀_nhds := multiOcf_image_mem_nhds hv hχ₀_Φ
    obtain ⟨ρ, hρ, hball_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hy₀_nhds
    choose α_ext hα_ext_smooth hα_ext_eq using fun q : Fin (ω * v) ↦
      exists_smooth_extension_from_ball y₀ hρ ((contDiffOn_pi.mp hα q).mono hball_sub)
    let α_fn : (Fin ω → ℝ) → (Fin (ω * v) → ℝ) := fun y q ↦ α_ext q y
    have hα_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α_fn :=
      contDiff_pi.mpr hα_ext_smooth
    let W : Set (Fin (ω * v) → ℝ) :=
      Ψ.source ∩ Φ.source ∩ (fun χ ↦ multiOcfMatrixC ω v *ᵥ Φ χ) ⁻¹' Metric.ball y₀ (ρ / 4)
    have hW_open : IsOpen W := by
      have h1 : IsOpen
          (Φ.source ∩ (fun χ ↦ multiOcfMatrixC ω v *ᵥ Φ χ) ⁻¹' Metric.ball y₀ (ρ / 4)) :=
        (continuousOn_multiOcfDot Φ.continuousOn_toFun).isOpen_inter_preimage
          Φ.open_source Metric.isOpen_ball
      have hW_eq : W = Ψ.source ∩
          (Φ.source ∩ (fun χ ↦ multiOcfMatrixC ω v *ᵥ Φ χ) ⁻¹' Metric.ball y₀ (ρ / 4)) := by
        ext χ; simp [W, and_assoc]
      rw [hW_eq]
      exact Ψ.open_source.inter h1
    have hχ₀_W : χ₀ ∈ W := ⟨⟨hχ₀_Ψ, hχ₀_Φ⟩, Metric.mem_ball_self (by positivity)⟩
    let Φ₁ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ) := Φ.restrOpen W hW_open
    have hΦ₁_src : Φ₁.source = W := by ext χ; simp [Φ₁, W]; tauto
    let Θ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ) := Ψ.symm.trans Φ₁
    have hΨχ₀_Θ : Ψ χ₀ ∈ Θ.source := by
      rw [OpenPartialHomeomorph.trans_source, hΦ₁_src]
      refine ⟨Ψ.map_source hχ₀_Ψ, ?_⟩
      change Ψ.symm (Ψ χ₀) ∈ W
      rw [Ψ.left_inv hχ₀_Ψ]
      exact hχ₀_W
    have hΘ_src_sub : Θ.source ⊆ Ψ.target := fun x hx ↦
      (OpenPartialHomeomorph.trans_source Ψ.symm Φ₁ ▸ hx).1
    have hΘ_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ Θ.source := by
      have hΦ₁_sub : Φ₁.source ⊆ Φ.source := by rw [hΦ₁_src]; exact fun _ hx ↦ hx.1.2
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
      have hΘ_symm_fn : (Θ.symm : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)) = Ψ ∘ Φ₁.symm := rfl
      rw [hΘ_symm_fn]
      exact hΨ.comp (hΦ_symm.mono hΘ_tgt_sub) (fun z hz ↦ (hΘ_tgt_mem z hz).2)
    have hconj := multiObsTransform_conjugates_vectorField hv
      (hf.mono hΨ_sub) (fun a ↦ (hh a).mono hΨ_sub) hΨ_eq hΨ_symm
    let p : Fin ω → (Fin (ω * v) → ℝ) → ℝ := fun a x ↦ iterLieDeriv v f (h a) (Ψ.symm x)
    have hpush_Θ : ∀ x ∈ Θ.source,
        fderiv ℝ Θ x (multiObserverVectorField ω v hv p x) =
          multiOcfVectorField ω v α_fn (Θ x) := by
      intro x hx
      rw [OpenPartialHomeomorph.trans_source, hΦ₁_src] at hx
      have hΨs_diff := (hΨ_symm.contDiffAt (Ψ.open_target.mem_nhds hx.1)).differentiableAt (by simp)
      have hΦ_diff := (hΦ.contDiffAt (Φ.open_source.mem_nhds hx.2.1.2)).differentiableAt (by simp)
      have hc := (hΦ_diff.hasFDerivAt.comp x hΨs_diff.hasFDerivAt).fderiv
      change fderiv ℝ (Φ ∘ Ψ.symm) x (multiObserverVectorField ω v hv p x) = _
      rw [hc, ContinuousLinearMap.comp_apply]
      have hobs_rw : multiObserverVectorField ω v hv p x =
          multiObserverVectorField ω v hv
            (fun a y ↦ iterLieDeriv v f (h a) (Ψ.symm y)) (Ψ (Ψ.symm x)) :=
        congrArg (multiObserverVectorField ω v hv p) (Ψ.right_inv hx.1).symm
      have hsym_x : fderiv ℝ Ψ.symm x = fderiv ℝ Ψ.symm (Ψ (Ψ.symm x)) :=
        congrArg (fderiv ℝ Ψ.symm) (Ψ.right_inv hx.1).symm
      rw [hobs_rw, ← hconj.2.1 (Ψ.symm x) hx.2.1.1, hsym_x,
        openPartialHomeomorph_fderiv_symm_left hΨ hΨ_symm hx.2.1.1,
        hpush (Ψ.symm x) hx.2.1.2, multiOcfVectorField_def, multiOcfVectorField_def]
      congr 2
      ext q
      exact (hα_ext_eq q (multiOcfMatrixC ω v *ᵥ Φ (Ψ.symm x)) hx.2.2).symm
    have hout_Θ : ∀ x ∈ Θ.source, ∀ a : Fin ω,
        multiOutputProj ω v hv x a = (multiOcfMatrixC ω v *ᵥ Θ x) a := by
      intro x hx a
      rw [OpenPartialHomeomorph.trans_source, hΦ₁_src] at hx
      have h1 := hout (Ψ.symm x) hx.2.1.2 a
      have h2 := hconj.2.2 (Ψ.symm x) hx.2.1.1 a
      rw [Ψ.right_inv hx.1] at h2
      rw [← h2, h1]; rfl
    have hpb := multi_pullback_ocf_frame_eq_observerTauVec hv hα_smooth hΘ_smooth hΘ_symm
      (fun a ↦ (hconj.1 a).mono hΘ_src_sub) hpush_Θ hout_Θ
    have hobs_comm : VectorField.lieBracket ℝ
        (multiObserverTauVec ω v hv p i k.val)
        (multiObserverTauVec ω v hv p j m.val) (Ψ χ₀) = 0 := by
      have hpush_i : ∀ x ∈ Θ.source,
          fderiv ℝ Θ x (multiObserverTauVec ω v hv p i k.val x) =
            Pi.single ⟨v * i.val + k.val, block_offset_lt i.isLt k.isLt⟩ 1 := by
        intro x hx
        rw [← hpb i k.val k.isLt x hx, openPartialHomeomorph_fderiv_symm_right hΘ_smooth hΘ_symm hx]
      have hpush_j : ∀ x ∈ Θ.source,
          fderiv ℝ Θ x (multiObserverTauVec ω v hv p j m.val x) =
            Pi.single ⟨v * j.val + m.val, block_offset_lt j.isLt m.isLt⟩ 1 := by
        intro x hx
        rw [← hpb j m.val m.isLt x hx, openPartialHomeomorph_fderiv_symm_right hΘ_smooth hΘ_symm hx]
      have hbr := fderiv_lieBracket_of_pushforward hΘ_smooth hΘ_symm hΨχ₀_Θ
        contDiffAt_const contDiffAt_const hpush_i hpush_j
      have hbr0 : VectorField.lieBracket ℝ
          (fun _ : Fin (ω * v) → ℝ ↦
            Pi.single ⟨v * i.val + k.val, block_offset_lt i.isLt k.isLt⟩ (1 : ℝ))
          (fun _ : Fin (ω * v) → ℝ ↦
            Pi.single ⟨v * j.val + m.val, block_offset_lt j.isLt m.isLt⟩ (1 : ℝ))
          (Θ (Ψ χ₀)) = 0 := by
        rw [VectorField.lieBracket_eq]; dsimp only
        rw [fderiv_const_apply, fderiv_const_apply]; simp
      rw [hbr0] at hbr
      have hinv := congrArg (fderiv ℝ Θ.symm (Θ (Ψ χ₀))) hbr
      rw [openPartialHomeomorph_fderiv_symm_left hΘ_smooth hΘ_symm hΨχ₀_Θ, map_zero] at hinv
      exact hinv
    have htau_push := multiObsTransform_pushforward_generalTauVec hv hU hf hh hObs hΨ_eq hΨ_sub
      hΨ hΨ_symm
    have hbr_push := fderiv_lieBracket_of_pushforward hΨ hΨ_symm hχ₀_Ψ
      ((contDiffOn_multiObserverTauVec hv Ψ.open_target hconj.1 i k.val).contDiffAt
        (Ψ.open_target.mem_nhds (Ψ.map_source hχ₀_Ψ)))
      ((contDiffOn_multiObserverTauVec hv Ψ.open_target hconj.1 j m.val).contDiffAt
        (Ψ.open_target.mem_nhds (Ψ.map_source hχ₀_Ψ)))
      (htau_push i k.val) (htau_push j m.val)
    rw [hobs_comm] at hbr_push
    have hinv := congrArg (fderiv ℝ Ψ.symm (Ψ χ₀)) hbr_push
    rw [openPartialHomeomorph_fderiv_symm_left hΨ hΨ_symm hχ₀_Ψ, map_zero] at hinv
    exact hinv
  · rintro ⟨hObs, hComm⟩
    rw [isTransformableToMultiOCF_def]
    intro χ₀ hχ₀
    obtain ⟨Ψ, hΨ_eq, hχ₀_Ψ, hΨ_sub, hΨ, hΨ_symm⟩ :=
      exists_multiObsTransform_chart hv hU hf hh hObs hχ₀
    have hconj := multiObsTransform_conjugates_vectorField hv
      (hf.mono hΨ_sub) (fun a ↦ (hh a).mono hΨ_sub) hΨ_eq hΨ_symm
    let p : Fin ω → (Fin (ω * v) → ℝ) → ℝ := fun a x ↦ iterLieDeriv v f (h a) (Ψ.symm x)
    have htau_push := multiObsTransform_pushforward_generalTauVec hv hU hf hh hObs hΨ_eq hΨ_sub
      hΨ hΨ_symm
    have hobs_comm : ∀ (i j : Fin ω) (k m : Fin v), ∀ x ∈ Ψ.target,
        VectorField.lieBracket ℝ
          (multiObserverTauVec ω v hv p i k.val)
          (multiObserverTauVec ω v hv p j m.val) x = 0 := by
      intro i j k m x hx
      have hbr := fderiv_lieBracket_of_pushforward hΨ hΨ_symm (Ψ.map_target hx)
        ((contDiffOn_multiObserverTauVec hv Ψ.open_target hconj.1 i k.val).contDiffAt
          (by rw [Ψ.right_inv hx]; exact Ψ.open_target.mem_nhds hx))
        ((contDiffOn_multiObserverTauVec hv Ψ.open_target hconj.1 j m.val).contDiffAt
          (by rw [Ψ.right_inv hx]; exact Ψ.open_target.mem_nhds hx))
        (htau_push i k.val) (htau_push j m.val)
      rw [hComm i j k m (Ψ.symm x) (hΨ_sub (Ψ.map_target hx)), map_zero, Ψ.right_inv hx] at hbr
      exact hbr.symm
    have hPH := (thm_multiObserver_lieBracket_commute_iff_pascalHessian ω v hv Ψ.open_target
      hconj.1).mp hobs_comm
    obtain ⟨ρ, hρ, hball_tgt⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (Ψ.open_target.mem_nhds (Ψ.map_source hχ₀_Ψ))
    choose p_ext hp_ext_smooth hp_ext_eq using fun a : Fin ω ↦
      exists_smooth_extension_from_ball (Ψ χ₀) hρ ((hconj.1 a).mono hball_tgt)
    have hPH_ball : SatisfiesMultiPascalHessian ω v hv p_ext (Metric.ball (Ψ χ₀) (ρ / 4)) :=
      satisfiesMultiPascalHessian_congr_chart hv Metric.isOpen_ball
        (fun x hx ↦ hball_tgt (Metric.mem_ball.mpr (by have := Metric.mem_ball.mp hx; linarith)))
        (fun a x hx ↦ hp_ext_eq a x hx) hPH
    obtain ⟨B, hB_smooth, hp_ext_sum⟩ :=
      exists_local_multi_fms_decomposition_of_pascalHessian ω v hv (by positivity : 0 < ρ / 4)
        hp_ext_smooth hPH_ball
    have hp_ball_sum : ∀ a, ∀ x ∈ Metric.ball (Ψ χ₀) (ρ / 4),
        p a x = ∑ r : Fin v,
          iterMultiTotalDeriv ω v r.val (fun y ↦ B a r (multiOutputProj ω v hv y)) x := by
      intro a x hx
      have h_eq := hp_ext_eq a x hx
      dsimp only at h_eq
      dsimp [p]
      rw [← h_eq, hp_ext_sum a x hx]
    let Uy : Set (Fin ω → ℝ) := Metric.ball (multiOutputProj ω v hv (Ψ χ₀)) (ρ / 4)
    obtain ⟨Φ_ocf, hΨχ₀_ocf, hΦ_ocf_sub, hΦ_ocf_Uy, hΦ_ocf, hΦ_ocf_symm, _, hpush_ocf,
        hout_ocf⟩ :=
      exists_multiFmsToOcfLocalHomeomorph ω v hv Metric.isOpen_ball Metric.isOpen_ball
        hB_smooth hp_ball_sum (Metric.mem_ball_self (by positivity : 0 < ρ / 4))
        (Metric.mem_ball_self (by positivity : 0 < ρ / 4))
    let Φ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ) := Ψ.trans Φ_ocf
    let α : (Fin ω → ℝ) → (Fin (ω * v) → ℝ) := fun y q ↦
      B ⟨q.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q.isLt⟩ ⟨q.val % v, Nat.mod_lt _ hv⟩ y
    have hΦ_src_sub : Φ.source ⊆ Ψ.source := fun χ hχ ↦
      (OpenPartialHomeomorph.trans_source Ψ Φ_ocf ▸ hχ).1
    have hΦ_tgt_mem : ∀ z ∈ Φ.target, z ∈ Φ_ocf.target ∧ Φ_ocf.symm z ∈ Ψ.target := by
      intro z hz
      rw [OpenPartialHomeomorph.trans_target] at hz
      exact hz
    have hC_img_sub : ((fun z : Fin (ω * v) → ℝ ↦ multiOcfMatrixC ω v *ᵥ z) '' Φ.target) ⊆ Uy := by
      rintro _ ⟨z, hz, rfl⟩
      dsimp only
      have hz_ocf := (hΦ_tgt_mem z hz).1
      have hx_ocf : Φ_ocf.symm z ∈ Φ_ocf.source := Φ_ocf.map_target hz_ocf
      have hproj := hout_ocf (Φ_ocf.symm z) hx_ocf
      rw [Φ_ocf.right_inv hz_ocf] at hproj
      rw [← hproj]
      exact hΦ_ocf_Uy (Φ_ocf.symm z) hx_ocf
    refine ⟨Φ, α, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hχ₀_Ψ, hΨχ₀_ocf⟩
    · exact hΦ_src_sub.trans hΨ_sub
    · exact hΦ_ocf.comp (hΨ.mono hΦ_src_sub)
        (fun χ hχ ↦ (OpenPartialHomeomorph.trans_source Ψ Φ_ocf ▸ hχ).2)
    · have hΦ_symm_fn : (Φ.symm : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)) = Ψ.symm ∘ Φ_ocf.symm :=
        rfl
      rw [hΦ_symm_fn]
      exact hΨ_symm.comp (hΦ_ocf_symm.mono fun z hz ↦ (hΦ_tgt_mem z hz).1)
        (fun z hz ↦ (hΦ_tgt_mem z hz).2)
    · exact (contDiffOn_pi.mpr fun q ↦ hB_smooth _ _).mono hC_img_sub
    · intro χ hχ
      rw [OpenPartialHomeomorph.trans_source] at hχ
      have hΨ_diff := (hΨ.contDiffAt (Ψ.open_source.mem_nhds hχ.1)).differentiableAt (by simp)
      have hΦo_diff :=
        (hΦ_ocf.contDiffAt (Φ_ocf.open_source.mem_nhds hχ.2)).differentiableAt (by simp)
      have hc := (hΦo_diff.hasFDerivAt.comp χ hΨ_diff.hasFDerivAt).fderiv
      change fderiv ℝ (Φ_ocf ∘ Ψ) χ (f χ) = _
      rw [hc, ContinuousLinearMap.comp_apply, hconj.2.1 χ hχ.1, hpush_ocf (Ψ χ) hχ.2,
        multiOcfVectorField_def]
      rfl
    · intro χ hχ a
      rw [OpenPartialHomeomorph.trans_source] at hχ
      rw [hconj.2.2 χ hχ.1 a, hout_ocf (Ψ χ) hχ.2]
      rfl

/-! ### Full OCF Characterization in Theorem 3 (`thm:PHm`) and General Multi-Output Systems -/

private lemma multiObserver_iterLieDeriv_eq {ω v : ℕ} (hv : 0 < v)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    {r : ℕ} (hr : r < v) (a : Fin ω) (x : Fin (ω * v) → ℝ) :
    iterLieDeriv r (multiObserverVectorField ω v hv p) (fun y ↦ multiOutputProj ω v hv y a) x =
      x ⟨v * a.val + r, block_offset_lt a.isLt hr⟩ := by
  induction r generalizing x with
  | zero =>
    rw [iterLieDeriv_zero, multiOutputProj_apply]
    exact congrArg x (Fin.ext (by simp))
  | succ r ih =>
    have hr' : r < v := by omega
    have hev : iterLieDeriv r (multiObserverVectorField ω v hv p)
        (fun y ↦ multiOutputProj ω v hv y a) =
        fun y ↦ y ⟨v * a.val + r, block_offset_lt a.isLt hr'⟩ :=
      funext fun y ↦ ih hr' y
    rw [iterLieDeriv_succ, lieDeriv_def, hev]
    let idx : Fin (ω * v) := ⟨v * a.val + r, block_offset_lt a.isLt hr'⟩
    let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (ω * v) ↦ ℝ) idx
    have hproj : (fun y : Fin (ω * v) → ℝ ↦ y idx) = proj := rfl
    rw [hproj, proj.fderiv, ContinuousLinearMap.proj_apply,
      multiObserverVectorField_apply_lt hv p x idx (by
        dsimp [idx]; rw [block_mod_eq a.val hr']; exact hr)]
    exact congrArg x (Fin.ext (by dsimp [idx]; omega))

private lemma multiObsCodistributionMatrix_multiObserver {ω v : ℕ} (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (x : Fin (ω * v) → ℝ) :
    multiObsCodistributionMatrix ω v hv (multiObserverVectorField ω v hv p)
      (fun a y ↦ multiOutputProj ω v hv y a) x = 1 := by
  ext r c
  rw [multiObsCodistributionMatrix_apply, Matrix.one_apply]
  let a : Fin ω := ⟨r.val / v, (Nat.div_lt_iff_lt_mul hv).mpr r.isLt⟩
  have hfun : iterLieDeriv (r.val % v) (multiObserverVectorField ω v hv p)
      (fun y ↦ multiOutputProj ω v hv y a) = fun y : Fin (ω * v) → ℝ ↦ y r := by
    ext y
    rw [multiObserver_iterLieDeriv_eq hv (Nat.mod_lt _ hv) a y]
    exact congrArg y (Fin.ext (Nat.div_add_mod r.val v))
  rw [hfun, partialCoord_coordProj]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hcr : c ≠ r := fun h ↦ hrc h.symm
    simp [hrc, hcr]

private lemma multiGeneralTauVec_multiObserver {ω v : ℕ} (hv : 0 < v)
    (p : Fin ω → (Fin (ω * v) → ℝ) → ℝ) (i : Fin ω) (k : ℕ) :
    multiGeneralTauVec ω v hv (multiObserverVectorField ω v hv p)
      (fun a y ↦ multiOutputProj ω v hv y a) i k = multiObserverTauVec ω v hv p i k := by
  induction k with
  | zero =>
    ext x q
    rw [multiGeneralTauVec_zero, multiObserverTauVec_zero,
      multiObsCodistributionMatrix_multiObserver hv p x, inv_one, Matrix.one_mulVec]
  | succ k ih =>
    rw [multiGeneralTauVec_succ_fn, multiObserverTauVec_succ_fn, ih]

/-- **Multi-Output Observer OCF Equivalence (`thm:PHm`, `FMCF_arXiv.tex:720`)**: on any open
region `Ω ⊆ ℝ^{ω v}` (`0 < v`), a smooth multi-output observer-form system
`(multiObserverVectorField ω v hv p, multiOutputProj ω v hv)` is locally transformable into
Kronecker-structured multi-output OCF (`IsTransformableToMultiOCF`) if and only if `p` satisfies
the multi-output Pascal--Hessian condition (`SatisfiesMultiPascalHessian ω v hv p Ω`). -/
theorem thm_multiObserver_ocf_iff_pascalHessian (ω v : ℕ) (hv : 0 < v)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    {Ω : Set (Fin (ω * v) → ℝ)} (hΩ_open : IsOpen Ω)
    (hp : ∀ a, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p a) Ω) :
    IsTransformableToMultiOCF ω v (multiObserverVectorField ω v hv p)
      (fun a y ↦ multiOutputProj ω v hv y a) Ω ↔ SatisfiesMultiPascalHessian ω v hv p Ω := by
  have hfp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiObserverVectorField ω v hv p) Ω :=
    contDiffOn_multiObserverVectorField hv hp
  have hh : ∀ a : Fin ω,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y ↦ multiOutputProj ω v hv y a) Ω := fun a ↦
    (contDiff_pi.mp (contDiff_multiOutputProj ω v hv) a).contDiffOn
  rw [lem_multi_ocf_iff_observability_and_commuting hv hΩ_open hfp hh]
  simp_rw [multiGeneralTauVec_multiObserver hv p]
  rw [thm_multiObserver_lieBracket_commute_iff_pascalHessian ω v hv hΩ_open hp]
  have hObs : HasFullMultiObservabilityRank ω v hv (multiObserverVectorField ω v hv p)
      (fun a y ↦ multiOutputProj ω v hv y a) Ω := by
    rw [hasFullMultiObservabilityRank_def]
    intro x _
    rw [multiObsCodistributionMatrix_multiObserver hv p x, Matrix.det_one]
    exact one_ne_zero
  exact and_iff_right hObs

/-- **Combined Theorem 3 (`thm:PHm`, `FMCF_arXiv.tex:713--721`)**: on an open region `Ω ⊆ ℝ^{ω v}`
(`0 < v`) closed under fiberwise line segments to the section `Σ` and section path-integral
segments, the high-order fully measured form (`IsFullyMeasuredMultiOutput`), the multi-output
Pascal--Hessian condition (`SatisfiesMultiPascalHessian`), and local transformability into
Kronecker-structured multi-output OCF (`IsTransformableToMultiOCF`) are mutually equivalent. -/
theorem thm_multiPascalHessian_iff_fms_and_ocf (ω v : ℕ) (hv : 0 < v)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    {Ω : Set (Fin (ω * v) → ℝ)} (hΩ_open : IsOpen Ω)
    (hp : ∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p k) Ω)
    (hΩ_fiber : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      multiSectionEmbed ω v hv (multiOutputProj ω v hv x) +
        t • (x - multiSectionEmbed ω v hv (multiOutputProj ω v hv x)) ∈ Ω)
    (hΩ_sec : ∀ x ∈ Ω, ∀ j : Fin ω, ∀ s ∈ Set.uIcc (0 : ℝ) (multiOutputProj ω v hv x j),
      multiSectionEmbed ω v hv (prefixOutputVec j (multiOutputProj ω v hv x) s) ∈ Ω) :
    (IsFullyMeasuredMultiOutput ω v hv p Ω ↔ SatisfiesMultiPascalHessian ω v hv p Ω) ∧
    (IsTransformableToMultiOCF ω v (multiObserverVectorField ω v hv p)
      (fun a y ↦ multiOutputProj ω v hv y a) Ω ↔ SatisfiesMultiPascalHessian ω v hv p Ω) ∧
    (IsFullyMeasuredMultiOutput ω v hv p Ω ↔
      IsTransformableToMultiOCF ω v (multiObserverVectorField ω v hv p)
        (fun a y ↦ multiOutputProj ω v hv y a) Ω) := by
  have h1 := thm_multiPascalHessian_iff_multiFullyMeasured ω v hv hΩ_open hp hΩ_fiber hΩ_sec
  have h2 := thm_multiObserver_ocf_iff_pascalHessian ω v hv hΩ_open hp
  exact ⟨h1, h2, h1.trans h2.symm⟩

/-- **General Multi-Output System Pascal--Hessian Criterion (`thm:gene` multi-output analog /
`app3`)**: on an open set `U ⊆ ℝ^{ω v}` (`0 < v`), a smooth multi-output system `(f, h)` is locally
transformable into Kronecker Observer Canonical Form (`IsTransformableToMultiOCF ω v f h U`) if and
only if `(f, h)` has full multi-output observability rank on `U` and around every `χ₀ ∈ U`, on
the local observability chart `Ψ` (`Ψ χ = multiObsTransformMap ω v hv f h χ`), the observer-form
nonlinearity `p a x = iterLieDeriv v f (h a) (Ψ.symm x)` satisfies `SatisfiesMultiPascalHessian`. -/
theorem thm_general_multi_system_ocf_iff_pascalHessian {ω v : ℕ} (hv : 0 < v)
    {U : Set (Fin (ω * v) → ℝ)} (hU : IsOpen U)
    {f : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    {h : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    (hh : ∀ a, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h a) U) :
    IsTransformableToMultiOCF ω v f h U ↔
      HasFullMultiObservabilityRank ω v hv f h U ∧
      ∀ χ₀ ∈ U, ∃ Ψ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ),
        χ₀ ∈ Ψ.source ∧
        Ψ.source ⊆ U ∧
        (∀ χ ∈ Ψ.source, Ψ χ = multiObsTransformMap ω v hv f h χ) ∧
        SatisfiesMultiPascalHessian ω v hv
          (fun a x ↦ iterLieDeriv v f (h a) (Ψ.symm x)) Ψ.target := by
  rw [lem_multi_ocf_iff_observability_and_commuting hv hU hf hh]
  constructor
  · rintro ⟨hObs, hComm⟩
    refine ⟨hObs, fun χ₀ hχ₀ ↦ ?_⟩
    obtain ⟨Ψ, hΨ_eq, hχ₀_Ψ, hΨ_sub, hΨ, hΨ_symm⟩ :=
      exists_multiObsTransform_chart hv hU hf hh hObs hχ₀
    have hconj := multiObsTransform_conjugates_vectorField hv
      (hf.mono hΨ_sub) (fun a ↦ (hh a).mono hΨ_sub) hΨ_eq hΨ_symm
    let p : Fin ω → (Fin (ω * v) → ℝ) → ℝ := fun a x ↦ iterLieDeriv v f (h a) (Ψ.symm x)
    have htau_push := multiObsTransform_pushforward_generalTauVec hv hU hf hh hObs hΨ_eq hΨ_sub
      hΨ hΨ_symm
    have hobs_comm : ∀ (i j : Fin ω) (k m : Fin v), ∀ x ∈ Ψ.target,
        VectorField.lieBracket ℝ
          (multiObserverTauVec ω v hv p i k.val)
          (multiObserverTauVec ω v hv p j m.val) x = 0 := by
      intro i j k m x hx
      have hbr := fderiv_lieBracket_of_pushforward hΨ hΨ_symm (Ψ.map_target hx)
        ((contDiffOn_multiObserverTauVec hv Ψ.open_target hconj.1 i k.val).contDiffAt
          (by rw [Ψ.right_inv hx]; exact Ψ.open_target.mem_nhds hx))
        ((contDiffOn_multiObserverTauVec hv Ψ.open_target hconj.1 j m.val).contDiffAt
          (by rw [Ψ.right_inv hx]; exact Ψ.open_target.mem_nhds hx))
        (htau_push i k.val) (htau_push j m.val)
      rw [hComm i j k m (Ψ.symm x) (hΨ_sub (Ψ.map_target hx)), map_zero, Ψ.right_inv hx] at hbr
      exact hbr.symm
    refine ⟨Ψ, hχ₀_Ψ, hΨ_sub, fun χ _ ↦ by rw [hΨ_eq], ?_⟩
    exact (thm_multiObserver_lieBracket_commute_iff_pascalHessian ω v hv Ψ.open_target
      hconj.1).mp hobs_comm
  · rintro ⟨hObs, hCharts⟩
    refine ⟨hObs, fun i j k m χ₀ hχ₀ ↦ ?_⟩
    obtain ⟨Ψ, hχ₀_Ψ, hΨ_sub, hΨ_on, hPH⟩ := hCharts χ₀ hχ₀
    obtain ⟨Ψ', hΨ'_eq, hχ₀_Ψ', hΨ'_sub, hΨ', hΨ'_symm⟩ :=
      exists_multiObsTransform_chart hv hU hf hh hObs hχ₀
    let W : Set (Fin (ω * v) → ℝ) := Ψ.source ∩ Ψ'.source
    have hW_open : IsOpen W := Ψ.open_source.inter Ψ'.open_source
    have hχ₀_W : χ₀ ∈ W := ⟨hχ₀_Ψ, hχ₀_Ψ'⟩
    let Φ : OpenPartialHomeomorph (Fin (ω * v) → ℝ) (Fin (ω * v) → ℝ) := Ψ'.restrOpen W hW_open
    have hΦ_src : Φ.source = W := by ext χ; simp [Φ, W]
    have hΦ_eq : (Φ : (Fin (ω * v) → ℝ) → (Fin (ω * v) → ℝ)) = multiObsTransformMap ω v hv f h :=
      hΨ'_eq
    have hΦ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ Φ.source :=
      hΨ'.mono (by rw [hΦ_src]; exact Set.inter_subset_right)
    have hΦ_tgt_sub' : Φ.target ⊆ Ψ'.target := by
      intro z hz
      have hm : Φ.symm z ∈ W := hΦ_src ▸ Φ.map_target hz
      rw [← Φ.right_inv hz]
      exact Ψ'.map_source hm.2
    have hΦ_symm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ.symm Φ.target :=
      hΨ'_symm.mono hΦ_tgt_sub'
    have hconj := multiObsTransform_conjugates_vectorField hv
      (hf.mono (by rw [hΦ_src]; exact Set.inter_subset_right.trans hΨ'_sub))
      (fun a ↦ (hh a).mono (by rw [hΦ_src]; exact Set.inter_subset_right.trans hΨ'_sub))
      hΦ_eq hΦ_symm
    let p : Fin ω → (Fin (ω * v) → ℝ) → ℝ := fun a x ↦ iterLieDeriv v f (h a) (Φ.symm x)
    have hΦ_tgt_sub : Φ.target ⊆ Ψ.target := by
      intro x hx
      have hmem : Φ.symm x ∈ W := hΦ_src ▸ Φ.map_target hx
      have heq_x : Ψ (Φ.symm x) = x := by
        rw [hΨ_on _ hmem.1, ← hΦ_eq]
        exact Φ.right_inv hx
      rw [← heq_x]
      exact Ψ.map_source hmem.1
    have hp_eq_Φ : ∀ a, ∀ y ∈ Φ.target, p a y = iterLieDeriv v f (h a) (Ψ.symm y) := by
      intro a y hy
      have hmem : Φ.symm y ∈ W := hΦ_src ▸ Φ.map_target hy
      have heq_y : Ψ (Φ.symm y) = y := by
        rw [hΨ_on _ hmem.1, ← hΦ_eq]
        exact Φ.right_inv hy
      dsimp [p]
      nth_rw 2 [← heq_y]
      rw [Ψ.left_inv hmem.1]
    have hPH_Φ : SatisfiesMultiPascalHessian ω v hv p Φ.target :=
      satisfiesMultiPascalHessian_congr_chart hv Φ.open_target hΦ_tgt_sub hp_eq_Φ hPH
    have hobs_comm :=
      (thm_multiObserver_lieBracket_commute_iff_pascalHessian ω v hv Φ.open_target hconj.1).mpr
        hPH_Φ
    have htau_push := multiObsTransform_pushforward_generalTauVec hv hU hf hh hObs hΦ_eq
      ((by rw [hΦ_src]; exact Set.inter_subset_right.trans hΨ'_sub) : Φ.source ⊆ U)
      hΦ hΦ_symm
    have hχ₀_Φ : χ₀ ∈ Φ.source := by rw [hΦ_src]; exact hχ₀_W
    have hbr_push := fderiv_lieBracket_of_pushforward hΦ hΦ_symm hχ₀_Φ
      ((contDiffOn_multiObserverTauVec hv Φ.open_target hconj.1 i k.val).contDiffAt
        (Φ.open_target.mem_nhds (Φ.map_source hχ₀_Φ)))
      ((contDiffOn_multiObserverTauVec hv Φ.open_target hconj.1 j m.val).contDiffAt
        (Φ.open_target.mem_nhds (Φ.map_source hχ₀_Φ)))
      (htau_push i k.val) (htau_push j m.val)
    rw [hobs_comm i j k m (Φ χ₀) (Φ.map_source hχ₀_Φ)] at hbr_push
    have hinv := congrArg (fderiv ℝ Φ.symm (Φ χ₀)) hbr_push
    rw [openPartialHomeomorph_fderiv_symm_left hΦ hΦ_symm hχ₀_Φ, map_zero] at hinv
    exact hinv

end Papers.arxiv_2608_18804
