module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel E. Hurtado, Axel Osses, Rodrigo
   Quezada, "Methods based on Radon transform for non-affine deformable image registration of
   noisy images", arXiv:2409.00037 (v1), https://arxiv.org/abs/2409.00037. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Papers.arxiv_2409_00037.BackprojectionAdjoint
public import Papers.arxiv_2409_00037.ElasticityAndFixedPoint
public import Papers.arxiv_2409_00037.VariationalDIR

import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Pointwise Normal-Operator Bounds and Lemma 3 (Fixed-Point Existence & Uniqueness)

This module formalizes Section 4, Lemma 3 (`\label{lm:lemma}`, Eqs. `\eqref{eq:fuL2}`,
`\eqref{eq:FFLip}`, `\eqref{eq:FuLC}`) of `arXiv:2409.00037v1`:
1. Almost-everywhere $L^\infty(\Omega)$ bounds on $\mathcal{R}^\#\mathcal{R} f$ and
   $(\mathcal{R}^\#\mathcal{R})^2 f$ for bounded $f \in L^2(\Omega)$ on
   $\Omega \subseteq \text{ball } 0\ R_0$.
2. Hypothesis **H1** (`\eqref{eq:fuL2}`--`\eqref{eq:FFLip}`): Lipschitz continuity
   $\|F_{u_1} - F_{u_2}\|_{H'} \le L_F \|u_1 - u_2\|_H$ for both the $RSSD$ and $R^\#RSSD$
   nonlinear forcing operators.
3. Hypothesis **H2** (`\eqref{eq:FuLC}`): uniform boundedness $\|F_u\|_{H'} \le M_F$ on $H$ for
   both the $RSSD$ and $R^\#RSSD$ forcing operators.
4. Lemma 3: existence of at least one fixed point $u^* \in H$ (and hence a
   weak Euler--Lagrange solution of `\eqref{eq:WeakDIRProblem}`) for both $\mathcal{T}_{RSSD}$ and
   $\mathcal{T}_{R^\#RSSD}$, and uniqueness whenever $\hat\alpha C L_F < 1$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00037

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Almost-Everywhere $L^\infty(\Omega)$ Bounds on $\mathcal{R}^\#\mathcal{R}$ and
$(\mathcal{R}^\#\mathcal{R})^2$ -/

section NormalOpLinfty

/-- Helper: if $g_1 = g_2$ almost everywhere with respect to `sinogramMeasure`, then
`domainBackprojFun (Function.curry g₁)` equals `domainBackprojFun (Function.curry g₂)` almost
everywhere with respect to `volume`. -/
private theorem ae_domainBackprojFun_congr_of_sinogram_ae
    {g₁ g₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ}
    (hg : g₁ =ᵐ[sinogramMeasure] g₂) :
    domainBackprojFun (Function.curry g₁) =ᵐ[volume] domainBackprojFun (Function.curry g₂) := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hg
  let N' := upperSemicircle ×ˢ (Set.univ : Set ℝ) ∩ N
  have hN'_meas : MeasurableSet N' :=
    (measurableSet_upperSemicircle.prod MeasurableSet.univ).inter hN_meas
  let indN : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞ := N'.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN'_meas
  have hm_prod : Measurable
      (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        indN (p.2, ⟪p.1, p.2.1⟫_ℝ)) :=
    hindN.comp (measurable_snd.prodMk (Continuous.measurable (by fun_prop)))
  have hN_slices : ∀ᵐ ω ∂upperSemicircleMeasure, ∫⁻ s : ℝ, indN (ω, s) = 0 :=
    (lintegral_eq_zero_iff hindN.lintegral_prod_right').mp <| by
      rw [← lintegral_prod _ hindN.aemeasurable, ← sinogramMeasure_def,
        lintegral_indicator_one hN'_meas]
      exact measure_mono_null Set.inter_subset_right hN_zero
  have hzero :
      ∫⁻ p, indN (p.2, ⟪p.1, p.2.1⟫_ℝ) ∂(volume.prod (Measure.toSphere volume)) = 0 := by
    rw [lintegral_prod_symm _ hm_prod.aemeasurable]
    refine (lintegral_eq_zero_iff (hm_prod.comp measurable_swap).lintegral_prod_right').mpr ?_
    rw [upperSemicircleMeasure_def, ae_restrict_iff' measurableSet_upperSemicircle] at hN_slices
    refine hN_slices.mono fun ω hω ↦ ?_
    by_cases hmem : ω ∈ upperSemicircle
    · have hω' := hω hmem
      change ∫⁻ x : EuclideanSpace ℝ (Fin 2), indN (ω, ⟪x, ω.1⟫_ℝ) = 0
      rw [← (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
        (planarFrameEquiv ω).measurableEmbedding (fun x ↦ indN (ω, ⟪x, ω.1⟫_ℝ))]
      have h_pm : Measurable (fun a : ℝ × ℝ ↦ indN (ω, a.1)) :=
        hindN.comp (measurable_const.prodMk measurable_fst)
      have h_in : ∀ q : ℝ × ℝ, indN (ω, ⟪planarFrameEquiv ω q, ω.1⟫_ℝ) = indN (ω, q.1) :=
        fun q ↦ by
          congr 2
          change ⟪q.1 • ω.1 + q.2 • perpUnit2 ω.1, ω.1⟫_ℝ = q.1
          rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow,
            mul_one, inner_perpUnit2_left, mul_zero, add_zero]
      simp_rw [h_in]
      rw [lintegral_prod _ h_pm.aemeasurable]
      exact (lintegral_eq_zero_iff h_pm.lintegral_prod_right').mpr
        (((lintegral_eq_zero_iff (hindN.comp (measurable_const.prodMk measurable_id))).mp hω'
          ).mono fun s hs ↦ by simpa using hs)
    · change ∫⁻ x : EuclideanSpace ℝ (Fin 2), indN (ω, ⟪x, ω.1⟫_ℝ) = 0
      have hall0 : ∀ x : EuclideanSpace ℝ (Fin 2), indN (ω, ⟪x, ω.1⟫_ℝ) = 0 := fun x ↦ by
        simp [indN, N', hmem]
      simp_rw [hall0]
      exact lintegral_zero
  have hae_pair := (lintegral_eq_zero_iff hm_prod).mp hzero
  have hae_x : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
      ∀ᵐ ω ∂Measure.toSphere volume, indN (ω, ⟪x, ω.1⟫_ℝ) = 0 :=
    Measure.ae_ae_of_ae_prod hae_pair
  refine hae_x.mono fun x hx ↦ ?_
  rw [domainBackprojFun_apply, domainBackprojFun_apply, upperSemicircleMeasure_def]
  refine integral_congr_ae ?_
  change ∀ᵐ ω ∂volume.toSphere.restrict upperSemicircle,
    Function.curry g₁ ω ⟪x, ω.1⟫_ℝ = Function.curry g₂ ω ⟪x, ω.1⟫_ℝ
  rw [ae_restrict_iff' measurableSet_upperSemicircle]
  refine hx.mono fun ω hω hmem ↦ ?_
  have hnotN : (ω, ⟪x, ω.1⟫_ℝ) ∉ N := by
    intro hN
    have : (ω, ⟪x, ω.1⟫_ℝ) ∈ N' := ⟨⟨hmem, Set.mem_univ _⟩, hN⟩
    simp [indN, Set.indicator_of_mem this] at hω
  exact by_contra fun hne ↦ hnotN (hN_sub hne)

/-- Almost-everywhere $L^\infty(\Omega)$ bound on $\mathcal{R}^\#\mathcal{R} f$:
if $|f(x)| \le M$ a.e. on $\Omega \subseteq \text{ball } 0\ R_0$ ($0 \le M$), then
$|(\mathcal{R}^\#\mathcal{R} f)(x)| \le 4\pi R_0 M$ a.e. on $\Omega$. -/
theorem abs_radonNormalOp_ae_le_of_bdd {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), |f x| ≤ M) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |(radonNormalOp hR₀ hΩ f) x| ≤ 4 * Real.pi * R₀ * M := by
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if |f x| ≤ M then f x else 0
  have hf₀_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |f₀ x| ≤ M := by
    intro x _
    dsimp only [f₀]
    split_ifs with h
    · exact h
    · simpa using hM
  have hzero_ae : zeroExtendDomain Ω f =ᵐ[volume] zeroExtendDomain Ω f₀ := by
    have hrest : (f : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] f₀ := by
      refine hf.mono fun x hx ↦ ?_
      simp [f₀, hx]
    have hae := (ae_restrict_iff' Ω.isOpen.measurableSet).mp hrest
    refine hae.mono fun x hx ↦ ?_
    by_cases hmem : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · simp [zeroExtendDomain_def, Set.indicator_of_mem hmem, hx hmem]
    · simp [zeroExtendDomain_def, Set.indicator_of_notMem hmem]
  have hrad_ae : Function.uncurry (domainRadonFun Ω f) =ᵐ[sinogramMeasure]
      Function.uncurry (domainRadonFun Ω f₀) :=
    (ae_realRadonTransform_congr hzero_ae).filter_mono fun s hs ↦
      nonpos_iff_eq_zero.mp
        ((Measure.prod_mono Measure.restrict_le_self le_rfl sᶜ).trans hs.le)
  have hsin_ae : ((domainRadonL hR₀ hΩ f :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ)) =ᵐ[sinogramMeasure]
      Function.uncurry (domainRadonFun Ω f₀) :=
    (domainRadonL_apply_ae hR₀ hΩ f).trans hrad_ae
  have hbp_ae : domainBackprojFun (Function.curry (domainRadonL hR₀ hΩ f)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      domainBackprojFun (domainRadonFun Ω f₀) :=
    ae_restrict_of_ae (ae_domainBackprojFun_congr_of_sinogram_ae hsin_ae)
  filter_upwards [domainBackprojL_apply_ae hR₀ hΩ (domainRadonL hR₀ hΩ f), hbp_ae] with x h1 h2
  change |(domainBackprojL hR₀ hΩ (domainRadonL hR₀ hΩ f)) x| ≤ 4 * Real.pi * R₀ * M
  rw [h1, h2]
  exact abs_domainBackprojFun_domainRadonFun_le_of_bdd hR₀ hΩ hM hf₀_bdd x

/-- Almost-everywhere $L^\infty(\Omega)$ bound on $(\mathcal{R}^\#\mathcal{R})^2 f$:
if $|f(x)| \le M$ a.e. on $\Omega \subseteq \text{ball } 0\ R_0$ ($0 \le M$), then
$|(\mathcal{R}^\#\mathcal{R})^2 f(x)| \le (4\pi R_0)^2 M$ a.e. on $\Omega$. -/
theorem abs_backprojNormalOp_ae_le_of_bdd {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), |f x| ≤ M) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |(backprojNormalOp hR₀ hΩ f) x| ≤ (4 * Real.pi * R₀) ^ 2 * M := by
  have h1 := abs_radonNormalOp_ae_le_of_bdd hR₀ hΩ f hM hf
  have h2 := abs_radonNormalOp_ae_le_of_bdd hR₀ hΩ (radonNormalOp hR₀ hΩ f) (by positivity) h1
  refine h2.mono fun x hx ↦ ?_
  calc |(backprojNormalOp hR₀ hΩ f) x|
      = |(radonNormalOp hR₀ hΩ (radonNormalOp hR₀ hΩ f)) x| := rfl
    _ ≤ 4 * Real.pi * R₀ * (4 * Real.pi * R₀ * M) := hx
    _ = (4 * Real.pi * R₀) ^ 2 * M := by ring

end NormalOpLinfty

/-! ### 2. Lemma 3: Verification of **H1** & **H2** for $RSSD$ and $R^\#RSSD$ -/

section Lemma3Hypotheses

/-- **Lemma 3, Hypothesis H2 (for $R^\#RSSD$, Eq. `\eqref{eq:FuLC}`)**:
bound on $\|F_u\|_{H'}$ in terms of $\|T_u\|_{L^2(\Omega)} + \|R\|_{L^2(\Omega)}$. -/
theorem norm_rSharpRssdForcingOnH_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u : displacementSubspace Ω) :
    ‖rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u‖ ≤
      (4 * Real.pi * R₀) ^ 2 *
        (‖warpedImageL2 hΩ hT_cont hT_bdd u.1‖ + ‖imageL2 hΩ hR_m hR_bdd‖) * M_gradT := by
  have hM_nn : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [rSharpRssdForcingOnH_apply, Real.norm_eq_abs, abs_neg]
  have h1 :=
    (rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1).le_opNorm v.1
  have hres_le : ‖warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u.1‖ ≤
      ‖warpedImageL2 hΩ hT_cont hT_bdd u.1‖ + ‖imageL2 hΩ hR_m hR_bdd‖ :=
    norm_sub_le _ _
  have hop_le :
      ‖backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u.1)‖ ≤
      (4 * Real.pi * R₀) ^ 2 *
        (‖warpedImageL2 hΩ hT_cont hT_bdd u.1‖ + ‖imageL2 hΩ hR_m hR_bdd‖) :=
    ((backprojNormalOp hR₀ hΩ).le_opNorm _).trans
      (mul_le_mul (norm_backprojNormalOp_le hR₀ hΩ) hres_le (norm_nonneg _) (by positivity))
  calc |rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1 v.1|
      ≤ ‖rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1‖ *
          ‖v‖ := h1
    _ ≤ (‖backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u.1)‖ *
          M_gradT) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg v)
    _ ≤ ((4 * Real.pi * R₀) ^ 2 *
          (‖warpedImageL2 hΩ hT_cont hT_bdd u.1‖ + ‖imageL2 hΩ hR_m hR_bdd‖) * M_gradT) *
          ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hop_le hM_nn) (norm_nonneg v)

/-- **Lemma 3, Hypothesis H2 (uniform $M_F$ bound for $RSSD$, Eq. `\eqref{eq:FuLC}`)**:
$\|F_u\|_{H'} \le M_F$ for all $u \in H$. -/
theorem norm_rssdForcingOnH_le_const {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u : displacementSubspace Ω) :
    ‖rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u‖ ≤
      (4 * Real.pi * R₀) *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * M_gradT := by
  have hM_nn : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
  refine (norm_rssdForcingOnH_le hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u).trans
    ?_
  gcongr
  exact norm_warpedImageL2_le hΩ hT_cont hM_T hT_bdd u.1

/-- **Lemma 3, Hypothesis H2 (uniform $M_F$ bound for $R^\#RSSD$, Eq. `\eqref{eq:FuLC}`)**:
$\|F_u\|_{H'} \le M_F$ for all $u \in H$. -/
theorem norm_rSharpRssdForcingOnH_le_const {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u : displacementSubspace Ω) :
    ‖rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u‖ ≤
      (4 * Real.pi * R₀) ^ 2 *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * M_gradT := by
  have hM_nn : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
  refine (norm_rSharpRssdForcingOnH_le hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
    u).trans ?_
  gcongr
  exact norm_warpedImageL2_le hΩ hT_cont hM_T hT_bdd u.1

/-- Helper: pointwise Euclidean norm $x \mapsto \|w(x)\|$ belongs to $L^2(\Omega)$. -/
private theorem memLp_sobolevNorm (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (w : SobolevH1Vec Ω) :
    MemLp (fun x ↦ ‖sobolevVecFun Ω w x‖) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [memLp_two_iff_integrable_sq (measurable_sobolevVecFun Ω w).norm.aestronglyMeasurable]
  exact integrable_norm_sobolevVecFun_sq Ω w

/-- Helper: $L^2(\Omega)$ representative of $x \mapsto \|w(x)\|$. -/
private noncomputable def sobolevNormLp (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (w : SobolevH1Vec Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (memLp_sobolevNorm Ω w).toLp _

/-- Helper: $\| \|w(\cdot)\| \|_{L^2(\Omega)} = \|w\|_{L^2(\Omega; \mathbb{R}^2)}$. -/
private theorem norm_sobolevNormLp (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (w : SobolevH1Vec Ω) :
    ‖sobolevNormLp Ω w‖ = ‖sobolevH1VecValueL w‖ := by
  have hsq : ‖sobolevNormLp Ω w‖ ^ 2 = ‖sobolevH1VecValueL w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_norm_sobolevVecFun_sq Ω w]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_sobolevNorm Ω w).coeFn_toLp] with x hx
    dsimp only [sobolevNormLp]
    rw [hx]
    simp [sq]
  nlinarith [norm_nonneg (sobolevNormLp Ω w), norm_nonneg (sobolevH1VecValueL w)]

/-- Helper: almost-everywhere bound $|(T_{u_2} - R)(x)| \le M_T + M_R$ on $\Omega$. -/
private theorem abs_warpedResidualL2_ae_le {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |(warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u) x| ≤ M_T + M_R := by
  filter_upwards [Lp.coeFn_sub (warpedImageL2 hΩ hT_cont hT_bdd u) (imageL2 hΩ hR_m hR_bdd),
    (memLp_warpedImage hΩ hT_cont hT_bdd u).coeFn_toLp,
    (memLp_of_measurable_of_bdd hΩ hR_m hR_bdd).coeFn_toLp,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hsub h1 h2 hx
  change |(warpedImageL2 hΩ hT_cont hT_bdd u - imageL2 hΩ hR_m hR_bdd) x| ≤ M_T + M_R
  rw [hsub, Pi.sub_apply, warpedImageL2_def, imageL2_def, h1, h2]
  calc |warpedImage T (sobolevVecFun Ω u) x - R x|
      ≤ |warpedImage T (sobolevVecFun Ω u) x| + |R x| := abs_sub _ _
    _ ≤ M_T + M_R := add_le_add (hT_bdd _) (hR_bdd x hx)

/-- Helper: general bilinear-variation Lipschitz bound when $A : L^2(\Omega) \toL[\mathbb{R}]
L^2(\Omega)$ satisfies $\|A\| \le C_{op}$ and $|(A f)(x)| \le C_\infty M$ a.e. whenever
$|f(x)| \le M$ a.e. ($0 \le M$). -/
private theorem abs_forcing_diff_le_of_op_bounds {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (A : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    {C_op C_inf : ℝ} (hCop : 0 ≤ C_op) (hCinf : 0 ≤ C_inf)
    (hA_op : ‖A‖ ≤ C_op)
    (hA_inf : ∀ (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
      {M : ℝ}, 0 ≤ M →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), |f x| ≤ M) →
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), |(A f) x| ≤ C_inf * M)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u₁ u₂ v : SobolevH1Vec Ω) :
    |⟪A (warpedResidualL2 hΩ hR_m hR_bdd hT_lip.continuous hT_bdd u₁),
        warpedDerivL2 Ω hgradT_lip.continuous hgradT_bdd u₁ v⟫_ℝ -
      ⟪A (warpedResidualL2 hΩ hR_m hR_bdd hT_lip.continuous hT_bdd u₂),
        warpedDerivL2 Ω hgradT_lip.continuous hgradT_bdd u₂ v⟫_ℝ| ≤
      (C_op * M_gradT * (L_T : ℝ) + C_inf * (M_T + M_R) * (L_gradT : ℝ)) *
        ‖sobolevH1VecValueL (u₁ - u₂)‖ * ‖sobolevH1VecValueL v‖ := by
  let r₁ := warpedResidualL2 hΩ hR_m hR_bdd hT_lip.continuous hT_bdd u₁
  let r₂ := warpedResidualL2 hΩ hR_m hR_bdd hT_lip.continuous hT_bdd u₂
  let d₁ := warpedDerivL2 Ω hgradT_lip.continuous hgradT_bdd u₁ v
  let d₂ := warpedDerivL2 Ω hgradT_lip.continuous hgradT_bdd u₂ v
  let n_diff : ℝ := ‖sobolevH1VecValueL (u₁ - u₂)‖
  let n_v : ℝ := ‖sobolevH1VecValueL v‖
  change |⟪A r₁, d₁⟫_ℝ - ⟪A r₂, d₂⟫_ℝ| ≤
    (C_op * M_gradT * (L_T : ℝ) + C_inf * (M_T + M_R) * (L_gradT : ℝ)) * n_diff * n_v
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hM_gradT : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
    have hM_TR : 0 ≤ M_T + M_R :=
      add_nonneg ((abs_nonneg _).trans (hT_bdd 0)) ((abs_nonneg _).trans (hR_bdd x₀ hx₀))
    have hn_diff_nn : 0 ≤ n_diff := norm_nonneg _
    have hn_v_nn : 0 ≤ n_v := norm_nonneg _
    have hsplit : ⟪A r₁, d₁⟫_ℝ - ⟪A r₂, d₂⟫_ℝ =
        ⟪A (r₁ - r₂), d₁⟫_ℝ + ⟪A r₂, d₁ - d₂⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    have hterm1 : |⟪A (r₁ - r₂), d₁⟫_ℝ| ≤
        (C_op * M_gradT * (L_T : ℝ)) * n_diff * n_v := by
      have hAr : ‖A (r₁ - r₂)‖ ≤ C_op * ((L_T : ℝ) * n_diff) :=
        (A.le_opNorm _).trans
          (mul_le_mul hA_op (norm_warpedResidualL2_sub_le hΩ hR_m hR_bdd hT_lip hT_bdd u₁ u₂)
            (norm_nonneg _) hCop)
      calc |⟪A (r₁ - r₂), d₁⟫_ℝ|
          ≤ ‖A (r₁ - r₂)‖ * ‖d₁‖ := abs_real_inner_le_norm _ _
        _ ≤ (C_op * ((L_T : ℝ) * n_diff)) * (M_gradT * n_v) :=
            mul_le_mul hAr (norm_warpedDerivL2_le Ω hgradT_lip.continuous hgradT_bdd u₁ v)
              (norm_nonneg _) (by positivity)
        _ = (C_op * M_gradT * (L_T : ℝ)) * n_diff * n_v := by ring
    have hae_d : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        |(d₁ - d₂) x| ≤
          ((L_gradT : ℝ) * ‖sobolevVecFun Ω v x‖) * ‖sobolevVecFun Ω (u₁ - u₂) x‖ := by
      have hsub : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by module
      have hdiff_u : sobolevVecFun Ω (u₁ - u₂) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ sobolevVecFun Ω u₁ x - sobolevVecFun Ω u₂ x := by
        rw [hsub]
        filter_upwards [ae_sobolevVecFun_add Ω u₁ ((-1 : ℝ) • u₂),
          ae_sobolevVecFun_smul Ω (-1 : ℝ) u₂] with x ha hs
        rw [ha, hs, neg_one_smul, ← sub_eq_add_neg]
      filter_upwards [Lp.coeFn_sub d₁ d₂,
        (memLp_warpedDerivFun Ω hgradT_lip.continuous hgradT_bdd u₁ v).coeFn_toLp,
        (memLp_warpedDerivFun Ω hgradT_lip.continuous hgradT_bdd u₂ v).coeFn_toLp,
        hdiff_u] with x h12 h1 h2 hu
      dsimp only [d₁, d₂] at h12 h1 h2 ⊢
      rw [h12, Pi.sub_apply, warpedDerivL2_def, warpedDerivL2_def, h1, h2, hu]
      simp only [warpedDerivFun_apply, ← inner_sub_left]
      calc |⟪gradT (x + sobolevVecFun Ω u₁ x) - gradT (x + sobolevVecFun Ω u₂ x),
              sobolevVecFun Ω v x⟫_ℝ|
          ≤ ‖gradT (x + sobolevVecFun Ω u₁ x) - gradT (x + sobolevVecFun Ω u₂ x)‖ *
              ‖sobolevVecFun Ω v x‖ := abs_real_inner_le_norm _ _
        _ ≤ ((L_gradT : ℝ) * ‖sobolevVecFun Ω u₁ x - sobolevVecFun Ω u₂ x‖) *
              ‖sobolevVecFun Ω v x‖ :=
            mul_le_mul_of_nonneg_right
              (norm_gradWarped_sub_le hgradT_lip (sobolevVecFun Ω u₁) (sobolevVecFun Ω u₂) x)
              (norm_nonneg _)
        _ = ((L_gradT : ℝ) * ‖sobolevVecFun Ω v x‖) *
              ‖sobolevVecFun Ω u₁ x - sobolevVecFun Ω u₂ x‖ := by ring
    let C₂ : ℝ := C_inf * (M_T + M_R) * (L_gradT : ℝ)
    have hC₂_nn : 0 ≤ C₂ := by positivity
    have h_integrand_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        |inner ℝ ((A r₂) x) ((d₁ - d₂) x)| ≤
          inner ℝ ((C₂ • sobolevNormLp Ω (u₁ - u₂)) x) ((sobolevNormLp Ω v) x) := by
      have hAr₂ := hA_inf r₂ hM_TR
        (abs_warpedResidualL2_ae_le hΩ hR_m hR_bdd hT_lip.continuous hT_bdd u₂)
      filter_upwards [hAr₂, hae_d,
        Lp.coeFn_smul C₂ (sobolevNormLp Ω (u₁ - u₂)),
        (memLp_sobolevNorm Ω (u₁ - u₂)).coeFn_toLp,
        (memLp_sobolevNorm Ω v).coeFn_toLp] with x hA_pt hd_pt hsm hu hv
      dsimp only [sobolevNormLp] at hsm hu hv ⊢
      rw [hsm, Pi.smul_apply, hu, hv]
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, abs_mul]
      calc |(d₁ - d₂) x| * |(A r₂) x|
          = |(A r₂) x| * |(d₁ - d₂) x| := mul_comm _ _
        _ ≤ (C_inf * (M_T + M_R)) *
              (((L_gradT : ℝ) * ‖sobolevVecFun Ω v x‖) * ‖sobolevVecFun Ω (u₁ - u₂) x‖) :=
            mul_le_mul hA_pt hd_pt (abs_nonneg _) (by positivity)
        _ = ‖sobolevVecFun Ω v x‖ * (C₂ * ‖sobolevVecFun Ω (u₁ - u₂) x‖) := by
            simp only [C₂]
            ring
    let s1 := ‖sobolevNormLp Ω (u₁ - u₂)‖
    let s2 := ‖sobolevNormLp Ω v‖
    have hn1 : s1 = n_diff := norm_sobolevNormLp Ω (u₁ - u₂)
    have hn2 : s2 = n_v := norm_sobolevNormLp Ω v
    have hint_rhs : Integrable (fun x ↦
        inner ℝ ((C₂ • sobolevNormLp Ω (u₁ - u₂)) x) ((sobolevNormLp Ω v) x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ((Lp.memLp (C₂ • sobolevNormLp Ω (u₁ - u₂))).integrable_mul
        (Lp.memLp (sobolevNormLp Ω v))).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
    have hterm2 : |⟪A r₂, d₁ - d₂⟫_ℝ| ≤ C₂ * n_diff * n_v := by
      calc |⟪A r₂, d₁ - d₂⟫_ℝ|
          ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              |inner ℝ ((A r₂) x) ((d₁ - d₂) x)| := by
            rw [L2.inner_def]
            exact abs_integral_le_integral_abs
        _ ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              inner ℝ ((C₂ • sobolevNormLp Ω (u₁ - u₂)) x) ((sobolevNormLp Ω v) x) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              hint_rhs h_integrand_le
        _ = ⟪C₂ • sobolevNormLp Ω (u₁ - u₂), sobolevNormLp Ω v⟫_ℝ := (L2.inner_def _ _).symm
        _ ≤ ‖C₂ • sobolevNormLp Ω (u₁ - u₂)‖ * s2 := real_inner_le_norm _ _
        _ = (C₂ * s1) * s2 := by
            rw [norm_smul, Real.norm_of_nonneg hC₂_nn]
        _ = C₂ * n_diff * n_v := congr_arg₂ (fun a b ↦ C₂ * a * b) hn1 hn2
    rw [hsplit]
    calc |⟪A (r₁ - r₂), d₁⟫_ℝ + ⟪A r₂, d₁ - d₂⟫_ℝ|
        ≤ |⟪A (r₁ - r₂), d₁⟫_ℝ| + |⟪A r₂, d₁ - d₂⟫_ℝ| := abs_add_le _ _
      _ ≤ (C_op * M_gradT * (L_T : ℝ)) * n_diff * n_v + C₂ * n_diff * n_v :=
          add_le_add hterm1 hterm2
      _ = (C_op * M_gradT * (L_T : ℝ) + C_inf * (M_T + M_R) * (L_gradT : ℝ)) *
            n_diff * n_v := by
          simp only [C₂]
          ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hvol : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
      rw [hne, Measure.restrict_empty]
    have hd1 : d₁ = 0 := by
      apply Lp.ext
      rw [Filter.EventuallyEq, Filter.Eventually, mem_ae_iff]
      simp [hvol]
    have hd2 : d₂ = 0 := by
      apply Lp.ext
      rw [Filter.EventuallyEq, Filter.Eventually, mem_ae_iff]
      simp [hvol]
    have hval0 : sobolevH1VecValueL (u₁ - u₂) = 0 := by
      apply PiLp.ext
      intro i
      apply Lp.ext
      rw [Filter.EventuallyEq, Filter.Eventually, mem_ae_iff]
      simp [hvol]
    have hn0 : n_diff = 0 := by
      change ‖sobolevH1VecValueL (u₁ - u₂)‖ = 0
      rw [hval0, norm_zero]
    simp [hd1, hd2, hn0]

/-- Helper: evaluate `‖(F₁ - F₂) v‖` when `Fᵢ v = -gᵢ v.1`. -/
private lemma norm_sub_forcingOnH_apply
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (F₁ F₂ : StrongDual ℝ (displacementSubspace Ω))
    (g₁ g₂ : SobolevH1Vec Ω →L[ℝ] ℝ)
    (h1 : ∀ v : displacementSubspace Ω, F₁ v = -g₁ v.1)
    (h2 : ∀ v : displacementSubspace Ω, F₂ v = -g₂ v.1)
    (v : displacementSubspace Ω) :
    ‖(F₁ - F₂) v‖ = |g₁ v.1 - g₂ v.1| := by
  change |F₁ v - F₂ v| = |g₁ v.1 - g₂ v.1|
  rw [h1 v, h2 v, neg_sub_neg, abs_sub_comm]

/-- Helper: when $\Omega = \emptyset$, $H = \{0\}$ is subsingleton so every element of $H$
is $0$. -/
private theorem subsingleton_displacementSubspace_of_empty
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hempty : (Ω : Set (EuclideanSpace ℝ (Fin 2))) = ∅)
    (u : displacementSubspace Ω) : u = 0 := by
  have hvol : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    rw [hempty, Measure.restrict_empty]
  refine norm_eq_zero.mp ?_
  have hsq : ‖u‖ ^ 2 = 0 := by
    change ‖u.1‖ ^ 2 = 0
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let wi : Lp (Sobolev1Jet (EuclideanSpace ℝ (Fin 2))) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := u.1.ofLp i
    have hwi : ‖wi‖ = 0 := by
      have he : eLpNorm wi 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
        rw [eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
        rw [Filter.EventuallyEq, Filter.Eventually, mem_ae_iff]
        simp [hvol]
      rw [Lp.norm_def, he, ENNReal.toReal_zero]
    have hwi' : ‖u.1.ofLp i‖ = 0 := hwi
    rw [hwi', sq, zero_mul]
  exact sq_eq_zero_iff.mp hsq

/-- Helper: any Lipschitz bound on `displacementSubspace Ω` holds trivially when `¬Ω.Nonempty`. -/
private theorem norm_sub_le_of_not_nonempty
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : ¬(Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {E : Type*} [NormedAddCommGroup E] (f : displacementSubspace Ω → E)
    (c : ℝ) (u₁ u₂ : displacementSubspace Ω) :
    ‖f u₁ - f u₂‖ ≤ c * ‖u₁ - u₂‖ := by
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h1 : u₁ = 0 := subsingleton_displacementSubspace_of_empty hne u₁
  have h2 : u₂ = 0 := subsingleton_displacementSubspace_of_empty hne u₂
  subst h1
  subst h2
  simp

/-- **Lemma 3, Hypothesis H1 ($L^2$ estimate for $RSSD$, Eq. `\eqref{eq:FFLip}`)**:
$\|F_{u_1} - F_{u_2}\|_{H'} \le L_{F, RSSD} \|u_1 - u_2\|_{L^2(\Omega)}$. -/
theorem norm_rssdForcingOnH_sub_le_l2 {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u₁ u₂ : displacementSubspace Ω) :
    ‖rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
        hgradT_bdd u₁ -
      rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
        hgradT_bdd u₂‖ ≤
      ((4 * Real.pi * R₀) *
        (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))) *
        ‖sobolevH1VecValueL (u₁.1 - u₂.1)‖ := by
  have hM_gradT : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hM_TR : 0 ≤ M_T + M_R :=
      add_nonneg ((abs_nonneg _).trans (hT_bdd 0)) ((abs_nonneg _).trans (hR_bdd x₀ hx₀))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have h_abs := abs_forcing_diff_le_of_op_bounds hΩ (radonNormalOp hR₀ hΩ)
      (by positivity) (by positivity) (norm_radonNormalOp_le hR₀ hΩ)
      (fun f {M} hM hf ↦ abs_radonNormalOp_ae_le_of_bdd hR₀ hΩ f hM hf)
      hR_m hR_bdd hT_lip hT_bdd hgradT_lip hgradT_bdd u₁.1 u₂.1 v.1
    rw [norm_sub_forcingOnH_apply _ _
      (rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
        hgradT_lip.continuous hgradT_bdd u₁.1)
      (rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
        hgradT_lip.continuous hgradT_bdd u₂.1)
      (fun _ ↦ rfl) (fun _ ↦ rfl) v]
    calc |rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
            hgradT_bdd u₁.1 v.1 -
          rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
            hgradT_bdd u₂.1 v.1|
        ≤ ((4 * Real.pi * R₀) * M_gradT * (L_T : ℝ) +
            (4 * Real.pi * R₀) * (M_T + M_R) * (L_gradT : ℝ)) *
            ‖sobolevH1VecValueL (u₁.1 - u₂.1)‖ * ‖sobolevH1VecValueL v.1‖ := h_abs
      _ ≤ ((4 * Real.pi * R₀) * M_gradT * (L_T : ℝ) +
            (4 * Real.pi * R₀) * (M_T + M_R) * (L_gradT : ℝ)) *
            ‖sobolevH1VecValueL (u₁.1 - u₂.1)‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_left (norm_sobolevH1VecValueL_le v.1) (by positivity)
      _ = ((4 * Real.pi * R₀) *
            (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))) *
            ‖sobolevH1VecValueL (u₁.1 - u₂.1)‖ * ‖v‖ := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : u₁ = 0 := subsingleton_displacementSubspace_of_empty hne u₁
    have h2 : u₂ = 0 := subsingleton_displacementSubspace_of_empty hne u₂
    subst h1
    subst h2
    simp

/-- **Lemma 3, Hypothesis H1 (for $RSSD$, Eq. `\eqref{eq:FFLip}`)**:
$\|F_{u_1} - F_{u_2}\|_{H'} \le L_{F, RSSD} \|u_1 - u_2\|_H$ for all $u_1, u_2 \in H$. -/
theorem norm_rssdForcingOnH_sub_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u₁ u₂ : displacementSubspace Ω) :
    ‖rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
        hgradT_bdd u₁ -
      rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
        hgradT_bdd u₂‖ ≤
      ((4 * Real.pi * R₀) *
        (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))) * ‖u₁ - u₂‖ := by
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hM_gradT : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
    have hM_TR : 0 ≤ M_T + M_R :=
      add_nonneg ((abs_nonneg _).trans (hT_bdd 0)) ((abs_nonneg _).trans (hR_bdd x₀ hx₀))
    exact (norm_rssdForcingOnH_sub_le_l2 hR₀ hΩ hR_m hR_bdd hT_lip hT_bdd hgradT_lip hgradT_bdd
      u₁ u₂).trans (mul_le_mul_of_nonneg_left (norm_sobolevH1VecValueL_le (u₁.1 - u₂.1))
        (by positivity))
  · exact norm_sub_le_of_not_nonempty hne _ _ u₁ u₂

/-- **Lemma 3, Hypothesis H1 ($L^2$ estimate for $R^\#RSSD$, Eq. `\eqref{eq:FFLip}`)**:
$\|F_{u_1} - F_{u_2}\|_{H'} \le L_{F, R^\#RSSD} \|u_1 - u_2\|_{L^2(\Omega)}$. -/
theorem norm_rSharpRssdForcingOnH_sub_le_l2 {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u₁ u₂ : displacementSubspace Ω) :
    ‖rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
        hgradT_bdd u₁ -
      rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
        hgradT_bdd u₂‖ ≤
      ((4 * Real.pi * R₀) ^ 2 *
        (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))) *
        ‖sobolevH1VecValueL (u₁.1 - u₂.1)‖ := by
  have hM_gradT : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hM_TR : 0 ≤ M_T + M_R :=
      add_nonneg ((abs_nonneg _).trans (hT_bdd 0)) ((abs_nonneg _).trans (hR_bdd x₀ hx₀))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have h_abs := abs_forcing_diff_le_of_op_bounds hΩ (backprojNormalOp hR₀ hΩ)
      (by positivity) (by positivity) (norm_backprojNormalOp_le hR₀ hΩ)
      (fun f {M} hM hf ↦ abs_backprojNormalOp_ae_le_of_bdd hR₀ hΩ f hM hf)
      hR_m hR_bdd hT_lip hT_bdd hgradT_lip hgradT_bdd u₁.1 u₂.1 v.1
    rw [norm_sub_forcingOnH_apply _ _
      (rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
        hgradT_bdd u₁.1)
      (rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
        hgradT_bdd u₂.1)
      (fun _ ↦ rfl) (fun _ ↦ rfl) v]
    calc |rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
            hgradT_bdd u₁.1 v.1 -
          rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
            hgradT_bdd u₂.1 v.1|
        ≤ ((4 * Real.pi * R₀) ^ 2 * M_gradT * (L_T : ℝ) +
            (4 * Real.pi * R₀) ^ 2 * (M_T + M_R) * (L_gradT : ℝ)) *
            ‖sobolevH1VecValueL (u₁.1 - u₂.1)‖ * ‖sobolevH1VecValueL v.1‖ := h_abs
      _ ≤ ((4 * Real.pi * R₀) ^ 2 * M_gradT * (L_T : ℝ) +
            (4 * Real.pi * R₀) ^ 2 * (M_T + M_R) * (L_gradT : ℝ)) *
            ‖sobolevH1VecValueL (u₁.1 - u₂.1)‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_left (norm_sobolevH1VecValueL_le v.1) (by positivity)
      _ = ((4 * Real.pi * R₀) ^ 2 *
            (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))) *
            ‖sobolevH1VecValueL (u₁.1 - u₂.1)‖ * ‖v‖ := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : u₁ = 0 := subsingleton_displacementSubspace_of_empty hne u₁
    have h2 : u₂ = 0 := subsingleton_displacementSubspace_of_empty hne u₂
    subst h1
    subst h2
    simp

/-- **Lemma 3, Hypothesis H1 (for $R^\#RSSD$, Eq. `\eqref{eq:FFLip}`)**:
$\|F_{u_1} - F_{u_2}\|_{H'} \le L_{F, R^\#RSSD} \|u_1 - u_2\|_H$ for all $u_1, u_2 \in H$. -/
theorem norm_rSharpRssdForcingOnH_sub_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u₁ u₂ : displacementSubspace Ω) :
    ‖rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
        hgradT_bdd u₁ -
      rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd hgradT_lip.continuous
        hgradT_bdd u₂‖ ≤
      ((4 * Real.pi * R₀) ^ 2 *
        (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))) * ‖u₁ - u₂‖ := by
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hM_gradT : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
    have hM_TR : 0 ≤ M_T + M_R :=
      add_nonneg ((abs_nonneg _).trans (hT_bdd 0)) ((abs_nonneg _).trans (hR_bdd x₀ hx₀))
    exact (norm_rSharpRssdForcingOnH_sub_le_l2 hR₀ hΩ hR_m hR_bdd hT_lip hT_bdd hgradT_lip
      hgradT_bdd u₁ u₂).trans (mul_le_mul_of_nonneg_left (norm_sobolevH1VecValueL_le (u₁.1 - u₂.1))
        (by positivity))
  · exact norm_sub_le_of_not_nonempty hne _ _ u₁ u₂

end Lemma3Hypotheses

/-! ### 3. Rellich--Kondrachov Compactness of Forcing Image & Lemma 3 Fixed Points -/

section Lemma3FixedPointExistence

/-- Helper: `W1p.valueL` on a 2D bounded Lipschitz domain is a compact operator. -/
private theorem isCompactOperator_w1p_valueL_of_isBoundedLipschitzDomain
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  obtain ⟨L, hLD, _⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ (by decide)
  have hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  let e := euclideanSplitEquiv (by decide : 0 < 2)
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin 2))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ'Ω : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) =
      e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    e.toEquiv.image_eq_preimage_symm _
  have hK' : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω') (p := 2)) :=
    W1p.isCompactOperator_valueL_of_isLipschitzDomainWith hLD (e.lipschitzWith.isBounded_image hb)
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))))) := by
    have h1 := e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    have hΩΩ' : (Ω : Set (EuclideanSpace ℝ (Fin 2))) =
        e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) :=
      (e.injective.preimage_image _).symm
    rwa [hΩΩ'.symm] at h1
  let g_symm := e.symm.toAffineIsometryEquiv
  let pullL : W1p volume Ω 2 →L[ℝ] W1p volume Ω' 2 := W1p.compAffineIsometryEquivL g_symm hΩ'Ω
  let pushLpL : Lp ℝ 2 (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Lp.compMeasurePreservingₗᵢ ℝ e hmp).toContinuousLinearMap
  have hfactor : W1p.valueL (mu := volume) (Omega := Ω) (p := 2) =
      pushLpL.comp ((W1p.valueL (mu := volume) (Omega := Ω') (p := 2)).comp pullL) := by
    ext u
    simp only [ContinuousLinearMap.comp_apply, W1p.valueL_apply]
    filter_upwards [Lp.coeFn_compMeasurePreserving (W1p.value (pullL u)) hmp,
      hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae g_symm hΩ'Ω u)]
      with x hx1 hx2
    rw [show (pushLpL (W1p.value (pullL u))) x =
        (Lp.compMeasurePreserving e hmp (W1p.value (pullL u))) x from rfl,
      hx1, Function.comp_apply, hx2]
    exact congrArg (W1p.value u) (e.symm_apply_apply x).symm
  rw [hfactor]
  exact (hK'.comp_clm pullL).clm_comp pushLpL

/-- Helper: if `y n ∈ K` (closed) is `1 / (n + 1)`-approximated by `w n` and `w ∘ φ` is Cauchy,
then `y ∘ φ` converges to a point in `K`. -/
private theorem tendsto_subseq_of_cauchySeq_approx
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {K : Set E} (hK : IsClosed K)
    (y w : ℕ → E) (hy : ∀ n, y n ∈ K)
    (hwy : ∀ n, dist (w n) (y n) < 1 / ((n : ℝ) + 1))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw_cauchy : CauchySeq (w ∘ φ)) :
    ∃ y_lim ∈ K, Tendsto (y ∘ φ) atTop (𝓝 y_lim) := by
  have hy_cauchy : CauchySeq (y ∘ φ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hw_cauchy (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 / ε)
    refine ⟨max N₁ N₂, fun m hm k hk ↦ ?_⟩
    have hm1 := le_of_max_le_left hm
    have hk1 := le_of_max_le_left hk
    have hm2 := le_of_max_le_right hm
    have hk2 := le_of_max_le_right hk
    have hsm : dist (w (φ m)) (y (φ m)) < ε / 3 := by
      refine (hwy (φ m)).trans ?_
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hm_le : (N₂ : ℝ) ≤ (φ m : ℝ) := Nat.cast_le.mpr (hm2.trans (hφ.id_le m))
      have hN2' : 3 < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂
      calc 1 * 3 = 3 := one_mul 3
        _ < (N₂ : ℝ) * ε := hN2'
        _ ≤ (φ m : ℝ) * ε := by gcongr
        _ < ((φ m : ℝ) + 1) * ε := by
            gcongr
            linarith
        _ = ε * ((φ m : ℝ) + 1) := mul_comm _ _
    have hsk : dist (w (φ k)) (y (φ k)) < ε / 3 := by
      refine (hwy (φ k)).trans ?_
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hk_le : (N₂ : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk2.trans (hφ.id_le k))
      have hN2' : 3 < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂
      calc 1 * 3 = 3 := one_mul 3
        _ < (N₂ : ℝ) * ε := hN2'
        _ ≤ (φ k : ℝ) * ε := by gcongr
        _ < ((φ k : ℝ) + 1) * ε := by
            gcongr
            linarith
        _ = ε * ((φ k : ℝ) + 1) := mul_comm _ _
    calc dist ((y ∘ φ) m) ((y ∘ φ) k)
        ≤ dist (y (φ m)) (w (φ m)) + dist (w (φ m)) (y (φ k)) := dist_triangle _ _ _
      _ ≤ dist (y (φ m)) (w (φ m)) +
            (dist (w (φ m)) (w (φ k)) + dist (w (φ k)) (y (φ k))) := by
          gcongr
          exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by
          rw [dist_comm (y (φ m)) (w (φ m))]
          exact add_lt_add hsm (add_lt_add (hN₁ m hm1 k hk1) hsk)
      _ = ε := by ring
  obtain ⟨y_lim, hy_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  exact ⟨y_lim, hK.mem_of_tendsto hy_lim (Filter.Eventually.of_forall fun k ↦ hy (φ k)), hy_lim⟩

/-- Helper: abstract Banach-space compactness criterion for a map `F : H → H'` that is
Lipschitz with respect to a two-component compact projection
`(valL ∘ p₀, valL ∘ p₁) : H → PiLp 2 (Fin 2 → Y)`.
Keeping `H`, `X`, `Y`, `H'` abstract avoids heavy Sobolev/dual typeclass unfolding during
metric/sequential-compactness elaboration. -/
private theorem isCompact_closure_image_of_comp_lipschitz
    {H X Y H' : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H'] [CompleteSpace H']
    (p₀ p₁ : H →L[ℝ] X) (valL : X →L[ℝ] Y) (hval : IsCompactOperator valL)
    (ι : H →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ Y))
    (hι_def : ∀ v : H, ∀ i : Fin 2, (ι v).ofLp i = valL (if i = 0 then p₀ v else p₁ v))
    {L_F : ℝ} (hLF : 0 ≤ L_F)
    (F : H → H') (hF_lip : ∀ u₁ u₂ : H, ‖F u₁ - F u₂‖ ≤ L_F * ‖ι (u₁ - u₂)‖)
    {S : Set H} (hS : Bornology.IsBounded S) :
    IsCompact (closure (F '' S)) := by
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  classical
  have hpick : ∀ n : ℕ, ∃ z ∈ S, dist (F z) (y n) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨z, hz, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hy n) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨z, hz, by rwa [dist_comm] at hdist⟩
  choose z hzS hzy using hpick
  have hK₀ : IsCompact (closure ((valL.comp p₀) '' S)) :=
    (hval.comp_clm p₀).isCompact_closure_image_of_bounded hS
  have hK₁ : IsCompact (closure ((valL.comp p₁) '' S)) :=
    (hval.comp_clm p₁).isCompact_closure_image_of_bounded hS
  obtain ⟨_, _, φ₁, hφ₁, hlim₀⟩ := hK₀.tendsto_subseq fun n ↦
    subset_closure (mem_image_of_mem (valL.comp p₀) (hzS n))
  obtain ⟨_, _, φ₂, hφ₂, hlim₁⟩ := hK₁.tendsto_subseq fun k ↦
    subset_closure (mem_image_of_mem (valL.comp p₁) (hzS (φ₁ k)))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hc₀ : CauchySeq (fun k ↦ valL (p₀ (z (φ k)))) :=
    (hlim₀.comp hφ₂.tendsto_atTop).cauchySeq
  have hc₁ : CauchySeq (fun k ↦ valL (p₁ (z (φ k)))) :=
    hlim₁.cauchySeq
  have hFz_cauchy : CauchySeq (fun k ↦ F (z (φ k))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (2 * (L_F + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hc₀ (δ / 2) (half_pos hδ)
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hc₁ (δ / 2) (half_pos hδ)
    refine ⟨max N₀ N₁, fun m hm k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hd₀ := hN₀ m (le_of_max_le_left hm) k (le_of_max_le_left hk)
    have hd₁ := hN₁ m (le_of_max_le_right hm) k (le_of_max_le_right hk)
    rw [dist_eq_norm] at hd₀ hd₁
    have h0_eq : (ι (z (φ m) - z (φ k))).ofLp 0 =
        valL (p₀ (z (φ m))) - valL (p₀ (z (φ k))) := by
      rw [hι_def _ 0, ite_eq_left rfl, map_sub, map_sub]
    have h1_eq : (ι (z (φ m) - z (φ k))).ofLp 1 =
        valL (p₁ (z (φ m))) - valL (p₁ (z (φ k))) := by
      rw [hι_def _ 1, ite_eq_right one_ne_zero, map_sub, map_sub]
    have hval_sq : ‖ι (z (φ m) - z (φ k))‖ ^ 2 ≤ δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, h0_eq, h1_eq]
      have hsq₀ : ‖valL (p₀ (z (φ m))) - valL (p₀ (z (φ k)))‖ ^ 2 ≤ (δ / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd₀.le 2
      have hsq₁ : ‖valL (p₁ (z (φ m))) - valL (p₁ (z (φ k)))‖ ^ 2 ≤ (δ / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd₁.le 2
      nlinarith [sq_nonneg δ]
    have hval_le : ‖ι (z (φ m) - z (φ k))‖ ≤ δ := by
      nlinarith [norm_nonneg (ι (z (φ m) - z (φ k))), hδ]
    calc ‖F (z (φ m)) - F (z (φ k))‖
        ≤ L_F * ‖ι (z (φ m) - z (φ k))‖ := hF_lip _ _
      _ ≤ (L_F + 1) * δ :=
          mul_le_mul (by linarith) hval_le (norm_nonneg _) (by positivity)
      _ = ε / 2 := by
          simp only [δ]
          field_simp
      _ < ε := half_lt_self hε
  obtain ⟨y_lim, hy_mem, hy_lim⟩ :=
    tendsto_subseq_of_cauchySeq_approx isClosed_closure y (fun n ↦ F (z n)) hy hzy hφ hFz_cauchy
  exact ⟨y_lim, hy_mem, φ, hφ, hy_lim⟩

/-- Any map $F : H \to H'$ that is Lipschitz with respect to the $L^2(\Omega)$ norm
$\|F(u_1) - F(u_2)\|_{H'} \le L_F \|u_1 - u_2\|_{L^2(\Omega)}$ maps bounded subsets of $H$ to
relatively compact subsets of $H'$, by the Rellich--Kondrachov compact embedding
$H^1(\Omega; \mathbb{R}^2) \hookrightarrow L^2(\Omega; \mathbb{R}^2)$ on bounded Lipschitz
domains. -/
theorem isCompact_closure_image_of_l2_lipschitz
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {L_F : ℝ} (hLF : 0 ≤ L_F)
    (F : displacementSubspace Ω → StrongDual ℝ (displacementSubspace Ω))
    (hF_lip : ∀ u₁ u₂ : displacementSubspace Ω,
      ‖F u₁ - F u₂‖ ≤ L_F * ‖sobolevH1VecValueL (u₁.1 - u₂.1)‖)
    {S : Set (displacementSubspace Ω)} (hS : Bornology.IsBounded S) :
    IsCompact (closure (F '' S)) :=
  isCompact_closure_image_of_comp_lipschitz
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ W1p volume Ω 2) 0).comp (displacementSubspace Ω).subtypeL)
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ W1p volume Ω 2) 1).comp (displacementSubspace Ω).subtypeL)
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
    (isCompactOperator_w1p_valueL_of_isBoundedLipschitzDomain hΩ)
    (sobolevH1VecValueL.comp (displacementSubspace Ω).subtypeL)
    (fun v i ↦ by
      fin_cases i
      · exact (sobolevH1VecValueL_apply v.1 0).trans (W1p.valueL_apply (v.1.ofLp 0)).symm
      · exact (sobolevH1VecValueL_apply v.1 1).trans (W1p.valueL_apply (v.1.ofLp 1)).symm)
    hLF F (fun u₁ u₂ ↦ hF_lip u₁ u₂) hS

/-- **Lemma 3 (`\label{lm:lemma}`, Existence for $\hat{\mathcal{J}}_{RSSD}$)**:
on a bounded Lipschitz domain $\Omega \subseteq \text{ball } 0\ R_0 \subset \mathbb{R}^2$, for
$\hat\alpha > 0$ (in particular $0 < \hat\alpha < K / C_B$), the operator $\mathcal{T}_{RSSD}$
admits at least one fixed point $u^* \in H$ (hence a weak solution of
`\eqref{eq:WeakDIRProblem}`). -/
theorem exists_fixedPt_rssd {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam))
    {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ u : displacementSubspace Ω, K * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    {αhat : ℝ} (hα : 0 < αhat) :
    ∃ u : displacementSubspace Ω,
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd)) u := by
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hM_gradT : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
    have hM_TR : 0 ≤ M_T + M_R :=
      add_nonneg hM_T ((abs_nonneg _).trans (hR_bdd x₀ hx₀))
    let L_F : ℝ :=
      (4 * Real.pi * R₀) * (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))
    let M_F : ℝ :=
      (4 * Real.pi * R₀) *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * M_gradT
    have hLF_nn : 0 ≤ L_F := by
      dsimp only [L_F]
      positivity
    have hMF_nn : 0 ≤ M_F := by
      dsimp only [M_F]
      positivity
    exact barnafi_fixedPoint_existence ha hK hcoer hα hLF_nn
      (norm_rssdForcingOnH_sub_le hR₀ hΩ hR_m hR_bdd hT_lip hT_bdd hgradT_lip hgradT_bdd)
      hMF_nn
      (norm_rssdForcingOnH_le_const hR₀ hΩ hR_m hR_bdd hT_lip.continuous hM_T hT_bdd
        hgradT_lip.continuous hgradT_bdd)
      (isCompact_closure_image_of_l2_lipschitz hΩ_lip hLF_nn _
        (norm_rssdForcingOnH_sub_le_l2 hR₀ hΩ hR_m hR_bdd hT_lip hT_bdd hgradT_lip hgradT_bdd)
        Metric.isBounded_closedBall)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, subsingleton_displacementSubspace_of_empty hne _⟩

/-- **Lemma 3 (`\label{lm:lemma}`, Uniqueness for $\hat{\mathcal{J}}_{RSSD}$)**:
under the hypotheses of `exists_fixedPt_rssd`, if additionally $\hat\alpha C L_F < 1$ where
$C = 1 / K$ and
$L_F = 4\pi R_0 (M_{\nabla T} \mathrm{Lip}(T) + (M_T + M_R) \mathrm{Lip}(\nabla T))$,
then $\mathcal{T}_{RSSD}$ admits a **unique** fixed point $u^* \in H$. -/
theorem existsUnique_fixedPt_rssd {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam))
    {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ u : displacementSubspace Ω, K * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    {αhat : ℝ} (hα : 0 < αhat)
    (hsmall : αhat * (1 / K) *
      ((4 * Real.pi * R₀) * (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))) < 1) :
    ∃! u : displacementSubspace Ω,
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd)) u := by
  obtain ⟨u, hu⟩ := exists_fixedPt_rssd hR₀ hΩ_lip hΩ hR_m hR_bdd hT_lip hM_T hT_bdd
    hgradT_lip hgradT_bdd ha hK hcoer hα
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hM_gradT : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
    have hM_TR : 0 ≤ M_T + M_R :=
      add_nonneg hM_T ((abs_nonneg _).trans (hR_bdd x₀ hx₀))
    have hLF_nn : 0 ≤
        (4 * Real.pi * R₀) * (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ)) := by
      positivity
    exact barnafi_fixedPoint_uniqueness ha hK hcoer hα.le hLF_nn
      (norm_rssdForcingOnH_sub_le hR₀ hΩ hR_m hR_bdd hT_lip hT_bdd hgradT_lip hgradT_bdd)
      hsmall hv hu
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [subsingleton_displacementSubspace_of_empty hne v,
      subsingleton_displacementSubspace_of_empty hne u]

/-- **Lemma 3 (`\label{lm:lemma}`, Existence for $\hat{\mathcal{J}}_{R^\#RSSD}$)**:
on a bounded Lipschitz domain $\Omega \subseteq \text{ball } 0\ R_0 \subset \mathbb{R}^2$, for
$\hat\alpha > 0$, the operator $\mathcal{T}_{R^\#RSSD}$ admits at least one fixed point
$u^* \in H$ (hence a weak solution of `\eqref{eq:WeakDIRProblem}` for $R^\#RSSD$). -/
theorem exists_fixedPt_rSharpRssd {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam))
    {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ u : displacementSubspace Ω, K * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    {αhat : ℝ} (hα : 0 < αhat) :
    ∃ u : displacementSubspace Ω,
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd)) u := by
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hM_gradT : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
    have hM_TR : 0 ≤ M_T + M_R :=
      add_nonneg hM_T ((abs_nonneg _).trans (hR_bdd x₀ hx₀))
    let L_F : ℝ :=
      (4 * Real.pi * R₀) ^ 2 * (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))
    let M_F : ℝ :=
      (4 * Real.pi * R₀) ^ 2 *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * M_gradT
    have hLF_nn : 0 ≤ L_F := by
      dsimp only [L_F]
      positivity
    have hMF_nn : 0 ≤ M_F := by
      dsimp only [M_F]
      positivity
    exact barnafi_fixedPoint_existence ha hK hcoer hα hLF_nn
      (norm_rSharpRssdForcingOnH_sub_le hR₀ hΩ hR_m hR_bdd hT_lip hT_bdd hgradT_lip hgradT_bdd)
      hMF_nn
      (norm_rSharpRssdForcingOnH_le_const hR₀ hΩ hR_m hR_bdd hT_lip.continuous hM_T hT_bdd
        hgradT_lip.continuous hgradT_bdd)
      (isCompact_closure_image_of_l2_lipschitz hΩ_lip hLF_nn _
        (norm_rSharpRssdForcingOnH_sub_le_l2 hR₀ hΩ hR_m hR_bdd hT_lip hT_bdd hgradT_lip
          hgradT_bdd)
        Metric.isBounded_closedBall)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, subsingleton_displacementSubspace_of_empty hne _⟩

/-- **Lemma 3 (`\label{lm:lemma}`, Uniqueness for $\hat{\mathcal{J}}_{R^\#RSSD}$)**:
under the hypotheses of `exists_fixedPt_rSharpRssd`, if additionally $\hat\alpha C L_F < 1$ where
$C = 1 / K$ and
$L_F = (4\pi R_0)^2 (M_{\nabla T} \mathrm{Lip}(T) + (M_T + M_R) \mathrm{Lip}(\nabla T))$, then
$\mathcal{T}_{R^\#RSSD}$ admits a **unique** fixed point $u^* \in H$. -/
theorem existsUnique_fixedPt_rSharpRssd {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam))
    {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ u : displacementSubspace Ω, K * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    {αhat : ℝ} (hα : 0 < αhat)
    (hsmall : αhat * (1 / K) *
      ((4 * Real.pi * R₀) ^ 2 * (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))) < 1) :
    ∃! u : displacementSubspace Ω,
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd)) u := by
  obtain ⟨u, hu⟩ := exists_fixedPt_rSharpRssd hR₀ hΩ_lip hΩ hR_m hR_bdd hT_lip hM_T hT_bdd
    hgradT_lip hgradT_bdd ha hK hcoer hα
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hM_gradT : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
    have hM_TR : 0 ≤ M_T + M_R :=
      add_nonneg hM_T ((abs_nonneg _).trans (hR_bdd x₀ hx₀))
    have hLF_nn : 0 ≤
        (4 * Real.pi * R₀) ^ 2 * (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ)) := by
      positivity
    exact barnafi_fixedPoint_uniqueness ha hK hcoer hα.le hLF_nn
      (norm_rSharpRssdForcingOnH_sub_le hR₀ hΩ hR_m hR_bdd hT_lip hT_bdd hgradT_lip hgradT_bdd)
      hsmall hv hu
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [subsingleton_displacementSubspace_of_empty hne v,
      subsingleton_displacementSubspace_of_empty hne u]

end Lemma3FixedPointExistence

end Papers.arxiv_2409_00037
