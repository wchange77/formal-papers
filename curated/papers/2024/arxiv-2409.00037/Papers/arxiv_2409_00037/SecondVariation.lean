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

public import Papers.arxiv_2409_00037.FixedPoints
public import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

import Mathlib.Analysis.Calculus.MeanValue

/-!
# 2D Sobolev $L^4$ Embedding, Second Directional Variation, and Coercivity of $D^2\hat{\mathcal{J}}$

This module formalizes the second-variation estimates of Section 4 (`\eqref{eq:C_B}`) of
`arXiv:2409.00037v1`:
1. **2D Sobolev Embedding $H^1(\Omega; \mathbb{R}^2) \hookrightarrow L^4(\Omega; \mathbb{R}^2)$**:
   on any bounded Lipschitz domain $\Omega \subset \mathbb{R}^2$, every
   $v \in H^1(\Omega; \mathbb{R}^2)$ satisfies
   $\|v\|_{L^4(\Omega; \mathbb{R}^2)} \le C_4 \|v\|_{H^1(\Omega; \mathbb{R}^2)}$.
2. **Second Directional Variation $D^2 T_u[v, w]$**:
   for $T \in C^2$ with bounded Hessian $\nabla^2 T$, $D^2 T_u[v, w] \in L^2(\Omega)$ satisfies
   $\|D^2 T_u[v, v]\|_{L^2(\Omega)} \le K_B \|v\|_{H^1}^2$ and is the $L^2(\Omega)$ directional
   derivative of $u \mapsto \langle \nabla T_u, v \rangle$.
3. **Second Gâteaux Derivatives of $\mathcal{D}_{RSSD}$ and $\mathcal{D}_{R^\#RSSD}$
   (`\eqref{eq:C_B}`)**:
   nonnegativity of the first term, $C_B \|v\|_H^2$ bound (`\eqref{eq:C_B}`) on the second term,
   and coercivity $D^2 \hat{\mathcal{J}}(u)[v, v] \ge (K - \hat\alpha C_B) \|v\|_H^2$ for
   $\hat\alpha \ge 0$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00037

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. 2D Sobolev Embedding $H^1(\Omega; \mathbb{R}^2) \hookrightarrow L^4(\Omega)$ -/

section SobolevL4TwoD

/-- On a bounded Lipschitz domain $\Omega \subset \mathbb{R}^2$, there exists a constant
$C_4 \ge 0$ such that every scalar Sobolev function $w \in W^{1,2}(\Omega)$ lies in $L^4(\Omega)$
with $\int_\Omega |w(x)|^4 \, dx \le (C_4 \|w\|_{W^{1,2}(\Omega)})^4$. -/
theorem exists_l4_bound_w1p_twoD {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C_4 : ℝ, 0 ≤ C_4 ∧ ∀ w : W1p volume Ω 2,
      MemLp (W1p.value w) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), |W1p.value w x| ^ 4 ≤ (C_4 * ‖w‖) ^ 4 := by
  let e := euclideanSplitEquiv (by decide : 0 < 2)
  let g := e.toAffineIsometryEquiv
  obtain ⟨L, hLD_im, hb_im⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ (by decide)
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :=
    ⟨g.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      g.symm.continuous.isOpen_preimage _ Ω.isOpen⟩
  have hΩ'_eq : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) =
      e '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext y
    constructor
    · intro hy
      exact ⟨g.symm y, hy, g.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      change g.symm (g x) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      rwa [g.symm_apply_apply]
  have hLD : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))).IsLipschitzDomainWith L :=
    hΩ'_eq ▸ hLD_im
  have hb : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) :=
    hΩ'_eq ▸ hb_im
  have hfinrank : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) = 2 :=
    e.symm.toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have hsubcrit : (2 : ℝ≥0∞)⁻¹ <
      (4 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) : ℝ≥0∞)⁻¹ := by
    rw [hfinrank, add_comm]
    exact ENNReal.lt_add_right (ENNReal.inv_ne_top.mpr (by norm_num)) (by simp)
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
      (p := 2) (s := 4) (by norm_num) hsubcrit hLD hb
  refine ⟨(C₀ : ℝ), C₀.coe_nonneg, fun w ↦ ?_⟩
  let w' : W1p volume Ω' 2 :=
    W1p.compAffineIsometryEquivL g.symm (rfl : (Ω' : Set _) = g.symm ⁻¹' (Ω : Set _)) w
  have hw'_norm : ‖w'‖ ≤ ‖w‖ :=
    W1p.norm_compAffineIsometryEquivL_le g.symm (rfl : (Ω' : Set _) = g.symm ⁻¹' (Ω : Set _)) w
  have hmp_symm : MeasurePreserving e.symm
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  have help_eq : eLpNorm (W1p.value w) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
      eLpNorm (W1p.value w') 4
        (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))))) := by
    have h1 : eLpNorm (W1p.value w') 4
          (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))))) =
        eLpNorm ((W1p.value w : _ → ℝ) ∘ e.symm) 4
          (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))))) :=
      eLpNorm_congr_ae (W1p.value_compAffineIsometryEquivL_ae g.symm
        (rfl : (Ω' : Set _) = g.symm ⁻¹' (Ω : Set _)) w)
    rw [h1, eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (W1p.value w)) hmp_symm]
  have help_le : eLpNorm (W1p.value w) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      ENNReal.ofReal ((C₀ : ℝ) * ‖w‖) := by
    rw [help_eq]
    calc eLpNorm (W1p.value w') 4 (volume.restrict (Ω' : Set _))
        ≤ (C₀ : ℝ≥0∞) * ‖w'‖ₑ := hC₀ w'
      _ = ENNReal.ofReal ((C₀ : ℝ) * ‖w'‖) := by
          rw [ENNReal.ofReal_mul C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
          exact congrArg ((C₀ : ℝ≥0∞) * ·) (ofReal_norm w').symm
      _ ≤ ENNReal.ofReal ((C₀ : ℝ) * ‖w‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw'_norm C₀.coe_nonneg)
  have hmem : MemLp (W1p.value w) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    help_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  have htoReal :
      (eLpNorm (W1p.value w) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤
        (C₀ : ℝ) * ‖w‖ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) help_le
  have hnorm_eq :=
    hmem.eLpNorm_eq_integral_rpow_norm (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [h4] at hnorm_eq
  have hnonneg_norm :
      0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖W1p.value w x‖ ^ (4 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hpow4 :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), |W1p.value w x| ^ (4 : ℝ)) =
        (eLpNorm (W1p.value w) 4
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal ^ (4 : ℕ) := by
    rw [hnorm_eq, ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg_norm _),
      ← Real.rpow_natCast, ← Real.rpow_mul hnonneg_norm]
    simp [Real.norm_eq_abs]
  have hcast_eq :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), |W1p.value w x| ^ (4 : ℕ)) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), |W1p.value w x| ^ (4 : ℝ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by norm_cast)
  rw [hcast_eq, hpow4]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 4

/-- On a bounded Lipschitz domain $\Omega \subset \mathbb{R}^2$, there exists $C_4 \ge 0$ such
that every vector field $v \in H^1(\Omega; \mathbb{R}^2)$ satisfies
$\int_\Omega \|v(x)\|^4 \, dx \le 4 C_4^4 \|v\|_{H^1}^4$. -/
theorem exists_l4_bound_sobolevH1Vec {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C_4 : ℝ, 0 ≤ C_4 ∧ ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4 := by
  obtain ⟨C_4, hC4, hbound⟩ := exists_l4_bound_w1p_twoD hΩ
  refine ⟨C_4, hC4, fun v ↦ ?_⟩
  have h0 := hbound (v.ofLp 0)
  have h1 := hbound (v.ofLp 1)
  have hint0 : Integrable (fun x ↦ |W1p.value (v.ofLp 0) x| ^ 4)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have h4 : Integrable (fun x ↦ ‖W1p.value (v.ofLp 0) x‖ ^ (4 : ℝ≥0∞).toReal)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_one_iff_integrable.mp (h0.1.norm_rpow (by norm_num) (by norm_num))
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at h4
    convert h4 using 3
    norm_cast
  have hint1 : Integrable (fun x ↦ |W1p.value (v.ofLp 1) x| ^ 4)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have h4 : Integrable (fun x ↦ ‖W1p.value (v.ofLp 1) x‖ ^ (4 : ℝ≥0∞).toReal)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_one_iff_integrable.mp (h1.1.norm_rpow (by norm_num) (by norm_num))
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at h4
    convert h4 using 3
    norm_cast
  have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        2 * (|W1p.value (v.ofLp 0) x| ^ 4 + |W1p.value (v.ofLp 1) x| ^ 4) := by
    filter_upwards [ae_sobolevVecFun_ofLp_zero Ω v, ae_sobolevVecFun_ofLp_one Ω v] with x hv0 hv1
    have hnorm2 : ‖sobolevVecFun Ω v x‖ ^ 2 =
        |W1p.value (v.ofLp 0) x| ^ 2 + |W1p.value (v.ofLp 1) x| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hv0, hv1, sobolevH1VecValueL_apply]
    have hpow4 : ‖sobolevVecFun Ω v x‖ ^ 4 = (‖sobolevVecFun Ω v x‖ ^ 2) ^ 2 := by ring
    rw [hpow4, hnorm2]
    nlinarith [sq_nonneg (|W1p.value (v.ofLp 0) x| ^ 2 - |W1p.value (v.ofLp 1) x| ^ 2)]
  have hint : Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine ((hint0.add hint1).const_mul 2).mono'
      ((measurable_sobolevVecFun Ω v).norm.pow_const 4).aestronglyMeasurable ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    exact hx
  refine ⟨hint, ?_⟩
  have hn0 : ‖v.ofLp 0‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hn1 : ‖v.ofLp 1‖ ≤ ‖v‖ := PiLp.norm_apply_le v 1
  calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4
      ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          2 * (|W1p.value (v.ofLp 0) x| ^ 4 + |W1p.value (v.ofLp 1) x| ^ 4) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
          ((hint0.add hint1).const_mul 2) hpt
    _ = 2 * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), |W1p.value (v.ofLp 0) x| ^ 4) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), |W1p.value (v.ofLp 1) x| ^ 4)) := by
        rw [integral_const_mul, integral_add hint0 hint1]
    _ ≤ 2 * ((C_4 * ‖v.ofLp 0‖) ^ 4 + (C_4 * ‖v.ofLp 1‖) ^ 4) := by
        gcongr
        · exact h0.2
        · exact h1.2
    _ ≤ 2 * ((C_4 * ‖v‖) ^ 4 + (C_4 * ‖v‖) ^ 4) := by
        gcongr
    _ = 4 * C_4 ^ 4 * ‖v‖ ^ 4 := by ring

end SobolevL4TwoD

/-! ### 2. Second Directional Variation $D^2 T_u[v, w]$ in $L^2(\Omega)$ -/

section WarpedSecondVariation

/-- Pointwise second directional variation
$D^2 T_u[v, w](x) := \langle \nabla^2 T(x + u(x))\, v(x), w(x) \rangle$ of the warped template. -/
noncomputable def warpedSecondDerivFun (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v w : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪hessT (x + sobolevVecFun Ω u x) (sobolevVecFun Ω v x), sobolevVecFun Ω w x⟫_ℝ

/-- Measurability of $x \mapsto \langle H(x + u(x)) v(x), w(x) \rangle$ for measurable vector
fields $u, v, w$ and continuous Hessian $H$. -/
private lemma measurable_warpedSecondDeriv_aux
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT)
    {u_fn v_fn w_fn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_m : Measurable u_fn) (hv_m : Measurable v_fn) (hw_m : Measurable w_fn) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ⟪hessT (x + u_fn x) (v_fn x), w_fn x⟫_ℝ) := by
  have h1 : Measurable (fun x ↦ x + u_fn x) :=
    continuous_add.measurable.comp (measurable_id.prodMk hu_m)
  have h2 : Continuous (fun p :
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) ↦
      p.1 p.2) :=
    (ContinuousLinearMap.isBoundedBilinearMap
      (ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))).continuous
  have h3 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ⟪p.1, p.2⟫_ℝ) := continuous_inner
  exact h3.measurable.comp
    ((h2.measurable.comp ((hhessT_cont.measurable.comp h1).prodMk hv_m)).prodMk hw_m)

/-- On a bounded Lipschitz domain $\Omega \subset \mathbb{R}^2$, if $\nabla^2 T$ is continuous
and uniformly bounded ($\|\nabla^2 T(y)\| \le M_{\nabla^2 T}$), then $D^2 T_u[v, w] \in L^2(\Omega)$
for all $u, v, w \in H^1(\Omega; \mathbb{R}^2)$. -/
theorem memLp_warpedSecondDerivFun {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    (u v w : SobolevH1Vec Ω) :
    MemLp (warpedSecondDerivFun Ω hessT u v w) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hm : Measurable (warpedSecondDerivFun Ω hessT u v w) :=
    measurable_warpedSecondDeriv_aux hhessT_cont
      (measurable_sobolevVecFun Ω u) (measurable_sobolevVecFun Ω v) (measurable_sobolevVecFun Ω w)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  obtain ⟨_, _, hL4⟩ := exists_l4_bound_sobolevH1Vec hΩ_lip
  have hM_nn : 0 ≤ M_hessT := (norm_nonneg _).trans (hhessT_bdd 0)
  have hint_dom : Integrable (fun x ↦
      ((1 / 2 : ℝ) * M_hessT ^ 2) * (‖sobolevVecFun Ω v x‖ ^ 4 + ‖sobolevVecFun Ω w x‖ ^ 4))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ((hL4 v).1.add (hL4 w).1).const_mul _
  refine hint_dom.mono' (hm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have habs : |warpedSecondDerivFun Ω hessT u v w x| ≤
      M_hessT * ‖sobolevVecFun Ω v x‖ * ‖sobolevVecFun Ω w x‖ := by
    calc |warpedSecondDerivFun Ω hessT u v w x|
        ≤ ‖hessT (x + sobolevVecFun Ω u x) (sobolevVecFun Ω v x)‖ *
            ‖sobolevVecFun Ω w x‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖hessT (x + sobolevVecFun Ω u x)‖ * ‖sobolevVecFun Ω v x‖) *
            ‖sobolevVecFun Ω w x‖ :=
          mul_le_mul_of_nonneg_right ((hessT _).le_opNorm _) (norm_nonneg _)
      _ ≤ (M_hessT * ‖sobolevVecFun Ω v x‖) * ‖sobolevVecFun Ω w x‖ := by
          gcongr
          exact hhessT_bdd _
  calc (warpedSecondDerivFun Ω hessT u v w x) ^ 2
      = |warpedSecondDerivFun Ω hessT u v w x| ^ 2 := (sq_abs _).symm
    _ ≤ (M_hessT * ‖sobolevVecFun Ω v x‖ * ‖sobolevVecFun Ω w x‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = M_hessT ^ 2 * (‖sobolevVecFun Ω v x‖ ^ 2 * ‖sobolevVecFun Ω w x‖ ^ 2) := by ring
    _ ≤ M_hessT ^ 2 *
          ((1 / 2 : ℝ) * (‖sobolevVecFun Ω v x‖ ^ 4 + ‖sobolevVecFun Ω w x‖ ^ 4)) :=
        mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (‖sobolevVecFun Ω v x‖ ^ 2 - ‖sobolevVecFun Ω w x‖ ^ 2)])
          (sq_nonneg M_hessT)
    _ = ((1 / 2 : ℝ) * M_hessT ^ 2) *
          (‖sobolevVecFun Ω v x‖ ^ 4 + ‖sobolevVecFun Ω w x‖ ^ 4) := by ring

/-- $L^2(\Omega)$ representative of $D^2 T_u[v, w]$. -/
noncomputable def warpedSecondDerivL2 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    (u v w : SobolevH1Vec Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (memLp_warpedSecondDerivFun hΩ_lip hhessT_cont hhessT_bdd u v w).toLp _

/-- Quadratic $H^1(\Omega; \mathbb{R}^2)$ norm bound on the diagonal second variation
$\|D^2 T_u[v, v]\|_{L^2(\Omega)} \le 2 C_4^2 M_{\nabla^2 T} \|v\|_{H^1}^2$ via the 2D Sobolev
embedding $H^1(\Omega; \mathbb{R}^2) \hookrightarrow L^4(\Omega; \mathbb{R}^2)$. -/
theorem norm_warpedSecondDerivL2_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (_hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    (u v : SobolevH1Vec Ω) :
    ‖warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v v‖ ≤
      (2 * C_4 ^ 2 * M_hessT) * ‖v‖ ^ 2 := by
  have hM_nn : 0 ≤ M_hessT := (norm_nonneg _).trans (hhessT_bdd 0)
  have hsq : ‖warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v v‖ ^ 2 ≤
      ((2 * C_4 ^ 2 * M_hessT) * ‖v‖ ^ 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            inner ℝ ((warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v v) x)
              ((warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v v) x)
        = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            (warpedSecondDerivFun Ω hessT u v v x) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards
            [(memLp_warpedSecondDerivFun hΩ_lip hhessT_cont hhessT_bdd u v v).coeFn_toLp]
            with x hx
          dsimp only [warpedSecondDerivL2]
          rw [hx]
          simp [sq]
      _ ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            M_hessT ^ 2 * ‖sobolevVecFun Ω v x‖ ^ 4 := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            ((hL4 v).1.const_mul _) (Filter.Eventually.of_forall fun x ↦ ?_)
          have habs : |warpedSecondDerivFun Ω hessT u v v x| ≤
              M_hessT * ‖sobolevVecFun Ω v x‖ ^ 2 := by
            calc |warpedSecondDerivFun Ω hessT u v v x|
                ≤ ‖hessT (x + sobolevVecFun Ω u x) (sobolevVecFun Ω v x)‖ *
                    ‖sobolevVecFun Ω v x‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖hessT (x + sobolevVecFun Ω u x)‖ * ‖sobolevVecFun Ω v x‖) *
                    ‖sobolevVecFun Ω v x‖ :=
                  mul_le_mul_of_nonneg_right ((hessT _).le_opNorm _) (norm_nonneg _)
              _ ≤ (M_hessT * ‖sobolevVecFun Ω v x‖) * ‖sobolevVecFun Ω v x‖ := by
                  gcongr
                  exact hhessT_bdd _
              _ = M_hessT * ‖sobolevVecFun Ω v x‖ ^ 2 := by ring
          calc (warpedSecondDerivFun Ω hessT u v v x) ^ 2
              = |warpedSecondDerivFun Ω hessT u v v x| ^ 2 := (sq_abs _).symm
            _ ≤ (M_hessT * ‖sobolevVecFun Ω v x‖ ^ 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = M_hessT ^ 2 * ‖sobolevVecFun Ω v x‖ ^ 4 := by ring
      _ = M_hessT ^ 2 *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 :=
          integral_const_mul _ _
      _ ≤ M_hessT ^ 2 * (4 * C_4 ^ 4 * ‖v‖ ^ 4) :=
          mul_le_mul_of_nonneg_left (hL4 v).2 (sq_nonneg _)
      _ = ((2 * C_4 ^ 2 * M_hessT) * ‖v‖ ^ 2) ^ 2 := by ring
  nlinarith [norm_nonneg (warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v v),
    show 0 ≤ (2 * C_4 ^ 2 * M_hessT) * ‖v‖ ^ 2 by positivity]

/-- Helper: measurability of the difference quotient for
$t \mapsto \langle \nabla T_{u + tw}, v \rangle$. -/
private lemma measurable_slope_warpedDeriv
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hgradT_cont : Continuous gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT)
    {u_fn v_fn w_fn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_m : Measurable u_fn) (hv_m : Measurable v_fn) (hw_m : Measurable w_fn) (t : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      t⁻¹ * (⟪gradT (x + u_fn x + t • w_fn x), v_fn x⟫_ℝ - ⟪gradT (x + u_fn x), v_fn x⟫_ℝ) -
        ⟪hessT (x + u_fn x) (w_fn x), v_fn x⟫_ℝ) := by
  have h1 : Measurable (fun x ↦ x + u_fn x) :=
    continuous_add.measurable.comp (measurable_id.prodMk hu_m)
  have h2 : Measurable (fun x ↦ x + u_fn x + t • w_fn x) :=
    continuous_add.measurable.comp
      (h1.prodMk ((continuous_const_smul t).measurable.comp hw_m))
  have h_in : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ⟪p.1, p.2⟫_ℝ) := continuous_inner
  have h_app : Continuous (fun p :
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) ↦
      p.1 p.2) :=
    (ContinuousLinearMap.isBoundedBilinearMap
      (ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))).continuous
  exact (measurable_const.mul
    ((h_in.measurable.comp ((hgradT_cont.measurable.comp h2).prodMk hv_m)).sub
      (h_in.measurable.comp ((hgradT_cont.measurable.comp h1).prodMk hv_m)))).sub
    (h_in.measurable.comp
      ((h_app.measurable.comp ((hhessT_cont.measurable.comp h1).prodMk hw_m)).prodMk hv_m))

/-- $L^2(\Omega)$ directional derivative of $u \mapsto \langle \nabla T_u, v \rangle$
along $w$ is $D^2 T_u[w, v]$. -/
theorem hasDerivAt_warpedDerivL2
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    (u v w : SobolevH1Vec Ω) :
    HasDerivAt (fun t : ℝ ↦ warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t • w) v)
      (warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u w v) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hM_nn : 0 ≤ M_hessT := (norm_nonneg _).trans (hhessT_bdd 0)
  obtain ⟨_, _, hL4⟩ := exists_l4_bound_sobolevH1Vec hΩ_lip
  set u_fn := sobolevVecFun Ω u
  set v_fn := sobolevVecFun Ω v
  set w_fn := sobolevVecFun Ω w
  have hu_m : Measurable u_fn := measurable_sobolevVecFun Ω u
  have hv_m : Measurable v_fn := measurable_sobolevVecFun Ω v
  have hw_m : Measurable w_fn := measurable_sobolevVecFun Ω w
  let q : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
    t⁻¹ * (⟪gradT (x + u_fn x + t • w_fn x), v_fn x⟫_ℝ - ⟪gradT (x + u_fn x), v_fn x⟫_ℝ) -
      ⟪hessT (x + u_fn x) (w_fn x), v_fn x⟫_ℝ
  have hnorm_sq : ∀ t : ℝ,
      ‖t⁻¹ • (warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t • w) v -
          warpedDerivL2 Ω hgradT_cont hgradT_bdd u v) -
        warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u w v‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (q t x) ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        (t⁻¹ • (warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t • w) v -
          warpedDerivL2 Ω hgradT_cont hgradT_bdd u v))
        (warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u w v),
      Lp.coeFn_smul t⁻¹ (warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t • w) v -
        warpedDerivL2 Ω hgradT_cont hgradT_bdd u v),
      Lp.coeFn_sub (warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t • w) v)
        (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v),
      (memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd (u + t • w) v).coeFn_toLp,
      (memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u v).coeFn_toLp,
      (memLp_warpedSecondDerivFun hΩ_lip hhessT_cont hhessT_bdd u w v).coeFn_toLp,
      ae_sobolevVecFun_add Ω u (t • w),
      ae_sobolevVecFun_smul Ω t w] with x h1 h2 h3 h4 h5 h6 ha hs
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, warpedDerivL2_def,
      warpedDerivL2_def]
    dsimp only [warpedSecondDerivL2]
    rw [h4, h5, h6]
    simp only [warpedDerivFun_apply, warpedSecondDerivFun, smul_eq_mul, ha, hs, ← add_assoc,
      RCLike.inner_apply, conj_trivial, sq, q, u_fn, v_fn, w_fn]
  have h_tendsto_int :
      Tendsto (fun t : ℝ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (q t x) ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (0 : ℝ) := by simp
    conv_rhs => rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ (2 * M_hessT ^ 2) * (‖w_fn x‖ ^ 4 + ‖v_fn x‖ ^ 4)) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun (t : ℝ) ↦
        ((measurable_slope_warpedDeriv hgradT_cont hhessT_cont hu_m hv_m hw_m t).pow_const
          2).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun (t : ℝ) (ht : t ≠ 0) ↦ ?_
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hmvt : ‖gradT (x + u_fn x + t • w_fn x) - gradT (x + u_fn x)‖ ≤
          M_hessT * ‖t • w_fn x‖ := by
        have hle := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun y _ ↦ (hgradT_fderiv y).hasFDerivWithinAt)
          (fun y _ ↦ hhessT_bdd y)
          (mem_univ (x + u_fn x))
          (mem_univ (x + u_fn x + t • w_fn x))
        simpa only [add_sub_cancel_left] using hle
      have hq_abs : |q t x| ≤ 2 * M_hessT * ‖w_fn x‖ * ‖v_fn x‖ := by
        have hdiff : ⟪gradT (x + u_fn x + t • w_fn x), v_fn x⟫_ℝ - ⟪gradT (x + u_fn x), v_fn x⟫_ℝ =
            ⟪gradT (x + u_fn x + t • w_fn x) - gradT (x + u_fn x), v_fn x⟫_ℝ :=
          (inner_sub_left _ _ _).symm
        calc |q t x|
            ≤ |t⁻¹ * ⟪gradT (x + u_fn x + t • w_fn x) - gradT (x + u_fn x), v_fn x⟫_ℝ| +
              |⟪hessT (x + u_fn x) (w_fn x), v_fn x⟫_ℝ| := by
              dsimp only [q]
              rw [hdiff]
              exact abs_sub _ _
          _ = |t|⁻¹ * |⟪gradT (x + u_fn x + t • w_fn x) - gradT (x + u_fn x), v_fn x⟫_ℝ| +
              |⟪hessT (x + u_fn x) (w_fn x), v_fn x⟫_ℝ| := by rw [abs_mul, abs_inv]
          _ ≤ |t|⁻¹ * (‖gradT (x + u_fn x + t • w_fn x) - gradT (x + u_fn x)‖ * ‖v_fn x‖) +
              ‖hessT (x + u_fn x) (w_fn x)‖ * ‖v_fn x‖ :=
              add_le_add
                (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
                  (inv_nonneg.mpr (abs_nonneg t)))
                (abs_real_inner_le_norm _ _)
          _ ≤ |t|⁻¹ * ((M_hessT * (|t| * ‖w_fn x‖)) * ‖v_fn x‖) +
              (M_hessT * ‖w_fn x‖) * ‖v_fn x‖ := by
              refine add_le_add ?_ ?_
              · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg t))
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                simpa [norm_smul, Real.norm_eq_abs] using hmvt
              · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                exact ((hessT _).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (hhessT_bdd _) (norm_nonneg _))
          _ = 2 * M_hessT * ‖w_fn x‖ * ‖v_fn x‖ := by
              have habs_ne : |t| ≠ 0 := abs_ne_zero.mpr ht
              field_simp [habs_ne]
              ring
      calc (q t x) ^ 2 = |q t x| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * M_hessT * ‖w_fn x‖ * ‖v_fn x‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
        _ = 4 * M_hessT ^ 2 * (‖w_fn x‖ ^ 2 * ‖v_fn x‖ ^ 2) := by ring
        _ ≤ 4 * M_hessT ^ 2 * ((1 / 2 : ℝ) * (‖w_fn x‖ ^ 4 + ‖v_fn x‖ ^ 4)) :=
            mul_le_mul_of_nonneg_left
              (by nlinarith [sq_nonneg (‖w_fn x‖ ^ 2 - ‖v_fn x‖ ^ 2)]) (by positivity)
        _ = (2 * M_hessT ^ 2) * (‖w_fn x‖ ^ 4 + ‖v_fn x‖ ^ 4) := by ring
    · exact ((hL4 w).1.add (hL4 v).1).const_mul _
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hd_pt : HasDerivAt
          (fun t : ℝ ↦ ⟪gradT (x + u_fn x + t • w_fn x), v_fn x⟫_ℝ)
          ⟪hessT (x + u_fn x) (w_fn x), v_fn x⟫_ℝ 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ x + u_fn x + t • w_fn x) (w_fn x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w_fn x)).const_add (x + u_fn x)
        have hcomp :=
          (hgradT_fderiv (x + u_fn x + (0 : ℝ) • w_fn x)).comp_hasDerivAt (0 : ℝ) hline
        have hinner := hcomp.inner ℝ (hasDerivAt_const (0 : ℝ) (v_fn x))
        simpa using hinner
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd_pt
      have hq_lim : Tendsto (fun t : ℝ ↦ q t x) (𝓝[≠] 0) (𝓝 0) := by
        have hsub_lim := hd_pt.sub_const ⟪hessT (x + u_fn x) (w_fn x), v_fn x⟫_ℝ
        rw [sub_self] at hsub_lim
        simpa [q, slope_def_field, div_eq_inv_mul] using hsub_lim
      simpa using hq_lim.pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := h_tendsto_int.sqrt
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun t ↦ ?_
  have ht0 : u + (0 + t) • w = u + t • w := by rw [zero_add]
  have hu0 : u + (0 : ℝ) • w = u := by simp
  simp only [ht0, hu0, ← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]

end WarpedSecondVariation

/-! ### 3. Second Gâteaux Derivatives of $\mathcal{D}_{RSSD}$ and $\mathcal{D}_{R^\#RSSD}$
(Eq. `\eqref{eq:C_B}`) -/

section SecondGateauxSimilarity

/-- Second directional Gâteaux derivative of $\mathcal{D}_{RSSD}(R, T; u)$ along $(v, w)$
(Section 4, Theorem 2 proof):
$$D^2\mathcal{D}_{RSSD}(R, T; u)[v, w] :=
  \langle \mathcal{R}^\#\mathcal{R}(\nabla T_u \cdot v), \nabla T_u \cdot w \rangle_{L^2(\Omega)} +
  \langle \mathcal{R}^\#\mathcal{R}(T_u - R), D^2 T_u[w, v] \rangle_{L^2(\Omega)}.$$ -/
noncomputable def rssdSecondDiffDual {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    (u v w : SobolevH1Vec Ω) : ℝ :=
  ⟪radonNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v),
      warpedDerivL2 Ω hgradT_cont hgradT_bdd u w⟫_ℝ +
    ⟪radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
      warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u w v⟫_ℝ

/-- Unfolding of `rssdSecondDiffDual`. -/
theorem rssdSecondDiffDual_apply {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    (u v w : SobolevH1Vec Ω) :
    rssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
      hhessT_cont hhessT_bdd u v w =
      ⟪radonNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v),
          warpedDerivL2 Ω hgradT_cont hgradT_bdd u w⟫_ℝ +
        ⟪radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
          warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u w v⟫_ℝ :=
  rfl

/-- Second directional Gâteaux derivative of $\mathcal{D}_{R^\#RSSD}(R, T; u)$ along $(v, w)$:
$$D^2\mathcal{D}_{R^\#RSSD}(R, T; u)[v, w] :=
  \langle (\mathcal{R}^\#\mathcal{R})^2(\nabla T_u \cdot v),
    \nabla T_u \cdot w \rangle_{L^2(\Omega)} +
  \langle (\mathcal{R}^\#\mathcal{R})^2(T_u - R), D^2 T_u[w, v] \rangle_{L^2(\Omega)}.$$ -/
noncomputable def rSharpRssdSecondDiffDual {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    (u v w : SobolevH1Vec Ω) : ℝ :=
  ⟪backprojNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v),
      warpedDerivL2 Ω hgradT_cont hgradT_bdd u w⟫_ℝ +
    ⟪backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
      warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u w v⟫_ℝ

/-- Unfolding of `rSharpRssdSecondDiffDual`. -/
theorem rSharpRssdSecondDiffDual_apply {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    (u v w : SobolevH1Vec Ω) :
    rSharpRssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
      hhessT_cont hhessT_bdd u v w =
      ⟪backprojNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v),
          warpedDerivL2 Ω hgradT_cont hgradT_bdd u w⟫_ℝ +
        ⟪backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
          warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u w v⟫_ℝ :=
  rfl

/-- Helper: derivative at $t = 0$ of
$t \mapsto \langle A(T_{u + tw} - R), \langle \nabla T_{u + tw}, v \rangle \rangle_{L^2(\Omega)}$.
-/
private theorem hasDerivAt_op_residual_inner_warpedDeriv_zero {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (A : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hA_symm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    (u v w : SobolevH1Vec Ω) :
    HasDerivAt
      (fun t : ℝ ↦
        ⟪A (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd (u + t • w)),
          warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t • w) v⟫_ℝ)
      (⟪A (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v),
          warpedDerivL2 Ω hgradT_cont hgradT_bdd u w⟫_ℝ +
        ⟪A (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
          warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u w v⟫_ℝ) 0 := by
  have hw := hasDerivAt_warpedImageL2 hΩ hT_grad hT_cont hT_bdd hgradT_cont hgradT_bdd u w
  have hres : HasDerivAt (fun t : ℝ ↦ warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd (u + t • w))
      (warpedDerivL2 Ω hgradT_cont hgradT_bdd u w) 0 := by
    simpa [warpedResidualL2_def] using hw.sub_const (imageL2 hΩ hR_m hR_bdd)
  have hf : HasDerivAt
      (fun t : ℝ ↦ A (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd (u + t • w)))
      (A (warpedDerivL2 Ω hgradT_cont hgradT_bdd u w)) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 hres
  have hg : HasDerivAt
      (fun t : ℝ ↦ warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t • w) v)
      (warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u w v) 0 :=
    hasDerivAt_warpedDerivL2 hΩ_lip hgradT_cont hgradT_bdd hgradT_fderiv hhessT_cont
      hhessT_bdd u v w
  have hin := hf.inner ℝ hg
  have hf0 : A (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd (u + (0 : ℝ) • w)) =
      A (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u) := by simp
  have hg0 : warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + (0 : ℝ) • w) v =
      warpedDerivL2 Ω hgradT_cont hgradT_bdd u v := by simp
  rw [hf0, hg0] at hin
  convert hin using 1
  rw [add_comm]
  congr 1
  exact (hA_symm _ _).trans (real_inner_comm _ _)

/-- At every $t_0 \in \mathbb{R}$, $\frac{d}{dt}\big|_{t=t_0} D\mathcal{D}_{RSSD}(R, T; u + tw)[v] =
D^2\mathcal{D}_{RSSD}(R, T; u + t_0 w)[v, w]$. -/
theorem hasDerivAt_rssdDiffDual_at {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    (u v w : SobolevH1Vec Ω) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd (u + t • w) v)
      (rssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
        hhessT_cont hhessT_bdd (u + t₀ • w) v w) t₀ := by
  have hd0 := hasDerivAt_op_residual_inner_warpedDeriv_zero hΩ_lip hΩ (radonNormalOp hR₀ hΩ)
    (inner_radonNormalOp_symm hR₀ hΩ)
    hR_m hR_bdd hT_grad hT_cont hT_bdd hgradT_cont hgradT_bdd hgradT_fderiv hhessT_cont hhessT_bdd
    (u + t₀ • w) v w
  let shift : ℝ → ℝ := fun t ↦ t - t₀
  have hshift_f : HasDerivAt shift 1 t₀ := (hasDerivAt_id' t₀).sub_const t₀
  have hd0_pt : HasDerivAt
      (fun s : ℝ ↦
        ⟪radonNormalOp hR₀ hΩ
            (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd (u + t₀ • w + s • w)),
          warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t₀ • w + s • w) v⟫_ℝ)
      (⟪radonNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t₀ • w) v),
          warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t₀ • w) w⟫_ℝ +
        ⟪radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd (u + t₀ • w)),
          warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd (u + t₀ • w) w v⟫_ℝ)
      (shift t₀) := by
    simpa only [shift, sub_self] using hd0
  have hshift := hd0_pt.comp t₀ hshift_f
  simp only [mul_one] at hshift
  convert hshift using 1
  · ext t
    have hu_shift : (u + t₀ • w) + (t - t₀) • w = u + t • w := by
      rw [add_assoc, ← add_smul, add_sub_cancel]
    simp only [Function.comp_apply, shift, hu_shift]
    rfl
  · rfl

/-- At every $t_0 \in \mathbb{R}$,
$\frac{d}{dt}\big|_{t=t_0} D\mathcal{D}_{R^\#RSSD}(R, T; u + tw)[v] =
D^2\mathcal{D}_{R^\#RSSD}(R, T; u + t_0 w)[v, w]$. -/
theorem hasDerivAt_rSharpRssdDiffDual_at {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    (u v w : SobolevH1Vec Ω) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd (u + t • w) v)
      (rSharpRssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
        hhessT_cont hhessT_bdd (u + t₀ • w) v w) t₀ := by
  have hd0 := hasDerivAt_op_residual_inner_warpedDeriv_zero hΩ_lip hΩ (backprojNormalOp hR₀ hΩ)
    (inner_backprojNormalOp_symm hR₀ hΩ)
    hR_m hR_bdd hT_grad hT_cont hT_bdd hgradT_cont hgradT_bdd hgradT_fderiv hhessT_cont hhessT_bdd
    (u + t₀ • w) v w
  let shift : ℝ → ℝ := fun t ↦ t - t₀
  have hshift_f : HasDerivAt shift 1 t₀ := (hasDerivAt_id' t₀).sub_const t₀
  have hd0_pt : HasDerivAt
      (fun s : ℝ ↦
        ⟪backprojNormalOp hR₀ hΩ
            (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd (u + t₀ • w + s • w)),
          warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t₀ • w + s • w) v⟫_ℝ)
      (⟪backprojNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t₀ • w) v),
          warpedDerivL2 Ω hgradT_cont hgradT_bdd (u + t₀ • w) w⟫_ℝ +
        ⟪backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd (u + t₀ • w)),
          warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd (u + t₀ • w) w v⟫_ℝ)
      (shift t₀) := by
    simpa only [shift, sub_self] using hd0
  have hshift := hd0_pt.comp t₀ hshift_f
  simp only [mul_one] at hshift
  convert hshift using 1
  · ext t
    have hu_shift : (u + t₀ • w) + (t - t₀) • w = u + t • w := by
      rw [add_assoc, ← add_smul, add_sub_cancel]
    simp only [Function.comp_apply, shift, hu_shift]
    rfl
  · rfl

/-- Nonnegativity of the first term of $D^2\mathcal{D}_{RSSD}(R, T; u)[v, v]$
(Section 4, Theorem 2 proof):
$\langle \mathcal{R}^\#\mathcal{R}(\nabla T_u \cdot v), \nabla T_u \cdot v \rangle_{L^2(\Omega)} =
\|\mathcal{R}(\nabla T_u \cdot v)\|_{L^2(\Sigma)}^2 \ge 0$. -/
theorem rssdSecondDiffDual_first_nonneg {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u v : SobolevH1Vec Ω) :
    0 ≤ ⟪radonNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v),
      warpedDerivL2 Ω hgradT_cont hgradT_bdd u v⟫_ℝ :=
  inner_radonNormalOp_self_nonneg hR₀ hΩ _

/-- Nonnegativity of the first term of $D^2\mathcal{D}_{R^\#RSSD}(R, T; u)[v, v]$:
$\langle (\mathcal{R}^\#\mathcal{R})^2(\nabla T_u \cdot v),
  \nabla T_u \cdot v \rangle_{L^2(\Omega)} =
\|\mathcal{R}^\#\mathcal{R}(\nabla T_u \cdot v)\|_{L^2(\Omega)}^2 \ge 0$. -/
theorem rSharpRssdSecondDiffDual_first_nonneg {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u v : SobolevH1Vec Ω) :
    0 ≤ ⟪backprojNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v),
      warpedDerivL2 Ω hgradT_cont hgradT_bdd u v⟫_ℝ :=
  inner_backprojNormalOp_self_nonneg hR₀ hΩ _

/-- **Equation `\eqref{eq:C_B}` (for $RSSD$)**:
$\bigl|\langle \mathcal{R}^\#\mathcal{R}(T_u - R), D^2 T_u[v, v] \rangle_{L^2(\Omega)}\bigr| \le
C_B \|v\|_H^2$ uniformly in $u, v \in H$. -/
theorem abs_rssdSecondDiffDual_second_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    (u : SobolevH1Vec Ω) (v : displacementSubspace Ω) :
    |⟪radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
        warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v.1 v.1⟫_ℝ| ≤
      ((4 * Real.pi * R₀) *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)) * ‖v‖ ^ 2 := by
  have hM_hessT : 0 ≤ M_hessT := (norm_nonneg _).trans (hhessT_bdd 0)
  have hres : ‖warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u‖ ≤
      M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
        ‖imageL2 hΩ hR_m hR_bdd‖ := by
    calc ‖warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u‖
        ≤ ‖warpedImageL2 hΩ hT_cont hT_bdd u‖ + ‖imageL2 hΩ hR_m hR_bdd‖ := norm_sub_le _ _
      _ ≤ M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖ :=
          add_le_add_left (norm_warpedImageL2_le hΩ hT_cont hM_T hT_bdd u) _
  have hop : ‖radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ ≤
      (4 * Real.pi * R₀) *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) :=
    ((radonNormalOp hR₀ hΩ).le_opNorm _).trans
      (mul_le_mul (norm_radonNormalOp_le hR₀ hΩ) hres (norm_nonneg _) (by positivity))
  have hd2 := norm_warpedSecondDerivL2_le hΩ_lip hhessT_cont hhessT_bdd hC4 hL4 u v.1
  calc |⟪radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
          warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v.1 v.1⟫_ℝ|
      ≤ ‖radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ *
          ‖warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v.1 v.1‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ((4 * Real.pi * R₀) *
          (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖)) * ((2 * C_4 ^ 2 * M_hessT) * ‖v.1‖ ^ 2) :=
        mul_le_mul hop hd2 (norm_nonneg _) (by positivity)
    _ = ((4 * Real.pi * R₀) *
          (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)) * ‖v‖ ^ 2 := by
        change _ = _ * ‖v.1‖ ^ 2
        ring

/-- **Equation `\eqref{eq:C_B}` (for $R^\#RSSD$)**:
$\bigl|\langle (\mathcal{R}^\#\mathcal{R})^2(T_u - R), D^2 T_u[v, v] \rangle_{L^2(\Omega)}\bigr|
\le C_{B, R^\#RSSD} \|v\|_H^2$ uniformly in $u, v \in H$. -/
theorem abs_rSharpRssdSecondDiffDual_second_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    (u : SobolevH1Vec Ω) (v : displacementSubspace Ω) :
    |⟪backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
        warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v.1 v.1⟫_ℝ| ≤
      ((4 * Real.pi * R₀) ^ 2 *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)) * ‖v‖ ^ 2 := by
  have hM_hessT : 0 ≤ M_hessT := (norm_nonneg _).trans (hhessT_bdd 0)
  have hres : ‖warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u‖ ≤
      M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
        ‖imageL2 hΩ hR_m hR_bdd‖ := by
    calc ‖warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u‖
        ≤ ‖warpedImageL2 hΩ hT_cont hT_bdd u‖ + ‖imageL2 hΩ hR_m hR_bdd‖ := norm_sub_le _ _
      _ ≤ M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖ :=
          add_le_add_left (norm_warpedImageL2_le hΩ hT_cont hM_T hT_bdd u) _
  have hop : ‖backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ ≤
      (4 * Real.pi * R₀) ^ 2 *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) :=
    ((backprojNormalOp hR₀ hΩ).le_opNorm _).trans
      (mul_le_mul (norm_backprojNormalOp_le hR₀ hΩ) hres (norm_nonneg _) (by positivity))
  have hd2 := norm_warpedSecondDerivL2_le hΩ_lip hhessT_cont hhessT_bdd hC4 hL4 u v.1
  calc |⟪backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
          warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v.1 v.1⟫_ℝ|
      ≤ ‖backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ *
          ‖warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v.1 v.1‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ((4 * Real.pi * R₀) ^ 2 *
          (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖)) * ((2 * C_4 ^ 2 * M_hessT) * ‖v.1‖ ^ 2) :=
        mul_le_mul hop hd2 (norm_nonneg _) (by positivity)
    _ = ((4 * Real.pi * R₀) ^ 2 *
          (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)) * ‖v‖ ^ 2 := by
        change _ = _ * ‖v.1‖ ^ 2
        ring

/-- **Coercivity of the Second Variation $D^2\hat{\mathcal{J}}_{RSSD}(u)[v, v]$**
(Section 4, Theorem 2 proof):
for $0 \le \hat\alpha$,
$D^2\hat{\mathcal{J}}_{RSSD}(u)[v, v] =
  a(v, v) + \hat\alpha D^2\mathcal{D}_{RSSD}(R, T; u)[v, v] \ge
(K - \hat\alpha C_B) \|v\|_H^2$. -/
theorem secondVariation_adaptedDirFunctionalRSSD_ge {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam K αhat : ℝ}
    (hcoer : ∀ v : displacementSubspace Ω, K * ‖v‖ ^ 2 ≤ elasticBilin μ lam v.1 v.1)
    (hα : 0 ≤ αhat) (u : SobolevH1Vec Ω) (v : displacementSubspace Ω) :
    (K - αhat *
      ((4 * Real.pi * R₀) *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))) * ‖v‖ ^ 2 ≤
      elasticBilin μ lam v.1 v.1 +
        αhat * rssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
          hhessT_cont hhessT_bdd u v.1 v.1 := by
  let C_B : ℝ := (4 * Real.pi * R₀) *
    (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
      ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)
  have h1 : 0 ≤ ⟪radonNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1),
      warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1⟫_ℝ :=
    rssdSecondDiffDual_first_nonneg hR₀ hΩ hgradT_cont hgradT_bdd u v.1
  have h2 := (abs_le.mp (abs_rssdSecondDiffDual_second_le hR₀ hΩ_lip hΩ hR_m hR_bdd
    hT_cont hM_T hT_bdd hhessT_cont hhessT_bdd hC4 hL4 u v)).1
  have hd2 : -C_B * ‖v‖ ^ 2 ≤
      rssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
        hhessT_cont hhessT_bdd u v.1 v.1 := by
    dsimp only [rssdSecondDiffDual]
    linarith
  have ha := hcoer v
  nlinarith

/-- **Coercivity of the Second Variation $D^2\hat{\mathcal{J}}_{R^\#RSSD}(u)[v, v]$**:
$a(v, v) + \hat\alpha D^2\mathcal{D}_{R^\#RSSD}(R, T; u)[v, v] \ge
(K - \hat\alpha C_{B, R^\#RSSD}) \|v\|_H^2$. -/
theorem secondVariation_adaptedDirFunctionalRSharpRSSD_ge {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam K αhat : ℝ}
    (hcoer : ∀ v : displacementSubspace Ω, K * ‖v‖ ^ 2 ≤ elasticBilin μ lam v.1 v.1)
    (hα : 0 ≤ αhat) (u : SobolevH1Vec Ω) (v : displacementSubspace Ω) :
    (K - αhat *
      ((4 * Real.pi * R₀) ^ 2 *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))) * ‖v‖ ^ 2 ≤
      elasticBilin μ lam v.1 v.1 +
        αhat * rSharpRssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont
          hgradT_bdd hhessT_cont hhessT_bdd u v.1 v.1 := by
  let C_B : ℝ := (4 * Real.pi * R₀) ^ 2 *
    (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
      ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)
  have h1 : 0 ≤ ⟪backprojNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1),
      warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1⟫_ℝ :=
    rSharpRssdSecondDiffDual_first_nonneg hR₀ hΩ hgradT_cont hgradT_bdd u v.1
  have h2 := (abs_le.mp (abs_rSharpRssdSecondDiffDual_second_le hR₀ hΩ_lip hΩ hR_m hR_bdd
    hT_cont hM_T hT_bdd hhessT_cont hhessT_bdd hC4 hL4 u v)).1
  have hd2 : -C_B * ‖v‖ ^ 2 ≤
      rSharpRssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
        hhessT_cont hhessT_bdd u v.1 v.1 := by
    dsimp only [rSharpRssdSecondDiffDual]
    linarith
  have ha := hcoer v
  nlinarith

end SecondGateauxSimilarity

end Papers.arxiv_2409_00037
