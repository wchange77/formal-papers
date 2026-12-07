module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Louis Antonsanti, Joan Glaunès,
   Thomas Benseghir, Vincent Jugnon, Irène Kaltenmark, "Partial Matching in the Space of
   Varifolds", arXiv:2103.12441 (v1), https://arxiv.org/abs/2103.12441. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12441.Dissimilarity
public import Papers.arxiv_2103_12441.FlowConvergence
public import Papers.arxiv_2103_12441.InclusionDissimilarity
public import Papers.arxiv_2103_12441.ShapePushforward

import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# LDDMM Variational Existence for Normalized Partial Varifold Matching (Proposition 5)

Formalization of Section 2.4 of `arXiv:2103.12441v1` (*Partial Matching in
the Space of Varifolds*), proved under standard Lean axioms:

* Uniform inverse-derivative bounds under uniform $C^1$-diffeomorphism convergence on compact sets
  (`exists_inv_fderiv_bound_of_tendstoUniformlyOn`) and RKHS norm convergence
  $\|\omega_{\phi_1^{v_n}(S)} - \omega_{\phi_1^{v_0}(S)}\|_W \to 0$ under weak convergence
  $v_n \rightharpoonup v_0$ in $L_V^2$ (`tendsto_shapeRepresenter_flowEndpoint_of_weakTendsto`).
* Pointwise difference formula (`normalizedDiscrepancy_sub_eq`), quantitative Lipschitz estimate
  under positive target representer infimum (`abs_normalizedDiscrepancy_sub_le_of_pos_inf`), and
  unconditional uniform convergence of $f_n \to f_*$ and $g \circ f_n \to g \circ f_*$
  (`tendstoUniformly_normalizedDiscrepancy_of_tendsto_representer`,
  `tendstoUniformly_posSqThreshold_normalizedDiscrepancy`,
  `tendsto_normalizedThresholdC0_of_tendsto_representer`).
* Continuity identity (Eq. (4),
  `normalizedPartialDissimilarity_sub_eq_shapeC0Varifold_sub`) and weak sequential continuity of
  $v \mapsto \underline{\Delta}_\epsilon(\phi_1^v(S), T)$ on $L_V^2$
  (`tendsto_normalizedPartialDissimilarity_flowEndpoint_of_weakTendsto`).
* **Proposition 5 (`proposition_5_exists_lddmm_minimizer`)**: existence of a global minimizer in
  $L_V^2$ of the LDDMM partial matching objective
  $J(v) = \lambda \int_0^1 \|v_t\|_V^2 \, dt + \underline{\Delta}_\epsilon(\phi_1^v(S), T)$, plus a
  joint intended-domain instantiation on planar Gaussian curves
  (`exists_gaussian_lddmm_partial_matching_solution`).

## Main declarations

* `Papers.arxiv_2103_12441.exists_inv_fderiv_bound_of_tendstoUniformlyOn`,
  `Papers.arxiv_2103_12441.tendsto_shapeRepresenter_flowEndpoint_of_weakTendsto`
* `Papers.arxiv_2103_12441.normalizedDiscrepancy_sub_eq`,
  `Papers.arxiv_2103_12441.abs_normalizedDiscrepancy_le`,
  `Papers.arxiv_2103_12441.abs_normalizedDiscrepancy_sub_le_of_pos_inf`,
  `Papers.arxiv_2103_12441.tendstoUniformly_normalizedDiscrepancy_of_tendsto_representer`,
  `Papers.arxiv_2103_12441.tendstoUniformly_posSqThreshold_normalizedDiscrepancy`,
  `Papers.arxiv_2103_12441.tendsto_normalizedThresholdC0_of_tendsto_representer`
* `Papers.arxiv_2103_12441.normalizedPartialDissimilarity_sub_eq_shapeC0Varifold_sub`,
  `Papers.arxiv_2103_12441.tendsto_normalizedPartialDissimilarity_flowEndpoint_of_weakTendsto`
* `Papers.arxiv_2103_12441.lddmmPartialMatchingObjective`,
  `Papers.arxiv_2103_12441.proposition_5_exists_lddmm_minimizer_of_nonneg`,
  `Papers.arxiv_2103_12441.proposition_5_exists_lddmm_minimizer`,
  `Papers.arxiv_2103_12441.exists_gaussian_lddmm_partial_matching_solution`

## Source correspondence

In `template.tex` (`arXiv:2103.12441v1`), Section 2.4
(lines 314–361): LDDMM partial matching variational problem and Proposition 5
(lines 320–324), Eq. (4) (lines 332–336), area-formula weak continuity
reduction (lines 337–349), representer convergence (line 354), discrepancy and threshold uniform
convergence (lines 350–360).
-/

public section

namespace Papers.arxiv_2103_12441

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal ZeroAtInfty

/-! ### 1. Flow-Deformed Representer Convergence (`template.tex:354`) -/

private lemma exists_single_inv_fderiv_bound {d : ℕ}
    (ψ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ x ∈ K, ‖fderiv ℝ ψ.symm (ψ x)‖ ≤ B := by
  have hcont_symm : Continuous (fderiv ℝ ψ.symm) :=
    (contMDiff_iff_contDiff.mp ψ.contMDiff_invFun).continuous_fderiv one_ne_zero
  exact hK.exists_bound_of_continuousOn (hcont_symm.comp ψ.continuous).continuousOn

private lemma exists_prefix_inv_fderiv_bound {d : ℕ}
    (φ : ℕ → Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∀ N : ℕ, ∃ B : ℝ, ∀ n < N, ∀ x ∈ K, ‖fderiv ℝ (φ n).symm (φ n x)‖ ≤ B
  | 0 => ⟨0, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
  | N + 1 => by
    obtain ⟨B₁, hB₁⟩ := exists_prefix_inv_fderiv_bound φ hK N
    obtain ⟨B₂, hB₂⟩ := exists_single_inv_fderiv_bound (φ N) hK
    refine ⟨max B₁ B₂, fun n hn x hx ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact (hB₁ n hlt x hx).trans (le_max_left B₁ B₂)
    · exact (hB₂ x hx).trans (le_max_right B₁ B₂)

/-- If a sequence of $C^1$-diffeomorphisms $\phi_n$ satisfies $d\phi_n \to d\phi_0$ uniformly on a
compact set $K \subseteq \mathbb{R}^d$, then the inverse differentials $d_{\phi_n(x)} \phi_n^{-1}$
are uniformly bounded in operator norm over all $n \in \mathbb{N}$ and $x \in K$. -/
theorem exists_inv_fderiv_bound_of_tendstoUniformlyOn {d : ℕ}
    {φ : ℕ → Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    {φ₀ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hfderiv :
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (φ n) x) (fun x ↦ fderiv ℝ φ₀ x) atTop K) :
    ∃ L : ℝ, ∀ n, ∀ x ∈ K, ‖fderiv ℝ (φ n).symm (φ n x)‖ ≤ L := by
  obtain ⟨B₀, hB₀⟩ := exists_single_inv_fderiv_bound φ₀ hK
  let M₀ : ℝ := max 1 B₀
  have hM₀_ge : 1 ≤ M₀ := le_max_left 1 B₀
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_ge
  have hev := (Metric.tendstoUniformlyOn_iff.mp hfderiv) (1 / (2 * M₀)) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨B_pre, hB_pre⟩ := exists_prefix_inv_fderiv_bound φ hK N
  refine ⟨max B_pre (2 * M₀), fun n x hx ↦ ?_⟩
  rcases lt_or_ge n N with hlt | hge
  · exact (hB_pre n hlt x hx).trans (le_max_left _ _)
  · refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_).trans
      (le_max_right _ _)
    let z : EuclideanSpace ℝ (Fin d) := (diffeomorphFDerivCLE (φ n) x).symm y
    have hz_eq : fderiv ℝ (φ n).symm (φ n x) y = z :=
      (diffeomorphFDerivCLE_symm_apply (φ n) x y).symm
    have hφn_z : fderiv ℝ (φ n) x z = y := by
      simpa only [diffeomorphFDerivCLE_apply] using
        (diffeomorphFDerivCLE (φ n) x).apply_symm_apply y
    have hz_inv₀ : z = fderiv ℝ φ₀.symm (φ₀ x) (fderiv ℝ φ₀ x z) := by
      simpa only [diffeomorphFDerivCLE_apply, diffeomorphFDerivCLE_symm_apply] using
        ((diffeomorphFDerivCLE φ₀ x).symm_apply_apply z).symm
    have hdiff_op : ‖fderiv ℝ (φ n) x - fderiv ℝ φ₀ x‖ ≤ 1 / (2 * M₀) := by
      have hd := hN n hge x hx
      rw [dist_comm, dist_eq_norm] at hd
      exact hd.le
    have hφ0_z : fderiv ℝ φ₀ x z = y - (fderiv ℝ (φ n) x - fderiv ℝ φ₀ x) z := by
      rw [sub_apply, hφn_z, sub_sub_cancel]
    have hM₀_x : ‖fderiv ℝ φ₀.symm (φ₀ x)‖ ≤ M₀ := (hB₀ x hx).trans (le_max_right 1 B₀)
    have hz_step : ‖z‖ ≤ M₀ * (‖y‖ + (1 / (2 * M₀)) * ‖z‖) := by
      calc ‖z‖ = ‖fderiv ℝ φ₀.symm (φ₀ x) (fderiv ℝ φ₀ x z)‖ := congrArg norm hz_inv₀
        _ ≤ ‖fderiv ℝ φ₀.symm (φ₀ x)‖ * ‖fderiv ℝ φ₀ x z‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₀ * ‖y - (fderiv ℝ (φ n) x - fderiv ℝ φ₀ x) z‖ :=
            mul_le_mul hM₀_x (by rw [hφ0_z]) (norm_nonneg _) hM₀_pos.le
        _ ≤ M₀ * (‖y‖ + ‖(fderiv ℝ (φ n) x - fderiv ℝ φ₀ x) z‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) hM₀_pos.le
        _ ≤ M₀ * (‖y‖ + ‖fderiv ℝ (φ n) x - fderiv ℝ φ₀ x‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_right (ContinuousLinearMap.le_opNorm _ _) _) hM₀_pos.le
        _ ≤ M₀ * (‖y‖ + (1 / (2 * M₀)) * ‖z‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_right (mul_le_mul_of_nonneg_right hdiff_op (norm_nonneg z)) _)
              hM₀_pos.le
    have hhalf : M₀ * (‖y‖ + (1 / (2 * M₀)) * ‖z‖) = M₀ * ‖y‖ + ‖z‖ / 2 := by
      field_simp [hM₀_pos.ne']
    rw [hz_eq]
    linarith

/-- **Flow-deformed representer convergence** (`template.tex:354`, [7, Corollary 1]): if
$v_n \rightharpoonup v_0$ weakly in `VelocitySpace V`, then the RKHS representers of the endpoint
deformed shapes satisfy $\omega_{\phi_1^{v_n}(S)} \to \omega_{\phi_1^{v_0}(S)}$ in the norm of $W$.
-/
theorem tendsto_shapeRepresenter_flowEndpoint_of_weakTendsto {d : ℕ} [NeZero d]
    {kind : ShapeKind}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FunLike V (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]
    [IsAdmissibleVelocitySpace d V]
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t]
    (S : OrientedShape d kind)
    {v : ℕ → VelocitySpace V} {v₀ : VelocitySpace V}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (VelocitySpace V) (v n)) atTop
      (𝓝 (toWeakSpace ℝ (VelocitySpace V) v₀))) :
    Tendsto
      (fun n ↦ shapeRepresenter W k_e k_t (S.pushforward (flowEndpointDiffeomorph (v n))))
      atTop
      (𝓝 (shapeRepresenter W k_e k_t (S.pushforward (flowEndpointDiffeomorph v₀)))) := by
  have hφ := tendstoUniformlyOn_flowEndpoint_of_weakTendsto hw S.isCompact
  have hfderiv := tendstoUniformlyOn_fderiv_flowEndpoint_of_weakTendsto hw S.isCompact
  exact tendsto_shapeRepresenter_pushforward W k_e k_t S hφ hfderiv
    (exists_inv_fderiv_bound_of_tendstoUniformlyOn S.isCompact hfderiv)

/-! ### 2. Uniform Convergence of `normalizedDiscrepancy` and `normalizedThresholdC0` -/

section DiscrepancyConvergence

variable {d : ℕ} [NeZero d] {kind : ShapeKind}
  (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
  (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (k_t : UnitSphere d → UnitSphere d → ℝ)
  [IsVarifoldKernelPair d W k_e k_t]

private lemma abs_shapeRepresenter_sub_le (S₁ S₂ : OrientedShape d kind)
    (p : VarifoldPhaseSpace d) :
    |shapeRepresenter W k_e k_t S₁ p - shapeRepresenter W k_e k_t S₂ p| ≤
      ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ *
        ‖shapeRepresenter W k_e k_t S₁ - shapeRepresenter W k_e k_t S₂‖ := by
  have h := norm_varifoldRKHS_apply_le W k_e k_t
    (shapeRepresenter W k_e k_t S₁ - shapeRepresenter W k_e k_t S₂) p
  rwa [RKHS.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h

/-- Pointwise decomposition of `normalizedDiscrepancy` differences (`template.tex:351–352`,
Eqs. (5)–(6)). -/
theorem normalizedDiscrepancy_sub_eq {ε : ℝ} (hε : 0 ≤ ε)
    (S₁ S₂ T : OrientedShape d kind) (p : VarifoldPhaseSpace d) :
    normalizedDiscrepancy W k_e k_t ε S₁ T p - normalizedDiscrepancy W k_e k_t ε S₂ T p =
      (shapeRepresenter W k_e k_t S₁ p - shapeRepresenter W k_e k_t S₂ p) -
        ∫ y in T.carrier,
          (smoothMinOne ε
              (shapeRepresenter W k_e k_t S₁ p /
                shapeRepresenter W k_e k_t T (y, T.orientSphere y)) -
            smoothMinOne ε
              (shapeRepresenter W k_e k_t S₂ p /
                shapeRepresenter W k_e k_t T (y, T.orientSphere y))) *
            varifoldKernel k_e k_t p (y, T.orientSphere y)
          ∂μHE[kind.dim d] := by
  rw [normalizedDiscrepancy_def, normalizedDiscrepancy_def]
  have h1 := integrableOn_normalizedWeight W k_e k_t hε S₁ T p
  have h2 := integrableOn_normalizedWeight W k_e k_t hε S₂ T p
  have hsub :
      (∫ y in T.carrier,
          smoothMinOne ε
            (shapeRepresenter W k_e k_t S₁ p /
              shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
            varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d]) -
        (∫ y in T.carrier,
          smoothMinOne ε
            (shapeRepresenter W k_e k_t S₂ p /
              shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
            varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d]) =
      ∫ y in T.carrier,
        (smoothMinOne ε
            (shapeRepresenter W k_e k_t S₁ p /
              shapeRepresenter W k_e k_t T (y, T.orientSphere y)) -
          smoothMinOne ε
            (shapeRepresenter W k_e k_t S₂ p /
              shapeRepresenter W k_e k_t T (y, T.orientSphere y))) *
          varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d] := by
    rw [← integral_sub h1 h2]
    exact setIntegral_congr_fun T.measurableSet_carrier fun _ _ ↦ (sub_mul _ _ _).symm
  linarith

/-- Uniform $L^\infty$ bound on `normalizedDiscrepancy W k_e k_t ε S T` controlled by the RKHS
norms of $\omega_S$ and $\omega_T$ (`template.tex:360`). -/
theorem abs_normalizedDiscrepancy_le {ε : ℝ} (hε : 0 ≤ ε)
    (S T : OrientedShape d kind) (p : VarifoldPhaseSpace d) :
    |normalizedDiscrepancy W k_e k_t ε S T p| ≤
      ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ *
        (‖shapeRepresenter W k_e k_t S‖ +
          (1 + √ε / 2) * ‖shapeRepresenter W k_e k_t T‖) := by
  rw [normalizedDiscrepancy_def]
  have hωS : |shapeRepresenter W k_e k_t S p| ≤
      ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ * ‖shapeRepresenter W k_e k_t S‖ := by
    simpa only [Real.norm_eq_abs] using
      norm_varifoldRKHS_apply_le W k_e k_t (shapeRepresenter W k_e k_t S) p
  have hωT : shapeRepresenter W k_e k_t T p ≤
      ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ * ‖shapeRepresenter W k_e k_t T‖ := by
    have h := norm_varifoldRKHS_apply_le W k_e k_t (shapeRepresenter W k_e k_t T) p
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hint :
      |∫ y in T.carrier,
          smoothMinOne ε
            (shapeRepresenter W k_e k_t S p /
              shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
            varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d]| ≤
        (1 + √ε / 2) * shapeRepresenter W k_e k_t T p := by
    calc |∫ y in T.carrier,
            smoothMinOne ε
              (shapeRepresenter W k_e k_t S p /
                shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
              varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d]|
        ≤ ∫ y in T.carrier,
            ‖smoothMinOne ε
              (shapeRepresenter W k_e k_t S p /
                shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
              varifoldKernel k_e k_t p (y, T.orientSphere y)‖ ∂μHE[kind.dim d] :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ y in T.carrier,
            (1 + √ε / 2) * varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d] := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((integrableOn_varifoldKernel_right W k_e k_t T p).const_mul (1 + √ε / 2))
            (Eventually.of_forall fun y ↦ ?_)
          have hnn : 0 ≤ shapeRepresenter W k_e k_t S p /
              shapeRepresenter W k_e k_t T (y, T.orientSphere y) :=
            div_nonneg (shapeRepresenter_nonneg W k_e k_t S p)
              (shapeRepresenter_nonneg W k_e k_t T (y, T.orientSphere y))
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (varifoldKernel_nonneg W k_e k_t p _)]
          exact mul_le_mul_of_nonneg_right (abs_smoothMinOne_le_of_nonneg hε hnn)
            (varifoldKernel_nonneg W k_e k_t p _)
      _ = (1 + √ε / 2) * shapeRepresenter W k_e k_t T p := by
          rw [integral_const_mul, shapeRepresenter_apply]
          congr 1
          exact setIntegral_congr_fun T.measurableSet_carrier fun y _ ↦
            varifoldKernel_apply k_e k_t p (y, T.orientSphere y)
  have hc_nn : 0 ≤ 1 + √ε / 2 := by positivity
  calc |shapeRepresenter W k_e k_t S p -
          ∫ y in T.carrier,
            smoothMinOne ε
              (shapeRepresenter W k_e k_t S p /
                shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
              varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d]|
      ≤ |shapeRepresenter W k_e k_t S p| +
          |∫ y in T.carrier,
            smoothMinOne ε
              (shapeRepresenter W k_e k_t S p /
                shapeRepresenter W k_e k_t T (y, T.orientSphere y)) *
              varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d]| := abs_sub _ _
    _ ≤ ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ * ‖shapeRepresenter W k_e k_t S‖ +
          (1 + √ε / 2) *
            (‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ * ‖shapeRepresenter W k_e k_t T‖) :=
        add_le_add hωS (hint.trans (mul_le_mul_of_nonneg_left hωT hc_nn))
    _ = ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ *
          (‖shapeRepresenter W k_e k_t S‖ +
            (1 + √ε / 2) * ‖shapeRepresenter W k_e k_t T‖) := by ring

/-- **Quantitative discrepancy Lipschitz bound under positive target infimum**
(`template.tex:356–360`, Eqs. (7)–(8) with $c_\epsilon = 1$): if $\omega_T(y, \tau_y T) \ge c_T > 0$
for all $y \in T$, then
$|f_{S_1, T, \epsilon}(\mathbf{x}) - f_{S_2, T, \epsilon}(\mathbf{x})| \le
(1 + \omega_T(\mathbf{x}) / c_T) \, \|W \hookrightarrow C_0\| \, \|\omega_{S_1} - \omega_{S_2}\|_W$.
-/
theorem abs_normalizedDiscrepancy_sub_le_of_pos_inf {ε c_T : ℝ} (hε : 0 ≤ ε) (hc_pos : 0 < c_T)
    (S₁ S₂ T : OrientedShape d kind)
    (hc_le : ∀ y ∈ T.carrier, c_T ≤ shapeRepresenter W k_e k_t T (y, T.orientSphere y))
    (p : VarifoldPhaseSpace d) :
    |normalizedDiscrepancy W k_e k_t ε S₁ T p - normalizedDiscrepancy W k_e k_t ε S₂ T p| ≤
      (1 + shapeRepresenter W k_e k_t T p / c_T) *
        ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ *
        ‖shapeRepresenter W k_e k_t S₁ - shapeRepresenter W k_e k_t S₂‖ := by
  let δ : ℝ := ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ *
    ‖shapeRepresenter W k_e k_t S₁ - shapeRepresenter W k_e k_t S₂‖
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hω_diff : |shapeRepresenter W k_e k_t S₁ p - shapeRepresenter W k_e k_t S₂ p| ≤ δ :=
    abs_shapeRepresenter_sub_le W k_e k_t S₁ S₂ p
  rw [normalizedDiscrepancy_sub_eq W k_e k_t hε S₁ S₂ T p]
  have hint :
      |∫ y in T.carrier,
          (smoothMinOne ε
              (shapeRepresenter W k_e k_t S₁ p /
                shapeRepresenter W k_e k_t T (y, T.orientSphere y)) -
            smoothMinOne ε
              (shapeRepresenter W k_e k_t S₂ p /
                shapeRepresenter W k_e k_t T (y, T.orientSphere y))) *
            varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d]| ≤
        (δ / c_T) * shapeRepresenter W k_e k_t T p := by
    calc |∫ y in T.carrier,
            (smoothMinOne ε
                (shapeRepresenter W k_e k_t S₁ p /
                  shapeRepresenter W k_e k_t T (y, T.orientSphere y)) -
              smoothMinOne ε
                (shapeRepresenter W k_e k_t S₂ p /
                  shapeRepresenter W k_e k_t T (y, T.orientSphere y))) *
              varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d]|
        ≤ ∫ y in T.carrier,
            ‖(smoothMinOne ε
                (shapeRepresenter W k_e k_t S₁ p /
                  shapeRepresenter W k_e k_t T (y, T.orientSphere y)) -
              smoothMinOne ε
                (shapeRepresenter W k_e k_t S₂ p /
                  shapeRepresenter W k_e k_t T (y, T.orientSphere y))) *
              varifoldKernel k_e k_t p (y, T.orientSphere y)‖ ∂μHE[kind.dim d] :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ y in T.carrier,
            (δ / c_T) * varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d] := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((integrableOn_varifoldKernel_right W k_e k_t T p).const_mul (δ / c_T)) ?_
          change ∀ᵐ y ∂(μHE[kind.dim d].restrict T.carrier), _
          rw [ae_restrict_iff' (μ := μHE[kind.dim d]) T.measurableSet_carrier]
          refine Eventually.of_forall fun y hy ↦ ?_
          let ωTy := shapeRepresenter W k_e k_t T (y, T.orientSphere y)
          have hωTy_ge : c_T ≤ ωTy := hc_le y hy
          have hωTy_pos : 0 < ωTy := hc_pos.trans_le hωTy_ge
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (varifoldKernel_nonneg W k_e k_t p _)]
          refine mul_le_mul_of_nonneg_right ?_ (varifoldKernel_nonneg W k_e k_t p _)
          calc |smoothMinOne ε (shapeRepresenter W k_e k_t S₁ p / ωTy) -
                  smoothMinOne ε (shapeRepresenter W k_e k_t S₂ p / ωTy)|
              ≤ |shapeRepresenter W k_e k_t S₁ p / ωTy -
                  shapeRepresenter W k_e k_t S₂ p / ωTy| :=
                abs_smoothMinOne_sub_le hε _ _
            _ = |shapeRepresenter W k_e k_t S₁ p - shapeRepresenter W k_e k_t S₂ p| / ωTy := by
                rw [← sub_div, abs_div, abs_of_pos hωTy_pos]
            _ ≤ δ / ωTy := div_le_div_of_nonneg_right hω_diff hωTy_pos.le
            _ ≤ δ / c_T := div_le_div_of_nonneg_left hδ_nn hc_pos hωTy_ge
      _ = (δ / c_T) * shapeRepresenter W k_e k_t T p := by
          rw [integral_const_mul, shapeRepresenter_apply]
          congr 1
          exact setIntegral_congr_fun T.measurableSet_carrier fun y _ ↦
            varifoldKernel_apply k_e k_t p (y, T.orientSphere y)
  calc |(shapeRepresenter W k_e k_t S₁ p - shapeRepresenter W k_e k_t S₂ p) -
          ∫ y in T.carrier,
            (smoothMinOne ε
                (shapeRepresenter W k_e k_t S₁ p /
                  shapeRepresenter W k_e k_t T (y, T.orientSphere y)) -
              smoothMinOne ε
                (shapeRepresenter W k_e k_t S₂ p /
                  shapeRepresenter W k_e k_t T (y, T.orientSphere y))) *
              varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d]|
      ≤ δ + (δ / c_T) * shapeRepresenter W k_e k_t T p :=
        (abs_sub _ _).trans (add_le_add hω_diff hint)
    _ = (1 + shapeRepresenter W k_e k_t T p / c_T) *
          ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ *
          ‖shapeRepresenter W k_e k_t S₁ - shapeRepresenter W k_e k_t S₂‖ := by
        dsimp [δ]; ring

/-- **Unconditional uniform convergence of `normalizedDiscrepancy`** (`template.tex:350–360`): if
$\omega_{S_n} \to \omega_{S_0}$ in $W$, then $f_{S_n, T, \epsilon} \to f_{S_0, T, \epsilon}$
uniformly on all of $\mathbb{R}^d \times \mathbb{S}^{d-1}$ for every target shape $T$, without any
positivity assumption on $\inf_T \omega_T$. -/
theorem tendstoUniformly_normalizedDiscrepancy_of_tendsto_representer {ε : ℝ} (hε : 0 ≤ ε)
    {S : ℕ → OrientedShape d kind} {S₀ : OrientedShape d kind} (T : OrientedShape d kind)
    (hω : Tendsto (fun n ↦ shapeRepresenter W k_e k_t (S n)) atTop
      (𝓝 (shapeRepresenter W k_e k_t S₀))) :
    TendstoUniformly (fun n ↦ normalizedDiscrepancy W k_e k_t ε (S n) T)
      (normalizedDiscrepancy W k_e k_t ε S₀ T) atTop := by
  have := T.isFiniteMeasure_restrict
  let μT : Measure (EuclideanSpace ℝ (Fin d)) := μHE[kind.dim d].restrict T.carrier
  obtain ⟨M, hM_nn, hM⟩ := exists_varifoldKernel_bound W k_e k_t
  let δ : ℕ → ℝ := fun n ↦
    ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ *
      ‖shapeRepresenter W k_e k_t (S n) - shapeRepresenter W k_e k_t S₀‖
  have hδ_nn : ∀ n, 0 ≤ δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hω).const_mul
        ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ shapeRepresenter W k_e k_t T (y, T.orientSphere y)
  have hg_aemeas : AEMeasurable g μT :=
    (continuous_varifoldRKHS_apply W k_e k_t
      (shapeRepresenter W k_e k_t T)).measurable.comp_aemeasurable T.aemeasurable_phaseMap
  let χ : ℕ → ℝ → ℝ := fun k ↦ Set.indicator (Set.Ioo 0 (1 / ((k : ℝ) + 1))) (fun _ ↦ (1 : ℝ))
  have hχ_bnd : ∀ (k : ℕ) (x : ℝ), ‖χ k x‖ ≤ 1 := fun k x ↦ by
    change |Set.indicator (Set.Ioo 0 (1 / ((k : ℝ) + 1))) (fun _ ↦ (1 : ℝ)) x| ≤ 1
    by_cases hx : x ∈ Set.Ioo 0 (1 / ((k : ℝ) + 1))
    · rw [Set.indicator_of_mem hx, abs_one]
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact zero_le_one
  have hχ_int : ∀ k : ℕ, Integrable (fun y ↦ χ k (g y)) μT := fun k ↦ by
    have hmeas : Measurable (χ k) := measurable_const.indicator measurableSet_Ioo
    exact Integrable.of_bound (hmeas.comp_aemeasurable hg_aemeas).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ hχ_bnd k (g y))
  have hχ_tendsto : Tendsto (fun k ↦ ∫ y, χ k (g y) ∂μT) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (μ := μT)
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      (F := fun k y ↦ χ k (g y)) (f := fun _ ↦ (0 : ℝ))
      (fun k ↦ (hχ_int k).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun k ↦ Eventually.of_forall fun y ↦ hχ_bnd k (g y))
      (Eventually.of_forall fun y ↦ by
        rcases le_or_gt (g y) 0 with hy0 | hy_pos
        · have heq : (fun k : ℕ ↦ χ k (g y)) = fun _ ↦ (0 : ℝ) := by
            ext k
            exact Set.indicator_of_notMem (fun (h : g y ∈ Set.Ioo 0 (1 / ((k : ℝ) + 1))) ↦
              hy0.not_gt h.1) _
          rw [heq]; exact tendsto_const_nhds
        · refine tendsto_nhds_of_eventually_eq ?_
          filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
            (gt_mem_nhds hy_pos)] with k hk
          refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
          have hmem' : g y ∈ Set.Ioo 0 (1 / ((k : ℝ) + 1)) := hmem
          exact (hmem'.2.trans hk).false)
    simpa using hdom
  let C_small : ℝ := 2 * (1 + √ε / 2) * M
  have hC_small_nn : 0 ≤ C_small := by dsimp [C_small]; positivity
  rw [Metric.tendstoUniformly_iff]
  intro r hr
  have hχ_scaled : Tendsto (fun k ↦ C_small * ∫ y, χ k (g y) ∂μT) atTop (𝓝 0) := by
    simpa only [mul_zero] using hχ_tendsto.const_mul C_small
  obtain ⟨k, hk⟩ := ((hχ_scaled.eventually (gt_mem_nhds (half_pos hr)))).exists
  let η : ℝ := 1 / ((k : ℝ) + 1)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have htail_zero :
      Tendsto (fun n ↦ δ n + ((δ n / η) * M) * μT.real univ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ((δ n / η) * M) * μT.real univ) atTop (𝓝 0) := by
      simpa only [zero_div, zero_mul] using
        ((hδ_zero.div_const η).mul_const M).mul_const (μT.real univ)
    simpa only [add_zero] using hδ_zero.add h1
  filter_upwards [htail_zero.eventually (gt_mem_nhds (half_pos hr))] with n hn p
  rw [Real.dist_eq, abs_sub_comm,
    normalizedDiscrepancy_sub_eq W k_e k_t hε (S n) S₀ T p]
  have hω_p : |shapeRepresenter W k_e k_t (S n) p - shapeRepresenter W k_e k_t S₀ p| ≤ δ n :=
    abs_shapeRepresenter_sub_le W k_e k_t (S n) S₀ p
  have hdom_int : Integrable (fun y ↦ C_small * χ k (g y) + (δ n / η) * M) μT :=
    ((hχ_int k).const_mul C_small).add (integrable_const _)
  have hint_bound :
      |∫ y in T.carrier,
          (smoothMinOne ε (shapeRepresenter W k_e k_t (S n) p / g y) -
            smoothMinOne ε (shapeRepresenter W k_e k_t S₀ p / g y)) *
            varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d]| ≤
        C_small * (∫ y, χ k (g y) ∂μT) + ((δ n / η) * M) * μT.real univ := by
    have hle_int :
        |∫ y, (smoothMinOne ε (shapeRepresenter W k_e k_t (S n) p / g y) -
              smoothMinOne ε (shapeRepresenter W k_e k_t S₀ p / g y)) *
              varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μT| ≤
          ∫ y, (C_small * χ k (g y) + (δ n / η) * M) ∂μT := by
      refine (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_int ?_))
      change ∀ᵐ y ∂(μHE[kind.dim d].restrict T.carrier), _
      rw [ae_restrict_iff' (μ := μHE[kind.dim d]) T.measurableSet_carrier]
      filter_upwards [ae_varifoldKernel_eq_zero_of_shapeRepresenter_eq_zero W k_e k_t T]
        with y hy0 hyT
      rw [Real.norm_eq_abs]
      have hχ_nn : 0 ≤ χ k (g y) :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (g y)
      have hgy_nn : 0 ≤ g y := shapeRepresenter_nonneg W k_e k_t T (y, T.orientSphere y)
      rcases hgy_nn.eq_or_lt with hgy0 | hgy_pos
      · have hk0 : varifoldKernel k_e k_t p (y, T.orientSphere y) = 0 := hy0 hyT hgy0.symm p
        rw [hk0, mul_zero, abs_zero]
        positivity
      · rcases lt_or_ge (g y) η with hlt | hge
        · have hχ1 : χ k (g y) = 1 :=
            Set.indicator_of_mem (show g y ∈ Set.Ioo 0 (1 / ((k : ℝ) + 1)) from ⟨hgy_pos, hlt⟩) _
          have hr1 : 0 ≤ shapeRepresenter W k_e k_t (S n) p / g y :=
            div_nonneg (shapeRepresenter_nonneg W k_e k_t (S n) p) hgy_nn
          have hr0 : 0 ≤ shapeRepresenter W k_e k_t S₀ p / g y :=
            div_nonneg (shapeRepresenter_nonneg W k_e k_t S₀ p) hgy_nn
          have hsm :
              |smoothMinOne ε (shapeRepresenter W k_e k_t (S n) p / g y) -
                  smoothMinOne ε (shapeRepresenter W k_e k_t S₀ p / g y)| ≤
                2 * (1 + √ε / 2) := by
            calc |smoothMinOne ε (shapeRepresenter W k_e k_t (S n) p / g y) -
                    smoothMinOne ε (shapeRepresenter W k_e k_t S₀ p / g y)|
                ≤ |smoothMinOne ε (shapeRepresenter W k_e k_t (S n) p / g y)| +
                    |smoothMinOne ε (shapeRepresenter W k_e k_t S₀ p / g y)| := abs_sub _ _
              _ ≤ (1 + √ε / 2) + (1 + √ε / 2) :=
                  add_le_add (abs_smoothMinOne_le_of_nonneg hε hr1)
                    (abs_smoothMinOne_le_of_nonneg hε hr0)
              _ = 2 * (1 + √ε / 2) := by ring
          rw [abs_mul, abs_of_nonneg (varifoldKernel_nonneg W k_e k_t p _), hχ1, mul_one]
          have hprod :
              |smoothMinOne ε (shapeRepresenter W k_e k_t (S n) p / g y) -
                  smoothMinOne ε (shapeRepresenter W k_e k_t S₀ p / g y)| *
                varifoldKernel k_e k_t p (y, T.orientSphere y) ≤ C_small :=
            mul_le_mul hsm (hM p _) (varifoldKernel_nonneg W k_e k_t p _) (by positivity)
          linarith [mul_nonneg (div_nonneg (hδ_nn n) hη_pos.le) hM_nn]
        · rw [abs_mul, abs_of_nonneg (varifoldKernel_nonneg W k_e k_t p _)]
          have hsm :
              |smoothMinOne ε (shapeRepresenter W k_e k_t (S n) p / g y) -
                  smoothMinOne ε (shapeRepresenter W k_e k_t S₀ p / g y)| ≤ δ n / η := by
            calc |smoothMinOne ε (shapeRepresenter W k_e k_t (S n) p / g y) -
                    smoothMinOne ε (shapeRepresenter W k_e k_t S₀ p / g y)|
                ≤ |shapeRepresenter W k_e k_t (S n) p / g y -
                    shapeRepresenter W k_e k_t S₀ p / g y| :=
                  abs_smoothMinOne_sub_le hε _ _
              _ = |shapeRepresenter W k_e k_t (S n) p -
                    shapeRepresenter W k_e k_t S₀ p| / g y := by
                  rw [← sub_div, abs_div, abs_of_pos hgy_pos]
              _ ≤ δ n / g y := div_le_div_of_nonneg_right hω_p hgy_pos.le
              _ ≤ δ n / η := div_le_div_of_nonneg_left (hδ_nn n) hη_pos hge
          have hprod :
              |smoothMinOne ε (shapeRepresenter W k_e k_t (S n) p / g y) -
                  smoothMinOne ε (shapeRepresenter W k_e k_t S₀ p / g y)| *
                varifoldKernel k_e k_t p (y, T.orientSphere y) ≤ (δ n / η) * M :=
            mul_le_mul hsm (hM p _) (varifoldKernel_nonneg W k_e k_t p _)
              (div_nonneg (hδ_nn n) hη_pos.le)
          linarith [mul_nonneg hC_small_nn hχ_nn]
    rw [integral_add ((hχ_int k).const_mul C_small) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul, mul_comm (μT.real univ)] at hle_int
    exact hle_int
  have hsum_le :
      |(shapeRepresenter W k_e k_t (S n) p - shapeRepresenter W k_e k_t S₀ p) -
          ∫ y in T.carrier,
            (smoothMinOne ε (shapeRepresenter W k_e k_t (S n) p / g y) -
              smoothMinOne ε (shapeRepresenter W k_e k_t S₀ p / g y)) *
              varifoldKernel k_e k_t p (y, T.orientSphere y) ∂μHE[kind.dim d]| ≤
        δ n + (C_small * (∫ y, χ k (g y) ∂μT) + ((δ n / η) * M) * μT.real univ) :=
    (abs_sub _ _).trans (add_le_add hω_p hint_bound)
  linarith [hk, hn]

/-- **Uniform convergence of thresholded normalized discrepancies** (`template.tex:360`): if
$\omega_{S_n} \to \omega_{S_0}$ in $W$, then $g \circ f_{S_n, T, \epsilon} \to
g \circ f_{S_0, T, \epsilon}$ uniformly on $\mathbb{R}^d \times \mathbb{S}^{d-1}$. -/
theorem tendstoUniformly_posSqThreshold_normalizedDiscrepancy {ε : ℝ} (hε : 0 ≤ ε)
    {S : ℕ → OrientedShape d kind} {S₀ : OrientedShape d kind} (T : OrientedShape d kind)
    (hω : Tendsto (fun n ↦ shapeRepresenter W k_e k_t (S n)) atTop
      (𝓝 (shapeRepresenter W k_e k_t S₀))) :
    TendstoUniformly
      (fun n p ↦ posSqThreshold (normalizedDiscrepancy W k_e k_t ε (S n) T p))
      (fun p ↦ posSqThreshold (normalizedDiscrepancy W k_e k_t ε S₀ T p))
      atTop := by
  have hf_unif := tendstoUniformly_normalizedDiscrepancy_of_tendsto_representer W k_e k_t hε T hω
  let B₀ : ℝ := ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ *
    (‖shapeRepresenter W k_e k_t S₀‖ + (1 + √ε / 2) * ‖shapeRepresenter W k_e k_t T‖)
  let M : ℝ := B₀ + 1
  have hM_pos : 0 < M := by dsimp [M, B₀]; positivity
  rw [Metric.tendstoUniformly_iff] at hf_unif ⊢
  intro r hr
  filter_upwards [hf_unif 1 zero_lt_one,
    hf_unif (r / (2 * M + 1)) (div_pos hr (by positivity))] with n hn1 hnr p
  have hb0 : |normalizedDiscrepancy W k_e k_t ε S₀ T p| ≤ B₀ :=
    abs_normalizedDiscrepancy_le W k_e k_t hε S₀ T p
  have hf0_le : |normalizedDiscrepancy W k_e k_t ε S₀ T p| ≤ M := by
    dsimp [M]; linarith
  have hfn_le : |normalizedDiscrepancy W k_e k_t ε (S n) T p| ≤ M := by
    have hd1 : |normalizedDiscrepancy W k_e k_t ε (S n) T p -
        normalizedDiscrepancy W k_e k_t ε S₀ T p| < 1 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hn1 p
    have htri := abs_sub_abs_le_abs_sub (normalizedDiscrepancy W k_e k_t ε (S n) T p)
      (normalizedDiscrepancy W k_e k_t ε S₀ T p)
    dsimp [M]
    linarith
  have hdr : |normalizedDiscrepancy W k_e k_t ε S₀ T p -
      normalizedDiscrepancy W k_e k_t ε (S n) T p| < r / (2 * M + 1) := by
    simpa only [Real.dist_eq] using hnr p
  rw [Real.dist_eq]
  calc |posSqThreshold (normalizedDiscrepancy W k_e k_t ε S₀ T p) -
          posSqThreshold (normalizedDiscrepancy W k_e k_t ε (S n) T p)|
      ≤ 2 * M * |normalizedDiscrepancy W k_e k_t ε S₀ T p -
          normalizedDiscrepancy W k_e k_t ε (S n) T p| :=
        abs_posSqThreshold_sub_le hM_pos.le hf0_le hfn_le
    _ ≤ 2 * M * (r / (2 * M + 1)) :=
        mul_le_mul_of_nonneg_left hdr.le (by positivity)
    _ < (2 * M + 1) * (r / (2 * M + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hr (by positivity))
    _ = r := mul_div_cancel₀ r (by positivity)

/-- Norm convergence in $C_0(\mathbb{R}^d \times \mathbb{S}^{d-1})$ of `normalizedThresholdC0`
when $\omega_{S_n} \to \omega_{S_0}$ in $W$ (`template.tex:360`). -/
theorem tendsto_normalizedThresholdC0_of_tendsto_representer {ε : ℝ} (hε : 0 ≤ ε)
    {S : ℕ → OrientedShape d kind} {S₀ : OrientedShape d kind} (T : OrientedShape d kind)
    (hω : Tendsto (fun n ↦ shapeRepresenter W k_e k_t (S n)) atTop
      (𝓝 (shapeRepresenter W k_e k_t S₀))) :
    Tendsto (fun n ↦ normalizedThresholdC0 W k_e k_t hε (S n) T) atTop
      (𝓝 (normalizedThresholdC0 W k_e k_t hε S₀ T)) := by
  have hunif := tendstoUniformly_posSqThreshold_normalizedDiscrepancy W k_e k_t hε T hω
  rw [Metric.tendstoUniformly_iff] at hunif
  rw [Metric.tendsto_nhds]
  intro r hr
  filter_upwards [hunif (r / 2) (half_pos hr)] with n hn
  have hle : ‖normalizedThresholdC0 W k_e k_t hε (S n) T -
      normalizedThresholdC0 W k_e k_t hε S₀ T‖ ≤ r / 2 := by
    refine (ZeroAtInftyContinuousMap.norm_le (half_pos hr).le).mpr fun p ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    simpa only [normalizedThresholdC0_apply, Real.dist_eq] using (hn p).le
  rw [dist_eq_norm]
  exact hle.trans_lt (half_lt_self hr)

end DiscrepancyConvergence

/-! ### 3. Weak Sequential Continuity of $\underline{\Delta}_\epsilon(\phi_1^v(S), T)$ -/

/-- **Equation (4) (`template.tex:334`)**: difference of normalized
partial matching dissimilarities expressed via Radon varifold pairings on $C_0(\mathbb{R}^d \times
\mathbb{S}^{d-1})$. -/
theorem normalizedPartialDissimilarity_sub_eq_shapeC0Varifold_sub {d : ℕ} [NeZero d]
    {kind : ShapeKind}
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t]
    {ε : ℝ} (hε : 0 ≤ ε) (S₁ S₂ T : OrientedShape d kind) :
    normalizedPartialDissimilarity W k_e k_t ε S₁ T -
        normalizedPartialDissimilarity W k_e k_t ε S₂ T =
      shapeC0Varifold S₁ (normalizedThresholdC0 W k_e k_t hε S₁ T) -
        shapeC0Varifold S₂ (normalizedThresholdC0 W k_e k_t hε S₂ T) := by
  rw [normalizedPartialDissimilarity_eq_shapeC0Varifold W k_e k_t hε S₁ T,
    normalizedPartialDissimilarity_eq_shapeC0Varifold W k_e k_t hε S₂ T]

private lemma integrableOn_pushforward_c0 {d : ℕ} [NeZero d] {kind : ShapeKind}
    (ψ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (S : OrientedShape d kind) (G : C₀(VarifoldPhaseSpace d, ℝ)) :
    IntegrableOn
      (fun x ↦ shapeTangentialJacobian kind ψ x (S.orient x) *
        G (ψ x, toUnitSphere (pushforwardDir kind ψ x (S.orient x))))
      S.carrier μHE[kind.dim d] := by
  have := (S.pushforward ψ).isFiniteMeasure_restrict
  have hcomp : IntegrableOn
      (fun y ↦ G (y, (S.pushforward ψ).orientSphere y))
      (S.pushforward ψ).carrier μHE[kind.dim d] :=
    Integrable.of_bound
      (G.continuous.comp_aestronglyMeasurable (S.pushforward ψ).aestronglyMeasurable_phaseMap)
      ‖G‖
      (Eventually.of_forall fun _ ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm G _)
  exact (integrableOn_pushforward_phase_iff ψ S G).mp hcomp

/-- **Weak sequential continuity of $\underline{\Delta}_\epsilon(\phi_1^v(S), T)$**
(`template.tex:327–360`): if $v_n \rightharpoonup v_0$ weakly in `VelocitySpace V`, then
$\underline{\Delta}_\epsilon(\phi_1^{v_n}(S), T) \to
\underline{\Delta}_\epsilon(\phi_1^{v_0}(S), T)$. -/
theorem tendsto_normalizedPartialDissimilarity_flowEndpoint_of_weakTendsto {d : ℕ} [NeZero d]
    {kind : ShapeKind}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FunLike V (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]
    [IsAdmissibleVelocitySpace d V]
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t]
    {ε : ℝ} (hε : 0 ≤ ε) (S T : OrientedShape d kind)
    {v : ℕ → VelocitySpace V} {v₀ : VelocitySpace V}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (VelocitySpace V) (v n)) atTop
      (𝓝 (toWeakSpace ℝ (VelocitySpace V) v₀))) :
    Tendsto
      (fun n ↦ normalizedPartialDissimilarity W k_e k_t ε
        (S.pushforward (flowEndpointDiffeomorph (v n))) T)
      atTop
      (𝓝 (normalizedPartialDissimilarity W k_e k_t ε
        (S.pushforward (flowEndpointDiffeomorph v₀)) T)) := by
  have := S.isFiniteMeasure_restrict
  let φ := fun n ↦ flowEndpointDiffeomorph (v n)
  let φ₀ := flowEndpointDiffeomorph v₀
  have hφ := tendstoUniformlyOn_flowEndpoint_of_weakTendsto hw S.isCompact
  have hfderiv := tendstoUniformlyOn_fderiv_flowEndpoint_of_weakTendsto hw S.isCompact
  have hinv_bdd := exists_inv_fderiv_bound_of_tendstoUniformlyOn S.isCompact hfderiv
  have hω := tendsto_shapeRepresenter_flowEndpoint_of_weakTendsto W k_e k_t S hw
  let g_n : ℕ → C₀(VarifoldPhaseSpace d, ℝ) :=
    fun n ↦ normalizedThresholdC0 W k_e k_t hε (S.pushforward (φ n)) T
  let g₀ : C₀(VarifoldPhaseSpace d, ℝ) :=
    normalizedThresholdC0 W k_e k_t hε (S.pushforward φ₀) T
  have hg_c0 := tendsto_normalizedThresholdC0_of_tendsto_representer W k_e k_t hε T hω
  obtain ⟨BJ, hBJ_nn, hBJ⟩ :=
    exists_shapeTangentialJacobian_bound_of_isCompact kind φ₀ S.isCompact
  obtain ⟨R₀, hR₀⟩ := (S.isCompact.image φ₀.continuous).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 0 + 1
  let K_phase : Set (VarifoldPhaseSpace d) :=
    closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ (univ : Set (UnitSphere d))
  have hK_phase_compact : IsCompact K_phase :=
    (isCompact_closedBall 0 R).prod
      (isCompact_univ_iff.mpr
        (isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1)))
  have hg₀_uc : UniformContinuousOn g₀ K_phase :=
    hK_phase_compact.uniformContinuousOn_of_continuous g₀.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hg₀_uc
  let volS : ℝ := (μHE[kind.dim d].restrict S.carrier).real univ
  have hvolS_nn : 0 ≤ volS := ENNReal.toReal_nonneg
  let D : ℝ := (2 * (BJ + 1) + ‖g₀‖) * volS + 1
  have hD_pos : 0 < D := by dsimp [D]; positivity
  rw [Metric.tendsto_nhds]
  intro r hr
  let η : ℝ := r / D
  have hη_pos : 0 < η := div_pos hr hD_pos
  obtain ⟨δ_phase, hδ_phase_pos, hδ_phase⟩ := hg₀_uc η hη_pos
  have hφ_ball : ∀ᶠ n in atTop, ∀ x ∈ S.carrier, dist (φ n x) (φ₀ x) < 1 := by
    rw [Metric.tendstoUniformlyOn_iff] at hφ
    filter_upwards [hφ 1 zero_lt_one] with n hn x hx
    rw [dist_comm]; exact hn x hx
  filter_upwards [hφ_ball,
    eventually_abs_shapeTangentialJacobian_sub_lt S hfderiv hinv_bdd 1 zero_lt_one,
    eventually_abs_shapeTangentialJacobian_sub_lt S hfderiv hinv_bdd η hη_pos,
    eventually_dist_pushforwardPhase_lt S hφ hfderiv hinv_bdd δ_phase hδ_phase_pos,
    (Metric.tendsto_nhds.mp hg_c0) η hη_pos]
    with n hφ1 hJ1 hJη hΦδ hgn_η
  let Φ (ψ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
      (x : EuclideanSpace ℝ (Fin d)) : VarifoldPhaseSpace d :=
    (ψ x, toUnitSphere (pushforwardDir kind ψ x (S.orient x)))
  rw [Real.dist_eq,
    normalizedPartialDissimilarity_sub_eq_shapeC0Varifold_sub W k_e k_t hε
      (S.pushforward (φ n)) (S.pushforward φ₀) T,
    shapeC0Varifold_pushforward (φ n) S (g_n n),
    shapeC0Varifold_pushforward φ₀ S g₀,
    ← integral_sub (integrableOn_pushforward_c0 (φ n) S (g_n n))
      (integrableOn_pushforward_c0 φ₀ S g₀)]
  have hint_le :
      |∫ x in S.carrier,
          (shapeTangentialJacobian kind (φ n) x (S.orient x) * g_n n (Φ (φ n) x) -
            shapeTangentialJacobian kind φ₀ x (S.orient x) * g₀ (Φ φ₀ x)) ∂μHE[kind.dim d]| ≤
        ((2 * (BJ + 1) + ‖g₀‖) * η) * volS := by
    have hbnd := norm_integral_le_of_norm_le_const (μ := μHE[kind.dim d].restrict S.carrier)
      (f := fun x ↦ shapeTangentialJacobian kind (φ n) x (S.orient x) * g_n n (Φ (φ n) x) -
        shapeTangentialJacobian kind φ₀ x (S.orient x) * g₀ (Φ φ₀ x))
      (C := (2 * (BJ + 1) + ‖g₀‖) * η) ?_
    · simpa only [Real.norm_eq_abs, volS] using hbnd
    · rw [ae_restrict_iff' (μ := μHE[kind.dim d]) S.measurableSet_carrier]
      filter_upwards [S.ae_norm_orient] with x hx hxS
      have hux : ‖S.orient x‖ = 1 := hx hxS
      let Jn : ℝ := shapeTangentialJacobian kind (φ n) x (S.orient x)
      let J0 : ℝ := shapeTangentialJacobian kind φ₀ x (S.orient x)
      have hJn_nn : 0 ≤ Jn := shapeTangentialJacobian_nonneg _ _ _ _
      have hJn_le : Jn ≤ BJ + 1 := by
        have h0 : J0 ≤ BJ := hBJ x hxS _ hux.le
        have h1 : |Jn - J0| < 1 := hJ1 x hxS hux
        linarith [(abs_lt.mp h1).2]
      have hΦn_mem : Φ (φ n) x ∈ K_phase := by
        refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
        have h0 : ‖φ₀ x‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ ⟨x, hxS, rfl⟩)
        have h1 : ‖φ n x - φ₀ x‖ ≤ 1 := by simpa only [dist_eq_norm] using (hφ1 x hxS).le
        calc ‖φ n x‖ ≤ ‖φ₀ x‖ + ‖φ n x - φ₀ x‖ := by
                simpa only [add_sub_cancel] using norm_add_le (φ₀ x) (φ n x - φ₀ x)
          _ ≤ R := by dsimp [R]; linarith [le_max_left R₀ 0]
      have hΦ0_mem : Φ φ₀ x ∈ K_phase := by
        refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
        have h0 : ‖φ₀ x‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ ⟨x, hxS, rfl⟩)
        dsimp [R]; linarith [le_max_left R₀ 0]
      have ht1 : |g_n n (Φ (φ n) x) - g₀ (Φ (φ n) x)| ≤ η := by
        calc |g_n n (Φ (φ n) x) - g₀ (Φ (φ n) x)|
            = ‖(g_n n - g₀) (Φ (φ n) x)‖ := by rw [FunLike.coe_sub, Pi.sub_apply,
                Real.norm_eq_abs]
          _ ≤ ‖g_n n - g₀‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm _ _
          _ ≤ η := by simpa only [dist_eq_norm] using hgn_η.le
      have ht2 : |g₀ (Φ (φ n) x) - g₀ (Φ φ₀ x)| ≤ η := by
        simpa only [Real.dist_eq] using
          (hδ_phase (Φ (φ n) x) hΦn_mem (Φ φ₀ x) hΦ0_mem (hΦδ x hxS _ hux)).le
      have ht3 : |g₀ (Φ φ₀ x)| ≤ ‖g₀‖ := by
        simpa only [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm g₀ (Φ φ₀ x)
      have hsplit :
          Jn * g_n n (Φ (φ n) x) - J0 * g₀ (Φ φ₀ x) =
            (Jn * (g_n n (Φ (φ n) x) - g₀ (Φ (φ n) x)) +
              Jn * (g₀ (Φ (φ n) x) - g₀ (Φ φ₀ x))) +
              (Jn - J0) * g₀ (Φ φ₀ x) := by ring
      rw [Real.norm_eq_abs]
      change |Jn * g_n n (Φ (φ n) x) - J0 * g₀ (Φ φ₀ x)| ≤ (2 * (BJ + 1) + ‖g₀‖) * η
      rw [hsplit]
      calc |(Jn * (g_n n (Φ (φ n) x) - g₀ (Φ (φ n) x)) +
              Jn * (g₀ (Φ (φ n) x) - g₀ (Φ φ₀ x))) +
              (Jn - J0) * g₀ (Φ φ₀ x)|
          ≤ |Jn * (g_n n (Φ (φ n) x) - g₀ (Φ (φ n) x)) +
              Jn * (g₀ (Φ (φ n) x) - g₀ (Φ φ₀ x))| +
              |(Jn - J0) * g₀ (Φ φ₀ x)| := abs_add_le _ _
        _ ≤ (|Jn * (g_n n (Φ (φ n) x) - g₀ (Φ (φ n) x))| +
              |Jn * (g₀ (Φ (φ n) x) - g₀ (Φ φ₀ x))|) +
              |(Jn - J0) * g₀ (Φ φ₀ x)| := add_le_add (abs_add_le _ _) le_rfl
        _ = (Jn * |g_n n (Φ (φ n) x) - g₀ (Φ (φ n) x)| +
              Jn * |g₀ (Φ (φ n) x) - g₀ (Φ φ₀ x)|) +
              |Jn - J0| * |g₀ (Φ φ₀ x)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hJn_nn]
        _ ≤ ((BJ + 1) * η + (BJ + 1) * η) + η * ‖g₀‖ :=
            add_le_add
              (add_le_add
                (mul_le_mul hJn_le ht1 (abs_nonneg _) (by positivity))
                (mul_le_mul hJn_le ht2 (abs_nonneg _) (by positivity)))
              (mul_le_mul (hJη x hxS hux).le ht3 (abs_nonneg _) hη_pos.le)
        _ = (2 * (BJ + 1) + ‖g₀‖) * η := by ring
  refine hint_le.trans_lt ?_
  calc ((2 * (BJ + 1) + ‖g₀‖) * η) * volS
      = η * ((2 * (BJ + 1) + ‖g₀‖) * volS) := by ring
    _ < η * D := mul_lt_mul_of_pos_left (lt_add_one _) hη_pos
    _ = r := div_mul_cancel₀ r hD_pos.ne'

/-! ### 4. Proposition 5: Existence of LDDMM Partial Matching Minimizer (`template.tex:320–324`) -/

/-- LDDMM partial matching variational functional
$J(v) = \lambda \int_0^1 \|v_t\|_V^2 \, dt + \underline{\Delta}_\epsilon(\phi_1^v(S), T)$ on
`VelocitySpace V` (`template.tex:322`). -/
def lddmmPartialMatchingObjective {d : ℕ} [NeZero d] {kind : ShapeKind}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FunLike V (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]
    [IsAdmissibleVelocitySpace d V]
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t]
    (lam ε : ℝ) (S T : OrientedShape d kind) (v : VelocitySpace V) : ℝ :=
  lam * velocityEnergy v +
    normalizedPartialDissimilarity W k_e k_t ε (S.pushforward (flowEndpointDiffeomorph v)) T

/-- Unfolding equation for `lddmmPartialMatchingObjective`. -/
theorem lddmmPartialMatchingObjective_def {d : ℕ} [NeZero d] {kind : ShapeKind}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FunLike V (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]
    [IsAdmissibleVelocitySpace d V]
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t]
    (lam ε : ℝ) (S T : OrientedShape d kind) (v : VelocitySpace V) :
    lddmmPartialMatchingObjective W k_e k_t lam ε S T v =
      lam * velocityEnergy v +
        normalizedPartialDissimilarity W k_e k_t ε
          (S.pushforward (flowEndpointDiffeomorph v)) T := by
  unfold lddmmPartialMatchingObjective
  rfl

/-- Nonnegativity of `lddmmPartialMatchingObjective` for $\lambda \ge 0$. -/
theorem lddmmPartialMatchingObjective_nonneg {d : ℕ} [NeZero d] {kind : ShapeKind}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FunLike V (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]
    [IsAdmissibleVelocitySpace d V]
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t]
    {lam : ℝ} (hlam : 0 ≤ lam) (ε : ℝ) (S T : OrientedShape d kind) (v : VelocitySpace V) :
    0 ≤ lddmmPartialMatchingObjective W k_e k_t lam ε S T v := by
  rw [lddmmPartialMatchingObjective_def, velocityEnergy_eq_norm_sq]
  exact add_nonneg (mul_nonneg hlam (sq_nonneg _))
    (normalizedPartialDissimilarity_nonneg W k_e k_t ε _ T)

/-- **Proposition 5 for $\epsilon \ge 0$ (`template.tex:320–324`)**: for every $\lambda > 0$ and
$\epsilon \ge 0$, the LDDMM partial matching objective $J(v)$ attains its global minimum over
`VelocitySpace V`. -/
theorem proposition_5_exists_lddmm_minimizer_of_nonneg {d : ℕ} [NeZero d] {kind : ShapeKind}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FunLike V (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]
    [IsAdmissibleVelocitySpace d V]
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t]
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (S T : OrientedShape d kind) :
    ∃ v_min : VelocitySpace V, ∀ v : VelocitySpace V,
      lddmmPartialMatchingObjective W k_e k_t lam ε S T v_min ≤
        lddmmPartialMatchingObjective W k_e k_t lam ε S T v := by
  let J : VelocitySpace V → ℝ := lddmmPartialMatchingObjective W k_e k_t lam ε S T
  let A : VelocitySpace V → ℝ := fun u ↦
    normalizedPartialDissimilarity W k_e k_t ε (S.pushforward (flowEndpointDiffeomorph u)) T
  have hbdd : BddBelow (Set.range J) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact lddmmPartialMatchingObjective_nonneg W k_e k_t hlam.le ε S T u⟩
  have hne : (Set.range J).Nonempty := ⟨J 0, 0, rfl⟩
  let m : ℝ := sInf (Set.range J)
  have hex_seq : ∀ n : ℕ, ∃ u : VelocitySpace V, J u < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : m < m + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right m (by positivity)
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (csInf_lt_iff hbdd hne).mp hlt
    exact ⟨u, hu⟩
  let v : ℕ → VelocitySpace V := fun n ↦ (hex_seq n).choose
  have hv_lt : ∀ n : ℕ, J (v n) < m + 1 / ((n : ℝ) + 1) := fun n ↦ (hex_seq n).choose_spec
  have hv_energy : ∀ n : ℕ, velocityEnergy (v n) ≤ (m + 1) / lam := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hA_nn : 0 ≤ A (v n) := normalizedPartialDissimilarity_nonneg W k_e k_t ε _ T
    have hJ_eq : J (v n) = lam * velocityEnergy (v n) + A (v n) :=
      lddmmPartialMatchingObjective_def W k_e k_t lam ε S T (v n)
    rw [le_div_iff₀ hlam, mul_comm]
    linarith [hv_lt n]
  obtain ⟨v_min, φ, hφ_mono, hw, -⟩ := exists_weakSubseq_of_velocityEnergy_le hv_energy
  have hA_lim : Tendsto (fun k ↦ A (v (φ k))) atTop (𝓝 (A v_min)) :=
    tendsto_normalizedPartialDissimilarity_flowEndpoint_of_weakTendsto W k_e k_t hε S T hw
  have hinv_lim : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
  have hJ_le_add : ∀ δ > 0, J v_min ≤ m + δ := by
    intro δ hδ
    have hev_energy : ∀ᶠ k in atTop, velocityEnergy (v (φ k)) ≤ (m - A v_min + δ) / lam := by
      filter_upwards [hinv_lim.eventually (gt_mem_nhds (half_pos hδ)),
        (Metric.tendsto_nhds.mp hA_lim) (δ / 2) (half_pos hδ)] with k hk_inv hk_A
      have hJk : J (v (φ k)) < m + δ / 2 := (hv_lt (φ k)).trans (by linarith)
      have hAk : A v_min - δ / 2 < A (v (φ k)) := by
        rw [Real.dist_eq] at hk_A
        linarith [(abs_lt.mp hk_A).1]
      have hJ_eq : J (v (φ k)) = lam * velocityEnergy (v (φ k)) + A (v (φ k)) :=
        lddmmPartialMatchingObjective_def W k_e k_t lam ε S T (v (φ k))
      rw [le_div_iff₀ hlam, mul_comm]
      linarith
    have hmin_energy : velocityEnergy v_min ≤ (m - A v_min + δ) / lam :=
      velocityEnergy_le_of_weakTendsto hw hev_energy
    have hmul : lam * velocityEnergy v_min ≤ m - A v_min + δ := by
      rw [mul_comm]; exact (le_div_iff₀ hlam).mp hmin_energy
    have hJ_min_eq : J v_min = lam * velocityEnergy v_min + A v_min :=
      lddmmPartialMatchingObjective_def W k_e k_t lam ε S T v_min
    linarith
  have hJ_le_m : J v_min ≤ m := by
    by_contra! hgt
    have h := hJ_le_add ((J v_min - m) / 2) (by linarith)
    linarith
  exact ⟨v_min, fun u ↦ hJ_le_m.trans (csInf_le hbdd ⟨u, rfl⟩)⟩

/-- **Proposition 5 (`template.tex:320–324`)**: for every $\lambda > 0$ and $\epsilon > 0$, the
partial matching variational problem minimizing
$J(v) = \lambda \int_0^1 \|v_t\|_V^2 \, dt + \underline{\Delta}_\epsilon(\phi_1^v(S), T)$ over
$L_V^2$ has a global minimizer. -/
theorem proposition_5_exists_lddmm_minimizer {d : ℕ} [NeZero d] {kind : ShapeKind}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FunLike V (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]
    [IsAdmissibleVelocitySpace d V]
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t]
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (S T : OrientedShape d kind) :
    ∃ v_min : VelocitySpace V, ∀ v : VelocitySpace V,
      lddmmPartialMatchingObjective W k_e k_t lam ε S T v_min ≤
        lddmmPartialMatchingObjective W k_e k_t lam ε S T v :=
  proposition_5_exists_lddmm_minimizer_of_nonneg W k_e k_t hlam hε.le S T

/-! ### 5. Joint Intended-Domain Instantiation on Planar Gaussian Curves -/

/-- Canonical admissible velocity-space instance for `GaussianVelocitySpace d 1` ($\sigma_0 = 1$).
-/
instance instIsAdmissibleVelocitySpaceGaussianOne (d : ℕ) :
    IsAdmissibleVelocitySpace d (GaussianVelocitySpace d 1) :=
  isAdmissibleVelocitySpace_gaussian one_pos

/-- **Joint intended-domain non-vacuity and minimizer existence**: on planar oriented curve
segments $S = [0, 1] \times \{\tfrac{1}{2}\}$ and $T = [-1, 2] \times \{0\}$ in $\mathbb{R}^2$ with
admissible Gaussian velocity space `GaussianVelocitySpace 2 1`, Gaussian spatial kernel
`gaussianSpatialKernel 2 1`, spherical exponential kernel `sphericalExpKernel 2`, $\lambda = 1$,
and $\epsilon = \tfrac{1}{10}$, all standing hypotheses hold simultaneously with nontrivial
velocity energy, positive distinct Hausdorff lengths $\mathcal{H}^1(S) = 1$, $\mathcal{H}^1(T) = 3$,
disjoint carriers, strictly positive target representer infimum $c_T > 0$, and a global LDDMM
minimizer $v_{\min} \in L_V^2$. -/
theorem exists_gaussian_lddmm_partial_matching_solution :
    let S : OrientedShape 2 .curve := horizontalSegmentShape 0 1 (1 / 2) zero_lt_one 1 (by simp)
    let T : OrientedShape 2 .curve := horizontalSegmentShape (-1) 2 0 (by norm_num) 1 (by simp)
    (∃ v : VelocitySpace (GaussianVelocitySpace 2 1), 0 < velocityEnergy v) ∧
      (μHE[1] S.carrier = 1 ∧ μHE[1] T.carrier = 3 ∧ S.carrier ∩ T.carrier = ∅) ∧
      (∃ c_T > 0, ∀ y ∈ T.carrier,
        c_T ≤ shapeRepresenter (GaussianSphericalRKHS 2 1)
          (gaussianSpatialKernel 2 1) (sphericalExpKernel 2) T (y, T.orientSphere y)) ∧
      (∃ v_min : VelocitySpace (GaussianVelocitySpace 2 1),
        ∀ v : VelocitySpace (GaussianVelocitySpace 2 1),
          lddmmPartialMatchingObjective (GaussianSphericalRKHS 2 1)
            (gaussianSpatialKernel 2 1) (sphericalExpKernel 2) 1 (1 / 10) S T v_min ≤
            lddmmPartialMatchingObjective (GaussianSphericalRKHS 2 1)
              (gaussianSpatialKernel 2 1) (sphericalExpKernel 2) 1 (1 / 10) S T v) := by
  dsimp only
  let S : OrientedShape 2 .curve := horizontalSegmentShape 0 1 (1 / 2) zero_lt_one 1 (by simp)
  let T : OrientedShape 2 .curve := horizontalSegmentShape (-1) 2 0 (by norm_num) 1 (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · let μ₀ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    have : IsFiniteMeasure μ₀ := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩
    obtain ⟨u, -, hu_ne⟩ := exists_gaussianVelocitySpace_apply_zero_ne_zero (d := 2) one_pos
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let v₀ : VelocitySpace (GaussianVelocitySpace 2 1) := Lp.const 2 μ₀ u
    refine ⟨v₀, ?_⟩
    rw [velocityEnergy_def]
    have hae : ∀ᵐ t ∂μ₀, ‖v₀ t‖ ^ 2 = ‖u‖ ^ 2 := by
      filter_upwards [Lp.coeFn_const 2 μ₀ u] with t ht
      rw [ht, Function.const_apply]
    have hvol1 : μ₀.real univ = 1 := by
      simp [μ₀, Measure.real, Real.volume_Icc]
    calc (0 : ℝ) < 1 * ‖u‖ ^ 2 := by positivity
      _ = ∫ _, ‖u‖ ^ 2 ∂μ₀ := by rw [integral_const, smul_eq_mul, hvol1]
      _ = ∫ t in Set.Icc (0 : ℝ) 1, ‖v₀ t‖ ^ 2 := (integral_congr_ae hae).symm
  · refine ⟨?_, ?_, ?_⟩
    · rw [measure_horizontalSegmentShape]
      norm_num
    · rw [measure_horizontalSegmentShape]
      norm_num
    · ext p
      simp only [horizontalSegmentShape_carrier, mem_inter_iff, mem_image, mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨s₁, -, hp₁⟩ ⟨s₂, -, hp₂⟩
      have h1 : p 1 = 1 / 2 := by rw [← hp₁, horizontalSegmentPoint_apply_one]
      have h2 : p 1 = 0 := by rw [← hp₂, horizontalSegmentPoint_apply_one]
      linarith
  · let c_T : ℝ := 3 * (Real.exp (-9) * Real.exp 1)
    refine ⟨c_T, by dsimp [c_T]; positivity, fun y hy ↦ ?_⟩
    rw [horizontalSegmentShape_carrier] at hy
    obtain ⟨s₀, hs₀, rfl⟩ := hy
    dsimp only [T]
    rw [shapeRepresenter_horizontalSegmentShape]
    let u₁ : UnitSphere 2 := toUnitSphere ((1 : ℝ) • EuclideanSpace.single 0 1)
    have hu₁ : (u₁ : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 := by
      have hn : ‖((1 : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [one_smul]
        exact (defaultUnitVector_def 2) ▸ norm_eq_of_mem_sphere (defaultUnitVector 2)
      simpa only [u₁, one_smul] using coe_toUnitSphere_of_norm_eq_one hn
    have hkt1 : sphericalExpKernel 2 (T.orientSphere (horizontalSegmentPoint s₀ 0)) u₁ =
        Real.exp 1 := by
      have hor : T.orientSphere (horizontalSegmentPoint s₀ 0) = u₁ := by
        simp [T, u₁, OrientedShape.orientSphere_def]
      rw [hor, sphericalExpKernel_apply, hu₁]; simp
    have hint_ge := intervalIntegral.integral_mono_on (a := -1) (b := 2) (by norm_num)
      ((continuous_const : Continuous fun _ : ℝ ↦ Real.exp (-9) * Real.exp 1).intervalIntegrable
        (μ := volume) (-1) 2)
      ((by
        have hc : Continuous (fun s : ℝ ↦
            gaussianSpatialKernel 2 1 (horizontalSegmentPoint s₀ 0) (horizontalSegmentPoint s 0) *
              sphericalExpKernel 2 (T.orientSphere (horizontalSegmentPoint s₀ 0)) u₁) := by
          simp only [gaussianSpatialKernel_apply, norm_sq_horizontalSegmentPoint_sub]
          fun_prop
        exact hc.intervalIntegrable (μ := volume) (-1) 2))
      (fun s hs ↦ by
        rw [hkt1, gaussianSpatialKernel_apply, norm_sq_horizontalSegmentPoint_sub, sub_self,
          zero_pow two_ne_zero, add_zero, one_pow, div_one]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [hs₀.1, hs₀.2, hs.1, hs.2]))
          (Real.exp_pos 1).le)
    have hconst_int : (∫ _ in (-1 : ℝ)..2, Real.exp (-9) * Real.exp 1) = c_T := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp [c_T]
      ring
    linarith
  · exact proposition_5_exists_lddmm_minimizer (GaussianSphericalRKHS 2 1)
      (gaussianSpatialKernel 2 1) (sphericalExpKernel 2) one_pos (by norm_num) S T

end
end Papers.arxiv_2103_12441
