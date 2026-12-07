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

public import Papers.arxiv_2409_00037.BackprojectionAdjoint
public import Papers.arxiv_2409_00037.ElasticityAndFixedPoint

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Radon-Based DIR Similarity Measures, Euler--Lagrange Formulation, and Fixed Points

This module formalizes Sections 2, 3, and 4 (Lemmas 1, 2, and 3) of `arXiv:2409.00037v1`:
1. The warped template image $T_u(x) = T(x + u(x))$, displacement truncation $u_M$, and
   $L^2(\Omega)$ embedding of warped residuals $T_u - R$ for $u \in H^1(\Omega; \mathbb{R}^2)$.
2. Lemma 1 (`\eqref{eq:LipT}`--`\eqref{eq:LipGradT}`): pointwise and $L^2(\Omega)$ Lipschitz
   continuity of $R - T_u$ and $\nabla T_u$ with respect to $u$.
3. The similarity measures $\mathcal{D}_{SSD}$, $\mathcal{D}_{RSSD}$ (`\eqref{eq:DFR}`), and
   $\mathcal{D}_{R^\#RSSD}$ (`\eqref{eq:DFRG}`), the DIR energy functionals $\mathcal{J}$ and
   $\hat{\mathcal{J}}$ (`\eqref{eq:ProposedDIRProblem}`--`\eqref{eq:PropsedDIRProblemAdapted2}`),
   and their rescaling equivalence for $\alpha > 0$, $\hat\alpha = 1/\alpha$.
4. Lemma 2 (`\eqref{eq:F}`--`\eqref{eq:RadD2}`): domain inner-product identities
   $\mathcal{D}_{RSSD} = \frac{1}{2}\langle \mathcal{R}^\#\mathcal{R}(T_u - R), T_u - R \rangle$
   and $\mathcal{D}_{R^\#RSSD} = \frac{1}{2}\langle (\mathcal{R}^\#\mathcal{R})^2(T_u - R),
   T_u - R \rangle$, first Gâteaux derivatives (`\eqref{eq:GatDerD}`), and equivalence of
   weak Euler--Lagrange critical points (`\eqref{eq:WeakDIRProblem}`) with fixed points of
   `barnafiOperator`.
5. Lemma 3 (`\label{lm:lemma}`, `\eqref{eq:fuL2}`--`\eqref{eq:FuLC}`): verification of hypotheses
   **H1** and **H2** and existence and uniqueness of fixed points for the $RSSD$ and $R^\#RSSD$
   operators on $H = (\ker \varepsilon)^\perp$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00037

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Warped Template Image, Truncation $u_M$, and Sobolev $L^2(\Omega)$ Representatives -/

section WarpedImages

/-- Warped template image $T_u(x) = T(x + u(x))$ from Section 1 (Eq. (1)). -/
def warpedImage (T : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  T (x + u x)

/-- Truncated displacement field $u_M(x) = u(x)$ if $\|u(x)\| < M$ and $0$ otherwise
(Section 2, p. 4). -/
noncomputable def truncateField (M : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if ‖u x‖ < M then u x else 0

/-- Uniform bound $\|u_M(x)\| \le M$ when $M \ge 0$. -/
theorem norm_truncateField_le {M : ℝ} (hM : 0 ≤ M)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖truncateField M u x‖ ≤ M := by
  unfold truncateField
  split_ifs with hlt
  · exact hlt.le
  · simpa using hM

/-- On $\{x : \|u(x)\| < M\}$, replacing $u$ by $u_M$ leaves $T_u$ unchanged:
$T_{u_M}(x) = T_u(x)$. -/
theorem warpedImage_truncateField_eq_of_norm_lt {M : ℝ}
    (T : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖u x‖ < M) :
    warpedImage T (truncateField M u) x = warpedImage T u x := by
  simp [warpedImage, truncateField, hx]

/-- Measurable planar representative of $u \in H^1(\Omega; \mathbb{R}^2)$ constructed from the
canonical `Lp` representatives of its two components. -/
noncomputable def sobolevVecFun (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![(Lp.aestronglyMeasurable ((sobolevH1VecValueL u).ofLp 0)).mk _ x,
      (Lp.aestronglyMeasurable ((sobolevH1VecValueL u).ofLp 1)).mk _ x]

/-- Measurability of `sobolevVecFun Ω u`. -/
theorem measurable_sobolevVecFun (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : SobolevH1Vec Ω) :
    Measurable (sobolevVecFun Ω u) := by
  have hm0 : Measurable ((Lp.aestronglyMeasurable ((sobolevH1VecValueL u).ofLp 0)).mk _) :=
    (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable
  have hm1 : Measurable ((Lp.aestronglyMeasurable ((sobolevH1VecValueL u).ofLp 1)).mk _) :=
    (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable
  have hm_pi : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (![(Lp.aestronglyMeasurable ((sobolevH1VecValueL u).ofLp 0)).mk _ x,
         (Lp.aestronglyMeasurable ((sobolevH1VecValueL u).ofLp 1)).mk _ x] : Fin 2 → ℝ)) := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable.comp
    hm_pi

/-- Almost-everywhere agreement of the $0$-th component of `sobolevVecFun Ω u`. -/
theorem ae_sobolevVecFun_ofLp_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : SobolevH1Vec Ω) :
    (fun x ↦ (sobolevVecFun Ω u x).ofLp 0) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (sobolevH1VecValueL u).ofLp 0 :=
  (Lp.aestronglyMeasurable ((sobolevH1VecValueL u).ofLp 0)).ae_eq_mk.symm

/-- Almost-everywhere agreement of the $1$-st component of `sobolevVecFun Ω u`. -/
theorem ae_sobolevVecFun_ofLp_one (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : SobolevH1Vec Ω) :
    (fun x ↦ (sobolevVecFun Ω u x).ofLp 1) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (sobolevH1VecValueL u).ofLp 1 :=
  (Lp.aestronglyMeasurable ((sobolevH1VecValueL u).ofLp 1)).ae_eq_mk.symm

/-- Almost-everywhere additivity of `sobolevVecFun`. -/
theorem ae_sobolevVecFun_add (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u₁ u₂ : SobolevH1Vec Ω) :
    sobolevVecFun Ω (u₁ + u₂) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ sobolevVecFun Ω u₁ x + sobolevVecFun Ω u₂ x := by
  have ha0 := Lp.coeFn_add ((sobolevH1VecValueL u₁).ofLp 0) ((sobolevH1VecValueL u₂).ofLp 0)
  have ha1 := Lp.coeFn_add ((sobolevH1VecValueL u₁).ofLp 1) ((sobolevH1VecValueL u₂).ofLp 1)
  filter_upwards [ae_sobolevVecFun_ofLp_zero Ω (u₁ + u₂),
    ae_sobolevVecFun_ofLp_one Ω (u₁ + u₂),
    ae_sobolevVecFun_ofLp_zero Ω u₁, ae_sobolevVecFun_ofLp_one Ω u₁,
    ae_sobolevVecFun_ofLp_zero Ω u₂, ae_sobolevVecFun_ofLp_one Ω u₂,
    ha0, ha1] with x h0 h1 h10 h11 h20 h21 ha0' ha1'
  apply PiLp.ext
  intro i
  fin_cases i
  · change (sobolevVecFun Ω (u₁ + u₂) x).ofLp 0 =
      (sobolevVecFun Ω u₁ x).ofLp 0 + (sobolevVecFun Ω u₂ x).ofLp 0
    rw [h0, h10, h20]
    have hcomp : ((sobolevH1VecValueL (u₁ + u₂)).ofLp 0) =
        (sobolevH1VecValueL u₁).ofLp 0 + (sobolevH1VecValueL u₂).ofLp 0 := by
      rw [map_add]
      rfl
    rw [hcomp]
    exact ha0'
  · change (sobolevVecFun Ω (u₁ + u₂) x).ofLp 1 =
      (sobolevVecFun Ω u₁ x).ofLp 1 + (sobolevVecFun Ω u₂ x).ofLp 1
    rw [h1, h11, h21]
    have hcomp : ((sobolevH1VecValueL (u₁ + u₂)).ofLp 1) =
        (sobolevH1VecValueL u₁).ofLp 1 + (sobolevH1VecValueL u₂).ofLp 1 := by
      rw [map_add]
      rfl
    rw [hcomp]
    exact ha1'

/-- Almost-everywhere scalar homogeneity of `sobolevVecFun`. -/
theorem ae_sobolevVecFun_smul (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) (u : SobolevH1Vec Ω) :
    sobolevVecFun Ω (c • u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ c • sobolevVecFun Ω u x := by
  have hs0 := Lp.coeFn_smul c ((sobolevH1VecValueL u).ofLp 0)
  have hs1 := Lp.coeFn_smul c ((sobolevH1VecValueL u).ofLp 1)
  filter_upwards [ae_sobolevVecFun_ofLp_zero Ω (c • u),
    ae_sobolevVecFun_ofLp_one Ω (c • u),
    ae_sobolevVecFun_ofLp_zero Ω u, ae_sobolevVecFun_ofLp_one Ω u,
    hs0, hs1] with x h0 h1 hu0 hu1 hs0' hs1'
  apply PiLp.ext
  intro i
  fin_cases i
  · change (sobolevVecFun Ω (c • u) x).ofLp 0 = c * (sobolevVecFun Ω u x).ofLp 0
    rw [h0, hu0]
    have hcomp : ((sobolevH1VecValueL (c • u)).ofLp 0) =
        c • (sobolevH1VecValueL u).ofLp 0 := by
      rw [map_smul]
      rfl
    rw [hcomp]
    exact hs0'
  · change (sobolevVecFun Ω (c • u) x).ofLp 1 = c * (sobolevVecFun Ω u x).ofLp 1
    rw [h1, hu1]
    have hcomp : ((sobolevH1VecValueL (c • u)).ofLp 1) =
        c • (sobolevH1VecValueL u).ofLp 1 := by
      rw [map_smul]
      rfl
    rw [hcomp]
    exact hs1'

/-- Integrability of `x ↦ ‖sobolevVecFun Ω u x‖ ^ 2` on $\Omega$. -/
theorem integrable_norm_sobolevVecFun_sq (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : SobolevH1Vec Ω) :
    Integrable (fun x ↦ ‖sobolevVecFun Ω u x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hcon : (fun x ↦ ‖sobolevVecFun Ω u x‖ ^ 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ ((sobolevH1VecValueL u).ofLp 0 x) ^ 2 + ((sobolevH1VecValueL u).ofLp 1 x) ^ 2 := by
    filter_upwards [ae_sobolevVecFun_ofLp_zero Ω u, ae_sobolevVecFun_ofLp_one Ω u] with x h0 h1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1]
  refine Integrable.congr ?_ hcon.symm
  exact ((Lp.memLp ((sobolevH1VecValueL u).ofLp 0)).integrable_sq).add
    ((Lp.memLp ((sobolevH1VecValueL u).ofLp 1)).integrable_sq)

/-- Exact $L^2(\Omega)$ squared norm identity
$\int_\Omega \|u(x)\|^2\,dx = \|u\|_{L^2(\Omega; \mathbb{R}^2)}^2$. -/
theorem integral_norm_sobolevVecFun_sq (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : SobolevH1Vec Ω) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω u x‖ ^ 2) =
      ‖sobolevH1VecValueL u‖ ^ 2 := by
  set v₀ := (sobolevH1VecValueL u).ofLp 0
  set v₁ := (sobolevH1VecValueL u).ofLp 1
  have hcon : (fun x ↦ ‖sobolevVecFun Ω u x‖ ^ 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ v₀ x ^ 2 + v₁ x ^ 2 := by
    filter_upwards [ae_sobolevVecFun_ofLp_zero Ω u, ae_sobolevVecFun_ofLp_one Ω u] with x h0 h1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1, v₀, v₁]
  have hsum : ‖sobolevH1VecValueL u‖ ^ 2 = ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  rw [integral_congr_ae hcon,
    integral_add (Lp.memLp v₀).integrable_sq (Lp.memLp v₁).integrable_sq, hsum]
  have hn0 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), v₀ x ^ 2) = ‖v₀‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [sq]
  have hn1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), v₁ x ^ 2) = ‖v₁‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [sq]
  rw [hn0, hn1]

/-- Difference version of `integral_norm_sobolevVecFun_sq`. -/
theorem integral_norm_sobolevVecFun_sub_sq (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u₁ u₂ : SobolevH1Vec Ω) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖sobolevVecFun Ω u₁ x - sobolevVecFun Ω u₂ x‖ ^ 2) =
      ‖sobolevH1VecValueL (u₁ - u₂)‖ ^ 2 := by
  have hdiff : sobolevVecFun Ω (u₁ - u₂) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ sobolevVecFun Ω u₁ x - sobolevVecFun Ω u₂ x := by
    have hsub : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by rw [neg_one_smul, sub_eq_add_neg]
    rw [hsub]
    filter_upwards [ae_sobolevVecFun_add Ω u₁ ((-1 : ℝ) • u₂),
      ae_sobolevVecFun_smul Ω (-1 : ℝ) u₂] with x ha hs
    rw [ha, hs, neg_one_smul, ← sub_eq_add_neg]
  refine (integral_congr_ae (hdiff.mono fun x hx ↦ ?_)).symm.trans
    (integral_norm_sobolevVecFun_sq Ω (u₁ - u₂))
  simp only [hx]

/-- Bounded measurable functions on $\Omega \subseteq \text{ball } 0\ R_0$ belong to
$L^2(\Omega)$. -/
theorem memLp_of_measurable_of_bdd {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_m : Measurable f)
    {M : ℝ} (hf_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |f x| ≤ M) :
    MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hΩ).trans_lt measure_ball_lt_top
  exact MemLp.of_bound hf_m.aestronglyMeasurable M (ae_restrict_of_forall_mem
    Ω.isOpen.measurableSet fun x hx ↦ by simpa [Real.norm_eq_abs] using hf_bdd x hx)

/-- The warped image $T_u$ belongs to $L^2(\Omega)$ when $T$ is continuous and bounded and
$\Omega \subseteq \text{ball } 0\ R_0$. -/
theorem memLp_warpedImage {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {T : EuclideanSpace ℝ (Fin 2) → ℝ} (hT_cont : Continuous T)
    {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T) (u : SobolevH1Vec Ω) :
    MemLp (warpedImage T (sobolevVecFun Ω u)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  memLp_of_measurable_of_bdd hΩ
    (hT_cont.measurable.comp (measurable_id.add (measurable_sobolevVecFun Ω u)))
    (fun _ _ ↦ hT_bdd _)

/-- Warped image $T_u$ as an element of $L^2(\Omega)$. -/
noncomputable def warpedImageL2 {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {T : EuclideanSpace ℝ (Fin 2) → ℝ} (hT_cont : Continuous T)
    {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T) (u : SobolevH1Vec Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (memLp_warpedImage hΩ hT_cont hT_bdd u).toLp _

/-- Unfolding of `warpedImageL2`. -/
theorem warpedImageL2_def {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {T : EuclideanSpace ℝ (Fin 2) → ℝ} (hT_cont : Continuous T)
    {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T) (u : SobolevH1Vec Ω) :
    warpedImageL2 hΩ hT_cont hT_bdd u =
      (memLp_warpedImage hΩ hT_cont hT_bdd u).toLp (warpedImage T (sobolevVecFun Ω u)) :=
  rfl

/-- Reference image $R$ as an element of $L^2(\Omega)$. -/
noncomputable def imageL2 {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (memLp_of_measurable_of_bdd hΩ hR_m hR_bdd).toLp R

/-- Unfolding of `imageL2`. -/
theorem imageL2_def {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R) :
    imageL2 hΩ hR_m hR_bdd = (memLp_of_measurable_of_bdd hΩ hR_m hR_bdd).toLp R :=
  rfl

/-- Residual $T_u - R \in L^2(\Omega)$. -/
noncomputable def warpedResidualL2 {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (u : SobolevH1Vec Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  warpedImageL2 hΩ hT_cont hT_bdd u - imageL2 hΩ hR_m hR_bdd

/-- Unfolding of `warpedResidualL2`. -/
theorem warpedResidualL2_def {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (u : SobolevH1Vec Ω) :
    warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u =
      warpedImageL2 hΩ hT_cont hT_bdd u - imageL2 hΩ hR_m hR_bdd :=
  rfl

end WarpedImages

/-! ### 2. Lemma 1: Pointwise and $L^2(\Omega)$ Lipschitz Bounds for $R - T_u$ and $\nabla T_u$ -/

section Lemma1Lipschitz

/-- **Lemma 1, Eq. `\eqref{eq:LipT}`**: pointwise Lipschitz continuity of $u \mapsto T_u(x) - R(x)$
when $T$ is $L_T$-Lipschitz. -/
theorem abs_warpedResidual_sub_le
    {T : EuclideanSpace ℝ (Fin 2) → ℝ} {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    |(warpedImage T u₁ x - R x) - (warpedImage T u₂ x - R x)| ≤
      (L_T : ℝ) * ‖u₁ x - u₂ x‖ := by
  have hsub : (warpedImage T u₁ x - R x) - (warpedImage T u₂ x - R x) =
      T (x + u₁ x) - T (x + u₂ x) := by
    simp [warpedImage]
  rw [hsub, ← Real.dist_eq]
  calc dist (T (x + u₁ x)) (T (x + u₂ x))
      ≤ (L_T : ℝ) * dist (x + u₁ x) (x + u₂ x) := hT_lip.dist_le_mul _ _
    _ = (L_T : ℝ) * ‖u₁ x - u₂ x‖ := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub]

/-- **Lemma 1, Eq. `\eqref{eq:LipGradT}`**: pointwise Lipschitz continuity of
$u \mapsto \nabla T_u(x) = \nabla T(x + u(x))$ when $\nabla T$ is $L_{\nabla T}$-Lipschitz. -/
theorem norm_gradWarped_sub_le
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    (u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradT (x + u₁ x) - gradT (x + u₂ x)‖ ≤
      (L_gradT : ℝ) * ‖u₁ x - u₂ x‖ := by
  rw [← dist_eq_norm]
  calc dist (gradT (x + u₁ x)) (gradT (x + u₂ x))
      ≤ (L_gradT : ℝ) * dist (x + u₁ x) (x + u₂ x) := hgradT_lip.dist_le_mul _ _
    _ = (L_gradT : ℝ) * ‖u₁ x - u₂ x‖ := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub]

/-- **Lemma 1 ($L^2(\Omega)$ estimate)**:
$\|(T_{u_1} - R) - (T_{u_2} - R)\|_{L^2(\Omega)} \le
  \mathrm{Lip}(T) \|u_1 - u_2\|_{L^2(\Omega)}$. -/
theorem norm_warpedResidualL2_sub_le {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (u₁ u₂ : SobolevH1Vec Ω) :
    ‖warpedResidualL2 hΩ hR_m hR_bdd hT_lip.continuous hT_bdd u₁ -
        warpedResidualL2 hΩ hR_m hR_bdd hT_lip.continuous hT_bdd u₂‖ ≤
      (L_T : ℝ) * ‖sobolevH1VecValueL (u₁ - u₂)‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← integral_norm_sobolevVecFun_sub_sq Ω u₁ u₂, ← integral_const_mul]
  have hdiff : warpedResidualL2 hΩ hR_m hR_bdd hT_lip.continuous hT_bdd u₁ -
      warpedResidualL2 hΩ hR_m hR_bdd hT_lip.continuous hT_bdd u₂ =
      warpedImageL2 hΩ hT_lip.continuous hT_bdd u₁ -
        warpedImageL2 hΩ hT_lip.continuous hT_bdd u₂ := by
    simp [warpedResidualL2]
  rw [hdiff, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun x ↦ inner ℝ
      ((warpedImageL2 hΩ hT_lip.continuous hT_bdd u₁ -
        warpedImageL2 hΩ hT_lip.continuous hT_bdd u₂) x)
      ((warpedImageL2 hΩ hT_lip.continuous hT_bdd u₁ -
        warpedImageL2 hΩ hT_lip.continuous hT_bdd u₂) x)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ (warpedImage T (sobolevVecFun Ω u₁) x -
        warpedImage T (sobolevVecFun Ω u₂) x) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (warpedImageL2 hΩ hT_lip.continuous hT_bdd u₁)
        (warpedImageL2 hΩ hT_lip.continuous hT_bdd u₂),
      (memLp_warpedImage hΩ hT_lip.continuous hT_bdd u₁).coeFn_toLp,
      (memLp_warpedImage hΩ hT_lip.continuous hT_bdd u₂).coeFn_toLp] with x hsub h1 h2
    rw [hsub, Pi.sub_apply]
    dsimp only [warpedImageL2]
    rw [h1, h2]
    simp [sq]
  rw [integral_congr_ae hae]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((integrable_norm_sobolevVecFun_sq Ω (u₁ - u₂)).congr ?_ |>.const_mul _)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · have hsub : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by rw [neg_one_smul, sub_eq_add_neg]
    rw [hsub]
    filter_upwards [ae_sobolevVecFun_add Ω u₁ ((-1 : ℝ) • u₂),
      ae_sobolevVecFun_smul Ω (-1 : ℝ) u₂] with x ha hs
    rw [ha, hs, neg_one_smul, ← sub_eq_add_neg]
  · have hlip := abs_warpedResidual_sub_le hT_lip R (sobolevVecFun Ω u₁) (sobolevVecFun Ω u₂) x
    simp only [sub_sub_sub_cancel_right] at hlip
    calc (warpedImage T (sobolevVecFun Ω u₁) x - warpedImage T (sobolevVecFun Ω u₂) x) ^ 2
        = |warpedImage T (sobolevVecFun Ω u₁) x - warpedImage T (sobolevVecFun Ω u₂) x| ^ 2 :=
          (sq_abs _).symm
      _ ≤ ((L_T : ℝ) * ‖sobolevVecFun Ω u₁ x - sobolevVecFun Ω u₂ x‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hlip 2
      _ = (L_T : ℝ) ^ 2 * ‖sobolevVecFun Ω u₁ x - sobolevVecFun Ω u₂ x‖ ^ 2 := by ring

end Lemma1Lipschitz

/-! ### 3. Similarity Measures $\mathcal{D}_{SSD}$, $\mathcal{D}_{RSSD}$,
$\mathcal{D}_{R^\#RSSD}$ & Functionals -/

section SimilarityMeasures

/-- Classical SSD similarity measure (Eq. `\eqref{eq:DSSD}`):
$\mathcal{D}_{SSD}(R, T; u) = \frac{1}{2} \|T_u - R\|_{L^2(\Omega)}^2$. -/
noncomputable def ssdSimilarity {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (u : SobolevH1Vec Ω) : ℝ :=
  (1 / 2 : ℝ) * ‖warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u‖ ^ 2

/-- Proposed Radon-space similarity measure $\mathcal{D}_{RSSD}$ (Eq. `\eqref{eq:DFR}`):
$\mathcal{D}_{RSSD}(R, T; u) =
  \frac{1}{2} \|\mathcal{R}(T_u - R)\|_{L^2(S^1_+ \times \mathbb{R})}^2$. -/
noncomputable def rssdSimilarity {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (u : SobolevH1Vec Ω) : ℝ :=
  (1 / 2 : ℝ) * ‖domainRadonL hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ ^ 2

/-- Proposed backprojection-domain similarity measure $\mathcal{D}_{R^\#RSSD}$
(Eq. `\eqref{eq:DFRG}`):
$\mathcal{D}_{R^\#RSSD}(R, T; u) =
  \frac{1}{2} \|\mathcal{R}^\#\mathcal{R}(T_u - R)\|_{L^2(\Omega)}^2$. -/
noncomputable def rSharpRssdSimilarity {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (u : SobolevH1Vec Ω) : ℝ :=
  (1 / 2 : ℝ) * ‖radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ ^ 2

/-- Original DIR objective $\mathcal{J}_{RSSD}(u) = \mathcal{D}_{RSSD}(R, T; u) +
\alpha_{RSSD} \mathcal{S}(u)$ (Eq. `\eqref{eq:ProposedDIRProblem}`). -/
noncomputable def dirFunctionalRSSD {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (μ lam α : ℝ) (u : SobolevH1Vec Ω) : ℝ :=
  rssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd u + α * leeRegularizer μ lam u

/-- Adapted DIR objective $\hat{\mathcal{J}}_{RSSD}(u) = \mathcal{S}(u) +
\hat\alpha_{RSSD} \mathcal{D}_{RSSD}(R, T; u)$ (Eq. `\eqref{eq:PropsedDIRProblemAdapted}`). -/
noncomputable def adaptedDirFunctionalRSSD {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (μ lam αhat : ℝ) (u : SobolevH1Vec Ω) : ℝ :=
  leeRegularizer μ lam u + αhat * rssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd u

/-- Unfolding of `adaptedDirFunctionalRSSD`. -/
theorem adaptedDirFunctionalRSSD_def {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (μ lam αhat : ℝ) (u : SobolevH1Vec Ω) :
    adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u =
      leeRegularizer μ lam u + αhat * rssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd u :=
  rfl

/-- Original DIR objective $\mathcal{J}_{R^\#RSSD}(u) = \mathcal{D}_{R^\#RSSD}(R, T; u) +
\alpha_{R^\#RSSD} \mathcal{S}(u)$ (Eq. `\eqref{eq:ProposedDIRProblem2}`). -/
noncomputable def dirFunctionalRSharpRSSD {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (μ lam α : ℝ) (u : SobolevH1Vec Ω) : ℝ :=
  rSharpRssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd u + α * leeRegularizer μ lam u

/-- Adapted DIR objective $\hat{\mathcal{J}}_{R^\#RSSD}(u) = \mathcal{S}(u) +
\hat\alpha_{R^\#RSSD} \mathcal{D}_{R^\#RSSD}(R, T; u)$
(Eq. `\eqref{eq:PropsedDIRProblemAdapted2}`). -/
noncomputable def adaptedDirFunctionalRSharpRSSD {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (μ lam αhat : ℝ) (u : SobolevH1Vec Ω) : ℝ :=
  leeRegularizer μ lam u + αhat * rSharpRssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd u

/-- Unfolding of `adaptedDirFunctionalRSharpRSSD`. -/
theorem adaptedDirFunctionalRSharpRSSD_def {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (μ lam αhat : ℝ) (u : SobolevH1Vec Ω) :
    adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u =
      leeRegularizer μ lam u +
        αhat * rSharpRssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd u :=
  rfl

/-- Rescaling identity $\mathcal{J}_{RSSD}(u) = \alpha \hat{\mathcal{J}}_{RSSD}(u)$ for
$\alpha \ne 0$ and $\hat\alpha = 1/\alpha$ (Section 4, p. 6). -/
theorem dirFunctionalRSSD_eq_mul_adapted {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (μ lam : ℝ) {α : ℝ} (hα : α ≠ 0) (u : SobolevH1Vec Ω) :
    dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam α u =
      α * adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam (1 / α) u := by
  simp only [dirFunctionalRSSD, adaptedDirFunctionalRSSD, mul_add]
  rw [← mul_assoc, mul_one_div_cancel hα, one_mul, add_comm]

/-- Minimizer equivalence between $\mathcal{J}_{RSSD}$ and $\hat{\mathcal{J}}_{RSSD}$ for
$\alpha > 0$ and $\hat\alpha = 1/\alpha$. -/
theorem isMinOn_dirFunctionalRSSD_iff_adapted {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (μ lam : ℝ) {α : ℝ} (hα : 0 < α) (S : Set (SobolevH1Vec Ω)) (u : SobolevH1Vec Ω) :
    IsMinOn (dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam α) S u ↔
      IsMinOn (adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam (1 / α)) S u := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    dirFunctionalRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam hα.ne']
  exact forall₂_congr fun _ _ ↦ mul_le_mul_iff_of_pos_left hα

/-- Rescaling identity $\mathcal{J}_{R^\#RSSD}(u) = \alpha \hat{\mathcal{J}}_{R^\#RSSD}(u)$ for
$\alpha \ne 0$ and $\hat\alpha = 1/\alpha$. -/
theorem dirFunctionalRSharpRSSD_eq_mul_adapted {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (μ lam : ℝ) {α : ℝ} (hα : α ≠ 0) (u : SobolevH1Vec Ω) :
    dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam α u =
      α * adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam (1 / α) u := by
  simp only [dirFunctionalRSharpRSSD, adaptedDirFunctionalRSharpRSSD, mul_add]
  rw [← mul_assoc, mul_one_div_cancel hα, one_mul, add_comm]

/-- Minimizer equivalence between $\mathcal{J}_{R^\#RSSD}$ and $\hat{\mathcal{J}}_{R^\#RSSD}$
for $\alpha > 0$ and $\hat\alpha = 1/\alpha$. -/
theorem isMinOn_dirFunctionalRSharpRSSD_iff_adapted {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (μ lam : ℝ) {α : ℝ} (hα : 0 < α) (S : Set (SobolevH1Vec Ω)) (u : SobolevH1Vec Ω) :
    IsMinOn (dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam α) S u ↔
      IsMinOn (adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam (1 / α))
        S u := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    dirFunctionalRSharpRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam hα.ne']
  exact forall₂_congr fun _ _ ↦ mul_le_mul_iff_of_pos_left hα

end SimilarityMeasures

/-! ### 4. Lemma 2: Domain Inner-Product Identities, Gâteaux Derivatives & Weak Formulation -/

section Lemma2Gateaux

/-- **Lemma 2, Eq. `\eqref{eq:RadD}`**: domain inner-product identity
$\mathcal{D}_{RSSD}(R, T; u) = \frac{1}{2} \langle \mathcal{R}^\#\mathcal{R}(T_u - R),
T_u - R \rangle_{L^2(\Omega)}$. -/
theorem rssdSimilarity_eq_half_inner_radonNormalOp {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (u : SobolevH1Vec Ω) :
    rssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd u =
      (1 / 2 : ℝ) * ⟪radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
        warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u⟫_ℝ := by
  rw [rssdSimilarity, inner_radonNormalOp_eq_inner_domainRadonL, real_inner_self_eq_norm_sq]

/-- **Lemma 2, Eq. `\eqref{eq:RadD2}`**: domain inner-product identity
$\mathcal{D}_{R^\#RSSD}(R, T; u) = \frac{1}{2} \langle (\mathcal{R}^\#\mathcal{R})^2(T_u - R),
T_u - R \rangle_{L^2(\Omega)}$. -/
theorem rSharpRssdSimilarity_eq_half_inner_backprojNormalOp {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (u : SobolevH1Vec Ω) :
    rSharpRssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd u =
      (1 / 2 : ℝ) * ⟪backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
        warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u⟫_ℝ := by
  rw [rSharpRssdSimilarity, inner_backprojNormalOp_eq_inner_radonNormalOp,
    real_inner_self_eq_norm_sq]

/-- Pointwise directional variation
$x \mapsto \langle \nabla T(x + u(x)), v(x) \rangle_{\mathbb{R}^2}$. -/
noncomputable def warpedDerivFun (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u v : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪gradT (x + sobolevVecFun Ω u x), sobolevVecFun Ω v x⟫_ℝ

/-- Unfolding of `warpedDerivFun`. -/
theorem warpedDerivFun_apply (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u v : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin 2)) :
    warpedDerivFun Ω gradT u v x =
      ⟪gradT (x + sobolevVecFun Ω u x), sobolevVecFun Ω v x⟫_ℝ :=
  rfl

/-- `warpedDerivFun` belongs to $L^2(\Omega)$ when $\nabla T$ is continuous and bounded. -/
theorem memLp_warpedDerivFun (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u v : SobolevH1Vec Ω) :
    MemLp (warpedDerivFun Ω gradT u v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hm : Measurable (warpedDerivFun Ω gradT u v) :=
    continuous_inner.measurable.comp
      ((hgradT_cont.measurable.comp (measurable_id.add (measurable_sobolevVecFun Ω u))).prodMk
        (measurable_sobolevVecFun Ω v))
  have hM_nn : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ((integrable_norm_sobolevVecFun_sq Ω v).const_mul (M_gradT ^ 2)).mono'
    (hm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc (warpedDerivFun Ω gradT u v x) ^ 2
      = |warpedDerivFun Ω gradT u v x| ^ 2 := (sq_abs _).symm
    _ ≤ (‖gradT (x + sobolevVecFun Ω u x)‖ * ‖sobolevVecFun Ω v x‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ ≤ (M_gradT * ‖sobolevVecFun Ω v x‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (hgradT_bdd _) (norm_nonneg _)) 2
    _ = M_gradT ^ 2 * ‖sobolevVecFun Ω v x‖ ^ 2 := by ring

/-- Directional variation $D_u(T_u)[v] = \langle \nabla T_u, v \rangle$ in $L^2(\Omega)$. -/
noncomputable def warpedDerivL2 (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u v : SobolevH1Vec Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u v).toLp _

/-- Unfolding of `warpedDerivL2`. -/
theorem warpedDerivL2_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u v : SobolevH1Vec Ω) :
    warpedDerivL2 Ω hgradT_cont hgradT_bdd u v =
      (memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u v).toLp
        (warpedDerivFun Ω gradT u v) :=
  rfl

/-- $L^2(\Omega)$ bound $\|D_u(T_u)[v]\|_{L^2(\Omega)} \le M_{\nabla T} \|v\|_{L^2(\Omega)}$. -/
theorem norm_warpedDerivL2_le (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u v : SobolevH1Vec Ω) :
    ‖warpedDerivL2 Ω hgradT_cont hgradT_bdd u v‖ ≤
      M_gradT * ‖sobolevH1VecValueL v‖ := by
  have hM_nn : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← integral_norm_sobolevVecFun_sq Ω v, ← integral_const_mul,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun x ↦ inner ℝ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v x)
      (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v x)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ (warpedDerivFun Ω gradT u v x) ^ 2 := by
    filter_upwards [(memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u v).coeFn_toLp] with x hx
    dsimp only [warpedDerivL2] at hx ⊢
    rw [hx]
    simp [sq]
  rw [integral_congr_ae hae]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((integrable_norm_sobolevVecFun_sq Ω v).const_mul (M_gradT ^ 2))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  calc (warpedDerivFun Ω gradT u v x) ^ 2
      = |warpedDerivFun Ω gradT u v x| ^ 2 := (sq_abs _).symm
    _ ≤ (‖gradT (x + sobolevVecFun Ω u x)‖ * ‖sobolevVecFun Ω v x‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ ≤ (M_gradT * ‖sobolevVecFun Ω v x‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (hgradT_bdd _) (norm_nonneg _)) 2
    _ = M_gradT ^ 2 * ‖sobolevVecFun Ω v x‖ ^ 2 := by ring

/-- Helper: measurability of difference quotients of warped images for measurable vector fields. -/
private lemma measurable_slope_warpedImage
    {T : EuclideanSpace ℝ (Fin 2) → ℝ} (hT_cont : Continuous T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hgradT_cont : Continuous gradT)
    {u_fn v_fn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_m : Measurable u_fn) (hv_m : Measurable v_fn) (t : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      t⁻¹ * (T (x + u_fn x + t • v_fn x) - T (x + u_fn x)) -
        ⟪gradT (x + u_fn x), v_fn x⟫_ℝ) := by
  have h1 : Measurable (fun x ↦ x + u_fn x) :=
    continuous_add.measurable.comp (measurable_id.prodMk hu_m)
  have h2 : Measurable (fun x ↦ x + u_fn x + t • v_fn x) :=
    continuous_add.measurable.comp
      (h1.prodMk ((continuous_const_smul t).measurable.comp hv_m))
  have h_in : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ⟪p.1, p.2⟫_ℝ) := continuous_inner
  exact (measurable_const.mul ((hT_cont.measurable.comp h2).sub (hT_cont.measurable.comp h1))).sub
    (h_in.measurable.comp ((hgradT_cont.measurable.comp h1).prodMk hv_m))

/-- Gâteaux derivative of $u \mapsto T_u$ in $L^2(\Omega)$ along $v$:
$\frac{d}{dt}\big|_{t=0} T_{u + tv} = \langle \nabla T_u, v \rangle$ in $L^2(\Omega)$. -/
theorem hasDerivAt_warpedImageL2 {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {T : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u v : SobolevH1Vec Ω) :
    HasDerivAt (fun t : ℝ ↦ warpedImageL2 hΩ hT_cont hT_bdd (u + t • v))
      (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hM_nn : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
  set u_fn := sobolevVecFun Ω u
  set v_fn := sobolevVecFun Ω v
  have hu_m : Measurable u_fn := measurable_sobolevVecFun Ω u
  have hv_m : Measurable v_fn := measurable_sobolevVecFun Ω v
  let q : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
    t⁻¹ * (T (x + u_fn x + t • v_fn x) - T (x + u_fn x)) -
    ⟪gradT (x + u_fn x), v_fn x⟫_ℝ
  have hnorm_sq : ∀ t : ℝ,
      ‖t⁻¹ • (warpedImageL2 hΩ hT_cont hT_bdd (u + t • v) -
          warpedImageL2 hΩ hT_cont hT_bdd u) -
        warpedDerivL2 Ω hgradT_cont hgradT_bdd u v‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (q t x) ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        (t⁻¹ • (warpedImageL2 hΩ hT_cont hT_bdd (u + t • v) -
          warpedImageL2 hΩ hT_cont hT_bdd u))
        (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v),
      Lp.coeFn_smul t⁻¹ (warpedImageL2 hΩ hT_cont hT_bdd (u + t • v) -
        warpedImageL2 hΩ hT_cont hT_bdd u),
      Lp.coeFn_sub (warpedImageL2 hΩ hT_cont hT_bdd (u + t • v))
        (warpedImageL2 hΩ hT_cont hT_bdd u),
      (memLp_warpedImage hΩ hT_cont hT_bdd (u + t • v)).coeFn_toLp,
      (memLp_warpedImage hΩ hT_cont hT_bdd u).coeFn_toLp,
      (memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u v).coeFn_toLp,
      ae_sobolevVecFun_add Ω u (t • v),
      ae_sobolevVecFun_smul Ω t v] with x h1 h2 h3 h4 h5 h6 ha hs
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply]
    dsimp only [warpedImageL2, warpedDerivL2]
    rw [h4, h5, h6]
    simp only [warpedImage, warpedDerivFun, smul_eq_mul, ha, hs, ← add_assoc,
      RCLike.inner_apply, conj_trivial, sq, q, u_fn, v_fn]
  have h_tendsto_int :
      Tendsto (fun t : ℝ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (q t x) ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (0 : ℝ) := by simp
    conv_rhs => rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ (2 * M_gradT) ^ 2 * ‖v_fn x‖ ^ 2) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun (t : ℝ) ↦
        ((measurable_slope_warpedImage hT_cont hgradT_cont hu_m hv_m t).pow_const
          2).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun (t : ℝ) (ht : t ≠ 0) ↦ ?_
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hmvt : |T (x + sobolevVecFun Ω u x + t • sobolevVecFun Ω v x) -
          T (x + sobolevVecFun Ω u x)| ≤ M_gradT * ‖t • sobolevVecFun Ω v x‖ := by
        rw [← Real.norm_eq_abs]
        have hle := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun y _ ↦ (hT_grad y).hasFDerivAt.hasFDerivWithinAt)
          (fun y _ ↦ by
            rw [LinearIsometryEquiv.norm_map]
            exact hgradT_bdd y)
          (mem_univ (x + sobolevVecFun Ω u x))
          (mem_univ (x + sobolevVecFun Ω u x + t • sobolevVecFun Ω v x))
        simpa only [add_sub_cancel_left] using hle
      have hq_abs : |q t x| ≤ 2 * M_gradT * ‖sobolevVecFun Ω v x‖ := by
        calc |q t x|
            ≤ |t⁻¹ * (T (x + sobolevVecFun Ω u x + t • sobolevVecFun Ω v x) -
                T (x + sobolevVecFun Ω u x))| +
              |⟪gradT (x + sobolevVecFun Ω u x), sobolevVecFun Ω v x⟫_ℝ| := abs_sub _ _
          _ = |t|⁻¹ * |T (x + sobolevVecFun Ω u x + t • sobolevVecFun Ω v x) -
                T (x + sobolevVecFun Ω u x)| +
              |⟪gradT (x + sobolevVecFun Ω u x), sobolevVecFun Ω v x⟫_ℝ| := by
              rw [abs_mul, abs_inv]
          _ ≤ |t|⁻¹ * (M_gradT * ‖t • sobolevVecFun Ω v x‖) +
              ‖gradT (x + sobolevVecFun Ω u x)‖ * ‖sobolevVecFun Ω v x‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg t)))
                (abs_real_inner_le_norm _ _)
          _ ≤ |t|⁻¹ * (M_gradT * (|t| * ‖sobolevVecFun Ω v x‖)) +
              M_gradT * ‖sobolevVecFun Ω v x‖ := by
              rw [norm_smul, Real.norm_eq_abs]
              gcongr
              exact hgradT_bdd _
          _ = 2 * M_gradT * ‖sobolevVecFun Ω v x‖ := by
              have habs_ne : |t| ≠ 0 := abs_ne_zero.mpr ht
              field_simp [habs_ne]
              ring
      calc (q t x) ^ 2 = |q t x| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * M_gradT * ‖sobolevVecFun Ω v x‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
        _ = (2 * M_gradT) ^ 2 * ‖sobolevVecFun Ω v x‖ ^ 2 := by ring
    · exact (integrable_norm_sobolevVecFun_sq Ω v).const_mul ((2 * M_gradT) ^ 2)
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hd_pt : HasDerivAt (fun t : ℝ ↦ T (x + sobolevVecFun Ω u x + t • sobolevVecFun Ω v x))
          ⟪gradT (x + sobolevVecFun Ω u x), sobolevVecFun Ω v x⟫_ℝ 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ x + sobolevVecFun Ω u x + t • sobolevVecFun Ω v x)
            (sobolevVecFun Ω v x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (sobolevVecFun Ω v x)).const_add
            (x + sobolevVecFun Ω u x)
        have hcomp :=
          (hT_grad (x + sobolevVecFun Ω u x + (0 : ℝ) • sobolevVecFun Ω v x)).hasFDerivAt
            |>.comp_hasDerivAt (0 : ℝ) hline
        convert hcomp using 1
        · ext t
          simp [Function.comp_apply]
        · simp [InnerProductSpace.toDual_apply_apply]
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd_pt
      have hq_lim : Tendsto (fun t : ℝ ↦ q t x) (𝓝[≠] 0) (𝓝 0) := by
        have hsub_lim := hd_pt.sub_const ⟪gradT (x + sobolevVecFun Ω u x), sobolevVecFun Ω v x⟫_ℝ
        rw [sub_self] at hsub_lim
        simpa [q, slope_def_field, div_eq_inv_mul] using hsub_lim
      simpa using hq_lim.pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := h_tendsto_int.sqrt
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun t ↦ ?_
  have ht0 : u + (0 + t) • v = u + t • v := by rw [zero_add]
  have hu0 : u + (0 : ℝ) • v = u := by simp
  simp only [ht0, hu0, ← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]

/-- Helper: derivative of $t \mapsto \frac{1}{2} \|g(t)\|^2$ at $t = 0$ is
$\langle g(0), g'(0) \rangle$. -/
private theorem hasDerivAt_half_norm_sq {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {g : ℝ → Y} {g' : Y} (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖g t‖ ^ 2) ⟪g 0, g'⟫_ℝ 0 := by
  have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖g t‖ ^ 2) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * ⟪g t, g t⟫_ℝ := by
    ext t
    rw [real_inner_self_eq_norm_sq]
  rw [hfun]
  have hin := (hg.inner ℝ hg).const_mul (1 / 2 : ℝ)
  convert hin using 1
  rw [real_inner_comm g' (g 0)]
  ring

/-- Helper: Gâteaux derivative of $u \mapsto \frac{1}{2} \|A(T_u - R)\|_Y^2$ for an arbitrary
continuous linear operator $A : L^2(\Omega) \toL[\mathbb{R}] Y$ is
$v \mapsto \langle A(T_u - R), A(\langle \nabla T_u, v \rangle) \rangle_Y$. -/
private theorem hasDerivAt_half_op_norm_sq {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ] Y)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u v : SobolevH1Vec Ω) :
    HasDerivAt
      (fun t : ℝ ↦ (1 / 2 : ℝ) *
        ‖A (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd (u + t • v))‖ ^ 2)
      ⟪A (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
        A (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v)⟫_ℝ 0 := by
  have hw := hasDerivAt_warpedImageL2 hΩ hT_grad hT_cont hT_bdd hgradT_cont hgradT_bdd u v
  have hres : HasDerivAt (fun t : ℝ ↦ warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd (u + t • v))
      (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v) 0 := by
    simpa [warpedResidualL2] using hw.sub_const (imageL2 hΩ hR_m hR_bdd)
  have hA : HasDerivAt
      (fun t : ℝ ↦ A (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd (u + t • v)))
      (A (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v)) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 hres
  have h0 : A (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd (u + (0 : ℝ) • v)) =
      A (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u) := by simp
  have hd := hasDerivAt_half_norm_sq hA
  rwa [h0] at hd

/-- Continuous linear directional derivative functional
$v \mapsto \langle \mathcal{R}^\#\mathcal{R}(T_u - R),
  \langle \nabla T_u, v \rangle \rangle_{L^2(\Omega)}$
of $\mathcal{D}_{RSSD}$ at $u \in H^1(\Omega; \mathbb{R}^2)$ (Eq. `\eqref{eq:GatDerD}`). -/
noncomputable def rssdDiffDual {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u : SobolevH1Vec Ω) :
    StrongDual ℝ (SobolevH1Vec Ω) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟪radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
          warpedDerivL2 Ω hgradT_cont hgradT_bdd u v⟫_ℝ
      map_add' := fun v₁ v₂ ↦ by
        have hadd : warpedDerivL2 Ω hgradT_cont hgradT_bdd u (v₁ + v₂) =
            warpedDerivL2 Ω hgradT_cont hgradT_bdd u v₁ +
              warpedDerivL2 Ω hgradT_cont hgradT_bdd u v₂ := by
          apply Lp.ext
          filter_upwards [(memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u (v₁ + v₂)).coeFn_toLp,
            Lp.coeFn_add (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v₁)
              (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v₂),
            (memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u v₁).coeFn_toLp,
            (memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u v₂).coeFn_toLp,
            ae_sobolevVecFun_add Ω v₁ v₂] with x h12 hadd' h1 h2 hv
          dsimp only [warpedDerivL2] at h12 hadd' h1 h2 ⊢
          rw [h12, hadd', Pi.add_apply, h1, h2]
          simp [warpedDerivFun, hv, inner_add_right]
        rw [hadd, inner_add_right]
      map_smul' := fun c v ↦ by
        have hsmul : warpedDerivL2 Ω hgradT_cont hgradT_bdd u (c • v) =
            c • warpedDerivL2 Ω hgradT_cont hgradT_bdd u v := by
          apply Lp.ext
          filter_upwards [(memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u (c • v)).coeFn_toLp,
            Lp.coeFn_smul c (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v),
            (memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u v).coeFn_toLp,
            ae_sobolevVecFun_smul Ω c v] with x hc hsmul' h1 hv
          dsimp only [warpedDerivL2] at hc hsmul' h1 ⊢
          rw [hc, hsmul', Pi.smul_apply, h1]
          simp [warpedDerivFun, hv, inner_smul_right]
        rw [hsmul, inner_smul_right]
        rfl }
    (‖radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ * M_gradT)
    fun v ↦ by
      have hM_nn : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
      calc |⟪radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
              warpedDerivL2 Ω hgradT_cont hgradT_bdd u v⟫_ℝ|
          ≤ ‖radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ *
              ‖warpedDerivL2 Ω hgradT_cont hgradT_bdd u v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ *
              (M_gradT * ‖sobolevH1VecValueL v‖) :=
            mul_le_mul_of_nonneg_left
              (norm_warpedDerivL2_le Ω hgradT_cont hgradT_bdd u v) (norm_nonneg _)
        _ ≤ ‖radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ *
              (M_gradT * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_sobolevH1VecValueL_le v) hM_nn) (norm_nonneg _)
        _ = ‖radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ *
              M_gradT * ‖v‖ := by ring

/-- **Lemma 2, Eq. `\eqref{eq:GatDerD}` (for $\mathcal{D}_{RSSD}$)**:
$D\mathcal{D}_{RSSD}(R, T; u)[v] =
  \langle \mathcal{R}^\#\mathcal{R}(T_u - R),
    \langle \nabla T_u, v \rangle \rangle_{L^2(\Omega)}$. -/
theorem hasGateauxDerivAt_rssdSimilarity {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u : SobolevH1Vec Ω) :
    HasGateauxDerivAt (rssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd)
      (rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u) u := by
  intro v
  have hd := hasDerivAt_half_op_norm_sq hΩ (domainRadonL hR₀ hΩ) hR_m hR_bdd hT_grad
    hT_cont hT_bdd hgradT_cont hgradT_bdd u v
  dsimp only [HasLineDerivAt, rssdSimilarity, rssdDiffDual, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_radonNormalOp_eq_inner_domainRadonL]
  exact hd

/-- Continuous linear directional derivative functional
$v \mapsto \langle (\mathcal{R}^\#\mathcal{R})^2(T_u - R),
  \langle \nabla T_u, v \rangle \rangle_{L^2(\Omega)}$
of $\mathcal{D}_{R^\#RSSD}$ at $u \in H^1(\Omega; \mathbb{R}^2)$. -/
noncomputable def rSharpRssdDiffDual {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u : SobolevH1Vec Ω) :
    StrongDual ℝ (SobolevH1Vec Ω) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟪backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
          warpedDerivL2 Ω hgradT_cont hgradT_bdd u v⟫_ℝ
      map_add' := fun v₁ v₂ ↦ by
        have hadd : warpedDerivL2 Ω hgradT_cont hgradT_bdd u (v₁ + v₂) =
            warpedDerivL2 Ω hgradT_cont hgradT_bdd u v₁ +
              warpedDerivL2 Ω hgradT_cont hgradT_bdd u v₂ := by
          apply Lp.ext
          filter_upwards [(memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u (v₁ + v₂)).coeFn_toLp,
            Lp.coeFn_add (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v₁)
              (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v₂),
            (memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u v₁).coeFn_toLp,
            (memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u v₂).coeFn_toLp,
            ae_sobolevVecFun_add Ω v₁ v₂] with x h12 hadd' h1 h2 hv
          dsimp only [warpedDerivL2] at h12 hadd' h1 h2 ⊢
          rw [h12, hadd', Pi.add_apply, h1, h2]
          simp [warpedDerivFun, hv, inner_add_right]
        rw [hadd, inner_add_right]
      map_smul' := fun c v ↦ by
        have hsmul : warpedDerivL2 Ω hgradT_cont hgradT_bdd u (c • v) =
            c • warpedDerivL2 Ω hgradT_cont hgradT_bdd u v := by
          apply Lp.ext
          filter_upwards [(memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u (c • v)).coeFn_toLp,
            Lp.coeFn_smul c (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v),
            (memLp_warpedDerivFun Ω hgradT_cont hgradT_bdd u v).coeFn_toLp,
            ae_sobolevVecFun_smul Ω c v] with x hc hsmul' h1 hv
          dsimp only [warpedDerivL2] at hc hsmul' h1 ⊢
          rw [hc, hsmul', Pi.smul_apply, h1]
          simp [warpedDerivFun, hv, inner_smul_right]
        rw [hsmul, inner_smul_right]
        rfl }
    (‖backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ * M_gradT)
    fun v ↦ by
      have hM_nn : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
      calc |⟪backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
              warpedDerivL2 Ω hgradT_cont hgradT_bdd u v⟫_ℝ|
          ≤ ‖backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ *
              ‖warpedDerivL2 Ω hgradT_cont hgradT_bdd u v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ *
              (M_gradT * ‖sobolevH1VecValueL v‖) :=
            mul_le_mul_of_nonneg_left
              (norm_warpedDerivL2_le Ω hgradT_cont hgradT_bdd u v) (norm_nonneg _)
        _ ≤ ‖backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ *
              (M_gradT * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_sobolevH1VecValueL_le v) hM_nn) (norm_nonneg _)
        _ = ‖backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u)‖ *
              M_gradT * ‖v‖ := by ring

/-- **Lemma 2 (for $\mathcal{D}_{R^\#RSSD}$)**:
$D\mathcal{D}_{R^\#RSSD}(R, T; u)[v] =
  \langle (\mathcal{R}^\#\mathcal{R})^2(T_u - R),
    \langle \nabla T_u, v \rangle \rangle_{L^2(\Omega)}$. -/
theorem hasGateauxDerivAt_rSharpRssdSimilarity {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u : SobolevH1Vec Ω) :
    HasGateauxDerivAt (rSharpRssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd)
      (rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u) u := by
  intro v
  have hd := hasDerivAt_half_op_norm_sq hΩ (radonNormalOp hR₀ hΩ) hR_m hR_bdd hT_grad
    hT_cont hT_bdd hgradT_cont hgradT_bdd u v
  dsimp only [HasLineDerivAt, rSharpRssdSimilarity, rSharpRssdDiffDual,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_backprojNormalOp_eq_inner_radonNormalOp]
  exact hd

/-- Nonlinear forcing functional $F_z \in H'$ for $\hat{\mathcal{J}}_{RSSD}$
(Eqs. `\eqref{eq:F}` & `\eqref{eq:fu1}`):
$F_z(v) = -\langle \mathcal{R}^\#[\mathcal{R}(T_z - R)] \nabla T_z, v \rangle_{L^2(\Omega)}$. -/
noncomputable def rssdForcingOnH {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (z : displacementSubspace Ω) :
    StrongDual ℝ (displacementSubspace Ω) :=
  -(rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd z.1).comp
    (displacementSubspace Ω).subtypeL

/-- Nonlinear forcing functional $F_z \in H'$ for $\hat{\mathcal{J}}_{R^\#RSSD}$
(Eqs. `\eqref{eq:F}` & `\eqref{eq:fu2}`):
$F_z(v) = -\langle (\mathcal{R}^\#\mathcal{R})^2(T_z - R) \nabla T_z, v \rangle_{L^2(\Omega)}$. -/
noncomputable def rSharpRssdForcingOnH {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (z : displacementSubspace Ω) :
    StrongDual ℝ (displacementSubspace Ω) :=
  -(rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd z.1).comp
    (displacementSubspace Ω).subtypeL

/-- Evaluation of `rSharpRssdForcingOnH`. -/
theorem rSharpRssdForcingOnH_apply {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (z v : displacementSubspace Ω) :
    rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd z v =
      -(rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd z.1 v.1) :=
  rfl

/-- Abstract Hilbert-space equivalence between $a(u, v) - \hat\alpha F_u(v) = 0$ for all $v \in H$
and $u$ being a fixed point of `barnafiOperator ha αhat F`. -/
private theorem bilin_sub_forcing_eq_zero_iff_isFixedPt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a) (αhat : ℝ)
    (F : H → StrongDual ℝ H) (u : H) :
    (∀ v : H, a u v + αhat * (-(F u v)) = 0) ↔
      Function.IsFixedPt (barnafiOperator ha αhat F) u := by
  constructor
  · intro hel
    refine (eq_barnafiOperator ha αhat F fun v ↦ ?_).symm
    have hv := hel v
    linarith
  · intro hfp v
    have hv := apply_barnafiOperator_eq ha αhat F u v
    rw [hfp.eq] at hv
    linarith

/-- **Lemma 2 (Euler--Lagrange / fixed-point equivalence for $\hat{\mathcal{J}}_{RSSD}$,
Eq. `\eqref{eq:WeakDIRProblem}`)**:
a displacement $u \in H$ satisfies the Euler--Lagrange equation
$a(u, v) - \hat\alpha F_u(v) = 0$ for all $v \in H$ if and only if $u$ is a fixed point of
`barnafiOperator ha αhat (rssdForcingOnH ...)`. -/
theorem eulerLagrange_rssd_iff_isFixedPt {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam)) (αhat : ℝ)
    (u : displacementSubspace Ω) :
    (∀ v : displacementSubspace Ω,
      elasticBilin μ lam u.1 v.1 +
        αhat * rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1 v.1 = 0) ↔
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd)) u := by
  have hiff := bilin_sub_forcing_eq_zero_iff_isFixedPt ha αhat
    (rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd) u
  have hlhs : (∀ v : displacementSubspace Ω,
      elasticBilinOnH Ω μ lam u v +
        αhat * -(rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u v) =
          0) ↔
      (∀ v : displacementSubspace Ω,
        elasticBilin μ lam u.1 v.1 +
          αhat * rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1 v.1 =
            0) :=
    forall_congr' fun v ↦ by
      change elasticBilin μ lam u.1 v.1 +
          αhat * -(-rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1 v.1) =
            0 ↔ _
      rw [neg_neg]
  refine ⟨fun hel ↦ hiff.mp (hlhs.mpr hel), fun hfp ↦ hlhs.mp (hiff.mpr hfp)⟩

/-- **Lemma 2 (Euler--Lagrange / fixed-point equivalence for $\hat{\mathcal{J}}_{R^\#RSSD}$)**:
a displacement $u \in H$ satisfies $a(u, v) - \hat\alpha F_u(v) = 0$ for all $v \in H$ if and
only if $u$ is a fixed point of `barnafiOperator ha αhat (rSharpRssdForcingOnH ...)`. -/
theorem eulerLagrange_rSharpRssd_iff_isFixedPt {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam)) (αhat : ℝ)
    (u : displacementSubspace Ω) :
    (∀ v : displacementSubspace Ω,
      elasticBilin μ lam u.1 v.1 +
        αhat * rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1 v.1 =
          0) ↔
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd)) u := by
  have hiff := bilin_sub_forcing_eq_zero_iff_isFixedPt ha αhat
    (rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd) u
  have hlhs : (∀ v : displacementSubspace Ω,
      elasticBilinOnH Ω μ lam u v +
        αhat * -(rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd
          hgradT_cont hgradT_bdd u v) = 0) ↔
      (∀ v : displacementSubspace Ω,
        elasticBilin μ lam u.1 v.1 +
          αhat * rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd
            hgradT_cont hgradT_bdd u.1 v.1 = 0) :=
    forall_congr' fun v ↦ by
      change elasticBilin μ lam u.1 v.1 +
          αhat * -(-rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd
            hgradT_cont hgradT_bdd u.1 v.1) = 0 ↔ _
      rw [neg_neg]
  refine ⟨fun hel ↦ hiff.mp (hlhs.mpr hel), fun hfp ↦ hlhs.mp (hiff.mpr hfp)⟩

end Lemma2Gateaux

/-! ### 5. Lemma 3: Verification of **H1** & **H2** and Fixed-Point Existence & Uniqueness -/

section Lemma3FixedPoints

/-- **Lemma 3, Hypothesis H2 (for $RSSD$, Eq. `\eqref{eq:FuLC}`)**:
uniform bound $\|F_u\|_{H'} \le M_F$ for all $u \in H$. -/
theorem norm_rssdForcingOnH_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u : displacementSubspace Ω) :
    ‖rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u‖ ≤
      (4 * Real.pi * R₀) *
        (‖warpedImageL2 hΩ hT_cont hT_bdd u.1‖ + ‖imageL2 hΩ hR_m hR_bdd‖) * M_gradT := by
  have hM_nn : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [rssdForcingOnH, neg_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, norm_neg, Real.norm_eq_abs]
  have h1 := (rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1).le_opNorm
    v.1
  have hres_le : ‖warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u.1‖ ≤
      ‖warpedImageL2 hΩ hT_cont hT_bdd u.1‖ + ‖imageL2 hΩ hR_m hR_bdd‖ :=
    norm_sub_le _ _
  have hop_le : ‖radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u.1)‖ ≤
      (4 * Real.pi * R₀) *
        (‖warpedImageL2 hΩ hT_cont hT_bdd u.1‖ + ‖imageL2 hΩ hR_m hR_bdd‖) :=
    ((radonNormalOp hR₀ hΩ).le_opNorm _).trans
      (mul_le_mul (norm_radonNormalOp_le hR₀ hΩ) hres_le (norm_nonneg _) (by positivity))
  calc |rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1 v.1|
      ≤ ‖rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1‖ * ‖v‖ := h1
    _ ≤ (‖radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u.1)‖ * M_gradT) *
          ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg v)
    _ ≤ ((4 * Real.pi * R₀) *
          (‖warpedImageL2 hΩ hT_cont hT_bdd u.1‖ + ‖imageL2 hΩ hR_m hR_bdd‖) * M_gradT) *
          ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hop_le hM_nn) (norm_nonneg v)

/-- Uniform $L^2(\Omega)$ bound on `warpedImageL2` when $|T(y)| \le M_T$ ($0 \le M_T$). -/
theorem norm_warpedImageL2_le {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {T : EuclideanSpace ℝ (Fin 2) → ℝ} (hT_cont : Continuous T)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T) (u : SobolevH1Vec Ω) :
    ‖warpedImageL2 hΩ hT_cont hT_bdd u‖ ≤
      M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hΩ).trans_lt measure_ball_lt_top⟩
  have h1 : eLpNorm (warpedImageL2 hΩ hT_cont hT_bdd u) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
      eLpNorm (warpedImage T (sobolevVecFun Ω u)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    eLpNorm_congr_ae (memLp_warpedImage hΩ hT_cont hT_bdd u).coeFn_toLp
  have h2 := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞))
    (memLp_warpedImage hΩ hT_cont hT_bdd u).aestronglyMeasurable
    (C := M_T) (Filter.Eventually.of_forall fun _ ↦ by
      simpa [warpedImage, Real.norm_eq_abs] using hT_bdd _)
  rw [Lp.norm_def, h1]
  have htoR := ENNReal.toReal_mono (by
    rw [Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        ((measure_mono hΩ).trans_lt measure_ball_lt_top).ne)
      ENNReal.ofReal_ne_top) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_T, Measure.restrict_apply_univ,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, ← one_div, mul_comm] at htoR
  exact htoR

end Lemma3FixedPoints

end Papers.arxiv_2409_00037
