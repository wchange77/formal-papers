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

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.KornInequalityProof
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import TauCeti.Analysis.Convex.SchauderFixedPoint
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Linear Elastic Energy Regularizer, Korn Coercivity, and Barnafi Fixed-Point Theorem

This module formalizes the isotropic Linear Elastic Energy (LEE) regularizer $\mathcal{S}(u)$,
the associated symmetric bilinear elasticity form $a(u, v) = \int_\Omega \mathbb{C}\varepsilon(u):
\varepsilon(v)\,dx$, the rigid-motion orthogonal Hilbert space $H = (\ker \varepsilon)^\perp$,
Korn's coercivity inequality on $H$, and Theorem 1 (Barnafi et al., 2018) establishing existence
and uniqueness of fixed points of the weak DIR operator $\mathcal{T} : H \to H$ via Lax--Milgram
and Schauder's fixed-point theorem.

## Main declarations

* `Papers.arxiv_2409_00037.elasticBilin`, `Papers.arxiv_2409_00037.leeRegularizer`:
  the isotropic Hooke--Lamé bilinear form $a(u, v)$ and LEE regularizer $\mathcal{S}(u) =
  \frac{1}{2} a(u, u)$ on `TauCeti.PDE.SobolevH1Vec Ω`.
* `Papers.arxiv_2409_00037.hasGateauxDerivAt_elasticBilin_diag`,
  `Papers.arxiv_2409_00037.hasGateauxDerivAt_leeRegularizer`,
  `Papers.arxiv_2409_00037.hasLineDerivAt_gateauxDeriv_leeRegularizer`: first and second
  directional Gâteaux derivatives of $a(u, u)$ and $\mathcal{S}(u)$.
* `Papers.arxiv_2409_00037.rigidMotionSubmodule`,
  `Papers.arxiv_2409_00037.displacementSubspace`: the closed kernel of the symmetric strain
  $\ker \varepsilon$ and its orthogonal complement $H = (\ker \varepsilon)^\perp$ (Definition 1).
* `Papers.arxiv_2409_00037.korn_coercive_on_displacementSubspace`,
  `Papers.arxiv_2409_00037.isCoercive_elasticBilinOnH`: Korn's inequality and coercivity of the
  Hooke--Lamé bilinear form on $H$ for bounded Lipschitz domains $\Omega \subset \mathbb{R}^2$.
* `Papers.arxiv_2409_00037.barnafiOperator`,
  `Papers.arxiv_2409_00037.barnafi_fixedPoint_existence`,
  `Papers.arxiv_2409_00037.barnafi_fixedPoint_uniqueness`: Theorem 1 (Barnafi et al., 2018)
  via Lax--Milgram (`IsCoercive.solutionOfFunctional`) and Schauder's fixed-point theorem
  (`TauCeti.schauderFixedPoint_closedConvex_continuousOn`).

## Source correspondence

From `arXiv:2409.00037v1` (`Article.tex`, Sections 2 & 4):
* Eqs. (4) & (5): `elasticBilin`, `leeRegularizer`,
  `elasticBilin_strain_coercive`, `leeRegularizer_nonneg`.
* Definition 1: `rigidMotionSubmodule`, `displacementSubspace`.
* Theorem 1 (Eqs. (11)--(12), **H1**, **H2**):
  `barnafiOperator`, `barnafi_fixedPoint_existence`, `barnafi_fixedPoint_uniqueness`.

## Formalization notes

* **Theorem 1 (`barnafi_fixedPoint_existence`)**: `Article.tex` Theorem 1 summarizes Barnafi et
  al. (2018) with only **H1** (Lipschitz continuity of $F_z$ in $H'$), **H2** (uniform boundedness
  of $F_z$ in $H'$), and a continuous non-negative bilinear form $a$, omitting explicit statements
  of coercivity of $a$ on $H$, positivity of $\hat\alpha$, and relative compactness of $F$ on the
  invariant ball (each of which is required for Lax--Milgram and Schauder's fixed-point theorem in
  an infinite-dimensional Hilbert space). `barnafi_fixedPoint_existence` supplies these hypotheses
  explicitly via `ha : IsCoercive a`, `hcoer : ∀ u : H, K * ‖u‖ ^ 2 ≤ a u u` (with `0 < K`),
  `hα : 0 < αhat`, and `hcomp : IsCompact (closure (F '' Metric.closedBall 0 (αhat * M_F / K)))`,
  and generalizes $a$ to an arbitrary coercive bilinear form on a real Hilbert space $H$. All
  supplied hypotheses are discharged in `Papers.arxiv_2409_00037.FixedPoints` (Lemma 3) for the
  paper's $RSSD$ and $R^\#RSSD$ operators via Korn coercivity and Rellich--Kondrachov compactness.
-/

@[expose] public section

namespace Papers.arxiv_2409_00037

open Bornology Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Abstract Symmetric Bilinear Calculus Helpers -/

section SymmetricBilinearCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quadratic expansion for an arbitrary continuous symmetric bilinear form $B$. -/
private theorem symmetric_bilin_add (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u) (u v : E) :
    B (u + v) (u + v) = B u u + 2 * B u v + B v v := by
  have h1 : B (u + v) (u + v) = B u u + B v u + (B u v + B v v) := by
    simp only [map_add, add_apply]
  rw [h1, hB v u]
  ring

/-- First Gâteaux derivative of the diagonal quadratic form $u \mapsto B(u, u)$ of a symmetric
continuous bilinear form $B$ is $v \mapsto 2 B(u, v)$. -/
private theorem hasGateauxDerivAt_symmetric_bilin_diag (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u) (u : E) :
    HasGateauxDerivAt (fun w : E ↦ B w w) ((2 : ℝ) • B u) u := by
  intro v
  change HasDerivAt (fun t : ℝ ↦ B (u + t • v) (u + t • v)) (((2 : ℝ) • B u) v) 0
  have hpoly : (fun t : ℝ ↦ B (u + t • v) (u + t • v)) =
      fun t : ℝ ↦ B u u + (2 * B u v) * t + B v v * t ^ 2 := by
    ext t
    simp only [symmetric_bilin_add B hB, map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hpoly]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (2 * B u v) * t) (2 * B u v) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * B u v)
  have hd2 : HasDerivAt (fun t : ℝ ↦ B v v * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (B v v)
  have hd := (hd1.const_add (B u u)).add hd2
  convert hd using 1
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Second directional derivative of $u \mapsto B(u, u)$:
$\frac{d}{d\mu}\big|_{\mu=0} (2 B(u + \mu w, v)) = 2 B(w, v)$. -/
private theorem hasLineDerivAt_gateauxDeriv_symmetric_bilin_diag (B : E →L[ℝ] E →L[ℝ] ℝ)
    (u v w : E) :
    HasLineDerivAt ℝ (fun z : E ↦ ((2 : ℝ) • B z) v) (2 * B w v) u w := by
  change HasDerivAt (fun t : ℝ ↦ ((2 : ℝ) • B (u + t • w)) v) (2 * B w v) 0
  have hlin : (fun t : ℝ ↦ ((2 : ℝ) • B (u + t • w)) v) =
      fun t : ℝ ↦ 2 * B u v + (2 * B w v) * t := by
    ext t
    simp only [smul_apply, map_add, add_apply, map_smul, smul_eq_mul]
    ring
  rw [hlin]
  have hd : HasDerivAt (fun t : ℝ ↦ (2 * B w v) * t) (2 * B w v) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * B w v)
  exact hd.const_add (2 * B u v)

end SymmetricBilinearCalculus

/-! ### 2. Isotropic Linear Elastic Energy (LEE) Regularizer and Derivatives -/

section LinearElasticity

variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}

/-- The continuous symmetric Hooke--Lamé linear elasticity bilinear form
$a(u, v) = \int_\Omega \mathbb{C}\varepsilon(u):\varepsilon(v)\,dx =
2\mu \langle \varepsilon(u), \varepsilon(v) \rangle_{L^2} +
\lambda \langle \mathrm{div} u, \mathrm{div} v \rangle_{L^2}$
from Eqs. `\eqref{eq:ElasticityTensor}` and `\eqref{eq:regularizator}`. -/
noncomputable def elasticBilin (μ lam : ℝ) :
    SobolevH1Vec Ω →L[ℝ] SobolevH1Vec Ω →L[ℝ] ℝ :=
  isotropicElasticBilin μ lam

/-- The Linear Elastic Energy (LEE) regularizer
$\mathcal{S}(u) = \frac{1}{2} \int_\Omega \mathbb{C}\varepsilon(u):\varepsilon(u)\,dx$
from Eq. `\eqref{eq:LE}`. -/
noncomputable def leeRegularizer (μ lam : ℝ) (u : SobolevH1Vec Ω) : ℝ :=
  (1 / 2 : ℝ) * elasticBilin μ lam u u

/-- Unfolding of `leeRegularizer`. -/
theorem leeRegularizer_def (μ lam : ℝ) (u : SobolevH1Vec Ω) :
    leeRegularizer μ lam u = (1 / 2 : ℝ) * elasticBilin μ lam u u :=
  rfl

/-- Unfolding of `elasticBilin`. -/
theorem elasticBilin_apply (μ lam : ℝ) (u v : SobolevH1Vec Ω) :
    elasticBilin μ lam u v =
      2 * μ * ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ +
        lam * ⟪sobolevDivL u, sobolevDivL v⟫_ℝ :=
  isotropicElasticBilin_apply μ lam u v

/-- Symmetry of `elasticBilin`. -/
theorem elasticBilin_symm (μ lam : ℝ) (u v : SobolevH1Vec Ω) :
    elasticBilin μ lam u v = elasticBilin μ lam v u :=
  isotropicElasticBilin_symm μ lam u v

/-- Relation $\mathcal{S}(u) = \frac{1}{2} a(u, u)$. -/
theorem leeRegularizer_eq_half_elasticBilin (μ lam : ℝ) (u : SobolevH1Vec Ω) :
    leeRegularizer μ lam u = (1 / 2 : ℝ) * elasticBilin μ lam u u :=
  rfl

/-- Bilinear quadratic expansion $a(u + v, u + v) = a(u, u) + 2 a(u, v) + a(v, v)$. -/
theorem elasticBilin_add (μ lam : ℝ) (u v : SobolevH1Vec Ω) :
    elasticBilin μ lam (u + v) (u + v) =
      elasticBilin μ lam u u + 2 * elasticBilin μ lam u v + elasticBilin μ lam v v :=
  symmetric_bilin_add (elasticBilin μ lam) (elasticBilin_symm μ lam) u v

/-- Quadratic expansion $\mathcal{S}(u + v) = \mathcal{S}(u) + a(u, v) + \mathcal{S}(v)$. -/
theorem leeRegularizer_add (μ lam : ℝ) (u v : SobolevH1Vec Ω) :
    leeRegularizer μ lam (u + v) =
      leeRegularizer μ lam u + elasticBilin μ lam u v + leeRegularizer μ lam v := by
  simp only [leeRegularizer, elasticBilin_add]
  ring

/-- Thermodynamic strain coercivity of `elasticBilin` in 2D
($\mu > 0$ and $2\mu + 2\lambda > 0$). -/
theorem elasticBilin_strain_coercive {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + 2 * lam) :
    0 < min (2 * μ) (2 * μ + 2 * lam) ∧
      ∀ u : SobolevH1Vec Ω,
        min (2 * μ) (2 * μ + 2 * lam) * ‖sobolevSymmStrainL u‖ ^ 2 ≤
          elasticBilin μ lam u u := by
  have h0 := isotropicElasticBilin_strain_coercive (Ω := Ω) hμ (by simpa using hbulk)
  simpa [elasticBilin] using h0

/-- Nonnegativity of `leeRegularizer` when $\mu > 0$ and $2\mu + 2\lambda > 0$. -/
theorem leeRegularizer_nonneg {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + 2 * lam)
    (u : SobolevH1Vec Ω) :
    0 ≤ leeRegularizer μ lam u := by
  obtain ⟨hc_pos, hle⟩ := elasticBilin_strain_coercive (Ω := Ω) hμ hbulk
  rw [leeRegularizer_eq_half_elasticBilin]
  have h1 : 0 ≤ elasticBilin μ lam u u :=
    (mul_nonneg hc_pos.le (sq_nonneg _)).trans (hle u)
  linarith

/-- Continuity of `leeRegularizer`. -/
theorem continuous_leeRegularizer (μ lam : ℝ) :
    Continuous (leeRegularizer (Ω := Ω) μ lam) :=
  continuous_const.mul ((elasticBilin μ lam).isBoundedBilinearMap.continuous.comp
    (continuous_id.prodMk continuous_id))

/-- First Gâteaux derivative of $u \mapsto a(u, u)$ at $u$ is $v \mapsto 2 a(u, v)$. -/
theorem hasGateauxDerivAt_elasticBilin_diag (μ lam : ℝ) (u : SobolevH1Vec Ω) :
    HasGateauxDerivAt (fun w : SobolevH1Vec Ω ↦ elasticBilin μ lam w w)
      ((2 : ℝ) • elasticBilin μ lam u) u :=
  hasGateauxDerivAt_symmetric_bilin_diag (elasticBilin μ lam) (elasticBilin_symm μ lam) u

/-- First Gâteaux derivative of the LEE regularizer $\mathcal{S}(u) = \frac{1}{2} a(u, u)$ at $u$
is $v \mapsto a(u, v)$. -/
theorem hasGateauxDerivAt_leeRegularizer (μ lam : ℝ) (u : SobolevH1Vec Ω) :
    HasGateauxDerivAt (leeRegularizer (Ω := Ω) μ lam) (elasticBilin μ lam u) u := by
  intro v
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * elasticBilin μ lam (u + t • v) (u + t • v))
      ((1 / 2 : ℝ) * (((2 : ℝ) • elasticBilin μ lam u) v)) 0 :=
    (hasGateauxDerivAt_elasticBilin_diag μ lam u v).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (((2 : ℝ) • elasticBilin μ lam u) v) = elasticBilin μ lam u v := by
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [hval] at h1
  exact h1

/-- Second directional derivative of $u \mapsto a(u, u)$:
$\frac{d}{d\mu}\big|_{\mu=0} D a(u + \mu w, u + \mu w)[v] = 2 a(w, v)$. -/
theorem hasLineDerivAt_gateauxDeriv_elasticBilin_diag (μ lam : ℝ)
    (u v w : SobolevH1Vec Ω) :
    HasLineDerivAt ℝ (fun z : SobolevH1Vec Ω ↦ ((2 : ℝ) • elasticBilin μ lam z) v)
      (2 * elasticBilin μ lam w v) u w :=
  hasLineDerivAt_gateauxDeriv_symmetric_bilin_diag (elasticBilin μ lam) u v w

/-- Second directional derivative of $\mathcal{S}$:
$D^2 \mathcal{S}(u)[v, w] = a(w, v) = a(v, w)$. -/
theorem hasLineDerivAt_gateauxDeriv_leeRegularizer (μ lam : ℝ)
    (u v w : SobolevH1Vec Ω) :
    HasLineDerivAt ℝ (fun z : SobolevH1Vec Ω ↦ elasticBilin μ lam z v)
      (elasticBilin μ lam w v) u w := by
  have h1 : HasDerivAt
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (((2 : ℝ) • elasticBilin μ lam (u + t • w)) v))
      ((1 / 2 : ℝ) * (2 * elasticBilin μ lam w v)) 0 :=
    (hasLineDerivAt_gateauxDeriv_elasticBilin_diag μ lam u v w).const_mul (1 / 2 : ℝ)
  have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * (((2 : ℝ) • elasticBilin μ lam (u + t • w)) v)) =
      fun t : ℝ ↦ elasticBilin μ lam (u + t • w) v := by
    ext t
    simp only [smul_apply, smul_eq_mul]
    ring
  have hval : (1 / 2 : ℝ) * (2 * elasticBilin μ lam w v) = elasticBilin μ lam w v := by ring
  rw [hfun, hval] at h1
  exact h1

end LinearElasticity

/-! ### 3. Rigid-Motion Orthogonal Space $H = (\ker \varepsilon)^\perp$ and Korn Coercivity -/

section KornSubspace

variable (Ω : Opens (EuclideanSpace ℝ (Fin 2)))

/-- The kernel $\ker \varepsilon = \{u \in H^1(\Omega; \mathbb{R}^2) : \varepsilon(u) = 0\}$
of infinitesimal rigid motions in $H^1(\Omega; \mathbb{R}^2)$. -/
noncomputable def rigidMotionSubmodule : Submodule ℝ (SobolevH1Vec Ω) :=
  LinearMap.ker (sobolevSymmStrainL (Ω := Ω)).toLinearMap

/-- `rigidMotionSubmodule Ω` is closed in $H^1(\Omega; \mathbb{R}^2)$. -/
theorem isClosed_rigidMotionSubmodule :
    IsClosed (rigidMotionSubmodule Ω : Set (SobolevH1Vec Ω)) :=
  isClosed_singleton.preimage (sobolevSymmStrainL (Ω := Ω)).continuous

/-- The rigid-motion orthogonal Hilbert space
$H = \{u \in H^1(\Omega) : \varepsilon(u) = 0\}^\perp$ from Definition 1. -/
noncomputable def displacementSubspace : Submodule ℝ (SobolevH1Vec Ω) :=
  (rigidMotionSubmodule Ω)ᗮ

/-- `displacementSubspace Ω` is closed in $H^1(\Omega; \mathbb{R}^2)$. -/
theorem isClosed_displacementSubspace :
    IsClosed (displacementSubspace Ω : Set (SobolevH1Vec Ω)) :=
  Submodule.isClosed_orthogonal _

/-- `displacementSubspace Ω` is a complete Hilbert space. -/
instance completeSpace_displacementSubspace : CompleteSpace (displacementSubspace Ω) :=
  (isClosed_displacementSubspace Ω).completeSpace_coe

/-- Membership characterization for $H = (\ker \varepsilon)^\perp$. -/
theorem mem_displacementSubspace_iff (u : SobolevH1Vec Ω) :
    u ∈ displacementSubspace Ω ↔
      ∀ w : SobolevH1Vec Ω, sobolevSymmStrainL w = 0 → ⟪w, u⟫_ℝ = 0 := by
  rw [displacementSubspace, Submodule.mem_orthogonal]
  constructor
  · intro h w hw
    exact h w hw
  · intro h w hw
    exact h w hw

/-- Helper: extracting a convergent subsequence in $L^2(\Omega; \mathbb{R}^2)$ from a bounded
sequence in $H^1(\Omega; \mathbb{R}^2)$ via higher-order Rellich--Kondrachov compactness. -/
private theorem exists_cauchy_value_subseq_of_bounded {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {L : ℝ≥0}
    (hLD : ((euclideanSplitEquiv (d := 2) (by decide)).toAffineIsometryEquiv ''
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {v : ℕ → SobolevH1Vec Ω} (hv_bdd : ∀ n, ‖v n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun k ↦ sobolevH1VecValueL (v (φ k))) := by
  let cast01 : SobolevH1Vec Ω →L[ℝ] SobolevHkVec Ω 0 :=
    sobolevHkVecCastLEL (Ω := Ω) (k := 0) (m := 1) zero_le_one
  have hcomp : IsCompactOperator cast01 :=
    isCompactOperator_sobolevHkVecCastLEL_of_isLipschitzDomainWith
      (euclideanSplitEquiv (d := 2) (by decide)).toAffineIsometryEquiv hLD hb zero_lt_one
  have hK : IsCompact (closure (cast01 '' Metric.closedBall 0 1)) :=
    hcomp.isCompact_closure_image_of_bounded Metric.isBounded_closedBall
  obtain ⟨y, _, φ, hφ, hlim⟩ := hK.tendsto_subseq
    (x := fun n ↦ cast01 (v n))
    (fun n ↦ subset_closure (mem_image_of_mem _
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hv_bdd n)))
  refine ⟨φ, hφ, ?_⟩
  have hval_eq : ∀ u : SobolevH1Vec Ω, ‖sobolevH1VecValueL u‖ = ‖cast01 u‖ := by
    intro u
    let u' : SobolevHkVec Ω 1 := u
    have hcomp : ∀ i : Fin 2,
        (sobolevHkVecCastLEL (Ω := Ω) (k := 0) (m := 1) zero_le_one u').ofLp i =
          (sobolevH1VecValueL u').ofLp i := fun i ↦ by
      rw [sobolevHkVecCastLEL_apply, sobolevH1VecValueL_apply,
        wkpCastLEL_succ (le_refl 0), wkpCastLEL_refl, ContinuousLinearMap.id_comp,
        Wkp.lowerOrderL_apply]
      exact Wkp.lowerOrder_zero (u'.ofLp i)
    change ‖sobolevH1VecValueL u'‖ =
      ‖sobolevHkVecCastLEL (Ω := Ω) (k := 0) (m := 1) zero_le_one u'‖
    refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg _)) (le_of_sq_le_sq ?_ (norm_nonneg _))
    · rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ ↦ by rw [hcomp i]
    · rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ ↦ by rw [hcomp i]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub, hval_eq]
  have hd := hN m hm k hk
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm, ← map_sub] at hd
  exact hd

/-- Helper: pure real-algebra deduction for the Cauchy step in Korn's inequality on $H$. -/
private lemma korn_cauchy_real_step {C₂ ε v_norm s_norm d_norm : ℝ}
    (hC₂ : 0 < C₂) (hε : 0 < ε) (hd_nn : 0 ≤ d_norm)
    (hv : v_norm < C₂ * (ε / 2) ^ 2 / 2)
    (hs : s_norm < C₂ * (ε / 2) ^ 2 / 2)
    (hk : C₂ * d_norm ^ 2 ≤ s_norm + v_norm) :
    d_norm < ε / 2 := by
  have hsq : d_norm ^ 2 < (ε / 2) ^ 2 := by nlinarith
  nlinarith

/-- Helper: Cauchy property of a subsequence in $H^1(\Omega; \mathbb{R}^2)$ whose symmetric
strains vanish at rate $1/(n+1)$ and whose $L^2$ values are Cauchy. -/
private lemma korn_cauchy_subseq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hkorn2 : ∀ u : SobolevH1Vec Ω,
      C₂ * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2)
    {v : ℕ → SobolevH1Vec Ω}
    (hv_strain : ∀ n : ℕ, ‖sobolevSymmStrainL (v n)‖ ^ 2 < 1 / ((n : ℝ) + 1))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hval_cauchy : CauchySeq (fun k ↦ sobolevH1VecValueL (v (φ k)))) :
    CauchySeq (v ∘ φ) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hδ : 0 < C₂ * (ε / 2) ^ 2 := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hval_cauchy (Real.sqrt (C₂ * (ε / 2) ^ 2 / 2))
    (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (8 / (C₂ * (ε / 2) ^ 2))
  refine ⟨max N₁ N₂, fun m hm k hk ↦ ?_⟩
  have hm1 := le_of_max_le_left hm
  have hk1 := le_of_max_le_left hk
  have hm2 := le_of_max_le_right hm
  have hk2 := le_of_max_le_right hk
  have hval_lt : ‖sobolevH1VecValueL (v (φ m) - v (φ k))‖ ^ 2 < C₂ * (ε / 2) ^ 2 / 2 := by
    have hd := hN₁ m hm1 k hk1
    rw [dist_eq_norm, ← map_sub] at hd
    refine lt_of_lt_of_eq ?_
      (Real.mul_self_sqrt (div_nonneg (mul_nonneg hC₂_pos.le (sq_nonneg _)) zero_le_two))
    rw [sq]
    exact mul_self_lt_mul_self (norm_nonneg _) hd
  have hstr_m : ‖sobolevSymmStrainL (v (φ m))‖ ^ 2 < C₂ * (ε / 2) ^ 2 / 8 := by
    refine (hv_strain (φ m)).trans ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hm_le : (N₂ : ℝ) ≤ (φ m : ℝ) := Nat.cast_le.mpr (hm2.trans (hφ.id_le m))
    have hN2' : 8 < (N₂ : ℝ) * (C₂ * (ε / 2) ^ 2) := (div_lt_iff₀ hδ).mp hN₂
    calc 1 * 8 = 8 := one_mul 8
      _ < (N₂ : ℝ) * (C₂ * (ε / 2) ^ 2) := hN2'
      _ ≤ (φ m : ℝ) * (C₂ * (ε / 2) ^ 2) := by gcongr
      _ < ((φ m : ℝ) + 1) * (C₂ * (ε / 2) ^ 2) := by
          gcongr
          linarith
      _ = C₂ * (ε / 2) ^ 2 * ((φ m : ℝ) + 1) := mul_comm _ _
  have hstr_k : ‖sobolevSymmStrainL (v (φ k))‖ ^ 2 < C₂ * (ε / 2) ^ 2 / 8 := by
    refine (hv_strain (φ k)).trans ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hk_le : (N₂ : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk2.trans (hφ.id_le k))
    have hN2' : 8 < (N₂ : ℝ) * (C₂ * (ε / 2) ^ 2) := (div_lt_iff₀ hδ).mp hN₂
    calc 1 * 8 = 8 := one_mul 8
      _ < (N₂ : ℝ) * (C₂ * (ε / 2) ^ 2) := hN2'
      _ ≤ (φ k : ℝ) * (C₂ * (ε / 2) ^ 2) := by gcongr
      _ < ((φ k : ℝ) + 1) * (C₂ * (ε / 2) ^ 2) := by
          gcongr
          linarith
      _ = C₂ * (ε / 2) ^ 2 * ((φ k : ℝ) + 1) := mul_comm _ _
  have hstr_lt : ‖sobolevSymmStrainL (v (φ m) - v (φ k))‖ ^ 2 < C₂ * (ε / 2) ^ 2 / 2 := by
    rw [map_sub]
    have htri : ‖sobolevSymmStrainL (v (φ m)) - sobolevSymmStrainL (v (φ k))‖ ≤
        ‖sobolevSymmStrainL (v (φ m))‖ + ‖sobolevSymmStrainL (v (φ k))‖ := norm_sub_le _ _
    calc ‖sobolevSymmStrainL (v (φ m)) - sobolevSymmStrainL (v (φ k))‖ ^ 2
        ≤ (‖sobolevSymmStrainL (v (φ m))‖ + ‖sobolevSymmStrainL (v (φ k))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * (‖sobolevSymmStrainL (v (φ m))‖ ^ 2 + ‖sobolevSymmStrainL (v (φ k))‖ ^ 2) := by
          nlinarith [sq_nonneg (‖sobolevSymmStrainL (v (φ m))‖ - ‖sobolevSymmStrainL (v (φ k))‖)]
      _ < C₂ * (ε / 2) ^ 2 / 2 := by linarith
  have hnorm_lt := korn_cauchy_real_step hC₂_pos hε (norm_nonneg (v (φ m) - v (φ k)))
    hval_lt hstr_lt (hkorn2 (v (φ m) - v (φ k)))
  rw [dist_eq_norm]
  exact hnorm_lt.trans (by linarith)

/-- Helper: if $v_{\varphi(k)} \to w$ in $H^1(\Omega; \mathbb{R}^2)$ and
$\|\varepsilon(v_n)\|_{L^2}^2 < 1/(n+1)$, then $\varepsilon(w) = 0$. -/
private lemma strain_eq_zero_of_tendsto_of_vanish {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {v : ℕ → SobolevH1Vec Ω}
    (hv_strain : ∀ n : ℕ, ‖sobolevSymmStrainL (v n)‖ ^ 2 < 1 / ((n : ℝ) + 1))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : SobolevH1Vec Ω} (hw : Tendsto (v ∘ φ) atTop (𝓝 w)) :
    sobolevSymmStrainL w = 0 := by
  have hw_strain_norm : ‖sobolevSymmStrainL w‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_sq_le_sq ?_ le_rfl
    rw [zero_pow two_ne_zero]
    have hlim_s : Tendsto (fun k ↦ ‖sobolevSymmStrainL (v (φ k))‖ ^ 2) atTop
        (𝓝 (‖sobolevSymmStrainL w‖ ^ 2)) :=
      (((sobolevSymmStrainL (Ω := Ω)).continuous.tendsto w).comp hw).norm.pow 2
    have hlim_z : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact le_of_tendsto_of_tendsto' hlim_s hlim_z fun k ↦ (hv_strain (φ k)).le
  exact norm_eq_zero.mp hw_strain_norm

/-- **Korn's coercivity inequality on $H = (\ker \varepsilon)^\perp$** (Duvaut--Lions
Theorem 3.4, cited in Section 4): on a bounded Lipschitz domain $\Omega \subset \mathbb{R}^2$,
there exists $c > 0$ such that $c \|u\|_{H^1}^2 \le \|\varepsilon(u)\|_{L^2}^2$ for all
$u \in H$. -/
theorem korn_coercive_on_displacementSubspace {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ displacementSubspace Ω,
      c * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL u‖ ^ 2 := by
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ u ∈ displacementSubspace Ω,
      ((n : ℝ) + 1) * ‖sobolevSymmStrainL u‖ ^ 2 < ‖u‖ ^ 2 := fun n ↦
    hno (1 / ((n : ℝ) + 1)) (by positivity) |>.imp fun u ⟨huH, hlt⟩ ↦ ⟨huH, by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmul := mul_lt_mul_of_pos_left hlt hn
      rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at hmul⟩
  choose u huH hu_ineq using hex
  have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n h0 ↦ by
    have hlt := hu_ineq n
    rw [h0, map_zero, norm_zero] at hlt
    norm_num at hlt
  let v : ℕ → SobolevH1Vec Ω := fun n ↦ (‖u n‖⁻¹) • u n
  have hvH : ∀ n : ℕ, v n ∈ displacementSubspace Ω := fun n ↦
    (displacementSubspace Ω).smul_mem _ (huH n)
  have hv_norm : ∀ n : ℕ, ‖v n‖ = 1 := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne n))]
  have hv_strain : ∀ n : ℕ, ‖sobolevSymmStrainL (v n)‖ ^ 2 < 1 / ((n : ℝ) + 1) := fun n ↦ by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow,
      inv_pow]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hun : 0 < ‖u n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hu_ne n))
    have hdiv : ‖u n‖ ^ 2 * (1 / ((n : ℝ) + 1)) = ‖u n‖ ^ 2 / ((n : ℝ) + 1) := by ring
    rw [inv_mul_lt_iff₀ hun, hdiv, lt_div_iff₀ hn]
    linarith [hu_ineq n]
  obtain ⟨L, hLD, _⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ (by decide)
  have hLD' : ((euclideanSplitEquiv (d := 2) (by decide)).toAffineIsometryEquiv ''
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith L := hLD
  have hb' : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨φ, hφ, hval_cauchy⟩ := exists_cauchy_value_subseq_of_bounded hLD' hb'
    (fun n ↦ (hv_norm n).le)
  obtain ⟨C₂, hC₂_pos, hkorn2⟩ := korn_second_inequality_proof (by decide) hΩ
  have hv_cauchy : CauchySeq (v ∘ φ) :=
    korn_cauchy_subseq hC₂_pos hkorn2 hv_strain hφ hval_cauchy
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hwH : w ∈ displacementSubspace Ω :=
    (isClosed_displacementSubspace Ω).mem_of_tendsto hw (Eventually.of_forall fun k ↦ hvH (φ k))
  have hw_norm : ‖w‖ = 1 :=
    tendsto_nhds_unique (hw.norm) (tendsto_const_nhds.congr fun k ↦ (hv_norm (φ k)).symm)
  have hw_ker : sobolevSymmStrainL w = 0 := strain_eq_zero_of_tendsto_of_vanish hv_strain hφ hw
  have hw_zero : w = 0 := inner_self_eq_zero.mp ((mem_displacementSubspace_iff Ω w).mp hwH w hw_ker)
  rw [hw_zero, norm_zero] at hw_norm
  norm_num at hw_norm

/-- The Hooke--Lamé bilinear form restricted to $H = (\ker \varepsilon)^\perp$. -/
noncomputable def elasticBilinOnH (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ lam : ℝ) :
    displacementSubspace Ω →L[ℝ] displacementSubspace Ω →L[ℝ] ℝ :=
  (elasticBilin (Ω := Ω) μ lam).bilinearComp
    (displacementSubspace Ω).subtypeL (displacementSubspace Ω).subtypeL

/-- Evaluation of `elasticBilinOnH`. -/
@[simp]
theorem elasticBilinOnH_apply (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ lam : ℝ)
    (u v : displacementSubspace Ω) :
    elasticBilinOnH Ω μ lam u v = elasticBilin (Ω := Ω) μ lam u.1 v.1 :=
  rfl

/-- Symmetry of `elasticBilinOnH`. -/
theorem elasticBilinOnH_symm (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ lam : ℝ)
    (u v : displacementSubspace Ω) :
    elasticBilinOnH Ω μ lam u v = elasticBilinOnH Ω μ lam v u :=
  elasticBilin_symm μ lam u.1 v.1

/-- **Korn coercivity of `elasticBilinOnH`**: for $\mu > 0$, $2\mu + 2\lambda > 0$, and a bounded
Lipschitz domain $\Omega \subset \mathbb{R}^2$, `elasticBilinOnH Ω μ lam` is coercive on
$H = (\ker \varepsilon)^\perp$. -/
theorem isCoercive_elasticBilinOnH {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + 2 * lam) :
    IsCoercive (elasticBilinOnH Ω μ lam) := by
  obtain ⟨hc_lam_pos, h_lam⟩ := elasticBilin_strain_coercive (Ω := Ω) hμ hbulk
  obtain ⟨c_korn, hc_korn_pos, h_korn⟩ := korn_coercive_on_displacementSubspace hΩ
  let c_lam : ℝ := min (2 * μ) (2 * μ + 2 * lam)
  refine ⟨c_lam * c_korn, mul_pos hc_lam_pos hc_korn_pos, fun u ↦ ?_⟩
  rw [elasticBilinOnH_apply]
  have h1 := h_korn u.1 u.2
  have h2 := h_lam u.1
  change c_lam * c_korn * ‖u.1‖ * ‖u.1‖ ≤ elasticBilin μ lam u.1 u.1
  calc c_lam * c_korn * ‖u.1‖ * ‖u.1‖
      = c_lam * (c_korn * ‖u.1‖ ^ 2) := by ring
    _ ≤ c_lam * ‖sobolevSymmStrainL u.1‖ ^ 2 := mul_le_mul_of_nonneg_left h1 hc_lam_pos.le
    _ ≤ elasticBilin μ lam u.1 u.1 := h2

end KornSubspace

/-! ### 4. Theorem 1 (Barnafi et al., 2018): Fixed-Point Operator $\mathcal{T} : H \to H$ -/

section BarnafiFixedPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Barnafi fixed-point operator $\mathcal{T} : H \to H$ associated to a coercive bilinear
form $a$, parameter $\hat\alpha$, and forcing family $F : H \to H'$
(Eq. `\eqref{eq:WeakDIRProblemNoUnique}`):
$\mathcal{T}(z) = u$ is the unique solution of $a(u, v) = \hat\alpha F_z(v)$ for all $v \in H$. -/
noncomputable def barnafiOperator {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    (αhat : ℝ) (F : H → StrongDual ℝ H) (z : H) : H :=
  ha.solutionOfFunctional (αhat • F z)

/-- Defining variational identity $a(\mathcal{T}(z), v) = \hat\alpha F_z(v)$ for all $v \in H$. -/
theorem apply_barnafiOperator_eq {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    (αhat : ℝ) (F : H → StrongDual ℝ H) (z v : H) :
    a (barnafiOperator ha αhat F z) v = αhat * F z v := by
  simp [barnafiOperator]

/-- Uniqueness characterization of `barnafiOperator`. -/
theorem eq_barnafiOperator {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    (αhat : ℝ) (F : H → StrongDual ℝ H) {z u : H}
    (hu : ∀ v : H, a u v = αhat * F z v) :
    u = barnafiOperator ha αhat F z :=
  ha.eq_solutionOfFunctional fun v ↦ by simpa using hu v

/-- Combined existence and uniqueness for the linearized variational step
$a(u, v) = \hat\alpha F_z(v)$. -/
theorem existsUnique_barnafiOperator_eq {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    (αhat : ℝ) (F : H → StrongDual ℝ H) (z : H) :
    ∃! u : H, ∀ v : H, a u v = αhat * F z v :=
  ⟨barnafiOperator ha αhat F z, apply_barnafiOperator_eq ha αhat F z,
    fun _ hu ↦ eq_barnafiOperator ha αhat F hu⟩

/-- A priori norm bound $\|\mathcal{T}(z)\|_H \le \frac{\hat\alpha}{K} \|F_z\|_{H'}$
(Barnafi et al., 2018, Theorem 2) when $K \|u\|^2 \le a(u, u)$ and $\hat\alpha \ge 0$. -/
theorem norm_barnafiOperator_le {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    {K : ℝ} (hK : 0 < K) (hcoer : ∀ u : H, K * ‖u‖ ^ 2 ≤ a u u)
    {αhat : ℝ} (hα : 0 ≤ αhat) (F : H → StrongDual ℝ H) (z : H) :
    ‖barnafiOperator ha αhat F z‖ ≤ (αhat / K) * ‖F z‖ := by
  let u := barnafiOperator ha αhat F z
  by_cases hu0 : u = 0
  · simp only [u] at hu0
    rw [hu0, norm_zero]
    positivity
  · have h1 : K * ‖u‖ ^ 2 ≤ αhat * ‖F z‖ * ‖u‖ := by
      calc K * ‖u‖ ^ 2 ≤ a u u := hcoer u
        _ = αhat * F z u := apply_barnafiOperator_eq ha αhat F z u
        _ ≤ αhat * |F z u| := mul_le_mul_of_nonneg_left (le_abs_self _) hα
        _ ≤ αhat * (‖F z‖ * ‖u‖) := mul_le_mul_of_nonneg_left ((F z).le_opNorm u) hα
        _ = αhat * ‖F z‖ * ‖u‖ := by ring
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have h2 : K * ‖u‖ ≤ αhat * ‖F z‖ := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀' hK]
    exact h2

/-- Lipschitz bound $\|\mathcal{T}(z_1) - \mathcal{T}(z_2)\|_H \le \frac{\hat\alpha L_F}{K}
\|z_1 - z_2\|_H$ under hypothesis **H1**. -/
theorem dist_barnafiOperator_le {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    {K : ℝ} (hK : 0 < K) (hcoer : ∀ u : H, K * ‖u‖ ^ 2 ≤ a u u)
    {αhat : ℝ} (hα : 0 ≤ αhat) {F : H → StrongDual ℝ H}
    {L_F : ℝ} (hLF : 0 ≤ L_F) (hH1 : ∀ u v : H, ‖F u - F v‖ ≤ L_F * ‖u - v‖) (z₁ z₂ : H) :
    ‖barnafiOperator ha αhat F z₁ - barnafiOperator ha αhat F z₂‖ ≤
      (αhat / K) * L_F * ‖z₁ - z₂‖ := by
  let d := barnafiOperator ha αhat F z₁ - barnafiOperator ha αhat F z₂
  by_cases hd0 : d = 0
  · simp only [d] at hd0
    rw [hd0, norm_zero]
    positivity
  · have hbil : a d d =
        a (barnafiOperator ha αhat F z₁) d - a (barnafiOperator ha αhat F z₂) d := by
      simp only [d, map_sub, sub_apply]
      ring
    have h1 : K * ‖d‖ ^ 2 ≤ αhat * L_F * ‖z₁ - z₂‖ * ‖d‖ := by
      calc K * ‖d‖ ^ 2 ≤ a d d := hcoer d
        _ = a (barnafiOperator ha αhat F z₁) d - a (barnafiOperator ha αhat F z₂) d := hbil
        _ = αhat * (F z₁ - F z₂) d := by
            rw [apply_barnafiOperator_eq, apply_barnafiOperator_eq, sub_apply]
            ring
        _ ≤ αhat * |(F z₁ - F z₂) d| := mul_le_mul_of_nonneg_left (le_abs_self _) hα
        _ ≤ αhat * (‖F z₁ - F z₂‖ * ‖d‖) :=
            mul_le_mul_of_nonneg_left ((F z₁ - F z₂).le_opNorm d) hα
        _ ≤ αhat * (L_F * ‖z₁ - z₂‖ * ‖d‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hH1 z₁ z₂) (norm_nonneg d)) hα
        _ = αhat * L_F * ‖z₁ - z₂‖ * ‖d‖ := by ring
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have h2 : K * ‖d‖ ≤ αhat * L_F * ‖z₁ - z₂‖ := by nlinarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hK]
    exact h2

omit [CompleteSpace H] in
/-- Compactness bridge: if $\iota : H \toL[\mathbb{R}] Y$ is a compact operator into a real
inner-product space $Y$ and $f : H \to Y$ maps a subset $S \subseteq H$ into a bounded ball
$\overline{B}(0, M)$, then the dual forcing map $F_z(v) = -\langle f(z), \iota(v) \rangle_Y$
sends $S$ to a relatively compact subset of $H'$. -/
theorem isCompact_closure_dual_image_of_compact_eval
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (ι : H →L[ℝ] Y) (hι : IsCompactOperator ι)
    {f : H → Y} {S : Set H} {M : ℝ} (hf_bdd : ∀ z ∈ S, ‖f z‖ ≤ M) :
    IsCompact (closure ((fun z : H ↦ -((innerSL ℝ (f z)).comp ι)) '' S)) := by
  let A : Y →L[ℝ] StrongDual ℝ H :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ -((innerSL ℝ y).comp ι)
        map_add' := fun y₁ y₂ ↦ ContinuousLinearMap.ext fun v ↦ by
          simp only [neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            add_apply, inner_add_left]
          ring
        map_smul' := fun c y ↦ ContinuousLinearMap.ext fun v ↦ by
          simp only [neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            RingHom.id_apply, smul_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
          ring }
      ‖ι‖ fun y ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, neg_apply,
          ContinuousLinearMap.comp_apply, innerSL_apply_apply, norm_neg]
        calc |⟪y, ι v⟫_ℝ| ≤ ‖y‖ * ‖ι v‖ := abs_real_inner_le_norm y (ι v)
          _ ≤ ‖y‖ * (‖ι‖ * ‖v‖) := mul_le_mul_of_nonneg_left (ι.le_opNorm v) (norm_nonneg y)
          _ = ‖ι‖ * ‖y‖ * ‖v‖ := by ring
  have hA_comp : IsCompactOperator (A : Y →ₗ[ℝ] StrongDual ℝ H) := by
    rw [isCompactOperator_iff_isCompact_closure_image_ball (A : Y →ₗ[ℝ] StrongDual ℝ H) zero_lt_one,
      isCompact_iff_totallyBounded_isComplete]
    refine ⟨totallyBounded_closure.mpr ?_, isClosed_closure.isComplete⟩
    rw [Metric.totallyBounded_iff]
    intro ε hε
    have hK_ι : IsCompact (closure (ι '' Metric.closedBall 0 1)) :=
      hι.isCompact_closure_image_of_bounded Metric.isBounded_closedBall
    obtain ⟨s_ι, hs_ι_fin, hs_ι_cov⟩ :=
      Metric.totallyBounded_iff.mp hK_ι.totallyBounded (ε / 8) (by positivity)
    have : Fintype s_ι := hs_ι_fin.fintype
    let Φ : Y → (s_ι → ℝ) := fun y i ↦ ⟪y, i.1⟫_ℝ
    have hnonempty : Nonempty {C : ℝ // ∀ i : s_ι, ‖i.1‖ ≤ C} := by
      by_cases hs0 : Nonempty s_ι
      · have : Nonempty s_ι := hs0
        let C := Finset.sup' Finset.univ Finset.univ_nonempty (fun i : s_ι ↦ ‖i.1‖)
        exact ⟨⟨C, fun i ↦ Finset.le_sup' (fun j : s_ι ↦ ‖j.1‖) (Finset.mem_univ i)⟩⟩
      · exact ⟨⟨0, fun i ↦ False.elim (hs0 ⟨i⟩)⟩⟩
    obtain ⟨C, hC⟩ := hnonempty
    have hΦ_sub : Φ '' Metric.ball (0 : Y) 1 ⊆ Metric.closedBall (0 : s_ι → ℝ) (max C 0) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right C 0)]
      intro i
      rw [Real.norm_eq_abs]
      calc |⟪y, i.1⟫_ℝ| ≤ ‖y‖ * ‖i.1‖ := abs_real_inner_le_norm y i.1
        _ ≤ 1 * max C 0 := mul_le_mul (mem_ball_zero_iff.mp hy).le
            ((hC i).trans (le_max_left C 0)) (norm_nonneg _) zero_le_one
        _ = max C 0 := one_mul _
    obtain ⟨t_Φ, ht_Φ_fin, ht_Φ_cov⟩ :=
      Metric.totallyBounded_iff.mp
        ((isCompact_closedBall (x := (0 : s_ι → ℝ)) (r := max C 0)).totallyBounded.subset hΦ_sub)
        (ε / 4) (by positivity)
    classical
    let pick : (s_ι → ℝ) → Y := fun z ↦
      if h : (Metric.ball (0 : Y) 1 ∩ Φ ⁻¹' Metric.ball z (ε / 4)).Nonempty
      then h.choose else 0
    refine ⟨A '' (pick '' t_Φ), (ht_Φ_fin.image pick).image A, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hΦy := ht_Φ_cov (mem_image_of_mem Φ hy)
    rw [mem_iUnion₂] at hΦy
    obtain ⟨z, hz_t, hz_ball⟩ := hΦy
    have hne : (Metric.ball (0 : Y) 1 ∩ Φ ⁻¹' Metric.ball z (ε / 4)).Nonempty :=
      ⟨y, hy, hz_ball⟩
    have hw_mem : pick z ∈ Metric.ball (0 : Y) 1 ∩ Φ ⁻¹' Metric.ball z (ε / 4) := by
      have hpick : pick z = hne.choose := by
        simp only [pick, dite_eq_left_of_eq_true (eq_true hne)]
      rw [hpick]
      exact hne.choose_spec
    rw [mem_iUnion₂]
    refine ⟨A (pick z), mem_image_of_mem A (mem_image_of_mem pick hz_t), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖A y - A (pick z)‖ < ε
    rw [← map_sub]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
      (show (3 / 4 : ℝ) * ε < ε by linarith)
    by_cases hv0 : v = 0
    · simp [hv0]
    · let u : H := (‖v‖⁻¹) • v
      have hu_mem : u ∈ Metric.closedBall (0 : H) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
      have hιu : ι u ∈ ⋃ i ∈ s_ι, Metric.ball i (ε / 8) :=
        hs_ι_cov (subset_closure (mem_image_of_mem ι hu_mem))
      rw [mem_iUnion₂] at hιu
      obtain ⟨yᵢ, hyᵢ_s, hyᵢ_ball⟩ := hιu
      have h_u_bound : |A (y - pick z) u| ≤ (3 / 4 : ℝ) * ε := by
        have h1 : |⟪y - pick z, yᵢ⟫_ℝ| ≤ ε / 2 := by
          have hd1 : |Φ y ⟨yᵢ, hyᵢ_s⟩ - z ⟨yᵢ, hyᵢ_s⟩| ≤ dist (Φ y) z :=
            (Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist (Φ y) z ⟨yᵢ, hyᵢ_s⟩)
          have hd2 : |Φ (pick z) ⟨yᵢ, hyᵢ_s⟩ - z ⟨yᵢ, hyᵢ_s⟩| ≤ dist (Φ (pick z)) z :=
            (Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist (Φ (pick z)) z ⟨yᵢ, hyᵢ_s⟩)
          have hsub : ⟪y - pick z, yᵢ⟫_ℝ =
              (Φ y ⟨yᵢ, hyᵢ_s⟩ - z ⟨yᵢ, hyᵢ_s⟩) - (Φ (pick z) ⟨yᵢ, hyᵢ_s⟩ - z ⟨yᵢ, hyᵢ_s⟩) := by
            simp [Φ, inner_sub_left]
          rw [hsub]
          calc |(Φ y ⟨yᵢ, hyᵢ_s⟩ - z ⟨yᵢ, hyᵢ_s⟩) - (Φ (pick z) ⟨yᵢ, hyᵢ_s⟩ - z ⟨yᵢ, hyᵢ_s⟩)|
              ≤ |Φ y ⟨yᵢ, hyᵢ_s⟩ - z ⟨yᵢ, hyᵢ_s⟩| + |Φ (pick z) ⟨yᵢ, hyᵢ_s⟩ - z ⟨yᵢ, hyᵢ_s⟩| :=
                abs_sub _ _
            _ ≤ dist (Φ y) z + dist (Φ (pick z)) z := add_le_add hd1 hd2
            _ ≤ ε / 4 + ε / 4 := add_le_add (Metric.mem_ball.mp hz_ball).le
                (Metric.mem_ball.mp hw_mem.2).le
            _ = ε / 2 := by ring
        have h2 : |⟪y - pick z, ι u - yᵢ⟫_ℝ| ≤ ε / 4 := by
          have hnorm_y : ‖y - pick z‖ ≤ 2 := by
            calc ‖y - pick z‖ ≤ ‖y‖ + ‖pick z‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (mem_ball_zero_iff.mp hy).le
                  (mem_ball_zero_iff.mp hw_mem.1).le
              _ = 2 := by norm_num
          calc |⟪y - pick z, ι u - yᵢ⟫_ℝ|
              ≤ ‖y - pick z‖ * ‖ι u - yᵢ‖ := abs_real_inner_le_norm _ _
            _ ≤ 2 * (ε / 8) := mul_le_mul hnorm_y
                (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hyᵢ_ball).le)
                (norm_nonneg _) zero_le_two
            _ = ε / 4 := by ring
        have hsplit : A (y - pick z) u = -(⟪y - pick z, yᵢ⟫_ℝ + ⟪y - pick z, ι u - yᵢ⟫_ℝ) := by
          have hA_eval : A (y - pick z) u = -⟪y - pick z, ι u⟫_ℝ := rfl
          rw [hA_eval, ← inner_add_right, add_sub_cancel]
        rw [hsplit, abs_neg]
        calc |⟪y - pick z, yᵢ⟫_ℝ + ⟪y - pick z, ι u - yᵢ⟫_ℝ|
            ≤ |⟪y - pick z, yᵢ⟫_ℝ| + |⟪y - pick z, ι u - yᵢ⟫_ℝ| := abs_add_le _ _
          _ ≤ ε / 2 + ε / 4 := add_le_add h1 h2
          _ = (3 / 4 : ℝ) * ε := by ring
      have hv_eq : v = ‖v‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0)]
      conv_lhs => rw [hv_eq]
      rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (norm_nonneg v), mul_comm]
      exact mul_le_mul_of_nonneg_right h_u_bound (norm_nonneg v)
  have hsub : (fun z : H ↦ -((innerSL ℝ (f z)).comp ι)) '' S ⊆ A '' Metric.closedBall 0 M := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨f z, by simpa [Metric.mem_closedBall, dist_zero_right] using hf_bdd z hz, rfl⟩
  have hA_comp' : IsCompactOperator (A : Y →L[ℝ] StrongDual ℝ H) := hA_comp
  exact (hA_comp'.isCompact_closure_image_of_bounded Metric.isBounded_closedBall).of_isClosed_subset
    isClosed_closure (closure_mono hsub)

/-- **Theorem 1 (Barnafi et al., 2018), Existence**:
Given a coercive bilinear form $a$ on $H$ ($K \|u\|^2 \le a(u, u)$), $\hat\alpha > 0$, and a
forcing family $F : H \to H'$ satisfying **H1** (Lipschitz), **H2** (bounded by $M_F$), and
compactness of $F$ on the invariant ball $\overline{B}(0, \hat\alpha M_F / K)$, the Barnafi
operator $\mathcal{T}$ admits at least one fixed point $u \in H$. -/
theorem barnafi_fixedPoint_existence {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    {K : ℝ} (hK : 0 < K) (hcoer : ∀ u : H, K * ‖u‖ ^ 2 ≤ a u u)
    {αhat : ℝ} (hα : 0 < αhat) {F : H → StrongDual ℝ H}
    {L_F : ℝ} (hLF : 0 ≤ L_F) (hH1 : ∀ u v : H, ‖F u - F v‖ ≤ L_F * ‖u - v‖)
    {M_F : ℝ} (hMF : 0 ≤ M_F) (hH2 : ∀ u : H, ‖F u‖ ≤ M_F)
    (hcomp : IsCompact (closure (F '' Metric.closedBall 0 (αhat * M_F / K)))) :
    ∃ u : H, IsFixedPt (barnafiOperator ha αhat F) u := by
  let R : ℝ := αhat * M_F / K
  let B : Set H := Metric.closedBall 0 R
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have hB_conv : Convex ℝ B := convex_closedBall 0 R
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hL_nn : 0 ≤ (αhat / K) * L_F := mul_nonneg (div_nonneg hα.le hK.le) hLF
  let L_T : ℝ≥0 := ⟨(αhat / K) * L_F, hL_nn⟩
  have hT_cont : Continuous (barnafiOperator ha αhat F) := by
    refine LipschitzWith.continuous (K := L_T) fun z₁ z₂ ↦ ?_
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg L_T),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg L_T) (norm_nonneg _))]
    exact dist_barnafiOperator_le ha hK hcoer hα.le hLF hH1 z₁ z₂
  have hT_maps : MapsTo (barnafiOperator ha αhat F) B B := by
    intro z _
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖barnafiOperator ha αhat F z‖
        ≤ (αhat / K) * ‖F z‖ := norm_barnafiOperator_le ha hK hcoer hα.le F z
      _ ≤ (αhat / K) * M_F := mul_le_mul_of_nonneg_left (hH2 z) (by positivity)
      _ = R := by
          simp [R]
          ring
  let Ψ : StrongDual ℝ H →L[ℝ] H :=
    ha.solutionOfFunctional.comp (αhat • ContinuousLinearMap.id ℝ _)
  have hT_eq : barnafiOperator ha αhat F = Ψ ∘ F := by
    ext z
    simp [barnafiOperator, Ψ]
  have hT_comp : IsCompact (closure ((barnafiOperator ha αhat F) '' B)) := by
    rw [hT_eq, Set.image_comp]
    refine (hcomp.image Ψ.continuous).of_isClosed_subset isClosed_closure ?_
    exact closure_minimal (image_mono subset_closure) (hcomp.image Ψ.continuous).isClosed
  obtain ⟨u, _, hu⟩ := schauderFixedPoint_closedConvex_continuousOn
    hB_closed hB_conv hB_ne hT_cont.continuousOn hT_maps hT_comp
  exact ⟨u, hu⟩

/-- **Theorem 1 (Barnafi et al., 2018), Uniqueness**:
If $\hat\alpha C L_F < 1$ where $C = 1 / K$ is the Lax--Milgram a priori constant, then
$\mathcal{T}$ has at most one fixed point in $H$. -/
theorem barnafi_fixedPoint_uniqueness {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    {K : ℝ} (hK : 0 < K) (hcoer : ∀ u : H, K * ‖u‖ ^ 2 ≤ a u u)
    {αhat : ℝ} (hα : 0 ≤ αhat) {F : H → StrongDual ℝ H}
    {L_F : ℝ} (hLF : 0 ≤ L_F) (hH1 : ∀ u v : H, ‖F u - F v‖ ≤ L_F * ‖u - v‖)
    (hsmall : αhat * (1 / K) * L_F < 1)
    {u₁ u₂ : H} (hu₁ : IsFixedPt (barnafiOperator ha αhat F) u₁)
    (hu₂ : IsFixedPt (barnafiOperator ha αhat F) u₂) :
    u₁ = u₂ := by
  by_contra hne
  have hdiff : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  have h1 : ‖u₁ - u₂‖ ≤ (αhat / K) * L_F * ‖u₁ - u₂‖ := by
    calc ‖u₁ - u₂‖ = ‖barnafiOperator ha αhat F u₁ - barnafiOperator ha αhat F u₂‖ := by
          rw [hu₁.eq, hu₂.eq]
      _ ≤ (αhat / K) * L_F * ‖u₁ - u₂‖ :=
          dist_barnafiOperator_le ha hK hcoer hα hLF hH1 u₁ u₂
  have hpos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr hdiff
  have hge : 1 ≤ (αhat / K) * L_F := by nlinarith
  have heq : αhat * (1 / K) * L_F = (αhat / K) * L_F := by ring
  linarith

end BarnafiFixedPoint

end Papers.arxiv_2409_00037
