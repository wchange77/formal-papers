module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.GramProjection
public import Papers.arxiv_2509_17886.Defs

/-!
# Extrinsic Subspaces, Induced Connection, Second Fundamental Form, and Projection Bounds

Finite-dimensional jet, score, score-image, curvature, and augmented normal subspaces, Gram and
acceleration matrices/vectors, induced covariant derivatives, second fundamental vectors, Hilbert
projection lower bounds, and Section 2.1–2.2 extrinsic geometric identities from Sunder Ram
Krishnan, *Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective*
(`CRB.tex`, `arXiv:2509.17886`).

## Main declarations

- `Papers.arxiv_2509_17886.jetTuple`, `Papers.arxiv_2509_17886.jetSubspace`,
  `Papers.arxiv_2509_17886.scoreTuple`, `Papers.arxiv_2509_17886.scoreSubspace`,
  `Papers.arxiv_2509_17886.scoreImageTuple`, `Papers.arxiv_2509_17886.scoreImageSubspace`,
  `Papers.arxiv_2509_17886.jetGram`, `Papers.arxiv_2509_17886.jetAccelVec`,
  `Papers.arxiv_2509_17886.inducedConnCoeff`, `Papers.arxiv_2509_17886.inducedConnDeriv`,
  `Papers.arxiv_2509_17886.secondFundVec`, `Papers.arxiv_2509_17886.curvatureSpan`,
  `Papers.arxiv_2509_17886.bellRemLp`, `Papers.arxiv_2509_17886.bellRemNormal`,
  `Papers.arxiv_2509_17886.augNormalSubspace`, `Papers.arxiv_2509_17886.jetBound`,
  `Papers.arxiv_2509_17886.scoreBound`, `Papers.arxiv_2509_17886.scoreImageBound`,
  `Papers.arxiv_2509_17886.curvCorrectedBound`, `Papers.arxiv_2509_17886.augCurvBound`.
- `Papers.arxiv_2509_17886.norm_sqrtEmbedLp_sq`,
  `Papers.arxiv_2509_17886.posDef_jetGram_of_linearIndependent`,
  `Papers.arxiv_2509_17886.inducedConnDeriv_eq_sum`,
  `Papers.arxiv_2509_17886.vecMul_inv_jetGram_eq_inducedConnCoeff`,
  `Papers.arxiv_2509_17886.inducedConnCoeff_one`,
  `Papers.arxiv_2509_17886.secondFundVec_eq_sub_starProjection`,
  `Papers.arxiv_2509_17886.secondFundVec_mem_orthogonal`,
  `Papers.arxiv_2509_17886.inner_secondFundVec_jetTuple_eq_zero`,
  `Papers.arxiv_2509_17886.curvatureSpan_le_orthogonal`,
  `Papers.arxiv_2509_17886.secondFundVec_one`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 2.1: `jetTuple`, `jetSubspace`, `jetGram`, `norm_sqrtEmbedLp_sq`,
  `posDef_jetGram_of_linearIndependent`.
- Section 2.2: `jetAccelVec`,
  `inducedConnCoeff`, `inducedConnDeriv`, `secondFundVec`, `curvatureSpan`,
  `inducedConnDeriv_eq_sum`, `vecMul_inv_jetGram_eq_inducedConnCoeff`, `inducedConnCoeff_one`,
  `secondFundVec_eq_sub_starProjection`, `secondFundVec_mem_orthogonal`,
  `inner_secondFundVec_jetTuple_eq_zero`, `curvatureSpan_le_orthogonal`, `secondFundVec_one`.
- Section 2.4 & Section 4.1–4.3 setup: `scoreTuple`, `scoreSubspace`, `scoreImageTuple`,
  `scoreImageSubspace`,
  `bellRemLp`, `bellRemNormal`, `augNormalSubspace`, `jetBound`, `scoreBound`, `scoreImageBound`,
  `curvCorrectedBound`, `augCurvBound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Combinatorics Filter
open scoped InnerProductSpace Matrix Topology ENNReal Submodule

/-! ### 1. Subspaces, Gram objects, connection, curvature, and projection bounds -/

section GeometricDefs
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The $m$-tuple of jets $(\eta_1(\theta), \dots, \eta_m(\theta))$ in $L^2(\mu)$. -/
def jetTuple (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) : Fin m → Lp ℝ 2 μ :=
  fun i ↦ jetLp μ f (i.val + 1) θ

theorem jetTuple_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    jetTuple μ f m θ = fun i ↦ jetLp μ f (i.val + 1) θ := by rfl

@[simp, grind =] theorem jetTuple_apply (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ)
    (i : Fin m) : jetTuple μ f m θ i = jetLp μ f (i.val + 1) θ := by rfl

/-- The $m$-th jet subspace $\mathcal{T}_m(\theta) = \mathrm{span}\{\eta_1, \dots, \eta_m\}$
in $L^2(\mu)$. -/
def jetSubspace (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ (Set.range (jetTuple μ f m θ))

theorem jetSubspace_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    jetSubspace μ f m θ = Submodule.span ℝ (Set.range (jetTuple μ f m θ)) := by rfl

/-- `jetSubspace` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteJetSubspace (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    Module.Finite ℝ (jetSubspace μ f m θ) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range (jetTuple μ f m θ))

/-- The $m$-tuple of raw scores $(Y_1(\theta), \dots, Y_m(\theta))$ in $L^2(P_\theta)$. -/
def scoreTuple (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    Fin m → Lp ℝ 2 (densityMeasure μ f θ) := fun i ↦ scoreLp μ f (i.val + 1) θ

theorem scoreTuple_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    scoreTuple μ f m θ = fun i ↦ scoreLp μ f (i.val + 1) θ := by rfl

@[simp, grind =] theorem scoreTuple_apply (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ)
    (i : Fin m) : scoreTuple μ f m θ i = scoreLp μ f (i.val + 1) θ := by rfl

/-- The $m$-th score subspace $\mathcal{T}_m^Y(\theta) = \mathrm{span}\{Y_1, \dots, Y_m\}$
in $L^2(P_\theta)$. -/
def scoreSubspace (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    Submodule ℝ (Lp ℝ 2 (densityMeasure μ f θ)) :=
  Submodule.span ℝ (Set.range (scoreTuple μ f m θ))

theorem scoreSubspace_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    scoreSubspace μ f m θ = Submodule.span ℝ (Set.range (scoreTuple μ f m θ)) := by rfl

/-- `scoreSubspace` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteScoreSubspace (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    Module.Finite ℝ (scoreSubspace μ f m θ) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range (scoreTuple μ f m θ))

/-- The $m$-tuple of score images $(\widetilde{Y}_1(\theta), \dots, \widetilde{Y}_m(\theta))$
in $L^2(\mu)$. -/
def scoreImageTuple (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) : Fin m → Lp ℝ 2 μ :=
  fun i ↦ scoreImageLp μ f (i.val + 1) θ

theorem scoreImageTuple_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    scoreImageTuple μ f m θ = fun i ↦ scoreImageLp μ f (i.val + 1) θ := by rfl

@[simp, grind =] theorem scoreImageTuple_apply (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ)
    (i : Fin m) : scoreImageTuple μ f m θ i = scoreImageLp μ f (i.val + 1) θ := by rfl

/-- The $m$-th score-image subspace
$\widetilde{\mathcal{T}}_m(\theta) = \mathrm{span}\{\widetilde{Y}_1, \dots, \widetilde{Y}_m\}$
in $L^2(\mu)$. -/
def scoreImageSubspace (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (Set.range (scoreImageTuple μ f m θ))

theorem scoreImageSubspace_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    scoreImageSubspace μ f m θ = Submodule.span ℝ (Set.range (scoreImageTuple μ f m θ)) := by rfl

/-- `scoreImageSubspace` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteScoreImageSubspace (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    Module.Finite ℝ (scoreImageSubspace μ f m θ) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range (scoreImageTuple μ f m θ))

/-- The jet Gram matrix $G(\theta)$ with entries $G_{ij} = \langle \eta_{i+1}, \eta_{j+1} \rangle$.
-/
def jetGram (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.gram ℝ (jetTuple μ f m θ)

theorem jetGram_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    jetGram μ f m θ = Matrix.gram ℝ (jetTuple μ f m θ) := by rfl

@[simp, grind =] theorem jetGram_apply (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ)
    (i j : Fin m) : jetGram μ f m θ i j = ⟪jetLp μ f (i.val + 1) θ, jetLp μ f (j.val + 1) θ⟫_ℝ := by
  rfl

/-- The acceleration cross-product vector $v(\theta)$ with entries
$v_j(\theta) = \langle \eta_{m+1}, \eta_{j+1} \rangle$. -/
def jetAccelVec (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) : Fin m → ℝ :=
  Matrix.gramCrossVec (jetTuple μ f m θ) (jetLp μ f (m + 1) θ)

theorem jetAccelVec_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    jetAccelVec μ f m θ = Matrix.gramCrossVec (jetTuple μ f m θ) (jetLp μ f (m + 1) θ) := by rfl

@[simp, grind =] theorem jetAccelVec_apply (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ)
    (j : Fin m) : jetAccelVec μ f m θ j = ⟪jetLp μ f (m + 1) θ, jetLp μ f (j.val + 1) θ⟫_ℝ := by
  rw [jetAccelVec_def, Matrix.gramCrossVec_apply, jetTuple_apply]

/-- The induced connection projection coefficient vector $\Gamma^{\mathrm{proj}}(\theta) =
G(\theta)^{-1} v(\theta) = v(\theta) G(\theta)^{-1}$. -/
def inducedConnCoeff (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) : Fin m → ℝ :=
  Matrix.gramProjCoeff (jetTuple μ f m θ) (jetLp μ f (m + 1) θ)

theorem inducedConnCoeff_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    inducedConnCoeff μ f m θ = Matrix.gramProjCoeff (jetTuple μ f m θ) (jetLp μ f (m + 1) θ) := by
  rfl

@[simp, grind =] theorem inducedConnCoeff_apply (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ)
    (k : Fin m) : inducedConnCoeff μ f m θ k = ((jetGram μ f m θ)⁻¹ *ᵥ jetAccelVec μ f m θ) k := by
  rw [inducedConnCoeff_def, Matrix.gramProjCoeff_apply, jetGram_def, jetAccelVec_def]

/-- The induced covariant derivative $\nabla^{\mathrm{ind}}_{\partial_\theta} \eta_m =
\mathrm{Proj}_{\mathcal{T}_m}(\eta_{m+1})$. -/
def inducedConnDeriv (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) : Lp ℝ 2 μ :=
  (jetSubspace μ f m θ).starProjection (jetLp μ f (m + 1) θ)

theorem inducedConnDeriv_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    inducedConnDeriv μ f m θ = (jetSubspace μ f m θ).starProjection (jetLp μ f (m + 1) θ) := by rfl

/-- The second fundamental vector $\mathrm{II}_m = \eta_{m+1} - \sum_k \Gamma^{\mathrm{proj}}_k
\eta_k$. -/
def secondFundVec (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) : Lp ℝ 2 μ :=
  jetLp μ f (m + 1) θ - ∑ k : Fin m, inducedConnCoeff μ f m θ k • jetTuple μ f m θ k

theorem secondFundVec_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    secondFundVec μ f m θ =
      jetLp μ f (m + 1) θ - ∑ k : Fin m, inducedConnCoeff μ f m θ k • jetTuple μ f m θ k := by rfl

/-- The one-dimensional curvature (normal) span $\mathcal{N}_m(\theta) =
\mathrm{span}\{\mathrm{II}_m\}$. -/
def curvatureSpan (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) : Submodule ℝ (Lp ℝ 2 μ) :=
  ℝ ∙ secondFundVec μ f m θ

theorem curvatureSpan_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    curvatureSpan μ f m θ = ℝ ∙ secondFundVec μ f m θ := by rfl

/-- `curvatureSpan` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteCurvatureSpan (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    Module.Finite ℝ (curvatureSpan μ f m θ) :=
  Module.Finite.span_of_finite ℝ (Set.finite_singleton _)

/-- The Bell remainder vector $W_j = \eta_j - \frac{1}{2} \widetilde{Y}_j \in L^2(\mu)$. -/
def bellRemLp (μ : Measure Ω) (f : ℝ → Ω → ℝ) (j : ℕ) (θ : ℝ) : Lp ℝ 2 μ :=
  jetLp μ f j θ - (1 / 2 : ℝ) • scoreImageLp μ f j θ

theorem bellRemLp_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (j : ℕ) (θ : ℝ) :
    bellRemLp μ f j θ = jetLp μ f j θ - (1 / 2 : ℝ) • scoreImageLp μ f j θ := by rfl

/-- The normal projection $W_j^\perp = \mathrm{Proj}_{\mathcal{T}_m^\perp}(W_j)$ of the Bell
remainder onto the orthogonal complement of $\mathcal{T}_m(\theta)$. -/
def bellRemNormal (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m j : ℕ) (θ : ℝ) : Lp ℝ 2 μ :=
  (jetSubspace μ f m θ)ᗮ.starProjection (bellRemLp μ f j θ)

theorem bellRemNormal_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m j : ℕ) (θ : ℝ) :
    bellRemNormal μ f m j θ = (jetSubspace μ f m θ)ᗮ.starProjection (bellRemLp μ f j θ) := by rfl

/-- The augmented normal span $\mathcal{N}_m^{\mathrm{aug}} =
\mathrm{span}\{W_2^\perp, \dots, W_m^\perp\}$. -/
def augNormalSubspace (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ (Set.image (fun j ↦ bellRemNormal μ f m j θ) (Set.Icc 2 m))

theorem augNormalSubspace_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    augNormalSubspace μ f m θ =
      Submodule.span ℝ (Set.image (fun j ↦ bellRemNormal μ f m j θ) (Set.Icc 2 m)) := by rfl

/-- `augNormalSubspace` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteAugNormalSubspace (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ) :
    Module.Finite ℝ (augNormalSubspace μ f m θ) :=
  Module.Finite.span_of_finite ℝ ((Set.finite_Icc 2 m).image _)

/-- The jet-subspace projection lower bound $\mathcal{B}^{(m)}_{\mathrm{jet}} =
\|\mathrm{Proj}_{\mathcal{T}_m} \widetilde{Z}_0\|^2$. -/
def jetBound (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  ‖(jetSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ)‖ ^ 2

theorem jetBound_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    jetBound μ f T m θ =
      ‖(jetSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ)‖ ^ 2 := by rfl

/-- The score-subspace projection lower bound $\mathcal{B}^{(m)} =
\|\mathrm{Proj}_{\mathcal{T}_m^Y}^\theta Z_0\|_\theta^2$ in $L^2(P_\theta)$. -/
def scoreBound (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  ‖(scoreSubspace μ f m θ).starProjection (centeredErrorLp μ f T θ)‖ ^ 2

theorem scoreBound_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    scoreBound μ f T m θ =
      ‖(scoreSubspace μ f m θ).starProjection (centeredErrorLp μ f T θ)‖ ^ 2 := by rfl

/-- The score-image projection lower bound $\mathcal{B}^{(m)}_{\mathrm{score}} =
\|\mathrm{Proj}_{\widetilde{\mathcal{T}}_m} \widetilde{Z}_0\|^2$ in $L^2(\mu)$. -/
def scoreImageBound (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  ‖(scoreImageSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ)‖ ^ 2

theorem scoreImageBound_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    scoreImageBound μ f T m θ =
      ‖(scoreImageSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ)‖ ^ 2 := by rfl

/-- The curvature-corrected variance lower bound $\mathcal{C}^{(m)} =
\mathcal{B}^{(m)}_{\mathrm{jet}} + \|\mathrm{Proj}_{\mathcal{N}_m} \widetilde{Z}_0\|^2$. -/
def curvCorrectedBound (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  jetBound μ f T m θ + ‖(curvatureSpan μ f m θ).starProjection (ambientErrorLp μ f T θ)‖ ^ 2

theorem curvCorrectedBound_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    curvCorrectedBound μ f T m θ =
      jetBound μ f T m θ +
        ‖(curvatureSpan μ f m θ).starProjection (ambientErrorLp μ f T θ)‖ ^ 2 := by rfl

/-- The augmented curvature lower bound $\mathcal{C}^{(m)}_{\mathrm{aug}} =
\mathcal{B}^{(m)}_{\mathrm{jet}} +
\|\mathrm{Proj}_{\mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0\|^2$. -/
def augCurvBound (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  jetBound μ f T m θ +
    ‖(augNormalSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ)‖ ^ 2

theorem augCurvBound_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    augCurvBound μ f T m θ =
      jetBound μ f T m θ +
        ‖(augNormalSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ)‖ ^ 2 := by rfl

end GeometricDefs

/-! ### 2. Section 2.1 & 2.2 unit-sphere, connection, and second fundamental form identities -/

section GeometricIdentities
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma starProjection_congr_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U W : Submodule ℝ H} [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hUW : U = W) (z : H) : U.starProjection z = W.starProjection z :=
  U.eq_starProjection_of_mem_of_inner_eq_zero (hUW ▸ W.starProjection_apply_mem z)
    fun w hw ↦ W.starProjection_inner_eq_zero z w (hUW ▸ hw)

/-- The square-root embedding lies on the unit sphere of $L^2(\mu)$: $\|s_\theta\|^2 = 1$. -/
theorem norm_sqrtEmbedLp_sq {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) : ‖sqrtEmbedLp μ f θ‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, sqrtEmbedLp_def,
    inner_toLpOrZero hM.memLp_sqrtDensity hM.memLp_sqrtDensity, ← hM.integral_density]
  refine integral_congr_ae ?_
  filter_upwards [hM.ae_nonneg] with x hx; simp [sqrtDensity_apply, Real.mul_self_sqrt hx]

/-- For linearly independent jets, the Gram matrix $G(\theta)$ is symmetric positive definite. -/
theorem posDef_jetGram_of_linearIndependent {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) : (jetGram μ f m θ).PosDef := by
  rw [jetGram_def]
  exact Matrix.posDef_gram_of_linearIndependent hli

/-- Induced connection formula: under linear independence of the first `m` jets,
$\nabla^{\mathrm{ind}}_{\partial_\theta} \eta_m = \sum_k \Gamma^{\mathrm{proj}}_k \eta_k$. -/
theorem inducedConnDeriv_eq_sum {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) :
    inducedConnDeriv μ f m θ = ∑ k : Fin m, inducedConnCoeff μ f m θ k • jetTuple μ f m θ k := by
  rw [inducedConnDeriv_def, starProjection_congr_eq (jetSubspace_def μ f m θ),
    Submodule.starProjection_span_range_eq_sum hli]
  simp only [inducedConnCoeff_def]

/-- Row-vector form of the induced connection coefficients:
$v(\theta) G(\theta)^{-1} = \Gamma^{\mathrm{proj}}(\theta)$. -/
theorem vecMul_inv_jetGram_eq_inducedConnCoeff {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) :
    jetAccelVec μ f m θ ᵥ* (jetGram μ f m θ)⁻¹ = inducedConnCoeff μ f m θ := by
  have hsymm : (jetGram μ f m θ)⁻¹.IsSymm := by
    rw [jetGram_def]
    exact Matrix.inv_gram_isSymm_of_linearIndependent hli
  rw [← Matrix.mulVec_transpose, hsymm.eq, inducedConnCoeff_def, Matrix.gramProjCoeff_def,
    jetGram_def, jetAccelVec_def]

/-- Scalar $m = 1$ induced connection coefficient:
$\Gamma^{\mathrm{proj}}_1 = \langle \eta_2, \eta_1 \rangle / \langle \eta_1, \eta_1 \rangle$. -/
theorem inducedConnCoeff_one {μ : Measure Ω} {f : ℝ → Ω → ℝ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f 1 θ)) :
    inducedConnCoeff μ f 1 θ 0 =
      ⟪jetLp μ f 2 θ, jetLp μ f 1 θ⟫_ℝ / ⟪jetLp μ f 1 θ, jetLp μ f 1 θ⟫_ℝ := by
  have hnorm : (Matrix.gram ℝ (jetTuple μ f 1 θ) *ᵥ inducedConnCoeff μ f 1 θ) 0 =
      jetAccelVec μ f 1 θ 0 := by
    rw [inducedConnCoeff_def, jetAccelVec_def]
    exact congrFun (Matrix.gram_mulVec_gramProjCoeff hli (jetLp μ f 2 θ)) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.gram_apply, jetTuple_apply,
    jetAccelVec_apply, Fin.val_zero, zero_add] at hnorm
  have hne : ⟪jetLp μ f 1 θ, jetLp μ f 1 θ⟫_ℝ ≠ 0 := by
    have hdet := (Matrix.posDef_gram_of_linearIndependent hli).det_pos
    rw [Matrix.det_unique, Matrix.gram_apply, jetTuple_apply] at hdet
    simp at hdet
    rw [real_inner_self_eq_norm_sq]
    exact hdet.ne'
  rw [eq_div_iff hne, mul_comm]; exact hnorm

/-- Normal-component characterization of the second fundamental vector:
$\mathrm{II}_m = \eta_{m+1} - \mathrm{Proj}_{\mathcal{T}_m}(\eta_{m+1})$. -/
theorem secondFundVec_eq_sub_starProjection {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) :
    secondFundVec μ f m θ =
      jetLp μ f (m + 1) θ - (jetSubspace μ f m θ).starProjection (jetLp μ f (m + 1) θ) := by
  rw [secondFundVec_def, ← inducedConnDeriv_eq_sum hli, inducedConnDeriv_def]

/-- The second fundamental vector lies in the normal space $\mathcal{T}_m(\theta)^\perp$. -/
theorem secondFundVec_mem_orthogonal {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) :
    secondFundVec μ f m θ ∈ (jetSubspace μ f m θ)ᗮ := by
  rw [secondFundVec_eq_sub_starProjection hli]
  exact (jetSubspace μ f m θ).sub_starProjection_mem_orthogonal (jetLp μ f (m + 1) θ)

/-- Orthogonality of $\mathrm{II}_m$ against every basis jet $\eta_i$ ($1 \le i \le m$). -/
theorem inner_secondFundVec_jetTuple_eq_zero {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) (i : Fin m) :
    ⟪secondFundVec μ f m θ, jetTuple μ f m θ i⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact (secondFundVec_mem_orthogonal hli) (jetTuple μ f m θ i)
    (by rw [jetSubspace_def]; exact Submodule.subset_span ⟨i, rfl⟩)

/-- The curvature span $\mathcal{N}_m(\theta)$ is contained in $\mathcal{T}_m(\theta)^\perp$. -/
theorem curvatureSpan_le_orthogonal {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) :
    curvatureSpan μ f m θ ≤ (jetSubspace μ f m θ)ᗮ := by
  rw [curvatureSpan_def, Submodule.span_singleton_le_iff_mem]
  exact secondFundVec_mem_orthogonal hli

/-- Scalar $m = 1$ second fundamental form:
$\mathrm{II}_1 = \eta_2 - (\langle \eta_2, \eta_1 \rangle / \langle \eta_1, \eta_1 \rangle) \eta_1$.
-/
theorem secondFundVec_one {μ : Measure Ω} {f : ℝ → Ω → ℝ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f 1 θ)) :
    secondFundVec μ f 1 θ =
      jetLp μ f 2 θ -
        (⟪jetLp μ f 2 θ, jetLp μ f 1 θ⟫_ℝ / ⟪jetLp μ f 1 θ, jetLp μ f 1 θ⟫_ℝ) •
          jetLp μ f 1 θ := by
  rw [secondFundVec_def, Fin.sum_univ_one, inducedConnCoeff_one hli, jetTuple_apply]; rfl

end GeometricIdentities

end Papers.arxiv_2509_17886
