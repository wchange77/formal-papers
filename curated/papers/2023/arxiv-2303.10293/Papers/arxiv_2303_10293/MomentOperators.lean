module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Panagiotis Tsiotras,
   "Covariance Steering for Systems Subject to Unknown Parameters", arXiv:2303.10293 (v1),
   https://arxiv.org/abs/2303.10293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_10293.Defs

/-!
# Parameter Monomial Moments and Exact Single-Step Moment Operators

Defines parameter monomial words $P_\alpha = \prod_{r=1}^\ell p_{j_r}$, their raw moments and
cross-covariances, the initial state-parameter moment formulas, and the exact single-step nonlinear
moment propagation operators $(f, g, h)$.

## Main declarations

- `Papers.arxiv_2303_10293.paramWordProd`,
  `Papers.arxiv_2303_10293.paramRawMoment`,
  `Papers.arxiv_2303_10293.paramCrossCov`: parameter monomial products, expectations, and
  cross-covariances.
- `Papers.arxiv_2303_10293.initStateParamMean`,
  `Papers.arxiv_2303_10293.initStateParamCov`,
  `Papers.arxiv_2303_10293.initStateParamCrossCov`: initial state-parameter moment formulas.
- `Papers.arxiv_2303_10293.meanStep`,
  `Papers.arxiv_2303_10293.paramCovStep`,
  `Papers.arxiv_2303_10293.stateCovStep`: exact single-step propagation maps $f$, $h$, and $g$.

## Source correspondence

Formalizes `single_column.tex` (`arXiv:2303.10293v1`):
- Equations (4c)–(4e): `initStateParamMean`, `initStateParamCov`,
  `initStateParamCrossCov`.
- Equations (13)–(15): `meanStep`,
  `stateCovStep`, `paramCovStep`.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2303_10293

/-- Product of unknown parameters $\prod_{r=1}^{\ell} p_{j_r}(\omega)$ indexed by a word
$\alpha = [j_1, \dots, j_\ell]$. -/
def paramWordProd {Ω : Type*} {np : ℕ} (p : Fin np → Ω → ℝ) (α : List (Fin np)) (ω : Ω) : ℝ :=
  (α.map fun j ↦ p j ω).prod

/-- Definitional unfolding of `paramWordProd`. -/
theorem paramWordProd_def {Ω : Type*} {np : ℕ} (p : Fin np → Ω → ℝ) (α : List (Fin np))
    (ω : Ω) : paramWordProd p α ω = (α.map fun j ↦ p j ω).prod := by rfl

@[grind =]
theorem paramWordProd_singleton {Ω : Type*} {np : ℕ} (p : Fin np → Ω → ℝ) (j : Fin np) (ω : Ω) :
    paramWordProd p [j] ω = p j ω := by simp [paramWordProd_def]

@[simp, grind =]
theorem paramWordProd_nil {Ω : Type*} {np : ℕ} (p : Fin np → Ω → ℝ) (ω : Ω) :
    paramWordProd p [] ω = 1 := by rfl

@[simp, grind =]
theorem paramWordProd_cons {Ω : Type*} {np : ℕ} (p : Fin np → Ω → ℝ) (j : Fin np)
    (α : List (Fin np)) (ω : Ω) :
    paramWordProd p (j :: α) ω = p j ω * paramWordProd p α ω := by rfl

@[grind =]
theorem paramWordProd_concat {Ω : Type*} {np : ℕ} (p : Fin np → Ω → ℝ) (α : List (Fin np))
    (j : Fin np) (ω : Ω) :
    paramWordProd p (α ++ [j]) ω = paramWordProd p α ω * p j ω := by simp [paramWordProd]

@[simp, grind =]
theorem paramWordProd_append {Ω : Type*} {np : ℕ} (p : Fin np → Ω → ℝ) (α β : List (Fin np))
    (ω : Ω) :
    paramWordProd p (α ++ β) ω = paramWordProd p α ω * paramWordProd p β ω := by
  simp [paramWordProd]

/-- Known raw parameter moment $\mathbb{E}\left[\prod_{r=1}^{\ell} p_{j_r}\right]$. -/
noncomputable def paramRawMoment {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (α : List (Fin np)) : ℝ :=
  ∫ ω, paramWordProd ens.p α ω ∂ens.prob

/-- Definitional unfolding of `paramRawMoment`. -/
theorem paramRawMoment_def {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (α : List (Fin np)) :
    paramRawMoment ens α = ∫ ω, paramWordProd ens.p α ω ∂ens.prob := by rfl

/-- Known parameter monomial cross-covariance $\Sigma[P_\alpha, P_\beta] =
\mathrm{cov}(P_\alpha, P_\beta)$. -/
noncomputable def paramCrossCov {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (α β : List (Fin np)) : ℝ :=
  cov[paramWordProd ens.p α, paramWordProd ens.p β; ens.prob]

/-- Definitional unfolding of `paramCrossCov`. -/
theorem paramCrossCov_def {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (α β : List (Fin np)) :
    paramCrossCov ens α β = cov[paramWordProd ens.p α, paramWordProd ens.p β; ens.prob] := by rfl

/-- Initial state-parameter cross-moment formula
$\mu[x_0 P_\alpha] = \mu_0 \mathbb{E}[P_\alpha]$. -/
noncomputable def initStateParamMean {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (mu0 : Fin nx → ℝ)
    (α : List (Fin np)) : Fin nx → ℝ :=
  paramRawMoment ens α • mu0

/-- Definitional unfolding of `initStateParamMean`. -/
theorem initStateParamMean_def {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (mu0 : Fin nx → ℝ) (α : List (Fin np)) :
    initStateParamMean ens mu0 α = paramRawMoment ens α • mu0 := by rfl

/-- Initial state-parameter product covariance formula
$\Sigma[x_0 P_\alpha, x_0 P_\beta] = (\Sigma_0 + \mu_0 \mu_0^\top) \mathbb{E}[P_\alpha P_\beta] -
\mu_0 \mu_0^\top \mathbb{E}[P_\alpha] \mathbb{E}[P_\beta]$. -/
noncomputable def initStateParamCov {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (mu0 : Fin nx → ℝ)
    (sigma0 : Matrix (Fin nx) (Fin nx) ℝ) (α β : List (Fin np)) : Matrix (Fin nx) (Fin nx) ℝ :=
  paramRawMoment ens (α ++ β) • ProbabilityTheory.secondMomentMatrix mu0 sigma0 -
    (paramRawMoment ens α * paramRawMoment ens β) • Matrix.vecMulVec mu0 mu0

/-- Definitional unfolding of `initStateParamCov`. -/
theorem initStateParamCov_def {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (mu0 : Fin nx → ℝ)
    (sigma0 : Matrix (Fin nx) (Fin nx) ℝ) (α β : List (Fin np)) :
    initStateParamCov ens mu0 sigma0 α β =
      paramRawMoment ens (α ++ β) • ProbabilityTheory.secondMomentMatrix mu0 sigma0 -
        (paramRawMoment ens α * paramRawMoment ens β) • Matrix.vecMulVec mu0 mu0 := by rfl

/-- Initial state-parameter cross-covariance formula
$\Sigma[x_0 P_\alpha, P_\beta] =
\mu_0 \left(\mathbb{E}[P_\alpha P_\beta] - \mathbb{E}[P_\alpha] \mathbb{E}[P_\beta]\right)$. -/
noncomputable def initStateParamCrossCov {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (mu0 : Fin nx → ℝ)
    (α β : List (Fin np)) : Fin nx → ℝ :=
  (paramRawMoment ens (α ++ β) - paramRawMoment ens α * paramRawMoment ens β) • mu0

/-- Definitional unfolding of `initStateParamCrossCov`. -/
theorem initStateParamCrossCov_def {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (mu0 : Fin nx → ℝ) (α β : List (Fin np)) :
    initStateParamCrossCov ens mu0 α β =
      (paramRawMoment ens (α ++ β) - paramRawMoment ens α * paramRawMoment ens β) • mu0 := by rfl

/-- Deterministic single-step mean propagation map $f$ for $\mu[x_{t+1} P_\alpha]$. -/
def meanStep {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (muCurr : Fin nx → ℝ) (muExt : Fin np → (Fin nx → ℝ))
    (pMomCurr : ℝ) (pMomExt : Fin np → ℝ) : Fin nx → ℝ :=
  (dyn.aBar + dyn.bBar * L) *ᵥ muCurr + pMomCurr • (dyn.bBar *ᵥ v) +
    ∑ j' : Fin np, ((dyn.aTilde j' + dyn.bTilde j' * L) *ᵥ muExt j' +
      pMomExt j' • (dyn.bTilde j' *ᵥ v))

/-- Definitional unfolding of `meanStep`. -/
theorem meanStep_def {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (muCurr : Fin nx → ℝ) (muExt : Fin np → (Fin nx → ℝ))
    (pMomCurr : ℝ) (pMomExt : Fin np → ℝ) :
    meanStep dyn L v muCurr muExt pMomCurr pMomExt =
      (dyn.aBar + dyn.bBar * L) *ᵥ muCurr + pMomCurr • (dyn.bBar *ᵥ v) +
        ∑ j' : Fin np, ((dyn.aTilde j' + dyn.bTilde j' * L) *ᵥ muExt j' +
          pMomExt j' • (dyn.bTilde j' *ᵥ v)) := by rfl

/-- Deterministic single-step state-parameter cross-covariance propagation map $h$ for
$\Sigma[x_{t+1} P_\alpha, P_\beta]$. -/
def paramCovStep {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sigXPCurr : Fin nx → ℝ) (sigXPExt : Fin np → (Fin nx → ℝ))
    (pCovCurr : ℝ) (pCovExt : Fin np → ℝ) : Fin nx → ℝ :=
  (dyn.aBar + dyn.bBar * L) *ᵥ sigXPCurr + pCovCurr • (dyn.bBar *ᵥ v) +
    ∑ i' : Fin np, ((dyn.aTilde i' + dyn.bTilde i' * L) *ᵥ sigXPExt i' +
      pCovExt i' • (dyn.bTilde i' *ᵥ v))

/-- Definitional unfolding of `paramCovStep`. -/
theorem paramCovStep_def {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sigXPCurr : Fin nx → ℝ) (sigXPExt : Fin np → (Fin nx → ℝ))
    (pCovCurr : ℝ) (pCovExt : Fin np → ℝ) :
    paramCovStep dyn L v sigXPCurr sigXPExt pCovCurr pCovExt =
      (dyn.aBar + dyn.bBar * L) *ᵥ sigXPCurr + pCovCurr • (dyn.bBar *ᵥ v) +
        ∑ i' : Fin np, ((dyn.aTilde i' + dyn.bTilde i' * L) *ᵥ sigXPExt i' +
          pCovExt i' • (dyn.bTilde i' *ᵥ v)) := by rfl

/-- Deterministic single-step state-product covariance propagation map $g$ for
$\Sigma[x_{t+1} P_\alpha, x_{t+1} P_\beta]$. -/
def stateCovStep {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sigXXCurr : Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXRight sigXXLeft : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXBoth : Fin np → Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXPCurr : Fin nx → ℝ) (sigXPRight sigXPLeft : Fin np → (Fin nx → ℝ))
    (sigXPBoth : Fin np → Fin np → (Fin nx → ℝ))
    (sigPXCurr : Fin nx → ℝ) (sigPXRight sigPXLeft : Fin np → (Fin nx → ℝ))
    (sigPXBoth : Fin np → Fin np → (Fin nx → ℝ))
    (pCovCurr : ℝ) (pCovRight pCovLeft : Fin np → ℝ) (pCovBoth : Fin np → Fin np → ℝ)
    (pMomCurr : ℝ) (pMomRight pMomLeft : Fin np → ℝ) (pMomBoth : Fin np → Fin np → ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  let a0 := dyn.aBar + dyn.bBar * L
  let aT : Fin np → Matrix (Fin nx) (Fin nx) ℝ := fun i' ↦ dyn.aTilde i' + dyn.bTilde i' * L
  let u0 : Fin nx → ℝ := dyn.bBar *ᵥ v
  let uT : Fin np → (Fin nx → ℝ) := fun i' ↦ dyn.bTilde i' *ᵥ v
  a0 * sigXXCurr * a0ᵀ + a0 * Matrix.vecMulVec sigXPCurr u0 +
    ∑ j' : Fin np,
      (a0 * sigXXRight j' * (aT j')ᵀ + a0 * Matrix.vecMulVec (sigXPRight j') (uT j')) +
    Matrix.vecMulVec u0 sigPXCurr * a0ᵀ + pCovCurr • Matrix.vecMulVec u0 u0 +
    ∑ j' : Fin np,
      (Matrix.vecMulVec u0 (sigPXRight j') * (aT j')ᵀ +
        pCovRight j' • Matrix.vecMulVec u0 (uT j')) +
    pMomCurr • (dyn.dBar * dyn.dBarᵀ) +
    ∑ j' : Fin np, pMomRight j' • (dyn.dBar * (dyn.dTilde j')ᵀ) +
    ∑ i' : Fin np,
      (aT i' * sigXXLeft i' * a0ᵀ + aT i' * Matrix.vecMulVec (sigXPLeft i') u0 +
        ∑ j' : Fin np,
          (aT i' * sigXXBoth i' j' * (aT j')ᵀ +
            aT i' * Matrix.vecMulVec (sigXPBoth i' j') (uT j'))) +
    ∑ i' : Fin np,
      (Matrix.vecMulVec (uT i') (sigPXLeft i') * a0ᵀ +
        pCovLeft i' • Matrix.vecMulVec (uT i') u0 +
        ∑ j' : Fin np,
          (Matrix.vecMulVec (uT i') (sigPXBoth i' j') * (aT j')ᵀ +
            pCovBoth i' j' • Matrix.vecMulVec (uT i') (uT j'))) +
    ∑ i' : Fin np,
      (pMomLeft i' • (dyn.dTilde i' * dyn.dBarᵀ) +
        ∑ j' : Fin np, pMomBoth i' j' • (dyn.dTilde i' * (dyn.dTilde j')ᵀ))

/-- Definitional unfolding of `stateCovStep`. -/
theorem stateCovStep_def {nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (L : Matrix (Fin nu) (Fin nx) ℝ) (v : Fin nu → ℝ)
    (sigXXCurr : Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXRight sigXXLeft : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXXBoth : Fin np → Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (sigXPCurr : Fin nx → ℝ) (sigXPRight sigXPLeft : Fin np → (Fin nx → ℝ))
    (sigXPBoth : Fin np → Fin np → (Fin nx → ℝ))
    (sigPXCurr : Fin nx → ℝ) (sigPXRight sigPXLeft : Fin np → (Fin nx → ℝ))
    (sigPXBoth : Fin np → Fin np → (Fin nx → ℝ))
    (pCovCurr : ℝ) (pCovRight pCovLeft : Fin np → ℝ) (pCovBoth : Fin np → Fin np → ℝ)
    (pMomCurr : ℝ) (pMomRight pMomLeft : Fin np → ℝ) (pMomBoth : Fin np → Fin np → ℝ) :
    stateCovStep dyn L v sigXXCurr sigXXRight sigXXLeft sigXXBoth
      sigXPCurr sigXPRight sigXPLeft sigXPBoth sigPXCurr sigPXRight sigPXLeft sigPXBoth
      pCovCurr pCovRight pCovLeft pCovBoth pMomCurr pMomRight pMomLeft pMomBoth =
      let a0 := dyn.aBar + dyn.bBar * L
      let aT : Fin np → Matrix (Fin nx) (Fin nx) ℝ := fun i' ↦ dyn.aTilde i' + dyn.bTilde i' * L
      let u0 : Fin nx → ℝ := dyn.bBar *ᵥ v
      let uT : Fin np → (Fin nx → ℝ) := fun i' ↦ dyn.bTilde i' *ᵥ v
      a0 * sigXXCurr * a0ᵀ + a0 * Matrix.vecMulVec sigXPCurr u0 +
        ∑ j' : Fin np,
          (a0 * sigXXRight j' * (aT j')ᵀ + a0 * Matrix.vecMulVec (sigXPRight j') (uT j')) +
        Matrix.vecMulVec u0 sigPXCurr * a0ᵀ + pCovCurr • Matrix.vecMulVec u0 u0 +
        ∑ j' : Fin np,
          (Matrix.vecMulVec u0 (sigPXRight j') * (aT j')ᵀ +
            pCovRight j' • Matrix.vecMulVec u0 (uT j')) +
        pMomCurr • (dyn.dBar * dyn.dBarᵀ) +
        ∑ j' : Fin np, pMomRight j' • (dyn.dBar * (dyn.dTilde j')ᵀ) +
        ∑ i' : Fin np,
          (aT i' * sigXXLeft i' * a0ᵀ + aT i' * Matrix.vecMulVec (sigXPLeft i') u0 +
            ∑ j' : Fin np,
              (aT i' * sigXXBoth i' j' * (aT j')ᵀ +
                aT i' * Matrix.vecMulVec (sigXPBoth i' j') (uT j'))) +
        ∑ i' : Fin np,
          (Matrix.vecMulVec (uT i') (sigPXLeft i') * a0ᵀ +
            pCovLeft i' • Matrix.vecMulVec (uT i') u0 +
            ∑ j' : Fin np,
              (Matrix.vecMulVec (uT i') (sigPXBoth i' j') * (aT j')ᵀ +
                pCovBoth i' j' • Matrix.vecMulVec (uT i') (uT j'))) +
        ∑ i' : Fin np,
          (pMomLeft i' • (dyn.dTilde i' * dyn.dBarᵀ) +
            ∑ j' : Fin np, pMomBoth i' j' • (dyn.dTilde i' * (dyn.dTilde j')ᵀ)) := by rfl

end Papers.arxiv_2303_10293
