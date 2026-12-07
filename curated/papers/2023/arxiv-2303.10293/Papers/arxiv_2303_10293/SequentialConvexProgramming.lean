module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Panagiotis Tsiotras,
   "Covariance Steering for Systems Subject to Unknown Parameters", arXiv:2303.10293 (v1),
   https://arxiv.org/abs/2303.10293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_10293.ConvexSubproblemCalculus
public import Papers.arxiv_2303_10293.MomentPropagation
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality

/-!
# Sequential Convex Programming Formulation, Convexity, and Theorem 1

Formulates the deterministic nonconvex nonlinear program (Problem 16) and its convexified
sequential convex programming (SCP) subproblem (Problem 21) as `Optimization.NonlinearProgram`
instances over `DecisionVec N nx nu np`, formalizes Algorithm 1, and proves:

1. **Feasibility & convexity**: exact correspondence between `NonlinearProgram.IsFeasible` and
   `IsFullDeterministicFeasible` (`isFeasible_deterministicNLP_iff`), convexity of the subproblem
   feasible set (`convex_feasibleSet_convexSubproblem`), sufficiency of KKT points for global
   optimality (`isMinOn_convexSubproblem_of_isKKTPoint`), and existence of KKT multipliers at any
   local minimizer via polyhedral Abadie–Farkas duality (`exists_isKKTPoint_of_isLocalMinOn`).
2. **Theorem 1 (`scp_fixedPoint_stationary_and_stochasticFeasible`)**: if a linearization point
   $(\hat{\gamma}^*, \hat{\zeta}^*)$ is a fixed-point KKT solution of Problem (21), then it is a
   KKT stationary point of the deterministic nonconvex Problem (16) and its induced closed-loop
   control policy is feasible for the original stochastic covariance steering problem (Problem 10).

## Main declarations

- `Papers.arxiv_2303_10293.deterministicNLP`: deterministic nonconvex moment program as
  `Optimization.NonlinearProgram`.
- `Papers.arxiv_2303_10293.convexSubproblem`: convexified sequential convex programming
  subproblem with smooth squared proximal penalty as `Optimization.NonlinearProgram`.
- `Papers.arxiv_2303_10293.convexSubproblemUnsquared`: literal Problem (21) with unsquared $\ell_2$
  proximal penalty `convexCostUnsquared` as `Optimization.NonlinearProgram`.
- `Papers.arxiv_2303_10293.isFeasible_deterministicNLP_iff`,
  `Papers.arxiv_2303_10293.isFeasible_convexSubproblem_iff`,
  `Papers.arxiv_2303_10293.convex_feasibleSet_convexSubproblem`,
  `Papers.arxiv_2303_10293.isMinOn_convexSubproblem_of_isKKTPoint`,
  `Papers.arxiv_2303_10293.exists_isKKTPoint_of_isLocalMinOn`.
- `Papers.arxiv_2303_10293.scpPolicyStepDiff`, `Papers.arxiv_2303_10293.IsSCPStep`,
  `Papers.arxiv_2303_10293.IsSCPIterateSequence`, `Papers.arxiv_2303_10293.scpStep`,
  `Papers.arxiv_2303_10293.scpIterate`: Algorithm 1 outer sequential convex programming step
  metric, subproblem-linked relation, and `Option`-valued iterate sequence.
- `Papers.arxiv_2303_10293.pyramid_eq_propagateMoments_of_feasible_same_policy`,
  `Papers.arxiv_2303_10293.eq_packDecision_of_isMinOn_fixedPoint`,
  `Papers.arxiv_2303_10293.isStochasticFeasible_of_convexSubproblem_fixedPoint`,
  `Papers.arxiv_2303_10293.isKKTPoint_convexSubproblem_iff_deterministicNLP`,
  `Papers.arxiv_2303_10293.scp_fixedPoint_stationary_and_stochasticFeasible`,
  `Papers.arxiv_2303_10293.scp_fixedPoint_of_isLocalMinOn`,
  `Papers.arxiv_2303_10293.scp_fixedPoint_of_isMinOn`,
  `Papers.arxiv_2303_10293.scp_fixedPoint_of_isSCPStep`,
  `Papers.arxiv_2303_10293.scp_fixedPoint_of_isSCPIterateSequence`: stationarity transfer
  and stochastic feasibility at sequential convex programming fixed points.

## Source correspondence

Formalizes Section 3.2 of `single_column.tex` (`arXiv:2303.10293v1`):
- Problem (16) (Eqs. 16a–16j, `single_column.tex:210-230`): `deterministicNLP`,
  `isFeasible_deterministicNLP_iff`.
- Problem (21) (Eqs. 21a–21j, `single_column.tex:275-299`): `convexSubproblemUnsquared` (literal
  objective), `convexSubproblem` (smooth squared proximal penalty),
  `isFeasible_convexSubproblem_iff`, `convex_feasibleSet_convexSubproblem`,
  `isMinOn_convexSubproblem_of_isKKTPoint`, `exists_isKKTPoint_of_isLocalMinOn`.
- Algorithm 1: `scpPolicyStepDiff`, `IsSCPStep`, `IsSCPIterateSequence`,
  `scpStep`, `scpIterate`.
- Theorem 1: `isKKTPoint_convexSubproblem_iff_deterministicNLP`,
  `isStochasticFeasible_of_convexSubproblem_fixedPoint`,
  `scp_fixedPoint_stationary_and_stochasticFeasible`,
  `scp_fixedPoint_of_isLocalMinOn`, `scp_fixedPoint_of_isMinOn`,
  `scp_fixedPoint_of_isSCPStep`, `scp_fixedPoint_of_isSCPIterateSequence`.

## Formalization Notes

See `README.md#formalization-notes` (Section 1): Theorem 1 requires squared proximal
regularization (`stageProxPenaltySq`, `convexSubproblem`) rather than the unsquared $\ell_2$
penalty in Eqs. (20) and (21a) (`convexSubproblemUnsquared`), and strictly positive reference
variances `0 < stateChanceRefVar`, `0 < inputChanceRefVar` when chance constraints are present.
-/

public section

open Filter Set
open scoped Topology BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2303_10293

/-! ### 1. Stage-Moment Coordinates and Nonlinear Program Formulations -/

/-- Coordinate index type for a single stage slice `StageMoments N nx np t`. -/
abbrev StageMomentCoord (N nx np : ℕ) (t : Fin (N + 1)) : Type :=
  (WordUpTo np (N - t.val) × Fin nx) ⊕
  (WordUpTo np (N - t.val) × WordUpTo np (N - t.val) × Fin nx × Fin nx) ⊕
  (WordUpTo np (N - t.val) × WordUpTo np (N - t.val) × Fin nx)

/-- Evaluates a `StageMoments N nx np t` record at coordinate `idx : StageMomentCoord N nx np t`. -/
def evalStageMoments {N nx np : ℕ} {t : Fin (N + 1)} (s : StageMoments N nx np t) :
    StageMomentCoord N nx np t → ℝ
  | Sum.inl (α, i) => s.mean α i
  | Sum.inr (Sum.inl (α, β, i, j)) => s.stateCov α β i j
  | Sum.inr (Sum.inr (α, β, i)) => s.paramCov α β i

@[simp, grind =]
theorem evalStageMoments_mean {N nx np : ℕ} {t : Fin (N + 1)} (s : StageMoments N nx np t)
    (α : WordUpTo np (N - t.val)) (i : Fin nx) :
    evalStageMoments s (Sum.inl (α, i)) = s.mean α i := by rfl

@[simp, grind =]
theorem evalStageMoments_stateCov {N nx np : ℕ} {t : Fin (N + 1)} (s : StageMoments N nx np t)
    (α β : WordUpTo np (N - t.val)) (i j : Fin nx) :
    evalStageMoments s (Sum.inr (Sum.inl (α, β, i, j))) = s.stateCov α β i j := by rfl

@[simp, grind =]
theorem evalStageMoments_paramCov {N nx np : ℕ} {t : Fin (N + 1)} (s : StageMoments N nx np t)
    (α β : WordUpTo np (N - t.val)) (i : Fin nx) :
    evalStageMoments s (Sum.inr (Sum.inr (α, β, i))) = s.paramCov α β i := by rfl

/-- Injectivity of `evalStageMoments` on `StageMoments N nx np t`. -/
theorem evalStageMoments_inj {N nx np : ℕ} {t : Fin (N + 1)}
    {s₁ s₂ : StageMoments N nx np t}
    (h : ∀ idx, evalStageMoments s₁ idx = evalStageMoments s₂ idx) : s₁ = s₂ :=
  StageMoments.ext
    (fun α ↦ funext fun i ↦ h (Sum.inl (α, i)))
    (fun α β ↦ Matrix.ext fun i j ↦ h (Sum.inr (Sum.inl (α, β, i, j))))
    (fun α β ↦ funext fun i ↦ h (Sum.inr (Sum.inr (α, β, i))))

private lemma forall_evalStageMoments_eq_iff {N nx np : ℕ} {t : Fin (N + 1)}
    (s₁ s₂ : StageMoments N nx np t) :
    (∀ idx, evalStageMoments s₁ idx = evalStageMoments s₂ idx) ↔ s₁ = s₂ :=
  ⟨evalStageMoments_inj, fun h _ ↦ by rw [h]⟩

private lemma isContinuousAffine_evalStageMoments_unpack {N nx nu np : ℕ} (t : Fin (N + 1))
    (idx : StageMomentCoord N nx np t) :
    IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      evalStageMoments ((unpackPyramid z).stage t) idx) := by
  rcases idx with ⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩
  · simpa only [evalStageMoments_mean, MomentPyramid.stage_mean] using
      isContinuousAffine_mean t α i
  · simpa only [evalStageMoments_stateCov, MomentPyramid.stage_stateCov] using
      isContinuousAffine_stateCov t α β i j
  · simpa only [evalStageMoments_paramCov, MomentPyramid.stage_paramCov] using
      isContinuousAffine_paramCov t α β i

private lemma isContinuousAffine_evalStageMoments {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N nx np : ℕ} {t : Fin (N + 1)} (s : E → StageMoments N nx np t)
    (hm : ∀ α i, IsContinuousAffine (fun z ↦ (s z).mean α i))
    (hs : ∀ α β i j, IsContinuousAffine (fun z ↦ (s z).stateCov α β i j))
    (hp : ∀ α β i, IsContinuousAffine (fun z ↦ (s z).paramCov α β i))
    (idx : StageMomentCoord N nx np t) :
    IsContinuousAffine (fun z ↦ evalStageMoments (s z) idx) := by
  rcases idx with ⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩
  · exact hm α i
  · exact hs α β i j
  · exact hp α β i

private lemma firstOrderAgree_evalStageMoments {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z₀ : E) {N nx np : ℕ} {t : Fin (N + 1)}
    (s₁ s₂ : E → StageMoments N nx np t)
    (hm : ∀ α i, FirstOrderAgree (fun z ↦ (s₁ z).mean α i) (fun z ↦ (s₂ z).mean α i) z₀)
    (hs : ∀ α β i j, FirstOrderAgree
      (fun z ↦ (s₁ z).stateCov α β i j) (fun z ↦ (s₂ z).stateCov α β i j) z₀)
    (hp : ∀ α β i, FirstOrderAgree
      (fun z ↦ (s₁ z).paramCov α β i) (fun z ↦ (s₂ z).paramCov α β i) z₀)
    (idx : StageMomentCoord N nx np t) :
    FirstOrderAgree (fun z ↦ evalStageMoments (s₁ z) idx)
      (fun z ↦ evalStageMoments (s₂ z) idx) z₀ := by
  rcases idx with ⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩
  · exact hm α i
  · exact hs α β i j
  · exact hp α β i

/-- Equality constraint index type for the deterministic and linearized moment programs:
1. Initial moments at $t = 0$ (`StageMomentCoord N nx np 0`),
2. Stage-wise moment propagation across $k = 0, \dots, N - 1$,
3. Terminal mean $\mu[x_N] = \mu_F$,
4. Terminal covariance $\Sigma[x_N, x_N] = \Sigma_F$. -/
abbrev DeterministicEqIdx (N nx np : ℕ) : Type :=
  StageMomentCoord N nx np 0 ⊕
  ((k : Fin N) × StageMomentCoord N nx np k.succ) ⊕
  Fin nx ⊕
  (Fin nx × Fin nx)

/-- Inequality constraint index type for the deterministic and linearized moment programs:
state chance constraints `(ix, k)` and input chance constraints `(iu, k)`. -/
abbrev DeterministicIneqIdx (N Nx Nu : ℕ) : Type :=
  (Fin Nx × Fin N) ⊕ (Fin Nu × Fin N)

/-- Deterministic nonconvex moment program in canonical `Optimization.NonlinearProgram` form over
`DecisionVec N nx nu np`. -/
noncomputable def deterministicNLP {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) :
    Optimization.NonlinearProgram (DecisionVec N nx nu np)
      (DeterministicEqIdx N nx np) (DeterministicIneqIdx N Nx Nu) where
  obj z := deterministicCost spec.cost (unpackPolicy z) (unpackPyramid z)
  eqCon idx z :=
    let pol := unpackPolicy z
    let pyr := unpackPyramid z
    match idx with
    | Sum.inl c =>
        evalStageMoments (pyr.stage 0) c -
          evalStageMoments (initStageMoments ens spec.mu0 spec.sigma0) c
    | Sum.inr (Sum.inl ⟨k, c⟩) =>
        evalStageMoments (pyr.stage k.succ) c -
          evalStageMoments (stepStageMoments spec.dyn ens (pol.gain k) (pol.feedforward k) k
            (pyr.stage k.castSucc)) c
    | Sum.inr (Sum.inr (Sum.inl i)) => pyr.terminalMean i - spec.muF i
    | Sum.inr (Sum.inr (Sum.inr (i, j))) => pyr.terminalCov i j - spec.sigmaF i j
  ineqCon idx z :=
    let pol := unpackPolicy z
    let pyr := unpackPyramid z
    match idx with
    | Sum.inl (ix, k) => -stateChanceCon spec.chance pyr ix k
    | Sum.inr (iu, k) => -inputChanceCon spec.chance pol pyr iu k

@[simp, grind =]
theorem deterministicNLP_obj {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (z : DecisionVec N nx nu np) :
    (deterministicNLP spec ens).obj z =
      deterministicCost spec.cost (unpackPolicy z) (unpackPyramid z) := by rfl

@[simp, grind =]
theorem deterministicNLP_eqCon_init {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (c : StageMomentCoord N nx np 0) (z : DecisionVec N nx nu np) :
    (deterministicNLP spec ens).eqCon (Sum.inl c) z =
      evalStageMoments ((unpackPyramid z).stage 0) c -
        evalStageMoments (initStageMoments ens spec.mu0 spec.sigma0) c := by rfl

@[simp, grind =]
theorem deterministicNLP_eqCon_step {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (k : Fin N) (c : StageMomentCoord N nx np k.succ) (z : DecisionVec N nx nu np) :
    (deterministicNLP spec ens).eqCon (Sum.inr (Sum.inl ⟨k, c⟩)) z =
      evalStageMoments ((unpackPyramid z).stage k.succ) c -
        evalStageMoments (stepStageMoments spec.dyn ens ((unpackPolicy z).gain k)
          ((unpackPolicy z).feedforward k) k ((unpackPyramid z).stage k.castSucc)) c := by rfl

@[simp, grind =]
theorem deterministicNLP_eqCon_terminalMean {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (i : Fin nx) (z : DecisionVec N nx nu np) :
    (deterministicNLP spec ens).eqCon (Sum.inr (Sum.inr (Sum.inl i))) z =
      (unpackPyramid z).terminalMean i - spec.muF i := by rfl

@[simp, grind =]
theorem deterministicNLP_eqCon_terminalCov {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (i j : Fin nx) (z : DecisionVec N nx nu np) :
    (deterministicNLP spec ens).eqCon (Sum.inr (Sum.inr (Sum.inr (i, j)))) z =
      (unpackPyramid z).terminalCov i j - spec.sigmaF i j := by rfl

@[simp, grind =]
theorem deterministicNLP_ineqCon_state {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (ix : Fin Nx) (k : Fin N) (z : DecisionVec N nx nu np) :
    (deterministicNLP spec ens).ineqCon (Sum.inl (ix, k)) z =
      -stateChanceCon spec.chance (unpackPyramid z) ix k := by rfl

@[simp, grind =]
theorem deterministicNLP_ineqCon_input {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (iu : Fin Nu) (k : Fin N) (z : DecisionVec N nx nu np) :
    (deterministicNLP spec ens).ineqCon (Sum.inr (iu, k)) z =
      -inputChanceCon spec.chance (unpackPolicy z) (unpackPyramid z) iu k := by rfl

/-- Convexified sequential convex programming subproblem around linearization point
`(polHat, pyrHat)` with proximal regularization weight `ΔR`, in canonical
`Optimization.NonlinearProgram` form over `DecisionVec N nx nu np`. -/
noncomputable def convexSubproblem {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np) :
    Optimization.NonlinearProgram (DecisionVec N nx nu np)
      (DeterministicEqIdx N nx np) (DeterministicIneqIdx N Nx Nu) where
  obj z := convexCost spec.cost ΔR polHat pyrHat (unpackPolicy z) (unpackPyramid z)
  eqCon idx z :=
    let pol := unpackPolicy z
    let pyr := unpackPyramid z
    match idx with
    | Sum.inl c =>
        evalStageMoments (pyr.stage 0) c -
          evalStageMoments (initStageMoments ens spec.mu0 spec.sigma0) c
    | Sum.inr (Sum.inl ⟨k, c⟩) =>
        evalStageMoments (pyr.stage k.succ) c -
          evalStageMoments (stepStageMomentsLin spec.dyn ens (polHat.gain k)
            (polHat.feedforward k) k (pyrHat.stage k.castSucc) (pyr.stage k.castSucc)
            (pol.gain k) (pol.feedforward k)) c
    | Sum.inr (Sum.inr (Sum.inl i)) => pyr.terminalMean i - spec.muF i
    | Sum.inr (Sum.inr (Sum.inr (i, j))) => pyr.terminalCov i j - spec.sigmaF i j
  ineqCon idx z :=
    let pol := unpackPolicy z
    let pyr := unpackPyramid z
    match idx with
    | Sum.inl (ix, k) => -stateChanceConLin spec.chance pyrHat pyr ix k
    | Sum.inr (iu, k) => -inputChanceConLin spec.chance polHat pyrHat pol pyr iu k

@[simp, grind =]
theorem convexSubproblem_obj {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (z : DecisionVec N nx nu np) :
    (convexSubproblem spec ens ΔR polHat pyrHat).obj z =
      convexCost spec.cost ΔR polHat pyrHat (unpackPolicy z) (unpackPyramid z) := by rfl

/-- Literal Problem (21) from Section 3.2 using the unsquared $\ell_2$ proximal penalty
`convexCostUnsquared`. -/
noncomputable def convexSubproblemUnsquared {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np) :
    Optimization.NonlinearProgram (DecisionVec N nx nu np)
      (DeterministicEqIdx N nx np) (DeterministicIneqIdx N Nx Nu) where
  obj z := convexCostUnsquared spec.cost ΔR polHat pyrHat (unpackPolicy z) (unpackPyramid z)
  eqCon := (convexSubproblem spec ens ΔR polHat pyrHat).eqCon
  ineqCon := (convexSubproblem spec ens ΔR polHat pyrHat).ineqCon

@[simp, grind =]
theorem convexSubproblemUnsquared_obj {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (z : DecisionVec N nx nu np) :
    (convexSubproblemUnsquared spec ens ΔR polHat pyrHat).obj z =
      convexCostUnsquared spec.cost ΔR polHat pyrHat (unpackPolicy z) (unpackPyramid z) := by rfl

/-- Feasibility in `convexSubproblemUnsquared` coincides with feasibility in `convexSubproblem`. -/
theorem isFeasible_convexSubproblemUnsquared_iff {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (z : DecisionVec N nx nu np) :
    (convexSubproblemUnsquared spec ens ΔR polHat pyrHat).IsFeasible z ↔
      (convexSubproblem spec ens ΔR polHat pyrHat).IsFeasible z :=
  show (convexSubproblemUnsquared spec ens ΔR polHat pyrHat).IsFeasible z ↔
      (convexSubproblem spec ens ΔR polHat pyrHat).IsFeasible z from Iff.rfl

/-- Explicit structural characterization of feasibility in `convexSubproblem`. -/
theorem isFeasible_convexSubproblem_iff {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (z : DecisionVec N nx nu np) :
    (convexSubproblem spec ens ΔR polHat pyrHat).IsFeasible z ↔
      let pol := unpackPolicy z
      let pyr := unpackPyramid z
      pyr.stage 0 = initStageMoments ens spec.mu0 spec.sigma0 ∧
      (∀ k : Fin N, pyr.stage k.succ =
        stepStageMomentsLin spec.dyn ens (polHat.gain k) (polHat.feedforward k) k
          (pyrHat.stage k.castSucc) (pyr.stage k.castSucc) (pol.gain k) (pol.feedforward k)) ∧
      (∀ ix k, stateChanceConLin spec.chance pyrHat pyr ix k ≤ 0) ∧
      (∀ iu k, inputChanceConLin spec.chance polHat pyrHat pol pyr iu k ≤ 0) ∧
      pyr.terminalMean = spec.muF ∧ pyr.terminalCov = spec.sigmaF := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  simp only [convexSubproblem, Sum.forall, Sigma.forall, Prod.forall, sub_eq_zero,
    Left.nonneg_neg_iff]
  constructor
  · rintro ⟨⟨h0, hs, htm, htc⟩, hcx, hcu⟩
    refine ⟨evalStageMoments_inj ?_, fun k ↦ evalStageMoments_inj ?_, hcx, hcu,
      funext htm, Matrix.ext htc⟩
    · rintro (⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩)
      · exact h0.1 α i
      · exact h0.2.1 α β i j
      · exact h0.2.2 α β i
    · rintro (⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩)
      · exact (hs k).1 α i
      · exact (hs k).2.1 α β i j
      · exact (hs k).2.2 α β i
  · rintro ⟨h0, hs, hcx, hcu, htm, htc⟩
    exact ⟨⟨⟨fun α i ↦ by simp [h0], fun α β i j ↦ by simp [h0], fun α β i ↦ by simp [h0]⟩,
      fun k ↦ ⟨fun α i ↦ by simp [hs k], fun α β i j ↦ by simp [hs k],
        fun α β i ↦ by simp [hs k]⟩,
      fun i ↦ congr_fun htm i,
      fun i j ↦ congr_fun (congr_fun htc i) j⟩, hcx, hcu⟩

/-- Feasibility in `deterministicNLP` is equivalent to `IsFullDeterministicFeasible`. -/
theorem isFeasible_deterministicNLP_iff {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (z : DecisionVec N nx nu np) :
    (deterministicNLP spec ens).IsFeasible z ↔
      IsFullDeterministicFeasible spec ens (unpackPolicy z) (unpackPyramid z) := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isFullDeterministicFeasible_def]
  simp only [deterministicNLP, Sum.forall, Sigma.forall, Prod.forall, sub_eq_zero,
    Left.nonneg_neg_iff]
  constructor
  · rintro ⟨⟨h0, hs, htm, htc⟩, hcx, hcu⟩
    refine ⟨evalStageMoments_inj ?_, fun k ↦ evalStageMoments_inj ?_, hcx, hcu,
      funext htm, Matrix.ext htc⟩
    · rintro (⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩)
      · exact h0.1 α i
      · exact h0.2.1 α β i j
      · exact h0.2.2 α β i
    · rintro (⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩)
      · exact (hs k).1 α i
      · exact (hs k).2.1 α β i j
      · exact (hs k).2.2 α β i
  · rintro ⟨h0, hs, hcx, hcu, htm, htc⟩
    exact ⟨⟨⟨fun α i ↦ by simp [h0], fun α β i j ↦ by simp [h0], fun α β i ↦ by simp [h0]⟩,
      fun k ↦ ⟨fun α i ↦ by simp [hs k], fun α β i j ↦ by simp [hs k],
        fun α β i ↦ by simp [hs k]⟩,
      fun i ↦ congr_fun htm i,
      fun i j ↦ congr_fun (congr_fun htc i) j⟩, hcx, hcu⟩

/-! ### 2. Convexity, Global Optimality of KKT Points, and Polyhedral KKT Existence -/

private lemma isContinuousAffine_convexSubproblem_eqCon {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (idx : DeterministicEqIdx N nx np) :
    IsContinuousAffine ((convexSubproblem spec ens ΔR polHat pyrHat).eqCon idx) := by
  rcases idx with c | ⟨k, c⟩ | i | ⟨i, j⟩
  · exact (isContinuousAffine_evalStageMoments_unpack 0 c).sub (IsContinuousAffine.const _)
  · have hstep := isContinuousAffine_stepStageMomentsLin spec.dyn ens polHat pyrHat k
    exact (isContinuousAffine_evalStageMoments_unpack k.succ c).sub
      (isContinuousAffine_evalStageMoments _ hstep.1 hstep.2.1 hstep.2.2 c)
  · change IsContinuousAffine (fun z ↦ (unpackPyramid z).terminalMean i - spec.muF i)
    simp only [MomentPyramid.terminalMean_def]
    exact (isContinuousAffine_mean (Fin.last N) (nilWordUpTo np (N - N)) i).sub
      (IsContinuousAffine.const _)
  · change IsContinuousAffine (fun z ↦ (unpackPyramid z).terminalCov i j - spec.sigmaF i j)
    simp only [MomentPyramid.terminalCov_def]
    exact (isContinuousAffine_stateCov (Fin.last N) (nilWordUpTo np (N - N))
      (nilWordUpTo np (N - N)) i j).sub (IsContinuousAffine.const _)

private lemma isContinuousAffine_convexSubproblem_ineqCon {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (idx : DeterministicIneqIdx N Nx Nu) :
    IsContinuousAffine ((convexSubproblem spec ens ΔR polHat pyrHat).ineqCon idx) := by
  rcases idx with ⟨ix, k⟩ | ⟨iu, k⟩
  · exact (isContinuousAffine_stateChanceConLin spec.chance pyrHat ix k).neg
  · exact (isContinuousAffine_inputChanceConLin spec.chance polHat pyrHat iu k).neg

/-- The feasible set of `convexSubproblem` is a convex subset of `DecisionVec N nx nu np`. -/
theorem convex_feasibleSet_convexSubproblem {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np) :
    Convex ℝ (convexSubproblem spec ens ΔR polHat pyrHat).feasibleSet := by
  let P := convexSubproblem spec ens ΔR polHat pyrHat
  have hconv_eq : ∀ i, Convex ℝ {z | P.eqCon i z = 0} := fun i ↦ by
    rcases isContinuousAffine_convexSubproblem_eqCon spec ens ΔR polHat pyrHat i with ⟨ℓ, c, h⟩
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [h] at hx hy ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * ℓ x + b * ℓ y + c
        = a * (ℓ x + c) + b * (ℓ y + c) + (1 - (a + b)) * c := by ring
      _ = 0 := by rw [hx, hy, hab]; ring
  have hconv_ineq : ∀ j, Convex ℝ {z | 0 ≤ P.ineqCon j z} := fun j ↦ by
    rcases isContinuousAffine_convexSubproblem_ineqCon spec ens ΔR polHat pyrHat j with ⟨ℓ, c, h⟩
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [h] at hx hy ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : 0 ≤ a * (ℓ x + c) := mul_nonneg ha hx
    have h2 : 0 ≤ b * (ℓ y + c) := mul_nonneg hb hy
    calc 0 ≤ a * (ℓ x + c) + b * (ℓ y + c) := add_nonneg h1 h2
      _ = a * ℓ x + b * ℓ y + (a + b) * c := by ring
      _ = a * ℓ x + b * ℓ y + c := by rw [hab, one_mul]
  have hset : P.feasibleSet =
      (⋂ i, {z | P.eqCon i z = 0}) ∩ (⋂ j, {z | 0 ≤ P.ineqCon j z}) := by
    ext z
    simp [P, Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff]
  rw [hset]
  exact (convex_iInter hconv_eq).inter (convex_iInter hconv_ineq)

private lemma convexOn_sub_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hconv : ConvexOn ℝ Set.univ F) {z y : E} (hdiff : DifferentiableAt ℝ F z) :
    fderiv ℝ F z (y - z) ≤ F y - F z := by
  let d := y - z
  have hderiv : HasDerivAt (fun t : ℝ ↦ F (z + t • d)) (fderiv ℝ F z d) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
    have hfd : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • d) := by
      simpa using hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (F (z + t • d) - F z)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ F z d)) := by
    have hts := hderiv.tendsto_slope_zero_right
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using hts
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (F (z + t • d) - F z) ≤ F y - F z := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : z + t • d = (1 - t) • z + t • y := by
      simp only [d]; module
    have hineq := hconv.2 (Set.mem_univ z) (Set.mem_univ y)
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hineq
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  exact le_of_tendsto hslope hle

/-- Every KKT point of `convexSubproblem` is a global minimizer on its feasible set whenever
`Q.PosSemidef`, `R.PosSemidef` (in particular `R.PosDef`), and `0 ≤ ΔR`. -/
theorem isMinOn_convexSubproblem_of_isKKTPoint {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (hreg : spec.IsRegular) (ens : StochasticSteeringEnsemble Ω N nx nw np)
    {ΔR : ℝ} (hΔ : 0 ≤ ΔR)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    {z : DecisionVec N nx nu np}
    {μ : DeterministicEqIdx N nx np → ℝ} {lam : DeterministicIneqIdx N Nx Nu → ℝ}
    (hkkt : (convexSubproblem spec ens ΔR polHat pyrHat).IsKKTPoint z μ lam) :
    IsMinOn (convexSubproblem spec ens ΔR polHat pyrHat).obj
      (convexSubproblem spec ens ΔR polHat pyrHat).feasibleSet z := by
  let P := convexSubproblem spec ens ΔR polHat pyrHat
  have hconv : ConvexOn ℝ Set.univ P.obj :=
    convexOn_convexCost spec.cost (spec.isRegular_iff.mp hreg).2.2.1
      (spec.isRegular_iff.mp hreg).2.2.2.1.posSemidef hΔ polHat pyrHat
  have hdiff : DifferentiableAt ℝ P.obj z :=
    differentiableAt_convexCost spec.cost ΔR polHat pyrHat z
  change ∀ y ∈ P.feasibleSet, P.obj z ≤ P.obj y
  intro y hy
  have hsub : fderiv ℝ P.obj z (y - z) ≤ P.obj y - P.obj z :=
    convexOn_sub_fderiv hconv hdiff
  have hstat : fderiv ℝ P.obj z =
      (∑ i, μ i • fderiv ℝ (P.eqCon i) z) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) z) := by
    have hs : fderiv ℝ P.obj z - ∑ i, μ i • fderiv ℝ (P.eqCon i) z -
        ∑ j, lam j • fderiv ℝ (P.ineqCon j) z = 0 := hkkt.stationarity
    rw [sub_eq_zero] at hs
    rw [← sub_add_cancel (fderiv ℝ P.obj z) (∑ i, μ i • fderiv ℝ (P.eqCon i) z), hs, add_comm]
  have heq0 : ∀ i, fderiv ℝ (P.eqCon i) z (y - z) = 0 := fun i ↦ by
    have haff := isContinuousAffine_convexSubproblem_eqCon spec ens ΔR polHat pyrHat i
    rw [← haff.sub_eq_fderiv z y, hy.1 i, hkkt.1.1 i, sub_zero]
  have hineq0 : ∀ j, 0 ≤ lam j * fderiv ℝ (P.ineqCon j) z (y - z) := fun j ↦ by
    have haff := isContinuousAffine_convexSubproblem_ineqCon spec ens ΔR polHat pyrHat j
    rw [← haff.sub_eq_fderiv z y, mul_sub, hkkt.compl_slackness j, sub_zero]
    exact mul_nonneg (hkkt.2.1 j) (hy.2 j)
  have hfd_nonneg : 0 ≤ fderiv ℝ P.obj z (y - z) := by
    rw [hstat, add_apply, sum_apply, sum_apply]
    simp only [smul_apply, smul_eq_mul, heq0, mul_zero, Finset.sum_const_zero, zero_add]
    exact Finset.sum_nonneg fun j _ ↦ hineq0 j
  linarith

/-- Any local (or global) minimizer of `convexSubproblem` admits KKT multipliers `(μ, lam)`,
established via polyhedral Abadie–Farkas duality without requiring LICQ. -/
theorem exists_isKKTPoint_of_isLocalMinOn {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    {z : DecisionVec N nx nu np}
    (hfeas : (convexSubproblem spec ens ΔR polHat pyrHat).IsFeasible z)
    (hmin : IsLocalMinOn (convexSubproblem spec ens ΔR polHat pyrHat).obj
      (convexSubproblem spec ens ΔR polHat pyrHat).feasibleSet z) :
    ∃ (μ : DeterministicEqIdx N nx np → ℝ) (lam : DeterministicIneqIdx N Nx Nu → ℝ),
      (convexSubproblem spec ens ΔR polHat pyrHat).IsKKTPoint z μ lam := by
  let P := convexSubproblem spec ens ΔR polHat pyrHat
  have hobj_diff : DifferentiableAt ℝ P.obj z :=
    differentiableAt_convexCost spec.cost ΔR polHat pyrHat z
  let g : DecisionVec N nx nu np := (InnerProductSpace.toDual ℝ (DecisionVec N nx nu np)).symm
    (fderiv ℝ P.obj z)
  have hgrad : HasGradientAt P.obj g z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : (InnerProductSpace.toDual ℝ (DecisionVec N nx nu np)) g = fderiv ℝ P.obj z := by
      simp [g]
    rw [hdual]
    exact hobj_diff.hasFDerivAt
  let c : (DeterministicEqIdx N nx np ⊕ DeterministicEqIdx N nx np) ⊕
      DeterministicIneqIdx N Nx Nu → DecisionVec N nx nu np :=
    Sum.elim
      (Sum.elim
        (fun i ↦ (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (P.eqCon i) z))
        (fun i ↦ -(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (P.eqCon i) z)))
      (fun j ↦ -(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (P.ineqCon j) z))
  let d : (DeterministicEqIdx N nx np ⊕ DeterministicEqIdx N nx np) ⊕
      DeterministicIneqIdx N Nx Nu → ℝ :=
    Sum.elim
      (Sum.elim
        (fun i ↦ ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (P.eqCon i) z), z⟫_ℝ -
          P.eqCon i z)
        (fun i ↦ ⟪-(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (P.eqCon i) z), z⟫_ℝ +
          P.eqCon i z))
      (fun j ↦ ⟪-(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (P.ineqCon j) z), z⟫_ℝ +
        P.ineqCon j z)
  have hc_inner : ∀ k y, ⟪c k, y⟫_ℝ - d k =
      Sum.elim (Sum.elim (fun i ↦ P.eqCon i y) (fun i ↦ -P.eqCon i y))
        (fun j ↦ -P.ineqCon j y) k := by
    rintro ((i | i) | j) y
    · have haff := isContinuousAffine_convexSubproblem_eqCon spec ens ΔR polHat pyrHat i
      have hfd := haff.sub_eq_fderiv z y
      have hin : ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (P.eqCon i) z), y - z⟫_ℝ =
          fderiv ℝ (P.eqCon i) z (y - z) := by simp
      rw [inner_sub_right] at hin
      dsimp only [c, d, Sum.elim_inl]
      linarith
    · have haff := isContinuousAffine_convexSubproblem_eqCon spec ens ΔR polHat pyrHat i
      have hfd := haff.sub_eq_fderiv z y
      have hin : ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (P.eqCon i) z), y - z⟫_ℝ =
          fderiv ℝ (P.eqCon i) z (y - z) := by simp
      rw [inner_sub_right] at hin
      dsimp only [c, d, Sum.elim_inl, Sum.elim_inr]
      rw [inner_neg_left, inner_neg_left]
      linarith
    · have haff := isContinuousAffine_convexSubproblem_ineqCon spec ens ΔR polHat pyrHat j
      have hfd := haff.sub_eq_fderiv z y
      have hin : ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (P.ineqCon j) z), y - z⟫_ℝ =
          fderiv ℝ (P.ineqCon j) z (y - z) := by simp
      rw [inner_sub_right] at hin
      dsimp only [c, d, Sum.elim_inr]
      rw [inner_neg_left, inner_neg_left]
      linarith
  have hfeas_eq : P.feasibleSet =
      Set.univ ∩ {y | ∀ k, ⟪c k, y⟫_ℝ ≤ d k} := by
    ext y
    simp only [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff, Set.univ_inter, Set.mem_ofPred_eq]
    have hiff : (∀ k, ⟪c k, y⟫_ℝ ≤ d k) ↔
        (∀ i, P.eqCon i y ≤ 0) ∧ (∀ i, -P.eqCon i y ≤ 0) ∧ (∀ j, -P.ineqCon j y ≤ 0) := by
      have h1 : ∀ k, ⟪c k, y⟫_ℝ ≤ d k ↔ ⟪c k, y⟫_ℝ - d k ≤ 0 := fun k ↦ sub_nonpos.symm
      simp only [h1, hc_inner, Sum.forall, Sum.elim_inl, Sum.elim_inr, and_assoc]
    rw [hiff]
    constructor
    · rintro ⟨heq, hineq⟩
      exact ⟨fun i ↦ (heq i).le, fun i ↦ by rw [heq i, neg_zero], fun j ↦ neg_nonpos.2 (hineq j)⟩
    · rintro ⟨hle, hge, hineq⟩
      exact ⟨fun i ↦ le_antisymm (hle i) (neg_nonpos.1 (hge i)), fun j ↦ neg_nonpos.1 (hineq j)⟩
  have hz_mem : z ∈ Set.univ ∩ {y | ∀ k, ⟪c k, y⟫_ℝ ≤ d k} := by
    rwa [← hfeas_eq]
  have hmin_poly : IsLocalMinOn P.obj (Set.univ ∩ {y | ∀ k, ⟪c k, y⟫_ℝ ≤ d k}) z := by
    rwa [← hfeas_eq]
  obtain ⟨ν, hν_nonneg, hν_comp, hvi, _⟩ :=
    VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron
      TauCeti.isConvexPolyhedron_univ c d hz_mem hmin_poly hgrad
  let μ : DeterministicEqIdx N nx np → ℝ := fun i ↦
    ν (Sum.inl (Sum.inr i)) - ν (Sum.inl (Sum.inl i))
  let lam : DeterministicIneqIdx N Nx Nu → ℝ := fun j ↦ ν (Sum.inr j)
  refine ⟨μ, lam, hfeas, fun j ↦ hν_nonneg (Sum.inr j), fun j ↦ ?_, ?_⟩
  · have hc := hν_comp (Sum.inr j)
    rw [hc_inner (Sum.inr j) z] at hc
    simpa [lam, mul_neg] using hc
  · have hzero_vec : g + ∑ k, ν k • c k = 0 := by
      have h1 := hvi (z + (g + ∑ k, ν k • c k)) trivial
      have h2 := hvi (z - (g + ∑ k, ν k • c k)) trivial
      rw [add_sub_cancel_left] at h1
      rw [sub_sub_cancel_left, inner_neg_right, neg_nonneg] at h2
      exact inner_self_eq_zero.1 (le_antisymm h2 h1)
    have hdual_zero := congr_arg (InnerProductSpace.toDual ℝ (DecisionVec N nx nu np)) hzero_vec
    rw [map_zero, map_add, map_sum] at hdual_zero
    have hg_dual : (InnerProductSpace.toDual ℝ (DecisionVec N nx nu np)) g = fderiv ℝ P.obj z := by
      simp [g]
    have hsum_dual :
        (∑ k, (InnerProductSpace.toDual ℝ (DecisionVec N nx nu np)) (ν k • c k)) =
          -(∑ i, μ i • fderiv ℝ (P.eqCon i) z) - (∑ j, lam j • fderiv ℝ (P.ineqCon j) z) := by
      simp only [map_smul, Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr, map_neg]
      simp only [LinearIsometryEquiv.apply_symm_apply]
      simp only [μ, lam, sub_smul, smul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      abel_nf
    rw [hg_dual, hsum_dual] at hdual_zero
    simpa [sub_eq_add_neg, add_assoc] using hdual_zero

/-! ### 3. Sequential Convex Programming Iteration and Fixed-Point Guarantees -/

/-- Policy increment metric $\sum_{k=0}^{N-1} (\|v_k - \hat{v}_k\|_2 +
\|\mathrm{vec}(L_k - \hat{L}_k)\|_2)$ governing the stopping criterion of Algorithm 1. -/
noncomputable def scpPolicyStepDiff {N nx nu : ℕ}
    (pol polHat : AffineFeedbackPolicy N nx nu) : ℝ :=
  ∑ k : Fin N,
    (√(∑ i : Fin nu, (pol.feedforward k i - polHat.feedforward k i) ^ 2) +
      √(∑ i : Fin nu, ∑ j : Fin nx, (pol.gain k i j - polHat.gain k i j) ^ 2))

/-- Definitional unfolding of `scpPolicyStepDiff`. -/
theorem scpPolicyStepDiff_def {N nx nu : ℕ}
    (pol polHat : AffineFeedbackPolicy N nx nu) :
    scpPolicyStepDiff pol polHat = ∑ k : Fin N,
      (√(∑ i : Fin nu, (pol.feedforward k i - polHat.feedforward k i) ^ 2) +
        √(∑ i : Fin nu, ∑ j : Fin nx, (pol.gain k i j - polHat.gain k i j) ^ 2)) := by rfl

/-- `scpPolicyStepDiff` is always nonnegative. -/
theorem scpPolicyStepDiff_nonneg {N nx nu : ℕ}
    (pol polHat : AffineFeedbackPolicy N nx nu) :
    0 ≤ scpPolicyStepDiff pol polHat := by
  rw [scpPolicyStepDiff_def]
  exact Finset.sum_nonneg fun k _ ↦ by positivity

@[simp, grind =]
theorem scpPolicyStepDiff_self {N nx nu : ℕ} (pol : AffineFeedbackPolicy N nx nu) :
    scpPolicyStepDiff pol pol = 0 := by
  simp [scpPolicyStepDiff_def pol pol]

/-- `scpPolicyStepDiff pol polHat = 0` if and only if `pol = polHat`. -/
theorem scpPolicyStepDiff_eq_zero_iff {N nx nu : ℕ}
    (pol polHat : AffineFeedbackPolicy N nx nu) :
    scpPolicyStepDiff pol polHat = 0 ↔ pol = polHat := by
  constructor
  · intro h
    rw [scpPolicyStepDiff_def, Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by positivity)] at h
    refine AffineFeedbackPolicy.ext_fields ?_ ?_
    · ext k i j
      have hk := h k (Finset.mem_univ k)
      have hgn : √(∑ i' : Fin nu, ∑ j' : Fin nx, (pol.gain k i' j' - polHat.gain k i' j') ^ 2) =
          0 := by
        linarith [Real.sqrt_nonneg
          (∑ i' : Fin nu, (pol.feedforward k i' - polHat.feedforward k i') ^ 2),
          Real.sqrt_nonneg
            (∑ i' : Fin nu, ∑ j' : Fin nx, (pol.gain k i' j' - polHat.gain k i' j') ^ 2)]
      rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ sq_nonneg _),
        Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ sq_nonneg _)] at hgn
      have hi := hgn i (Finset.mem_univ i)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg _)] at hi
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hi j (Finset.mem_univ j)))
    · ext k i
      have hk := h k (Finset.mem_univ k)
      have hff : √(∑ i' : Fin nu, (pol.feedforward k i' - polHat.feedforward k i') ^ 2) = 0 := by
        linarith [Real.sqrt_nonneg
          (∑ i' : Fin nu, (pol.feedforward k i' - polHat.feedforward k i') ^ 2),
          Real.sqrt_nonneg
            (∑ i' : Fin nu, ∑ j' : Fin nx, (pol.gain k i' j' - polHat.gain k i' j') ^ 2)]
      rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun i' _ ↦ sq_nonneg _),
        Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦ sq_nonneg _)] at hff
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hff i (Finset.mem_univ i)))
  · rintro rfl
    exact scpPolicyStepDiff_self pol

/-- Whenever `z` is feasible for `convexSubproblem spec ens ΔR polHat pyrHat` and its policy
component equals `polHat`, its moment pyramid coincides with `propagateMoments spec ens polHat`
independently of `pyrHat`. -/
theorem pyramid_eq_propagateMoments_of_feasible_same_policy {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    {z : DecisionVec N nx nu np}
    (hfeas : (convexSubproblem spec ens ΔR polHat pyrHat).IsFeasible z)
    (hpol : unpackPolicy z = polHat) :
    unpackPyramid z = propagateMoments spec ens polHat := by
  rw [isFeasible_convexSubproblem_iff] at hfeas
  rcases hfeas with ⟨h0, hs, _, _, _, _⟩
  have hst : ∀ t : Fin (N + 1),
      (unpackPyramid z).stage t = (propagateMoments spec ens polHat).stage t := by
    refine Fin.induction (by simpa using h0) fun k ih ↦ ?_
    have hsk := hs k
    rw [hpol] at hsk
    rw [hsk, stepStageMomentsLin_eq_stepStageMoments_of_eq, ih, propagateMoments_stage_succ]
  exact MomentPyramid.ext
    (fun t α ↦ by rw [← MomentPyramid.stage_mean, ← MomentPyramid.stage_mean, hst t])
    (fun t α β ↦ by rw [← MomentPyramid.stage_stateCov, ← MomentPyramid.stage_stateCov, hst t])
    (fun t α β ↦ by rw [← MomentPyramid.stage_paramCov, ← MomentPyramid.stage_paramCov, hst t])

/-- When `0 < ΔR` on a regular problem, any feasible global minimizer `z` of
`convexSubproblem spec ens ΔR polStar (propagateMoments spec ens polStar)` at a fixed point
`packDecision polStar (propagateMoments spec ens polStar)` must equal that fixed point. -/
theorem eq_packDecision_of_isMinOn_fixedPoint {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (hreg : spec.IsRegular) (ens : StochasticSteeringEnsemble Ω N nx nw np)
    {ΔR : ℝ} (hΔ : 0 < ΔR) (polStar : AffineFeedbackPolicy N nx nu)
    (hfeas0 : (convexSubproblem spec ens ΔR polStar
      (propagateMoments spec ens polStar)).IsFeasible
        (packDecision polStar (propagateMoments spec ens polStar)))
    (hmin0 : IsMinOn (convexSubproblem spec ens ΔR polStar
      (propagateMoments spec ens polStar)).obj
      (convexSubproblem spec ens ΔR polStar
        (propagateMoments spec ens polStar)).feasibleSet
      (packDecision polStar (propagateMoments spec ens polStar)))
    {z : DecisionVec N nx nu np}
    (hfeas : (convexSubproblem spec ens ΔR polStar
      (propagateMoments spec ens polStar)).IsFeasible z)
    (hmin : IsMinOn (convexSubproblem spec ens ΔR polStar
      (propagateMoments spec ens polStar)).obj
      (convexSubproblem spec ens ΔR polStar
        (propagateMoments spec ens polStar)).feasibleSet z) :
    z = packDecision polStar (propagateMoments spec ens polStar) := by
  let pyrStar := propagateMoments spec ens polStar
  let z0 := packDecision polStar pyrStar
  let P := convexSubproblem spec ens ΔR polStar pyrStar
  let F0 : DecisionVec N nx nu np → ℝ := fun w ↦
    convexCost spec.cost 0 polStar pyrStar (unpackPolicy w) (unpackPyramid w)
  have hconvF0 : ConvexOn ℝ Set.univ F0 :=
    convexOn_convexCost spec.cost (spec.isRegular_iff.mp hreg).2.2.1
      (spec.isRegular_iff.mp hreg).2.2.2.1.posSemidef le_rfl polStar pyrStar
  have hP_split : ∀ w, P.obj w = F0 w +
      ∑ k : Fin N, stageProxPenaltySq ΔR polStar (unpackPolicy w) k := by
    intro w
    simp only [P, convexSubproblem_obj, F0, convexCost_def, stageProxPenaltySq_def, zero_mul,
      add_zero, Finset.sum_add_distrib]
  have hpen0 : (∑ k : Fin N, stageProxPenaltySq ΔR polStar (unpackPolicy z0) k) = 0 := by
    simp [z0]
  have hobj_eq : P.obj z = P.obj z0 := le_antisymm (hmin hfeas0) (hmin0 hfeas)
  let zMid : DecisionVec N nx nu np := (1 / 2 : ℝ) • z0 + (1 / 2 : ℝ) • z
  have hzMid_mem : zMid ∈ P.feasibleSet :=
    convex_feasibleSet_convexSubproblem spec ens ΔR polStar pyrStar hfeas0 hfeas
      (by norm_num) (by norm_num) (by norm_num)
  have hmin_mid : P.obj z0 ≤ P.obj zMid := hmin0 hzMid_mem
  have hconv_ineq : F0 zMid ≤ (1 / 2 : ℝ) * F0 z0 + (1 / 2 : ℝ) * F0 z := by
    have hcv : F0 ((1 / 2 : ℝ) • z0 + (1 / 2 : ℝ) • z) ≤
        (1 / 2 : ℝ) • F0 z0 + (1 / 2 : ℝ) • F0 z :=
      hconvF0.2 (Set.mem_univ z0) (Set.mem_univ z) (by norm_num) (by norm_num) (by norm_num)
    simpa only [smul_eq_mul] using hcv
  have hpen_mid : (∑ k : Fin N, stageProxPenaltySq ΔR polStar (unpackPolicy zMid) k) =
      (1 / 4 : ℝ) * (∑ k : Fin N, stageProxPenaltySq ΔR polStar (unpackPolicy z) k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hunp : unpackPolicy zMid = (1 / 2 : ℝ) • polStar + (1 / 2 : ℝ) • unpackPolicy z := by
      simp [zMid, z0, unpackPolicy_add, unpackPolicy_smul]
    rw [hunp]
    simp only [stageProxPenaltySq_def, AffineFeedbackPolicy.add_feedforward,
      AffineFeedbackPolicy.smul_feedforward, AffineFeedbackPolicy.add_gain,
      AffineFeedbackPolicy.smul_gain, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.smul_apply]
    have hsum1 : (∑ i : Fin nu, ((1 / 2 : ℝ) * polStar.feedforward k i +
        (1 / 2 : ℝ) * (unpackPolicy z).feedforward k i - polStar.feedforward k i) ^ 2) =
        (1 / 4 : ℝ) * ∑ i : Fin nu,
          ((unpackPolicy z).feedforward k i - polStar.feedforward k i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum2 : (∑ i : Fin nu, ∑ j : Fin nx, ((1 / 2 : ℝ) * polStar.gain k i j +
        (1 / 2 : ℝ) * (unpackPolicy z).gain k i j - polStar.gain k i j) ^ 2) =
        (1 / 4 : ℝ) * ∑ i : Fin nu, ∑ j : Fin nx,
          ((unpackPolicy z).gain k i j - polStar.gain k i j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum1, hsum2]
    ring
  have hpen_nonneg : 0 ≤ ∑ k : Fin N, stageProxPenaltySq ΔR polStar (unpackPolicy z) k :=
    Finset.sum_nonneg fun k _ ↦ by
      rw [stageProxPenaltySq_def]
      exact mul_nonneg hΔ.le (add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hpen_zero : (∑ k : Fin N, stageProxPenaltySq ΔR polStar (unpackPolicy z) k) = 0 := by
    have h1 : P.obj z0 = F0 z0 := by rw [hP_split, hpen0, add_zero]
    have h2 : P.obj z = F0 z + ∑ k : Fin N, stageProxPenaltySq ΔR polStar (unpackPolicy z) k :=
      hP_split z
    have h3 : P.obj zMid = F0 zMid +
        (1 / 4 : ℝ) * ∑ k : Fin N, stageProxPenaltySq ΔR polStar (unpackPolicy z) k := by
      rw [hP_split, hpen_mid]
    linarith
  have hpol_eq : unpackPolicy z = polStar := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by
      rw [stageProxPenaltySq_def]
      exact mul_nonneg hΔ.le (add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))] at hpen_zero
    refine AffineFeedbackPolicy.ext_fields ?_ ?_
    · ext k i j
      have hk := hpen_zero k (Finset.mem_univ k)
      rw [stageProxPenaltySq_def, mul_eq_zero] at hk
      rcases hk with hΔ0 | hsum
      · exact absurd hΔ0 hΔ.ne'
      · have hgn : (∑ i' : Fin nu, ∑ j' : Fin nx,
            ((unpackPolicy z).gain k i' j' - polStar.gain k i' j') ^ 2) = 0 := by
          linarith [Finset.sum_nonneg (s := Finset.univ)
            fun i' _ ↦ sq_nonneg ((unpackPolicy z).feedforward k i' - polStar.feedforward k i'),
            Finset.sum_nonneg (s := Finset.univ) fun i' _ ↦ Finset.sum_nonneg (s := Finset.univ)
              fun j' _ ↦ sq_nonneg ((unpackPolicy z).gain k i' j' - polStar.gain k i' j')]
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦
            Finset.sum_nonneg fun j' _ ↦ sq_nonneg _)] at hgn
        have hi := hgn i (Finset.mem_univ i)
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg _)] at hi
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hi j (Finset.mem_univ j)))
    · ext k i
      have hk := hpen_zero k (Finset.mem_univ k)
      rw [stageProxPenaltySq_def, mul_eq_zero] at hk
      rcases hk with hΔ0 | hsum
      · exact absurd hΔ0 hΔ.ne'
      · have hff : (∑ i' : Fin nu,
            ((unpackPolicy z).feedforward k i' - polStar.feedforward k i') ^ 2) = 0 := by
          linarith [Finset.sum_nonneg (s := Finset.univ)
            fun i' _ ↦ sq_nonneg ((unpackPolicy z).feedforward k i' - polStar.feedforward k i'),
            Finset.sum_nonneg (s := Finset.univ) fun i' _ ↦ Finset.sum_nonneg (s := Finset.univ)
              fun j' _ ↦ sq_nonneg ((unpackPolicy z).gain k i' j' - polStar.gain k i' j')]
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦ sq_nonneg _)] at hff
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hff i (Finset.mem_univ i)))
  have hpyr_eq : unpackPyramid z = pyrStar :=
    pyramid_eq_propagateMoments_of_feasible_same_policy spec ens ΔR polStar pyrStar hfeas hpol_eq
  calc z
      = packDecision (unpackPolicy z) (unpackPyramid z) := (packDecision_unpack z).symm
    _ = packDecision polStar pyrStar := by rw [hpol_eq, hpyr_eq]

/-- Relational step predicate for Algorithm 1: `prev.2` is the propagated
moment pyramid at `prev.1`, `z` is a feasible global minimizer of `convexSubproblem spec ens ΔR
prev.1 prev.2`, and `next` updates the policy to `unpackPolicy z` paired with its exact propagated
moments `propagateMoments spec ens (unpackPolicy z)`. -/
def IsSCPStep {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (prev next : AffineFeedbackPolicy N nx nu × MomentPyramid N nx np) : Prop :=
  prev.2 = propagateMoments spec ens prev.1 ∧
  ∃ z : DecisionVec N nx nu np,
    (convexSubproblem spec ens ΔR prev.1 prev.2).IsFeasible z ∧
    IsMinOn (convexSubproblem spec ens ΔR prev.1 prev.2).obj
      (convexSubproblem spec ens ΔR prev.1 prev.2).feasibleSet z ∧
    next = (unpackPolicy z, propagateMoments spec ens (unpackPolicy z))

/-- Definitional unfolding of `IsSCPStep`. -/
theorem isSCPStep_def {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (prev next : AffineFeedbackPolicy N nx nu × MomentPyramid N nx np) :
    IsSCPStep spec ens ΔR prev next =
      (prev.2 = propagateMoments spec ens prev.1 ∧
      ∃ z : DecisionVec N nx nu np,
        (convexSubproblem spec ens ΔR prev.1 prev.2).IsFeasible z ∧
        IsMinOn (convexSubproblem spec ens ΔR prev.1 prev.2).obj
          (convexSubproblem spec ens ΔR prev.1 prev.2).feasibleSet z ∧
        next = (unpackPolicy z, propagateMoments spec ens (unpackPolicy z))) := by rfl

/-- Outer iteration sequence predicate for Algorithm 1 with proximal weight
`ΔR`, stopping tolerance `ε`, and initial policy `pol₀`: starts at `(pol₀, propagateMoments spec
ens pol₀)`, solves `convexSubproblem` via `IsSCPStep` until `scpPolicyStepDiff < ε` triggers,
and remains constant thereafter. -/
def IsSCPIterateSequence {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR ε : ℝ)
    (pol₀ : AffineFeedbackPolicy N nx nu)
    (seq : ℕ → AffineFeedbackPolicy N nx nu × MomentPyramid N nx np) : Prop :=
  seq 0 = (pol₀, propagateMoments spec ens pol₀) ∧
  ∀ n : ℕ,
    if ∃ k : ℕ, k < n ∧ scpPolicyStepDiff (seq (k + 1)).1 (seq k).1 < ε then
      seq (n + 1) = seq n
    else
      IsSCPStep spec ens ΔR (seq n) (seq (n + 1))

/-- Every iterate in an `IsSCPIterateSequence` pairs its policy with `propagateMoments`. -/
theorem isSCPIterateSequence_moments_eq_propagateMoments {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR ε : ℝ)
    (pol₀ : AffineFeedbackPolicy N nx nu)
    {seq : ℕ → AffineFeedbackPolicy N nx nu × MomentPyramid N nx np}
    (hseq : IsSCPIterateSequence spec ens ΔR ε pol₀ seq) (n : ℕ) :
    (seq n).2 = propagateMoments spec ens (seq n).1 := by
  induction n with
  | zero => simp [hseq.1]
  | succ n ih =>
    have hn := hseq.2 n
    split_ifs at hn with hstop
    · rw [hn]; exact ih
    · rcases hn with ⟨_, _, _, _, hnext⟩
      rw [hnext]

/-- One outer iteration of Algorithm 1: propagates moments at `prev.1`, solves
`convexSubproblem spec ens ΔR prev.1 (propagateMoments spec ens prev.1)` if a feasible global
minimizer exists, and returns `some (polNext, propagateMoments spec ens polNext)` (or `none` if no
global minimizer exists). -/
noncomputable def scpStep {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (prev : AffineFeedbackPolicy N nx nu × MomentPyramid N nx np) :
    Option (AffineFeedbackPolicy N nx nu × MomentPyramid N nx np) :=
  let pyrHat := propagateMoments spec ens prev.1
  let P := convexSubproblem spec ens ΔR prev.1 pyrHat
  @dite _ (∃ z : DecisionVec N nx nu np, P.IsFeasible z ∧ IsMinOn P.obj P.feasibleSet z)
    (Classical.propDecidable _)
    (fun h ↦
      let polNext := unpackPolicy (Classical.choose h)
      some (polNext, propagateMoments spec ens polNext))
    (fun _ ↦ none)

/-- Auxiliary recursion for `scpIterate` tracking `(policy, momentPyramid, stopped?)` along
Algorithm 1. -/
noncomputable def scpIterateAux {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR ε : ℝ)
    (pol₀ : AffineFeedbackPolicy N nx nu) :
    ℕ → Option (AffineFeedbackPolicy N nx nu × MomentPyramid N nx np × Bool)
  | 0 => some (pol₀, propagateMoments spec ens pol₀, false)
  | n + 1 =>
    match scpIterateAux spec ens ΔR ε pol₀ n with
    | none => none
    | some (pol, pyr, true) => some (pol, pyr, true)
    | some (pol, pyr, false) =>
      match scpStep spec ens ΔR (pol, pyr) with
      | none => none
      | some (polNext, pyrNext) =>
        some (polNext, pyrNext,
          @decide (scpPolicyStepDiff polNext pol < ε) (Classical.propDecidable _))

/-- Deterministic `Option`-valued outer SCP iteration sequence for Algorithm 1
starting from `(pol₀, propagateMoments spec ens pol₀)`, freezing once `scpPolicyStepDiff < ε`
holds and returning `none` if any active subproblem has no feasible global minimizer. -/
noncomputable def scpIterate {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR ε : ℝ)
    (pol₀ : AffineFeedbackPolicy N nx nu) (n : ℕ) :
    Option (AffineFeedbackPolicy N nx nu × MomentPyramid N nx np) :=
  (scpIterateAux spec ens ΔR ε pol₀ n).map fun s ↦ (s.1, s.2.1)

@[simp, grind =]
theorem scpIterate_zero {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR ε : ℝ)
    (pol₀ : AffineFeedbackPolicy N nx nu) :
    scpIterate spec ens ΔR ε pol₀ 0 = some (pol₀, propagateMoments spec ens pol₀) := by rfl

private lemma scpIterateAux_moments {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR ε : ℝ)
    (pol₀ : AffineFeedbackPolicy N nx nu) (n : ℕ) (pol : AffineFeedbackPolicy N nx nu)
    (pyr : MomentPyramid N nx np) (stop : Bool)
    (h : scpIterateAux spec ens ΔR ε pol₀ n = some (pol, pyr, stop)) :
    pyr = propagateMoments spec ens pol := by
  induction n generalizing pol pyr stop with
  | zero =>
    simp only [scpIterateAux, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact h.2.1.symm
  | succ n ih =>
    simp only [scpIterateAux] at h
    cases hn : scpIterateAux spec ens ΔR ε pol₀ n with
    | none => rw [hn] at h; cases h
    | some s =>
      rcases s with ⟨pol', pyr', b⟩
      rw [hn] at h
      cases b with
      | true =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, ← h.2.1]
        exact ih pol' pyr' true hn
      | false =>
        dsimp only at h
        cases hs : scpStep spec ens ΔR (pol', pyr') with
        | none => rw [hs] at h; cases h
        | some pnext =>
          rw [hs] at h
          rcases pnext with ⟨polNext, pyrNext⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          simp only [scpStep] at hs
          split_ifs at hs with hex
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          rw [← h.1, ← h.2.1, ← hs.1, ← hs.2]

theorem scpIterate_moments_eq_propagateMoments {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR ε : ℝ)
    (pol₀ : AffineFeedbackPolicy N nx nu) (n : ℕ)
    {pair : AffineFeedbackPolicy N nx nu × MomentPyramid N nx np}
    (h : scpIterate spec ens ΔR ε pol₀ n = some pair) :
    pair.2 = propagateMoments spec ens pair.1 := by
  simp only [scpIterate, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨pol, pyr, b⟩, haux, hpair⟩
  rw [← hpair]
  exact scpIterateAux_moments spec ens ΔR ε pol₀ n pol pyr b haux

/-- Every `some` transition of `scpStep` starting from a propagated pyramid satisfies
`IsSCPStep`. -/
theorem isSCPStep_of_scpStep_eq_some {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    {prev next : AffineFeedbackPolicy N nx nu × MomentPyramid N nx np}
    (hprev : prev.2 = propagateMoments spec ens prev.1)
    (hstep : scpStep spec ens ΔR prev = some next) :
    IsSCPStep spec ens ΔR prev next := by
  simp only [scpStep] at hstep
  split_ifs at hstep with hex
  simp only [Option.some.injEq] at hstep
  refine ⟨hprev, Classical.choose hex, ?_, ?_, hstep.symm⟩
  · rw [hprev]; exact (Classical.choose_spec hex).1
  · rw [hprev]; exact (Classical.choose_spec hex).2

/-- Whenever `scpIterate` succeeds at every iteration `n`, the extracted trajectory satisfies
`IsSCPIterateSequence`. -/
theorem isSCPIterateSequence_of_scpIterate_isSome {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR ε : ℝ)
    (pol₀ : AffineFeedbackPolicy N nx nu)
    (hsome : ∀ n : ℕ, (scpIterate spec ens ΔR ε pol₀ n).isSome) :
    IsSCPIterateSequence spec ens ΔR ε pol₀
      (fun n ↦ (scpIterate spec ens ΔR ε pol₀ n).get (hsome n)) := by
  let seq : ℕ → AffineFeedbackPolicy N nx nu × MomentPyramid N nx np :=
    fun n ↦ (scpIterate spec ens ΔR ε pol₀ n).get (hsome n)
  have haux_some : ∀ n : ℕ, ∃ pol pyr b, scpIterateAux spec ens ΔR ε pol₀ n = some (pol, pyr, b) ∧
      seq n = (pol, pyr) := by
    intro n
    have hsn := hsome n
    simp only [scpIterate, Option.isSome_map] at hsn
    rcases Option.isSome_iff_exists.mp hsn with ⟨⟨pol, pyr, b⟩, haux⟩
    refine ⟨pol, pyr, b, haux, ?_⟩
    simp [seq, scpIterate, haux]
  have hflag : ∀ n : ℕ, ∀ pol pyr b, scpIterateAux spec ens ΔR ε pol₀ n = some (pol, pyr, b) →
      (b = true ↔ ∃ k : ℕ, k < n ∧ scpPolicyStepDiff (seq (k + 1)).1 (seq k).1 < ε) := by
    intro n
    induction n with
    | zero =>
      intro pol pyr b h
      simp only [scpIterateAux, Option.some.injEq, Prod.mk.injEq] at h
      simp [h.2.2]
    | succ n ih =>
      intro pol pyr b h
      simp only [scpIterateAux] at h
      rcases haux_some n with ⟨pol', pyr', b', hn, hseq_n⟩
      rw [hn] at h
      cases hb' : b' with
      | true =>
        rw [hb'] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        have hex : ∃ k : ℕ, k < n ∧ scpPolicyStepDiff (seq (k + 1)).1 (seq k).1 < ε :=
          (ih pol' pyr' b' hn).mp hb'
        constructor
        · intro _
          rcases hex with ⟨k, hk, hdiff⟩
          exact ⟨k, Nat.lt_succ_of_lt hk, hdiff⟩
        · intro _
          exact h.2.2.symm
      | false =>
        rw [hb'] at h
        dsimp only at h
        cases hst : scpStep spec ens ΔR (pol', pyr') with
        | none => rw [hst] at h; cases h
        | some pnext =>
          rw [hst] at h
          rcases pnext with ⟨polNext, pyrNext⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          have hseq_succ : seq (n + 1) = (polNext, pyrNext) := by
            simp [seq, scpIterate, scpIterateAux, hn, hb', hst]
          have hno : ¬ ∃ k : ℕ, k < n ∧ scpPolicyStepDiff (seq (k + 1)).1 (seq k).1 < ε := by
            rw [← ih pol' pyr' b' hn, hb']; decide
          rw [← h.2.2]
          constructor
          · intro hdec
            have hlt : scpPolicyStepDiff polNext pol' < ε := by
              simpa [decide_eq_true_eq] using hdec
            refine ⟨n, Nat.lt_succ_self n, ?_⟩
            rw [hseq_succ, hseq_n]
            exact hlt
          · rintro ⟨k, hk, hdiff⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact absurd ⟨k, hlt, hdiff⟩ hno
            · rw [hseq_succ, hseq_n] at hdiff
              simpa [decide_eq_true_eq] using hdiff
  refine ⟨rfl, fun n ↦ ?_⟩
  rcases haux_some n with ⟨pol, pyr, b, hn, hseq_n⟩
  rcases haux_some (n + 1) with ⟨pol1, pyr1, b1, hn1, hseq_n1⟩
  have hstop_iff := hflag n pol pyr b hn
  split_ifs with hstop
  · have hb : b = true := hstop_iff.mpr hstop
    simp only [scpIterateAux, hn, hb, Option.some.injEq, Prod.mk.injEq] at hn1
    change seq (n + 1) = seq n
    rw [hseq_n1, hseq_n, hn1.1, hn1.2.1]
  · have hb : b = false := Bool.eq_false_iff.mpr fun ht ↦ hstop (hstop_iff.mp ht)
    simp only [scpIterateAux, hn, hb] at hn1
    cases hst : scpStep spec ens ΔR (pol, pyr) with
    | none => rw [hst] at hn1; cases hn1
    | some pnext =>
      rw [hst] at hn1
      rcases pnext with ⟨polNext, pyrNext⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hn1
      have hseq_eq : seq (n + 1) = (polNext, pyrNext) := by
        rw [hseq_n1, hn1.1, hn1.2.1]
      change IsSCPStep spec ens ΔR (seq n) (seq (n + 1))
      rw [hseq_n, hseq_eq]
      exact isSCPStep_of_scpStep_eq_some spec ens ΔR
        (scpIterateAux_moments spec ens ΔR ε pol₀ n pol pyr b hn) hst

/-- When `0 < ΔR` on a regular problem, `scpStep` fixes any feasible global minimizer fixed point
`(polStar, propagateMoments spec ens polStar)`. -/
theorem scpStep_fixedPoint_of_isMinOn {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu) (hreg : spec.IsRegular)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) {ΔR : ℝ} (hΔ : 0 < ΔR)
    (polStar : AffineFeedbackPolicy N nx nu)
    (hfeas : (convexSubproblem spec ens ΔR polStar
      (propagateMoments spec ens polStar)).IsFeasible
        (packDecision polStar (propagateMoments spec ens polStar)))
    (hmin : IsMinOn (convexSubproblem spec ens ΔR polStar
      (propagateMoments spec ens polStar)).obj
      (convexSubproblem spec ens ΔR polStar
        (propagateMoments spec ens polStar)).feasibleSet
      (packDecision polStar (propagateMoments spec ens polStar))) :
    scpStep spec ens ΔR (polStar, propagateMoments spec ens polStar) =
      some (polStar, propagateMoments spec ens polStar) := by
  rw [scpStep]
  dsimp only
  split_ifs with h
  · have hz := eq_packDecision_of_isMinOn_fixedPoint spec hreg ens hΔ polStar hfeas hmin
      (Classical.choose_spec h).1 (Classical.choose_spec h).2
    rw [hz, unpackPolicy_packDecision]
  · exact absurd ⟨packDecision polStar (propagateMoments spec ens polStar), hfeas, hmin⟩ h

/-- When `0 < ΔR` and `0 < ε` on a regular problem, starting `scpIterate` at a feasible global
minimizer fixed point `polStar` produces `(polStar, propagateMoments spec ens polStar)` at every
step `n`. -/
theorem scpIterate_const_of_isMinOn {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu) (hreg : spec.IsRegular)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) {ΔR ε : ℝ} (hΔ : 0 < ΔR) (hε : 0 < ε)
    (polStar : AffineFeedbackPolicy N nx nu)
    (hfeas : (convexSubproblem spec ens ΔR polStar
      (propagateMoments spec ens polStar)).IsFeasible
        (packDecision polStar (propagateMoments spec ens polStar)))
    (hmin : IsMinOn (convexSubproblem spec ens ΔR polStar
      (propagateMoments spec ens polStar)).obj
      (convexSubproblem spec ens ΔR polStar
        (propagateMoments spec ens polStar)).feasibleSet
      (packDecision polStar (propagateMoments spec ens polStar))) (n : ℕ) :
    scpIterate spec ens ΔR ε polStar n = some (polStar, propagateMoments spec ens polStar) := by
  have haux : ∀ m : ℕ, scpIterateAux spec ens ΔR ε polStar m =
      some (polStar, propagateMoments spec ens polStar, decide (0 < m)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [scpIterateAux, ih]
      cases m with
      | zero =>
        simp [scpStep_fixedPoint_of_isMinOn spec hreg ens hΔ polStar hfeas hmin, hε]
      | succ m =>
        simp
  simp [scpIterate, haux]

/-- Any feasible global minimizer fixed point `polStar` generates the constant
`IsSCPIterateSequence` for all `ΔR` and `ε`. -/
theorem isSCPIterateSequence_const_of_isMinOn {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR ε : ℝ)
    (polStar : AffineFeedbackPolicy N nx nu)
    (hfeas : (convexSubproblem spec ens ΔR polStar
      (propagateMoments spec ens polStar)).IsFeasible
        (packDecision polStar (propagateMoments spec ens polStar)))
    (hmin : IsMinOn (convexSubproblem spec ens ΔR polStar
      (propagateMoments spec ens polStar)).obj
      (convexSubproblem spec ens ΔR polStar
        (propagateMoments spec ens polStar)).feasibleSet
      (packDecision polStar (propagateMoments spec ens polStar))) :
    IsSCPIterateSequence spec ens ΔR ε polStar
      (fun _ ↦ (polStar, propagateMoments spec ens polStar)) := by
  refine ⟨rfl, fun n ↦ ?_⟩
  split_ifs with hstop
  · rfl
  · refine ⟨rfl, packDecision polStar (propagateMoments spec ens polStar), hfeas, hmin, ?_⟩
    simp

/-- If $z^* = (\gamma^*, \zeta^*, \chi^*, \xi^*)$ is feasible for `convexSubproblem` linearized
about itself with strictly positive reference variances ($0 < \lambda_{x, i_x, k}$ and
$0 < \lambda_{u, i_u, k}$), then $(\chi^*, \xi^*)$ coincides with
`propagateMoments spec ens polStar`, $z^*$ satisfies `IsFullDeterministicFeasible`, and the induced
affine feedback controller satisfies `IsStochasticFeasible`. -/
theorem isStochasticFeasible_of_convexSubproblem_fixedPoint {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (hreg : spec.IsRegular) {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0) (ΔR : ℝ)
    (polStar : AffineFeedbackPolicy N nx nu) (pyrStar : MomentPyramid N nx np)
    (hxRef : ∀ ix k, 0 < stateChanceRefVar spec.chance pyrStar ix k)
    (huRef : ∀ iu k, 0 < inputChanceRefVar spec.chance polStar pyrStar iu k)
    (hfeas : (convexSubproblem spec ens ΔR polStar pyrStar).IsFeasible
      (packDecision polStar pyrStar)) :
    pyrStar = propagateMoments spec ens polStar ∧
      IsFullDeterministicFeasible spec ens polStar pyrStar ∧
      IsStochasticFeasible spec ens (closedLoopControl spec.dyn ens polStar) := by
  rw [isFeasible_convexSubproblem_iff] at hfeas
  simp only [unpackPolicy_packDecision, unpackPyramid_packDecision] at hfeas
  rcases hfeas with ⟨h0, hs, hcx, hcu, htm, htc⟩
  have hfull : IsFullDeterministicFeasible spec ens polStar pyrStar := by
    rw [isFullDeterministicFeasible_def]
    refine ⟨h0, fun k ↦ ?_, fun ix k ↦ ?_, fun iu k ↦ ?_, htm, htc⟩
    · simpa [stepStageMomentsLin_self] using hs k
    · rw [← stateChanceConLin_self spec.chance pyrStar ix k (hxRef ix k)]
      exact hcx ix k
    · rw [← inputChanceConLin_self spec.chance polStar pyrStar iu k (huRef iu k)]
      exact hcu iu k
  obtain ⟨hpyr, _⟩ := (isFullDeterministicFeasible_iff spec ens polStar pyrStar).mp hfull
  exact ⟨hpyr, hfull, stochasticFeasible_of_fullDeterministicFeasible spec hreg hens hfull⟩

/-- At a fixed point $z^* = (\gamma^*, \zeta^*, \chi^*, \xi^*)$ where the reference
chance-constraint variances are strictly positive ($0 < \lambda_{x, i_x, k}$ and
$0 < \lambda_{u, i_u, k}$), $(z^*, \mu, \lambda)$ is a KKT stationary point of `convexSubproblem`
if and only if it is a KKT stationary point of `deterministicNLP`. -/
theorem isKKTPoint_convexSubproblem_iff_deterministicNLP {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (ΔR : ℝ)
    (polStar : AffineFeedbackPolicy N nx nu) (pyrStar : MomentPyramid N nx np)
    (hxRef : ∀ ix k, 0 < stateChanceRefVar spec.chance pyrStar ix k)
    (huRef : ∀ iu k, 0 < inputChanceRefVar spec.chance polStar pyrStar iu k)
    (μ : DeterministicEqIdx N nx np → ℝ) (lam : DeterministicIneqIdx N Nx Nu → ℝ) :
    (convexSubproblem spec ens ΔR polStar pyrStar).IsKKTPoint
        (packDecision polStar pyrStar) μ lam ↔
      (deterministicNLP spec ens).IsKKTPoint (packDecision polStar pyrStar) μ lam := by
  set z₀ := packDecision polStar pyrStar
  let P := convexSubproblem spec ens ΔR polStar pyrStar
  let Q := deterministicNLP spec ens
  have hObj : FirstOrderAgree P.obj Q.obj z₀ :=
    firstOrderAgree_convexCost spec.cost ΔR polStar pyrStar
  have hEq : ∀ i, FirstOrderAgree (P.eqCon i) (Q.eqCon i) z₀ := by
    rintro (c | ⟨k, c⟩ | i | ⟨i, j⟩)
    · exact FirstOrderAgree.of_isContinuousAffine
        ((isContinuousAffine_evalStageMoments_unpack 0 c).sub (IsContinuousAffine.const _))
    · have hstep := firstOrderAgree_stepStageMomentsLin spec.dyn ens polStar pyrStar k
      exact (FirstOrderAgree.of_isContinuousAffine
        (isContinuousAffine_evalStageMoments_unpack k.succ c)).sub
        (firstOrderAgree_evalStageMoments z₀ _ _ hstep.1 hstep.2.1 hstep.2.2 c)
    · change FirstOrderAgree (fun z ↦ (unpackPyramid z).terminalMean i - spec.muF i)
          (fun z ↦ (unpackPyramid z).terminalMean i - spec.muF i) z₀
      simp only [MomentPyramid.terminalMean_def]
      exact FirstOrderAgree.of_isContinuousAffine
        ((isContinuousAffine_mean (Fin.last N) (nilWordUpTo np (N - N)) i).sub
          (IsContinuousAffine.const _))
    · change FirstOrderAgree (fun z ↦ (unpackPyramid z).terminalCov i j - spec.sigmaF i j)
          (fun z ↦ (unpackPyramid z).terminalCov i j - spec.sigmaF i j) z₀
      simp only [MomentPyramid.terminalCov_def]
      exact FirstOrderAgree.of_isContinuousAffine
        ((isContinuousAffine_stateCov (Fin.last N) (nilWordUpTo np (N - N))
          (nilWordUpTo np (N - N)) i j).sub (IsContinuousAffine.const _))
  have hIneq : ∀ j, FirstOrderAgree (P.ineqCon j) (Q.ineqCon j) z₀ := by
    rintro (⟨ix, k⟩ | ⟨iu, k⟩)
    · exact (firstOrderAgree_stateChanceConLin spec.chance polStar pyrStar ix k (hxRef ix k)).neg
    · exact (firstOrderAgree_inputChanceConLin spec.chance polStar pyrStar iu k (huRef iu k)).neg
  have heq_val : ∀ i, P.eqCon i z₀ = Q.eqCon i z₀ := fun i ↦ (hEq i).2.2.1
  have heq_fd : ∀ i, fderiv ℝ (P.eqCon i) z₀ = fderiv ℝ (Q.eqCon i) z₀ := fun i ↦ (hEq i).2.2.2
  have hineq_val : ∀ j, P.ineqCon j z₀ = Q.ineqCon j z₀ := fun j ↦ (hIneq j).2.2.1
  have hineq_fd : ∀ j, fderiv ℝ (P.ineqCon j) z₀ = fderiv ℝ (Q.ineqCon j) z₀ :=
    fun j ↦ (hIneq j).2.2.2
  rw [Optimization.NonlinearProgram.isKKTPoint_iff, Optimization.NonlinearProgram.isKKTPoint_iff,
    Optimization.NonlinearProgram.isFeasible_iff, Optimization.NonlinearProgram.isFeasible_iff]
  change ((∀ i, P.eqCon i z₀ = 0) ∧ ∀ j, 0 ≤ P.ineqCon j z₀) ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * P.ineqCon j z₀ = 0) ∧ fderiv ℝ P.obj z₀ -
        ∑ i, μ i • fderiv ℝ (P.eqCon i) z₀ - ∑ j, lam j • fderiv ℝ (P.ineqCon j) z₀ = 0 ↔
    ((∀ i, Q.eqCon i z₀ = 0) ∧ ∀ j, 0 ≤ Q.ineqCon j z₀) ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * Q.ineqCon j z₀ = 0) ∧ fderiv ℝ Q.obj z₀ -
        ∑ i, μ i • fderiv ℝ (Q.eqCon i) z₀ - ∑ j, lam j • fderiv ℝ (Q.ineqCon j) z₀ = 0
  simp only [hObj.2.2.2, heq_val, hineq_val, heq_fd, hineq_fd]

/-- If a fixed-point iterate $z^* = (\gamma^*, \zeta^*, \chi^*, \xi^*)$ is a KKT stationary point
of `convexSubproblem` linearized about itself (with positive reference variances
$0 < \lambda_{x, i_x, k}$ and $0 < \lambda_{u, i_u, k}$), then:
1. $z^*$ is a KKT stationary point of the nonconvex deterministic moment program `deterministicNLP`,
2. $(\chi^*, \xi^*)$ equals the exact nonlinear moment pyramid `propagateMoments spec ens polStar`,
   and
3. the resulting affine feedback control law is feasible for the stochastic covariance steering
   problem (`IsStochasticFeasible`). -/
theorem scp_fixedPoint_stationary_and_stochasticFeasible {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (hreg : spec.IsRegular) {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0) (ΔR : ℝ)
    (polStar : AffineFeedbackPolicy N nx nu) (pyrStar : MomentPyramid N nx np)
    (hxRef : ∀ ix k, 0 < stateChanceRefVar spec.chance pyrStar ix k)
    (huRef : ∀ iu k, 0 < inputChanceRefVar spec.chance polStar pyrStar iu k)
    {μ : DeterministicEqIdx N nx np → ℝ} {lam : DeterministicIneqIdx N Nx Nu → ℝ}
    (hkkt : (convexSubproblem spec ens ΔR polStar pyrStar).IsKKTPoint
      (packDecision polStar pyrStar) μ lam) :
    (deterministicNLP spec ens).IsKKTPoint (packDecision polStar pyrStar) μ lam ∧
      pyrStar = propagateMoments spec ens polStar ∧
      IsFullDeterministicFeasible spec ens polStar pyrStar ∧
      IsStochasticFeasible spec ens (closedLoopControl spec.dyn ens polStar) :=
  ⟨(isKKTPoint_convexSubproblem_iff_deterministicNLP spec ens ΔR polStar pyrStar
      hxRef huRef μ lam).mp hkkt,
    isStochasticFeasible_of_convexSubproblem_fixedPoint spec hreg hens ΔR polStar
      pyrStar hxRef huRef hkkt.1⟩

/-- If $z^* = (\gamma^*, \zeta^*, \chi^*, \xi^*)$ is feasible and a local minimizer of
`convexSubproblem` linearized about itself (with positive reference variances
$0 < \lambda_{x, i_x, k}$ and $0 < \lambda_{u, i_u, k}$), then KKT multipliers $(\mu, \lambda)$
exist unconditionally (by polyhedral Abadie–Farkas duality) making $z^*$ a KKT stationary point of
`deterministicNLP`, $(\chi^*, \xi^*) = \mathrm{propagateMoments}$, and the induced feedback policy
stochastically feasible. -/
theorem scp_fixedPoint_of_isLocalMinOn {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (hreg : spec.IsRegular) {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0) (ΔR : ℝ)
    (polStar : AffineFeedbackPolicy N nx nu) (pyrStar : MomentPyramid N nx np)
    (hxRef : ∀ ix k, 0 < stateChanceRefVar spec.chance pyrStar ix k)
    (huRef : ∀ iu k, 0 < inputChanceRefVar spec.chance polStar pyrStar iu k)
    (hfeas : (convexSubproblem spec ens ΔR polStar pyrStar).IsFeasible
      (packDecision polStar pyrStar))
    (hmin : IsLocalMinOn (convexSubproblem spec ens ΔR polStar pyrStar).obj
      (convexSubproblem spec ens ΔR polStar pyrStar).feasibleSet
      (packDecision polStar pyrStar)) :
    (∃ μ lam, (deterministicNLP spec ens).IsKKTPoint (packDecision polStar pyrStar) μ lam) ∧
      pyrStar = propagateMoments spec ens polStar ∧
      IsFullDeterministicFeasible spec ens polStar pyrStar ∧
      IsStochasticFeasible spec ens (closedLoopControl spec.dyn ens polStar) := by
  obtain ⟨μ, lam, hkkt⟩ := exists_isKKTPoint_of_isLocalMinOn spec ens ΔR polStar pyrStar hfeas hmin
  obtain ⟨hkkt_det, hrest⟩ := scp_fixedPoint_stationary_and_stochasticFeasible spec hreg hens ΔR
    polStar pyrStar hxRef huRef hkkt
  exact ⟨⟨μ, lam, hkkt_det⟩, hrest⟩

/-- Global-minimizer specialization of `scp_fixedPoint_of_isLocalMinOn`: if a fixed point
$(\gamma^*, \zeta^*) = (\hat{\gamma}^*, \hat{\zeta}^*)$ solves the convexified subproblem
`convexSubproblem` at its own linearization point, it is a KKT stationary point of
`deterministicNLP` and stochastically feasible for the covariance steering problem. -/
theorem scp_fixedPoint_of_isMinOn {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (hreg : spec.IsRegular) {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0) (ΔR : ℝ)
    (polStar : AffineFeedbackPolicy N nx nu) (pyrStar : MomentPyramid N nx np)
    (hxRef : ∀ ix k, 0 < stateChanceRefVar spec.chance pyrStar ix k)
    (huRef : ∀ iu k, 0 < inputChanceRefVar spec.chance polStar pyrStar iu k)
    (hfeas : (convexSubproblem spec ens ΔR polStar pyrStar).IsFeasible
      (packDecision polStar pyrStar))
    (hmin : IsMinOn (convexSubproblem spec ens ΔR polStar pyrStar).obj
      (convexSubproblem spec ens ΔR polStar pyrStar).feasibleSet
      (packDecision polStar pyrStar)) :
    (∃ μ lam, (deterministicNLP spec ens).IsKKTPoint (packDecision polStar pyrStar) μ lam) ∧
      pyrStar = propagateMoments spec ens polStar ∧
      IsFullDeterministicFeasible spec ens polStar pyrStar ∧
      IsStochasticFeasible spec ens (closedLoopControl spec.dyn ens polStar) :=
  scp_fixedPoint_of_isLocalMinOn spec hreg hens ΔR polStar pyrStar hxRef huRef hfeas
    hmin.isLocalMinOn

/-- Theorem 1 along a relational Algorithm 1 step (`IsSCPStep`): any fixed point
`IsSCPStep spec ens ΔR (polStar, pyrStar) (polStar, pyrStar)` triggers zero policy increment
(`scpPolicyStepDiff = 0 < ε` for any `0 < ε`), gives a KKT stationary point of `deterministicNLP`,
and yields an `IsStochasticFeasible` closed-loop policy. -/
theorem scp_fixedPoint_of_isSCPStep {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu) (hreg : spec.IsRegular)
    {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0) (ΔR : ℝ)
    (polStar : AffineFeedbackPolicy N nx nu) (pyrStar : MomentPyramid N nx np)
    (hxRef : ∀ ix k, 0 < stateChanceRefVar spec.chance pyrStar ix k)
    (huRef : ∀ iu k, 0 < inputChanceRefVar spec.chance polStar pyrStar iu k)
    (hstep : IsSCPStep spec ens ΔR (polStar, pyrStar) (polStar, pyrStar)) :
    scpPolicyStepDiff polStar polStar = 0 ∧
      (∀ ε, 0 < ε → scpPolicyStepDiff polStar polStar < ε) ∧
      (∃ μ lam, (deterministicNLP spec ens).IsKKTPoint (packDecision polStar pyrStar) μ lam) ∧
      pyrStar = propagateMoments spec ens polStar ∧
      IsFullDeterministicFeasible spec ens polStar pyrStar ∧
      IsStochasticFeasible spec ens (closedLoopControl spec.dyn ens polStar) := by
  rcases hstep with ⟨hpyr_eq, z, hfeas, hmin, hnext⟩
  have hpol : unpackPolicy z = polStar := congr_arg Prod.fst hnext.symm
  have hpyr_z : unpackPyramid z = propagateMoments spec ens polStar :=
    pyramid_eq_propagateMoments_of_feasible_same_policy spec ens ΔR polStar pyrStar hfeas hpol
  have hz_eq : z = packDecision polStar pyrStar := by
    rw [← packDecision_unpack z, hpol, hpyr_z, ← hpyr_eq]
  rw [hz_eq] at hfeas hmin
  refine ⟨scpPolicyStepDiff_self polStar, fun ε hε ↦ by simpa using hε,
    scp_fixedPoint_of_isMinOn spec hreg hens ΔR polStar pyrStar hxRef huRef hfeas hmin⟩

/-- Theorem 1 along `IsSCPIterateSequence`: if an active Algorithm 1 iterate `seq n` before
termination satisfies `(seq (n + 1)).1 = (seq n).1`, then `seq n` satisfies `IsSCPStep` to itself,
triggers `scpPolicyStepDiff = 0 < ε`, is KKT-stationary for `deterministicNLP`, and is
`IsStochasticFeasible`. -/
theorem scp_fixedPoint_of_isSCPIterateSequence {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (hreg : spec.IsRegular) {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0) (ΔR ε : ℝ)
    (pol₀ : AffineFeedbackPolicy N nx nu)
    {seq : ℕ → AffineFeedbackPolicy N nx nu × MomentPyramid N nx np}
    (hseq : IsSCPIterateSequence spec ens ΔR ε pol₀ seq) (n : ℕ)
    (hactive : ¬ ∃ k : ℕ, k < n ∧ scpPolicyStepDiff (seq (k + 1)).1 (seq k).1 < ε)
    (hfix : (seq (n + 1)).1 = (seq n).1)
    (hxRef : ∀ ix k, 0 < stateChanceRefVar spec.chance (seq n).2 ix k)
    (huRef : ∀ iu k, 0 < inputChanceRefVar spec.chance (seq n).1 (seq n).2 iu k) :
    scpPolicyStepDiff (seq (n + 1)).1 (seq n).1 = 0 ∧
      (0 < ε → scpPolicyStepDiff (seq (n + 1)).1 (seq n).1 < ε) ∧
      (∃ μ lam, (deterministicNLP spec ens).IsKKTPoint
        (packDecision (seq n).1 (seq n).2) μ lam) ∧
      (seq n).2 = propagateMoments spec ens (seq n).1 ∧
      IsFullDeterministicFeasible spec ens (seq n).1 (seq n).2 ∧
      IsStochasticFeasible spec ens (closedLoopControl spec.dyn ens (seq n).1) := by
  have hstep := hseq.2 n; simp only [hactive, ↓reduceIte] at hstep
  have hm1 := isSCPIterateSequence_moments_eq_propagateMoments spec ens ΔR ε pol₀ hseq n
  have hm2 := isSCPIterateSequence_moments_eq_propagateMoments spec ens ΔR ε pol₀ hseq (n + 1)
  have hpair : seq (n + 1) = seq n := Prod.ext hfix (by rw [hm2, hfix, hm1])
  rw [hpair] at hstep
  rcases scp_fixedPoint_of_isSCPStep spec hreg hens ΔR (seq n).1 (seq n).2 hxRef huRef hstep with
    ⟨h0, hlt, hrest⟩
  exact ⟨by rw [hfix]; exact h0, fun hε ↦ by rw [hfix]; exact hlt ε hε, hrest⟩

/-- Theorem 1 along `scpStep`: any fixed point `scpStep spec ens ΔR (polStar, propagateMoments
spec ens polStar) = some (polStar, propagateMoments spec ens polStar)` is KKT-stationary for
`deterministicNLP` and stochastically feasible (`IsStochasticFeasible`). -/
theorem scp_fixedPoint_of_scpStep {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu) (hreg : spec.IsRegular)
    {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0) (ΔR : ℝ)
    (polStar : AffineFeedbackPolicy N nx nu)
    (hxRef : ∀ ix k,
      0 < stateChanceRefVar spec.chance (propagateMoments spec ens polStar) ix k)
    (huRef : ∀ iu k,
      0 < inputChanceRefVar spec.chance polStar (propagateMoments spec ens polStar) iu k)
    (hstep : scpStep spec ens ΔR (polStar, propagateMoments spec ens polStar) =
      some (polStar, propagateMoments spec ens polStar)) :
    (∃ μ lam, (deterministicNLP spec ens).IsKKTPoint
      (packDecision polStar (propagateMoments spec ens polStar)) μ lam) ∧
      IsFullDeterministicFeasible spec ens polStar (propagateMoments spec ens polStar) ∧
      IsStochasticFeasible spec ens (closedLoopControl spec.dyn ens polStar) := by
  have his := isSCPStep_of_scpStep_eq_some spec ens ΔR rfl hstep
  rcases scp_fixedPoint_of_isSCPStep spec hreg hens ΔR polStar (propagateMoments spec ens polStar)
    hxRef huRef his with ⟨_, _, hkkt, _, hfull, hstoch⟩
  exact ⟨hkkt, hfull, hstoch⟩

end Papers.arxiv_2303_10293
