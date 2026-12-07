# Safe and Robust Domains of Attraction for Discrete-Time Systems (`arXiv:2603.03082v1`)

## Source & Attribution

- **Title**: *Safe and Robust Domains of Attraction for Discrete-Time Systems: A Set-Based Characterization and Certifiable Neural Network Estimation*
- **Author(s)**: Mohamed Serry, Maxwell Fitzsimmons, Jun Liu
- **Copyright**: Copyright © 2026 Mohamed Serry, Maxwell Fitzsimmons, Jun Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.03082 (`arXiv:2603.03082v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas,
propositions, theorems, corollaries, and benchmark dynamical-system constructions in Mohamed Serry,
Maxwell Fitzsimmons, and Jun Liu, *Safe and Robust Domains of Attraction for Discrete-Time Systems:
A Set-Based Characterization and Certifiable Neural Network Estimation* (`arXiv:2603.03082v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2603_03082`.

The formalization uses canonical shared `Mathlib`, `TauCeti`, and `PaperLib` carriers—including
`TopologicalSpace.NonemptyCompacts`, `Metric.hausdorffDist`, `Metric.directedHausdorffDist`,
`ProbabilityTheory.sublevelSet`, `Matrix.IsHermitian.{minEigenvalue,maxEigenvalue}`,
`TauCeti.Neuromanifold.MLPSpec`, `NeuralNetwork.relu`, `EuclideanSpace ℝ (Fin n)`,
`Matrix.PosDef`, `CFC.sqrt`, `Matrix.IsHermitian.eigenvalues`, `convexHull`, `fderiv`, and
`Matrix.toEuclideanCLM`—and covers Sections II–VII and Appendices A–G of `arXiv:2603.03082v1`:

- Compact-set hyperspace geometry, ball enlargements, `Metric.directedHausdorffDist` and
  `Metric.hausdorffDist` characterizations, and supremum continuity (`Hyperspace.lean`).
- Multi-layer feedforward neural network continuity (`TauCeti.Neuromanifold.MLPSpec`), set-valued
  one-step dynamics $F(X) = f(X, W)$, reachable-set semigroups, and Hausdorff continuity
  (`ReachableSets.lean`).
- Robust invariant sets (RISs), uniform local $\ell_p$ stability, polynomial and exponential decay
  regimes, and safe robust DOA/DOUA/ROA definitions (`Stability.lean`).
- Openness of the safe robust DOUA, ball-enlargement margins, compact-subset attraction and
  invariance, viable sets, the exact identity
  $\mathcal{D}_{\mathcal{A}}^{\mathcal{X}} = \tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}}$,
  and verification sublevel sets over `ProbabilityTheory.sublevelSet` (`DomainOfAttraction.lean`).
- Admissible target-distance stage costs $\alpha$, safe-set barrier stage costs $\gamma$
  (sublevel, unconstrained, maximum-constraint, and superposition constructions using
  `NeuralNetwork.relu`), combined stage costs $\Psi$, and infinite-horizon set-valued value
  functions $\mathcal{V}$ and $\mathcal{W}$ (`StageCosts.lean`).
- Sublevel characterizations $\mathbb{V}_\infty = \mathbb{W}_1 = \tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}} = \mathcal{D}_{\mathcal{A}}^{\mathcal{X}}$,
  positive definiteness, monotonicity, Hausdorff continuity of $\mathcal{V}$ on
  $\mathcal{K}(\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}})$, boundary blow-up, and global
  continuity of $\mathcal{V}$ and $\mathcal{W}$ (`ValueFunctions.lean`).
- Bellman-type and Zubov-type functional equations, strict boundedness $w < 1$, Bellman uniqueness
  on $\mathcal{K}(\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}})$, global Zubov uniqueness on
  $\mathcal{K}(E)$, and singleton robust Lyapunov decrease (`BellmanEquations.lean`).
- Finite-horizon truncations, trajectory-sampled reachable sets, injective set embeddings
  (coordinate-supremum and hyper-interval center-radius maps), conservative outer approximations,
  the composite PINN loss functional, and `MLPSpec` neural Lyapunov candidate continuity
  (`Approximation.lean`).
- Verification-based enlargement of initial sublevel ROAs, repaired neural sublevel ROA
  certification, and candidate parameter optimization thresholds (`Verification.lean`).
- Ellipsoidal initial ROAs via matrix square roots, Rayleigh quotients
  (`Matrix.IsHermitian.{minEigenvalue,maxEigenvalue}`), polytopic Stein quadratic convexity, and
  quadratic remainder bounds (`EllipsoidalMatrix.lean`, `EllipsoidalROA.lean`).
- Complete Lyapunov reciprocal analysis, uniform local $\ell_p$ stability ($p > 2$), benchmark ROA
  certifications, and a 4-neuron ReLU `MLPSpec` neural Lyapunov strict ROA enlargement on the
  cosine-polynomial system (`PolynomialSystem.lean`, `CosPolyCertification.lean`).
- Uncertain benchmark dynamics, barrier costs, hyper-rectangular reachable sets, and injective set
  embeddings for the perturbed two-machine power system, 3D rigid rod with gravity and saturated
  torque, and perturbed rational system, together with origin linearization, polytopic Stein
  feasibility, a 2-neuron `MLPSpec` neural Lyapunov candidate, and an end-to-end joint
  instantiation of the main ellipsoidal, stability, DOA/DOUA, Zubov, and verification theorems on
  the two-machine power system (`BenchmarkSystems.lean`, `TwoMachineCertification.lean`).

All reported numerical neural-network training experiments, GPU verification timings, and
digitized MATLAB plots (Table 1 and Figures 1–4) are outside the scope of deductive theorem
proving, while every mathematical system definition, constraint barrier, reachable-set geometry,
and analytical stability/ROA proof in Section VII and Appendices F–G is formalized. Two verified
statement discrepancies in `arXiv:2603.03082v1` are documented with compiling counterexamples and
sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage (`arXiv:2603.03082v1`) | Main Formalized Content |
| :--- | :--- | :--- |
| [`Papers/arxiv_2603_03082.lean`](Papers/arxiv_2603_03082/) | Umbrella module | Re-exports all 15 modules in `Papers.arxiv_2603_03082` |
| [`Hyperspace.lean`](Papers/arxiv_2603_03082/Hyperspace.lean) | Sec. II; Apps. A, B, E | Hyper-intervals, ball enlargements, `NonemptyCompacts`, `Metric.directedHausdorffDist`, `Metric.hausdorffDist`, supremum continuity |
| [`ReachableSets.lean`](Papers/arxiv_2603_03082/ReachableSets.lean) | Sec. II–III; Apps. C, D | `TauCeti.Neuromanifold.MLPSpec` continuity, `setMap`, `trajectory`, `reachableSet`, semigroup laws, continuity |
| [`Stability.lean`](Papers/arxiv_2603_03082/Stability.lean) | Sec. III–IV | `IsRobustInvariantSet`, `IsUniformlyLocallyLpStable`, decay rates (`1 < q` disproof), `safeRobustDOA`, `safeRobustDOUA` |
| [`DomainOfAttraction.lean`](Papers/arxiv_2603_03082/DomainOfAttraction.lean) | Sec. IV | Openness of DOUA, margins, compact-subset attraction, `IsViableSet`, `safeRobustDOA_eq_safeRobustDOUA`, `ProbabilityTheory.sublevelSet`, `IsInitialSublevelROA` |
| [`StageCosts.lean`](Papers/arxiv_2603_03082/StageCosts.lean) | Sec. V intro; Rems. 3–5 | `IsAdmissibleAlpha`, `IsAdmissibleGamma`, `sublevelGamma`, `superpositionGamma` (`NeuralNetwork.relu`), `stageCostPsi`, `valueV`, `valueW` |
| [`ValueFunctions.lean`](Papers/arxiv_2603_03082/ValueFunctions.lean) | Sec. V, V.A | `sublevelVInfty_eq_safeRobustDOA`, positive definiteness, monotonicity, `thm:VCts`, boundary blow-up, global continuity |
| [`BellmanEquations.lean`](Papers/arxiv_2603_03082/BellmanEquations.lean) | Sec. V.B | `zubovXi`, `zubovBeta`, Bellman/Zubov equations, boundedness `w < 1`, local & global uniqueness, singleton decrease |
| [`Approximation.lean`](Papers/arxiv_2603_03082/Approximation.lean) | Sec. VI.A–B | Finite-horizon & sampled value functions, convergence, set embeddings, outer bounds, PINN loss, `feedforwardLyapunovCandidate` |
| [`Verification.lean`](Papers/arxiv_2603_03082/Verification.lean) | Sec. VI.C | Quadratic & neural ROA enlargement, nonsingleton/empty counterexamples & sharp repairs, candidate thresholds |
| [`EllipsoidalMatrix.lean`](Papers/arxiv_2603_03082/EllipsoidalMatrix.lean) | App. F (matrix/linearization) | Euclidean hyper-rectangles, `matAbs`, `Matrix.IsHermitian.{minEigenvalue,maxEigenvalue}`, `CFC.sqrt`, `quadLyapunov`, Stein convexity |
| [`EllipsoidalROA.lean`](Papers/arxiv_2603_03082/EllipsoidalROA.lean) | App. F (`thm:InitialEllipsoidalROA`) | Ellipsoidal thresholds `e₁, d, k₁, k₂, c₁`, exponential decay, uniform local $\ell_p$ stability, initial ROA |
| [`PolynomialSystem.lean`](Papers/arxiv_2603_03082/PolynomialSystem.lean) | Sec. VII.C; App. G | Cosine-polynomial system, line segments, injective embeddings, positivity radius, reciprocal Lyapunov decay ($1/2$) |
| [`CosPolyCertification.lean`](Papers/arxiv_2603_03082/CosPolyCertification.lean) | Sec. VII.C; App. G | `cosPolyDynamics` $p > 2$ stability, benchmark ROAs, joint certification, 4-neuron ReLU `MLPSpec` strict ROA enlargement |
| [`BenchmarkSystems.lean`](Papers/arxiv_2603_03082/BenchmarkSystems.lean) | Sec. VII.B, VII.D, VII.E | `euclidHyperRectEmbedding`, two-machine, rigid-rod pendulum, and rational systems; safe sets, reachable boxes, embeddings |
| [`TwoMachineCertification.lean`](Papers/arxiv_2603_03082/TwoMachineCertification.lean) | Sec. VII.B | `twoMachineDynamics` origin linearization, polytopic Stein feasibility, 2-neuron `MLPSpec` Lyapunov candidate, joint certification |
| [Formalization Notes](#formalization-notes) | `rem:lp_generality`, `sec:enlarge_neural` | Verified statement discrepancies, compiling counterexamples, and sharp repairs |

## Verification

Build and audit the full formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2603_03082'
lake exe axioms --module 'Papers.arxiv_2603_03082'
```

## Formalization Notes

This file records verified mathematical discrepancies encountered while formalizing the compiled
source text (`ArxiV.tex`, `arXiv:2603.03082v1`) of Mohamed Serry,
Maxwell Fitzsimmons, and Jun Liu, *Safe and Robust Domains of Attraction for Discrete-Time Systems:
A Set-Based Characterization and Certifiable Neural Network Estimation*.

### 1. Monotonicity of the Polynomial Decay Rate Family

- **Compiled source location**: `ArxiV.tex:430-445`
  (`\label{rem:lp_generality}`, Section III).
- **Statement discrepancy**: The paper states that Assumption `\label{Assumptions}` encompasses
  polynomial decay with $\lambda(s, k) = s / (1 + b s k)^q$ for $b, q \in (0, \infty)$ (together
  with $p \in (0, \infty)$ satisfying $\sum_{k=0}^\infty \lambda(r, k)^p < \infty$, i.e. $pq > 1$).
  However, item 1 of `\label{Assumptions}` (`ArxiV.tex:368-370`) requires that for every
  $k \in \mathbb{Z}_+$, the mapping $s \mapsto \lambda(s, k)$ is nondecreasing on $[0, r]$.
  Computing the partial derivative in $s$ gives
  $$\frac{\partial}{\partial s}\left(\frac{s}{(1 + b s k)^q}\right)
    = \frac{1 + b(1 - q) s k}{(1 + b s k)^{q + 1}}.$$
  Whenever $q > 1$, for every $b > 0$ and $r > 0$, choosing $k \in \mathbb{N}$ sufficiently large
  so that $1 + b(1 - q) r k < 0$ makes $\lambda(r, k) < \lambda(r / 2, k)$ (indeed
  $\lambda(r / 2, k) > \lambda(r, k)$ for large $k$), so $s \mapsto \lambda(s, k)$ fails to be
  nondecreasing on $[0, r]$.
- **Compiling counterexample**:
  `Papers.arxiv_2603_03082.exists_not_monotoneOn_polyDecayRate_of_one_lt` in
  `Papers/arxiv_2603_03082/Stability.lean` proves that for every $b > 0$, $r > 0$, and $q > 1$,
  there exists $k \in \mathbb{N}$ such that `¬ MonotoneOn (fun s ↦ polyDecayRate b q s k) (Set.Icc 0 r)`.
- **Sharp repair**: Restricting to $0 < q \le 1$ (with $b > 0$, $r > 0$, $p > 0$, and $p q > 1$)
  preserves monotonicity on $[0, r]$ for every $k \in \mathbb{N}$ and certifies the full
  `IsLpDecayRate r p (polyDecayRate b q)` predicate (`monotoneOn_polyDecayRate` and
  `isLpDecayRate_polyDecayRate` in `Papers/arxiv_2603_03082/Stability.lean`), covering the
  paper's polynomial-decay benchmark Section VII.C (`\label{sec:PolynomiallyStable}`, $q = 1/2$,
  $p > 2$; see also `quadPolyDecayRate` and `isLpDecayRate_quadPolyDecayRate`).

### 2. Target-Set Containment in the Neural Sublevel ROA Lemma

- **Compiled source location**: `ArxiV.tex:1599-1612` (unlabelled
  lemma in Section VI.C.3 `\label{sec:enlarge_neural}`).
- **Statement discrepancy**: The lemma assumes conditions `\eqref{eq:c2w2_inclusion}`,
  `\eqref{eq:dW}`, and the hypotheses of Lemma `\label{lemma:enlarge_quad}` (including
  $\omega_1 < \omega_2$ and $\varepsilon > 0$ from `ArxiV.tex:1584`), and concludes that
  $\mathbb{W}_{\omega_2} := \{x \in \mathbb{X}_v : \omega_{\mathrm{nn}}(x) \le \omega_2\}$ is a safe
  robust ROA within $\mathcal{X} \cap \mathbb{X}_v$. By definition (`ArxiV.tex:458`), a safe robust
  ROA to $\mathcal{A}$ within $\mathcal{X}$ must contain the entire target robust invariant set
  $\mathcal{A}$ (`A ⊆ Ω`). While `\eqref{eq:c2w2_inclusion}`, `\eqref{eq:dW}`, and
  `\label{lemma:enlarge_quad}` do establish safety ($\mathbb{W}_{\omega_2} \subseteq \mathcal{X} \cap
  \mathbb{X}_v$), forward invariance under $f(\cdot, W)$, and attraction
  $\mathbb{W}_{\omega_2} \subseteq \mathcal{D}_{\mathcal{A}}^{\mathcal{X}}$
  (`verifSublevelSet_omega2_subset_safeRobustDOA`), they do not imply
  $\mathcal{A} \subseteq \mathbb{W}_{\omega_2}$:
  1. When $\mathcal{A}$ is a nonsingleton compact RIS, even a continuous candidate
     $\omega_{\mathrm{nn}}$ vanishing at a point $a \in \mathcal{A}$ with nonempty sublevel sets
     can enclose only a proper subset of $\mathcal{A}$.
  2. Even for a singleton equilibrium $\mathcal{A} = \{0\}$, if $\omega_{\mathrm{nn}}$ never takes
     values $\le \omega_2$ on $\mathbb{X}_v$, then $\mathbb{W}_{\omega_2} = \emptyset$, satisfying
     `\eqref{eq:c2w2_inclusion}` and `\eqref{eq:dW}` vacuously while omitting $\{0\}$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2603_03082.counterexample_lemma26_nonsingleton_ris` in
    `Papers/arxiv_2603_03082/Verification.lean` constructs the 1D contraction $f(x, w) = x/2$ on
    $\mathbb{R}$ with $W = \{0\}$, $\mathcal{X} = (-2, 2)$, $\mathbb{X}_v = [-1, 1]$, nonsingleton
    compact RIS $\mathcal{A} = [-1/4, 1/4]$, $\nu(x) = x^2$, and continuous $\omega_{\mathrm{nn}}(x) = |x|$
    vanishing at $0 \in \mathcal{A}$ with nonempty sublevel sets for $\omega_1 = 1/16 < \omega_2 = 1/8$,
    satisfying all hypotheses of the lemma while $1/4 \in \mathcal{A} \setminus \mathbb{W}_{\omega_2}$.
  - `Papers.arxiv_2603_03082.counterexample_lemma26_singleton_empty` in
    `Papers/arxiv_2603_03082/Verification.lean` instantiates $\mathcal{A} = \{0\}$ with smooth
    $\omega_{\mathrm{nn}}(x) = x^2 + 1$, $\omega_1 = 0$, and $\omega_2 = 1/2$, satisfying all
    hypotheses while $\mathbb{W}_{\omega_2} = \emptyset$ omits $\{0\}$.
- **Sharp repairs**: `Papers/arxiv_2603_03082/Verification.lean` formalizes three complete repairs:
  1. Adding the explicit inclusion hypothesis $\mathcal{A} \subseteq \mathbb{W}_{\omega_2}$
     (`isSafeRobustROA_enlarge_neural`);
  2. Specializing to a singleton equilibrium $\mathcal{A} = \{x_{\mathrm{eq}}\}$ with
     $\omega_{\mathrm{nn}}$ continuous on $\mathbb{X}_v$ and $\mathbb{W}_{\omega_2}$ nonempty,
     where trajectory convergence forces $\omega_{\mathrm{nn}}(x_{\mathrm{eq}}) \le \omega_2$
     (`isSafeRobustROA_enlarge_neural_singleton`);
  3. Taking the union $\mathbb{E}_{c_2} \cup \mathbb{W}_{\omega_2}$, which unconditionally contains
     $\mathcal{A}$ and forms a safe robust ROA (`isSafeRobustROA_union_enlarge_neural`).
