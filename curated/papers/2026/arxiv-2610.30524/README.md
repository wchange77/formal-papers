# LLM2Cert: LLM Synthesis of Certificates with SMT/Lean Verification (`arXiv:2610.30524v1`)

## Source & Attribution

- **Title**: *LLM2Cert: LLM Synthesis of Certificates with SMT/Lean Verification*
- **Author(s)**: Zhipeng Cao, Peiyang Song, Nikolaus Vertovec, Weiru Cui, Zhihao Yang, Mingkang Liu, Luxia Lin, Bai Xue, Alessandro Abate
- **Copyright**: Copyright © 2026 Zhipeng Cao, Peiyang Song, Nikolaus Vertovec, Weiru Cui, Zhihao Yang, Mingkang Liu, Luxia Lin, Bai Xue, Alessandro Abate (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.30524 (`arXiv:2610.30524v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Formalization Summary

This development formalizes the mathematical foundations, certificate verification theorems, and running analytical example of Cao et al. (`arXiv:2610.30524v1`, Sections 2–3 and Appendix C) in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized scope**:
  - **Continuous-time and discrete-time closed-loop dynamical systems** (`EuclideanSpace ℝ (Fin n)` state space, feedback policies $\pi : \mathbb{R}^n \to \mathbb{R}^m$, admissible input sets $\mathcal{U} \subseteq \mathbb{R}^m$, forward trajectories $\phi_\pi^{x_0}$ on $[0, \infty)$ and $\mathbb{N}$, equilibrium points).
  - **Verification problem specifications (Problems 1–4)**: Lyapunov stability, local/global asymptotic stability, local/global exponential stability, region-of-attraction (ROA) containment, forward-invariant set synthesis, and finite-horizon trajectory safety (including the equivalence between trajectory safety and unreachability of $\mathcal{X}_U$).
  - **Certificate change operators (Equation (5))**: continuous-time Lie derivative $\mathcal{D}_\pi W(x) = \langle \nabla W(x), f_\pi(x) \rangle$ with trajectory chain rule, and discrete-time one-step difference $\mathcal{D}_\pi W(x) = W(F_\pi(x)) - W(x)$.
  - **Lyapunov stability and ROA certification (Theorem 1(1)–(4) and Corollary 1)**: complete proofs in both continuous time and discrete time, including LaSalle/Barbashin–Krasovskii-type compact invariant convergence and sublevel-set forward invariance.
  - **Barrier safety and forward-invariant set synthesis (Theorem 2, Corollaries 2–3, Remark 2)**: complete proofs in both continuous time and discrete time, including the two unsafe-set formulations ($\mathcal{X}_U \subseteq \mathcal{X}$ and $\mathcal{X}_U = \mathbb{R}^n \setminus \mathcal{X}$).
  - **Section 3 running example (`Extend-S011`, `sys:bb-s011-ext`)**: formal verification of all four proof obligations $O_1$–$O_4$, the exact trigonometric-rational Lie derivative identity, safety verification via Corollary 3, and forward-invariant set synthesis via Corollary 2, plus concrete 2-dimensional nonlinear and coupled witnesses instantiating every theorem.
- **Outside formalization scope**: Empirical benchmark construction (`DynaCertBench` catalog in Appendix F) and experimental solver/LLM evaluation (Sections 4–5 and Appendices A, B, D, E) are empirical/engineering components and are not formalized.

---

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2610.30524v1`) | Description | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Eq. (1), (3)–(4) | Closed-loop systems $f_\pi, F_\pi$ and trajectories $\phi_\pi^{x_0}$ | `closedLoop`, `InputAdmissible`, `IsContinuousTrajectory`, `discreteTrajectory`, `IsDiscreteTrajectory` | `Defs.lean` |
| Definition 1 | Equilibrium point ($f_\pi(x^\ast) = 0$ / $F_\pi(x^\ast) = x^\ast$) | `IsContinuousEquilibrium`, `IsDiscreteEquilibrium` | `Defs.lean` |
| Problem 1 (`prob:stability`) | Lyapunov, asymptotic, and exponential stability | `IsContinuousLyapunovStableOn`, `IsContinuousAsymptoticallyStableOn`, `IsContinuousGloballyAsymptoticallyStable`, `IsContinuousLocallyExponentiallyStable`, `IsContinuousGloballyExponentiallyStable` (and `IsDiscrete*`) | `Defs.lean` |
| Problem 2 (`prob:roa`) | Region-of-attraction containment $\mathcal{X}_I \subseteq \mathcal{R}_A(0)$ | `InContinuousROA`, `InDiscreteROA`, `sublevelSet`, `IsRadiallyUnbounded` | `Defs.lean` |
| Problem 3 (`prob:set_synthesis`) | Forward-invariant set synthesis | `IsContinuousForwardInvariant`, `IsContinuousSetSynthesisSolution`, `IsDiscreteForwardInvariant`, `IsDiscreteSetSynthesisSolution`, `superlevelSet` | `Defs.lean` |
| Problem 4 (`prob:safety`) | Trajectory safety verification | `IsContinuousSafe`, `isContinuousSafe_iff_not_exists_reach`, `IsDiscreteSafe`, `isDiscreteSafe_iff_not_exists_reach` | `Defs.lean` |
| Eq. (5) (`eq:certificate_change`) | Certificate change operator $\mathcal{D}_\pi W(x)$ | `lieDerivative`, `hasDerivWithinAt_comp_continuousTrajectory`, `discreteDifference`, `discreteDifference_trajectory_succ` | `Defs.lean` |
| Theorem 1(1) (`thm:lyapunov`) | Lyapunov stability | `continuous_lyapunov_stable`, `discrete_lyapunov_stable` | `Lyapunov.lean` |
| Theorem 1(2) (`thm:lyapunov`) | Asymptotic stability | `continuous_asymptotically_stable`, `discrete_asymptotically_stable` | `Lyapunov.lean` |
| Theorem 1(3) (`thm:lyapunov`) | Global asymptotic stability | `continuous_globally_asymptotically_stable`, `discrete_globally_asymptotically_stable` | `Lyapunov.lean` |
| Theorem 1(4) (`thm:lyapunov`) | Local and global exponential stability | `continuous_locally_exponentially_stable`, `continuous_globally_exponentially_stable`, `discrete_locally_exponentially_stable`, `discrete_locally_exponentially_stable_diff`, `discrete_globally_exponentially_stable`, `discrete_globally_exponentially_stable_diff` | `Lyapunov.lean` |
| Corollary 1 (`cor:roa`) | Region-of-attraction sublevel certification | `continuous_roa_of_sublevel`, `continuous_roa_of_lyapunov_sublevel`, `discrete_roa_of_sublevel`, `discrete_roa_of_lyapunov_sublevel` | `Lyapunov.lean` |
| Theorem 2 (`thm:barrier_safety`) | Barrier certificate no-exit safety | `continuous_barrier_no_exit`, `discrete_barrier_no_exit` | `Barrier.lean` |
| Corollary 2 (`cor:barrier_set_synthesis`) | Barrier forward-invariant set synthesis | `continuous_barrier_forward_invariant`, `continuous_barrier_set_synthesis`, `discrete_barrier_forward_invariant`, `discrete_barrier_set_synthesis` | `Barrier.lean` |
| Corollary 3 (`cor:barrier_safety`) | Barrier safety verification | `continuous_barrier_safety`, `discrete_barrier_safety` | `Barrier.lean` |
| Remark 2 (`rem:unsafe_set_choice`) | Global safe-set invariance ($\mathcal{X}_U = \mathbb{R}^n \setminus \mathcal{X}$) | `continuous_safe_set_invariance`, `discrete_safe_set_invariance` | `Barrier.lean` |
| Section 3.1–3.4 (`sys:bb-s011-ext`) | Running example `Extend-S011`, obligations $O_1$–$O_4$, Lie derivative identity, safety & invariance | `extendS011Dynamics`, `extendS011_lieDerivative_eq`, `extendS011_O1_admissible`, `extendS011_O2_initial`, `extendS011_O3_unsafe`, `extendS011_O4_lower_bound`, `extendS011_safe`, `extendS011_set_synthesis` | `Examples.lean` |
| Intended-domain witnesses | Joint 2-dimensional nonlinear/coupled witnesses for all theorems | `ctCoupled_all_lyapunov_certificates`, `ctCoupled_safe_set_invariance`, `dtCoupled_all_lyapunov_certificates`, `dtCoupled_all_barrier_certificates` | `Examples.lean` |

---

## Module Structure

- [`Papers/arxiv_2610_30524.lean`](Papers/arxiv_2610_30524/): Umbrella export module for the formalization.
- [`Papers/arxiv_2610_30524/Defs.lean`](Papers/arxiv_2610_30524/Defs.lean): Dynamical systems, trajectories, verification problems, level sets, and certificate change operators.
- [`Papers/arxiv_2610_30524/Lyapunov.lean`](Papers/arxiv_2610_30524/Lyapunov.lean): Lyapunov and exponential stability theorems and region-of-attraction corollaries.
- [`Papers/arxiv_2610_30524/Barrier.lean`](Papers/arxiv_2610_30524/Barrier.lean): Barrier safety theorem, set synthesis, safety verification, and safe-set invariance.
- [`Papers/arxiv_2610_30524/Examples.lean`](Papers/arxiv_2610_30524/Examples.lean): Running example `Extend-S011` and 2-dimensional intended-domain theorem witnesses.
- `## Formalization Notes`: Formalization formalization notes.

---

## Building

```bash
lake build
```
