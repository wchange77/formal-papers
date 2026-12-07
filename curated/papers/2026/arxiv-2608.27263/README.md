# Asymptotic Consensus and Flocking under Decaying Persistent Excitation on Rooted Digraphs

Lean 4 formalization of Chiara Cicolani, Elisa Continelli, and Cristina Pignotti,
*Asymptotic consensus and flocking under decaying persistent excitation on rooted digraphs*
(`arXiv:2608.27263v1`).

## Formalization Notes

Notes on Chiara Cicolani, Elisa Continelli, and Cristina Pignotti, *Asymptotic consensus and
flocking under decaying persistent excitation on rooted digraphs* (`arXiv:2608.27263v1`).

None.

## Source & Attribution

- **Title**: *Asymptotic consensus and flocking under decaying persistent excitation on rooted digraphs*
- **Author(s)**: Chiara Cicolani, Elisa Continelli, Cristina Pignotti
- **Copyright**: Copyright © 2026 Chiara Cicolani, Elisa Continelli, Cristina Pignotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.27263 (`arXiv:2608.27263v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, preliminary lemmas, contraction propositions, main
asymptotic alignment theorems, zero-decay (`β = 0`) remarks, and non-equilibrium joint
inhabitation witnesses of `arXiv:2608.27263v1` for finite multi-agent systems (`|V| ≥ 2`) in
`ℝ^d` (`EuclideanSpace ℝ (Fin d)`). Every theorem and lemma is proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom axioms.

## Module Map

- [`Papers/arxiv_2608_27263.lean`](Papers/arxiv_2608_27263/): top-level umbrella module importing all
  seven formalization modules.
- [`Preliminaries.lean`](Papers/arxiv_2608_27263/Preliminaries.lean): directed graph adjacency indicators, in-neighborhoods,
  loopless in-degree bounds, strong connectivity, rooted digraphs, maximal distance from the root
  `γ_r`, generalized persistent excitation (`GPE`), and affine-power series divergence/convergence
  estimates (Section 2).
- [`DelayedComparison.lean`](Papers/arxiv_2608_27263/DelayedComparison.lean): Carathéodory linear delayed alignment
  dynamics, epoch intervals `I_n`, directional extrema `m_n^v` and `M_n^v`, generalized diameters
  `D_n`, Gronwall comparison estimates, and uniform trajectory norm bounds (Section 3.1).
- [`PathContraction.lean`](Papers/arxiv_2608_27263/PathContraction.lean): inductive rooted-path contraction across epochs
  (`Proposition 3.6` and `Proposition 4.9`), logarithmic-product diameter decay, and exponential
  decay under constant contraction rates.
- [`FirstOrderConsensus.lean`](Papers/arxiv_2608_27263/FirstOrderConsensus.lean): first-order delayed Hegselmann–Krause
  alignment model, asymptotic consensus (`Theorem 3.1`), exponential consensus when `β = 0`
  (`Remark 3.8`), and a non-equilibrium joint inhabitation witness on a three-agent rooted out-star
  at the critical decay exponent `β = 1 / γ_r` (Section 3).
- [`SecondOrderEstimates.lean`](Papers/arxiv_2608_27263/SecondOrderEstimates.lean): second-order delayed Cucker–Smale
  model, radial influence regularity and integral divergence relations, velocity norm and delayed
  position bounds, auxiliary function `ϕ(t)`, and epoch velocity contraction estimates (Section 4).
- [`SecondOrderFlocking.lean`](Papers/arxiv_2608_27263/SecondOrderFlocking.lean): polynomial comparison contraction
  sequence `Γ̂_n`, stretched-exponential velocity diameter decay, integrability of `d_V` on
  `[0, +∞)`, unconditional asymptotic flocking (`Theorem 4.1`), and a non-equilibrium joint
  inhabitation witness on a three-agent rooted out-star (Section 4).
- [`ZeroBetaFlocking.lean`](Papers/arxiv_2608_27263/ZeroBetaFlocking.lean): Lyapunov functional analysis `ℰ(t)` and
  `𝒲(t)` for `β = 0` establishing uniform position diameter boundedness and exponential velocity
  flocking under the weaker integral divergence condition (`Remark 4.12`).

## Correspondence with `arXiv:2608.27263v1`

| Paper Reference | Topic | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2, Def. 2.1–2.3 | Adjacency matrix `χ_{ij}`, in-neighborhood `𝒩_i`, in-degree `N_i`, strong connectivity, rootedness, distance from root `γ_r` | `Digraph.adjIndicator`, `Digraph.inNeighborSet`, `Digraph.inDegree`, `Digraph.IsStronglyConnected`, `Digraph.IsRootedAt`, `Digraph.ecc` |
| Section 2, Def. 2.4 (eq. (2.5)) | Generalized Persistence Excitation Condition (`GPE`) | `DelayedAlignment.IsBoundedWeightFamily`, `DelayedAlignment.IsPersistentlyExcited` |
| Section 3, Def. 3.1 (eq. (3.8)) | First-order delayed alignment system and asymptotic consensus | `DelayedAlignment.IsFirstOrderAlignmentSol`, `DelayedAlignment.solDiam`, `DelayedAlignment.ConvergesToConsensus` |
| Section 3, Theorem 3.1 | Asymptotic consensus on rooted digraphs for `0 ≤ β ≤ 1 / γ_r` | `DelayedAlignment.convergesToConsensus_of_isRootedAt` |
| Section 3.1, Def. 3.2–3.3, Lem. 3.3–3.5 | Epoch intervals `I_n`, directional extrema `m_n^v, M_n^v`, generalized diameters `D_n`, uniform norm bound `C_0` | `DelayedAlignment.epochInterval`, `DelayedAlignment.epochScalarMin`, `DelayedAlignment.epochScalarMax`, `DelayedAlignment.epochGenDiam`, `DelayedAlignment.norm_le_initNormBound` |
| Section 3.1, Prop. 3.6 | Two-sided rooted-path contraction across epochs (`Γ_n`) | `DelayedAlignment.inner_mem_Icc_epochContractionFactor`, `DelayedAlignment.epochContractionFactor` |
| Section 3.1, Remark 3.8 | Exponential consensus decay when `β = 0` | `DelayedAlignment.firstOrder_solDiam_le_exp_decay_of_beta_zero` |
| Section 4, Def. 4.1 | Second-order delayed Cucker–Smale system and unconditional asymptotic flocking | `DelayedAlignment.IsSecondOrderAlignmentSol`, `DelayedAlignment.ExhibitsAsymptoticFlocking` |
| Section 4, Theorem 4.1 | Asymptotic flocking on rooted digraphs for `(η + β) γ_r < 1` | `DelayedAlignment.exhibitsAsymptoticFlocking_of_isRootedAt` |
| Section 4, Remark 4.2 | Integral divergence implication and classical `γ_r = 1` specialization | `DelayedAlignment.eta_mul_ecc_lt_one_and_beta_lt`, `DelayedAlignment.tendsto_integral_minInfluencePrefix_pow_atTop`, `DelayedAlignment.tendsto_integral_minInfluencePrefix_pow_iff_of_antitoneOn_ecc_one` |
| Section 4.1, Def. 4.2–4.3, Lem. 4.4–4.7 | Velocity extrema `r_n^v, R_n^v`, generalized velocity diameters `F_n`, velocity bound `C_0^V`, delayed position bound `M_0^X` | `DelayedAlignment.secondOrder_vel_norm_le_initNormBound`, `DelayedAlignment.secondOrder_norm_pos_sub_delayed_le` |
| Section 4.1, Def. 4.4, Prop. 4.9, Rem. 4.11 | Auxiliary function `ϕ(t)`, rooted-path velocity contraction (`Γ̃_n`), and `F_{n+1} ≤ (1 - Γ̃_n) F_n` | `DelayedAlignment.secondOrderAuxPhi`, `DelayedAlignment.secondOrderContractionFactor`, `DelayedAlignment.secondOrder_inner_mem_Icc_epochInterval`, `DelayedAlignment.secondOrder_epochGenDiam_succ_le_one_sub_mul` |
| Section 4.1, Equations `(4.30)`–`(4.35)` | Polynomial comparison factor `Γ̂_n`, stretched-exponential decay of `d_V`, and integrability of `d_V` | `DelayedAlignment.secondOrderComparisonFactor`, `DelayedAlignment.secondOrder_velDiam_le_stretched_exp`, `DelayedAlignment.secondOrder_integrableOn_velDiam_Ici`, `DelayedAlignment.secondOrder_posDiam_bdd` |
| Section 4.1, Remark 4.12 | Lyapunov functional `ℰ(t), 𝒲(t)` and exponential flocking for `β = 0` under eq. (4.6) | `DelayedAlignment.lyapE`, `DelayedAlignment.lyapW`, `DelayedAlignment.secondOrder_velDiam_le_exp_decay_of_zero_beta`, `DelayedAlignment.exhibitsAsymptoticFlocking_of_zero_beta_integral_tendsto` |
