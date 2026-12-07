module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, "Exponential
   Consensus through Z-Control in High-Order Multi-Agent Systems", arXiv:2511.19252 (v1),
   https://arxiv.org/abs/2511.19252v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19252.CuckerSmale
public import Papers.arxiv_2511_19252.IndirectControl

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Indirect Z-Control for Second- and Third-Order Cucker–Smale Flocking Models

Formalization under standard Lean axioms of indirect Z-control for second-order and third-order
Cucker–Smale multi-agent flocking systems:

1. **Second-order indirect velocity control via positions**: `cs2PosIndirectRHS`,
   `sum_cs2PosIndirectRHS_eq_zero`, `hasDerivAt_secondOrder_cs2_posIndirect`, exact equivalence
   between the damped error ODE and the block linear system
   (`cs2_posIndirect_errorODE_iff_blockAction`, `cs2_posIndirect_errorODE_iff_blockMatrix`), and
   closed-loop stabilization (`cuckerSmale2_posIndirect_consensus`).
2. **Third-order indirect acceleration control via positions**: `cs3PosIndirectRHS`,
   `sum_cs3PosIndirectRHS_eq_zero`, `hasDerivAt_secondOrder_cs3_posIndirect`, equivalence between
   the acceleration error ODE and the block linear system
   (`cs3_posIndirect_errorODE_iff_blockAction`, `cs3_posIndirect_errorODE_iff_blockMatrix`), and
   closed-loop stabilization (`cuckerSmale3_posIndirect_consensus`).
3. **Third-order indirect acceleration control via velocities**:
   `hasDerivAt_secondOrder_cs3_velIndirect`, `hasDerivAt_thirdOrder_cs3_velIndirect`,
   `cs3VelIndirectRHS` (with `(z l - z k)`), `cs3VelIndirectRHSPaper` (with `(z k - z l)`),
   zero-sum compatibility (`sum_cs3VelIndirectRHS_eq_zero`,
   `sum_cs3VelIndirectRHSPaper_eq_zero`), block-system equivalence
   (`cs3_velIndirect_errorODE_iff_blockAction`, `cs3_velIndirect_errorODE_iff_blockMatrix`), and
   stabilization (`cuckerSmale3_velIndirect_consensus`).
4. **Non-degenerate witnesses and sign-discrepancy counterexample**: equilateral-triangle smooth
   global trajectories on `Fin 3` in `EuclideanSpace ℝ (Fin 2)` (`β = 1 > 1 / 2`, `K = 1`,
   `lam = 1 / 2`) for all three indirect designs, and a closed-form counterexample separating
   `cs3VelIndirectRHS` from `cs3VelIndirectRHSPaper`.

## Main declarations

- `cs2PosIndirectRHS`, `sum_cs2PosIndirectRHS_eq_zero`, `hasDerivAt_secondOrder_cs2_posIndirect`,
  `cs2_posIndirect_errorODE_iff_blockAction`, `cs2_posIndirect_errorODE_iff_blockMatrix`,
  `cuckerSmale2_posIndirect_consensus`, `cuckerSmale2_posIndirect_consensus_of_blockMatrix`
- `cs3PosIndirectRHS`, `sum_cs3PosIndirectRHS_eq_zero`, `hasDerivAt_secondOrder_cs3_posIndirect`,
  `cs3_posIndirect_errorODE_iff_blockAction`, `cs3_posIndirect_errorODE_iff_blockMatrix`,
  `cuckerSmale3_posIndirect_consensus`, `cuckerSmale3_posIndirect_consensus_of_blockMatrix`
- `hasDerivAt_secondOrder_cs3_velIndirect`, `cs3VelIndirectRHS`, `cs3VelIndirectRHSPaper`,
  `cs3VelIndirectRHSPaper_sub_cs3VelIndirectRHS`, `sum_cs3VelIndirectRHS_eq_zero`,
  `sum_cs3VelIndirectRHSPaper_eq_zero`, `hasDerivAt_thirdOrder_cs3_velIndirect`,
  `cs3_velIndirect_errorODE_iff_blockAction`, `cs3_velIndirect_errorODE_iff_blockMatrix`,
  `cuckerSmale3_velIndirect_consensus`, `cuckerSmale3_velIndirect_consensus_of_blockMatrix`
- `cuckerSmale2_posIndirect_witness`, `cuckerSmale3_posIndirect_witness`,
  `cuckerSmale3_velIndirect_witness`, `cs3_velIndirect_paperRHS_discrepancy_witness`

## Source correspondence

Corresponds to `arXiv:2511.19252v1`, Sections 4.2.2, 4.3.2, 4.3.3, and 5:
- Section 4.2.2 (`\eqref{eq:error}`, Remark 2, `\eqref{eq:R_iuno}`, `\eqref{eq:syst1}`) and
  Section 5 Theorem 3: `cs2PosIndirectRHS` through
  `cuckerSmale2_posIndirect_consensus`.
- Section 4.3.2 (`\eqref{eq:error2}`, Remark 3, `\eqref{eq:R_idue}`, `\eqref{eq:syst2}`) and
  Section 5 Theorem 4: `cs3PosIndirectRHS` through
  `cuckerSmale3_posIndirect_consensus`.
- Section 4.3.3 (`\eqref{eq:third-order-z}`, `\eqref{eq:ddotz}`, `\eqref{eq:dddotz}`,
  `\eqref{eq:R_itre}`, `\eqref{eq:syst3}`) and Section 5 Theorem 5:
  `hasDerivAt_secondOrder_cs3_velIndirect` through `cuckerSmale3_velIndirect_consensus`.

## Formalization Notes

1. **Sign of the triple-sum factor in Section 4.3.3 `\eqref{eq:dddotz}` and `\eqref{eq:R_itre}`
   (lines 1533 and 1584, `arXiv:2511.19252v1`)**: Differentiating `\eqref{eq:ddotz-pre}` and
   substituting `\dot{z}_k = \sum_{\ell=1}^N a_{k\ell}(x)(z_\ell - z_k)` into
   `(a_{jk}(x) - a_{ik}(x))\dot{z}_k` yields `(z_\ell - z_k)` (`cs3VelIndirectRHS`) rather than
   `(z_k - z_\ell)` (`cs3VelIndirectRHSPaper`). Both satisfy zero-sum compatibility
   (`sum_cs3VelIndirectRHS_eq_zero`, `sum_cs3VelIndirectRHSPaper_eq_zero`), while
   `cs3_velIndirect_paperRHS_discrepancy_witness` exhibits a smooth three-agent trajectory
   solving `\eqref{eq:third-order-z}` and `L_B U = -cs3VelIndirectRHS` identically in time for
   which `L_B U = -cs3VelIndirectRHSPaper` fails at `t = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19252

open Filter Set Topology
open scoped ContDiff InnerProductSpace Matrix

section PrivateHelpers

private lemma indirectBlockMatrix_eq_neg_stackAgents_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (b : Matrix ι ι ℝ) (x w u R : ι → EuclideanSpace ℝ (Fin d)) :
    (indirectBlockMatrix b x w).toEuclideanLin (stackAgents u) = -stackAgents R ↔
      ∀ i, indirectBlockAction b x w u i = -R i := by
  rw [indirectBlockMatrix_toEuclideanLin_stackAgents, ← stackAgents_neg]
  refine ⟨fun h i ↦ ?_, fun h ↦ congrArg stackAgents (funext h)⟩
  have hu := congrArg unstackAgents h
  rw [unstackAgents_stackAgents, unstackAgents_stackAgents] at hu; exact congrFun hu i

private lemma deriv_sub_const_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (c : E) : deriv (fun s ↦ f s - c) = deriv f :=
  funext fun _ ↦ deriv_sub_const c

private lemma iteratedDeriv_sub_const_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℝ → E) (c : E) (t : ℝ) :
    iteratedDeriv (n + 1) (fun s ↦ f s - c) t = iteratedDeriv (n + 1) f t := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_sub_const_fun]

private lemma hasDerivAt_csWeight_interaction_sum_posAdd {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K β : ℝ) {x v u w : ℝ → ι → E} {t : ℝ} (i : ι)
    (hx : ∀ j, HasDerivAt (fun s ↦ x s j) (v t j + u t j) t)
    (hw : ∀ j, HasDerivAt (fun s ↦ w s j)
      (∑ k, csWeight K β (x t) j k • (w t k - w t j)) t) :
    HasDerivAt (fun s ↦ ∑ j, csWeight K β (x s) i j • (w s j - w s i))
      (indirectBlockAction (csDerivWeight K β (x t)) (x t) (w t) (u t) i +
        (∑ j, csDerivWeight K β (x t) i j •
          (inner ℝ (x t i - x t j) (v t i - v t j)) • (w t j - w t i)) +
        (∑ j, ∑ k, (csWeight K β (x t) i j *
          (csWeight K β (x t) j k - csWeight K β (x t) i k)) • w t k) +
        (((csWeight K β (x t)).outWeight i) ^ 2) • w t i -
        ∑ j, (csWeight K β (x t) i j * (csWeight K β (x t)).outWeight j) • w t j) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j, csWeight K β (x s) i j • (w s j - w s i))
      (∑ j, (csWeight K β (x t) i j •
          ((∑ k, csWeight K β (x t) j k • (w t k - w t j)) -
            (∑ k, csWeight K β (x t) i k • (w t k - w t i))) +
        (csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (v t i - v t j) +
          csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (u t i - u t j)) •
          (w t j - w t i))) t :=
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_csWeight_of_add K β (hx i) (hx j)).fun_smul ((hw j).fun_sub (hw i))
  have hsplit : (∑ j, (csWeight K β (x t) i j •
        ((∑ k, csWeight K β (x t) j k • (w t k - w t j)) -
          (∑ k, csWeight K β (x t) i k • (w t k - w t i))) +
      (csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (v t i - v t j) +
        csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (u t i - u t j)) •
        (w t j - w t i))) =
      indirectBlockAction (csDerivWeight K β (x t)) (x t) (w t) (u t) i +
        (∑ j, csDerivWeight K β (x t) i j •
          (inner ℝ (x t i - x t j) (v t i - v t j)) • (w t j - w t i)) +
        (∑ j, ∑ k, (csWeight K β (x t) i j *
          (csWeight K β (x t) j k - csWeight K β (x t) i k)) • w t k) +
        (((csWeight K β (x t)).outWeight i) ^ 2) • w t i -
        ∑ j, (csWeight K β (x t) i j * (csWeight K β (x t)).outWeight j) • w t j := by
    simp_rw [add_smul, smul_smul, Finset.sum_add_distrib,
      sum_cs_interaction_diff_expand (csWeight K β (x t)) (w t) i, indirectBlockAction_apply]
    simp_rw [smul_smul]; abel
  rwa [hsplit] at hsum

private lemma posIndirect_errorODE_eq_blockAction_add_rhs {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K β : ℝ} {x₀ v u w : ℝ → ι → E}
    (hx₀ : ∀ t i, HasDerivAt (fun s ↦ x₀ s i) (v t i + u t i) t)
    (hw : ∀ t i, HasDerivAt (fun s ↦ w s i)
      (∑ j, csWeight K β (x₀ t) i j • (w t j - w t i)) t)
    (hmean : ∀ t, agentMean (w t) = agentMean (w 0)) (lam t : ℝ) (i : ι) :
    iteratedDeriv 2 (fun s ↦ w s i) t + (2 * lam) • deriv (fun s ↦ w s i) t +
        (lam ^ 2) • (w t i - agentMean (w 0)) =
      indirectBlockAction (csDerivWeight K β (x₀ t)) (x₀ t) (w t) (u t) i +
        posIndirectRHS lam (csWeight K β (x₀ t)) (csDerivWeight K β (x₀ t))
          (x₀ t) (v t) (w t) i := by
  have hderiv1 : deriv (fun s ↦ w s i) =
      fun s ↦ ∑ j, csWeight K β (x₀ s) i j • (w s j - w s i) :=
    funext fun s ↦ (hw s i).deriv
  have hd2 := (hasDerivAt_csWeight_interaction_sum_posAdd K β i (hx₀ t) (hw t)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1, hd2, ← hderiv1, (hw t i).deriv,
    ← hmean t, posIndirectRHS_def]
  abel

private lemma posIndirect_consensus_core {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {r : Fin k} {lam K β : ℝ} (hlam : 0 < lam) {u : ℝ → ι → E}
    {x : Fin (k + 1) → ℝ → ι → E} (hx : IsIndirectControlledSol r (csWeight K β) u x)
    (hreg : ∀ i, ContDiff ℝ 2 (fun s ↦ x (Fin.last k) s i))
    (hode : ∀ t i, iteratedDeriv 2 (fun s ↦ x (Fin.last k) s i) t +
      (2 * lam) • deriv (fun s ↦ x (Fin.last k) s i) t +
      (lam ^ 2) • (x (Fin.last k) t i - agentMean (x (Fin.last k) 0)) = 0) :
    (∀ t, agentMean (x (Fin.last k) t) = agentMean (x (Fin.last k) 0)) ∧
      (∀ t i, x (Fin.last k) t i = agentMean (x (Fin.last k) 0) + Real.exp (-lam * t) •
        (x (Fin.last k) 0 i - agentMean (x (Fin.last k) 0) + t •
          ((∑ j, csWeight K β (x 0 0) i j • (x (Fin.last k) 0 j - x (Fin.last k) 0 i)) +
            lam • (x (Fin.last k) 0 i - agentMean (x (Fin.last k) 0))))) ∧
      AchievesTopConsensus (x (Fin.last k)) ∧
      Tendsto (fun t ↦ consensusParam (x (Fin.last k) t)) atTop (𝓝 0) := by
  have hbal : ∀ t, (csWeight K β (x 0 t)).IsWeightBalanced :=
    fun t ↦ isWeightBalanced_csWeight K β (x 0 t)
  have hcf : ∀ t i, x (Fin.last k) t i = agentMean (x (Fin.last k) 0) + Real.exp (-lam * t) •
      (x (Fin.last k) 0 i - agentMean (x (Fin.last k) 0) + t •
        ((∑ j, csWeight K β (x 0 0) i j • (x (Fin.last k) 0 j - x (Fin.last k) 0 i)) +
          lam • (x (Fin.last k) 0 i - agentMean (x (Fin.last k) 0)))) := fun t i ↦ by
    have hsol := eq_closedForm_of_secondOrder_consensusError hreg hode t i
    rwa [(hx.2.2 0 i).deriv] at hsol
  have hdamp : ∀ t i, agentDampedError lam (x (Fin.last k)) 2 t i = 0 := fun t i ↦ by
    have hmean := agentMean_top_eq_initial_of_isIndirectControlledSol hx hbal
    rw [agentDampedError_eq_dampedError_topConsensusError hmean 2 t i]
    have htop : (fun s ↦ topConsensusError (x (Fin.last k)) s i) =
        fun s ↦ x (Fin.last k) s i - agentMean (x (Fin.last k) 0) := rfl
    rw [htop, ODE.dampedError_two ((hreg i).sub contDiff_const) t,
      iteratedDeriv_sub_const_succ 1, deriv_sub_const_fun]
    exact hode t i
  have hhier := indirectZControl_hierarchy_consensus hlam hx hbal hreg hdamp
  exact ⟨hhier.1, hcf, hhier.2.2.1, hhier.2.2.2⟩

end PrivateHelpers

/-! ### 1. Second-Order Cucker–Smale Indirect Velocity Control via Positions -/

section SecondOrderPosIndirect

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second-order position-actuated indirect Z-control right-hand side specialized to
`csWeight K β x` and `csDerivWeight K β x`. -/
noncomputable def cs2PosIndirectRHS (lam K β : ℝ) (x v : ι → E) (i : ι) : E :=
  posIndirectRHS lam (csWeight K β x) (csDerivWeight K β x) x v v i
theorem cs2PosIndirectRHS_def (lam K β : ℝ) (x v : ι → E) (i : ι) :
    cs2PosIndirectRHS lam K β x v i =
      posIndirectRHS lam (csWeight K β x) (csDerivWeight K β x) x v v i := rfl
@[simp, grind =]
theorem cs2PosIndirectRHS_apply (lam K β : ℝ) (x v : ι → E) (i : ι) :
    cs2PosIndirectRHS lam K β x v i =
      posIndirectRHS lam (csWeight K β x) (csDerivWeight K β x) x v v i := rfl

/-- Explicit expanded formula for `cs2PosIndirectRHS` in terms of `csWeight`, `csDerivWeight`,
and `outWeight`. -/
theorem cs2PosIndirectRHS_eq (lam K β : ℝ) (x v : ι → E) (i : ι) :
    cs2PosIndirectRHS lam K β x v i =
      (∑ j, csDerivWeight K β x i j • (inner ℝ (x i - x j) (v i - v j)) • (v j - v i)) +
        (∑ j, ∑ k, (csWeight K β x i j * (csWeight K β x j k - csWeight K β x i k)) • v k) +
        (((csWeight K β x).outWeight i) ^ 2) • v i -
        (∑ j, (csWeight K β x i j * (csWeight K β x).outWeight j) • v j) +
        (2 * lam) • (∑ j, csWeight K β x i j • (v j - v i)) +
        (lam ^ 2) • (v i - agentMean v) := rfl

/-- Zero-sum compatibility of `cs2PosIndirectRHS` on any nonempty finite agent set. -/
theorem sum_cs2PosIndirectRHS_eq_zero [Nonempty ι] (lam K β : ℝ) (x v : ι → E) :
    ∑ i, cs2PosIndirectRHS lam K β x v i = 0 :=
  sum_posIndirectRHS_eq_zero lam (isWeightBalanced_csWeight K β x) (isSymm_csDerivWeight K β x)
    x v v

/-- Exact second-order velocity derivative identity along a second-order position-actuated
Cucker–Smale indirect control trajectory. -/
theorem hasDerivAt_secondOrder_cs2_posIndirect {K β : ℝ} {u : ℝ → ι → E}
    {x : Fin 2 → ℝ → ι → E}
    (hx : IsIndirectControlledSol (0 : Fin 1) (csWeight K β) u x) (t : ℝ) (i : ι) :
    HasDerivAt (fun s ↦ ∑ j, csWeight K β (x 0 s) i j • (x 1 s j - x 1 s i))
      (indirectBlockAction (csDerivWeight K β (x 0 t)) (x 0 t) (x 1 t) (u t) i +
        (∑ j, csDerivWeight K β (x 0 t) i j •
          (inner ℝ (x 0 t i - x 0 t j) (x 1 t i - x 1 t j)) • (x 1 t j - x 1 t i)) +
        (∑ j, ∑ k, (csWeight K β (x 0 t) i j *
          (csWeight K β (x 0 t) j k - csWeight K β (x 0 t) i k)) • x 1 t k) +
        (((csWeight K β (x 0 t)).outWeight i) ^ 2) • x 1 t i -
        ∑ j, (csWeight K β (x 0 t) i j * (csWeight K β (x 0 t)).outWeight j) • x 1 t j) t :=
  hasDerivAt_csWeight_interaction_sum_posAdd K β i (hx.1 t) (hx.2.2 t)

/-- Equivalence between the second-order damped velocity error ODE and the agentwise block linear
system along any second-order position-actuated Cucker–Smale trajectory. -/
theorem cs2_posIndirect_errorODE_iff_blockAction {K β : ℝ} {u : ℝ → ι → E}
    {x : Fin 2 → ℝ → ι → E}
    (hx : IsIndirectControlledSol (0 : Fin 1) (csWeight K β) u x) (lam t : ℝ) :
    (∀ i, iteratedDeriv 2 (fun s ↦ x 1 s i) t + (2 * lam) • deriv (fun s ↦ x 1 s i) t +
        (lam ^ 2) • (x 1 t i - agentMean (x 1 0)) = 0) ↔
      ∀ i, indirectBlockAction (csDerivWeight K β (x 0 t)) (x 0 t) (x 1 t) (u t) i =
        -cs2PosIndirectRHS lam K β (x 0 t) (x 1 t) i := by
  refine forall_congr' fun i ↦ ?_
  have heq : iteratedDeriv 2 (fun s ↦ x 1 s i) t + (2 * lam) • deriv (fun s ↦ x 1 s i) t +
        (lam ^ 2) • (x 1 t i - agentMean (x 1 0)) =
      indirectBlockAction (csDerivWeight K β (x 0 t)) (x 0 t) (x 1 t) (u t) i +
        cs2PosIndirectRHS lam K β (x 0 t) (x 1 t) i :=
    posIndirect_errorODE_eq_blockAction_add_rhs hx.1 hx.2.2
      (agentMean_top_eq_initial_of_isIndirectControlledSol hx
        (fun s ↦ isWeightBalanced_csWeight K β (x 0 s))) lam t i
  rw [heq, add_eq_zero_iff_eq_neg]

/-- Equivalence between the second-order damped velocity error ODE and the stacked Euclidean
block matrix linear system on `EuclideanSpace ℝ (Fin d)`. -/
theorem cs2_posIndirect_errorODE_iff_blockMatrix {d : ℕ} {K β : ℝ}
    {u : ℝ → ι → EuclideanSpace ℝ (Fin d)}
    {x : Fin 2 → ℝ → ι → EuclideanSpace ℝ (Fin d)}
    (hx : IsIndirectControlledSol (0 : Fin 1) (csWeight K β) u x) (lam t : ℝ) :
    (∀ i, iteratedDeriv 2 (fun s ↦ x 1 s i) t + (2 * lam) • deriv (fun s ↦ x 1 s i) t +
        (lam ^ 2) • (x 1 t i - agentMean (x 1 0)) = 0) ↔
      (indirectBlockMatrix (csDerivWeight K β (x 0 t)) (x 0 t) (x 1 t)).toEuclideanLin
          (stackAgents (u t)) =
        -stackAgents (cs2PosIndirectRHS lam K β (x 0 t) (x 1 t)) :=
  (cs2_posIndirect_errorODE_iff_blockAction hx lam t).trans
    (indirectBlockMatrix_eq_neg_stackAgents_iff _ _ _ _ _).symm

/-- Closed-loop stabilization for second-order Cucker–Smale indirect velocity control via
positions: for `0 < lam` and any `C²`-in-velocity trajectory solving the indirect block system on a
nonempty finite agent set, the mean velocity is conserved, every agent velocity follows the exact
first-degree polynomial-exponential formula, and asymptotic velocity consensus holds. -/
theorem cuckerSmale2_posIndirect_consensus [Nonempty ι] {lam K β : ℝ} (hlam : 0 < lam)
    {u : ℝ → ι → E} {x : Fin 2 → ℝ → ι → E}
    (hx : IsIndirectControlledSol (0 : Fin 1) (csWeight K β) u x)
    (hreg : ∀ i, ContDiff ℝ 2 (fun s ↦ x 1 s i))
    (hsys : ∀ t i, indirectBlockAction (csDerivWeight K β (x 0 t)) (x 0 t) (x 1 t) (u t) i =
      -cs2PosIndirectRHS lam K β (x 0 t) (x 1 t) i) :
    (∀ t, agentMean (x 1 t) = agentMean (x 1 0)) ∧
      (∀ t i, x 1 t i = agentMean (x 1 0) + Real.exp (-lam * t) •
        (x 1 0 i - agentMean (x 1 0) + t •
          ((∑ j, csWeight K β (x 0 0) i j • (x 1 0 j - x 1 0 i)) +
            lam • (x 1 0 i - agentMean (x 1 0))))) ∧
      AchievesTopConsensus (x 1) ∧
      Tendsto (fun t ↦ consensusParam (x 1 t)) atTop (𝓝 0) :=
  posIndirect_consensus_core hlam hx hreg fun t ↦
    (cs2_posIndirect_errorODE_iff_blockAction hx lam t).mpr (hsys t)

/-- Stacked Euclidean matrix corollary of `cuckerSmale2_posIndirect_consensus` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem cuckerSmale2_posIndirect_consensus_of_blockMatrix [Nonempty ι] {d : ℕ} {lam K β : ℝ}
    (hlam : 0 < lam) {u : ℝ → ι → EuclideanSpace ℝ (Fin d)}
    {x : Fin 2 → ℝ → ι → EuclideanSpace ℝ (Fin d)}
    (hx : IsIndirectControlledSol (0 : Fin 1) (csWeight K β) u x)
    (hreg : ∀ i, ContDiff ℝ 2 (fun s ↦ x 1 s i))
    (hsys : ∀ t, (indirectBlockMatrix (csDerivWeight K β (x 0 t)) (x 0 t) (x 1 t)).toEuclideanLin
        (stackAgents (u t)) =
      -stackAgents (cs2PosIndirectRHS lam K β (x 0 t) (x 1 t))) :
    (∀ t, agentMean (x 1 t) = agentMean (x 1 0)) ∧
      (∀ t i, x 1 t i = agentMean (x 1 0) + Real.exp (-lam * t) •
        (x 1 0 i - agentMean (x 1 0) + t •
          ((∑ j, csWeight K β (x 0 0) i j • (x 1 0 j - x 1 0 i)) +
            lam • (x 1 0 i - agentMean (x 1 0))))) ∧
      AchievesTopConsensus (x 1) ∧
      Tendsto (fun t ↦ consensusParam (x 1 t)) atTop (𝓝 0) :=
  cuckerSmale2_posIndirect_consensus hlam hx hreg
    (fun t ↦ (indirectBlockMatrix_eq_neg_stackAgents_iff _ _ _ _ _).mp (hsys t))

end SecondOrderPosIndirect

/-! ### 2. Third-Order Cucker–Smale Indirect Acceleration Control via Positions -/

section ThirdOrderPosIndirect

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Third-order position-actuated indirect Z-control right-hand side specialized to
`csWeight K β x` and `csDerivWeight K β x`. -/
noncomputable def cs3PosIndirectRHS (lam K β : ℝ) (x v z : ι → E) (i : ι) : E :=
  posIndirectRHS lam (csWeight K β x) (csDerivWeight K β x) x v z i
theorem cs3PosIndirectRHS_def (lam K β : ℝ) (x v z : ι → E) (i : ι) :
    cs3PosIndirectRHS lam K β x v z i =
      posIndirectRHS lam (csWeight K β x) (csDerivWeight K β x) x v z i := rfl
@[simp, grind =]
theorem cs3PosIndirectRHS_apply (lam K β : ℝ) (x v z : ι → E) (i : ι) :
    cs3PosIndirectRHS lam K β x v z i =
      posIndirectRHS lam (csWeight K β x) (csDerivWeight K β x) x v z i := rfl

/-- Explicit expanded formula for `cs3PosIndirectRHS` in terms of `csWeight`, `csDerivWeight`,
and `outWeight`. -/
theorem cs3PosIndirectRHS_eq (lam K β : ℝ) (x v z : ι → E) (i : ι) :
    cs3PosIndirectRHS lam K β x v z i =
      (∑ j, csDerivWeight K β x i j • (inner ℝ (x i - x j) (v i - v j)) • (z j - z i)) +
        (∑ j, ∑ k, (csWeight K β x i j * (csWeight K β x j k - csWeight K β x i k)) • z k) +
        (((csWeight K β x).outWeight i) ^ 2) • z i -
        (∑ j, (csWeight K β x i j * (csWeight K β x).outWeight j) • z j) +
        (2 * lam) • (∑ j, csWeight K β x i j • (z j - z i)) +
        (lam ^ 2) • (z i - agentMean z) := rfl

/-- Zero-sum compatibility of `cs3PosIndirectRHS` on any nonempty finite agent set. -/
theorem sum_cs3PosIndirectRHS_eq_zero [Nonempty ι] (lam K β : ℝ) (x v z : ι → E) :
    ∑ i, cs3PosIndirectRHS lam K β x v z i = 0 :=
  sum_posIndirectRHS_eq_zero lam (isWeightBalanced_csWeight K β x) (isSymm_csDerivWeight K β x)
    x v z

/-- Exact second-order acceleration derivative identity along a third-order position-actuated
Cucker–Smale indirect control trajectory. -/
theorem hasDerivAt_secondOrder_cs3_posIndirect {K β : ℝ} {u : ℝ → ι → E}
    {x : Fin 3 → ℝ → ι → E}
    (hx : IsIndirectControlledSol (0 : Fin 2) (csWeight K β) u x) (t : ℝ) (i : ι) :
    HasDerivAt (fun s ↦ ∑ j, csWeight K β (x 0 s) i j • (x 2 s j - x 2 s i))
      (indirectBlockAction (csDerivWeight K β (x 0 t)) (x 0 t) (x 2 t) (u t) i +
        (∑ j, csDerivWeight K β (x 0 t) i j •
          (inner ℝ (x 0 t i - x 0 t j) (x 1 t i - x 1 t j)) • (x 2 t j - x 2 t i)) +
        (∑ j, ∑ k, (csWeight K β (x 0 t) i j *
          (csWeight K β (x 0 t) j k - csWeight K β (x 0 t) i k)) • x 2 t k) +
        (((csWeight K β (x 0 t)).outWeight i) ^ 2) • x 2 t i -
        ∑ j, (csWeight K β (x 0 t) i j * (csWeight K β (x 0 t)).outWeight j) • x 2 t j) t :=
  hasDerivAt_csWeight_interaction_sum_posAdd K β i (hx.1 t) (hx.2.2 t)

/-- Equivalence between the second-order damped acceleration error ODE and the agentwise block
linear system along any third-order position-actuated Cucker–Smale trajectory. -/
theorem cs3_posIndirect_errorODE_iff_blockAction {K β : ℝ} {u : ℝ → ι → E}
    {x : Fin 3 → ℝ → ι → E}
    (hx : IsIndirectControlledSol (0 : Fin 2) (csWeight K β) u x) (lam t : ℝ) :
    (∀ i, iteratedDeriv 2 (fun s ↦ x 2 s i) t + (2 * lam) • deriv (fun s ↦ x 2 s i) t +
        (lam ^ 2) • (x 2 t i - agentMean (x 2 0)) = 0) ↔
      ∀ i, indirectBlockAction (csDerivWeight K β (x 0 t)) (x 0 t) (x 2 t) (u t) i =
        -cs3PosIndirectRHS lam K β (x 0 t) (x 1 t) (x 2 t) i := by
  refine forall_congr' fun i ↦ ?_
  have heq : iteratedDeriv 2 (fun s ↦ x 2 s i) t + (2 * lam) • deriv (fun s ↦ x 2 s i) t +
        (lam ^ 2) • (x 2 t i - agentMean (x 2 0)) =
      indirectBlockAction (csDerivWeight K β (x 0 t)) (x 0 t) (x 2 t) (u t) i +
        cs3PosIndirectRHS lam K β (x 0 t) (x 1 t) (x 2 t) i :=
    posIndirect_errorODE_eq_blockAction_add_rhs hx.1 hx.2.2
      (agentMean_top_eq_initial_of_isIndirectControlledSol hx
        (fun s ↦ isWeightBalanced_csWeight K β (x 0 s))) lam t i
  rw [heq, add_eq_zero_iff_eq_neg]

/-- Equivalence between the second-order damped acceleration error ODE and the stacked Euclidean
block matrix linear system on `EuclideanSpace ℝ (Fin d)`. -/
theorem cs3_posIndirect_errorODE_iff_blockMatrix {d : ℕ} {K β : ℝ}
    {u : ℝ → ι → EuclideanSpace ℝ (Fin d)}
    {x : Fin 3 → ℝ → ι → EuclideanSpace ℝ (Fin d)}
    (hx : IsIndirectControlledSol (0 : Fin 2) (csWeight K β) u x) (lam t : ℝ) :
    (∀ i, iteratedDeriv 2 (fun s ↦ x 2 s i) t + (2 * lam) • deriv (fun s ↦ x 2 s i) t +
        (lam ^ 2) • (x 2 t i - agentMean (x 2 0)) = 0) ↔
      (indirectBlockMatrix (csDerivWeight K β (x 0 t)) (x 0 t) (x 2 t)).toEuclideanLin
          (stackAgents (u t)) =
        -stackAgents (cs3PosIndirectRHS lam K β (x 0 t) (x 1 t) (x 2 t)) :=
  (cs3_posIndirect_errorODE_iff_blockAction hx lam t).trans
    (indirectBlockMatrix_eq_neg_stackAgents_iff _ _ _ _ _).symm

/-- Closed-loop stabilization for third-order Cucker–Smale indirect acceleration control via
positions: for `0 < lam` and any `C²`-in-acceleration trajectory solving the indirect block system
on a nonempty finite agent set, the mean acceleration is conserved, every agent acceleration follows
the exact first-degree polynomial-exponential formula, and asymptotic acceleration consensus holds.
-/
theorem cuckerSmale3_posIndirect_consensus [Nonempty ι] {lam K β : ℝ} (hlam : 0 < lam)
    {u : ℝ → ι → E} {x : Fin 3 → ℝ → ι → E}
    (hx : IsIndirectControlledSol (0 : Fin 2) (csWeight K β) u x)
    (hreg : ∀ i, ContDiff ℝ 2 (fun s ↦ x 2 s i))
    (hsys : ∀ t i, indirectBlockAction (csDerivWeight K β (x 0 t)) (x 0 t) (x 2 t) (u t) i =
      -cs3PosIndirectRHS lam K β (x 0 t) (x 1 t) (x 2 t) i) :
    (∀ t, agentMean (x 2 t) = agentMean (x 2 0)) ∧
      (∀ t i, x 2 t i = agentMean (x 2 0) + Real.exp (-lam * t) •
        (x 2 0 i - agentMean (x 2 0) + t •
          ((∑ j, csWeight K β (x 0 0) i j • (x 2 0 j - x 2 0 i)) +
            lam • (x 2 0 i - agentMean (x 2 0))))) ∧
      AchievesTopConsensus (x 2) ∧
      Tendsto (fun t ↦ consensusParam (x 2 t)) atTop (𝓝 0) :=
  posIndirect_consensus_core hlam hx hreg fun t ↦
    (cs3_posIndirect_errorODE_iff_blockAction hx lam t).mpr (hsys t)

/-- Stacked Euclidean matrix corollary of `cuckerSmale3_posIndirect_consensus` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem cuckerSmale3_posIndirect_consensus_of_blockMatrix [Nonempty ι] {d : ℕ} {lam K β : ℝ}
    (hlam : 0 < lam) {u : ℝ → ι → EuclideanSpace ℝ (Fin d)}
    {x : Fin 3 → ℝ → ι → EuclideanSpace ℝ (Fin d)}
    (hx : IsIndirectControlledSol (0 : Fin 2) (csWeight K β) u x)
    (hreg : ∀ i, ContDiff ℝ 2 (fun s ↦ x 2 s i))
    (hsys : ∀ t, (indirectBlockMatrix (csDerivWeight K β (x 0 t)) (x 0 t) (x 2 t)).toEuclideanLin
        (stackAgents (u t)) =
      -stackAgents (cs3PosIndirectRHS lam K β (x 0 t) (x 1 t) (x 2 t))) :
    (∀ t, agentMean (x 2 t) = agentMean (x 2 0)) ∧
      (∀ t i, x 2 t i = agentMean (x 2 0) + Real.exp (-lam * t) •
        (x 2 0 i - agentMean (x 2 0) + t •
          ((∑ j, csWeight K β (x 0 0) i j • (x 2 0 j - x 2 0 i)) +
            lam • (x 2 0 i - agentMean (x 2 0))))) ∧
      AchievesTopConsensus (x 2) ∧
      Tendsto (fun t ↦ consensusParam (x 2 t)) atTop (𝓝 0) :=
  cuckerSmale3_posIndirect_consensus hlam hx hreg
    (fun t ↦ (indirectBlockMatrix_eq_neg_stackAgents_iff _ _ _ _ _).mp (hsys t))

end ThirdOrderPosIndirect

/-! ### 3. Third-Order Cucker–Smale Indirect Acceleration Control via Velocities -/

section ThirdOrderVelIndirect

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact second-order acceleration derivative formula along a third-order velocity-actuated
Cucker–Smale indirect control trajectory. -/
theorem hasDerivAt_secondOrder_cs3_velIndirect {K β : ℝ} {u : ℝ → ι → E}
    {x : Fin 3 → ℝ → ι → E}
    (hx : IsIndirectControlledSol (1 : Fin 2) (csWeight K β) u x) (t : ℝ) (i : ι) :
    HasDerivAt (fun s ↦ ∑ j, csWeight K β (x 0 s) i j • (x 2 s j - x 2 s i))
      ((∑ j, (csDerivWeight K β (x 0 t) i j *
          inner ℝ (x 0 t i - x 0 t j) (x 1 t i - x 1 t j)) • (x 2 t j - x 2 t i)) +
        (∑ j, ∑ k, (csWeight K β (x 0 t) i j *
          (csWeight K β (x 0 t) j k - csWeight K β (x 0 t) i k)) • x 2 t k) +
        (((csWeight K β (x 0 t)).outWeight i) ^ 2) • x 2 t i -
        ∑ j, (csWeight K β (x 0 t) i j * (csWeight K β (x 0 t)).outWeight j) • x 2 t j) t := by
  have hd := hasDerivAt_csWeight_interaction_sum K β (i := i) (hx.2.1 0 (by decide) t) (hx.2.2 t)
  change HasDerivAt (fun s ↦ ∑ j, csWeight K β (x 0 s) i j • (x 2 s j - x 2 s i))
    (∑ j, ((csDerivWeight K β (x 0 t) i j *
        inner ℝ (x 0 t i - x 0 t j) (x 1 t i - x 1 t j)) • (x 2 t j - x 2 t i) +
      csWeight K β (x 0 t) i j •
        ((∑ k, csWeight K β (x 0 t) j k • (x 2 t k - x 2 t j)) -
          (∑ k, csWeight K β (x 0 t) i k • (x 2 t k - x 2 t i))))) t at hd
  rw [Finset.sum_add_distrib, sum_cs_interaction_diff_expand (csWeight K β (x 0 t)) (x 2 t) i]
    at hd
  convert hd using 1
  abel

/-- Exact third-order velocity-actuated indirect Z-control right-hand side specialized to
`csWeight K β x`, `csDerivWeight K β x`, and `csSecondDerivWeight0 K β x v z`. -/
noncomputable def cs3VelIndirectRHS (lam K β : ℝ) (x v z : ι → E) (i : ι) : E :=
  velIndirectRHS lam (csWeight K β x) (csDerivWeight K β x)
    (csSecondDerivWeight0 K β x v z) x v z i
theorem cs3VelIndirectRHS_def (lam K β : ℝ) (x v z : ι → E) (i : ι) :
    cs3VelIndirectRHS lam K β x v z i =
      velIndirectRHS lam (csWeight K β x) (csDerivWeight K β x)
        (csSecondDerivWeight0 K β x v z) x v z i := rfl
@[simp, grind =]
theorem cs3VelIndirectRHS_apply (lam K β : ℝ) (x v z : ι → E) (i : ι) :
    cs3VelIndirectRHS lam K β x v z i =
      velIndirectRHS lam (csWeight K β x) (csDerivWeight K β x)
        (csSecondDerivWeight0 K β x v z) x v z i := rfl

/-- Printed third-order velocity-actuated indirect Z-control right-hand side with `(z k - z l)`
specialized to `csWeight K β x`, `csDerivWeight K β x`, and `csSecondDerivWeight0 K β x v z`. -/
noncomputable def cs3VelIndirectRHSPaper (lam K β : ℝ) (x v z : ι → E) (i : ι) : E :=
  velIndirectRHSPaper lam (csWeight K β x) (csDerivWeight K β x)
    (csSecondDerivWeight0 K β x v z) x v z i
theorem cs3VelIndirectRHSPaper_def (lam K β : ℝ) (x v z : ι → E) (i : ι) :
    cs3VelIndirectRHSPaper lam K β x v z i =
      velIndirectRHSPaper lam (csWeight K β x) (csDerivWeight K β x)
        (csSecondDerivWeight0 K β x v z) x v z i := rfl
@[simp, grind =]
theorem cs3VelIndirectRHSPaper_apply (lam K β : ℝ) (x v z : ι → E) (i : ι) :
    cs3VelIndirectRHSPaper lam K β x v z i =
      velIndirectRHSPaper lam (csWeight K β x) (csDerivWeight K β x)
        (csSecondDerivWeight0 K β x v z) x v z i := rfl

/-- Exact discrepancy between `cs3VelIndirectRHSPaper` and `cs3VelIndirectRHS`. -/
theorem cs3VelIndirectRHSPaper_sub_cs3VelIndirectRHS (lam K β : ℝ) (x v z : ι → E) (i : ι) :
    cs3VelIndirectRHSPaper lam K β x v z i - cs3VelIndirectRHS lam K β x v z i =
      (2 : ℝ) • ∑ j, ∑ k, ∑ l,
        (csWeight K β x i j * csWeight K β x k l *
          (csWeight K β x j k - csWeight K β x i k)) • (z k - z l) :=
  velIndirectRHSPaper_sub_velIndirectRHS lam (csWeight K β x) (csDerivWeight K β x)
    (csSecondDerivWeight0 K β x v z) x v z i

/-- Zero-sum compatibility of `cs3VelIndirectRHS` on any nonempty finite agent set. -/
theorem sum_cs3VelIndirectRHS_eq_zero [Nonempty ι] (lam K β : ℝ) (x v z : ι → E) :
    ∑ i, cs3VelIndirectRHS lam K β x v z i = 0 :=
  sum_velIndirectRHS_eq_zero lam (isWeightBalanced_csWeight K β x) (isSymm_csDerivWeight K β x)
    (isSymm_csSecondDerivWeight0 K β x v z) x v z

/-- Zero-sum compatibility of `cs3VelIndirectRHSPaper` on any nonempty finite agent set. -/
theorem sum_cs3VelIndirectRHSPaper_eq_zero [Nonempty ι] (lam K β : ℝ) (x v z : ι → E) :
    ∑ i, cs3VelIndirectRHSPaper lam K β x v z i = 0 :=
  sum_velIndirectRHSPaper_eq_zero lam (isWeightBalanced_csWeight K β x)
    (isSymm_csDerivWeight K β x) (isSymm_csSecondDerivWeight0 K β x v z) x v z

omit [DecidableEq ι] in
private lemma cs3_velIndirect_deriv_combine (A b a20 : ι → ι → ℝ) (x z u : ι → E)
    (dotA : ι → ι → ℝ) (dotR outA : ι → ℝ) (dotZ : ι → E) (i : ι)
    (hdotR : ∀ m, dotR m = ∑ k, dotA m k) (hrowA : ∀ m, ∑ k, A m k = outA m)
    (hdotZ : ∀ m, dotZ m = ∑ k, A m k • (z k - z m)) :
    (∑ j, ((a20 i j + b i j * inner ℝ (x i - x j) (u i - u j)) • (z j - z i) +
        dotA i j • (dotZ j - dotZ i))) +
      (∑ j, (A i j • ((∑ k, (dotA j k - dotA i k) • z k) +
          (∑ k, (A j k - A i k) • dotZ k) -
          (∑ k, dotA j k) • z j - outA j • dotZ j +
          (∑ k, dotA i k) • z i + outA i • dotZ i) +
        dotA i j • (dotZ j - dotZ i))) =
      (∑ j, b i j • (inner ℝ (x i - x j) (u i - u j)) • (z j - z i)) +
        (∑ j, a20 i j • (z j - z i)) +
        (2 : ℝ) • (∑ j, ∑ k, (dotA i j * (A j k - A i k)) • z k) +
        (2 * outA i * dotR i) • z i - (2 : ℝ) • (∑ j, (dotA i j * outA j) • z j) +
        (∑ j, ∑ k, (A i j * (dotA j k - dotA i k)) • z k) +
        (∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z l - z k)) -
        (∑ j, (A i j * dotR j) • z j) -
        (∑ j, ∑ k, (A i j * A j k * outA j) • (z k - z j)) +
        (outA i * dotR i) • z i + (∑ j, (A i j * (outA i) ^ 2) • (z j - z i)) := by
  have hdotZ_diff : ∑ j, dotA i j • (dotZ j - dotZ i) =
      (∑ j, ∑ k, (dotA i j * (A j k - A i k)) • z k) +
        (outA i * dotR i) • z i - ∑ j, (dotA i j * outA j) • z j := by
    have h1 : ∀ j, dotA i j • (dotZ j - dotZ i) =
        (∑ k, (dotA i j * (A j k - A i k)) • z k) -
          (dotA i j * outA j) • z j + (dotA i j * outA i) • z i := fun j ↦ by
      rw [hdotZ j, hdotZ i]
      have hce := cs_interaction_diff_expand (Matrix.of A) z i j
      simp only [Matrix.of_apply, Matrix.outWeight_def, hrowA] at hce
      rw [hce, smul_add, smul_sub, Finset.smul_sum]; simp_rw [smul_smul]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul,
      ← Finset.sum_mul, ← hdotR i, mul_comm (dotR i)]
    abel
  have hG : (∑ j, ((a20 i j + b i j * inner ℝ (x i - x j) (u i - u j)) • (z j - z i) +
        dotA i j • (dotZ j - dotZ i))) =
      ((∑ j, b i j • (inner ℝ (x i - x j) (u i - u j)) • (z j - z i)) +
        (∑ j, a20 i j • (z j - z i))) + (∑ j, dotA i j • (dotZ j - dotZ i)) := by
    simp_rw [Finset.sum_add_distrib, add_smul, Finset.sum_add_distrib, smul_smul]; abel
  have hH_t1 : ∑ j, A i j • ∑ k, (dotA j k - dotA i k) • z k =
      ∑ j, ∑ k, (A i j * (dotA j k - dotA i k)) • z k :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ smul_smul _ _ _
  have hH_t2 : ∑ j, A i j • ∑ k, (A j k - A i k) • dotZ k =
      ∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z l - z k) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hdotZ k, Finset.smul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
  have hH_t3 : ∑ j, A i j • ((∑ k, dotA j k) • z j) = ∑ j, (A i j * dotR j) • z j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← hdotR j, smul_smul]
  have hH_t4 : ∑ j, A i j • (outA j • dotZ j) =
      ∑ j, ∑ k, (A i j * A j k * outA j) • (z k - z j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hdotZ j, Finset.smul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
  have hH_t5 : ∑ j, A i j • ((∑ k, dotA i k) • z i) = (outA i * dotR i) • z i := by
    simp_rw [← hdotR i, smul_smul, ← Finset.sum_smul, ← Finset.sum_mul, hrowA i]
  have hH_t6 : ∑ j, A i j • (outA i • dotZ i) = ∑ j, (A i j * (outA i) ^ 2) • (z j - z i) := by
    rw [← Finset.sum_smul, hrowA i, smul_smul, ← sq, hdotZ i, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
  have hH_sum : ∀ f1 f2 f3 f4 f5 f6 g : ι → E,
      (∑ j, (f1 j + f2 j - f3 j - f4 j + f5 j + f6 j + g j)) =
        ((∑ j, f1 j) + (∑ j, f2 j) - (∑ j, f3 j) - (∑ j, f4 j) + (∑ j, f5 j) + (∑ j, f6 j)) +
          ∑ j, g j := fun f1 f2 f3 f4 f5 f6 g ↦ by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hH : (∑ j, (A i j • ((∑ k, (dotA j k - dotA i k) • z k) +
        (∑ k, (A j k - A i k) • dotZ k) -
        (∑ k, dotA j k) • z j - outA j • dotZ j +
        (∑ k, dotA i k) • z i + outA i • dotZ i) +
      dotA i j • (dotZ j - dotZ i))) =
      ((∑ j, ∑ k, (A i j * (dotA j k - dotA i k)) • z k) +
        (∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z l - z k)) -
        (∑ j, (A i j * dotR j) • z j) -
        (∑ j, ∑ k, (A i j * A j k * outA j) • (z k - z j)) +
        (outA i * dotR i) • z i + (∑ j, (A i j * (outA i) ^ 2) • (z j - z i))) +
      (∑ j, dotA i j • (dotZ j - dotZ i)) := by
    simp only [smul_add, smul_sub]
    rw [hH_sum, hH_t1, hH_t2, hH_t3, hH_t4, hH_t5, hH_t6]
    simp_rw [smul_sub]
  have h2 : (∑ j, dotA i j • (dotZ j - dotZ i)) + (∑ j, dotA i j • (dotZ j - dotZ i)) =
      (2 : ℝ) • (∑ j, ∑ k, (dotA i j * (A j k - A i k)) • z k) +
        (2 * outA i * dotR i) • z i - (2 : ℝ) • (∑ j, (dotA i j * outA j) • z j) := by
    rw [hdotZ_diff, two_smul, two_smul, show (2 * outA i * dotR i) • z i =
      (outA i * dotR i) • z i + (outA i * dotR i) • z i by rw [← add_smul]; congr 1; ring]
    abel
  rw [hG, hH, add_add_add_comm, h2]; abel

/-- Exact third-order acceleration derivative identity along a third-order velocity-actuated
Cucker–Smale indirect control trajectory, separating the linear-in-`u` term
`indirectBlockAction (csDerivWeight K β (x 0 t)) (x 0 t) (x 2 t) (u t) i` from the first ten
terms of `cs3VelIndirectRHS`. -/
theorem hasDerivAt_thirdOrder_cs3_velIndirect {K β : ℝ} {u : ℝ → ι → E}
    {x : Fin 3 → ℝ → ι → E}
    (hx : IsIndirectControlledSol (1 : Fin 2) (csWeight K β) u x) (t : ℝ) (i : ι) :
    HasDerivAt
      (fun s ↦
        (∑ j, (csDerivWeight K β (x 0 s) i j *
            inner ℝ (x 0 s i - x 0 s j) (x 1 s i - x 1 s j)) • (x 2 s j - x 2 s i)) +
          (∑ j, ∑ k, (csWeight K β (x 0 s) i j *
            (csWeight K β (x 0 s) j k - csWeight K β (x 0 s) i k)) • x 2 s k) +
          (((csWeight K β (x 0 s)).outWeight i) ^ 2) • x 2 s i -
          ∑ j, (csWeight K β (x 0 s) i j * (csWeight K β (x 0 s)).outWeight j) • x 2 s j)
      (let A := csWeight K β (x 0 t)
       let b := csDerivWeight K β (x 0 t)
       let a20 := csSecondDerivWeight0 K β (x 0 t) (x 1 t) (x 2 t)
       let s := fun p q ↦ inner ℝ (x 0 t p - x 0 t q) (x 1 t p - x 1 t q)
       let dotA := fun p q ↦ b p q * s p q
       let dotR := fun m ↦ ∑ k, b m k * s m k
       let z := x 2 t
       indirectBlockAction b (x 0 t) z (u t) i +
         (∑ j, a20 i j • (z j - z i)) +
         (2 : ℝ) • (∑ j, ∑ k, (dotA i j * (A j k - A i k)) • z k) +
         (2 * A.outWeight i * dotR i) • z i -
         (2 : ℝ) • (∑ j, (dotA i j * A.outWeight j) • z j) +
         (∑ j, ∑ k, (A i j * (dotA j k - dotA i k)) • z k) +
         (∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z l - z k)) -
         (∑ j, (A i j * dotR j) • z j) -
         (∑ j, ∑ k, (A i j * A j k * A.outWeight j) • (z k - z j)) +
         (A.outWeight i * dotR i) • z i +
         (∑ j, (A i j * (A.outWeight i) ^ 2) • (z j - z i))) t := by
  let Afun : ι → ι → ℝ := fun p q ↦ csWeight K β (x 0 t) p q
  let bfun : ι → ι → ℝ := fun p q ↦ csDerivWeight K β (x 0 t) p q
  let a20fun : ι → ι → ℝ := fun p q ↦ csSecondDerivWeight0 K β (x 0 t) (x 1 t) (x 2 t) p q
  let s : ι → ι → ℝ := fun p q ↦ inner ℝ (x 0 t p - x 0 t q) (x 1 t p - x 1 t q)
  let dotA : ι → ι → ℝ := fun p q ↦ bfun p q * s p q
  let dotR : ι → ℝ := fun m ↦ ∑ k, dotA m k
  let outA : ι → ℝ := fun m ↦ (csWeight K β (x 0 t)).outWeight m
  let dotZ : ι → E := fun m ↦ ∑ k, Afun m k • (x 2 t k - x 2 t m)
  have hx0 : ∀ p, HasDerivAt (fun τ ↦ x 0 τ p) (x 1 t p) t := hx.2.1 0 (by decide) t
  have hx1 : ∀ p, HasDerivAt (fun τ ↦ x 1 τ p) (x 2 t p + u t p) t := hx.1 t
  have hx2 : ∀ p, HasDerivAt (fun τ ↦ x 2 τ p) (dotZ p) t := hx.2.2 t
  have hfn : (fun τ ↦
        (∑ j, (csDerivWeight K β (x 0 τ) i j *
            inner ℝ (x 0 τ i - x 0 τ j) (x 1 τ i - x 1 τ j)) • (x 2 τ j - x 2 τ i)) +
          (∑ j, ∑ k, (csWeight K β (x 0 τ) i j *
            (csWeight K β (x 0 τ) j k - csWeight K β (x 0 τ) i k)) • x 2 τ k) +
          (((csWeight K β (x 0 τ)).outWeight i) ^ 2) • x 2 τ i -
          ∑ j, (csWeight K β (x 0 τ) i j * (csWeight K β (x 0 τ)).outWeight j) • x 2 τ j) =
      fun τ ↦
        (∑ j, (csDerivWeight K β (x 0 τ) i j *
            inner ℝ (x 0 τ i - x 0 τ j) (x 1 τ i - x 1 τ j)) • (x 2 τ j - x 2 τ i)) +
          ∑ j, csWeight K β (x 0 τ) i j •
            ((∑ k, csWeight K β (x 0 τ) j k • (x 2 τ k - x 2 τ j)) -
              (∑ k, csWeight K β (x 0 τ) i k • (x 2 τ k - x 2 τ i))) := by
    ext τ; rw [sum_cs_interaction_diff_expand (csWeight K β (x 0 τ)) (x 2 τ) i]; abel
  have hdG : HasDerivAt
      (fun τ ↦ ∑ j, (csDerivWeight K β (x 0 τ) i j *
          inner ℝ (x 0 τ i - x 0 τ j) (x 1 τ i - x 1 τ j)) • (x 2 τ j - x 2 τ i))
      (∑ j, ((a20fun i j + bfun i j * inner ℝ (x 0 t i - x 0 t j) (u t i - u t j)) •
          (x 2 t j - x 2 t i) + dotA i j • (dotZ j - dotZ i))) t :=
    HasDerivAt.fun_sum fun j _ ↦
      ((hasDerivAt_csDerivWeight_mul_inner K β (hx0 i) (hx0 j) (hx1 i) (hx1 j)).fun_smul
        ((hx2 j).fun_sub (hx2 i))).congr_deriv (add_comm _ _)
  have hdH : HasDerivAt
      (fun τ ↦ ∑ j, csWeight K β (x 0 τ) i j •
        ((∑ k, csWeight K β (x 0 τ) j k • (x 2 τ k - x 2 τ j)) -
          (∑ k, csWeight K β (x 0 τ) i k • (x 2 τ k - x 2 τ i))))
      (∑ j, (Afun i j • ((∑ k, (dotA j k - dotA i k) • x 2 t k) +
          (∑ k, (Afun j k - Afun i k) • dotZ k) -
          (∑ k, dotA j k) • x 2 t j - outA j • dotZ j +
          (∑ k, dotA i k) • x 2 t i + outA i • dotZ i) +
        dotA i j • (dotZ j - dotZ i))) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hdiff := hasDerivAt_interaction_diff_expand (dA := Matrix.of dotA)
      (fun k ↦ hasDerivAt_csWeight_vel K β (hx0 i) (hx0 k))
      (fun k ↦ hasDerivAt_csWeight_vel K β (hx0 j) (hx0 k)) hx2
    exact ((hasDerivAt_csWeight_vel K β (hx0 i) (hx0 j)).fun_smul hdiff).congr_deriv rfl
  have hcomb := cs3_velIndirect_deriv_combine Afun bfun a20fun (x 0 t) (x 2 t) (u t)
    dotA dotR outA dotZ i (fun _ ↦ rfl) (fun m ↦ (Matrix.outWeight_def _ m).symm) (fun _ ↦ rfl)
  rw [← indirectBlockAction_apply] at hcomb
  rw [hfn, ← hcomb]
  exact hdG.fun_add hdH

omit [DecidableEq ι] in
private lemma add_smul_four_term (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 t1 t2 t4 z T15 T16 : E)
    (c s : ℝ) :
    P1 + P2 + P3 - P4 + P5 + P6 - P7 - P8 + P9 + P10 + c • t1 + c • t2 + (c * s) • z - c • t4 +
        T15 + T16 =
      P1 + P2 + P3 - P4 + P5 + P6 - P7 - P8 + P9 + P10 + c • (t1 + t2 + s • z - t4) + T15 +
        T16 := by
  simp only [smul_add, smul_sub, smul_smul]; abel

omit [DecidableEq ι] in
private lemma velIndirectRHS_split_deriv (lam : ℝ) (A b a20 : Matrix ι ι ℝ)
    (x v z : ι → E) (i : ι) :
    velIndirectRHS lam A b a20 x v z i =
      (let s := fun p q ↦ inner ℝ (x p - x q) (v p - v q)
       let dotA := fun p q ↦ b p q * s p q
       let dotR := fun m ↦ ∑ k, b m k * s m k
       (∑ j, a20 i j • (z j - z i)) +
         (2 : ℝ) • (∑ j, ∑ k, (dotA i j * (A j k - A i k)) • z k) +
         (2 * A.outWeight i * dotR i) • z i -
         (2 : ℝ) • (∑ j, (dotA i j * A.outWeight j) • z j) +
         (∑ j, ∑ k, (A i j * (dotA j k - dotA i k)) • z k) +
         (∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z l - z k)) -
         (∑ j, (A i j * dotR j) • z j) -
         (∑ j, ∑ k, (A i j * A j k * A.outWeight j) • (z k - z j)) +
         (A.outWeight i * dotR i) • z i +
         (∑ j, (A i j * (A.outWeight i) ^ 2) • (z j - z i))) +
      (3 * lam) • ((∑ j, (b i j * inner ℝ (x i - x j) (v i - v j)) • (z j - z i)) +
        (∑ j, ∑ k, (A i j * (A j k - A i k)) • z k) +
        ((A.outWeight i) ^ 2) • z i -
        ∑ j, (A i j * A.outWeight j) • z j) +
      (3 * lam ^ 2) • (∑ j, A i j • (z j - z i)) +
      (lam ^ 3) • (z i - agentMean z) := by
  rw [velIndirectRHS_def]; dsimp only
  exact add_smul_four_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma cs3_velIndirect_errorODE_eq_blockAction_add_rhs {K β : ℝ} {u : ℝ → ι → E}
    {x : Fin 3 → ℝ → ι → E}
    (hx : IsIndirectControlledSol (1 : Fin 2) (csWeight K β) u x) (lam t : ℝ) (i : ι) :
    iteratedDeriv 3 (fun s ↦ x 2 s i) t + (3 * lam) • iteratedDeriv 2 (fun s ↦ x 2 s i) t +
        (3 * lam ^ 2) • deriv (fun s ↦ x 2 s i) t + (lam ^ 3) • (x 2 t i - agentMean (x 2 0)) =
      indirectBlockAction (csDerivWeight K β (x 0 t)) (x 0 t) (x 2 t) (u t) i +
        cs3VelIndirectRHS lam K β (x 0 t) (x 1 t) (x 2 t) i := by
  have hmean : agentMean (x 2 t) = agentMean (x 2 0) :=
    agentMean_top_eq_initial_of_isIndirectControlledSol hx
      (fun s ↦ isWeightBalanced_csWeight K β (x 0 s)) t
  have hderiv1 : deriv (fun s ↦ x 2 s i) =
      fun s ↦ ∑ j, csWeight K β (x 0 s) i j • (x 2 s j - x 2 s i) :=
    funext fun s ↦ (hx.2.2 s i).deriv
  have hderiv2_fun : iteratedDeriv 2 (fun s ↦ x 2 s i) = fun s ↦
      (∑ j, (csDerivWeight K β (x 0 s) i j *
          inner ℝ (x 0 s i - x 0 s j) (x 1 s i - x 1 s j)) • (x 2 s j - x 2 s i)) +
        (∑ j, ∑ k, (csWeight K β (x 0 s) i j *
          (csWeight K β (x 0 s) j k - csWeight K β (x 0 s) i k)) • x 2 s k) +
        (((csWeight K β (x 0 s)).outWeight i) ^ 2) • x 2 s i -
        ∑ j, (csWeight K β (x 0 s) i j * (csWeight K β (x 0 s)).outWeight j) • x 2 s j := by
    ext s; rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
    exact (hasDerivAt_secondOrder_cs3_velIndirect hx s i).deriv
  have hderiv3 := (hasDerivAt_thirdOrder_cs3_velIndirect hx t i).deriv
  dsimp only at hderiv3
  rw [← hderiv2_fun, ← iteratedDeriv_succ] at hderiv3
  have hd1t : deriv (fun s ↦ x (Fin.last 2) s i) t =
      ∑ j, csWeight K β (x 0 t) i j • (x 2 t j - x 2 t i) := (hx.2.2 t i).deriv
  change _ + _ + (3 * lam ^ 2) • deriv (fun s ↦ x (Fin.last 2) s i) t + _ = _
  rw [hderiv3, congrFun hderiv2_fun t, hd1t, ← hmean, cs3VelIndirectRHS_apply,
    velIndirectRHS_split_deriv]
  dsimp only; abel

/-- Equivalence between the third-order damped acceleration error ODE and the agentwise block
linear system along any third-order velocity-actuated Cucker–Smale trajectory. -/
theorem cs3_velIndirect_errorODE_iff_blockAction {K β : ℝ} {u : ℝ → ι → E}
    {x : Fin 3 → ℝ → ι → E}
    (hx : IsIndirectControlledSol (1 : Fin 2) (csWeight K β) u x) (lam t : ℝ) :
    (∀ i, iteratedDeriv 3 (fun s ↦ x 2 s i) t +
        (3 * lam) • iteratedDeriv 2 (fun s ↦ x 2 s i) t +
        (3 * lam ^ 2) • deriv (fun s ↦ x 2 s i) t +
        (lam ^ 3) • (x 2 t i - agentMean (x 2 0)) = 0) ↔
      ∀ i, indirectBlockAction (csDerivWeight K β (x 0 t)) (x 0 t) (x 2 t) (u t) i =
        -cs3VelIndirectRHS lam K β (x 0 t) (x 1 t) (x 2 t) i := by
  refine forall_congr' fun i ↦ ?_
  rw [cs3_velIndirect_errorODE_eq_blockAction_add_rhs hx lam t i, add_eq_zero_iff_eq_neg]

/-- Equivalence between the third-order damped acceleration error ODE and the stacked Euclidean
block matrix linear system on `EuclideanSpace ℝ (Fin d)`. -/
theorem cs3_velIndirect_errorODE_iff_blockMatrix {d : ℕ} {K β : ℝ}
    {u : ℝ → ι → EuclideanSpace ℝ (Fin d)}
    {x : Fin 3 → ℝ → ι → EuclideanSpace ℝ (Fin d)}
    (hx : IsIndirectControlledSol (1 : Fin 2) (csWeight K β) u x) (lam t : ℝ) :
    (∀ i, iteratedDeriv 3 (fun s ↦ x 2 s i) t +
        (3 * lam) • iteratedDeriv 2 (fun s ↦ x 2 s i) t +
        (3 * lam ^ 2) • deriv (fun s ↦ x 2 s i) t +
        (lam ^ 3) • (x 2 t i - agentMean (x 2 0)) = 0) ↔
      (indirectBlockMatrix (csDerivWeight K β (x 0 t)) (x 0 t) (x 2 t)).toEuclideanLin
          (stackAgents (u t)) =
        -stackAgents (cs3VelIndirectRHS lam K β (x 0 t) (x 1 t) (x 2 t)) :=
  (cs3_velIndirect_errorODE_iff_blockAction hx lam t).trans
    (indirectBlockMatrix_eq_neg_stackAgents_iff _ _ _ _ _).symm

/-- Closed-loop stabilization for third-order Cucker–Smale indirect acceleration control via
velocities: for `0 < lam` and any `C³`-in-acceleration trajectory solving the indirect block system
on a nonempty finite agent set, the mean acceleration is conserved, every agent acceleration follows
the exact degree-`≤ 2` polynomial-exponential decay formula, and asymptotic acceleration consensus
holds. -/
theorem cuckerSmale3_velIndirect_consensus [Nonempty ι] {lam K β : ℝ} (hlam : 0 < lam)
    {u : ℝ → ι → E} {x : Fin 3 → ℝ → ι → E}
    (hx : IsIndirectControlledSol (1 : Fin 2) (csWeight K β) u x)
    (hreg : ∀ i, ContDiff ℝ 3 (fun s ↦ x 2 s i))
    (hsys : ∀ t i, indirectBlockAction (csDerivWeight K β (x 0 t)) (x 0 t) (x 2 t) (u t) i =
      -cs3VelIndirectRHS lam K β (x 0 t) (x 1 t) (x 2 t) i) :
    (∀ t, agentMean (x 2 t) = agentMean (x 2 0)) ∧
      (∀ t i, x 2 t i = agentMean (x 2 0) + Real.exp (-lam * t) •
        ((x 2 0 i - agentMean (x 2 0)) +
          t • (deriv (fun s ↦ x 2 s i) 0 + lam • (x 2 0 i - agentMean (x 2 0))) +
          (t ^ 2 / 2) • (iteratedDeriv 2 (fun s ↦ x 2 s i) 0 +
            (2 * lam) • deriv (fun s ↦ x 2 s i) 0 +
            lam ^ 2 • (x 2 0 i - agentMean (x 2 0))))) ∧
      AchievesTopConsensus (x 2) ∧
      Tendsto (fun t ↦ consensusParam (x 2 t)) atTop (𝓝 0) := by
  have hbal : ∀ t, (csWeight K β (x 0 t)).IsWeightBalanced :=
    fun t ↦ isWeightBalanced_csWeight K β (x 0 t)
  have hode : ∀ t i, iteratedDeriv 3 (fun s ↦ x 2 s i) t +
      (3 * lam) • iteratedDeriv 2 (fun s ↦ x 2 s i) t +
      (3 * lam ^ 2) • deriv (fun s ↦ x 2 s i) t +
      (lam ^ 3) • (x 2 t i - agentMean (x 2 0)) = 0 :=
    fun t ↦ (cs3_velIndirect_errorODE_iff_blockAction hx lam t).mpr (hsys t)
  have htop_fn : ∀ i, (fun s ↦ topConsensusError (x 2) s i) =
      fun s ↦ x 2 s i - agentMean (x 2 0) := fun _ ↦ rfl
  have hdamp_err : ∀ i t, ODE.dampedError lam (fun s ↦ topConsensusError (x 2) s i) 3 t = 0 :=
    fun i t ↦ by
      rw [htop_fn, ODE.dampedError_three ((hreg i).sub contDiff_const) t,
        iteratedDeriv_sub_const_succ 2, iteratedDeriv_sub_const_succ 1, deriv_sub_const_fun]
      exact hode t i
  have hcf : ∀ t i, x 2 t i = agentMean (x 2 0) + Real.exp (-lam * t) •
      ((x 2 0 i - agentMean (x 2 0)) +
        t • (deriv (fun s ↦ x 2 s i) 0 + lam • (x 2 0 i - agentMean (x 2 0))) +
        (t ^ 2 / 2) • (iteratedDeriv 2 (fun s ↦ x 2 s i) 0 +
          (2 * lam) • deriv (fun s ↦ x 2 s i) 0 +
          lam ^ 2 • (x 2 0 i - agentMean (x 2 0)))) := fun t i ↦ by
    have he := ODE.eq_exp_smul_of_dampedError_three_eq_zero
      (by simpa only [htop_fn] using (hreg i).sub contDiff_const) (hdamp_err i) t
    rw [htop_fn] at he; rw [iteratedDeriv_sub_const_succ 1, deriv_sub_const_fun] at he
    exact eq_add_of_sub_eq' he
  have hdamp : ∀ t i, agentDampedError lam (x (Fin.last 2)) 3 t i = 0 := fun t i ↦ by
    have hmean := agentMean_top_eq_initial_of_isIndirectControlledSol hx hbal
    rw [agentDampedError_eq_dampedError_topConsensusError hmean 3 t i]; exact hdamp_err i t
  have hhier := indirectZControl_hierarchy_consensus hlam hx hbal hreg hdamp
  exact ⟨hhier.1, hcf, hhier.2.2.1, hhier.2.2.2⟩

/-- Stacked Euclidean matrix corollary of `cuckerSmale3_velIndirect_consensus` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem cuckerSmale3_velIndirect_consensus_of_blockMatrix [Nonempty ι] {d : ℕ} {lam K β : ℝ}
    (hlam : 0 < lam) {u : ℝ → ι → EuclideanSpace ℝ (Fin d)}
    {x : Fin 3 → ℝ → ι → EuclideanSpace ℝ (Fin d)}
    (hx : IsIndirectControlledSol (1 : Fin 2) (csWeight K β) u x)
    (hreg : ∀ i, ContDiff ℝ 3 (fun s ↦ x 2 s i))
    (hsys : ∀ t, (indirectBlockMatrix (csDerivWeight K β (x 0 t)) (x 0 t) (x 2 t)).toEuclideanLin
        (stackAgents (u t)) =
      -stackAgents (cs3VelIndirectRHS lam K β (x 0 t) (x 1 t) (x 2 t))) :
    (∀ t, agentMean (x 2 t) = agentMean (x 2 0)) ∧
      (∀ t i, x 2 t i = agentMean (x 2 0) + Real.exp (-lam * t) •
        ((x 2 0 i - agentMean (x 2 0)) +
          t • (deriv (fun s ↦ x 2 s i) 0 + lam • (x 2 0 i - agentMean (x 2 0))) +
          (t ^ 2 / 2) • (iteratedDeriv 2 (fun s ↦ x 2 s i) 0 +
            (2 * lam) • deriv (fun s ↦ x 2 s i) 0 +
            lam ^ 2 • (x 2 0 i - agentMean (x 2 0))))) ∧
      AchievesTopConsensus (x 2) ∧
      Tendsto (fun t ↦ consensusParam (x 2 t)) atTop (𝓝 0) :=
  cuckerSmale3_velIndirect_consensus hlam hx hreg
    (fun t ↦ (indirectBlockMatrix_eq_neg_stackAgents_iff _ _ _ _ _).mp (hsys t))

end ThirdOrderVelIndirect

/-! ### 4. Equilateral-Triangle Global Witnesses and `\eqref{eq:R_itre}` Counterexample -/

section ConcreteWitnesses

private lemma norm_sq_euclidean2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, sq]

private lemma exp_neg_half_dampedBinomial (v₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ∀ k : ℕ, ODE.dampedBinomialOp (1 / 2) (k + 1)
      (fun s ↦ Real.exp (-(1 / 2 : ℝ) * s) • v₀) t = 0 := fun k ↦ by
  let c : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) := fun j ↦ if (j : ℕ) = 0 then v₀ else 0
  have heq : (fun s ↦ Real.exp (-(1 / 2 : ℝ) * s) • v₀) =
      fun s ↦ Real.exp (-(1 / 2 : ℝ) * s) • ∑ j : Fin (k + 1), (s ^ (j : ℕ)) • c j := by
    ext s; rw [Finset.sum_eq_single 0]
    · simp [c]
    · intro j _ hj
      simp only [c, show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h), ↓reduceIte, smul_zero]
    · simp
  rw [heq]; exact ODE.dampedBinomialOp_exp_neg_mul_smul_poly_eq_zero (1 / 2) (k + 1) c t

private noncomputable def eqTrianglePos : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 0 1, WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]]

private noncomputable def eqTriangleProfile₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1, 0]

private noncomputable def eqTriangleMode (t : ℝ) (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-(1 / 2 : ℝ) * t) • eqTriangleProfile₀ i

private lemma span_eqTrianglePos :
    ∃ i₀ : Fin 3,
      Submodule.span ℝ (Set.range fun i : Fin 3 ↦ eqTrianglePos i - eqTrianglePos i₀) = ⊤ := by
  refine ⟨0, eq_top_iff.mpr fun v _ ↦ ?_⟩
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h1 : eqTrianglePos 1 - eqTrianglePos 0 = EuclideanSpace.single 0 1 := by
    ext α; fin_cases α <;> simp [eqTrianglePos]
  have h2 : eqTrianglePos 2 - eqTrianglePos 0 = WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2] := by
    ext α; fin_cases α <;> simp [eqTrianglePos]
  have hv : v = (v.ofLp 0 - v.ofLp 1 / Real.sqrt 3) • (eqTrianglePos 1 - eqTrianglePos 0) +
      (2 * v.ofLp 1 / Real.sqrt 3) • (eqTrianglePos 2 - eqTrianglePos 0) := by
    ext α; fin_cases α
    · rw [h1, h2]; simp [EuclideanSpace.single]; ring
    · rw [h1, h2]; simp [EuclideanSpace.single]; field_simp [hs3]
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

private lemma eqTriangleMode_props :
    0 < consensusParam (eqTriangleMode 0) ∧
      agentMean (eqTriangleMode 0) = 0 ∧
      eqTriangleProfile₀ 0 ≠ 0 ∧
      (∀ t i, HasDerivAt (fun s ↦ eqTriangleMode s i)
        (∑ j : Fin 3, csWeight 1 1 eqTrianglePos i j •
          (eqTriangleMode t j - eqTriangleMode t i)) t) ∧
      (∀ i, ContDiff ℝ ⊤ (fun s ↦ eqTriangleMode s i)) ∧
      (∀ k t i, ODE.dampedBinomialOp (1 / 2) (k + 1) (fun s ↦ eqTriangleMode s i) t = 0) := by
  have hcs : csWeight 1 1 eqTrianglePos = (1 / 6 : ℝ) • Matrix.undirectedCycle3 := by
    have hnsq : ∀ i j : Fin 3,
        ‖eqTrianglePos i - eqTrianglePos j‖ ^ 2 = if i = j then 0 else 1 := fun i j ↦ by
      rw [norm_sq_euclidean2]
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      fin_cases i <;> fin_cases j <;>
        simp [eqTrianglePos, EuclideanSpace.single] <;> nlinarith [hsq]
    ext i j; rw [csWeight_apply, Matrix.smul_apply, Matrix.undirectedCycle3_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, csDistSq1_apply, hnsq, Real.rpow_neg_one]; norm_num
  have hsum : ∑ i : Fin 3, eqTriangleProfile₀ i = 0 := by
    simp [eqTriangleProfile₀, Fin.sum_univ_three]
  have hne0 : eqTriangleProfile₀ 0 ≠ 0 := fun h0 ↦ by
    have hc : (eqTriangleProfile₀ 0).ofLp 0 = 0 := by rw [h0]; rfl
    norm_num [eqTriangleProfile₀, EuclideanSpace.single] at hc
  have hmean : agentMean (eqTriangleMode 0) = 0 := by
    have hfn : eqTriangleMode 0 = eqTriangleProfile₀ := by ext i α; simp [eqTriangleMode]
    rw [hfn, agentMean_def, hsum, smul_zero]
  have hpos : 0 < consensusParam (eqTriangleMode 0) :=
    lt_of_le_of_ne (consensusParam_nonneg _) fun h0 ↦ by
      have hall := (consensusParam_eq_zero_iff (eqTriangleMode 0)).mp h0.symm
      have hc : ((eqTriangleMode 0 0).ofLp 0 : ℝ) = (eqTriangleMode 0 2).ofLp 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) ((hall 0).trans (hall 2).symm)
      simp [eqTriangleMode, eqTriangleProfile₀, EuclideanSpace.single] at hc
  have hderiv : ∀ t i, HasDerivAt (fun s ↦ eqTriangleMode s i)
      (∑ j : Fin 3, csWeight 1 1 eqTrianglePos i j •
        (eqTriangleMode t j - eqTriangleMode t i)) t := fun t i ↦ by
    have h0 : ∑ j : Fin 3, csWeight 1 1 eqTrianglePos i j •
        (eqTriangleProfile₀ j - eqTriangleProfile₀ i) = -(1 / 2 : ℝ) • eqTriangleProfile₀ i := by
      have hu : ∑ j : Fin 3, Matrix.undirectedCycle3 i j •
          (eqTriangleProfile₀ j - eqTriangleProfile₀ i) = (-3 : ℝ) • eqTriangleProfile₀ i := by
        have h1 : ∀ j : Fin 3, Matrix.undirectedCycle3 i j •
            (eqTriangleProfile₀ j - eqTriangleProfile₀ i) =
            eqTriangleProfile₀ j - eqTriangleProfile₀ i := fun j ↦ by
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.undirectedCycle3_apply, hij]
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, zero_sub, ← Nat.cast_smul_eq_nsmul ℝ, ← neg_smul]
        norm_num
      simp_rw [hcs, Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hu, smul_smul]
      norm_num
    have hrhs : ∑ j : Fin 3, csWeight 1 1 eqTrianglePos i j •
        (eqTriangleMode t j - eqTriangleMode t i) =
        (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) • eqTriangleProfile₀ i := by
      calc ∑ j : Fin 3, csWeight 1 1 eqTrianglePos i j •
              (Real.exp (-(1 / 2 : ℝ) * t) • eqTriangleProfile₀ j -
                Real.exp (-(1 / 2 : ℝ) * t) • eqTriangleProfile₀ i)
          = Real.exp (-(1 / 2 : ℝ) * t) • ∑ j : Fin 3, csWeight 1 1 eqTrianglePos i j •
              (eqTriangleProfile₀ j - eqTriangleProfile₀ i) := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub, smul_comm]
        _ = (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) • eqTriangleProfile₀ i := by
            rw [h0, smul_smul, mul_comm]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s))
        (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(1 / 2 : ℝ))).exp
    change HasDerivAt (fun s ↦ eqTriangleMode s i) _ t
    rw [hrhs]; exact hexp.smul_const (eqTriangleProfile₀ i)
  exact ⟨hpos, hmean, hne0, hderiv, fun _ ↦ ((contDiff_const.mul contDiff_id).exp).smul
    contDiff_const, fun k t i ↦ exp_neg_half_dampedBinomial (eqTriangleProfile₀ i) t k⟩

/-- Global smooth equilateral-triangle witness on `Fin 3` in `EuclideanSpace ℝ (Fin 2)` for
second-order Cucker–Smale indirect velocity control via positions in the `β = 1 > 1 / 2`, `K = 1`,
`lam = 1 / 2` regime. -/
theorem cuckerSmale2_posIndirect_witness :
    ∃ (u : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2))
      (x : Fin 2 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      0 < consensusParam (x 1 0) ∧
      (∀ t : ℝ, ∃ i₀ : Fin 3,
        Submodule.span ℝ (Set.range fun i : Fin 3 ↦ x 0 t i - x 0 t i₀) = ⊤) ∧
      u ≠ 0 ∧
      IsIndirectControlledSol (0 : Fin 1) (csWeight 1 1) u x ∧
      (∀ l i, ContDiff ℝ ⊤ (fun s ↦ x l s i)) ∧
      (∀ t : ℝ,
        (indirectBlockMatrix (csDerivWeight 1 1 (x 0 t)) (x 0 t) (x 1 t)).toEuclideanLin
          (stackAgents (u t)) =
          -stackAgents (cs2PosIndirectRHS (1 / 2) 1 1 (x 0 t) (x 1 t))) ∧
      (∀ t : ℝ, agentMean (x 1 t) = agentMean (x 1 0)) ∧
      AchievesTopConsensus (x 1) ∧
      Tendsto (fun t ↦ consensusParam (x 1 t)) atTop (𝓝 0) := by
  obtain ⟨hpos, hmean, hne0, hderiv, hsm, hbin⟩ := eqTriangleMode_props
  let u : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun t i ↦ -eqTriangleMode t i
  let x : Fin 2 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![fun _ i ↦ eqTrianglePos i, eqTriangleMode]
  have hu_ne : u ≠ 0 := fun h0 ↦ hne0 (by
    have h00 := congrFun (congrFun h0 0) 0; simpa [u, eqTriangleMode] using h00)
  have hx_sol : IsIndirectControlledSol (0 : Fin 1) (csWeight 1 1) u x := by
    refine ⟨fun t i ↦ ?_, fun l hl ↦ (hl (Subsingleton.elim l 0)).elim, hderiv⟩
    simpa [x, u] using hasDerivAt_const t (eqTrianglePos i)
  have hreg : ∀ l i, ContDiff ℝ ⊤ (fun s ↦ x l s i) := fun l i ↦ by
    fin_cases l; exacts [contDiff_const, hsm i]
  have hsys : ∀ t : ℝ,
      (indirectBlockMatrix (csDerivWeight 1 1 (x 0 t)) (x 0 t) (x 1 t)).toEuclideanLin
        (stackAgents (u t)) =
        -stackAgents (cs2PosIndirectRHS (1 / 2) 1 1 (x 0 t) (x 1 t)) :=
    fun t ↦ (cs2_posIndirect_errorODE_iff_blockMatrix hx_sol (1 / 2) t).mp fun i ↦ by
      have h2 := hbin 1 t i; rw [ODE.dampedBinomialOp_two] at h2; simpa [x, hmean] using h2
  have hcons := cuckerSmale2_posIndirect_consensus_of_blockMatrix (by norm_num : (0 : ℝ) < 1 / 2)
    hx_sol (fun i ↦ (hreg 1 i).of_le le_top) hsys
  exact ⟨u, x, hpos, fun _ ↦ span_eqTrianglePos, hu_ne, hx_sol, hreg, hsys,
    hcons.1, hcons.2.2.1, hcons.2.2.2⟩

/-- Global smooth equilateral-triangle witness on `Fin 3` in `EuclideanSpace ℝ (Fin 2)` for
third-order Cucker–Smale indirect acceleration control via positions in the `β = 1 > 1 / 2`,
`K = 1`, `lam = 1 / 2` regime. -/
theorem cuckerSmale3_posIndirect_witness :
    ∃ (u : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2))
      (x : Fin 3 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      0 < consensusParam (x 2 0) ∧
      (∀ t : ℝ, ∃ i₀ : Fin 3,
        Submodule.span ℝ (Set.range fun i : Fin 3 ↦ x 0 t i - x 0 t i₀) = ⊤) ∧
      u ≠ 0 ∧
      IsIndirectControlledSol (0 : Fin 2) (csWeight 1 1) u x ∧
      (∀ l i, ContDiff ℝ ⊤ (fun s ↦ x l s i)) ∧
      (∀ t : ℝ,
        (indirectBlockMatrix (csDerivWeight 1 1 (x 0 t)) (x 0 t) (x 2 t)).toEuclideanLin
          (stackAgents (u t)) =
          -stackAgents (cs3PosIndirectRHS (1 / 2) 1 1 (x 0 t) (x 1 t) (x 2 t))) ∧
      (∀ t : ℝ, agentMean (x 2 t) = agentMean (x 2 0)) ∧
      AchievesTopConsensus (x 2) ∧
      Tendsto (fun t ↦ consensusParam (x 2 t)) atTop (𝓝 0) := by
  obtain ⟨hpos, hmean, hne0, hderiv, hsm, hbin⟩ := eqTriangleMode_props
  let v : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun t i ↦ (-2 : ℝ) • eqTriangleMode t i
  let u : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun t i ↦ -v t i
  let x : Fin 3 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![fun _ i ↦ eqTrianglePos i, v, eqTriangleMode]
  have hu_ne : u ≠ 0 := fun h0 ↦ hne0 (by
    have h00 := congrFun (congrFun h0 0) 0
    simp only [u, v, eqTriangleMode, mul_zero, Real.exp_zero, one_smul, Pi.zero_apply, neg_smul,
      neg_neg] at h00
    exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp h00)
  have hx_sol : IsIndirectControlledSol (0 : Fin 2) (csWeight 1 1) u x := by
    refine ⟨fun t i ↦ ?_, fun l hl t i ↦ ?_, hderiv⟩
    · simpa [x, u] using hasDerivAt_const t (eqTrianglePos i)
    · have hl1 : l = 1 := by omega
      subst hl1
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s))
          (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(1 / 2 : ℝ))).exp
      have hsc : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * s))
          (Real.exp (-(1 / 2 : ℝ) * t)) t := by
        convert hexp.const_mul (-2 : ℝ) using 1; ring
      simpa [x, v, eqTriangleMode, smul_smul] using hsc.smul_const (eqTriangleProfile₀ i)
  have hreg : ∀ l i, ContDiff ℝ ⊤ (fun s ↦ x l s i) := fun l i ↦ by
    fin_cases l; exacts [contDiff_const, (hsm i).const_smul (-2 : ℝ), hsm i]
  have hsys : ∀ t : ℝ,
      (indirectBlockMatrix (csDerivWeight 1 1 (x 0 t)) (x 0 t) (x 2 t)).toEuclideanLin
        (stackAgents (u t)) =
        -stackAgents (cs3PosIndirectRHS (1 / 2) 1 1 (x 0 t) (x 1 t) (x 2 t)) :=
    fun t ↦ (cs3_posIndirect_errorODE_iff_blockMatrix hx_sol (1 / 2) t).mp fun i ↦ by
      have h2 := hbin 1 t i; rw [ODE.dampedBinomialOp_two] at h2; simpa [x, hmean] using h2
  have hcons := cuckerSmale3_posIndirect_consensus_of_blockMatrix (by norm_num : (0 : ℝ) < 1 / 2)
    hx_sol (fun i ↦ (hreg 2 i).of_le le_top) hsys
  exact ⟨u, x, hpos, fun _ ↦ span_eqTrianglePos, hu_ne, hx_sol, hreg, hsys,
    hcons.1, hcons.2.2.1, hcons.2.2.2⟩

/-- Global smooth equilateral-triangle witness on `Fin 3` in `EuclideanSpace ℝ (Fin 2)` for
third-order Cucker–Smale indirect acceleration control via velocities in the `β = 1 > 1 / 2`,
`K = 1`, `lam = 1 / 2` regime. -/
theorem cuckerSmale3_velIndirect_witness :
    ∃ (u : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2))
      (x : Fin 3 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      0 < consensusParam (x 2 0) ∧
      (∀ t : ℝ, ∃ i₀ : Fin 3,
        Submodule.span ℝ (Set.range fun i : Fin 3 ↦ x 0 t i - x 0 t i₀) = ⊤) ∧
      u ≠ 0 ∧
      IsIndirectControlledSol (1 : Fin 2) (csWeight 1 1) u x ∧
      (∀ l i, ContDiff ℝ ⊤ (fun s ↦ x l s i)) ∧
      (∀ t : ℝ,
        (indirectBlockMatrix (csDerivWeight 1 1 (x 0 t)) (x 0 t) (x 2 t)).toEuclideanLin
          (stackAgents (u t)) =
          -stackAgents (cs3VelIndirectRHS (1 / 2) 1 1 (x 0 t) (x 1 t) (x 2 t))) ∧
      (∀ t : ℝ, agentMean (x 2 t) = agentMean (x 2 0)) ∧
      AchievesTopConsensus (x 2) ∧
      Tendsto (fun t ↦ consensusParam (x 2 t)) atTop (𝓝 0) := by
  obtain ⟨hpos, hmean, hne0, hderiv, hsm, hbin⟩ := eqTriangleMode_props
  let u : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun t i ↦ -eqTriangleMode t i
  let x : Fin 3 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![fun _ i ↦ eqTrianglePos i, 0, eqTriangleMode]
  have hu_ne : u ≠ 0 := fun h0 ↦ hne0 (by
    have h00 := congrFun (congrFun h0 0) 0; simpa [u, eqTriangleMode] using h00)
  have hx_sol : IsIndirectControlledSol (1 : Fin 2) (csWeight 1 1) u x := by
    refine ⟨fun t i ↦ ?_, fun l hl t i ↦ ?_, hderiv⟩
    · simpa [x, u] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
    · have hl0 : l = 0 := by omega
      subst hl0; simpa [x] using hasDerivAt_const t (eqTrianglePos i)
  have hreg : ∀ l i, ContDiff ℝ ⊤ (fun s ↦ x l s i) := fun l i ↦ by
    fin_cases l; exacts [contDiff_const, contDiff_const, hsm i]
  have hsys : ∀ t : ℝ,
      (indirectBlockMatrix (csDerivWeight 1 1 (x 0 t)) (x 0 t) (x 2 t)).toEuclideanLin
        (stackAgents (u t)) =
        -stackAgents (cs3VelIndirectRHS (1 / 2) 1 1 (x 0 t) (x 1 t) (x 2 t)) :=
    fun t ↦ (cs3_velIndirect_errorODE_iff_blockMatrix hx_sol (1 / 2) t).mp fun i ↦ by
      have h3 := hbin 2 t i; rw [ODE.dampedBinomialOp_three] at h3; simpa [x, hmean] using h3
  have hcons := cuckerSmale3_velIndirect_consensus_of_blockMatrix (by norm_num : (0 : ℝ) < 1 / 2)
    hx_sol (fun i ↦ (hreg 2 i).of_le le_top) hsys
  exact ⟨u, x, hpos, fun _ ↦ span_eqTrianglePos, hu_ne, hx_sol, hreg, hsys,
    hcons.1, hcons.2.2.1, hcons.2.2.2⟩

/-- Closed-form counterexample on `Fin 3` in `EuclideanSpace ℝ (Fin 2)` with `K = 1 > 0`,
`β = 1 ≥ 0`, and `lam = 1 / 2 > 0` separating `cs3VelIndirectRHSPaper` (with `(z k - z l)`) from
`cs3VelIndirectRHS` (with `(z l - z k)`): the trajectory is smooth and solves both the third-order
error equation and `L_B U = -cs3VelIndirectRHS` globally in time, yet
`cs3VelIndirectRHSPaper ≠ cs3VelIndirectRHS` and `L_B U ≠ -cs3VelIndirectRHSPaper` at `t = 0`. -/
theorem cs3_velIndirect_paperRHS_discrepancy_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let q₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, e₀, -e₀]
    let z₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![(-2 : ℝ) • e₀, e₀, e₀]
    let x : Fin 3 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![fun _ i ↦ q₀ i, 0, fun t i ↦ Real.exp (-(1 / 2 : ℝ) * t) • z₀ i]
    let u : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun t i ↦ -x 2 t i
    IsIndirectControlledSol (1 : Fin 2) (csWeight 1 1) u x ∧
      0 < consensusParam (x 2 0) ∧
      (∀ i, ContDiff ℝ ⊤ (fun s ↦ x 2 s i)) ∧
      (∀ t i, iteratedDeriv 3 (fun s ↦ x 2 s i) t +
        (3 * (1 / 2 : ℝ)) • iteratedDeriv 2 (fun s ↦ x 2 s i) t +
        (3 * (1 / 2 : ℝ) ^ 2) • deriv (fun s ↦ x 2 s i) t +
        ((1 / 2 : ℝ) ^ 3) • (x 2 t i - agentMean (x 2 0)) = 0) ∧
      (∀ t, (indirectBlockMatrix (csDerivWeight 1 1 (x 0 t)) (x 0 t) (x 2 t)).toEuclideanLin
          (stackAgents (u t)) =
        -stackAgents (cs3VelIndirectRHS (1 / 2) 1 1 (x 0 t) (x 1 t) (x 2 t))) ∧
      cs3VelIndirectRHSPaper (1 / 2) 1 1 (x 0 0) (x 1 0) (x 2 0) 0 ≠
        cs3VelIndirectRHS (1 / 2) 1 1 (x 0 0) (x 1 0) (x 2 0) 0 ∧
      (indirectBlockMatrix (csDerivWeight 1 1 (x 0 0)) (x 0 0) (x 2 0)).toEuclideanLin
          (stackAgents (u 0)) ≠
        -stackAgents (cs3VelIndirectRHSPaper (1 / 2) 1 1 (x 0 0) (x 1 0) (x 2 0)) := by
  intro e₀ q₀ z₀ x u
  have hcs : ∀ i j : Fin 3, csWeight 1 1 q₀ i j =
      if i = j then 0 else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 15 else 1 / 6 := by
    intro i j
    have hnsq : ‖q₀ i - q₀ j‖ ^ 2 =
        if i = j then 0 else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 4 else 1 := by
      rw [norm_sq_euclidean2]
      fin_cases i <;> fin_cases j <;> simp [q₀, e₀, EuclideanSpace.single] <;> norm_num
    rw [csWeight_apply, csDistSq1_apply, hnsq]
    fin_cases i <;> fin_cases j <;> simp [Real.rpow_neg_one] <;> norm_num
  have hmean0 : agentMean (x 2 0) = 0 := by
    have hx20 : x 2 0 = z₀ := by ext i α; simp [x]
    have hsum : ∑ i : Fin 3, z₀ i = 0 := by
      simp only [z₀, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      module
    rw [hx20, agentMean_def, hsum, smul_zero]
  have hint0 : ∀ i : Fin 3,
      ∑ j : Fin 3, csWeight 1 1 q₀ i j • (z₀ j - z₀ i) = -(1 / 2 : ℝ) • z₀ i := fun i ↦ by
    ext α; simp_rw [Fin.sum_univ_three, hcs]
    fin_cases i <;> fin_cases α <;> simp [z₀, e₀, EuclideanSpace.single] <;> norm_num
  have hx_sol : IsIndirectControlledSol (1 : Fin 2) (csWeight 1 1) u x := by
    refine ⟨fun t i ↦ ?_, fun l hl t i ↦ ?_, fun t i ↦ ?_⟩
    · simpa [x, u] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
    · have hl0 : l = 0 := by omega
      subst hl0; simpa [x] using hasDerivAt_const t (q₀ i)
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s))
          (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(1 / 2 : ℝ))).exp
      have hrhs : ∑ j : Fin 3, csWeight 1 1 (x 0 t) i j •
          (x (Fin.last 2) t j - x (Fin.last 2) t i) =
          (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) • z₀ i := by
        change ∑ j : Fin 3, csWeight 1 1 q₀ i j •
            (Real.exp (-(1 / 2 : ℝ) * t) • z₀ j - Real.exp (-(1 / 2 : ℝ) * t) • z₀ i) = _
        calc ∑ j : Fin 3, csWeight 1 1 q₀ i j •
                (Real.exp (-(1 / 2 : ℝ) * t) • z₀ j - Real.exp (-(1 / 2 : ℝ) * t) • z₀ i)
            = Real.exp (-(1 / 2 : ℝ) * t) •
                ∑ j : Fin 3, csWeight 1 1 q₀ i j • (z₀ j - z₀ i) := by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub, smul_comm]
          _ = (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) • z₀ i := by
              rw [hint0 i, smul_smul, mul_comm]
      have hx2_fun : (fun s ↦ x (Fin.last 2) s i) =
          fun s ↦ Real.exp (-(1 / 2 : ℝ) * s) • z₀ i := rfl
      rw [hx2_fun, hrhs]; exact hexp.smul_const (z₀ i)
  have hdisp : 0 < consensusParam (x 2 0) :=
    lt_of_le_of_ne (consensusParam_nonneg _) fun h0 ↦ by
      have hall := (consensusParam_eq_zero_iff (x 2 0)).mp h0.symm
      have hc : (x 2 0 0).ofLp 0 = (x 2 0 1).ofLp 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) ((hall 0).trans (hall 1).symm)
      norm_num [x, z₀, e₀, EuclideanSpace.single] at hc
  have hreg : ∀ i, ContDiff ℝ ⊤ (fun s ↦ x 2 s i) := fun _ ↦
    ((contDiff_const.mul contDiff_id).exp).smul contDiff_const
  have hode : ∀ t i, iteratedDeriv 3 (fun s ↦ x 2 s i) t +
      (3 * (1 / 2 : ℝ)) • iteratedDeriv 2 (fun s ↦ x 2 s i) t +
      (3 * (1 / 2 : ℝ) ^ 2) • deriv (fun s ↦ x 2 s i) t +
      ((1 / 2 : ℝ) ^ 3) • (x 2 t i - agentMean (x 2 0)) = 0 := fun t i ↦ by
    have hbin := exp_neg_half_dampedBinomial (z₀ i) t 2
    rw [ODE.dampedBinomialOp_three] at hbin
    have hx2f : (fun s ↦ Real.exp (-(1 / 2 : ℝ) * s) • z₀ i) = fun s ↦ x 2 s i := rfl
    have hx2t : Real.exp (-(1 / 2 : ℝ) * t) • z₀ i = x 2 t i := rfl
    rw [hx2f, hx2t] at hbin
    simpa [hmean0] using hbin
  have hsys : ∀ t : ℝ,
      (indirectBlockMatrix (csDerivWeight 1 1 (x 0 t)) (x 0 t) (x 2 t)).toEuclideanLin
          (stackAgents (u t)) =
        -stackAgents (cs3VelIndirectRHS (1 / 2) 1 1 (x 0 t) (x 1 t) (x 2 t)) :=
    fun t ↦ (cs3_velIndirect_errorODE_iff_blockMatrix hx_sol (1 / 2) t).mp (hode t)
  have hdiff_ne : cs3VelIndirectRHSPaper (1 / 2) 1 1 (x 0 0) (x 1 0) (x 2 0) 0 ≠
      cs3VelIndirectRHS (1 / 2) 1 1 (x 0 0) (x 1 0) (x 2 0) 0 := by
    intro heq
    have hsub : (cs3VelIndirectRHSPaper (1 / 2) 1 1 (x 0 0) (x 1 0) (x 2 0) 0 -
        cs3VelIndirectRHS (1 / 2) 1 1 (x 0 0) (x 1 0) (x 2 0) 0).ofLp 0 = 0 := by
      rw [heq, sub_self, PiLp.zero_apply]
    rw [cs3VelIndirectRHSPaper_sub_cs3VelIndirectRHS] at hsub
    have hx00 : x 0 0 = q₀ := rfl
    have hx20 : x 2 0 = z₀ := by ext i α; simp [x]
    rw [hx00, hx20] at hsub
    simp_rw [Fin.sum_univ_three, hcs] at hsub
    simp only [PiLp.smul_apply, smul_eq_mul, z₀, e₀, EuclideanSpace.single] at hsub
    norm_num at hsub
  have hmat_ne :
      (indirectBlockMatrix (csDerivWeight 1 1 (x 0 0)) (x 0 0) (x 2 0)).toEuclideanLin
          (stackAgents (u 0)) ≠
        -stackAgents (cs3VelIndirectRHSPaper (1 / 2) 1 1 (x 0 0) (x 1 0) (x 2 0)) := by
    intro heq
    have h1 := congrArg unstackAgents ((hsys 0).symm.trans heq)
    rw [unstackAgents_neg, unstackAgents_neg, unstackAgents_stackAgents,
      unstackAgents_stackAgents] at h1
    exact hdiff_ne (neg_inj.mp (congrFun h1 0)).symm
  exact ⟨hx_sol, hdisp, hreg, hode, hsys, hdiff_ne, hmat_ne⟩

end ConcreteWitnesses

end Papers.arxiv_2511_19252
