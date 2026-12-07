module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zawadi Mdoe, Dinesh Krishnamoorthy,
   Johannes Jäschke, "Stability Properties of the Adaptive Horizon Multi-Stage MPC",
   arXiv:2305.19448, https://arxiv.org/abs/2305.19448, DOI:
   https://doi.org/10.1016/j.jprocont.2023.103002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19448.TerminalRadius

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Common-Gain Terminal Ingredients for Fully Branched Scenario Trees

Formalization under standard Lean axioms of the common-gain multi-scenario Stein Lyapunov
equations, common terminal region radius, compactness and interior-origin properties, weighted
multi-scenario quadratic terminal cost, Rayleigh eigenvalue sandwich, robust control invariance,
local control Lyapunov descent, and a concrete `Fin 2` nonlinear open-loop unstable multi-scenario
witness from Section 4.2.2 of Zawadi Mdoe, Dinesh Krishnamoorthy, and Johannes Jäschke,
*Stability Properties of the Adaptive Horizon Multi-Stage MPC* (`arXiv:2305.19448v1`,
`manuscript.tex`).

## Main declarations

- **Common-gain Stein equations and open-loop counterexample**:
  `existsUnique_commonGain_stein_posDef`, `not_exists_posDef_openLoop_stein_two_smul_one`.
- **Common terminal region radius and topology**: `commonTerminalRadius`, `commonTerminalRadius_le`,
  `commonTerminalRadius_pos`, `closedBall_commonTerminalRadius_eq_iInter`,
  `isCompact_closedBall_commonTerminalRadius`, `zero_mem_interior_closedBall_commonTerminalRadius`.
- **Weighted multi-scenario terminal cost**: `weightedTerminalCost`,
  `weightedTerminalCost_eq_quadraticCost_sum`, `posDef_sum_smul_steinSeries`,
  `weightedTerminalCost_sandwich`.
- **Common-ball robust invariance and Lyapunov descent**:
  `isRobustPositiveInvariantSet_commonTerminalBall`,
  `isRobustControlInvariantSet_commonTerminalBall`, `quadraticCost_commonBall_descent`,
  `quadraticCost_commonBall_le_neg_stage`, `weightedTerminalCost_scenario_descent`.
- **Concrete `Fin 2` multi-scenario nonlinear witness**: `witness_terminalIngredients_fin_two`.

## Source correspondence

- `manuscript.tex` (`arXiv:2305.19448v1`):
  - Section 4.2.2 (Terminal ingredients for a fully branched scenario tree, Steps 1–4, lines
    494–511): `existsUnique_commonGain_stein_posDef`,
    `not_exists_posDef_openLoop_stein_two_smul_one`, `commonTerminalRadius`,
    `closedBall_commonTerminalRadius_eq_iInter`, `weightedTerminalCost`,
    `posDef_sum_smul_steinSeries`, `weightedTerminalCost_scenario_descent`.
  - Bridge to Section 5 (Assumption 6, lines 771–780):
    `isCompact_closedBall_commonTerminalRadius`,
    `zero_mem_interior_closedBall_commonTerminalRadius`, `weightedTerminalCost_sandwich`,
    `isRobustControlInvariantSet_commonTerminalBall`, `quadraticCost_commonBall_descent`,
    `quadraticCost_commonBall_le_neg_stage`.

## Formalization notes

- **Closed-loop Stein equation in Section 4.2.2, Step 2 (`manuscript.tex`, line 502)**:
  Step 2 writes the discrete Lyapunov equation as $A_r^\top P_r A_r + Q = P_r^\top$ using the
  open-loop state matrix $A_r$ and open-loop state weight $Q$, whereas Step 1 selects a common
  stabilizing feedback gain $K$ for an open-loop unstable plant and Step 3 evaluates Lemma 2 with
  closed-loop $A_{K_r} = A_r - B_r K$ and $W = Q + K^\top R K$. For the open-loop unstable plant
  $A_r = 2 I_2$, $B_r = I_2$ stabilized by $K = \frac{3}{2} I_2$,
  `not_exists_posDef_openLoop_stein_two_smul_one` proves that no positive-definite $P_r \succ 0$
  satisfies $P_r - A_r^\top P_r A_r = Q$, while `existsUnique_commonGain_stein_posDef` establishes
  existence, uniqueness, and positive definiteness for the closed-loop Stein equation
  $P_r - A_{K_r}^\top P_r A_{K_r} = Q + K^\top R K$.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2305_19448

open Dynamics Matrix

/-! ## Section 4.2.2: Fully Branched Scenario Tree Common Terminal Ingredients -/

section FullyBranchedScenarioTree

variable {nx nu nd : ℕ} {ι : Type*}
  {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
    EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx)}

private lemma not_isSchurStable_of_pow00 {A : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hpow : ∀ k : ℕ, (A ^ k) 0 0 = r ^ k) : ¬ A.IsSchurStable := fun hschur ↦ by
  have h00 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (isSchurStable_iff.mp hschur) 0) 0
  simp only [hpow, Matrix.zero_apply] at h00
  linarith [ge_of_tendsto h00 (Eventually.of_forall fun k ↦ one_le_pow₀ hr)]

/-- Existence, uniqueness, and positive definiteness of the closed-loop Stein Lyapunov matrix
`steinSeries (closedLoopMatrix f (d r) K) (closedLoopStageMatrix Q R K)` under a common stabilizing
gain `K` when $Q \succ 0$ and $R \succeq 0$. -/
theorem existsUnique_commonGain_stein_posDef (d : ι → EuclideanSpace ℝ (Fin nd))
    (K : Matrix (Fin nu) (Fin nx) ℝ) {Q : Matrix (Fin nx) (Fin nx) ℝ}
    {R : Matrix (Fin nu) (Fin nu) ℝ} (hQ : Q.PosDef) (hR : R.PosSemidef)
    (hstab : ∀ r : ι, (closedLoopMatrix f (d r) K).IsSchurStable) (r : ι) :
    let AK := closedLoopMatrix f (d r) K; let W := closedLoopStageMatrix Q R K
    (steinLinearMap AK (steinSeries AK W) = W ∧ (steinSeries AK W).PosDef) ∧
      ∀ P : Matrix (Fin nx) (Fin nx) ℝ, steinLinearMap AK P = W → P = steinSeries AK W := by
  intro AK W
  exact ⟨⟨(hstab r).steinLinearMap_steinSeries W,
    (hstab r).posDef_steinSeries (posDef_closedLoopStageMatrix hQ hR K)⟩,
    fun _ hP ↦ (hstab r).eq_steinSeries_of_steinLinearMap_eq hP⟩

/-- Counterexample on `Fin 2` showing that for $A_r = 2 I_2$, $B_r = I_2$, and stabilizing gain
$K = \frac{3}{2} I_2$, the closed-loop matrix $A_r - B_r K = \frac{1}{2} I_2$ is Schur stable,
whereas the open-loop Stein equation $P - A_r^\top P A_r = Q$ admits no `PosDef` solution `P` for
any $Q \succ 0$. -/
theorem not_exists_posDef_openLoop_stein_two_smul_one {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) :
    let Ar : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1; let Br : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : Matrix (Fin 2) (Fin 2) ℝ := (3 / 2 : ℝ) • 1
    (Ar - Br * K).IsSchurStable ∧
      ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ steinLinearMap Ar P = Q := by
  intro Ar Br K
  have hcl : Ar - Br * K = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; simp [Ar, Br, K]; ring
  refine ⟨hcl ▸ isSchurStable_smul_one (by norm_num), fun ⟨P, hP, hstein⟩ ↦ ?_⟩
  exact not_isSchurStable_of_pow00 (by norm_num : (1 : ℝ) ≤ 2) (fun k ↦ by simp [Ar, smul_pow])
    (isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P, Q, hP, hQ, hstein⟩)

/-- Common terminal region radius $c_f := \min_{r \in \iota} c_f^r$ across a nonempty finite
parameter index type `ι`. -/
def commonTerminalRadius [Fintype ι] [Nonempty ι] (cf : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty cf

/-- Definitional unfolding of `commonTerminalRadius`. -/
theorem commonTerminalRadius_def [Fintype ι] [Nonempty ι] (cf : ι → ℝ) :
    commonTerminalRadius cf = Finset.univ.inf' Finset.univ_nonempty cf := by rfl

/-- Greatest-lower-bound characterization of `commonTerminalRadius cf`. -/
@[simp, grind =] lemma le_commonTerminalRadius_iff [Fintype ι] [Nonempty ι] {cf : ι → ℝ} {c : ℝ} :
    c ≤ commonTerminalRadius cf ↔ ∀ r : ι, c ≤ cf r := by
  rw [commonTerminalRadius_def, Finset.le_inf'_iff]
  exact ⟨fun h r ↦ h r (Finset.mem_univ r), fun h r _ ↦ h r⟩

/-- Pointwise upper bound `commonTerminalRadius cf ≤ cf r` for each realization `r : ι`. -/
theorem commonTerminalRadius_le [Fintype ι] [Nonempty ι] (cf : ι → ℝ) (r : ι) :
    commonTerminalRadius cf ≤ cf r :=
  le_commonTerminalRadius_iff.mp le_rfl r

/-- Strict positivity of `commonTerminalRadius cf` when all scenario radii `cf r` are positive. -/
theorem commonTerminalRadius_pos [Fintype ι] [Nonempty ι] {cf : ι → ℝ} (hpos : ∀ r : ι, 0 < cf r) :
    0 < commonTerminalRadius cf := by
  rw [commonTerminalRadius_def]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ hpos r

/-- Intersection identity identifying the closed ball of radius `commonTerminalRadius cf` with the
intersection $\bigcap_r \overline{B}(0, c_f^r)$ of the scenario terminal balls. -/
theorem closedBall_commonTerminalRadius_eq_iInter {E : Type*} [SeminormedAddCommGroup E]
    [Fintype ι] [Nonempty ι] (cf : ι → ℝ) :
    Metric.closedBall (0 : E) (commonTerminalRadius cf) = ⋂ r : ι, Metric.closedBall (0 : E) (cf r)
    := by
  ext x; simp only [Metric.mem_closedBall, Set.mem_iInter, le_commonTerminalRadius_iff]

/-- Compactness of the common terminal closed ball in `EuclideanSpace ℝ (Fin nx)`. -/
theorem isCompact_closedBall_commonTerminalRadius [Fintype ι] [Nonempty ι] (cf : ι → ℝ) :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin nx)) (commonTerminalRadius cf)) :=
  isCompact_closedBall (0 : EuclideanSpace ℝ (Fin nx)) (commonTerminalRadius cf)

/-- When `0 < commonTerminalRadius cf`, the origin lies in the topological interior of the common
terminal closed ball `Metric.closedBall 0 (commonTerminalRadius cf)`. -/
theorem zero_mem_interior_closedBall_commonTerminalRadius [Fintype ι] [Nonempty ι] {cf : ι → ℝ}
    (hpos : 0 < commonTerminalRadius cf) :
    (0 : EuclideanSpace ℝ (Fin nx)) ∈
      interior (Metric.closedBall 0 (commonTerminalRadius cf)) :=
  mem_interior.mpr ⟨Metric.ball 0 (commonTerminalRadius cf), Metric.ball_subset_closedBall,
    Metric.isOpen_ball, Metric.mem_ball_self hpos⟩

/-- Weighted multi-scenario quadratic terminal cost $\sum_{r \in \iota} \omega_r (x^\top P_r x)$. -/
noncomputable def weightedTerminalCost [Fintype ι] (ω : ι → ℝ) (P : ι → Matrix (Fin nx) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) : ℝ :=
  ∑ r : ι, ω r * quadraticCost (P r) x

/-- Definitional unfolding of `weightedTerminalCost`. -/
theorem weightedTerminalCost_def [Fintype ι] (ω : ι → ℝ) (P : ι → Matrix (Fin nx) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) :
    weightedTerminalCost ω P x = ∑ r : ι, ω r * quadraticCost (P r) x := by rfl

/-- `weightedTerminalCost` vanishes at `0`. -/
@[simp, grind =] lemma weightedTerminalCost_zero [Fintype ι] (ω : ι → ℝ)
    (P : ι → Matrix (Fin nx) (Fin nx) ℝ) : weightedTerminalCost ω P 0 = 0 := by
  simp [weightedTerminalCost_def]

/-- Linearity identity expressing `weightedTerminalCost ω P x` as the single quadratic form
`quadraticCost (∑ r, ω r • P r) x`. -/
theorem weightedTerminalCost_eq_quadraticCost_sum [Fintype ι] (ω : ι → ℝ)
    (P : ι → Matrix (Fin nx) (Fin nx) ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    weightedTerminalCost ω P x = quadraticCost (∑ r : ι, ω r • P r) x := by
  rw [weightedTerminalCost_def, quadraticCost_eq_dotProduct, sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simp [quadraticCost_eq_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Positive definiteness of the scenario-weighted Stein matrix `∑ r, ω r • steinSeries (AK r) W`
and strict positivity of `weightedTerminalCost` away from `0` under nonnegative weights with
positive sum. -/
theorem posDef_sum_smul_steinSeries [Fintype ι] {AK : ι → Matrix (Fin nx) (Fin nx) ℝ}
    {W : Matrix (Fin nx) (Fin nx) ℝ} (hstab : ∀ r : ι, (AK r).IsSchurStable) (hW : W.PosDef)
    {ω : ι → ℝ} (hω_nn : ∀ r : ι, 0 ≤ ω r) (hω_pos : 0 < ∑ r : ι, ω r) :
    let P := fun r ↦ steinSeries (AK r) W
    (∑ r : ι, ω r • P r).PosDef ∧ (∀ x, 0 ≤ weightedTerminalCost ω P x) ∧
      (∀ x, x ≠ 0 → 0 < weightedTerminalCost ω P x) := by
  classical
  intro P
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ι, 0 < ω r₀ := by
    by_contra! hall; linarith [Finset.sum_nonpos fun r (_ : r ∈ Finset.univ) ↦ hall r]
  have hsplit : (∑ r : ι, ω r • P r) = ω r₀ • P r₀ + ∑ r ∈ Finset.univ.erase r₀, ω r • P r :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ r₀)).symm
  have hsum_pd : (∑ r : ι, ω r • P r).PosDef := hsplit ▸ (((hstab r₀).posDef_steinSeries hW).smul
    hr₀).add_posSemidef (posSemidef_sum _ fun r _ ↦
      ((hstab r).posDef_steinSeries hW).posSemidef.smul (hω_nn r))
  refine ⟨hsum_pd, fun x ↦ ?_, fun x hx ↦ ?_⟩ <;>
    rw [weightedTerminalCost_eq_quadraticCost_sum, quadraticCost_eq_dotProduct]
  · simpa only [star_trivial] using hsum_pd.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  · simpa only [star_trivial] using
      hsum_pd.dotProduct_mulVec_pos (fun h0 ↦ hx (WithLp.ofLp_injective 2 h0))

/-- Rayleigh eigenvalue sandwich for `weightedTerminalCost ω P` when `∑ r, ω r • P r` is positive
definite (`nx > 0`), yielding `0 < c_lo ≤ c_hi` such that
`c_lo * ‖x‖ ^ 2 ≤ weightedTerminalCost ω P x ≤ c_hi * ‖x‖ ^ 2` for all `x`. -/
theorem weightedTerminalCost_sandwich [Fintype ι] [NeZero nx] {ω : ι → ℝ}
    {P : ι → Matrix (Fin nx) (Fin nx) ℝ} (hP : (∑ r : ι, ω r • P r).PosDef) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
      ∀ x : EuclideanSpace ℝ (Fin nx),
        c_lo * ‖x‖ ^ 2 ≤ weightedTerminalCost ω P x ∧
          weightedTerminalCost ω P x ≤ c_hi * ‖x‖ ^ 2 := by
  obtain ⟨c_lo, c_hi, hlo, hle, hsand⟩ := quadraticCost_posDef_sandwich hP
  refine ⟨c_lo, c_hi, hlo, hle, fun x ↦ ?_⟩
  rw [weightedTerminalCost_eq_quadraticCost_sum]
  exact hsand x

section CommonBallBounds

variable [Fintype ι] [Nonempty ι] {d : ι → EuclideanSpace ℝ (Fin nd)}
  {K : Matrix (Fin nu) (Fin nx) ℝ} {σBar M q : ι → ℝ} {lamMinW lamMaxW εLQ : ℝ}

/-- Robust positive invariance (`Dynamics.IsRobustPositiveInvariantSet`) of the common terminal
ball across `Set.range d` under `terminalFeedbackLaw K`. -/
theorem isRobustPositiveInvariantSet_commonTerminalBall {X : Set (EuclideanSpace ℝ (Fin nx))}
    (hσ0 : ∀ r, 0 ≤ σBar r) (hσ1 : ∀ r, σBar r < 1) (hε0 : 0 < εLQ) (helam : εLQ < lamMinW)
    (hlam : lamMinW ≤ lamMaxW) (hM : ∀ r, 0 < M r) (hq : ∀ r, 1 < q r)
    (hAK : ∀ r v, ‖(closedLoopMatrix f (d r) K).toEuclideanLin v‖ ≤ σBar r * ‖v‖)
    (hres : ∀ r, ∀ z ∈ Metric.closedBall 0
        (terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)),
      ‖nonlinearResidual f z (terminalFeedbackLaw K z) (d r)‖ ≤ M r * (‖z‖ : ℝ) ^ q r)
    (hX : Metric.closedBall 0
      (commonTerminalRadius fun r ↦ terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)) ⊆ X) :
    let cf := fun r ↦ terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)
    IsRobustPositiveInvariantSet (fun x w ↦ f x (terminalFeedbackLaw K x) w) X
      (Set.range d) (Metric.closedBall 0 (commonTerminalRadius cf)) := by
  intro cf; rw [isRobustPositiveInvariantSet_iff]; refine ⟨hX, fun x hx w ⟨r, hw⟩ ↦ ?_⟩; subst hw
  have hxr := Metric.closedBall_subset_closedBall (commonTerminalRadius_le cf r) hx
  have hstep := (norm_closedLoop_le_of_mem_terminalBall
    (hσ0 r) (hσ1 r) hε0 helam hlam (hM r) (hq r) (hAK r) (hres r) hxr).1
  have hx_le : ‖x‖ ≤ commonTerminalRadius cf := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  simpa [Metric.mem_closedBall, dist_zero_right] using hstep.trans hx_le

/-- Robust control invariance (`Dynamics.IsRobustControlInvariantSet`) of the common terminal ball
within state set `X` and input set `U` across `Set.range d`. -/
theorem isRobustControlInvariantSet_commonTerminalBall {X : Set (EuclideanSpace ℝ (Fin nx))}
    {U : Set (EuclideanSpace ℝ (Fin nu))} (hσ0 : ∀ r, 0 ≤ σBar r) (hσ1 : ∀ r, σBar r < 1)
    (hε0 : 0 < εLQ) (helam : εLQ < lamMinW) (hlam : lamMinW ≤ lamMaxW) (hM : ∀ r, 0 < M r)
    (hq : ∀ r, 1 < q r)
    (hAK : ∀ r v, ‖(closedLoopMatrix f (d r) K).toEuclideanLin v‖ ≤ σBar r * ‖v‖)
    (hres : ∀ r, ∀ z ∈ Metric.closedBall 0
        (terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)),
      ‖nonlinearResidual f z (terminalFeedbackLaw K z) (d r)‖ ≤ M r * (‖z‖ : ℝ) ^ q r)
    (hX : Metric.closedBall 0
      (commonTerminalRadius fun r ↦ terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)) ⊆ X)
    (hU : ∀ x ∈ Metric.closedBall 0
      (commonTerminalRadius fun r ↦ terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)),
      terminalFeedbackLaw K x ∈ U) :
    let cf := fun r ↦ terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)
    IsRobustControlInvariantSet f X U (Set.range d)
      (Metric.closedBall 0 (commonTerminalRadius cf)) :=
  (isRobustPositiveInvariantSet_commonTerminalBall
    hσ0 hσ1 hε0 helam hlam hM hq hAK hres hX).isRobustControlInvariantSet_of_policy hU

/-- Single-realization Stein Lyapunov decrease `quadraticCost (P r) x⁺ - quadraticCost (P r) x ≤
-εLQ * ‖x‖ ^ 2` for every scenario `r : ι` on the common terminal ball. -/
theorem quadraticCost_commonBall_descent {W : Matrix (Fin nx) (Fin nx) ℝ} (hW_symm : W.IsSymm)
    (hσ0 : ∀ r, 0 ≤ σBar r) (hσ1 : ∀ r, σBar r < 1) (hε0 : 0 < εLQ) (helam : εLQ < lamMinW)
    (hlam : lamMinW ≤ lamMaxW) (hM : ∀ r, 0 < M r) (hq : ∀ r, 1 < q r)
    (hAK : ∀ r v, ‖(closedLoopMatrix f (d r) K).toEuclideanLin v‖ ≤ σBar r * ‖v‖)
    (hW_lo : ∀ v, lamMinW * ‖v‖ ^ 2 ≤ quadraticCost W v)
    (hW_norm : ∀ v, ‖W.toEuclideanLin v‖ ≤ lamMaxW * ‖v‖)
    (hres : ∀ r, ∀ z ∈ Metric.closedBall 0
        (terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)),
      ‖nonlinearResidual f z (terminalFeedbackLaw K z) (d r)‖ ≤ M r * (‖z‖ : ℝ) ^ q r)
    (r : ι) {x : EuclideanSpace ℝ (Fin nx)} (hx : x ∈ Metric.closedBall 0
      (commonTerminalRadius fun s ↦ terminalRadius (σBar s) lamMinW lamMaxW εLQ (M s) (q s))) :
    let P := fun s ↦ steinSeries (closedLoopMatrix f (d s) K) W
    quadraticCost (P r) (f x (terminalFeedbackLaw K x) (d r)) - quadraticCost (P r) x ≤
      -εLQ * ‖x‖ ^ 2 := by
  intro P
  have hxr := Metric.closedBall_subset_closedBall (commonTerminalRadius_le _ r) hx
  exact (quadraticCost_steinSeries_descent_of_mem_terminalBall hW_symm (hσ0 r) (hσ1 r) hε0 helam
    hlam (hM r) (hq r) (hAK r) hW_lo hW_norm (hres r) hxr).2

/-- Single-realization local control Lyapunov stage-cost decrease on the common terminal ball. -/
theorem quadraticCost_commonBall_le_neg_stage {W : Matrix (Fin nx) (Fin nx) ℝ} (hW_symm : W.IsSymm)
    {ℓ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nd) → ℝ}
    (hσ0 : ∀ r, 0 ≤ σBar r) (hσ1 : ∀ r, σBar r < 1) (hε0 : 0 < εLQ) (helam : εLQ < lamMinW)
    (hlam : lamMinW ≤ lamMaxW) (hM : ∀ r, 0 < M r) (hq : ∀ r, 1 < q r)
    (hAK : ∀ r v, ‖(closedLoopMatrix f (d r) K).toEuclideanLin v‖ ≤ σBar r * ‖v‖)
    (hW_lo : ∀ v, lamMinW * ‖v‖ ^ 2 ≤ quadraticCost W v)
    (hW_norm : ∀ v, ‖W.toEuclideanLin v‖ ≤ lamMaxW * ‖v‖)
    (hres : ∀ r, ∀ z ∈ Metric.closedBall 0
        (terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)),
      ‖nonlinearResidual f z (terminalFeedbackLaw K z) (d r)‖ ≤ M r * (‖z‖ : ℝ) ^ q r)
    (hℓ : ∀ r, ∀ z ∈ Metric.closedBall 0
        (terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)),
      ℓ z (terminalFeedbackLaw K z) (d r) ≤ quadraticCost W z - (lamMinW - εLQ) * ‖z‖ ^ 2)
    (r : ι) {x : EuclideanSpace ℝ (Fin nx)} (hx : x ∈ Metric.closedBall 0
      (commonTerminalRadius fun s ↦ terminalRadius (σBar s) lamMinW lamMaxW εLQ (M s) (q s))) :
    let P := fun s ↦ steinSeries (closedLoopMatrix f (d s) K) W
    quadraticCost (P r) (f x (terminalFeedbackLaw K x) (d r)) - quadraticCost (P r) x ≤
      -ℓ x (terminalFeedbackLaw K x) (d r) := by
  intro P
  have hxr := Metric.closedBall_subset_closedBall (commonTerminalRadius_le _ r) hx
  exact quadraticCost_steinSeries_le_neg_stage_of_mem_terminalBall (ℓ := fun z u ↦ ℓ z u (d r))
    hW_symm (hσ0 r) (hσ1 r) hε0 helam hlam (hM r) (hq r) (hAK r) hW_lo hW_norm (hres r) (hℓ r) hxr

/-- Scenario-weighted Lyapunov descent of `weightedTerminalCost ω P` across all realizations on the
common terminal ball. -/
theorem weightedTerminalCost_scenario_descent {W : Matrix (Fin nx) (Fin nx) ℝ}
    (hW_symm : W.IsSymm) {ω : ι → ℝ} (hω_nn : ∀ r : ι, 0 ≤ ω r) (hσ0 : ∀ r, 0 ≤ σBar r)
    (hσ1 : ∀ r, σBar r < 1) (hε0 : 0 < εLQ) (helam : εLQ < lamMinW) (hlam : lamMinW ≤ lamMaxW)
    (hM : ∀ r, 0 < M r) (hq : ∀ r, 1 < q r)
    (hAK : ∀ r v, ‖(closedLoopMatrix f (d r) K).toEuclideanLin v‖ ≤ σBar r * ‖v‖)
    (hW_lo : ∀ v, lamMinW * ‖v‖ ^ 2 ≤ quadraticCost W v)
    (hW_norm : ∀ v, ‖W.toEuclideanLin v‖ ≤ lamMaxW * ‖v‖) (hres : ∀ r, ∀ z ∈ Metric.closedBall 0
      (terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)),
      ‖nonlinearResidual f z (terminalFeedbackLaw K z) (d r)‖ ≤ M r * (‖z‖ : ℝ) ^ q r)
    {x : EuclideanSpace ℝ (Fin nx)} (hx : x ∈ Metric.closedBall 0
      (commonTerminalRadius fun r ↦ terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r))) :
    let P := fun r ↦ steinSeries (closedLoopMatrix f (d r) K) W
    (∑ r : ι, ω r * quadraticCost (P r) (f x (terminalFeedbackLaw K x) (d r))) -
        weightedTerminalCost ω P x ≤ -(∑ r : ι, ω r) * εLQ * ‖x‖ ^ 2 := by
  intro P; rw [weightedTerminalCost_def, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (g := fun r ↦ ω r * (-εLQ * ‖x‖ ^ 2)) fun r _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul]; ring)
  have hdesc := quadraticCost_commonBall_descent hW_symm hσ0 hσ1 hε0 helam hlam hM hq hAK hW_lo
    hW_norm hres r hx
  rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hdesc (hω_nn r)

end CommonBallBounds

end FullyBranchedScenarioTree

/-! ## Concrete `Fin 2` Multi-Scenario Nonlinear Witness -/

section FinTwoWitness

private noncomputable def witnessDynamics (x u d : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (diagonal ![6 / 5 + d 0, 5 / 4 + d 1]).toEuclideanLin x + u +
    ((1 / 4 : ℝ) * x 0 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    ((1 / 4 : ℝ) * x 1 ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma witnessDynamics_zero (d : EuclideanSpace ℝ (Fin 2)) :
    witnessDynamics 0 0 d = 0 := by
  simp [witnessDynamics]

private noncomputable def witnessDisturbance : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => WithLp.toLp 2 ![1 / 10, 1 / 5]

private lemma hasFDerivAt_coordQuad (i : Fin 2) : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
    ((1 / 4 : ℝ) * (EuclideanSpace.proj i x) ^ 2) • EuclideanSpace.single i (1 : ℝ))
    (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
  have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 4 : ℝ) * ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa using ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      (x := 0).pow 2).const_mul (1 / 4 : ℝ)
  simpa using hd.smul_const (EuclideanSpace.single i (1 : ℝ))

private lemma linearizedMatrices_witnessDynamics (d : EuclideanSpace ℝ (Fin 2)) :
    linearizedStateMatrix witnessDynamics d = diagonal ![6 / 5 + d 0, 5 / 4 + d 1] ∧
      linearizedInputMatrix witnessDynamics d = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![6 / 5 + d 0, 5 / 4 + d 1]
  have hx : HasFDerivAt (fun x ↦ witnessDynamics x 0 d)
      A.toEuclideanLin.toContinuousLinearMap 0 := by
    have hsum := ((A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt (x := 0)).add
      (hasFDerivAt_coordQuad 0)).add (hasFDerivAt_coordQuad 1)
    rw [add_zero, add_zero] at hsum; exact hsum.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp only [witnessDynamics, Pi.add_apply, add_zero]; rfl)
  have hu : HasFDerivAt (fun u ↦ witnessDynamics 0 u d)
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap 0 :=
    ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap.hasFDerivAt
      (x := 0)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
        ext i; simp [witnessDynamics, toEuclideanLin])
  exact ⟨by rw [linearizedStateMatrix_def, hx.fderiv]; exact toEuclideanLin.symm_apply_apply A,
    by rw [linearizedInputMatrix_def, hu.fderiv]; exact toEuclideanLin.symm_apply_apply 1⟩

private lemma closedLoop_and_residual_witnessDynamics (d x u : EuclideanSpace ℝ (Fin 2)) :
    closedLoopMatrix witnessDynamics d 1 = diagonal ![1 / 5 + d 0, 1 / 4 + d 1] ∧
      nonlinearResidual witnessDynamics x u d = ((1 / 4) * x 0 ^ 2) • EuclideanSpace.single 0 1 +
        ((1 / 4) * x 1 ^ 2) • EuclideanSpace.single 1 1 := by
  obtain ⟨hA, hB⟩ := linearizedMatrices_witnessDynamics d; refine ⟨?_, ?_⟩
  · rw [closedLoopMatrix_def, hA, hB, Matrix.one_mul]; ext i j; fin_cases i <;> fin_cases j
    · simp; ring
    · simp
    · simp
    · simp; ring
  · rw [nonlinearResidual_def, hA, hB]; dsimp [witnessDynamics]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin u = u := by ext i; simp [toEuclideanLin]
    rw [h1]; abel

private lemma norm_diagonal_fin_two_le {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hac : a ≤ c)
    (hbc : b ≤ c) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(diagonal ![a, b]).toEuclideanLin v‖ ≤ c * ‖v‖ := by
  have hc0 : 0 ≤ c := ha0.trans hac
  have hsq : ‖(diagonal ![a, b]).toEuclideanLin v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp,
      mulVec_diagonal, cons_val_zero, cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1), pow_le_pow_left₀ ha0 hac 2,
      pow_le_pow_left₀ hb0 hbc 2]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc0 (norm_nonneg v)) hsq

/-- Concrete `Fin 2` multi-scenario nonlinear witness exhibiting a genuinely nonlinear, open-loop
unstable uncertain plant with two distinct disturbance realizations `d 0 ≠ d 1` satisfying
`HasSphericalTerminalRegions`, `HasStabilizingLQRTerminalLaw`, positive-definite scenario and
weighted Stein matrices with Rayleigh sandwich bounds, compact common terminal ball with `0` in its
interior, robust control invariance, and scenario-by-scenario plus weighted Lyapunov descent. -/
theorem witness_terminalIngredients_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (d : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      let K : Matrix (Fin 2) (Fin 2) ℝ := 1; let Q := diagonal ![(2 : ℝ), 3]
      let R := diagonal ![(1 : ℝ), 2]; let W := closedLoopStageMatrix Q R K
      let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦
        steinSeries (closedLoopMatrix f (d r) K) W
      let cf : Fin 2 → ℝ := fun r ↦ terminalRadius (![1 / 4, 9 / 20] r) 3 5 1 (1 / 4) 2
      let Xf : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun r ↦ Metric.closedBall 0 (cf r)
      let cfCommon : ℝ := commonTerminalRadius cf; let ω : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
      let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      d 0 ≠ d 1 ∧
        (¬ (linearizedStateMatrix f (d 0)).IsSchurStable) ∧
        (nonlinearResidual f e₀ (terminalFeedbackLaw K e₀) (d 0) ≠ 0) ∧
        (∀ r : Fin 2, ∃ M : ℝ, 0 < M ∧ ∃ q : ℝ, 1 < q ∧ ∀ x ∈ X,
          ‖nonlinearResidual f x (terminalFeedbackLaw K x) (d r)‖ ≤ M * (‖x‖ : ℝ) ^ q) ∧
        HasSphericalTerminalRegions 0 cf Xf ∧
        HasStabilizingLQRTerminalLaw f d 0 (fun _ ↦ K) Xf ∧
        (∀ r : Fin 2, 0 < cf r ∧ (P r).PosDef) ∧
        0 < cfCommon ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (Metric.closedBall 0 cfCommon) ∧
        IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) cfCommon) ∧
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) cfCommon = ⋂ r : Fin 2, Xf r) ∧
        (∀ r : Fin 2, IsPositiveInvariantSet (fun x ↦ f x (terminalFeedbackLaw K x) (d r)) X
          (Xf r)) ∧
        (∀ r : Fin 2, ∀ x ∈ Xf r,
          quadraticCost (P r) (f x (terminalFeedbackLaw K x) (d r)) - quadraticCost (P r) x ≤
            -‖x‖ ^ 2) ∧
        ((∑ r : Fin 2, ω r • P r).PosDef ∧
          (∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧ ∀ x,
            c_lo * ‖x‖ ^ 2 ≤ weightedTerminalCost ω P x ∧
              weightedTerminalCost ω P x ≤ c_hi * ‖x‖ ^ 2) ∧
          ∀ x ∈ Metric.closedBall 0 cfCommon,
            (∑ r : Fin 2, ω r * quadraticCost (P r) (f x (terminalFeedbackLaw K x) (d r))) -
              weightedTerminalCost ω P x ≤ -‖x‖ ^ 2) ∧
        IsRobustControlInvariantSet f X U (Set.range d) (Metric.closedBall 0 cfCommon) := by
  refine ⟨witnessDynamics, witnessDisturbance, ?_⟩
  intro K Q R W P cf Xf cfCommon ω X U e₀
  let σBar : Fin 2 → ℝ := ![1 / 4, 9 / 20]
  have hW_eq : W = diagonal ![(3 : ℝ), 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, closedLoopStageMatrix_def, Q, R, K] <;>
      norm_num
  have hW_pd : W.PosDef := hW_eq ▸ PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hW_lo : ∀ v : EuclideanSpace ℝ (Fin 2), 3 * ‖v‖ ^ 2 ≤ quadraticCost W v := fun v ↦ by
    rw [hW_eq, quadraticCost_eq_dotProduct, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal, cons_val_zero, cons_val_one,
      Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  have hW_norm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖W.toEuclideanLin v‖ ≤ 5 * ‖v‖ := fun v ↦
    hW_eq ▸ norm_diagonal_fin_two_le (by norm_num) (by norm_num) (by norm_num) le_rfl v
  have hσ0 : ∀ r : Fin 2, 0 ≤ σBar r := fun r ↦ by fin_cases r <;> norm_num [σBar]
  have hσ1 : ∀ r : Fin 2, σBar r < 1 := fun r ↦ by fin_cases r <;> norm_num [σBar]
  have hAK : ∀ (r : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      ‖(closedLoopMatrix witnessDynamics (witnessDisturbance r) K).toEuclideanLin v‖ ≤
        σBar r * ‖v‖ := fun r v ↦ by
    rw [show K = 1 from rfl, (closedLoop_and_residual_witnessDynamics (witnessDisturbance r) v 0).1]
    fin_cases r <;> refine norm_diagonal_fin_two_le ?_ ?_ ?_ ?_ v <;>
      norm_num [σBar, witnessDisturbance]
  have hres_global : ∀ (r : Fin 2) (z : EuclideanSpace ℝ (Fin 2)),
      ‖nonlinearResidual witnessDynamics z (terminalFeedbackLaw K z) (witnessDisturbance r)‖ ≤
        (1 / 4 : ℝ) * (‖z‖ : ℝ) ^ (2 : ℝ) := fun r z ↦ by
    rw [Real.rpow_two]; have hsq : ‖nonlinearResidual witnessDynamics z (terminalFeedbackLaw K z)
        (witnessDisturbance r)‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖z‖ ^ 2) ^ 2 := by
      rw [(closedLoop_and_residual_witnessDynamics (witnessDisturbance r) z
        (terminalFeedbackLaw K z)).2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [EuclideanSpace.single]; nlinarith [sq_nonneg (z 0 * z 1)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hcf_pos : ∀ r : Fin 2, 0 < cf r := fun r ↦ terminalRadius_pos (hσ0 r) (hσ1 r)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_lt_two
  have hcf_le4 : ∀ r : Fin 2, cf r ≤ 4 := fun r ↦ (terminalRadius_le (hσ0 r) (hσ1 r) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) one_lt_two).trans
    (by norm_num [Real.rpow_one]; linarith [hσ0 r])
  have hstab : ∀ r : Fin 2,
      (closedLoopMatrix witnessDynamics (witnessDisturbance r) K).IsSchurStable := fun r ↦
    isSchurStable_of_opNorm_lt_one
      ((ContinuousLinearMap.opNorm_le_bound _ (hσ0 r) (hAK r)).trans_lt (hσ1 r))
  have hXr : ∀ r : Fin 2, Xf r ⊆ X := fun r ↦ Metric.closedBall_subset_closedBall (hcf_le4 r)
  have hXcomm : Metric.closedBall 0 cfCommon ⊆ X :=
    (Metric.closedBall_subset_closedBall (commonTerminalRadius_le cf 0)).trans (hXr 0)
  have hU_sub : ∀ {rad : ℝ}, rad ≤ 4 → ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) rad,
      terminalFeedbackLaw K x ∈ U := fun hrad x hx ↦ by
    have hx4 : ‖x‖ ≤ 4 := (by simpa [Metric.mem_closedBall, dist_zero_right] using hx :
      ‖x‖ ≤ _).trans hrad
    have hfb : terminalFeedbackLaw K x = -x := by ext i; simp [terminalFeedbackLaw_def, K]
    simpa [U, hfb, Metric.mem_closedBall, dist_zero_right] using hx4
  have hinv : ∀ r : Fin 2, IsPositiveInvariantSet
      (fun x ↦ witnessDynamics x (terminalFeedbackLaw K x) (witnessDisturbance r)) X (Xf r) :=
    fun r ↦ isPositiveInvariantSet_terminalBall (hσ0 r) (hσ1 r) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) one_lt_two (hAK r) (fun z _ ↦ hres_global r z) (hXr r)
  have hcfCommon_pos : 0 < cfCommon := commonTerminalRadius_pos hcf_pos
  have hd_ne : witnessDisturbance 0 ≠ witnessDisturbance 1 := fun heq ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    norm_num [witnessDisturbance] at hc
  refine ⟨hd_ne, ?_, ?_, ?_, hasSphericalTerminalRegions_zero_iff.mpr fun r ↦ ⟨hcf_pos r, rfl⟩,
    hasStabilizingLQRTerminalLaw_zero_iff.mpr fun r ↦ ⟨hstab r, fun x hx ↦ (hinv r).mapsTo hx⟩,
    fun r ↦ ⟨hcf_pos r, (hstab r).posDef_steinSeries hW_pd⟩, hcfCommon_pos,
    zero_mem_interior_closedBall_commonTerminalRadius hcfCommon_pos,
    isCompact_closedBall_commonTerminalRadius cf, closedBall_commonTerminalRadius_eq_iInter cf,
    hinv, fun r x hx ↦ by simpa using (quadraticCost_steinSeries_descent_of_mem_terminalBall
      hW_pd.isHermitian.isSymm (hσ0 r) (hσ1 r) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) one_lt_two (hAK r) hW_lo hW_norm (fun z _ ↦ hres_global r z) hx).2, ?_,
    isRobustControlInvariantSet_commonTerminalBall hσ0 hσ1 (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ one_lt_two) hAK (fun r z _ ↦ hres_global r z) hXcomm
      (hU_sub ((commonTerminalRadius_le cf 0).trans (hcf_le4 0)))⟩
  · rw [(linearizedMatrices_witnessDynamics (witnessDisturbance 0)).1]
    exact not_isSchurStable_of_pow00 (by norm_num : (1 : ℝ) ≤ 6 / 5)
      fun k ↦ by simp [witnessDisturbance, diagonal_pow]
  · intro hzero
    rw [(closedLoop_and_residual_witnessDynamics (witnessDisturbance 0) e₀
      (terminalFeedbackLaw K e₀)).2] at hzero
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp [e₀, EuclideanSpace.single] at hc0
  · intro r
    let A := (diagonal ![6 / 5 + (witnessDisturbance r) 0,
      5 / 4 + (witnessDisturbance r) 1]).toEuclideanLin.toContinuousLinearMap
    have hcont : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        witnessDynamics p.1 p.2 (witnessDisturbance r)) := by
      change ContDiff ℝ 2 fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ A p.1 +
        p.2 + ((1 / 4 : ℝ) * (EuclideanSpace.proj 0 p.1) ^ 2) • EuclideanSpace.single 0 1 +
          ((1 / 4 : ℝ) * (EuclideanSpace.proj 1 p.1) ^ 2) • EuclideanSpace.single 1 1; fun_prop
    obtain ⟨M, hM, q, hq, -, hbound⟩ := exists_nonlinearResidual_rpow_bound K hcont
      (witnessDynamics_zero (witnessDisturbance r)) Metric.isBounded_closedBall
    exact ⟨M, hM, q, hq, hbound⟩
  · have hω_nn : ∀ r : Fin 2, 0 ≤ ω r := fun r ↦ by fin_cases r <;> norm_num [ω]
    have hω_sum : ∑ r : Fin 2, ω r = 1 := by simp [ω, Fin.sum_univ_two]; norm_num
    have hsum_pd := (posDef_sum_smul_steinSeries hstab hW_pd hω_nn (by linarith)).1
    refine ⟨hsum_pd, weightedTerminalCost_sandwich hsum_pd, fun x hx ↦ ?_⟩
    have hw := weightedTerminalCost_scenario_descent hW_pd.isHermitian.isSymm hω_nn hσ0 hσ1
      (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ one_lt_two) hAK
      hW_lo hW_norm (fun r z _ ↦ hres_global r z) hx
    rw [hω_sum] at hw; simpa using hw

end FinTwoWitness

end Papers.arxiv_2305_19448
