module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiwei Liu and Tianping Chen, "Consensus Problems in Networks of Agents under Nonlinear Protocols
with Directed Interaction Topology", arXiv:0804.3628v1 (2008-04-22),
https://arxiv.org/abs/0804.3628. Original paper copyright (c) 2008 Xiwei Liu and Tianping Chen,
licensed under Creative Commons Attribution 3.0 Unported (CC BY 3.0)
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_0804_3628.NonlinearConsensus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Numerical Examples for Nonlinear Consensus on Directed Graphs

Formalization of Section IV (`Numerical examples`) of Liu and Chen (`arXiv:0804.3628v1`), verifying
all structural properties of the 3-agent strongly connected digraph and both numerical simulation
examples:

1. **Three-agent strongly connected digraph**: `exampleAdjMatrix`, `exampleLaplacian`,
   `exampleAdjMatrix_outLaplacian`, nonnegativity, zero diagonal, strong connectivity, stationary
   left zero weights `(1/4, 1/4, 1/2)`, and explicit left-kernel verification
   `exampleAdjMatrix_vecMul_laplacian`.
2. **Example 1 (`h(x) = α * x + sin x`, initial state `(1, 2, 3)`, decision `9 / 4`)**:
   - Case 1 (`α = 2`): derivative lower bound `1 ≤ 2 + cos x`, global secant lower bound `≥ 1`,
     strict monotonicity, existence, global `HasDerivAt` differentiability on `[0, ∞)`, exponential
     and asymptotic consensus at `9 / 4`, and uniqueness among all `HasDerivWithinAt` forward
     solutions (`exampleOne_alphaTwo_consensus`).
   - Case 2 (`α = 1 / 2`): failure of monotonicity (`exampleOne_alphaHalf_not_monotone`,
     `exampleOne_alphaHalf_not_strictMono`), negative slopes at `π` and at the consensus decision
     `9 / 4`, existence of a non-consensus equilibrium with `weightedDecision = 9 / 4` via the
     intermediate value theorem (`exampleOne_alphaHalf_nonConsensus_equilibrium`), and the resulting
     non-convergent constant trajectory (`exampleOne_alphaHalf_nonConsensus_trajectory`).
3. **Example 2 (piecewise nonlinear protocol `h⋆` vs linear protocol `h(x) = x / 2`, initial state
   `(-0.4, 4, 0.8)`, decision `13 / 10`)**:
   - Algebraic oddness, continuity, strict monotonicity of `h⋆ - h`, strict monotonicity of `h⋆`,
     global strict chord lower bound `> 1 / 2`, and piecewise derivatives with `> 1 / 2` bounds off
     `{-1, 0, 1}`.
   - Global exponential consensus at `13 / 10` for `h⋆` (`exampleTwoNonlinear_consensus`),
     existence, uniqueness, and exponential consensus at `13 / 10` for `h`
     (`exampleTwoLinear_consensus`), and strict Lyapunov dissipation dominance
     `exampleTwo_dissipation_strict_lt` at every non-consensus state (and at the initial state
     `exampleTwo_dissipation_strict_lt_init`).

## Main declarations (`namespace Papers.«arxiv-0804.3628»`)

- `exampleAdjMatrix`, `exampleAdjMatrix_def`, `exampleLaplacian`, `exampleLaplacian_def`,
  `exampleAdjMatrix_outLaplacian`, `exampleAdjMatrix_isNonneg`, `exampleAdjMatrix_diag_zero`,
  `exampleAdjMatrix_isStronglyConnected`, `exampleAdjMatrix_stationaryWeights`,
  `exampleAdjMatrix_vecMul_laplacian`, `exampleLaplacian_vecMul_stationary`
- `exampleOneProtocol`, `exampleOneProtocol_def`, `exampleOneProtocol_apply`,
  `continuous_exampleOneProtocol`, `hasDerivAt_exampleOneProtocol`, `contDiff_exampleOneProtocol`,
  `exampleOneInit`, `exampleOneInit_def`, `exampleOne_weightedDecision`
- `exampleOne_alphaTwo_deriv_ge_one`, `exampleOne_alphaTwo_chord_lb`,
  `strictMono_exampleOne_alphaTwo`, `exampleOne_alphaTwo_consensus`
- `exampleOne_alphaHalf_not_monotone`, `exampleOne_alphaHalf_not_strictMono`,
  `exampleOne_alphaHalf_deriv_at_pi_neg`, `exampleOne_alphaHalf_deriv_at_decision_neg`,
  `exampleOne_alphaHalf_nonConsensus_equilibrium`, `exampleOne_alphaHalf_nonConsensus_trajectory`
- `exampleTwoNonlinear`, `exampleTwoNonlinear_def`, `exampleTwoNonlinear_of_one_lt`,
  `exampleTwoNonlinear_of_pos_of_le_one`, `exampleTwoNonlinear_of_neg_one_lt_of_nonpos`,
  `exampleTwoNonlinear_of_le_neg_one`, `exampleTwoLinear`, `exampleTwoLinear_def`,
  `exampleTwoLinear_apply`, `exampleTwoInit`, `exampleTwoInit_def`, `exampleTwo_weightedDecision`
- `exampleTwoNonlinear_neg`, `exampleTwoNonlinear_zero`, `continuous_exampleTwoNonlinear`,
  `strictMono_exampleTwoNonlinear_sub_linear`, `strictMono_exampleTwoNonlinear`,
  `exampleTwoNonlinear_chord_gt`, `exampleTwoNonlinear_chord_lb`,
  `hasDerivAt_exampleTwoNonlinear_of_gt_one`, `hasDerivAt_exampleTwoNonlinear_of_Ioo_zero_one`,
  `hasDerivAt_exampleTwoNonlinear_of_Ioo_neg_one_zero`,
  `hasDerivAt_exampleTwoNonlinear_of_lt_neg_one`
- `exampleTwoNonlinear_consensus`, `exampleTwoLinear_consensus`,
  `exampleTwo_dissipation_strict_lt`, `exampleTwo_dissipation_strict_lt_init`

## Source correspondence

- `chent.tex` (`arXiv:0804.3628v1`, Section IV):
  - Three-agent digraph, Eq. (13) (`chent.tex:352-366`): `exampleAdjMatrix`, `exampleLaplacian`,
    `exampleAdjMatrix_outLaplacian`, `exampleAdjMatrix_isStronglyConnected`,
    `exampleAdjMatrix_stationaryWeights`, `exampleAdjMatrix_vecMul_laplacian`.
  - Example 1 (`chent.tex:368-386`): `exampleOneProtocol`, `exampleOneInit`,
    `exampleOne_weightedDecision`, `exampleOne_alphaTwo_deriv_ge_one`,
    `exampleOne_alphaTwo_chord_lb`, `exampleOne_alphaTwo_consensus`,
    `exampleOne_alphaHalf_not_monotone`, `exampleOne_alphaHalf_nonConsensus_equilibrium`,
    `exampleOne_alphaHalf_nonConsensus_trajectory`.
  - Example 2, Eqs. (14) and (15) (`chent.tex:388-422`): `exampleTwoNonlinear`, `exampleTwoLinear`,
    `exampleTwoInit`, `exampleTwo_weightedDecision`, `continuous_exampleTwoNonlinear`,
    `strictMono_exampleTwoNonlinear_sub_linear`, `exampleTwoNonlinear_chord_lb`,
    `hasDerivAt_exampleTwoNonlinear_of_gt_one`, `hasDerivAt_exampleTwoNonlinear_of_Ioo_zero_one`,
    `hasDerivAt_exampleTwoNonlinear_of_Ioo_neg_one_zero`,
    `hasDerivAt_exampleTwoNonlinear_of_lt_neg_one`, `exampleTwoNonlinear_consensus`,
    `exampleTwoLinear_consensus`, `exampleTwo_dissipation_strict_lt`,
    `exampleTwo_dissipation_strict_lt_init`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_0804_3628

/-! ### 1. Three-agent strongly connected digraph (Eq. (13)) -/

section ExampleGraph

/-- Adjacency weight matrix of the 3-agent strongly connected directed graph
`![![0, 1, 1], ![0, 0, 1], ![1, 0, 0]]`. -/
noncomputable def exampleAdjMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 1], ![0, 0, 1], ![1, 0, 0]]

/-- Definitional expansion of `exampleAdjMatrix`. -/
lemma exampleAdjMatrix_def :
    exampleAdjMatrix = Matrix.of ![![0, 1, 1], ![0, 0, 1], ![1, 0, 0]] := by rfl

/-- Explicit out-Laplacian matrix `![![2, -1, -1], ![0, 1, -1], ![-1, 0, 1]]` of the 3-agent
strongly connected directed graph. -/
noncomputable def exampleLaplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, -1, -1], ![0, 1, -1], ![-1, 0, 1]]

/-- Definitional expansion of `exampleLaplacian`. -/
lemma exampleLaplacian_def :
    exampleLaplacian = Matrix.of ![![2, -1, -1], ![0, 1, -1], ![-1, 0, 1]] := by rfl

/-- The out-Laplacian of `exampleAdjMatrix` coincides with `exampleLaplacian`. -/
theorem exampleAdjMatrix_outLaplacian : exampleAdjMatrix.outLaplacian = exampleLaplacian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleAdjMatrix_def, exampleLaplacian_def, Matrix.outWeight_def, Fin.sum_univ_three]
  norm_num

/-- `exampleAdjMatrix` is a nonnegative weight matrix. -/
theorem exampleAdjMatrix_isNonneg : exampleAdjMatrix.IsNonnegWeightMatrix := by
  exact witness_sectionFour_threeByThree.1

/-- `exampleAdjMatrix` has zero diagonal (no self-loops). -/
theorem exampleAdjMatrix_diag_zero : ∀ i, exampleAdjMatrix i i = 0 := by
  intro i
  fin_cases i <;> simp [exampleAdjMatrix_def]

/-- `exampleAdjMatrix` is strongly connected. -/
theorem exampleAdjMatrix_isStronglyConnected : exampleAdjMatrix.IsStronglyConnected := by
  exact witness_sectionFour_threeByThree.2.1

/-- The normalized positive left zero eigenvector of `exampleAdjMatrix.outLaplacian` is
`(1/4, 1/4, 1/2)`. -/
theorem exampleAdjMatrix_stationaryWeights :
    stationaryWeights exampleAdjMatrix = ![((1 : ℝ) / 4), 1 / 4, 1 / 2] := by
  exact witness_sectionFour_threeByThree.2.2.2.2

/-- Left multiplication of `exampleLaplacian` by `stationaryWeights exampleAdjMatrix` vanishes. -/
theorem exampleAdjMatrix_vecMul_laplacian :
    stationaryWeights exampleAdjMatrix ᵥ* exampleLaplacian = 0 := by
  rw [← exampleAdjMatrix_outLaplacian]
  exact stationaryWeights_vecMul_outLaplacian
    exampleAdjMatrix_isNonneg exampleAdjMatrix_isStronglyConnected

/-- Explicit left-kernel verification `![1/4, 1/4, 1/2] ᵥ* exampleLaplacian = 0`. -/
theorem exampleLaplacian_vecMul_stationary :
    ![((1 : ℝ) / 4), 1 / 4, 1 / 2] ᵥ* exampleLaplacian = 0 := by
  rw [← exampleAdjMatrix_stationaryWeights]
  exact exampleAdjMatrix_vecMul_laplacian

end ExampleGraph

/-! ### 2. Example 1: `h(x) = α * x + sin x` -/

section ExampleOne

/-- Trigonometric-linear consensus protocol `h(x) = α * x + sin x`. -/
noncomputable def exampleOneProtocol (α x : ℝ) : ℝ := α * x + Real.sin x

/-- Definitional expansion of `exampleOneProtocol`. -/
lemma exampleOneProtocol_def (α x : ℝ) :
    exampleOneProtocol α x = α * x + Real.sin x := by rfl

@[simp, grind =]
theorem exampleOneProtocol_apply (α x : ℝ) :
    exampleOneProtocol α x = α * x + Real.sin x := by rfl

/-- `exampleOneProtocol α` is continuous on `ℝ` for every parameter `α`. -/
theorem continuous_exampleOneProtocol (α : ℝ) : Continuous (exampleOneProtocol α) := by
  exact (continuous_const.mul continuous_id).add Real.continuous_sin

/-- `exampleOneProtocol α` is differentiable everywhere with derivative `α + cos x`. -/
theorem hasDerivAt_exampleOneProtocol (α x : ℝ) :
    HasDerivAt (exampleOneProtocol α) (α + Real.cos x) x := by
  change HasDerivAt (fun t : ℝ ↦ α * t + Real.sin t) (α + Real.cos x) x
  simpa using ((hasDerivAt_id x).const_mul α).fun_add (Real.hasDerivAt_sin x)

/-- `exampleOneProtocol α` is smooth (`C^∞`) on `ℝ` for every parameter `α`. -/
theorem contDiff_exampleOneProtocol (α : ℝ) : ContDiff ℝ ⊤ (exampleOneProtocol α) := by
  exact (contDiff_const.mul contDiff_id).add Real.contDiff_sin

/-- Initial state vector `(1, 2, 3)` for the `exampleOneProtocol` simulation. -/
noncomputable def exampleOneInit : Fin 3 → ℝ := ![1, 2, 3]

/-- Definitional expansion of `exampleOneInit`. -/
lemma exampleOneInit_def : exampleOneInit = ![1, 2, 3] := by rfl

/-- The collective weighted decision for `exampleOneInit` equals `9 / 4`. -/
theorem exampleOne_weightedDecision :
    weightedDecision exampleAdjMatrix exampleOneInit = 9 / 4 := by
  rw [weightedDecision_def, exampleAdjMatrix_stationaryWeights, exampleOneInit_def]
  simp [Fin.sum_univ_three]
  norm_num

/-- Derivative lower bound `1 ≤ 2 + cos x` for `exampleOneProtocol 2`. -/
theorem exampleOne_alphaTwo_deriv_ge_one (x : ℝ) : 1 ≤ 2 + Real.cos x := by
  linarith [Real.neg_one_le_cos x]

/-- Global secant lower bound `(h w₁ - h w₂) / (w₁ - w₂) ≥ 1` for `exampleOneProtocol 2`, proved via
the mean value theorem. -/
theorem exampleOne_alphaTwo_chord_lb :
    ∀ w₁ w₂, w₁ ≠ w₂ → 1 ≤ (exampleOneProtocol 2 w₁ - exampleOneProtocol 2 w₂) / (w₁ - w₂) := by
  intro w₁ w₂ hne
  wlog hlt : w₂ < w₁ generalizing w₁ w₂
  · have h1 := this w₂ w₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne)
    have heq :
        (exampleOneProtocol 2 w₂ - exampleOneProtocol 2 w₁) / (w₂ - w₁) =
          (exampleOneProtocol 2 w₁ - exampleOneProtocol 2 w₂) / (w₁ - w₂) := by
      have hsub1 : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
      have hsub2 : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp
      ring
    rwa [heq] at h1
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (exampleOneProtocol 2)
    (fun s ↦ (2 : ℝ) + Real.cos s) hlt (continuous_exampleOneProtocol 2).continuousOn
    (fun s _ ↦ hasDerivAt_exampleOneProtocol 2 s)
  rw [← hc]
  exact exampleOne_alphaTwo_deriv_ge_one c

/-- `exampleOneProtocol 2` is strictly increasing on `ℝ`. -/
theorem strictMono_exampleOne_alphaTwo : StrictMono (exampleOneProtocol 2) := by
  intro w₁ w₂ hlt
  have hpos : 0 < w₂ - w₁ := sub_pos.mpr hlt
  linarith [(le_div_iff₀ hpos).mp (exampleOne_alphaTwo_chord_lb w₂ w₁ hlt.ne')]

/-- Starting from `(1, 2, 3)`, the nonlinear protocol `exampleOneProtocol 2` admits a unique
global forward solution on `[0, ∞)` (differentiable everywhere on `[0, ∞)`), reaching consensus
exponentially (and asymptotically) at `9 / 4`. -/
theorem exampleOne_alphaTwo_consensus :
    ∃ x : ℝ → Fin 3 → ℝ,
      x 0 = exampleOneInit ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt x (-(exampleAdjMatrix.outLaplacian *ᵥ (exampleOneProtocol 2 ∘ x t))) t) ∧
      ReachesConsensusExp x (9 / 4) ∧
      ReachesConsensus x (9 / 4) ∧
      ∀ y : ℝ → Fin 3 → ℝ, y 0 = exampleOneInit →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y
            (-(exampleAdjMatrix.outLaplacian *ᵥ (exampleOneProtocol 2 ∘ y t)))
            (Set.Ici 0) t) →
        Set.EqOn y x (Set.Ici 0) := by
  let h := exampleOneProtocol 2
  let v : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ -(exampleAdjMatrix.outLaplacian *ᵥ (h ∘ y))
  obtain ⟨x₁, hx₁0, hx₁, hexp₁⟩ := exists_globalSolution_and_reachesConsensusExp
    exampleAdjMatrix_isNonneg exampleAdjMatrix_isStronglyConnected zero_lt_one
    exampleOne_alphaTwo_chord_lb (continuous_exampleOneProtocol 2) exampleOneInit
  let x : ℝ → Fin 3 → ℝ := fun t ↦ if t < 0 then exampleOneInit + t • v exampleOneInit else x₁ t
  have hx_eq_Ici : Set.EqOn x x₁ (Set.Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    simp [x, not_lt.mpr ht]
  have hx0 : x 0 = exampleOneInit := (hx_eq_Ici le_rfl).trans hx₁0
  have hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x (v (x t)) t := by
    intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht_pos
    · have hleft : HasDerivWithinAt x (v exampleOneInit) (Set.Iic 0) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ exampleOneInit + s • v exampleOneInit)
            (v exampleOneInit) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v exampleOneInit)).const_add
            exampleOneInit
        refine hlin.hasDerivWithinAt.congr (fun s (hs : s ≤ 0) ↦ ?_) (by simp [hx0])
        rcases hs.lt_or_eq with hlt | rfl
        · simp [x, hlt]
        · simp [hx0]
      have hright : HasDerivWithinAt x (v exampleOneInit) (Set.Ici 0) 0 := by
        have hr := (hx₁ 0 le_rfl).1
        rw [hx₁0] at hr
        exact hr.congr hx_eq_Ici (hx_eq_Ici le_rfl)
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ, ← hx0] at hunion
    · have hev : x =ᶠ[𝓝 t] x₁ :=
        mem_of_superset (Ioi_mem_nhds ht_pos) fun s (hs : 0 < s) ↦ hx_eq_Ici hs.le
      rw [hx_eq_Ici ht_pos.le]
      exact ((hx₁ t ht_pos.le).2 ht_pos).congr_of_eventuallyEq hev
  have hexp : ReachesConsensusExp x (9 / 4) := by
    rw [exampleOne_weightedDecision] at hexp₁
    obtain ⟨C, hC, r, hr, hb⟩ := hexp₁
    exact ⟨C, hC, r, hr, fun t ht i ↦ by rw [hx_eq_Ici ht]; exact hb t ht i⟩
  have hv_c1 : ContDiffOn ℝ 1 v Set.univ := by
    have hv_diff : ContDiff ℝ 1 v := by
      refine contDiff_pi.mpr fun i ↦ ?_
      have hcoord : (fun y : Fin 3 → ℝ ↦ v y i) =
          fun y ↦ -∑ j : Fin 3, exampleAdjMatrix.outLaplacian i j * h (y j) := by
        ext y
        simp [v, Matrix.mulVec, dotProduct]
      rw [hcoord]
      refine ContDiff.neg (ContDiff.sum fun j _ ↦ ?_)
      have hproj : ContDiff ℝ 1 (fun y : Fin 3 → ℝ ↦ y j) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff
      exact contDiff_const.mul (((contDiff_exampleOneProtocol 2).of_le le_top).comp hproj)
    exact hv_diff.contDiffOn
  refine ⟨x, hx0, hx_deriv, hexp, hexp.reachesConsensus, fun y hy0 hy ↦ ?_⟩
  exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv_c1
    (fun t ht ↦ ⟨Set.mem_univ _, hy t ht⟩)
    (fun t ht ↦ ⟨Set.mem_univ _, (hx_deriv t ht).hasDerivWithinAt⟩)
    (hy0.trans hx0.symm)

/-- For `α = 1 / 2`, `exampleOneProtocol (1 / 2)` is not monotone on `ℝ`
(`h(3π / 2) < h(π / 2)`). -/
theorem exampleOne_alphaHalf_not_monotone : ¬ Monotone (exampleOneProtocol (1 / 2)) := by
  intro hmono
  have hlt : Real.pi / 2 < 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have hle := hmono hlt.le
  simp only [exampleOneProtocol_apply] at hle
  have h1 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have h2 : Real.sin (3 * Real.pi / 2) = -1 := by
    have heq : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [heq, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [h1, h2] at hle
  linarith [Real.pi_lt_four]

/-- For `α = 1 / 2`, `exampleOneProtocol (1 / 2)` is not strictly monotone on `ℝ`. -/
theorem exampleOne_alphaHalf_not_strictMono : ¬ StrictMono (exampleOneProtocol (1 / 2)) :=
  fun hsm ↦ exampleOne_alphaHalf_not_monotone hsm.monotone

/-- At `x = π`, `exampleOneProtocol (1 / 2)` has negative derivative `-1 / 2`. -/
theorem exampleOne_alphaHalf_deriv_at_pi_neg :
    HasDerivAt (exampleOneProtocol (1 / 2)) (-1 / 2) Real.pi ∧ (-1 / 2 : ℝ) < 0 := by
  refine ⟨(hasDerivAt_exampleOneProtocol (1 / 2) Real.pi).congr_deriv ?_, by norm_num⟩
  rw [Real.cos_pi]
  norm_num

/-- At the consensus decision `9 / 4`, `exampleOneProtocol (1 / 2)` has strictly negative
derivative `1 / 2 + Real.cos (9 / 4) < 0`. -/
theorem exampleOne_alphaHalf_deriv_at_decision_neg :
    HasDerivAt (exampleOneProtocol (1 / 2)) (1 / 2 + Real.cos (9 / 4)) (9 / 4) ∧
      1 / 2 + Real.cos (9 / 4) < 0 := by
  refine ⟨hasDerivAt_exampleOneProtocol (1 / 2) (9 / 4), ?_⟩
  have hlo : 2 * Real.pi / 3 < 9 / 4 := by linarith [Real.pi_lt_d4]
  have hhi : (9 : ℝ) / 4 < Real.pi := by linarith [Real.pi_gt_three]
  have hmem1 : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hmem2 : (9 : ℝ) / 4 ∈ Set.Icc 0 Real.pi := ⟨by norm_num, hhi.le⟩
  have hcos_lt : Real.cos (9 / 4) < Real.cos (2 * Real.pi / 3) :=
    Real.strictAntiOn_cos hmem1 hmem2 hlo
  have hcos_val : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have heq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
  linarith

/-- For `exampleOneProtocol (1 / 2)`, there exists a non-consensus equilibrium state
`x_eq = ![9 - 3 * b, b, b]` with `b ∈ [1, π / 2]` having the same collective weighted decision
`9 / 4` as `exampleOneInit`. -/
theorem exampleOne_alphaHalf_nonConsensus_equilibrium :
    ∃ b ∈ Set.Icc (1 : ℝ) (Real.pi / 2),
      let x_eq : Fin 3 → ℝ := ![9 - 3 * b, b, b]
      weightedDecision exampleAdjMatrix x_eq = 9 / 4 ∧
      x_eq ∉ agreementSet (Fin 3) ∧
      -(exampleAdjMatrix.outLaplacian *ᵥ (exampleOneProtocol (1 / 2) ∘ x_eq)) = 0 := by
  let f : ℝ → ℝ := fun b ↦ exampleOneProtocol (1 / 2) (9 - 3 * b) - exampleOneProtocol (1 / 2) b
  have hle_end : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hf_cont : ContinuousOn f (Set.Icc 1 (Real.pi / 2)) := by
    have hcomp : Continuous (fun b : ℝ ↦ exampleOneProtocol (1 / 2) (9 - 3 * b)) :=
      (continuous_exampleOneProtocol (1 / 2)).comp
        (continuous_const.sub (continuous_const.mul continuous_id))
    exact (hcomp.sub (continuous_exampleOneProtocol (1 / 2))).continuousOn
  have hf_one : 0 ≤ f 1 := by
    have hval : f 1 = 5 / 2 + Real.sin 6 - Real.sin 1 := by
      simp only [f, exampleOneProtocol_apply]
      rw [show (9 : ℝ) - 3 * 1 = 6 by norm_num]
      ring
    linarith [Real.neg_one_le_sin 6, Real.sin_le_one 1]
  have hf_pi2 : f (Real.pi / 2) ≤ 0 := by
    let θ : ℝ := 9 - 5 * Real.pi / 2
    have hθ_lo : Real.pi / 6 < θ := by
      dsimp [θ]
      linarith [Real.pi_lt_d2]
    have hθ_hi : θ < Real.pi / 2 := by
      dsimp [θ]
      linarith [Real.pi_gt_three]
    have hmem1 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmem2 : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hθ_hi.le⟩
    have hsin_lt : (1 : ℝ) / 2 < Real.sin θ := by
      simpa only [Real.sin_pi_div_six] using Real.strictMonoOn_sin hmem1 hmem2 hθ_lo
    have hsin_eq : Real.sin (9 - 3 * (Real.pi / 2)) = -Real.sin θ := by
      have heq : 9 - 3 * (Real.pi / 2) = θ + Real.pi := by
        dsimp [θ]
        ring
      rw [heq, Real.sin_add_pi]
    have hval : f (Real.pi / 2) = 7 / 2 - Real.pi + Real.sin (9 - 3 * (Real.pi / 2)) := by
      simp only [f, exampleOneProtocol_apply, Real.sin_pi_div_two]
      ring
    linarith [Real.pi_gt_three]
  obtain ⟨b, hb_mem, hb_root⟩ := intermediate_value_Icc' hle_end hf_cont ⟨hf_pi2, hf_one⟩
  refine ⟨b, hb_mem, ?_⟩
  intro x_eq
  have heq_proto : exampleOneProtocol (1 / 2) (9 - 3 * b) = exampleOneProtocol (1 / 2) b :=
    sub_eq_zero.mp hb_root
  refine ⟨?_, ?_, ?_⟩
  · rw [weightedDecision_def, exampleAdjMatrix_stationaryWeights]
    simp [x_eq, Fin.sum_univ_three]
    ring
  · intro hag
    have h01 : x_eq 0 = x_eq 1 := hag 0 1
    simp only [x_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    linarith [hb_mem.2, Real.pi_lt_d2]
  · have hconst : exampleOneProtocol (1 / 2) ∘ x_eq = fun _ ↦ exampleOneProtocol (1 / 2) b := by
      ext i
      fin_cases i
      · simpa [x_eq] using heq_proto
      · simp [x_eq]
      · simp [x_eq]
    rw [hconst, Matrix.outLaplacian_mulVec_const, neg_zero]

/-- Under `exampleOneProtocol (1 / 2)`, there exists an initial state `x₀` with
`weightedDecision exampleAdjMatrix x₀ = 9 / 4` and `x₀ ∉ agreementSet (Fin 3)` whose global
solution trajectory `x` fails to reach consensus for any limit `β`. -/
theorem exampleOne_alphaHalf_nonConsensus_trajectory :
    ∃ x₀ : Fin 3 → ℝ, ∃ x : ℝ → Fin 3 → ℝ,
      weightedDecision exampleAdjMatrix x₀ = 9 / 4 ∧
      x₀ ∉ agreementSet (Fin 3) ∧
      x 0 = x₀ ∧
      (∀ t : ℝ,
        HasDerivAt x (-(exampleAdjMatrix.outLaplacian *ᵥ (exampleOneProtocol (1 / 2) ∘ x t))) t) ∧
      ¬ ∃ β, ReachesConsensus x β := by
  obtain ⟨b, _, hdec, hnot_ag, heq0⟩ := exampleOne_alphaHalf_nonConsensus_equilibrium
  let x₀ : Fin 3 → ℝ := ![9 - 3 * b, b, b]
  refine ⟨x₀, fun _ ↦ x₀, hdec, hnot_ag, rfl, fun t ↦ ?_, ?_⟩
  · exact (hasDerivAt_const t x₀).congr_deriv heq0.symm
  · rintro ⟨β, hcons⟩
    apply hnot_ag
    intro i j
    have hi : x₀ i = β := tendsto_const_nhds_iff.mp (hcons.tendsto i)
    have hj : x₀ j = β := tendsto_const_nhds_iff.mp (hcons.tendsto j)
    exact hi.trans hj.symm

end ExampleOne

/-! ### 3. Example 2: Piecewise nonlinear protocol `h⋆` vs linear protocol `h(x) = x / 2` -/

section ExampleTwo

/-- Piecewise odd nonlinear consensus protocol equal to `x ^ 2` for `x > 1`, `Real.sqrt x` for
`0 < x ≤ 1`, `-Real.sqrt (-x)` for `-1 < x ≤ 0`, and `-x ^ 2` for `x ≤ -1`. -/
noncomputable def exampleTwoNonlinear (x : ℝ) : ℝ :=
  if 1 < x then x ^ 2
  else if 0 < x then Real.sqrt x
  else if -1 < x then -Real.sqrt (-x)
  else -(x ^ 2)

/-- Definitional expansion of `exampleTwoNonlinear`. -/
lemma exampleTwoNonlinear_def (x : ℝ) :
    exampleTwoNonlinear x =
      if 1 < x then x ^ 2
      else if 0 < x then Real.sqrt x
      else if -1 < x then -Real.sqrt (-x)
      else -(x ^ 2) := by rfl

/-- Branch formula for `exampleTwoNonlinear` on `(1, ∞)`. -/
theorem exampleTwoNonlinear_of_one_lt {x : ℝ} (hx : 1 < x) :
    exampleTwoNonlinear x = x ^ 2 := by
  simp [exampleTwoNonlinear_def, hx]

/-- Branch formula for `exampleTwoNonlinear` on `(0, 1]`. -/
theorem exampleTwoNonlinear_of_pos_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    exampleTwoNonlinear x = Real.sqrt x := by
  simp [exampleTwoNonlinear_def, not_lt.mpr hx1, hx0]

/-- Branch formula for `exampleTwoNonlinear` on `(-1, 0]`. -/
theorem exampleTwoNonlinear_of_neg_one_lt_of_nonpos {x : ℝ} (hx1 : -1 < x) (hx0 : x ≤ 0) :
    exampleTwoNonlinear x = -Real.sqrt (-x) := by
  have hx_n1 : ¬ 1 < x := not_lt.mpr (hx0.trans zero_le_one)
  simp [exampleTwoNonlinear_def, hx_n1, not_lt.mpr hx0, hx1]

/-- Branch formula for `exampleTwoNonlinear` on `(-∞, -1]`. -/
theorem exampleTwoNonlinear_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    exampleTwoNonlinear x = -(x ^ 2) := by
  have hx0 : ¬ 0 < x := not_lt.mpr (hx.trans (by norm_num))
  have hx1 : ¬ 1 < x := not_lt.mpr (hx.trans (by norm_num))
  simp [exampleTwoNonlinear_def, hx1, hx0, not_lt.mpr hx]

/-- Linear comparison consensus protocol `h(x) = x / 2`. -/
noncomputable def exampleTwoLinear (x : ℝ) : ℝ := x / 2

/-- Definitional expansion of `exampleTwoLinear`. -/
lemma exampleTwoLinear_def (x : ℝ) : exampleTwoLinear x = x / 2 := by rfl

@[simp, grind =]
theorem exampleTwoLinear_apply (x : ℝ) : exampleTwoLinear x = x / 2 := by rfl

/-- Initial state vector `(-0.4, 4, 0.8)` for comparing `exampleTwoNonlinear` and
`exampleTwoLinear`. -/
noncomputable def exampleTwoInit : Fin 3 → ℝ := ![(-0.4 : ℝ), 4, 0.8]

/-- Definitional expansion of `exampleTwoInit`. -/
lemma exampleTwoInit_def : exampleTwoInit = ![(-0.4 : ℝ), 4, 0.8] := by rfl

/-- The collective weighted decision for `exampleTwoInit` equals `13 / 10`. -/
theorem exampleTwo_weightedDecision :
    weightedDecision exampleAdjMatrix exampleTwoInit = 13 / 10 := by
  rw [weightedDecision_def, exampleAdjMatrix_stationaryWeights, exampleTwoInit_def]
  simp [Fin.sum_univ_three]
  norm_num

/-- `exampleTwoNonlinear` vanishes at `0`. -/
@[simp]
theorem exampleTwoNonlinear_zero : exampleTwoNonlinear 0 = 0 := by
  simp [exampleTwoNonlinear_of_neg_one_lt_of_nonpos]

private lemma exampleTwoNonlinear_neg_of_pos {x : ℝ} (hx : 0 < x) :
    exampleTwoNonlinear (-x) = -exampleTwoNonlinear x := by
  rcases lt_trichotomy x 1 with hx_lt | rfl | hx_gt
  · rw [exampleTwoNonlinear_of_pos_of_le_one hx hx_lt.le,
      exampleTwoNonlinear_of_neg_one_lt_of_nonpos (by linarith) (by linarith), neg_neg]
  · rw [exampleTwoNonlinear_of_le_neg_one le_rfl, exampleTwoNonlinear_of_pos_of_le_one hx le_rfl]
    norm_num
  · rw [exampleTwoNonlinear_of_one_lt hx_gt, exampleTwoNonlinear_of_le_neg_one (by linarith)]
    ring

/-- `exampleTwoNonlinear` is an odd function on `ℝ`. -/
theorem exampleTwoNonlinear_neg (x : ℝ) : exampleTwoNonlinear (-x) = -exampleTwoNonlinear x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := exampleTwoNonlinear_neg_of_pos (neg_pos.mpr hx)
    rw [neg_neg] at h
    linarith
  · simp
  · exact exampleTwoNonlinear_neg_of_pos hx

/-- `exampleTwoNonlinear` is continuous everywhere on `ℝ`. -/
theorem continuous_exampleTwoNonlinear : Continuous exampleTwoNonlinear := by
  let gPos : ℝ → ℝ := fun x ↦ if x ≤ 1 then Real.sqrt x else x ^ 2
  have hgPos_cont : Continuous gPos :=
    Real.continuous_sqrt.if_le (continuous_id.pow 2) continuous_id continuous_const fun x hx ↦ by
      simp [hx]
  have hpiece : exampleTwoNonlinear = fun x ↦ if 0 ≤ x then gPos x else -gPos (-x) := by
    ext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hx_n0 : ¬ 0 ≤ x := not_le.mpr hx
      simp only [hx_n0, ↓reduceIte]
      have hpos : 0 < -x := neg_pos.mpr hx
      have h_eq : exampleTwoNonlinear (-x) = gPos (-x) := by
        dsimp [gPos]
        split_ifs with hle
        · exact exampleTwoNonlinear_of_pos_of_le_one hpos hle
        · exact exampleTwoNonlinear_of_one_lt (not_le.mp hle)
      rw [← h_eq, exampleTwoNonlinear_neg, neg_neg]
    · simp [gPos]
    · simp only [hx.le, ↓reduceIte, gPos]
      split_ifs with hle
      · exact exampleTwoNonlinear_of_pos_of_le_one hx hle
      · exact exampleTwoNonlinear_of_one_lt (not_le.mp hle)
  rw [hpiece]
  exact hgPos_cont.if_le (hgPos_cont.comp continuous_neg).neg continuous_const continuous_id
    fun x hx ↦ by simp [← hx, gPos]

private lemma exampleTwoNonlinear_eq_sqrt_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    exampleTwoNonlinear x = Real.sqrt x := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · exact exampleTwoNonlinear_of_pos_of_le_one hx_pos hx1

private lemma exampleTwoNonlinear_eq_sq_of_ge_one {x : ℝ} (hx : 1 ≤ x) :
    exampleTwoNonlinear x = x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hx_gt
  · simp [exampleTwoNonlinear_of_pos_of_le_one]
  · exact exampleTwoNonlinear_of_one_lt hx_gt

/-- The difference `exampleTwoNonlinear x - exampleTwoLinear x` is strictly increasing on `ℝ`. -/
theorem strictMono_exampleTwoNonlinear_sub_linear :
    StrictMono (fun x ↦ exampleTwoNonlinear x - exampleTwoLinear x) := by
  let φ : ℝ → ℝ := fun x ↦ exampleTwoNonlinear x - exampleTwoLinear x
  have hφ_neg : ∀ x, φ (-x) = -φ x := fun x ↦ by
    simp only [φ, exampleTwoNonlinear_neg, exampleTwoLinear_apply]
    ring
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_Icc : StrictMonoOn φ (Set.Icc 0 1) := by
    intro x hx y hy hxy
    simp only [φ, exampleTwoLinear_apply]
    rw [exampleTwoNonlinear_eq_sqrt_of_Icc hx.1 hx.2,
      exampleTwoNonlinear_eq_sqrt_of_Icc hy.1 hy.2]
    have hsqrt_lt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.1 hxy
    have hsqrt_le : Real.sqrt y ≤ 1 := by simpa using Real.sqrt_le_sqrt hy.2
    have hdiff_pos : 0 < Real.sqrt y - Real.sqrt x := sub_pos.mpr hsqrt_lt
    have hsum_lt : Real.sqrt y + Real.sqrt x < 2 := by linarith
    have hfact : y - x = (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) := by
      have : Real.sqrt y ^ 2 - Real.sqrt x ^ 2 =
          (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) := by ring
      rwa [Real.sq_sqrt hy.1, Real.sq_sqrt hx.1] at this
    have hmul : (y - x) / 2 < Real.sqrt y - Real.sqrt x := by
      rw [hfact]
      nlinarith
    linarith
  have hφ_Ici_one : StrictMonoOn φ (Set.Ici 1) := by
    intro x hx y hy hxy
    simp only [φ, exampleTwoLinear_apply]
    rw [exampleTwoNonlinear_eq_sq_of_ge_one hx, exampleTwoNonlinear_eq_sq_of_ge_one hy]
    have hsub_pos : 0 < y - x := sub_pos.mpr hxy
    have hsum_gt : (2 : ℝ) < y + x := by linarith [show (1 : ℝ) ≤ x from hx]
    have hfact : y ^ 2 - x ^ 2 = (y + x) * (y - x) := by ring
    nlinarith
  have hφ_Ici : StrictMonoOn φ (Set.Ici 0) := by
    intro x hx y hy hxy
    rcases le_or_gt y 1 with hy1 | hy1
    · exact hφ_Icc ⟨hx, hxy.le.trans hy1⟩ ⟨hy, hy1⟩ hxy
    · rcases le_or_gt 1 x with hx1 | hx1
      · exact hφ_Ici_one hx1 hy1.le hxy
      · exact (hφ_Icc ⟨hx, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1).trans
          (hφ_Ici_one le_rfl hy1.le hy1)
  intro x y hxy
  change φ x < φ y
  rcases le_total 0 x with hx0 | hx0
  · exact hφ_Ici hx0 (hx0.trans hxy.le) hxy
  · rcases le_total y 0 with hy0 | hy0
    · have hlt := hφ_Ici (neg_nonneg.mpr hy0) (neg_nonneg.mpr hx0) (neg_lt_neg hxy)
      rw [hφ_neg y, hφ_neg x] at hlt
      linarith
    · rcases eq_or_lt_of_le hx0 with rfl | hx_neg
      · exact hφ_Ici le_rfl hy0 hxy
      · have h1 : φ x < 0 := by
          have h := hφ_Ici le_rfl (neg_pos.mpr hx_neg).le (neg_pos.mpr hx_neg)
          rw [hφ_zero, hφ_neg x] at h
          linarith
        rcases eq_or_lt_of_le hy0 with rfl | hy_pos
        · rwa [hφ_zero]
        · exact h1.trans (by rw [← hφ_zero]; exact hφ_Ici le_rfl hy_pos.le hy_pos)

/-- `exampleTwoNonlinear` is strictly increasing on `ℝ`. -/
theorem strictMono_exampleTwoNonlinear : StrictMono exampleTwoNonlinear := by
  intro x y hxy
  have h1 := strictMono_exampleTwoNonlinear_sub_linear hxy
  simp only [exampleTwoLinear_apply] at h1
  linarith

/-- Global strict secant lower bound `1 / 2 < (h⋆ w₁ - h⋆ w₂) / (w₁ - w₂)` for
`exampleTwoNonlinear`. -/
theorem exampleTwoNonlinear_chord_gt :
    ∀ w₁ w₂, w₁ ≠ w₂ → 1 / 2 < (exampleTwoNonlinear w₁ - exampleTwoNonlinear w₂) / (w₁ - w₂) := by
  intro w₁ w₂ hne
  wlog hlt : w₂ < w₁ generalizing w₁ w₂
  · have h1 := this w₂ w₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne)
    have heq :
        (exampleTwoNonlinear w₂ - exampleTwoNonlinear w₁) / (w₂ - w₁) =
          (exampleTwoNonlinear w₁ - exampleTwoNonlinear w₂) / (w₁ - w₂) := by
      have hsub1 : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
      have hsub2 : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp
      ring
    rwa [heq] at h1
  have h1 := strictMono_exampleTwoNonlinear_sub_linear hlt
  simp only [exampleTwoLinear_apply] at h1
  have hpos : 0 < w₁ - w₂ := sub_pos.mpr hlt
  rw [lt_div_iff₀ hpos]
  linarith

/-- Global nonstrict secant lower bound `1 / 2 ≤ (h⋆ w₁ - h⋆ w₂) / (w₁ - w₂)` for
`exampleTwoNonlinear`. -/
theorem exampleTwoNonlinear_chord_lb :
    ∀ w₁ w₂, w₁ ≠ w₂ → 1 / 2 ≤ (exampleTwoNonlinear w₁ - exampleTwoNonlinear w₂) / (w₁ - w₂) :=
  fun w₁ w₂ hne ↦ (exampleTwoNonlinear_chord_gt w₁ w₂ hne).le

/-- Derivative of `exampleTwoNonlinear` on `(1, ∞)` and strict lower bound `1 / 2 < 2 * x`. -/
theorem hasDerivAt_exampleTwoNonlinear_of_gt_one {x : ℝ} (hx : 1 < x) :
    HasDerivAt exampleTwoNonlinear (2 * x) x ∧ 1 / 2 < 2 * x := by
  have hev : exampleTwoNonlinear =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ 2 :=
    mem_of_superset (Ioi_mem_nhds hx) fun _ ht ↦ exampleTwoNonlinear_of_one_lt ht
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id x).fun_pow 2
  exact ⟨hd.congr_of_eventuallyEq hev, by linarith⟩

/-- Derivative of `exampleTwoNonlinear` on `(0, 1)` and strict lower bound
`1 / 2 < 1 / (2 * Real.sqrt x)`. -/
theorem hasDerivAt_exampleTwoNonlinear_of_Ioo_zero_one {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt exampleTwoNonlinear (1 / (2 * Real.sqrt x)) x ∧
      1 / 2 < 1 / (2 * Real.sqrt x) := by
  have hev : exampleTwoNonlinear =ᶠ[𝓝 x] Real.sqrt :=
    mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun _ ht ↦
      exampleTwoNonlinear_of_pos_of_le_one ht.1 ht.2.le
  have hd := (Real.hasDerivAt_sqrt hx.1.ne').congr_of_eventuallyEq hev
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hsqrt_lt : Real.sqrt x < 1 := by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2
  have hlt : (1 : ℝ) / 2 < 1 / (2 * Real.sqrt x) := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  exact ⟨hd, hlt⟩

/-- Derivative of `exampleTwoNonlinear` on `(-1, 0)` and strict lower bound
`1 / 2 < 1 / (2 * Real.sqrt (-x))`. -/
theorem hasDerivAt_exampleTwoNonlinear_of_Ioo_neg_one_zero {x : ℝ} (hx : x ∈ Set.Ioo (-1) 0) :
    HasDerivAt exampleTwoNonlinear (1 / (2 * Real.sqrt (-x))) x ∧
      1 / 2 < 1 / (2 * Real.sqrt (-x)) := by
  have hev : exampleTwoNonlinear =ᶠ[𝓝 x] fun t : ℝ ↦ -Real.sqrt (-t) :=
    mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun _ ht ↦
      exampleTwoNonlinear_of_neg_one_lt_of_nonpos ht.1 ht.2.le
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).fun_neg
  have hcomp := (Real.hasDerivAt_sqrt (neg_pos.mpr hx.2).ne').comp x hneg
  have hd : HasDerivAt (fun t : ℝ ↦ -Real.sqrt (-t)) (-(1 / (2 * Real.sqrt (-x)) * -1)) x :=
    hcomp.fun_neg
  have hd' : HasDerivAt (fun t : ℝ ↦ -Real.sqrt (-t)) (1 / (2 * Real.sqrt (-x))) x :=
    hd.congr_deriv (by ring)
  have hsqrt_pos : 0 < Real.sqrt (-x) := Real.sqrt_pos.mpr (neg_pos.mpr hx.2)
  have hneg_lt : -x < 1 := by linarith [hx.1]
  have hsqrt_lt : Real.sqrt (-x) < 1 := by
    simpa using Real.sqrt_lt_sqrt (neg_pos.mpr hx.2).le hneg_lt
  have hlt : (1 : ℝ) / 2 < 1 / (2 * Real.sqrt (-x)) := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  exact ⟨hd'.congr_of_eventuallyEq hev, hlt⟩

/-- Derivative of `exampleTwoNonlinear` on `(-∞, -1)` and strict lower bound `1 / 2 < -2 * x`. -/
theorem hasDerivAt_exampleTwoNonlinear_of_lt_neg_one {x : ℝ} (hx : x < -1) :
    HasDerivAt exampleTwoNonlinear (-2 * x) x ∧ 1 / 2 < -2 * x := by
  have hev : exampleTwoNonlinear =ᶠ[𝓝 x] fun t : ℝ ↦ -(t ^ 2) :=
    mem_of_superset (Iio_mem_nhds hx) fun _ ht ↦ exampleTwoNonlinear_of_le_neg_one ht.le
  have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-2 * x) x := by
    simpa [neg_mul] using ((hasDerivAt_id x).fun_pow 2).fun_neg
  exact ⟨hd.congr_of_eventuallyEq hev, by linarith⟩

/-- Starting from `(-0.4, 4, 0.8)`, `exampleTwoNonlinear` admits a global forward solution on
`[0, ∞)` reaching consensus exponentially at `13 / 10`. -/
theorem exampleTwoNonlinear_consensus :
    ∃ x : ℝ → Fin 3 → ℝ,
      x 0 = exampleTwoInit ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (-(exampleAdjMatrix.outLaplacian *ᵥ (exampleTwoNonlinear ∘ x t)))
          (Set.Ici 0) t ∧
        (0 < t →
          HasDerivAt x (-(exampleAdjMatrix.outLaplacian *ᵥ (exampleTwoNonlinear ∘ x t))) t)) ∧
      ReachesConsensusExp x (13 / 10) ∧
      ReachesConsensus x (13 / 10) := by
  obtain ⟨x, hx0, hx, hexp⟩ := exists_globalSolution_and_reachesConsensusExp
    exampleAdjMatrix_isNonneg exampleAdjMatrix_isStronglyConnected (by norm_num : (0 : ℝ) < 1 / 2)
    exampleTwoNonlinear_chord_lb continuous_exampleTwoNonlinear exampleTwoInit
  rw [exampleTwo_weightedDecision] at hexp
  exact ⟨x, hx0, hx, hexp, hexp.reachesConsensus⟩

/-- Starting from `(-0.4, 4, 0.8)`, `exampleTwoLinear` admits a unique global forward solution on
`[0, ∞)` (differentiable everywhere on `[0, ∞)`) reaching consensus exponentially at `13 / 10`. -/
theorem exampleTwoLinear_consensus :
    ∃ x : ℝ → Fin 3 → ℝ,
      x 0 = exampleTwoInit ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt x (-(exampleAdjMatrix.outLaplacian *ᵥ (exampleTwoLinear ∘ x t))) t) ∧
      ReachesConsensusExp x (13 / 10) ∧
      ReachesConsensus x (13 / 10) ∧
      ∀ y : ℝ → Fin 3 → ℝ, y 0 = exampleTwoInit →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y (-(exampleAdjMatrix.outLaplacian *ᵥ (exampleTwoLinear ∘ y t)))
            (Set.Ici 0) t) →
        Set.EqOn y x (Set.Ici 0) := by
  have heq : (fun w : ℝ ↦ ((1 : ℝ) / 2) * w) = exampleTwoLinear := by
    ext w
    simp
    ring
  obtain ⟨x, hx0, hx, hexp, huniq⟩ := linear_consensus_unique_exp
    exampleAdjMatrix_isNonneg exampleAdjMatrix_isStronglyConnected (by norm_num : (0 : ℝ) < 1 / 2)
    exampleTwoInit
  rw [exampleTwo_weightedDecision] at hexp
  rw [heq] at hx huniq
  exact ⟨x, hx0, hx, hexp, hexp.reachesConsensus, huniq⟩

/-- **Strict Lyapunov dissipation dominance**: at every non-consensus state
`y ∉ agreementSet (Fin 3)`, the nonlinear protocol `exampleTwoNonlinear` achieves strictly more
negative Lyapunov dissipation than the linear comparison protocol `exampleTwoLinear`. -/
theorem exampleTwo_dissipation_strict_lt {y : Fin 3 → ℝ} (hy : y ∉ agreementSet (Fin 3)) :
    -((exampleTwoNonlinear ∘ y) ⬝ᵥ
      (symmWeightedLaplacian exampleAdjMatrix *ᵥ (exampleTwoNonlinear ∘ y))) <
    -((exampleTwoLinear ∘ y) ⬝ᵥ
      (symmWeightedLaplacian exampleAdjMatrix *ᵥ (exampleTwoLinear ∘ y))) := by
  have hξ_pos := stationaryWeights_pos
    exampleAdjMatrix_isNonneg exampleAdjMatrix_isStronglyConnected
  have hex_arc : ∃ u v : Fin 3, 0 < exampleAdjMatrix u v ∧ y u ≠ y v := by
    by_contra hno
    push Not at hno
    apply hy
    rw [mem_agreementSet_iff, ← Matrix.sum_mul_norm_sub_sq_eq_zero_iff
      (fun i j ↦ exampleAdjMatrix_isNonneg i j) exampleAdjMatrix_isStronglyConnected y]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rcases (exampleAdjMatrix_isNonneg i j).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [hno i j hpos, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
  obtain ⟨u, v, huv_pos, hyuv⟩ := hex_arc
  have hsq_lt : ∀ {w₁ w₂ : ℝ}, w₁ ≠ w₂ →
      (exampleTwoLinear w₁ - exampleTwoLinear w₂) ^ 2 <
        (exampleTwoNonlinear w₁ - exampleTwoNonlinear w₂) ^ 2 := by
    intro w₁ w₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlin : 0 < exampleTwoLinear w₂ - exampleTwoLinear w₁ := by
        simp only [exampleTwoLinear_apply]
        linarith
      have hsub := strictMono_exampleTwoNonlinear_sub_linear hlt
      have hdiff : exampleTwoLinear w₂ - exampleTwoLinear w₁ <
          exampleTwoNonlinear w₂ - exampleTwoNonlinear w₁ := by linarith
      have hsq : (exampleTwoLinear w₂ - exampleTwoLinear w₁) ^ 2 <
          (exampleTwoNonlinear w₂ - exampleTwoNonlinear w₁) ^ 2 := by nlinarith
      simpa only [sub_sq_comm] using hsq
    · have hlin : 0 < exampleTwoLinear w₁ - exampleTwoLinear w₂ := by
        simp only [exampleTwoLinear_apply]
        linarith
      have hsub := strictMono_exampleTwoNonlinear_sub_linear hgt
      have hdiff : exampleTwoLinear w₁ - exampleTwoLinear w₂ <
          exampleTwoNonlinear w₁ - exampleTwoNonlinear w₂ := by linarith
      nlinarith
  have hsq_le : ∀ w₁ w₂ : ℝ,
      (exampleTwoLinear w₁ - exampleTwoLinear w₂) ^ 2 ≤
        (exampleTwoNonlinear w₁ - exampleTwoNonlinear w₂) ^ 2 := fun w₁ w₂ ↦ by
    rcases eq_or_ne w₁ w₂ with rfl | hne
    · simp
    · exact (hsq_lt hne).le
  have hterm_le : ∀ i j : Fin 3,
      stationaryWeights exampleAdjMatrix i * exampleAdjMatrix i j *
          (exampleTwoLinear (y i) - exampleTwoLinear (y j)) ^ 2 ≤
        stationaryWeights exampleAdjMatrix i * exampleAdjMatrix i j *
          (exampleTwoNonlinear (y i) - exampleTwoNonlinear (y j)) ^ 2 := fun i j ↦
    mul_le_mul_of_nonneg_left (hsq_le (y i) (y j))
      (mul_nonneg (hξ_pos i).le (exampleAdjMatrix_isNonneg i j))
  have huv_lt :
      stationaryWeights exampleAdjMatrix u * exampleAdjMatrix u v *
          (exampleTwoLinear (y u) - exampleTwoLinear (y v)) ^ 2 <
        stationaryWeights exampleAdjMatrix u * exampleAdjMatrix u v *
          (exampleTwoNonlinear (y u) - exampleTwoNonlinear (y v)) ^ 2 :=
    mul_lt_mul_of_pos_left (hsq_lt hyuv) (mul_pos (hξ_pos u) huv_pos)
  have hinner_lt :
      (∑ j : Fin 3, stationaryWeights exampleAdjMatrix u * exampleAdjMatrix u j *
          (exampleTwoLinear (y u) - exampleTwoLinear (y j)) ^ 2) <
        (∑ j : Fin 3, stationaryWeights exampleAdjMatrix u * exampleAdjMatrix u j *
          (exampleTwoNonlinear (y u) - exampleTwoNonlinear (y j)) ^ 2) :=
    Finset.sum_lt_sum (fun j _ ↦ hterm_le u j) ⟨v, Finset.mem_univ v, huv_lt⟩
  have houter_lt :
      (∑ i : Fin 3, ∑ j : Fin 3, stationaryWeights exampleAdjMatrix i * exampleAdjMatrix i j *
          (exampleTwoLinear (y i) - exampleTwoLinear (y j)) ^ 2) <
        (∑ i : Fin 3, ∑ j : Fin 3, stationaryWeights exampleAdjMatrix i * exampleAdjMatrix i j *
          (exampleTwoNonlinear (y i) - exampleTwoNonlinear (y j)) ^ 2) :=
    Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j)
      ⟨u, Finset.mem_univ u, hinner_lt⟩
  rw [dotProduct_symmWeightedLaplacian_eq_weighted_dirichlet
      exampleAdjMatrix_isNonneg exampleAdjMatrix_isStronglyConnected (exampleTwoNonlinear ∘ y),
    dotProduct_symmWeightedLaplacian_eq_weighted_dirichlet
      exampleAdjMatrix_isNonneg exampleAdjMatrix_isStronglyConnected (exampleTwoLinear ∘ y)]
  simp only [Function.comp_apply]
  linarith

/-- Strict Lyapunov dissipation dominance evaluated at `exampleTwoInit = ![-0.4, 4, 0.8]`. -/
theorem exampleTwo_dissipation_strict_lt_init :
    -((exampleTwoNonlinear ∘ exampleTwoInit) ⬝ᵥ
      (symmWeightedLaplacian exampleAdjMatrix *ᵥ (exampleTwoNonlinear ∘ exampleTwoInit))) <
    -((exampleTwoLinear ∘ exampleTwoInit) ⬝ᵥ
      (symmWeightedLaplacian exampleAdjMatrix *ᵥ (exampleTwoLinear ∘ exampleTwoInit))) := by
  refine exampleTwo_dissipation_strict_lt fun hag ↦ ?_
  have h01 : exampleTwoInit 0 = exampleTwoInit 1 := hag 0 1
  simp only [exampleTwoInit_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01

end ExampleTwo

end Papers.arxiv_0804_3628
