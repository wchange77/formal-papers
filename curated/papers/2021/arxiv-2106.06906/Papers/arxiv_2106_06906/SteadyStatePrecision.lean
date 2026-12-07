module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya,
   "Optimal Sensor Precision for Multi-Rate Sensing for Bounded Estimation Error",
   arXiv:2106.06906 (v1), https://arxiv.org/abs/2106.06906. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06906.SteadyStateFilter
public import Papers.arxiv_2106_06906.SingleStepPrecision
public import Papers.arxiv_2106_06906.ColoredNoiseAugmentation
public import Papers.arxiv_2106_06906.MatrixInequalities
public import Papers.arxiv_2106_06906.MultiRateLifting

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Steady-State Multi-Rate Sensor Precision LMI, Soundness Repair, and Scaling Bisection

Formalization under standard Lean axioms of the steady-state multi-rate optimal sensor precision
LMIs, Young-relation coupling LMI, genuine-carrier counterexample to the
projected LMI, repaired full-state 3×3 LMI and steady-state trace guarantee,
zero-precision sensor pruning, multi-rate non-vacuity, iteratively reweighted $l_1$ log-det
descent, conservativeness scaling gap, and precision-scaling bisection
from Section 4.3 of Das and Bhattacharya, *Optimal Sensor Precision for Multi-Rate Sensing for
Bounded Estimation Error* (arXiv:2106.06906v1).

## Main declarations

- `Papers.arxiv_2106_06906.steadyStateYoungLMI`,
  `Papers.arxiv_2106_06906.steadyStateYoungLMI_iff_youngLMI`,
  `Papers.arxiv_2106_06906.steadyStateYoungLMI_scale_delta`: 3×3 Young-relation LMI
  `\label{eqn:delta}`, equivalence with `youngLMI`, and $\delta$-scaling symmetry.
- `Papers.arxiv_2106_06906.projectedSteadyStateLMI`,
  `Papers.arxiv_2106_06906.projectedSteadyStateLMI_not_sound`: literal projected LMI
  `\label{eqn:thm2}` and counterexample showing feasibility fails to bound
  $\mathrm{tr}(M_x P_\infty M_x^\top) \le \gamma_d$.
- `Papers.arxiv_2106_06906.fullStateSteadyStateLMI`,
  `Papers.arxiv_2106_06906.fullStateSteadyStateLMI_iff_of_posDef`,
  `Papers.arxiv_2106_06906.fullStateSteadyStateLMI_contractive`,
  `Papers.arxiv_2106_06906.fullStateSteadyStateLMI_feasible_trace_le`,
  `Papers.arxiv_2106_06906.fullStateSteadyStateLMI_pruned_of_nonneg`,
  `Papers.arxiv_2106_06906.fullStateSteadyStateLMI_nonvacuous_twoStep`: repaired full-state 3×3
  LMI, Schur complement equivalence, Riccati contractivity, main Theorem 2 trace bound,
  zero-precision pruning, and concrete `m = 2` non-vacuity.
- `Papers.arxiv_2106_06906.steadyState_reweightedL1_majorization`,
  `Papers.arxiv_2106_06906.noncontractive_steadyState_witness`,
  `Papers.arxiv_2106_06906.conservative_scaling_gap`,
  `Papers.arxiv_2106_06906.scalingBisectionStep`,
  `Papers.arxiv_2106_06906.scalingBisection`,
  `Papers.arxiv_2106_06906.scalingBisection_invariant`,
  `Papers.arxiv_2106_06906.steadyStateTrace_feasible_antitone`: Remarks 3–5 and Algorithm 1.

## Source correspondence

- `\label{eqn:delta}`: `steadyStateYoungLMI`, `steadyStateYoungLMI_iff_youngLMI`,
  `steadyStateYoungLMI_scale_delta`.
- `\label{thm:2}`, `\label{eqn:thm2}`: `projectedSteadyStateLMI`,
  `projectedSteadyStateLMI_not_sound`, `fullStateSteadyStateLMI`,
  `fullStateSteadyStateLMI_iff_of_posDef`, `fullStateSteadyStateLMI_contractive`,
  `fullStateSteadyStateLMI_feasible_trace_le`, `fullStateSteadyStateLMI_pruned_of_nonneg`,
  `fullStateSteadyStateLMI_nonvacuous_twoStep`.
- Remarks 3–5 and Algorithm 1:
  `steadyStateYoungLMI_scale_delta`, `steadyState_reweightedL1_majorization`,
  `noncontractive_steadyState_witness`, `conservative_scaling_gap`, `defaultScalingMin`,
  `defaultScalingMax`, `defaultScalingMaxIter`, `scalingBisectionStep`, `scalingBisection`,
  `scalingBisection_invariant`, `steadyStateTrace_feasible_antitone`.

## Formalization Notes

- In `\label{eqn:thm2}` (`arXiv:2106.06906v1`), projecting the `(1,1)`, `(1,2)`, and `(1,3)` blocks
  on the left by `M_x` before solving the Riccati inequality annihilates the colored-noise block,
  allowing `tr(M_x P_∞ M_xᵀ) > \gamma_d` (`projectedSteadyStateLMI_not_sound`);
  `fullStateSteadyStateLMI` restores soundness (`fullStateSteadyStateLMI_feasible_trace_le`).
- In line 507 of `double.tex`, `I_{N_x} - M_x K_∞ C_m` is dimensionally mismatched when
  `N_x ≠ n_x`; `\label{eqn:thm2}` uses `M_x A_m (I_{N_x} - K_∞ C_m)`.
- In Remark 4 (line 541) and Algorithm 1 (line 555), `(S^*_m)⁻¹` is singular when `s_{m,i} = 0`;
  regularized weights `(S^*_m + ε I)⁻¹` (`ε > 0`) and `diagPseudoInv s` handle zero entries.
-/

public section

namespace Papers.arxiv_2106_06906

open Matrix
open scoped MatrixOrder

private lemma posSemidef_fromBlocks_diag {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ}
    (hD₁ : D₁.PosSemidef) (hD₂ : D₂.PosSemidef) :
    (Matrix.fromBlocks D₁ 0 0 D₂).PosSemidef := by
  have := Fintype.ofFinite n₁
  have := Fintype.ofFinite n₂
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · exact Matrix.isHermitian_fromBlocks_iff.2
      ⟨hD₁.1, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, hD₂.1⟩
  · set x₁ : n₁ → ℝ := x ∘ Sum.inl
    set x₂ : n₂ → ℝ := x ∘ Sum.inr
    have hquad : star x ⬝ᵥ Matrix.fromBlocks D₁ 0 0 D₂ *ᵥ x =
        star x₁ ⬝ᵥ D₁ *ᵥ x₁ + star x₂ ⬝ᵥ D₂ *ᵥ x₂ := by
      rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
      simp [x₁, x₂, Function.comp_def]
    rw [hquad]
    exact add_nonneg (hD₁.dotProduct_mulVec_nonneg x₁) (hD₂.dotProduct_mulVec_nonneg x₂)

private lemma isDetectable_and_isStabilizable_of_isSchurStable {n nw ny : Type*}
    [Fintype n] [DecidableEq n] [Fintype nw] [Fintype ny] {A : Matrix n n ℝ}
    (B : Matrix n nw ℝ) (C : Matrix ny n ℝ) (Q : Matrix nw nw ℝ)
    (hA : A.IsSchurStable) :
    Matrix.IsDetectable A C ∧ Matrix.IsStabilizable A (B * matrixSqrt Q) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.isDetectable_iff]
    exact ⟨0, by simpa using hA⟩
  · rw [Matrix.isStabilizable_iff]
    exact ⟨0, by simpa using hA⟩

private lemma nilpotentShift_steadyStateARE_one :
    let Am : Matrix (Fin 1 ⊕ (Fin 1 × Fin 1)) (Fin 1 ⊕ (Fin 1 × Fin 1)) ℝ :=
      Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 0
    let Bm : Matrix (Fin 1 ⊕ (Fin 1 × Fin 1)) (Fin 1 × Fin 1) ℝ :=
      augColoredInputMatrix 1 1 1 1
    let Cm : Matrix (Fin 1) (Fin 1 ⊕ (Fin 1 × Fin 1)) ℝ := 0
    let Qm : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
    let Rm : Matrix (Fin 1) (Fin 1) ℝ := 1
    Am.IsSchurStable ∧
      Matrix.IsDetectable Am Cm ∧
      Matrix.IsStabilizable Am (Bm * matrixSqrt Qm) ∧
      steadyStateFilterARE Am Bm Cm Qm Rm = 1 := by
  intro Am Bm Cm Qm Rm
  have hAm_nilp : Am ^ 2 = 0 := by
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [sq, Am, Matrix.fromBlocks_multiply]
  have hAm_schur : Am.IsSchurStable := IsNilpotent.isSchurStable ⟨2, hAm_nilp⟩
  obtain ⟨hdet, hstab⟩ := isDetectable_and_isStabilizable_of_isSchurStable Bm Cm Qm hAm_schur
  refine ⟨hAm_schur, hdet, hstab, ?_⟩
  refine steadyStateFilterARE_eq_of_isStabilizingFilterARE
    Matrix.PosSemidef.one Matrix.PosDef.one hdet hstab ?_
  rw [isStabilizingFilterARE_iff]
  refine ⟨Matrix.PosSemidef.one, ?_, ?_⟩
  · ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [augColoredInputMatrix_def, Am, Bm, Qm, Cm, Matrix.mul_apply]
  · simpa [Cm] using hAm_schur

section YoungCouplingLMI

/-- Three-by-three Young-relation coupling LMI `\label{eqn:delta}` enforcing
`δ (P^d_∞)² + δ⁻¹ Z² ≤ 2 I_{N_x}` via `[[2 I, P^d_∞, Z], [P^d_∞, δ⁻¹ I, 0], [Z, 0, δ I]]`. -/
noncomputable def steadyStateYoungLMI {nx : Type*} [DecidableEq nx]
    (δ : ℝ) (Pd Z : Matrix nx nx ℝ) : Matrix (nx ⊕ (nx ⊕ nx)) (nx ⊕ (nx ⊕ nx)) ℝ :=
  Matrix.fromBlocks (2 • (1 : Matrix nx nx ℝ)) (Matrix.fromCols Pd Z) (Matrix.fromRows Pd Z)
    (Matrix.fromBlocks (δ⁻¹ • (1 : Matrix nx nx ℝ)) 0 0 (δ • (1 : Matrix nx nx ℝ)))

/-- Definitional unfolding of `steadyStateYoungLMI`. -/
lemma steadyStateYoungLMI_def {nx : Type*} [DecidableEq nx] (δ : ℝ) (Pd Z : Matrix nx nx ℝ) :
    steadyStateYoungLMI δ Pd Z = Matrix.fromBlocks (2 • (1 : Matrix nx nx ℝ))
      (Matrix.fromCols Pd Z) (Matrix.fromRows Pd Z)
      (Matrix.fromBlocks (δ⁻¹ • (1 : Matrix nx nx ℝ)) 0 0 (δ • (1 : Matrix nx nx ℝ))) := by
  unfold steadyStateYoungLMI
  rfl

/-- Entry `(i, j)` of `steadyStateYoungLMI δ Pd Z`. -/
@[simp, grind =] lemma steadyStateYoungLMI_apply {nx : Type*} [DecidableEq nx]
    (δ : ℝ) (Pd Z : Matrix nx nx ℝ) (i j : nx ⊕ (nx ⊕ nx)) :
    steadyStateYoungLMI δ Pd Z i j = Matrix.fromBlocks (2 • (1 : Matrix nx nx ℝ))
      (Matrix.fromCols Pd Z) (Matrix.fromRows Pd Z)
      (Matrix.fromBlocks (δ⁻¹ • (1 : Matrix nx nx ℝ)) 0 0 (δ • (1 : Matrix nx nx ℝ))) i j := by
  rw [steadyStateYoungLMI_def]

/-- Exact equality between `steadyStateYoungLMI` and `youngLMI`. -/
theorem steadyStateYoungLMI_eq_youngLMI {nx : Type*} [DecidableEq nx]
    (δ : ℝ) (Pd Z : Matrix nx nx ℝ) :
    steadyStateYoungLMI δ Pd Z = youngLMI δ Pd Z := by
  rw [steadyStateYoungLMI_def, youngLMI_def]

/-- Positive semidefiniteness equivalence between `steadyStateYoungLMI` and `youngLMI`. -/
theorem steadyStateYoungLMI_iff_youngLMI {nx : Type*} [DecidableEq nx]
    (δ : ℝ) (Pd Z : Matrix nx nx ℝ) :
    (steadyStateYoungLMI δ Pd Z).PosSemidef ↔ (youngLMI δ Pd Z).PosSemidef := by
  rw [steadyStateYoungLMI_eq_youngLMI]

/-- Remark 3 scaling symmetry: rescaling `(δ, P^d_∞, Z) ↦ (α² δ, α⁻¹ P^d_∞, α Z)` for `α ≠ 0`
preserves feasibility of `steadyStateYoungLMI`. -/
theorem steadyStateYoungLMI_scale_delta {nx : Type*} [Finite nx] [DecidableEq nx]
    {δ α : ℝ} (hδ : 0 < δ) (hα : α ≠ 0) {Pd Z : Matrix nx nx ℝ}
    (hPd : Pd.IsSymm) (hZ : Z.IsSymm) :
    (steadyStateYoungLMI (α ^ 2 * δ) (α⁻¹ • Pd) (α • Z)).PosSemidef ↔
      (steadyStateYoungLMI δ Pd Z).PosSemidef := by
  have := Fintype.ofFinite nx
  have hδ' : 0 < α ^ 2 * δ := mul_pos (sq_pos_of_ne_zero hα) hδ
  have hPd' : (α⁻¹ • Pd).IsSymm := hPd.smul α⁻¹
  have hZ' : (α • Z).IsSymm := hZ.smul α
  rw [steadyStateYoungLMI_iff_youngLMI, steadyStateYoungLMI_iff_youngLMI,
    youngLMI_iff hδ' hPd' hZ', youngLMI_iff hδ hPd hZ]
  have h1 : (α ^ 2 * δ) • ((α⁻¹ • Pd) * (α⁻¹ • Pd)) = δ • (Pd * Pd) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [hα]
  have h2 : (α ^ 2 * δ)⁻¹ • ((α • Z) * (α • Z)) = δ⁻¹ • (Z * Z) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [hα]
  rw [h1, h2]

end YoungCouplingLMI

section ProjectedCounterexample

/-- Literal 3×3 block LMI from `\label{eqn:thm2}` of Das and Bhattacharya (arXiv:2106.06906v1),
projecting the Lyapunov blocks on the left by `M_x = stateMask nx nw m`. -/
noncomputable def projectedSteadyStateLMI (nx nw m : ℕ) {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ)
    (s : ny → ℝ)
    (Kinf : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny ℝ)
    (Pd Z : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ) :
    Matrix (Fin nx ⊕ ((Fin nx ⊕ (Fin m × Fin nw)) ⊕ ny))
      (Fin nx ⊕ ((Fin nx ⊕ (Fin m × Fin nw)) ⊕ ny)) ℝ :=
  let Mx := stateMask nx nw m
  let M11 := Mx * (Pd - Bm * Qm * Bmᵀ) * Mxᵀ
  let M12 := Mx * Am * (1 - Kinf * Cm)
  let M13 := Mx * Am * Kinf
  Matrix.fromBlocks M11 (Matrix.fromCols M12 M13) (Matrix.fromRows M12ᵀ M13ᵀ)
    (Matrix.fromBlocks Z 0 0 (precisionDiag s))

/-- Definitional unfolding of `projectedSteadyStateLMI`. -/
lemma projectedSteadyStateLMI_def (nx nw m : ℕ) {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ)
    (s : ny → ℝ)
    (Kinf : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny ℝ)
    (Pd Z : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ) :
    projectedSteadyStateLMI nx nw m Am Bm Cm Qm s Kinf Pd Z =
      Matrix.fromBlocks
        (stateMask nx nw m * (Pd - Bm * Qm * Bmᵀ) * (stateMask nx nw m)ᵀ)
        (Matrix.fromCols (stateMask nx nw m * Am * (1 - Kinf * Cm))
          (stateMask nx nw m * Am * Kinf))
        (Matrix.fromRows (stateMask nx nw m * Am * (1 - Kinf * Cm))ᵀ
          (stateMask nx nw m * Am * Kinf)ᵀ)
        (Matrix.fromBlocks Z 0 0 (precisionDiag s)) := by
  unfold projectedSteadyStateLMI
  rfl

/-- Entry `(i, j)` of `projectedSteadyStateLMI`. -/
@[simp, grind =] lemma projectedSteadyStateLMI_apply (nx nw m : ℕ) {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ)
    (s : ny → ℝ)
    (Kinf : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny ℝ)
    (Pd Z : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (i j : Fin nx ⊕ ((Fin nx ⊕ (Fin m × Fin nw)) ⊕ ny)) :
    projectedSteadyStateLMI nx nw m Am Bm Cm Qm s Kinf Pd Z i j =
      Matrix.fromBlocks
        (stateMask nx nw m * (Pd - Bm * Qm * Bmᵀ) * (stateMask nx nw m)ᵀ)
        (Matrix.fromCols (stateMask nx nw m * Am * (1 - Kinf * Cm))
          (stateMask nx nw m * Am * Kinf))
        (Matrix.fromRows (stateMask nx nw m * Am * (1 - Kinf * Cm))ᵀ
          (stateMask nx nw m * Am * Kinf)ᵀ)
        (Matrix.fromBlocks Z 0 0 (precisionDiag s)) i j := by
  rw [projectedSteadyStateLMI_def]

/-- Genuine-carrier counterexample to `\label{eqn:thm2}`: on a detectable, stabilizable
augmented colored-noise system (`nx = 1, nw = 1, m = 1`) with `A_m = [[0, 1], [0, 0]]`,
`B_m = [[0], [1]]`, `Q_m = I_1`, `C_m = 0`, `s = 1`, `K_∞ = 0`, `P^d_∞ = diag(1/2, 0)`,
`Z = diag(1, 2)`, `δ = 2`, and `γ_d = 1/2`, both `projectedSteadyStateLMI` and
`steadyStateYoungLMI` are positive semidefinite and `tr(M_x P^d_∞ M_xᵀ) ≤ γ_d`, yet the true
steady-state covariance satisfies `tr(M_x P_∞ M_xᵀ) = 1 > 1/2 = γ_d`. -/
theorem projectedSteadyStateLMI_not_sound :
    let nx := 1
    let nw := 1
    let m := 1
    let ny := Fin 1
    let Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ :=
      Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 0
    let Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ :=
      augColoredInputMatrix nx nw m 1
    let Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ := 0
    let Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ := 1
    let s : ny → ℝ := fun _ ↦ 1
    let Kinf : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny ℝ := 0
    let Pd : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ :=
      Matrix.fromBlocks ((1 / 2 : ℝ) • (1 : Matrix (Fin nx) (Fin nx) ℝ)) 0 0 0
    let Z : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ :=
      Matrix.fromBlocks 1 0 0 ((2 : ℝ) • (1 : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ))
    let δ : ℝ := 2
    let γd : ℝ := 1 / 2
    Qm.PosDef ∧
      Pd.PosSemidef ∧
      Z.PosDef ∧
      0 < δ ∧
      (∀ i, 0 < s i) ∧
      Matrix.IsDetectable Am Cm ∧
      Matrix.IsStabilizable Am (Bm * matrixSqrt Qm) ∧
      (projectedSteadyStateLMI nx nw m Am Bm Cm Qm s Kinf Pd Z).PosSemidef ∧
      (steadyStateYoungLMI δ Pd Z).PosSemidef ∧
      (steadyStateCov nx nw m Pd).trace ≤ γd ∧
      γd < (steadyStateCov nx nw m
        (steadyStateFilterARE Am Bm Cm Qm (noiseCovOfPrecision s))).trace := by
  intro nx nw m ny Am Bm Cm Qm s Kinf Pd Z δ γd
  have hQm : Qm.PosDef := Matrix.PosDef.one
  have hPd : Pd.PosSemidef :=
    posSemidef_fromBlocks_diag (Matrix.PosSemidef.one.smul (by norm_num)) Matrix.PosSemidef.zero
  have hZ : Z.PosDef :=
    (posDef_fromBlocks_diag Matrix.PosDef.one (Matrix.PosDef.one.smul (by norm_num))).1
  have hδ : 0 < δ := by norm_num [δ]
  have hs : ∀ i, 0 < s i := fun _ ↦ zero_lt_one
  obtain ⟨-, hdet, hstab, hPinf_one⟩ := nilpotentShift_steadyStateARE_one
  have hproj : (projectedSteadyStateLMI nx nw m Am Bm Cm Qm s Kinf Pd Z).PosSemidef := by
    have hM11 : (stateMask nx nw m * (Pd - Bm * Qm * Bmᵀ) * (stateMask nx nw m)ᵀ).IsSymm := by
      ext i j
      fin_cases i; fin_cases j; rfl
    rw [projectedSteadyStateLMI_def,
      posSemidef_fromBlocks_three_iff_of_posDef hM11 _ _ hZ (posDef_precisionDiag (s := s) hs)]
    have hZinv : Z⁻¹ = Matrix.fromBlocks 1 0 0
        ((2 : ℝ)⁻¹ • (1 : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ)) := by
      have h := (posDef_fromBlocks_diag
        (Matrix.PosDef.one : (1 : Matrix (Fin nx) (Fin nx) ℝ).PosDef)
        ((Matrix.PosDef.one : (1 : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ).PosDef).smul
          (by norm_num : (0 : ℝ) < 2))).2
      have hinv2 : ((2 : ℝ) • (1 : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ))⁻¹ =
          (2 : ℝ)⁻¹ • (1 : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ) := by
        refine Matrix.inv_eq_right_inv ?_
        simp
      simpa [Z, hinv2] using h
    have hzero : (stateMask nx nw m * (Pd - Bm * Qm * Bmᵀ) * (stateMask nx nw m)ᵀ -
        (stateMask nx nw m * Am * (1 - Kinf * Cm)) * Z⁻¹ *
          (stateMask nx nw m * Am * (1 - Kinf * Cm))ᵀ -
        (stateMask nx nw m * Am * Kinf) * (precisionDiag s)⁻¹ *
          (stateMask nx nw m * Am * Kinf)ᵀ) = 0 := by
      rw [hZinv]
      ext i j
      fin_cases i; fin_cases j
      simp [nx, nw, m, Am, Bm, Qm, Cm, s, Kinf, Pd, stateMask_def, augColoredInputMatrix_def,
        Matrix.mul_apply, Fintype.sum_prod_type]
    rw [hzero]
    exact Matrix.PosSemidef.zero
  have hyoung : (steadyStateYoungLMI δ Pd Z).PosSemidef := by
    rw [steadyStateYoungLMI_iff_youngLMI,
      youngLMI_iff hδ hPd.isHermitian.isSymm hZ.isHermitian.isSymm]
    have hrem : 2 • (1 : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ) -
        (δ • (Pd * Pd) + δ⁻¹ • (Z * Z)) =
        Matrix.fromBlocks (1 : Matrix (Fin nx) (Fin nx) ℝ) 0 0 0 := by
      ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
        simp [nx, nw, m, δ, Pd, Z, Matrix.mul_apply, two_smul, Fintype.sum_prod_type]
      · norm_num
      · norm_num
    rw [hrem]
    exact posSemidef_fromBlocks_diag Matrix.PosSemidef.one Matrix.PosSemidef.zero
  have hPd_tr : (steadyStateCov nx nw m Pd).trace ≤ γd := by
    have htr : (steadyStateCov nx nw m Pd).trace = 1 / 2 := by
      simp [nx, nw, m, steadyStateCov_def, stateMask_def, Pd, Matrix.trace, Matrix.mul_apply]
    norm_num [htr, γd]
  have hR_one : noiseCovOfPrecision s = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [s]
  have hPinf_tr : (steadyStateCov nx nw m
      (steadyStateFilterARE Am Bm Cm Qm (noiseCovOfPrecision s))).trace = 1 := by
    rw [hR_one, hPinf_one, steadyStateCov_def, Matrix.mul_one, stateMask_mul_transpose]
    simp [nx, Matrix.trace]
  refine ⟨hQm, hPd, hZ, hδ, hs, hdet, hstab, hproj, hyoung, hPd_tr, ?_⟩
  dsimp only [γd]
  linarith [hPinf_tr]

end ProjectedCounterexample

section RepairedFullStateLMI

/-- Repaired full-state 3×3 block LMI for steady-state multi-rate sensor precision selection:
`[[P^d_∞ - B_m Q_m B_mᵀ, A_m (I - K_∞ C_m), A_m K_∞], [*, Z, 0], [*, *, diag(s)]]`,
enforcing the full-state Riccati super-solution inequality prior to projecting by `M_x`. -/
noncomputable def fullStateSteadyStateLMI (nx nw m : ℕ) {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ)
    (s : ny → ℝ)
    (Kinf : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny ℝ)
    (Pd Z : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ) :
    Matrix ((Fin nx ⊕ (Fin m × Fin nw)) ⊕ ((Fin nx ⊕ (Fin m × Fin nw)) ⊕ ny))
      ((Fin nx ⊕ (Fin m × Fin nw)) ⊕ ((Fin nx ⊕ (Fin m × Fin nw)) ⊕ ny)) ℝ :=
  let F11 := Pd - Bm * Qm * Bmᵀ
  let F12 := Am * (1 - Kinf * Cm)
  let F13 := Am * Kinf
  Matrix.fromBlocks F11 (Matrix.fromCols F12 F13) (Matrix.fromRows F12ᵀ F13ᵀ)
    (Matrix.fromBlocks Z 0 0 (precisionDiag s))

/-- Definitional unfolding of `fullStateSteadyStateLMI`. -/
lemma fullStateSteadyStateLMI_def (nx nw m : ℕ) {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ)
    (s : ny → ℝ)
    (Kinf : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny ℝ)
    (Pd Z : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ) :
    fullStateSteadyStateLMI nx nw m Am Bm Cm Qm s Kinf Pd Z =
      Matrix.fromBlocks (Pd - Bm * Qm * Bmᵀ)
        (Matrix.fromCols (Am * (1 - Kinf * Cm)) (Am * Kinf))
        (Matrix.fromRows (Am * (1 - Kinf * Cm))ᵀ (Am * Kinf)ᵀ)
        (Matrix.fromBlocks Z 0 0 (precisionDiag s)) := by
  unfold fullStateSteadyStateLMI
  rfl

/-- Entry `(i, j)` of `fullStateSteadyStateLMI`. -/
@[simp, grind =] lemma fullStateSteadyStateLMI_apply (nx nw m : ℕ) {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ)
    (s : ny → ℝ)
    (Kinf : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny ℝ)
    (Pd Z : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (i j : (Fin nx ⊕ (Fin m × Fin nw)) ⊕ ((Fin nx ⊕ (Fin m × Fin nw)) ⊕ ny)) :
    fullStateSteadyStateLMI nx nw m Am Bm Cm Qm s Kinf Pd Z i j =
      Matrix.fromBlocks (Pd - Bm * Qm * Bmᵀ)
        (Matrix.fromCols (Am * (1 - Kinf * Cm)) (Am * Kinf))
        (Matrix.fromRows (Am * (1 - Kinf * Cm))ᵀ (Am * Kinf)ᵀ)
        (Matrix.fromBlocks Z 0 0 (precisionDiag s)) i j := by
  rw [fullStateSteadyStateLMI_def]

/-- Schur complement characterization of `fullStateSteadyStateLMI` when `Z ≻ 0` and `s > 0`. -/
theorem fullStateSteadyStateLMI_iff_of_posDef (nx nw m : ℕ) {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    {Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ} (hQm : Qm.IsSymm)
    {s : ny → ℝ} (hs : ∀ i, 0 < s i)
    (Kinf : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny ℝ)
    {Pd Z : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ}
    (hPd : Pd.IsSymm) (hZ : Z.PosDef) :
    (fullStateSteadyStateLMI nx nw m Am Bm Cm Qm s Kinf Pd Z).PosSemidef ↔
      (Pd - Bm * Qm * Bmᵀ -
        Am * (1 - Kinf * Cm) * Z⁻¹ * (1 - Kinf * Cm)ᵀ * Amᵀ -
        Am * Kinf * (precisionDiag s)⁻¹ * Kinfᵀ * Amᵀ).PosSemidef := by
  have hF : (Pd - Bm * Qm * Bmᵀ).IsSymm := by
    refine hPd.sub ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hQm.eq, Matrix.mul_assoc]
  rw [fullStateSteadyStateLMI_def,
    posSemidef_fromBlocks_three_iff_of_posDef hF _ _ hZ (posDef_precisionDiag hs)]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Contractivity of `P^d_∞` under the filter Riccati operator: if `fullStateSteadyStateLMI` and
`steadyStateYoungLMI` hold with `Z ⪰ 0`, `δ > 0`, and `s > 0`, then `P^d_∞` is a contractive
super-solution `F(P^d_∞) ⪯ P^d_∞`. -/
theorem fullStateSteadyStateLMI_contractive (nx nw m : ℕ) {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    {Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ}
    {s : ny → ℝ} (hs : ∀ i, 0 < s i)
    (Kinf : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny ℝ)
    {Pd Z : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hPd : Pd.PosSemidef) (hZ : Z.PosSemidef)
    (hlmi : (fullStateSteadyStateLMI nx nw m Am Bm Cm Qm s Kinf Pd Z).PosSemidef)
    (hyoung : (steadyStateYoungLMI δ Pd Z).PosSemidef) :
    (Pd - filterRiccatiStep Am Bm Cm Qm (noiseCovOfPrecision s) Pd).PosSemidef := by
  have hlmi' : (Matrix.fromBlocks (Pd - Bm * Qm * Bmᵀ)
      (Matrix.fromCols (Am * (1 - Kinf * Cm)) (Am * Kinf))
      (Matrix.fromRows (Am * (1 - Kinf * Cm))ᵀ (Am * Kinf)ᵀ)
      (Matrix.fromBlocks Z 0 0 (Matrix.diagonal s))).PosSemidef := by
    rwa [fullStateSteadyStateLMI_def, precisionDiag_def] at hlmi
  obtain ⟨-, hB₁Z, -, hschur⟩ :=
    posSemidef_sub_of_fromBlocks_three_posSemidef_diag hZ (fun i ↦ (hs i).le) hlmi'
  have hdom := posSemidef_conj_symmPseudoInv_sub_conj_of_youngLMI
    hδ hPd.isHermitian.isSymm hZ ((steadyStateYoungLMI_iff_youngLMI δ Pd Z).mp hyoung) hB₁Z
  have hdiag_eq : diagPseudoInv s = noiseCovOfPrecision s := by
    ext i j
    simp [diagPseudoInv_apply, noiseCovOfPrecision_apply, (hs i).ne']
  rw [hdiag_eq] at hschur
  have hgain : (Pd - filterRiccatiStepOfGain Am Bm Cm Qm
      (noiseCovOfPrecision s) Kinf Pd).PosSemidef := by
    have heq : Pd - filterRiccatiStepOfGain Am Bm Cm Qm (noiseCovOfPrecision s) Kinf Pd =
        (Pd - Bm * Qm * Bmᵀ -
          (Am * (1 - Kinf * Cm)) * symmPseudoInv Z hZ.1 * (Am * (1 - Kinf * Cm))ᵀ -
          (Am * Kinf) * noiseCovOfPrecision s * (Am * Kinf)ᵀ) +
        ((Am * (1 - Kinf * Cm)) * symmPseudoInv Z hZ.1 * (Am * (1 - Kinf * Cm))ᵀ -
          (Am * (1 - Kinf * Cm)) * Pd * (Am * (1 - Kinf * Cm))ᵀ) := by
      rw [filterRiccatiStepOfGain_def, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
        Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
      abel_nf
    rw [heq]
    exact hschur.add hdom
  have hopt := filterRiccatiStep_le_of_gain Am Bm Cm Qm hPd (posDef_noiseCovOfPrecision hs) Kinf
  simpa only [sub_add_sub_cancel] using hgain.add hopt

/-- Main Theorem 2 guarantee: if `(s, K_∞, P^d_∞, Z)` satisfies `fullStateSteadyStateLMI` and
`steadyStateYoungLMI` with `0 < s`, `Z ⪰ 0`, `P^d_∞ ⪰ 0`, and `tr(M_x P^d_∞ M_xᵀ) ≤ γ_d` on a
detectable and stabilizable system, then the unique stabilizing steady-state error covariance
satisfies `P_∞ ⪯ P^d_∞` and `tr(M_x P_∞ M_xᵀ) ≤ γ_d`. -/
theorem fullStateSteadyStateLMI_feasible_trace_le (nx nw m : ℕ) {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    {Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ}
    {Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ}
    {Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ}
    {Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ}
    {s : ny → ℝ} {Kinf : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny ℝ}
    {Pd Z : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ}
    {δ γd : ℝ}
    (hQm : Qm.PosSemidef) (hPd : Pd.PosSemidef) (hZ : Z.PosSemidef)
    (hδ : 0 < δ) (hs : ∀ i, 0 < s i)
    (hdet : Matrix.IsDetectable Am Cm)
    (hstab : Matrix.IsStabilizable Am (Bm * matrixSqrt Qm))
    (hPd_tr : (steadyStateCov nx nw m Pd).trace ≤ γd)
    (hlmi : (fullStateSteadyStateLMI nx nw m Am Bm Cm Qm s Kinf Pd Z).PosSemidef)
    (hyoung : (steadyStateYoungLMI δ Pd Z).PosSemidef) :
    let Pinf := steadyStateFilterARE Am Bm Cm Qm (noiseCovOfPrecision s)
    (Pd - Pinf).PosSemidef ∧ (steadyStateCov nx nw m Pinf).trace ≤ γd := by
  intro Pinf
  have hcontract :=
    fullStateSteadyStateLMI_contractive nx nw m Am Bm Cm hs Kinf hδ hPd hZ hlmi hyoung
  have hPinf_le : (Pd - Pinf).PosSemidef :=
    posSemidef_sub_steadyStateFilterARE_of_contractive
      Am Bm Cm hQm (posDef_noiseCovOfPrecision hs) hPd hcontract hdet hstab
  have htr_le : (steadyStateCov nx nw m Pinf).trace ≤ (steadyStateCov nx nw m Pd).trace := by
    rw [steadyStateCov_def, steadyStateCov_def]
    exact trace_conj_le_of_posSemidef_sub hPinf_le (stateMask nx nw m)
  exact ⟨hPinf_le, htr_le.trans hPd_tr⟩

/-- Zero-precision sensor pruning for nonnegative precisions `0 ≤ s`: feasibility of
`fullStateSteadyStateLMI` forces `(A_m K_∞)_{a, i} = 0` for every sensor `i` with `s_i = 0`, and
preserves contractivity under the generalized noise covariance `diagPseudoInv s`. -/
theorem fullStateSteadyStateLMI_pruned_of_nonneg (nx nw m : ℕ) {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ)
    {s : ny → ℝ} (hs : ∀ i, 0 ≤ s i)
    (Kinf : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny ℝ)
    {Pd Z : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hPd : Pd.PosSemidef) (hZ : Z.PosSemidef)
    (hlmi : (fullStateSteadyStateLMI nx nw m Am Bm Cm Qm s Kinf Pd Z).PosSemidef)
    (hyoung : (steadyStateYoungLMI δ Pd Z).PosSemidef) :
    (∀ (a : Fin nx ⊕ (Fin m × Fin nw)) (i : ny), s i = 0 → (Am * Kinf) a i = 0) ∧
      (Pd - filterRiccatiStepOfGain Am Bm Cm Qm (diagPseudoInv s) Kinf Pd).PosSemidef := by
  have hlmi' : (Matrix.fromBlocks (Pd - Bm * Qm * Bmᵀ)
      (Matrix.fromCols (Am * (1 - Kinf * Cm)) (Am * Kinf))
      (Matrix.fromRows (Am * (1 - Kinf * Cm))ᵀ (Am * Kinf)ᵀ)
      (Matrix.fromBlocks Z 0 0 (Matrix.diagonal s))).PosSemidef := by
    rwa [fullStateSteadyStateLMI_def, precisionDiag_def] at hlmi
  obtain ⟨-, hB₁Z, hzero, hschur⟩ :=
    posSemidef_sub_of_fromBlocks_three_posSemidef_diag hZ hs hlmi'
  have hdom := posSemidef_conj_symmPseudoInv_sub_conj_of_youngLMI
    hδ hPd.isHermitian.isSymm hZ ((steadyStateYoungLMI_iff_youngLMI δ Pd Z).mp hyoung) hB₁Z
  refine ⟨hzero, ?_⟩
  have heq : Pd - filterRiccatiStepOfGain Am Bm Cm Qm (diagPseudoInv s) Kinf Pd =
      (Pd - Bm * Qm * Bmᵀ -
        (Am * (1 - Kinf * Cm)) * symmPseudoInv Z hZ.1 * (Am * (1 - Kinf * Cm))ᵀ -
        (Am * Kinf) * diagPseudoInv s * (Am * Kinf)ᵀ) +
      ((Am * (1 - Kinf * Cm)) * symmPseudoInv Z hZ.1 * (Am * (1 - Kinf * Cm))ᵀ -
        (Am * (1 - Kinf * Cm)) * Pd * (Am * (1 - Kinf * Cm))ᵀ) := by
    rw [filterRiccatiStepOfGain_def, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    abel_nf
  rw [heq]
  exact hschur.add hdom

/-- Two-step (`m = 2`) non-vacuity witness: all hypotheses of
`fullStateSteadyStateLMI_feasible_trace_le` hold jointly on a concrete multi-rate system with
`nx = 1, nw = 1, m = 2, ny = Fin 2`. -/
theorem fullStateSteadyStateLMI_nonvacuous_twoStep :
    let nx := 1
    let nw := 1
    let m := 2
    let ny := Fin 2
    let Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ := 0
    let Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ :=
      augColoredInputMatrix nx nw m 1
    let Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ := 0
    let Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ := 1
    let s : ny → ℝ := fun _ ↦ 1
    let Kinf : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny ℝ := 0
    let Pd : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ := 1
    let Z : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ := 1
    let δ : ℝ := 1
    let γd : ℝ := 1
    Qm.PosSemidef ∧
      Pd.PosSemidef ∧
      Z.PosSemidef ∧
      0 < δ ∧
      (∀ i, 0 < s i) ∧
      Matrix.IsDetectable Am Cm ∧
      Matrix.IsStabilizable Am (Bm * matrixSqrt Qm) ∧
      (steadyStateCov nx nw m Pd).trace ≤ γd ∧
      (fullStateSteadyStateLMI nx nw m Am Bm Cm Qm s Kinf Pd Z).PosSemidef ∧
      (steadyStateYoungLMI δ Pd Z).PosSemidef := by
  intro nx nw m ny Am Bm Cm Qm s Kinf Pd Z δ γd
  obtain ⟨hdet, hstab⟩ :=
    isDetectable_and_isStabilizable_of_isSchurStable Bm Cm Qm
      (Matrix.isSchurStable_zero (n := Fin nx ⊕ (Fin m × Fin nw)))
  have hPd_tr : (steadyStateCov nx nw m Pd).trace ≤ γd := by
    rw [steadyStateCov_def]
    simp [nx, Pd, γd, stateMask_mul_transpose, Matrix.trace]
  have hlmi : (fullStateSteadyStateLMI nx nw m Am Bm Cm Qm s Kinf Pd Z).PosSemidef := by
    rw [fullStateSteadyStateLMI_def]
    have h11 : (Pd - Bm * Qm * Bmᵀ).PosSemidef := by
      have heq : Pd - Bm * Qm * Bmᵀ = Matrix.fromBlocks (1 : Matrix (Fin nx) (Fin nx) ℝ) 0 0 0 := by
        ext (a | a) (b | b) <;>
          simp [Pd, Bm, Qm, augColoredInputMatrix_def, Matrix.one_apply, eq_comm]
      rw [heq]
      exact posSemidef_fromBlocks_diag Matrix.PosSemidef.one Matrix.PosSemidef.zero
    have h22 : (Matrix.fromBlocks Z 0 0 (precisionDiag s)).PosSemidef :=
      (posDef_fromBlocks_diag Matrix.PosDef.one
        (posDef_precisionDiag fun _ ↦ zero_lt_one)).1.posSemidef
    have hcols : Matrix.fromCols (Am * (1 - Kinf * Cm)) (Am * Kinf) = 0 := by simp [Am]
    have hrows : Matrix.fromRows (Am * (1 - Kinf * Cm))ᵀ (Am * Kinf)ᵀ = 0 := by simp [Am]
    rw [hcols, hrows]
    exact posSemidef_fromBlocks_diag h11 h22
  have hyoung : (steadyStateYoungLMI δ Pd Z).PosSemidef := by
    rw [steadyStateYoungLMI_iff_youngLMI,
      youngLMI_iff zero_lt_one Matrix.isSymm_one Matrix.isSymm_one]
    have hzero : 2 • (1 : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ) -
        (δ • (Pd * Pd) + δ⁻¹ • (Z * Z)) = 0 := by
      ext (a | a) (b | b) <;> simp [δ, Pd, Z, two_smul]
    rw [hzero]
    exact Matrix.PosSemidef.zero
  exact ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one, Matrix.PosSemidef.one, zero_lt_one,
    fun _ ↦ zero_lt_one, hdet, hstab, hPd_tr, hlmi, hyoung⟩

end RepairedFullStateLMI

section RemarksAndScaling

/-- Remark 4 steady-state iteratively reweighted $l_1$ log-det descent: using regularized weights
`W_{j+1} = (S^*_m + ε I)⁻¹ = nextPrecisionWeights s ε` (`ε > 0`), any nonnegative iterate `s' ≥ 0`
reducing `reweightedL1Objective (fun i ↦ (s i + ε)⁻¹) s'` strictly or weakly decreases the concave
log-det sparsity surrogate `∑ i, Real.log (s' i + ε) ≤ ∑ i, Real.log (s i + ε)`. -/
theorem steadyState_reweightedL1_majorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i) {ε : ℝ} (hε : 0 < ε)
    (hle : (nextPrecisionWeights s ε * precisionDiag s').trace ≤
      (nextPrecisionWeights s ε * precisionDiag s).trace) :
    ∑ i, Real.log (s' i + ε) ≤ ∑ i, Real.log (s i + ε) := by
  rw [nextPrecisionWeights_def] at hle
  exact reweightedL1_logDet_majorization hs hs' hε hle

/-- Remark 5 non-contractive steady-state witness: there exist a detectable, stabilizable system
and target covariance `P^d_∞ ⪰ 0` such that the steady-state error satisfies `P_∞ ⪯ P^d_∞` and
`tr(M_x P_∞ M_xᵀ) ≤ γ_d`, yet `P^d_∞` is not contractive under `filterRiccatiStep`. -/
theorem noncontractive_steadyState_witness :
    let nx := 1
    let nw := 1
    let m := 1
    let ny := Fin 1
    let Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ :=
      Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 0
    let Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ :=
      augColoredInputMatrix nx nw m 1
    let Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ := 0
    let Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ := 1
    let Rm : Matrix ny ny ℝ := 1
    let Pd : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ :=
      Matrix.fromBlocks 1 0 0 ((2 : ℝ) • (1 : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ))
    let γd : ℝ := 1
    let Pinf := steadyStateFilterARE Am Bm Cm Qm Rm
    (Pd - Pinf).PosSemidef ∧
      (steadyStateCov nx nw m Pinf).trace ≤ γd ∧
      ¬ (Pd - filterRiccatiStep Am Bm Cm Qm Rm Pd).PosSemidef := by
  intro nx nw m ny Am Bm Cm Qm Rm Pd γd Pinf
  obtain ⟨-, -, -, hPinf_eq⟩ := nilpotentShift_steadyStateARE_one
  have hPinf_is_one : Pinf = 1 := hPinf_eq
  have hPinf_le : (Pd - Pinf).PosSemidef := by
    rw [hPinf_is_one]
    have hdiff : Pd - (1 : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ) =
        Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ) := by
      ext (a | a) (b | b) <;>
        simp [Pd, two_smul, Matrix.one_apply, eq_comm]
    rw [hdiff]
    exact posSemidef_fromBlocks_diag Matrix.PosSemidef.zero Matrix.PosSemidef.one
  have htr : (steadyStateCov nx nw m Pinf).trace ≤ γd := by
    rw [hPinf_is_one, steadyStateCov_def, Matrix.mul_one, stateMask_mul_transpose]
    simp [nx, γd, Matrix.trace]
  have hnot_contr : ¬ (Pd - filterRiccatiStep Am Bm Cm Qm Rm Pd).PosSemidef := by
    intro hcontr
    let x₀ : Fin nx ⊕ (Fin m × Fin nw) → ℝ := Sum.elim 1 0
    have hnonneg := hcontr.dotProduct_mulVec_nonneg x₀
    have hquad : star x₀ ⬝ᵥ ((Pd - filterRiccatiStep Am Bm Cm Qm Rm Pd) *ᵥ x₀) = -1 := by
      simp [nx, nw, m, x₀, Pd, filterRiccatiStep_def, augColoredInputMatrix_def, Am, Bm, Qm, Cm,
        dotProduct, Matrix.mulVec, Matrix.mul_apply, Fintype.sum_prod_type]
      norm_num
    rw [hquad] at hnonneg
    norm_num at hnonneg
  exact ⟨hPinf_le, htr, hnot_contr⟩

/-- Remark 5 precision-scaling conservativeness gap: if scaling the optimal noise covariance
`R^*_m = noiseCovOfPrecision s` by `ξ > 1` still satisfies `tr(M_x P_∞(ξ R^*_m) M_xᵀ) ≤ γ_d`, then
the scaled precision vector `ξ⁻¹ • s` induces `noiseCovOfPrecision (ξ⁻¹ • s) = ξ • R^*_m`,
preserves the steady-state error bound `≤ γ_d`, and strictly reduces total sensor precision
`tr(diag(ξ⁻¹ • s)) < tr(diag(s))` whenever at least one sensor has positive precision. -/
theorem conservative_scaling_gap (nx nw m : ℕ) {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ)
    {s : ny → ℝ} (hs : ∀ i, 0 ≤ s i) (hne : ∃ i, 0 < s i)
    {ξ γd : ℝ} (hξ : 1 < ξ)
    (hfeas : (steadyStateCov nx nw m
      (steadyStateFilterARE Am Bm Cm Qm (ξ • noiseCovOfPrecision s))).trace ≤ γd) :
    noiseCovOfPrecision (ξ⁻¹ • s) = ξ • noiseCovOfPrecision s ∧
      (steadyStateCov nx nw m
        (steadyStateFilterARE Am Bm Cm Qm (noiseCovOfPrecision (ξ⁻¹ • s)))).trace ≤ γd ∧
      (precisionDiag (ξ⁻¹ • s)).trace < (precisionDiag s).trace := by
  have hξ_pos : 0 < ξ := zero_lt_one.trans hξ
  have hs' : ∀ i, 0 ≤ (ξ⁻¹ • s) i := fun i ↦
    mul_nonneg (inv_nonneg.mpr hξ_pos.le) (hs i)
  have hcov : noiseCovOfPrecision (ξ⁻¹ • s) = ξ • noiseCovOfPrecision s := by
    ext i j
    simp only [noiseCovOfPrecision_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    split_ifs with hij
    · rw [mul_inv, inv_inv]
    · simp
  refine ⟨hcov, by rwa [hcov], ?_⟩
  rw [trace_precisionDiag_eq_l1 hs', trace_precisionDiag_eq_l1 hs]
  simp only [abs_of_nonneg (hs' _), abs_of_nonneg (hs _)]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ?_
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left (hs i) (inv_le_one_of_one_le₀ hξ.le)
  · obtain ⟨i₀, hi₀⟩ := hne
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_lt_of_lt_one_left hi₀ (inv_lt_one_of_one_lt₀ hξ)

/-- Default initial lower scaling factor `ξ_min = 0` in Algorithm 1. -/
def defaultScalingMin : ℝ := 0

/-- Definitional unfolding of `defaultScalingMin`. -/
lemma defaultScalingMin_def : defaultScalingMin = 0 := by unfold defaultScalingMin; rfl

/-- Default initial upper scaling factor `ξ_max = 10³` in Algorithm 1. -/
def defaultScalingMax : ℝ := 1000

/-- Definitional unfolding of `defaultScalingMax`. -/
lemma defaultScalingMax_def : defaultScalingMax = 1000 := by unfold defaultScalingMax; rfl

/-- Default iteration count `MAXITER = 100` in Algorithm 1. -/
def defaultScalingMaxIter : ℕ := 100

/-- Definitional unfolding of `defaultScalingMaxIter`. -/
lemma defaultScalingMaxIter_def : defaultScalingMaxIter = 100 := by
  unfold defaultScalingMaxIter
  rfl

/-- Single bisection iteration of Algorithm 1:
tests `feasible` at the midpoint `(bounds.1 + bounds.2) / 2` and updates either the lower or
upper bracket. -/
noncomputable def scalingBisectionStep (feasible : ℝ → Prop) (bounds : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if feasible ((bounds.1 + bounds.2) / 2) then
    ((bounds.1 + bounds.2) / 2, bounds.2)
  else
    (bounds.1, (bounds.1 + bounds.2) / 2)

/-- Definitional unfolding of `scalingBisectionStep`. -/
lemma scalingBisectionStep_def (feasible : ℝ → Prop) (bounds : ℝ × ℝ) :
    scalingBisectionStep feasible bounds =
      @ite _ (feasible ((bounds.1 + bounds.2) / 2)) (Classical.propDecidable _)
        ((bounds.1 + bounds.2) / 2, bounds.2)
        (bounds.1, (bounds.1 + bounds.2) / 2) := by
  classical
  unfold scalingBisectionStep
  congr

/-- Update rule for `scalingBisectionStep` when the midpoint is feasible. -/
lemma scalingBisectionStep_eq_of_feasible {feasible : ℝ → Prop} {bounds : ℝ × ℝ}
    (h : feasible ((bounds.1 + bounds.2) / 2)) :
    scalingBisectionStep feasible bounds = ((bounds.1 + bounds.2) / 2, bounds.2) := by
  classical
  unfold scalingBisectionStep
  simp [h]

/-- Update rule for `scalingBisectionStep` when the midpoint is infeasible. -/
lemma scalingBisectionStep_eq_of_not_feasible {feasible : ℝ → Prop} {bounds : ℝ × ℝ}
    (h : ¬ feasible ((bounds.1 + bounds.2) / 2)) :
    scalingBisectionStep feasible bounds = (bounds.1, (bounds.1 + bounds.2) / 2) := by
  classical
  unfold scalingBisectionStep
  simp [h]

/-- `iters`-step bisection loop of Algorithm 1 initialized at
`(ξ_min, ξ_max)`. -/
noncomputable def scalingBisection (feasible : ℝ → Prop) (ξ_min ξ_max : ℝ) : ℕ → ℝ × ℝ
  | 0 => (ξ_min, ξ_max)
  | k + 1 => scalingBisectionStep feasible (scalingBisection feasible ξ_min ξ_max k)

/-- Definitional recursor form of `scalingBisection`. -/
lemma scalingBisection_def (feasible : ℝ → Prop) (ξ_min ξ_max : ℝ) (iters : ℕ) :
    scalingBisection feasible ξ_min ξ_max iters =
      @Nat.rec (fun _ ↦ ℝ × ℝ) (ξ_min, ξ_max)
        (fun _ acc ↦ scalingBisectionStep feasible acc) iters := by
  induction iters with
  | zero => unfold scalingBisection; rfl
  | succ k ih =>
    conv_lhs => unfold scalingBisection
    exact congrArg (scalingBisectionStep feasible) ih

/-- Initial bracket `scalingBisection feasible ξ_min ξ_max 0 = (ξ_min, ξ_max)`. -/
@[simp, grind =] lemma scalingBisection_zero (feasible : ℝ → Prop) (ξ_min ξ_max : ℝ) :
    scalingBisection feasible ξ_min ξ_max 0 = (ξ_min, ξ_max) := by
  unfold scalingBisection
  rfl

/-- Step recurrence for `scalingBisection`. -/
@[simp, grind =] lemma scalingBisection_succ (feasible : ℝ → Prop) (ξ_min ξ_max : ℝ) (k : ℕ) :
    scalingBisection feasible ξ_min ξ_max (k + 1) =
      scalingBisectionStep feasible (scalingBisection feasible ξ_min ξ_max k) := by
  conv_lhs => unfold scalingBisection

/-- Correctness invariant of Algorithm 1: whenever `feasible` is antitone
on `(0, ∞)` and `0 < lo ≤ hi` brackets a sign change (`feasible lo` and `¬ feasible hi`), after
`k` bisection steps `(lo_k, hi_k)` remains nested in `[lo, hi]`, certifies `feasible x` on all of
`[lo, lo_k]` while preserving `¬ feasible hi_k`, and shrinks the bracket width to
`(hi - lo) / 2 ^ k`. -/
theorem scalingBisection_invariant (feasible : ℝ → Prop)
    (hanti : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → feasible y → feasible x)
    {lo hi : ℝ} (hlo_pos : 0 < lo) (hlohi : lo ≤ hi)
    (hflo : feasible lo) (hfhi : ¬ feasible hi) (k : ℕ) :
    let b := scalingBisection feasible lo hi k
    lo ≤ b.1 ∧ 0 < b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ hi ∧
      b.2 - b.1 = (hi - lo) / 2 ^ k ∧
      feasible b.1 ∧ (∀ x, lo ≤ x → x ≤ b.1 → feasible x) ∧ ¬ feasible b.2 := by
  induction k with
  | zero =>
    simp only [scalingBisection_zero]
    refine ⟨le_rfl, hlo_pos, hlohi, le_rfl, by simp, hflo, fun x h1 h2 ↦ ?_, hfhi⟩
    obtain rfl : x = lo := le_antisymm h2 h1
    exact hflo
  | succ k ih =>
    obtain ⟨hlo_le, hb1_pos, h12, hhi_le, hwidth, hf1, hall1, hnf2⟩ := ih
    set b := scalingBisection feasible lo hi k
    set mid := (b.1 + b.2) / 2
    rw [scalingBisection_succ]
    by_cases hfmid : feasible mid
    · rw [scalingBisectionStep_eq_of_feasible hfmid]
      refine ⟨by linarith, by linarith, by linarith, hhi_le, ?_, hfmid,
        fun x h1 h2 ↦ hanti (lt_of_lt_of_le hlo_pos h1) h2 hfmid, hnf2⟩
      have hmid_diff : b.2 - mid = (b.2 - b.1) / 2 := by
        dsimp only [mid]
        ring
      rw [hmid_diff, hwidth, pow_succ]
      ring
    · rw [scalingBisectionStep_eq_of_not_feasible hfmid]
      refine ⟨hlo_le, hb1_pos, by linarith, by linarith, ?_, hf1, hall1, hfmid⟩
      have hmid_diff : mid - b.1 = (b.2 - b.1) / 2 := by
        dsimp only [mid]
        ring
      rw [hmid_diff, hwidth, pow_succ]
      ring

/-- Antitonicity of the steady-state estimation error predicate
`ξ ↦ tr(M_x P_∞(ξ R^*_m) M_xᵀ) ≤ γ_d` on `(0, ∞)` under detectability and stabilizability,
supplying the monotonicity hypothesis of `scalingBisection_invariant`. -/
theorem steadyStateTrace_feasible_antitone (nx nw m : ℕ) {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (Am : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (Bm : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (Cm : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    {Qm : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ} {R : Matrix ny ny ℝ}
    (hQm : Qm.PosSemidef) (hR : R.PosDef)
    (hdet : Matrix.IsDetectable Am Cm)
    (hstab : Matrix.IsStabilizable Am (Bm * matrixSqrt Qm))
    (γd : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : (steadyStateCov nx nw m (steadyStateFilterARE Am Bm Cm Qm (y • R))).trace ≤ γd) :
    (steadyStateCov nx nw m (steadyStateFilterARE Am Bm Cm Qm (x • R))).trace ≤ γd :=
  (trace_steadyStateCov_smul_mono Am Bm Cm hQm hR hdet hstab hx hxy).trans hy

end RemarksAndScaling

end Papers.arxiv_2106_06906
