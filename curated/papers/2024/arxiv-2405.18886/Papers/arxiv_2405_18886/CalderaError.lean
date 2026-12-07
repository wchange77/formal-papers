module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Naomi Sagan, Varun
   Srivastava, Andrea J. Goldsmith, Mert Pilanci, "Compressing Large Language Models using Low
   Rank and Low Precision Decomposition", arXiv:2405.18886 (v1),
   https://arxiv.org/abs/2405.18886. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18886.LDLQMarchenkoPastur
public import Papers.arxiv_2405_18886.LPLRFactorize
public import Papers.arxiv_2405_18886.Quantizer
public import Papers.arxiv_2405_18886.RankConstrainedRegression
public import Papers.arxiv_2405_18886.SpectralBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.SingularValues

/-!
# CALDERA Decomposition Algorithm, Formal Error Analysis, and Bit-Budget Regimes

Formalizes the outer alternating low-precision + low-rank decomposition algorithm (`caldera`),
the LoRA fine-tuning factor split (`loraSplitFactors`), the finite-dimensional and positive-definite
Hessian approximation error theorems for `CALDERA` (`caldera_formal_approx_error_le`,
`caldera_formal_approx_error_le_posDef`), the comparison against vanilla `LDLQ` (`QuIP`,
`caldera_lt_quip_bound_of_lt`, `caldera_expected_error_lt_quip`), the Marchenko–Pastur asymptotic
error bounds (`caldera_mp_asymptotic_bound_universal`, `caldera_mp_asymptotic_bound_unit_aspect`,
`caldera_informal_mp_bound_unit_aspect`), the average low-rank bit-budget identity
(`avg_lowRank_bit_budget_eq`), the backbone vs. rank tradeoff regimes
(`caldera_regime_one_le_two_eps`, `caldera_regime_two_le_two_eps`, and
`not_caldera_regime_two_literal_exponent`), and a joint non-vacuity witness on `2 × 2` matrices
(`exists_caldera_nonvacuous_witness_fin_two`) for `arXiv:2405.18886v1`
(`main.tex`).
-/

public section
noncomputable section

namespace Papers.arxiv_2405_18886

open Matrix MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal

/-! ### 1. Outer Alternating `CALDERA` Loop and LoRA Rank-`r` Factor Split -/

/-- Dynamic range `σ_0(X * Aᵀ)` used by the primary factor quantizer in `LPLRFactorize`. -/
def lplrDynamicRangeL {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ) :
    ℝ := (toEuclideanLin (X * Aᵀ)).singularValues 0
theorem lplrDynamicRangeL_def {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) :
    lplrDynamicRangeL A X = (toEuclideanLin (X * Aᵀ)).singularValues 0 := by rfl

/-- Dynamic range `2 * σ_0 / (σ_{k-1} * √(m * λ_min(rowGram X)))` (`0` when `m = 0`). -/
def lplrDynamicRangeR {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (k : ℕ) : ℝ :=
  if hm : 0 < m then 2 * (toEuclideanLin (X * Aᵀ)).singularValues 0 /
    ((toEuclideanLin (X * Aᵀ)).singularValues (k - 1) *
      Real.sqrt ((m : ℝ) * (posSemidef_rowGram X).isHermitian.eigenvalues₀
        ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) else 0
theorem lplrDynamicRangeR_def {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) :
    lplrDynamicRangeR A X k = if hm : 0 < m then 2 * (toEuclideanLin (X * Aᵀ)).singularValues 0 /
      ((toEuclideanLin (X * Aᵀ)).singularValues (k - 1) *
        Real.sqrt ((m : ℝ) * (posSemidef_rowGram X).isHermitian.eigenvalues₀
          ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) else 0 := by rfl

/-- Unfolding `lplrDynamicRangeR` when `0 < m`. -/
theorem lplrDynamicRangeR_of_pos {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (hm : 0 < m) (k : ℕ) :
    lplrDynamicRangeR A X k = 2 * (toEuclideanLin (X * Aᵀ)).singularValues 0 /
      ((toEuclideanLin (X * Aᵀ)).singularValues (k - 1) *
        Real.sqrt ((m : ℝ) * (posSemidef_rowGram X).isHermitian.eigenvalues₀
          ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) := by
  rw [lplrDynamicRangeR_def]; split_ifs; rfl
/-- Nonnegativity of `lplrDynamicRangeL` and `lplrDynamicRangeR`. -/
theorem lplrDynamicRange_nonneg {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) :
    0 ≤ lplrDynamicRangeL A X ∧ 0 ≤ lplrDynamicRangeR A X k := by
  refine ⟨(toEuclideanLin (X * Aᵀ)).singularValues_nonneg 0, ?_⟩
  rw [lplrDynamicRangeR_def]; split_ifs
  · exact div_nonneg (mul_nonneg zero_le_two ((toEuclideanLin (X * Aᵀ)).singularValues_nonneg 0))
      (mul_nonneg ((toEuclideanLin (X * Aᵀ)).singularValues_nonneg _) (Real.sqrt_nonneg _))
  · exact le_rfl
/-- Dither sample tuple for one outer `CALDERA` iteration. -/
abbrev CalderaStepDither (n d k T_in : ℕ) :=
  Matrix (Fin n) (Fin d) ℝ × ((Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) ×
    (Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ))
/-- Output matrix triple `(Q, (L, R))` of a `CALDERA` decomposition. -/
abbrev CalderaDecomp (n d k : ℕ) :=
  Matrix (Fin n) (Fin d) ℝ × (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ)
/-- Product probability measure over one outer `CALDERA` iteration. -/
def calderaStepMeasure (n d k T_in : ℕ) : Measure (CalderaStepDither n d k T_in) :=
  (uniformMatrixMeasure (Fin n) (Fin d)).prod (lplrDitherMeasure n d k T_in)
theorem calderaStepMeasure_def (n d k T_in : ℕ) : calderaStepMeasure n d k T_in =
    (uniformMatrixMeasure (Fin n) (Fin d)).prod (lplrDitherMeasure n d k T_in) := by rfl
instance instIsProbabilityMeasureCalderaStepMeasure (n d k T_in : ℕ) :
    IsProbabilityMeasure (calderaStepMeasure n d k T_in) := by
  rw [calderaStepMeasure_def]; infer_instance
/-- Product probability measure over `T_out` independent outer `CALDERA` iterations. -/
def calderaDitherMeasure (n d k T_out T_in : ℕ) :
    Measure (Fin T_out → CalderaStepDither n d k T_in) :=
  Measure.pi fun _ : Fin T_out ↦ calderaStepMeasure n d k T_in
theorem calderaDitherMeasure_def (n d k T_out T_in : ℕ) : calderaDitherMeasure n d k T_out T_in =
    Measure.pi fun _ : Fin T_out ↦ calderaStepMeasure n d k T_in := by rfl
instance instIsProbabilityMeasureCalderaDitherMeasure (n d k T_out T_in : ℕ) :
    IsProbabilityMeasure (calderaDitherMeasure n d k T_out T_in) := by
  rw [calderaDitherMeasure_def]; infer_instance
/-- First outer iteration of `CALDERA` starting from `L_0 = 0, R_0 = 0`. -/
def calderaIterOne {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ)
    (s : CalderaStepDither n d k T_in) : CalderaDecomp n d k :=
  let Q_1 := ldlqQuantize R_Q B_Q W M s.1; let A_1 := W - Q_1
  (Q_1, lplrFactorize A_1 X k (lplrDynamicRangeL A_1 X) B_L
    (lplrDynamicRangeR A_1 X k) B_R T_in s.2.1.1 s.2.1.2 s.2.2)
theorem calderaIterOne_def {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (R_Q : ℝ)
    (B_Q B_L B_R T_in : ℕ) (s : CalderaStepDither n d k T_in) :
    calderaIterOne W X M k R_Q B_Q B_L B_R T_in s =
      (let Q_1 := ldlqQuantize R_Q B_Q W M s.1; let A_1 := W - Q_1
       (Q_1, lplrFactorize A_1 X k (lplrDynamicRangeL A_1 X) B_L
         (lplrDynamicRangeR A_1 X k) B_R T_in s.2.1.1 s.2.1.2 s.2.2)) := by rfl
/-- One outer alternating step of `CALDERA` with `MinError` best-iterate tracking. -/
def calderaOuterStep {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ)
    (state : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) × CalderaDecomp n d k)
    (s : CalderaStepDither n d k T_in) :
    (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) × CalderaDecomp n d k :=
  let Q_next := ldlqQuantize R_Q B_Q (W - state.1.1 * state.1.2) M s.1; let A_next := W - Q_next
  let LR_next := lplrFactorize A_next X k (lplrDynamicRangeL A_next X) B_L
    (lplrDynamicRangeR A_next X k) B_R T_in s.2.1.1 s.2.1.2 s.2.2
  (LR_next, if calderaObjective W X Q_next LR_next.1 LR_next.2 <
      calderaObjective W X state.2.1 state.2.2.1 state.2.2.2 then (Q_next, LR_next) else state.2)
theorem calderaOuterStep_def {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ)
    (state : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) × CalderaDecomp n d k)
    (s : CalderaStepDither n d k T_in) :
    calderaOuterStep W X M R_Q B_Q B_L B_R T_in state s =
      (let Q_next := ldlqQuantize R_Q B_Q (W - state.1.1 * state.1.2) M s.1
       let A_next := W - Q_next
       let LR_next := lplrFactorize A_next X k (lplrDynamicRangeL A_next X) B_L
         (lplrDynamicRangeR A_next X k) B_R T_in s.2.1.1 s.2.1.2 s.2.2
       (LR_next, if calderaObjective W X Q_next LR_next.1 LR_next.2 <
           calderaObjective W X state.2.1 state.2.2.1 state.2.2.2
         then (Q_next, LR_next) else state.2)) := by rfl
/-- Iterated execution of `T` outer `calderaOuterStep` updates. -/
def calderaRunOuter {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ) : (T : ℕ) →
    ((Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) × CalderaDecomp n d k) →
    (Fin T → CalderaStepDither n d k T_in) →
    (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) × CalderaDecomp n d k
  | 0, state, _ => state
  | T + 1, state, ω => calderaRunOuter W X M R_Q B_Q B_L B_R T_in T
      (calderaOuterStep W X M R_Q B_Q B_L B_R T_in state (ω 0)) (fun i ↦ ω i.succ)
/-- Complete `CALDERA` alternating low-precision + low-rank decomposition algorithm: starts at
`L_0 = 0, R_0 = 0`, executes `T_out` outer iterations of `ldlqQuantize` and `lplrFactorize` with
`MinError` tracking (`(0, (0, 0))` if `T_out = 0`), and returns `(Q_best, (L_best, R_best))`. -/
def caldera {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (R_Q : ℝ) (B_Q B_L B_R : ℕ) :
    (T_out : ℕ) → (T_in : ℕ) → (Fin T_out → CalderaStepDither n d k T_in) → CalderaDecomp n d k
  | 0, _, _ => (0, (0, 0))
  | T + 1, T_in, ω =>
      let init := calderaIterOne W X M k R_Q B_Q B_L B_R T_in (ω 0)
      (calderaRunOuter W X M R_Q B_Q B_L B_R T_in T (init.2, init) (fun i ↦ ω i.succ)).2
@[simp, grind =] theorem caldera_zero {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (R_Q : ℝ)
    (B_Q B_L B_R T_in : ℕ) (ω : Fin 0 → CalderaStepDither n d k T_in) :
    caldera W X M k R_Q B_Q B_L B_R 0 T_in ω = (0, (0, 0)) := by rfl
@[simp, grind =] theorem caldera_one {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (R_Q : ℝ)
    (B_Q B_L B_R T_in : ℕ) (ω : Fin 1 → CalderaStepDither n d k T_in) :
    caldera W X M k R_Q B_Q B_L B_R 1 T_in ω =
      calderaIterOne W X M k R_Q B_Q B_L B_R T_in (ω 0) := by rfl
theorem caldera_succ {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (R_Q : ℝ) (B_Q B_L B_R T T_in : ℕ)
    (ω : Fin (T + 1) → CalderaStepDither n d k T_in) :
    caldera W X M k R_Q B_Q B_L B_R (T + 1) T_in ω =
      (let init := calderaIterOne W X M k R_Q B_Q B_L B_R T_in (ω 0)
       (calderaRunOuter W X M R_Q B_Q B_L B_R T_in T (init.2, init) (fun i ↦ ω i.succ)).2) := by rfl
private lemma calderaRunOuter_objective_le {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ) :
    ∀ (T : ℕ) (state : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) × CalderaDecomp n d k)
      (ω : Fin T → CalderaStepDither n d k T_in),
      let out := (calderaRunOuter W X M R_Q B_Q B_L B_R T_in T state ω).2
      calderaObjective W X out.1 out.2.1 out.2.2 ≤
        calderaObjective W X state.2.1 state.2.2.1 state.2.2.2
  | 0, _, _ => le_rfl
  | T + 1, _, _ => (calderaRunOuter_objective_le W X M R_Q B_Q B_L B_R T_in T _ _).trans <| by
      rw [calderaOuterStep_def]; dsimp only; split_ifs with hlt; exacts [hlt.le, le_rfl]
/-- Best-iterate tracking guarantees `calderaObjective ≤ calderaIterOne` for all `1 ≤ T_out`. -/
theorem calderaObjective_caldera_le_iterOne {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (R_Q : ℝ)
    (B_Q B_L B_R : ℕ) {T_out : ℕ} (hT : 1 ≤ T_out) (T_in : ℕ)
    (ω : Fin T_out → CalderaStepDither n d k T_in) :
    let out := caldera W X M k R_Q B_Q B_L B_R T_out T_in ω
    let iter1 := calderaIterOne W X M k R_Q B_Q B_L B_R T_in (ω ⟨0, hT⟩)
    calderaObjective W X out.1 out.2.1 out.2.2 ≤
      calderaObjective W X iter1.1 iter1.2.1 iter1.2.2 := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le' hT
  exact calderaRunOuter_objective_le W X M R_Q B_Q B_L B_R T_in T _ _
/-- Every low-rank factor pair `(L, R)` returned by `caldera` satisfies `(L * R).rank ≤ k`. -/
theorem caldera_rank_le {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (R_Q : ℝ) (B_Q B_L B_R T_out T_in : ℕ)
    (ω : Fin T_out → CalderaStepDither n d k T_in) :
    let out := caldera W X M k R_Q B_Q B_L B_R T_out T_in ω; (out.2.1 * out.2.2).rank ≤ k :=
  (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin k))
private lemma calderaRunOuter_fst_mem_codebook {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) {R_Q : ℝ} {B_Q : ℕ} (hRQ : 0 ≤ R_Q) (hBQ : 1 ≤ B_Q)
    (B_L B_R T_in : ℕ) :
    ∀ (T : ℕ) (state : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) × CalderaDecomp n d k)
      (ω : Fin T → CalderaStepDither n d k T_in),
      IsMatrixInCodebook (quantizerCodebook R_Q B_Q) state.2.1 →
      IsMatrixInCodebook (quantizerCodebook R_Q B_Q)
        (calderaRunOuter W X M R_Q B_Q B_L B_R T_in T state ω).2.1
  | 0, _, _, hQ => hQ
  | T + 1, _, _, hQ => calderaRunOuter_fst_mem_codebook W X hM hRQ hBQ B_L B_R T_in T _ _ <| by
      rw [calderaOuterStep_def]; dsimp only; split_ifs
      exacts [ldlqQuantize_mem_codebook hRQ hBQ _ hM _, hQ]
/-- For `1 ≤ T_out`, `0 ≤ R_Q`, `1 ≤ B_Q`, and strictly upper-triangular `M`, `Q_best` belongs
entrywise to `quantizerCodebook R_Q B_Q`. -/
theorem caldera_fst_mem_codebook {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (k : ℕ) {R_Q : ℝ} {B_Q : ℕ} (hRQ : 0 ≤ R_Q)
    (hBQ : 1 ≤ B_Q) (B_L B_R : ℕ) {T_out : ℕ} (hT : 1 ≤ T_out) (T_in : ℕ)
    (ω : Fin T_out → CalderaStepDither n d k T_in) :
    IsMatrixInCodebook (quantizerCodebook R_Q B_Q)
      (caldera W X M k R_Q B_Q B_L B_R T_out T_in ω).1 := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le' hT
  exact calderaRunOuter_fst_mem_codebook W X hM hRQ hBQ B_L B_R T_in T _ _
    (ldlqQuantize_mem_codebook hRQ hBQ W hM (ω 0).1)
private lemma lplrFactorize_exists_codebook {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) {R_L : ℝ} {B_L : ℕ} {R_R : ℝ} {B_R : ℕ}
    (hRL : 0 ≤ R_L) (hBL : 1 ≤ B_L) (hRR : 0 ≤ R_R) (hBR : 1 ≤ B_R) (T_in : ℕ)
    (u : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) ×
      (Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ)) :
    let out := lplrFactorize A X k R_L B_L R_R B_R T_in u.1.1 u.1.2 u.2
    ∃ R_L' ≥ 0, ∃ R_R' ≥ 0, IsMatrixInCodebook (quantizerCodebook R_L' B_L) out.1 ∧
      IsMatrixInCodebook (quantizerCodebook R_R' B_R) out.2 := by
  dsimp only
  by_cases hunsat : IsMatrixUnsaturated R_L (lplrPrimaryFactor A X k) ∧
      IsMatrixUnsaturated R_R (rightFactorUpdate A (scaledHessian X)
        (ditheredMatrixQuantize R_L B_L (lplrPrimaryFactor A X k) u.1.1))
  · exact ⟨R_L, hRL, R_R, hRR, lplrFactorize_mem_codebook_of_unsaturated A X k hRL hBL hRR hBR
      T_in u.1.1 u.1.2 u.2 hunsat.1 hunsat.2⟩
  · rw [show lplrFactorize A X k R_L B_L R_R B_R T_in u.1.1 u.1.2 u.2 = (0, 0) by
      rw [lplrFactorize_def]; dsimp only; split_ifs; rfl]
    exact ⟨0, le_rfl, 0, le_rfl,
      isMatrixInCodebook_zero (by simpa using quantizerGridPoint_mem_codebook 0 B_L 0),
      isMatrixInCodebook_zero (by simpa using quantizerGridPoint_mem_codebook 0 B_R 0)⟩
private lemma calderaRunOuter_factors_mem_codebook {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (R_Q : ℝ) (B_Q : ℕ)
    {B_L B_R : ℕ} (hBL : 1 ≤ B_L) (hBR : 1 ≤ B_R) (T_in : ℕ) :
    ∀ (T : ℕ) (state : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) × CalderaDecomp n d k)
      (ω : Fin T → CalderaStepDither n d k T_in),
      (∃ R_L' ≥ 0, ∃ R_R' ≥ 0, IsMatrixInCodebook (quantizerCodebook R_L' B_L) state.2.2.1 ∧
        IsMatrixInCodebook (quantizerCodebook R_R' B_R) state.2.2.2) →
      let out := (calderaRunOuter W X M R_Q B_Q B_L B_R T_in T state ω).2.2
      ∃ R_L' ≥ 0, ∃ R_R' ≥ 0, IsMatrixInCodebook (quantizerCodebook R_L' B_L) out.1 ∧
        IsMatrixInCodebook (quantizerCodebook R_R' B_R) out.2
  | 0, _, _, hLR => hLR
  | T + 1, state, ω, hLR =>
      calderaRunOuter_factors_mem_codebook W X M R_Q B_Q hBL hBR T_in T _ _ <| by
        rw [calderaOuterStep_def]; dsimp only; split_ifs
        · let A_next := W - ldlqQuantize R_Q B_Q (W - state.1.1 * state.1.2) M (ω 0).1
          obtain ⟨hRL, hRR⟩ := lplrDynamicRange_nonneg A_next X k
          exact lplrFactorize_exists_codebook A_next X k hRL hBL hRR hBR T_in (ω 0).2
        · exact hLR

/-- For `1 ≤ T_out`, `1 ≤ B_L`, and `1 ≤ B_R`, `(L_best, R_best)` belong entrywise to uniform
`B_L`-bit and `B_R`-bit quantizer codebooks. -/
theorem caldera_factors_mem_codebook {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (R_Q : ℝ) (B_Q : ℕ)
    {B_L B_R : ℕ} (hBL : 1 ≤ B_L) (hBR : 1 ≤ B_R) {T_out : ℕ} (hT : 1 ≤ T_out) (T_in : ℕ)
    (ω : Fin T_out → CalderaStepDither n d k T_in) :
    let out := caldera W X M k R_Q B_Q B_L B_R T_out T_in ω
    ∃ R_L' ≥ 0, ∃ R_R' ≥ 0, IsMatrixInCodebook (quantizerCodebook R_L' B_L) out.2.1 ∧
      IsMatrixInCodebook (quantizerCodebook R_R' B_R) out.2.2 := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le' hT
  let A_1 := W - ldlqQuantize R_Q B_Q W M (ω 0).1
  obtain ⟨hRL, hRR⟩ := lplrDynamicRange_nonneg A_1 X k
  exact calderaRunOuter_factors_mem_codebook W X M R_Q B_Q hBL hBR T_in T _ _
    (lplrFactorize_exists_codebook A_1 X k hRL hBL hRR hBR T_in (ω 0).2)
private instance instMeasurableSingletonMatrixLocal (p q : ℕ) :
    MeasurableSingletonClass (Matrix (Fin p) (Fin q) ℝ) :=
  ⟨fun M ↦ by
    rw [show ({M} : Set (Matrix (Fin p) (Fin q) ℝ)) = ⋂ i : Fin p, ⋂ j : Fin q,
      (fun N : Matrix (Fin p) (Fin q) ℝ ↦ N i j) ⁻¹' {M i j} by ext N; simp [← Matrix.ext_iff]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      Matrix.measurable_apply (measurableSet_singleton (M i j))⟩
private lemma measurable_uncurry_of_finite_range_local {Ω₁ Ω₂ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] {f : Ω₁ → α} (hf : Measurable f) (hfin : (Set.range f).Finite)
    {g : α → Ω₂ → β} (hg : ∀ a, Measurable (g a)) :
    Measurable fun p : Ω₁ × Ω₂ ↦ g (f p.1) p.2 := fun t ht ↦ by
  rw [show (fun p : Ω₁ × Ω₂ ↦ g (f p.1) p.2) ⁻¹' t =
      ⋃ a ∈ Set.range f, (f ⁻¹' {a}) ×ˢ (g a ⁻¹' t) by
    ext ⟨ω₁, ω₂⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨f ω₁, ⟨ω₁, rfl⟩, rfl, h⟩, fun ⟨a, _, ha, h⟩ ↦ ha ▸ h⟩]
  exact MeasurableSet.biUnion hfin.countable fun a _ ↦
    (hf (measurableSet_singleton a)).prod (hg a ht)
private lemma measurable_comp_of_finite_range_local {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {f : Ω → α} (hf : Measurable f) (hfin : (Set.range f).Finite) (g : α → β) :
    Measurable fun ω ↦ g (f ω) :=
  (measurable_uncurry_of_finite_range_local hf hfin (Ω₂ := Unit) (g := fun a _ ↦ g a)
    fun _ ↦ measurable_const).comp (measurable_id.prodMk (measurable_const (a := ())))
private lemma integrable_comp_of_finite_range_local {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → α} (hf : Measurable f)
    (hfin : (Set.range f).Finite) (g : α → ℝ) : Integrable (fun ω ↦ g (f ω)) μ := by
  obtain ⟨C, hC⟩ := (hfin.image fun a ↦ |g a|).bddAbove
  exact Integrable.of_bound (measurable_comp_of_finite_range_local hf hfin g).aestronglyMeasurable C
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ⟨f ω, ⟨ω, rfl⟩, rfl⟩)
private def ldlqCodebookMatrixSet (R_Q : ℝ) (B_Q : ℕ) (n d : ℕ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  Matrix.of '' (Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin d ↦
    ((insert (0 : ℝ) (quantizerCodebook R_Q B_Q) : Finset ℝ) : Set ℝ))
private lemma finite_ldlqCodebookMatrixSet (R_Q : ℝ) (B_Q : ℕ) (n d : ℕ) :
    (ldlqCodebookMatrixSet R_Q B_Q n d).Finite :=
  (Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Finset.finite_toSet _).image Matrix.of
private lemma ldlqQuantize_mem_ldlqCodebookMatrixSet {n d : ℕ} (R_Q : ℝ) (B_Q : ℕ)
    (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (U : Matrix (Fin n) (Fin d) ℝ) :
    ldlqQuantize R_Q B_Q W M U ∈ ldlqCodebookMatrixSet R_Q B_Q n d := by
  rw [ldlqQuantize_eq_fixed_point R_Q B_Q W hM U]
  refine ⟨fun i j ↦ ditheredScalarQuantize R_Q B_Q (ldlqInput R_Q B_Q W M U i j) (U i j),
    fun i _ j _ ↦ ?_, (ditheredMatrixQuantize_def R_Q B_Q _ U).symm⟩
  dsimp only; rw [Finset.mem_coe, Finset.mem_insert]
  by_cases hRB : R_Q ≤ 0 ∨ B_Q = 0
  · exact Or.inl (by rw [ditheredScalarQuantize_def]; split_ifs; rfl)
  · push Not at hRB; exact Or.inr (ditheredScalarQuantize_mem_codebook hRB.1.le (by omega) _ _)
private lemma range_ldlqQuantize_finite {n d : ℕ} (R_Q : ℝ) (B_Q : ℕ)
    (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) : (Set.range (ldlqQuantize R_Q B_Q W M)).Finite :=
  (finite_ldlqCodebookMatrixSet R_Q B_Q n d).subset fun _ ⟨U, hU⟩ ↦
    hU ▸ ldlqQuantize_mem_ldlqCodebookMatrixSet R_Q B_Q W hM U
private def calderaDecompPool {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ) :
    Set (CalderaDecomp n d k) :=
  insert (0, (0, 0)) (⋃ Q ∈ ldlqCodebookMatrixSet R_Q B_Q n d, ({Q} : Set _) ×ˢ
    Set.range fun u : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) ×
        (Fin T_in → Matrix (Fin k) (Fin d) ℝ × Matrix (Fin n) (Fin k) ℝ) ↦
      lplrFactorize (W - Q) X k (lplrDynamicRangeL (W - Q) X) B_L
        (lplrDynamicRangeR (W - Q) X k) B_R T_in u.1.1 u.1.2 u.2)
private lemma finite_calderaDecompPool {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (k : ℕ) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ) :
    (calderaDecompPool W X k R_Q B_Q B_L B_R T_in).Finite :=
  ((finite_ldlqCodebookMatrixSet R_Q B_Q n d).biUnion fun Q _ ↦ (Set.finite_singleton Q).prod
    (lplrFactorize_range_finite (W - Q) X k _ B_L _ B_R T_in)).insert (0, (0, 0))
private def calderaStepDecomp {n d m : ℕ} (W W' : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (R_Q : ℝ)
    (B_Q B_L B_R T_in : ℕ) (s : CalderaStepDither n d k T_in) : CalderaDecomp n d k :=
  let Q := ldlqQuantize R_Q B_Q W' M s.1; let A := W - Q
  (Q, lplrFactorize A X k (lplrDynamicRangeL A X) B_L
    (lplrDynamicRangeR A X k) B_R T_in s.2.1.1 s.2.1.2 s.2.2)
private lemma calderaStepDecomp_mem_pool {n d m : ℕ} (W W' : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (k : ℕ) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ)
    (s : CalderaStepDither n d k T_in) :
    calderaStepDecomp W W' X M k R_Q B_Q B_L B_R T_in s ∈
      calderaDecompPool W X k R_Q B_Q B_L B_R T_in :=
  Set.mem_insert_of_mem _ (Set.mem_biUnion
    (ldlqQuantize_mem_ldlqCodebookMatrixSet R_Q B_Q W' hM s.1) ⟨rfl, ⟨s.2, rfl⟩⟩)
private lemma measurable_calderaStepDecomp {n d m : ℕ} (W W' : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (k : ℕ) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ) :
    Measurable (calderaStepDecomp W W' X M k R_Q B_Q B_L B_R T_in) :=
  measurable_uncurry_of_finite_range_local (measurable_ldlqQuantize R_Q B_Q W' M)
    (range_ldlqQuantize_finite R_Q B_Q W' hM) fun Q ↦
      (measurable_const (a := Q)).prodMk (measurable_lplrFactorize (W - Q) X k
        (lplrDynamicRangeL (W - Q) X) B_L (lplrDynamicRangeR (W - Q) X k) B_R T_in)

/-- `calderaIterOne` takes values in a finite set when `M` is strictly upper triangular. -/
theorem calderaIterOne_range_finite {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (k : ℕ) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ) :
    (Set.range (calderaIterOne W X M k R_Q B_Q B_L B_R T_in)).Finite :=
  (finite_calderaDecompPool W X k R_Q B_Q B_L B_R T_in).subset fun _ ⟨s, hs⟩ ↦
    hs ▸ calderaStepDecomp_mem_pool W W X hM k R_Q B_Q B_L B_R T_in s

/-- Joint measurability of `calderaIterOne` when `M` is strictly upper triangular. -/
@[fun_prop] theorem measurable_calderaIterOne {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (k : ℕ) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ) :
    Measurable (calderaIterOne W X M k R_Q B_Q B_L B_R T_in) :=
  measurable_calderaStepDecomp W W X hM k R_Q B_Q B_L B_R T_in
private lemma calderaOuterStep_range_finite {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ)
    (state : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) × CalderaDecomp n d k) :
    (Set.range (calderaOuterStep W X M R_Q B_Q B_L B_R T_in state)).Finite := by
  have hP := finite_calderaDecompPool W X k R_Q B_Q B_L B_R T_in
  refine ((hP.image Prod.snd).prod (hP.insert state.2)).subset ?_
  rintro _ ⟨s, rfl⟩; rw [calderaOuterStep_def]
  have hmem := calderaStepDecomp_mem_pool W (W - state.1.1 * state.1.2) X hM k R_Q B_Q B_L B_R
    T_in s
  refine ⟨⟨_, hmem, rfl⟩, ?_⟩; dsimp only; split_ifs
  exacts [Set.mem_insert_of_mem _ hmem, Set.mem_insert _ _]
private lemma measurable_calderaOuterStep {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ)
    (state : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) × CalderaDecomp n d k) :
    Measurable (calderaOuterStep W X M R_Q B_Q B_L B_R T_in state) :=
  measurable_comp_of_finite_range_local
    (measurable_calderaStepDecomp W (W - state.1.1 * state.1.2) X hM k R_Q B_Q B_L B_R T_in)
    ((finite_calderaDecompPool W X k R_Q B_Q B_L B_R T_in).subset fun _ ⟨s, hs⟩ ↦
      hs ▸ calderaStepDecomp_mem_pool W _ X hM k R_Q B_Q B_L B_R T_in s)
    fun p ↦ (p.2, if calderaObjective W X p.1 p.2.1 p.2.2 <
        calderaObjective W X state.2.1 state.2.2.1 state.2.2.2 then p else state.2)
private lemma calderaRunOuter_mem_pool {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ) :
    ∀ (T : ℕ) (state : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) × CalderaDecomp n d k)
      (ω : Fin T → CalderaStepDither n d k T_in),
      state.2 ∈ calderaDecompPool W X k R_Q B_Q B_L B_R T_in →
      (calderaRunOuter W X M R_Q B_Q B_L B_R T_in T state ω).2 ∈
        calderaDecompPool W X k R_Q B_Q B_L B_R T_in
  | 0, _, _, h => h
  | T + 1, _, ω, h => calderaRunOuter_mem_pool W X hM R_Q B_Q B_L B_R T_in T _ _ <| by
      rw [calderaOuterStep_def]; dsimp only; split_ifs
      exacts [calderaStepDecomp_mem_pool W _ X hM k R_Q B_Q B_L B_R T_in (ω 0), h]
private lemma measurable_calderaRunOuter {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (R_Q : ℝ) (B_Q B_L B_R T_in : ℕ) :
    ∀ (T : ℕ) (state : (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) × CalderaDecomp n d k),
      Measurable (calderaRunOuter W X M R_Q B_Q B_L B_R T_in T state)
  | 0, _ => measurable_const
  | T + 1, state => by
      have hsplit : Measurable fun ω : Fin (T + 1) → CalderaStepDither n d k T_in ↦
          (ω 0, fun i : Fin T ↦ ω i.succ) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ)
      exact (measurable_uncurry_of_finite_range_local
        (measurable_calderaOuterStep W X hM R_Q B_Q B_L B_R T_in state)
        (calderaOuterStep_range_finite W X hM R_Q B_Q B_L B_R T_in state)
        fun s ↦ measurable_calderaRunOuter W X hM R_Q B_Q B_L B_R T_in T s).comp hsplit

/-- `caldera` takes finitely many values when `M` is strictly upper triangular. -/
theorem caldera_range_finite {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (k : ℕ) (R_Q : ℝ) (B_Q B_L B_R T_out T_in : ℕ) :
    (Set.range (caldera W X M k R_Q B_Q B_L B_R T_out T_in)).Finite := by
  refine (finite_calderaDecompPool W X k R_Q B_Q B_L B_R T_in).subset ?_
  rintro _ ⟨ω, rfl⟩; cases T_out with
  | zero => rw [caldera_zero]; exact Set.mem_insert _ _
  | succ T =>
      exact calderaRunOuter_mem_pool W X hM R_Q B_Q B_L B_R T_in T _ _
        (calderaStepDecomp_mem_pool W W X hM k R_Q B_Q B_L B_R T_in (ω 0))

/-- Joint measurability of `caldera` across all `T_out` outer and `T_in` inner dither matrices. -/
@[fun_prop] theorem measurable_caldera {n d m : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (k : ℕ) (R_Q : ℝ) (B_Q B_L B_R T_out T_in : ℕ) :
    Measurable (caldera W X M k R_Q B_Q B_L B_R T_out T_in) := by
  cases T_out with
  | zero => exact measurable_const
  | succ T =>
      have hsplit : Measurable fun ω : Fin (T + 1) → CalderaStepDither n d k T_in ↦
          (ω 0, fun i : Fin T ↦ ω i.succ) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ)
      exact (measurable_uncurry_of_finite_range_local
        (measurable_calderaIterOne W X hM k R_Q B_Q B_L B_R T_in)
        (calderaIterOne_range_finite W X hM k R_Q B_Q B_L B_R T_in)
        fun init ↦ measurable_snd.comp
          (measurable_calderaRunOuter W X hM R_Q B_Q B_L B_R T_in T (init.2, init))).comp hsplit

/-- LoRA fine-tuning block split of rank-`k` factors `(L, R)` into rank-`r` `(L_1, R_1)` and
rank-`(k - r)` `(L_2, R_2)`. -/
def loraSplitFactors {n k d : ℕ} (L : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin d) ℝ)
    (r : ℕ) : (Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ) ×
      (Matrix (Fin n) (Fin (k - r)) ℝ × Matrix (Fin (k - r)) (Fin d) ℝ) :=
  ((L * firstCols k r, (firstCols k r)ᵀ * R), (L * lastCols k (k - r), (lastCols k (k - r))ᵀ * R))
theorem loraSplitFactors_def {n k d : ℕ} (L : Matrix (Fin n) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin d) ℝ) (r : ℕ) : loraSplitFactors L R r =
      ((L * firstCols k r, (firstCols k r)ᵀ * R),
        (L * lastCols k (k - r), (lastCols k (k - r))ᵀ * R)) := by rfl

/-- Exact additive block decomposition `L * R = L_1 * R_1 + L_2 * R_2` for `r ≤ k`. -/
theorem loraSplitFactors_mul_add_eq {n k d : ℕ} (L : Matrix (Fin n) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin d) ℝ) {r : ℕ} (hr : r ≤ k) :
    let s := loraSplitFactors L R r; L * R = s.1.1 * s.1.2 + s.2.1 * s.2.2 := by
  dsimp only [loraSplitFactors]
  calc L * R
      = L * (firstCols k r * (firstCols k r)ᵀ +
          lastCols k (k - r) * (lastCols k (k - r))ᵀ) * R := by
        rw [firstCols_mul_transpose_firstCols_add_lastCols hr, Matrix.mul_one]
    _ = (L * firstCols k r) * ((firstCols k r)ᵀ * R) +
          (L * lastCols k (k - r)) * ((lastCols k (k - r))ᵀ * R) := by
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- `calderaObjective` invariance under `loraSplitFactors` for `r ≤ k`. -/
theorem calderaObjective_loraSplitFactors_eq {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin d) ℝ)
    (L : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin d) ℝ) {r : ℕ} (hr : r ≤ k) :
    let s := loraSplitFactors L R r
    calderaObjective W X Q L R =
      Matrix.frobNorm ((Q + s.1.1 * s.1.2 + s.2.1 * s.2.2 - W) * Xᵀ) ^ 2 := by
  dsimp only; rw [calderaObjective_def, loraSplitFactors_mul_add_eq L R hr, add_assoc Q]

/-- Rank bounds `(L_1 * R_1).rank ≤ r` and `(L_2 * R_2).rank ≤ k - r` for `loraSplitFactors`. -/
theorem loraSplitFactors_rank_le {n k d : ℕ} (L : Matrix (Fin n) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin d) ℝ) (r : ℕ) :
    let s := loraSplitFactors L R r; (s.1.1 * s.1.2).rank ≤ r ∧ (s.2.1 * s.2.2).rank ≤ k - r :=
  ⟨(rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin r)),
   (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin (k - r)))⟩

/-- Codebook preservation of `loraSplitFactors` for `r ≤ k`. -/
theorem loraSplitFactors_mem_codebook {n k d : ℕ} {Q_L Q_R : Finset ℝ}
    {L : Matrix (Fin n) (Fin k) ℝ} {R : Matrix (Fin k) (Fin d) ℝ}
    (hL : IsMatrixInCodebook Q_L L) (hR : IsMatrixInCodebook Q_R R) {r : ℕ} (hr : r ≤ k) :
    let s := loraSplitFactors L R r
    (IsMatrixInCodebook Q_L s.1.1 ∧ IsMatrixInCodebook Q_R s.1.2) ∧
      (IsMatrixInCodebook Q_L s.2.1 ∧ IsMatrixInCodebook Q_R s.2.2) := by
  rw [isMatrixInCodebook_iff] at hL hR
  have hcol {p : ℕ} (P : Matrix (Fin k) (Fin p) ℝ)
      (hP : ∀ j : Fin p, ∃ idx : Fin k, P idx j = 1 ∧ ∀ t ≠ idx, P t j = 0) :
      IsMatrixInCodebook Q_L (L * P) ∧ IsMatrixInCodebook Q_R (Pᵀ * R) := by
    refine ⟨isMatrixInCodebook_iff.mpr fun i j ↦ ?_, isMatrixInCodebook_iff.mpr fun i j ↦ ?_⟩
    · obtain ⟨idx, h1, h0⟩ := hP j; rw [Matrix.mul_apply, Finset.sum_eq_single idx]
      exacts [by simp [h1, hL i idx], fun t _ ht ↦ by simp [h0 t ht],
        fun hc ↦ (hc (Finset.mem_univ _)).elim]
    · obtain ⟨idx, h1, h0⟩ := hP i; rw [Matrix.mul_apply, Finset.sum_eq_single idx]
      exacts [by simp [h1, hR idx j], fun t _ ht ↦ by simp [h0 t ht],
        fun hc ↦ (hc (Finset.mem_univ _)).elim]
  refine ⟨hcol _ fun j ↦ ⟨⟨j.1, j.2.trans_le hr⟩, by simp, fun t ht ↦ ?_⟩,
    hcol _ fun j ↦ ⟨⟨k - (k - r) + j.1, by omega⟩, by simp, fun t ht ↦ ?_⟩⟩
  · simp [firstCols_apply, show (t : ℕ) ≠ (j : ℕ) from fun h ↦ ht (Fin.ext h)]
  · simp [lastCols_apply, show (t : ℕ) ≠ k - (k - r) + (j : ℕ) from fun h ↦ ht (Fin.ext h)]

/-- Per-parameter bit-budget identity for `loraSplitFactors` (`r ≤ k`, `0 < n₀ * d₀`). -/
theorem avgBitsPerParamFineTuned_unique {ι : Type*} [Unique ι] {n₀ d₀ : ℕ} (hpos : 0 < n₀ * d₀)
    (B_Q B_LR : ℝ) {k r : ℕ} (hr : r ≤ k) :
    avgBitsPerParamFineTuned (fun _ : ι ↦ n₀) (fun _ : ι ↦ d₀) B_Q B_LR k r =
      B_Q + (((k - r : ℕ) : ℝ) * B_LR + 16 * (r : ℝ)) *
        ((n₀ : ℝ) + (d₀ : ℝ)) / ((n₀ : ℝ) * (d₀ : ℝ)) := by
  have hn0 : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_right hpos).ne'
  have hd0 : (d₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left hpos).ne'
  rw [avgBitsPerParamFineTuned_def, Fintype.sum_unique, Fintype.sum_unique, Nat.cast_sub hr]
  field_simp [hn0, hd0]; ring

/-! ### 2. Formal `CALDERA` Approximation Error Bounds and `QuIP` Comparison -/

private lemma singularValues_sub_transpose_eq {n d m : ℕ} (W Q : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) :
    (toEuclideanLin (X * (W - Q)ᵀ)).singularValues =
      (toEuclideanLin ((Q - W) * Xᵀ)).singularValues := by
  have hneg_unit : (-1 : Matrix (Fin n) (Fin n) ℝ) ∈ unitaryGroup (Fin n) ℝ :=
    mem_unitaryGroup_iff.mpr (by simp)
  let B : Matrix (Fin m) (Fin n) ℝ := X * (W - Q)ᵀ
  rw [show (Q - W) * Xᵀ = (-1 : Matrix (Fin n) (Fin n) ℝ) * Bᵀ by
      simp [B, Matrix.transpose_sub, Matrix.sub_mul],
    singularValues_toEuclideanLin_unitary_mul Bᵀ ⟨-1, hneg_unit⟩,
    show Bᵀ = Bᴴ from (conjTranspose_eq_transpose_of_trivial (A := B)).symm,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
private lemma sum_sq_singularValues_sub_eq_sum_eigenvalues₀ {n d m : ℕ} (R_Q : ℝ) (B_Q : ℕ)
    (W : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsStrictlyUpperTriangular M) {D : Fin d → ℝ}
    (hLDL : Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ) (u_Q : Matrix (Fin n) (Fin d) ℝ)
    (hHerm : (ldlqError R_Q B_Q W M u_Q * Matrix.diagonal D *
      (ldlqError R_Q B_Q W M u_Q)ᵀ).IsHermitian) (k : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)),
        (toEuclideanLin (X * (W - ldlqQuantize R_Q B_Q W M u_Q)ᵀ)).singularValues i ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ k ≤ (i : ℕ)),
        hHerm.eigenvalues₀ i := by
  let Q := ldlqQuantize R_Q B_Q W M u_Q
  have hidx : ∀ (i : Fin m), (toEuclideanLin (X * (W - Q)ᵀ)).singularValues i ^ 2 ≠ 0 →
      (i : ℕ) < Fintype.card (Fin n) := fun i hne ↦ by
    rw [Fintype.card_fin]; refine lt_of_not_ge fun hge ↦ hne ?_
    have hge' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ (i : ℕ) := by
      simpa [finrank_euclideanSpace] using hge
    rw [(toEuclideanLin (X * (W - Q)ᵀ)).singularValues_of_finrank_le hge', zero_pow two_ne_zero]
  refine Finset.sum_bij_ne_zero (fun i _ hne ↦ ⟨(i : ℕ), hidx i hne⟩)
    (fun i hi _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj hne ↦ ?_) (fun i _ hne ↦ ?_)
  · have hjn : (j : ℕ) < n := by have h := j.2; simp only [Fintype.card_fin] at h; exact h
    have heig := sq_singularValues_ldlq_mul_transpose_eq_eigenvalues₀ R_Q B_Q W X hM hLDL u_Q
      hHerm ⟨j.1, hjn⟩
    have hjm : (j : ℕ) < m := lt_of_not_ge fun hge ↦ hne <| by
      have hge' : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) ≤ (j : ℕ) := by
        simpa [finrank_euclideanSpace] using hge
      rw [← heig, (((Q - W) * Xᵀ).toEuclideanLin).singularValues_of_finrank_le hge',
        zero_pow two_ne_zero]
    exact ⟨⟨j.1, hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
      by rw [singularValues_sub_transpose_eq W Q X]; exact heig.symm ▸ hne, Fin.ext rfl⟩
  · have hin : (i : ℕ) < n := by have h := hidx i hne; simp only [Fintype.card_fin] at h; exact h
    rw [singularValues_sub_transpose_eq W Q X]
    exact sq_singularValues_ldlq_mul_transpose_eq_eigenvalues₀ R_Q B_Q W X hM hLDL u_Q hHerm
      ⟨i.1, hin⟩
private lemma integrable_ldlqQuantize_comp {n d : ℕ} (R_Q : ℝ) (B_Q : ℕ)
    (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) (g : Matrix (Fin n) (Fin d) ℝ → ℝ) :
    Integrable (fun u_Q ↦ g (ldlqQuantize R_Q B_Q W M u_Q))
      (uniformMatrixMeasure (Fin n) (Fin d)) :=
  integrable_comp_of_finite_range_local (measurable_ldlqQuantize R_Q B_Q W M)
    (range_ldlqQuantize_finite R_Q B_Q W hM) g

/-- Positive semidefiniteness of the scaled `LDLQ` error Gram matrix `(1 / d) • (η * ηᵀ)`. -/
theorem posSemidef_scaled_eta_gram {n d : ℕ} (η : Matrix (Fin n) (Fin d) ℝ) :
    (((1 : ℝ) / (d : ℝ)) • (η * ηᵀ)).PosSemidef := by
  simpa [Matrix.transpose_transpose] using
    (posSemidef_transpose_mul_self ηᵀ).smul (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
private lemma integrable_eigenvalues₀_eta_diag {n d : ℕ} (R_Q : ℝ) (B_Q : ℕ)
    (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M) {D : Fin d → ℝ} (hD : ∀ j, 0 ≤ D j)
    (i : Fin (Fintype.card (Fin n))) :
    Integrable (fun u_Q ↦ (posSemidef_eta_diagonal_mul_transpose
        (ldlqError R_Q B_Q W M u_Q) hD).isHermitian.eigenvalues₀ i)
      (uniformMatrixMeasure (Fin n) (Fin d)) := by
  refine (integrable_ldlqQuantize_comp R_Q B_Q W hM fun Q ↦
    (posSemidef_eta_diagonal_mul_transpose ((Q - W) * (M + 1)) hD).isHermitian.eigenvalues₀ i).congr
      (.of_forall fun u_Q ↦ ?_)
  dsimp only; simp_rw [ldlqQuantize_sub_mul_add_one R_Q B_Q W M u_Q]
private lemma integrable_eigenvalues₀_eta_gram {n d : ℕ} (R_Q : ℝ) (B_Q : ℕ)
    (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStrictlyUpperTriangular M)
    (hHerm₂ : ∀ u_Q, (((1 : ℝ) / (d : ℝ)) •
      (ldlqError R_Q B_Q W M u_Q * (ldlqError R_Q B_Q W M u_Q)ᵀ)).IsHermitian)
    (i : Fin (Fintype.card (Fin n))) :
    Integrable (fun u_Q ↦ (hHerm₂ u_Q).eigenvalues₀ i)
      (uniformMatrixMeasure (Fin n) (Fin d)) := by
  refine (integrable_ldlqQuantize_comp R_Q B_Q W hM fun Q ↦
    (posSemidef_scaled_eta_gram ((Q - W) * (M + 1))).isHermitian.eigenvalues₀ i).congr
      (.of_forall fun u_Q ↦ ?_)
  dsimp only; congr 1; simp_rw [ldlqQuantize_sub_mul_add_one R_Q B_Q W M u_Q]

/-- **Formal finite-dimensional `CALDERA` approximation error theorem (`m ≤ d`).**
Proves: (1) `𝔼 ‖(Q + L R - W) Xᵀ‖_F² ≤ ∑_{i ≥ k} 𝔼 λ_i(η D ηᵀ) + ε`,
(2) `≤ m * ∑_{i ≥ k} 𝔼 λ_i(η D ηᵀ) + ε`, and
(3) `≤ m * d * λ_max(scaledHessian X) * ∑_{i ≥ k} 𝔼 λ_i((1/d) η ηᵀ) + ε`. -/
theorem caldera_formal_approx_error_le {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (hm : m ≤ d) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsStrictlyUpperTriangular M) (D : Fin d → ℝ)
    (hLDL : Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ) (R_Q : ℝ) (B_Q : ℕ)
    (hlam_min : 0 < (posSemidef_rowGram X).isHermitian.eigenvalues₀
      ⟨m - 1, by rw [Fintype.card_fin]; omega⟩) {ε : ℝ} (hε : 0 < ε) {B_L B_R T_out : ℕ}
    (hT_out : 1 ≤ T_out) (T_in : ℕ) (hσ_k : ∀ u_Q,
      0 < (toEuclideanLin (X * (W - ldlqQuantize R_Q B_Q W M u_Q)ᵀ)).singularValues (k - 1))
    (hB_L : ∀ u_Q, let A := W - ldlqQuantize R_Q B_Q W M u_Q
      max (Real.logb 2 (2 * (toEuclideanLin (X * Aᵀ)).singularValues 0 *
          Real.sqrt (((n * k : ℝ) / ε) * ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩ / (posSemidef_rowGram X).isHermitian.eigenvalues₀
            ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) + 1))
        (Real.logb 2 ((4 * 36 * (toEuclideanLin (X * Aᵀ)).singularValues 0 /
          ((toEuclideanLin (X * Aᵀ)).singularValues (k - 1) * Real.log 2)) * (Real.sqrt n +
          Real.sqrt k + Real.sqrt (Real.log (8 * Matrix.frobNorm (X * Aᵀ) ^ 2 / ε))))) ≤
        (B_L : ℝ))
    (hB_R : ∀ u_Q, let A := W - ldlqQuantize R_Q B_Q W M u_Q
      Real.logb 2 (4 * ((toEuclideanLin (X * Aᵀ)).singularValues 0 ^ 2 /
          (toEuclideanLin (X * Aᵀ)).singularValues (k - 1)) * Real.sqrt (((k * d : ℝ) / ε) *
            ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
              ⟨0, by rw [Fintype.card_fin]; omega⟩ / (posSemidef_rowGram X).isHermitian.eigenvalues₀
              ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) + 1) ≤ (B_R : ℝ)) :
    let hD : ∀ j, 0 ≤ D j :=
      (posSemidef_unitUpper_ldl_iff hM D).mp (hLDL ▸ posSemidef_transpose_mul_self X)
    let hHerm₁ : ∀ u_Q, (ldlqError R_Q B_Q W M u_Q * Matrix.diagonal D *
        (ldlqError R_Q B_Q W M u_Q)ᵀ).IsHermitian :=
      fun u_Q ↦ (posSemidef_eta_diagonal_mul_transpose (ldlqError R_Q B_Q W M u_Q) hD).isHermitian
    let hHerm₂ : ∀ u_Q, (((1 : ℝ) / (d : ℝ)) •
        (ldlqError R_Q B_Q W M u_Q * (ldlqError R_Q B_Q W M u_Q)ᵀ)).IsHermitian :=
      fun u_Q ↦ (posSemidef_scaled_eta_gram (ldlqError R_Q B_Q W M u_Q)).isHermitian
    let lam_max := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩
    let err := ∫ ω, (let out := caldera W X M k R_Q B_Q B_L B_R T_out T_in ω
      calderaObjective W X out.1 out.2.1 out.2.2) ∂calderaDitherMeasure n d k T_out T_in
    let tail₁ := ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ k ≤ (i : ℕ)),
      ∫ u_Q, (hHerm₁ u_Q).eigenvalues₀ i ∂uniformMatrixMeasure (Fin n) (Fin d)
    let tail₂ := ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ k ≤ (i : ℕ)),
      ∫ u_Q, (hHerm₂ u_Q).eigenvalues₀ i ∂uniformMatrixMeasure (Fin n) (Fin d)
    err ≤ tail₁ + ε ∧ err ≤ (m : ℝ) * tail₁ + ε ∧
      err ≤ (m : ℝ) * (d : ℝ) * lam_max * tail₂ + ε := by
  intro hD hHerm₁ hHerm₂ lam_max err tail₁ tail₂
  obtain ⟨hm_pos, hd_pos⟩ : 0 < m ∧ 0 < d := ⟨by omega, by omega⟩
  let f_best : (Fin T_out → CalderaStepDither n d k T_in) → ℝ := fun ω ↦
    let out := caldera W X M k R_Q B_Q B_L B_R T_out T_in ω
    calderaObjective W X out.1 out.2.1 out.2.2
  let g_step : CalderaStepDither n d k T_in → ℝ := fun s ↦
    let out := calderaIterOne W X M k R_Q B_Q B_L B_R T_in s
    calderaObjective W X out.1 out.2.1 out.2.2
  have hf_int : Integrable f_best (calderaDitherMeasure n d k T_out T_in) :=
    integrable_comp_of_finite_range_local (measurable_caldera W X hM k R_Q B_Q B_L B_R T_out T_in)
      (caldera_range_finite W X hM k R_Q B_Q B_L B_R T_out T_in)
      fun p ↦ calderaObjective W X p.1 p.2.1 p.2.2
  have hg_step_int : Integrable g_step (calderaStepMeasure n d k T_in) :=
    integrable_comp_of_finite_range_local (measurable_calderaIterOne W X hM k R_Q B_Q B_L B_R T_in)
      (calderaIterOne_range_finite W X hM k R_Q B_Q B_L B_R T_in)
      fun p ↦ calderaObjective W X p.1 p.2.1 p.2.2
  have hmp_eval : MeasurePreserving
      (fun ω : Fin T_out → CalderaStepDither n d k T_in ↦ ω ⟨0, hT_out⟩)
      (calderaDitherMeasure n d k T_out T_in) (calderaStepMeasure n d k T_in) := by
    rw [calderaDitherMeasure_def]; exact measurePreserving_eval _ (⟨0, hT_out⟩ : Fin T_out)
  have herr_le_step : err ≤ ∫ s, g_step s ∂calderaStepMeasure n d k T_in :=
    (integral_mono hf_int (hmp_eval.integrable_comp_of_integrable hg_step_int)
      (calderaObjective_caldera_le_iterOne W X M k R_Q B_Q B_L B_R hT_out T_in)).trans_eq <| by
        rw [← hmp_eval.map_eq, integral_map hmp_eval.measurable.aemeasurable
          (hmp_eval.map_eq.symm ▸ hg_step_int.aestronglyMeasurable)]; rfl
  rw [calderaStepMeasure_def] at hg_step_int herr_le_step
  rw [integral_prod g_step hg_step_int] at herr_le_step
  let innerFn : Matrix (Fin n) (Fin d) ℝ → ℝ := fun Q ↦ let A := W - Q
    ∫ u,
      (let out := lplrFactorize A X k (lplrDynamicRangeL A X) B_L
           (lplrDynamicRangeR A X k) B_R T_in u.1.1 u.1.2 u.2
       lplrObjective A X out.1 out.2) ∂lplrDitherMeasure n d k T_in
  have hinner_eq : ∀ u_Q, (∫ u, g_step (u_Q, u) ∂lplrDitherMeasure n d k T_in) =
      innerFn (ldlqQuantize R_Q B_Q W M u_Q) := fun u_Q ↦ by
    dsimp only [g_step, innerFn, calderaIterOne]
    congr 1; funext u; exact calderaObjective_eq_lplrObjective W X _ _ _
  have hinner_int : Integrable (fun u_Q ↦ ∫ u, g_step (u_Q, u) ∂lplrDitherMeasure n d k T_in)
      (uniformMatrixMeasure (Fin n) (Fin d)) := by
    simp_rw [hinner_eq]; exact integrable_ldlqQuantize_comp R_Q B_Q W hM innerFn
  have hpt_bound : ∀ u_Q, (∫ u, g_step (u_Q, u) ∂lplrDitherMeasure n d k T_in) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ k ≤ (i : ℕ)),
        (hHerm₁ u_Q).eigenvalues₀ i) + ε := fun u_Q ↦ by
    rw [hinner_eq u_Q]; dsimp only [innerFn]; rw [lplrDynamicRangeL_def,
      lplrDynamicRangeR_of_pos _ X hm_pos k,
      ← sum_sq_singularValues_sub_eq_sum_eigenvalues₀ R_Q B_Q W X hM hLDL u_Q (hHerm₁ u_Q) k]
    exact integral_lplrObjective_lplrFactorize_le _ X hm hk1 hkm hlam_min (hσ_k u_Q) hε T_in
      (hB_L u_Q) (hB_R u_Q)
  have hsum1_int : Integrable (fun u_Q ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ k ≤ (i : ℕ)),
        (hHerm₁ u_Q).eigenvalues₀ i) (uniformMatrixMeasure (Fin n) (Fin d)) :=
    integrable_finsetSum _ fun i _ ↦ integrable_eigenvalues₀_eta_diag R_Q B_Q W hM hD i
  have hsharp : err ≤ tail₁ + ε := herr_le_step.trans <|
    (integral_mono hinner_int (hsum1_int.add (integrable_const ε)) hpt_bound).trans_eq <| by
      dsimp only [Pi.add_apply]; rw [integral_add hsum1_int (integrable_const ε),
        integral_finsetSum _ fun i _ ↦ integrable_eigenvalues₀_eta_diag R_Q B_Q W hM hD i,
        integral_const, probReal_univ, one_smul]
  have htail₁_nn : 0 ≤ tail₁ := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun u_Q ↦
    (posSemidef_eta_diagonal_mul_transpose (ldlqError R_Q B_Q W M u_Q) hD).eigenvalues₀_nonneg i
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have htail₁_le_ldl : tail₁ ≤ (m : ℝ) * (d : ℝ) * lam_max * tail₂ := by
    dsimp only [tail₁, tail₂]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_mono (integrable_eigenvalues₀_eta_diag R_Q B_Q W hM hD i)
      ((integrable_eigenvalues₀_eta_gram R_Q B_Q W hM hHerm₂ i).const_mul _) fun u_Q ↦
        eigenvalues₀_eta_diagonal_le_ldl_max_eigenvalue hd_pos hm_pos
          (ldlqError R_Q B_Q W M u_Q) X hM D hLDL (posSemidef_scaledHessian X)
          (hHerm₁ u_Q) (hHerm₂ u_Q) i
  exact ⟨hsharp, by nlinarith, by linarith⟩

/-- **Square / positive-definite Hessian specialization (`m = d`) of the formal `CALDERA`
approximation error bound**, stated directly on the eigenvalues of `scaledHessian X`. -/
theorem caldera_formal_approx_error_le_posDef {n d k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsStrictlyUpperTriangular M) (D : Fin d → ℝ)
    (hLDL : Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ) (R_Q : ℝ) (B_Q : ℕ)
    (hlam_min : 0 < (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨d - 1, by rw [Fintype.card_fin]; omega⟩) {ε : ℝ} (hε : 0 < ε) {B_L B_R T_out : ℕ}
    (hT_out : 1 ≤ T_out) (T_in : ℕ) (hσ_k : ∀ u_Q,
      0 < (toEuclideanLin (X * (W - ldlqQuantize R_Q B_Q W M u_Q)ᵀ)).singularValues (k - 1))
    (hB_L : ∀ u_Q, let A := W - ldlqQuantize R_Q B_Q W M u_Q
      max (Real.logb 2 (2 * (toEuclideanLin (X * Aᵀ)).singularValues 0 *
          Real.sqrt (((n * k : ℝ) / ε) * ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩ /
            (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
            ⟨d - 1, by rw [Fintype.card_fin]; omega⟩)) + 1))
        (Real.logb 2 ((4 * 36 * (toEuclideanLin (X * Aᵀ)).singularValues 0 /
          ((toEuclideanLin (X * Aᵀ)).singularValues (k - 1) * Real.log 2)) * (Real.sqrt n +
          Real.sqrt k + Real.sqrt (Real.log (8 * Matrix.frobNorm (X * Aᵀ) ^ 2 / ε))))) ≤
        (B_L : ℝ))
    (hB_R : ∀ u_Q, let A := W - ldlqQuantize R_Q B_Q W M u_Q
      Real.logb 2 (4 * ((toEuclideanLin (X * Aᵀ)).singularValues 0 ^ 2 /
          (toEuclideanLin (X * Aᵀ)).singularValues (k - 1)) * Real.sqrt (((k * d : ℝ) / ε) *
            ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
              ⟨0, by rw [Fintype.card_fin]; omega⟩ /
              (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
              ⟨d - 1, by rw [Fintype.card_fin]; omega⟩)) + 1) ≤ (B_R : ℝ)) :
    let hD : ∀ j, 0 ≤ D j :=
      (posSemidef_unitUpper_ldl_iff hM D).mp (hLDL ▸ posSemidef_transpose_mul_self X)
    let hHerm₁ : ∀ u_Q, (ldlqError R_Q B_Q W M u_Q * Matrix.diagonal D *
        (ldlqError R_Q B_Q W M u_Q)ᵀ).IsHermitian :=
      fun u_Q ↦ (posSemidef_eta_diagonal_mul_transpose (ldlqError R_Q B_Q W M u_Q) hD).isHermitian
    let hHerm₂ : ∀ u_Q, (((1 : ℝ) / (d : ℝ)) •
        (ldlqError R_Q B_Q W M u_Q * (ldlqError R_Q B_Q W M u_Q)ᵀ)).IsHermitian :=
      fun u_Q ↦ (posSemidef_scaled_eta_gram (ldlqError R_Q B_Q W M u_Q)).isHermitian
    let lam_max := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩
    let err := ∫ ω, (let out := caldera W X M k R_Q B_Q B_L B_R T_out T_in ω
      calderaObjective W X out.1 out.2.1 out.2.2) ∂calderaDitherMeasure n d k T_out T_in
    let tail₁ := ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ k ≤ (i : ℕ)),
      ∫ u_Q, (hHerm₁ u_Q).eigenvalues₀ i ∂uniformMatrixMeasure (Fin n) (Fin d)
    let tail₂ := ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ k ≤ (i : ℕ)),
      ∫ u_Q, (hHerm₂ u_Q).eigenvalues₀ i ∂uniformMatrixMeasure (Fin n) (Fin d)
    err ≤ tail₁ + ε ∧ err ≤ (d : ℝ) * tail₁ + ε ∧
      err ≤ (d : ℝ) * (d : ℝ) * lam_max * tail₂ + ε := by
  have heq := minEigenvalue_rowGram_eq_scaledHessian X (by omega)
  rw [← heq] at hlam_min hB_L hB_R
  exact caldera_formal_approx_error_le W X le_rfl hk1 hkd hM D hLDL R_Q B_Q hlam_min hε hT_out
    T_in hσ_k hB_L hB_R

/-- **Comparison of `CALDERA`'s error upper bound against vanilla `LDLQ` (`QuIP`).** -/
theorem caldera_lt_quip_bound_of_lt {n d m : ℕ} {R_Q : ℝ} {B_Q : ℕ} (hRQ : 0 ≤ R_Q)
    (hBQ : 1 ≤ B_Q) (W : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsStrictlyUpperTriangular M) (D : Fin d → ℝ)
    (hLDL : Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ)
    (hunsat_Q : ∀ u_Q, IsMatrixUnsaturated R_Q (ldlqInput R_Q B_Q W M u_Q)) (k : ℕ) {ε : ℝ}
    (hε_lt : ε < let hD : ∀ j, 0 ≤ D j :=
        (posSemidef_unitUpper_ldl_iff hM D).mp (hLDL ▸ posSemidef_transpose_mul_self X)
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ (i : ℕ) < k),
        ∫ u_Q, (posSemidef_eta_diagonal_mul_transpose (ldlqError R_Q B_Q W M u_Q)
          hD).isHermitian.eigenvalues₀ i ∂uniformMatrixMeasure (Fin n) (Fin d)) :
    let hD : ∀ j, 0 ≤ D j :=
      (posSemidef_unitUpper_ldl_iff hM D).mp (hLDL ▸ posSemidef_transpose_mul_self X)
    let hHerm₁ : ∀ u_Q, (ldlqError R_Q B_Q W M u_Q * Matrix.diagonal D *
        (ldlqError R_Q B_Q W M u_Q)ᵀ).IsHermitian :=
      fun u_Q ↦ (posSemidef_eta_diagonal_mul_transpose (ldlqError R_Q B_Q W M u_Q) hD).isHermitian
    let tail₁ := ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ k ≤ (i : ℕ)),
      ∫ u_Q, (hHerm₁ u_Q).eigenvalues₀ i ∂uniformMatrixMeasure (Fin n) (Fin d)
    tail₁ + ε < ∑ i : Fin (Fintype.card (Fin n)),
        ∫ u_Q, (hHerm₁ u_Q).eigenvalues₀ i ∂uniformMatrixMeasure (Fin n) (Fin d) ∧
      tail₁ + ε < ∫ u_Q, Matrix.frobNorm ((ldlqQuantize R_Q B_Q W M u_Q - W) * Xᵀ) ^ 2
        ∂uniformMatrixMeasure (Fin n) (Fin d) := by
  intro hD hHerm₁ tail₁; dsimp only at hε_lt
  obtain ⟨hquip_tr, hquip_sum⟩ :=
    quip_expected_frobeniusNorm_sq_eq_sum_eigenvalues₀ hRQ hBQ W X hM D hLDL hunsat_Q
  have hlt1 : tail₁ + ε < ∑ i : Fin (Fintype.card (Fin n)),
      ∫ u_Q, (hHerm₁ u_Q).eigenvalues₀ i ∂uniformMatrixMeasure (Fin n) (Fin d) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (Fintype.card (Fin n)) ↦ k ≤ (i : ℕ)),
      show Finset.filter (fun i : Fin (Fintype.card (Fin n)) ↦ ¬k ≤ (i : ℕ)) Finset.univ =
        Finset.filter (fun i : Fin (Fintype.card (Fin n)) ↦ (i : ℕ) < k) Finset.univ by
        ext i; simp [not_le]]
    linarith
  exact ⟨hlt1, hlt1.trans_eq (hquip_tr.trans hquip_sum).symm⟩

/-- End-to-end strict improvement of `CALDERA` over vanilla `LDLQ` when
`ε < ∑_{i < k} 𝔼 λ_i(η D ηᵀ)`. -/
theorem caldera_expected_error_lt_quip {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (hm : m ≤ d) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsStrictlyUpperTriangular M) (D : Fin d → ℝ)
    (hLDL : Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ)
    {R_Q : ℝ} (hRQ : 0 ≤ R_Q) {B_Q : ℕ} (hBQ : 1 ≤ B_Q)
    (hunsat_Q : ∀ u_Q, IsMatrixUnsaturated R_Q (ldlqInput R_Q B_Q W M u_Q))
    (hlam_min : 0 < (posSemidef_rowGram X).isHermitian.eigenvalues₀
      ⟨m - 1, by rw [Fintype.card_fin]; omega⟩) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < let hD : ∀ j, 0 ≤ D j :=
        (posSemidef_unitUpper_ldl_iff hM D).mp (hLDL ▸ posSemidef_transpose_mul_self X)
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ (i : ℕ) < k),
        ∫ u_Q, (posSemidef_eta_diagonal_mul_transpose (ldlqError R_Q B_Q W M u_Q)
          hD).isHermitian.eigenvalues₀ i ∂uniformMatrixMeasure (Fin n) (Fin d))
    {B_L B_R T_out : ℕ} (hT_out : 1 ≤ T_out) (T_in : ℕ) (hσ_k : ∀ u_Q,
      0 < (toEuclideanLin (X * (W - ldlqQuantize R_Q B_Q W M u_Q)ᵀ)).singularValues (k - 1))
    (hB_L : ∀ u_Q, let A := W - ldlqQuantize R_Q B_Q W M u_Q
      max (Real.logb 2 (2 * (toEuclideanLin (X * Aᵀ)).singularValues 0 *
          Real.sqrt (((n * k : ℝ) / ε) * ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩ / (posSemidef_rowGram X).isHermitian.eigenvalues₀
            ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) + 1))
        (Real.logb 2 ((4 * 36 * (toEuclideanLin (X * Aᵀ)).singularValues 0 /
          ((toEuclideanLin (X * Aᵀ)).singularValues (k - 1) * Real.log 2)) * (Real.sqrt n +
          Real.sqrt k + Real.sqrt (Real.log (8 * Matrix.frobNorm (X * Aᵀ) ^ 2 / ε))))) ≤
        (B_L : ℝ))
    (hB_R : ∀ u_Q, let A := W - ldlqQuantize R_Q B_Q W M u_Q
      Real.logb 2 (4 * ((toEuclideanLin (X * Aᵀ)).singularValues 0 ^ 2 /
          (toEuclideanLin (X * Aᵀ)).singularValues (k - 1)) * Real.sqrt (((k * d : ℝ) / ε) *
            ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
              ⟨0, by rw [Fintype.card_fin]; omega⟩ / (posSemidef_rowGram X).isHermitian.eigenvalues₀
              ⟨m - 1, by rw [Fintype.card_fin]; omega⟩)) + 1) ≤ (B_R : ℝ)) :
    ∫ ω, (let out := caldera W X M k R_Q B_Q B_L B_R T_out T_in ω
        calderaObjective W X out.1 out.2.1 out.2.2) ∂calderaDitherMeasure n d k T_out T_in <
      ∫ u_Q, Matrix.frobNorm ((ldlqQuantize R_Q B_Q W M u_Q - W) * Xᵀ) ^ 2
        ∂uniformMatrixMeasure (Fin n) (Fin d) :=
  (caldera_formal_approx_error_le W X hm hk1 hkm hM D hLDL R_Q B_Q hlam_min hε hT_out T_in
    hσ_k hB_L hB_R).1.trans_lt
    (caldera_lt_quip_bound_of_lt hRQ hBQ W X hM D hLDL hunsat_Q k hε_lt).2

/-! ### 3. Marchenko–Pastur Asymptotic Error Bounds -/

private lemma two_pow_sub_one_pos {B : ℕ} (hB : 1 ≤ B) : (0 : ℝ) < (2 : ℝ) ^ B - 1 := by
  linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hB]

/-- **Universal Marchenko–Pastur asymptotic `CALDERA` error bound** (`1 ≤ n`, `1 ≤ d`, `k ≤ n`). -/
theorem caldera_mp_asymptotic_bound_universal {n d m k : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (X : Matrix (Fin m) (Fin d) ℝ) (hk : k ≤ n) {B_Q : ℕ} (hBQ : 1 ≤ B_Q) {R_Q τ_sq : ℝ}
    (hτ0 : 0 ≤ τ_sq) (hτ_le : τ_sq ≤ quantizerResolution R_Q B_Q ^ 2 / 4) (ε : ℝ) :
    let lam_max := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩
    (m : ℝ) * (d : ℝ) * lam_max * mpTrailingTail ((n : ℝ) / (d : ℝ)) τ_sq n k + ε ≤
      (4 * (m : ℝ) * (d : ℝ) * lam_max * R_Q ^ 2 /
        (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) * ((n : ℝ) - (k : ℝ) / 2) + ε := by
  intro lam_max
  have hlam : 0 ≤ lam_max := (posSemidef_scaledHessian X).eigenvalues₀_nonneg _
  have hden : ((2 : ℝ) ^ B_Q - 1) ≠ 0 := (two_pow_sub_one_pos hBQ).ne'
  have hmul := mul_le_mul_of_nonneg_left (mpTrailingTail_le_universal hn hd hk hτ0 hτ_le)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg d)) hlam)
  refine add_le_add (hmul.trans_eq ?_) le_rfl
  rw [quantizerResolution_def]; field_simp [hden, Real.pi_ne_zero]; ring

/-- **Unit-aspect (`n = d`) Marchenko–Pastur asymptotic `CALDERA` error bound**. -/
theorem caldera_mp_asymptotic_bound_unit_aspect {n d m k : ℕ} (hn : 1 ≤ n) (hnd : n = d)
    (X : Matrix (Fin m) (Fin d) ℝ) (hk : k ≤ n) {B_Q : ℕ} (hBQ : 1 ≤ B_Q) {R_Q τ_sq : ℝ}
    (hτ0 : 0 ≤ τ_sq) (hτ_le : τ_sq ≤ quantizerResolution R_Q B_Q ^ 2 / 4) (ε : ℝ) :
    let lam_max := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩
    (m : ℝ) * (d : ℝ) * lam_max * mpTrailingTail ((n : ℝ) / (d : ℝ)) τ_sq n k + ε ≤
        (4 * (m : ℝ) * (d : ℝ) * lam_max * R_Q ^ 2 / (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) *
          (1 - (k : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ) / 2) + ε ∧
      (4 * (m : ℝ) * (d : ℝ) * lam_max * R_Q ^ 2 / (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) *
          (1 - (k : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ) / 2) + ε ≤
        (4 * (n : ℝ) * (m : ℝ) * (d : ℝ) * lam_max * R_Q ^ 2 /
          (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) * (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 + ε := by
  intro lam_max; subst hnd; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam : 0 ≤ lam_max := (posSemidef_scaledHessian X).eigenvalues₀_nonneg _
  have hden : ((2 : ℝ) ^ B_Q - 1) ≠ 0 := (two_pow_sub_one_pos hBQ).ne'
  rw [div_self hn_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left (mpTrailingTail_le_unit_aspect hn hk hτ0 hτ_le)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hn_pos.le) hlam)
  have hΔ : (m : ℝ) * (n : ℝ) * lam_max * ((quantizerResolution R_Q B_Q ^ 2 / Real.pi) *
        (1 - (k : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ) / 2)) =
      (4 * (m : ℝ) * (n : ℝ) * lam_max * R_Q ^ 2 / (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) *
        (1 - (k : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ) / 2) := by
    rw [quantizerResolution_def]; field_simp [hden, Real.pi_ne_zero]; ring
  have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
  have hsq_ge : (1 - (k : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ) / 2) ≤
      (n : ℝ) * (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 := by
    rw [← sub_nonneg, show (n : ℝ) * (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 -
        (1 - (k : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ) / 2) =
        (k : ℝ) * (2 * (n : ℝ) - (k : ℝ)) / (4 * (n : ℝ)) by field_simp [hn_pos.ne']; ring]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith)) (by positivity)
  refine ⟨add_le_add (hmul.trans_eq hΔ) le_rfl, add_le_add ?_ le_rfl⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsq_ge
    (div_nonneg (by positivity) (mul_nonneg Real.pi_pos.le (sq_nonneg _)))).trans_eq (by ring)

/-- **`1 / (n * m)`-normalized Marchenko–Pastur bound at unit aspect ratio (`n = d`)**. -/
theorem caldera_informal_mp_bound_unit_aspect {n d m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnd : n = d) (X : Matrix (Fin m) (Fin d) ℝ) (hk : k ≤ n) {B_Q : ℕ} (hBQ : 1 ≤ B_Q)
    {R_Q τ_sq : ℝ} (hτ0 : 0 ≤ τ_sq) (hτ_le : τ_sq ≤ quantizerResolution R_Q B_Q ^ 2 / 4)
    (ε : ℝ) :
    let lam_max := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩
    ((m : ℝ) * (d : ℝ) * lam_max * mpTrailingTail ((n : ℝ) / (d : ℝ)) τ_sq n k) /
        ((n : ℝ) * (m : ℝ)) + ε ≤
      (4 * (d : ℝ) * lam_max * R_Q ^ 2 / (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) *
        (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 + ε := by
  intro lam_max
  obtain ⟨hn_pos, hm_pos⟩ : (0 : ℝ) < n ∧ (0 : ℝ) < m := ⟨Nat.cast_pos.mpr hn, Nat.cast_pos.mpr hm⟩
  obtain ⟨h1, h2⟩ := caldera_mp_asymptotic_bound_unit_aspect hn hnd X hk hBQ hτ0 hτ_le 0
  simp only [add_zero] at h1 h2
  refine add_le_add ((div_le_div_of_nonneg_right (h1.trans h2) (mul_pos hn_pos hm_pos).le).trans_eq
    ?_) le_rfl
  dsimp only [lam_max]
  field_simp [hn_pos.ne', hm_pos.ne', (two_pow_sub_one_pos hBQ).ne', Real.pi_ne_zero]

/-! ### 4. Average Low-Rank Bit-Budget Identity and Tradeoff Regimes (i) & (ii) -/

/-- **Average low-rank bit-budget identity**: the mean of `B_L` and `B_R` asymptotic expressions
equals `(1 / 2) * log₂((8 k / ε) * (σ_1³ / σ_k) * (λ_max / λ_min) * √(n d))`. -/
theorem avg_lowRank_bit_budget_eq {n d m k : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (hk : 1 ≤ k) (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (hσk : 0 < (toEuclideanLin (X * Aᵀ)).singularValues (k - 1))
    (hmin : 0 < (posSemidef_rowGram X).isHermitian.eigenvalues₀
      ⟨m - 1, by rw [Fintype.card_fin]; omega⟩) {ε : ℝ} (hε : 0 < ε) :
    let σ_1 := (toEuclideanLin (X * Aᵀ)).singularValues 0
    let σ_k := (toEuclideanLin (X * Aᵀ)).singularValues (k - 1)
    let lam_max := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩
    let lam_min := (posSemidef_rowGram X).isHermitian.eigenvalues₀
      ⟨m - 1, by rw [Fintype.card_fin]; omega⟩
    ((1 : ℝ) / 2) *
      (Real.logb 2 (4 * (σ_1 ^ 2 / σ_k) *
          Real.sqrt (((n : ℝ) * (k : ℝ) / ε) * (lam_max / lam_min))) +
        Real.logb 2 (2 * σ_1 * Real.sqrt (((k : ℝ) * (d : ℝ) / ε) * (lam_max / lam_min)))) =
      ((1 : ℝ) / 2) * Real.logb 2 ((8 * (k : ℝ) / ε) * (σ_1 ^ 3 / σ_k) * (lam_max / lam_min) *
        Real.sqrt ((n : ℝ) * (d : ℝ))) := by
  intro σ_1 σ_k lam_max lam_min
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hσ1 : 0 < σ_1 :=
    hσk.trans_le ((toEuclideanLin (X * Aᵀ)).singularValues_antitone (Nat.zero_le _))
  have hmax : 0 < lam_max := by
    have h1 : 0 < (1 / (m : ℝ)) * (toEuclideanLin X).singularValues (m - 1) ^ 2 := by
      rwa [← eigenvalues₀_rowGram_eq_singularValues_sq X hm (by omega)]
    dsimp only [lam_max]; rw [eigenvalues₀_scaledHessian_eq_singularValues_sq X hm hd]
    exact h1.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      ((toEuclideanLin X).singularValues_nonneg _)
      ((toEuclideanLin X).singularValues_antitone (Nat.zero_le _)) 2) (by positivity))
  rw [← Real.logb_mul (by positivity) (by positivity)]; congr 2
  have hrad : Real.sqrt (((n : ℝ) * (k : ℝ) / ε) * (lam_max / lam_min)) *
      Real.sqrt (((k : ℝ) * (d : ℝ) / ε) * (lam_max / lam_min)) =
      ((k : ℝ) / ε) * (lam_max / lam_min) * Real.sqrt ((n : ℝ) * (d : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), show (((n : ℝ) * (k : ℝ) / ε) * (lam_max / lam_min)) *
      (((k : ℝ) * (d : ℝ) / ε) * (lam_max / lam_min)) =
      (((k : ℝ) / ε) * (lam_max / lam_min)) ^ 2 * ((n : ℝ) * (d : ℝ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  calc _ = 8 * (σ_1 ^ 3 / σ_k) * (Real.sqrt (((n : ℝ) * (k : ℝ) / ε) * (lam_max / lam_min)) *
        Real.sqrt (((k : ℝ) * (d : ℝ) / ε) * (lam_max / lam_min))) := by ring
    _ = _ := by rw [hrad]; ring

/-- Under `ε = n * m * ε₀`, the average bit-budget argument equals
`8 * (k * σ_1³ / (m * ε₀ * σ_k)) * (λ_max / λ_min) * √(d / n)`. -/
theorem avg_lowRank_bit_budget_normalized_eq {n d m k : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let σ_1 := (toEuclideanLin (X * Aᵀ)).singularValues 0
    let σ_k := (toEuclideanLin (X * Aᵀ)).singularValues (k - 1)
    let lam_max := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩
    let lam_min := (posSemidef_rowGram X).isHermitian.eigenvalues₀
      ⟨m - 1, by rw [Fintype.card_fin]; omega⟩
    (8 * (k : ℝ) / ((n : ℝ) * (m : ℝ) * ε₀)) * (σ_1 ^ 3 / σ_k) * (lam_max / lam_min) *
        Real.sqrt ((n : ℝ) * (d : ℝ)) =
      8 * ((k : ℝ) * σ_1 ^ 3 / ((m : ℝ) * ε₀ * σ_k)) * (lam_max / lam_min) *
        Real.sqrt ((d : ℝ) / (n : ℝ)) := by
  intro σ_1 σ_k lam_max lam_min
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt : Real.sqrt ((n : ℝ) * (d : ℝ)) / (n : ℝ) = Real.sqrt ((d : ℝ) / (n : ℝ)) := by
    rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_mul (Nat.cast_nonneg n),
      div_eq_div_iff hn_pos.ne' (Real.sqrt_pos.mpr hn_pos).ne', mul_right_comm,
      Real.mul_self_sqrt hn_pos.le, mul_comm]
  rw [← hsqrt]; field_simp [hn_pos.ne', hm_pos.ne', hε₀.ne']

/-- **Tradeoff Regime (i) (`k ≪ n`, increasing backbone bit-budget `B_Q`):**
when `B_Q ≥ log₂(2 R_Q (π ε)^{-1/2} √(n m d λ_max) + 1)`, both MP bounds are `≤ 2 * ε`. -/
theorem caldera_regime_one_le_two_eps {n d m k : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (X : Matrix (Fin m) (Fin d) ℝ) (hk : k ≤ n) {B_Q : ℕ} (hBQ1 : 1 ≤ B_Q) {R_Q τ_sq ε : ℝ}
    (hRQ : 0 ≤ R_Q) (hε : 0 < ε) (hτ0 : 0 ≤ τ_sq)
    (hτ_le : τ_sq ≤ quantizerResolution R_Q B_Q ^ 2 / 4)
    (hBQ : Real.logb 2 (2 * R_Q * (Real.pi * ε) ^ (-(1 / 2 : ℝ)) *
      Real.sqrt ((n : ℝ) * (m : ℝ) * (d : ℝ) *
        (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; omega⟩) + 1) ≤ (B_Q : ℝ)) :
    let lam_max := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩
    (4 * (n : ℝ) * (m : ℝ) * (d : ℝ) * lam_max * R_Q ^ 2 /
        (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) * (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 + ε ≤ 2 * ε ∧
      (m : ℝ) * (d : ℝ) * lam_max * mpTrailingTail ((n : ℝ) / (d : ℝ)) τ_sq n k + ε ≤ 2 * ε := by
  intro lam_max
  have hlam : 0 ≤ lam_max := (posSemidef_scaledHessian X).eigenvalues₀_nonneg _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi_eps : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  let T := 2 * R_Q * (Real.pi * ε) ^ (-(1 / 2 : ℝ)) *
    Real.sqrt ((n : ℝ) * (m : ℝ) * (d : ℝ) * lam_max)
  have hT_nn : 0 ≤ T := by dsimp [T]; positivity
  have hpow : T + 1 ≤ (2 : ℝ) ^ B_Q :=
    Real.rpow_natCast (2 : ℝ) B_Q ▸ (Real.logb_le_iff_le_rpow (by norm_num) (by linarith)).mp hBQ
  have hden_pos : 0 < ((2 : ℝ) ^ B_Q - 1) ^ 2 := sq_pos_of_pos (two_pow_sub_one_pos hBQ1)
  have hT_sq : T ^ 2 = 4 * (n : ℝ) * (m : ℝ) * (d : ℝ) * lam_max * R_Q ^ 2 / (Real.pi * ε) := by
    dsimp [T]; have hrpow_sq : ((Real.pi * ε) ^ (-(1 / 2 : ℝ))) ^ 2 = (Real.pi * ε)⁻¹ := by
      rw [Real.rpow_neg hpi_eps.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hpi_eps.le]
    rw [mul_pow, mul_pow, mul_pow, hrpow_sq, Real.sq_sqrt (by positivity)]
    field_simp [hpi_eps.ne']; ring
  have hbase_le : 4 * (n : ℝ) * (m : ℝ) * (d : ℝ) * lam_max * R_Q ^ 2 /
      (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2) ≤ ε := by
    rw [div_le_iff₀ (mul_pos Real.pi_pos hden_pos)]
    have hsq_le : T ^ 2 ≤ ((2 : ℝ) ^ B_Q - 1) ^ 2 := pow_le_pow_left₀ hT_nn (by linarith) 2
    rw [hT_sq, div_le_iff₀ hpi_eps] at hsq_le; linarith
  have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
  have hfac_nn : 0 ≤ 1 - (k : ℝ) / (2 * (n : ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hfac_le : 1 - (k : ℝ) / (2 * (n : ℝ)) ≤ 1 := by
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) k) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
  have huniv := caldera_mp_asymptotic_bound_universal hn hd X hk hBQ1 hτ0 hτ_le ε
  dsimp only at huniv
  have hn_sub : (n : ℝ) - (k : ℝ) / 2 ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨(add_le_add ?_ le_rfl).trans_eq (by ring),
    huniv.trans ((add_le_add ?_ le_rfl).trans_eq (by ring))⟩
  · exact ((mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)).trans_eq (mul_one _)).trans
      hbase_le
  · exact ((mul_le_mul_of_nonneg_left hn_sub (by positivity)).trans_eq
      (by dsimp only [lam_max]; ring)).trans hbase_le

/-- **Tradeoff Regime (ii) (`k = Ω(n)`, increasing target rank `k` for fixed `B_Q`):**
when `2 n - (2^{B_Q} - 1) R_Q⁻¹ (π ε)^{1/2} (m d λ_max)^{-1/2} √n ≤ k ≤ n`, both the squared-factor
MP bound and (for `n = d`) the unit-aspect MP bound are `≤ 2 * ε`. -/
theorem caldera_regime_two_le_two_eps {n d m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnd : n = d)
    (X : Matrix (Fin m) (Fin d) ℝ) (hk : k ≤ n) {B_Q : ℕ} (hBQ1 : 1 ≤ B_Q) {R_Q τ_sq ε : ℝ}
    (hRQ : 0 < R_Q) (hlam : 0 < (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩) (hε : 0 < ε) (hτ0 : 0 ≤ τ_sq)
    (hτ_le : τ_sq ≤ quantizerResolution R_Q B_Q ^ 2 / 4)
    (hk_ge : 2 * (n : ℝ) - ((2 : ℝ) ^ B_Q - 1) * R_Q⁻¹ * (Real.pi * ε) ^ (1 / 2 : ℝ) *
      ((m : ℝ) * (d : ℝ) * (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩) ^ (-(1 / 2 : ℝ)) * Real.sqrt (n : ℝ) ≤ (k : ℝ)) :
    let lam_max := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩
    (4 * (n : ℝ) * (m : ℝ) * (d : ℝ) * lam_max * R_Q ^ 2 /
        (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) * (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 + ε ≤ 2 * ε ∧
      (m : ℝ) * (d : ℝ) * lam_max * mpTrailingTail ((n : ℝ) / (d : ℝ)) τ_sq n k + ε ≤ 2 * ε := by
  intro lam_max; subst hnd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi_eps : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  have hmd_lam : 0 < (m : ℝ) * (n : ℝ) * lam_max :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hm) hn_pos) hlam
  have hden_pos : 0 < (2 : ℝ) ^ B_Q - 1 := two_pow_sub_one_pos hBQ1
  let Bnd := ((2 : ℝ) ^ B_Q - 1) * R_Q⁻¹ * (Real.pi * ε) ^ (1 / 2 : ℝ) *
    ((m : ℝ) * (n : ℝ) * lam_max) ^ (-(1 / 2 : ℝ)) * Real.sqrt (n : ℝ)
  have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
  have hsq_le : (2 * (n : ℝ) - (k : ℝ)) ^ 2 ≤ Bnd ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by dsimp [Bnd, lam_max]; linarith) 2
  have hBnd_sq : Bnd ^ 2 = ((2 : ℝ) ^ B_Q - 1) ^ 2 * Real.pi * ε * (n : ℝ) /
      ((m : ℝ) * (n : ℝ) * lam_max * R_Q ^ 2) := by
    dsimp [Bnd]; have h1 : ((Real.pi * ε) ^ (1 / 2 : ℝ)) ^ 2 = Real.pi * ε := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hpi_eps.le]
    have h2 : (((m : ℝ) * (n : ℝ) * lam_max) ^ (-(1 / 2 : ℝ))) ^ 2 =
        ((m : ℝ) * (n : ℝ) * lam_max)⁻¹ := by
      rw [Real.rpow_neg hmd_lam.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hmd_lam.le]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, h1, h2, Real.sq_sqrt hn_pos.le]
    field_simp [hRQ.ne', hmd_lam.ne']
  obtain ⟨hmp1, hmp2⟩ := caldera_mp_asymptotic_bound_unit_aspect hn rfl X hk hBQ1 hτ0 hτ_le ε
  suffices hterm_le : (4 * (n : ℝ) * (m : ℝ) * (n : ℝ) * lam_max * R_Q ^ 2 /
      (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) * (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 ≤ ε from
    ⟨by linarith, by linarith⟩
  rw [show (4 * (n : ℝ) * (m : ℝ) * (n : ℝ) * lam_max * R_Q ^ 2 /
      (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) * (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 =
      ((m : ℝ) * (n : ℝ) * lam_max * R_Q ^ 2 /
        ((n : ℝ) * Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) * (2 * (n : ℝ) - (k : ℝ)) ^ 2 by
    field_simp [hn_pos.ne', hden_pos.ne', Real.pi_ne_zero]; ring]
  refine (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq ?_
  have hlam_ne : lam_max ≠ 0 := hlam.ne'
  rw [hBnd_sq]; field_simp [hn_pos.ne', hden_pos.ne', pi_ne_zero, hRQ.ne', hmd_lam.ne', hlam_ne]

/-- **Counterexample to the literal unparenthesized exponent `m * d * λ_max ^ (-1/2)` in
Tradeoff Regime (ii)** at `n = m = d = 4, k = 0, R_Q = 1, B_Q = 2, λ_max = 1, ε = 1 / π`. -/
theorem not_caldera_regime_two_literal_exponent :
    let n : ℕ := 4; let m : ℕ := 4; let d : ℕ := 4; let k : ℕ := 0
    let R_Q : ℝ := 1; let B_Q : ℕ := 2; let lam_max : ℝ := 1; let ε : ℝ := 1 / Real.pi
    let W : Matrix (Fin 4) (Fin 4) ℝ := 0; let X : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ) • 1
    let M : Matrix (Fin 4) (Fin 4) ℝ := 0; let D : Fin 4 → ℝ := fun _ ↦ 4
    2 * (n : ℝ) - ((2 : ℝ) ^ B_Q - 1) * R_Q⁻¹ * (Real.pi * ε) ^ (1 / 2 : ℝ) *
        ((m : ℝ) * (d : ℝ) * lam_max ^ (-(1 / 2 : ℝ))) * Real.sqrt (n : ℝ) ≤ (k : ℝ) ∧
      2 * ε < (4 * (n : ℝ) * (m : ℝ) * (d : ℝ) * lam_max * R_Q ^ 2 /
          (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) * (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 + ε ∧
      scaledHessian X = 1 ∧
      (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩ = lam_max ∧
      IsStrictlyUpperTriangular M ∧ Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ ∧
      (∀ u_Q, IsMatrixUnsaturated R_Q (ldlqInput R_Q B_Q W M u_Q)) ∧
      ∀ {T_out : ℕ}, 1 ≤ T_out → ∀ (T_in B_L B_R : ℕ),
        2 * ε < ∫ ω, (let out := caldera W X M k R_Q B_Q B_L B_R T_out T_in ω
          calderaObjective W X out.1 out.2.1 out.2.2) ∂calderaDitherMeasure 4 4 0 T_out T_in := by
  intro n m d k R_Q B_Q lam_max ε W X M D
  have hlit : 2 * (n : ℝ) - ((2 : ℝ) ^ B_Q - 1) * R_Q⁻¹ * (Real.pi * ε) ^ (1 / 2 : ℝ) *
      ((m : ℝ) * (d : ℝ) * lam_max ^ (-(1 / 2 : ℝ))) * Real.sqrt (n : ℝ) ≤ (k : ℝ) := by
    dsimp only [n, m, d, k, R_Q, B_Q, lam_max]
    rw [mul_one_div_cancel Real.pi_ne_zero, Real.one_rpow, Real.one_rpow]; push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hmp_gt : 2 * ε < (4 * (n : ℝ) * (m : ℝ) * (d : ℝ) * lam_max * R_Q ^ 2 /
      (Real.pi * ((2 : ℝ) ^ B_Q - 1) ^ 2)) * (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 + ε := by
    dsimp only [n, m, d, k, R_Q, B_Q, lam_max, ε]; push_cast
    rw [show (4 * (4 : ℝ) * 4 * 4 * 1 * 1 ^ 2 / (Real.pi * ((2 : ℝ) ^ 2 - 1) ^ 2)) *
        (1 - (0 : ℝ) / (2 * 4)) ^ 2 + 1 / Real.pi = (265 / 9) * (1 / Real.pi) by
      field_simp [Real.pi_ne_zero]; norm_num]
    exact mul_lt_mul_of_pos_right (by norm_num) (one_div_pos.mpr Real.pi_pos)
  have hH_eq : scaledHessian X = 1 := by
    rw [scaledHessian_def]; ext i j; simp [X, Matrix.transpose_smul, smul_smul]; ring
  have hlam_eq : (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩ = lam_max :=
    (maxEigenvalue_scaledGram_eq X (posSemidef_scaledHessian X)).trans
      (by rw [show ‖X‖ = 2 by simp [X, norm_smul]]; norm_num [lam_max])
  have hM : IsStrictlyUpperTriangular M := isStrictlyUpperTriangular_iff.mpr fun _ _ _ ↦ rfl
  have hLDL : Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ := by
    ext i j; simp [X, M, D, Matrix.one_apply]; by_cases h : i = j <;> simp [h]; norm_num
  have hunsat : ∀ u_Q, IsMatrixUnsaturated R_Q (ldlqInput R_Q B_Q W M u_Q) := fun u_Q ↦ by
    rw [ldlqInput_def, isMatrixUnsaturated_iff]; intro i j; simp [W, M, R_Q]
  refine ⟨hlit, hmp_gt, hH_eq, hlam_eq, hM, hLDL, hunsat, fun {T_out} hT_out T_in B_L B_R ↦ ?_⟩
  have hq_sq : ∀ u : ℝ, ditheredScalarQuantize 1 2 0 u ^ 2 = 1 / 9 := fun u ↦ by
    have hΔ : quantizerResolution 1 2 = 2 / 3 := by rw [quantizerResolution_def]; norm_num
    have hfl : ⌊((0 : ℝ) + 1) / (2 / 3)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [ditheredScalarQuantize_def]
    simp only [show ¬((0 : ℝ) ≤ -1) by norm_num, show ¬((1 : ℝ) ≤ 0) by norm_num,
      Nat.succ_ne_zero, or_self, ite_false, hΔ, hfl, Int.toNat_one]; split_ifs <;> norm_num
  let L0 : Matrix (Fin 4) (Fin 0) ℝ := 0; let R0 : Matrix (Fin 0) (Fin 4) ℝ := 0
  have hLR_zero : ∀ (L : Matrix (Fin 4) (Fin 0) ℝ) (R : Matrix (Fin 0) (Fin 4) ℝ),
      L = L0 ∧ R = R0 := fun _ _ ↦ ⟨by ext _ j; exact Fin.elim0 j, by ext i _; exact Fin.elim0 i⟩
  have hQ_frob : ∀ {A' : Matrix (Fin 4) (Fin 4) ℝ}, A' = 0 → ∀ u_Q : Matrix (Fin 4) (Fin 4) ℝ,
      calderaObjective W X (ldlqQuantize 1 2 A' M u_Q) L0 R0 = 64 / 9 := fun {A'} hA' u_Q ↦ by
    subst hA'; have hinp : ldlqInput 1 2 0 M u_Q = 0 := by simp [ldlqInput_def, M]
    have hentry : ∀ i j : Fin 4, ((ldlqQuantize 1 2 0 M u_Q + L0 * R0 - W) * Xᵀ) i j =
        2 * ditheredScalarQuantize 1 2 0 (u_Q i j) := fun i j ↦ by
      rw [show (ldlqQuantize 1 2 0 M u_Q + L0 * R0 - W) * Xᵀ = (2 : ℝ) • ldlqQuantize 1 2 0 M u_Q
          by simp [show L0 * R0 = 0 by ext a b; simp [L0, R0], W, X, Matrix.transpose_smul],
        Matrix.smul_apply, smul_eq_mul, ldlqQuantize_apply 1 2 0 hM u_Q i j, hinp,
        Matrix.zero_apply]
    rw [calderaObjective_def, Matrix.frobNorm_sq_eq_sum_sq]; simp_rw [hentry, mul_pow, hq_sq]
    norm_num
  have hrun_val : ∀ (T : ℕ)
      (state : (Matrix (Fin 4) (Fin 0) ℝ × Matrix (Fin 0) (Fin 4) ℝ) × CalderaDecomp 4 4 0)
      (ω : Fin T → CalderaStepDither 4 4 0 T_in),
      calderaObjective W X state.2.1 state.2.2.1 state.2.2.2 = 64 / 9 →
      let out := (calderaRunOuter W X M R_Q B_Q B_L B_R T_in T state ω).2
      calderaObjective W X out.1 out.2.1 out.2.2 = 64 / 9 := by
    intro T; induction T with
    | zero => intro _ _ h; exact h
    | succ T ih =>
        intro state ω h; refine ih _ _ ?_; rw [calderaOuterStep_def]; dsimp only; split_ifs
        · set LR := lplrFactorize (W - ldlqQuantize R_Q B_Q (W - state.1.1 * state.1.2) M (ω 0).1)
            X 0 (lplrDynamicRangeL _ X) B_L (lplrDynamicRangeR _ X 0) B_R T_in
            (ω 0).2.1.1 (ω 0).2.1.2 (ω 0).2.2
          obtain ⟨hL, hR⟩ := hLR_zero LR.1 LR.2; obtain ⟨hLs, hRs⟩ := hLR_zero state.1.1 state.1.2
          rw [hL, hR]; exact hQ_frob (by rw [hLs, hRs]; ext i j; simp [W, L0, R0]) (ω 0).1
        · exact h
  have hconst_obj : ∀ ω : Fin T_out → CalderaStepDither 4 4 0 T_in,
      (let out := caldera W X M k R_Q B_Q B_L B_R T_out T_in ω
       calderaObjective W X out.1 out.2.1 out.2.2) = 64 / 9 := fun ω ↦ by
    obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le' hT_out
    apply hrun_val T; dsimp only [calderaIterOne, k, R_Q, B_Q]
    set LR := lplrFactorize (W - ldlqQuantize 1 2 W M (ω 0).1) X 0 (lplrDynamicRangeL _ X) B_L
      (lplrDynamicRangeR _ X 0) B_R T_in (ω 0).2.1.1 (ω 0).2.1.2 (ω 0).2.2
    obtain ⟨hL, hR⟩ := hLR_zero LR.1 LR.2; rw [hL, hR]; exact hQ_frob rfl (ω 0).1
  simp_rw [hconst_obj]; rw [integral_const, probReal_univ, one_smul]
  linarith [show 2 * ε < 1 by
    dsimp [ε]; rw [mul_one_div, div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]]

/-! ### 5. Concrete Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

/-- **Joint non-vacuity witness on `2 × 2` matrices (`n = d = m = 2`, `k = 1`).**
Deterministic bit-budgets `(B_L, B_R) = (12, 5)` satisfy all hypotheses of the formal `CALDERA`
error bounds across 100% of `LDLQ` realizations (`σ_1 ∈ [√2, 2]`) and strictly improve over
vanilla `LDLQ` (`QuIP`) for every `1 ≤ T_out` and `T_in : ℕ`. -/
theorem exists_caldera_nonvacuous_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 0; let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := 0; let D : Fin 2 → ℝ := fun _ ↦ 1
    ∃ B_L B_R : ℕ,
      1 ≤ B_L ∧ 1 ≤ B_R ∧ (scaledHessian X).PosDef ∧
      (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩ = 1 / 2 ∧
      (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
        ⟨1, by rw [Fintype.card_fin]; omega⟩ = 1 / 2 ∧
      IsStrictlyUpperTriangular M ∧ Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ ∧
      (∀ u_Q, IsMatrixUnsaturated 1 (ldlqInput 1 1 W M u_Q)) ∧
      (∀ u_Q, let σ := (toEuclideanLin (X * (W - ldlqQuantize 1 1 W M u_Q)ᵀ)).singularValues 0
        Real.sqrt 2 ≤ σ ∧ σ ≤ 2) ∧
      (∀ u_Q, let A := W - ldlqQuantize 1 1 W M u_Q
        max (Real.logb 2 (2 * (toEuclideanLin (X * Aᵀ)).singularValues 0 *
            Real.sqrt (((2 * 1 : ℝ) / 1) *
              ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
                ⟨0, by rw [Fintype.card_fin]; omega⟩ /
                (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
                ⟨1, by rw [Fintype.card_fin]; omega⟩)) + 1))
          (Real.logb 2 ((4 * 36 * (toEuclideanLin (X * Aᵀ)).singularValues 0 /
            ((toEuclideanLin (X * Aᵀ)).singularValues 0 * Real.log 2)) * (Real.sqrt 2 +
            Real.sqrt 1 + Real.sqrt (Real.log (8 * Matrix.frobNorm (X * Aᵀ) ^ 2 / 1))))) ≤
          (B_L : ℝ)) ∧
      (∀ u_Q, let A := W - ldlqQuantize 1 1 W M u_Q
        Real.logb 2 (4 * ((toEuclideanLin (X * Aᵀ)).singularValues 0 ^ 2 /
            (toEuclideanLin (X * Aᵀ)).singularValues 0) * Real.sqrt (((1 * 2 : ℝ) / 1) *
              ((posSemidef_scaledHessian X).isHermitian.eigenvalues₀
                ⟨0, by rw [Fintype.card_fin]; omega⟩ /
                (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
                ⟨1, by rw [Fintype.card_fin]; omega⟩)) + 1) ≤ (B_R : ℝ)) ∧
      ∀ {T_out : ℕ}, 1 ≤ T_out → ∀ (T_in : ℕ),
        (∀ ω, let out := caldera W X M 1 1 1 B_L B_R T_out T_in ω
          IsMatrixInCodebook (quantizerCodebook 1 1) out.1 ∧ (out.2.1 * out.2.2).rank ≤ 1) ∧
        ∫ ω, (let out := caldera W X M 1 1 1 B_L B_R T_out T_in ω
            calderaObjective W X out.1 out.2.1 out.2.2) ∂calderaDitherMeasure 2 2 1 T_out T_in ≤
          (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ 1 ≤ (i : ℕ)),
            ∫ u_Q, (posSemidef_eta_diagonal_mul_transpose (ldlqError 1 1 W M u_Q)
              (fun _ ↦ zero_le_one)).isHermitian.eigenvalues₀ i
              ∂uniformMatrixMeasure (Fin 2) (Fin 2)) + 1 ∧
        ∫ ω, (let out := caldera W X M 1 1 1 B_L B_R T_out T_in ω
            calderaObjective W X out.1 out.2.1 out.2.2) ∂calderaDitherMeasure 2 2 1 T_out T_in <
          ∫ u_Q, Matrix.frobNorm ((ldlqQuantize 1 1 W M u_Q - W) * Xᵀ) ^ 2
            ∂uniformMatrixMeasure (Fin 2) (Fin 2) := by
  intro W X M D; refine ⟨12, 5, by decide, by decide, ?_⟩
  have hH_eq : scaledHessian X = Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
    ext i j; simp [scaledHessian_def, X, Matrix.diagonal_apply, Matrix.one_apply]
  have hH_pd : (scaledHessian X).PosDef := hH_eq ▸ Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hσX (i : Fin 2) : (toEuclideanLin X).singularValues i = 1 := by
    rw [show X = Matrix.diagonal fun _ : Fin 2 ↦ (1 : ℝ) by
        ext a b; simp [X, Matrix.diagonal_apply, Matrix.one_apply],
      toEuclideanLin_eq_toLin_orthonormal]
    simpa using Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
      (fun _ : Fin 2 ↦ (1 : ℝ)) (Equiv.refl _) (fun _ _ _ ↦ by simp) i
  let lam0 := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
    ⟨0, by rw [Fintype.card_fin]; omega⟩
  let lam1 := (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
    ⟨1, by rw [Fintype.card_fin]; omega⟩
  have heig0 : lam0 = 1 / 2 := by
    dsimp only [lam0]; rw [eigenvalues₀_scaledHessian_eq_singularValues_sq X (by omega) (by omega),
      (congrArg (toEuclideanLin X).singularValues (rfl : (0 : ℕ) = ((0 : Fin 2) : ℕ))).trans
        (hσX 0)]; norm_num
  have heig1 : lam1 = 1 / 2 := by
    dsimp only [lam1]; rw [eigenvalues₀_scaledHessian_eq_singularValues_sq X (by omega) (by omega),
      (congrArg (toEuclideanLin X).singularValues (rfl : (1 : ℕ) = ((1 : Fin 2) : ℕ))).trans
        (hσX 1)]; norm_num
  have hM : IsStrictlyUpperTriangular M := isStrictlyUpperTriangular_iff.mpr fun _ _ _ ↦ rfl
  have hLDL : Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ := by
    ext i j; simp [X, M, D, Matrix.one_apply]
  have hunsat : ∀ u_Q, IsMatrixUnsaturated 1 (ldlqInput 1 1 W M u_Q) := fun u_Q ↦ by
    rw [ldlqInput_def, isMatrixUnsaturated_iff]; intro i j; simp [W, M]
  have hq_pm1 : ∀ u : ℝ, ditheredScalarQuantize 1 1 0 u ^ 2 = 1 := fun u ↦ by
    have hΔ : quantizerResolution 1 1 = 2 := by rw [quantizerResolution_def]; norm_num
    have hfl : ⌊((0 : ℝ) + 1) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [ditheredScalarQuantize_def]
    simp only [show ¬((0 : ℝ) ≤ -1) by norm_num, show ¬((1 : ℝ) ≤ 0) by norm_num,
      Nat.succ_ne_zero, or_self, ite_false, hΔ, hfl, Int.toNat_zero]
    split_ifs <;> norm_num
  have hfrob_four : ∀ u_Q,
      Matrix.frobNorm (X * (W - ldlqQuantize 1 1 W M u_Q)ᵀ) ^ 2 = 4 := fun u_Q ↦ by
    have hinp : ldlqInput 1 1 W M u_Q = 0 := by simp [ldlqInput_def, W, M]
    have hentry : ∀ i j : Fin 2, (X * (W - ldlqQuantize 1 1 W M u_Q)ᵀ) i j ^ 2 = 1 := fun i j ↦ by
      rw [show (X * (W - ldlqQuantize 1 1 W M u_Q)ᵀ) i j =
          -ditheredScalarQuantize 1 1 0 (u_Q j i) by
        simp [X, W, ldlqQuantize_apply 1 1 0 hM u_Q j i, hinp], neg_sq, hq_pm1]
    rw [Matrix.frobNorm_sq_eq_sum_sq]; simp_rw [hentry]; norm_num
  have hσ_bounds : ∀ u_Q,
      let σ := (toEuclideanLin (X * (W - ldlqQuantize 1 1 W M u_Q)ᵀ)).singularValues 0
      Real.sqrt 2 ≤ σ ∧ σ ≤ 2 := fun u_Q ↦ by
    let B := X * (W - ldlqQuantize 1 1 W M u_Q)ᵀ
    have htrunc0 : svdTruncate (Matrix.canonicalFullSVD B) 0 = 0 := by
      rw [svdTruncate_def]; ext i j; rw [Matrix.mul_apply]; simp
    obtain ⟨_, hsum_Ico, _, _⟩ :=
      eckart_young_mirsky_svd B (Matrix.canonicalFullSVD B) (Matrix.isFullSVD_canonicalFullSVD B) 0
    rw [htrunc0, sub_zero, hfrob_four u_Q, show min 2 2 = 2 by rfl,
      show Finset.Ico 0 2 = ({0, 1} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton] at hsum_Ico
    have h0_nn := (toEuclideanLin B).singularValues_nonneg 0
    have h1_nn := (toEuclideanLin B).singularValues_nonneg 1
    have h1_le_0 := (toEuclideanLin B).singularValues_antitone (show 0 ≤ 1 by decide)
    exact ⟨(Real.sqrt_le_iff).mpr ⟨h0_nn, by nlinarith⟩, by nlinarith⟩
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hBL_ok : ∀ u_Q, let A := W - ldlqQuantize 1 1 W M u_Q
      max (Real.logb 2 (2 * (toEuclideanLin (X * Aᵀ)).singularValues 0 *
          Real.sqrt (((2 * 1 : ℝ) / 1) * (lam0 / lam1)) + 1))
        (Real.logb 2 ((4 * 36 * (toEuclideanLin (X * Aᵀ)).singularValues 0 /
          ((toEuclideanLin (X * Aᵀ)).singularValues 0 * Real.log 2)) * (Real.sqrt 2 +
          Real.sqrt 1 + Real.sqrt (Real.log (8 * Matrix.frobNorm (X * Aᵀ) ^ 2 / 1))))) ≤
        ((12 : ℕ) : ℝ) := fun u_Q ↦ by
    dsimp only; obtain ⟨hlo, hhi⟩ := hσ_bounds u_Q
    set σ := (toEuclideanLin (X * (W - ldlqQuantize 1 1 W M u_Q)ᵀ)).singularValues 0
    have hσ_pos : 0 < σ := (Real.sqrt_pos.mpr (by norm_num)).trans_le hlo
    rw [heig0, heig1, hfrob_four u_Q, max_le_iff]; constructor
    · rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast,
        show Real.sqrt (((2 * 1 : ℝ) / 1) * ((1 / 2 : ℝ) / (1 / 2))) = Real.sqrt 2 by
          congr 1; norm_num]
      nlinarith
    · have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv_le : 4 * 36 * σ / (σ * Real.log 2) ≤ 288 := by
        rw [show 4 * 36 * σ / (σ * Real.log 2) = 144 / Real.log 2 by
          field_simp [hσ_pos.ne']; norm_num, div_le_iff₀ (by positivity)]; linarith
      have hlog32_le : Real.sqrt (Real.log (8 * 4 / 1)) ≤ 6 := by
        rw [Real.sqrt_le_left (by norm_num)]
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 * 4 / 1)]
      have hsum_le : Real.sqrt 2 + Real.sqrt 1 + Real.sqrt (Real.log (8 * 4 / 1)) ≤ 9 := by
        rw [Real.sqrt_one]; linarith
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
      linarith [mul_le_mul hdiv_le hsum_le (by positivity) (by norm_num),
        show ((2 : ℝ) ^ (12 : ℕ)) = 4096 by norm_num]
  have hBR_ok : ∀ u_Q, let A := W - ldlqQuantize 1 1 W M u_Q
      Real.logb 2 (4 * ((toEuclideanLin (X * Aᵀ)).singularValues 0 ^ 2 /
          (toEuclideanLin (X * Aᵀ)).singularValues 0) *
          Real.sqrt (((1 * 2 : ℝ) / 1) * (lam0 / lam1)) + 1) ≤ ((5 : ℕ) : ℝ) := fun u_Q ↦ by
    dsimp only; obtain ⟨hlo, hhi⟩ := hσ_bounds u_Q
    have hσ_pos : 0 < (toEuclideanLin (X * (W - ldlqQuantize 1 1 W M u_Q)ᵀ)).singularValues 0 :=
      (Real.sqrt_pos.mpr (by norm_num)).trans_le hlo
    rw [heig0, heig1, Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast,
      sq, mul_div_cancel_right₀ _ hσ_pos.ne',
      show Real.sqrt (((1 * 2 : ℝ) / 1) * ((1 / 2 : ℝ) / (1 / 2))) = Real.sqrt 2 by
        congr 1; norm_num]
    nlinarith [show ((2 : ℝ) ^ (5 : ℕ)) = 32 by norm_num]
  refine ⟨hH_pd, heig0, heig1, hM, hLDL, hunsat, hσ_bounds, hBL_ok, hBR_ok,
    fun {T_out} hT_out T_in ↦ ?_⟩
  have hlam_min_pos : 0 < (posSemidef_scaledHessian X).isHermitian.eigenvalues₀
      ⟨2 - 1, by rw [Fintype.card_fin]; omega⟩ := by change 0 < lam1; rw [heig1]; norm_num
  have hσ_pos_all : ∀ u_Q,
      0 < (toEuclideanLin (X * (W - ldlqQuantize 1 1 W M u_Q)ᵀ)).singularValues (1 - 1) :=
    fun u_Q ↦ (Real.sqrt_pos.mpr (by norm_num)).trans_le (hσ_bounds u_Q).1
  have herr_pd := caldera_formal_approx_error_le_posDef W X le_rfl (by decide) hM D hLDL 1 1
    hlam_min_pos zero_lt_one hT_out T_in hσ_pos_all
    (fun u_Q ↦ by dsimp only; push_cast; exact hBL_ok u_Q)
    (fun u_Q ↦ by dsimp only; push_cast; exact hBR_ok u_Q)
  let hD : ∀ j, 0 ≤ D j :=
    (posSemidef_unitUpper_ldl_iff hM D).mp (hLDL ▸ posSemidef_transpose_mul_self X)
  have hhead_gt : (1 : ℝ) <
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ (i : ℕ) < 1),
        ∫ u_Q, (posSemidef_eta_diagonal_mul_transpose (ldlqError 1 1 W M u_Q)
          hD).isHermitian.eigenvalues₀ i ∂uniformMatrixMeasure (Fin 2) (Fin 2) := by
    let idx0 : Fin (Fintype.card (Fin 2)) := ⟨0, by rw [Fintype.card_fin]; decide⟩
    rw [show Finset.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ (i : ℕ) < 1) Finset.univ = {idx0}
        by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
           exact ⟨fun h ↦ Fin.ext (by simpa [idx0] using Nat.lt_one_iff.mp h),
             fun h ↦ by rw [h]; decide⟩, Finset.sum_singleton]
    have hge2 : ∀ u_Q, (2 : ℝ) ≤ (posSemidef_eta_diagonal_mul_transpose (ldlqError 1 1 W M u_Q)
        hD).isHermitian.eigenvalues₀ idx0 := fun u_Q ↦ by
      have heq := sq_singularValues_ldlq_mul_transpose_eq_eigenvalues₀ 1 1 W X hM hLDL u_Q
        (posSemidef_eta_diagonal_mul_transpose (ldlqError 1 1 W M u_Q) hD).isHermitian 0
      change (2 : ℝ) ≤ (posSemidef_eta_diagonal_mul_transpose (ldlqError 1 1 W M u_Q)
        hD).isHermitian.eigenvalues₀ ⟨(0 : Fin 2).1, _⟩
      rw [← heq, ← singularValues_sub_transpose_eq W (ldlqQuantize 1 1 W M u_Q) X]
      exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg 2) (hσ_bounds u_Q).1 2)
    have hmono := integral_mono (integrable_const (2 : ℝ))
      (integrable_eigenvalues₀_eta_diag 1 1 W hM hD idx0) hge2
    rw [integral_const, probReal_univ, one_smul] at hmono; linarith
  have heq_row := minEigenvalue_rowGram_eq_scaledHessian X (by decide)
  exact ⟨fun ω ↦ ⟨caldera_fst_mem_codebook W X hM 1 zero_le_one le_rfl 12 5 hT_out T_in ω,
      caldera_rank_le W X M 1 1 1 12 5 T_out T_in ω⟩, herr_pd.1,
    caldera_expected_error_lt_quip W X le_rfl le_rfl (by decide) hM D hLDL zero_le_one le_rfl
      hunsat (heq_row.symm ▸ hlam_min_pos) zero_lt_one hhead_gt hT_out T_in hσ_pos_all
      (fun u_Q ↦ by dsimp only; rw [heq_row]; push_cast; exact hBL_ok u_Q)
      (fun u_Q ↦ by dsimp only; rw [heq_row]; push_cast; exact hBR_ok u_Q)⟩

end Papers.arxiv_2405_18886
