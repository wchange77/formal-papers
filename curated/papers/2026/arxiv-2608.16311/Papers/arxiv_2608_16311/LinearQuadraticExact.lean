module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sandeep Banik and Naira Hovakimyan, "Flip-Team: Cooperative Takeover Games with Stochastic Human
Override", arXiv:2608.16311 (v1), https://arxiv.org/abs/2608.16311. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_16311.LinearQuadratic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Quadratic Exactness Conditions and Counterexamples

Formalizes the sharp scope and exactness conditions for Corollary 1 in
Section IV of Sandeep Banik and Naira Hovakimyan,
*Flip-Team: Cooperative Takeover Games with Stochastic Human Override* (`arXiv:2608.16311v1`,
`FT_LQ.tex`).

Specifically:
1. Under matrix-definiteness regime consistency (`LQRegimeConsistent`), meaning that at every step
   `k` each mode's switching decision agrees with a single global positive-definite /
   positive-semidefinite matrix-order branch, `paperValueFrom` coincides identically with
   `xᵀ lqMatrix x` for every `x ∈ ℝⁿ`, `lqPaperPolicy*` coincides with `paperPolicy*` and forms a
   pure Nash equilibrium, and when additionally `LQThresholdConsistent` holds, `optimalValueFrom`
   also equals `xᵀ lqMatrix x` and `lqPaperPolicy*` is globally team-optimal.
2. In the scalar case (`n = 1`), any symmetric `1 × 1` matrix is either positive definite or
   negative semidefinite, so `LQRegimeConsistent` holds unconditionally for every
   `S : LQTakeoverSystem L 1 m q` with `HasUnitOverrideProb` and `HasSymmPosSemidefCosts`:
   `paperValueFrom` equals `xᵀ lqMatrix x` unconditionally in `n = 1`
   (`scalar_paperValueFrom_eq_lqQuadForm`), and `optimalValueFrom` equals `xᵀ lqMatrix x` whenever
   `H_k / p_k ≤ A_k / (1 - p_k)` (`scalar_optimalValueFrom_eq_lqQuadForm`).
3. In higher dimensions (`n ≥ 2`), Corollary 1 can fail both equality and quadratic-form
   representability when `\tilde{P}_{k+1}` is indefinite relative to `H_k / p_k`:
   `lq_matrix_recursion_indefinite_counterexample` constructs an explicit 2D, 1-step
   positive-definite LQ system where `optimalValueFrom = paperValueFrom` differs strictly from
   `xᵀ lqMatrix x` at `x = (0, 1)` (`7/2 < 9/2`) and cannot be represented by *any* single `2 × 2`
   quadratic form `xᵀ M x` (violating the parallelogram identity on `(1, 0)` and `(0, 1)` vs
   `(1, 1)` and `(1, -1)`).
4. Even in `n = 1`, when `A_k / (1 - p_k) < H_k / p_k`, `lqPaperPolicy` can select the
   Pareto-dominated Nash equilibrium `{0, 0}` and fail team-optimality
   (`lq_scalar_threshold_not_teamOptimal_counterexample`).

## Main declarations

- `Papers.arxiv_2608_16311.LQRegimeConsistent`,
  `Papers.arxiv_2608_16311.LQThresholdConsistent`: matrix-order regime conditions under which
  every nonzero vector `x ∈ ℝⁿ` falls into the same branch of Corollary 1.
- `Papers.arxiv_2608_16311.paperValueFrom_eq_lqQuadForm_of_regimeConsistent`,
  `Papers.arxiv_2608_16311.lqPaperPolicy_eq_paperPolicy_of_regimeConsistent`,
  `Papers.arxiv_2608_16311.lqPaperPolicy_isNashEquilibrium_of_regimeConsistent`,
  `Papers.arxiv_2608_16311.optimalValueFrom_eq_lqQuadForm_of_regimeConsistent`:
  exact quadratic representation, policy agreement, Nash equilibrium, and team-optimality under
  matrix-definiteness regime consistency.
- `Papers.arxiv_2608_16311.lqRegimeConsistent_finOne`,
  `Papers.arxiv_2608_16311.scalar_paperValueFrom_eq_lqQuadForm`,
  `Papers.arxiv_2608_16311.scalar_lqPaperPolicy_isNashEquilibrium`,
  `Papers.arxiv_2608_16311.scalar_optimalValueFrom_eq_lqQuadForm`: unconditional exactness of
  Corollary 1 for all scalar (`n = 1`) LQ systems.
- `Papers.arxiv_2608_16311.lq_matrix_recursion_indefinite_counterexample`,
  `Papers.arxiv_2608_16311.lq_scalar_threshold_not_teamOptimal_counterexample`: explicit
  compiling counterexamples witnessing both gaps in Corollary 1.

## Source correspondence

- `FT_LQ.tex` (lines 60–130):
  `paperValueFrom_eq_lqQuadForm_of_regimeConsistent`, `scalar_paperValueFrom_eq_lqQuadForm`,
  `lq_matrix_recursion_indefinite_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1 and 2) for exact counterexamples and sharp repairs
to Theorem 1 and Corollary 1.
-/

public section

namespace Papers.arxiv_2608_16311

open scoped Matrix

section RegimeConsistencyAndExactness

/-- Matrix-order regime consistency at every step `kFin`: for mode `H`, if
`(\tilde{P}_{k+1} + H_k + A_k)` is not `PosDef`, then all `x` satisfy
`xᵀ(\tilde{P}_{k+1} + H_k + A_k)x ≤ 0`; and for mode `A`, if `p_k⁻¹ H_k - \tilde{P}_{k+1}` is not
`PosDef`, then either `(\tilde{P}_{k+1}, H_k, A_k)` lies in the semidefinite override band or every
nonzero `x` satisfies `H_k / p_k ≤ \tilde{P}_{k+1}` and `A_k / (1 - p_k) < \tilde{P}_{k+1}` in
quadratic form. -/
@[expose] def LQRegimeConsistent {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) : Prop :=
  ∀ kFin : Fin L,
    (let Ptilde := lqMatrixDiff S F kFin
     let H := S.costH kFin
     let A := S.costA kFin
     let p := S.overrideProb kFin
     (¬ (Ptilde + H + A).PosDef →
       ∀ x : Fin n → ℝ, x ⬝ᵥ (Ptilde + H + A) *ᵥ x ≤ 0) ∧
     (¬ (p⁻¹ • H - Ptilde).PosDef →
       (((1 - p)⁻¹ • A - Ptilde).PosSemidef ∧ (Ptilde - p⁻¹ • H).PosSemidef) ∨
         ∀ x : Fin n → ℝ, x ≠ 0 →
           (x ⬝ᵥ H *ᵥ x) / p ≤ x ⬝ᵥ Ptilde *ᵥ x ∧
             (x ⬝ᵥ A *ᵥ x) / (1 - p) < x ⬝ᵥ Ptilde *ᵥ x))

/-- Matrix Loewner threshold order `(1 - p_k)⁻¹ A_k - p_k⁻¹ H_k` positive semidefinite at every
step, corresponding to `h_k(x) / p_k ≤ a_k(x) / (1 - p_k)` for all `x`. -/
@[expose] def LQThresholdConsistent {L n m q : ℕ} (S : LQTakeoverSystem L n m q) : Prop :=
  ∀ kFin : Fin L,
    ((1 - S.overrideProb kFin)⁻¹ • S.costA kFin -
      (S.overrideProb kFin)⁻¹ • S.costH kFin).PosSemidef

/-- Pointwise quadratic-form threshold inequality implied by `LQThresholdConsistent`. -/
theorem lqThresholdConsistent_quadForm {L n m q : ℕ} {S : LQTakeoverSystem L n m q}
    (hthr : LQThresholdConsistent S) (kFin : Fin L) (x : Fin n → ℝ) :
    (x ⬝ᵥ S.costH kFin *ᵥ x) / S.overrideProb kFin ≤
      (x ⬝ᵥ S.costA kFin *ᵥ x) / (1 - S.overrideProb kFin) := by
  have hnn := (hthr kFin).dotProduct_mulVec_nonneg x
  simp only [star_trivial, dotProduct_sub_mulVec, dotProduct_smul_mulVec, sub_nonneg] at hnn
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact hnn

/-- Under `LQRegimeConsistent`, `paperValueFrom` equals `xᵀ lqMatrix x` at every step `k ≤ L`,
continuous state `x`, and authority `α`. -/
theorem paperValueFrom_eq_lqQuadForm_of_regimeConsistent {L n m q : ℕ}
    (S : LQTakeoverSystem L n m q) (F : LQLinearFeedback L n m q)
    (hreg : LQRegimeConsistent S F)
    (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority) :
    paperValueFrom S.toTakeoverGame F.controlH F.controlA k hk x α =
      x ⬝ᵥ lqMatrix S F k hk α *ᵥ x := by
  classical
  induction hk using Nat.decreasingInduction generalizing x α with
  | self =>
    rw [paperValueFrom_self, lqMatrix_self, LQTakeoverSystem.toTakeoverGame_terminalCost]
  | of_succ k hlt ih =>
    let kFin : Fin L := ⟨k, hlt⟩
    have hk' : k ≤ L := hlt.le
    have hregk := hreg kFin
    have ihH := ih (F.closedLoopB S kFin *ᵥ x) .H
    have ihA := ih (F.closedLoopC S kFin *ᵥ x) .A
    have hB_pull :
        ((F.closedLoopB S kFin *ᵥ x) ⬝ᵥ lqMatrixH S F (k + 1) hlt *ᵥ
          (F.closedLoopB S kFin *ᵥ x)) =
          x ⬝ᵥ ((F.closedLoopB S kFin)ᵀ * lqMatrixH S F (k + 1) hlt *
            F.closedLoopB S kFin) *ᵥ x :=
      dotProduct_mulVec_pullback _ _ _
    have hC_pull :
        ((F.closedLoopC S kFin *ᵥ x) ⬝ᵥ lqMatrixA S F (k + 1) hlt *ᵥ
          (F.closedLoopC S kFin *ᵥ x)) =
          x ⬝ᵥ ((F.closedLoopC S kFin)ᵀ * lqMatrixA S F (k + 1) hlt *
            F.closedLoopC S kFin) *ᵥ x :=
      dotProduct_mulVec_pullback _ _ _
    have hvH_eq :
        paperValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
            (S.toTakeoverGame.dynamicsH kFin x (F.controlH kFin x)) .H =
          x ⬝ᵥ ((F.closedLoopB S kFin)ᵀ * lqMatrixH S F (k + 1) hlt *
            F.closedLoopB S kFin) *ᵥ x := by
      rw [LQLinearFeedback.toTakeoverGame_dynamicsH_controlH, ← hB_pull]
      exact ihH
    have hvA_eq :
        paperValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
            (S.toTakeoverGame.dynamicsA kFin x (F.controlA kFin x)) .A =
          x ⬝ᵥ ((F.closedLoopC S kFin)ᵀ * lqMatrixA S F (k + 1) hlt *
            F.closedLoopC S kFin) *ᵥ x := by
      rw [LQLinearFeedback.toTakeoverGame_dynamicsA_controlA, ← hC_pull]
      exact ihA
    have hdiff_eq :
        x ⬝ᵥ lqMatrixDiff S F kFin *ᵥ x =
          x ⬝ᵥ ((F.closedLoopC S kFin)ᵀ * lqMatrixA S F (k + 1) hlt *
            F.closedLoopC S kFin) *ᵥ x -
          x ⬝ᵥ ((F.closedLoopB S kFin)ᵀ * lqMatrixH S F (k + 1) hlt *
            F.closedLoopB S kFin) *ᵥ x := by
      rw [lqMatrixDiff_def, dotProduct_sub_mulVec]
    cases α with
    | H =>
      rw [paperValueFrom_lt_H S.toTakeoverGame F.controlH F.controlA hk' hlt x,
        lqMatrix_H, lqMatrixH_lt S F hk' hlt]
      dsimp only [kFin] at hvH_eq hvA_eq hdiff_eq ⊢
      rw [hvH_eq, hvA_eq]
      simp only [LQTakeoverSystem.toTakeoverGame_stageCost,
        LQTakeoverSystem.toTakeoverGame_takeoverCostH,
        LQTakeoverSystem.toTakeoverGame_takeoverCostA]
      by_cases hpd : (lqMatrixDiff S F ⟨k, hlt⟩ + S.costH ⟨k, hlt⟩ + S.costA ⟨k, hlt⟩).PosDef
      · have hpd' :
            (((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                F.closedLoopC S ⟨k, hlt⟩ -
              (F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                F.closedLoopB S ⟨k, hlt⟩) + S.costH ⟨k, hlt⟩ + S.costA ⟨k, hlt⟩).PosDef :=
          hpd
        simp only [hpd', ↓reduceIte]
        by_cases hx0 : x = 0
        · subst hx0
          simp
        · have hpos := hpd.re_dotProduct_pos hx0
          simp only [RCLike.re_to_real, star_trivial, dotProduct_add_mulVec, hdiff_eq] at hpos
          have hcond :
              x ⬝ᵥ ((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                  F.closedLoopC S ⟨k, hlt⟩) *ᵥ x -
                x ⬝ᵥ ((F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                  F.closedLoopB S ⟨k, hlt⟩) *ᵥ x +
                x ⬝ᵥ S.costH ⟨k, hlt⟩ *ᵥ x + x ⬝ᵥ S.costA ⟨k, hlt⟩ *ᵥ x > 0 :=
            hpos
          simp only [hcond, ↓reduceIte, dotProduct_add_mulVec]
      · have hpd' :
            ¬ (((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                  F.closedLoopC S ⟨k, hlt⟩ -
                (F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                  F.closedLoopB S ⟨k, hlt⟩) + S.costH ⟨k, hlt⟩ + S.costA ⟨k, hlt⟩).PosDef :=
          hpd
        have hle := hregk.1 hpd x
        dsimp only [kFin] at hle
        rw [dotProduct_add_mulVec, dotProduct_add_mulVec, hdiff_eq] at hle
        have hcond : ¬ (
            x ⬝ᵥ ((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                F.closedLoopC S ⟨k, hlt⟩) *ᵥ x -
              x ⬝ᵥ ((F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                F.closedLoopB S ⟨k, hlt⟩) *ᵥ x +
              x ⬝ᵥ S.costH ⟨k, hlt⟩ *ᵥ x + x ⬝ᵥ S.costA ⟨k, hlt⟩ *ᵥ x > 0) :=
          not_lt.mpr hle
        simp only [hpd', hcond, ↓reduceIte, dotProduct_add_mulVec]
    | A =>
      rw [paperValueFrom_lt_A S.toTakeoverGame F.controlH F.controlA hk' hlt x,
        lqMatrix_A, lqMatrixA_lt S F hk' hlt]
      dsimp only [kFin] at hvH_eq hvA_eq hdiff_eq ⊢
      rw [hvH_eq, hvA_eq]
      simp only [LQTakeoverSystem.toTakeoverGame_stageCost,
        LQTakeoverSystem.toTakeoverGame_takeoverCostH,
        LQTakeoverSystem.toTakeoverGame_takeoverCostA,
        LQTakeoverSystem.toTakeoverGame_overrideProb]
      by_cases hpd1 :
          ((S.overrideProb ⟨k, hlt⟩)⁻¹ • S.costH ⟨k, hlt⟩ - lqMatrixDiff S F ⟨k, hlt⟩).PosDef
      · have hpd1' :
            ((S.overrideProb ⟨k, hlt⟩)⁻¹ • S.costH ⟨k, hlt⟩ -
              ((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                  F.closedLoopC S ⟨k, hlt⟩ -
                (F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                  F.closedLoopB S ⟨k, hlt⟩)).PosDef :=
          hpd1
        simp only [hpd1', ↓reduceIte]
        by_cases hx0 : x = 0
        · subst hx0
          simp
        · have hpos := hpd1.re_dotProduct_pos hx0
          simp only [RCLike.re_to_real, star_trivial, dotProduct_sub_mulVec, dotProduct_smul_mulVec,
            hdiff_eq, sub_pos, ← div_eq_inv_mul] at hpos
          simp only [hpos, ↓reduceIte, dotProduct_add_mulVec]
      · have hpd1' :
            ¬ ((S.overrideProb ⟨k, hlt⟩)⁻¹ • S.costH ⟨k, hlt⟩ -
              ((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                  F.closedLoopC S ⟨k, hlt⟩ -
                (F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                  F.closedLoopB S ⟨k, hlt⟩)).PosDef :=
          hpd1
        rcases hregk.2 hpd1 with ⟨hband1, hband2⟩ | hgt
        · have hband1' :
              ((1 - S.overrideProb ⟨k, hlt⟩)⁻¹ • S.costA ⟨k, hlt⟩ -
                ((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                    F.closedLoopC S ⟨k, hlt⟩ -
                  (F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                    F.closedLoopB S ⟨k, hlt⟩)).PosSemidef :=
            hband1
          have hband2' :
              (((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                    F.closedLoopC S ⟨k, hlt⟩ -
                  (F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                    F.closedLoopB S ⟨k, hlt⟩) -
                (S.overrideProb ⟨k, hlt⟩)⁻¹ • S.costH ⟨k, hlt⟩).PosSemidef :=
            hband2
          simp only [hpd1', hband1', hband2', and_self, ↓reduceIte]
          have h1nn := hband1.dotProduct_mulVec_nonneg x
          have h2nn := hband2.dotProduct_mulVec_nonneg x
          dsimp only [kFin] at h1nn h2nn
          rw [star_trivial, dotProduct_sub_mulVec, dotProduct_smul_mulVec, sub_nonneg,
            ← div_eq_inv_mul, hdiff_eq] at h1nn h2nn
          have hnot1 : ¬ (
              x ⬝ᵥ ((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                  F.closedLoopC S ⟨k, hlt⟩) *ᵥ x -
                x ⬝ᵥ ((F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                  F.closedLoopB S ⟨k, hlt⟩) *ᵥ x <
                x ⬝ᵥ S.costH ⟨k, hlt⟩ *ᵥ x / S.overrideProb ⟨k, hlt⟩) :=
            not_lt.mpr h2nn
          simp only [hnot1, h1nn, ↓reduceIte, dotProduct_add_mulVec, dotProduct_smul_mulVec]
        · have hnot_band : ¬ (
              ((1 - S.overrideProb ⟨k, hlt⟩)⁻¹ • S.costA ⟨k, hlt⟩ -
                ((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                    F.closedLoopC S ⟨k, hlt⟩ -
                  (F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                    F.closedLoopB S ⟨k, hlt⟩)).PosSemidef ∧
              (((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                    F.closedLoopC S ⟨k, hlt⟩ -
                  (F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                    F.closedLoopB S ⟨k, hlt⟩) -
                (S.overrideProb ⟨k, hlt⟩)⁻¹ • S.costH ⟨k, hlt⟩).PosSemidef) := by
            intro ⟨hband1, _⟩
            obtain ⟨x0, hx0⟩ : ∃ x0 : Fin n → ℝ, x0 ≠ 0 := by
              by_cases hn : 0 < n
              · exact ⟨fun i ↦ if i.1 = 0 then 1 else 0, fun h ↦ by
                  have := congrFun h ⟨0, hn⟩
                  norm_num at this⟩
              · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
                subst hn0
                exfalso
                exact hpd1 (Matrix.PosDef.of_dotProduct_mulVec_pos
                  (Matrix.isHermitian_iff_isSymm.mpr (by ext i; exact Fin.elim0 i))
                  fun x hx ↦ absurd (Subsingleton.elim x 0) hx)
            have h1 := (hgt x0 hx0).2
            dsimp only [kFin] at h1
            have h2 := hband1.dotProduct_mulVec_nonneg x0
            simp only [star_trivial, dotProduct_sub_mulVec, dotProduct_smul_mulVec, sub_nonneg,
              ← div_eq_inv_mul] at h2
            rw [lqMatrixDiff_def, dotProduct_sub_mulVec] at h1
            linarith
          simp only [hpd1', hnot_band, ↓reduceIte]
          by_cases hx0 : x = 0
          · subst hx0
            simp
          · obtain ⟨hge1, hlt2⟩ := hgt x hx0
            dsimp only [kFin] at hge1 hlt2
            rw [hdiff_eq] at hge1 hlt2
            have hnot1 : ¬ (
                x ⬝ᵥ ((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                    F.closedLoopC S ⟨k, hlt⟩) *ᵥ x -
                  x ⬝ᵥ ((F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                    F.closedLoopB S ⟨k, hlt⟩) *ᵥ x <
                  x ⬝ᵥ S.costH ⟨k, hlt⟩ *ᵥ x / S.overrideProb ⟨k, hlt⟩) :=
              not_lt.mpr hge1
            have hnot2 : ¬ (
                x ⬝ᵥ ((F.closedLoopC S ⟨k, hlt⟩)ᵀ * lqMatrixA S F (k + 1) hlt *
                    F.closedLoopC S ⟨k, hlt⟩) *ᵥ x -
                  x ⬝ᵥ ((F.closedLoopB S ⟨k, hlt⟩)ᵀ * lqMatrixH S F (k + 1) hlt *
                    F.closedLoopB S ⟨k, hlt⟩) *ᵥ x ≤
                  x ⬝ᵥ S.costA ⟨k, hlt⟩ *ᵥ x / (1 - S.overrideProb ⟨k, hlt⟩)) :=
              not_le.mpr hlt2
            simp only [hnot1, hnot2, ↓reduceIte, dotProduct_add_mulVec]
            ring

/-- Under `LQRegimeConsistent`, the pointwise LQ switching policies `(lqPaperPolicyH,
lqPaperPolicyA)` agree identically with `(paperPolicyH, paperPolicyA)`. -/
theorem lqPaperPolicy_eq_paperPolicy_of_regimeConsistent {L n m q : ℕ}
    (S : LQTakeoverSystem L n m q) (F : LQLinearFeedback L n m q)
    (hreg : LQRegimeConsistent S F) :
    lqPaperPolicyH S F = paperPolicyH S.toTakeoverGame F.controlH F.controlA ∧
      lqPaperPolicyA S F = paperPolicyA S.toTakeoverGame F.controlH F.controlA := by
  have hdiff : ∀ (k : Fin L) (x : Fin n → ℝ),
      paperValueFrom S.toTakeoverGame F.controlH F.controlA (k.1 + 1) k.isLt
          (S.toTakeoverGame.dynamicsA k x (F.controlA k x)) .A -
        paperValueFrom S.toTakeoverGame F.controlH F.controlA (k.1 + 1) k.isLt
          (S.toTakeoverGame.dynamicsH k x (F.controlH k x)) .H =
      x ⬝ᵥ lqMatrixDiff S F k *ᵥ x := by
    intro k x
    rw [LQLinearFeedback.toTakeoverGame_dynamicsA_controlA,
      LQLinearFeedback.toTakeoverGame_dynamicsH_controlH,
      paperValueFrom_eq_lqQuadForm_of_regimeConsistent S F hreg,
      paperValueFrom_eq_lqQuadForm_of_regimeConsistent S F hreg,
      lqMatrix_A, lqMatrix_H, dotProduct_mulVec_pullback, dotProduct_mulVec_pullback,
      lqMatrixDiff_def, dotProduct_sub_mulVec]
  constructor
  · ext k x α
    cases α with
    | H =>
      simp only [lqPaperPolicyH_H, paperPolicyH_H, hdiff,
        LQTakeoverSystem.toTakeoverGame_takeoverCostH,
        LQTakeoverSystem.toTakeoverGame_takeoverCostA,
        dotProduct_add_mulVec, gt_iff_lt]
    | A =>
      simp only [lqPaperPolicyH_A, paperPolicyH_A, hdiff,
        LQTakeoverSystem.toTakeoverGame_takeoverCostH,
        LQTakeoverSystem.toTakeoverGame_overrideProb]
  · ext k x α
    cases α with
    | H =>
      simp only [lqPaperPolicyA_H, paperPolicyA_H, hdiff,
        LQTakeoverSystem.toTakeoverGame_takeoverCostH,
        LQTakeoverSystem.toTakeoverGame_takeoverCostA,
        dotProduct_add_mulVec, gt_iff_lt]
    | A =>
      simp only [lqPaperPolicyA_A, paperPolicyA_A, hdiff,
        LQTakeoverSystem.toTakeoverGame_takeoverCostH,
        LQTakeoverSystem.toTakeoverGame_takeoverCostA,
        LQTakeoverSystem.toTakeoverGame_overrideProb]

/-- Under `LQRegimeConsistent`, `HasUnitOverrideProb`, and `HasSymmPosSemidefCosts`,
`(lqPaperPolicyH, lqPaperPolicyA)` induces a pure Nash equilibrium with expected cost identically
equal to `x₁ᵀ P₀^{α₁} x₁`. -/
theorem lqPaperPolicy_isNashEquilibrium_of_regimeConsistent {L n m q : ℕ}
    (S : LQTakeoverSystem L n m q) (F : LQLinearFeedback L n m q)
    (hp : S.HasUnitOverrideProb) (hpsd : S.HasSymmPosSemidefCosts)
    (hreg : LQRegimeConsistent S F) (x₁ : Fin n → ℝ) (α₁ : Authority) :
    GameTheory.IsNashEquilibrium
        (takeoverUtility S.toTakeoverGame F.controlH F.controlA x₁ α₁)
        (strategyProfile (lqPaperPolicyH S F) (lqPaperPolicyA S F)) ∧
      expectedCost S.toTakeoverGame F.controlH F.controlA x₁ α₁
          (lqPaperPolicyH S F) (lqPaperPolicyA S F) =
        x₁ ⬝ᵥ lqMatrix S F 0 (Nat.zero_le L) α₁ *ᵥ x₁ := by
  obtain ⟨hH, hA⟩ := lqPaperPolicy_eq_paperPolicy_of_regimeConsistent S F hreg
  rw [hH, hA]
  refine ⟨isNashEquilibrium_paperPolicy S.toTakeoverGame (S.toTakeoverGame_hasUnitOverrideProb hp)
      hpsd.toTakeoverGame_hasNonnegCosts F.controlH F.controlA x₁ α₁, ?_⟩
  rw [expectedCost_paperPolicy]
  exact paperValueFrom_eq_lqQuadForm_of_regimeConsistent S F hreg 0 (Nat.zero_le L) x₁ α₁

/-- When both `LQRegimeConsistent` and `LQThresholdConsistent` hold, `optimalValueFrom` coincides
with `xᵀ lqMatrix x` and `(lqPaperPolicyH, lqPaperPolicyA)` is globally team-optimal. -/
theorem optimalValueFrom_eq_lqQuadForm_of_regimeConsistent {L n m q : ℕ}
    (S : LQTakeoverSystem L n m q) (F : LQLinearFeedback L n m q)
    (hp : S.HasUnitOverrideProb) (hpsd : S.HasSymmPosSemidefCosts)
    (hreg : LQRegimeConsistent S F) (hthr : LQThresholdConsistent S) :
    (∀ (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority),
      optimalValueFrom S.toTakeoverGame F.controlH F.controlA k hk x α =
        x ⬝ᵥ lqMatrix S F k hk α *ᵥ x) ∧
      IsTeamOptimalPolicy S.toTakeoverGame F.controlH F.controlA
        (lqPaperPolicyH S F) (lqPaperPolicyA S F) := by
  have hthr' : ∀ (k : Fin L) (x : Fin n → ℝ),
      S.toTakeoverGame.takeoverCostH k x / S.toTakeoverGame.overrideProb k ≤
        S.toTakeoverGame.takeoverCostA k x / (1 - S.toTakeoverGame.overrideProb k) := fun k x ↦ by
    simpa using lqThresholdConsistent_quadForm hthr k x
  obtain ⟨hval, hH, hA⟩ := paperPolicy_eq_optimalPolicy_of_threshold_le S.toTakeoverGame
    (S.toTakeoverGame_hasUnitOverrideProb hp) hpsd.toTakeoverGame_hasNonnegCosts hthr'
    F.controlH F.controlA
  obtain ⟨hpH, hpA⟩ := lqPaperPolicy_eq_paperPolicy_of_regimeConsistent S F hreg
  refine ⟨fun k hk x α ↦ ?_, ?_⟩
  · rw [← hval k hk x α]
    exact paperValueFrom_eq_lqQuadForm_of_regimeConsistent S F hreg k hk x α
  · rw [hpH, hpA]
    exact paperPolicy_isTeamOptimalPolicy_of_threshold_le S.toTakeoverGame
      (S.toTakeoverGame_hasUnitOverrideProb hp) hpsd.toTakeoverGame_hasNonnegCosts hthr'
      F.controlH F.controlA

end RegimeConsistencyAndExactness

section ScalarLQExactness

private lemma finOne_posDef_iff (M : Matrix (Fin 1) (Fin 1) ℝ) : M.PosDef ↔ 0 < M 0 0 := by
  constructor
  · intro h
    exact h.diag_pos
  · intro hpos
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j
      fin_cases i; fin_cases j; simp
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
      have hm : 0 < M 0 0 * (x 0 * x 0) := mul_pos hpos (mul_self_pos.mpr hx0)
      simpa [dotProduct, Matrix.mulVec, mul_comm, mul_left_comm, mul_assoc] using hm

private lemma finOne_posSemidef_iff (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.PosSemidef ↔ 0 ≤ M 0 0 := by
  constructor
  · intro h
    exact h.diag_nonneg
  · intro hnn
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      fin_cases i; fin_cases j; simp
    · have hm : 0 ≤ M 0 0 * (x 0 * x 0) := mul_nonneg hnn (mul_self_nonneg (x 0))
      simpa [dotProduct, Matrix.mulVec, mul_comm, mul_left_comm, mul_assoc] using hm

/-- Any `1 × 1` real matrix satisfies the `n = 1` trichotomy/dichotomy automatically, so
`LQRegimeConsistent` holds **unconditionally** for every scalar LQ system. -/
theorem lqRegimeConsistent_finOne {L m q : ℕ} (S : LQTakeoverSystem L 1 m q)
    (F : LQLinearFeedback L 1 m q) (hp : S.HasUnitOverrideProb) :
    LQRegimeConsistent S F := by
  intro kFin
  have hprob := hp kFin
  have h1p : 0 < 1 - S.overrideProb kFin := sub_pos.mpr hprob.2
  constructor
  · intro hnot x
    have hle : (lqMatrixDiff S F kFin + S.costH kFin + S.costA kFin) 0 0 ≤ 0 :=
      not_lt.mp fun hgt ↦ hnot ((finOne_posDef_iff _).mpr hgt)
    simp only [dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.mulVec]
    have hxsq : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
    nlinarith
  · intro hnot
    have hle1 : ((S.overrideProb kFin)⁻¹ • S.costH kFin - lqMatrixDiff S F kFin) 0 0 ≤ 0 :=
      not_lt.mp fun hgt ↦ hnot ((finOne_posDef_iff _).mpr hgt)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hle1
    have hge_hp : (S.costH kFin 0 0) / S.overrideProb kFin ≤ lqMatrixDiff S F kFin 0 0 := by
      rw [div_eq_inv_mul]
      linarith
    by_cases hle2 :
        lqMatrixDiff S F kFin 0 0 ≤ (S.costA kFin 0 0) / (1 - S.overrideProb kFin)
    · left
      refine ⟨(finOne_posSemidef_iff _).mpr ?_, (finOne_posSemidef_iff _).mpr ?_⟩
      · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
        linarith
      · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
        linarith
    · right
      have hgt2 : (S.costA kFin 0 0) / (1 - S.overrideProb kFin) < lqMatrixDiff S F kFin 0 0 :=
        lt_of_not_ge hle2
      intro x hx
      have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
      have hxsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
      simp only [dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.mulVec]
      constructor
      · rw [show x 0 * (S.costH kFin 0 0 * x 0) = S.costH kFin 0 0 * (x 0 * x 0) by ring,
          show x 0 * (lqMatrixDiff S F kFin 0 0 * x 0) = lqMatrixDiff S F kFin 0 0 * (x 0 * x 0) by
            ring,
          mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right hge_hp hxsq.le
      · rw [show x 0 * (S.costA kFin 0 0 * x 0) = S.costA kFin 0 0 * (x 0 * x 0) by ring,
          show x 0 * (lqMatrixDiff S F kFin 0 0 * x 0) = lqMatrixDiff S F kFin 0 0 * (x 0 * x 0) by
            ring,
          mul_div_right_comm]
        exact mul_lt_mul_of_pos_right hgt2 hxsq

/-- **Scalar (`n = 1`) exactness of Corollary 1**: for every scalar LQ system with
`HasUnitOverrideProb` and `HasSymmPosSemidefCosts`, `paperValueFrom` equals `xᵀ lqMatrix x`
unconditionally, and `(lqPaperPolicyH, lqPaperPolicyA)` is a pure Nash equilibrium attaining
`x₁ᵀ P₀^{α₁} x₁`. -/
theorem scalar_paperValueFrom_eq_lqQuadForm {L m q : ℕ} (S : LQTakeoverSystem L 1 m q)
    (F : LQLinearFeedback L 1 m q) (hp : S.HasUnitOverrideProb)
    (k : ℕ) (hk : k ≤ L) (x : Fin 1 → ℝ) (α : Authority) :
    paperValueFrom S.toTakeoverGame F.controlH F.controlA k hk x α =
      x ⬝ᵥ lqMatrix S F k hk α *ᵥ x :=
  paperValueFrom_eq_lqQuadForm_of_regimeConsistent S F (lqRegimeConsistent_finOne S F hp) k hk x α

/-- Scalar (`n = 1`) pure Nash equilibrium theorem for `(lqPaperPolicyH, lqPaperPolicyA)`. -/
theorem scalar_lqPaperPolicy_isNashEquilibrium {L m q : ℕ} (S : LQTakeoverSystem L 1 m q)
    (F : LQLinearFeedback L 1 m q) (hp : S.HasUnitOverrideProb) (hpsd : S.HasSymmPosSemidefCosts)
    (x₁ : Fin 1 → ℝ) (α₁ : Authority) :
    GameTheory.IsNashEquilibrium
        (takeoverUtility S.toTakeoverGame F.controlH F.controlA x₁ α₁)
        (strategyProfile (lqPaperPolicyH S F) (lqPaperPolicyA S F)) ∧
      expectedCost S.toTakeoverGame F.controlH F.controlA x₁ α₁
          (lqPaperPolicyH S F) (lqPaperPolicyA S F) =
        x₁ ⬝ᵥ lqMatrix S F 0 (Nat.zero_le L) α₁ *ᵥ x₁ :=
  lqPaperPolicy_isNashEquilibrium_of_regimeConsistent S F hp hpsd
    (lqRegimeConsistent_finOne S F hp) x₁ α₁

/-- Scalar (`n = 1`) exact team-optimality theorem whenever `H_k / p_k ≤ A_k / (1 - p_k)`. -/
theorem scalar_optimalValueFrom_eq_lqQuadForm {L m q : ℕ} (S : LQTakeoverSystem L 1 m q)
    (F : LQLinearFeedback L 1 m q) (hp : S.HasUnitOverrideProb) (hpsd : S.HasSymmPosSemidefCosts)
    (hthr : ∀ k : Fin L, S.costH k 0 0 / S.overrideProb k ≤
      S.costA k 0 0 / (1 - S.overrideProb k)) :
    (∀ (k : ℕ) (hk : k ≤ L) (x : Fin 1 → ℝ) (α : Authority),
      optimalValueFrom S.toTakeoverGame F.controlH F.controlA k hk x α =
        x ⬝ᵥ lqMatrix S F k hk α *ᵥ x) ∧
      IsTeamOptimalPolicy S.toTakeoverGame F.controlH F.controlA
        (lqPaperPolicyH S F) (lqPaperPolicyA S F) := by
  have hthrM : LQThresholdConsistent S := fun k ↦ by
    rw [finOne_posSemidef_iff]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    exact sub_nonneg.mpr (hthr k)
  exact optimalValueFrom_eq_lqQuadForm_of_regimeConsistent S F hp hpsd
    (lqRegimeConsistent_finOne S F hp) hthrM

end ScalarLQExactness

section LQCounterexamples

/-- **Counterexample to Corollary 1 for `n ≥ 2`**:
On a 2-dimensional, 1-step positive-definite `LQTakeoverSystem` (`p = 1/2`, `E = 1`, `K = W = 0`,
`G_0 = I`, `H_0 = 1/2 · I`, `A_0 = 2 · I`, `G_1^H = diag(3, 1)`, `G_1^A = diag(1, 3)`):
- `\tilde{P}_1 = diag(-2, 2)` is indefinite, so `H_0 / p - \tilde{P}_1 = diag(3, -1)` fails
  `PosDef` and falls through to the last branch of `\label{eq:Val_quadcost_A}`, giving
  `P_0^A = diag(13/2, 9/2)` (`e_1ᵀ P_0^A e_1 = 9/2`).
- Yet at `x = e_1 = (0, 1)`, `v_0^A(e_1) = 7/2 < 9/2` (mode `H` continuation `1 + 1/2 + 2 = 7/2`),
  and in fact the true optimal value `x ↦ V_0^A(x)` violates the parallelogram law on
  `u = (1, 0)`, `v = (0, 1)` (`V_0^A(u+v) + V_0^A(u-v) = 12 ≠ 11 = 2(V_0^A(u) + V_0^A(v))`),
  so **no** `2 × 2` matrix `M` can represent `V_0^A(x) = xᵀ M x` globally! -/
theorem lq_matrix_recursion_indefinite_counterexample :
    ∃ (S : LQTakeoverSystem 1 2 1 1) (F : LQLinearFeedback 1 2 1 1) (x : Fin 2 → ℝ),
      S.HasUnitOverrideProb ∧ S.HasPosDefCosts ∧
        (∀ x' : Fin 2 → ℝ, x' ⬝ᵥ S.costH 0 *ᵥ x' / S.overrideProb 0 ≤
          x' ⬝ᵥ S.costA 0 *ᵥ x' / (1 - S.overrideProb 0)) ∧
        optimalValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) x .A =
          paperValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) x .A ∧
        optimalValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) x .A <
          x ⬝ᵥ lqMatrix S F 0 (Nat.zero_le 1) .A *ᵥ x ∧
        ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
          ∀ x' : Fin 2 → ℝ,
            optimalValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) x' .A =
              x' ⬝ᵥ M *ᵥ x' := by
  let S : LQTakeoverSystem 1 2 1 1 := {
    matE := fun _ ↦ 1
    matB := fun _ ↦ 0
    matC := fun _ ↦ 0
    overrideProb := fun _ ↦ 1 / 2
    costG := fun _ _ ↦ 1
    terminalCostG := fun α ↦ match α with
      | .H => Matrix.diagonal ![(3 : ℝ), 1]
      | .A => Matrix.diagonal ![(1 : ℝ), 3]
    costH := fun _ ↦ (1 / 2 : ℝ) • 1
    costA := fun _ ↦ (2 : ℝ) • 1
  }
  let F : LQLinearFeedback 1 2 1 1 := {
    gainK := fun _ ↦ 0
    gainW := fun _ ↦ 0
  }
  have hp : S.HasUnitOverrideProb := fun _ ↦ by norm_num
  have hpd : S.HasPosDefCosts := by
    refine ⟨fun _ _ ↦ Matrix.PosDef.one, fun α ↦ ?_,
      fun _ ↦ Matrix.PosDef.one.smul (by norm_num),
      fun _ ↦ Matrix.PosDef.one.smul (by norm_num)⟩
    cases α with
    | H => exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    | A => exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hthr : ∀ x' : Fin 2 → ℝ,
      x' ⬝ᵥ S.costH 0 *ᵥ x' / S.overrideProb 0 ≤
        x' ⬝ᵥ S.costA 0 *ᵥ x' / (1 - S.overrideProb 0) := by
    intro x'
    simp only [S, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply,
      Fin.isValue]
    norm_num
    nlinarith [sq_nonneg (x' 0), sq_nonneg (x' 1)]
  have hpeq : ∀ x' : Fin 2 → ℝ,
      optimalValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) x' .A =
        paperValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) x' .A := by
    intro x'
    have ⟨hval, _, _⟩ := paperPolicy_eq_optimalPolicy_of_threshold_le S.toTakeoverGame
      (S.toTakeoverGame_hasUnitOverrideProb hp) hpd.toTakeoverGame_hasNonnegCosts
      (fun k x'' ↦ by simpa [Fin.eq_zero k] using hthr x'') F.controlH F.controlA
    exact (hval 0 (Nat.zero_le 1) x' .A).symm
  have hopt_eval : ∀ x' : Fin 2 → ℝ,
      optimalValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) x' .A =
        ((x' 0) ^ 2 + (x' 1) ^ 2) +
          min ((x' 0) ^ 2 + 3 * (x' 1) ^ 2)
            (min (2 * (x' 0) ^ 2 + 2 * (x' 1) ^ 2 + ((x' 0) ^ 2 + (x' 1) ^ 2) / 2)
              (3 * (x' 0) ^ 2 + (x' 1) ^ 2 + ((x' 0) ^ 2 + (x' 1) ^ 2) / 2 +
                2 * ((x' 0) ^ 2 + (x' 1) ^ 2))) := by
    intro x'
    rw [optimalValueFrom_lt S.toTakeoverGame F.controlH F.controlA (Nat.zero_le 1) Nat.zero_lt_one
      x' .A, costToGoMatrix_A]
    simp only [optimalValueFrom_self, LQTakeoverSystem.toTakeoverGame_stageCost,
      LQTakeoverSystem.toTakeoverGame_terminalCost, LQTakeoverSystem.toTakeoverGame_takeoverCostH,
      LQTakeoverSystem.toTakeoverGame_takeoverCostA, LQTakeoverSystem.toTakeoverGame_overrideProb,
      LQTakeoverSystem.toTakeoverGame_dynamicsH, LQTakeoverSystem.toTakeoverGame_dynamicsA,
      LQLinearFeedback.controlH_apply, LQLinearFeedback.controlA_apply]
    have ha : 0 ≤ x' ⬝ᵥ S.costA ⟨0, Nat.zero_lt_one⟩ *ᵥ x' :=
      (hpd.2.2.2 ⟨0, Nat.zero_lt_one⟩).posSemidef.dotProduct_mulVec_nonneg x'
    rw [matrixVal_costToGoMatrixA ha]
    simp only [S, F, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, dotProduct, Fin.sum_univ_two,
      Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.isValue]
    norm_num
    ring_nf
  let e1 : Fin 2 → ℝ := ![0, 1]
  have he1_ne : e1 ≠ 0 := fun h ↦ by
    have := congrFun h 1
    simp [e1] at this
  have hval_e1 :
      optimalValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) e1 .A = 7 / 2 := by
    rw [hopt_eval e1]
    simp only [e1, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hmat_e1 : e1 ⬝ᵥ lqMatrix S F 0 (Nat.zero_le 1) .A *ᵥ e1 = 9 / 2 := by
    classical
    rw [lqMatrix_A, lqMatrixA_lt S F (Nat.zero_le 1) Nat.zero_lt_one,
      LQLinearFeedback.closedLoopB_def, LQLinearFeedback.closedLoopC_def]
    simp only [lqMatrixH_self, lqMatrixA_self, S, F, Matrix.mul_zero, add_zero,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hnot1 :
        ¬ ((1 / 2 : ℝ)⁻¹ • ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
            (Matrix.diagonal ![(1 : ℝ), 3] - Matrix.diagonal ![(3 : ℝ), 1])).PosDef := by
      intro hpd1
      have hpos := hpd1.re_dotProduct_pos (x := e1) he1_ne
      simp only [RCLike.re_to_real, star_trivial, e1, dotProduct, Fin.sum_univ_two,
        Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Fin.isValue] at hpos
      norm_num at hpos
    have hnot2 :
        ¬ ((((1 - (1 / 2 : ℝ))⁻¹ • ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
              (Matrix.diagonal ![(1 : ℝ), 3] - Matrix.diagonal ![(3 : ℝ), 1])).PosSemidef) ∧
            (((Matrix.diagonal ![(1 : ℝ), 3] - Matrix.diagonal ![(3 : ℝ), 1]) -
              (1 / 2 : ℝ)⁻¹ • ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosSemidef)) := by
      intro ⟨_, hpsd2⟩
      have hnn := hpsd2.dotProduct_mulVec_nonneg ![1, 0]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.isValue] at hnn
      norm_num at hnn
    simp only [hnot1, hnot2, ↓reduceIte]
    simp only [e1, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.isValue]
    norm_num
  have hno_quad : ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      ∀ x' : Fin 2 → ℝ,
        optimalValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) x' .A =
          x' ⬝ᵥ M *ᵥ x' := by
    rintro ⟨M, hM⟩
    let u : Fin 2 → ℝ := ![1, 0]
    let v : Fin 2 → ℝ := ![0, 1]
    have hu : optimalValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) u .A =
        2 := by
      rw [hopt_eval u]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hv : optimalValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) v .A =
        7 / 2 := hval_e1
    have huv_add :
        optimalValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) (u + v) .A =
          6 := by
      rw [hopt_eval (u + v)]
      simp only [u, v, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have huv_sub :
        optimalValueFrom S.toTakeoverGame F.controlH F.controlA 0 (Nat.zero_le 1) (u - v) .A =
          6 := by
      rw [hopt_eval (u - v)]
      simp only [u, v, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hpara : (u + v) ⬝ᵥ M *ᵥ (u + v) + (u - v) ⬝ᵥ M *ᵥ (u - v) =
        2 * (u ⬝ᵥ M *ᵥ u + v ⬝ᵥ M *ᵥ v) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_sub]
      ring
    rw [← hM (u + v), ← hM (u - v), ← hM u, ← hM v, huv_add, huv_sub, hu, hv] at hpara
    norm_num at hpara
  refine ⟨S, F, e1, hp, hpd, hthr, hpeq e1, ?_, hno_quad⟩
  linarith

/-- **Scalar (`n = 1`) threshold counterexample**: even in 1D positive-definite LQ systems, if
`A_k / (1 - p_k) < H_k / p_k`, `(lqPaperPolicyH, lqPaperPolicyA)` chooses the Pareto-dominated Nash
equilibrium `{0, 0}` with cost `72 / 100` at `x = 1`, while `{1, 1}` achieves `57 / 100`. -/
theorem lq_scalar_threshold_not_teamOptimal_counterexample :
    ∃ (S : LQTakeoverSystem 1 1 1 1) (F : LQLinearFeedback 1 1 1 1) (x₁ : Fin 1 → ℝ),
      S.HasUnitOverrideProb ∧ S.HasPosDefCosts ∧
        expectedCost S.toTakeoverGame F.controlH F.controlA x₁ .A
          (lqOptimalPolicyH S F) (lqOptimalPolicyA S F) <
          expectedCost S.toTakeoverGame F.controlH F.controlA x₁ .A
            (lqPaperPolicyH S F) (lqPaperPolicyA S F) ∧
        ¬ IsTeamOptimalPolicy S.toTakeoverGame F.controlH F.controlA
          (lqPaperPolicyH S F) (lqPaperPolicyA S F) := by
  let S : LQTakeoverSystem 1 1 1 1 := {
    matE := fun _ ↦ 1
    matB := fun _ ↦ 0
    matC := fun _ ↦ 0
    overrideProb := fun _ ↦ 2 / 5
    costG := fun _ _ ↦ (1 / 100 : ℝ) • 1
    terminalCostG := fun α ↦ match α with | .H => (1 / 100 : ℝ) • 1 | .A => (71 / 100 : ℝ) • 1
    costH := fun _ ↦ (7 / 20 : ℝ) • 1
    costA := fun _ ↦ (1 / 5 : ℝ) • 1
  }
  let F : LQLinearFeedback 1 1 1 1 := {
    gainK := fun _ ↦ 0
    gainW := fun _ ↦ 0
  }
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hp : S.HasUnitOverrideProb := fun _ ↦ by norm_num
  have hpd : S.HasPosDefCosts := by
    refine ⟨fun _ _ ↦ Matrix.PosDef.one.smul (by norm_num), fun α ↦ ?_,
      fun _ ↦ Matrix.PosDef.one.smul (by norm_num),
      fun _ ↦ Matrix.PosDef.one.smul (by norm_num)⟩
    cases α <;> exact Matrix.PosDef.one.smul (by norm_num)
  have hreg : LQRegimeConsistent S F := lqRegimeConsistent_finOne S F hp
  have hlqPaper :
      expectedCost S.toTakeoverGame F.controlH F.controlA x₁ .A
          (lqPaperPolicyH S F) (lqPaperPolicyA S F) = 72 / 100 := by
    rw [(lqPaperPolicy_isNashEquilibrium_of_regimeConsistent S F hp hpd.hasSymmPosSemidefCosts
        hreg x₁ .A).2]
    classical
    rw [lqMatrix_A, lqMatrixA_lt S F (Nat.zero_le 1) Nat.zero_lt_one,
      LQLinearFeedback.closedLoopB_def, LQLinearFeedback.closedLoopC_def]
    simp only [lqMatrixH_self, lqMatrixA_self, S, F, Matrix.mul_zero, add_zero,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hpd1 :
        ((2 / 5 : ℝ)⁻¹ • ((7 / 20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
          ((71 / 100 : ℝ) • 1 - (1 / 100 : ℝ) • 1)).PosDef := by
      rw [finOne_posDef_iff]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
        mul_one]
      norm_num
    simp only [hpd1, ↓reduceIte]
    simp only [x₁, dotProduct, Fin.sum_univ_one, Matrix.mulVec, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
    norm_num
  have hlqOpt_eq :
      lqOptimalPolicyH S F = optimalPolicyH S.toTakeoverGame F.controlH F.controlA ∧
        lqOptimalPolicyA S F = optimalPolicyA S.toTakeoverGame F.controlH F.controlA := by
    have hdiff_val : ∀ (k : Fin 1) (x : Fin 1 → ℝ),
        optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k.1 + 1) k.isLt
            (S.toTakeoverGame.dynamicsA k x (F.controlA k x)) .A -
          optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k.1 + 1) k.isLt
            (S.toTakeoverGame.dynamicsH k x (F.controlH k x)) .H =
        x ⬝ᵥ lqMatrixDiff S F k *ᵥ x := by
      intro k x
      have hk0 : k = 0 := Fin.eq_zero k
      subst hk0
      change optimalValueFrom S.toTakeoverGame F.controlH F.controlA 1 (Nat.le_refl 1)
          (S.toTakeoverGame.dynamicsA 0 x (F.controlA 0 x)) .A -
        optimalValueFrom S.toTakeoverGame F.controlH F.controlA 1 (Nat.le_refl 1)
          (S.toTakeoverGame.dynamicsH 0 x (F.controlH 0 x)) .H =
        x ⬝ᵥ lqMatrixDiff S F 0 *ᵥ x
      rw [optimalValueFrom_self, optimalValueFrom_self,
        LQLinearFeedback.toTakeoverGame_dynamicsA_controlA,
        LQLinearFeedback.toTakeoverGame_dynamicsH_controlH,
        LQTakeoverSystem.toTakeoverGame_terminalCost,
        LQTakeoverSystem.toTakeoverGame_terminalCost,
        dotProduct_mulVec_pullback, dotProduct_mulVec_pullback,
        lqMatrixDiff_def, dotProduct_sub_mulVec]
      simp only [Fin.val_zero, lqMatrixA_self, lqMatrixH_self]
    constructor
    · ext k x α
      cases α
      · simp only [lqOptimalPolicyH_H, optimalPolicyH_H, dotProduct_add_mulVec,
          LQTakeoverSystem.toTakeoverGame_takeoverCostH,
          LQTakeoverSystem.toTakeoverGame_takeoverCostA, gt_iff_lt]
        rw [hdiff_val]
      · simp only [lqOptimalPolicyH_A, optimalPolicyH_A,
          LQTakeoverSystem.toTakeoverGame_takeoverCostH,
          LQTakeoverSystem.toTakeoverGame_takeoverCostA,
          LQTakeoverSystem.toTakeoverGame_overrideProb]
        rw [hdiff_val]
        rfl
    · ext k x α
      cases α
      · simp only [lqOptimalPolicyA_H, optimalPolicyA_H, dotProduct_add_mulVec,
          LQTakeoverSystem.toTakeoverGame_takeoverCostH,
          LQTakeoverSystem.toTakeoverGame_takeoverCostA, gt_iff_lt]
        rw [hdiff_val]
      · simp only [lqOptimalPolicyA_A, optimalPolicyA_A,
          LQTakeoverSystem.toTakeoverGame_takeoverCostH,
          LQTakeoverSystem.toTakeoverGame_takeoverCostA,
          LQTakeoverSystem.toTakeoverGame_overrideProb]
        rw [hdiff_val]
        rfl
  have hlqOpt :
      expectedCost S.toTakeoverGame F.controlH F.controlA x₁ .A
          (lqOptimalPolicyH S F) (lqOptimalPolicyA S F) = 57 / 100 := by
    rw [hlqOpt_eq.1, hlqOpt_eq.2, expectedCost_def,
      expectedCostFrom_optimalPolicy S.toTakeoverGame (S.toTakeoverGame_hasUnitOverrideProb hp)
        hpd.toTakeoverGame_hasNonnegCosts F.controlH F.controlA 0 (Nat.zero_le 1) x₁ .A,
      optimalValueFrom_lt S.toTakeoverGame F.controlH F.controlA (Nat.zero_le 1) Nat.zero_lt_one
        x₁ .A,
      costToGoMatrix_A]
    simp only [optimalValueFrom_self, LQTakeoverSystem.toTakeoverGame_stageCost,
      LQTakeoverSystem.toTakeoverGame_terminalCost, LQTakeoverSystem.toTakeoverGame_takeoverCostH,
      LQTakeoverSystem.toTakeoverGame_takeoverCostA, LQTakeoverSystem.toTakeoverGame_overrideProb,
      LQTakeoverSystem.toTakeoverGame_dynamicsH, LQTakeoverSystem.toTakeoverGame_dynamicsA,
      LQLinearFeedback.controlH_apply, LQLinearFeedback.controlA_apply]
    have ha : 0 ≤ x₁ ⬝ᵥ S.costA ⟨0, Nat.zero_lt_one⟩ *ᵥ x₁ :=
      (hpd.2.2.2 ⟨0, Nat.zero_lt_one⟩).posSemidef.dotProduct_mulVec_nonneg x₁
    rw [matrixVal_costToGoMatrixA ha]
    simp only [x₁, S, F, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, dotProduct,
      Fin.sum_univ_one, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, mul_one]
    norm_num
  have hlt :
      expectedCost S.toTakeoverGame F.controlH F.controlA x₁ .A
        (lqOptimalPolicyH S F) (lqOptimalPolicyA S F) <
        expectedCost S.toTakeoverGame F.controlH F.controlA x₁ .A
          (lqPaperPolicyH S F) (lqPaperPolicyA S F) := by
    linarith
  have hnot : ¬ IsTeamOptimalPolicy S.toTakeoverGame F.controlH F.controlA
      (lqPaperPolicyH S F) (lqPaperPolicyA S F) := by
    intro hteam
    have := hteam x₁ .A (lqOptimalPolicyH S F) (lqOptimalPolicyA S F)
    linarith
  exact ⟨S, F, x₁, hp, hpd, hlt, hnot⟩

end LQCounterexamples

end Papers.arxiv_2608_16311

end
