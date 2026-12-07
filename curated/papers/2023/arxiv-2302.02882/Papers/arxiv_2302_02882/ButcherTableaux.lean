module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Chouchoulis, Jochen Schütz,
   "Jacobian-free implicit MDRK methods for stiff systems of ODEs", arXiv:2302.02882 (v1),
   https://arxiv.org/abs/2302.02882v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExtendedButcherTableau

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module

/-!
# Extended Butcher Tableaux for Taylor, Hermite–Birkhoff, and SSP MDRK Schemes

This module formalizes Subsection 2.2 ("Specific MDRK schemes") and Appendix A ("Extended Butcher
tableaux", Tables 1–11) of Chouchoulis and Schütz (`arXiv:2302.02882v1`):

1. **Structural properties and `r`-th order Taylor schemes (Subsection 2.2, Tables 1–3)**:
   equivalence of FSMDRK and DIMDRK on single-stage tableaux (`isDiagonallyImplicit_of_one_stage`),
   diagonal implicitness of two-stage schemes with an explicit first stage
   (`isDiagonallyImplicit_of_hasExplicitFirstStage_two`), stiff accuracy (`IsStifflyAccurate`),
   and entry/order/consistency theorems for `explicitTaylorTableau r` and `implicitTaylorTableau r`.
2. **Hermite–Birkhoff (HB) extended Butcher tableaux (Tables 4–9)**:
   exact rational tableaux `hbI2DRK4s2`, `hbI2DRK6s3`, `hbI2DRK8s4`, `hbI3DRK6s2`, `hbI3DRK9s3`,
   and `hbI4DRK8s2`, proving `HasExplicitFirstStage`, `IsStifflyAccurate`, `IsDiagonallyImplicit`
   for `s = 2` vs. `¬ IsDiagonallyImplicit` for `s ≥ 3`, exact stage/quadrature order, sharpness,
   and Banach-space consistency `HasConsistencyOrderOn E q`.
3. **Strong-Stability Preserving (SSP) extended Butcher tableaux (Tables 10–11)**:
   `sspI2DRK3s2` (`IsDiagonallyImplicit`, `¬ HasExplicitFirstStage`, `HasQuadratureOrder 3`,
   `¬ HasQuadratureOrder 4`, and full nonlinear Banach-space consistency
   `sspI2DRK3s2.HasConsistencyOrderOn E 3`) and `sspI2DRK4s5` (exact 15-digit Table 11 entries,
   `IsDiagonallyImplicit`, nonzero `A^{(1)}` and negative `A^{(2)}` diagonals, `< 10⁻¹⁴`
   fourth-order quadrature accuracy, and `> 2 × 10⁻³` fifth-order residual).

## Main declarations

* `isDiagonallyImplicit_of_one_stage`, `isDiagonallyImplicit_of_hasExplicitFirstStage_two`,
  `IsStifflyAccurate`, `explicitTaylor_table2_entries`, `explicitTaylor_hasConsistencyOrderOn`,
  `implicitTaylor_table3_entries`, `implicitTaylor_hasConsistencyOrderOn`.
* `hbI2DRK4s2`, `hbI2DRK6s3`, `hbI2DRK8s4`, `hbI3DRK6s2`, `hbI3DRK9s3`, `hbI4DRK8s2` and their
  structural, order, sharpness, and `HasConsistencyOrderOn` theorems.
* `sspI2DRK3s2`, `sspI2DRK3s2_hasConsistencyOrderOn`, `sspI2DRK4s5`, `sspI2DRK4s5_diag_entries`,
  `sspI2DRK4s5_quadrature_residual_lt`, `sspI2DRK4s5_quadrature_residual_five_gt`.

## Source correspondence

* `arXiv:2302.02882v1`, `sec_mdrk.tex` and
  `sec_butcherTableaux.tex`: `isDiagonallyImplicit_of_one_stage`,
  `isDiagonallyImplicit_of_hasExplicitFirstStage_two`, `IsStifflyAccurate`,
  `explicitTaylor_table2_entries`, `explicitTaylor_exact_order`,
  `explicitTaylor_hasConsistencyOrderOn`, `implicitTaylor_table3_entries`,
  `implicitTaylor_exact_order`, `implicitTaylor_hasConsistencyOrderOn`.
* `arXiv:2302.02882v1`, `sec_butcherTableaux.tex`: `hbI2DRK4s2`, `hbI2DRK6s3`,
  `hbI2DRK8s4`, `hbI3DRK6s2`, `hbI3DRK9s3`, `hbI4DRK8s2` and their associated theorems.
* `arXiv:2302.02882v1`, `sec_butcherTableaux.tex`: `sspI2DRK3s2`,
  `sspI2DRK3s2_isDiagonallyImplicit`, `sspI2DRK3s2_hasQuadratureOrder`,
  `sspI2DRK3s2_hasConsistencyOrderOn`, `sspI2DRK4s5`, `sspI2DRK4s5_isDiagonallyImplicit`,
  `sspI2DRK4s5_diag_entries`, `sspI2DRK4s5_quadrature_residual_lt`,
  `sspI2DRK4s5_quadrature_residual_five_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02882

open Asymptotics Filter NumericalAnalysis Set
open scoped ContDiff Nat Topology

/-! ### 1. Structural Properties of Specific MDRK Families and Taylor Tableaux -/

/-- Every single-stage extended Butcher tableau is diagonally implicit (FSMDRK = DIMDRK at
`s = 1`). -/
theorem isDiagonallyImplicit_of_one_stage {r : ℕ} (T : ExtendedButcherTableau r 1) :
    T.IsDiagonallyImplicit := by
  rw [ExtendedButcherTableau.isDiagonallyImplicit_iff]
  intro _ l ν hlν; rw [Subsingleton.elim l ν] at hlν; exact (lt_irrefl ν hlν).elim

/-- Any two-stage extended Butcher tableau with an explicit first stage is diagonally implicit. -/
theorem isDiagonallyImplicit_of_hasExplicitFirstStage_two {r : ℕ}
    {T : ExtendedButcherTableau r 2} (hT : T.HasExplicitFirstStage) :
    T.IsDiagonallyImplicit := by
  rw [ExtendedButcherTableau.isDiagonallyImplicit_iff]
  rw [ExtendedButcherTableau.hasExplicitFirstStage_iff] at hT
  intro k l ν hlν; exact (hT l (by omega)).2 k ν

/-- An `(s + 1)`-stage extended Butcher tableau is stiffly accurate if its final node equals `1`
and its quadrature weights coincide with the final row of each coupling matrix. -/
def IsStifflyAccurate {r s : ℕ} (T : ExtendedButcherTableau r (s + 1)) : Prop :=
  T.nodes (Fin.last s) = 1 ∧
    ∀ k : Fin r, ∀ ν : Fin (s + 1), T.weights k ν = T.matrix k (Fin.last s) ν

/-- Definitional unfolding of `IsStifflyAccurate`. -/
lemma isStifflyAccurate_def {r s : ℕ} (T : ExtendedButcherTableau r (s + 1)) :
    IsStifflyAccurate T = (T.nodes (Fin.last s) = 1 ∧
      ∀ k : Fin r, ∀ ν : Fin (s + 1), T.weights k ν = T.matrix k (Fin.last s) ν) := rfl

/-- Characterization of `IsStifflyAccurate`. -/
@[simp] lemma isStifflyAccurate_iff {r s : ℕ} {T : ExtendedButcherTableau r (s + 1)} :
    IsStifflyAccurate T ↔ T.nodes (Fin.last s) = 1 ∧
      ∀ k : Fin r, ∀ ν : Fin (s + 1), T.weights k ν = T.matrix k (Fin.last s) ν := Iff.rfl

/-- For a stiffly accurate tableau, `stageOut` of any stage solution `Y` equals `Y (Fin.last s)`. -/
theorem IsStifflyAccurate.stageOut_eq_last {r s : ℕ} {T : ExtendedButcherTableau r (s + 1)}
    (hT : IsStifflyAccurate T) {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Fin r → E → E} {h : ℝ} {y₀ : E} {Y : Fin (s + 1) → E} (hY : T.IsStageSolution D h y₀ Y) :
    T.stageOut D h y₀ Y = Y (Fin.last s) := by
  rw [ExtendedButcherTableau.isStageSolution_iff_forall] at hY
  rw [← hY (Fin.last s), ExtendedButcherTableau.stageOut_apply]; simp_rw [hT.2]

/-- Exact autonomous specialization of `IsStifflyAccurate.stageOut_eq_last`. -/
theorem IsStifflyAccurate.exactStageOut_eq_last {r s : ℕ} {T : ExtendedButcherTableau r (s + 1)}
    (hT : IsStifflyAccurate T) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → E} {h : ℝ} {y₀ : E} {Y : Fin (s + 1) → E} (hY : T.IsExactStageSolution Φ h y₀ Y) :
    T.exactStageOut Φ h y₀ Y = Y (Fin.last s) := by
  rw [ExtendedButcherTableau.exactStageOut_def]
  exact hT.stageOut_eq_last (ExtendedButcherTableau.isExactStageSolution_iff_isStageSolution.mp hY)

/-- For a stiffly accurate tableau, `HasStageOrder q` implies `HasQuadratureOrder q`. -/
theorem IsStifflyAccurate.hasQuadratureOrder_of_hasStageOrder {r s q : ℕ}
    {T : ExtendedButcherTableau r (s + 1)} (hT : IsStifflyAccurate T)
    (hstage : T.HasStageOrder q) : T.HasQuadratureOrder q := by
  rw [ExtendedButcherTableau.hasQuadratureOrder_iff]
  rw [ExtendedButcherTableau.hasStageOrder_iff] at hstage
  intro m hm; have hlast := hstage (Fin.last s) m hm; simp_rw [hT.2]; rwa [hT.1, one_pow] at hlast

/-- Entry characterization of `explicitTaylorTableau r` (Table 2): `c_0 = 0`, `A^{(k)} = 0`, and
`b^{(k)}_0 = 1 / k!`. -/
theorem explicitTaylor_table2_entries (r : ℕ) :
    (explicitTaylorTableau r).nodes 0 = 0 ∧
      ∀ k : Fin r, (explicitTaylorTableau r).matrix k 0 0 = 0 ∧
        (explicitTaylorTableau r).weights k 0 = 1 / ((k.1 + 1).factorial : ℝ) :=
  ⟨explicitTaylorTableau_nodes_apply r 0, fun k ↦
    ⟨explicitTaylorTableau_matrix_apply r k 0 0, explicitTaylorTableau_weights_apply r k 0⟩⟩

/-- Structural properties of `explicitTaylorTableau r` (Table 2). -/
theorem explicitTaylor_isExplicit_and_diagonallyImplicit (r : ℕ) :
    (explicitTaylorTableau r).IsExplicit ∧ (explicitTaylorTableau r).IsDiagonallyImplicit ∧
      (explicitTaylorTableau r).HasExplicitFirstStage :=
  ⟨explicitTaylorTableau_isExplicit r, (explicitTaylorTableau_isExplicit r).isDiagonallyImplicit,
    explicitTaylorTableau_hasExplicitFirstStage r⟩

/-- Exact quadrature and stage order `r` (with sharpness at `r + 1`) for `explicitTaylorTableau r`
(Table 2). -/
theorem explicitTaylor_exact_order (r : ℕ) :
    (explicitTaylorTableau r).HasQuadratureOrder r ∧ (explicitTaylorTableau r).HasStageOrder r ∧
      ¬ (explicitTaylorTableau r).HasQuadratureOrder (r + 1) :=
  ⟨explicitTaylorTableau_hasQuadratureOrder r, explicitTaylorTableau_hasStageOrder r r,
    not_explicitTaylorTableau_hasQuadratureOrder_succ r⟩

/-- Banach-space consistency of order `r` (`1 ≤ r`) for `explicitTaylorTableau r` (Table 2). -/
theorem explicitTaylor_hasConsistencyOrderOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ℕ} (hr : 1 ≤ r) : (explicitTaylorTableau r).HasConsistencyOrderOn E r :=
  explicitTaylorTableau_hasConsistencyOrderOn E hr

/-- Entry characterization of `implicitTaylorTableau r` (Table 3): `c_0 = 1` and
`A^{(k)}_{0,0} = b^{(k)}_0 = (-1)^{k+1} / k!` (`k = k.1 + 1`). -/
theorem implicitTaylor_table3_entries (r : ℕ) :
    (implicitTaylorTableau r).nodes 0 = 1 ∧ ∀ k : Fin r,
      (implicitTaylorTableau r).matrix k 0 0 =
        (-1 : ℝ) ^ ((k.1 + 1) + 1) / ((k.1 + 1).factorial : ℝ) ∧
      (implicitTaylorTableau r).weights k 0 =
        (-1 : ℝ) ^ ((k.1 + 1) + 1) / ((k.1 + 1).factorial : ℝ) :=
  ⟨implicitTaylorTableau_nodes_apply r 0, fun k ↦
    ⟨implicitTaylorTableau_matrix_apply r k 0 0, implicitTaylorTableau_weights_apply r k 0⟩⟩

/-- Structural properties of `implicitTaylorTableau r` (Table 3). -/
theorem implicitTaylor_isDiagonallyImplicit_and_stifflyAccurate (r : ℕ) :
    (implicitTaylorTableau r).IsDiagonallyImplicit ∧ IsStifflyAccurate (implicitTaylorTableau r) ∧
      ¬ (implicitTaylorTableau r).HasExplicitFirstStage := by
  refine ⟨implicitTaylorTableau_isDiagonallyImplicit r, ⟨rfl, fun _ _ ↦ rfl⟩, ?_⟩
  rw [ExtendedButcherTableau.hasExplicitFirstStage_iff]; intro h
  have h0 := (h 0 rfl).1; rw [implicitTaylorTableau_nodes_apply] at h0; norm_num at h0

/-- Exact quadrature and stage order `r` (with sharpness at `r + 1`) for `implicitTaylorTableau r`
(Table 3). -/
theorem implicitTaylor_exact_order (r : ℕ) :
    (implicitTaylorTableau r).HasQuadratureOrder r ∧ (implicitTaylorTableau r).HasStageOrder r ∧
      ¬ (implicitTaylorTableau r).HasQuadratureOrder (r + 1) :=
  ⟨implicitTaylorTableau_hasQuadratureOrder r, implicitTaylorTableau_hasStageOrder r,
    not_implicitTaylorTableau_hasQuadratureOrder_succ r⟩

/-- Banach-space consistency of order `r` (`1 ≤ r`) for `implicitTaylorTableau r` (Table 3). -/
theorem implicitTaylor_hasConsistencyOrderOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ℕ} (hr : 1 ≤ r) : (implicitTaylorTableau r).HasConsistencyOrderOn E r :=
  implicitTaylorTableau_hasConsistencyOrderOn E hr

/-! ### 2. Hermite–Birkhoff (HB) Extended Butcher Tableaux (Tables 4–9) -/

private lemma hasExplicitFirstStage_of_zero {r s : ℕ} (T : ExtendedButcherTableau r (s + 1))
    (hc : T.nodes 0 = 0) (hA : ∀ k : Fin r, ∀ ν : Fin (s + 1), T.matrix k 0 ν = 0) :
    T.HasExplicitFirstStage := by
  rw [ExtendedButcherTableau.hasExplicitFirstStage_iff]
  intro l hl; obtain rfl : l = 0 := Fin.ext hl; exact ⟨hc, hA⟩

private lemma stage_order_eq_at_zero {r s : ℕ} {T : ExtendedButcherTableau r (s + 1)}
    (hT : T.HasExplicitFirstStage) {m : ℕ} (hm : 1 ≤ m) :
    (∑ k : Fin r, if k.1 + 1 ≤ m then
      ∑ ν : Fin (s + 1), T.matrix k 0 ν * T.nodes ν ^ (m - (k.1 + 1)) /
        ((m - (k.1 + 1)).factorial : ℝ)
    else 0) = T.nodes 0 ^ m / (m.factorial : ℝ) := by
  rw [ExtendedButcherTableau.hasExplicitFirstStage_iff] at hT
  obtain ⟨hc, hA⟩ := hT 0 rfl
  have hm0 : m ≠ 0 := by omega
  simp [hc, hA, zero_pow hm0]

private lemma not_hasQuadratureOrder_of_ne {r s q : ℕ} (T : ExtendedButcherTableau r s) (hq : 1 ≤ q)
    (hne : (∑ k : Fin r, if k.1 + 1 ≤ q then
      ∑ l : Fin s, T.weights k l * T.nodes l ^ (q - (k.1 + 1)) /
        ((q - (k.1 + 1)).factorial : ℝ)
    else 0) ≠ 1 / (q.factorial : ℝ)) : ¬ T.HasQuadratureOrder q := by
  rw [ExtendedButcherTableau.hasQuadratureOrder_iff]
  exact fun h ↦ hne (h q (Finset.mem_Icc.mpr ⟨hq, le_rfl⟩))

/-- **HB-I2DRK4-2s** (Table 4): fourth-order two-derivative Hermite–Birkhoff scheme (2 stages). -/
noncomputable def hbI2DRK4s2 : ExtendedButcherTableau 2 2 where
  matrix := ![Matrix.of ![![0, 0], ![1 / 2, 1 / 2]], Matrix.of ![![0, 0], ![1 / 12, -1 / 12]]]
  weights := ![![1 / 2, 1 / 2], ![1 / 12, -1 / 12]]
  nodes := ![0, 1]

/-- `hbI2DRK4s2` has an explicit first stage at `c_0 = 0`. -/
theorem hbI2DRK4s2_hasExplicitFirstStage : hbI2DRK4s2.HasExplicitFirstStage :=
  hasExplicitFirstStage_of_zero hbI2DRK4s2 rfl fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl

/-- `hbI2DRK4s2` is diagonally implicit. -/
theorem hbI2DRK4s2_isDiagonallyImplicit : hbI2DRK4s2.IsDiagonallyImplicit :=
  isDiagonallyImplicit_of_hasExplicitFirstStage_two hbI2DRK4s2_hasExplicitFirstStage

/-- `hbI2DRK4s2` is stiffly accurate. -/
theorem hbI2DRK4s2_isStifflyAccurate : IsStifflyAccurate hbI2DRK4s2 :=
  ⟨rfl, fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl⟩

/-- `hbI2DRK4s2` satisfies `HasStageOrder 4`. -/
theorem hbI2DRK4s2_hasStageOrder : hbI2DRK4s2.HasStageOrder 4 := by
  rw [ExtendedButcherTableau.hasStageOrder_iff]; intro l m hm
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩; fin_cases l
  · exact stage_order_eq_at_zero hbI2DRK4s2_hasExplicitFirstStage hm1
  · interval_cases m <;>
      simp only [Fin.sum_univ_two, Fin.isValue, hbI2DRK4s2] <;> norm_num [Nat.factorial]

/-- `hbI2DRK4s2` satisfies `HasQuadratureOrder 4`. -/
theorem hbI2DRK4s2_hasQuadratureOrder : hbI2DRK4s2.HasQuadratureOrder 4 :=
  hbI2DRK4s2_isStifflyAccurate.hasQuadratureOrder_of_hasStageOrder hbI2DRK4s2_hasStageOrder

/-- Sharpness of order `4` for `hbI2DRK4s2`: `¬ hbI2DRK4s2.HasQuadratureOrder 5`. -/
theorem not_hbI2DRK4s2_hasQuadratureOrder_five : ¬ hbI2DRK4s2.HasQuadratureOrder 5 :=
  not_hasQuadratureOrder_of_ne hbI2DRK4s2 (by omega) (by
    simp only [Fin.sum_univ_two, Fin.isValue, hbI2DRK4s2]; norm_num [Nat.factorial])

/-- `hbI2DRK4s2` has nonlinear consistency order `4` on every real Banach space `E`. -/
theorem hbI2DRK4s2_hasConsistencyOrderOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : hbI2DRK4s2.HasConsistencyOrderOn E 4 :=
  ExtendedButcherTableau.hasConsistencyOrderOn_of_hasStageOrder (by omega)
    hbI2DRK4s2_hasQuadratureOrder hbI2DRK4s2_hasStageOrder

/-- **HB-I2DRK6-3s** (Table 5): sixth-order two-derivative Hermite–Birkhoff scheme (3 stages). -/
noncomputable def hbI2DRK6s3 : ExtendedButcherTableau 2 3 where
  matrix := ![Matrix.of ![![0, 0, 0], ![101 / 480, 8 / 30, 55 / 2400], ![7 / 30, 16 / 30, 7 / 30]],
              Matrix.of ![![0, 0, 0], ![65 / 4800, -25 / 600, -25 / 8000], ![5 / 300, 0, -5 / 300]]]
  weights := ![![7 / 30, 16 / 30, 7 / 30], ![5 / 300, 0, -5 / 300]]
  nodes := ![0, 1 / 2, 1]

/-- `hbI2DRK6s3` has an explicit first stage at `c_0 = 0`. -/
theorem hbI2DRK6s3_hasExplicitFirstStage : hbI2DRK6s3.HasExplicitFirstStage :=
  hasExplicitFirstStage_of_zero hbI2DRK6s3 rfl fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl

/-- Having `s = 3 > 2` stages (`A^{(1)}_{1,2} = 55 / 2400 ≠ 0`), `hbI2DRK6s3` is not diagonally
implicit. -/
theorem not_hbI2DRK6s3_isDiagonallyImplicit : ¬ hbI2DRK6s3.IsDiagonallyImplicit := by
  rw [ExtendedButcherTableau.isDiagonallyImplicit_iff]
  intro h; have h12 := h 0 1 2 (by decide); norm_num [hbI2DRK6s3] at h12

/-- `hbI2DRK6s3` is stiffly accurate. -/
theorem hbI2DRK6s3_isStifflyAccurate : IsStifflyAccurate hbI2DRK6s3 :=
  ⟨rfl, fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl⟩

/-- `hbI2DRK6s3` satisfies `HasStageOrder 6`. -/
theorem hbI2DRK6s3_hasStageOrder : hbI2DRK6s3.HasStageOrder 6 := by
  rw [ExtendedButcherTableau.hasStageOrder_iff]; intro l m hm
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩; fin_cases l
  · exact stage_order_eq_at_zero hbI2DRK6s3_hasExplicitFirstStage hm1
  · interval_cases m <;>
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, hbI2DRK6s3] <;>
      norm_num [Nat.factorial]
  · interval_cases m <;>
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, hbI2DRK6s3] <;>
      norm_num [Nat.factorial]

/-- `hbI2DRK6s3` satisfies `HasQuadratureOrder 6`. -/
theorem hbI2DRK6s3_hasQuadratureOrder : hbI2DRK6s3.HasQuadratureOrder 6 :=
  hbI2DRK6s3_isStifflyAccurate.hasQuadratureOrder_of_hasStageOrder hbI2DRK6s3_hasStageOrder

/-- Sharpness of order `6` for `hbI2DRK6s3`: `¬ hbI2DRK6s3.HasQuadratureOrder 7`. -/
theorem not_hbI2DRK6s3_hasQuadratureOrder_seven : ¬ hbI2DRK6s3.HasQuadratureOrder 7 :=
  not_hasQuadratureOrder_of_ne hbI2DRK6s3 (by omega) (by
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, hbI2DRK6s3]
    norm_num [Nat.factorial])

/-- `hbI2DRK6s3` has nonlinear consistency order `6` on every real Banach space `E`. -/
theorem hbI2DRK6s3_hasConsistencyOrderOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : hbI2DRK6s3.HasConsistencyOrderOn E 6 :=
  ExtendedButcherTableau.hasConsistencyOrderOn_of_hasStageOrder (by omega)
    hbI2DRK6s3_hasQuadratureOrder hbI2DRK6s3_hasStageOrder

/-- **HB-I2DRK8-4s** (Table 6): eighth-order two-derivative Hermite–Birkhoff scheme (4 stages). -/
noncomputable def hbI2DRK8s4 : ExtendedButcherTableau 2 4 where
  matrix := ![Matrix.of ![![0, 0, 0, 0],
                          ![6893 / 54432, 313 / 2016, 89 / 2016, 397 / 54432],
                          ![223 / 1701, 20 / 63, 13 / 63, 20 / 1701],
                          ![31 / 224, 81 / 224, 81 / 224, 31 / 224]],
              Matrix.of ![![0, 0, 0, 0],
                          ![1283 / 272160, -851 / 30240, -269 / 30240, -163 / 272160],
                          ![43 / 8505, -16 / 945, -19 / 945, -8 / 8505],
                          ![19 / 3360, -9 / 1120, 9 / 1120, -19 / 3360]]]
  weights := ![![31 / 224, 81 / 224, 81 / 224, 31 / 224],
               ![19 / 3360, -9 / 1120, 9 / 1120, -19 / 3360]]
  nodes := ![0, 1 / 3, 2 / 3, 1]

/-- `hbI2DRK8s4` has an explicit first stage at `c_0 = 0`. -/
theorem hbI2DRK8s4_hasExplicitFirstStage : hbI2DRK8s4.HasExplicitFirstStage :=
  hasExplicitFirstStage_of_zero hbI2DRK8s4 rfl fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl

/-- Having `s = 4 > 2` stages (`A^{(1)}_{1,2} = 89 / 2016 ≠ 0`), `hbI2DRK8s4` is not diagonally
implicit. -/
theorem not_hbI2DRK8s4_isDiagonallyImplicit : ¬ hbI2DRK8s4.IsDiagonallyImplicit := by
  rw [ExtendedButcherTableau.isDiagonallyImplicit_iff]
  intro h; have h12 := h 0 1 2 (by decide); norm_num [hbI2DRK8s4] at h12

/-- `hbI2DRK8s4` is stiffly accurate. -/
theorem hbI2DRK8s4_isStifflyAccurate : IsStifflyAccurate hbI2DRK8s4 :=
  ⟨rfl, fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl⟩

/-- `hbI2DRK8s4` satisfies `HasStageOrder 8`. -/
theorem hbI2DRK8s4_hasStageOrder : hbI2DRK8s4.HasStageOrder 8 := by
  rw [ExtendedButcherTableau.hasStageOrder_iff]; intro l m hm
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩; fin_cases l
  · exact stage_order_eq_at_zero hbI2DRK8s4_hasExplicitFirstStage hm1
  · interval_cases m <;>
      simp only [Fin.sum_univ_two, Fin.sum_univ_four, Fin.isValue, hbI2DRK8s4] <;>
      norm_num [Nat.factorial]
  · interval_cases m <;>
      simp only [Fin.sum_univ_two, Fin.sum_univ_four, Fin.isValue, hbI2DRK8s4] <;>
      norm_num [Nat.factorial]
  · interval_cases m <;>
      simp only [Fin.sum_univ_two, Fin.sum_univ_four, Fin.isValue, hbI2DRK8s4] <;>
      norm_num [Nat.factorial]

/-- `hbI2DRK8s4` satisfies `HasQuadratureOrder 8`. -/
theorem hbI2DRK8s4_hasQuadratureOrder : hbI2DRK8s4.HasQuadratureOrder 8 :=
  hbI2DRK8s4_isStifflyAccurate.hasQuadratureOrder_of_hasStageOrder hbI2DRK8s4_hasStageOrder

/-- Sharpness of order `8` for `hbI2DRK8s4`: `¬ hbI2DRK8s4.HasQuadratureOrder 9`. -/
theorem not_hbI2DRK8s4_hasQuadratureOrder_nine : ¬ hbI2DRK8s4.HasQuadratureOrder 9 :=
  not_hasQuadratureOrder_of_ne hbI2DRK8s4 (by omega) (by
    simp only [Fin.sum_univ_two, Fin.sum_univ_four, Fin.isValue, hbI2DRK8s4]
    norm_num [Nat.factorial])

/-- `hbI2DRK8s4` has nonlinear consistency order `8` on every real Banach space `E`. -/
theorem hbI2DRK8s4_hasConsistencyOrderOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : hbI2DRK8s4.HasConsistencyOrderOn E 8 :=
  ExtendedButcherTableau.hasConsistencyOrderOn_of_hasStageOrder (by omega)
    hbI2DRK8s4_hasQuadratureOrder hbI2DRK8s4_hasStageOrder

/-- **HB-I3DRK6-2s** (Table 7): sixth-order three-derivative Hermite–Birkhoff scheme (2 stages). -/
noncomputable def hbI3DRK6s2 : ExtendedButcherTableau 3 2 where
  matrix := ![Matrix.of ![![0, 0], ![1 / 2, 1 / 2]], Matrix.of ![![0, 0], ![1 / 10, -1 / 10]],
              Matrix.of ![![0, 0], ![1 / 120, 1 / 120]]]
  weights := ![![1 / 2, 1 / 2], ![1 / 10, -1 / 10], ![1 / 120, 1 / 120]]
  nodes := ![0, 1]

/-- `hbI3DRK6s2` has an explicit first stage at `c_0 = 0`. -/
theorem hbI3DRK6s2_hasExplicitFirstStage : hbI3DRK6s2.HasExplicitFirstStage :=
  hasExplicitFirstStage_of_zero hbI3DRK6s2 rfl fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl

/-- `hbI3DRK6s2` is diagonally implicit. -/
theorem hbI3DRK6s2_isDiagonallyImplicit : hbI3DRK6s2.IsDiagonallyImplicit :=
  isDiagonallyImplicit_of_hasExplicitFirstStage_two hbI3DRK6s2_hasExplicitFirstStage

/-- `hbI3DRK6s2` is stiffly accurate. -/
theorem hbI3DRK6s2_isStifflyAccurate : IsStifflyAccurate hbI3DRK6s2 :=
  ⟨rfl, fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl⟩

/-- `hbI3DRK6s2` satisfies `HasStageOrder 6`. -/
theorem hbI3DRK6s2_hasStageOrder : hbI3DRK6s2.HasStageOrder 6 := by
  rw [ExtendedButcherTableau.hasStageOrder_iff]; intro l m hm
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩; fin_cases l
  · exact stage_order_eq_at_zero hbI3DRK6s2_hasExplicitFirstStage hm1
  · interval_cases m <;>
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, hbI3DRK6s2] <;>
      norm_num [Nat.factorial]

/-- `hbI3DRK6s2` satisfies `HasQuadratureOrder 6`. -/
theorem hbI3DRK6s2_hasQuadratureOrder : hbI3DRK6s2.HasQuadratureOrder 6 :=
  hbI3DRK6s2_isStifflyAccurate.hasQuadratureOrder_of_hasStageOrder hbI3DRK6s2_hasStageOrder

/-- Sharpness of order `6` for `hbI3DRK6s2`: `¬ hbI3DRK6s2.HasQuadratureOrder 7`. -/
theorem not_hbI3DRK6s2_hasQuadratureOrder_seven : ¬ hbI3DRK6s2.HasQuadratureOrder 7 :=
  not_hasQuadratureOrder_of_ne hbI3DRK6s2 (by omega) (by
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, hbI3DRK6s2]
    norm_num [Nat.factorial])

/-- `hbI3DRK6s2` has nonlinear consistency order `6` on every real Banach space `E`. -/
theorem hbI3DRK6s2_hasConsistencyOrderOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : hbI3DRK6s2.HasConsistencyOrderOn E 6 :=
  ExtendedButcherTableau.hasConsistencyOrderOn_of_hasStageOrder (by omega)
    hbI3DRK6s2_hasQuadratureOrder hbI3DRK6s2_hasStageOrder

/-- **HB-I3DRK9-3s** (Table 8): ninth-order three-derivative Hermite–Birkhoff scheme (3 stages). -/
noncomputable def hbI3DRK9s3 : ExtendedButcherTableau 3 3 where
  matrix := ![Matrix.of ![![0, 0, 0],
                          ![5669 / 26880, 32 / 105, -421 / 26880],
                          ![41 / 210, 64 / 105, 41 / 210]],
              Matrix.of ![![0, 0, 0], ![303 / 17920, -1 / 32, 47 / 17920], ![1 / 70, 0, -1 / 70]],
              Matrix.of ![![0, 0, 0],
                          ![169 / 322560, 1 / 315, -41 / 322560],
                          ![1 / 2520, 2 / 315, 1 / 2520]]]
  weights := ![![41 / 210, 64 / 105, 41 / 210], ![1 / 70, 0, -1 / 70],
               ![1 / 2520, 2 / 315, 1 / 2520]]
  nodes := ![0, 1 / 2, 1]

/-- `hbI3DRK9s3` has an explicit first stage at `c_0 = 0`. -/
theorem hbI3DRK9s3_hasExplicitFirstStage : hbI3DRK9s3.HasExplicitFirstStage :=
  hasExplicitFirstStage_of_zero hbI3DRK9s3 rfl fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl

/-- Having `s = 3 > 2` stages (`A^{(1)}_{1,2} = -421 / 26880 ≠ 0`), `hbI3DRK9s3` is not diagonally
implicit. -/
theorem not_hbI3DRK9s3_isDiagonallyImplicit : ¬ hbI3DRK9s3.IsDiagonallyImplicit := by
  rw [ExtendedButcherTableau.isDiagonallyImplicit_iff]
  intro h; have h12 := h 0 1 2 (by decide); norm_num [hbI3DRK9s3] at h12

/-- `hbI3DRK9s3` is stiffly accurate. -/
theorem hbI3DRK9s3_isStifflyAccurate : IsStifflyAccurate hbI3DRK9s3 :=
  ⟨rfl, fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl⟩

/-- `hbI3DRK9s3` satisfies `HasStageOrder 9`. -/
theorem hbI3DRK9s3_hasStageOrder : hbI3DRK9s3.HasStageOrder 9 := by
  rw [ExtendedButcherTableau.hasStageOrder_iff]; intro l m hm
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩; fin_cases l
  · exact stage_order_eq_at_zero hbI3DRK9s3_hasExplicitFirstStage hm1
  · interval_cases m <;>
      simp only [Fin.sum_univ_three, Fin.isValue, hbI3DRK9s3] <;> norm_num [Nat.factorial]
  · interval_cases m <;>
      simp only [Fin.sum_univ_three, Fin.isValue, hbI3DRK9s3] <;> norm_num [Nat.factorial]

/-- Sharpness of stage order `9` for `hbI3DRK9s3`: `¬ hbI3DRK9s3.HasStageOrder 10`. -/
theorem not_hbI3DRK9s3_hasStageOrder_ten : ¬ hbI3DRK9s3.HasStageOrder 10 := by
  rw [ExtendedButcherTableau.hasStageOrder_iff]; intro h
  have h10 := h 1 10 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  simp only [Fin.sum_univ_three, Fin.isValue, hbI3DRK9s3] at h10; norm_num [Nat.factorial] at h10

/-- `hbI3DRK9s3` satisfies `HasQuadratureOrder 9`. -/
theorem hbI3DRK9s3_hasQuadratureOrder : hbI3DRK9s3.HasQuadratureOrder 9 :=
  hbI3DRK9s3_isStifflyAccurate.hasQuadratureOrder_of_hasStageOrder hbI3DRK9s3_hasStageOrder

/-- By symmetry of its three-point Lobatto-type weights, `hbI3DRK9s3` satisfies
`HasQuadratureOrder 10`. -/
theorem hbI3DRK9s3_hasQuadratureOrder_ten : hbI3DRK9s3.HasQuadratureOrder 10 := by
  rw [ExtendedButcherTableau.hasQuadratureOrder_iff]; intro m hm
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
  by_cases hm9 : m ≤ 9
  · exact ExtendedButcherTableau.hasQuadratureOrder_iff.mp hbI3DRK9s3_hasQuadratureOrder m
      (Finset.mem_Icc.mpr ⟨hm1, hm9⟩)
  · obtain rfl : m = 10 := by omega
    simp only [Fin.sum_univ_three, Fin.isValue, hbI3DRK9s3]; norm_num [Nat.factorial]

/-- Sharpness of quadrature order for `hbI3DRK9s3`: `¬ hbI3DRK9s3.HasQuadratureOrder 11`. -/
theorem not_hbI3DRK9s3_hasQuadratureOrder_eleven : ¬ hbI3DRK9s3.HasQuadratureOrder 11 :=
  not_hasQuadratureOrder_of_ne hbI3DRK9s3 (by omega) (by
    simp only [Fin.sum_univ_three, Fin.isValue, hbI3DRK9s3]; norm_num [Nat.factorial])

/-- `hbI3DRK9s3` has nonlinear consistency order `9` on every real Banach space `E`. -/
theorem hbI3DRK9s3_hasConsistencyOrderOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : hbI3DRK9s3.HasConsistencyOrderOn E 9 :=
  ExtendedButcherTableau.hasConsistencyOrderOn_of_hasStageOrder (by omega)
    hbI3DRK9s3_hasQuadratureOrder hbI3DRK9s3_hasStageOrder

/-- **HB-I4DRK8-2s** (Table 9): eighth-order four-derivative Hermite–Birkhoff scheme (2 stages). -/
noncomputable def hbI4DRK8s2 : ExtendedButcherTableau 4 2 where
  matrix := ![Matrix.of ![![0, 0], ![1 / 2, 1 / 2]], Matrix.of ![![0, 0], ![3 / 28, -3 / 28]],
              Matrix.of ![![0, 0], ![1 / 84, 1 / 84]],
              Matrix.of ![![0, 0], ![1 / 1680, -1 / 1680]]]
  weights := ![![1 / 2, 1 / 2], ![3 / 28, -3 / 28], ![1 / 84, 1 / 84], ![1 / 1680, -1 / 1680]]
  nodes := ![0, 1]

/-- `hbI4DRK8s2` has an explicit first stage at `c_0 = 0`. -/
theorem hbI4DRK8s2_hasExplicitFirstStage : hbI4DRK8s2.HasExplicitFirstStage :=
  hasExplicitFirstStage_of_zero hbI4DRK8s2 rfl fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl

/-- `hbI4DRK8s2` is diagonally implicit. -/
theorem hbI4DRK8s2_isDiagonallyImplicit : hbI4DRK8s2.IsDiagonallyImplicit :=
  isDiagonallyImplicit_of_hasExplicitFirstStage_two hbI4DRK8s2_hasExplicitFirstStage

/-- `hbI4DRK8s2` is stiffly accurate. -/
theorem hbI4DRK8s2_isStifflyAccurate : IsStifflyAccurate hbI4DRK8s2 :=
  ⟨rfl, fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl⟩

/-- `hbI4DRK8s2` satisfies `HasStageOrder 8`. -/
theorem hbI4DRK8s2_hasStageOrder : hbI4DRK8s2.HasStageOrder 8 := by
  rw [ExtendedButcherTableau.hasStageOrder_iff]; intro l m hm
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩; fin_cases l
  · exact stage_order_eq_at_zero hbI4DRK8s2_hasExplicitFirstStage hm1
  · interval_cases m <;>
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue, hbI4DRK8s2] <;>
      norm_num [Nat.factorial]

/-- `hbI4DRK8s2` satisfies `HasQuadratureOrder 8`. -/
theorem hbI4DRK8s2_hasQuadratureOrder : hbI4DRK8s2.HasQuadratureOrder 8 :=
  hbI4DRK8s2_isStifflyAccurate.hasQuadratureOrder_of_hasStageOrder hbI4DRK8s2_hasStageOrder

/-- Sharpness of order `8` for `hbI4DRK8s2`: `¬ hbI4DRK8s2.HasQuadratureOrder 9`. -/
theorem not_hbI4DRK8s2_hasQuadratureOrder_nine : ¬ hbI4DRK8s2.HasQuadratureOrder 9 :=
  not_hasQuadratureOrder_of_ne hbI4DRK8s2 (by omega) (by
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue, hbI4DRK8s2]
    norm_num [Nat.factorial])

/-- `hbI4DRK8s2` has nonlinear consistency order `8` on every real Banach space `E`. -/
theorem hbI4DRK8s2_hasConsistencyOrderOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : hbI4DRK8s2.HasConsistencyOrderOn E 8 :=
  ExtendedButcherTableau.hasConsistencyOrderOn_of_hasStageOrder (by omega)
    hbI4DRK8s2_hasQuadratureOrder hbI4DRK8s2_hasStageOrder

/-! ### 3. Strong-Stability Preserving (SSP) Extended Butcher Tableaux (Tables 10–11) -/

/-- **SSP-I2DRK3-2s** (Table 10): third-order two-derivative SSP scheme (2 stages, Gottlieb et al.
2022). -/
noncomputable def sspI2DRK3s2 : ExtendedButcherTableau 2 2 where
  matrix := ![Matrix.of ![![0, 0], ![0, 1]], Matrix.of ![![-1 / 6, 0], ![-1 / 6, -1 / 3]]]
  weights := ![![0, 1], ![-1 / 6, -1 / 3]]
  nodes := ![0, 1]

/-- `sspI2DRK3s2` is diagonally implicit. -/
theorem sspI2DRK3s2_isDiagonallyImplicit : sspI2DRK3s2.IsDiagonallyImplicit := by
  rw [ExtendedButcherTableau.isDiagonallyImplicit_iff]
  intro k l ν hlν; fin_cases k <;> fin_cases l <;> fin_cases ν <;> simp_all [sspI2DRK3s2]

/-- Because `A^{(2)}_{0,0} = -1 / 6 ≠ 0`, `sspI2DRK3s2` does not have an explicit first stage. -/
theorem not_sspI2DRK3s2_hasExplicitFirstStage : ¬ sspI2DRK3s2.HasExplicitFirstStage := by
  rw [ExtendedButcherTableau.hasExplicitFirstStage_iff]
  intro h; have h00 := (h 0 rfl).2 1 0; norm_num [sspI2DRK3s2] at h00

/-- `sspI2DRK3s2` is stiffly accurate. -/
theorem sspI2DRK3s2_isStifflyAccurate : IsStifflyAccurate sspI2DRK3s2 :=
  ⟨rfl, fun k ν ↦ by fin_cases k <;> fin_cases ν <;> rfl⟩

/-- `sspI2DRK3s2` satisfies `HasStageOrder 1` and `¬ HasStageOrder 2`. -/
theorem sspI2DRK3s2_stageOrder_one_and_not_two :
    sspI2DRK3s2.HasStageOrder 1 ∧ ¬ sspI2DRK3s2.HasStageOrder 2 := by
  refine ⟨?_, ?_⟩
  · rw [ExtendedButcherTableau.hasStageOrder_iff]; intro l m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩; obtain rfl : m = 1 := by omega
    fin_cases l <;>
      simp only [Fin.sum_univ_two, Fin.isValue, sspI2DRK3s2] <;> norm_num [Nat.factorial]
  · rw [ExtendedButcherTableau.hasStageOrder_iff]; intro h
    have h02 := h 0 2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    simp only [Fin.sum_univ_two, Fin.isValue, sspI2DRK3s2] at h02; norm_num [Nat.factorial] at h02

/-- `sspI2DRK3s2` satisfies `HasQuadratureOrder 3`. -/
theorem sspI2DRK3s2_hasQuadratureOrder : sspI2DRK3s2.HasQuadratureOrder 3 := by
  rw [ExtendedButcherTableau.hasQuadratureOrder_iff]; intro m hm
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
  interval_cases m <;>
    simp only [Fin.sum_univ_two, Fin.isValue, sspI2DRK3s2] <;> norm_num [Nat.factorial]

/-- Sharpness of quadrature order `3` for `sspI2DRK3s2`: `¬ sspI2DRK3s2.HasQuadratureOrder 4`. -/
theorem not_sspI2DRK3s2_hasQuadratureOrder_four : ¬ sspI2DRK3s2.HasQuadratureOrder 4 :=
  not_hasQuadratureOrder_of_ne sspI2DRK3s2 (by omega) (by
    simp only [Fin.sum_univ_two, Fin.isValue, sspI2DRK3s2]; norm_num [Nat.factorial])

section SSPConsistency

private lemma contDiff_iteratedDeriv_add_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {d k : ℕ} (hg : ContDiff ℝ ((d + k : ℕ) : ℕ∞ω) g) :
    ContDiff ℝ (d : ℕ) (iteratedDeriv k g) := by
  have hg' : ContDiff ℝ (d + k : ℕ) g := hg
  rw [contDiff_nat_iff_iteratedDeriv] at hg' ⊢
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩ <;>
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
  · exact hg'.1 (m + k) (by omega)
  · exact hg'.2 (m + k) (by omega)

private lemma taylor_shift_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {d : ℕ} (hg : ContDiff ℝ ((d + 1 : ℕ) : ℕ∞ω) g) (t₀ : ℝ) :
    (fun h : ℝ ↦ g (t₀ + h) -
      ∑ m ∈ Finset.range (d + 1), (h ^ m / (m.factorial : ℝ)) • iteratedDeriv m g t₀)
        =O[𝓝 0] fun h ↦ h ^ (d + 1) := by
  have ho := (taylor_isLittleO_univ (x₀ := t₀) (n := d + 1) hg).isBigO
  have htop : (fun x : ℝ ↦
      ((x - t₀) ^ (d + 1) / ((d + 1).factorial : ℝ)) • iteratedDeriv (d + 1) g t₀)
        =O[𝓝 t₀] fun x ↦ (x - t₀) ^ (d + 1) := by
    refine IsBigO.of_bound (‖iteratedDeriv (d + 1) g t₀‖ / ((d + 1).factorial : ℝ)) ?_
    filter_upwards with x
    rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast, Real.norm_eq_abs]
    exact le_of_eq (by ring)
  have hsum : (fun x ↦ g x -
      ∑ m ∈ Finset.range (d + 1), ((x - t₀) ^ m / (m.factorial : ℝ)) • iteratedDeriv m g t₀)
        =O[𝓝 t₀] fun x ↦ (x - t₀) ^ (d + 1) := by
    refine (ho.add htop).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [taylor_within_apply, Finset.sum_range_succ]
    simp only [iteratedDerivWithin_univ, inv_mul_eq_div]; abel
  have htend : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝 0) (𝓝 t₀) :=
    Continuous.tendsto' (by fun_prop) 0 t₀ (by ring)
  refine (hsum.comp_tendsto htend).congr' (Eventually.of_forall fun h ↦ ?_)
    (Eventually.of_forall fun h ↦ ?_) <;> simp [add_sub_cancel_left]

private lemma sspI2DRK3s2_quadrature_defect_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y : ℝ → E} (hy : ContDiff ℝ ((4 : ℕ) : ℕ∞ω) y) (t₀ : ℝ) :
    (fun h : ℝ ↦ (y t₀ + h • iteratedDeriv 1 y (t₀ + h) +
      (-1 / 6 * h ^ 2) • iteratedDeriv 2 y t₀ +
      (-1 / 3 * h ^ 2) • iteratedDeriv 2 y (t₀ + h)) - y (t₀ + h))
        =O[𝓝 0] fun h ↦ h ^ 4 := by
  have hy1 := contDiff_iteratedDeriv_add_aux (d := 3) (k := 1) hy
  have hy2 := contDiff_iteratedDeriv_add_aux (d := 2) (k := 2) hy
  have hR0 := taylor_shift_isBigO (d := 3) hy t₀
  have hR1 : (fun h : ℝ ↦ h • (iteratedDeriv 1 y (t₀ + h) -
      ∑ m ∈ Finset.range 3, (h ^ m / (m.factorial : ℝ)) •
        iteratedDeriv m (iteratedDeriv 1 y) t₀)) =O[𝓝 0] fun h ↦ h ^ 4 :=
    ((isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).smul (taylor_shift_isBigO (d := 2) hy1 t₀)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun h ↦ by simp only [smul_eq_mul]; ring)
  have hR2 : (fun h : ℝ ↦ h ^ 2 • (iteratedDeriv 2 y (t₀ + h) -
      ∑ m ∈ Finset.range 2, (h ^ m / (m.factorial : ℝ)) •
        iteratedDeriv m (iteratedDeriv 2 y) t₀)) =O[𝓝 0] fun h ↦ h ^ 4 :=
    ((isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).smul (taylor_shift_isBigO (d := 1) hy2 t₀)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun h ↦ by simp only [smul_eq_mul]; ring)
  have hiter : ∀ j k : ℕ,
      iteratedDeriv j (iteratedDeriv k y) t₀ = iteratedDeriv (j + k) y t₀ := fun j k ↦ by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
  refine ((hR1.add (hR2.const_smul_left (-1 / 3 : ℝ))).sub hR0).congr'
    (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  have hs0 : (∑ m ∈ Finset.range (3 + 1), (h ^ m / (m.factorial : ℝ)) • iteratedDeriv m y t₀) =
      y t₀ + h • iteratedDeriv 1 y t₀ + (h ^ 2 / 2) • iteratedDeriv 2 y t₀ +
        (h ^ 3 / 6) • iteratedDeriv 3 y t₀ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [iteratedDeriv_zero]; norm_num [Nat.factorial]
  have hs1 : (∑ m ∈ Finset.range 3,
      (h ^ m / (m.factorial : ℝ)) • iteratedDeriv m (iteratedDeriv 1 y) t₀) =
      iteratedDeriv 1 y t₀ + h • iteratedDeriv 2 y t₀ + (h ^ 2 / 2) • iteratedDeriv 3 y t₀ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hiter, zero_add, Nat.reduceAdd]; norm_num [Nat.factorial]
  have hs2 : (∑ m ∈ Finset.range 2,
      (h ^ m / (m.factorial : ℝ)) • iteratedDeriv m (iteratedDeriv 2 y) t₀) =
      iteratedDeriv 2 y t₀ + h • iteratedDeriv 3 y t₀ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hiter, zero_add, Nat.reduceAdd]; norm_num [Nat.factorial]
  change h • (iteratedDeriv 1 y (t₀ + h) -
      ∑ m ∈ Finset.range 3, (h ^ m / (m.factorial : ℝ)) • iteratedDeriv m (iteratedDeriv 1 y) t₀) +
    (-1 / 3 : ℝ) • (h ^ 2 • (iteratedDeriv 2 y (t₀ + h) -
      ∑ m ∈ Finset.range 2,
        (h ^ m / (m.factorial : ℝ)) • iteratedDeriv m (iteratedDeriv 2 y) t₀)) -
    (y (t₀ + h) - ∑ m ∈ Finset.range (3 + 1), (h ^ m / (m.factorial : ℝ)) • iteratedDeriv m y t₀) =
    (y t₀ + h • iteratedDeriv 1 y (t₀ + h) + (-1 / 6 * h ^ 2) • iteratedDeriv 2 y t₀ +
      (-1 / 3 * h ^ 2) • iteratedDeriv 2 y (t₀ + h)) - y (t₀ + h)
  rw [hs0, hs1, hs2]; module

private lemma sspI2DRK3s2_exactStageMap_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → E) (h : ℝ) (y₀ : E) (W : Fin 2 → E) :
    sspI2DRK3s2.exactStageMap Φ h y₀ W 0 =
      y₀ + h ^ 2 • ((-1 / 6 : ℝ) • ODE.autonomousJet Φ 2 (W 0)) := by
  simp [ExtendedButcherTableau.exactStageMap_apply, Fin.sum_univ_two, sspI2DRK3s2]

private lemma sspI2DRK3s2_exactStageMap_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → E) (h : ℝ) (y₀ : E) (W : Fin 2 → E) :
    sspI2DRK3s2.exactStageMap Φ h y₀ W 1 =
      y₀ + h • Φ (W 1) + h ^ 2 • ((-1 / 6 : ℝ) • ODE.autonomousJet Φ 2 (W 0) +
        (-1 / 3 : ℝ) • ODE.autonomousJet Φ 2 (W 1)) := by
  simp [ExtendedButcherTableau.exactStageMap_apply, Fin.sum_univ_two, sspI2DRK3s2, ← add_assoc]

private lemma exists_jet_bounds_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → E} (hΦ : ContDiff ℝ (2 : ℕ) Φ) (y₀ : E) :
    ∃ R > 0, ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ k : Fin 2, ∀ u ∈ Metric.closedBall y₀ R, ‖exactJets Φ 2 k u‖ ≤ M) ∧
      (∀ k : Fin 2, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
        ‖exactJets Φ 2 k u - exactJets Φ 2 k v‖ ≤ L * ‖u - v‖) := by
  have hc1 : ∀ k : Fin 2, ContDiff ℝ 1 (exactJets Φ 2 k) := fun k ↦ by
    rw [exactJets_def]
    exact ODE.contDiff_autonomousJet hΦ (by exact_mod_cast (by omega : 1 + (k.1 + 1) ≤ 2 + 1))
  have hinter : (⋂ k : Fin 2,
      {u : E | ‖fderiv ℝ (exactJets Φ 2 k) u‖ ≤ ‖fderiv ℝ (exactJets Φ 2 k) y₀‖ + 1}) ∈ 𝓝 y₀ :=
    Filter.iInter_mem.mpr fun k ↦
      (((hc1 k).continuous_fderiv one_ne_zero).norm.continuousAt).eventually
        (ge_mem_nhds (by linarith))
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hinter
  let L : ℝ := ∑ k : Fin 2, (‖fderiv ℝ (exactJets Φ 2 k) y₀‖ + 1)
  let M : ℝ := (∑ k : Fin 2, ‖exactJets Φ 2 k y₀‖) + L * R
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) zero_le_one
  have hM_nn : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg hL_nn hR.le)
  have hLip : ∀ k : Fin 2, ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖exactJets Φ 2 k u - exactJets Φ 2 k v‖ ≤ L * ‖u - v‖ := fun k u hu v hv ↦ by
    refine (convex_closedBall y₀ R).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ ((hc1 k).differentiable one_ne_zero) w) (fun w hw ↦ ?_) hv hu
    exact ((Set.mem_iInter.mp (hsub hw)) k).trans
      (Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖fderiv ℝ (exactJets Φ 2 j) y₀‖ + 1)
        (fun _ _ ↦ add_nonneg (norm_nonneg _) zero_le_one) (Finset.mem_univ k))
  refine ⟨R, hR, M, hM_nn, L, hL_nn, fun k u hu ↦ ?_, hLip⟩
  have huR : ‖u - y₀‖ ≤ R := by simpa [dist_eq_norm] using hu
  have hk0 : ‖exactJets Φ 2 k y₀‖ ≤ ∑ j : Fin 2, ‖exactJets Φ 2 j y₀‖ :=
    Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖exactJets Φ 2 j y₀‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
  exact (norm_le_insert' _ _).trans (add_le_add hk0
    ((hLip k u hu y₀ (Metric.mem_closedBall_self hR.le)).trans
      (mul_le_mul_of_nonneg_left huR hL_nn)))

/-- **Nonlinear Banach-space consistency of order `3` for `SSP-I2DRK3-2s`** (Table 10): despite
having stage order only `1`, the `O(h^2)` shift in stage `0` enters stage `1` and the stiffly
accurate readout solely through `h^2 A^{(2)}_{1,0} J_2(Φ)(Y_0)`, preserving full `O(h^4)` local
truncation error on every real Banach space `E`. -/
theorem sspI2DRK3s2_hasConsistencyOrderOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : sspI2DRK3s2.HasConsistencyOrderOn E 3 := by
  rw [ExtendedButcherTableau.hasConsistencyOrderOn_iff]; intro Φ hΦ y hy t₀
  obtain ⟨R, hR, M, -, L, hL, hM_bd, hLip⟩ :=
    exists_jet_bounds_two (hΦ.of_le (by norm_num)) (y t₀)
  let h₀ := sspI2DRK3s2.localStepThreshold R M L
  have hh₀_pos : 0 < h₀ := sspI2DRK3s2.localStepThreshold_pos hR M L
  have hex : ∀ h : ℝ, |h| ≤ h₀ →
      ∃! Y : Fin 2 → E, (∀ l : Fin 2, Y l ∈ Metric.closedBall (y t₀) R) ∧
        sspI2DRK3s2.IsExactStageSolution Φ h (y t₀) Y := fun h hh ↦ by
    simpa [ExtendedButcherTableau.isExactStageSolution_iff,
      ExtendedButcherTableau.exactStageMap_def] using
      sspI2DRK3s2.existsUnique_isStageSolution_closedBall (y t₀) hR hM_bd hLip hh
  classical
  let Y : ℝ → Fin 2 → E := fun h ↦
    if hh : |h| ≤ h₀ then (hex h hh).exists.choose else fun _ ↦ y t₀
  have hY_ev : ∀ᶠ h in 𝓝 0, (∀ l : Fin 2, Y h l ∈ Metric.closedBall (y t₀) R) ∧
      sspI2DRK3s2.IsExactStageSolution Φ h (y t₀) (Y h) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hh₀_pos] with h hh
    have hh' : |h| ≤ h₀ := by simpa [Real.dist_eq] using hh
    dsimp only [Y]; split_ifs; exact (hex h hh').exists.choose_spec
  refine ⟨R, hR, Y, hY_ev, ?_⟩
  have hy_cd : ContDiff ℝ ((6 : ℕ) : ℕ∞ω) y := by
    rw [← contDiffOn_univ]
    exact ODE.contDiffOn_of_hasDerivAt_autonomous isOpen_univ (fun t _ ↦ hy t) hΦ
  have hjet1 : ∀ t : ℝ, ODE.autonomousJet Φ 1 (y t) = iteratedDeriv 1 y t := fun t ↦
    (ODE.iteratedDeriv_eq_autonomousJet hy hΦ (by norm_num) t).symm
  have hjet2 : ∀ t : ℝ, ODE.autonomousJet Φ 2 (y t) = iteratedDeriv 2 y t := fun t ↦
    (ODE.iteratedDeriv_eq_autonomousJet hy hΦ (by norm_num) t).symm
  let Z : ℝ → Fin 2 → E := fun h ↦
    ![y t₀ + (-1 / 6 * h ^ 2) • ODE.autonomousJet Φ 2 (y t₀), y (t₀ + h)]
  have hZ_ball : ∀ᶠ h in 𝓝 0, ∀ l : Fin 2, Z h l ∈ Metric.closedBall (y t₀) R := by
    refine Filter.eventually_all.mpr fun l ↦ ?_; fin_cases l
    · have hcont0 : Tendsto (fun h : ℝ ↦
          y t₀ + (-1 / 6 * h ^ 2) • ODE.autonomousJet Φ 2 (y t₀)) (𝓝 0) (𝓝 (y t₀)) := by
        simpa using (tendsto_const_nhds.add
          (((continuous_pow 2).const_mul (-1 / 6 : ℝ)).tendsto 0 |>.smul_const
            (ODE.autonomousJet Φ 2 (y t₀))))
      exact hcont0.eventually (Metric.closedBall_mem_nhds (y t₀) hR)
    · exact ((hy_cd.continuous.comp (by fun_prop)).tendsto' 0 (y t₀) (by simp)).eventually
        (Metric.closedBall_mem_nhds (y t₀) hR)
  have hJ2_diff : (fun h : ℝ ↦ (-1 / 6 * h ^ 2) •
      (ODE.autonomousJet Φ 2 (Z h 0) - ODE.autonomousJet Φ 2 (y t₀))) =O[𝓝 0] fun h ↦ h ^ 4 := by
    refine IsBigO.of_bound (L * ‖ODE.autonomousJet Φ 2 (y t₀)‖ / 36) ?_
    filter_upwards [hZ_ball] with h hZb
    have hlip0 := hLip 1 (Z h 0) (hZb 0) (y t₀) (Metric.mem_closedBall_self hR.le)
    simp only [exactJets_apply] at hlip0
    have hZ0 : Z h 0 - y t₀ = (-1 / 6 * h ^ 2) • ODE.autonomousJet Φ 2 (y t₀) := by simp [Z]
    rw [hZ0, norm_smul, Real.norm_eq_abs] at hlip0
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have habs2 : |-1 / 6 * h ^ 2| = |h| ^ 2 / 6 := by rw [abs_mul, abs_pow]; norm_num; ring
    rw [habs2] at hlip0 ⊢
    calc
      (|h| ^ 2 / 6) * ‖ODE.autonomousJet Φ 2 (Z h 0) - ODE.autonomousJet Φ 2 (y t₀)‖
          ≤ (|h| ^ 2 / 6) * (L * ((|h| ^ 2 / 6) * ‖ODE.autonomousJet Φ 2 (y t₀)‖)) :=
        mul_le_mul_of_nonneg_left hlip0 (by positivity)
      _ = (L * ‖ODE.autonomousJet Φ 2 (y t₀)‖ / 36) * |h ^ 4| := by rw [abs_pow]; ring
  have hdef : (fun h : ℝ ↦ sspI2DRK3s2.exactStageMap Φ h (y t₀) (Z h) - Z h)
      =O[𝓝 0] fun h ↦ h ^ 4 := by
    rw [isBigO_pi]; intro l; fin_cases l
    · refine hJ2_diff.congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
      simp only [Pi.sub_apply, Fin.zero_eta]; rw [sspI2DRK3s2_exactStageMap_zero]
      generalize ODE.autonomousJet Φ 2 (Z h 0) = u; simp only [Z, Matrix.cons_val_zero]; module
    · have hQ := sspI2DRK3s2_quadrature_defect_isBigO (hy_cd.of_le (by norm_num)) t₀
      refine (hJ2_diff.add hQ).congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
      simp only [Pi.sub_apply, Fin.mk_one]; rw [sspI2DRK3s2_exactStageMap_one]
      generalize ODE.autonomousJet Φ 2 (Z h 0) = u
      have hz1 : Z h 1 = y (t₀ + h) := rfl
      have hΦy : Φ (y (t₀ + h)) = iteratedDeriv 1 y (t₀ + h) := by
        rw [← hjet1, ODE.autonomousJet_one]
      rw [hz1, hΦy, hjet2 (t₀ + h), hjet2 t₀]; module
  obtain ⟨C, hC⟩ := hdef.bound
  let h₁ : ℝ := min 1 ((1 / 3) / (L + 1))
  have hh₁_pos : 0 < h₁ := lt_min zero_lt_one (div_pos (by norm_num) (by linarith))
  refine IsBigO.of_bound (2 * max C 0) ?_
  filter_upwards [hY_ev, hZ_ball, hC, Metric.closedBall_mem_nhds (0 : ℝ) hh₁_pos]
    with h ⟨hYb, hYsol⟩ hZb hdef_bd hh₁
  have habs : |h| ≤ h₁ := by simpa [Real.dist_eq] using hh₁
  have hh_le_one : |h| ≤ 1 := habs.trans (min_le_left _ _)
  have hL_prod : |h| * L ≤ 1 / 3 := by
    have h1 : |h| * (L + 1) ≤ 1 / 3 :=
      (le_div_iff₀ (by linarith)).mp (habs.trans (min_le_right _ _))
    nlinarith [abs_nonneg h]
  have hrow : ∀ l : Fin 2,
      (∑ k : Fin 2, |h| ^ (k.1 + 1) * (∑ ν : Fin 2, |sspI2DRK3s2.matrix k l ν|) * L) ≤
        1 / 2 := fun l ↦ by
    have hsq_le : h ^ 2 * L ≤ |h| * L := by
      refine mul_le_mul_of_nonneg_right ?_ hL; rw [← sq_abs]; nlinarith [abs_nonneg h]
    have hsq_nn : 0 ≤ h ^ 2 * L := mul_nonneg (sq_nonneg h) hL
    fin_cases l <;>
      simp only [Fin.sum_univ_two, Fin.isValue, sspI2DRK3s2] <;> norm_num <;> linarith
  have hst := sspI2DRK3s2.norm_sub_le_of_isStageSolution_closedBall
    (ExtendedButcherTableau.isExactStageSolution_iff_isStageSolution.mp hYsol)
    hYb hZb hLip (by norm_num : (1 / 2 : ℝ) < 1) hrow
  rw [sspI2DRK3s2_isStifflyAccurate.exactStageOut_eq_last hYsol]
  have hY1_le : ‖Y h 1 - y (t₀ + h)‖ ≤ ‖Y h - Z h‖ := by
    simpa [Z] using norm_le_pi_norm (Y h - Z h) (1 : Fin 2)
  have hdef_max : ‖sspI2DRK3s2.exactStageMap Φ h (y t₀) (Z h) - Z h‖ ≤ max C 0 * ‖h ^ 4‖ :=
    hdef_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  calc
    ‖Y h 1 - y (t₀ + h)‖ ≤ ‖Y h - Z h‖ := hY1_le
    _ ≤ (1 - (1 / 2 : ℝ))⁻¹ * ‖sspI2DRK3s2.exactStageMap Φ h (y t₀) (Z h) - Z h‖ := by
      simpa [ExtendedButcherTableau.exactStageMap_def] using hst
    _ = 2 * ‖sspI2DRK3s2.exactStageMap Φ h (y t₀) (Z h) - Z h‖ := by ring
    _ ≤ 2 * (max C 0 * ‖h ^ 4‖) := mul_le_mul_of_nonneg_left hdef_max (by norm_num)
    _ = (2 * max C 0) * ‖h ^ 4‖ := by ring

end SSPConsistency

/-- **SSP-I2DRK4-5s** (Table 11): fourth-order two-derivative SSP scheme using five stages with the
exact 15-decimal-digit entries printed in Table 11 (Gottlieb et al. 2022). -/
noncomputable def sspI2DRK4s5 : ExtendedButcherTableau 2 5 where
  matrix := ![Matrix.of ![![0.660949255604937, 0, 0, 0, 0],
                          ![0.660949255604937, 0.242201390400848, 0, 0, 0],
                          ![0.660949255604937, 0.221847558352979, 1.137542996287740, 0, 0],
                          ![0.060653001401867, 0.020022818960029, 0.102668776898047,
                            0.191388711018110, 0],
                          ![0.060653001401867, 0.020022818960029, 0.102668776898047,
                            0.191388711018110, 0.625266691721946]],
              Matrix.of ![![-0.177750705279127, 0, 0, 0, 0],
                          ![-0.177750705279127, -0.354733903778084, 0, 0, 0],
                          ![-0.177750705279127, -0.324923198367868, -0.403963513682271, 0, 0],
                          ![-0.016311560509453, -0.029325895786881, -0.036459667895230,
                            -0.161628266349058, 0],
                          ![-0.016311560509453, -0.029325895786881, -0.036459667895230,
                            -0.161628266349058, -0.218859021269943]]]
  weights := ![![0.060653001401867, 0.020022818960029, 0.102668776898047,
                 0.191388711018110, 0.625266691721946],
               ![-0.016311560509453, -0.029325895786881, -0.036459667895230,
                 -0.161628266349058, -0.218859021269943]]
  nodes := ![0.660949255604937, 0.903150646005785, 2.020339810245656,
             0.374733308278053, 1.000000000000000]

/-- `sspI2DRK4s5` is diagonally implicit. -/
theorem sspI2DRK4s5_isDiagonallyImplicit : sspI2DRK4s5.IsDiagonallyImplicit := by
  rw [ExtendedButcherTableau.isDiagonallyImplicit_iff]
  intro k l ν hlν; fin_cases k <;> fin_cases l <;> fin_cases ν <;> simp_all [sspI2DRK4s5]

/-- `sspI2DRK4s5` does not have an explicit first stage (`c_0 = 0.660949255604937 ≠ 0`). -/
theorem not_sspI2DRK4s5_hasExplicitFirstStage : ¬ sspI2DRK4s5.HasExplicitFirstStage := by
  rw [ExtendedButcherTableau.hasExplicitFirstStage_iff]
  intro h; have hc0 := (h 0 rfl).1; norm_num [sspI2DRK4s5] at hc0

/-- `sspI2DRK4s5` is stiffly accurate. -/
theorem sspI2DRK4s5_isStifflyAccurate : IsStifflyAccurate sspI2DRK4s5 := by
  refine ⟨by norm_num [sspI2DRK4s5, Fin.last], fun k ν ↦ ?_⟩
  fin_cases k <;> fin_cases ν <;> rfl

/-- Every stage `l` of `sspI2DRK4s5` has a nonzero first-jet diagonal entry `A^{(1)}_{l,l} ≠ 0`
and a strictly negative second-jet backward-stabilization diagonal entry `A^{(2)}_{l,l} < 0`. -/
theorem sspI2DRK4s5_diag_entries (l : Fin 5) :
    sspI2DRK4s5.matrix 0 l l ≠ 0 ∧ sspI2DRK4s5.matrix 1 l l < 0 := by
  fin_cases l <;> norm_num [sspI2DRK4s5]

/-- Quantitative 15-digit fourth-order quadrature accuracy of Table 11 (`sspI2DRK4s5`): for every
`m ∈ {1, 2, 3, 4}`, the Hermite–Birkhoff quadrature residual is strictly less than `10⁻¹⁴`. -/
theorem sspI2DRK4s5_quadrature_residual_lt {m : ℕ} (hm : m ∈ Finset.Icc 1 4) :
    |(∑ k : Fin 2, if k.1 + 1 ≤ m then
        ∑ l : Fin 5, sspI2DRK4s5.weights k l * sspI2DRK4s5.nodes l ^ (m - (k.1 + 1)) /
          ((m - (k.1 + 1)).factorial : ℝ)
      else 0) - 1 / (m.factorial : ℝ)| < (10 : ℝ)⁻¹ ^ 14 := by
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
  interval_cases m <;>
    simp only [Fin.sum_univ_two, Fin.sum_univ_five, Fin.isValue, sspI2DRK4s5] <;>
    norm_num [Nat.factorial]

/-- Sharpness of fourth-order accuracy for `sspI2DRK4s5`: at `m = 5`, the quadrature residual
exceeds `2 / 1000`. -/
theorem sspI2DRK4s5_quadrature_residual_five_gt :
    (2 : ℝ) / 1000 <
      |(∑ k : Fin 2, if k.1 + 1 ≤ 5 then
          ∑ l : Fin 5, sspI2DRK4s5.weights k l * sspI2DRK4s5.nodes l ^ (5 - (k.1 + 1)) /
            ((5 - (k.1 + 1)).factorial : ℝ)
        else 0) - 1 / ((5 : ℕ).factorial : ℝ)| := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_five, Fin.isValue, sspI2DRK4s5]
  norm_num [Nat.factorial]

/-- Quantitative 15-digit stage-abscissa row-sum consistency `|∑_ν A^{(1)}_{l,ν} - c_l| ≤ 10⁻¹⁵`
across all five stages of `sspI2DRK4s5`. -/
theorem sspI2DRK4s5_abscissa_row_sum_residual_lt (l : Fin 5) :
    |(∑ ν : Fin 5, sspI2DRK4s5.matrix 0 l ν) - sspI2DRK4s5.nodes l| ≤ (10 : ℝ)⁻¹ ^ 15 := by
  fin_cases l <;> simp only [Fin.sum_univ_five, Fin.isValue, sspI2DRK4s5] <;> norm_num

end Papers.arxiv_2302_02882
