module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Borrill, "Lamport's Arrow of Time: The
   Category Mistake in Logical Clocks", arXiv:2602.21730, https://arxiv.org/abs/2602.21730.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2602_21730.FITO
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relativity, Indefinite Causal Order, Bell's Conditional, and Local-to-Global Obstructions

This module formalizes the physical and structural claims in §7 (`sec:relativity`,
`main.tex:434-459`), §8 (`sec:ico`, Eq. (3) `eq:switch`, `main.tex:463-494`), §9 (`sec:bell`,
`main.tex:498-517`), and §10 (`sec:category_theory`, `main.tex:521-542`) of Paul Borrill,
*"Lamport's Arrow of Time: The Category Mistake in Logical Clocks"* (`arXiv:2602.21730`).

## Main definitions

* `Papers.arxiv_2602_21730.minkowskiIntervalSq`,
  `Papers.arxiv_2602_21730.MinkowskiCausalFuture`,
  `Papers.arxiv_2602_21730.MinkowskiSpacelike`,
  `Papers.arxiv_2602_21730.lorentzBoost`,
  `Papers.arxiv_2602_21730.minkowskiFrameModel`, and
  `Papers.arxiv_2602_21730.ctcCausalModel`: relativistic causal geometry and closed timelike
  curves (§7).
* `Papers.arxiv_2602_21730.quantumSwitchOp`,
  `Papers.arxiv_2602_21730.quantumSwitchState`,
  `Papers.arxiv_2602_21730.plusControl`, `Papers.arxiv_2602_21730.minusControl`, and
  `Papers.arxiv_2602_21730.hadamard`: controlled quantum switch operator and output state
  (`eq:switch`, §8).
* `Papers.arxiv_2602_21730.fitoLhvChshWinProb` and
  `Papers.arxiv_2602_21730.retrocausalLhvChshWinProb`: measurement-independent (FITO) vs.
  retrocausal local hidden-variable winning probabilities in CHSH (§9).
* `Papers.arxiv_2602_21730.LocalCausalCover` and
  `Papers.arxiv_2602_21730.HasGlobalCausalExtension`: local-to-global causal consistency (§10).

## Main results

* `Papers.arxiv_2602_21730.lorentzBoost_preserves_intervalSq` and
  `Papers.arxiv_2602_21730.lorentzBoost_preserves_causalFuture`: Lorentz invariance of the
  Minkowski interval and future lightcone (§7).
* `Papers.arxiv_2602_21730.spacelike_frame_dependent_order`,
  `Papers.arxiv_2602_21730.minkowskiFrameModel_not_satisfiesFITO`, and
  `Papers.arxiv_2602_21730.fito_clause3_independent`: spacelike-separated events have
  frame-dependent temporal ordering, violating FITO Clause (3) independently of Clauses (1)--(2).
* `Papers.arxiv_2602_21730.ctcCausalModel_not_satisfiesFITO`: closed timelike curves violate
  FITO Clauses (1) and (2) (§7).
* `Papers.arxiv_2602_21730.quantumSwitchOp_mem_unitaryGroup`,
  `Papers.arxiv_2602_21730.quantumSwitchOp_ne_definiteOrder`,
  `Papers.arxiv_2602_21730.quantumSwitchState_not_product`,
  `Papers.arxiv_2602_21730.quantumSwitch_pauliXZ_flips_control`, and
  `Papers.arxiv_2602_21730.quantumSwitch_pauliX_hadamard_entangled`: unitarity, impossibility
  of realizing the quantum switch by any definite timestamp order when `A * B ≠ B * A`, and
  entangled/orthogonal witnesses (§8, `eq:switch`).
* `Papers.arxiv_2602_21730.chsh_classical_value`,
  `Papers.arxiv_2602_21730.chsh_quantum_epr_value`,
  `Papers.arxiv_2602_21730.fito_lhv_chsh_le`,
  `Papers.arxiv_2602_21730.chsh_quantum_violates_classical`, and
  `Papers.arxiv_2602_21730.retrocausal_local_chsh_eq_one`: Bell/CHSH bound under Locality +
  Realism + FITO, quantum violation via `CslibFrontier`, and restoration of locality upon dropping
  FITO / measurement independence (§9).
* `Papers.arxiv_2602_21730.exists_locallyConsistent_no_globalOrder`: locally consistent causal
  orders on overlapping contexts need not extend to a global strict partial order (§10).
-/

public section

namespace Papers.arxiv_2602_21730

open Matrix
open scoped Kronecker
open Cslib.Quantum
open Cslib.PCP
open Cslib.PCP.TwoProverGame

universe u v

/-! ### §7 Special relativity: Minkowski spacetime, Lorentz boosts, and frame dependence -/

/-- Squared Minkowski interval `(Δt)² - (Δx)²` between two `(1+1)`-dimensional spacetime events
`(t, x) : ℝ × ℝ` (`main.tex:443-445`). -/
def minkowskiIntervalSq (e₁ e₂ : ℝ × ℝ) : ℝ :=
  (e₂.1 - e₁.1) ^ 2 - (e₂.2 - e₁.2) ^ 2

/-- Strict future lightcone precedence in `(1+1)`-dimensional Minkowski spacetime: `e₂` lies in
the causal future of `e₁` iff `e₁.1 < e₂.1` and `|e₂.2 - e₁.2| ≤ e₂.1 - e₁.1`. -/
def MinkowskiCausalFuture (e₁ e₂ : ℝ × ℝ) : Prop :=
  e₁.1 < e₂.1 ∧ |e₂.2 - e₁.2| ≤ e₂.1 - e₁.1

/-- Spacelike separation in `(1+1)`-dimensional Minkowski spacetime: `|Δt| < |Δx|`
(`main.tex:438, 444`). -/
def MinkowskiSpacelike (e₁ e₂ : ℝ × ℝ) : Prop :=
  |e₂.1 - e₁.1| < |e₂.2 - e₁.2|

/-- Relativistic Lorentz factor `γ(v) = (√(1 - v²))⁻¹` for boost velocity `v : ℝ` (`c = 1`). -/
noncomputable def lorentzGamma (v : ℝ) : ℝ :=
  (Real.sqrt (1 - v ^ 2))⁻¹

/-- Standard `(1+1)`-dimensional Lorentz boost with velocity `v` (`|v| < 1`). -/
noncomputable def lorentzBoost (v : ℝ) (e : ℝ × ℝ) : ℝ × ℝ :=
  (lorentzGamma v * (e.1 - v * e.2), lorentzGamma v * (e.2 - v * e.1))

/-- For `|v| < 1`, the Lorentz factor `γ(v)` is strictly positive. -/
theorem lorentzGamma_pos {v : ℝ} (hv : |v| < 1) : 0 < lorentzGamma v := by
  have hvb : -1 < v ∧ v < 1 := abs_lt.mp hv
  have hv2 : v ^ 2 < 1 := by nlinarith
  rw [lorentzGamma]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))

/-- For `|v| < 1`, `γ(v)² (1 - v²) = 1`. -/
theorem lorentzGamma_sq_mul {v : ℝ} (hv : |v| < 1) :
    lorentzGamma v ^ 2 * (1 - v ^ 2) = 1 := by
  have hvb : -1 < v ∧ v < 1 := abs_lt.mp hv
  have hv2 : v ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - v ^ 2 := by linarith
  rw [lorentzGamma, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Lorentz boosts with `|v| < 1` preserve the Minkowski interval squared `(Δt)² - (Δx)²`. -/
theorem lorentzBoost_preserves_intervalSq {v : ℝ} (hv : |v| < 1) (e₁ e₂ : ℝ × ℝ) :
    minkowskiIntervalSq (lorentzBoost v e₁) (lorentzBoost v e₂) =
      minkowskiIntervalSq e₁ e₂ := by
  have hsq : lorentzGamma v ^ 2 * (1 - v ^ 2) = 1 := lorentzGamma_sq_mul hv
  simp only [minkowskiIntervalSq, lorentzBoost]
  calc (lorentzGamma v * (e₂.1 - v * e₂.2) - lorentzGamma v * (e₁.1 - v * e₁.2)) ^ 2 -
        (lorentzGamma v * (e₂.2 - v * e₂.1) - lorentzGamma v * (e₁.2 - v * e₁.1)) ^ 2
      = (lorentzGamma v ^ 2 * (1 - v ^ 2)) * ((e₂.1 - e₁.1) ^ 2 - (e₂.2 - e₁.2) ^ 2) := by ring
    _ = (e₂.1 - e₁.1) ^ 2 - (e₂.2 - e₁.2) ^ 2 := by rw [hsq, one_mul]

/-- Lorentz boosts with `|v| < 1` preserve future lightcone precedence (`main.tex:443`). -/
theorem lorentzBoost_preserves_causalFuture {v : ℝ} (hv : |v| < 1) {e₁ e₂ : ℝ × ℝ}
    (h : MinkowskiCausalFuture e₁ e₂) :
    MinkowskiCausalFuture (lorentzBoost v e₁) (lorentzBoost v e₂) := by
  have hg : 0 < lorentzGamma v := lorentzGamma_pos hv
  have hdt : 0 < e₂.1 - e₁.1 := sub_pos.mpr h.1
  have hdx : |e₂.2 - e₁.2| ≤ e₂.1 - e₁.1 := h.2
  have hv_dx : |v * (e₂.2 - e₁.2)| < e₂.1 - e₁.1 := by
    rw [abs_mul]
    calc |v| * |e₂.2 - e₁.2| ≤ |v| * (e₂.1 - e₁.1) :=
          mul_le_mul_of_nonneg_left hdx (abs_nonneg v)
      _ < 1 * (e₂.1 - e₁.1) := mul_lt_mul_of_pos_right hv hdt
      _ = e₂.1 - e₁.1 := one_mul _
  have hdt'_pos : 0 < lorentzGamma v * ((e₂.1 - e₁.1) - v * (e₂.2 - e₁.2)) := by
    have hlt : v * (e₂.2 - e₁.2) < e₂.1 - e₁.1 := (le_abs_self _).trans_lt hv_dx
    exact mul_pos hg (sub_pos.mpr hlt)
  have hdt'_eq : (lorentzBoost v e₂).1 - (lorentzBoost v e₁).1 =
      lorentzGamma v * ((e₂.1 - e₁.1) - v * (e₂.2 - e₁.2)) := by
    simp only [lorentzBoost]; ring
  refine ⟨by linarith, ?_⟩
  have hinv := lorentzBoost_preserves_intervalSq hv e₁ e₂
  have hnonneg : 0 ≤ minkowskiIntervalSq e₁ e₂ := by
    rw [minkowskiIntervalSq]
    have hsq : |e₂.2 - e₁.2| ^ 2 ≤ (e₂.1 - e₁.1) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hdx 2
    rw [sq_abs] at hsq
    linarith
  have hsq' : ((lorentzBoost v e₂).2 - (lorentzBoost v e₁).2) ^ 2 ≤
      ((lorentzBoost v e₂).1 - (lorentzBoost v e₁).1) ^ 2 := by
    rw [minkowskiIntervalSq] at hinv
    linarith
  have hdt'_nonneg : 0 ≤ (lorentzBoost v e₂).1 - (lorentzBoost v e₁).1 := by linarith
  nlinarith [sq_abs ((lorentzBoost v e₂).2 - (lorentzBoost v e₁).2),
    abs_nonneg ((lorentzBoost v e₂).2 - (lorentzBoost v e₁).2)]

/-- Spacelike separation is characterized by a strictly negative squared Minkowski interval. -/
theorem minkowskiSpacelike_iff_intervalSq_neg (e₁ e₂ : ℝ × ℝ) :
    MinkowskiSpacelike e₁ e₂ ↔ minkowskiIntervalSq e₁ e₂ < 0 := by
  rw [MinkowskiSpacelike, minkowskiIntervalSq, sub_lt_zero, ← sq_abs (e₂.1 - e₁.1),
    ← sq_abs (e₂.2 - e₁.2)]
  exact ⟨fun h ↦ pow_lt_pow_left₀ h (abs_nonneg _) (by norm_num),
    fun h ↦ by nlinarith [abs_nonneg (e₂.1 - e₁.1), abs_nonneg (e₂.2 - e₁.2)]⟩

/-- Lorentz boosts with `|v| < 1` preserve spacelike separation. -/
theorem lorentzBoost_preserves_spacelike {v : ℝ} (hv : |v| < 1) {e₁ e₂ : ℝ × ℝ}
    (h : MinkowskiSpacelike e₁ e₂) :
    MinkowskiSpacelike (lorentzBoost v e₁) (lorentzBoost v e₂) := by
  rw [minkowskiSpacelike_iff_intervalSq_neg, lorentzBoost_preserves_intervalSq hv,
    ← minkowskiSpacelike_iff_intervalSq_neg]
  exact h

/-- **Frame-dependence of spacelike-separated events (§2, §7, `main.tex:261, 438, 444`)**:
for any two spacelike-separated events `e₁`, `e₂`, there exist inertial observers with velocities
`v₁, v₂, v₀ ∈ (-1, 1)` who respectively observe `t'(e₁) < t'(e₂)`, `t'(e₂) < t'(e₁)`, and
`t'(e₁) = t'(e₂)`. -/
theorem spacelike_frame_dependent_order {e₁ e₂ : ℝ × ℝ} (h : MinkowskiSpacelike e₁ e₂) :
    (∃ v₁ : ℝ, |v₁| < 1 ∧ (lorentzBoost v₁ e₁).1 < (lorentzBoost v₁ e₂).1) ∧
    (∃ v₂ : ℝ, |v₂| < 1 ∧ (lorentzBoost v₂ e₂).1 < (lorentzBoost v₂ e₁).1) ∧
    (∃ v₀ : ℝ, |v₀| < 1 ∧ (lorentzBoost v₀ e₁).1 = (lorentzBoost v₀ e₂).1) := by
  set dt := e₂.1 - e₁.1
  set dx := e₂.2 - e₁.2
  have hdx_pos : 0 < |dx| := lt_of_le_of_lt (abs_nonneg dt) h
  have hdx_ne : dx ≠ 0 := abs_pos.mp hdx_pos
  set v₀ := dt / dx
  have hv₀ : |v₀| < 1 := by
    rw [abs_div, div_lt_one hdx_pos]
    exact h
  have hv₀_bounds : -1 < v₀ ∧ v₀ < 1 := abs_lt.mp hv₀
  set vlo := (v₀ - 1) / 2
  set vhi := (v₀ + 1) / 2
  have hvlo : |vlo| < 1 := abs_lt.mpr ⟨by simp only [vlo]; linarith, by simp only [vlo]; linarith⟩
  have hvhi : |vhi| < 1 := abs_lt.mpr ⟨by simp only [vhi]; linarith, by simp only [vhi]; linarith⟩
  have hdiff : ∀ v : ℝ, (lorentzBoost v e₂).1 - (lorentzBoost v e₁).1 =
      lorentzGamma v * (dt - v * dx) := by
    intro v
    simp only [lorentzBoost, dt, dx]
    ring
  have hv₀_zero : dt - v₀ * dx = 0 := by
    simp only [v₀]
    field_simp [hdx_ne]
    ring
  have hvlo_eq : dt - vlo * dx = ((1 + v₀) / 2) * dx := by
    have : dt = v₀ * dx := by linarith [hv₀_zero]
    rw [this]
    simp only [vlo]
    ring
  have hvhi_eq : dt - vhi * dx = -(((1 - v₀) / 2) * dx) := by
    have : dt = v₀ * dx := by linarith [hv₀_zero]
    rw [this]
    simp only [vhi]
    ring
  have h1p : 0 < (1 + v₀) / 2 := by linarith
  have h1m : 0 < (1 - v₀) / 2 := by linarith
  have hsim : ∃ v : ℝ, |v| < 1 ∧ (lorentzBoost v e₁).1 = (lorentzBoost v e₂).1 := by
    refine ⟨v₀, hv₀, ?_⟩
    have h0 := hdiff v₀
    rw [hv₀_zero, mul_zero] at h0
    linarith
  rcases lt_or_gt_of_ne hdx_ne with hdx_neg | hdx_gt
  · refine ⟨⟨vhi, hvhi, ?_⟩, ⟨vlo, hvlo, ?_⟩, hsim⟩
    · have hpos : 0 < (lorentzBoost vhi e₂).1 - (lorentzBoost vhi e₁).1 := by
        rw [hdiff vhi, hvhi_eq]
        exact mul_pos (lorentzGamma_pos hvhi) (by nlinarith)
      linarith
    · have hneg : (lorentzBoost vlo e₂).1 - (lorentzBoost vlo e₁).1 < 0 := by
        rw [hdiff vlo, hvlo_eq]
        exact mul_neg_of_pos_of_neg (lorentzGamma_pos hvlo) (by nlinarith)
      linarith
  · refine ⟨⟨vlo, hvlo, ?_⟩, ⟨vhi, hvhi, ?_⟩, hsim⟩
    · have hpos : 0 < (lorentzBoost vlo e₂).1 - (lorentzBoost vlo e₁).1 := by
        rw [hdiff vlo, hvlo_eq]
        exact mul_pos (lorentzGamma_pos hvlo) (mul_pos h1p hdx_gt)
      linarith
    · have hneg : (lorentzBoost vhi e₂).1 - (lorentzBoost vhi e₁).1 < 0 := by
        rw [hdiff vhi, hvhi_eq]
        exact mul_neg_of_pos_of_neg (lorentzGamma_pos hvhi) (by nlinarith)
      linarith

/-- The observer-indexed inertial-frame temporal ordering model on `(1+1)`-dimensional Minkowski
spacetime: observers are inertial frames `v ∈ (-1, 1)` and `precedes v e₁ e₂` holds iff
`(lorentzBoost v e₁).1 < (lorentzBoost v e₂).1`. -/
noncomputable def minkowskiFrameModel : CausalModel.{0, 0} where
  Event := ℝ × ℝ
  Observer := {v : ℝ // |v| < 1}
  causalEdges := fun v ↦ {p | (lorentzBoost v.1 p.1).1 < (lorentzBoost v.1 p.2).1}

/-- Every inertial observer in `minkowskiFrameModel` sees an acyclic, asymmetric time order. -/
theorem minkowskiFrameModel_asymmetricCausation :
    AsymmetricCausation minkowskiFrameModel := by
  rw [asymmetricCausation_iff_acyclic]
  intro v e hcyc
  have hC : ∀ a b : ℝ × ℝ, minkowskiFrameModel.precedes v a b →
      (lorentzBoost v.1 a).1 < (lorentzBoost v.1 b).1 :=
    fun a b h ↦ (CausalModel.precedes_iff _ _ _ _).mp h
  exact lt_irrefl (lorentzBoost v.1 e).1 (strictMono_transGen_of_clock hC hcyc)

/-- **Special relativity violates FITO Clause (3) (§2, §7, `main.tex:261, 438-445`)**:
inertial observers disagree on the temporal ordering of spacelike-separated events `(0, 0)` and
`(0, 1)`, so `minkowskiFrameModel` violates `GlobalCausalReference` and `SatisfiesFITO`. -/
theorem minkowskiFrameModel_not_satisfiesFITO :
    ¬ GlobalCausalReference minkowskiFrameModel ∧ ¬ SatisfiesFITO minkowskiFrameModel := by
  have hsp : MinkowskiSpacelike (0, 0) (0, 1) := by
    simp only [MinkowskiSpacelike]
    norm_num
  obtain ⟨⟨v₁, hv₁, hlt₁⟩, ⟨v₂, hv₂, hlt₂⟩, _⟩ := spacelike_frame_dependent_order hsp
  have hnot_glob : ¬ GlobalCausalReference minkowskiFrameModel := by
    intro hglob
    have hp₁ : minkowskiFrameModel.precedes ⟨v₁, hv₁⟩ (0, 0) (0, 1) :=
      (CausalModel.precedes_iff _ _ _ _).mpr hlt₁
    have h12 : minkowskiFrameModel.precedes ⟨v₂, hv₂⟩ (0, 0) (0, 1) :=
      ((globalCausalReference_iff _).mp hglob ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ (0, 0) (0, 1)).mp hp₁
    exact lt_asymm hlt₂ ((CausalModel.precedes_iff _ _ _ _).mp h12)
  exact ⟨hnot_glob, fun h ↦ hnot_glob h.globalCausalReference⟩

/-- **Independence of FITO Clause (3) from Clauses (1) and (2)**: restricting inertial-frame
ordering to the two spacelike-separated events `(0, 0)` and `(0, 1)` yields a finite `CausalModel`
satisfying both `TemporalMonotonicity` and `AsymmetricCausation`, yet violating
`GlobalCausalReference` (and hence `SatisfiesFITO`). -/
theorem fito_clause3_independent :
    ∃ M : CausalModel.{0, 0},
      TemporalMonotonicity M ∧ AsymmetricCausation M ∧
      ¬ GlobalCausalReference M ∧ ¬ SatisfiesFITO M := by
  let embed : Bool → ℝ × ℝ := fun b ↦ if b then (0, 1) else (0, 0)
  let M : CausalModel.{0, 0} :=
    { Event := Bool
      Observer := {v : ℝ // |v| < 1}
      causalEdges := fun v ↦
        {p | (lorentzBoost v.1 (embed p.1)).1 < (lorentzBoost v.1 (embed p.2)).1} }
  have hasym : AsymmetricCausation M := by
    rw [asymmetricCausation_iff_acyclic]
    intro v e hcyc
    have hC : ∀ a b : Bool, M.precedes v a b →
        (lorentzBoost v.1 (embed a)).1 < (lorentzBoost v.1 (embed b)).1 :=
      fun a b h ↦ (CausalModel.precedes_iff _ _ _ _).mp h
    exact lt_irrefl (lorentzBoost v.1 (embed e)).1 (strictMono_transGen_of_clock hC hcyc)
  have htm : TemporalMonotonicity M :=
    asymmetricCausation_imp_temporalMonotonicity_of_finite M hasym
  have hsp : MinkowskiSpacelike (embed false) (embed true) := by
    simp only [MinkowskiSpacelike, embed]
    norm_num
  obtain ⟨⟨v₁, hv₁, hlt₁⟩, ⟨v₂, hv₂, hlt₂⟩, _⟩ := spacelike_frame_dependent_order hsp
  have hnot_glob : ¬ GlobalCausalReference M := by
    intro hglob
    have hp₁ : M.precedes ⟨v₁, hv₁⟩ false true :=
      (CausalModel.precedes_iff _ _ _ _).mpr hlt₁
    have h12 : M.precedes ⟨v₂, hv₂⟩ false true :=
      ((globalCausalReference_iff _).mp hglob ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ false true).mp hp₁
    exact lt_asymm hlt₂ ((CausalModel.precedes_iff _ _ _ _).mp h12)
  exact ⟨M, htm, hasym, hnot_glob, fun h ↦ hnot_glob h.globalCausalReference⟩

/-! ### §7 General relativity: closed timelike curves violate FITO Clauses (1) and (2) -/

/-- A cyclic causal spacetime (closed timelike curve of length `n + 2`, `main.tex:453-455`) on
`Fin (n + 2)` where each event causally precedes its cyclic successor `(i + 1) mod (n + 2)`. -/
@[expose] def ctcCausalModel (n : ℕ) : CausalModel.{0, 0} where
  Event := Fin (n + 2)
  Observer := Unit
  causalEdges := fun _ ↦ {p | p.2.val = (p.1.val + 1) % (n + 2)}

/-- Every `ctcCausalModel n` contains a directed causal cycle from event `0` back to `0`. -/
theorem ctcCausalModel_has_cycle (n : ℕ) :
    Relation.TransGen ((ctcCausalModel n).precedes ()) (0 : Fin (n + 2)) (0 : Fin (n + 2)) := by
  have hpath : ∀ k : ℕ, 1 ≤ k →
      Relation.TransGen ((ctcCausalModel n).precedes ()) (0 : Fin (n + 2))
        ⟨k % (n + 2), Nat.mod_lt k (by omega)⟩ := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · refine Relation.TransGen.single ((CausalModel.precedes_iff _ _ _ _).mpr ?_)
        change 1 % (n + 2) = (0 + 1) % (n + 2)
        rfl
      · refine Relation.TransGen.tail (ih hm_pos) ((CausalModel.precedes_iff _ _ _ _).mpr ?_)
        change (m + 1) % (n + 2) = (m % (n + 2) + 1) % (n + 2)
        exact (Nat.mod_add_mod m (n + 2) 1).symm
  have hcyc := hpath (n + 2) (by omega)
  have hzero : (⟨(n + 2) % (n + 2), Nat.mod_lt (n + 2) (by omega)⟩ : Fin (n + 2)) = 0 := by
    apply Fin.ext
    exact Nat.mod_self (n + 2)
  rwa [hzero] at hcyc

/-- **Closed timelike curves violate FITO (§7, `main.tex:453-455`)**: `ctcCausalModel n`
satisfies `GlobalCausalReference` yet violates both `AsymmetricCausation` (Clause 2) and
`TemporalMonotonicity` (Clause 1), and therefore violates `SatisfiesFITO`. -/
theorem ctcCausalModel_not_satisfiesFITO (n : ℕ) :
    GlobalCausalReference (ctcCausalModel n) ∧
    ¬ AsymmetricCausation (ctcCausalModel n) ∧
    ¬ TemporalMonotonicity (ctcCausalModel n) ∧
    ¬ SatisfiesFITO (ctcCausalModel n) := by
  have hcyc := ctcCausalModel_has_cycle n
  refine ⟨(globalCausalReference_iff _).mpr fun _ _ _ _ ↦ Iff.rfl,
    not_asymmetricCausation_of_cycle hcyc,
    not_temporalMonotonicity_of_cycle hcyc,
    not_satisfiesFITO_of_cycle hcyc⟩

/-! ### §8 Indefinite causal order: the quantum switch (`eq:switch`, `main.tex:471-478`) -/

/-- Superposed control qubit state `|+⟩ = (1/√2)(|0⟩ + |1⟩)` (`main.tex:475`). -/
noncomputable def plusControl : Bool → ℂ :=
  fun _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- Orthogonal control qubit state `|-⟩ = (1/√2)(|0⟩ - |1⟩)`. -/
noncomputable def minusControl : Bool → ℂ :=
  fun c ↦ if c then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- `|+⟩` and `|-⟩` are orthogonal on the control qubit. -/
theorem star_plusControl_dotProduct_minusControl :
    star plusControl ⬝ᵥ minusControl = 0 := by
  simp only [dotProduct, Fintype.sum_bool, Pi.star_apply, plusControl, minusControl,
    ↓reduceIte, Bool.false_eq_true]
  ring

/-- The controlled quantum switch operator `|0⟩⟨0| ⊗ (A ∘ B) + |1⟩⟨1| ⊗ (B ∘ A)` on
`Bool × ι` (`main.tex:471-476`). -/
def quantumSwitchOp {ι : Type u} [Fintype ι] (A B : Matrix ι ι ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun (c₁, i) (c₂, j) ↦
    if c₁ = c₂ then (if c₁ then (B * A) i j else (A * B) i j) else 0

/-- **Equation (3) (`eq:switch`, `main.tex:473-476`)**: output state
`(1/√2)(|0⟩ ⊗ (A ∘ B) ψ + |1⟩ ⊗ (B ∘ A) ψ)` of the quantum switch acting on `|+⟩ ⊗ ψ`. -/
noncomputable def quantumSwitchState {ι : Type u} [Fintype ι]
    (A B : Matrix ι ι ℂ) (ψ : ι → ℂ) : Bool × ι → ℂ :=
  fun (c, i) ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if c then ((B * A) *ᵥ ψ) i else ((A * B) *ᵥ ψ) i)

/-- Applying `quantumSwitchOp A B` to the product state `|+⟩ ⊗ ψ` produces the Equation (3)
superposition `quantumSwitchState A B ψ`. -/
theorem quantumSwitchOp_mulVec_plus {ι : Type u} [Fintype ι]
    (A B : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    (quantumSwitchOp A B) *ᵥ (fun p : Bool × ι ↦ plusControl p.1 * ψ p.2) =
      quantumSwitchState A B ψ := by
  funext ⟨c, i⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, quantumSwitchOp, Matrix.of_apply,
    quantumSwitchState, plusControl]
  cases c
  · simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- The quantum switch of two unitary operators `A, B ∈ U(ι)` is itself unitary on `Bool × ι`. -/
theorem quantumSwitchOp_mem_unitaryGroup {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A ∈ Matrix.unitaryGroup ι ℂ) (hB : B ∈ Matrix.unitaryGroup ι ℂ) :
    quantumSwitchOp A B ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  have hAB : A * B ∈ Matrix.unitaryGroup ι ℂ := Submonoid.mul_mem _ hA hB
  have hBA : B * A ∈ Matrix.unitaryGroup ι ℂ := Submonoid.mul_mem _ hB hA
  have hAB_mul : (A * B) * star (A * B) = 1 := (Matrix.mem_unitaryGroup_iff.mp hAB)
  have hBA_mul : (B * A) * star (B * A) = 1 := (Matrix.mem_unitaryGroup_iff.mp hBA)
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨c₁, i⟩ ⟨c₂, j⟩
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fintype.sum_prod_type,
    quantumSwitchOp, Matrix.of_apply]
  cases c₁ <;> cases c₂
  · simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, star_zero, mul_zero,
      Finset.sum_const_zero, zero_add, Prod.mk.injEq, true_and]
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using
      congrFun (congrFun hAB_mul i) j
  · simp
  · simp
  · simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, star_zero, mul_zero,
      Finset.sum_const_zero, add_zero, Prod.mk.injEq, true_and]
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using
      congrFun (congrFun hBA_mul i) j

/-- **No definite causal order realizes the quantum switch (§8, `main.tex:477-478`)**: whenever
`A` and `B` do not commute (`A * B ≠ B * A`), `quantumSwitchOp A B` does not equal `1 ⊗ₖ U` for
any target operator `U` (in particular, neither definite order `1 ⊗ₖ (A * B)` nor `1 ⊗ₖ (B * A)`
matches the quantum switch). -/
theorem quantumSwitchOp_ne_definiteOrder {ι : Type u} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hnc : A * B ≠ B * A) (U : Matrix ι ι ℂ) :
    quantumSwitchOp A B ≠ (1 : Matrix Bool Bool ℂ) ⊗ₖ U := by
  intro heq
  apply hnc
  ext i j
  have h0 := congrFun (congrFun heq (false, i)) (false, j)
  have h1 := congrFun (congrFun heq (true, i)) (true, j)
  simp only [quantumSwitchOp, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ↓reduceIte, one_mul] at h0 h1
  exact h0.trans h1.symm

/-- **Entanglement of the quantum switch state (`eq:switch`, `main.tex:473-478`)**: whenever
`(A * B) *ᵥ ψ` and `(B * A) *ᵥ ψ` are linearly independent over `ℂ`, `quantumSwitchState A B ψ`
cannot be factored as any product state `u ⊗ v` across control and target. -/
theorem quantumSwitchState_not_product {ι : Type u} [Fintype ι]
    {A B : Matrix ι ι ℂ} {ψ : ι → ℂ}
    (hli : LinearIndependent ℂ (fun c : Bool ↦ if c then (B * A) *ᵥ ψ else (A * B) *ᵥ ψ)) :
    ¬ ∃ (u : Bool → ℂ) (v : ι → ℂ),
      quantumSwitchState A B ψ = fun p ↦ u p.1 * v p.2 := by
  rintro ⟨u, v, huv⟩
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := by
    simp only [s, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h0 : ∀ i : ι, s * ((A * B) *ᵥ ψ) i = u false * v i := fun i ↦ by
    simpa only [quantumSwitchState, Bool.false_eq_true, ↓reduceIte] using
      congrFun huv (false, i)
  have h1 : ∀ i : ι, s * ((B * A) *ᵥ ψ) i = u true * v i := fun i ↦ by
    simpa only [quantumSwitchState, ↓reduceIte] using congrFun huv (true, i)
  have hcomb : (u true * s) • ((A * B) *ᵥ ψ) + (-(u false * s)) • ((B * A) *ᵥ ψ) = 0 := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h0i := h0 i
    have h1i := h1 i
    calc (u true * s) * ((A * B) *ᵥ ψ) i + -(u false * s) * ((B * A) *ᵥ ψ) i
        = u true * (s * ((A * B) *ᵥ ψ) i) - u false * (s * ((B * A) *ᵥ ψ) i) := by ring
      _ = u true * (u false * v i) - u false * (u true * v i) := by rw [h0i, h1i]
      _ = 0 := by ring
  let g : Bool → ℂ := fun c ↦ if c then -(u false * s) else u true * s
  have hsum : ∑ c : Bool, g c • (if c then (B * A) *ᵥ ψ else (A * B) *ᵥ ψ) = 0 := by
    simp only [Fintype.sum_bool, g, ↓reduceIte, Bool.false_eq_true]
    rw [add_comm]
    exact hcomb
  have hzero := Fintype.linearIndependent_iff.mp hli g hsum
  have huf : u false = 0 := by
    have ht := hzero true
    simp only [g, ↓reduceIte, neg_eq_zero, mul_eq_zero] at ht
    exact ht.resolve_right hs_ne
  have hAB_zero : (A * B) *ᵥ ψ = 0 := by
    funext i
    have hi := h0 i
    rw [huf, zero_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hs_ne
  have hne := hli.ne_zero false
  simp only [Bool.false_eq_true, ↓reduceIte] at hne
  exact hne hAB_zero

/-- **Pauli `X`/`Z` quantum switch witness**: using the anticommuting unitaries `pauliX`,
`pauliZ` from `CslibFrontier.Foundations.Quantum.Pauli`, `pauliX * pauliZ ≠ pauliZ * pauliX`,
`quantumSwitchOp pauliX pauliZ` is unitary and cannot be realized by any definite order, and the
control qubit flips deterministically from `|+⟩` to `|-⟩`. -/
theorem quantumSwitch_pauliXZ_flips_control (ψ : Bool → ℂ) :
    pauliX * pauliZ ≠ pauliZ * pauliX ∧
    quantumSwitchOp pauliX pauliZ ∈ Matrix.unitaryGroup (Bool × Bool) ℂ ∧
    (∀ U : Matrix Bool Bool ℂ,
      quantumSwitchOp pauliX pauliZ ≠ (1 : Matrix Bool Bool ℂ) ⊗ₖ U) ∧
    quantumSwitchState pauliX pauliZ ψ =
      fun p ↦ minusControl p.1 * ((pauliX * pauliZ) *ᵥ ψ) p.2 := by
  have hnc : pauliX * pauliZ ≠ pauliZ * pauliX := by
    intro heq
    have h00 := congrFun (congrFun heq false) true
    simp only [Matrix.mul_apply, Fintype.sum_bool, pauliX_apply, pauliZ_apply] at h00
    norm_num at h00
  refine ⟨hnc, quantumSwitchOp_mem_unitaryGroup pauliX_mem_unitaryGroup pauliZ_mem_unitaryGroup,
    quantumSwitchOp_ne_definiteOrder hnc, ?_⟩
  funext ⟨c, i⟩
  cases c
  · simp [quantumSwitchState, minusControl]
  · simp only [quantumSwitchState, minusControl, ↓reduceIte, pauliZ_mul_pauliX,
      Matrix.neg_mulVec, Pi.neg_apply]
    ring

/-- The single-qubit Hadamard gate `H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def hadamard : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b && c then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The Hadamard matrix is unitary. -/
theorem hadamard_mem_unitaryGroup : hadamard ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fintype.sum_bool,
      hadamard, Matrix.of_apply, Bool.false_and, Bool.true_and, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, Complex.star_def, map_neg, map_inv₀,
      Complex.conj_ofReal, Complex.ofReal_inv, mul_neg, neg_mul, neg_neg]
  · rw [hsq]; norm_num
  · ring
  · ring
  · rw [hsq]; norm_num

/-- **Entangled quantum switch witness**: for unitary `pauliX` and `hadamard` acting on `|0⟩`,
`quantumSwitchState pauliX hadamard |0⟩` is genuinely entangled (non-product) across the control
and target qubits. -/
theorem quantumSwitch_pauliX_hadamard_entangled :
    let ket0 : Bool → ℂ := fun b ↦ if b then 0 else 1
    ¬ ∃ (u : Bool → ℂ) (v : Bool → ℂ),
      quantumSwitchState pauliX hadamard ket0 = fun p ↦ u p.1 * v p.2 := by
  intro ket0
  apply quantumSwitchState_not_product
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hs_ne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 := by
    simp only [ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h0 := congrFun hg false
  have h1 := congrFun hg true
  simp only [Fintype.sum_bool, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    ↓reduceIte, Bool.false_eq_true, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    pauliX_apply, hadamard, Matrix.of_apply, ket0] at h0 h1
  norm_num at h0 h1
  have hsum : (g true + g false) * ((Real.sqrt 2 : ℂ)⁻¹) = 0 := by
    calc (g true + g false) * ((Real.sqrt 2 : ℂ)⁻¹)
        = g true * ((Real.sqrt 2 : ℂ)⁻¹) + g false * ((Real.sqrt 2 : ℂ)⁻¹) := by ring
      _ = 0 := h0
  have hdiff : (-g true + g false) * ((Real.sqrt 2 : ℂ)⁻¹) = 0 := by
    calc (-g true + g false) * ((Real.sqrt 2 : ℂ)⁻¹)
        = -(g true * ((Real.sqrt 2 : ℂ)⁻¹)) + g false * ((Real.sqrt 2 : ℂ)⁻¹) := by ring
      _ = 0 := h1
  have hsum0 : g true + g false = 0 := (mul_eq_zero.mp hsum).resolve_right hs_ne
  have hdiff0 : -g true + g false = 0 := (mul_eq_zero.mp hdiff).resolve_right hs_ne
  have h2f : (2 : ℂ) * g false = 0 := by
    calc (2 : ℂ) * g false = (g true + g false) + (-g true + g false) := by ring
      _ = 0 + 0 := by rw [hsum0, hdiff0]
      _ = 0 := by ring
  have hgf : g false = 0 := (mul_eq_zero.mp h2f).resolve_left (by norm_num)
  have hgt : g true = 0 := by
    calc g true = (g true + g false) - g false := by ring
      _ = 0 - 0 := by rw [hsum0, hgf]
      _ = 0 := by ring
  intro c
  cases c
  · exact hgf
  · exact hgt

/-! ### §9 Bell's theorem and the FITO conditional (`main.tex:498-517`) -/

/-- **Classical CHSH value (`main.tex:502-505`)**: 1:1 recall of
`Cslib.PCP.TwoProverGame.value_chsh` showing `chsh.value = 3 / 4`. -/
theorem chsh_classical_value : chsh.value = 3 / 4 :=
  value_chsh

/-- **Quantum EPR CHSH value (`main.tex:503`)**: 1:1 recall of
`Cslib.PCP.TwoProverGame.quantumWinProb_chsh_chshEPR`. -/
theorem chsh_quantum_epr_value : chsh.quantumWinProb chshEPR = Real.cos (Real.pi / 8) ^ 2 :=
  quantumWinProb_chsh_chshEPR

/-- **Bell / CHSH quantum violation (`main.tex:503-504`)**: 1:1 recall of
`Cslib.PCP.TwoProverGame.value_chsh_lt_quantumValue_chsh`. -/
theorem chsh_quantum_violates_classical : chsh.value < chsh.quantumValue :=
  value_chsh_lt_quantumValue_chsh

/-- Winning probability in the CHSH game for a local realistic hidden-variable model satisfying
FITO / measurement independence: the hidden-variable law `ρ : PMF Λ` is independent of the future
settings `(x, y)`, and Alice and Bob respond locally via `ha x r` and `hb y r`
(`main.tex:503-509`). -/
noncomputable def fitoLhvChshWinProb {Λ : Type u} (ρ : PMF Λ)
    (ha : Bool → Λ → Bool) (hb : Bool → Λ → Bool) : ℝ :=
  ((ρ.bind fun r ↦ chsh.questions.map fun q ↦ (q, ha q.1 r, hb q.2 r)).toOuterMeasure
    {z | chsh.accepts z.1.1 z.1.2 z.2.1 z.2.2}).toReal

/-- **Bell's theorem under Locality + Realism + FITO (§9, `main.tex:503-505`)**: every
measurement-independent (FITO) local realistic hidden-variable model satisfies the CHSH bound
`≤ 3 / 4` (`Cslib.PCP.TwoProverGame.winProb_shared_le_value` + `value_chsh`). -/
theorem fito_lhv_chsh_le {Λ : Type u} (ρ : PMF Λ)
    (ha : Bool → Λ → Bool) (hb : Bool → Λ → Bool) :
    fitoLhvChshWinProb ρ ha hb ≤ 3 / 4 := by
  rw [fitoLhvChshWinProb, ← value_chsh]
  exact chsh.winProb_shared_le_value ρ ha hb

/-- Every FITO local hidden-variable model achieves strictly lower CHSH winning probability than
the quantum EPR strategy `chshEPR`. -/
theorem fito_lhv_chsh_lt_quantum {Λ : Type u} (ρ : PMF Λ)
    (ha : Bool → Λ → Bool) (hb : Bool → Λ → Bool) :
    fitoLhvChshWinProb ρ ha hb < chsh.quantumWinProb chshEPR := by
  calc fitoLhvChshWinProb ρ ha hb ≤ chsh.value := by rw [value_chsh]; exact fito_lhv_chsh_le ρ ha hb
    _ < chsh.quantumValue := value_chsh_lt_quantumValue_chsh
    _ = chsh.quantumWinProb chshEPR := by rw [quantumValue_chsh, quantumWinProb_chsh_chshEPR]

/-- Winning probability in the CHSH game for a retrocausal (non-FITO) local realistic model:
Alice's and Bob's responses `ha x r` and `hb y r` remain strictly local (each depends only on its
own setting and `r`), while the hidden-variable distribution `ρ x y : PMF Λ` may depend on the
measurement settings `(x, y)` (`main.tex:508-512`). -/
noncomputable def retrocausalLhvChshWinProb {Λ : Type u} (ρ : Bool → Bool → PMF Λ)
    (ha : Bool → Λ → Bool) (hb : Bool → Λ → Bool) : ℝ :=
  ((chsh.questions.bind fun q ↦ (ρ q.1 q.2).map fun r ↦ (q, ha q.1 r, hb q.2 r)).toOuterMeasure
    {z | chsh.accepts z.1.1 z.1.2 z.2.1 z.2.2}).toReal

/-- **Dropping FITO restores locality (§9, `main.tex:508-512`)**: relaxing measurement
independence (`ρ x y = PMF.pure (x && y)`) while keeping strictly local deterministic responses
`ha _ r = r`, `hb _ _ = false` achieves CHSH winning probability `1 > 3 / 4` (violating the Bell
inequality without nonlocality). -/
theorem retrocausal_local_chsh_eq_one :
    ∃ (ρ : Bool → Bool → PMF Bool) (ha hb : Bool → Bool → Bool),
      retrocausalLhvChshWinProb ρ ha hb = 1 ∧ 3 / 4 < retrocausalLhvChshWinProb ρ ha hb := by
  let ρ : Bool → Bool → PMF Bool := fun x y ↦ PMF.pure (x && y)
  let ha : Bool → Bool → Bool := fun _ r ↦ r
  let hb : Bool → Bool → Bool := fun _ _ ↦ false
  have hone : retrocausalLhvChshWinProb ρ ha hb = 1 := by
    rw [retrocausalLhvChshWinProb, PMF.toOuterMeasure_bind_apply]
    have hterm : ∀ q : Bool × Bool,
        ((ρ q.1 q.2).map fun r ↦ (q, ha q.1 r, hb q.2 r)).toOuterMeasure
          {z | chsh.accepts z.1.1 z.1.2 z.2.1 z.2.2} = 1 := by
      intro q
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply]
      simp [ha, hb, chsh]
    simp only [hterm, mul_one, PMF.tsum_coe, ENNReal.toReal_one]
  exact ⟨ρ, ha, hb, hone, by linarith⟩

/-! ### §10 Sheaf-theoretic local-to-global causal obstruction (`main.tex:533-536`) -/

/-- A family of locally consistent strict causal orders indexed by measurement/observation contexts
`C` over an event space `E` (`main.tex:533-536`). -/
@[ext]
structure LocalCausalCover (E : Type u) (C : Type v) where
  /-- The set of events visible in context `c`. -/
  domain : C → Set E
  /-- The set of local causal precedence edges `(a, b)` within context `c`. -/
  localEdges : C → Set (E × E)
  /-- Every local context has a valid strict partial order. -/
  local_strictOrder : ∀ c : C, IsStrictOrder E (fun a b ↦ (a, b) ∈ localEdges c)
  /-- Every local causal relation holds only between events in the context's domain. -/
  local_support : ∀ c : C, ∀ a b : E, (a, b) ∈ localEdges c → a ∈ domain c ∧ b ∈ domain c

/-- Local causal precedence relation within context `c` of a `LocalCausalCover`. -/
def LocalCausalCover.localOrder {E : Type u} {C : Type v} (L : LocalCausalCover E C)
    (c : C) (a b : E) : Prop :=
  (a, b) ∈ L.localEdges c

/-- A `LocalCausalCover` admits a global causal extension iff there exists a single global strict
partial order `R` restricting to `L.localOrder c` on every context `L.domain c`. -/
def HasGlobalCausalExtension {E : Type u} {C : Type v} (L : LocalCausalCover E C) : Prop :=
  ∃ R : E → E → Prop, IsStrictOrder E R ∧
    ∀ c : C, ∀ a b : E, a ∈ L.domain c → b ∈ L.domain c → (R a b ↔ L.localOrder c a b)

/-- **Local-to-global causal obstruction (§10, `main.tex:533-536`)**: there exists a finite cover
of `Fin 3` by three pairwise contexts on which every local causal order is a strict partial order
and pairwise overlaps are trivially compatible, yet no global strict partial order (and hence no
global FITO DAG) agrees with all three local orders. -/
theorem exists_locallyConsistent_no_globalOrder :
    ∃ L : LocalCausalCover (Fin 3) (Fin 3),
      (∀ c₁ c₂ : Fin 3, ∀ a b : Fin 3,
        a ∈ L.domain c₁ ∩ L.domain c₂ → b ∈ L.domain c₁ ∩ L.domain c₂ →
        (L.localOrder c₁ a b ↔ L.localOrder c₂ a b)) ∧
      ¬ HasGlobalCausalExtension L := by
  let dom : Fin 3 → Set (Fin 3) := fun c ↦ {a | a = c ∨ a = c + 1}
  let loc : Fin 3 → Set (Fin 3 × Fin 3) := fun c ↦ {p | p.1 = c ∧ p.2 = c + 1}
  have hneq_succ : ∀ c : Fin 3, c ≠ c + 1 := by
    intro c h
    have h10 : (1 : Fin 3) = 0 := add_left_cancel (a := c) (by rw [add_zero]; exact h.symm)
    exact absurd h10 (by decide)
  have hstrict : ∀ c : Fin 3, IsStrictOrder (Fin 3) (fun a b ↦ (a, b) ∈ loc c) := by
    intro c
    exact
      { irrefl := fun a ha ↦ hneq_succ c (ha.1.symm.trans ha.2)
        trans := fun _ _ _ hab hbd ↦ absurd (hbd.1.symm.trans hab.2) (hneq_succ c) }
  let L : LocalCausalCover (Fin 3) (Fin 3) :=
    { domain := dom
      localEdges := loc
      local_strictOrder := hstrict
      local_support := fun c a b ⟨ha, hb⟩ ↦ ⟨Or.inl ha, Or.inr hb⟩ }
  refine ⟨L, ?_, ?_⟩
  · intro c₁ c₂ a b ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩
    by_cases hceq : c₁ = c₂
    · subst hceq; rfl
    · have hpair : ∀ x y : Fin 3, x ∈ dom c₁ → x ∈ dom c₂ → y ∈ dom c₁ → y ∈ dom c₂ → x = y := by
        intro x y hx₁ hx₂ hy₁ hy₂
        rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl
        · rfl
        · exfalso
          rcases hx₂ with h1 | h1
          · exact hceq h1
          · rcases hy₂ with h2 | h2
            · have h20 : (2 : Fin 3) = 0 := by
                have : c₂ + (1 + 1) = c₂ + 0 := by rw [← add_assoc, ← h1, h2, add_zero]
                exact add_left_cancel this
              exact absurd h20 (by decide)
            · exact hceq (add_right_cancel h2)
        · exfalso
          rcases hy₂ with h1 | h1
          · exact hceq h1
          · rcases hx₂ with h2 | h2
            · have h20 : (2 : Fin 3) = 0 := by
                have : c₂ + (1 + 1) = c₂ + 0 := by rw [← add_assoc, ← h1, h2, add_zero]
                exact add_left_cancel this
              exact absurd h20 (by decide)
            · exact hceq (add_right_cancel h2)
        · rfl
      have hab : a = b := hpair a b ha₁ ha₂ hb₁ hb₂
      subst hab
      exact ⟨fun h ↦ absurd h ((L.local_strictOrder c₁).irrefl a),
        fun h ↦ absurd h ((L.local_strictOrder c₂).irrefl a)⟩
  · rintro ⟨R, hR, hext⟩
    have h01 : R 0 1 := (hext 0 0 1 (Or.inl rfl) (Or.inr rfl)).mpr ⟨rfl, rfl⟩
    have h12 : R 1 2 := (hext 1 1 2 (Or.inl rfl) (Or.inr rfl)).mpr ⟨rfl, rfl⟩
    have h20 : R 2 0 := (hext 2 2 0 (Or.inl rfl) (Or.inr rfl)).mpr ⟨rfl, rfl⟩
    exact hR.irrefl 0 (hR.trans 0 1 0 h01 (hR.trans 1 2 0 h12 h20))

end Papers.arxiv_2602_21730
