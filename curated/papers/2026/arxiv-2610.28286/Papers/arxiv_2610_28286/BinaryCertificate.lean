module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Ilin, Peter Richtárik, "Local Work,
   Global Progress: A Convergence Theory of AI Agent Collaboration", arXiv:2610.28286 (v1),
   https://arxiv.org/abs/2610.28286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28286.Convergence
public import Papers.arxiv_2610_28286.HorizonCost
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Coordinate Calibration, Observable Uncertainty Radius, and Query Cost

This module formalizes Appendix `sec:certificate` of Ilin and Richtárik, *"Local Work, Global
Progress: A Convergence Theory of AI Agent Collaboration"* (`arXiv:2610.28286v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Binary coordinate residual model `BinaryCoordModel` (`dev:eq:coordinate-model`), dimension
  summaries `maxBlockDim` (`d_max`) and `totalBlockDim` (`d_tot`), and exact-correction
  representation `exactCorrection_eq_of_binaryCoordModel`.
- One-bit calibration probes `bitFlip`, signed bit displacement `bitDisp`, residual
  `bitProbeResidual`, and exact coefficient identification `bitProbe_exact` (`eq:bitprobe`),
  together with single-unknown proposal reuse `proposalUnknownResidual` and
  `singleUnknownProposal_exact`.
- Computable coordinate uncertainty radii `blockRadius` (`Γ_{b,k}`) and `totalRadius` (`Γ_k`,
  `eq:radius`), anchored binary learned correction `binaryLearnedCorrection`, and its uniform
  error bound `binaryLearnedCorrection_error_le`.
- Proposition 11 (`prop:radius`, `eq:radiuscontract`): conditional radius contraction
  `condExp_blockRadius_le` and `condExp_totalRadius_le` with rate `radiusRate` (`γ = p / d_max`),
  and deterministic and expected query bounds `calibration_queries_le_totalBlockDim` and
  `calibration_queries_bound`.
- Corollary 12 (`cor:observable`, `eq:observableconstants`): constants `obsBeta` (`β₀`),
  `obsOmega` (`ω₀`), `obsTau` (`τ₀`), joint potential `obsPotential` (`𝒲_k`), one-step and
  multi-epoch contraction `observable_joint_step` and `observable_joint_rate` (including
  verification reuse), acquisition-cost bound `expected_learn_cost_le` (`dev:eq:learncost`), and
  sufficient horizon `obsSuffEpochs`.
-/

public section

namespace Papers.arxiv_2610_28286

open MeasureTheory

/-! ### 1. Binary Coordinate Model (`dev:eq:coordinate-model`) -/

section BinaryCoordModel

/-- Real numerical value `0` or `1` of a binary coordinate `Bool`. -/
def bitVal (t : Bool) : ℝ := if t then 1 else 0

/-- Definitional expansion of `bitVal`. -/
theorem bitVal_def (t : Bool) : bitVal t = if t then 1 else 0 := by rfl

/-- Evaluating `bitVal` at `true` yields `1`. -/
@[simp] theorem bitVal_true : bitVal true = 1 := by rfl

/-- Evaluating `bitVal` at `false` yields `0`. -/
@[simp] theorem bitVal_false : bitVal false = 0 := by rfl

/-- `bitVal` is always nonnegative. -/
theorem bitVal_nonneg (t : Bool) : 0 ≤ bitVal t := by cases t <;> simp

/-- `bitVal` is always at most `1`. -/
theorem bitVal_le_one (t : Bool) : bitVal t ≤ 1 := by cases t <;> simp

/-- Flipping a bit maps `bitVal t` to `1 - bitVal t`. -/
theorem bitVal_not (t : Bool) : bitVal (!t) = 1 - bitVal t := by cases t <;> norm_num

/-- Any two binary coordinate values differ by at most `1` in absolute value. -/
theorem abs_bitVal_sub_le_one (a b : Bool) : |bitVal a - bitVal b| ≤ 1 := by
  cases a <;> cases b <;> norm_num

/-- Maximum block dimension `d_max := max_b d_b` (`eq:radius`). -/
def maxBlockDim {B : Type*} [Fintype B] [Nonempty B] (d : B → ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty d

/-- Definitional expansion of `maxBlockDim`. -/
theorem maxBlockDim_def {B : Type*} [Fintype B] [Nonempty B] (d : B → ℕ) :
    maxBlockDim d = Finset.univ.sup' Finset.univ_nonempty d := by rfl

/-- Every block dimension is bounded above by `maxBlockDim d`. -/
theorem le_maxBlockDim {B : Type*} [Fintype B] [Nonempty B] (d : B → ℕ) (b : B) :
    d b ≤ maxBlockDim d := Finset.le_sup' d (Finset.mem_univ b)

/-- `maxBlockDim d` is strictly positive whenever every block dimension is positive. -/
theorem maxBlockDim_pos {B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    (hd : ∀ b, 0 < d b) : 0 < maxBlockDim d :=
  (hd (Classical.arbitrary B)).trans_le (le_maxBlockDim d (Classical.arbitrary B))

/-- Any subset of `Fin (d b)` has cardinality at most `maxBlockDim d`. -/
theorem card_le_maxBlockDim {B : Type*} [Fintype B] [Nonempty B] (d : B → ℕ) (b : B)
    (U : Finset (Fin (d b))) : U.card ≤ maxBlockDim d :=
  (U.card_le_univ.trans_eq (Fintype.card_fin (d b))).trans (le_maxBlockDim d b)

/-- Total binary coordinate count `d_tot := ∑ b, d_b` (`prop:radius`). -/
def totalBlockDim {B : Type*} [Fintype B] (d : B → ℕ) : ℕ := ∑ b : B, d b

/-- Definitional expansion of `totalBlockDim`. -/
theorem totalBlockDim_def {B : Type*} [Fintype B] (d : B → ℕ) :
    totalBlockDim d = ∑ b : B, d b := by rfl

/-- Summing subset cardinalities over all blocks is at most `totalBlockDim d`. -/
theorem sum_card_le_totalBlockDim {B : Type*} [Fintype B] (d : B → ℕ)
    (U : ∀ b, Finset (Fin (d b))) : (∑ b : B, (U b).card) ≤ totalBlockDim d := by
  rw [totalBlockDim_def]
  exact Finset.sum_le_sum fun b _ ↦ (U b).card_le_univ.trans_eq (Fintype.card_fin (d b))

/-- Binary coordinate residual model (`dev:eq:coordinate-model`):
`F(x) = ∑ b L_b(x_b) + Ψ(x) + ∑ b ∑ j θ_{b,j} x_{b,j} + c₀`. -/
def BinaryCoordModel {B : Type*} [Fintype B] {d : B → ℕ}
    (F : (∀ b, Fin (d b) → Bool) → ℝ) (L : ∀ b, (Fin (d b) → Bool) → ℝ)
    (Ψ : (∀ b, Fin (d b) → Bool) → ℝ) (ϑ : ∀ b, Fin (d b) → ℝ) (c₀ : ℝ) : Prop :=
  ∀ x, F x =
    (∑ b : B, L b (x b)) + Ψ x + (∑ b : B, ∑ j : Fin (d b), ϑ b j * bitVal (x b j)) + c₀

/-- Characterization of `BinaryCoordModel`. -/
theorem binaryCoordModel_iff {B : Type*} [Fintype B] {d : B → ℕ}
    (F : (∀ b, Fin (d b) → Bool) → ℝ) (L : ∀ b, (Fin (d b) → Bool) → ℝ)
    (Ψ : (∀ b, Fin (d b) → Bool) → ℝ) (ϑ : ∀ b, Fin (d b) → ℝ) (c₀ : ℝ) :
    BinaryCoordModel F L Ψ ϑ c₀ ↔ ∀ x, F x = (∑ b : B, L b (x b)) + Ψ x +
      (∑ b : B, ∑ j : Fin (d b), ϑ b j * bitVal (x b j)) + c₀ := by rfl

/-- Under `BinaryCoordModel`, the exact correction cancels `L` and `c₀` and equals the
coupling difference plus the linear unknown-weight difference. -/
theorem exactCorrection_eq_of_binaryCoordModel {B : Type*} [Fintype B] {d : B → ℕ}
    {F : (∀ b, Fin (d b) → Bool) → ℝ} {L : ∀ b, (Fin (d b) → Bool) → ℝ}
    {Ψ : (∀ b, Fin (d b) → Bool) → ℝ} {ϑ : ∀ b, Fin (d b) → ℝ} {c₀ : ℝ}
    (hF : BinaryCoordModel F L Ψ ϑ c₀) (b : B) (u : Fin (d b) → Bool)
    (x : ∀ b, Fin (d b) → Bool) :
    exactCorrection F L b u x = Ψ (blockUpdate x b u) - Ψ x +
      ∑ j : Fin (d b), ϑ b j * (bitVal (u j) - bitVal (x b j)) := by
  rw [exactCorrection_def, condChange_def, (binaryCoordModel_iff _ _ _ _ _).mp hF,
    (binaryCoordModel_iff _ _ _ _ _).mp hF]
  have hLdiff : (∑ b' : B, L b' (blockUpdate x b u b')) - ∑ b' : B, L b' (x b') =
      L b u - L b (x b) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single b (fun b' _ hb' ↦ by rw [blockUpdate_of_ne x hb', sub_self])
      (fun hb ↦ (hb (Finset.mem_univ b)).elim)).trans (by rw [blockUpdate_self])
  have hθdiff :
      (∑ b' : B, ∑ j : Fin (d b'), ϑ b' j * bitVal (blockUpdate x b u b' j)) -
        ∑ b' : B, ∑ j : Fin (d b'), ϑ b' j * bitVal (x b' j) =
        ∑ j : Fin (d b), ϑ b j * (bitVal (u j) - bitVal (x b j)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single b (fun b' _ hb' ↦ ?_)
      (fun hb ↦ (hb (Finset.mem_univ b)).elim)).trans ?_
    · rw [sub_eq_zero]; exact Finset.sum_congr rfl fun j _ ↦ by rw [blockUpdate_of_ne x hb']
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [blockUpdate_self, mul_sub]
  linarith

end BinaryCoordModel

/-! ### 2. One-Bit Calibration Probes and Exact Identification (`eq:bitprobe`) -/

section BitProbes

/-- Flip coordinate `j` of block `b` in `x`, leaving all other coordinates unchanged. -/
noncomputable def bitFlip {B : Type*} {d : B → ℕ} (x : ∀ b, Fin (d b) → Bool) (b : B)
    (j : Fin (d b)) : ∀ b', Fin (d b') → Bool :=
  blockUpdate x b (fun j' ↦ if j' = j then !(x b j) else x b j')

/-- Definitional expansion of `bitFlip`. -/
theorem bitFlip_def {B : Type*} {d : B → ℕ} (x : ∀ b, Fin (d b) → Bool) (b : B)
    (j : Fin (d b)) :
    bitFlip x b j = blockUpdate x b (fun j' ↦ if j' = j then !(x b j) else x b j') := by rfl

/-- `bitFlip` agrees with `blockUpdate` on a one-bit block modification. -/
theorem bitFlip_eq_blockUpdate {B : Type*} {d : B → ℕ} (x : ∀ b, Fin (d b) → Bool) (b : B)
    (j : Fin (d b)) :
    bitFlip x b j = blockUpdate x b (fun j' ↦ if j' = j then !(x b j) else x b j') := by rfl

/-- Evaluating `bitFlip x b j` at `(b, j)` yields `!(x b j)`. -/
@[simp] theorem bitFlip_self_self {B : Type*} {d : B → ℕ} (x : ∀ b, Fin (d b) → Bool)
    (b : B) (j : Fin (d b)) : bitFlip x b j b j = !(x b j) := by
  rw [bitFlip_def, blockUpdate_self]; simp

/-- Evaluating `bitFlip x b j` at `(b, j')` for `j' ≠ j` leaves `x b j'` unchanged. -/
@[simp] theorem bitFlip_self_of_ne {B : Type*} {d : B → ℕ} (x : ∀ b, Fin (d b) → Bool)
    (b : B) {j j' : Fin (d b)} (hj : j' ≠ j) : bitFlip x b j b j' = x b j' := by
  rw [bitFlip_def, blockUpdate_self]; simp [hj]

/-- Evaluating `bitFlip x b j` at any block `b' ≠ b` leaves `x b' j'` unchanged. -/
@[simp] theorem bitFlip_of_ne {B : Type*} {d : B → ℕ} (x : ∀ b, Fin (d b) → Bool)
    {b b' : B} (hb : b' ≠ b) (j : Fin (d b)) (j' : Fin (d b')) :
    bitFlip x b j b' j' = x b' j' := by rw [bitFlip_def, blockUpdate_of_ne x hb]

/-- Signed bit displacement `s := (!t) - t ∈ {-1, 1}` of a single-bit flip. -/
def bitDisp (t : Bool) : ℝ := bitVal (!t) - bitVal t

/-- Definitional expansion of `bitDisp`. -/
theorem bitDisp_def (t : Bool) : bitDisp t = bitVal (!t) - bitVal t := by rfl

/-- Flipping `true` to `false` has displacement `-1`. -/
@[simp] theorem bitDisp_true : bitDisp true = -1 := by norm_num [bitDisp_def]

/-- Flipping `false` to `true` has displacement `1`. -/
@[simp] theorem bitDisp_false : bitDisp false = 1 := by norm_num [bitDisp_def]

/-- Every one-bit flip has signed displacement `1` or `-1`. -/
theorem bitDisp_eq_pm_one (t : Bool) : bitDisp t = 1 ∨ bitDisp t = -1 := by cases t <;> simp

/-- Every one-bit displacement is nonzero. -/
theorem bitDisp_ne_zero (t : Bool) : bitDisp t ≠ 0 := by cases t <;> norm_num

/-- Every one-bit displacement has absolute value `1`. -/
@[simp] theorem abs_bitDisp_eq_one (t : Bool) : |bitDisp t| = 1 := by cases t <;> norm_num

/-- Residual `y := F(z) - F(x) - [L_b(z_b) - L_b(x_b)] - [Ψ(z) - Ψ(x)]` of a one-bit probe
`z = bitFlip x b j` (`eq:bitprobe`). -/
noncomputable def bitProbeResidual {B : Type*} {d : B → ℕ}
    (F : (∀ b, Fin (d b) → Bool) → ℝ) (L : ∀ b, (Fin (d b) → Bool) → ℝ)
    (Ψ : (∀ b, Fin (d b) → Bool) → ℝ) (x : ∀ b, Fin (d b) → Bool)
    (b : B) (j : Fin (d b)) : ℝ :=
  let z := bitFlip x b j; F z - F x - (L b (z b) - L b (x b)) - (Ψ z - Ψ x)

/-- Definitional expansion of `bitProbeResidual`. -/
theorem bitProbeResidual_def {B : Type*} {d : B → ℕ}
    (F : (∀ b, Fin (d b) → Bool) → ℝ) (L : ∀ b, (Fin (d b) → Bool) → ℝ)
    (Ψ : (∀ b, Fin (d b) → Bool) → ℝ) (x : ∀ b, Fin (d b) → Bool)
    (b : B) (j : Fin (d b)) :
    bitProbeResidual F L Ψ x b j =
      let z := bitFlip x b j; F z - F x - (L b (z b) - L b (x b)) - (Ψ z - Ψ x) := by rfl

/-- Coordinate update rule `θ̂^+ := θ̂ + (y - s θ̂) / s` (`eq:bitprobe`). -/
noncomputable def bitProbeUpdate (θhat_old y s : ℝ) : ℝ := θhat_old + (y - s * θhat_old) / s

/-- Definitional expansion of `bitProbeUpdate`. -/
theorem bitProbeUpdate_def (θhat_old y s : ℝ) :
    bitProbeUpdate θhat_old y s = θhat_old + (y - s * θhat_old) / s := by rfl

/-- When `s ≠ 0`, `bitProbeUpdate` evaluates to `y / s` regardless of `θhat_old`. -/
theorem bitProbeUpdate_eq_div {θhat_old y s : ℝ} (hs : s ≠ 0) :
    bitProbeUpdate θhat_old y s = y / s := by rw [bitProbeUpdate_def]; field_simp; ring

/-- Under `BinaryCoordModel`, `bitProbeResidual` equals `bitDisp (x b j) * ϑ b j`
(`eq:bitprobe`). -/
theorem bitProbeResidual_eq {B : Type*} [Fintype B] {d : B → ℕ}
    {F : (∀ b, Fin (d b) → Bool) → ℝ} {L : ∀ b, (Fin (d b) → Bool) → ℝ}
    {Ψ : (∀ b, Fin (d b) → Bool) → ℝ} {ϑ : ∀ b, Fin (d b) → ℝ} {c₀ : ℝ}
    (hF : BinaryCoordModel F L Ψ ϑ c₀) (x : ∀ b, Fin (d b) → Bool) (b : B) (j : Fin (d b)) :
    bitProbeResidual F L Ψ x b j = bitDisp (x b j) * ϑ b j := by
  let u : Fin (d b) → Bool := fun j' ↦ if j' = j then !(x b j) else x b j'
  have hres : bitProbeResidual F L Ψ x b j =
      exactCorrection F L b u x - (Ψ (blockUpdate x b u) - Ψ x) := by
    rw [bitProbeResidual_def, exactCorrection_def, condChange_def, bitFlip_eq_blockUpdate x b j]
    dsimp only; rw [blockUpdate_self]
  rw [hres, exactCorrection_eq_of_binaryCoordModel hF b u x, add_sub_cancel_left]
  refine (Finset.sum_eq_single j (fun j' _ hj' ↦ ?_)
    (fun hj ↦ (hj (Finset.mem_univ j)).elim)).trans ?_
  · rw [show u j' = x b j' from ite_eq_right_iff.mpr fun h ↦ absurd h hj', sub_self, mul_zero]
  · rw [show u j = !(x b j) from ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← bitDisp_def,
      mul_comm]

/-- Exact one-bit identification (`eq:bitprobe`): one bit-flip probe computes `s * ϑ_{b,j}`
and `bitProbeUpdate` recovers `ϑ_{b,j}` exactly regardless of the prior estimate. -/
theorem bitProbe_exact {B : Type*} [Fintype B] {d : B → ℕ}
    {F : (∀ b, Fin (d b) → Bool) → ℝ} {L : ∀ b, (Fin (d b) → Bool) → ℝ}
    {Ψ : (∀ b, Fin (d b) → Bool) → ℝ} {ϑ : ∀ b, Fin (d b) → ℝ} {c₀ : ℝ}
    (hF : BinaryCoordModel F L Ψ ϑ c₀) (x : ∀ b, Fin (d b) → Bool) (b : B)
    (j : Fin (d b)) (θhat_old : ℝ) :
    bitProbeResidual F L Ψ x b j = bitDisp (x b j) * ϑ b j ∧
      bitProbeUpdate θhat_old (bitProbeResidual F L Ψ x b j) (bitDisp (x b j)) = ϑ b j := by
  have hres := bitProbeResidual_eq hF x b j
  have hs := bitDisp_ne_zero (x b j)
  exact ⟨hres, by rw [bitProbeUpdate_eq_div hs, hres, mul_div_cancel_left₀ _ hs]⟩

/-- Residual of a block proposal `u` after subtracting `L`, `Ψ`, and all already-identified
coordinates `j ∉ U` (`appendices/development.tex`, verification reuse). -/
noncomputable def proposalUnknownResidual {B : Type*} {d : B → ℕ}
    (F : (∀ b, Fin (d b) → Bool) → ℝ) (L : ∀ b, (Fin (d b) → Bool) → ℝ)
    (Ψ : (∀ b, Fin (d b) → Bool) → ℝ) (θhat : ∀ b, Fin (d b) → ℝ)
    (x : ∀ b, Fin (d b) → Bool) (b : B) (U : Finset (Fin (d b))) (u : Fin (d b) → Bool) : ℝ :=
  let z := blockUpdate x b u
  F z - F x - (L b u - L b (x b)) - (Ψ z - Ψ x) -
    ∑ j ∈ Finset.univ \ U, θhat b j * (bitVal (u j) - bitVal (x b j))

/-- Definitional expansion of `proposalUnknownResidual`. -/
theorem proposalUnknownResidual_def {B : Type*} {d : B → ℕ}
    (F : (∀ b, Fin (d b) → Bool) → ℝ) (L : ∀ b, (Fin (d b) → Bool) → ℝ)
    (Ψ : (∀ b, Fin (d b) → Bool) → ℝ) (θhat : ∀ b, Fin (d b) → ℝ)
    (x : ∀ b, Fin (d b) → Bool) (b : B) (U : Finset (Fin (d b))) (u : Fin (d b) → Bool) :
    proposalUnknownResidual F L Ψ θhat x b U u =
      let z := blockUpdate x b u
      F z - F x - (L b u - L b (x b)) - (Ψ z - Ψ x) -
        ∑ j ∈ Finset.univ \ U, θhat b j * (bitVal (u j) - bitVal (x b j)) := by rfl

/-- Exact identification from a verified block proposal (`appendices/development.tex`,
verification reuse): if `u` differs from `x b` on `U` only at `j₀ ∈ U` and all identified
coordinates `j ∉ U` satisfy `θhat b j = ϑ b j`, subtracting known contributions recovers
`ϑ b j₀` exactly. -/
theorem singleUnknownProposal_exact {B : Type*} [Fintype B] {d : B → ℕ}
    {F : (∀ b, Fin (d b) → Bool) → ℝ} {L : ∀ b, (Fin (d b) → Bool) → ℝ}
    {Ψ : (∀ b, Fin (d b) → Bool) → ℝ} {ϑ : ∀ b, Fin (d b) → ℝ} {c₀ : ℝ}
    (hF : BinaryCoordModel F L Ψ ϑ c₀) {θhat : ∀ b, Fin (d b) → ℝ}
    {x : ∀ b, Fin (d b) → Bool} {b : B} {U : Finset (Fin (d b))} {u : Fin (d b) → Bool}
    {j₀ : Fin (d b)} (hj₀ : j₀ ∈ U) (hne : u j₀ ≠ x b j₀)
    (hknown : ∀ j, j ∉ U → θhat b j = ϑ b j) (hsingle : ∀ j ∈ U, j ≠ j₀ → u j = x b j)
    (θhat_old : ℝ) :
    proposalUnknownResidual F L Ψ θhat x b U u =
        (bitVal (u j₀) - bitVal (x b j₀)) * ϑ b j₀ ∧
      bitProbeUpdate θhat_old (proposalUnknownResidual F L Ψ θhat x b U u)
        (bitVal (u j₀) - bitVal (x b j₀)) = ϑ b j₀ := by
  have hres : proposalUnknownResidual F L Ψ θhat x b U u =
      (bitVal (u j₀) - bitVal (x b j₀)) * ϑ b j₀ := by
    have heq :
        F (blockUpdate x b u) - F x - (L b u - L b (x b)) - (Ψ (blockUpdate x b u) - Ψ x) =
          exactCorrection F L b u x - (Ψ (blockUpdate x b u) - Ψ x) := by
      rw [exactCorrection_def, condChange_def]
    rw [proposalUnknownResidual_def]; dsimp only
    rw [heq, exactCorrection_eq_of_binaryCoordModel hF b u x, add_sub_cancel_left]
    have hsplit : (∑ j : Fin (d b), ϑ b j * (bitVal (u j) - bitVal (x b j))) =
        (∑ j ∈ Finset.univ \ U, ϑ b j * (bitVal (u j) - bitVal (x b j))) +
          ∑ j ∈ U, ϑ b j * (bitVal (u j) - bitVal (x b j)) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ U)]
    have hkn : (∑ j ∈ Finset.univ \ U, θhat b j * (bitVal (u j) - bitVal (x b j))) =
        ∑ j ∈ Finset.univ \ U, ϑ b j * (bitVal (u j) - bitVal (x b j)) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hknown j (Finset.mem_sdiff.mp hj).2]
    rw [hsplit, hkn, add_sub_cancel_left]
    refine (Finset.sum_eq_single j₀ (fun j hj hjj₀ ↦ ?_) (fun h ↦ (h hj₀).elim)).trans
      (by rw [mul_comm])
    rw [hsingle j hj hjj₀, sub_self, mul_zero]
  have hs_ne : bitVal (u j₀) - bitVal (x b j₀) ≠ 0 := by
    rw [Bool.eq_not.mpr hne, ← bitDisp_def]; exact bitDisp_ne_zero (x b j₀)
  exact ⟨hres, by rw [bitProbeUpdate_eq_div hs_ne, hres, mul_div_cancel_left₀ _ hs_ne]⟩

end BitProbes

/-! ### 3. Uncertainty Radii and Observable Binary Correction (`eq:radius`) -/

section RadiiAndCorrection

/-- Remaining block uncertainty radius `Γ_{b,k} := ∑_{j ∈ U_b} M_{b,j}` (`eq:radius`). -/
def blockRadius {d : ℕ} (M : Fin d → ℝ) (U : Finset (Fin d)) : ℝ := ∑ j ∈ U, M j

/-- Definitional expansion of `blockRadius`. -/
theorem blockRadius_def {d : ℕ} (M : Fin d → ℝ) (U : Finset (Fin d)) :
    blockRadius M U = ∑ j ∈ U, M j := by rfl

/-- An empty unobserved set has zero block uncertainty radius. -/
@[simp] theorem blockRadius_empty {d : ℕ} (M : Fin d → ℝ) : blockRadius M ∅ = 0 := by
  simp [blockRadius_def]

/-- `blockRadius` is nonnegative when coordinate bounds are nonnegative. -/
theorem blockRadius_nonneg {d : ℕ} {M : Fin d → ℝ} (hM : ∀ j, 0 ≤ M j)
    (U : Finset (Fin d)) : 0 ≤ blockRadius M U := by
  rw [blockRadius_def]; exact Finset.sum_nonneg fun j _ ↦ hM j

/-- `blockRadius` is monotone with respect to inclusion when bounds are nonnegative. -/
theorem blockRadius_mono {d : ℕ} {M : Fin d → ℝ} (hM : ∀ j, 0 ≤ M j)
    {U₁ U₂ : Finset (Fin d)} (hsub : U₁ ⊆ U₂) : blockRadius M U₁ ≤ blockRadius M U₂ := by
  rw [blockRadius_def, blockRadius_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hM j

/-- Removing a subset `U₁ ⊆ U₂` reduces `blockRadius` by `blockRadius M (U₂ \ U₁)`. -/
theorem blockRadius_sdiff {d : ℕ} (M : Fin d → ℝ) {U₁ U₂ : Finset (Fin d)} (hsub : U₁ ⊆ U₂) :
    blockRadius M U₂ - blockRadius M U₁ = blockRadius M (U₂ \ U₁) := by
  rw [blockRadius_def, blockRadius_def, blockRadius_def]
  linarith [Finset.sum_sdiff (f := M) hsub]

/-- Total computable uncertainty radius `Γ_k := ∑ b, Γ_{b,k}` (`eq:radius`). -/
def totalRadius {B : Type*} [Fintype B] {d : B → ℕ}
    (M : ∀ b, Fin (d b) → ℝ) (U : ∀ b, Finset (Fin (d b))) : ℝ :=
  ∑ b : B, blockRadius (M b) (U b)

/-- Definitional expansion of `totalRadius`. -/
theorem totalRadius_def {B : Type*} [Fintype B] {d : B → ℕ}
    (M : ∀ b, Fin (d b) → ℝ) (U : ∀ b, Finset (Fin (d b))) :
    totalRadius M U = ∑ b : B, blockRadius (M b) (U b) := by rfl

/-- When every block has no unobserved coordinates, `totalRadius` vanishes. -/
@[simp] theorem totalRadius_empty {B : Type*} [Fintype B] {d : B → ℕ}
    (M : ∀ b, Fin (d b) → ℝ) : totalRadius M (fun _ ↦ ∅) = 0 := by simp [totalRadius_def]

/-- `totalRadius` is nonnegative when coordinate bounds are nonnegative. -/
theorem totalRadius_nonneg {B : Type*} [Fintype B] {d : B → ℕ} {M : ∀ b, Fin (d b) → ℝ}
    (hM : ∀ b j, 0 ≤ M b j) (U : ∀ b, Finset (Fin (d b))) : 0 ≤ totalRadius M U := by
  rw [totalRadius_def]; exact Finset.sum_nonneg fun b _ ↦ blockRadius_nonneg (hM b) (U b)

/-- `totalRadius` is monotone under coordinatewise set inclusion. -/
theorem totalRadius_mono {B : Type*} [Fintype B] {d : B → ℕ} {M : ∀ b, Fin (d b) → ℝ}
    (hM : ∀ b j, 0 ≤ M b j) {U₁ U₂ : ∀ b, Finset (Fin (d b))} (hsub : ∀ b, U₁ b ⊆ U₂ b) :
    totalRadius M U₁ ≤ totalRadius M U₂ := by
  rw [totalRadius_def, totalRadius_def]
  exact Finset.sum_le_sum fun b _ ↦ blockRadius_mono (hM b) (hsub b)

/-- Each block radius is bounded above by `totalRadius` when bounds are nonnegative. -/
theorem blockRadius_le_totalRadius {B : Type*} [Fintype B] {d : B → ℕ} {M : ∀ b, Fin (d b) → ℝ}
    (hM : ∀ b j, 0 ≤ M b j) (U : ∀ b, Finset (Fin (d b))) (b : B) :
    blockRadius (M b) (U b) ≤ totalRadius M U := by
  rw [totalRadius_def]
  exact Finset.single_le_sum (fun b' _ ↦ blockRadius_nonneg (hM b') (U b')) (Finset.mem_univ b)

/-- Implemented binary learned correction (`dev:eq:coordinate-model`, `eq:learnedcorrection`):
`R̂_b(u; x) := Ψ(x_{-b}, u) - Ψ(x) + ∑ j θ̂_{b,j} (u_j - x_{b,j})`. -/
noncomputable def binaryLearnedCorrection {B : Type*} {d : B → ℕ}
    (Ψ : (∀ b, Fin (d b) → Bool) → ℝ) (θhat : ∀ b, Fin (d b) → ℝ)
    (b : B) (u : Fin (d b) → Bool) (x : ∀ b, Fin (d b) → Bool) : ℝ :=
  Ψ (blockUpdate x b u) - Ψ x + ∑ j : Fin (d b), θhat b j * (bitVal (u j) - bitVal (x b j))

/-- Definitional expansion of `binaryLearnedCorrection`. -/
theorem binaryLearnedCorrection_def {B : Type*} {d : B → ℕ}
    (Ψ : (∀ b, Fin (d b) → Bool) → ℝ) (θhat : ∀ b, Fin (d b) → ℝ)
    (b : B) (u : Fin (d b) → Bool) (x : ∀ b, Fin (d b) → Bool) :
    binaryLearnedCorrection Ψ θhat b u x = Ψ (blockUpdate x b u) - Ψ x +
      ∑ j : Fin (d b), θhat b j * (bitVal (u j) - bitVal (x b j)) := by rfl

/-- The binary learned correction is always anchored (`R̂_b(x_b; x) = 0`). -/
theorem isAnchored_binaryLearnedCorrection {B : Type*} {d : B → ℕ}
    (Ψ : (∀ b, Fin (d b) → Bool) → ℝ) (θhat : ∀ b, Fin (d b) → ℝ) :
    IsAnchored (binaryLearnedCorrection Ψ θhat) := by
  rw [isAnchored_iff]; intro b x
  rw [binaryLearnedCorrection_def, blockUpdate_same_eq, sub_self, zero_add]; simp

/-- Uniform correction error bound at block `b` (`appendices/development.tex`, lines 399–400):
`|R̂_b(u; x) - R_b(u; x)| ≤ Γ_{b,k}` for every candidate `u`. -/
theorem binaryLearnedCorrection_error_le {B : Type*} [Fintype B] {d : B → ℕ}
    {F : (∀ b, Fin (d b) → Bool) → ℝ} {L : ∀ b, (Fin (d b) → Bool) → ℝ}
    {Ψ : (∀ b, Fin (d b) → Bool) → ℝ} {ϑ : ∀ b, Fin (d b) → ℝ} {c₀ : ℝ}
    (hF : BinaryCoordModel F L Ψ ϑ c₀) {θhat : ∀ b, Fin (d b) → ℝ}
    {M : ∀ b, Fin (d b) → ℝ} {U : ∀ b, Finset (Fin (d b))} {b : B}
    (hknown : ∀ j, j ∉ U b → θhat b j = ϑ b j) (hbound : ∀ j ∈ U b, |θhat b j - ϑ b j| ≤ M b j)
    (x : ∀ b, Fin (d b) → Bool) (u : Fin (d b) → Bool) :
    |binaryLearnedCorrection Ψ θhat b u x - exactCorrection F L b u x| ≤
      blockRadius (M b) (U b) := by
  rw [binaryLearnedCorrection_def, exactCorrection_eq_of_binaryCoordModel hF b u x]
  have hdiff :
      (Ψ (blockUpdate x b u) - Ψ x +
          ∑ j : Fin (d b), θhat b j * (bitVal (u j) - bitVal (x b j))) -
        (Ψ (blockUpdate x b u) - Ψ x +
          ∑ j : Fin (d b), ϑ b j * (bitVal (u j) - bitVal (x b j))) =
        ∑ j : Fin (d b), (θhat b j - ϑ b j) * (bitVal (u j) - bitVal (x b j)) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  calc |∑ j : Fin (d b), (θhat b j - ϑ b j) * (bitVal (u j) - bitVal (x b j))|
      ≤ ∑ j : Fin (d b), |(θhat b j - ϑ b j) * (bitVal (u j) - bitVal (x b j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ U b, |θhat b j - ϑ b j| * |bitVal (u j) - bitVal (x b j)| := by
        simp_rw [abs_mul]; symm
        refine Finset.sum_subset (Finset.subset_univ (U b)) fun j _ hj ↦ ?_
        rw [hknown j hj, sub_self, abs_zero, zero_mul]
    _ ≤ ∑ j ∈ U b, M b j := Finset.sum_le_sum fun j hj ↦ by
        simpa using mul_le_mul (hbound j hj) (abs_bitVal_sub_le_one (u j) (x b j))
          (abs_nonneg _) ((abs_nonneg _).trans (hbound j hj))
    _ = blockRadius (M b) (U b) := (blockRadius_def (M b) (U b)).symm

/-- Variant of `binaryLearnedCorrection_error_le` bounding the error by `totalRadius M U`. -/
theorem binaryLearnedCorrection_error_le_totalRadius {B : Type*} [Fintype B] {d : B → ℕ}
    {F : (∀ b, Fin (d b) → Bool) → ℝ} {L : ∀ b, (Fin (d b) → Bool) → ℝ}
    {Ψ : (∀ b, Fin (d b) → Bool) → ℝ} {ϑ : ∀ b, Fin (d b) → ℝ} {c₀ : ℝ}
    (hF : BinaryCoordModel F L Ψ ϑ c₀) {θhat : ∀ b, Fin (d b) → ℝ}
    {M : ∀ b, Fin (d b) → ℝ} {U : ∀ b, Finset (Fin (d b))} (hM : ∀ b j, 0 ≤ M b j) {b : B}
    (hknown : ∀ j, j ∉ U b → θhat b j = ϑ b j) (hbound : ∀ j ∈ U b, |θhat b j - ϑ b j| ≤ M b j)
    (x : ∀ b, Fin (d b) → Bool) (u : Fin (d b) → Bool) :
    |binaryLearnedCorrection Ψ θhat b u x - exactCorrection F L b u x| ≤ totalRadius M U :=
  (binaryLearnedCorrection_error_le hF hknown hbound x u).trans
    (blockRadius_le_totalRadius hM U b)

end RadiiAndCorrection

/-! ### 4. Proposition 11: Radius Contraction and Query Budget (`prop:radius`) -/

section PropositionRadius

/-- Observable-radius contraction rate `γ := p / d_max` (`prop:radius`). -/
noncomputable def radiusRate {B : Type*} [Fintype B] [Nonempty B] (d : B → ℕ) (p : ℝ) : ℝ :=
  p / (maxBlockDim d : ℝ)

/-- Definitional expansion of `radiusRate`. -/
theorem radiusRate_def {B : Type*} [Fintype B] [Nonempty B] (d : B → ℕ) (p : ℝ) :
    radiusRate d p = p / (maxBlockDim d : ℝ) := by rfl

/-- `radiusRate` is nonnegative when `0 ≤ p`. -/
theorem radiusRate_nonneg {B : Type*} [Fintype B] [Nonempty B] (d : B → ℕ) {p : ℝ}
    (hp : 0 ≤ p) : 0 ≤ radiusRate d p := by
  rw [radiusRate_def]; exact div_nonneg hp (Nat.cast_nonneg _)

/-- `radiusRate` is strictly positive when `0 < p` and every block has positive dimension. -/
theorem radiusRate_pos {B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    (hd : ∀ b, 0 < d b) {p : ℝ} (hp : 0 < p) : 0 < radiusRate d p := by
  rw [radiusRate_def]; exact div_pos hp (Nat.cast_pos.mpr (maxBlockDim_pos hd))

/-- `radiusRate` is at most `1` when `p ≤ 1` and every block has positive dimension. -/
theorem radiusRate_le_one {B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    (hd : ∀ b, 0 < d b) {p : ℝ} (hp : p ≤ 1) : radiusRate d p ≤ 1 := by
  rw [radiusRate_def]
  have hdmax : (1 : ℝ) ≤ (maxBlockDim d : ℝ) := by exact_mod_cast maxBlockDim_pos hd
  exact (div_le_one (by linarith)).mpr (hp.trans hdmax)

private lemma integrable_natCast_of_discrete_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ] {f : Ω → ℕ}
    (hf : DiscreteMeasurable mΩ f) (C : ℕ) (hle : ∀ ω, f ω ≤ C) :
    Integrable (fun ω ↦ (f ω : ℝ)) ℙ := by
  have hm_real : Measurable[mΩ] (fun ω ↦ (f ω : ℝ)) := fun s _ ↦ by
    have heq : (fun ω ↦ (f ω : ℝ)) ⁻¹' s = ⋃ n : {n : ℕ // (n : ℝ) ∈ s}, {ω | f ω = n.1} := by
      ext ω; simp
    rw [heq]; exact MeasurableSet.iUnion fun n ↦ (discreteMeasurable_iff mΩ f).mp hf n.1
  refine Integrable.of_bound hm_real.stronglyMeasurable.aestronglyMeasurable (C : ℝ)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (hle ω)

/-- Block-level conditional radius contraction (`prop:radius`, `eq:radiuscontract`):
under the one-bit calibration probe with probability `p`, each block's expected post-calibration
uncertainty radius satisfies `𝔼[Γ_{b,k+1} | m] ≤ (1 - p / d_max) Γ_{b,k}`. -/
theorem condExp_blockRadius_le {Ω B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {U_k U_next : Ω → ∀ b, Finset (Fin (d b))} {M : ∀ b, Fin (d b) → ℝ} {p : ℝ}
    (hp : 0 ≤ p) (hM : ∀ b j, 0 ≤ M b j) (hUk : DiscreteMeasurable m U_k)
    (hUnext : DiscreteMeasurable mΩ U_next) (hsub : ∀ᵐ ω ∂ℙ, ∀ b, U_next ω b ⊆ U_k ω b) (b : B)
    (hprobe : ∀ j : Fin (d b), ∀ᵐ ω ∂ℙ, j ∈ U_k ω b →
      p / ((U_k ω b).card : ℝ) ≤
        ℙ[(fun ω' ↦ if j ∈ U_k ω' b ∧ j ∉ U_next ω' b then (1 : ℝ) else 0) | m] ω) :
    ℙ[(fun ω ↦ blockRadius (M b) (U_next ω b)) | m] ≤ᵐ[ℙ]
      fun ω ↦ (1 - radiusRate d p) * blockRadius (M b) (U_k ω b) := by
  let I : Fin (d b) → Ω → ℝ := fun j ω ↦ if j ∈ U_k ω b ∧ j ∉ U_next ω b then 1 else 0
  have hpair := discreteMeasurable_prod (discreteMeasurable_mono hm hUk) hUnext
  have hRk_sm := hUk.stronglyMeasurable_comp fun u ↦ blockRadius (M b) (u b)
  have hRk_int := hUk.integrable_comp (ℙ := ℙ) hm fun u ↦ blockRadius (M b) (u b)
  have hRnext_int := hUnext.integrable_comp (ℙ := ℙ) le_rfl fun u ↦ blockRadius (M b) (u b)
  have hMI_int : ∀ j : Fin (d b), Integrable (fun ω ↦ M b j * I j ω) ℙ := fun j ↦
    (hpair.integrable_comp le_rfl (fun q : _ × _ ↦
      if j ∈ q.1 b ∧ j ∉ q.2 b then (1 : ℝ) else 0)).const_mul (M b j)
  have hdiff_eq :
      (fun ω ↦ blockRadius (M b) (U_k ω b) - blockRadius (M b) (U_next ω b)) =ᵐ[ℙ]
        ∑ j : Fin (d b), (fun ω ↦ M b j * I j ω) := by
    filter_upwards [hsub] with ω hω
    rw [blockRadius_sdiff (M b) (hω b), blockRadius_def]; simp only [Finset.sum_apply]
    calc ∑ j ∈ U_k ω b \ U_next ω b, M b j
        = ∑ j ∈ U_k ω b \ U_next ω b, M b j * I j ω := Finset.sum_congr rfl fun j hj ↦ by
          have hm' := Finset.mem_sdiff.mp hj
          dsimp only [I]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm' h), mul_one]
      _ = ∑ j : Fin (d b), M b j * I j ω :=
          Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
            have hnot : ¬(j ∈ U_k ω b ∧ j ∉ U_next ω b) := fun h ↦ hj (Finset.mem_sdiff.mpr h)
            dsimp only [I]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
  have hce_sub : ℙ[(fun ω ↦ blockRadius (M b) (U_k ω b) - blockRadius (M b) (U_next ω b)) | m]
      =ᵐ[ℙ] ℙ[(fun ω ↦ blockRadius (M b) (U_k ω b)) | m] -
        ℙ[(fun ω ↦ blockRadius (M b) (U_next ω b)) | m] := condExp_sub hRk_int hRnext_int m
  have hce_congr := condExp_congr_ae (m := m) hdiff_eq
  have hce_sum : ℙ[∑ j : Fin (d b), (fun ω ↦ M b j * I j ω) | m] =ᵐ[ℙ]
      ∑ j : Fin (d b), ℙ[(fun ω ↦ M b j * I j ω) | m] :=
    condExp_finsetSum (fun j _ ↦ hMI_int j) m
  have hce_smul_all : ∀ᵐ ω ∂ℙ, ∀ j : Fin (d b),
      ℙ[(fun ω' ↦ M b j * I j ω') | m] ω = M b j * ℙ[I j | m] ω :=
    ae_all_iff.mpr fun j ↦ by
      have hsm : ℙ[(fun ω' ↦ M b j * I j ω') | m] =ᵐ[ℙ] M b j • ℙ[I j | m] :=
        condExp_smul (M b j) (I j) m
      exact hsm.mono fun ω hω ↦ by simpa [Pi.smul_apply, smul_eq_mul] using hω
  have hce_I_nonneg : ∀ᵐ ω ∂ℙ, ∀ j : Fin (d b), 0 ≤ ℙ[I j | m] ω := ae_all_iff.mpr fun j ↦
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦ by dsimp only [I]; split_ifs <;> norm_num)
  have hprobe_all := ae_all_iff.mpr hprobe
  have hce_Rk := condExp_of_stronglyMeasurable hm hRk_sm hRk_int
  filter_upwards [hce_sub, hce_congr, hce_sum, hce_smul_all, hce_I_nonneg, hprobe_all]
    with ω hsubω hcongrω hsumω hsmulω hIposω hprobω
  simp only [Pi.sub_apply, Finset.sum_apply] at hsubω hsumω
  have hremoved_eq : blockRadius (M b) (U_k ω b) -
      ℙ[(fun ω' ↦ blockRadius (M b) (U_next ω' b)) | m] ω =
        ∑ j : Fin (d b), M b j * ℙ[I j | m] ω := by
    rw [← congrFun hce_Rk ω, ← hsubω, hcongrω, hsumω]
    exact Finset.sum_congr rfl fun j _ ↦ hsmulω j
  have h1 : ∑ j ∈ U_k ω b, M b j * radiusRate d p ≤ ∑ j ∈ U_k ω b, M b j * ℙ[I j | m] ω := by
    refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hM b j)
    rw [radiusRate_def]
    exact (div_le_div_of_nonneg_left hp (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj⟩))
      (Nat.cast_le.mpr (card_le_maxBlockDim d b (U_k ω b)))).trans (hprobω j hj)
  have h2 : ∑ j ∈ U_k ω b, M b j * ℙ[I j | m] ω ≤ ∑ j : Fin (d b), M b j * ℙ[I j | m] ω :=
    Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (hM b j) (hIposω j)
  have hfac : radiusRate d p * blockRadius (M b) (U_k ω b) =
      ∑ j ∈ U_k ω b, M b j * radiusRate d p := by
    rw [blockRadius_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  linarith [hfac.le.trans (h1.trans h2)]

/-- Proposition 11 (`prop:radius`, `eq:radiuscontract`): conditional contraction of the total
observable uncertainty radius `𝔼[Γ_{k+1} | H_k] ≤ (1 - γ) Γ_k` where `γ = p / d_max`. -/
theorem condExp_totalRadius_le {Ω B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {U_k U_next : Ω → ∀ b, Finset (Fin (d b))} {M : ∀ b, Fin (d b) → ℝ} {p : ℝ}
    (hp : 0 ≤ p) (hM : ∀ b j, 0 ≤ M b j) (hUk : DiscreteMeasurable m U_k)
    (hUnext : DiscreteMeasurable mΩ U_next) (hsub : ∀ᵐ ω ∂ℙ, ∀ b, U_next ω b ⊆ U_k ω b)
    (hprobe : ∀ b, ∀ j : Fin (d b), ∀ᵐ ω ∂ℙ, j ∈ U_k ω b →
      p / ((U_k ω b).card : ℝ) ≤
        ℙ[(fun ω' ↦ if j ∈ U_k ω' b ∧ j ∉ U_next ω' b then (1 : ℝ) else 0) | m] ω) :
    ℙ[(fun ω ↦ totalRadius M (U_next ω)) | m] ≤ᵐ[ℙ]
      fun ω ↦ (1 - radiusRate d p) * totalRadius M (U_k ω) := by
  have hblocks := ae_all_iff.mpr fun b ↦
    condExp_blockRadius_le hm hp hM hUk hUnext hsub b (hprobe b)
  have hblk_int : ∀ b : B, Integrable (fun ω ↦ blockRadius (M b) (U_next ω b)) ℙ := fun b ↦
    hUnext.integrable_comp le_rfl fun u ↦ blockRadius (M b) (u b)
  have hfun : (fun ω ↦ totalRadius M (U_next ω)) =
      ∑ b : B, fun ω ↦ blockRadius (M b) (U_next ω b) := by ext ω; simp [totalRadius_def]
  have hce_sum : ℙ[(fun ω ↦ totalRadius M (U_next ω)) | m] =ᵐ[ℙ]
      ∑ b : B, ℙ[(fun ω ↦ blockRadius (M b) (U_next ω b)) | m] := by
    rw [hfun]; exact condExp_finsetSum (fun b _ ↦ hblk_int b) m
  filter_upwards [hce_sum, hblocks] with ω hsumω hblkω
  simp only [Finset.sum_apply] at hsumω
  rw [hsumω, totalRadius_def, Finset.mul_sum]; exact Finset.sum_le_sum fun b _ ↦ hblkω b

/-- When verification reuse removes extra coordinates after deliberate calibration
(`U_next ω b ⊆ U_cal ω b ⊆ U_k ω b`), `U_next` inherits the conditional radius contraction
of `U_cal`. -/
theorem condExp_totalRadius_le_of_subset {Ω B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {U_k U_cal U_next : Ω → ∀ b, Finset (Fin (d b))} {M : ∀ b, Fin (d b) → ℝ} {p : ℝ}
    (hp : 0 ≤ p) (hM : ∀ b j, 0 ≤ M b j) (hUk : DiscreteMeasurable m U_k)
    (hUcal : DiscreteMeasurable mΩ U_cal) (hUnext : DiscreteMeasurable mΩ U_next)
    (hsub_cal : ∀ᵐ ω ∂ℙ, ∀ b, U_cal ω b ⊆ U_k ω b)
    (hsub_next : ∀ᵐ ω ∂ℙ, ∀ b, U_next ω b ⊆ U_cal ω b)
    (hprobe : ∀ b, ∀ j : Fin (d b), ∀ᵐ ω ∂ℙ, j ∈ U_k ω b →
      p / ((U_k ω b).card : ℝ) ≤
        ℙ[(fun ω' ↦ if j ∈ U_k ω' b ∧ j ∉ U_cal ω' b then (1 : ℝ) else 0) | m] ω) :
    ℙ[(fun ω ↦ totalRadius M (U_next ω)) | m] ≤ᵐ[ℙ]
      fun ω ↦ (1 - radiusRate d p) * totalRadius M (U_k ω) := by
  have hcal_int := hUcal.integrable_comp (ℙ := ℙ) le_rfl fun u ↦ totalRadius M u
  have hnext_int := hUnext.integrable_comp (ℙ := ℙ) le_rfl fun u ↦ totalRadius M u
  exact (condExp_mono (m := m) hnext_int hcal_int (hsub_next.mono fun ω hω ↦
    totalRadius_mono hM hω)).trans (condExp_totalRadius_le hm hp hM hUk hUcal hsub_cal hprobe)

private lemma sum_card_sub_telescope {α : Type*} (U : ℕ → Finset α)
    (hsub : ∀ k, U (k + 1) ⊆ U k) (K : ℕ) :
    (∑ k ∈ Finset.range K, ((U k).card - (U (k + 1)).card)) + (U K).card = (U 0).card := by
  induction K with
  | zero => simp
  | succ k ih =>
    rwa [Finset.sum_range_succ, add_assoc, Nat.sub_add_cancel (Finset.card_le_card (hsub k))]

/-- Deterministic query cap (`prop:radius`): if each epoch's calibration queries never exceed
the number of newly identified coordinates in a monotone shrinking sequence `U`, at most
`d_tot = ∑ b, d_b` calibration queries occur over any horizon `K`. -/
theorem calibration_queries_le_totalBlockDim {B : Type*} [Fintype B] {d : B → ℕ}
    {U : ℕ → ∀ b, Finset (Fin (d b))} {queries : ℕ → ℕ} {K : ℕ}
    (hsub : ∀ k < K, ∀ b, U (k + 1) b ⊆ U k b)
    (hbound : ∀ k < K, queries k ≤ ∑ b : B, ((U k b).card - (U (k + 1) b).card)) :
    ∑ k ∈ Finset.range K, queries k ≤ totalBlockDim d := by
  let U' : ℕ → ∀ b, Finset (Fin (d b)) := fun k b ↦ if k ≤ K then U k b else ∅
  have hsub' : ∀ k b, U' (k + 1) b ⊆ U' k b := fun k b ↦ by
    dsimp only [U']; split_ifs with h1 h2 h2
    · exact hsub k (by omega) b
    · omega
    · exact Finset.empty_subset _
    · exact Finset.Subset.rfl
  have hsum_q : ∑ k ∈ Finset.range K, queries k ≤
      ∑ k ∈ Finset.range K, ∑ b : B, ((U' k b).card - (U' (k + 1) b).card) :=
    Finset.sum_le_sum fun k hk ↦ by
      have hkK := Finset.mem_range.mp hk
      refine (hbound k hkK).trans_eq (Finset.sum_congr rfl fun b _ ↦ ?_)
      dsimp only [U']; simp [hkK.le, Nat.succ_le_of_lt hkK]
  rw [Finset.sum_comm] at hsum_q
  refine hsum_q.trans ?_
  calc ∑ b : B, ∑ k ∈ Finset.range K, ((U' k b).card - (U' (k + 1) b).card)
      ≤ ∑ b : B, (U' 0 b).card := Finset.sum_le_sum fun b _ ↦ by
        have htel := sum_card_sub_telescope (fun k ↦ U' k b) (fun k ↦ hsub' k b) K; omega
    _ ≤ ∑ b : B, d b :=
        Finset.sum_le_sum fun b _ ↦ (U' 0 b).card_le_univ.trans_eq (Fintype.card_fin (d b))
    _ = totalBlockDim d := (totalBlockDim_def d).symm

/-- Proposition 11 (`prop:radius`, query budget): if epoch `k` executes `queries_block k ω b`
queries for block `b` with `queries_block k ω b ≤ (U k ω b).card - (U (k + 1) ω b).card` and
conditional expectation at most `p` given `ℋ k`, then at most `d_tot` total queries occur on
every sample path and the expected cumulative query count over `K` epochs is at most
`min d_tot (m p K)`. -/
theorem calibration_queries_bound {Ω B : Type*} [Fintype B] {d : B → ℕ}
    {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) {U : ℕ → Ω → ∀ b, Finset (Fin (d b))}
    {queries_block : ℕ → Ω → B → ℕ} {queries : ℕ → Ω → ℕ} {p : ℝ} {K : ℕ} (hp : 0 ≤ p)
    (hsub : ∀ k < K, ∀ ω b, U (k + 1) ω b ⊆ U k ω b)
    (hq_meas : ∀ k < K, ∀ b, DiscreteMeasurable mΩ (fun ω ↦ queries_block k ω b))
    (hq_sum : ∀ k < K, ∀ ω, queries k ω ≤ ∑ b : B, queries_block k ω b)
    (hq_card : ∀ k < K, ∀ ω b, queries_block k ω b ≤ (U k ω b).card - (U (k + 1) ω b).card)
    (hq_prob : ∀ k < K, ∀ b, ℙ[(fun ω ↦ (queries_block k ω b : ℝ)) | ℋ k] ≤ᵐ[ℙ] fun _ ↦ p) :
    (∀ ω, ∑ k ∈ Finset.range K, queries k ω ≤ totalBlockDim d) ∧
      ∫ ω, (∑ k ∈ Finset.range K, (queries k ω : ℝ)) ∂ℙ ≤
        min (totalBlockDim d : ℝ) ((Fintype.card B : ℝ) * p * (K : ℝ)) := by
  have hdet : ∀ ω, ∑ k ∈ Finset.range K, queries k ω ≤ totalBlockDim d := fun ω ↦
    calibration_queries_le_totalBlockDim (U := fun k ↦ U k ω) (queries := fun k ↦ queries k ω)
      (fun k hk b ↦ hsub k hk ω b)
      (fun k hk ↦ (hq_sum k hk ω).trans (Finset.sum_le_sum fun b _ ↦ hq_card k hk ω b))
  have hqb_int : ∀ k ∈ Finset.range K, ∀ b : B,
      Integrable (fun ω ↦ (queries_block k ω b : ℝ)) ℙ := fun k hk b ↦ by
    have hkK := Finset.mem_range.mp hk
    exact integrable_natCast_of_discrete_le (hq_meas k hkK b) (d b) fun ω ↦
      (hq_card k hkK ω b).trans ((Nat.sub_le _ _).trans
        ((U k ω b).card_le_univ.trans_eq (Fintype.card_fin (d b))))
  have hqsum_int :
      ∀ k ∈ Finset.range K, Integrable (fun ω ↦ ∑ b : B, (queries_block k ω b : ℝ)) ℙ :=
    fun k hk ↦ integrable_finsetSum Finset.univ fun b _ ↦ hqb_int k hk b
  have hle_dtot : ∫ ω, (∑ k ∈ Finset.range K, (queries k ω : ℝ)) ∂ℙ ≤ (totalBlockDim d : ℝ) := by
    by_cases hint : Integrable (fun ω ↦ ∑ k ∈ Finset.range K, (queries k ω : ℝ)) ℙ
    · simpa [integral_const, probReal_univ] using
        integral_mono hint (integrable_const (totalBlockDim d : ℝ)) fun ω ↦ (by
          exact_mod_cast hdet ω : ∑ k ∈ Finset.range K, (queries k ω : ℝ) ≤ (totalBlockDim d : ℝ))
    · rw [integral_undef hint]; exact Nat.cast_nonneg _
  have hle_mpK :
      ∫ ω, (∑ k ∈ Finset.range K, (queries k ω : ℝ)) ∂ℙ ≤ (Fintype.card B : ℝ) * p * (K : ℝ) := by
    by_cases hint : Integrable (fun ω ↦ ∑ k ∈ Finset.range K, (queries k ω : ℝ)) ℙ
    · have h1 := integral_mono hint (integrable_finsetSum (Finset.range K) hqsum_int) fun ω ↦
        Finset.sum_le_sum fun k hk ↦ by exact_mod_cast hq_sum k (Finset.mem_range.mp hk) ω
      have h2 : ∫ ω, (∑ k ∈ Finset.range K, ∑ b : B, (queries_block k ω b : ℝ)) ∂ℙ =
          ∑ k ∈ Finset.range K, ∑ b : B, ∫ ω, (queries_block k ω b : ℝ) ∂ℙ := by
        rw [integral_finsetSum (Finset.range K) hqsum_int]
        exact Finset.sum_congr rfl fun k hk ↦
          integral_finsetSum Finset.univ fun b _ ↦ hqb_int k hk b
      have h3 : ∑ k ∈ Finset.range K, ∑ b : B, ∫ ω, (queries_block k ω b : ℝ) ∂ℙ ≤
          ∑ _k ∈ Finset.range K, ∑ _b : B, p :=
        Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun b _ ↦ by
          have hm := integral_mono_ae integrable_condExp (integrable_const p)
            (hq_prob k (Finset.mem_range.mp hk) b)
          rwa [integral_condExp (ℋ.le k), integral_const, probReal_univ, one_smul] at hm
      have h4 : (∑ _k ∈ Finset.range K, ∑ _b : B, p) = (Fintype.card B : ℝ) * p * (K : ℝ) := by
        simp [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]; ring
      exact h1.trans (h2.le.trans (h3.trans_eq h4))
    · rw [integral_undef hint]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) (Nat.cast_nonneg _)
  exact ⟨hdet, le_min hle_dtot hle_mpK⟩

/-- Specialization of `calibration_queries_bound` to the random one-bit probe indicator
`if (U_cal k ω b).card < (U k ω b).card then 1 else 0`, accommodating optional verification
reuse `U (k + 1) ω b ⊆ U_cal k ω b ⊆ U k ω b`. -/
theorem calibration_queries_bound_of_indicator {Ω B : Type*} [Fintype B] {d : B → ℕ}
    {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) {U U_cal : ℕ → Ω → ∀ b, Finset (Fin (d b))} {p : ℝ} {K : ℕ}
    (hp : 0 ≤ p) (hUk : ∀ k < K, DiscreteMeasurable mΩ (U k))
    (hUcal : ∀ k < K, DiscreteMeasurable mΩ (U_cal k))
    (hsub_cal : ∀ k < K, ∀ ω b, U_cal k ω b ⊆ U k ω b)
    (hsub_next : ∀ k < K, ∀ ω b, U (k + 1) ω b ⊆ U_cal k ω b)
    (hprob_ind : ∀ k < K, ∀ b,
      ℙ[(fun ω ↦ if (U_cal k ω b).card < (U k ω b).card then (1 : ℝ) else 0) | ℋ k] ≤ᵐ[ℙ]
        fun _ ↦ p) :
    (∀ ω, ∑ k ∈ Finset.range K,
        (∑ b : B, if (U_cal k ω b).card < (U k ω b).card then 1 else 0) ≤ totalBlockDim d) ∧
      ∫ ω, (∑ k ∈ Finset.range K,
          ((∑ b : B, if (U_cal k ω b).card < (U k ω b).card then 1 else 0 : ℕ) : ℝ)) ∂ℙ ≤
        min (totalBlockDim d : ℝ) ((Fintype.card B : ℝ) * p * (K : ℝ)) := by
  let qb : ℕ → Ω → B → ℕ := fun k ω b ↦ if (U_cal k ω b).card < (U k ω b).card then 1 else 0
  refine calibration_queries_bound ℋ (U := U) (queries_block := qb)
    (queries := fun k ω ↦ ∑ b : B, qb k ω b) hp
    (fun k hk ω b ↦ (hsub_next k hk ω b).trans (hsub_cal k hk ω b))
    (fun k hk b ↦ discreteMeasurable_comp le_rfl (discreteMeasurable_prod (hUk k hk) (hUcal k hk))
      fun q ↦ if (q.2 b).card < (q.1 b).card then (1 : ℕ) else 0)
    (fun _ _ _ ↦ le_rfl) (fun k hk ω b ↦ ?_) (fun k hk b ↦ ?_)
  · dsimp only [qb]; split_ifs with hlt
    · have hle := Finset.card_le_card (hsub_next k hk ω b); omega
    · exact Nat.zero_le _
  · have hcast : (fun ω ↦ (qb k ω b : ℝ)) =
        fun ω ↦ if (U_cal k ω b).card < (U k ω b).card then (1 : ℝ) else 0 := by
      ext ω; dsimp only [qb]; split_ifs <;> simp
    rw [hcast]; exact hprob_ind k hk b

end PropositionRadius

/-! ### 5. Corollary 12: Observable-Radius Joint Contraction and Cost (`cor:observable`) -/

section ObservableJoint

/-- Observable-radius conversion constant `β₀ := κ⁻¹ max_b (1 + q_b(H))`
(`eq:observableconstants`). -/
noncomputable def obsBeta {B : Type*} [Fintype B] [Nonempty B] (ρ : B → ℝ) (H κ : ℕ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun b ↦ 1 + localRate (ρ b) H) / (κ : ℝ)

/-- Definitional expansion of `obsBeta`. -/
theorem obsBeta_def {B : Type*} [Fintype B] [Nonempty B] (ρ : B → ℝ) (H κ : ℕ) :
    obsBeta ρ H κ =
      (Finset.univ.sup' Finset.univ_nonempty fun b ↦ 1 + localRate (ρ b) H) / (κ : ℝ) := by rfl

/-- `obsBeta` is nonnegative when `0 ≤ ρ b ≤ 1` for all `b`. -/
theorem obsBeta_nonneg {B : Type*} [Fintype B] [Nonempty B] {ρ : B → ℝ} (H κ : ℕ)
    (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1) : 0 ≤ obsBeta ρ H κ := by
  rw [obsBeta_def]
  have b₀ := Classical.arbitrary B
  have hq := localRate_nonneg H (hρ b₀).1 (hρ b₀).2
  exact div_nonneg ((by linarith : 0 ≤ 1 + localRate (ρ b₀) H).trans
    (Finset.le_sup' (fun b ↦ 1 + localRate (ρ b) H) (Finset.mem_univ b₀))) (Nat.cast_nonneg κ)

/-- `obsBeta` is strictly positive when `0 ≤ ρ b ≤ 1` for all `b` and `0 < κ`. -/
theorem obsBeta_pos {B : Type*} [Fintype B] [Nonempty B] {ρ : B → ℝ} (H : ℕ) {κ : ℕ}
    (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1) (hκ : 0 < κ) : 0 < obsBeta ρ H κ := by
  rw [obsBeta_def]
  have b₀ := Classical.arbitrary B
  have hq := localRate_nonneg H (hρ b₀).1 (hρ b₀).2
  exact div_pos ((by linarith : 0 < 1 + localRate (ρ b₀) H).trans_le
    (Finset.le_sup' (fun b ↦ 1 + localRate (ρ b) H) (Finset.mem_univ b₀))) (Nat.cast_pos.mpr hκ)

private lemma sum_one_add_localRate_mul_le {B : Type*} [Fintype B] [Nonempty B]
    (ρ : B → ℝ) (H κ : ℕ) {r : B → ℝ} (hr : ∀ b, 0 ≤ r b) :
    (∑ b : B, (1 + localRate (ρ b) H) * r b) / (κ : ℝ) ≤ obsBeta ρ H κ * ∑ b : B, r b := by
  let Msup := Finset.univ.sup' Finset.univ_nonempty fun b ↦ 1 + localRate (ρ b) H
  have hsum : ∑ b : B, (1 + localRate (ρ b) H) * r b ≤ Msup * ∑ b : B, r b := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun b' ↦ 1 + localRate (ρ b') H) (Finset.mem_univ b)) (hr b)
  calc (∑ b : B, (1 + localRate (ρ b) H) * r b) / (κ : ℝ)
      ≤ (Msup * ∑ b : B, r b) / (κ : ℝ) := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg κ)
    _ = obsBeta ρ H κ * ∑ b : B, r b := by rw [obsBeta_def, div_mul_eq_mul_div]

/-- Observable-radius weight `ω₀ := 2 β₀ / γ` (`eq:observableconstants`). -/
noncomputable def obsOmega {B : Type*} [Fintype B] [Nonempty B]
    (d : B → ℕ) (p : ℝ) (ρ : B → ℝ) (H κ : ℕ) : ℝ := 2 * obsBeta ρ H κ / radiusRate d p

/-- Definitional expansion of `obsOmega`. -/
theorem obsOmega_def {B : Type*} [Fintype B] [Nonempty B]
    (d : B → ℕ) (p : ℝ) (ρ : B → ℝ) (H κ : ℕ) :
    obsOmega d p ρ H κ = 2 * obsBeta ρ H κ / radiusRate d p := by rfl

/-- `obsOmega` is nonnegative when `0 ≤ p` and `0 ≤ ρ b ≤ 1`. -/
theorem obsOmega_nonneg {B : Type*} [Fintype B] [Nonempty B] (d : B → ℕ) {p : ℝ} {ρ : B → ℝ}
    (H κ : ℕ) (hp : 0 ≤ p) (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1) : 0 ≤ obsOmega d p ρ H κ := by
  rw [obsOmega_def]
  exact div_nonneg (mul_nonneg (by norm_num) (obsBeta_nonneg H κ hρ)) (radiusRate_nonneg d hp)

/-- `obsOmega` is strictly positive under positive parameters. -/
theorem obsOmega_pos {B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ} (hd : ∀ b, 0 < d b)
    {p : ℝ} (hp : 0 < p) {ρ : B → ℝ} (H : ℕ) {κ : ℕ} (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1)
    (hκ : 0 < κ) : 0 < obsOmega d p ρ H κ := by
  rw [obsOmega_def]
  exact div_pos (mul_pos (by norm_num) (obsBeta_pos H hρ hκ)) (radiusRate_pos hd hp)

private lemma obsBeta_add_obsOmega_mul_one_sub {B : Type*} [Fintype B] [Nonempty B]
    {d : B → ℕ} (hd : ∀ b, 0 < d b) {p : ℝ} (hp : 0 < p) {ρ : B → ℝ} (H κ : ℕ)
    (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1) :
    (obsBeta ρ H κ + obsOmega d p ρ H κ) * (1 - radiusRate d p) ≤
      obsOmega d p ρ H κ * (1 - radiusRate d p / 2) := by
  have hγpos := radiusRate_pos hd hp
  have hmargin : obsOmega d p ρ H κ * (1 - radiusRate d p / 2) -
      (obsBeta ρ H κ + obsOmega d p ρ H κ) * (1 - radiusRate d p) =
      obsBeta ρ H κ * radiusRate d p := by
    rw [obsOmega_def]; have hγne : radiusRate d p ≠ 0 := hγpos.ne'; field_simp; ring
  linarith [mul_nonneg (obsBeta_nonneg H κ hρ) hγpos.le]

/-- Observable-radius joint contraction rate `τ₀ := min {α, γ / 2}`
(`eq:observableconstants`). -/
noncomputable def obsTau {B : Type*} [Fintype B] [Nonempty B]
    (d : B → ℕ) (p μ : ℝ) (ρ : B → ℝ) (H κ : ℕ) : ℝ :=
  min (descentRate μ ρ H κ) (radiusRate d p / 2)

/-- Definitional expansion of `obsTau`. -/
theorem obsTau_def {B : Type*} [Fintype B] [Nonempty B]
    (d : B → ℕ) (p μ : ℝ) (ρ : B → ℝ) (H κ : ℕ) :
    obsTau d p μ ρ H κ = min (descentRate μ ρ H κ) (radiusRate d p / 2) := by rfl

/-- `obsTau` is at most `descentRate μ ρ H κ`. -/
theorem obsTau_le_descentRate {B : Type*} [Fintype B] [Nonempty B]
    (d : B → ℕ) (p μ : ℝ) (ρ : B → ℝ) (H κ : ℕ) :
    obsTau d p μ ρ H κ ≤ descentRate μ ρ H κ := min_le_left _ _

/-- `obsTau` is at most `radiusRate d p / 2 = p / (2 d_max)`. -/
theorem obsTau_le_half_radiusRate {B : Type*} [Fintype B] [Nonempty B]
    (d : B → ℕ) (p μ : ℝ) (ρ : B → ℝ) (H κ : ℕ) :
    obsTau d p μ ρ H κ ≤ radiusRate d p / 2 := min_le_right _ _

/-- `obsTau` is strictly positive under the standing optimization and probe assumptions. -/
theorem obsTau_pos {B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ} (hd : ∀ b, 0 < d b)
    {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) {ρ : B → ℝ} {H κ : ℕ}
    (hρ : ∀ b, 0 < ρ b ∧ ρ b < 1) (hH : 0 < H) (hκ : 0 < κ) : 0 < obsTau d p μ ρ H κ := by
  rw [obsTau_def]
  exact lt_min (descentRate_pos hμ hρ hH hκ) (div_pos (radiusRate_pos hd hp) (by norm_num))

/-- `obsTau` is at most `1 / 2` (and hence `< 1`) when `p ≤ 1` and `∀ b, 0 < d b`. -/
theorem obsTau_le_half {B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ} (hd : ∀ b, 0 < d b)
    {p : ℝ} (hp1 : p ≤ 1) (μ : ℝ) (ρ : B → ℝ) (H κ : ℕ) : obsTau d p μ ρ H κ ≤ 1 / 2 :=
  (obsTau_le_half_radiusRate d p μ ρ H κ).trans
    (div_le_div_of_nonneg_right (radiusRate_le_one hd hp1) (by norm_num))

/-- Observable-radius joint potential `𝒲_k := Δ(x) + ω₀ Γ` (`eq:observableconstants`). -/
noncomputable def obsPotential {B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    (F : (∀ b, Fin (d b) → Bool) → ℝ) (p : ℝ) (ρ : B → ℝ) (M : ∀ b, Fin (d b) → ℝ)
    (H κ : ℕ) (x : ∀ b, Fin (d b) → Bool) (U : ∀ b, Finset (Fin (d b))) : ℝ :=
  gap F x + obsOmega d p ρ H κ * totalRadius M U

/-- Definitional expansion of `obsPotential`. -/
theorem obsPotential_def {B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    (F : (∀ b, Fin (d b) → Bool) → ℝ) (p : ℝ) (ρ : B → ℝ) (M : ∀ b, Fin (d b) → ℝ)
    (H κ : ℕ) (x : ∀ b, Fin (d b) → Bool) (U : ∀ b, Finset (Fin (d b))) :
    obsPotential F p ρ M H κ x U = gap F x + obsOmega d p ρ H κ * totalRadius M U := by rfl

/-- `obsPotential` is always nonnegative when `0 ≤ p`, `0 ≤ ρ b ≤ 1`, and `0 ≤ M b j`. -/
theorem obsPotential_nonneg {B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    (F : (∀ b, Fin (d b) → Bool) → ℝ) {p : ℝ} {ρ : B → ℝ} {M : ∀ b, Fin (d b) → ℝ}
    (H κ : ℕ) (hp : 0 ≤ p) (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1) (hM : ∀ b j, 0 ≤ M b j)
    (x : ∀ b, Fin (d b) → Bool) (U : ∀ b, Finset (Fin (d b))) :
    0 ≤ obsPotential F p ρ M H κ x U := by
  rw [obsPotential_def]
  exact add_nonneg (gap_nonneg F x)
    (mul_nonneg (obsOmega_nonneg d H κ hp hρ) (totalRadius_nonneg hM U))

/-- The objective gap `Δ(x)` is bounded above by `obsPotential` when parameters are
nonnegative. -/
theorem gap_le_obsPotential {B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    (F : (∀ b, Fin (d b) → Bool) → ℝ) {p : ℝ} {ρ : B → ℝ} {M : ∀ b, Fin (d b) → ℝ}
    (H κ : ℕ) (hp : 0 ≤ p) (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1) (hM : ∀ b j, 0 ≤ M b j)
    (x : ∀ b, Fin (d b) → Bool) (U : ∀ b, Finset (Fin (d b))) :
    gap F x ≤ obsPotential F p ρ M H κ x U := by
  rw [obsPotential_def]
  exact le_add_of_nonneg_right
    (mul_nonneg (obsOmega_nonneg d H κ hp hρ) (totalRadius_nonneg hM U))

private lemma integrable_theta_of_bounds {Ω B : Type*} {d : B → ℕ} {m_cal mΩ : MeasurableSpace Ω}
    (hm_cal : m_cal ≤ mΩ) {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {U_cal : Ω → ∀ b, Finset (Fin (d b))} {θhat_cal : Ω → ∀ b, Fin (d b) → ℝ}
    {ϑ M : ∀ b, Fin (d b) → ℝ} (hM : ∀ b j, 0 ≤ M b j)
    (hθ_sm : ∀ b j, StronglyMeasurable[m_cal] (fun ω ↦ θhat_cal ω b j))
    (hknown : ∀ᵐ ω ∂ℙ, ∀ b j, j ∉ U_cal ω b → θhat_cal ω b j = ϑ b j)
    (hbound : ∀ᵐ ω ∂ℙ, ∀ b j, j ∈ U_cal ω b → |θhat_cal ω b j - ϑ b j| ≤ M b j) :
    ∀ b j, Integrable (fun ω ↦ θhat_cal ω b j) ℙ := fun b j ↦ by
  refine Integrable.of_bound ((hθ_sm b j).mono hm_cal).aestronglyMeasurable (|ϑ b j| + M b j) ?_
  filter_upwards [hknown, hbound] with ω hkn hbd
  have herr : |θhat_cal ω b j - ϑ b j| ≤ M b j := by
    by_cases hj : j ∈ U_cal ω b
    · exact hbd b j hj
    · rw [hkn b j hj, sub_self, abs_zero]; exact hM b j
  rw [Real.norm_eq_abs]
  calc |θhat_cal ω b j| = |(θhat_cal ω b j - ϑ b j) + ϑ b j| := by ring_nf
    _ ≤ |θhat_cal ω b j - ϑ b j| + |ϑ b j| := abs_add_le _ _
    _ ≤ |ϑ b j| + M b j := by linarith

private lemma stronglyMeasurable_integrable_binaryLearnedCorrection {Ω B : Type*}
    {d : B → ℕ} {m_cal mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (Ψ : (∀ b, Fin (d b) → Bool) → ℝ) {θhat_cal : Ω → ∀ b, Fin (d b) → ℝ}
    (hθ_sm : ∀ b j, StronglyMeasurable[m_cal] (fun ω ↦ θhat_cal ω b j))
    (hθ_int : ∀ b j, Integrable (fun ω ↦ θhat_cal ω b j) ℙ) :
    ∀ b u y, StronglyMeasurable[m_cal] (fun ω ↦ binaryLearnedCorrection Ψ (θhat_cal ω) b u y) ∧
      Integrable (fun ω ↦ binaryLearnedCorrection Ψ (θhat_cal ω) b u y) ℙ := fun b u y ↦ by
  simp_rw [binaryLearnedCorrection_def]
  exact ⟨stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hθ_sm b j).mul stronglyMeasurable_const),
    (integrable_const _).add (integrable_finsetSum Finset.univ fun j _ ↦
      (hθ_int b j).mul_const _)⟩

/-- One-step conditional expected contraction of `obsPotential` (`cor:observable`) for any merge
protocol satisfying the `1 / κ` verified-gain bound (`0 < κ`), allowing optional post-proposal
verification reuse `U_next ⊆ U_cal ⊆ U_k`. -/
theorem observable_joint_step_of_merge_bound {Ω B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    {m m_cal mΩ : MeasurableSpace Ω} (hm_le : m ≤ m_cal) (hm_cal : m_cal ≤ mΩ)
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {F : (∀ b, Fin (d b) → Bool) → ℝ} {L : ∀ b, (Fin (d b) → Bool) → ℝ}
    {Ψ : (∀ b, Fin (d b) → Bool) → ℝ} {ϑ : ∀ b, Fin (d b) → ℝ} {c₀ : ℝ}
    (hd : ∀ b, 0 < d b) (hmodel : BinaryCoordModel F L Ψ ϑ c₀)
    {x xNext U_prop : Ω → ∀ b, Fin (d b) → Bool}
    {U_k U_cal U_next : Ω → ∀ b, Finset (Fin (d b))} {θhat_cal : Ω → ∀ b, Fin (d b) → ℝ}
    {M : ∀ b, Fin (d b) → ℝ} {p μ : ℝ} {ρ : B → ℝ} {H κ : ℕ}
    (hp0 : 0 < p) (hκ : 0 < κ) (hM : ∀ b j, 0 ≤ M b j)
    (hx : DiscreteMeasurable m x) (hxNext : DiscreteMeasurable mΩ xNext)
    (hUprop : DiscreteMeasurable mΩ U_prop) (hUk : DiscreteMeasurable m U_k)
    (hUcal : DiscreteMeasurable m_cal U_cal) (hUnext : DiscreteMeasurable mΩ U_next)
    (hθ_sm : ∀ b j, StronglyMeasurable[m_cal] (fun ω ↦ θhat_cal ω b j))
    (hsub_cal : ∀ᵐ ω ∂ℙ, ∀ b, U_cal ω b ⊆ U_k ω b)
    (hsub_next : ∀ᵐ ω ∂ℙ, ∀ b, U_next ω b ⊆ U_cal ω b)
    (hprobe : ∀ b, ∀ j : Fin (d b), ∀ᵐ ω ∂ℙ, j ∈ U_k ω b →
      p / ((U_k ω b).card : ℝ) ≤
        ℙ[(fun ω' ↦ if j ∈ U_k ω' b ∧ j ∉ U_cal ω' b then (1 : ℝ) else 0) | m] ω)
    (hknown : ∀ᵐ ω ∂ℙ, ∀ b j, j ∉ U_cal ω b → θhat_cal ω b j = ϑ b j)
    (hbound : ∀ᵐ ω ∂ℙ, ∀ b j, j ∈ U_cal ω b → |θhat_cal ω b j - ϑ b j| ≤ M b j)
    (hloc : CondLocalContraction (m := m_cal) ℙ L x U_prop
      (fun ω ↦ binaryLearnedCorrection Ψ (θhat_cal ω)) ρ H)
    (heb : ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x ω))
    (hmerge : ∀ᵐ ω ∂ℙ,
      (∑ b : B, verifiedGain F (x ω) b (U_prop ω b)) / (κ : ℝ) ≤ F (x ω) - F (xNext ω)) :
    ℙ[(fun ω ↦ obsPotential F p ρ M H κ (xNext ω) (U_next ω)) | m] ≤ᵐ[ℙ]
      fun ω ↦ (1 - obsTau d p μ ρ H κ) * obsPotential F p ρ M H κ (x ω) (U_k ω) := by
  have hm := hm_le.trans hm_cal
  have hθ_int := integrable_theta_of_bounds hm_cal hM hθ_sm hknown hbound
  have hRhat := stronglyMeasurable_integrable_binaryLearnedCorrection Ψ hθ_sm hθ_int
  have hδ : ∀ b : B, StronglyMeasurable[m_cal] (fun ω ↦ blockRadius (M b) (U_cal ω b)) ∧
      Integrable (fun ω ↦ blockRadius (M b) (U_cal ω b)) ℙ := fun b ↦
    ⟨hUcal.stronglyMeasurable_comp fun u ↦ blockRadius (M b) (u b),
      hUcal.integrable_comp hm_cal fun u ↦ blockRadius (M b) (u b)⟩
  have hunif : ∀ᵐ ω ∂ℙ, ∀ b u,
      |binaryLearnedCorrection Ψ (θhat_cal ω) b u (x ω) - exactCorrection F L b u (x ω)| ≤
        blockRadius (M b) (U_cal ω b) :=
    hknown.mp (hbound.mono fun ω hbd hkn b u ↦
      binaryLearnedCorrection_error_le hmodel (hkn b) (hbd b) (x ω) u)
  have hdrift := expected_drift_of_uniform_random hm_cal (discreteMeasurable_mono hm_le hx)
    hxNext hUprop hRhat hδ hunif hloc heb (Nat.cast_pos.mpr hκ) hmerge
  have hloc' := (condLocalContraction_iff _ _ _ _ _ _ _).mp hloc
  have hρ_le : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1 := fun b ↦ ⟨(hloc'.1 b).1.le, (hloc'.1 b).2.le⟩
  have hdrift_beta : ℙ[(fun ω ↦ gap F (xNext ω)) | m_cal] ≤ᵐ[ℙ]
      fun ω ↦ (1 - descentRate μ ρ H κ) * gap F (x ω) +
        obsBeta ρ H κ * totalRadius M (U_cal ω) := by
    filter_upwards [hdrift] with ω hω
    have hsum_le := sum_one_add_localRate_mul_le ρ H κ
      (r := fun b ↦ blockRadius (M b) (U_cal ω b)) (fun b ↦ blockRadius_nonneg (hM b) _)
    rw [descentRate_def]
    exact hω.trans (add_le_add le_rfl
      (hsum_le.trans_eq (congrArg (obsBeta ρ H κ * ·) (totalRadius_def M (U_cal ω)).symm)))
  have hgap_next_int := hxNext.integrable_comp (ℙ := ℙ) le_rfl (gap F)
  have hgap_k_sm := hx.stronglyMeasurable_comp (m := m) (gap F)
  have hgap_k_int := hx.integrable_comp (ℙ := ℙ) hm (gap F)
  have hRcal_int := hUcal.integrable_comp (ℙ := ℙ) hm_cal (totalRadius M)
  have hRnext_int := hUnext.integrable_comp (ℙ := ℙ) le_rfl (totalRadius M)
  have hce_tower : ℙ[(fun ω ↦ gap F (xNext ω)) | m] =ᵐ[ℙ]
      ℙ[ℙ[(fun ω ↦ gap F (xNext ω)) | m_cal] | m] := (condExp_condExp_of_le hm_le hm_cal).symm
  have hrhs_int : Integrable (fun ω ↦ (1 - descentRate μ ρ H κ) * gap F (x ω) +
      obsBeta ρ H κ * totalRadius M (U_cal ω)) ℙ :=
    (hgap_k_int.const_mul _).add (hRcal_int.const_mul _)
  have hce_gap_mono := condExp_mono (m := m) integrable_condExp hrhs_int hdrift_beta
  have hce_rhs_add : ℙ[(fun ω ↦ (1 - descentRate μ ρ H κ) * gap F (x ω) +
      obsBeta ρ H κ * totalRadius M (U_cal ω)) | m] =ᵐ[ℙ]
      ℙ[(fun ω ↦ (1 - descentRate μ ρ H κ) * gap F (x ω)) | m] +
        ℙ[(fun ω ↦ obsBeta ρ H κ * totalRadius M (U_cal ω)) | m] :=
    condExp_add (hgap_k_int.const_mul _) (hRcal_int.const_mul _) m
  have hce_rhs_smul1 : ℙ[(fun ω ↦ (1 - descentRate μ ρ H κ) * gap F (x ω)) | m] =ᵐ[ℙ]
      (1 - descentRate μ ρ H κ) • ℙ[(fun ω ↦ gap F (x ω)) | m] :=
    condExp_smul (1 - descentRate μ ρ H κ) (fun ω ↦ gap F (x ω)) m
  have hce_rhs_smul2 : ℙ[(fun ω ↦ obsBeta ρ H κ * totalRadius M (U_cal ω)) | m] =ᵐ[ℙ]
      obsBeta ρ H κ • ℙ[(fun ω ↦ totalRadius M (U_cal ω)) | m] :=
    condExp_smul (obsBeta ρ H κ) (fun ω ↦ totalRadius M (U_cal ω)) m
  have hce_gapk := condExp_of_stronglyMeasurable hm hgap_k_sm hgap_k_int
  have hrad_cal := condExp_totalRadius_le hm hp0.le hM hUk
    (discreteMeasurable_mono hm_cal hUcal) hsub_cal hprobe
  have hrad_next := condExp_mono (m := m) hRnext_int hRcal_int
    (hsub_next.mono fun ω hω ↦ totalRadius_mono hM hω)
  have hce_pot_add : ℙ[(fun ω ↦ obsPotential F p ρ M H κ (xNext ω) (U_next ω)) | m] =ᵐ[ℙ]
      ℙ[(fun ω ↦ gap F (xNext ω)) | m] +
        ℙ[(fun ω ↦ obsOmega d p ρ H κ * totalRadius M (U_next ω)) | m] := by
    simp_rw [obsPotential_def]; exact condExp_add hgap_next_int (hRnext_int.const_mul _) m
  have hce_pot_smul : ℙ[(fun ω ↦ obsOmega d p ρ H κ * totalRadius M (U_next ω)) | m] =ᵐ[ℙ]
      obsOmega d p ρ H κ • ℙ[(fun ω ↦ totalRadius M (U_next ω)) | m] :=
    condExp_smul (obsOmega d p ρ H κ) (fun ω ↦ totalRadius M (U_next ω)) m
  have hω_nn := obsOmega_nonneg d H κ hp0.le hρ_le
  have hβ_nn := obsBeta_nonneg H κ hρ_le
  have hmargin := obsBeta_add_obsOmega_mul_one_sub hd hp0 H κ hρ_le
  filter_upwards [hce_pot_add, hce_pot_smul, hce_tower, hce_gap_mono, hce_rhs_add,
    hce_rhs_smul1, hce_rhs_smul2, hrad_cal, hrad_next]
    with ω hpot_add hpot_smul htw hgapm hrhsadd hsm1 hsm2 hrcal hrnext
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpot_add hpot_smul hrhsadd hsm1 hsm2
  have hgap_le : ℙ[(fun ω' ↦ gap F (xNext ω')) | m] ω ≤ (1 - descentRate μ ρ H κ) * gap F (x ω) +
      obsBeta ρ H κ * ℙ[(fun ω' ↦ totalRadius M (U_cal ω')) | m] ω := by
    rw [htw]; refine hgapm.trans_eq ?_; rw [hrhsadd, hsm1, hsm2, hce_gapk]
  have hrad_le := mul_le_mul_of_nonneg_left hrnext hω_nn
  have hcomb_rad := mul_le_mul_of_nonneg_left hrcal (add_nonneg hβ_nn hω_nn)
  have htau_gap := mul_le_mul_of_nonneg_right
    (sub_le_sub_left (obsTau_le_descentRate d p μ ρ H κ) 1) (gap_nonneg F (x ω))
  have htau_rad : obsOmega d p ρ H κ * (1 - radiusRate d p / 2) * totalRadius M (U_k ω) ≤
      obsOmega d p ρ H κ * (1 - obsTau d p μ ρ H κ) * totalRadius M (U_k ω) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (obsTau_le_half_radiusRate d p μ ρ H κ) 1) hω_nn)
      (totalRadius_nonneg hM (U_k ω))
  have hrad_fin :
      (obsBeta ρ H κ + obsOmega d p ρ H κ) * ((1 - radiusRate d p) * totalRadius M (U_k ω)) ≤
        (1 - obsTau d p μ ρ H κ) * (obsOmega d p ρ H κ * totalRadius M (U_k ω)) := by
    calc (obsBeta ρ H κ + obsOmega d p ρ H κ) * ((1 - radiusRate d p) * totalRadius M (U_k ω))
        = ((obsBeta ρ H κ + obsOmega d p ρ H κ) * (1 - radiusRate d p)) *
            totalRadius M (U_k ω) := by ring
      _ ≤ (obsOmega d p ρ H κ * (1 - radiusRate d p / 2)) * totalRadius M (U_k ω) :=
          mul_le_mul_of_nonneg_right hmargin (totalRadius_nonneg hM (U_k ω))
      _ ≤ obsOmega d p ρ H κ * (1 - obsTau d p μ ρ H κ) * totalRadius M (U_k ω) := htau_rad
      _ = (1 - obsTau d p μ ρ H κ) * (obsOmega d p ρ H κ * totalRadius M (U_k ω)) := by ring
  calc ℙ[(fun ω' ↦ obsPotential F p ρ M H κ (xNext ω') (U_next ω')) | m] ω
      = ℙ[(fun ω' ↦ gap F (xNext ω')) | m] ω +
          obsOmega d p ρ H κ * ℙ[(fun ω' ↦ totalRadius M (U_next ω')) | m] ω := by
        rw [hpot_add, hpot_smul]
    _ ≤ (1 - descentRate μ ρ H κ) * gap F (x ω) + (obsBeta ρ H κ + obsOmega d p ρ H κ) *
          ℙ[(fun ω' ↦ totalRadius M (U_cal ω')) | m] ω := by linarith
    _ ≤ (1 - obsTau d p μ ρ H κ) * gap F (x ω) +
          (1 - obsTau d p μ ρ H κ) * (obsOmega d p ρ H κ * totalRadius M (U_k ω)) :=
        add_le_add htau_gap (hcomb_rad.trans hrad_fin)
    _ = (1 - obsTau d p μ ρ H κ) * obsPotential F p ρ M H κ (x ω) (U_k ω) := by
        rw [obsPotential_def]; ring

/-- One-step conditional expected contraction of `obsPotential` under Algorithm 1
(`bestColorMerge`, `cor:observable`). -/
theorem observable_joint_step {Ω B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    {m m_cal mΩ : MeasurableSpace Ω} (hm_le : m ≤ m_cal) (hm_cal : m_cal ≤ mΩ)
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ] {A : Type*} [Fintype A]
    {F : (∀ b, Fin (d b) → Bool) → ℝ} {L : ∀ b, (Fin (d b) → Bool) → ℝ}
    {Ψ : (∀ b, Fin (d b) → Bool) → ℝ} {ϑ : ∀ b, Fin (d b) → ℝ} {c₀ : ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, Fin (d b) → Bool) → ℝ} {κ : ℕ}
    (hd : ∀ b, 0 < d b) (hmodel : BinaryCoordModel F L Ψ ϑ c₀) (hF : IsFactorDecomp F N ℓ)
    (χ : (depGraph N).Coloring (Fin κ)) {x xNext U_prop : Ω → ∀ b, Fin (d b) → Bool}
    {U_k U_cal U_next : Ω → ∀ b, Finset (Fin (d b))} {θhat_cal : Ω → ∀ b, Fin (d b) → ℝ}
    {M : ∀ b, Fin (d b) → ℝ} {p μ : ℝ} {ρ : B → ℝ} {H : ℕ} (hp0 : 0 < p)
    (hM : ∀ b j, 0 ≤ M b j) (hx : DiscreteMeasurable m x) (hxNext : DiscreteMeasurable mΩ xNext)
    (hUprop : DiscreteMeasurable mΩ U_prop) (hUk : DiscreteMeasurable m U_k)
    (hUcal : DiscreteMeasurable m_cal U_cal) (hUnext : DiscreteMeasurable mΩ U_next)
    (hθ_sm : ∀ b j, StronglyMeasurable[m_cal] (fun ω ↦ θhat_cal ω b j))
    (hsub_cal : ∀ᵐ ω ∂ℙ, ∀ b, U_cal ω b ⊆ U_k ω b)
    (hsub_next : ∀ᵐ ω ∂ℙ, ∀ b, U_next ω b ⊆ U_cal ω b)
    (hprobe : ∀ b, ∀ j : Fin (d b), ∀ᵐ ω ∂ℙ, j ∈ U_k ω b →
      p / ((U_k ω b).card : ℝ) ≤
        ℙ[(fun ω' ↦ if j ∈ U_k ω' b ∧ j ∉ U_cal ω' b then (1 : ℝ) else 0) | m] ω)
    (hknown : ∀ᵐ ω ∂ℙ, ∀ b j, j ∉ U_cal ω b → θhat_cal ω b j = ϑ b j)
    (hbound : ∀ᵐ ω ∂ℙ, ∀ b j, j ∈ U_cal ω b → |θhat_cal ω b j - ϑ b j| ≤ M b j)
    (hloc : CondLocalContraction (m := m_cal) ℙ L x U_prop
      (fun ω ↦ binaryLearnedCorrection Ψ (θhat_cal ω)) ρ H)
    (heb : ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x ω))
    (hnext : ∀ᵐ ω ∂ℙ, xNext ω = bestColorMerge F χ (x ω) (U_prop ω)) :
    ℙ[(fun ω ↦ obsPotential F p ρ M H κ (xNext ω) (U_next ω)) | m] ≤ᵐ[ℙ]
      fun ω ↦ (1 - obsTau d p μ ρ H κ) * obsPotential F p ρ M H κ (x ω) (U_k ω) :=
  observable_joint_step_of_merge_bound hm_le hm_cal hd hmodel hp0
    (Fin.pos (χ (Classical.arbitrary B))) hM hx hxNext hUprop hUk hUcal hUnext hθ_sm
    hsub_cal hsub_next hprobe hknown hbound hloc heb
    (hnext.mono fun ω hω ↦ by rw [hω]; exact bestColorMerge_gain_ge_avg hF χ (x ω) (U_prop ω))

private lemma discreteMeasurable_next_lt {Ω Y : Type*} {mΩ : MeasurableSpace Ω}
    {ℋ : Filtration ℕ mΩ} {f : ℕ → Ω → Y} {K k : ℕ}
    (hf : ∀ j < K, DiscreteMeasurable (ℋ j) (f j)) (hfK : DiscreteMeasurable mΩ (f K))
    (hk : k < K) : DiscreteMeasurable mΩ (f (k + 1)) := by
  by_cases hk1 : k + 1 < K
  · exact discreteMeasurable_mono (ℋ.le (k + 1)) (hf (k + 1) hk1)
  · exact (by omega : k + 1 = K) ▸ hfK

/-- Multi-epoch observable-radius joint contraction (`cor:observable`) for any merge
protocol satisfying the `1 / κ` verified-gain bound (`0 < κ`), including optional
verification reuse `U (k + 1) ⊆ U_cal k ⊆ U k`. -/
theorem observable_joint_rate_of_merge_bound {Ω B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) (ℋ_cal : ℕ → MeasurableSpace Ω)
    {F : (∀ b, Fin (d b) → Bool) → ℝ} {L : ∀ b, (Fin (d b) → Bool) → ℝ}
    {Ψ : (∀ b, Fin (d b) → Bool) → ℝ} {ϑ : ∀ b, Fin (d b) → ℝ} {c₀ : ℝ}
    (hd : ∀ b, 0 < d b) (hmodel : BinaryCoordModel F L Ψ ϑ c₀)
    {x U_prop : ℕ → Ω → ∀ b, Fin (d b) → Bool} {U U_cal : ℕ → Ω → ∀ b, Finset (Fin (d b))}
    {θhat_cal : ℕ → Ω → ∀ b, Fin (d b) → ℝ} {M : ∀ b, Fin (d b) → ℝ} {p μ : ℝ}
    {ρ : B → ℝ} {H κ K : ℕ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hκ : 0 < κ) (hM : ∀ b j, 0 ≤ M b j)
    (hℋ_le : ∀ k < K, ℋ k ≤ ℋ_cal k) (hℋ_cal : ∀ k < K, ℋ_cal k ≤ ℋ (k + 1))
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hUprop : ∀ k < K, DiscreteMeasurable mΩ (U_prop k))
    (hU : ∀ k < K, DiscreteMeasurable (ℋ k) (U k)) (hUK : DiscreteMeasurable mΩ (U K))
    (hUcal : ∀ k < K, DiscreteMeasurable (ℋ_cal k) (U_cal k))
    (hθ_sm : ∀ k < K, ∀ b j, StronglyMeasurable[ℋ_cal k] (fun ω ↦ θhat_cal k ω b j))
    (hsub_cal : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b, U_cal k ω b ⊆ U k ω b)
    (hsub_next : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b, U (k + 1) ω b ⊆ U_cal k ω b)
    (hprobe : ∀ k < K, ∀ b, ∀ j : Fin (d b), ∀ᵐ ω ∂ℙ, j ∈ U k ω b →
      p / ((U k ω b).card : ℝ) ≤
        ℙ[(fun ω' ↦ if j ∈ U k ω' b ∧ j ∉ U_cal k ω' b then (1 : ℝ) else 0) | ℋ k] ω)
    (hknown : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b j, j ∉ U_cal k ω b → θhat_cal k ω b j = ϑ b j)
    (hbound : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b j, j ∈ U_cal k ω b → |θhat_cal k ω b j - ϑ b j| ≤ M b j)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ_cal k) ℙ L (x k) (U_prop k)
      (fun ω ↦ binaryLearnedCorrection Ψ (θhat_cal k ω)) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω))
    (hmerge : ∀ k < K, ∀ᵐ ω ∂ℙ,
      (∑ b : B, verifiedGain F (x k ω) b (U_prop k ω b)) / (κ : ℝ) ≤
        F (x k ω) - F (x (k + 1) ω)) :
    ∫ ω, obsPotential F p ρ M H κ (x K ω) (U K ω) ∂ℙ ≤
      (1 - obsTau d p μ ρ H κ) ^ K * ∫ ω, obsPotential F p ρ M H κ (x 0 ω) (U 0 ω) ∂ℙ := by
  have hstep : ∀ k < K, ∫ ω, obsPotential F p ρ M H κ (x (k + 1) ω) (U (k + 1) ω) ∂ℙ ≤
      (1 - obsTau d p μ ρ H κ) * ∫ ω, obsPotential F p ρ M H κ (x k ω) (U k ω) ∂ℙ := fun k hk ↦ by
    have hcond := observable_joint_step_of_merge_bound (hℋ_le k hk)
      ((hℋ_cal k hk).trans (ℋ.le (k + 1))) hd hmodel hp0 hκ hM (hx k hk)
      (discreteMeasurable_next_lt hx hxK hk) (hUprop k hk) (hU k hk) (hUcal k hk)
      (discreteMeasurable_next_lt hU hUK hk) (hθ_sm k hk) (hsub_cal k hk) (hsub_next k hk)
      (hprobe k hk) (hknown k hk) (hbound k hk) (hloc k hk) (heb k hk) (hmerge k hk)
    have hpot_int := (discreteMeasurable_prod (hx k hk) (hU k hk)).integrable_comp
      (ℙ := ℙ) (ℋ.le k) fun q ↦ obsPotential F p ρ M H κ q.1 q.2
    have hm := integral_mono_ae integrable_condExp (hpot_int.const_mul (1 - obsTau d p μ ρ H κ))
      hcond
    rwa [integral_condExp (ℋ.le k), integral_const_mul] at hm
  have hnonneg : 0 ≤ 1 - obsTau d p μ ρ H κ := by
    have hle := obsTau_le_half hd hp1 μ ρ H κ; linarith
  have hmain : ∀ k ≤ K, ∫ ω, obsPotential F p ρ M H κ (x k ω) (U k ω) ∂ℙ ≤
      (1 - obsTau d p μ ρ H κ) ^ k * ∫ ω, obsPotential F p ρ M H κ (x 0 ω) (U 0 ω) ∂ℙ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk)) hnonneg
      rw [← mul_assoc, ← pow_succ'] at hmul; exact (hstep k hk).trans hmul
  exact hmain K le_rfl

/-- Corollary 12 (`cor:observable`): multi-epoch observable-radius joint contraction for
Algorithm 1 (`bestColorMerge`), supporting both dedicated calibration and verification reuse. -/
theorem observable_joint_rate {Ω B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) (ℋ_cal : ℕ → MeasurableSpace Ω) {A : Type*} [Fintype A]
    {F : (∀ b, Fin (d b) → Bool) → ℝ} {L : ∀ b, (Fin (d b) → Bool) → ℝ}
    {Ψ : (∀ b, Fin (d b) → Bool) → ℝ} {ϑ : ∀ b, Fin (d b) → ℝ} {c₀ : ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, Fin (d b) → Bool) → ℝ} {κ : ℕ}
    (hd : ∀ b, 0 < d b) (hmodel : BinaryCoordModel F L Ψ ϑ c₀) (hF : IsFactorDecomp F N ℓ)
    (χ : (depGraph N).Coloring (Fin κ)) {x U_prop : ℕ → Ω → ∀ b, Fin (d b) → Bool}
    {U U_cal : ℕ → Ω → ∀ b, Finset (Fin (d b))} {θhat_cal : ℕ → Ω → ∀ b, Fin (d b) → ℝ}
    {M : ∀ b, Fin (d b) → ℝ} {p μ : ℝ} {ρ : B → ℝ} {H K : ℕ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hM : ∀ b j, 0 ≤ M b j) (hℋ_le : ∀ k < K, ℋ k ≤ ℋ_cal k)
    (hℋ_cal : ∀ k < K, ℋ_cal k ≤ ℋ (k + 1)) (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k))
    (hxK : DiscreteMeasurable mΩ (x K)) (hUprop : ∀ k < K, DiscreteMeasurable mΩ (U_prop k))
    (hU : ∀ k < K, DiscreteMeasurable (ℋ k) (U k)) (hUK : DiscreteMeasurable mΩ (U K))
    (hUcal : ∀ k < K, DiscreteMeasurable (ℋ_cal k) (U_cal k))
    (hθ_sm : ∀ k < K, ∀ b j, StronglyMeasurable[ℋ_cal k] (fun ω ↦ θhat_cal k ω b j))
    (hsub_cal : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b, U_cal k ω b ⊆ U k ω b)
    (hsub_next : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b, U (k + 1) ω b ⊆ U_cal k ω b)
    (hprobe : ∀ k < K, ∀ b, ∀ j : Fin (d b), ∀ᵐ ω ∂ℙ, j ∈ U k ω b →
      p / ((U k ω b).card : ℝ) ≤
        ℙ[(fun ω' ↦ if j ∈ U k ω' b ∧ j ∉ U_cal k ω' b then (1 : ℝ) else 0) | ℋ k] ω)
    (hknown : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b j, j ∉ U_cal k ω b → θhat_cal k ω b j = ϑ b j)
    (hbound : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b j, j ∈ U_cal k ω b → |θhat_cal k ω b j - ϑ b j| ≤ M b j)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ_cal k) ℙ L (x k) (U_prop k)
      (fun ω ↦ binaryLearnedCorrection Ψ (θhat_cal k ω)) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω))
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ, x (k + 1) ω = bestColorMerge F χ (x k ω) (U_prop k ω)) :
    ∫ ω, obsPotential F p ρ M H κ (x K ω) (U K ω) ∂ℙ ≤
      (1 - obsTau d p μ ρ H κ) ^ K * ∫ ω, obsPotential F p ρ M H κ (x 0 ω) (U 0 ω) ∂ℙ :=
  observable_joint_rate_of_merge_bound ℋ ℋ_cal hd hmodel hp0 hp1
    (Fin.pos (χ (Classical.arbitrary B))) hM hℋ_le hℋ_cal hx hxK hUprop hU hUK hUcal hθ_sm
    hsub_cal hsub_next hprobe hknown hbound hloc heb fun k hk ↦ (hnext k hk).mono fun ω hω ↦ by
      rw [hω]; exact bestColorMerge_gain_ge_avg hF χ (x k ω) (U_prop k ω)

/-- Deterministic-start specialization of Corollary 12 (`cor:observable`):
`𝔼[𝒲_K] ≤ (1 - τ₀)^K 𝒲₀`. -/
theorem observable_joint_rate_det {Ω B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) (ℋ_cal : ℕ → MeasurableSpace Ω) {A : Type*} [Fintype A]
    {F : (∀ b, Fin (d b) → Bool) → ℝ} {L : ∀ b, (Fin (d b) → Bool) → ℝ}
    {Ψ : (∀ b, Fin (d b) → Bool) → ℝ} {ϑ : ∀ b, Fin (d b) → ℝ} {c₀ : ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, Fin (d b) → Bool) → ℝ} {κ : ℕ}
    (hd : ∀ b, 0 < d b) (hmodel : BinaryCoordModel F L Ψ ϑ c₀) (hF : IsFactorDecomp F N ℓ)
    (χ : (depGraph N).Coloring (Fin κ)) {x U_prop : ℕ → Ω → ∀ b, Fin (d b) → Bool}
    {U U_cal : ℕ → Ω → ∀ b, Finset (Fin (d b))} {θhat_cal : ℕ → Ω → ∀ b, Fin (d b) → ℝ}
    {M : ∀ b, Fin (d b) → ℝ} {p μ : ℝ} {ρ : B → ℝ} {H K : ℕ}
    (x₀ : ∀ b, Fin (d b) → Bool) (U₀ : ∀ b, Finset (Fin (d b)))
    (hx0 : ∀ ω, x 0 ω = x₀) (hU0 : ∀ ω, U 0 ω = U₀) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hM : ∀ b j, 0 ≤ M b j) (hℋ_le : ∀ k < K, ℋ k ≤ ℋ_cal k)
    (hℋ_cal : ∀ k < K, ℋ_cal k ≤ ℋ (k + 1)) (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k))
    (hxK : DiscreteMeasurable mΩ (x K)) (hUprop : ∀ k < K, DiscreteMeasurable mΩ (U_prop k))
    (hU : ∀ k < K, DiscreteMeasurable (ℋ k) (U k)) (hUK : DiscreteMeasurable mΩ (U K))
    (hUcal : ∀ k < K, DiscreteMeasurable (ℋ_cal k) (U_cal k))
    (hθ_sm : ∀ k < K, ∀ b j, StronglyMeasurable[ℋ_cal k] (fun ω ↦ θhat_cal k ω b j))
    (hsub_cal : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b, U_cal k ω b ⊆ U k ω b)
    (hsub_next : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b, U (k + 1) ω b ⊆ U_cal k ω b)
    (hprobe : ∀ k < K, ∀ b, ∀ j : Fin (d b), ∀ᵐ ω ∂ℙ, j ∈ U k ω b →
      p / ((U k ω b).card : ℝ) ≤
        ℙ[(fun ω' ↦ if j ∈ U k ω' b ∧ j ∉ U_cal k ω' b then (1 : ℝ) else 0) | ℋ k] ω)
    (hknown : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b j, j ∉ U_cal k ω b → θhat_cal k ω b j = ϑ b j)
    (hbound : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b j, j ∈ U_cal k ω b → |θhat_cal k ω b j - ϑ b j| ≤ M b j)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ_cal k) ℙ L (x k) (U_prop k)
      (fun ω ↦ binaryLearnedCorrection Ψ (θhat_cal k ω)) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω))
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ, x (k + 1) ω = bestColorMerge F χ (x k ω) (U_prop k ω)) :
    ∫ ω, obsPotential F p ρ M H κ (x K ω) (U K ω) ∂ℙ ≤
      (1 - obsTau d p μ ρ H κ) ^ K * obsPotential F p ρ M H κ x₀ U₀ := by
  have hrate := observable_joint_rate ℋ ℋ_cal hd hmodel hF χ hp0 hp1 hM hℋ_le hℋ_cal hx hxK
    hUprop hU hUK hUcal hθ_sm hsub_cal hsub_next hprobe hknown hbound hloc heb hnext
  have h0 :
      ∫ ω, obsPotential F p ρ M H κ (x 0 ω) (U 0 ω) ∂ℙ = obsPotential F p ρ M H κ x₀ U₀ := by
    simp_rw [hx0, hU0, integral_const, probReal_univ, one_smul]
  rwa [h0] at hrate

/-- Modeled acquisition-cost bound (`dev:eq:learncost`):
`𝔼[T_K] ≤ K(C + cH) + v[1 + mK + min {d_tot, m p K}]`. -/
theorem expected_learn_cost_le {Ω B : Type*} [Fintype B] {d : B → ℕ}
    {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {totalCost : ℕ → Ω → ℝ} {queries : ℕ → Ω → ℕ} {c C v p : ℝ} {H K : ℕ} (hv : 0 ≤ v)
    (htot_int : Integrable (totalCost K) ℙ)
    (hq_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range K, (queries k ω : ℝ)) ℙ)
    (hcost : ∀ᵐ ω ∂ℙ, totalCost K ω ≤ (K : ℝ) * (C + c * (H : ℝ)) +
      v * (1 + (Fintype.card B : ℝ) * (K : ℝ) + ∑ k ∈ Finset.range K, (queries k ω : ℝ)))
    (hq_exp : ∫ ω, (∑ k ∈ Finset.range K, (queries k ω : ℝ)) ∂ℙ ≤
      min (totalBlockDim d : ℝ) ((Fintype.card B : ℝ) * p * (K : ℝ))) :
    ∫ ω, totalCost K ω ∂ℙ ≤ (K : ℝ) * (C + c * (H : ℝ)) +
      v * (1 + (Fintype.card B : ℝ) * (K : ℝ) +
        min (totalBlockDim d : ℝ) ((Fintype.card B : ℝ) * p * (K : ℝ))) := by
  let fixed : ℝ := (K : ℝ) * (C + c * (H : ℝ)) + v * (1 + (Fintype.card B : ℝ) * (K : ℝ))
  have hrhs_eq : (fun ω ↦ (K : ℝ) * (C + c * (H : ℝ)) +
      v * (1 + (Fintype.card B : ℝ) * (K : ℝ) + ∑ k ∈ Finset.range K, (queries k ω : ℝ))) =
      fun ω ↦ fixed + v * ∑ k ∈ Finset.range K, (queries k ω : ℝ) := by
    ext ω; dsimp only [fixed]; ring
  have hrhs_int : Integrable (fun ω ↦ fixed + v * ∑ k ∈ Finset.range K, (queries k ω : ℝ)) ℙ :=
    (integrable_const fixed).add (hq_int.const_mul v)
  have hmono := integral_mono_ae htot_int hrhs_int
    (hcost.mono fun ω hω ↦ hω.trans_eq (congrFun hrhs_eq ω))
  rw [integral_add (integrable_const fixed) (hq_int.const_mul v), integral_const, probReal_univ,
    one_smul, integral_const_mul] at hmono
  calc ∫ ω, totalCost K ω ∂ℙ
      ≤ fixed + v * ∫ ω, (∑ k ∈ Finset.range K, (queries k ω : ℝ)) ∂ℙ := hmono
    _ ≤ fixed + v * min (totalBlockDim d : ℝ) ((Fintype.card B : ℝ) * p * (K : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_exp hv)
    _ = (K : ℝ) * (C + c * (H : ℝ)) + v * (1 + (Fintype.card B : ℝ) * (K : ℝ) +
          min (totalBlockDim d : ℝ) ((Fintype.card B : ℝ) * p * (K : ℝ))) := by
        dsimp only [fixed]; ring

/-- Sufficient horizon `K := ⌈τ₀⁻¹ log(𝒲₀ / ε)⌉` (`sec:certificate`, lines 470–473). -/
noncomputable def obsSuffEpochs (τ₀ W₀ ε : ℝ) : ℕ := Nat.ceil (τ₀⁻¹ * Real.log (W₀ / ε))

/-- Definitional expansion of `obsSuffEpochs`. -/
theorem obsSuffEpochs_def (τ₀ W₀ ε : ℝ) :
    obsSuffEpochs τ₀ W₀ ε = Nat.ceil (τ₀⁻¹ * Real.log (W₀ / ε)) := by rfl

/-- Geometric decay guarantee `(1 - τ₀)^{obsSuffEpochs τ₀ W₀ ε} W₀ ≤ ε` when `0 < τ₀ ≤ 1`
and `0 < ε < W₀`. -/
theorem one_sub_pow_mul_le_of_obsSuffEpochs {τ₀ W₀ ε : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ ≤ 1)
    (hε : 0 < ε) (hεW : ε < W₀) : (1 - τ₀) ^ obsSuffEpochs τ₀ W₀ ε * W₀ ≤ ε := by
  have hW₀ := hε.trans hεW
  have hceil : τ₀⁻¹ * Real.log (W₀ / ε) ≤ (obsSuffEpochs τ₀ W₀ ε : ℝ) := by
    rw [obsSuffEpochs_def]; exact Nat.le_ceil _
  have hmul : Real.log (W₀ / ε) ≤ τ₀ * (obsSuffEpochs τ₀ W₀ ε : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hceil hτ₀.le
    have hid : τ₀ * (τ₀⁻¹ * Real.log (W₀ / ε)) = Real.log (W₀ / ε) := by field_simp
    rwa [hid] at h
  have hneg : -τ₀ * (obsSuffEpochs τ₀ W₀ ε : ℝ) ≤ Real.log (ε / W₀) := by
    rw [Real.log_div hW₀.ne' hε.ne'] at hmul; rw [Real.log_div hε.ne' hW₀.ne']; linarith
  have hexp : Real.exp (-τ₀ * (obsSuffEpochs τ₀ W₀ ε : ℝ)) ≤ ε / W₀ :=
    (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (div_pos hε hW₀))
  calc (1 - τ₀) ^ obsSuffEpochs τ₀ W₀ ε * W₀
      ≤ Real.exp (-τ₀ * (obsSuffEpochs τ₀ W₀ ε : ℝ)) * W₀ :=
        one_sub_pow_mul_le_exp_neg_mul hτ₁ hW₀.le _
    _ ≤ (ε / W₀) * W₀ := mul_le_mul_of_nonneg_right hexp hW₀.le
    _ = ε := div_mul_cancel₀ ε hW₀.ne'

/-- Fixed-horizon expected-gap guarantee (`sec:certificate`, lines 469–473): at
`K = obsSuffEpochs (obsTau d p μ ρ H κ) (obsPotential F p ρ M H κ x₀ U₀) ε`, Corollary 12
implies `𝔼[Δ(x^K)] ≤ ε`. -/
theorem expected_gap_obsSuffEpochs_le {Ω B : Type*} [Fintype B] [Nonempty B] {d : B → ℕ}
    {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) (ℋ_cal : ℕ → MeasurableSpace Ω) {A : Type*} [Fintype A]
    {F : (∀ b, Fin (d b) → Bool) → ℝ} {L : ∀ b, (Fin (d b) → Bool) → ℝ}
    {Ψ : (∀ b, Fin (d b) → Bool) → ℝ} {ϑ : ∀ b, Fin (d b) → ℝ} {c₀ : ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, Fin (d b) → Bool) → ℝ} {κ : ℕ}
    (hd : ∀ b, 0 < d b) (hmodel : BinaryCoordModel F L Ψ ϑ c₀) (hF : IsFactorDecomp F N ℓ)
    (χ : (depGraph N).Coloring (Fin κ)) {x U_prop : ℕ → Ω → ∀ b, Fin (d b) → Bool}
    {U U_cal : ℕ → Ω → ∀ b, Finset (Fin (d b))} {θhat_cal : ℕ → Ω → ∀ b, Fin (d b) → ℝ}
    {M : ∀ b, Fin (d b) → ℝ} {p μ : ℝ} {ρ : B → ℝ} {H K : ℕ} {ε : ℝ}
    (x₀ : ∀ b, Fin (d b) → Bool) (U₀ : ∀ b, Finset (Fin (d b)))
    (hx0 : ∀ ω, x 0 ω = x₀) (hU0 : ∀ ω, U 0 ω = U₀) (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : 0 < μ)
    (hρ : ∀ b, 0 < ρ b ∧ ρ b < 1) (hH : 0 < H) (hM : ∀ b j, 0 ≤ M b j) (hε : 0 < ε)
    (hεW : ε < obsPotential F p ρ M H κ x₀ U₀)
    (hK : K = obsSuffEpochs (obsTau d p μ ρ H κ) (obsPotential F p ρ M H κ x₀ U₀) ε)
    (hℋ_le : ∀ k < K, ℋ k ≤ ℋ_cal k) (hℋ_cal : ∀ k < K, ℋ_cal k ≤ ℋ (k + 1))
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hUprop : ∀ k < K, DiscreteMeasurable mΩ (U_prop k))
    (hU : ∀ k < K, DiscreteMeasurable (ℋ k) (U k)) (hUK : DiscreteMeasurable mΩ (U K))
    (hUcal : ∀ k < K, DiscreteMeasurable (ℋ_cal k) (U_cal k))
    (hθ_sm : ∀ k < K, ∀ b j, StronglyMeasurable[ℋ_cal k] (fun ω ↦ θhat_cal k ω b j))
    (hsub_cal : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b, U_cal k ω b ⊆ U k ω b)
    (hsub_next : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b, U (k + 1) ω b ⊆ U_cal k ω b)
    (hprobe : ∀ k < K, ∀ b, ∀ j : Fin (d b), ∀ᵐ ω ∂ℙ, j ∈ U k ω b →
      p / ((U k ω b).card : ℝ) ≤
        ℙ[(fun ω' ↦ if j ∈ U k ω' b ∧ j ∉ U_cal k ω' b then (1 : ℝ) else 0) | ℋ k] ω)
    (hknown : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b j, j ∉ U_cal k ω b → θhat_cal k ω b j = ϑ b j)
    (hbound : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b j, j ∈ U_cal k ω b → |θhat_cal k ω b j - ϑ b j| ≤ M b j)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ_cal k) ℙ L (x k) (U_prop k)
      (fun ω ↦ binaryLearnedCorrection Ψ (θhat_cal k ω)) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω))
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ, x (k + 1) ω = bestColorMerge F χ (x k ω) (U_prop k ω)) :
    ∫ ω, gap F (x K ω) ∂ℙ ≤ ε := by
  have hρ_le : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1 := fun b ↦ ⟨(hρ b).1.le, (hρ b).2.le⟩
  have hgap_le_pot := integral_mono (hxK.integrable_comp (ℙ := ℙ) le_rfl (gap F))
    ((discreteMeasurable_prod hxK hUK).integrable_comp (ℙ := ℙ) le_rfl
      fun q ↦ obsPotential F p ρ M H κ q.1 q.2)
    fun ω ↦ gap_le_obsPotential F H κ hp0.le hρ_le hM (x K ω) (U K ω)
  have hrate := observable_joint_rate_det ℋ ℋ_cal hd hmodel hF χ x₀ U₀ hx0 hU0 hp0 hp1 hM
    hℋ_le hℋ_cal hx hxK hUprop hU hUK hUcal hθ_sm hsub_cal hsub_next hprobe hknown hbound
    hloc heb hnext
  have hdec := one_sub_pow_mul_le_of_obsSuffEpochs
    (obsTau_pos hd hp0 hμ hρ hH (Fin.pos (χ (Classical.arbitrary B))))
    ((obsTau_le_half hd hp1 μ ρ H κ).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) hε hεW
  rw [← hK] at hdec
  exact hgap_le_pot.trans (hrate.trans hdec)

end ObservableJoint

end Papers.arxiv_2610_28286

end
