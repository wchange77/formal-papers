module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sasha Glendinning, Susana N. Gomes,
   Marie-Therese Wolfram, "What is the optimal way to lie? From microscopic to kinetic
   descriptions of consensus control", arXiv:2512.11617v1, https://arxiv.org/abs/2512.11617v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11617.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Boltzmann Interactions and Support Bounds

This module formalizes Sections 4.1–4.2 of Glendinning, Gomes, and Wolfram (`arXiv:2512.11617v1`):
binary truth-teller and liar interaction updates (`sec:boltzmann`, `sec:bin-interact`),
contraction estimates, and regularisation and noise thresholds preserving `[-1, 1]`
(Propositions 4.1 and 4.2), under standard Lean axioms.

## Main declarations

- `binaryLiarLieUnconstrained`, `binaryLiarCoupledSystem_iff`, `binaryLiarUpdate_eq_coupled`,
  `binaryTruthUpdate_sub_eq`, `binaryTruthUpdate_nonexpansive`,
  `binaryTruthUpdate_full_interaction_contraction`,
  `binaryTruthUpdate_two_alpha_bound_counterexample`,
  `binaryLiarUpdate_contraction`: binary liar control and noise-free contraction estimates.
- `prop_bound_on_reg_upper`, `prop_bound_on_reg_lower`, `prop_bound_on_reg_exact`,
  `prop_bound_on_reg_sufficient`, `prop_bound_on_reg_boundary_one`,
  `prop_bound_on_reg_boundary_neg_one`, `prop_bound_on_reg_rhs_pos_iff`,
  `prop_bound_on_reg_rhs_nonpos_of_le`, `prop_bound_on_reg_upper_of_le`: Proposition 4.1
  (`prop:bound-on-reg`) and Remark 4.1.
- `diffusionUpperBound`, `diffusionLowerBound`, `prop_bin_inter_conditions`,
  `diffusionUpperBound_one_sub_sq`, `diffusionLowerBound_one_sub_sq`,
  `prop_bin_inter_conditions_witness`: Proposition 4.2 (`prop:bin-inter-conditions`) and exact
  diffusion thresholds for `D(x) = 1 - x^2`.

## Source correspondence

- `main.tex`, Sections 4.1–4.2 (`sec:boltzmann`,
  `sec:bin-interact`), Propositions 4.1 (`prop:bound-on-reg`) and 4.2
  (`prop:bin-inter-conditions`).

## Formalization notes

- In `sec:bin-interact` (line 547), the noise-free truth-teller contraction bound is written as
  `|x_* - x'_*| ≤ |1 - 2α| |x - x'|` for `0 ≤ P(x) ≤ 1` and `α ≤ 1/2`, which fails when
  `P(x) = P(x') = 0` and `α = 1/2` (see `binaryTruthUpdate_two_alpha_bound_counterexample`);
  the exact scaling identity is `|1 - α(P(x) + P(x'))| |x - x'|` (see `binaryTruthUpdate_sub_eq`,
  `binaryTruthUpdate_nonexpansive`, and `binaryTruthUpdate_full_interaction_contraction`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_11617

/-! ### 1. Binary Interaction Dynamics and Contraction (`sec:boltzmann`, `sec:bin-interact`) -/

/-- Unconstrained binary lie `y` told by the liar with goal opinion `xd` to a truth-teller with
opinion `x` (`eq:bin-control` solved jointly with `eqn:x_i-bin-interact`). -/
def binaryLiarLieUnconstrained (P : ℝ → ℝ) (α ν xd x : ℝ) : ℝ :=
  ((ν + α * P x) / (ν + α ^ 2 * P x ^ 2)) * xd -
    ((α * P x * (1 - α * P x)) / (ν + α ^ 2 * P x ^ 2)) * x

lemma binaryLiarLieUnconstrained_def (P : ℝ → ℝ) (α ν xd x : ℝ) :
    binaryLiarLieUnconstrained P α ν xd x =
      ((ν + α * P x) / (ν + α ^ 2 * P x ^ 2)) * xd -
        ((α * P x * (1 - α * P x)) / (ν + α ^ 2 * P x ^ 2)) * x := rfl

private lemma denom_pos_of_pos {ν : ℝ} (hν : 0 < ν) (a : ℝ) : 0 < ν + a ^ 2 := by positivity

private lemma denom_sq_pos {ν : ℝ} (hν : 0 < ν) (α p : ℝ) : 0 < ν + α ^ 2 * p ^ 2 := by
  have : 0 < ν + (α * p) ^ 2 := denom_pos_of_pos hν (α * p)
  linarith [show (α * p) ^ 2 = α ^ 2 * p ^ 2 by ring]

/-- Equivalence between the coupled binary liar interaction system (`eqn:x_i-bin-interact`,
`eq:bin-control`) and its explicit closed form (`eq:interliarup`). -/
theorem binaryLiarCoupledSystem_iff {P : ℝ → ℝ} {α ν xd x xNext y : ℝ} (hν : 0 < ν) :
    (xNext = x + α * P x * (y - x) ∧ y = xd - (α / ν) * P x * (xNext - xd)) ↔
      (y = binaryLiarLieUnconstrained P α ν xd x ∧
        xNext = x + (α * P x * (ν + α * P x) / (ν + α ^ 2 * P x ^ 2)) * (xd - x)) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have hd : ν + α ^ 2 * P x ^ 2 ≠ 0 := (denom_sq_pos hν α (P x)).ne'
  rw [binaryLiarLieUnconstrained_def]
  constructor
  · rintro ⟨hx, hy⟩
    have hy1 : (ν + α ^ 2 * P x ^ 2) * y =
        (ν + α * P x) * xd - α * P x * (1 - α * P x) * x := by
      have hmul : ν * y = ν * xd - α * P x * (x + α * P x * (y - x) - xd) := by
        calc ν * y = ν * (xd - (α / ν) * P x * (xNext - xd)) := by rw [hy]
          _ = ν * xd - α * P x * (x + α * P x * (y - x) - xd) := by rw [hx]; field_simp [hν0]
      linarith
    have hy_eq : y = ((ν + α * P x) / (ν + α ^ 2 * P x ^ 2)) * xd -
        ((α * P x * (1 - α * P x)) / (ν + α ^ 2 * P x ^ 2)) * x := by
      rw [eq_sub_iff_add_eq]; field_simp [hd]; linarith
    exact ⟨hy_eq, by rw [hx, hy_eq]; field_simp [hd]; ring⟩
  · rintro ⟨hy, hx⟩
    exact ⟨by rw [hx, hy]; field_simp [hd]; ring, by rw [hx, hy]; field_simp [hν0, hd]; ring⟩

/-- Substitution identity expressing `binaryLiarUpdate` via `binaryLiarLieUnconstrained`. -/
theorem binaryLiarUpdate_eq_coupled {P D : ℝ → ℝ} {α ν xd x'' θ' : ℝ} (hν : 0 < ν) :
    binaryLiarUpdate P D α ν xd x'' θ' =
      x'' + α * P x'' * (binaryLiarLieUnconstrained P α ν xd x'' - x'') + θ' * D x'' := by
  have hd : ν + α ^ 2 * P x'' ^ 2 ≠ 0 := (denom_sq_pos hν α (P x'')).ne'
  rw [binaryLiarUpdate_def, binaryLiarLieUnconstrained_def]; field_simp [hd]; ring

/-- Exact algebraic difference of two noise-free truth-teller updates (`sec:bin-interact`). -/
theorem binaryTruthUpdate_sub_eq (P D : ℝ → ℝ) (α x x' : ℝ) :
    binaryTruthUpdate P D α x x' 0 - binaryTruthUpdate P D α x' x 0 =
      (1 - α * (P x + P x')) * (x - x') := by
  simp only [binaryTruthUpdate_zero_noise]; ring

/-- Noise-free truth-teller interactions are non-expansive when `0 ≤ P ≤ 1` and `0 ≤ α ≤ 1/2`. -/
theorem binaryTruthUpdate_nonexpansive {P D : ℝ → ℝ} {α x x' : ℝ}
    (hPx0 : 0 ≤ P x) (hPx1 : P x ≤ 1) (hPx'0 : 0 ≤ P x') (hPx'1 : P x' ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    |binaryTruthUpdate P D α x x' 0 - binaryTruthUpdate P D α x' x 0| ≤ |x - x'| := by
  rw [binaryTruthUpdate_sub_eq, abs_mul]
  have hsum_nonneg : 0 ≤ α * (P x + P x') := by positivity
  have hsum_le : α * (P x + P x') ≤ 1 := by nlinarith
  rw [abs_of_nonneg (by linarith)]
  nlinarith [abs_nonneg (x - x')]

/-- When `P(x) = P(x') = 1`, the noise-free truth-teller distance scales by `|1 - 2α|`. -/
theorem binaryTruthUpdate_full_interaction_contraction {P D : ℝ → ℝ} {α x x' : ℝ}
    (hPx : P x = 1) (hPx' : P x' = 1) :
    |binaryTruthUpdate P D α x x' 0 - binaryTruthUpdate P D α x' x 0| = |1 - 2 * α| * |x - x'| := by
  rw [binaryTruthUpdate_sub_eq, hPx, hPx', abs_mul]; ring_nf

/-- Counterexample showing that the upper bound `|1 - 2α| |x - x'|` stated in `sec:bin-interact`
(line 547) fails for general `0 ≤ P(x) ≤ 1` when `P(x) = P(x') = 0` and `α = 1/2`. -/
theorem binaryTruthUpdate_two_alpha_bound_counterexample :
    let P : ℝ → ℝ := fun _ ↦ 0
    let D : ℝ → ℝ := fun _ ↦ 0
    let α : ℝ := 1 / 2
    let x : ℝ := 1
    let x' : ℝ := -1
    (0 ≤ P x ∧ P x ≤ 1) ∧ (0 ≤ P x' ∧ P x' ≤ 1) ∧ (0 ≤ α ∧ α ≤ 1 / 2) ∧
      |1 - 2 * α| * |x - x'| <
        |binaryTruthUpdate P D α x x' 0 - binaryTruthUpdate P D α x' x 0| := by
  dsimp only; rw [binaryTruthUpdate_sub_eq]; norm_num

/-- Noise-free truth-teller to liar interaction contracts distance to `xd` for `0 ≤ α < 1` and
`0 < ν` (`sec:bin-interact`, line 549). -/
theorem binaryLiarUpdate_contraction {P D : ℝ → ℝ} {α ν xd x'' : ℝ}
    (hP0 : 0 ≤ P x'') (hP1 : P x'' ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) (hν : 0 < ν) :
    |binaryLiarUpdate P D α ν xd x'' 0 - xd| ≤ |x'' - xd| := by
  have hd_pos : 0 < ν + α ^ 2 * P x'' ^ 2 := denom_sq_pos hν α (P x'')
  have hd : ν + α ^ 2 * P x'' ^ 2 ≠ 0 := hd_pos.ne'
  have hdiff : binaryLiarUpdate P D α ν xd x'' 0 - xd =
      (ν * (1 - α * P x'') / (ν + α ^ 2 * P x'' ^ 2)) * (x'' - xd) := by
    simp only [binaryLiarUpdate_zero_noise]; field_simp [hd]; ring
  rw [hdiff, abs_mul]
  have hαP_le : α * P x'' ≤ 1 := by nlinarith
  have hratio_nonneg : 0 ≤ ν * (1 - α * P x'') / (ν + α ^ 2 * P x'' ^ 2) :=
    div_nonneg (by nlinarith) hd_pos.le
  have hratio_le_one : ν * (1 - α * P x'') / (ν + α ^ 2 * P x'' ^ 2) ≤ 1 := by
    rw [div_le_one hd_pos]
    have hsq : 0 ≤ α ^ 2 * P x'' ^ 2 := by positivity
    have hprod : 0 ≤ ν * (α * P x'') := by positivity
    linarith [show ν * (1 - α * P x'') = ν - ν * (α * P x'') by ring]
  rw [abs_of_nonneg hratio_nonneg]; nlinarith [abs_nonneg (x'' - xd)]

/-! ### 2. Proposition 4.1: Regularisation Bounds for Lies (`prop:bound-on-reg`) -/

/-- Upper-bound characterisation for the unconstrained lie `y_k^n ≤ 1` (`eq:nubound`). -/
theorem prop_bound_on_reg_upper {P : ℝ → ℝ} {α ν xd x : ℝ}
    (hxd : xd ∈ Set.Ioo (-1 : ℝ) 1) (hν : 0 < ν) :
    binaryLiarLieUnconstrained P α ν xd x ≤ 1 ↔
      (α * P x / (1 - xd)) * (-(x - xd) - α * P x * (1 - x)) ≤ ν := by
  have h1xd : 0 < 1 - xd := by linarith [hxd.2]
  have hd_pos : 0 < ν + α ^ 2 * P x ^ 2 := denom_sq_pos hν α (P x)
  rw [binaryLiarLieUnconstrained_def, show ((ν + α * P x) / (ν + α ^ 2 * P x ^ 2)) * xd -
      ((α * P x * (1 - α * P x)) / (ν + α ^ 2 * P x ^ 2)) * x =
    ((ν + α * P x) * xd - α * P x * (1 - α * P x) * x) / (ν + α ^ 2 * P x ^ 2) by ring,
    div_le_one hd_pos, div_mul_eq_mul_div, div_le_iff₀ h1xd]
  constructor <;> intro h <;> linarith

/-- Lower-bound characterisation for the unconstrained lie `-1 ≤ y_k^n` (Proposition 4.1). -/
theorem prop_bound_on_reg_lower {P : ℝ → ℝ} {α ν xd x : ℝ}
    (hxd : xd ∈ Set.Ioo (-1 : ℝ) 1) (hν : 0 < ν) :
    -1 ≤ binaryLiarLieUnconstrained P α ν xd x ↔
      (α * P x / (1 + xd)) * ((x - xd) - α * P x * (1 + x)) ≤ ν := by
  have h1xd : 0 < 1 + xd := by linarith [hxd.1]
  have hd_pos : 0 < ν + α ^ 2 * P x ^ 2 := denom_sq_pos hν α (P x)
  rw [binaryLiarLieUnconstrained_def, show ((ν + α * P x) / (ν + α ^ 2 * P x ^ 2)) * xd -
      ((α * P x * (1 - α * P x)) / (ν + α ^ 2 * P x ^ 2)) * x =
    ((ν + α * P x) * xd - α * P x * (1 - α * P x) * x) / (ν + α ^ 2 * P x ^ 2) by ring,
    le_div_iff₀ hd_pos, div_mul_eq_mul_div, div_le_iff₀ h1xd]
  constructor <;> intro h <;> linarith

/-- Exact necessary and sufficient condition on `ν` for the unconstrained lie to remain inside
`opinionInterval = [-1, 1]` across all `x ∈ [-1, 1]` (Proposition 4.1, lines 487–489). -/
theorem prop_bound_on_reg_exact {P : ℝ → ℝ} {α ν xd : ℝ}
    (hxd : xd ∈ Set.Ioo (-1 : ℝ) 1) (hν : 0 < ν) :
    (∀ x ∈ opinionInterval, binaryLiarLieUnconstrained P α ν xd x ∈ opinionInterval) ↔
      (∀ x ∈ opinionInterval,
        (α * P x / (1 - xd)) * (-(x - xd) - α * P x * (1 - x)) ≤ ν ∧
          (α * P x / (1 + xd)) * ((x - xd) - α * P x * (1 + x)) ≤ ν) := by
  refine forall₂_congr fun x _ ↦ ?_
  rw [mem_opinionInterval, and_comm, prop_bound_on_reg_upper hxd hν,
    prop_bound_on_reg_lower hxd hν]

private lemma prop_bound_on_reg_upper_of_sufficient {P : ℝ → ℝ} {α ν xd x : ℝ}
    (hxd : xd ∈ Set.Ioo (-1 : ℝ) 1) (hx : x ∈ opinionInterval)
    (hα : 0 < α) (hν : 0 < ν) (hP0 : 0 ≤ P x) (hP1 : P x ≤ 1)
    (hbound : α * (1 + |xd|) / (1 - |xd|) ≤ ν) :
    binaryLiarLieUnconstrained P α ν xd x ≤ 1 := by
  rw [mem_opinionInterval] at hx; rw [prop_bound_on_reg_upper hxd hν]
  have habs_lt : |xd| < 1 := abs_lt.mpr hxd
  have h1_abs : 0 < 1 - |xd| := by linarith
  have h1xd : 0 < 1 - xd := by linarith [hxd.2]
  have hαP : 0 ≤ α * P x := by positivity
  have hquot : α * P x / (1 - xd) ≤ α / (1 - |xd|) :=
    (div_le_div_of_nonneg_right (by nlinarith) h1xd.le).trans
      (div_le_div_of_nonneg_left hα.le h1_abs (by linarith [le_abs_self xd]))
  have hfac : -(x - xd) - α * P x * (1 - x) ≤ 1 + |xd| := by
    have hpen : 0 ≤ α * P x * (1 - x) := mul_nonneg hαP (by linarith [hx.2])
    linarith [hx.1, le_abs_self xd]
  have hquot_nonneg : 0 ≤ α * P x / (1 - xd) := div_nonneg hαP h1xd.le
  calc (α * P x / (1 - xd)) * (-(x - xd) - α * P x * (1 - x))
      ≤ (α / (1 - |xd|)) * (1 + |xd|) := by nlinarith [show 0 ≤ 1 + |xd| by positivity]
    _ = α * (1 + |xd|) / (1 - |xd|) := by ring
    _ ≤ ν := hbound

/-- Simplified sufficient condition `ν ≥ α (1 + |x_d|) / (1 - |x_d|)` (`eq:ineq-nu-bound`)
ensuring the unconstrained lie lies in `[-1, 1]` and equals its projection. -/
theorem prop_bound_on_reg_sufficient {P : ℝ → ℝ} {α ν xd x : ℝ}
    (hxd : xd ∈ Set.Ioo (-1 : ℝ) 1) (hx : x ∈ opinionInterval)
    (hα : 0 < α) (hν : 0 < ν) (hP0 : 0 ≤ P x) (hP1 : P x ≤ 1)
    (hbound : α * (1 + |xd|) / (1 - |xd|) ≤ ν) :
    binaryLiarLieUnconstrained P α ν xd x ∈ opinionInterval ∧
      projInterval (binaryLiarLieUnconstrained P α ν xd x) =
        binaryLiarLieUnconstrained P α ν xd x := by
  have hupper := prop_bound_on_reg_upper_of_sufficient hxd hx hα hν hP0 hP1 hbound
  have hlower : -1 ≤ binaryLiarLieUnconstrained P α ν xd x := by
    rw [mem_opinionInterval] at hx
    let P' : ℝ → ℝ := fun z ↦ P (-z)
    have hup' := prop_bound_on_reg_upper_of_sufficient (P := P') (xd := -xd) (x := -x)
      ⟨by linarith [hxd.2], by linarith [hxd.1]⟩
      (mem_opinionInterval.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      hα hν (by simpa [P'] using hP0) (by simpa [P'] using hP1)
      (by simpa [abs_neg] using hbound)
    have hsym : binaryLiarLieUnconstrained P' α ν (-xd) (-x) =
        -binaryLiarLieUnconstrained P α ν xd x := by
      simp only [binaryLiarLieUnconstrained_def, P', neg_neg]; ring
    linarith
  have hmem := mem_opinionInterval.mpr ⟨hlower, hupper⟩
  exact ⟨hmem, projInterval_of_mem hmem⟩

/-- Boundary case `x_d = 1` of Proposition 4.1 (line 507): for any finite `ν > 0`, `x ∈ (-1, 1)`,
and `0 < α P(x) < 1`, the unconstrained lie strictly exceeds `1`. -/
theorem prop_bound_on_reg_boundary_one {P : ℝ → ℝ} {α ν x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hαP0 : 0 < α * P x) (hαP1 : α * P x < 1) (hν : 0 < ν) :
    1 < binaryLiarLieUnconstrained P α ν 1 x := by
  have hd : ν + α ^ 2 * P x ^ 2 ≠ 0 := (denom_sq_pos hν α (P x)).ne'
  rw [binaryLiarLieUnconstrained_def, ← sub_pos, show ((ν + α * P x) / (ν + α ^ 2 * P x ^ 2)) * 1 -
      ((α * P x * (1 - α * P x)) / (ν + α ^ 2 * P x ^ 2)) * x - 1 =
    (α * P x * (1 - α * P x) * (1 - x)) / (ν + α ^ 2 * P x ^ 2) by field_simp [hd]; ring]
  exact div_pos (mul_pos (mul_pos hαP0 (by linarith)) (by linarith [hx.2]))
    (denom_sq_pos hν α (P x))

/-- Symmetric boundary case `x_d = -1` of Proposition 4.1: for any finite `ν > 0`, `x ∈ (-1, 1)`,
and `0 < α P(x) < 1`, the unconstrained lie lies strictly below `-1`. -/
theorem prop_bound_on_reg_boundary_neg_one {P : ℝ → ℝ} {α ν x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hαP0 : 0 < α * P x) (hαP1 : α * P x < 1) (hν : 0 < ν) :
    binaryLiarLieUnconstrained P α ν (-1) x < -1 := by
  have hd : ν + α ^ 2 * P x ^ 2 ≠ 0 := (denom_sq_pos hν α (P x)).ne'
  rw [binaryLiarLieUnconstrained_def, ← sub_neg,
    show ((ν + α * P x) / (ν + α ^ 2 * P x ^ 2)) * (-1) -
        ((α * P x * (1 - α * P x)) / (ν + α ^ 2 * P x ^ 2)) * x - (-1) =
      -(α * P x * (1 - α * P x) * (1 + x)) / (ν + α ^ 2 * P x ^ 2) by field_simp [hd]; ring,
    neg_div, Left.neg_neg_iff]
  exact div_pos (mul_pos (mul_pos hαP0 (by linarith)) (by linarith [hx.1]))
    (denom_sq_pos hν α (P x))

/-- Characterisation of when the right-hand side of `eq:nubound` is strictly positive
(Remark 4.1, `main.tex:509`): for `x_d < 1` and `0 ≤ α P(x)`, the upper regularisation threshold
is positive if and only if `0 < α P(x)` and `x - x_d < -α P(x)(1 - x)`. -/
theorem prop_bound_on_reg_rhs_pos_iff {P : ℝ → ℝ} {α xd x : ℝ}
    (hxd : xd < 1) (hαP : 0 ≤ α * P x) :
    0 < (α * P x / (1 - xd)) * (-(x - xd) - α * P x * (1 - x)) ↔
      0 < α * P x ∧ x - xd < -α * P x * (1 - x) := by
  have h1xd : 0 < 1 - xd := sub_pos.mpr hxd
  constructor
  · intro hpos
    have hαP_pos : 0 < α * P x := by
      rcases eq_or_lt_of_le hαP with h0 | hlt
      · simp [← h0] at hpos
      · exact hlt
    have hq_pos : 0 < α * P x / (1 - xd) := div_pos hαP_pos h1xd
    have hfac_pos : 0 < -(x - xd) - α * P x * (1 - x) := pos_of_mul_pos_right hpos hq_pos.le
    exact ⟨hαP_pos, by linarith⟩
  · rintro ⟨hαP_pos, hx⟩
    exact mul_pos (div_pos hαP_pos h1xd) (by linarith)

/-- When `x_d ≤ x ≤ 1` and `0 ≤ α P(x)`, the right-hand side of `eq:nubound` is non-positive
(Remark 4.1, `main.tex:509`). -/
theorem prop_bound_on_reg_rhs_nonpos_of_le {P : ℝ → ℝ} {α xd x : ℝ}
    (hxd : xd < 1) (hαP : 0 ≤ α * P x) (hxdx : xd ≤ x) (hx1 : x ≤ 1) :
    (α * P x / (1 - xd)) * (-(x - xd) - α * P x * (1 - x)) ≤ 0 := by
  have hq : 0 ≤ α * P x / (1 - xd) := div_nonneg hαP (sub_nonneg.mpr hxd.le)
  have hfac : -(x - xd) - α * P x * (1 - x) ≤ 0 := by
    have hpen : 0 ≤ α * P x * (1 - x) := mul_nonneg hαP (sub_nonneg.mpr hx1)
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos hq hfac

/-- When `x_d ≤ x ≤ 1`, `x_d ∈ (-1, 1)`, and `0 ≤ α P(x)`, the upper lie bound `y ≤ 1` is never
violated for any `ν > 0` (Remark 4.1, `main.tex:509`). -/
theorem prop_bound_on_reg_upper_of_le {P : ℝ → ℝ} {α ν xd x : ℝ}
    (hxd : xd ∈ Set.Ioo (-1 : ℝ) 1) (hν : 0 < ν) (hαP : 0 ≤ α * P x)
    (hxdx : xd ≤ x) (hx1 : x ≤ 1) :
    binaryLiarLieUnconstrained P α ν xd x ≤ 1 :=
  (prop_bound_on_reg_upper hxd hν).mpr
    ((prop_bound_on_reg_rhs_nonpos_of_le hxd.2 hαP hxdx hx1).trans hν.le)

/-! ### 3. Proposition 4.2: Support-Preserving Noise Bounds (`prop:bin-inter-conditions`) -/

/-- Upper diffusion threshold `d_+ = inf_{x ∈ [-1, 1], D(x) ≠ 0} (1 - x) / D(x)` (line 558). -/
def diffusionUpperBound (D : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ opinionInterval, D x ≠ 0 ∧ r = (1 - x) / D x}

lemma diffusionUpperBound_def (D : ℝ → ℝ) :
    diffusionUpperBound D =
      sInf {r : ℝ | ∃ x ∈ opinionInterval, D x ≠ 0 ∧ r = (1 - x) / D x} := rfl

/-- Lower diffusion threshold `d_- = -inf_{x ∈ [-1, 1], D(x) ≠ 0} (1 + x) / D(x)` (line 558). -/
def diffusionLowerBound (D : ℝ → ℝ) : ℝ :=
  -sInf {r : ℝ | ∃ x ∈ opinionInterval, D x ≠ 0 ∧ r = (1 + x) / D x}

lemma diffusionLowerBound_def (D : ℝ → ℝ) :
    diffusionLowerBound D =
      -sInf {r : ℝ | ∃ x ∈ opinionInterval, D x ≠ 0 ∧ r = (1 + x) / D x} := rfl

private lemma diffusionUpperBound_le {D : ℝ → ℝ}
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    {x : ℝ} (hx : x ∈ opinionInterval) (hDx : D x ≠ 0) :
    diffusionUpperBound D ≤ (1 - x) / D x := by
  rw [diffusionUpperBound_def]
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, hDx, rfl⟩
  rintro r ⟨y, hy, hDy, rfl⟩; rw [mem_opinionInterval] at hy
  exact div_nonneg (by linarith [hy.2]) (hD y hy).1

private lemma le_diffusionLowerBound {D : ℝ → ℝ}
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    {x : ℝ} (hx : x ∈ opinionInterval) (hDx : D x ≠ 0) :
    -((1 + x) / D x) ≤ diffusionLowerBound D := by
  rw [diffusionLowerBound_def, neg_le_neg_iff]
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, hDx, rfl⟩
  rintro r ⟨y, hy, hDy, rfl⟩; rw [mem_opinionInterval] at hy
  exact div_nonneg (by linarith [hy.1]) (hD y hy).1

private lemma binaryTruthUpdate_mem_of_eff {D : ℝ → ℝ} {p α x y θ : ℝ}
    (hD : ∀ z ∈ opinionInterval, 0 ≤ D z ∧ D z ≤ 1)
    (hx : x ∈ opinionInterval) (hy : y ∈ opinionInterval)
    (hp0 : 0 ≤ p) (hp1 : p ≤ α) (hα1 : α ≤ 1)
    (hθ_lo : (1 - α) * diffusionLowerBound D ≤ θ)
    (hθ_hi : θ ≤ (1 - α) * diffusionUpperBound D) :
    x + p * (y - x) + θ * D x ∈ opinionInterval := by
  rw [mem_opinionInterval] at hx hy ⊢
  have h1p : 0 ≤ 1 - p := by linarith
  by_cases hDx : D x = 0
  · simp only [hDx, mul_zero, add_zero]; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  · have hDx_pos : 0 < D x := lt_of_le_of_ne (hD x (mem_opinionInterval.mpr hx)).1 (Ne.symm hDx)
    have hd_hi := diffusionUpperBound_le hD (mem_opinionInterval.mpr hx) hDx
    have hd_lo := le_diffusionLowerBound hD (mem_opinionInterval.mpr hx) hDx
    have h1α : 0 ≤ 1 - α := by linarith
    have hq_hi : 0 ≤ (1 - x) / D x := div_nonneg (by linarith [hx.2]) hDx_pos.le
    have hq_lo : 0 ≤ (1 + x) / D x := div_nonneg (by linarith [hx.1]) hDx_pos.le
    have hθ_ub : θ ≤ (1 - p) * ((1 - x) / D x) :=
      hθ_hi.trans ((mul_le_mul_of_nonneg_left hd_hi h1α).trans
        (mul_le_mul_of_nonneg_right (by linarith) hq_hi))
    have hθ_lb : -((1 - p) * ((1 + x) / D x)) ≤ θ := by
      have h1 : -((1 - p) * ((1 + x) / D x)) ≤ (1 - α) * (-((1 + x) / D x)) := by nlinarith
      exact h1.trans ((mul_le_mul_of_nonneg_left hd_lo h1α).trans hθ_lo)
    have hθD_ub : θ * D x ≤ (1 - p) * (1 - x) := by
      have hmul := mul_le_mul_of_nonneg_right hθ_ub hDx_pos.le
      have hsimp : (1 - p) * ((1 - x) / D x) * D x = (1 - p) * (1 - x) := by field_simp [hDx]
      linarith
    have hθD_lb : -((1 - p) * (1 + x)) ≤ θ * D x := by
      have hmul := mul_le_mul_of_nonneg_right hθ_lb hDx_pos.le
      have hsimp : -((1 - p) * ((1 + x) / D x)) * D x = -((1 - p) * (1 + x)) := by
        field_simp [hDx]
      linarith
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

private lemma liar_eff_coeff_le {α ν p : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hν : 0 < ν) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    α * p * ((ν + α * p) / (ν + α ^ 2 * p ^ 2)) ≤ α * (ν + α) / (ν + α ^ 2) := by
  have hd1 : 0 < ν + α ^ 2 * p ^ 2 := denom_sq_pos hν α p
  have hd2 : 0 < ν + α ^ 2 := denom_pos_of_pos hν α
  rw [← mul_div_assoc, div_le_div_iff₀ hd1 hd2]
  have hdiff : α * (ν + α) * (ν + α ^ 2 * p ^ 2) - α * p * (ν + α * p) * (ν + α ^ 2) =
      α * (1 - p) * ν * (ν + α + α * p * (1 - α)) := by ring
  have hnonneg : 0 ≤ α * (1 - p) * ν * (ν + α + α * p * (1 - α)) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith)))
  linarith

private lemma liar_eff_coeff_le_one {α ν : ℝ} (hα1 : α ≤ 1) (hν : 0 < ν) :
    α * (ν + α) / (ν + α ^ 2) ≤ 1 := by
  rw [div_le_one (denom_pos_of_pos hν α)]; nlinarith

/-- Proposition 4.2 (`prop:bin-inter-conditions`): under the scaled diffusion bounds on
`θ₁, θ₂, θ'`, binary truth-teller and liar interactions preserve the opinion interval `[-1, 1]`. -/
theorem prop_bin_inter_conditions {P D : ℝ → ℝ} {α ν xd θ₁ θ₂ θ' : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hν : 0 < ν) (hxd : xd ∈ opinionInterval)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hθ₁_lo : (1 - α) * diffusionLowerBound D ≤ θ₁)
    (hθ₁_hi : θ₁ ≤ (1 - α) * diffusionUpperBound D)
    (hθ₂_lo : (1 - α) * diffusionLowerBound D ≤ θ₂)
    (hθ₂_hi : θ₂ ≤ (1 - α) * diffusionUpperBound D)
    (hθ'_lo : (1 - α * (ν + α) / (ν + α ^ 2)) * diffusionLowerBound D ≤ θ')
    (hθ'_hi : θ' ≤ (1 - α * (ν + α) / (ν + α ^ 2)) * diffusionUpperBound D) :
    ∀ x ∈ opinionInterval, ∀ x' ∈ opinionInterval, ∀ x'' ∈ opinionInterval,
      binaryTruthUpdate P D α x x' θ₁ ∈ opinionInterval ∧
        binaryTruthUpdate P D α x' x θ₂ ∈ opinionInterval ∧
        binaryLiarUpdate P D α ν xd x'' θ' ∈ opinionInterval := by
  intro x hx x' hx' x'' hx''
  refine ⟨?_, ?_, ?_⟩
  · rw [binaryTruthUpdate_def]
    exact binaryTruthUpdate_mem_of_eff hD hx hx'
      (mul_nonneg hα0 (hP x hx).1) (mul_le_of_le_one_right hα0 (hP x hx).2) hα1 hθ₁_lo hθ₁_hi
  · rw [binaryTruthUpdate_def]
    exact binaryTruthUpdate_mem_of_eff hD hx' hx
      (mul_nonneg hα0 (hP x' hx').1) (mul_le_of_le_one_right hα0 (hP x' hx').2) hα1 hθ₂_lo hθ₂_hi
  · rw [binaryLiarUpdate_def]
    have hd1 : 0 < ν + α ^ 2 * P x'' ^ 2 := denom_sq_pos hν α (P x'')
    have hp0 : 0 ≤ α * P x'' * ((ν + α * P x'') / (ν + α ^ 2 * P x'' ^ 2)) := by
      have := (hP x'' hx'').1; positivity
    exact binaryTruthUpdate_mem_of_eff hD hx'' hxd hp0
      (liar_eff_coeff_le hα0 hα1 hν (hP x'' hx'').1 (hP x'' hx'').2)
      (liar_eff_coeff_le_one hα1 hν) hθ'_lo hθ'_hi

/-- Exact upper diffusion threshold `d_+ = 1/2` for `D(x) = 1 - x^2` on `[-1, 1]`. -/
theorem diffusionUpperBound_one_sub_sq :
    diffusionUpperBound (fun x ↦ 1 - x ^ 2) = 1 / 2 := by
  rw [diffusionUpperBound_def]
  set S : Set ℝ :=
    {r : ℝ | ∃ x ∈ opinionInterval, 1 - x ^ 2 ≠ 0 ∧ r = (1 - x) / (1 - x ^ 2)}
  have hne : S.Nonempty :=
    ⟨1, 0, by rw [mem_opinionInterval]; norm_num, by norm_num, by norm_num⟩
  have hsimp_of : ∀ x : ℝ, 1 - x ^ 2 ≠ 0 → (1 - x) / (1 - x ^ 2) = 1 / (1 + x) := by
    intro x hDx
    have h1x : 1 - x ≠ 0 := fun h ↦ hDx (by nlinarith)
    have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [hfac, div_mul_eq_div_div, div_self h1x]
  have hlb : ∀ r ∈ S, (1 / 2 : ℝ) ≤ r := by
    rintro r ⟨x, hx, hDx, rfl⟩; rw [mem_opinionInterval] at hx
    have hne1 : 1 + x ≠ 0 := fun h ↦ hDx (by nlinarith)
    have hpos : 0 < 1 + x := lt_of_le_of_ne (by linarith [hx.1]) (Ne.symm hne1)
    rw [hsimp_of x hDx, le_div_iff₀ hpos]; linarith [hx.2]
  rcases lt_or_ge (1 / 2 : ℝ) (sInf S) with hlt | hle
  · exfalso
    set b : ℝ := sInf S
    set x : ℝ := 1 / (2 * b)
    have hb_pos : 0 < b := by linarith
    have hx_pos : 0 < x := by positivity
    have hx_lt_one : x < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hx_mem : x ∈ opinionInterval := mem_opinionInterval.mpr ⟨by linarith, hx_lt_one.le⟩
    have hDx : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hle' : b ≤ (1 - x) / (1 - x ^ 2) := csInf_le ⟨1 / 2, hlb⟩ ⟨x, hx_mem, hDx, rfl⟩
    rw [hsimp_of x hDx] at hle'
    have hval : 1 / (1 + x) = 2 * b / (2 * b + 1) := by
      dsimp only [x]; have h2b : 2 * b ≠ 0 := by positivity
      have h2b1 : 2 * b + 1 ≠ 0 := by positivity
      field_simp [h2b, h2b1]
    rw [hval, le_div_iff₀ (by positivity)] at hle'; nlinarith
  · exact le_antisymm hle (le_csInf hne hlb)

/-- Exact lower diffusion threshold `d_- = -1/2` for `D(x) = 1 - x^2` on `[-1, 1]`. -/
theorem diffusionLowerBound_one_sub_sq :
    diffusionLowerBound (fun x ↦ 1 - x ^ 2) = -(1 / 2) := by
  have hset : {r : ℝ | ∃ x ∈ opinionInterval, 1 - x ^ 2 ≠ 0 ∧ r = (1 + x) / (1 - x ^ 2)} =
      {r : ℝ | ∃ x ∈ opinionInterval, 1 - x ^ 2 ≠ 0 ∧ r = (1 - x) / (1 - x ^ 2)} := by
    ext r; constructor <;>
    · rintro ⟨x, hx, hDx, rfl⟩; rw [mem_opinionInterval] at hx
      exact ⟨-x, mem_opinionInterval.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        by simpa [neg_sq] using hDx, by ring⟩
  rw [diffusionLowerBound_def, hset, ← diffusionUpperBound_def, diffusionUpperBound_one_sub_sq]

/-- Non-vacuity witness instantiating Proposition 4.2 (`prop_bin_inter_conditions`) for
`P(x) = D(x) = 1 - x^2`, `α = 1/4`, `ν = 1`, `x_d = 0`, `θ₁ = 1/8`, `θ₂ = -1/8`, `θ' = 1/8`. -/
theorem prop_bin_inter_conditions_witness :
    let P : ℝ → ℝ := fun x ↦ 1 - x ^ 2; let D : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    ∀ x ∈ opinionInterval, ∀ x' ∈ opinionInterval, ∀ x'' ∈ opinionInterval,
      binaryTruthUpdate P D (1 / 4) x x' (1 / 8) ∈ opinionInterval ∧
        binaryTruthUpdate P D (1 / 4) x' x (-(1 / 8)) ∈ opinionInterval ∧
        binaryLiarUpdate P D (1 / 4) 1 0 x'' (1 / 8) ∈ opinionInterval := by
  dsimp only
  have hPD : ∀ x ∈ opinionInterval, 0 ≤ (1 : ℝ) - x ^ 2 ∧ (1 : ℝ) - x ^ 2 ≤ 1 := by
    intro x hx; rw [mem_opinionInterval] at hx
    exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [sq_nonneg x]⟩
  refine prop_bin_inter_conditions (by norm_num) (by norm_num) (by norm_num)
    (mem_opinionInterval.mpr ⟨by norm_num, by norm_num⟩) hPD hPD ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try rw [diffusionLowerBound_one_sub_sq]
  all_goals try rw [diffusionUpperBound_one_sub_sq]
  all_goals norm_num

end Papers.arxiv_2512_11617
