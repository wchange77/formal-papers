module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sasha Glendinning, Susana N. Gomes,
   Marie-Therese Wolfram, "What is the optimal way to lie? From microscopic to kinetic
   descriptions of consensus control", arXiv:2512.11617, https://arxiv.org/abs/2512.11617v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11617.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Sign
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fin.VecNotation

/-!
# Microscopic Bounded Confidence Consensus Control and Closed-Loop Convergence

This module formalizes Section 5.1 (`sec:bounded-conf-micro`) of Glendinning, Gomes, and
Wolfram (`arXiv:2512.11617`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), including the closed-loop microscopic control dynamics, the critical
regularisation threshold `ν̃(R)`, the refutation and sharp piecewise repair of the claimed
unconditional monotonicity of `ν̃(R)`, and the full closed-loop consensus theorem
(`prop:nu-cond-boundedcon`).

## Main declarations

- `bcPeerInteraction`, `bcStepWithLie`, `bcStepNoLie`, `bcUnconstrainedLie`, `bcShouldLie`,
  `bcMicroControl`, `bcMicroStep`: microscopic bounded-confidence dynamics, trapezoidal
  switching rule, and closed-loop update (`eq:xn1-withlie`, `eq:xn1-nolie`,
  `eq:bounded-con-control`, `eq:projection-definition`).
- `nuTilde`, `bcShouldLie_boundary_iff_lt_nuTilde`, `bcStepWithLie_lt_bcStepNoLie_iff_lt_nuTilde`,
  `neg_mul_le_sign_mul_bcPeerInteraction`, `nuTilde_pos`: critical regularisation threshold
  `ν̃`, switching equivalence, and positivity for `0 < Δt < 2N / (2N + 1)` (`eq:tildenu`).
- `nuTilde_not_monotone_in_R`, `nuTilde_strictMonoOn_R_of_peer_le`,
  `nuTilde_strictMonoOn_R_of_eq_peer`: counterexample refuting unconditional monotonicity of
  `ν̃(R)` (`main.tex:972`) and sharp repaired monotonicity on intervals where peer interaction
  does not decrease.
- `bcMaxDeviation`, `bcMaxDeviation_step_le_of_segment`, `bcMaxDeviation_step_le_of_target`,
  `bcConsensus_tendsto`: maximum deviation contraction and consensus convergence when the liar
  communicates with all truth-telling agents (`prop:nu-cond-boundedcon`; see
  `BoundedConfidenceConsensus` for the full closed-loop `bcMicroStep` convergence theorem).

## Source correspondence

- `main.tex`, Section 5.1 (`sec:bounded-conf-micro`, lines
  877–980; `eq:bounded-conf-interfun`, `eq:bounded-con-control`, `eq:xn1-withlie`,
  `eq:xn1-nolie`, `eq:projection-definition`, `prop:nu-cond-boundedcon`, `eq:tildenu`).

## Formalization notes

- `main.tex:972`: the claim that `ν̃(R)` is increasing in `R` for `0 < Δt < 2N / (2N + 1)` fails
  across confidence-radius jumps in `A_K^0(R)`; see `nuTilde_not_monotone_in_R` and the repaired
  monotonicity theorems `nuTilde_strictMonoOn_R_of_peer_le` and
  `nuTilde_strictMonoOn_R_of_eq_peer`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_11617

open scoped BigOperators

/-! ### Microscopic Dynamics and Trapezoidal Switching Control -/

/-- Peer bounded-confidence interaction sum `A_i = ∑_{j ≠ 0} χ(|x_j - x_i| ≤ R) (x_j - x_i)`
experienced by truth-telling agent `i` (`sec:bounded-conf-micro`). -/
def bcPeerInteraction {N : ℕ} [NeZero N] (R : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase 0, boundedConfidenceKernel R (x j - x i) * (x j - x i)

lemma bcPeerInteraction_def {N : ℕ} [NeZero N] (R : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    bcPeerInteraction R x i =
      ∑ j ∈ Finset.univ.erase 0, boundedConfidenceKernel R (x j - x i) * (x j - x i) := rfl

/-- Forward-Euler step of agent `i` when the liar presents an opinion `y ∈ [x_i - R, x_i + R]`
(`eq:xn1-withlie`). -/
def bcStepWithLie {N : ℕ} [NeZero N] (R dt : ℝ) (x : Fin N → ℝ) (y : ℝ) (i : Fin N) : ℝ :=
  x i + (dt / (N : ℝ)) * ((y - x i) + bcPeerInteraction R x i)

lemma bcStepWithLie_def {N : ℕ} [NeZero N] (R dt : ℝ) (x : Fin N → ℝ) (y : ℝ) (i : Fin N) :
    bcStepWithLie R dt x y i = x i + (dt / (N : ℝ)) * ((y - x i) + bcPeerInteraction R x i) :=
  rfl

/-- Agreement of `bcStepWithLie` with `liarEulerStep` when `i ≠ 0` and `|y - x i| ≤ R`. -/
lemma bcStepWithLie_eq_liarEulerStep {N : ℕ} [NeZero N] {R dt y : ℝ} {x : Fin N → ℝ} {i : Fin N}
    (hi : i ≠ 0) (hy : |y - x i| ≤ R) :
    bcStepWithLie R dt x y i =
      liarEulerStep (fun a b ↦ boundedConfidenceKernel R (b - a)) dt x (fun _ ↦ y) i := by
  rw [bcStepWithLie_def, bcPeerInteraction_def, liarEulerStep_of_ne_zero _ _ _ _ hi,
    boundedConfidenceKernel_of_le hy, one_mul]

/-- Forward-Euler step of agent `i` when the liar does not enter `[x_i - R, x_i + R]`
(`eq:xn1-nolie`). -/
def bcStepNoLie {N : ℕ} [NeZero N] (R dt : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  x i + (dt / (N : ℝ)) * bcPeerInteraction R x i

lemma bcStepNoLie_def {N : ℕ} [NeZero N] (R dt : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    bcStepNoLie R dt x i = x i + (dt / (N : ℝ)) * bcPeerInteraction R x i := rfl

/-- Agreement of `bcStepNoLie` with `liarEulerStep` when `i ≠ 0` and `R < |y - x i|`. -/
lemma bcStepNoLie_eq_liarEulerStep {N : ℕ} [NeZero N] {R dt y : ℝ} {x : Fin N → ℝ} {i : Fin N}
    (hi : i ≠ 0) (hy : R < |y - x i|) :
    bcStepNoLie R dt x i =
      liarEulerStep (fun a b ↦ boundedConfidenceKernel R (b - a)) dt x (fun _ ↦ y) i := by
  rw [bcStepNoLie_def, bcPeerInteraction_def, liarEulerStep_of_ne_zero _ _ _ _ hi,
    boundedConfidenceKernel_of_gt hy, zero_mul, zero_add]

/-- Unconstrained optimal lie `ỹ_i^n` obtained by solving `eq:bounded-con-control` together with
`eq:xn1-withlie`. -/
def bcUnconstrainedLie (N_val dt ν xd xi Ai : ℝ) : ℝ :=
  xd - ((dt / N_val) / (ν + (dt / N_val) ^ 2)) * ((1 - dt / N_val) * (xi - xd) + (dt / N_val) * Ai)

lemma bcUnconstrainedLie_def (N_val dt ν xd xi Ai : ℝ) :
    bcUnconstrainedLie N_val dt ν xd xi Ai =
      xd - ((dt / N_val) / (ν + (dt / N_val) ^ 2)) *
        ((1 - dt / N_val) * (xi - xd) + (dt / N_val) * Ai) := rfl

/-- `bcUnconstrainedLie` solves the coupled optimality relation `eq:bounded-con-control`. -/
lemma bcUnconstrainedLie_fixed_point {N_val dt ν xd xi Ai : ℝ} (hN : N_val ≠ 0) (hν : ν ≠ 0)
    (hden : ν + (dt / N_val) ^ 2 ≠ 0) :
    let yTilde := bcUnconstrainedLie N_val dt ν xd xi Ai
    yTilde = xd - (dt / (ν * N_val)) * ((xi + (dt / N_val) * ((yTilde - xi) + Ai)) - xd) := by
  dsimp only
  rw [bcUnconstrainedLie_def]
  have hden' : N_val ^ 2 * ν + dt ^ 2 ≠ 0 := by
    intro h0
    apply hden
    have hrew : ν + (dt / N_val) ^ 2 = (N_val ^ 2 * ν + dt ^ 2) / N_val ^ 2 := by
      field_simp [hN]
    rw [hrew, h0, zero_div]
  field_simp [hN, hν, hden']
  ring

/-- Trapezoidal cost-comparison switching condition determining whether the liar projects onto
`[x_i - R, x_i + R]` (`eq:projection-definition`). -/
def bcShouldLie (N_val dt ν xd xi yiProj Ai : ℝ) : Prop :=
  ((xi + (dt / N_val) * ((yiProj - xi) + Ai)) - xd) ^ 2 + 2 * ν * (yiProj - xd) ^ 2 <
    ((xi + (dt / N_val) * Ai) - xd) ^ 2

lemma bcShouldLie_def (N_val dt ν xd xi yiProj Ai : ℝ) :
    bcShouldLie N_val dt ν xd xi yiProj Ai =
      (((xi + (dt / N_val) * ((yiProj - xi) + Ai)) - xd) ^ 2 + 2 * ν * (yiProj - xd) ^ 2 <
        ((xi + (dt / N_val) * Ai) - xd) ^ 2) := rfl

instance (N_val dt ν xd xi yiProj Ai : ℝ) :
    Decidable (bcShouldLie N_val dt ν xd xi yiProj Ai) :=
  inferInstanceAs (Decidable (_ < _))

/-- Bounded-confidence microscopic control `y_i^n` (`eq:bounded-con-control`,
`eq:projection-definition`). -/
def bcMicroControl {N : ℕ} [NeZero N] (R : ℝ) (hR : 0 ≤ R) (dt ν xd : ℝ)
    (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  let Ai := bcPeerInteraction R x i
  let yTilde := bcUnconstrainedLie (N : ℝ) dt ν xd (x i) Ai
  let yiProj := projIntervalOn (x i - R) (x i + R) (by linarith) yTilde
  if bcShouldLie (N : ℝ) dt ν xd (x i) yiProj Ai then yiProj else xd

lemma bcMicroControl_def {N : ℕ} [NeZero N] (R : ℝ) (hR : 0 ≤ R) (dt ν xd : ℝ)
    (x : Fin N → ℝ) (i : Fin N) :
    bcMicroControl R hR dt ν xd x i =
      let Ai := bcPeerInteraction R x i
      let yTilde := bcUnconstrainedLie (N : ℝ) dt ν xd (x i) Ai
      let yiProj := projIntervalOn (x i - R) (x i + R) (by linarith) yTilde
      if bcShouldLie (N : ℝ) dt ν xd (x i) yiProj Ai then yiProj else xd := rfl

/-- `bcMicroControl` always takes values in `[x_i - R, x_i + R] ∪ {x_d}`. -/
lemma bcMicroControl_mem_or_eq_xd {N : ℕ} [NeZero N] (R : ℝ) (hR : 0 ≤ R) (dt ν xd : ℝ)
    (x : Fin N → ℝ) (i : Fin N) :
    bcMicroControl R hR dt ν xd x i ∈ Set.Icc (x i - R) (x i + R) ∨
      bcMicroControl R hR dt ν xd x i = xd := by
  rw [bcMicroControl_def]
  dsimp only
  split_ifs
  · exact Or.inl (projIntervalOn_mem (by linarith) _)
  · exact Or.inr rfl

/-- True closed-loop forward-Euler step of the microscopic bounded-confidence model
(`eq:xn1-withlie`, `eq:xn1-nolie`, `eq:projection-definition`). -/
def bcMicroStep {N : ℕ} [NeZero N] (R : ℝ) (hR : 0 ≤ R) (dt ν xd : ℝ)
    (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i = 0 then x 0
  else liarEulerStep (fun a b ↦ boundedConfidenceKernel R (b - a)) dt x
    (bcMicroControl R hR dt ν xd x) i

lemma bcMicroStep_def {N : ℕ} [NeZero N] (R : ℝ) (hR : 0 ≤ R) (dt ν xd : ℝ)
    (x : Fin N → ℝ) (i : Fin N) :
    bcMicroStep R hR dt ν xd x i =
      if i = 0 then x 0
      else liarEulerStep (fun a b ↦ boundedConfidenceKernel R (b - a)) dt x
        (bcMicroControl R hR dt ν xd x) i := rfl

/-- When the switching condition holds for `i ≠ 0`, `bcMicroStep` equals `bcStepWithLie`
evaluated at the projected lie `yiProj`. -/
lemma bcMicroStep_eq_stepWithLie_of_shouldLie {N : ℕ} [NeZero N] (R : ℝ) (hR : 0 ≤ R)
    (dt ν xd : ℝ) (x : Fin N → ℝ) {i : Fin N} (hi : i ≠ 0)
    (hlie :
      let Ai := bcPeerInteraction R x i
      let yTilde := bcUnconstrainedLie (N : ℝ) dt ν xd (x i) Ai
      let yiProj := projIntervalOn (x i - R) (x i + R) (by linarith) yTilde
      bcShouldLie (N : ℝ) dt ν xd (x i) yiProj Ai) :
    let Ai := bcPeerInteraction R x i
    let yTilde := bcUnconstrainedLie (N : ℝ) dt ν xd (x i) Ai
    let yiProj := projIntervalOn (x i - R) (x i + R) (by linarith) yTilde
    bcMicroStep R hR dt ν xd x i = bcStepWithLie R dt x yiProj i := by
  dsimp only at hlie ⊢
  set Ai := bcPeerInteraction R x i
  set yTilde := bcUnconstrainedLie (N : ℝ) dt ν xd (x i) Ai
  set yiProj := projIntervalOn (x i - R) (x i + R) (by linarith) yTilde
  have hctrl : bcMicroControl R hR dt ν xd x i = yiProj := by
    rw [bcMicroControl_def]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hlie h
  have hmem : yiProj ∈ Set.Icc (x i - R) (x i + R) := projIntervalOn_mem (by linarith) yTilde
  have hy : |yiProj - x i| ≤ R := abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  rw [bcMicroStep_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
    bcStepWithLie_eq_liarEulerStep hi hy,
    liarEulerStep_of_ne_zero _ _ _ _ hi, liarEulerStep_of_ne_zero _ _ _ _ hi, hctrl]

/-- When the switching condition fails for `i ≠ 0`, `bcMicroStep` communicates with `x_d` if
`|x_d - x_i| ≤ R` and otherwise evolves without liar influence (`bcStepNoLie`). -/
lemma bcMicroStep_eq_of_not_shouldLie {N : ℕ} [NeZero N] (R : ℝ) (hR : 0 ≤ R)
    (dt ν xd : ℝ) (x : Fin N → ℝ) {i : Fin N} (hi : i ≠ 0)
    (hnolie :
      let Ai := bcPeerInteraction R x i
      let yTilde := bcUnconstrainedLie (N : ℝ) dt ν xd (x i) Ai
      let yiProj := projIntervalOn (x i - R) (x i + R) (by linarith) yTilde
      ¬ bcShouldLie (N : ℝ) dt ν xd (x i) yiProj Ai) :
    bcMicroStep R hR dt ν xd x i =
      if |xd - x i| ≤ R then bcStepWithLie R dt x xd i else bcStepNoLie R dt x i := by
  dsimp only at hnolie
  have hctrl : bcMicroControl R hR dt ν xd x i = xd := by
    rw [bcMicroControl_def]; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnolie
  rw [bcMicroStep_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
  split_ifs with hdist
  · rw [bcStepWithLie_eq_liarEulerStep hi hdist, liarEulerStep_of_ne_zero _ _ _ _ hi,
      liarEulerStep_of_ne_zero _ _ _ _ hi, hctrl]
  · rw [bcStepNoLie_eq_liarEulerStep (y := xd) hi (lt_of_not_ge hdist),
      liarEulerStep_of_ne_zero _ _ _ _ hi, liarEulerStep_of_ne_zero _ _ _ _ hi, hctrl]

/-! ### Critical Regularisation Threshold `ν̃(R)` and Monotonicity Discrepancy -/

/-- Critical regularisation threshold `ν̃` guaranteeing communication with an extreme agent `K`
(`eq:tildenu`). -/
def nuTilde (N_val dt R xd xK AK : ℝ) : ℝ :=
  (dt / N_val) *
    ((R * |xK - xd| - (dt / N_val) * R * ((1 / 2 : ℝ) * R - Real.sign (xK - xd) * AK)) /
      (R - |xK - xd|) ^ 2)

lemma nuTilde_def (N_val dt R xd xK AK : ℝ) :
    nuTilde N_val dt R xd xK AK =
      (dt / N_val) *
        ((R * |xK - xd| - (dt / N_val) * R * ((1 / 2 : ℝ) * R - Real.sign (xK - xd) * AK)) /
          (R - |xK - xd|) ^ 2) := rfl

private lemma sign_sq_of_ne_zero {z : ℝ} (hz : z ≠ 0) : Real.sign z ^ 2 = 1 := by
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · simp [Real.sign_of_neg hlt]
  · exact absurd rfl hz
  · simp [Real.sign_of_pos hgt]

private lemma sign_mul_self_eq_abs (z : ℝ) : Real.sign z * z = |z| := by
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · simp [Real.sign_of_neg hlt, abs_of_neg hlt]
  · simp
  · simp [Real.sign_of_pos hgt, abs_of_pos hgt]

/-- **Proposition 5.1(a)** (`prop:nu-cond-boundedcon`, `eq:conditiononnu`): for
`|x_K - x_d| > R > 0` and boundary lie `y_K = x_K - sgn(x_K - x_d) R`, the switching inequality
holds if and only if `ν < ν̃`. -/
theorem bcShouldLie_boundary_iff_lt_nuTilde {N_val dt ν R xd xK AK : ℝ}
    (hN : 0 < N_val) (hdt : 0 < dt) (hR : 0 < R) (hK : R < |xK - xd|) :
    let yK := xK - Real.sign (xK - xd) * R
    bcShouldLie N_val dt ν xd xK yK AK ↔ ν < nuTilde N_val dt R xd xK AK := by
  dsimp only
  rw [bcShouldLie_def, nuTilde_def]
  set d := xK - xd
  set s := Real.sign d
  set c := dt / N_val
  have hd_ne : d ≠ 0 := abs_pos.mp (hR.trans hK)
  have hs2 : s ^ 2 = 1 := sign_sq_of_ne_zero hd_ne
  have hsd : s * d = |d| := sign_mul_self_eq_abs d
  have hc_pos : 0 < c := div_pos hdt hN
  have hden_ne : R - |d| ≠ 0 := by linarith
  have hden_pos : 0 < (R - |d|) ^ 2 := sq_pos_of_ne_zero hden_ne
  have hyK_sub_xd_sq : (xK - s * R - xd) ^ 2 = (R - |d|) ^ 2 := by
    calc
      (xK - s * R - xd) ^ 2 = (d - s * R) ^ 2 := by dsimp only [d]; ring
      _ = d ^ 2 - 2 * R * (s * d) + s ^ 2 * R ^ 2 := by ring
      _ = |d| ^ 2 - 2 * R * |d| + 1 * R ^ 2 := by rw [sq_abs, hsd, hs2]
      _ = (R - |d|) ^ 2 := by ring
  have hquad :
      ((xK + c * ((xK - s * R - xK) + AK)) - xd) ^ 2 - ((xK + c * AK) - xd) ^ 2 =
        -2 * c * (R * |d| - c * R * ((1 / 2 : ℝ) * R - s * AK)) := by
    calc
      ((xK + c * ((xK - s * R - xK) + AK)) - xd) ^ 2 - ((xK + c * AK) - xd) ^ 2
          = (d + c * AK - c * s * R) ^ 2 - (d + c * AK) ^ 2 := by dsimp only [d]; ring
      _ = -2 * c * R * (s * d) - 2 * c ^ 2 * R * (s * AK) + c ^ 2 * s ^ 2 * R ^ 2 := by ring
      _ = -2 * c * R * |d| - 2 * c ^ 2 * R * (s * AK) + c ^ 2 * 1 * R ^ 2 := by rw [hsd, hs2]
      _ = -2 * c * (R * |d| - c * R * ((1 / 2 : ℝ) * R - s * AK)) := by ring
  rw [hyK_sub_xd_sq, ← mul_div_assoc]
  constructor
  · intro hlt
    have h1 : 2 * ν * (R - |d|) ^ 2 <
        2 * c * (R * |d| - c * R * ((1 / 2 : ℝ) * R - s * AK)) := by linarith [hquad]
    have h2 : ν * (R - |d|) ^ 2 <
        c * (R * |d| - c * R * ((1 / 2 : ℝ) * R - s * AK)) := by linarith
    rw [lt_div_iff₀ hden_pos]; exact h2
  · intro hlt
    rw [lt_div_iff₀ hden_pos] at hlt
    have h1 : 2 * ν * (R - |d|) ^ 2 <
        2 * c * (R * |d| - c * R * ((1 / 2 : ℝ) * R - s * AK)) := by linarith
    linarith [hquad]

/-- **Proposition 5.1(a)** stated directly in terms of `bcStepWithLie` and `bcStepNoLie`
(`eq:conditiononnu`). -/
theorem bcStepWithLie_lt_bcStepNoLie_iff_lt_nuTilde {N : ℕ} [NeZero N] {dt ν R xd : ℝ}
    {x : Fin N → ℝ} {k : Fin N} (hdt : 0 < dt) (hR : 0 < R) (hK : R < |x k - xd|) :
    let yK := x k - Real.sign (x k - xd) * R
    (bcStepWithLie R dt x yK k - xd) ^ 2 + 2 * ν * (yK - xd) ^ 2 <
      (bcStepNoLie R dt x k - xd) ^ 2 ↔
    nuTilde (N : ℝ) dt R xd (x k) (bcPeerInteraction R x k) > ν := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  simpa [bcStepWithLie_def, bcStepNoLie_def, bcShouldLie_def, gt_iff_lt] using
    bcShouldLie_boundary_iff_lt_nuTilde (AK := bcPeerInteraction R x k) hN hdt hR hK

/-- Lower bound `sgn(x_i - x_d) A_i ≥ -N R` for any truth-telling agent `i` with
`|x_i - x_d| > R`. -/
lemma neg_mul_le_sign_mul_bcPeerInteraction_of_gt {N : ℕ} [NeZero N] {R xd : ℝ}
    {x : Fin N → ℝ} {i : Fin N} (hR : 0 < R) (hi : R < |x i - xd|) :
    -(N : ℝ) * R ≤ Real.sign (x i - xd) * bcPeerInteraction R x i := by
  rw [bcPeerInteraction_def, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.univ.erase 0,
      -R ≤ Real.sign (x i - xd) * (boundedConfidenceKernel R (x j - x i) * (x j - x i)) := by
    intro j _
    by_cases hdist : |x j - x i| ≤ R
    · rw [boundedConfidenceKernel_of_le hdist, one_mul]
      rw [abs_le] at hdist
      rcases lt_trichotomy (x i - xd) 0 with hlt | heq | hgt
      · simp only [Real.sign_of_neg hlt, neg_one_mul]; linarith [hdist.2]
      · exfalso; simp [heq] at hi; linarith
      · simp only [Real.sign_of_pos hgt, one_mul]; linarith [hdist.1]
    · rw [boundedConfidenceKernel_of_gt (lt_of_not_ge hdist), zero_mul, mul_zero]; linarith
  have hsum : ∑ _j ∈ Finset.univ.erase (0 : Fin N), (-R) ≤
      ∑ j ∈ Finset.univ.erase (0 : Fin N),
        Real.sign (x i - xd) * (boundedConfidenceKernel R (x j - x i) * (x j - x i)) :=
    Finset.sum_le_sum hterm
  have hcard : ((Finset.univ.erase (0 : Fin N)).card : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr
      ((Finset.card_erase_le).trans_eq (by rw [Finset.card_univ, Fintype.card_fin]))
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  nlinarith

/-- Lower bound `sgn(x_k - x_d) A_k ≥ -N R` for an extreme truth-telling agent `k` maximizing
`j ↦ |x_j - x_d|` over truth-telling agents (`sec:bounded-conf-micro`, line 964). -/
theorem neg_mul_le_sign_mul_bcPeerInteraction {N : ℕ} [NeZero N] {R xd : ℝ} {x : Fin N → ℝ}
    {k : Fin N} (hR : 0 < R)
    (_hmax : ∀ j ∈ Finset.univ.erase 0, |x j - xd| ≤ |x k - xd|)
    (hK : R < |x k - xd|) :
    -(N : ℝ) * R ≤ Real.sign (x k - xd) * bcPeerInteraction R x k :=
  neg_mul_le_sign_mul_bcPeerInteraction_of_gt hR hK

/-- Positivity of `ν̃` for `0 < Δt < 2N / (2N + 1)` when `k` is an extreme truth-telling agent with
`|x_k - x_d| > R > 0` (`sec:bounded-conf-micro`, lines 961–968). -/
theorem nuTilde_pos {N : ℕ} [NeZero N] (dt R xd : ℝ) {x : Fin N → ℝ} {k : Fin N}
    (hdt0 : 0 < dt) (hdt1 : dt < 2 * (N : ℝ) / (2 * (N : ℝ) + 1))
    (hR : 0 < R) (hmax : ∀ j ∈ Finset.univ.erase 0, |x j - xd| ≤ |x k - xd|)
    (hK : R < |x k - xd|) :
    0 < nuTilde (N : ℝ) dt R xd (x k) (bcPeerInteraction R x k) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h2N1 : 0 < 2 * (N : ℝ) + 1 := by linarith
  have hA := neg_mul_le_sign_mul_bcPeerInteraction hR hmax hK
  rw [nuTilde_def]
  have hc_pos : 0 < dt / (N : ℝ) := div_pos hdt0 hN
  have hden_pos : 0 < (R - |x k - xd|) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hdt_bound : dt * (2 * (N : ℝ) + 1) < 2 * (N : ℝ) := (lt_div_iff₀ h2N1).mp hdt1
  have hstep1 :
      (dt / (N : ℝ)) * R * ((1 / 2 : ℝ) * R - Real.sign (x k - xd) * bcPeerInteraction R x k) ≤
        (dt / (N : ℝ)) * R * ((1 / 2 : ℝ) * R + (N : ℝ) * R) := by gcongr; linarith
  have hstep2 : (dt / (N : ℝ)) * R * ((1 / 2 : ℝ) * R + (N : ℝ) * R) < R ^ 2 := by
    have heq :
        (dt / (N : ℝ)) * R * ((1 / 2 : ℝ) * R + (N : ℝ) * R) =
          (dt * (2 * (N : ℝ) + 1) / (2 * (N : ℝ))) * R ^ 2 := by field_simp [hN.ne']; ring
    rw [heq]
    have hfrac : dt * (2 * (N : ℝ) + 1) / (2 * (N : ℝ)) < 1 := by
      rw [div_lt_one (by linarith)]; exact hdt_bound
    nlinarith [sq_pos_of_pos hR]
  have hR2 : R ^ 2 < R * |x k - xd| := by nlinarith
  have hnum_pos :
      0 < R * |x k - xd| -
        (dt / (N : ℝ)) * R *
          ((1 / 2 : ℝ) * R - Real.sign (x k - xd) * bcPeerInteraction R x k) := by linarith
  exact mul_pos hc_pos (div_pos hnum_pos hden_pos)

/-- **Discrepancy (`main.tex:972`)**: `ν̃(R)` is NOT globally increasing in `R` on
`(0, |x_K - x_d|)` for `0 < Δt < 2N / (2N + 1)`, because increasing `R` across `|x_j - x_K|`
brings a closer peer into agent `K`'s confidence interval, causing `sgn(x_K - x_d) A_K^0(R)` to
jump downward. -/
theorem nuTilde_not_monotone_in_R :
    let x : Fin 3 → ℝ := ![0, 4 / 5, 11 / 20]
    let R₁ : ℝ := 249 / 1000
    let R₂ : ℝ := 1 / 4
    let dt : ℝ := 1 / 2
    let xd : ℝ := 0
    0 < R₁ ∧ R₁ < R₂ ∧ R₂ < |x 1 - xd| ∧
      (∀ j ∈ Finset.univ.erase 0, |x j - xd| ≤ |x 1 - xd|) ∧
      dt < 2 * (3 : ℝ) / (2 * (3 : ℝ) + 1) ∧
      nuTilde 3 dt R₂ xd (x 1) (bcPeerInteraction R₂ x 1) <
        nuTilde 3 dt R₁ xd (x 1) (bcPeerInteraction R₁ x 1) := by
  dsimp only
  set x : Fin 3 → ℝ := ![0, 4 / 5, 11 / 20]
  have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have hx1 : x 1 = 4 / 5 := rfl
  have hx2 : x 2 = 11 / 20 := rfl
  have hA1 : bcPeerInteraction (249 / 1000) x 1 = 0 := by
    rw [bcPeerInteraction_def, herase, Finset.sum_pair (by decide), hx1, hx2,
      boundedConfidenceKernel_def, boundedConfidenceKernel_def]
    norm_num
  have hA2 : bcPeerInteraction (1 / 4) x 1 = -(1 / 4) := by
    rw [bcPeerInteraction_def, herase, Finset.sum_pair (by decide), hx1, hx2,
      boundedConfidenceKernel_def, boundedConfidenceKernel_def]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num, ?_⟩
  · rw [hx1]; norm_num
  · intro j hj
    rw [herase, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num [hx1, hx2]
  · rw [hA1, hA2, hx1, nuTilde_def, nuTilde_def]
    norm_num [Real.sign_of_pos]

/-- **Sharp Repaired Monotonicity (`main.tex:972`)**: `ν̃` strictly increases from `(R₁, AK₁)` to
`(R₂, AK₂)` on `(0, |x_K - x_d|)` for `0 < Δt < 2N / (2N + 1)` whenever `sgn(x_K - x_d) AK₁ ≥ -N R₁`
and `sgn(x_K - x_d) AK₁ ≤ sgn(x_K - x_d) AK₂`. -/
theorem nuTilde_strictMonoOn_R_of_peer_le {N_val dt R₁ R₂ xd xK AK₁ AK₂ : ℝ}
    (hN : 0 < N_val) (hdt0 : 0 < dt) (hdt1 : dt < 2 * N_val / (2 * N_val + 1))
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hR₂ : R₂ < |xK - xd|)
    (hA₁ : -N_val * R₁ ≤ Real.sign (xK - xd) * AK₁)
    (hA₁₂ : Real.sign (xK - xd) * AK₁ ≤ Real.sign (xK - xd) * AK₂) :
    nuTilde N_val dt R₁ xd xK AK₁ < nuTilde N_val dt R₂ xd xK AK₂ := by
  set D := |xK - xd|
  set S₁ := Real.sign (xK - xd) * AK₁
  set c := dt / N_val
  have hc_pos : 0 < c := div_pos hdt0 hN
  have h2N1 : 0 < 2 * N_val + 1 := by linarith
  have hdt_bound : dt * (2 * N_val + 1) < 2 * N_val := (lt_div_iff₀ h2N1).mp hdt1
  have hden₁ : 0 < (R₁ - D) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hden₂ : 0 < (R₂ - D) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hstep1 : nuTilde N_val dt R₁ xd xK AK₁ < nuTilde N_val dt R₂ xd xK AK₁ := by
    rw [nuTilde_def, nuTilde_def, mul_lt_mul_iff_right₀ hc_pos, div_lt_div_iff₀ hden₁ hden₂]
    set α := dt
    set β := dt / (2 * N_val)
    have hβ_pos : 0 < β := div_pos hdt0 (by linarith)
    have hαβ : α + β < 1 := by
      have : α + β = dt * (2 * N_val + 1) / (2 * N_val) := by dsimp [α, β]; field_simp [hN.ne']
      rw [this, div_lt_one (by linarith)]; exact hdt_bound
    have hD_pos : 0 < D := by linarith
    have hD2_gt : 0 < D ^ 2 - R₁ * R₂ := by nlinarith
    have hDR1_pos : 0 < D - R₁ := by linarith
    have hDR2_pos : 0 < D - R₂ := by linarith
    have hR21_pos : 0 < R₂ - R₁ := by linarith
    have hcS : -α * R₁ ≤ c * S₁ := by
      have h1 : (dt / N_val) * (-N_val * R₁) ≤ (dt / N_val) * S₁ :=
        mul_le_mul_of_nonneg_left hA₁ hc_pos.le
      have h2 : (dt / N_val) * (-N_val * R₁) = -α * R₁ := by dsimp [α]; field_simp [hN.ne']
      linarith
    have hpoly_decomp :
        (R₂ * D - c * R₂ * ((1 / 2 : ℝ) * R₂ - S₁)) * (R₁ - D) ^ 2 -
          (R₁ * D - c * R₁ * ((1 / 2 : ℝ) * R₁ - S₁)) * (R₂ - D) ^ 2 =
        (R₂ - R₁) * ((D + c * S₁) * (D ^ 2 - R₁ * R₂) - β * D * (D * (R₁ + R₂) - 2 * R₁ * R₂)) := by
      dsimp [c, β]; field_simp [hN.ne']; ring
    have hbracket_lb :
        (D - α * R₁) * (D ^ 2 - R₁ * R₂) - β * D * (D * (R₁ + R₂) - 2 * R₁ * R₂) ≤
          (D + c * S₁) * (D ^ 2 - R₁ * R₂) - β * D * (D * (R₁ + R₂) - 2 * R₁ * R₂) := by
      gcongr; linarith
    have hbracket_id :
        (D - α * R₁) * (D ^ 2 - R₁ * R₂) - β * D * (D * (R₁ + R₂) - 2 * R₁ * R₂) =
          (1 - α - β) * D * (D ^ 2 - R₁ * R₂) +
            α * (D - R₁) * (D ^ 2 - R₁ * R₂) +
            β * D * (D - R₁) * (D - R₂) := by ring
    have ht1 : 0 < (1 - α - β) * D * (D ^ 2 - R₁ * R₂) :=
      mul_pos (mul_pos (by linarith) hD_pos) hD2_gt
    have ht2 : 0 < α * (D - R₁) * (D ^ 2 - R₁ * R₂) :=
      mul_pos (mul_pos hdt0 hDR1_pos) hD2_gt
    have ht3 : 0 < β * D * (D - R₁) * (D - R₂) :=
      mul_pos (mul_pos (mul_pos hβ_pos hD_pos) hDR1_pos) hDR2_pos
    have hdiff_pos :
        0 < (R₂ * D - c * R₂ * ((1 / 2 : ℝ) * R₂ - S₁)) * (R₁ - D) ^ 2 -
          (R₁ * D - c * R₁ * ((1 / 2 : ℝ) * R₁ - S₁)) * (R₂ - D) ^ 2 := by
      rw [hpoly_decomp]; exact mul_pos hR21_pos (by linarith [hbracket_lb, hbracket_id])
    linarith
  have hstep2 : nuTilde N_val dt R₂ xd xK AK₁ ≤ nuTilde N_val dt R₂ xd xK AK₂ := by
    rw [nuTilde_def, nuTilde_def]
    have hR₂_pos : 0 < R₂ := hR₁.trans hR₁₂
    gcongr
  exact hstep1.trans_le hstep2

/-- Piecewise monotonicity of `ν̃(R)` on any interval `[R₁, R₂] ⊂ (0, |x_k - x_d|)` where the
peer interaction sum `bcPeerInteraction R x k` is constant (`main.tex:972`). -/
theorem nuTilde_strictMonoOn_R_of_eq_peer {N : ℕ} [NeZero N] (dt R₁ R₂ xd : ℝ)
    {x : Fin N → ℝ} {k : Fin N}
    (hdt0 : 0 < dt) (hdt1 : dt < 2 * (N : ℝ) / (2 * (N : ℝ) + 1))
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hR₂ : R₂ < |x k - xd|)
    (hmax : ∀ j ∈ Finset.univ.erase 0, |x j - xd| ≤ |x k - xd|)
    (hpeer : bcPeerInteraction R₁ x k = bcPeerInteraction R₂ x k) :
    nuTilde (N : ℝ) dt R₁ xd (x k) (bcPeerInteraction R₁ x k) <
      nuTilde (N : ℝ) dt R₂ xd (x k) (bcPeerInteraction R₂ x k) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hA₁ := neg_mul_le_sign_mul_bcPeerInteraction hR₁ hmax (hR₁₂.trans hR₂)
  exact nuTilde_strictMonoOn_R_of_peer_le hN hdt0 hdt1 hR₁ hR₁₂ hR₂ hA₁ (by rw [hpeer])

/-! ### Maximum Deviation and Closed-Loop Consensus Convergence -/

/-- Maximum distance `max_{i ≠ 0} |x_i - x_d|` of truth-telling agents from `x_d`. -/
def bcMaxDeviation {N : ℕ} [NeZero N] (hN : 2 ≤ N) (xd : ℝ) (x : Fin N → ℝ) : ℝ :=
  (Finset.univ.erase 0).sup'
    (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      omega))
    (fun i ↦ |x i - xd|)

lemma bcMaxDeviation_def {N : ℕ} [NeZero N] (hN : 2 ≤ N) (xd : ℝ) (x : Fin N → ℝ) :
    bcMaxDeviation hN xd x =
      (Finset.univ.erase 0).sup'
        (Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
          omega))
        (fun i ↦ |x i - xd|) := rfl

lemma abs_sub_le_bcMaxDeviation {N : ℕ} [NeZero N] (hN : 2 ≤ N) (xd : ℝ) (x : Fin N → ℝ)
    {i : Fin N} (hi : i ∈ Finset.univ.erase 0) :
    |x i - xd| ≤ bcMaxDeviation hN xd x :=
  Finset.le_sup' (fun j ↦ |x j - xd|) hi

lemma bcMaxDeviation_nonneg {N : ℕ} [NeZero N] (hN : 2 ≤ N) (xd : ℝ) (x : Fin N → ℝ) :
    0 ≤ bcMaxDeviation hN xd x := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp
    (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin N)), Finset.card_univ,
        Fintype.card_fin]
      omega)
  exact (abs_nonneg _).trans (abs_sub_le_bcMaxDeviation hN xd x hi)

/-- One-step deviation bound for `bcStepWithLie` in terms of `bcMaxDeviation` and `|y - x_d|`. -/
lemma abs_bcStepWithLie_sub_bound {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R dt xd y : ℝ} {x : Fin N → ℝ} {i : Fin N}
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hi : i ∈ Finset.univ.erase 0) :
    |bcStepWithLie R dt x y i - xd| ≤
      (1 - dt / (N : ℝ)) * bcMaxDeviation hN xd x + (dt / (N : ℝ)) * |y - xd| := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc_pos : 0 < dt / (N : ℝ) := div_pos hdt0 hNpos
  set M := bcMaxDeviation hN xd x
  set S := (Finset.univ.erase 0).filter (fun j ↦ |x j - x i| ≤ R)
  have hpeer : bcPeerInteraction R x i = ∑ j ∈ S, ((x j - xd) - (x i - xd)) := by
    rw [bcPeerInteraction_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hdist : |x j - x i| ≤ R
    · simp [hdist]
    · simp [boundedConfidenceKernel_of_gt (lt_of_not_ge hdist), hdist]
  have hdecomp :
      bcStepWithLie R dt x y i - xd =
        (1 - (dt / (N : ℝ)) * (1 + (S.card : ℝ))) * (x i - xd) +
          (dt / (N : ℝ)) * (y - xd) +
          (dt / (N : ℝ)) * ∑ j ∈ S, (x j - xd) := by
    rw [bcStepWithLie_def, hpeer, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hS_sub : S ⊆ Finset.univ.erase 0 := Finset.filter_subset _ _
  have hS_card_nat : S.card ≤ N - 1 :=
    (Finset.card_le_card hS_sub).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin])
  have hS_card : 1 + (S.card : ℝ) ≤ (N : ℝ) := by
    have : (S.card : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hS_card_nat
    rw [Nat.cast_sub (by omega), Nat.cast_one] at this; linarith
  have hw0 : 0 ≤ 1 - (dt / (N : ℝ)) * (1 + (S.card : ℝ)) := by
    have hmul : (dt / (N : ℝ)) * (1 + (S.card : ℝ)) ≤ (dt / (N : ℝ)) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hS_card hc_pos.le
    have hdtN : (dt / (N : ℝ)) * (N : ℝ) = dt := div_mul_cancel₀ dt hNpos.ne'
    linarith [hmul, hdtN, hdt1]
  have hsum_abs : |∑ j ∈ S, (x j - xd)| ≤ (S.card : ℝ) * M := by
    calc
      |∑ j ∈ S, (x j - xd)| ≤ ∑ j ∈ S, |x j - xd| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S, M := Finset.sum_le_sum fun j hj ↦ abs_sub_le_bcMaxDeviation hN xd x (hS_sub hj)
      _ = (S.card : ℝ) * M := by simp [nsmul_eq_mul]
  rw [hdecomp]
  calc
    |(1 - (dt / (N : ℝ)) * (1 + (S.card : ℝ))) * (x i - xd) +
        (dt / (N : ℝ)) * (y - xd) + (dt / (N : ℝ)) * ∑ j ∈ S, (x j - xd)|
      ≤ |(1 - (dt / (N : ℝ)) * (1 + (S.card : ℝ))) * (x i - xd) + (dt / (N : ℝ)) * (y - xd)| +
          |(dt / (N : ℝ)) * ∑ j ∈ S, (x j - xd)| := abs_add_le _ _
    _ ≤ |(1 - (dt / (N : ℝ)) * (1 + (S.card : ℝ))) * (x i - xd)| +
          |(dt / (N : ℝ)) * (y - xd)| + |(dt / (N : ℝ)) * ∑ j ∈ S, (x j - xd)| := by
          gcongr; exact abs_add_le _ _
    _ = (1 - (dt / (N : ℝ)) * (1 + (S.card : ℝ))) * |x i - xd| +
          (dt / (N : ℝ)) * |y - xd| + (dt / (N : ℝ)) * |∑ j ∈ S, (x j - xd)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_pos hc_pos]
    _ ≤ (1 - (dt / (N : ℝ)) * (1 + (S.card : ℝ))) * M +
          (dt / (N : ℝ)) * |y - xd| + (dt / (N : ℝ)) * ((S.card : ℝ) * M) := by
          gcongr; exact abs_sub_le_bcMaxDeviation hN xd x hi
    _ = (1 - dt / (N : ℝ)) * M + (dt / (N : ℝ)) * |y - xd| := by ring

/-- Non-expansiveness of the maximum deviation `max_{i ≠ 0} |x_i - x_d|` whenever each announced
opinion `y_i` lies on the segment between `x_d` and `x_i` (`sec:bounded-conf-micro`, line 944). -/
theorem bcMaxDeviation_step_le_of_segment {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R dt xd : ℝ} {x y : Fin N → ℝ}
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1)
    (hseg : ∀ i ∈ Finset.univ.erase 0, y i ∈ segment ℝ xd (x i)) :
    bcMaxDeviation hN xd (fun i ↦ bcStepWithLie R dt x (y i) i) ≤ bcMaxDeviation hN xd x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc_pos : 0 < dt / (N : ℝ) := div_pos hdt0 hNpos
  rw [bcMaxDeviation, Finset.sup'_le_iff]
  intro i hi
  obtain ⟨a, b, ha, hb, hab, hyi⟩ := hseg i hi
  have hy_sub : y i - xd = b * (x i - xd) := by
    have ha' : a = 1 - b := by linarith
    rw [← hyi, ha']; simp only [smul_eq_mul]; ring
  have hy_abs : |y i - xd| ≤ bcMaxDeviation hN xd x := by
    rw [hy_sub, abs_mul, abs_of_nonneg hb]
    calc
      b * |x i - xd| ≤ 1 * |x i - xd| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |x i - xd| := one_mul _
      _ ≤ bcMaxDeviation hN xd x := abs_sub_le_bcMaxDeviation hN xd x hi
  calc
    |bcStepWithLie R dt x (y i) i - xd|
      ≤ (1 - dt / (N : ℝ)) * bcMaxDeviation hN xd x + (dt / (N : ℝ)) * |y i - xd| :=
        abs_bcStepWithLie_sub_bound hN hdt0 hdt1 hi
    _ ≤ (1 - dt / (N : ℝ)) * bcMaxDeviation hN xd x + (dt / (N : ℝ)) * bcMaxDeviation hN xd x := by
        gcongr
    _ = bcMaxDeviation hN xd x := by ring

/-- One-step geometric contraction of `max_{i ≠ 0} |x_i - x_d|` by factor `1 - Δt / N` when the
liar presents `x_d` inside each agent's bounded-confidence neighborhood (`prop:nu-cond-boundedcon`,
line 917). -/
theorem bcMaxDeviation_step_le_of_target {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R dt xd : ℝ} {x : Fin N → ℝ} (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) :
    bcMaxDeviation hN xd (fun i ↦ bcStepWithLie R dt x xd i) ≤
      (1 - dt / (N : ℝ)) * bcMaxDeviation hN xd x := by
  rw [bcMaxDeviation, Finset.sup'_le_iff]
  intro i hi
  have h := abs_bcStepWithLie_sub_bound (R := R) (x := x) (xd := xd) (y := xd) hN hdt0 hdt1 hi
  simpa using h

/-- **Proposition 5.1(b)** (`prop:nu-cond-boundedcon`, line 917): when the liar communicates with
all truth-telling agents (`|x_i^n - x_d| ≤ R` and `y_i^n = x_d`) with `0 < Δt ≤ 1`, the maximum
opinion deviation contracts geometrically and every truth-telling agent converges to `x_d`. -/
theorem bcConsensus_tendsto {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R dt xd : ℝ} {x : ℕ → Fin N → ℝ}
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1)
    (hstep : ∀ n (i : Fin N), i ≠ 0 → x (n + 1) i = bcStepWithLie R dt (x n) xd i) :
    (∀ n, bcMaxDeviation hN xd (x n) ≤ (1 - dt / (N : ℝ)) ^ n * bcMaxDeviation hN xd (x 0)) ∧
      ∀ i ∈ Finset.univ.erase 0, Filter.Tendsto (fun n ↦ x n i) Filter.atTop (nhds xd) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hc_pos : 0 < dt / (N : ℝ) := div_pos hdt0 hNpos
  have hc_lt1 : dt / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (by linarith)
  have hq0 : 0 ≤ 1 - dt / (N : ℝ) := by linarith
  have hq1 : 1 - dt / (N : ℝ) < 1 := by linarith
  have hdecay : ∀ n,
      bcMaxDeviation hN xd (x n) ≤ (1 - dt / (N : ℝ)) ^ n * bcMaxDeviation hN xd (x 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : bcMaxDeviation hN xd (x (n + 1)) ≤
          (1 - dt / (N : ℝ)) * bcMaxDeviation hN xd (x n) := by
        rw [bcMaxDeviation, Finset.sup'_le_iff]
        intro i hi
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        rw [hstep n i hi0]
        exact
          (abs_bcStepWithLie_sub_bound (R := R) (x := x n) (xd := xd) (y := xd) hN hdt0 hdt1 hi)
            |>.trans_eq (by simp)
      calc
        bcMaxDeviation hN xd (x (n + 1))
          ≤ (1 - dt / (N : ℝ)) * bcMaxDeviation hN xd (x n) := h1
        _ ≤ (1 - dt / (N : ℝ)) * ((1 - dt / (N : ℝ)) ^ n * bcMaxDeviation hN xd (x 0)) :=
            mul_le_mul_of_nonneg_left ih hq0
        _ = (1 - dt / (N : ℝ)) ^ (n + 1) * bcMaxDeviation hN xd (x 0) := by ring
  refine ⟨hdecay, fun i hi ↦ ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 - dt / (N : ℝ)) ^ n * bcMaxDeviation hN xd (x 0))
      Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (bcMaxDeviation hN xd (x 0))
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hzero
  rw [Real.dist_eq]
  exact (abs_sub_le_bcMaxDeviation hN xd (x n) hi).trans (hdecay n)

end Papers.arxiv_2512_11617
