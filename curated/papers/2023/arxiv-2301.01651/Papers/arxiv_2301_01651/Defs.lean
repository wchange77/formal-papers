/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Cacciola, Antonio Frangioni, Masoud
   Asgharian, Alireza Ghaffari, Vahid Partovi Nia, "On the Convergence of Stochastic Gradient
   Descent in Low-precision Number Formats", arXiv:2301.01651 (v1),
   https://arxiv.org/abs/2301.01651. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.Optimization.NonsmoothOptimization.QuasiSubgradient
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions, Step-Size Formulas, and Floating-Point Reformulation (`arXiv:2301.01651v1`)

Core mathematical definitions and preliminary properties from Section 3 and
Section 4 of Matteo Cacciola, Antonio Frangioni, Masoud Asgharian,
Alireza Ghaffari, and Vahid Partovi Nia, *On the Convergence of Stochastic Gradient Descent in
Low-precision Number Formats* (`arXiv:2301.01651v1`):

1. **Deterministic error bound `gammaBound`**: the worst-case radius
   `Γ(c)` and its nonnegativity, monotonicity, and regime lemma (`1 ≤ R + S / η → c ≤ Γ(c)`).
2. **Candidate optimal step sizes**: `stepSize1`,
   `stepSize2Paper` (verbatim paper formula `√(S(c - 2S)/(1 - R²))`), `stepSize2Sharp` (repaired
   formula `√(S(2c - S)/(1 - R²))`), `stepSize3`, `stochErrorBound`, and `stochOptStepSize`.
3. **Auxiliary quadratic program of Lemma 7.1**:
   objective `quadObj`, feasibility `IsQuadObjFeasible`, sharp and paper upper bounds
   (`lemma1SharpBound`, `lemma1PaperBound`), and the quadratic descent identity
   `norm_sub_smul_sq_eq_add_quadObj`.
4. **Floating-point system and SGD rounding reformulation**: `FloatSystem`, `floatUnitRoundoff`,
   magnitude range and nearest-grid
   rounding theorem `exists_mem_floatSystem_isFloatRound` bridging to `FloatingPoint.IsFloatRound`,
   componentwise Hadamard product `hadamardMul`, `fpSgdStep`, coordinate rounding lemma
   `fpSgdStep_coord_isFloatRound`, exact reformulation `fpSgdStep_eq_absError`, and
   dimension-free norm error bounds.

## Main declarations

* `Papers.arxiv_2301_01651.gammaBound`, `gammaBound_def`, `gammaBound_pos`, `gammaBound_nonneg`,
  `gammaBound_ge_left`, `gammaBound_ge_right`, `half_eta_le_gammaBound`,
  `gammaBound_ge_of_one_le`, `add_div_lt_one_of_gammaBound_lt`, `gammaBound_mono_c`
* `Papers.arxiv_2301_01651.stepSize1`, `stepSize2Paper`, `stepSize2Sharp`, `stepSize3`,
  `stochErrorBound`, `stochOptStepSize`
* `Papers.arxiv_2301_01651.quadObj`, `IsQuadObjFeasible`, `lemma1SharpBound`,
  `lemma1PaperBound`, `norm_sub_smul_sq_eq_add_quadObj`
* `Papers.arxiv_2301_01651.FloatSystem`, `floatUnitRoundoff`, `zero_mem_floatSystem`,
  `abs_le_of_mem_floatSystem`, `exists_mem_floatSystem_isFloatRound`, `isFloatRound_of_opError`,
  `hadamardMul`, `fpSgdStep`, `fpSgdStep_coord_isFloatRound`, `fpSgdStep_eq_absError`,
  `norm_le_sqrt_dim_mul_of_coord_le`, `norm_hadamardMul_le_of_coord_le`

## Source correspondence

* Theorem 4.1 (`main.tex:408`): `gammaBound`.
* `main.tex:415-418`, Corollary 2 (`main.tex:488`): `stepSize1`, `stepSize2Paper`,
  `stepSize2Sharp`, `stepSize3`, `stochErrorBound`, `stochOptStepSize`.
* Lemma 7.1, Eq. (1)–(2) (`main.tex:734-748`): `quadObj`, `IsQuadObjFeasible`,
  `lemma1SharpBound`, `lemma1PaperBound`.
* Section 3.2, Eq. (2) (`main.tex:344-384`): `FloatSystem`,
  `floatUnitRoundoff`, `isFloatRound_of_opError`, `fpSgdStep`, `fpSgdStep_eq_absError`,
  `norm_le_sqrt_dim_mul_of_coord_le`, `norm_hadamardMul_le_of_coord_le`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_01651

/-! ### Deterministic error bound `gammaBound` -/

section GammaBound

/-- Worst-case deterministic radius bound `Γ(c)` appearing in Theorem 1 and Theorem 2
(`main.tex:408`):
`max ((η / 2) * (1 + (R + S / η) ^ 2)) ((η / 2) * (1 - (R + S / η) ^ 2) + c * (R + S / η))`. -/
noncomputable def gammaBound (R S η c : ℝ) : ℝ :=
  max ((η / 2) * (1 + (R + S / η) ^ 2))
    ((η / 2) * (1 - (R + S / η) ^ 2) + c * (R + S / η))

/-- Definitional expansion of `gammaBound`. -/
theorem gammaBound_def (R S η c : ℝ) :
    gammaBound R S η c =
      max ((η / 2) * (1 + (R + S / η) ^ 2))
        ((η / 2) * (1 - (R + S / η) ^ 2) + c * (R + S / η)) := by rfl

/-- First branch lower bound for `gammaBound`. -/
theorem gammaBound_ge_left (R S η c : ℝ) :
    (η / 2) * (1 + (R + S / η) ^ 2) ≤ gammaBound R S η c :=
  le_max_left _ _

/-- Second branch lower bound for `gammaBound`. -/
theorem gammaBound_ge_right (R S η c : ℝ) :
    (η / 2) * (1 - (R + S / η) ^ 2) + c * (R + S / η) ≤ gammaBound R S η c :=
  le_max_right _ _

/-- Whenever `0 < η`, `gammaBound R S η c` is strictly positive. -/
theorem gammaBound_pos {R S η c : ℝ} (hη : 0 < η) : 0 < gammaBound R S η c := by
  refine lt_of_lt_of_le ?_ (gammaBound_ge_left R S η c)
  positivity

/-- Whenever `0 ≤ η`, `gammaBound R S η c` is nonnegative. -/
theorem gammaBound_nonneg {R S η c : ℝ} (hη : 0 ≤ η) : 0 ≤ gammaBound R S η c := by
  refine le_trans ?_ (gammaBound_ge_left R S η c)
  positivity

/-- Lower bound `η / 2 ≤ gammaBound R S η c` when `0 ≤ η`. -/
theorem half_eta_le_gammaBound {R S η c : ℝ} (hη : 0 ≤ η) :
    η / 2 ≤ gammaBound R S η c := by
  refine le_trans ?_ (gammaBound_ge_left R S η c)
  have h1 : 1 ≤ 1 + (R + S / η) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  nlinarith

/-- If the effective perturbation radius `R + S / η` is at least `1` (with `η > 0`), then
`c ≤ gammaBound R S η c`. -/
theorem gammaBound_ge_of_one_le {R S η c : ℝ} (hη : 0 < η)
    (hge : 1 ≤ R + S / η) : c ≤ gammaBound R S η c := by
  set r := R + S / η
  rcases eq_or_lt_of_le hge with hr | hr
  · refine le_trans ?_ (gammaBound_ge_right R S η c)
    change c ≤ (η / 2) * (1 - r ^ 2) + c * r
    rw [← hr]
    linarith
  · by_cases hright : c ≤ (η / 2) * (1 - r ^ 2) + c * r
    · exact hright.trans (gammaBound_ge_right R S η c)
    · push Not at hright
      have hsub_pos : 0 < r - 1 := sub_pos.mpr hr
      have hcr : c * (r - 1) < (η / 2) * (r ^ 2 - 1) := by linarith
      have hfac : (η / 2) * (r ^ 2 - 1) = ((η / 2) * (r + 1)) * (r - 1) := by ring
      rw [hfac] at hcr
      have hclt : c < (η / 2) * (r + 1) := (mul_lt_mul_iff_left₀ hsub_pos).mp hcr
      have hrr : r < r ^ 2 := by nlinarith
      have hleft : (η / 2) * (r + 1) < (η / 2) * (1 + r ^ 2) := by nlinarith
      exact (hclt.trans hleft).le.trans (gammaBound_ge_left R S η c)

/-- Contrapositive of `gammaBound_ge_of_one_le`: whenever `gammaBound R S η c < c` (with `η > 0`),
the effective perturbation radius satisfies `R + S / η < 1`. -/
theorem add_div_lt_one_of_gammaBound_lt {R S η c : ℝ} (hη : 0 < η)
    (hlt : gammaBound R S η c < c) : R + S / η < 1 := by
  by_contra hge
  push Not at hge
  exact hlt.not_ge (gammaBound_ge_of_one_le hη hge)

/-- Monotonicity of `gammaBound R S η c` in the radius/diameter `c` when `R, S ≥ 0` and `η > 0`. -/
theorem gammaBound_mono_c {R S η c₁ c₂ : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hη : 0 < η)
    (hc : c₁ ≤ c₂) : gammaBound R S η c₁ ≤ gammaBound R S η c₂ := by
  unfold gammaBound
  have hpos : 0 ≤ R + S / η := add_nonneg hR (div_nonneg hS hη.le)
  exact max_le_max le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hpos))

/-- Algebraic expansion of the left branch of `gammaBound`. -/
theorem gammaBound_left_eq {R S η : ℝ} (hη : η ≠ 0) :
    (η / 2) * (1 + (R + S / η) ^ 2) = (η / 2) * (1 + R ^ 2) + S ^ 2 / (2 * η) + R * S := by
  field_simp [hη]
  ring

/-- Algebraic expansion of the right branch of `gammaBound`. -/
theorem gammaBound_right_eq {R S η c : ℝ} (hη : η ≠ 0) :
    (η / 2) * (1 - (R + S / η) ^ 2) + c * (R + S / η) =
      (η / 2) * (1 - R ^ 2) + S * (2 * c - S) / (2 * η) + R * (c - S) := by
  field_simp [hη]
  ring

end GammaBound

/-! ### Candidate step sizes and stochastic error bound -/

section StepSizes

/-- Candidate step size `η₁ = S / √(1 + R²)` (`main.tex:416`). -/
noncomputable def stepSize1 (R S : ℝ) : ℝ :=
  S / Real.sqrt (1 + R ^ 2)

/-- Definitional expansion of `stepSize1`. -/
theorem stepSize1_def (R S : ℝ) : stepSize1 R S = S / Real.sqrt (1 + R ^ 2) := by rfl

/-- Verbatim second candidate step size `η₂ = √(S (c - 2S) / (1 - R²))` from `main.tex:417`. -/
noncomputable def stepSize2Paper (R S c : ℝ) : ℝ :=
  Real.sqrt (S * (c - 2 * S) / (1 - R ^ 2))

/-- Definitional expansion of `stepSize2Paper`. -/
theorem stepSize2Paper_def (R S c : ℝ) :
    stepSize2Paper R S c = Real.sqrt (S * (c - 2 * S) / (1 - R ^ 2)) := by rfl

/-- Repaired second candidate step size `η₂* = √(S (2c - S) / (1 - R²))`. -/
noncomputable def stepSize2Sharp (R S c : ℝ) : ℝ :=
  Real.sqrt (S * (2 * c - S) / (1 - R ^ 2))

/-- Definitional expansion of `stepSize2Sharp`. -/
theorem stepSize2Sharp_def (R S c : ℝ) :
    stepSize2Sharp R S c = Real.sqrt (S * (2 * c - S) / (1 - R ^ 2)) := by rfl

/-- Crossover step size `η₃ = (c - S) / R` (`main.tex:417`). -/
noncomputable def stepSize3 (R S c : ℝ) : ℝ :=
  (c - S) / R

/-- Definitional expansion of `stepSize3`. -/
theorem stepSize3_def (R S c : ℝ) : stepSize3 R S c = (c - S) / R := by rfl

/-- Positivity of `stepSize1` when `0 < S`. -/
theorem stepSize1_pos (R : ℝ) {S : ℝ} (hS : 0 < S) : 0 < stepSize1 R S :=
  div_pos hS (Real.sqrt_pos.mpr (by positivity))

/-- Positivity of `stepSize2Sharp` when `0 < S < c` and `R ^ 2 < 1`. -/
theorem stepSize2Sharp_pos {R S c : ℝ} (hR : R ^ 2 < 1) (hS : 0 < S) (hSc : S < c) :
    0 < stepSize2Sharp R S c := by
  rw [stepSize2Sharp_def, Real.sqrt_pos]
  exact div_pos (mul_pos hS (by linarith)) (sub_pos.mpr hR)

/-- Positivity of `stepSize3` when `0 < R` and `S < c`. -/
theorem stepSize3_pos {R S c : ℝ} (hR : 0 < R) (hSc : S < c) : 0 < stepSize3 R S c :=
  div_pos (sub_pos.mpr hSc) hR

/-- Inner stochastic error radius `(η / 2) * (1 + V) + W / (2 * η)` from Theorem 3
(`main.tex:470`), where `V = d σ_r²` and `W = d σ_s²`. -/
noncomputable def stochErrorBound (V W η : ℝ) : ℝ :=
  (η / 2) * (1 + V) + W / (2 * η)

/-- Definitional expansion of `stochErrorBound`. -/
theorem stochErrorBound_def (V W η : ℝ) :
    stochErrorBound V W η = (η / 2) * (1 + V) + W / (2 * η) := by rfl

/-- Optimal stochastic step size `η^* = √(W / (V + 1))` from Corollary 2 (`main.tex:488`). -/
noncomputable def stochOptStepSize (V W : ℝ) : ℝ :=
  Real.sqrt (W / (V + 1))

/-- Definitional expansion of `stochOptStepSize`. -/
theorem stochOptStepSize_def (V W : ℝ) :
    stochOptStepSize V W = Real.sqrt (W / (V + 1)) := by rfl

/-- Positivity of `stochOptStepSize` when `0 ≤ V` and `0 < W`. -/
theorem stochOptStepSize_pos {V W : ℝ} (hV : 0 ≤ V) (hW : 0 < W) :
    0 < stochOptStepSize V W :=
  Real.sqrt_pos.mpr (div_pos hW (by linarith))

end StepSizes

/-! ### Auxiliary quadratic program of Lemma 1 -/

section QuadObj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Objective function `F(w, r) = η ‖g + r‖² - 2 ⟨w, g + r⟩` of the auxiliary optimization
problem in Lemma 1 (`main.tex:735`). -/
noncomputable def quadObj (η : ℝ) (g w r : H) : ℝ :=
  η * ‖g + r‖ ^ 2 - 2 * ⟪w, g + r⟫_ℝ

/-- Definitional expansion of `quadObj`. -/
theorem quadObj_def (η : ℝ) (g w r : H) :
    quadObj η g w r = η * ‖g + r‖ ^ 2 - 2 * ⟪w, g + r⟫_ℝ := by rfl

/-- Feasibility predicate for the optimization problem of Lemma 1 (`main.tex:739-741`):
`B ≤ ⟨g, w⟩`, `‖r‖² ≤ R²`, and `‖w‖² ≤ C²`. -/
def IsQuadObjFeasible (g : H) (R C B : ℝ) (w r : H) : Prop :=
  B ≤ ⟪g, w⟫_ℝ ∧ ‖r‖ ^ 2 ≤ R ^ 2 ∧ ‖w‖ ^ 2 ≤ C ^ 2

/-- Definitional expansion of `IsQuadObjFeasible`. -/
theorem isQuadObjFeasible_def (g : H) (R C B : ℝ) (w r : H) :
    IsQuadObjFeasible g R C B w r =
      (B ≤ ⟪g, w⟫_ℝ ∧ ‖r‖ ^ 2 ≤ R ^ 2 ∧ ‖w‖ ^ 2 ≤ C ^ 2) := by rfl

/-- Characterization of `IsQuadObjFeasible`. -/
@[simp, grind =]
theorem isQuadObjFeasible_iff {g : H} {R C B : ℝ} {w r : H} :
    IsQuadObjFeasible g R C B w r ↔
      B ≤ ⟪g, w⟫_ℝ ∧ ‖r‖ ^ 2 ≤ R ^ 2 ∧ ‖w‖ ^ 2 ≤ C ^ 2 := Iff.rfl

/-- Sharp upper bound for Lemma 1: `η (1 + R²) + 2 R √(η² + C² - 2 η B) - 2 B`. -/
noncomputable def lemma1SharpBound (η R C B : ℝ) : ℝ :=
  η * (1 + R ^ 2) + 2 * R * Real.sqrt (η ^ 2 + C ^ 2 - 2 * η * B) - 2 * B

/-- Definitional expansion of `lemma1SharpBound`. -/
theorem lemma1SharpBound_def (η R C B : ℝ) :
    lemma1SharpBound η R C B =
      η * (1 + R ^ 2) + 2 * R * Real.sqrt (η ^ 2 + C ^ 2 - 2 * η * B) - 2 * B := by rfl

/-- Stated upper bound in Lemma 1 (`main.tex:746`), taking the maximum with `η (R² - 1)`. -/
noncomputable def lemma1PaperBound (η R C B : ℝ) : ℝ :=
  max (lemma1SharpBound η R C B) (η * (R ^ 2 - 1))

/-- Definitional expansion of `lemma1PaperBound`. -/
theorem lemma1PaperBound_def (η R C B : ℝ) :
    lemma1PaperBound η R C B = max (lemma1SharpBound η R C B) (η * (R ^ 2 - 1)) := by rfl

/-- Exact Euclidean step expansion linking squared distance decrease to `quadObj`. -/
theorem norm_sub_smul_sq_eq_add_quadObj (η : ℝ) (w wStar g r : H) :
    ‖(w - wStar) - η • (g + r)‖ ^ 2 =
      ‖w - wStar‖ ^ 2 + η * quadObj η g (w - wStar) r := by
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
    quadObj_def]
  ring

end QuadObj

/-! ### Floating-point number system and low-precision SGD error bounds -/

section FloatingPointSGD

/-- Finite-precision floating-point number set `𝔽(β, t, eMin, eMax)` (`main.tex:349-352`),
consisting of signed numbers `± m * β ^ (e - t)` with `0 ≤ m < β^t` and `eMin ≤ e ≤ eMax`. -/
def FloatSystem (β t : ℕ) (eMin eMax : ℤ) : Set ℝ :=
  {y : ℝ | ∃ (s : Bool) (m e : ℤ), 0 ≤ m ∧ m < (β : ℤ) ^ t ∧ eMin ≤ e ∧ e ≤ eMax ∧
    y = (if s then (1 : ℝ) else -1) * (m : ℝ) * (β : ℝ) ^ (e - (t : ℤ))}

/-- Definitional expansion of `FloatSystem`. -/
theorem floatSystem_def (β t : ℕ) (eMin eMax : ℤ) :
    FloatSystem β t eMin eMax =
      {y : ℝ | ∃ (s : Bool) (m e : ℤ), 0 ≤ m ∧ m < (β : ℤ) ^ t ∧ eMin ≤ e ∧ e ≤ eMax ∧
        y = (if s then (1 : ℝ) else -1) * (m : ℝ) * (β : ℝ) ^ (e - (t : ℤ))} := by rfl

/-- Membership characterization for `FloatSystem`. -/
@[simp, grind =]
theorem mem_floatSystem_iff {β t : ℕ} {eMin eMax : ℤ} {y : ℝ} :
    y ∈ FloatSystem β t eMin eMax ↔
      ∃ (s : Bool) (m e : ℤ), 0 ≤ m ∧ m < (β : ℤ) ^ t ∧ eMin ≤ e ∧ e ≤ eMax ∧
        y = (if s then (1 : ℝ) else -1) * (m : ℝ) * (β : ℝ) ^ (e - (t : ℤ)) := Iff.rfl

/-- Unit roundoff bound `β ^ (1 - t)` in the floating-point rounding model (`main.tex:358`). -/
noncomputable def floatUnitRoundoff (β t : ℕ) : ℝ :=
  (β : ℝ) ^ ((1 : ℤ) - (t : ℤ))

/-- Definitional expansion of `floatUnitRoundoff`. -/
theorem floatUnitRoundoff_def (β t : ℕ) :
    floatUnitRoundoff β t = (β : ℝ) ^ ((1 : ℤ) - (t : ℤ)) := by rfl

/-- `floatUnitRoundoff β t` is nonnegative for all `β, t : ℕ`. -/
theorem floatUnitRoundoff_nonneg (β t : ℕ) : 0 ≤ floatUnitRoundoff β t := by
  rw [floatUnitRoundoff_def]
  exact zpow_nonneg (Nat.cast_nonneg β) _

/-- `0 ∈ FloatSystem β t eMin eMax` whenever `0 < β` and `eMin ≤ eMax`. -/
theorem zero_mem_floatSystem {β t : ℕ} {eMin eMax : ℤ} (hβ : 0 < β) (he : eMin ≤ eMax) :
    (0 : ℝ) ∈ FloatSystem β t eMin eMax := by
  refine mem_floatSystem_iff.mpr ⟨true, 0, eMin, le_rfl, ?_, le_rfl, he, by simp⟩
  exact pow_pos (Int.natCast_pos.mpr hβ) t

/-- Any element `y ∈ FloatSystem β t eMin eMax` (`1 ≤ β`) satisfies the representable magnitude
bound `|y| ≤ β ^ eMax * (1 - β ^ (-t))` (`main.tex:354`). -/
theorem abs_le_of_mem_floatSystem {β t : ℕ} {eMin eMax : ℤ} (hβ : 1 ≤ β) {y : ℝ}
    (hy : y ∈ FloatSystem β t eMin eMax) :
    |y| ≤ (β : ℝ) ^ eMax * (1 - (β : ℝ) ^ (-(t : ℤ))) := by
  rcases mem_floatSystem_iff.mp hy with ⟨s, m, e, hm0, hmt, _, heMax, rfl⟩
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
  have hβpos : (0 : ℝ) < (β : ℝ) := lt_of_lt_of_le zero_lt_one hβ1
  have hm_le : (m : ℝ) ≤ (β : ℝ) ^ t - 1 := by
    have hm1 : m ≤ (β : ℤ) ^ t - 1 := Int.le_sub_one_of_lt hmt
    exact_mod_cast hm1
  have hs_abs : |(if s then (1 : ℝ) else -1)| = 1 := by cases s <;> norm_num
  have hpow_le : (β : ℝ) ^ (e - (t : ℤ)) ≤ (β : ℝ) ^ (eMax - (t : ℤ)) :=
    zpow_le_zpow_right₀ hβ1 (sub_le_sub_right heMax _)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
  have hβt1 : (0 : ℝ) ≤ (β : ℝ) ^ t - 1 := sub_nonneg.mpr (one_le_pow₀ hβ1)
  calc
    |(if s then (1 : ℝ) else -1) * (m : ℝ) * (β : ℝ) ^ (e - (t : ℤ))|
        = |(if s then (1 : ℝ) else -1)| * |(m : ℝ)| * |(β : ℝ) ^ (e - (t : ℤ))| := by
          simp only [abs_mul]
    _ = (m : ℝ) * (β : ℝ) ^ (e - (t : ℤ)) := by
          rw [hs_abs, one_mul, abs_of_nonneg hm_nn, abs_of_nonneg (zpow_nonneg hβpos.le _)]
    _ ≤ ((β : ℝ) ^ t - 1) * (β : ℝ) ^ (eMax - (t : ℤ)) :=
          mul_le_mul hm_le hpow_le (zpow_nonneg hβpos.le _) hβt1
    _ = (β : ℝ) ^ eMax * (1 - (β : ℝ) ^ (-(t : ℤ))) := by
          have h1 : (β : ℝ) ^ t * (β : ℝ) ^ (eMax - (t : ℤ)) = (β : ℝ) ^ eMax := by
            rw [← zpow_natCast (β : ℝ) t, ← zpow_add₀ hβpos.ne', add_sub_cancel]
          have h2 : (β : ℝ) ^ (eMax - (t : ℤ)) = (β : ℝ) ^ eMax * (β : ℝ) ^ (-(t : ℤ)) := by
            rw [sub_eq_add_neg, zpow_add₀ hβpos.ne']
          rw [sub_mul, one_mul, h1, h2]; ring

/-- Any floating-point arithmetic rounding `y = x * (1 + δ₀)` with `|δ₀| ≤ β ^ (1 - t)`
satisfies `FloatingPoint.IsFloatRound (floatUnitRoundoff β t) x y` (repairing Erratum 7,
Eq. (2) at `main.tex:358`, which omitted `|·|` around `δ₀`). -/
theorem isFloatRound_of_opError {β t : ℕ} {x y δ₀ : ℝ}
    (hδ : |δ₀| ≤ floatUnitRoundoff β t) (hy : y = x * (1 + δ₀)) :
    FloatingPoint.IsFloatRound (floatUnitRoundoff β t) x y :=
  (FloatingPoint.isFloatRound_iff (floatUnitRoundoff β t) x y).mpr ⟨δ₀, hδ, hy⟩

/-- Representable-range rounding theorem (`main.tex:354-358`): for base `β ≥ 2`, precision `t`,
and `eMin ≤ eMax`, every real number `x` in the normal representable range
`β ^ (eMin - 1) ≤ |x| ≤ β ^ eMax * (1 - β ^ (-t))` admits a rounded element
`y ∈ FloatSystem β t eMin eMax` satisfying
`FloatingPoint.IsFloatRound (floatUnitRoundoff β t) x y` (repairing Erratum 7, `main.tex:354`,
which gave the subnormal lower bound `β ^ (eMin - t)`). -/
theorem exists_mem_floatSystem_isFloatRound {β t : ℕ} {eMin eMax : ℤ}
    (hβ : 2 ≤ β) (he : eMin ≤ eMax) {x : ℝ}
    (hlo : (β : ℝ) ^ (eMin - 1) ≤ |x|)
    (hhi : |x| ≤ (β : ℝ) ^ eMax * (1 - (β : ℝ) ^ (-(t : ℤ)))) :
    ∃ y ∈ FloatSystem β t eMin eMax,
      FloatingPoint.IsFloatRound (floatUnitRoundoff β t) x y := by
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast (by omega : 1 ≤ β)
  have hβpos : (0 : ℝ) < (β : ℝ) := lt_of_lt_of_le zero_lt_one hβ1
  have ha_pos : 0 < |x| := lt_of_lt_of_le (zpow_pos hβpos _) hlo
  have hx_ne : x ≠ 0 := abs_pos.mp ha_pos
  have ha_lt_top : |x| < (β : ℝ) ^ eMax := by
    have hlt1 : 1 - (β : ℝ) ^ (-(t : ℤ)) < 1 := sub_lt_self 1 (zpow_pos hβpos _)
    exact hhi.trans_lt (mul_lt_of_lt_one_right (zpow_pos hβpos _) hlt1)
  let S : Finset ℤ := (Finset.Icc eMin eMax).filter (fun k ↦ |x| < (β : ℝ) ^ k)
  have heMax_mem : eMax ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he, le_rfl⟩, ha_lt_top⟩
  have hS_ne : S.Nonempty := ⟨eMax, heMax_mem⟩
  let e : ℤ := S.min' hS_ne
  have he_mem : e ∈ S := Finset.min'_mem S hS_ne
  have he_icc : e ∈ Finset.Icc eMin eMax := (Finset.mem_filter.mp he_mem).1
  have he_min : eMin ≤ e := (Finset.mem_Icc.mp he_icc).1
  have he_max : e ≤ eMax := (Finset.mem_Icc.mp he_icc).2
  have ha_lt_e : |x| < (β : ℝ) ^ e := (Finset.mem_filter.mp he_mem).2
  have he_sub_le : (β : ℝ) ^ (e - 1) ≤ |x| := by
    rcases eq_or_lt_of_le he_min with heq | hlt
    · rw [← heq]; exact hlo
    · have hprev_icc : e - 1 ∈ Finset.Icc eMin eMax := Finset.mem_Icc.mpr
        ⟨Int.le_sub_one_of_lt hlt, (Int.sub_one_lt_iff.mpr le_rfl).le.trans he_max⟩
      have hprev_nmem : e - 1 ∉ S := fun hm ↦
        (Int.sub_one_lt_iff.mpr le_rfl).not_ge (Finset.min'_le S (e - 1) hm)
      by_contra hlt_prev
      push Not at hlt_prev
      exact hprev_nmem (Finset.mem_filter.mpr ⟨hprev_icc, hlt_prev⟩)
  let h : ℝ := (β : ℝ) ^ (e - (t : ℤ))
  have hh_pos : 0 < h := zpow_pos hβpos _
  let m : ℤ := Int.floor (|x| / h)
  have hm0 : 0 ≤ m := Int.floor_nonneg.mpr (div_nonneg (abs_nonneg x) hh_pos.le)
  have hmt : m < (β : ℤ) ^ t := by
    rw [Int.floor_lt]
    have hdiv_lt : |x| / h < (β : ℝ) ^ (t : ℤ) := by
      rw [div_lt_iff₀ hh_pos]
      calc |x| < (β : ℝ) ^ e := ha_lt_e
        _ = (β : ℝ) ^ (t : ℤ) * h := by
          rw [show h = (β : ℝ) ^ (e - (t : ℤ)) from rfl, ← zpow_add₀ hβpos.ne', add_sub_cancel]
    have hcast : (((β : ℤ) ^ t : ℤ) : ℝ) = (β : ℝ) ^ (t : ℤ) := by norm_cast
    exact hdiv_lt.trans_eq hcast.symm
  let yAbs : ℝ := (m : ℝ) * h
  have hyAbs_le : yAbs ≤ |x| := (le_div_iff₀ hh_pos).mp (Int.floor_le (|x| / h))
  have ha_lt_yAbs : |x| < yAbs + h := by
    have hlt := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (|x| / h))
    linarith [show ((m : ℝ) + 1) * h = yAbs + h by dsimp [yAbs]; ring]
  let s : Bool := decide (0 ≤ x)
  let y : ℝ := (if s then (1 : ℝ) else -1) * yAbs
  have hy_mem : y ∈ FloatSystem β t eMin eMax := by
    refine mem_floatSystem_iff.mpr ⟨s, m, e, hm0, hmt, he_min, he_max, ?_⟩
    simp only [y, yAbs, h, mul_assoc]
  have hx_sign : x = (if s then (1 : ℝ) else -1) * |x| := by
    by_cases hx0 : 0 ≤ x
    · simp [s, hx0, abs_of_nonneg hx0]
    · have hxlt : x < 0 := lt_of_not_ge hx0
      simp [s, hx0, abs_of_neg hxlt]
  have hyx_abs : |y - x| ≤ h := by
    have hdiff : y - x = (if s then (1 : ℝ) else -1) * (yAbs - |x|) := by
      conv_lhs => rw [hx_sign]
      simp only [y]; ring
    have hs_abs : |(if s then (1 : ℝ) else -1)| = 1 := by cases s <;> norm_num
    rw [hdiff, abs_mul, hs_abs, one_mul, abs_of_nonpos (sub_nonpos.mpr hyAbs_le)]
    linarith
  have hh_le : h ≤ floatUnitRoundoff β t * |x| := by
    have hfact : h = floatUnitRoundoff β t * (β : ℝ) ^ (e - 1) := by
      rw [show h = (β : ℝ) ^ (e - (t : ℤ)) from rfl, floatUnitRoundoff_def,
        ← zpow_add₀ hβpos.ne']
      congr 1; ring
    rw [hfact]
    exact mul_le_mul_of_nonneg_left he_sub_le (floatUnitRoundoff_nonneg β t)
  let δ₀ : ℝ := (y - x) / x
  have hδ₀_le : |δ₀| ≤ floatUnitRoundoff β t := by
    rw [show δ₀ = (y - x) / x from rfl, abs_div, div_le_iff₀ ha_pos]
    exact hyx_abs.trans hh_le
  have hy_eq : y = x * (1 + δ₀) := by
    dsimp only [δ₀]
    field_simp [hx_ne]
    ring
  exact ⟨y, hy_mem, isFloatRound_of_opError hδ₀_le hy_eq⟩

/-- Componentwise (Hadamard) product on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hadamardMul {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ x i * y i)

/-- Coordinate evaluation formula for `hadamardMul`. -/
@[simp, grind =]
theorem hadamardMul_apply {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hadamardMul x y i = x i * y i := by rfl

/-- Floating-point SGD update (`main.tex:367`):
`w_{k+1} = (w_k - η (g_k ⊙ (1 + δ₁))) ⊙ (1 + δ₂)`. -/
noncomputable def fpSgdStep {d : ℕ} (w g δ₁ δ₂ : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  hadamardMul (w - η • hadamardMul g (WithLp.toLp 2 (fun _ ↦ 1) + δ₁))
    (WithLp.toLp 2 (fun _ ↦ 1) + δ₂)

/-- Definitional expansion of `fpSgdStep`. -/
theorem fpSgdStep_def {d : ℕ} (w g δ₁ δ₂ : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    fpSgdStep w g δ₁ δ₂ η =
      hadamardMul (w - η • hadamardMul g (WithLp.toLp 2 (fun _ ↦ 1) + δ₁))
        (WithLp.toLp 2 (fun _ ↦ 1) + δ₂) := by rfl

/-- Each coordinate of `fpSgdStep w g δ₁ δ₂ η` satisfies `FloatingPoint.IsFloatRound u` relative
to the gradient-perturbed pre-update coordinate `(w - η • (g + hadamardMul g δ₁)) i` whenever
`|δ₂ i| ≤ u`. -/
theorem fpSgdStep_coord_isFloatRound {d : ℕ} (w g δ₁ δ₂ : EuclideanSpace ℝ (Fin d))
    (η u : ℝ) (i : Fin d) (hδ₂ : |δ₂ i| ≤ u) :
    FloatingPoint.IsFloatRound u ((w - η • (g + hadamardMul g δ₁)) i)
      ((fpSgdStep w g δ₁ δ₂ η) i) := by
  refine (FloatingPoint.isFloatRound_iff u _ _).mpr ⟨δ₂ i, hδ₂, ?_⟩
  simp only [fpSgdStep_def, hadamardMul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  change (w i - η * (g i * (1 + δ₁ i))) * (1 + δ₂ i) =
    (w i - η * (g i + g i * δ₁ i)) * (1 + δ₂ i)
  ring

/-- Exact reformulation of `fpSgdStep` in terms of additive gradient error `r = g ⊙ δ₁` and
additive weight-update error `s = (w - η (g + r)) ⊙ δ₂` (`main.tex:372`). -/
theorem fpSgdStep_eq_absError {d : ℕ} (w g δ₁ δ₂ : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    let r := hadamardMul g δ₁
    let s := hadamardMul (w - η • (g + r)) δ₂
    fpSgdStep w g δ₁ δ₂ η = w - η • (g + r) + s := by
  ext i
  simp only [fpSgdStep_def, hadamardMul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  change (w i - η * (g i * (1 + δ₁ i))) * (1 + δ₂ i) =
    w i - η * (g i + g i * δ₁ i) + (w i - η * (g i + g i * δ₁ i)) * δ₂ i
  ring

/-- Euclidean norm bound from a uniform coordinate bound: if `∀ i, |δ i| ≤ M` (`0 ≤ M`), then
`‖δ‖ ≤ M * √d` (`main.tex:369`). -/
theorem norm_le_sqrt_dim_mul_of_coord_le {d : ℕ} (δ : EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hM : 0 ≤ M) (hcoord : ∀ i : Fin d, |δ i| ≤ M) :
    ‖δ‖ ≤ M * Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg δ), ← Real.sqrt_sq (mul_nonneg hM (Real.sqrt_nonneg d))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc
    ∑ i : Fin d, ‖δ i‖ ^ 2 ≤ ∑ _i : Fin d, M ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hbd := abs_le.mp (hcoord i)
      exact sq_le_sq' hbd.1 hbd.2
    _ = (d : ℝ) * M ^ 2 := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = M ^ 2 * (d : ℝ) := by ring

/-- Dimension-free Euclidean norm bound on `hadamardMul x δ`: if `∀ i, |δ i| ≤ M` (`0 ≤ M`),
then `‖hadamardMul x δ‖ ≤ M * ‖x‖`. -/
theorem norm_hadamardMul_le_of_coord_le {d : ℕ} (x δ : EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hM : 0 ≤ M) (hcoord : ∀ i : Fin d, |δ i| ≤ M) :
    ‖hadamardMul x δ‖ ≤ M * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hM (norm_nonneg x))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hadamardMul_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs]
  have hsq : (δ i) ^ 2 ≤ M ^ 2 := by
    have hbd := abs_le.mp (hcoord i)
    exact sq_le_sq' hbd.1 hbd.2
  calc
    (x i) ^ 2 * (δ i) ^ 2 ≤ (x i) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = M ^ 2 * (x i) ^ 2 := by ring

end FloatingPointSGD

end Papers.arxiv_2301_01651
