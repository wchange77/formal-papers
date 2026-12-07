module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Gesine Reinert, David Wipf,
   Mihai Cucuringu, "Robust Angular Synchronization via Directed Graph Neural Networks",
   arXiv:2310.05842 (v1), https://arxiv.org/abs/2310.05842. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.DirectionalStationarity
public import Papers.arxiv_2310_05842.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Upset Loss Directional Differentiability and Stationarity (`arXiv:2310.05842v1`)

This module establishes the modular and geodesic circle arithmetic, piecewise-quadratic auxiliary
regularity, ray-wise local affinity, global right-directional differentiability, and unconstrained
and box-constrained directional stationarity theorems (along with a concrete `n = 2` counterexample
to the appendix cross-reference typo) from Section 4.1 and Appendix A.1 of Yixuan He, Gesine
Reinert, David Wipf, and Mihai Cucuringu, *Robust Angular Synchronization via Directed Graph Neural
Networks* (`arXiv:2310.05842v1`), under standard Lean axioms:

1. **Modular and geodesic circle arithmetic**:
   periodicity, modular additivity, difference identities, and skew-symmetry of `modTwoPi` and
   `noiselessOffset`; nonnegativity, `≤ π` bound, `1`-Lipschitz continuity, and `π - |π - ·|`
   representation of `circleDist`; and Lipschitz/derivative/directional-differentiability
   properties of `sqCircleAux`.
2. **Directional differentiability and first-order optimality**:
   right-ray affinity of `circleDist`, global directional differentiability of `circleDist`,
   `upsetLoss`, and `kUpsetLoss`, unconstrained and `[0, 2π]^n`-constrained directional
   stationarity of local minimizers (`prop_sol_*`), general-`k` extensions for `kUpsetLoss`,
   `fixedCycleLoss`, and `kUpsetLoss + fixedCycleLoss` (`prop_sol_general_k_*`,
   `prop_sol_fixedCycleLoss_*`, `prop_sol_kUpset_add_fixedCycleLoss_*`), and the concrete `n = 2`
   counterexample `not_prop_sol_SI_mse_counterexample`. For the `r`-dependent cycle-loss
   directional differentiability, stationarity theorems (`prop_sol_cycleLoss_*`,
   `prop_sol_unweightedCycleLoss_*`, `prop_sol_reweightedFixedCycleLoss_*`), and tie-jump
   counterexamples, see `Papers.arxiv_2310_05842.CycleStationarity` and
   `Papers.arxiv_2310_05842.CycleWitnesses`.

## Main declarations

- `Papers.arxiv_2310_05842.modTwoPi_periodic`, `Papers.arxiv_2310_05842.modTwoPi_add_modTwoPi`,
  `Papers.arxiv_2310_05842.circleDist_eq_pi_sub_abs`,
  `Papers.arxiv_2310_05842.lipschitzWith_one_circleDist`,
  `Papers.arxiv_2310_05842.sqCircleAux`.
- `Papers.arxiv_2310_05842.exists_ray_affine_circleDist`,
  `Papers.arxiv_2310_05842.isDirDifferentiable_circleDist`,
  `Papers.arxiv_2310_05842.isDirDifferentiable_upsetLoss`,
  `Papers.arxiv_2310_05842.isDirDifferentiable_kUpsetLoss`.
- `Papers.arxiv_2310_05842.prop_sol_unconstrained`,
  `Papers.arxiv_2310_05842.prop_sol_constrained`,
  `Papers.arxiv_2310_05842.prop_sol_general_k_unconstrained`,
  `Papers.arxiv_2310_05842.prop_sol_general_k_constrained`,
  `Papers.arxiv_2310_05842.prop_sol_fixedCycleLoss_unconstrained`,
  `Papers.arxiv_2310_05842.prop_sol_fixedCycleLoss_constrained`,
  `Papers.arxiv_2310_05842.prop_sol_kUpset_add_fixedCycleLoss_unconstrained`,
  `Papers.arxiv_2310_05842.prop_sol_kUpset_add_fixedCycleLoss_constrained`,
  `Papers.arxiv_2310_05842.not_prop_sol_SI_mse_counterexample`.

## Source correspondence

Anchored to `ICLR2024.tex` (`arXiv:2310.05842v1`):

- `ICLR2024.tex:194-195, 249, 475-476, 491`: `modTwoPi_periodic`, `modTwoPi_zero`,
  `modTwoPi_two_pi`, `modTwoPi_eq_self`, `modTwoPi_eq_iff_exists_int`, `self_sub_modTwoPi_eq`,
  `modTwoPi_add_modTwoPi`, `modTwoPi_add_three`, `modTwoPi_sub_modTwoPi_left`,
  `modTwoPi_sub_modTwoPi_right`, `noiselessOffset_add_swap_modTwoPi`, `circleDist_nonneg`,
  `circleDist_le_pi`, `circleDist_zero`, `circleDist_neg`, `circleDist_periodic`,
  `circleDist_eq_pi_sub_abs`, `lipschitzWith_one_circleDist`,
  `residualMatrix_of_ne_zero_eq_circleDist`, `upsetLoss_eq_zero_of_nonzeroCount_eq_zero`,
  `kUpsetLoss_eq_zero_of_nonzeroCount_eq_zero`, `sqCircleAux`, `sqCircleAux_def`,
  `sqCircleAux_pi`, `isMaxOn_sqCircleAux_Icc`, `sqCircleAux_hasDerivAt_and_abs_le`,
  `lipschitzOnWith_sqCircleAux_Icc`, `isDirDifferentiable_sqCircleAux`.
- Proposition 1 (`ICLR2024.tex:223-225`) and Proposition 3 (`ICLR2024.tex:456-492`):
  `exists_ray_affine_circleDist`, `isDirDifferentiable_circleDist`, `kResidualMatrix_ray_affine`,
  `isDirDifferentiable_upsetLoss`, `isDirDifferentiable_kUpsetLoss`, `convex_kAngularBox`,
  `prop_sol_unconstrained`, `prop_sol_constrained`, `prop_sol_general_k_unconstrained`,
  `prop_sol_general_k_add_const_unconstrained`, `prop_sol_general_k_constrained`,
  `prop_sol_general_k_add_const_constrained`, `prop_sol_fixedCycleLoss_unconstrained`,
  `prop_sol_fixedCycleLoss_constrained`, `prop_sol_kUpset_add_fixedCycleLoss_unconstrained`,
  `prop_sol_kUpset_add_fixedCycleLoss_constrained`, `not_prop_sol_SI_mse_counterexample`.
-/

public section

namespace Papers.arxiv_2310_05842

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology NNReal

/-! ### 1. Modular and Geodesic Circle Arithmetic -/

/-- Periodicity of `modTwoPi` under integer multiples of `2π`. -/
theorem modTwoPi_periodic (x : ℝ) (m : ℤ) :
    modTwoPi (x + m * (2 * Real.pi)) = modTwoPi x := by
  rw [modTwoPi_def, modTwoPi_def, ← zsmul_eq_mul]
  exact toIcoMod_add_zsmul Real.two_pi_pos 0 x m

/-- Canonical reduction of `0` modulo `2π` is `0`. -/
@[simp]
theorem modTwoPi_zero : modTwoPi 0 = 0 := by simp [modTwoPi_def]

/-- Canonical reduction of `2π` modulo `2π` is `0`. -/
@[simp]
theorem modTwoPi_two_pi : modTwoPi (2 * Real.pi) = 0 := by
  simpa [modTwoPi_def] using toIcoMod_apply_right Real.two_pi_pos (0 : ℝ)

/-- Elements already in `[0, 2π)` are fixed by `modTwoPi`. -/
theorem modTwoPi_eq_self {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) : modTwoPi x = x := by
  rw [modTwoPi_def, toIcoMod_eq_self]; simpa using hx

/-- Two real numbers have equal `modTwoPi` reductions if and only if they differ by an integer
multiple of `2π`. -/
theorem modTwoPi_eq_iff_exists_int {a b : ℝ} :
    modTwoPi a = modTwoPi b ↔ ∃ m : ℤ, b - a = m * (2 * Real.pi) := by
  rw [modTwoPi_def, modTwoPi_def, toIcoMod_eq_toIcoMod]; simp only [zsmul_eq_mul]

/-- Decomposition `x - modTwoPi x = q * (2π)` via `toIcoDiv`. -/
theorem self_sub_modTwoPi_eq (x : ℝ) :
    x - modTwoPi x = (toIcoDiv Real.two_pi_pos 0 x : ℝ) * (2 * Real.pi) := by
  simp [modTwoPi_def, zsmul_eq_mul]

/-- Modular additivity `(a mod 2π + b mod 2π) mod 2π = (a + b) mod 2π`. -/
theorem modTwoPi_add_modTwoPi (a b : ℝ) :
    modTwoPi (modTwoPi a + modTwoPi b) = modTwoPi (a + b) := by
  rw [modTwoPi_eq_iff_exists_int]
  refine ⟨toIcoDiv Real.two_pi_pos 0 a + toIcoDiv Real.two_pi_pos 0 b, ?_⟩
  have ha := self_sub_modTwoPi_eq a; have hb := self_sub_modTwoPi_eq b; push_cast; linarith

/-- Ternary modular additivity `(a mod 2π + b mod 2π + c mod 2π) mod 2π = (a + b + c) mod 2π`. -/
theorem modTwoPi_add_three (a b c : ℝ) :
    modTwoPi (modTwoPi a + modTwoPi b + modTwoPi c) = modTwoPi (a + b + c) := by
  rw [modTwoPi_eq_iff_exists_int]
  refine ⟨toIcoDiv Real.two_pi_pos 0 a + toIcoDiv Real.two_pi_pos 0 b +
    toIcoDiv Real.two_pi_pos 0 c, ?_⟩
  have ha := self_sub_modTwoPi_eq a; have hb := self_sub_modTwoPi_eq b
  have hc := self_sub_modTwoPi_eq c; push_cast; linarith

/-- Left modular subtraction identity `((a mod 2π) - b) mod 2π = (a - b) mod 2π`. -/
theorem modTwoPi_sub_modTwoPi_left (a b : ℝ) :
    modTwoPi (modTwoPi a - b) = modTwoPi (a - b) :=
  modTwoPi_eq_iff_exists_int.mpr
    ⟨toIcoDiv Real.two_pi_pos 0 a, by linarith [self_sub_modTwoPi_eq a]⟩

/-- Right modular subtraction identity `(a - (b mod 2π)) mod 2π = (a - b) mod 2π`. -/
theorem modTwoPi_sub_modTwoPi_right (a b : ℝ) :
    modTwoPi (a - modTwoPi b) = modTwoPi (a - b) := by
  rw [modTwoPi_eq_iff_exists_int]; refine ⟨-toIcoDiv Real.two_pi_pos 0 b, ?_⟩
  have hb := self_sub_modTwoPi_eq b; push_cast; linarith

private lemma modTwoPi_neg_of_eq_zero {x : ℝ} (hx : modTwoPi x = 0) : modTwoPi (-x) = 0 := by
  rw [← modTwoPi_zero, modTwoPi_eq_iff_exists_int] at hx ⊢
  obtain ⟨m, hm⟩ := hx; exact ⟨-m, by push_cast; linarith⟩

private lemma modTwoPi_neg_of_pos {x : ℝ} (hx : 0 < modTwoPi x) :
    modTwoPi (-x) = 2 * Real.pi - modTwoPi x := by
  have hlt := modTwoPi_lt_two_pi x
  have hself := modTwoPi_eq_self (x := 2 * Real.pi - modTwoPi x) ⟨by linarith, by linarith⟩
  rw [← hself, modTwoPi_eq_iff_exists_int]
  refine ⟨toIcoDiv Real.two_pi_pos 0 x + 1, ?_⟩
  have hsub := self_sub_modTwoPi_eq x; push_cast; linarith

/-- Skew-symmetry of noiseless angular offsets modulo `2π`. -/
theorem noiselessOffset_add_swap_modTwoPi {n : ℕ} (θ : Fin n → ℝ) (i j : Fin n) :
    modTwoPi (noiselessOffset θ i j + noiselessOffset θ j i) = 0 := by
  rw [noiselessOffset_def, noiselessOffset_def, modTwoPi_add_modTwoPi]; ring_nf; exact modTwoPi_zero

/-- Nonnegativity of the geodesic wrap-around residual `circleDist`. -/
theorem circleDist_nonneg (x : ℝ) : 0 ≤ circleDist x := by
  rw [circleDist_def]; exact le_min (modTwoPi_nonneg x) (modTwoPi_nonneg (-x))

/-- Upper bound `circleDist x ≤ π` on the geodesic wrap-around residual. -/
theorem circleDist_le_pi (x : ℝ) : circleDist x ≤ Real.pi := by
  rw [circleDist_def]
  rcases eq_or_lt_of_le (modTwoPi_nonneg x) with h0 | hpos
  · exact (min_le_left _ _).trans (by linarith [Real.pi_pos])
  · rw [modTwoPi_neg_of_pos hpos]
    rcases le_total (modTwoPi x) (2 * Real.pi - modTwoPi x) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith

/-- The geodesic circle distance at `0` vanishes. -/
@[simp]
theorem circleDist_zero : circleDist 0 = 0 := by simp [circleDist_def]

/-- Evenness `circleDist (-x) = circleDist x` of the geodesic circle distance. -/
@[simp]
theorem circleDist_neg (x : ℝ) : circleDist (-x) = circleDist x := by
  simp [circleDist_def, min_comm]

/-- Periodicity of `circleDist` under integer multiples of `2π`. -/
theorem circleDist_periodic (x : ℝ) (m : ℤ) :
    circleDist (x + m * (2 * Real.pi)) = circleDist x := by
  rw [circleDist_def, circleDist_def, modTwoPi_periodic,
    show -(x + m * (2 * Real.pi)) = -x + (-m : ℤ) * (2 * Real.pi) by push_cast; ring,
    modTwoPi_periodic]

/-- Representation `circleDist x = π - |π - (x mod 2π)|` in terms of `modTwoPi`. -/
theorem circleDist_eq_pi_sub_abs (x : ℝ) : circleDist x = Real.pi - |Real.pi - modTwoPi x| := by
  rw [circleDist_def]
  rcases eq_or_lt_of_le (modTwoPi_nonneg x) with h0 | hpos
  · rw [← h0, modTwoPi_neg_of_eq_zero h0.symm, sub_zero, abs_of_pos Real.pi_pos, sub_self, min_self]
  · rw [modTwoPi_neg_of_pos hpos]
    rcases le_or_gt (modTwoPi x) Real.pi with hle | hgt
    · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right (by linarith), abs_of_neg (by linarith)]; ring

private lemma circleDist_le_abs (x : ℝ) : circleDist x ≤ |x| := by
  have aux : ∀ w : ℝ, 0 ≤ w → circleDist w ≤ w := fun w hw ↦ by
    rcases lt_or_ge w (2 * Real.pi) with hlt | hge
    · rw [circleDist_def, modTwoPi_eq_self ⟨hw, hlt⟩]; exact min_le_left _ _
    · exact (circleDist_le_pi w).trans (by linarith [Real.pi_pos])
  rcases le_total 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using aux x hx
  · rw [← circleDist_neg, abs_of_nonpos hx]; exact aux (-x) (by linarith)

private lemma exists_int_abs_sub_eq_circleDist (x : ℝ) :
    ∃ m : ℤ, |x - m * (2 * Real.pi)| = circleDist x := by
  let q : ℤ := toIcoDiv Real.two_pi_pos 0 x
  have hsub : x - q * (2 * Real.pi) = modTwoPi x := by linarith [self_sub_modTwoPi_eq x]
  rcases eq_or_lt_of_le (modTwoPi_nonneg x) with h0 | hpos
  · exact ⟨q, by rw [hsub, ← h0, abs_zero, circleDist_def, ← h0,
      modTwoPi_neg_of_eq_zero h0.symm, min_self]⟩
  · rcases le_or_gt (modTwoPi x) Real.pi with hle | hgt
    · exact ⟨q, by rw [hsub, abs_of_pos hpos, circleDist_def, modTwoPi_neg_of_pos hpos,
        min_eq_left (by linarith)]⟩
    · refine ⟨q + 1, ?_⟩
      have hsub' : x - (q + 1 : ℤ) * (2 * Real.pi) = -(2 * Real.pi - modTwoPi x) := by
        push_cast; linarith
      have hlt := modTwoPi_lt_two_pi x
      rw [hsub', abs_neg, abs_of_pos (by linarith), circleDist_def, modTwoPi_neg_of_pos hpos,
        min_eq_right (by linarith)]

private lemma circleDist_add_le (a b : ℝ) : circleDist (a + b) ≤ circleDist a + circleDist b := by
  obtain ⟨m₁, hm₁⟩ := exists_int_abs_sub_eq_circleDist a
  obtain ⟨m₂, hm₂⟩ := exists_int_abs_sub_eq_circleDist b
  calc circleDist (a + b) = circleDist ((a + b) - (m₁ + m₂ : ℤ) * (2 * Real.pi)) := by
        rw [show (a + b) - (m₁ + m₂ : ℤ) * (2 * Real.pi) =
          (a + b) + (-(m₁ + m₂) : ℤ) * (2 * Real.pi) by push_cast; ring, circleDist_periodic]
    _ ≤ |(a + b) - (m₁ + m₂ : ℤ) * (2 * Real.pi)| := circleDist_le_abs _
    _ = |(a - m₁ * (2 * Real.pi)) + (b - m₂ * (2 * Real.pi))| := by push_cast; ring_nf
    _ ≤ |a - m₁ * (2 * Real.pi)| + |b - m₂ * (2 * Real.pi)| := abs_add_le _ _
    _ = circleDist a + circleDist b := by rw [hm₁, hm₂]

/-- Global `1`-Lipschitz continuity of `circleDist` on `ℝ`. -/
theorem lipschitzWith_one_circleDist : LipschitzWith 1 circleDist := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have h1 : circleDist x ≤ circleDist y + |x - y| := by
    calc circleDist x = circleDist ((x - y) + y) := by ring_nf
      _ ≤ circleDist (x - y) + circleDist y := circleDist_add_le _ _
      _ ≤ |x - y| + circleDist y := add_le_add_left (circleDist_le_abs _) _
      _ = circleDist y + |x - y| := add_comm _ _
  have h2 : circleDist y ≤ circleDist x + |x - y| := by
    calc circleDist y = circleDist ((y - x) + x) := by ring_nf
      _ ≤ circleDist (y - x) + circleDist x := circleDist_add_le _ _
      _ ≤ |y - x| + circleDist x := add_le_add_left (circleDist_le_abs _) _
      _ = circleDist x + |x - y| := by rw [abs_sub_comm, add_comm]
  exact ⟨by linarith, by linarith⟩

/-- On any active edge `A i j ≠ 0`, `residualMatrix A r i j` equals
`circleDist (r i - r j - A i j)`. -/
theorem residualMatrix_of_ne_zero_eq_circleDist {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (r : Fin n → ℝ) {i j : Fin n} (h : A i j ≠ 0) :
    residualMatrix A r i j = circleDist (r i - r j - A i j) := by
  rw [residualMatrix_of_ne_zero r h, estDiffMatrix_apply, modTwoPi_sub_modTwoPi_left,
    modTwoPi_sub_modTwoPi_right, circleDist_def,
    show A i j - (r i - r j) = -(r i - r j - A i j) by ring]

/-- When `nonzeroCount A = 0`, every entry of `A` vanishes and `upsetLoss A r = 0`. -/
theorem upsetLoss_eq_zero_of_nonzeroCount_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : nonzeroCount A = 0) (r : Fin n → ℝ) : upsetLoss A r = 0 := by
  rw [upsetLoss_def, h, Nat.cast_zero, div_zero]

/-- When `nonzeroCount A = 0`, every entry of `A` vanishes and `kUpsetLoss A r = 0`. -/
theorem kUpsetLoss_eq_zero_of_nonzeroCount_eq_zero {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (h : nonzeroCount A = 0) (r : Matrix (Fin n) (Fin k) ℝ) :
    kUpsetLoss A r = 0 := by
  rw [kUpsetLoss_def, h, Nat.cast_zero, div_zero]

/-- Auxiliary squared wrap-around function `min(x², (2π - x)²)` on `ℝ`. -/
noncomputable def sqCircleAux (x : ℝ) : ℝ := min (x ^ 2) ((2 * Real.pi - x) ^ 2)

/-- Definitional unfolding of `sqCircleAux`. -/
theorem sqCircleAux_def (x : ℝ) : sqCircleAux x = min (x ^ 2) ((2 * Real.pi - x) ^ 2) := by rfl

/-- At `x = π`, `sqCircleAux` attains the value `π²`. -/
@[simp]
theorem sqCircleAux_pi : sqCircleAux Real.pi = Real.pi ^ 2 := by
  rw [sqCircleAux_def, show 2 * Real.pi - Real.pi = Real.pi by ring, min_self]

/-- On `[0, 2π]`, `sqCircleAux` attains its maximum `π²` at `x = π`. -/
theorem isMaxOn_sqCircleAux_Icc :
    IsMaxOn sqCircleAux (Set.Icc (0 : ℝ) (2 * Real.pi)) Real.pi := by
  rw [isMaxOn_iff]; intro x hx; rw [sqCircleAux_pi, sqCircleAux_def]
  rcases le_or_gt x Real.pi with hle | hgt
  · exact (min_le_left _ _).trans (by nlinarith [hx.1, Real.pi_pos])
  · exact (min_le_right _ _).trans (by nlinarith [hx.2, Real.pi_pos])

private lemma hasDerivAt_sq_real (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc : Continuous (fun t : ℝ ↦ 2 * x + t) := continuous_const.add continuous_id
  have h0 : Tendsto (fun t : ℝ ↦ 2 * x + t) (𝓝[≠] (0 : ℝ)) (𝓝 (2 * x)) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [smul_eq_mul]; field_simp [ht]; ring

private lemma hasDerivAt_two_pi_sub_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (2 * Real.pi - y) ^ 2) (-2 * (2 * Real.pi - x)) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc : Continuous (fun t : ℝ ↦ -2 * (2 * Real.pi - x) + t) :=
    continuous_const.add continuous_id
  have h0 : Tendsto (fun t : ℝ ↦ -2 * (2 * Real.pi - x) + t) (𝓝[≠] (0 : ℝ))
      (𝓝 (-2 * (2 * Real.pi - x))) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [smul_eq_mul]; field_simp [ht]; ring

/-- At every `x ∈ (0, 2π) \ {π}`, `sqCircleAux` is differentiable with derivative bounded in
absolute value by `4π`. -/
theorem sqCircleAux_hasDerivAt_and_abs_le {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) \ {Real.pi}) :
    ∃ d : ℝ, HasDerivAt sqCircleAux d x ∧ |d| ≤ 4 * Real.pi := by
  rcases lt_or_gt_of_ne (show x ≠ Real.pi from hx.2) with hlt | hgt
  · refine ⟨2 * x, (hasDerivAt_sq_real x).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhds hx.1.1 hlt] with y hy
      rw [sqCircleAux_def, min_eq_left (by nlinarith [hy.1, hy.2])]
    · rw [abs_of_pos (by linarith [hx.1.1])]; linarith [Real.pi_pos]
  · refine ⟨-2 * (2 * Real.pi - x), (hasDerivAt_two_pi_sub_sq x).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhds hgt hx.1.2] with y hy
      rw [sqCircleAux_def, min_eq_right (by nlinarith [hy.1, hy.2])]
    · rw [show -2 * (2 * Real.pi - x) = -(2 * (2 * Real.pi - x)) by ring, abs_neg,
        abs_of_pos (by linarith [hx.1.2])]; linarith [Real.pi_pos]

/-- On `[0, 2π]`, `sqCircleAux` is Lipschitz with constant `4π`. -/
theorem lipschitzOnWith_sqCircleAux_Icc :
    LipschitzOnWith (Real.toNNReal (4 * Real.pi)) sqCircleAux (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, sqCircleAux_def,
    sqCircleAux_def]
  have h1 : |x ^ 2 - y ^ 2| ≤ 4 * Real.pi * |x - y| := by
    rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul,
      abs_of_nonneg (by linarith [hx.1, hy.1])]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.2]) (abs_nonneg _)
  have h2 : |(2 * Real.pi - x) ^ 2 - (2 * Real.pi - y) ^ 2| ≤ 4 * Real.pi * |x - y| := by
    rw [show (2 * Real.pi - x) ^ 2 - (2 * Real.pi - y) ^ 2 =
        (4 * Real.pi - x - y) * (y - x) by ring, abs_mul, abs_sub_comm y x,
      abs_of_nonneg (by linarith [hx.2, hy.2])]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.1, hy.1]) (abs_nonneg _)
  rw [abs_le]; refine ⟨?_, ?_⟩
  · rcases le_total (x ^ 2) ((2 * Real.pi - x) ^ 2) with hxl | hxl
    · rw [min_eq_left hxl]
      linarith [min_le_left (y ^ 2) ((2 * Real.pi - y) ^ 2), neg_abs_le (x ^ 2 - y ^ 2)]
    · rw [min_eq_right hxl]
      linarith [min_le_right (y ^ 2) ((2 * Real.pi - y) ^ 2),
        neg_abs_le ((2 * Real.pi - x) ^ 2 - (2 * Real.pi - y) ^ 2)]
  · rcases le_total (y ^ 2) ((2 * Real.pi - y) ^ 2) with hyl | hyl
    · rw [min_eq_left hyl]
      linarith [min_le_left (x ^ 2) ((2 * Real.pi - x) ^ 2), le_abs_self (x ^ 2 - y ^ 2)]
    · rw [min_eq_right hyl]
      linarith [min_le_right (x ^ 2) ((2 * Real.pi - x) ^ 2),
        le_abs_self ((2 * Real.pi - x) ^ 2 - (2 * Real.pi - y) ^ 2)]

/-- Global right-directional differentiability of `sqCircleAux` on `ℝ`. -/
theorem isDirDifferentiable_sqCircleAux :
    VariationalAnalysis.IsDirDifferentiable sqCircleAux := by
  rw [VariationalAnalysis.isDirDifferentiable_iff]; intro x
  rw [VariationalAnalysis.isDirDifferentiableAt_iff]; intro v
  have h1 : VariationalAnalysis.HasRightDirDerivAt (fun y : ℝ ↦ y ^ 2) x v (2 * x * v) := by
    rw [VariationalAnalysis.hasRightDirDerivAt_iff]
    have hc : Continuous (fun t : ℝ ↦ 2 * x * v + t * v ^ 2) :=
      continuous_const.add (continuous_id.mul continuous_const)
    refine (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (2 * x * v))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [smul_eq_mul]; field_simp [ht.ne']; ring
  have h2 : VariationalAnalysis.HasRightDirDerivAt (fun y : ℝ ↦ (2 * Real.pi - y) ^ 2) x v
      ((-2 * (2 * Real.pi - x)) * v) := by
    rw [VariationalAnalysis.hasRightDirDerivAt_iff]
    have hc : Continuous (fun t : ℝ ↦ (-2 * (2 * Real.pi - x)) * v + t * v ^ 2) :=
      continuous_const.add (continuous_id.mul continuous_const)
    refine (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 ((-2 * (2 * Real.pi - x)) * v))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [smul_eq_mul]; field_simp [ht.ne']; ring
  exact ⟨_, h1.min h2⟩

/-! ### 2. Ray Affinity, Directional Differentiability, and Stationarity of Upset Losses -/

private lemma circleDist_of_mem_Icc_zero_pi {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) Real.pi) :
    circleDist w = w := by
  rcases eq_or_lt_of_le hw.1 with rfl | hpos
  · exact circleDist_zero
  · have hmod : modTwoPi w = w := modTwoPi_eq_self ⟨hw.1, by linarith [hw.2, Real.pi_pos]⟩
    have hu : 0 < modTwoPi w := by rwa [hmod]
    rw [circleDist_def, modTwoPi_neg_of_pos hu, hmod, min_eq_left (by linarith [hw.2])]

private lemma circleDist_of_mem_Icc_neg_pi_zero {w : ℝ} (hw : w ∈ Set.Icc (-Real.pi) 0) :
    circleDist w = -w := by
  rw [← circleDist_neg]
  exact circleDist_of_mem_Icc_zero_pi ⟨by linarith [hw.2], by linarith [hw.1]⟩

private lemma circleDist_of_mem_Icc_pi_two_pi {w : ℝ} (hw : w ∈ Set.Icc Real.pi (2 * Real.pi)) :
    circleDist w = 2 * Real.pi - w := by
  rw [← circleDist_periodic w (-1), ← circleDist_neg,
    show -(w + (-1 : ℤ) * (2 * Real.pi)) = 2 * Real.pi - w by push_cast; ring]
  exact circleDist_of_mem_Icc_zero_pi ⟨by linarith [hw.2], by linarith [hw.1]⟩

/-- Right-ray local affinity of `circleDist`: along any ray `t ↦ x + t * δ`, `circleDist` agrees
with an affine function `a + b * t` on `[0, δ₀]` for some `δ₀ > 0`. -/
theorem exists_ray_affine_circleDist (x δ : ℝ) :
    ∃ a b δ₀ : ℝ, 0 < δ₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) δ₀, circleDist (x + t * δ) = a + b * t := by
  let u : ℝ := modTwoPi x
  have hper : ∀ t : ℝ, circleDist (x + t * δ) = circleDist (u + t * δ) := fun t ↦ by
    rw [show x + t * δ = (u + t * δ) + (toIcoDiv Real.two_pi_pos 0 x : ℤ) * (2 * Real.pi) by
      linarith [self_sub_modTwoPi_eq x], circleDist_periodic]
  by_cases hδ : δ = 0
  · refine ⟨circleDist u, 0, 1, zero_lt_one, fun t _ ↦ ?_⟩
    have h0 := hper 0; simp only [zero_mul, add_zero] at h0; simp [hδ, h0]
  · have habs : 0 < |δ| := abs_pos.mpr hδ
    have hu_mem : u ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := modTwoPi_mem_Ico x
    rcases eq_or_lt_of_le hu_mem.1 with hu0 | hu_pos
    · have hu0' : u = 0 := hu0.symm
      rcases lt_or_gt_of_ne hδ with hneg | hpos
      · refine ⟨0, -δ, Real.pi / (-δ), div_pos Real.pi_pos (by linarith), fun t ht ↦ ?_⟩
        have hle : t * (-δ) ≤ Real.pi := (le_div_iff₀ (by linarith)).mp ht.2
        rw [hper, hu0', zero_add,
          circleDist_of_mem_Icc_neg_pi_zero ⟨by linarith, by nlinarith [ht.1]⟩]; ring
      · refine ⟨0, δ, Real.pi / δ, div_pos Real.pi_pos hpos, fun t ht ↦ ?_⟩
        rw [hper, hu0', zero_add,
          circleDist_of_mem_Icc_zero_pi ⟨mul_nonneg ht.1 hpos.le, (le_div_iff₀ hpos).mp ht.2⟩]; ring
    · rcases lt_trichotomy u Real.pi with hlt_pi | hu_pi | hgt_pi
      · let r : ℝ := min u (Real.pi - u)
        refine ⟨u, δ, r / |δ|, div_pos (lt_min hu_pos (by linarith)) habs, fun t ht ↦ ?_⟩
        rcases abs_le.mp (show |t * δ| ≤ r by
          rw [abs_mul, abs_of_nonneg ht.1]; exact (le_div_iff₀ habs).mp ht.2) with ⟨hl, hr'⟩
        rw [hper, circleDist_of_mem_Icc_zero_pi ⟨by linarith [min_le_left u (Real.pi - u)],
          by linarith [min_le_right u (Real.pi - u)]⟩]; ring
      · rcases lt_or_gt_of_ne hδ with hneg | hpos
        · refine ⟨Real.pi, δ, Real.pi / (-δ), div_pos Real.pi_pos (by linarith), fun t ht ↦ ?_⟩
          have hle : t * (-δ) ≤ Real.pi := (le_div_iff₀ (by linarith)).mp ht.2
          rw [hper, hu_pi, circleDist_of_mem_Icc_zero_pi ⟨by linarith, by nlinarith [ht.1]⟩]; ring
        · refine ⟨Real.pi, -δ, Real.pi / δ, div_pos Real.pi_pos hpos, fun t ht ↦ ?_⟩
          have hle : t * δ ≤ Real.pi := (le_div_iff₀ hpos).mp ht.2
          rw [hper, hu_pi,
            circleDist_of_mem_Icc_pi_two_pi ⟨by nlinarith [ht.1], by linarith⟩]; ring
      · let r : ℝ := min (u - Real.pi) (2 * Real.pi - u)
        refine ⟨2 * Real.pi - u, -δ, r / |δ|,
          div_pos (lt_min (by linarith) (by linarith [hu_mem.2])) habs, fun t ht ↦ ?_⟩
        rcases abs_le.mp (show |t * δ| ≤ r by
          rw [abs_mul, abs_of_nonneg ht.1]; exact (le_div_iff₀ habs).mp ht.2) with ⟨hl, hr'⟩
        rw [hper, circleDist_of_mem_Icc_pi_two_pi
          ⟨by linarith [min_le_left (u - Real.pi) (2 * Real.pi - u)],
            by linarith [min_le_right (u - Real.pi) (2 * Real.pi - u)]⟩]; ring

/-- Global right-directional differentiability of `circleDist` on `ℝ`. -/
theorem isDirDifferentiable_circleDist : VariationalAnalysis.IsDirDifferentiable circleDist := by
  rw [VariationalAnalysis.isDirDifferentiable_iff]; intro x
  rw [VariationalAnalysis.isDirDifferentiableAt_iff]; intro v
  obtain ⟨a, b, δ₀, hδ₀, hray⟩ := exists_ray_affine_circleDist x v
  have ha : circleDist x = a := by simpa using hray 0 ⟨le_rfl, hδ₀.le⟩
  refine ⟨b, ?_⟩
  rw [VariationalAnalysis.hasRightDirDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hδ₀] with t ht
  simp only [smul_eq_mul]
  rw [hray t ⟨ht.1.le, ht.2⟩, ha]
  field_simp [ht.1.ne']
  ring

private lemma exists_ray_affine_min_lt {g₁ g₂ : ℝ → ℝ} {a₁ b₁ δ₁ a₂ b₂ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hlt : a₁ < a₂)
    (hg₁ : ∀ t ∈ Set.Icc 0 δ₁, g₁ t = a₁ + b₁ * t) (hg₂ : ∀ t ∈ Set.Icc 0 δ₂, g₂ t = a₂ + b₂ * t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc 0 δ, min (g₁ t) (g₂ t) = a₁ + b₁ * t := by
  by_cases hb : b₁ ≤ b₂
  · refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
    rw [hg₁ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩,
      hg₂ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩, min_eq_left (by nlinarith [ht.1])]
  · push Not at hb
    refine ⟨min (min δ₁ δ₂) ((a₂ - a₁) / (b₁ - b₂)),
      lt_min (lt_min hδ₁ hδ₂) (div_pos (by linarith) (by linarith)), fun t ht ↦ ?_⟩
    have hsub : t * (b₁ - b₂) ≤ a₂ - a₁ :=
      (le_div_iff₀ (by linarith)).mp (ht.2.trans (min_le_right _ _))
    have htm := ht.2.trans (min_le_left _ _)
    rw [hg₁ t ⟨ht.1, htm.trans (min_le_left _ _)⟩,
      hg₂ t ⟨ht.1, htm.trans (min_le_right _ _)⟩, min_eq_left (by linarith)]

private lemma exists_ray_affine_min {f₁ f₂ : ℝ → ℝ}
    (h₁ : ∃ a b δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc 0 δ, f₁ t = a + b * t)
    (h₂ : ∃ a b δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc 0 δ, f₂ t = a + b * t) :
    ∃ a b δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc 0 δ, min (f₁ t) (f₂ t) = a + b * t := by
  obtain ⟨a₁, b₁, δ₁, hδ₁, hf₁⟩ := h₁; obtain ⟨a₂, b₂, δ₂, hδ₂, hf₂⟩ := h₂
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · obtain ⟨δ, hδ, h⟩ := exists_ray_affine_min_lt hδ₁ hδ₂ hlt hf₁ hf₂
    exact ⟨a₁, b₁, δ, hδ, h⟩
  · refine ⟨a₁, min b₁ b₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
    rw [hf₁ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩, hf₂ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩]
    rcases le_total b₁ b₂ with hb | hb
    · rw [min_eq_left hb, min_eq_left (by nlinarith [ht.1])]
    · rw [min_eq_right hb, min_eq_right (by nlinarith [ht.1])]
  · obtain ⟨δ, hδ, h⟩ := exists_ray_affine_min_lt hδ₂ hδ₁ hgt hf₂ hf₁
    exact ⟨a₂, b₂, δ, hδ, fun t ht ↦ by rw [min_comm, h t ht]⟩

private lemma exists_ray_affine_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℝ → ℝ)
    (hg : ∀ l ∈ s, ∃ a b δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc 0 δ, g l t = a + b * t) :
    ∃ a b δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc 0 δ, s.inf' hs (fun l ↦ g l t) = a + b * t := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton l =>
    obtain ⟨a, b, δ, hδ, hl⟩ := hg l (Finset.mem_singleton_self l)
    exact ⟨a, b, δ, hδ, fun t ht ↦ by simp [hl t ht]⟩
  | cons l s' hnotmem hs' ih =>
    obtain ⟨a, b, δ, hδ, hmin⟩ := exists_ray_affine_min (hg l (Finset.mem_cons_self l s'))
      (ih fun u hu ↦ hg u (Finset.mem_cons_of_mem hu))
    exact ⟨a, b, δ, hδ, fun t ht ↦ by rw [Finset.inf'_cons hs', hmin t ht]⟩

private lemma exists_pos_forall_mem_finset {ι : Type*} (s : Finset ι) {P : ι → ℝ → Prop}
    (h : ∀ x ∈ s, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc 0 δ, P x t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, ∀ t ∈ Set.Icc 0 δ, P x t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
  | insert a s' ha ih =>
    obtain ⟨δ₁, hδ₁, haP⟩ := h a (Finset.mem_insert_self a s')
    obtain ⟨δ₂, hδ₂, hsP⟩ := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx t ht ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact haP t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    · exact hsP x hxs t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩

private lemma frobenius_norm_eq_sqrt_sum {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ = Real.sqrt (∑ i : m, ∑ j : n, M i j ^ 2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

private lemma hasRightDirDerivAt_frobenius_of_ray_affine {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (M : E → Matrix (Fin n) (Fin n) ℝ) (r v : E)
    (hray : ∀ i j : Fin n, ∃ a b δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc 0 δ, M (r + t • v) i j = a + b * t) :
    ∃ d : ℝ, VariationalAnalysis.HasRightDirDerivAt (fun x ↦ ‖M x‖) r v d := by
  let a : Fin n → Fin n → ℝ := fun i j ↦ (hray i j).choose
  let b : Fin n → Fin n → ℝ := fun i j ↦ (hray i j).choose_spec.choose
  obtain ⟨δ₁, hδ₁, hM⟩ := exists_pos_forall_mem_finset (Finset.univ : Finset (Fin n × Fin n))
    fun p _ ↦ (hray p.1 p.2).choose_spec.choose_spec
  let P₀ : ℝ := ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2
  let P₁ : ℝ := 2 * ∑ i : Fin n, ∑ j : Fin n, a i j * b i j
  let P₂ : ℝ := ∑ i : Fin n, ∑ j : Fin n, b i j ^ 2
  have hP₀_nn : 0 ≤ P₀ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hP₂_nn : 0 ≤ P₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hnorm_eq : ∀ t ∈ Set.Icc (0 : ℝ) δ₁,
      ‖M (r + t • v)‖ = Real.sqrt (P₀ + P₁ * t + P₂ * t ^ 2) := fun t ht ↦ by
    rw [frobenius_norm_eq_sqrt_sum]; congr 1
    have hstep : ∀ i j : Fin n, (M (r + t • v) i j) ^ 2 =
        a i j ^ 2 + 2 * (a i j * b i j) * t + b i j ^ 2 * t ^ 2 := fun i j ↦ by
      rw [hM (i, j) (Finset.mem_univ _) t ht]; ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    dsimp only [P₀, P₁, P₂]
  have hnorm0 : ‖M r‖ = Real.sqrt P₀ := by simpa using hnorm_eq 0 ⟨le_rfl, hδ₁.le⟩
  rcases eq_or_lt_of_le hP₀_nn with hP₀_zero | hP₀_pos
  · have ha_zero : ∀ i j : Fin n, a i j = 0 := fun i j ↦ by
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun u _ ↦ sq_nonneg _).mp hP₀_zero.symm i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ sq_nonneg _).mp hrow j (Finset.mem_univ j))
    have hP₁_zero : P₁ = 0 := by simp [P₁, ha_zero]
    refine ⟨Real.sqrt P₂, ?_⟩; rw [VariationalAnalysis.hasRightDirDerivAt_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hδ₁] with t ht
    rw [hnorm_eq t ⟨ht.1.le, ht.2⟩, hnorm0, ← hP₀_zero, hP₁_zero, zero_mul, add_zero, zero_add,
      Real.sqrt_zero, sub_zero, Real.sqrt_mul hP₂_nn, Real.sqrt_sq ht.1.le,
      mul_div_cancel_right₀ _ ht.1.ne']
  · refine ⟨P₁ / (2 * Real.sqrt P₀), ?_⟩; rw [VariationalAnalysis.hasRightDirDerivAt_iff]
    have hc_poly : Tendsto (fun t : ℝ ↦ P₀ + P₁ * t + P₂ * t ^ 2) (𝓝 (0 : ℝ)) (𝓝 P₀) := by
      simpa using ((tendsto_const_nhds (x := P₀)).add
        ((tendsto_const_nhds (x := P₁)).mul (tendsto_id (x := 𝓝 (0 : ℝ))))).add
        ((tendsto_const_nhds (x := P₂)).mul ((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2))
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < P₀ + P₁ * t + P₂ * t ^ 2 :=
      hc_poly.eventually (Ioi_mem_nhds hP₀_pos)
    have hc_num : Tendsto (fun t : ℝ ↦ P₁ + P₂ * t) (𝓝 (0 : ℝ)) (𝓝 P₁) := by
      simpa using (tendsto_const_nhds (x := P₁)).add
        ((tendsto_const_nhds (x := P₂)).mul (tendsto_id (x := 𝓝 (0 : ℝ))))
    have hc_den : Tendsto (fun t : ℝ ↦ Real.sqrt (P₀ + P₁ * t + P₂ * t ^ 2) + Real.sqrt P₀)
        (𝓝 (0 : ℝ)) (𝓝 (2 * Real.sqrt P₀)) := by
      simpa [two_mul] using ((Real.continuous_sqrt.tendsto P₀).comp hc_poly).add tendsto_const_nhds
    have hrat := (Tendsto.div hc_num hc_den (by positivity)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine hrat.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hδ₁, hpos_ev.filter_mono nhdsWithin_le_nhds] with t ht hpt
    rw [hnorm_eq t ⟨ht.1.le, ht.2⟩, hnorm0]
    have hden_pos : 0 < Real.sqrt (P₀ + P₁ * t + P₂ * t ^ 2) + Real.sqrt P₀ := by positivity
    rw [Pi.div_apply, div_eq_div_iff hden_pos.ne' ht.1.ne']
    nlinarith [Real.sq_sqrt hpt.le, Real.sq_sqrt hP₀_pos.le]

private lemma residualMatrix_ray_affine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r d : Fin n → ℝ) (i j : Fin n) :
    ∃ a b δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) δ, residualMatrix A (fun u ↦ r u + t * d u) i j = a + b * t := by
  by_cases h0 : A i j = 0
  · exact ⟨0, 0, 1, zero_lt_one, fun t _ ↦ by simp [residualMatrix_of_eq_zero _ h0]⟩
  · obtain ⟨a, b, δ, hδ, hray⟩ := exists_ray_affine_circleDist (r i - r j - A i j) (d i - d j)
    refine ⟨a, b, δ, hδ, fun t ht ↦ ?_⟩
    rw [residualMatrix_of_ne_zero_eq_circleDist _ h0,
      show (r i + t * d i) - (r j + t * d j) - A i j =
        (r i - r j - A i j) + t * (d i - d j) by ring, hray t ht]

/-- Global right-directional differentiability of `upsetLoss A` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isDirDifferentiable_upsetLoss {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    VariationalAnalysis.IsDirDifferentiable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ upsetLoss A x) := by
  rw [VariationalAnalysis.isDirDifferentiable_iff]; intro r
  rw [VariationalAnalysis.isDirDifferentiableAt_iff]; intro v
  obtain ⟨d, hd⟩ := hasRightDirDerivAt_frobenius_of_ray_affine
    (fun x : EuclideanSpace ℝ (Fin n) ↦ residualMatrix A x) r v
    (fun i j ↦ residualMatrix_ray_affine A r v i j)
  refine ⟨(1 / (nonzeroCount A : ℝ)) * d, ?_⟩
  convert hd.const_mul (1 / (nonzeroCount A : ℝ)) using 1
  ext x; rw [upsetLoss_def, one_div_mul_eq_div]

/-- Right-ray local affinity of `kResidualMatrix A · i j` along any ray `t ↦ r + t • v`. -/
theorem kResidualMatrix_ray_affine {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r v : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    ∃ a b δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) δ, kResidualMatrix A (r + t • v) i j = a + b * t := by
  obtain ⟨a, b, δ, hδ, hinf⟩ := exists_ray_affine_finset_inf' Finset.univ Finset.univ_nonempty
    (fun l t ↦ kGroupResidualMatrix A (r + t • v) l i j) fun l _ ↦ by
      obtain ⟨a, b, δ, hδ, h⟩ := residualMatrix_ray_affine A (r · l) (v · l) i j
      exact ⟨a, b, δ, hδ, fun t ht ↦ by rw [kGroupResidualMatrix_apply]; exact h t ht⟩
  exact ⟨a, b, δ, hδ, fun t ht ↦ by rw [kResidualMatrix_apply, hinf t ht]⟩

/-- Global right-directional differentiability of `kUpsetLoss A` on `Matrix (Fin n) (Fin k) ℝ`
equipped with the Frobenius norm. -/
theorem isDirDifferentiable_kUpsetLoss {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ) :
    VariationalAnalysis.IsDirDifferentiable (kUpsetLoss (k := k) A) := by
  rw [VariationalAnalysis.isDirDifferentiable_iff]; intro r
  rw [VariationalAnalysis.isDirDifferentiableAt_iff]; intro v
  obtain ⟨d, hd⟩ := hasRightDirDerivAt_frobenius_of_ray_affine
    (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kResidualMatrix A x) r v
    (kResidualMatrix_ray_affine A r v)
  refine ⟨(1 / (nonzeroCount A : ℝ)) * d, ?_⟩
  convert hd.const_mul (1 / (nonzeroCount A : ℝ)) using 1
  ext x; rw [kUpsetLoss_def, one_div_mul_eq_div]

private lemma convex_angularBox (n : ℕ) : Convex ℝ (angularBox n) := by
  intro x hx y hy a b ha hb hab; rw [mem_angularBox_iff] at hx hy ⊢
  exact fun i ↦ convex_Icc (0 : ℝ) (2 * Real.pi) (hx i) (hy i) ha hb hab

/-- Convexity of the `k`-synchronization box `kAngularBox n k = [0, 2π]^{n × k}`. -/
theorem convex_kAngularBox (n k : ℕ) : Convex ℝ (kAngularBox n k) := by
  intro x hx y hy a b ha hb hab; rw [mem_kAngularBox_iff] at hx hy ⊢
  exact fun i l ↦ convex_Icc (0 : ℝ) (2 * Real.pi) (hx i l) (hy i l) ha hb hab

/-- Every unconstrained local minimizer of `upsetLoss A` on `EuclideanSpace ℝ (Fin n)` is an
unconstrained directional stationary point of `upsetLoss A`. -/
theorem prop_sol_unconstrained {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n))
    (hmin : IsLocalMin (fun x : EuclideanSpace ℝ (Fin n) ↦ upsetLoss A x) r) :
    VariationalAnalysis.IsDirStationary
      (fun x : EuclideanSpace ℝ (Fin n) ↦ upsetLoss A x) r :=
  VariationalAnalysis.IsLocalMin.isDirStationary hmin
    (VariationalAnalysis.isDirDifferentiable_iff.mp (isDirDifferentiable_upsetLoss A) r)

/-- Every constrained local minimizer of `upsetLoss A` on `angularBox n = [0, 2π]^n` is a
constrained directional stationary point on `angularBox n`, equivalently satisfying
`(upsetLoss A + charIndicator (angularBox n))'(r; d) ≥ 0` in every ambient direction `d`. -/
theorem prop_sol_constrained {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ angularBox n)
    (hmin : IsLocalMinOn (fun x : EuclideanSpace ℝ (Fin n) ↦ upsetLoss A x) (angularBox n) r) :
    VariationalAnalysis.IsDirStationaryOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦ upsetLoss A x) (angularBox n) r ∧
      ∀ d : EuclideanSpace ℝ (Fin n), ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : EuclideanSpace ℝ (Fin n) ↦
            ((upsetLoss A x : ℝ) : EReal) + VariationalAnalysis.charIndicator (angularBox n) x)
          r d v ∧ 0 ≤ v := by
  have hdiff := VariationalAnalysis.isDirDifferentiable_iff.mp (isDirDifferentiable_upsetLoss A) r
  have hstat := VariationalAnalysis.IsLocalMinOn.isDirStationaryOn
    (convex_angularBox n) hr hmin fun v _ ↦ VariationalAnalysis.isDirDifferentiableAt_iff.mp hdiff v
  exact ⟨hstat, (VariationalAnalysis.isDirStationaryOn_iff_charIndicator_nonneg
    (convex_angularBox n) hr hdiff).mp hstat⟩

/-- Every unconstrained local minimizer of `kUpsetLoss A` on `Matrix (Fin n) (Fin k) ℝ` is an
unconstrained directional stationary point. -/
theorem prop_sol_general_k_unconstrained {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (hmin : IsLocalMin (kUpsetLoss A) r) :
    VariationalAnalysis.IsDirStationary (kUpsetLoss A) r :=
  VariationalAnalysis.IsLocalMin.isDirStationary hmin
    (VariationalAnalysis.isDirDifferentiable_iff.mp (isDirDifferentiable_kUpsetLoss A) r)

/-- Every unconstrained local minimizer of `kUpsetLoss A + c` (for any fixed-graph cycle constant
`c : ℝ`) on `Matrix (Fin n) (Fin k) ℝ` is an unconstrained directional stationary point. -/
theorem prop_sol_general_k_add_const_unconstrained {n k : ℕ} [NeZero k]
    (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (r : Matrix (Fin n) (Fin k) ℝ)
    (hmin : IsLocalMin (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + c) r) :
    VariationalAnalysis.IsDirStationary
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + c) r := by
  refine VariationalAnalysis.IsLocalMin.isDirStationary hmin
    (VariationalAnalysis.isDirDifferentiableAt_iff.mpr fun v ↦ ?_)
  obtain ⟨d, hd⟩ := VariationalAnalysis.isDirDifferentiableAt_iff.mp
    (VariationalAnalysis.isDirDifferentiable_iff.mp (isDirDifferentiable_kUpsetLoss A) r) v
  exact ⟨d + 0, hd.add (VariationalAnalysis.HasRightDirDerivAt.const c r v)⟩

/-- Every constrained local minimizer of `kUpsetLoss A` on `kAngularBox n k` is a constrained
directional stationary point on `kAngularBox n k`, equivalently satisfying nonnegativity of the
extended-real right directional derivative of `kUpsetLoss A + charIndicator (kAngularBox n k)`. -/
theorem prop_sol_general_k_constrained {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    {r : Matrix (Fin n) (Fin k) ℝ} (hr : r ∈ kAngularBox n k)
    (hmin : IsLocalMinOn (kUpsetLoss A) (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn (kUpsetLoss A) (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            ((kUpsetLoss A x : ℝ) : EReal) +
              VariationalAnalysis.charIndicator (kAngularBox n k) x) r d v ∧ 0 ≤ v := by
  have hdiff := VariationalAnalysis.isDirDifferentiable_iff.mp (isDirDifferentiable_kUpsetLoss A) r
  have hstat := VariationalAnalysis.IsLocalMinOn.isDirStationaryOn (convex_kAngularBox n k) hr hmin
    fun v _ ↦ VariationalAnalysis.isDirDifferentiableAt_iff.mp hdiff v
  exact ⟨hstat, (VariationalAnalysis.isDirStationaryOn_iff_charIndicator_nonneg
    (convex_kAngularBox n k) hr hdiff).mp hstat⟩

/-- Every constrained local minimizer of `kUpsetLoss A + c` (for any fixed-graph cycle constant
`c : ℝ`) on `kAngularBox n k` is a constrained directional stationary point on `kAngularBox n k`. -/
theorem prop_sol_general_k_add_const_constrained {n k : ℕ} [NeZero k]
    (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) {r : Matrix (Fin n) (Fin k) ℝ}
    (hr : r ∈ kAngularBox n k)
    (hmin : IsLocalMinOn (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + c)
      (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + c) (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            (((kUpsetLoss A x + c : ℝ) : EReal) +
              VariationalAnalysis.charIndicator (kAngularBox n k) x)) r d v ∧ 0 ≤ v := by
  have hdiff : VariationalAnalysis.IsDirDifferentiableAt
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + c) r :=
    VariationalAnalysis.isDirDifferentiableAt_iff.mpr fun v ↦ by
      obtain ⟨d, hd⟩ := VariationalAnalysis.isDirDifferentiableAt_iff.mp
        (VariationalAnalysis.isDirDifferentiable_iff.mp (isDirDifferentiable_kUpsetLoss A) r) v
      exact ⟨d + 0, hd.add (VariationalAnalysis.HasRightDirDerivAt.const c r v)⟩
  have hstat := VariationalAnalysis.IsLocalMinOn.isDirStationaryOn (convex_kAngularBox n k) hr hmin
    fun v _ ↦ VariationalAnalysis.isDirDifferentiableAt_iff.mp hdiff v
  exact ⟨hstat, (VariationalAnalysis.isDirStationaryOn_iff_charIndicator_nonneg
    (convex_kAngularBox n k) hr hdiff).mp hstat⟩

/-- When confidence reweighting is omitted and group matrices `fixedGroupAdj A g l` are held fixed,
every unconstrained local minimizer of the cycle objective `fun _ ↦ fixedCycleLoss A g` is an
unconstrained directional stationary point. -/
theorem prop_sol_fixedCycleLoss_unconstrained {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → Fin k) (r : Matrix (Fin n) (Fin k) ℝ)
    (hmin : IsLocalMin (fun _ : Matrix (Fin n) (Fin k) ℝ ↦ fixedCycleLoss A g) r) :
    VariationalAnalysis.IsDirStationary
      (fun _ : Matrix (Fin n) (Fin k) ℝ ↦ fixedCycleLoss A g) r :=
  VariationalAnalysis.IsLocalMin.isDirStationary hmin
    (VariationalAnalysis.isDirDifferentiableAt_iff.mpr fun v ↦
      ⟨0, VariationalAnalysis.HasRightDirDerivAt.const (fixedCycleLoss A g) r v⟩)

/-- When confidence reweighting is omitted and group matrices `fixedGroupAdj A g l` are held fixed,
every constrained local minimizer of `fun _ ↦ fixedCycleLoss A g` on `kAngularBox n k` is a
constrained directional stationary point on `kAngularBox n k`. -/
theorem prop_sol_fixedCycleLoss_constrained {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → Fin k)
    {r : Matrix (Fin n) (Fin k) ℝ} (hr : r ∈ kAngularBox n k)
    (hmin : IsLocalMinOn (fun _ : Matrix (Fin n) (Fin k) ℝ ↦ fixedCycleLoss A g)
      (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn
      (fun _ : Matrix (Fin n) (Fin k) ℝ ↦ fixedCycleLoss A g) (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            ((fixedCycleLoss A g : EReal) +
              VariationalAnalysis.charIndicator (kAngularBox n k) x)) r d v ∧ 0 ≤ v := by
  have hdiff : VariationalAnalysis.IsDirDifferentiableAt
      (fun _ : Matrix (Fin n) (Fin k) ℝ ↦ fixedCycleLoss A g) r :=
    VariationalAnalysis.isDirDifferentiableAt_iff.mpr fun v ↦
      ⟨0, VariationalAnalysis.HasRightDirDerivAt.const (fixedCycleLoss A g) r v⟩
  have hstat := VariationalAnalysis.IsLocalMinOn.isDirStationaryOn (convex_kAngularBox n k) hr hmin
    fun v _ ↦ VariationalAnalysis.isDirDifferentiableAt_iff.mp hdiff v
  exact ⟨hstat, (VariationalAnalysis.isDirStationaryOn_iff_charIndicator_nonneg
    (convex_kAngularBox n k) hr hdiff).mp hstat⟩

/-- When confidence reweighting is omitted and group matrices `fixedGroupAdj A g l` are held fixed,
every unconstrained local minimizer of the combined objective `kUpsetLoss A x + fixedCycleLoss A g`
is an unconstrained directional stationary point. -/
theorem prop_sol_kUpset_add_fixedCycleLoss_unconstrained {n k : ℕ} [NeZero k]
    (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → Fin k) (r : Matrix (Fin n) (Fin k) ℝ)
    (hmin : IsLocalMin (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + fixedCycleLoss A g) r) :
    VariationalAnalysis.IsDirStationary
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + fixedCycleLoss A g) r :=
  prop_sol_general_k_add_const_unconstrained A (fixedCycleLoss A g) r hmin

/-- When confidence reweighting is omitted and group matrices `fixedGroupAdj A g l` are held fixed,
every constrained local minimizer of the combined objective `kUpsetLoss A x + fixedCycleLoss A g`
on `kAngularBox n k` is a constrained directional stationary point on `kAngularBox n k`. -/
theorem prop_sol_kUpset_add_fixedCycleLoss_constrained {n k : ℕ} [NeZero k]
    (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → Fin k)
    {r : Matrix (Fin n) (Fin k) ℝ} (hr : r ∈ kAngularBox n k)
    (hmin : IsLocalMinOn (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + fixedCycleLoss A g)
      (kAngularBox n k) r) :
    VariationalAnalysis.IsDirStationaryOn
      (fun x : Matrix (Fin n) (Fin k) ℝ ↦ kUpsetLoss A x + fixedCycleLoss A g)
      (kAngularBox n k) r ∧
      ∀ d : Matrix (Fin n) (Fin k) ℝ, ∃ v : EReal,
        VariationalAnalysis.HasRightDirDerivAtEReal
          (fun x : Matrix (Fin n) (Fin k) ℝ ↦
            (((kUpsetLoss A x + fixedCycleLoss A g : ℝ) : EReal) +
              VariationalAnalysis.charIndicator (kAngularBox n k) x)) r d v ∧ 0 ≤ v :=
  prop_sol_general_k_add_const_constrained A (fixedCycleLoss A g) hr hmin

private lemma angularMSE_two_pair_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) Real.pi) :
    angularMSE ![α, 0] (0 : Fin 2 → ℝ) = α ^ 2 / 2 := by
  rw [angularMSE_def]; refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine ⟨modTwoPi (-α / 2), modTwoPi_mem_Ico _, ?_⟩
    dsimp only; rw [Fin.sum_univ_two]; simp only [Pi.zero_apply]
    have hq := self_sub_modTwoPi_eq (-α / 2)
    have h1 : ![α, (0 : ℝ)] 0 + modTwoPi (-α / 2) - 0 =
        α / 2 + (-toIcoDiv Real.two_pi_pos 0 (-α / 2) : ℤ) * (2 * Real.pi) := by
      simp only [Matrix.cons_val_zero]; push_cast; linarith
    have h2 : ![α, (0 : ℝ)] 1 + modTwoPi (-α / 2) - 0 =
        -α / 2 + (-toIcoDiv Real.two_pi_pos 0 (-α / 2) : ℤ) * (2 * Real.pi) := by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; linarith
    rw [h1, h2, circleDist_periodic, circleDist_periodic,
      circleDist_of_mem_Icc_zero_pi ⟨by linarith [hα.1], by linarith [hα.1, hα.2]⟩,
      circleDist_of_mem_Icc_neg_pi_zero ⟨by linarith [hα.1, hα.2], by linarith [hα.1]⟩]; ring
  · rintro y ⟨θ₀, _, rfl⟩; dsimp only; rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero, zero_add]
    have htri : α ≤ circleDist (α + θ₀) + circleDist θ₀ := by
      calc α = circleDist α := (circleDist_of_mem_Icc_zero_pi hα).symm
        _ = circleDist ((α + θ₀) + (-θ₀)) := by ring_nf
        _ ≤ circleDist (α + θ₀) + circleDist (-θ₀) := circleDist_add_le _ _
        _ = circleDist (α + θ₀) + circleDist θ₀ := by rw [circleDist_neg]
    nlinarith [hα.1, sq_nonneg (circleDist (α + θ₀) - circleDist θ₀)]

/-- Concrete `n = 2` counterexample showing that a global (hence unconstrained and box-constrained
local) minimizer `r ∈ angularBox 2` of `upsetLoss A` on a valid offset adjacency matrix `A` with
`0 < nonzeroCount A` need not be an unconstrained or `angularBox 2`-constrained directional
stationary point of `x ↦ angularMSE x R`. -/
theorem not_prop_sol_SI_mse_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (R : Fin 2 → ℝ) (r : EuclideanSpace ℝ (Fin 2)),
      IsOffsetAdjacency A ∧ 0 < nonzeroCount A ∧
        (∀ i : Fin 2, R i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧ r ∈ angularBox 2 ∧
        IsMinOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ upsetLoss A x) Set.univ r ∧
        IsLocalMin (fun x : EuclideanSpace ℝ (Fin 2) ↦ upsetLoss A x) r ∧
        IsLocalMinOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ upsetLoss A x) (angularBox 2) r ∧
        ¬ VariationalAnalysis.IsDirStationary
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ angularMSE x R) r ∧
        ¬ VariationalAnalysis.IsDirStationaryOn
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ angularMSE x R) (angularBox 2) r := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, Real.pi / 2], ![0, 0]]
  let R : Fin 2 → ℝ := 0
  let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 0]
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hOff : IsOffsetAdjacency A := by
    rw [isOffsetAdjacency_iff, isOneSidedAdjacency_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp [A],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]⟩, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact ⟨by change (0 : ℝ) ≤ 0; exact le_rfl,
        by change (0 : ℝ) < 2 * Real.pi; exact Real.two_pi_pos⟩
    · exact ⟨by change 0 ≤ Real.pi / 2; positivity,
        by change Real.pi / 2 < 2 * Real.pi; linarith [Real.pi_pos]⟩
    · exact ⟨by change (0 : ℝ) ≤ 0; exact le_rfl,
        by change (0 : ℝ) < 2 * Real.pi; exact Real.two_pi_pos⟩
    · exact ⟨by change (0 : ℝ) ≤ 0; exact le_rfl,
        by change (0 : ℝ) < 2 * Real.pi; exact Real.two_pi_pos⟩
  have hnz : 0 < nonzeroCount A := nonzeroCount_pos_iff.mpr ⟨0, 1, by simp [A, Real.pi_ne_zero]⟩
  have hR : ∀ i : Fin 2, R i ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩
  have hr_box : r ∈ angularBox 2 := by
    rw [mem_angularBox_iff]; intro i; fin_cases i
    · change Real.pi / 2 ∈ Set.Icc 0 (2 * Real.pi)
      exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    · change (0 : ℝ) ∈ Set.Icc 0 (2 * Real.pi); exact ⟨le_rfl, Real.two_pi_pos.le⟩
  have hres_zero : residualMatrix A r = 0 := by
    ext i j; fin_cases i <;> fin_cases j
    · exact residualMatrix_of_eq_zero r (by simp [A])
    · rw [residualMatrix_of_ne_zero_eq_circleDist r (by simp [A, Real.pi_ne_zero])]
      change circleDist (Real.pi / 2 - 0 - Real.pi / 2) = 0; simp
    · exact residualMatrix_of_eq_zero r (by simp [A])
    · exact residualMatrix_of_eq_zero r (by simp [A])
  have hupset_r : upsetLoss A r = 0 := by rw [upsetLoss_def, hres_zero, norm_zero, zero_div]
  have hmin_univ : IsMinOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ upsetLoss A x) Set.univ r := by
    intro x _; change upsetLoss A r ≤ upsetLoss A x
    rw [hupset_r, upsetLoss_def]; exact div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hloc_un : IsLocalMin (fun x : EuclideanSpace ℝ (Fin 2) ↦ upsetLoss A x) r :=
    hmin_univ.isLocalMin Filter.univ_mem
  have hloc_on := hloc_un.isLocalMinOn (angularBox 2)
  have hd_deriv : VariationalAnalysis.HasRightDirDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ angularMSE x R) r d (-Real.pi / 2) := by
    rw [VariationalAnalysis.hasRightDirDerivAt_iff]
    have hc : Continuous (fun t : ℝ ↦ -Real.pi / 2 + t / 2) :=
      continuous_const.add (continuous_id.div_const 2)
    refine (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi / 2))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with t ht
    have hvec_r : (r : Fin 2 → ℝ) = ![Real.pi / 2, 0] := by ext i; fin_cases i <;> rfl
    have hvec_t : ((r + t • d : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ) = ![Real.pi / 2 - t, 0] := by
      ext i; fin_cases i
      · change Real.pi / 2 + t * (-1) = Real.pi / 2 - t; ring
      · change (0 : ℝ) + t * 0 = 0; ring
    rw [hvec_t, hvec_r,
      angularMSE_two_pair_zero ⟨by linarith [ht.2], by linarith [ht.1, Real.pi_pos]⟩,
      angularMSE_two_pair_zero ⟨by positivity, by linarith [Real.pi_pos]⟩]
    field_simp [ht.1.ne']; ring
  have hnot_un : ¬ VariationalAnalysis.IsDirStationary
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ angularMSE x R) r := by
    rw [VariationalAnalysis.isDirStationary_iff]; intro hstat
    obtain ⟨v, hv, hv0⟩ := hstat d; linarith [hd_deriv.unique hv, Real.pi_pos]
  have hnot_on : ¬ VariationalAnalysis.IsDirStationaryOn
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ angularMSE x R) (angularBox 2) r := by
    rw [VariationalAnalysis.isDirStationaryOn_iff]; rintro ⟨_, hstat⟩
    have hfeas : d ∈ VariationalAnalysis.feasibleDirCone (angularBox 2) r := by
      rw [VariationalAnalysis.mem_feasibleDirCone_iff]
      refine ⟨Real.pi / 4, by positivity, ?_⟩
      rw [mem_angularBox_iff]; intro i; fin_cases i
      · change Real.pi / 2 + (Real.pi / 4) * (-1) ∈ Set.Icc 0 (2 * Real.pi)
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · change (0 : ℝ) + (Real.pi / 4) * 0 ∈ Set.Icc 0 (2 * Real.pi)
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨v, hv, hv0⟩ := hstat d hfeas; linarith [hd_deriv.unique hv, Real.pi_pos]
  exact ⟨A, R, r, hOff, hnz, hR, hr_box, hmin_univ, hloc_un, hloc_on, hnot_un, hnot_on⟩

end Papers.arxiv_2310_05842
