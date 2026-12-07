module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nedialko S. Nedialkov, John D. Pryce,
   "Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations",
   arXiv:2503.21078, https://arxiv.org/abs/2503.21078, DOI: https://doi.org/10.1137/24m1716161.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2503_21078.SpringPendulumCodeList

/-!
# Numerical Diagnostics, Planar Pleiades Gravity System, and 1D Brusselator

Formalization of Section 5 of Nedialkov and Pryce (`arXiv:2503.21078v1`):
Jorba–Zou tolerance-based Taylor order selection, Barrio's linear
stability stepsize scaling `h = r(p) / |λ|`, significant correct digits (`SCD`), the 2D `n`-body
and 7-body Pleiades gravitational system (`finrank = 4 n = 28`), and the `2 N`-state 1D
finite-difference Brusselator reaction-diffusion system, together with compiling disproofs of the
printed Pleiades exponent (`3/2` vs `3`) and Brusselator discrete Laplacian (`-2 i` vs `-2 u_i`).

## Main declarations

* Order selection, stability stepsize & `SCD`: `Papers.arxiv_2503_21078.odetsOrder`,
  `Papers.arxiv_2503_21078.odetsOrder_antitone`, `Papers.arxiv_2503_21078.one_le_odetsOrder`,
  `Papers.arxiv_2503_21078.barrioStepsize`,
  `Papers.arxiv_2503_21078.barrioStepsize_affine_strictMono`,
  `Papers.arxiv_2503_21078.significantCorrectDigits`,
  `Papers.arxiv_2503_21078.strictAntiOn_significantCorrectDigits`.
* Pleiades `n`-body / 7-body system: `Papers.arxiv_2503_21078.finrank_pleiades_phaseSpace`,
  `Papers.arxiv_2503_21078.finrank_pleiades_phaseSpace_fin7`,
  `Papers.arxiv_2503_21078.unitDir`, `Papers.arxiv_2503_21078.pleiadesForce`,
  `Papers.arxiv_2503_21078.pleiadesForcePrinted`,
  `Papers.arxiv_2503_21078.pleiadesForce_eq_div_cube`,
  `Papers.arxiv_2503_21078.pleiadesForce_eq_div_sq_rpow`,
  `Papers.arxiv_2503_21078.sum_pleiadesForce_eq_zero`,
  `Papers.arxiv_2503_21078.pleiadesForcePrinted_ne_pleiadesForce_fin7`.
* 1D finite-difference Brusselator: `Papers.arxiv_2503_21078.finrank_brusselator_stateSpace`,
  `Papers.arxiv_2503_21078.brusselatorU`, `Papers.arxiv_2503_21078.brusselatorUPrinted`,
  `Papers.arxiv_2503_21078.brusselatorV`, `Papers.arxiv_2503_21078.brusselatorInitU`,
  `Papers.arxiv_2503_21078.brusselatorInitV`,
  `Papers.arxiv_2503_21078.brusselator_steadyState_eq_zero`,
  `Papers.arxiv_2503_21078.brusselatorUPrinted_steadyState_ne_zero`,
  `Papers.arxiv_2503_21078.exists_benchmarks_witnesses`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`):

* `\label{sc:results}`, `\label{it:bruss}`:
  `odetsOrder`, `odetsOrder_antitone`, `one_le_odetsOrder`, `barrioStepsize`, `barrioStepsize_pos`,
  `barrioStepsize_affine_strictMono`, `significantCorrectDigits`,
  `significantCorrectDigits_rpow_neg_ten`, `strictAntiOn_significantCorrectDigits`, `unitDir`,
  `norm_unitDir`, `pleiadesForce`, `pleiadesForce_eq_div_cube`, `pleiadesForce_eq_div_sq_rpow`,
  `pleiadesForce_skew`, `sum_pleiadesForce_eq_zero`, `brusselatorU`, `brusselatorV`,
  `brusselatorInitU`, `brusselatorInitV`, `brusselator_steadyState_eq_zero`.

## Formalization Notes

1. `TaylorSeries.tex` line 1726 (`arXiv:2503.21078v1`, Section 5.1): second equality of `F_{ij}`
   prints `|p_i - p_j|^{3/2}` instead of `|p_i - p_j|^3` (confusing Euclidean length `|p_i - p_j|`
   with squared distance `|p_i - p_j|^2`); refuted on `Fin 7` in
   `pleiadesForcePrinted_ne_pleiadesForce_fin7`.
2. `TaylorSeries.tex` line 1764 (`arXiv:2503.21078v1`, Section 5.2): discrete Laplacian in `u_i'`
   prints `(u_{i-1} - 2 i + u_{i+1})` instead of `(u_{i-1} - 2 u_i + u_{i+1})`; refuted at the
   homogeneous steady state `(u, v) = (1, 3)` in `brusselatorUPrinted_steadyState_ne_zero`.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2503_21078

open NumericalAnalysis

/-! ### Section 5: Order Selection, Barrio Stability Stepsize, and Significant Correct Digits -/

section Diagnostics

/-- Jorba–Zou tolerance-based Taylor order formula
`p = ⌈-(1 / 2) * log(min(atol, rtol)) + 1⌉` (`eq:orderchoice`). -/
noncomputable def odetsOrder (atol rtol : ℝ) : ℤ := ⌈-(1 / 2 : ℝ) * Real.log (min atol rtol) + 1⌉
theorem odetsOrder_def (atol rtol : ℝ) :
    odetsOrder atol rtol = ⌈-(1 / 2 : ℝ) * Real.log (min atol rtol) + 1⌉ := rfl
@[grind =] theorem odetsOrder_comm (atol rtol : ℝ) :
    odetsOrder atol rtol = odetsOrder rtol atol := by rw [odetsOrder_def, odetsOrder_def, min_comm]
/-- `odetsOrder` is antitone with respect to tightening positive tolerances `atol' ≤ atol` and
`rtol' ≤ rtol`. -/
theorem odetsOrder_antitone {atol atol' rtol rtol' : ℝ}
    (hatol' : 0 < atol') (hatol : atol' ≤ atol) (hrtol' : 0 < rtol') (hrtol : rtol' ≤ rtol) :
    odetsOrder atol rtol ≤ odetsOrder atol' rtol' := by
  rw [odetsOrder_def, odetsOrder_def]
  exact Int.ceil_mono
    (by linarith [Real.log_le_log (lt_min hatol' hrtol') (min_le_min hatol hrtol)])
/-- Whenever `0 < min atol rtol ≤ 1`, the selected Taylor order satisfies `1 ≤ odetsOrder`. -/
theorem one_le_odetsOrder {atol rtol : ℝ} (hpos : 0 < min atol rtol)
    (hle : min atol rtol ≤ 1) : 1 ≤ odetsOrder atol rtol := by
  rw [odetsOrder_def]; exact Int.one_le_ceil_iff.mpr (by linarith [Real.log_nonpos hpos.le hle])
/-- Barrio's linear-stability stepsize estimate `h = r / ‖lam‖` for radius `r` and `lam : ℂ`. -/
noncomputable def barrioStepsize (r : ℝ) (lam : ℂ) : ℝ := r / ‖lam‖
theorem barrioStepsize_def (r : ℝ) (lam : ℂ) : barrioStepsize r lam = r / ‖lam‖ := rfl
/-- `barrioStepsize r lam` is strictly positive when `0 < r` and `lam ≠ 0`. -/
theorem barrioStepsize_pos {r : ℝ} {lam : ℂ} (hr : 0 < r) (hlam : lam ≠ 0) :
    0 < barrioStepsize r lam := div_pos hr (norm_pos_iff.mpr hlam)
/-- Affine decomposition of `barrioStepsize (a + b * p) lam` in the order parameter `p`. -/
@[simp, grind =] theorem barrioStepsize_affine (a b p : ℝ) (lam : ℂ) :
    barrioStepsize (a + b * p) lam = a / ‖lam‖ + (b / ‖lam‖) * p := by
  rw [barrioStepsize_def, add_div, mul_div_right_comm]
/-- When `r(p) = a + b * p` with `0 < b` and `lam ≠ 0`, `barrioStepsize` increases strictly
linearly with `p`. -/
theorem barrioStepsize_affine_strictMono (a : ℝ) {b : ℝ} {lam : ℂ} (hb : 0 < b) (hlam : lam ≠ 0) :
    StrictMono (fun p : ℝ ↦ barrioStepsize (a + b * p) lam) := fun p₁ p₂ hp ↦ by
  simp only [barrioStepsize_affine]; nlinarith [div_pos hb (norm_pos_iff.mpr hlam)]
/-- Number of significant correct digits `SCD(err) = -log₁₀(err)`. -/
noncomputable def significantCorrectDigits (err : ℝ) : ℝ := -Real.logb 10 err
theorem significantCorrectDigits_def (err : ℝ) :
    significantCorrectDigits err = -Real.logb 10 err := rfl
@[simp, grind =] theorem significantCorrectDigits_one : significantCorrectDigits 1 = 0 := by
  simp [significantCorrectDigits_def]
/-- Exact evaluation `significantCorrectDigits (10 ^ (-d)) = d`. -/
@[simp, grind =] theorem significantCorrectDigits_rpow_neg_ten (d : ℝ) :
    significantCorrectDigits ((10 : ℝ) ^ (-d)) = d := by
  rw [significantCorrectDigits_def, Real.logb_rpow (by norm_num) (by norm_num), neg_neg]
/-- `significantCorrectDigits` is strictly decreasing on `(0, +∞)`. -/
theorem strictAntiOn_significantCorrectDigits :
    StrictAntiOn significantCorrectDigits (Set.Ioi 0) := fun x hx y hy hxy ↦ by
  rw [significantCorrectDigits_def, significantCorrectDigits_def, neg_lt_neg_iff]
  exact Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10) hx hy hxy

end Diagnostics

/-! ### Section 5.1 (Problem B): 2D `n`-Body / 7-Body Pleiades System and Exponent Erratum -/

section Pleiades

/-- The first-order phase space `(Fin n → ℝ²) × (Fin n → ℝ²)` has real dimension `4 * n`. -/
theorem finrank_pleiades_phaseSpace (n : ℕ) :
    Module.finrank ℝ
      ((Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin n → EuclideanSpace ℝ (Fin 2))) = 4 * n := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, finrank_euclideanSpace_fin]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
/-- The 7-body planar Pleiades problem has first-order state dimension `28`. -/
theorem finrank_pleiades_phaseSpace_fin7 :
    Module.finrank ℝ
      ((Fin 7 → EuclideanSpace ℝ (Fin 2)) × (Fin 7 → EuclideanSpace ℝ (Fin 2))) = 28 := by
  rw [finrank_pleiades_phaseSpace]
/-- Unit direction vector `unitDir x = ‖x‖⁻¹ • x` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitDir (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (‖x‖)⁻¹ • x
theorem unitDir_def (x : EuclideanSpace ℝ (Fin 2)) : unitDir x = (‖x‖)⁻¹ • x := rfl
@[simp, grind =] theorem unitDir_zero : unitDir 0 = 0 := by simp [unitDir_def]
@[simp, grind =] theorem unitDir_neg (x : EuclideanSpace ℝ (Fin 2)) :
    unitDir (-x) = -unitDir x := by rw [unitDir_def, unitDir_def, norm_neg, smul_neg]
/-- For any nonzero vector `x ≠ 0`, `unitDir x` has Euclidean norm `1`. -/
theorem norm_unitDir {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : ‖unitDir x‖ = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [unitDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
/-- Gravitational force `F_{ij} = (G * m_i * m_j / ‖p_i - p_j‖ ^ 2) • unitDir (p_j - p_i)`. -/
noncomputable def pleiadesForce {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i j : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  (G * m i * m j / ‖p i - p j‖ ^ 2) • unitDir (p j - p i)
theorem pleiadesForce_def {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i j : Fin n) :
    pleiadesForce G m p i j = (G * m i * m j / ‖p i - p j‖ ^ 2) • unitDir (p j - p i) := rfl
@[simp, grind =] theorem pleiadesForce_self {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) : pleiadesForce G m p i i = 0 := by
  simp [pleiadesForce_def]
/-- Exact inverse-cube identity
`pleiadesForce G m p i j = (G * m i * m j / ‖p i - p_j‖ ^ 3) • (p j - p i)`. -/
theorem pleiadesForce_eq_div_cube {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i j : Fin n) :
    pleiadesForce G m p i j = (G * m i * m j / ‖p i - p j‖ ^ 3) • (p j - p i) := by
  rw [pleiadesForce_def, unitDir_def, norm_sub_rev (p j) (p i), smul_smul]
  congr 1; rw [div_eq_mul_inv, div_eq_mul_inv, pow_succ ‖p i - p j‖ 2, mul_inv, mul_assoc]
/-- Squared-norm fractional-power form
`pleiadesForce G m p i j = (G * m i * m j / (‖p i - p j‖ ^ 2) ^ (3 / 2)) • (p j - p i)`. -/
theorem pleiadesForce_eq_div_sq_rpow {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i j : Fin n) :
    pleiadesForce G m p i j =
      (G * m i * m j / (‖p i - p j‖ ^ 2) ^ ((3 : ℝ) / 2)) • (p j - p i) := by
  rw [pleiadesForce_eq_div_cube]
  have hpow : (‖p i - p j‖ ^ 2) ^ ((3 : ℝ) / 2) = ‖p i - p j‖ ^ 3 := by
    rw [← Real.rpow_natCast ‖p i - p j‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  rw [hpow]
/-- Action–reaction skew-symmetry `F_{ij} = -F_{ji}`. -/
theorem pleiadesForce_skew {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i j : Fin n) :
    pleiadesForce G m p i j = -pleiadesForce G m p j i := by
  rw [pleiadesForce_def, pleiadesForce_def, norm_sub_rev (p i) (p j),
    show p j - p i = -(p i - p j) by abel, unitDir_neg, smul_neg,
    show G * m i * m j = G * m j * m i by ring]
/-- Total internal gravitational force across all `n` bodies vanishes identically. -/
theorem sum_pleiadesForce_eq_zero {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, pleiadesForce G m p i j = 0 := by
  have herase : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, pleiadesForce G m p i j =
      ∑ j : Fin n, pleiadesForce G m p i j := fun i ↦ by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), pleiadesForce_self, sub_zero]
  simp_rw [herase]
  set S : EuclideanSpace ℝ (Fin 2) := ∑ i : Fin n, ∑ j : Fin n, pleiadesForce G m p i j
  have hneg : S = -S := by
    calc S = ∑ j : Fin n, ∑ i : Fin n, pleiadesForce G m p i j := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, -pleiadesForce G m p i j :=
            Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ pleiadesForce_skew G m p j i
      _ = -S := by simp [S, Finset.sum_neg_distrib]
  have htwo : (2 : ℝ) • S = 0 := by rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel S
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
/-- Along any twice-differentiable trajectory solving Newton's Pleiades equations
`m_i * p''_i = ∑_{j ≠ i} F_{ij}`, the derivative of total linear momentum vanishes. -/
theorem deriv_totalMomentum_pleiades_eq_zero {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    {p : ℝ → Fin n → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hp' : ∀ i : Fin n, DifferentiableAt ℝ (deriv (fun s ↦ p s i)) t)
    (hnewton : ∀ i : Fin n, m i • deriv (deriv (fun s ↦ p s i)) t =
      ∑ j ∈ Finset.univ.erase i, pleiadesForce G m (p t) i j) :
    deriv (fun s ↦ ∑ i : Fin n, m i • deriv (fun τ ↦ p τ i) s) t = 0 := by
  have hd := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (hp' i).hasDerivAt.const_smul (m i)
  rw [(hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)).deriv,
    Finset.sum_congr rfl fun i _ ↦ hnewton i, sum_pleiadesForce_eq_zero]
/-- Literal printed Pleiades force formula with denominator exponent `3 / 2` instead of `3`. -/
noncomputable def pleiadesForcePrinted {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i j : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  (G * m i * m j / ‖p i - p j‖ ^ ((3 : ℝ) / 2)) • (p j - p i)
theorem pleiadesForcePrinted_def {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i j : Fin n) :
    pleiadesForcePrinted G m p i j =
      (G * m i * m j / ‖p i - p j‖ ^ ((3 : ℝ) / 2)) • (p j - p i) := rfl
/-- Compiling erratum counterexample on `Fin 7`: for collision-free positions `p_k = (4k, 0)` with
`G = 1` and unit masses (`‖p_0 - p_1‖ = 4`, `4 ^ 3 = 64 ≠ 8 = 4 ^ (3 / 2)`),
`pleiadesForcePrinted` disagrees with `pleiadesForce`. -/
theorem pleiadesForcePrinted_ne_pleiadesForce_fin7 :
    let p : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun k ↦ EuclideanSpace.single 0 (4 * (k.1 : ℝ))
    (∀ i j : Fin 7, i ≠ j → p i ≠ p j) ∧ ‖p 0 - p 1‖ = 4 ∧
      pleiadesForcePrinted 1 (fun _ ↦ 1) p 0 1 ≠ pleiadesForce 1 (fun _ ↦ 1) p 0 1 := by
  intro p
  have hp_inj : ∀ i j : Fin 7, i ≠ j → p i ≠ p j := fun i j hij heq ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [p, PiLp.single_apply, ↓reduceIte] at h0
    exact hij (Fin.ext (Nat.cast_injective (by linarith : (i.1 : ℝ) = (j.1 : ℝ))))
  have hsub : p 1 - p 0 = EuclideanSpace.single 0 (4 : ℝ) := by ext k; fin_cases k <;> simp [p]
  have hnorm : ‖p 0 - p 1‖ = 4 := by rw [norm_sub_rev, hsub, PiLp.norm_single]; norm_num
  refine ⟨hp_inj, hnorm, fun heq ↦ ?_⟩
  rw [pleiadesForcePrinted_def, pleiadesForce_eq_div_cube, hnorm, hsub] at heq
  have h4_rpow : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h4_rpow] at heq
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul] at hcoord
  norm_num at hcoord

end Pleiades

/-! ### Section 5.2 (Problem C): 1D Finite-Difference Brusselator and Laplacian Erratum -/

section Brusselator

/-- Left grid neighbor `w_{i-1}` at interior node `i : Fin N` with Dirichlet boundary value `bc`. -/
def brusselatorLeft {N : ℕ} (bc : ℝ) (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  if h : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else bc
theorem brusselatorLeft_def {N : ℕ} (bc : ℝ) (w : Fin N → ℝ) (i : Fin N) :
    brusselatorLeft bc w i = if h : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else bc := rfl
/-- Right grid neighbor `w_{i+1}` at interior node `i : Fin N` with boundary value `bc`. -/
def brusselatorRight {N : ℕ} (bc : ℝ) (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  if h : i.1 + 1 < N then w ⟨i.1 + 1, h⟩ else bc
theorem brusselatorRight_def {N : ℕ} (bc : ℝ) (w : Fin N → ℝ) (i : Fin N) :
    brusselatorRight bc w i = if h : i.1 + 1 < N then w ⟨i.1 + 1, h⟩ else bc := rfl
@[simp, grind =] theorem brusselatorLeft_const {N : ℕ} (bc : ℝ) (i : Fin N) :
    brusselatorLeft bc (fun _ ↦ bc) i = bc := by rw [brusselatorLeft_def]; split_ifs <;> rfl
@[simp, grind =] theorem brusselatorRight_const {N : ℕ} (bc : ℝ) (i : Fin N) :
    brusselatorRight bc (fun _ ↦ bc) i = bc := by rw [brusselatorRight_def]; split_ifs <;> rfl
/-- Semi-discrete activator ODE right-hand side `u'_i` of the `2N`-state 1D Brusselator. -/
def brusselatorU {N : ℕ} (α : ℝ) (u v : Fin N → ℝ) (i : Fin N) : ℝ :=
  1 + (u i) ^ 2 * v i - 4 * u i +
    α * ((N : ℝ) + 1) ^ 2 * (brusselatorLeft 1 u i - 2 * u i + brusselatorRight 1 u i)
theorem brusselatorU_def {N : ℕ} (α : ℝ) (u v : Fin N → ℝ) (i : Fin N) :
    brusselatorU α u v i = 1 + (u i) ^ 2 * v i - 4 * u i +
      α * ((N : ℝ) + 1) ^ 2 * (brusselatorLeft 1 u i - 2 * u i + brusselatorRight 1 u i) := rfl
/-- Semi-discrete substrate ODE right-hand side `v'_i` of the `2N`-state 1D Brusselator. -/
def brusselatorV {N : ℕ} (α : ℝ) (u v : Fin N → ℝ) (i : Fin N) : ℝ :=
  3 * u i - (u i) ^ 2 * v i +
    α * ((N : ℝ) + 1) ^ 2 * (brusselatorLeft 3 v i - 2 * v i + brusselatorRight 3 v i)
theorem brusselatorV_def {N : ℕ} (α : ℝ) (u v : Fin N → ℝ) (i : Fin N) :
    brusselatorV α u v i = 3 * u i - (u i) ^ 2 * v i +
      α * ((N : ℝ) + 1) ^ 2 * (brusselatorLeft 3 v i - 2 * v i + brusselatorRight 3 v i) := rfl
/-- Standard sinusoidal activator initial profile `u_i(0) = 1 + sin(2π (i + 1) / (N + 1))`. -/
noncomputable def brusselatorInitU (N : ℕ) (i : Fin N) : ℝ :=
  1 + Real.sin (2 * Real.pi * ((i.1 : ℝ) + 1) / ((N : ℝ) + 1))
theorem brusselatorInitU_def (N : ℕ) (i : Fin N) :
    brusselatorInitU N i = 1 + Real.sin (2 * Real.pi * ((i.1 : ℝ) + 1) / ((N : ℝ) + 1)) := rfl
/-- Standard constant substrate initial profile `v_i(0) = 3`. -/
def brusselatorInitV (N : ℕ) (_i : Fin N) : ℝ := 3
@[simp, grind =] theorem brusselatorInitV_apply (N : ℕ) (i : Fin N) : brusselatorInitV N i = 3 :=
  rfl
/-- The semi-discrete Brusselator state space `(Fin N → ℝ) × (Fin N → ℝ)` has dimension `2 * N`. -/
theorem finrank_brusselator_stateSpace (N : ℕ) :
    Module.finrank ℝ ((Fin N → ℝ) × (Fin N → ℝ)) = 2 * N := by
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]; omega
/-- For every `N` and `α`, `(u_i = 1, v_i = 3)` is an exact equilibrium of the 1D Brusselator. -/
@[simp] theorem brusselator_steadyState_eq_zero (N : ℕ) (α : ℝ) :
    brusselatorU α (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (3 : ℝ)) = 0 ∧
      brusselatorV α (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (3 : ℝ)) = 0 := by
  constructor <;>
    (ext i; simp only [brusselatorU_def, brusselatorV_def, brusselatorLeft_const,
      brusselatorRight_const, Pi.zero_apply]; ring)
/-- Literal printed Brusselator activator equation replacing `-2 * u_i` by `-2 * (i + 1)`. -/
def brusselatorUPrinted {N : ℕ} (α : ℝ) (u v : Fin N → ℝ) (i : Fin N) : ℝ :=
  1 + (u i) ^ 2 * v i - 4 * u i +
    α * ((N : ℝ) + 1) ^ 2 * (brusselatorLeft 1 u i - 2 * ((i.1 : ℝ) + 1) + brusselatorRight 1 u i)
theorem brusselatorUPrinted_def {N : ℕ} (α : ℝ) (u v : Fin N → ℝ) (i : Fin N) :
    brusselatorUPrinted α u v i = 1 + (u i) ^ 2 * v i - 4 * u i +
      α * ((N : ℝ) + 1) ^ 2 *
        (brusselatorLeft 1 u i - 2 * ((i.1 : ℝ) + 1) + brusselatorRight 1 u i) := rfl
/-- Compiling erratum counterexample: for `N ≥ 2` and `α ≠ 0`, `brusselatorUPrinted` fails to
vanish at the homogeneous steady state `(u ≡ 1, v ≡ 3)` at `i = ⟨1, _⟩` (1-indexed node `2`). -/
theorem brusselatorUPrinted_steadyState_ne_zero {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : α ≠ 0) :
    brusselatorUPrinted α (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (3 : ℝ))
      ⟨1, by omega⟩ ≠ 0 := by
  rw [brusselatorUPrinted_def, brusselatorLeft_const, brusselatorRight_const]
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hval : (1 : ℝ) + 1 ^ 2 * 3 - 4 * 1 +
      α * ((N : ℝ) + 1) ^ 2 * (1 - 2 * ((1 : ℝ) + 1) + 1) = -2 * α * ((N : ℝ) + 1) ^ 2 := by ring
  change (1 : ℝ) + 1 ^ 2 * 3 - 4 * 1 +
    α * ((N : ℝ) + 1) ^ 2 * (1 - 2 * (((1 : ℕ) : ℝ) + 1) + 1) ≠ 0
  rw [Nat.cast_one, hval]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hα) (pow_ne_zero 2 hN1.ne')

end Brusselator

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity and non-tautology witnesses across all benchmark predicates and models. -/
theorem exists_benchmarks_witnesses :
    (∃ r θ : ℝ → ℝ, IsSpringPendSecondOrderSolOn 40 1 (981 / 100) 1 r θ (Set.Ioo 0 20)) ∧
    (∃ r θ : ℝ → ℝ, ¬ IsSpringPendSecondOrderSolOn 40 1 (981 / 100) 1 r θ (Set.Ioo 0 20)) ∧
    (∃ y : ℝ → Fin 4 → ℝ, IsSpringPendFirstOrderSolOn 40 1 (981 / 100) 1 y (Set.Ioo 0 20)) ∧
    (∃ y : ℝ → Fin 4 → ℝ, ¬ IsSpringPendFirstOrderSolOn 40 1 (981 / 100) 1 y (Set.Ioo 0 20)) ∧
    (∃ x : ℝ → Fin 23 → ℝ,
      IsJetDAESolutionOn springPendCodeListDAE x (Set.Ioo 0 20) ∧ IsSpringPendCodeListBIV x 1) ∧
    (∃ x : ℝ → Fin 23 → ℝ, ¬ IsSpringPendCodeListBIV x 1) ∧
    (1 ≤ odetsOrder (10 ^ (-8 : ℤ) : ℝ) (10 ^ (-8 : ℤ) : ℝ)) ∧
    (0 < barrioStepsize (13614 / 10000 + (3725 / 10000) * 20) (-50 : ℂ)) ∧
    (significantCorrectDigits ((10 : ℝ) ^ (-10 : ℝ)) = 10) ∧
    (brusselatorUPrinted (1 / 50) (fun _ : Fin 20 ↦ (1 : ℝ)) (fun _ : Fin 20 ↦ (3 : ℝ))
      ⟨1, by omega⟩ ≠ 0) := by
  obtain ⟨r_eq, ⟨hreq_zero, hr_mem⟩, -⟩ := existsUnique_springPend_downward_equilibrium
    (by norm_num : (0 : ℝ) < 40) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 981 / 100) 1
  have hr_pos : 0 < r_eq := lt_trans zero_lt_one hr_mem.1
  let y_pos : ℝ → Fin 4 → ℝ := fun _ ↦ ![r_eq, 0, 0, 0]
  have hy_pos : IsSpringPendFirstOrderSolOn 40 1 (981 / 100) 1 y_pos (Set.Ioo 0 20) :=
    isSpringPendFirstOrderSolOn_iff.mpr fun t _ i ↦ by
      rw [show springPendFirstOrder 40 1 (981 / 100) 1 (y_pos t) i = 0 from congr_fun hreq_zero i]
      exact hasDerivAt_const t (y_pos t i)
  have hsec_pos := hy_pos.to_secondOrder isOpen_Ioo one_ne_zero fun _ _ ↦ hr_pos.ne'
  let r₀ := hookeRestLength 40 1 (981 / 100) 1
  let y_neg : ℝ → Fin 4 → ℝ := fun _ ↦ ![r₀, 0, 0, 0]
  have hne_hooke : springPendFirstOrder 40 1 (981 / 100) 1 ![r₀, 0, 0, 0] 1 ≠ 0 :=
    springPendFirstOrder_hookeRestLength_ne_zero (by norm_num) (by norm_num) (by norm_num) 1
  have hy_neg : ¬ IsSpringPendFirstOrderSolOn 40 1 (981 / 100) 1 y_neg (Set.Ioo 0 20) := fun h ↦ by
    have h1 := ((isSpringPendFirstOrderSolOn_iff.mp h) 1 ⟨by norm_num, by norm_num⟩ 1).deriv
    simp only [y_neg, deriv_const'] at h1; exact hne_hooke h1.symm
  have hsec_neg : ¬ IsSpringPendSecondOrderSolOn 40 1 (981 / 100) 1
      (fun _ ↦ r₀) (fun _ ↦ 0) (Set.Ioo 0 20) := fun h ↦ by
    have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; rw [hookeRestLength_def]; norm_num
    have hfo := (isSpringPendSecondOrderSolOn_iff_firstOrder (U := Set.Ioo 0 20) one_ne_zero
      (fun _ _ ↦ hr₀_pos.ne') (fun _ _ ↦ differentiableAt_const r₀)
      (fun _ _ ↦ by simp) (fun _ _ ↦ differentiableAt_const 0) (fun _ _ ↦ by simp)).mp h
    exact hy_neg (by simpa [y_neg] using hfo)
  obtain ⟨-, hdae_pos, hbiv_pos, -⟩ :=
    isJetDAESolutionOn_springPendCodeListLift (t₀ := 1) ⟨by norm_num, by norm_num⟩ hy_pos
      fun _ _ ↦ hr_pos.ne'
  have hbiv_neg : ¬ IsSpringPendCodeListBIV (fun _ _ ↦ 0) 1 := by
    rw [isSpringPendCodeListBIV_iff]; rintro ⟨h, -⟩; simp at h
  exact ⟨⟨_, _, hsec_pos⟩, ⟨_, _, hsec_neg⟩, ⟨y_pos, hy_pos⟩, ⟨y_neg, hy_neg⟩,
    ⟨springPendCodeListLift y_pos, hdae_pos, hbiv_pos⟩, ⟨fun _ _ ↦ 0, hbiv_neg⟩,
    one_le_odetsOrder (by norm_num) (by norm_num),
    barrioStepsize_pos (by norm_num) (by norm_num),
    significantCorrectDigits_rpow_neg_ten 10,
    brusselatorUPrinted_steadyState_ne_zero (by omega) (by norm_num)⟩

end Witnesses

end Papers.arxiv_2503_21078
