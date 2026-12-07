module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Wetterwald, Ofer Shayevitz, Michèle
   Wigger, "Estimation with Quantized Parameter Side-Information", arXiv:2610.11960 (v1),
   https://arxiv.org/abs/2610.11960, DOI: https://doi.org/10.1109/ISIT62367.2026.11653704.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_11960.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Cyclically Uniform Quantization Scheme, Recovery, and Hoeffding Bounds

This module formalizes the cyclically uniform helper quantization scheme, the minimum-`ℓ₁`-distance
midpoint estimator, the correct-interval recovery criterion over any bounded parameter interval `J`,
and the finite-sum Hoeffding concentration bounds on canonical `PMF` carriers from
Mathis Wetterwald, Ofer Shayevitz, and Michèle Wigger,
"Estimation with Quantized Parameter Side-Information" (`arXiv:2610.11960v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.11960».schemeLength`, `Papers.«arxiv-2610.11960».numIntervals`,
  `Papers.«arxiv-2610.11960».gridOrigin`, `Papers.«arxiv-2610.11960».intervalMidpoint`,
  `Papers.«arxiv-2610.11960».intervalIndex`: subinterval length `L`, count `N = ⌈(b - a) / L⌉₊`,
  centered grid origin, subinterval midpoints `θ_j^mid ∈ (a, b)`, and containing interval index.
* `Papers.«arxiv-2610.11960».cyclicHelper`, `Papers.«arxiv-2610.11960».candidateIndices`,
  `Papers.«arxiv-2610.11960».minDistIndex`, `Papers.«arxiv-2610.11960».minDistEstimator`:
  modulo-`k` cyclic helper `M = j mod k` and minimum-`ℓ₁`-distance midpoint estimator
  `θ̂ = θ_{j*}^mid`.
* `Papers.«arxiv-2610.11960».pmfL1Dist_intervalIndex_lt_of_candidate`,
  `Papers.«arxiv-2610.11960».minDistIndex_eq_intervalIndex`,
  `Papers.«arxiv-2610.11960».abs_minDistEstimator_sub_le`: correct-interval recovery and `L / 2`
  estimation accuracy over any bounded interval `J` with `(a, b) ⊆ J ⊆ [a, b]`.
* `Papers.«arxiv-2610.11960».sum_pmfPi_empiricalType_sub_ge_le`,
  `Papers.«arxiv-2610.11960».sum_pmfPi_sub_empiricalType_ge_le`,
  `Papers.«arxiv-2610.11960».sum_pmfPi_abs_empiricalType_sub_ge_le`,
  `Papers.«arxiv-2610.11960».sum_pmfPi_abs_empiricalType_sub_gt_le`,
  `Papers.«arxiv-2610.11960».sum_pmfPi_pmfL1Dist_ge_le`,
  `Papers.«arxiv-2610.11960».sum_pmfPi_pmfL1Dist_gt_le`: finite-sum Hoeffding concentration bounds
  for single-coordinate and `ℓ₁` deviations of `InformationTheory.empiricalType` under `PMF.pi`.

## Source correspondence

* Section III-A, Eqs. (11)–(15) (`final_version.tex:219-252`): subinterval length `L`, partition
  into `N = ⌈|J| / L⌉` subintervals with midpoints `θ_j^mid`, cyclic helper `M = j mod k`, and
  minimum-`ℓ₁`-distance estimator `θ̂ = θ_{j*}^mid`.
* Section III-B, Eqs. (16)–(24) (`final_version.tex:264-290`): correct-interval recovery condition
  and Hoeffding concentration inequalities for the empirical type `π_{X^n}`.
-/

public section

namespace Papers.arxiv_2610_11960

open InformationTheory PaperLib.InformationTheory

/-! ### Section III-A: Subinterval Partition, Cyclic Helper, and Minimum-Distance Estimator -/

/-- The subinterval length
`L = √(ln(n k²) / n) * m / ((k - 1/2)(F / 2) - D / 4)` used in the general cyclically uniform
quantization scheme. -/
noncomputable def schemeLength (m n k : ℕ) (D F : ℝ) : ℝ :=
  Real.sqrt (Real.log ((n : ℝ) * (k : ℝ) ^ 2) / (n : ℝ)) *
    ((m : ℝ) / (((k : ℝ) - 1 / 2) * (F / 2) - D / 4))

theorem schemeLength_def (m n k : ℕ) (D F : ℝ) :
    schemeLength m n k D F =
      Real.sqrt (Real.log ((n : ℝ) * (k : ℝ) ^ 2) / (n : ℝ)) *
        ((m : ℝ) / (((k : ℝ) - 1 / 2) * (F / 2) - D / 4)) := by
  rfl

private theorem denom_pos_of_lt_k {k : ℕ} {D F : ℝ} (hF : 0 < F)
    (hk : (D + F) / (2 * F) < (k : ℝ)) :
    0 < ((k : ℝ) - 1 / 2) * (F / 2) - D / 4 := by
  linarith [(div_lt_iff₀ (by positivity : 0 < 2 * F)).mp hk]

/-- For `m, n ≥ 1`, `k ≥ 2`, `F > 0`, and `k > (D + F) / (2 F)`, the general scheme subinterval
length `schemeLength m n k D F` is strictly positive. -/
theorem schemeLength_pos {m n k : ℕ} {D F : ℝ} (hm : 0 < m) (hn : 0 < n) (hk_ge : 2 ≤ k)
    (hF : 0 < F) (hk : (D + F) / (2 * F) < (k : ℝ)) :
    0 < schemeLength m n k D F := by
  rw [schemeLength_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_ge' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hlog_pos : 0 < Real.log ((n : ℝ) * (k : ℝ) ^ 2) := Real.log_pos (by nlinarith)
  have hden_pos := denom_pos_of_lt_k hF hk
  positivity

/-- Algebraic identity for `(schemeLength m n k D F)² / 4`:
`L² / 4 = m² ln(n k²) / (n ((k - 1/2) F - D / 2)²)`. -/
theorem schemeLength_sq_div_four {m n k : ℕ} (hn : 0 < n) (hk_ge : 1 ≤ k) (D F : ℝ) :
    (schemeLength m n k D F) ^ 2 / 4 =
      (m : ℝ) ^ 2 * Real.log ((n : ℝ) * (k : ℝ) ^ 2) /
        ((n : ℝ) * (((k : ℝ) - 1 / 2) * F - D / 2) ^ 2) := by
  rw [schemeLength_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_ge' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hdiv_nonneg : 0 ≤ Real.log ((n : ℝ) * (k : ℝ) ^ 2) / (n : ℝ) :=
    div_nonneg (Real.log_nonneg (by nlinarith)) (le_of_lt hn_pos)
  rw [(by ring : ((k : ℝ) - 1 / 2) * (F / 2) - D / 4 = (((k : ℝ) - 1 / 2) * F - D / 2) / 2),
    div_div_eq_mul_div, mul_pow, Real.sq_sqrt hdiv_nonneg, div_pow, div_mul_div_comm]
  ring

/-- The number of subintervals `N = ⌈(b - a) / L⌉₊` in the partition of an interval with endpoints
`a` and `b` into subintervals of length `L`. -/
noncomputable def numIntervals (a b L : ℝ) : ℕ := ⌈(b - a) / L⌉₊

theorem numIntervals_def (a b L : ℝ) : numIntervals a b L = ⌈(b - a) / L⌉₊ := by rfl

/-- For `a < b` and `0 < L`, the number of subintervals `numIntervals a b L` is strictly
positive. -/
theorem numIntervals_pos {a b L : ℝ} (hab : a < b) (hL : 0 < L) : 0 < numIntervals a b L := by
  rw [numIntervals_def]
  exact Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hab) hL)

/-- The centered grid origin `(a + b - N L) / 2` placing the `N = numIntervals a b L` subintervals
of length `L` symmetrically across `[a, b]` so that every subinterval midpoint lies strictly inside
`(a, b)`. -/
noncomputable def gridOrigin (a b L : ℝ) : ℝ := (a + b - (numIntervals a b L : ℝ) * L) / 2

theorem gridOrigin_def (a b L : ℝ) :
    gridOrigin a b L = (a + b - (numIntervals a b L : ℝ) * L) / 2 := by
  rfl

/-- The midpoint `θ_j^mid = gridOrigin a b L + (j + 1/2) L` of the `j`-th subinterval
(`0 ≤ j < N`). -/
noncomputable def intervalMidpoint (a b L : ℝ) (j : ℕ) : ℝ :=
  gridOrigin a b L + ((j : ℝ) + 1 / 2) * L

theorem intervalMidpoint_def (a b L : ℝ) (j : ℕ) :
    intervalMidpoint a b L j = gridOrigin a b L + ((j : ℝ) + 1 / 2) * L := by
  rfl

/-- Distance between two subinterval midpoints equals the index gap times `L`. -/
theorem abs_intervalMidpoint_sub_intervalMidpoint {a b L : ℝ} (hL : 0 < L) (j₁ j₂ : ℕ) :
    |intervalMidpoint a b L j₁ - intervalMidpoint a b L j₂| = |(j₁ : ℝ) - (j₂ : ℝ)| * L := by
  rw [intervalMidpoint_def, intervalMidpoint_def]
  have hsub : (gridOrigin a b L + ((j₁ : ℝ) + 1 / 2) * L) -
      (gridOrigin a b L + ((j₂ : ℝ) + 1 / 2) * L) = ((j₁ : ℝ) - (j₂ : ℝ)) * L := by ring
  rw [hsub, abs_mul, abs_of_pos hL]

private theorem sub_le_numIntervals_mul {a b L : ℝ} (hL : 0 < L) :
    b - a ≤ (numIntervals a b L : ℝ) * L := by
  rw [numIntervals_def]
  exact (div_le_iff₀ hL).mp (Nat.le_ceil ((b - a) / L))

private theorem numIntervals_mul_lt_sub_add {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L) :
    (numIntervals a b L : ℝ) * L < b - a + L := by
  rw [numIntervals_def]
  have hba : 0 ≤ (b - a) / L := div_nonneg (sub_nonneg.mpr hab) (le_of_lt hL)
  have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hba) hL
  rwa [add_mul, div_mul_cancel₀ (b - a) (ne_of_gt hL), one_mul] at hmul

private theorem gridOrigin_le_left {a b L : ℝ} (hL : 0 < L) : gridOrigin a b L ≤ a := by
  rw [gridOrigin_def]; linarith [sub_le_numIntervals_mul (a := a) (b := b) hL]

private theorem left_sub_half_lt_gridOrigin {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L) :
    a - L / 2 < gridOrigin a b L := by
  rw [gridOrigin_def]; linarith [numIntervals_mul_lt_sub_add hab hL]

private theorem right_le_gridOrigin_add_numIntervals_mul {a b L : ℝ} (hL : 0 < L) :
    b ≤ gridOrigin a b L + (numIntervals a b L : ℝ) * L := by
  rw [gridOrigin_def]; linarith [sub_le_numIntervals_mul (a := a) (b := b) hL]

private theorem gridOrigin_add_numIntervals_mul_lt_right_add_half {a b L : ℝ} (hab : a ≤ b)
    (hL : 0 < L) : gridOrigin a b L + (numIntervals a b L : ℝ) * L < b + L / 2 := by
  rw [gridOrigin_def]; linarith [numIntervals_mul_lt_sub_add hab hL]

/-- Every subinterval midpoint `intervalMidpoint a b L j` for `j < numIntervals a b L` lies
strictly inside the open interval `(a, b)`. -/
theorem intervalMidpoint_mem_Ioo {a b L : ℝ} (hab : a < b) (hL : 0 < L) {j : ℕ}
    (hj : j < numIntervals a b L) : intervalMidpoint a b L j ∈ Set.Ioo a b := by
  rw [intervalMidpoint_def]
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj1_le : (j : ℝ) + 1 ≤ (numIntervals a b L : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
  have hlow := left_sub_half_lt_gridOrigin (le_of_lt hab) hL
  have hhigh := gridOrigin_add_numIntervals_mul_lt_right_add_half (le_of_lt hab) hL
  exact ⟨by nlinarith, by nlinarith⟩

/-- Every subinterval midpoint `intervalMidpoint a b L j` for `j < numIntervals a b L` lies inside
the closed interval `[a, b]`. -/
theorem intervalMidpoint_mem_Icc {a b L : ℝ} (hab : a < b) (hL : 0 < L) {j : ℕ}
    (hj : j < numIntervals a b L) : intervalMidpoint a b L j ∈ Set.Icc a b :=
  Set.Ioo_subset_Icc_self (intervalMidpoint_mem_Ioo hab hL hj)

/-- The index `j ∈ {0, ..., N - 1}` of the subinterval containing `θ ∈ [a, b]`. -/
noncomputable def intervalIndex (a b L θ : ℝ) : ℕ :=
  min ⌊(θ - gridOrigin a b L) / L⌋₊ (numIntervals a b L - 1)

theorem intervalIndex_def (a b L θ : ℝ) :
    intervalIndex a b L θ = min ⌊(θ - gridOrigin a b L) / L⌋₊ (numIntervals a b L - 1) := by
  rfl

/-- For any `θ : ℝ` with `a < b` and `0 < L`, `intervalIndex a b L θ < numIntervals a b L`. -/
theorem intervalIndex_lt {a b L : ℝ} (hab : a < b) (hL : 0 < L) (θ : ℝ) :
    intervalIndex a b L θ < numIntervals a b L := by
  rw [intervalIndex_def]
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (numIntervals_pos hab hL) Nat.one_pos)

/-- For every `θ ∈ [a, b]`, the midpoint of the subinterval `intervalIndex a b L θ` approximates
`θ` within `L / 2`. -/
theorem abs_intervalMidpoint_sub_le {a b L : ℝ} (hab : a < b) (hL : 0 < L) {θ : ℝ}
    (hθ : θ ∈ Set.Icc a b) :
    |intervalMidpoint a b L (intervalIndex a b L θ) - θ| ≤ L / 2 := by
  have hN_pos : 0 < numIntervals a b L := numIntervals_pos hab hL
  have hg_le : gridOrigin a b L ≤ θ := (gridOrigin_le_left hL).trans hθ.1
  have hθ_le : θ ≤ gridOrigin a b L + (numIntervals a b L : ℝ) * L :=
    hθ.2.trans (right_le_gridOrigin_add_numIntervals_mul hL)
  set t : ℝ := (θ - gridOrigin a b L) / L
  have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hg_le) (le_of_lt hL)
  have ht_le_N : t ≤ (numIntervals a b L : ℝ) := by
    dsimp [t]; rw [div_le_iff₀ hL]; linarith
  set j₀ : ℕ := intervalIndex a b L θ
  have hj₀_le_t : (j₀ : ℝ) ≤ t := by
    dsimp [j₀]; rw [intervalIndex_def]
    exact (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le ht_nonneg)
  have ht_le_j₀_add_one : t ≤ (j₀ : ℝ) + 1 := by
    dsimp [j₀, t]; rw [intervalIndex_def]
    by_cases hcase : ⌊(θ - gridOrigin a b L) / L⌋₊ ≤ numIntervals a b L - 1
    · rw [Nat.min_eq_left hcase]
      exact le_of_lt (Nat.lt_floor_add_one _)
    · push Not at hcase
      have hcast : ((numIntervals a b L - 1 : ℕ) : ℝ) + 1 = (numIntervals a b L : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hN_pos
      rw [Nat.min_eq_right (le_of_lt hcase), hcast]
      exact ht_le_N
  have hdiff : intervalMidpoint a b L j₀ - θ = ((j₀ : ℝ) + 1 / 2 - t) * L := by
    rw [intervalMidpoint_def]
    have hθ_eq : θ = gridOrigin a b L + t * L := by
      dsimp [t]; rw [div_mul_cancel₀ _ (ne_of_gt hL)]; ring
    rw [hθ_eq]; ring
  rw [hdiff, abs_mul, abs_of_pos hL]
  have habs : |(j₀ : ℝ) + 1 / 2 - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

private theorem nat_mul_le_abs_sub_of_mod_eq {j j₀ k : ℕ} (hne : j ≠ j₀)
    (hmod : j % k = j₀ % k) :
    (k : ℝ) ≤ |(j : ℝ) - (j₀ : ℝ)| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k ≤ j₀ - j :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod)
    rw [abs_sub_comm, ← Nat.cast_sub (le_of_lt hlt), abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hle
  · have hle : k ≤ j - j₀ :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) ((Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hmod.symm)
    rw [← Nat.cast_sub (le_of_lt hgt), abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hle

/-- Any subinterval index `j ≠ intervalIndex a b L θ` in the same modulo-`k` congruence class has
midpoint at distance at least `(k - 1/2) L` from `θ`. -/
theorem abs_sub_intervalMidpoint_ge_of_mod_eq {a b L : ℝ} {k : ℕ} (hab : a < b) (hL : 0 < L)
    {θ : ℝ} (hθ : θ ∈ Set.Icc a b) {j : ℕ}
    (hne : j ≠ intervalIndex a b L θ) (hmod : j % k = (intervalIndex a b L θ) % k) :
    ((k : ℝ) - 1 / 2) * L ≤ |θ - intervalMidpoint a b L j| := by
  set j₀ := intervalIndex a b L θ
  have hsep : (k : ℝ) ≤ |(j : ℝ) - (j₀ : ℝ)| := nat_mul_le_abs_sub_of_mod_eq hne hmod
  have hmid_diff := abs_intervalMidpoint_sub_intervalMidpoint (a := a) (b := b) hL j j₀
  have hnear : |intervalMidpoint a b L j₀ - θ| ≤ L / 2 := abs_intervalMidpoint_sub_le hab hL hθ
  have htri : |intervalMidpoint a b L j - intervalMidpoint a b L j₀| ≤
      |θ - intervalMidpoint a b L j| + |intervalMidpoint a b L j₀ - θ| := by
    have h1 := abs_sub_le (intervalMidpoint a b L j) θ (intervalMidpoint a b L j₀)
    rwa [abs_sub_comm (intervalMidpoint a b L j) θ,
      abs_sub_comm θ (intervalMidpoint a b L j₀)] at h1
  have hmul := mul_le_mul_of_nonneg_right hsep (le_of_lt hL)
  linarith

/-- The cyclic helper quantizer `M = (intervalIndex a b L θ) mod k ∈ Fin k`. -/
noncomputable def cyclicHelper (a b L : ℝ) (k : ℕ) (hk : 0 < k) (θ : ℝ) : Fin k :=
  ⟨(intervalIndex a b L θ) % k, Nat.mod_lt _ hk⟩

theorem cyclicHelper_def (a b L : ℝ) (k : ℕ) (hk : 0 < k) (θ : ℝ) :
    cyclicHelper a b L k hk θ = ⟨(intervalIndex a b L θ) % k, Nat.mod_lt _ hk⟩ := by
  rfl

@[simp]
theorem cyclicHelper_val (a b L : ℝ) (k : ℕ) (hk : 0 < k) (θ : ℝ) :
    (cyclicHelper a b L k hk θ).val = (intervalIndex a b L θ) % k := by
  rfl

/-- The set of candidate subinterval indices `j ∈ {0, ..., N - 1}` consistent with helper message
`M ∈ Fin k`, i.e., satisfying `j mod k = M`. -/
def candidateIndices (N k : ℕ) (M : Fin k) : Finset ℕ :=
  (Finset.range N).filter (fun j ↦ j % k = M.val)

theorem candidateIndices_def (N k : ℕ) (M : Fin k) :
    candidateIndices N k M = (Finset.range N).filter (fun j ↦ j % k = M.val) := by
  rfl

@[simp, grind =]
theorem mem_candidateIndices_iff (N k : ℕ) (M : Fin k) (j : ℕ) :
    j ∈ candidateIndices N k M ↔ j < N ∧ j % k = M.val := by
  rw [candidateIndices_def]; simp

/-- The true subinterval index `intervalIndex a b L θ` belongs to
`candidateIndices (numIntervals a b L) k (cyclicHelper a b L k hk θ)`. -/
theorem intervalIndex_mem_candidateIndices {a b L : ℝ} {k : ℕ} (hab : a < b) (hL : 0 < L)
    (hk : 0 < k) (θ : ℝ) :
    intervalIndex a b L θ ∈
      candidateIndices (numIntervals a b L) k (cyclicHelper a b L k hk θ) := by
  rw [mem_candidateIndices_iff]; exact ⟨intervalIndex_lt hab hL θ, rfl⟩

/-- The subinterval index `j* ∈ candidateIndices (numIntervals a b L) k M` minimizing the `ℓ₁`
distance `pmfL1Dist (empiricalType x) (P (intervalMidpoint a b L j))` (defaulting to `M.val` if
`candidateIndices` is empty). -/
noncomputable def minDistIndex {m n : ℕ} [NeZero n] (a b L : ℝ) (P : ℝ → PMF (Fin m)) (k : ℕ)
    (M : Fin k) (x : Fin n → Fin m) : ℕ :=
  let S := candidateIndices (numIntervals a b L) k M
  if hS : S.Nonempty then
    (S.exists_min_image
      (fun j ↦ pmfL1Dist (empiricalType x) (P (intervalMidpoint a b L j))) hS).choose
  else M.val

/-- When `candidateIndices (numIntervals a b L) k M` is nonempty, `minDistIndex` belongs to
`candidateIndices (numIntervals a b L) k M`. -/
theorem minDistIndex_mem_candidateIndices {m n : ℕ} [NeZero n] {a b L : ℝ} (P : ℝ → PMF (Fin m))
    {k : ℕ} {M : Fin k} (hS : (candidateIndices (numIntervals a b L) k M).Nonempty)
    (x : Fin n → Fin m) :
    minDistIndex a b L P k M x ∈ candidateIndices (numIntervals a b L) k M := by
  dsimp [minDistIndex]
  split_ifs
  exact (Classical.choose_spec
    ((candidateIndices (numIntervals a b L) k M).exists_min_image
      (fun j ↦ pmfL1Dist (empiricalType x) (P (intervalMidpoint a b L j))) hS)).1

/-- For any candidate `j ∈ candidateIndices (numIntervals a b L) k M`, `minDistIndex` achieves no
larger `ℓ₁` distance from the empirical type `empiricalType x` than `j`. -/
theorem pmfL1Dist_minDistIndex_le {m n : ℕ} [NeZero n] {a b L : ℝ} (P : ℝ → PMF (Fin m)) {k : ℕ}
    {M : Fin k} {j : ℕ} (hj : j ∈ candidateIndices (numIntervals a b L) k M)
    (x : Fin n → Fin m) :
    pmfL1Dist (empiricalType x) (P (intervalMidpoint a b L (minDistIndex a b L P k M x))) ≤
      pmfL1Dist (empiricalType x) (P (intervalMidpoint a b L j)) := by
  have hS : (candidateIndices (numIntervals a b L) k M).Nonempty := ⟨j, hj⟩
  dsimp [minDistIndex]
  split_ifs
  exact (Classical.choose_spec
    ((candidateIndices (numIntervals a b L) k M).exists_min_image
      (fun j' ↦ pmfL1Dist (empiricalType x) (P (intervalMidpoint a b L j'))) hS)).2 j hj

/-- The minimum-`ℓ₁`-distance midpoint estimator `θ̂ = θ_{j*}^mid`. -/
noncomputable def minDistEstimator {m n : ℕ} [NeZero n] (a b L : ℝ) (P : ℝ → PMF (Fin m)) (k : ℕ)
    (M : Fin k) (x : Fin n → Fin m) : ℝ :=
  intervalMidpoint a b L (minDistIndex a b L P k M x)

theorem minDistEstimator_def {m n : ℕ} [NeZero n] (a b L : ℝ) (P : ℝ → PMF (Fin m)) (k : ℕ)
    (M : Fin k) (x : Fin n → Fin m) :
    minDistEstimator a b L P k M x = intervalMidpoint a b L (minDistIndex a b L P k M x) := by
  rfl

/-- For message `M = cyclicHelper a b L k hk θ`, the estimate
`minDistEstimator a b L P k M x` always lies strictly inside `(a, b)`. -/
theorem minDistEstimator_mem_Ioo {m n : ℕ} [NeZero n] {a b L : ℝ} (hab : a < b) (hL : 0 < L)
    (P : ℝ → PMF (Fin m)) {k : ℕ} (hk : 0 < k) (θ : ℝ) (x : Fin n → Fin m) :
    minDistEstimator a b L P k (cyclicHelper a b L k hk θ) x ∈ Set.Ioo a b := by
  rw [minDistEstimator_def]
  have hS : (candidateIndices (numIntervals a b L) k (cyclicHelper a b L k hk θ)).Nonempty :=
    ⟨intervalIndex a b L θ, intervalIndex_mem_candidateIndices hab hL hk θ⟩
  have hmem := minDistIndex_mem_candidateIndices P hS x
  rw [mem_candidateIndices_iff] at hmem
  exact intervalMidpoint_mem_Ioo hab hL hmem.1

/-- For message `M = cyclicHelper a b L k hk θ`, the estimate
`minDistEstimator a b L P k M x` always lies in `[a, b]`. -/
theorem minDistEstimator_mem_Icc {m n : ℕ} [NeZero n] {a b L : ℝ} (hab : a < b) (hL : 0 < L)
    (P : ℝ → PMF (Fin m)) {k : ℕ} (hk : 0 < k) (θ : ℝ) (x : Fin n → Fin m) :
    minDistEstimator a b L P k (cyclicHelper a b L k hk θ) x ∈ Set.Icc a b :=
  Set.Ioo_subset_Icc_self (minDistEstimator_mem_Ioo hab hL P hk θ x)

/-- For any `θ ∈ [a, b]`, the minimum-distance estimator differs from `θ` by at most `b - a`. -/
theorem abs_sub_minDistEstimator_le_sub {m n : ℕ} [NeZero n] {a b L : ℝ} (hab : a < b)
    (hL : 0 < L) (P : ℝ → PMF (Fin m)) {k : ℕ} (hk : 0 < k) {θ : ℝ} (hθ : θ ∈ Set.Icc a b)
    (x : Fin n → Fin m) :
    |θ - minDistEstimator a b L P k (cyclicHelper a b L k hk θ) x| ≤ b - a := by
  have hmem := minDistEstimator_mem_Icc hab hL P hk θ x
  exact abs_le.mpr ⟨by linarith [hθ.1, hmem.2], by linarith [hθ.2, hmem.1]⟩

/-! ### Section III-B: Correct-Interval Recovery and Finite-Sum Hoeffding Concentration -/

/-- If `θ ∈ J` for a bounded interval `J` (`(a, b) ⊆ J ⊆ [a, b]`) and the empirical type satisfies
`‖π_{x^n} - P_θ‖₁ < L ((k - 1/2) / 2) F - L D / 4`, where `L / 2 ≤ δ₁` and
`L F (k - 1/2) ≤ ε₂`, then the true subinterval `j₀ = intervalIndex a b L θ` achieves strictly
smaller `ℓ₁` distance `‖π_{x^n} - P_{θ_j^mid}‖₁` than every other candidate index `j ≠ j₀`
consistent with the cyclic helper message. -/
theorem pmfL1Dist_intervalIndex_lt_of_candidate {m n : ℕ} [NeZero n] {J : Set ℝ}
    {a b L D F δ₁ ε₂ : ℝ} (hJ_oo : Set.Ioo a b ⊆ J) (hJ_cc : J ⊆ Set.Icc a b)
    (hab : a < b) (hL : 0 < L) {P : ℝ → PMF (Fin m)} {k : ℕ} (hk : 0 < k)
    {θ : ℝ} (hθ : θ ∈ J)
    (hD : ∀ θ' ∈ J, |θ - θ'| ≤ δ₁ → pmfL1Dist (P θ) (P θ') ≤ D * |θ - θ'|)
    (hF : ∀ θ' ∈ J, pmfL1Dist (P θ) (P θ') < ε₂ → F * |θ - θ'| ≤ pmfL1Dist (P θ) (P θ'))
    (hD_pos : 0 ≤ D) (hF_pos : 0 ≤ F) (hL_δ₁ : L / 2 ≤ δ₁)
    (hL_ε₂ : L * F * ((k : ℝ) - 1 / 2) ≤ ε₂)
    {x : Fin n → Fin m}
    (hemp : pmfL1Dist (empiricalType x) (P θ) < L * (((k : ℝ) - 1 / 2) / 2) * F - L * D / 4)
    {j : ℕ} (hj : j ∈ candidateIndices (numIntervals a b L) k (cyclicHelper a b L k hk θ))
    (hne : j ≠ intervalIndex a b L θ) :
    pmfL1Dist (empiricalType x) (P (intervalMidpoint a b L (intervalIndex a b L θ))) <
      pmfL1Dist (empiricalType x) (P (intervalMidpoint a b L j)) := by
  have hθ_cc : θ ∈ Set.Icc a b := hJ_cc hθ
  set j₀ := intervalIndex a b L θ
  have hj₀_mem : intervalMidpoint a b L j₀ ∈ J :=
    hJ_oo (intervalMidpoint_mem_Ioo hab hL (intervalIndex_lt hab hL θ))
  have hj₀_dist : |θ - intervalMidpoint a b L j₀| ≤ L / 2 := by
    rw [abs_sub_comm]; exact abs_intervalMidpoint_sub_le hab hL hθ_cc
  have hP_j₀ : pmfL1Dist (P θ) (P (intervalMidpoint a b L j₀)) ≤ L * D / 2 := by
    calc
      pmfL1Dist (P θ) (P (intervalMidpoint a b L j₀))
          ≤ D * |θ - intervalMidpoint a b L j₀| := hD _ hj₀_mem (hj₀_dist.trans hL_δ₁)
      _ ≤ D * (L / 2) := mul_le_mul_of_nonneg_left hj₀_dist hD_pos
      _ = L * D / 2 := by ring
  have htri_j₀ := pmfL1Dist_triangle (empiricalType x) (P θ) (P (intervalMidpoint a b L j₀))
  rw [mem_candidateIndices_iff] at hj
  have hj_mem : intervalMidpoint a b L j ∈ J := hJ_oo (intervalMidpoint_mem_Ioo hab hL hj.1)
  have hj_sep := abs_sub_intervalMidpoint_ge_of_mod_eq hab hL hθ_cc hne hj.2
  have hP_j : L * F * ((k : ℝ) - 1 / 2) ≤ pmfL1Dist (P θ) (P (intervalMidpoint a b L j)) := by
    by_cases hlt : pmfL1Dist (P θ) (P (intervalMidpoint a b L j)) < ε₂
    · calc
        L * F * ((k : ℝ) - 1 / 2) = F * (((k : ℝ) - 1 / 2) * L) := by ring
        _ ≤ F * |θ - intervalMidpoint a b L j| := mul_le_mul_of_nonneg_left hj_sep hF_pos
        _ ≤ pmfL1Dist (P θ) (P (intervalMidpoint a b L j)) := hF _ hj_mem hlt
    · push Not at hlt; exact hL_ε₂.trans hlt
  have htri_j : pmfL1Dist (P θ) (P (intervalMidpoint a b L j)) ≤
      pmfL1Dist (empiricalType x) (P θ) +
        pmfL1Dist (empiricalType x) (P (intervalMidpoint a b L j)) := by
    rw [pmfL1Dist_comm (empiricalType x) (P θ)]
    exact pmfL1Dist_triangle (P θ) (empiricalType x) (P (intervalMidpoint a b L j))
  linarith

/-- Under the hypotheses of `pmfL1Dist_intervalIndex_lt_of_candidate`, the minimum-distance index
`minDistIndex` equals the true subinterval index `intervalIndex a b L θ`. -/
theorem minDistIndex_eq_intervalIndex {m n : ℕ} [NeZero n] {J : Set ℝ}
    {a b L D F δ₁ ε₂ : ℝ} (hJ_oo : Set.Ioo a b ⊆ J) (hJ_cc : J ⊆ Set.Icc a b)
    (hab : a < b) (hL : 0 < L) {P : ℝ → PMF (Fin m)} {k : ℕ} (hk : 0 < k)
    {θ : ℝ} (hθ : θ ∈ J)
    (hD : ∀ θ' ∈ J, |θ - θ'| ≤ δ₁ → pmfL1Dist (P θ) (P θ') ≤ D * |θ - θ'|)
    (hF : ∀ θ' ∈ J, pmfL1Dist (P θ) (P θ') < ε₂ → F * |θ - θ'| ≤ pmfL1Dist (P θ) (P θ'))
    (hD_pos : 0 ≤ D) (hF_pos : 0 ≤ F) (hL_δ₁ : L / 2 ≤ δ₁)
    (hL_ε₂ : L * F * ((k : ℝ) - 1 / 2) ≤ ε₂)
    {x : Fin n → Fin m}
    (hemp : pmfL1Dist (empiricalType x) (P θ) < L * (((k : ℝ) - 1 / 2) / 2) * F - L * D / 4) :
    minDistIndex a b L P k (cyclicHelper a b L k hk θ) x = intervalIndex a b L θ := by
  have hj₀_cand := intervalIndex_mem_candidateIndices hab hL hk θ
  have hmin_cand := minDistIndex_mem_candidateIndices P ⟨intervalIndex a b L θ, hj₀_cand⟩ x
  by_contra hne
  have hlt := pmfL1Dist_intervalIndex_lt_of_candidate hJ_oo hJ_cc hab hL hk hθ hD hF hD_pos hF_pos
    hL_δ₁ hL_ε₂ hemp hmin_cand hne
  have hle := pmfL1Dist_minDistIndex_le P hj₀_cand x
  linarith

/-- Under the hypotheses of `pmfL1Dist_intervalIndex_lt_of_candidate`, the minimum-distance
estimator `minDistEstimator` approximates `θ` within `L / 2`. -/
theorem abs_minDistEstimator_sub_le {m n : ℕ} [NeZero n] {J : Set ℝ}
    {a b L D F δ₁ ε₂ : ℝ} (hJ_oo : Set.Ioo a b ⊆ J) (hJ_cc : J ⊆ Set.Icc a b)
    (hab : a < b) (hL : 0 < L) {P : ℝ → PMF (Fin m)} {k : ℕ} (hk : 0 < k)
    {θ : ℝ} (hθ : θ ∈ J)
    (hD : ∀ θ' ∈ J, |θ - θ'| ≤ δ₁ → pmfL1Dist (P θ) (P θ') ≤ D * |θ - θ'|)
    (hF : ∀ θ' ∈ J, pmfL1Dist (P θ) (P θ') < ε₂ → F * |θ - θ'| ≤ pmfL1Dist (P θ) (P θ'))
    (hD_pos : 0 ≤ D) (hF_pos : 0 ≤ F) (hL_δ₁ : L / 2 ≤ δ₁)
    (hL_ε₂ : L * F * ((k : ℝ) - 1 / 2) ≤ ε₂)
    {x : Fin n → Fin m}
    (hemp : pmfL1Dist (empiricalType x) (P θ) < L * (((k : ℝ) - 1 / 2) / 2) * F - L * D / 4) :
    |minDistEstimator a b L P k (cyclicHelper a b L k hk θ) x - θ| ≤ L / 2 := by
  rw [minDistEstimator_def,
    minDistIndex_eq_intervalIndex hJ_oo hJ_cc hab hL hk hθ hD hF hD_pos hF_pos hL_δ₁ hL_ε₂ hemp]
  exact abs_intervalMidpoint_sub_le hab hL (hJ_cc hθ)

private theorem bernoulli_mgf_denom_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) :
    0 < q * Real.exp t + (1 - q) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · simp
  · linarith [mul_pos hq_pos (Real.exp_pos t), sub_nonneg.mpr hq1]

private theorem hasDerivAt_bernoulli_cgf_deriv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) :
    HasDerivAt (fun x ↦ x / 4 + q - q * Real.exp x / (q * Real.exp x + (1 - q)))
      ((q * Real.exp t - (1 - q)) ^ 2 / (4 * (q * Real.exp t + (1 - q)) ^ 2)) t := by
  have hden_ne : q * Real.exp t + (1 - q) ≠ 0 := ne_of_gt (bernoulli_mgf_denom_pos hq0 hq1 t)
  have h1 : HasDerivAt (fun x : ℝ ↦ x / 4 + q) (1 / 4) t := by
    simpa using ((hasDerivAt_id t).div_const (4 : ℝ)).add_const q
  have hnum : HasDerivAt (fun x : ℝ ↦ q * Real.exp x) (q * Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_mul q
  have hden : HasDerivAt (fun x : ℝ ↦ q * Real.exp x + (1 - q)) (q * Real.exp t) t := by
    simpa using hnum.add_const (1 - q)
  convert h1.sub (hnum.div hden hden_ne) using 1
  field_simp [hden_ne]; ring

private theorem bernoulli_cgf_deriv_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    0 ≤ t / 4 + q - q * Real.exp t / (q * Real.exp t + (1 - q)) := by
  have hmono : Monotone (fun x ↦ x / 4 + q - q * Real.exp x / (q * Real.exp x + (1 - q))) :=
    monotone_of_hasDerivAt_nonneg (hasDerivAt_bernoulli_cgf_deriv hq0 hq1) (fun _ ↦ by positivity)
  have h0 : (0 : ℝ) / 4 + q - q * Real.exp 0 / (q * Real.exp 0 + (1 - q)) = 0 := by simp
  rw [← h0]; exact hmono ht

private theorem hasDerivAt_bernoulli_cgf_gap {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) :
    HasDerivAt (fun x ↦ x ^ 2 / 8 + q * x - Real.log (q * Real.exp x + (1 - q)))
      (t / 4 + q - q * Real.exp t / (q * Real.exp t + (1 - q))) t := by
  have hden_ne : q * Real.exp t + (1 - q) ≠ 0 := ne_of_gt (bernoulli_mgf_denom_pos hq0 hq1 t)
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 8) (t / 4) t := by
    convert (hasDerivAt_pow 2 t).div_const (8 : ℝ) using 1; ring
  have hlin : HasDerivAt (fun x : ℝ ↦ q * x) q t := by
    simpa using (hasDerivAt_id t).const_mul q
  have hden : HasDerivAt (fun x : ℝ ↦ q * Real.exp x + (1 - q)) (q * Real.exp t) t := by
    simpa using ((Real.hasDerivAt_exp t).const_mul q).add_const (1 - q)
  exact (hsq.add hlin).sub (hden.log hden_ne)

private theorem bernoulli_mgf_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (-t * q) ≤ Real.exp (t ^ 2 / 4) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 8 + q * x - Real.log (q * Real.exp x + (1 - q))
  let f' : ℝ → ℝ := fun x ↦ x / 4 + q - q * Real.exp x / (q * Real.exp x + (1 - q))
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    fun x _ ↦ (hasDerivAt_bernoulli_cgf_gap hq0 hq1 x).continuousAt.continuousWithinAt
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 0) hf_cont
      (fun x _ ↦ (hasDerivAt_bernoulli_cgf_gap hq0 hq1 x).hasDerivWithinAt) (fun x hx ↦ ?_)
    rw [interior_Ici] at hx
    exact bernoulli_cgf_deriv_nonneg hq0 hq1 (le_of_lt hx)
  have hf0 : f 0 ≤ f t := hf_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hf0_val : f 0 = 0 := by dsimp [f]; simp
  rw [hf0_val] at hf0; dsimp [f] at hf0
  have hden_pos : 0 < q * Real.exp t + (1 - q) := bernoulli_mgf_denom_pos hq0 hq1 t
  have hexp_eq : q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (-t * q) =
      Real.exp (Real.log (q * Real.exp t + (1 - q)) - q * t) := by
    rw [Real.exp_sub, Real.exp_log hden_pos, div_eq_mul_inv, ← Real.exp_neg,
      (by ring : t * (1 - q) = t + -(q * t)), (by ring : -t * q = -(q * t)), Real.exp_add]
    ring
  rw [hexp_eq]
  exact Real.exp_le_exp.mpr (by linarith [sq_nonneg t])

private theorem sum_pmf_ite_eq {m : ℕ} (p : PMF (Fin m)) (s : Fin m) (u v : ℝ) :
    ∑ y : Fin m, (p y).toReal * (if y = s then u else v) =
      (p s).toReal * u + (1 - (p s).toReal) * v := by
  have hpoint : ∀ y : Fin m,
      (p y).toReal * (if y = s then u else v) =
        (p y).toReal * v + (if y = s then (p s).toReal * (u - v) else 0) := by
    intro y; split_ifs with h <;> [subst h; skip] <;> ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul,
    Finset.sum_ite_eq']
  simp; ring

private theorem empiricalCount_eq_sum_ite {m n : ℕ} (x : Fin n → Fin m) (s : Fin m) :
    (empiricalCount x s : ℝ) = ∑ t : Fin n, (if x t = s then (1 : ℝ) else 0) := by
  rw [empiricalCount_def, Finset.card_filter]; push_cast; rfl

private theorem mul_sub_empiricalType_eq_sum {m n : ℕ} [NeZero n] (x : Fin n → Fin m)
    (p : PMF (Fin m)) (s : Fin m) :
    (n : ℝ) * ((empiricalType x s).toReal - (p s).toReal) =
      ∑ t : Fin n, ((if x t = s then (1 : ℝ) else 0) - (p s).toReal) := by
  rw [mul_sub, mul_toReal_empiricalType_eq x s, empiricalCount_eq_sum_ite x s,
    Finset.sum_sub_distrib]
  simp

private theorem sum_pmfPi_chernoff_le {m n : ℕ} (p : PMF (Fin m)) {g : Fin m → ℝ} {c : ℝ}
    (hc : 0 ≤ c)
    (hmgf : ∑ y : Fin m, (p y).toReal * Real.exp (2 * c * g y) ≤ Real.exp (c ^ 2)) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin m ↦ (n : ℝ) * c ≤ ∑ t : Fin n, g (x t)),
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ Real.exp (-(n : ℝ) * c ^ 2) := by
  set lam : ℝ := 2 * c
  have hpoint : ∀ x ∈ Finset.univ.filter
      (fun x : Fin n → Fin m ↦ (n : ℝ) * c ≤ ∑ t : Fin n, g (x t)),
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
        Real.exp (-lam * (n : ℝ) * c) *
          ∏ t : Fin n, ((p (x t)).toReal * Real.exp (lam * g (x t))) := by
    intro x hx; rw [Finset.mem_filter] at hx
    rw [toReal_pmfPi_apply]
    have hexp_ge : 1 ≤ Real.exp (-lam * (n : ℝ) * c) * Real.exp (∑ t : Fin n, lam * g (x t)) := by
      rw [← Real.exp_add, ← Finset.mul_sum]; exact Real.one_le_exp (by nlinarith [hx.2])
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    have hprod_nonneg : 0 ≤ ∏ t : Fin n, (p (x t)).toReal :=
      Finset.prod_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
    calc
      (∏ t : Fin n, (p (x t)).toReal) = (∏ t : Fin n, (p (x t)).toReal) * 1 := (mul_one _).symm
      _ ≤ (∏ t : Fin n, (p (x t)).toReal) *
            (Real.exp (-lam * (n : ℝ) * c) * Real.exp (∑ t : Fin n, lam * g (x t))) :=
        mul_le_mul_of_nonneg_left hexp_ge hprod_nonneg
      _ = Real.exp (-lam * (n : ℝ) * c) *
            ((∏ t : Fin n, (p (x t)).toReal) * Real.exp (∑ t : Fin n, lam * g (x t))) := by ring
  have hsum_nonneg : 0 ≤ ∑ y : Fin m, (p y).toReal * Real.exp (lam * g y) :=
    Finset.sum_nonneg (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_of_lt (Real.exp_pos _)))
  calc
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin m ↦ (n : ℝ) * c ≤ ∑ t : Fin n, g (x t)),
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal
        ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin m ↦ (n : ℝ) * c ≤ ∑ t : Fin n, g (x t)),
            (Real.exp (-lam * (n : ℝ) * c) *
              ∏ t : Fin n, ((p (x t)).toReal * Real.exp (lam * g (x t)))) :=
      Finset.sum_le_sum hpoint
    _ ≤ ∑ x : Fin n → Fin m,
          (Real.exp (-lam * (n : ℝ) * c) *
            ∏ t : Fin n, ((p (x t)).toReal * Real.exp (lam * g (x t)))) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ ↦ ?_)
      exact mul_nonneg (le_of_lt (Real.exp_pos _))
        (Finset.prod_nonneg (fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (le_of_lt (Real.exp_pos _))))
    _ = Real.exp (-lam * (n : ℝ) * c) * (∑ y : Fin m, (p y).toReal * Real.exp (lam * g y)) ^ n := by
      rw [← Finset.mul_sum,
        ← Fintype.prod_sum (fun (_ : Fin n) (y : Fin m) ↦ (p y).toReal * Real.exp (lam * g y)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ Real.exp (-lam * (n : ℝ) * c) * (Real.exp (c ^ 2)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nonneg hmgf n) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(n : ℝ) * c ^ 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp [lam]; ring

/-- Right-tail finite-sum Hoeffding bound for a single coordinate `s : Fin m` of the empirical type:
for any `p : PMF (Fin m)`, `n ≠ 0`, and `c ≥ 0`,
`∑_{x : π_{x^n}(s) - p(s) ≥ c} P^⊗n(x) ≤ exp(-n c²)`. -/
theorem sum_pmfPi_empiricalType_sub_ge_le {m n : ℕ} [NeZero n] (p : PMF (Fin m)) (s : Fin m)
    {c : ℝ} (hc : 0 ≤ c) :
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin n → Fin m ↦ c ≤ (empiricalType x s).toReal - (p s).toReal),
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ Real.exp (-(n : ℝ) * c ^ 2) := by
  let g : Fin m → ℝ := fun y ↦ (if y = s then (1 : ℝ) else 0) - (p s).toReal
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hfilter :
      Finset.univ.filter (fun x : Fin n → Fin m ↦ c ≤ (empiricalType x s).toReal - (p s).toReal) =
        Finset.univ.filter (fun x : Fin n → Fin m ↦ (n : ℝ) * c ≤ ∑ t : Fin n, g (x t)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g,
      ← mul_sub_empiricalType_eq_sum x p s, mul_le_mul_iff_right₀ hn_pos]
  rw [hfilter]
  refine sum_pmfPi_chernoff_le p hc ?_
  have hite : ∀ y : Fin m, Real.exp (2 * c * g y) =
      (if y = s then Real.exp (2 * c * (1 - (p s).toReal))
       else Real.exp (-(2 * c) * (p s).toReal)) := by
    intro y; dsimp [g]; split_ifs <;> ring_nf
  simp_rw [hite]; rw [sum_pmf_ite_eq p s]
  have hp_le : (p s).toReal ≤ 1 := by
    simpa [PMF.toProbDist_apply] using p.isProbDist_toProbDist.le_one s
  simpa [(by ring : (2 * c) ^ 2 / 4 = c ^ 2)] using
    bernoulli_mgf_le ENNReal.toReal_nonneg hp_le (by positivity : 0 ≤ 2 * c)

/-- Left-tail finite-sum Hoeffding bound for a single coordinate `s : Fin m` of the empirical type:
for any `p : PMF (Fin m)`, `n ≠ 0`, and `c ≥ 0`,
`∑_{x : p(s) - π_{x^n}(s) ≥ c} P^⊗n(x) ≤ exp(-n c²)`. -/
theorem sum_pmfPi_sub_empiricalType_ge_le {m n : ℕ} [NeZero n] (p : PMF (Fin m)) (s : Fin m)
    {c : ℝ} (hc : 0 ≤ c) :
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin n → Fin m ↦ c ≤ (p s).toReal - (empiricalType x s).toReal),
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ Real.exp (-(n : ℝ) * c ^ 2) := by
  let g : Fin m → ℝ := fun y ↦ (p s).toReal - (if y = s then (1 : ℝ) else 0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hneg : ∀ x : Fin n → Fin m,
      (n : ℝ) * ((p s).toReal - (empiricalType x s).toReal) = ∑ t : Fin n, g (x t) := by
    intro x
    have h1 := mul_sub_empiricalType_eq_sum x p s
    have hsum_neg : ∑ t : Fin n, g (x t) =
        -(∑ t : Fin n, ((if x t = s then (1 : ℝ) else 0) - (p s).toReal)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun t _ ↦ by dsimp [g]; ring)
    linarith
  have hfilter :
      Finset.univ.filter (fun x : Fin n → Fin m ↦ c ≤ (p s).toReal - (empiricalType x s).toReal) =
        Finset.univ.filter (fun x : Fin n → Fin m ↦ (n : ℝ) * c ≤ ∑ t : Fin n, g (x t)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hneg x,
      mul_le_mul_iff_right₀ hn_pos]
  rw [hfilter]
  refine sum_pmfPi_chernoff_le p hc ?_
  have hite : ∀ y : Fin m, Real.exp (2 * c * g y) =
      (if y = s then Real.exp (-(2 * c) * (1 - (p s).toReal))
       else Real.exp (2 * c * (p s).toReal)) := by
    intro y; dsimp [g]; split_ifs <;> ring_nf
  simp_rw [hite]; rw [sum_pmf_ite_eq p s]
  have hcomm :
      (p s).toReal * Real.exp (-(2 * c) * (1 - (p s).toReal)) +
          (1 - (p s).toReal) * Real.exp (2 * c * (p s).toReal) =
        (1 - (p s).toReal) * Real.exp (2 * c * (1 - (1 - (p s).toReal))) +
          (1 - (1 - (p s).toReal)) * Real.exp (-(2 * c) * (1 - (p s).toReal)) := by
    rw [(by ring : 1 - (1 - (p s).toReal) = (p s).toReal)]; ring
  rw [hcomm]
  have hp_le : (p s).toReal ≤ 1 := by
    simpa [PMF.toProbDist_apply] using p.isProbDist_toProbDist.le_one s
  simpa [(by ring : (2 * c) ^ 2 / 4 = c ^ 2)] using
    bernoulli_mgf_le (sub_nonneg.mpr hp_le) (by linarith [ENNReal.toReal_nonneg (a := p s)])
      (by positivity : 0 ≤ 2 * c)

/-- Two-sided finite-sum Hoeffding bound (`c ≤ |π_{x^n}(s) - p(s)|`) for a single coordinate
`s : Fin m` of the empirical type. -/
theorem sum_pmfPi_abs_empiricalType_sub_ge_le {m n : ℕ} [NeZero n] (p : PMF (Fin m)) (s : Fin m)
    {c : ℝ} (hc : 0 ≤ c) :
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin n → Fin m ↦ c ≤ |(empiricalType x s).toReal - (p s).toReal|),
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ 2 * Real.exp (-(n : ℝ) * c ^ 2) := by
  have hpoint : ∀ x : Fin n → Fin m,
      (if c ≤ |(empiricalType x s).toReal - (p s).toReal| then
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) ≤
      (if c ≤ (empiricalType x s).toReal - (p s).toReal then
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) +
      (if c ≤ (p s).toReal - (empiricalType x s).toReal then
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) := by
    intro x
    have hnonneg : 0 ≤ (PMF.pi (fun _ : Fin n ↦ p) x).toReal := ENNReal.toReal_nonneg
    split_ifs with h h1 h2 h2' <;> try linarith
    rcases le_abs.mp h with hpos | hneg
    · exact (h1 hpos).elim
    · exact (h2' (by linarith)).elim
  calc
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin n → Fin m ↦ c ≤ |(empiricalType x s).toReal - (p s).toReal|),
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal
        = ∑ x : Fin n → Fin m,
            (if c ≤ |(empiricalType x s).toReal - (p s).toReal| then
              (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) := by
      rw [Finset.sum_filter]
    _ ≤ ∑ x : Fin n → Fin m,
          ((if c ≤ (empiricalType x s).toReal - (p s).toReal then
              (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) +
           (if c ≤ (p s).toReal - (empiricalType x s).toReal then
              (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0)) :=
      Finset.sum_le_sum (fun x _ ↦ hpoint x)
    _ = (∑ x ∈ Finset.univ.filter
            (fun x : Fin n → Fin m ↦ c ≤ (empiricalType x s).toReal - (p s).toReal),
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal) +
        ∑ x ∈ Finset.univ.filter
            (fun x : Fin n → Fin m ↦ c ≤ (p s).toReal - (empiricalType x s).toReal),
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    _ ≤ Real.exp (-(n : ℝ) * c ^ 2) + Real.exp (-(n : ℝ) * c ^ 2) :=
      add_le_add (sum_pmfPi_empiricalType_sub_ge_le p s hc)
        (sum_pmfPi_sub_empiricalType_ge_le p s hc)
    _ = 2 * Real.exp (-(n : ℝ) * c ^ 2) := by ring

/-- Two-sided finite-sum Hoeffding bound (`c < |π_{x^n}(s) - p(s)|`) for a single coordinate
`s : Fin m` of the empirical type. -/
theorem sum_pmfPi_abs_empiricalType_sub_gt_le {m n : ℕ} [NeZero n] (p : PMF (Fin m)) (s : Fin m)
    {c : ℝ} (hc : 0 ≤ c) :
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin n → Fin m ↦ c < |(empiricalType x s).toReal - (p s).toReal|),
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ 2 * Real.exp (-(n : ℝ) * c ^ 2) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans (sum_pmfPi_abs_empiricalType_sub_ge_le p s hc)
  intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, le_of_lt hx.2⟩

/-- Finite-sum Hoeffding union bound (`δ ≤ pmfL1Dist (empiricalType x) p`) for the empirical `ℓ₁`
deviation over `Fin m`. -/
theorem sum_pmfPi_pmfL1Dist_ge_le {m n : ℕ} [NeZero n] (p : PMF (Fin m)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin m ↦ δ ≤ pmfL1Dist (empiricalType x) p),
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
        2 * (m : ℝ) * Real.exp (-(n : ℝ) * δ ^ 2 / (m : ℝ) ^ 2) := by
  have hm : 0 < m := Fin.pos_iff_nonempty.mpr p.isProbDist_toProbDist.nonempty
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpoint : ∀ x : Fin n → Fin m,
      (if δ ≤ pmfL1Dist (empiricalType x) p then (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) ≤
        ∑ s : Fin m,
          (if δ / (m : ℝ) ≤ |(empiricalType x s).toReal - (p s).toReal| then
            (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) := by
    intro x
    have hterm_nonneg : ∀ s : Fin m,
        0 ≤ (if δ / (m : ℝ) ≤ |(empiricalType x s).toReal - (p s).toReal| then
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) := by
      intro s; split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    split_ifs with h
    · have hex : ∃ s : Fin m, δ / (m : ℝ) ≤ |(empiricalType x s).toReal - (p s).toReal| := by
        by_contra hnot; push Not at hnot
        have hsum_lt :
            ∑ s : Fin m, |(empiricalType x s).toReal - (p s).toReal| <
              ∑ _s : Fin m, (δ / (m : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) (fun s _ ↦ hnot s)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ δ (ne_of_gt hm_pos), ← pmfL1Dist_def] at hsum_lt
        exact not_lt_of_ge h hsum_lt
      rcases hex with ⟨s₀, hs₀⟩
      have hle := Finset.single_le_sum
        (f := fun s : Fin m ↦
          if δ / (m : ℝ) ≤ |(empiricalType x s).toReal - (p s).toReal| then
            (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0)
        (fun s _ ↦ hterm_nonneg s) (Finset.mem_univ s₀)
      rwa [ite_eq_left hs₀] at hle
    · exact Finset.sum_nonneg (fun s _ ↦ hterm_nonneg s)
  calc
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin m ↦ δ ≤ pmfL1Dist (empiricalType x) p),
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal
        = ∑ x : Fin n → Fin m,
            (if δ ≤ pmfL1Dist (empiricalType x) p then
              (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) := by
      rw [Finset.sum_filter]
    _ ≤ ∑ x : Fin n → Fin m,
          ∑ s : Fin m,
            (if δ / (m : ℝ) ≤ |(empiricalType x s).toReal - (p s).toReal| then
              (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) :=
      Finset.sum_le_sum (fun x _ ↦ hpoint x)
    _ = ∑ s : Fin m,
          ∑ x ∈ Finset.univ.filter
              (fun x : Fin n → Fin m ↦
                δ / (m : ℝ) ≤ |(empiricalType x s).toReal - (p s).toReal|),
            (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun s _ ↦ by rw [Finset.sum_filter])
    _ ≤ ∑ _s : Fin m, (2 * Real.exp (-(n : ℝ) * (δ / (m : ℝ)) ^ 2)) :=
      Finset.sum_le_sum (fun s _ ↦
        sum_pmfPi_abs_empiricalType_sub_ge_le p s (div_nonneg hδ (le_of_lt hm_pos)))
    _ = 2 * (m : ℝ) * Real.exp (-(n : ℝ) * δ ^ 2 / (m : ℝ) ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        (by ring : -(n : ℝ) * (δ / (m : ℝ)) ^ 2 = -(n : ℝ) * δ ^ 2 / (m : ℝ) ^ 2)]
      ring

/-- Finite-sum Hoeffding union bound (`δ < pmfL1Dist (empiricalType x) p`) for the empirical `ℓ₁`
deviation over `Fin m`. -/
theorem sum_pmfPi_pmfL1Dist_gt_le {m n : ℕ} [NeZero n] (p : PMF (Fin m)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin m ↦ δ < pmfL1Dist (empiricalType x) p),
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
        2 * (m : ℝ) * Real.exp (-(n : ℝ) * δ ^ 2 / (m : ℝ) ^ 2) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans (sum_pmfPi_pmfL1Dist_ge_le p hδ)
  intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, le_of_lt hx.2⟩

end Papers.arxiv_2610_11960
