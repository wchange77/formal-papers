/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Authors: Minh Hoang Trinh, Dung Van Vu, Quoc Van Tran, Hyo-Sung Ahn.
Title: Matrix-Scaled Consensus (arXiv:2204.10723v1, 2022-04-22).
Source: https://arxiv.org/abs/2204.10723.
Copyright © 2022 Minh Hoang Trinh, Dung Van Vu, Quoc Van Tran, Hyo-Sung Ahn.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied. -/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2204_10723.DoubleIntegrator

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Matrix-Scaled Consensus: Section 5 Examples, Joint Witnesses, and Errata Counterexamples

This module formalizes concrete Section 5 constructions, intended-domain non-vacuity witnesses for
Theorems 1 and 2, the Section 3.1 sign-omission instability remark, and compiling counterexamples
on genuine carriers for all three source discrepancies in *Matrix-Scaled Consensus*
(`arXiv:2204.10723v1`)
inside `namespace Papers.arxiv_2204_10723`:

1. **`SO(2)` and `SO(3)` rotation definiteness (Section 5)**: defines `rot2D` and `rotZ3D`, proves
   membership in `Matrix.specialOrthogonalGroup`, characterizes positive/negative definiteness of
   `rot2D θ` by `0 < Real.cos θ` / `Real.cos θ < 0`, verifies all concrete angles in Sections 5.1
   and 5.2 (`0`, `2π/3`, `4π/3`, `±π/4`, `±3π/4`) as well as indefiniteness at `π/2`, and
   constructs non-identity positive-definite rotations in `SO(3)`.
2. **Joint intended-domain witnesses, damping/Hopf regimes, and sign-omission instability**:
   constructs `witnessMixedAsymmS` (asymmetric, mixed positive and negative definite scaling
   matrices on the 3-vertex path graph `SimpleGraph.pathGraph 3` in dimension `d = 2`) jointly
   inhabiting every hypothesis of `mscSingle_tendsto_of_semisimpleFlow`,
   `mscSingle_tendsto_of_barbalat`, and `mscDouble_tendsto`; provides an explicit `Fin 2`, `d = 2`
   mixed PD/ND damping threshold witness (`α = 2` vs `α = 1`); exhibits the Section 5.2 Hopf
   boundary regime (`mscDouble_hopf_boundary_witness`, purely imaginary nonzero eigenvalues of
   `mscDoubleMatrix` at `α = 2` vs strict damping at `α = 3`); and demonstrates exponential
   instability when omitting `signDefinite` (`generic-color.tex`, line 164).
3. **Compiling counterexamples for `README.md#formalization-notes` on genuine carriers**:
   * `erratum1_lemma1_counterexample`: refutes Lemma 1 (`line 115`) at `(-1, 0, 1, 0)` where
     `a * b * d + a ^ 2 * c - d ^ 2 > 0` holds without `0 < a`.
   * `erratum2_theorem2_counterexample`: refutes Theorem 2 (`line 275`) without spectral damping
     bounds via an asymmetric strictly accretive `2 × 2` system (`S = [[1, -3], [3, 1]]`,
     `α = 1`) over the connected graph `⊤ : SimpleGraph (Fin 2)` whose explicit trajectory
     diverges exponentially.
   * `erratum3_so3_not_negDef`: proves universally that no rotation `R ∈ SO(3)` can be negative
     definite (contrasting Section 5.1, `line 405`), while `-1 ∈ O(3) \ SO(3)` is negative definite.

## Main declarations

* `rot2D`, `rot2D_mem_specialOrthogonalGroup`, `rot2D_isStrictlyAccretive_iff`,
  `neg_rot2D_isStrictlyAccretive_iff`, `rot2D_section5_definiteness`.
* `rotZ3D`, `rotZ3D_mem_specialOrthogonalGroup`, `rotZ3D_pi_div_four_isStrictlyAccretive`.
* `witnessMixedAsymmS`, `witnessMixedAsymmS_definite`, `joint_msc_theorems_witness`,
  `mscDouble_explicit_damping_witness`, `mscDouble_hopf_boundary_witness`,
  `sign_omission_instability_witness`.
* `erratum1_lemma1_counterexample`, `skewAccMatrix`, `erratum2_theorem2_counterexample`,
  `erratum3_so3_not_negDef`, `neg_one_mem_orthogonalGroup_fin3`.

## Source correspondence

* Section 2.2, Lemma 1 (, line 115):
  `erratum1_lemma1_counterexample`.
* Section 3.1, line 164 (instability without `sign(S_i)`):
  `sign_omission_instability_witness`.
* Section 4.2, Theorem 2 (line 275):
  `joint_msc_theorems_witness`, `mscDouble_explicit_damping_witness`,
  `erratum2_theorem2_counterexample`.
* Section 5.1 & 5.2 (lines 400–449):
  `rot2D`, `rot2D_section5_definiteness`, `erratum3_so3_not_negDef`,
  `rotZ3D_pi_div_four_isStrictlyAccretive`, `mscDouble_hopf_boundary_witness`.

## Formalization Notes

Documents and formalizes compiling counterexamples on genuine carriers for Errata 1–3
(`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2204_10723

open Filter Polynomial
open scoped Kronecker Matrix Topology

private lemma fin2_eq_zero_or_one (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fin3_cases_val (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma fin2_sq_sum_pos {x : Fin 2 → ℝ} (hx : x ≠ 0) : 0 < x 0 ^ 2 + x 1 ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])

private lemma fin3_sq_sum_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2])

private lemma top_fin2_lapMatrix_kronecker_mulVec_complex (w : Fin 2 × Fin 2 → ℂ) :
    (((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal *ᵥ w) =
      fun p : Fin 2 × Fin 2 ↦
        if p.1 = 0 then w (0, p.2) - w (1, p.2) else w (1, p.2) - w (0, p.2) := by
  let G : SimpleGraph (Fin 2) := ⊤
  have htop_lap : ∀ u : Fin 2 → ℂ,
      (G.lapMatrix ℝ).map Complex.ofReal *ᵥ u =
        fun i ↦ if i = 0 then u 0 - u 1 else u 1 - u 0 := by
    intro u
    have hN0 : G.neighborFinset 0 = {1} := by decide
    have hN1 : G.neighborFinset 1 = {0} := by decide
    ext i
    have hre : ((G.lapMatrix ℝ).map Complex.ofReal *ᵥ u) i =
        ((G.lapMatrix ℝ *ᵥ fun j ↦ (u j).re) i : ℂ) +
          ((G.lapMatrix ℝ *ᵥ fun j ↦ (u j).im) i : ℂ) * Complex.I := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      apply Complex.ext <;> simp
    rw [hre, G.lapMatrix_mulVec_apply', G.lapMatrix_mulVec_apply']
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp only [hN0, Finset.sum_singleton]
      apply Complex.ext <;> simp
    · simp only [hN1, Finset.sum_singleton]
      apply Complex.ext <;> simp
  ext ⟨i, a⟩
  have h1 := htop_lap (fun j ↦ w (j, a))
  have h2 : ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal *ᵥ w)
      (i, a) = ((G.lapMatrix ℝ).map Complex.ofReal *ᵥ fun j ↦ w (j, a)) i := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply,
      Matrix.kronecker_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ a))
  rw [h2, h1]

/-! ### 1. Planar `SO(2)` and Spatial `SO(3)` Rotation Definiteness -/

section Rotations

/-- Planar rotation matrix `R(θ) ∈ SO(2)` (`Section 5.1`, `generic-color.tex` line 401):
`[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
noncomputable def rot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ)

/-- Definitional unfolding of `rot2D`. -/
theorem rot2D_def (θ : ℝ) :
    rot2D θ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) := by
  rfl

/-- Entrywise evaluation of `rot2D`. -/
@[simp, grind =]
theorem rot2D_apply (θ : ℝ) (i j : Fin 2) :
    rot2D θ i j =
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) := by
  rfl

/-- Every planar rotation `rot2D θ` belongs to `Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem rot2D_mem_specialOrthogonalGroup (θ : ℝ) :
    rot2D θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, rot2D_apply, Matrix.transpose_apply,
        Matrix.one_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    · rw [← sq, neg_mul_neg, ← sq, Real.cos_sq_add_sin_sq]
    · ring
    · ring
    · rw [← sq, ← sq, Real.sin_sq_add_cos_sq]
  · rw [Matrix.det_fin_two]
    simp only [rot2D_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [← sq, neg_mul, sub_neg_eq_add, ← sq, Real.cos_sq_add_sin_sq]

/-- Quadratic form of `rot2D θ`: `x ⬝ᵥ (rot2D θ *ᵥ x) = Real.cos θ * (x 0 ^ 2 + x 1 ^ 2)`. -/
theorem dotProduct_rot2D_mulVec (θ : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (rot2D θ *ᵥ x) = Real.cos θ * (x 0 ^ 2 + x 1 ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, rot2D_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero]
  ring

/-- `rot2D θ` is strictly accretive (positive definite) if and only if `0 < Real.cos θ`. -/
theorem rot2D_isStrictlyAccretive_iff (θ : ℝ) :
    (rot2D θ).IsStrictlyAccretive ↔ 0 < Real.cos θ := by
  rw [isStrictlyAccretive_iff_dotProduct_real]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · have h0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
    have hpos := h ![1, 0] h0
    rw [dotProduct_rot2D_mulVec] at hpos
    simpa using hpos
  · rw [dotProduct_rot2D_mulVec]
    exact mul_pos h (fin2_sq_sum_pos hx)

/-- `-rot2D θ` is strictly accretive (negative definite `rot2D θ`) if and only if
`Real.cos θ < 0`. -/
theorem neg_rot2D_isStrictlyAccretive_iff (θ : ℝ) :
    (-rot2D θ).IsStrictlyAccretive ↔ Real.cos θ < 0 := by
  rw [neg_isStrictlyAccretive_iff_dotProduct_real]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · have h0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
    have hneg := h ![1, 0] h0
    rw [dotProduct_rot2D_mulVec] at hneg
    simpa using hneg
  · rw [dotProduct_rot2D_mulVec]
    exact mul_neg_of_neg_of_pos h (fin2_sq_sum_pos hx)

/-- **Section 5.1 & 5.2 concrete `SO(2)` definiteness properties (`lines 401–429`)**:
`rot2D 0`, `rot2D (π / 4)`, and `rot2D (-π / 4)` are positive definite;
`rot2D (2π / 3)`, `rot2D (4π / 3)`, `rot2D (3π / 4)`, and `rot2D (-3π / 4)` are negative definite;
and `rot2D (π / 2)` is indefinite (neither positive definite nor negative definite). -/
theorem rot2D_section5_definiteness :
    (rot2D 0).IsStrictlyAccretive ∧
      (-rot2D (2 * Real.pi / 3)).IsStrictlyAccretive ∧
      (-rot2D (4 * Real.pi / 3)).IsStrictlyAccretive ∧
      ¬ (rot2D (Real.pi / 2)).IsStrictlyAccretive ∧
      ¬ (-rot2D (Real.pi / 2)).IsStrictlyAccretive ∧
      (rot2D (Real.pi / 4)).IsStrictlyAccretive ∧
      (rot2D (-(Real.pi / 4))).IsStrictlyAccretive ∧
      (-rot2D (3 * Real.pi / 4)).IsStrictlyAccretive ∧
      (-rot2D (-(3 * Real.pi / 4))).IsStrictlyAccretive := by
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) < 0 := by
    have heq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hcos_4pi3 : Real.cos (4 * Real.pi / 3) < 0 := by
    have heq : 4 * Real.pi / 3 = Real.pi + Real.pi / 3 := by ring
    rw [heq, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    norm_num
  have hcos_pi4 : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have hcos_3pi4 : Real.cos (3 * Real.pi / 4) < 0 := by
    have heq : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [heq, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hs : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  refine ⟨(rot2D_isStrictlyAccretive_iff 0).mpr (by simp),
    (neg_rot2D_isStrictlyAccretive_iff _).mpr hcos_2pi3,
    (neg_rot2D_isStrictlyAccretive_iff _).mpr hcos_4pi3,
    ?_, ?_,
    (rot2D_isStrictlyAccretive_iff _).mpr hcos_pi4,
    (rot2D_isStrictlyAccretive_iff _).mpr (by rw [Real.cos_neg]; exact hcos_pi4),
    (neg_rot2D_isStrictlyAccretive_iff _).mpr hcos_3pi4,
    (neg_rot2D_isStrictlyAccretive_iff _).mpr (by rw [Real.cos_neg]; exact hcos_3pi4)⟩
  · rw [rot2D_isStrictlyAccretive_iff, Real.cos_pi_div_two]
    norm_num
  · rw [neg_rot2D_isStrictlyAccretive_iff, Real.cos_pi_div_two]
    norm_num

/-- Spatial rotation around the third coordinate axis in `SO(3)`. -/
noncomputable def rotZ3D (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else if j = 1 then -Real.sin θ else 0)
    else if i = 1 then (if j = 0 then Real.sin θ else if j = 1 then Real.cos θ else 0)
    else (if j = 2 then 1 else 0)

/-- Definitional unfolding of `rotZ3D`. -/
theorem rotZ3D_def (θ : ℝ) :
    rotZ3D θ = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then Real.cos θ else if j = 1 then -Real.sin θ else 0)
      else if i = 1 then (if j = 0 then Real.sin θ else if j = 1 then Real.cos θ else 0)
      else (if j = 2 then 1 else 0) := by
  rfl

/-- Entrywise evaluation of `rotZ3D`. -/
@[simp, grind =]
theorem rotZ3D_apply (θ : ℝ) (i j : Fin 3) :
    rotZ3D θ i j =
      if i = 0 then (if j = 0 then Real.cos θ else if j = 1 then -Real.sin θ else 0)
      else if i = 1 then (if j = 0 then Real.sin θ else if j = 1 then Real.cos θ else 0)
      else (if j = 2 then 1 else 0) := by
  rfl

/-- `rotZ3D θ` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotZ3D_mem_specialOrthogonalGroup (θ : ℝ) :
    rotZ3D θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    rcases fin3_cases_val i with rfl | rfl | rfl <;>
      rcases fin3_cases_val j with rfl | rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, rotZ3D_apply, Matrix.transpose_apply,
        Matrix.one_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq]
    · rw [← sq, neg_mul_neg, ← sq, Real.cos_sq_add_sin_sq, mul_zero, add_zero]
    · ring
    · ring
    · ring
    · rw [← sq, ← sq, Real.sin_sq_add_cos_sq, mul_zero, add_zero]
    · ring
    · ring
    · ring
    · norm_num
  · rw [Matrix.det_fin_three]
    simp only [rotZ3D_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, sub_zero, mul_one,
      zero_mul, add_zero]
    rw [← sq, neg_mul, sub_neg_eq_add, ← sq, Real.cos_sq_add_sin_sq]

/-- Non-identity positive definite `SO(3)` rotation witness (`rotZ3D (π / 4)`). -/
theorem rotZ3D_pi_div_four_isStrictlyAccretive :
    rotZ3D (Real.pi / 4) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      rotZ3D (Real.pi / 4) ≠ 1 ∧
      (rotZ3D (Real.pi / 4)).IsStrictlyAccretive := by
  refine ⟨rotZ3D_mem_specialOrthogonalGroup _, ?_, ?_⟩
  · intro h1
    have h01 := congrFun (congrFun h1 0) 1
    simp only [rotZ3D_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Real.sin_pi_div_four] at h01
    rw [Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at h01
    have hs : 0 < √2 / 2 := by positivity
    linarith
  · rw [isStrictlyAccretive_iff_dotProduct_real]
    intro x hx
    have hquad : x ⬝ᵥ (rotZ3D (Real.pi / 4) *ᵥ x) =
        Real.cos (Real.pi / 4) * (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, rotZ3D_apply, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, add_zero, one_ne_zero, zero_mul, zero_add, one_mul]
      ring
    rw [hquad, Real.cos_pi_div_four]
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := fin3_sq_sum_pos hx
    have hc : 0 < √2 / 2 := by positivity
    rcases eq_or_ne (x 0 ^ 2 + x 1 ^ 2) 0 with h01 | h01
    · have h2 : 0 < x 2 ^ 2 := by linarith
      nlinarith
    · have hpos01 : 0 < x 0 ^ 2 + x 1 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm h01)
      nlinarith [sq_nonneg (x 2)]

end Rotations

/-! ### 2. Joint Intended-Domain Witnesses and Sign-Omission Instability -/

section JointWitnesses

/-- Heterogeneous asymmetric mixed positive/negative definite scaling family on `Fin 3 × Fin 2`:
- `S 0 = [[1, 1], [-1, 1]]` (asymmetric positive definite);
- `S 1 = [[-2, -1], [1, -2]]` (asymmetric negative definite);
- `S 2 = [[3, -1], [1, 1]]` (asymmetric positive definite with distinct diagonal entries). -/
def witnessMixedAsymmS : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun r c ↦
      if r = 0 then 1 else if c = 0 then -1 else 1
  | 1 => Matrix.of fun r c ↦
      if r = 0 then (if c = 0 then -2 else -1) else (if c = 0 then 1 else -2)
  | 2 => Matrix.of fun r c ↦
      if r = 0 then (if c = 0 then 3 else -1) else 1

/-- All three matrices in `witnessMixedAsymmS` are asymmetric and definite with mixed signs
(`+1`, `-1`, `+1`). -/
theorem witnessMixedAsymmS_definite :
    (witnessMixedAsymmS 0).IsStrictlyAccretive ∧
      (-witnessMixedAsymmS 1).IsStrictlyAccretive ∧
      (witnessMixedAsymmS 2).IsStrictlyAccretive ∧
      (∀ i : Fin 3,
        (witnessMixedAsymmS i).IsStrictlyAccretive ∨ (-witnessMixedAsymmS i).IsStrictlyAccretive) ∧
      (∀ i : Fin 3, witnessMixedAsymmS i ≠ (witnessMixedAsymmS i)ᵀ) := by
  have h0 : (witnessMixedAsymmS 0).IsStrictlyAccretive := by
    rw [isStrictlyAccretive_iff_dotProduct_real]
    intro x hx
    have hq : x ⬝ᵥ (witnessMixedAsymmS 0 *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessMixedAsymmS,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    rw [hq]
    exact fin2_sq_sum_pos hx
  have h1 : (-witnessMixedAsymmS 1).IsStrictlyAccretive := by
    rw [neg_isStrictlyAccretive_iff_dotProduct_real]
    intro x hx
    have hq : x ⬝ᵥ (witnessMixedAsymmS 1 *ᵥ x) = -(2 * x 0 ^ 2 + 2 * x 1 ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessMixedAsymmS,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    rw [hq]
    have hpos := fin2_sq_sum_pos hx
    linarith
  have h2 : (witnessMixedAsymmS 2).IsStrictlyAccretive := by
    rw [isStrictlyAccretive_iff_dotProduct_real]
    intro x hx
    have hq : x ⬝ᵥ (witnessMixedAsymmS 2 *ᵥ x) = 3 * x 0 ^ 2 + x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessMixedAsymmS,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    rw [hq]
    have hpos := fin2_sq_sum_pos hx
    nlinarith [sq_nonneg (x 0)]
  have hall : ∀ i : Fin 3,
      (witnessMixedAsymmS i).IsStrictlyAccretive ∨ (-witnessMixedAsymmS i).IsStrictlyAccretive :=
    fun i ↦ by fin_cases i <;> [exact Or.inl h0; exact Or.inr h1; exact Or.inl h2]
  have hasym : ∀ i : Fin 3, witnessMixedAsymmS i ≠ (witnessMixedAsymmS i)ᵀ := by
    intro i ht
    fin_cases i
    · have h := congrFun (congrFun ht 0) 1
      simp only [witnessMixedAsymmS, Matrix.transpose_apply, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero] at h
      norm_num at h
    · have h := congrFun (congrFun ht 0) 1
      simp only [witnessMixedAsymmS, Matrix.transpose_apply, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero] at h
      norm_num at h
    · have h := congrFun (congrFun ht 0) 1
      simp only [witnessMixedAsymmS, Matrix.transpose_apply, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero] at h
      norm_num at h
  exact ⟨h0, h1, h2, hall, hasym⟩

/-- **Joint intended-domain non-vacuity witness for Theorems 1 & 2**:
the non-complete connected path graph `SimpleGraph.pathGraph 3` paired with the heterogeneous
asymmetric mixed positive/negative definite family `witnessMixedAsymmS` in dimension `d = 2`
jointly satisfies all hypotheses of Theorems 1 and 2, has non-consensus initial states, and admits
genuine `[0, ∞)` solutions converging to the predicted virtual-consensus clusters in both single-
and double-integrator consensus. -/
theorem joint_msc_theorems_witness :
    let G := SimpleGraph.pathGraph 3
    let S := witnessMixedAsymmS
    G.Connected ∧
      (∀ i : Fin 3, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) ∧
      (∃ x : ℝ → Fin 3 → Fin 2 → ℝ,
        Function.uncurry (x 0) ∉ mscConsensusSet S ∧
        (∀ t ≥ (0 : ℝ), ∀ i : Fin 3, HasDerivAt (fun s ↦ x s i) (mscSingleRHS G S (x t) i) t) ∧
        (∀ i : Fin 3,
          Tendsto (fun t : ℝ ↦ x t i) atTop
            (𝓝 ((S i)⁻¹ *ᵥ virtualConsensusPoint S (Function.uncurry (x 0)))))) ∧
      (∃ α > (0 : ℝ),
        (∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < α ^ 2 * μ.re) ∧
        ∃ x1 x2 : ℝ → Fin 3 → Fin 2 → ℝ,
          (Function.uncurry (x1 0), Function.uncurry (x2 0)) ∉ mscDoubleConsensusSet S ∧
          (∀ t ≥ (0 : ℝ), ∀ i : Fin 3, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t) ∧
          (∀ t ≥ (0 : ℝ), ∀ i : Fin 3,
            HasDerivAt (fun s ↦ x2 s i) (mscDoubleRHS G S α (x1 t) (x2 t) i) t) ∧
          let xlim :=
            virtualConsensusPoint S (Function.uncurry (x1 0)) +
              α⁻¹ • virtualConsensusPoint S (Function.uncurry (x2 0))
          (∀ i : Fin 3, Tendsto (fun t : ℝ ↦ x1 t i) atTop (𝓝 ((S i)⁻¹ *ᵥ xlim))) ∧
          (∀ i : Fin 3, Tendsto (fun t : ℝ ↦ x2 t i) atTop (𝓝 0))) := by
  intro G S
  have hG : G.Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hS := witnessMixedAsymmS_definite.2.2.2.1
  let x₀ : Fin 3 × Fin 2 → ℝ := fun (i, a) ↦ if i = 0 ∧ a = 0 then 1 else 0
  let x : ℝ → Fin 3 → Fin 2 → ℝ := fun t i a ↦
    (NormedSpace.exp (t • mscSingleStateMatrix G S) *ᵥ x₀) (i, a)
  have hx_deriv : ∀ t ≥ (0 : ℝ), ∀ i : Fin 3,
      HasDerivAt (fun s ↦ x s i) (mscSingleRHS G S (x t) i) t := by
    intro t _ i
    have hfull := Matrix.hasDerivAt_exp_smul_mulVec (mscSingleStateMatrix G S) x₀ t
    rw [hasDerivAt_pi]
    intro a
    have hcomp := hasDerivAt_pi.mp hfull (i, a)
    have hderiv_eq : (mscSingleStateMatrix G S *ᵥ
          (NormedSpace.exp (t • mscSingleStateMatrix G S) *ᵥ x₀)) (i, a) =
        mscSingleRHS G S (x t) i a :=
      (congrFun (uncurry_mscSingleRHS_eq_mulVec G S (x t)) (i, a)).symm
    exact hderiv_eq ▸ hcomp
  have hx0_eq : Function.uncurry (x 0) = x₀ := by
    ext ⟨i, a⟩
    simp [x, Matrix.one_mulVec]
  have hx0_nmem : Function.uncurry (x 0) ∉ mscConsensusSet S := by
    intro hxmem
    obtain ⟨xa, hxa⟩ := (mem_mscConsensusSet_iff S _).mp hxmem
    rw [hx0_eq] at hxa
    have h0 := congrFun (hxa 0) 0
    have h1 := congrFun (hxa 1) 0
    simp [Matrix.mulVec, dotProduct, x₀, S, witnessMixedAsymmS] at h0 h1
    linarith
  have hx_tend := (mscSingle_tendsto_of_semisimpleFlow hG hS hx_deriv).1
  obtain ⟨α, hα_pos, hα_all⟩ := exists_damping_mscDouble (G := G) hS
  have hdamp := (hα_all α le_rfl).2
  let y₀ : (Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2) → ℝ := Sum.elim x₀ 0
  let x1 : ℝ → Fin 3 → Fin 2 → ℝ := fun t i a ↦
    ((agentBlkDiag S)⁻¹ *ᵥ
      ((NormedSpace.exp (t • mscDoubleMatrix G S α) *ᵥ y₀) ∘ Sum.inl)) (i, a)
  let x2 : ℝ → Fin 3 → Fin 2 → ℝ := fun t i a ↦
    ((agentBlkDiag S)⁻¹ *ᵥ
      ((NormedSpace.exp (t • mscDoubleMatrix G S α) *ᵥ y₀) ∘ Sum.inr)) (i, a)
  have hy_deriv : ∀ t ≥ (0 : ℝ), ∀ i : Fin 3,
      HasDerivAt (fun s ↦ x1 s i) (x2 t i) t := fun t _ ↦
    (hasDerivAt_double_of_hasDerivAt_mscDoubleMatrix hS
      (Matrix.hasDerivAt_exp_smul_mulVec (mscDoubleMatrix G S α) y₀ t)).1
  have hy2_deriv : ∀ t ≥ (0 : ℝ), ∀ i : Fin 3,
      HasDerivAt (fun s ↦ x2 s i) (mscDoubleRHS G S α (x1 t) (x2 t) i) t := fun t _ ↦
    (hasDerivAt_double_of_hasDerivAt_mscDoubleMatrix hS
      (Matrix.hasDerivAt_exp_smul_mulVec (mscDoubleMatrix G S α) y₀ t)).2
  have hy0_nmem : (Function.uncurry (x1 0), Function.uncurry (x2 0)) ∉
      mscDoubleConsensusSet S := by
    intro hymem
    obtain ⟨xa, hxa⟩ :=
      (mem_mscConsensusSet_iff S _).mp ((mem_mscDoubleConsensusSet_iff S _).mp hymem).1
    dsimp only at hxa
    have hunitS : ∀ j, IsUnit (S j) := fun j ↦ isUnit_of_isStrictlyAccretive_or_neg (hS j)
    have hdet : IsUnit (agentBlkDiag S).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (agentBlkDiag_isUnit hunitS)
    have hx1_0 : Function.uncurry (x1 0) = (agentBlkDiag S)⁻¹ *ᵥ x₀ := by
      ext ⟨i, a⟩
      simp [x1, y₀, Matrix.one_mulVec]
    have hmul : agentBlkDiag S *ᵥ Function.uncurry (x1 0) = x₀ := by
      rw [hx1_0, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hxa0 := congrFun (hxa 0) 0
    have hxa1 := congrFun (hxa 1) 0
    have ha0 : (S 0 *ᵥ fun a ↦ Function.uncurry (x1 0) (0, a)) 0 = x₀ (0, 0) := by
      have ha := congrFun hmul (0, 0)
      rwa [agentBlkDiag_mulVec] at ha
    have ha1 : (S 1 *ᵥ fun a ↦ Function.uncurry (x1 0) (1, a)) 0 = x₀ (1, 0) := by
      have ha := congrFun hmul (1, 0)
      rwa [agentBlkDiag_mulVec] at ha
    rw [ha0] at hxa0
    rw [ha1] at hxa1
    simp [x₀] at hxa0 hxa1
    linarith
  have hy_tend := mscDouble_tendsto hG hS hα_pos hdamp hy_deriv hy2_deriv
  exact ⟨hG, hS, ⟨x, hx0_nmem, hx_deriv, hx_tend⟩,
    ⟨α, hα_pos, hdamp, x1, x2, hy0_nmem, hy_deriv, hy2_deriv, hy_tend.1, hy_tend.2.1⟩⟩

/-- **Explicit `Fin 2, d = 2` damping-threshold witness**:
for `G = ⊤ : SimpleGraph (Fin 2)` with `S 0 = A = [[1, 1], [-1, 1]]` (PD) and `S 1 = -A` (ND),
the nonzero complex eigenvalues of `mscTheta G S` are precisely `2 ± 2 * Complex.I`, so:
- `α = 2` satisfies the spectral damping criterion `μ.im ^ 2 < α ^ 2 * μ.re` (`4 < 8`),
- `α = 1` violates the criterion (`4 ≥ 2`). -/
theorem mscDouble_explicit_damping_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun r c ↦ if r = 0 then 1 else if c = 0 then -1 else 1
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then A else -A
    (∀ i : Fin 2, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) ∧
      (∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 →
        μ = 2 + 2 * Complex.I ∨ μ = 2 - 2 * Complex.I) ∧
      (∃ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 ∧ μ ≠ 0) ∧
      (∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < (2 : ℝ) ^ 2 * μ.re) ∧
      ¬ (∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < (1 : ℝ) ^ 2 * μ.re) := by
  intro G A S
  have hA : A.IsStrictlyAccretive := by
    rw [isStrictlyAccretive_iff_dotProduct_real]
    intro x hx
    have hq : x ⬝ᵥ (A *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    rw [hq]
    exact fin2_sq_sum_pos hx
  have hS : ∀ i : Fin 2, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive := fun i ↦ by
    fin_cases i
    · exact Or.inl hA
    · exact Or.inr (by simpa [S] using hA)
  have hchar : ∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 →
      μ = 2 + 2 * Complex.I ∨ μ = 2 - 2 * Complex.I := by
    intro μ hμ hμ0
    have haeval : ((mscTheta G S).map (algebraMap ℝ ℂ)).charpoly.eval μ = 0 := by
      rw [Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hμ
    rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at haeval
    obtain ⟨w, hw_ne, hw_eq⟩ := haeval
    have hMw : (mscTheta G S).map Complex.ofReal *ᵥ w = μ • w := by
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hw_eq
    have hS0 : absMatrix (S 0) = A := absMatrix_of_isStrictlyAccretive hA
    have hS1 : absMatrix (S 1) = A := by
      rw [absMatrix_of_neg_isStrictlyAccretive (by simpa [S] using hA)]
      simp [S]
    have heq_row : ∀ i a, ((mscTheta G S).map Complex.ofReal *ᵥ w) (i, a) = μ * w (i, a) :=
      fun i a ↦ congrFun hMw (i, a)
    have hsum0 : (mscTheta G S).map Complex.ofReal *ᵥ w =
        fun (p : Fin 2 × Fin 2) ↦
          let s := if p.1 = 0 then (1 : ℂ) else -1
          s * (if p.2 = 0 then w (0, 0) + w (0, 1) - (w (1, 0) + w (1, 1))
               else -w (0, 0) + w (0, 1) - (-w (1, 0) + w (1, 1))) := by
      ext ⟨i, a⟩
      have hblock : (fun j : Fin 2 ↦ absMatrix (S j)) = fun _ ↦ A :=
        funext fun j ↦ by rcases fin2_eq_zero_or_one j with rfl | rfl <;> assumption
      have hTheta_mat : (mscTheta G S).map Complex.ofReal =
          (agentBlkDiag fun _ : Fin 2 ↦ A).map Complex.ofReal *
            (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal := by
        have h1 : (mscTheta G S).map Complex.ofReal =
            Complex.ofRealHom.mapMatrix (mscTheta G S) := rfl
        rw [h1, mscTheta_def, hblock, map_mul]
        rfl
      rw [hTheta_mat, ← Matrix.mulVec_mulVec, top_fin2_lapMatrix_kronecker_mulVec_complex]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one a with rfl | rfl <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, A] <;> ring
    have hadd_0 : μ * (w (0, 0) + w (1, 0)) = 0 := by
      have e0 := heq_row 0 0
      have e1 := heq_row 1 0
      rw [hsum0] at e0 e1
      simp only [↓reduceIte, one_ne_zero] at e0 e1
      linear_combination -(e0 + e1)
    have hadd_1 : μ * (w (0, 1) + w (1, 1)) = 0 := by
      have e0 := heq_row 0 1
      have e1 := heq_row 1 1
      rw [hsum0] at e0 e1
      simp only [↓reduceIte, one_ne_zero] at e0 e1
      linear_combination -(e0 + e1)
    have hw10 : w (1, 0) = -w (0, 0) :=
      eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hadd_0).resolve_left hμ0)
    have hw11 : w (1, 1) = -w (0, 1) :=
      eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hadd_1).resolve_left hμ0)
    have eq00 : (μ - 2) * w (0, 0) = 2 * w (0, 1) := by
      have e0 := heq_row 0 0
      rw [hsum0, hw10, hw11] at e0
      simp only [↓reduceIte] at e0
      linear_combination -e0
    have eq01 : (μ - 2) * w (0, 1) = -2 * w (0, 0) := by
      have e1 := heq_row 0 1
      rw [hsum0, hw10, hw11] at e1
      simp only [↓reduceIte, one_ne_zero] at e1
      linear_combination -e1
    have hquad_mul : ((μ - 2) ^ 2 + 4) * w (0, 0) = 0 ∧ ((μ - 2) ^ 2 + 4) * w (0, 1) = 0 := by
      constructor
      · linear_combination (μ - 2) * eq00 + 2 * eq01
      · linear_combination (μ - 2) * eq01 - 2 * eq00
    have hw0_ne : w (0, 0) ≠ 0 ∨ w (0, 1) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hw_ne
      ext ⟨i, a⟩
      fin_cases i <;> fin_cases a <;> simp [hboth.1, hboth.2, hw10, hw11]
    have hpoly : (μ - 2) ^ 2 + 4 = 0 := by
      rcases hw0_ne with h0 | h1
      · exact (mul_eq_zero.mp hquad_mul.1).resolve_right h0
      · exact (mul_eq_zero.mp hquad_mul.2).resolve_right h1
    have hfac : (μ - (2 + 2 * Complex.I)) * (μ - (2 - 2 * Complex.I)) = 0 := by
      linear_combination hpoly - 4 * Complex.I_sq
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hex : ∃ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 ∧ μ ≠ 0 :=
    exists_ne_zero_root_mscTheta (by decide : 0 < 2) SimpleGraph.connected_top hS
  refine ⟨hS, hchar, hex, fun μ hμ hμ0 ↦ ?_, fun hall ↦ ?_⟩
  · rcases hchar μ hμ hμ0 with rfl | rfl <;> norm_num
  · obtain ⟨μ, hμ, hμ0⟩ := hex
    have hlt := hall μ hμ hμ0
    rcases hchar μ hμ hμ0 with rfl | rfl <;> norm_num at hlt

/-- **Section 5.2 Hopf boundary regime witness**:
illustrates the Section 5.2 oscillatory threshold (`α = 1.9724` in the paper, where `N₁` has
purely imaginary nonzero eigenvalues): for `G = ⊤ : SimpleGraph (Fin 2)` and positive definite
`S _ = A = [[2, -2], [2, 2]]`, `mscTheta G S` has nonzero eigenvalues `4 ± 4 * Complex.I`, so at
the critical damping boundary `α = 2 > 0` (`Im(μ)^2 = α^2 * Re(μ)`),
`aeval (-2 * Complex.I) (mscDoubleMatrix G S 2).charpoly = 0` with `(-2 * Complex.I).re = 0` and
`-2 * Complex.I ≠ 0`, whereas for `α = 3 > 2` the strict damping inequality
`μ.im ^ 2 < 3 ^ 2 * μ.re` holds. -/
theorem mscDouble_hopf_boundary_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun r c ↦ if r = 0 then (if c = 0 then 2 else -2) else 2
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A
    (∀ i : Fin 2, (S i).IsStrictlyAccretive) ∧
      (∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 →
        μ = 4 + 4 * Complex.I ∨ μ = 4 - 4 * Complex.I) ∧
      (∃ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 ∧ μ ≠ 0) ∧
      (aeval (-2 * Complex.I) (mscDoubleMatrix G S 2).charpoly = 0 ∧
        (-2 * Complex.I).re = 0 ∧ (-2 * Complex.I : ℂ) ≠ 0) ∧
      (∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < (3 : ℝ) ^ 2 * μ.re) := by
  intro G A S
  have hA : A.IsStrictlyAccretive := by
    rw [isStrictlyAccretive_iff_dotProduct_real]
    intro x hx
    have hq : x ⬝ᵥ (A *ᵥ x) = 2 * (x 0 ^ 2 + x 1 ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    rw [hq]
    have hpos := fin2_sq_sum_pos hx
    linarith
  have hTheta_mulVec : ∀ w : Fin 2 × Fin 2 → ℂ,
      (mscTheta G S).map Complex.ofReal *ᵥ w =
        fun (p : Fin 2 × Fin 2) ↦
          let s := if p.1 = 0 then (1 : ℂ) else -1
          s * (if p.2 = 0 then 2 * (w (0, 0) - w (1, 0)) - 2 * (w (0, 1) - w (1, 1))
               else 2 * (w (0, 0) - w (1, 0)) + 2 * (w (0, 1) - w (1, 1))) := by
    intro w
    ext ⟨i, a⟩
    have hblock : (fun j : Fin 2 ↦ absMatrix (S j)) = fun _ ↦ A :=
      funext fun _ ↦ absMatrix_of_isStrictlyAccretive hA
    have hTheta_mat : (mscTheta G S).map Complex.ofReal =
        (agentBlkDiag fun _ : Fin 2 ↦ A).map Complex.ofReal *
          (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal := by
      have h1 : (mscTheta G S).map Complex.ofReal =
          Complex.ofRealHom.mapMatrix (mscTheta G S) := rfl
      rw [h1, mscTheta_def, hblock, map_mul]
      rfl
    rw [hTheta_mat, ← Matrix.mulVec_mulVec, top_fin2_lapMatrix_kronecker_mulVec_complex]
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one a with rfl | rfl <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, A] <;> ring
  have hchar : ∀ μ : ℂ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 →
      μ = 4 + 4 * Complex.I ∨ μ = 4 - 4 * Complex.I := by
    intro μ hμ hμ0
    have haeval : ((mscTheta G S).map (algebraMap ℝ ℂ)).charpoly.eval μ = 0 := by
      rw [Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hμ
    rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at haeval
    obtain ⟨w, hw_ne, hw_eq⟩ := haeval
    have hMw : (mscTheta G S).map Complex.ofReal *ᵥ w = μ • w := by
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hw_eq
    have heq_row : ∀ i a, ((mscTheta G S).map Complex.ofReal *ᵥ w) (i, a) = μ * w (i, a) :=
      fun i a ↦ congrFun hMw (i, a)
    have hadd_0 : μ * (w (0, 0) + w (1, 0)) = 0 := by
      have e0 := heq_row 0 0
      have e1 := heq_row 1 0
      rw [hTheta_mulVec] at e0 e1
      simp only [↓reduceIte, one_ne_zero] at e0 e1
      linear_combination -(e0 + e1)
    have hadd_1 : μ * (w (0, 1) + w (1, 1)) = 0 := by
      have e0 := heq_row 0 1
      have e1 := heq_row 1 1
      rw [hTheta_mulVec] at e0 e1
      simp only [↓reduceIte, one_ne_zero] at e0 e1
      linear_combination -(e0 + e1)
    have hw10 : w (1, 0) = -w (0, 0) :=
      eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hadd_0).resolve_left hμ0)
    have hw11 : w (1, 1) = -w (0, 1) :=
      eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hadd_1).resolve_left hμ0)
    have eq00 : (μ - 4) * w (0, 0) = -4 * w (0, 1) := by
      have e0 := heq_row 0 0
      rw [hTheta_mulVec, hw10, hw11] at e0
      simp only [↓reduceIte] at e0
      linear_combination -e0
    have eq01 : (μ - 4) * w (0, 1) = 4 * w (0, 0) := by
      have e1 := heq_row 0 1
      rw [hTheta_mulVec, hw10, hw11] at e1
      simp only [↓reduceIte, one_ne_zero] at e1
      linear_combination -e1
    have hquad_mul : ((μ - 4) ^ 2 + 16) * w (0, 0) = 0 ∧ ((μ - 4) ^ 2 + 16) * w (0, 1) = 0 := by
      constructor
      · linear_combination (μ - 4) * eq00 - 4 * eq01
      · linear_combination (μ - 4) * eq01 + 4 * eq00
    have hw0_ne : w (0, 0) ≠ 0 ∨ w (0, 1) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hw_ne
      ext ⟨i, a⟩
      fin_cases i <;> fin_cases a <;> simp [hboth.1, hboth.2, hw10, hw11]
    have hpoly : (μ - 4) ^ 2 + 16 = 0 := by
      rcases hw0_ne with h0 | h1
      · exact (mul_eq_zero.mp hquad_mul.1).resolve_right h0
      · exact (mul_eq_zero.mp hquad_mul.2).resolve_right h1
    have hfac : (μ - (4 + 4 * Complex.I)) * (μ - (4 - 4 * Complex.I)) = 0 := by
      linear_combination hpoly - 16 * Complex.I_sq
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hroot_plus : aeval (4 + 4 * Complex.I) (mscTheta G S).charpoly = 0 := by
    have haeval : ((mscTheta G S).map (algebraMap ℝ ℂ)).charpoly.eval (4 + 4 * Complex.I) = 0 := by
      rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
      let w : Fin 2 × Fin 2 → ℂ := fun p ↦
        (if p.1 = 0 then (1 : ℂ) else -1) * (if p.2 = 0 then (1 : ℂ) else -Complex.I)
      refine ⟨w, fun hw0 ↦ ?_, ?_⟩
      · have h00 := congrFun hw0 (0, 0)
        simp [w] at h00
      · ext ⟨i, a⟩
        have hrow : ((mscTheta G S).map Complex.ofReal *ᵥ w) (i, a) =
            (4 + 4 * Complex.I) * w (i, a) := by
          rw [hTheta_mulVec]
          rcases fin2_eq_zero_or_one i with rfl | rfl <;>
            rcases fin2_eq_zero_or_one a with rfl | rfl <;>
            simp only [w, ↓reduceIte, one_ne_zero]
          · ring
          · linear_combination 4 * Complex.I_sq
          · ring
          · linear_combination -4 * Complex.I_sq
        simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero] using hrow.symm
    rw [Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def] at haeval
    exact haeval
  have hroot_hopf : aeval (-2 * Complex.I) (mscDoubleMatrix G S 2).charpoly = 0 := by
    rw [aeval_charpoly_mscDoubleMatrix_eq_zero_iff]
    refine ⟨4 + 4 * Complex.I, hroot_plus, ?_⟩
    push_cast
    linear_combination 4 * Complex.I_sq
  refine ⟨fun _ ↦ hA, hchar, ⟨4 + 4 * Complex.I, hroot_plus, by simp [Complex.ext_iff]⟩,
    ⟨hroot_hopf, by simp, by simp [Complex.ext_iff]⟩, fun μ hμ hμ0 ↦ ?_⟩
  rcases hchar μ hμ hμ0 with rfl | rfl <;> simp <;> norm_num

/-- **Section 3.1 sign-omission instability witness (`generic-color.tex`, line 164)**:
for `G = ⊤ : SimpleGraph (Fin 2)` with positive definite `S 0 = 1` and negative definite
`S 1 = -2 • 1`, omitting `signDefinite` from `(4)` yields
`x'(t)_i = ∑ j ∈ N_i, (S j x j - S i x i)` which admits an exponentially growing trajectory
`x(t) = exp t • x(0)`. -/
theorem sign_omission_instability_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then 1 else (-2 : ℝ) • 1
    let x : ℝ → Fin 2 → Fin 2 → ℝ := fun t i a ↦
      Real.exp t * (if a = 0 then (if i = 0 then 1 else -1) else 0)
    G.Connected ∧
      (∀ i : Fin 2, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) ∧
      (∀ t : ℝ, ∀ i : Fin 2,
        HasDerivAt (fun s ↦ x s i)
          (∑ j ∈ G.neighborFinset i, (S j *ᵥ x t j - S i *ᵥ x t i)) t) ∧
      Tendsto (fun t : ℝ ↦ x t 0 0) atTop atTop := by
  intro G S x
  have hS0 : (S 0).IsStrictlyAccretive := by
    rw [isStrictlyAccretive_iff_dotProduct_real]
    intro v hv
    have hq : v ⬝ᵥ (S 0 *ᵥ v) = v 0 ^ 2 + v 1 ^ 2 := by
      simp [S, dotProduct, Fin.sum_univ_two, sq]
    rw [hq]
    exact fin2_sq_sum_pos hv
  have hS1 : (-S 1).IsStrictlyAccretive := by
    rw [neg_isStrictlyAccretive_iff_dotProduct_real]
    intro v hv
    have hq : v ⬝ᵥ (S 1 *ᵥ v) = -(2 * (v 0 ^ 2 + v 1 ^ 2)) := by
      simp only [S, one_ne_zero, ↓reduceIte, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
        Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      ring
    rw [hq]
    have hpos := fin2_sq_sum_pos hv
    linarith
  have hN0 : G.neighborFinset 0 = {1} := by decide
  have hN1 : G.neighborFinset 1 = {0} := by decide
  refine ⟨SimpleGraph.connected_top,
    fun i ↦ by fin_cases i <;> [exact Or.inl hS0; exact Or.inr hS1], fun t i ↦ ?_, ?_⟩
  · rw [hasDerivAt_pi]
    intro a
    have hexp : HasDerivAt (fun s ↦ x s i a) (x t i a) t := by
      have hc := (Real.hasDerivAt_exp t).mul_const
        (if a = 0 then (if i = 0 then (1 : ℝ) else -1) else 0)
      simpa [x] using hc
    have hrhs : (∑ j ∈ G.neighborFinset i, (S j *ᵥ x t j - S i *ᵥ x t i)) a = x t i a := by
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · rw [hN0, Finset.sum_singleton]
        rcases fin2_eq_zero_or_one a with rfl | rfl
        · simp [S, x, Matrix.mulVec, dotProduct]; ring
        · simp [S, x, Matrix.mulVec, dotProduct]
      · rw [hN1, Finset.sum_singleton]
        rcases fin2_eq_zero_or_one a with rfl | rfl
        · simp [S, x, Matrix.mulVec, dotProduct]; ring
        · simp [S, x, Matrix.mulVec, dotProduct]
    rwa [hrhs]
  · simpa [x] using Real.tendsto_exp_atTop

end JointWitnesses

/-! ### 3. Compiling Counterexamples for `README.md#formalization-notes` on Genuine Carriers -/

/-- **Erratum 1 counterexample (`generic-color.tex`, line 115, Lemma 1)**:
at `(a, b, c, d) = (-1, 0, 1, 0)`, the inequality `a * b * d + a ^ 2 * c - d ^ 2 = 1 > 0` holds,
yet `s = ⟨1 / 2, Real.sqrt 3 / 2⟩` is a root with positive real part `1 / 2 > 0`, so
`Polynomial.complexQuadratic (-1) 0 1 0` is not Hurwitz stable. -/
theorem erratum1_lemma1_counterexample :
    0 < (-1 : ℝ) * 0 * 0 + (-1 : ℝ) ^ 2 * 1 - 0 ^ 2 ∧
      ∃ s : ℂ, 0 < s.re ∧
        (Polynomial.complexQuadratic (-1) 0 1 0).IsRoot s ∧
        ¬ (Polynomial.complexQuadratic (-1) 0 1 0).IsComplexHurwitz := by
  obtain ⟨_, ⟨hpos, s, hs_re, hs_eq, hnh⟩, _⟩ := ODE.exists_complex_quadratic_witnesses
  refine ⟨hpos, s, hs_re, ?_, hnh⟩
  rwa [Polynomial.isRoot_complexQuadratic_iff]

/-- Asymmetric strictly accretive `2 × 2` scaling matrix `[[1, -3], [3, 1]]` with eigenvalues
`1 ± 3 * I`. -/
def skewAccMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then 1 else -3) else (if c = 0 then 3 else 1)

/-- Definitional unfolding of `skewAccMatrix`. -/
theorem skewAccMatrix_def :
    skewAccMatrix = Matrix.of fun r c : Fin 2 ↦
      if r = 0 then (if c = 0 then (1 : ℝ) else -3) else (if c = 0 then 3 else 1) := by
  rfl

/-- Entrywise evaluation of `skewAccMatrix`. -/
@[simp, grind =]
theorem skewAccMatrix_apply (r c : Fin 2) :
    skewAccMatrix r c =
      if r = 0 then (if c = 0 then (1 : ℝ) else -3) else (if c = 0 then 3 else 1) := by
  rfl

/-- **Erratum 2 counterexample (`generic-color.tex`, line 275, Theorem 2)**:
with connected graph `⊤ : SimpleGraph (Fin 2)`, positive definite scaling matrices
`S _ = skewAccMatrix` (`[[1, -3], [3, 1]]`), and positive damping gain `α = 1`, the explicit
trajectory `w(t) = (exp t * cos (2t), -exp t * sin (2t))`, `x¹(t) = (w(t), -w(t))`,
`x²(t) = (w'(t), -w'(t))` solves the double-integrator MSC law `(12)–(13)` on all of `ℝ` (hence for
`t ≥ 0`), yet grows unbounded at `t = π * k` and therefore fails to converge to any point in
`mscDoubleConsensusSet S`. -/
theorem erratum2_theorem2_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ skewAccMatrix
    let α : ℝ := 1
    G.Connected ∧
      (∀ i : Fin 2, (S i).IsStrictlyAccretive) ∧
      0 < α ∧
      ∃ x1 x2 : ℝ → Fin 2 → Fin 2 → ℝ,
        (∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t) ∧
        (∀ t : ℝ, ∀ i : Fin 2,
          HasDerivAt (fun s ↦ x2 s i) (mscDoubleRHS G S α (x1 t) (x2 t) i) t) ∧
        ∀ p ∈ mscDoubleConsensusSet S,
          ¬ Tendsto (fun t : ℝ ↦ (Function.uncurry (x1 t), Function.uncurry (x2 t)))
              atTop (𝓝 p) := by
  intro G S α
  have hS : skewAccMatrix.IsStrictlyAccretive := by
    rw [isStrictlyAccretive_iff_dotProduct_real]
    intro x hx
    have hq : x ⬝ᵥ (skewAccMatrix *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    exact fin2_sq_sum_pos hx
  have hsign : signDefinite skewAccMatrix = 1 :=
    signDefinite_of_isStrictlyAccretive hS
  let w0 : ℝ → ℝ := fun t ↦ Real.exp t * Real.cos (2 * t)
  let w1 : ℝ → ℝ := fun t ↦ -Real.exp t * Real.sin (2 * t)
  let w0' : ℝ → ℝ := fun t ↦ Real.exp t * (Real.cos (2 * t) - 2 * Real.sin (2 * t))
  let w1' : ℝ → ℝ := fun t ↦ Real.exp t * (-Real.sin (2 * t) - 2 * Real.cos (2 * t))
  let x1 : ℝ → Fin 2 → Fin 2 → ℝ := fun t i a ↦
    (if i = 0 then 1 else -1) * (if a = 0 then w0 t else w1 t)
  let x2 : ℝ → Fin 2 → Fin 2 → ℝ := fun t i a ↦
    (if i = 0 then 1 else -1) * (if a = 0 then w0' t else w1' t)
  have h2t : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := fun t ↦ by
    have h := (hasDerivAt_id t).const_mul (2 : ℝ)
    rwa [mul_one] at h
  have hw0_deriv : ∀ t : ℝ, HasDerivAt w0 (w0' t) t := fun t ↦ by
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
      (Real.hasDerivAt_cos (2 * t)).comp t (h2t t)
    refine ((Real.hasDerivAt_exp t).mul hcos).congr_deriv ?_
    dsimp only [w0']
    ring
  have hw1_deriv : ∀ t : ℝ, HasDerivAt w1 (w1' t) t := fun t ↦ by
    have hneg_exp : HasDerivAt (fun s : ℝ ↦ -Real.exp s) (-Real.exp t) t :=
      (Real.hasDerivAt_exp t).neg
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
      (Real.hasDerivAt_sin (2 * t)).comp t (h2t t)
    refine (hneg_exp.mul hsin).congr_deriv ?_
    dsimp only [w1']
    ring
  have hw0'_deriv : ∀ t : ℝ, HasDerivAt w0'
      (Real.exp t * (-3 * Real.cos (2 * t) - 4 * Real.sin (2 * t))) t := fun t ↦ by
    have hcos : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
      (Real.hasDerivAt_cos (2 * t)).comp t (h2t t)
    have hsin : HasDerivAt (fun s ↦ 2 * Real.sin (2 * s)) (2 * (Real.cos (2 * t) * 2)) t :=
      ((Real.hasDerivAt_sin (2 * t)).comp t (h2t t)).const_mul 2
    refine ((Real.hasDerivAt_exp t).mul (hcos.sub hsin)).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    ring
  have hw1'_deriv : ∀ t : ℝ, HasDerivAt w1'
      (Real.exp t * (3 * Real.sin (2 * t) - 4 * Real.cos (2 * t))) t := fun t ↦ by
    have hsin : HasDerivAt (fun s ↦ -Real.sin (2 * s)) (-(Real.cos (2 * t) * 2)) t :=
      ((Real.hasDerivAt_sin (2 * t)).comp t (h2t t)).neg
    have hcos : HasDerivAt (fun s ↦ 2 * Real.cos (2 * s)) (2 * (-Real.sin (2 * t) * 2)) t :=
      ((Real.hasDerivAt_cos (2 * t)).comp t (h2t t)).const_mul 2
    refine ((Real.hasDerivAt_exp t).mul (hsin.sub hcos)).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    ring
  have hN0 : G.neighborFinset 0 = {1} := by decide
  have hN1 : G.neighborFinset 1 = {0} := by decide
  refine ⟨SimpleGraph.connected_top, fun _ ↦ hS, one_pos, x1, x2, ?_, ?_, ?_⟩
  · intro t i
    rw [hasDerivAt_pi]
    intro a
    fin_cases a
    · simpa [x1, x2] using (hw0_deriv t).const_mul (if i = 0 then (1 : ℝ) else -1)
    · simpa [x1, x2] using (hw1_deriv t).const_mul (if i = 0 then (1 : ℝ) else -1)
  · intro t i
    rw [hasDerivAt_pi]
    intro a
    have hrhs_eq : mscDoubleRHS G S α (x1 t) (x2 t) i a =
        (if i = 0 then 1 else -1) *
          (if a = 0 then Real.exp t * (-3 * Real.cos (2 * t) - 4 * Real.sin (2 * t))
           else Real.exp t * (3 * Real.sin (2 * t) - 4 * Real.cos (2 * t))) := by
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · rw [mscDoubleRHS_apply, hN0, Finset.sum_singleton]
        rcases fin2_eq_zero_or_one a with rfl | rfl <;>
          simp [S, hsign, x1, x2, w0, w1, w0', w1', α, Matrix.mulVec, dotProduct] <;>
          ring
      · rw [mscDoubleRHS_apply, hN1, Finset.sum_singleton]
        rcases fin2_eq_zero_or_one a with rfl | rfl <;>
          simp [S, hsign, x1, x2, w0, w1, w0', w1', α, Matrix.mulVec, dotProduct] <;>
          ring
    rw [hrhs_eq]
    fin_cases a
    · simpa [x2] using (hw0'_deriv t).const_mul (if i = 0 then (1 : ℝ) else -1)
    · simpa [x2] using (hw1'_deriv t).const_mul (if i = 0 then (1 : ℝ) else -1)
  · intro p _ htend
    have hcomp : Tendsto (fun t : ℝ ↦ x1 t 0 0) atTop (𝓝 (p.1 (0, 0))) := by
      have hp1 := (continuous_fst.tendsto p).comp htend
      exact ((continuous_apply (0, 0)).tendsto p.1).comp hp1
    have hseq : Tendsto (fun k : ℕ ↦ x1 (Real.pi * k) 0 0) atTop (𝓝 (p.1 (0, 0))) :=
      hcomp.comp (tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos)
    have heval : (fun k : ℕ ↦ x1 (Real.pi * k) 0 0) = fun k : ℕ ↦ Real.exp (Real.pi * k) := by
      ext k
      have harg : (2 : ℝ) * (Real.pi * k) = (k : ℝ) * (2 * Real.pi) := by ring
      have hcos : Real.cos (2 * (Real.pi * k)) = 1 := by
        rw [harg, Real.cos_nat_mul_two_pi]
      simp [x1, w0, hcos]
    rw [heval] at hseq
    have hexp_top : Tendsto (fun k : ℕ ↦ Real.exp (Real.pi * k)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos)
    exact not_tendsto_nhds_of_tendsto_atTop hexp_top (p.1 (0, 0)) hseq

/-- **Erratum 3 impossibility theorem (`generic-color.tex`, line 405, Section 5.1)**:
no rotation matrix `R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ` can be negative definite
(`(-R).IsStrictlyAccretive`), because `R` has odd dimension `3` and determinant `+1`, forcing
`det (R - 1) = 0` and hence a nonzero fixed axis `R *ᵥ v = v` on which
`v ⬝ᵥ ((-R) *ᵥ v) = -(v ⬝ᵥ v) < 0` (contradicting strict accretivity of `-R`). -/
theorem erratum3_so3_not_negDef {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ¬ (-R).IsStrictlyAccretive := by
  intro hneg
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hR
  have hmul : Rᵀ * (R - 1) = -(R - 1)ᵀ := by
    rw [Matrix.mul_sub, hR.1, Matrix.mul_one, Matrix.transpose_sub, Matrix.transpose_one,
      neg_sub]
  have hdet_eq := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, hR.2, one_mul, Matrix.det_neg,
    Matrix.det_transpose, Fintype.card_fin] at hdet_eq
  have hdet_zero : (R - 1).det = 0 := by linarith
  obtain ⟨v, hv_ne, hv_eq⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := R - 1)).mpr hdet_zero
  have hRv : R *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq
  have hpos := (neg_isStrictlyAccretive_iff_dotProduct_real.mp hneg) v hv_ne
  rw [hRv] at hpos
  have hv_sq_pos : 0 < v ⬝ᵥ v := by
    have hsum : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    rw [hsum]
    exact fin3_sq_sum_pos hv_ne
  linarith

/-- Sharp contrast for Erratum 3: `-1` is negative definite in `Matrix.orthogonalGroup (Fin 3) ℝ`,
yet lies outside `Matrix.specialOrthogonalGroup (Fin 3) ℝ` since `det (-1) = -1 ≠ 1`. -/
theorem neg_one_mem_orthogonalGroup_fin3 :
    (-1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      (-(-1 : Matrix (Fin 3) (Fin 3) ℝ)).IsStrictlyAccretive ∧
      (-1 : Matrix (Fin 3) (Fin 3) ℝ) ∉ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    simp
  · rw [neg_neg, isStrictlyAccretive_iff_dotProduct_real]
    intro x hx
    have hsum : x ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp [Matrix.one_mulVec, dotProduct, Fin.sum_univ_three, sq]
    rw [hsum]
    exact fin3_sq_sum_pos hx
  · intro hso
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.det_neg, Matrix.det_one,
      Fintype.card_fin] at hso
    norm_num at hso

end Papers.arxiv_2204_10723
