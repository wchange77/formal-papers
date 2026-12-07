module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew J. H. Wright, "Enhancing Neural Network Differential Equation Solvers", arXiv:2301.13146
(v1), https://arxiv.org/abs/2301.13146. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2301_13146.StochasticGalerkin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Poisson Equation Benchmarks and Discrete Relative Error Evaluation

Formalization under standard Lean axioms of Section 4 (Results) of Matthew J. H. Wright,
*Enhancing Neural Network Differential Equation Solvers* (`arXiv:2301.13146v1`):

1. **Discrete relative error**: the finite-grid squared relative error
   `∑ x ∈ S, (φ x - N x) ^ 2 / ∑ x ∈ S, (φ x) ^ 2`, together with nonnegativity, self-vanishing,
   and exact-agreement characterization when `φ` does not vanish identically on `S`.
2. **Hypercube domain `[-π, π]^d`**: `Papers.«arxiv-2301.13146».piBox`, its compactness,
   closedness, interior `(-π, π)^d`, and boundary characterization.
3. **Coordinate Laplacian formula**: `Papers.«arxiv-2301.13146».laplacian_eq_sum_deriv_deriv`
   expressing `Δ φ x` for `C²` functions on `EuclideanSpace ℝ (Fin d)` as the sum of second
   directional derivatives along standard coordinate lines
   `t ↦ φ (x + t • EuclideanSpace.single i 1)`.
4. **3D and 2D Dirichlet Poisson benchmarks**: exact verification, classical solution
   certificates (`IsDirichletPoissonSolution`), uniqueness via `eqOn_of_isDirichletPoissonSolution`,
   and zero `dgmObjective` for the 3D benchmark (`\label{phi1}`, `\label{p1}`), the 2D oscillatory
   benchmark (`\label{phi2}`, `\label{p2}` — including disproof of the literal printed forcing
   term alongside both repaired and literal exact solutions), and the 2D mixed
   polynomial-trigonometric benchmark (`\label{phi3}`, `\label{p3}`).

## Main declarations

* `Papers.«arxiv-2301.13146».discreteRelativeError`,
  `Papers.«arxiv-2301.13146».discreteRelativeError_def`,
  `Papers.«arxiv-2301.13146».sum_sq_pos_of_exists_ne_zero`,
  `Papers.«arxiv-2301.13146».discreteRelativeError_nonneg`,
  `Papers.«arxiv-2301.13146».discreteRelativeError_self`,
  `Papers.«arxiv-2301.13146».discreteRelativeError_eq_zero_iff`:
  finite-grid squared relative error metric and guarded vanishing characterization.
* `Papers.«arxiv-2301.13146».piBox`, `Papers.«arxiv-2301.13146».piBox_def`,
  `Papers.«arxiv-2301.13146».mem_piBox_iff`, `Papers.«arxiv-2301.13146».isCompact_piBox`,
  `Papers.«arxiv-2301.13146».isClosed_piBox`, `Papers.«arxiv-2301.13146».zero_mem_piBox`,
  `Papers.«arxiv-2301.13146».interior_piBox`, `Papers.«arxiv-2301.13146».mem_frontier_piBox_iff`:
  compact hypercube domain `[-π, π]^d` and its topological boundary.
* `Papers.«arxiv-2301.13146».laplacian_eq_sum_deriv_deriv`: coordinate directional
  second-derivative formula for the Euclidean Laplacian of a `C²` function.
* `Papers.«arxiv-2301.13146».poisson3DSol`, `Papers.«arxiv-2301.13146».poisson3DSol_def`,
  `Papers.«arxiv-2301.13146».poisson3DRhs`, `Papers.«arxiv-2301.13146».poisson3DRhs_def`,
  `Papers.«arxiv-2301.13146».contDiff_poisson3DSol`,
  `Papers.«arxiv-2301.13146».laplacian_poisson3DSol`,
  `Papers.«arxiv-2301.13146».poisson3DSol_eq_zero_of_mem_frontier`,
  `Papers.«arxiv-2301.13146».isDirichletPoissonSolution_poisson3DSol`,
  `Papers.«arxiv-2301.13146».unique_isDirichletPoissonSolution_poisson3DSol`,
  `Papers.«arxiv-2301.13146».dgmObjective_poisson3DSol_eq_zero`: 3D Dirichlet Poisson benchmark.
* `Papers.«arxiv-2301.13146».poisson2DOscSol`, `Papers.«arxiv-2301.13146».poisson2DOscSol_def`,
  `Papers.«arxiv-2301.13146».poisson2DOscPrintedRhs`,
  `Papers.«arxiv-2301.13146».poisson2DOscPrintedRhs_def`,
  `Papers.«arxiv-2301.13146».poisson2DOscRepairedRhs`,
  `Papers.«arxiv-2301.13146».poisson2DOscRepairedRhs_def`,
  `Papers.«arxiv-2301.13146».poisson2DOscPrintedSol`,
  `Papers.«arxiv-2301.13146».poisson2DOscPrintedSol_def`,
  `Papers.«arxiv-2301.13146».contDiff_poisson2DOscSol`,
  `Papers.«arxiv-2301.13146».laplacian_poisson2DOscSol`,
  `Papers.«arxiv-2301.13146».not_isDirichletPoissonSolution_poisson2DOscSol_printed`,
  `Papers.«arxiv-2301.13146».isDirichletPoissonSolution_poisson2DOscSol`,
  `Papers.«arxiv-2301.13146».unique_isDirichletPoissonSolution_poisson2DOscSol`,
  `Papers.«arxiv-2301.13146».contDiff_poisson2DOscPrintedSol`,
  `Papers.«arxiv-2301.13146».laplacian_poisson2DOscPrintedSol`,
  `Papers.«arxiv-2301.13146».isDirichletPoissonSolution_poisson2DOscPrintedSol`,
  `Papers.«arxiv-2301.13146».unique_isDirichletPoissonSolution_poisson2DOscPrintedSol`:
  2D oscillatory Poisson benchmark, source discrepancy witness, repaired solution, and literal
  printed solution.
* `Papers.«arxiv-2301.13146».poisson2DWavySol`, `Papers.«arxiv-2301.13146».poisson2DWavySol_def`,
  `Papers.«arxiv-2301.13146».poisson2DWavyRhs`, `Papers.«arxiv-2301.13146».poisson2DWavyRhs_def`,
  `Papers.«arxiv-2301.13146».contDiff_poisson2DWavySol`,
  `Papers.«arxiv-2301.13146».laplacian_poisson2DWavySol`,
  `Papers.«arxiv-2301.13146».poisson2DWavySol_eq_zero_of_mem_frontier`,
  `Papers.«arxiv-2301.13146».isDirichletPoissonSolution_poisson2DWavySol`,
  `Papers.«arxiv-2301.13146».unique_isDirichletPoissonSolution_poisson2DWavySol`,
  `Papers.«arxiv-2301.13146».witness_discreteRelativeError_benchmark`:
  2D mixed polynomial-trigonometric Dirichlet Poisson benchmark and discrete relative error
  witness.

## Source correspondence

* `main.tex` (`arXiv:2301.13146v1`, Section 4):
  - Relative error display (lines 455–461): `discreteRelativeError`,
    `sum_sq_pos_of_exists_ne_zero`, `discreteRelativeError_nonneg`, `discreteRelativeError_self`,
    `discreteRelativeError_eq_zero_iff`.
  - Section 4.1 (`\label{phi1}`, `\label{p1}`, lines 467–483): `piBox`, `poisson3DSol`,
    `poisson3DRhs`, `laplacian_poisson3DSol`, `poisson3DSol_eq_zero_of_mem_frontier`,
    `isDirichletPoissonSolution_poisson3DSol`, `unique_isDirichletPoissonSolution_poisson3DSol`,
    `dgmObjective_poisson3DSol_eq_zero`.
  - Section 4.2(i) (`\label{phi2}`, `\label{p2}`, lines 510–526): `poisson2DOscSol`,
    `poisson2DOscPrintedRhs`, `poisson2DOscRepairedRhs`, `poisson2DOscPrintedSol`,
    `laplacian_poisson2DOscSol`, `not_isDirichletPoissonSolution_poisson2DOscSol_printed`,
    `isDirichletPoissonSolution_poisson2DOscSol`,
    `unique_isDirichletPoissonSolution_poisson2DOscSol`, `laplacian_poisson2DOscPrintedSol`,
    `isDirichletPoissonSolution_poisson2DOscPrintedSol`,
    `unique_isDirichletPoissonSolution_poisson2DOscPrintedSol`.
  - Section 4.2(ii) (`\label{phi3}`, `\label{p3}`, lines 555–570): `poisson2DWavySol`,
    `poisson2DWavyRhs`, `laplacian_poisson2DWavySol`,
    `poisson2DWavySol_eq_zero_of_mem_frontier`, `isDirichletPoissonSolution_poisson2DWavySol`,
    `unique_isDirichletPoissonSolution_poisson2DWavySol`.
-/

public section
noncomputable section

open scoped ContDiff Laplacian InnerProductSpace

namespace Papers.arxiv_2301_13146

/-! ### Discrete relative error metric -/

section RelativeError

/-- Discrete squared relative error `(∑ x ∈ S, (φ x - N x) ^ 2) / ∑ x ∈ S, (φ x) ^ 2` of an
approximation `N` against a reference function `φ` over a finite evaluation set `S`. -/
def discreteRelativeError {X : Type*} (S : Finset X) (φ N : X → ℝ) : ℝ :=
  (∑ x ∈ S, (φ x - N x) ^ 2) / ∑ x ∈ S, (φ x) ^ 2

/-- Definitional equation for `Papers.«arxiv-2301.13146».discreteRelativeError`. -/
theorem discreteRelativeError_def {X : Type*} (S : Finset X) (φ N : X → ℝ) :
    discreteRelativeError S φ N = (∑ x ∈ S, (φ x - N x) ^ 2) / ∑ x ∈ S, (φ x) ^ 2 := by
  rfl

/-- If `φ` is nonzero at some point of `S`, then `∑ x ∈ S, (φ x) ^ 2` is strictly positive. -/
theorem sum_sq_pos_of_exists_ne_zero {X : Type*} {S : Finset X} {φ : X → ℝ}
    (h : ∃ x ∈ S, φ x ≠ 0) : 0 < ∑ x ∈ S, (φ x) ^ 2 := by
  rcases h with ⟨x, hxS, hxne⟩
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hxne)
    (Finset.single_le_sum (fun y _ ↦ sq_nonneg (φ y)) hxS)

/-- The discrete squared relative error is always nonnegative. -/
theorem discreteRelativeError_nonneg {X : Type*} (S : Finset X) (φ N : X → ℝ) :
    0 ≤ discreteRelativeError S φ N := by
  rw [discreteRelativeError_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The discrete squared relative error between any function `φ` and itself on `S` vanishes. -/
@[simp, grind =] theorem discreteRelativeError_self {X : Type*} (S : Finset X) (φ : X → ℝ) :
    discreteRelativeError S φ φ = 0 := by
  simp [discreteRelativeError_def]

/-- When `φ` is not identically zero on `S`, `discreteRelativeError S φ N = 0` holds if and only if
`N` agrees with `φ` at every point of `S`. -/
theorem discreteRelativeError_eq_zero_iff {X : Type*} {S : Finset X} {φ N : X → ℝ}
    (hφ : ∃ x ∈ S, φ x ≠ 0) :
    discreteRelativeError S φ N = 0 ↔ ∀ x ∈ S, N x = φ x := by
  have hpos : 0 < ∑ x ∈ S, (φ x) ^ 2 := sum_sq_pos_of_exists_ne_zero hφ
  rw [discreteRelativeError_def, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h x hx ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp (h x hx))).symm, fun h x hx ↦ ?_⟩
  simp [h x hx]

end RelativeError

/-! ### Compact hypercube domain `[-π, π]^d` -/

section PiBox

/-- Closed hypercube `[-π, π]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def piBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-Real.pi) Real.pi}

/-- Definitional equation for `Papers.«arxiv-2301.13146».piBox`. -/
theorem piBox_def (d : ℕ) :
    piBox d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-Real.pi) Real.pi} :=
  by rfl

@[simp, grind =] theorem mem_piBox_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ piBox d ↔ ∀ i : Fin d, -Real.pi ≤ x.ofLp i ∧ x.ofLp i ≤ Real.pi := by
  simp [piBox_def]

/-- The hypercube `[-π, π]^d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_piBox (d : ℕ) : IsCompact (piBox d) := by
  have himg : (EuclideanSpace.equiv (Fin d) ℝ).symm ''
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) = piBox d := by
    ext x
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, piBox_def,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i
    · intro hx
      refine ⟨x.ofLp, hx, ?_⟩
      simp
  rw [← himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- The hypercube `[-π, π]^d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_piBox (d : ℕ) : IsClosed (piBox d) :=
  (isCompact_piBox d).isClosed

/-- The origin belongs to `piBox d`. -/
theorem zero_mem_piBox (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ piBox d := by
  intro i
  simp [Real.pi_nonneg]

/-- The topological interior of `piBox d` consists of points whose coordinates all lie strictly
between `-π` and `π`. -/
theorem interior_piBox (d : ℕ) :
    interior (piBox d) = {x | ∀ i : Fin d, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have hpre : piBox d = e ⁻¹' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) := by
    ext x
    simp only [piBox_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    rfl
  rw [hpre, ← e.preimage_interior, interior_pi_set Set.finite_univ]
  ext x
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, interior_Icc,
    Set.mem_ofPred_eq]
  rfl

/-- A point belongs to the frontier of `piBox d` if and only if it belongs to `piBox d` and at
least one coordinate equals `-π` or `π`. -/
theorem mem_frontier_piBox_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ frontier (piBox d) ↔
      x ∈ piBox d ∧ ∃ i : Fin d, x.ofLp i = -Real.pi ∨ x.ofLp i = Real.pi := by
  rw [(isClosed_piBox d).frontier_eq, Set.mem_sdiff, interior_piBox]
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_forall, not_and, not_lt]
  constructor
  · rintro ⟨hx, i, hi⟩
    refine ⟨hx, i, ?_⟩
    have hbox := hx i
    by_cases hle : x.ofLp i ≤ -Real.pi
    · exact Or.inl (le_antisymm hle hbox.1)
    · exact Or.inr (le_antisymm hbox.2 (hi (lt_of_not_ge hle)))
  · rintro ⟨hx, i, h | h⟩
    · refine ⟨hx, i, fun hlt ↦ ?_⟩
      linarith
    · refine ⟨hx, i, fun _ ↦ ?_⟩
      linarith

end PiBox

/-! ### Coordinate directional second-derivative formula for the Laplacian -/

section CoordinateLaplacian

/-- For any `C²` function `φ : EuclideanSpace ℝ (Fin d) → ℝ`, the Euclidean Laplacian `Δ φ x`
equals the sum of the second one-dimensional derivatives along the standard coordinate lines
`t ↦ φ (x + t • EuclideanSpace.single i 1)` at `t = 0`. -/
theorem laplacian_eq_sum_deriv_deriv {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ φ x = ∑ i : Fin d, deriv (deriv (fun t : ℝ ↦ φ (x + t • EuclideanSpace.single i 1))) 0 := by
  have hφ' : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) (hφ' x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply]
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • v
  have hγ : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    have h := ((hasDerivAt_id t).smul_const v).const_add x
    simpa [γ] using h
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hderiv1 : deriv (fun t : ℝ ↦ φ (γ t)) = fun t ↦ fderiv ℝ φ (γ t) v := by
    funext t
    exact ((hφd (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  have hg : DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y v) x :=
    (hφ' x).clm_apply (differentiableAt_const v)
  have hg0 : HasFDerivAt (fun y ↦ fderiv ℝ φ y v) (fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x) (γ 0) := by
    simpa [γ] using hg.hasFDerivAt
  have hderiv2 : HasDerivAt (fun t ↦ fderiv ℝ φ (γ t) v)
      (fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x v) 0 :=
    hg0.comp_hasDerivAt 0 (hγ 0)
  rw [hderiv1, hderiv2.deriv]

private lemma contDiff_ofLp {d : ℕ} {k : WithTop ℕ∞} (i : Fin d) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma deriv_deriv_sin_add_mul (a b c : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.sin (a * (b + t)) * c)) 0 = -(a ^ 2) * Real.sin (a * b) * c := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin (a * (b + s)) * c)
      (Real.cos (a * (b + t)) * a * c) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a * (b + s)) a t := by
      simpa using ((hasDerivAt_id t).const_add b).const_mul a
    exact (hlin.sin).mul_const c
  have heq : deriv (fun s : ℝ ↦ Real.sin (a * (b + s)) * c) =
      fun t ↦ Real.cos (a * (b + t)) * a * c := funext fun t ↦ (h1 t).deriv
  have h2 : HasDerivAt (fun t ↦ Real.cos (a * (b + t)) * a * c)
      ((-Real.sin (a * (b + 0)) * a) * a * c) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ a * (b + t)) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add b).const_mul a
    exact ((hlin.cos).mul_const a).mul_const c
  rw [heq, h2.deriv, add_zero, pow_two]
  ring

private lemma deriv_deriv_mul_sin_add (a b c : ℝ) :
    deriv (deriv (fun t : ℝ ↦ c * Real.sin (a * (b + t)))) 0 = -(a ^ 2) * c * Real.sin (a * b) := by
  have hfun : (fun t : ℝ ↦ c * Real.sin (a * (b + t))) =
      fun t : ℝ ↦ Real.sin (a * (b + t)) * c := funext fun t ↦ mul_comm _ _
  rw [hfun, deriv_deriv_sin_add_mul]
  ring

private lemma deriv_deriv_sub_sq_mul (a b c : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (a - (b + t) ^ 2) * c)) 0 = -2 * c := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (a - (b + s) ^ 2) * c)
      (-(2 * (b + t) ^ 1 * 1) * c) t := fun t ↦ by
    have hadd : HasDerivAt (fun s : ℝ ↦ b + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add b
    exact ((hadd.pow 2).const_sub a).mul_const c
  have heq : deriv (fun s : ℝ ↦ (a - (b + s) ^ 2) * c) = fun t ↦ -(2 * (b + t)) * c := by
    funext t
    rw [(h1 t).deriv]
    simp
  have h2 : HasDerivAt (fun t ↦ -(2 * (b + t)) * c) (-2 * c) 0 := by
    have hadd : HasDerivAt (fun t : ℝ ↦ b + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add b
    simpa using ((hadd.const_mul 2).neg).mul_const c
  rw [heq, h2.deriv]

private lemma sin_int_mul_pi_or_neg (k : ℤ) {r : ℝ} (hr : r = -Real.pi ∨ r = Real.pi) :
    Real.sin ((k : ℝ) * r) = 0 := by
  rcases hr with rfl | rfl
  · have heq : (k : ℝ) * -Real.pi = ((-k : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [heq]
    exact Real.sin_int_mul_pi (-k)
  · exact Real.sin_int_mul_pi k

end CoordinateLaplacian

/-! ### Section 4.1 — 3D Poisson's equation -/

section Poisson3D

/-- Exact solution `φ(x, y, z) = sin(5x) sin(5y) sin(5z)` for the 3D Dirichlet Poisson
benchmark on `[-π, π]³`. -/
def poisson3DSol (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sin (5 * x.ofLp 0) * Real.sin (5 * x.ofLp 1) * Real.sin (5 * x.ofLp 2)

/-- Definitional equation for `Papers.«arxiv-2301.13146».poisson3DSol`. -/
theorem poisson3DSol_def (x : EuclideanSpace ℝ (Fin 3)) :
    poisson3DSol x =
      Real.sin (5 * x.ofLp 0) * Real.sin (5 * x.ofLp 1) * Real.sin (5 * x.ofLp 2) := by
  rfl

/-- Forcing term `f(x, y, z) = -75 sin(5x) sin(5y) sin(5z)` for the 3D Dirichlet Poisson
benchmark on `[-π, π]³`. -/
def poisson3DRhs (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -75 * Real.sin (5 * x.ofLp 0) * Real.sin (5 * x.ofLp 1) * Real.sin (5 * x.ofLp 2)

/-- Definitional equation for `Papers.«arxiv-2301.13146».poisson3DRhs`. -/
theorem poisson3DRhs_def (x : EuclideanSpace ℝ (Fin 3)) :
    poisson3DRhs x =
      -75 * Real.sin (5 * x.ofLp 0) * Real.sin (5 * x.ofLp 1) * Real.sin (5 * x.ofLp 2) := by
  rfl

/-- `poisson3DSol` is smooth of arbitrary order `k`. -/
theorem contDiff_poisson3DSol {k : WithTop ℕ∞} : ContDiff ℝ k poisson3DSol := by
  have hcomp : ∀ i : Fin 3, ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Real.sin (5 * x.ofLp i)) :=
    fun i ↦ Real.contDiff_sin.comp (contDiff_const.mul (contDiff_ofLp i))
  rw [show poisson3DSol = fun x ↦
      Real.sin (5 * x.ofLp 0) * Real.sin (5 * x.ofLp 1) * Real.sin (5 * x.ofLp 2) from
    funext poisson3DSol_def]
  exact ((hcomp 0).mul (hcomp 1)).mul (hcomp 2)

/-- The Euclidean Laplacian of `poisson3DSol` equals `poisson3DRhs` everywhere on `ℝ³`. -/
@[simp] theorem laplacian_poisson3DSol (x : EuclideanSpace ℝ (Fin 3)) :
    Δ poisson3DSol x = poisson3DRhs x := by
  rw [laplacian_eq_sum_deriv_deriv (contDiff_poisson3DSol (k := 2)) x, Fin.sum_univ_three]
  have h0 : (fun t : ℝ ↦ poisson3DSol (x + t • EuclideanSpace.single 0 1)) =
      fun t ↦ Real.sin (5 * (x.ofLp 0 + t)) *
        (Real.sin (5 * x.ofLp 1) * Real.sin (5 * x.ofLp 2)) := by
    funext t
    simp [poisson3DSol_def, mul_assoc]
  have h1 : (fun t : ℝ ↦ poisson3DSol (x + t • EuclideanSpace.single 1 1)) =
      fun t ↦ Real.sin (5 * (x.ofLp 1 + t)) *
        (Real.sin (5 * x.ofLp 0) * Real.sin (5 * x.ofLp 2)) := by
    funext t
    simp [poisson3DSol_def]
    ring
  have h2 : (fun t : ℝ ↦ poisson3DSol (x + t • EuclideanSpace.single 2 1)) =
      fun t ↦ Real.sin (5 * (x.ofLp 2 + t)) *
        (Real.sin (5 * x.ofLp 0) * Real.sin (5 * x.ofLp 1)) := by
    funext t
    simp [poisson3DSol_def]
    ring
  rw [h0, h1, h2, deriv_deriv_sin_add_mul, deriv_deriv_sin_add_mul, deriv_deriv_sin_add_mul,
    poisson3DRhs_def]
  ring

/-- `poisson3DSol` vanishes on the boundary `frontier (piBox 3)` of `[-π, π]³`. -/
theorem poisson3DSol_eq_zero_of_mem_frontier {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (piBox 3)) : poisson3DSol x = 0 := by
  rcases mem_frontier_piBox_iff.mp hx with ⟨_, i, hi⟩
  rw [poisson3DSol_def]
  fin_cases i <;> dsimp at hi
  · rw [show (5 : ℝ) * x.ofLp 0 = ((5 : ℤ) : ℝ) * x.ofLp 0 by norm_num,
      sin_int_mul_pi_or_neg 5 hi, zero_mul, zero_mul]
  · rw [show (5 : ℝ) * x.ofLp 1 = ((5 : ℤ) : ℝ) * x.ofLp 1 by norm_num,
      sin_int_mul_pi_or_neg 5 hi, mul_zero, zero_mul]
  · rw [show (5 : ℝ) * x.ofLp 2 = ((5 : ℤ) : ℝ) * x.ofLp 2 by norm_num,
      sin_int_mul_pi_or_neg 5 hi, mul_zero]

/-- `poisson3DSol` is a classical Dirichlet Poisson solution on `piBox 3` for `poisson3DRhs`. -/
theorem isDirichletPoissonSolution_poisson3DSol :
    IsDirichletPoissonSolution (piBox 3) poisson3DRhs 0 poisson3DSol :=
  IsDirichletPoissonSolution.of_contDiff contDiff_poisson3DSol
    (fun x _ ↦ laplacian_poisson3DSol x) fun _ hx ↦ poisson3DSol_eq_zero_of_mem_frontier hx

/-- Any classical Dirichlet Poisson solution on `piBox 3` with forcing `poisson3DRhs` and zero
boundary data coincides with `poisson3DSol` on `piBox 3`. -/
theorem unique_isDirichletPoissonSolution_poisson3DSol {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : IsDirichletPoissonSolution (piBox 3) poisson3DRhs 0 φ) :
    Set.EqOn φ poisson3DSol (piBox 3) :=
  eqOn_of_isDirichletPoissonSolution (isCompact_piBox 3) hφ isDirichletPoissonSolution_poisson3DSol

/-- The Deep Galerkin population objective vanishes at `poisson3DSol` for any interior and
boundary measures `ν₁` and `ν₂`. -/
theorem dgmObjective_poisson3DSol_eq_zero
    (ν₁ ν₂ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))) :
    dgmObjective (piBox 3) poisson3DRhs 0 ν₁ ν₂ poisson3DSol = 0 :=
  dgmObjective_eq_zero_of_exact ν₁ ν₂ (fun x _ ↦ laplacian_poisson3DSol x)
    fun _ hx ↦ poisson3DSol_eq_zero_of_mem_frontier hx

end Poisson3D

/-! ### Section 4.2(i) — 2D oscillatory Poisson's equation and source discrepancy -/

section Poisson2DOsc

/-- Oscillatory candidate solution `φ(x, y) = sin(20x) sin(20y)` for the 2D oscillatory
benchmark on `[-π, π]²`. -/
def poisson2DOscSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (20 * x.ofLp 0) * Real.sin (20 * x.ofLp 1)

/-- Definitional equation for `Papers.«arxiv-2301.13146».poisson2DOscSol`. -/
theorem poisson2DOscSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    poisson2DOscSol x = Real.sin (20 * x.ofLp 0) * Real.sin (20 * x.ofLp 1) := by
  rfl

/-- Oscillatory 2D forcing term `-800 sin(5x) sin(5y)` on `EuclideanSpace ℝ (Fin 2)`. -/
def poisson2DOscPrintedRhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -800 * Real.sin (5 * x.ofLp 0) * Real.sin (5 * x.ofLp 1)

/-- Definitional equation for `Papers.«arxiv-2301.13146».poisson2DOscPrintedRhs`. -/
theorem poisson2DOscPrintedRhs_def (x : EuclideanSpace ℝ (Fin 2)) :
    poisson2DOscPrintedRhs x = -800 * Real.sin (5 * x.ofLp 0) * Real.sin (5 * x.ofLp 1) := by
  rfl

/-- Repaired forcing term `-800 sin(20x) sin(20y)` matching `Δ (sin(20x) sin(20y))`. -/
def poisson2DOscRepairedRhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -800 * Real.sin (20 * x.ofLp 0) * Real.sin (20 * x.ofLp 1)

/-- Definitional equation for `Papers.«arxiv-2301.13146».poisson2DOscRepairedRhs`. -/
theorem poisson2DOscRepairedRhs_def (x : EuclideanSpace ℝ (Fin 2)) :
    poisson2DOscRepairedRhs x = -800 * Real.sin (20 * x.ofLp 0) * Real.sin (20 * x.ofLp 1) := by
  rfl

/-- Exact solution `16 sin(5x) sin(5y)` to the literal printed PDE with forcing
`poisson2DOscPrintedRhs` and zero boundary data on `[-π, π]²`. -/
def poisson2DOscPrintedSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  16 * Real.sin (5 * x.ofLp 0) * Real.sin (5 * x.ofLp 1)

/-- Definitional equation for `Papers.«arxiv-2301.13146».poisson2DOscPrintedSol`. -/
theorem poisson2DOscPrintedSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    poisson2DOscPrintedSol x = 16 * Real.sin (5 * x.ofLp 0) * Real.sin (5 * x.ofLp 1) := by
  rfl

/-- `poisson2DOscSol` is smooth of arbitrary order `k`. -/
theorem contDiff_poisson2DOscSol {k : WithTop ℕ∞} : ContDiff ℝ k poisson2DOscSol := by
  have hcomp : ∀ i : Fin 2, ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (20 * x.ofLp i)) :=
    fun i ↦ Real.contDiff_sin.comp (contDiff_const.mul (contDiff_ofLp i))
  rw [show poisson2DOscSol = fun x ↦
      Real.sin (20 * x.ofLp 0) * Real.sin (20 * x.ofLp 1) from
    funext poisson2DOscSol_def]
  exact (hcomp 0).mul (hcomp 1)

/-- The Euclidean Laplacian of `poisson2DOscSol` equals `poisson2DOscRepairedRhs` everywhere on
`ℝ²`. -/
@[simp] theorem laplacian_poisson2DOscSol (x : EuclideanSpace ℝ (Fin 2)) :
    Δ poisson2DOscSol x = poisson2DOscRepairedRhs x := by
  rw [laplacian_eq_sum_deriv_deriv (contDiff_poisson2DOscSol (k := 2)) x, Fin.sum_univ_two]
  have h0 : (fun t : ℝ ↦ poisson2DOscSol (x + t • EuclideanSpace.single 0 1)) =
      fun t ↦ Real.sin (20 * (x.ofLp 0 + t)) * Real.sin (20 * x.ofLp 1) := by
    funext t
    simp [poisson2DOscSol_def]
  have h1 : (fun t : ℝ ↦ poisson2DOscSol (x + t • EuclideanSpace.single 1 1)) =
      fun t ↦ Real.sin (20 * (x.ofLp 1 + t)) * Real.sin (20 * x.ofLp 0) := by
    funext t
    simp [poisson2DOscSol_def]
    ring
  rw [h0, h1, deriv_deriv_sin_add_mul, deriv_deriv_sin_add_mul, poisson2DOscRepairedRhs_def]
  ring

private lemma poisson2DOscSol_eq_zero_of_mem_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (piBox 2)) : poisson2DOscSol x = 0 := by
  rcases mem_frontier_piBox_iff.mp hx with ⟨_, i, hi⟩
  rw [poisson2DOscSol_def]
  fin_cases i <;> dsimp at hi
  · rw [show (20 : ℝ) * x.ofLp 0 = ((20 : ℤ) : ℝ) * x.ofLp 0 by norm_num,
      sin_int_mul_pi_or_neg 20 hi, zero_mul]
  · rw [show (20 : ℝ) * x.ofLp 1 = ((20 : ℤ) : ℝ) * x.ofLp 1 by norm_num,
      sin_int_mul_pi_or_neg 20 hi, mul_zero]

/-- Disproof of the literal printed 2D oscillatory problem: `poisson2DOscSol` is not a classical
solution for `poisson2DOscPrintedRhs`, witnessed at the interior point `(π/10, π/10) ∈ (-π, π)²`
where `Δ poisson2DOscSol x = 0 ≠ -800 = poisson2DOscPrintedRhs x`. -/
theorem not_isDirichletPoissonSolution_poisson2DOscSol_printed :
    ¬ IsDirichletPoissonSolution (piBox 2) poisson2DOscPrintedRhs 0 poisson2DOscSol := by
  intro hsol
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 10, Real.pi / 10]
  have hx : x ∈ interior (piBox 2) := by
    rw [interior_piBox]
    intro i
    fin_cases i <;> simp [x, Set.mem_Ioo] <;> constructor <;> linarith [Real.pi_pos]
  have heq := (isDirichletPoissonSolution_iff.mp hsol).2.2.1 x hx
  rw [laplacian_poisson2DOscSol, poisson2DOscRepairedRhs_def, poisson2DOscPrintedRhs_def] at heq
  have h20 : 20 * x.ofLp 0 = 2 * Real.pi ∧ 20 * x.ofLp 1 = 2 * Real.pi := by
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> ring
  have h5 : 5 * x.ofLp 0 = Real.pi / 2 ∧ 5 * x.ofLp 1 = Real.pi / 2 := by
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> ring
  rw [h20.1, h20.2, h5.1, h5.2, Real.sin_two_pi, Real.sin_pi_div_two] at heq
  norm_num at heq

/-- `poisson2DOscSol` is a classical Dirichlet Poisson solution on `piBox 2` for the repaired
forcing term `poisson2DOscRepairedRhs`. -/
theorem isDirichletPoissonSolution_poisson2DOscSol :
    IsDirichletPoissonSolution (piBox 2) poisson2DOscRepairedRhs 0 poisson2DOscSol :=
  IsDirichletPoissonSolution.of_contDiff contDiff_poisson2DOscSol
    (fun x _ ↦ laplacian_poisson2DOscSol x) fun _ hx ↦ poisson2DOscSol_eq_zero_of_mem_frontier hx

/-- Any classical Dirichlet Poisson solution on `piBox 2` with repaired forcing
`poisson2DOscRepairedRhs` and zero boundary data coincides with `poisson2DOscSol` on `piBox 2`. -/
theorem unique_isDirichletPoissonSolution_poisson2DOscSol {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : IsDirichletPoissonSolution (piBox 2) poisson2DOscRepairedRhs 0 φ) :
    Set.EqOn φ poisson2DOscSol (piBox 2) :=
  eqOn_of_isDirichletPoissonSolution (isCompact_piBox 2) hφ
    isDirichletPoissonSolution_poisson2DOscSol

/-- `poisson2DOscPrintedSol` is smooth of arbitrary order `k`. -/
theorem contDiff_poisson2DOscPrintedSol {k : WithTop ℕ∞} : ContDiff ℝ k poisson2DOscPrintedSol := by
  have hcomp : ∀ i : Fin 2, ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (5 * x.ofLp i)) :=
    fun i ↦ Real.contDiff_sin.comp (contDiff_const.mul (contDiff_ofLp i))
  rw [show poisson2DOscPrintedSol = fun x ↦
      16 * Real.sin (5 * x.ofLp 0) * Real.sin (5 * x.ofLp 1) from
    funext poisson2DOscPrintedSol_def]
  exact (contDiff_const.mul (hcomp 0)).mul (hcomp 1)

/-- The Euclidean Laplacian of `poisson2DOscPrintedSol` equals `poisson2DOscPrintedRhs` everywhere
on `ℝ²`. -/
@[simp] theorem laplacian_poisson2DOscPrintedSol (x : EuclideanSpace ℝ (Fin 2)) :
    Δ poisson2DOscPrintedSol x = poisson2DOscPrintedRhs x := by
  rw [laplacian_eq_sum_deriv_deriv (contDiff_poisson2DOscPrintedSol (k := 2)) x, Fin.sum_univ_two]
  have h0 : (fun t : ℝ ↦ poisson2DOscPrintedSol (x + t • EuclideanSpace.single 0 1)) =
      fun t ↦ Real.sin (5 * (x.ofLp 0 + t)) * (16 * Real.sin (5 * x.ofLp 1)) := by
    funext t
    simp [poisson2DOscPrintedSol_def]
    ring
  have h1 : (fun t : ℝ ↦ poisson2DOscPrintedSol (x + t • EuclideanSpace.single 1 1)) =
      fun t ↦ Real.sin (5 * (x.ofLp 1 + t)) * (16 * Real.sin (5 * x.ofLp 0)) := by
    funext t
    simp [poisson2DOscPrintedSol_def]
    ring
  rw [h0, h1, deriv_deriv_sin_add_mul, deriv_deriv_sin_add_mul, poisson2DOscPrintedRhs_def]
  ring

private lemma poisson2DOscPrintedSol_eq_zero_of_mem_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (piBox 2)) : poisson2DOscPrintedSol x = 0 := by
  rcases mem_frontier_piBox_iff.mp hx with ⟨_, i, hi⟩
  rw [poisson2DOscPrintedSol_def]
  fin_cases i <;> dsimp at hi
  · rw [show (5 : ℝ) * x.ofLp 0 = ((5 : ℤ) : ℝ) * x.ofLp 0 by norm_num,
      sin_int_mul_pi_or_neg 5 hi, mul_zero, zero_mul]
  · rw [show (5 : ℝ) * x.ofLp 1 = ((5 : ℤ) : ℝ) * x.ofLp 1 by norm_num,
      sin_int_mul_pi_or_neg 5 hi, mul_zero]

/-- `poisson2DOscPrintedSol` (`16 sin(5x) sin(5y)`) is a classical Dirichlet Poisson solution on
`piBox 2` for the literal printed forcing `poisson2DOscPrintedRhs`. -/
theorem isDirichletPoissonSolution_poisson2DOscPrintedSol :
    IsDirichletPoissonSolution (piBox 2) poisson2DOscPrintedRhs 0 poisson2DOscPrintedSol :=
  IsDirichletPoissonSolution.of_contDiff contDiff_poisson2DOscPrintedSol
    (fun x _ ↦ laplacian_poisson2DOscPrintedSol x)
    fun _ hx ↦ poisson2DOscPrintedSol_eq_zero_of_mem_frontier hx

/-- Any classical Dirichlet Poisson solution on `piBox 2` with literal printed forcing
`poisson2DOscPrintedRhs` and zero boundary data coincides with `poisson2DOscPrintedSol` on
`piBox 2`. -/
theorem unique_isDirichletPoissonSolution_poisson2DOscPrintedSol {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : IsDirichletPoissonSolution (piBox 2) poisson2DOscPrintedRhs 0 φ) :
    Set.EqOn φ poisson2DOscPrintedSol (piBox 2) :=
  eqOn_of_isDirichletPoissonSolution (isCompact_piBox 2) hφ
    isDirichletPoissonSolution_poisson2DOscPrintedSol

end Poisson2DOsc

/-! ### Section 4.2(ii) — 2D mixed polynomial-trigonometric Poisson's equation -/

section Poisson2DWavy

/-- Exact solution `φ(x, y) = (π² - y²) sin(10x)` for the 2D mixed polynomial-trigonometric
Dirichlet Poisson benchmark on `[-π, π]²`. -/
def poisson2DWavySol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.pi ^ 2 - (x.ofLp 1) ^ 2) * Real.sin (10 * x.ofLp 0)

/-- Definitional equation for `Papers.«arxiv-2301.13146».poisson2DWavySol`. -/
theorem poisson2DWavySol_def (x : EuclideanSpace ℝ (Fin 2)) :
    poisson2DWavySol x = (Real.pi ^ 2 - (x.ofLp 1) ^ 2) * Real.sin (10 * x.ofLp 0) := by
  rfl

/-- Forcing term `f(x, y) = (100 y² - 100 π² - 2) sin(10x)` for the 2D mixed
polynomial-trigonometric Dirichlet Poisson benchmark on `[-π, π]²`. -/
def poisson2DWavyRhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (100 * (x.ofLp 1) ^ 2 - 100 * Real.pi ^ 2 - 2) * Real.sin (10 * x.ofLp 0)

/-- Definitional equation for `Papers.«arxiv-2301.13146».poisson2DWavyRhs`. -/
theorem poisson2DWavyRhs_def (x : EuclideanSpace ℝ (Fin 2)) :
    poisson2DWavyRhs x =
      (100 * (x.ofLp 1) ^ 2 - 100 * Real.pi ^ 2 - 2) * Real.sin (10 * x.ofLp 0) := by
  rfl

/-- `poisson2DWavySol` is smooth of arbitrary order `k`. -/
theorem contDiff_poisson2DWavySol {k : WithTop ℕ∞} : ContDiff ℝ k poisson2DWavySol := by
  have hpoly : ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.pi ^ 2 - (x.ofLp 1) ^ 2) :=
    contDiff_const.sub ((contDiff_ofLp 1).pow 2)
  have hsin : ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (10 * x.ofLp 0)) :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_ofLp 0))
  rw [show poisson2DWavySol = fun x ↦
      (Real.pi ^ 2 - (x.ofLp 1) ^ 2) * Real.sin (10 * x.ofLp 0) from
    funext poisson2DWavySol_def]
  exact hpoly.mul hsin

/-- The Euclidean Laplacian of `poisson2DWavySol` equals `poisson2DWavyRhs` everywhere on `ℝ²`. -/
@[simp] theorem laplacian_poisson2DWavySol (x : EuclideanSpace ℝ (Fin 2)) :
    Δ poisson2DWavySol x = poisson2DWavyRhs x := by
  rw [laplacian_eq_sum_deriv_deriv (contDiff_poisson2DWavySol (k := 2)) x, Fin.sum_univ_two]
  have h0 : (fun t : ℝ ↦ poisson2DWavySol (x + t • EuclideanSpace.single 0 1)) =
      fun t ↦ (Real.pi ^ 2 - (x.ofLp 1) ^ 2) * Real.sin (10 * (x.ofLp 0 + t)) := by
    funext t
    simp [poisson2DWavySol_def]
  have h1 : (fun t : ℝ ↦ poisson2DWavySol (x + t • EuclideanSpace.single 1 1)) =
      fun t ↦ (Real.pi ^ 2 - (x.ofLp 1 + t) ^ 2) * Real.sin (10 * x.ofLp 0) := by
    funext t
    simp [poisson2DWavySol_def]
  rw [h0, h1, deriv_deriv_mul_sin_add, deriv_deriv_sub_sq_mul, poisson2DWavyRhs_def]
  ring

/-- `poisson2DWavySol` vanishes on the boundary `frontier (piBox 2)` of `[-π, π]²`. -/
theorem poisson2DWavySol_eq_zero_of_mem_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (piBox 2)) : poisson2DWavySol x = 0 := by
  rcases mem_frontier_piBox_iff.mp hx with ⟨_, i, hi⟩
  rw [poisson2DWavySol_def]
  fin_cases i <;> dsimp at hi
  · rw [show (10 : ℝ) * x.ofLp 0 = ((10 : ℤ) : ℝ) * x.ofLp 0 by norm_num,
      sin_int_mul_pi_or_neg 10 hi, mul_zero]
  · rcases hi with h | h <;> simp [h]

/-- `poisson2DWavySol` is a classical Dirichlet Poisson solution on `piBox 2` for
`poisson2DWavyRhs`. -/
theorem isDirichletPoissonSolution_poisson2DWavySol :
    IsDirichletPoissonSolution (piBox 2) poisson2DWavyRhs 0 poisson2DWavySol :=
  IsDirichletPoissonSolution.of_contDiff contDiff_poisson2DWavySol
    (fun x _ ↦ laplacian_poisson2DWavySol x)
    fun _ hx ↦ poisson2DWavySol_eq_zero_of_mem_frontier hx

/-- Any classical Dirichlet Poisson solution on `piBox 2` with forcing `poisson2DWavyRhs` and zero
boundary data coincides with `poisson2DWavySol` on `piBox 2`. -/
theorem unique_isDirichletPoissonSolution_poisson2DWavySol {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : IsDirichletPoissonSolution (piBox 2) poisson2DWavyRhs 0 φ) :
    Set.EqOn φ poisson2DWavySol (piBox 2) :=
  eqOn_of_isDirichletPoissonSolution (isCompact_piBox 2) hφ
    isDirichletPoissonSolution_poisson2DWavySol

/-- Non-vacuity witness instantiating `discreteRelativeError`, `discreteRelativeError_nonneg`, and
`discreteRelativeError_eq_zero_iff` on a two-point grid in `piBox 2` for `poisson2DWavySol` and the
zero approximation. -/
theorem witness_discreteRelativeError_benchmark :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (N : EuclideanSpace ℝ (Fin 2) → ℝ),
      S.card = 2 ∧ (∀ x ∈ S, x ∈ piBox 2) ∧
        0 ≤ discreteRelativeError S poisson2DWavySol N ∧
        discreteRelativeError S poisson2DWavySol N = 1 ∧
        (discreteRelativeError S poisson2DWavySol N = 0 ↔
          ∀ x ∈ S, N x = poisson2DWavySol x) := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 20, 0]
  have hxne : x₁ ≠ x₂ := fun h ↦ by
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
    simp only [x₁, x₂, Matrix.cons_val_zero] at h0
    linarith [Real.pi_pos]
  have h10 : (10 : ℝ) * x₂.ofLp 0 = Real.pi / 2 := by
    simp only [x₂, Matrix.cons_val_zero]; ring
  have hx₂ : poisson2DWavySol x₂ ≠ 0 := by
    rw [poisson2DWavySol_def, h10]
    simp [x₂, Real.pi_ne_zero]
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {x₁, x₂}
  let N : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  have hφ : ∃ x ∈ S, poisson2DWavySol x ≠ 0 :=
    ⟨x₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hx₂⟩
  have hSbox : ∀ x ∈ S, x ∈ piBox 2 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> intro i <;> fin_cases i <;>
      simp [x₁, x₂, Real.pi_nonneg]; constructor <;> linarith [Real.pi_pos]
  have herr : discreteRelativeError S poisson2DWavySol N = 1 := by
    rw [discreteRelativeError_def]
    simp only [N, sub_zero]
    exact div_self (sum_sq_pos_of_exists_ne_zero hφ).ne'
  exact ⟨S, N, Finset.card_pair hxne, hSbox,
    discreteRelativeError_nonneg S poisson2DWavySol N, herr,
    discreteRelativeError_eq_zero_iff hφ⟩

end Poisson2DWavy

end Papers.arxiv_2301_13146

end
