module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1606_03641.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mobile-Agent Connectivity Preservation, Block Laplacians, and Planar Two-Neighbor Classification

This module formalizes Section 4.1 (including Subsection 4.1.1) of Rajdeep Dutta and Daniel Pack,
*"Role of Iso-connectivity Topologies in Multi-agent Interactions"* (`arXiv:1606.03641v1`):

1. **Differential invariance of algebraic connectivity**: unconditional global constancy of
   `lapMatrix`, `ascLapSpectrum`, and
   `algebraicConnectivity` whenever the Laplacian trajectory has zero derivative
   along `[a, b]` (including at repeated eigenvalues), and its specialization to
   `stateLapMatrix` when `stateAdjMatrixDeriv` vanishes.
2. **Smooth Fiedler eigenpair variational equations**: pointwise differentiation of a locally smooth
   normalized eigenpair curve `(L, lam, v)`, derivation of
   `lam' = v t₀ ⬝ᵥ (L' *ᵥ v t₀)`, integral propagation over `[a, b]`, zero-derivative constancy,
   and a genuine moving two-agent non-vacuity witness on `Fin 2`.
3. **Block Laplacian decomposition**: `blockLapMatrix` decomposing `Fin (n + 1)` into
   stationary indices `Fin n` (`Fin.castSucc`) and mobile index `Fin.last n`, identification with
   `lapMatrix` and `stateLapMatrix`, specialization to two neighbors,
   and invariance of the stationary sub-Laplacian block under updates at `Fin.last n`.
4. **Planar two-neighbor reflection classification and counterexamples**:
   `reflectAcrossLine`, exact two-circle intersection characterization in
   `EuclideanSpace ℝ (Fin 2)`, exact characterization of Laplacian-preserving updates for a mobile
   agent with two planar neighbors, connected witnesses on `Fin 3` and `Fin 4`, and explicit
   counterexamples showing that equidistance between the two neighbor distances fails both
   necessity and sufficiency.

## Main declarations

- **Differential invariance**: `ascLapSpectrum_eq_of_lapMatrix_eq`,
  `algebraicConnectivity_eq_of_lapMatrix_eq`,
  `lapMatrix_eq_of_hasDerivAt_zero`,
  `ascLapSpectrum_eq_of_hasDerivAt_zero`,
  `algebraicConnectivity_eq_of_hasDerivAt_zero`,
  `stateLapMatrix_eq_of_stateAdjMatrixDeriv_eq_zero`,
  `ascLapSpectrum_stateLapMatrix_eq_of_stateAdjMatrixDeriv_eq_zero`,
  `algebraicConnectivity_stateLapMatrix_eq_of_stateAdjMatrixDeriv_eq_zero`.
- **Smooth Fiedler eigenpair equations**: `eigenpair_mulVec_eq_of_eventuallyEq`,
  `eigenpair_rayleigh_eq`, `eigenpair_deriv_mulVec_eq`,
  `eigenpair_dotProduct_deriv_eq`,
  `deriv_eigenvalue_eq_quadratic`, `eigenvalue_add_integral_eq`,
  `smooth_eigenpair_integral_eq`,
  `eigenvalue_eq_of_smooth_eigenpair_deriv_zero`,
  and the `Fin 2` moving-agent witness `smoothEigenpairWitnessPos`.
- **Block Laplacian**: `blockLapMatrix`, `blockLapMatrix_def`,
  `blockLapMatrix_submatrix_castSucc`, `isSymm_blockLapMatrix`,
  `lapMatrix_finSucc_eq_blockLapMatrix`,
  `lapMatrix_finSucc_eq_blockLapMatrix_two_neighbors`,
  `lapMatrix_finSucc_last_last_two_neighbors`,
  `stateLapMatrix_finSucc_eq_blockLapMatrix`,
  `stateLapMatrix_prev_update_last`.
- **Planar reflection, witnesses, and counterexamples**: `reflectAcrossLine`,
  `reflectAcrossLine_def`, `reflectAcrossLine_involutive`,
  `norm_sub_reflectAcrossLine_left`,
  `norm_sub_reflectAcrossLine_right`,
  `reflectAcrossLine_eq_self_iff`,
  `eq_or_eq_reflectAcrossLine_iff`,
  `stateLapMatrix_update_last_eq_iff_of_two_neighbors`,
  `planarTwoNeighborWitness3`, `planarTwoNeighborWitness3'`,
  `planarTwoNeighborWitness3_properties`,
  `planarTwoNeighborWitness4`, `planarTwoNeighborWitness4'`,
  `planarTwoNeighborWitness4_properties`,
  `planarEquidistNotNecWitness`, `planarEquidistNotNecWitness'`,
  `planarEquidistance_not_necessary`,
  `planarEquidistNotSuffBase`, `planarEquidistNotSuffMoved`,
  `planarEquidistance_not_sufficient`.

## Source correspondence

Corresponds to `sijdm_rd.tex` (`arXiv:1606.03641v1`), Section 4.1:
- Theorem 4.1 (lines 238–240) and Eq. (21) (line 271):
  `lapMatrix_eq_of_hasDerivAt_zero`,
  `ascLapSpectrum_eq_of_hasDerivAt_zero`,
  `algebraicConnectivity_eq_of_hasDerivAt_zero`,
  `stateLapMatrix_eq_of_stateAdjMatrixDeriv_eq_zero`,
  `algebraicConnectivity_stateLapMatrix_eq_of_stateAdjMatrixDeriv_eq_zero`.
- Eq. (15) (line 245) and Eq. (16) (line 249):
  `eigenpair_mulVec_eq_of_eventuallyEq`, `eigenpair_rayleigh_eq`.
- Eq. (17) (line 253):
  `eigenvalue_add_integral_eq`, `smooth_eigenpair_integral_eq`.
- Eqs. (18) (line 258), (19) (line 262), and (20) (line 266):
  `eigenpair_deriv_mulVec_eq`, `eigenpair_dotProduct_deriv_eq`,
  `deriv_eigenvalue_eq_quadratic`.
- Eq. (22) (lines 274–284) and two-neighbor specialization (Eqs. (23)–(24), lines 286–324):
  `blockLapMatrix`, `lapMatrix_finSucc_eq_blockLapMatrix`,
  `lapMatrix_finSucc_eq_blockLapMatrix_two_neighbors`,
  `stateLapMatrix_finSucc_eq_blockLapMatrix`,
  `stateLapMatrix_prev_update_last`.
- Section 4.1.1 (lines 326–371; Eqs. (25)–(26), Figure 2):
  `reflectAcrossLine`, `eq_or_eq_reflectAcrossLine_iff`,
  `stateLapMatrix_update_last_eq_iff_of_two_neighbors`,
  `planarTwoNeighborWitness3`, `planarTwoNeighborWitness4`.

## Formalization notes

- In `sijdm_rd.tex` (`arXiv:1606.03641v1`), Eqs. (25)–(26) (lines 360–361) write
  $\|\mathbf{r}_{1n}\| = \|\mathbf{r}_{2n}\|$ and
  $(x_1 - x_n')^2 + (y_1 - y_n')^2 = (x_2 - x_n')^2 + (y_2 - y_n')^2$ in place of the
  radius-preservation equations $\|\mathbf{r}_{1n}'\| = \|\mathbf{r}_{1n}\|$ and
  $\|\mathbf{r}_{2n}'\| = \|\mathbf{r}_{2n}\|$ described in line 363. Equating the distances from
  the two fixed neighbors to the mobile agent is neither necessary
  (`planarEquidistance_not_necessary`) nor sufficient
  (`planarEquidistance_not_sufficient`) for preserving `stateLapMatrix`
  or `algebraicConnectivity`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_1606_03641

open WeightedGraph

/-! ### 1. Differential Invariance of Laplacian, Spectrum, and Algebraic Connectivity -/

section DifferentialInvariance

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eigenvalues₀_congr_hermitian {A B : Matrix V V ℝ} (hAB : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst hAB; rfl

/-- If two symmetric weight functions induce the same `lapMatrix`, then they have
identical `ascLapSpectrum`. -/
theorem ascLapSpectrum_eq_of_lapMatrix_eq {w₁ w₂ : V → V → ℝ}
    (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i)
    (hL : lapMatrix w₁ = lapMatrix w₂) :
    ascLapSpectrum w₁ hw₁ = ascLapSpectrum w₂ hw₂ := by
  ext k
  rw [ascLapSpectrum_apply, ascLapSpectrum_apply]
  exact congrArg (fun f : Fin (Fintype.card V) → ℝ ↦ f k.rev)
    (eigenvalues₀_congr_hermitian hL (isHermitian_lapMatrix w₁ hw₁) (isHermitian_lapMatrix w₂ hw₂))

/-- If two symmetric weight functions induce the same `lapMatrix`, then they have
identical `algebraicConnectivity`. -/
theorem algebraicConnectivity_eq_of_lapMatrix_eq {w₁ w₂ : V → V → ℝ}
    (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i)
    (hcard : 2 ≤ Fintype.card V) (hL : lapMatrix w₁ = lapMatrix w₂) :
    algebraicConnectivity w₁ hw₁ hcard = algebraicConnectivity w₂ hw₂ hcard := by
  rw [algebraicConnectivity_eq_ascLapSpectrum_one, algebraicConnectivity_eq_ascLapSpectrum_one,
    ascLapSpectrum_eq_of_lapMatrix_eq hw₁ hw₂ hL]

open scoped Matrix.Norms.Elementwise in
/-- Unconditional global constancy of `lapMatrix`: if the matrix-valued trajectory
`t ↦ lapMatrix (w t)` has zero derivative at every `t ∈ Set.Icc a b` (with `a ≤ b`), then
`lapMatrix (w b) = lapMatrix (w a)`. -/
theorem lapMatrix_eq_of_hasDerivAt_zero {w : ℝ → V → V → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s ↦ lapMatrix (w s)) 0 t) :
    lapMatrix (w b) = lapMatrix (w a) := by
  have hcont : ContinuousOn (fun s ↦ lapMatrix (w s)) (Set.Icc a b) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hr : ∀ t ∈ Set.Ico a b, HasDerivWithinAt (fun s ↦ lapMatrix (w s)) 0 (Set.Ici t) t :=
    fun t ht ↦ (hderiv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt
  exact constant_of_has_deriv_right_zero hcont hr b (Set.right_mem_Icc.mpr hab)

open scoped Matrix.Norms.Elementwise in
/-- Unconditional global constancy of `ascLapSpectrum` (even at repeated
eigenvalues): if `t ↦ lapMatrix (w t)` has zero derivative on `Set.Icc a b` (`a ≤ b`) and `w t` is
symmetric on `Set.Icc a b`, then `ascLapSpectrum` at `b` equals `ascLapSpectrum` at `a`. -/
theorem ascLapSpectrum_eq_of_hasDerivAt_zero {w : ℝ → V → V → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ∀ t ∈ Set.Icc a b, ∀ i j, w t i j = w t j i)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s ↦ lapMatrix (w s)) 0 t) :
    ascLapSpectrum (w b) (hw b (Set.right_mem_Icc.mpr hab)) =
      ascLapSpectrum (w a) (hw a (Set.left_mem_Icc.mpr hab)) :=
  ascLapSpectrum_eq_of_lapMatrix_eq _ _ (lapMatrix_eq_of_hasDerivAt_zero hab hderiv)

open scoped Matrix.Norms.Elementwise in
/-- Unconditional global constancy of `algebraicConnectivity` (even at repeated
eigenvalues): if `t ↦ lapMatrix (w t)` has zero derivative on `Set.Icc a b` (`a ≤ b`) and `w t` is
symmetric on `Set.Icc a b`, then `algebraicConnectivity` at `b` equals `algebraicConnectivity` at
`a`. -/
theorem algebraicConnectivity_eq_of_hasDerivAt_zero {w : ℝ → V → V → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ∀ t ∈ Set.Icc a b, ∀ i j, w t i j = w t j i) (hcard : 2 ≤ Fintype.card V)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s ↦ lapMatrix (w s)) 0 t) :
    algebraicConnectivity (w b) (hw b (Set.right_mem_Icc.mpr hab)) hcard =
      algebraicConnectivity (w a) (hw a (Set.left_mem_Icc.mpr hab)) hcard :=
  algebraicConnectivity_eq_of_lapMatrix_eq _ _ hcard (lapMatrix_eq_of_hasDerivAt_zero hab hderiv)

section StateTrajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma lapMatrix_zero_eq_zero : lapMatrix (0 : V → V → ℝ) = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

open scoped Matrix.Norms.Elementwise in
private lemma hasDerivAt_stateLapMatrix_zero_of_deriv_zero {σ R : ℝ} {x x' : ℝ → V → E}
    {a b : ℝ} (hx : ∀ t ∈ Set.Icc a b, ∀ i, HasDerivAt (fun s ↦ x s i) (x' t i) t)
    (hpos : ∀ t ∈ Set.Icc a b, ∀ i j, i ≠ j → x t i ≠ x t j)
    (hneR : ∀ t ∈ Set.Icc a b, ∀ i j, i ≠ j → ‖x t i - x t j‖ ≠ R)
    (hderiv0 : ∀ t ∈ Set.Icc a b, stateAdjMatrixDeriv σ R (x t) (x' t) = 0) :
    ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ lapMatrix (fun i j ↦ stateAdjMatrix σ R (x s) i j)) 0 t := by
  intro t ht
  have hL := hasDerivAt_stateLapMatrix (V := V) (E := E) σ R (hx t ht) (hpos t ht) (hneR t ht)
  have hfun : (fun s ↦ stateLapMatrix σ R (x s)) =
      fun s ↦ lapMatrix (fun i j ↦ stateAdjMatrix σ R (x s) i j) :=
    funext fun s ↦ stateLapMatrix_def σ R (x s)
  have hder : lapMatrix (fun i j ↦ stateAdjMatrixDeriv σ R (x t) (x' t) i j) = 0 := by
    have h0 : (fun i j ↦ stateAdjMatrixDeriv σ R (x t) (x' t) i j) = 0 := by
      ext i j; simp [hderiv0 t ht]
    rw [h0, lapMatrix_zero_eq_zero]
  rwa [hfun, hder] at hL

/-- Specialization of differential invariance to `stateLapMatrix`: away from
collisions and range-cutoff spheres on `Set.Icc a b` (`a ≤ b`), if
`stateAdjMatrixDeriv σ R (x t) (x' t) = 0` everywhere on `Set.Icc a b`, then
`stateLapMatrix σ R (x b) = stateLapMatrix σ R (x a)`. -/
theorem stateLapMatrix_eq_of_stateAdjMatrixDeriv_eq_zero (σ R : ℝ) {x x' : ℝ → V → E}
    {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Set.Icc a b, ∀ i, HasDerivAt (fun s ↦ x s i) (x' t i) t)
    (hpos : ∀ t ∈ Set.Icc a b, ∀ i j, i ≠ j → x t i ≠ x t j)
    (hneR : ∀ t ∈ Set.Icc a b, ∀ i j, i ≠ j → ‖x t i - x t j‖ ≠ R)
    (hderiv0 : ∀ t ∈ Set.Icc a b, stateAdjMatrixDeriv σ R (x t) (x' t) = 0) :
    stateLapMatrix σ R (x b) = stateLapMatrix σ R (x a) := by
  rw [stateLapMatrix_def, stateLapMatrix_def]
  exact lapMatrix_eq_of_hasDerivAt_zero hab
    (hasDerivAt_stateLapMatrix_zero_of_deriv_zero hx hpos hneR hderiv0)

/-- Constancy of `ascLapSpectrum` along a state-space trajectory with vanishing
`stateAdjMatrixDeriv` on `Set.Icc a b` (`a ≤ b`). -/
theorem ascLapSpectrum_stateLapMatrix_eq_of_stateAdjMatrixDeriv_eq_zero (σ R : ℝ)
    {x x' : ℝ → V → E} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Set.Icc a b, ∀ i, HasDerivAt (fun s ↦ x s i) (x' t i) t)
    (hpos : ∀ t ∈ Set.Icc a b, ∀ i j, i ≠ j → x t i ≠ x t j)
    (hneR : ∀ t ∈ Set.Icc a b, ∀ i j, i ≠ j → ‖x t i - x t j‖ ≠ R)
    (hderiv0 : ∀ t ∈ Set.Icc a b, stateAdjMatrixDeriv σ R (x t) (x' t) = 0) :
    ascLapSpectrum (fun i j ↦ stateAdjMatrix σ R (x b) i j)
        (isGraphWeight_stateAdjMatrix σ R (x b)).symm =
      ascLapSpectrum (fun i j ↦ stateAdjMatrix σ R (x a) i j)
        (isGraphWeight_stateAdjMatrix σ R (x a)).symm := by
  refine ascLapSpectrum_eq_of_lapMatrix_eq _ _ ?_
  rw [← stateLapMatrix_def, ← stateLapMatrix_def]
  exact stateLapMatrix_eq_of_stateAdjMatrixDeriv_eq_zero σ R hab hx hpos hneR hderiv0

/-- Constancy of `algebraicConnectivity` along a state-space trajectory with
vanishing `stateAdjMatrixDeriv` on `Set.Icc a b` (`a ≤ b`). -/
theorem algebraicConnectivity_stateLapMatrix_eq_of_stateAdjMatrixDeriv_eq_zero (σ R : ℝ)
    {x x' : ℝ → V → E} {a b : ℝ} (hab : a ≤ b) (hcard : 2 ≤ Fintype.card V)
    (hx : ∀ t ∈ Set.Icc a b, ∀ i, HasDerivAt (fun s ↦ x s i) (x' t i) t)
    (hpos : ∀ t ∈ Set.Icc a b, ∀ i j, i ≠ j → x t i ≠ x t j)
    (hneR : ∀ t ∈ Set.Icc a b, ∀ i j, i ≠ j → ‖x t i - x t j‖ ≠ R)
    (hderiv0 : ∀ t ∈ Set.Icc a b, stateAdjMatrixDeriv σ R (x t) (x' t) = 0) :
    algebraicConnectivity (fun i j ↦ stateAdjMatrix σ R (x b) i j)
        (isGraphWeight_stateAdjMatrix σ R (x b)).symm hcard =
      algebraicConnectivity (fun i j ↦ stateAdjMatrix σ R (x a) i j)
        (isGraphWeight_stateAdjMatrix σ R (x a)).symm hcard := by
  refine algebraicConnectivity_eq_of_lapMatrix_eq _ _ hcard ?_
  rw [← stateLapMatrix_def, ← stateLapMatrix_def]
  exact stateLapMatrix_eq_of_stateAdjMatrixDeriv_eq_zero σ R hab hx hpos hneR hderiv0

end StateTrajectory

end DifferentialInvariance

/-! ### 2. Smooth Fiedler Eigenpair Equations -/

section SmoothEigenpair

variable {V : Type*} [Fintype V]

/-- Evaluating a locally satisfied eigenvalue equation at `t₀`. -/
theorem eigenpair_mulVec_eq_of_eventuallyEq {L : ℝ → Matrix V V ℝ} {lam : ℝ → ℝ}
    {v : ℝ → V → ℝ} {t₀ : ℝ} (heig : ∀ᶠ t in nhds t₀, L t *ᵥ v t = lam t • v t) :
    L t₀ *ᵥ v t₀ = lam t₀ • v t₀ :=
  heig.self_of_nhds

/-- Rayleigh-quotient formula `lam t₀ = v t₀ ⬝ᵥ (L t₀ *ᵥ v t₀)` for a normalized eigenpair. -/
theorem eigenpair_rayleigh_eq {L : ℝ → Matrix V V ℝ} {lam : ℝ → ℝ} {v : ℝ → V → ℝ} {t₀ : ℝ}
    (hvnorm : v t₀ ⬝ᵥ v t₀ = 1) (heig : ∀ᶠ t in nhds t₀, L t *ᵥ v t = lam t • v t) :
    lam t₀ = v t₀ ⬝ᵥ (L t₀ *ᵥ v t₀) := by
  rw [eigenpair_mulVec_eq_of_eventuallyEq heig, dotProduct_smul, smul_eq_mul, hvnorm, mul_one]

open scoped Matrix.Norms.Elementwise in
private lemma hasDerivAt_matrix_mulVec {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ}
    {v : ℝ → V → ℝ} {v' : V → ℝ} {t₀ : ℝ}
    (hL : HasDerivAt L L' t₀) (hv : HasDerivAt v v' t₀) :
    HasDerivAt (fun t ↦ L t *ᵥ v t) (L' *ᵥ v t₀ + L t₀ *ᵥ v') t₀ := by
  rw [hasDerivAt_pi]
  intro i
  have hcoord : (fun t ↦ (L t *ᵥ v t) i) = fun t ↦ ∑ j : V, L t i j * v t j := rfl
  rw [hcoord]
  have hsum : HasDerivAt (fun t ↦ ∑ j : V, L t i j * v t j)
      (∑ j : V, (L' i j * v t₀ j + L t₀ i j * v' j)) t₀ :=
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hL i) j).mul (hasDerivAt_pi.mp hv j)
  have hrhs : (L' *ᵥ v t₀ + L t₀ *ᵥ v') i = ∑ j : V, (L' i j * v t₀ j + L t₀ i j * v' j) := by
    simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  rwa [hrhs]

open scoped Matrix.Norms.Elementwise in
/-- Differentiated eigenpair identity:
`L' *ᵥ v t₀ + L t₀ *ᵥ v' = lam' • v t₀ + lam t₀ • v'`. -/
theorem eigenpair_deriv_mulVec_eq {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ} {lam : ℝ → ℝ}
    {lam' : ℝ} {v : ℝ → V → ℝ} {v' : V → ℝ} {t₀ : ℝ}
    (hL : HasDerivAt L L' t₀) (hlam : HasDerivAt lam lam' t₀) (hv : HasDerivAt v v' t₀)
    (heig : ∀ᶠ t in nhds t₀, L t *ᵥ v t = lam t • v t) :
    L' *ᵥ v t₀ + L t₀ *ᵥ v' = lam' • v t₀ + lam t₀ • v' := by
  have hlhs : HasDerivAt (fun t ↦ L t *ᵥ v t) (L' *ᵥ v t₀ + L t₀ *ᵥ v') t₀ :=
    hasDerivAt_matrix_mulVec hL hv
  have hrhs : HasDerivAt (fun t ↦ lam t • v t) (lam' • v t₀ + lam t₀ • v') t₀ := by
    rw [add_comm]
    exact hlam.smul hv
  exact (hlhs.congr_of_eventuallyEq (heig.mono fun _ h ↦ h.symm)).unique hrhs

open scoped Matrix.Norms.Elementwise in
/-- Pre-multiplied differentiated eigenpair identity:
`v t₀ ⬝ᵥ (L' *ᵥ v t₀) + v t₀ ⬝ᵥ (L t₀ *ᵥ v') = lam' * (v t₀ ⬝ᵥ v t₀) + lam t₀ * (v t₀ ⬝ᵥ v')`.
-/
theorem eigenpair_dotProduct_deriv_eq {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ} {lam : ℝ → ℝ}
    {lam' : ℝ} {v : ℝ → V → ℝ} {v' : V → ℝ} {t₀ : ℝ}
    (hL : HasDerivAt L L' t₀) (hlam : HasDerivAt lam lam' t₀) (hv : HasDerivAt v v' t₀)
    (heig : ∀ᶠ t in nhds t₀, L t *ᵥ v t = lam t • v t) :
    v t₀ ⬝ᵥ (L' *ᵥ v t₀) + v t₀ ⬝ᵥ (L t₀ *ᵥ v') =
      lam' * (v t₀ ⬝ᵥ v t₀) + lam t₀ * (v t₀ ⬝ᵥ v') := by
  have h := congrArg (v t₀ ⬝ᵥ ·) (eigenpair_deriv_mulVec_eq hL hlam hv heig)
  simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using h

open scoped Matrix.Norms.Elementwise in
/-- First-order eigenvalue variation formula:
`lam' = v t₀ ⬝ᵥ (L' *ᵥ v t₀)` for a locally smooth symmetric normalized eigenpair. -/
theorem deriv_eigenvalue_eq_quadratic {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ} {lam : ℝ → ℝ}
    {lam' : ℝ} {v : ℝ → V → ℝ} {v' : V → ℝ} {t₀ : ℝ}
    (hL : HasDerivAt L L' t₀) (hlam : HasDerivAt lam lam' t₀) (hv : HasDerivAt v v' t₀)
    (hLsymm : (L t₀).IsSymm) (hvnorm : v t₀ ⬝ᵥ v t₀ = 1)
    (heig : ∀ᶠ t in nhds t₀, L t *ᵥ v t = lam t • v t) :
    lam' = v t₀ ⬝ᵥ (L' *ᵥ v t₀) := by
  have hdot := eigenpair_dotProduct_deriv_eq hL hlam hv heig
  have hsymm_term : v t₀ ⬝ᵥ (L t₀ *ᵥ v') = lam t₀ * (v t₀ ⬝ᵥ v') := by
    calc v t₀ ⬝ᵥ (L t₀ *ᵥ v')
        = (v t₀ ᵥ* L t₀) ⬝ᵥ v' := Matrix.dotProduct_mulVec _ _ _
      _ = ((L t₀)ᵀ *ᵥ v t₀) ⬝ᵥ v' := by rw [Matrix.mulVec_transpose]
      _ = (L t₀ *ᵥ v t₀) ⬝ᵥ v' := by rw [hLsymm.eq]
      _ = (lam t₀ • v t₀) ⬝ᵥ v' := by rw [eigenpair_mulVec_eq_of_eventuallyEq heig]
      _ = lam t₀ * (v t₀ ⬝ᵥ v') := by rw [smul_dotProduct, smul_eq_mul]
  rw [hsymm_term, hvnorm, mul_one] at hdot
  linarith

/-- Integral propagation of an eigenvalue along `[a, b]` (`a ≤ b`) given continuous derivative
`lam' t = v t ⬝ᵥ (L' t *ᵥ v t)` on `Set.Icc a b`. -/
theorem eigenvalue_add_integral_eq {a b : ℝ} (hab : a ≤ b) {lam lam' : ℝ → ℝ}
    {L' : ℝ → Matrix V V ℝ} {v : ℝ → V → ℝ}
    (hlam : ∀ t ∈ Set.Icc a b, HasDerivAt lam (lam' t) t)
    (hcont : ContinuousOn lam' (Set.Icc a b))
    (hlam' : ∀ t ∈ Set.Icc a b, lam' t = v t ⬝ᵥ (L' t *ᵥ v t)) :
    lam a + ∫ t in a..b, v t ⬝ᵥ (L' t *ᵥ v t) = lam b := by
  have hint : IntervalIntegrable lam' MeasureTheory.volume a b :=
    (Set.uIcc_of_le hab ▸ hcont).intervalIntegrable
  have hftc : ∫ t in a..b, lam' t = lam b - lam a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hlam t (Set.uIcc_of_le hab ▸ ht)) hint
  have hcongr : ∫ t in a..b, v t ⬝ᵥ (L' t *ᵥ v t) = ∫ t in a..b, lam' t :=
    intervalIntegral.integral_congr fun t ht ↦ (hlam' t (Set.uIcc_of_le hab ▸ ht)).symm
  rw [hcongr, hftc]
  ring

open scoped Matrix.Norms.Elementwise in
/-- Integral propagation along `[a, b]` (`a ≤ b`) for a smooth symmetric normalized eigenpair curve
`(L, lam, v)` with continuous derivative `lam'` on `Set.Icc a b`. -/
theorem smooth_eigenpair_integral_eq {a b : ℝ} (hab : a ≤ b)
    {L L' : ℝ → Matrix V V ℝ} {lam lam' : ℝ → ℝ} {v v' : ℝ → V → ℝ}
    (hL : ∀ t ∈ Set.Icc a b, HasDerivAt L (L' t) t)
    (hlam : ∀ t ∈ Set.Icc a b, HasDerivAt lam (lam' t) t)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivAt v (v' t) t)
    (hLsymm : ∀ t ∈ Set.Icc a b, (L t).IsSymm)
    (hvnorm : ∀ t ∈ Set.Icc a b, v t ⬝ᵥ v t = 1)
    (heig : ∀ t ∈ Set.Icc a b, ∀ᶠ s in nhds t, L s *ᵥ v s = lam s • v s)
    (hcont : ContinuousOn lam' (Set.Icc a b)) :
    lam a + ∫ t in a..b, v t ⬝ᵥ (L' t *ᵥ v t) = lam b :=
  eigenvalue_add_integral_eq hab hlam hcont fun t ht ↦
    deriv_eigenvalue_eq_quadratic (hL t ht) (hlam t ht) (hv t ht)
      (hLsymm t ht) (hvnorm t ht) (heig t ht)

open scoped Matrix.Norms.Elementwise in
/-- If `L' t = 0` on `Set.Icc a b` (`a ≤ b`) along a smooth symmetric normalized eigenpair curve,
then `lam b = lam a`. -/
theorem eigenvalue_eq_of_smooth_eigenpair_deriv_zero {a b : ℝ} (hab : a ≤ b)
    {L L' : ℝ → Matrix V V ℝ} {lam lam' : ℝ → ℝ} {v v' : ℝ → V → ℝ}
    (hL : ∀ t ∈ Set.Icc a b, HasDerivAt L (L' t) t)
    (hlam : ∀ t ∈ Set.Icc a b, HasDerivAt lam (lam' t) t)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivAt v (v' t) t)
    (hLsymm : ∀ t ∈ Set.Icc a b, (L t).IsSymm)
    (hvnorm : ∀ t ∈ Set.Icc a b, v t ⬝ᵥ v t = 1)
    (heig : ∀ t ∈ Set.Icc a b, ∀ᶠ s in nhds t, L s *ᵥ v s = lam s • v s)
    (hL'0 : ∀ t ∈ Set.Icc a b, L' t = 0) :
    lam b = lam a := by
  have hderiv0 : ∀ t ∈ Set.Icc a b, HasDerivAt lam 0 t := fun t ht ↦ by
    have hlam'_eq := deriv_eigenvalue_eq_quadratic (hL t ht) (hlam t ht) (hv t ht)
      (hLsymm t ht) (hvnorm t ht) (heig t ht)
    rw [hL'0 t ht, Matrix.zero_mulVec, dotProduct_zero] at hlam'_eq
    simpa [hlam'_eq] using hlam t ht
  have hcont : ContinuousOn lam (Set.Icc a b) :=
    fun t ht ↦ (hderiv0 t ht).continuousAt.continuousWithinAt
  have hr : ∀ t ∈ Set.Ico a b, HasDerivWithinAt lam 0 (Set.Ici t) t :=
    fun t ht ↦ (hderiv0 t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt
  exact constant_of_has_deriv_right_zero hcont hr b (Set.right_mem_Icc.mpr hab)

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_toLp_fin2_sq (x₁ y₁ x₂ y₂ : ℝ) :
    ‖WithLp.toLp 2 ![x₁, y₁] - WithLp.toLp 2 ![x₂, y₂]‖ ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [norm_sq_fin2]
  rfl

private lemma dist_toLp_fin2 (x₁ y₁ x₂ y₂ : ℝ) :
    ‖WithLp.toLp 2 ![x₁, y₁] - WithLp.toLp 2 ![x₂, y₂]‖ =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), dist_toLp_fin2_sq]

private lemma dist_toLp_fin2_eq {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    ‖WithLp.toLp 2 ![x₁, y₁] - WithLp.toLp 2 ![x₂, y₂]‖ = r := by
  rw [dist_toLp_fin2, h, Real.sqrt_sq hr]

private lemma dist_toLp_fin2_le {x₁ y₁ x₂ y₂ R : ℝ} (hR : 0 ≤ R)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≤ R ^ 2) :
    ‖WithLp.toLp 2 ![x₁, y₁] - WithLp.toLp 2 ![x₂, y₂]‖ ≤ R := by
  rw [dist_toLp_fin2, Real.sqrt_le_left hR]; exact h

private lemma lt_dist_toLp_fin2 {x₁ y₁ x₂ y₂ R : ℝ}
    (h : R ^ 2 < (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    R < ‖WithLp.toLp 2 ![x₁, y₁] - WithLp.toLp 2 ![x₂, y₂]‖ := by
  rw [dist_toLp_fin2]; exact Real.lt_sqrt_of_sq_lt h

open scoped Matrix.Norms.Elementwise in
/-- Genuine moving two-agent witness on `Fin 2` in `EuclideanSpace ℝ (Fin 2)` with `σ = 1, R = 2`:
agent `0` stays at `(0, 0)` while agent `1` moves along `(t + 1, 0)` for `t ∈ [0, 1 / 2]`. Every
smooth Fiedler eigenpair hypothesis (including `lam t = algebraicConnectivity`) holds
simultaneously. -/
theorem smoothEigenpairWitnessPos :
    let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun t i ↦ if i = 0 then 0 else WithLp.toLp 2 ![t + 1, 0]
    let x' : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then 0 else WithLp.toLp 2 ![1, 0]
    let L : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ stateLapMatrix 1 2 (x t)
    let L' : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ lapMatrix (fun i j ↦ stateAdjMatrixDeriv 1 2 (x t) x' i j)
    let lam : ℝ → ℝ := fun t ↦ 2 * Real.exp (-(t + 1) / 2)
    let lam' : ℝ → ℝ := fun t ↦ -Real.exp (-(t + 1) / 2)
    let v : ℝ → Fin 2 → ℝ :=
      fun _ i ↦ if i = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt L (L' t) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt lam (lam' t) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt v 0 t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), (L t).IsSymm) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), v t ⬝ᵥ v t = 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ᶠ s in nhds t, L s *ᵥ v s = lam s • v s) ∧
    ContinuousOn lam' (Set.Icc (0 : ℝ) (1 / 2)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      lam t = algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 (x t) i j)
        (isGraphWeight_stateAdjMatrix 1 2 (x t)).symm (by simp)) := by
  intro x x' L L' lam lam' v
  have hdist : ∀ s : ℝ, -1 < s → ‖x s 0 - x s 1‖ = s + 1 := fun s hs ↦ by
    have hx0 : x s 0 = WithLp.toLp 2 ![0, 0] := by ext k; fin_cases k <;> simp [x]
    have hx1 : x s 1 = WithLp.toLp 2 ![s + 1, 0] := by simp [x]
    rw [hx0, hx1, dist_toLp_fin2, show (0 - (s + 1)) ^ 2 + (0 - 0) ^ 2 = (s + 1) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have hx_deriv : ∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun s ↦ x s i) (x' i) t := fun t i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa [x, x'] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
    · have heq : (fun s : ℝ ↦ x s 1) = fun s : ℝ ↦ (s + 1) • WithLp.toLp 2 ![1, 0] := by
        ext s k; fin_cases k <;> simp [x]
      have hx'1 : x' 1 = WithLp.toLp 2 ![1, 0] := rfl
      rw [heq, hx'1]
      simpa using ((hasDerivAt_id' t).add_const 1).smul_const (WithLp.toLp 2 ![1, 0])
  have hL_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt L (L' t) t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have hne : ∀ i j : Fin 2, i ≠ j → x t i ≠ x t j := fun i j hij h ↦ by
      have h0 : x t 0 - x t 1 ≠ 0 := by rw [← norm_ne_zero_iff, hdist t ht1]; linarith
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact hij rfl
      · exact h0 (sub_eq_zero.mpr h)
      · exact h0 (sub_eq_zero.mpr h.symm)
      · exact hij rfl
    have hneR : ∀ i j : Fin 2, i ≠ j → ‖x t i - x t j‖ ≠ (2 : ℝ) := fun i j hij ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact (hij rfl).elim
      · rw [hdist t ht1]; linarith [ht.2]
      · rw [norm_sub_rev, hdist t ht1]; linarith [ht.2]
      · exact (hij rfl).elim
    exact hasDerivAt_stateLapMatrix 1 2 (hx_deriv t) hne hneR
  have hlam_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt lam (lam' t) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ -(s + 1) / 2) (-1 / 2) t := by
      simpa using (((hasDerivAt_id' t).add_const 1).neg).div_const 2
    convert (hlin.exp).const_mul 2 using 1
    ring
  have hv_norm : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), v t ⬝ᵥ v t = 1 := fun t _ ↦ by
    simp only [dotProduct, Fin.sum_univ_two, v]
    norm_num [← mul_inv, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  have hexp_val : ∀ s : ℝ, -1 < s → s < 1 →
      expCommWeight 1 2 ‖x s 0 - x s 1‖ = Real.exp (-(s + 1) / 2) := fun s hs1 hs2 ↦ by
    have hds := hdist s hs1
    have hle : ‖x s 0 - x s 1‖ ≤ 2 := by rw [hds]; linarith
    rw [expCommWeight_of_le hle, hds]
    congr 1; ring
  have heig_all : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, L s *ᵥ v s = lam s • v s := by
    intro s hs
    have he := hexp_val s hs.1 hs.2
    have hL00 : L s 0 0 = Real.exp (-(s + 1) / 2) := by
      dsimp [L]; rw [stateLapMatrix_apply_self,
        show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton, he]
    have hL11 : L s 1 1 = Real.exp (-(s + 1) / 2) := by
      dsimp [L]; rw [stateLapMatrix_apply_self,
        show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.sum_singleton,
        norm_sub_rev, he]
    have hL01 : L s 0 1 = -Real.exp (-(s + 1) / 2) := by
      dsimp [L]; rw [stateLapMatrix_apply_of_ne _ _ _ (by decide), he]
    have hL10 : L s 1 0 = -Real.exp (-(s + 1) / 2) := by
      dsimp [L]; rw [stateLapMatrix_apply_of_ne _ _ _ (by decide), norm_sub_rev, he]
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hL00, hL01, lam, v]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hL10, hL11, lam, v]; ring
  have heig_ev : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ᶠ s in nhds t, L s *ᵥ v s = lam s • v s := by
    intro t ht
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds t :=
      Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    filter_upwards [hmem] with s hs
    exact heig_all s hs
  have hcont_lam' : ContinuousOn lam' (Set.Icc (0 : ℝ) (1 / 2)) :=
    ((Real.continuous_exp.comp
      ((continuous_id.add continuous_const).neg.div_const 2)).neg).continuousOn
  have hlam_alg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      lam t = algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 (x t) i j)
        (isGraphWeight_stateAdjMatrix 1 2 (x t)).symm (by simp) := by
    intro t ht
    have hw := isGraphWeight_stateAdjMatrix 1 2 (x t)
    have hleast := isLeast_algebraicConnectivity hw (by simp)
    have ha : stateAdjMatrix 1 2 (x t) 0 1 = Real.exp (-(t + 1) / 2) := by
      rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide)]
      exact hexp_val t (by linarith [ht.1]) (by linarith [ht.2])
    have hray : ∀ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 → ∑ i : Fin 2, u i = 0 →
        u ⬝ᵥ (lapMatrix (fun i j ↦ stateAdjMatrix 1 2 (x t) i j) *ᵥ u) = lam t := by
      intro u hu1 hu0
      rw [dotProduct_lapMatrix_mulVec_eq_half_sum hw.symm, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, sub_self, sq, mul_zero, zero_add, add_zero]
      have hw10 : stateAdjMatrix 1 2 (x t) 1 0 = stateAdjMatrix 1 2 (x t) 0 1 := hw.symm 1 0
      have hu01 : u 0 + u 1 = 0 := by simpa [Fin.sum_univ_two] using hu0
      have husq : u 0 * u 0 + u 1 * u 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hu1
      have hu1_eq : u 1 = -u 0 := by linarith
      rw [hw10, ha, hu1_eq]
      rw [hu1_eq] at husq
      have hsq0 : 2 * u 0 ^ 2 = 1 := by
        linarith [show u 0 * u 0 + -u 0 * -u 0 = 2 * u 0 ^ 2 by ring]
      calc (1 / 2 : ℝ) * (Real.exp (-(t + 1) / 2) * ((u 0 - -u 0) * (u 0 - -u 0)) +
              Real.exp (-(t + 1) / 2) * ((-u 0 - u 0) * (-u 0 - u 0)))
          = Real.exp (-(t + 1) / 2) * (2 * (2 * u 0 ^ 2)) := by ring
        _ = 2 * Real.exp (-(t + 1) / 2) := by rw [hsq0]; ring
    have hv0 : ∑ i : Fin 2, v t i = 0 := by simp [Fin.sum_univ_two, v]
    have hmem : lam t ∈ {r : ℝ | ∃ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 ∧ (∑ i : Fin 2, u i = 0) ∧
        r = u ⬝ᵥ (lapMatrix (fun i j ↦ stateAdjMatrix 1 2 (x t) i j) *ᵥ u)} :=
      ⟨v t, hv_norm t ht, hv0, (hray (v t) (hv_norm t ht) hv0).symm⟩
    have hle1 := hleast.2 hmem
    have hle2 : lam t ≤ algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 (x t) i j)
        hw.symm (by simp) := by
      rcases hleast.1 with ⟨u, hu1, hu0, heq⟩
      linarith [hray u hu1 hu0]
    exact le_antisymm hle2 hle1
  refine ⟨hL_deriv, hlam_deriv, fun t _ ↦ hasDerivAt_const t (v 0),
    fun t _ ↦ isSymm_stateLapMatrix 1 2 (x t), hv_norm, heig_ev, hcont_lam', hlam_alg⟩

end SmoothEigenpair

/-! ### 3. Block Laplacian Decomposition -/

section BlockLaplacian

/-- Block representation of an `(n + 1) × (n + 1)` Laplacian obtained by segregating the mobile
agent `Fin.last n` from the `n` stationary agents `Fin.castSucc : Fin n → Fin (n + 1)`:
top-left `Lprev + Matrix.diagonal b`, top-right `-b`, bottom-left `-bᵀ`, and bottom-right
`∑ j : Fin n, b j`. -/
noncomputable def blockLapMatrix {n : ℕ} (Lprev : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases (∑ k : Fin n, b k) (fun j' ↦ -b j') j)
      (fun i' ↦ Fin.lastCases (-b i') (fun j' ↦ (Lprev + Matrix.diagonal b) i' j') j)
      i

/-- Definitional unfolding of `blockLapMatrix`. -/
lemma blockLapMatrix_def {n : ℕ} (Lprev : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    blockLapMatrix Lprev b =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases (∑ k : Fin n, b k) (fun j' ↦ -b j') j)
          (fun i' ↦ Fin.lastCases (-b i') (fun j' ↦ (Lprev + Matrix.diagonal b) i' j') j)
          i := rfl

@[simp, grind =] lemma blockLapMatrix_castSucc_castSucc {n : ℕ}
    (Lprev : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i j : Fin n) :
    blockLapMatrix Lprev b i.castSucc j.castSucc = Lprev i j + if i = j then b i else 0 := by
  simp [blockLapMatrix_def, Matrix.diagonal_apply]

@[simp, grind =] lemma blockLapMatrix_castSucc_last {n : ℕ}
    (Lprev : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    blockLapMatrix Lprev b i.castSucc (Fin.last n) = -b i := by
  simp [blockLapMatrix_def]

@[simp, grind =] lemma blockLapMatrix_last_castSucc {n : ℕ}
    (Lprev : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (j : Fin n) :
    blockLapMatrix Lprev b (Fin.last n) j.castSucc = -b j := by
  simp [blockLapMatrix_def]

@[simp, grind =] lemma blockLapMatrix_last_last {n : ℕ}
    (Lprev : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    blockLapMatrix Lprev b (Fin.last n) (Fin.last n) = ∑ k : Fin n, b k := by
  simp [blockLapMatrix_def]

/-- The top-left `Fin n × Fin n` block of `blockLapMatrix Lprev b` equals
`Lprev + Matrix.diagonal b`. -/
theorem blockLapMatrix_submatrix_castSucc {n : ℕ} (Lprev : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) :
    (blockLapMatrix Lprev b).submatrix Fin.castSucc Fin.castSucc = Lprev + Matrix.diagonal b := by
  ext i j
  simp [Matrix.diagonal_apply]

/-- If `Lprev` is symmetric, then `blockLapMatrix Lprev b` is symmetric. -/
theorem isSymm_blockLapMatrix {n : ℕ} {Lprev : Matrix (Fin n) (Fin n) ℝ} (b : Fin n → ℝ)
    (hL : Lprev.IsSymm) :
    (blockLapMatrix Lprev b).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  cases i using Fin.lastCases with
  | last => cases j using Fin.lastCases <;> simp
  | cast i' =>
    cases j using Fin.lastCases with
    | last => simp
    | cast j' =>
      simp only [blockLapMatrix_castSucc_castSucc, eq_comm]
      rw [hL.apply i' j']
      by_cases hij : i' = j' <;> simp [hij]

private lemma sum_erase_finSucc_castSucc {n : ℕ} (f : Fin (n + 1) → ℝ) (i : Fin n) :
    ∑ k ∈ Finset.univ.erase i.castSucc, f k =
      (∑ j ∈ Finset.univ.erase i, f j.castSucc) + f (Fin.last n) := by
  have h₁ := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i.castSucc)
  have h₂ := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ f j.castSucc) (Finset.mem_univ i)
  rw [Fin.sum_univ_castSucc, ← h₂] at h₁
  linarith

private lemma sum_erase_finSucc_last {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ k ∈ Finset.univ.erase (Fin.last n), f k = ∑ j : Fin n, f j.castSucc := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (Fin.last n))
  rw [Fin.sum_univ_castSucc] at h
  linarith

/-- Block Laplacian decomposition of `lapMatrix w` on `Fin (n + 1)` for any
symmetric weight `w`. -/
theorem lapMatrix_finSucc_eq_blockLapMatrix {n : ℕ} {w : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hw : ∀ i j, w i j = w j i) :
    lapMatrix w =
      blockLapMatrix (lapMatrix (fun i j : Fin n ↦ w i.castSucc j.castSucc))
        (fun i : Fin n ↦ w i.castSucc (Fin.last n)) := by
  ext i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last =>
      rw [lapMatrix_apply_self, blockLapMatrix_last_last, sum_erase_finSucc_last]
      exact Finset.sum_congr rfl fun k _ ↦ hw (Fin.last n) k.castSucc
    | cast j' =>
      rw [lapMatrix_apply_of_ne _ (Fin.castSucc_ne_last j').symm, blockLapMatrix_last_castSucc,
        hw (Fin.last n) j'.castSucc]
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      rw [lapMatrix_apply_of_ne _ (Fin.castSucc_ne_last i'), blockLapMatrix_castSucc_last]
    | cast j' =>
      by_cases hij : i' = j'
      · subst hij
        rw [lapMatrix_apply_self, blockLapMatrix_castSucc_castSucc,
          lapMatrix_apply_self, sum_erase_finSucc_castSucc]
        simp
      · have hijc : i'.castSucc ≠ j'.castSucc := fun h ↦ hij (Fin.castSucc_inj.mp h)
        rw [lapMatrix_apply_of_ne _ hijc, blockLapMatrix_castSucc_castSucc,
          lapMatrix_apply_of_ne _ hij]
        simp [hij]

/-- Two-neighbor block Laplacian specialization: when agent `Fin.last n` is coupled only to two
distinct stationary agents `i₁ ≠ i₂ : Fin n`, the coupling vector reduces to
`Pi.single i₁ (w i₁.castSucc (Fin.last n)) + Pi.single i₂ (w i₂.castSucc (Fin.last n))`. -/
theorem lapMatrix_finSucc_eq_blockLapMatrix_two_neighbors {n : ℕ}
    {w : Fin (n + 1) → Fin (n + 1) → ℝ} (hw : ∀ i j, w i j = w j i)
    {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    (hsupp : ∀ j : Fin n, j ≠ i₁ → j ≠ i₂ → w j.castSucc (Fin.last n) = 0) :
    lapMatrix w =
      blockLapMatrix (lapMatrix (fun i j : Fin n ↦ w i.castSucc j.castSucc))
        (Pi.single i₁ (w i₁.castSucc (Fin.last n)) +
          Pi.single i₂ (w i₂.castSucc (Fin.last n))) := by
  have hb : (fun j : Fin n ↦ w j.castSucc (Fin.last n)) =
      Pi.single i₁ (w i₁.castSucc (Fin.last n)) + Pi.single i₂ (w i₂.castSucc (Fin.last n)) := by
    ext j
    by_cases hj₁ : j = i₁
    · subst hj₁; simp [hi]
    · by_cases hj₂ : j = i₂
      · subst hj₂; simp [Ne.symm hi]
      · simp [hj₁, hj₂, hsupp j hj₁ hj₂]
  rw [lapMatrix_finSucc_eq_blockLapMatrix hw, hb]

/-- Bottom-right diagonal entry `γ = w i₁.castSucc (Fin.last n) + w i₂.castSucc (Fin.last n)` in
the two-neighbor block Laplacian specialization. -/
theorem lapMatrix_finSucc_last_last_two_neighbors {n : ℕ}
    {w : Fin (n + 1) → Fin (n + 1) → ℝ} (hw : ∀ i j, w i j = w j i)
    {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    (hsupp : ∀ j : Fin n, j ≠ i₁ → j ≠ i₂ → w j.castSucc (Fin.last n) = 0) :
    lapMatrix w (Fin.last n) (Fin.last n) =
      w i₁.castSucc (Fin.last n) + w i₂.castSucc (Fin.last n) := by
  rw [lapMatrix_finSucc_eq_blockLapMatrix_two_neighbors hw hi hsupp, blockLapMatrix_last_last]
  simp [Finset.sum_add_distrib]

/-- Block Laplacian decomposition of `stateLapMatrix σ R x` on `Fin (n + 1)` with
stationary sub-Laplacian `stateLapMatrix σ R (x ∘ Fin.castSucc)`. -/
theorem stateLapMatrix_finSucc_eq_blockLapMatrix {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (σ R : ℝ) (x : Fin (n + 1) → E) :
    stateLapMatrix σ R x =
      blockLapMatrix (stateLapMatrix σ R (x ∘ Fin.castSucc))
        (fun i : Fin n ↦ expCommWeight σ R ‖x i.castSucc - x (Fin.last n)‖) := by
  rw [stateLapMatrix_def,
    lapMatrix_finSucc_eq_blockLapMatrix (isGraphWeight_stateAdjMatrix σ R x).symm]
  have hprev : lapMatrix (fun i j : Fin n ↦ stateAdjMatrix σ R x i.castSucc j.castSucc) =
      stateLapMatrix σ R (x ∘ Fin.castSucc) := by
    rw [stateLapMatrix_def]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hijc : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_inj.mp h)
      simp [hij, hijc]
  have hb : (fun i : Fin n ↦ stateAdjMatrix σ R x i.castSucc (Fin.last n)) =
      fun i : Fin n ↦ expCommWeight σ R ‖x i.castSucc - x (Fin.last n)‖ := by
    ext i
    exact stateAdjMatrix_apply_of_ne σ R x (Fin.castSucc_ne_last i)
  rw [hprev, hb]

/-- Invariance of the stationary `Fin n` sub-Laplacian block when only the mobile agent
`Fin.last n` moves. -/
theorem stateLapMatrix_prev_update_last {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (σ R : ℝ) (x : Fin (n + 1) → E) (p' : E) :
    stateLapMatrix σ R ((Function.update x (Fin.last n) p') ∘ Fin.castSucc) =
      stateLapMatrix σ R (x ∘ Fin.castSucc) := by
  have hfun : (Function.update x (Fin.last n) p') ∘ Fin.castSucc = x ∘ Fin.castSucc := by
    ext i
    exact Function.update_of_ne (Fin.castSucc_ne_last i) p' x
  rw [hfun]

end BlockLaplacian

/-! ### 4. Planar Two-Neighbor Reflection Classification and Equidistance Counterexamples -/

section PlanarReflection

/-- Reflection of `q` across the affine line passing through `p₁` and `p₂` in
`EuclideanSpace ℝ (Fin 2)` (fixing `q` when `p₁ = p₂`). -/
noncomputable def reflectAcrossLine (p₁ p₂ q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if p₁ = p₂ then q
  else (2 : ℝ) • (p₁ + (⟪q - p₁, p₂ - p₁⟫_ℝ / ‖p₂ - p₁‖ ^ 2) • (p₂ - p₁)) - q

/-- Definitional unfolding of `reflectAcrossLine`. -/
lemma reflectAcrossLine_def (p₁ p₂ q : EuclideanSpace ℝ (Fin 2)) :
    reflectAcrossLine p₁ p₂ q =
      if p₁ = p₂ then q
      else (2 : ℝ) • (p₁ + (⟪q - p₁, p₂ - p₁⟫_ℝ / ‖p₂ - p₁‖ ^ 2) • (p₂ - p₁)) - q := rfl

@[simp, grind =] lemma reflectAcrossLine_self (p q : EuclideanSpace ℝ (Fin 2)) :
    reflectAcrossLine p p q = q := by
  simp [reflectAcrossLine_def]

lemma reflectAcrossLine_of_ne {p₁ p₂ q : EuclideanSpace ℝ (Fin 2)} (hp : p₁ ≠ p₂) :
    reflectAcrossLine p₁ p₂ q =
      (2 : ℝ) • (p₁ + (⟪q - p₁, p₂ - p₁⟫_ℝ / ‖p₂ - p₁‖ ^ 2) • (p₂ - p₁)) - q := by
  simp [reflectAcrossLine_def, hp]

private lemma reflectAcrossLine_sub_left {p₁ p₂ q : EuclideanSpace ℝ (Fin 2)} (hp : p₁ ≠ p₂) :
    reflectAcrossLine p₁ p₂ q - p₁ =
      (2 * (⟪q - p₁, p₂ - p₁⟫_ℝ / ‖p₂ - p₁‖ ^ 2)) • (p₂ - p₁) - (q - p₁) := by
  rw [reflectAcrossLine_of_ne hp, smul_add, smul_smul, two_smul]
  abel

private lemma inner_reflectAcrossLine_sub_left {p₁ p₂ q : EuclideanSpace ℝ (Fin 2)} (hp : p₁ ≠ p₂) :
    ⟪reflectAcrossLine p₁ p₂ q - p₁, p₂ - p₁⟫_ℝ = ⟪q - p₁, p₂ - p₁⟫_ℝ := by
  have hnorm : ‖p₂ - p₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.symm)
  rw [reflectAcrossLine_sub_left hp, inner_sub_left, inner_smul_left, starRingEnd_apply,
    star_trivial, real_inner_self_eq_norm_sq]
  field_simp [hnorm]
  ring

/-- `reflectAcrossLine p₁ p₂` is involutive for all `p₁, p₂`. -/
theorem reflectAcrossLine_involutive (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    Function.Involutive (reflectAcrossLine p₁ p₂) := by
  intro q
  by_cases hp : p₁ = p₂
  · subst hp; simp
  · have hsub : reflectAcrossLine p₁ p₂ (reflectAcrossLine p₁ p₂ q) - p₁ = q - p₁ := by
      rw [reflectAcrossLine_sub_left hp, inner_reflectAcrossLine_sub_left hp,
        reflectAcrossLine_sub_left hp]
      abel
    exact sub_left_inj.mp hsub

private lemma norm_sub_sq_eq (w d : EuclideanSpace ℝ (Fin 2)) :
    ‖w - d‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, d⟫_ℝ + ‖d‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right]
  rw [real_inner_comm d w]
  ring

private lemma norm_reflect_vec_sq {u d : EuclideanSpace ℝ (Fin 2)} (hd : ‖d‖ ≠ 0) :
    ‖(2 * (⟪u, d⟫_ℝ / ‖d‖ ^ 2)) • d - u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm d u]
  field_simp [hd]
  ring

/-- `reflectAcrossLine p₁ p₂` preserves distances to `p₁`. -/
theorem norm_sub_reflectAcrossLine_left (p₁ p₂ q : EuclideanSpace ℝ (Fin 2)) :
    ‖p₁ - reflectAcrossLine p₁ p₂ q‖ = ‖p₁ - q‖ := by
  by_cases hp : p₁ = p₂
  · subst hp; simp
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_rev p₁, norm_sub_rev p₁ q,
      reflectAcrossLine_sub_left hp]
    exact norm_reflect_vec_sq (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hp)))

/-- `reflectAcrossLine p₁ p₂` preserves distances to `p₂`. -/
theorem norm_sub_reflectAcrossLine_right (p₁ p₂ q : EuclideanSpace ℝ (Fin 2)) :
    ‖p₂ - reflectAcrossLine p₁ p₂ q‖ = ‖p₂ - q‖ := by
  by_cases hp : p₁ = p₂
  · subst hp; simp
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_rev p₂, norm_sub_rev p₂ q]
    set w₁ := reflectAcrossLine p₁ p₂ q - p₁
    set w₂ := q - p₁
    set d := p₂ - p₁
    have hsplit : ∀ w : EuclideanSpace ℝ (Fin 2), w - p₂ = (w - p₁) - d := fun w ↦ by
      dsimp [d]; abel
    have hnorm : ‖w₁‖ ^ 2 = ‖w₂‖ ^ 2 := by
      dsimp [w₁, w₂]
      rw [norm_sub_rev _ p₁, norm_sub_rev q p₁, norm_sub_reflectAcrossLine_left]
    have hinner : ⟪w₁, d⟫_ℝ = ⟪w₂, d⟫_ℝ := inner_reflectAcrossLine_sub_left hp
    rw [hsplit (reflectAcrossLine p₁ p₂ q), hsplit q]
    change ‖w₁ - d‖ ^ 2 = ‖w₂ - d‖ ^ 2
    rw [norm_sub_sq_eq w₁ d, norm_sub_sq_eq w₂ d, hnorm, hinner]

/-- For distinct points `p₁ ≠ p₂`, `reflectAcrossLine p₁ p₂ q = q` if and only if `p₁, p₂, q` are
collinear. -/
theorem reflectAcrossLine_eq_self_iff {p₁ p₂ q : EuclideanSpace ℝ (Fin 2)} (hp : p₁ ≠ p₂) :
    reflectAcrossLine p₁ p₂ q = q ↔
      Collinear ℝ ({p₁, p₂, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hd : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr hp.symm
  have hd2 : ‖p₂ - p₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  constructor
  · intro hself
    have hsub : reflectAcrossLine p₁ p₂ q - p₁ = q - p₁ := by rw [hself]
    rw [reflectAcrossLine_sub_left hp, sub_eq_iff_eq_add, ← two_smul ℝ (q - p₁)] at hsub
    have h2 : (2 : ℝ) • ((⟪q - p₁, p₂ - p₁⟫_ℝ / ‖p₂ - p₁‖ ^ 2) • (p₂ - p₁)) =
        (2 : ℝ) • (q - p₁) := by
      rw [smul_smul]; exact hsub
    have hu : (⟪q - p₁, p₂ - p₁⟫_ℝ / ‖p₂ - p₁‖ ^ 2) • (p₂ - p₁) = q - p₁ :=
      smul_right_injective (EuclideanSpace ℝ (Fin 2)) two_ne_zero h2
    rw [collinear_iff_of_mem (by simp : p₁ ∈ ({p₁, p₂, q} : Set (EuclideanSpace ℝ (Fin 2))))]
    refine ⟨p₂ - p₁, fun p hpm ↦ ?_⟩
    rcases hpm with rfl | rfl | hq
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · subst hq
      exact ⟨⟪p - p₁, p₂ - p₁⟫_ℝ / ‖p₂ - p₁‖ ^ 2, by simp [hu]⟩
  · intro hcol
    rw [collinear_iff_of_mem
      (by simp : p₁ ∈ ({p₁, p₂, q} : Set (EuclideanSpace ℝ (Fin 2))))] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r₂, hr₂⟩ := hv p₂ (by simp)
    obtain ⟨r₃, hr₃⟩ := hv q (by simp)
    have hr₂' : p₂ - p₁ = r₂ • v := by simp [hr₂]
    have hr₃' : q - p₁ = r₃ • v := by simp [hr₃]
    have hr₂_ne : r₂ ≠ 0 := fun h ↦ by
      rw [h, zero_smul] at hr₂'
      exact hd hr₂'
    have hu : q - p₁ = (r₃ / r₂) • (p₂ - p₁) := by
      rw [hr₂', hr₃', smul_smul, div_mul_cancel₀ _ hr₂_ne]
    have hcoeff : ⟪q - p₁, p₂ - p₁⟫_ℝ / ‖p₂ - p₁‖ ^ 2 = r₃ / r₂ := by
      rw [hu, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ hd2]
    apply sub_left_inj.mp
    rw [reflectAcrossLine_sub_left hp, hcoeff, ← smul_smul, ← hu, two_smul]
    abel

private noncomputable def rot90 (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -u 1 else u 0)

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_mul_eq_inner_sq_add_rot90 (u d : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 * ‖d‖ ^ 2 = ⟪u, d⟫_ℝ ^ 2 + ⟪u, rot90 d⟫_ℝ ^ 2 := by
  simp only [norm_sq_fin2, inner_fin2, rot90]
  change (u 0 ^ 2 + u 1 ^ 2) * (d 0 ^ 2 + d 1 ^ 2) =
    (u 0 * d 0 + u 1 * d 1) ^ 2 + (u 0 * (-d 1) + u 1 * d 0) ^ 2
  ring

private lemma norm_sq_smul_eq_proj_add_rot90 (u d : EuclideanSpace ℝ (Fin 2)) :
    ‖d‖ ^ 2 • u = ⟪u, d⟫_ℝ • d + ⟪u, rot90 d⟫_ℝ • rot90 d := by
  ext i
  fin_cases i
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, norm_sq_fin2, inner_fin2, rot90]
    change (d 0 ^ 2 + d 1 ^ 2) * u 0 =
      (u 0 * d 0 + u 1 * d 1) * d 0 + (u 0 * (-d 1) + u 1 * d 0) * (-d 1)
    ring
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, norm_sq_fin2, inner_fin2, rot90]
    change (d 0 ^ 2 + d 1 ^ 2) * u 1 =
      (u 0 * d 0 + u 1 * d 1) * d 1 + (u 0 * (-d 1) + u 1 * d 0) * d 0
    ring

/-- Exact planar two-circle intersection characterization: for distinct centers `p₁ ≠ p₂` in
`EuclideanSpace ℝ (Fin 2)`, `q'` has the same distances to `p₁` and `p₂` as `q` if and only if
`q' = q` or `q' = reflectAcrossLine p₁ p₂ q`. -/
theorem eq_or_eq_reflectAcrossLine_iff {p₁ p₂ q q' : EuclideanSpace ℝ (Fin 2)} (hp : p₁ ≠ p₂) :
    (‖p₁ - q'‖ = ‖p₁ - q‖ ∧ ‖p₂ - q'‖ = ‖p₂ - q‖) ↔
      q' = q ∨ q' = reflectAcrossLine p₁ p₂ q := by
  constructor
  · rintro ⟨h₁, h₂⟩
    set d := p₂ - p₁
    set u := q - p₁
    set u' := q' - p₁
    have hd : d ≠ 0 := sub_ne_zero.mpr hp.symm
    have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
    have hu_sq : ‖u'‖ ^ 2 = ‖u‖ ^ 2 := by
      have h1' : ‖u'‖ = ‖u‖ := by simpa [u', u, norm_sub_rev] using h₁
      rw [h1']
    have hud_sq : ‖u' - d‖ ^ 2 = ‖u - d‖ ^ 2 := by
      have h2' : ‖u' - d‖ = ‖u - d‖ := by
        have hsub' : u' - d = q' - p₂ := by simp [u', d]
        have hsub : u - d = q - p₂ := by simp [u, d]
        simpa [hsub', hsub, norm_sub_rev] using h₂
      rw [h2']
    have hinner_d : ⟪u', d⟫_ℝ = ⟪u, d⟫_ℝ := by
      linarith [norm_sub_sq_eq u' d, norm_sub_sq_eq u d, hu_sq, hud_sq]
    have hrot_sq : ⟪u', rot90 d⟫_ℝ ^ 2 = ⟪u, rot90 d⟫_ℝ ^ 2 := by
      have hl := norm_sq_mul_eq_inner_sq_add_rot90 u' d
      have hr := norm_sq_mul_eq_inner_sq_add_rot90 u d
      rw [hu_sq, hinner_d] at hl
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrot_sq with hrot | hrot
    · left
      have hsmul : ‖d‖ ^ 2 • u' = ‖d‖ ^ 2 • u := by
        rw [norm_sq_smul_eq_proj_add_rot90 u' d, norm_sq_smul_eq_proj_add_rot90 u d,
          hinner_d, hrot]
      exact sub_left_inj.mp (smul_right_injective (EuclideanSpace ℝ (Fin 2)) hd2 hsmul)
    · right
      have hsmul : ‖d‖ ^ 2 • u' = (2 * ⟪u, d⟫_ℝ) • d - ‖d‖ ^ 2 • u := by
        rw [norm_sq_smul_eq_proj_add_rot90 u' d, norm_sq_smul_eq_proj_add_rot90 u d,
          hinner_d, hrot]
        module
      have hrhs : ‖d‖ ^ 2 • (reflectAcrossLine p₁ p₂ q - p₁) =
          (2 * ⟪u, d⟫_ℝ) • d - ‖d‖ ^ 2 • u := by
        have hnorm : ‖p₂ - p₁‖ ≠ 0 := norm_ne_zero_iff.mpr hd
        rw [reflectAcrossLine_sub_left hp, smul_sub, smul_smul,
          show ‖d‖ ^ 2 * (2 * (⟪q - p₁, p₂ - p₁⟫_ℝ / ‖p₂ - p₁‖ ^ 2)) = 2 * ⟪u, d⟫_ℝ by
            dsimp [u, d]; field_simp [hnorm]]
      have hsmul2 : ‖d‖ ^ 2 • u' = ‖d‖ ^ 2 • (reflectAcrossLine p₁ p₂ q - p₁) :=
        hsmul.trans hrhs.symm
      exact sub_left_inj.mp (smul_right_injective (EuclideanSpace ℝ (Fin 2)) hd2 hsmul2)
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨norm_sub_reflectAcrossLine_left p₁ p₂ q, norm_sub_reflectAcrossLine_right p₁ p₂ q⟩

/-- Exact two-neighbor Laplacian preservation classification in `EuclideanSpace ℝ (Fin 2)`: when
`σ > 0`, `R > 0`, two distinct neighbors `i₁, i₂` satisfy `x i₁.castSucc ≠ x i₂.castSucc` and lie
within range `R` of `x (Fin.last n)`, and all other agents remain strictly outside range `R` at
both `x (Fin.last n)` and `p'`, updating agent `Fin.last n` to `p'` preserves
`stateLapMatrix σ R` if and only if `p'` is either `x (Fin.last n)` or its
reflection across the line through `x i₁.castSucc` and `x i₂.castSucc`. -/
theorem stateLapMatrix_update_last_eq_iff_of_two_neighbors {n : ℕ} {σ R : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) {x : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)} {i₁ i₂ : Fin n}
    (hxne : x i₁.castSucc ≠ x i₂.castSucc) {p' : EuclideanSpace ℝ (Fin 2)}
    (h₁ : ‖x i₁.castSucc - x (Fin.last n)‖ ≤ R)
    (h₂ : ‖x i₂.castSucc - x (Fin.last n)‖ ≤ R)
    (hfar_x : ∀ j : Fin n, j ≠ i₁ → j ≠ i₂ → R < ‖x j.castSucc - x (Fin.last n)‖)
    (hfar_p : ∀ j : Fin n, j ≠ i₁ → j ≠ i₂ → R < ‖x j.castSucc - p'‖) :
    stateLapMatrix σ R (Function.update x (Fin.last n) p') = stateLapMatrix σ R x ↔
      p' = x (Fin.last n) ∨
        p' = reflectAcrossLine (x i₁.castSucc) (x i₂.castSucc) (x (Fin.last n)) := by
  let x' := Function.update x (Fin.last n) p'
  constructor
  · intro hL
    have hdist_eq : ∀ i : Fin n, ‖x i.castSucc - x (Fin.last n)‖ ≤ R →
        ‖x i.castSucc - p'‖ = ‖x i.castSucc - x (Fin.last n)‖ := fun i hiR ↦ by
      have hentry := congrFun (congrFun hL i.castSucc) (Fin.last n)
      rw [stateLapMatrix_apply_of_ne σ R x' (Fin.castSucc_ne_last i),
        stateLapMatrix_apply_of_ne σ R x (Fin.castSucc_ne_last i)] at hentry
      have hupd : x' i.castSucc = x i.castSucc :=
        Function.update_of_ne (Fin.castSucc_ne_last i) p' x
      have hlast : x' (Fin.last n) = p' := Function.update_self (Fin.last n) p' x
      rw [hupd, hlast] at hentry
      have hexp_eq : expCommWeight σ R ‖x i.castSucc - p'‖ =
          expCommWeight σ R ‖x i.castSucc - x (Fin.last n)‖ := by linarith
      have hpos : 0 < expCommWeight σ R ‖x i.castSucc - p'‖ :=
        hexp_eq ▸ expCommWeight_pos_of_le hiR
      have hpR : ‖x i.castSucc - p'‖ ≤ R := by
        by_contra hgt
        rw [expCommWeight_of_gt (lt_of_not_ge hgt)] at hpos
        exact lt_irrefl 0 hpos
      exact (injOn_expCommWeight hσ hR) ⟨norm_nonneg _, hpR⟩ ⟨norm_nonneg _, hiR⟩ hexp_eq
    exact (eq_or_eq_reflectAcrossLine_iff hxne).mp ⟨hdist_eq i₁ h₁, hdist_eq i₂ h₂⟩
  · intro hpos
    have hdist₁ : ‖x i₁.castSucc - p'‖ = ‖x i₁.castSucc - x (Fin.last n)‖ := by
      rcases hpos with rfl | rfl
      · rfl
      · exact norm_sub_reflectAcrossLine_left _ _ _
    have hdist₂ : ‖x i₂.castSucc - p'‖ = ‖x i₂.castSucc - x (Fin.last n)‖ := by
      rcases hpos with rfl | rfl
      · rfl
      · exact norm_sub_reflectAcrossLine_right _ _ _
    rw [stateLapMatrix_finSucc_eq_blockLapMatrix σ R x',
      stateLapMatrix_finSucc_eq_blockLapMatrix σ R x, stateLapMatrix_prev_update_last]
    have hb : (fun i : Fin n ↦ expCommWeight σ R ‖x' i.castSucc - x' (Fin.last n)‖) =
        fun i : Fin n ↦ expCommWeight σ R ‖x i.castSucc - x (Fin.last n)‖ := by
      ext j
      dsimp only [x']
      rw [Function.update_of_ne (Fin.castSucc_ne_last j) p' x,
        Function.update_self (Fin.last n) p' x]
      by_cases hj₁ : j = i₁
      · subst hj₁; rw [hdist₁]
      · by_cases hj₂ : j = i₂
        · subst hj₂; rw [hdist₂]
        · rw [expCommWeight_of_gt (hfar_p j hj₁ hj₂), expCommWeight_of_gt (hfar_x j hj₁ hj₂)]
    rw [hb]

/-! ##### Concrete Planar Witnesses and Equidistance Counterexamples -/

private lemma supportGraph_adj_state_iff {V : Type*} [Finite V] [DecidableEq V]
    (σ R : ℝ) (x : V → EuclideanSpace ℝ (Fin 2)) {i j : V} (hij : i ≠ j)
    (hdist : ‖x i - x j‖ ≤ R) :
    (supportGraph (fun a b ↦ stateAdjMatrix σ R x a b)
      (isGraphWeight_stateAdjMatrix σ R x)).Adj i j := by
  rw [supportGraph_adj, stateAdjMatrix_apply_of_ne σ R x hij]
  exact expCommWeight_pos_of_le hdist

private lemma fin3_connected_of_adj_last (σ R : ℝ) (x : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (h02 : ‖x 0 - x 2‖ ≤ R) (h12 : ‖x 1 - x 2‖ ≤ R) :
    (supportGraph (fun i j ↦ stateAdjMatrix σ R x i j)
      (isGraphWeight_stateAdjMatrix σ R x)).Connected := by
  have a02 := supportGraph_adj_state_iff σ R x (by decide) h02
  have a12 := supportGraph_adj_state_iff σ R x (by decide) h12
  refine ⟨fun a b ↦ ?_⟩
  have r2 : ∀ v : Fin 3, (supportGraph (fun i j ↦ stateAdjMatrix σ R x i j)
      (isGraphWeight_stateAdjMatrix σ R x)).Reachable 2 v := fun v ↦ by
    fin_cases v
    · exact a02.symm.reachable
    · exact a12.symm.reachable
    · exact SimpleGraph.Reachable.refl 2
  exact (r2 a).symm.trans (r2 b)

private lemma refl_toLp_x_axis {x₁ x₂ : ℝ} (hne : x₁ ≠ x₂) (q₁ q₂ : ℝ) :
    reflectAcrossLine (WithLp.toLp 2 ![x₁, 0]) (WithLp.toLp 2 ![x₂, 0])
      (WithLp.toLp 2 ![q₁, q₂]) = WithLp.toLp 2 ![q₁, -q₂] := by
  have hp : WithLp.toLp 2 ![x₁, 0] ≠ WithLp.toLp 2 ![x₂, 0] := fun h ↦
    hne (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
  have hdiff : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [reflectAcrossLine_of_ne hp]
  ext k
  fin_cases k
  · simp [inner_fin2, norm_sq_fin2]
    field_simp [hdiff]
    ring
  · simp [inner_fin2, norm_sq_fin2]

private lemma fin3_refl_x_axis_spec {x : Fin 3 → EuclideanSpace ℝ (Fin 2)} {R x₀ x₁ q₁ q₂ : ℝ}
    (hR : 0 < R) (hx0 : x 0 = WithLp.toLp 2 ![x₀, 0]) (hx1 : x 1 = WithLp.toLp 2 ![x₁, 0])
    (hx2 : x (Fin.last 2) = WithLp.toLp 2 ![q₁, q₂]) (hxne01 : x₀ ≠ x₁) (hq2 : q₂ ≠ 0)
    (h02 : ‖x 0 - x (Fin.last 2)‖ ≤ R) (h12 : ‖x 1 - x (Fin.last 2)‖ ≤ R) :
    let x' := Function.update x (Fin.last 2) (reflectAcrossLine (x 0) (x 1) (x (Fin.last 2)))
    x' (Fin.last 2) ≠ x (Fin.last 2) ∧
    0 < algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 R x i j)
      (isGraphWeight_stateAdjMatrix 1 R x).symm (by simp) ∧
    stateLapMatrix 1 R x' = stateLapMatrix 1 R x ∧
    algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 R x' i j)
        (isGraphWeight_stateAdjMatrix 1 R x').symm (by simp) =
      algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 R x i j)
        (isGraphWeight_stateAdjMatrix 1 R x).symm (by simp) := by
  intro x'
  have hrefl : reflectAcrossLine (x 0) (x 1) (x (Fin.last 2)) = WithLp.toLp 2 ![q₁, -q₂] := by
    rw [hx0, hx1, hx2]; exact refl_toLp_x_axis hxne01 q₁ q₂
  have hne_pos : x' (Fin.last 2) ≠ x (Fin.last 2) := by
    have hx'2 : x' (Fin.last 2) = WithLp.toLp 2 ![q₁, -q₂] :=
      (Function.update_self _ _ _).trans hrefl
    rw [hx'2, hx2]
    intro h
    have hc : -q₂ = q₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    exact hq2 (by linarith)
  have hpos : 0 < algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 R x i j)
      (isGraphWeight_stateAdjMatrix 1 R x).symm (by simp) :=
    (algebraicConnectivity_pos_iff_connected _ (by simp)).mpr
      (fin3_connected_of_adj_last 1 R x h02 h12)
  have hxne : x (0 : Fin 2).castSucc ≠ x (1 : Fin 2).castSucc := fun h ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
      show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hx0, hx1] at hc
    exact hxne01 hc
  have hfar : ∀ j : Fin 2, j ≠ 0 → j ≠ 1 → ∀ q, R < ‖x j.castSucc - q‖ := fun j hj0 hj1 _ ↦ by
    omega
  have hLap : stateLapMatrix 1 R x' = stateLapMatrix 1 R x :=
    (stateLapMatrix_update_last_eq_iff_of_two_neighbors zero_lt_one hR hxne h02 h12
      (fun j hj0 hj1 ↦ hfar j hj0 hj1 _) (fun j hj0 hj1 ↦ hfar j hj0 hj1 _)).mpr (Or.inr rfl)
  have hAlg : algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 R x' i j)
      (isGraphWeight_stateAdjMatrix 1 R x').symm (by simp) =
      algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 R x i j)
      (isGraphWeight_stateAdjMatrix 1 R x).symm (by simp) :=
    algebraicConnectivity_eq_of_lapMatrix_eq _ _ (by simp)
      (by simpa [← stateLapMatrix_def] using hLap)
  exact ⟨hne_pos, hpos, hLap, hAlg⟩

/-- Connected three-agent planar configuration on `Fin 3` at `(0, 0)`, `(1, 0)`, `(0, 1)` with
neighbors `{0, 1}` of mobile agent `2`. -/
noncomputable def planarTwoNeighborWitness3 : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![0, 1]

/-- Reflected three-agent planar configuration on `Fin 3` obtained by reflecting agent `2` across
the line through `0` and `1` to `(0, -1)`. -/
noncomputable def planarTwoNeighborWitness3' : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  Function.update planarTwoNeighborWitness3 (Fin.last 2)
    (reflectAcrossLine (planarTwoNeighborWitness3 0) (planarTwoNeighborWitness3 1)
      (planarTwoNeighborWitness3 (Fin.last 2)))

/-- Verification of the `Fin 3` planar reflection witness: `3'` is a distinct position from `3`,
the support graph is connected (`0 < algebraicConnectivity`), and both `stateLapMatrix` and
`algebraicConnectivity` are preserved at `σ = 1, R = 2`. -/
theorem planarTwoNeighborWitness3_properties :
    planarTwoNeighborWitness3' (Fin.last 2) ≠ planarTwoNeighborWitness3 (Fin.last 2) ∧
    0 < algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 planarTwoNeighborWitness3 i j)
      (isGraphWeight_stateAdjMatrix 1 2 planarTwoNeighborWitness3).symm (by simp) ∧
    stateLapMatrix 1 2 planarTwoNeighborWitness3' = stateLapMatrix 1 2 planarTwoNeighborWitness3 ∧
    algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 planarTwoNeighborWitness3' i j)
        (isGraphWeight_stateAdjMatrix 1 2 planarTwoNeighborWitness3').symm (by simp) =
      algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 planarTwoNeighborWitness3 i j)
        (isGraphWeight_stateAdjMatrix 1 2 planarTwoNeighborWitness3).symm (by simp) :=
  fin3_refl_x_axis_spec (x := planarTwoNeighborWitness3) (R := 2)
    (x₀ := 0) (x₁ := 1) (q₁ := 0) (q₂ := 1) zero_lt_two rfl rfl rfl (by norm_num) (by norm_num)
    (dist_toLp_fin2_le (by norm_num) (by norm_num))
    (dist_toLp_fin2_le (by norm_num) (by norm_num))

/-- Four-agent planar configuration on `Fin 4` modeling the two-neighbor placement with stationary
non-neighbor `0` at `(-3 / 2, 0)`, neighbors `1` at `(0, 0)` and `2` at `(1, 0)`, and mobile
agent `3` at `(1, 1)`. -/
noncomputable def planarTwoNeighborWitness4 : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![-3 / 2, 0]
  | 1 => WithLp.toLp 2 ![0, 0]
  | 2 => WithLp.toLp 2 ![1, 0]
  | 3 => WithLp.toLp 2 ![1, 1]

/-- Reflected four-agent planar configuration on `Fin 4` obtained by reflecting agent `3` across
the line through neighbors `1` and `2` to `(1, -1)`. -/
noncomputable def planarTwoNeighborWitness4' : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  Function.update planarTwoNeighborWitness4 (Fin.last 3)
    (reflectAcrossLine (planarTwoNeighborWitness4 1) (planarTwoNeighborWitness4 2)
      (planarTwoNeighborWitness4 (Fin.last 3)))

/-- Verification of the `Fin 4` planar reflection witness: `3'` differs from `3`, `0` remains
strictly outside communication range `R = 2` from both `3` and `3'`, the support graph is
connected (`0 < algebraicConnectivity`), and both `stateLapMatrix` and `algebraicConnectivity` are
preserved at `σ = 1, R = 2`. -/
theorem planarTwoNeighborWitness4_properties :
    planarTwoNeighborWitness4' (Fin.last 3) ≠ planarTwoNeighborWitness4 (Fin.last 3) ∧
    0 < algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 planarTwoNeighborWitness4 i j)
      (isGraphWeight_stateAdjMatrix 1 2 planarTwoNeighborWitness4).symm (by simp) ∧
    stateLapMatrix 1 2 planarTwoNeighborWitness4' = stateLapMatrix 1 2 planarTwoNeighborWitness4 ∧
    algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 planarTwoNeighborWitness4' i j)
        (isGraphWeight_stateAdjMatrix 1 2 planarTwoNeighborWitness4').symm (by simp) =
      algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 planarTwoNeighborWitness4 i j)
        (isGraphWeight_stateAdjMatrix 1 2 planarTwoNeighborWitness4).symm (by simp) := by
  have hrefl : reflectAcrossLine (planarTwoNeighborWitness4 1) (planarTwoNeighborWitness4 2)
      (planarTwoNeighborWitness4 (Fin.last 3)) = WithLp.toLp 2 ![1, -1] :=
    refl_toLp_x_axis (by norm_num) 1 1
  have hne_pos : planarTwoNeighborWitness4' (Fin.last 3) ≠
      planarTwoNeighborWitness4 (Fin.last 3) := by
    rw [planarTwoNeighborWitness4', Function.update_self, hrefl]
    intro h
    have hc : (-1 : ℝ) = 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num at hc
  have h13 : ‖planarTwoNeighborWitness4 1 - planarTwoNeighborWitness4 (Fin.last 3)‖ ≤ (2 : ℝ) :=
    dist_toLp_fin2_le (by norm_num) (by norm_num)
  have h23 : ‖planarTwoNeighborWitness4 2 - planarTwoNeighborWitness4 (Fin.last 3)‖ ≤ (2 : ℝ) :=
    dist_toLp_fin2_le (by norm_num) (by norm_num)
  have hconn : (supportGraph (fun i j ↦ stateAdjMatrix 1 2 planarTwoNeighborWitness4 i j)
      (isGraphWeight_stateAdjMatrix 1 2 planarTwoNeighborWitness4)).Connected := by
    have a01 := supportGraph_adj_state_iff 1 2 planarTwoNeighborWitness4 (i := 0) (j := 1)
      (by decide) (dist_toLp_fin2_le (x₁ := -3 / 2) (y₁ := 0) (x₂ := 0) (y₂ := 0)
        (by norm_num) (by norm_num))
    have a12 := supportGraph_adj_state_iff 1 2 planarTwoNeighborWitness4 (i := 1) (j := 2)
      (by decide) (dist_toLp_fin2_le (x₁ := 0) (y₁ := 0) (x₂ := 1) (y₂ := 0)
        (by norm_num) (by norm_num))
    have a13 := supportGraph_adj_state_iff 1 2 planarTwoNeighborWitness4 (by decide) h13
    refine ⟨fun a b ↦ ?_⟩
    have r1 : ∀ v : Fin 4, (supportGraph
        (fun i j ↦ stateAdjMatrix 1 2 planarTwoNeighborWitness4 i j)
        (isGraphWeight_stateAdjMatrix 1 2 planarTwoNeighborWitness4)).Reachable 1 v := fun v ↦ by
      fin_cases v <;> first | exact a01.symm.reachable | exact SimpleGraph.Reachable.refl 1 |
        exact a12.reachable | exact a13.reachable
    exact (r1 a).symm.trans (r1 b)
  have hpos : 0 < algebraicConnectivity
      (fun i j ↦ stateAdjMatrix 1 2 planarTwoNeighborWitness4 i j)
      (isGraphWeight_stateAdjMatrix 1 2 planarTwoNeighborWitness4).symm (by simp) :=
    (algebraicConnectivity_pos_iff_connected _ (by simp)).mpr hconn
  have hxne : planarTwoNeighborWitness4 (1 : Fin 3).castSucc ≠
      planarTwoNeighborWitness4 (2 : Fin 3).castSucc := fun h ↦ by
    have hc : (0 : ℝ) = 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at hc
  have hfar_x : ∀ j : Fin 3, j ≠ 1 → j ≠ 2 → (2 : ℝ) <
      ‖planarTwoNeighborWitness4 j.castSucc - planarTwoNeighborWitness4 (Fin.last 3)‖ :=
    fun j hj1 hj2 ↦ by
      have hj0 : j = 0 := by omega
      subst hj0; exact lt_dist_toLp_fin2 (by norm_num)
  have hfar_p : ∀ j : Fin 3, j ≠ 1 → j ≠ 2 → (2 : ℝ) <
      ‖planarTwoNeighborWitness4 j.castSucc -
        reflectAcrossLine (planarTwoNeighborWitness4 1) (planarTwoNeighborWitness4 2)
          (planarTwoNeighborWitness4 (Fin.last 3))‖ := fun j hj1 hj2 ↦ by
      have hj0 : j = 0 := by omega
      subst hj0; rw [hrefl]; exact lt_dist_toLp_fin2 (by norm_num)
  have hLap : stateLapMatrix 1 2 planarTwoNeighborWitness4' =
      stateLapMatrix 1 2 planarTwoNeighborWitness4 :=
    (stateLapMatrix_update_last_eq_iff_of_two_neighbors zero_lt_one zero_lt_two
      hxne h13 h23 hfar_x hfar_p).mpr (Or.inr rfl)
  exact ⟨hne_pos, hpos, hLap, algebraicConnectivity_eq_of_lapMatrix_eq _ _ (by simp)
    (by simpa [← stateLapMatrix_def] using hLap)⟩

/-- Counterexample configuration on `Fin 3` (`(0, 0), (3, 0), (1, 1)` with `σ = 1, R = 5 / 2`)
where moving agent `2` to its reflection `(1, -1)` preserves `stateLapMatrix` and
`algebraicConnectivity` even though the distances to neighbors `0` and `1` are unequal. -/
noncomputable def planarEquidistNotNecWitness : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![3, 0]
  | 2 => WithLp.toLp 2 ![1, 1]

/-- Reflected configuration of `planarEquidistNotNecWitness` placing agent `2` at
`(1, -1)`. -/
noncomputable def planarEquidistNotNecWitness' : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  Function.update planarEquidistNotNecWitness (Fin.last 2)
    (reflectAcrossLine (planarEquidistNotNecWitness 0) (planarEquidistNotNecWitness 1)
      (planarEquidistNotNecWitness (Fin.last 2)))

/-- Non-necessity counterexample: on `planarEquidistNotNecWitness` and its distinct
reflection `planarEquidistNotNecWitness'` at `σ = 1, R = 5 / 2`, the network is
connected and preserves both `stateLapMatrix` and `algebraicConnectivity`, while
`‖x 0 - x 2‖ ≠ ‖x 1 - x 2‖` and `‖x' 0 - x' 2‖ ≠ ‖x' 1 - x' 2‖` (including the explicit
coordinate squares). -/
theorem planarEquidistance_not_necessary :
    planarEquidistNotNecWitness' (Fin.last 2) ≠ planarEquidistNotNecWitness (Fin.last 2) ∧
    0 < algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 (5 / 2) planarEquidistNotNecWitness i j)
      (isGraphWeight_stateAdjMatrix 1 (5 / 2) planarEquidistNotNecWitness).symm (by simp) ∧
    stateLapMatrix 1 (5 / 2) planarEquidistNotNecWitness' =
      stateLapMatrix 1 (5 / 2) planarEquidistNotNecWitness ∧
    algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 (5 / 2) planarEquidistNotNecWitness' i j)
        (isGraphWeight_stateAdjMatrix 1 (5 / 2) planarEquidistNotNecWitness').symm (by simp) =
      algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 (5 / 2) planarEquidistNotNecWitness i j)
        (isGraphWeight_stateAdjMatrix 1 (5 / 2) planarEquidistNotNecWitness).symm (by simp) ∧
    ‖planarEquidistNotNecWitness 0 - planarEquidistNotNecWitness (Fin.last 2)‖ ≠
      ‖planarEquidistNotNecWitness 1 - planarEquidistNotNecWitness (Fin.last 2)‖ ∧
    ‖planarEquidistNotNecWitness' 0 - planarEquidistNotNecWitness' (Fin.last 2)‖ ≠
      ‖planarEquidistNotNecWitness' 1 - planarEquidistNotNecWitness' (Fin.last 2)‖ ∧
    (planarEquidistNotNecWitness' 0 0 - planarEquidistNotNecWitness' (Fin.last 2) 0) ^ 2 +
        (planarEquidistNotNecWitness' 0 1 - planarEquidistNotNecWitness' (Fin.last 2) 1) ^ 2 ≠
      (planarEquidistNotNecWitness' 1 0 - planarEquidistNotNecWitness' (Fin.last 2) 0) ^ 2 +
        (planarEquidistNotNecWitness' 1 1 - planarEquidistNotNecWitness' (Fin.last 2) 1) ^ 2 := by
  have h02 :
      ‖planarEquidistNotNecWitness 0 - planarEquidistNotNecWitness (Fin.last 2)‖ ≤ (5 / 2 : ℝ) :=
    dist_toLp_fin2_le (by norm_num) (by norm_num)
  have h12 :
      ‖planarEquidistNotNecWitness 1 - planarEquidistNotNecWitness (Fin.last 2)‖ ≤ (5 / 2 : ℝ) :=
    dist_toLp_fin2_le (by norm_num) (by norm_num)
  obtain ⟨hne_pos, hpos, hLap, hAlg⟩ := fin3_refl_x_axis_spec (x := planarEquidistNotNecWitness)
    (R := 5 / 2) (x₀ := 0) (x₁ := 3) (q₁ := 1) (q₂ := 1)
    (by norm_num : (0 : ℝ) < 5 / 2) rfl rfl rfl (by norm_num) (by norm_num) h02 h12
  have hdist_ne : ‖planarEquidistNotNecWitness 0 - planarEquidistNotNecWitness (Fin.last 2)‖ ≠
      ‖planarEquidistNotNecWitness 1 - planarEquidistNotNecWitness (Fin.last 2)‖ := by
    intro heq
    have hsq : ‖planarEquidistNotNecWitness 0 - planarEquidistNotNecWitness (Fin.last 2)‖ ^ 2 =
        ‖planarEquidistNotNecWitness 1 - planarEquidistNotNecWitness (Fin.last 2)‖ ^ 2 := by
      rw [heq]
    rw [show planarEquidistNotNecWitness 0 = WithLp.toLp 2 ![0, 0] from rfl,
      show planarEquidistNotNecWitness 1 = WithLp.toLp 2 ![3, 0] from rfl,
      show planarEquidistNotNecWitness (Fin.last 2) = WithLp.toLp 2 ![1, 1] from rfl,
      dist_toLp_fin2_sq, dist_toLp_fin2_sq] at hsq
    norm_num at hsq
  have hdist_ne' :
      ‖planarEquidistNotNecWitness' 0 - planarEquidistNotNecWitness' (Fin.last 2)‖ ≠
        ‖planarEquidistNotNecWitness' 1 - planarEquidistNotNecWitness' (Fin.last 2)‖ := by
    have h0' : planarEquidistNotNecWitness' 0 = planarEquidistNotNecWitness 0 :=
      Function.update_of_ne (by decide) _ _
    have h1' : planarEquidistNotNecWitness' 1 = planarEquidistNotNecWitness 1 :=
      Function.update_of_ne (by decide) _ _
    have h2' : planarEquidistNotNecWitness' (Fin.last 2) = reflectAcrossLine
        (planarEquidistNotNecWitness 0) (planarEquidistNotNecWitness 1)
        (planarEquidistNotNecWitness (Fin.last 2)) :=
      Function.update_self _ _ _
    rw [h0', h1', h2', norm_sub_reflectAcrossLine_left, norm_sub_reflectAcrossLine_right]
    exact hdist_ne
  have hcoord_ne :
      (planarEquidistNotNecWitness' 0 0 - planarEquidistNotNecWitness' (Fin.last 2) 0) ^ 2 +
          (planarEquidistNotNecWitness' 0 1 - planarEquidistNotNecWitness' (Fin.last 2) 1) ^ 2 ≠
        (planarEquidistNotNecWitness' 1 0 - planarEquidistNotNecWitness' (Fin.last 2) 0) ^ 2 +
          (planarEquidistNotNecWitness' 1 1 - planarEquidistNotNecWitness' (Fin.last 2) 1) ^ 2 := by
    have hrefl : reflectAcrossLine (planarEquidistNotNecWitness 0) (planarEquidistNotNecWitness 1)
        (planarEquidistNotNecWitness (Fin.last 2)) = WithLp.toLp 2 ![1, -1] :=
      refl_toLp_x_axis (by norm_num) 1 1
    have h2' : planarEquidistNotNecWitness' (Fin.last 2) = WithLp.toLp 2 ![1, -1] := by
      rw [planarEquidistNotNecWitness', Function.update_self, hrefl]
    rw [show planarEquidistNotNecWitness' 0 = WithLp.toLp 2 ![0, 0] from rfl,
      show planarEquidistNotNecWitness' 1 = WithLp.toLp 2 ![3, 0] from rfl, h2']
    norm_num
  exact ⟨hne_pos, hpos, hLap, hAlg, hdist_ne, hdist_ne', hcoord_ne⟩

/-- Base three-agent planar configuration on `Fin 3` at `(-1, 0)`, `(1, 0)`, `(0, 0)`. -/
noncomputable def planarEquidistNotSuffBase : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![-1, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![0, 0]

/-- Moved three-agent planar configuration on `Fin 3` obtained by moving agent `2` to `(0, 1)` on
the perpendicular bisector of `(-1, 0)` and `(1, 0)`. -/
noncomputable def planarEquidistNotSuffMoved : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  Function.update planarEquidistNotSuffBase (Fin.last 2) (WithLp.toLp 2 ![0, 1])

private lemma algebraicConnectivity_symm_fin3 {w : Fin 3 → Fin 3 → ℝ} (hw : IsGraphWeight w)
    (a c : ℝ) (h01 : w 0 1 = c) (h02 : w 0 2 = a) (h12 : w 1 2 = a) (hca : c ≤ a) :
    algebraicConnectivity w hw.symm (by simp) = a + 2 * c := by
  have hleast := isLeast_algebraicConnectivity hw (by simp)
  have hray : ∀ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 → ∑ i : Fin 3, u i = 0 →
      u ⬝ᵥ (lapMatrix w *ᵥ u) = (a + 2 * c) + 3 * (a - c) * u 2 ^ 2 := by
    intro u hu1 hu0
    rw [dotProduct_lapMatrix_mulVec_eq_half_sum hw.symm, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, sub_self, sq, mul_zero, zero_add, add_zero]
    have h10 : w 1 0 = c := (hw.symm 1 0).trans h01
    have h20 : w 2 0 = a := (hw.symm 2 0).trans h02
    have h21 : w 2 1 = a := (hw.symm 2 1).trans h12
    have hu012 : u 0 + u 1 + u 2 = 0 := by simpa [Fin.sum_univ_three] using hu0
    have husq : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hu1
    have hu2 : u 2 = -(u 0 + u 1) := by linarith
    rw [h01, h02, h10, h12, h20, h21, hu2]
    have hsq1 : u 0 * u 0 + u 1 * u 1 + (-(u 0 + u 1)) * (-(u 0 + u 1)) = 1 := by
      simpa [hu2] using husq
    have hrhs : (a + 2 * c) + 3 * (a - c) * (-(u 0 + u 1) * -(u 0 + u 1)) =
        (a + 2 * c) * (u 0 * u 0 + u 1 * u 1 + (-(u 0 + u 1)) * (-(u 0 + u 1))) +
          3 * (a - c) * (-(u 0 + u 1) * -(u 0 + u 1)) := by
      rw [hsq1, mul_one]
    rw [hrhs]
    ring
  let u₀ : Fin 3 → ℝ :=
    fun i ↦ if i = 0 then (Real.sqrt 2)⁻¹ else if i = 1 then -(Real.sqrt 2)⁻¹ else 0
  have hu₀_norm : u₀ ⬝ᵥ u₀ = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, u₀]
    norm_num [← mul_inv, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  have hu₀_sum : ∑ i : Fin 3, u₀ i = 0 := by simp [Fin.sum_univ_three, u₀]
  have hu₀_ray : u₀ ⬝ᵥ (lapMatrix w *ᵥ u₀) = a + 2 * c := by
    rw [hray u₀ hu₀_norm hu₀_sum]; simp [u₀]
  have hmem : a + 2 * c ∈ {r : ℝ | ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ (∑ i : Fin 3, u i = 0) ∧
      r = u ⬝ᵥ (lapMatrix w *ᵥ u)} := ⟨u₀, hu₀_norm, hu₀_sum, hu₀_ray.symm⟩
  have hle1 : algebraicConnectivity w hw.symm (by simp) ≤ a + 2 * c := hleast.2 hmem
  have hle2 : a + 2 * c ≤ algebraicConnectivity w hw.symm (by simp) := by
    rcases hleast.1 with ⟨u, hu1, hu0, heq⟩
    have hnn : 0 ≤ 3 * (a - c) * u 2 ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hca)) (sq_nonneg _)
    linarith [hray u hu1 hu0]
  exact le_antisymm hle1 hle2

/-- Non-sufficiency counterexample: moving agent `2` from `(0, 0)` to `(0, 1)` with fixed
neighbors `(-1, 0), (1, 0)` at `σ = 1, R = 2` produces connected configurations satisfying
equidistance `‖x 0 - x 2‖ = ‖x 1 - x 2‖` and `‖x' 0 - x' 2‖ = ‖x' 1 - x' 2‖` (and equal
coordinate distance squares), yet strictly changing `stateLapMatrix` and `algebraicConnectivity`.
-/
theorem planarEquidistance_not_sufficient :
    0 < algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 planarEquidistNotSuffBase i j)
      (isGraphWeight_stateAdjMatrix 1 2 planarEquidistNotSuffBase).symm (by simp) ∧
    0 < algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 planarEquidistNotSuffMoved i j)
      (isGraphWeight_stateAdjMatrix 1 2 planarEquidistNotSuffMoved).symm (by simp) ∧
    ‖planarEquidistNotSuffBase 0 - planarEquidistNotSuffBase (Fin.last 2)‖ =
      ‖planarEquidistNotSuffBase 1 - planarEquidistNotSuffBase (Fin.last 2)‖ ∧
    ‖planarEquidistNotSuffMoved 0 - planarEquidistNotSuffMoved (Fin.last 2)‖ =
      ‖planarEquidistNotSuffMoved 1 - planarEquidistNotSuffMoved (Fin.last 2)‖ ∧
    (planarEquidistNotSuffMoved 0 0 - planarEquidistNotSuffMoved (Fin.last 2) 0) ^ 2 +
        (planarEquidistNotSuffMoved 0 1 - planarEquidistNotSuffMoved (Fin.last 2) 1) ^ 2 =
      (planarEquidistNotSuffMoved 1 0 - planarEquidistNotSuffMoved (Fin.last 2) 0) ^ 2 +
        (planarEquidistNotSuffMoved 1 1 - planarEquidistNotSuffMoved (Fin.last 2) 1) ^ 2 ∧
    stateLapMatrix 1 2 planarEquidistNotSuffMoved ≠ stateLapMatrix 1 2 planarEquidistNotSuffBase ∧
    algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 planarEquidistNotSuffMoved i j)
        (isGraphWeight_stateAdjMatrix 1 2 planarEquidistNotSuffMoved).symm (by simp) <
      algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 planarEquidistNotSuffBase i j)
        (isGraphWeight_stateAdjMatrix 1 2 planarEquidistNotSuffBase).symm (by simp) := by
  have hb01 : ‖planarEquidistNotSuffBase 0 - planarEquidistNotSuffBase 1‖ = 2 :=
    dist_toLp_fin2_eq (by norm_num) (by norm_num)
  have hb02 : ‖planarEquidistNotSuffBase 0 - planarEquidistNotSuffBase 2‖ = 1 :=
    dist_toLp_fin2_eq (by norm_num) (by norm_num)
  have hb12 : ‖planarEquidistNotSuffBase 1 - planarEquidistNotSuffBase 2‖ = 1 :=
    dist_toLp_fin2_eq (by norm_num) (by norm_num)
  have hm01 : ‖planarEquidistNotSuffMoved 0 - planarEquidistNotSuffMoved 1‖ = 2 :=
    dist_toLp_fin2_eq (by norm_num) (by norm_num)
  have hm02 : ‖planarEquidistNotSuffMoved 0 - planarEquidistNotSuffMoved 2‖ = Real.sqrt 2 := by
    rw [show planarEquidistNotSuffMoved 0 = WithLp.toLp 2 ![-1, 0] from rfl,
      show planarEquidistNotSuffMoved 2 = WithLp.toLp 2 ![0, 1] from rfl, dist_toLp_fin2]; ring_nf
  have hm12 : ‖planarEquidistNotSuffMoved 1 - planarEquidistNotSuffMoved 2‖ = Real.sqrt 2 := by
    rw [show planarEquidistNotSuffMoved 1 = WithLp.toLp 2 ![1, 0] from rfl,
      show planarEquidistNotSuffMoved 2 = WithLp.toLp 2 ![0, 1] from rfl, dist_toLp_fin2]; ring_nf
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpos_base : 0 < algebraicConnectivity
      (fun i j ↦ stateAdjMatrix 1 2 planarEquidistNotSuffBase i j)
      (isGraphWeight_stateAdjMatrix 1 2 planarEquidistNotSuffBase).symm (by simp) :=
    (algebraicConnectivity_pos_iff_connected _ (by simp)).mpr
      (fin3_connected_of_adj_last 1 2 planarEquidistNotSuffBase
        (by rw [hb02]; norm_num) (by rw [hb12]; norm_num))
  have hpos_moved : 0 < algebraicConnectivity
      (fun i j ↦ stateAdjMatrix 1 2 planarEquidistNotSuffMoved i j)
      (isGraphWeight_stateAdjMatrix 1 2 planarEquidistNotSuffMoved).symm (by simp) :=
    (algebraicConnectivity_pos_iff_connected _ (by simp)).mpr
      (fin3_connected_of_adj_last 1 2 planarEquidistNotSuffMoved
        (by rw [hm02]; exact hsqrt2_le2) (by rw [hm12]; exact hsqrt2_le2))
  have hcoord_eq :
      (planarEquidistNotSuffMoved 0 0 - planarEquidistNotSuffMoved (Fin.last 2) 0) ^ 2 +
          (planarEquidistNotSuffMoved 0 1 - planarEquidistNotSuffMoved (Fin.last 2) 1) ^ 2 =
        (planarEquidistNotSuffMoved 1 0 - planarEquidistNotSuffMoved (Fin.last 2) 0) ^ 2 +
          (planarEquidistNotSuffMoved 1 1 - planarEquidistNotSuffMoved (Fin.last 2) 1) ^ 2 := by
    rw [show planarEquidistNotSuffMoved 0 = WithLp.toLp 2 ![-1, 0] from rfl,
      show planarEquidistNotSuffMoved 1 = WithLp.toLp 2 ![1, 0] from rfl,
      show planarEquidistNotSuffMoved (Fin.last 2) = WithLp.toLp 2 ![0, 1] from rfl]; norm_num
  have hLap_ne : stateLapMatrix 1 2 planarEquidistNotSuffMoved ≠
      stateLapMatrix 1 2 planarEquidistNotSuffBase := by
    intro hL
    have hentry := congrFun (congrFun hL 0) 2
    rw [stateLapMatrix_apply_of_ne 1 2 planarEquidistNotSuffMoved (by decide),
      stateLapMatrix_apply_of_ne 1 2 planarEquidistNotSuffBase (by decide),
      hm02, hb02, expCommWeight_of_le hsqrt2_le2, expCommWeight_of_le (by norm_num)] at hentry
    have hexp : Real.exp (-(1 / 2 : ℝ) * Real.sqrt 2) = Real.exp (-(1 / 2 : ℝ) * 1) := by
      linarith
    linarith [Real.exp_injective hexp, h1_lt_sqrt2]
  have halg_base : algebraicConnectivity
      (fun i j ↦ stateAdjMatrix 1 2 planarEquidistNotSuffBase i j)
      (isGraphWeight_stateAdjMatrix 1 2 planarEquidistNotSuffBase).symm (by simp) =
      Real.exp (-1 / 2) + 2 * Real.exp (-1) :=
    algebraicConnectivity_symm_fin3 (isGraphWeight_stateAdjMatrix 1 2 planarEquidistNotSuffBase)
      (Real.exp (-1 / 2)) (Real.exp (-1))
      (by rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), hb01,
          expCommWeight_of_le le_rfl]; ring_nf)
      (by rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), hb02,
          expCommWeight_of_le (by norm_num)]; ring_nf)
      (by rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), hb12,
          expCommWeight_of_le (by norm_num)]; ring_nf)
      (Real.exp_le_exp.mpr (by norm_num))
  have halg_moved : algebraicConnectivity
      (fun i j ↦ stateAdjMatrix 1 2 planarEquidistNotSuffMoved i j)
      (isGraphWeight_stateAdjMatrix 1 2 planarEquidistNotSuffMoved).symm (by simp) =
      Real.exp (-Real.sqrt 2 / 2) + 2 * Real.exp (-1) :=
    algebraicConnectivity_symm_fin3 (isGraphWeight_stateAdjMatrix 1 2 planarEquidistNotSuffMoved)
      (Real.exp (-Real.sqrt 2 / 2)) (Real.exp (-1))
      (by rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), hm01,
          expCommWeight_of_le le_rfl]; ring_nf)
      (by rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), hm02,
          expCommWeight_of_le hsqrt2_le2]; ring_nf)
      (by rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), hm12,
          expCommWeight_of_le hsqrt2_le2]; ring_nf)
      (Real.exp_le_exp.mpr (by linarith [hsqrt2_lt2]))
  have hlt_alg : algebraicConnectivity
      (fun i j ↦ stateAdjMatrix 1 2 planarEquidistNotSuffMoved i j)
      (isGraphWeight_stateAdjMatrix 1 2 planarEquidistNotSuffMoved).symm (by simp) <
      algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 planarEquidistNotSuffBase i j)
      (isGraphWeight_stateAdjMatrix 1 2 planarEquidistNotSuffBase).symm (by simp) := by
    rw [halg_moved, halg_base]
    linarith [Real.exp_lt_exp.mpr (by linarith [h1_lt_sqrt2] : -Real.sqrt 2 / 2 < -1 / 2)]
  exact ⟨hpos_base, hpos_moved, by simpa using hb02.trans hb12.symm,
    by simpa using hm02.trans hm12.symm, hcoord_eq, hLap_ne, hlt_alg⟩

end PlanarReflection

end Papers.arxiv_1606_03641
