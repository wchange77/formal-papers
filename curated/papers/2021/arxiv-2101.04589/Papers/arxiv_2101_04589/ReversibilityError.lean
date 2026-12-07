module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Gradoni, Federico Panichi, Giorgio
   Turchetti, "Propagation of rays in 2D and 3D waveguides: a stability analysis with Lyapunov
   and Reversibility fast indicators", arXiv:2101.04589 (v1), https://arxiv.org/abs/2101.04589,
   DOI: https://doi.org/10.1063/5.0043782. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2101_04589.SymplecticIndicators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration

/-!
# Reversibility Error and Time-Reversal Symmetry

Formalization of the forward and reversed noisy orbits, the first-order reversed displacement
`Ξ_{R,n}`, its covariance matrix and variance formula, the symplectic reversibility error sum and
recurrence, the round-off reversibility error (REM), and time-reversal symmetry via involutions
from Section 4.2 of Gradoni–Panichi–Turchetti (`arXiv:2101.04589v1`), proved under standard Lean
axioms.

## Main Declarations

* `cocycleProduct_add`, `matrixCocycle_add`, `toEuclideanCLM_matrixCocycle_inv_eq`: cocycle
  splitting and left-inverse cocycle characterization.
* `forwardNoisyOrbit`, `forwardLinearDisp`, `hasDerivAt_forwardNoisyOrbit`,
  `tendsto_forwardNoisyOrbit_div`, `forwardLinearDisp_eq_sum`: forward noisy orbit and its
  first-order tangent expansion (`eq19`).
* `reversibilityNoisyOrbit`, `reversibilityLinearDisp`, `hasDerivAt_reversibilityNoisyOrbit`,
  `tendsto_reversibilityNoisyOrbit_div`, `reversibilityLinearDisp_eq_sum_inv_matrixCocycle`:
  reversed noisy orbit and closed sum for the reversed tangent displacement (`eq20`).
* `reversibilityInvCovMatrix`, `covarianceOperator_reversibilityLinearDisp`,
  `integral_norm_sq_reversibilityLinearDisp`: covariance matrix and trace/variance formula for
  independent isotropic noise (`eq21`, `eq22`).
* `reversibilityErrorSq`, `reversibilityErrorSq_eq_sum`,
  `integral_norm_sq_reversibilityLinearDisp_of_symplectic`: symplectic reversibility error sum
  and recurrence (`eq23`).
* `reversibilityRoundOffError`, `iterate_inv_eq_conj_of_reversible`,
  `iterate_comp_eq_id_of_reversible`: round-off reversibility error (`eq24`) and time-reversal
  symmetry via velocity-flip involutions.

## Source Correspondence

`paper.tex`, Section 4.2 (`eq19`–`eq24`, lines 639–735).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2101_04589

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped InnerProductSpace Topology

section CocycleSplitting

/-- Splitting identity for the operator-valued tangent cocycle:
`cocycleProduct M DM x (a + b) = cocycleProduct M DM (M^[a] x) b ∘L cocycleProduct M DM x a`. -/
theorem cocycleProduct_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) (DM : E → (E →L[ℝ] E)) (x : E) (a b : ℕ) :
    cocycleProduct M DM x (a + b) =
      cocycleProduct M DM (M^[a] x) b ∘L cocycleProduct M DM x a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, cocycleProduct_succ, cocycleProduct_succ, ih,
      ContinuousLinearMap.comp_assoc]
    have hiter : M^[a + b] x = M^[b] (M^[a] x) := by
      rw [Nat.add_comm, Function.iterate_add_apply]
    rw [hiter]

/-- Splitting identity for the matrix-valued tangent cocycle:
`matrixCocycle M DM x (a + b) = matrixCocycle M DM (M^[a] x) b * matrixCocycle M DM x a`. -/
theorem matrixCocycle_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (a b : ℕ) :
    matrixCocycle M DM x (a + b) =
      matrixCocycle M DM (M^[a] x) b * matrixCocycle M DM x a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, matrixCocycle_succ, matrixCocycle_succ, ih, Matrix.mul_assoc]
    have hiter : M^[a + b] x = M^[b] (M^[a] x) := by
      rw [Nat.add_comm, Function.iterate_add_apply]
    rw [hiter]

/-- Iterating a left inverse `Minv` for `k ≤ n` steps returns to `M^[n - k] x`. -/
theorem iterate_leftInverse_apply {E : Type*} {M Minv : E → E}
    (hinv : ∀ y, Minv (M y) = y) (x : E) {k n : ℕ} (hk : k ≤ n) :
    Minv^[k] (M^[n] x) = M^[n - k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [Function.iterate_succ_apply', ih hk']
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply', hinv]

private theorem iterate_leftInverse_eq {E : Type*} {M Minv : E → E}
    (hinv : ∀ y, Minv (M y) = y) (n : ℕ) (x : E) :
    Minv^[n] (M^[n] x) = x := by
  simpa using iterate_leftInverse_apply hinv x (Nat.le_refl n)

/-- Chain rule for a left inverse: `DMinv (M y) ∘L DM y = id`. -/
theorem comp_fderiv_eq_id_of_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M Minv : E → E} {DM DMinv : E → (E →L[ℝ] E)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (DM y) y) (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (y : E) :
    DMinv (M y) ∘L DM y = ContinuousLinearMap.id ℝ E := by
  have hcomp : HasFDerivAt (fun z ↦ Minv (M z)) (DMinv (M y) ∘L DM y) y :=
    (hMinv (M y)).comp y (hM y)
  have hfun : (fun z ↦ Minv (M z)) = id := funext hinv
  rw [hfun] at hcomp
  exact hcomp.unique (hasFDerivAt_id y)

/-- The backward tangent cocycle is a left inverse of the forward tangent cocycle. -/
theorem cocycleProduct_inv_comp_cocycleProduct {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M Minv : E → E} {DM DMinv : E → (E →L[ℝ] E)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (DM y) y) (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : E) (m : ℕ) :
    cocycleProduct Minv DMinv (M^[m] x) m ∘L cocycleProduct M DM x m =
      ContinuousLinearMap.id ℝ E := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : cocycleProduct Minv DMinv (M^[m + 1] x) (1 + m) =
        cocycleProduct Minv DMinv (Minv (M^[m + 1] x)) m ∘L DMinv (M^[m + 1] x) := by
      rw [cocycleProduct_add]
      simp [cocycleProduct_succ, cocycleProduct_zero]
    rw [Nat.add_comm 1 m] at h1
    rw [h1, Function.iterate_succ_apply' M m x, hinv]
    calc
      (cocycleProduct Minv DMinv (M^[m] x) m ∘L DMinv (M (M^[m] x))) ∘L
          (DM (M^[m] x) ∘L cocycleProduct M DM x m)
          = cocycleProduct Minv DMinv (M^[m] x) m ∘L
              ((DMinv (M (M^[m] x)) ∘L DM (M^[m] x)) ∘L cocycleProduct M DM x m) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = cocycleProduct Minv DMinv (M^[m] x) m ∘L cocycleProduct M DM x m := by
            rw [comp_fderiv_eq_id_of_leftInverse hinv hM hMinv (M^[m] x),
              ContinuousLinearMap.id_comp]
      _ = ContinuousLinearMap.id ℝ E := ih

/-- When the forward cocycle is represented by continuous linear equivalences `L`, the backward
cocycle equals `(L m).symm`. -/
theorem cocycleProduct_inv_eq_symm_of_cle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M Minv : E → E} {DM DMinv : E → (E →L[ℝ] E)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (DM y) y) (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : E) (L : ℕ → (E ≃L[ℝ] E))
    (hL : ∀ m, (L m : E →L[ℝ] E) = cocycleProduct M DM x m) (m : ℕ) :
    cocycleProduct Minv DMinv (M^[m] x) m = ((L m).symm : E →L[ℝ] E) := by
  have hcomp := cocycleProduct_inv_comp_cocycleProduct hinv hM hMinv x m
  rw [← hL m] at hcomp
  ext v
  have hv := DFunLike.congr_fun hcomp ((L m).symm v)
  simpa using hv

private theorem symm_cocycleProduct_mul_matrixCocycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Minv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {DMinv : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) y)
    (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : EuclideanSpace ℝ ι) (m : ℕ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (cocycleProduct Minv DMinv (M^[m] x) m) *
        matrixCocycle M DM x m = 1 := by
  have hcomp := cocycleProduct_inv_comp_cocycleProduct hinv hM hMinv x m
  rw [← toEuclideanCLM_matrixCocycle] at hcomp
  have hm := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm hcomp
  have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
        (cocycleProduct Minv DMinv (M^[m] x) m ∘L
          Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixCocycle M DM x m)) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (cocycleProduct Minv DMinv (M^[m] x) m) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixCocycle M DM x m)) :=
    map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm _ _
  rw [hmul, StarAlgEquiv.symm_apply_apply] at hm
  have hone : (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) = 1 := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm 1 = 1
    exact map_one _
  exact hm.trans hone

/-- In finite dimensions, the existence of a differentiable left inverse automatically guarantees
that each forward tangent matrix cocycle `L_m(x)` has unit determinant. -/
theorem isUnit_det_matrixCocycle_of_leftInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Minv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {DMinv : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) y)
    (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : EuclideanSpace ℝ ι) (m : ℕ) :
    IsUnit (matrixCocycle M DM x m).det := by
  have hmul := symm_cocycleProduct_mul_matrixCocycle hinv hM hMinv x m
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)

/-- On `EuclideanSpace ℝ ι`, the backward cocycle equals `toEuclideanCLM (L_m)⁻¹`. -/
theorem toEuclideanCLM_matrixCocycle_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Minv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {DMinv : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) y)
    (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : EuclideanSpace ℝ ι) (m : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixCocycle M DM x m)⁻¹ =
      cocycleProduct Minv DMinv (M^[m] x) m := by
  have hmul := symm_cocycleProduct_mul_matrixCocycle hinv hM hMinv x m
  rw [Matrix.inv_eq_left_inv hmul, StarAlgEquiv.apply_symm_apply]

end CocycleSplitting

section ForwardNoisyOrbit

/-- Forward noisy orbit `x_{ε,0} = x`, `x_{ε,k+1} = M(x_{ε,k}) + ε • ξf k`. -/
@[expose] def forwardNoisyOrbit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E → E) (x : E) (ξf : ℕ → E) (ε : ℝ) : ℕ → E
  | 0 => x
  | k + 1 => M (forwardNoisyOrbit M x ξf ε k) + ε • ξf k

@[simp]
theorem forwardNoisyOrbit_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E → E) (x : E) (ξf : ℕ → E) (ε : ℝ) :
    forwardNoisyOrbit M x ξf ε 0 = x := rfl

@[simp]
theorem forwardNoisyOrbit_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E → E) (x : E) (ξf : ℕ → E) (ε : ℝ) (k : ℕ) :
    forwardNoisyOrbit M x ξf ε (k + 1) = M (forwardNoisyOrbit M x ξf ε k) + ε • ξf k := rfl

@[simp]
theorem forwardNoisyOrbit_at_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E → E) (x : E) (ξf : ℕ → E) (k : ℕ) :
    forwardNoisyOrbit M x ξf 0 k = M^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [forwardNoisyOrbit_succ, ih, zero_smul, add_zero, Function.iterate_succ_apply']

/-- First-order linear forward displacement `Ξ_0 = 0`, `Ξ_{k+1} = DM(M^k x)(Ξ_k) + ξf k`. -/
@[expose] def forwardLinearDisp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) (DM : E → (E →L[ℝ] E)) (x : E) (ξf : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => DM (M^[k] x) (forwardLinearDisp M DM x ξf k) + ξf k

@[simp]
theorem forwardLinearDisp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) (DM : E → (E →L[ℝ] E)) (x : E) (ξf : ℕ → E) :
    forwardLinearDisp M DM x ξf 0 = 0 := rfl

@[simp]
theorem forwardLinearDisp_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) (DM : E → (E →L[ℝ] E)) (x : E) (ξf : ℕ → E) (k : ℕ) :
    forwardLinearDisp M DM x ξf (k + 1) =
      DM (M^[k] x) (forwardLinearDisp M DM x ξf k) + ξf k := rfl

/-- Exact derivative of the forward noisy orbit with respect to the noise amplitude at `ε = 0`. -/
theorem hasDerivAt_forwardNoisyOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → E} {DM : E → (E →L[ℝ] E)} (hM : ∀ y, HasFDerivAt M (DM y) y)
    (x : E) (ξf : ℕ → E) (k : ℕ) :
    HasDerivAt (fun ε : ℝ ↦ forwardNoisyOrbit M x ξf ε k)
      (forwardLinearDisp M DM x ξf k) 0 := by
  induction k with
  | zero =>
    simpa using hasDerivAt_const (0 : ℝ) x
  | succ k ih =>
    have hstep : HasDerivAt (fun ε : ℝ ↦ M (forwardNoisyOrbit M x ξf ε k))
        (DM (M^[k] x) (forwardLinearDisp M DM x ξf k)) 0 := by
      have hm : HasFDerivAt M (DM (M^[k] x)) (forwardNoisyOrbit M x ξf 0 k) := by
        simpa using hM (M^[k] x)
      exact hm.comp_hasDerivAt 0 ih
    have hnoise : HasDerivAt (fun ε : ℝ ↦ ε • ξf k) (ξf k) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ξf k)
    simp_rw [forwardNoisyOrbit_succ]
    rw [forwardLinearDisp_succ]
    exact hstep.add hnoise

/-- First-order `ε → 0` limit for the forward noisy orbit difference quotient. -/
theorem tendsto_forwardNoisyOrbit_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → E} {DM : E → (E →L[ℝ] E)} (hM : ∀ y, HasFDerivAt M (DM y) y)
    (x : E) (ξf : ℕ → E) (k : ℕ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ • (forwardNoisyOrbit M x ξf ε k - M^[k] x)) (𝓝[≠] 0)
      (𝓝 (forwardLinearDisp M DM x ξf k)) := by
  have hsl := (hasDerivAt_forwardNoisyOrbit hM x ξf k).tendsto_slope_zero
  simpa [slope_def_module] using hsl

/-- Closed sum expansion of `forwardLinearDisp` in terms of `cocycleProduct`. -/
theorem forwardLinearDisp_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) (DM : E → (E →L[ℝ] E)) (x : E) (ξf : ℕ → E) (k : ℕ) :
    forwardLinearDisp M DM x ξf k =
      ∑ j ∈ Finset.range k, cocycleProduct M DM (M^[j + 1] x) (k - (j + 1)) (ξf j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [forwardLinearDisp_succ, ih, map_sum, Finset.sum_range_succ]
    simp only [Nat.sub_self, cocycleProduct_zero, ContinuousLinearMap.id_apply]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hsub : k + 1 - (j + 1) = (k - (j + 1)) + 1 := by omega
    rw [hsub, cocycleProduct_succ, ContinuousLinearMap.comp_apply]
    have hiter : M^[k - (j + 1)] (M^[j + 1] x) = M^[k] x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjlt]
    rw [hiter]

end ForwardNoisyOrbit

section ReversedNoisyOrbit

/-- Reversed noisy orbit initialized from `forwardNoisyOrbit M x ξf ε n`. -/
@[expose] def reversibilityNoisyOrbit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M Minv : E → E) (x : E) (ξf ξb : ℕ → E) (ε : ℝ) (n : ℕ) : ℕ → E
  | 0 => forwardNoisyOrbit M x ξf ε n
  | k + 1 => Minv (reversibilityNoisyOrbit M Minv x ξf ξb ε n k) + ε • ξb k

@[simp]
theorem reversibilityNoisyOrbit_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M Minv : E → E) (x : E) (ξf ξb : ℕ → E) (ε : ℝ) (n : ℕ) :
    reversibilityNoisyOrbit M Minv x ξf ξb ε n 0 = forwardNoisyOrbit M x ξf ε n := rfl

@[simp]
theorem reversibilityNoisyOrbit_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M Minv : E → E) (x : E) (ξf ξb : ℕ → E) (ε : ℝ) (n k : ℕ) :
    reversibilityNoisyOrbit M Minv x ξf ξb ε n (k + 1) =
      Minv (reversibilityNoisyOrbit M Minv x ξf ξb ε n k) + ε • ξb k := rfl

@[simp]
theorem reversibilityNoisyOrbit_at_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M Minv : E → E) (x : E) (ξf ξb : ℕ → E) (n k : ℕ) :
    reversibilityNoisyOrbit M Minv x ξf ξb 0 n k = Minv^[k] (M^[n] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [reversibilityNoisyOrbit_succ, ih, zero_smul, add_zero, Function.iterate_succ_apply']

/-- First-order linear reversed displacement initialized at `forwardLinearDisp M DM x ξf n`. -/
@[expose] def reversibilityLinearDisp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M Minv : E → E) (DM DMinv : E → (E →L[ℝ] E))
    (x : E) (ξf ξb : ℕ → E) (n : ℕ) : ℕ → E
  | 0 => forwardLinearDisp M DM x ξf n
  | k + 1 =>
      DMinv (Minv^[k] (M^[n] x)) (reversibilityLinearDisp M Minv DM DMinv x ξf ξb n k) + ξb k

@[simp]
theorem reversibilityLinearDisp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M Minv : E → E) (DM DMinv : E → (E →L[ℝ] E))
    (x : E) (ξf ξb : ℕ → E) (n : ℕ) :
    reversibilityLinearDisp M Minv DM DMinv x ξf ξb n 0 =
      forwardLinearDisp M DM x ξf n := rfl

@[simp]
theorem reversibilityLinearDisp_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M Minv : E → E) (DM DMinv : E → (E →L[ℝ] E))
    (x : E) (ξf ξb : ℕ → E) (n k : ℕ) :
    reversibilityLinearDisp M Minv DM DMinv x ξf ξb n (k + 1) =
      DMinv (Minv^[k] (M^[n] x))
        (reversibilityLinearDisp M Minv DM DMinv x ξf ξb n k) + ξb k := rfl

/-- Exact derivative of the reversed noisy orbit with respect to `ε` at `ε = 0`. -/
theorem hasDerivAt_reversibilityNoisyOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M Minv : E → E} {DM DMinv : E → (E →L[ℝ] E)}
    (hM : ∀ y, HasFDerivAt M (DM y) y) (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : E) (ξf ξb : ℕ → E) (n k : ℕ) :
    HasDerivAt (fun ε : ℝ ↦ reversibilityNoisyOrbit M Minv x ξf ξb ε n k)
      (reversibilityLinearDisp M Minv DM DMinv x ξf ξb n k) 0 := by
  induction k with
  | zero =>
    simpa using hasDerivAt_forwardNoisyOrbit hM x ξf n
  | succ k ih =>
    have hstep : HasDerivAt (fun ε : ℝ ↦ Minv (reversibilityNoisyOrbit M Minv x ξf ξb ε n k))
        (DMinv (Minv^[k] (M^[n] x))
          (reversibilityLinearDisp M Minv DM DMinv x ξf ξb n k)) 0 := by
      have hm : HasFDerivAt Minv (DMinv (Minv^[k] (M^[n] x)))
          (reversibilityNoisyOrbit M Minv x ξf ξb 0 n k) := by
        simpa using hMinv (Minv^[k] (M^[n] x))
      exact hm.comp_hasDerivAt 0 ih
    have hnoise : HasDerivAt (fun ε : ℝ ↦ ε • ξb k) (ξb k) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ξb k)
    simp_rw [reversibilityNoisyOrbit_succ]
    rw [reversibilityLinearDisp_succ]
    exact hstep.add hnoise

/-- First-order `ε → 0` limit for the reversed noisy orbit difference quotient. -/
theorem tendsto_reversibilityNoisyOrbit_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M Minv : E → E} {DM DMinv : E → (E →L[ℝ] E)}
    (hM : ∀ y, HasFDerivAt M (DM y) y) (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : E) (ξf ξb : ℕ → E) (n k : ℕ) :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ • (reversibilityNoisyOrbit M Minv x ξf ξb ε n k - Minv^[k] (M^[n] x)))
      (𝓝[≠] 0) (𝓝 (reversibilityLinearDisp M Minv DM DMinv x ξf ξb n k)) := by
  have hsl := (hasDerivAt_reversibilityNoisyOrbit hM hMinv x ξf ξb n k).tendsto_slope_zero
  simpa [slope_def_module] using hsl

/-- First-order `ε → 0` limit around `M^[n - k] x` when `Minv` is a left inverse of `M`. -/
theorem tendsto_reversibilityNoisyOrbit_div_of_leftInverse {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M Minv : E → E} {DM DMinv : E → (E →L[ℝ] E)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (DM y) y) (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : E) (ξf ξb : ℕ → E) {k n : ℕ} (hk : k ≤ n) :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ • (reversibilityNoisyOrbit M Minv x ξf ξb ε n k - M^[n - k] x))
      (𝓝[≠] 0) (𝓝 (reversibilityLinearDisp M Minv DM DMinv x ξf ξb n k)) := by
  rw [← iterate_leftInverse_apply hinv x hk]
  exact tendsto_reversibilityNoisyOrbit_div hM hMinv x ξf ξb n k

/-- General cocycle-sum expansion of `reversibilityLinearDisp`. -/
theorem reversibilityLinearDisp_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M Minv : E → E) (DM DMinv : E → (E →L[ℝ] E))
    (x : E) (ξf ξb : ℕ → E) (n k : ℕ) :
    reversibilityLinearDisp M Minv DM DMinv x ξf ξb n k =
      cocycleProduct Minv DMinv (M^[n] x) k (forwardLinearDisp M DM x ξf n) +
        ∑ j ∈ Finset.range k,
          cocycleProduct Minv DMinv (Minv^[j + 1] (M^[n] x)) (k - (j + 1)) (ξb j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [reversibilityLinearDisp_succ, ih, map_add, map_sum, Finset.sum_range_succ]
    simp only [Nat.sub_self, cocycleProduct_zero, ContinuousLinearMap.id_apply]
    rw [add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hsub : k + 1 - (j + 1) = (k - (j + 1)) + 1 := by omega
    rw [hsub, cocycleProduct_succ, ContinuousLinearMap.comp_apply]
    have hiter : Minv^[k - (j + 1)] (Minv^[j + 1] (M^[n] x)) = Minv^[k] (M^[n] x) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjlt]
    rw [hiter]

/-- Closed cocycle-product sum for `Ξ_{R,n}` in any normed space when `Minv ∘ M = id`. -/
theorem reversibilityLinearDisp_eq_sum_cocycleProduct {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M Minv : E → E} {DM DMinv : E → (E →L[ℝ] E)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (DM y) y) (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : E) (ξf ξb : ℕ → E) (n : ℕ) :
    reversibilityLinearDisp M Minv DM DMinv x ξf ξb n n =
      ∑ j ∈ Finset.range n, cocycleProduct Minv DMinv (M^[j + 1] x) (j + 1) (ξf j) +
        ∑ k ∈ Finset.range n,
          cocycleProduct Minv DMinv (M^[n - 1 - k] x) (n - 1 - k) (ξb k) := by
  rw [reversibilityLinearDisp_eq_sum, forwardLinearDisp_eq_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    have hcoc := cocycleProduct_add Minv DMinv (M^[n] x) (n - (j + 1)) (j + 1)
    rw [show n - (j + 1) + (j + 1) = n by omega] at hcoc
    rw [hcoc, ContinuousLinearMap.comp_apply,
      iterate_leftInverse_apply hinv x (by omega : n - (j + 1) ≤ n),
      show n - (n - (j + 1)) = j + 1 by omega]
    have hcancel :=
      cocycleProduct_inv_comp_cocycleProduct hinv hM hMinv (M^[j + 1] x) (n - (j + 1))
    have hiter : M^[n - (j + 1)] (M^[j + 1] x) = M^[n] x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjlt]
    rw [hiter] at hcancel
    have hv := DFunLike.congr_fun hcancel (ξf j)
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (cocycleProduct Minv DMinv (M^[j + 1] x) (j + 1)) hv
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    rw [iterate_leftInverse_apply hinv x (by omega : k + 1 ≤ n),
      show n - (k + 1) = n - 1 - k by omega]

/-- Closed sum for `Ξ_{R,n}` expressed via continuous linear equivalences `L_m`. -/
theorem reversibilityLinearDisp_eq_sum_cle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M Minv : E → E} {DM DMinv : E → (E →L[ℝ] E)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (DM y) y) (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : E) (L : ℕ → (E ≃L[ℝ] E))
    (hL : ∀ m, (L m : E →L[ℝ] E) = cocycleProduct M DM x m)
    (ξf ξb : ℕ → E) (n : ℕ) :
    reversibilityLinearDisp M Minv DM DMinv x ξf ξb n n =
      ∑ j ∈ Finset.range n, (L (j + 1)).symm (ξf j) +
        ∑ k ∈ Finset.range n, (L (n - 1 - k)).symm (ξb k) := by
  rw [reversibilityLinearDisp_eq_sum_cocycleProduct hinv hM hMinv x ξf ξb n]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cocycleProduct_inv_eq_symm_of_cle hinv hM hMinv x L hL (j + 1)]
    rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cocycleProduct_inv_eq_symm_of_cle hinv hM hMinv x L hL (n - 1 - k)]
    rfl

/-- Closed matrix-cocycle sum for `Ξ_{R,n}` on `EuclideanSpace ℝ ι`. -/
theorem reversibilityLinearDisp_eq_sum_inv_matrixCocycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Minv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {DMinv : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) y)
    (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : EuclideanSpace ℝ ι) (ξf ξb : ℕ → EuclideanSpace ℝ ι) (n : ℕ) :
    reversibilityLinearDisp M Minv (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) DMinv
        x ξf ξb n n =
      ∑ j ∈ Finset.range n,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixCocycle M DM x (j + 1))⁻¹ (ξf j) +
        ∑ k ∈ Finset.range n,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixCocycle M DM x (n - 1 - k))⁻¹ (ξb k) := by
  rw [reversibilityLinearDisp_eq_sum_cocycleProduct hinv hM hMinv x ξf ξb n]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toEuclideanCLM_matrixCocycle_inv_eq hinv hM hMinv x (j + 1)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [toEuclideanCLM_matrixCocycle_inv_eq hinv hM hMinv x (n - 1 - k)]

end ReversedNoisyOrbit

section StochasticCovariance

/-- Forward noise sequence `ℕ → E` from the first `n` entries of `Fin (2 * n) → E`. -/
def forwardNoise {E : Type*} [Zero E] (n : ℕ) (ξ : Fin (2 * n) → E) (j : ℕ) : E :=
  if h : j < n then ξ ⟨j, by omega⟩ else 0

/-- Backward noise sequence `ℕ → E` from the last `n` entries of `Fin (2 * n) → E`. -/
def backwardNoise {E : Type*} [Zero E] (n : ℕ) (ξ : Fin (2 * n) → E) (k : ℕ) : E :=
  if h : k < n then ξ ⟨n + k, by omega⟩ else 0

@[simp]
theorem forwardNoise_of_lt {E : Type*} [Zero E] {n j : ℕ} (ξ : Fin (2 * n) → E) (hj : j < n) :
    forwardNoise n ξ j = ξ ⟨j, by omega⟩ := by
  simp [forwardNoise, hj]

@[simp]
theorem forwardNoise_of_le {E : Type*} [Zero E] {n j : ℕ} (ξ : Fin (2 * n) → E) (hj : n ≤ j) :
    forwardNoise n ξ j = 0 := by
  simp [forwardNoise, Nat.not_lt.mpr hj]

@[simp]
theorem backwardNoise_of_lt {E : Type*} [Zero E] {n k : ℕ} (ξ : Fin (2 * n) → E) (hk : k < n) :
    backwardNoise n ξ k = ξ ⟨n + k, by omega⟩ := by
  simp [backwardNoise, hk]

@[simp]
theorem backwardNoise_of_le {E : Type*} [Zero E] {n k : ℕ} (ξ : Fin (2 * n) → E) (hk : n ≤ k) :
    backwardNoise n ξ k = 0 := by
  simp [backwardNoise, Nat.not_lt.mpr hk]

/-- Orthogonality of independent isotropic noise: `⟨⟪x, ξ_j⟫ ⟪y, ξ_k⟫⟩ = δ_{jk} ⟪x, y⟫`. -/
theorem IsIndependentNoiseFamily.integral_inner_mul_inner_eq_ite {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] {μ : Measure Ω} {m : ℕ} {ξ : Fin m → Ω → EuclideanSpace ℝ ι}
    (hξ : IsIndependentNoiseFamily μ ξ) (x y : EuclideanSpace ℝ ι) (j k : Fin m) :
    ∫ ω, ⟪x, ξ j ω⟫_ℝ * ⟪y, ξ k ω⟫_ℝ ∂μ = if j = k then ⟪x, y⟫_ℝ else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp [(hξ.isIsotropicUnitNoise j).integral_inner_mul_inner x y]
  · simp only [hjk, ↓reduceIte]
    have hind : IndepFun (fun ω ↦ ⟪x, ξ j ω⟫_ℝ) (fun ω ↦ ⟪y, ξ k ω⟫_ℝ) μ :=
      (hξ.iIndepFun.indepFun hjk).comp
        (continuous_const.inner continuous_id).measurable
        (continuous_const.inner continuous_id).measurable
    have hj := hξ.isIsotropicUnitNoise j
    have hk := hξ.isIsotropicUnitNoise k
    have hae_j : AEStronglyMeasurable (fun ω ↦ ⟪x, ξ j ω⟫_ℝ) μ :=
      ((innerSL ℝ x).comp_memLp' hj.memLp).aestronglyMeasurable
    have hae_k : AEStronglyMeasurable (fun ω ↦ ⟪y, ξ k ω⟫_ℝ) μ :=
      ((innerSL ℝ y).comp_memLp' hk.memLp).aestronglyMeasurable
    have hmul := hind.integral_mul_eq_mul_integral hae_j hae_k
    have h0_j : ∫ ω, ⟪x, ξ j ω⟫_ℝ ∂μ = 0 := by
      have hcomm := (innerSL ℝ x).integral_comp_comm hj.integrable
      simpa [hj.integral_eq_zero] using hcomm
    simpa [Pi.mul_apply, h0_j] using hmul

/-- Covariance operator of a finite linear combination of independent isotropic unit noise
vectors equals `∑ i, A i * (A i)ᵀ`. -/
theorem covarianceOperator_map_linear_sum {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {m : ℕ}
    {ξ : Fin m → Ω → EuclideanSpace ℝ ι} (hξ : IsIndependentNoiseFamily μ ξ)
    (A : Fin m → Matrix ι ι ℝ) :
    ProbabilityTheory.covarianceOperator
        (μ.map (fun ω ↦ ∑ i : Fin m, Matrix.toEuclideanCLM (𝕜 := ℝ) (A i) (ξ i ω))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (∑ i : Fin m, A i * (A i)ᵀ) := by
  have := hξ.isProbabilityMeasure
  let L : Fin m → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A i)
  let S : Ω → EuclideanSpace ℝ ι := fun ω ↦ ∑ i : Fin m, L i (ξ i ω)
  have hmem_term : ∀ i : Fin m, MemLp (fun ω ↦ L i (ξ i ω)) 2 μ := fun i ↦
    (L i).comp_memLp' (hξ.isIsotropicUnitNoise i).memLp
  have hmem_S : MemLp S 2 μ := memLp_finsetSum Finset.univ fun i _ ↦ hmem_term i
  have hmeas_S : AEMeasurable S μ := hmem_S.aestronglyMeasurable.aemeasurable
  have hmem_map : MemLp id 2 (μ.map S) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas_S).2 hmem_S
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [covarianceOperator_inner hmem_map, integral_map hmeas_S]
  swap
  · exact ((continuous_const.inner continuous_id).mul
      (continuous_const.inner continuous_id)).aestronglyMeasurable
  have hint_pair : ∀ i j : Fin m,
      Integrable (fun ω ↦ ⟪x, L i (ξ i ω)⟫_ℝ * ⟪y, L j (ξ j ω)⟫_ℝ) μ := by
    intro i j
    have hi : MemLp (fun ω ↦ ⟪x, L i (ξ i ω)⟫_ℝ) 2 μ :=
      (innerSL ℝ x).comp_memLp' (hmem_term i)
    have hj : MemLp (fun ω ↦ ⟪y, L j (ξ j ω)⟫_ℝ) 2 μ :=
      (innerSL ℝ y).comp_memLp' (hmem_term j)
    exact hi.integrable_mul hj
  have hsum_eq : ∀ ω : Ω, ⟪x, S ω⟫_ℝ * ⟪y, S ω⟫_ℝ =
      ∑ i : Fin m, ∑ j : Fin m, ⟪x, L i (ξ i ω)⟫_ℝ * ⟪y, L j (ξ j ω)⟫_ℝ := by
    intro ω
    simp only [S, inner_sum]
    exact Finset.sum_mul_sum Finset.univ Finset.univ _ _
  simp_rw [hsum_eq]
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hint_pair i j]
  have hinner_i : ∀ i : Fin m,
      (∫ ω, ∑ j : Fin m, ⟪x, L i (ξ i ω)⟫_ℝ * ⟪y, L j (ξ j ω)⟫_ℝ ∂μ) =
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A i * (A i)ᵀ) x, y⟫_ℝ := by
    intro i
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_pair i j]
    have hdiag : ∀ j : Fin m,
        (∫ ω, ⟪x, L i (ξ i ω)⟫_ℝ * ⟪y, L j (ξ j ω)⟫_ℝ ∂μ) =
          if i = j then ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A i * (A i)ᵀ) x, y⟫_ℝ else 0 := by
      intro j
      have hadj_i : ∀ ω, ⟪x, L i (ξ i ω)⟫_ℝ = ⟪(L i).adjoint x, ξ i ω⟫_ℝ := fun ω ↦
        (ContinuousLinearMap.adjoint_inner_left (L i) (ξ i ω) x).symm
      have hadj_j : ∀ ω, ⟪y, L j (ξ j ω)⟫_ℝ = ⟪(L j).adjoint y, ξ j ω⟫_ℝ := fun ω ↦
        (ContinuousLinearMap.adjoint_inner_left (L j) (ξ j ω) y).symm
      simp_rw [hadj_i, hadj_j]
      rw [hξ.integral_inner_mul_inner_eq_ite ((L i).adjoint x) ((L j).adjoint y) i j]
      split_ifs with hij
      · subst hij
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
        have hcomp : L i ((L i).adjoint x) =
            Matrix.toEuclideanCLM (𝕜 := ℝ) (A i * (A i)ᵀ) x := by
          simp only [L, Matrix.adjoint_toEuclideanCLM]
          have hstar : (A i)ᴴ = (A i)ᵀ := rfl
          rw [hstar]
          change (Matrix.toEuclideanCLM (𝕜 := ℝ) (A i) *
            Matrix.toEuclideanCLM (𝕜 := ℝ) (A i)ᵀ) x = _
          rw [← map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ))]
        rw [real_inner_comm, hcomp]
      · rfl
    simp_rw [hdiag]
    simp
  simp_rw [hinner_i]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply, sum_inner]

/-- Expected squared norm of a finite linear combination of independent isotropic unit noise
vectors equals the sum of their squared Lyapunov errors. -/
theorem integral_norm_sq_linear_sum {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {m : ℕ}
    {ξ : Fin m → Ω → EuclideanSpace ℝ ι} (hξ : IsIndependentNoiseFamily μ ξ)
    (A : Fin m → Matrix ι ι ℝ) :
    ∫ ω, ‖∑ i : Fin m, Matrix.toEuclideanCLM (𝕜 := ℝ) (A i) (ξ i ω)‖ ^ 2 ∂μ =
      ∑ i : Fin m, lyapunovErrorSq (A i) := by
  let L : Fin m → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A i)
  have hmem_term : ∀ i : Fin m, MemLp (fun ω ↦ L i (ξ i ω)) 2 μ := fun i ↦
    (L i).comp_memLp' (hξ.isIsotropicUnitNoise i).memLp
  have hint_pair : ∀ i j : Fin m,
      Integrable (fun ω ↦ ⟪L i (ξ i ω), L j (ξ j ω)⟫_ℝ) μ := by
    intro i j
    have hi := hmem_term i
    have hj := hmem_term j
    have hnorm : Integrable (fun ω ↦ ‖L i (ξ i ω)‖ * ‖L j (ξ j ω)‖) μ :=
      (hi.norm).integrable_mul (hj.norm)
    refine hnorm.mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact ((hi.aestronglyMeasurable).inner (hj.aestronglyMeasurable))
    · simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (L i (ξ i ω)) (L j (ξ j ω))
  have hsum_eq : ∀ ω : Ω, ‖∑ i : Fin m, L i (ξ i ω)‖ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, ⟪L i (ξ i ω), L j (ξ j ω)⟫_ℝ := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  change ∫ ω, ‖∑ i : Fin m, L i (ξ i ω)‖ ^ 2 ∂μ = ∑ i : Fin m, lyapunovErrorSq (A i)
  simp_rw [hsum_eq]
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hint_pair i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_pair i j]
  have hterm : ∀ j : Fin m, (∫ ω, ⟪L i (ξ i ω), L j (ξ j ω)⟫_ℝ ∂μ) =
      if i = j then lyapunovErrorSq (A i) else 0 := by
    intro j
    split_ifs with hij
    · subst hij
      simp only [real_inner_self_eq_norm_sq]
      exact integral_norm_sq_toEuclideanCLM_eq_lyapunovErrorSq (hξ.isIsotropicUnitNoise i) (A i)
    · exact hξ.integral_inner_linear_ne hij (L i) (L j)
  simp_rw [hterm]
  simp

/-- Inverse covariance matrix `∑_{j=0}^{n-1} L_{j+1}⁻¹ (L_{j+1}⁻¹)ᵀ + ∑_{k=0}^{n-1} L_{n-1-k}⁻¹ᵀ`
of the reversed displacement `Ξ_{R,n}`. -/
@[expose] noncomputable def reversibilityInvCovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ → Matrix ι ι ℝ) (n : ℕ) : Matrix ι ι ℝ :=
  ∑ j ∈ Finset.range n, (L (j + 1))⁻¹ * (L (j + 1))⁻¹ᵀ +
    ∑ k ∈ Finset.range n, (L (n - 1 - k))⁻¹ * (L (n - 1 - k))⁻¹ᵀ

theorem reversibilityInvCovMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    reversibilityInvCovMatrix L n =
      ∑ j ∈ Finset.range n, (L (j + 1))⁻¹ * (L (j + 1))⁻¹ᵀ +
        ∑ k ∈ Finset.range n, (L (n - 1 - k))⁻¹ * (L (n - 1 - k))⁻¹ᵀ := rfl

@[simp]
theorem reversibilityInvCovMatrix_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ → Matrix ι ι ℝ) :
    reversibilityInvCovMatrix L 0 = 0 := by
  simp [reversibilityInvCovMatrix]

theorem reversibilityInvCovMatrix_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    reversibilityInvCovMatrix L (n + 1) =
      reversibilityInvCovMatrix L n +
        (L (n + 1))⁻¹ * (L (n + 1))⁻¹ᵀ + (L n)⁻¹ * (L n)⁻¹ᵀ := by
  let A : ℕ → Matrix ι ι ℝ := fun m ↦ (L m)⁻¹ * (L m)⁻¹ᵀ
  have h1 : ∑ j ∈ Finset.range (n + 1), A (j + 1) =
      (∑ j ∈ Finset.range n, A (j + 1)) + A (n + 1) :=
    Finset.sum_range_succ _ n
  have h2 : ∑ k ∈ Finset.range (n + 1), A (n + 1 - 1 - k) =
      ∑ m ∈ Finset.range (n + 1), A m :=
    Finset.sum_range_reflect A (n + 1)
  have h2' : ∑ k ∈ Finset.range n, A (n - 1 - k) = ∑ m ∈ Finset.range n, A m :=
    Finset.sum_range_reflect A n
  simp only [reversibilityInvCovMatrix]
  change (∑ j ∈ Finset.range (n + 1), A (j + 1)) +
      (∑ k ∈ Finset.range (n + 1), A (n + 1 - 1 - k)) =
    ((∑ j ∈ Finset.range n, A (j + 1)) + ∑ k ∈ Finset.range n, A (n - 1 - k)) +
      A (n + 1) + A n
  rw [h1, h2, Finset.sum_range_succ, h2']
  abel

/-- Explicit sum representation of `reversibilityInvCovMatrix` for `1 ≤ n`. -/
theorem reversibilityInvCovMatrix_eq_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ → Matrix ι ι ℝ) {n : ℕ} (hn : 1 ≤ n) :
    reversibilityInvCovMatrix L n =
      (L 0)⁻¹ * (L 0)⁻¹ᵀ + (L n)⁻¹ * (L n)⁻¹ᵀ +
        (2 : ℝ) • ∑ k ∈ Finset.Ico 1 n, (L k)⁻¹ * (L k)⁻¹ᵀ := by
  let A : ℕ → Matrix ι ι ℝ := fun m ↦ (L m)⁻¹ * (L m)⁻¹ᵀ
  change reversibilityInvCovMatrix L n = A 0 + A n + (2 : ℝ) • ∑ k ∈ Finset.Ico 1 n, A k
  induction n, hn using Nat.le_induction with
  | base =>
    rw [reversibilityInvCovMatrix_succ, reversibilityInvCovMatrix_zero]
    simpa [A] using add_comm (A 1) (A 0)
  | succ k hk ih =>
    rw [reversibilityInvCovMatrix_succ, ih]
    change A 0 + A k + (2 : ℝ) • ∑ m ∈ Finset.Ico 1 k, A m + A (k + 1) + A k =
      A 0 + A (k + 1) + (2 : ℝ) • ∑ m ∈ Finset.Ico 1 (k + 1), A m
    rw [Finset.sum_Ico_succ_top hk, smul_add, two_smul ℝ (A k)]
    abel

/-- When `L 0 = 1` and `1 ≤ n`, `reversibilityInvCovMatrix` has leading term `1`. -/
theorem reversibilityInvCovMatrix_eq_one_add_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ → Matrix ι ι ℝ) (h0 : L 0 = 1) {n : ℕ} (hn : 1 ≤ n) :
    reversibilityInvCovMatrix L n =
      1 + (L n)⁻¹ * (L n)⁻¹ᵀ + (2 : ℝ) • ∑ k ∈ Finset.Ico 1 n, (L k)⁻¹ * (L k)⁻¹ᵀ := by
  rw [reversibilityInvCovMatrix_eq_of_pos L hn, h0]
  simp

/-- Trace of `reversibilityInvCovMatrix` in terms of `lyapunovErrorSq`. -/
theorem trace_reversibilityInvCovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    Matrix.trace (reversibilityInvCovMatrix L n) =
      ∑ j ∈ Finset.range n, lyapunovErrorSq (L (j + 1))⁻¹ +
        ∑ k ∈ Finset.range n, lyapunovErrorSq (L (n - 1 - k))⁻¹ := by
  rw [reversibilityInvCovMatrix_def, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_sum]
  congr 1 <;>
    refine Finset.sum_congr rfl fun _ _ ↦ (lyapunovErrorSq_eq_trace_mul_transpose _).symm

/-- Trace of `reversibilityInvCovMatrix` for `1 ≤ n` when `L 0 = 1`. -/
theorem trace_reversibilityInvCovMatrix_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ → Matrix ι ι ℝ) (h0 : L 0 = 1) {n : ℕ} (hn : 1 ≤ n) :
    Matrix.trace (reversibilityInvCovMatrix L n) =
      lyapunovErrorSq (1 : Matrix ι ι ℝ) + lyapunovErrorSq (L n)⁻¹ +
        2 * ∑ k ∈ Finset.Ico 1 n, lyapunovErrorSq (L k)⁻¹ := by
  rw [reversibilityInvCovMatrix_eq_one_add_of_pos L h0 hn, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  simp only [← lyapunovErrorSq_eq_trace_mul_transpose, Matrix.trace_one, lyapunovErrorSq_one]

private noncomputable def revNoiseCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ → Matrix ι ι ℝ) (n : ℕ) (i : Fin (2 * n)) : Matrix ι ι ℝ :=
  if _h : i.1 < n then (L (i.1 + 1))⁻¹ else (L (n - 1 - (i.1 - n)))⁻¹

private theorem sum_fin_two_mul_eq_add {G : Type*} [AddCommMonoid G] (n : ℕ)
    (f : Fin (2 * n) → G) :
    ∑ i : Fin (2 * n), f i =
      (∑ j ∈ Finset.range n, if h : j < n then f ⟨j, by omega⟩ else 0) +
        (∑ k ∈ Finset.range n, if h : k < n then f ⟨n + k, by omega⟩ else 0) := by
  let g : ℕ → G := fun i ↦ if h : i < 2 * n then f ⟨i, h⟩ else 0
  have h1 : ∑ i : Fin (2 * n), f i = ∑ i : Fin (2 * n), g i.1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [g, i.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range g (2 * n),
    show Finset.range (2 * n) = Finset.range (n + n) by rw [Nat.two_mul], Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    simp [g, hjlt, show j < 2 * n by omega]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    simp [g, hklt, show n + k < 2 * n by omega]

private theorem reversibilityLinearDisp_eq_linear_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Minv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {DMinv : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) y)
    (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : EuclideanSpace ℝ ι) {n : ℕ} (ξ : Fin (2 * n) → EuclideanSpace ℝ ι) :
    reversibilityLinearDisp M Minv (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) DMinv
        x (forwardNoise n ξ) (backwardNoise n ξ) n n =
      ∑ i : Fin (2 * n),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (revNoiseCoeff (matrixCocycle M DM x) n i) (ξ i) := by
  rw [reversibilityLinearDisp_eq_sum_inv_matrixCocycle hinv hM hMinv]
  symm
  rw [sum_fin_two_mul_eq_add n]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    simp [hjlt, revNoiseCoeff, forwardNoise_of_lt]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    have hnot : ¬ n + k < n := by omega
    simp [hklt, hnot, revNoiseCoeff, backwardNoise_of_lt]

private theorem revNoiseCoeff_sum_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    ∑ i : Fin (2 * n), revNoiseCoeff L n i * (revNoiseCoeff L n i)ᵀ =
      reversibilityInvCovMatrix L n := by
  rw [sum_fin_two_mul_eq_add n, reversibilityInvCovMatrix_def]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    simp [hjlt, revNoiseCoeff]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    have hnot : ¬ n + k < n := by omega
    simp [hklt, hnot, revNoiseCoeff]

private theorem revNoiseCoeff_sum_lyapunovErrorSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    ∑ i : Fin (2 * n), lyapunovErrorSq (revNoiseCoeff L n i) =
      Matrix.trace (reversibilityInvCovMatrix L n) := by
  rw [sum_fin_two_mul_eq_add n, trace_reversibilityInvCovMatrix]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    simp [hjlt, revNoiseCoeff]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    have hnot : ¬ n + k < n := by omega
    simp [hklt, hnot, revNoiseCoeff]

/-- Covariance operator of `Ξ_{R,n}` equals `Matrix.toEuclideanCLM` applied to
`reversibilityInvCovMatrix`. -/
theorem covarianceOperator_reversibilityLinearDisp {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {n : ℕ}
    {ξ : Fin (2 * n) → Ω → EuclideanSpace ℝ ι} (hξ : IsIndependentNoiseFamily μ ξ)
    {M Minv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {DMinv : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) y)
    (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : EuclideanSpace ℝ ι) :
    ProbabilityTheory.covarianceOperator
        (μ.map (fun ω ↦ reversibilityLinearDisp M Minv
          (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) DMinv x
          (forwardNoise n (fun i ↦ ξ i ω)) (backwardNoise n (fun i ↦ ξ i ω)) n n)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (reversibilityInvCovMatrix (matrixCocycle M DM x) n) := by
  have hfun : (fun ω ↦ reversibilityLinearDisp M Minv
        (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) DMinv x
        (forwardNoise n (fun i ↦ ξ i ω)) (backwardNoise n (fun i ↦ ξ i ω)) n n) =
      (fun ω ↦ ∑ i : Fin (2 * n),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (revNoiseCoeff (matrixCocycle M DM x) n i) (ξ i ω)) := by
    funext ω
    exact reversibilityLinearDisp_eq_linear_sum hinv hM hMinv x (fun i ↦ ξ i ω)
  rw [hfun, covarianceOperator_map_linear_sum hξ, revNoiseCoeff_sum_mul_transpose]

/-- Variance formula for `Ξ_{R,n}`: expected squared norm equals the trace of
`reversibilityInvCovMatrix`. -/
theorem integral_norm_sq_reversibilityLinearDisp_eq_trace {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {n : ℕ}
    {ξ : Fin (2 * n) → Ω → EuclideanSpace ℝ ι} (hξ : IsIndependentNoiseFamily μ ξ)
    {M Minv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {DMinv : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) y)
    (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : EuclideanSpace ℝ ι) :
    ∫ ω, ‖reversibilityLinearDisp M Minv
          (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) DMinv x
          (forwardNoise n (fun i ↦ ξ i ω))
          (backwardNoise n (fun i ↦ ξ i ω)) n n‖ ^ 2 ∂μ =
      Matrix.trace (reversibilityInvCovMatrix (matrixCocycle M DM x) n) := by
  have hfun : (fun ω ↦ ‖reversibilityLinearDisp M Minv
        (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) DMinv x
        (forwardNoise n (fun i ↦ ξ i ω)) (backwardNoise n (fun i ↦ ξ i ω)) n n‖ ^ 2) =
      (fun ω ↦ ‖∑ i : Fin (2 * n),
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (revNoiseCoeff (matrixCocycle M DM x) n i) (ξ i ω)‖ ^ 2) := by
    funext ω
    rw [reversibilityLinearDisp_eq_linear_sum hinv hM hMinv x (fun i ↦ ξ i ω)]
  rw [hfun, integral_norm_sq_linear_sum hξ, revNoiseCoeff_sum_lyapunovErrorSq]

/-- At `n = 0`, the variance of `Ξ_{R,0}` is `0`. -/
theorem integral_norm_sq_reversibilityLinearDisp_zero {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    {ξ : Fin (2 * 0) → Ω → EuclideanSpace ℝ ι} (hξ : IsIndependentNoiseFamily μ ξ)
    {M Minv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {DMinv : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) y)
    (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : EuclideanSpace ℝ ι) :
    ∫ ω, ‖reversibilityLinearDisp M Minv
          (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) DMinv x
          (forwardNoise 0 (fun i ↦ ξ i ω))
          (backwardNoise 0 (fun i ↦ ξ i ω)) 0 0‖ ^ 2 ∂μ = 0 := by
  rw [integral_norm_sq_reversibilityLinearDisp_eq_trace hξ hinv hM hMinv x,
    reversibilityInvCovMatrix_zero, Matrix.trace_zero]

/-- Explicit variance formula for `Ξ_{R,n}` (`1 ≤ n`) in terms of inverse cocycle errors. -/
theorem integral_norm_sq_reversibilityLinearDisp {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {n : ℕ} (hn : 1 ≤ n)
    {ξ : Fin (2 * n) → Ω → EuclideanSpace ℝ ι} (hξ : IsIndependentNoiseFamily μ ξ)
    {M Minv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {DM : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {DMinv : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) y)
    (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (x : EuclideanSpace ℝ ι) :
    ∫ ω, ‖reversibilityLinearDisp M Minv
          (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) DMinv x
          (forwardNoise n (fun i ↦ ξ i ω))
          (backwardNoise n (fun i ↦ ξ i ω)) n n‖ ^ 2 ∂μ =
      lyapunovErrorSq (1 : Matrix ι ι ℝ) + lyapunovErrorSq (matrixCocycle M DM x n)⁻¹ +
        2 * ∑ k ∈ Finset.Ico 1 n, lyapunovErrorSq (matrixCocycle M DM x k)⁻¹ := by
  rw [integral_norm_sq_reversibilityLinearDisp_eq_trace hξ hinv hM hMinv x]
  exact trace_reversibilityInvCovMatrix_of_pos (matrixCocycle M DM x)
    (matrixCocycle_zero M DM x) hn

end StochasticCovariance

section ReversibilityErrorSum

/-- Squared reversibility error defined by the recurrence `E_{R,0}^2 = 0` and
`E_{R,n+1}^2 = E_{R,n}^2 + E_{L,n+1}^2 + E_{L,n}^2`. -/
@[expose] def reversibilityErrorSq {ι : Type*} [Fintype ι] (L : ℕ → Matrix ι ι ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => reversibilityErrorSq L n + lyapunovErrorSq (L (n + 1)) + lyapunovErrorSq (L n)

@[simp]
theorem reversibilityErrorSq_zero {ι : Type*} [Fintype ι] (L : ℕ → Matrix ι ι ℝ) :
    reversibilityErrorSq L 0 = 0 := rfl

@[simp]
theorem reversibilityErrorSq_succ {ι : Type*} [Fintype ι] (L : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    reversibilityErrorSq L (n + 1) =
      reversibilityErrorSq L n + lyapunovErrorSq (L (n + 1)) + lyapunovErrorSq (L n) := rfl

theorem reversibilityErrorSq_nonneg {ι : Type*} [Fintype ι] (L : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    0 ≤ reversibilityErrorSq L n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [reversibilityErrorSq_succ]
    linarith [lyapunovErrorSq_nonneg (L (n + 1)), lyapunovErrorSq_nonneg (L n)]

/-- Non-piecewise sum form of `reversibilityErrorSq` valid for all `n : ℕ`. -/
theorem reversibilityErrorSq_eq_sum_range {ι : Type*} [Fintype ι] (L : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    reversibilityErrorSq L n =
      ∑ j ∈ Finset.range n, lyapunovErrorSq (L (j + 1)) +
        ∑ k ∈ Finset.range n, lyapunovErrorSq (L (n - 1 - k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [reversibilityErrorSq_succ, ih, Finset.sum_range_succ]
    have h2 : ∑ k ∈ Finset.range (n + 1), lyapunovErrorSq (L (n + 1 - 1 - k)) =
        ∑ m ∈ Finset.range (n + 1), lyapunovErrorSq (L m) :=
      Finset.sum_range_reflect (fun m ↦ lyapunovErrorSq (L m)) (n + 1)
    have h2' : ∑ k ∈ Finset.range n, lyapunovErrorSq (L (n - 1 - k)) =
        ∑ m ∈ Finset.range n, lyapunovErrorSq (L m) :=
      Finset.sum_range_reflect (fun m ↦ lyapunovErrorSq (L m)) n
    rw [h2, Finset.sum_range_succ, h2']
    ring

/-- Closed sum formula `E_{R,n}^2 = E_{L,0}^2 + E_{L,n}^2 + 2 ∑_{k=1}^{n-1} E_{L,k}^2`
when `L 0 = 1` and `n ≥ 1`. -/
theorem reversibilityErrorSq_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ → Matrix ι ι ℝ) (h0 : L 0 = 1) {n : ℕ} (hn : 1 ≤ n) :
    reversibilityErrorSq L n =
      lyapunovErrorSq (1 : Matrix ι ι ℝ) + lyapunovErrorSq (L n) +
        2 * ∑ k ∈ Finset.Ico 1 n, lyapunovErrorSq (L k) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [reversibilityErrorSq_succ, reversibilityErrorSq_zero, h0]
    simp; ring
  | succ k hk ih =>
    rw [reversibilityErrorSq_succ, ih, Finset.sum_Ico_succ_top hk]
    ring

/-- On a `2d`-dimensional symplectic phase space `l ⊕ l`, `E_{L,0}^2 = 2 * card l`. -/
theorem reversibilityErrorSq_eq_sum_symplectic {l : Type*} [Fintype l] [DecidableEq l]
    (L : ℕ → Matrix (l ⊕ l) (l ⊕ l) ℝ) (h0 : L 0 = 1) {n : ℕ} (hn : 1 ≤ n) :
    reversibilityErrorSq L n =
      2 * Fintype.card l + lyapunovErrorSq (L n) +
        2 * ∑ k ∈ Finset.Ico 1 n, lyapunovErrorSq (L k) := by
  rw [reversibilityErrorSq_eq_sum L h0 hn, lyapunovErrorSq_one, Fintype.card_sum]
  push_cast
  ring

/-- For a symplectic map (`∀ y, DM y ∈ Sp(l, ℝ)`), the stochastic variance of `Ξ_{R,n}` equals
the squared reversibility error `reversibilityErrorSq (matrixCocycle M DM x) n`. -/
theorem integral_norm_sq_reversibilityLinearDisp_of_symplectic {Ω : Type*} [MeasurableSpace Ω]
    {l : Type*} [Fintype l] [DecidableEq l] {μ : Measure Ω} {n : ℕ}
    {ξ : Fin (2 * n) → Ω → EuclideanSpace ℝ (l ⊕ l)} (hξ : IsIndependentNoiseFamily μ ξ)
    {M Minv : EuclideanSpace ℝ (l ⊕ l) → EuclideanSpace ℝ (l ⊕ l)}
    {DM : EuclideanSpace ℝ (l ⊕ l) → Matrix (l ⊕ l) (l ⊕ l) ℝ}
    {DMinv : EuclideanSpace ℝ (l ⊕ l) →
      (EuclideanSpace ℝ (l ⊕ l) →L[ℝ] EuclideanSpace ℝ (l ⊕ l))}
    (hinv : ∀ y, Minv (M y) = y)
    (hM : ∀ y, HasFDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) y)
    (hMinv : ∀ y, HasFDerivAt Minv (DMinv y) y)
    (hsp : ∀ y, DM y ∈ Matrix.symplecticGroup l ℝ)
    (x : EuclideanSpace ℝ (l ⊕ l)) :
    ∫ ω, ‖reversibilityLinearDisp M Minv
          (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (DM y)) DMinv x
          (forwardNoise n (fun i ↦ ξ i ω))
          (backwardNoise n (fun i ↦ ξ i ω)) n n‖ ^ 2 ∂μ =
      reversibilityErrorSq (matrixCocycle M DM x) n := by
  rw [integral_norm_sq_reversibilityLinearDisp_eq_trace hξ hinv hM hMinv x,
    trace_reversibilityInvCovMatrix, reversibilityErrorSq_eq_sum_range]
  have hsym : ∀ m : ℕ,
      lyapunovErrorSq (matrixCocycle M DM x m)⁻¹ =
        lyapunovErrorSq (matrixCocycle M DM x m) := fun m ↦
    symplectic_inv_lyapunovErrorSq (matrixCocycle_mem_symplecticGroup M DM hsp x m)
  simp_rw [hsym]

/-- Symplectic lower bound `4 n d ≤ E_{R,n}^2` on `l ⊕ l`. -/
theorem four_mul_card_mul_le_reversibilityErrorSq_of_mem_symplecticGroup
    {l : Type*} [Fintype l] [DecidableEq l]
    (M : EuclideanSpace ℝ (l ⊕ l) → EuclideanSpace ℝ (l ⊕ l))
    (DM : EuclideanSpace ℝ (l ⊕ l) → Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (hsp : ∀ y, DM y ∈ Matrix.symplecticGroup l ℝ)
    (x : EuclideanSpace ℝ (l ⊕ l)) (n : ℕ) :
    4 * (n : ℝ) * Fintype.card l ≤ reversibilityErrorSq (matrixCocycle M DM x) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [reversibilityErrorSq_succ]
    have h1 := two_mul_card_le_lyapunovErrorSq_of_mem_symplecticGroup
      (matrixCocycle_mem_symplecticGroup M DM hsp x (n + 1))
    have h2 := two_mul_card_le_lyapunovErrorSq_of_mem_symplecticGroup
      (matrixCocycle_mem_symplecticGroup M DM hsp x n)
    push_cast
    linarith

end ReversibilityErrorSum

section RoundOffAndTimeReversal

/-- Modified reversibility error due to finite-precision round-off:
`E_{REM,n}(x) = ‖M_eps⁻¹^[n](M_eps^[n](x)) - x‖ / ε`. -/
@[expose] noncomputable def reversibilityRoundOffError {E : Type*} [NormedAddCommGroup E]
    (M_eps M_inv_eps : E → E) (ε : ℝ) (n : ℕ) (x : E) : ℝ :=
  ‖M_inv_eps^[n] (M_eps^[n] x) - x‖ / ε

theorem reversibilityRoundOffError_def {E : Type*} [NormedAddCommGroup E]
    (M_eps M_inv_eps : E → E) (ε : ℝ) (n : ℕ) (x : E) :
    reversibilityRoundOffError M_eps M_inv_eps ε n x =
      ‖M_inv_eps^[n] (M_eps^[n] x) - x‖ / ε := rfl

theorem reversibilityRoundOffError_nonneg {E : Type*} [NormedAddCommGroup E]
    (M_eps M_inv_eps : E → E) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) (x : E) :
    0 ≤ reversibilityRoundOffError M_eps M_inv_eps ε n x :=
  div_nonneg (norm_nonneg _) hε

@[simp]
theorem reversibilityRoundOffError_eq_zero_of_exact {E : Type*} [NormedAddCommGroup E]
    {M M_inv : E → E} (hinv : ∀ y, M_inv (M y) = y) (ε : ℝ) (n : ℕ) (x : E) :
    reversibilityRoundOffError M M_inv ε n x = 0 := by
  simp [reversibilityRoundOffError_def, iterate_leftInverse_eq hinv n x]

/-- Time-reversal conjugation under an involution `S`: if `M_inv = S ∘ M ∘ S`, then
`M_inv^[n] = S ∘ M^[n] ∘ S` for all `n : ℕ`. -/
theorem iterate_inv_eq_conj_of_reversible {E : Type*} {M M_inv S : E → E}
    (hS : Function.Involutive S) (hMinv : M_inv = S ∘ M ∘ S) (n : ℕ) :
    M_inv^[n] = S ∘ M^[n] ∘ S := by
  funext x
  induction n generalizing x with
  | zero => simp [hS x]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [hMinv, Function.comp_apply, hS (M (S x))]

/-- When a map `M` satisfies time-reversal symmetry `M (S (M y)) = S y` with involution `S` and
`M_inv = S ∘ M ∘ S`, velocity-flip plus forward iteration reverses `n` steps of `M`. -/
theorem iterate_comp_eq_id_of_reversible {E : Type*} {M M_inv S : E → E}
    (hS : Function.Involutive S) (hMinv : M_inv = S ∘ M ∘ S)
    (hrev : ∀ y, M (S (M y)) = S y) (n : ℕ) :
    (∀ x, M_inv^[n] (M^[n] x) = x) ∧ (∀ x, S (M^[n] (S (M^[n] x))) = x) := by
  have hinv : ∀ y, M_inv (M y) = y := fun y ↦ by
    simp [hMinv, Function.comp_apply, hrev y, hS y]
  have h1 : ∀ x, M_inv^[n] (M^[n] x) = x := fun x ↦ iterate_leftInverse_eq hinv n x
  have h2 : ∀ x, S (M^[n] (S (M^[n] x))) = x := fun x ↦ by
    have hconj := congrFun (iterate_inv_eq_conj_of_reversible hS hMinv n) (M^[n] x)
    simpa [Function.comp_apply] using hconj.symm.trans (h1 x)
  exact ⟨h1, h2⟩

end RoundOffAndTimeReversal

end

end Papers.arxiv_2101_04589
