module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Tsuzuki, Kentaro Ohki, "Low-rank
   approximated Kalman filter using Oja's principal component flow for discrete-time linear
   systems", arXiv:2407.05675, https://arxiv.org/abs/2407.05675v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.Analysis.ODE.HyperbolicLinear
import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Oja Principal Component Flow on the Stiefel Manifold

This module formalizes the Oja flow ODE, Stiefel manifold invariance, equilibrium set $\mathbb{S}$,
right orthogonal gauge invariance, real spectral gap, and principal equilibrium set $\mathcal{U}$
from Section 2.2 of Daiki Tsuzuki and Kentaro Ohki, *Low-rank approximated Kalman filter using Oja's
principal component flow for discrete-time linear systems* (`arXiv:2407.05675v1`), proved under
standard Lean axioms. (Stability of $\mathcal{U}$, eigenvalue preservation, and the Section 5
continuous-time reduced QR gauge relation are formalized in `OjaStability`, `OjaEigenvalues`,
and `ContinuousQRGauge`.)

## Main declarations

- **Oja vector field and flow solutions**:
  `ojaVecField`, `IsOjaSol`, `ojaVecField_mem_stiefelTangentSubspace`, `contDiff_ojaVecField`,
  `existsUnique_globalForward_ojaSol`, and `mem_stiefelMatrixSet_of_isOjaSol` establishing global
  existence, uniqueness, and Stiefel manifold invariance for every initial point in
  `Matrix.stiefelMatrixSet n r` and every speed parameter $\varepsilon > 0$.
- **Equilibrium set $\mathbb{S}$, orthogonal gauge invariance, and subspace invariance**:
  `ojaEquilibriumSet`, `mem_ojaEquilibriumSet_iff`, right `O(r)`-invariance
  (`mul_mem_ojaEquilibriumSet`), and invariant-subspace characterizations
  (`mulVec_mem_range_of_mem_ojaEquilibriumSet`,
  `mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet`).
- **Principal equilibrium set $\mathcal{U}$ and real spectral gap**:
  `ojaSpectralGap`, `ojaPrincipalSet`, `charpoly_eq_mul_compl_of_mem_ojaEquilibriumSet`,
  `mem_ojaPrincipalSet_iff_compl_charpoly`, and `ojaPrincipalSet_nonempty_of_spectralGap`.

## Source correspondence

Corresponds to `SICE24.tex`:
- Equation `(eq:DFOja)` and Stiefel invariance (Section 2.2, lines 141–150):
  `ojaVecField`, `IsOjaSol`, `existsUnique_globalForward_ojaSol`,
  `mem_stiefelMatrixSet_of_isOjaSol`, `ojaEquilibriumSet`, `mul_mem_ojaEquilibriumSet`.
- Spectral gap and principal equilibrium set $\mathcal{U}$ (Section 2.2, lines 85, 154–172):
  `ojaSpectralGap`, `ojaPrincipalSet`, `mem_ojaPrincipalSet_iff_compl_charpoly`,
  `ojaPrincipalSet_nonempty_of_spectralGap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_05675

open Filter Matrix Polynomial Set Topology
open scoped Matrix.Norms.Frobenius

/-! ### 1. Matrix Calculus Helpers and Oja Vector Field -/

section OjaVectorField

variable {n r : Type*}

private lemma hasDerivWithinAt_matrix_mul {a b c : Type*} [Finite a] [Fintype b] [Finite c]
    {U : ℝ → Matrix a b ℝ} {V : ℝ → Matrix b c ℝ} {U' : Matrix a b ℝ} {V' : Matrix b c ℝ}
    {S : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U U' S t) (hV : HasDerivWithinAt V V' S t) :
    HasDerivWithinAt (fun s ↦ U s * V s) (U' * V t + U t * V') S t := by
  let : Fintype a := Fintype.ofFinite a
  let : Fintype c := Fintype.ofFinite c
  have hUij : ∀ i k, HasDerivWithinAt (fun s ↦ U s i k) (U' i k) S t := fun i k ↦
    ((Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt t hU
  have hVij : ∀ k j, HasDerivWithinAt (fun s ↦ V s k j) (V' k j) S t := fun k j ↦
    ((Matrix.entryLinearMap ℝ ℝ k j).toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt t hV
  have hpi : HasDerivWithinAt (fun s (i : a) (j : c) ↦ (U s * V s) i j)
      (fun (i : a) (j : c) ↦ (U' * V t + U t * V') i j) S t := by
    rw [hasDerivWithinAt_pi]; intro i; rw [hasDerivWithinAt_pi]; intro j
    simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ (hUij i k).fun_mul (hVij k j)
  let toMat : (a → c → ℝ) →L[ℝ] Matrix a c ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact toMat.hasFDerivAt.comp_hasDerivWithinAt t hpi

private lemma hasDerivAt_matrix_mul {a b c : Type*} [Finite a] [Fintype b] [Finite c]
    {U : ℝ → Matrix a b ℝ} {V : ℝ → Matrix b c ℝ} {U' : Matrix a b ℝ} {V' : Matrix b c ℝ}
    {t : ℝ} (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s ↦ U s * V s) (U' * V t + U t * V') t := by
  let : Fintype a := Fintype.ofFinite a
  let : Fintype c := Fintype.ofFinite c
  have hUij : ∀ i k, HasDerivAt (fun s ↦ U s i k) (U' i k) t := fun i k ↦
    ((Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hU
  have hVij : ∀ k j, HasDerivAt (fun s ↦ V s k j) (V' k j) t := fun k j ↦
    ((Matrix.entryLinearMap ℝ ℝ k j).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hV
  have hpi : HasDerivAt (fun s (i : a) (j : c) ↦ (U s * V s) i j)
      (fun (i : a) (j : c) ↦ (U' * V t + U t * V') i j) t := by
    rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
    simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hUij i k).fun_mul (hVij k j)
  let toMat : (a → c → ℝ) →L[ℝ] Matrix a c ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact toMat.hasFDerivAt.comp_hasDerivAt t hpi

private lemma hasDerivWithinAt_matrix_transpose {a b : Type*} [Finite a] [Finite b]
    {U : ℝ → Matrix a b ℝ} {U' : Matrix a b ℝ} {S : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U U' S t) :
    HasDerivWithinAt (fun s ↦ (U s)ᵀ) U'ᵀ S t := by
  let : Fintype a := Fintype.ofFinite a
  let : Fintype b := Fintype.ofFinite b
  exact (LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := Matrix.transpose_smul }).hasFDerivAt.comp_hasDerivWithinAt t hU

private lemma hasDerivAt_matrix_transpose {a b : Type*} [Finite a] [Finite b]
    {U : ℝ → Matrix a b ℝ} {U' : Matrix a b ℝ} {t : ℝ} (hU : HasDerivAt U U' t) :
    HasDerivAt (fun s ↦ (U s)ᵀ) U'ᵀ t := by
  let : Fintype a := Fintype.ofFinite a
  let : Fintype b := Fintype.ofFinite b
  exact (LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := Matrix.transpose_smul }).hasFDerivAt.comp_hasDerivAt t hU

/-- The Oja flow vector field $\varepsilon^{-1} (I_n - U U^\top) A U$ on
$M_{n \times r}(\mathbb{R})$. -/
noncomputable def ojaVecField [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (ε : ℝ) (U : Matrix n r ℝ) : Matrix n r ℝ :=
  ε⁻¹ • ((1 - U * Uᵀ) * A * U)

/-- Definitional unfolding of `ojaVecField`. -/
theorem ojaVecField_def [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (ε : ℝ) (U : Matrix n r ℝ) :
    ojaVecField A ε U = ε⁻¹ • ((1 - U * Uᵀ) * A * U) := rfl

/-- Expanded algebraic form $\varepsilon^{-1} (A U - U (U^\top A U))$ of `ojaVecField`. -/
theorem ojaVecField_eq_sub [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (ε : ℝ) (U : Matrix n r ℝ) :
    ojaVecField A ε U = ε⁻¹ • (A * U - U * (Uᵀ * A * U)) := by
  rw [ojaVecField_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,
    Matrix.mul_assoc (U * Uᵀ) A U, Matrix.mul_assoc U Uᵀ (A * U), Matrix.mul_assoc Uᵀ A U]

/-- Entrywise evaluation of `ojaVecField`. -/
@[simp, grind =]
theorem ojaVecField_apply [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (ε : ℝ) (U : Matrix n r ℝ) (i : n) (j : r) :
    ojaVecField A ε U i j = ε⁻¹ * ((A * U - U * (Uᵀ * A * U)) i j) := by
  rw [ojaVecField_eq_sub, Matrix.smul_apply, smul_eq_mul]

/-- The Oja vector field vanishes on `U` iff `(1 - U * Uᵀ) * A * U = 0` (when `ε ≠ 0`). -/
theorem ojaVecField_eq_zero_iff [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) {ε : ℝ} (hε : ε ≠ 0) (U : Matrix n r ℝ) :
    ojaVecField A ε U = 0 ↔ (1 - U * Uᵀ) * A * U = 0 := by
  rw [ojaVecField_def, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (inv_ne_zero hε), fun h ↦ Or.inr h⟩

/-- Right orthogonal invariance of `ojaVecField`: for $W \in O(r)$,
$\mathrm{ojaVecField}\,A\,\varepsilon\,(U W) = (\mathrm{ojaVecField}\,A\,\varepsilon\,U) W$. -/
theorem ojaVecField_mul_orthogonal [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (ε : ℝ) (U : Matrix n r ℝ)
    {W : Matrix r r ℝ} (hW : W ∈ Matrix.orthogonalGroup r ℝ) :
    ojaVecField A ε (U * W) = ojaVecField A ε U * W := by
  have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff r ℝ).mp hW
  rw [ojaVecField_def, ojaVecField_def, Matrix.transpose_mul]
  have hUU : (U * W) * (Wᵀ * Uᵀ) = U * Uᵀ := by
    calc (U * W) * (Wᵀ * Uᵀ) = U * (W * Wᵀ) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix r r ℝ) * Uᵀ := by rw [hWWt]
      _ = U * Uᵀ := by rw [Matrix.mul_one]
  rw [hUU, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc]

/-- At every point of the Stiefel manifold `U ∈ Matrix.stiefelMatrixSet n r`, the Oja vector field
lies in the Stiefel tangent subspace `Matrix.stiefelTangentSubspace U`. -/
theorem ojaVecField_mem_stiefelTangentSubspace [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] (A : Matrix n n ℝ) (ε : ℝ)
    {U : Matrix n r ℝ} (hU : U ∈ Matrix.stiefelMatrixSet n r) :
    ojaVecField A ε U ∈ Matrix.stiefelTangentSubspace U := by
  rw [Matrix.mem_stiefelTangentSubspace_iff]
  have hUtU : Uᵀ * U = 1 :=
    (Matrix.isOrthonormalCols_iff).mp ((Matrix.mem_stiefelMatrixSet_iff).mp hU)
  rw [ojaVecField_eq_sub, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  suffices h0 : (A * U - U * (Uᵀ * A * U))ᵀ * U + Uᵀ * (A * U - U * (Uᵀ * A * U)) = 0 by
    rw [h0, smul_zero]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hUtU, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ U (Uᵀ * (A * U)), hUtU, Matrix.one_mul]
  abel

/-- Global smoothness (`C^∞`) of the polynomial map `ojaVecField A ε`. -/
theorem contDiff_ojaVecField [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (ε : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (ojaVecField (r := r) A ε) := by
  have he : ∀ (i : n) (j : r),
      ContDiff ℝ k (fun U : Matrix n r ℝ ↦ ojaVecField A ε U i j) := by
    intro i j
    have hentry : ∀ (a : n) (b : r), ContDiff ℝ k (fun U : Matrix n r ℝ ↦ U a b) := fun a b ↦
      ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap).contDiff
    simp only [ojaVecField_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
    refine contDiff_const.mul (ContDiff.sum fun s _ ↦ (ContDiff.sum fun t _ ↦ ?_).mul (hentry s j))
    exact (contDiff_const.sub (ContDiff.sum fun l _ ↦ (hentry i l).mul (hentry t l))).mul
      contDiff_const
  let toPi : (n → r → ℝ) →L[ℝ] Matrix n r ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hpi : ContDiff ℝ k (fun U : Matrix n r ℝ ↦ fun i j ↦ ojaVecField A ε U i j) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ he i j
  exact toPi.contDiff.comp hpi

/-- Forward Oja flow solution predicate on `[0, ∞)` with initial value `U₀`. -/
def IsOjaSol [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (ε : ℝ) (U₀ : Matrix n r ℝ) (U : ℝ → Matrix n r ℝ) : Prop :=
  ODE.IsGlobalForwardODESol (ojaVecField A ε) univ U₀ U

/-- Definitional unfolding of `IsOjaSol`. -/
theorem isOjaSol_def [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (ε : ℝ) (U₀ : Matrix n r ℝ) (U : ℝ → Matrix n r ℝ) :
    IsOjaSol A ε U₀ U = ODE.IsGlobalForwardODESol (ojaVecField A ε) univ U₀ U := rfl

/-- Simplification equivalence for `IsOjaSol`. -/
@[simp, grind =]
theorem isOjaSol_iff [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (ε : ℝ) (U₀ : Matrix n r ℝ) (U : ℝ → Matrix n r ℝ) :
    IsOjaSol A ε U₀ U ↔
      U 0 = U₀ ∧ ∀ t ≥ 0, HasDerivWithinAt U (ojaVecField A ε (U t)) (Ici 0) t := by
  rw [isOjaSol_def, ODE.isGlobalForwardODESol_iff]
  constructor
  · rintro ⟨h0, _, hd⟩
    exact ⟨h0, hd⟩
  · rintro ⟨h0, hd⟩
    exact ⟨h0, fun _ _ ↦ trivial, hd⟩

/-- Right orthogonal invariance of `IsOjaSol`: if `U` is a forward Oja solution from `U₀` and
`W ∈ O(r)`, then `t ↦ U t * W` is a forward Oja solution from `U₀ * W`. -/
theorem IsOjaSol.mul_orthogonal [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {ε : ℝ} {U₀ : Matrix n r ℝ}
    {U : ℝ → Matrix n r ℝ} (hU : IsOjaSol A ε U₀ U) {W : Matrix r r ℝ}
    (hW : W ∈ Matrix.orthogonalGroup r ℝ) :
    IsOjaSol A ε (U₀ * W) (fun t ↦ U t * W) := by
  rw [isOjaSol_iff] at hU ⊢
  refine ⟨by rw [hU.1], fun t ht ↦ ?_⟩
  have hmul := hasDerivWithinAt_matrix_mul (hU.2 t ht) (hasDerivWithinAt_const t (Ici 0) W)
  rw [Matrix.mul_zero, add_zero, ← ojaVecField_mul_orthogonal A ε (U t) hW] at hmul
  exact hmul

/-- **Stiefel manifold invariance along forward Oja trajectories**: if
`U₀ ∈ Matrix.stiefelMatrixSet n r` and `U` solves the Oja ODE forward on `[0, T)`, then
`U t ∈ Matrix.stiefelMatrixSet n r` for every `t ∈ [0, T)`. -/
theorem mem_stiefelMatrixSet_of_hasDerivWithinAt [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] {A : Matrix n n ℝ} {ε : ℝ} {U : ℝ → Matrix n r ℝ}
    (hU₀ : U 0 ∈ Matrix.stiefelMatrixSet n r) {T : ℝ}
    (hsol : ∀ t ∈ Ico 0 T, HasDerivWithinAt U (ojaVecField A ε (U t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, U t ∈ Matrix.stiefelMatrixSet n r := by
  intro t ht
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff] at hU₀ ⊢
  let E : ℝ → Matrix r r ℝ := fun s ↦ (U s)ᵀ * U s - 1
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hE_cont : ContinuousOn E (Icc 0 t) := fun s hs ↦
    ((hasDerivWithinAt_matrix_mul (hasDerivWithinAt_matrix_transpose (hsol s (hsub hs)))
      (hsol s (hsub hs))).sub_const 1).continuousWithinAt.mono Icc_subset_Ici_self
  have hU_cont : ContinuousOn U (Icc 0 t) := fun s hs ↦
    (hsol s (hsub hs)).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hU_cont
  let K : ℝ := 2 * |ε⁻¹| * (‖A‖ * max M 0 ^ 2)
  have hbound : ∀ s ∈ Ico 0 t,
      ∃ E', HasDerivWithinAt E E' (Ici s) s ∧ ‖E'‖ ≤ K * ‖E s‖ := by
    intro s hs
    have hs_Ico : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hd := (hasDerivWithinAt_matrix_mul
      (hasDerivWithinAt_matrix_transpose (hsol s hs_Ico)) (hsol s hs_Ico)).sub_const 1
    let X := U s
    let E' := -(ε⁻¹ • (Xᵀ * Aᵀ * X * E s + E s * (Xᵀ * A * X)))
    have hE'_eq : (ojaVecField A ε X)ᵀ * X + Xᵀ * ojaVecField A ε X = E' := by
      simp only [ojaVecField_def, E', E, X, transpose_smul, transpose_mul, transpose_sub,
        transpose_one, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
        ← smul_neg]
      congr 1
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      abel
    refine ⟨E', (hd.mono (Ici_subset_Ici.mpr hs.1)).congr_deriv hE'_eq, ?_⟩
    have hX : ‖X‖ ≤ max M 0 := (hM s (Ico_subset_Icc_self hs)).trans (le_max_left _ _)
    have hA_trans : ‖Aᵀ‖ = ‖A‖ := Matrix.frobenius_norm_transpose A
    have hX_trans : ‖Xᵀ‖ = ‖X‖ := Matrix.frobenius_norm_transpose X
    have hterm1 : ‖Xᵀ * Aᵀ * X * E s‖ ≤ ‖A‖ * max M 0 ^ 2 * ‖E s‖ := by
      calc ‖Xᵀ * Aᵀ * X * E s‖
          ≤ ‖Xᵀ * Aᵀ * X‖ * ‖E s‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖Xᵀ * Aᵀ‖ * ‖X‖) * ‖E s‖ := by gcongr; exact Matrix.frobenius_norm_mul _ _
        _ ≤ ((‖Xᵀ‖ * ‖Aᵀ‖) * ‖X‖) * ‖E s‖ := by gcongr; exact Matrix.frobenius_norm_mul _ _
        _ = (‖X‖ * ‖A‖ * ‖X‖) * ‖E s‖ := by rw [hX_trans, hA_trans]
        _ ≤ (max M 0 * ‖A‖ * max M 0) * ‖E s‖ := by gcongr
        _ = ‖A‖ * max M 0 ^ 2 * ‖E s‖ := by ring
    have hterm2 : ‖E s * (Xᵀ * A * X)‖ ≤ ‖A‖ * max M 0 ^ 2 * ‖E s‖ := by
      calc ‖E s * (Xᵀ * A * X)‖
          ≤ ‖E s‖ * ‖Xᵀ * A * X‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ ‖E s‖ * (‖Xᵀ * A‖ * ‖X‖) := by gcongr; exact Matrix.frobenius_norm_mul _ _
        _ ≤ ‖E s‖ * ((‖Xᵀ‖ * ‖A‖) * ‖X‖) := by gcongr; exact Matrix.frobenius_norm_mul _ _
        _ = ‖E s‖ * (‖X‖ * ‖A‖ * ‖X‖) := by rw [hX_trans]
        _ ≤ ‖E s‖ * (max M 0 * ‖A‖ * max M 0) := by gcongr
        _ = ‖A‖ * max M 0 ^ 2 * ‖E s‖ := by ring
    calc ‖E'‖ = |ε⁻¹| * ‖Xᵀ * Aᵀ * X * E s + E s * (Xᵀ * A * X)‖ := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ |ε⁻¹| * (‖Xᵀ * Aᵀ * X * E s‖ + ‖E s * (Xᵀ * A * X)‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ |ε⁻¹| * (‖A‖ * max M 0 ^ 2 * ‖E s‖ + ‖A‖ * max M 0 ^ 2 * ‖E s‖) := by gcongr
      _ = K * ‖E s‖ := by dsimp [K]; ring
  classical
  let E'fun : ℝ → Matrix r r ℝ := fun s ↦ if hs : s ∈ Ico 0 t then (hbound s hs).choose else 0
  have hE0 : E 0 = 0 := by simp [E, hU₀]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := E) (f' := E'fun)
    (K := K) (a := 0) (b := t) hE_cont
    (fun s hs ↦ by
      change HasDerivWithinAt E (E'fun s) (Ici s) s
      simp only [E'fun, dite_eq_left hs]
      exact (hbound s hs).choose_spec.1)
    hE0
    (fun s hs ↦ by
      change ‖E'fun s‖ ≤ K * ‖E s‖
      simp only [E'fun, dite_eq_left hs]
      exact (hbound s hs).choose_spec.2)
    t ⟨ht.1, le_rfl⟩
  exact sub_eq_zero.mp hzero

/-- **Stiefel manifold invariance along global forward Oja solutions**: if
`U₀ ∈ Matrix.stiefelMatrixSet n r` and `IsOjaSol A ε U₀ U`, then `U t ∈ Matrix.stiefelMatrixSet n r`
for all `t ≥ 0`. -/
theorem mem_stiefelMatrixSet_of_isOjaSol [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {ε : ℝ} {U₀ : Matrix n r ℝ}
    {U : ℝ → Matrix n r ℝ} (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet n r) (hU : IsOjaSol A ε U₀ U) :
    ∀ t ≥ 0, U t ∈ Matrix.stiefelMatrixSet n r := fun t ht ↦ by
  rw [isOjaSol_iff] at hU
  exact mem_stiefelMatrixSet_of_hasDerivWithinAt (hU.1 ▸ hU₀)
    (fun s hs ↦ hU.2 s hs.1) t ⟨ht, lt_add_one t⟩

/-- **Global forward existence, uniqueness, and Stiefel invariance for the Oja flow**: for any
`A : Matrix n n ℝ`, any `ε : ℝ`, and any initial matrix `U₀ ∈ Matrix.stiefelMatrixSet n r`, there
exists a unique forward solution `U : ℝ → Matrix n r ℝ` on `[0, ∞)` staying in
`Matrix.stiefelMatrixSet n r` for all `t ≥ 0` and solving `U'(t) = ojaVecField A ε (U t)` for all
`t ≥ 0`. -/
theorem existsUnique_globalForward_ojaSol [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (ε : ℝ) {U₀ : Matrix n r ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet n r) :
    ∃ U : ℝ → Matrix n r ℝ,
      IsOjaSol A ε U₀ U ∧
      (∀ t ≥ 0, U t ∈ Matrix.stiefelMatrixSet n r) ∧
      (∀ t ≥ 0, HasDerivAt U (ojaVecField A ε (U t)) t) ∧
      ∀ V : ℝ → Matrix n r ℝ, IsOjaSol A ε U₀ V → EqOn V U (Ici 0) := by
  have htrap : ∀ (T : ℝ) (U : ℝ → Matrix n r ℝ), 0 < T → U 0 = U₀ →
      (∀ t ∈ Ico 0 T, U t ∈ (univ : Set (Matrix n r ℝ)) ∧
        HasDerivWithinAt U (ojaVecField A ε (U t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, U t ∈ Matrix.stiefelMatrixSet n r := fun T U _ h0 hsol ↦
    mem_stiefelMatrixSet_of_hasDerivWithinAt (h0 ▸ hU₀) (fun s hs ↦ (hsol s hs).2)
  obtain ⟨U, hU0, hU, huniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ (contDiff_ojaVecField A ε 1).contDiffOn (mem_univ U₀)
    (Matrix.isCompact_stiefelMatrixSet n r) (subset_univ _) htrap
  have hU_sol : IsOjaSol A ε U₀ U :=
    (isOjaSol_iff A ε U₀ U).mpr ⟨hU0, fun t ht ↦ (hU t ht).2.2.hasDerivWithinAt⟩
  refine ⟨U, hU_sol, fun t ht ↦ (hU t ht).2.1, fun t ht ↦ (hU t ht).2.2, ?_⟩
  intro V hV
  rw [isOjaSol_iff] at hV
  exact huniq V hV.1 (fun t ht ↦ ⟨trivial, hV.2 t ht⟩)

end OjaVectorField

/-! ### 2. Equilibrium Set, Invariant Subspaces, and Principal Spectral Set -/

section EquilibriumAndSpectralGap

/-- The Oja equilibrium set $\mathbb{S}(A, r) \subseteq \mathrm{St}(r, n)$ consisting of all
Stiefel matrices $U$ satisfying $(I_n - U U^\top) A U = 0$. -/
def ojaEquilibriumSet {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) : Set (Matrix n r ℝ) :=
  {U ∈ Matrix.stiefelMatrixSet n r | (1 - U * Uᵀ) * A * U = 0}

/-- Definitional unfolding of `ojaEquilibriumSet`. -/
theorem ojaEquilibriumSet_def {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) :
    ojaEquilibriumSet (r := r) A =
      {U ∈ Matrix.stiefelMatrixSet n r | (1 - U * Uᵀ) * A * U = 0} := rfl

/-- Membership characterization for `ojaEquilibriumSet`. -/
@[simp, grind =]
theorem mem_ojaEquilibriumSet_iff {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] {A : Matrix n n ℝ} {U : Matrix n r ℝ} :
    U ∈ ojaEquilibriumSet A ↔
      U ∈ Matrix.stiefelMatrixSet n r ∧ (1 - U * Uᵀ) * A * U = 0 := Iff.rfl

/-- An equilibrium $U \in \mathbb{S}(A, r)$ satisfies $A U = U (U^\top A U)$, so its column space
is $A$-invariant. -/
theorem mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {U : Matrix n r ℝ}
    (hU : U ∈ ojaEquilibriumSet A) :
    A * U = U * (Uᵀ * A * U) := by
  have heq := (mem_ojaEquilibriumSet_iff.mp hU).2
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc (U * Uᵀ) A U,
    Matrix.mul_assoc U Uᵀ (A * U), ← Matrix.mul_assoc Uᵀ A U] at heq
  exact sub_eq_zero.mp heq

/-- Equivalent `A * U = U * (Uᵀ * A * U)` characterization of `ojaEquilibriumSet`. -/
theorem mem_ojaEquilibriumSet_iff_mul_eq {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] {A : Matrix n n ℝ} {U : Matrix n r ℝ} :
    U ∈ ojaEquilibriumSet A ↔
      U ∈ Matrix.stiefelMatrixSet n r ∧ A * U = U * (Uᵀ * A * U) := by
  refine ⟨fun hU ↦ ⟨hU.1, mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet hU⟩, fun ⟨hSt, h⟩ ↦ ?_⟩
  refine ⟨hSt, ?_⟩
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc (U * Uᵀ) A U,
    Matrix.mul_assoc U Uᵀ (A * U), ← Matrix.mul_assoc Uᵀ A U, h, sub_self]

/-- Every Stiefel matrix whose columns are $A$-invariant is in `ojaEquilibriumSet A`. -/
theorem mem_ojaEquilibriumSet_of_mul_eq_mul {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] {A : Matrix n n ℝ} {U : Matrix n r ℝ} (hU : U ∈ Matrix.stiefelMatrixSet n r)
    {B : Matrix r r ℝ} (hB : A * U = U * B) :
    U ∈ ojaEquilibriumSet A := by
  rw [mem_ojaEquilibriumSet_iff_mul_eq]
  have hUtU : Uᵀ * U = 1 :=
    (Matrix.isOrthonormalCols_iff).mp ((Matrix.mem_stiefelMatrixSet_iff).mp hU)
  have hBU : Uᵀ * A * U = B := by
    rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc Uᵀ U B, hUtU, Matrix.one_mul]
  exact ⟨hU, hBU ▸ hB⟩

/-- Column-space invariance of `A.mulVecLin` along `U ∈ ojaEquilibriumSet A`. -/
theorem mulVec_mem_range_of_mem_ojaEquilibriumSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {U : Matrix n r ℝ}
    (hU : U ∈ ojaEquilibriumSet A) {x : n → ℝ} (hx : x ∈ LinearMap.range U.mulVecLin) :
    A *ᵥ x ∈ LinearMap.range U.mulVecLin := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(Uᵀ * A * U) *ᵥ y, ?_⟩
  change U *ᵥ ((Uᵀ * A * U) *ᵥ y) = A *ᵥ (U *ᵥ y)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet hU]

/-- Right $O(r)$-gauge invariance of `ojaEquilibriumSet`: if $U \in \mathbb{S}(A, r)$ and
$W \in O(r)$, then $U W \in \mathbb{S}(A, r)$. -/
theorem mul_mem_ojaEquilibriumSet {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] {A : Matrix n n ℝ} {U : Matrix n r ℝ} (hU : U ∈ ojaEquilibriumSet A)
    {W : Matrix r r ℝ} (hW : W ∈ Matrix.orthogonalGroup r ℝ) :
    U * W ∈ ojaEquilibriumSet A := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    have hUtU : Uᵀ * U = 1 :=
      (Matrix.isOrthonormalCols_iff).mp ((Matrix.mem_stiefelMatrixSet_iff).mp hU.1)
    have hWtW : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' r ℝ).mp hW
    calc (U * W)ᵀ * (U * W)
        = Wᵀ * ((Uᵀ * U) * W) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Wᵀ * W := by rw [hUtU, Matrix.one_mul]
      _ = 1 := hWtW
  · have h : ojaVecField A 1 U * W = 0 := by
      rw [ojaVecField_def, inv_one, one_smul, (mem_ojaEquilibriumSet_iff.mp hU).2, Matrix.zero_mul]
    rwa [← ojaVecField_eq_zero_iff A one_ne_zero, ojaVecField_mul_orthogonal A 1 U hW]

/-- `ojaEquilibriumSet A` is compact in $M_{n \times r}(\mathbb{R})$. -/
theorem isCompact_ojaEquilibriumSet {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] (A : Matrix n n ℝ) : IsCompact (ojaEquilibriumSet (r := r) A) := by
  have hclosed : IsClosed {U : Matrix n r ℝ | (1 - U * Uᵀ) * A * U = 0} := by
    refine isClosed_eq ?_ continuous_const
    exact ((continuous_const.sub
      (continuous_id.matrix_mul continuous_id.matrix_transpose)).matrix_mul
      continuous_const).matrix_mul continuous_id
  exact (Matrix.isCompact_stiefelMatrixSet n r).inter_right hclosed

/-- Real-part spectral gap condition at rank $r$ for $A \in M_n(\mathbb{R})$: there exists
$\theta \in \mathbb{R}$ strictly separating the $r$ dominant complex eigenvalues (counted with
algebraic multiplicity in `(A.charpoly.map (algebraMap ℝ ℂ)).roots`) from the remaining $n - r$.
Equivalently, $\Re(\lambda_r(A)) > \Re(\lambda_{r+1}(A))$ when $0 < r < n$. -/
def ojaSpectralGap {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (r : ℕ) : Prop :=
  ∃ θ : ℝ, ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re)).card = r

/-- Definitional unfolding of `ojaSpectralGap`. -/
theorem ojaSpectralGap_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (r : ℕ) :
    ojaSpectralGap A r =
      (∃ θ : ℝ,
        ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re)).card = r) := rfl

/-- Characterization of `ojaSpectralGap`. -/
@[simp, grind =]
theorem ojaSpectralGap_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (r : ℕ) :
    ojaSpectralGap A r ↔
      ∃ θ : ℝ,
        ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re)).card = r :=
  Iff.rfl

/-- Any spectral gap `ojaSpectralGap A r` satisfies `r ≤ Fintype.card n`. -/
theorem ojaSpectralGap.le_card {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {r : ℕ} (hgap : ojaSpectralGap A r) : r ≤ Fintype.card n := by
  obtain ⟨θ, hcard⟩ := hgap
  rw [← hcard]
  have h1 := Multiset.card_le_card
    (Multiset.filter_le (fun z : ℂ ↦ θ < z.re) (A.charpoly.map (algebraMap ℝ ℂ)).roots)
  have h2 := Polynomial.card_roots' (A.charpoly.map (algebraMap ℝ ℂ))
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    Matrix.charpoly_natDegree_eq_dim] at h2
  exact h1.trans h2

/-- **Canonical principal equilibrium set $\mathcal{U}(A, r)$**: Stiefel equilibria
$U \in \mathbb{S}(A, r)$ whose reduced matrix $U^\top A U$ captures the $r$ dominant complex
eigenvalues of $A$ (for every threshold $\theta$ witnessing `ojaSpectralGap A r`, all complex
eigenvalues of $U^\top A U$ have real part $> \theta$ while all remaining eigenvalues of $A$ not
in $(U^\top A U)$ have real part $\le \theta$). When no spectral gap exists at $r$, this is `∅`. -/
def ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) : Set (Matrix n r ℝ) :=
  {U ∈ ojaEquilibriumSet A |
    ∃ θ : ℝ,
      ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re)).card =
        Fintype.card r ∧
      (∀ z : ℂ, aeval z (Uᵀ * A * U).charpoly = 0 → θ < z.re) ∧
      ∃ q : ℝ[X], A.charpoly = (Uᵀ * A * U).charpoly * q ∧
        ∀ z : ℂ, aeval z q = 0 → z.re ≤ θ}

/-- Definitional unfolding of `ojaPrincipalSet`. -/
theorem ojaPrincipalSet_def {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) :
    ojaPrincipalSet (r := r) A =
      {U ∈ ojaEquilibriumSet A |
        ∃ θ : ℝ,
          ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re)).card =
            Fintype.card r ∧
          (∀ z : ℂ, aeval z (Uᵀ * A * U).charpoly = 0 → θ < z.re) ∧
          ∃ q : ℝ[X], A.charpoly = (Uᵀ * A * U).charpoly * q ∧
            ∀ z : ℂ, aeval z q = 0 → z.re ≤ θ} := rfl

/-- `ojaPrincipalSet A` is a subset of `ojaEquilibriumSet A`. -/
theorem ojaPrincipalSet_subset_ojaEquilibriumSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (A : Matrix n n ℝ) :
    ojaPrincipalSet (r := r) A ⊆ ojaEquilibriumSet A := fun _ hU ↦ hU.1

/-- Right $O(r)$-gauge invariance of `ojaPrincipalSet`: if $U \in \mathcal{U}(A, r)$ and
$W \in O(r)$, then $U W \in \mathcal{U}(A, r)$. -/
theorem mul_mem_ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] {A : Matrix n n ℝ} {U : Matrix n r ℝ} (hU : U ∈ ojaPrincipalSet A)
    {W : Matrix r r ℝ} (hW : W ∈ Matrix.orthogonalGroup r ℝ) :
    U * W ∈ ojaPrincipalSet A := by
  have hchar : ((U * W)ᵀ * A * (U * W)).charpoly = (Uᵀ * A * U).charpoly := by
    have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff r ℝ).mp hW
    calc ((U * W)ᵀ * A * (U * W)).charpoly
        = (Wᵀ * ((Uᵀ * A * U) * W)).charpoly := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((Uᵀ * A * U) * W * Wᵀ).charpoly := Matrix.charpoly_mul_comm Wᵀ _
      _ = (Uᵀ * A * U).charpoly := by rw [Matrix.mul_assoc, hWWt, Matrix.mul_one]
  refine ⟨mul_mem_ojaEquilibriumSet hU.1 hW, ?_⟩
  rcases hU.2 with ⟨θ, hcard, hdom, q, hmul, htail⟩
  exact ⟨θ, hcard, fun z hz ↦ hdom z (hchar ▸ hz), q, hchar ▸ hmul, htail⟩

end EquilibriumAndSpectralGap

section SpectralSplittingAndProposition3

open Polynomial

private lemma star_aeval_real (q : ℝ[X]) (z : ℂ) :
    (starRingEnd ℂ) (aeval z q) = aeval (starRingEnd ℂ z) q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial n a => simp

private lemma real_monic_split_re :
    ∀ (d : ℕ) (p : ℝ[X]), p.natDegree = d → p.Monic → ∀ θ : ℝ,
      ∃ f₁ f₂ : ℝ[X], f₁.Monic ∧ f₂.Monic ∧ p = f₁ * f₂ ∧
        (∀ z : ℂ, aeval z f₁ = 0 → θ < z.re) ∧
        (∀ z : ℂ, aeval z f₂ = 0 → z.re ≤ θ) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p hdeg hp θ
    by_cases h0 : p.natDegree = 0
    · rw [hp.natDegree_eq_zero] at h0
      refine ⟨1, 1, monic_one, monic_one, by rw [h0, mul_one], ?_, ?_⟩ <;>
        intro z hz <;> simp at hz
    · have hdegC : (p.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
        rw [degree_eq_natDegree (hp.map (algebraMap ℝ ℂ)).ne_zero,
          hp.natDegree_map (algebraMap ℝ ℂ)]
        exact Nat.cast_ne_zero.mpr h0
      obtain ⟨z₀, hz₀⟩ := (IsAlgClosed.splits (p.map (algebraMap ℝ ℂ))).exists_eval_eq_zero hdegC
      have hz₀_aeval : aeval z₀ p = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact hz₀
      by_cases him : z₀.im = 0
      · have hz₀_real : (z₀.re : ℂ) = z₀ := Complex.ext rfl him.symm
        have hroot_r : p.eval z₀.re = 0 := by
          apply (algebraMap ℝ ℂ).injective
          rw [map_zero, ← eval₂_hom (algebraMap ℝ ℂ) z₀.re, show (algebraMap ℝ ℂ) z₀.re = z₀ from
            hz₀_real, eval₂_eq_eval_map]
          exact hz₀
        obtain ⟨q, hq_eq⟩ := dvd_iff_isRoot.mpr hroot_r
        have hq_monic : q.Monic := (monic_X_sub_C z₀.re).of_mul_monic_left (hq_eq ▸ hp)
        have hq_deg : q.natDegree < d := by
          rw [← hdeg, hq_eq, (monic_X_sub_C z₀.re).natDegree_mul' hq_monic.ne_zero,
            natDegree_X_sub_C]
          omega
        obtain ⟨q₁, q₂, hq₁, hq₂, hqq, hq₁_re, hq₂_re⟩ := ih q.natDegree hq_deg q rfl hq_monic θ
        by_cases hθ : θ < z₀.re
        · refine ⟨(X - C z₀.re) * q₁, q₂, (monic_X_sub_C _).mul hq₁, hq₂,
            by rw [hq_eq, hqq, mul_assoc], ?_, hq₂_re⟩
          intro z hz
          simp only [map_mul, mul_eq_zero, map_sub, aeval_X, aeval_C] at hz
          rcases hz with hlin | hz1
          · have : z = (z₀.re : ℂ) := sub_eq_zero.mp hlin
            simpa [this] using hθ
          · exact hq₁_re z hz1
        · refine ⟨q₁, (X - C z₀.re) * q₂, hq₁, (monic_X_sub_C _).mul hq₂,
            by rw [hq_eq, hqq]; ring, hq₁_re, ?_⟩
          intro z hz
          simp only [map_mul, mul_eq_zero, map_sub, aeval_X, aeval_C] at hz
          rcases hz with hlin | hz2
          · have : z = (z₀.re : ℂ) := sub_eq_zero.mp hlin
            simpa [this] using not_lt.mp hθ
          · exact hq₂_re z hz2
      · let g : ℝ[X] := X ^ 2 - C (2 * z₀.re) * X + C (z₀.re ^ 2 + z₀.im ^ 2)
        have hg_monic : g.Monic := by dsimp [g]; monicity!
        have hg_deg : g.natDegree = 2 := by dsimp [g]; compute_degree!
        have hg_map : g.map (algebraMap ℝ ℂ) = (X - C z₀) * (X - C (star z₀)) := by
          have hz1 : ((2 * z₀.re : ℝ) : ℂ) = z₀ + star z₀ :=
            Complex.ext (by simp; ring) (by simp)
          have hz2 : ((z₀.re ^ 2 + z₀.im ^ 2 : ℝ) : ℂ) = z₀ * star z₀ := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
            push_cast; ring
          dsimp [g]
          simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
            Polynomial.map_X, Polynomial.map_C]
          change X ^ 2 - C ((2 * z₀.re : ℝ) : ℂ) * X + C ((z₀.re ^ 2 + z₀.im ^ 2 : ℝ) : ℂ) =
            (X - C z₀) * (X - C (star z₀))
          rw [hz1, hz2]
          simp only [map_add, map_mul]
          ring
        have hzc_aeval : aeval (star z₀) p = 0 := by
          have h := star_aeval_real p z₀
          rw [hz₀_aeval, map_zero] at h
          simpa using h.symm
        have hrem_zero : p %ₘ g = 0 := by
          let r := p %ₘ g
          have hg_ne1 : g ≠ 1 := fun h ↦ by
            have := congrArg natDegree h
            rw [hg_deg, natDegree_one] at this
            omega
          have hr_deg : r.natDegree < 2 := by
            have hlt := natDegree_modByMonic_lt p hg_monic hg_ne1
            rwa [hg_deg] at hlt
          have hdiv := modByMonic_add_div p g
          have hrz₀ : (r.map (algebraMap ℝ ℂ)).eval z₀ = 0 := by
            have h1 := congrArg (eval z₀ ∘ Polynomial.map (algebraMap ℝ ℂ)) hdiv
            simp only [Function.comp_def, Polynomial.map_add, Polynomial.map_mul,
              eval_add, eval_mul, hg_map, eval_sub, eval_X, eval_C, sub_self, zero_mul,
              add_zero] at h1
            rwa [hz₀] at h1
          have hrzc : (r.map (algebraMap ℝ ℂ)).eval (star z₀) = 0 := by
            have h1 := congrArg (eval (star z₀) ∘ Polynomial.map (algebraMap ℝ ℂ)) hdiv
            simp only [Function.comp_def, Polynomial.map_add, Polynomial.map_mul,
              eval_add, eval_mul, hg_map, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_mul,
              add_zero] at h1
            have hpc : (p.map (algebraMap ℝ ℂ)).eval (star z₀) = 0 := by
              rw [← eval₂_eq_eval_map, ← aeval_def]; exact hzc_aeval
            rwa [hpc] at h1
          have hr_eq : r.map (algebraMap ℝ ℂ) = 0 := by
            by_contra hr0
            have hcard : (r.map (algebraMap ℝ ℂ)).roots.card ≤ 1 := by
              have hle := card_roots' (r.map (algebraMap ℝ ℂ))
              have hdeg_r : (r.map (algebraMap ℝ ℂ)).natDegree ≤ 1 := by
                rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; omega
              omega
            have hne : z₀ ≠ star z₀ := fun h ↦ him (by
              have him' := congrArg Complex.im h
              simp at him'
              linarith)
            have h2 : 2 ≤ (r.map (algebraMap ℝ ℂ)).roots.card := by
              have h1 : {z₀, star z₀} ⊆ (r.map (algebraMap ℝ ℂ)).roots.toFinset := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rw [Multiset.mem_toFinset, mem_roots hr0]
                rcases hx with rfl | rfl <;> assumption
              have hle := (Finset.card_le_card h1).trans (Multiset.toFinset_card_le _)
              rw [Finset.card_pair hne] at hle
              exact hle
            omega
          exact Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
            (by simpa using hr_eq)
        have hdiv : g * (p /ₘ g) = p := by
          have h := modByMonic_add_div p g
          rwa [hrem_zero, zero_add] at h
        let q := p /ₘ g
        have hq_monic : q.Monic := hg_monic.of_mul_monic_left (hdiv.symm ▸ hp)
        have hq_deg : q.natDegree < d := by
          rw [← hdeg, ← hdiv, hg_monic.natDegree_mul' hq_monic.ne_zero, hg_deg]
          omega
        obtain ⟨q₁, q₂, hq₁, hq₂, hqq, hq₁_re, hq₂_re⟩ :=
          ih q.natDegree hq_deg q rfl hq_monic θ
        have hg_roots : ∀ z : ℂ, aeval z g = 0 → z.re = z₀.re := fun z hz ↦ by
          have hz' : (g.map (algebraMap ℝ ℂ)).eval z = 0 := by
            rwa [← eval₂_eq_eval_map, ← aeval_def]
          rw [hg_map, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero,
            sub_eq_zero, sub_eq_zero] at hz'
          rcases hz' with rfl | rfl <;> simp
        by_cases hθ : θ < z₀.re
        · refine ⟨g * q₁, q₂, hg_monic.mul hq₁, hq₂, ?_, ?_, hq₂_re⟩
          · rw [← hdiv]; change g * q = g * q₁ * q₂; rw [hqq, mul_assoc]
          · intro z hz
            simp only [map_mul, mul_eq_zero] at hz
            rcases hz with hzg | hz1
            · exact (hg_roots z hzg).symm ▸ hθ
            · exact hq₁_re z hz1
        · refine ⟨q₁, g * q₂, hq₁, hg_monic.mul hq₂, ?_, hq₁_re, ?_⟩
          · rw [← hdiv]; change g * q = q₁ * (g * q₂); rw [hqq]; ring
          · intro z hz
            simp only [map_mul, mul_eq_zero] at hz
            rcases hz with hzg | hz2
            · exact (hg_roots z hzg).symm ▸ not_lt.mp hθ
            · exact hq₂_re z hz2

private lemma isCoprime_of_disjoint_complex_roots {f₁ f₂ : ℝ[X]} (hf₁ : f₁ ≠ 0)
    (hdisj : ∀ z : ℂ, aeval z f₁ = 0 → aeval z f₂ ≠ 0) : IsCoprime f₁ f₂ := by
  classical
  rw [← EuclideanDomain.gcd_isUnit_iff]
  set g := EuclideanDomain.gcd f₁ f₂
  have hg_ne0 : g ≠ 0 := fun h ↦ hf₁ (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  by_contra hg_not_unit
  have hg_deg : g.natDegree ≠ 0 := fun h0 ↦ hg_not_unit (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    exact isUnit_C.mpr (Ne.isUnit (by
      rintro h; apply hg_ne0; rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero])))
  have hg_degC : (g.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
    rw [degree_eq_natDegree (Polynomial.map_ne_zero hg_ne0),
      natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact Nat.cast_ne_zero.mpr hg_deg
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits (g.map (algebraMap ℝ ℂ))).exists_eval_eq_zero hg_degC
  have hz_g : aeval z g = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact hz
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_left f₁ f₂
  obtain ⟨q₂, hq₂⟩ := EuclideanDomain.gcd_dvd_right f₁ f₂
  have hz1 : aeval z f₁ = 0 := by rw [hq₁, map_mul, hz_g, zero_mul]
  have hz2 : aeval z f₂ = 0 := by rw [hq₂, map_mul, hz_g, zero_mul]
  exact hdisj z hz1 hz2

private lemma aeval_submatrix_restrict_eq_zero {m : Type*} [Finite m]
    (T : (m → ℝ) →ₗ[ℝ] (m → ℝ)) {W : Submodule ℝ (m → ℝ)} (hW : ∀ x ∈ W, T x ∈ W)
    (f : ℝ[X]) (hker : W ≤ LinearMap.ker (aeval T f)) :
    let b := Module.finBasis ℝ W
    aeval (LinearMap.toMatrix b b (T.restrict hW)) f = 0 := by
  intro b
  have hres : aeval (T.restrict hW) f = 0 := by
    ext ⟨x, hx⟩ i
    have hcoe : ∀ p : ℝ[X], ∀ y : W,
        ((aeval (T.restrict hW) p y : W) : m → ℝ) = aeval T p (y : m → ℝ) := by
      intro p y
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp [ha, hb]
      | monomial n a =>
        simp only [aeval_monomial]
        change ((a • (T.restrict hW ^ n) y : W) : m → ℝ) = a • (T ^ n) (y : m → ℝ)
        rw [Submodule.coe_smul]
        congr 1
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ', pow_succ']
          change ((T.restrict hW ((T.restrict hW ^ n) y) : W) : m → ℝ) = T ((T ^ n) ↑y)
          have hrestr : ((T.restrict hW ((T.restrict hW ^ n) y) : W) : m → ℝ) =
              T ((T.restrict hW ^ n) y : m → ℝ) := rfl
          rw [hrestr, ihn]
    have hzero : ((aeval (T.restrict hW) f ⟨x, hx⟩ : W) : m → ℝ) = 0 := by
      rw [hcoe f ⟨x, hx⟩]
      exact LinearMap.mem_ker.mp (hker hx)
    simpa only [LinearMap.zero_apply, ZeroMemClass.coe_zero] using congrFun hzero i
  change aeval (LinearMap.toMatrixAlgEquiv b (T.restrict hW)) f = 0
  have hφ : aeval (LinearMap.toMatrixAlgEquiv b (T.restrict hW)) f =
      LinearMap.toMatrixAlgEquiv b (aeval (T.restrict hW) f) :=
    Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b) (T.restrict hW) f
  rw [hφ, hres, map_zero]

private lemma complex_root_aeval_eq_zero_of_ann {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ[X]} (hBf : aeval B f = 0) {z : ℂ} (hz : aeval z B.charpoly = 0) :
    aeval z f = 0 := by
  let BC : Matrix (Fin d) (Fin d) ℂ := B.map (algebraMap ℝ ℂ)
  have hzC : BC.charpoly.eval z = 0 := by
    have hmap : BC.charpoly = B.charpoly.map (algebraMap ℝ ℂ) := Matrix.charpoly_map B _
    rwa [hmap, ← eval₂_eq_eval_map, ← aeval_def]
  rw [Matrix.eval_charpoly] at hzC
  have hneg : Matrix.scalar (Fin d) z - BC = -(BC - z • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, det_neg, Fintype.card_fin, mul_eq_zero] at hzC
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hzC.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  have hv_eig : BC *ᵥ v = z • v :=
    sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)
  have hpow : ∀ k : ℕ, (BC ^ k) *ᵥ v = (z ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (BC ^ (k + 1)) *ᵥ v = (BC * BC ^ k) *ᵥ v := by rw [pow_succ']
        _ = BC *ᵥ ((BC ^ k) *ᵥ v) := by rw [mulVec_mulVec]
        _ = BC *ᵥ ((z ^ k) • v) := by rw [ih]
        _ = (z ^ k) • (BC *ᵥ v) := mulVec_smul _ _ _
        _ = (z ^ k) • (z • v) := by rw [hv_eig]
        _ = (z ^ (k + 1)) • v := by rw [smul_smul, pow_succ]
  have haev : ∀ p : ℝ[X], (aeval BC p) *ᵥ v = (aeval z p) • v := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [add_mulVec, ha, hb, add_smul]
    | monomial n a =>
      simp only [aeval_monomial, Algebra.smul_def]
      change ((algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) a) * BC ^ n) *ᵥ v =
        (algebraMap ℝ ℂ a * z ^ n) • v
      have halg : (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) a) =
          ((algebraMap ℝ ℂ a) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [algebraMap_matrix_apply, hij]
      rw [halg, smul_mul_assoc, one_mul, smul_mulVec, hpow n, smul_smul]
  have hBC_zero : aeval BC f = 0 := by
    let φ : Matrix (Fin d) (Fin d) ℝ →ₐ[ℝ] Matrix (Fin d) (Fin d) ℂ :=
      { toRingHom := RingHom.mapMatrix (algebraMap ℝ ℂ)
        commutes' := fun a ↦ by
          ext i j
          by_cases hij : i = j <;> simp [algebraMap_matrix_apply, hij] }
    have hφ : aeval (φ B) f = φ (aeval B f) :=
      Polynomial.aeval_algHom_apply φ B f
    change aeval (φ B) f = 0
    rw [hφ, hBf, map_zero]
  have haev_f := haev f
  rw [hBC_zero, zero_mulVec] at haev_f
  by_contra hne
  exact hv_ne (smul_eq_zero.mp haev_f.symm |>.resolve_left hne)

private lemma charpoly_split_unique_of_real_part {f₁ f₂ g₁ g₂ : ℝ[X]}
    (hf₁ : f₁.Monic) (_hf₂ : f₂.Monic) (hg₁ : g₁.Monic) (_hg₂ : g₂.Monic)
    (heq : f₁ * f₂ = g₁ * g₂) {θ : ℝ}
    (hf₁_re : ∀ z : ℂ, aeval z f₁ = 0 → θ < z.re)
    (hf₂_re : ∀ z : ℂ, aeval z f₂ = 0 → z.re ≤ θ)
    (hg₁_re : ∀ z : ℂ, aeval z g₁ = 0 → θ < z.re)
    (hg₂_re : ∀ z : ℂ, aeval z g₂ = 0 → z.re ≤ θ) :
    f₁ = g₁ ∧ f₂ = g₂ := by
  have hcop12 : IsCoprime f₁ g₂ :=
    isCoprime_of_disjoint_complex_roots hf₁.ne_zero fun z h1 h2 ↦
      not_lt.mpr (hg₂_re z h2) (hf₁_re z h1)
  have hcop21 : IsCoprime g₁ f₂ :=
    isCoprime_of_disjoint_complex_roots hg₁.ne_zero fun z h1 h2 ↦
      not_lt.mpr (hf₂_re z h2) (hg₁_re z h1)
  have hd1 : f₁ ∣ g₁ := hcop12.dvd_of_dvd_mul_right ⟨f₂, heq.symm⟩
  have hd2 : g₁ ∣ f₁ := hcop21.dvd_of_dvd_mul_right ⟨g₂, heq⟩
  have hf1_eq : f₁ = g₁ := eq_of_monic_of_associated hf₁ hg₁ (associated_of_dvd_dvd hd1 hd2)
  refine ⟨hf1_eq, ?_⟩
  rw [hf1_eq] at heq
  exact mul_left_cancel₀ hg₁.ne_zero heq

private lemma natDegree_eq_filter_card_of_split {p f₁ f₂ : ℝ[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic)
    (hp : p = f₁ * f₂) {θ : ℝ} (hf₁_re : ∀ z : ℂ, aeval z f₁ = 0 → θ < z.re)
    (hf₂_re : ∀ z : ℂ, aeval z f₂ = 0 → z.re ≤ θ) :
    ((p.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re)).card = f₁.natDegree := by
  have hf1C : (f₁.map (algebraMap ℝ ℂ)).Monic := hf₁.map _
  have hf2C : (f₂.map (algebraMap ℝ ℂ)).Monic := hf₂.map _
  have hmap : p.map (algebraMap ℝ ℂ) = f₁.map (algebraMap ℝ ℂ) * f₂.map (algebraMap ℝ ℂ) := by
    rw [hp, Polynomial.map_mul]
  rw [hmap, Polynomial.roots_mul (mul_ne_zero hf1C.ne_zero hf2C.ne_zero), Multiset.filter_add]
  have h1 : (f₁.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re) =
      (f₁.map (algebraMap ℝ ℂ)).roots := by
    refine Multiset.filter_eq_self.mpr fun z hz ↦ ?_
    rw [Polynomial.mem_roots hf1C.ne_zero, IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def] at hz
    exact hf₁_re z hz
  have h2 : (f₂.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re) = 0 := by
    refine Multiset.filter_eq_nil.mpr fun z hz ↦ ?_
    rw [Polynomial.mem_roots hf2C.ne_zero, IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def] at hz
    exact not_lt.mpr (hf₂_re z hz)
  rw [h1, h2, add_zero]
  have hsplits : (f₁.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  rw [hsplits.natDegree_eq_card_roots.symm, Polynomial.natDegree_map_eq_of_injective
    (algebraMap ℝ ℂ).injective]

private lemma charpoly_eq_of_isCompl_invariant {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (f₁ f₂ : ℝ[X]) (hf₁ : f₁.Monic) (_hf₂ : f₂.Monic)
    (hchar : A.charpoly = f₁ * f₂)
    (hdisj : ∀ z : ℂ, aeval z f₁ = 0 → aeval z f₂ ≠ 0) :
    let W₁ : Submodule ℝ (m → ℝ) := LinearMap.ker (aeval A.mulVecLin f₁)
    let W₂ : Submodule ℝ (m → ℝ) := LinearMap.ker (aeval A.mulVecLin f₂)
    IsCompl W₁ W₂ ∧ Module.finrank ℝ W₁ = f₁.natDegree ∧
      (∀ x ∈ W₁, A *ᵥ x ∈ W₁) ∧ (∀ x ∈ W₂, A *ᵥ x ∈ W₂) := by
  classical
  let T : (m → ℝ) →ₗ[ℝ] (m → ℝ) := A.mulVecLin
  let W₁ : Submodule ℝ (m → ℝ) := LinearMap.ker (aeval T f₁)
  let W₂ : Submodule ℝ (m → ℝ) := LinearMap.ker (aeval T f₂)
  have hT_char : T.charpoly = A.charpoly := by
    have h1 := LinearMap.charpoly_toMatrix T (Pi.basisFun ℝ m)
    rw [show LinearMap.toMatrix (Pi.basisFun ℝ m) (Pi.basisFun ℝ m) T = A by
      ext i j; simp [T, Matrix.mulVec_single]] at h1
    exact h1.symm
  have hT_ann : aeval T A.charpoly = 0 := by
    rw [← hT_char]; exact LinearMap.aeval_self_charpoly T
  have hcop : IsCoprime f₁ f₂ := isCoprime_of_disjoint_complex_roots hf₁.ne_zero hdisj
  obtain ⟨u, v, huv⟩ := hcop
  have hcompl : IsCompl W₁ W₂ := by
    refine isCompl_iff.2 ⟨Submodule.disjoint_def.2 fun x hx₁ hx₂ ↦ ?_,
      codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
    · have h1 := congrArg (fun p : ℝ[X] ↦ aeval T p x) huv
      simp only [map_add, map_mul, map_one, LinearMap.add_apply] at h1
      change (aeval T u) ((aeval T f₁) x) + (aeval T v) ((aeval T f₂) x) = x at h1
      rw [LinearMap.mem_ker.mp hx₁, LinearMap.mem_ker.mp hx₂, map_zero, map_zero, add_zero] at h1
      exact h1.symm
    · have hx : x = aeval T (v * f₂) x + aeval T (u * f₁) x := by
        have h1 := congrArg (fun p : ℝ[X] ↦ aeval T p x) huv
        simp only [map_add, map_one, LinearMap.add_apply] at h1
        change aeval T (u * f₁) x + aeval T (v * f₂) x = x at h1
        rw [add_comm] at h1
        exact h1.symm
      rw [hx]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker]
        change (aeval T f₁ * aeval T (v * f₂)) x = 0
        rw [← map_mul, show f₁ * (v * f₂) = v * A.charpoly by rw [hchar]; ring,
          map_mul, hT_ann, mul_zero, LinearMap.zero_apply]
      · rw [LinearMap.mem_ker]
        change (aeval T f₂ * aeval T (u * f₁)) x = 0
        rw [← map_mul, show f₂ * (u * f₁) = u * A.charpoly by rw [hchar]; ring,
          map_mul, hT_ann, mul_zero, LinearMap.zero_apply]
  have hcomm_p : ∀ p : ℝ[X], aeval T p * T = T * aeval T p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
    | monomial k a =>
      simp only [aeval_monomial]
      have halg : algebraMap ℝ ((m → ℝ) →ₗ[ℝ] (m → ℝ)) a = a • (1 : (m → ℝ) →ₗ[ℝ] (m → ℝ)) := rfl
      rw [halg, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm]
      congr 1
      induction k with
      | zero => simp
      | succ k ihk => rw [pow_succ', mul_assoc, ihk]
  have hW₁_inv : ∀ x ∈ W₁, T x ∈ W₁ := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    calc (aeval T f₁) (T x) = (aeval T f₁ * T) x := rfl
      _ = (T * aeval T f₁) x := by rw [hcomm_p f₁]
      _ = T ((aeval T f₁) x) := rfl
      _ = 0 := by rw [hx, map_zero]
  have hW₂_inv : ∀ x ∈ W₂, T x ∈ W₂ := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    calc (aeval T f₂) (T x) = (aeval T f₂ * T) x := rfl
      _ = (T * aeval T f₂) x := by rw [hcomm_p f₂]
      _ = T ((aeval T f₂) x) := rfl
      _ = 0 := by rw [hx, map_zero]
  let b₁ := Module.finBasis ℝ W₁
  let b₂ := Module.finBasis ℝ W₂
  let e := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl
  let b := (b₁.prod b₂).map e
  let B₁ : Matrix (Fin (Module.finrank ℝ W₁)) (Fin (Module.finrank ℝ W₁)) ℝ :=
    LinearMap.toMatrix b₁ b₁ (T.restrict hW₁_inv)
  let B₂ : Matrix (Fin (Module.finrank ℝ W₂)) (Fin (Module.finrank ℝ W₂)) ℝ :=
    LinearMap.toMatrix b₂ b₂ (T.restrict hW₂_inv)
  have hmat : LinearMap.toMatrix b b T = Matrix.fromBlocks B₁ 0 0 B₂ := by
    ext i j; cases j with
    | inl j =>
      have hTj : T (b (Sum.inl j)) = e (T.restrict hW₁_inv (b₁ j), 0) := by
        simp [b, e, Submodule.coe_prodEquivOfIsCompl']
      have hesym : e.symm (T (b (Sum.inl j))) = (T.restrict hW₁_inv (b₁ j), 0) := by
        rw [hTj, LinearEquiv.symm_apply_apply]
      cases i with
      | inl i =>
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁]
        simpa [b, e, B₁, LinearMap.toMatrix_apply] using
          congrArg (fun p : W₁ × W₂ ↦ b₁.repr p.1 i) hesym
      | inr i =>
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁]
        simpa [b, e, LinearMap.toMatrix_apply] using
          congrArg (fun p : W₁ × W₂ ↦ b₂.repr p.2 i) hesym
    | inr j =>
      have hTj : T (b (Sum.inr j)) = e (0, T.restrict hW₂_inv (b₂ j)) := by
        simp [b, e, Submodule.coe_prodEquivOfIsCompl']
      have hesym : e.symm (T (b (Sum.inr j))) = (0, T.restrict hW₂_inv (b₂ j)) := by
        rw [hTj, LinearEquiv.symm_apply_apply]
      cases i with
      | inl i =>
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂]
        simpa [b, e, LinearMap.toMatrix_apply] using
          congrArg (fun p : W₁ × W₂ ↦ b₁.repr p.1 i) hesym
      | inr i =>
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂]
        simpa [b, e, B₂, LinearMap.toMatrix_apply] using
          congrArg (fun p : W₁ × W₂ ↦ b₂.repr p.2 i) hesym
  have hchar_mul : f₁ * f₂ = B₁.charpoly * B₂.charpoly := by
    rw [← hchar, ← hT_char, ← LinearMap.charpoly_toMatrix T b, hmat,
      Matrix.charpoly_fromBlocks_zero₂₁]
  have hB₁_ann : aeval B₁ f₁ = 0 := aeval_submatrix_restrict_eq_zero T hW₁_inv f₁ le_rfl
  have hB₂_ann : aeval B₂ f₂ = 0 := aeval_submatrix_restrict_eq_zero T hW₂_inv f₂ le_rfl
  have hB₁_cop : IsCoprime B₁.charpoly f₂ :=
    isCoprime_of_disjoint_complex_roots (Matrix.charpoly_monic B₁).ne_zero fun z hz ↦
      hdisj z (complex_root_aeval_eq_zero_of_ann hB₁_ann hz)
  have hf₁_cop : IsCoprime B₂.charpoly f₁ :=
    isCoprime_of_disjoint_complex_roots (Matrix.charpoly_monic B₂).ne_zero fun z hz hf1z ↦
      hdisj z hf1z (complex_root_aeval_eq_zero_of_ann hB₂_ann hz)
  have hdvd₁ : B₁.charpoly ∣ f₁ :=
    hB₁_cop.dvd_of_dvd_mul_right ⟨B₂.charpoly, by rw [hchar_mul]⟩
  have hdvd₂ : f₁ ∣ B₁.charpoly :=
    hf₁_cop.symm.dvd_of_dvd_mul_right ⟨f₂, hchar_mul.symm⟩
  have hB₁_eq : B₁.charpoly = f₁ :=
    eq_of_monic_of_associated (Matrix.charpoly_monic B₁) hf₁ (associated_of_dvd_dvd hdvd₁ hdvd₂)
  refine ⟨hcompl, ?_, hW₁_inv, hW₂_inv⟩
  change Module.finrank ℝ W₁ = f₁.natDegree
  rw [← hB₁_eq, charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- **Block-triangular characteristic polynomial factorization** for any equilibrium
$U \in \mathbb{S}(A, r)$ and any orthonormal complement $U_\perp \in \mathrm{St}(n - r, n)$:
$A.\mathrm{charpoly} = (U^\top A U).\mathrm{charpoly} \cdot
(U_\perp^\top A U_\perp).\mathrm{charpoly}$. -/
theorem charpoly_eq_mul_compl_of_mem_ojaEquilibriumSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {U : Matrix n r ℝ}
    (hU : U ∈ ojaEquilibriumSet A)
    {s : Type*} [Fintype s] [DecidableEq s] {Up : Matrix n s ℝ}
    (hUp : Up.IsOrthonormalCols) (horth : Uᵀ * Up = 0) (hsum : U * Uᵀ + Up * Upᵀ = 1) :
    A.charpoly = (Uᵀ * A * U).charpoly * (Upᵀ * A * Up).charpoly := by
  let Q : Matrix n (r ⊕ s) ℝ := Matrix.fromCols U Up
  have hQt_eq : Qᵀ = Matrix.fromRows Uᵀ Upᵀ := Matrix.transpose_fromCols U Up
  have hAU : Upᵀ * (A * U) = 0 := by
    rw [mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet hU, ← Matrix.mul_assoc Upᵀ U,
      show Upᵀ * U = 0 from by
        simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using
          congrArg Matrix.transpose horth, Matrix.zero_mul]
  have hQ_block : Qᵀ * A * Q =
      Matrix.fromBlocks (Uᵀ * A * U) (Uᵀ * A * Up) 0 (Upᵀ * A * Up) := by
    rw [hQt_eq, Matrix.mul_assoc, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols]
    simp only [← Matrix.mul_assoc, hAU]
  have hQQt : Q * Qᵀ = 1 := by
    rw [hQt_eq, Matrix.fromCols_mul_fromRows, hsum]
  have hcard : Fintype.card (r ⊕ s) = Fintype.card n := by
    have hU_orth : U.IsOrthonormalCols := (Matrix.mem_stiefelMatrixSet_iff.mp hU.1)
    have h1 : (Qᵀ * Q).trace = (Fintype.card (r ⊕ s) : ℝ) := by
      have hQtQ : Qᵀ * Q = 1 := by
        rw [hQt_eq, Matrix.fromRows_mul_fromCols,
          (Matrix.isOrthonormalCols_iff).mp hU_orth, horth,
          show Upᵀ * U = 0 from by
            simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using
              congrArg Matrix.transpose horth,
          (Matrix.isOrthonormalCols_iff).mp hUp]
        exact Matrix.fromBlocks_one
      rw [hQtQ, Matrix.trace_one, Fintype.card_sum]
    have h2 : (Q * Qᵀ).trace = (Fintype.card n : ℝ) := by
      rw [hQQt, Matrix.trace_one]
    have htr := Matrix.trace_mul_comm Qᵀ Q
    rw [h1, h2] at htr
    exact Nat.cast_injective htr
  have hQ_sim : (Qᵀ * A * Q).charpoly = A.charpoly := by
    have hcomm := Matrix.charpoly_mul_comm' Qᵀ (A * Q)
    rw [hcard] at hcomm
    have hmul : X ^ Fintype.card n * (Qᵀ * A * Q).charpoly =
        X ^ Fintype.card n * A.charpoly := by
      rw [Matrix.mul_assoc Qᵀ A Q, hcomm, Matrix.mul_assoc A Q Qᵀ, hQQt, Matrix.mul_one]
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hmul
  rw [← hQ_sim, hQ_block, Matrix.charpoly_fromBlocks_zero₂₁]

/-- **Characterization of $\mathcal{U}(A, r)$ via orthonormal complement** (independent of
$U_\perp$): $U \in \mathcal{U}(A, r)$ iff $U \in \mathbb{S}(A, r)$ and there exists $\theta$
witnessing the rank-$r$ spectral gap with $(U^\top A U)$ having real parts $> \theta$ and
$(U_\perp^\top A U_\perp)$ having real parts $\le \theta$. -/
theorem mem_ojaPrincipalSet_iff_compl_charpoly {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {U : Matrix n r ℝ}
    {s : Type*} [Fintype s] [DecidableEq s] {Up : Matrix n s ℝ}
    (hUp : Up.IsOrthonormalCols) (horth : Uᵀ * Up = 0) (hsum : U * Uᵀ + Up * Upᵀ = 1) :
    U ∈ ojaPrincipalSet A ↔
      U ∈ ojaEquilibriumSet A ∧
      ∃ θ : ℝ,
        ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re)).card =
          Fintype.card r ∧
        (∀ z : ℂ, aeval z (Uᵀ * A * U).charpoly = 0 → θ < z.re) ∧
        (∀ z : ℂ, aeval z (Upᵀ * A * Up).charpoly = 0 → z.re ≤ θ) := by
  refine ⟨fun ⟨hU, θ, hcard, hdom, q, hmul, htail⟩ ↦ ?_,
    fun ⟨hU, θ, hcard, hdom, htail⟩ ↦ ?_⟩
  · have hcp := charpoly_eq_mul_compl_of_mem_ojaEquilibriumSet hU hUp horth hsum
    have hq_eq : (Upᵀ * A * Up).charpoly = q :=
      mul_left_cancel₀ (Matrix.charpoly_monic _).ne_zero (hcp.symm.trans hmul)
    exact ⟨hU, θ, hcard, hdom, fun z hz ↦ htail z (hq_eq ▸ hz)⟩
  · exact ⟨hU, θ, hcard, hdom, (Upᵀ * A * Up).charpoly,
      charpoly_eq_mul_compl_of_mem_ojaEquilibriumSet hU hUp horth hsum, htail⟩

/-- **Existence of principal Stiefel equilibria under `ojaSpectralGap`** and range characterization:
whenever `ojaSpectralGap A (Fintype.card r)` holds, `ojaPrincipalSet A` is nonempty, and every
`U ∈ ojaPrincipalSet A` spans the unique dominant generalized invariant subspace
`ker (aeval A.mulVecLin f₁)` where `A.charpoly = f₁ * f₂` is the real-part spectral split. -/
theorem ojaPrincipalSet_nonempty_of_spectralGap {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) :
    (ojaPrincipalSet (r := r) A).Nonempty := by
  classical
  obtain ⟨θ, hθ⟩ := hgap
  obtain ⟨f₁, f₂, hf₁, hf₂, hchar, hf₁_re, hf₂_re⟩ :=
    real_monic_split_re (Fintype.card n) A.charpoly (Matrix.charpoly_natDegree_eq_dim A)
      (Matrix.charpoly_monic A) θ
  have hf₁_deg : f₁.natDegree = Fintype.card r := by
    have hc := natDegree_eq_filter_card_of_split hf₁ hf₂ hchar hf₁_re hf₂_re
    omega
  have hdisj : ∀ z : ℂ, aeval z f₁ = 0 → aeval z f₂ ≠ 0 := fun z h1 h2 ↦
    (not_lt.mpr (hf₂_re z h2)) (hf₁_re z h1)
  obtain ⟨_, hdim, hW₁_inv, _⟩ :=
    charpoly_eq_of_isCompl_invariant A f₁ f₂ hf₁ hf₂ hchar hdisj
  let W₁ : Submodule ℝ (n → ℝ) := LinearMap.ker (aeval A.mulVecLin f₁)
  let W₁E : Submodule ℝ (EuclideanSpace ℝ n) :=
    W₁.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap
  have hdimE : Module.finrank ℝ W₁E = Fintype.card r := by
    rw [LinearEquiv.finrank_map_eq, hdim, hf₁_deg]
  let b : OrthonormalBasis r ℝ W₁E :=
    (stdOrthonormalBasis ℝ W₁E).reindex ((finCongr hdimE).trans (Fintype.equivFin r).symm)
  let U : Matrix n r ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ n).ofLp i
  have hU_orth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext j k
    have hinner : (Uᵀ * U) j k = inner ℝ (b j) (b k) := by
      have h1 : inner ℝ (b j) (b k) =
          inner ℝ (b j : EuclideanSpace ℝ n) (b k : EuclideanSpace ℝ n) := rfl
      rw [h1, PiLp.inner_apply]
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
  have hU_st : U ∈ Matrix.stiefelMatrixSet n r := Matrix.mem_stiefelMatrixSet_iff.mpr hU_orth
  have hU_col_mem : ∀ j : r, U.col j ∈ W₁ := fun j ↦ by
    obtain ⟨v, hv, hv_eq⟩ := (b j).2
    have hcol : U.col j = v := by
      ext i
      have hi := congrArg (fun x : EuclideanSpace ℝ n ↦ x.ofLp i) hv_eq
      simpa [U] using hi.symm
    rwa [hcol]
  have hU_inv : ∀ j : r, A *ᵥ U.col j ∈ LinearMap.range U.mulVecLin := by
    intro j
    have hmem : A *ᵥ U.col j ∈ W₁ := hW₁_inv _ (hU_col_mem j)
    have hsub : LinearMap.range U.mulVecLin = W₁ := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨y, rfl⟩
        have hy : U.mulVecLin y = ∑ k : r, y k • U.col k := by
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hy]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hU_col_mem k)
      · have hrank : Module.finrank ℝ (LinearMap.range U.mulVecLin) = Fintype.card r := by
          have hinj : Function.Injective U.mulVecLin := by
            intro x y hxy
            have h0 : U *ᵥ (x - y) = 0 := by
              have hxy' : U.mulVecLin x - U.mulVecLin y = 0 := sub_eq_zero.mpr hxy
              rw [← map_sub] at hxy'
              exact hxy'
            have h0' : Uᵀ *ᵥ (U *ᵥ (x - y)) = 0 := by rw [h0, mulVec_zero]
            rw [mulVec_mulVec, (Matrix.isOrthonormalCols_iff).mp hU_orth, one_mulVec] at h0'
            exact sub_eq_zero.mp h0'
          rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
        rw [hrank, hdim, hf₁_deg]
    rwa [hsub]
  have hU_eq_mul : ∃ B : Matrix r r ℝ, A * U = U * B := by
    choose c hc using hU_inv
    refine ⟨Matrix.of fun k j ↦ c j k, Matrix.ext fun i j ↦ ?_⟩
    have hij := congr_fun (hc j) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
      Matrix.mul_apply, Matrix.of_apply] at hij ⊢
    exact hij.symm
  obtain ⟨B, hAB⟩ := hU_eq_mul
  have hU_eq : U ∈ ojaEquilibriumSet A := mem_ojaEquilibriumSet_of_mul_eq_mul hU_st hAB
  obtain ⟨Up, hUp, horth, hsum⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype hU_orth
  have hcp := charpoly_eq_mul_compl_of_mem_ojaEquilibriumSet hU_eq hUp horth hsum
  have hB_ann : aeval (Uᵀ * A * U) f₁ = 0 := by
    have hker : ∀ j : r, aeval A.mulVecLin f₁ (U.col j) = 0 := fun j ↦
      LinearMap.mem_ker.mp (hU_col_mem j)
    have hmat : aeval A f₁ * U = 0 := by
      have hlin : ∀ p : ℝ[X], ∀ v : n → ℝ, aeval A.mulVecLin p v = aeval A p *ᵥ v := fun p v ↦ by
        induction p using Polynomial.induction_on' with
        | add a b ha hb => simp [ha, hb, add_mulVec]
        | monomial k a =>
          simp only [aeval_monomial]
          have halgL : algebraMap ℝ ((n → ℝ) →ₗ[ℝ] (n → ℝ)) a =
              a • (1 : (n → ℝ) →ₗ[ℝ] (n → ℝ)) := rfl
          have halgM : algebraMap ℝ (Matrix n n ℝ) a = a • (1 : Matrix n n ℝ) := by
            ext i j; by_cases hij : i = j <;> simp [algebraMap_matrix_apply, hij]
          change ((algebraMap ℝ ((n → ℝ) →ₗ[ℝ] (n → ℝ)) a) * A.mulVecLin ^ k) v =
            ((algebraMap ℝ (Matrix n n ℝ) a) * A ^ k) *ᵥ v
          rw [halgL, halgM, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
            LinearMap.smul_apply, smul_mulVec]
          congr 1
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ', pow_succ']
            change A.mulVecLin ((A.mulVecLin ^ k) v) = (A * A ^ k) *ᵥ v
            rw [ihk, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      ext i j
      have hi := congr_fun (by simpa [hlin f₁ (U.col j)] using hker j) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
    have hcommU : ∀ p : ℝ[X], U * aeval (Uᵀ * A * U) p = aeval A p * U := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp [Matrix.mul_add, Matrix.add_mul, ha, hb]
      | monomial k a =>
        simp only [aeval_monomial]
        have halg1 : algebraMap ℝ (Matrix r r ℝ) a = a • (1 : Matrix r r ℝ) := by
          ext i j; by_cases hij : i = j <;> simp [algebraMap_matrix_apply, hij]
        have halg2 : algebraMap ℝ (Matrix n n ℝ) a = a • (1 : Matrix n n ℝ) := by
          ext i j; by_cases hij : i = j <;> simp [algebraMap_matrix_apply, hij]
        rw [halg1, halg2, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        induction k with
        | zero => simp
        | succ k ihk =>
          calc U * (Uᵀ * A * U) ^ (k + 1)
              = U * ((Uᵀ * A * U) ^ k * (Uᵀ * A * U)) := by rw [pow_succ]
            _ = (U * (Uᵀ * A * U) ^ k) * (Uᵀ * A * U) := by rw [← Matrix.mul_assoc]
            _ = (A ^ k * U) * (Uᵀ * A * U) := by rw [ihk]
            _ = A ^ k * (U * (Uᵀ * A * U)) := by rw [Matrix.mul_assoc]
            _ = A ^ k * (A * U) := by rw [mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet hU_eq]
            _ = A ^ (k + 1) * U := by rw [pow_succ, Matrix.mul_assoc]
    have h0 : U * aeval (Uᵀ * A * U) f₁ = 0 := by rw [hcommU f₁, hmat]
    have h1 := congrArg (Uᵀ * ·) h0
    rwa [← Matrix.mul_assoc, (Matrix.isOrthonormalCols_iff).mp hU_orth, Matrix.one_mul,
      Matrix.mul_zero] at h1
  let eR : r ≃ Fin (Fintype.card r) := Fintype.equivFin r
  let B' : Matrix (Fin (Fintype.card r)) (Fin (Fintype.card r)) ℝ :=
    Matrix.reindex eR eR (Uᵀ * A * U)
  have hB'_char : B'.charpoly = (Uᵀ * A * U).charpoly := Matrix.charpoly_reindex _ _
  have hB'_ann : aeval B' f₁ = 0 := by
    let φ : Matrix r r ℝ →ₐ[ℝ] Matrix (Fin (Fintype.card r)) (Fin (Fintype.card r)) ℝ :=
      { toFun := Matrix.reindex eR eR
        map_one' := by simp
        map_mul' := fun M N ↦ by simp
        map_zero' := by simp
        map_add' := fun M N ↦ by ext i j; rfl
        commutes' := fun c ↦ by
          ext i j; by_cases hij : i = j <;> simp [algebraMap_matrix_apply, hij] }
    have hφ : aeval (φ (Uᵀ * A * U)) f₁ = φ (aeval (Uᵀ * A * U) f₁) :=
      Polynomial.aeval_algHom_apply φ (Uᵀ * A * U) f₁
    change aeval (φ (Uᵀ * A * U)) f₁ = 0
    rw [hφ, hB_ann, map_zero]
  have hB'_roots : ∀ z : ℂ, aeval z (Uᵀ * A * U).charpoly = 0 → θ < z.re := fun z hz ↦
    hf₁_re z (complex_root_aeval_eq_zero_of_ann hB'_ann (hB'_char ▸ hz))
  have hdvd : (Uᵀ * A * U).charpoly ∣ f₁ := by
    have hcop_f2 : IsCoprime (Uᵀ * A * U).charpoly f₂ :=
      isCoprime_of_disjoint_complex_roots (Matrix.charpoly_monic _).ne_zero fun z hz h2 ↦
        (not_lt.mpr (hf₂_re z h2)) (hB'_roots z hz)
    exact hcop_f2.dvd_of_dvd_mul_right ⟨(Upᵀ * A * Up).charpoly, by rw [← hcp, hchar]⟩
  have hchar_eq : (Uᵀ * A * U).charpoly = f₁ := by
    obtain ⟨c, hc⟩ := hdvd
    have hc_monic : c.Monic := (Matrix.charpoly_monic _).of_mul_monic_left (hc ▸ hf₁)
    have hc_deg : c.natDegree = 0 := by
      have h1 := congrArg natDegree hc
      rw [hf₁_deg, (Matrix.charpoly_monic _).natDegree_mul' hc_monic.ne_zero,
        Matrix.charpoly_natDegree_eq_dim] at h1
      omega
    rw [hc_monic.natDegree_eq_zero.mp hc_deg, mul_one] at hc
    exact hc.symm
  have htail_eq : (Upᵀ * A * Up).charpoly = f₂ := by
    have h := hcp.symm.trans hchar
    rw [hchar_eq] at h
    exact mul_left_cancel₀ hf₁.ne_zero h
  exact ⟨U, (mem_ojaPrincipalSet_iff_compl_charpoly hUp horth hsum).mpr
    ⟨hU_eq, θ, hθ, hB'_roots, fun z hz ↦ hf₂_re z (htail_eq ▸ hz)⟩⟩

end SpectralSplittingAndProposition3

end Papers.arxiv_2407_05675
