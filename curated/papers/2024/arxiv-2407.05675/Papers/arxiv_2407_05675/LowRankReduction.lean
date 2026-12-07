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

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2407_05675.LowRankFilter
public import Papers.arxiv_2407_05675.OjaEigenvalues

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Reduced-Order Exponential, Eigenvalue, and Observability Analysis

This module formalizes Lemmas 1–3 from Section 3.2 of Daiki Tsuzuki and Kentaro Ohki,
*Low-rank approximated Kalman filter using Oja's principal component flow for discrete-time linear
systems* (`arXiv:2407.05675v1`), proved under standard Lean axioms.

## Main declarations

- **Reduced exponential and eigenvector preservation (Lemmas 1 and 2)**:
  `discretizedStateMat_mul_eq_of_mem_ojaEquilibriumSet`,
  `reducedStateMat_eq_exp_of_mem_ojaEquilibriumSet`,
  `compl_transpose_mul_discretizedStateMat_of_mem_ojaEquilibriumSet`,
  `compl_reducedStateMat_eq_exp_of_mem_ojaEquilibriumSet`, and
  `reducedStateMat_map_mulVec_eq_exp_smul`.
- **Observability under discretization and Oja reduction (Lemma 3 & erratum repair)**:
  `exists_errata_lem_LKF_observable_counterexample` (a $3 \times 3$ resonant-sampling counterexample
  with $h = 2\pi$ refuting the paper's unguarded implication $(C, A)$ observable $\implies (C, A_d)$
  and $(C_{\bar{U}}, A_{\bar{U}})$ observable), `isObservable_reduced_of_isObservable_discretized`,
  `isObservable_discretized_and_reduced_of_nonresonant`, and
  `exists_pos_forall_isObservable_discretized_and_reduced`.

## Source correspondence

Corresponds to `SICE24.tex`, Section 3.2 (lines 270–343):
- Lemma 1 (`lem:AU_eUTAU`, lines 283–293): `reducedStateMat_eq_exp_of_mem_ojaEquilibriumSet`,
  `discretizedStateMat_mul_eq_of_mem_ojaEquilibriumSet`,
  `compl_transpose_mul_discretizedStateMat_of_mem_ojaEquilibriumSet`,
  `compl_reducedStateMat_eq_exp_of_mem_ojaEquilibriumSet`.
- Lemma 2 (`lem:AU_eigenvalue`, lines 298–316): `reducedStateMat_map_mulVec_eq_exp_smul`.
- Lemma 3 (`lem:LKF_observable`, lines 320–343): `exists_errata_lem_LKF_observable_counterexample`,
  `isObservable_reduced_of_isObservable_discretized`,
  `isObservable_discretized_and_reduced_of_nonresonant`,
  `exists_pos_forall_isObservable_discretized_and_reduced`.

## Formalization Notes

In `SICE24.tex`, Lemma 3 (`lem:LKF_observable`, lines 320–322)
asserts unconditionally that observability of $(C, A)$ implies observability of $(C, A_d)$ and
$(C_{\bar{U}}, A_{\bar{U}})$ for $A_d = e^{A h}$. Without a non-resonance condition on the
sampling interval $h$ (excluding $e^{\lambda_1 h} = e^{\lambda_2 h}$ for distinct eigenvalues
$\lambda_1 \ne \lambda_2$ of $A$), sampling resonance can destroy observability of both $(C, A_d)$
and $(C_{\bar{U}}, A_{\bar{U}})$ even when $(C, A)$ is observable and
$\bar{U} \in \mathcal{U}(A, r)$.
See `exists_errata_lem_LKF_observable_counterexample`,
`isObservable_discretized_and_reduced_of_nonresonant`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_05675

open Filter Matrix Polynomial Set Topology

/-! ### 1. Reduced Exponential and Eigenvector Preservation (Lemmas 1 and 2) -/

section ReducedExponential

private lemma summable_expSeries_matrix {a : Type*} [Fintype a] [DecidableEq a]
    (M : Matrix a a ℝ) :
    Summable fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • M ^ k := by
  open scoped Matrix.Norms.L2Operator in
  exact NormedSpace.expSeries_summable' (𝕂 := ℝ) M

private lemma summable_expSeries_matrixℂ {a : Type*} [Fintype a] [DecidableEq a]
    (M : Matrix a a ℂ) :
    Summable fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹) • M ^ k := by
  open scoped Matrix.Norms.L2Operator in
  exact NormedSpace.expSeries_summable' (𝕂 := ℂ) M

private lemma tsum_pi_apply {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    {f : ℕ → ι → α} (hf : Summable f) (i : ι) :
    (∑' k, f k) i = ∑' k, f k i :=
  (Pi.hasSum.mp hf.hasSum i).tsum_eq.symm

private lemma tsum_matrix_apply {a b α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    {f : ℕ → Matrix a b α} (hf : Summable f) (i : a) (j : b) :
    (∑' k, f k) i j = ∑' k, f k i j :=
  (Pi.hasSum.mp (Pi.hasSum.mp hf.hasSum i) j).tsum_eq.symm

private lemma matrix_tsum_mul {a b c : Type*} [Fintype b]
    {f : ℕ → Matrix a b ℝ} (hf : Summable f) (U : Matrix b c ℝ) :
    (∑' k : ℕ, f k) * U = ∑' k : ℕ, f k * U := by
  ext i j
  have hrow : ∀ l : b, Summable fun k : ℕ ↦ f k i l := fun l ↦
    (Pi.summable.mp (Pi.summable.mp hf i)) l
  have hmat : Summable fun k : ℕ ↦ f k * U :=
    Pi.summable.mpr fun i' ↦ Pi.summable.mpr fun j' ↦
      summable_sum fun l _ ↦ (Pi.summable.mp (Pi.summable.mp hf i') l).mul_right (U l j')
  calc ((∑' k : ℕ, f k) * U) i j
      = ∑ l : b, (∑' k : ℕ, f k i l) * U l j := by simp [Matrix.mul_apply, tsum_matrix_apply hf]
    _ = ∑ l : b, ∑' k : ℕ, f k i l * U l j :=
        Finset.sum_congr rfl fun l _ ↦ ((hrow l).tsum_mul_right (U l j)).symm
    _ = ∑' k : ℕ, ∑ l : b, f k i l * U l j :=
        (Summable.tsum_finsetSum fun l _ ↦ (hrow l).mul_right (U l j)).symm
    _ = (∑' k : ℕ, f k * U) i j := by simp [Matrix.mul_apply, tsum_matrix_apply hmat]

private lemma matrix_mul_tsum {a b c : Type*} [Fintype b]
    (U : Matrix a b ℝ) {f : ℕ → Matrix b c ℝ} (hf : Summable f) :
    U * (∑' k : ℕ, f k) = ∑' k : ℕ, U * f k := by
  ext i j
  have hcol : ∀ l : b, Summable fun k : ℕ ↦ f k l j := fun l ↦
    (Pi.summable.mp (Pi.summable.mp hf l)) j
  have hmat : Summable fun k : ℕ ↦ U * f k :=
    Pi.summable.mpr fun i' ↦ Pi.summable.mpr fun j' ↦
      summable_sum fun l _ ↦ (Pi.summable.mp (Pi.summable.mp hf l) j').mul_left (U i' l)
  calc (U * ∑' k : ℕ, f k) i j
      = ∑ l : b, U i l * ∑' k : ℕ, f k l j := by simp [Matrix.mul_apply, tsum_matrix_apply hf]
    _ = ∑ l : b, ∑' k : ℕ, U i l * f k l j :=
        Finset.sum_congr rfl fun l _ ↦ ((hcol l).tsum_mul_left (U i l)).symm
    _ = ∑' k : ℕ, ∑ l : b, U i l * f k l j :=
        (Summable.tsum_finsetSum fun l _ ↦ (hcol l).mul_left (U i l)).symm
    _ = (∑' k : ℕ, U * f k) i j := by simp [Matrix.mul_apply, tsum_matrix_apply hmat]

/-- Along any equilibrium $\bar{U} \in \mathbb{S}(A, r)$, the discretized state matrix
$A_d = e^{hA}$ intertwines $\bar{U}$ with $\exp(h \bar{U}^\top A \bar{U})$:
$A_d \bar{U} = \bar{U} \exp(h \bar{U}^\top A \bar{U})$. -/
theorem discretizedStateMat_mul_eq_of_mem_ojaEquilibriumSet {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {Ubar : Matrix n r ℝ} (hUbar : Ubar ∈ ojaEquilibriumSet A) (h : ℝ) :
    discretizedStateMat A h * Ubar = Ubar * NormedSpace.exp (h • (Ubarᵀ * A * Ubar)) := by
  let B : Matrix r r ℝ := Ubarᵀ * A * Ubar
  have hpow : ∀ k : ℕ, ((h • A) ^ k) * Ubar = Ubar * ((h • B) ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ((h • A) ^ (k + 1)) * Ubar
          = ((h • A) ^ k) * ((h • A) * Ubar) := by rw [pow_succ, Matrix.mul_assoc]
        _ = ((h • A) ^ k) * (Ubar * (h • B)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul,
            mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet hUbar,
            ← Matrix.mul_smul, ← Matrix.mul_smul]
        _ = (((h • A) ^ k) * Ubar) * (h • B) := by rw [Matrix.mul_assoc]
        _ = Ubar * ((h • B) ^ k * (h • B)) := by rw [ih, Matrix.mul_assoc]
        _ = Ubar * ((h • B) ^ (k + 1)) := by rw [← pow_succ]
  rw [discretizedStateMat_def, NormedSpace.exp_eq_tsum (𝕂 := ℝ),
    NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [matrix_tsum_mul (summable_expSeries_matrix (h • A)) Ubar,
    matrix_mul_tsum Ubar (summable_expSeries_matrix (h • B))]
  refine tsum_congr fun k ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, hpow k]

/-- **Lemma 1 (`lem:AU_eUTAU`)**: for every equilibrium $\bar{U} \in \mathbb{S}(A, r)$,
$A_{\bar{U}} = \bar{U}^\top A_d \bar{U} = \exp(h \bar{U}^\top A \bar{U})$. -/
theorem reducedStateMat_eq_exp_of_mem_ojaEquilibriumSet {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {Ubar : Matrix n r ℝ} (hUbar : Ubar ∈ ojaEquilibriumSet A) (h : ℝ) :
    reducedStateMat (discretizedStateMat A h) Ubar =
      NormedSpace.exp (h • (Ubarᵀ * A * Ubar)) := by
  rw [reducedStateMat_def, Matrix.mul_assoc,
    discretizedStateMat_mul_eq_of_mem_ojaEquilibriumSet hUbar h, ← Matrix.mul_assoc Ubarᵀ Ubar,
    (Matrix.isOrthonormalCols_iff).mp (Matrix.mem_stiefelMatrixSet_iff.mp hUbar.1),
    Matrix.one_mul]

/-- Complementary left-intertwining identity $U_\perp^\top A_d = \exp(h U_\perp^\top A U_\perp)
U_\perp^\top$ for any orthogonal complement $U_\perp$ of $\bar{U} \in \mathbb{S}(A, r)$. -/
theorem compl_transpose_mul_discretizedStateMat_of_mem_ojaEquilibriumSet {n r s : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    {A : Matrix n n ℝ} {Ubar : Matrix n r ℝ} {Up : Matrix n s ℝ}
    (hUbar : Ubar ∈ ojaEquilibriumSet A) (horth : Ubarᵀ * Up = 0)
    (hsum : Ubar * Ubarᵀ + Up * Upᵀ = 1) (h : ℝ) :
    Upᵀ * discretizedStateMat A h = NormedSpace.exp (h • (Upᵀ * A * Up)) * Upᵀ := by
  let B₂ : Matrix s s ℝ := Upᵀ * A * Up
  have hUpUbar : Upᵀ * Ubar = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose horth
  have hUpA : Upᵀ * A = B₂ * Upᵀ := by
    have h0 : Upᵀ * A * Ubar = 0 := by
      rw [Matrix.mul_assoc, mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet hUbar,
        ← Matrix.mul_assoc Upᵀ Ubar, hUpUbar, Matrix.zero_mul]
    have h1 : Upᵀ * A * (Ubar * Ubarᵀ + Up * Upᵀ) = B₂ * Upᵀ := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc (Upᵀ * A) Ubar, h0, Matrix.zero_mul, zero_add,
        ← Matrix.mul_assoc (Upᵀ * A) Up]
    rwa [hsum, Matrix.mul_one] at h1
  have hpow : ∀ k : ℕ, Upᵀ * ((h • A) ^ k) = ((h • B₂) ^ k) * Upᵀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc Upᵀ * ((h • A) ^ (k + 1))
          = (Upᵀ * (h • A)) * ((h • A) ^ k) := by rw [pow_succ', ← Matrix.mul_assoc]
        _ = (h • (B₂ * Upᵀ)) * ((h • A) ^ k) := by rw [Matrix.mul_smul, hUpA, Matrix.smul_mul]
        _ = ((h • B₂) * Upᵀ) * ((h • A) ^ k) := by
          rw [Matrix.smul_mul h B₂ Upᵀ]
        _ = (h • B₂) * (Upᵀ * ((h • A) ^ k)) := by rw [Matrix.mul_assoc]
        _ = (h • B₂) * (((h • B₂) ^ k) * Upᵀ) := by rw [ih]
        _ = ((h • B₂) ^ (k + 1)) * Upᵀ := by rw [← Matrix.mul_assoc, ← pow_succ']
  rw [discretizedStateMat_def, NormedSpace.exp_eq_tsum (𝕂 := ℝ),
    NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [matrix_mul_tsum Upᵀ (summable_expSeries_matrix (h • A)),
    matrix_tsum_mul (summable_expSeries_matrix (h • B₂)) Upᵀ]
  refine tsum_congr fun k ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hpow k]

/-- Complementary block exponential identity $U_\perp^\top A_d U_\perp =
\exp(h U_\perp^\top A U_\perp)$ for any orthonormal complement $U_\perp$ of
$\bar{U} \in \mathbb{S}(A, r)$. -/
theorem compl_reducedStateMat_eq_exp_of_mem_ojaEquilibriumSet {n r s : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    {A : Matrix n n ℝ} {Ubar : Matrix n r ℝ} {Up : Matrix n s ℝ}
    (hUbar : Ubar ∈ ojaEquilibriumSet A) (hUp : Up.IsOrthonormalCols)
    (horth : Ubarᵀ * Up = 0) (hsum : Ubar * Ubarᵀ + Up * Upᵀ = 1) (h : ℝ) :
    Upᵀ * discretizedStateMat A h * Up = NormedSpace.exp (h • (Upᵀ * A * Up)) := by
  rw [compl_transpose_mul_discretizedStateMat_of_mem_ojaEquilibriumSet hUbar horth hsum h,
    Matrix.mul_assoc, (Matrix.isOrthonormalCols_iff).mp hUp, Matrix.mul_one]

private lemma matrix_tsum_mulVec {r : Type*} [Fintype r]
    {f : ℕ → Matrix r r ℂ} (hf : Summable f) (ψ : r → ℂ) :
    (∑' k : ℕ, f k) *ᵥ ψ = ∑' k : ℕ, f k *ᵥ ψ := by
  ext i
  have hrow : ∀ l : r, Summable fun k : ℕ ↦ f k i l := fun l ↦
    (Pi.summable.mp (Pi.summable.mp hf i)) l
  have hvec : Summable fun k : ℕ ↦ f k *ᵥ ψ :=
    Pi.summable.mpr fun i' ↦
      summable_sum fun l _ ↦ (Pi.summable.mp (Pi.summable.mp hf i') l).mul_right (ψ l)
  calc ((∑' k : ℕ, f k) *ᵥ ψ) i
      = ∑ l : r, (∑' k : ℕ, f k i l) * ψ l := by
        simp [Matrix.mulVec, dotProduct, tsum_matrix_apply hf]
    _ = ∑ l : r, ∑' k : ℕ, f k i l * ψ l :=
        Finset.sum_congr rfl fun l _ ↦ ((hrow l).tsum_mul_right (ψ l)).symm
    _ = ∑' k : ℕ, ∑ l : r, f k i l * ψ l :=
        (Summable.tsum_finsetSum fun l _ ↦ (hrow l).mul_right (ψ l)).symm
    _ = (∑' k : ℕ, f k *ᵥ ψ) i := by
        simp [Matrix.mulVec, dotProduct, tsum_pi_apply hvec]

private lemma tsum_smul_vec {r : Type*}
    {f : ℕ → ℂ} (hf : Summable f) (ψ : r → ℂ) :
    (∑' k : ℕ, f k) • ψ = ∑' k : ℕ, f k • ψ := by
  ext i
  rw [tsum_pi_apply (hf.smul_const ψ)]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact (hf.tsum_mul_right (ψ i)).symm

private lemma exp_smul_map_mulVec_eq_exp_smul {r : Type*} [Fintype r] [DecidableEq r]
    {B : Matrix r r ℝ} {h : ℝ} {lam : ℂ} {ψ : r → ℂ}
    (heig : B.map (algebraMap ℝ ℂ) *ᵥ ψ = lam • ψ) :
    (NormedSpace.exp (h • B)).map (algebraMap ℝ ℂ) *ᵥ ψ = Complex.exp (lam * (h : ℂ)) • ψ := by
  let Bℂ : Matrix r r ℂ := B.map (algebraMap ℝ ℂ)
  have hpow : ∀ k : ℕ, (((h : ℂ) • Bℂ) ^ k) *ᵥ ψ = (((h : ℂ) * lam) ^ k) • ψ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (((h : ℂ) • Bℂ) ^ (k + 1)) *ᵥ ψ
          = ((h : ℂ) • Bℂ) *ᵥ ((((h : ℂ) • Bℂ) ^ k) *ᵥ ψ) := by
            rw [pow_succ', ← Matrix.mulVec_mulVec]
        _ = ((h : ℂ) • Bℂ) *ᵥ ((((h : ℂ) * lam) ^ k) • ψ) := by rw [ih]
        _ = (((h : ℂ) * lam) ^ k) • ((h : ℂ) • (Bℂ *ᵥ ψ)) := by
          rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
        _ = (((h : ℂ) * lam) ^ k) • (((h : ℂ) * lam) • ψ) := by
          rw [heig, smul_smul, smul_smul, mul_assoc, mul_smul]
        _ = (((h : ℂ) * lam) ^ (k + 1)) • ψ := by
          rw [smul_smul, ← pow_succ]
  have hexp_map : (NormedSpace.exp (h • B)).map (algebraMap ℝ ℂ) =
      NormedSpace.exp ((h : ℂ) • Bℂ) := by
    change (NormedSpace.exp (h • B)).map (algebraMap ℝ ℂ) =
      NormedSpace.exp ((h : ℂ) • B.map (algebraMap ℝ ℂ))
    rw [Matrix.exp_map_ofReal, Matrix.map_smul _ h (fun a ↦ by simp [Algebra.smul_def])]
    rfl
  rw [hexp_map, mul_comm lam (h : ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ), Complex.exp_eq_exp_ℂ,
    NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  rw [matrix_tsum_mulVec (summable_expSeries_matrixℂ ((h : ℂ) • Bℂ)) ψ,
    tsum_smul_vec (NormedSpace.expSeries_summable' (𝕂 := ℂ) ((h : ℂ) * lam)) ψ]
  refine tsum_congr fun k ↦ ?_
  rw [Matrix.smul_mulVec, hpow k]
  simp only [smul_smul, smul_eq_mul, mul_comm]

/-- **Lemma 2 (`lem:AU_eigenvalue`)**: if $\psi \in \mathbb{C}^r$ is an eigenvector of
$\bar{U}^\top A \bar{U}$ with eigenvalue $\lambda \in \mathbb{C}$, then $\psi$ is an eigenvector
of $A_{\bar{U}} = \bar{U}^\top e^{h A} \bar{U}$ with eigenvalue $e^{\lambda h}$. -/
theorem reducedStateMat_map_mulVec_eq_exp_smul {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {Ubar : Matrix n r ℝ} (hUbar : Ubar ∈ ojaEquilibriumSet A) (h : ℝ)
    {lam : ℂ} {ψ : r → ℂ}
    (heig : (Ubarᵀ * A * Ubar).map (algebraMap ℝ ℂ) *ᵥ ψ = lam • ψ) :
    (reducedStateMat (discretizedStateMat A h) Ubar).map (algebraMap ℝ ℂ) *ᵥ ψ =
      Complex.exp (lam * (h : ℂ)) • ψ := by
  rw [reducedStateMat_eq_exp_of_mem_ojaEquilibriumSet hUbar h]
  exact exp_smul_map_mulVec_eq_exp_smul heig

end ReducedExponential

/-! ### 2. Observability under Discretization and Oja Reduction (Lemma 3 & Erratum) -/

section ReducedObservability

private lemma exp_two_pi_smul_counterexample_mat :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, -1]
    NormedSpace.exp ((2 * Real.pi) • A) =
      Matrix.diagonal ![1, 1, Real.exp (-(2 * Real.pi))] := by
  intro A
  let J₃ : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
  let D₃ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 0, -1]
  let P₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
  have hA_split : (2 * Real.pi) • A = (2 * Real.pi) • J₃ + (2 * Real.pi) • D₃ := by
    rw [← smul_add]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, J₃, D₃]
  have hJD_comm : Commute ((2 * Real.pi) • J₃) ((2 * Real.pi) • D₃) := by
    change ((2 * Real.pi) • J₃) * ((2 * Real.pi) • D₃) = ((2 * Real.pi) • D₃) * ((2 * Real.pi) • J₃)
    ext i j; fin_cases i <;> fin_cases j <;> simp [J₃, D₃, Matrix.mul_apply, Fin.sum_univ_three]
  let φ : ℂ → Matrix (Fin 3) (Fin 3) ℝ := fun z ↦ z.re • P₂ + z.im • J₃
  have hφ_add : ∀ z w : ℂ, φ (z + w) = φ z + φ w := fun z w ↦ by
    simp only [φ, Complex.add_re, Complex.add_im, add_smul]; abel
  have hφ_smul : ∀ (c : ℝ) (z : ℂ), φ (c • z) = c • φ z := fun c z ↦ by
    simp only [φ, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_im, add_zero, smul_add, smul_smul]
  have hφ_mul : ∀ z w : ℂ, φ (z * w) = φ z * φ w := fun z w ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [φ, P₂, J₃, Matrix.mul_apply, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im] <;>
      ring
  have hφ_pow : ∀ (z : ℂ) (k : ℕ), φ (z ^ (k + 1)) = (φ z) ^ (k + 1) := fun z k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, hφ_mul, ih, ← pow_succ]
  have hφ_tsum : ∀ {f : ℕ → ℂ} (hf : Summable f), φ (∑' k : ℕ, f k) = ∑' k : ℕ, φ (f k) := by
    intro f hf
    have hre : Summable fun k : ℕ ↦ Complex.reCLM (f k) := Complex.reCLM.summable hf
    have him : Summable fun k : ℕ ↦ Complex.imCLM (f k) := Complex.imCLM.summable hf
    have hsumm : Summable fun k : ℕ ↦ φ (f k) :=
      Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦
        (hre.mul_right (P₂ i j)).add (him.mul_right (J₃ i j))
    ext i j
    calc φ (∑' k : ℕ, f k) i j
        = Complex.reCLM (∑' k : ℕ, f k) * P₂ i j + Complex.imCLM (∑' k : ℕ, f k) * J₃ i j := rfl
      _ = (∑' k : ℕ, Complex.reCLM (f k)) * P₂ i j +
            (∑' k : ℕ, Complex.imCLM (f k)) * J₃ i j := by
          rw [Complex.reCLM.map_tsum hf, Complex.imCLM.map_tsum hf]
      _ = (∑' k : ℕ, Complex.reCLM (f k) * P₂ i j) +
            (∑' k : ℕ, Complex.imCLM (f k) * J₃ i j) := by
          rw [← hre.tsum_mul_right (P₂ i j), ← him.tsum_mul_right (J₃ i j)]
      _ = ∑' k : ℕ, (Complex.reCLM (f k) * P₂ i j + Complex.imCLM (f k) * J₃ i j) :=
          ((hre.mul_right (P₂ i j)).tsum_add (him.mul_right (J₃ i j))).symm
      _ = (∑' k : ℕ, φ (f k)) i j := by
          simp [φ, tsum_matrix_apply hsumm]
  have hφ_exp : ∀ z : ℂ, NormedSpace.exp (φ z) = 1 - P₂ + φ (Complex.exp z) := fun z ↦ by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Complex.exp_eq_exp_ℂ,
      NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    rw [(summable_expSeries_matrix (φ z)).tsum_eq_zero_add,
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) z).tsum_eq_zero_add]
    have hsum_shift :
        (∑' k : ℕ, ((Nat.factorial (k + 1) : ℝ)⁻¹) • (φ z) ^ (k + 1)) =
          φ (∑' k : ℕ, ((Nat.factorial (k + 1) : ℂ)⁻¹) • z ^ (k + 1)) := by
      have hsumm : Summable fun k : ℕ ↦ ((Nat.factorial (k + 1) : ℂ)⁻¹) • z ^ (k + 1) :=
        (summable_nat_add_iff 1).mpr (NormedSpace.expSeries_summable' (𝕂 := ℂ) z)
      rw [hφ_tsum hsumm]
      refine tsum_congr fun k ↦ ?_
      have hcast : ((Nat.factorial (k + 1) : ℂ)⁻¹) • z ^ (k + 1) =
          ((Nat.factorial (k + 1) : ℝ)⁻¹) • z ^ (k + 1) := by
        rw [Complex.real_smul]; push_cast; rfl
      rw [hcast, hφ_smul, hφ_pow]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    rw [hφ_add, hsum_shift]
    have hφ1 : φ 1 = P₂ := by simp [φ]
    rw [hφ1]
    abel
  have hJ_exp : NormedSpace.exp ((2 * Real.pi) • J₃) = 1 := by
    have harg : φ (Complex.I * (2 * Real.pi : ℝ)) = (2 * Real.pi) • J₃ := by
      simp [φ]
    rw [← harg, hφ_exp,
      show Complex.I * (2 * Real.pi : ℝ) = 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
    have hφ1 : φ 1 = P₂ := by simp [φ]
    rw [hφ1, sub_add_cancel]
  have hD_exp : NormedSpace.exp ((2 * Real.pi) • D₃) =
      Matrix.diagonal ![1, 1, Real.exp (-(2 * Real.pi))] := by
    have hD_diag : (2 * Real.pi) • D₃ = Matrix.diagonal ![0, 0, -(2 * Real.pi)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D₃]
    rw [hD_diag, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  open scoped Matrix.Norms.L2Operator in
  rw [hA_split, Matrix.exp_add_of_commute _ _ hJD_comm, hJ_exp, hD_exp, Matrix.one_mul]

/-- **Erratum counterexample to Lemma 3 (`lem:LKF_observable`)**: on the $3 \times 3$ system
$A = \mathrm{diag}\!\left(\begin{smallmatrix}0 & -1 \\ 1 & 0\end{smallmatrix}, -1\right)$,
$C = \begin{pmatrix}1 & 0 & 1\end{pmatrix}$, $G = I_3$, $H = I_1$ at sampling horizon
$h = 2\pi$ and rank $r = 2$, $(A, G)$ is controllable, $(C, A)$ is observable, $A$ admits a
rank-$2$ spectral gap (`ojaSpectralGap A 2`), and $\bar{U} = [e_1, e_2] \in \mathcal{U}(A, 2)$,
yet neither $(C, A_d)$ nor $(C_{\bar{U}}, A_{\bar{U}})$ is observable. -/
theorem exists_errata_lem_LKF_observable_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ)
      (C : Matrix (Fin 1) (Fin 3) ℝ) (H : Matrix (Fin 1) (Fin 1) ℝ) (h : ℝ)
      (Ubar : Matrix (Fin 3) (Fin 2) ℝ),
      0 < h ∧ Matrix.IsControllable A G ∧ H.det ≠ 0 ∧ Matrix.IsObservable A C ∧
      ojaSpectralGap A 2 ∧ Ubar ∈ ojaPrincipalSet A ∧
      ¬ Matrix.IsObservable (discretizedStateMat A h) C ∧
      ¬ Matrix.IsObservable (reducedStateMat (discretizedStateMat A h) Ubar)
        (reducedObsMat C Ubar) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then -1 else 0
  let G : Matrix (Fin 3) (Fin 3) ℝ := 1
  let C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 0 ∨ j = 2 then 1 else 0
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Ubar : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
  let Up : Matrix (Fin 3) (Fin (3 - 2)) ℝ := Matrix.of fun i _ ↦ if i = 2 then 1 else 0
  have hA_char : A.charpoly = (X ^ 2 + 1) * (X + 1) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [A]
    ring
  have hf1_roots : ∀ z : ℂ, aeval z (X ^ 2 + 1 : ℝ[X]) = 0 → -1 / 2 < z.re := fun z hz ↦ by
    have hz2 : z ^ 2 = -1 := eq_neg_of_add_eq_zero_left (by simpa using hz)
    have hre2 : z.re ^ 2 - z.im ^ 2 = -1 := by
      simpa [sq, Complex.mul_re] using congrArg Complex.re hz2
    have him : z.re * z.im = 0 := by
      have h2 : z.re * z.im + z.im * z.re = 0 := by
        simpa [sq, Complex.mul_im] using congrArg Complex.im hz2
      linarith
    rcases mul_eq_zero.mp him with hre | him0
    · rw [hre]; norm_num
    · exfalso; rw [him0] at hre2; nlinarith [sq_nonneg z.re]
  have hf2_roots : ∀ z : ℂ, aeval z (X + 1 : ℝ[X]) = 0 → z.re ≤ -1 / 2 := fun z hz ↦ by
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_left (by simpa using hz)
    rw [hz1]; norm_num
  have hcard_roots :
      ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ -1 / 2 < z.re)).card = 2 := by
    let p₁ : ℂ[X] := (X ^ 2 + 1 : ℝ[X]).map (algebraMap ℝ ℂ)
    let p₂ : ℂ[X] := (X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)
    have hp₁_monic : p₁.Monic := (Polynomial.monic_X_pow_add_C 1 (by decide)).map _
    have hp₂_monic : p₂.Monic := (Polynomial.monic_X_add_C 1).map _
    have hmap : A.charpoly.map (algebraMap ℝ ℂ) = p₁ * p₂ := by
      rw [hA_char, Polynomial.map_mul]
    rw [hmap, Polynomial.roots_mul (hp₁_monic.mul hp₂_monic).ne_zero, Multiset.filter_add,
      Multiset.card_add]
    have hfilt₁ : p₁.roots.filter (fun z : ℂ ↦ -1 / 2 < z.re) = p₁.roots := by
      rw [Multiset.filter_eq_self]
      intro z hz
      exact hf1_roots z (by
        rw [aeval_def, eval₂_eq_eval_map]
        exact Polynomial.isRoot_of_mem_roots hz)
    have hfilt₂ : p₂.roots.filter (fun z : ℂ ↦ -1 / 2 < z.re) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro z hz
      rw [not_lt]
      exact hf2_roots z (by
        rw [aeval_def, eval₂_eq_eval_map]
        exact Polynomial.isRoot_of_mem_roots hz)
    rw [hfilt₁, hfilt₂, Multiset.card_zero, add_zero,
      ← (IsAlgClosed.splits p₁).natDegree_eq_card_roots]
    simp [p₁]
  refine ⟨A, G, C, H, 2 * Real.pi, Ubar, Real.two_pi_pos, ?_, ?_, ?_, ⟨-1 / 2, hcard_roots⟩,
    ?_, ?_, ?_⟩
  · rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
    intro x
    have hx : (A ^ 0 * G) *ᵥ x ∈ Matrix.reachableSubmoduleUpTo A G (Fintype.card (Fin 3)) :=
      Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by decide) x
    simpa [G] using hx
  · simp [H]
  · rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congrFun (hx 0) 0
    have h1 := congrFun (hx 1) 0
    have h2 := congrFun (hx 2) 0
    simp only [pow_zero, pow_one, sq, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      A, C, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Pi.zero_apply] at h0 h1 h2
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, and_self, and_false, and_true,
      or_true, or_false, one_mul, zero_mul, add_zero, zero_add, neg_one_mul] at h0 h1 h2
    ext i; fin_cases i <;> simp <;> linarith
  · have hU_st : Ubar ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
      rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Ubar, Matrix.mul_apply]
    have hUp_orth : Up.IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff]
      ext i j; fin_cases i; fin_cases j; simp [Up, Matrix.mul_apply]
    have horth : Ubarᵀ * Up = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Ubar, Up, Matrix.mul_apply]
    have hsum : Ubar * Ubarᵀ + Up * Upᵀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Ubar, Up, Matrix.mul_apply]
    have hU_eq : Ubar ∈ ojaEquilibriumSet A := by
      rw [mem_ojaEquilibriumSet_iff]
      refine ⟨hU_st, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ubar, Matrix.mul_apply, Fin.sum_univ_three]
    have hU_mat : Ubarᵀ * A * Ubar = !![0, -1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ubar, Matrix.mul_apply, Fin.sum_univ_three]
    have hU_char : (Ubarᵀ * A * Ubar).charpoly = X ^ 2 + 1 := by
      rw [hU_mat, Matrix.charpoly_fin_two]
      simp [Matrix.trace, Matrix.det_fin_two]
    rw [mem_ojaPrincipalSet_iff_compl_charpoly hUp_orth horth hsum]
    refine ⟨hU_eq, -1 / 2, hcard_roots, ?_, ?_⟩
    · intro z hz
      exact hf1_roots z (hU_char ▸ hz)
    · intro z hz
      have hUp_mat : Upᵀ * A * Up = !![-1] := by
        ext i j; fin_cases i; fin_cases j
        simp [A, Up, Matrix.mul_apply, Fin.sum_univ_three]
      have hUp_char : (Upᵀ * A * Up).charpoly = X + 1 := by
        rw [hUp_mat, Matrix.charpoly, Matrix.det_fin_one]
        simp only [Matrix.charmatrix_apply_eq, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_fin_one, map_neg, map_one]
        ring
      exact hf2_roots z (hUp_char ▸ hz)
  all_goals
    have hA_lit : A = !![0, -1, 0; 1, 0, 0; 0, 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hAd_eq : discretizedStateMat A (2 * Real.pi) =
        Matrix.diagonal ![1, 1, Real.exp (-(2 * Real.pi))] := by
      rw [discretizedStateMat_def, hA_lit]
      exact exp_two_pi_smul_counterexample_mat
  · rw [Matrix.isObservable_iff_forall_eq_zero]
    push Not
    refine ⟨![0, 1, 0], fun k ↦ ?_, fun h0 ↦ by simpa using congrFun h0 1⟩
    rw [hAd_eq, Matrix.diagonal_pow]
    ext i; fin_cases i
    simp [C, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · have hAU_eq : reducedStateMat (discretizedStateMat A (2 * Real.pi)) Ubar = 1 := by
      rw [reducedStateMat_def, hAd_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Ubar, Matrix.mul_apply]
    rw [Matrix.isObservable_iff_forall_eq_zero]
    push Not
    refine ⟨![0, 1], fun k ↦ ?_, fun h0 ↦ by simpa using congrFun h0 1⟩
    rw [hAU_eq, one_pow, Matrix.mul_one, reducedObsMat_def]
    ext i; fin_cases i
    simp [C, Ubar, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma scalar_mulVec {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ) (w : n → ℂ) :
    Matrix.scalar n c *ᵥ w = c • w := by
  ext i; simp [Matrix.scalar_apply]

/-- **Observability of the reduced pair $(C_{\bar{U}}, A_{\bar{U}})$ from $(C, A_d)$**:
unconditionally, whenever $(C, A_d)$ is observable and $\bar{U} \in \mathbb{S}(A, r)$, the
reduced pair $(C_{\bar{U}}, A_{\bar{U}})$ is observable. -/
theorem isObservable_reduced_of_isObservable_discretized {n p r : Type*}
    [Fintype n] [DecidableEq n] [Finite p] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {h : ℝ} {Ubar : Matrix n r ℝ}
    (hObsAd : Matrix.IsObservable (discretizedStateMat A h) C)
    (hUbar : Ubar ∈ ojaEquilibriumSet A) :
    Matrix.IsObservable (reducedStateMat (discretizedStateMat A h) Ubar)
      (reducedObsMat C Ubar) := by
  let _ := Fintype.ofFinite p
  rw [Matrix.isObservable_real_iff_pbh]
  intro mu v hv heig hCv
  let Uℂ : Matrix n r ℂ := Ubar.map (algebraMap ℝ ℂ)
  have hU_orth : Ubarᵀ * Ubar = 1 :=
    (Matrix.isOrthonormalCols_iff).mp (Matrix.mem_stiefelMatrixSet_iff.mp hUbar.1)
  have hUv_ne : Uℂ *ᵥ v ≠ 0 := by
    intro h0
    have h1 := congrArg (fun w ↦ Uℂᵀ *ᵥ w) h0
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_map, ← Matrix.map_mul, hU_orth,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hv h1
  have hAd_eig : (discretizedStateMat A h).map (algebraMap ℝ ℂ) *ᵥ (Uℂ *ᵥ v) = mu • (Uℂ *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul,
      discretizedStateMat_mul_eq_of_mem_ojaEquilibriumSet hUbar h,
      ← reducedStateMat_eq_exp_of_mem_ojaEquilibriumSet hUbar h, Matrix.map_mul,
      ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
  have hC_zero : C.map (algebraMap ℝ ℂ) *ᵥ (Uℂ *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← reducedObsMat_def]
    exact hCv
  exact Matrix.isObservable_real_iff_pbh.mp hObsAd mu (Uℂ *ᵥ v) hUv_ne hAd_eig hC_zero

/-- **Non-resonant repair of Lemma 3 (`lem:LKF_observable`)**: when $(C, A)$ is observable,
$h \ne 0$, and $e^{\lambda_1 h} \ne e^{\lambda_2 h}$ for all distinct complex eigenvalues
$\lambda_1 \ne \lambda_2$ of $A$, both $(C, A_d)$ and $(C_{\bar{U}}, A_{\bar{U}})$ (for any
$\bar{U} \in \mathbb{S}(A, r)$) are observable. -/
theorem isObservable_discretized_and_reduced_of_nonresonant {n p : Type*}
    [Fintype n] [DecidableEq n] [Finite p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {h : ℝ}
    (hObs : Matrix.IsObservable A C) (hh : h ≠ 0)
    (hnonres : ∀ lam₁ lam₂ : ℂ,
      aeval lam₁ A.charpoly = 0 → aeval lam₂ A.charpoly = 0 →
      Complex.exp (lam₁ * (h : ℂ)) = Complex.exp (lam₂ * (h : ℂ)) → lam₁ = lam₂) :
    Matrix.IsObservable (discretizedStateMat A h) C ∧
      ∀ {r : Type*} [Fintype r] [DecidableEq r] {Ubar : Matrix n r ℝ},
        Ubar ∈ ojaEquilibriumSet A →
        Matrix.IsObservable (reducedStateMat (discretizedStateMat A h) Ubar)
          (reducedObsMat C Ubar) := by
  let _ := Fintype.ofFinite p
  have hObsAd : Matrix.IsObservable (discretizedStateMat A h) C := by
    rw [Matrix.isObservable_real_iff_pbh]
    intro mu v hv hAdv hCv
    let Aℂ : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
    let Adℂ : Matrix n n ℂ := (discretizedStateMat A h).map (algebraMap ℝ ℂ)
    have hAdℂ_eq : Adℂ = NormedSpace.exp ((h : ℂ) • Aℂ) := by
      change (discretizedStateMat A h).map (algebraMap ℝ ℂ) =
        NormedSpace.exp ((h : ℂ) • A.map (algebraMap ℝ ℂ))
      rw [discretizedStateMat_def, Matrix.exp_map_ofReal,
        Matrix.map_smul _ h (fun a ↦ by simp [Algebra.smul_def])]
      rfl
    have hcomm : Commute Aℂ Adℂ := by
      rw [hAdℂ_eq]
      exact (Commute.refl Aℂ |>.smul_right (h : ℂ)).exp_right
    let W : Submodule ℂ (n → ℂ) := LinearMap.ker ((Adℂ - Matrix.scalar n mu).mulVecLin)
    have hvW : v ∈ W := by
      change (Adℂ - Matrix.scalar n mu) *ᵥ v = 0
      rw [Matrix.sub_mulVec, hAdv, scalar_mulVec, sub_self]
    have hW_inv : ∀ w ∈ W, Aℂ.mulVecLin w ∈ W := fun w hw ↦ by
      have hw' : Adℂ *ᵥ w = mu • w := by
        have h0 : (Adℂ - Matrix.scalar n mu) *ᵥ w = 0 := hw
        rw [Matrix.sub_mulVec, scalar_mulVec, sub_eq_zero] at h0
        exact h0
      change (Adℂ - Matrix.scalar n mu) *ᵥ (Aℂ *ᵥ w) = 0
      rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, ← hcomm.eq, ← Matrix.mulVec_mulVec, hw',
        Matrix.mulVec_smul, scalar_mulVec, sub_self]
    let T : Module.End ℂ W := Aℂ.mulVecLin.restrict hW_inv
    have hW_nontriv : Nontrivial W := ⟨⟨⟨v, hvW⟩, 0, Subtype.coe_ne_coe.mp hv⟩⟩
    obtain ⟨lam, hlam_root_T⟩ :=
      (IsAlgClosed.splits T.charpoly).exists_eval_eq_zero
        (Polynomial.degree_ne_of_natDegree_ne
          ((LinearMap.charpoly_natDegree T).symm ▸
            (Module.finrank_pos (R := ℂ) (M := W)).ne'))
    obtain ⟨w₀, hw₀_eig, hw₀_ne⟩ :=
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly T lam).mpr hlam_root_T).exists_hasEigenvector
    have hw₀_coe_ne : (w₀ : n → ℂ) ≠ 0 :=
      show (w₀ : n → ℂ) ≠ ((0 : W) : n → ℂ) from Subtype.coe_ne_coe.mpr hw₀_ne
    have hAw₀ : Aℂ *ᵥ (w₀ : n → ℂ) = lam • (w₀ : n → ℂ) :=
      congrArg Subtype.val (Module.End.mem_genEigenspace_one.mp hw₀_eig)
    have hAdw₀_exp : Adℂ *ᵥ (w₀ : n → ℂ) = Complex.exp (lam * (h : ℂ)) • (w₀ : n → ℂ) :=
      exp_smul_map_mulVec_eq_exp_smul hAw₀
    have hAdw₀_mu : Adℂ *ᵥ (w₀ : n → ℂ) = mu • (w₀ : n → ℂ) := by
      have h0 : (Adℂ - Matrix.scalar n mu) *ᵥ (w₀ : n → ℂ) = 0 := w₀.2
      rw [Matrix.sub_mulVec, scalar_mulVec, sub_eq_zero] at h0
      exact h0
    have hmu_eq : mu = Complex.exp (lam * (h : ℂ)) :=
      smul_left_injective ℂ hw₀_coe_ne (hAdw₀_mu.symm.trans hAdw₀_exp)
    have hlam_root : aeval lam A.charpoly = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly,
        ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨(w₀ : n → ℂ), hw₀_coe_ne, ?_⟩
      rw [Matrix.sub_mulVec, scalar_mulVec, hAw₀, sub_self]
    let S : Module.End ℂ W := T - algebraMap ℂ (Module.End ℂ W) lam
    have hS_roots : ∀ δ : ℂ, S.charpoly.IsRoot δ → δ = 0 := fun δ hδ ↦ by
      obtain ⟨u₀, hu₀_eig, hu₀_ne⟩ :=
        ((Module.End.hasEigenvalue_iff_isRoot_charpoly S δ).mpr hδ).exists_hasEigenvector
      have hu₀_coe_ne : (u₀ : n → ℂ) ≠ 0 :=
        show (u₀ : n → ℂ) ≠ ((0 : W) : n → ℂ) from Subtype.coe_ne_coe.mpr hu₀_ne
      have hSu₀ : T u₀ - lam • u₀ = δ • u₀ :=
        Module.End.mem_genEigenspace_one.mp hu₀_eig
      have hAu₀ : Aℂ *ᵥ (u₀ : n → ℂ) = (lam + δ) • (u₀ : n → ℂ) := by
        have h1 := congrArg Subtype.val hSu₀
        change Aℂ *ᵥ (u₀ : n → ℂ) - lam • (u₀ : n → ℂ) = δ • (u₀ : n → ℂ) at h1
        rw [sub_eq_iff_eq_add, ← add_smul, add_comm] at h1
        exact h1
      have hAdu₀_exp : Adℂ *ᵥ (u₀ : n → ℂ) =
          Complex.exp ((lam + δ) * (h : ℂ)) • (u₀ : n → ℂ) :=
        exp_smul_map_mulVec_eq_exp_smul hAu₀
      have hAdu₀_mu : Adℂ *ᵥ (u₀ : n → ℂ) = mu • (u₀ : n → ℂ) := by
        have h0 : (Adℂ - Matrix.scalar n mu) *ᵥ (u₀ : n → ℂ) = 0 := u₀.2
        rw [Matrix.sub_mulVec, scalar_mulVec, sub_eq_zero] at h0
        exact h0
      have hroot2 : aeval (lam + δ) A.charpoly = 0 := by
        rw [aeval_def, eval₂_eq_eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly,
          ← Matrix.exists_mulVec_eq_zero_iff]
        refine ⟨(u₀ : n → ℂ), hu₀_coe_ne, ?_⟩
        rw [Matrix.sub_mulVec, scalar_mulVec, hAu₀, sub_self]
      have hexp_eq : Complex.exp ((lam + δ) * (h : ℂ)) = Complex.exp (lam * (h : ℂ)) :=
        (smul_left_injective ℂ hu₀_coe_ne (hAdu₀_exp.symm.trans hAdu₀_mu)).trans hmu_eq
      have hlam_eq := hnonres (lam + δ) lam hroot2 hlam_root hexp_eq
      simpa using hlam_eq
    have hS_char : S.charpoly = X ^ Module.finrank ℂ W := by
      have hsplits := IsAlgClosed.splits S.charpoly
      rw [hsplits.eq_prod_roots_of_monic (LinearMap.charpoly_monic S)]
      have hrep : S.charpoly.roots.map (fun a : ℂ ↦ X - Polynomial.C a) =
          Multiset.replicate S.charpoly.roots.card (X : ℂ[X]) := by
        refine Multiset.eq_replicate.mpr ⟨by simp, fun p hp ↦ ?_⟩
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
        simp [hS_roots r (Polynomial.isRoot_of_mem_roots hr)]
      rw [hrep, Multiset.prod_replicate, ← hsplits.natDegree_eq_card_roots,
        LinearMap.charpoly_natDegree]
    have hS_nilp : (S ^ Module.finrank ℂ W) ⟨v, hvW⟩ = 0 := by
      have hch := LinearMap.aeval_self_charpoly S
      rw [hS_char, map_pow, aeval_X] at hch
      exact congrFun (congrArg DFunLike.coe hch) ⟨v, hvW⟩
    let B_nil : Matrix n n ℂ := Aℂ - Matrix.scalar n lam
    have hB_pow : ∀ m : ℕ, ((S ^ m) ⟨v, hvW⟩ : n → ℂ) = (B_nil ^ m) *ᵥ v := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← ih]
        change Aℂ *ᵥ ((S ^ m) ⟨v, hvW⟩ : n → ℂ) - lam • ((S ^ m) ⟨v, hvW⟩ : n → ℂ) =
          (Aℂ - Matrix.scalar n lam) *ᵥ ((S ^ m) ⟨v, hvW⟩ : n → ℂ)
        rw [Matrix.sub_mulVec, scalar_mulVec]
    have hex_nil : ∃ m : ℕ, (B_nil ^ m) *ᵥ v = 0 :=
      ⟨Module.finrank ℂ W, (hB_pow _).symm.trans (congrArg Subtype.val hS_nilp)⟩
    classical
    let k := Nat.find hex_nil
    have hk_spec : (B_nil ^ k) *ᵥ v = 0 := Nat.find_spec hex_nil
    have hk_min : ∀ m < k, (B_nil ^ m) *ᵥ v ≠ 0 := fun m hm ↦ Nat.find_min hex_nil hm
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 ↦ by
      rw [hk0, pow_zero, Matrix.one_mulVec] at hk_spec
      exact hv hk_spec
    by_cases hk1 : k = 1
    · rw [hk1, pow_one] at hk_spec
      have hAv : Aℂ *ᵥ v = lam • v := by
        rw [show B_nil = Aℂ - Matrix.scalar n lam from rfl,
          Matrix.sub_mulVec, scalar_mulVec, sub_eq_zero] at hk_spec
        exact hk_spec
      exact Matrix.isObservable_real_iff_pbh.mp hObs lam v hv hAv hCv
    · have hk2 : 2 ≤ k := by omega
      let u : n → ℂ := (B_nil ^ (k - 2)) *ᵥ v
      let w : n → ℂ := B_nil *ᵥ u
      have hw_eq : w = (B_nil ^ (k - 1)) *ᵥ v := by
        dsimp [w, u]; rw [Matrix.mulVec_mulVec, ← pow_succ', show k - 2 + 1 = k - 1 by omega]
      have hw_ne : w ≠ 0 := hw_eq ▸ hk_min (k - 1) (by omega)
      have hBw : B_nil *ᵥ w = 0 := by
        rw [hw_eq, Matrix.mulVec_mulVec, ← pow_succ', show k - 1 + 1 = k by omega]
        exact hk_spec
      have hAw : Aℂ *ᵥ w = lam • w := by
        rw [show B_nil = Aℂ - Matrix.scalar n lam from rfl,
          Matrix.sub_mulVec, scalar_mulVec, sub_eq_zero] at hBw
        exact hBw
      have hAu : Aℂ *ᵥ u = lam • u + w := by
        dsimp [w]
        rw [show B_nil = Aℂ - Matrix.scalar n lam from rfl, Matrix.sub_mulVec, scalar_mulVec]
        abel
      have hpow_u : ∀ m : ℕ, (((h : ℂ) • Aℂ) ^ m) *ᵥ u =
          (((h : ℂ) * lam) ^ m) • u + ((m : ℂ) * ((h : ℂ) * lam) ^ (m - 1) * (h : ℂ)) • w := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
            Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, hAu, hAw]
          simp only [smul_add, smul_smul, add_assoc, ← add_smul]
          refine congrArg₂ (· + ·) (by rw [← pow_succ]) ?_
          congr 1
          cases m with
          | zero => simp
          | succ m' =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ']
            ring
      have hsum1 : Summable (fun m : ℕ ↦ ((Nat.factorial m : ℂ)⁻¹) • ((h : ℂ) * lam) ^ m) :=
        NormedSpace.expSeries_summable' (𝕂 := ℂ) ((h : ℂ) * lam)
      have hsum2 : Summable (fun m : ℕ ↦
          ((Nat.factorial m : ℂ)⁻¹) • ((m : ℂ) * ((h : ℂ) * lam) ^ (m - 1) * (h : ℂ))) := by
        rw [← summable_nat_add_iff 1]
        have hshift : (fun m : ℕ ↦
            ((Nat.factorial (m + 1) : ℂ)⁻¹) •
              (((m + 1 : ℕ) : ℂ) * ((h : ℂ) * lam) ^ (m + 1 - 1) * (h : ℂ))) =
            fun m : ℕ ↦ (h : ℂ) • (((Nat.factorial m : ℂ)⁻¹) • ((h : ℂ) * lam) ^ m) := by
          ext m
          simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one, smul_eq_mul]
          have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          field_simp [hm1]
        rw [hshift]
        exact hsum1.const_smul (h : ℂ)
      have hAdu_exp : Adℂ *ᵥ u =
          Complex.exp (lam * (h : ℂ)) • u + ((h : ℂ) * Complex.exp (lam * (h : ℂ))) • w := by
        rw [hAdℂ_eq, mul_comm lam (h : ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ), Complex.exp_eq_exp_ℂ,
          NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
        dsimp only
        rw [matrix_tsum_mulVec (summable_expSeries_matrixℂ ((h : ℂ) • Aℂ)) u,
          tsum_smul_vec hsum1 u]
        have hterm : (fun m : ℕ ↦ (((Nat.factorial m : ℂ)⁻¹) • ((h : ℂ) • Aℂ) ^ m) *ᵥ u) =
            fun m : ℕ ↦ (((Nat.factorial m : ℂ)⁻¹) • ((h : ℂ) * lam) ^ m) • u +
              (((Nat.factorial m : ℂ)⁻¹) •
                ((m : ℂ) * ((h : ℂ) * lam) ^ (m - 1) * (h : ℂ))) • w := by
          ext m
          rw [Matrix.smul_mulVec, hpow_u m, smul_add, smul_smul, smul_smul]
          simp [smul_eq_mul]
        rw [hterm, (hsum1.smul_const u).tsum_add (hsum2.smul_const w)]
        congr 1
        have htsum2 := tsum_smul_vec hsum2 w
        rw [← htsum2]
        congr 1
        rw [hsum2.tsum_eq_zero_add]
        simp only [Nat.cast_zero, zero_mul, smul_zero, zero_add]
        rw [← hsum1.tsum_mul_left (h : ℂ)]
        refine tsum_congr fun m ↦ ?_
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, smul_eq_mul]
        have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        field_simp [hm1]
      have huW : u ∈ W := by
        have h0 : ((S ^ (k - 2)) ⟨v, hvW⟩ : n → ℂ) ∈ W := ((S ^ (k - 2)) ⟨v, hvW⟩).2
        rwa [hB_pow (k - 2)] at h0
      have hAdu_mu : Adℂ *ᵥ u = mu • u := by
        change (Adℂ - Matrix.scalar n mu) *ᵥ u = 0 at huW
        rwa [Matrix.sub_mulVec, scalar_mulVec, sub_eq_zero] at huW
      rw [hAdu_mu, hmu_eq, left_eq_add] at hAdu_exp
      rcases smul_eq_zero.mp hAdu_exp with hcoef | hw0
      · rcases mul_eq_zero.mp hcoef with hh0 | hexp0
        · exact hh (Complex.ofReal_eq_zero.mp hh0)
        · exact Complex.exp_ne_zero _ hexp0
      · exact hw_ne hw0
  exact ⟨hObsAd, fun hUbar ↦ isObservable_reduced_of_isObservable_discretized hObsAd hUbar⟩

/-- **Small-sampling-period observability (Lemma 3 corollary)**: for every observable pair
$(C, A)$, there exists $h_0 > 0$ such that for all $0 < h < h_0$, both $(C, A_d)$ and
$(C_{\bar{U}}, A_{\bar{U}})$ (for every $\bar{U} \in \mathbb{S}(A, r)$) are observable. -/
theorem exists_pos_forall_isObservable_discretized_and_reduced {n p : Type*}
    [Fintype n] [DecidableEq n] [Finite p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} (hObs : Matrix.IsObservable A C) :
    ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h < h₀ →
      Matrix.IsObservable (discretizedStateMat A h) C ∧
      ∀ {r : Type*} [Fintype r] [DecidableEq r] {Ubar : Matrix n r ℝ},
        Ubar ∈ ojaEquilibriumSet A →
        Matrix.IsObservable (reducedStateMat (discretizedStateMat A h) Ubar)
          (reducedObsMat C Ubar) := by
  have hObs_neg : Matrix.IsObservable (-A) C := by
    rw [Matrix.isObservable_iff_forall_eq_zero] at hObs ⊢
    intro x hx
    refine hObs x fun k ↦ ?_
    have hneg_pow : (-A) ^ k = ((-1 : ℝ) ^ k) • A ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, Matrix.mul_neg, Matrix.smul_mul, ← pow_succ, ← neg_one_smul ℝ,
          smul_smul, ← pow_succ']
    have hk := hx k
    rw [hneg_pow, Matrix.mul_smul, Matrix.smul_mulVec, smul_eq_zero] at hk
    exact hk.resolve_left (pow_ne_zero k (by norm_num))
  obtain ⟨h₀, hh₀, hsmall⟩ := Matrix.exists_pos_forall_isObservable_exp_neg_smul hObs_neg
  refine ⟨h₀, hh₀, fun h hh_pos hh_lt ↦ ?_⟩
  have hObsAd : Matrix.IsObservable (discretizedStateMat A h) C := by
    simpa [discretizedStateMat_def, neg_smul, smul_neg] using hsmall h hh_pos hh_lt
  exact ⟨hObsAd, fun hUbar ↦ isObservable_reduced_of_isObservable_discretized hObsAd hUbar⟩

end ReducedObservability

end Papers.arxiv_2407_05675
