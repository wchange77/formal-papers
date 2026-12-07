module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clauson Carvalho da Silva, Christian
   Lessig, "Variational symplectic diagonally implicit Runge-Kutta methods for isospectral
   systems", arXiv:2112.13721v1, https://arxiv.org/abs/2112.13721v1, DOI:
   https://doi.org/10.1007/s10543-022-00932-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import Papers.arxiv_2112_13721.LiePoisson

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Barotropic Vorticity Matrix Model on $S^2$ (`arXiv:2112.13721`, Section 5.4)

Formalization of the Zeitlin--Hoppe matrix discretization of the barotropic vorticity equation on
$S^2$ from Section 5.4 (`numerics.tex`, lines 102--144):

1. Spin-$(N-1)/2$ irreducible $\mathfrak{su}(2)$ matrix generators `spinSU2Gen1`, `spinSU2Gen2`,
   `spinSU2Gen3` inside `su(N)` and their cyclic commutator relations.
2. Hoppe--Zeitlin discrete Laplacian `hoppeLaplacian` ($\hat{\Delta}(W) = \sum_{a=1}^3
   [X_a, [X_a, W]]$), Frobenius self-adjointness, negative semidefiniteness, Schur
   irreducibility, trivial kernel on `su(N)`, linear equivalence `hoppeLaplacianSuEquiv`, and
   Frobenius-projected continuous inverse `hoppeLaplacianInvCLM`.
3. Barotropic stream-function generator `barotropicB` ($N^{3/2} \hat{\Delta}^{-1} W$), energy
   Hamiltonian `barotropicHamiltonian`, Fr\'echet derivative and Frobenius gradient, strict energy
   positivity, continuous energy/Casimir/enstrophy/`sl(N)`/`su(N)` conservation, and nontrivial
   `3 × 3` witness `barotropicWitnessW0`.

## Main declarations

* `spinLadderWeight`, `spinLadderWeight_def`, `spinLadderWeight_sq`, `spinLadderWeight_pos`,
  `spinRaiseMat`, `spinRaiseMat_apply`, `spinLowerMat`, `spinLowerMat_def`, `spinLowerMat_apply`,
  `spinDiagMat`, `spinDiagMat_def`, `spinDiagMat_apply`, `spinSU2Gen1`, `spinSU2Gen1_def`,
  `spinSU2Gen2`, `spinSU2Gen2_def`, `spinSU2Gen3`, `spinSU2Gen3_def`, `spinSU2Gen_mem_su`,
  `spinSU2Gen_bracket`.
* `hoppeLaplacian`, `hoppeLaplacian_apply`, `frobeniusRealInner_hoppeLaplacian_symm`,
  `frobeniusRealInner_hoppeLaplacian_self_eq`, `frobeniusRealInner_hoppeLaplacian_self_nonpos`,
  `hoppeLaplacian_mem_su`, `hoppeLaplacian_mem_sl`, `eq_smul_one_of_commute_spinSU2Gen`,
  `hoppeLaplacian_eq_zero_iff_of_mem_su`, `frobeniusRealInner_hoppeLaplacian_self_neg`,
  `hoppeLaplacianSuEquiv`, `hoppeLaplacianInvCLM`, `hoppeLaplacianInvCLM_apply`,
  `hoppeLaplacianInvCLM_mem_su`, `hoppeLaplacianInvCLM_hoppeLaplacian`,
  `hoppeLaplacian_hoppeLaplacianInvCLM`, `frobeniusRealInner_hoppeLaplacianInvCLM_symm`,
  `frobeniusRealInner_hoppeLaplacianInvCLM_self_nonpos`,
  `frobeniusRealInner_hoppeLaplacianInvCLM_self_neg`.
* `barotropicB`, `barotropicB_def`, `barotropicB_mem_su`, `barotropicB_mem_sl`,
  `conjTranspose_neg_barotropicB`, `barotropicHamiltonian`, `barotropicHamiltonian_def`,
  `hasFDerivAt_barotropicHamiltonian`, `hasGradientAt_barotropicHamiltonian`,
  `barotropicHamiltonian_pos`, `hasDerivAt_barotropicHamiltonian_eq_zero`,
  `hasDerivAt_barotropic_trace_pow_eq_zero`, `hasDerivAt_barotropic_enstrophy_eq_zero`,
  `barotropic_bracket_mem_su`, `barotropic_bracket_mem_sl`, `hasDerivAt_barotropic_mem_sl`,
  `hasDerivAt_barotropic_mem_su`, `barotropicWitnessW0`, `barotropicWitnessW0_def`,
  `barotropicWitness_nontrivial`, `erratum_barotropic_laplacian_ne_inv`.

## Source correspondence

* `numerics.tex`: lines 102--144 (barotropic vorticity matrix
  model $\dot{W} = N^{3/2}[\hat{\Delta}^{-1} W, W]$ on $\mathfrak{sl}(N)$, Casimir invariants
  $C_n = \mathrm{tr}(W^n)$, and discrete enstrophy $C_2 = \mathrm{tr}(W^2)$).

## Formalization notes

* `numerics.tex:124`: prints $\dot{W} = N^{3/2} [\hat{\Delta} W, W]$ inside the matrix bracket
  where $\hat{\Delta}^{-1} W$ is intended (matching Eq. `eq:euler_equation` on line 107;
  formalized via `hoppeLaplacianInvCLM` and disproved at $N = 3$ in
  `erratum_barotropic_laplacian_ne_inv`).
-/

public section

namespace Papers.arxiv_2112_13721

open Filter Matrix Topology
open scoped Matrix Matrix.Norms.Frobenius

attribute [local instance 100] LieRing.ofAssociativeRing

section Barotropic

/-- Raising/lowering ladder weight `√((k + 1) * (N - 1 - k))` for spin `(N - 1) / 2`. -/
noncomputable def spinLadderWeight (N k : ℕ) : ℝ :=
  Real.sqrt (((k + 1 : ℕ) : ℝ) * ((N - 1 - k : ℕ) : ℝ))

/-- Definitional unfolding of `spinLadderWeight`. -/
theorem spinLadderWeight_def (N k : ℕ) :
    spinLadderWeight N k = Real.sqrt (((k + 1 : ℕ) : ℝ) * ((N - 1 - k : ℕ) : ℝ)) := by rfl

/-- Squared ladder weight `(spinLadderWeight N k)^2 = (k + 1) * (N - 1 - k)`. -/
theorem spinLadderWeight_sq (N k : ℕ) :
    (spinLadderWeight N k) ^ 2 = ((k + 1 : ℕ) : ℝ) * ((N - 1 - k : ℕ) : ℝ) := by
  rw [spinLadderWeight_def]
  exact Real.sq_sqrt (by positivity)

/-- Positivity of `spinLadderWeight N k` for `k + 1 < N`. -/
theorem spinLadderWeight_pos {N k : ℕ} (hk : k + 1 < N) : 0 < spinLadderWeight N k := by
  rw [spinLadderWeight_def]
  exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k))
    (Nat.cast_pos.mpr (by omega)))

/-- Spin raising matrix `J₊` of size `N × N` with `(k, k + 1)` entry `spinLadderWeight N k`. -/
noncomputable def spinRaiseMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if j.1 = i.1 + 1 then (spinLadderWeight N i.1 : ℂ) else 0

/-- Entrywise evaluation of `spinRaiseMat`. -/
@[simp, grind =]
theorem spinRaiseMat_apply (N : ℕ) (i j : Fin N) :
    spinRaiseMat N i j = if j.1 = i.1 + 1 then (spinLadderWeight N i.1 : ℂ) else 0 := by rfl

/-- Spin lowering matrix `J₋ = J₊ᴴ` of size `N × N`. -/
noncomputable def spinLowerMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := (spinRaiseMat N)ᴴ

/-- Definitional unfolding of `spinLowerMat`. -/
theorem spinLowerMat_def (N : ℕ) : spinLowerMat N = (spinRaiseMat N)ᴴ := by rfl

/-- Entrywise evaluation of `spinLowerMat`. -/
@[simp, grind =]
theorem spinLowerMat_apply (N : ℕ) (i j : Fin N) :
    spinLowerMat N i j = if i.1 = j.1 + 1 then (spinLadderWeight N j.1 : ℂ) else 0 := by
  rw [spinLowerMat_def, Matrix.conjTranspose_apply, spinRaiseMat_apply]; split_ifs <;> simp

/-- Diagonal spin-`z` matrix `J_z = diag((N - 1) / 2 - j)`. -/
noncomputable def spinDiagMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j : Fin N ↦ (((N - 1 : ℝ) / 2 - (j.1 : ℝ) : ℝ) : ℂ)

/-- Definitional unfolding of `spinDiagMat`. -/
theorem spinDiagMat_def (N : ℕ) :
    spinDiagMat N =
      Matrix.diagonal fun j : Fin N ↦ (((N - 1 : ℝ) / 2 - (j.1 : ℝ) : ℝ) : ℂ) := by rfl

/-- Entrywise evaluation of `spinDiagMat`. -/
@[simp, grind =]
theorem spinDiagMat_apply (N : ℕ) (i j : Fin N) :
    spinDiagMat N i j = if i = j then (((N - 1 : ℝ) / 2 - (j.1 : ℝ) : ℝ) : ℂ) else 0 := by
  by_cases h : i = j
  · subst h; simp [spinDiagMat_def]
  · simp [spinDiagMat_def, Matrix.diagonal_apply_ne, h]

/-- First skew-Hermitian spin-$(N-1)/2$ $\mathfrak{su}(2)$ generator `X₁ = (-i / 2) • (J₊ + J₋)`.
-/
noncomputable def spinSU2Gen1 (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (-Complex.I / 2) • (spinRaiseMat N + spinLowerMat N)

/-- Definitional unfolding of `spinSU2Gen1`. -/
theorem spinSU2Gen1_def (N : ℕ) :
    spinSU2Gen1 N = (-Complex.I / 2) • (spinRaiseMat N + spinLowerMat N) := by rfl

/-- Second skew-Hermitian spin-$(N-1)/2$ $\mathfrak{su}(2)$ generator `X₂ = (-1 / 2) • (J₊ - J₋)`.
-/
noncomputable def spinSU2Gen2 (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (-1 / 2 : ℂ) • (spinRaiseMat N - spinLowerMat N)

/-- Definitional unfolding of `spinSU2Gen2`. -/
theorem spinSU2Gen2_def (N : ℕ) :
    spinSU2Gen2 N = (-1 / 2 : ℂ) • (spinRaiseMat N - spinLowerMat N) := by rfl

/-- Third skew-Hermitian spin-$(N-1)/2$ $\mathfrak{su}(2)$ generator `X₃ = (-i) • J_z`. -/
noncomputable def spinSU2Gen3 (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := (-Complex.I) • spinDiagMat N

/-- Definitional unfolding of `spinSU2Gen3`. -/
theorem spinSU2Gen3_def (N : ℕ) : spinSU2Gen3 N = (-Complex.I) • spinDiagMat N := by rfl

private lemma spinRaiseMat_trace_zero (N : ℕ) : (spinRaiseMat N).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, spinRaiseMat_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by simp

private lemma spinLowerMat_trace_zero (N : ℕ) : (spinLowerMat N).trace = 0 := by
  rw [spinLowerMat_def, Matrix.trace_conjTranspose, spinRaiseMat_trace_zero, star_zero]

private lemma spinDiagMat_trace_zero (N : ℕ) : (spinDiagMat N).trace = 0 := by
  simp only [spinDiagMat_def, Matrix.trace_diagonal]
  have hreal : ∑ j : Fin N, ((N - 1 : ℝ) / 2 - (j.1 : ℝ)) = 0 := by
    have hrev : ∑ j : Fin N, ((N - 1 : ℝ) / 2 - (j.1 : ℝ)) =
        ∑ j : Fin N, ((N - 1 : ℝ) / 2 - ((Fin.rev j).1 : ℝ)) :=
      (Equiv.sum_comp Fin.revPerm fun j : Fin N ↦ (N - 1 : ℝ) / 2 - (j.1 : ℝ)).symm
    have hneg : ∑ j : Fin N, ((N - 1 : ℝ) / 2 - ((Fin.rev j).1 : ℝ)) =
        -∑ j : Fin N, ((N - 1 : ℝ) / 2 - (j.1 : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt : j.1 + 1 ≤ N := j.isLt
      rw [Fin.val_rev, Nat.cast_sub hlt, Nat.cast_add, Nat.cast_one]; ring
    linarith
  simpa using congrArg Complex.ofReal hreal

private lemma spinDiagMat_conjTranspose (N : ℕ) : (spinDiagMat N)ᴴ = spinDiagMat N := by
  ext i j; simp only [Matrix.conjTranspose_apply, spinDiagMat_apply]
  by_cases h : i = j <;> simp [h, Ne.symm]

/-- All three spin-$(N-1)/2$ generators `X₁, X₂, X₃` belong to `su(N)`. -/
theorem spinSU2Gen_mem_su (N : ℕ) :
    spinSU2Gen1 N ∈ LieAlgebra.Unitary.su (Fin N) ∧
      spinSU2Gen2 N ∈ LieAlgebra.Unitary.su (Fin N) ∧
      spinSU2Gen3 N ∈ LieAlgebra.Unitary.su (Fin N) := by
  simp only [LieAlgebra.Unitary.mem_su]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [spinSU2Gen1_def, spinLowerMat_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm (spinRaiseMat N)ᴴ, ← neg_smul]
    ext i j; simp [star_div₀]; ring
  · rw [spinSU2Gen1_def, Matrix.trace_smul, Matrix.trace_add, spinRaiseMat_trace_zero,
      spinLowerMat_trace_zero, add_zero, smul_zero]
  · rw [spinSU2Gen2_def, spinLowerMat_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, ← neg_sub (spinRaiseMat N) (spinRaiseMat N)ᴴ, smul_neg]
    ext i j; simp [star_div₀]
  · rw [spinSU2Gen2_def, Matrix.trace_smul, Matrix.trace_sub, spinRaiseMat_trace_zero,
      spinLowerMat_trace_zero, sub_zero, smul_zero]
  · rw [spinSU2Gen3_def, Matrix.conjTranspose_smul, spinDiagMat_conjTranspose, ← neg_smul]
    simp
  · rw [spinSU2Gen3_def, Matrix.trace_smul, spinDiagMat_trace_zero, smul_zero]

private lemma spinLadderWeight_sq_diff {N : ℕ} (k : Fin N) :
    ((spinLadderWeight N k.1) ^ 2 -
      if 0 < k.1 then (spinLadderWeight N (k.1 - 1)) ^ 2 else 0) =
      2 * ((N - 1 : ℝ) / 2 - (k.1 : ℝ)) := by
  rw [spinLadderWeight_sq]
  have hkN : k.1 < N := k.isLt
  have h1 : 1 ≤ N := by omega
  have hle : k.1 ≤ N - 1 := by omega
  by_cases hk0 : 0 < k.1
  · simp only [hk0, ↓reduceIte, spinLadderWeight_sq]
    rw [show N - 1 - (k.1 - 1) = N - k.1 by omega, show k.1 - 1 + 1 = k.1 by omega,
      Nat.cast_sub hle, Nat.cast_sub hkN.le, Nat.cast_sub h1]
    push_cast; ring
  · have hk0' : k.1 = 0 := by omega
    simp only [hk0, ↓reduceIte]
    rw [hk0', zero_add, Nat.sub_zero, Nat.cast_one, Nat.cast_sub h1, Nat.cast_zero]; ring

private lemma spinRaiseMat_mul_spinLowerMat_apply (N : ℕ) (i j : Fin N) :
    (spinRaiseMat N * spinLowerMat N) i j =
      if i = j then ((spinLadderWeight N i.1 ^ 2 : ℝ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.1 + 1 < N
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · simp only [spinRaiseMat_apply, spinLowerMat_apply, ↓reduceIte]
        rw [← Complex.ofReal_mul, ← sq]
      · intro k _ hkne; rw [spinRaiseMat_apply]
        simp only [show k.1 ≠ i.1 + 1 from fun h ↦ hkne (Fin.ext h), ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [spinRaiseMat_apply]; simp only [show k.1 ≠ i.1 + 1 by omega, ↓reduceIte, zero_mul]]
      simp [spinLadderWeight_def, show i.1 = N - 1 by omega]
  · rw [Finset.sum_eq_zero fun k _ ↦ ?_]; · simp [hij]
    rw [spinRaiseMat_apply, spinLowerMat_apply]
    split_ifs with h1 h2
    · exfalso; exact hij (Fin.ext (by omega))
    · simp
    · simp
    · simp

private lemma spinLowerMat_mul_spinRaiseMat_apply (N : ℕ) (i j : Fin N) :
    (spinLowerMat N * spinRaiseMat N) i j =
      if i = j then
        (if 0 < i.1 then ((spinLadderWeight N (i.1 - 1) ^ 2 : ℝ) : ℂ) else 0)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : 0 < i.1
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have hk1 : (⟨i.1 - 1, by omega⟩ : Fin N).1 + 1 = i.1 := by dsimp; omega
        rw [spinLowerMat_apply, spinRaiseMat_apply]
        simp only [hk1, hi, ↓reduceIte]; rw [← Complex.ofReal_mul, ← sq]
      · intro k _ hkne; rw [spinLowerMat_apply]
        simp only [show i.1 ≠ k.1 + 1 from fun h ↦ hkne (Fin.ext (by dsimp; omega)),
          ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [spinLowerMat_apply]; simp only [show i.1 ≠ k.1 + 1 by omega, ↓reduceIte, zero_mul]]
      simp [hi]
  · rw [Finset.sum_eq_zero fun k _ ↦ ?_]; · simp [hij]
    rw [spinLowerMat_apply, spinRaiseMat_apply]
    split_ifs with h1 h2
    · exfalso; exact hij (Fin.ext (by omega))
    · simp
    · simp
    · simp

private lemma bracket_spinRaiseMat_spinLowerMat (N : ℕ) :
    ⁅spinRaiseMat N, spinLowerMat N⁆ = (2 : ℂ) • spinDiagMat N := by
  ext i j
  change (spinRaiseMat N * spinLowerMat N - spinLowerMat N * spinRaiseMat N) i j =
    ((2 : ℂ) • spinDiagMat N) i j
  rw [Matrix.sub_apply, spinRaiseMat_mul_spinLowerMat_apply, spinLowerMat_mul_spinRaiseMat_apply,
    Matrix.smul_apply, spinDiagMat_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; have hdiff := congrArg Complex.ofReal (spinLadderWeight_sq_diff i)
    simp only [↓reduceIte]
    split_ifs at hdiff ⊢ <;> push_cast at hdiff ⊢ <;> linear_combination hdiff
  · simp [hij]

private lemma bracket_spinDiagMat_spinRaiseMat (N : ℕ) :
    ⁅spinDiagMat N, spinRaiseMat N⁆ = spinRaiseMat N := by
  ext i j
  change (spinDiagMat N * spinRaiseMat N - spinRaiseMat N * spinDiagMat N) i j = spinRaiseMat N i j
  rw [Matrix.sub_apply, spinDiagMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
    spinRaiseMat_apply]
  by_cases hij : j.1 = i.1 + 1
  · simp only [eq_true hij, ↓reduceIte]
    have hsub : (((N - 1 : ℝ) / 2 - (i.1 : ℝ) : ℝ) : ℂ) -
        (((N - 1 : ℝ) / 2 - (j.1 : ℝ) : ℝ) : ℂ) = 1 := by rw [hij]; push_cast; ring
    linear_combination (spinLadderWeight N i.1 : ℂ) * hsub
  · simp [hij]

private lemma bracket_spinDiagMat_spinLowerMat (N : ℕ) :
    ⁅spinDiagMat N, spinLowerMat N⁆ = -spinLowerMat N := by
  have h := congrArg Matrix.conjTranspose (bracket_spinDiagMat_spinRaiseMat N)
  have h1 : (⁅spinDiagMat N, spinRaiseMat N⁆)ᴴ = -⁅spinDiagMat N, spinLowerMat N⁆ := by
    change (spinDiagMat N * spinRaiseMat N - spinRaiseMat N * spinDiagMat N)ᴴ =
      -(spinDiagMat N * spinLowerMat N - spinLowerMat N * spinDiagMat N)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      spinDiagMat_conjTranspose, ← spinLowerMat_def]; noncomm_ring
  rw [h1] at h
  calc ⁅spinDiagMat N, spinLowerMat N⁆ = -(-⁅spinDiagMat N, spinLowerMat N⁆) := (neg_neg _).symm
    _ = -spinLowerMat N := by rw [h]; rfl

private lemma lie_skew_mat {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : ⁅A, B⁆ = -⁅B, A⁆ := by
  change A * B - B * A = -(B * A - A * B); noncomm_ring

private lemma bracket_smul_smul (c d : ℂ) {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    ⁅c • A, d • B⁆ = (c * d) • ⁅A, B⁆ := by
  change (c • A) * (d • B) - (d • B) * (c • A) = (c * d) • (A * B - B * A)
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_comm d c, ← smul_sub]

/-- Explicit `su(2)` Lie-bracket relations `[X₁, X₂] = X₃`, `[X₂, X₃] = X₁`, `[X₃, X₁] = X₂`. -/
theorem spinSU2Gen_bracket (N : ℕ) :
    ⁅spinSU2Gen1 N, spinSU2Gen2 N⁆ = spinSU2Gen3 N ∧
      ⁅spinSU2Gen2 N, spinSU2Gen3 N⁆ = spinSU2Gen1 N ∧
      ⁅spinSU2Gen3 N, spinSU2Gen1 N⁆ = spinSU2Gen2 N := by
  refine ⟨?_, ?_, ?_⟩
  · rw [spinSU2Gen1_def, spinSU2Gen2_def, spinSU2Gen3_def, bracket_smul_smul,
      add_lie, lie_sub, lie_sub, lie_self, lie_self, sub_zero, zero_sub,
      lie_skew_mat (spinLowerMat N) (spinRaiseMat N),
      show -⁅spinRaiseMat N, spinLowerMat N⁆ + -⁅spinRaiseMat N, spinLowerMat N⁆ =
        (-2 : ℂ) • ⁅spinRaiseMat N, spinLowerMat N⁆ by module,
      bracket_spinRaiseMat_spinLowerMat, smul_smul, smul_smul]
    congr 1; ring
  · rw [spinSU2Gen2_def, spinSU2Gen3_def, spinSU2Gen1_def, bracket_smul_smul, sub_lie,
      lie_skew_mat (spinRaiseMat N) (spinDiagMat N),
      lie_skew_mat (spinLowerMat N) (spinDiagMat N),
      bracket_spinDiagMat_spinRaiseMat, bracket_spinDiagMat_spinLowerMat,
      show -spinRaiseMat N - -(-spinLowerMat N) = (-1 : ℂ) • (spinRaiseMat N + spinLowerMat N) by
        module, smul_smul]
    congr 1; ring
  · rw [spinSU2Gen3_def, spinSU2Gen1_def, spinSU2Gen2_def, bracket_smul_smul, lie_add,
      bracket_spinDiagMat_spinRaiseMat, bracket_spinDiagMat_spinLowerMat, ← sub_eq_add_neg]
    congr 1
    calc (-Complex.I) * (-Complex.I / 2) = (Complex.I * Complex.I) / 2 := by ring
      _ = -1 / 2 := by rw [Complex.I_mul_I]

section BarotropicCalculus

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

private noncomputable def traceComplexCLM {n : Type*} [Fintype n] : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := Matrix.trace, map_add' := Matrix.trace_add
       map_smul' := fun r A ↦ by
         change (r • A).trace = r • A.trace; simp [Matrix.trace, Finset.smul_sum] } :
      Matrix n n ℂ →ₗ[ℝ] ℂ)

/-- Hoppe--Zeitlin discrete Laplacian `Δ̂(W) = [X₁, [X₁, W]] + [X₂, [X₂, W]] + [X₃, [X₃, W]]`. -/
noncomputable def hoppeLaplacian (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦
        ⁅spinSU2Gen1 N, ⁅spinSU2Gen1 N, W⁆⁆ + ⁅spinSU2Gen2 N, ⁅spinSU2Gen2 N, W⁆⁆ +
          ⁅spinSU2Gen3 N, ⁅spinSU2Gen3 N, W⁆⁆
      map_add' := fun U V ↦ by simp only [lie_add]; abel
      map_smul' := fun r W ↦ by
        have hbr : ∀ A B : Matrix (Fin N) (Fin N) ℂ, ⁅A, B⁆ = A * B - B * A := fun _ _ ↦ rfl
        have hsm : ∀ A X : Matrix (Fin N) (Fin N) ℂ, ⁅A, r • X⁆ = r • ⁅A, X⁆ := fun A X ↦ by
          rw [hbr, hbr, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        simp only [hsm, smul_add, RingHom.id_apply] }

/-- Evaluation formula for `hoppeLaplacian`. -/
@[simp, grind =]
theorem hoppeLaplacian_apply (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    hoppeLaplacian N W =
      ⁅spinSU2Gen1 N, ⁅spinSU2Gen1 N, W⁆⁆ + ⁅spinSU2Gen2 N, ⁅spinSU2Gen2 N, W⁆⁆ +
        ⁅spinSU2Gen3 N, ⁅spinSU2Gen3 N, W⁆⁆ := by rfl

private lemma frobeniusRealInner_double_lie_of_mem_su {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A ∈ LieAlgebra.Unitary.su (Fin N)) (U V : Matrix (Fin N) (Fin N) ℂ) :
    inner ℝ ⁅A, ⁅A, U⁆⁆ V = -inner ℝ ⁅A, U⁆ ⁅A, V⁆ := by
  rw [Matrix.frobeniusRealInner_lie_left,
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hA, neg_lie, inner_neg_right]

private lemma frobeniusRealInner_double_lie_symm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A ∈ LieAlgebra.Unitary.su (Fin N)) (U V : Matrix (Fin N) (Fin N) ℂ) :
    inner ℝ ⁅A, ⁅A, U⁆⁆ V = inner ℝ U ⁅A, ⁅A, V⁆⁆ := by
  rw [frobeniusRealInner_double_lie_of_mem_su hA U V]; nth_rw 1 [real_inner_comm]
  rw [← frobeniusRealInner_double_lie_of_mem_su hA V U, real_inner_comm]

/-- `hoppeLaplacian N` is self-adjoint wrt the real Frobenius inner product. -/
theorem frobeniusRealInner_hoppeLaplacian_symm (N : ℕ) (U V : Matrix (Fin N) (Fin N) ℂ) :
    inner ℝ (hoppeLaplacian N U) V = inner ℝ U (hoppeLaplacian N V) := by
  obtain ⟨h1, h2, h3⟩ := spinSU2Gen_mem_su N
  rw [hoppeLaplacian_apply, hoppeLaplacian_apply, inner_add_left, inner_add_left,
    inner_add_right, inner_add_right, frobeniusRealInner_double_lie_symm h1 U V,
    frobeniusRealInner_double_lie_symm h2 U V, frobeniusRealInner_double_lie_symm h3 U V]

/-- Dirichlet energy identity for `hoppeLaplacian`. -/
theorem frobeniusRealInner_hoppeLaplacian_self_eq (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    inner ℝ (hoppeLaplacian N W) W =
      -(‖⁅spinSU2Gen1 N, W⁆‖ ^ 2 + ‖⁅spinSU2Gen2 N, W⁆‖ ^ 2 + ‖⁅spinSU2Gen3 N, W⁆‖ ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := spinSU2Gen_mem_su N
  rw [hoppeLaplacian_apply, inner_add_left, inner_add_left,
    frobeniusRealInner_double_lie_of_mem_su h1 W W,
    frobeniusRealInner_double_lie_of_mem_su h2 W W,
    frobeniusRealInner_double_lie_of_mem_su h3 W W,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- `hoppeLaplacian N` is negative semidefinite wrt the real Frobenius inner product. -/
theorem frobeniusRealInner_hoppeLaplacian_self_nonpos (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    inner ℝ (hoppeLaplacian N W) W ≤ 0 := by
  rw [frobeniusRealInner_hoppeLaplacian_self_eq]
  linarith [sq_nonneg ‖⁅spinSU2Gen1 N, W⁆‖, sq_nonneg ‖⁅spinSU2Gen2 N, W⁆‖,
    sq_nonneg ‖⁅spinSU2Gen3 N, W⁆‖]

/-- `hoppeLaplacian N` maps `su(N)` into `su(N)`. -/
theorem hoppeLaplacian_mem_su {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ LieAlgebra.Unitary.su (Fin N)) :
    hoppeLaplacian N W ∈ LieAlgebra.Unitary.su (Fin N) := by
  obtain ⟨h1, h2, h3⟩ := spinSU2Gen_mem_su N
  rw [hoppeLaplacian_apply]
  exact ((LieAlgebra.Unitary.su (Fin N)).add_mem
    ((LieAlgebra.Unitary.su (Fin N)).add_mem
      ((LieAlgebra.Unitary.su (Fin N)).lie_mem h1 ((LieAlgebra.Unitary.su (Fin N)).lie_mem h1 hW))
      ((LieAlgebra.Unitary.su (Fin N)).lie_mem h2 ((LieAlgebra.Unitary.su (Fin N)).lie_mem h2 hW)))
    ((LieAlgebra.Unitary.su (Fin N)).lie_mem h3 ((LieAlgebra.Unitary.su (Fin N)).lie_mem h3 hW)))

/-- `hoppeLaplacian N W` always lies in `sl(N, ℂ)`. -/
theorem hoppeLaplacian_mem_sl (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    hoppeLaplacian N W ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ := by
  change (hoppeLaplacian N W).trace = 0
  have htr : ∀ A B : Matrix (Fin N) (Fin N) ℂ, ⁅A, B⁆.trace = 0 := fun A B ↦ by
    change (A * B - B * A).trace = 0; rw [Matrix.trace_sub, Matrix.trace_mul_comm B A, sub_self]
  rw [hoppeLaplacian_apply, Matrix.trace_add, Matrix.trace_add, htr, htr, htr, add_zero, add_zero]

/-- **Schur irreducibility of spin `(N - 1) / 2`**: commuting with `X₁, X₂, X₃` forces `W = c • 1`.
-/
theorem eq_smul_one_of_commute_spinSU2Gen {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (h1 : ⁅spinSU2Gen1 N, W⁆ = 0) (h2 : ⁅spinSU2Gen2 N, W⁆ = 0) (h3 : ⁅spinSU2Gen3 N, W⁆ = 0) :
    ∃ c : ℂ, W = c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  by_cases hN : N = 0
  · subst hN; exact ⟨0, by ext i; exact i.elim0⟩
  · have hJz_eq : spinDiagMat N = Complex.I • spinSU2Gen3 N := by
      rw [spinSU2Gen3_def, smul_smul]; simp
    have hJp_eq : spinRaiseMat N = Complex.I • spinSU2Gen1 N - spinSU2Gen2 N := by
      rw [spinSU2Gen1_def, spinSU2Gen2_def]; ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, spinRaiseMat_apply,
        spinLowerMat_apply, smul_eq_mul]
      split_ifs with h12 h21
      · exfalso; omega
      · ring_nf; simp [Complex.I_sq]; ring
      · ring_nf; simp [Complex.I_sq]
      · ring
    have hJz_comm : spinDiagMat N * W = W * spinDiagMat N := by
      rw [hJz_eq, Matrix.smul_mul, Matrix.mul_smul, sub_eq_zero.mp h3]
    have hJp_comm : spinRaiseMat N * W = W * spinRaiseMat N := by
      rw [hJp_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        sub_eq_zero.mp h1, sub_eq_zero.mp h2]
    have hdiag : ∀ i j : Fin N, i ≠ j → W i j = 0 := fun i j hij ↦ by
      have hij_entry := congrFun (congrFun hJz_comm i) j
      rw [spinDiagMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij_entry
      have hdiff : (((N - 1 : ℝ) / 2 - (i.1 : ℝ) : ℝ) : ℂ) -
          (((N - 1 : ℝ) / 2 - (j.1 : ℝ) : ℝ) : ℂ) ≠ 0 := fun hz ↦ hij <| Fin.ext <| by
        have hre := congrArg Complex.re hz
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
        exact Nat.cast_injective (by linarith : (i.1 : ℝ) = (j.1 : ℝ))
      exact (mul_eq_zero.mp (by linear_combination hij_entry)).resolve_left hdiff
    have hstep : ∀ k : ℕ, (hk : k + 1 < N) →
        W ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ = W ⟨k, by omega⟩ ⟨k, by omega⟩ := fun k hk ↦ by
      let i : Fin N := ⟨k, by omega⟩; let j : Fin N := ⟨k + 1, hk⟩
      have hij_entry := congrFun (congrFun hJp_comm i) j
      rw [Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_single j (fun t _ ht ↦ by simp [hdiag t j ht])
          (fun hj ↦ absurd (Finset.mem_univ j) hj),
        Finset.sum_eq_single i (fun t _ ht ↦ by simp [hdiag i t ht.symm])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hij_entry
      have hJp_ij : spinRaiseMat N i j = (spinLadderWeight N k : ℂ) := by
        simp [spinRaiseMat_apply, i, j]
      rw [hJp_ij] at hij_entry
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (spinLadderWeight_pos hk).ne')
        (by linear_combination hij_entry)
    let z0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    have hdiag_const : ∀ k : ℕ, ∀ hk : k < N, W ⟨k, hk⟩ ⟨k, hk⟩ = W z0 z0 := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; exact (hstep k hk).trans (ih (by omega))
    refine ⟨W z0 z0, ?_⟩
    ext i j; by_cases hij : i = j
    · subst hij; simpa using hdiag_const i.1 i.isLt
    · simp [hdiag i j hij, Matrix.one_apply_ne hij]

private lemma brackets_eq_zero_of_inner_hoppeLaplacian_eq_zero {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (h0 : inner ℝ (hoppeLaplacian N W) W = 0) :
    ⁅spinSU2Gen1 N, W⁆ = 0 ∧ ⁅spinSU2Gen2 N, W⁆ = 0 ∧ ⁅spinSU2Gen3 N, W⁆ = 0 := by
  rw [frobeniusRealInner_hoppeLaplacian_self_eq] at h0
  have hn1 : ‖⁅spinSU2Gen1 N, W⁆‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖⁅spinSU2Gen1 N, W⁆‖, sq_nonneg ‖⁅spinSU2Gen2 N, W⁆‖,
      sq_nonneg ‖⁅spinSU2Gen3 N, W⁆‖]
  have hn2 : ‖⁅spinSU2Gen2 N, W⁆‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖⁅spinSU2Gen1 N, W⁆‖, sq_nonneg ‖⁅spinSU2Gen2 N, W⁆‖,
      sq_nonneg ‖⁅spinSU2Gen3 N, W⁆‖]
  have hn3 : ‖⁅spinSU2Gen3 N, W⁆‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖⁅spinSU2Gen1 N, W⁆‖, sq_nonneg ‖⁅spinSU2Gen2 N, W⁆‖,
      sq_nonneg ‖⁅spinSU2Gen3 N, W⁆‖]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hn1), norm_eq_zero.mp (sq_eq_zero_iff.mp hn2),
    norm_eq_zero.mp (sq_eq_zero_iff.mp hn3)⟩

/-- On `su(N)`, the kernel of `hoppeLaplacian N` is trivial. -/
theorem hoppeLaplacian_eq_zero_iff_of_mem_su {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ LieAlgebra.Unitary.su (Fin N)) : hoppeLaplacian N W = 0 ↔ W = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩
  by_cases hN : N = 0
  · subst hN; ext i; exact i.elim0
  · obtain ⟨b1, b2, b3⟩ := brackets_eq_zero_of_inner_hoppeLaplacian_eq_zero
      (by rw [h0, inner_zero_left])
    obtain ⟨c, rfl⟩ := eq_smul_one_of_commute_spinSU2Gen b1 b2 b3
    have htr := LieAlgebra.Unitary.trace_eq_zero_of_mem_su hW
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin] at htr
    rw [(mul_eq_zero.mp htr).resolve_right (Nat.cast_ne_zero.mpr hN), zero_smul]

/-- Strict negative definiteness of `hoppeLaplacian N` on `su(N) \ {0}`. -/
theorem frobeniusRealInner_hoppeLaplacian_self_neg {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ LieAlgebra.Unitary.su (Fin N)) (hWne : W ≠ 0) :
    inner ℝ (hoppeLaplacian N W) W < 0 := by
  refine lt_of_le_of_ne (frobeniusRealInner_hoppeLaplacian_self_nonpos N W) fun heq ↦ hWne ?_
  obtain ⟨b1, b2, b3⟩ := brackets_eq_zero_of_inner_hoppeLaplacian_eq_zero heq
  exact (hoppeLaplacian_eq_zero_iff_of_mem_su hW).mp (by
    rw [hoppeLaplacian_apply, b1, b2, b3, lie_zero, lie_zero, lie_zero, add_zero, add_zero])

/-- `ℝ`-linear automorphism induced by `hoppeLaplacian N` on `su(N)`. -/
noncomputable def hoppeLaplacianSuEquiv (N : ℕ) :
    LieAlgebra.Unitary.su (Fin N) ≃ₗ[ℝ] LieAlgebra.Unitary.su (Fin N) :=
  LinearEquiv.ofInjectiveEndo
    { toFun := fun W ↦ ⟨hoppeLaplacian N W.1, hoppeLaplacian_mem_su W.2⟩
      map_add' := fun U V ↦ Subtype.ext ((hoppeLaplacian N).map_add U.1 V.1)
      map_smul' := fun r U ↦ Subtype.ext ((hoppeLaplacian N).map_smul r U.1) }
    (by
      rw [injective_iff_map_eq_zero]; intro W hW
      exact Subtype.ext ((hoppeLaplacian_eq_zero_iff_of_mem_su W.2).mp (congrArg Subtype.val hW)))

/-- Continuous `ℝ`-linear inverse of `hoppeLaplacian N` on `su(N)`, extended to `M_N(ℂ)` via
`Matrix.frobeniusProj (su (Fin N))`. -/
noncomputable def hoppeLaplacianInvCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦
        (((hoppeLaplacianSuEquiv N).symm
          ⟨Matrix.frobeniusProj (LieAlgebra.Unitary.su (Fin N)) W,
            Matrix.frobeniusProj_mem _ W⟩ : LieAlgebra.Unitary.su (Fin N)) :
          Matrix (Fin N) (Fin N) ℂ)
      map_add' := fun U V ↦ by
        have hp : (⟨Matrix.frobeniusProj (LieAlgebra.Unitary.su (Fin N)) (U + V),
            Matrix.frobeniusProj_mem _ _⟩ : LieAlgebra.Unitary.su (Fin N)) =
          ⟨Matrix.frobeniusProj (LieAlgebra.Unitary.su (Fin N)) U,
            Matrix.frobeniusProj_mem _ _⟩ +
          ⟨Matrix.frobeniusProj (LieAlgebra.Unitary.su (Fin N)) V,
            Matrix.frobeniusProj_mem _ _⟩ := Subtype.ext (Matrix.frobeniusProj_add _ U V)
        rw [hp, map_add]; rfl
      map_smul' := fun r U ↦ by
        have hp : (⟨Matrix.frobeniusProj (LieAlgebra.Unitary.su (Fin N)) (r • U),
            Matrix.frobeniusProj_mem _ _⟩ : LieAlgebra.Unitary.su (Fin N)) =
          r • ⟨Matrix.frobeniusProj (LieAlgebra.Unitary.su (Fin N)) U,
            Matrix.frobeniusProj_mem _ _⟩ := Subtype.ext (Matrix.frobeniusProj_smul _ r U)
        rw [hp, map_smul]; rfl }

/-- Evaluation formula for `hoppeLaplacianInvCLM`. -/
@[simp]
theorem hoppeLaplacianInvCLM_apply (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    hoppeLaplacianInvCLM N W =
      (((hoppeLaplacianSuEquiv N).symm
        ⟨Matrix.frobeniusProj (LieAlgebra.Unitary.su (Fin N)) W,
          Matrix.frobeniusProj_mem _ W⟩ : LieAlgebra.Unitary.su (Fin N)) :
        Matrix (Fin N) (Fin N) ℂ) := by rfl

/-- `hoppeLaplacianInvCLM N W` always lies in `su(N)`. -/
theorem hoppeLaplacianInvCLM_mem_su (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    hoppeLaplacianInvCLM N W ∈ LieAlgebra.Unitary.su (Fin N) := by
  rw [hoppeLaplacianInvCLM_apply]; exact Subtype.prop _

private lemma hoppeLaplacian_hoppeLaplacianInvCLM_eq_proj (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    hoppeLaplacian N (hoppeLaplacianInvCLM N W) =
      Matrix.frobeniusProj (LieAlgebra.Unitary.su (Fin N)) W :=
  congrArg Subtype.val ((hoppeLaplacianSuEquiv N).apply_symm_apply
    ⟨Matrix.frobeniusProj (LieAlgebra.Unitary.su (Fin N)) W, Matrix.frobeniusProj_mem _ W⟩)

/-- Left-inverse property of `hoppeLaplacianInvCLM N` on `su(N)`. -/
theorem hoppeLaplacianInvCLM_hoppeLaplacian {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ LieAlgebra.Unitary.su (Fin N)) : hoppeLaplacianInvCLM N (hoppeLaplacian N W) = W := by
  rw [hoppeLaplacianInvCLM_apply]
  have hp : (⟨Matrix.frobeniusProj (LieAlgebra.Unitary.su (Fin N)) (hoppeLaplacian N W),
      Matrix.frobeniusProj_mem _ _⟩ : LieAlgebra.Unitary.su (Fin N)) =
      (hoppeLaplacianSuEquiv N) ⟨W, hW⟩ :=
    Subtype.ext ((Matrix.frobeniusProj_eq_self_iff _).mpr (hoppeLaplacian_mem_su hW))
  rw [hp, (hoppeLaplacianSuEquiv N).symm_apply_apply]

/-- Right-inverse property of `hoppeLaplacianInvCLM N` on `su(N)`. -/
theorem hoppeLaplacian_hoppeLaplacianInvCLM {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ LieAlgebra.Unitary.su (Fin N)) : hoppeLaplacian N (hoppeLaplacianInvCLM N W) = W := by
  rw [hoppeLaplacian_hoppeLaplacianInvCLM_eq_proj, (Matrix.frobeniusProj_eq_self_iff _).mpr hW]

private lemma frobeniusRealInner_hoppeLaplacianInvCLM_left_eq (N : ℕ)
    (U V : Matrix (Fin N) (Fin N) ℂ) :
    inner ℝ (hoppeLaplacianInvCLM N U) V =
      inner ℝ (hoppeLaplacianInvCLM N U) (hoppeLaplacian N (hoppeLaplacianInvCLM N V)) := by
  calc inner ℝ (hoppeLaplacianInvCLM N U) V
      = inner ℝ (Matrix.frobeniusProj (LieAlgebra.Unitary.su (Fin N))
          (hoppeLaplacianInvCLM N U)) V := by
        rw [(Matrix.frobeniusProj_eq_self_iff _).mpr (hoppeLaplacianInvCLM_mem_su N U)]
    _ = inner ℝ (hoppeLaplacianInvCLM N U)
          (Matrix.frobeniusProj (LieAlgebra.Unitary.su (Fin N)) V) :=
        Matrix.frobeniusRealInner_frobeniusProj_left _ _ _
    _ = inner ℝ (hoppeLaplacianInvCLM N U) (hoppeLaplacian N (hoppeLaplacianInvCLM N V)) := by
        rw [hoppeLaplacian_hoppeLaplacianInvCLM_eq_proj]

/-- `hoppeLaplacianInvCLM N` is self-adjoint on `M_N(ℂ)` wrt the real Frobenius inner product. -/
theorem frobeniusRealInner_hoppeLaplacianInvCLM_symm (N : ℕ) (U V : Matrix (Fin N) (Fin N) ℂ) :
    inner ℝ (hoppeLaplacianInvCLM N U) V = inner ℝ U (hoppeLaplacianInvCLM N V) := by
  rw [frobeniusRealInner_hoppeLaplacianInvCLM_left_eq, ← frobeniusRealInner_hoppeLaplacian_symm]
  nth_rw 1 [real_inner_comm]; nth_rw 2 [real_inner_comm]
  rw [← frobeniusRealInner_hoppeLaplacianInvCLM_left_eq]

/-- `hoppeLaplacianInvCLM N` is negative semidefinite on `M_N(ℂ)`. -/
theorem frobeniusRealInner_hoppeLaplacianInvCLM_self_nonpos (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    inner ℝ (hoppeLaplacianInvCLM N W) W ≤ 0 := by
  rw [frobeniusRealInner_hoppeLaplacianInvCLM_left_eq, real_inner_comm]
  exact frobeniusRealInner_hoppeLaplacian_self_nonpos N _

/-- `hoppeLaplacianInvCLM N` is strictly negative definite on `su(N) \ {0}`. -/
theorem frobeniusRealInner_hoppeLaplacianInvCLM_self_neg {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ LieAlgebra.Unitary.su (Fin N)) (hWne : W ≠ 0) :
    inner ℝ (hoppeLaplacianInvCLM N W) W < 0 := by
  have hinv_ne : hoppeLaplacianInvCLM N W ≠ 0 := fun h0 ↦ hWne <| by
    have happ := hoppeLaplacian_hoppeLaplacianInvCLM hW; rw [h0, map_zero] at happ; exact happ.symm
  rw [frobeniusRealInner_hoppeLaplacianInvCLM_left_eq, real_inner_comm]
  exact frobeniusRealInner_hoppeLaplacian_self_neg (hoppeLaplacianInvCLM_mem_su N W) hinv_ne

/-- Barotropic vorticity stream-function generator `B(W) = N^(3/2) • Δ̂⁻¹ W` (`numerics.tex:124`).
-/
noncomputable def barotropicB (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((N : ℝ) ^ (3 / 2 : ℝ)) • hoppeLaplacianInvCLM N W

/-- Definitional unfolding of `barotropicB`. -/
theorem barotropicB_def (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    barotropicB N W = ((N : ℝ) ^ (3 / 2 : ℝ)) • hoppeLaplacianInvCLM N W := by rfl

/-- `barotropicB N W` always lies in `su(N)`. -/
theorem barotropicB_mem_su (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    barotropicB N W ∈ LieAlgebra.Unitary.su (Fin N) :=
  (LieAlgebra.Unitary.su (Fin N)).smul_mem _ (hoppeLaplacianInvCLM_mem_su N W)

/-- `barotropicB N W` always lies in `sl(N, ℂ)`. -/
theorem barotropicB_mem_sl (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    barotropicB N W ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ :=
  LieAlgebra.Unitary.trace_eq_zero_of_mem_su (barotropicB_mem_su N W)

/-- `(-barotropicB N W)ᴴ = barotropicB N W`. -/
theorem conjTranspose_neg_barotropicB (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    (-barotropicB N W)ᴴ = barotropicB N W := by
  rw [Matrix.conjTranspose_neg,
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su (barotropicB_mem_su N W), neg_neg]

/-- Kinetic energy Hamiltonian `H(W) = -(N^(3/2) / 2) * ⟪Δ̂⁻¹ W, W⟫_ℝ`. -/
noncomputable def barotropicHamiltonian (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  -((N : ℝ) ^ (3 / 2 : ℝ) / 2) * inner ℝ (hoppeLaplacianInvCLM N W) W

/-- Definitional unfolding of `barotropicHamiltonian`. -/
theorem barotropicHamiltonian_def (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    barotropicHamiltonian N W =
      -((N : ℝ) ^ (3 / 2 : ℝ) / 2) * inner ℝ (hoppeLaplacianInvCLM N W) W := by rfl

private noncomputable def barotropicGradCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  (-((N : ℝ) ^ (3 / 2 : ℝ))) • hoppeLaplacianInvCLM N

private lemma barotropicGradCLM_symm (N : ℕ) (U V : Matrix (Fin N) (Fin N) ℂ) :
    inner ℝ (barotropicGradCLM N U) V = inner ℝ U (barotropicGradCLM N V) := by
  change inner ℝ ((-((N : ℝ) ^ (3 / 2 : ℝ))) • hoppeLaplacianInvCLM N U) V =
    inner ℝ U ((-((N : ℝ) ^ (3 / 2 : ℝ))) • hoppeLaplacianInvCLM N V)
  rw [frobInnerSmulLeft, frobInnerSmulRight, frobeniusRealInner_hoppeLaplacianInvCLM_symm]

private lemma barotropicHamiltonian_eq_half_inner (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    barotropicHamiltonian N W = (1 / 2 : ℝ) * inner ℝ (barotropicGradCLM N W) W := by
  rw [barotropicHamiltonian_def]
  change -((N : ℝ) ^ (3 / 2 : ℝ) / 2) * inner ℝ (hoppeLaplacianInvCLM N W) W =
    (1 / 2 : ℝ) * inner ℝ ((-((N : ℝ) ^ (3 / 2 : ℝ))) • hoppeLaplacianInvCLM N W) W
  rw [frobInnerSmulLeft]; ring

/-- Exact Fréchet derivative of `barotropicHamiltonian N`. -/
theorem hasFDerivAt_barotropicHamiltonian (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    HasFDerivAt (barotropicHamiltonian N) (frobeniusRealDualCLM (-barotropicB N W)) W := by
  rw [show barotropicHamiltonian N = fun Y ↦ (1 / 2 : ℝ) * inner ℝ (barotropicGradCLM N Y) Y from
    funext (barotropicHamiltonian_eq_half_inner N)]
  refine (hasFDerivAt_quadraticForm (barotropicGradCLM N) (barotropicGradCLM_symm N) W).congr_fderiv
    ?_
  congr 1; change (-((N : ℝ) ^ (3 / 2 : ℝ))) • hoppeLaplacianInvCLM N W = -barotropicB N W
  rw [barotropicB_def, neg_smul]

/-- Exact Frobenius gradient of `barotropicHamiltonian N` at `W` is `-barotropicB N W`. -/
theorem hasGradientAt_barotropicHamiltonian (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    HasGradientAt (barotropicHamiltonian N) (-barotropicB N W) W := by
  rw [show barotropicHamiltonian N = fun Y ↦ (1 / 2 : ℝ) * inner ℝ (barotropicGradCLM N Y) Y from
    funext (barotropicHamiltonian_eq_half_inner N)]
  have hgrad := hasGradientAt_quadraticForm (barotropicGradCLM N) (barotropicGradCLM_symm N) W
  change HasGradientAt _ ((-((N : ℝ) ^ (3 / 2 : ℝ))) • hoppeLaplacianInvCLM N W) W at hgrad
  rwa [neg_smul, ← barotropicB_def] at hgrad

/-- Positivity of `barotropicHamiltonian N W` for every nonzero `W ∈ su(N)`. -/
theorem barotropicHamiltonian_pos {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ LieAlgebra.Unitary.su (Fin N)) (hWne : W ≠ 0) : 0 < barotropicHamiltonian N W := by
  have hN : 0 < N := by
    by_contra hN0; have h0 : N = 0 := by omega
    subst h0; exact hWne (by ext i; exact i.elim0)
  have hpow : 0 < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hneg := frobeniusRealInner_hoppeLaplacianInvCLM_self_neg hW hWne
  rw [barotropicHamiltonian_def]; nlinarith

/-- Continuous energy conservation along `W'(t) = [barotropicB N (W t), W t]`. -/
theorem hasDerivAt_barotropicHamiltonian_eq_zero {N : ℕ} {W : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {t : ℝ} (hW : HasDerivAt W ⁅barotropicB N (W t), W t⁆ t) :
    HasDerivAt (fun s ↦ barotropicHamiltonian N (W s)) 0 t := by
  refine ((hasFDerivAt_barotropicHamiltonian N (W t)).comp_hasDerivAt t hW).congr_deriv ?_
  rw [frobeniusRealDualCLM_apply,
    ← LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su (barotropicB_mem_su N (W t))]
  simpa using inner_lie_conjTranspose_self (barotropicB N (W t))ᴴ (W t)

/-- Continuous conservation of all Casimir trace powers `d/dt tr(W(t)^k) = 0` (`numerics.tex:137`).
-/
theorem hasDerivAt_barotropic_trace_pow_eq_zero {N : ℕ} {W : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {t : ℝ} (hW : HasDerivAt W ⁅barotropicB N (W t), W t⁆ t) (k : ℕ) :
    HasDerivAt (fun s ↦ (W s ^ k).trace) 0 t :=
  Matrix.hasDerivAt_trace_pow_eq_zero_of_bracket hW k

/-- Continuous conservation of discrete enstrophy `C_2 = tr(W^2)` (`numerics.tex:143`). -/
theorem hasDerivAt_barotropic_enstrophy_eq_zero {N : ℕ} {W : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {t : ℝ} (hW : HasDerivAt W ⁅barotropicB N (W t), W t⁆ t) :
    HasDerivAt (fun s ↦ (W s * W s).trace) 0 t := by
  simpa [pow_two] using hasDerivAt_barotropic_trace_pow_eq_zero hW 2

/-- Whenever `W ∈ su(N)`, `[barotropicB N W, W]` remains in `su(N)`. -/
theorem barotropic_bracket_mem_su {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ LieAlgebra.Unitary.su (Fin N)) :
    ⁅barotropicB N W, W⁆ ∈ LieAlgebra.Unitary.su (Fin N) :=
  (LieAlgebra.Unitary.su (Fin N)).lie_mem (barotropicB_mem_su N W) hW

/-- For every `W : M_N(ℂ)`, `[barotropicB N W, W]` lies in `sl(N, ℂ)`. -/
theorem barotropic_bracket_mem_sl (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    ⁅barotropicB N W, W⁆ ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ := by
  change (barotropicB N W * W - W * barotropicB N W).trace = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm W, sub_self]

/-- Global solutions to `W'(t) = [barotropicB N (W t), W t]` preserve `sl(N, ℂ)`. -/
theorem hasDerivAt_barotropic_mem_sl {N : ℕ} {W : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ s, HasDerivAt W ⁅barotropicB N (W s), W s⁆ s)
    {t₀ : ℝ} (ht₀ : W t₀ ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ) (t : ℝ) :
    W t ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ := by
  have htr_deriv : ∀ s, HasDerivAt (fun r ↦ (W r).trace) 0 s := fun s ↦ by
    have hcomp :=
      ((traceComplexCLM (n := Fin N)).hasFDerivAt.comp_hasDerivAt s (hW s)).congr_deriv rfl
    have h0 : traceComplexCLM (n := Fin N) ⁅barotropicB N (W s), W s⁆ = 0 :=
      barotropic_bracket_mem_sl N (W s)
    rwa [h0] at hcomp
  have hconst : (W t).trace = (W t₀).trace :=
    is_const_of_deriv_eq_zero (fun s ↦ (htr_deriv s).differentiableAt)
      (fun s ↦ (htr_deriv s).deriv) t t₀
  change (W t).trace = 0; have ht0 : (W t₀).trace = 0 := ht₀; rw [hconst, ht0]

/-- Global solutions to `W'(t) = [barotropicB N (W t), W t]` preserve `su(N)`. -/
theorem hasDerivAt_barotropic_mem_su {N : ℕ} {W : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ s, HasDerivAt W ⁅barotropicB N (W s), W s⁆ s)
    {t₀ : ℝ} (ht₀ : W t₀ ∈ LieAlgebra.Unitary.su (Fin N)) (t : ℝ) :
    W t ∈ LieAlgebra.Unitary.su (Fin N) := by
  rw [LieAlgebra.Unitary.mem_su]
  exact ⟨skewHermitian_const_along_flow (fun s ↦ barotropicB N (W s))
      (fun s ↦ LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su (barotropicB_mem_su N (W s)))
      hW (t₀ := t₀) (LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su ht₀) t,
    hasDerivAt_barotropic_mem_sl hW (LieAlgebra.Unitary.trace_eq_zero_of_mem_su ht₀) t⟩

/-- Explicit `3 × 3` vorticity witness `X₁ + i • diag(1, -2, 1)` combining dipole (`l = 1`) and
quadrupole (`l = 2`) modes in `su(3)`. -/
noncomputable def barotropicWitnessW0 : Matrix (Fin 3) (Fin 3) ℂ :=
  spinSU2Gen1 3 + Complex.I • Matrix.diagonal ![1, -2, 1]

/-- Definitional unfolding of `barotropicWitnessW0`. -/
theorem barotropicWitnessW0_def :
    barotropicWitnessW0 = spinSU2Gen1 3 + Complex.I • Matrix.diagonal ![1, -2, 1] := by rfl

private lemma hoppeLaplacian_spinSU2Gen1 (N : ℕ) :
    hoppeLaplacian N (spinSU2Gen1 N) = (-2 : ℝ) • spinSU2Gen1 N := by
  obtain ⟨hb12, hb23, hb31⟩ := spinSU2Gen_bracket N
  rw [hoppeLaplacian_apply, lie_self, lie_zero, zero_add,
    lie_skew_mat (spinSU2Gen2 N) (spinSU2Gen1 N), hb12, lie_neg, hb23,
    hb31, lie_skew_mat (spinSU2Gen3 N) (spinSU2Gen2 N), hb23, neg_add_eq_sub,
    show -spinSU2Gen1 N - spinSU2Gen1 N = (-2 : ℝ) • spinSU2Gen1 N by module]

private lemma hoppeLaplacian_quadrupole_three :
    let Y : Matrix (Fin 3) (Fin 3) ℂ := Complex.I • Matrix.diagonal ![1, -2, 1]
    hoppeLaplacian 3 Y = (-6 : ℝ) • Y := by
  intro Y
  have hcas : ∀ W : Matrix (Fin 3) (Fin 3) ℂ,
      ⁅spinSU2Gen1 3, ⁅spinSU2Gen1 3, W⁆⁆ + ⁅spinSU2Gen2 3, ⁅spinSU2Gen2 3, W⁆⁆ =
        (-1 / 2 : ℂ) • (⁅spinRaiseMat 3, ⁅spinLowerMat 3, W⁆⁆ +
          ⁅spinLowerMat 3, ⁅spinRaiseMat 3, W⁆⁆) := fun W ↦ by
    have hsm : ∀ (c : ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ), ⁅c • A, B⁆ = c • ⁅A, B⁆ :=
      fun _ _ _ ↦ by simp
    have hms : ∀ (c : ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ), ⁅A, c • B⁆ = c • ⁅A, B⁆ :=
      fun _ _ _ ↦ by simp
    rw [spinSU2Gen1_def, spinSU2Gen2_def]; simp_rw [hsm, hms, smul_smul]
    rw [show (-Complex.I / 2) * (-Complex.I / 2) = (-1 / 4 : ℂ) by
        calc (-Complex.I / 2) * (-Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
          _ = -1 / 4 := by rw [Complex.I_mul_I],
      show (-1 / 2 : ℂ) * (-1 / 2 : ℂ) = (1 / 4 : ℂ) by norm_num]
    simp only [add_lie, sub_lie, lie_add, lie_sub, smul_add, smul_sub]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h30 : ⁅spinSU2Gen3 3, Y⁆ = 0 := by
    ext i j; change (spinSU2Gen3 3 * Y - Y * spinSU2Gen3 3) i j = 0
    fin_cases i <;> fin_cases j <;> simp [spinSU2Gen3_def, Y, Matrix.mul_apply]; ring
  have hs0 : (spinLadderWeight 3 0 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, spinLadderWeight_sq]; norm_num
  have hs1 : (spinLadderWeight 3 1 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, spinLadderWeight_sq]; norm_num
  rw [hoppeLaplacian_apply, hcas, h30, lie_zero, add_zero]
  ext i j
  have hbr : ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, ⁅A, B⁆ = A * B - B * A := fun _ _ ↦ rfl
  fin_cases i <;> fin_cases j <;>
    simp only [hbr, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three, spinRaiseMat_apply, spinLowerMat_apply, Matrix.diagonal_apply, Y,
      smul_eq_mul, Complex.real_smul, Fin.isValue, Fin.ext_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  all_goals norm_num
  all_goals ring_nf
  all_goals simp [hs0, hs1]
  all_goals ring

private lemma hoppeLaplacianInvCLM_of_eig {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ LieAlgebra.Unitary.su (Fin N)) {c : ℝ} (hc : c ≠ 0)
    (heig : hoppeLaplacian N W = c • W) :
    hoppeLaplacianInvCLM N W = c⁻¹ • W := by
  have h1 := hoppeLaplacianInvCLM_hoppeLaplacian hW
  rw [heig, map_smul] at h1
  calc hoppeLaplacianInvCLM N W = c⁻¹ • (c • hoppeLaplacianInvCLM N W) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • W := by rw [h1]

/-- Explicit non-vacuousness witness at `N = 3` for the barotropic vorticity matrix model. -/
theorem barotropicWitness_nontrivial :
    barotropicWitnessW0 ∈ LieAlgebra.Unitary.su (Fin 3) ∧
      barotropicWitnessW0 ≠ 0 ∧
      ⁅barotropicB 3 barotropicWitnessW0, barotropicWitnessW0⁆ ≠ 0 ∧
      0 < barotropicHamiltonian 3 barotropicWitnessW0 := by
  let Y : Matrix (Fin 3) (Fin 3) ℂ := Complex.I • Matrix.diagonal ![1, -2, 1]
  have hX1 : spinSU2Gen1 3 ∈ LieAlgebra.Unitary.su (Fin 3) := (spinSU2Gen_mem_su 3).1
  have hY : Y ∈ LieAlgebra.Unitary.su (Fin 3) := by
    rw [LieAlgebra.Unitary.mem_su]; refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.conjTranspose_apply]
    · simp [Y, Matrix.trace, Fin.sum_univ_three]; ring
  have hW_mem : barotropicWitnessW0 ∈ LieAlgebra.Unitary.su (Fin 3) := by
    rw [barotropicWitnessW0_def]; exact (LieAlgebra.Unitary.su (Fin 3)).add_mem hX1 hY
  have hinv_X1 : hoppeLaplacianInvCLM 3 (spinSU2Gen1 3) = (-1 / 2 : ℝ) • spinSU2Gen1 3 := by
    rw [hoppeLaplacianInvCLM_of_eig hX1 (c := -2) (by norm_num) (hoppeLaplacian_spinSU2Gen1 3)]
    norm_num
  have hinv_Y : hoppeLaplacianInvCLM 3 Y = (-1 / 6 : ℝ) • Y := by
    rw [hoppeLaplacianInvCLM_of_eig hY (c := -6) (by norm_num) hoppeLaplacian_quadrupole_three]
    norm_num
  have hbr_XY_ne : ⁅spinSU2Gen1 3, Y⁆ ≠ 0 := by
    have h01 : ⁅spinSU2Gen1 3, Y⁆ 0 1 = (-3 / 2 : ℂ) * (spinLadderWeight 3 0 : ℂ) := by
      have hbr : ⁅spinSU2Gen1 3, Y⁆ = spinSU2Gen1 3 * Y - Y * spinSU2Gen1 3 := rfl
      rw [hbr, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [spinSU2Gen1_def, spinRaiseMat_apply, spinLowerMat_apply, Y, Matrix.smul_apply,
        Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_three, Fin.isValue,
        Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring_nf; simp [Complex.I_sq]; ring
    intro h0; rw [h0, Matrix.zero_apply] at h01
    have hw : (spinLadderWeight 3 0 : ℂ) = 0 := by linear_combination -(2 / 3 : ℂ) * h01.symm
    exact (spinLadderWeight_pos (N := 3) (k := 0) (by norm_num)).ne' (Complex.ofReal_eq_zero.mp hw)
  have hW_ne : barotropicWitnessW0 ≠ 0 := fun h0 ↦ hbr_XY_ne <| by
    rw [barotropicWitnessW0_def] at h0
    have heq : Y = -spinSU2Gen1 3 := eq_neg_of_add_eq_zero_right h0
    rw [heq, lie_neg, lie_self, neg_zero]
  have hB_br_ne : ⁅barotropicB 3 barotropicWitnessW0, barotropicWitnessW0⁆ ≠ 0 := by
    have hsm : ∀ (r : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℂ), ⁅r • A, B⁆ = r • ⁅A, B⁆ :=
      fun r A B ↦ by
        change (r • A) * B - B * (r • A) = r • (A * B - B * A)
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    have hinv_br : ⁅hoppeLaplacianInvCLM 3 barotropicWitnessW0, barotropicWitnessW0⁆ =
        (-1 / 3 : ℝ) • ⁅spinSU2Gen1 3, Y⁆ := by
      have hW_eq : barotropicWitnessW0 = spinSU2Gen1 3 + Y := barotropicWitnessW0_def
      rw [hW_eq, map_add, hinv_X1, hinv_Y, add_lie, lie_add, lie_add]
      simp only [hsm, lie_self, smul_zero, zero_add, add_zero]
      rw [lie_skew_mat Y (spinSU2Gen1 3)]; module
    rw [barotropicB_def, hsm, hinv_br, smul_smul]
    intro h0
    have hsc : (3 : ℝ) ^ (3 / 2 : ℝ) * (-1 / 3 : ℝ) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne' (by norm_num)
    exact hbr_XY_ne ((smul_eq_zero.mp h0).resolve_left hsc)
  exact ⟨hW_mem, hW_ne, hB_br_ne, barotropicHamiltonian_pos hW_mem hW_ne⟩

/-- **Disproof of `numerics.tex:124` (`eq:barotropic:matrix`)**: At `N = 3` and
`barotropicWitnessW0 ∈ su(3)`, substituting the discrete Laplacian `hoppeLaplacian 3 W₀` into the
printed matrix equation gives `⁅(3 : ℝ) ^ (3 / 2 : ℝ) • hoppeLaplacian 3 W₀, W₀⁆`, which is
distinct from the inverse-Laplacian barotropic Lie--Poisson vector field
`⁅barotropicB 3 W₀, W₀⁆`. -/
theorem erratum_barotropic_laplacian_ne_inv :
    barotropicWitnessW0 ∈ LieAlgebra.Unitary.su (Fin 3) ∧
      ⁅((3 : ℝ) ^ (3 / 2 : ℝ)) • hoppeLaplacian 3 barotropicWitnessW0, barotropicWitnessW0⁆ ≠
        ⁅barotropicB 3 barotropicWitnessW0, barotropicWitnessW0⁆ := by
  let Y : Matrix (Fin 3) (Fin 3) ℂ := Complex.I • Matrix.diagonal ![1, -2, 1]
  have hX1 : spinSU2Gen1 3 ∈ LieAlgebra.Unitary.su (Fin 3) := (spinSU2Gen_mem_su 3).1
  have hY : Y ∈ LieAlgebra.Unitary.su (Fin 3) := by
    rw [LieAlgebra.Unitary.mem_su]; refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.conjTranspose_apply]
    · simp [Y, Matrix.trace, Fin.sum_univ_three]; ring
  have hW_mem : barotropicWitnessW0 ∈ LieAlgebra.Unitary.su (Fin 3) := by
    rw [barotropicWitnessW0_def]; exact (LieAlgebra.Unitary.su (Fin 3)).add_mem hX1 hY
  have hinv_X1 : hoppeLaplacianInvCLM 3 (spinSU2Gen1 3) = (-1 / 2 : ℝ) • spinSU2Gen1 3 := by
    rw [hoppeLaplacianInvCLM_of_eig hX1 (c := -2) (by norm_num) (hoppeLaplacian_spinSU2Gen1 3)]
    norm_num
  have hinv_Y : hoppeLaplacianInvCLM 3 Y = (-1 / 6 : ℝ) • Y := by
    rw [hoppeLaplacianInvCLM_of_eig hY (c := -6) (by norm_num) hoppeLaplacian_quadrupole_three]
    norm_num
  have hbr_XY_ne : ⁅spinSU2Gen1 3, Y⁆ ≠ 0 := by
    have h01 : ⁅spinSU2Gen1 3, Y⁆ 0 1 = (-3 / 2 : ℂ) * (spinLadderWeight 3 0 : ℂ) := by
      have hbr : ⁅spinSU2Gen1 3, Y⁆ = spinSU2Gen1 3 * Y - Y * spinSU2Gen1 3 := rfl
      rw [hbr, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [spinSU2Gen1_def, spinRaiseMat_apply, spinLowerMat_apply, Y, Matrix.smul_apply,
        Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_three, Fin.isValue,
        Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring_nf; simp [Complex.I_sq]; ring
    intro h0; rw [h0, Matrix.zero_apply] at h01
    have hw : (spinLadderWeight 3 0 : ℂ) = 0 := by linear_combination -(2 / 3 : ℂ) * h01.symm
    exact (spinLadderWeight_pos (N := 3) (k := 0) (by norm_num)).ne' (Complex.ofReal_eq_zero.mp hw)
  have hsm : ∀ (r : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℂ), ⁅r • A, B⁆ = r • ⁅A, B⁆ :=
    fun r A B ↦ by
      change (r • A) * B - B * (r • A) = r • (A * B - B * A)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  have hW_eq : barotropicWitnessW0 = spinSU2Gen1 3 + Y := barotropicWitnessW0_def
  have hlap_br : ⁅hoppeLaplacian 3 barotropicWitnessW0, barotropicWitnessW0⁆ =
      (4 : ℝ) • ⁅spinSU2Gen1 3, Y⁆ := by
    rw [hW_eq, map_add, hoppeLaplacian_spinSU2Gen1,
      show hoppeLaplacian 3 Y = (-6 : ℝ) • Y from hoppeLaplacian_quadrupole_three,
      add_lie, lie_add, lie_add]
    simp only [hsm, lie_self, smul_zero, zero_add, add_zero]
    rw [lie_skew_mat Y (spinSU2Gen1 3)]; module
  have hinv_br : ⁅hoppeLaplacianInvCLM 3 barotropicWitnessW0, barotropicWitnessW0⁆ =
      (-1 / 3 : ℝ) • ⁅spinSU2Gen1 3, Y⁆ := by
    rw [hW_eq, map_add, hinv_X1, hinv_Y, add_lie, lie_add, lie_add]
    simp only [hsm, lie_self, smul_zero, zero_add, add_zero]
    rw [lie_skew_mat Y (spinSU2Gen1 3)]; module
  refine ⟨hW_mem, fun heq ↦ ?_⟩
  rw [barotropicB_def, hsm, hsm, hlap_br, hinv_br, smul_smul, smul_smul] at heq
  have heq' : ((3 : ℝ) ^ (3 / 2 : ℝ) * 4) • ⁅spinSU2Gen1 3, Y⁆ -
      ((3 : ℝ) ^ (3 / 2 : ℝ) * (-1 / 3 : ℝ)) • ⁅spinSU2Gen1 3, Y⁆ = 0 := sub_eq_zero.mpr heq
  rw [← sub_smul, show (3 : ℝ) ^ (3 / 2 : ℝ) * 4 - (3 : ℝ) ^ (3 / 2 : ℝ) * (-1 / 3 : ℝ) =
    (3 : ℝ) ^ (3 / 2 : ℝ) * (13 / 3 : ℝ) by ring] at heq'
  have hsc : (3 : ℝ) ^ (3 / 2 : ℝ) * (13 / 3 : ℝ) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne' (by norm_num)
  exact hbr_XY_ne ((smul_eq_zero.mp heq').resolve_left hsc)

end BarotropicCalculus

end Barotropic

end Papers.arxiv_2112_13721

end
