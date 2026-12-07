module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xing Qiu, Tao Xu, Babak Soltanalizadeh,
   Hulin Wu, "Identifiability Analysis of Linear Ordinary Differential Equation Systems with a
   Single Trajectory", arXiv:2103.05660v1, https://arxiv.org/abs/2103.05660v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2103_05660.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Identifiability Obstructions from Repeated Eigenvalues

Formalization of Supplementary Section S5 (Lemmas S1–S2, Theorem S3, Remarks 4) and
Supplementary Section S8 (Examples S7–S8) of Qiu, Xu, Soltanalizadeh, and Wu,
*Identifiability Analysis of Linear Ordinary Differential Equation Systems with a Single*
*Trajectory* (`arXiv:2103.05660v1`).

## Main declarations

- **Trajectory kernel, conjugation, and block-diagonal systems**:
  `mem_unidentifiableClass_iff_eqOn_span_pow`, `odeTrajectory_conj`, `blockDiagMatrix`,
  `odeTrajectory_blockDiagMatrix`, `blockDiagMatrix_left_injective`.
- **Repeated real eigenvalues**: `odeTrajectory_smul_one`, `odeTrajectory_repeatedReal_add`,
  `odeTrajectory_repeatedReal_add_eq_exp`, `exists_semiOrthogonal_orthogonal_vec`,
  `exists_semiOrthogonal_orthogonal_vec_nontrivial`, `mem_unidentifiableClass_smul_one_iff`.
- **Repeated complex eigenvalues**: `complexBlock2`, `rotBlock2`, `repeatedComplexBlock`,
  `complexPartner`, `repeatedComplexBlock_mulVec`, `repeatedComplexBlock_mulVec_complexPartner`,
  `complexPartner_complexPartner`, `dotProduct_complexPartner`,
  `complexPartner_dotProduct_complexPartner`, `odeTrajectory_repeatedComplex_add`,
  `exists_semiOrthogonal_orthogonal_complexPartner`,
  `exists_semiOrthogonal_orthogonal_complexPartner_nontrivial`,
  `mem_unidentifiableClass_repeatedComplexBlock_iff`.
- **Semisimple repeated eigenvalues, counterexample, nilpotent sharpness**:
  `mem_unidentifiableClass_repeatedReal_block`, `not_isIdentifiableAt_of_repeatedReal_block`,
  `mem_unidentifiableClass_repeatedComplex_block`,
  `not_isIdentifiableAt_of_repeatedComplex_block`,
  `repeatedRealCounterexampleB`, `repeatedRealCounterexampleB_mem_unidentifiableClass`,
  `repeatedRealCounterexampleB_not_symmetric_perturbation`, `nilpotentJordan3`,
  `charpoly_nilpotentJordan3`, `not_separable_charpoly_nilpotentJordan3`,
  `isIdentifiableAt_nilpotentJordan3`.
- **Worked examples & sparsity obstructions**: `exampleS83Rot`, `exampleS83B`, `exampleS83X0`,
  `exampleS83B_eq_conj`, `exampleS83B_ne_one`, `odeTrajectory_one_exampleS83X0`,
  `odeTrajectory_exampleS83B`, `exampleS83B_mem_unidentifiableClass`,
  `two_le_finrank_ker_of_two_zero_rows`, `two_le_finrank_ker_of_two_zero_cols`,
  `not_isIdentifiableAt_of_two_le_finrank_ker`, `not_isIdentifiableAt_of_two_zero_rows`,
  `not_isIdentifiableAt_of_two_zero_cols`, `exampleS84A`, `exampleS84TA`, `exampleS84X0`,
  `exampleS84B`, `isUnit_exampleS84TA`, `exampleS84A_eq_conj`, `odeTrajectory_exampleS84A`,
  `odeTrajectory_exampleS84B`, `exampleS84B_ne_exampleS84A`.

## Source correspondence

Formalizes `arXiv:2103.05660v1` (`supp.tex`):
- Section S5, Lemma S1 (Eq. (S.19)): `odeTrajectory_smul_one` through
  `exists_semiOrthogonal_orthogonal_vec_nontrivial`.
- Section S5, Lemma S2 (Eqs. (S.20)–(S.21)): `complexBlock2` through
  `exists_semiOrthogonal_orthogonal_complexPartner_nontrivial`.
- Section S5, Theorem S3 (Eqs. (S.22)–(S.23)): `mem_unidentifiableClass_repeatedReal_block` through
  `repeatedRealCounterexampleB_not_symmetric_perturbation` and the sharp Krylov characterizations.
- Section S5, Remarks 4: `nilpotentJordan3` through `isIdentifiableAt_nilpotentJordan3`.
- Section S8, Example S7: `exampleS83Rot` through `exampleS83B_mem_unidentifiableClass`.
- Section S8, Example S8: `two_le_finrank_ker_of_two_zero_rows` through
  `exampleS84B_ne_exampleS84A`.

## Formalization notes

1. In `arXiv:2103.05660v1`, Section S5, Theorem S3 (Eq. (S.23)),
   $B = P \mathrm{diag}(J_1 + U D U', J_2) P^{-1}$ lies inside $[A]_{\mathbf{x}_0}$
   (establishing unidentifiability at every $\mathbf{x}_0$) but does not exhaust
   $[A]_{\mathbf{x}_0}$: for $A = I_2$ and $\mathbf{x}_0 = (1, 0)'$, the upper-triangular matrix
   $B = [[1, 1], [0, 1]]$ lies in $[I_2]_{\mathbf{x}_0}$ without admitting the form
   $I_2 + U D U'$ for any $U \in M_{2 \times 1}(\mathbb{R})$ with $U'\mathbf{x}_0 = 0$ and
   $D \in M_{1 \times 1}(\mathbb{R})$ (`repeatedRealCounterexampleB_mem_unidentifiableClass`,
   `repeatedRealCounterexampleB_not_symmetric_perturbation`). The sharp characterization is
   agreement on the Krylov subspace (`mem_unidentifiableClass_iff_eqOn_span_pow`,
   `mem_unidentifiableClass_smul_one_iff`, `mem_unidentifiableClass_repeatedComplexBlock_iff`).
   In the complex branch of the same display, $U \in M_{m \times (2m-2)}$ is a dimension slip for
   $U \in M_{2m \times (2m-2)}$ (as stated in Lemma S2).
2. In Section S8, Example S8, the displayed trajectory for $A = T_A \mathrm{diag}(3,0,0)
   T_A^{-1}$ from $\mathbf{x}_0 = T_A(c_1, c_2, c_3)'$ omits the constant zero-eigenvalue modes
   ($e^0 = 1$); the exact trajectory is $T_A(c_1 e^{3t}, c_2, c_3)'$
   (`odeTrajectory_exampleS84A`), which agrees identically with `exampleS84B`
   (`odeTrajectory_exampleS84B`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_05660

open Matrix
open scoped Matrix Kronecker

/-! ### 1. Trajectory-kernel characterization, conjugation, and block-diagonal trajectories -/

section BlockAndKernel

private lemma conj_eq_iff {d : ℕ} {P X Y : Matrix (Fin d) (Fin d) ℝ} (hP : IsUnit P) :
    P * X * P⁻¹ = P * Y * P⁻¹ ↔ X = Y := by
  have hL : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsimp : ∀ Z : Matrix (Fin d) (Fin d) ℝ, P⁻¹ * (P * Z * P⁻¹) * P = Z := fun Z ↦ by
    rw [Matrix.mul_assoc P⁻¹, Matrix.mul_assoc (P * Z), hL, Matrix.mul_one,
      ← Matrix.mul_assoc P⁻¹ P Z, hL, Matrix.one_mul]
  simpa only [hsimp] using congrArg (fun M ↦ P⁻¹ * M * P) h

/-- Over $T > 0$, $B \in [A]_{\mathbf{x}_0}$ if and only if $B$ agrees with $A$ on the Krylov
subspace $\mathrm{span}_{\mathbb{R}}\{A^k \mathbf{x}_0 : k \in \mathbb{N}\}$. -/
theorem mem_unidentifiableClass_iff_eqOn_span_pow {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    B ∈ unidentifiableClass A x₀ T ↔
      ∀ v ∈ Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀), B *ᵥ v = A *ᵥ v := by
  rw [mem_unidentifiableClass_iff_forall_pow hT]
  constructor
  · intro hpow v hv
    refine Submodule.span_induction (p := fun y _ ↦ B *ᵥ y = A *ᵥ y) (fun _ hy ↦ ?_) (by simp)
      (fun u w _ _ hu hw ↦ by rw [mulVec_add, mulVec_add, hu, hw])
      (fun c u _ hu ↦ by rw [mulVec_smul, mulVec_smul, hu]) hv
    rcases hy with ⟨k, rfl⟩
    calc B *ᵥ (A ^ k *ᵥ x₀) = B *ᵥ (B ^ k *ᵥ x₀) := by rw [hpow k]
      _ = B ^ (k + 1) *ᵥ x₀ := by rw [mulVec_mulVec, ← pow_succ']
      _ = A ^ (k + 1) *ᵥ x₀ := hpow (k + 1)
      _ = A *ᵥ (A ^ k *ᵥ x₀) := by rw [pow_succ', ← mulVec_mulVec]
  · intro hagree k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih,
        hagree (A ^ k *ᵥ x₀) (Submodule.subset_span ⟨k, rfl⟩), mulVec_mulVec, ← pow_succ']

private lemma odeTrajectory_eq_of_isInvariantSubspace_agree {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} {L : Submodule ℝ (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    (hL : IsInvariantSubspace A L) (hx₀ : x₀ ∈ L) (hagree : ∀ v ∈ L, B *ᵥ v = A *ᵥ v) (t : ℝ) :
    odeTrajectory B x₀ t = odeTrajectory A x₀ t := by
  have hmem : B ∈ unidentifiableClass A x₀ 1 := by
    rw [mem_unidentifiableClass_iff_eqOn_span_pow zero_lt_one]
    exact fun v hv ↦ hagree v (Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩; exact pow_mulVec_mem_of_isInvariantSubspace hL hx₀ k) hv)
  exact ((mem_unidentifiableClass_iff_forall_real zero_lt_one).mp hmem t).symm

/-- Conjugation law for linear ODE trajectories: for invertible $P$,
$e^{t P J P^{-1}} \mathbf{x}_0 = P e^{t J} (P^{-1} \mathbf{x}_0)$. -/
theorem odeTrajectory_conj {d : ℕ} {P J : Matrix (Fin d) (Fin d) ℝ} (hP : IsUnit P)
    (x₀ : Fin d → ℝ) (t : ℝ) :
    odeTrajectory (P * J * P⁻¹) x₀ t = P *ᵥ odeTrajectory J (P⁻¹ *ᵥ x₀) t := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hsol : (fun s : ℝ ↦ P *ᵥ odeTrajectory J (P⁻¹ *ᵥ x₀) s) =
      odeTrajectory (P * J * P⁻¹) x₀ := by
    refine eq_odeTrajectory_of_hasDerivAt ?_ fun s ↦ ?_
    · rw [odeTrajectory_zero, mulVec_mulVec, Matrix.mul_nonsing_inv P hdet, one_mulVec]
    · have hderiv := hasDerivAt_pi.mp (hasDerivAt_odeTrajectory J (P⁻¹ *ᵥ x₀) s)
      rw [hasDerivAt_pi]; intro i
      refine (HasDerivAt.fun_sum (u := Finset.univ)
        fun j _ ↦ (hderiv j).const_mul (P i j)).congr_deriv ?_
      change (P *ᵥ (J *ᵥ odeTrajectory J (P⁻¹ *ᵥ x₀) s)) i = _
      have hM : (P * J * P⁻¹) * P = P * J := by
        rw [Matrix.mul_assoc (P * J), Matrix.nonsing_inv_mul P hdet, Matrix.mul_one]
      rw [mulVec_mulVec, mulVec_mulVec, hM]
  exact (congrFun hsol t).symm

private lemma odeTrajectory_diagonal {d : ℕ} (w v : Fin d → ℝ) (t : ℝ) :
    odeTrajectory (Matrix.diagonal w) v t = fun i ↦ Real.exp (t * w i) * v i := by
  have hsol : (fun s i ↦ Real.exp (s * w i) * v i) = odeTrajectory (Matrix.diagonal w) v := by
    refine eq_odeTrajectory_of_hasDerivAt (by ext i; simp) fun s ↦ ?_
    rw [hasDerivAt_pi]; intro i
    refine ((((hasDerivAt_id' s).mul_const (w i)).exp).mul_const (v i)).congr_deriv ?_
    simp [mulVec_diagonal]; ring
  exact (congrFun hsol t).symm

/-- Block-diagonal $(m_1 + m_2) \times (m_1 + m_2)$ matrix assembling `J₁` and `J₂`. -/
def blockDiagMatrix {m₁ m₂ : ℕ} (J₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (J₂ : Matrix (Fin m₂) (Fin m₂) ℝ) : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks J₁ 0 0 J₂)

theorem blockDiagMatrix_def {m₁ m₂ : ℕ} (J₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (J₂ : Matrix (Fin m₂) (Fin m₂) ℝ) :
    blockDiagMatrix J₁ J₂ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks J₁ 0 0 J₂) := by rfl

@[simp] theorem blockDiagMatrix_castAdd_castAdd {m₁ m₂ : ℕ} (J₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (J₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (i j : Fin m₁) :
    blockDiagMatrix J₁ J₂ (Fin.castAdd m₂ i) (Fin.castAdd m₂ j) = J₁ i j := by
  simp [blockDiagMatrix, Matrix.reindex_apply, ← finSumFinEquiv_apply_left]

@[simp] theorem blockDiagMatrix_castAdd_natAdd {m₁ m₂ : ℕ} (J₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (J₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (i : Fin m₁) (j : Fin m₂) :
    blockDiagMatrix J₁ J₂ (Fin.castAdd m₂ i) (Fin.natAdd m₁ j) = 0 := by
  simp [blockDiagMatrix, Matrix.reindex_apply, ← finSumFinEquiv_apply_left,
    ← finSumFinEquiv_apply_right]

@[simp] theorem blockDiagMatrix_natAdd_castAdd {m₁ m₂ : ℕ} (J₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (J₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (i : Fin m₂) (j : Fin m₁) :
    blockDiagMatrix J₁ J₂ (Fin.natAdd m₁ i) (Fin.castAdd m₂ j) = 0 := by
  simp [blockDiagMatrix, Matrix.reindex_apply, ← finSumFinEquiv_apply_left,
    ← finSumFinEquiv_apply_right]

@[simp] theorem blockDiagMatrix_natAdd_natAdd {m₁ m₂ : ℕ} (J₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (J₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (i j : Fin m₂) :
    blockDiagMatrix J₁ J₂ (Fin.natAdd m₁ i) (Fin.natAdd m₁ j) = J₂ i j := by
  simp [blockDiagMatrix, Matrix.reindex_apply, ← finSumFinEquiv_apply_right]

@[simp] theorem blockDiagMatrix_mulVec_append {m₁ m₂ : ℕ} (J₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (J₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (v₁ : Fin m₁ → ℝ) (v₂ : Fin m₂ → ℝ) :
    blockDiagMatrix J₁ J₂ *ᵥ Fin.append v₁ v₂ = Fin.append (J₁ *ᵥ v₁) (J₂ *ᵥ v₂) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [mulVec, dotProduct, Fin.sum_univ_add]

/-- Trajectory decoupling for `blockDiagMatrix J₁ J₂`. -/
theorem odeTrajectory_blockDiagMatrix {m₁ m₂ : ℕ} (J₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (J₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (v₁ : Fin m₁ → ℝ) (v₂ : Fin m₂ → ℝ) (t : ℝ) :
    odeTrajectory (blockDiagMatrix J₁ J₂) (Fin.append v₁ v₂) t =
      Fin.append (odeTrajectory J₁ v₁ t) (odeTrajectory J₂ v₂ t) := by
  have hsol : (fun s ↦ Fin.append (odeTrajectory J₁ v₁ s) (odeTrajectory J₂ v₂ s)) =
      odeTrajectory (blockDiagMatrix J₁ J₂) (Fin.append v₁ v₂) := by
    refine eq_odeTrajectory_of_hasDerivAt (by simp) fun s ↦ ?_
    rw [blockDiagMatrix_mulVec_append, hasDerivAt_pi]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · simpa using hasDerivAt_pi.mp (hasDerivAt_odeTrajectory J₁ v₁ s) i
    · simpa using hasDerivAt_pi.mp (hasDerivAt_odeTrajectory J₂ v₂ s) j
  exact (congrFun hsol t).symm

/-- Injectivity of `blockDiagMatrix` in its top-left block `J₁`. -/
theorem blockDiagMatrix_left_injective {m₁ m₂ : ℕ} {J₁ J₁' : Matrix (Fin m₁) (Fin m₁) ℝ}
    {J₂ : Matrix (Fin m₂) (Fin m₂) ℝ}
    (h : blockDiagMatrix J₁ J₂ = blockDiagMatrix J₁' J₂) : J₁ = J₁' := by
  ext i j; simpa using congrFun (congrFun h (Fin.castAdd m₂ i)) (Fin.castAdd m₂ j)

end BlockAndKernel

/-! ### 2. Repeated real eigenvalues and semi-orthogonal perturbations -/

section RepeatedReal

private lemma finrank_span_singleton_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) : Module.finrank ℝ (Submodule.span ℝ {v}) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · rw [finrank_span_singleton hv]

private lemma exists_semiOrthogonal_perp_submodule {n : ℕ} (r : ℕ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hdim : Module.finrank ℝ W + r ≤ n) :
    ∃ U : Matrix (Fin n) (Fin r) ℝ,
      Uᵀ * U = 1 ∧ ∀ w ∈ W, Uᵀ *ᵥ WithLp.ofLp w = 0 := by
  have horth : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = n := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal W
  have hr : r ≤ Module.finrank ℝ Wᗮ := by omega
  let b := stdOrthonormalBasis ℝ Wᗮ
  let U : Matrix (Fin n) (Fin r) ℝ :=
    Matrix.of fun i j ↦ (b (Fin.castLE hr j) : EuclideanSpace ℝ (Fin n)) i
  refine ⟨U, ?_, ?_⟩
  · ext j₁ j₂; rw [Matrix.mul_apply]
    have hinner : inner ℝ (b (Fin.castLE hr j₁)) (b (Fin.castLE hr j₂)) =
        if j₁ = j₂ then (1 : ℝ) else 0 := by
      rw [orthonormal_iff_ite.mp b.orthonormal]; simp [Fin.castLE_inj]
    have hsum : (∑ i : Fin n, Uᵀ j₁ i * U i j₂) =
        inner ℝ (b (Fin.castLE hr j₁)) (b (Fin.castLE hr j₂)) := by
      change (∑ i : Fin n, (b (Fin.castLE hr j₁) : EuclideanSpace ℝ (Fin n)) i *
          (b (Fin.castLE hr j₂) : EuclideanSpace ℝ (Fin n)) i) =
        inner ℝ (b (Fin.castLE hr j₁) : EuclideanSpace ℝ (Fin n))
          (b (Fin.castLE hr j₂) : EuclideanSpace ℝ (Fin n))
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [mul_comm]
    rw [hsum, hinner, Matrix.one_apply]
  · intro w hw; ext j
    have hperp : inner ℝ w (b (Fin.castLE hr j) : EuclideanSpace ℝ (Fin n)) = 0 :=
      (Submodule.mem_orthogonal W _).mp (b (Fin.castLE hr j)).2 w hw
    have hsum : (Uᵀ *ᵥ WithLp.ofLp w) j =
        inner ℝ w (b (Fin.castLE hr j) : EuclideanSpace ℝ (Fin n)) := by
      rw [mulVec, dotProduct, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [U, mul_comm]
    rw [hsum, hperp]; rfl

private lemma semiOrthogonal_mul_one_mul_transpose_ne_zero {n r : ℕ} (hr : 0 < r)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    U * (1 : Matrix (Fin r) (Fin r) ℝ) * Uᵀ ≠ 0 := by
  intro h0
  have h1 : (1 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
    calc (1 : Matrix (Fin r) (Fin r) ℝ) = (Uᵀ * U) * 1 * (Uᵀ * U) := by rw [hU]; simp
      _ = Uᵀ * (U * (1 : Matrix (Fin r) (Fin r) ℝ) * Uᵀ) * U := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [h0]; simp
  have h00 := congrFun (congrFun h1 ⟨0, hr⟩) ⟨0, hr⟩
  simp at h00

/-- Closed-form trajectory for a scalar multiple of the identity:
$e^{t (\mu I_m)} \mathbf{v} = e^{t \mu} \mathbf{v}$. -/
theorem odeTrajectory_smul_one {m : ℕ} (μ : ℝ) (v : Fin m → ℝ) (t : ℝ) :
    odeTrajectory (μ • (1 : Matrix (Fin m) (Fin m) ℝ)) v t = Real.exp (t * μ) • v := by
  have hsol : (fun s : ℝ ↦ Real.exp (s * μ) • v) =
      odeTrajectory (μ • (1 : Matrix (Fin m) (Fin m) ℝ)) v := by
    refine eq_odeTrajectory_of_hasDerivAt (by simp) fun s ↦ ?_
    rw [hasDerivAt_pi]; intro i
    refine ((((hasDerivAt_id' s).mul_const μ).exp).mul_const (v i)).congr_deriv ?_
    simp [smul_mulVec]; ring
  exact (congrFun hsol t).symm

/-- Adding $U D U^{\mathsf{T}}$ with $U^{\mathsf{T}} \mathbf{v} = 0$ to $\mu I_m$ leaves the
trajectory starting at $\mathbf{v}$ unchanged for all $t \in \mathbb{R}$. -/
theorem odeTrajectory_repeatedReal_add {m k : ℕ} (μ : ℝ) (v : Fin m → ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (hUv : Uᵀ *ᵥ v = 0) (D : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) :
    odeTrajectory (μ • (1 : Matrix (Fin m) (Fin m) ℝ) + U * D * Uᵀ) v t =
      odeTrajectory (μ • (1 : Matrix (Fin m) (Fin m) ℝ)) v t := by
  refine odeTrajectory_eq_of_isInvariantSubspace_agree (L := Submodule.span ℝ {v})
    (isInvariantSubspace_span_singleton_iff.mpr ⟨μ, by simp [smul_mulVec]⟩)
    (Submodule.mem_span_singleton_self v) ?_ t
  intro w hw; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  simp only [add_mulVec, ← mulVec_mulVec, mulVec_smul, hUv, mulVec_zero, add_zero]

/-- Explicit exponential trajectory of $\mu I_m + U D U^{\mathsf{T}}$ when
$U^{\mathsf{T}} \mathbf{v} = 0$. -/
theorem odeTrajectory_repeatedReal_add_eq_exp {m k : ℕ} (μ : ℝ) (v : Fin m → ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (hUv : Uᵀ *ᵥ v = 0) (D : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) :
    odeTrajectory (μ • (1 : Matrix (Fin m) (Fin m) ℝ) + U * D * Uᵀ) v t =
      Real.exp (t * μ) • v := by
  rw [odeTrajectory_repeatedReal_add μ v U hUv D t, odeTrajectory_smul_one]

/-- For every $m \ge 1$ and $\mathbf{v} \in \mathbb{R}^m$, there exists a semi-orthogonal matrix
$U \in M_{m \times (m - 1)}(\mathbb{R})$ with $U^{\mathsf{T}} U = I_{m - 1}$ and
$U^{\mathsf{T}} \mathbf{v} = 0$. -/
theorem exists_semiOrthogonal_orthogonal_vec {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℝ) :
    ∃ U : Matrix (Fin m) (Fin (m - 1)) ℝ, Uᵀ * U = 1 ∧ Uᵀ *ᵥ v = 0 := by
  let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ {w}
  have hW : Module.finrank ℝ W ≤ 1 := finrank_span_singleton_le_one w
  obtain ⟨U, hU, hperp⟩ := exists_semiOrthogonal_perp_submodule (m - 1) W (by omega)
  exact ⟨U, hU, hperp w (Submodule.mem_span_singleton_self w)⟩

/-- When $m \ge 2$, the semi-orthogonal matrix $U \in M_{m \times (m - 1)}(\mathbb{R})$ orthogonal
to $\mathbf{v}$ yields a nonzero perturbation $U I_{m - 1} U^{\mathsf{T}} \ne 0$. -/
theorem exists_semiOrthogonal_orthogonal_vec_nontrivial {m : ℕ} (hm : 2 ≤ m) (v : Fin m → ℝ) :
    ∃ U : Matrix (Fin m) (Fin (m - 1)) ℝ,
      Uᵀ * U = 1 ∧ Uᵀ *ᵥ v = 0 ∧
        U * (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) * Uᵀ ≠ 0 := by
  obtain ⟨U, hU, hUv⟩ := exists_semiOrthogonal_orthogonal_vec (by omega) v
  exact ⟨U, hU, hUv, semiOrthogonal_mul_one_mul_transpose_ne_zero (by omega) hU⟩

/-- Sharp characterization of $[\mu I_m]_{\mathbf{x}_0}$ over $T > 0$:
$B \in [\mu I_m]_{\mathbf{x}_0}$ if and only if $(B - \mu I_m) \mathbf{x}_0 = 0$. -/
theorem mem_unidentifiableClass_smul_one_iff {m : ℕ} {μ : ℝ}
    {B : Matrix (Fin m) (Fin m) ℝ} {x₀ : Fin m → ℝ} {T : ℝ} (hT : 0 < T) :
    B ∈ unidentifiableClass (μ • (1 : Matrix (Fin m) (Fin m) ℝ)) x₀ T ↔
      (B - μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ x₀ = 0 := by
  rw [mem_unidentifiableClass_iff_eqOn_span_pow hT, sub_mulVec, sub_eq_zero]
  constructor
  · intro h
    exact h x₀ (by
      simpa using (Submodule.subset_span ⟨0, rfl⟩ :
        (μ • (1 : Matrix (Fin m) (Fin m) ℝ)) ^ 0 *ᵥ x₀ ∈
          Submodule.span ℝ (Set.range fun k : ℕ ↦
            (μ • (1 : Matrix (Fin m) (Fin m) ℝ)) ^ k *ᵥ x₀)))
  · intro hBx₀ v hv
    refine Submodule.span_induction (p := fun y _ ↦ B *ᵥ y = (μ • 1) *ᵥ y) (fun _ hy ↦ ?_)
      (by simp) (fun u w _ _ hu hw ↦ by rw [mulVec_add, mulVec_add, hu, hw])
      (fun c u _ hu ↦ by rw [mulVec_smul, mulVec_smul, hu]) hv
    rcases hy with ⟨k, rfl⟩; dsimp only
    rw [smul_pow, one_pow, smul_mulVec, one_mulVec, mulVec_smul, mulVec_smul, hBx₀]

end RepeatedReal

/-! ### 3. Repeated complex-conjugate eigenvalues -/

section RepeatedComplex

/-- Real $2 \times 2$ block $\begin{pmatrix} a & -b \\ b & a \end{pmatrix}$ for complex
eigenvalues $a \pm b i$. -/
def complexBlock2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => -b | 1, 0 => b | 1, 1 => a

theorem complexBlock2_def (a b : ℝ) :
    complexBlock2 a b = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a | 0, 1 => -b | 1, 0 => b | 1, 1 => a := by rfl

@[simp] theorem complexBlock2_00 (a b : ℝ) : complexBlock2 a b 0 0 = a := by rfl
@[simp] theorem complexBlock2_01 (a b : ℝ) : complexBlock2 a b 0 1 = -b := by rfl
@[simp] theorem complexBlock2_10 (a b : ℝ) : complexBlock2 a b 1 0 = b := by rfl
@[simp] theorem complexBlock2_11 (a b : ℝ) : complexBlock2 a b 1 1 = a := by rfl

/-- Standard quarter-turn rotation matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
def rotBlock2 : Matrix (Fin 2) (Fin 2) ℝ := complexBlock2 0 1

theorem rotBlock2_def : rotBlock2 = complexBlock2 0 1 := by rfl

private lemma rotBlock2_mul_self : rotBlock2 * rotBlock2 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotBlock2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rotBlock2_transpose : rotBlock2ᵀ = -rotBlock2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotBlock2]

/-- Combined $2m \times 2m$ real Jordan block
$I_m \otimes \begin{pmatrix} a & -b \\ b & a \end{pmatrix}$ for $m$ repeated complex pairs. -/
def repeatedComplexBlock (m : ℕ) (a b : ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))
    ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ complexBlock2 a b)

theorem repeatedComplexBlock_def (m : ℕ) (a b : ℝ) :
    repeatedComplexBlock m a b =
      Matrix.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))
        ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ complexBlock2 a b) := by rfl

private lemma repeatedComplexBlock_eq_smul_one_add (m : ℕ) (a b : ℝ) :
    repeatedComplexBlock m a b =
      a • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) + b • repeatedComplexBlock m 0 1 := by
  let e := finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))
  have hkron : ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ complexBlock2 a b) =
      a • (1 : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ) +
        b • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ rotBlock2) := by
    ext ⟨k₁, s₁⟩ ⟨k₂, s₂⟩
    by_cases hk : k₁ = k₂ <;> fin_cases s₁ <;> fin_cases s₂ <;> simp [rotBlock2, hk]
  have h := congrArg (Matrix.reindexAlgEquiv ℝ ℝ e) hkron
  rw [map_add, map_smul, map_smul, map_one, Matrix.coe_reindexAlgEquiv] at h
  exact h

private lemma repeatedComplexBlock_rot_mul_self (m : ℕ) :
    repeatedComplexBlock m 0 1 * repeatedComplexBlock m 0 1 =
      -(1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) := by
  let e := finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))
  have hkron : ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ rotBlock2) *
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ rotBlock2) =
      -(1 : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, rotBlock2_mul_self]
    ext ⟨k₁, s₁⟩ ⟨k₂, s₂⟩
    by_cases hk : k₁ = k₂ <;> fin_cases s₁ <;> fin_cases s₂ <;> simp [hk]
  have h := congrArg (Matrix.reindexAlgEquiv ℝ ℝ e) hkron
  rw [map_mul, map_neg, map_one, Matrix.coe_reindexAlgEquiv] at h
  exact h

private lemma repeatedComplexBlock_rot_transpose (m : ℕ) :
    (repeatedComplexBlock m 0 1)ᵀ = -repeatedComplexBlock m 0 1 := by
  let e := finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))
  ext i j
  change ((1 : Matrix (Fin m) (Fin m) ℝ) (e.symm j).1 (e.symm i).1) *
      rotBlock2 (e.symm j).2 (e.symm i).2 =
    -(((1 : Matrix (Fin m) (Fin m) ℝ) (e.symm i).1 (e.symm j).1) *
      rotBlock2 (e.symm i).2 (e.symm j).2)
  have hrot : rotBlock2 (e.symm j).2 (e.symm i).2 = -rotBlock2 (e.symm i).2 (e.symm j).2 :=
    congrFun (congrFun rotBlock2_transpose (e.symm i).2) (e.symm j).2
  have hone : (1 : Matrix (Fin m) (Fin m) ℝ) (e.symm j).1 (e.symm i).1 =
      (1 : Matrix (Fin m) (Fin m) ℝ) (e.symm i).1 (e.symm j).1 := by
    simp [Matrix.one_apply, eq_comm]
  rw [hone, hrot, mul_neg]

/-- Quarter-turn conjugate partner $\bar{\mathbf{v}} = (I_m \otimes J_2) \mathbf{v}$ of
$\mathbf{v} \in \mathbb{R}^{2m}$. -/
def complexPartner {m : ℕ} (v : Fin (2 * m) → ℝ) : Fin (2 * m) → ℝ :=
  repeatedComplexBlock m 0 1 *ᵥ v

theorem complexPartner_def {m : ℕ} (v : Fin (2 * m) → ℝ) :
    complexPartner v = repeatedComplexBlock m 0 1 *ᵥ v := by rfl

/-- Action of `repeatedComplexBlock m a b` on $\mathbf{v}$:
$(I_m \otimes \Lambda_2)\mathbf{v} = a\mathbf{v} + b\bar{\mathbf{v}}$. -/
theorem repeatedComplexBlock_mulVec {m : ℕ} (a b : ℝ) (v : Fin (2 * m) → ℝ) :
    repeatedComplexBlock m a b *ᵥ v = a • v + b • complexPartner v := by
  rw [repeatedComplexBlock_eq_smul_one_add, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    complexPartner_def]

/-- Applying `complexPartner` twice negates the vector: $\bar{\bar{\mathbf{v}}} = -\mathbf{v}$. -/
@[simp] theorem complexPartner_complexPartner {m : ℕ} (v : Fin (2 * m) → ℝ) :
    complexPartner (complexPartner v) = -v := by
  rw [complexPartner_def, complexPartner_def, mulVec_mulVec,
    repeatedComplexBlock_rot_mul_self, neg_mulVec, one_mulVec]

/-- Action of `repeatedComplexBlock m a b` on `complexPartner v`:
$(I_m \otimes \Lambda_2)\bar{\mathbf{v}} = -b\mathbf{v} + a\bar{\mathbf{v}}$. -/
theorem repeatedComplexBlock_mulVec_complexPartner {m : ℕ} (a b : ℝ) (v : Fin (2 * m) → ℝ) :
    repeatedComplexBlock m a b *ᵥ complexPartner v = (-b) • v + a • complexPartner v := by
  rw [repeatedComplexBlock_mulVec, complexPartner_complexPartner, smul_neg, ← neg_smul, add_comm]

/-- Orthogonality of $\mathbf{v}$ and its partner $\bar{\mathbf{v}}$:
$\mathbf{v} \cdot \bar{\mathbf{v}} = 0$. -/
@[simp] theorem dotProduct_complexPartner {m : ℕ} (v : Fin (2 * m) → ℝ) :
    v ⬝ᵥ complexPartner v = 0 := by
  have hskew : v ⬝ᵥ complexPartner v = -(v ⬝ᵥ complexPartner v) := by
    calc v ⬝ᵥ complexPartner v = v ⬝ᵥ (repeatedComplexBlock m 0 1 *ᵥ v) := by rfl
      _ = (v ᵥ* repeatedComplexBlock m 0 1) ⬝ᵥ v := Matrix.dotProduct_mulVec v _ v
      _ = ((repeatedComplexBlock m 0 1)ᵀ *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (-(repeatedComplexBlock m 0 1 *ᵥ v)) ⬝ᵥ v := by
        rw [repeatedComplexBlock_rot_transpose, neg_mulVec]
      _ = -(v ⬝ᵥ complexPartner v) := by rw [neg_dotProduct, complexPartner_def, dotProduct_comm]
  linarith

/-- Norm preservation of `complexPartner`:
$\bar{\mathbf{v}} \cdot \bar{\mathbf{v}} = \mathbf{v} \cdot \mathbf{v}$. -/
@[simp] theorem complexPartner_dotProduct_complexPartner {m : ℕ} (v : Fin (2 * m) → ℝ) :
    complexPartner v ⬝ᵥ complexPartner v = v ⬝ᵥ v := by
  calc complexPartner v ⬝ᵥ complexPartner v
      = (repeatedComplexBlock m 0 1 *ᵥ v) ⬝ᵥ (repeatedComplexBlock m 0 1 *ᵥ v) := by rfl
    _ = ((repeatedComplexBlock m 0 1 *ᵥ v) ᵥ* repeatedComplexBlock m 0 1) ⬝ᵥ v :=
        Matrix.dotProduct_mulVec _ _ v
    _ = ((repeatedComplexBlock m 0 1)ᵀ *ᵥ (repeatedComplexBlock m 0 1 *ᵥ v)) ⬝ᵥ v := by
        rw [Matrix.mulVec_transpose]
    _ = ((-(repeatedComplexBlock m 0 1) * repeatedComplexBlock m 0 1) *ᵥ v) ⬝ᵥ v := by
        rw [repeatedComplexBlock_rot_transpose, mulVec_mulVec]
    _ = v ⬝ᵥ v := by rw [neg_mul, repeatedComplexBlock_rot_mul_self, neg_neg, one_mulVec]

/-- Adding $U D U^{\mathsf{T}}$ with $U^{\mathsf{T}} \mathbf{v} = 0$ and
$U^{\mathsf{T}} \bar{\mathbf{v}} = 0$ to `repeatedComplexBlock m a b` preserves the trajectory
starting at $\mathbf{v}$ for all $t \in \mathbb{R}$. -/
theorem odeTrajectory_repeatedComplex_add {m k : ℕ} (a b : ℝ) (v : Fin (2 * m) → ℝ)
    (U : Matrix (Fin (2 * m)) (Fin k) ℝ) (hUv : Uᵀ *ᵥ v = 0)
    (hUv' : Uᵀ *ᵥ complexPartner v = 0) (D : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) :
    odeTrajectory (repeatedComplexBlock m a b + U * D * Uᵀ) v t =
      odeTrajectory (repeatedComplexBlock m a b) v t := by
  refine odeTrajectory_eq_of_isInvariantSubspace_agree
    (L := Submodule.span ℝ ({v, complexPartner v} : Set (Fin (2 * m) → ℝ))) ?_
    (Submodule.subset_span (Set.mem_insert v _)) ?_ t
  · intro w hw; obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hw
    rw [mulVec_add, mulVec_smul, mulVec_smul, repeatedComplexBlock_mulVec,
      repeatedComplexBlock_mulVec_complexPartner]
    refine Submodule.mem_span_pair.mpr ⟨c₁ * a + c₂ * (-b), c₁ * b + c₂ * a, ?_⟩
    ext i; simp; ring
  · intro w hw; obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hw
    have hUw : Uᵀ *ᵥ (c₁ • v + c₂ • complexPartner v) = 0 := by
      rw [mulVec_add, mulVec_smul, mulVec_smul, hUv, hUv', smul_zero, smul_zero, add_zero]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hUw, mulVec_zero, mulVec_zero, add_zero]

/-- For every $m \ge 1$ and $\mathbf{v} \in \mathbb{R}^{2m}$, there exists a semi-orthogonal
matrix $U \in M_{2m \times (2m - 2)}(\mathbb{R})$ with $U^{\mathsf{T}} U = I_{2m - 2}$,
$U^{\mathsf{T}} \mathbf{v} = 0$, and $U^{\mathsf{T}} \bar{\mathbf{v}} = 0$. -/
theorem exists_semiOrthogonal_orthogonal_complexPartner {m : ℕ} (hm : 1 ≤ m)
    (v : Fin (2 * m) → ℝ) :
    ∃ U : Matrix (Fin (2 * m)) (Fin (2 * m - 2)) ℝ,
      Uᵀ * U = 1 ∧ Uᵀ *ᵥ v = 0 ∧ Uᵀ *ᵥ complexPartner v = 0 := by
  let w₁ : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 v
  let w₂ : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 (complexPartner v)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * m))) := Submodule.span ℝ {w₁, w₂}
  have hW_eq : W = Submodule.span ℝ {w₁} ⊔ Submodule.span ℝ {w₂} := Submodule.span_insert w₁ {w₂}
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ {w₁}) (Submodule.span ℝ {w₂})
  have h1 := finrank_span_singleton_le_one w₁
  have h2 := finrank_span_singleton_le_one w₂
  have hW : Module.finrank ℝ W ≤ 2 := by rw [hW_eq]; omega
  obtain ⟨U, hU, hperp⟩ := exists_semiOrthogonal_perp_submodule (2 * m - 2) W (by omega)
  exact ⟨U, hU, hperp w₁ (Submodule.subset_span (Set.mem_insert w₁ _)),
    hperp w₂ (Submodule.subset_span (Set.mem_insert_of_mem w₁ (Set.mem_singleton w₂)))⟩

/-- When $m \ge 2$, the semi-orthogonal matrix $U \in M_{2m \times (2m - 2)}(\mathbb{R})$
orthogonal to $\mathbf{v}$ and $\bar{\mathbf{v}}$ satisfies
$U I_{2m - 2} U^{\mathsf{T}} \ne 0$. -/
theorem exists_semiOrthogonal_orthogonal_complexPartner_nontrivial {m : ℕ} (hm : 2 ≤ m)
    (v : Fin (2 * m) → ℝ) :
    ∃ U : Matrix (Fin (2 * m)) (Fin (2 * m - 2)) ℝ,
      Uᵀ * U = 1 ∧ Uᵀ *ᵥ v = 0 ∧ Uᵀ *ᵥ complexPartner v = 0 ∧
        U * (1 : Matrix (Fin (2 * m - 2)) (Fin (2 * m - 2)) ℝ) * Uᵀ ≠ 0 := by
  obtain ⟨U, hU, hUv, hUv'⟩ := exists_semiOrthogonal_orthogonal_complexPartner (by omega) v
  exact ⟨U, hU, hUv, hUv', semiOrthogonal_mul_one_mul_transpose_ne_zero (by omega) hU⟩

/-- Sharp characterization of `[repeatedComplexBlock m a b]_{x₀}` when $b \ne 0$ and $T > 0$:
$B$ matches the trajectory of $A = I_m \otimes \Lambda_2$ if and only if
$(B - A)\mathbf{x}_0 = 0$ and $(B - A)\bar{\mathbf{x}}_0 = 0$. -/
theorem mem_unidentifiableClass_repeatedComplexBlock_iff {m : ℕ} {a b : ℝ} (hb : b ≠ 0)
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {x₀ : Fin (2 * m) → ℝ} {T : ℝ} (hT : 0 < T) :
    B ∈ unidentifiableClass (repeatedComplexBlock m a b) x₀ T ↔
      (B - repeatedComplexBlock m a b) *ᵥ x₀ = 0 ∧
        (B - repeatedComplexBlock m a b) *ᵥ complexPartner x₀ = 0 := by
  let A := repeatedComplexBlock m a b
  let K := Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀)
  have hspan : K = Submodule.span ℝ ({x₀, complexPartner x₀} : Set (Fin (2 * m) → ℝ)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩
      refine pow_mulVec_mem_of_isInvariantSubspace (A := A) ?_
        (Submodule.subset_span (Set.mem_insert x₀ _)) k
      intro w hw; obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hw
      rw [mulVec_add, mulVec_smul, mulVec_smul, repeatedComplexBlock_mulVec,
        repeatedComplexBlock_mulVec_complexPartner]
      refine Submodule.mem_span_pair.mpr ⟨c₁ * a + c₂ * (-b), c₁ * b + c₂ * a, ?_⟩
      ext i; simp; ring
    · rintro y (hy | hy)
      · rw [hy]; simpa using (Submodule.subset_span ⟨0, rfl⟩ : A ^ 0 *ᵥ x₀ ∈ K)
      · rw [hy]
        have h0 : x₀ ∈ K := by simpa using (Submodule.subset_span ⟨0, rfl⟩ : A ^ 0 *ᵥ x₀ ∈ K)
        have h1 : A *ᵥ x₀ ∈ K := by simpa using (Submodule.subset_span ⟨1, rfl⟩ : A ^ 1 *ᵥ x₀ ∈ K)
        have hpartner : complexPartner x₀ = b⁻¹ • (A *ᵥ x₀ - a • x₀) := by
          rw [repeatedComplexBlock_mulVec, add_sub_cancel_left, smul_smul,
            inv_mul_cancel₀ hb, one_smul]
        rw [hpartner]
        exact Submodule.smul_mem K b⁻¹ (sub_mem h1 (Submodule.smul_mem K a h0))
  rw [mem_unidentifiableClass_iff_eqOn_span_pow hT, show Submodule.span ℝ
      (Set.range fun k : ℕ ↦ repeatedComplexBlock m a b ^ k *ᵥ x₀) = K from rfl, hspan,
    sub_mulVec, sub_mulVec, sub_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨h x₀ (Submodule.subset_span (Set.mem_insert x₀ _)),
      h (complexPartner x₀)
        (Submodule.subset_span (Set.mem_insert_of_mem x₀ (Set.mem_singleton _)))⟩
  · rintro ⟨h1, h2⟩ v hv
    obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hv
    rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, h1, h2]

end RepeatedComplex

/-! ### 4. Semisimple repeated eigenvalues, exhaustiveness counterexample, nilpotent sharpness -/

section RepeatedEigenvalueTheorem

/-- Perturbing a repeated real eigenvalue block $\mu I_m$ by $U D U^{\mathsf{T}}$ with
$U^{\mathsf{T}} \mathbf{v} = 0$ stays inside $[A]_{\mathbf{x}_0}$. -/
theorem mem_unidentifiableClass_repeatedReal_block {m n : ℕ}
    {A P : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} {μ : ℝ} {J₂ : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P)
    (hA : A = P * blockDiagMatrix (μ • (1 : Matrix (Fin m) (Fin m) ℝ)) J₂ * P⁻¹)
    (x₀ : Fin (m + n) → ℝ) (T : ℝ) (U : Matrix (Fin m) (Fin (m - 1)) ℝ)
    (hUv : Uᵀ *ᵥ (fun i ↦ (P⁻¹ *ᵥ x₀) (Fin.castAdd n i)) = 0)
    (D : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) :
    P * blockDiagMatrix (μ • (1 : Matrix (Fin m) (Fin m) ℝ) + U * D * Uᵀ) J₂ * P⁻¹ ∈
      unidentifiableClass A x₀ T := by
  rw [mem_unidentifiableClass_iff]; intro t _; subst hA
  let v₁ : Fin m → ℝ := fun i ↦ (P⁻¹ *ᵥ x₀) (Fin.castAdd n i)
  let v₂ : Fin n → ℝ := fun j ↦ (P⁻¹ *ᵥ x₀) (Fin.natAdd m j)
  have hv : P⁻¹ *ᵥ x₀ = Fin.append v₁ v₂ := by
    ext k; refine Fin.addCases (fun i ↦ by simp [v₁]) (fun j ↦ by simp [v₂]) k
  rw [odeTrajectory_conj hP, odeTrajectory_conj hP, hv, odeTrajectory_blockDiagMatrix,
    odeTrajectory_blockDiagMatrix, odeTrajectory_repeatedReal_add μ v₁ U hUv D t]

/-- Any real matrix conjugate to a block-diagonal matrix containing a scalar block $\mu I_m$
with $m \ge 2$ fails to be identifiable at every initial state $\mathbf{x}_0$ over $T > 0$. -/
theorem not_isIdentifiableAt_of_repeatedReal_block {m n : ℕ} (hm : 2 ≤ m)
    {A P : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} {μ : ℝ} {J₂ : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P)
    (hA : A = P * blockDiagMatrix (μ • (1 : Matrix (Fin m) (Fin m) ℝ)) J₂ * P⁻¹)
    (x₀ : Fin (m + n) → ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ IsIdentifiableAt A x₀ T := by
  intro hident
  obtain ⟨U, _, hUv, hUne⟩ :=
    exists_semiOrthogonal_orthogonal_vec_nontrivial hm (fun i ↦ (P⁻¹ *ᵥ x₀) (Fin.castAdd n i))
  have hmem := mem_unidentifiableClass_repeatedReal_block hP hA x₀ T U hUv 1
  rw [(isIdentifiableAt_iff_unidentifiableClass_eq_singleton hT).mp hident,
    Set.mem_singleton_iff, hA, conj_eq_iff hP] at hmem
  exact hUne (add_eq_left.mp (blockDiagMatrix_left_injective hmem))

/-- Perturbing a repeated complex block `repeatedComplexBlock m a b` by $U D U^{\mathsf{T}}$ with
$U^{\mathsf{T}} \mathbf{v} = 0$ and $U^{\mathsf{T}} \bar{\mathbf{v}} = 0$ stays inside
$[A]_{\mathbf{x}_0}$. -/
theorem mem_unidentifiableClass_repeatedComplex_block {m n : ℕ}
    {A P : Matrix (Fin (2 * m + n)) (Fin (2 * m + n)) ℝ} {a b : ℝ}
    {J₂ : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P)
    (hA : A = P * blockDiagMatrix (repeatedComplexBlock m a b) J₂ * P⁻¹)
    (x₀ : Fin (2 * m + n) → ℝ) (T : ℝ) (U : Matrix (Fin (2 * m)) (Fin (2 * m - 2)) ℝ)
    (hUv : Uᵀ *ᵥ (fun i ↦ (P⁻¹ *ᵥ x₀) (Fin.castAdd n i)) = 0)
    (hUv' : Uᵀ *ᵥ complexPartner (fun i ↦ (P⁻¹ *ᵥ x₀) (Fin.castAdd n i)) = 0)
    (D : Matrix (Fin (2 * m - 2)) (Fin (2 * m - 2)) ℝ) :
    P * blockDiagMatrix (repeatedComplexBlock m a b + U * D * Uᵀ) J₂ * P⁻¹ ∈
      unidentifiableClass A x₀ T := by
  rw [mem_unidentifiableClass_iff]; intro t _; subst hA
  let v₁ : Fin (2 * m) → ℝ := fun i ↦ (P⁻¹ *ᵥ x₀) (Fin.castAdd n i)
  let v₂ : Fin n → ℝ := fun j ↦ (P⁻¹ *ᵥ x₀) (Fin.natAdd (2 * m) j)
  have hv : P⁻¹ *ᵥ x₀ = Fin.append v₁ v₂ := by
    ext k; refine Fin.addCases (fun i ↦ by simp [v₁]) (fun j ↦ by simp [v₂]) k
  rw [odeTrajectory_conj hP, odeTrajectory_conj hP, hv, odeTrajectory_blockDiagMatrix,
    odeTrajectory_blockDiagMatrix, odeTrajectory_repeatedComplex_add a b v₁ U hUv hUv' D t]

/-- Any real matrix conjugate to a block-diagonal matrix containing `repeatedComplexBlock m a b`
with $m \ge 2$ fails to be identifiable at every initial state $\mathbf{x}_0$ over $T > 0$. -/
theorem not_isIdentifiableAt_of_repeatedComplex_block {m n : ℕ} (hm : 2 ≤ m)
    {A P : Matrix (Fin (2 * m + n)) (Fin (2 * m + n)) ℝ} {a b : ℝ}
    {J₂ : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P)
    (hA : A = P * blockDiagMatrix (repeatedComplexBlock m a b) J₂ * P⁻¹)
    (x₀ : Fin (2 * m + n) → ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ IsIdentifiableAt A x₀ T := by
  intro hident
  obtain ⟨U, _, hUv, hUv', hUne⟩ :=
    exists_semiOrthogonal_orthogonal_complexPartner_nontrivial hm
      (fun i ↦ (P⁻¹ *ᵥ x₀) (Fin.castAdd n i))
  have hmem := mem_unidentifiableClass_repeatedComplex_block hP hA x₀ T U hUv hUv' 1
  rw [(isIdentifiableAt_iff_unidentifiableClass_eq_singleton hT).mp hident,
    Set.mem_singleton_iff, hA, conj_eq_iff hP] at hmem
  exact hUne (add_eq_left.mp (blockDiagMatrix_left_injective hmem))

/-- Upper-triangular shear matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ lying in
$[I_2]_{(1, 0)'}$ outside the symmetric-projection family $I_2 + U D U^{\mathsf{T}}$. -/
def repeatedRealCounterexampleB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

theorem repeatedRealCounterexampleB_def :
    repeatedRealCounterexampleB = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 := by rfl

/-- `repeatedRealCounterexampleB` belongs to `unidentifiableClass 1 ![1, 0] T` for every $T$. -/
theorem repeatedRealCounterexampleB_mem_unidentifiableClass (T : ℝ) :
    repeatedRealCounterexampleB ∈
      unidentifiableClass (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] T := by
  rw [mem_unidentifiableClass_iff]; intro t _; symm
  let x₀ : Fin 2 → ℝ := ![1, 0]
  refine odeTrajectory_eq_of_isInvariantSubspace_agree (L := Submodule.span ℝ {x₀})
    (isInvariantSubspace_span_singleton_iff.mpr ⟨1, by simp⟩)
    (Submodule.mem_span_singleton_self x₀) ?_ t
  intro w hw; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [mulVec_smul, mulVec_smul]; congr 1
  ext i; fin_cases i <;>
    simp [repeatedRealCounterexampleB, x₀, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- `repeatedRealCounterexampleB` is not of the form $I_2 + U D U^{\mathsf{T}}$ for any
$U \in M_{2 \times 1}(\mathbb{R})$ with $U^{\mathsf{T}}(1, 0)' = 0$ and any
$D \in M_{1 \times 1}(\mathbb{R})$. -/
theorem repeatedRealCounterexampleB_not_symmetric_perturbation :
    ¬ ∃ (U : Matrix (Fin 2) (Fin 1) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ),
      Uᵀ *ᵥ ![1, 0] = 0 ∧
        repeatedRealCounterexampleB = (1 : Matrix (Fin 2) (Fin 2) ℝ) + U * D * Uᵀ := by
  rintro ⟨U, D, hUv, hB⟩
  have hU00 : U 0 0 = 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hUv 0
  have h01 := congrFun (congrFun hB 0) 1
  simp [repeatedRealCounterexampleB, Matrix.mul_apply, hU00] at h01

/-- Defective $3 \times 3$ Jordan block
$\begin{pmatrix} c & 1 & 0 \\ 0 & c & 1 \\ 0 & 0 & c \end{pmatrix}$ with repeated eigenvalue $c$.
-/
def nilpotentJordan3 (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then c else if i.1 + 1 = j.1 then 1 else 0

theorem nilpotentJordan3_def (c : ℝ) :
    nilpotentJordan3 c =
      Matrix.of fun i j ↦ if i = j then c else if i.1 + 1 = j.1 then 1 else 0 := by rfl

@[simp] theorem nilpotentJordan3_apply (c : ℝ) (i j : Fin 3) :
    nilpotentJordan3 c i j = if i = j then c else if i.1 + 1 = j.1 then 1 else 0 := by rfl

/-- The characteristic polynomial of `nilpotentJordan3 c` is $(X - c)^3$. -/
theorem charpoly_nilpotentJordan3 (c : ℝ) :
    (nilpotentJordan3 c).charpoly = (Polynomial.X - Polynomial.C c) ^ 3 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]; simp [Matrix.charmatrix, nilpotentJordan3]; ring

/-- The characteristic polynomial of `nilpotentJordan3 c` is not separable. -/
theorem not_separable_charpoly_nilpotentJordan3 (c : ℝ) :
    ¬ (nilpotentJordan3 c).charpoly.Separable := by
  rw [charpoly_nilpotentJordan3]; intro hsep
  have hdvd1 : Polynomial.X - Polynomial.C c ∣ (Polynomial.X - Polynomial.C c) ^ 3 :=
    dvd_pow_self _ (by norm_num)
  have hdvd2 : Polynomial.X - Polynomial.C c ∣
      Polynomial.derivative ((Polynomial.X - Polynomial.C c) ^ 3) := by
    rw [Polynomial.derivative_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by norm_num)) _) _
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (hsep.isUnit_of_dvd' hdvd1 hdvd2)
  simp at hdeg

/-- Despite having repeated eigenvalue $c$, the defective Jordan block `nilpotentJordan3 c` is
identifiable at $\mathbf{x}_0 = (0, 0, 1)'$ over every positive horizon $T > 0$. -/
theorem isIdentifiableAt_nilpotentJordan3 (c : ℝ) {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt (nilpotentJordan3 c) ![0, 0, 1] T := by
  rw [isIdentifiableAt_iff_span_pow_eq_top hT]
  let M := nilpotentJordan3 c
  let x₀ : Fin 3 → ℝ := ![0, 0, 1]
  let K : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ (Set.range fun k : ℕ ↦ M ^ k *ᵥ x₀)
  have hv0 : M ^ 0 *ᵥ x₀ ∈ K := Submodule.subset_span ⟨0, rfl⟩
  have hv1 : M ^ 1 *ᵥ x₀ ∈ K := Submodule.subset_span ⟨1, rfl⟩
  have hv2 : M ^ 2 *ᵥ x₀ ∈ K := Submodule.subset_span ⟨2, rfl⟩
  have he2 : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ∈ K := by
    convert hv0 using 1; ext i; fin_cases i <;> simp [x₀]
  have hMx₀ : M ^ 1 *ᵥ x₀ = ![0, 1, c] := by
    ext i; fin_cases i <;> simp [M, x₀, mulVec, dotProduct, Fin.sum_univ_three]
  have hM2x₀ : M ^ 2 *ᵥ x₀ = ![1, 2 * c, c ^ 2] := by
    rw [sq, ← mulVec_mulVec, show M *ᵥ x₀ = ![0, 1, c] by simpa using hMx₀]
    ext i; fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have he1 : (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) ∈ K := by
    convert sub_mem hv1 (Submodule.smul_mem K c he2) using 1
    rw [hMx₀]; ext i; fin_cases i <;> simp
  have he0 : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ∈ K := by
    convert sub_mem (sub_mem hv2 (Submodule.smul_mem K (2 * c) he1))
      (Submodule.smul_mem K (c ^ 2) he2) using 1
    rw [hM2x₀]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; fin_cases i <;> simp
  refine eq_top_iff.mpr fun y _ ↦ ?_
  have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 + y 2 • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp
  rw [hy]
  exact add_mem (add_mem (Submodule.smul_mem K (y 0) he0) (Submodule.smul_mem K (y 1) he1))
    (Submodule.smul_mem K (y 2) he2)

end RepeatedEigenvalueTheorem

/-! ### 5. Explicit examples and zero-row/zero-column sparsity obstructions -/

section ExplicitExamples

/-- Planar rotation matrix $T_B(\theta) = \begin{pmatrix} \cos\theta & -\sin\theta \\
\sin\theta & \cos\theta \end{pmatrix}$. -/
def exampleS83Rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  complexBlock2 (Real.cos θ) (Real.sin θ)

theorem exampleS83Rot_def (θ : ℝ) :
    exampleS83Rot θ = complexBlock2 (Real.cos θ) (Real.sin θ) := by rfl

/-- Symmetric matrix $B(\theta) = \begin{pmatrix} 1 + \sin^2\theta & -\sin\theta\cos\theta \\
-\sin\theta\cos\theta & 1 + \cos^2\theta \end{pmatrix}$. -/
def exampleS83B (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 + Real.sin θ ^ 2 | 0, 1 => -(Real.sin θ * Real.cos θ)
    | 1, 0 => -(Real.sin θ * Real.cos θ) | 1, 1 => 1 + Real.cos θ ^ 2

theorem exampleS83B_def (θ : ℝ) :
    exampleS83B θ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 + Real.sin θ ^ 2 | 0, 1 => -(Real.sin θ * Real.cos θ)
      | 1, 0 => -(Real.sin θ * Real.cos θ) | 1, 1 => 1 + Real.cos θ ^ 2 := by rfl

/-- Polar initial state $\mathbf{x}_0 = r(\cos\theta, \sin\theta)' \in \mathbb{R}^2$. -/
def exampleS83X0 (r θ : ℝ) : Fin 2 → ℝ := ![r * Real.cos θ, r * Real.sin θ]

theorem exampleS83X0_def (r θ : ℝ) :
    exampleS83X0 r θ = ![r * Real.cos θ, r * Real.sin θ] := by rfl

/-- Spectral factorization
$B(\theta) = T_B(\theta)\mathrm{diag}(1, 2)T_B(\theta)^{\mathsf{T}}$. -/
theorem exampleS83B_eq_conj (θ : ℝ) :
    exampleS83B θ = exampleS83Rot θ * Matrix.diagonal ![1, 2] * (exampleS83Rot θ)ᵀ := by
  have hpyth := Real.sin_sq_add_cos_sq θ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [exampleS83B, exampleS83Rot, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- For every angle $\theta \in \mathbb{R}$, $B(\theta) \ne I_2$. -/
theorem exampleS83B_ne_one (θ : ℝ) : exampleS83B θ ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h00 : 1 + Real.sin θ ^ 2 = 1 := congrFun (congrFun h 0) 0
  have h11 : 1 + Real.cos θ ^ 2 = 1 := congrFun (congrFun h 1) 1
  linarith [Real.sin_sq_add_cos_sq θ]

/-- Exact trajectory of $I_2$ from $r(\cos\theta, \sin\theta)'$:
$e^{t I_2}\mathbf{x}_0 = r e^t (\cos\theta, \sin\theta)'$. -/
theorem odeTrajectory_one_exampleS83X0 (r θ t : ℝ) :
    odeTrajectory (1 : Matrix (Fin 2) (Fin 2) ℝ) (exampleS83X0 r θ) t =
      (r * Real.exp t) • ![Real.cos θ, Real.sin θ] := by
  have h := odeTrajectory_smul_one (m := 2) (1 : ℝ) (exampleS83X0 r θ) t
  rw [one_smul, mul_one] at h; rw [h]
  ext i; fin_cases i <;> simp [exampleS83X0] <;> ring

/-- The alternative matrix `exampleS83B θ` generates the same trajectory from `exampleS83X0 r θ`
as $I_2$ for all $t \in \mathbb{R}$. -/
theorem odeTrajectory_exampleS83B (r θ t : ℝ) :
    odeTrajectory (exampleS83B θ) (exampleS83X0 r θ) t =
      odeTrajectory (1 : Matrix (Fin 2) (Fin 2) ℝ) (exampleS83X0 r θ) t := by
  have hpyth := Real.sin_sq_add_cos_sq θ
  refine odeTrajectory_eq_of_isInvariantSubspace_agree
    (L := Submodule.span ℝ {exampleS83X0 r θ})
    (isInvariantSubspace_span_singleton_iff.mpr ⟨1, by simp⟩)
    (Submodule.mem_span_singleton_self _) ?_ t
  intro w hw; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [mulVec_smul, mulVec_smul]; congr 1
  ext i; fin_cases i <;>
    simp [exampleS83B, exampleS83X0, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;>
    nlinarith

/-- For every $r, \theta, T \in \mathbb{R}$, `exampleS83B θ` lies in
`unidentifiableClass 1 (exampleS83X0 r θ) T`. -/
theorem exampleS83B_mem_unidentifiableClass (r θ T : ℝ) :
    exampleS83B θ ∈ unidentifiableClass (1 : Matrix (Fin 2) (Fin 2) ℝ) (exampleS83X0 r θ) T := by
  rw [mem_unidentifiableClass_iff]; intro t _; exact (odeTrajectory_exampleS83B r θ t).symm

/-- If a square matrix $A$ has two distinct zero rows, then $\dim \ker(A) \ge 2$. -/
theorem two_le_finrank_ker_of_two_zero_rows {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) (h₁ : ∀ j, A i₁ j = 0) (h₂ : ∀ j, A i₂ j = 0) :
    2 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ ![x i₁, x i₂]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp }
  have hsurj : Function.Surjective f := fun y ↦
    ⟨y 0 • Pi.single i₁ 1 + y 1 • Pi.single i₂ 1,
      by ext k; fin_cases k <;> simp [f, hne, hne.symm]⟩
  have hrn_f := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin] at hrn_f
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]
    ext k; fin_cases k <;> simp [f, mulVec, dotProduct, h₁, h₂]
  have hdim_range := Submodule.finrank_mono hle
  have hrn_A := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn_A
  omega

/-- If a square matrix $A$ has two distinct zero columns, then $\dim \ker(A) \ge 2$. -/
theorem two_le_finrank_ker_of_two_zero_cols {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {j₁ j₂ : Fin d} (hne : j₁ ≠ j₂) (h₁ : ∀ i, A i j₁ = 0) (h₂ : ∀ i, A i j₂ = 0) :
    2 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
  let e₁ : Fin d → ℝ := Pi.single j₁ 1
  let e₂ : Fin d → ℝ := Pi.single j₂ 1
  have he₁ : e₁ ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker]; ext i; simp [e₁, mulVec_single, h₁]
  have he₂ : e₂ ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker]; ext i; simp [e₂, mulVec_single, h₂]
  have hli : LinearIndependent ℝ ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 := congrFun hg j₁; have h1 := congrFun hg j₂
    simp [Fin.sum_univ_two, e₁, e₂, hne, hne.symm] at h0 h1
    intro k; fin_cases k <;> assumption
  have hle : Submodule.span ℝ (Set.range ![e₁, e₂]) ≤ LinearMap.ker A.mulVecLin := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩; fin_cases k; exacts [he₁, he₂]
  have hdim := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at hdim

/-- Any matrix with $\dim \ker(A) \ge 2$ is unidentifiable from every initial state $\mathbf{x}_0$
over every positive horizon $T > 0$. -/
theorem not_isIdentifiableAt_of_two_le_finrank_ker {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hker : 2 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin)) (x₀ : Fin d → ℝ)
    {T : ℝ} (hT : 0 < T) :
    ¬ IsIdentifiableAt A x₀ T := by
  rw [isIdentifiableAt_iff_span_pow_eq_top hT]; intro htop
  have hle : Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀) ≤
      Submodule.span ℝ {x₀} ⊔ LinearMap.range A.mulVecLin := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩
    cases k with
    | zero => exact Submodule.mem_sup_left (by simp [Submodule.mem_span_singleton_self])
    | succ k =>
      refine Submodule.mem_sup_right ?_; dsimp only
      rw [pow_succ', ← mulVec_mulVec]; exact ⟨A ^ k *ᵥ x₀, rfl⟩
  have hdim_top := Submodule.finrank_mono hle
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hdim_top
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ {x₀}) (LinearMap.range A.mulVecLin)
  have hspan1 : Module.finrank ℝ (Submodule.span ℝ {x₀}) ≤ 1 := finrank_span_singleton_le_one x₀
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  omega

/-- Any square matrix with two distinct zero rows is unidentifiable from every initial state over
every positive horizon $T > 0$. -/
theorem not_isIdentifiableAt_of_two_zero_rows {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) (h₁ : ∀ j, A i₁ j = 0) (h₂ : ∀ j, A i₂ j = 0)
    (x₀ : Fin d → ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ IsIdentifiableAt A x₀ T :=
  not_isIdentifiableAt_of_two_le_finrank_ker
    (two_le_finrank_ker_of_two_zero_rows hne h₁ h₂) x₀ hT

/-- Any square matrix with two distinct zero columns is unidentifiable from every initial state
over every positive horizon $T > 0$. -/
theorem not_isIdentifiableAt_of_two_zero_cols {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {j₁ j₂ : Fin d} (hne : j₁ ≠ j₂) (h₁ : ∀ i, A i j₁ = 0) (h₂ : ∀ i, A i j₂ = 0)
    (x₀ : Fin d → ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ IsIdentifiableAt A x₀ T :=
  not_isIdentifiableAt_of_two_le_finrank_ker
    (two_le_finrank_ker_of_two_zero_cols hne h₁ h₂) x₀ hT

/-- Sparse $3 \times 3$ matrix $\begin{pmatrix} 3 & 4 & 5 \\ 0 & 0 & 0 \\ 0 & 0 & 0
\end{pmatrix}$ with two zero rows. -/
def exampleS84A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5 | _, _ => 0

theorem exampleS84A_def :
    exampleS84A = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5 | _, _ => 0 := by rfl

/-- Invertible eigenvector basis matrix $T_A$ diagonalizing `exampleS84A`. -/
def exampleS84TA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -(4 / 5) | 0, 2 => -(5 / Real.sqrt 34)
    | 1, 1 => 3 / 5 | 2, 2 => 3 / Real.sqrt 34 | _, _ => 0

theorem exampleS84TA_def :
    exampleS84TA = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => -(4 / 5) | 0, 2 => -(5 / Real.sqrt 34)
      | 1, 1 => 3 / 5 | 2, 2 => 3 / Real.sqrt 34 | _, _ => 0 := by rfl

/-- Initial state $\mathbf{x}_0 = T_A (c_1, c_2, c_3)'$ expressed in the eigenbasis
`exampleS84TA`. -/
def exampleS84X0 (c₁ c₂ c₃ : ℝ) : Fin 3 → ℝ := exampleS84TA *ᵥ ![c₁, c₂, c₃]

theorem exampleS84X0_def (c₁ c₂ c₃ : ℝ) :
    exampleS84X0 c₁ c₂ c₃ = exampleS84TA *ᵥ ![c₁, c₂, c₃] := by rfl

private def exampleS84Middle (c₂ c₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 | 1, 1 => c₃ ^ 2 | 1, 2 => -(c₂ * c₃)
    | 2, 1 => -(c₂ * c₃) | 2, 2 => c₂ ^ 2 | _, _ => 0

/-- Alternative system matrix $B(c_2, c_3)$ sharing the trajectory of `exampleS84A` from
`exampleS84X0 c₁ c₂ c₃`. -/
def exampleS84B (c₂ c₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  exampleS84TA * exampleS84Middle c₂ c₃ * exampleS84TA⁻¹

theorem exampleS84B_def (c₂ c₃ : ℝ) :
    exampleS84B c₂ c₃ =
      exampleS84TA *
        (Matrix.of fun (i j : Fin 3) ↦ match i, j with
          | 0, 0 => 3 | 1, 1 => c₃ ^ 2 | 1, 2 => -(c₂ * c₃)
          | 2, 1 => -(c₂ * c₃) | 2, 2 => c₂ ^ 2 | _, _ => 0) * exampleS84TA⁻¹ := by rfl

/-- The eigenbasis matrix `exampleS84TA` is invertible. -/
theorem isUnit_exampleS84TA : IsUnit exampleS84TA := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_three]
  simp only [exampleS84TA, Matrix.of_apply]
  have hsq : 0 < Real.sqrt 34 := Real.sqrt_pos.mpr (by norm_num)
  ring_nf; positivity

/-- Spectral factorization $A = T_A \mathrm{diag}(3, 0, 0) T_A^{-1}$ of `exampleS84A`. -/
theorem exampleS84A_eq_conj :
    exampleS84A = exampleS84TA * Matrix.diagonal ![3, 0, 0] * exampleS84TA⁻¹ := by
  have hdet : IsUnit exampleS84TA.det := (Matrix.isUnit_iff_isUnit_det _).mp isUnit_exampleS84TA
  have hmul : exampleS84A * exampleS84TA = exampleS84TA * Matrix.diagonal ![3, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [exampleS84A, exampleS84TA, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  calc exampleS84A = exampleS84A * (exampleS84TA * exampleS84TA⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = exampleS84TA * Matrix.diagonal ![3, 0, 0] * exampleS84TA⁻¹ := by
        rw [← Matrix.mul_assoc, hmul]

/-- Exact trajectory of `exampleS84A` from `exampleS84X0 c₁ c₂ c₃`:
$e^{t A} T_A (c_1, c_2, c_3)' = T_A (c_1 e^{3t}, c_2, c_3)'$. -/
theorem odeTrajectory_exampleS84A (c₁ c₂ c₃ t : ℝ) :
    odeTrajectory exampleS84A (exampleS84X0 c₁ c₂ c₃) t =
      exampleS84TA *ᵥ ![c₁ * Real.exp (3 * t), c₂, c₃] := by
  have hdet : IsUnit exampleS84TA.det := (Matrix.isUnit_iff_isUnit_det _).mp isUnit_exampleS84TA
  rw [exampleS84A_eq_conj, odeTrajectory_conj isUnit_exampleS84TA, exampleS84X0_def,
    mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec, odeTrajectory_diagonal]
  congr 1; ext i; fin_cases i <;> simp [mul_comm]

/-- `exampleS84B c₂ c₃` produces the same trajectory from `exampleS84X0 c₁ c₂ c₃` as
`exampleS84A` for all $t \in \mathbb{R}$. -/
theorem odeTrajectory_exampleS84B (c₁ c₂ c₃ t : ℝ) :
    odeTrajectory (exampleS84B c₂ c₃) (exampleS84X0 c₁ c₂ c₃) t =
      odeTrajectory exampleS84A (exampleS84X0 c₁ c₂ c₃) t := by
  have hdet : IsUnit exampleS84TA.det := (Matrix.isUnit_iff_isUnit_det _).mp isUnit_exampleS84TA
  rw [odeTrajectory_exampleS84A, exampleS84B, odeTrajectory_conj isUnit_exampleS84TA,
    exampleS84X0_def, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  congr 1
  have hsol : (fun s : ℝ ↦ (![c₁ * Real.exp (3 * s), c₂, c₃] : Fin 3 → ℝ)) =
      odeTrajectory (exampleS84Middle c₂ c₃) ![c₁, c₂, c₃] := by
    refine eq_odeTrajectory_of_hasDerivAt (by ext i; fin_cases i <;> simp) fun s ↦ ?_
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · refine ((((hasDerivAt_id' s).const_mul 3).exp).const_mul c₁).congr_deriv ?_
      simp [exampleS84Middle, mulVec, dotProduct, Fin.sum_univ_three]; ring
    · refine (hasDerivAt_const s c₂).congr_deriv ?_
      simp [exampleS84Middle, mulVec, dotProduct, Fin.sum_univ_three]; ring
    · refine (hasDerivAt_const s c₃).congr_deriv ?_
      simp [exampleS84Middle, mulVec, dotProduct, Fin.sum_univ_three]; ring
  exact (congrFun hsol t).symm

/-- Whenever $(c_2, c_3) \ne (0, 0)$, the alternative matrix `exampleS84B c₂ c₃` is distinct
from `exampleS84A`. -/
theorem exampleS84B_ne_exampleS84A {c₂ c₃ : ℝ} (h : c₂ ≠ 0 ∨ c₃ ≠ 0) :
    exampleS84B c₂ c₃ ≠ exampleS84A := by
  intro hEq
  have hmid : exampleS84Middle c₂ c₃ = Matrix.diagonal ![3, 0, 0] :=
    (conj_eq_iff isUnit_exampleS84TA).mp (hEq.trans exampleS84A_eq_conj)
  rcases h with hc₂ | hc₃
  · have h22 : c₂ ^ 2 = 0 := congrFun (congrFun hmid 2) 2
    exact hc₂ (sq_eq_zero_iff.mp h22)
  · have h11 : c₃ ^ 2 = 0 := congrFun (congrFun hmid 1) 1
    exact hc₃ (sq_eq_zero_iff.mp h11)

/-- Whenever $(c_2, c_3) \ne (0, 0)$, the exact trajectory of `exampleS84A` differs from the
truncated vector $(c_1 e^{3 t}, 0, 0)'$ (and from $T_A (c_1 e^{3 t}, 0, 0)'$) at every $t$. -/
theorem odeTrajectory_exampleS84A_ne_truncated {c₁ c₂ c₃ t : ℝ} (h : c₂ ≠ 0 ∨ c₃ ≠ 0) :
    odeTrajectory exampleS84A (exampleS84X0 c₁ c₂ c₃) t ≠ ![c₁ * Real.exp (3 * t), 0, 0] ∧
      odeTrajectory exampleS84A (exampleS84X0 c₁ c₂ c₃) t ≠
        exampleS84TA *ᵥ ![c₁ * Real.exp (3 * t), 0, 0] := by
  rw [odeTrajectory_exampleS84A]
  have hsq : (0 : ℝ) < Real.sqrt 34 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (exampleS84TA *ᵥ ![c₁ * Real.exp (3 * t), c₂, c₃]) 1 = (3 / 5 : ℝ) * c₂ := by
    simp [exampleS84TA, mulVec, dotProduct, Fin.sum_univ_three]
  have h2 : (exampleS84TA *ᵥ ![c₁ * Real.exp (3 * t), c₂, c₃]) 2 = (3 / Real.sqrt 34) * c₃ := by
    simp [exampleS84TA, mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · rcases h with hc₂ | hc₃
    · exact hc₂ (by simpa [h1] using congrFun hEq 1)
    · exact hc₃ (by simpa [h2, hsq.ne'] using congrFun hEq 2)
  · have hdet : IsUnit exampleS84TA.det := (Matrix.isUnit_iff_isUnit_det _).mp isUnit_exampleS84TA
    have hvec : (![c₁ * Real.exp (3 * t), c₂, c₃] : Fin 3 → ℝ) =
        ![c₁ * Real.exp (3 * t), 0, 0] := by
      have := congrArg (exampleS84TA⁻¹ *ᵥ ·) hEq
      simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using this
    rcases h with hc₂ | hc₃
    · exact hc₂ (by simpa using congrFun hvec 1)
    · exact hc₃ (by simpa using congrFun hvec 2)

end ExplicitExamples

end Papers.arxiv_2103_05660
