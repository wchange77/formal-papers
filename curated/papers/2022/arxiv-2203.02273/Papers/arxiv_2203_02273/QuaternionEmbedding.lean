module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Mengda Wu, Yonghui Xia, "The
   eigenvector-eigenvalue identity for the quaternion matrix with its algorithm and computer
   program", arXiv:2203.02273, https://arxiv.org/abs/2203.02273. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.RealEmbedding
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Real Matrix Representation of Quaternion Matrices

This module defines the real $4n \times 4n$ block embedding $\Phi$ of quaternion matrices
and the companion $\mathbb{R}$-linear vector embedding $\psi$ of quaternion column vectors
from Section 4 of Yuchao He, Mengda Wu, and Yonghui Xia (`arXiv:2203.02273`), expressed via
conjugation by the `(1, -1, -1, -1)` basis-sign matrix of the canonical upstream real
embeddings `Matrix.quatToReal` and `Quaternion.vecToReal`.

## Main declarations

- `Papers.arxiv_2203_02273.quatBlockPhi`: the $4 \times 4$ real matrix representation of a
  quaternion $q = q_0 + q_1 \mathbf{i} + q_2 \mathbf{j} + q_3 \mathbf{k}$.
- `Papers.arxiv_2203_02273.phiMatrix`: the $4n \times 4n$ real block embedding $\Phi(A)$
  of a quaternion matrix $A \in \mathbb{H}^{n \times n}$.
- `Papers.arxiv_2203_02273.psiVec`: the $\mathbb{R}$-linear vector embedding
  `(Fin n → Quaternion ℝ) → (Fin 4 × Fin n → ℝ)`.
- `Papers.arxiv_2203_02273.phiMatrix_mul`, `phiMatrix_conjTranspose`,
  `phiMatrix_mulVec_psiVec`, `phiMatrix_isHermitian`, `phiMatrix_mem_unitaryGroup`:
  homomorphism, adjoint, vector-action, Hermitian, and unitary preservation properties.

## Source correspondence

- Section 4 (`main.tex`, lines 415–425): definition of $\Phi(A)$
  and linearity / multiplicativity properties (i)–(iii).

## Formalization Notes

- Section 4, item (i) (`main.tex`, lines 420–421) writes $m \in \mathbb{Q}$ (the quaternion
  division ring) for $\Phi(m A) = m \Phi(A)$; since $\Phi(A) \in \mathbb{R}^{4n \times 4n}$ is a
  real matrix, scalar homogeneity holds for real scalars $m \in \mathbb{R}$ (`phiMatrix_smul`).
-/

public section

namespace Papers.arxiv_2203_02273

open Matrix

private def signFlipVec (a : Fin 4) : ℝ := if a = 0 then 1 else -1

private lemma signFlipVec_sq (a : Fin 4) : signFlipVec a * signFlipVec a = 1 := by
  fin_cases a <;> simp [signFlipVec]

private def signFlipMat (m : Type*) [DecidableEq m] :
    Matrix (Fin 4 × m) (Fin 4 × m) ℝ :=
  Matrix.diagonal fun p ↦ signFlipVec p.1

private lemma signFlipMat_mul_self (m : Type*) [Fintype m] [DecidableEq m] :
    signFlipMat m * signFlipMat m = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hp : (a, i) = (b, j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    simp [signFlipMat, signFlipVec_sq]
  · simp [signFlipMat, hp]

private lemma signFlipMat_transpose (m : Type*) [DecidableEq m] :
    (signFlipMat m)ᵀ = signFlipMat m := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hp : (a, i) = (b, j) <;> simp [signFlipMat, hp, eq_comm]

private lemma signFlipMat_mulVec_apply {m : Type*} [Fintype m] [DecidableEq m]
    (w : Fin 4 × m → ℝ) (a : Fin 4) (i : m) :
    (signFlipMat m *ᵥ w) (a, i) = signFlipVec a * w (a, i) := by
  simp [signFlipMat, Matrix.mulVec_diagonal]

private lemma dotProduct_signFlipMat_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    (u v : Fin 4 × m → ℝ) :
    dotProduct (signFlipMat m *ᵥ u) (signFlipMat m *ᵥ v) = dotProduct u v := by
  simp only [dotProduct, signFlipMat, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  calc (signFlipVec p.1 * u p) * (signFlipVec p.1 * v p)
      = (signFlipVec p.1 * signFlipVec p.1) * (u p * v p) := by ring
    _ = u p * v p := by rw [signFlipVec_sq, one_mul]

/-- The $4n \times 4n$ real block representation $\Phi(A)$ of a quaternion matrix
$A \in \mathbb{H}^{n \times n}$, obtained by conjugating the canonical real embedding
`Matrix.quatToReal` by the basis-sign flip `(1, -1, -1, -1)`. -/
def phiMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ :=
  signFlipMat (Fin n) * A.quatToReal * signFlipMat (Fin n)

private lemma phiMatrix_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (a b : Fin 4) (i j : Fin n) :
    phiMatrix A (a, i) (b, j) = signFlipVec a * A.quatToReal (a, i) (b, j) * signFlipVec b := by
  simp [phiMatrix, signFlipMat, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- The $4 \times 4$ real matrix representing left multiplication by a quaternion
$q = q_0 + q_1 \mathbf{i} + q_2 \mathbf{j} + q_3 \mathbf{k}$ in the $\mathbb{R}$-basis
$(1, -\mathbf{i}, -\mathbf{j}, -\mathbf{k})$ of $\mathbb{H}$. -/
def quatBlockPhi (q : Quaternion ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex (Equiv.prodUnique (Fin 4) (Fin 1)) (Equiv.prodUnique (Fin 4) (Fin 1))
    (phiMatrix (Matrix.of fun _ _ : Fin 1 ↦ q))

private lemma quatBlockPhi_entry (q : Quaternion ℝ) (a b : Fin 4) :
    quatBlockPhi q a b =
      signFlipVec a * (Matrix.of fun _ _ : Fin 1 ↦ q).quatToReal (a, 0) (b, 0) *
        signFlipVec b := by
  change phiMatrix (Matrix.of fun _ _ : Fin 1 ↦ q) (a, 0) (b, 0) = _
  exact phiMatrix_entry _ a b 0 0

theorem quatBlockPhi_def (q : Quaternion ℝ) :
    quatBlockPhi q =
      Matrix.of fun a b ↦
        if a = 0 then
          if b = 0 then q.re else if b = 1 then q.imI else if b = 2 then q.imJ else q.imK
        else if a = 1 then
          if b = 0 then -q.imI else if b = 1 then q.re else if b = 2 then -q.imK else q.imJ
        else if a = 2 then
          if b = 0 then -q.imJ else if b = 1 then q.imK else if b = 2 then q.re else -q.imI
        else
          if b = 0 then -q.imK else if b = 1 then -q.imJ else if b = 2 then q.imI else q.re := by
  ext a b
  rw [quatBlockPhi_entry]
  fin_cases a <;> fin_cases b <;> simp [signFlipVec]

@[simp]
theorem phiMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (a b : Fin 4) (i j : Fin n) :
    phiMatrix A ⟨a, i⟩ ⟨b, j⟩ = quatBlockPhi (A i j) a b := by
  rw [phiMatrix_entry, quatBlockPhi_entry]
  fin_cases a <;> fin_cases b <;> simp [signFlipVec]

/-- Determinant of a $4 \times 4$ real quaternion block: $\det \Phi(q) = |q|^4$. -/
theorem det_quatBlockPhi (q : Quaternion ℝ) :
    (quatBlockPhi q).det = Quaternion.normSq q ^ 2 := by
  rw [quatBlockPhi, Matrix.det_reindex_self, phiMatrix, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm, ← Matrix.det_mul, signFlipMat_mul_self, Matrix.det_one, one_mul,
    Matrix.det_quatToReal_fin_one]

/-- The $\mathbb{R}$-linear vector embedding mapping a quaternion vector $u \in \mathbb{H}^n$ to
$(u_0, -u_1, -u_2, -u_3) \in \mathbb{R}^{4n}$, obtained from `Quaternion.vecToReal`. -/
def psiVec {n : ℕ} (u : Fin n → Quaternion ℝ) : Fin 4 × Fin n → ℝ :=
  signFlipMat (Fin n) *ᵥ Quaternion.vecToReal u

@[simp]
theorem psiVec_zero_apply {n : ℕ} (u : Fin n → Quaternion ℝ) (i : Fin n) :
    psiVec u ⟨0, i⟩ = (u i).re := by
  simp [psiVec, signFlipMat_mulVec_apply, signFlipVec]

@[simp]
theorem psiVec_one_apply {n : ℕ} (u : Fin n → Quaternion ℝ) (i : Fin n) :
    psiVec u ⟨1, i⟩ = -(u i).imI := by
  simp [psiVec, signFlipMat_mulVec_apply, signFlipVec]

@[simp]
theorem psiVec_two_apply {n : ℕ} (u : Fin n → Quaternion ℝ) (i : Fin n) :
    psiVec u ⟨2, i⟩ = -(u i).imJ := by
  simp [psiVec, signFlipMat_mulVec_apply, signFlipVec]

@[simp]
theorem psiVec_three_apply {n : ℕ} (u : Fin n → Quaternion ℝ) (i : Fin n) :
    psiVec u ⟨3, i⟩ = -(u i).imK := by
  simp [psiVec, signFlipMat_mulVec_apply, signFlipVec]

/-- Inverse map reconstructing a quaternion vector from its $4n$-component real representation. -/
def invPsiVec {n : ℕ} (w : Fin 4 × Fin n → ℝ) : Fin n → Quaternion ℝ :=
  (Quaternion.vecToRealLinearEquiv ℝ (Fin n)).symm (signFlipMat (Fin n) *ᵥ w)

@[simp]
theorem invPsiVec_psiVec {n : ℕ} (u : Fin n → Quaternion ℝ) : invPsiVec (psiVec u) = u := by
  simp [invPsiVec, psiVec, Matrix.mulVec_mulVec, signFlipMat_mul_self]

@[simp]
theorem psiVec_invPsiVec {n : ℕ} (w : Fin 4 × Fin n → ℝ) : psiVec (invPsiVec w) = w := by
  simp [psiVec, invPsiVec, Matrix.mulVec_mulVec, signFlipMat_mul_self]

theorem psiVec_injective {n : ℕ} : Function.Injective (@psiVec n) := by
  intro u v h
  simpa using congrArg invPsiVec h

@[simp]
theorem psiVec_zero {n : ℕ} : psiVec (0 : Fin n → Quaternion ℝ) = 0 := by
  simp [psiVec]

@[simp]
theorem psiVec_add {n : ℕ} (u v : Fin n → Quaternion ℝ) :
    psiVec (u + v) = psiVec u + psiVec v := by
  simp [psiVec, Matrix.mulVec_add]

@[simp]
theorem psiVec_sub {n : ℕ} (u v : Fin n → Quaternion ℝ) :
    psiVec (u - v) = psiVec u - psiVec v := by
  simp [psiVec, Matrix.mulVec_sub]

@[simp]
theorem psiVec_smul_real {n : ℕ} (r : ℝ) (u : Fin n → Quaternion ℝ) :
    psiVec (r • u) = r • psiVec u := by
  simp [psiVec, Matrix.mulVec_smul]

theorem psiVec_smul_coe_real {n : ℕ} (r : ℝ) (u : Fin n → Quaternion ℝ) :
    psiVec ((r : Quaternion ℝ) • u) = r • psiVec u := by
  have h : ((r : Quaternion ℝ) • u) = r • u := by
    ext i <;> simp [Quaternion.coe_mul_eq_smul]
  rw [h, psiVec_smul_real]

/-- Real dot product of embedded vectors equals the real part of the quaternion inner product. -/
theorem dotProduct_psiVec {n : ℕ} (u v : Fin n → Quaternion ℝ) :
    dotProduct (psiVec u) (psiVec v) = ∑ i : Fin n, (star (u i) * v i).re := by
  rw [psiVec, psiVec, dotProduct_signFlipMat_mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_four]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Squared Euclidean norm of `psiVec u` equals the sum of quaternion squared moduli. -/
theorem dotProduct_psiVec_self {n : ℕ} (u : Fin n → Quaternion ℝ) :
    dotProduct (psiVec u) (psiVec u) = ∑ i : Fin n, Quaternion.normSq (u i) := by
  rw [psiVec, dotProduct_signFlipMat_mulVec]
  calc dotProduct (Quaternion.vecToReal u) (Quaternion.vecToReal u)
      = ∑ p : Fin 4 × Fin n, (Quaternion.vecToReal u p) ^ 2 := by simp [dotProduct, sq]
    _ = ∑ i : Fin n, ‖u i‖ ^ 2 := Quaternion.sum_sq_vecToReal u
    _ = ∑ i : Fin n, Quaternion.normSq (u i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq, Quaternion.normSq_eq_norm_mul_self]

@[simp]
theorem phiMatrix_zero {n : ℕ} : phiMatrix (0 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 0 := by
  simp [phiMatrix]

@[simp]
theorem phiMatrix_one {n : ℕ} : phiMatrix (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  simp [phiMatrix, signFlipMat_mul_self]

/-- Section 4, item (ii): additivity $\Phi(A + B) = \Phi(A) + \Phi(B)$. -/
@[simp]
theorem phiMatrix_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    phiMatrix (A + B) = phiMatrix A + phiMatrix B := by
  simp [phiMatrix, Matrix.mul_add, Matrix.add_mul]

@[simp]
theorem phiMatrix_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    phiMatrix (-A) = -phiMatrix A := by
  simp [phiMatrix]

@[simp]
theorem phiMatrix_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    phiMatrix (A - B) = phiMatrix A - phiMatrix B := by
  simp [phiMatrix, Matrix.mul_sub, Matrix.sub_mul]

/-- Section 4, item (i) (repaired scalar domain $r \in \mathbb{R}$): $\Phi(r A) = r \Phi(A)$. -/
@[simp]
theorem phiMatrix_smul {n : ℕ} (r : ℝ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    phiMatrix (r • A) = r • phiMatrix A := by
  simp [phiMatrix]

/-- Section 4, item (iii): multiplicativity $\Phi(A B) = \Phi(A) \Phi(B)$. -/
theorem phiMatrix_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    phiMatrix (A * B) = phiMatrix A * phiMatrix B := by
  simp only [phiMatrix, Matrix.quatToReal_mul, Matrix.mul_assoc]
  have hmid :
      A.quatToReal * (signFlipMat (Fin n) * (signFlipMat (Fin n) *
        (B.quatToReal * signFlipMat (Fin n)))) =
      A.quatToReal * (B.quatToReal * signFlipMat (Fin n)) := by
    rw [← Matrix.mul_assoc (signFlipMat (Fin n)), signFlipMat_mul_self, Matrix.one_mul]
  rw [hmid]

/-- Conjugate transpose commutes with $\Phi$: $\Phi(A^*) = \Phi(A)^T$. -/
theorem phiMatrix_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    phiMatrix Aᴴ = (phiMatrix A)ᵀ := by
  simp [phiMatrix, Matrix.transpose_mul, signFlipMat_transpose, Matrix.mul_assoc]

theorem phiMatrix_injective {n : ℕ} : Function.Injective (@phiMatrix n) := by
  intro A B h
  have h1 : signFlipMat (Fin n) * phiMatrix A * signFlipMat (Fin n) =
      signFlipMat (Fin n) * phiMatrix B * signFlipMat (Fin n) := by
    rw [h]
  simp only [phiMatrix, Matrix.mul_assoc] at h1
  have hsimp : ∀ M : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ,
      signFlipMat (Fin n) * (signFlipMat (Fin n) *
        (M * (signFlipMat (Fin n) * signFlipMat (Fin n)))) = M := fun M ↦ by
    rw [signFlipMat_mul_self, Matrix.mul_one, ← Matrix.mul_assoc, signFlipMat_mul_self,
      Matrix.one_mul]
  rw [hsimp, hsimp] at h1
  exact Matrix.quatToReal_injective h1

@[simp]
theorem quatBlockPhi_zero : quatBlockPhi 0 = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quatBlockPhi_def]

@[simp]
theorem quatBlockPhi_one : quatBlockPhi 1 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quatBlockPhi_def]

@[simp]
theorem quatBlockPhi_add (p q : Quaternion ℝ) :
    quatBlockPhi (p + q) = quatBlockPhi p + quatBlockPhi q := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quatBlockPhi_def] <;> ring

@[simp]
theorem quatBlockPhi_neg (p : Quaternion ℝ) : quatBlockPhi (-p) = -quatBlockPhi p := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quatBlockPhi_def]

@[simp]
theorem quatBlockPhi_sub (p q : Quaternion ℝ) :
    quatBlockPhi (p - q) = quatBlockPhi p - quatBlockPhi q := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quatBlockPhi_def] <;> ring

@[simp]
theorem quatBlockPhi_smul (r : ℝ) (p : Quaternion ℝ) :
    quatBlockPhi (r • p) = r • quatBlockPhi p := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quatBlockPhi_def]

theorem quatBlockPhi_mul (p q : Quaternion ℝ) :
    quatBlockPhi (p * q) = quatBlockPhi p * quatBlockPhi q := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [quatBlockPhi_def, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem quatBlockPhi_star (p : Quaternion ℝ) : quatBlockPhi (star p) = (quatBlockPhi p)ᵀ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quatBlockPhi_def]

theorem quatBlockPhi_injective : Function.Injective quatBlockPhi := by
  intro p q h
  have h' : phiMatrix (Matrix.of fun _ _ : Fin 1 ↦ p) =
      phiMatrix (Matrix.of fun _ _ : Fin 1 ↦ q) :=
    (Matrix.reindex (Equiv.prodUnique (Fin 4) (Fin 1))
      (Equiv.prodUnique (Fin 4) (Fin 1))).injective h
  exact congrFun (congrFun (phiMatrix_injective h') 0) 0

/-- Matrix-vector compatibility: $\Phi(A) \psi(u) = \psi(A u)$. -/
theorem phiMatrix_mulVec_psiVec {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (u : Fin n → Quaternion ℝ) :
    phiMatrix A *ᵥ psiVec u = psiVec (A *ᵥ u) := by
  simp only [phiMatrix, psiVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (signFlipMat (Fin n)), signFlipMat_mul_self, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, ← Matrix.vecToReal_mulVec]

/-- $\Phi(A)$ is real symmetric whenever $A$ is quaternion Hermitian. -/
theorem phiMatrix_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : A.IsHermitian) :
    (phiMatrix A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial (A := phiMatrix A),
    ← phiMatrix_conjTranspose, hA.eq]

/-- $\Phi(U)$ is orthogonal whenever $U$ is quaternion unitary. -/
theorem phiMatrix_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))) :
    phiMatrix U ∈ Matrix.unitaryGroup (Fin 4 × Fin n) ℝ := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial (A := phiMatrix U),
    ← phiMatrix_conjTranspose, ← phiMatrix_mul, hU.2, phiMatrix_one]

/-- Block diagonal structure of $\Phi(\mathrm{diagonal}\,(\mathrm{coe} \circ d))$ for real $d$. -/
theorem phiMatrix_diagonal_coe {n : ℕ} (d : Fin n → ℝ) :
    phiMatrix (Matrix.diagonal fun i ↦ (d i : Quaternion ℝ)) =
      Matrix.diagonal fun ⟨_, i⟩ ↦ d i := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp [quatBlockPhi_def]
  · simp [hij]

end Papers.arxiv_2203_02273

end
