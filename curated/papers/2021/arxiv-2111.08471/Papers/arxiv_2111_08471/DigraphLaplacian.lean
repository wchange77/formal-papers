module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Lu Liu, Haibo Ji, Xinghu Wang,
   "Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
   Directed Networks", arXiv:2111.08471 (v1), https://arxiv.org/abs/2111.08471, DOI:
   https://doi.org/10.1109/TCYB.2022.3191938. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08471.Defs
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Probability.MarkovProcess.CycleFlux
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.ReverseDuality
public import PaperLib.Probability.Coupling.PseudoMinorization
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Directed Graph Laplacian Spectrum and Semigroup Convergence for `arXiv:2111.08471v1`

Formalization under standard Lean axioms of Lemma 1 (``) and the
Kronecker-Laplacian spectral-gap and cross-term bounds for Zhang, Liu, Ji, and Wang,
*Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
Directed Networks* (`arXiv:2111.08471v1`):

* `leftEigenvector A`: unique positive normalized left zero-eigenvector `r` of `A.outLaplacian`.
* `symWeightedLaplacian A r`: symmetric weighted Laplacian `(R L + Lᵀ R) / 2`, ordered eigenvalues
  `0 = λ₁ < λ₂ ≤ ... ≤ λ_N` (`1 < N`), spectral-gap bound over `consensusOrthProj`, and cross
  bound on `R ⊗ I_q`.
* `NormedSpace.exp (t • (-A.outLaplacian))`: row-stochastic (`t ≥ 0`), positive diagonal, and
  exponential convergence to `1_N rᵀ`.

## Source correspondence

* Section II-A, Lemma 1 (``, `arXiv.tex:106-116`); Section III-A
  (`arXiv.tex:263`, `373`, `385-414`, `480`). Source discrepancies: none in these bounds.
-/

public section

open Filter MeasureTheory Topology
open scoped Kronecker Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_08471

section LeftEigenvector

/-- For a nonnegative weight matrix `A`, `-A.outLaplacian` is a conservative Markov generator. -/
theorem negOutLaplacian_isMarkovGenerator {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsNonnegWeightMatrix) : (-A.outLaplacian).IsMarkovGenerator := by
  refine Matrix.isMarkovGenerator_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.neg_apply, Matrix.outLaplacian_apply_of_ne A hij, neg_neg]
    exact hA.apply_nonneg i j
  · have hrow := congrFun (Matrix.outLaplacian_mulVec_const A (1 : ℝ)) i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hrow
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib, hrow, neg_zero]

/-- Under `AssumpGraph A`, `-A.outLaplacian` is an irreducible Markov generator. -/
theorem negOutLaplacian_isIrreducibleGenerator {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) : (-A.outLaplacian).IsIrreducibleGenerator := by
  refine Matrix.isIrreducibleGenerator_iff.mpr
    ⟨negOutLaplacian_isMarkovGenerator hG.nonneg, fun u v ↦ ?_⟩
  rw [show (fun a b : Fin N ↦ a ≠ b ∧ 0 < (-A.outLaplacian) a b) =
      fun a b : Fin N ↦ a ≠ b ∧ 0 < A a b from by ext a b; by_cases hab : a = b <;> simp [hab]]
  exact (Matrix.isStronglyConnected_iff_forall_ne_reflTransGen A).mp hG.stronglyConnected u v

/-- Canonical normalized left zero-eigenvector `r` of `A.outLaplacian`. -/
noncomputable def leftEigenvector {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Fin N → ℝ :=
  (-A.outLaplacian).stationaryWeight

/-- Definitional expansion of `leftEigenvector`. -/
theorem leftEigenvector_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    leftEigenvector A = (-A.outLaplacian).stationaryWeight := by rfl

/-- Componentwise expansion of `leftEigenvector`. -/
@[simp, grind =]
theorem leftEigenvector_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    leftEigenvector A i = (-A.outLaplacian).stationaryWeight i := by rfl

/-- Under `AssumpGraph A`, every entry of `leftEigenvector A` is strictly positive. -/
theorem leftEigenvector_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hG : AssumpGraph A)
    (i : Fin N) : 0 < leftEigenvector A i :=
  have : Nonempty (Fin N) := hG.nonempty_agents
  Matrix.stationaryWeight_pos (negOutLaplacian_isIrreducibleGenerator hG) i

/-- Under `AssumpGraph A`, the entries of `leftEigenvector A` sum to `1`. -/
theorem sum_leftEigenvector {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hG : AssumpGraph A) :
    ∑ i : Fin N, leftEigenvector A i = 1 :=
  have : Nonempty (Fin N) := hG.nonempty_agents
  Matrix.sum_stationaryWeight_eq_one (negOutLaplacian_isIrreducibleGenerator hG)

/-- Under `AssumpGraph A`, every entry of `leftEigenvector A` satisfies `r_i ≤ 1`. -/
theorem leftEigenvector_le_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hG : AssumpGraph A)
    (i : Fin N) : leftEigenvector A i ≤ 1 := by
  have hle := Finset.single_le_sum (fun j _ ↦ (leftEigenvector_pos hG j).le) (Finset.mem_univ i)
  rwa [sum_leftEigenvector hG] at hle

/-- When `1 < N`, every entry of `leftEigenvector A` is strictly less than `1`. -/
theorem leftEigenvector_lt_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hG : AssumpGraph A)
    (hN : 1 < N) (i : Fin N) : leftEigenvector A i < 1 := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨j, hij⟩ := exists_ne i
  have hsum := Finset.add_le_sum (fun k _ ↦ (leftEigenvector_pos hG k).le)
    (Finset.mem_univ i) (Finset.mem_univ j) hij.symm
  linarith [sum_leftEigenvector hG, leftEigenvector_pos hG j]

/-- Under `AssumpGraph A`, `leftEigenvector A` is a left zero-eigenvector of `A.outLaplacian`. -/
theorem leftEigenvector_vecMul_outLaplacian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) : leftEigenvector A ᵥ* A.outLaplacian = 0 := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  have h0 := Matrix.stationaryWeight_vecMul_eq_zero (negOutLaplacian_isIrreducibleGenerator hG)
  rwa [Matrix.vecMul_neg, neg_eq_zero] at h0

/-- Under `AssumpGraph A`, `leftEigenvector A` is the unique normalized left zero-eigenvector of
`A.outLaplacian`. -/
theorem leftEigenvector_unique {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hG : AssumpGraph A)
    {r' : Fin N → ℝ} (hr' : r' ᵥ* A.outLaplacian = 0) (hsum : ∑ i : Fin N, r' i = 1) :
    r' = leftEigenvector A := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  by_cases hsub : Subsingleton (Fin N)
  · obtain ⟨i₀⟩ := hG.nonempty_agents
    have hu : Finset.univ = ({i₀} : Finset (Fin N)) := by ext j; simp [Subsingleton.elim j i₀]
    ext i; rw [Subsingleton.elim i i₀]
    simpa [hu] using hsum.trans (sum_leftEigenvector hG).symm
  · have : Nontrivial (Fin N) := not_subsingleton_iff_nontrivial.mp hsub
    have hIrr := ((Matrix.isIrreducibleGenerator_iff_isMarkovGenerator_and_isIrreducible_offDiagPart
      (-A.outLaplacian)).mp (negOutLaplacian_isIrreducibleGenerator hG)).2
    exact (negOutLaplacian_isMarkovGenerator hG.nonneg).eq_of_vecMul_eq_zero_of_isIrreducible
      hIrr (by rw [Matrix.vecMul_neg, hr', neg_zero])
      (by rw [Matrix.vecMul_neg, leftEigenvector_vecMul_outLaplacian hG, neg_zero])
      hsum (sum_leftEigenvector hG)

end LeftEigenvector

section SymWeightedLaplacian

/-- Symmetric weighted Laplacian `L̄ = (R L + Lᵀ R) / 2` where `R = diagonal r`. -/
noncomputable def symWeightedLaplacian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (Matrix.diagonal r * A.outLaplacian + A.outLaplacianᵀ * Matrix.diagonal r)

/-- Definitional expansion of `symWeightedLaplacian`. -/
theorem symWeightedLaplacian_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) :
    symWeightedLaplacian A r = (1 / 2 : ℝ) •
      (Matrix.diagonal r * A.outLaplacian + A.outLaplacianᵀ * Matrix.diagonal r) := by rfl

/-- Entrywise expansion of `symWeightedLaplacian`. -/
@[simp, grind =]
theorem symWeightedLaplacian_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ)
    (i j : Fin N) : symWeightedLaplacian A r i j =
      (1 / 2 : ℝ) * (r i * A.outLaplacian i j + A.outLaplacian j i * r j) := by
  simp [symWeightedLaplacian_def]

private lemma weightedAdj_outLaplacian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) :
    (Matrix.diagonal r * A).outLaplacian = Matrix.diagonal r * A.outLaplacian := by
  ext i j
  simp only [Matrix.outLaplacian_apply, Matrix.outWeight_def, Matrix.diagonal_mul, ← Finset.mul_sum]
  by_cases hij : i = j <;> simp [hij, mul_sub]

private lemma weightedAdj_symOutLaplacian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) :
    (Matrix.diagonal r * A).symOutLaplacian = symWeightedLaplacian A r := by
  rw [Matrix.symOutLaplacian_def, weightedAdj_outLaplacian, Matrix.transpose_mul,
    Matrix.diagonal_transpose, symWeightedLaplacian_def, one_div]

private lemma weightedAdj_isWeightBalanced {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {r : Fin N → ℝ} (hr_left : r ᵥ* A.outLaplacian = 0) :
    (Matrix.diagonal r * A).IsWeightBalanced := by
  rw [Matrix.isWeightBalanced_iff_vecMul_one_outLaplacian, weightedAdj_outLaplacian]
  ext j; simpa [Matrix.vecMul, dotProduct, Matrix.diagonal_mul] using congrFun hr_left j

private lemma weightedAdj_isStronglyConnected {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {r : Fin N → ℝ} (hr_pos : ∀ i : Fin N, 0 < r i) (hconn : A.IsStronglyConnected) :
    (Matrix.diagonal r * A).IsStronglyConnected := by
  rw [Matrix.isStronglyConnected_iff] at hconn ⊢
  rwa [show (Matrix.diagonal r * A).supportDigraph.Adj = A.supportDigraph.Adj from by
    ext u v; simp [Matrix.supportDigraph_adj, mul_pos_iff_of_pos_left (hr_pos u)]]

/-- `symWeightedLaplacian A r` is symmetric. -/
theorem isSymm_symWeightedLaplacian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) :
    (symWeightedLaplacian A r).IsSymm :=
  weightedAdj_symOutLaplacian A r ▸ Matrix.isSymm_symOutLaplacian _

/-- `symWeightedLaplacian A r` is Hermitian. -/
theorem isHermitian_symWeightedLaplacian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) :
    (symWeightedLaplacian A r).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symWeightedLaplacian A r)

/-- When `A` is nonnegative and `r ≥ 0` satisfies `r ᵥ* A.outLaplacian = 0`,
`symWeightedLaplacian A r` is positive semidefinite. -/
theorem posSemidef_symWeightedLaplacian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {r : Fin N → ℝ}
    (hA : A.IsNonnegWeightMatrix) (hr_nn : ∀ i : Fin N, 0 ≤ r i)
    (hr_left : r ᵥ* A.outLaplacian = 0) : (symWeightedLaplacian A r).PosSemidef :=
  weightedAdj_symOutLaplacian A r ▸ Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced
    (fun i j ↦ by simp only [Matrix.diagonal_mul]; exact mul_nonneg (hr_nn i) (hA.apply_nonneg i j))
    (weightedAdj_isWeightBalanced hr_left)

/-- Constant vectors lie in `ker (symWeightedLaplacian A r)` when `r ᵥ* A.outLaplacian = 0`. -/
theorem symWeightedLaplacian_mulVec_const {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {r : Fin N → ℝ}
    (hr_left : r ᵥ* A.outLaplacian = 0) (c : ℝ) :
    symWeightedLaplacian A r *ᵥ (fun _ ↦ c) = 0 :=
  weightedAdj_symOutLaplacian A r ▸
    Matrix.symOutLaplacian_mulVec_const (weightedAdj_isWeightBalanced hr_left) c

/-- Under `AssumpGraph A` and `r > 0`, `r ᵥ* A.outLaplacian = 0`, the kernel of
`symWeightedLaplacian A r` consists precisely of constant vectors. -/
theorem symWeightedLaplacian_mulVec_eq_zero_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {r : Fin N → ℝ} (hG : AssumpGraph A) (hr_pos : ∀ i : Fin N, 0 < r i)
    (hr_left : r ᵥ* A.outLaplacian = 0) {x : Fin N → ℝ} :
    symWeightedLaplacian A r *ᵥ x = 0 ↔ ∀ i j : Fin N, x i = x j :=
  weightedAdj_symOutLaplacian A r ▸ Matrix.symOutLaplacian_mulVec_eq_zero_iff_forall_eq
    (fun i j ↦ by
      simp only [Matrix.diagonal_mul]; exact mul_nonneg (hr_pos i).le (hG.nonneg.apply_nonneg i j))
    (weightedAdj_isWeightBalanced hr_left)
    (weightedAdj_isStronglyConnected hr_pos hG.stronglyConnected)

/-- Quadratic form identity `xᵀ L̄ x = xᵀ (R L) x`. -/
theorem dotProduct_symWeightedLaplacian_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r x : Fin N → ℝ) : x ⬝ᵥ symWeightedLaplacian A r *ᵥ x =
      x ⬝ᵥ (Matrix.diagonal r * A.outLaplacian) *ᵥ x :=
  weightedAdj_symOutLaplacian A r ▸ weightedAdj_outLaplacian A r ▸
    Matrix.dotProduct_symOutLaplacian_mulVec (Matrix.diagonal r * A) x

private lemma kronecker_one_mulVec_apply {N q : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (Y : Fin N × Fin q → ℝ) (i : Fin N) (k : Fin q) :
    ((M ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ Y) (i, k) = (M *ᵥ fun j ↦ Y (j, k)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp

private lemma dotProduct_kronecker_one_eq_sum {N q : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (Y : Fin N × Fin q → ℝ) : Y ⬝ᵥ ((M ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ Y) =
      ∑ k : Fin q, (fun i ↦ Y (i, k)) ⬝ᵥ (M *ᵥ fun j ↦ Y (j, k)) := by
  simp only [dotProduct, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    congrArg (Y (i, k) * ·) (kronecker_one_mulVec_apply M Y i k)

/-- Kronecker quadratic form identity `Yᵀ (L̄ ⊗ I_q) Y = Yᵀ ((R L) ⊗ I_q) Y`. -/
theorem dotProduct_symWeightedLaplacian_kronecker_eq {N q : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N → ℝ) (Y : Fin N × Fin q → ℝ) :
    Y ⬝ᵥ ((symWeightedLaplacian A r ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ Y) =
      Y ⬝ᵥ (((Matrix.diagonal r * A.outLaplacian) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ Y) := by
  rw [dotProduct_kronecker_one_eq_sum, dotProduct_kronecker_one_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ dotProduct_symWeightedLaplacian_mulVec A r _

/-- Ascending enumeration `λ₁ ≤ λ₂ ≤ ... ≤ λ_N` of eigenvalues of `symWeightedLaplacian A r`. -/
noncomputable def symWeightedLaplacianEigenvalues {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ (isHermitian_symWeightedLaplacian A r).eigenvalues₀
    (Fin.cast (Fintype.card_fin N).symm i).rev

/-- Definitional expansion of `symWeightedLaplacianEigenvalues`. -/
theorem symWeightedLaplacianEigenvalues_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N → ℝ) : symWeightedLaplacianEigenvalues A r = fun i ↦
      (isHermitian_symWeightedLaplacian A r).eigenvalues₀
        (Fin.cast (Fintype.card_fin N).symm i).rev := by rfl

private noncomputable def symWeightedLaplacianBasis {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N → ℝ) : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_symWeightedLaplacian A r)).eigenvectorBasis
      finrank_euclideanSpace).reindex ((finCongr (Fintype.card_fin N)).symm.trans Fin.revPerm).symm

private lemma ofLp_dotProduct {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫ := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma ofLp_dotProduct_self {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by rw [ofLp_dotProduct, real_inner_self_eq_norm_sq]

private lemma symWeightedLaplacianBasis_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N → ℝ) (i : Fin N) :
    symWeightedLaplacian A r *ᵥ ⇑(symWeightedLaplacianBasis A r i) =
      symWeightedLaplacianEigenvalues A r i • ⇑(symWeightedLaplacianBasis A r i) := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symWeightedLaplacian A r)
  let k : Fin (Fintype.card (Fin N)) := (Fin.cast (Fintype.card_fin N).symm i).rev
  have heq := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace k)
  change symWeightedLaplacian A r *ᵥ ⇑(hT.eigenvectorBasis finrank_euclideanSpace k) =
    (isHermitian_symWeightedLaplacian A r).eigenvalues₀ k •
      ⇑(hT.eigenvectorBasis finrank_euclideanSpace k) at heq
  rw [show symWeightedLaplacianBasis A r i = hT.eigenvectorBasis finrank_euclideanSpace k from
    OrthonormalBasis.reindex_apply _ _ i]
  exact heq

/-- Eigenvalues of `symWeightedLaplacian A r` are ordered nondecreasingly (`λ₁ ≤ ... ≤ λ_N`). -/
theorem symWeightedLaplacianEigenvalues_mono {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N → ℝ) : Monotone (symWeightedLaplacianEigenvalues A r) :=
  fun _ _ hij ↦ (isHermitian_symWeightedLaplacian A r).eigenvalues₀_antitone
    (Fin.rev_le_rev.mpr hij)

private lemma symWeightedLaplacianEigenvalues_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {r : Fin N → ℝ} (hA : A.IsNonnegWeightMatrix) (hr_nn : ∀ i, 0 ≤ r i)
    (hr_left : r ᵥ* A.outLaplacian = 0) (k : Fin N) :
    0 ≤ symWeightedLaplacianEigenvalues A r k := by
  have hnn := (posSemidef_symWeightedLaplacian hA hr_nn hr_left).dotProduct_mulVec_nonneg
    (⇑(symWeightedLaplacianBasis A r k))
  rwa [star_trivial, symWeightedLaplacianBasis_mulVec, dotProduct_smul, smul_eq_mul,
    ofLp_dotProduct_self, (symWeightedLaplacianBasis A r).orthonormal.1 k, one_pow, mul_one] at hnn

private lemma dotProduct_symWeightedLaplacian_basis {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N → ℝ) (y : Fin N → ℝ) :
    y ⬝ᵥ symWeightedLaplacian A r *ᵥ y = ∑ k : Fin N,
      symWeightedLaplacianEigenvalues A r k *
        ⟪symWeightedLaplacianBasis A r k, WithLp.toLp 2 y⟫ ^ 2 := by
  let b := symWeightedLaplacianBasis A r; let v := WithLp.toLp 2 y
  have hy : y = ∑ k : Fin N, ⟪b k, v⟫ • ⇑(b k) := by
    simpa [v] using congrArg WithLp.ofLp (b.sum_repr' v).symm
  have hLy : symWeightedLaplacian A r *ᵥ y =
      ∑ k : Fin N, (symWeightedLaplacianEigenvalues A r k * ⟪b k, v⟫) • ⇑(b k) := by
    conv_lhs => rw [hy, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.mulVec_smul, symWeightedLaplacianBasis_mulVec, smul_smul, mul_comm]
  rw [hLy, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, show y ⬝ᵥ ⇑(b k) = ⟪b k, v⟫ by
    rw [← ofLp_dotProduct, dotProduct_comm]]; ring

/-- The smallest eigenvalue `λ₁` of `symWeightedLaplacian A r` is `0`. -/
theorem symWeightedLaplacianEigenvalues_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {r : Fin N → ℝ} (hG : AssumpGraph A) (hr_pos : ∀ i : Fin N, 0 < r i)
    (hr_left : r ᵥ* A.outLaplacian = 0) :
    symWeightedLaplacianEigenvalues A r ⟨0, Fin.pos_iff_nonempty.mpr hG.nonempty_agents⟩ = 0 := by
  have hN0 : 0 < N := Fin.pos_iff_nonempty.mpr hG.nonempty_agents
  let v := WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)); let b := symWeightedLaplacianBasis A r
  have hsum0 : ∑ k : Fin N, symWeightedLaplacianEigenvalues A r k * ⟪b k, v⟫ ^ 2 = 0 := by
    rw [← dotProduct_symWeightedLaplacian_basis, symWeightedLaplacian_mulVec_const A hr_left 1,
      dotProduct_zero]
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin N, ⟪b k, v⟫ ≠ 0 := by
    by_contra h; push Not at h
    have hv0 : v = 0 := by simpa [h] using (b.sum_repr' v).symm
    exact one_ne_zero (congrFun (congrArg WithLp.ofLp hv0) ⟨0, hN0⟩)
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg
    (symWeightedLaplacianEigenvalues_nonneg hG.nonneg (fun i ↦ (hr_pos i).le) hr_left k)
    (sq_nonneg _)).mp hsum0 k₀ (Finset.mem_univ k₀)
  have hlamk₀ := (mul_eq_zero.mp hterm0).resolve_right (pow_ne_zero 2 hk₀)
  have hle0 := symWeightedLaplacianEigenvalues_mono A r
    (show (⟨0, hN0⟩ : Fin N) ≤ k₀ from Nat.zero_le k₀.val)
  linarith [symWeightedLaplacianEigenvalues_nonneg hG.nonneg (fun i ↦ (hr_pos i).le)
    hr_left ⟨0, hN0⟩]

private lemma basis_const_of_eigenvalue_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {r : Fin N → ℝ} (hG : AssumpGraph A) (hr_pos : ∀ i : Fin N, 0 < r i)
    (hr_left : r ᵥ* A.outLaplacian = 0) {j : Fin N}
    (hj : symWeightedLaplacianEigenvalues A r j = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ (⇑(symWeightedLaplacianBasis A r j) : Fin N → ℝ) = fun _ ↦ c := by
  let b := symWeightedLaplacianBasis A r
  have hL : symWeightedLaplacian A r *ᵥ ⇑(b j) = 0 := by
    rw [symWeightedLaplacianBasis_mulVec, hj, zero_smul]
  obtain ⟨i₀⟩ := hG.nonempty_agents
  have hc_eq : (⇑(b j) : Fin N → ℝ) = fun _ ↦ ⇑(b j) i₀ :=
    funext fun i ↦ (symWeightedLaplacian_mulVec_eq_zero_iff hG hr_pos hr_left).mp hL i i₀
  refine ⟨⇑(b j) i₀, fun hc0 ↦ ?_, hc_eq⟩
  have hzero : b j = 0 := PiLp.ext fun i ↦ by change ⇑(b j) i = 0; rw [hc_eq, hc0]
  have hn := b.orthonormal.1 j; simp [hzero] at hn

private lemma symWeightedLaplacianEigenvalues_eq_zero_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {r : Fin N → ℝ} (hG : AssumpGraph A) (hr_pos : ∀ i : Fin N, 0 < r i)
    (hr_left : r ᵥ* A.outLaplacian = 0) (k : Fin N) :
    symWeightedLaplacianEigenvalues A r k = 0 ↔
      k = ⟨0, Fin.pos_iff_nonempty.mpr hG.nonempty_agents⟩ := by
  have hN0 : 0 < N := Fin.pos_iff_nonempty.mpr hG.nonempty_agents
  let z0 : Fin N := ⟨0, hN0⟩; let b := symWeightedLaplacianBasis A r
  refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ symWeightedLaplacianEigenvalues_zero hG hr_pos hr_left⟩
  by_contra hne
  obtain ⟨c₀, hc₀, hfc₀⟩ := basis_const_of_eigenvalue_zero hG hr_pos hr_left
    (symWeightedLaplacianEigenvalues_zero hG hr_pos hr_left)
  obtain ⟨c₁, hc₁, hfc₁⟩ := basis_const_of_eigenvalue_zero hG hr_pos hr_left hk
  have horth : (b z0).ofLp ⬝ᵥ (b k).ofLp = 0 :=
    ofLp_dotProduct (b z0) (b k) ▸ b.orthonormal.2 (Ne.symm hne)
  rw [hfc₀, hfc₁, dotProduct] at horth
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at horth
  exact absurd horth (mul_ne_zero (Nat.cast_ne_zero.mpr hN0.ne') (mul_ne_zero hc₀ hc₁))

/-- When `1 < N`, the second eigenvalue `λ₂` of `symWeightedLaplacian A r` satisfies `0 < λ₂`. -/
theorem symWeightedLaplacianEigenvalues_one_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {r : Fin N → ℝ} (hG : AssumpGraph A) (hr_pos : ∀ i : Fin N, 0 < r i)
    (hr_left : r ᵥ* A.outLaplacian = 0) (hN : 1 < N) :
    0 < symWeightedLaplacianEigenvalues A r ⟨1, hN⟩ := by
  have hnn := symWeightedLaplacianEigenvalues_nonneg hG.nonneg (fun i ↦ (hr_pos i).le)
    hr_left ⟨1, hN⟩
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ?_)
  exact Nat.one_ne_zero (congrArg Fin.val
    ((symWeightedLaplacianEigenvalues_eq_zero_iff hG hr_pos hr_left ⟨1, hN⟩).mp h0))

/-- For every index `k ≠ 0`, `λ₂ ≤ λ_k`. -/
theorem symWeightedLaplacianEigenvalues_one_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N → ℝ) (hN : 1 < N) {k : Fin N} (hk : k ≠ ⟨0, Nat.zero_lt_of_lt hN⟩) :
    symWeightedLaplacianEigenvalues A r ⟨1, hN⟩ ≤ symWeightedLaplacianEigenvalues A r k :=
  symWeightedLaplacianEigenvalues_mono A r (by
    change 1 ≤ k.val; have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h); omega)

/-- Orthogonal projection `(I_N - (1/N) 1_N 1_Nᵀ) ⊗ I_q` onto the consensus complement. -/
noncomputable def consensusOrthProj {N q : ℕ} (Y : Fin N × Fin q → ℝ) : Fin N × Fin q → ℝ :=
  fun ik ↦ Y ik - (∑ j : Fin N, Y (j, ik.2)) / (N : ℝ)

/-- Definitional expansion of `consensusOrthProj`. -/
theorem consensusOrthProj_def {N q : ℕ} (Y : Fin N × Fin q → ℝ) :
    consensusOrthProj Y = fun ik ↦ Y ik - (∑ j : Fin N, Y (j, ik.2)) / (N : ℝ) := by rfl

/-- Componentwise expansion of `consensusOrthProj`. -/
@[simp, grind =]
theorem consensusOrthProj_apply {N q : ℕ} (Y : Fin N × Fin q → ℝ) (i : Fin N) (k : Fin q) :
    consensusOrthProj Y (i, k) = Y (i, k) - (∑ j : Fin N, Y (j, k)) / (N : ℝ) := by rfl

/-- Flatten a family `v : Fin N → Fin q → ℝ` into `Fin N × Fin q → ℝ`. -/
def stackProd {N q : ℕ} (v : Fin N → Fin q → ℝ) : Fin N × Fin q → ℝ := fun ik ↦ v ik.1 ik.2

/-- Componentwise expansion of `stackProd`. -/
@[simp, grind =]
theorem stackProd_apply {N q : ℕ} (v : Fin N → Fin q → ℝ) (i : Fin N) (k : Fin q) :
    stackProd v (i, k) = v i k := by rfl

/-- `consensusOrthProj` is nonexpansive: `‖consensusOrthProj Y‖² ≤ ‖Y‖²`. -/
theorem consensusOrthProj_dotProduct_le {N q : ℕ} (Y : Fin N × Fin q → ℝ) :
    consensusOrthProj Y ⬝ᵥ consensusOrthProj Y ≤ Y ⬝ᵥ Y := by
  by_cases hN0 : N = 0
  · subst hN0; simp [dotProduct]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let avg : ℝ := (∑ j : Fin N, Y (j, k)) / (N : ℝ)
  have hsum : ∑ i : Fin N, Y (i, k) = (N : ℝ) * avg := by simp only [avg]; field_simp
  have hterm : ∀ i, consensusOrthProj Y (i, k) * consensusOrthProj Y (i, k) =
      Y (i, k) * Y (i, k) - 2 * avg * Y (i, k) + avg ^ 2 := fun i ↦ by
    simp only [consensusOrthProj_apply, avg]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
  nlinarith [mul_nonneg (Nat.cast_nonneg N) (sq_nonneg avg)]

private lemma dotProduct_symWeightedLaplacian_1d_ge {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {r : Fin N → ℝ} (hG : AssumpGraph A) (hr_pos : ∀ i : Fin N, 0 < r i)
    (hr_left : r ᵥ* A.outLaplacian = 0) (hN : 1 < N) (y : Fin N → ℝ) :
    symWeightedLaplacianEigenvalues A r ⟨1, hN⟩ *
        ((fun i ↦ y i - (∑ j : Fin N, y j) / (N : ℝ)) ⬝ᵥ
          (fun i ↦ y i - (∑ j : Fin N, y j) / (N : ℝ))) ≤
      y ⬝ᵥ symWeightedLaplacian A r *ᵥ y := by
  let z0 : Fin N := ⟨0, Nat.zero_lt_of_lt hN⟩; let b := symWeightedLaplacianBasis A r
  obtain ⟨c₀, -, hfc₀⟩ := basis_const_of_eigenvalue_zero hG hr_pos hr_left
    (symWeightedLaplacianEigenvalues_zero hG hr_pos hr_left)
  have hc₀_sq : c₀ ^ 2 = (N : ℝ)⁻¹ := by
    have hsq := ofLp_dotProduct_self (b z0)
    rw [b.orthonormal.1 z0, one_pow, dotProduct, show (b z0).ofLp = fun _ ↦ c₀ from hfc₀] at hsq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sq] at hsq
    exact eq_inv_of_mul_eq_one_right (by linarith)
  let v := WithLp.toLp 2 y; let w := v - ⟪b z0, v⟫ • b z0
  have hw_eq : (w.ofLp : Fin N → ℝ) = fun i ↦ y i - (∑ j : Fin N, y j) / (N : ℝ) := by
    have hinner : ⟪b z0, v⟫ = c₀ * ∑ j : Fin N, y j := by
      rw [← ofLp_dotProduct]; change (b z0).ofLp ⬝ᵥ y = c₀ * ∑ j : Fin N, y j
      rw [show (b z0).ofLp = fun _ ↦ c₀ from hfc₀]; simp [dotProduct, Finset.mul_sum]
    ext i; simp only [w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hinner, v]
    change y i - c₀ * (∑ j : Fin N, y j) * ⇑(b z0) i = y i - (∑ j : Fin N, y j) / (N : ℝ)
    rw [congrFun hfc₀ i, show y i - c₀ * (∑ j, y j) * c₀ = y i - c₀ ^ 2 * ∑ j, y j by ring,
      hc₀_sq, inv_mul_eq_div]
  have hw_dot : (w.ofLp : Fin N → ℝ) ⬝ᵥ w.ofLp = ∑ k ∈ Finset.univ.erase z0, ⟪b k, v⟫ ^ 2 := by
    have hp := b.sum_sq_norm_inner_right w; simp only [Real.norm_eq_abs, sq_abs] at hp
    rw [ofLp_dotProduct_self w, ← hp, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
      show ⟪b z0, w⟫ = 0 by simp [w, inner_sub_right, inner_smul_right, b.orthonormal.1 z0],
      sq, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [w, inner_sub_right, inner_smul_right, b.orthonormal.2 (Finset.ne_of_mem_erase hk)]
  rw [← hw_eq, hw_dot, Finset.mul_sum, dotProduct_symWeightedLaplacian_basis,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
    symWeightedLaplacianEigenvalues_zero hG hr_pos hr_left, zero_mul, zero_add]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
    (symWeightedLaplacianEigenvalues_one_le A r hN (Finset.ne_of_mem_erase hk)) (sq_nonneg _)

/-- **Kronecker-Laplacian spectral-gap bound (`arXiv.tex:385-395`)**: for `1 < N`,
`λ₂ ‖consensusOrthProj Y‖² ≤ Yᵀ (L̄ ⊗ I_q) Y`. -/
theorem dotProduct_symWeightedLaplacian_kronecker_ge {N q : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {r : Fin N → ℝ} (hG : AssumpGraph A)
    (hr_pos : ∀ i : Fin N, 0 < r i) (hr_left : r ᵥ* A.outLaplacian = 0)
    (hN : 1 < N) (Y : Fin N × Fin q → ℝ) :
    symWeightedLaplacianEigenvalues A r ⟨1, hN⟩ *
        (consensusOrthProj Y ⬝ᵥ consensusOrthProj Y) ≤
      Y ⬝ᵥ ((symWeightedLaplacian A r ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ Y) := by
  rw [dotProduct_kronecker_one_eq_sum]
  have hdot : consensusOrthProj Y ⬝ᵥ consensusOrthProj Y = ∑ k : Fin q,
      (fun i ↦ Y (i, k) - (∑ j, Y (j, k)) / (N : ℝ)) ⬝ᵥ
        (fun i ↦ Y (i, k) - (∑ j, Y (j, k)) / (N : ℝ)) := by
    simp only [dotProduct, Fintype.sum_prod_type, consensusOrthProj_apply]; rw [Finset.sum_comm]
  rw [hdot, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    dotProduct_symWeightedLaplacian_1d_ge hG hr_pos hr_left hN (fun i ↦ Y (i, k))

/-- Positive spectral-gap parameter for all `N ≥ 1` (`λ₂` when `1 < N`, `1` when `N ≤ 1`). -/
noncomputable def spectralGap {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) : ℝ :=
  if hN : 1 < N then symWeightedLaplacianEigenvalues A r ⟨1, hN⟩ else 1

/-- Under `AssumpGraph A`, `r > 0`, `r ᵥ* L = 0`, `0 < spectralGap A r` for every `N ≥ 1`. -/
theorem spectralGap_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {r : Fin N → ℝ}
    (hG : AssumpGraph A) (hr_pos : ∀ i : Fin N, 0 < r i)
    (hr_left : r ᵥ* A.outLaplacian = 0) : 0 < spectralGap A r := by
  dsimp only [spectralGap]; split_ifs with hN
  exacts [symWeightedLaplacianEigenvalues_one_pos hG hr_pos hr_left hN, zero_lt_one]

/-- Universal (`N ≥ 1`) Kronecker-Laplacian spectral-gap bound. -/
theorem spectralGap_mul_consensusOrthProj_le {N q : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {r : Fin N → ℝ} (hG : AssumpGraph A) (hr_pos : ∀ i : Fin N, 0 < r i)
    (hr_left : r ᵥ* A.outLaplacian = 0) (Y : Fin N × Fin q → ℝ) :
    spectralGap A r * (consensusOrthProj Y ⬝ᵥ consensusOrthProj Y) ≤
      Y ⬝ᵥ ((symWeightedLaplacian A r ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ Y) := by
  dsimp only [spectralGap]; split_ifs with hN
  · exact dotProduct_symWeightedLaplacian_kronecker_ge hG hr_pos hr_left hN Y
  · have hN1 : N = 1 := by have hpos : 0 < N := Fin.pos_iff_nonempty.mpr hG.nonempty_agents; omega
    have hproj0 : consensusOrthProj Y = 0 := by
      subst hN1; ext ⟨i, k⟩; rw [Fin.eq_zero i]; simp [consensusOrthProj_apply]
    rw [hproj0, dotProduct_zero, mul_zero, dotProduct_kronecker_one_eq_sum]
    have hpsd := posSemidef_symWeightedLaplacian hG.nonneg (fun i ↦ (hr_pos i).le) hr_left
    exact Finset.sum_nonneg fun k _ ↦ by
      simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (fun i ↦ Y (i, k))

/-- **Cross-term bound (`arXiv.tex:397-414`)**: when `∑ i, r i • V i = 0` and `0 ≤ r i ≤ 1`,
`|Yᵀ (R ⊗ I_q) stackProd V| ≤ ‖consensusOrthProj Y‖ ‖stackProd V‖`. -/
theorem abs_dotProduct_diag_kronecker_le {N q : ℕ} {r : Fin N → ℝ}
    (hr_nn : ∀ i : Fin N, 0 ≤ r i) (hr_le : ∀ i : Fin N, r i ≤ 1)
    {V : Fin N → Fin q → ℝ} (hv : ∑ i : Fin N, r i • V i = 0) (Y : Fin N × Fin q → ℝ) :
    |Y ⬝ᵥ ((Matrix.diagonal r ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ stackProd V)| ≤
      eucNorm (consensusOrthProj Y) * eucNorm (stackProd V) := by
  let Z := (Matrix.diagonal r ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ stackProd V
  have hZ : ∀ i k, Z (i, k) = r i * V i k := fun i k ↦ by
    simp [Z, kronecker_one_mulVec_apply, Matrix.mulVec_diagonal]
  have hshift : Y ⬝ᵥ Z = consensusOrthProj Y ⬝ᵥ Z := by
    simp only [dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hvk : ∑ i : Fin N, r i * V i k = 0 := by
      simpa [Finset.sum_apply, smul_eq_mul] using congrFun hv k
    simp_rw [consensusOrthProj_apply, hZ, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hvk, mul_zero, sub_zero]
  have hZ_norm : eucNorm Z ≤ eucNorm (stackProd V) := by
    rw [← sq_le_sq₀ (eucNorm_nonneg Z) (eucNorm_nonneg _), eucNorm_sq, eucNorm_sq]
    simp only [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    rw [hZ i k, stackProd_apply, show r i * V i k * (r i * V i k) = r i ^ 2 * (V i k * V i k)
      by ring]
    exact mul_le_of_le_one_left (mul_self_nonneg _) (by nlinarith [hr_nn i, hr_le i])
  exact (hshift ▸ abs_dotProduct_le_eucNorm (consensusOrthProj Y) Z).trans
    (mul_le_mul_of_nonneg_left hZ_norm (eucNorm_nonneg _))

end SymWeightedLaplacian

section ExpNegOutLaplacian

/-- For `t ≥ 0`, `exp(-t L)` is row-stochastic. -/
theorem isStochasticMatrix_exp_neg_outLaplacian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsStochasticMatrix (NormedSpace.exp (t • (-A.outLaplacian))) :=
  Matrix.isStochasticMatrix_exp_smul (negOutLaplacian_isMarkovGenerator hG.nonneg) ht

/-- For `t ≥ 0`, every entry of `exp(-t L)` is nonnegative. -/
theorem exp_neg_outLaplacian_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    0 ≤ NormedSpace.exp (t • (-A.outLaplacian)) i j :=
  (isStochasticMatrix_exp_neg_outLaplacian hG ht).nonneg i j

/-- Every row of `exp(-t L)` sums to `1`. -/
theorem sum_exp_neg_outLaplacian_row {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) (t : ℝ) (i : Fin N) :
    ∑ j : Fin N, NormedSpace.exp (t • (-A.outLaplacian)) i j = 1 :=
  Matrix.sum_exp_smul_row_eq_one (negOutLaplacian_isMarkovGenerator hG.nonneg).row_sum t i

/-- For `t ≥ 0` (in particular `t > 0`), every diagonal entry of `exp(-t L)` is strictly
positive. -/
theorem exp_neg_outLaplacian_diag_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    0 < NormedSpace.exp (t • (-A.outLaplacian)) i i := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  have hQ := negOutLaplacian_isMarkovGenerator hG.nonneg
  have hge := Matrix.exp_smul_ge_exp_neg_mul_one hQ (Matrix.maxDepartureRate_nonneg hQ.isMetzler)
    (fun j ↦ Matrix.departureRate_le_maxDepartureRate (-A.outLaplacian) j) ht i i
  rw [Matrix.one_apply_eq, mul_one] at hge
  exact (Real.exp_pos _).trans_le hge

private lemma l1_vecMul_stochastic_contraction {S : Type*} [Fintype S]
    {M : Matrix S S ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M) {u : S → ℝ}
    (hu : ∑ i : S, u i = 0) :
    ∑ j : S, |(u ᵥ* M) j| ≤ (1 - M.doeblinColSum) * ∑ i : S, |u i| := by
  calc ∑ j : S, |(u ᵥ* M) j|
      = ∑ j : S, |∑ i : S, u i * (M i j - M.colInf j)| := Finset.sum_congr rfl fun j _ ↦ by
          simp only [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib,
            ← Finset.sum_mul, hu, zero_mul, sub_zero]
    _ ≤ ∑ j : S, ∑ i : S, |u i| * (M i j - M.colInf j) := Finset.sum_le_sum fun j _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Matrix.colInf_le M i j))])
    _ = ∑ i : S, |u i| * ∑ j : S, (M i j - M.colInf j) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (1 - M.doeblinColSum) * ∑ i : S, |u i| := by
          simp_rw [Finset.sum_sub_distrib, hM.row_sum, Matrix.doeblinColSum_def,
            ← Finset.sum_mul, mul_comm]

private lemma l1_vecMul_pow_stochastic_contraction {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M) (δ_bnd : ℝ)
    (hδ0 : 0 ≤ δ_bnd) (hδ_le : 1 - M.doeblinColSum ≤ δ_bnd) :
    ∀ (m : ℕ) (u : S → ℝ), ∑ i : S, u i = 0 →
      ∑ j : S, |(u ᵥ* M ^ m) j| ≤ δ_bnd ^ m * ∑ i : S, |u i|
  | 0, u, _ => by simp
  | m + 1, u, hu => by
    have ih := l1_vecMul_pow_stochastic_contraction hM δ_bnd hδ0 hδ_le m (u ᵥ* M) (by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hM.row_sum, mul_one]; exact hu)
    rw [Matrix.vecMul_vecMul, ← pow_succ'] at ih
    exact (ih.trans (mul_le_mul_of_nonneg_left ((l1_vecMul_stochastic_contraction hM hu).trans
      (mul_le_mul_of_nonneg_right hδ_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
      (pow_nonneg hδ0 m))).trans_eq (by ring)

/-- Under `AssumpGraph A`, rows of `exp(-t L)` converge exponentially fast in `ℓ¹` to
`leftEigenvector A`. -/
theorem exp_neg_outLaplacian_l1_exp_converges {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) :
    ∃ C > 0, ∃ α > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ i : Fin N,
      ∑ j : Fin N, |NormedSpace.exp (t • (-A.outLaplacian)) i j - leftEigenvector A j| ≤
        C * Real.exp (-α * t) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  let Q := -A.outLaplacian; let r := leftEigenvector A
  have hQ := negOutLaplacian_isMarkovGenerator hG.nonneg
  have hQirr := negOutLaplacian_isIrreducibleGenerator hG
  by_cases hsub : Subsingleton (Fin N)
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {t} _ i ↦ ?_⟩
    have hu : Finset.univ = ({i} : Finset (Fin N)) := by ext j; simp [Subsingleton.elim j i]
    have hexp : NormedSpace.exp (t • Q) i i = 1 := by
      have hs := sum_exp_neg_outLaplacian_row hG t i; rwa [hu, Finset.sum_singleton] at hs
    have hr : r i = 1 := by have hs := sum_leftEigenvector hG; rwa [hu, Finset.sum_singleton] at hs
    change ∑ j : Fin N, |NormedSpace.exp (t • Q) i j - r j| ≤ 1 * Real.exp (-1 * t)
    rw [hu, Finset.sum_singleton, hexp, hr, sub_self, abs_zero]; positivity
  · have : Nontrivial (Fin N) := not_subsingleton_iff_nontrivial.mp hsub
    let Λ : ℝ := Q.maxDepartureRate + 1
    have hΛ_pos : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := Fin N)]
    have hΛ_gt : ∀ i : Fin N, Matrix.departureRate Q i < Λ := fun i ↦ by
      linarith [Matrix.departureRate_le_maxDepartureRate Q i]
    have hIrr := ((Matrix.isIrreducibleGenerator_iff_isMarkovGenerator_and_isIrreducible_offDiagPart
      Q).mp hQirr).2
    obtain ⟨-, k, _, hk_pos⟩ := hQ.isPrimitive_uniformizedChain_of_isIrreducible hIrr hΛ_gt
    let M₁ := NormedSpace.exp ((1 : ℝ) • Q)
    have hM₁_sto := Matrix.isStochasticMatrix_exp_smul hQ zero_le_one
    have hM₁_pos : ∀ i j : Fin N, 0 < M₁ i j := fun i j ↦
      (mul_pos (mul_pos (Real.exp_pos _) (div_pos (pow_pos (by linarith) k)
        (Nat.cast_pos.mpr k.factorial_pos))) (hk_pos i j)).trans_le
          (le_hasSum (Matrix.hasSum_exp_smul_uniformizedChain_apply Q hΛ_pos.ne' 1 i j) k
            fun n _ ↦ mul_nonneg (by positivity) ((Matrix.isStochasticMatrix_uniformizedChain_pow
              hQ hΛ_pos (fun a ↦ (hΛ_gt a).le) n).nonneg i j))
    let δ : ℝ := M₁.doeblinColSum
    have hδ_pos : 0 < δ := Matrix.doeblinColSum_pos_of_exists_pos_col hM₁_sto.nonneg
      ⟨Classical.arbitrary (Fin N), fun i ↦ hM₁_pos i _⟩
    have hδ_le_one : δ ≤ 1 := by
      let i₀ := Classical.arbitrary (Fin N)
      have hle : ∑ j : Fin N, M₁.colInf j ≤ ∑ j : Fin N, M₁ i₀ j :=
        Finset.sum_le_sum fun j _ ↦ Matrix.colInf_le M₁ i₀ j
      rwa [← Matrix.doeblinColSum_def, hM₁_sto.row_sum i₀] at hle
    let θ : ℝ := 1 - δ / 2
    have hθ : 0 < θ ∧ θ < 1 ∧ 1 - δ ≤ θ := by
      dsimp only [θ]; exact ⟨by linarith, by linarith, by linarith⟩
    let α : ℝ := -Real.log θ
    have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hθ.1 hθ.2.1)
    refine ⟨2 * Real.exp α, by positivity, α, hα_pos, fun {t} ht i ↦ ?_⟩
    let m : ℕ := Nat.floor t; let s : ℝ := t - (m : ℝ)
    have hsplit : NormedSpace.exp (t • Q) = NormedSpace.exp (s • Q) * M₁ ^ m := by
      have hexp_pow : ∀ n : ℕ, NormedSpace.exp ((n : ℝ) • Q) = M₁ ^ n := Nat.rec (by simp)
        fun n ih ↦ by rw [Nat.cast_succ, Matrix.exp_add_smul, ih, pow_succ]
      conv_lhs => rw [show t = s + (m : ℝ) by simp [s], Matrix.exp_add_smul, hexp_pow]
    let μ₀ : Fin N → ℝ := NormedSpace.exp (s • Q) i
    have hμ₀_sto := Matrix.isStochasticMatrix_exp_smul hQ (sub_nonneg.mpr (Nat.floor_le ht))
    have hrM₁ : ∀ n : ℕ, r ᵥ* M₁ ^ n = r := Nat.rec (by simp) fun n ih ↦ by
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
      exact Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero
        (by rw [Matrix.vecMul_neg, leftEigenvector_vecMul_outLaplacian hG, neg_zero]) 1
    have hrow_diff : ∀ j, NormedSpace.exp (t • Q) i j - r j = ((μ₀ - r) ᵥ* M₁ ^ m) j := fun j ↦ by
      rw [show NormedSpace.exp (t • Q) i j = (μ₀ ᵥ* M₁ ^ m) j by rw [hsplit]; rfl,
        show r j = (r ᵥ* M₁ ^ m) j by rw [hrM₁ m], Matrix.sub_vecMul, Pi.sub_apply]
    have hl1_init : ∑ k : Fin N, |(μ₀ - r) k| ≤ 2 := by
      calc ∑ k : Fin N, |(μ₀ - r) k| ≤ ∑ k : Fin N, (μ₀ k + r k) :=
            Finset.sum_le_sum fun k _ ↦ (abs_sub (μ₀ k) (r k)).trans_eq (by
              rw [abs_of_nonneg (hμ₀_sto.nonneg i k), abs_of_nonneg (leftEigenvector_pos hG k).le])
        _ = 2 := by
            rw [Finset.sum_add_distrib, hμ₀_sto.row_sum i, sum_leftEigenvector hG]
            exact one_add_one_eq_two
    have hpow_le : θ ^ m ≤ Real.exp α * Real.exp (-α * t) := by
      rw [show θ = Real.exp (-α) by simp [α, Real.exp_log hθ.1], ← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Nat.lt_floor_add_one t, hα_pos])
    calc ∑ j : Fin N, |NormedSpace.exp (t • Q) i j - r j|
        = ∑ j : Fin N, |((μ₀ - r) ᵥ* M₁ ^ m) j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hrow_diff j]
      _ ≤ θ ^ m * ∑ k : Fin N, |(μ₀ - r) k| :=
          l1_vecMul_pow_stochastic_contraction hM₁_sto θ hθ.1.le hθ.2.2 m (μ₀ - r) (by
            change ∑ k : Fin N, (μ₀ k - r k) = 0
            rw [Finset.sum_sub_distrib, hμ₀_sto.row_sum i, sum_leftEigenvector hG, sub_self])
      _ ≤ θ ^ m * 2 := mul_le_mul_of_nonneg_left hl1_init (pow_nonneg hθ.1.le m)
      _ ≤ 2 * Real.exp α * Real.exp (-α * t) := by linarith [hpow_le]

/-- Under `AssumpGraph A`, every entry of `exp(-t L)` converges exponentially fast to `r_j`. -/
theorem exp_neg_outLaplacian_exp_converges {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) :
    ∃ C > 0, ∃ α > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ i j : Fin N,
      |NormedSpace.exp (t • (-A.outLaplacian)) i j - leftEigenvector A j| ≤
        C * Real.exp (-α * t) := by
  obtain ⟨C, hC, α, hα, hbound⟩ := exp_neg_outLaplacian_l1_exp_converges hG
  exact ⟨C, hC, α, hα, fun {t} ht i j ↦
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (hbound ht i)⟩

/-- Under `AssumpGraph A`, `lim_{t → ∞} exp(-t L) = 1_N rᵀ`. -/
theorem tendsto_exp_neg_outLaplacian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • (-A.outLaplacian)))
      atTop (𝓝 (Matrix.of fun _ j ↦ leftEigenvector A j)) := by
  obtain ⟨C, -, α, hα, hbound⟩ := exp_neg_outLaplacian_exp_converges hG
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-α * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [Real.norm_eq_abs, Matrix.of_apply] using hbound ht i j

/-- **Lemma 1 (``, `arXiv.tex:106-116`)**: under `AssumpGraph A`,
`r := leftEigenvector A` satisfies `r > 0`, `rᵀ L = 0`, `∑ i, r_i = 1`, `L̄ = (R L + Lᵀ R) / 2`
is positive semidefinite with ordered eigenvalues `0 = λ₁ < λ₂ ≤ ... ≤ λ_N`, and for `t > 0`,
`exp(-t L)` is nonnegative with positive diagonal entries and converges to `1_N rᵀ` as `t → ∞`. -/
theorem lemma1_graph_theory {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hG : AssumpGraph A) :
    let r := leftEigenvector A;
    ((∀ i : Fin N, 0 < r i) ∧ r ᵥ* A.outLaplacian = 0 ∧ ∑ i : Fin N, r i = 1) ∧
      ((symWeightedLaplacian A r).PosSemidef ∧
        symWeightedLaplacianEigenvalues A r ⟨0, Fin.pos_iff_nonempty.mpr hG.nonempty_agents⟩ = 0 ∧
        Monotone (symWeightedLaplacianEigenvalues A r) ∧
        ∀ hN : 1 < N, 0 < symWeightedLaplacianEigenvalues A r ⟨1, hN⟩) ∧
      ((∀ {t : ℝ}, 0 < t →
          (∀ i j : Fin N, 0 ≤ NormedSpace.exp (t • (-A.outLaplacian)) i j) ∧
          (∀ i : Fin N, 0 < NormedSpace.exp (t • (-A.outLaplacian)) i i)) ∧
        Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • (-A.outLaplacian)))
          atTop (𝓝 (Matrix.of fun _ j ↦ r j))) := by
  have hp := leftEigenvector_pos hG; have hl := leftEigenvector_vecMul_outLaplacian hG
  exact ⟨⟨hp, hl, sum_leftEigenvector hG⟩,
    ⟨posSemidef_symWeightedLaplacian hG.nonneg (fun i ↦ (hp i).le) hl,
      symWeightedLaplacianEigenvalues_zero hG hp hl, symWeightedLaplacianEigenvalues_mono A _,
      fun hN ↦ symWeightedLaplacianEigenvalues_one_pos hG hp hl hN⟩,
    ⟨fun {_t} ht ↦ ⟨exp_neg_outLaplacian_nonneg hG ht.le, exp_neg_outLaplacian_diag_pos hG ht.le⟩,
      tendsto_exp_neg_outLaplacian hG⟩⟩

end ExpNegOutLaplacian

end Papers.arxiv_2111_08471
