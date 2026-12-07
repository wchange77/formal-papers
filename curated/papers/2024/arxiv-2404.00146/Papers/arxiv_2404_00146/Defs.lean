module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiyuan Yu, Jia He, Maggie Cheng, "Fast
   Orthogonal Matching Pursuit through Successive Regression", arXiv:2404.00146 (v1),
   https://arxiv.org/abs/2404.00146. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Dictionary Setup, Optimization Problems, Greedy Ratios, Coherence, and Flop Counts

Core definitions and foundational lemmas for sparse signal recovery and approximation via
Orthogonal Matching Pursuit through Successive Regression (OMP-SR) and Blocked Successive
Regression (BSR):

- Dictionaries $\Phi \in \mathbb{R}^{N \times d}$ with unit-norm columns, signal support,
  canonical $\ell_0$ and $\ell_1$ norms (`EuclideanSpace.l0Norm`, `EuclideanSpace.l1Norm`),
  column submatrices $\Phi_S$, canonical zero-extension (`LinearIsometry.piLpExtendByZero`),
  and restriction maps between $\mathbb{R}^S$ and $\mathbb{R}^d$.
- Sparse recovery and approximation problems `(BP)`, `(MOF)`, `(OMP)`, and `(Sparse Approximation)`
  together with Moore–Penrose pseudoinverse least-squares orthogonality, uniqueness, and noisy
  residual bounds.
- Canonical matrix operator norms `Matrix.l1OpNorm` ($\|A\|_1$) and `Matrix.linftyOpNorm`
  ($\|A\|_\infty$), including $\|A^\top\|_\infty = \|A\|_1$.
- Block greedy choice ratios $\rho_c(\boldsymbol{r})$ and
  $\rho_c^{\mathrm{step}}(\boldsymbol{r}, \Gamma)$, and weak greedy choice ratio
  $\rho(\boldsymbol{r})$.
- Dictionary mutual coherence $\mu$ and cumulative coherence function $\mu_1(m)$.
- Iteration operation counts comparing QR-based OMP and OMP-SR.

## Main declarations

- `Papers.arxiv_2404_00146.IsUnitColumnDictionary`,
  `Papers.arxiv_2404_00146.signalSupport`,
  `Papers.arxiv_2404_00146.card_signalSupport_eq_l0Norm`,
  `Papers.arxiv_2404_00146.IsSparse`, `Papers.arxiv_2404_00146.IsExactSparse`,
  `Papers.arxiv_2404_00146.submatrixCols`,
  `Papers.arxiv_2404_00146.restrictTo`,
  `Papers.arxiv_2404_00146.toEuclideanLin_piLpExtendByZero`.
- `Papers.arxiv_2404_00146.IsBasisPursuitSolution`,
  `Papers.arxiv_2404_00146.IsMethodOfFramesSolution`,
  `Papers.arxiv_2404_00146.IsSubspaceLeastSquares`,
  `Papers.arxiv_2404_00146.IsSparseApproxSolution`,
  `Papers.arxiv_2404_00146.pinvLeastSquares`,
  `Papers.arxiv_2404_00146.pinvLeastSquares_isSubspaceLeastSquares`,
  `Papers.arxiv_2404_00146.pinv_isMethodOfFramesSolution`,
  `Papers.arxiv_2404_00146.exists_isSparseApproxSolution`,
  `Papers.arxiv_2404_00146.isSparseApproxSolution_norm_sub_le`.
- `Papers.arxiv_2404_00146.l1OpNorm_le_iff`, `Papers.arxiv_2404_00146.sum_abs_le_l1OpNorm`.
- `Papers.arxiv_2404_00146.blockCorrNorm`, `Papers.arxiv_2404_00146.strongGreedyRatio`,
  `Papers.arxiv_2404_00146.stepGreedyRatio`, `Papers.arxiv_2404_00146.maxAbsCorr`,
  `Papers.arxiv_2404_00146.weakGreedyRatio`.
- `Papers.arxiv_2404_00146.cumulativeCoherence`,
  `Papers.arxiv_2404_00146.cumulativeCoherence_mono`,
  `Papers.arxiv_2404_00146.cumulativeCoherence_le_nat_mul_mutualCoherence`.
- `Papers.arxiv_2404_00146.qrOmpTotalFlops`, `Papers.arxiv_2404_00146.ompSrTotalFlops`,
  `Papers.arxiv_2404_00146.ompSrTotalFlops_add_le_qrOmpTotalFlops`.

## Source correspondence

- Section 1 (`introduction.tex`): `(BP)`, `(MOF)`, `(OMP)`, `(Sparse Approximation)`,
  and operator norms $\|A\|_1, \|A\|_\infty$.
- Section 2 (`model.tex`, `tbl:flops-qr`, `tbl:flops-sr`): operation counts for QR-based OMP
  and OMP-SR.
- Section 3 (`shorttheory.tex`) and Appendices C–E (`appendix.tex`): $\rho_c(\boldsymbol{r})$,
  $\rho(\boldsymbol{r})$, $\mu$, and $\mu_1(m)$.

## Formalization Notes

None in the definitions themselves; `stepGreedyRatio` provides the unselected-column restriction
needed to repair the strong greedy condition when $c \nmid k$.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00146

/-! ### Helper for finite suprema bounded below by zero -/

private lemma bddAbove_insert_zero_image {α : Type*} (s : Finset α) (f : α → ℝ) :
    BddAbove (insert (0 : ℝ) (f '' (s : Set α))) := by
  classical
  rw [← Finset.coe_image]
  exact (s.image f).bddAbove.insert 0

private lemma zero_le_sSup_insert_zero_image {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ sSup (insert (0 : ℝ) (f '' (s : Set α))) :=
  le_csSup (bddAbove_insert_zero_image s f) (Set.mem_insert 0 _)

private lemma sSup_insert_zero_image_le_iff {α : Type*} (s : Finset α) (f : α → ℝ)
    {C : ℝ} (hC : 0 ≤ C) :
    sSup (insert (0 : ℝ) (f '' (s : Set α))) ≤ C ↔ ∀ x ∈ s, f x ≤ C := by
  rw [csSup_le_iff (bddAbove_insert_zero_image s f) (Set.insert_nonempty 0 _)]
  simp only [Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, forall_eq_or_imp,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact and_iff_right hC

private lemma exists_mem_eq_sSup_insert_zero_image {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∃ x ∈ s, f x = sSup (insert (0 : ℝ) (f '' (s : Set α))) := by
  obtain ⟨x₀, hx₀, hmax⟩ := s.exists_max_image f hs
  refine ⟨x₀, hx₀, le_antisymm
    (le_csSup (bddAbove_insert_zero_image s f) (Set.mem_insert_of_mem 0 ⟨x₀, hx₀, rfl⟩))
    ((sSup_insert_zero_image_le_iff s f (hf x₀ hx₀)).mpr hmax)⟩

private lemma setOf_exists_mem_eq_image {α : Type*} (s : Finset α) (f : α → ℝ) :
    {c : ℝ | ∃ x ∈ s, c = f x} = f '' (s : Set α) := by
  ext c
  simp [eq_comm]

/-! ### Section 1: Dictionaries, Support, Submatrices, and Zero Extensions -/

/-- A dictionary $\Phi \in \mathbb{R}^{N \times d}$ has normalized unit columns if every column
has Euclidean norm $1$. -/
def IsUnitColumnDictionary {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) : Prop :=
  ∀ j : Fin d, ‖Φ.colEuclidean j‖ = 1

/-- Definitional equivalence for `IsUnitColumnDictionary`. -/
theorem isUnitColumnDictionary_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) :
    IsUnitColumnDictionary Φ ↔ ∀ j : Fin d, ‖Φ.colEuclidean j‖ = 1 :=
  Iff.rfl

/-- Characterization of `IsUnitColumnDictionary`. -/
@[simp, grind =]
theorem isUnitColumnDictionary_iff {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} :
    IsUnitColumnDictionary Φ ↔ ∀ j : Fin d, ‖Φ.colEuclidean j‖ = 1 :=
  Iff.rfl

/-- The support of a signal $\boldsymbol{x} \in \mathbb{R}^d$, i.e., the set of indices where
$x_j \ne 0$. -/
noncomputable def signalSupport {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ x j ≠ 0

/-- Definitional formula for `signalSupport`. -/
theorem signalSupport_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    signalSupport x = Finset.univ.filter fun j ↦ x j ≠ 0 :=
  rfl

/-- Membership characterization for `signalSupport`. -/
@[simp, grind =]
theorem mem_signalSupport_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {j : Fin d} :
    j ∈ signalSupport x ↔ x j ≠ 0 := by
  simp [signalSupport]

/-- The support cardinality equals the canonical `EuclideanSpace.l0Norm`. -/
theorem card_signalSupport_eq_l0Norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (signalSupport x).card = EuclideanSpace.l0Norm x := by
  classical
  rw [signalSupport_def, EuclideanSpace.l0Norm_def]

/-- A signal $\boldsymbol{x} \in \mathbb{R}^d$ is $k$-sparse if
`EuclideanSpace.l0Norm x ≤ k`. -/
def IsSparse {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  EuclideanSpace.l0Norm x ≤ k

/-- Definitional equivalence for `IsSparse`. -/
theorem isSparse_def {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    IsSparse k x ↔ EuclideanSpace.l0Norm x ≤ k :=
  Iff.rfl

/-- Characterization of `IsSparse`. -/
@[simp, grind =]
theorem isSparse_iff {d : ℕ} {k : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    IsSparse k x ↔ EuclideanSpace.l0Norm x ≤ k :=
  Iff.rfl

/-- A signal $\boldsymbol{x} \in \mathbb{R}^d$ is exact $k$-sparse if
`EuclideanSpace.l0Norm x = k`. -/
def IsExactSparse {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  EuclideanSpace.l0Norm x = k

/-- Definitional equivalence for `IsExactSparse`. -/
theorem isExactSparse_def {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    IsExactSparse k x ↔ EuclideanSpace.l0Norm x = k :=
  Iff.rfl

/-- Characterization of `IsExactSparse`. -/
@[simp, grind =]
theorem isExactSparse_iff {d : ℕ} {k : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    IsExactSparse k x ↔ EuclideanSpace.l0Norm x = k :=
  Iff.rfl

/-- An exact $k$-sparse signal is $k$-sparse. -/
theorem IsExactSparse.isSparse {d k : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsExactSparse k x) : IsSparse k x :=
  le_of_eq hx

/-- The column submatrix $\Phi_S \in \mathbb{R}^{N \times S}$ formed by the columns of $\Phi$
indexed by $S \subseteq \mathrm{Fin}\,d$. -/
def submatrixCols {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (S : Finset (Fin d)) :
    Matrix (Fin N) S ℝ :=
  Φ.submatrix id Subtype.val

/-- Definitional formula for `submatrixCols`. -/
theorem submatrixCols_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (S : Finset (Fin d)) :
    submatrixCols Φ S = Φ.submatrix id Subtype.val :=
  rfl

/-- Entrywise evaluation of `submatrixCols`. -/
@[simp, grind =]
theorem submatrixCols_apply {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (S : Finset (Fin d))
    (i : Fin N) (j : S) : submatrixCols Φ S i j = Φ i j.1 :=
  rfl

/-- Column evaluation of `submatrixCols`. -/
@[simp]
theorem submatrixCols_colEuclidean {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (S : Finset (Fin d))
    (j : S) : (submatrixCols Φ S).colEuclidean j = Φ.colEuclidean j.1 :=
  rfl

/-- Restriction of a vector $\boldsymbol{x} \in \mathbb{R}^d$ to coordinates in $S$. -/
def restrictTo {d : ℕ} (S : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun j ↦ x j.1

/-- Definitional formula for `restrictTo`. -/
theorem restrictTo_def {d : ℕ} (S : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    restrictTo S x = WithLp.toLp 2 fun j ↦ x j.1 :=
  rfl

/-- Coordinate evaluation of `restrictTo`. -/
@[simp, grind =]
theorem restrictTo_apply {d : ℕ} (S : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (j : S) :
    restrictTo S x j = x j.1 :=
  rfl

private lemma piLpExtendByZero_apply_of_mem {d : ℕ} {S : Finset (Fin d)} (s : EuclideanSpace ℝ S)
    {j : Fin d} (hj : j ∈ S) :
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ S)) s j =
      s ⟨j, hj⟩ :=
  LinearIsometry.piLpExtendByZero_apply_apply (Function.Embedding.subtype (· ∈ S)) s ⟨j, hj⟩

private lemma piLpExtendByZero_apply_of_notMem {d : ℕ} {S : Finset (Fin d)} (s : EuclideanSpace ℝ S)
    {j : Fin d} (hj : j ∉ S) :
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ S)) s j = 0 :=
  LinearIsometry.piLpExtendByZero_apply_eq_zero (by simpa using hj) s

/-- Expanding $\Phi \boldsymbol{x}$ as a linear combination of the columns of $\Phi$. -/
theorem toEuclideanLin_eq_sum_smul_colEuclidean {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Φ.toEuclideanLin x = ∑ j : Fin d, x j • Φ.colEuclidean j := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Expanding $\Phi_S \boldsymbol{s}$ as a linear combination of the columns in $S$. -/
theorem toEuclideanLin_submatrixCols_eq_sum {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (S : Finset (Fin d)) (s : EuclideanSpace ℝ S) :
    (submatrixCols Φ S).toEuclideanLin s = ∑ j : S, s j • Φ.colEuclidean j.1 := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Applying $\Phi$ to the canonical zero-extension of $\boldsymbol{s} \in \mathbb{R}^S$ equals
applying $\Phi_S$ to $\boldsymbol{s}$. -/
theorem toEuclideanLin_piLpExtendByZero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (S : Finset (Fin d)) (s : EuclideanSpace ℝ S) :
    Φ.toEuclideanLin
        (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ S)) s) =
      (submatrixCols Φ S).toEuclideanLin s := by
  rw [toEuclideanLin_eq_sum_smul_colEuclidean, toEuclideanLin_submatrixCols_eq_sum]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
    rw [piLpExtendByZero_apply_of_notMem s hj, zero_smul]]
  rw [← Finset.sum_coe_sort S fun j ↦
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ S)) s j •
      Φ.colEuclidean j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [piLpExtendByZero_apply_of_mem s j.2]

/-- A vector supported in $S$ equals the canonical zero-extension of its restriction to $S$. -/
theorem piLpExtendByZero_restrictTo_of_subset {d : ℕ} {S : Finset (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : signalSupport x ⊆ S) :
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ S))
      (restrictTo S x) = x := by
  ext j
  by_cases hj : j ∈ S
  · simp [piLpExtendByZero_apply_of_mem _ hj]
  · have hxj : x j = 0 := by
      by_contra hne
      exact hj (hx (mem_signalSupport_iff.mpr hne))
    rw [piLpExtendByZero_apply_of_notMem _ hj, hxj]

/-- The support of `LinearIsometry.piLpExtendByZero` along `S` is contained in `S`. -/
theorem signalSupport_piLpExtendByZero_subset {d : ℕ} (S : Finset (Fin d))
    (s : EuclideanSpace ℝ S) :
    signalSupport
        (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ S)) s) ⊆ S := by
  intro j hj
  by_contra hjS
  rw [mem_signalSupport_iff, piLpExtendByZero_apply_of_notMem s hjS] at hj
  exact hj rfl

/-- The canonical zero-extension of any vector on $S$ is $|S|$-sparse. -/
theorem isSparse_piLpExtendByZero {d : ℕ} (S : Finset (Fin d)) (s : EuclideanSpace ℝ S) :
    IsSparse S.card
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ S)) s) := by
  rw [isSparse_iff, ← card_signalSupport_eq_l0Norm]
  exact Finset.card_le_card (signalSupport_piLpExtendByZero_subset S s)

/-! ### Section 2: Optimization Problems (BP), (MOF), (OMP), and Sparse Approximation -/

/-- A vector $\boldsymbol{x} \in \mathbb{R}^d$ is a Basis Pursuit `(BP)` solution for
$\boldsymbol{y}$ with respect to $\Phi$ if $\Phi \boldsymbol{x} = \boldsymbol{y}$ and
`EuclideanSpace.l1Norm x` is minimal among all representations of $\boldsymbol{y}$. -/
def IsBasisPursuitSolution {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  Φ.toEuclideanLin x = y ∧
    ∀ z : EuclideanSpace ℝ (Fin d), Φ.toEuclideanLin z = y →
      EuclideanSpace.l1Norm x ≤ EuclideanSpace.l1Norm z

/-- Definitional equivalence for `IsBasisPursuitSolution`. -/
theorem isBasisPursuitSolution_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    IsBasisPursuitSolution Φ y x ↔
      Φ.toEuclideanLin x = y ∧
        ∀ z : EuclideanSpace ℝ (Fin d), Φ.toEuclideanLin z = y →
          EuclideanSpace.l1Norm x ≤ EuclideanSpace.l1Norm z :=
  Iff.rfl

/-- A vector $\boldsymbol{x} \in \mathbb{R}^d$ is a Method of Frames `(MOF)` solution for
$\boldsymbol{y}$ with respect to $\Phi$ if $\Phi \boldsymbol{x} = \boldsymbol{y}$ and
$\|\boldsymbol{x}\|_2$ is minimal among all representations of $\boldsymbol{y}$. -/
def IsMethodOfFramesSolution {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  Φ.toEuclideanLin x = y ∧
    ∀ z : EuclideanSpace ℝ (Fin d), Φ.toEuclideanLin z = y → ‖x‖ ≤ ‖z‖

/-- Definitional equivalence for `IsMethodOfFramesSolution`. -/
theorem isMethodOfFramesSolution_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    IsMethodOfFramesSolution Φ y x ↔
      Φ.toEuclideanLin x = y ∧
        ∀ z : EuclideanSpace ℝ (Fin d), Φ.toEuclideanLin z = y → ‖x‖ ≤ ‖z‖ :=
  Iff.rfl

/-- A vector $\boldsymbol{s} \in \mathbb{R}^\Gamma$ solves the subspace least-squares problem
$\min_{\boldsymbol{w}} \|\boldsymbol{y} - \Phi_\Gamma \boldsymbol{w}\|_2$ on support
$\Gamma$. -/
def IsSubspaceLeastSquares {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (Γ : Finset (Fin d))
    (y : EuclideanSpace ℝ (Fin N)) (s : EuclideanSpace ℝ Γ) : Prop :=
  ∀ w : EuclideanSpace ℝ Γ,
    ‖y - (submatrixCols Φ Γ).toEuclideanLin s‖ ≤ ‖y - (submatrixCols Φ Γ).toEuclideanLin w‖

/-- Definitional equivalence for `IsSubspaceLeastSquares`. -/
theorem isSubspaceLeastSquares_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (Γ : Finset (Fin d))
    (y : EuclideanSpace ℝ (Fin N)) (s : EuclideanSpace ℝ Γ) :
    IsSubspaceLeastSquares Φ Γ y s ↔
      ∀ w : EuclideanSpace ℝ Γ,
        ‖y - (submatrixCols Φ Γ).toEuclideanLin s‖ ≤
          ‖y - (submatrixCols Φ Γ).toEuclideanLin w‖ :=
  Iff.rfl

/-- A $k$-sparse vector $\boldsymbol{x} \in \mathbb{R}^d$ solves `(Sparse Approximation)` for
$\boldsymbol{y}$ with respect to $\Phi$ if $\|\boldsymbol{y} - \Phi \boldsymbol{x}\|_2$ is
minimal among all $k$-sparse vectors. -/
def IsSparseApproxSolution {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsSparse k x ∧
    ∀ z : EuclideanSpace ℝ (Fin d), IsSparse k z →
      ‖y - Φ.toEuclideanLin x‖ ≤ ‖y - Φ.toEuclideanLin z‖

/-- Definitional equivalence for `IsSparseApproxSolution`. -/
theorem isSparseApproxSolution_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    IsSparseApproxSolution Φ k y x ↔
      IsSparse k x ∧
        ∀ z : EuclideanSpace ℝ (Fin d), IsSparse k z →
          ‖y - Φ.toEuclideanLin x‖ ≤ ‖y - Φ.toEuclideanLin z‖ :=
  Iff.rfl

/-- The canonical Moore–Penrose pseudoinverse least-squares solution
$\boldsymbol{s}_\Gamma = \Phi_\Gamma^+ \boldsymbol{y} \in \mathbb{R}^\Gamma$. -/
noncomputable def pinvLeastSquares {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Γ : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ Γ :=
  (submatrixCols Φ Γ).pinv.toEuclideanLin y

/-- Definitional formula for `pinvLeastSquares`. -/
theorem pinvLeastSquares_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (Γ : Finset (Fin d))
    (y : EuclideanSpace ℝ (Fin N)) :
    pinvLeastSquares Φ Γ y = (submatrixCols Φ Γ).pinv.toEuclideanLin y :=
  rfl

/-- Unconditional orthogonality of the Moore–Penrose least-squares residual: for every
$j \in \Gamma$, $\langle \boldsymbol{\varphi}_j, \boldsymbol{y} -
\Phi_\Gamma \Phi_\Gamma^+ \boldsymbol{y} \rangle = 0$. -/
theorem inner_colEuclidean_sub_pinvLeastSquares_eq_zero {N d : ℕ}
    (Φ : Matrix (Fin N) (Fin d) ℝ) (Γ : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N))
    {j : Fin d} (hj : j ∈ Γ) :
    ⟪Φ.colEuclidean j,
      y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y)⟫_ℝ = 0 := by
  let A : Matrix (Fin N) Γ ℝ := submatrixCols Φ Γ
  have hnorm := Matrix.conjTranspose_mul_self_mulVec_pinv A y.ofLp
  have hconj : Aᴴ = Aᵀ := Matrix.conjTranspose_eq_transpose_of_trivial A
  have hmul : Aᵀ *ᵥ (y.ofLp - A *ᵥ (A.pinv *ᵥ y.ofLp)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← hconj, hnorm, sub_self]
  have hj0 := congr_fun hmul ⟨j, hj⟩
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hj0
  rw [PiLp.inner_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hj0
  simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, pinvLeastSquares, mul_comm]

/-- Orthogonality of the least-squares residual against any vector in
$\mathrm{range}(\Phi_\Gamma)$. -/
theorem inner_toEuclideanLin_sub_pinvLeastSquares_eq_zero {N d : ℕ}
    (Φ : Matrix (Fin N) (Fin d) ℝ) (Γ : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℝ Γ) :
    ⟪(submatrixCols Φ Γ).toEuclideanLin w,
      y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y)⟫_ℝ = 0 := by
  rw [toEuclideanLin_submatrixCols_eq_sum, sum_inner]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [real_inner_smul_left, inner_colEuclidean_sub_pinvLeastSquares_eq_zero Φ Γ y j.2, mul_zero]

/-- Pythagorean decomposition for the subspace least-squares objective around
$\boldsymbol{s}_\Gamma = \Phi_\Gamma^+ \boldsymbol{y}$. -/
theorem norm_sq_sub_eq_norm_sq_add_norm_sq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Γ : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ Γ) :
    ‖y - (submatrixCols Φ Γ).toEuclideanLin w‖ ^ 2 =
      ‖y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y)‖ ^ 2 +
        ‖(submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y - w)‖ ^ 2 := by
  let A := (submatrixCols Φ Γ).toEuclideanLin
  let s := pinvLeastSquares Φ Γ y
  have hsplit : y - A w = (y - A s) + A (s - w) := by
    rw [map_sub]; abel
  have horth : ⟪y - A s, A (s - w)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_toEuclideanLin_sub_pinvLeastSquares_eq_zero Φ Γ y (s - w)
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- `pinvLeastSquares Φ Γ y` solves the subspace least-squares problem on $\Gamma$
unconditionally. -/
theorem pinvLeastSquares_isSubspaceLeastSquares {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Γ : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) :
    IsSubspaceLeastSquares Φ Γ y (pinvLeastSquares Φ Γ y) := by
  intro w
  have hsq := norm_sq_sub_eq_norm_sq_add_norm_sq Φ Γ y w
  have hle : ‖y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y)‖ ^ 2 ≤
      ‖y - (submatrixCols Φ Γ).toEuclideanLin w‖ ^ 2 := by
    linarith [sq_nonneg ‖(submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y - w)‖]
  nlinarith [norm_nonneg (y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y)),
    norm_nonneg (y - (submatrixCols Φ Γ).toEuclideanLin w)]

/-- When $\Phi_\Gamma$ has full column rank, `pinvLeastSquares Φ Γ y` is the unique minimizer of
the subspace least-squares problem. -/
theorem pinvLeastSquares_unique_of_mulVec_injective {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {Γ : Finset (Fin d)} (hinj : Function.Injective (submatrixCols Φ Γ).mulVec)
    {y : EuclideanSpace ℝ (Fin N)} {s : EuclideanSpace ℝ Γ}
    (hs : IsSubspaceLeastSquares Φ Γ y s) :
    s = pinvLeastSquares Φ Γ y := by
  have hle1 : ‖y - (submatrixCols Φ Γ).toEuclideanLin s‖ ≤
      ‖y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y)‖ :=
    hs (pinvLeastSquares Φ Γ y)
  have hsq : ‖y - (submatrixCols Φ Γ).toEuclideanLin s‖ ^ 2 ≤
      ‖y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y)‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (y - (submatrixCols Φ Γ).toEuclideanLin s)]) hle1
  have hpyth := norm_sq_sub_eq_norm_sq_add_norm_sq Φ Γ y s
  have hzero : ‖(submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y - s)‖ = 0 := by
    nlinarith [sq_nonneg ‖(submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y - s)‖]
  have hvec : (submatrixCols Φ Γ).mulVec (pinvLeastSquares Φ Γ y - s).ofLp = 0 := by
    have h0 : (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y - s) = 0 :=
      norm_eq_zero.mp hzero
    ext i
    exact congr_fun (congr_arg WithLp.ofLp h0) i
  have hdiff : (pinvLeastSquares Φ Γ y - s).ofLp = 0 :=
    hinj (hvec.trans (Matrix.mulVec_zero _).symm)
  exact (sub_eq_zero.mp (by ext j; exact congr_fun hdiff j)).symm

/-- Closed-form normal-equation expression
$(\Phi_\Gamma^\top \Phi_\Gamma)^{-1} \Phi_\Gamma^\top \boldsymbol{y}$ when $\Phi_\Gamma$ has
full column rank. -/
theorem pinvLeastSquares_eq_inv_mul {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Γ : Finset (Fin d)) (hinj : Function.Injective (submatrixCols Φ Γ).mulVec)
    (y : EuclideanSpace ℝ (Fin N)) :
    pinvLeastSquares Φ Γ y =
      (((submatrixCols Φ Γ)ᵀ * submatrixCols Φ Γ)⁻¹ *
        (submatrixCols Φ Γ)ᵀ).toEuclideanLin y := by
  rw [pinvLeastSquares_def, Matrix.pinv_eq_of_mulVec_injective hinj,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Left-inverse property of `pinvLeastSquares` on $\mathrm{range}(\Phi_\Gamma)$ when
$\Phi_\Gamma$ has full column rank. -/
theorem pinvLeastSquares_self_of_mulVec_injective {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {Γ : Finset (Fin d)} (hinj : Function.Injective (submatrixCols Φ Γ).mulVec)
    (s : EuclideanSpace ℝ Γ) :
    pinvLeastSquares Φ Γ ((submatrixCols Φ Γ).toEuclideanLin s) = s := by
  symm
  refine pinvLeastSquares_unique_of_mulVec_injective hinj fun w ↦ ?_
  simp

/-- Monotonicity of the subspace least-squares residual norm under support enlargement
$\Gamma_1 \subseteq \Gamma_2$. -/
theorem norm_sub_pinvLeastSquares_antitone {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Γ₁ Γ₂ : Finset (Fin d)} (hΓ : Γ₁ ⊆ Γ₂) (y : EuclideanSpace ℝ (Fin N)) :
    ‖y - (submatrixCols Φ Γ₂).toEuclideanLin (pinvLeastSquares Φ Γ₂ y)‖ ≤
      ‖y - (submatrixCols Φ Γ₁).toEuclideanLin (pinvLeastSquares Φ Γ₁ y)‖ := by
  let s₁ := pinvLeastSquares Φ Γ₁ y
  let w₂ : EuclideanSpace ℝ Γ₂ :=
    WithLp.toLp 2 fun j ↦ if hj : j.1 ∈ Γ₁ then s₁ ⟨j.1, hj⟩ else 0
  have heq : (submatrixCols Φ Γ₂).toEuclideanLin w₂ =
      (submatrixCols Φ Γ₁).toEuclideanLin s₁ := by
    rw [← toEuclideanLin_piLpExtendByZero, ← toEuclideanLin_piLpExtendByZero]
    congr 1
    ext j
    by_cases hj₁ : j ∈ Γ₁
    · rw [piLpExtendByZero_apply_of_mem _ (hΓ hj₁), piLpExtendByZero_apply_of_mem _ hj₁]
      simp [w₂, hj₁]
    · rw [piLpExtendByZero_apply_of_notMem _ hj₁]
      by_cases hj₂ : j ∈ Γ₂
      · rw [piLpExtendByZero_apply_of_mem _ hj₂]; simp [w₂, hj₁]
      · rw [piLpExtendByZero_apply_of_notMem _ hj₂]
  calc
    ‖y - (submatrixCols Φ Γ₂).toEuclideanLin (pinvLeastSquares Φ Γ₂ y)‖
      ≤ ‖y - (submatrixCols Φ Γ₂).toEuclideanLin w₂‖ :=
        pinvLeastSquares_isSubspaceLeastSquares Φ Γ₂ y w₂
    _ = ‖y - (submatrixCols Φ Γ₁).toEuclideanLin (pinvLeastSquares Φ Γ₁ y)‖ := by rw [heq]

/-- Whenever $\boldsymbol{y} \in \mathrm{range}(\Phi)$, the Moore–Penrose pseudoinverse solution
$\Phi^+ \boldsymbol{y}$ solves the Method of Frames `(MOF)` problem. -/
theorem pinv_isMethodOfFramesSolution {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin N)}
    (hy : ∃ x₀ : EuclideanSpace ℝ (Fin d), Φ.toEuclideanLin x₀ = y) :
    IsMethodOfFramesSolution Φ y (Φ.pinv.toEuclideanLin y) := by
  rcases hy with ⟨x₀, rfl⟩
  let xhat : EuclideanSpace ℝ (Fin d) := Φ.pinv.toEuclideanLin (Φ.toEuclideanLin x₀)
  have hfeas : Φ.toEuclideanLin xhat = Φ.toEuclideanLin x₀ := by
    have hmul : Φ * Φ.pinv * Φ = Φ := Matrix.mul_pinv_mul_self Φ
    ext i
    have hi := congr_fun (congr_arg (fun M : Matrix (Fin N) (Fin d) ℝ ↦ M *ᵥ x₀.ofLp) hmul) i
    simpa [xhat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_assoc] using hi
  refine ⟨hfeas, fun z hz ↦ ?_⟩
  have hxhat_eq : xhat = (Φ.pinv * Φ).toEuclideanLin z := by
    have hz' : Φ *ᵥ z.ofLp = Φ *ᵥ x₀.ofLp := congr_arg WithLp.ofLp hz
    ext j
    simp only [xhat, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [← Matrix.mulVec_mulVec, ← hz', Matrix.mulVec_mulVec]
  have hherm : (Φ.pinv * Φ).IsHermitian := Matrix.isHermitian_pinv_mul Φ
  have hidem : (Φ.pinv * Φ) * (Φ.pinv * Φ) = Φ.pinv * Φ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φ Φ.pinv Φ, Matrix.mul_pinv_mul_self]
  have horth : ⟪xhat, z - xhat⟫_ℝ = 0 := by
    have hidem_vec :
        ((Φ.pinv * Φ) * (Φ.pinv * Φ)) *ᵥ z.ofLp = (Φ.pinv * Φ) *ᵥ z.ofLp := by
      rw [hidem]
    have hidem_apply :
        (Φ.pinv * Φ).toEuclideanLin ((Φ.pinv * Φ).toEuclideanLin z) =
          (Φ.pinv * Φ).toEuclideanLin z := by
      ext j
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [Matrix.mulVec_mulVec]
      exact congr_fun hidem_vec j
    have hadj :
        LinearMap.adjoint (Φ.pinv * Φ).toEuclideanLin = (Φ.pinv * Φ).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hherm.eq]
    rw [hxhat_eq, inner_sub_right]
    conv_lhs =>
      enter [2]
      rw [← LinearMap.adjoint_inner_right, hadj, hidem_apply]
    rw [real_inner_comm, sub_self]
  have hpyth : ‖z‖ ^ 2 = ‖xhat‖ ^ 2 + ‖z - xhat‖ ^ 2 := by
    have hsplit : z = xhat + (z - xhat) := (add_sub_cancel xhat z).symm
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  nlinarith [norm_nonneg xhat, norm_nonneg z, sq_nonneg ‖z - xhat‖]

/-- Existence of a `(Sparse Approximation)` solution for every dictionary $\Phi$, sparsity budget
$k$, and observation $\boldsymbol{y}$. -/
theorem exists_isSparseApproxSolution {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) :
    ∃ x : EuclideanSpace ℝ (Fin d), IsSparseApproxSolution Φ k y x := by
  classical
  let S : Finset (Finset (Fin d)) := Finset.univ.powerset.filter fun Γ ↦ Γ.card ≤ k
  have hSne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le k⟩⟩
  let err : Finset (Fin d) → ℝ := fun Γ ↦
    ‖y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y)‖
  obtain ⟨Γ₀, hΓ₀S, hΓ₀min⟩ := S.exists_min_image err hSne
  have hΓ₀card : Γ₀.card ≤ k := (Finset.mem_filter.mp hΓ₀S).2
  let x₀ := LinearIsometry.piLpExtendByZero 2 ℝ ℝ
    (Function.Embedding.subtype (· ∈ Γ₀)) (pinvLeastSquares Φ Γ₀ y)
  refine ⟨x₀, (isSparse_piLpExtendByZero Γ₀ _).trans hΓ₀card, fun z hz ↦ ?_⟩
  let Γz := signalSupport z
  have hΓzS : Γz ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by rwa [card_signalSupport_eq_l0Norm]⟩
  have hz_eq : Φ.toEuclideanLin z =
      (submatrixCols Φ Γz).toEuclideanLin (restrictTo Γz z) := by
    rw [← toEuclideanLin_piLpExtendByZero, piLpExtendByZero_restrictTo_of_subset Finset.Subset.rfl]
  calc
    ‖y - Φ.toEuclideanLin x₀‖
      = err Γ₀ := by simp [err, x₀, toEuclideanLin_piLpExtendByZero]
    _ ≤ err Γz := hΓ₀min Γz hΓzS
    _ ≤ ‖y - (submatrixCols Φ Γz).toEuclideanLin (restrictTo Γz z)‖ :=
        pinvLeastSquares_isSubspaceLeastSquares Φ Γz y (restrictTo Γz z)
    _ = ‖y - Φ.toEuclideanLin z‖ := by rw [hz_eq]

/-- For a noisy measurement $\boldsymbol{y} = \Phi \boldsymbol{x}_0 + \boldsymbol{\varepsilon}$
with $\|\boldsymbol{x}_0\|_0 \le k$, any `(Sparse Approximation)` solution $\hat{\boldsymbol{x}}$
satisfies $\|\boldsymbol{y} - \Phi \hat{\boldsymbol{x}}\|_2 \le \|\boldsymbol{\varepsilon}\|_2$. -/
theorem isSparseApproxSolution_norm_sub_le {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {k : ℕ}
    {x₀ xhat : EuclideanSpace ℝ (Fin d)} {eps y : EuclideanSpace ℝ (Fin N)}
    (hy : y = Φ.toEuclideanLin x₀ + eps) (hx₀ : IsSparse k x₀)
    (hxhat : IsSparseApproxSolution Φ k y xhat) :
    ‖y - Φ.toEuclideanLin xhat‖ ≤ ‖eps‖ := by
  have hle := hxhat.2 x₀ hx₀
  have hdiff : y - Φ.toEuclideanLin x₀ = eps := by rw [hy, add_sub_cancel_left]
  rwa [hdiff] at hle

/-! ### Section 3: Matrix Operator Norm Bounds on Canonical `Matrix.l1OpNorm` -/

/-- Upper-bound characterization for canonical `Matrix.l1OpNorm`. -/
theorem l1OpNorm_le_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    {C : ℝ} (hC : 0 ≤ C) :
    A.l1OpNorm ≤ C ↔ ∀ j : n, ∑ i : m, |A i j| ≤ C := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  let f : n → NNReal := fun j ↦ ∑ i : m, ‖A i j‖₊
  let Cnn : NNReal := ⟨C, hC⟩
  have hf : ∀ j : n, (f j : ℝ) = ∑ i : m, |A i j| := fun j ↦ by
    simp [f, NNReal.coe_sum, Real.norm_eq_abs]
  change ((Finset.univ.sup f : NNReal) : ℝ) ≤ C ↔ ∀ j : n, ∑ i : m, |A i j| ≤ C
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · calc
      ∑ i : m, |A i j| = (f j : ℝ) := (hf j).symm
      _ ≤ ((Finset.univ.sup f : NNReal) : ℝ) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := f) (Finset.mem_univ j))
      _ ≤ C := h
  · have hsup : Finset.univ.sup f ≤ Cnn := Finset.sup_le fun j _ ↦ by
      rw [← NNReal.coe_le_coe, hf j]
      exact h j
    exact NNReal.coe_le_coe.mpr hsup

/-- Every column absolute sum is bounded by canonical `Matrix.l1OpNorm A`. -/
theorem sum_abs_le_l1OpNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (j : n) : ∑ i : m, |A i j| ≤ A.l1OpNorm :=
  (l1OpNorm_le_iff A A.l1OpNorm_nonneg).mp le_rfl j

/-! ### Section 4: Block and Weak Greedy Choice Ratios -/

/-- The $\ell_2$ norm $\|\Phi_\Omega^\top \boldsymbol{r}\|_2 =
\sqrt{\sum_{j \in \Omega} \langle \boldsymbol{\varphi}_j, \boldsymbol{r} \rangle^2}$
of correlations between a residual $\boldsymbol{r}$ and the columns in $\Omega$. -/
noncomputable def blockCorrNorm {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Ω : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sqrt (∑ j ∈ Ω, ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2)

/-- Definitional formula for `blockCorrNorm`. -/
theorem blockCorrNorm_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Ω : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) :
    blockCorrNorm Φ Ω r = Real.sqrt (∑ j ∈ Ω, ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2) :=
  rfl

/-- Nonnegativity of `blockCorrNorm`. -/
theorem blockCorrNorm_nonneg {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Ω : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) :
    0 ≤ blockCorrNorm Φ Ω r :=
  Real.sqrt_nonneg _

/-- Squared block correlation identity. -/
@[simp, grind =]
theorem blockCorrNorm_sq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Ω : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) :
    blockCorrNorm Φ Ω r ^ 2 = ∑ j ∈ Ω, ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Comparing block correlation norms is equivalent to comparing their squared sums. -/
theorem blockCorrNorm_lt_blockCorrNorm_iff {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Ω₁ Ω₂ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) :
    blockCorrNorm Φ Ω₁ r < blockCorrNorm Φ Ω₂ r ↔
      ∑ j ∈ Ω₁, ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2 < ∑ j ∈ Ω₂, ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2 :=
  Real.sqrt_lt_sqrt_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private noncomputable def validStrongBlockPairs {d : ℕ} (Λopt : Finset (Fin d)) (c : ℕ) :
    Finset (Finset (Fin d) × Finset (Fin d)) :=
  (Finset.univ.powerset ×ˢ Finset.univ.powerset).filter fun p ↦
    p.1.card = c ∧ p.2.card = c ∧ (p.1 ∩ Λopt).card < (p.2 ∩ Λopt).card

/-- Numerator $\max_{\Omega_1} \|\Phi_{\Omega_1}^\top \boldsymbol{r}\|_2$ of the strong greedy
choice ratio $\rho_c(\boldsymbol{r})$. -/
noncomputable def greedyNumerator {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sSup (insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin d),
    Ω₁.card = c ∧ Ω₂.card = c ∧ (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card ∧
      v = blockCorrNorm Φ Ω₁ r})

/-- Definitional formula for `greedyNumerator`. -/
theorem greedyNumerator_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    greedyNumerator Φ Λopt c r =
      sSup (insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin d),
        Ω₁.card = c ∧ Ω₂.card = c ∧ (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card ∧
          v = blockCorrNorm Φ Ω₁ r}) :=
  rfl

/-- Denominator $\max_{\Omega_2} \|\Phi_{\Omega_2}^\top \boldsymbol{r}\|_2$ of the strong greedy
choice ratio $\rho_c(\boldsymbol{r})$. -/
noncomputable def greedyDenominator {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sSup (insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin d),
    Ω₁.card = c ∧ Ω₂.card = c ∧ (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card ∧
      v = blockCorrNorm Φ Ω₂ r})

/-- Definitional formula for `greedyDenominator`. -/
theorem greedyDenominator_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    greedyDenominator Φ Λopt c r =
      sSup (insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin d),
        Ω₁.card = c ∧ Ω₂.card = c ∧ (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card ∧
          v = blockCorrNorm Φ Ω₂ r}) :=
  rfl

/-- The strong greedy choice ratio $\rho_c(\boldsymbol{r})$ for block size $c$ and optimal
support $\Lambda_{\mathrm{opt}}$. -/
noncomputable def strongGreedyRatio {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) : ℝ :=
  greedyNumerator Φ Λopt c r / greedyDenominator Φ Λopt c r

/-- Definitional formula for `strongGreedyRatio`. -/
theorem strongGreedyRatio_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    strongGreedyRatio Φ Λopt c r = greedyNumerator Φ Λopt c r / greedyDenominator Φ Λopt c r :=
  rfl

private lemma greedyNumerator_eq_finSup {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    greedyNumerator Φ Λopt c r =
      sSup (insert (0 : ℝ) ((fun p : Finset (Fin d) × Finset (Fin d) ↦
        blockCorrNorm Φ p.1 r) '' (validStrongBlockPairs Λopt c : Set _))) := by
  rw [greedyNumerator]
  congr 2
  ext v
  refine ⟨fun ⟨a, b, ha, hb, hlt, hv⟩ ↦ ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ a),
      Finset.mem_powerset.mpr (Finset.subset_univ b)⟩, ha, hb, hlt⟩), hv.symm⟩,
    fun ⟨⟨a, b⟩, h, hv⟩ ↦ ?_⟩
  rcases (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2 with ⟨ha, hb, hlt⟩
  exact ⟨a, b, ha, hb, hlt, hv.symm⟩

private lemma greedyDenominator_eq_finSup {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    greedyDenominator Φ Λopt c r =
      sSup (insert (0 : ℝ) ((fun p : Finset (Fin d) × Finset (Fin d) ↦
        blockCorrNorm Φ p.2 r) '' (validStrongBlockPairs Λopt c : Set _))) := by
  rw [greedyDenominator]
  congr 2
  ext v
  refine ⟨fun ⟨a, b, ha, hb, hlt, hv⟩ ↦ ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ a),
      Finset.mem_powerset.mpr (Finset.subset_univ b)⟩, ha, hb, hlt⟩), hv.symm⟩,
    fun ⟨⟨a, b⟩, h, hv⟩ ↦ ?_⟩
  rcases (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2 with ⟨ha, hb, hlt⟩
  exact ⟨a, b, ha, hb, hlt, hv.symm⟩

/-- Nonnegativity of `greedyNumerator`. -/
theorem greedyNumerator_nonneg {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    0 ≤ greedyNumerator Φ Λopt c r := by
  rw [greedyNumerator_eq_finSup]
  exact zero_le_sSup_insert_zero_image _ _

/-- Nonnegativity of `greedyDenominator`. -/
theorem greedyDenominator_nonneg {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    0 ≤ greedyDenominator Φ Λopt c r := by
  rw [greedyDenominator_eq_finSup]
  exact zero_le_sSup_insert_zero_image _ _

/-- Any valid pair $(\Omega_1, \Omega_2)$ has
$\|\Phi_{\Omega_1}^\top \boldsymbol{r}\|_2 \le \mathrm{greedyNumerator}$. -/
theorem blockCorrNorm_le_greedyNumerator {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Λopt Ω₁ Ω₂ : Finset (Fin d)} {c : ℕ} (r : EuclideanSpace ℝ (Fin N))
    (h₁ : Ω₁.card = c) (h₂ : Ω₂.card = c) (hlt : (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card) :
    blockCorrNorm Φ Ω₁ r ≤ greedyNumerator Φ Λopt c r := by
  have hnonneg := greedyNumerator_nonneg Φ Λopt c r
  rw [greedyNumerator_eq_finSup] at hnonneg ⊢
  refine (sSup_insert_zero_image_le_iff _ _ hnonneg).mp le_rfl (Ω₁, Ω₂) ?_
  simp [validStrongBlockPairs, h₁, h₂, hlt]

/-- If `strongGreedyRatio < 1` with positive denominator, then every $\Omega_1$ has strictly
smaller correlation norm than the maximum over $\Omega_2$. -/
theorem blockCorrNorm_lt_greedyDenominator_of_strongGreedyRatio_lt_one {N d : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} {Λopt Ω₁ Ω₂ : Finset (Fin d)} {c : ℕ}
    {r : EuclideanSpace ℝ (Fin N)} (hpos : 0 < greedyDenominator Φ Λopt c r)
    (hrho : strongGreedyRatio Φ Λopt c r < 1)
    (h₁ : Ω₁.card = c) (h₂ : Ω₂.card = c) (hlt : (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card) :
    blockCorrNorm Φ Ω₁ r < greedyDenominator Φ Λopt c r := by
  have hnum_lt : greedyNumerator Φ Λopt c r < greedyDenominator Φ Λopt c r :=
    (div_lt_one hpos).mp hrho
  exact (blockCorrNorm_le_greedyNumerator Φ r h₁ h₂ hlt).trans_lt hnum_lt

private noncomputable def validStepBlockPairs {d : ℕ} (Λopt Γ : Finset (Fin d)) (c : ℕ) :
    Finset (Finset (Fin d) × Finset (Fin d)) :=
  ((Finset.univ \ Γ).powerset ×ˢ (Finset.univ \ Γ).powerset).filter fun p ↦
    p.1.card = c ∧ p.2.card = c ∧ (p.1 ∩ (Λopt \ Γ)).card < (p.2 ∩ (Λopt \ Γ)).card

/-- Step-restricted strong greedy numerator over unselected candidate blocks
$\Omega_1, \Omega_2 \subseteq \mathcal{J} \setminus \Gamma$. -/
noncomputable def stepGreedyNumerator {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt Γ : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sSup (insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin d),
    Ω₁ ⊆ Finset.univ \ Γ ∧ Ω₂ ⊆ Finset.univ \ Γ ∧
      Ω₁.card = c ∧ Ω₂.card = c ∧
      (Ω₁ ∩ (Λopt \ Γ)).card < (Ω₂ ∩ (Λopt \ Γ)).card ∧
      v = blockCorrNorm Φ Ω₁ r})

/-- Definitional formula for `stepGreedyNumerator`. -/
theorem stepGreedyNumerator_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt Γ : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    stepGreedyNumerator Φ Λopt Γ c r =
      sSup (insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin d),
        Ω₁ ⊆ Finset.univ \ Γ ∧ Ω₂ ⊆ Finset.univ \ Γ ∧
          Ω₁.card = c ∧ Ω₂.card = c ∧
          (Ω₁ ∩ (Λopt \ Γ)).card < (Ω₂ ∩ (Λopt \ Γ)).card ∧
          v = blockCorrNorm Φ Ω₁ r}) :=
  rfl

/-- Step-restricted strong greedy denominator over unselected candidate blocks
$\Omega_1, \Omega_2 \subseteq \mathcal{J} \setminus \Gamma$. -/
noncomputable def stepGreedyDenominator {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt Γ : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sSup (insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin d),
    Ω₁ ⊆ Finset.univ \ Γ ∧ Ω₂ ⊆ Finset.univ \ Γ ∧
      Ω₁.card = c ∧ Ω₂.card = c ∧
      (Ω₁ ∩ (Λopt \ Γ)).card < (Ω₂ ∩ (Λopt \ Γ)).card ∧
      v = blockCorrNorm Φ Ω₂ r})

/-- Definitional formula for `stepGreedyDenominator`. -/
theorem stepGreedyDenominator_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt Γ : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    stepGreedyDenominator Φ Λopt Γ c r =
      sSup (insert (0 : ℝ) {v : ℝ | ∃ Ω₁ Ω₂ : Finset (Fin d),
        Ω₁ ⊆ Finset.univ \ Γ ∧ Ω₂ ⊆ Finset.univ \ Γ ∧
          Ω₁.card = c ∧ Ω₂.card = c ∧
          (Ω₁ ∩ (Λopt \ Γ)).card < (Ω₂ ∩ (Λopt \ Γ)).card ∧
          v = blockCorrNorm Φ Ω₂ r}) :=
  rfl

/-- The step-restricted strong greedy ratio $\rho_c^{\mathrm{step}}(\boldsymbol{r}, \Gamma)$
comparing candidate blocks $\Omega_1, \Omega_2 \subseteq \mathcal{J} \setminus \Gamma$ at step
$\Gamma$. -/
noncomputable def stepGreedyRatio {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt Γ : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) : ℝ :=
  stepGreedyNumerator Φ Λopt Γ c r / stepGreedyDenominator Φ Λopt Γ c r

/-- Definitional formula for `stepGreedyRatio`. -/
theorem stepGreedyRatio_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt Γ : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    stepGreedyRatio Φ Λopt Γ c r =
      stepGreedyNumerator Φ Λopt Γ c r / stepGreedyDenominator Φ Λopt Γ c r :=
  rfl

private lemma stepGreedyNumerator_eq_finSup {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt Γ : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    stepGreedyNumerator Φ Λopt Γ c r =
      sSup (insert (0 : ℝ) ((fun p : Finset (Fin d) × Finset (Fin d) ↦
        blockCorrNorm Φ p.1 r) '' (validStepBlockPairs Λopt Γ c : Set _))) := by
  rw [stepGreedyNumerator]
  congr 2
  ext v
  refine ⟨fun ⟨a, b, ha, hb, hca, hcb, hlt, hv⟩ ↦ ⟨(a, b), Finset.mem_coe.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ha,
      Finset.mem_powerset.mpr hb⟩, hca, hcb, hlt⟩), hv.symm⟩,
    fun ⟨⟨a, b⟩, h, hv⟩ ↦ ?_⟩
  have hf := Finset.mem_filter.mp (Finset.mem_coe.mp h)
  have hp := Finset.mem_product.mp hf.1
  exact ⟨a, b, Finset.mem_powerset.mp hp.1, Finset.mem_powerset.mp hp.2,
    hf.2.1, hf.2.2.1, hf.2.2.2, hv.symm⟩

private lemma stepGreedyDenominator_eq_finSup {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt Γ : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    stepGreedyDenominator Φ Λopt Γ c r =
      sSup (insert (0 : ℝ) ((fun p : Finset (Fin d) × Finset (Fin d) ↦
        blockCorrNorm Φ p.2 r) '' (validStepBlockPairs Λopt Γ c : Set _))) := by
  rw [stepGreedyDenominator]
  congr 2
  ext v
  refine ⟨fun ⟨a, b, ha, hb, hca, hcb, hlt, hv⟩ ↦ ⟨(a, b), Finset.mem_coe.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ha,
      Finset.mem_powerset.mpr hb⟩, hca, hcb, hlt⟩), hv.symm⟩,
    fun ⟨⟨a, b⟩, h, hv⟩ ↦ ?_⟩
  have hf := Finset.mem_filter.mp (Finset.mem_coe.mp h)
  have hp := Finset.mem_product.mp hf.1
  exact ⟨a, b, Finset.mem_powerset.mp hp.1, Finset.mem_powerset.mp hp.2,
    hf.2.1, hf.2.2.1, hf.2.2.2, hv.symm⟩

/-- Nonnegativity of `stepGreedyNumerator`. -/
theorem stepGreedyNumerator_nonneg {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt Γ : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    0 ≤ stepGreedyNumerator Φ Λopt Γ c r := by
  rw [stepGreedyNumerator_eq_finSup]
  exact zero_le_sSup_insert_zero_image _ _

/-- Nonnegativity of `stepGreedyDenominator`. -/
theorem stepGreedyDenominator_nonneg {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt Γ : Finset (Fin d)) (c : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    0 ≤ stepGreedyDenominator Φ Λopt Γ c r := by
  rw [stepGreedyDenominator_eq_finSup]
  exact zero_le_sSup_insert_zero_image _ _

/-- Any valid step pair $(\Omega_1, \Omega_2)$ in $\mathcal{J} \setminus \Gamma$ satisfies
$\|\Phi_{\Omega_1}^\top \boldsymbol{r}\|_2 \le \mathrm{stepGreedyNumerator}$. -/
theorem blockCorrNorm_le_stepGreedyNumerator {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Λopt Γ Ω₁ Ω₂ : Finset (Fin d)} {c : ℕ} (r : EuclideanSpace ℝ (Fin N))
    (hsub₁ : Ω₁ ⊆ Finset.univ \ Γ) (hsub₂ : Ω₂ ⊆ Finset.univ \ Γ)
    (h₁ : Ω₁.card = c) (h₂ : Ω₂.card = c)
    (hlt : (Ω₁ ∩ (Λopt \ Γ)).card < (Ω₂ ∩ (Λopt \ Γ)).card) :
    blockCorrNorm Φ Ω₁ r ≤ stepGreedyNumerator Φ Λopt Γ c r := by
  have hnonneg := stepGreedyNumerator_nonneg Φ Λopt Γ c r
  rw [stepGreedyNumerator_eq_finSup] at hnonneg ⊢
  refine (sSup_insert_zero_image_le_iff _ _ hnonneg).mp le_rfl (Ω₁, Ω₂) ?_
  simp [validStepBlockPairs, hsub₁, hsub₂, h₁, h₂, hlt]

/-- If `stepGreedyRatio < 1` with positive denominator, then any maximizing block $\Omega^*$ in
$\mathcal{J} \setminus \Gamma$ achieves the maximum possible optimal-column intersection size. -/
theorem stepGreedyRatio_lt_one_imp_optimal_card {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {Λopt Γ Ωstar Ωcand : Finset (Fin d)} {c : ℕ} {r : EuclideanSpace ℝ (Fin N)}
    (hpos : 0 < stepGreedyDenominator Φ Λopt Γ c r)
    (hrho : stepGreedyRatio Φ Λopt Γ c r < 1)
    (hsub_star : Ωstar ⊆ Finset.univ \ Γ) (hcard_star : Ωstar.card = c)
    (hmax : ∀ Ω ⊆ Finset.univ \ Γ, Ω.card = c →
      blockCorrNorm Φ Ω r ≤ blockCorrNorm Φ Ωstar r)
    (hsub_cand : Ωcand ⊆ Finset.univ \ Γ) (hcard_cand : Ωcand.card = c) :
    (Ωcand ∩ (Λopt \ Γ)).card ≤ (Ωstar ∩ (Λopt \ Γ)).card := by
  by_contra hlt
  have hlt' : (Ωstar ∩ (Λopt \ Γ)).card < (Ωcand ∩ (Λopt \ Γ)).card := lt_of_not_ge hlt
  have hnum_lt : stepGreedyNumerator Φ Λopt Γ c r < stepGreedyDenominator Φ Λopt Γ c r :=
    (div_lt_one hpos).mp hrho
  have hpair_ne : (validStepBlockPairs Λopt Γ c).Nonempty :=
    ⟨(Ωstar, Ωcand), by
      simp [validStepBlockPairs, hsub_star, hsub_cand, hcard_star, hcard_cand, hlt']⟩
  have hnonneg : ∀ p ∈ validStepBlockPairs Λopt Γ c, 0 ≤ blockCorrNorm Φ p.2 r :=
    fun _ _ ↦ blockCorrNorm_nonneg _ _ _
  obtain ⟨p, hp, hpeq⟩ := exists_mem_eq_sSup_insert_zero_image hpair_ne hnonneg
  rw [← stepGreedyDenominator_eq_finSup] at hpeq
  simp only [validStepBlockPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powerset] at hp
  have h1 : blockCorrNorm Φ Ωstar r ≤ stepGreedyNumerator Φ Λopt Γ c r :=
    blockCorrNorm_le_stepGreedyNumerator Φ r hsub_star hsub_cand hcard_star hcard_cand hlt'
  have h2 : stepGreedyDenominator Φ Λopt Γ c r ≤ blockCorrNorm Φ Ωstar r :=
    hpeq ▸ hmax p.2 hp.1.2 hp.2.2.1
  linarith

/-- The maximum inner-product magnitude
$\|\Phi_S^\top \boldsymbol{r}\|_\infty =
  \max_{j \in S} |\langle \boldsymbol{\varphi}_j, \boldsymbol{r} \rangle|$
over a column index subset $S \subseteq \mathrm{Fin}\,d$. -/
noncomputable def maxAbsCorr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (S : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sSup (insert (0 : ℝ) {v : ℝ | ∃ j ∈ S, v = |⟪Φ.colEuclidean j, r⟫_ℝ|})

/-- Definitional formula for `maxAbsCorr`. -/
theorem maxAbsCorr_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (S : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) :
    maxAbsCorr Φ S r = sSup (insert (0 : ℝ) {v : ℝ | ∃ j ∈ S, v = |⟪Φ.colEuclidean j, r⟫_ℝ|}) :=
  rfl

private lemma maxAbsCorr_eq_finSup {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (S : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) :
    maxAbsCorr Φ S r =
      sSup (insert (0 : ℝ)
        ((fun j : Fin d ↦ |⟪Φ.colEuclidean j, r⟫_ℝ|) '' (S : Set (Fin d)))) := by
  rw [maxAbsCorr_def, setOf_exists_mem_eq_image]

/-- Nonnegativity of `maxAbsCorr`. -/
theorem maxAbsCorr_nonneg {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (S : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) :
    0 ≤ maxAbsCorr Φ S r := by
  rw [maxAbsCorr_eq_finSup]
  exact zero_le_sSup_insert_zero_image S _

/-- Upper-bound characterization for `maxAbsCorr`. -/
theorem maxAbsCorr_le_iff {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (S : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) {C : ℝ} (hC : 0 ≤ C) :
    maxAbsCorr Φ S r ≤ C ↔ ∀ j ∈ S, |⟪Φ.colEuclidean j, r⟫_ℝ| ≤ C := by
  rw [maxAbsCorr_eq_finSup]
  exact sSup_insert_zero_image_le_iff S _ hC

/-- Every atom $j \in S$ satisfies
$|\langle \boldsymbol{\varphi}_j, \boldsymbol{r} \rangle| \le
  \|\Phi_S^\top \boldsymbol{r}\|_\infty$. -/
theorem abs_inner_le_maxAbsCorr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {S : Finset (Fin d)} (r : EuclideanSpace ℝ (Fin N)) {j : Fin d} (hj : j ∈ S) :
    |⟪Φ.colEuclidean j, r⟫_ℝ| ≤ maxAbsCorr Φ S r :=
  (maxAbsCorr_le_iff Φ S r (maxAbsCorr_nonneg Φ S r)).mp le_rfl j hj

/-- For a nonempty set $S$, `maxAbsCorr Φ S r` is attained at some $j \in S$. -/
theorem exists_mem_maxAbsCorr_eq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {S : Finset (Fin d)} (hS : S.Nonempty) (r : EuclideanSpace ℝ (Fin N)) :
    ∃ j ∈ S, |⟪Φ.colEuclidean j, r⟫_ℝ| = maxAbsCorr Φ S r := by
  rw [maxAbsCorr_eq_finSup]
  exact exists_mem_eq_sSup_insert_zero_image hS fun _ _ ↦ abs_nonneg _

/-- Monotonicity of `maxAbsCorr` with respect to set inclusion. -/
theorem maxAbsCorr_mono {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {S₁ S₂ : Finset (Fin d)} (hS : S₁ ⊆ S₂) (r : EuclideanSpace ℝ (Fin N)) :
    maxAbsCorr Φ S₁ r ≤ maxAbsCorr Φ S₂ r :=
  (maxAbsCorr_le_iff Φ S₁ r (maxAbsCorr_nonneg Φ S₂ r)).mpr fun _ hj ↦
    abs_inner_le_maxAbsCorr Φ r (hS hj)

/-- The weak greedy choice ratio $\rho(\boldsymbol{r}) =
\|\Psi^\top \boldsymbol{r}\|_\infty / \|\Phi_{\mathrm{opt}}^\top \boldsymbol{r}\|_\infty$. -/
noncomputable def weakGreedyRatio {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) : ℝ :=
  maxAbsCorr Φ (Finset.univ \ Λopt) r / maxAbsCorr Φ Λopt r

/-- Definitional formula for `weakGreedyRatio`. -/
theorem weakGreedyRatio_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) :
    weakGreedyRatio Φ Λopt r =
      maxAbsCorr Φ (Finset.univ \ Λopt) r / maxAbsCorr Φ Λopt r :=
  rfl

/-- Characterization of `weakGreedyRatio Φ Λopt r < 1` when
$\|\Phi_{\mathrm{opt}}^\top \boldsymbol{r}\|_\infty > 0$. -/
theorem weakGreedyRatio_lt_one_iff {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Λopt : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N))
    (hpos : 0 < maxAbsCorr Φ Λopt r) :
    weakGreedyRatio Φ Λopt r < 1 ↔
      maxAbsCorr Φ (Finset.univ \ Λopt) r < maxAbsCorr Φ Λopt r :=
  div_lt_one hpos

/-! ### Section 5: Cumulative Coherence Function $\mu_1(m)$ -/

/-- The cumulative coherence function $\mu_1(m)$ of dictionary $\Phi$, defined as the maximum
sum of $|\langle \boldsymbol{\varphi}_i, \boldsymbol{\varphi}_j \rangle|$ over all $m$-element
subsets $\Lambda \subseteq \mathrm{Fin}\,d$ and all $j \notin \Lambda$. -/
noncomputable def cumulativeCoherence {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (m : ℕ) : ℝ :=
  sSup (insert (0 : ℝ) {c : ℝ | ∃ (Λ : Finset (Fin d)) (j : Fin d),
    Λ.card = m ∧ j ∉ Λ ∧ c = ∑ i ∈ Λ, |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ|})

/-- Definitional formula for `cumulativeCoherence`. -/
theorem cumulativeCoherence_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (m : ℕ) :
    cumulativeCoherence Φ m =
      sSup (insert (0 : ℝ) {c : ℝ | ∃ (Λ : Finset (Fin d)) (j : Fin d),
        Λ.card = m ∧ j ∉ Λ ∧
          c = ∑ i ∈ Λ, |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ|}) :=
  rfl

private noncomputable def validCoherencePairs (d m : ℕ) :
    Finset (Finset (Fin d) × Fin d) :=
  (Finset.univ.powerset ×ˢ Finset.univ).filter fun p ↦ p.1.card = m ∧ p.2 ∉ p.1

private lemma cumulativeCoherence_eq_finSup {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (m : ℕ) :
    cumulativeCoherence Φ m =
      sSup (insert (0 : ℝ) ((fun p : Finset (Fin d) × Fin d ↦
        ∑ i ∈ p.1, |⟪Φ.colEuclidean i, Φ.colEuclidean p.2⟫_ℝ|) ''
          (validCoherencePairs d m : Set _))) := by
  rw [cumulativeCoherence_def]
  congr 2
  ext v
  refine ⟨fun ⟨a, b, hca, hba, hv⟩ ↦ ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ a),
      Finset.mem_univ b⟩, hca, hba⟩), hv.symm⟩,
    fun ⟨⟨a, b⟩, h, hv⟩ ↦ ?_⟩
  rcases (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2 with ⟨hca, hba⟩
  exact ⟨a, b, hca, hba, hv.symm⟩

/-- Nonnegativity of `cumulativeCoherence`. -/
theorem cumulativeCoherence_nonneg {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (m : ℕ) :
    0 ≤ cumulativeCoherence Φ m := by
  rw [cumulativeCoherence_eq_finSup]
  exact zero_le_sSup_insert_zero_image _ _

/-- At $m = 0$, cumulative coherence vanishes: $\mu_1(0) = 0$. -/
@[simp]
theorem cumulativeCoherence_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) :
    cumulativeCoherence Φ 0 = 0 := by
  refine le_antisymm ?_ (cumulativeCoherence_nonneg Φ 0)
  rw [cumulativeCoherence_eq_finSup, sSup_insert_zero_image_le_iff _ _ le_rfl]
  rintro ⟨Λ, j⟩ hp
  simp only [validCoherencePairs, Finset.mem_filter, Finset.card_eq_zero] at hp
  simp [hp.2.1]

/-- Upper-bound characterization for `cumulativeCoherence`. -/
theorem cumulativeCoherence_le_iff {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (m : ℕ)
    {C : ℝ} (hC : 0 ≤ C) :
    cumulativeCoherence Φ m ≤ C ↔
      ∀ (Λ : Finset (Fin d)) (j : Fin d), Λ.card = m → j ∉ Λ →
        ∑ i ∈ Λ, |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ| ≤ C := by
  rw [cumulativeCoherence_eq_finSup, sSup_insert_zero_image_le_iff _ _ hC]
  simp only [validCoherencePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
    Finset.subset_univ, Finset.mem_univ, and_self, true_and, Prod.forall, and_imp]

/-- Sum bound by `cumulativeCoherence`: for any $\Lambda$ with $|\Lambda| = m$ and
$j \notin \Lambda$,
$\sum_{i \in \Lambda} |\langle \boldsymbol{\varphi}_i, \boldsymbol{\varphi}_j \rangle| \le
  \mu_1(m)$. -/
theorem sum_abs_inner_le_cumulativeCoherence {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Λ : Finset (Fin d)} {j : Fin d} (hj : j ∉ Λ) :
    ∑ i ∈ Λ, |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ| ≤ cumulativeCoherence Φ Λ.card :=
  (cumulativeCoherence_le_iff Φ Λ.card (cumulativeCoherence_nonneg Φ Λ.card)).mp le_rfl Λ j rfl hj

/-- Monotonicity of `cumulativeCoherence`: $\mu_1(m_1) \le \mu_1(m_2)$ whenever
$m_1 \le m_2 < d$. -/
theorem cumulativeCoherence_mono {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hm₂ : m₂ < d) :
    cumulativeCoherence Φ m₁ ≤ cumulativeCoherence Φ m₂ := by
  refine (cumulativeCoherence_le_iff Φ m₁ (cumulativeCoherence_nonneg Φ m₂)).mpr
    fun Λ₁ j hcard₁ hj₁ ↦ ?_
  have hsub₁ : Λ₁ ⊆ Finset.univ.erase j := Finset.subset_erase.mpr ⟨Finset.subset_univ _, hj₁⟩
  have hcard_sdiff : m₂ - m₁ ≤ ((Finset.univ.erase j) \ Λ₁).card := by
    rw [Finset.card_sdiff_of_subset hsub₁, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin, hcard₁]
    omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard_sdiff
  have hdisj : Disjoint Λ₁ t :=
    Finset.disjoint_left.mpr fun x hx ht ↦ (Finset.mem_sdiff.mp (ht_sub ht)).2 hx
  let Λ₂ : Finset (Fin d) := Λ₁ ∪ t
  have hsub₂ : Λ₂ ⊆ Finset.univ.erase j :=
    Finset.union_subset hsub₁ (ht_sub.trans Finset.sdiff_subset)
  have hj₂ : j ∉ Λ₂ := fun hmem ↦ Finset.notMem_erase j Finset.univ (hsub₂ hmem)
  have hcard₂ : Λ₂.card = m₂ := by
    rw [Finset.card_union_of_disjoint hdisj, hcard₁, ht_card]
    omega
  calc
    ∑ i ∈ Λ₁, |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ|
      ≤ ∑ i ∈ Λ₂, |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ| :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ abs_nonneg _
    _ ≤ cumulativeCoherence Φ m₂ :=
        hcard₂ ▸ sum_abs_inner_le_cumulativeCoherence Φ hj₂

/-- General subset sum bound: if $|\Lambda| \le m < d$ and $j \notin \Lambda$, then
$\sum_{i \in \Lambda} |\langle \boldsymbol{\varphi}_i, \boldsymbol{\varphi}_j \rangle| \le
  \mu_1(m)$. -/
theorem sum_abs_inner_le_cumulativeCoherence_of_le {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Λ : Finset (Fin d)} {j : Fin d} {m : ℕ} (hcard : Λ.card ≤ m) (hm : m < d)
    (hj : j ∉ Λ) :
    ∑ i ∈ Λ, |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ| ≤ cumulativeCoherence Φ m :=
  (sum_abs_inner_le_cumulativeCoherence Φ hj).trans (cumulativeCoherence_mono Φ hcard hm)

/-- Pairwise inner-product bound in terms of `Matrix.mutualCoherence` for unit-column
dictionaries. -/
theorem abs_inner_le_mutualCoherence {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    (hΦ : IsUnitColumnDictionary Φ) {i j : Fin d} (hij : i ≠ j) :
    |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ| ≤ Φ.mutualCoherence := by
  have h := Matrix.abs_inner_colEuclidean_le_mutualCoherence Φ hij
  simpa [hΦ i, hΦ j] using h

/-- Linear coherence bound $\mu_1(m) \le m \cdot \mu$ for unit-column dictionaries. -/
theorem cumulativeCoherence_le_nat_mul_mutualCoherence {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    (hΦ : IsUnitColumnDictionary Φ) (m : ℕ) :
    cumulativeCoherence Φ m ≤ (m : ℝ) * Φ.mutualCoherence := by
  refine (cumulativeCoherence_le_iff Φ m
    (mul_nonneg (Nat.cast_nonneg m) (Matrix.mutualCoherence_nonneg Φ))).mpr
    fun Λ j hcard hj ↦ ?_
  calc
    ∑ i ∈ Λ, |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ|
      ≤ ∑ _i ∈ Λ, Φ.mutualCoherence :=
        Finset.sum_le_sum fun i hi ↦
          abs_inner_le_mutualCoherence hΦ (fun heq ↦ hj (heq ▸ hi))
    _ = (m : ℝ) * Φ.mutualCoherence := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- For unit-column dictionaries, $\mu_1(1) = \mu$. -/
theorem cumulativeCoherence_one {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    (hΦ : IsUnitColumnDictionary Φ) :
    cumulativeCoherence Φ 1 = Φ.mutualCoherence := by
  refine le_antisymm ?_ ?_
  · simpa using cumulativeCoherence_le_nat_mul_mutualCoherence hΦ 1
  · refine (Matrix.mutualCoherence_le_iff Φ (cumulativeCoherence_nonneg Φ 1)).mpr
      fun i j hij ↦ ?_
    have h1 := sum_abs_inner_le_cumulativeCoherence Φ (Λ := {i}) (j := j)
      (Finset.notMem_singleton.mpr hij.symm)
    simpa [hΦ i, hΦ j] using h1

/-! ### Section 6: Operation Count Comparison Between QR-OMP and OMP-SR -/

/-- Flops to update $Q_t$ and $R_t$ at iteration $t$ of QR-based OMP:
$(d - t)(4N - 1) + 3N + 1$. -/
def qrOmpUpdateFlops (N d t : ℕ) : ℕ :=
  (d - t) * (4 * N - 1) + 3 * N + 1

/-- Definitional formula for `qrOmpUpdateFlops`. -/
theorem qrOmpUpdateFlops_def (N d t : ℕ) :
    qrOmpUpdateFlops N d t = (d - t) * (4 * N - 1) + 3 * N + 1 :=
  rfl

/-- Flops to update $\boldsymbol{h} = Q_t^\top \boldsymbol{y}$ at iteration $t$ of QR-based OMP:
$2N$. -/
def qrOmpRhsFlops (N : ℕ) : ℕ :=
  2 * N

/-- Definitional formula for `qrOmpRhsFlops`. -/
theorem qrOmpRhsFlops_def (N : ℕ) : qrOmpRhsFlops N = 2 * N :=
  rfl

/-- Flops for back-substitution $R_t \boldsymbol{x} = \boldsymbol{h}$ at iteration $t$ of QR-based
OMP: $t^2$. -/
def qrOmpBackSubFlops (t : ℕ) : ℕ :=
  t ^ 2

/-- Definitional formula for `qrOmpBackSubFlops`. -/
theorem qrOmpBackSubFlops_def (t : ℕ) : qrOmpBackSubFlops t = t ^ 2 :=
  rfl

/-- Total flops at iteration $t$ of QR-based OMP: $(d - t)(4N - 1) + 5N + 1 + t^2$. -/
def qrOmpTotalFlops (N d t : ℕ) : ℕ :=
  (d - t) * (4 * N - 1) + 5 * N + 1 + t ^ 2

/-- Definitional formula for `qrOmpTotalFlops`. -/
theorem qrOmpTotalFlops_def (N d t : ℕ) :
    qrOmpTotalFlops N d t = (d - t) * (4 * N - 1) + 5 * N + 1 + t ^ 2 :=
  rfl

/-- Total QR-based OMP flops decompose into update, RHS projection, and back-substitution
costs. -/
theorem qrOmpTotalFlops_eq_sum (N d t : ℕ) :
    qrOmpTotalFlops N d t = qrOmpUpdateFlops N d t + qrOmpRhsFlops N + qrOmpBackSubFlops t := by
  simp only [qrOmpTotalFlops, qrOmpUpdateFlops, qrOmpRhsFlops, qrOmpBackSubFlops]
  omega

/-- Flops to compute $\gamma_{l, t}$ for $l = 0, \dots, t - 1$ at iteration $t$ of OMP-SR:
$2Nt$. -/
def ompSrGammaFlops (N t : ℕ) : ℕ :=
  2 * N * t

/-- Definitional formula for `ompSrGammaFlops`. -/
theorem ompSrGammaFlops_def (N t : ℕ) : ompSrGammaFlops N t = 2 * N * t :=
  rfl

/-- Flops to compute $\beta_t$ at iteration $t$ of OMP-SR: $4N - 1$. -/
def ompSrBetaFlops (N : ℕ) : ℕ :=
  4 * N - 1

/-- Definitional formula for `ompSrBetaFlops`. -/
theorem ompSrBetaFlops_def (N : ℕ) : ompSrBetaFlops N = 4 * N - 1 :=
  rfl

/-- Flops for coefficient backtracking updates $b_l$ at iteration $t$ of OMP-SR: $t^2 - t$. -/
def ompSrBackSubFlops (t : ℕ) : ℕ :=
  t ^ 2 - t

/-- Definitional formula for `ompSrBackSubFlops`. -/
theorem ompSrBackSubFlops_def (t : ℕ) : ompSrBackSubFlops t = t ^ 2 - t :=
  rfl

/-- Total flops at iteration $t$ of OMP-SR: $t(2N - 1) + 4N - 1 + t^2$. -/
def ompSrTotalFlops (N t : ℕ) : ℕ :=
  t * (2 * N - 1) + 4 * N - 1 + t ^ 2

/-- Definitional formula for `ompSrTotalFlops`. -/
theorem ompSrTotalFlops_def (N t : ℕ) :
    ompSrTotalFlops N t = t * (2 * N - 1) + 4 * N - 1 + t ^ 2 :=
  rfl

/-- Total OMP-SR flops decompose into $\gamma_{l, t}$, $\beta_t$, and coefficient backtracking
costs whenever $N \ge 1$. -/
theorem ompSrTotalFlops_eq_sum {N : ℕ} (hN : 1 ≤ N) (t : ℕ) :
    ompSrTotalFlops N t = ompSrGammaFlops N t + ompSrBetaFlops N + ompSrBackSubFlops t := by
  simp only [ompSrTotalFlops, ompSrGammaFlops, ompSrBetaFlops, ompSrBackSubFlops]
  have h1 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
  have h2 : t ≤ 2 * N * t := by nlinarith
  have h3 : 1 ≤ 4 * N := by omega
  have h4 : 1 ≤ t * (2 * N - 1) + 4 * N := by omega
  have h5 : 1 ≤ 2 * N := by omega
  zify [h1, h2, h3, h4, h5]
  ring

/-- Whenever $t(2N - 1) < (d - t)(4N - 1)$ and $N \ge 1$, OMP-SR uses at least $N + 2$ fewer
flops than QR-based OMP at iteration $t$. -/
theorem ompSrTotalFlops_add_le_qrOmpTotalFlops {N d t : ℕ} (hN : 1 ≤ N)
    (ht : t * (2 * N - 1) < (d - t) * (4 * N - 1)) :
    ompSrTotalFlops N t + (N + 2) ≤ qrOmpTotalFlops N d t := by
  simp only [ompSrTotalFlops, qrOmpTotalFlops]
  have h1 : 1 ≤ 4 * N := by omega
  omega

end Papers.arxiv_2404_00146
