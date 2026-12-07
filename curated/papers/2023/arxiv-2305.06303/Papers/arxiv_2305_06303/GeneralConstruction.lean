module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Nikhil Krishnan, Myna Vajha, Vinayak
   Ramkumar, P. Vijay Kumar, "Explicit Information-Debt-Optimal Streaming Codes With Small
   Memory", arXiv:2305.06303 (v1), https://arxiv.org/abs/2305.06303. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06303.Defs
public import Papers.arxiv_2305_06303.DominantPerm
public import PaperLib.InformationTheory.Coding.Superregular
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Explicit $i$DOS Code Construction for General Memory and Superregular Matrices

This module formalizes Section IV and Appendices E and F of M. Nikhil Krishnan, Myna Vajha,
Vinayak Ramkumar, and P. Vijay Kumar, *Explicit Information-Debt-Optimal Streaming Codes With Small
Memory* (`arXiv:2305.06303v1`).

## Main declarations

* `Papers.arxiv_2305_06303.IsTrivialTerm`, `Papers.arxiv_2305_06303.IsNontrivialTerm`,
  `Papers.arxiv_2305_06303.IsNontrivialSquareMatrix`,
  `Papers.arxiv_2305_06303.squareSubmatrix`, `Papers.arxiv_2305_06303.IsSuperregular`,
  `Papers.arxiv_2305_06303.isSuperregular_of_matrixIsSuperregular`,
  `Papers.arxiv_2305_06303.matrixIsSuperregular_of_isSuperregular`:
  Leibniz determinant terms, non-trivial square submatrices, superregular matrices, and bridges
  to `Matrix.IsSuperregular` from `PaperLib.InformationTheory.Coding.Superregular`.
* `Papers.arxiv_2305_06303.IsSuperregularExpMatrix`,
  `Papers.arxiv_2305_06303.IsSuperregularExpMatrix.submatrix`,
  `Papers.arxiv_2305_06303.IsSuperregularExpMatrix.exists_unique_min_permSum`,
  `Papers.arxiv_2305_06303.isSuperregular_expMatrix`,
  `Papers.arxiv_2305_06303.isSuperregular_of_expWitness`,
  `Papers.arxiv_2305_06303.exists_isSuperregular_of_expWitness_two_by_two`:
  the four exponent-matrix conditions for superregularity (positivity, $-\infty$ propagation
  downward or rightward, row doubling from right to left, and column doubling from top to bottom),
  preservation under order-preserving submatrices, uniqueness of the minimum finite permutation
  sum, and the superregularity criteria for $\alpha^M$ and witness-exponent matrices $B$.
* `Papers.arxiv_2305_06303.constrBExp`, `Papers.arxiv_2305_06303.constrBM`,
  `Papers.arxiv_2305_06303.constrBCode`,
  `Papers.arxiv_2305_06303.matrixIsSuperregular_expMatrix_constrBM`,
  `Papers.arxiv_2305_06303.matrixIsSuperregular_constrBCode_G`:
  Construction B explicit $(n, k, m)$ convolutional code with exponent matrices
  $M^{(t)}(i, j) = 2^{t n + i + k - 1 - j}$, together with `Matrix.IsSuperregular` bridges for
  every generator component $G^{(t)}$.
* `Papers.arxiv_2305_06303.constrBM_example2_t0`,
  `Papers.arxiv_2305_06303.constrBM_example2_t1`,
  `Papers.arxiv_2305_06303.constrBM_example2_t2`,
  `Papers.arxiv_2305_06303.constrA_degree_bound_lt_constrB_unitMem`:
  concrete evaluation on the $(n = 4, k = 2, m = 2)$ benchmark of Example 2 and the field extension
  degree bound comparison of Remark 3 for $m = 1$.
* `Papers.arxiv_2305_06303.constrBCheckM`,
  `Papers.arxiv_2305_06303.isSuperregularExpMatrix_constrBCheckM`,
  `Papers.arxiv_2305_06303.isSuperregular_expMatrix_constrBCheckM`,
  `Papers.arxiv_2305_06303.isIDOSCode_constrBCode`,
  `Papers.arxiv_2305_06303.exists_isIDOSCode_constrBCode_galoisField`,
  `Papers.arxiv_2305_06303.exists_isIDOSCode_constrBCode_two_one_galoisField_3`,
  `Papers.arxiv_2305_06303.exists_isIDOSCode_constrBCode_unitMem_galoisField_17`,
  `Papers.arxiv_2305_06303.example2BenchmarkPattern`,
  `Papers.arxiv_2305_06303.fig10BenchmarkPattern`:
  the $\ell n \times \ell k$ window exponent matrix $\check{M}$, its superregularity, the main
  theorem establishing that Construction B yields an $(n, k, m, \tau)$ $i$DOS code over any
  degree-$d$ finite field extension whenever $d > 2^{(m + 1) n + k - 2} (\tau + 1) k$, its
  existence instantiation over `GaloisField 2 d`, and non-vacuity benchmark patterns.

## Source correspondence

* Appendix E (`\label{sec:superregular}`, lines 835–837): `IsTrivialTerm`, `IsNontrivialTerm`,
  `IsNontrivialSquareMatrix`, `squareSubmatrix`, `IsSuperregular`.
* Appendix F, Theorem 3 (`\label{thm:superreg}`, lines 843–852): `IsSuperregularExpMatrix`,
  `IsSuperregularExpMatrix.exists_unique_min_permSum`, `isSuperregular_expMatrix`,
  `isSuperregular_of_expWitness`.
* Section IV, Construction B (`\label{constr:explicit_all}`, lines 509–514): `constrBExp`,
  `constrBM`, `constrBCode`.
* Section IV, Example 2 (`\label{sec:constrB_example}`, lines 516–536): `constrBM_example2_t0`,
  `constrBM_example2_t1`, `constrBM_example2_t2`, `example2BenchmarkPattern`.
* Section IV, Remark 3 (lines 544–547): `constrA_degree_bound_lt_constrB_unitMem`.
* Section IV, Theorem 2 & Appendix F (`\label{thm:explicit_all}`, `\label{sec:explicit_all_proof}`,
  `\label{fig:general_constr_example}`, lines 538–540 & 854–876): `constrBCheckM`,
  `isSuperregularExpMatrix_constrBCheckM`, `isSuperregular_expMatrix_constrBCheckM`,
  `isIDOSCode_constrBCode`, `fig10BenchmarkPattern`.
-/

public section

namespace Papers.arxiv_2305_06303

open BigOperators

/-! ## Appendix E: Superregular Matrices -/

/-- A permutation $\sigma \in S_x$ gives a trivial term $\prod_{i=1}^x C(\sigma(i), i)$ in the
Leibniz determinant expansion of an $x \times x$ matrix $C$ if $C(\sigma(i), i) = 0$ for at least
one index $i$. -/
def IsTrivialTerm {R : Type*} [Zero R] {x : ℕ}
    (C : Matrix (Fin x) (Fin x) R) (σ : Equiv.Perm (Fin x)) : Prop :=
  ∃ i : Fin x, C (σ i) i = 0

theorem isTrivialTerm_def {R : Type*} [Zero R] {x : ℕ}
    (C : Matrix (Fin x) (Fin x) R) (σ : Equiv.Perm (Fin x)) :
    IsTrivialTerm C σ ↔ ∃ i : Fin x, C (σ i) i = 0 :=
  Iff.rfl

/-- A permutation $\sigma \in S_x$ gives a non-trivial term $\prod_{i=1}^x C(\sigma(i), i)$ in the
Leibniz determinant expansion of an $x \times x$ matrix $C$ if $C(\sigma(i), i) \neq 0$ for every
index $i$. -/
def IsNontrivialTerm {R : Type*} [Zero R] {x : ℕ}
    (C : Matrix (Fin x) (Fin x) R) (σ : Equiv.Perm (Fin x)) : Prop :=
  ∀ i : Fin x, C (σ i) i ≠ 0

theorem isNontrivialTerm_def {R : Type*} [Zero R] {x : ℕ}
    (C : Matrix (Fin x) (Fin x) R) (σ : Equiv.Perm (Fin x)) :
    IsNontrivialTerm C σ ↔ ∀ i : Fin x, C (σ i) i ≠ 0 :=
  Iff.rfl

@[simp]
theorem not_isTrivialTerm_iff {R : Type*} [Zero R] {x : ℕ}
    (C : Matrix (Fin x) (Fin x) R) (σ : Equiv.Perm (Fin x)) :
    ¬ IsTrivialTerm C σ ↔ IsNontrivialTerm C σ := by
  simp [IsTrivialTerm, IsNontrivialTerm]

@[simp]
theorem not_isNontrivialTerm_iff {R : Type*} [Zero R] {x : ℕ}
    (C : Matrix (Fin x) (Fin x) R) (σ : Equiv.Perm (Fin x)) :
    ¬ IsNontrivialTerm C σ ↔ IsTrivialTerm C σ := by
  classical
  simp [IsTrivialTerm, IsNontrivialTerm]

/-- An $x \times x$ square matrix $C$ is a non-trivial square matrix if at least one permutation
$\sigma \in S_x$ yields a non-trivial Leibniz term ($\forall i, C(\sigma(i), i) \neq 0$). -/
def IsNontrivialSquareMatrix {R : Type*} [Zero R] {x : ℕ}
    (C : Matrix (Fin x) (Fin x) R) : Prop :=
  ∃ σ : Equiv.Perm (Fin x), IsNontrivialTerm C σ

theorem isNontrivialSquareMatrix_def {R : Type*} [Zero R] {x : ℕ}
    (C : Matrix (Fin x) (Fin x) R) :
    IsNontrivialSquareMatrix C ↔ ∃ σ : Equiv.Perm (Fin x), IsNontrivialTerm C σ :=
  Iff.rfl

/-- If every diagonal entry of a square matrix $C$ is non-zero, then the identity permutation
witnesses that $C$ is a non-trivial square matrix. -/
theorem isNontrivialSquareMatrix_of_diag_ne_zero {R : Type*} [Zero R] {x : ℕ}
    (C : Matrix (Fin x) (Fin x) R) (hdiag : ∀ i : Fin x, C i i ≠ 0) :
    IsNontrivialSquareMatrix C :=
  ⟨1, fun i ↦ hdiag i⟩

/-- Any non-trivial term of an exponent evaluation matrix $\alpha^N$ has finite permutation sum
`permSum N σ ≠ ⊥`. -/
theorem IsNontrivialTerm.permSum_ne_bot {R : Type*} [Semiring R] {α : R} {x : ℕ}
    {N : Matrix (Fin x) (Fin x) (WithBot ℕ)} {σ : Equiv.Perm (Fin x)}
    (h : IsNontrivialTerm (expMatrix α N) σ) :
    permSum N σ ≠ ⊥ := by
  rw [permSum_def, sum_withBot_ne_bot_iff]
  intro i _ hbot
  apply h i
  simp [hbot]

/-- Over a domain with $\alpha \neq 0$, a permutation $\sigma$ is a non-trivial term of $\alpha^N$
if and only if `permSum N σ ≠ ⊥`. -/
theorem isNontrivialTerm_expMatrix_iff {R : Type*} [Semiring R] [NoZeroDivisors R]
    {α : R} (hα : α ≠ 0) {x : ℕ} (N : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (σ : Equiv.Perm (Fin x)) :
    IsNontrivialTerm (expMatrix α N) σ ↔ permSum N σ ≠ ⊥ := by
  refine ⟨IsNontrivialTerm.permSum_ne_bot, fun h i ↦ ?_⟩
  rw [permSum_def] at h
  have hne : N (σ i) i ≠ ⊥ :=
    (sum_withBot_ne_bot_iff Finset.univ (fun j ↦ N (σ j) j)).mp h i (Finset.mem_univ i)
  rw [expMatrix_apply, expEntry_of_ne_bot α hne]
  exact pow_ne_zero _ hα

/-- If $\alpha^N$ is a non-trivial square matrix, then $N$ has at least one permutation with finite
permutation sum. -/
theorem IsNontrivialSquareMatrix.exists_permSum_ne_bot {R : Type*} [Semiring R] {α : R} {x : ℕ}
    {N : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    (h : IsNontrivialSquareMatrix (expMatrix α N)) :
    ∃ σ : Equiv.Perm (Fin x), permSum N σ ≠ ⊥ := by
  rcases h with ⟨σ, hσ⟩
  exact ⟨σ, hσ.permSum_ne_bot⟩

/-- Over a domain with $\alpha \neq 0$, $\alpha^N$ is a non-trivial square matrix if and only if
$N$ possesses at least one permutation with finite permutation sum. -/
theorem isNontrivialSquareMatrix_expMatrix_iff {R : Type*} [Semiring R] [NoZeroDivisors R]
    {α : R} (hα : α ≠ 0) {x : ℕ}
    (N : Matrix (Fin x) (Fin x) (WithBot ℕ)) :
    IsNontrivialSquareMatrix (expMatrix α N) ↔ ∃ σ : Equiv.Perm (Fin x), permSum N σ ≠ ⊥ := by
  simp_rw [IsNontrivialSquareMatrix, isNontrivialTerm_expMatrix_iff hα]

/-- The $x \times x$ square submatrix of a $y \times z$ matrix $B$ selected by strictly increasing
row and column embeddings `rEmb : Fin x ↪o Fin y` and `cEmb : Fin x ↪o Fin z`. -/
def squareSubmatrix {R : Type*} {x y z : ℕ} (B : Matrix (Fin y) (Fin z) R)
    (rEmb : Fin x ↪o Fin y) (cEmb : Fin x ↪o Fin z) :
    Matrix (Fin x) (Fin x) R :=
  B.submatrix rEmb cEmb

@[simp, grind =]
theorem squareSubmatrix_apply {R : Type*} {x y z : ℕ} (B : Matrix (Fin y) (Fin z) R)
    (rEmb : Fin x ↪o Fin y) (cEmb : Fin x ↪o Fin z) (i j : Fin x) :
    squareSubmatrix B rEmb cEmb i j = B (rEmb i) (cEmb j) := by
  rfl

/-- A $y \times z$ matrix $B$ over a commutative ring $R$ is superregular if every non-trivial
$x \times x$ square submatrix of $B$ is non-singular (has invertible determinant). -/
def IsSuperregular {R : Type*} [CommRing R] {y z : ℕ}
    (B : Matrix (Fin y) (Fin z) R) : Prop :=
  ∀ (x : ℕ) (rEmb : Fin x ↪o Fin y) (cEmb : Fin x ↪o Fin z),
    IsNontrivialSquareMatrix (B.submatrix rEmb cEmb) →
      IsUnit (B.submatrix rEmb cEmb).det

theorem isSuperregular_def {R : Type*} [CommRing R] {y z : ℕ}
    (B : Matrix (Fin y) (Fin z) R) :
    IsSuperregular B ↔
      ∀ (x : ℕ) (rEmb : Fin x ↪o Fin y) (cEmb : Fin x ↪o Fin z),
        IsNontrivialSquareMatrix (B.submatrix rEmb cEmb) →
          IsUnit (B.submatrix rEmb cEmb).det :=
  Iff.rfl

/-- Over a field $F$, a matrix $B$ is superregular if and only if every non-trivial square
submatrix of $B$ has non-zero determinant. -/
theorem isSuperregular_iff_det_ne_zero {F : Type*} [Field F] {y z : ℕ}
    (B : Matrix (Fin y) (Fin z) F) :
    IsSuperregular B ↔
      ∀ (x : ℕ) (rEmb : Fin x ↪o Fin y) (cEmb : Fin x ↪o Fin z),
        IsNontrivialSquareMatrix (B.submatrix rEmb cEmb) →
          (B.submatrix rEmb cEmb).det ≠ 0 := by
  simp [IsSuperregular]

/-- If $B$ is superregular, then for any $x$-element row subset $S \subseteq \mathrm{Fin}\ y$ and
$x$-element column subset $T \subseteq \mathrm{Fin}\ z$, the induced $x \times x$ square submatrix
is non-singular whenever it is non-trivial. -/
theorem IsSuperregular.isUnit_det_of_finset {R : Type*} [CommRing R] {x y z : ℕ}
    {B : Matrix (Fin y) (Fin z) R} (hB : IsSuperregular B)
    (S : Finset (Fin y)) (T : Finset (Fin z)) (hS : S.card = x) (hT : T.card = x)
    (hnt : IsNontrivialSquareMatrix (B.submatrix (S.orderEmbOfFin hS) (T.orderEmbOfFin hT))) :
    IsUnit (B.submatrix (S.orderEmbOfFin hS) (T.orderEmbOfFin hT)).det :=
  hB x (S.orderEmbOfFin hS) (T.orderEmbOfFin hT) hnt

/-- Any matrix satisfying `Matrix.IsSuperregular` in
`PaperLib.InformationTheory.Coding.Superregular` satisfies the paper's `IsSuperregular`
predicate. -/
theorem isSuperregular_of_matrixIsSuperregular {R : Type*} [CommRing R] {y z : ℕ}
    {B : Matrix (Fin y) (Fin z) R} (hB : B.IsSuperregular) :
    IsSuperregular B :=
  fun x rEmb cEmb _ ↦
    (Matrix.isSuperregular_def B).mp hB x rEmb cEmb rEmb.injective cEmb.injective

private lemma exists_orderEmb_perm_eq {s y : ℕ} (f : Fin s → Fin y) (hf : Function.Injective f) :
    ∃ (rEmb : Fin s ↪o Fin y) (σ : Equiv.Perm (Fin s)), rEmb ∘ σ = f := by
  classical
  let S : Finset (Fin y) := Finset.univ.image f
  have hS : S.card = s := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let rEmb : Fin s ↪o Fin y := S.orderEmbOfFin hS
  have hr_mem : ∀ i : Fin s, f i ∈ Set.range rEmb := by
    intro i
    dsimp [rEmb]
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  let g : Fin s → Fin s := fun i ↦ Classical.choose (hr_mem i)
  have hg_spec : ∀ i : Fin s, rEmb (g i) = f i := fun i ↦ Classical.choose_spec (hr_mem i)
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ heq
    apply hf
    rw [← hg_spec i₁, ← hg_spec i₂, heq]
  refine ⟨rEmb, Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hg_inj), ?_⟩
  funext i
  exact hg_spec i

private theorem isUnit_det_submatrix_orderEmb_perm {R : Type*} [CommRing R] {y z x : ℕ}
    (B : Matrix (Fin y) (Fin z) R) (rEmb : Fin x ↪o Fin y) (cEmb : Fin x ↪o Fin z)
    (σ₁ σ₂ : Equiv.Perm (Fin x)) :
    IsUnit (B.submatrix (rEmb ∘ σ₁) (cEmb ∘ σ₂)).det ↔
      IsUnit (B.submatrix rEmb cEmb).det := by
  let A : Matrix (Fin x) (Fin x) R := B.submatrix rEmb cEmb
  have hrow : B.submatrix (rEmb ∘ σ₁) (cEmb ∘ σ₂) = (A.submatrix σ₁ id).submatrix id σ₂ := by
    ext i j; rfl
  have hcol : ((A.submatrix σ₁ id).submatrix id σ₂).det =
      ((Matrix.transpose (A.submatrix σ₁ id)).submatrix σ₂ id).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [hrow, hcol, Matrix.det_permute, Matrix.det_transpose, Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with h₂ | h₂ <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h₁ | h₁ <;>
    simp [h₁, h₂, IsUnit.neg_iff, A]

/-- If `B : Matrix (Fin y) (Fin z) R` satisfies `IsSuperregular B` and every entry of `B` is a
unit, then `B` satisfies `Matrix.IsSuperregular` from
`PaperLib.InformationTheory.Coding.Superregular`. -/
theorem matrixIsSuperregular_of_isSuperregular {R : Type*} [CommRing R] {y z : ℕ}
    {B : Matrix (Fin y) (Fin z) R} (hB : IsSuperregular B) (hunit : ∀ i j, IsUnit (B i j)) :
    B.IsSuperregular := by
  rw [Matrix.isSuperregular_def]
  intro s f g hf hg
  rcases subsingleton_or_nontrivial R with _ | _
  · exact isUnit_of_subsingleton _
  · rcases exists_orderEmb_perm_eq f hf with ⟨rEmb, σ₁, rfl⟩
    rcases exists_orderEmb_perm_eq g hg with ⟨cEmb, σ₂, rfl⟩
    have hnt : IsNontrivialSquareMatrix (B.submatrix rEmb cEmb) :=
      isNontrivialSquareMatrix_of_diag_ne_zero _ fun i ↦ (hunit (rEmb i) (cEmb i)).ne_zero
    exact (isUnit_det_submatrix_orderEmb_perm B rEmb cEmb σ₁ σ₂).mpr (hB s rEmb cEmb hnt)

/-- Over a field `F`, if `B : Matrix (Fin y) (Fin z) F` satisfies `IsSuperregular B` and every
entry of `B` is non-zero, then `B` satisfies `Matrix.IsSuperregular`. -/
theorem matrixIsSuperregular_of_isSuperregular_of_ne_zero {F : Type*} [Field F] {y z : ℕ}
    {B : Matrix (Fin y) (Fin z) F} (hB : IsSuperregular B) (hne : ∀ i j, B i j ≠ 0) :
    B.IsSuperregular :=
  matrixIsSuperregular_of_isSuperregular hB fun i j ↦ (hne i j).isUnit

/-! ## Appendix F: Superregular Exponent Matrices and Proof of Superregularity Criterion -/

/-- An exponent matrix $M \in (\{-\infty\} \cup \mathbb{N})^{y \times z}$ satisfies the four
superregular exponent conditions if:
(1) every finite entry $M(i, j) \neq -\infty$ is a positive integer ($M(i, j) > 0$),
(2) whenever $M(i, j) = -\infty$, either all entries below $(i, j)$ in column $j$ are $-\infty$ or
    all entries to the right of $(i, j)$ in row $i$ are $-\infty$,
(3) finite entries in any row $i$ at least double from right to left ($j' < j \implies
    2 M(i, j) \le M(i, j')$), and
(4) finite entries in any column $j$ at least double from top to bottom ($i < i' \implies
    2 M(i, j) \le M(i', j)$). -/
def IsSuperregularExpMatrix {y z : ℕ} (M : Matrix (Fin y) (Fin z) (WithBot ℕ)) : Prop :=
  (∀ i j, M i j ≠ ⊥ → (0 : WithBot ℕ) < M i j) ∧
  (∀ i j, M i j = ⊥ → (∀ i', i < i' → M i' j = ⊥) ∨ (∀ j', j < j' → M i j' = ⊥)) ∧
  (∀ i j' j, j' < j → ∀ a b : ℕ,
    M i j = (a : WithBot ℕ) → M i j' = (b : WithBot ℕ) → 2 * a ≤ b) ∧
  (∀ i i' j, i < i' → ∀ a b : ℕ,
    M i j = (a : WithBot ℕ) → M i' j = (b : WithBot ℕ) → 2 * a ≤ b)

theorem isSuperregularExpMatrix_def {y z : ℕ} (M : Matrix (Fin y) (Fin z) (WithBot ℕ)) :
    IsSuperregularExpMatrix M ↔
      (∀ i j, M i j ≠ ⊥ → (0 : WithBot ℕ) < M i j) ∧
      (∀ i j, M i j = ⊥ → (∀ i', i < i' → M i' j = ⊥) ∨ (∀ j', j < j' → M i j' = ⊥)) ∧
      (∀ i j' j, j' < j → ∀ a b : ℕ,
        M i j = (a : WithBot ℕ) → M i j' = (b : WithBot ℕ) → 2 * a ≤ b) ∧
      (∀ i i' j, i < i' → ∀ a b : ℕ,
        M i j = (a : WithBot ℕ) → M i' j = (b : WithBot ℕ) → 2 * a ≤ b) :=
  Iff.rfl

theorem IsSuperregularExpMatrix.pos_of_ne_bot {y z : ℕ}
    {M : Matrix (Fin y) (Fin z) (WithBot ℕ)} (hM : IsSuperregularExpMatrix M)
    (i : Fin y) (j : Fin z) (h : M i j ≠ ⊥) :
    (0 : WithBot ℕ) < M i j :=
  hM.1 i j h

theorem IsSuperregularExpMatrix.one_le_unbotD_of_ne_bot {y z : ℕ}
    {M : Matrix (Fin y) (Fin z) (WithBot ℕ)} (hM : IsSuperregularExpMatrix M)
    (i : Fin y) (j : Fin z) (h : M i j ≠ ⊥) :
    1 ≤ (M i j).unbotD 0 := by
  have hpos := hM.pos_of_ne_bot i j h
  rw [← coe_unbotD_of_ne_bot h, Nat.cast_withBot] at hpos
  have hlt : 0 < (M i j).unbotD 0 := WithBot.coe_lt_coe.mp hpos
  omega

theorem IsSuperregularExpMatrix.bot_down_or_right {y z : ℕ}
    {M : Matrix (Fin y) (Fin z) (WithBot ℕ)} (hM : IsSuperregularExpMatrix M)
    (i : Fin y) (j : Fin z) (h : M i j = ⊥) :
    (∀ i', i < i' → M i' j = ⊥) ∨ (∀ j', j < j' → M i j' = ⊥) :=
  hM.2.1 i j h

theorem IsSuperregularExpMatrix.two_mul_le_of_col_lt {y z : ℕ}
    {M : Matrix (Fin y) (Fin z) (WithBot ℕ)} (hM : IsSuperregularExpMatrix M)
    {i : Fin y} {j' j : Fin z} (hj : j' < j) {a b : ℕ}
    (ha : M i j = (a : WithBot ℕ)) (hb : M i j' = (b : WithBot ℕ)) :
    2 * a ≤ b :=
  hM.2.2.1 i j' j hj a b ha hb

theorem IsSuperregularExpMatrix.two_mul_le_of_row_lt {y z : ℕ}
    {M : Matrix (Fin y) (Fin z) (WithBot ℕ)} (hM : IsSuperregularExpMatrix M)
    {i i' : Fin y} {j : Fin z} (hi : i < i') {a b : ℕ}
    (ha : M i j = (a : WithBot ℕ)) (hb : M i' j = (b : WithBot ℕ)) :
    2 * a ≤ b :=
  hM.2.2.2 i i' j hi a b ha hb

/-- The four superregular exponent conditions are preserved under taking any submatrix along
order-preserving row and column embeddings. -/
theorem IsSuperregularExpMatrix.submatrix {x₁ x₂ y z : ℕ}
    {M : Matrix (Fin y) (Fin z) (WithBot ℕ)} (hM : IsSuperregularExpMatrix M)
    (rEmb : Fin x₁ ↪o Fin y) (cEmb : Fin x₂ ↪o Fin z) :
    IsSuperregularExpMatrix (M.submatrix rEmb cEmb) := by
  refine ⟨fun i j h ↦ hM.pos_of_ne_bot (rEmb i) (cEmb j) h,
    fun i j h ↦ ?_,
    fun i j' j hj a b ha hb ↦ hM.two_mul_le_of_col_lt (cEmb.lt_iff_lt.mpr hj) ha hb,
    fun i i' j hi a b ha hb ↦ hM.two_mul_le_of_row_lt (rEmb.lt_iff_lt.mpr hi) ha hb⟩
  rcases hM.bot_down_or_right (rEmb i) (cEmb j) h with hdown | hright
  · exact Or.inl fun i' hi' ↦ hdown (rEmb i') (rEmb.lt_iff_lt.mpr hi')
  · exact Or.inr fun j' hj' ↦ hright (cEmb j') (cEmb.lt_iff_lt.mpr hj')

/-- Top-left finiteness property: if $i \le i'$ and $j' \le j$, and both $M(i, j)$ and $M(i', j')$
are finite ($\neq -\infty$), then the top-left corner $M(i, j')$ is also finite. -/
theorem IsSuperregularExpMatrix.top_left_ne_bot {y z : ℕ}
    {M : Matrix (Fin y) (Fin z) (WithBot ℕ)} (hM : IsSuperregularExpMatrix M)
    {i i' : Fin y} {j' j : Fin z} (hi : i ≤ i') (hj : j' ≤ j)
    (hij : M i j ≠ ⊥) (hi'j' : M i' j' ≠ ⊥) :
    M i j' ≠ ⊥ := by
  rcases eq_or_lt_of_le hi with rfl | hlt_i
  · exact hi'j'
  rcases eq_or_lt_of_le hj with rfl | hlt_j
  · exact hij
  intro hbot
  rcases hM.bot_down_or_right i j' hbot with hdown | hright
  · exact hi'j' (hdown i' hlt_i)
  · exact hij (hright j hlt_j)

/-- For a $2 \times 2$ subgrid $i < i'$ and $j' < j$ of a superregular exponent matrix $M$ in which
all four entries are finite, the anti-diagonal sum $M(i, j') + M(i', j)$ is strictly smaller than
the main-diagonal sum $M(i', j') + M(i, j)$. -/
theorem IsSuperregularExpMatrix.antidiag_add_lt_diag_add {y z : ℕ}
    {M : Matrix (Fin y) (Fin z) (WithBot ℕ)} (hM : IsSuperregularExpMatrix M)
    {i i' : Fin y} {j' j : Fin z} (hi : i < i') (hj : j' < j)
    (hij : M i j ≠ ⊥) (hi'j' : M i' j' ≠ ⊥) (hi'j : M i' j ≠ ⊥) :
    (M i j').unbotD 0 + (M i' j).unbotD 0 < (M i' j').unbotD 0 + (M i j).unbotD 0 := by
  have hij' : M i j' ≠ ⊥ := hM.top_left_ne_bot (le_of_lt hi) (le_of_lt hj) hij hi'j'
  have hcol := hM.two_mul_le_of_row_lt hi
    (coe_unbotD_of_ne_bot hij').symm (coe_unbotD_of_ne_bot hi'j').symm
  have hrow := hM.two_mul_le_of_col_lt hj
    (coe_unbotD_of_ne_bot hi'j).symm (coe_unbotD_of_ne_bot hi'j').symm
  have hpos := hM.one_le_unbotD_of_ne_bot i j hij
  omega

/-- Un-swapping an inversion $j' < j$ with $\sigma(j) < \sigma(j')$ and $N(\sigma(j'), j) \neq \bot$
yields a permutation $\sigma' = (\mathrm{swap}(j', j)).\mathrm{trans}\ \sigma$ with finite and
strictly smaller permutation sum. -/
private theorem IsSuperregularExpMatrix.permSum_swap_lt_of_inversion {x : ℕ}
    {N : Matrix (Fin x) (Fin x) (WithBot ℕ)} (hN : IsSuperregularExpMatrix N)
    {σ : Equiv.Perm (Fin x)} (hσ : permSum N σ ≠ ⊥)
    {j' j : Fin x} (hj : j' < j) (hinv : σ j < σ j') (hbot : N (σ j') j ≠ ⊥) :
    permSum N ((Equiv.swap j' j).trans σ) ≠ ⊥ ∧
      permSum N ((Equiv.swap j' j).trans σ) < permSum N σ := by
  let σ' : Equiv.Perm (Fin x) := (Equiv.swap j' j).trans σ
  have hσ_entry : ∀ k : Fin x, N (σ k) k ≠ ⊥ := by
    intro k
    have hσ' := hσ
    rw [permSum_def] at hσ'
    exact (sum_withBot_ne_bot_iff Finset.univ (fun i ↦ N (σ i) i)).mp hσ' k (Finset.mem_univ k)
  have hij' : N (σ j) j' ≠ ⊥ :=
    hN.top_left_ne_bot (le_of_lt hinv) (le_of_lt hj) (hσ_entry j) (hσ_entry j')
  have hσ'_entry : ∀ k : Fin x, N (σ' k) k ≠ ⊥ := by
    intro k
    dsimp [σ']
    by_cases hkj' : k = j'
    · subst hkj'
      rw [Equiv.swap_apply_left]
      exact hij'
    · by_cases hkj : k = j
      · subst hkj
        rw [Equiv.swap_apply_right]
        exact hbot
      · rw [Equiv.swap_apply_of_ne_of_ne hkj' hkj]
        exact hσ_entry k
  have hσ'_ne_bot : permSum N σ' ≠ ⊥ := by
    rw [permSum_def, sum_withBot_ne_bot_iff]
    intro k _
    exact hσ'_entry k
  refine ⟨hσ'_ne_bot, ?_⟩
  rw [permSum_def, permSum_def,
    sum_withBot_eq_coe_sum_unbotD Finset.univ _ (fun k _ ↦ hσ'_entry k),
    sum_withBot_eq_coe_sum_unbotD Finset.univ _ (fun k _ ↦ hσ_entry k),
    Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
  let S : Finset (Fin x) := (Finset.univ.erase j').erase j
  have hsplit : ∀ f : Fin x → ℕ,
      ∑ k : Fin x, f k = f j' + (f j + ∑ k ∈ S, f k) := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j'),
      ← Finset.add_sum_erase (Finset.univ.erase j') f
        (Finset.mem_erase.mpr ⟨ne_of_gt hj, Finset.mem_univ j⟩)]
  rw [hsplit (fun k ↦ (N (σ' k) k).unbotD 0), hsplit (fun k ↦ (N (σ k) k).unbotD 0)]
  have hS_eq : ∑ k ∈ S, (N (σ' k) k).unbotD 0 = ∑ k ∈ S, (N (σ k) k).unbotD 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hkj' : k ≠ j' := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    dsimp [σ']
    rw [Equiv.swap_apply_of_ne_of_ne hkj' hkj]
  have hswap_j' : σ' j' = σ j := by
    dsimp [σ']
    rw [Equiv.swap_apply_left]
  have hswap_j : σ' j = σ j' := by
    dsimp [σ']
    rw [Equiv.swap_apply_right]
  rw [hS_eq, hswap_j', hswap_j]
  have h2x2 := hN.antidiag_add_lt_diag_add hinv hj (hσ_entry j) (hσ_entry j') hbot
  omega

/-- A permutation $\sigma \in S_x$ is reduced with respect to an $x \times x$ exponent matrix $N$
if `permSum N σ ≠ ⊥` and for every inversion $j' < j$ with $\sigma(j) < \sigma(j')$, we have
$N(\sigma(j'), j) = \bot$. -/
private def IsReducedPerm {x : ℕ} (N : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (σ : Equiv.Perm (Fin x)) : Prop :=
  permSum N σ ≠ ⊥ ∧ ∀ j' j : Fin x, j' < j → σ j < σ j' → N (σ j') j = ⊥

/-- Any permutation achieving the minimum finite permutation sum of a superregular exponent matrix
$N$ is a reduced permutation. -/
private theorem IsSuperregularExpMatrix.isReducedPerm_of_min_permSum {x : ℕ}
    {N : Matrix (Fin x) (Fin x) (WithBot ℕ)} (hN : IsSuperregularExpMatrix N)
    {σ : Equiv.Perm (Fin x)} (hσ : permSum N σ ≠ ⊥)
    (hmin : ∀ τ : Equiv.Perm (Fin x), permSum N τ ≠ ⊥ → permSum N σ ≤ permSum N τ) :
    IsReducedPerm N σ := by
  refine ⟨hσ, fun j' j hj hinv ↦ ?_⟩
  by_contra hbot
  rcases hN.permSum_swap_lt_of_inversion hσ hj hinv hbot with ⟨hσ'_ne, hσ'_lt⟩
  exact not_lt_of_ge (hmin _ hσ'_ne) hσ'_lt

/-- In a reduced permutation $\sigma$ of an $(x + 1) \times (x + 1)$ matrix $N$, the column
$j_0 = \sigma^{-1}(\mathrm{last}\ x)$ assigned to the bottom row has $N(\mathrm{last}\ x, j_0)
\neq \bot$ and $N(\mathrm{last}\ x, j) = \bot$ for all $j > j_0$. -/
private theorem IsReducedPerm.last_row_rightmost_ne_bot {x : ℕ}
    {N : Matrix (Fin (x + 1)) (Fin (x + 1)) (WithBot ℕ)} {σ : Equiv.Perm (Fin (x + 1))}
    (hσ : IsReducedPerm N σ) :
    N (Fin.last x) (σ.symm (Fin.last x)) ≠ ⊥ ∧
      ∀ j : Fin (x + 1), σ.symm (Fin.last x) < j → N (Fin.last x) j = ⊥ := by
  let j₀ : Fin (x + 1) := σ.symm (Fin.last x)
  have hσj₀ : σ j₀ = Fin.last x := σ.apply_symm_apply (Fin.last x)
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have hσ1 := hσ.1
    rw [permSum_def] at hσ1
    have hentry := (sum_withBot_ne_bot_iff Finset.univ (fun k ↦ N (σ k) k)).mp hσ1 j₀
      (Finset.mem_univ j₀)
    rwa [hσj₀] at hentry
  · have hne : σ j ≠ Fin.last x := by
      intro heq
      rw [← hσj₀] at heq
      exact ne_of_gt hj (σ.injective heq)
    have hlt : σ j < σ j₀ := by
      rw [hσj₀]
      exact lt_of_le_of_ne (Fin.le_last (σ j)) hne
    rw [← hσj₀]
    exact hσ.2 j₀ j hj hlt

/-- Restriction of a permutation $\sigma \in S_{x+1}$ sending $j_0 \mapsto \mathrm{last}\ x$ to a
permutation of $\mathrm{Fin}\ x$ after deleting row $\mathrm{last}\ x$ and column $j_0$. -/
private noncomputable def restrictPermLast {x : ℕ} (σ : Equiv.Perm (Fin (x + 1)))
    (j₀ : Fin (x + 1)) (hσ : σ j₀ = Fin.last x) :
    Equiv.Perm (Fin x) := by
  have hne : ∀ k : Fin x, σ (j₀.succAbove k) ≠ Fin.last x := by
    intro k heq
    rw [← hσ] at heq
    exact Fin.succAbove_ne j₀ k (σ.injective heq)
  let f : Fin x → Fin x := fun k ↦ (σ (j₀.succAbove k)).castPred (hne k)
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    have h1 : (f k₁).castSucc = (f k₂).castSucc := congrArg Fin.castSucc heq
    simp only [f, Fin.castSucc_castPred] at h1
    exact (Fin.succAboveOrderEmb j₀).injective (σ.injective h1)
  exact Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj)

@[simp]
private theorem restrictPermLast_castSucc {x : ℕ} (σ : Equiv.Perm (Fin (x + 1)))
    (j₀ : Fin (x + 1)) (hσ : σ j₀ = Fin.last x) (k : Fin x) :
    (restrictPermLast σ j₀ hσ k).castSucc = σ (j₀.succAbove k) := by
  dsimp [restrictPermLast]
  rw [Fin.castSucc_castPred]

/-- Restricting a reduced permutation $\sigma \in S_{x+1}$ by deleting row $\mathrm{last}\ x$ and
column $j_0 = \sigma^{-1}(\mathrm{last}\ x)$ yields a reduced permutation of the corresponding
$x \times x$ submatrix. -/
private theorem IsReducedPerm.restrictLast {x : ℕ}
    {N : Matrix (Fin (x + 1)) (Fin (x + 1)) (WithBot ℕ)} {σ : Equiv.Perm (Fin (x + 1))}
    (hσ : IsReducedPerm N σ) (j₀ : Fin (x + 1)) (hj₀ : σ j₀ = Fin.last x) :
    IsReducedPerm (N.submatrix Fin.castSuccEmb (Fin.succAboveOrderEmb j₀))
      (restrictPermLast σ j₀ hj₀) := by
  let τ := restrictPermLast σ j₀ hj₀
  let N' := N.submatrix Fin.castSuccEmb (Fin.succAboveOrderEmb j₀)
  refine ⟨?_, fun k' k hk hinv ↦ ?_⟩
  · rw [permSum_def, sum_withBot_ne_bot_iff]
    intro k _
    change N (τ k).castSucc (j₀.succAbove k) ≠ ⊥
    rw [restrictPermLast_castSucc]
    have hσ1 := hσ.1
    rw [permSum_def] at hσ1
    exact (sum_withBot_ne_bot_iff Finset.univ (fun i ↦ N (σ i) i)).mp hσ1
      (j₀.succAbove k) (Finset.mem_univ _)
  · change N (τ k').castSucc (j₀.succAbove k) = ⊥
    rw [restrictPermLast_castSucc]
    have hcol_lt : j₀.succAbove k' < j₀.succAbove k :=
      (Fin.succAboveOrderEmb j₀).lt_iff_lt.mpr hk
    have hrow_lt : σ (j₀.succAbove k) < σ (j₀.succAbove k') := by
      rw [← restrictPermLast_castSucc σ j₀ hj₀ k, ← restrictPermLast_castSucc σ j₀ hj₀ k']
      exact Fin.castSucc_lt_castSucc_iff.mpr hinv
    exact hσ.2 (j₀.succAbove k') (j₀.succAbove k) hcol_lt hrow_lt

/-- Any $x \times x$ exponent matrix $N$ admits at most one reduced permutation. -/
private theorem IsReducedPerm.unique :
    ∀ {x : ℕ} {N : Matrix (Fin x) (Fin x) (WithBot ℕ)} {σ₁ σ₂ : Equiv.Perm (Fin x)},
      IsReducedPerm N σ₁ → IsReducedPerm N σ₂ → σ₁ = σ₂
  | 0, _, σ₁, σ₂, _, _ => Subsingleton.elim σ₁ σ₂
  | x + 1, N, σ₁, σ₂, h₁, h₂ => by
    rcases h₁.last_row_rightmost_ne_bot with ⟨hne₁, hbot₁⟩
    rcases h₂.last_row_rightmost_ne_bot with ⟨hne₂, hbot₂⟩
    have hj_eq : σ₁.symm (Fin.last x) = σ₂.symm (Fin.last x) := by
      rcases lt_trichotomy (σ₁.symm (Fin.last x)) (σ₂.symm (Fin.last x)) with hlt | heq | hgt
      · exact (hne₂ (hbot₁ _ hlt)).elim
      · exact heq
      · exact (hne₁ (hbot₂ _ hgt)).elim
    let j₀ : Fin (x + 1) := σ₁.symm (Fin.last x)
    have hσ₁ : σ₁ j₀ = Fin.last x := σ₁.apply_symm_apply (Fin.last x)
    have hσ₂ : σ₂ j₀ = Fin.last x := by
      change σ₂ (σ₁.symm (Fin.last x)) = Fin.last x
      rw [hj_eq, σ₂.apply_symm_apply]
    have hτ_eq : restrictPermLast σ₁ j₀ hσ₁ = restrictPermLast σ₂ j₀ hσ₂ :=
      IsReducedPerm.unique (h₁.restrictLast j₀ hσ₁) (h₂.restrictLast j₀ hσ₂)
    refine Equiv.ext fun j ↦ ?_
    by_cases hj : j = j₀
    · subst hj
      rw [hσ₁, hσ₂]
    · rcases Fin.exists_succAbove_eq hj with ⟨k, rfl⟩
      have hcast : (restrictPermLast σ₁ j₀ hσ₁ k).castSucc =
          (restrictPermLast σ₂ j₀ hσ₂ k).castSucc := by
        rw [hτ_eq]
      rw [restrictPermLast_castSucc, restrictPermLast_castSucc] at hcast
      exact hcast

/-- Every square matrix $N$ satisfying `IsSuperregularExpMatrix N` that possesses at least one
permutation with finite permutation sum has a unique permutation $\sigma_*$ achieving the minimum
finite permutation sum $s_*$. -/
theorem IsSuperregularExpMatrix.exists_unique_min_permSum {x : ℕ}
    {N : Matrix (Fin x) (Fin x) (WithBot ℕ)} (hN : IsSuperregularExpMatrix N)
    (hex : ∃ σ : Equiv.Perm (Fin x), permSum N σ ≠ ⊥) :
    ∃ (σ : Equiv.Perm (Fin x)) (s : ℕ),
      permSum N σ = (s : WithBot ℕ) ∧
      ∀ τ : Equiv.Perm (Fin x), τ ≠ σ → permSum N τ = ⊥ ∨ (s : WithBot ℕ) < permSum N τ := by
  classical
  let S : Finset (Equiv.Perm (Fin x)) := Finset.univ.filter (fun σ ↦ permSum N σ ≠ ⊥)
  have hS_ne : S.Nonempty := by
    rcases hex with ⟨σ₀, hσ₀⟩
    exact ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, hσ₀⟩⟩
  rcases Finset.exists_min_image S (fun σ ↦ (permSum N σ).unbotD 0) hS_ne with ⟨σ, hσS, hmin⟩
  have hσ_ne_bot : permSum N σ ≠ ⊥ := (Finset.mem_filter.mp hσS).2
  let s : ℕ := (permSum N σ).unbotD 0
  have hσ_eq : permSum N σ = (s : WithBot ℕ) := (coe_unbotD_of_ne_bot hσ_ne_bot).symm
  have hmin_le : ∀ τ : Equiv.Perm (Fin x), permSum N τ ≠ ⊥ → permSum N σ ≤ permSum N τ := by
    intro τ hτ
    have hle_nat : s ≤ (permSum N τ).unbotD 0 :=
      hmin τ (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩)
    rw [hσ_eq, ← coe_unbotD_of_ne_bot hτ, Nat.cast_withBot, Nat.cast_withBot]
    exact WithBot.coe_le_coe.mpr hle_nat
  have hσ_red : IsReducedPerm N σ := hN.isReducedPerm_of_min_permSum hσ_ne_bot hmin_le
  refine ⟨σ, s, hσ_eq, fun τ hτ_ne ↦ ?_⟩
  by_cases hτ_bot : permSum N τ = ⊥
  · exact Or.inl hτ_bot
  · refine Or.inr ?_
    have hle : (s : WithBot ℕ) ≤ permSum N τ := by
      rw [← hσ_eq]
      exact hmin_le τ hτ_bot
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hτ_red : IsReducedPerm N τ := by
      refine hN.isReducedPerm_of_min_permSum hτ_bot fun π hπ ↦ ?_
      rw [← heq, ← hσ_eq]
      exact hmin_le π hπ
    exact hτ_ne (IsReducedPerm.unique hτ_red hσ_red)

/-- Superregularity Criterion for Exponent Matrices: if $\alpha$ is a primitive element of a
degree-$d$ finite field extension $E / F$, $M$ is a $y \times z$ exponent matrix satisfying
`IsSuperregularExpMatrix M`, and $d$ exceeds every finite permutation sum of every square submatrix
of $M$, then $\alpha^M$ is superregular. -/
theorem isSuperregular_expMatrix {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {y z d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α)
    {M : Matrix (Fin y) (Fin z) (WithBot ℕ)} (hM : IsSuperregularExpMatrix M)
    (hbound : ∀ (x : ℕ) (rEmb : Fin x ↪o Fin y) (cEmb : Fin x ↪o Fin z)
      (τ : Equiv.Perm (Fin x)),
      permSum (M.submatrix rEmb cEmb) τ < (d : WithBot ℕ)) :
    IsSuperregular (expMatrix α M) := by
  intro x rEmb cEmb hnt
  rw [expMatrix_submatrix] at hnt ⊢
  have hN : IsSuperregularExpMatrix (M.submatrix rEmb cEmb) := hM.submatrix rEmb cEmb
  rcases hN.exists_unique_min_permSum hnt.exists_permSum_ne_bot with ⟨σ, s, hσ, hmin⟩
  exact isUnit_det_expMatrix_of_unique_min_permSum hα (M.submatrix rEmb cEmb) σ s hσ hmin
    (hbound x rEmb cEmb)

/-- Direct $B$-indexed statement of Theorem 3 (`\label{thm:superreg}`, Almeida–Napp–Pinto):
given any $y \times z$ matrix $B = [v_{i,j}]$ over a finite field extension $E / F$ with a
primitive element $\alpha$ of degree $d$ and positive-integer witness exponents $\beta_{i,j}$
satisfying conditions (1)–(4) and $d > \sum_{k} \beta_{r(\tau(k)), c(k)}$ for every non-trivial
permutation term $\tau$ of every square submatrix of $B$, the matrix $B$ is superregular. -/
theorem isSuperregular_of_expWitness {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {y z d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) (B : Matrix (Fin y) (Fin z) E) (β : Fin y → Fin z → ℕ)
    (h1 : ∀ i j, B i j ≠ 0 → 0 < β i j ∧ B i j = α ^ β i j)
    (h2 : ∀ i j, B i j = 0 → (∀ i', i < i' → B i' j = 0) ∨ (∀ j', j < j' → B i j' = 0))
    (h3 : ∀ i j' j, j' < j → B i j ≠ 0 → B i j' ≠ 0 → 2 * β i j ≤ β i j')
    (h4 : ∀ i i' j, i < i' → B i j ≠ 0 → B i' j ≠ 0 → 2 * β i j ≤ β i' j)
    (hbound : ∀ (x : ℕ) (rEmb : Fin x ↪o Fin y) (cEmb : Fin x ↪o Fin z)
      (τ : Equiv.Perm (Fin x)),
      IsNontrivialTerm (B.submatrix rEmb cEmb) τ →
        (∑ j : Fin x, β (rEmb (τ j)) (cEmb j)) < d) :
    IsSuperregular B := by
  classical
  let M : Matrix (Fin y) (Fin z) (WithBot ℕ) :=
    Matrix.of fun i j ↦ if B i j = 0 then ⊥ else (β i j : WithBot ℕ)
  have hM_apply : ∀ i j, M i j = if B i j = 0 then ⊥ else (β i j : WithBot ℕ) := fun _ _ ↦ rfl
  have hBM : expMatrix α M = B := by
    ext i j
    rw [expMatrix_apply, hM_apply]
    by_cases h0 : B i j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, expEntry_coe]
      exact (h1 i j h0).2.symm
  have hM : IsSuperregularExpMatrix M := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hne
      rw [hM_apply] at hne ⊢
      have h0 : B i j ≠ 0 := fun hz ↦ hne (by simp [hz])
      simpa [h0, Nat.cast_withBot, WithBot.coe_pos] using (h1 i j h0).1
    · intro i j hbot
      rw [hM_apply] at hbot
      have h0 : B i j = 0 := by by_contra hne; simp [hne] at hbot
      rcases h2 i j h0 with hcol | hrow
      · exact Or.inl fun i' hi' ↦ by rw [hM_apply]; simp [hcol i' hi']
      · exact Or.inr fun j' hj' ↦ by rw [hM_apply]; simp [hrow j' hj']
    · intro i j' j hlt a b ha hb
      rw [hM_apply] at ha hb
      have h0j : B i j ≠ 0 := fun hz ↦ by simp [hz] at ha
      have h0j' : B i j' ≠ 0 := fun hz ↦ by simp [hz] at hb
      simp only [h0j, h0j', ↓reduceIte, Nat.cast_withBot, WithBot.coe_inj] at ha hb
      rw [← ha, ← hb]; exact h3 i j' j hlt h0j h0j'
    · intro i i' j hlt a b ha hb
      rw [hM_apply] at ha hb
      have h0i : B i j ≠ 0 := fun hz ↦ by simp [hz] at ha
      have h0i' : B i' j ≠ 0 := fun hz ↦ by simp [hz] at hb
      simp only [h0i, h0i', ↓reduceIte, Nat.cast_withBot, WithBot.coe_inj] at ha hb
      rw [← ha, ← hb]; exact h4 i i' j hlt h0i h0i'
  have hMbound : ∀ (x : ℕ) (rEmb : Fin x ↪o Fin y) (cEmb : Fin x ↪o Fin z)
      (τ : Equiv.Perm (Fin x)),
      permSum (M.submatrix rEmb cEmb) τ < (d : WithBot ℕ) := by
    intro x rEmb cEmb τ
    by_cases hbot : permSum (M.submatrix rEmb cEmb) τ = ⊥
    · rw [hbot, Nat.cast_withBot]
      exact WithBot.bot_lt_coe d
    · have hne : ∀ j : Fin x, M (rEmb (τ j)) (cEmb j) ≠ ⊥ := fun j hj ↦
        hbot (permSum_eq_bot_of_eq_bot (by simpa [Matrix.submatrix_apply] using hj) rfl)
      have hnt : IsNontrivialTerm (B.submatrix rEmb cEmb) τ := fun j hz ↦ by
        simp only [Matrix.submatrix_apply] at hz
        exact hne j (by rw [hM_apply]; simp [hz])
      have hsum_eq : permSum (M.submatrix rEmb cEmb) τ =
          ((∑ j : Fin x, β (rEmb (τ j)) (cEmb j) : ℕ) : WithBot ℕ) := by
        rw [permSum_def, sum_withBot_eq_coe_sum_unbotD _ _ (fun j _ ↦ by
          simpa [Matrix.submatrix_apply] using hne j)]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnz : B (rEmb (τ j)) (cEmb j) ≠ 0 := by simpa [Matrix.submatrix_apply] using hnt j
        rw [Matrix.submatrix_apply, hM_apply]
        simp [hnz]
      rw [hsum_eq, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
      exact hbound x rEmb cEmb τ hnt
  rw [← hBM]
  exact isSuperregular_expMatrix hα hM hMbound

/-! ## Section IV: Construction B, Example 2, and Remark 3 -/

/-- The natural-number binary exponent $t n + i + (k - 1 - j)$ at position $(i, j)$ of the $t$-th
component matrix $M^{(t)}$ in Construction B ($0$-indexed: $i \in \mathrm{Fin}\ n$,
$j \in \mathrm{Fin}\ k$). -/
def constrBExp (n k t : ℕ) (i : Fin n) (j : Fin k) : ℕ :=
  t * n + i.val + (k - 1 - j.val)

@[simp, grind =]
theorem constrBExp_def (n k t : ℕ) (i : Fin n) (j : Fin k) :
    constrBExp n k t i j = t * n + i.val + (k - 1 - j.val) := by
  rfl

/-- The $n \times k$ exponent matrix $M^{(t)}$ of Construction B for $t \in \mathbb{N}$, defined by
$M^{(t)}(i, j) = 2^{t n + i + k - 1 - j}$. -/
def constrBM (n k t : ℕ) : Matrix (Fin n) (Fin k) (WithBot ℕ) :=
  Matrix.of fun i j ↦ ((2 ^ constrBExp n k t i j : ℕ) : WithBot ℕ)

@[simp, grind =]
theorem constrBM_apply (n k t : ℕ) (i : Fin n) (j : Fin k) :
    constrBM n k t i j = ((2 ^ (t * n + i.val + (k - 1 - j.val)) : ℕ) : WithBot ℕ) := by
  rfl

theorem constrBM_ne_bot (n k t : ℕ) (i : Fin n) (j : Fin k) :
    constrBM n k t i j ≠ ⊥ := by
  simp [constrBM_apply]

/-- Construction B: the explicit $(n, k, m)$ time-invariant convolutional code with generator
components $G^{(t)} = \alpha^{M^{(t)}}$ for $t \in \{0, \ldots, m\}$. -/
def constrBCode {F : Type*} [Semiring F] (α : F) (n k m : ℕ) : ConvCode F n k m where
  G t := expMatrix α (constrBM n k t.val)

@[simp, grind =]
theorem constrBCode_G_apply {F : Type*} [Semiring F] (α : F) (n k m : ℕ)
    (t : Fin (m + 1)) (i : Fin n) (j : Fin k) :
    (constrBCode α n k m).G t i j = α ^ (2 ^ (t.val * n + i.val + (k - 1 - j.val))) := by
  dsimp [constrBCode]
  rw [expMatrix_apply, constrBM_apply, expEntry_coe]

/-- Example 2 ($n = 4, k = 2, m = 2$): $M^{(0)}$ equals
$\begin{bmatrix} 2^1 & 2^0 \\ 2^2 & 2^1 \\ 2^3 & 2^2 \\ 2^4 & 2^3 \end{bmatrix}$. -/
theorem constrBM_example2_t0 :
    constrBM 4 2 0 =
      Matrix.of ![![(2 ^ 1 : WithBot ℕ), 2 ^ 0],
                  ![2 ^ 2, 2 ^ 1],
                  ![2 ^ 3, 2 ^ 2],
                  ![2 ^ 4, 2 ^ 3]] := by
  decide

/-- Example 2 ($n = 4, k = 2, m = 2$): $M^{(1)}$ equals
$\begin{bmatrix} 2^5 & 2^4 \\ 2^6 & 2^5 \\ 2^7 & 2^6 \\ 2^8 & 2^7 \end{bmatrix}$. -/
theorem constrBM_example2_t1 :
    constrBM 4 2 1 =
      Matrix.of ![![(2 ^ 5 : WithBot ℕ), 2 ^ 4],
                  ![2 ^ 6, 2 ^ 5],
                  ![2 ^ 7, 2 ^ 6],
                  ![2 ^ 8, 2 ^ 7]] := by
  decide

/-- Example 2 ($n = 4, k = 2, m = 2$): $M^{(2)}$ equals
$\begin{bmatrix} 2^9 & 2^8 \\ 2^{10} & 2^9 \\ 2^{11} & 2^{10} \\ 2^{12} & 2^{11} \end{bmatrix}$. -/
theorem constrBM_example2_t2 :
    constrBM 4 2 2 =
      Matrix.of ![![(2 ^ 9 : WithBot ℕ), 2 ^ 8],
                  ![2 ^ 10, 2 ^ 9],
                  ![2 ^ 11, 2 ^ 10],
                  ![2 ^ 12, 2 ^ 11]] := by
  decide

/-- Comparison of field extension degree lower bounds for unit memory ($m = 1$): the Construction A
degree bound $(n - 1) k^2 (\tau + 1)$ is strictly smaller than the $m = 1$ Construction B degree
bound $2^{2 n + k - 2} (\tau + 1) k$ for all $0 < k < n$ and $\tau \in \mathbb{N}$. -/
theorem constrA_degree_bound_lt_constrB_unitMem {n k τ : ℕ}
    (hk : 0 < k) (hkn : k < n) :
    (n - 1) * k ^ 2 * (τ + 1) < 2 ^ (2 * n + k - 2) * (τ + 1) * k := by
  have hn1 : n - 1 < 2 ^ n := lt_of_le_of_lt (Nat.sub_le n 1) Nat.lt_two_pow_self
  have hk_pow : k < 2 ^ (n + k - 2) := by
    refine lt_of_lt_of_le Nat.lt_two_pow_self ?_
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hprod_lt : (n - 1) * k < 2 ^ (2 * n + k - 2) := by
    have hmul : (n - 1) * k < 2 ^ n * 2 ^ (n + k - 2) :=
      Nat.mul_lt_mul_of_lt_of_le' hn1 (le_of_lt hk_pow) hk
    have hexp : n + (n + k - 2) = 2 * n + k - 2 := by omega
    rwa [← pow_add, hexp] at hmul
  calc (n - 1) * k ^ 2 * (τ + 1)
      = ((n - 1) * k) * ((τ + 1) * k) := by ring
    _ < 2 ^ (2 * n + k - 2) * ((τ + 1) * k) :=
        Nat.mul_lt_mul_of_pos_right hprod_lt (Nat.mul_pos (Nat.succ_pos τ) hk)
    _ = 2 ^ (2 * n + k - 2) * (τ + 1) * k := by ring

/-! ## Section IV & Appendix F: Window Exponent Matrix $\check{M}$ and Main Theorem -/

/-- The $\ell n \times \ell k$ window exponent matrix $\check{M}$ for Construction B over a window
of length $\ell$, indexed by flat row and column indices via `finProdFinEquiv`. -/
def constrBCheckM (n k m ℓ : ℕ) : Matrix (Fin (ℓ * n)) (Fin (ℓ * k)) (WithBot ℕ) :=
  Matrix.of fun row col ↦
    let pRow := finProdFinEquiv.symm row
    let pCol := finProdFinEquiv.symm col
    if pCol.1.val ≤ pRow.1.val ∧ pRow.1.val - pCol.1.val ≤ m then
      constrBM n k (pRow.1.val - pCol.1.val) pRow.2 pCol.2
    else ⊥

@[simp]
theorem constrBCheckM_finProdFinEquiv (n k m ℓ : ℕ)
    (r : Fin ℓ) (i : Fin n) (c : Fin ℓ) (j : Fin k) :
    constrBCheckM n k m ℓ (finProdFinEquiv (r, i)) (finProdFinEquiv (c, j)) =
      if c.val ≤ r.val ∧ r.val - c.val ≤ m then
        constrBM n k (r.val - c.val) i j
      else ⊥ := by
  dsimp [constrBCheckM]
  rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

/-- Evaluating `constrBCheckM n k m ℓ` at $\alpha$ matches `checkG (constrBCode α n k m) ℓ` under
`finProdFinEquiv`. -/
theorem expMatrix_constrBCheckM_apply {F : Type*} [Semiring F] (α : F) (n k m ℓ : ℕ)
    (row : Fin (ℓ * n)) (col : Fin (ℓ * k)) :
    expMatrix α (constrBCheckM n k m ℓ) row col =
      checkG (constrBCode α n k m) ℓ (finProdFinEquiv.symm row) (finProdFinEquiv.symm col) := by
  rw [expMatrix_apply, ← Prod.mk.eta (p := finProdFinEquiv.symm row),
    ← Prod.mk.eta (p := finProdFinEquiv.symm col), checkG_apply]
  dsimp [constrBCheckM, constrBCode]
  split_ifs with h <;> simp

/-- The window decoding matrix `Gdec (constrBCode α n k m) R hsum` is the $\ell k \times \ell k$
square submatrix of `expMatrix α (constrBCheckM n k m ℓ)` selected by `windowRowEmb R hsum` and the
identity column embedding. -/
theorem Gdec_constrBCode_eq_submatrix_expMatrix {F : Type*} [Semiring F] (α : F)
    {n k m ℓ : ℕ} (R : Fin ℓ → Finset (Fin n)) (hsum : ∑ t : Fin ℓ, (R t).card = ℓ * k) :
    Gdec (constrBCode α n k m) R hsum =
      (expMatrix α (constrBCheckM n k m ℓ)).submatrix
        (windowRowEmb R hsum) (OrderIso.refl (Fin (ℓ * k))).toOrderEmbedding := by
  ext row col
  rw [Gdec_apply, Matrix.submatrix_apply, expMatrix_constrBCheckM_apply]
  have hrow : finProdFinEquiv.symm (windowRowEmb R hsum row) = windowRow R hsum row := by
    rw [← finProdFinEquiv_windowRow R hsum row, finProdFinEquiv.symm_apply_apply]
  have hcol : finProdFinEquiv.symm ((OrderIso.refl (Fin (ℓ * k))).toOrderEmbedding col) =
      windowCol col := by
    change finProdFinEquiv.symm col = windowCol col
    conv_lhs => rw [← finProdFinEquiv_windowCol col]
    exact finProdFinEquiv.symm_apply_apply (windowCol col)
  rw [hrow, hcol]

/-- Lexicographic order characterization of `finProdFinEquiv.symm` on `Fin (ℓ * n)`. -/
private theorem finProdFinEquiv_symm_lt_iff {ℓ n : ℕ} (idx₁ idx₂ : Fin (ℓ * n)) :
    idx₁ < idx₂ ↔
      (finProdFinEquiv.symm idx₁).1.val < (finProdFinEquiv.symm idx₂).1.val ∨
        ((finProdFinEquiv.symm idx₁).1.val = (finProdFinEquiv.symm idx₂).1.val ∧
          (finProdFinEquiv.symm idx₁).2.val < (finProdFinEquiv.symm idx₂).2.val) := by
  let p₁ := finProdFinEquiv.symm idx₁
  let p₂ := finProdFinEquiv.symm idx₂
  have h1 : idx₁.val = p₁.2.val + n * p₁.1.val := by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply idx₁]
    exact finProdFinEquiv_apply_val p₁
  have h2 : idx₂.val = p₂.2.val + n * p₂.1.val := by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply idx₂]
    exact finProdFinEquiv_apply_val p₂
  have hp₁ : p₁.2.val < n := p₁.2.isLt
  have hp₂ : p₂.2.val < n := p₂.2.isLt
  change idx₁.val < idx₂.val ↔ p₁.1.val < p₂.1.val ∨ (p₁.1.val = p₂.1.val ∧ p₁.2.val < p₂.2.val)
  rw [h1, h2]
  constructor
  · intro hlt
    rcases lt_trichotomy p₁.1.val p₂.1.val with hfst_lt | hfst_eq | hfst_gt
    · exact Or.inl hfst_lt
    · refine Or.inr ⟨hfst_eq, ?_⟩
      rw [hfst_eq] at hlt
      omega
    · exfalso
      have hmul : n * (p₂.1.val + 1) ≤ n * p₁.1.val := Nat.mul_le_mul_left n hfst_gt
      nlinarith
  · rintro (hfst_lt | ⟨hfst_eq, hsnd_lt⟩)
    · have hmul : n * (p₁.1.val + 1) ≤ n * p₂.1.val := Nat.mul_le_mul_left n hfst_lt
      nlinarith
    · rw [hfst_eq]
      omega

/-- For $k \le n$, the window exponent matrix `constrBCheckM n k m ℓ` of Construction B satisfies
all four conditions of `IsSuperregularExpMatrix`. -/
theorem isSuperregularExpMatrix_constrBCheckM {n k m ℓ : ℕ} (hkn : k ≤ n) :
    IsSuperregularExpMatrix (constrBCheckM n k m ℓ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row col hne
    dsimp [constrBCheckM] at hne ⊢
    split_ifs at hne with hband
    · simp only [hband, and_self, ↓reduceIte, constrBM_apply, Nat.cast_withBot]
      exact WithBot.coe_lt_coe.mpr (Nat.two_pow_pos _)
    · exact (hne rfl).elim
  · intro row col hbot
    have hnot : ¬((finProdFinEquiv.symm col).1.val ≤ (finProdFinEquiv.symm row).1.val ∧
        (finProdFinEquiv.symm row).1.val - (finProdFinEquiv.symm col).1.val ≤ m) := fun hband ↦ by
      dsimp [constrBCheckM] at hbot; split_ifs at hbot; exact constrBM_ne_bot n k _ _ _ hbot
    rcases (by omega : (finProdFinEquiv.symm row).1.val < (finProdFinEquiv.symm col).1.val ∨
        m < (finProdFinEquiv.symm row).1.val - (finProdFinEquiv.symm col).1.val) with hlt | hgt
    · refine Or.inr fun col' hcol' ↦ ?_
      have hle_c : (finProdFinEquiv.symm col).1.val ≤ (finProdFinEquiv.symm col').1.val := by
        rcases (finProdFinEquiv_symm_lt_iff col col').mp hcol' with h | ⟨h, _⟩ <;> omega
      have hnot' : ¬((finProdFinEquiv.symm col').1.val ≤ (finProdFinEquiv.symm row).1.val ∧
          (finProdFinEquiv.symm row).1.val - (finProdFinEquiv.symm col').1.val ≤ m) := by omega
      dsimp [constrBCheckM]; split_ifs; rfl
    · refine Or.inl fun row' hrow' ↦ ?_
      have hle_r : (finProdFinEquiv.symm row).1.val ≤ (finProdFinEquiv.symm row').1.val := by
        rcases (finProdFinEquiv_symm_lt_iff row row').mp hrow' with h | ⟨h, _⟩ <;> omega
      have hnot' : ¬((finProdFinEquiv.symm col).1.val ≤ (finProdFinEquiv.symm row').1.val ∧
          (finProdFinEquiv.symm row').1.val - (finProdFinEquiv.symm col).1.val ≤ m) := by omega
      dsimp [constrBCheckM]; split_ifs; rfl
  · intro row col' col hcol a b ha hb
    dsimp [constrBCheckM] at ha hb
    split_ifs at ha with hband
    swap
    · exact (WithBot.bot_ne_coe ha).elim
    split_ifs at hb with hband'
    swap
    · exact (WithBot.bot_ne_coe hb).elim
    rw [constrBM_apply, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_inj] at ha hb
    subst ha hb
    have hcol' := (finProdFinEquiv_symm_lt_iff col' col).mp hcol
    set pr := finProdFinEquiv.symm row
    set pc := finProdFinEquiv.symm col
    set pc' := finProdFinEquiv.symm col'
    have hexp_lt : (pr.1.val - pc.1.val) * n + pr.2.val + (k - 1 - pc.2.val) + 1 ≤
        (pr.1.val - pc'.1.val) * n + pr.2.val + (k - 1 - pc'.2.val) := by
      have hj := pc.2.isLt; have hj' := pc'.2.isLt
      rcases hcol' with hlt_c | ⟨heq_c, hlt_j⟩
      · have hmul := Nat.mul_le_mul_right n
          (by omega : pr.1.val - pc.1.val + 1 ≤ pr.1.val - pc'.1.val)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      · rw [heq_c]; omega
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) hexp_lt
  · intro row row' col hrow a b ha hb
    dsimp [constrBCheckM] at ha hb
    split_ifs at ha with hband
    swap
    · exact (WithBot.bot_ne_coe ha).elim
    split_ifs at hb with hband'
    swap
    · exact (WithBot.bot_ne_coe hb).elim
    rw [constrBM_apply, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_inj] at ha hb
    subst ha hb
    have hrow' := (finProdFinEquiv_symm_lt_iff row row').mp hrow
    set pr := finProdFinEquiv.symm row
    set pr' := finProdFinEquiv.symm row'
    set pc := finProdFinEquiv.symm col
    have hexp_lt : (pr.1.val - pc.1.val) * n + pr.2.val + (k - 1 - pc.2.val) + 1 ≤
        (pr'.1.val - pc.1.val) * n + pr'.2.val + (k - 1 - pc.2.val) := by
      have hi := pr.2.isLt
      rcases hrow' with hlt_r | ⟨heq_r, hlt_i⟩
      · have hmul := Nat.mul_le_mul_right n
          (by omega : pr.1.val - pc.1.val + 1 ≤ pr'.1.val - pc.1.val)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      · rw [heq_r]; omega
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) hexp_lt

/-- Every entry of `constrBCheckM n k m ℓ` is at most $2^{(m + 1) n + k - 2}$. -/
theorem constrBCheckM_le_two_pow {n k m ℓ : ℕ} (hk : 0 < k)
    (row : Fin (ℓ * n)) (col : Fin (ℓ * k)) :
    constrBCheckM n k m ℓ row col ≤ ((2 ^ ((m + 1) * n + k - 2) : ℕ) : WithBot ℕ) := by
  dsimp [constrBCheckM]
  split_ifs with hband
  · rw [constrBM_apply, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_le_coe]
    refine Nat.pow_le_pow_right (by omega) ?_
    have hi : (finProdFinEquiv.symm row).2.val < n := (finProdFinEquiv.symm row).2.isLt
    have hmul : ((finProdFinEquiv.symm row).1.val - (finProdFinEquiv.symm col).1.val) * n ≤
        m * n := Nat.mul_le_mul_right n hband.2
    have hadd : m * n + n = (m + 1) * n := by ring
    omega
  · exact bot_le

/-- Every permutation sum of any $x \times x$ square submatrix of `constrBCheckM n k m ℓ` is at
most $2^{(m + 1) n + k - 2} \ell k$. -/
theorem permSum_submatrix_constrBCheckM_le {n k m ℓ x : ℕ} (hk : 0 < k)
    (rEmb : Fin x ↪o Fin (ℓ * n)) (cEmb : Fin x ↪o Fin (ℓ * k))
    (τ : Equiv.Perm (Fin x)) :
    permSum ((constrBCheckM n k m ℓ).submatrix rEmb cEmb) τ ≤
      ((2 ^ ((m + 1) * n + k - 2) * ℓ * k : ℕ) : WithBot ℕ) := by
  by_cases hbot : permSum ((constrBCheckM n k m ℓ).submatrix rEmb cEmb) τ = ⊥
  · rw [hbot]
    exact bot_le
  · rw [permSum_def] at hbot
    have hentry : ∀ i ∈ (Finset.univ : Finset (Fin x)),
        (constrBCheckM n k m ℓ).submatrix rEmb cEmb (τ i) i ≠ ⊥ :=
      (sum_withBot_ne_bot_iff Finset.univ _).mp hbot
    rw [permSum_def, sum_withBot_eq_coe_sum_unbotD Finset.univ _ hentry,
      Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_le_coe]
    have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin x)),
        ((constrBCheckM n k m ℓ).submatrix rEmb cEmb (τ i) i).unbotD 0 ≤
          2 ^ ((m + 1) * n + k - 2) := by
      intro i hi
      have hle := constrBCheckM_le_two_pow (m := m) hk (rEmb (τ i)) (cEmb i)
      change (constrBCheckM n k m ℓ).submatrix rEmb cEmb (τ i) i ≤ _ at hle
      rw [← coe_unbotD_of_ne_bot (hentry i hi), Nat.cast_withBot, Nat.cast_withBot] at hle
      exact WithBot.coe_le_coe.mp hle
    have hsum_le : ∑ i : Fin x, ((constrBCheckM n k m ℓ).submatrix rEmb cEmb (τ i) i).unbotD 0 ≤
        x * 2 ^ ((m + 1) * n + k - 2) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ (2 ^ ((m + 1) * n + k - 2)) hterm_le
    have hx_le : x ≤ ℓ * k := by
      simpa using Fintype.card_le_of_injective cEmb cEmb.injective
    calc ∑ i : Fin x, ((constrBCheckM n k m ℓ).submatrix rEmb cEmb (τ i) i).unbotD 0
        ≤ x * 2 ^ ((m + 1) * n + k - 2) := hsum_le
      _ ≤ (ℓ * k) * 2 ^ ((m + 1) * n + k - 2) := Nat.mul_le_mul_right _ hx_le
      _ = 2 ^ ((m + 1) * n + k - 2) * ℓ * k := by ring

/-- When $0 < k \le n$, $\ell \le \tau + 1$, and $d > 2^{(m + 1) n + k - 2} (\tau + 1) k$, the
window generator matrix $\check{G} = \alpha^{\check{M}}$ of Construction B is superregular. -/
theorem isSuperregular_expMatrix_constrBCheckM {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k m τ ℓ d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) (hk : 0 < k) (hkn : k ≤ n) (hℓ : ℓ ≤ τ + 1)
    (hd : 2 ^ ((m + 1) * n + k - 2) * (τ + 1) * k < d) :
    IsSuperregular (expMatrix α (constrBCheckM n k m ℓ)) := by
  refine isSuperregular_expMatrix hα (isSuperregularExpMatrix_constrBCheckM hkn)
    fun x rEmb cEmb π ↦ ?_
  refine lt_of_le_of_lt (permSum_submatrix_constrBCheckM_le hk rEmb cEmb π) ?_
  rw [Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
  have hmul : 2 ^ ((m + 1) * n + k - 2) * ℓ * k ≤ 2 ^ ((m + 1) * n + k - 2) * (τ + 1) * k :=
    Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ hℓ)
  exact lt_of_le_of_lt hmul hd

/-- Every primitive element $\alpha$ of a finite field extension $E / F$ of degree $d > 1$ is
non-zero. -/
theorem IsPrimitiveElement.ne_zero_of_one_lt {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) (hd : 1 < d) :
    α ≠ 0 := by
  have h := aeval_ne_zero_of_isPrimitiveElement hα
    (Polynomial.X_ne_zero : (Polynomial.X : Polynomial F) ≠ 0)
    (by rw [Polynomial.natDegree_X]; exact hd)
  simpa using h

/-- For any worst-case window `IsWorstCaseWindow n k m τ ℓ R` and non-zero $\alpha$, every diagonal
entry of the window decoding matrix `Gdec (constrBCode α n k m) R hw.sum_card_eq` is non-zero, and
hence `Gdec (constrBCode α n k m) R hw.sum_card_eq` is a non-trivial square matrix. -/
theorem isNontrivialSquareMatrix_Gdec_constrBCode {E : Type*} [Semiring E] [NoZeroDivisors E]
    {α : E} (hα : α ≠ 0) {n k m τ ℓ : ℕ}
    {R : Fin ℓ → Finset (Fin n)} (hw : IsWorstCaseWindow n k m τ ℓ R) :
    IsNontrivialSquareMatrix (Gdec (constrBCode α n k m) R hw.sum_card_eq) := by
  refine isNontrivialSquareMatrix_of_diag_ne_zero _ fun idx ↦ ?_
  have hband := windowCol_le_windowRow_and_sub_le_of_isWorstCaseWindow hw idx
  rw [Gdec_apply, ← Prod.mk.eta (p := windowRow R hw.sum_card_eq idx),
    ← Prod.mk.eta (p := windowCol idx), checkG_apply]
  split_ifs
  rw [constrBCode_G_apply]
  exact pow_ne_zero _ hα

/-- For any worst-case window `IsWorstCaseWindow n k m τ ℓ R`, when $0 < k < n$ and
$d > 2^{(m + 1) n + k - 2} (\tau + 1) k$, the window decoding matrix
`Gdec (constrBCode α n k m) R hw.sum_card_eq` has invertible determinant. -/
theorem isUnit_det_Gdec_constrBCode {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k m τ ℓ d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) (hk : 0 < k) (hkn : k < n)
    (hd : 2 ^ ((m + 1) * n + k - 2) * (τ + 1) * k < d)
    {R : Fin ℓ → Finset (Fin n)} (hw : IsWorstCaseWindow n k m τ ℓ R) :
    IsUnit (Gdec (constrBCode α n k m) R hw.sum_card_eq).det := by
  have hd1 : 1 < d := by
    have hpos : 1 ≤ 2 ^ ((m + 1) * n + k - 2) * (τ + 1) * k :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos τ)) hk
    omega
  have hnt := isNontrivialSquareMatrix_Gdec_constrBCode (hα.ne_zero_of_one_lt hd1) hw
  have hsup := isSuperregular_expMatrix_constrBCheckM hα hk (le_of_lt hkn) hw.length_bounds.2 hd
  rw [Gdec_constrBCode_eq_submatrix_expMatrix] at hnt ⊢
  exact hsup (ℓ * k) (windowRowEmb R hw.sum_card_eq)
    (OrderIso.refl (Fin (ℓ * k))).toOrderEmbedding hnt

/-- Explicit General-Memory $i$DOS Code Theorem: let $\alpha$ be a primitive element of a
degree-$d$ finite field extension $E / F$ (for example $E = \mathbb{F}_{2^d}$ over
$F = \mathbb{F}_2$). If $0 < k < n$ and $d > 2^{(m + 1) n + k - 2} (\tau + 1) k$, then the
$(n, k, m)$ convolutional code `constrBCode α n k m` defined by Construction B is an
$(n, k, m, \tau)$ $i$DOS code. -/
theorem isIDOSCode_constrBCode {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k m τ d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) (hk : 0 < k) (hkn : k < n)
    (hd : 2 ^ ((m + 1) * n + k - 2) * (τ + 1) * k < d) :
    IsIDOSCode (constrBCode α n k m) τ :=
  isIDOSCode_of_Gdec_isUnit_det (constrBCode α n k m) fun _ _ hw ↦
    isUnit_det_Gdec_constrBCode hα hk hkn hd hw

/-- For any degree-$d$ finite field extension $E / F$ with $\mathrm{finrank}_F(E) = d$,
$0 < k < n$, and $d > 2^{(m + 1) n + k - 2} (\tau + 1) k$, there exists a primitive element
$\alpha \in E$ such that `constrBCode α n k m` is an $(n, k, m, \tau)$ $i$DOS code. -/
theorem exists_isPrimitiveElement_and_isIDOSCode_constrBCode (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k m τ d : ℕ}
    (hfinrank : Module.finrank F E = d) (hk : 0 < k) (hkn : k < n)
    (hd : 2 ^ ((m + 1) * n + k - 2) * (τ + 1) * k < d) :
    ∃ α : E, IsPrimitiveElement F d α ∧ IsIDOSCode (constrBCode α n k m) τ := by
  rcases exists_isPrimitiveElement F E hfinrank with ⟨α, hα⟩
  exact ⟨α, hα, isIDOSCode_constrBCode hα hk hkn hd⟩

/-- Each Construction B generator exponent matrix `constrBM n k t` satisfies
`IsSuperregularExpMatrix`. -/
theorem isSuperregularExpMatrix_constrBM (n k t : ℕ) :
    IsSuperregularExpMatrix (constrBM n k t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j _
    rw [constrBM_apply, Nat.cast_withBot]
    exact WithBot.coe_lt_coe.mpr (Nat.two_pow_pos _)
  · intro i j hbot
    exact (constrBM_ne_bot n k t i j hbot).elim
  · intro i j' j hj a b ha hb
    rw [constrBM_apply, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_inj] at ha hb
    subst ha hb
    have hj_lt : j.val < k := j.isLt
    have hexp : t * n + i.val + (k - 1 - j.val) + 1 ≤ t * n + i.val + (k - 1 - j'.val) := by
      have : j'.val < j.val := hj
      omega
    calc 2 * 2 ^ (t * n + i.val + (k - 1 - j.val))
        = 2 ^ (t * n + i.val + (k - 1 - j.val) + 1) := by ring
      _ ≤ 2 ^ (t * n + i.val + (k - 1 - j'.val)) := Nat.pow_le_pow_right (by omega) hexp
  · intro i i' j hi a b ha hb
    rw [constrBM_apply, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_inj] at ha hb
    subst ha hb
    have hexp : t * n + i.val + (k - 1 - j.val) + 1 ≤ t * n + i'.val + (k - 1 - j.val) := by
      have : i.val < i'.val := hi
      omega
    calc 2 * 2 ^ (t * n + i.val + (k - 1 - j.val))
        = 2 ^ (t * n + i.val + (k - 1 - j.val) + 1) := by ring
      _ ≤ 2 ^ (t * n + i'.val + (k - 1 - j.val)) := Nat.pow_le_pow_right (by omega) hexp

private theorem constrBM_le_two_pow (n k t : ℕ) (i : Fin n) (j : Fin k) :
    constrBM n k t i j ≤ ((2 ^ (t * n + (n - 1) + (k - 1)) : ℕ) : WithBot ℕ) := by
  rw [constrBM_apply, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_le_coe]
  refine Nat.pow_le_pow_right (by omega) ?_
  have hi : i.val < n := i.isLt
  omega

/-- Each evaluated Construction B generator component `expMatrix α (constrBM n k t)` satisfies
`IsSuperregular` whenever `d > min n k * 2 ^ (t * n + (n - 1) + (k - 1))`. -/
theorem isSuperregular_expMatrix_constrBM {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k t d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α)
    (hd : min n k * 2 ^ (t * n + (n - 1) + (k - 1)) < d) :
    IsSuperregular (expMatrix α (constrBM n k t)) := by
  refine isSuperregular_expMatrix hα (isSuperregularExpMatrix_constrBM n k t)
    fun x rEmb cEmb π ↦ ?_
  have hentry : ∀ i ∈ (Finset.univ : Finset (Fin x)),
      (constrBM n k t).submatrix rEmb cEmb (π i) i ≠ ⊥ := fun i _ ↦
    constrBM_ne_bot n k t _ _
  rw [permSum_def, sum_withBot_eq_coe_sum_unbotD Finset.univ _ hentry,
    Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin x)),
      ((constrBM n k t).submatrix rEmb cEmb (π i) i).unbotD 0 ≤
        2 ^ (t * n + (n - 1) + (k - 1)) := by
    intro i hi
    have hle := constrBM_le_two_pow n k t (rEmb (π i)) (cEmb i)
    change (constrBM n k t).submatrix rEmb cEmb (π i) i ≤ _ at hle
    rw [← coe_unbotD_of_ne_bot (hentry i hi), Nat.cast_withBot, Nat.cast_withBot] at hle
    exact WithBot.coe_le_coe.mp hle
  have hsum_le : ∑ i : Fin x, ((constrBM n k t).submatrix rEmb cEmb (π i) i).unbotD 0 ≤
      x * 2 ^ (t * n + (n - 1) + (k - 1)) := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ hterm_le
  have hxn : x ≤ n := by simpa using Fintype.card_le_of_injective rEmb rEmb.injective
  have hxk : x ≤ k := by simpa using Fintype.card_le_of_injective cEmb cEmb.injective
  have hx_min : x ≤ min n k := le_min hxn hxk
  exact lt_of_le_of_lt
    (le_trans hsum_le (Nat.mul_le_mul_right _ hx_min)) hd

/-- Each evaluated Construction B generator component `expMatrix α (constrBM n k t)` is
superregular in the canonical sense `Matrix.IsSuperregular` of
`PaperLib.InformationTheory.Coding.Superregular`. -/
theorem matrixIsSuperregular_expMatrix_constrBM {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k t d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α)
    (hd : min n k * 2 ^ (t * n + (n - 1) + (k - 1)) < d) :
    (expMatrix α (constrBM n k t)).IsSuperregular := by
  refine matrixIsSuperregular_of_isSuperregular_of_ne_zero
    (isSuperregular_expMatrix_constrBM hα hd) fun i j ↦ ?_
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hd1 : 1 < d := by
    have hpos : 1 ≤ min n k * 2 ^ (t * n + (n - 1) + (k - 1)) :=
      Nat.mul_pos (lt_min hn0 hk0) (Nat.two_pow_pos _)
    omega
  rw [expMatrix_apply, constrBM_apply, expEntry_coe]
  exact pow_ne_zero _ (hα.ne_zero_of_one_lt hd1)

/-- Under the hypotheses of `isIDOSCode_constrBCode`, every generator matrix
`(constrBCode α n k m).G t` satisfies `Matrix.IsSuperregular` from
`PaperLib.InformationTheory.Coding.Superregular`. -/
theorem matrixIsSuperregular_constrBCode_G {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k m τ d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) (hk : 0 < k) (hkn : k < n)
    (hd : 2 ^ ((m + 1) * n + k - 2) * (τ + 1) * k < d) (t : Fin (m + 1)) :
    ((constrBCode α n k m).G t).IsSuperregular := by
  have hmin : min n k = k := min_eq_right (le_of_lt hkn)
  have hexp : t.val * n + (n - 1) + (k - 1) ≤ (m + 1) * n + k - 2 := by
    have htm : t.val ≤ m := Nat.lt_succ_iff.mp t.isLt
    have hmul : t.val * n ≤ m * n := Nat.mul_le_mul_right n htm
    have hmn : m * n + n = (m + 1) * n := by ring
    omega
  have hpow : 2 ^ (t.val * n + (n - 1) + (k - 1)) ≤ 2 ^ ((m + 1) * n + k - 2) :=
    Nat.pow_le_pow_right (by omega) hexp
  have hd_comp : min n k * 2 ^ (t.val * n + (n - 1) + (k - 1)) < d := by
    rw [hmin]
    calc k * 2 ^ (t.val * n + (n - 1) + (k - 1))
        ≤ k * 2 ^ ((m + 1) * n + k - 2) := Nat.mul_le_mul_left k hpow
      _ = 2 ^ ((m + 1) * n + k - 2) * 1 * k := by ring
      _ ≤ 2 ^ ((m + 1) * n + k - 2) * (τ + 1) * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ (Nat.succ_pos τ))
      _ < d := hd
  exact matrixIsSuperregular_expMatrix_constrBM hα hd_comp

/-- Over `GaloisField 2 d` with `0 < k < n` and `d > 2 ^ ((m + 1) * n + k - 2) * (τ + 1) * k`,
there exists a primitive element `α` such that `constrBCode α n k m` is an `(n, k, m, τ)`
`i`DOS code. -/
theorem exists_isIDOSCode_constrBCode_galoisField {n k m τ d : ℕ}
    (hk : 0 < k) (hkn : k < n)
    (hd : 2 ^ ((m + 1) * n + k - 2) * (τ + 1) * k < d) :
    ∃ α : GaloisField 2 d,
      let _ : Fintype (GaloisField 2 d) := Fintype.ofFinite (GaloisField 2 d)
      IsPrimitiveElement (ZMod 2) d α ∧ IsIDOSCode (constrBCode α n k m) τ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 d) := Fintype.ofFinite (GaloisField 2 d)
  have hd_pos : 0 < d := by
    have hpos : 1 ≤ 2 ^ ((m + 1) * n + k - 2) * (τ + 1) * k :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos τ)) hk
    omega
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 d) = d :=
    GaloisField.finrank 2 (Nat.ne_of_gt hd_pos)
  rcases exists_isPrimitiveElement (ZMod 2) (GaloisField 2 d) hfin with ⟨α, hα⟩
  exact ⟨α, hα, isIDOSCode_constrBCode hα hk hkn hd⟩

/-- Concrete `GaloisField 2 3` ground witness for `isIDOSCode_constrBCode` on
`(n = 2, k = 1, m = 0, τ = 0)` (`2 ^ ((0 + 1) * 2 + 1 - 2) * (0 + 1) * 1 = 2 < 3`). -/
theorem exists_isIDOSCode_constrBCode_two_one_galoisField_3 :
    ∃ α : GaloisField 2 3,
      let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
      IsPrimitiveElement (ZMod 2) 3 α ∧ IsIDOSCode (constrBCode α 2 1 0) 0 :=
  exists_isIDOSCode_constrBCode_galoisField (by decide) (by decide) (by decide)

/-- Concrete `GaloisField 2 17` ground witness for `isIDOSCode_constrBCode` with non-zero memory
and delay `(n = 2, k = 1, m = 1, τ = 1)` (`2 ^ ((1 + 1) * 2 + 1 - 2) * (1 + 1) * 1 = 16 < 17`). -/
theorem exists_isIDOSCode_constrBCode_unitMem_galoisField_17 :
    ∃ α : GaloisField 2 17,
      let _ : Fintype (GaloisField 2 17) := Fintype.ofFinite (GaloisField 2 17)
      IsPrimitiveElement (ZMod 2) 17 α ∧ IsIDOSCode (constrBCode α 2 1 1) 1 :=
  exists_isIDOSCode_constrBCode_galoisField (by decide) (by decide) (by decide)

/-- Concrete `GaloisField 2 9` ground witness for `isSuperregular_of_expWitness` on the
`2 × 2` lower-triangular matrix `![![α ^ 2, 0], ![α ^ 4, α ^ 2]]`. -/
theorem exists_isSuperregular_of_expWitness_two_by_two :
    ∃ α : GaloisField 2 9,
      let _ : Fintype (GaloisField 2 9) := Fintype.ofFinite (GaloisField 2 9)
      IsPrimitiveElement (ZMod 2) 9 α ∧
        IsSuperregular (Matrix.of ![![α ^ 2, 0], ![α ^ 4, α ^ 2]]) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 9) := Fintype.ofFinite (GaloisField 2 9)
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 9) = 9 :=
    GaloisField.finrank 2 (by decide : (9 : ℕ) ≠ 0)
  rcases exists_isPrimitiveElement (ZMod 2) (GaloisField 2 9) hfin with ⟨α, hα⟩
  let B : Matrix (Fin 2) (Fin 2) (GaloisField 2 9) := Matrix.of ![![α ^ 2, 0], ![α ^ 4, α ^ 2]]
  let β : Fin 2 → Fin 2 → ℕ := ![![2, 1], ![4, 2]]
  refine ⟨α, hα, isSuperregular_of_expWitness hα B β ?_ ?_ ?_ ?_ ?_⟩
  · intro i j hne
    fin_cases i <;> fin_cases j <;> simp [B, β] at hne ⊢
  · intro i j h0
    fin_cases i <;> fin_cases j
    · exact absurd (by simpa [B] using h0 : α ^ 2 = 0) (pow_ne_zero 2 hα.ne_zero)
    · exact Or.inr fun j' hj' ↦ by fin_cases j' <;> exact absurd hj' (by decide)
    · exact absurd (by simpa [B] using h0 : α ^ 4 = 0) (pow_ne_zero 4 hα.ne_zero)
    · exact absurd (by simpa [B] using h0 : α ^ 2 = 0) (pow_ne_zero 2 hα.ne_zero)
  · intro i j' j hj _ _
    fin_cases i <;> fin_cases j' <;> fin_cases j <;> (dsimp [β]; revert hj; decide)
  · intro i i' j hi _ _
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> (dsimp [β]; revert hi; decide)
  · intro x rEmb cEmb τ _
    have hle4 : ∀ j ∈ (Finset.univ : Finset (Fin x)), β (rEmb (τ j)) (cEmb j) ≤ 4 := fun j _ ↦ by
      generalize rEmb (τ j) = a; generalize cEmb j = b
      dsimp [β]; fin_cases a <;> fin_cases b <;> decide
    have hsum_le : ∑ j : Fin x, β (rEmb (τ j)) (cEmb j) ≤ x * 4 := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ 4 hle4
    have hx_le : x ≤ 2 := by simpa using Fintype.card_le_of_injective rEmb rEmb.injective
    omega

/-- End-to-end prefix stream recovery for Construction B: under the hypotheses of
`isIDOSCode_constrBCode`, for any $(n, k, m, \tau)$-acceptable erasure pattern $R$ and any
zero-debt time index $i \in \mathbb{N}$, all message symbols $s(t)$ for $1 \le t \le \theta_i$ are
uniquely determined by the non-erased encoded symbols received up to $\theta_i$. -/
theorem constrBCode_eq_on_le_zeroDebtTime {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k m τ d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) (hk : 0 < k) (hkn : k < n)
    (hd : 2 ^ ((m + 1) * n + k - 2) * (τ + 1) * k < d)
    {R : ErasurePattern n} (hacc : IsAcceptablePattern n k m τ R)
    (i : ℕ) (s₁ s₂ : ℕ → Fin k → E)
    (hrec : ∀ t : ℕ, 1 ≤ t → t ≤ zeroDebtTime k R i →
      ∀ j ∈ R t, (constrBCode α n k m).encode s₁ t j = (constrBCode α n k m).encode s₂ t j) :
    ∀ t : ℕ, 1 ≤ t → t ≤ zeroDebtTime k R i → s₁ t = s₂ t :=
  (isIDOSCode_constrBCode hα hk hkn hd).eq_on_le_zeroDebtTime hacc i s₁ s₂ hrec

/-! ## Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Periodic $(n = 4, k = 2, m = 2, \tau = 2)$-acceptable (and $(4, 2, 1, 2)$-acceptable) symbol
erasure pattern witnessing active multi-slot information debt ($I(1) = 1 > 0$, $I(2) = 2 > 0$,
$I(3) = 0$) on the $(n = 4, k = 2, m = 2)$ benchmark parameters. -/
def example2BenchmarkPattern : ErasurePattern 4
  | 0 => Finset.univ
  | t + 1 =>
    if (t + 1) % 3 = 1 then {0}
    else if (t + 1) % 3 = 2 then {0}
    else Finset.univ

theorem infoDebt_example2BenchmarkPattern_mod (t : ℕ) :
    infoDebt 2 example2BenchmarkPattern t =
      if t % 3 = 0 then 0 else if t % 3 = 1 then 1 else 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [infoDebt_succ, ih]; dsimp [example2BenchmarkPattern]
    rcases (by omega : (t + 1) % 3 = 0 ∨ (t + 1) % 3 = 1 ∨ (t + 1) % 3 = 2) with h0 | h1 | h2
    · simp [h0, show t % 3 = 2 by omega]
    · simp [h1, show t % 3 = 0 by omega]
    · simp [h2, show t % 3 = 1 by omega]

/-- Joint non-vacuity witness for Construction B on $(n = 4, k = 2, m = 2, \tau = 2)$ and
$(n = 4, k = 2, m = 1, \tau = 2)$: `example2BenchmarkPattern` is an acceptable erasure pattern
with positive information debt across intermediate slots before returning to zero at
$t = 3 = \tau + 1$, and $[1 : 3]$ is a minimal zero-debt window of length $\ell = 3$. -/
theorem isAcceptablePattern_and_isZeroDebtWindow_example2BenchmarkPattern :
    IsAcceptablePattern 4 2 2 2 example2BenchmarkPattern ∧
      IsAcceptablePattern 4 2 1 2 example2BenchmarkPattern ∧
      IsZeroDebtWindow 2 example2BenchmarkPattern 0 3 ∧
      infoDebt 2 example2BenchmarkPattern 1 = 1 ∧
      infoDebt 2 example2BenchmarkPattern 2 = 2 := by
  simp only [isAcceptablePattern_def, isZeroDebtWindow_def]
  have hrec : ∀ t : ℕ, infoDebt 2 example2BenchmarkPattern t = 0 →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ 2 + 1 ∧ infoDebt 2 example2BenchmarkPattern (t + ℓ) = 0 := by
    intro t ht0
    rw [infoDebt_example2BenchmarkPattern_mod] at ht0
    have hmod : t % 3 = 0 := by
      by_contra hne
      split_ifs at ht0
    refine ⟨3, by decide, by decide, ?_⟩
    rw [infoDebt_example2BenchmarkPattern_mod]
    simp [show (t + 3) % 3 = 0 by omega]
  have hle2 : ∀ t : ℕ, infoDebt 2 example2BenchmarkPattern t ≤ 2 := fun t ↦ by
    rw [infoDebt_example2BenchmarkPattern_mod]
    split_ifs <;> omega
  refine ⟨⟨fun t _ ↦ le_trans (hle2 t) (by decide), hrec⟩,
    ⟨fun t _ ↦ le_trans (hle2 t) (by decide), hrec⟩, ?_,
    by rw [infoDebt_example2BenchmarkPattern_mod]; decide,
    by rw [infoDebt_example2BenchmarkPattern_mod]; decide⟩
  refine ⟨by decide, infoDebt_zero 2 example2BenchmarkPattern, fun ℓ' h1 h2 ↦ ?_,
    by rw [infoDebt_example2BenchmarkPattern_mod]; decide⟩
  rw [infoDebt_example2BenchmarkPattern_mod]
  rcases (by omega : ℓ' = 1 ∨ ℓ' = 2) with rfl | rfl <;> decide

/-- Periodic $(n = 4, k = 2, m = 2, \tau = 3)$-acceptable symbol erasure pattern of window length
$\ell = 4$ matching Figure 10 (`\label{fig:general_constr_example}`, lines 854–860), whose
information debt reaches full $m = 2$ memory capacity $I(2) = m k = 4 > k$ (two consecutive
completely erased slots followed by two full slots) before returning to zero at $t = 4 = \tau + 1$.
-/
def fig10BenchmarkPattern : ErasurePattern 4
  | 0 => Finset.univ
  | t + 1 =>
    if (t + 1) % 4 = 1 then ∅
    else if (t + 1) % 4 = 2 then ∅
    else Finset.univ

theorem infoDebt_fig10BenchmarkPattern_mod (t : ℕ) :
    infoDebt 2 fig10BenchmarkPattern t =
      if t % 4 = 0 then 0 else if t % 4 = 1 then 2 else if t % 4 = 2 then 4 else 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [infoDebt_succ, ih]; dsimp [fig10BenchmarkPattern]
    rcases (by omega :
        (t + 1) % 4 = 0 ∨ (t + 1) % 4 = 1 ∨ (t + 1) % 4 = 2 ∨ (t + 1) % 4 = 3) with
      h0 | h1 | h2 | h3
    · simp [h0, show t % 4 = 3 by omega]
    · simp [h1, show t % 4 = 0 by omega]
    · simp [h2, show t % 4 = 1 by omega]
    · simp [h3, show t % 4 = 2 by omega]

/-- Joint non-vacuity witness for Figure 10 (`\label{fig:general_constr_example}`, lines 854–860)
with $(n = 4, k = 2, m = 2, \tau = 3)$ and window length $\ell = 4$: `fig10BenchmarkPattern` is
$(4, 2, 2, 3)$-acceptable, attains full memory-2 debt $I(2) = m k = 4 > 1 \cdot k$, and has
$[1 : 4]$ as a minimal zero-debt window of length $\ell = 4$. -/
theorem isAcceptablePattern_and_isZeroDebtWindow_fig10BenchmarkPattern :
    IsAcceptablePattern 4 2 2 3 fig10BenchmarkPattern ∧
      IsZeroDebtWindow 2 fig10BenchmarkPattern 0 4 ∧
      infoDebt 2 fig10BenchmarkPattern 1 = 2 ∧
      infoDebt 2 fig10BenchmarkPattern 2 = 4 ∧
      infoDebt 2 fig10BenchmarkPattern 3 = 2 := by
  simp only [isAcceptablePattern_def, isZeroDebtWindow_def]
  refine ⟨⟨fun t _ ↦ by rw [infoDebt_fig10BenchmarkPattern_mod]; split_ifs <;> omega,
    fun t ht0 ↦ ?_⟩, ?_,
    by rw [infoDebt_fig10BenchmarkPattern_mod]; decide,
    by rw [infoDebt_fig10BenchmarkPattern_mod]; decide,
    by rw [infoDebt_fig10BenchmarkPattern_mod]; decide⟩
  · rw [infoDebt_fig10BenchmarkPattern_mod] at ht0
    have hmod : t % 4 = 0 := by
      by_contra hne
      split_ifs at ht0
    refine ⟨4, by decide, by decide, ?_⟩
    rw [infoDebt_fig10BenchmarkPattern_mod]
    simp [show (t + 4) % 4 = 0 by omega]
  · refine ⟨by decide, infoDebt_zero 2 fig10BenchmarkPattern, fun ℓ' h1 h2 ↦ ?_,
      by rw [infoDebt_fig10BenchmarkPattern_mod]; decide⟩
    rw [infoDebt_fig10BenchmarkPattern_mod]
    rcases (by omega : ℓ' = 1 ∨ ℓ' = 2 ∨ ℓ' = 3) with rfl | rfl | rfl <;> decide

end Papers.arxiv_2305_06303
