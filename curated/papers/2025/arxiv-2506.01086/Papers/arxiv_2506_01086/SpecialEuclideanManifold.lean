module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Baran, Ronny Bergmann, "A geometric perspective of state estimation using Kalman filters",
arXiv:2506.01086 (v1), https://arxiv.org/abs/2506.01086v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.SpecialEuclidean
public import PaperLib.RepresentationTheory.Lie.Lorentz.PrincipalLog
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2506_01086.ManifoldExamples
import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Algebra.Algebra.Rat
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Special Euclidean Manifold and Cartan–Schouten Geometry (`arXiv:2506.01086v1`)

Formalization of Appendix A (Tables I & II, row 5: $\mathrm{SE}(n)$ and $\mathfrak{se}(n)$) and
Section II.A Cartan–Schouten / $\mathrm{SE}(n)$ geometric results of Mateusz Baran and Ronny
Bergmann, *A geometric perspective of state estimation using Kalman filters* (`arXiv:2506.01086v1`,
`content.tex`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Table I row 5: `SpecialEuclideanGroup`, `seEquivSemidirectProduct`, `seMul_eq`, `IsSELieMatrix`,
  `isSELieMatrix_iff_exists`, `seLieSubmodule`, `finrank_seLieSubmodule`, `seInner`,
  `seInner_symm`, `seInner_nonneg`, `seInner_pos_of_ne_zero`.
- Table II row 5: `seLieMatrix_pow_succ`, `exp_mem_specialEuclideanGroup_of_isSELieMatrix`,
  `seExp`, `seExp_val_of_isSELieMatrix`, `seExp_zero`, `hasDerivAt_seExp_coe_one_zero`, `seLog`,
  `seLog_self`, `seLog_seExp`, `isSELieMatrix_seLog_of_norm_sub_one_lt`,
  `seExp_seLog_of_norm_sub_one_lt`, `isSELieMatrix_lieGroupZeroPT`.
- Section II.A (`content.tex:112–114, 125–126, 798–800`): `lieGroupFlatPT`,
  `lieGroupZeroPT_self`, `se2_lieGroupZeroPT_ne_self_witness`, `seAd`,
  `no_adInvariant_inner_on_seLie`, `not_iso_compact_mul_addCommGroup_se2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_01086

open scoped Matrix

section SpecialEuclideanBasics

/-- Special Euclidean group $\mathrm{SE}(n) = \mathbb{R}^n \rtimes \mathrm{SO}(n)$ realized as
homogeneous $(n + 1) \times (n + 1)$ matrices (Table I, row 5). -/
abbrev SpecialEuclideanGroup (n : ℕ) :=
  Matrix.specialEuclideanGroup (Fin n) ℝ

/-- Canonical group isomorphism $\mathbb{R}^n \rtimes \mathrm{SO}(n) \simeq \mathrm{SE}(n)$
connecting the semidirect product presentation to homogeneous matrices (Table I, row 5). -/
def seEquivSemidirectProduct (n : ℕ) :
    Multiplicative (Fin n → ℝ) ⋊[Matrix.specialOrthogonalMulAut (Fin n) ℝ]
      Matrix.specialOrthogonalGroup (Fin n) ℝ ≃* SpecialEuclideanGroup n :=
  Matrix.specialEuclideanEquivSemidirectProduct (Fin n) ℝ

/-- Definitional expansion of `seEquivSemidirectProduct`. -/
theorem seEquivSemidirectProduct_def (n : ℕ) :
    seEquivSemidirectProduct n = Matrix.specialEuclideanEquivSemidirectProduct (Fin n) ℝ := by
  rw [seEquivSemidirectProduct]

/-- Evaluation of `seEquivSemidirectProduct` in homogeneous matrix form. -/
@[simp]
theorem seEquivSemidirectProduct_apply (n : ℕ)
    (p : Multiplicative (Fin n → ℝ) ⋊[Matrix.specialOrthogonalMulAut (Fin n) ℝ]
      Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ((seEquivSemidirectProduct n p : SpecialEuclideanGroup n) :
        Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) =
      Matrix.seMatrix (p.right : Matrix (Fin n) (Fin n) ℝ) (Multiplicative.toAdd p.left) := by
  rw [seEquivSemidirectProduct_def, Matrix.specialEuclideanEquivSemidirectProduct_apply]

/-- Group multiplication law $(t, R) \circ (u, S) = (t + R u, R S)$ in $\mathrm{SE}(n)$
(Table I, row 5). -/
theorem seMul_eq {n : ℕ} (R S : Matrix (Fin n) (Fin n) ℝ) (t u : Fin n → ℝ) :
    Matrix.seMatrix R t * Matrix.seMatrix S u = Matrix.seMatrix (R * S) (t + R *ᵥ u) := by
  rw [Matrix.seMatrix_mul, add_comm]

/-- Lie algebra predicate $X \in \mathfrak{se}(n)$: the top-left block is skew-symmetric and the
bottom blocks vanish (Table I, row 5). -/
def IsSELieMatrix {n : ℕ} (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) : Prop :=
  IsSkewSymmMatrix X.toBlocks₁₁ ∧ X.toBlocks₂₁ = 0 ∧ X.toBlocks₂₂ = 0

/-- Definitional expansion of `IsSELieMatrix`. -/
theorem isSELieMatrix_def {n : ℕ} (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    IsSELieMatrix X ↔
      IsSkewSymmMatrix X.toBlocks₁₁ ∧ X.toBlocks₂₁ = 0 ∧ X.toBlocks₂₂ = 0 := by
  rw [IsSELieMatrix]

/-- The zero homogeneous matrix belongs to $\mathfrak{se}(n)$. -/
@[simp]
theorem isSELieMatrix_zero {n : ℕ} :
    IsSELieMatrix (0 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :=
  ⟨isSkewSymmMatrix_zero, rfl, rfl⟩

/-- `Matrix.seLieMatrix A v` lies in $\mathfrak{se}(n)$ iff `A` is skew-symmetric. -/
@[simp]
theorem isSELieMatrix_seLieMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    IsSELieMatrix (Matrix.seLieMatrix A v) ↔ IsSkewSymmMatrix A := by
  simp [isSELieMatrix_def]

/-- Characterization of $\mathfrak{se}(n)$ as twist matrices `Matrix.seLieMatrix A v` with
$A \in \mathfrak{so}(n)$ (Table I, row 5). -/
theorem isSELieMatrix_iff_exists {n : ℕ} (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    IsSELieMatrix X ↔ ∃ A v, IsSkewSymmMatrix A ∧ X = Matrix.seLieMatrix A v := by
  constructor
  · rintro ⟨hA, h21, h22⟩
    refine ⟨X.toBlocks₁₁, Matrix.seTranslation X, hA, ?_⟩
    ext (i | u) (j | w)
    · simp [Matrix.toBlocks₁₁]
    · simp
    · simpa [Matrix.toBlocks₂₁] using congrFun (congrFun h21 u) j
    · simpa [Matrix.toBlocks₂₂] using congrFun (congrFun h22 u) w
  · rintro ⟨A, v, hA, rfl⟩
    exact (isSELieMatrix_seLieMatrix_iff A v).mpr hA

/-- Lie algebra $\mathfrak{se}(n)$ as a real submodule of
$\mathbb{R}^{(n+1) \times (n+1)}$ (Table I, row 5). -/
def seLieSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) where
  carrier := {X | IsSELieMatrix X}
  add_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq, isSELieMatrix_def] at hX hY ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [isSkewSymmMatrix_def]
      have hX1 := (isSkewSymmMatrix_def _).mp hX.1
      have hY1 := (isSkewSymmMatrix_def _).mp hY.1
      change (X.toBlocks₁₁ + Y.toBlocks₁₁)ᵀ = -(X.toBlocks₁₁ + Y.toBlocks₁₁)
      rw [Matrix.transpose_add, hX1, hY1, neg_add]
    · change X.toBlocks₂₁ + Y.toBlocks₂₁ = 0; rw [hX.2.1, hY.2.1, add_zero]
    · change X.toBlocks₂₂ + Y.toBlocks₂₂ = 0; rw [hX.2.2, hY.2.2, add_zero]
  zero_mem' := isSELieMatrix_zero
  smul_mem' c {X} hX := by
    rw [Set.mem_ofPred_eq, isSELieMatrix_def] at hX ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [isSkewSymmMatrix_def]
      have hX1 := (isSkewSymmMatrix_def _).mp hX.1
      change (c • X.toBlocks₁₁)ᵀ = -(c • X.toBlocks₁₁)
      rw [Matrix.transpose_smul, hX1, smul_neg]
    · change c • X.toBlocks₂₁ = 0; rw [hX.2.1, smul_zero]
    · change c • X.toBlocks₂₂ = 0; rw [hX.2.2, smul_zero]

/-- Membership in `seLieSubmodule n` is equivalent to `IsSELieMatrix`. -/
@[simp]
theorem mem_seLieSubmodule_iff {n : ℕ} (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    X ∈ seLieSubmodule n ↔ IsSELieMatrix X :=
  Iff.rfl

private def seLieEquiv (n : ℕ) :
    seLieSubmodule n ≃ₗ[ℝ] (skewSymmSubmodule n × (Fin n → ℝ)) where
  toFun X := (⟨X.1.toBlocks₁₁, (mem_skewSymmSubmodule_iff _).mpr X.2.1⟩, Matrix.seTranslation X.1)
  map_add' X Y :=
    Prod.ext (Subtype.ext <| by ext i j; simp [Matrix.toBlocks₁₁])
      (by ext i; simp [Matrix.seTranslation_apply])
  map_smul' c X :=
    Prod.ext (Subtype.ext <| by ext i j; simp [Matrix.toBlocks₁₁])
      (by ext i; simp [Matrix.seTranslation_apply])
  invFun p := ⟨Matrix.seLieMatrix p.1.1 p.2,
    (isSELieMatrix_seLieMatrix_iff p.1.1 p.2).mpr ((mem_skewSymmSubmodule_iff _).mp p.1.2)⟩
  left_inv X := Subtype.ext <| by
    ext (i | u) (j | w)
    · simp [Matrix.toBlocks₁₁]
    · simp
    · simpa [Matrix.toBlocks₂₁] using (congrFun (congrFun X.2.2.1 u) j).symm
    · simpa [Matrix.toBlocks₂₂] using (congrFun (congrFun X.2.2.2 u) w).symm
  right_inv p := by ext <;> simp

/-- Real dimension $\dim_{\mathbb{R}} \mathfrak{se}(n) = \frac{n(n+1)}{2}$ (Table I, row 5). -/
theorem finrank_seLieSubmodule (n : ℕ) :
    Module.finrank ℝ (seLieSubmodule n) = n * (n + 1) / 2 := by
  rw [(seLieEquiv n).finrank_eq, Module.finrank_prod, finrank_skewSymmSubmodule,
    Module.finrank_pi, Fintype.card_fin]
  rcases n with _ | k
  · simp
  · have hmul : (k + 1) * (k + 1 + 1) = (k + 1) * (k + 1 - 1) + (k + 1) * 2 := by
      simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.add_mul_div_right _ _ (by decide)]

/-- Canonical inner product
$\langle (v, A), (w, B) \rangle = v^{\mathrm{T}} w + \mathrm{tr}(A^{\mathrm{T}} B)$
on $\mathfrak{se}(n)$ (Table I, row 5). -/
def seInner {n : ℕ} (X Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) : ℝ :=
  Matrix.seTranslation X ⬝ᵥ Matrix.seTranslation Y + Matrix.trace (X.toBlocks₁₁ᵀ * Y.toBlocks₁₁)

/-- Definitional expansion of `seInner`. -/
theorem seInner_def {n : ℕ} (X Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    seInner X Y =
      Matrix.seTranslation X ⬝ᵥ Matrix.seTranslation Y +
        Matrix.trace (X.toBlocks₁₁ᵀ * Y.toBlocks₁₁) := by
  rw [seInner]

/-- Symmetry of `seInner`. -/
theorem seInner_symm {n : ℕ} (X Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    seInner X Y = seInner Y X := by
  rw [seInner_def, seInner_def, dotProduct_comm]
  congr 1
  rw [← Matrix.trace_transpose (X.toBlocks₁₁ᵀ * Y.toBlocks₁₁), Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Non-negativity of `seInner X X`. -/
theorem seInner_nonneg {n : ℕ} (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    0 ≤ seInner X X := by
  rw [seInner_def, dotProduct, Matrix.trace]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) ?_
  refine Finset.sum_nonneg fun _ _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Positive definiteness of `seInner` on $\mathfrak{se}(n)$ (Table I, row 5). -/
theorem seInner_pos_of_ne_zero {n : ℕ} {X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ}
    (hX : IsSELieMatrix X) (hX0 : X ≠ 0) :
    0 < seInner X X := by
  refine lt_of_le_of_ne (seInner_nonneg X) fun hzero ↦ hX0 ?_
  have htr_nn : 0 ≤ Matrix.seTranslation X ⬝ᵥ Matrix.seTranslation X :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hm_nn : 0 ≤ Matrix.trace (X.toBlocks₁₁ᵀ * X.toBlocks₁₁) :=
    Finset.sum_nonneg fun i _ ↦ by
      rw [Matrix.diag_apply, Matrix.mul_apply]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [seInner_def] at hzero
  have hv0 : Matrix.seTranslation X ⬝ᵥ Matrix.seTranslation X = 0 := by linarith
  have hm0 : Matrix.trace (X.toBlocks₁₁ᵀ * X.toBlocks₁₁) = 0 := by linarith
  have hv_all : ∀ i : Fin n, Matrix.seTranslation X i = 0 := fun i ↦ mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hv0 i (Finset.mem_univ i))
  have hm_all : ∀ i j : Fin n, X.toBlocks₁₁ j i = 0 := fun i j ↦ by
    have hd := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).mp hm0 i (Finset.mem_univ i)
    rw [Matrix.diag_apply, Matrix.mul_apply] at hd
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hd j (Finset.mem_univ j))
  obtain ⟨A, v, _, rfl⟩ := (isSELieMatrix_iff_exists X).mp hX
  ext (i | u) (j | w)
  · exact hm_all j i
  · simpa using hv_all i
  · simp
  · simp

end SpecialEuclideanBasics

section MatrixExpHelpers

private lemma matrix_exp_eq_of_pow_eq {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (M : Matrix p p ℝ) (N : Matrix q q ℝ) (i j : p) (u v : q)
    (hp : ∀ k : ℕ, (M ^ k) i j = (N ^ k) u v) :
    NormedSpace.exp M i j = NormedSpace.exp N u v :=
  Matrix.exp_apply_eq_of_forall_pow_apply_eq M N i j u v hp

private lemma matrix_exp_entry_zero_of_pow_zero {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℝ) (i j : p) (hp : ∀ k : ℕ, (M ^ k) i j = 0) :
    NormedSpace.exp M i j = 0 := by
  have hs := Matrix.exp_series_hasSum_exp_apply M i j
  simp_rw [hp, smul_zero] at hs
  exact hs.unique hasSum_zero

private lemma matrix_commute_exp_left {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (h : Commute A B) :
    Commute (NormedSpace.exp A) B :=
  h.exp_left

private lemma matrix_exp_of_sq_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (hM : M ^ 2 = 0) :
    NormedSpace.exp M = 1 + M := by
  have hpow : ∀ k : ℕ, 2 ≤ k → ((k.factorial : ℝ)⁻¹) • M ^ k = 0 := by
    intro k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [add_comm r 2, pow_add, hM, zero_mul, smul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦
    hpow k (by simp only [Finset.mem_range, not_lt] at hk; exact hk)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]

end MatrixExpHelpers

section MatrixOpNormHelpers

open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal

private lemma matrix_principalRealLog_entry_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : ‖A - 1‖ < 1) (r c : m) :
    PaperLib.LieAlgebra.principalRealMatrixLog A r c =
      -∑' j : ℕ, (((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1)) r c := by
  have h1A : ‖1 - A‖ < 1 := by rwa [norm_sub_rev]
  have hsum : Summable fun j : ℕ ↦ ((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1) :=
    NormedSpace.summable_inv_add_one_smul_one_sub_pow h1A
  rw [PaperLib.LieAlgebra.principalRealMatrixLog_eq_log_of_norm_sub_one_lt hA,
    NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow]
  let e : Matrix m m ℝ →L[ℝ] ℝ :=
    { toLinearMap := Matrix.entryLinearMap ℝ ℝ r c
      cont := continuous_id.matrix_elem r c }
  change -(e (∑' j : ℕ, ((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1))) = _
  rw [e.map_tsum hsum]
  rfl

private lemma matrix_exp_principalRealLog_of_norm_sub_one_lt {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : ‖A - 1‖ < 1) :
    NormedSpace.exp (PaperLib.LieAlgebra.principalRealMatrixLog A) = A := by
  rw [PaperLib.LieAlgebra.principalRealMatrixLog_eq_log_of_norm_sub_one_lt hA]
  exact NormedSpace.exp_log_of_mem_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hA)

end MatrixOpNormHelpers

section SpecialEuclideanExpLog

/-- Positive powers of a homogeneous twist matrix:
`(Matrix.seLieMatrix A v) ^ (k + 1) = Matrix.seLieMatrix (A ^ (k + 1)) ((A ^ k) *ᵥ v)`. -/
theorem seLieMatrix_pow_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∀ k : ℕ, (Matrix.seLieMatrix A v) ^ (k + 1) = Matrix.seLieMatrix (A ^ (k + 1)) ((A ^ k) *ᵥ v)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', seLieMatrix_pow_succ A v k, Matrix.seLieMatrix_def, Matrix.seLieMatrix_def,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, ← Matrix.replicateCol_mulVec,
      Matrix.mulVec_mulVec, Matrix.zero_mulVec, Matrix.replicateCol_zero, ← pow_succ']
    rw [Matrix.seLieMatrix_def]

/-- The matrix exponential of every twist matrix $X \in \mathfrak{se}(n)$ belongs to
$\mathrm{SE}(n)$ (Table II, row 5). -/
theorem exp_mem_specialEuclideanGroup_of_isSELieMatrix {n : ℕ}
    {X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hX : IsSELieMatrix X) :
    NormedSpace.exp X ∈ Matrix.specialEuclideanGroup (Fin n) ℝ := by
  obtain ⟨A, v, hA, rfl⟩ := (isSELieMatrix_iff_exists X).mp hX
  have hblocks : NormedSpace.exp (Matrix.seLieMatrix A v) =
      Matrix.seMatrix (NormedSpace.exp A)
        (Matrix.seTranslation (NormedSpace.exp (Matrix.seLieMatrix A v))) := by
    ext (i | u) (j | w)
    · simpa using matrix_exp_eq_of_pow_eq (Matrix.seLieMatrix A v) A (Sum.inl i) (Sum.inl j) i j
        fun k ↦ by cases k <;> simp [seLieMatrix_pow_succ, Matrix.one_apply]
    · simp
    · simpa using matrix_exp_entry_zero_of_pow_zero (Matrix.seLieMatrix A v) (Sum.inr u)
        (Sum.inl j) fun k ↦ by cases k <;> simp [seLieMatrix_pow_succ]
    · have hp : ∀ k : ℕ, ((Matrix.seLieMatrix A v) ^ k) (Sum.inr u) (Sum.inr w) =
          ((0 : Matrix Unit Unit ℝ) ^ k) u w := fun k ↦ by
        cases k with
        | zero => simp
        | succ k => simp [seLieMatrix_pow_succ, zero_pow (Nat.succ_ne_zero k)]
      have he := matrix_exp_eq_of_pow_eq (Matrix.seLieMatrix A v) (0 : Matrix Unit Unit ℝ)
        (Sum.inr u) (Sum.inr w) u w hp
      simpa [NormedSpace.exp_zero] using he
  rw [hblocks]
  exact Matrix.seMatrix_mem_specialEuclideanGroup (exp_mem_specialOrthogonalGroup hA) _

/-- Exponential map $\exp_p X = p \exp(X)$ on $\mathrm{SE}(n)$ (Table II, row 5). -/
noncomputable def seExp {n : ℕ} (p : SpecialEuclideanGroup n)
    (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) : SpecialEuclideanGroup n := by
  classical
  exact if hX : IsSELieMatrix X then
    p * ⟨NormedSpace.exp X, exp_mem_specialEuclideanGroup_of_isSELieMatrix hX⟩
  else p

/-- Definitional expansion of `seExp`. -/
theorem seExp_def {n : ℕ} (p : SpecialEuclideanGroup n)
    (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    seExp p X =
      by
        classical
        exact if hX : IsSELieMatrix X then
          p * ⟨NormedSpace.exp X, exp_mem_specialEuclideanGroup_of_isSELieMatrix hX⟩
        else p := by
  rw [seExp]

/-- Underlying matrix of `seExp p X` when $X \in \mathfrak{se}(n)$. -/
@[simp]
theorem seExp_val_of_isSELieMatrix {n : ℕ} (p : SpecialEuclideanGroup n)
    {X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hX : IsSELieMatrix X) :
    (seExp p X).1 = p.1 * NormedSpace.exp X := by
  classical
  simp [seExp_def, hX]

/-- Evaluating `seExp p` at `0` returns `p`. -/
@[simp]
theorem seExp_zero {n : ℕ} (p : SpecialEuclideanGroup n) : seExp p 0 = p := by
  ext1; simp [seExp_val_of_isSELieMatrix]

/-- Differential at `0` of $t \mapsto \exp_I(t X)$ equals $X$ (Table II, row 5). -/
theorem hasDerivAt_seExp_coe_one_zero {n : ℕ}
    {X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hX : IsSELieMatrix X) :
    HasDerivAt (fun t : ℝ ↦ (seExp 1 (t • X)).1) X 0 := by
  have hfun : (fun t : ℝ ↦ (seExp 1 (t • X)).1) = fun t : ℝ ↦ NormedSpace.exp (t • X) := by
    funext t
    rw [seExp_val_of_isSELieMatrix 1 ((seLieSubmodule n).smul_mem t hX),
      OneMemClass.coe_one, Matrix.one_mul]
  rw [hfun]
  have hderiv : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X))
      (NormedSpace.exp ((0 : ℝ) • X) * X) 0 := by
    open scoped Matrix.Norms.Operator in exact hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simpa using hderiv

/-- Logarithmic map $\log_p q = \log(p^{-1} q)$ on $\mathrm{SE}(n)$, defined via
`LieAlgebra.principalRealMatrixLog` (Table II, row 5). -/
noncomputable def seLog {n : ℕ} (p q : SpecialEuclideanGroup n) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  PaperLib.LieAlgebra.principalRealMatrixLog (p⁻¹ * q).1

/-- Definitional expansion of `seLog`. -/
theorem seLog_def {n : ℕ} (p q : SpecialEuclideanGroup n) :
    seLog p q = PaperLib.LieAlgebra.principalRealMatrixLog (p⁻¹ * q).1 := by
  rw [seLog]

/-- Logarithmic map on $\mathrm{SE}(n)$ sends `p` to `0`. -/
@[simp]
theorem seLog_self {n : ℕ} (p : SpecialEuclideanGroup n) : seLog p p = 0 := by
  rw [seLog_def, inv_mul_cancel, OneMemClass.coe_one,
    PaperLib.LieAlgebra.principalRealMatrixLog_one]

section SpecialEuclideanOperatorNorm

open scoped Matrix.Norms.Operator

/-- Left-inverse identity $\log_p(\exp_p X) = X$ on $\mathrm{SE}(n)$ for $X \in \mathfrak{se}(n)$
with $\|X\| < \pi$. -/
theorem seLog_seExp {n : ℕ} (p : SpecialEuclideanGroup n)
    {X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hX : IsSELieMatrix X)
    (hX_lt : ‖X‖ < Real.pi) :
    seLog p (seExp p X) = X := by
  have hpinv : (p⁻¹ : SpecialEuclideanGroup n).1 * p.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel p)
  have hmul : (p⁻¹ * seExp p X).1 = NormedSpace.exp X := by
    rw [Submonoid.coe_mul, seExp_val_of_isSELieMatrix p hX, ← Matrix.mul_assoc, hpinv,
      Matrix.one_mul]
  rw [seLog_def, hmul]
  exact PaperLib.LieAlgebra.principalRealMatrixLog_exp_of_norm_lt_pi hX_lt

private lemma norm_toBlocks₁₁_sub_one_le {n : ℕ}
    (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    ‖M.toBlocks₁₁ - 1‖ ≤ ‖M - 1‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
  have hle : (∑ j : Fin n, ‖(M.toBlocks₁₁ - 1) i j‖₊) ≤
      ∑ b : Fin n ⊕ Unit, ‖(M - 1) (Sum.inl i) b‖₊ := by
    rw [Fintype.sum_sum_type]
    refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) (by positivity)
    simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  exact hle.trans (Finset.le_sup (f := fun r ↦ ∑ b : Fin n ⊕ Unit, ‖(M - 1) r b‖₊)
    (Finset.mem_univ (Sum.inl i)))

/-- For $p, q \in \mathrm{SE}(n)$ with $\|p^{-1} q - I_{n+1}\| < 1 / 2$, $\log_p q$ lies in
$\mathfrak{se}(n)$ (Table II, row 5). -/
theorem isSELieMatrix_seLog_of_norm_sub_one_lt {n : ℕ} {p q : SpecialEuclideanGroup n}
    (h : ‖(p⁻¹ * q).1 - 1‖ < 1 / 2) :
    IsSELieMatrix (seLog p q) := by
  set M := (p⁻¹ * q).1
  have hM1 : ‖M - 1‖ < 1 := by linarith
  obtain ⟨R, hR, t, hMR⟩ := Matrix.mem_specialEuclideanGroup_iff.mp (p⁻¹ * q).2
  have h1M_eq : 1 - M = Matrix.seLieMatrix (1 - R) (-t) := by
    dsimp only [M]; rw [hMR]; ext (i | u) (j | w) <;> simp [Matrix.one_apply]
  have hR_lt : ‖R - 1‖ < 1 / 2 := by
    have hle := norm_toBlocks₁₁_sub_one_le M
    have h11 : M.toBlocks₁₁ = R := by
      dsimp only [M]; rw [hMR, Matrix.toBlocks₁₁_seMatrix]
    rw [h11] at hle
    exact hle.trans_lt h
  have hR1 : ‖R - 1‖ < 1 := by linarith
  have h11 : (seLog p q).toBlocks₁₁ = PaperLib.LieAlgebra.principalRealMatrixLog R := by
    ext i j
    change (seLog p q) (Sum.inl i) (Sum.inl j) =
      PaperLib.LieAlgebra.principalRealMatrixLog R i j
    rw [seLog_def, matrix_principalRealLog_entry_eq hM1, matrix_principalRealLog_entry_eq hR1]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [h1M_eq, seLieMatrix_pow_succ]
    simp only [Matrix.smul_apply, Matrix.seLieMatrix_inl_inl]
  have h21 : (seLog p q).toBlocks₂₁ = 0 := by
    ext u j
    change (seLog p q) (Sum.inr u) (Sum.inl j) = 0
    rw [seLog_def, matrix_principalRealLog_entry_eq hM1]
    have hz : ∀ k : ℕ, (((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1)) (Sum.inr u) (Sum.inl j) = 0 :=
      fun k ↦ by rw [h1M_eq, seLieMatrix_pow_succ]; simp
    simp [hz]
  have h22 : (seLog p q).toBlocks₂₂ = 0 := by
    ext u w
    change (seLog p q) (Sum.inr u) (Sum.inr w) = 0
    rw [seLog_def, matrix_principalRealLog_entry_eq hM1]
    have hz : ∀ k : ℕ, (((k + 1 : ℚ)⁻¹) • (1 - M) ^ (k + 1)) (Sum.inr u) (Sum.inr w) = 0 :=
      fun k ↦ by rw [h1M_eq, seLieMatrix_pow_succ]; simp
    simp [hz]
  have hskew := isSkewSymm_soLog_of_norm_sub_one_lt
    (p := (1 : Matrix.specialOrthogonalGroup (Fin n) ℝ)) (q := ⟨R, hR⟩) (by simpa using hR_lt)
  have hso_eq : soLog (1 : Matrix.specialOrthogonalGroup (Fin n) ℝ) ⟨R, hR⟩ =
      (seLog p q).toBlocks₁₁ := by
    rw [soLog_def, h11]; simp
  rw [isSELieMatrix_def, ← hso_eq]
  exact ⟨hskew, h21, h22⟩

/-- Right-inverse identity $\exp_p(\log_p q) = q$ on $\mathrm{SE}(n)$ for
$\|p^{-1} q - I_{n+1}\| < 1 / 2$. -/
theorem seExp_seLog_of_norm_sub_one_lt {n : ℕ} {p q : SpecialEuclideanGroup n}
    (h : ‖(p⁻¹ * q).1 - 1‖ < 1 / 2) :
    seExp p (seLog p q) = q := by
  have h1 : ‖(p⁻¹ * q).1 - 1‖ < 1 := by linarith
  have hlie : IsSELieMatrix (seLog p q) := isSELieMatrix_seLog_of_norm_sub_one_lt h
  have hexp_log : NormedSpace.exp (seLog p q) = (p⁻¹ * q).1 := by
    rw [seLog_def]; exact matrix_exp_principalRealLog_of_norm_sub_one_lt h1
  have hpp : p.1 * (p⁻¹ : SpecialEuclideanGroup n).1 = 1 :=
    congrArg Subtype.val (mul_inv_cancel p)
  ext1
  rw [seExp_val_of_isSELieMatrix p hlie, hexp_log, Submonoid.coe_mul, ← Matrix.mul_assoc, hpp,
    Matrix.one_mul]

end SpecialEuclideanOperatorNorm

/-- Cartan–Schouten 0-connection parallel transport
$\mathrm{PT}_{p, Y} X = \exp(-Y/2)\, X\, \exp(Y/2)$ preserves $\mathfrak{se}(n)$
(Table II, row 5). -/
theorem isSELieMatrix_lieGroupZeroPT {n : ℕ}
    {Y X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ}
    (hY : IsSELieMatrix Y) (hX : IsSELieMatrix X) :
    IsSELieMatrix (lieGroupZeroPT Y X) := by
  let g₁ : SpecialEuclideanGroup n :=
    ⟨NormedSpace.exp (-(1 / 2 : ℝ) • Y),
      exp_mem_specialEuclideanGroup_of_isSELieMatrix ((seLieSubmodule n).smul_mem _ hY)⟩
  let g₂ : SpecialEuclideanGroup n :=
    ⟨NormedSpace.exp ((1 / 2 : ℝ) • Y),
      exp_mem_specialEuclideanGroup_of_isSELieMatrix ((seLieSubmodule n).smul_mem _ hY)⟩
  have hcomm : Commute (-(1 / 2 : ℝ) • Y) ((1 / 2 : ℝ) • Y) :=
    ((Commute.refl Y).smul_left (-(1 / 2 : ℝ))).smul_right (1 / 2 : ℝ)
  have hg₂_eq : g₂ = g₁⁻¹ := eq_inv_of_mul_eq_one_right (Subtype.ext <| by
    change NormedSpace.exp (-(1 / 2 : ℝ) • Y) * NormedSpace.exp ((1 / 2 : ℝ) • Y) = 1
    have hzero : -(1 / 2 : ℝ) • Y + (1 / 2 : ℝ) • Y = 0 := by module
    rw [← Matrix.exp_add_of_commute _ _ hcomm, hzero, NormedSpace.exp_zero])
  obtain ⟨Ω, v, hΩ, rfl⟩ := (isSELieMatrix_iff_exists X).mp hX
  rw [isSkewSymmMatrix_def] at hΩ
  rw [lieGroupZeroPT_def]
  change IsSELieMatrix (g₁.1 * Matrix.seLieMatrix Ω v * g₂.1)
  rw [Matrix.eq_seMatrix_of_mem_specialEuclideanGroup g₁.2, hg₂_eq,
    Matrix.inv_specialEuclideanGroup_coe, Matrix.seMatrix_mul_seLieMatrix_mul_transpose,
    isSELieMatrix_seLieMatrix_iff, isSkewSymmMatrix_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hΩ]
  simp [Matrix.mul_assoc]

end SpecialEuclideanExpLog

section CartanSchoutenComparison

/-- Flat Cartan–Schouten parallel transport $\mathrm{PT}_{p, Y} X = X$ on a Lie group
(`content.tex:798–800`). -/
def lieGroupFlatPT {A : Type*} (_Y X : A) : A :=
  X

/-- Definitional expansion of `lieGroupFlatPT`. -/
theorem lieGroupFlatPT_def {A : Type*} (Y X : A) : lieGroupFlatPT Y X = X := by
  rw [lieGroupFlatPT]

/-- Evaluation of `lieGroupFlatPT`. -/
@[simp]
theorem lieGroupFlatPT_apply {A : Type*} (Y X : A) : lieGroupFlatPT Y X = X := by
  rw [lieGroupFlatPT]

/-- The flat Cartan–Schouten connection preserves $\mathfrak{se}(n)$. -/
theorem isSELieMatrix_lieGroupFlatPT {n : ℕ}
    {Y X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hX : IsSELieMatrix X) :
    IsSELieMatrix (lieGroupFlatPT Y X) :=
  hX

/-- Cartan–Schouten 0-connection parallel transport of a tangent vector along itself is the
identity: $\mathrm{PT}_{p, Y} Y = Y$, so flat and torsion-free Cartan–Schouten connections share
the same geodesics and the same `seExp` and `seLog` (`content.tex:112–114, 798–800`). -/
theorem lieGroupZeroPT_self {n : ℕ} (Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    lieGroupZeroPT Y Y = Y := by
  have hcomm_left : Commute (NormedSpace.exp (-(1 / 2 : ℝ) • Y)) Y :=
    matrix_commute_exp_left ((Commute.refl Y).smul_left (-(1 / 2 : ℝ)))
  have hcomm_exp : Commute (-(1 / 2 : ℝ) • Y) ((1 / 2 : ℝ) • Y) :=
    ((Commute.refl Y).smul_left (-(1 / 2 : ℝ))).smul_right (1 / 2 : ℝ)
  rw [lieGroupZeroPT_def, hcomm_left.eq, Matrix.mul_assoc,
    ← Matrix.exp_add_of_commute _ _ hcomm_exp]
  have hzero : -(1 / 2 : ℝ) • Y + (1 / 2 : ℝ) • Y = 0 := by module
  rw [hzero, NormedSpace.exp_zero, Matrix.mul_one]

/-- In $\mathfrak{se}(2)$, `lieGroupZeroPT` differs from `lieGroupFlatPT`
(`content.tex:112–114, 798–800`), while both share `seExp` and `seLog` (`seLog_seExp`,
`seExp_seLog_of_norm_sub_one_lt`, `lieGroupZeroPT_self`). -/
theorem se2_lieGroupZeroPT_ne_self_witness :
    ∃ Y X : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ,
      IsSELieMatrix Y ∧ IsSELieMatrix X ∧ lieGroupZeroPT Y X ≠ lieGroupFlatPT Y X := by
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  let Y : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ := Matrix.seLieMatrix 0 e₀
  let X : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ := Matrix.seLieMatrix (Matrix.so2GenMatrix ℝ) 0
  refine ⟨Y, X, (isSELieMatrix_seLieMatrix_iff 0 e₀).mpr isSkewSymmMatrix_zero,
    (isSELieMatrix_seLieMatrix_iff (Matrix.so2GenMatrix ℝ) 0).mpr
      ((isSkewSymmMatrix_def _).mpr (Matrix.transpose_so2GenMatrix ℝ)), ?_⟩
  have hY_sq : ∀ c : ℝ, (c • Y) ^ 2 = 0 := fun c ↦ by
    have hsmul : c • Y = Matrix.seLieMatrix 0 (c • e₀) := by
      dsimp [Y]; rw [← Matrix.seLieMatrix_smul, smul_zero]
    rw [hsmul, seLieMatrix_pow_succ _ _ 1]; simp
  have hE₁ : NormedSpace.exp (-(1 / 2 : ℝ) • Y) = 1 - (1 / 2 : ℝ) • Y := by
    rw [matrix_exp_of_sq_eq_zero _ (hY_sq _), neg_smul, ← sub_eq_add_neg]
  have hE₂ : NormedSpace.exp ((1 / 2 : ℝ) • Y) = 1 + (1 / 2 : ℝ) • Y :=
    matrix_exp_of_sq_eq_zero _ (hY_sq _)
  have hYX : Y * X = 0 := by
    dsimp [Y, X]; rw [Matrix.seLieMatrix_def, Matrix.seLieMatrix_def, Matrix.fromBlocks_multiply]
    simp
  have hXY : X * Y = Matrix.seLieMatrix 0 (Matrix.so2GenMatrix ℝ *ᵥ e₀) := by
    dsimp [Y, X]; rw [Matrix.seLieMatrix_def, Matrix.seLieMatrix_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, ← Matrix.replicateCol_mulVec, Matrix.zero_mulVec,
      Matrix.replicateCol_zero]
    rw [Matrix.seLieMatrix_def]
  rw [lieGroupZeroPT_def, lieGroupFlatPT_apply, hE₁, hE₂]
  intro heq
  have hcalc : (1 - (1 / 2 : ℝ) • Y) * X * (1 + (1 / 2 : ℝ) • Y) =
      X + (1 / 2 : ℝ) • (X * Y) := by
    rw [sub_mul, one_mul, Matrix.smul_mul, hYX, smul_zero, sub_zero, mul_add, mul_one,
      Matrix.mul_smul]
  rw [hcalc, hXY] at heq
  have h1 := congrFun (congrArg Matrix.seTranslation heq) 1
  simp [X, e₀] at h1

end CartanSchoutenComparison

section SectionTwoObstructions

/-- Adjoint action $\mathrm{Ad}_g(X) = g X g^{-1}$ of $\mathrm{SE}(n)$ on $\mathfrak{se}(n)$. -/
def seAd {n : ℕ} (g : SpecialEuclideanGroup n) (X : seLieSubmodule n) : seLieSubmodule n :=
  ⟨g.1 * X.1 * (g⁻¹ : SpecialEuclideanGroup n).1, by
    obtain ⟨Ω, v, hΩ, hX⟩ := (isSELieMatrix_iff_exists X.1).mp X.2
    rw [isSkewSymmMatrix_def] at hΩ
    rw [mem_seLieSubmodule_iff, Matrix.eq_seMatrix_of_mem_specialEuclideanGroup g.2,
      Matrix.inv_specialEuclideanGroup_coe g, hX,
      Matrix.seMatrix_mul_seLieMatrix_mul_transpose, isSELieMatrix_seLieMatrix_iff,
      isSkewSymmMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hΩ]
    simp [Matrix.mul_assoc]⟩

/-- Underlying matrix of `seAd g X`. -/
@[simp]
theorem seAd_val {n : ℕ} (g : SpecialEuclideanGroup n) (X : seLieSubmodule n) :
    (seAd g X).1 = g.1 * X.1 * (g⁻¹ : SpecialEuclideanGroup n).1 := by
  rw [seAd]

/-- For $n \ge 2$, every $\mathrm{Ad}$-invariant symmetric bilinear form on $\mathfrak{se}(n)$
vanishes on a nonzero pure translation (`content.tex:125–126`). -/
theorem no_adInvariant_inner_on_seLie (n : ℕ)
    (B : seLieSubmodule (n + 2) →ₗ[ℝ] seLieSubmodule (n + 2) →ₗ[ℝ] ℝ)
    (hSymm : ∀ X Y, B X Y = B Y X)
    (hAd : ∀ (g : SpecialEuclideanGroup (n + 2)) (X Y : seLieSubmodule (n + 2)),
      B (seAd g X) (seAd g Y) = B X Y) :
    ∃ U : seLieSubmodule (n + 2), U ≠ 0 ∧ B U U = 0 := by
  let e₀ : Fin (n + 2) → ℝ := Pi.single 0 1
  let e₁ : Fin (n + 2) → ℝ := Pi.single 1 1
  let Ω : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  have hΩ : IsSkewSymmMatrix Ω := by
    rw [isSkewSymmMatrix_def]; ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Ω, Matrix.of_apply]
    by_cases hi0 : i = 0 <;> by_cases hi1 : i = 1 <;>
      by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;>
      simp [hi0, hi1, hj0, hj1]
  let U : seLieSubmodule (n + 2) :=
    ⟨Matrix.seLieMatrix 0 e₀, (isSELieMatrix_seLieMatrix_iff 0 e₀).mpr isSkewSymmMatrix_zero⟩
  let J : seLieSubmodule (n + 2) :=
    ⟨Matrix.seLieMatrix Ω 0, (isSELieMatrix_seLieMatrix_iff Ω 0).mpr hΩ⟩
  have hU_ne : U ≠ 0 := fun h0 ↦ by
    have htr := congrArg (fun X : seLieSubmodule (n + 2) ↦ Matrix.seTranslation X.1 0) h0
    simp [U, e₀] at htr
  have hΩe₁ : Ω *ᵥ e₁ = -e₀ := by
    ext i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 1
      (fun j _ hj ↦ by simp [e₁, hj]) (fun h ↦ absurd (Finset.mem_univ 1) h)]
    by_cases hi0 : i = 0
    · subst hi0; simp [Ω, e₀, e₁]
    · by_cases hi1 : i = 1 <;>
        simp [Ω, e₀, e₁, hi0, hi1, (by simp : (1 : Fin (n + 2)) ≠ 0)]
  let gPos : SpecialEuclideanGroup (n + 2) :=
    ⟨Matrix.seMatrix 1 e₁, Matrix.seMatrix_mem_specialEuclideanGroup (Submonoid.one_mem _) e₁⟩
  let gNeg : SpecialEuclideanGroup (n + 2) :=
    ⟨Matrix.seMatrix 1 (-e₁),
      Matrix.seMatrix_mem_specialEuclideanGroup (Submonoid.one_mem _) (-e₁)⟩
  have hadPos : seAd gPos J = J + U := Subtype.ext <| by
    rw [seAd_val, Submodule.coe_add]
    change Matrix.seMatrix 1 e₁ * Matrix.seLieMatrix Ω 0 *
        (gPos⁻¹ : SpecialEuclideanGroup (n + 2)).1 =
      Matrix.seLieMatrix Ω 0 + Matrix.seLieMatrix 0 e₀
    rw [Matrix.inv_specialEuclideanGroup_coe gPos]
    dsimp only [gPos]
    rw [Matrix.toBlocks₁₁_seMatrix, Matrix.seTranslation_seMatrix,
      Matrix.seMatrix_mul_seLieMatrix_mul_transpose]
    simp [hΩe₁, ← Matrix.seLieMatrix_add]
  have hadNeg : seAd gNeg J = J - U := Subtype.ext <| by
    rw [seAd_val, Submodule.coe_sub]
    change Matrix.seMatrix 1 (-e₁) * Matrix.seLieMatrix Ω 0 *
        (gNeg⁻¹ : SpecialEuclideanGroup (n + 2)).1 =
      Matrix.seLieMatrix Ω 0 - Matrix.seLieMatrix 0 e₀
    rw [Matrix.inv_specialEuclideanGroup_coe gNeg]
    dsimp only [gNeg]
    rw [Matrix.toBlocks₁₁_seMatrix, Matrix.seTranslation_seMatrix,
      Matrix.seMatrix_mul_seLieMatrix_mul_transpose]
    simp [Matrix.mulVec_neg, hΩe₁, ← Matrix.seLieMatrix_sub]
  have hpos : B J J + 2 * B J U + B U U = B J J := by
    have h1 : B (J + U) (J + U) = B J J := by rw [← hadPos]; exact hAd gPos J J
    have h2 : B (J + U) (J + U) = B J J + B J U + B U J + B U U := by
      simp only [map_add, LinearMap.add_apply]; ring
    rw [hSymm U J] at h2; linarith
  have hneg : B J J - 2 * B J U + B U U = B J J := by
    have h1 : B (J - U) (J - U) = B J J := by rw [← hadNeg]; exact hAd gNeg J J
    have h2 : B (J - U) (J - U) = B J J - B J U - B U J + B U U := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    rw [hSymm U J] at h2; linarith
  exact ⟨U, hU_ne, by linarith⟩

private lemma se2_translation_eq_commutator (t : Fin 2 → ℝ) :
    ∃ g h : SpecialEuclideanGroup 2,
      (⟨Matrix.seMatrix 1 t, Matrix.seMatrix_mem_specialEuclideanGroup (Submonoid.one_mem _) t⟩ :
          SpecialEuclideanGroup 2) =
        g * h * g⁻¹ * h⁻¹ := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := -1
  have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]; simp [R]
  let g : SpecialEuclideanGroup 2 :=
    ⟨Matrix.seMatrix R 0, Matrix.seMatrix_mem_specialEuclideanGroup hR 0⟩
  let u : Fin 2 → ℝ := -(1 / 2 : ℝ) • t
  let h : SpecialEuclideanGroup 2 :=
    ⟨Matrix.seMatrix 1 u, Matrix.seMatrix_mem_specialEuclideanGroup (Submonoid.one_mem _) u⟩
  refine ⟨g, h, Subtype.ext ?_⟩
  have hginv : (g⁻¹ : SpecialEuclideanGroup 2).1 = Matrix.seMatrix R 0 := by
    rw [Matrix.inv_specialEuclideanGroup_coe]; simp [g, R]
  have hhinv : (h⁻¹ : SpecialEuclideanGroup 2).1 = Matrix.seMatrix 1 (-u) := by
    rw [Matrix.inv_specialEuclideanGroup_coe]; simp [h]
  simp only [Submonoid.coe_mul, hginv, hhinv]
  change Matrix.seMatrix 1 t =
    Matrix.seMatrix R 0 * Matrix.seMatrix 1 u * Matrix.seMatrix R 0 * Matrix.seMatrix 1 (-u)
  rw [Matrix.seMatrix_mul, Matrix.seMatrix_mul, Matrix.seMatrix_mul]
  congr 1
  · simp [R]
  · simp only [R, Matrix.neg_mulVec, Matrix.one_mulVec]
    ext i; simp [u]; ring

/-- The special Euclidean group $\mathrm{SE}(2)$ is not topologically isomorphic to any direct
product $K \times \mathrm{Multiplicative}\, V$ of a compact group $K$ and an abelian group
$\mathrm{Multiplicative}\, V$ (`content.tex:125–126`). -/
theorem not_iso_compact_mul_addCommGroup_se2 {K V : Type*}
    [TopologicalSpace K] [CompactSpace K] [Group K]
    [TopologicalSpace (Multiplicative V)] [AddCommGroup V] :
    IsEmpty (SpecialEuclideanGroup 2 ≃ₜ* K × Multiplicative V) := by
  refine ⟨fun φ ↦ ?_⟩
  let S : Set (K × Multiplicative V) := Set.univ ×ˢ {(1 : Multiplicative V)}
  have hPre_compact : IsCompact (φ.symm '' S) :=
    (isCompact_univ.prod isCompact_singleton).image φ.symm.continuous
  let proj : SpecialEuclideanGroup 2 → ℝ := fun M ↦ M.1 (Sum.inl 0) (Sum.inr ())
  have hproj_cont : Continuous proj :=
    (continuous_id.matrix_elem (Sum.inl 0) (Sum.inr ())).comp continuous_subtype_val
  have hImg_compact : IsCompact (proj '' (φ.symm '' S)) := hPre_compact.image hproj_cont
  have hImg_eq : proj '' (φ.symm '' S) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun s ↦ ?_
    let t : Fin 2 → ℝ := ![s, 0]
    let T : SpecialEuclideanGroup 2 :=
      ⟨Matrix.seMatrix 1 t, Matrix.seMatrix_mem_specialEuclideanGroup (Submonoid.one_mem _) t⟩
    obtain ⟨g, h, hT⟩ := se2_translation_eq_commutator t
    have hsnd : (φ T).2 = 1 := by
      dsimp only [T]
      rw [hT, map_mul, map_mul, map_mul, map_inv, map_inv]
      simp only [Prod.snd_mul, Prod.snd_inv]
      simp
    refine ⟨T, ⟨φ T, ⟨Set.mem_univ _, hsnd⟩, φ.symm_apply_apply T⟩, ?_⟩
    simp [proj, T, t]
  rw [hImg_eq] at hImg_compact
  exact noncompact_univ ℝ hImg_compact

end SectionTwoObstructions

end Papers.arxiv_2506_01086
