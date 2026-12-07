module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Kumar Yadav, Dan Song, Yanina Shkel,
   Ayfer Özgür, "Log-Likelihood Loss for Semantic Compression", arXiv:2601.16461 (v1),
   https://arxiv.org/abs/2601.16461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2601_16461.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Completely Positive Matrices and Sufficient Distortion Conditions

API and structural theory for completely positive (CP) matrices needed for the
rate-distortion-perception theorem (`arXiv:2601.16461v1`), together with the repaired sufficient
conditions in Appendix E.

## Main declarations

- `Papers.arxiv_2601_16461.isCompletelyPositive_iff_exists_gram`,
  `Papers.arxiv_2601_16461.isCompletelyPositive_iff_sum_vecMulVec`: Gram and rank-1 sum forms.
- `Papers.arxiv_2601_16461.IsCompletelyPositive.isSymm`, `.nonneg`, `.posSemidef`,
  `.sq_le_mul_diag`: symmetry, nonnegativity, PSD, and Cauchy–Schwarz entry bounds.
- `Papers.arxiv_2601_16461.IsCompletelyPositive.diagonal_congruence`, `.hadamard`,
  `.submatrix`, `.extendZero`, `.fromBlocks`: CP cone closure operations.
- `Papers.arxiv_2601_16461.isClosed_isCompletelyPositive`: closedness of the CP cone.
- `Papers.arxiv_2601_16461.posSemidef_exp_hadamard_isCompletelyPositive`: Berman–Shaked-Monderer
  entrywise exponential theorem for positive semidefinite matrices.
- `Papers.arxiv_2601_16461.expEntryMatrix_sqDist_isCompletelyPositive`,
  `Papers.arxiv_2601_16461.expEntryMatrix_real_sqDist_isCompletelyPositive`,
  `Papers.arxiv_2601_16461.errata_app_sufficient_sqDist_shift_counterexample`: squared-distance
  CP theorem and explicit `{0, 1, 10}` counterexample to Equation (122).
- `Papers.arxiv_2601_16461.expEntryMatrix_hamming_isCompletelyPositive`: Hamming distortion CP.

## Source correspondence

From `main.tex` (`arXiv:2601.16461v1`):
- Definition 4 (`\label{def:cp}`, `L5282-5291`): `isCompletelyPositive_iff_exists_gram`.
- Appendix D (`\label{app:perception}`, `L5619-5646`): symmetry of `d`
  (`symm_of_isCompletelyPositive_expEntryMatrix`) and diagonal congruence (`Proposition 2.5` of
  Berman & Shaked-Monderer).
- Appendix E-1 (`\label{app:sufficient}`, `L5648-5663`):
  `posSemidef_exp_hadamard_isCompletelyPositive`, `expEntryMatrix_sqDist_isCompletelyPositive`,
  `expEntryMatrix_real_sqDist_isCompletelyPositive`,
  `errata_app_sufficient_sqDist_shift_counterexample`.
- Appendix E-2 (`\label{app:sufficient}`, `L5665-5702`):
  `expEntryMatrix_hamming_isCompletelyPositive`.

## Formalization Notes

- Appendix E-1 (`L5652-5654`, Eq. (122)): The paper writes `-λ d(·, ·) = A + c 1ᵀ 1` for a
  positive definite `A` and scalar `c`. This fails on `{0, 1, 10} ⊂ ℝ`:
  `errata_app_sufficient_sqDist_shift_counterexample` proves no PSD `A` and scalar `c` satisfy
  this identity. The repaired proof decomposes `-λ ‖f x - f y‖² = 2λ ⟪f x, f y⟫ - λ‖f x‖² -
  λ‖f y‖²` using the PSD Gram matrix `2λ ⟪f x, f y⟫`, Berman & Shaked-Monderer Theorem 2.30, and
  diagonal congruence.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix RealInnerProductSpace
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2601_16461

/-! ### Characterizations and basic properties of CP matrices -/

section BasicCP

variable {X : Type*}

/-- A matrix is completely positive iff it factors as `B * Bᵀ` for some `r : ℕ` (possibly `0`)
and entrywise nonnegative `B : Matrix X (Fin r) ℝ`. -/
theorem isCompletelyPositive_iff_exists_mul_transpose (A : Matrix X X ℝ) :
    IsCompletelyPositive A ↔
      ∃ (r : ℕ) (B : Matrix X (Fin r) ℝ), (∀ x j, 0 ≤ B x j) ∧ A = B * Bᵀ := by
  rw [isCompletelyPositive_def]
  refine ⟨fun ⟨r, _, B, hB, hA⟩ ↦ ⟨r, B, hB, hA⟩, fun ⟨r, B, hB, hA⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, le_rfl, 0, fun _ _ ↦ le_rfl, hA.trans (by ext x y; simp [Matrix.mul_apply])⟩
  · exact ⟨r, hr, B, hB, hA⟩

/-- Gram-vector characterization of completely positive matrices: `A` is completely positive iff
there exist `r ≥ 1` and nonnegative vectors `b : X → Fin r → ℝ` with `A x y = ∑ j, b x j * b y j`.
-/
theorem isCompletelyPositive_iff_exists_gram (A : Matrix X X ℝ) :
    IsCompletelyPositive A ↔
      ∃ (r : ℕ), 1 ≤ r ∧ ∃ (b : X → Fin r → ℝ),
        (∀ x j, 0 ≤ b x j) ∧ ∀ x y, A x y = ∑ j : Fin r, b x j * b y j := by
  rw [isCompletelyPositive_def]
  refine ⟨?_, fun ⟨r, hr, b, hb, hA⟩ ↦
    ⟨r, hr, Matrix.of b, hb, by ext x y; simp [hA x y, Matrix.mul_apply]⟩⟩
  rintro ⟨r, hr, B, hB, rfl⟩
  exact ⟨r, hr, fun x j ↦ B x j, hB, fun x y ↦ by simp [Matrix.mul_apply]⟩

/-- Rank-1 outer-product sum characterization of completely positive matrices using
`Matrix.vecMulVec`. -/
theorem isCompletelyPositive_iff_sum_vecMulVec (A : Matrix X X ℝ) :
    IsCompletelyPositive A ↔
      ∃ (n : ℕ) (v : Fin n → X → ℝ),
        (∀ k x, 0 ≤ v k x) ∧ A = ∑ k : Fin n, Matrix.vecMulVec (v k) (v k) := by
  rw [isCompletelyPositive_iff_exists_mul_transpose]
  refine ⟨?_, fun ⟨n, v, hv, hA⟩ ↦ ⟨n, Matrix.of fun x k ↦ v k x, fun x k ↦ hv k x,
    hA.trans (by ext x y; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply])⟩⟩
  rintro ⟨r, B, hB, rfl⟩
  exact ⟨r, fun k x ↦ B x k, fun k x ↦ hB x k,
    by ext x y; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]⟩

/-- Rank-1 outer-product sum characterization of completely positive matrices using `Matrix.of`. -/
theorem isCompletelyPositive_iff_sum_rankOne (A : Matrix X X ℝ) :
    IsCompletelyPositive A ↔
      ∃ (n : ℕ) (v : Fin n → X → ℝ),
        (∀ k x, 0 ≤ v k x) ∧ A = ∑ k : Fin n, Matrix.of fun x y ↦ v k x * v k y := by
  simpa [Matrix.vecMulVec] using isCompletelyPositive_iff_sum_vecMulVec A

/-- Every completely positive matrix is symmetric (`Aᵀ = A`). -/
theorem IsCompletelyPositive.isSymm {A : Matrix X X ℝ} (hA : IsCompletelyPositive A) :
    A.IsSymm := by
  rw [isCompletelyPositive_def] at hA
  obtain ⟨r, _, B, _, rfl⟩ := hA
  ext x y; simp [Matrix.mul_apply, mul_comm]

/-- Every completely positive matrix equals its transpose. -/
theorem IsCompletelyPositive.transpose_eq {A : Matrix X X ℝ} (hA : IsCompletelyPositive A) :
    Aᵀ = A :=
  hA.isSymm.eq

/-- Entrywise symmetry of a completely positive matrix. -/
theorem IsCompletelyPositive.apply_comm {A : Matrix X X ℝ} (hA : IsCompletelyPositive A)
    (x y : X) : A x y = A y x :=
  (congrArg (fun M : Matrix X X ℝ ↦ M x y) hA.transpose_eq).symm

/-- Every completely positive matrix is entrywise nonnegative. -/
theorem IsCompletelyPositive.nonneg {A : Matrix X X ℝ} (hA : IsCompletelyPositive A) (x y : X) :
    0 ≤ A x y := by
  rw [isCompletelyPositive_def] at hA
  obtain ⟨r, _, B, hB, rfl⟩ := hA
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB x j) (hB y j)

/-- Every completely positive real matrix is Hermitian. -/
theorem IsCompletelyPositive.isHermitian {A : Matrix X X ℝ} (hA : IsCompletelyPositive A) :
    A.IsHermitian :=
  hA.isSymm

/-- Every completely positive matrix is positive semidefinite. -/
theorem IsCompletelyPositive.posSemidef {A : Matrix X X ℝ} (hA : IsCompletelyPositive A) :
    A.PosSemidef := by
  refine ⟨hA.isHermitian, fun x ↦ ?_⟩
  rw [isCompletelyPositive_def] at hA
  obtain ⟨r, _, B, _, rfl⟩ := hA
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (B * Bᵀ) i j * xj) =
      ∑ k : Fin r, (x.sum fun i xi ↦ xi * B i k) ^ 2 := by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, star_trivial, Finset.mul_sum,
      Finset.sum_mul, Finsupp.sum_finsetSum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, Finsupp.sum_mul]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- Cauchy–Schwarz entry bound for completely positive matrices: `(A x y) ^ 2 ≤ A x x * A y y`. -/
theorem IsCompletelyPositive.sq_le_mul_diag {A : Matrix X X ℝ} (hA : IsCompletelyPositive A)
    (x y : X) : (A x y) ^ 2 ≤ A x x * A y y := by
  rw [isCompletelyPositive_def] at hA
  obtain ⟨r, _, B, _, rfl⟩ := hA
  simpa [Matrix.mul_apply, ← sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) (fun j ↦ B x j) (fun j ↦ B y j)

/-- If the exponential distortion matrix `expEntryMatrix d lam` is completely positive for some
`lam ≠ 0`, then `d` is symmetric. -/
theorem symm_of_isCompletelyPositive_expEntryMatrix {d : X → X → ℝ≥0∞} {lam : ℝ}
    (hlam : lam ≠ 0) (hcp : IsCompletelyPositive (expEntryMatrix d lam)) (x y : X) :
    d x y = d y x := by
  have heq : expEntryMatrix d lam x y = expEntryMatrix d lam y x := hcp.apply_comm x y
  rw [expEntryMatrix_apply, expEntryMatrix_apply] at heq
  by_cases hxy : d x y = ⊤ <;> by_cases hyx : d y x = ⊤
  · rw [hxy, hyx]
  · simp only [hxy, ↓reduceIte, hyx] at heq; exact absurd heq.symm (Real.exp_pos _).ne'
  · simp only [hxy, ↓reduceIte, hyx] at heq; exact absurd heq (Real.exp_pos _).ne'
  · simp only [hxy, ↓reduceIte, hyx] at heq
    have hreal : (d x y).toReal = (d y x).toReal :=
      mul_left_cancel₀ (neg_ne_zero.mpr hlam) (Real.exp_injective heq)
    rw [← ENNReal.ofReal_toReal hxy, ← ENNReal.ofReal_toReal hyx, hreal]

end BasicCP

/-! ### Closure properties of the completely positive cone -/

section ClosureCP

variable {X Y : Type*}

/-- The zero matrix is completely positive. -/
theorem isCompletelyPositive_zero : IsCompletelyPositive (0 : Matrix X X ℝ) := by
  rw [isCompletelyPositive_def]
  exact ⟨1, le_rfl, 0, fun _ _ ↦ le_rfl, by ext x y; simp⟩

/-- A rank-1 outer product `Matrix.vecMulVec p p` of an entrywise nonnegative vector `p` is
completely positive. -/
theorem isCompletelyPositive_vecMulVec {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) :
    IsCompletelyPositive (Matrix.vecMulVec p p) :=
  (isCompletelyPositive_iff_sum_vecMulVec _).mpr ⟨1, fun _ ↦ p, fun _ ↦ hp, by simp⟩

/-- A rank-1 matrix `Matrix.of (fun x y ↦ v x * v y)` with `0 ≤ v x` is completely positive. -/
theorem isCompletelyPositive_rankOne {v : X → ℝ} (hv : ∀ x, 0 ≤ v x) :
    IsCompletelyPositive (Matrix.of fun x y ↦ v x * v y) := by
  simpa [Matrix.vecMulVec] using isCompletelyPositive_vecMulVec hv

/-- The all-ones matrix is completely positive. -/
theorem isCompletelyPositive_ones : IsCompletelyPositive (Matrix.of fun (_ _ : X) ↦ (1 : ℝ)) := by
  simpa using isCompletelyPositive_rankOne (v := fun _ : X ↦ (1 : ℝ)) fun _ ↦ zero_le_one

/-- Nonnegative scalar multiples of completely positive matrices are completely positive. -/
theorem IsCompletelyPositive.smul {A : Matrix X X ℝ} (hA : IsCompletelyPositive A) {c : ℝ}
    (hc : 0 ≤ c) : IsCompletelyPositive (c • A) := by
  rw [isCompletelyPositive_def] at hA ⊢
  obtain ⟨r, hr, B, hB, rfl⟩ := hA
  refine ⟨r, hr, Real.sqrt c • B, fun x j ↦ mul_nonneg (Real.sqrt_nonneg c) (hB x j), ?_⟩
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc c * (B x j * B y j) = (Real.sqrt c * Real.sqrt c) * (B x j * B y j) := by
        rw [Real.mul_self_sqrt hc]
    _ = (Real.sqrt c * B x j) * (Real.sqrt c * B y j) := by ring

/-- Sums of completely positive matrices are completely positive. -/
theorem IsCompletelyPositive.add {A B : Matrix X X ℝ} (hA : IsCompletelyPositive A)
    (hB : IsCompletelyPositive B) : IsCompletelyPositive (A + B) := by
  rw [isCompletelyPositive_def] at hA hB ⊢
  obtain ⟨r₁, hr₁, C, hC, rfl⟩ := hA
  obtain ⟨r₂, hr₂, D, hD, rfl⟩ := hB
  let M : Matrix X (Fin (r₁ + r₂)) ℝ :=
    Matrix.of fun x k ↦ (finSumFinEquiv.symm k).elim (C x) (D x)
  refine ⟨r₁ + r₂, le_trans hr₁ (Nat.le_add_right r₁ r₂), M, fun x k ↦ ?_, ?_⟩
  · cases h : finSumFinEquiv.symm k with
    | inl i => simpa [M, h] using hC x i
    | inr j => simpa [M, h] using hD x j
  · ext x y
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply]
    rw [Fintype.sum_equiv finSumFinEquiv.symm _
      (fun s ↦ s.elim (C x) (D x) * s.elim (C y) (D y)) (fun _ ↦ rfl), Fintype.sum_sum_type]
    rfl

/-- Finite sums of completely positive matrices are completely positive. -/
theorem isCompletelyPositive_sum {ι : Type*} (s : Finset ι) {f : ι → Matrix X X ℝ}
    (hf : ∀ i ∈ s, IsCompletelyPositive (f i)) :
    IsCompletelyPositive (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isCompletelyPositive_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The set of completely positive matrices is convex. -/
theorem convex_isCompletelyPositive : Convex ℝ {A : Matrix X X ℝ | IsCompletelyPositive A} :=
  fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb)

/-- Nonnegative diagonal matrices on finite index types are completely positive. -/
theorem isCompletelyPositive_diagonal [Finite X] [DecidableEq X] {d : X → ℝ}
    (hd : ∀ x, 0 ≤ d x) : IsCompletelyPositive (Matrix.diagonal d) := by
  have := Fintype.ofFinite X
  have hdiag : Matrix.diagonal d =
      ∑ x : X, Matrix.vecMulVec (fun y ↦ if y = x then Real.sqrt (d x) else 0)
        (fun y ↦ if y = x then Real.sqrt (d x) else 0) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp [Real.mul_self_sqrt (hd i)]
      · intro x _ hxi; simp [Ne.symm hxi]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · simp only [hij, ↓reduceIte]
      refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
      by_cases hix : i = x
      · subst hix; simp [show j ≠ i from fun h ↦ hij h.symm]
      · simp [hix]
  rw [hdiag]
  refine isCompletelyPositive_sum Finset.univ fun x _ ↦ isCompletelyPositive_vecMulVec fun y ↦ ?_
  split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]

/-- Entrywise diagonal scaling preserves complete positivity. -/
theorem IsCompletelyPositive.mul_left_right_diag_entrywise {A : Matrix X X ℝ}
    (hA : IsCompletelyPositive A) {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    IsCompletelyPositive (Matrix.of fun x y ↦ φ x * A x y * φ y) := by
  rw [isCompletelyPositive_def] at hA ⊢
  obtain ⟨r, hr, B, hB, rfl⟩ := hA
  refine ⟨r, hr, Matrix.of fun x j ↦ φ x * B x j, fun x j ↦ mul_nonneg (hφ x) (hB x j), ?_⟩
  ext x y
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegative diagonal congruence preserves complete positivity. -/
theorem IsCompletelyPositive.diagonal_congruence [Fintype X] [DecidableEq X]
    {A : Matrix X X ℝ} (hA : IsCompletelyPositive A) {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    IsCompletelyPositive (Matrix.diagonal φ * A * Matrix.diagonal φ) := by
  have heq : Matrix.diagonal φ * A * Matrix.diagonal φ =
      Matrix.of fun x y ↦ φ x * A x y * φ y := by
    ext x y; simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
  rw [heq]
  exact hA.mul_left_right_diag_entrywise hφ

/-- Hadamard (entrywise) product of completely positive matrices is completely positive. -/
theorem IsCompletelyPositive.hadamard {A B : Matrix X X ℝ} (hA : IsCompletelyPositive A)
    (hB : IsCompletelyPositive B) : IsCompletelyPositive (A ⊙ B) := by
  rw [isCompletelyPositive_def] at hA hB ⊢
  obtain ⟨r₁, hr₁, C, hC, rfl⟩ := hA
  obtain ⟨r₂, hr₂, D, hD, rfl⟩ := hB
  let M : Matrix X (Fin (r₁ * r₂)) ℝ := Matrix.of fun x k ↦
    C x (finProdFinEquiv.symm k).1 * D x (finProdFinEquiv.symm k).2
  refine ⟨r₁ * r₂, Nat.mul_pos hr₁ hr₂, M, fun x k ↦ mul_nonneg (hC x _) (hD x _), ?_⟩
  ext x y
  simp only [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin r₁ × Fin r₂ ↦ (C x p.1 * D x p.2) * (C y p.1 * D y p.2)) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Finite entrywise products of completely positive matrices are completely positive. -/
theorem isCompletelyPositive_entrywise_prod {ι : Type*} (s : Finset ι)
    {F : ι → Matrix X X ℝ} (hF : ∀ i ∈ s, IsCompletelyPositive (F i)) :
    IsCompletelyPositive (Matrix.of fun x y ↦ ∏ i ∈ s, F i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCompletelyPositive_ones
  | @insert i s hi ih =>
    have hprod : (Matrix.of fun x y ↦ ∏ j ∈ insert i s, F j x y) =
        F i ⊙ Matrix.of fun x y ↦ ∏ j ∈ s, F j x y := by
      ext x y; simp [Finset.prod_insert hi, Matrix.hadamard_apply]
    rw [hprod]
    exact (hF i (Finset.mem_insert_self i s)).hadamard
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Principal submatrices (and reindexings) of completely positive matrices are completely
positive. -/
theorem IsCompletelyPositive.submatrix {A : Matrix X X ℝ} (hA : IsCompletelyPositive A)
    (e : Y → X) : IsCompletelyPositive (A.submatrix e e) := by
  rw [isCompletelyPositive_def] at hA ⊢
  obtain ⟨r, hr, B, hB, rfl⟩ := hA
  exact ⟨r, hr, B.submatrix e id, fun y j ↦ hB (e y) j, by ext y₁ y₂; simp [Matrix.mul_apply]⟩

/-- Restriction of a completely positive matrix to a subtype `{x : X // P x}` is completely
positive. -/
theorem IsCompletelyPositive.restrict {A : Matrix X X ℝ} (hA : IsCompletelyPositive A)
    (P : X → Prop) : IsCompletelyPositive (A.submatrix (Subtype.val : {x : X // P x} → X)
      Subtype.val) :=
  hA.submatrix Subtype.val

/-- Zero-padding extension of a completely positive matrix on `{x : X // P x}` to `X` is
completely positive. -/
theorem IsCompletelyPositive.extendZero {P : X → Prop} [DecidablePred P]
    {A : Matrix {x : X // P x} {x : X // P x} ℝ} (hA : IsCompletelyPositive A) :
    IsCompletelyPositive (Matrix.of fun x y ↦
      if hx : P x then if hy : P y then A ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0) := by
  rw [isCompletelyPositive_def] at hA ⊢
  obtain ⟨r, hr, B, hB, rfl⟩ := hA
  let B' : Matrix X (Fin r) ℝ := Matrix.of fun x j ↦ if hx : P x then B ⟨x, hx⟩ j else 0
  refine ⟨r, hr, B', fun x j ↦ ?_, ?_⟩
  · by_cases hx : P x
    · simp only [B', Matrix.of_apply, hx, ↓reduceDIte]; exact hB ⟨x, hx⟩ j
    · simp only [B', Matrix.of_apply, hx, ↓reduceDIte, le_rfl]
  · ext x y
    by_cases hx : P x <;> by_cases hy : P y <;> simp [B', hx, hy, Matrix.mul_apply]

/-- Block-diagonal sum of completely positive matrices is completely positive. -/
theorem IsCompletelyPositive.fromBlocks {A : Matrix X X ℝ} {B : Matrix Y Y ℝ}
    (hA : IsCompletelyPositive A) (hB : IsCompletelyPositive B) :
    IsCompletelyPositive (Matrix.fromBlocks A 0 0 B) := by
  rw [isCompletelyPositive_def] at hA hB ⊢
  obtain ⟨r₁, hr₁, C, hC, rfl⟩ := hA
  obtain ⟨r₂, hr₂, D, hD, rfl⟩ := hB
  let M : Matrix (X ⊕ Y) (Fin (r₁ + r₂)) ℝ := Matrix.of fun xy k ↦
    xy.elim (fun x ↦ (finSumFinEquiv.symm k).elim (C x) 0)
      (fun y ↦ (finSumFinEquiv.symm k).elim 0 (D y))
  refine ⟨r₁ + r₂, le_trans hr₁ (Nat.le_add_right r₁ r₂), M, fun xy k ↦ ?_, ?_⟩
  · cases xy <;> cases h : finSumFinEquiv.symm k <;> simp only [M, h, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    · exact hC _ _
    · exact le_rfl
    · exact le_rfl
    · exact hD _ _
  · ext u v
    have heq (x₁ x₂ : X ⊕ Y) : (M * Mᵀ) x₁ x₂ = ∑ s : Fin r₁ ⊕ Fin r₂,
        x₁.elim (fun x ↦ s.elim (C x) 0) (fun y ↦ s.elim 0 (D y)) *
        x₂.elim (fun x ↦ s.elim (C x) 0) (fun y ↦ s.elim 0 (D y)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply]
      exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ ↦ rfl
    rw [heq, Fintype.sum_sum_type]
    cases u <;> cases v <;> simp [Matrix.mul_apply]

end ClosureCP

/-! ### Topological closedness of the completely positive cone -/

section ClosednessCP

variable {X : Type*}

private def nonnegUnitSphere (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {u | (∀ x, 0 ≤ u x) ∧ ∑ x : X, u x ^ 2 = 1}

private lemma isCompact_nonnegUnitSphere [Fintype X] : IsCompact (nonnegUnitSphere X) := by
  have hsub : nonnegUnitSphere X ⊆ Set.univ.pi fun _ : X ↦ Icc (0 : ℝ) 1 := by
    intro u hu x _
    refine ⟨hu.1 x, ?_⟩
    have hle : u x ^ 2 ≤ ∑ y : X, u y ^ 2 :=
      Finset.single_le_sum (fun y _ ↦ sq_nonneg (u y)) (Finset.mem_univ x)
    nlinarith [hu.1 x, hu.2]
  have hclosed : IsClosed (nonnegUnitSphere X) := by
    have h1 : IsClosed {u : X → ℝ | ∀ x, 0 ≤ u x} := by
      rw [show {u : X → ℝ | ∀ x, 0 ≤ u x} = ⋂ x : X, {u : X → ℝ | 0 ≤ u x} by ext; simp]
      exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
    exact h1.inter (isClosed_eq (by fun_prop) continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private def rankOneMap (u : X → ℝ) : Matrix X X ℝ := Matrix.vecMulVec u u

private lemma continuous_rankOneMap : Continuous (rankOneMap (X := X)) :=
  continuous_matrix fun x y ↦ (continuous_apply x).mul (continuous_apply y)

private lemma mem_convexHull_rankOne_of_pos_trace [Fintype X] {A : Matrix X X ℝ}
    (hA : IsCompletelyPositive A) (htr : 0 < A.trace) :
    (A.trace)⁻¹ • A ∈ convexHull ℝ (rankOneMap '' nonnegUnitSphere X) := by
  rw [isCompletelyPositive_iff_sum_vecMulVec] at hA
  obtain ⟨n, v, hv, rfl⟩ := hA
  let s : Fin n → ℝ := fun k ↦ ∑ x : X, v k x ^ 2
  have hs_nn : ∀ k, 0 ≤ s k := fun k ↦ Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have htr_eq : (∑ k : Fin n, Matrix.vecMulVec (v k) (v k)).trace = ∑ k : Fin n, s k := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, s]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ (sq (v k x)).symm
  let t : Finset (Fin n) := Finset.univ.filter fun k ↦ s k ≠ 0
  have hsum_t : ∑ k ∈ t, s k = (∑ k : Fin n, Matrix.vecMulVec (v k) (v k)).trace := by
    rw [htr_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ s k ≠ 0) s]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ s k ≠ 0), s k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simpa using (Finset.mem_filter.mp hk).2
    rw [hzero, add_zero]
  let u : Fin n → (X → ℝ) := fun k x ↦ (Real.sqrt (s k))⁻¹ * v k x
  have hu_mem : ∀ k ∈ t, rankOneMap (u k) ∈ rankOneMap '' nonnegUnitSphere X := fun k hk ↦ by
    have hsk_pos : 0 < s k := lt_of_le_of_ne (hs_nn k) (Ne.symm (Finset.mem_filter.mp hk).2)
    refine ⟨u k, ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hv k x), ?_⟩, rfl⟩
    simp only [u, mul_pow, inv_pow, Real.sq_sqrt hsk_pos.le, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsk_pos.ne'
  have hsum_eq : ∑ k : Fin n, Matrix.vecMulVec (v k) (v k) =
      ∑ k ∈ t, s k • rankOneMap (u k) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ s k ≠ 0)
      (fun k ↦ Matrix.vecMulVec (v k) (v k))]
    have hvzero : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ s k ≠ 0),
        Matrix.vecMulVec (v k) (v k) = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have hsk0 : s k = 0 := by simpa using (Finset.mem_filter.mp hk).2
      have hv0 : ∀ x, v k x = 0 := fun x ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg (v k y)).mp hsk0 x
          (Finset.mem_univ x))
      ext x y; simp [Matrix.vecMulVec_apply, hv0]
    rw [hvzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsk_pos : 0 < s k := lt_of_le_of_ne (hs_nn k) (Ne.symm (Finset.mem_filter.mp hk).2)
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, rankOneMap, Matrix.vecMulVec_apply, u]
    calc v k x * v k y
          = s k * ((Real.sqrt (s k))⁻¹ * (Real.sqrt (s k))⁻¹) * (v k x * v k y) := by
            rw [← mul_inv, Real.mul_self_sqrt hsk_pos.le, mul_inv_cancel₀ hsk_pos.ne', one_mul]
      _ = s k * (((Real.sqrt (s k))⁻¹ * v k x) * ((Real.sqrt (s k))⁻¹ * v k y)) := by ring
  let T := (∑ k : Fin n, Matrix.vecMulVec (v k) (v k)).trace
  rw [hsum_eq, show (∑ k ∈ t, s k • rankOneMap (u k)).trace = T from by rw [← hsum_eq],
    show T⁻¹ • ∑ k ∈ t, s k • rankOneMap (u k) = ∑ k ∈ t, (s k / T) • rankOneMap (u k) from by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, div_eq_inv_mul]]
  exact (convex_convexHull ℝ (rankOneMap '' nonnegUnitSphere X)).sum_mem
    (fun k _ ↦ div_nonneg (hs_nn k) htr.le)
    (by rw [← Finset.sum_div, hsum_t, div_self htr.ne'])
    (fun k hk ↦ subset_convexHull ℝ _ (hu_mem k hk))

/-- The cone of completely positive matrices on a finite index type is closed in
`Matrix X X ℝ`. -/
theorem isClosed_isCompletelyPositive [Finite X] :
    IsClosed {A : Matrix X X ℝ | IsCompletelyPositive A} := by
  have := Fintype.ofFinite X
  rw [← closure_subset_iff_isClosed]
  intro A hA
  by_cases hA0 : A = 0
  · subst hA0; exact isCompletelyPositive_zero
  have hA_nonneg : ∀ x y, 0 ≤ A x y := fun x y ↦ by
    have hsub : {M : Matrix X X ℝ | IsCompletelyPositive M} ⊆ {M | 0 ≤ M x y} :=
      fun _ hM ↦ hM.nonneg x y
    exact (isClosed_le continuous_const (continuous_apply_apply x y)).closure_subset_iff.mpr hsub hA
  have hA_cs : ∀ x y, (A x y) ^ 2 ≤ A x x * A y y := fun x y ↦ by
    have hsub : {M : Matrix X X ℝ | IsCompletelyPositive M} ⊆
        {M | (M x y) ^ 2 ≤ M x x * M y y} :=
      fun _ hM ↦ hM.sq_le_mul_diag x y
    exact (isClosed_le ((continuous_apply_apply x y).pow 2)
      ((continuous_apply_apply x x).mul (continuous_apply_apply y y))).closure_subset_iff.mpr
      hsub hA
  have hA_tr : 0 < A.trace := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ hA_nonneg x x) ?_
    intro htr0
    have hdiag0 : ∀ x, A x x = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hA_nonneg y y).mp htr0.symm x (Finset.mem_univ x)
    apply hA0; ext x y
    exact sq_eq_zero_iff.mp (le_antisymm (by simpa [hdiag0] using hA_cs x y) (sq_nonneg _))
  let K : Set (Matrix X X ℝ) := rankOneMap '' nonnegUnitSphere X
  have hCH_closed : IsClosed (convexHull ℝ K) :=
    (_root_.IsCompact.convexHull (isCompact_nonnegUnitSphere.image continuous_rankOneMap)).isClosed
  let l : Filter (Matrix X X ℝ) := nhdsWithin A {M | IsCompletelyPositive M}
  have hl_ne : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hA
  have hl_tend : Filter.Tendsto id l (nhds A) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hcont_tr : Continuous (fun M : Matrix X X ℝ ↦ M.trace) :=
    continuous_finsetSum _ fun x _ ↦ continuous_apply_apply x x
  have hl_tr : Filter.Tendsto (fun M : Matrix X X ℝ ↦ M.trace) l (nhds A.trace) :=
    hcont_tr.continuousAt.tendsto.comp hl_tend
  have hl_ev_hull : ∀ᶠ M in l, (M.trace)⁻¹ • M ∈ convexHull ℝ K :=
    ((eventually_mem_nhdsWithin : ∀ᶠ M in l, IsCompletelyPositive M).and
      (hl_tr.eventually (Ioi_mem_nhds hA_tr))).mono fun _ ⟨hMcp, hMtr⟩ ↦
        mem_convexHull_rankOne_of_pos_trace hMcp hMtr
  have hnorm_mem : (A.trace)⁻¹ • A ∈ convexHull ℝ K :=
    hCH_closed.mem_of_tendsto ((hl_tr.inv₀ hA_tr.ne').smul hl_tend) hl_ev_hull
  have hHull_sub : convexHull ℝ K ⊆ {M : Matrix X X ℝ | IsCompletelyPositive M} :=
    convexHull_min (by rintro _ ⟨u, hu, rfl⟩; exact isCompletelyPositive_vecMulVec hu.1)
      convex_isCompletelyPositive
  simpa [smul_inv_smul₀ hA_tr.ne'] using (hHull_sub hnorm_mem).smul hA_tr.le

end ClosednessCP

/-! ### Berman–Shaked–Monderer exponential theorem -/

section BSMTheorem230

variable {X : Type*}

private lemma integral_exp_sub_sq_mul_gaussianReal (a b : ℝ) :
    Real.exp (a * b) =
      ∫ g : ℝ, Real.exp (a * g - a ^ 2 / 2) * Real.exp (b * g - b ^ 2 / 2)
        ∂gaussianReal 0 1 := by
  have hmul : ∀ g : ℝ, Real.exp (a * g - a ^ 2 / 2) * Real.exp (b * g - b ^ 2 / 2) =
      Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.exp ((a + b) * g) := fun g ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp_rw [hmul, MeasureTheory.integral_const_mul]
  have hmgf : ∫ g : ℝ, Real.exp ((a + b) * g) ∂gaussianReal 0 1 = Real.exp ((a + b) ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (a + b)
  rw [hmgf, ← Real.exp_add]; congr 1; ring

private lemma gaussian_integrand_integrable (a b : ℝ) :
    Integrable (fun g : ℝ ↦
      gaussianPDFReal 0 1 g * (Real.exp (a * g - a ^ 2 / 2) * Real.exp (b * g - b ^ 2 / 2))) := by
  have heq : (fun g : ℝ ↦ gaussianPDFReal 0 1 g *
        (Real.exp (a * g - a ^ 2 / 2) * Real.exp (b * g - b ^ 2 / 2))) =
      fun g : ℝ ↦ ((√(2 * Real.pi))⁻¹ * Real.exp (a * b)) *
        Real.exp (-(1 / 2 : ℝ) * (g - (a + b)) ^ 2) := by
    ext g
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [heq]
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right
    (a + b)).const_mul _

private lemma riemann_left_sum_approx {f : ℝ → ℝ} (hf : Continuous f) {a b ε : ℝ}
    (hab : a < b) (hε : 0 < ε) :
    ∃ (δ : ℝ), 0 < δ ∧ ∀ (N : ℕ), 0 < N → (b - a) / N < δ →
      |((b - a) / N) * ∑ k : Fin N, f (a + k * ((b - a) / N)) - ∫ x in a..b, f x| ≤
        (b - a) * ε := by
  have huc : UniformContinuousOn f (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  refine ⟨δ, hδ_pos, fun N hN hstep ↦ ?_⟩
  let h : ℝ := (b - a) / N
  let pt : ℕ → ℝ := fun k ↦ a + k * h
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hpt_N : pt N = b := by simp only [pt, h]; field_simp; ring
  have hdiff : ∀ k : ℕ, pt (k + 1) - pt k = h := fun k ↦ by
    simp only [pt, Nat.cast_add, Nat.cast_one]; ring
  have hsplit : ∫ x in a..b, f x = ∑ k : Fin N, ∫ x in pt k..pt (k + 1), f x := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in pt k..pt (k + 1), f x) N]
    symm
    exact (intervalIntegral.sum_integral_adjacent_intervals (a := pt) (n := N) (f := f)
      (μ := volume) fun k _ ↦ hf.intervalIntegrable _ _).trans (by simp [pt, hpt_N])
  have hconst : ∀ k : Fin N, h * f (pt k) = ∫ _ in pt k..pt (k + 1), f (pt k) := fun k ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul, hdiff]
  change |h * ∑ k : Fin N, f (pt k) - ∫ x in a..b, f x| ≤ (b - a) * ε
  rw [hsplit, Finset.mul_sum]
  simp_rw [hconst]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      |∫ x in pt k..pt (k + 1), (f (pt k) - f x)| ≤ h * ε := fun k _ ↦ by
    have hle : pt k ≤ pt (k + 1) := by linarith [hdiff k]
    have hNh : (N : ℝ) * h = b - a := by simp only [h]; field_simp
    have hbound : ∀ x ∈ Icc (pt k) (pt (k + 1)), |f (pt k) - f x| ≤ ε := fun x hx ↦ by
      have hk_mem : pt k ∈ Icc a b := ⟨by
        simp only [pt]; linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le], by
        have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.isLt.le) hh_pos.le
        simp only [pt]; linarith⟩
      have hx_mem : x ∈ Icc a b := ⟨hk_mem.1.trans hx.1, hx.2.trans (by
        have := mul_le_mul_of_nonneg_right (show ((k : ℕ) + 1 : ℝ) ≤ N by exact_mod_cast k.isLt)
          hh_pos.le
        simp only [pt, Nat.cast_add, Nat.cast_one]; linarith)⟩
      have hdist : dist (pt k) x < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1), neg_sub]
        exact lt_of_le_of_lt (by linarith [hx.2, hdiff k]) hstep
      exact (hδ (pt k) hk_mem x hx_mem hdist).le
    calc |∫ x in pt k..pt (k + 1), (f (pt k) - f x)|
          ≤ ∫ x in pt k..pt (k + 1), |f (pt k) - f x| := by
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := fun x ↦ f (pt k) - f x) hle
      _ ≤ ∫ _ in pt k..pt (k + 1), ε := intervalIntegral.integral_mono_on hle
            ((continuous_const.sub hf).abs.intervalIntegrable _ _) intervalIntegrable_const hbound
      _ = h * ε := by rw [intervalIntegral.integral_const, smul_eq_mul, hdiff]
  calc ∑ k : Fin N, |∫ x in pt k..pt (k + 1), (f (pt k) - f x)|
        ≤ ∑ _k : Fin N, h * ε := Finset.sum_le_sum hterm
    _ = (b - a) * ε := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, h]; field_simp

private lemma exists_cp_approx_rankOne_exp [Finite X] (w : X → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Matrix X X ℝ, IsCompletelyPositive C ∧
      ∀ x y, |C x y - Real.exp (w x * w y)| < ε := by
  have := Fintype.ofFinite X
  by_cases hX : IsEmpty X
  · refine ⟨0, isCompletelyPositive_zero, fun x ↦ False.elim (hX.false x)⟩
  have hne : (Finset.univ : Finset (X × X)).Nonempty := by
    obtain ⟨x⟩ := not_isEmpty_iff.mp hX; exact ⟨(x, x), Finset.mem_univ _⟩
  let h : X → X → ℝ → ℝ := fun x y g ↦
    gaussianPDFReal 0 1 g * (Real.exp (w x * g - w x ^ 2 / 2) * Real.exp (w y * g - w y ^ 2 / 2))
  have hint_eq : ∀ x y, ∫ g : ℝ, h x y g = Real.exp (w x * w y) := fun x y ↦ by
    rw [integral_exp_sub_sq_mul_gaussianReal,
      integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero]; rfl
  have htrunc : ∀ p : X × X, ∃ M₀ : ℝ, ∀ M ≥ M₀,
      |(∫ g in (-M)..M, h p.1 p.2 g) - Real.exp (w p.1 * w p.2)| < ε / 2 := fun p ↦ by
    have htend : Filter.Tendsto (fun M : ℝ ↦ ∫ g in (-M)..M, h p.1 p.2 g)
        Filter.atTop (nhds (Real.exp (w p.1 * w p.2))) :=
      (hint_eq p.1 p.2) ▸ intervalIntegral_tendsto_integral
        (gaussian_integrand_integrable (w p.1) (w p.2))
        Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htend) (ε / 2) (by positivity)
    exact ⟨M₀, fun M hM ↦ by simpa [Real.dist_eq] using hM₀ M hM⟩
  let Mfn : X × X → ℝ := fun p ↦ Classical.choose (htrunc p)
  let M : ℝ := max 1 (Finset.univ.sup' hne Mfn)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_err : ∀ x y, |(∫ g in (-M)..M, h x y g) - Real.exp (w x * w y)| < ε / 2 := fun x y ↦
    Classical.choose_spec (htrunc (x, y)) M
      ((Finset.le_sup' Mfn (Finset.mem_univ (x, y))).trans (le_max_right _ _))
  have hcont : ∀ x y, Continuous (h x y) := fun x y ↦ by simp only [h, gaussianPDFReal]; fun_prop
  have hriem : ∀ p : X × X, ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ), 0 < N → (2 * M) / N < δ →
      |((2 * M) / N) * ∑ k : Fin N, h p.1 p.2 (-M + k * ((2 * M) / N)) -
          (∫ g in (-M)..M, h p.1 p.2 g)| ≤ (2 * M) * (ε / (8 * M)) := fun p ↦ by
    simpa [sub_neg_eq_add, two_mul] using
      riemann_left_sum_approx (hcont p.1 p.2) (by linarith : -M < M) (by positivity)
  let δfn : X × X → ℝ := fun p ↦ Classical.choose (hriem p)
  let δ : ℝ := Finset.univ.inf' hne δfn
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun p _ ↦ (Classical.choose_spec (hriem p)).1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * M / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_step : (2 * M) / N < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
    (mul_comm δ (N : ℝ) ▸ (div_lt_iff₀ hδ_pos).mp
      (lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ N₀)))
  let t : Fin N → ℝ := fun k ↦ -M + k * ((2 * M) / N)
  let C : Matrix X X ℝ := ∑ k : Fin N, ((2 * M / N) * gaussianPDFReal 0 1 (t k)) •
    Matrix.vecMulVec (fun x ↦ Real.exp (w x * t k - w x ^ 2 / 2))
      (fun x ↦ Real.exp (w x * t k - w x ^ 2 / 2))
  refine ⟨C, isCompletelyPositive_sum Finset.univ fun k _ ↦
      (isCompletelyPositive_vecMulVec fun x ↦ (Real.exp_pos _).le).smul
        (mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _))
          (gaussianPDFReal_nonneg 0 1 (t k))), fun x y ↦ ?_⟩
  have hCxy : C x y = ((2 * M) / N) * ∑ k : Fin N, h x y (t k) := by
    simp only [C, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Finset.mul_sum, h]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hriem_xy := (Classical.choose_spec (hriem (x, y))).2 N hN_pos
    (lt_of_lt_of_le hN_step (Finset.inf'_le δfn (Finset.mem_univ (x, y))))
  have hbound1 : |C x y - ∫ g in (-M)..M, h x y g| ≤ ε / 4 := by
    have hmul : (2 * M) * (ε / (8 * M)) = ε / 4 := by field_simp; ring
    simpa [hCxy, t, hmul] using hriem_xy
  calc |C x y - Real.exp (w x * w y)|
        ≤ |C x y - ∫ g in (-M)..M, h x y g| +
            |(∫ g in (-M)..M, h x y g) - Real.exp (w x * w y)| := abs_sub_le _ _ _
    _ < ε / 4 + ε / 2 := add_lt_add_of_le_of_lt hbound1 (hM_err x y)
    _ < ε := by linarith

/-- Entrywise exponential of a real rank-1 outer product `w wᵀ` is completely positive. -/
theorem exp_rankOne_isCompletelyPositive [Finite X] (w : X → ℝ) :
    IsCompletelyPositive (Matrix.of fun x y ↦ Real.exp (w x * w y)) := by
  let C : ℕ → Matrix X X ℝ := fun n ↦
    Classical.choose (exists_cp_approx_rankOne_exp w (show (0 : ℝ) < 1 / (n + 1) by positivity))
  have hC_tend : Filter.Tendsto C Filter.atTop
      (nhds (Matrix.of fun x y ↦ Real.exp (w x * w y))) := by
    refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ Metric.tendsto_atTop.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := (Classical.choose_spec (exists_cp_approx_rankOne_exp w
      (show (0 : ℝ) < 1 / (n + 1) by positivity))).2 x y
    have hle : (1 : ℝ) / (n + 1) ≤ 1 / (N + 1) := by gcongr
    rw [Real.dist_eq]; exact hlt.trans (hle.trans_lt hN)
  exact isClosed_isCompletelyPositive.mem_of_tendsto hC_tend
    (Filter.Eventually.of_forall fun n ↦ (Classical.choose_spec
      (exists_cp_approx_rankOne_exp w (show (0 : ℝ) < 1 / (n + 1) by positivity))).1)

/-- **Berman–Shaked–Monderer entrywise exponential theorem**: if `A : Matrix X X ℝ` on a finite
index type is positive semidefinite, then its entrywise exponential `Matrix.of (fun x y ↦
Real.exp (A x y))` is completely positive. -/
theorem posSemidef_exp_hadamard_isCompletelyPositive [Finite X] {A : Matrix X X ℝ}
    (hA : A.PosSemidef) :
    IsCompletelyPositive (Matrix.of fun x y ↦ Real.exp (A x y)) := by
  classical
  have := Fintype.ofFinite X
  let hHerm : A.IsHermitian := hA.isHermitian
  let U : Matrix X X ℝ := hHerm.eigenvectorUnitary
  let d : X → ℝ := hHerm.eigenvalues
  have hspec : A = U * Matrix.diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hHerm.spectral_theorem
  let w : X → X → ℝ := fun k x ↦ Real.sqrt (d k) * U x k
  have hA_eq : ∀ x y, A x y = ∑ k : X, w k x * w k y := fun x y ↦ by
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, w]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (∑ i, U x i * Matrix.diagonal d i k) = U x k * d k := by
      rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [Matrix.diagonal_apply_ne _ hi])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
      simp [Matrix.diagonal_apply_eq]
    rw [hmul]
    calc U x k * d k * U y k
          = (Real.sqrt (d k) * Real.sqrt (d k)) * (U x k * U y k) := by
            rw [Real.mul_self_sqrt (hA.eigenvalues_nonneg k)]; ring
      _ = Real.sqrt (d k) * U x k * (Real.sqrt (d k) * U y k) := by ring
  rw [show (Matrix.of fun x y ↦ Real.exp (A x y)) =
      Matrix.of fun x y ↦ ∏ k : X, Real.exp (w k x * w k y) from
    Matrix.ext fun x y ↦ by simp only [Matrix.of_apply, hA_eq x y, Real.exp_sum]]
  exact isCompletelyPositive_entrywise_prod Finset.univ fun k _ ↦
    exp_rankOne_isCompletelyPositive (w k)

end BSMTheorem230

/-! ### Distortion examples and all-ones shift counterexample (Appendix E) -/

section AppendixE

variable {X E : Type*}

/-- For any finite collection of vectors `f : X → E` in a real inner product space and `0 ≤ lam`,
the matrix `Matrix.of (fun x y ↦ Real.exp (-lam * ‖f x - f y‖ ^ 2))` is completely positive. -/
theorem expEntryMatrix_sqDist_isCompletelyPositive [Finite X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : X → E) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsCompletelyPositive (Matrix.of fun x y ↦ Real.exp (-lam * ‖f x - f y‖ ^ 2)) := by
  have := Fintype.ofFinite X
  let G : Matrix X X ℝ := Matrix.of fun x y ↦ 2 * lam * ⟪f x, f y⟫
  have hG_herm : G.IsHermitian := by ext x y; simp [G, real_inner_comm]
  have hG_psd : G.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hG_herm fun c ↦ ?_
    have hid : star c ⬝ᵥ (G *ᵥ c) = 2 * lam * ‖∑ x : X, c x • f x‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, G, Matrix.of_apply, Finset.mul_sum]
      calc ∑ x : X, ∑ y : X, c x * (2 * lam * ⟪f x, f y⟫ * c y)
            = 2 * lam * ∑ x : X, ∑ y : X, ⟪c x • f x, c y • f y⟫ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [real_inner_smul_left, real_inner_smul_right]; ring
        _ = 2 * lam * ⟪∑ x : X, c x • f x, ∑ y : X, c y • f y⟫ := by
              rw [sum_inner]; congr 1
              exact Finset.sum_congr rfl fun x _ ↦ (inner_sum _ _ _).symm
        _ = 2 * lam * ‖∑ x : X, c x • f x‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
    rw [hid]; positivity
  have hexpG := posSemidef_exp_hadamard_isCompletelyPositive hG_psd
  let φ : X → ℝ := fun x ↦ Real.exp (-lam * ‖f x‖ ^ 2)
  have heq : (Matrix.of fun x y ↦ Real.exp (-lam * ‖f x - f y‖ ^ 2)) =
      Matrix.of fun x y ↦ φ x * (Matrix.of fun a b ↦ Real.exp (G a b)) x y * φ y := by
    ext x y; simp only [Matrix.of_apply, φ, G]
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]; congr 1; ring
  rw [heq]
  exact hexpG.mul_left_right_diag_entrywise fun x ↦ (Real.exp_pos _).le

/-- `expEntryMatrix` form of the squared Euclidean distance CP theorem in an inner product
space. -/
theorem expEntryMatrix_sqDist_ennreal_isCompletelyPositive [Finite X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : X → E) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsCompletelyPositive (expEntryMatrix (fun x y ↦ ENNReal.ofReal (‖f x - f y‖ ^ 2)) lam) := by
  rw [show expEntryMatrix (fun x y ↦ ENNReal.ofReal (‖f x - f y‖ ^ 2)) lam =
      Matrix.of fun x y ↦ Real.exp (-lam * ‖f x - f y‖ ^ 2) from
    Matrix.ext fun x y ↦ expEntryMatrix_ofReal_eq (fun _ _ ↦ sq_nonneg _) lam x y]
  exact expEntryMatrix_sqDist_isCompletelyPositive f hlam

/-- Squared distance on `ℝ` induces a completely positive exponential matrix for `0 ≤ lam`. -/
theorem expEntryMatrix_real_sqDist_isCompletelyPositive [Finite X] (f : X → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    IsCompletelyPositive (Matrix.of fun x y ↦ Real.exp (-lam * (f x - f y) ^ 2)) := by
  simpa [Real.norm_eq_abs, sq_abs] using expEntryMatrix_sqDist_isCompletelyPositive f hlam

/-- `expEntryMatrix` form of the real squared-distance CP theorem. -/
theorem expEntryMatrix_real_sqDist_ennreal_isCompletelyPositive [Finite X] (f : X → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    IsCompletelyPositive (expEntryMatrix (fun x y ↦ ENNReal.ofReal ((f x - f y) ^ 2)) lam) := by
  rw [show expEntryMatrix (fun x y ↦ ENNReal.ofReal ((f x - f y) ^ 2)) lam =
      Matrix.of fun x y ↦ Real.exp (-lam * (f x - f y) ^ 2) from
    Matrix.ext fun x y ↦ expEntryMatrix_ofReal_eq (fun _ _ ↦ sq_nonneg _) lam x y]
  exact expEntryMatrix_real_sqDist_isCompletelyPositive f hlam

/-- Counterexample to the decomposition `-D_mat = A + c 1ᵀ 1` with `A` positive semidefinite
on the 3-point set `{0, 1, 10} ⊂ ℝ` under squared distance. -/
theorem errata_app_sufficient_sqDist_shift_counterexample :
    let pts : Fin 3 → ℝ := ![0, 1, 10]
    let D_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (pts i - pts j) ^ 2
    ¬ ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ),
      A.PosSemidef ∧ -D_mat = A + c • Matrix.of fun _ _ ↦ 1 := by
  intro pts D_mat ⟨A, c, hA_psd, hEq⟩
  let ξ : Fin 3 → ℝ := ![9, -10, 1]
  let t : ℝ := 1 / (|364 + 9 * c| + 1)
  have ht_pos : 0 < t := by positivity
  let v : Fin 3 → ℝ := ξ + t • fun _ ↦ 1
  have hpts : pts 0 = 0 ∧ pts 1 = 1 ∧ pts 2 = 10 := by norm_num [pts]
  have hξ : ξ 0 = 9 ∧ ξ 1 = -10 ∧ ξ 2 = 1 := by norm_num [ξ]
  have hquad : star v ⬝ᵥ (A *ᵥ v) = -540 * t - (364 + 9 * c) * t ^ 2 := by
    rw [eq_sub_of_add_eq hEq.symm]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, D_mat, v, Pi.add_apply, Pi.smul_apply,
      Fin.sum_univ_three, Fin.isValue, hpts.1, hpts.2.1, hpts.2.2, hξ.1, hξ.2.1, hξ.2.2]
    ring
  have hbound : |(364 + 9 * c) * t| < 1 := by
    rw [abs_mul, abs_of_pos ht_pos,
      show |364 + 9 * c| * t = |364 + 9 * c| / (|364 + 9 * c| + 1) by simp only [t, mul_one_div]]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  have hle : -(364 + 9 * c) * t < 1 := by linarith [(abs_lt.mp hbound).1]
  have hneg : star v ⬝ᵥ (A *ᵥ v) < 0 := by
    rw [hquad, show -540 * t - (364 + 9 * c) * t ^ 2 = (-540 - (364 + 9 * c) * t) * t by ring]
    exact mul_neg_of_neg_of_pos (by linarith) ht_pos
  exact hneg.not_ge (hA_psd.dotProduct_mulVec_nonneg v)

/-- The exponential matrix `expEntryMatrix` induced by Hamming distortion on a finite alphabet
`X` is completely positive for every `0 ≤ lam`. -/
theorem expEntryMatrix_hamming_isCompletelyPositive [Finite X] [DecidableEq X]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsCompletelyPositive
      (expEntryMatrix (fun x y ↦ ENNReal.ofReal (hammingDistortion X x y)) lam) := by
  have := Fintype.ofFinite X
  let a : ℝ := Real.exp (-lam)
  have ha_nonneg : 0 ≤ a := (Real.exp_pos _).le
  have h1a_nonneg : 0 ≤ 1 - a := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlam))
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let B : Matrix X (Fin (Fintype.card X + 1)) ℝ := Matrix.of fun x j ↦
    Fin.cases (Real.sqrt a) (fun k ↦ if e x = k then Real.sqrt (1 - a) else 0) j
  rw [isCompletelyPositive_def]
  refine ⟨Fintype.card X + 1, Nat.le_add_left 1 _, B, fun x j ↦ ?_, ?_⟩
  · refine Fin.cases (Real.sqrt_nonneg a) (fun k ↦ ?_) j
    simp only [B, Matrix.of_apply, Fin.cases_succ]
    split_ifs <;> [exact Real.sqrt_nonneg (1 - a); exact le_rfl]
  · ext x y
    rw [expEntryMatrix_ofReal_eq (hammingDistortion_nonneg X) lam x y]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Real.mul_self_sqrt ha_nonneg]
    have htail : (∑ k : Fin (Fintype.card X),
        (if e x = k then Real.sqrt (1 - a) else 0) *
          (if e y = k then Real.sqrt (1 - a) else 0)) =
        if x = y then 1 - a else 0 := by
      rw [Finset.sum_eq_single (e x)]
      · by_cases hxy : x = y
        · subst hxy; simp [Real.mul_self_sqrt h1a_nonneg]
        · simp [hxy, show e y ≠ e x from fun h ↦ hxy (e.injective h.symm)]
      · intro k _ hkx; simp [Ne.symm hkx]
      · intro hx; exact False.elim (hx (Finset.mem_univ (e x)))
    rw [htail]
    by_cases hxy : x = y
    · subst hxy; simp [hammingDistortion_self]
    · simp [hxy, a]

end AppendixE

end Papers.arxiv_2601_16461
