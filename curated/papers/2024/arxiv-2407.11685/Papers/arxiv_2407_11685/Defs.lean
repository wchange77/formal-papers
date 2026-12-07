module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, "Deconvolution with a
   Box", arXiv:2407.11685, https://arxiv.org/abs/2407.11685. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Box Convolution Operators, Signal Norms, and Support Restrictions

Defines the regular ("valid") box convolution matrix `regularBoxMatrix n k`, the circular box
convolution matrix `circularBoxMatrix n k`, the $\ell_1$ and $\ell_0$ signal functionals, and
coordinate support restriction maps on $\mathbb{R}^n$, together with evaluation and norm-splitting
lemmas.

## Main declarations

- `Papers.arxiv_2407_11685.regularBoxMatrix`: $(n - k + 1) \times n$ matrix computing sums of
  $k$ consecutive entries without zero padding.
- `Papers.arxiv_2407_11685.circularBoxMatrix`: $n \times n$ circulant matrix computing cyclic
  sums of $k$ consecutive entries.
- `Papers.arxiv_2407_11685.l1Norm`: $\ell_1$-norm $\|x\|_1 = \sum_i |x_i|$ on
  $\mathrm{Fin}\,n \to \mathbb{R}$, bridged to `WithLp 1`.
- `Papers.arxiv_2407_11685.l0Norm`: $\ell_0$ support cardinality $|\mathrm{supp}(x)|$.
- `Papers.arxiv_2407_11685.restrictToSet`: coordinate restriction $x_S$ supported on $S$.

## Source correspondence

- `box2.tex` (`arXiv:2407.11685`), lines 65–95 and 146–150:
  definitions of $\mathrm{supp}(x)$, matrices $A$ and $B$, support restriction $x_S$, and the
  $\ell_1$ decomposition $\|w\|_1 = \|w_S\|_1 + \|w_{\bar{S}}\|_1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11685

open scoped BigOperators Matrix

/-- The $(n - k + 1) \times n$ matrix $A$ for the "valid" part (without zero padding) of regular
discrete convolution with a box of width $k$ on signals of length $n$. Entry $(i, j)$ is $1$ when
$i \le j < i + k$ and $0$ otherwise. -/
def regularBoxMatrix (n k : ℕ) : Matrix (Fin (n - k + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val ≤ j.val ∧ j.val < i.val + k then 1 else 0

/-- The $n \times n$ matrix $B$ for circular discrete convolution with a box of width $k$ on
signals of length $n$. Entry $(i, j)$ is $1$ when $(j + n - i) \bmod n < k$ and $0$ otherwise. -/
def circularBoxMatrix (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (j.val + n - i.val) % n < k then 1 else 0

/-- The $\ell_1$-norm $\|x\|_1 = \sum_{i} |x_i|$ of a discrete signal $x : \mathrm{Fin}\,n \to
\mathbb{R}$. -/
def l1Norm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |x i|

/-- The $\ell_0$ support size $|\mathrm{supp}(x)|$ of a discrete signal $x : \mathrm{Fin}\,n \to
\mathbb{R}$. -/
noncomputable def l0Norm {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  (Function.support x).ncard

/-- Coordinate restriction $x_S$ of a signal $x : \mathrm{Fin}\,n \to \mathbb{R}$ to a subset
$S \subseteq \mathrm{Fin}\,n$, equal to $x_i$ for $i \in S$ and $0$ otherwise. -/
noncomputable def restrictToSet {n : ℕ} (S : Set (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact fun i ↦ if i ∈ S then x i else 0

/-- Computable coordinate restriction $x_S$ of a signal $x : \mathrm{Fin}\,n \to \mathbb{R}$ to a
`Finset (Fin n)`. -/
def restrictToFinset {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then x i else 0

/-- Evaluation of entries of `regularBoxMatrix`. -/
@[simp]
theorem regularBoxMatrix_apply (n k : ℕ) (i : Fin (n - k + 1)) (j : Fin n) :
    regularBoxMatrix n k i j = if i.val ≤ j.val ∧ j.val < i.val + k then 1 else 0 := by
  rfl

/-- Evaluation of entries of `circularBoxMatrix`. -/
@[simp]
theorem circularBoxMatrix_apply (n k : ℕ) (i j : Fin n) :
    circularBoxMatrix n k i j = if (j.val + n - i.val) % n < k then 1 else 0 := by
  rfl

/-- Unfolding lemma for `l1Norm`. -/
theorem l1Norm_def {n : ℕ} (x : Fin n → ℝ) :
    l1Norm x = ∑ i : Fin n, |x i| := by
  rfl

/-- Unfolding lemma for `l0Norm`. -/
theorem l0Norm_def {n : ℕ} (x : Fin n → ℝ) :
    l0Norm x = (Function.support x).ncard := by
  rfl

/-- `l1Norm x` coincides with the canonical norm on `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
theorem l1Norm_eq_piLp_norm {n : ℕ} (x : Fin n → ℝ) :
    l1Norm x = ‖WithLp.toLp 1 x‖ := by
  rw [PiLp.norm_eq_of_L1]
  rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `l1Norm` of the zero signal is `0`. -/
@[simp]
theorem l1Norm_zero (n : ℕ) : l1Norm (0 : Fin n → ℝ) = 0 := by
  simp [l1Norm]

/-- `l1Norm` is invariant under negation. -/
@[simp]
theorem l1Norm_neg {n : ℕ} (x : Fin n → ℝ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm]

/-- `l1Norm x = 0` if and only if `x = 0`. -/
@[simp]
theorem l1Norm_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : l1Norm x = 0 ↔ x = 0 := by
  simp [l1Norm, Finset.sum_eq_zero_iff_of_nonneg, funext_iff]

/-- `l0Norm` of the zero signal is `0`. -/
@[simp]
theorem l0Norm_zero (n : ℕ) : l0Norm (0 : Fin n → ℝ) = 0 := by
  simp [l0Norm]

/-- `l0Norm` equals the cardinality of the filtered nonzero indices. -/
theorem l0Norm_eq_card_filter {n : ℕ} (x : Fin n → ℝ) [DecidablePred (fun i ↦ x i ≠ 0)] :
    l0Norm x = (Finset.univ.filter fun i ↦ x i ≠ 0).card := by
  rw [l0Norm, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [Function.mem_support]

/-- `restrictToSet` on a coerced `Finset` agrees definitionally with `restrictToFinset`. -/
@[simp]
theorem restrictToSet_coe_finset {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    restrictToSet (S : Set (Fin n)) x = restrictToFinset S x := by
  ext i
  classical
  simp [restrictToSet, restrictToFinset]

/-- Evaluation of `restrictToFinset` inside `S`. -/
@[simp]
theorem restrictToFinset_apply_of_mem {n : ℕ} {S : Finset (Fin n)} {x : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ S) : restrictToFinset S x i = x i := by
  simp [restrictToFinset, hi]

/-- Evaluation of `restrictToFinset` outside `S`. -/
@[simp]
theorem restrictToFinset_apply_of_notMem {n : ℕ} {S : Finset (Fin n)} {x : Fin n → ℝ} {i : Fin n}
    (hi : i ∉ S) : restrictToFinset S x i = 0 := by
  simp [restrictToFinset, hi]

/-- Evaluation of `restrictToSet` inside `S`. -/
@[simp]
theorem restrictToSet_apply_of_mem {n : ℕ} {S : Set (Fin n)} {x : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ S) : restrictToSet S x i = x i := by
  classical
  change (if i ∈ S then x i else 0) = x i
  simp [hi]

/-- Evaluation of `restrictToSet` outside `S`. -/
@[simp]
theorem restrictToSet_apply_of_notMem {n : ℕ} {S : Set (Fin n)} {x : Fin n → ℝ} {i : Fin n}
    (hi : i ∉ S) : restrictToSet S x i = 0 := by
  classical
  change (if i ∈ S then x i else 0) = 0
  simp [hi]

/-- The $\ell_1$-norm of $x_S$ equals $\sum_{i \in S} |x_i|$. -/
theorem l1Norm_restrictToFinset {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    l1Norm (restrictToFinset S x) = ∑ i ∈ S, |x i| := by
  rw [l1Norm, ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [hi]
  · intro i _ hi
    simp [hi]

/-- The $\ell_1$-norm of $x_{\bar{S}}$ equals $\sum_{i \in S^c} |x_i|$. -/
theorem l1Norm_restrictToSet_compl {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    l1Norm (restrictToSet (S : Set (Fin n))ᶜ x) = ∑ i ∈ Sᶜ, |x i| := by
  rw [l1Norm, ← Finset.sum_subset (Finset.subset_univ Sᶜ)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ∈ (S : Set (Fin n))ᶜ := by simpa using hi
    simp [hi']
  · intro i _ hi
    have hi' : i ∉ (S : Set (Fin n))ᶜ := by simpa using hi
    simp [hi']

/-- Decomposition $\|w\|_1 = \|w_S\|_1 + \|w_{\bar{S}}\|_1$ for any
$S \subseteq \mathrm{Fin}\,n$. -/
theorem l1Norm_eq_add_compl {n : ℕ} (S : Finset (Fin n)) (w : Fin n → ℝ) :
    l1Norm w =
      l1Norm (restrictToSet (S : Set (Fin n)) w) +
        l1Norm (restrictToSet (S : Set (Fin n))ᶜ w) := by
  rw [restrictToSet_coe_finset, l1Norm_restrictToFinset, l1Norm_restrictToSet_compl, l1Norm]
  exact (Finset.sum_add_sum_compl S (fun i ↦ |w i|)).symm

/-- Reverse triangle inequality for `l1Norm`: $\|x + z\|_1 \ge \|x\|_1 - \|z\|_1$. -/
theorem l1Norm_add_ge_sub {n : ℕ} (x z : Fin n → ℝ) :
    l1Norm x - l1Norm z ≤ l1Norm (x + z) := by
  have h : l1Norm x ≤ l1Norm (x + z) + l1Norm z := by
    calc
      l1Norm x = ∑ i : Fin n, |(x i + z i) - z i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring_nf
      _ ≤ ∑ i : Fin n, (|x i + z i| + |z i|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact abs_sub (x i + z i) (z i)
      _ = l1Norm (x + z) + l1Norm z := by
        simp [l1Norm, Finset.sum_add_distrib]
  linarith

/-- For $1 \le k \le n$, `regularBoxMatrix n k` consists of the first $n - k + 1$ rows of
`circularBoxMatrix n k`. -/
theorem regularBoxMatrix_eq_circularBoxMatrix_castLE {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin (n - k + 1)) (j : Fin n) :
    regularBoxMatrix n k i j = circularBoxMatrix n k (Fin.castLE (by omega) i) j := by
  simp only [regularBoxMatrix_apply, circularBoxMatrix_apply, Fin.val_castLE]
  congr 1
  refine propext ⟨fun ⟨hij, hjk⟩ ↦ ?_, fun hmod ↦ ?_⟩
  · have hsub : j.val + n - i.val = n + (j.val - i.val) := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases hij : i.val ≤ j.val
    · have hsub : j.val + n - i.val = n + (j.val - i.val) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · have hlt : j.val + n - i.val < n := by omega
      rw [Nat.mod_eq_of_lt hlt] at hmod
      omega

/-- `circularBoxMatrix n k` coincides with Mathlib's `Matrix.circulant` on `Fin n` when
`[NeZero n]`. -/
theorem circularBoxMatrix_eq_circulant (n k : ℕ) [NeZero n] :
    circularBoxMatrix n k = Matrix.circulant (fun d : Fin n ↦ if ((-d).val < k) then 1 else 0) := by
  ext i j
  simp only [circularBoxMatrix_apply, Matrix.circulant_apply, neg_sub, Fin.val_sub]
  have hsub : n - i.val + j.val = j.val + n - i.val := by omega
  rw [hsub]

/-- Action of `regularBoxMatrix n k` on a signal $x$ as a sum of $k$ consecutive entries. -/
theorem regularBoxMatrix_mulVec_eq_sum_fin {n k : ℕ} (hkn : k ≤ n) (x : Fin n → ℝ)
    (i : Fin (n - k + 1)) :
    (regularBoxMatrix n k *ᵥ x) i = ∑ r : Fin k, x ⟨i.val + r.val, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, regularBoxMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun j hj ↦ (⟨j.val - i.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega⟩ : Fin k)) ?_ ?_ ?_ ?_
  · intro j _
    simp
  · intro j₁ hj₁ j₂ hj₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have hval := congrArg Fin.val hEq
    dsimp only at hval
    ext
    omega
  · intro r _
    refine ⟨⟨i.val + r.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · ext
      simp
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    congr 1
    ext
    dsimp
    omega

/-- Action of `circularBoxMatrix n k` on a signal $x$ as a cyclic sum of $k$ consecutive
entries. -/
theorem circularBoxMatrix_mulVec_eq_sum_fin {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (i : Fin n) :
    (circularBoxMatrix n k *ᵥ x) i =
      ∑ r : Fin k, x ⟨(i.val + r.val) % n, Nat.mod_lt _ (by omega)⟩ := by
  simp only [Matrix.mulVec, dotProduct, circularBoxMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun j hj ↦ (⟨(j.val + n - i.val) % n, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj⟩ : Fin k)) ?_ ?_ ?_ ?_
  · intro j _
    simp
  · intro j₁ _ j₂ _ hEq
    have hval := congrArg Fin.val hEq
    dsimp only at hval
    ext
    have h1 : (j₁.val + n - i.val) % n =
        if i.val ≤ j₁.val then j₁.val - i.val else j₁.val + n - i.val := by
      split_ifs with hji
      · have hsub : j₁.val + n - i.val = n + (j₁.val - i.val) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have h2 : (j₂.val + n - i.val) % n =
        if i.val ≤ j₂.val then j₂.val - i.val else j₂.val + n - i.val := by
      split_ifs with hji
      · have hsub : j₂.val + n - i.val = n + (j₂.val - i.val) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at hval
    split_ifs at hval <;> omega
  · intro r _
    have hr := r.isLt
    have hmod : ((i.val + r.val) % n + n - i.val) % n = r.val := by
      by_cases hir : i.val + r.val < n
      · rw [Nat.mod_eq_of_lt hir]
        have hsub : i.val + r.val + n - i.val = n + r.val := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have hsub1 : (i.val + r.val) % n = i.val + r.val - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub1]
        have hsub2 : i.val + r.val - n + n - i.val = r.val := by omega
        rw [hsub2, Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨(i.val + r.val) % n, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hmod]
      exact hr
    · ext
      exact hmod
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    congr 1
    ext
    dsimp
    by_cases hij : i.val ≤ j.val
    · have s1 : (j.val + n - i.val) % n = j.val - i.val := by
        have hsub : j.val + n - i.val = n + (j.val - i.val) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [s1]
      have hsum : i.val + (j.val - i.val) = j.val := by omega
      rw [hsum, Nat.mod_eq_of_lt j.isLt]
    · have s1 : (j.val + n - i.val) % n = j.val + n - i.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [s1]
      have hsum : i.val + (j.val + n - i.val) = n + j.val := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

end Papers.arxiv_2407_11685
