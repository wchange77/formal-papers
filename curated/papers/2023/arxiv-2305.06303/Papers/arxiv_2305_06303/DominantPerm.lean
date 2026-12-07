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

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.WithBot
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.IntegralDomain

/-!
# Dominant Permutations, Leibniz Polynomials, and Primitive-Element Non-Singularity

This module formalizes the matrix-exponent, dominant-permutation, and finite-field
non-singularity machinery from Section I, Section II.D, and Appendices A, B, and C of
M. Nikhil Krishnan, Myna Vajha, Vinayak Ramkumar, and P. Vijay Kumar, *Explicit
Information-Debt-Optimal Streaming Codes With Small Memory* (`arXiv:2305.06303v1`).

Entries of exponent matrices drawn from $\{-\infty, 0\} \cup \mathbb{N}$ are modeled canonically
by `WithBot ℕ`, where `⊥` represents $-\infty$ and `(n : WithBot ℕ)` represents $n \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2305_06303.expEntry`, `Papers.arxiv_2305_06303.expMatrix`: evaluation
  $\alpha^M$ of an exponent matrix $M$ with entries in `WithBot ℕ` at $\alpha$, mapping `⊥` to `0`
  and `(n : ℕ)` to $\alpha^n$.
* `Papers.arxiv_2305_06303.permSum`, `Papers.arxiv_2305_06303.IsDominantPerm`,
  `Papers.arxiv_2305_06303.HasDominantPerm`, `Papers.arxiv_2305_06303.dominantSum`:
  permutation sum $\sum_{i=1}^x M(\sigma(i), i)$, dominant permutation $\sigma^*$, existence
  predicate, and dominant sum $s_{\sigma^*}$.
* `Papers.arxiv_2305_06303.not_isDominantPerm_of_eq_bot`,
  `Papers.arxiv_2305_06303.image_subset_compl_of_eq_bot`,
  `Papers.arxiv_2305_06303.subset_image_of_compl_eq_bot`: $-\infty$ exclusion constraints on
  any permutation with finite permutation sum.
* `Papers.arxiv_2305_06303.IsPrimitiveElement`,
  `Papers.arxiv_2305_06303.exists_isPrimitiveElement`,
  `Papers.arxiv_2305_06303.aeval_ne_zero_of_isPrimitiveElement`: primitive elements of a
  degree-$d$ finite field extension and non-vanishing of non-zero subfield polynomials of
  degree $< d$.
* `Papers.arxiv_2305_06303.detExpPoly`, `Papers.arxiv_2305_06303.aeval_detExpPoly`,
  `Papers.arxiv_2305_06303.det_expMatrix_ne_zero_of_isDominantPerm`,
  `Papers.arxiv_2305_06303.isUnit_det_expMatrix_of_hasDominantPerm`,
  `Papers.arxiv_2305_06303.det_expMatrix_ne_zero_of_unique_min_permSum`: non-singularity of
  $\alpha^M$ when $M$ has a dominant permutation (or unique minimum finite permutation sum) and the
  extension degree $d$ exceeds the relevant exponent bound.

## Source correspondence

* Section I (Notation, line 276): `expEntry`, `expMatrix`, `prod_expMatrix_perm`.
* Definition 2 (lines 315–318): `permSum`, `IsDominantPerm`, `HasDominantPerm`, `dominantSum`.
* Remark 1 (`\label{rem:infty_remark}`, lines 320–322): `not_isDominantPerm_of_eq_bot`,
  `image_subset_compl_of_eq_bot`, `subset_image_of_compl_eq_bot`.
* Appendix A (`\label{sec:leibniz}`, lines 554–559): `detExpPoly`, `aeval_detExpPoly`.
* Appendix B, Lemma 2 (`\label{lem:min_poly_lemma}`, lines 565–567):
  `aeval_ne_zero_of_isPrimitiveElement`.
* Section II.D & Appendix C, Lemma 1 (`\label{lem:dominant_perm_non_singularity}`,
  lines 369–371 & 570–580): `det_expMatrix_ne_zero_of_isDominantPerm`,
  `isUnit_det_expMatrix_of_hasDominantPerm`, `det_expMatrix_ne_zero_of_unique_min_permSum`.
-/

public section

namespace Papers.arxiv_2305_06303

/-! ### Arithmetic and summation on `WithBot ℕ` -/

private theorem natCast_withBot_lt_iff {a b : ℕ} :
    (a : WithBot ℕ) < (b : WithBot ℕ) ↔ a < b := by
  rw [Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]

private theorem natCast_withBot_le_iff {a b : ℕ} :
    (a : WithBot ℕ) ≤ (b : WithBot ℕ) ↔ a ≤ b := by
  rw [Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_le_coe]

private theorem natCast_withBot_inj {a b : ℕ} :
    (a : WithBot ℕ) = (b : WithBot ℕ) ↔ a = b := by
  rw [Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_inj]

private theorem natCast_withBot_add (a b : ℕ) :
    ((a + b : ℕ) : WithBot ℕ) = (a : WithBot ℕ) + (b : WithBot ℕ) := by
  rw [Nat.cast_withBot, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_add]

/-- A finite sum in `WithBot ℕ` is `⊥` if and only if at least one summand is `⊥`. -/
theorem sum_withBot_eq_bot_iff {ι : Type*} (s : Finset ι) (f : ι → WithBot ℕ) :
    ∑ i ∈ s, f i = ⊥ ↔ ∃ i ∈ s, f i = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, WithBot.add_eq_bot, ih, Finset.exists_mem_insert]

/-- A finite sum in `WithBot ℕ` is non-`⊥` if and only if every summand is non-`⊥`. -/
theorem sum_withBot_ne_bot_iff {ι : Type*} (s : Finset ι) (f : ι → WithBot ℕ) :
    ∑ i ∈ s, f i ≠ ⊥ ↔ ∀ i ∈ s, f i ≠ ⊥ := by
  rw [ne_eq, sum_withBot_eq_bot_iff]
  push Not
  rfl

/-- Coercing a finite sum of natural numbers to `WithBot ℕ` distributes over summation. -/
theorem coe_sum_withBot {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (↑(∑ i ∈ s, f i) : WithBot ℕ) = ∑ i ∈ s, (f i : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, natCast_withBot_add]

/-- Every non-`⊥` element of `WithBot ℕ` is equal to the coercion of its `unbotD 0`. -/
theorem coe_unbotD_of_ne_bot {a : WithBot ℕ} (ha : a ≠ ⊥) :
    (↑(a.unbotD 0) : WithBot ℕ) = a := by
  cases a with
  | bot => exact (ha rfl).elim
  | coe n => rfl

/-- If every summand in a finite `WithBot ℕ` sum is non-`⊥`, the sum equals the coercion of the
sum of `unbotD 0` values. -/
theorem sum_withBot_eq_coe_sum_unbotD {ι : Type*} (s : Finset ι) (f : ι → WithBot ℕ)
    (h : ∀ i ∈ s, f i ≠ ⊥) :
    ∑ i ∈ s, f i = ↑(∑ i ∈ s, (f i).unbotD 0) := by
  rw [coe_sum_withBot]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact (coe_unbotD_of_ne_bot (h i hi)).symm

/-- For a non-`⊥` finite sum in `WithBot ℕ`, `unbotD 0` commutes with the sum. -/
theorem unbotD_sum_of_ne_bot {ι : Type*} (s : Finset ι) (f : ι → WithBot ℕ)
    (h : ∑ i ∈ s, f i ≠ ⊥) :
    (∑ i ∈ s, f i).unbotD 0 = ∑ i ∈ s, (f i).unbotD 0 := by
  have hall : ∀ i ∈ s, f i ≠ ⊥ := (sum_withBot_ne_bot_iff s f).mp h
  rw [sum_withBot_eq_coe_sum_unbotD s f hall]
  rfl

private theorem withBot_lt_iff_unbotD_lt {a b : WithBot ℕ} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a < b ↔ a.unbotD 0 < b.unbotD 0 := by
  cases a with
  | bot => exact (ha rfl).elim
  | coe m =>
    cases b with
    | bot => exact (hb rfl).elim
    | coe n => exact WithBot.coe_lt_coe

private theorem withBot_le_iff_unbotD_le {a b : WithBot ℕ} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a ≤ b ↔ a.unbotD 0 ≤ b.unbotD 0 := by
  cases a with
  | bot => exact (ha rfl).elim
  | coe m =>
    cases b with
    | bot => exact (hb rfl).elim
    | coe n => exact WithBot.coe_le_coe

/-- If every term `g i` is `≤ f i` with `f i ≠ ⊥`, and at least one term satisfies `g i₀ < f i₀`,
then `∑ i ∈ s, g i < ∑ i ∈ s, f i`. -/
theorem sum_withBot_lt_sum_of_le_of_lt {ι : Type*} (s : Finset ι) (g f : ι → WithBot ℕ)
    (hf : ∀ i ∈ s, f i ≠ ⊥) (hle : ∀ i ∈ s, g i ≤ f i)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hlt : g i₀ < f i₀) :
    ∑ i ∈ s, g i < ∑ i ∈ s, f i := by
  have hsum_f : ∑ i ∈ s, f i ≠ ⊥ := (sum_withBot_ne_bot_iff s f).mpr hf
  by_cases hsum_g : ∑ i ∈ s, g i = ⊥
  · rw [hsum_g]
    exact bot_lt_iff_ne_bot.mpr hsum_f
  · have hg : ∀ i ∈ s, g i ≠ ⊥ := (sum_withBot_ne_bot_iff s g).mp hsum_g
    rw [sum_withBot_eq_coe_sum_unbotD s g hg, sum_withBot_eq_coe_sum_unbotD s f hf,
      natCast_withBot_lt_iff]
    refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
    · exact (withBot_le_iff_unbotD_le (hg i hi) (hf i hi)).mp (hle i hi)
    · exact (withBot_lt_iff_unbotD_lt (hg i₀ hi₀) (hf i₀ hi₀)).mp hlt

/-! ### Exponent evaluation `expEntry` and `expMatrix` ($\alpha^M$) -/

/-- Evaluation of an exponent entry $e \in \{-\infty, 0\} \cup \mathbb{N}$ at $\alpha$, setting
$\alpha^{-\infty} = 0$ and $\alpha^n$ to the $n$-th power of $\alpha$. -/
def expEntry {R : Type*} [Semiring R] (α : R) : WithBot ℕ → R
  | ⊥ => 0
  | (n : ℕ) => α ^ n

@[simp]
theorem expEntry_bot {R : Type*} [Semiring R] (α : R) : expEntry α ⊥ = 0 := by rfl

@[simp]
theorem expEntry_coe {R : Type*} [Semiring R] (α : R) (n : ℕ) :
    expEntry α (n : WithBot ℕ) = α ^ n := by rfl

@[simp]
theorem expEntry_some {R : Type*} [Semiring R] (α : R) (n : ℕ) :
    expEntry α (WithBot.some n) = α ^ n := by rfl

@[simp]
theorem expEntry_zero {R : Type*} [Semiring R] (α : R) :
    expEntry α (0 : WithBot ℕ) = 1 := by
  change α ^ 0 = 1
  exact pow_zero α

/-- For a non-`⊥` exponent `a : WithBot ℕ`, `expEntry α a = α ^ (a.unbotD 0)`. -/
theorem expEntry_of_ne_bot {R : Type*} [Semiring R] (α : R) {a : WithBot ℕ} (ha : a ≠ ⊥) :
    expEntry α a = α ^ (a.unbotD 0) := by
  cases a with
  | bot => exact (ha rfl).elim
  | coe n => rfl

/-- `expEntry α` converts addition in `WithBot ℕ` into multiplication in `R`. -/
theorem expEntry_add {R : Type*} [CommSemiring R] (α : R) (a b : WithBot ℕ) :
    expEntry α (a + b) = expEntry α a * expEntry α b := by
  cases a with
  | bot => simp
  | coe m =>
    cases b with
    | bot => simp
    | coe n =>
      exact pow_add α m n

/-- A finite product of `expEntry α` values equals `expEntry α` of the sum of exponents. -/
theorem prod_expEntry {R : Type*} [CommSemiring R] (α : R) {ι : Type*}
    (s : Finset ι) (f : ι → WithBot ℕ) :
    ∏ i ∈ s, expEntry α (f i) = expEntry α (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, expEntry_add, ih]

/-- The matrix $\alpha^M$ obtained by applying `expEntry α` entrywise to an exponent matrix $M$
with entries in `WithBot ℕ`. -/
def expMatrix {R : Type*} [Semiring R] (α : R) {I J : Type*}
    (M : Matrix I J (WithBot ℕ)) : Matrix I J R :=
  Matrix.of fun i j ↦ expEntry α (M i j)

@[simp]
theorem expMatrix_apply {R : Type*} [Semiring R] (α : R) {I J : Type*}
    (M : Matrix I J (WithBot ℕ)) (i : I) (j : J) :
    expMatrix α M i j = expEntry α (M i j) := by rfl

@[simp]
theorem expMatrix_submatrix {R : Type*} [Semiring R] (α : R) {I J K L : Type*}
    (M : Matrix I J (WithBot ℕ)) (r : K → I) (c : L → J) :
    (expMatrix α M).submatrix r c = expMatrix α (M.submatrix r c) := by
  ext i j
  rfl

/-- The product of entries of $\alpha^M$ along a permutation $\sigma$ equals `expEntry α` of the
sum of exponents along $\sigma$. -/
theorem prod_expMatrix_perm {R : Type*} [CommSemiring R] (α : R) {x : ℕ}
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ)) (σ : Equiv.Perm (Fin x)) :
    ∏ i : Fin x, expMatrix α M (σ i) i = expEntry α (∑ i : Fin x, M (σ i) i) :=
  prod_expEntry α Finset.univ (fun i ↦ M (σ i) i)

/-! ### Dominant Permutations and $-\infty$ Exclusion Constraints -/

/-- The permutation sum $s_\sigma = \sum_{i=1}^x M(\sigma(i), i)$ of an $x \times x$ exponent
matrix $M$ along a permutation $\sigma \in S_x$. -/
def permSum {x : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (σ : Equiv.Perm (Fin x)) : WithBot ℕ :=
  ∑ i : Fin x, M (σ i) i

theorem permSum_def {x : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (σ : Equiv.Perm (Fin x)) :
    permSum M σ = ∑ i : Fin x, M (σ i) i := by rfl

/-- The Leibniz product along $\sigma$ in $\alpha^M$ equals `expEntry α (permSum M σ)`. -/
theorem prod_expMatrix_eq_expEntry_permSum {R : Type*} [CommSemiring R] (α : R) {x : ℕ}
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ)) (σ : Equiv.Perm (Fin x)) :
    ∏ i : Fin x, expMatrix α M (σ i) i = expEntry α (permSum M σ) :=
  prod_expMatrix_perm α M σ

/-- A permutation $\sigma \in S_x$ is the dominant permutation of an $x \times x$ exponent matrix
$M$ if its permutation sum is finite ($\neq -\infty$) and strictly exceeds the permutation sum of
every other permutation $\tau \neq \sigma$. -/
def IsDominantPerm {x : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (σ : Equiv.Perm (Fin x)) : Prop :=
  permSum M σ ≠ ⊥ ∧ ∀ τ : Equiv.Perm (Fin x), τ ≠ σ → permSum M τ < permSum M σ

theorem isDominantPerm_iff {x : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (σ : Equiv.Perm (Fin x)) :
    IsDominantPerm M σ ↔
      permSum M σ ≠ ⊥ ∧ ∀ τ : Equiv.Perm (Fin x), τ ≠ σ → permSum M τ < permSum M σ :=
  Iff.rfl

instance instDecidableIsDominantPerm {x : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (σ : Equiv.Perm (Fin x)) : Decidable (IsDominantPerm M σ) :=
  inferInstanceAs
    (Decidable (permSum M σ ≠ ⊥ ∧ ∀ τ : Equiv.Perm (Fin x), τ ≠ σ → permSum M τ < permSum M σ))

/-- When $x \ge 2$, strict dominance over all $\tau \neq \sigma$ automatically implies
`permSum M σ ≠ ⊥`. -/
theorem isDominantPerm_of_forall_lt {x : ℕ} (hx : 2 ≤ x)
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ)) (σ : Equiv.Perm (Fin x))
    (h : ∀ τ : Equiv.Perm (Fin x), τ ≠ σ → permSum M τ < permSum M σ) :
    IsDominantPerm M σ := by
  refine ⟨?_, h⟩
  let i0 : Fin x := ⟨0, by omega⟩
  let i1 : Fin x := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro heq
    have hval : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega
  let τ : Equiv.Perm (Fin x) := σ.trans (Equiv.swap i0 i1)
  have hτ : τ ≠ σ := by
    intro heq
    have happ : τ (σ.symm i0) = σ (σ.symm i0) := congrFun (congrArg DFunLike.coe heq) (σ.symm i0)
    simp only [τ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at happ
    exact hi01 happ.symm
  exact ne_bot_of_gt (h τ hτ)

theorem IsDominantPerm.permSum_ne_bot {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} (h : IsDominantPerm M σ) :
    permSum M σ ≠ ⊥ := h.1

theorem IsDominantPerm.lt_of_ne {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} (h : IsDominantPerm M σ)
    {τ : Equiv.Perm (Fin x)} (hτ : τ ≠ σ) :
    permSum M τ < permSum M σ := h.2 τ hτ

theorem IsDominantPerm.le {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} (h : IsDominantPerm M σ) (τ : Equiv.Perm (Fin x)) :
    permSum M τ ≤ permSum M σ := by
  by_cases hτ : τ = σ
  · rw [hτ]
  · exact le_of_lt (h.lt_of_ne hτ)

/-- A matrix has at most one dominant permutation. -/
theorem IsDominantPerm.unique {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ₁ σ₂ : Equiv.Perm (Fin x)} (h₁ : IsDominantPerm M σ₁) (h₂ : IsDominantPerm M σ₂) :
    σ₁ = σ₂ := by
  by_contra hne
  exact lt_asymm (h₁.lt_of_ne (Ne.symm hne)) (h₂.lt_of_ne hne)

/-- An $x \times x$ exponent matrix $M$ possesses a dominant permutation. -/
def HasDominantPerm {x : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ)) : Prop :=
  ∃ σ : Equiv.Perm (Fin x), IsDominantPerm M σ

theorem hasDominantPerm_iff {x : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ)) :
    HasDominantPerm M ↔ ∃ σ : Equiv.Perm (Fin x), IsDominantPerm M σ := Iff.rfl

instance instDecidableHasDominantPerm {x : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ)) :
    Decidable (HasDominantPerm M) :=
  inferInstanceAs (Decidable (∃ σ : Equiv.Perm (Fin x), IsDominantPerm M σ))

theorem IsDominantPerm.hasDominantPerm {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} (h : IsDominantPerm M σ) :
    HasDominantPerm M := ⟨σ, h⟩

/-- The dominant sum $s_{\sigma^*} \in \mathbb{N}$ of an $x \times x$ exponent matrix $M$ when $M$
has a dominant permutation (and `0` otherwise). -/
def dominantSum {x : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ)) : ℕ :=
  if HasDominantPerm M then (Finset.univ.sup (permSum M)).unbotD 0 else 0

/-- If $\sigma$ is the dominant permutation of $M$, then
`dominantSum M = (permSum M σ).unbotD 0`. -/
theorem IsDominantPerm.dominantSum_eq {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} (h : IsDominantPerm M σ) :
    dominantSum M = (permSum M σ).unbotD 0 := by
  unfold dominantSum
  split_ifs with hdom
  · congr 1
    exact le_antisymm (Finset.sup_le fun τ _ ↦ h.le τ) (Finset.le_sup (Finset.mem_univ σ))
  · exact (hdom ⟨σ, h⟩).elim

/-- If $\sigma$ is the dominant permutation of $M$, then `permSum M σ = ↑(dominantSum M)`. -/
theorem IsDominantPerm.permSum_eq_dominantSum {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} (h : IsDominantPerm M σ) :
    permSum M σ = ↑(dominantSum M) := by
  rw [h.dominantSum_eq, coe_unbotD_of_ne_bot h.permSum_ne_bot]

/-- Every entry along a dominant permutation is finite ($\neq -\infty$). -/
theorem IsDominantPerm.entry_ne_bot {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} (h : IsDominantPerm M σ) (j : Fin x) :
    M (σ j) j ≠ ⊥ :=
  (sum_withBot_ne_bot_iff Finset.univ (fun i ↦ M (σ i) i)).mp h.permSum_ne_bot j
    (Finset.mem_univ j)

/-- The dominant sum of $M$ along its dominant permutation $\sigma$ is the sum of the natural
number entries $(M(\sigma(j), j)).\mathrm{unbotD}\ 0$. -/
theorem IsDominantPerm.dominantSum_eq_sum {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} (h : IsDominantPerm M σ) :
    dominantSum M = ∑ j : Fin x, (M (σ j) j).unbotD 0 := by
  rw [h.dominantSum_eq, permSum_def, unbotD_sum_of_ne_bot _ _ h.permSum_ne_bot]

/-- If $M(i, j) = -\infty$ and $\sigma(j) = i$, then $\sigma$ has permutation sum $-\infty$. -/
theorem permSum_eq_bot_of_eq_bot {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} {i j : Fin x} (hM : M i j = ⊥) (hσ : σ j = i) :
    permSum M σ = ⊥ := by
  rw [permSum_def, sum_withBot_eq_bot_iff]
  exact ⟨j, Finset.mem_univ j, by rw [hσ, hM]⟩

/-- If $M(i, j) = -\infty$ and $\sigma(j) = i$, then $\sigma$ cannot be a dominant permutation of
$M$. -/
theorem not_isDominantPerm_of_eq_bot {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} {i j : Fin x} (hM : M i j = ⊥) (hσ : σ j = i) :
    ¬ IsDominantPerm M σ := by
  intro h
  exact h.permSum_ne_bot (permSum_eq_bot_of_eq_bot hM hσ)

/-- If `permSum M σ ≠ ⊥` and row `i` is `⊥` across all columns in `S`, then `i ∉ σ(S)`. -/
theorem not_mem_image_of_eq_bot {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} (hσ : permSum M σ ≠ ⊥) {S : Finset (Fin x)} {i : Fin x}
    (hM : ∀ j ∈ S, M i j = ⊥) :
    i ∉ S.image σ := by
  intro hi
  rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
  exact hσ (permSum_eq_bot_of_eq_bot (hM j hj) rfl)

/-- If `permSum M σ ≠ ⊥` and `M i j = ⊥` for all `i ∈ T` and `j ∈ S`, then `σ(S)` is disjoint
from `T`. -/
theorem image_disjoint_of_eq_bot {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} (hσ : permSum M σ ≠ ⊥) {S T : Finset (Fin x)}
    (hM : ∀ i ∈ T, ∀ j ∈ S, M i j = ⊥) :
    Disjoint (S.image σ) T := by
  rw [Finset.disjoint_right]
  intro i hiT
  exact not_mem_image_of_eq_bot hσ (hM i hiT)

/-- If `permSum M σ ≠ ⊥` and `M i j = ⊥` for all `i ∈ T` and `j ∈ S`, then `σ(S) ⊆ Tᶜ`. -/
theorem image_subset_compl_of_eq_bot {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} (hσ : permSum M σ ≠ ⊥) {S T : Finset (Fin x)}
    (hM : ∀ i ∈ T, ∀ j ∈ S, M i j = ⊥) :
    S.image σ ⊆ Tᶜ := by
  intro i hiS
  rw [Finset.mem_compl]
  intro hiT
  exact not_mem_image_of_eq_bot hσ (hM i hiT) hiS

/-- If `permSum M σ ≠ ⊥` and rows `T` contain `⊥` in every column outside `S`, then `T ⊆ σ(S)`. -/
theorem subset_image_of_compl_eq_bot {x : ℕ} {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    {σ : Equiv.Perm (Fin x)} (hσ : permSum M σ ≠ ⊥) {S T : Finset (Fin x)}
    (hM : ∀ i ∈ T, ∀ j ∉ S, M i j = ⊥) :
    T ⊆ S.image σ := by
  intro i hiT
  rw [Finset.mem_image]
  refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
  by_contra hnot
  have hbot : M i (σ.symm i) = ⊥ := hM i hiT (σ.symm i) hnot
  exact hσ (permSum_eq_bot_of_eq_bot hbot (σ.apply_symm_apply i))

/-! ### Primitive Elements of Finite Field Extensions and Non-Vanishing of Subfield Polynomials -/

/-- An element $\alpha \in E$ is a primitive element of a degree-$d$ finite field extension $E / F$
if $|E| = |F|^d$, $\alpha \neq 0$, and every non-zero element of $E$ is a power $\alpha^k$
($k \in \mathbb{N}$). -/
def IsPrimitiveElement (F : Type*) {E : Type*} [Fintype F]
    [Field E] [Fintype E] (d : ℕ) (α : E) : Prop :=
  Fintype.card E = (Fintype.card F) ^ d ∧ α ≠ 0 ∧ ∀ x : E, x ≠ 0 → ∃ k : ℕ, α ^ k = x

theorem isPrimitiveElement_iff (F : Type*) {E : Type*} [Fintype F]
    [Field E] [Fintype E] (d : ℕ) (α : E) :
    IsPrimitiveElement F d α ↔
      Fintype.card E = (Fintype.card F) ^ d ∧ α ≠ 0 ∧ ∀ x : E, x ≠ 0 → ∃ k : ℕ, α ^ k = x :=
  Iff.rfl

theorem IsPrimitiveElement.card_eq {F E : Type*} [Fintype F]
    [Field E] [Fintype E] {d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) :
    Fintype.card E = (Fintype.card F) ^ d := hα.1

theorem IsPrimitiveElement.ne_zero {F E : Type*} [Fintype F]
    [Field E] [Fintype E] {d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) :
    α ≠ 0 := hα.2.1

theorem IsPrimitiveElement.exists_pow_eq {F E : Type*} [Fintype F]
    [Field E] [Fintype E] {d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) {x : E} (hx : x ≠ 0) :
    ∃ k : ℕ, α ^ k = x := hα.2.2 x hx

theorem IsPrimitiveElement.pos_degree {F E : Type*} [Fintype F]
    [Field E] [Fintype E] {d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) :
    0 < d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  have hcard := hα.card_eq
  rw [hd0, pow_zero] at hcard
  exact Nat.not_lt_of_ge (le_of_eq hcard) Fintype.one_lt_card

/-- Every degree-$d$ finite field extension $E / F$ with $\mathrm{finrank}_F(E) = d$ possesses a
primitive element $\alpha \in E$. -/
theorem exists_isPrimitiveElement (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {d : ℕ} (hd : Module.finrank F E = d) :
    ∃ α : E, IsPrimitiveElement F d α := by
  have hcard : Fintype.card E = (Fintype.card F) ^ d := by
    rw [← hd]
    exact Module.card_eq_pow_finrank
  rcases IsCyclic.exists_monoid_generator (α := Eˣ) with ⟨g, hg⟩
  refine ⟨(g : E), hcard, g.ne_zero, fun x hx ↦ ?_⟩
  rcases hg (Units.mk0 x hx) with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hval := congrArg Units.val hk
  simpa using hval

/-- Any polynomial `r : Polynomial F` whose coefficients vanish at all indices $\ge m$ evaluates at
$\alpha \in E$ to $\sum_{i < m} r_i \alpha^i$. -/
private theorem aeval_eq_sum_fin_of_coeff_eq_zero {F E : Type*} [CommSemiring F]
    [CommSemiring E] [Algebra F E] (α : E) (m : ℕ) (r : Polynomial F)
    (hr : ∀ i : ℕ, m ≤ i → r.coeff i = 0) :
    Polynomial.aeval α r =
      ∑ i : Fin m, algebraMap F E (r.coeff i.val) * α ^ i.val := by
  by_cases hr0 : r = 0
  · subst hr0
    simp
  · have hdeg : r.natDegree < m := by
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hr0 (hr r.natDegree hge)
    rw [Polynomial.aeval_eq_sum_range' hdeg, Fin.sum_univ_eq_sum_range
      (fun i ↦ algebraMap F E (r.coeff i) * α ^ i) m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def]

/-- A non-zero polynomial $f \in F[X]$ of degree at most $d - 1$ with coefficients in a finite
subfield $F$ of a degree-$d$ extension $E / F$ cannot have a primitive element $\alpha \in E$ as a
root: $f(\alpha) \neq 0$. -/
theorem aeval_ne_zero_of_isPrimitiveElement {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) {f : Polynomial F} (hf0 : f ≠ 0)
    (hdeg : f.natDegree < d) :
    Polynomial.aeval α f ≠ 0 := by
  intro heval
  have hd0 : 0 < d := Nat.zero_lt_of_lt hdeg
  by_cases hfdeg0 : f.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hfdeg0] at hf0 heval
    have hc0 : f.coeff 0 ≠ 0 := by
      intro h0
      exact hf0 (by simp [h0])
    rw [Polynomial.aeval_C, map_eq_zero_iff (algebraMap F E) (RingHom.injective _)] at heval
    exact hc0 heval
  · let m : Polynomial F := Polynomial.C (f.leadingCoeff)⁻¹ * f
    have hm_monic : m.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0)]
    have hm_deg : m.natDegree = f.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0))
    have hm_eval : Polynomial.aeval α m = 0 := by
      simp [m, map_mul, heval]
    have hm_ne_one : m ≠ 1 := by
      intro hm1
      have h1 : m.natDegree = 0 := by rw [hm1, Polynomial.natDegree_one]
      omega
    let evalTrunc : (Fin (d - 1) → F) → E :=
      fun c ↦ ∑ i : Fin (d - 1), algebraMap F E (c i) * α ^ i.val
    have hsurj : Function.Surjective evalTrunc := by
      intro x
      by_cases hx : x = 0
      · refine ⟨fun _ ↦ 0, ?_⟩
        simp [evalTrunc, hx]
      · rcases hα.exists_pow_eq hx with ⟨k, rfl⟩
        let r : Polynomial F := (Polynomial.X ^ k) %ₘ m
        have hr_coeff : ∀ i : ℕ, d - 1 ≤ i → r.coeff i = 0 := by
          intro i hi
          by_cases hr0 : r = 0
          · simp [hr0]
          · have hr_lt : r.natDegree < m.natDegree :=
              Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) hm_monic hm_ne_one
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        refine ⟨fun i ↦ r.coeff i.val, ?_⟩
        dsimp [evalTrunc]
        rw [← aeval_eq_sum_fin_of_coeff_eq_zero α (d - 1) r hr_coeff]
        have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ k) m
        have haeval_div := congrArg (Polynomial.aeval α) hdiv
        simp only [map_add, map_mul, hm_eval, zero_mul, add_zero, map_pow,
          Polynomial.aeval_X] at haeval_div
        exact haeval_div
    have hcard_le : Fintype.card E ≤ Fintype.card (Fin (d - 1) → F) :=
      Fintype.card_le_of_surjective evalTrunc hsurj
    rw [Fintype.card_fun, Fintype.card_fin, hα.card_eq] at hcard_le
    have hF_gt : 1 < Fintype.card F := Fintype.one_lt_card
    have hpow_lt : (Fintype.card F) ^ (d - 1) < (Fintype.card F) ^ d :=
      Nat.pow_lt_pow_right hF_gt (by omega)
    exact Nat.not_le_of_lt hpow_lt hcard_le

/-! ### Leibniz Determinant Polynomial and Non-Singularity of $\alpha^M$ -/

/-- The Leibniz determinant polynomial
$f_M(X) = \sum_{\sigma \in S_x,\ s_\sigma \neq -\infty} \mathrm{sgn}(\sigma) X^{s_\sigma} \in F[X]$
whose evaluation at $\alpha$ equals $\det(\alpha^M)$. -/
noncomputable def detExpPoly (F : Type*) [CommRing F] {x : ℕ}
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ)) : Polynomial F :=
  ∑ σ : Equiv.Perm (Fin x),
    if permSum M σ = ⊥ then 0
    else (Equiv.Perm.sign σ : ℤ) • (Polynomial.X : Polynomial F) ^ ((permSum M σ).unbotD 0)

/-- Evaluating `detExpPoly F M` at $\alpha \in E$ yields $\det(\alpha^M)$. -/
theorem aeval_detExpPoly (F : Type*) {E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (α : E) {x : ℕ} (M : Matrix (Fin x) (Fin x) (WithBot ℕ)) :
    Polynomial.aeval α (detExpPoly F M) = (expMatrix α M).det := by
  rw [detExpPoly, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [prod_expMatrix_eq_expEntry_permSum]
  by_cases hbot : permSum M σ = ⊥
  · simp [hbot]
  · simp only [hbot, ↓reduceIte, map_zsmul, map_pow, Polynomial.aeval_X,
      expEntry_of_ne_bot α hbot, Units.smul_def]

/-- If $\sigma^*$ is the unique permutation with `permSum M σ* = ↑s`, then the degree-$s$
coefficient of `detExpPoly F M` is $\mathrm{sgn}(\sigma^*) \cdot 1_F \neq 0$. -/
theorem coeff_detExpPoly_of_unique_permSum (F : Type*) [CommRing F] {x : ℕ}
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ)) (σ : Equiv.Perm (Fin x)) (s : ℕ)
    (hσ : permSum M σ = (s : WithBot ℕ))
    (huniq : ∀ τ : Equiv.Perm (Fin x), τ ≠ σ → permSum M τ ≠ (s : WithBot ℕ)) :
    (detExpPoly F M).coeff s = (Equiv.Perm.sign σ : ℤ) • (1 : F) := by
  classical
  rw [detExpPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single σ]
  · simp [hσ]
  · intro τ _ hτne
    by_cases hbot : permSum M τ = ⊥
    · simp [hbot]
    · have hunbot_ne : (permSum M τ).unbotD 0 ≠ s := by
        intro heq
        apply huniq τ hτne
        rw [← coe_unbotD_of_ne_bot hbot, heq]
      simp [hbot, Polynomial.coeff_X_pow, Ne.symm hunbot_ne]
  · intro hnot
    exact (hnot (Finset.mem_univ σ)).elim

/-- If $\sigma^*$ is the unique permutation with `permSum M σ* = ↑s` over a nontrivial commutative
ring $F$, then `detExpPoly F M ≠ 0`. -/
theorem detExpPoly_ne_zero_of_unique_permSum (F : Type*) [CommRing F] [Nontrivial F] {x : ℕ}
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ)) (σ : Equiv.Perm (Fin x)) (s : ℕ)
    (hσ : permSum M σ = (s : WithBot ℕ))
    (huniq : ∀ τ : Equiv.Perm (Fin x), τ ≠ σ → permSum M τ ≠ (s : WithBot ℕ)) :
    detExpPoly F M ≠ 0 := by
  intro hzero
  have hcoeff : (detExpPoly F M).coeff s = 0 := by rw [hzero, Polynomial.coeff_zero]
  rw [coeff_detExpPoly_of_unique_permSum F M σ s hσ huniq] at hcoeff
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · rw [hsign] at hcoeff
    simp at hcoeff
  · rw [hsign] at hcoeff
    simp at hcoeff

/-- If every finite permutation sum of $M$ is strictly less than $d$ (with $d > 0$), then
`(detExpPoly F M).natDegree < d`. -/
theorem natDegree_detExpPoly_lt (F : Type*) [CommRing F] {x d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (hbound : ∀ τ : Equiv.Perm (Fin x), permSum M τ < (d : WithBot ℕ)) :
    (detExpPoly F M).natDegree < d := by
  have hle : (detExpPoly F M).natDegree ≤ d - 1 := by
    rw [detExpPoly]
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun τ _ ↦ ?_
    by_cases hbot : permSum M τ = ⊥
    · simp [hbot]
    · simp only [hbot, ↓reduceIte]
      refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_X_pow_le _) ?_
      have hlt : (permSum M τ).unbotD 0 < d := by
        have h1 := hbound τ
        rw [← coe_unbotD_of_ne_bot hbot, natCast_withBot_lt_iff] at h1
        exact h1
      omega
  omega

/-- Unified non-singularity criterion: if $M$ has a unique permutation $\sigma$ achieving a finite
permutation sum $s$ (`permSum M σ = ↑s`), every permutation sum of $M$ is strictly less than $d$,
and $\alpha$ is a primitive element of a degree-$d$ finite field extension $E / F$, then
$\det(\alpha^M) \neq 0$. -/
theorem det_expMatrix_ne_zero_of_unique_permSum {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {x d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α)
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (σ : Equiv.Perm (Fin x)) (s : ℕ)
    (hσ : permSum M σ = (s : WithBot ℕ))
    (huniq : ∀ τ : Equiv.Perm (Fin x), τ ≠ σ → permSum M τ ≠ (s : WithBot ℕ))
    (hbound : ∀ τ : Equiv.Perm (Fin x), permSum M τ < (d : WithBot ℕ)) :
    (expMatrix α M).det ≠ 0 := by
  have hsd : s < d := by
    have h1 := hbound σ
    rw [hσ, natCast_withBot_lt_iff] at h1
    exact h1
  rw [← aeval_detExpPoly F α M]
  exact aeval_ne_zero_of_isPrimitiveElement hα
    (detExpPoly_ne_zero_of_unique_permSum F M σ s hσ huniq)
    (natDegree_detExpPoly_lt F (Nat.zero_lt_of_lt hsd) M hbound)

/-- If an $x \times x$ exponent matrix $M$ possesses a dominant permutation $\sigma^*$ with
dominant sum $s_{\sigma^*} = \mathrm{dominantSum}(M) < d$, and $\alpha$ is a primitive element of a
degree-$d$ finite field extension $E / F$, then $\det(\alpha^M) \neq 0$. -/
theorem det_expMatrix_ne_zero_of_isDominantPerm {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {x d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α)
    {M : Matrix (Fin x) (Fin x) (WithBot ℕ)} {σ : Equiv.Perm (Fin x)}
    (hdom : IsDominantPerm M σ) (hd : dominantSum M < d) :
    (expMatrix α M).det ≠ 0 := by
  refine det_expMatrix_ne_zero_of_unique_permSum hα M σ (dominantSum M)
    hdom.permSum_eq_dominantSum
    (fun τ hτ ↦ ne_of_lt (by rw [← hdom.permSum_eq_dominantSum]; exact hdom.lt_of_ne hτ))
    (fun τ ↦ lt_of_le_of_lt (hdom.le τ) ?_)
  rw [hdom.permSum_eq_dominantSum, natCast_withBot_lt_iff]
  exact hd

/-- If $M$ possesses a dominant permutation (`HasDominantPerm M`) and $\mathrm{dominantSum}(M) < d$,
and $\alpha$ is a primitive element of a degree-$d$ finite field extension $E / F$, then
$\det(\alpha^M) \neq 0$. -/
theorem det_expMatrix_ne_zero_of_hasDominantPerm {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {x d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α)
    {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    (hdom : HasDominantPerm M) (hd : dominantSum M < d) :
    (expMatrix α M).det ≠ 0 := by
  rcases hdom with ⟨σ, hσ⟩
  exact det_expMatrix_ne_zero_of_isDominantPerm hα hσ hd

/-- If $M$ possesses a dominant permutation and $\mathrm{dominantSum}(M) < d$, then $\alpha^M$ has
invertible determinant (`IsUnit (expMatrix α M).det`) and is non-singular. -/
theorem isUnit_det_expMatrix_of_hasDominantPerm {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {x d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α)
    {M : Matrix (Fin x) (Fin x) (WithBot ℕ)}
    (hdom : HasDominantPerm M) (hd : dominantSum M < d) :
    IsUnit (expMatrix α M).det :=
  (det_expMatrix_ne_zero_of_hasDominantPerm hα hdom hd).isUnit

/-- Minimum-exponent variant of dominant permutation non-singularity: if $\sigma_*$ is the unique
permutation achieving the minimum finite permutation sum $s_*$ of $M$ (every other permutation has
sum $-\infty$ or $> s_*$), every permutation sum of $M$ is strictly less than $d$, and $\alpha$ is
a primitive element of a degree-$d$ finite field extension $E / F$, then $\det(\alpha^M) \neq 0$. -/
theorem det_expMatrix_ne_zero_of_unique_min_permSum {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {x d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α)
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (σ : Equiv.Perm (Fin x)) (s : ℕ)
    (hσ : permSum M σ = (s : WithBot ℕ))
    (hmin : ∀ τ : Equiv.Perm (Fin x), τ ≠ σ → permSum M τ = ⊥ ∨ (s : WithBot ℕ) < permSum M τ)
    (hbound : ∀ τ : Equiv.Perm (Fin x), permSum M τ < (d : WithBot ℕ)) :
    (expMatrix α M).det ≠ 0 := by
  refine det_expMatrix_ne_zero_of_unique_permSum hα M σ s hσ (fun τ hτ ↦ ?_) hbound
  rcases hmin τ hτ with hbot | hgt
  · rw [hbot]
    exact WithBot.bot_ne_coe
  · exact ne_of_gt hgt

/-- Under the hypotheses of `det_expMatrix_ne_zero_of_unique_min_permSum`, $\det(\alpha^M)$ is a
unit in $E$. -/
theorem isUnit_det_expMatrix_of_unique_min_permSum {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {x d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α)
    (M : Matrix (Fin x) (Fin x) (WithBot ℕ))
    (σ : Equiv.Perm (Fin x)) (s : ℕ)
    (hσ : permSum M σ = (s : WithBot ℕ))
    (hmin : ∀ τ : Equiv.Perm (Fin x), τ ≠ σ → permSum M τ = ⊥ ∨ (s : WithBot ℕ) < permSum M τ)
    (hbound : ∀ τ : Equiv.Perm (Fin x), permSum M τ < (d : WithBot ℕ)) :
    IsUnit (expMatrix α M).det :=
  (det_expMatrix_ne_zero_of_unique_min_permSum hα M σ s hσ hmin hbound).isUnit

end Papers.arxiv_2305_06303
