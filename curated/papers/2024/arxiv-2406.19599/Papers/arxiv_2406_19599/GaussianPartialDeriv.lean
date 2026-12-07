module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athena Helena Xiourouppa, Dmitry Mikhin,
   Melissa Humphries, John Maclean, "An insightful approach to bearings-only tracking in
   log-polar coordinates", arXiv:2406.19599 (v1), https://arxiv.org/abs/2406.19599v1, DOI:
   https://doi.org/10.1109/TAES.2025.3547317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19599.GaussianMGF

/-!
# Multi-Index Partial Derivatives of the GGMGF and Higher-Order Recurrence

This module formalizes genuine multivariate coordinate partial derivatives of the generalised
Gaussian moment-generating function (GGMGF), symmetry of mixed derivatives, the tilted-moment
polynomial factorization, and the recursive formula for higher-order partial derivatives (Lemma 2).

## Main declarations

* `Papers.arxiv_2406_19599.coordDeriv`, `Papers.arxiv_2406_19599.listPartialDeriv`,
  `Papers.arxiv_2406_19599.multiIndexList`, and `Papers.arxiv_2406_19599.multiPartialDeriv`:
  coordinatewise and multi-index partial derivative operators on `(ι → ℂ) → ℂ`.
* `Papers.arxiv_2406_19599.multiPartialDeriv_ggmgf_eq_integral` and
  `Papers.arxiv_2406_19599.listPartialDeriv_ggmgf_eq_multiPartialDeriv`: identification of
  multi-index partial derivatives of `ggmgf` with tilted moments and symmetry of differentiation
  order.
* `Papers.arxiv_2406_19599.coordDeriv_ggmgf_eq` and
  `Papers.arxiv_2406_19599.coordDeriv_coordDeriv_ggmgf_eq`: first- and second-order partial
  derivative identities (`eq:FirstPartialDerivative`, `eq:SecondPartialDerivative`).
* `Papers.arxiv_2406_19599.tiltedMomentPoly` and
  `Papers.arxiv_2406_19599.integral_prod_pow_mul_cexp_eq_tiltedMomentPoly`: polynomial-exponential
  factorization of multi-index tilted Gaussian moments.
* `Papers.arxiv_2406_19599.multiPartialDeriv_ggmgf_rec` and
  `Papers.arxiv_2406_19599.integral_cexp_mul_prod_pow_rec`: recursive relation for higher-order
  partial derivatives of the GGMGF and tilted Gaussian moments along any `k` with `1 ≤ p k`.
* `Papers.arxiv_2406_19599.nthPartialDerivative_printed_ne`: positive-definite counterexample to
  the `1 < p_k` index-selection claim and unguarded `p = 0` recurrence in Lemma 2.

## Source correspondence

Formalizes Lemma 2 (`\label{lem:NthPartialDerivative}`, Eqs. `eq:ExpectedStateExp`,
`eq:FirstPartialDerivative`, `eq:SecondPartialDerivative`) of Xiourouppa, Mikhin, Humphries, and
Maclean (`arXiv:2406.19599v1`, Section 3.3).

## Formalization Notes

* In Lemma 2 (`\label{lem:NthPartialDerivative}`, `arXiv:2406.19599v1`), the text selects an
  index `k` such that `p_k > 1`, asserting that such an index always exists for `N ≥ 1`. That
  existence claim fails when `N = 1` (so every `p_k ≤ 1`), when `m > 0` with `p = 0` (so the
  partial-derivative order `∑ k, p_k = 0` disagrees with `N = ∑ k, p_k + m`), or when
  `p_k ∈ {0, 1}` for all `k`. Under the paper's convention that `(p_k - 1) * S_{kk}` vanishes when
  `p_k = 1`, the recurrence holds for every index `k` with `1 ≤ p_k`. Here
  `multiPartialDeriv_ggmgf_rec` and `integral_cexp_mul_prod_pow_rec` prove the recurrence under the
  sharp hypothesis `1 ≤ p k`, and `nthPartialDerivative_printed_ne` exhibits an explicit `PosDef`
  witness (`μ = 0`, `S = 1`) refuting both the `1 < p_k` condition and the unguarded `p₀ = 0`,
  `m₀ = 1` formula.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2406_19599

section PartialDerivOps

variable {ι : Type*} [DecidableEq ι]

/-- First partial derivative of `f : (ι → ℂ) → ℂ` with respect to coordinate `k : ι` at `h`. -/
def coordDeriv (k : ι) (f : (ι → ℂ) → ℂ) (h : ι → ℂ) : ℂ :=
  deriv (fun z : ℂ ↦ f (Function.update h k z)) (h k)

/-- Definitional equality for `coordDeriv`. -/
theorem coordDeriv_def (k : ι) (f : (ι → ℂ) → ℂ) :
    coordDeriv k f = fun h : ι → ℂ ↦ deriv (fun z : ℂ ↦ f (Function.update h k z)) (h k) := by
  rfl

/-- Applied formula for `coordDeriv`. -/
@[simp]
theorem coordDeriv_apply (k : ι) (f : (ι → ℂ) → ℂ) (h : ι → ℂ) :
    coordDeriv k f h = deriv (fun z : ℂ ↦ f (Function.update h k z)) (h k) := by
  rfl

/-- Iterated partial derivative of `f : (ι → ℂ) → ℂ` along a coordinate list `ks : List ι`. -/
def listPartialDeriv : List ι → ((ι → ℂ) → ℂ) → (ι → ℂ) → ℂ
  | [], f, h => f h
  | k :: ks, f, h => coordDeriv k (listPartialDeriv ks f) h

/-- Base case of `listPartialDeriv` on the empty coordinate list. -/
@[simp]
theorem listPartialDeriv_nil (f : (ι → ℂ) → ℂ) (h : ι → ℂ) :
    listPartialDeriv [] f h = f h := by
  rfl

/-- Step case of `listPartialDeriv` on `k :: ks`. -/
@[simp]
theorem listPartialDeriv_cons (k : ι) (ks : List ι) (f : (ι → ℂ) → ℂ) (h : ι → ℂ) :
    listPartialDeriv (k :: ks) f h = coordDeriv k (listPartialDeriv ks f) h := by
  rfl

end PartialDerivOps

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_update_eq_pd (h : ι → ℂ) (k : ι) (z : ℂ) (x : EuclideanSpace ℝ ι) :
    z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ) =
      ∑ i, Function.update h k z i * (x i : ℂ) := by
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Function.update h k z i * (x i : ℂ))
    (Finset.mem_univ k), Function.update_self]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

omit [Fintype ι] in
private lemma count_flatMap_replicate_of_nodup {l : List ι} (hl : l.Nodup)
    (p : ι → ℕ) (j : ι) :
    (l.flatMap fun i ↦ List.replicate (p i) i).count j = if j ∈ l then p j else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2,
      List.mem_cons]
    by_cases hja : j = a
    · subst hja; simp [hl.1]
    · simp [hja, Ne.symm hja]

omit [DecidableEq ι] in
/-- Canonical coordinate list realizing a multi-index `p : ι →₀ ℕ`, with `p i` copies of `i`. -/
def multiIndexList (p : ι →₀ ℕ) : List ι :=
  (Finset.univ : Finset ι).toList.flatMap fun i ↦ List.replicate (p i) i

omit [DecidableEq ι] in
/-- Definitional equality for `multiIndexList`. -/
theorem multiIndexList_def (p : ι →₀ ℕ) :
    multiIndexList p =
      (Finset.univ : Finset ι).toList.flatMap fun i ↦ List.replicate (p i) i := by
  rfl

/-- Multiplicity of coordinate `j` in `multiIndexList p` equals `p j`. -/
@[simp]
theorem count_multiIndexList (p : ι →₀ ℕ) (j : ι) :
    (multiIndexList p).count j = p j := by
  simpa [multiIndexList, Finset.mem_toList, Finset.mem_univ] using
    count_flatMap_replicate_of_nodup (Finset.nodup_toList (Finset.univ : Finset ι)) p j

omit [DecidableEq ι] in
/-- Length of `multiIndexList p` equals the total multi-index order `∑ i, p i`. -/
@[simp]
theorem length_multiIndexList (p : ι →₀ ℕ) :
    (multiIndexList p).length = ∑ i, p i := by
  rw [multiIndexList, List.length_flatMap]
  simp

/-- Multi-index partial derivative `∂^(∑ i, p i) f / (∏ i, ∂h_i^{p i})` at `h : ι → ℂ`. -/
def multiPartialDeriv (p : ι →₀ ℕ) (f : (ι → ℂ) → ℂ) (h : ι → ℂ) : ℂ :=
  listPartialDeriv (multiIndexList p) f h

/-- Definitional equality for `multiPartialDeriv`. -/
theorem multiPartialDeriv_def (p : ι →₀ ℕ) (f : (ι → ℂ) → ℂ) :
    multiPartialDeriv p f = listPartialDeriv (multiIndexList p) f := by
  rfl

/-- Applied formula for `multiPartialDeriv`. -/
theorem multiPartialDeriv_apply (p : ι →₀ ℕ) (f : (ι → ℂ) → ℂ) (h : ι → ℂ) :
    multiPartialDeriv p f h = listPartialDeriv (multiIndexList p) f h := by
  rfl

/-- Zero-order multi-index partial derivative evaluates `f` without differentiation. -/
@[simp]
theorem multiPartialDeriv_zero (f : (ι → ℂ) → ℂ) (h : ι → ℂ) :
    multiPartialDeriv 0 f h = f h := by
  have hempty : multiIndexList (0 : ι →₀ ℕ) = [] := by
    rw [multiIndexList, List.flatMap_eq_nil_iff]
    intro i _
    simp
  simp [multiPartialDeriv, hempty]

/-- Applying `listPartialDeriv ks` to the multivariate Gaussian GGMGF integral produces the tilted
monomial expectation `∫ x, (∏ i, x_i^{ks.count i}) * exp (∑ i, h_i x_i) ∂ν`. -/
theorem listPartialDeriv_integral_cexp_eq
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (ks : List ι) :
    listPartialDeriv ks
        (fun h : ι → ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
          Complex.exp (∑ i, h i * (x i : ℂ)) ∂(multivariateGaussian μ S)) =
      fun h : ι → ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
        (∏ i, (x i : ℂ) ^ ks.count i) * Complex.exp (∑ i, h i * (x i : ℂ))
        ∂(multivariateGaussian μ S) := by
  induction ks with
  | nil =>
    ext h
    simp
  | cons k ks ih =>
    ext h
    simp only [listPartialDeriv_cons, coordDeriv_apply, ih]
    have hd := (hasDerivAt_integral_prod_pow_mul_cexp μ S (fun i ↦ ks.count i) k h).deriv
    have hfn : (fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
        (∏ i, (x i : ℂ) ^ ks.count i) *
          Complex.exp (∑ i, Function.update h k z i * (x i : ℂ))
        ∂(multivariateGaussian μ S)) =
        fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
          (∏ i, (x i : ℂ) ^ ks.count i) *
            Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
          ∂(multivariateGaussian μ S) := by
      ext z
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [← sum_update_eq_pd])
    rw [hfn, hd]
    refine integral_congr_ae (ae_of_all _ fun x ↦ congrArg (· * _)
      (Finset.prod_congr rfl fun i _ ↦ ?_))
    by_cases hik : i = k
    · simp [hik]
    · simp [hik, Ne.symm hik]

/-- Multi-index partial derivative of the closed-form GGMGF `ggmgf μ S` equals the tilted Gaussian
moment `∫ x, exp (∑ i, h i * x i) * ∏ i, x_i^{p_i} ∂(multivariateGaussian μ S)`. -/
theorem multiPartialDeriv_ggmgf_eq_integral
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (p : ι →₀ ℕ) (h : ι → ℂ) :
    multiPartialDeriv p (ggmgf μ S) h =
      ∫ x : EuclideanSpace ℝ ι,
        Complex.exp (∑ i, h i * (x i : ℂ)) * (∏ i, (x i : ℂ) ^ p i)
        ∂(multivariateGaussian μ S) := by
  have hmgf_eq : ggmgf μ S = fun h' : ι → ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
      Complex.exp (∑ i, h' i * (x i : ℂ)) ∂(multivariateGaussian μ S) := by
    ext h'
    exact (generalisedGaussianMGF_eq_ggmgf μ hS h').symm
  rw [multiPartialDeriv_apply, hmgf_eq, listPartialDeriv_integral_cexp_eq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [count_multiIndexList, mul_comm]

/-- Symmetry of mixed partial derivatives of `ggmgf μ S`: any coordinate list `ks` with
multiplicity `∀ i, ks.count i = p i` agrees with `multiPartialDeriv p (ggmgf μ S)`. -/
theorem listPartialDeriv_ggmgf_eq_multiPartialDeriv
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (ks : List ι) (p : ι →₀ ℕ) (hcount : ∀ i, ks.count i = p i) (h : ι → ℂ) :
    listPartialDeriv ks (ggmgf μ S) h = multiPartialDeriv p (ggmgf μ S) h := by
  have hmgf_eq : ggmgf μ S = fun h' : ι → ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
      Complex.exp (∑ i, h' i * (x i : ℂ)) ∂(multivariateGaussian μ S) := by
    ext h'
    exact (generalisedGaussianMGF_eq_ggmgf μ hS h').symm
  rw [multiPartialDeriv_apply, hmgf_eq, listPartialDeriv_integral_cexp_eq,
    listPartialDeriv_integral_cexp_eq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp_rw [hcount, count_multiIndexList]

/-- First-order partial derivative identity (`eq:FirstPartialDerivative`):
`∂Φ/∂h_k = (μ_k + ∑ j, S_{kj} h_j) * Φ(h)`. -/
theorem coordDeriv_ggmgf_eq
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (h : ι → ℂ) (k : ι) :
    coordDeriv k (ggmgf μ S) h = ((μ k : ℂ) + ∑ j, (S k j : ℂ) * h j) * ggmgf μ S h :=
  (hasDerivAt_ggmgf μ hS h k).deriv

/-- Differentiating `multiPartialDeriv p (ggmgf μ S)` with respect to `h_m` increases the `m`-th
multi-index entry by `1`. -/
theorem coordDeriv_multiPartialDeriv_ggmgf
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (p : ι →₀ ℕ) (m : ι) (h : ι → ℂ) :
    coordDeriv m (multiPartialDeriv p (ggmgf μ S)) h =
      multiPartialDeriv (p + Finsupp.single m (1 : ℕ)) (ggmgf μ S) h := by
  change listPartialDeriv (m :: multiIndexList p) (ggmgf μ S) h = _
  refine listPartialDeriv_ggmgf_eq_multiPartialDeriv μ hS _ _ (fun i ↦ ?_) h
  by_cases him : i = m
  · simp [him]
  · simp [him, Ne.symm him]

/-- Second-order partial derivative identity (`eq:SecondPartialDerivative`):
`∂²Φ/(∂h_k ∂h_j) = S_{jk} * Φ(h) + (μ_k + ∑ l, S_{kl} h_l) * ∂Φ/∂h_j`. -/
theorem coordDeriv_coordDeriv_ggmgf_eq
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (h : ι → ℂ) (k j : ι) :
    coordDeriv k (coordDeriv j (ggmgf μ S)) h =
      (S j k : ℂ) * ggmgf μ S h +
        ((μ k : ℂ) + ∑ l, (S k l : ℂ) * h l) * coordDeriv j (ggmgf μ S) h := by
  have hfun : coordDeriv j (ggmgf μ S) =
      fun h' : ι → ℂ ↦ ((μ j : ℂ) + ∑ l, (S j l : ℂ) * h' l) * ggmgf μ S h' := by
    ext h'
    exact coordDeriv_ggmgf_eq μ hS h' j
  conv_lhs => rw [coordDeriv_apply, hfun]
  have hd_lin : HasDerivAt
      (fun z : ℂ ↦ (μ j : ℂ) + ∑ l, (S j l : ℂ) * Function.update h k z l)
      (S j k : ℂ) (h k) := by
    have heq : (fun z : ℂ ↦ (μ j : ℂ) + ∑ l, (S j l : ℂ) * Function.update h k z l) =
        fun z : ℂ ↦ (S j k : ℂ) * z +
          ((μ j : ℂ) + ∑ l ∈ Finset.univ.erase k, (S j l : ℂ) * h l) := by
      ext z
      rw [← Finset.add_sum_erase Finset.univ
        (fun l ↦ (S j l : ℂ) * Function.update h k z l) (Finset.mem_univ k),
        Function.update_self]
      have hrest : ∑ l ∈ Finset.univ.erase k, (S j l : ℂ) * Function.update h k z l =
          ∑ l ∈ Finset.univ.erase k, (S j l : ℂ) * h l :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [hrest]; ring
    rw [heq]
    simpa using ((hasDerivAt_id (h k)).const_mul (S j k : ℂ)).add_const
      ((μ j : ℂ) + ∑ l ∈ Finset.univ.erase k, (S j l : ℂ) * h l)
  have hd_prod := hd_lin.fun_mul (hasDerivAt_ggmgf μ hS h k)
  simp only [Function.update_eq_self] at hd_prod
  rw [hd_prod.deriv, coordDeriv_ggmgf_eq μ hS h j]
  ring

omit [DecidableEq ι] in
private lemma sum_sub_single_lt {p : ι →₀ ℕ} {k : ι} (hk : 1 ≤ p k) :
    ∑ i, (p - Finsupp.single k (1 : ℕ)) i < ∑ i, p i := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun i ↦ p i) (Finset.mem_univ k)]
  have hrest : ∑ j ∈ Finset.univ.erase k, (p - Finsupp.single k (1 : ℕ)) j =
      ∑ j ∈ Finset.univ.erase k, p j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hrest]; simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]; omega

omit [DecidableEq ι] in
private lemma sum_sub_le (q r : ι →₀ ℕ) : ∑ i, (q - r) i ≤ ∑ i, q i :=
  Finset.sum_le_sum fun i _ ↦ Nat.sub_le (q i) (r i)

omit [DecidableEq ι] in
/-- Recursive polynomial factor `tiltedMomentPoly μ S p h` such that
`∫ x, (∏ i, (x i : ℂ) ^ p i) * exp (∑ i, h i * x i) ∂(multivariateGaussian μ S)` equals
`tiltedMomentPoly μ S p h * ggmgf μ S h`. -/
def tiltedMomentPoly (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (p : ι →₀ ℕ) (h : ι → ℂ) : ℂ :=
  WellFounded.fix (InvImage.wf (fun q : ι →₀ ℕ ↦ ∑ i, q i) Nat.lt_wfRel.wf)
    (fun (p : ι →₀ ℕ) (rec : ∀ q, (∑ i, q i) < (∑ i, p i) → (ι → ℂ) → ℂ) (h : ι → ℂ) ↦
      if hk : ∃ k, 1 ≤ p k then
        let k := Classical.choose hk
        let q := p - Finsupp.single k (1 : ℕ)
        ((μ k : ℂ) + ∑ j, (S k j : ℂ) * h j) *
            rec q (sum_sub_single_lt (Classical.choose_spec hk)) h +
          ∑ j, (q j : ℂ) * (S j k : ℂ) *
            rec (q - Finsupp.single j (1 : ℕ))
              ((sum_sub_le q (Finsupp.single j (1 : ℕ))).trans_lt
                (sum_sub_single_lt (Classical.choose_spec hk))) h
      else 1)
    p h

omit [DecidableEq ι] in
/-- At the zero multi-index `0`, `tiltedMomentPoly` evaluates to `1`. -/
@[simp]
theorem tiltedMomentPoly_zero (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (h : ι → ℂ) :
    tiltedMomentPoly μ S 0 h = 1 := by
  rw [tiltedMomentPoly, WellFounded.fix_eq]; simp

private lemma tiltedMomentPoly_step_of_deriv
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (r : ι →₀ ℕ) (h : ι → ℂ) (k : ι) (_hk : 1 ≤ r k)
    (hrA : ∫ x : EuclideanSpace ℝ ι,
      (∏ i, (x i : ℂ) ^ r i) * Complex.exp (∑ i, h i * (x i : ℂ))
      ∂(multivariateGaussian μ S) =
      tiltedMomentPoly μ S r h * ggmgf μ S h)
    (hsA : ∀ z : ℂ, ∫ x : EuclideanSpace ℝ ι,
      (∏ i, (x i : ℂ) ^ ((r - Finsupp.single k (1 : ℕ)) i)) *
        Complex.exp (∑ i, Function.update h k z i * (x i : ℂ))
      ∂(multivariateGaussian μ S) =
      tiltedMomentPoly μ S (r - Finsupp.single k (1 : ℕ)) (Function.update h k z) *
        ggmgf μ S (Function.update h k z))
    (hsB : HasDerivAt
      (fun z : ℂ ↦ tiltedMomentPoly μ S (r - Finsupp.single k (1 : ℕ)) (Function.update h k z))
      (∑ j, ((r - Finsupp.single k (1 : ℕ)) j : ℂ) * (S j k : ℂ) *
        tiltedMomentPoly μ S ((r - Finsupp.single k (1 : ℕ)) - Finsupp.single j (1 : ℕ)) h)
      (h k)) :
    tiltedMomentPoly μ S r h =
      ((μ k : ℂ) + ∑ j, (S k j : ℂ) * h j) *
          tiltedMomentPoly μ S (r - Finsupp.single k (1 : ℕ)) h +
        ∑ j, ((r - Finsupp.single k (1 : ℕ)) j : ℂ) * (S j k : ℂ) *
          tiltedMomentPoly μ S ((r - Finsupp.single k (1 : ℕ)) - Finsupp.single j (1 : ℕ)) h := by
  let s := r - Finsupp.single k (1 : ℕ)
  have hd1 := hsB.fun_mul (hasDerivAt_ggmgf μ hS h k)
  simp only [Function.update_eq_self] at hd1
  have heq_fn : (fun z : ℂ ↦ tiltedMomentPoly μ S s (Function.update h k z) *
        ggmgf μ S (Function.update h k z)) =
      fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
        (∏ i, (x i : ℂ) ^ s i) *
          Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
        ∂(multivariateGaussian μ S) := by
    ext z; rw [← hsA z]
    exact integral_congr_ae (ae_of_all _ fun x ↦
      congrArg ((∏ i, (x i : ℂ) ^ s i) * Complex.exp ·) (sum_update_eq_pd h k z x).symm)
  have hd2 := hasDerivAt_integral_prod_pow_mul_cexp μ S s k h
  have hr_pow : ∀ i, s i + (if i = k then 1 else 0) = r i := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp only [s, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
        ↓reduceIte]; omega
    · simp only [s, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hik, hik,
        ↓reduceIte, Nat.sub_zero, add_zero]
  simp_rw [← heq_fn, hr_pow] at hd2
  have huniq := hd2.unique hd1; rw [hrA] at huniq
  have hlin_eq :
      (∑ j, (s j : ℂ) * (S j k : ℂ) * tiltedMomentPoly μ S (s - Finsupp.single j (1 : ℕ)) h) *
          ggmgf μ S h +
        tiltedMomentPoly μ S s h *
          (((μ k : ℂ) + ∑ j, (S k j : ℂ) * h j) * ggmgf μ S h) =
      (((μ k : ℂ) + ∑ j, (S k j : ℂ) * h j) * tiltedMomentPoly μ S s h +
        ∑ j, (s j : ℂ) * (S j k : ℂ) * tiltedMomentPoly μ S (s - Finsupp.single j (1 : ℕ)) h) *
          ggmgf μ S h := by ring
  rw [hlin_eq] at huniq
  exact mul_right_cancel₀ (by rw [ggmgf_apply]; exact Complex.exp_ne_zero _) huniq

private lemma tiltedMomentPoly_and_integral_aux
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∀ (n : ℕ) (p : ι →₀ ℕ), (∑ i, p i) = n →
      (∀ h : ι → ℂ,
        ∫ x : EuclideanSpace ℝ ι,
          (∏ i, (x i : ℂ) ^ p i) * Complex.exp (∑ i, h i * (x i : ℂ))
          ∂(multivariateGaussian μ S) =
        tiltedMomentPoly μ S p h * ggmgf μ S h) ∧
      (∀ (h : ι → ℂ) (k : ι),
        HasDerivAt (fun z : ℂ ↦ tiltedMomentPoly μ S p (Function.update h k z))
          (∑ j, (p j : ℂ) * (S j k : ℂ) *
            tiltedMomentPoly μ S (p - Finsupp.single j (1 : ℕ)) h)
          (h k)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp
    have ihA : ∀ (q : ι →₀ ℕ), (∑ i, q i) < n → ∀ h : ι → ℂ,
        ∫ x : EuclideanSpace ℝ ι,
          (∏ i, (x i : ℂ) ^ q i) * Complex.exp (∑ i, h i * (x i : ℂ))
          ∂(multivariateGaussian μ S) =
        tiltedMomentPoly μ S q h * ggmgf μ S h :=
      fun q hq ↦ (ih (∑ i, q i) hq q rfl).1
    have ihB : ∀ (q : ι →₀ ℕ), (∑ i, q i) < n → ∀ (h : ι → ℂ) (k : ι),
        HasDerivAt (fun z : ℂ ↦ tiltedMomentPoly μ S q (Function.update h k z))
          (∑ j, (q j : ℂ) * (S j k : ℂ) *
            tiltedMomentPoly μ S (q - Finsupp.single j (1 : ℕ)) h)
          (h k) :=
      fun q hq ↦ (ih (∑ i, q i) hq q rfl).2
    have ihC : ∀ (r : ι →₀ ℕ), (∑ i, r i) < n → ∀ (h : ι → ℂ) (k : ι), 1 ≤ r k →
        tiltedMomentPoly μ S r h =
          ((μ k : ℂ) + ∑ j, (S k j : ℂ) * h j) *
              tiltedMomentPoly μ S (r - Finsupp.single k (1 : ℕ)) h +
            ∑ j, ((r - Finsupp.single k (1 : ℕ)) j : ℂ) * (S j k : ℂ) *
              tiltedMomentPoly μ S
                ((r - Finsupp.single k (1 : ℕ)) - Finsupp.single j (1 : ℕ)) h := by
      intro r hr h k hk
      have hs_lt : (∑ i, (r - Finsupp.single k (1 : ℕ)) i) < n :=
        (sum_sub_single_lt hk).trans hr
      exact tiltedMomentPoly_step_of_deriv μ hS r h k hk (ihA r hr h)
        (fun z ↦ ihA _ hs_lt (Function.update h k z)) (ihB _ hs_lt h k)
    by_cases hp0 : p = 0
    · subst hp0
      refine ⟨fun h ↦ ?_, fun h k ↦ ?_⟩
      · simpa [tiltedMomentPoly_zero] using generalisedGaussianMGF_eq_ggmgf μ hS h
      · simpa [tiltedMomentPoly_zero] using hasDerivAt_const (h k) (1 : ℂ)
    · have hk : ∃ k, 1 ≤ p k := by
        by_contra hnone; push Not at hnone
        exact hp0 (Finsupp.ext fun i ↦ Nat.lt_one_iff.mp (hnone i))
      let k₀ := Classical.choose hk
      have hk₀ : 1 ≤ p k₀ := Classical.choose_spec hk
      let q := p - Finsupp.single k₀ (1 : ℕ)
      have hq_lt : (∑ i, q i) < n := hp ▸ sum_sub_single_lt hk₀
      have hpoly_def : ∀ h : ι → ℂ, tiltedMomentPoly μ S p h =
          ((μ k₀ : ℂ) + ∑ j, (S k₀ j : ℂ) * h j) * tiltedMomentPoly μ S q h +
            ∑ j, (q j : ℂ) * (S j k₀ : ℂ) *
              tiltedMomentPoly μ S (q - Finsupp.single j (1 : ℕ)) h := fun h ↦ by
        rw [tiltedMomentPoly, WellFounded.fix_eq]; simp only [hk, ↓reduceDIte]; rfl
      have partA : ∀ h : ι → ℂ,
          ∫ x : EuclideanSpace ℝ ι,
            (∏ i, (x i : ℂ) ^ p i) * Complex.exp (∑ i, h i * (x i : ℂ))
            ∂(multivariateGaussian μ S) =
          tiltedMomentPoly μ S p h * ggmgf μ S h := fun h ↦ by
        have hd1 := (ihB q hq_lt h k₀).fun_mul (hasDerivAt_ggmgf μ hS h k₀)
        simp only [Function.update_eq_self] at hd1
        have heq_fn : (fun z : ℂ ↦ tiltedMomentPoly μ S q (Function.update h k₀ z) *
              ggmgf μ S (Function.update h k₀ z)) =
            fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
              (∏ i, (x i : ℂ) ^ q i) *
                Complex.exp (z * (x k₀ : ℂ) + ∑ j ∈ Finset.univ.erase k₀, h j * (x j : ℂ))
              ∂(multivariateGaussian μ S) := by
          ext z; rw [← ihA q hq_lt (Function.update h k₀ z)]
          exact integral_congr_ae (ae_of_all _ fun x ↦
            congrArg ((∏ i, (x i : ℂ) ^ q i) * Complex.exp ·) (sum_update_eq_pd h k₀ z x).symm)
        have hd2 := hasDerivAt_integral_prod_pow_mul_cexp μ S q k₀ h
        have hp_pow : ∀ i, q i + (if i = k₀ then 1 else 0) = p i := fun i ↦ by
          by_cases hik : i = k₀
          · subst hik; simp only [q, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
              ↓reduceIte]; omega
          · simp only [q, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hik, hik,
              ↓reduceIte, Nat.sub_zero, add_zero]
        simp_rw [← heq_fn, hp_pow] at hd2
        rw [hd2.unique hd1, hpoly_def h]; ring
      refine ⟨partA, fun h k ↦ ?_⟩
      simp_rw [hpoly_def]
      have hd_lin : HasDerivAt
          (fun z : ℂ ↦ (μ k₀ : ℂ) + ∑ j, (S k₀ j : ℂ) * Function.update h k z j)
          (S k₀ k : ℂ) (h k) := by
        have heq : (fun z : ℂ ↦ (μ k₀ : ℂ) + ∑ j, (S k₀ j : ℂ) * Function.update h k z j) =
            fun z : ℂ ↦ (S k₀ k : ℂ) * z +
              ((μ k₀ : ℂ) + ∑ j ∈ Finset.univ.erase k, (S k₀ j : ℂ) * h j) := by
          ext z; rw [← Finset.add_sum_erase Finset.univ
            (fun j ↦ (S k₀ j : ℂ) * Function.update h k z j) (Finset.mem_univ k),
            Function.update_self]
          have hrest : ∑ j ∈ Finset.univ.erase k, (S k₀ j : ℂ) * Function.update h k z j =
              ∑ j ∈ Finset.univ.erase k, (S k₀ j : ℂ) * h j :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest]; ring
        rw [heq]
        simpa using ((hasDerivAt_id (h k)).const_mul (S k₀ k : ℂ)).add_const
          ((μ k₀ : ℂ) + ∑ j ∈ Finset.univ.erase k, (S k₀ j : ℂ) * h j)
      have hd_first := hd_lin.fun_mul (ihB q hq_lt h k)
      simp only [Function.update_eq_self] at hd_first
      have hd_sum : HasDerivAt
          (fun z : ℂ ↦ ∑ j, (q j : ℂ) * (S j k₀ : ℂ) *
            tiltedMomentPoly μ S (q - Finsupp.single j (1 : ℕ)) (Function.update h k z))
          (∑ j, (q j : ℂ) * (S j k₀ : ℂ) *
            ∑ l, ((q - Finsupp.single j (1 : ℕ)) l : ℂ) * (S l k : ℂ) *
              tiltedMomentPoly μ S
                ((q - Finsupp.single j (1 : ℕ)) - Finsupp.single l (1 : ℕ)) h)
          (h k) := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hqj_lt : (∑ i, (q - Finsupp.single j (1 : ℕ)) i) < n :=
          (sum_sub_le q (Finsupp.single j (1 : ℕ))).trans_lt hq_lt
        exact (ihB (q - Finsupp.single j (1 : ℕ)) hqj_lt h k).const_mul
          ((q j : ℂ) * (S j k₀ : ℂ))
      have hd_tot := hd_first.fun_add hd_sum
      have hrhs_eq :
          ((S k₀ k : ℂ) * tiltedMomentPoly μ S q h +
              ((μ k₀ : ℂ) + ∑ j, (S k₀ j : ℂ) * h j) *
                ∑ j, (q j : ℂ) * (S j k : ℂ) *
                  tiltedMomentPoly μ S (q - Finsupp.single j (1 : ℕ)) h) +
            ∑ j, (q j : ℂ) * (S j k₀ : ℂ) *
              ∑ l, ((q - Finsupp.single j (1 : ℕ)) l : ℂ) * (S l k : ℂ) *
                tiltedMomentPoly μ S
                  ((q - Finsupp.single j (1 : ℕ)) - Finsupp.single l (1 : ℕ)) h =
          ∑ l, (p l : ℂ) * (S l k : ℂ) *
            tiltedMomentPoly μ S (p - Finsupp.single l (1 : ℕ)) h := by
        have hswap :
            (∑ j, (q j : ℂ) * (S j k₀ : ℂ) *
              ∑ l, ((q - Finsupp.single j (1 : ℕ)) l : ℂ) * (S l k : ℂ) *
                tiltedMomentPoly μ S
                  ((q - Finsupp.single j (1 : ℕ)) - Finsupp.single l (1 : ℕ)) h) =
            ∑ l, (q l : ℂ) * (S l k : ℂ) *
              ∑ j, ((q - Finsupp.single l (1 : ℕ)) j : ℂ) * (S j k₀ : ℂ) *
                tiltedMomentPoly μ S
                  ((q - Finsupp.single l (1 : ℕ)) - Finsupp.single j (1 : ℕ)) h := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hcomm_sub : (q - Finsupp.single j (1 : ℕ)) - Finsupp.single l (1 : ℕ) =
              (q - Finsupp.single l (1 : ℕ)) - Finsupp.single j (1 : ℕ) :=
            tsub_right_comm
          have hcoeff : (q j : ℂ) * ((q - Finsupp.single j (1 : ℕ)) l : ℂ) =
              (q l : ℂ) * ((q - Finsupp.single l (1 : ℕ)) j : ℂ) := by
            by_cases hjl : j = l
            · subst hjl; rfl
            · simp [hjl, Ne.symm hjl]; ring
          rw [hcomm_sub]
          calc (q j : ℂ) * (S j k₀ : ℂ) *
                  (((q - Finsupp.single j (1 : ℕ)) l : ℂ) * (S l k : ℂ) *
                    tiltedMomentPoly μ S
                      ((q - Finsupp.single l (1 : ℕ)) - Finsupp.single j (1 : ℕ)) h)
              = ((q j : ℂ) * ((q - Finsupp.single j (1 : ℕ)) l : ℂ)) *
                  (S j k₀ : ℂ) * (S l k : ℂ) *
                  tiltedMomentPoly μ S
                    ((q - Finsupp.single l (1 : ℕ)) - Finsupp.single j (1 : ℕ)) h := by ring
            _ = ((q l : ℂ) * ((q - Finsupp.single l (1 : ℕ)) j : ℂ)) *
                  (S j k₀ : ℂ) * (S l k : ℂ) *
                  tiltedMomentPoly μ S
                    ((q - Finsupp.single l (1 : ℕ)) - Finsupp.single j (1 : ℕ)) h := by
                rw [hcoeff]
            _ = (q l : ℂ) * (S l k : ℂ) *
                  (((q - Finsupp.single l (1 : ℕ)) j : ℂ) * (S j k₀ : ℂ) *
                    tiltedMomentPoly μ S
                      ((q - Finsupp.single l (1 : ℕ)) - Finsupp.single j (1 : ℕ)) h) := by
                ring
        have hfold :
            ((μ k₀ : ℂ) + ∑ j, (S k₀ j : ℂ) * h j) *
                (∑ l, (q l : ℂ) * (S l k : ℂ) *
                  tiltedMomentPoly μ S (q - Finsupp.single l (1 : ℕ)) h) +
              (∑ l, (q l : ℂ) * (S l k : ℂ) *
                ∑ j, ((q - Finsupp.single l (1 : ℕ)) j : ℂ) * (S j k₀ : ℂ) *
                  tiltedMomentPoly μ S
                    ((q - Finsupp.single l (1 : ℕ)) - Finsupp.single j (1 : ℕ)) h) =
            ∑ l, (q l : ℂ) * (S l k : ℂ) *
              tiltedMomentPoly μ S (p - Finsupp.single l (1 : ℕ)) h := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases hql : q l = 0
          · simp [hql]
          · have hql1 : 1 ≤ q l := Nat.pos_of_ne_zero hql
            have hpk₀ : 1 ≤ (p - Finsupp.single l (1 : ℕ)) k₀ := by
              by_cases hlk : l = k₀
              · subst hlk
                simp only [q, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at hql1 ⊢
                omega
              · simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne (Ne.symm hlk),
                  Nat.sub_zero]
                exact hk₀
            have hpl1 : 1 ≤ p l := by
              by_cases hlk : l = k₀
              · subst hlk; exact hk₀
              · simpa [q, hlk] using hql1
            have hsub_eq : (p - Finsupp.single l (1 : ℕ)) - Finsupp.single k₀ (1 : ℕ) =
                q - Finsupp.single l (1 : ℕ) :=
              tsub_right_comm
            have hrec_l := ihC (p - Finsupp.single l (1 : ℕ))
              (hp ▸ sum_sub_single_lt hpl1) h k₀ hpk₀
            rw [hsub_eq] at hrec_l
            rw [hrec_l]
            ring
        rw [hswap]
        calc (S k₀ k : ℂ) * tiltedMomentPoly μ S q h +
                (((μ k₀ : ℂ) + ∑ j, (S k₀ j : ℂ) * h j) *
                  ∑ j, (q j : ℂ) * (S j k : ℂ) *
                    tiltedMomentPoly μ S (q - Finsupp.single j (1 : ℕ)) h) +
                ∑ l, (q l : ℂ) * (S l k : ℂ) *
                  ∑ j, ((q - Finsupp.single l (1 : ℕ)) j : ℂ) * (S j k₀ : ℂ) *
                    tiltedMomentPoly μ S
                      ((q - Finsupp.single l (1 : ℕ)) - Finsupp.single j (1 : ℕ)) h
            = (S k₀ k : ℂ) * tiltedMomentPoly μ S q h +
                ∑ l, (q l : ℂ) * (S l k : ℂ) *
                  tiltedMomentPoly μ S (p - Finsupp.single l (1 : ℕ)) h := by
              rw [add_assoc, hfold]
          _ = ∑ l, (p l : ℂ) * (S l k : ℂ) *
                tiltedMomentPoly μ S (p - Finsupp.single l (1 : ℕ)) h := by
              rw [← Finset.add_sum_erase Finset.univ
                (fun l ↦ (q l : ℂ) * (S l k : ℂ) *
                  tiltedMomentPoly μ S (p - Finsupp.single l (1 : ℕ)) h)
                (Finset.mem_univ k₀),
                ← Finset.add_sum_erase Finset.univ
                (fun l ↦ (p l : ℂ) * (S l k : ℂ) *
                  tiltedMomentPoly μ S (p - Finsupp.single l (1 : ℕ)) h)
                (Finset.mem_univ k₀)]
              have hrest :
                  ∑ l ∈ Finset.univ.erase k₀,
                    (q l : ℂ) * (S l k : ℂ) *
                      tiltedMomentPoly μ S (p - Finsupp.single l (1 : ℕ)) h =
                  ∑ l ∈ Finset.univ.erase k₀,
                    (p l : ℂ) * (S l k : ℂ) *
                      tiltedMomentPoly μ S (p - Finsupp.single l (1 : ℕ)) h := by
                refine Finset.sum_congr rfl fun l hl ↦ ?_
                simp [q, Finset.ne_of_mem_erase hl]
              rw [hrest, ← add_assoc]
              have hqk₀ : ((q k₀ : ℂ) + 1) = (p k₀ : ℂ) := by
                simp only [q, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
                exact_mod_cast Nat.sub_add_cancel hk₀
              congr 1
              calc (S k₀ k : ℂ) * tiltedMomentPoly μ S q h +
                      (q k₀ : ℂ) * (S k₀ k : ℂ) * tiltedMomentPoly μ S q h
                  = ((q k₀ : ℂ) + 1) * (S k₀ k : ℂ) * tiltedMomentPoly μ S q h := by ring
                _ = (p k₀ : ℂ) * (S k₀ k : ℂ) * tiltedMomentPoly μ S q h := by rw [hqk₀]
      rwa [hrhs_eq] at hd_tot

/-- Every multi-index tilted Gaussian moment factors as `tiltedMomentPoly μ S p h` times the
generalised Gaussian moment-generating function. -/
theorem integral_prod_pow_mul_cexp_eq_tiltedMomentPoly
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (p : ι →₀ ℕ) (h : ι → ℂ) :
    ∫ x : EuclideanSpace ℝ ι,
      (∏ i, (x i : ℂ) ^ p i) * Complex.exp (∑ i, h i * (x i : ℂ))
      ∂(multivariateGaussian μ S) =
    tiltedMomentPoly μ S p h *
      Complex.exp ((∑ i, (μ i : ℂ) * h i) +
        (1 / 2 : ℂ) * ∑ i, ∑ j, h i * (S i j : ℂ) * h j) := by
  simpa only [ggmgf_apply, ggmgfExponent_apply] using
    (tiltedMomentPoly_and_integral_aux μ hS (∑ i, p i) p rfl).1 h

/-- Recurrence relation for the tilted moment polynomial along any coordinate `k` with `1 ≤ p k`. -/
theorem tiltedMomentPoly_rec
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (p : ι →₀ ℕ) (h : ι → ℂ) (k : ι) (hk : 1 ≤ p k) :
    tiltedMomentPoly μ S p h =
      ((μ k : ℂ) + ∑ j, (S k j : ℂ) * h j) *
          tiltedMomentPoly μ S (p - Finsupp.single k (1 : ℕ)) h +
        ((p k - 1 : ℕ) : ℂ) * (S k k : ℂ) *
          tiltedMomentPoly μ S (p - Finsupp.single k (2 : ℕ)) h +
        ∑ j ∈ Finset.univ.erase k,
          (p j : ℂ) * (S j k : ℂ) *
            tiltedMomentPoly μ S
              (p - Finsupp.single j (1 : ℕ) - Finsupp.single k (1 : ℕ)) h := by
  let q := p - Finsupp.single k (1 : ℕ)
  have hstep := tiltedMomentPoly_step_of_deriv μ hS p h k hk
    (by simpa only [ggmgf_apply, ggmgfExponent_apply] using
      integral_prod_pow_mul_cexp_eq_tiltedMomentPoly μ hS p h)
    (fun z ↦ by simpa only [ggmgf_apply, ggmgfExponent_apply] using
      integral_prod_pow_mul_cexp_eq_tiltedMomentPoly μ hS q (Function.update h k z))
    ((tiltedMomentPoly_and_integral_aux μ hS (∑ i, q i) q rfl).2 h k)
  rw [hstep, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ (q j : ℂ) * (S j k : ℂ) * tiltedMomentPoly μ S (q - Finsupp.single j (1 : ℕ)) h)
    (Finset.mem_univ k)]
  have hq2 : q - Finsupp.single k (1 : ℕ) = p - Finsupp.single k (2 : ℕ) := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [q]; omega
    · simp [q, hik]
  have hrest :
      ∑ j ∈ Finset.univ.erase k,
        (q j : ℂ) * (S j k : ℂ) * tiltedMomentPoly μ S (q - Finsupp.single j (1 : ℕ)) h =
      ∑ j ∈ Finset.univ.erase k,
        (p j : ℂ) * (S j k : ℂ) *
          tiltedMomentPoly μ S (p - Finsupp.single j (1 : ℕ) - Finsupp.single k (1 : ℕ)) h := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    rw [tsub_right_comm]
    simp [q, hjk]
  rw [hq2, hrest]
  simp only [q, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
  ring

/-- Recursive relation for higher-order exponentially tilted moments of a multivariate Gaussian
distribution along any coordinate `k` with `1 ≤ p k`. -/
theorem integral_cexp_mul_prod_pow_rec
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (p : ι →₀ ℕ) (h : ι → ℂ) (k : ι) (hk : 1 ≤ p k) :
    ∫ x : EuclideanSpace ℝ ι,
      Complex.exp (∑ i, h i * (x i : ℂ)) * (∏ i, (x i : ℂ) ^ p i)
      ∂(multivariateGaussian μ S) =
    ((μ k : ℂ) + ∑ j, (S k j : ℂ) * h j) *
        ∫ x : EuclideanSpace ℝ ι,
          Complex.exp (∑ i, h i * (x i : ℂ)) *
            (∏ i, (x i : ℂ) ^ ((p - Finsupp.single k (1 : ℕ)) i))
          ∂(multivariateGaussian μ S) +
      ((p k - 1 : ℕ) : ℂ) * (S k k : ℂ) *
        ∫ x : EuclideanSpace ℝ ι,
          Complex.exp (∑ i, h i * (x i : ℂ)) *
            (∏ i, (x i : ℂ) ^ ((p - Finsupp.single k (2 : ℕ)) i))
          ∂(multivariateGaussian μ S) +
      ∑ j ∈ Finset.univ.erase k,
        (p j : ℂ) * (S j k : ℂ) *
          ∫ x : EuclideanSpace ℝ ι,
            Complex.exp (∑ i, h i * (x i : ℂ)) *
              (∏ i, (x i : ℂ) ^ ((p - Finsupp.single j (1 : ℕ) - Finsupp.single k (1 : ℕ)) i))
            ∂(multivariateGaussian μ S) := by
  have hint : ∀ q : ι →₀ ℕ,
      (∫ x : EuclideanSpace ℝ ι,
        Complex.exp (∑ i, h i * (x i : ℂ)) * (∏ i, (x i : ℂ) ^ q i)
        ∂(multivariateGaussian μ S)) =
      tiltedMomentPoly μ S q h * ggmgf μ S h := by
    intro q
    have hcomm : (∫ x : EuclideanSpace ℝ ι,
        Complex.exp (∑ i, h i * (x i : ℂ)) * (∏ i, (x i : ℂ) ^ q i)
        ∂(multivariateGaussian μ S)) =
        ∫ x : EuclideanSpace ℝ ι,
          (∏ i, (x i : ℂ) ^ q i) * Complex.exp (∑ i, h i * (x i : ℂ))
          ∂(multivariateGaussian μ S) :=
      integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    rw [hcomm]
    simpa only [ggmgf_apply, ggmgfExponent_apply] using
      integral_prod_pow_mul_cexp_eq_tiltedMomentPoly μ hS q h
  simp only [hint]
  rw [tiltedMomentPoly_rec μ hS p h k hk]
  simp_rw [add_mul, Finset.sum_mul, mul_assoc]

/-- Recursive relation for the `N`-th partial derivative of the GGMGF
(`lem:NthPartialDerivative`, Eq. `eq:ExpectedStateExp`) along any coordinate `k` with `1 ≤ p k`:
`∂^N Φ(h) / ∏ ∂h_i^{p_i}` expands into `eq:ExpectedStateExp:1`, `eq:ExpectedStateExp:2`, and
`eq:ExpectedStateExp:3`. -/
theorem multiPartialDeriv_ggmgf_rec
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (p : ι →₀ ℕ) (h : ι → ℂ) (k : ι) (hk : 1 ≤ p k) :
    multiPartialDeriv p (ggmgf μ S) h =
      (∑ j ∈ Finset.univ.erase k,
        (p j : ℂ) * (S j k : ℂ) *
          multiPartialDeriv (p - Finsupp.single j (1 : ℕ) - Finsupp.single k (1 : ℕ))
            (ggmgf μ S) h) +
      ((p k - 1 : ℕ) : ℂ) * (S k k : ℂ) *
        multiPartialDeriv (p - Finsupp.single k (2 : ℕ)) (ggmgf μ S) h +
      ((μ k : ℂ) + ∑ j, (S k j : ℂ) * h j) *
        multiPartialDeriv (p - Finsupp.single k (1 : ℕ)) (ggmgf μ S) h := by
  simp only [multiPartialDeriv_ggmgf_eq_integral μ hS]
  rw [integral_cexp_mul_prod_pow_rec μ hS p h k hk]
  ring

/-- Connection between the recursive tilted-moment formula and the complex derivative with
respect to the `k`-th coordinate of the tilting vector. -/
theorem deriv_integral_cexp_mul_prod_pow_eq_rec
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (p : ι →₀ ℕ) (h : ι → ℂ) (k : ι) (hk : 1 ≤ p k) :
    deriv (fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
      Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ)) *
        (∏ i, (x i : ℂ) ^ ((p - Finsupp.single k (1 : ℕ)) i))
      ∂(multivariateGaussian μ S)) (h k) =
    ((μ k : ℂ) + ∑ j, (S k j : ℂ) * h j) *
        ∫ x : EuclideanSpace ℝ ι,
          Complex.exp (∑ i, h i * (x i : ℂ)) *
            (∏ i, (x i : ℂ) ^ ((p - Finsupp.single k (1 : ℕ)) i))
          ∂(multivariateGaussian μ S) +
      ((p k - 1 : ℕ) : ℂ) * (S k k : ℂ) *
        ∫ x : EuclideanSpace ℝ ι,
          Complex.exp (∑ i, h i * (x i : ℂ)) *
            (∏ i, (x i : ℂ) ^ ((p - Finsupp.single k (2 : ℕ)) i))
          ∂(multivariateGaussian μ S) +
      ∑ j ∈ Finset.univ.erase k,
        (p j : ℂ) * (S j k : ℂ) *
          ∫ x : EuclideanSpace ℝ ι,
            Complex.exp (∑ i, h i * (x i : ℂ)) *
              (∏ i, (x i : ℂ) ^ ((p - Finsupp.single j (1 : ℕ) - Finsupp.single k (1 : ℕ)) i))
            ∂(multivariateGaussian μ S) := by
  have hd := deriv_integral_prod_pow_mul_cexp μ S (p - Finsupp.single k (1 : ℕ)) k h
  have hsub : (p - Finsupp.single k (1 : ℕ)) + Finsupp.single k (1 : ℕ) = p := by
    ext i
    by_cases hik : i = k
    · subst hik; simp; omega
    · simp [hik]
  rw [hsub] at hd
  have hfn : (fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
      Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ)) *
        (∏ i, (x i : ℂ) ^ ((p - Finsupp.single k (1 : ℕ)) i))
      ∂(multivariateGaussian μ S)) =
      fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
        (∏ i, (x i : ℂ) ^ ((p - Finsupp.single k (1 : ℕ)) i)) *
          Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
        ∂(multivariateGaussian μ S) := by
    ext z
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hlhs : (∫ x : EuclideanSpace ℝ ι,
      (∏ i, (x i : ℂ) ^ p i) * Complex.exp (∑ i, h i * (x i : ℂ))
      ∂(multivariateGaussian μ S)) =
      ∫ x : EuclideanSpace ℝ ι,
        Complex.exp (∑ i, h i * (x i : ℂ)) * (∏ i, (x i : ℂ) ^ p i)
        ∂(multivariateGaussian μ S) :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [hfn, hd, hlhs]
  exact integral_cexp_mul_prod_pow_rec μ hS p h k hk

end General

section Counterexample

/-- Positive-definite counterexample for the index-selection condition in the tilted-moment
partial-derivative recurrence on `EuclideanSpace ℝ (Fin 4)` with `μ = 0` and `S = 1`:
1. At `p₁ = Finsupp.single 0 1` and `m₁ = 0`, the total order `(∑ k, p₁ k) + m₁` equals `1`, yet
   no coordinate satisfies `1 < p₁ k` (although `1 ≤ p₁ 0`).
2. At `p₀ = 0`, `m₀ = 1`, and `h = ![0, 0, 0, -1]`, the total order `(∑ k, p₀ k) + m₀` equals `1`,
   no coordinate satisfies `1 ≤ p₀ k`, the partial derivative order `∑ k, p₀ k = 0` differs from
   `(∑ k, p₀ k) + m₀ = 1`, and `multiPartialDeriv p₀ (ggmgf μ S) h = Complex.exp (1 / 2) ≠ 0`
   whereas the unguarded `k = 0` recurrence right-hand side evaluates to `0`. -/
theorem nthPartialDerivative_printed_ne :
    let μ : EuclideanSpace ℝ (Fin 4) := 0
    let S : Matrix (Fin 4) (Fin 4) ℝ := 1
    let p₁ : Fin 4 →₀ ℕ := Finsupp.single 0 1
    let m₁ : ℕ := 0
    let p₀ : Fin 4 →₀ ℕ := 0
    let m₀ : ℕ := 1
    let h : Fin 4 → ℂ := ![0, 0, 0, -1]
    let lhs : ℂ :=
      ∫ x : EuclideanSpace ℝ (Fin 4),
        Complex.exp (∑ i, h i * (x i : ℂ)) * (∏ i, (x i : ℂ) ^ p₀ i)
        ∂(multivariateGaussian μ S)
    let rhs : ℂ :=
      ((μ 0 : ℂ) + ∑ j, (S 0 j : ℂ) * h j) *
          (∫ x : EuclideanSpace ℝ (Fin 4),
            Complex.exp (∑ i, h i * (x i : ℂ)) *
              (∏ i, (x i : ℂ) ^ ((p₀ - Finsupp.single (0 : Fin 4) (1 : ℕ)) i))
            ∂(multivariateGaussian μ S)) +
        ((p₀ 0 - 1 : ℕ) : ℂ) * (S 0 0 : ℂ) *
          (∫ x : EuclideanSpace ℝ (Fin 4),
            Complex.exp (∑ i, h i * (x i : ℂ)) *
              (∏ i, (x i : ℂ) ^ ((p₀ - Finsupp.single (0 : Fin 4) (2 : ℕ)) i))
            ∂(multivariateGaussian μ S)) +
        ∑ j ∈ Finset.univ.erase (0 : Fin 4),
          (p₀ j : ℂ) * (S j 0 : ℂ) *
            (∫ x : EuclideanSpace ℝ (Fin 4),
              Complex.exp (∑ i, h i * (x i : ℂ)) *
                (∏ i, (x i : ℂ) ^
                  ((p₀ - Finsupp.single j (1 : ℕ) - Finsupp.single (0 : Fin 4) (1 : ℕ)) i))
              ∂(multivariateGaussian μ S))
    S.PosDef ∧
      (∑ k : Fin 4, p₁ k) + m₁ = 1 ∧ 1 ≤ (∑ k : Fin 4, p₁ k) + m₁ ∧
      1 ≤ p₁ 0 ∧ (¬ ∃ k : Fin 4, 1 < p₁ k) ∧
      (∑ k : Fin 4, p₀ k) + m₀ = 1 ∧ 1 ≤ (∑ k : Fin 4, p₀ k) + m₀ ∧
      (¬ ∃ k : Fin 4, 1 ≤ p₀ k) ∧
      (∑ k : Fin 4, p₀ k) ≠ (∑ k : Fin 4, p₀ k) + m₀ ∧
      multiPartialDeriv p₀ (ggmgf μ S) h = lhs ∧
      lhs = Complex.exp (1 / 2) ∧ lhs ≠ 0 ∧ rhs = 0 ∧ lhs ≠ rhs := by
  let μ : EuclideanSpace ℝ (Fin 4) := 0
  let S : Matrix (Fin 4) (Fin 4) ℝ := 1
  let p₁ : Fin 4 →₀ ℕ := Finsupp.single 0 1
  let p₀ : Fin 4 →₀ ℕ := 0
  let h : Fin 4 → ℂ := ![0, 0, 0, -1]
  have hS : S.PosDef := Matrix.PosDef.one
  have hp₁_sum : (∑ k : Fin 4, p₁ k) + 0 = 1 := by simp [p₁]
  have hp₁_no_gt : ¬ ∃ k : Fin 4, 1 < p₁ k := by rintro ⟨k, hk⟩; fin_cases k <;> simp [p₁] at hk
  have hlhs : (∫ x : EuclideanSpace ℝ (Fin 4),
      Complex.exp (∑ i, h i * (x i : ℂ)) * (∏ i, (x i : ℂ) ^ p₀ i)
      ∂(multivariateGaussian μ S)) = Complex.exp (1 / 2) := by
    simp only [p₀, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [generalisedGaussianMGF μ hS.posSemidef h]
    congr 1; simp [Fin.sum_univ_four, μ, S, h]
  have hcoeff0 : (μ 0 : ℂ) + ∑ j : Fin 4, (S 0 j : ℂ) * h j = 0 := by
    simp [Fin.sum_univ_four, μ, S, h]
  have hrhs : ((μ 0 : ℂ) + ∑ j, (S 0 j : ℂ) * h j) *
        (∫ x : EuclideanSpace ℝ (Fin 4),
          Complex.exp (∑ i, h i * (x i : ℂ)) *
            (∏ i, (x i : ℂ) ^ ((p₀ - Finsupp.single (0 : Fin 4) (1 : ℕ)) i))
          ∂(multivariateGaussian μ S)) +
      ((p₀ 0 - 1 : ℕ) : ℂ) * (S 0 0 : ℂ) *
        (∫ x : EuclideanSpace ℝ (Fin 4),
          Complex.exp (∑ i, h i * (x i : ℂ)) *
            (∏ i, (x i : ℂ) ^ ((p₀ - Finsupp.single (0 : Fin 4) (2 : ℕ)) i))
          ∂(multivariateGaussian μ S)) +
      ∑ j ∈ Finset.univ.erase (0 : Fin 4),
        (p₀ j : ℂ) * (S j 0 : ℂ) *
          (∫ x : EuclideanSpace ℝ (Fin 4),
            Complex.exp (∑ i, h i * (x i : ℂ)) *
              (∏ i, (x i : ℂ) ^
                ((p₀ - Finsupp.single j (1 : ℕ) - Finsupp.single (0 : Fin 4) (1 : ℕ)) i))
            ∂(multivariateGaussian μ S)) = 0 := by
    rw [hcoeff0]; simp [p₀]
  have hderiv₀ : multiPartialDeriv p₀ (ggmgf μ S) h =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        Complex.exp (∑ i, h i * (x i : ℂ)) * (∏ i, (x i : ℂ) ^ p₀ i)
        ∂(multivariateGaussian μ S) :=
    multiPartialDeriv_ggmgf_eq_integral μ hS.posSemidef p₀ h
  have hne : Complex.exp (1 / 2 : ℂ) ≠ 0 := Complex.exp_ne_zero _
  refine ⟨hS, hp₁_sum, hp₁_sum.ge, by simp, hp₁_no_gt, by simp, by simp,
    by simp, by simp, hderiv₀, hlhs, hlhs ▸ hne, hrhs, hlhs.symm ▸ hrhs.symm ▸ hne⟩

end Counterexample

end Papers.arxiv_2406_19599
