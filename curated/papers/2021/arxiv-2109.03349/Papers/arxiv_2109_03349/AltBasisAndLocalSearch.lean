module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Yang, Luca Carlone, "Certifiably
   Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable Global
   Optimization", arXiv:2109.03349 (v1), https://arxiv.org/abs/2109.03349. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03349.PerceptionExamples
public import Papers.arxiv_2109_03349.RobustCosts
public import Papers.arxiv_2109_03349.SparseRelaxation
public import Papers.arxiv_2109_03349.Stride

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# TLS Maximum Likelihood, Alternative Sparse Basis Inexactness, and Relaxed Local Search

Formalizes three companion analytical results from Heng Yang and Luca Carlone, *Certifiably
Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable Global
Optimization* (`arXiv:2109.03349v1`), verified under standard Lean axioms:

1. **TLS as maximum likelihood estimator (`\label{remark:TLSvsothers}` (iv))**: exact
   equivalence between minimizing `R.objective tlsCost` and maximizing the capped
   Gaussian-inlier / uniform-outlier mixture likelihood product over `R.domain`.
2. **Inexactness of the reduced basis `[ [x]_2 ; θ ]` (`\label{remark:sparsity}` (ii))**:
   construction of `AltBasisIdx`, proof that `altMomentMonomials` covers `[x]_2`, `θ_i [x]_2`,
   and `θ_i^2` while missing mixed degree-`4` monomials `θ_i θ_j x_a^2` (`i ≠ j`), and an
   explicit rank-`2` positive semidefinite moment matrix on 2D single rotation averaging proving a
   strict relaxation gap `altSsrSDP.primalOptVal ≤ 0 < 1 = toSemialgebraicPOP.popInf`.
3. **Relaxed-manifold NLP local search in `STRIDE`**: proof that
   dropping ball, FOV-cone, or bounded-orthant constraints during NLP local search preserves
   `STRIDE` spectrahedron feasibility and global convergence via `strideAcceptReject`.

## Source correspondence

Corresponds to `arXiv:2109.03349v1`:
- `\label{remark:TLSvsothers}` item (iv) (`sections/robust-pop.tex`): `tlsMixtureLikelihood`,
  `neg_log_tlsMixtureLikelihood`, `isMaxOn_prod_tlsMixtureLikelihood_iff_isGlobalMinimizer`.
- `\label{remark:sparsity}` item (ii) (`sections/sdprelax.tex`): `AltBasisIdx`,
  `card_altBasisIdx`, `altBasisMonomial`, `altMomentMonomials`,
  `altMomentMonomials_contains_tls_monomials`, `altMomentMonomials_ne_sparseMomentMonomials`,
  `PolyTLSProblem.altSsrSDP`, `altSsrSDP_singleRotAvg2D_strict_gap`.
- `\label{sec:app-local-search}` (`sections/app-dual-warmstart.tex`):
  `PolyTLSProblem.ssrLift_mem_spectrahedron_iff`,
  `MultiBlockSDP.stride_global_convergence_relaxed_local_search`,
  `relaxedDomain_contains_domain_examples`, `strideAcceptReject_rejects_infeasible_ssrLift`.
-/

public section

namespace Papers.arxiv_2109_03349

open scoped Topology
open Filter MvPolynomial Optimization.SumOfSquares

/-! ### TLS as Maximum Likelihood Estimator (`\label{remark:TLSvsothers}` (iv)) -/

section TLSMLE

/-- Capped Gaussian-inlier / uniform-outlier per-measurement mixture likelihood with noise scale
`σ₀`, density normalization `c`, residual `r`, and threshold `β`. -/
noncomputable def tlsMixtureLikelihood (σ₀ c r β : ℝ) : ℝ :=
  max (c * Real.exp (-(r ^ 2) / (2 * (σ₀ * β) ^ 2))) (c * Real.exp (-1 / (2 * σ₀ ^ 2)))

/-- Unapplied definitional equality for `tlsMixtureLikelihood`. -/
theorem tlsMixtureLikelihood_def (σ₀ c r β : ℝ) :
    tlsMixtureLikelihood σ₀ c r β =
      max (c * Real.exp (-(r ^ 2) / (2 * (σ₀ * β) ^ 2))) (c * Real.exp (-1 / (2 * σ₀ ^ 2))) := by
  rfl

/-- `tlsMixtureLikelihood` is strictly positive whenever `0 < c`. -/
theorem tlsMixtureLikelihood_pos (σ₀ : ℝ) {c : ℝ} (hc : 0 < c) (r β : ℝ) :
    0 < tlsMixtureLikelihood σ₀ c r β := by
  rw [tlsMixtureLikelihood_def]
  exact lt_max_of_lt_right (mul_pos hc (Real.exp_pos _))

/-- Exact negative log-likelihood identity relating `tlsMixtureLikelihood` to `tlsCost`. -/
theorem neg_log_tlsMixtureLikelihood {σ₀ c β : ℝ} (hσ₀ : 0 < σ₀) (hc : 0 < c) (hβ : 0 < β)
    (r : ℝ) :
    -Real.log (tlsMixtureLikelihood σ₀ c r β) =
      -Real.log c + (1 / (2 * σ₀ ^ 2)) * tlsCost r β := by
  have hexp_max :
      max (Real.exp (-(r ^ 2) / (2 * (σ₀ * β) ^ 2))) (Real.exp (-1 / (2 * σ₀ ^ 2))) =
        Real.exp (max (-(r ^ 2) / (2 * (σ₀ * β) ^ 2)) (-1 / (2 * σ₀ ^ 2))) :=
    (Real.exp_strictMono.monotone.map_max).symm
  rw [tlsMixtureLikelihood_def, ← mul_max_of_nonneg _ _ hc.le, hexp_max,
    Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hk_nn : 0 ≤ 1 / (2 * σ₀ ^ 2) := by positivity
  have hterm : -(r ^ 2) / (2 * (σ₀ * β) ^ 2) = -((1 / (2 * σ₀ ^ 2)) * (r ^ 2 / β ^ 2)) := by
    field_simp [hσ₀.ne', hβ.ne']
  have hconst : -1 / (2 * σ₀ ^ 2) = -((1 / (2 * σ₀ ^ 2)) * 1) := by ring
  have hmax_neg : ∀ a b : ℝ, -max (-a) (-b) = min a b := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [max_eq_left (neg_le_neg h), neg_neg, min_eq_left h]
    · rw [max_eq_right (neg_le_neg h), neg_neg, min_eq_right h]
  rw [hterm, hconst, neg_add_rev, add_comm (-Real.log c), hmax_neg,
    ← mul_min_of_nonneg _ _ hk_nn, tlsCost_apply]

/-- For zero-regularized robust estimation problems with positive `beta`, maximizing the mixture
likelihood product over `R.domain` is equivalent to globally minimizing `R.objective tlsCost`. -/
theorem isMaxOn_prod_tlsMixtureLikelihood_iff_isGlobalMinimizer {d N : ℕ} {Z : Type*}
    {R : RobustEstProblem d N Z} (hreg : R.regularizer = fun _ ↦ 0) (hβ : R.HasPosBeta)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {c : Fin N → ℝ} (hc : ∀ i : Fin N, 0 < c i) (x : Fin d → ℝ) :
    (x ∈ R.domain ∧ IsMaxOn (fun y ↦ ∏ i : Fin N,
        tlsMixtureLikelihood σ₀ (c i) (R.residual y (R.meas i)) (R.beta i)) R.domain x) ↔
      R.IsGlobalMinimizer tlsCost x := by
  have hprod_pos : ∀ y : Fin d → ℝ,
      0 < ∏ i : Fin N, tlsMixtureLikelihood σ₀ (c i) (R.residual y (R.meas i)) (R.beta i) :=
    fun y ↦ Finset.prod_pos fun i _ ↦ tlsMixtureLikelihood_pos σ₀ (hc i) _ _
  have hneglog : ∀ y : Fin d → ℝ,
      -Real.log (∏ i : Fin N,
          tlsMixtureLikelihood σ₀ (c i) (R.residual y (R.meas i)) (R.beta i)) =
        -(∑ i : Fin N, Real.log (c i)) + (1 / (2 * σ₀ ^ 2)) * R.objective tlsCost y :=
    fun y ↦ by
      rw [Real.log_prod fun i _ ↦ (tlsMixtureLikelihood_pos σ₀ (hc i) _ _).ne',
        ← Finset.sum_neg_distrib]
      simp_rw [neg_log_tlsMixtureLikelihood hσ₀ (hc _) ((R.hasPosBeta_iff.mp hβ) _),
        Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.mul_sum,
        RobustEstProblem.objective_apply, hreg, add_zero]
  have hk_pos : 0 < 1 / (2 * σ₀ ^ 2) := by positivity
  rw [RobustEstProblem.isGlobalMinimizer_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmax y hy ↦ ?_, fun hmin y hy ↦ ?_⟩
  · have hle : Real.log (∏ i,
          tlsMixtureLikelihood σ₀ (c i) (R.residual y (R.meas i)) (R.beta i)) ≤
        Real.log (∏ i, tlsMixtureLikelihood σ₀ (c i) (R.residual x (R.meas i)) (R.beta i)) :=
      (Real.log_le_log_iff (hprod_pos y) (hprod_pos x)).mpr (hmax hy)
    have hnl : -(∑ i, Real.log (c i)) + (1 / (2 * σ₀ ^ 2)) * R.objective tlsCost x ≤
        -(∑ i, Real.log (c i)) + (1 / (2 * σ₀ ^ 2)) * R.objective tlsCost y := by
      rw [← hneglog x, ← hneglog y]; linarith
    exact (mul_le_mul_iff_of_pos_left hk_pos).mp (by linarith)
  · have hle : -(∑ i, Real.log (c i)) + (1 / (2 * σ₀ ^ 2)) * R.objective tlsCost x ≤
        -(∑ i, Real.log (c i)) + (1 / (2 * σ₀ ^ 2)) * R.objective tlsCost y :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmin y hy) hk_pos.le)
    rw [← hneglog x, ← hneglog y] at hle
    exact (Real.log_le_log_iff (hprod_pos y) (hprod_pos x)).mp (by linarith)

end TLSMLE

/-! ### Inexactness of Alternative Sparse Basis `[ [x]_2 ; θ ]` (`\label{remark:sparsity}` (ii)) -/

section AltBasisInexactness

/-- Alternative sparse basis index type `BoundedDegreeIndex (Fin d) 2 ⊕ Fin N` corresponding to
the stacked monomial vector `v_alt(x, θ) = [ [x]_2 ; θ ]`. -/
abbrev AltBasisIdx (d N : ℕ) : Type := BoundedDegreeIndex (Fin d) 2 ⊕ Fin N

/-- Exact cardinality `choose (d + 2) 2 + N` of `AltBasisIdx d N`. -/
theorem card_altBasisIdx (d N : ℕ) :
    Fintype.card (AltBasisIdx d N) = Nat.choose (d + 2) 2 + N := by
  rw [Fintype.card_sum, card_boundedDegreeIndex_fin_eq_denseMonomialCount,
    denseMonomialCount_apply, Fintype.card_fin]

/-- Exponent multi-index `altBasisMonomial u` in `Fin d ⊕ Fin N` for `u : AltBasisIdx d N`. -/
noncomputable def altBasisMonomial {d N : ℕ} : AltBasisIdx d N → (Fin d ⊕ Fin N) →₀ ℕ
  | Sum.inl α => Finsupp.mapDomain Sum.inl α.1
  | Sum.inr i => Finsupp.single (Sum.inr i) 1

/-- Definitional formula for `altBasisMonomial` at `Sum.inl α`. -/
@[simp, grind =] theorem altBasisMonomial_inl {d N : ℕ} (α : BoundedDegreeIndex (Fin d) 2) :
    altBasisMonomial (N := N) (Sum.inl α) = Finsupp.mapDomain Sum.inl α.1 := by rfl

/-- Definitional formula for `altBasisMonomial` at `Sum.inr i`. -/
@[simp, grind =] theorem altBasisMonomial_inr {d N : ℕ} (i : Fin N) :
    altBasisMonomial (d := d) (Sum.inr i) = Finsupp.single (Sum.inr i) 1 := by rfl

/-- Unique monomial exponent set `mono(v_alt v_altᵀ)` induced by `AltBasisIdx d N`. -/
noncomputable def altMomentMonomials (d N : ℕ) : Finset ((Fin d ⊕ Fin N) →₀ ℕ) :=
  Finset.univ.image fun p : AltBasisIdx d N × AltBasisIdx d N ↦
    altBasisMonomial p.1 + altBasisMonomial p.2

/-- Definitional image formula for `altMomentMonomials`. -/
theorem altMomentMonomials_def (d N : ℕ) :
    altMomentMonomials d N = Finset.univ.image fun p : AltBasisIdx d N × AltBasisIdx d N ↦
      altBasisMonomial p.1 + altBasisMonomial p.2 := by rfl

private lemma add_altBasisMonomial_mem {d N : ℕ} (u w : AltBasisIdx d N) :
    altBasisMonomial u + altBasisMonomial w ∈ altMomentMonomials d N := by
  rw [altMomentMonomials_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (u, w))

/-- `altMomentMonomials d N` contains all three TLS monomial families: `(i)` `[x]_2`,
`(ii)` `θ_i · [x]_2`, and `(iii)` `θ_i^2`. -/
theorem altMomentMonomials_contains_tls_monomials (d N : ℕ) :
    (∀ α : BoundedDegreeIndex (Fin d) 2,
      Finsupp.mapDomain Sum.inl α.1 ∈ altMomentMonomials d N) ∧
    (∀ (i : Fin N) (α : BoundedDegreeIndex (Fin d) 2),
      Finsupp.single (Sum.inr i) 1 + Finsupp.mapDomain Sum.inl α.1 ∈ altMomentMonomials d N) ∧
    (∀ i : Fin N, Finsupp.single (Sum.inr i) 2 ∈ altMomentMonomials d N) := by
  refine ⟨fun α ↦ ?_, fun i α ↦ ?_, fun i ↦ ?_⟩
  · let z : BoundedDegreeIndex (Fin d) 2 := ⟨0, by simp⟩
    convert add_altBasisMonomial_mem (N := N) (Sum.inl α) (Sum.inl z) using 1
    simp [z]
  · exact add_altBasisMonomial_mem (Sum.inr i) (Sum.inl α)
  · convert add_altBasisMonomial_mem (d := d) (Sum.inr i) (Sum.inr i) using 1
    simp [← two_smul ℕ, Finsupp.smul_single]

private lemma sum_inr_altBasisMonomial_le_one {d N : ℕ} (u : AltBasisIdx d N) :
    (∑ i : Fin N, altBasisMonomial u (Sum.inr i)) ≤ 1 := by
  rcases u with α | i
  · simp [Finsupp.mapDomain_of_notMem_range]
  · simp [Finsupp.single_apply]

/-- For `1 ≤ d` and `2 ≤ N`, `altMomentMonomials d N` misses the mixed degree-`4` monomial
`θ_0 θ_1 x_0^2` present in `sparseMomentMonomials d N`. -/
theorem altMomentMonomials_ne_sparseMomentMonomials {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) :
    let m : (Fin d ⊕ Fin N) →₀ ℕ :=
      Finsupp.single (Sum.inl ⟨0, hd⟩) 2 + Finsupp.single (Sum.inr ⟨0, by omega⟩) 1 +
        Finsupp.single (Sum.inr ⟨1, by omega⟩) 1
    m ∈ sparseMomentMonomials d N ∧ m ∉ altMomentMonomials d N := by
  intro m
  refine ⟨mem_sparseMomentMonomials_iff.mpr ⟨?_, ?_⟩, fun hmem ↦ ?_⟩
  · simp [m, Finsupp.single_apply]
  · simp [m, Finset.sum_add_distrib, Finsupp.single_apply]
  · rw [altMomentMonomials_def, Finset.mem_image] at hmem
    obtain ⟨⟨u, w⟩, _, huw⟩ := hmem
    dsimp only at huw
    have hinr : (∑ j : Fin N, m (Sum.inr j)) = 2 := by
      simp [m, Finset.sum_add_distrib, Finsupp.single_apply]
    have hinl : (∑ a : Fin d, m (Sum.inl a)) = 2 := by
      simp [m, Finsupp.single_apply]
    have hu_inr := sum_inr_altBasisMonomial_le_one u
    have hw_inr := sum_inr_altBasisMonomial_le_one w
    rw [← huw] at hinr
    simp_rw [Finsupp.add_apply, Finset.sum_add_distrib] at hinr
    have hu1 : (∑ j : Fin N, altBasisMonomial u (Sum.inr j)) = 1 := by omega
    have hw1 : (∑ j : Fin N, altBasisMonomial w (Sum.inr j)) = 1 := by omega
    rcases u with α | i <;> rcases w with β | k
    · simp [Finsupp.mapDomain_of_notMem_range] at hu1
    · simp [Finsupp.mapDomain_of_notMem_range] at hu1
    · simp [Finsupp.mapDomain_of_notMem_range] at hw1
    · rw [← huw] at hinl
      simp at hinl

/-- Representative pair in `AltBasisIdx d N × AltBasisIdx d N` for `α ∈ altMomentMonomials d N`.
-/
noncomputable def altMonomialRep {d N : ℕ} (α : altMomentMonomials d N) :
    AltBasisIdx d N × AltBasisIdx d N :=
  (Finset.mem_image.mp α.2).choose

@[simp] theorem altBasisMonomial_altMonomialRep {d N : ℕ} (α : altMomentMonomials d N) :
    altBasisMonomial (altMonomialRep α).1 + altBasisMonomial (altMonomialRep α).2 = α.1 :=
  (Finset.mem_image.mp α.2).choose_spec.2

private noncomputable def altSymmEntry {n : Type*} [DecidableEq n] (i j : n) :
    Matrix.SymmFrobenius n :=
  if i = j then Matrix.SymmFrobenius.symmSingle i i
  else (2 : ℝ)⁻¹ • Matrix.SymmFrobenius.symmSingle i j

private lemma inner_altSymmEntry_left {n : Type*} [Fintype n] [DecidableEq n] (i j : n)
    (X : Matrix.SymmFrobenius n) : inner ℝ (altSymmEntry i j) X = X.toMatrix i j := by
  dsimp [altSymmEntry]; split_ifs with h
  · subst h; exact Matrix.SymmFrobenius.inner_symmSingle_self_left i X
  · rw [real_inner_smul_left, Matrix.SymmFrobenius.inner_symmSingle_left_of_ne h X]; ring

/-- Moment consistency predicate on `AltBasisIdx d N` (with leading `(0, 0)`-entry equal to `1`).
-/
def IsAltMomentConsistent {d N : ℕ} (M : Matrix (AltBasisIdx d N) (AltBasisIdx d N) ℝ) : Prop :=
  M (Sum.inl ⟨0, by simp⟩) (Sum.inl ⟨0, by simp⟩) = 1 ∧
    ∀ u₁ w₁ u₂ w₂ : AltBasisIdx d N,
      altBasisMonomial u₁ + altBasisMonomial w₁ = altBasisMonomial u₂ + altBasisMonomial w₂ →
        M u₁ w₁ = M u₂ w₂

/-- Redundant equality multipliers whose product with `h` stays in `altMomentMonomials d N`. -/
noncomputable def altEqMultipliers (d N : ℕ) (h : MvPolynomial (Fin d ⊕ Fin N) ℝ) :
    Finset ((Fin d ⊕ Fin N) →₀ ℕ) :=
  (altMomentMonomials d N).filter fun α ↦
    (h * MvPolynomial.monomial α 1).support ⊆ altMomentMonomials d N

/-- Symmetric matrix representation of a polynomial `q` over `AltBasisIdx d N`. -/
noncomputable def altPolyMatrix (d N : ℕ) (q : MvPolynomial (Fin d ⊕ Fin N) ℝ) :
    Matrix.SymmFrobenius (AltBasisIdx d N) :=
  ∑ α : altMomentMonomials d N,
    q.coeff α.1 • altSymmEntry (altMonomialRep α).1 (altMonomialRep α).2

/-- Inner-product expansion of `altPolyMatrix d N q` against any symmetric matrix `Xv`. -/
theorem inner_altPolyMatrix_apply {d N : ℕ} (q : MvPolynomial (Fin d ⊕ Fin N) ℝ)
    (Xv : Matrix.SymmFrobenius (AltBasisIdx d N)) :
    inner ℝ (altPolyMatrix d N q) Xv = ∑ α : altMomentMonomials d N,
      q.coeff α.1 * Xv.toMatrix (altMonomialRep α).1 (altMonomialRep α).2 := by
  rw [altPolyMatrix, sum_inner]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [real_inner_smul_left, inner_altSymmEntry_left]

private lemma inner_altPolyMatrix_add {d N : ℕ} (p q : MvPolynomial (Fin d ⊕ Fin N) ℝ)
    (Xv : Matrix.SymmFrobenius (AltBasisIdx d N)) :
    inner ℝ (altPolyMatrix d N (p + q)) Xv =
      inner ℝ (altPolyMatrix d N p) Xv + inner ℝ (altPolyMatrix d N q) Xv := by
  simp_rw [inner_altPolyMatrix_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
    Finset.sum_add_distrib]

private lemma inner_altPolyMatrix_monomial {d N : ℕ} (γ : (Fin d ⊕ Fin N) →₀ ℕ) (c : ℝ)
    (hγ : γ ∈ altMomentMonomials d N) {Xv : Matrix.SymmFrobenius (AltBasisIdx d N)}
    {f : ((Fin d ⊕ Fin N) →₀ ℕ) → ℝ}
    (hval : ∀ u w, Xv.toMatrix u w = f (altBasisMonomial u + altBasisMonomial w)) :
    inner ℝ (altPolyMatrix d N (MvPolynomial.monomial γ c)) Xv = c * f γ := by
  rw [inner_altPolyMatrix_apply]
  have hterm : ∀ α : altMomentMonomials d N,
      (MvPolynomial.monomial γ c).coeff α.1 *
          Xv.toMatrix (altMonomialRep α).1 (altMonomialRep α).2 =
        if α.1 = γ then c * f γ else 0 := fun α ↦ by
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · rw [hval, altBasisMonomial_altMonomialRep, h2]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring
  simp_rw [hterm]
  rw [Fintype.sum_eq_single ⟨γ, hγ⟩ fun x hx ↦ ite_eq_right (fun h ↦ hx (Subtype.ext h)),
    ite_eq_left rfl]

namespace PolyTLSProblem

private def AltRawConstraintIdx {d N lh : ℕ} (T : PolyTLSProblem d N lh 0) : Type :=
  Unit ⊕ (AltBasisIdx d N × AltBasisIdx d N) ⊕
    ((k : Fin lh ⊕ Fin N) ×
      {α : (Fin d ⊕ Fin N) →₀ ℕ //
        α ∈ altEqMultipliers d N (T.toSemialgebraicPOP.eqCon k)})

private noncomputable instance instFintypeAltRawConstraintIdx {d N lh : ℕ}
    (T : PolyTLSProblem d N lh 0) : Fintype (AltRawConstraintIdx T) := by
  dsimp [AltRawConstraintIdx]; exact instFintypeSum _ _

/-- Total constraint count of `T.altSsrSDP`. -/
noncomputable def altConstraintCount {d N lh : ℕ} (T : PolyTLSProblem d N lh 0) : ℕ :=
  Fintype.card (AltRawConstraintIdx T)

private noncomputable def altRawConstraint {d N lh : ℕ} (T : PolyTLSProblem d N lh 0) :
    AltRawConstraintIdx T → PiLp 2 fun _ : Unit ↦ Matrix.SymmFrobenius (AltBasisIdx d N)
  | Sum.inl () => WithLp.toLp 2 fun _ ↦
      altSymmEntry (Sum.inl ⟨0, by simp⟩) (Sum.inl ⟨0, by simp⟩)
  | Sum.inr (Sum.inl (u, w)) => WithLp.toLp 2 fun _ ↦
      let α : altMomentMonomials d N := ⟨_, add_altBasisMonomial_mem u w⟩
      altSymmEntry u w - altSymmEntry (altMonomialRep α).1 (altMonomialRep α).2
  | Sum.inr (Sum.inr ⟨k, α⟩) => WithLp.toLp 2 fun _ ↦
      altPolyMatrix d N (T.toSemialgebraicPOP.eqCon k * MvPolynomial.monomial α.1 1)

private def altRawRhs {d N lh : ℕ} (T : PolyTLSProblem d N lh 0) : AltRawConstraintIdx T → ℝ
  | Sum.inl () => 1
  | Sum.inr _ => 0

private noncomputable def altConstraintEquiv {d N lh : ℕ} (T : PolyTLSProblem d N lh 0) :
    AltRawConstraintIdx T ≃ Fin T.altConstraintCount :=
  Fintype.equivFin (AltRawConstraintIdx T)

/-- Alternative sparse semidefinite relaxation using `v_alt(x, θ) = [ [x]_2 ; θ ]`. -/
noncomputable def altSsrSDP {d N lh : ℕ} (T : PolyTLSProblem d N lh 0) :
    MultiBlockSDP Unit (fun _ ↦ AltBasisIdx d N) T.altConstraintCount where
  cost := WithLp.toLp 2 fun _ ↦ altPolyMatrix d N T.toSemialgebraicPOP.obj
  constraint idx := altRawConstraint T ((altConstraintEquiv T).symm idx)
  rhs := WithLp.toLp 2 fun idx ↦ altRawRhs T ((altConstraintEquiv T).symm idx)

/-- Membership characterization for `T.altSsrSDP.spectrahedron`. -/
theorem mem_spectrahedron_altSsrSDP_iff {d N lh : ℕ} {T : PolyTLSProblem d N lh 0}
    {X : PiLp 2 fun _ : Unit ↦ Matrix.SymmFrobenius (AltBasisIdx d N)} :
    X ∈ T.altSsrSDP.spectrahedron ↔ (X.ofLp ()).toMatrix.PosSemidef ∧
      IsAltMomentConsistent (X.ofLp ()).toMatrix ∧
      ∀ (k : Fin lh ⊕ Fin N) (α : altEqMultipliers d N (T.toSemialgebraicPOP.eqCon k)),
        inner ℝ (altPolyMatrix d N
          (T.toSemialgebraicPOP.eqCon k * MvPolynomial.monomial α.1 1)) (X.ofLp ()) = 0 := by
  rw [MultiBlockSDP.mem_spectrahedron_iff, ProperCone.mem_multiBlockPsdCone_iff]
  have hinner : ∀ (A : Matrix.SymmFrobenius (AltBasisIdx d N)),
      inner ℝ (WithLp.toLp 2 (fun _ : Unit ↦ A)) X = inner ℝ A (X.ofLp ()) := fun A ↦ by
    simp [PiLp.inner_apply]
  have hpsd_iff : (∀ _ : Unit, (X.ofLp ()).toMatrix.PosSemidef) ↔
      (X.ofLp ()).toMatrix.PosSemidef := ⟨fun h ↦ h (), fun h _ ↦ h⟩
  rw [hpsd_iff]
  refine and_congr_right fun _ ↦ ?_
  have hmap : T.altSsrSDP.primalMap X = T.altSsrSDP.rhs ↔
      ∀ r : AltRawConstraintIdx T, inner ℝ (altRawConstraint T r) X = altRawRhs T r :=
    ⟨fun h r ↦ by
      have hi := congrFun (congrArg WithLp.ofLp h) (altConstraintEquiv T r)
      simpa [MultiBlockSDP.ofLp_primalMap_apply, altSsrSDP] using hi,
      fun h ↦ PiLp.ext fun idx ↦ by
        simpa [MultiBlockSDP.ofLp_primalMap_apply, altSsrSDP] using
          h ((altConstraintEquiv T).symm idx)⟩
  rw [hmap]
  refine ⟨fun h ↦ ⟨⟨?_, fun u₁ w₁ u₂ w₂ hsum ↦ ?_⟩, fun k α ↦ ?_⟩,
    fun ⟨⟨h00, hcons⟩, heq⟩ r ↦ ?_⟩
  · have h1 := h (Sum.inl ())
    rwa [altRawConstraint, altRawRhs, hinner, inner_altSymmEntry_left] at h1
  · have hm₁ := h (Sum.inr (Sum.inl (u₁, w₁)))
    have hm₂ := h (Sum.inr (Sum.inl (u₂, w₂)))
    rw [altRawConstraint, altRawRhs, hinner, inner_sub_left, inner_altSymmEntry_left,
      inner_altSymmEntry_left, sub_eq_zero] at hm₁ hm₂
    have hα : (⟨_, add_altBasisMonomial_mem u₁ w₁⟩ : altMomentMonomials d N) =
        ⟨_, add_altBasisMonomial_mem u₂ w₂⟩ := Subtype.ext hsum
    exact hm₁.trans ((congrArg (fun α ↦
      (X.ofLp ()).toMatrix (altMonomialRep α).1 (altMonomialRep α).2) hα).trans hm₂.symm)
  · have hk := h (Sum.inr (Sum.inr ⟨k, α⟩))
    rwa [altRawConstraint, altRawRhs, hinner] at hk
  · rcases r with ⟨⟩ | ⟨u, w⟩ | ⟨k, α⟩
    · rw [altRawConstraint, altRawRhs, hinner, inner_altSymmEntry_left]; exact h00
    · rw [altRawConstraint, altRawRhs, hinner, inner_sub_left, inner_altSymmEntry_left,
        inner_altSymmEntry_left, sub_eq_zero]
      exact hcons u w _ _ (altBasisMonomial_altMonomialRep ⟨_, add_altBasisMonomial_mem u w⟩).symm
    · rw [altRawConstraint, altRawRhs, hinner]; exact heq k α

end PolyTLSProblem

private noncomputable def altVec1 : AltBasisIdx 2 2 → ℝ
  | Sum.inl m => if m.1 (0 : Fin 2) = 0 ∧ m.1 (1 : Fin 2) = 0 then 1
      else if m.1 (0 : Fin 2) = 2 ∧ m.1 (1 : Fin 2) = 0 then 1 else 0
  | Sum.inr _ => -3 / 5

private noncomputable def altVec2 : AltBasisIdx 2 2 → ℝ
  | Sum.inl m => if m.1 (0 : Fin 2) = 1 ∧ m.1 (1 : Fin 2) = 0 then 1 else 0
  | Sum.inr i => if i = 0 then 4 / 5 else -4 / 5

private noncomputable def altMomentVal (α : (Fin 2 ⊕ Fin 2) →₀ ℕ) : ℝ :=
  let k₀ := α (Sum.inl 0); let k₁ := α (Sum.inl 1)
  let j₀ := α (Sum.inr 0); let j₁ := α (Sum.inr 1)
  if k₁ ≠ 0 then 0
  else if j₀ = 0 ∧ j₁ = 0 then if k₀ % 2 = 0 then 1 else 0
  else if j₀ = 1 ∧ j₁ = 0 then if k₀ % 2 = 0 then -3 / 5 else 4 / 5
  else if j₀ = 0 ∧ j₁ = 1 then if k₀ % 2 = 0 then -3 / 5 else -4 / 5
  else if (j₀ = 2 ∧ j₁ = 0) ∨ (j₀ = 0 ∧ j₁ = 2) then 1
  else if j₀ = 1 ∧ j₁ = 1 then -7 / 25
  else 0

private lemma altMomentVal_zero : altMomentVal 0 = 1 := by simp [altMomentVal]

private lemma bdeg2_fin2_cases (m : BoundedDegreeIndex (Fin 2) 2) :
    (m.1 0 = 0 ∧ m.1 1 = 0) ∨ (m.1 0 = 1 ∧ m.1 1 = 0) ∨ (m.1 0 = 0 ∧ m.1 1 = 1) ∨
      (m.1 0 = 2 ∧ m.1 1 = 0) ∨ (m.1 0 = 1 ∧ m.1 1 = 1) ∨ (m.1 0 = 0 ∧ m.1 1 = 2) := by
  have hle : m.1 0 + m.1 1 ≤ 2 := by
    have hdeg : ∑ a ∈ m.1.support, m.1 a ≤ 2 := m.2
    have hsum : (∑ a : Fin 2, m.1 a) = ∑ a ∈ m.1.support, m.1 a :=
      (Finset.sum_subset (Finset.subset_univ _) fun _ _ hs ↦
        Finsupp.notMem_support_iff.mp hs).symm
    rw [← hsum, Fin.sum_univ_two] at hdeg
    exact hdeg
  omega

private lemma mapDomain_inl_apply (m : BoundedDegreeIndex (Fin 2) 2) (a : Fin 2) :
    (Finsupp.mapDomain (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) m.1) (Sum.inl a) = m.1 a :=
  Finsupp.mapDomain_apply' Set.univ m.1 (Set.subset_univ _) Sum.inl_injective.injOn
    (Set.mem_univ a)

private lemma mapDomain_inr_apply (m : BoundedDegreeIndex (Fin 2) 2) (i : Fin 2) :
    (Finsupp.mapDomain (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) m.1) (Sum.inr i) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

private lemma altVec_pair_eq_altMomentVal (u w : AltBasisIdx 2 2) :
    altVec1 u * altVec1 w + altVec2 u * altVec2 w =
      altMomentVal (altBasisMonomial u + altBasisMonomial w) := by
  rcases u with α | i <;> rcases w with β | j
  · rcases bdeg2_fin2_cases α with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ |
        ⟨h0, h1⟩ <;>
      rcases bdeg2_fin2_cases β with ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨g0, g1⟩ |
        ⟨g0, g1⟩ <;>
      simp [altVec1, altVec2, altMomentVal, Finsupp.add_apply, mapDomain_inl_apply,
        mapDomain_inr_apply, h0, h1, g0, g1]
  · rcases bdeg2_fin2_cases α with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ |
        ⟨h0, h1⟩ <;>
      fin_cases j <;>
      simp [altVec1, altVec2, altMomentVal, Finsupp.add_apply, mapDomain_inl_apply,
        mapDomain_inr_apply, h0, h1]
  · rcases bdeg2_fin2_cases β with ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨g0, g1⟩ |
        ⟨g0, g1⟩ <;>
      fin_cases i <;>
      simp [altVec1, altVec2, altMomentVal, Finsupp.add_apply, mapDomain_inl_apply,
        mapDomain_inr_apply, g0, g1]
  · fin_cases i <;> fin_cases j <;>
      simp [altVec1, altVec2, altMomentVal, Finsupp.add_apply] <;> norm_num

private lemma altMomentVal_eq_zero_of_so2EqPoly (γ : (Fin 2 ⊕ Fin 2) →₀ ℕ) :
    altMomentVal γ - altMomentVal (γ + Finsupp.single (Sum.inl 0) 2) -
      altMomentVal (γ + Finsupp.single (Sum.inl 1) 2) = 0 := by
  have h1 : altMomentVal (γ + Finsupp.single (Sum.inl 1) 2) = 0 := by
    simp [altMomentVal]
  have h2 : altMomentVal (γ + Finsupp.single (Sum.inl 0) 2) = altMomentVal γ := by
    dsimp [altMomentVal]
    simp [Nat.add_mod_right]
  rw [h1, h2]; ring

private lemma singleRotAvg2D_counter_optVal :
    let T := singleRotAvg2DTLS ![1, -1] ![1, 1]
    T.toSemialgebraicPOP.popInf = (1 : EReal) := by
  intro T
  have hbin : (![1, 0], ![1, -1]) ∈ T.binaryFeasibleSet := by
    rw [PolyTLSProblem.mem_binaryFeasibleSet_iff, PolyTLSProblem.mem_domain_iff]
    refine ⟨⟨fun _ ↦ ?_, fun j ↦ Fin.elim0 j⟩, fun i ↦ by fin_cases i <;> simp⟩
    simp [T, singleRotAvg2DTLS_def, eval_so2EqPoly]
  have hobj1 : T.binaryObjective ![1, 0] ![1, -1] = 1 := by
    simp only [T, singleRotAvg2DTLS_def, PolyTLSProblem.binaryObjective_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, eval_so2ChordalSqPoly, matFrobSq_apply,
      so2ParamMatrix_zero_zero, so2ParamMatrix_zero_one, so2ParamMatrix_one_zero,
      so2ParamMatrix_one_one, map_zero, add_zero]
    norm_num [Matrix.one_apply]
  have hle : (1 : EReal) ≤ T.toSemialgebraicPOP.popInf := by
    rw [T.popInf_toSemialgebraicPOP_eq.1]
    refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun p hp ↦ ?_
    rcases p with ⟨r, θ⟩
    rw [PolyTLSProblem.mem_binaryFeasibleSet_iff] at hp
    obtain ⟨hr, hθ⟩ := hp
    have hcirc : r 0 ^ 2 + r 1 ^ 2 = 1 := by
      have h0 := (T.mem_domain_iff.mp hr).1 0
      simp only [T, singleRotAvg2DTLS_def, eval_so2EqPoly, sub_eq_zero] at h0
      linarith
    have hobj_expr : T.binaryObjective r θ =
        (1 + θ 0) / 2 * (2 * (r 0 - 1) ^ 2 + 2 * r 1 ^ 2) + (1 - θ 0) / 2 +
          ((1 + θ 1) / 2 * (2 * (r 0 + 1) ^ 2 + 2 * r 1 ^ 2) + (1 - θ 1) / 2) := by
      simp only [T, singleRotAvg2DTLS_def, PolyTLSProblem.binaryObjective_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, eval_so2ChordalSqPoly, matFrobSq_apply,
        so2ParamMatrix_zero_zero, so2ParamMatrix_zero_one, so2ParamMatrix_one_zero,
        so2ParamMatrix_one_one, map_zero, add_zero]
      simp only [Matrix.one_apply, Matrix.neg_apply, Fin.reduceEq, ↓reduceIte, neg_zero]
      ring
    apply EReal.coe_le_coe_iff.mpr
    rw [hobj_expr]
    rcases hθ 0 with h0 | h0 <;> rcases hθ 1 with h1 | h1 <;>
      (simp only at h0 h1; rw [h0, h1]; nlinarith)
  have hge : T.toSemialgebraicPOP.popInf ≤ (1 : EReal) := by
    rw [T.popInf_toSemialgebraicPOP_eq.1,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, ← hobj1]
    exact sInf_le ⟨(![1, 0], ![1, -1]), hbin, rfl⟩
  exact le_antisymm hge hle

/-- **Strict Inexactness Counterexample for Alternative Basis `[ [x]_2 ; θ ]`
(`\\label{remark:sparsity}` (ii))**:
On 2D single rotation averaging with `meas = ![1, -1]` and `beta = ![1, 1]` (`popInf = 1`), the
alternative relaxation `T.altSsrSDP` admits a rank-`2` feasible moment matrix attaining objective
`0`, giving `T.altSsrSDP.primalOptVal ≤ 0 < 1 = T.toSemialgebraicPOP.popInf`. -/
theorem altSsrSDP_singleRotAvg2D_strict_gap :
    let T := singleRotAvg2DTLS ![1, -1] ![1, 1]
    T.altSsrSDP.primalOptVal ≤ (0 : EReal) ∧ (0 : EReal) < T.toSemialgebraicPOP.popInf ∧
      T.altSsrSDP.primalOptVal < T.toSemialgebraicPOP.popInf := by
  intro T
  let Gsym : Matrix.SymmFrobenius (AltBasisIdx 2 2) :=
    Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 altVec1) +
      Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 altVec2)
  let X : PiLp 2 fun _ : Unit ↦ Matrix.SymmFrobenius (AltBasisIdx 2 2) :=
    WithLp.toLp 2 fun _ ↦ Gsym
  have hG_entry : ∀ u w : AltBasisIdx 2 2,
      (X.ofLp ()).toMatrix u w = altMomentVal (altBasisMonomial u + altBasisMonomial w) :=
    fun u w ↦ by
      change Gsym.toMatrix u w = _
      simp only [Gsym, map_add, Matrix.add_apply, Matrix.SymmFrobenius.toMatrix_outerSelf,
        Matrix.vecMulVec_apply]
      exact altVec_pair_eq_altMomentVal u w
  have hcons_G : ∀ u₁ w₁ u₂ w₂ : AltBasisIdx 2 2,
      altBasisMonomial u₁ + altBasisMonomial w₁ = altBasisMonomial u₂ + altBasisMonomial w₂ →
        (X.ofLp ()).toMatrix u₁ w₁ = (X.ofLp ()).toMatrix u₂ w₂ := fun u₁ w₁ u₂ w₂ hsum ↦ by
    rw [hG_entry, hG_entry, hsum]
  have hinner_alt : ∀ q : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ,
      q.support ⊆ altMomentMonomials 2 2 →
      inner ℝ (altPolyMatrix 2 2 q) (X.ofLp ()) =
        ∑ α ∈ altMomentMonomials 2 2, q.coeff α * altMomentVal α := fun q _ ↦ by
    rw [inner_altPolyMatrix_apply]
    simp_rw [hG_entry, altBasisMonomial_altMonomialRep]
    rw [← Finset.sum_coe_sort (altMomentMonomials 2 2)]
  have hX_mem : X ∈ T.altSsrSDP.spectrahedron := by
    rw [PolyTLSProblem.mem_spectrahedron_altSsrSDP_iff]
    refine ⟨?_, ⟨?_, hcons_G⟩, fun k α ↦ ?_⟩
    · change Gsym.toMatrix.PosSemidef
      rw [show Gsym.toMatrix =
          (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 altVec1)).toMatrix +
            (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 altVec2)).toMatrix by
          simp [Gsym, map_add]]
      exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _).add
        (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _)
    · rw [hG_entry]; simp [altMomentVal_zero]
    · have hsupp := (Finset.mem_filter.mp α.2).2
      rw [hinner_alt _ hsupp]
      rcases k with i | i
      · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
        have heq_p : T.toSemialgebraicPOP.eqCon (Sum.inl 0) =
            1 - MvPolynomial.X (Sum.inl 0) ^ 2 - MvPolynomial.X (Sum.inl 1) ^ 2 := by
          simp only [T, singleRotAvg2DTLS_def, PolyTLSProblem.toSemialgebraicPOP_eqCon_inl,
            so2EqPoly_def, map_sub, map_one, map_add, map_pow, MvPolynomial.rename_X]; ring
        have hmul_eq : T.toSemialgebraicPOP.eqCon (Sum.inl 0) * MvPolynomial.monomial α.1 1 =
            MvPolynomial.monomial α.1 1 -
              MvPolynomial.monomial (α.1 + Finsupp.single (Sum.inl 0) 2) 1 -
              MvPolynomial.monomial (α.1 + Finsupp.single (Sum.inl 1) 2) 1 := by
          rw [congrArg (· * MvPolynomial.monomial α.1 1) heq_p]
          have hx0 : (MvPolynomial.X (Sum.inl 0) ^ 2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) =
              MvPolynomial.monomial (Finsupp.single (Sum.inl 0) 2) 1 :=
            MvPolynomial.X_pow_eq_monomial
          have hx1 : (MvPolynomial.X (Sum.inl 1) ^ 2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) =
              MvPolynomial.monomial (Finsupp.single (Sum.inl 1) 2) 1 :=
            MvPolynomial.X_pow_eq_monomial
          rw [hx0, hx1, sub_mul, sub_mul, one_mul, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one, add_comm α.1, add_comm α.1]
        have hm0 : α.1 ∈ altMomentMonomials 2 2 := (Finset.mem_filter.mp α.2).1
        have hm1 : α.1 + Finsupp.single (Sum.inl 0) 2 ∈ altMomentMonomials 2 2 := by
          apply hsupp; rw [hmul_eq, MvPolynomial.mem_support_iff]
          have hne01 : α.1 ≠ α.1 + Finsupp.single (Sum.inl 0) 2 := fun h ↦ by
            have := congrArg (fun f ↦ f (Sum.inl 0)) h; simp at this
          have hne21 : α.1 + Finsupp.single (Sum.inl 1) 2 ≠ α.1 + Finsupp.single (Sum.inl 0) 2 :=
            fun h ↦ by have := congrArg (fun f ↦ f (Sum.inl 0)) h; simp at this
          simp [MvPolynomial.coeff_monomial, hne01, hne21]
        have hm2 : α.1 + Finsupp.single (Sum.inl 1) 2 ∈ altMomentMonomials 2 2 := by
          apply hsupp; rw [hmul_eq, MvPolynomial.mem_support_iff]
          have hne02 : α.1 ≠ α.1 + Finsupp.single (Sum.inl 1) 2 := fun h ↦ by
            have := congrArg (fun f ↦ f (Sum.inl 1)) h; simp at this
          have hne12 : α.1 + Finsupp.single (Sum.inl 0) 2 ≠ α.1 + Finsupp.single (Sum.inl 1) 2 :=
            fun h ↦ by have := congrArg (fun f ↦ f (Sum.inl 1)) h; simp at this
          simp [MvPolynomial.coeff_monomial, hne02, hne12]
        have hsum_split :
            (∑ β ∈ altMomentMonomials 2 2,
              (T.toSemialgebraicPOP.eqCon (Sum.inl 0) *
                MvPolynomial.monomial α.1 1).coeff β * altMomentVal β) =
            (∑ β ∈ altMomentMonomials 2 2,
              (MvPolynomial.monomial α.1 (1 : ℝ)).coeff β * altMomentVal β) -
            (∑ β ∈ altMomentMonomials 2 2,
              (MvPolynomial.monomial (α.1 + Finsupp.single (Sum.inl 0) 2) (1 : ℝ)).coeff β *
                altMomentVal β) -
            (∑ β ∈ altMomentMonomials 2 2,
              (MvPolynomial.monomial (α.1 + Finsupp.single (Sum.inl 1) 2) (1 : ℝ)).coeff β *
                altMomentVal β) := by
          simp_rw [hmul_eq, MvPolynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib]
        rw [hsum_split]
        simp [hm0, hm1, hm2, Finset.sum_ite_eq, altMomentVal_eq_zero_of_so2EqPoly]
      · have hmul_eq : T.toSemialgebraicPOP.eqCon (Sum.inr i) * MvPolynomial.monomial α.1 1 =
            MvPolynomial.monomial (α.1 + Finsupp.single (Sum.inr i) 2) 1 -
              MvPolynomial.monomial α.1 1 := by
          rw [congrArg (· * MvPolynomial.monomial α.1 1) (T.toSemialgebraicPOP_eqCon_inr i),
            sub_mul, one_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
            mul_one, add_comm α.1]
        have hmem_hi : α.1 + Finsupp.single (Sum.inr i) 2 ∈ altMomentMonomials 2 2 := by
          apply hsupp; rw [hmul_eq, MvPolynomial.mem_support_iff]
          simp [MvPolynomial.coeff_monomial]
        rw [altMomentMonomials_def, Finset.mem_image] at hmem_hi
        obtain ⟨⟨u, w⟩, _, huw⟩ := hmem_hi
        dsimp only at huw
        have hinr : 2 ≤ ∑ j : Fin 2, (altBasisMonomial u + altBasisMonomial w) (Sum.inr j) := by
          rw [huw, Fin.sum_univ_two]
          fin_cases i <;> simp <;> omega
        have hu1 := sum_inr_altBasisMonomial_le_one u
        have hw1 := sum_inr_altBasisMonomial_le_one w
        simp_rw [Finsupp.add_apply, Finset.sum_add_distrib] at hinr
        have hu_eq1 : (∑ j : Fin 2, altBasisMonomial u (Sum.inr j)) = 1 := by omega
        have hw_eq1 : (∑ j : Fin 2, altBasisMonomial w (Sum.inr j)) = 1 := by omega
        rcases u with _ | i₁ <;> rcases w with _ | i₂
        · simp [Finsupp.mapDomain_of_notMem_range] at hu_eq1
        · simp [Finsupp.mapDomain_of_notMem_range] at hu_eq1
        · simp [Finsupp.mapDomain_of_notMem_range] at hw_eq1
        · have hinl0 : ∀ a : Fin 2, α.1 (Sum.inl a) = 0 := fun a ↦ by
            have h0 := congrArg (fun f : (Fin 2 ⊕ Fin 2) →₀ ℕ ↦ f (Sum.inl a)) huw
            simp at h0; exact h0.symm
          have hi_sum : (∑ j : Fin 2, ((α.1 : (Fin 2 ⊕ Fin 2) →₀ ℕ) (Sum.inr j) +
              (Finsupp.single (Sum.inr i) 2 : (Fin 2 ⊕ Fin 2) →₀ ℕ) (Sum.inr j))) = 2 := by
            have hsub : ∀ j : Fin 2, (altBasisMonomial (d := 2) (Sum.inr i₁) +
                altBasisMonomial (d := 2) (Sum.inr i₂)) (Sum.inr j) =
                α.1 (Sum.inr j) +
                  (Finsupp.single (Sum.inr i) 2 : (Fin 2 ⊕ Fin 2) →₀ ℕ) (Sum.inr j) :=
              fun j ↦ congrArg (fun f : (Fin 2 ⊕ Fin 2) →₀ ℕ ↦ f (Sum.inr j)) huw
            simp_rw [← hsub, Finsupp.add_apply, Finset.sum_add_distrib, hu_eq1, hw_eq1]
          have hinr0 : ∀ j : Fin 2, α.1 (Sum.inr j) = 0 := fun j ↦ by
            rw [Fin.sum_univ_two] at hi_sum
            fin_cases i <;> fin_cases j <;> dsimp only <;> simp at hi_sum ⊢ <;> omega
          have hα0 : α.1 = 0 := Finsupp.ext fun | Sum.inl a => hinl0 a | Sum.inr j => hinr0 j
          have hm0 : (0 : (Fin 2 ⊕ Fin 2) →₀ ℕ) ∈ altMomentMonomials 2 2 :=
            (Finset.mem_filter.mp α.2).1 |> fun h ↦ hα0 ▸ h
          have hm1 : Finsupp.single (Sum.inr i) 2 ∈ altMomentMonomials 2 2 := by
            simpa [hα0] using (show α.1 + Finsupp.single (Sum.inr i) 2 ∈ altMomentMonomials 2 2 by
              rw [← huw]; exact add_altBasisMonomial_mem (Sum.inr i₁) (Sum.inr i₂))
          rw [hmul_eq, hα0, zero_add]
          have hsplit_inr :
              (∑ β ∈ altMomentMonomials 2 2,
                (MvPolynomial.monomial (Finsupp.single (Sum.inr i) 2) (1 : ℝ) -
                  MvPolynomial.monomial (0 : (Fin 2 ⊕ Fin 2) →₀ ℕ) (1 : ℝ)).coeff β *
                  altMomentVal β) =
              (∑ β ∈ altMomentMonomials 2 2,
                (MvPolynomial.monomial (Finsupp.single (Sum.inr i) 2) (1 : ℝ)).coeff β *
                  altMomentVal β) -
              (∑ β ∈ altMomentMonomials 2 2,
                (MvPolynomial.monomial (0 : (Fin 2 ⊕ Fin 2) →₀ ℕ) (1 : ℝ)).coeff β *
                  altMomentVal β) := by
            simp_rw [MvPolynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib]
          rw [hsplit_inr]
          simp only [MvPolynomial.coeff_monomial, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, hm1, hm0, ↓reduceIte, altMomentVal_zero]
          fin_cases i <;> simp [altMomentVal]
  have hobj0 : T.altSsrSDP.primalObj X = 0 := by
    rw [MultiBlockSDP.primalObj_apply, PiLp.inner_apply, Fintype.sum_unique]
    change inner ℝ (altPolyMatrix 2 2 T.toSemialgebraicPOP.obj) (X.ofLp ()) = 0
    let b0 : BoundedDegreeIndex (Fin 2) 2 := ⟨0, by simp⟩
    have h0_mem : (0 : (Fin 2 ⊕ Fin 2) →₀ ℕ) ∈ altMomentMonomials 2 2 := by
      simpa [b0] using (altMomentMonomials_contains_tls_monomials 2 2).1 b0
    have hx00 : Finsupp.single (Sum.inl 0) 2 ∈ altMomentMonomials 2 2 := by
      simpa using (altMomentMonomials_contains_tls_monomials 2 2).1
        ⟨Finsupp.single 0 2, by simp⟩
    have hx11 : Finsupp.single (Sum.inl 1) 2 ∈ altMomentMonomials 2 2 := by
      simpa using (altMomentMonomials_contains_tls_monomials 2 2).1
        ⟨Finsupp.single 1 2, by simp⟩
    have hth (i : Fin 2) : Finsupp.single (Sum.inr i) 1 ∈ altMomentMonomials 2 2 := by
      simpa [b0] using (altMomentMonomials_contains_tls_monomials 2 2).2.1 i b0
    have hthx0 (i : Fin 2) :
        Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl 0) 1 ∈ altMomentMonomials 2 2 := by
      simpa using (altMomentMonomials_contains_tls_monomials 2 2).2.1 i
        ⟨Finsupp.single 0 1, by simp⟩
    have hthx00 (i : Fin 2) :
        Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl 0) 2 ∈ altMomentMonomials 2 2 := by
      simpa using (altMomentMonomials_contains_tls_monomials 2 2).2.1 i
        ⟨Finsupp.single 0 2, by simp⟩
    have hthx11 (i : Fin 2) :
        Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl 1) 2 ∈ altMomentMonomials 2 2 := by
      simpa using (altMomentMonomials_contains_tls_monomials 2 2).2.1 i
        ⟨Finsupp.single 1 2, by simp⟩
    have hobj_poly : T.toSemialgebraicPOP.obj =
        MvPolynomial.monomial 0 3 +
        MvPolynomial.monomial (Finsupp.single (Sum.inl 0) 2) 2 +
        MvPolynomial.monomial (Finsupp.single (Sum.inl 1) 2) 2 +
        MvPolynomial.monomial (Finsupp.single (Sum.inr 0) 1) (1 / 2) +
        MvPolynomial.monomial (Finsupp.single (Sum.inr 1) 1) (1 / 2) +
        MvPolynomial.monomial (Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inl 0) 1) (-2) +
        MvPolynomial.monomial (Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inl 0) 1) 2 +
        MvPolynomial.monomial (Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inl 0) 2) 1 +
        MvPolynomial.monomial (Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inl 1) 2) 1 +
        MvPolynomial.monomial (Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inl 0) 2) 1 +
        MvPolynomial.monomial (Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inl 1) 2) 1 := by
      refine MvPolynomial.funext fun v ↦ ?_
      simp only [T, singleRotAvg2DTLS_def, PolyTLSProblem.toSemialgebraicPOP_def,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, map_sub, map_mul, map_one, MvPolynomial.eval_C,
        MvPolynomial.eval_X, MvPolynomial.eval_rename, Function.comp_def, eval_so2ChordalSqPoly,
        matFrobSq_apply, so2ParamMatrix_zero_zero, so2ParamMatrix_zero_one,
        so2ParamMatrix_one_zero, so2ParamMatrix_one_one, map_zero, add_zero,
        MvPolynomial.eval_monomial, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
          (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index, Finsupp.prod_zero_index, pow_zero, pow_one, one_mul, mul_one]
      simp only [Matrix.one_apply, Matrix.neg_apply, Fin.reduceEq, ↓reduceIte, neg_zero]
      ring
    rw [hobj_poly]
    simp only [inner_altPolyMatrix_add]
    rw [inner_altPolyMatrix_monomial 0 3 h0_mem hG_entry,
      inner_altPolyMatrix_monomial _ 2 hx00 hG_entry,
      inner_altPolyMatrix_monomial _ 2 hx11 hG_entry,
      inner_altPolyMatrix_monomial _ (1 / 2) (hth 0) hG_entry,
      inner_altPolyMatrix_monomial _ (1 / 2) (hth 1) hG_entry,
      inner_altPolyMatrix_monomial _ (-2) (hthx0 0) hG_entry,
      inner_altPolyMatrix_monomial _ 2 (hthx0 1) hG_entry,
      inner_altPolyMatrix_monomial _ 1 (hthx00 0) hG_entry,
      inner_altPolyMatrix_monomial _ 1 (hthx11 0) hG_entry,
      inner_altPolyMatrix_monomial _ 1 (hthx00 1) hG_entry,
      inner_altPolyMatrix_monomial _ 1 (hthx11 1) hG_entry]
    simp [altMomentVal]; norm_num
  have hle0 : T.altSsrSDP.primalOptVal ≤ (0 : EReal) :=
    calc T.altSsrSDP.primalOptVal ≤ (T.altSsrSDP.primalObj X : EReal) :=
          MultiBlockSDP.primalOptVal_le_of_mem_spectrahedron hX_mem
      _ = (0 : EReal) := by rw [hobj0]; rfl
  have hopt1 : T.toSemialgebraicPOP.popInf = (1 : EReal) := singleRotAvg2D_counter_optVal
  refine ⟨hle0, hopt1 ▸ EReal.coe_lt_coe_iff.mpr zero_lt_one,
    hle0.trans_lt (hopt1 ▸ EReal.coe_lt_coe_iff.mpr zero_lt_one)⟩

end AltBasisInexactness

/-! ### Relaxed-Manifold Local Search in `STRIDE` -/

section RelaxedLocalSearch

/-- Exact equivalence: `T.ssrLift x θ ∈ T.ssrSDP.spectrahedron` if and only if
`(x, θ) ∈ T.binaryFeasibleSet`. -/
theorem PolyTLSProblem.ssrLift_mem_spectrahedron_iff {d N lh lg : ℕ} {T : PolyTLSProblem d N lh lg}
    (hQ : T.IsQuadraticConstrained) {x : Fin d → ℝ} {θ : Fin N → ℝ} :
    T.ssrLift x θ ∈ T.ssrSDP.spectrahedron ↔ (x, θ) ∈ T.binaryFeasibleSet := by
  refine ⟨fun hmem ↦ ?_, T.ssrLift_mem_spectrahedron hQ⟩
  obtain ⟨hpsd, _, heq, hloc⟩ := T.mem_spectrahedron_ssrSDP_iff.mp hmem
  rw [← T.mem_popFeasibleSet_toSemialgebraicPOP_iff, SemialgebraicPOP.mem_popFeasibleSet_iff]
  refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
  · have hk := heq k ⟨0, zero_mem_ssrEqMultipliers
      (T.support_eqConstraint_subset_sparseMomentMonomials hQ k)⟩
    rwa [T.ofLp_ssrLift_none, MvPolynomial.monomial_zero', map_one, mul_one,
      inner_sparsePolyMatrix_sparseMomentSymm
        (T.support_eqConstraint_subset_sparseMomentMonomials hQ k)] at hk
  · let u₀ : T.SsrBlockIdx (some j) := ⟨none, none_mem_ssrLocIdxSet d N (T.ineqConstraint j)⟩
    have hdiag : 0 ≤ ((T.ssrLift x θ).ofLp (some j)).toMatrix u₀ u₀ := (hpsd (some j)).diag_nonneg
    have hp0 : orderOneMonomial (none : OrderOneIdx d N) + orderOneMonomial none = 0 := by
      rw [orderOneMonomial_def]; simp
    rwa [hloc j u₀ u₀, T.ofLp_ssrLift_none, hp0, MvPolynomial.monomial_zero', map_one, mul_one,
      ← T.toSemialgebraicPOP_ineqCon j, inner_sparsePolyMatrix_sparseMomentSymm
        (T.support_ineqConstraint_subset_sparseMomentMonomials hQ j)] at hdiag

/-- **`STRIDE` Global Convergence Under Relaxed-Manifold Local Search**:
Replacing the constrained NLP solver in `STRIDE` with any unconstrained or relaxed-manifold local
search map `nlpRelaxed` (not required to preserve `P.spectrahedron`) produces a valid
`P.IsStrideTrajectory` preserving spectrahedron feasibility and converging globally to
`P.primalOptVal`. -/
theorem MultiBlockSDP.stride_global_convergence_relaxed_local_search {B : Type*} {Idx : B → Type*}
    [Fintype B] [∀ b, Fintype (Idx b)] {m : ℕ} {P : MultiBlockSDP B Idx m}
    (hSlater : P.HasPrimalSlater) {ε : ℝ} (hε : 0 < ε) {σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k)
    (hσ_mono : Monotone σ)
    {X₀ : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    (hX₀ : X₀ ∈ ProperCone.multiBlockPsdCone Idx)
    (nlpRelaxed : (PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) →
      PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    ∃ (X S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b))
      (y : ℕ → EuclideanSpace ℝ (Fin m)),
      X 0 = X₀ ∧
      (∀ k, X (k + 1) = P.strideAcceptReject ε (P.pgdStep (σ k) (X k))
        (nlpRelaxed (P.pgdStep (σ k) (X k)))) ∧
      P.IsStrideTrajectory ε σ X y S ∧
      (∀ k, X (k + 1) ∈ P.spectrahedron) ∧
      Filter.Tendsto (fun k ↦ (P.primalObj (X k) : EReal)) Filter.atTop (𝓝 P.primalOptVal) := by
  obtain ⟨X, y, S, h0, _, _, hX_rec, htraj⟩ := P.exists_isStrideTrajectory hSlater ε σ hX₀
    (ProperCone.multiBlockPsdCone Idx).zero_mem 0 (fun _ ↦ nlpRelaxed)
  exact ⟨X, S, y, h0, hX_rec, htraj, fun k ↦ htraj.mem_spectrahedron_succ k,
    P.stride_global_convergence hSlater hε hσ_pos hσ_mono htraj⟩

/-- Relaxed-manifold smooth domains strictly contain the constrained perception domains in
Examples 3–6 (`ballPoly`, `fovConePoly`, and bounded positive orthant). -/
theorem relaxedDomain_contains_domain_examples {N K : ℕ} {T α : ℝ} (hT : 0 ≤ T)
    (hα : α ∈ Set.Ioo 0 Real.pi)
    (measPC : Fin N → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (measMesh : Fin N → (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (beta : Fin N → ℝ) (lam : ℝ)
    (measCat : Fin N → (Fin 3 → ℝ) × (Fin K → Fin 3 → ℝ)) :
    ((pointCloudReg T measPC beta).domain ⊂
        {x | poseRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}) ∧
      ((meshReg T measMesh beta).domain ⊂
        {x | poseRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}) ∧
      ((absPoseEst T α measPC beta).domain ⊂
        {x | poseRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}) ∧
      ((categoryPerception T lam measCat beta).domain ⊂
        {x | poseRot (fun a ↦ x (catPoseVarIdx a)) ∈
            Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
          ∀ k : Fin K, 0 ≤ x (catShapeVarIdx k)}) := by
  let _ := hα
  let xOut12 : Fin 12 → ℝ := fun a ↦
    if h : a.1 < 9 then so3VecEquiv (1 : Matrix (Fin 3) (Fin 3) ℝ) ⟨a.1, h⟩ else T + 1
  have hxOut12_rot : poseRot xOut12 = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have hvec : (fun k : Fin 9 ↦ xOut12 (poseRotVarIdx k)) =
        so3VecEquiv (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext k; simp [xOut12, poseRotVarIdx_def, k.isLt]
    rw [poseRot_apply, hvec, LinearEquiv.symm_apply_apply]
  have hxOut12_norm : T < ‖WithLp.toLp 2 (poseTrans xOut12)‖ := by
    have hge : T + 1 ≤ ‖WithLp.toLp 2 (poseTrans xOut12)‖ := by
      have hi : |poseTrans xOut12 0| ≤ ‖WithLp.toLp 2 (poseTrans xOut12)‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 (poseTrans xOut12)) 0
      have h0 : poseTrans xOut12 0 = T + 1 := by simp [xOut12, poseTrans_apply, poseTransVarIdx_def]
      rw [h0, abs_of_pos (by linarith)] at hi
      exact hi
    linarith
  let xOutCat : Fin (12 + K) → ℝ := fun a ↦
    if h : a.1 < 12 then xOut12 ⟨a.1, h⟩ else 0
  have hxOutCat_rot : (fun a : Fin 12 ↦ xOutCat (catPoseVarIdx a)) = xOut12 := by
    ext a; simp [xOutCat, catPoseVarIdx_def, a.isLt]
  refine ⟨⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩, ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩,
      ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩, ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩⟩
  · rw [pointCloudReg_def] at hx; exact hx.1
  · have hmem := hsub (show poseRot xOut12 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ by
      rw [hxOut12_rot]; exact Submonoid.one_mem _)
    rw [pointCloudReg_def] at hmem; linarith [hmem.2]
  · rw [meshReg_def] at hx; exact hx.1
  · have hmem := hsub (show poseRot xOut12 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ by
      rw [hxOut12_rot]; exact Submonoid.one_mem _)
    rw [meshReg_def] at hmem; linarith [hmem.2]
  · rw [absPoseEst_def] at hx; exact hx.1
  · have hmem := hsub (show poseRot xOut12 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ by
      rw [hxOut12_rot]; exact Submonoid.one_mem _)
    rw [absPoseEst_def] at hmem; linarith [hmem.2.1]
  · rw [categoryPerception_def] at hx
    obtain ⟨h1, _, h2, _⟩ := hx
    rw [catRot_apply] at h1
    exact ⟨h1, fun k ↦ (catShape_apply x k).symm ▸ h2 k⟩
  · have hmem := hsub ⟨by rw [hxOutCat_rot, hxOut12_rot]; exact Submonoid.one_mem _,
        fun k ↦ by simp [xOutCat, catShapeVarIdx_def]⟩
    rw [categoryPerception_def] at hmem
    dsimp only at hmem
    have ht : catTrans xOutCat = poseTrans xOut12 := by
      ext i
      rw [catTrans_apply, poseTrans_apply]
      exact congrArg (fun f ↦ f (poseTransVarIdx i)) hxOutCat_rot
    have ht' := hmem.2.1
    rw [ht] at ht'
    linarith

/-- Whenever a relaxed-manifold NLP output `(xHat, θHat)` violates `T.binaryFeasibleSet`,
`T.ssrSDP.strideAcceptReject` rejects its lifted matrix `T.ssrLift xHat θHat` and keeps `XBar`.
-/
theorem strideAcceptReject_rejects_infeasible_ssrLift {d N lh lg : ℕ}
    {T : PolyTLSProblem d N lh lg} (hQ : T.IsQuadraticConstrained) (ε : ℝ)
    (XBar : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b))
    {xHat : Fin d → ℝ} {θHat : Fin N → ℝ} (hnot : (xHat, θHat) ∉ T.binaryFeasibleSet) :
    T.ssrSDP.strideAcceptReject ε XBar (T.ssrLift xHat θHat) = XBar := by
  rw [MultiBlockSDP.strideAcceptReject_apply]
  split_ifs with h
  · exfalso; exact hnot ((T.ssrLift_mem_spectrahedron_iff hQ).mp h.2)
  · rfl

end RelaxedLocalSearch

end Papers.arxiv_2109_03349
