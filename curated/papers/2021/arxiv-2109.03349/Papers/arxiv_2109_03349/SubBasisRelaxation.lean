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

public import Papers.arxiv_2109_03349.SparseRelaxation

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Sub-Basis Sparse Semidefinite Relaxations

This module formalizes the general sub-basis sparse semidefinite relaxation infrastructure used
to specialize `(SSR)` to smaller monomial subsets `BSub ⊆ SparseBasisIdx d N` containing the
order-`1` monomials `[1 ; x ; θ]` (Supplementary Section A5 of Heng Yang and Luca Carlone,
*Certifiably Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable
Global Optimization*, `arXiv:2109.03349v1`), verified under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2109.03349v1`:
- `\label{sec:app-reduce-mra}` (`sections/app-mra-reduction.tex`) and `\label{thm:sparserelaxtls}`
  (`sections/sdprelax.tex`): `HasOrderOneBasis`, `subBasisMomentMonomials`,
  `subBasisEqMultipliers`, `subBasisLocIdxSet`, `IsSubBasisMomentConsistent`,
  `subBasisPolyMatrix`, `subBasisMomentSymm`, `PolyTLSProblem.subBasisSsrSDP`,
  `PolyTLSProblem.subBasisSsrLift`, `PolyTLSProblem.subBasisSsrLift_mem_spectrahedron`,
  `PolyTLSProblem.subBasisSsrSDP_primalOptVal_le_optVal`,
  `PolyTLSProblem.subBasisSsrSDP_primalOptVal_le_ssrSDP_primalOptVal`,
  `PolyTLSProblem.subBasisSsrSDP_primalOptVal_mono`,
  `PolyTLSProblem.subBasisSsrSDP_optimality_certificate`,
  `PolyTLSProblem.ssrSDP_primalOptVal_le_subBasisSsrSDP_of_eq_univ`.
-/

public section

namespace Papers.arxiv_2109_03349

open Optimization.SumOfSquares

/-! ### Sub-Basis Moment Monomials and Matrix Representations -/

section SubBasisSDP

/-- Requirement that a sparse basis subset `BSub` contains the order-`1` monomials `[1 ; x ; θ]`. -/
def HasOrderOneBasis {d N : ℕ} (BSub : Finset (SparseBasisIdx d N)) : Prop :=
  (none, none) ∈ BSub ∧ (∀ a : Fin d, (some a, none) ∈ BSub) ∧ ∀ k : Fin N, (none, some k) ∈ BSub

/-- Characterization of `HasOrderOneBasis`. -/
@[simp, grind =] theorem hasOrderOneBasis_iff {d N : ℕ} {BSub : Finset (SparseBasisIdx d N)} :
    HasOrderOneBasis BSub ↔
      (none, none) ∈ BSub ∧ (∀ a : Fin d, (some a, none) ∈ BSub) ∧
        ∀ k : Fin N, (none, some k) ∈ BSub := by rfl

/-- Unique monomial exponent set `mono(X_{BSub})` induced by a basis subset `BSub`. -/
noncomputable def subBasisMomentMonomials {d N : ℕ}
    (BSub : Finset (SparseBasisIdx d N)) : Finset ((Fin d ⊕ Fin N) →₀ ℕ) :=
  (BSub ×ˢ BSub).image fun p ↦ sparseBasisMonomial p.1 + sparseBasisMonomial p.2

/-- Definitional image formula for `subBasisMomentMonomials`. -/
theorem subBasisMomentMonomials_def {d N : ℕ} (BSub : Finset (SparseBasisIdx d N)) :
    subBasisMomentMonomials BSub =
      (BSub ×ˢ BSub).image fun p ↦ sparseBasisMonomial p.1 + sparseBasisMonomial p.2 := by rfl

/-- Product of `sparseBasisMonomial` values on `u, w ∈ BSub` lies in `subBasisMomentMonomials`. -/
theorem add_sparseBasisMonomial_mem_subBasis {d N : ℕ} {BSub : Finset (SparseBasisIdx d N)}
    {u w : SparseBasisIdx d N} (hu : u ∈ BSub) (hw : w ∈ BSub) :
    sparseBasisMonomial u + sparseBasisMonomial w ∈ subBasisMomentMonomials BSub := by
  rw [subBasisMomentMonomials_def]
  exact Finset.mem_image.mpr ⟨(u, w), Finset.mem_product.mpr ⟨hu, hw⟩, rfl⟩

/-- Monotonicity of `subBasisMomentMonomials` under basis inclusion. -/
theorem subBasisMomentMonomials_mono {d N : ℕ} {B₁ B₂ : Finset (SparseBasisIdx d N)}
    (hSub : B₁ ⊆ B₂) : subBasisMomentMonomials B₁ ⊆ subBasisMomentMonomials B₂ := by
  intro α hα; rw [subBasisMomentMonomials_def, Finset.mem_image] at hα
  obtain ⟨⟨u, w⟩, huw, rfl⟩ := hα
  exact add_sparseBasisMonomial_mem_subBasis
    (hSub (Finset.mem_product.mp huw).1) (hSub (Finset.mem_product.mp huw).2)

/-- Every monomial in `subBasisMomentMonomials BSub` belongs to `sparseMomentMonomials d N`. -/
theorem subBasisMomentMonomials_subset_sparseMomentMonomials {d N : ℕ}
    (BSub : Finset (SparseBasisIdx d N)) :
    subBasisMomentMonomials BSub ⊆ sparseMomentMonomials d N := by
  intro α hα; rw [subBasisMomentMonomials_def, Finset.mem_image] at hα
  obtain ⟨⟨u, w⟩, _, rfl⟩ := hα
  rw [sparseMomentMonomials_def]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (u, w))

/-- When `BSub = Finset.univ`, `subBasisMomentMonomials BSub = sparseMomentMonomials d N`. -/
theorem subBasisMomentMonomials_univ {d N : ℕ} :
    subBasisMomentMonomials (d := d) (N := N) Finset.univ = sparseMomentMonomials d N := by
  ext α; simp [subBasisMomentMonomials_def, sparseMomentMonomials_def]

/-- Canonical representative pair `(u, w)` in `BSub × BSub` for `α ∈ subBasisMomentMonomials BSub`.
-/
noncomputable def subBasisMonomialRep {d N : ℕ} {BSub : Finset (SparseBasisIdx d N)}
    (α : subBasisMomentMonomials BSub) :
    {u : SparseBasisIdx d N // u ∈ BSub} × {u : SparseBasisIdx d N // u ∈ BSub} :=
  let p := (Finset.mem_image.mp α.2).choose
  have hp := (Finset.mem_image.mp α.2).choose_spec
  (⟨p.1, (Finset.mem_product.mp hp.1).1⟩, ⟨p.2, (Finset.mem_product.mp hp.1).2⟩)

@[simp] theorem sparseBasisMonomial_subBasisMonomialRep {d N : ℕ}
    {BSub : Finset (SparseBasisIdx d N)} (α : subBasisMomentMonomials BSub) :
    sparseBasisMonomial (subBasisMonomialRep α).1.1 +
      sparseBasisMonomial (subBasisMonomialRep α).2.1 = α.1 :=
  (Finset.mem_image.mp α.2).choose_spec.2

private noncomputable def subSymmEntry {n : Type*} [DecidableEq n] (i j : n) :
    Matrix.SymmFrobenius n :=
  if i = j then Matrix.SymmFrobenius.symmSingle i i
  else (2 : ℝ)⁻¹ • Matrix.SymmFrobenius.symmSingle i j

private lemma inner_subSymmEntry_left {n : Type*} [Fintype n] [DecidableEq n] (i j : n)
    (X : Matrix.SymmFrobenius n) : inner ℝ (subSymmEntry i j) X = X.toMatrix i j := by
  dsimp [subSymmEntry]; split_ifs with h
  · subst h; exact Matrix.SymmFrobenius.inner_symmSingle_self_left i X
  · rw [real_inner_smul_left, Matrix.SymmFrobenius.inner_symmSingle_left_of_ne h X]; ring

/-- Moment consistency on a sub-basis `BSub` (`M (none, none) (none, none) = 1` and agreement on
matching product monomials). -/
def IsSubBasisMomentConsistent {d N : ℕ} {BSub : Finset (SparseBasisIdx d N)}
    (h1 : (none, none) ∈ BSub)
    (M : Matrix {u : SparseBasisIdx d N // u ∈ BSub}
      {u : SparseBasisIdx d N // u ∈ BSub} ℝ) : Prop :=
  M ⟨(none, none), h1⟩ ⟨(none, none), h1⟩ = 1 ∧
    ∀ u₁ w₁ u₂ w₂ : {u : SparseBasisIdx d N // u ∈ BSub},
      sparseBasisMonomial u₁.1 + sparseBasisMonomial w₁.1 =
        sparseBasisMonomial u₂.1 + sparseBasisMonomial w₂.1 → M u₁ w₁ = M u₂ w₂

/-- Redundant equality multipliers whose product with `h` remains inside `subBasisMomentMonomials`.
-/
noncomputable def subBasisEqMultipliers {d N : ℕ} (BSub : Finset (SparseBasisIdx d N))
    (h : MvPolynomial (Fin d ⊕ Fin N) ℝ) : Finset ((Fin d ⊕ Fin N) →₀ ℕ) :=
  (subBasisMomentMonomials BSub).filter fun α ↦
    (h * MvPolynomial.monomial α 1).support ⊆ subBasisMomentMonomials BSub

@[simp] theorem mem_subBasisEqMultipliers_iff {d N : ℕ} {BSub : Finset (SparseBasisIdx d N)}
    {h : MvPolynomial (Fin d ⊕ Fin N) ℝ} {α : (Fin d ⊕ Fin N) →₀ ℕ} :
    α ∈ subBasisEqMultipliers BSub h ↔ α ∈ subBasisMomentMonomials BSub ∧
      (h * MvPolynomial.monomial α 1).support ⊆ subBasisMomentMonomials BSub := by
  rw [subBasisEqMultipliers]; exact Finset.mem_filter

theorem subBasisEqMultipliers_subset_ssrEqMultipliers {d N : ℕ}
    (BSub : Finset (SparseBasisIdx d N)) (h : MvPolynomial (Fin d ⊕ Fin N) ℝ) :
    subBasisEqMultipliers BSub h ⊆ ssrEqMultipliers d N h := fun _ hα ↦
  let hα' := mem_subBasisEqMultipliers_iff.mp hα
  mem_ssrEqMultipliers_iff.mpr ⟨subBasisMomentMonomials_subset_sparseMomentMonomials BSub hα'.1,
    hα'.2.trans (subBasisMomentMonomials_subset_sparseMomentMonomials BSub)⟩

/-- Monotonicity of `subBasisEqMultipliers` under `B₁ ⊆ B₂`. -/
theorem subBasisEqMultipliers_mono {d N : ℕ} {B₁ B₂ : Finset (SparseBasisIdx d N)}
    (hSub : B₁ ⊆ B₂) (h : MvPolynomial (Fin d ⊕ Fin N) ℝ) :
    subBasisEqMultipliers B₁ h ⊆ subBasisEqMultipliers B₂ h := fun _ hα ↦
  let hα' := mem_subBasisEqMultipliers_iff.mp hα
  mem_subBasisEqMultipliers_iff.mpr ⟨subBasisMomentMonomials_mono hSub hα'.1,
    hα'.2.trans (subBasisMomentMonomials_mono hSub)⟩

/-- Universal order-`1` localizing principal index set (`Finset.univ` when `g.totalDegree = 0` and
`{none}` otherwise), valid for every order-`1` sub-basis `BSub` (`HasOrderOneBasis BSub`). -/
noncomputable def subBasisLocIdxSet (d N : ℕ) (g : MvPolynomial (Fin d) ℝ) :
    Finset (OrderOneIdx d N) :=
  if g.totalDegree = 0 then Finset.univ else {none}

theorem subBasisLocIdxSet_subset_ssrLocIdxSet {d N : ℕ} (g : MvPolynomial (Fin d) ℝ) :
    subBasisLocIdxSet d N g ⊆ ssrLocIdxSet d N g := by
  rw [subBasisLocIdxSet, ssrLocIdxSet_def]
  split_ifs with h
  · exact Finset.Subset.rfl
  · simp [Finset.singleton_subset_iff]

@[simp] theorem none_mem_subBasisLocIdxSet (d N : ℕ) (g : MvPolynomial (Fin d) ℝ) :
    none ∈ subBasisLocIdxSet d N g := by
  rw [subBasisLocIdxSet]; split_ifs <;> simp

/-- Under `HasOrderOneBasis BSub`, any polynomial in `Fin d` of total degree `≤ 2` has renamed
support inside `subBasisMomentMonomials BSub`. -/
theorem support_rename_inl_subset_subBasis {d N : ℕ} {BSub : Finset (SparseBasisIdx d N)}
    (hB : HasOrderOneBasis BSub) {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ 2) :
    (MvPolynomial.rename Sum.inl p : MvPolynomial (Fin d ⊕ Fin N) ℝ).support ⊆
      subBasisMomentMonomials BSub := by
  have hB' := hasOrderOneBasis_iff.mp hB
  intro α hα
  rw [MvPolynomial.support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hα
  obtain ⟨γ, hγ, rfl⟩ := hα
  have hdeg : (∑ a : Fin d, γ a) ≤ 2 := by
    have ht : γ.degree ≤ 2 := (MvPolynomial.le_totalDegree hγ).trans hp
    change ∑ a ∈ γ.support, γ a ≤ 2 at ht
    rwa [Finset.sum_subset (Finset.subset_univ γ.support)
      fun _ _ hs ↦ Finsupp.notMem_support_iff.mp hs] at ht
  have hmem : (Finsupp.mapDomain Sum.inl γ : (Fin d ⊕ Fin N) →₀ ℕ) ∈
      sparseMomentMonomials d N := by
    rw [mem_sparseMomentMonomials_iff]
    exact ⟨by simp [Finsupp.mapDomain_apply' Set.univ γ (Set.subset_univ _)
        Sum.inl_injective.injOn, hdeg],
      by simp [Finsupp.mapDomain_of_notMem_range]⟩
  obtain ⟨ox₁, ox₂, hox⟩ : ∃ ox₁ ox₂ : Option (Fin d), ∀ a : Fin d,
      γ a = Option.elim ox₁ 0 (fun b ↦ Finsupp.single b 1 a) +
        Option.elim ox₂ 0 (fun b ↦ Finsupp.single b 1 a) := by
    have heq := mem_sparseMomentMonomials_iff.mp hmem
    rw [sparseMomentMonomials_def, Finset.mem_image] at hmem
    obtain ⟨⟨u, w⟩, _, huw⟩ := hmem
    refine ⟨u.1, w.1, fun a ↦ ?_⟩
    have ha := congrArg (fun f : (Fin d ⊕ Fin N) →₀ ℕ ↦ f (Sum.inl a)) huw
    simp only [Finsupp.add_apply, sparseBasisMonomial_def, Finsupp.mapDomain_apply' Set.univ γ
      (Set.subset_univ _) Sum.inl_injective.injOn (Set.mem_univ a)] at ha
    rw [← ha]; rcases u.1 with _ | b₁ <;> rcases w.1 with _ | b₂ <;> rcases u.2 with _ | _ <;>
      rcases w.2 with _ | _ <;> simp [Finsupp.single_apply]
  have hu₁ : (ox₁, none) ∈ BSub := match ox₁ with | none => hB'.1 | some a => hB'.2.1 a
  have hu₂ : (ox₂, none) ∈ BSub := match ox₂ with | none => hB'.1 | some a => hB'.2.1 a
  convert add_sparseBasisMonomial_mem_subBasis hu₁ hu₂ using 1
  ext s; rcases s with a | i
  · rw [Finsupp.add_apply, Finsupp.mapDomain_apply' Set.univ γ (Set.subset_univ _)
      Sum.inl_injective.injOn (Set.mem_univ a), hox a]
    rcases ox₁ with _ | b₁ <;> rcases ox₂ with _ | b₂ <;>
      simp [sparseBasisMonomial_def, Finsupp.single_apply]
  · rcases ox₁ with _ | b₁ <;> rcases ox₂ with _ | b₂ <;>
      simp [Finsupp.mapDomain_of_notMem_range, sparseBasisMonomial_def]

/-- Constant monomial `0` lies in `subBasisMomentMonomials BSub` whenever `(none, none) ∈ BSub`. -/
theorem zero_mem_subBasisMomentMonomials {d N : ℕ} {BSub : Finset (SparseBasisIdx d N)}
    (h1 : (none, none) ∈ BSub) : (0 : (Fin d ⊕ Fin N) →₀ ℕ) ∈ subBasisMomentMonomials BSub := by
  convert add_sparseBasisMonomial_mem_subBasis h1 h1 using 1; simp

/-- Degree-`1` monomial `θ_i` lies in `subBasisMomentMonomials BSub` under `HasOrderOneBasis`. -/
theorem single_inr_mem_subBasisMomentMonomials {d N : ℕ}
    {BSub : Finset (SparseBasisIdx d N)} (hB : HasOrderOneBasis BSub) (i : Fin N) :
    Finsupp.single (Sum.inr i : Fin d ⊕ Fin N) 1 ∈ subBasisMomentMonomials BSub := by
  have hB' := hasOrderOneBasis_iff.mp hB
  convert add_sparseBasisMonomial_mem_subBasis (hB'.2.2 i) hB'.1 using 1; simp

/-- Degree-`2` monomial `θ_i ^ 2` lies in `subBasisMomentMonomials BSub` under `HasOrderOneBasis`.
-/
theorem two_inr_mem_subBasisMomentMonomials {d N : ℕ}
    {BSub : Finset (SparseBasisIdx d N)} (hB : HasOrderOneBasis BSub) (i : Fin N) :
    Finsupp.single (Sum.inr i : Fin d ⊕ Fin N) 2 ∈ subBasisMomentMonomials BSub := by
  have hB' := hasOrderOneBasis_iff.mp hB
  convert add_sparseBasisMonomial_mem_subBasis (hB'.2.2 i) (hB'.2.2 i) using 1
  simp only [sparseBasisMonomial_none_some, ← Finsupp.single_add]

private lemma subBasis_loc_valid {d N : ℕ} {BSub : Finset (SparseBasisIdx d N)}
    (hB : HasOrderOneBasis BSub) {g : MvPolynomial (Fin d) ℝ} (hg : g.totalDegree ≤ 2) :
    ∀ u ∈ subBasisLocIdxSet d N g, ∀ w ∈ subBasisLocIdxSet d N g,
      (MvPolynomial.rename Sum.inl g *
        MvPolynomial.monomial (orderOneMonomial u + orderOneMonomial w) 1).support ⊆
        subBasisMomentMonomials BSub := by
  have hB' := hasOrderOneBasis_iff.mp hB
  intro u hu w hw β hβ
  rw [subBasisLocIdxSet] at hu hw
  split_ifs at hu hw with hg0
  · have hdeg0 : g.totalDegree = 0 := hg0
    have hγ_sub : ∀ γ ∈ g.support, γ = 0 := fun γ hγ ↦ by
      have h0 : γ.degree = 0 := le_antisymm ((MvPolynomial.le_totalDegree hγ).trans hdeg0.le)
        (Nat.zero_le _)
      ext a
      by_contra ha
      have ha' : γ a ≠ 0 := by simpa using ha
      have hle : γ a ≤ ∑ b ∈ γ.support, γ b :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr ha')
      change γ a ≤ γ.degree at hle
      omega
    have hne := MvPolynomial.mem_support_iff.mp hβ; rw [MvPolynomial.coeff_mul_monomial'] at hne
    split_ifs at hne with hle
    · rw [mul_one] at hne
      have hδ := MvPolynomial.mem_support_iff.mpr hne
      rw [MvPolynomial.support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hδ
      obtain ⟨γ, hγ, hγeq⟩ := hδ
      rw [hγ_sub γ hγ, Finsupp.mapDomain_zero] at hγeq
      have hβeq : β = sparseBasisMonomial (orderOneToSparseIdx u) +
          sparseBasisMonomial (orderOneToSparseIdx w) := by
        rw [← tsub_add_cancel_of_le hle, ← hγeq, zero_add,
          orderOneMonomial_eq_sparseBasisMonomial, orderOneMonomial_eq_sparseBasisMonomial]
      have ho : ∀ z : OrderOneIdx d N, orderOneToSparseIdx z ∈ BSub := fun z ↦ by
        rcases z with _ | (a | i)
        · rw [orderOneToSparseIdx_none]; exact hB'.1
        · rw [orderOneToSparseIdx_some_inl]; exact hB'.2.1 a
        · rw [orderOneToSparseIdx_some_inr]; exact hB'.2.2 i
      exact hβeq ▸ add_sparseBasisMonomial_mem_subBasis (ho u) (ho w)
    · exact absurd rfl hne
  · rw [Finset.mem_singleton] at hu hw; subst hu hw
    simp only [orderOneMonomial_def, Option.elim_none, add_zero, MvPolynomial.monomial_zero',
      map_one, mul_one] at hβ
    exact support_rename_inl_subset_subBasis hB hg hβ

/-- Symmetric matrix representation of a polynomial `q` on sub-basis `BSub`. -/
noncomputable def subBasisPolyMatrix {d N : ℕ} (BSub : Finset (SparseBasisIdx d N))
    (q : MvPolynomial (Fin d ⊕ Fin N) ℝ) :
    Matrix.SymmFrobenius {u : SparseBasisIdx d N // u ∈ BSub} :=
  ∑ α : subBasisMomentMonomials BSub,
    q.coeff α.1 • subSymmEntry (subBasisMonomialRep α).1 (subBasisMonomialRep α).2

/-- Inner product expansion of `subBasisPolyMatrix BSub q` against any symmetric `Xv`. -/
theorem inner_subBasisPolyMatrix_apply {d N : ℕ} (BSub : Finset (SparseBasisIdx d N))
    (q : MvPolynomial (Fin d ⊕ Fin N) ℝ)
    (Xv : Matrix.SymmFrobenius {u : SparseBasisIdx d N // u ∈ BSub}) :
    inner ℝ (subBasisPolyMatrix BSub q) Xv = ∑ α : subBasisMomentMonomials BSub,
      q.coeff α.1 * Xv.toMatrix (subBasisMonomialRep α).1 (subBasisMonomialRep α).2 := by
  rw [subBasisPolyMatrix, sum_inner]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [real_inner_smul_left, inner_subSymmEntry_left]

/-- Rank-one moment matrix restricted to `BSub`. -/
noncomputable def subBasisMomentSymm {d N : ℕ} (BSub : Finset (SparseBasisIdx d N))
    (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    Matrix.SymmFrobenius {u : SparseBasisIdx d N // u ∈ BSub} :=
  Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 fun u : {u // u ∈ BSub} ↦ sparseBasisVec x θ u.1)

@[simp] theorem toMatrix_subBasisMomentSymm {d N : ℕ} (BSub : Finset (SparseBasisIdx d N))
    (x : Fin d → ℝ) (θ : Fin N → ℝ) (u w : {u : SparseBasisIdx d N // u ∈ BSub}) :
    (subBasisMomentSymm BSub x θ).toMatrix u w =
      sparseBasisVec x θ u.1 * sparseBasisVec x θ w.1 := by
  rw [subBasisMomentSymm, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]

/-- Pairing `subBasisPolyMatrix BSub q` with `subBasisMomentSymm BSub x θ` evaluates `q` whenever
`q.support ⊆ subBasisMomentMonomials BSub`. -/
theorem inner_subBasisPolyMatrix_momentSymm {d N : ℕ} {BSub : Finset (SparseBasisIdx d N)}
    {q : MvPolynomial (Fin d ⊕ Fin N) ℝ} (hq : q.support ⊆ subBasisMomentMonomials BSub)
    (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    inner ℝ (subBasisPolyMatrix BSub q) (subBasisMomentSymm BSub x θ) =
      MvPolynomial.eval (Sum.elim x θ) q := by
  rw [inner_subBasisPolyMatrix_apply]
  have hsum_coe : (∑ α : subBasisMomentMonomials BSub, q.coeff α.1 *
      (subBasisMomentSymm BSub x θ).toMatrix (subBasisMonomialRep α).1
        (subBasisMonomialRep α).2) =
      ∑ β ∈ subBasisMomentMonomials BSub,
        q.coeff β * MvPolynomial.eval (Sum.elim x θ) (MvPolynomial.monomial β 1) := by
    rw [← Finset.sum_coe_sort (subBasisMomentMonomials BSub)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [toMatrix_subBasisMomentSymm, ← sparseMomentMatrix_apply,
      ← eval_monomial_add_sparseBasisMonomial, sparseBasisMonomial_subBasisMonomialRep]
  rw [hsum_coe]
  conv_rhs => rw [q.as_sum]
  rw [map_sum]; symm
  refine (Finset.sum_subset hq fun β _ hβ ↦ ?_).trans (Finset.sum_congr rfl fun β _ ↦ ?_)
  · rw [MvPolynomial.notMem_support_iff.mp hβ]; simp
  · have hm : MvPolynomial.monomial β (q.coeff β) =
        MvPolynomial.C (q.coeff β) * MvPolynomial.monomial β 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, map_mul, MvPolynomial.eval_C]

end SubBasisSDP

namespace PolyTLSProblem

section SubBasisRelaxation

/-- Block index family for `T.subBasisSsrSDP BSub`: `none` indexes `{u ∈ BSub}` and `some j`
indexes `subBasisLocIdxSet d N (T.ineqConstraint j)`. -/
noncomputable abbrev SubBasisBlockIdx {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) : Option (Fin lg) → Type
  | none => {u : SparseBasisIdx d N // u ∈ BSub}
  | some j => {u : OrderOneIdx d N // u ∈ subBasisLocIdxSet d N (T.ineqConstraint j)}

noncomputable instance instFintypeSubBasisBlockIdx {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) :
    ∀ b : Option (Fin lg), Fintype (T.SubBasisBlockIdx BSub b)
  | none => Finset.Subtype.fintype BSub
  | some j => Finset.Subtype.fintype (subBasisLocIdxSet d N (T.ineqConstraint j))

noncomputable instance instDecidableEqSubBasisBlockIdx {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) (BSub : Finset (SparseBasisIdx d N)) :
    ∀ b : Option (Fin lg), DecidableEq (T.SubBasisBlockIdx BSub b)
  | none => Subtype.instDecidableEq
  | some _ => Subtype.instDecidableEq

private noncomputable def subBasisSingle {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) (b : Option (Fin lg))
    (A : Matrix.SymmFrobenius (T.SubBasisBlockIdx BSub b)) :
    PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SubBasisBlockIdx BSub b) :=
  WithLp.toLp 2 (Pi.single b A)

private lemma inner_subBasisSingle {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) (b₀ : Option (Fin lg))
    (A : Matrix.SymmFrobenius (T.SubBasisBlockIdx BSub b₀))
    (X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SubBasisBlockIdx BSub b)) :
    inner ℝ (T.subBasisSingle BSub b₀ A) X = inner ℝ A (X.ofLp b₀) := by
  dsimp [subBasisSingle]; rw [PiLp.inner_apply, Finset.sum_eq_single b₀]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · exact fun h ↦ absurd (Finset.mem_univ b₀) h

private def SubBasisRawConstraintIdx {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) : Type :=
  Unit ⊕
    (T.SubBasisBlockIdx BSub none × T.SubBasisBlockIdx BSub none) ⊕
    ((k : Fin lh ⊕ Fin N) ×
      {α : (Fin d ⊕ Fin N) →₀ ℕ //
        α ∈ subBasisEqMultipliers BSub (T.toSemialgebraicPOP.eqCon k)}) ⊕
    ((j : Fin lg) × T.SubBasisBlockIdx BSub (some j) × T.SubBasisBlockIdx BSub (some j))

private noncomputable instance instFintypeSubBasisRawConstraintIdx {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) (BSub : Finset (SparseBasisIdx d N)) :
    Fintype (SubBasisRawConstraintIdx T BSub) := by
  dsimp [SubBasisRawConstraintIdx]; exact instFintypeSum _ _

/-- Total scalar linear constraint count of `T.subBasisSsrSDP BSub hB`. -/
noncomputable def subBasisConstraintCount {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) : ℕ :=
  Fintype.card (SubBasisRawConstraintIdx T BSub)

private noncomputable def subBasisRawConstraint {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) (hB : HasOrderOneBasis BSub) :
    SubBasisRawConstraintIdx T BSub →
      PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SubBasisBlockIdx BSub b)
  | Sum.inl () =>
      let h1 := (hasOrderOneBasis_iff.mp hB).1
      T.subBasisSingle BSub none (subSymmEntry ⟨(none, none), h1⟩ ⟨(none, none), h1⟩)
  | Sum.inr (Sum.inl (u, w)) =>
      let α : subBasisMomentMonomials BSub :=
        ⟨_, add_sparseBasisMonomial_mem_subBasis u.2 w.2⟩
      T.subBasisSingle BSub none (subSymmEntry u w -
        subSymmEntry (subBasisMonomialRep α).1 (subBasisMonomialRep α).2)
  | Sum.inr (Sum.inr (Sum.inl ⟨k, α⟩)) => T.subBasisSingle BSub none
      (subBasisPolyMatrix BSub (T.toSemialgebraicPOP.eqCon k * MvPolynomial.monomial α.1 1))
  | Sum.inr (Sum.inr (Sum.inr ⟨j, a, b⟩)) =>
      let rhsPoly := MvPolynomial.rename Sum.inl (T.ineqConstraint j) *
        MvPolynomial.monomial (orderOneMonomial a.1 + orderOneMonomial b.1) 1
      T.subBasisSingle BSub none (subBasisPolyMatrix BSub rhsPoly) -
        T.subBasisSingle BSub (some j) (subSymmEntry a b)

private def subBasisRawRhs {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) : SubBasisRawConstraintIdx T BSub → ℝ
  | Sum.inl () => 1 | Sum.inr _ => 0

private noncomputable def subBasisConstraintEquiv {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) :
    SubBasisRawConstraintIdx T BSub ≃ Fin (T.subBasisConstraintCount BSub) :=
  Fintype.equivFin (SubBasisRawConstraintIdx T BSub)

/-- Sub-basis sparse semidefinite relaxation of `T` restricted to basis subset `BSub`
satisfying `HasOrderOneBasis BSub`. -/
noncomputable def subBasisSsrSDP {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) (hB : HasOrderOneBasis BSub) :
    MultiBlockSDP (Option (Fin lg)) (T.SubBasisBlockIdx BSub) (T.subBasisConstraintCount BSub) where
  cost := T.subBasisSingle BSub none (subBasisPolyMatrix BSub T.toSemialgebraicPOP.obj)
  constraint idx := subBasisRawConstraint T BSub hB ((subBasisConstraintEquiv T BSub).symm idx)
  rhs := WithLp.toLp 2 fun idx ↦ subBasisRawRhs T BSub ((subBasisConstraintEquiv T BSub).symm idx)

/-- Primal objective evaluation of `T.subBasisSsrSDP BSub hB`. -/
theorem subBasisSsrSDP_primalObj_apply {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) (hB : HasOrderOneBasis BSub)
    (X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SubBasisBlockIdx BSub b)) :
    (T.subBasisSsrSDP BSub hB).primalObj X =
      inner ℝ (subBasisPolyMatrix BSub T.toSemialgebraicPOP.obj) (X.ofLp none) := by
  rw [MultiBlockSDP.primalObj_apply]; exact T.inner_subBasisSingle BSub none _ X

/-- Explicit characterization of membership in `(T.subBasisSsrSDP BSub hB).spectrahedron`. -/
theorem mem_spectrahedron_subBasisSsrSDP_iff {d N lh lg : ℕ} {T : PolyTLSProblem d N lh lg}
    {BSub : Finset (SparseBasisIdx d N)} {hB : HasOrderOneBasis BSub}
    {X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SubBasisBlockIdx BSub b)} :
    X ∈ (T.subBasisSsrSDP BSub hB).spectrahedron ↔
      (∀ b, (X.ofLp b).toMatrix.PosSemidef) ∧
      IsSubBasisMomentConsistent (hasOrderOneBasis_iff.mp hB).1 (X.ofLp none).toMatrix ∧
      (∀ (k : Fin lh ⊕ Fin N) (α : subBasisEqMultipliers BSub (T.toSemialgebraicPOP.eqCon k)),
        inner ℝ (subBasisPolyMatrix BSub
          (T.toSemialgebraicPOP.eqCon k * MvPolynomial.monomial α.1 1)) (X.ofLp none) = 0) ∧
      (∀ (j : Fin lg) (a b : T.SubBasisBlockIdx BSub (some j)),
        (X.ofLp (some j)).toMatrix a b = inner ℝ (subBasisPolyMatrix BSub
          (MvPolynomial.rename Sum.inl (T.ineqConstraint j) *
            MvPolynomial.monomial (orderOneMonomial a.1 + orderOneMonomial b.1) 1))
            (X.ofLp none)) := by
  rw [MultiBlockSDP.mem_spectrahedron_iff, ProperCone.mem_multiBlockPsdCone_iff]
  refine and_congr_right fun _ ↦ ?_
  have hmap : (T.subBasisSsrSDP BSub hB).primalMap X = (T.subBasisSsrSDP BSub hB).rhs ↔
      ∀ r : SubBasisRawConstraintIdx T BSub,
        inner ℝ (subBasisRawConstraint T BSub hB r) X = subBasisRawRhs T BSub r :=
    ⟨fun h r ↦ by
      have hi := congrFun (congrArg WithLp.ofLp h) (subBasisConstraintEquiv T BSub r)
      simpa [MultiBlockSDP.ofLp_primalMap_apply, subBasisSsrSDP] using hi,
      fun h ↦ PiLp.ext fun idx ↦ by
        simpa [MultiBlockSDP.ofLp_primalMap_apply, subBasisSsrSDP] using
          h ((subBasisConstraintEquiv T BSub).symm idx)⟩
  rw [hmap]
  refine ⟨fun h ↦ ⟨⟨?_, fun u₁ w₁ u₂ w₂ hsum ↦ ?_⟩, fun k α ↦ ?_, fun j a b ↦ ?_⟩,
    fun ⟨⟨h00, hcons⟩, heq, hloc⟩ r ↦ ?_⟩
  · have h1 := h (Sum.inl ())
    rwa [subBasisRawConstraint, subBasisRawRhs, inner_subBasisSingle,
      inner_subSymmEntry_left] at h1
  · have hm₁ := h (Sum.inr (Sum.inl (u₁, w₁))); have hm₂ := h (Sum.inr (Sum.inl (u₂, w₂)))
    rw [subBasisRawConstraint, subBasisRawRhs, inner_subBasisSingle, inner_sub_left,
      inner_subSymmEntry_left, inner_subSymmEntry_left, sub_eq_zero] at hm₁ hm₂
    have hα : (⟨_, add_sparseBasisMonomial_mem_subBasis u₁.2 w₁.2⟩ :
        subBasisMomentMonomials BSub) =
        ⟨_, add_sparseBasisMonomial_mem_subBasis u₂.2 w₂.2⟩ := Subtype.ext hsum
    exact hm₁.trans ((congrArg (fun α ↦
      (X.ofLp none).toMatrix (subBasisMonomialRep α).1 (subBasisMonomialRep α).2) hα).trans
      hm₂.symm)
  · have hk := h (Sum.inr (Sum.inr (Sum.inl ⟨k, α⟩)))
    rwa [subBasisRawConstraint, subBasisRawRhs, inner_subBasisSingle] at hk
  · have hl := h (Sum.inr (Sum.inr (Sum.inr ⟨j, a, b⟩)))
    rw [subBasisRawConstraint, subBasisRawRhs, inner_sub_left, inner_subBasisSingle,
      inner_subBasisSingle, inner_subSymmEntry_left, sub_eq_zero] at hl; exact hl.symm
  · rcases r with ⟨⟩ | ⟨u, w⟩ | ⟨k, α⟩ | ⟨j, a, b⟩
    · rw [subBasisRawConstraint, subBasisRawRhs, inner_subBasisSingle,
        inner_subSymmEntry_left]; exact h00
    · rw [subBasisRawConstraint, subBasisRawRhs, inner_subBasisSingle, inner_sub_left,
        inner_subSymmEntry_left, inner_subSymmEntry_left, sub_eq_zero]
      exact hcons u w _ _
        (sparseBasisMonomial_subBasisMonomialRep
          ⟨_, add_sparseBasisMonomial_mem_subBasis u.2 w.2⟩).symm
    · rw [subBasisRawConstraint, subBasisRawRhs, inner_subBasisSingle]; exact heq k α
    · rw [subBasisRawConstraint, subBasisRawRhs, inner_sub_left, inner_subBasisSingle,
        inner_subBasisSingle, inner_subSymmEntry_left, sub_eq_zero]; exact (hloc j a b).symm

/-- Primal rank-one lifting of `(x, θ)` into `T.subBasisSsrSDP BSub hB`. -/
noncomputable def subBasisSsrLift {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SubBasisBlockIdx BSub b) :=
  WithLp.toLp 2 fun
    | none => subBasisMomentSymm BSub x θ
    | some j => MvPolynomial.eval x (T.ineqConstraint j) • Matrix.SymmFrobenius.outerSelf
        (WithLp.toLp 2 fun a : T.SubBasisBlockIdx BSub (some j) ↦ orderOneBasisVec x θ a.1)

@[simp] theorem ofLp_subBasisSsrLift_none {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    (T.subBasisSsrLift BSub x θ).ofLp none = subBasisMomentSymm BSub x θ := by rfl

@[simp] theorem ofLp_subBasisSsrLift_some {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (BSub : Finset (SparseBasisIdx d N)) (x : Fin d → ℝ) (θ : Fin N → ℝ) (j : Fin lg) :
    (T.subBasisSsrLift BSub x θ).ofLp (some j) = MvPolynomial.eval x (T.ineqConstraint j) •
      Matrix.SymmFrobenius.outerSelf
        (WithLp.toLp 2 fun a : T.SubBasisBlockIdx BSub (some j) ↦
          orderOneBasisVec x θ a.1) := by rfl

/-- Under `HasOrderOneBasis BSub` and `T.IsQuadraticConstrained`, every `(x, θ) ∈
T.binaryFeasibleSet` lifts into `(T.subBasisSsrSDP BSub hB).spectrahedron`. -/
theorem subBasisSsrLift_mem_spectrahedron {d N lh lg : ℕ} {T : PolyTLSProblem d N lh lg}
    {BSub : Finset (SparseBasisIdx d N)} (hB : HasOrderOneBasis BSub)
    (hQ : T.IsQuadraticConstrained) {x : Fin d → ℝ} {θ : Fin N → ℝ}
    (hfeas : (x, θ) ∈ T.binaryFeasibleSet) :
    T.subBasisSsrLift BSub x θ ∈ (T.subBasisSsrSDP BSub hB).spectrahedron := by
  have hQ' := T.isQuadraticConstrained_iff.mp hQ
  have hpop := SemialgebraicPOP.mem_popFeasibleSet_iff.mp
    (T.mem_popFeasibleSet_toSemialgebraicPOP_iff.mpr hfeas)
  have hdom := T.mem_domain_iff.mp (T.mem_binaryFeasibleSet_iff.mp hfeas).1
  rw [mem_spectrahedron_subBasisSsrSDP_iff]
  refine ⟨?_, ⟨?_, fun u₁ w₁ u₂ w₂ hsum ↦ ?_⟩, fun k α ↦ ?_, fun j a b ↦ ?_⟩
  · rintro (_ | j)
    · rw [ofLp_subBasisSsrLift_none]; exact Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _
    · rw [ofLp_subBasisSsrLift_some, map_smul]
      exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _).smul (hdom.2 j)
  · simp
  · rw [ofLp_subBasisSsrLift_none, toMatrix_subBasisMomentSymm, toMatrix_subBasisMomentSymm,
      ← sparseMomentMatrix_apply, ← sparseMomentMatrix_apply,
      ← eval_monomial_add_sparseBasisMonomial, ← eval_monomial_add_sparseBasisMonomial, hsum]
  · rw [ofLp_subBasisSsrLift_none,
      inner_subBasisPolyMatrix_momentSymm (mem_subBasisEqMultipliers_iff.mp α.2).2,
      map_mul, hpop.1 k, zero_mul]
  · have hvalid := subBasis_loc_valid hB (hQ'.2.2.2 j) a.1 a.2 b.1 b.2
    rw [ofLp_subBasisSsrLift_none, ofLp_subBasisSsrLift_some,
      inner_subBasisPolyMatrix_momentSymm hvalid, map_smul,
      Matrix.SymmFrobenius.toMatrix_outerSelf, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, WithLp.ofLp_toLp, map_mul, MvPolynomial.eval_rename,
      ← mul_one (1 : ℝ), ← MvPolynomial.monomial_mul_monomial, map_mul]
    have hexpr : Sum.elim x θ ∘ Sum.inl = x := funext fun _ ↦ rfl
    rw [hexpr, orderOneMonomial_eq_sparseBasisMonomial, orderOneMonomial_eq_sparseBasisMonomial,
      eval_monomial_sparseBasisMonomial, eval_monomial_sparseBasisMonomial,
      orderOneBasisVec_eq_sparseBasisVec, orderOneBasisVec_eq_sparseBasisVec]

/-- Whenever `T.toSemialgebraicPOP.obj.support ⊆ subBasisMomentMonomials BSub`,
`(T.subBasisSsrSDP BSub hB).primalObj (T.subBasisSsrLift BSub x θ) = T.binaryObjective x θ`. -/
theorem primalObj_subBasisSsrLift {d N lh lg : ℕ} {T : PolyTLSProblem d N lh lg}
    {BSub : Finset (SparseBasisIdx d N)} (hB : HasOrderOneBasis BSub)
    (hobj : T.toSemialgebraicPOP.obj.support ⊆ subBasisMomentMonomials BSub)
    (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    (T.subBasisSsrSDP BSub hB).primalObj (T.subBasisSsrLift BSub x θ) = T.binaryObjective x θ := by
  rw [subBasisSsrSDP_primalObj_apply, ofLp_subBasisSsrLift_none,
    inner_subBasisPolyMatrix_momentSymm hobj, T.eval_toSemialgebraicPOP_obj]

/-- Sub-basis lower bound:
`(T.subBasisSsrSDP BSub hB).primalOptVal ≤ T.toSemialgebraicPOP.popInf`
whenever `T.IsQuadraticConstrained` and `T.toSemialgebraicPOP.obj.support ⊆
subBasisMomentMonomials BSub`. -/
theorem subBasisSsrSDP_primalOptVal_le_optVal {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    {BSub : Finset (SparseBasisIdx d N)} (hB : HasOrderOneBasis BSub)
    (hQ : T.IsQuadraticConstrained)
    (hobj : T.toSemialgebraicPOP.obj.support ⊆ subBasisMomentMonomials BSub) :
    (T.subBasisSsrSDP BSub hB).primalOptVal ≤ T.toSemialgebraicPOP.popInf := by
  rw [T.popInf_toSemialgebraicPOP_eq.1]
  refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun ⟨x, θ⟩ hp ↦ ?_
  rw [← T.primalObj_subBasisSsrLift hB hobj x θ]
  exact MultiBlockSDP.primalOptVal_le_of_mem_spectrahedron
    (T.subBasisSsrLift_mem_spectrahedron hB hQ hp)

/-- Hierarchy monotonicity between nested sub-bases `B₁ ⊆ B₂`:
`(T.subBasisSsrSDP B₁ hB₁).primalOptVal ≤ (T.subBasisSsrSDP B₂ hB₂).primalOptVal`. -/
theorem subBasisSsrSDP_primalOptVal_mono {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    {B₁ B₂ : Finset (SparseBasisIdx d N)} (hB₁ : HasOrderOneBasis B₁) (hB₂ : HasOrderOneBasis B₂)
    (hSub : B₁ ⊆ B₂) (hQ : T.IsQuadraticConstrained)
    (hobj : T.toSemialgebraicPOP.obj.support ⊆ subBasisMomentMonomials B₁) :
    (T.subBasisSsrSDP B₁ hB₁).primalOptVal ≤ (T.subBasisSsrSDP B₂ hB₂).primalOptVal := by
  have hQ' := T.isQuadraticConstrained_iff.mp hQ
  rw [MultiBlockSDP.primalOptVal_def (P := T.subBasisSsrSDP B₂ hB₂), ProperCone.primalOptVal_def]
  refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun X hX ↦ ?_
  have hX' : X ∈ (T.subBasisSsrSDP B₂ hB₂).spectrahedron := by rwa [MultiBlockSDP.spectrahedron_def]
  obtain ⟨hpsd, ⟨h00, hcons⟩, heq, hloc⟩ := mem_spectrahedron_subBasisSsrSDP_iff.mp hX'
  let emb0 : T.SubBasisBlockIdx B₁ none → T.SubBasisBlockIdx B₂ none :=
    fun u ↦ ⟨u.1, hSub u.2⟩
  let embj (j : Fin lg) : T.SubBasisBlockIdx B₁ (some j) → T.SubBasisBlockIdx B₂ (some j) :=
    fun a ↦ ⟨a.1, a.2⟩
  let Yv : Matrix.SymmFrobenius (T.SubBasisBlockIdx B₁ none) :=
    Matrix.SymmFrobenius.ofIsSymm
      ((X.ofLp none).toMatrix.submatrix emb0 emb0) ((X.ofLp none).isSymm_toMatrix.submatrix emb0)
  let Y : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SubBasisBlockIdx B₁ b) := WithLp.toLp 2 fun
    | none => Yv
    | some j => Matrix.SymmFrobenius.ofIsSymm
        ((X.ofLp (some j)).toMatrix.submatrix (embj j) (embj j))
        ((X.ofLp (some j)).isSymm_toMatrix.submatrix (embj j))
  have hpair : ∀ q : MvPolynomial (Fin d ⊕ Fin N) ℝ,
      q.support ⊆ subBasisMomentMonomials B₁ →
      inner ℝ (subBasisPolyMatrix B₁ q) Yv =
        inner ℝ (subBasisPolyMatrix B₂ q) (X.ofLp none) := fun q hq ↦ by
    rw [inner_subBasisPolyMatrix_apply, inner_subBasisPolyMatrix_apply]
    let ι : subBasisMomentMonomials B₁ ↪ subBasisMomentMonomials B₂ :=
      ⟨fun α ↦ ⟨α.1, subBasisMomentMonomials_mono hSub α.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hsum_map : (∑ α : subBasisMomentMonomials B₁, q.coeff α.1 *
        Yv.toMatrix (subBasisMonomialRep α).1 (subBasisMonomialRep α).2) =
        ∑ β ∈ (Finset.univ : Finset (subBasisMomentMonomials B₁)).map ι,
          q.coeff β.1 * (X.ofLp none).toMatrix
            (subBasisMonomialRep β).1 (subBasisMonomialRep β).2 := by
      have hcoeff : ∀ α : subBasisMomentMonomials B₁, q.coeff α.1 = q.coeff (ι α).1 :=
        fun _ ↦ rfl
      have hmat : ∀ α : subBasisMomentMonomials B₁,
          Yv.toMatrix (subBasisMonomialRep α).1 (subBasisMonomialRep α).2 =
            (X.ofLp none).toMatrix
              (subBasisMonomialRep (ι α)).1 (subBasisMonomialRep (ι α)).2 := fun α ↦ by
        change (X.ofLp none).toMatrix (emb0 (subBasisMonomialRep α).1)
          (emb0 (subBasisMonomialRep α).2) = _
        exact hcons _ _ _ _ (by
          rw [sparseBasisMonomial_subBasisMonomialRep, sparseBasisMonomial_subBasisMonomialRep]
          rfl)
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [hcoeff α, hmat α]
    rw [hsum_map]
    refine Finset.sum_subset (Finset.subset_univ _) fun β _ hβ ↦ ?_
    have hnot : β.1 ∉ q.support := fun hm ↦ hβ <| Finset.mem_map.mpr
      ⟨⟨β.1, hq hm⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  have hY_mem : Y ∈ (T.subBasisSsrSDP B₁ hB₁).spectrahedron := by
    rw [mem_spectrahedron_subBasisSsrSDP_iff]
    refine ⟨?_, ⟨?_, fun u₁ w₁ u₂ w₂ hsum ↦ ?_⟩, fun k α ↦ ?_, fun j a b ↦ ?_⟩
    · rintro (_ | j)
      · exact (hpsd none).submatrix emb0
      · exact (hpsd (some j)).submatrix (embj j)
    · exact h00
    · exact hcons (emb0 u₁) (emb0 w₁) (emb0 u₂) (emb0 w₂) hsum
    · change inner ℝ _ Yv = 0
      rw [hpair _ (mem_subBasisEqMultipliers_iff.mp α.2).2]
      exact heq k ⟨α.1, subBasisEqMultipliers_mono hSub _ α.2⟩
    · change (X.ofLp (some j)).toMatrix (embj j a) (embj j b) = inner ℝ _ Yv
      rw [hloc j (embj j a) (embj j b),
        hpair _ (subBasis_loc_valid hB₁ (hQ'.2.2.2 j) a.1 a.2 b.1 b.2)]
  have hobj_eq : (T.subBasisSsrSDP B₁ hB₁).primalObj Y =
      (T.subBasisSsrSDP B₂ hB₂).primalObj X := by
    rw [subBasisSsrSDP_primalObj_apply, subBasisSsrSDP_primalObj_apply]
    exact hpair _ hobj
  rw [← MultiBlockSDP.primalObj_apply, ← hobj_eq]
  exact MultiBlockSDP.primalOptVal_le_of_mem_spectrahedron hY_mem

/-- Hierarchy comparison: `(T.subBasisSsrSDP BSub hB).primalOptVal ≤ T.ssrSDP.primalOptVal`
whenever `T.IsQuadraticConstrained` and `T.toSemialgebraicPOP.obj.support ⊆
subBasisMomentMonomials BSub`. -/
theorem subBasisSsrSDP_primalOptVal_le_ssrSDP_primalOptVal {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) {BSub : Finset (SparseBasisIdx d N)} (hB : HasOrderOneBasis BSub)
    (hQ : T.IsQuadraticConstrained)
    (hobj : T.toSemialgebraicPOP.obj.support ⊆ subBasisMomentMonomials BSub) :
    (T.subBasisSsrSDP BSub hB).primalOptVal ≤ T.ssrSDP.primalOptVal := by
  have hQ' := T.isQuadraticConstrained_iff.mp hQ
  rw [MultiBlockSDP.primalOptVal_def (P := T.ssrSDP), ProperCone.primalOptVal_def]
  refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun X hX ↦ ?_
  have hX' : X ∈ T.ssrSDP.spectrahedron := by rwa [MultiBlockSDP.spectrahedron_def]
  obtain ⟨hpsd, hcons_mem, heq, hloc⟩ := mem_spectrahedron_ssrSDP_iff.mp hX'
  obtain ⟨h00, hcons⟩ := isSparseMomentConsistent_iff.mp hcons_mem
  let emb0 : T.SubBasisBlockIdx BSub none → T.SsrBlockIdx none := Subtype.val
  let embj (j : Fin lg) : T.SubBasisBlockIdx BSub (some j) → T.SsrBlockIdx (some j) := fun a ↦
    ⟨a.1, subBasisLocIdxSet_subset_ssrLocIdxSet (T.ineqConstraint j) a.2⟩
  let Yv : Matrix.SymmFrobenius (T.SubBasisBlockIdx BSub none) :=
    Matrix.SymmFrobenius.ofIsSymm
      ((X.ofLp none).toMatrix.submatrix emb0 emb0) ((X.ofLp none).isSymm_toMatrix.submatrix emb0)
  let Y : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SubBasisBlockIdx BSub b) := WithLp.toLp 2 fun
    | none => Yv
    | some j => Matrix.SymmFrobenius.ofIsSymm
        ((X.ofLp (some j)).toMatrix.submatrix (embj j) (embj j))
        ((X.ofLp (some j)).isSymm_toMatrix.submatrix (embj j))
  have hpair : ∀ q : MvPolynomial (Fin d ⊕ Fin N) ℝ,
      q.support ⊆ subBasisMomentMonomials BSub →
      inner ℝ (subBasisPolyMatrix BSub q) Yv =
        inner ℝ (sparsePolyMatrix d N q) (X.ofLp none) := fun q hq ↦ by
    rw [inner_subBasisPolyMatrix_apply, inner_sparsePolyMatrix_apply]
    let ι : subBasisMomentMonomials BSub ↪ sparseMomentMonomials d N :=
      ⟨fun α ↦ ⟨α.1, subBasisMomentMonomials_subset_sparseMomentMonomials BSub α.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hsum_map : (∑ α : subBasisMomentMonomials BSub, q.coeff α.1 *
        Yv.toMatrix (subBasisMonomialRep α).1 (subBasisMonomialRep α).2) =
        ∑ β ∈ (Finset.univ : Finset (subBasisMomentMonomials BSub)).map ι,
          q.coeff β.1 * (X.ofLp none).toMatrix
            (sparseMonomialRep β).1 (sparseMonomialRep β).2 := by
      have hcoeff : ∀ α : subBasisMomentMonomials BSub, q.coeff α.1 = q.coeff (ι α).1 :=
        fun _ ↦ rfl
      have hmat : ∀ α : subBasisMomentMonomials BSub,
          Yv.toMatrix (subBasisMonomialRep α).1 (subBasisMonomialRep α).2 =
            (X.ofLp none).toMatrix
              (sparseMonomialRep (ι α)).1 (sparseMonomialRep (ι α)).2 := fun α ↦ by
        change (X.ofLp none).toMatrix (subBasisMonomialRep α).1.1
          (subBasisMonomialRep α).2.1 = _
        exact hcons _ _ _ _ (by
          rw [sparseBasisMonomial_subBasisMonomialRep, sparseBasisMonomial_sparseMonomialRep]
          rfl)
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [hcoeff α, hmat α]
    rw [hsum_map]
    refine Finset.sum_subset (Finset.subset_univ _) fun β _ hβ ↦ ?_
    have hnot : β.1 ∉ q.support := fun hm ↦ hβ <| Finset.mem_map.mpr
      ⟨⟨β.1, hq hm⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  have hY_mem : Y ∈ (T.subBasisSsrSDP BSub hB).spectrahedron := by
    rw [mem_spectrahedron_subBasisSsrSDP_iff]
    refine ⟨?_, ⟨?_, fun u₁ w₁ u₂ w₂ hsum ↦ ?_⟩, fun k α ↦ ?_, fun j a b ↦ ?_⟩
    · rintro (_ | j)
      · exact (hpsd none).submatrix emb0
      · exact (hpsd (some j)).submatrix (embj j)
    · exact h00
    · exact hcons u₁.1 w₁.1 u₂.1 w₂.1 hsum
    · change inner ℝ _ Yv = 0
      rw [hpair _ (mem_subBasisEqMultipliers_iff.mp α.2).2]
      exact heq k ⟨α.1, subBasisEqMultipliers_subset_ssrEqMultipliers BSub _ α.2⟩
    · change (X.ofLp (some j)).toMatrix (embj j a) (embj j b) = inner ℝ _ Yv
      rw [hloc j (embj j a) (embj j b),
        hpair _ (subBasis_loc_valid hB (hQ'.2.2.2 j) a.1 a.2 b.1 b.2)]
  have hobj_eq : (T.subBasisSsrSDP BSub hB).primalObj Y = T.ssrSDP.primalObj X := by
    rw [subBasisSsrSDP_primalObj_apply, ssrSDP_primalObj_apply]
    exact hpair _ hobj
  rw [← MultiBlockSDP.primalObj_apply, ← hobj_eq]
  exact MultiBlockSDP.primalOptVal_le_of_mem_spectrahedron hY_mem

/-- Reverse comparison when `lg = 0` and `BSub = Finset.univ`: `T.ssrSDP.primalOptVal ≤
(T.subBasisSsrSDP BSub hB).primalOptVal`. -/
theorem ssrSDP_primalOptVal_le_subBasisSsrSDP_of_eq_univ {d N lh : ℕ}
    (T : PolyTLSProblem d N lh 0) {BSub : Finset (SparseBasisIdx d N)} (hB : HasOrderOneBasis BSub)
    (hUniv : BSub = Finset.univ) :
    T.ssrSDP.primalOptVal ≤ (T.subBasisSsrSDP BSub hB).primalOptVal := by
  rw [MultiBlockSDP.primalOptVal_def (P := T.subBasisSsrSDP BSub hB),
    ProperCone.primalOptVal_def]
  refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun X hX ↦ ?_
  have hX' : X ∈ (T.subBasisSsrSDP BSub hB).spectrahedron := by
    rwa [MultiBlockSDP.spectrahedron_def]
  obtain ⟨hpsd, ⟨h00, hcons⟩, heq, -⟩ := mem_spectrahedron_subBasisSsrSDP_iff.mp hX'
  let emb : SparseBasisIdx d N → T.SubBasisBlockIdx BSub none :=
    fun u ↦ ⟨u, hUniv ▸ Finset.mem_univ u⟩
  let Yv : Matrix.SymmFrobenius (T.SsrBlockIdx none) :=
    Matrix.SymmFrobenius.ofIsSymm
      ((X.ofLp none).toMatrix.submatrix emb emb) ((X.ofLp none).isSymm_toMatrix.submatrix emb)
  let Y : PiLp 2 fun b : Option (Fin 0) ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b) :=
    WithLp.toLp 2 fun
      | none => Yv
      | some j => Fin.elim0 j
  have hmono_eq : subBasisMomentMonomials BSub = sparseMomentMonomials d N := by
    rw [hUniv, subBasisMomentMonomials_univ]
  have hpair : ∀ q : MvPolynomial (Fin d ⊕ Fin N) ℝ,
      inner ℝ (sparsePolyMatrix d N q) Yv =
        inner ℝ (subBasisPolyMatrix BSub q) (X.ofLp none) := fun q ↦ by
    rw [inner_sparsePolyMatrix_apply, inner_subBasisPolyMatrix_apply]
    let e : sparseMomentMonomials d N ≃ subBasisMomentMonomials BSub :=
      { toFun α := ⟨α.1, hmono_eq.symm ▸ α.2⟩
        invFun α := ⟨α.1, hmono_eq ▸ α.2⟩
        left_inv _ := Subtype.ext rfl
        right_inv _ := Subtype.ext rfl }
    refine Fintype.sum_equiv e _ _ fun α ↦ ?_
    dsimp only [e]
    refine congrArg (q.coeff α.1 * ·) ?_
    change (X.ofLp none).toMatrix (emb (sparseMonomialRep α).1)
      (emb (sparseMonomialRep α).2) = _
    apply hcons
    rw [sparseBasisMonomial_sparseMonomialRep, sparseBasisMonomial_subBasisMonomialRep]
    simp only [Equiv.coe_fn_mk]
  have hY_mem : Y ∈ T.ssrSDP.spectrahedron := by
    rw [mem_spectrahedron_ssrSDP_iff]
    refine ⟨?_, isSparseMomentConsistent_iff.mpr ⟨h00, ?_⟩, fun k α ↦ ?_, fun j ↦ Fin.elim0 j⟩
    · rintro (_ | j)
      · exact (hpsd none).submatrix emb
      · exact Fin.elim0 j
    · intro u₁ w₁ u₂ w₂ hsum
      exact hcons (emb u₁) (emb w₁) (emb u₂) (emb w₂) hsum
    · change inner ℝ _ Yv = 0
      rw [hpair]
      have hα' := mem_ssrEqMultipliers_iff.mp α.2
      exact heq k ⟨α.1, mem_subBasisEqMultipliers_iff.mpr
        ⟨hmono_eq ▸ hα'.1, hα'.2.trans (by rw [hmono_eq])⟩⟩
  have hobj_eq : T.ssrSDP.primalObj Y = (T.subBasisSsrSDP BSub hB).primalObj X := by
    rw [ssrSDP_primalObj_apply, subBasisSsrSDP_primalObj_apply]
    exact hpair _
  rw [← MultiBlockSDP.primalObj_apply, ← hobj_eq]
  exact MultiBlockSDP.primalOptVal_le_of_mem_spectrahedron hY_mem

private lemma exists_vecMulVec_of_posSemidef_rank_le_one' {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hr : M.rank ≤ 1) :
    ∃ u : ι → ℝ, M = Matrix.vecMulVec u u := by
  obtain ⟨A, hA⟩ := hM.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin 1) (by simpa using hr)
  exact ⟨fun j ↦ A 0 j, hA.trans (Matrix.ext fun i j ↦ by
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply])⟩

/-- Rank-one optimality certificate for `T.subBasisSsrSDP BSub hB`. -/
theorem subBasisSsrSDP_optimality_certificate {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    {BSub : Finset (SparseBasisIdx d N)} (hB : HasOrderOneBasis BSub)
    (hQ : T.IsQuadraticConstrained)
    (hobj : T.toSemialgebraicPOP.obj.support ⊆ subBasisMomentMonomials BSub)
    (heq_supp : ∀ k : Fin lh ⊕ Fin N,
      (T.toSemialgebraicPOP.eqCon k).support ⊆ subBasisMomentMonomials BSub)
    (hineq_supp : ∀ j : Fin lg,
      (T.toSemialgebraicPOP.ineqCon j).support ⊆ subBasisMomentMonomials BSub)
    {XStar : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SubBasisBlockIdx BSub b)}
    (hOpt : (T.subBasisSsrSDP BSub hB).IsPrimalOptimal XStar)
    (hr : (XStar.ofLp none).toMatrix.rank = 1) :
    (T.subBasisSsrSDP BSub hB).primalOptVal = T.toSemialgebraicPOP.popInf ∧
      ∃ p : (Fin d → ℝ) × (Fin N → ℝ),
        T.toSemialgebraicPOP.IsGlobalMinimizer (Sum.elim p.1 p.2) ∧
          XStar = T.subBasisSsrLift BSub p.1 p.2 := by
  have hB' := hasOrderOneBasis_iff.mp hB
  rw [MultiBlockSDP.isPrimalOptimal_iff_primalOptVal_eq] at hOpt
  obtain ⟨hpsd, ⟨h00, hcons⟩, heq, hloc⟩ := mem_spectrahedron_subBasisSsrSDP_iff.mp hOpt.1
  obtain ⟨u, hu⟩ := exists_vecMulVec_of_posSemidef_rank_le_one' (hpsd none) hr.le
  let i₀ : T.SubBasisBlockIdx BSub none := ⟨(none, none), hB'.1⟩
  have hu0_sq : u i₀ * u i₀ = 1 :=
    (Matrix.vecMulVec_apply u u i₀ i₀ ▸ congrFun (congrFun hu i₀) i₀).symm.trans h00
  let w : T.SubBasisBlockIdx BSub none → ℝ := fun idx ↦ u i₀ * u idx
  have hw0 : w i₀ = 1 := hu0_sq
  have hMw : (XStar.ofLp none).toMatrix = Matrix.vecMulVec w w := by
    rw [hu]; ext idx₁ idx₂; simp only [Matrix.vecMulVec_apply, w]
    calc u idx₁ * u idx₂ = (u i₀ * u i₀) * (u idx₁ * u idx₂) := by rw [hu0_sq, one_mul]
      _ = u i₀ * u idx₁ * (u i₀ * u idx₂) := by ring
  let xStar : Fin d → ℝ := fun a ↦ w ⟨(some a, none), hB'.2.1 a⟩
  let θStar : Fin N → ℝ := fun i ↦ w ⟨(none, some i), hB'.2.2 i⟩
  have hw_eq : ∀ idx : T.SubBasisBlockIdx BSub none, w idx = sparseBasisVec xStar θStar idx.1 := by
    intro ⟨idx, hidx⟩
    rcases idx with ⟨_ | a, _ | i⟩
    · simpa [i₀] using hw0
    · simp [θStar]
    · simp [xStar]
    · have hc := hcons ⟨(some a, some i), hidx⟩ i₀
        ⟨(some a, none), hB'.2.1 a⟩ ⟨(none, some i), hB'.2.2 i⟩ (by simp [i₀])
      rw [hMw] at hc; simp only [Matrix.vecMulVec_apply, hw0, mul_one] at hc
      simpa [xStar, θStar] using hc
  have hX_none : XStar.ofLp none = subBasisMomentSymm BSub xStar θStar :=
    Matrix.SymmFrobenius.toMatrix_injective <| Matrix.ext fun idx₁ idx₂ ↦ by
      rw [hMw, Matrix.vecMulVec_apply, hw_eq idx₁, hw_eq idx₂, toMatrix_subBasisMomentSymm]
  have hfeas : (xStar, θStar) ∈ T.binaryFeasibleSet := by
    rw [← T.mem_popFeasibleSet_toSemialgebraicPOP_iff, SemialgebraicPOP.mem_popFeasibleSet_iff]
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · have h0m : (0 : (Fin d ⊕ Fin N) →₀ ℕ) ∈ subBasisEqMultipliers BSub
          (T.toSemialgebraicPOP.eqCon k) :=
        mem_subBasisEqMultipliers_iff.mpr
          ⟨zero_mem_subBasisMomentMonomials hB'.1, by simpa using heq_supp k⟩
      have hk := heq k ⟨0, h0m⟩
      rwa [hX_none, MvPolynomial.monomial_zero', map_one, mul_one,
        inner_subBasisPolyMatrix_momentSymm (heq_supp k)] at hk
    · let u₀ : T.SubBasisBlockIdx BSub (some j) :=
        ⟨none, none_mem_subBasisLocIdxSet d N (T.ineqConstraint j)⟩
      have hdiag : 0 ≤ (XStar.ofLp (some j)).toMatrix u₀ u₀ := (hpsd (some j)).diag_nonneg
      have hp0 : orderOneMonomial (none : OrderOneIdx d N) + orderOneMonomial none = 0 := by
        rw [orderOneMonomial_eq_sparseBasisMonomial, orderOneToSparseIdx_none,
          sparseBasisMonomial_none_none, add_zero]
      rwa [hloc j u₀ u₀, hX_none, hp0, MvPolynomial.monomial_zero', map_one, mul_one,
        ← T.toSemialgebraicPOP_ineqCon j,
        inner_subBasisPolyMatrix_momentSymm (hineq_supp j)] at hdiag
  have hX_eq : XStar = T.subBasisSsrLift BSub xStar θStar := by
    refine PiLp.ext fun b ↦ ?_
    rcases b with _ | j
    · rw [hX_none, ofLp_subBasisSsrLift_none]
    · apply Matrix.SymmFrobenius.ext; intro a b; rw [hloc j a b, hX_none]
      have hl := mem_spectrahedron_subBasisSsrSDP_iff.mp
        (T.subBasisSsrLift_mem_spectrahedron hB hQ hfeas)
      rw [ofLp_subBasisSsrLift_none] at hl; exact (hl.2.2.2 j a b).symm
  have hpop := T.mem_popFeasibleSet_toSemialgebraicPOP_iff.mpr hfeas
  have hub : T.toSemialgebraicPOP.popInf ≤ (T.subBasisSsrSDP BSub hB).primalOptVal := by
    rw [hOpt.2, hX_eq, T.primalObj_subBasisSsrLift hB hobj, ← T.eval_toSemialgebraicPOP_obj]
    exact SemialgebraicPOP.popInf_le_of_mem hpop
  have hexact : (T.subBasisSsrSDP BSub hB).primalOptVal = T.toSemialgebraicPOP.popInf :=
    le_antisymm (T.subBasisSsrSDP_primalOptVal_le_optVal hB hQ hobj) hub
  refine ⟨hexact, (xStar, θStar), SemialgebraicPOP.isGlobalMinimizer_iff_popInf_eq.mpr ⟨hpop, ?_⟩,
    hX_eq⟩
  rw [← hexact, hOpt.2, hX_eq, T.primalObj_subBasisSsrLift hB hobj, T.eval_toSemialgebraicPOP_obj]

end SubBasisRelaxation

end PolyTLSProblem

end Papers.arxiv_2109_03349
