module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianggui Feng and Kaiming Zhao,
   "A new method of finding all Roots of simple quaternionic polynomials", arXiv:1109.2503v2,
   https://arxiv.org/abs/1109.2503. Original paper copyright (c) 2011 Lianggui Feng and Kaiming
   Zhao, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Papers.arxiv_1109_2503.RootClassification

/-!
# Algebraic Corollaries, GCD Finiteness Criteria, Coprime Reduction, and Right-Hand Duality

This module formalizes the consequences of the root classification theorem in Section 2, the
coprime-reduced Algorithm $1'$ in Section 3, and the right-hand simple polynomial duality in
Section 6 of Lianggui Feng and Kaiming Zhao, *A new method of finding all Roots of simple
quaternionic polynomials* (`arXiv:1109.2503v2`):

1. **Fundamental theorem of algebra, finiteness equivalence, and conjugacy/real root bounds**:
   - Every left-coefficient simple quaternionic polynomial $p \in \mathbb{H}[X]$ of positive degree
     has at least one root in $\mathbb{H}$ (`exists_eval_eq_zero_of_pos_natDegree`,
     `zeroSet_nonempty_of_pos_natDegree`), proved algebraically from the discriminant
     factorization without topological methods.
   - For $p \neq 0$, `zeroSet p` is finite if and only if `sphericalZeroSet p = ∅`, if and only if
     no nonreal $\eta \in \mathbb{C}$ satisfies `IsDerivedCommonZero p η`, if and only if
     `ENat.card (zeroSet p) ≤ p.natDegree`, if and only if `zeroSet p` is coerced from a `Finset`
     of cardinality at most $\deg p$ (`finite_zeroSet_iff_sphericalZeroSet_eq_empty`,
     `finite_zeroSet_iff_forall_not_isDerivedCommonZero`,
     `finite_zeroSet_iff_enatCard_le_natDegree`,
     `finite_zeroSet_iff_exists_finset_card_le`,
     `ncard_zeroSet_le_natDegree_of_finite`).
   - For $p \neq 0$, the roots of $p$ lie in at most $\deg p$ conjugacy classes and include at most
     $\deg p$ real roots (`finite_conjClass_image_zeroSet`,
     `ncard_conjClass_image_zeroSet_le_natDegree`,
     `enatCard_conjClass_image_zeroSet_le_natDegree`, `finite_real_roots`,
     `ncard_real_roots_le_natDegree`, `enatCard_real_roots_le_natDegree`).
2. **Real-coefficient, complex-coefficient, and polynomial GCD criteria**:
   - Canonical choice-free and indexed root decompositions for nonzero complex-coefficient simple
     polynomials $q \in \mathbb{C}[X]$ embedded in $\mathbb{H}[X]$
     (`zeroSet_map_ofComplex`, `isolatedZeroSet_map_ofComplex`,
     `sphericalZeroSet_map_ofComplex`, `corollary3b_zeroSet_map_ofComplex`),
     and deduction of the real-coefficient case $q \in \mathbb{R}[X]$ as a special case
     (`zeroSet_map_algebraMap_real`, `isolatedZeroSet_map_algebraMap_real`,
     `sphericalZeroSet_map_algebraMap_real`,
     `corollary3a_zeroSet_map_algebraMap_real`).
   - Complex polynomial greatest common divisors `derivedGcd2` and
     `derivedGcd4`, characterizing finiteness of `zeroSet p` by absence of nonreal roots
     of $\gcd(f_1, f_2, \bar{f}_1, \bar{f}_2)$ and by absence of nonreal conjugate root pairs of
     $\gcd(f_1, f_2)$ (`corollary3c_finite_zeroSet_iff`).
3. **Coprime derived reduction and single-branch root formula**:
   - The reduced discriminant $\tilde{g}(t) = g_1(t)\bar{g}_1(t) + g_2(t)\bar{g}_2(t)$
     (`reducedDiscriminant`) and single-branch closed-form root formula
     `reducedRootFormula`, real-variable factorization equivalence
     (`forall_eval_coe_real_eq_mul_iff_derived`), coprimality vs. polynomial GCD
     (`isCoprime_iff_gcd_dvd_one`), strict positivity on $\mathbb{R}$
     (`norm_sq_add_norm_sq_ne_zero_of_isCoprime`,
     `eval_reducedDiscriminant_coe_real_ne_zero`), existence of a coprime decomposition
     (`exists_coprime_derived_decomposition`), and both canonical and indexed forms of
     the simplified classification (`theorem4_zeroSet_canonical`,
     `theorem4_zeroSet`, `theorem4_normalized_const`).
4. **Upper bound $\lfloor \deg p / 2 \rfloor$ on spherical conjugacy classes**:
   - For $p \neq 0$, `sphericalZeroSet p` is partitioned into at most $\lfloor \deg p / 2 \rfloor$
     conjugacy classes (`finite_conjClass_image_sphericalZeroSet`,
     `ncard_conjClass_image_sphericalZeroSet_le_div_two`,
     `enatCard_conjClass_image_sphericalZeroSet_le_div_two`).
5. **Right-hand simple quaternionic polynomial duality**:
   - Right-hand evaluation `evalRight`, right zero set `zeroSetRight`, and
     coefficient conjugation `conjQuatPoly`, intertwining conjugation identity
     $\overline{\sum_k x^k q_k} = \sum_k \bar{q}_k \bar{x}^k$ (`star_evalRight`),
     zero-set reflection `zeroSetRight_eq_star_image_zeroSet`, and existence of right
     roots for positive-degree polynomials (`exists_evalRight_eq_zero_of_pos_natDegree`).

## Main declarations

* `exists_eval_eq_zero_of_pos_natDegree`,
  `zeroSet_nonempty_of_pos_natDegree`,
  `finite_zeroSet_iff_sphericalZeroSet_eq_empty`,
  `finite_zeroSet_iff_forall_not_isDerivedCommonZero`,
  `finite_zeroSet_iff_enatCard_le_natDegree`,
  `finite_zeroSet_iff_exists_finset_card_le`,
  `ncard_zeroSet_le_natDegree_of_finite`,
  `finite_conjClass_image_zeroSet`,
  `ncard_conjClass_image_zeroSet_le_natDegree`,
  `enatCard_conjClass_image_zeroSet_le_natDegree`,
  `finite_real_roots`, `ncard_real_roots_le_natDegree`,
  `enatCard_real_roots_le_natDegree`.
* `zeroSet_map_ofComplex`, `isolatedZeroSet_map_ofComplex`,
  `sphericalZeroSet_map_ofComplex`, `corollary3b_zeroSet_map_ofComplex`,
  `zeroSet_map_algebraMap_real`, `isolatedZeroSet_map_algebraMap_real`,
  `sphericalZeroSet_map_algebraMap_real`,
  `corollary3a_zeroSet_map_algebraMap_real`,
  `derivedGcd2`, `derivedGcd4`, `corollary3c_finite_zeroSet_iff`.
* `reducedDiscriminant`, `reducedRootFormula`,
  `forall_eval_coe_real_eq_mul_iff_derived`, `isCoprime_iff_gcd_dvd_one`,
  `norm_sq_add_norm_sq_ne_zero_of_isCoprime`,
  `eval_reducedDiscriminant_coe_real_ne_zero`,
  `discriminantPoly_eq_mul_reducedDiscriminant`,
  `isolatedRootBranch2_eq_reducedRootFormula`,
  `isolatedRootFormula_eq_reducedRootFormula`,
  `reducedRootFormula_mem_conjClass_and_eval_eq_zero`,
  `exists_coprime_derived_decomposition`, `theorem4_zeroSet_canonical`,
  `theorem4_zeroSet`, `theorem4_normalized_const`.
* `finite_conjClass_image_sphericalZeroSet`,
  `ncard_conjClass_image_sphericalZeroSet_le_div_two`,
  `enatCard_conjClass_image_sphericalZeroSet_le_div_two`.
* `evalRight`, `zeroSetRight`, `conjQuatPoly`,
  `star_evalRight`, `evalRight_eq_zero_iff`,
  `zeroSetRight_eq_star_image_zeroSet`,
  `exists_evalRight_eq_zero_of_pos_natDegree`.

## Source correspondence

* Section 2, Corollary 2:
  `exists_eval_eq_zero_of_pos_natDegree`,
  `zeroSet_nonempty_of_pos_natDegree`,
  `finite_zeroSet_iff_sphericalZeroSet_eq_empty`,
  `finite_zeroSet_iff_forall_not_isDerivedCommonZero`,
  `finite_zeroSet_iff_enatCard_le_natDegree`,
  `finite_zeroSet_iff_exists_finset_card_le`,
  `ncard_zeroSet_le_natDegree_of_finite`,
  `finite_conjClass_image_zeroSet`,
  `ncard_conjClass_image_zeroSet_le_natDegree`,
  `enatCard_conjClass_image_zeroSet_le_natDegree`,
  `finite_real_roots`, `ncard_real_roots_le_natDegree`,
  `enatCard_real_roots_le_natDegree`.
* Section 2, Corollary 3:
  `zeroSet_map_ofComplex`, `isolatedZeroSet_map_ofComplex`,
  `sphericalZeroSet_map_ofComplex`, `corollary3b_zeroSet_map_ofComplex`,
  `zeroSet_map_algebraMap_real`, `isolatedZeroSet_map_algebraMap_real`,
  `sphericalZeroSet_map_algebraMap_real`,
  `corollary3a_zeroSet_map_algebraMap_real`,
  `derivedGcd2`, `derivedGcd4`,
  `corollary3c_finite_zeroSet_iff`.
* Section 2, Theorem 4 (Equations `(2.14)`–`(2.16)`) and Section 3, Algorithm $1'$
  (Equations `(3.1)`–`(3.4)`):
  `reducedDiscriminant`, `reducedRootFormula`,
  `forall_eval_coe_real_eq_mul_iff_derived`, `isCoprime_iff_gcd_dvd_one`,
  `norm_sq_add_norm_sq_ne_zero_of_isCoprime`,
  `eval_reducedDiscriminant_coe_real_ne_zero`,
  `discriminantPoly_eq_mul_reducedDiscriminant`,
  `isolatedRootBranch2_eq_reducedRootFormula`,
  `isolatedRootFormula_eq_reducedRootFormula`,
  `reducedRootFormula_mem_conjClass_and_eval_eq_zero`,
  `exists_coprime_derived_decomposition`, `theorem4_zeroSet_canonical`,
  `theorem4_isolatedZeroSet_canonical`,
  `theorem4_sphericalZeroSet_canonical`,
  `theorem4_zeroSet`, `theorem4_disjoint_and_isolatedAndSphericalZeroSet`,
  `theorem4_normalized_const`.
* Section 2, Corollary 5 (lines 963–969):
  `finite_conjClass_image_sphericalZeroSet`,
  `ncard_conjClass_image_sphericalZeroSet_le_div_two`,
  `enatCard_conjClass_image_sphericalZeroSet_le_div_two`.
* Section 6, right-hand simple polynomial duality (lines 1614–1619):
  `evalRight`, `zeroSetRight`, `conjQuatPoly`,
  `star_evalRight`, `evalRight_eq_zero_iff`,
  `zeroSetRight_eq_star_image_zeroSet`,
  `exists_evalRight_eq_zero_of_pos_natDegree`.
-/

public section

open scoped Quaternion Polynomial

namespace Papers.arxiv_1109_2503

open Quaternion

/-! ### 1. Fundamental theorem of algebra, finiteness, and root bounds (Corollary 2) -/

private lemma ne_zero_of_one_le_natDegree {R : Type*} [Semiring R] {p : R[X]}
    (hp : 1 ≤ p.natDegree) : p ≠ 0 := by
  rintro rfl; simp at hp

/-- **Algebraic Fundamental Theorem of Algebra for Simple Quaternionic Polynomials**: every
left-coefficient simple quaternionic polynomial $p \in \mathbb{H}[X]$ of degree $\deg p \geq 1$
has a root in $\mathbb{H}$. -/
theorem exists_eval_eq_zero_of_pos_natDegree {p : ℍ[ℝ][X]} (hp : 1 ≤ p.natDegree) :
    ∃ x : ℍ[ℝ], p.eval x = 0 := by
  have hp0 : p ≠ 0 := ne_zero_of_one_le_natDegree hp
  obtain ⟨s, k, ξ, r, η, m, hfac⟩ := exists_isDiscriminantFactorization hp0
  have hdeg := hfac.sum_add_sum_eq_natDegree hp0
  have hsk : 0 < s ∨ 0 < k := by
    by_contra h0; push Not at h0
    have hs := Nat.eq_zero_of_le_zero h0.1
    have hk := Nat.eq_zero_of_le_zero h0.2
    subst hs hk; simp at hdeg; omega
  have hz := theorem1_zeroSet_of_isDiscriminantFactorization hp0 hfac
  rcases hsk with hs | hk
  · refine ⟨(ξ ⟨0, hs⟩ : ℍ[ℝ]), mem_zeroSet_iff.mp ?_⟩
    rw [hz]; exact Or.inl (Or.inl ⟨⟨0, hs⟩, rfl⟩)
  · let j₀ : Fin k := ⟨0, hk⟩
    by_cases hT₁ : IsDerivedCommonZero p (η j₀)
    · refine ⟨ofComplex (η j₀), mem_zeroSet_iff.mp ?_⟩
      rw [hz]; exact Or.inr (Set.mem_biUnion hT₁ (self_mem_conjClass _))
    · refine ⟨isolatedRootFormula p (η j₀), mem_zeroSet_iff.mp ?_⟩
      rw [hz]; exact Or.inl (Or.inr (Set.mem_biUnion hT₁ (Set.mem_singleton _)))

/-- The quaternionic zero set `zeroSet p` is nonempty whenever $1 \leq \deg p$. -/
theorem zeroSet_nonempty_of_pos_natDegree {p : ℍ[ℝ][X]} (hp : 1 ≤ p.natDegree) :
    (zeroSet p).Nonempty := by
  obtain ⟨x, hx⟩ := exists_eval_eq_zero_of_pos_natDegree hp
  exact ⟨x, mem_zeroSet_iff.mpr hx⟩

private lemma finite_and_ncard_le_of_range {α : Type*} {n : ℕ} (f : Fin n → α) :
    (Set.range f).Finite ∧ (Set.range f).ncard ≤ n :=
  ⟨Set.finite_range f, by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans_eq (by simp)⟩

/-- For every nonzero simple polynomial $p \in \mathbb{H}[X]$, `isolatedZeroSet p` is finite. -/
theorem finite_isolatedZeroSet {p : ℍ[ℝ][X]} (hp : p ≠ 0) : (isolatedZeroSet p).Finite := by
  obtain ⟨s, k, ξ, r, η, m, hfac⟩ := exists_isDiscriminantFactorization hp
  rw [theorem1_isolatedZeroSet_of_isDiscriminantFactorization hp hfac]
  refine (Set.finite_range _).union ((Set.finite_range fun j ↦ isolatedRootFormula p (η j)).subset
    fun x hx ↦ ?_)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_prop] at hx
  obtain ⟨j, _, rfl⟩ := hx; exact ⟨j, rfl⟩

/-- For every nonzero simple polynomial $p \in \mathbb{H}[X]$, `isolatedZeroSet p` contains at most
$\deg p$ elements. -/
theorem ncard_isolatedZeroSet_le_natDegree {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (isolatedZeroSet p).ncard ≤ p.natDegree := by
  obtain ⟨s, k, ξ, r, η, m, hfac⟩ := exists_isDiscriminantFactorization hp
  rw [theorem1_isolatedZeroSet_of_isDiscriminantFactorization hp hfac]
  let Rset : Set ℍ[ℝ] := Set.range fun i ↦ (ξ i : ℍ[ℝ])
  let Iset : Set ℍ[ℝ] := ⋃ j ∈ {j | ¬ IsDerivedCommonZero p (η j)}, {isolatedRootFormula p (η j)}
  have hI_sub : Iset ⊆ Set.range fun j ↦ isolatedRootFormula p (η j) := fun x hx ↦ by
    simp only [Iset, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_prop] at hx
    obtain ⟨j, _, rfl⟩ := hx; exact ⟨j, rfl⟩
  obtain ⟨_, hR_card⟩ := finite_and_ncard_le_of_range fun i ↦ (ξ i : ℍ[ℝ])
  obtain ⟨hI_fin, hI_card⟩ := finite_and_ncard_le_of_range fun j ↦ isolatedRootFormula p (η j)
  exact (Set.ncard_union_le Rset Iset).trans
    ((add_le_add hR_card ((Set.ncard_le_ncard hI_sub hI_fin).trans hI_card)).trans
      (hfac.add_le_natDegree hp))

/-- For every nonzero simple polynomial $p \in \mathbb{H}[X]$, `zeroSet p` is finite if and only if
`sphericalZeroSet p` is empty. -/
theorem finite_zeroSet_iff_sphericalZeroSet_eq_empty {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (zeroSet p).Finite ↔ sphericalZeroSet p = ∅ := by
  refine ⟨fun hfin ↦ Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_, fun hsph ↦ ?_⟩
  · rw [mem_sphericalZeroSet_iff, isSphericalZero_iff] at hz
    exact infinite_conjClass_of_not_mem_range_algebraMap hz.2.1
      (hfin.subset fun w hw ↦ mem_zeroSet_iff.mpr (hz.2.2 w hw))
  · rw [zeroSet_eq_isolatedZeroSet_union_sphericalZeroSet, hsph, Set.union_empty]
    exact finite_isolatedZeroSet hp

/-- `sphericalZeroSet p` is empty if and only if no nonreal complex number $\eta \in \mathbb{C}$
is a common zero of the four derived polynomials of $p$. -/
theorem sphericalZeroSet_eq_empty_iff_forall_not_isDerivedCommonZero {p : ℍ[ℝ][X]} :
    sphericalZeroSet p = ∅ ↔ ∀ η : ℂ, η.im ≠ 0 → ¬ IsDerivedCommonZero p η := by
  refine ⟨fun hemp η hη hcom ↦ Set.eq_empty_iff_forall_notMem.mp hemp (ofComplex η)
      (mem_sphericalZeroSet_iff.mpr (isSphericalZero_of_isDerivedCommonZero hcom hη).1),
    fun hall ↦ ?_⟩
  by_cases hp : p = 0
  · subst hp; exact False.elim (hall Complex.I (by simp) (by simp))
  · rw [sphericalZeroSet_eq_iUnion_conjClass hp, Set.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hx
    obtain ⟨η, ⟨hpos, hcom⟩, _⟩ := hx
    exact hall η hpos.ne' hcom

/-- For every nonzero simple polynomial $p \in \mathbb{H}[X]$, `zeroSet p` is finite if and only if
no nonreal $\eta \in \mathbb{C}$ satisfies `IsDerivedCommonZero p η`. -/
theorem finite_zeroSet_iff_forall_not_isDerivedCommonZero {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (zeroSet p).Finite ↔ ∀ η : ℂ, η.im ≠ 0 → ¬ IsDerivedCommonZero p η := by
  rw [finite_zeroSet_iff_sphericalZeroSet_eq_empty hp,
    sphericalZeroSet_eq_empty_iff_forall_not_isDerivedCommonZero]

/-- Whenever `zeroSet p` is finite for $p \neq 0$, its cardinality is at most $\deg p$. -/
theorem ncard_zeroSet_le_natDegree_of_finite {p : ℍ[ℝ][X]} (hp : p ≠ 0)
    (hfin : (zeroSet p).Finite) :
    (zeroSet p).ncard ≤ p.natDegree := by
  rw [zeroSet_eq_isolatedZeroSet_union_sphericalZeroSet,
    (finite_zeroSet_iff_sphericalZeroSet_eq_empty hp).mp hfin, Set.union_empty]
  exact ncard_isolatedZeroSet_le_natDegree hp

/-- **Finiteness iff at most $\deg p$ distinct roots (`ENat.card` form)**: for $p \neq 0$,
`zeroSet p` is finite if and only if `ENat.card (zeroSet p) ≤ p.natDegree`. -/
theorem finite_zeroSet_iff_enatCard_le_natDegree {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (zeroSet p).Finite ↔ ENat.card (zeroSet p) ≤ p.natDegree := by
  rw [ENat.card_coe_set_eq]
  exact ⟨fun hfin ↦ hfin.cast_ncard_eq ▸
      Nat.cast_le.mpr (ncard_zeroSet_le_natDegree_of_finite hp hfin),
    fun hle ↦ Set.encard_lt_top_iff.mp (lt_of_le_of_lt hle (WithTop.coe_lt_top p.natDegree))⟩

/-- **Finiteness iff at most $\deg p$ distinct roots (`Finset` witness form)**: for $p \neq 0$,
`zeroSet p` is finite if and only if `zeroSet p` equals the coercion of a `Finset ℍ[ℝ]` of
cardinality at most $\deg p$. -/
theorem finite_zeroSet_iff_exists_finset_card_le {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (zeroSet p).Finite ↔ ∃ S : Finset ℍ[ℝ], (↑S : Set ℍ[ℝ]) = zeroSet p ∧ S.card ≤ p.natDegree := by
  refine ⟨fun hfin ↦ ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩, fun ⟨S, hS, _⟩ ↦ hS ▸ S.finite_toSet⟩
  rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
  exact ncard_zeroSet_le_natDegree_of_finite hp hfin

private lemma conjClass_image_zeroSet_subset_of_isDiscriminantFactorization {p : ℍ[ℝ][X]}
    (hp : p ≠ 0) {s k : ℕ} {ξ : Fin s → ℝ} {r : Fin s → ℕ} {η : Fin k → ℂ} {m : Fin k → ℕ}
    (hfac : IsDiscriminantFactorization p ξ r η m) :
    conjClass '' zeroSet p ⊆
      (Set.range fun i ↦ conjClass (ξ i : ℍ[ℝ])) ∪
        (Set.range fun j ↦ conjClass (ofComplex (η j))) := by
  have hη_root : ∀ j : Fin k, (discriminantPoly p).eval (η j) = 0 := fun j ↦
    (hfac.eval_discriminantPoly_eq_zero_iff hp (η j)).mpr (Or.inr ⟨j, Or.inl rfl⟩)
  rintro C ⟨x, hx, rfl⟩
  rw [theorem1_zeroSet_of_isDiscriminantFactorization hp hfac] at hx
  rcases hx with (⟨i, rfl⟩ | hxI) | hxS
  · exact Or.inl ⟨i, rfl⟩
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_prop] at hxI
    obtain ⟨j, hj, rfl⟩ := hxI
    exact Or.inr ⟨j, (conjClass_eq_of_mem
      (isolatedRootFormula_mem_conjClass_and_eval_eq_zero (hη_root j) hj).1).symm⟩
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hxS
    obtain ⟨j, _, hmem⟩ := hxS
    exact Or.inr ⟨j, (conjClass_eq_of_mem hmem).symm⟩

/-- For every nonzero simple polynomial $p \in \mathbb{H}[X]$, the set `conjClass '' zeroSet p` of
conjugacy classes containing roots of $p$ is finite. -/
theorem finite_conjClass_image_zeroSet {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (conjClass '' zeroSet p).Finite := by
  obtain ⟨s, k, ξ, r, η, m, hfac⟩ := exists_isDiscriminantFactorization hp
  exact ((Set.finite_range _).union (Set.finite_range _)).subset
    (conjClass_image_zeroSet_subset_of_isDiscriminantFactorization hp hfac)

/-- **Conjugacy-class bound (`Set.ncard` form)**: for $p \neq 0$, the roots of $p$ are distributed
in at most $\deg p$ quaternionic conjugacy classes. -/
theorem ncard_conjClass_image_zeroSet_le_natDegree {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (conjClass '' zeroSet p).ncard ≤ p.natDegree := by
  obtain ⟨s, k, ξ, r, η, m, hfac⟩ := exists_isDiscriminantFactorization hp
  have hsub := conjClass_image_zeroSet_subset_of_isDiscriminantFactorization hp hfac
  obtain ⟨hf₁, hc₁⟩ := finite_and_ncard_le_of_range fun i ↦ conjClass (ξ i : ℍ[ℝ])
  obtain ⟨hf₂, hc₂⟩ := finite_and_ncard_le_of_range fun j ↦ conjClass (ofComplex (η j))
  exact (Set.ncard_le_ncard hsub (hf₁.union hf₂)).trans
    ((Set.ncard_union_le _ _).trans ((add_le_add hc₁ hc₂).trans (hfac.add_le_natDegree hp)))

/-- **Conjugacy-class bound (`ENat.card` form)**: for $p \neq 0$,
`ENat.card (conjClass '' zeroSet p) ≤ p.natDegree`. -/
theorem enatCard_conjClass_image_zeroSet_le_natDegree {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    ENat.card (conjClass '' zeroSet p) ≤ p.natDegree := by
  rw [ENat.card_coe_set_eq, ← (finite_conjClass_image_zeroSet hp).cast_ncard_eq]
  exact Nat.cast_le.mpr (ncard_conjClass_image_zeroSet_le_natDegree hp)

/-- For every nonzero simple polynomial $p \in \mathbb{H}[X]$, the set of real roots
$\{r \in \mathbb{R} \mid p(r) = 0\}$ is finite. -/
theorem finite_real_roots {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    {r : ℝ | p.eval (r : ℍ[ℝ]) = 0}.Finite := by
  obtain ⟨s, k, ξ, r, η, m, hfac⟩ := exists_isDiscriminantFactorization hp
  refine (Set.finite_range ξ).subset fun t ht ↦ ?_
  obtain ⟨i, rfl⟩ := (hfac.eval_realDiscriminantPoly_eq_zero_iff hp t).mp
    (eval_realDiscriminantPoly_eq_zero_iff.mpr ht)
  exact ⟨i, rfl⟩

/-- **Real-root bound (`Set.ncard` form)**: every nonzero simple polynomial $p \in \mathbb{H}[X]$
has at most $\deg p$ real roots. -/
theorem ncard_real_roots_le_natDegree {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    {r : ℝ | p.eval (r : ℍ[ℝ]) = 0}.ncard ≤ p.natDegree := by
  obtain ⟨s, k, ξ, r, η, m, hfac⟩ := exists_isDiscriminantFactorization hp
  have hsub : {t : ℝ | p.eval (t : ℍ[ℝ]) = 0} ⊆ Set.range ξ := fun t ht ↦ by
    obtain ⟨i, rfl⟩ := (hfac.eval_realDiscriminantPoly_eq_zero_iff hp t).mp
      (eval_realDiscriminantPoly_eq_zero_iff.mpr ht)
    exact ⟨i, rfl⟩
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_le_of_range ξ
  exact (Set.ncard_le_ncard hsub hfin).trans
    (hcard.trans ((Nat.le_add_right s k).trans (hfac.add_le_natDegree hp)))

/-- **Real-root bound (`ENat.card` form)**: for $p \neq 0$,
`ENat.card {r : ℝ | p.eval (r : ℍ[ℝ]) = 0} ≤ p.natDegree`. -/
theorem enatCard_real_roots_le_natDegree {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    ENat.card {r : ℝ | p.eval (r : ℍ[ℝ]) = 0} ≤ p.natDegree := by
  rw [ENat.card_coe_set_eq, ← (finite_real_roots hp).cast_ncard_eq]
  exact Nat.cast_le.mpr (ncard_real_roots_le_natDegree hp)

/-! ### 2. Complex-coefficient, real-coefficient, and GCD criteria (Corollary 3) -/

private lemma map_ofComplex_ne_zero {q : ℂ[X]} (hq : q ≠ 0) :
    q.map (↑ofComplex : ℂ →+* ℍ[ℝ]) ≠ 0 :=
  fun h0 ↦ hq (by simpa [h0] using (derivedFst_map_ofComplex q).symm)

private lemma eval_discriminantPoly_map_ofComplex_eq_zero_iff (q : ℂ[X]) (z : ℂ) :
    (discriminantPoly (q.map (↑ofComplex : ℂ →+* ℍ[ℝ]))).eval z = 0 ↔
      q.eval z = 0 ∨ q.eval (star z) = 0 := by
  rw [eval_discriminantPoly, derivedFst_map_ofComplex, derivedSnd_map_ofComplex,
    derivedFstConj_def, derivedFst_map_ofComplex, Polynomial.eval_zero, zero_mul, add_zero,
    eval_conjCoeffPoly, mul_eq_zero, star_eq_zero]

private lemma isDerivedCommonZero_map_ofComplex_iff (q : ℂ[X]) (z : ℂ) :
    IsDerivedCommonZero (q.map (↑ofComplex : ℂ →+* ℍ[ℝ])) z ↔
      q.eval z = 0 ∧ q.eval (star z) = 0 := by
  rw [isDerivedCommonZero_iff_eval_and_eval_star, derivedFst_map_ofComplex,
    derivedSnd_map_ofComplex, Polynomial.eval_zero]
  simp

private lemma isolatedRootFormula_map_ofComplex_of_eval_eq_zero {q : ℂ[X]} {η : ℂ}
    (hq0 : q.eval η = 0) (hqs : q.eval (star η) ≠ 0) :
    isolatedRootFormula (q.map (↑ofComplex : ℂ →+* ℍ[ℝ])) η = ofComplex η := by
  let p := q.map (↑ofComplex : ℂ →+* ℍ[ℝ])
  have hroot : (discriminantPoly p).eval η = 0 :=
    (eval_discriminantPoly_map_ofComplex_eq_zero_iff q η).mpr (Or.inl hq0)
  have hnot : ¬ IsDerivedCommonZero p η := by
    rw [isDerivedCommonZero_map_ofComplex_iff]; exact fun h ↦ hqs h.2
  obtain ⟨hmem, heval⟩ := isolatedRootFormula_mem_conjClass_and_eval_eq_zero hroot hnot
  have hpη : p.eval (ofComplex η) = 0 := by
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (↑ofComplex : ℂ →+* ℍ[ℝ]) η).trans (by simp [hq0])
  exact eq_of_mem_conjClass_of_eval_eq_zero hnot hmem heval (self_mem_conjClass _) hpη

/-- **Isolated zero set of a complex-coefficient simple polynomial**: for $q \in \mathbb{C}[X]$ with
$q \neq 0$, `isolatedZeroSet (q.map (↑ofComplex : ℂ →+* ℍ[ℝ]))` consists of the real roots of $q$
together with the nonreal complex roots $\eta$ of $q$ whose conjugates $\bar{\eta}$ are not roots
of $q$. -/
theorem isolatedZeroSet_map_ofComplex {q : ℂ[X]} (hq : q ≠ 0) :
    isolatedZeroSet (q.map (↑ofComplex : ℂ →+* ℍ[ℝ])) =
      ((fun r : ℝ ↦ (r : ℍ[ℝ])) '' {r : ℝ | q.eval (r : ℂ) = 0}) ∪
        (ofComplex '' {η : ℂ | η.im ≠ 0 ∧ q.eval η = 0 ∧ q.eval (star η) ≠ 0}) := by
  rw [isolatedZeroSet_eq_realRoots_union_isolated (map_ofComplex_ne_zero hq)]
  congr 1
  · ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Polynomial.IsRoot.def,
      eval_realDiscriminantPoly_eq_zero_iff, eval_coe_real_eq_zero_iff_derived,
      derivedFst_map_ofComplex, derivedSnd_map_ofComplex, Polynomial.eval_zero, and_true]
  · ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    constructor
    · rintro ⟨η, ⟨hpos, hroot, hnot⟩, rfl⟩
      have hnand := mt (isDerivedCommonZero_map_ofComplex_iff q η).mpr hnot
      rcases (eval_discriminantPoly_map_ofComplex_eq_zero_iff q η).mp hroot with hqη | hqsη
      · have hqs_ne : q.eval (star η) ≠ 0 := fun hs ↦ hnand ⟨hqη, hs⟩
        exact ⟨η, ⟨hpos.ne', hqη, hqs_ne⟩,
          (isolatedRootFormula_map_ofComplex_of_eval_eq_zero hqη hqs_ne).symm⟩
      · have hss : q.eval (star (star η)) ≠ 0 := by simpa using fun h0 ↦ hnand ⟨h0, hqsη⟩
        have him_s : (star η).im ≠ 0 := by simp [hpos.ne']
        refine ⟨star η, ⟨him_s, hqsη, hss⟩, ?_⟩
        rw [← isolatedRootFormula_star hroot hnot,
          isolatedRootFormula_map_ofComplex_of_eval_eq_zero hqsη hss]
    · rintro ⟨η, ⟨him, hqη, hqs_ne⟩, rfl⟩
      have hroot := (eval_discriminantPoly_map_ofComplex_eq_zero_iff q η).mpr (Or.inl hqη)
      have hnot : ¬ IsDerivedCommonZero (q.map (↑ofComplex : ℂ →+* ℍ[ℝ])) η := by
        rw [isDerivedCommonZero_map_ofComplex_iff]; exact fun h ↦ hqs_ne h.2
      rcases lt_or_gt_of_ne him with hneg | hpos
      · refine ⟨star η, ⟨by simpa using hneg, eval_discriminantPoly_star_eq_zero_iff.mpr hroot,
          by rwa [isDerivedCommonZero_star_iff]⟩, ?_⟩
        rw [isolatedRootFormula_star hroot hnot,
          isolatedRootFormula_map_ofComplex_of_eval_eq_zero hqη hqs_ne]
      · exact ⟨η, ⟨hpos, hroot, hnot⟩,
          isolatedRootFormula_map_ofComplex_of_eval_eq_zero hqη hqs_ne⟩

/-- **Spherical zero set of a complex-coefficient simple polynomial**: for $q \in \mathbb{C}[X]$
with $q \neq 0$, `sphericalZeroSet (q.map (↑ofComplex : ℂ →+* ℍ[ℝ]))` is the union of the
conjugacy classes $[\zeta]$ over all nonreal $\zeta \in \mathbb{C}$ satisfying
$q(\zeta) = q(\bar{\zeta}) = 0$. -/
theorem sphericalZeroSet_map_ofComplex {q : ℂ[X]} (hq : q ≠ 0) :
    sphericalZeroSet (q.map (↑ofComplex : ℂ →+* ℍ[ℝ])) =
      ⋃ ζ ∈ {ζ : ℂ | ζ.im ≠ 0 ∧ q.eval ζ = 0 ∧ q.eval (star ζ) = 0}, conjClass (ofComplex ζ) := by
  rw [sphericalZeroSet_eq_iUnion_conjClass (map_ofComplex_ne_zero hq)]
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
    isDerivedCommonZero_map_ofComplex_iff]
  refine ⟨fun ⟨ζ, ⟨hpos, h1, h2⟩, hx⟩ ↦ ⟨ζ, ⟨hpos.ne', h1, h2⟩, hx⟩,
    fun ⟨ζ, ⟨him, h1, h2⟩, hx⟩ ↦ ?_⟩
  rcases lt_or_gt_of_ne him with hneg | hpos
  · exact ⟨star ζ, ⟨by simpa using hneg, h2, by simpa using h1⟩,
      by rwa [conjClass_ofComplex_star]⟩
  · exact ⟨ζ, ⟨hpos, h1, h2⟩, hx⟩

/-- **Canonical zero-set classification for complex-coefficient simple polynomials
(Corollary 3(b))**: for $q \in \mathbb{C}[X]$ with $q \neq 0$, the quaternionic zero set
of $q$ is the union of its real roots, its unpaired nonreal complex roots, and the conjugacy
classes $[\zeta]$ of its conjugate-paired nonreal complex roots. -/
theorem zeroSet_map_ofComplex {q : ℂ[X]} (hq : q ≠ 0) :
    zeroSet (q.map (↑ofComplex : ℂ →+* ℍ[ℝ])) =
      ((fun r : ℝ ↦ (r : ℍ[ℝ])) '' {r : ℝ | q.eval (r : ℂ) = 0}) ∪
        (ofComplex '' {η : ℂ | η.im ≠ 0 ∧ q.eval η = 0 ∧ q.eval (star η) ≠ 0}) ∪
        (⋃ ζ ∈ {ζ : ℂ | ζ.im ≠ 0 ∧ q.eval ζ = 0 ∧ q.eval (star ζ) = 0},
          conjClass (ofComplex ζ)) := by
  rw [zeroSet_eq_isolatedZeroSet_union_sphericalZeroSet, isolatedZeroSet_map_ofComplex hq,
    sphericalZeroSet_map_ofComplex hq]

/-- **Indexed zero-set classification for complex-coefficient simple polynomials
(Corollary 3(b))**: if $q \in \mathbb{C}[X]$ ($q \neq 0$) has complex root set
$\{\xi_1, \ldots, \xi_s\} \cup \{\eta_1, \ldots, \eta_k\} \cup
\{\zeta_1, \bar{\zeta}_1, \ldots, \zeta_t, \bar{\zeta}_t\}$ where $\xi_i \in \mathbb{R}$,
$\eta_i, \zeta_j \in \mathbb{C} \setminus \mathbb{R}$, and $q(\bar{\eta}_i) \neq 0$ for each $i$,
then the quaternionic zero set of $q$ is
$\{\xi_1, \ldots, \xi_s\} \cup \{\eta_1, \ldots, \eta_k\} \cup \bigcup_j [\zeta_j]$. -/
theorem corollary3b_zeroSet_map_ofComplex {q : ℂ[X]} (hq : q ≠ 0)
    {s k t : ℕ} {ξ : Fin s → ℝ} {η : Fin k → ℂ} {ζ : Fin t → ℂ}
    (hη_im : ∀ i, (η i).im ≠ 0) (hζ_im : ∀ j, (ζ j).im ≠ 0)
    (hroots : {z : ℂ | q.eval z = 0} =
      Set.range (fun i ↦ (ξ i : ℂ)) ∪ Set.range η ∪ Set.range ζ ∪
        Set.range (fun j ↦ star (ζ j)))
    (hη_conj : ∀ i, q.eval (star (η i)) ≠ 0) :
    zeroSet (q.map (↑ofComplex : ℂ →+* ℍ[ℝ])) =
      Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∪
        Set.range (fun i ↦ ofComplex (η i)) ∪
        ⋃ j, conjClass (ofComplex (ζ j)) := by
  have hmem_root : ∀ z : ℂ, q.eval z = 0 ↔
      (∃ i, (ξ i : ℂ) = z) ∨ (∃ i, η i = z) ∨ (∃ j, ζ j = z) ∨ (∃ j, star (ζ j) = z) := fun z ↦ by
    simpa only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, or_assoc] using
      Set.ext_iff.mp hroots z
  rw [zeroSet_map_ofComplex hq]
  congr 1
  · congr 1
    · ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      refine ⟨fun ⟨r, hr, hrx⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨ξ i, (hmem_root _).mpr (Or.inl ⟨i, rfl⟩), hi⟩⟩
      rcases (hmem_root (r : ℂ)).mp hr with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨i, Complex.ofReal_injective hi ▸ hrx⟩
      · exact absurd (by simpa using congrArg Complex.im hi) (hη_im i)
      · exact absurd (by simpa using congrArg Complex.im hj) (hζ_im j)
      · exact absurd (by simpa using congrArg Complex.im hj) (hζ_im j)
    · ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      refine ⟨fun ⟨z, ⟨hzim, hz0, hzs⟩, hzx⟩ ↦ ?_,
        fun ⟨i, hi⟩ ↦ ⟨η i, ⟨hη_im i, (hmem_root _).mpr (Or.inr (Or.inl ⟨i, rfl⟩)), hη_conj i⟩, hi⟩⟩
      rcases (hmem_root z).mp hz0 with ⟨i, hi⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact absurd (by simpa using (congrArg Complex.im hi).symm) hzim
      · exact ⟨i, hzx⟩
      · exact absurd ((hmem_root _).mpr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))) hzs
      · rw [star_star] at hzs
        exact absurd ((hmem_root _).mpr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))) hzs
  · ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨w, ⟨hwim, hw0, hws0⟩, hxw⟩ ↦ ?_, fun ⟨j, hxj⟩ ↦
      ⟨ζ j, ⟨hζ_im j, (hmem_root _).mpr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))),
        (hmem_root _).mpr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))⟩, hxj⟩⟩
    rcases (hmem_root w).mp hw0 with ⟨i, hi⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd (by simpa using (congrArg Complex.im hi).symm) hwim
    · exact absurd hws0 (hη_conj i)
    · exact ⟨j, hxw⟩
    · exact ⟨j, by rwa [← conjClass_ofComplex_star]⟩

private lemma map_algebraMap_real_eq_map_ofComplex (q : ℝ[X]) :
    q.map (algebraMap ℝ ℍ[ℝ]) =
      (q.map (algebraMap ℝ ℂ)).map (↑ofComplex : ℂ →+* ℍ[ℝ]) := by
  rw [Polynomial.map_map]; rfl

private lemma eval_map_algebraMap_real_star (q : ℝ[X]) (z : ℂ) :
    (q.map (algebraMap ℝ ℂ)).eval (star z) = star ((q.map (algebraMap ℝ ℂ)).eval z) := by
  have hconj : conjCoeffPoly (q.map (algebraMap ℝ ℂ)) = q.map (algebraMap ℝ ℂ) := by ext k; simp
  rw [← eval_conjCoeffPoly_star, hconj]

/-- **Isolated zero set of a real-coefficient simple polynomial**: for $q \in \mathbb{R}[X]$ with
$q \neq 0$, `isolatedZeroSet (q.map (algebraMap ℝ ℍ[ℝ]))` consists exclusively of the embedded
real roots of $q$. -/
theorem isolatedZeroSet_map_algebraMap_real {q : ℝ[X]} (hq : q ≠ 0) :
    isolatedZeroSet (q.map (algebraMap ℝ ℍ[ℝ])) =
      (fun r : ℝ ↦ (r : ℍ[ℝ])) '' {r : ℝ | q.eval r = 0} := by
  have hqC : q.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hq
  rw [map_algebraMap_real_eq_map_ofComplex, isolatedZeroSet_map_ofComplex hqC]
  have hemp : {η : ℂ | η.im ≠ 0 ∧ (q.map (algebraMap ℝ ℂ)).eval η = 0 ∧
      (q.map (algebraMap ℝ ℂ)).eval (star η) ≠ 0} = ∅ := by
    ext η; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ h0 hs ↦ hs (by rw [eval_map_algebraMap_real_star, h0, star_zero])
  rw [hemp, Set.image_empty, Set.union_empty]
  congr 1; ext r
  have hev : (q.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((q.eval r : ℝ) : ℂ) := by
    rw [Polynomial.eval_map]; exact Polynomial.eval₂_hom (algebraMap ℝ ℂ) r
  simp only [Set.mem_ofPred_eq, hev, Complex.ofReal_eq_zero]

/-- **Spherical zero set of a real-coefficient simple polynomial**: for $q \in \mathbb{R}[X]$ with
$q \neq 0$, `sphericalZeroSet (q.map (algebraMap ℝ ℍ[ℝ]))` is the union of the conjugacy classes
$[\zeta]$ over all nonreal complex roots $\zeta$ of $q$. -/
theorem sphericalZeroSet_map_algebraMap_real {q : ℝ[X]} (hq : q ≠ 0) :
    sphericalZeroSet (q.map (algebraMap ℝ ℍ[ℝ])) =
      ⋃ ζ ∈ {ζ : ℂ | ζ.im ≠ 0 ∧ (q.map (algebraMap ℝ ℂ)).eval ζ = 0},
        conjClass (ofComplex ζ) := by
  have hqC : q.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hq
  rw [map_algebraMap_real_eq_map_ofComplex, sphericalZeroSet_map_ofComplex hqC]
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine exists_congr fun ζ ↦ and_congr_left fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨And.left, fun h0 ↦ ⟨h0, by rw [eval_map_algebraMap_real_star, h0, star_zero]⟩⟩

/-- **Canonical zero-set classification for real-coefficient simple polynomials
(Corollary 3(a))**: deduced as a special case of `zeroSet_map_ofComplex` for
$q \in \mathbb{R}[X]$ ($q \neq 0$). -/
theorem zeroSet_map_algebraMap_real {q : ℝ[X]} (hq : q ≠ 0) :
    zeroSet (q.map (algebraMap ℝ ℍ[ℝ])) =
      ((fun r : ℝ ↦ (r : ℍ[ℝ])) '' {r : ℝ | q.eval r = 0}) ∪
        (⋃ ζ ∈ {ζ : ℂ | ζ.im ≠ 0 ∧ (q.map (algebraMap ℝ ℂ)).eval ζ = 0},
          conjClass (ofComplex ζ)) := by
  rw [zeroSet_eq_isolatedZeroSet_union_sphericalZeroSet, isolatedZeroSet_map_algebraMap_real hq,
    sphericalZeroSet_map_algebraMap_real hq]

/-- **Indexed zero-set classification for real-coefficient simple polynomials
(Corollary 3(a))**: if $q \in \mathbb{R}[X]$ ($q \neq 0$) has complex root set
$\{\xi_1, \ldots, \xi_s\} \cup \{\zeta_1, \bar{\zeta}_1, \ldots, \zeta_t, \bar{\zeta}_t\}$ with
$\xi_i \in \mathbb{R}$ and $\zeta_j \in \mathbb{C} \setminus \mathbb{R}$, then its quaternionic
zero set is $\{\xi_1, \ldots, \xi_s\} \cup \bigcup_j [\zeta_j]$. -/
theorem corollary3a_zeroSet_map_algebraMap_real {q : ℝ[X]} (hq : q ≠ 0)
    {s t : ℕ} {ξ : Fin s → ℝ} {ζ : Fin t → ℂ} (hζ_im : ∀ j, (ζ j).im ≠ 0)
    (hroots : {z : ℂ | (q.map (algebraMap ℝ ℂ)).eval z = 0} =
      Set.range (fun i ↦ (ξ i : ℂ)) ∪ Set.range ζ ∪ Set.range (fun j ↦ star (ζ j))) :
    zeroSet (q.map (algebraMap ℝ ℍ[ℝ])) =
      Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∪ ⋃ j, conjClass (ofComplex (ζ j)) := by
  have hqC : q.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hq
  rw [map_algebraMap_real_eq_map_ofComplex]
  have h := corollary3b_zeroSet_map_ofComplex hqC (k := 0) (η := Fin.elim0) (ξ := ξ) (ζ := ζ)
    (fun i ↦ i.elim0) hζ_im
    (by simpa only [Set.range_eq_empty, Set.union_empty] using hroots) (fun i ↦ i.elim0)
  simpa only [Set.range_eq_empty, Set.union_empty] using h

/-- The complex polynomial greatest common divisor $\gcd(f_1(t), f_2(t)) \in \mathbb{C}[X]$ of the
first two derived polynomials of $p \in \mathbb{H}[X]$. -/
noncomputable def derivedGcd2 (p : ℍ[ℝ][X]) : ℂ[X] :=
  EuclideanDomain.gcd (derivedFst p) (derivedSnd p)

/-- Defining formula for `derivedGcd2`. -/
theorem derivedGcd2_def (p : ℍ[ℝ][X]) :
    derivedGcd2 p = EuclideanDomain.gcd (derivedFst p) (derivedSnd p) := (rfl)

/-- The complex polynomial greatest common divisor
$\gcd(f_1(t), f_2(t), \bar{f}_1(t), \bar{f}_2(t)) \in \mathbb{C}[X]$ of all four derived
polynomials of $p \in \mathbb{H}[X]$. -/
noncomputable def derivedGcd4 (p : ℍ[ℝ][X]) : ℂ[X] :=
  EuclideanDomain.gcd (derivedGcd2 p)
    (EuclideanDomain.gcd (derivedFstConj p) (derivedSndConj p))

/-- Defining formula for `derivedGcd4`. -/
theorem derivedGcd4_def (p : ℍ[ℝ][X]) :
    derivedGcd4 p =
      EuclideanDomain.gcd (derivedGcd2 p)
        (EuclideanDomain.gcd (derivedFstConj p) (derivedSndConj p)) := (rfl)

@[simp, grind =] theorem eval_derivedGcd2_eq_zero_iff (p : ℍ[ℝ][X]) (z : ℂ) :
    (derivedGcd2 p).eval z = 0 ↔ (derivedFst p).eval z = 0 ∧ (derivedSnd p).eval z = 0 := by
  simpa only [derivedGcd2_def, Polynomial.IsRoot.def] using
    (Polynomial.isRoot_gcd_iff_isRoot_left_right (f := derivedFst p) (g := derivedSnd p) (α := z))

@[simp, grind =] theorem eval_derivedGcd4_eq_zero_iff (p : ℍ[ℝ][X]) (z : ℂ) :
    (derivedGcd4 p).eval z = 0 ↔ IsDerivedCommonZero p z := by
  have h1 := Polynomial.isRoot_gcd_iff_isRoot_left_right (f := derivedGcd2 p)
    (g := EuclideanDomain.gcd (derivedFstConj p) (derivedSndConj p)) (α := z)
  have h2 := Polynomial.isRoot_gcd_iff_isRoot_left_right
    (f := derivedFstConj p) (g := derivedSndConj p) (α := z)
  simp only [Polynomial.IsRoot.def] at h1 h2
  rw [derivedGcd4_def, h1, eval_derivedGcd2_eq_zero_iff, h2, isDerivedCommonZero_iff, and_assoc]

@[simp, grind =] theorem derivedGcd2_eq_zero_iff {p : ℍ[ℝ][X]} :
    derivedGcd2 p = 0 ↔ p = 0 := by
  rw [derivedGcd2_def, EuclideanDomain.gcd_eq_zero_iff,
    derivedFst_eq_zero_and_derivedSnd_eq_zero_iff]

/-- For every nonzero simple polynomial $p \in \mathbb{H}[X]$, `derivedGcd2 p` is nonzero. -/
theorem derivedGcd2_ne_zero {p : ℍ[ℝ][X]} (hp : p ≠ 0) : derivedGcd2 p ≠ 0 :=
  mt derivedGcd2_eq_zero_iff.mp hp

@[simp, grind =] theorem derivedGcd4_eq_zero_iff {p : ℍ[ℝ][X]} :
    derivedGcd4 p = 0 ↔ p = 0 := by
  rw [derivedGcd4_def, EuclideanDomain.gcd_eq_zero_iff, EuclideanDomain.gcd_eq_zero_iff,
    derivedGcd2_eq_zero_iff]
  exact ⟨And.left, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- For every nonzero simple polynomial $p \in \mathbb{H}[X]$, `derivedGcd4 p` is nonzero. -/
theorem derivedGcd4_ne_zero {p : ℍ[ℝ][X]} (hp : p ≠ 0) : derivedGcd4 p ≠ 0 :=
  mt derivedGcd4_eq_zero_iff.mp hp

/-- **Finiteness criterion via four-polynomial and two-polynomial complex GCDs
(Corollary 3(c))**: for $p \neq 0$, `zeroSet p` is finite if and only if `derivedGcd4 p`
has no nonreal complex root, which in turn holds if and only if `derivedGcd2 p` has no conjugate
pair of nonreal complex roots. -/
theorem corollary3c_finite_zeroSet_iff {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    ((zeroSet p).Finite ↔ ∀ c : ℂ, c.im ≠ 0 → (derivedGcd4 p).eval c ≠ 0) ∧
      ((∀ c : ℂ, c.im ≠ 0 → (derivedGcd4 p).eval c ≠ 0) ↔
        ∀ c : ℂ, c.im ≠ 0 →
          ¬ ((derivedGcd2 p).eval c = 0 ∧ (derivedGcd2 p).eval (star c) = 0)) := by
  refine ⟨?_, ?_⟩
  · rw [finite_zeroSet_iff_forall_not_isDerivedCommonZero hp]
    exact forall₂_congr fun c _ ↦ by rw [ne_eq, eval_derivedGcd4_eq_zero_iff]
  · refine forall₂_congr fun c _ ↦ not_congr ?_
    rw [eval_derivedGcd4_eq_zero_iff, isDerivedCommonZero_iff_eval_and_eval_star,
      eval_derivedGcd2_eq_zero_iff, eval_derivedGcd2_eq_zero_iff, and_assoc]

/-! ### 3. Coprime derived reduction and Algorithm 1' (Theorem 4, Equations `(2.14)` and `(3.3)`) -/

/-- The reduced discriminant polynomial $\tilde{g}(t) = g_1(t)\bar{g}_1(t) + g_2(t)\bar{g}_2(t) \in
\mathbb{C}[X]$ of a pair $(g_1, g_2)$ of complex polynomials. -/
noncomputable def reducedDiscriminant (g₁ g₂ : ℂ[X]) : ℂ[X] :=
  g₁ * conjCoeffPoly g₁ + g₂ * conjCoeffPoly g₂

/-- Defining formula for `reducedDiscriminant`. -/
theorem reducedDiscriminant_def (g₁ g₂ : ℂ[X]) :
    reducedDiscriminant g₁ g₂ = g₁ * conjCoeffPoly g₁ + g₂ * conjCoeffPoly g₂ := (rfl)

@[simp, grind =] theorem eval_reducedDiscriminant (g₁ g₂ : ℂ[X]) (z : ℂ) :
    (reducedDiscriminant g₁ g₂).eval z =
      g₁.eval z * (conjCoeffPoly g₁).eval z + g₂.eval z * (conjCoeffPoly g₂).eval z := by
  simp [reducedDiscriminant_def]

@[simp, grind =] theorem conjCoeffPoly_reducedDiscriminant (g₁ g₂ : ℂ[X]) :
    conjCoeffPoly (reducedDiscriminant g₁ g₂) = reducedDiscriminant g₁ g₂ := by
  rw [reducedDiscriminant_def, map_add, map_mul, map_mul, conjCoeffPoly_conjCoeffPoly,
    conjCoeffPoly_conjCoeffPoly]
  ring

/-- Complex conjugation symmetry of `reducedDiscriminant`. -/
theorem eval_reducedDiscriminant_star (g₁ g₂ : ℂ[X]) (z : ℂ) :
    (reducedDiscriminant g₁ g₂).eval (star z) = star ((reducedDiscriminant g₁ g₂).eval z) := by
  rw [← eval_conjCoeffPoly_star, conjCoeffPoly_reducedDiscriminant]

@[grind =] theorem eval_reducedDiscriminant_star_eq_zero_iff {g₁ g₂ : ℂ[X]} {z : ℂ} :
    (reducedDiscriminant g₁ g₂).eval (star z) = 0 ↔ (reducedDiscriminant g₁ g₂).eval z = 0 := by
  rw [eval_reducedDiscriminant_star, star_eq_zero]

/-- Single-branch closed-form isolated root formula (Theorem 4, Equation `(3.3)`):
$\omega(\eta) = \frac{1}{|g_1(\bar{\eta})|^2 + |g_2(\bar{\eta})|^2} (|g_2(\bar{\eta})|^2 \bar{\eta}
+ |g_1(\bar{\eta})|^2 \eta + 2 g_2(\bar{\eta})\overline{g_1(\bar{\eta})}
(\mathrm{Im}\,\eta)\mathbf{k})$. -/
noncomputable def reducedRootFormula (g₁ g₂ : ℂ[X]) (η : ℂ) : ℍ[ℝ] :=
  (‖g₁.eval (star η)‖ ^ 2 + ‖g₂.eval (star η)‖ ^ 2)⁻¹ •
    (ofComplex (‖g₂.eval (star η)‖ ^ 2 * star η + ‖g₁.eval (star η)‖ ^ 2 * η) +
      ofComplex (2 * g₂.eval (star η) * star (g₁.eval (star η)) * (η.im : ℂ)) * quatK)

/-- Defining formula for `reducedRootFormula`. -/
theorem reducedRootFormula_def (g₁ g₂ : ℂ[X]) (η : ℂ) :
    reducedRootFormula g₁ g₂ η =
      (‖g₁.eval (star η)‖ ^ 2 + ‖g₂.eval (star η)‖ ^ 2)⁻¹ •
        (ofComplex (‖g₂.eval (star η)‖ ^ 2 * star η + ‖g₁.eval (star η)‖ ^ 2 * η) +
          ofComplex (2 * g₂.eval (star η) * star (g₁.eval (star η)) * (η.im : ℂ)) * quatK) := (rfl)

/-- **Real-variable decomposition equivalence**: $p(t) = g(t)(g_1(t) + g_2(t)\mathbf{j})$ holds for
all real $t \in \mathbb{R}$ if and only if $f_1 = g g_1$ and $f_2 = g g_2$ in $\mathbb{C}[X]$. -/
theorem forall_eval_coe_real_eq_mul_iff_derived {p : ℍ[ℝ][X]} {g g₁ g₂ : ℂ[X]} :
    (∀ t : ℝ, p.eval (t : ℍ[ℝ]) =
      ofComplex (g.eval (t : ℂ)) *
        (ofComplex (g₁.eval (t : ℂ)) + ofComplex (g₂.eval (t : ℂ)) * quatJ)) ↔
      derivedFst p = g * g₁ ∧ derivedSnd p = g * g₂ := by
  have hprod : ∀ z u v : ℂ, ofComplex z * (ofComplex u + ofComplex v * quatJ) =
      ofComplex (z * u) + ofComplex (z * v) * quatJ := fun z u v ↦ by
    rw [mul_add, ← map_mul, ← mul_assoc, ← map_mul]
  have hc1 : ∀ u v : ℂ, cFst (ofComplex u + ofComplex v * quatJ) = u := fun u v ↦ by
    apply Complex.ext <;> simp
  have hc2 : ∀ u v : ℂ, cSnd (ofComplex u + ofComplex v * quatJ) = v := fun u v ↦ by
    apply Complex.ext <;> simp
  have hinf : (Set.range fun t : ℝ ↦ (t : ℂ)).Infinite :=
    Set.infinite_range_of_injective Complex.ofReal_injective
  refine ⟨fun h ↦ ?_, fun ⟨hf₁, hf₂⟩ t ↦ ?_⟩
  · have hpt : ∀ t : ℝ, (derivedFst p).eval (t : ℂ) = (g * g₁).eval (t : ℂ) ∧
        (derivedSnd p).eval (t : ℂ) = (g * g₂).eval (t : ℂ) := fun t ↦ by
      have ht := h t; rw [eval_coe_real_eq_derived, hprod] at ht
      exact ⟨by simpa [hc1, Polynomial.eval_mul] using congrArg cFst ht,
        by simpa [hc2, Polynomial.eval_mul] using congrArg cSnd ht⟩
    exact ⟨(derivedFst p).eq_of_infinite_eval_eq (g * g₁)
        (Set.Infinite.mono (by rintro _ ⟨t, rfl⟩; exact (hpt t).1) hinf),
      (derivedSnd p).eq_of_infinite_eval_eq (g * g₂)
        (Set.Infinite.mono (by rintro _ ⟨t, rfl⟩; exact (hpt t).2) hinf)⟩
  · rw [eval_coe_real_eq_derived, hf₁, hf₂, Polynomial.eval_mul, Polynomial.eval_mul, hprod]

/-- Over $\mathbb{C}[X]$, `IsCoprime g₁ g₂` is equivalent to the Euclidean polynomial GCD dividing
$1$. -/
theorem isCoprime_iff_gcd_dvd_one {g₁ g₂ : ℂ[X]} :
    IsCoprime g₁ g₂ ↔ EuclideanDomain.gcd g₁ g₂ ∣ 1 := by
  rw [← EuclideanDomain.gcd_isUnit_iff, isUnit_iff_dvd_one]

/-- Coprime complex polynomials $g_1, g_2 \in \mathbb{C}[X]$ have no common complex root:
$|g_1(z)|^2 + |g_2(z)|^2 \neq 0$ for all $z \in \mathbb{C}$. -/
theorem norm_sq_add_norm_sq_ne_zero_of_isCoprime {g₁ g₂ : ℂ[X]} (hg12 : IsCoprime g₁ g₂) (z : ℂ) :
    ‖g₁.eval z‖ ^ 2 + ‖g₂.eval z‖ ^ 2 ≠ 0 := by
  intro h0
  have h1 : ‖g₁.eval z‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖g₂.eval z‖]) (sq_nonneg _)
  have h2 : ‖g₂.eval z‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖g₁.eval z‖]) (sq_nonneg _)
  rw [sq_eq_zero_iff, norm_eq_zero] at h1 h2
  obtain ⟨a, b, hab⟩ := hg12
  have hev := congrArg (Polynomial.eval z) hab
  simp [h1, h2] at hev

/-- When `IsCoprime g₁ g₂`, `reducedDiscriminant g₁ g₂` has no real roots. -/
theorem eval_reducedDiscriminant_coe_real_ne_zero {g₁ g₂ : ℂ[X]} (hg12 : IsCoprime g₁ g₂)
    (t : ℝ) : (reducedDiscriminant g₁ g₂).eval (t : ℂ) ≠ 0 := by
  rw [eval_reducedDiscriminant, eval_conjCoeffPoly_coe_real, eval_conjCoeffPoly_coe_real,
    Complex.star_def, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ne_eq, Complex.ofReal_eq_zero]
  exact norm_sq_add_norm_sq_ne_zero_of_isCoprime hg12 (t : ℂ)

private lemma im_ne_zero_of_eval_reducedDiscriminant_eq_zero {g₁ g₂ : ℂ[X]}
    (hg12 : IsCoprime g₁ g₂) {z : ℂ} (hz : (reducedDiscriminant g₁ g₂).eval z = 0) :
    z.im ≠ 0 := fun him0 ↦ by
  have hre : (z.re : ℂ) = z := Complex.ext rfl (by simpa using him0.symm)
  exact eval_reducedDiscriminant_coe_real_ne_zero hg12 z.re (hre.symm ▸ hz)

/-- Factorization $\tilde{p} = g \bar{g} \tilde{g}$ of `discriminantPoly p` when $f_1 = g g_1$ and
$f_2 = g g_2$. -/
theorem discriminantPoly_eq_mul_reducedDiscriminant {p : ℍ[ℝ][X]} {g g₁ g₂ : ℂ[X]}
    (hf₁ : derivedFst p = g * g₁) (hf₂ : derivedSnd p = g * g₂) :
    discriminantPoly p = g * conjCoeffPoly g * reducedDiscriminant g₁ g₂ := by
  rw [discriminantPoly_def, derivedFstConj_def, derivedSndConj_def, hf₁, hf₂, map_mul, map_mul,
    reducedDiscriminant_def]
  ring

/-- Cancellation of $|g(\bar{\eta})|^2 > 0$ in `isolatedRootBranch2 p η`: when $f_1 = g g_1$,
$f_2 = g g_2$, and $g(\bar{\eta}) \neq 0$, `isolatedRootBranch2 p η` coincides with
`reducedRootFormula g₁ g₂ η`. -/
theorem isolatedRootBranch2_eq_reducedRootFormula {p : ℍ[ℝ][X]} {g g₁ g₂ : ℂ[X]} {η : ℂ}
    (hf₁ : derivedFst p = g * g₁) (hf₂ : derivedSnd p = g * g₂) (hg : g.eval (star η) ≠ 0) :
    isolatedRootBranch2 p η = reducedRootFormula g₁ g₂ η := by
  let c : ℂ := g.eval (star η)
  let u₁ : ℂ := g₁.eval (star η)
  let u₂ : ℂ := g₂.eval (star η)
  have hc_pos : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hn1 : ‖c * u₁‖ ^ 2 = ‖c‖ ^ 2 * ‖u₁‖ ^ 2 := by rw [norm_mul, mul_pow]
  have hn2 : ‖c * u₂‖ ^ 2 = ‖c‖ ^ 2 * ‖u₂‖ ^ 2 := by rw [norm_mul, mul_pow]
  have hnum1 : ofComplex ((‖c * u₁‖ : ℂ) ^ 2 * η + (‖c * u₂‖ : ℂ) ^ 2 * star η) =
      (‖c‖ ^ 2) • ofComplex ((‖u₂‖ : ℂ) ^ 2 * star η + (‖u₁‖ : ℂ) ^ 2 * η) := by
    have hcast : (‖c * u₁‖ : ℂ) ^ 2 * η + (‖c * u₂‖ : ℂ) ^ 2 * star η =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖u₂‖ : ℂ) ^ 2 * star η + (‖u₁‖ : ℂ) ^ 2 * η) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        hn1, hn2]
      push_cast; ring
    rw [hcast, ← Complex.real_smul, map_smul]
  have hnum2 : ofComplex (2 * (c * u₂) * star (c * u₁) * (η.im : ℂ)) * quatK =
      (‖c‖ ^ 2) • (ofComplex (2 * u₂ * star u₁ * (η.im : ℂ)) * quatK) := by
    have hcast : 2 * (c * u₂) * star (c * u₁) * (η.im : ℂ) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (2 * u₂ * star u₁ * (η.im : ℂ)) := by
      calc 2 * (c * u₂) * star (c * u₁) * (η.im : ℂ)
          = (c * star c) * (2 * u₂ * star u₁ * (η.im : ℂ)) := by rw [star_mul]; ring
        _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (2 * u₂ * star u₁ * (η.im : ℂ)) := by rw [hcc]
    rw [hcast, ← Complex.real_smul, map_smul, smul_mul_assoc]
  rw [isolatedRootBranch2_def, hf₁, hf₂, Polynomial.eval_mul, Polynomial.eval_mul,
    show g.eval (star η) = c from rfl, show g₁.eval (star η) = u₁ from rfl,
    show g₂.eval (star η) = u₂ from rfl, hnum1, hnum2, ← smul_add, hn1, hn2, ← mul_add,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc_pos, mul_one, reducedRootFormula_def]

private lemma isDerivedCommonZero_iff_of_isCoprime {p : ℍ[ℝ][X]} {g g₁ g₂ : ℂ[X]} {η : ℂ}
    (hg12 : IsCoprime g₁ g₂) (hf₁ : derivedFst p = g * g₁) (hf₂ : derivedSnd p = g * g₂) :
    IsDerivedCommonZero p η ↔ g.eval η = 0 ∧ g.eval (star η) = 0 := by
  have hmul : ∀ w : ℂ, (g * g₁).eval w = 0 ∧ (g * g₂).eval w = 0 ↔ g.eval w = 0 := fun w ↦ by
    simp only [Polynomial.eval_mul, mul_eq_zero]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hg1 ↦ h2.elim id fun hg2 ↦
      False.elim (norm_sq_add_norm_sq_ne_zero_of_isCoprime hg12 w (by simp [hg1, hg2])),
      fun hg0 ↦ ⟨Or.inl hg0, Or.inl hg0⟩⟩
  rw [isDerivedCommonZero_iff_eval_and_eval_star, hf₁, hf₂]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨(hmul η).mp ⟨h1, h2⟩, (hmul (star η)).mp ⟨h3, h4⟩⟩,
    fun ⟨ha, hb⟩ ↦ ⟨((hmul η).mpr ha).1, ((hmul η).mpr ha).2,
      ((hmul (star η)).mpr hb).1, ((hmul (star η)).mpr hb).2⟩⟩

/-- When `IsCoprime g₁ g₂`, $f_1 = g g_1$, $f_2 = g g_2$, $\tilde{p}(\eta) = 0$, and
$g(\bar{\eta}) \neq 0$, the two-branch `isolatedRootFormula p η` simplifies unconditionally to
`reducedRootFormula g₁ g₂ η`. -/
theorem isolatedRootFormula_eq_reducedRootFormula {p : ℍ[ℝ][X]} {g g₁ g₂ : ℂ[X]} {η : ℂ}
    (hg12 : IsCoprime g₁ g₂) (hf₁ : derivedFst p = g * g₁) (hf₂ : derivedSnd p = g * g₂)
    (hroot : (discriminantPoly p).eval η = 0) (hg : g.eval (star η) ≠ 0) :
    isolatedRootFormula p η = reducedRootFormula g₁ g₂ η := by
  have hnot : ¬ IsDerivedCommonZero p η := by
    rw [isDerivedCommonZero_iff_of_isCoprime hg12 hf₁ hf₂]; exact fun h ↦ hg h.2
  have h2 : ‖(derivedFst p).eval (star η)‖ ^ 2 + ‖(derivedSnd p).eval (star η)‖ ^ 2 ≠ 0 := by
    rw [hf₁, hf₂, Polynomial.eval_mul, Polynomial.eval_mul, norm_mul, norm_mul, mul_pow, mul_pow,
      ← mul_add]
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))
      (norm_sq_add_norm_sq_ne_zero_of_isCoprime hg12 (star η))
  by_cases h1 : ‖(derivedFst p).eval η‖ ^ 2 + ‖(derivedSnd p).eval η‖ ^ 2 ≠ 0
  · rw [isolatedRootFormula_of_ne_zero h1,
      isolatedRootBranch1_eq_isolatedRootBranch2 hroot hnot h1 h2,
      isolatedRootBranch2_eq_reducedRootFormula hf₁ hf₂ hg]
  · rw [isolatedRootFormula_of_eq_zero (not_ne_iff.mp h1),
      isolatedRootBranch2_eq_reducedRootFormula hf₁ hf₂ hg]

/-- When `IsCoprime g₁ g₂`, $f_1 = g g_1$, $f_2 = g g_2$, $\tilde{p}(\eta) = 0$, and
$g(\bar{\eta}) \neq 0$, `reducedRootFormula g₁ g₂ η` lies in $[\eta]$ and is a root of $p$. -/
theorem reducedRootFormula_mem_conjClass_and_eval_eq_zero {p : ℍ[ℝ][X]} {g g₁ g₂ : ℂ[X]} {η : ℂ}
    (hg12 : IsCoprime g₁ g₂) (hf₁ : derivedFst p = g * g₁) (hf₂ : derivedSnd p = g * g₂)
    (hroot : (discriminantPoly p).eval η = 0) (hg : g.eval (star η) ≠ 0) :
    reducedRootFormula g₁ g₂ η ∈ conjClass (ofComplex η) ∧
      p.eval (reducedRootFormula g₁ g₂ η) = 0 := by
  have hnot : ¬ IsDerivedCommonZero p η := by
    rw [isDerivedCommonZero_iff_of_isCoprime hg12 hf₁ hf₂]; exact fun h ↦ hg h.2
  rw [← isolatedRootFormula_eq_reducedRootFormula hg12 hf₁ hf₂ hroot hg]
  exact isolatedRootFormula_mem_conjClass_and_eval_eq_zero hroot hnot

/-- Complex conjugation invariance of `reducedRootFormula g₁ g₂` at roots of
`reducedDiscriminant g₁ g₂` when `IsCoprime g₁ g₂`. -/
theorem reducedRootFormula_star {g₁ g₂ : ℂ[X]} {η : ℂ} (hg12 : IsCoprime g₁ g₂)
    (hroot : (reducedDiscriminant g₁ g₂).eval η = 0) :
    reducedRootFormula g₁ g₂ (star η) = reducedRootFormula g₁ g₂ η := by
  let p₀ : ℍ[ℝ][X] :=
    g₁.map (↑ofComplex : ℂ →+* ℍ[ℝ]) + g₂.map (↑ofComplex : ℂ →+* ℍ[ℝ]) * Polynomial.C quatJ
  have hc1 : derivedFst (g₂.map (↑ofComplex : ℂ →+* ℍ[ℝ]) * Polynomial.C quatJ) = 0 := by
    ext k; rw [coeff_derivedFst, Polynomial.coeff_mul_C, Polynomial.coeff_map]
    apply Complex.ext <;> simp
  have hc2 : derivedSnd (g₂.map (↑ofComplex : ℂ →+* ℍ[ℝ]) * Polynomial.C quatJ) = g₂ := by
    ext k; rw [coeff_derivedSnd, Polynomial.coeff_mul_C, Polynomial.coeff_map]
    apply Complex.ext <;> simp
  have hf₁ : derivedFst p₀ = 1 * g₁ := by
    dsimp only [p₀]; rw [derivedFst_add, derivedFst_map_ofComplex, hc1, add_zero, one_mul]
  have hf₂ : derivedSnd p₀ = 1 * g₂ := by
    dsimp only [p₀]; rw [derivedSnd_add, derivedSnd_map_ofComplex, hc2, zero_add, one_mul]
  have hdisc : discriminantPoly p₀ = reducedDiscriminant g₁ g₂ := by
    rw [discriminantPoly_eq_mul_reducedDiscriminant hf₁ hf₂, map_one, mul_one, one_mul]
  have hroot0 : (discriminantPoly p₀).eval η = 0 := hdisc ▸ hroot
  have hroots0 : (discriminantPoly p₀).eval (star η) = 0 :=
    eval_discriminantPoly_star_eq_zero_iff.mpr hroot0
  have hnot0 : ¬ IsDerivedCommonZero p₀ η := by
    rw [isDerivedCommonZero_iff_of_isCoprime hg12 hf₁ hf₂]; simp
  rw [← isolatedRootFormula_eq_reducedRootFormula hg12 hf₁ hf₂ hroots0 (by simp),
    ← isolatedRootFormula_eq_reducedRootFormula hg12 hf₁ hf₂ hroot0 (by simp),
    isolatedRootFormula_star hroot0 hnot0]

/-- **Existence of a coprime derived decomposition**: every nonzero simple quaternionic polynomial
$p \in \mathbb{H}[X]$ decomposes as $f_1 = g g_1$, $f_2 = g g_2$ with $g = \mathrm{derivedGcd2}\;p
\neq 0$ and `IsCoprime g₁ g₂`. -/
theorem exists_coprime_derived_decomposition {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    ∃ g g₁ g₂ : ℂ[X], g ≠ 0 ∧ IsCoprime g₁ g₂ ∧ derivedFst p = g * g₁ ∧ derivedSnd p = g * g₂ ∧
      ∀ t : ℝ, p.eval (t : ℍ[ℝ]) =
        ofComplex (g.eval (t : ℂ)) *
          (ofComplex (g₁.eval (t : ℂ)) + ofComplex (g₂.eval (t : ℂ)) * quatJ) := by
  let g : ℂ[X] := derivedGcd2 p
  have hg_ne : g ≠ 0 := derivedGcd2_ne_zero hp
  obtain ⟨g₁, hf₁⟩ := EuclideanDomain.gcd_dvd_left (derivedFst p) (derivedSnd p)
  obtain ⟨g₂, hf₂⟩ := EuclideanDomain.gcd_dvd_right (derivedFst p) (derivedSnd p)
  rw [← derivedGcd2_def] at hf₁ hf₂
  have hbez := EuclideanDomain.gcd_eq_gcd_ab (derivedFst p) (derivedSnd p)
  rw [← derivedGcd2_def] at hbez
  have hcop : IsCoprime g₁ g₂ := by
    refine ⟨EuclideanDomain.gcdA (derivedFst p) (derivedSnd p),
      EuclideanDomain.gcdB (derivedFst p) (derivedSnd p), mul_left_cancel₀ hg_ne ?_⟩
    calc g * (EuclideanDomain.gcdA (derivedFst p) (derivedSnd p) * g₁ +
            EuclideanDomain.gcdB (derivedFst p) (derivedSnd p) * g₂)
        = (g * g₁) * EuclideanDomain.gcdA (derivedFst p) (derivedSnd p) +
            (g * g₂) * EuclideanDomain.gcdB (derivedFst p) (derivedSnd p) := by ring
      _ = g * 1 := by rw [← hf₁, ← hf₂, ← hbez, mul_one]
  exact ⟨g, g₁, g₂, hg_ne, hcop, hf₁, hf₂,
    forall_eval_coe_real_eq_mul_iff_derived.mpr ⟨hf₁, hf₂⟩⟩

/-- **Canonical isolated zero set under coprime derived reduction**: for $p \neq 0$ with
`IsCoprime g₁ g₂`, $f_1 = g g_1$, and $f_2 = g g_2$, `isolatedZeroSet p` is the union of the real
roots of $g$, the images under `reducedRootFormula g₁ g₂` of unpaired nonreal roots of $g$, and
the images under `reducedRootFormula g₁ g₂` of upper-half-plane roots of
`reducedDiscriminant g₁ g₂` where neither $\eta$ nor $\bar{\eta}$ is a root of $g$. -/
theorem theorem4_isolatedZeroSet_canonical {p : ℍ[ℝ][X]} (hp : p ≠ 0) {g g₁ g₂ : ℂ[X]}
    (hg12 : IsCoprime g₁ g₂) (hf₁ : derivedFst p = g * g₁) (hf₂ : derivedSnd p = g * g₂) :
    isolatedZeroSet p =
      ((fun r : ℝ ↦ (r : ℍ[ℝ])) '' {r : ℝ | g.eval (r : ℂ) = 0}) ∪
        (reducedRootFormula g₁ g₂ ''
          {η : ℂ | η.im ≠ 0 ∧ g.eval η = 0 ∧ g.eval (star η) ≠ 0}) ∪
        (reducedRootFormula g₁ g₂ ''
          {η : ℂ | 0 < η.im ∧ (reducedDiscriminant g₁ g₂).eval η = 0 ∧
            g.eval η ≠ 0 ∧ g.eval (star η) ≠ 0}) := by
  have hdisc := discriminantPoly_eq_mul_reducedDiscriminant hf₁ hf₂
  have hdisc_zero : ∀ z : ℂ, (discriminantPoly p).eval z = 0 ↔
      g.eval z = 0 ∨ g.eval (star z) = 0 ∨ (reducedDiscriminant g₁ g₂).eval z = 0 := fun z ↦ by
    rw [hdisc, Polynomial.eval_mul, Polynomial.eval_mul, eval_conjCoeffPoly, mul_assoc,
      mul_eq_zero, mul_eq_zero, star_eq_zero]
  rw [isolatedZeroSet_eq_realRoots_union_isolated hp, Set.union_assoc]
  congr 1
  · ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    refine exists_congr fun r ↦ and_congr_left fun _ ↦ ?_
    rw [← Complex.ofReal_eq_zero, coe_eval_realDiscriminantPoly, hdisc_zero,
      show star (r : ℂ) = (r : ℂ) by simp]
    have hnr := eval_reducedDiscriminant_coe_real_ne_zero hg12 r
    exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim id fun hr ↦ absurd hr hnr, Or.inl⟩
  · ext x; simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    constructor
    · rintro ⟨w, ⟨hwpos, hwroot, hwnot⟩, rfl⟩
      have hnand := mt (isDerivedCommonZero_iff_of_isCoprime hg12 hf₁ hf₂).mpr hwnot
      by_cases hgw : g.eval w = 0
      · have hgsw : g.eval (star w) ≠ 0 := fun hs ↦ hnand ⟨hgw, hs⟩
        exact Or.inl ⟨w, ⟨hwpos.ne', hgw, hgsw⟩,
          (isolatedRootFormula_eq_reducedRootFormula hg12 hf₁ hf₂ hwroot hgsw).symm⟩
      · by_cases hgsw : g.eval (star w) = 0
        · have hss : g.eval (star (star w)) ≠ 0 := by simpa using hgw
          have hroots := eval_discriminantPoly_star_eq_zero_iff.mpr hwroot
          refine Or.inl ⟨star w, ⟨by simp [hwpos.ne'], hgsw, hss⟩, ?_⟩
          rw [← isolatedRootFormula_star hwroot hwnot,
            isolatedRootFormula_eq_reducedRootFormula hg12 hf₁ hf₂ hroots hss]
        · exact Or.inr ⟨w, ⟨hwpos, (((hdisc_zero w).mp hwroot).resolve_left hgw).resolve_left hgsw,
            hgw, hgsw⟩, (isolatedRootFormula_eq_reducedRootFormula hg12 hf₁ hf₂ hwroot hgsw).symm⟩
    · rintro (⟨η, ⟨him, hg0, hgs⟩, rfl⟩ | ⟨η, ⟨hpos, hred, hg_ne, hgs_ne⟩, rfl⟩)
      · have hroot := (hdisc_zero η).mpr (Or.inl hg0)
        have hnot : ¬ IsDerivedCommonZero p η := by
          rw [isDerivedCommonZero_iff_of_isCoprime hg12 hf₁ hf₂]; exact fun h ↦ hgs h.2
        rcases lt_or_gt_of_ne him with hneg | hpos
        · refine ⟨star η, ⟨by simpa using hneg, eval_discriminantPoly_star_eq_zero_iff.mpr hroot,
            by rwa [isDerivedCommonZero_star_iff]⟩, ?_⟩
          rw [isolatedRootFormula_star hroot hnot,
            isolatedRootFormula_eq_reducedRootFormula hg12 hf₁ hf₂ hroot hgs]
        · exact ⟨η, ⟨hpos, hroot, hnot⟩,
            isolatedRootFormula_eq_reducedRootFormula hg12 hf₁ hf₂ hroot hgs⟩
      · have hroot := (hdisc_zero η).mpr (Or.inr (Or.inr hred))
        have hnot : ¬ IsDerivedCommonZero p η := by
          rw [isDerivedCommonZero_iff_of_isCoprime hg12 hf₁ hf₂]; exact fun h ↦ hg_ne h.1
        exact ⟨η, ⟨hpos, hroot, hnot⟩,
          isolatedRootFormula_eq_reducedRootFormula hg12 hf₁ hf₂ hroot hgs_ne⟩

/-- **Canonical spherical zero set under coprime derived reduction**: for $p \neq 0$ with
`IsCoprime g₁ g₂`, $f_1 = g g_1$, and $f_2 = g g_2$, `sphericalZeroSet p` is the union of $[\zeta]$
over upper-half-plane roots $\zeta$ satisfying $g(\zeta) = g(\bar{\zeta}) = 0$. -/
theorem theorem4_sphericalZeroSet_canonical {p : ℍ[ℝ][X]} (hp : p ≠ 0) {g g₁ g₂ : ℂ[X]}
    (hg12 : IsCoprime g₁ g₂) (hf₁ : derivedFst p = g * g₁) (hf₂ : derivedSnd p = g * g₂) :
    sphericalZeroSet p =
      ⋃ ζ ∈ {ζ : ℂ | 0 < ζ.im ∧ g.eval ζ = 0 ∧ g.eval (star ζ) = 0},
        conjClass (ofComplex ζ) := by
  rw [sphericalZeroSet_eq_iUnion_conjClass hp]
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
    isDerivedCommonZero_iff_of_isCoprime hg12 hf₁ hf₂]

/-- **Canonical choice-free zero-set classification under coprime derived reduction
(Theorem 4, Equation `(2.16)`)**: for $p \neq 0$ with `IsCoprime g₁ g₂`, $f_1 = g g_1$, and
$f_2 = g g_2$, `zeroSet p` decomposes into the real roots of $g$, the `reducedRootFormula` images of
unpaired nonreal roots of $g$, the `reducedRootFormula` images of upper-half-plane roots of
`reducedDiscriminant g₁ g₂` disjoint from $g$'s roots, and the spherical classes $[\zeta]$ of
conjugate-paired nonreal roots of $g$. -/
theorem theorem4_zeroSet_canonical {p : ℍ[ℝ][X]} (hp : p ≠ 0) {g g₁ g₂ : ℂ[X]}
    (hg12 : IsCoprime g₁ g₂) (hf₁ : derivedFst p = g * g₁) (hf₂ : derivedSnd p = g * g₂) :
    zeroSet p =
      ((fun r : ℝ ↦ (r : ℍ[ℝ])) '' {r : ℝ | g.eval (r : ℂ) = 0}) ∪
        (reducedRootFormula g₁ g₂ ''
          {η : ℂ | η.im ≠ 0 ∧ g.eval η = 0 ∧ g.eval (star η) ≠ 0}) ∪
        (reducedRootFormula g₁ g₂ ''
          {η : ℂ | 0 < η.im ∧ (reducedDiscriminant g₁ g₂).eval η = 0 ∧
            g.eval η ≠ 0 ∧ g.eval (star η) ≠ 0}) ∪
        (⋃ ζ ∈ {ζ : ℂ | 0 < ζ.im ∧ g.eval ζ = 0 ∧ g.eval (star ζ) = 0},
          conjClass (ofComplex ζ)) := by
  rw [zeroSet_eq_isolatedZeroSet_union_sphericalZeroSet,
    theorem4_isolatedZeroSet_canonical hp hg12 hf₁ hf₂,
    theorem4_sphericalZeroSet_canonical hp hg12 hf₁ hf₂]

private lemma theorem4_pieces_eq {g g₁ g₂ : ℂ[X]} (hg12 : IsCoprime g₁ g₂)
    {s t k₁ k₂ : ℕ} {ξ : Fin s → ℝ} {lam : Fin t → ℂ} {η₁ : Fin k₁ → ℂ} {η₂ : Fin k₂ → ℂ}
    (hlam_im : ∀ j, (lam j).im ≠ 0) (hη₁_im : ∀ i, (η₁ i).im ≠ 0)
    (hg_roots : {z : ℂ | g.eval z = 0} =
      Set.range (fun i ↦ (ξ i : ℂ)) ∪ Set.range lam ∪ Set.range (fun j ↦ star (lam j)) ∪
        Set.range η₁)
    (hη₁_conj : ∀ i, g.eval (star (η₁ i)) ≠ 0)
    (hgtilde_roots :
      {z : ℂ | (reducedDiscriminant g₁ g₂).eval z = 0 ∧ g.eval z ≠ 0 ∧ g.eval (star z) ≠ 0} =
        Set.range η₂ ∪ Set.range (fun j ↦ star (η₂ j))) :
    ((fun r : ℝ ↦ (r : ℍ[ℝ])) '' {r : ℝ | g.eval (r : ℂ) = 0}) =
        Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∧
      (reducedRootFormula g₁ g₂ '' {η : ℂ | η.im ≠ 0 ∧ g.eval η = 0 ∧ g.eval (star η) ≠ 0}) =
        Set.range (fun i ↦ reducedRootFormula g₁ g₂ (η₁ i)) ∧
      (reducedRootFormula g₁ g₂ ''
          {η : ℂ | 0 < η.im ∧ (reducedDiscriminant g₁ g₂).eval η = 0 ∧
            g.eval η ≠ 0 ∧ g.eval (star η) ≠ 0}) =
        Set.range (fun j ↦ reducedRootFormula g₁ g₂ (η₂ j)) ∧
      (⋃ ζ ∈ {ζ : ℂ | 0 < ζ.im ∧ g.eval ζ = 0 ∧ g.eval (star ζ) = 0},
          conjClass (ofComplex ζ)) =
        ⋃ j, conjClass (ofComplex (lam j)) := by
  have hmem_g : ∀ z : ℂ, g.eval z = 0 ↔
      (∃ i, (ξ i : ℂ) = z) ∨ (∃ j, lam j = z) ∨ (∃ j, star (lam j) = z) ∨ (∃ i, η₁ i = z) :=
    fun z ↦ by
      simpa only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, or_assoc] using
        Set.ext_iff.mp hg_roots z
  have hmem_gt : ∀ z : ℂ,
      ((reducedDiscriminant g₁ g₂).eval z = 0 ∧ g.eval z ≠ 0 ∧ g.eval (star z) ≠ 0) ↔
        (∃ j, η₂ j = z) ∨ (∃ j, star (η₂ j) = z) := fun z ↦ by
    simpa only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range] using
      Set.ext_iff.mp hgtilde_roots z
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨fun ⟨r, hr, hrx⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨ξ i, (hmem_g _).mpr (Or.inl ⟨i, rfl⟩), hi⟩⟩
    rcases (hmem_g (r : ℂ)).mp hr with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨i, hi⟩
    · exact ⟨i, Complex.ofReal_injective hi ▸ hrx⟩
    · exact absurd (by simpa using congrArg Complex.im hj) (hlam_im j)
    · exact absurd (by simpa using congrArg Complex.im hj) (hlam_im j)
    · exact absurd (by simpa using congrArg Complex.im hi) (hη₁_im i)
  · ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨fun ⟨z, ⟨hzim, hgz, hgsz⟩, hzx⟩ ↦ ?_, fun ⟨i, hi⟩ ↦
      ⟨η₁ i, ⟨hη₁_im i, (hmem_g _).mpr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))), hη₁_conj i⟩, hi⟩⟩
    rcases (hmem_g z).mp hgz with ⟨i, hi⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact absurd (by simpa using (congrArg Complex.im hi).symm) hzim
    · exact absurd ((hmem_g _).mpr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))) hgsz
    · rw [star_star] at hgsz
      exact absurd ((hmem_g _).mpr (Or.inr (Or.inl ⟨j, rfl⟩))) hgsz
    · exact ⟨i, hzx⟩
  · ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨z, ⟨_, hred, hgz, hgsz⟩, rfl⟩
      rcases (hmem_gt z).mp ⟨hred, hgz, hgsz⟩ with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨j, rfl⟩
      · exact ⟨j, (reducedRootFormula_star hg12 ((hmem_gt (η₂ j)).mpr (Or.inl ⟨j, rfl⟩)).1).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨hred, hgj, hgsj⟩ := (hmem_gt (η₂ j)).mpr (Or.inl ⟨j, rfl⟩)
      rcases lt_or_gt_of_ne (im_ne_zero_of_eval_reducedDiscriminant_eq_zero hg12 hred) with
        hneg | hpos
      · exact ⟨star (η₂ j), ⟨by simpa using hneg, eval_reducedDiscriminant_star_eq_zero_iff.mpr
          hred, hgsj, by simpa using hgj⟩, reducedRootFormula_star hg12 hred⟩
      · exact ⟨η₂ j, ⟨hpos, hred, hgj, hgsj⟩, rfl⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨ζ, ⟨hpos, hg0, hgs0⟩, hxζ⟩
      rcases (hmem_g ζ).mp hg0 with ⟨i, hi⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩
      · exact absurd (by simpa using (congrArg Complex.im hi).symm) hpos.ne'
      · exact ⟨j, hxζ⟩
      · exact ⟨j, by rwa [← conjClass_ofComplex_star]⟩
      · exact absurd hgs0 (hη₁_conj i)
    · rintro ⟨j, hxj⟩
      have hg1 := (hmem_g (lam j)).mpr (Or.inr (Or.inl ⟨j, rfl⟩))
      have hg2 := (hmem_g (star (lam j))).mpr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))
      rcases lt_or_gt_of_ne (hlam_im j) with hneg | hpos
      · exact ⟨star (lam j), ⟨by simpa using hneg, hg2, by simpa using hg1⟩,
          by rwa [conjClass_ofComplex_star]⟩
      · exact ⟨lam j, ⟨hpos, hg1, hg2⟩, hxj⟩

/-- **Simplified zero-set classification via coprime reduction (indexed form, Theorem 4,
Equations `(2.14)`–`(2.16)` and `(3.3)`)**: given $p \neq 0$, `IsCoprime g₁ g₂`,
and $p(t) = g(t)(g_1(t) + g_2(t)\mathbf{j})$ for all $t \in \mathbb{R}$, with the roots of $g$
partitioned into real $\xi_i$, conjugate nonreal pairs $\lambda_j, \bar{\lambda}_j$, and unpaired
nonreal $\eta_{1,i}$, and the remaining roots of $\tilde{g}$ outside $g$'s root set given by
conjugate pairs $\eta_{2,j}, \bar{\eta}_{2,j}$, the zero set of $p$ is
$\{\xi_i\} \cup \{\omega(\eta_{1,i})\} \cup \{\omega(\eta_{2,j})\} \cup \bigcup_j [\lambda_j]$. -/
theorem theorem4_zeroSet {p : ℍ[ℝ][X]} (hp : p ≠ 0) {g g₁ g₂ : ℂ[X]} (hg12 : IsCoprime g₁ g₂)
    (hdecomp : ∀ t : ℝ, p.eval (t : ℍ[ℝ]) =
      ofComplex (g.eval (t : ℂ)) *
        (ofComplex (g₁.eval (t : ℂ)) + ofComplex (g₂.eval (t : ℂ)) * quatJ))
    {s t k₁ k₂ : ℕ} {ξ : Fin s → ℝ} {lam : Fin t → ℂ} {η₁ : Fin k₁ → ℂ} {η₂ : Fin k₂ → ℂ}
    (hlam_im : ∀ j, (lam j).im ≠ 0) (hη₁_im : ∀ i, (η₁ i).im ≠ 0)
    (hg_roots : {z : ℂ | g.eval z = 0} =
      Set.range (fun i ↦ (ξ i : ℂ)) ∪ Set.range lam ∪ Set.range (fun j ↦ star (lam j)) ∪
        Set.range η₁)
    (hη₁_conj : ∀ i, g.eval (star (η₁ i)) ≠ 0)
    (hgtilde_roots :
      {z : ℂ | (reducedDiscriminant g₁ g₂).eval z = 0 ∧ g.eval z ≠ 0 ∧ g.eval (star z) ≠ 0} =
        Set.range η₂ ∪ Set.range (fun j ↦ star (η₂ j))) :
    zeroSet p =
      Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∪
        Set.range (fun i ↦ reducedRootFormula g₁ g₂ (η₁ i)) ∪
        Set.range (fun j ↦ reducedRootFormula g₁ g₂ (η₂ j)) ∪
        ⋃ j, conjClass (ofComplex (lam j)) := by
  obtain ⟨hf₁, hf₂⟩ := forall_eval_coe_real_eq_mul_iff_derived.mp hdecomp
  obtain ⟨hR, hI₁, hI₂, hS⟩ :=
    theorem4_pieces_eq hg12 hlam_im hη₁_im hg_roots hη₁_conj hgtilde_roots
  rw [theorem4_zeroSet_canonical hp hg12 hf₁ hf₂, hR, hI₁, hI₂, hS]

/-- **Pairwise disjointness and isolated/spherical split in the coprime-reduced classification
(Theorem 4, Equations `(2.16)` and `(3.4)`)**. -/
theorem theorem4_disjoint_and_isolatedAndSphericalZeroSet {p : ℍ[ℝ][X]} (hp : p ≠ 0)
    {g g₁ g₂ : ℂ[X]} (hg12 : IsCoprime g₁ g₂)
    (hdecomp : ∀ t : ℝ, p.eval (t : ℍ[ℝ]) =
      ofComplex (g.eval (t : ℂ)) *
        (ofComplex (g₁.eval (t : ℂ)) + ofComplex (g₂.eval (t : ℂ)) * quatJ))
    {s t k₁ k₂ : ℕ} {ξ : Fin s → ℝ} {lam : Fin t → ℂ} {η₁ : Fin k₁ → ℂ} {η₂ : Fin k₂ → ℂ}
    (hlam_im : ∀ j, (lam j).im ≠ 0) (hη₁_im : ∀ i, (η₁ i).im ≠ 0)
    (hg_roots : {z : ℂ | g.eval z = 0} =
      Set.range (fun i ↦ (ξ i : ℂ)) ∪ Set.range lam ∪ Set.range (fun j ↦ star (lam j)) ∪
        Set.range η₁)
    (hη₁_conj : ∀ i, g.eval (star (η₁ i)) ≠ 0)
    (hgtilde_roots :
      {z : ℂ | (reducedDiscriminant g₁ g₂).eval z = 0 ∧ g.eval z ≠ 0 ∧ g.eval (star z) ≠ 0} =
        Set.range η₂ ∪ Set.range (fun j ↦ star (η₂ j))) :
    let Rset : Set ℍ[ℝ] := Set.range (fun i ↦ (ξ i : ℍ[ℝ]))
    let I₁set : Set ℍ[ℝ] := Set.range (fun i ↦ reducedRootFormula g₁ g₂ (η₁ i))
    let I₂set : Set ℍ[ℝ] := Set.range (fun j ↦ reducedRootFormula g₁ g₂ (η₂ j))
    let Sset : Set ℍ[ℝ] := ⋃ j, conjClass (ofComplex (lam j))
    isolatedZeroSet p = Rset ∪ I₁set ∪ I₂set ∧
      sphericalZeroSet p = Sset ∧
      Disjoint Rset I₁set ∧ Disjoint Rset I₂set ∧ Disjoint Rset Sset ∧
      Disjoint I₁set I₂set ∧ Disjoint I₁set Sset ∧ Disjoint I₂set Sset := by
  intro Rset I₁set I₂set Sset
  obtain ⟨hf₁, hf₂⟩ := forall_eval_coe_real_eq_mul_iff_derived.mp hdecomp
  obtain ⟨hR, hI₁, hI₂, hS⟩ :=
    theorem4_pieces_eq hg12 hlam_im hη₁_im hg_roots hη₁_conj hgtilde_roots
  have hiso : isolatedZeroSet p = Rset ∪ I₁set ∪ I₂set := by
    rw [theorem4_isolatedZeroSet_canonical hp hg12 hf₁ hf₂, hR, hI₁, hI₂]
  have hsph : sphericalZeroSet p = Sset := by
    rw [theorem4_sphericalZeroSet_canonical hp hg12 hf₁ hf₂, hS]
  have hdisc := discriminantPoly_eq_mul_reducedDiscriminant hf₁ hf₂
  have hmem_I₁ : ∀ i : Fin k₁,
      reducedRootFormula g₁ g₂ (η₁ i) ∈ conjClass (ofComplex (η₁ i)) ∧
        g.eval (η₁ i) = 0 ∧ g.eval (star (η₁ i)) ≠ 0 := fun i ↦ by
    have hg0 : g.eval (η₁ i) = 0 := (Set.ext_iff.mp hg_roots (η₁ i)).mpr (Or.inr ⟨i, rfl⟩)
    have hroot : (discriminantPoly p).eval (η₁ i) = 0 := by
      rw [hdisc, Polynomial.eval_mul, Polynomial.eval_mul, hg0, zero_mul, zero_mul]
    have hnot : ¬ IsDerivedCommonZero p (η₁ i) := by
      rw [isDerivedCommonZero_iff_of_isCoprime hg12 hf₁ hf₂]; exact fun h ↦ hη₁_conj i h.2
    rw [← isolatedRootFormula_eq_reducedRootFormula hg12 hf₁ hf₂ hroot (hη₁_conj i)]
    exact ⟨(isolatedRootFormula_mem_conjClass_and_eval_eq_zero hroot hnot).1, hg0, hη₁_conj i⟩
  have hmem_I₂ : ∀ j : Fin k₂,
      reducedRootFormula g₁ g₂ (η₂ j) ∈ conjClass (ofComplex (η₂ j)) ∧
        (η₂ j).im ≠ 0 ∧ g.eval (η₂ j) ≠ 0 ∧ g.eval (star (η₂ j)) ≠ 0 := fun j ↦ by
    obtain ⟨hred, hgj, hgsj⟩ := (Set.ext_iff.mp hgtilde_roots (η₂ j)).mpr (Or.inl ⟨j, rfl⟩)
    have hroot : (discriminantPoly p).eval (η₂ j) = 0 := by
      rw [hdisc, Polynomial.eval_mul, hred, mul_zero]
    have hnot : ¬ IsDerivedCommonZero p (η₂ j) := by
      rw [isDerivedCommonZero_iff_of_isCoprime hg12 hf₁ hf₂]; exact fun h ↦ hgj h.1
    rw [← isolatedRootFormula_eq_reducedRootFormula hg12 hf₁ hf₂ hroot hgsj]
    exact ⟨(isolatedRootFormula_mem_conjClass_and_eval_eq_zero hroot hnot).1,
      im_ne_zero_of_eval_reducedDiscriminant_eq_zero hg12 hred, hgj, hgsj⟩
  have hdisj_IS := disjoint_isolatedZeroSet_sphericalZeroSet p
  rw [hiso, hsph] at hdisj_IS
  refine ⟨hiso, hsph,
    Set.disjoint_left.mpr fun x hx hx' ↦ by
      obtain ⟨i, rfl⟩ := hx; obtain ⟨i', hx'⟩ := hx'; dsimp only at hx'
      exact Set.disjoint_left.mp (disjoint_conjClass_ofComplex_range_algebraMap (hη₁_im i'))
        (hx' ▸ (hmem_I₁ i').1) (coe_mem_range_algebraMap (ξ i)),
    Set.disjoint_left.mpr fun x hx hx' ↦ by
      obtain ⟨i, rfl⟩ := hx; obtain ⟨j', hx'⟩ := hx'; dsimp only at hx'
      exact Set.disjoint_left.mp (disjoint_conjClass_ofComplex_range_algebraMap (hmem_I₂ j').2.1)
        (hx' ▸ (hmem_I₂ j').1) (coe_mem_range_algebraMap (ξ i)),
    (Set.disjoint_union_left.mp (Set.disjoint_union_left.mp hdisj_IS).1).1,
    Set.disjoint_left.mpr fun x hxi hxj ↦ ?_,
    (Set.disjoint_union_left.mp (Set.disjoint_union_left.mp hdisj_IS).1).2,
    (Set.disjoint_union_left.mp hdisj_IS).2⟩
  obtain ⟨i, rfl⟩ := hxi; obtain ⟨j, hxj⟩ := hxj; dsimp only at hxj
  obtain ⟨hm₁, hg0, _⟩ := hmem_I₁ i
  obtain ⟨hm₂, _, hg_ne, hgs_ne⟩ := hmem_I₂ j
  have hnot_disj : ¬ Disjoint (conjClass (ofComplex (η₁ i))) (conjClass (ofComplex (η₂ j))) :=
    fun hd ↦ Set.disjoint_left.mp hd hm₁ (hxj ▸ hm₂)
  by_cases heq : η₁ i = η₂ j
  · exact hg_ne (heq ▸ hg0)
  · by_cases hconj : η₁ i = star (η₂ j)
    · exact hgs_ne (hconj ▸ hg0)
    · exact hnot_disj (disjoint_conjClass_ofComplex heq hconj)

/-- **Normalized constant-term specialization (Theorem 4, Equation `(2.16)`, Algorithm $1'$)**:
when $p \neq 0$ has constant term $p_0 = 0$ or $p_0 = 1$ and
$p(t) = g(t)(g_1(t) + g_2(t)\mathbf{j})$ with `IsCoprime g₁ g₂`, the constant coefficients
satisfy $((g g_1)(0) = 0 \vee (g g_1)(0) = 1)$
and $(g g_2)(0) = 0$, together with the full zero-set decomposition. -/
theorem theorem4_normalized_const {p : ℍ[ℝ][X]} (hp : p ≠ 0)
    (hconst : p.coeff 0 = 0 ∨ p.coeff 0 = 1) {g g₁ g₂ : ℂ[X]} (hg12 : IsCoprime g₁ g₂)
    (hdecomp : ∀ t : ℝ, p.eval (t : ℍ[ℝ]) =
      ofComplex (g.eval (t : ℂ)) *
        (ofComplex (g₁.eval (t : ℂ)) + ofComplex (g₂.eval (t : ℂ)) * quatJ))
    {s t k₁ k₂ : ℕ} {ξ : Fin s → ℝ} {lam : Fin t → ℂ} {η₁ : Fin k₁ → ℂ} {η₂ : Fin k₂ → ℂ}
    (hlam_im : ∀ j, (lam j).im ≠ 0) (hη₁_im : ∀ i, (η₁ i).im ≠ 0)
    (hg_roots : {z : ℂ | g.eval z = 0} =
      Set.range (fun i ↦ (ξ i : ℂ)) ∪ Set.range lam ∪ Set.range (fun j ↦ star (lam j)) ∪
        Set.range η₁)
    (hη₁_conj : ∀ i, g.eval (star (η₁ i)) ≠ 0)
    (hgtilde_roots :
      {z : ℂ | (reducedDiscriminant g₁ g₂).eval z = 0 ∧ g.eval z ≠ 0 ∧ g.eval (star z) ≠ 0} =
        Set.range η₂ ∪ Set.range (fun j ↦ star (η₂ j))) :
    ((g * g₁).coeff 0 = 0 ∨ (g * g₁).coeff 0 = 1) ∧ (g * g₂).coeff 0 = 0 ∧
      zeroSet p =
        Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∪
          Set.range (fun i ↦ reducedRootFormula g₁ g₂ (η₁ i)) ∪
          Set.range (fun j ↦ reducedRootFormula g₁ g₂ (η₂ j)) ∪
          ⋃ j, conjClass (ofComplex (lam j)) := by
  obtain ⟨hf₁, hf₂⟩ := forall_eval_coe_real_eq_mul_iff_derived.mp hdecomp
  exact ⟨hf₁ ▸ hconst.elim (fun h0 ↦ Or.inl (by simp [h0])) (fun h1 ↦ Or.inr (by simp [h1])),
    hf₂ ▸ hconst.elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1]),
    theorem4_zeroSet hp hg12 hdecomp hlam_im hη₁_im hg_roots hη₁_conj hgtilde_roots⟩

/-! ### 4. Upper bound `⌊deg p / 2⌋` on spherical conjugacy classes (Corollary 5) -/

private lemma conjClass_image_sphericalZeroSet_eq {p : ℍ[ℝ][X]} (hp : p ≠ 0)
    {g g₁ g₂ : ℂ[X]} (hg12 : IsCoprime g₁ g₂)
    (hf₁ : derivedFst p = g * g₁) (hf₂ : derivedSnd p = g * g₂) :
    conjClass '' sphericalZeroSet p =
      (fun ζ ↦ conjClass (ofComplex ζ)) ''
        {ζ : ℂ | 0 < ζ.im ∧ g.eval ζ = 0 ∧ g.eval (star ζ) = 0} := by
  have hsph := theorem4_sphericalZeroSet_canonical hp hg12 hf₁ hf₂
  ext C; simp only [Set.mem_image]
  refine ⟨fun ⟨x, hx, hCx⟩ ↦ ?_, fun ⟨ζ, hζ, hCζ⟩ ↦ ⟨ofComplex ζ, ?_, hCζ⟩⟩
  · rw [hsph] at hx; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hx
    obtain ⟨ζ, hζ, hmem⟩ := hx
    exact ⟨ζ, hζ, (conjClass_eq_of_mem hmem).symm.trans hCx⟩
  · rw [hsph]; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨ζ, hζ, self_mem_conjClass _⟩

/-- For every nonzero simple polynomial $p \in \mathbb{H}[X]$, the set
`conjClass '' sphericalZeroSet p` of spherical conjugacy classes is finite. -/
theorem finite_conjClass_image_sphericalZeroSet {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (conjClass '' sphericalZeroSet p).Finite :=
  (finite_conjClass_image_zeroSet hp).subset (Set.image_mono fun _ hz ↦
    mem_zeroSet_iff.mpr (isSphericalZero_iff.mp (mem_sphericalZeroSet_iff.mp hz)).1)

/-- **Spherical conjugacy-class bound (`Set.ncard` form)**: for any nonzero simple quaternionic
polynomial $p \in \mathbb{H}[X]$, the spherical zeros of $p$ are distributed in at most
$\lfloor \deg p / 2 \rfloor$ conjugacy classes. -/
theorem ncard_conjClass_image_sphericalZeroSet_le_div_two {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (conjClass '' sphericalZeroSet p).ncard ≤ p.natDegree / 2 := by
  classical
  obtain ⟨g, g₁, g₂, hg_ne, hg12, hf₁, hf₂, _⟩ := exists_coprime_derived_decomposition hp
  have hg_deg : g.natDegree ≤ p.natDegree := by
    rcases not_and_or.mp (mt derivedFst_eq_zero_and_derivedSnd_eq_zero_iff.mp hp) with hf1 | hf2
    · have hg1 : g₁ ≠ 0 := fun h0 ↦ hf1 (by simp [hf₁, h0])
      exact (Nat.le_add_right _ _).trans
        ((Polynomial.natDegree_mul hg_ne hg1).symm.trans_le (hf₁ ▸ natDegree_derivedFst_le p))
    · have hg2 : g₂ ≠ 0 := fun h0 ↦ hf2 (by simp [hf₂, h0])
      exact (Nat.le_add_right _ _).trans
        ((Polynomial.natDegree_mul hg_ne hg2).symm.trans_le (hf₂ ▸ natDegree_derivedSnd_le p))
  let R : Finset ℂ := g.roots.toFinset
  let U : Finset ℂ := R.filter fun ζ ↦ 0 < ζ.im ∧ g.eval (star ζ) = 0
  let L : Finset ℂ := R.filter fun ζ ↦ ζ.im < 0 ∧ g.eval (star ζ) = 0
  have hU_coe : (↑U : Set ℂ) = {ζ : ℂ | 0 < ζ.im ∧ g.eval ζ = 0 ∧ g.eval (star ζ) = 0} := by
    ext ζ; simp only [U, R, Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def, Set.mem_ofPred_eq]; tauto
  have hdisj : Disjoint U L := Finset.disjoint_left.mpr fun ζ h₁ h₂ ↦
    lt_asymm (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1
  have hcard_eq : U.card = L.card := by
    refine Finset.card_bij (fun ζ _ ↦ star ζ) ?_ (fun _ _ _ _ h ↦ star_injective h) ?_
    · intro ζ hζ; obtain ⟨hζR, hpos, hgs⟩ := Finset.mem_filter.mp hζ
      have hg0 := (Polynomial.mem_roots hg_ne).mp (Multiset.mem_toFinset.mp hζR)
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg_ne).mpr hgs),
        ⟨by simpa using hpos, by simpa using hg0⟩⟩
    · intro w hw; obtain ⟨hwR, hneg, hgs⟩ := Finset.mem_filter.mp hw
      have hg0 := (Polynomial.mem_roots hg_ne).mp (Multiset.mem_toFinset.mp hwR)
      exact ⟨star w, Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg_ne).mpr hgs),
          ⟨by simpa using hneg, by simpa using hg0⟩⟩, star_star w⟩
  have h2U : 2 * U.card ≤ p.natDegree :=
    calc 2 * U.card = U.card + L.card := by omega
      _ = (U ∪ L).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ R.card := Finset.card_le_card
          (Finset.union_subset (Finset.filter_subset _ R) (Finset.filter_subset _ R))
      _ ≤ g.natDegree := (Multiset.toFinset_card_le g.roots).trans (Polynomial.card_roots' g)
      _ ≤ p.natDegree := hg_deg
  rw [conjClass_image_sphericalZeroSet_eq hp hg12 hf₁ hf₂, ← hU_coe]
  exact (Set.ncard_image_le U.finite_toSet).trans
    ((Set.ncard_coe_finset U).le.trans (by omega))

/-- **Spherical conjugacy-class bound (`ENat.card` form)**: for $p \neq 0$,
`ENat.card (conjClass '' sphericalZeroSet p) ≤ (p.natDegree / 2 : ℕ)`. -/
theorem enatCard_conjClass_image_sphericalZeroSet_le_div_two {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    ENat.card (conjClass '' sphericalZeroSet p) ≤ (p.natDegree / 2 : ℕ) := by
  rw [ENat.card_coe_set_eq, ← (finite_conjClass_image_sphericalZeroSet hp).cast_ncard_eq]
  exact Nat.cast_le.mpr (ncard_conjClass_image_sphericalZeroSet_le_div_two hp)

/-! ### 5. Section 6 right-hand simple polynomial duality -/

/-- Right-hand evaluation $\sum_e x^e a_e \in \mathbb{H}$ of a simple quaternionic polynomial
$p = \sum_e a_e X^e \in \mathbb{H}[X]$ with coefficients placed on the right of powers of $x$. -/
noncomputable def evalRight (x : ℍ[ℝ]) (p : ℍ[ℝ][X]) : ℍ[ℝ] :=
  p.sum fun e a ↦ x ^ e * a

/-- Defining formula for `evalRight`. -/
theorem evalRight_def (x : ℍ[ℝ]) (p : ℍ[ℝ][X]) :
    evalRight x p = p.sum fun e a ↦ x ^ e * a := (rfl)

@[simp, grind =] theorem evalRight_zero (x : ℍ[ℝ]) : evalRight x 0 = 0 := by simp [evalRight_def]
@[simp, grind =] theorem evalRight_monomial (x : ℍ[ℝ]) (n : ℕ) (a : ℍ[ℝ]) :
    evalRight x (Polynomial.monomial n a) = x ^ n * a := by simp [evalRight_def]
@[simp, grind =] theorem evalRight_C (x a : ℍ[ℝ]) : evalRight x (Polynomial.C a) = a := by
  rw [← Polynomial.monomial_zero_left, evalRight_monomial, pow_zero, one_mul]
@[simp, grind =] theorem evalRight_one (x : ℍ[ℝ]) : evalRight x 1 = 1 := by
  rw [← Polynomial.C_1, evalRight_C]
@[simp, grind =] theorem evalRight_X (x : ℍ[ℝ]) : evalRight x Polynomial.X = x := by
  rw [← Polynomial.monomial_one_one_eq_X, evalRight_monomial, pow_one, mul_one]
@[simp, grind =] theorem evalRight_X_pow (x : ℍ[ℝ]) (n : ℕ) :
    evalRight x (Polynomial.X ^ n) = x ^ n := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, evalRight_monomial, mul_one]
@[simp, grind =] theorem evalRight_add (x : ℍ[ℝ]) (p₁ p₂ : ℍ[ℝ][X]) :
    evalRight x (p₁ + p₂) = evalRight x p₁ + evalRight x p₂ :=
  Polynomial.sum_add_index p₁ p₂ _ (fun _ ↦ by simp) fun _ _ _ ↦ by rw [mul_add]
@[simp, grind =] theorem evalRight_neg (x : ℍ[ℝ]) (p : ℍ[ℝ][X]) :
    evalRight x (-p) = -evalRight x p :=
  eq_neg_iff_add_eq_zero.mpr (by rw [← evalRight_add, neg_add_cancel, evalRight_zero])
@[simp, grind =] theorem evalRight_sub (x : ℍ[ℝ]) (p₁ p₂ : ℍ[ℝ][X]) :
    evalRight x (p₁ - p₂) = evalRight x p₁ - evalRight x p₂ := by
  rw [sub_eq_add_neg, evalRight_add, evalRight_neg, sub_eq_add_neg]

/-- Right-hand zero set $\{x \in \mathbb{H} \mid \sum_e x^e a_e = 0\}$ of $p \in \mathbb{H}[X]$. -/
def zeroSetRight (p : ℍ[ℝ][X]) : Set ℍ[ℝ] :=
  {x : ℍ[ℝ] | evalRight x p = 0}

/-- Defining formula for `zeroSetRight`. -/
theorem zeroSetRight_def (p : ℍ[ℝ][X]) :
    zeroSetRight p = {x : ℍ[ℝ] | evalRight x p = 0} := (rfl)

@[simp, grind =] theorem mem_zeroSetRight_iff {p : ℍ[ℝ][X]} {x : ℍ[ℝ]} :
    x ∈ zeroSetRight p ↔ evalRight x p = 0 := Iff.rfl

@[simp, grind =] theorem zeroSetRight_zero : zeroSetRight (0 : ℍ[ℝ][X]) = Set.univ := by ext; simp
@[simp, grind =] theorem zeroSetRight_one : zeroSetRight (1 : ℍ[ℝ][X]) = ∅ := by ext; simp

/-- Coefficient-wise quaternionic conjugation $\sum_e a_e X^e \mapsto \sum_e \bar{a}_e X^e$ on
$\mathbb{H}[X]$. -/
noncomputable def conjQuatPoly (p : ℍ[ℝ][X]) : ℍ[ℝ][X] :=
  p.sum fun e a ↦ Polynomial.monomial e (star a)

/-- Defining formula for `conjQuatPoly`. -/
theorem conjQuatPoly_def (p : ℍ[ℝ][X]) :
    conjQuatPoly p = p.sum fun e a ↦ Polynomial.monomial e (star a) := (rfl)

@[simp, grind =] theorem coeff_conjQuatPoly (p : ℍ[ℝ][X]) (k : ℕ) :
    (conjQuatPoly p).coeff k = star (p.coeff k) := by
  rw [conjQuatPoly_def, Polynomial.coeff_sum, Polynomial.sum_def]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [Polynomial.coeff_monomial, hbk])
      (fun h ↦ absurd hk h)]
    simp
  · rw [Finset.sum_eq_zero (fun b hb ↦ by
        simp [Polynomial.coeff_monomial, ne_of_mem_of_not_mem hb hk]),
      Polynomial.notMem_support_iff.mp hk, star_zero]

@[simp, grind =] theorem conjQuatPoly_zero : conjQuatPoly 0 = 0 := by
  ext1; ext1; simp
@[simp, grind =] theorem conjQuatPoly_one : conjQuatPoly 1 = 1 := by
  ext1; ext1 k; by_cases h : k = 0 <;> simp [Polynomial.coeff_one, h]
@[simp, grind =] theorem conjQuatPoly_C (a : ℍ[ℝ]) :
    conjQuatPoly (Polynomial.C a) = Polynomial.C (star a) := by
  ext1; ext1 k; rcases k with _ | k <;> simp
@[simp, grind =] theorem conjQuatPoly_X : conjQuatPoly Polynomial.X = Polynomial.X := by
  ext1; ext1 k; by_cases h : 1 = k <;> simp [Polynomial.coeff_X, h]
@[simp, grind =] theorem conjQuatPoly_monomial (n : ℕ) (a : ℍ[ℝ]) :
    conjQuatPoly (Polynomial.monomial n a) = Polynomial.monomial n (star a) := by
  ext1; ext1 k; by_cases h : n = k <;> simp [Polynomial.coeff_monomial, h]
@[simp, grind =] theorem conjQuatPoly_add (p₁ p₂ : ℍ[ℝ][X]) :
    conjQuatPoly (p₁ + p₂) = conjQuatPoly p₁ + conjQuatPoly p₂ := by
  ext1; ext1; simp
@[simp, grind =] theorem conjQuatPoly_neg (p : ℍ[ℝ][X]) :
    conjQuatPoly (-p) = -conjQuatPoly p := by
  ext1; ext1; simp
@[simp, grind =] theorem conjQuatPoly_sub (p₁ p₂ : ℍ[ℝ][X]) :
    conjQuatPoly (p₁ - p₂) = conjQuatPoly p₁ - conjQuatPoly p₂ := by
  ext1; ext1; simp

@[simp, grind =] theorem conjQuatPoly_conjQuatPoly (p : ℍ[ℝ][X]) :
    conjQuatPoly (conjQuatPoly p) = p := by
  ext1; ext1; simp

@[simp, grind =] theorem conjQuatPoly_eq_zero_iff {p : ℍ[ℝ][X]} :
    conjQuatPoly p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by rw [← conjQuatPoly_conjQuatPoly p, h, conjQuatPoly_zero], fun h ↦ by simp [h]⟩

private lemma natDegree_conjQuatPoly_le (p : ℍ[ℝ][X]) :
    (conjQuatPoly p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_conjQuatPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hk, star_zero]

@[simp, grind =] theorem natDegree_conjQuatPoly (p : ℍ[ℝ][X]) :
    (conjQuatPoly p).natDegree = p.natDegree :=
  le_antisymm (natDegree_conjQuatPoly_le p)
    (by simpa using natDegree_conjQuatPoly_le (conjQuatPoly p))

/-- **Quaternionic conjugation intertwines right and left polynomial evaluation**:
$\overline{\sum_e x^e a_e} = \sum_e \bar{a}_e \bar{x}^e$. -/
theorem star_evalRight (x : ℍ[ℝ]) (p : ℍ[ℝ][X]) :
    star (evalRight x p) = (conjQuatPoly p).eval (star x) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [evalRight_add, star_add, ih₁, ih₂, conjQuatPoly_add, Polynomial.eval_add]
  | monomial n a =>
    rw [evalRight_monomial, conjQuatPoly_monomial, Polynomial.eval_monomial, star_mul, star_pow]

/-- A quaternion $x \in \mathbb{H}$ is a right-hand root of $p = \sum_e a_e X^e$ if and only if
$\bar{x}$ is a left-hand root of `conjQuatPoly p`. -/
@[grind =] theorem evalRight_eq_zero_iff {x : ℍ[ℝ]} {p : ℍ[ℝ][X]} :
    evalRight x p = 0 ↔ (conjQuatPoly p).eval (star x) = 0 := by
  rw [← star_evalRight, star_eq_zero]

/-- **Duality between right-hand and left-hand zero sets**: `zeroSetRight p` is the image under
quaternionic conjugation `star` of `zeroSet (conjQuatPoly p)`. -/
theorem zeroSetRight_eq_star_image_zeroSet (p : ℍ[ℝ][X]) :
    zeroSetRight p = star '' zeroSet (conjQuatPoly p) := by
  ext x
  simp only [mem_zeroSetRight_iff, evalRight_eq_zero_iff, Set.mem_image, mem_zeroSet_iff]
  exact ⟨fun h ↦ ⟨star x, h, star_star x⟩, fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy, star_star]; exact hy⟩

/-- **Algebraic Fundamental Theorem of Algebra for Right-Hand Simple Quaternionic Polynomials**:
every right-hand simple polynomial $x^n q_n + \cdots + x q_1 + q_0$ of degree $n \geq 1$ has a
root in $\mathbb{H}$. -/
theorem exists_evalRight_eq_zero_of_pos_natDegree {p : ℍ[ℝ][X]} (hp : 1 ≤ p.natDegree) :
    ∃ x : ℍ[ℝ], evalRight x p = 0 := by
  have hdeg : 1 ≤ (conjQuatPoly p).natDegree := by rwa [natDegree_conjQuatPoly]
  obtain ⟨y, hy⟩ := exists_eval_eq_zero_of_pos_natDegree hdeg
  exact ⟨star y, evalRight_eq_zero_iff.mpr (by rwa [star_star])⟩

/-- The right-hand zero set `zeroSetRight p` is nonempty whenever $1 \leq \deg p$. -/
theorem zeroSetRight_nonempty_of_pos_natDegree {p : ℍ[ℝ][X]} (hp : 1 ≤ p.natDegree) :
    (zeroSetRight p).Nonempty := by
  obtain ⟨x, hx⟩ := exists_evalRight_eq_zero_of_pos_natDegree hp
  exact ⟨x, mem_zeroSetRight_iff.mpr hx⟩

end Papers.arxiv_1109_2503

end
