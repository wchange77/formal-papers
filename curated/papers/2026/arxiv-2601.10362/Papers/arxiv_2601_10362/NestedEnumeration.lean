module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Vlad-Florin Dragoi,
   "Generalized Weight Structure of Polar Codes: Selected Template Polynomials",
   arXiv:2601.10362 (v1), https://arxiv.org/abs/2601.10362. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10362.Enumeration
public import Papers.arxiv_2601_10362.SymplecticLTA

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nested Rank-$\ell$ Degree-Drop Codeword Enumeration

This module formalizes the nested rank-$\ell$ degree-drop enumeration in Subsection V-B
(Proposition 3, Equation (14)) and Appendix I of
`arXiv:2601.10362v1` on canonical `PaperLib`, `Enumeration`, and `SymplecticLTA` carriers under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Definition of nested rank-$\ell$ degree-drop seeds $(h; S; x_j)$ (`NestedRankLDegDropSeed`)
   and their polynomials $P(X) = h(X) \bigl(\sum_{f \in S} (f/h)(X) + X_j\bigr)$
   (`nestedSeedPoly`, `nestedSeedTail`);
2. Membership in $\mathcal{C}(\mathcal{I})$ and Hamming weight $2^{m - r + 1} = 2d_{\min}$ across
   the entire $\mathrm{LTA}(m, 2)$-orbit;
3. Exact exponent $E(h; S; x_j)$ (`nestedRankLDegDropExp`), truncation-free collision bound
   (`collisionSum_le_sum_relativePartitionWeight`), and reduction to `quadLinearExp`
   (`nestedRankLDegDropExp_eq_head_add_quadLinearExp`);
4. Full proof of Proposition 3 for all $\ell \ge 1$ (`seed.S.Nonempty`): hyperplane and
   head-stabilizer rigidity (`nestedSeedPoly_affine_hyperplane`,
   `head_eq_and_mem_headStabilizer_of_aglFuncRep_nestedSeedPoly`), exact orbit size
   (`card_ltaOrbit_nestedSeedPoly_of_nonempty`), pairwise orbit disjointness
   (`disjoint_ltaOrbit_nestedSeedPoly_of_nonempty`), and exact codeword enumeration
   (`card_nestedRankLDegDropCodewords`, `card_nestedRankLDegDropCodewords_all_nonempty`);
5. Exact $\ell = 0$ orbit size (`card_ltaOrbit_nestedSeedPoly_empty`), counterexamples
   (`nestedRankLDegDrop_ell_zero_orbit_counterexample`, `prop_three_ell_zero_enum_disproof`),
   and non-vacuity and concrete $\ell = 1, 2$ witnesses (`nestedRankLDegDrop_nonvacuity`,
   `card_ltaOrbit_nestedSeedPoly_sample`, `card_ltaOrbit_nestedSeedPoly_ell_two_lowerBound`).

## Main declarations

* `nestedSeedPoly`, `nestedSeedTail`, `NestedRankLDegDropSeed`: nested rank-$\ell$ degree-drop
  seed structure and polynomial $P = h \cdot Q$.
* `nestedSeedPoly_mem_monomialCode`, `hammingNorm_nestedSeedPoly`,
  `ltaAct_nestedSeedPoly_mem_monomialCode`, `hammingNorm_ltaAct_nestedSeedPoly`,
  `hammingNorm_ltaAct_nestedSeedPoly_eq_two_mul_minDist`: code membership and Hamming weight
  $2^{m - r + 1} = 2 d_{\min}$.
* `nestedRankLDegDropExp`, `nestedRankLDegDropEnum`,
  `collisionSum_le_sum_relativePartitionWeight`, `nestedRankLDegDropExp_eq_head_add_quadLinearExp`:
  exponent $E(h; S; x_j)$, truncation-free collision bound, and enumerator sum.
* `card_ltaOrbit_nestedSeedPoly_of_nonempty`, `disjoint_ltaOrbit_nestedSeedPoly_of_nonempty`,
  `allNestedRankLDegDropSeeds`, `allNonemptyNestedRankLDegDropSeeds`, `nestedRankLDegDropCodewords`,
  `card_nestedRankLDegDropCodewords`, `card_nestedRankLDegDropCodewords_all_nonempty`:
  full proof of Proposition 3 for $\ell \ge 1$.
* `card_ltaOrbit_nestedSeedPoly_empty`, `nestedRankLDegDrop_ell_zero_orbit_counterexample`,
  `prop_three_ell_zero_enum_disproof`, `nestedRankLDegDrop_nonvacuity`,
  `card_ltaOrbit_nestedSeedPoly_sample`, `card_ltaOrbit_nestedSeedPoly_ell_two_lowerBound`:
  $\ell = 0$ disproof, non-vacuity, and concrete examples.

## Source correspondence

* Section V-B, Proposition 3 (`\label{prop:nested-rank-l-deg-drop-enum}`, Equation (14)) and
  Appendix I -> `NestedRankLDegDropSeed`, `nestedSeedPoly`, `nestedRankLDegDropExp`,
  `nestedRankLDegDropEnum`, `card_ltaOrbit_nestedSeedPoly_of_nonempty`,
  `disjoint_ltaOrbit_nestedSeedPoly_of_nonempty`, `card_nestedRankLDegDropCodewords`,
  `card_nestedRankLDegDropCodewords_all_nonempty`, `card_ltaOrbit_nestedSeedPoly_empty`,
  `nestedRankLDegDrop_ell_zero_orbit_counterexample`, `prop_three_ell_zero_enum_disproof`.

## Formalization notes

* In Proposition 3 (`\label{prop:nested-rank-l-deg-drop-enum}`, lines 1385–1438), the global
  $\mathrm{LTA}(m, 2)$-orbit size $\lvert\mathrm{LTA}(m, 2) \cdot P\rvert = 2^{E(h; S; x_j)}$,
  pairwise orbit disjointness, and Equation (14) hold unconditionally for all $r \ge 2$ and
  $\ell \ge 1$ (`seed.S.Nonempty`).
* At $\ell = 0$ ($S = \varnothing$), a seed $(h; \varnothing; x_j)$ reduces to the single monomial
  $P = h X_j$ of degree $r - 1$, whose exact global orbit size is
  $2^{(r - 1) + \lvert\lambda_{h X_j}\rvert}$ (`card_ltaOrbit_nestedSeedPoly_empty`) rather than
  $2^{E(h; \varnothing; x_j)}$ (both under the $f_1 \cdots f_\ell = 1$ convention on
  $(\{0\}; \varnothing; x_1)$ and $(\{1\}; \varnothing; x_0)$, and even under the
  head-constrained $\lvert\lambda_h(x_j)\rvert$ convention on $(\{1\}; \varnothing; x_0)$), and
  distinct factorizations share identical orbits
  (`nestedRankLDegDrop_ell_zero_orbit_counterexample`), causing strict overcounting in Eq. (14)
  (`prop_three_ell_zero_enum_disproof`).
-/

public section

namespace Papers.arxiv_2601_10362

open Finset Function InformationTheory TauCeti
open scoped BigOperators

section NestedRankLDegDropEnumeration

private lemma zmod_two_eq_zero_or_one'''' : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
private lemma zmod_two_add_self'''' : ∀ z : ZMod 2, z + z = 0 := by decide
private lemma zmod_two_mul_eq_one_iff'''' : ∀ u v : ZMod 2, u * v = 1 ↔ u = 1 ∧ v = 1 := by decide
private lemma zmod_two_prod_eq_one_iff'''' {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, f i = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, zmod_two_mul_eq_one_iff'''', ih, forall_mem_insert]

private lemma aglFuncRep_lta_mul' {m : ℕ} (σ τ : lowerTriangularAffineSubgroup m)
    (P : (Fin m → ZMod 2) → ZMod 2) :
    aglFuncRep (ZMod 2) m (σ * τ).1 P =
      aglFuncRep (ZMod 2) m σ.1 (aglFuncRep (ZMod 2) m τ.1 P) := by
  ext x; simp only [aglFuncRep_apply, Subgroup.coe_mul, aglActVec_mul]

private lemma aglFuncRep_lta_one' {m : ℕ} (P : (Fin m → ZMod 2) → ZMod 2) :
    aglFuncRep (ZMod 2) m (1 : lowerTriangularAffineSubgroup m).1 P = P := by
  ext x; simp only [aglFuncRep_apply, OneMemClass.coe_one, aglActVec_one]

private lemma aglFuncRep_lta_inv_apply' {m : ℕ} (σ : lowerTriangularAffineSubgroup m)
    (P : (Fin m → ZMod 2) → ZMod 2) :
    aglFuncRep (ZMod 2) m σ⁻¹.1 (aglFuncRep (ZMod 2) m σ.1 P) = P := by
  rw [← aglFuncRep_lta_mul', inv_mul_cancel, aglFuncRep_lta_one']

private lemma monomialToNat_injective' {m : ℕ} :
    Function.Injective (monomialToNat (m := m)) := fun S₁ S₂ h ↦ by
  rw [← natToMonomial_monomialToNat S₁, h, natToMonomial_monomialToNat S₂]

/-! ### 1. Seed polynomials, structure, Hamming weight, and exponent -/

/-- Polynomial $P(X) = h(X) \bigl(\sum_{f \in S} (f/h)(X) + X_j\bigr)$ associated with a
nested rank-$\ell$ degree-drop seed $(h; S; x_j)$. -/
def nestedSeedPoly {m : ℕ} (h : Finset (Fin m)) (S : Finset (Finset (Fin m))) (j : Fin m)
    (x : Fin m → ZMod 2) : ZMod 2 :=
  (∏ i ∈ h, x i) * ((∑ f ∈ S, ∏ i ∈ f \ h, x i) + x j)

theorem nestedSeedPoly_def {m : ℕ} (h : Finset (Fin m)) (S : Finset (Finset (Fin m))) (j : Fin m) :
    nestedSeedPoly h S j =
      fun x : Fin m → ZMod 2 ↦ (∏ i ∈ h, x i) * ((∑ f ∈ S, ∏ i ∈ f \ h, x i) + x j) := by rfl

@[simp, grind =]
theorem nestedSeedPoly_apply {m : ℕ} (h : Finset (Fin m)) (S : Finset (Finset (Fin m)))
    (j : Fin m) (x : Fin m → ZMod 2) :
    nestedSeedPoly h S j x = (∏ i ∈ h, x i) * ((∑ f ∈ S, ∏ i ∈ f \ h, x i) + x j) := by rfl

/-- Unfactored tail kernel $Q(X) = \sum_{f \in S} (f/h)(X) + X_j$ of a nested rank-$\ell$
degree-drop seed $(h; S; x_j)$. -/
def nestedSeedTail {m : ℕ} (h : Finset (Fin m)) (S : Finset (Finset (Fin m))) (j : Fin m)
    (x : Fin m → ZMod 2) : ZMod 2 :=
  (∑ f ∈ S, ∏ i ∈ f \ h, x i) + x j

theorem nestedSeedTail_def {m : ℕ} (h : Finset (Fin m)) (S : Finset (Finset (Fin m))) (j : Fin m) :
    nestedSeedTail h S j =
      fun x : Fin m → ZMod 2 ↦ (∑ f ∈ S, ∏ i ∈ f \ h, x i) + x j := by rfl

@[simp, grind =]
theorem nestedSeedTail_apply {m : ℕ} (h : Finset (Fin m)) (S : Finset (Finset (Fin m)))
    (j : Fin m) (x : Fin m → ZMod 2) :
    nestedSeedTail h S j x = (∑ f ∈ S, ∏ i ∈ f \ h, x i) + x j := by rfl

/-- Every nested seed polynomial factors as `nestedPolyEval h (nestedSeedTail h S j)`. -/
theorem nestedSeedPoly_eq_nestedPolyEval {m : ℕ} (h : Finset (Fin m))
    (S : Finset (Finset (Fin m))) (j : Fin m) :
    nestedSeedPoly h S j = nestedPolyEval h (nestedSeedTail h S j) := by
  ext x; simp [nestedSeedPoly_apply, nestedPolyEval_apply, nestedSeedTail_apply]

/-- When $j \notin h$, `nestedSeedTail h S j` does not depend on variables in $h$. -/
theorem isDisjointFromMonomial_nestedSeedTail {m : ℕ} {h : Finset (Fin m)}
    (S : Finset (Finset (Fin m))) {j : Fin m} (hj : j ∉ h) :
    IsDisjointFromMonomial h (nestedSeedTail h S j) := by
  rw [isDisjointFromMonomial_def]
  intro x y hxy
  simp only [nestedSeedTail_apply]
  congr 1
  · exact sum_congr rfl fun _ _ ↦ prod_congr rfl fun i hi ↦ hxy i (mem_sdiff.mp hi).2
  · exact hxy j hj

/-- A nested rank-$\ell$ degree-drop seed $(h; S; x_j)$ in a monomial code
$\mathcal{C}(\mathcal{I})$ of maximum degree $r$. -/
@[ext]
structure NestedRankLDegDropSeed {m : ℕ} (I : Finset (Finset (Fin m))) (r : ℕ) where
  /-- The head monomial $h$ of degree $r - 2$. -/
  h : Finset (Fin m)
  /-- The set $S \subseteq \mathcal{I}_r$ of $\ell$ degree-$r$ monomials sharing $h$. -/
  S : Finset (Finset (Fin m))
  /-- The linear-tail variable index $j \in \{0, \dots, m - 1\}$. -/
  j : Fin m
  /-- The head $h$ belongs to $\mathcal{I}$. -/
  h_mem : h ∈ I
  /-- The head $h$ has degree $\deg(h) = r - 2$. -/
  h_card : h.card = r - 2
  /-- Every $f \in S$ belongs to $\mathcal{I}$, has degree $r$, and is divisible by $h$. -/
  S_subset : ∀ f ∈ S, f ∈ I ∧ f.card = r ∧ h ⊆ f
  /-- Distinct elements $f_a, f_b \in S$ have greatest common divisor $h$ ($f_a \cap f_b = h$). -/
  S_pairwise_inter : ∀ fa ∈ S, ∀ fb ∈ S, fa ≠ fb → fa ∩ fb = h
  /-- The linear variable $X_j$ is disjoint from $h$. -/
  j_not_mem_h : j ∉ h
  /-- The linear variable $X_j$ is coprime to every quadratic quotient $q_f = f / h$. -/
  j_disjoint_quad : ∀ f ∈ S, j ∉ f \ h
  /-- The resulting polynomial $P(X)$ lies in $\mathcal{C}(\mathcal{I})$. -/
  poly_mem : nestedSeedPoly h S j ∈ monomialCode I

/-- Every nested rank-$\ell$ degree-drop seed polynomial belongs to $\mathcal{C}(\mathcal{I})$. -/
theorem nestedSeedPoly_mem_monomialCode {m r : ℕ} {I : Finset (Finset (Fin m))}
    (seed : NestedRankLDegDropSeed I r) :
    nestedSeedPoly seed.h seed.S seed.j ∈ monomialCode I :=
  seed.poly_mem

/-- Every nested rank-$\ell$ degree-drop seed polynomial ($2 \le r \le m$) has Hamming weight
$\mathrm{wt}(P) = 2^{m - r + 1} = 2d_{\min}$. -/
theorem hammingNorm_nestedSeedPoly {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m)
    {I : Finset (Finset (Fin m))} (seed : NestedRankLDegDropSeed I r) :
    hammingNorm (nestedSeedPoly seed.h seed.S seed.j) = 2 ^ (m - r + 1) := by
  let e := seed.S.equivFin
  let q : Fin seed.S.card → Finset (Fin m) := fun i ↦ (e.symm i).1 \ seed.h
  have h_eq : nestedSeedPoly seed.h seed.S seed.j =
      nestedPolyEval seed.h (rankLDegreeDropEval q {seed.j}) := by
    ext x
    simp only [nestedSeedPoly_apply, nestedPolyEval_apply, rankLDegreeDropEval_apply,
      prod_singleton]
    congr 2; rw [← Finset.sum_coe_sort seed.S, ← Equiv.sum_comp e.symm]
  rw [h_eq]
  refine hammingNorm_nested_rankLDegreeDropEval_deg_two hrm seed.h q {seed.j} seed.h_card
    (fun i ↦ ?_) (card_singleton seed.j) (by omega) ?_ ?_ ?_
    (disjoint_singleton_right.mpr seed.j_not_mem_h)
  · have hsub := seed.S_subset (e.symm i).1 (e.symm i).2
    rw [card_sdiff_of_subset hsub.2.2, hsub.2.1, seed.h_card]; omega
  · intro i₁ i₂ hne; rw [disjoint_left]; intro u hu₁ hu₂
    rcases mem_sdiff.mp hu₁ with ⟨hu_f₁, hu_not_h⟩; rcases mem_sdiff.mp hu₂ with ⟨hu_f₂, _⟩
    have h_f_ne : (e.symm i₁).1 ≠ (e.symm i₂).1 := fun h_eq_f ↦
      hne (e.symm.injective (Subtype.ext h_eq_f))
    exact hu_not_h (seed.S_pairwise_inter (e.symm i₁).1 (e.symm i₁).2 (e.symm i₂).1
      (e.symm i₂).2 h_f_ne ▸ mem_inter.mpr ⟨hu_f₁, hu_f₂⟩)
  · exact fun i ↦ disjoint_singleton_left.mpr (seed.j_disjoint_quad (e.symm i).1 (e.symm i).2)
  · exact fun i ↦ disjoint_sdiff

/-- In a decreasing monomial code $\mathcal{C}(\mathcal{I})$, every element $\sigma \cdot P$ in
the $\mathrm{LTA}(m, 2)$-orbit of a nested rank-$\ell$ degree-drop seed belongs to
$\mathcal{C}(\mathcal{I})$. -/
theorem ltaAct_nestedSeedPoly_mem_monomialCode {m r : ℕ} {I : Finset (Finset (Fin m))}
    (hI : IsDecreasingMonomialSet I) (seed : NestedRankLDegDropSeed I r)
    (σ : lowerTriangularAffineSubgroup m) :
    aglFuncRep (ZMod 2) m σ.1 (nestedSeedPoly seed.h seed.S seed.j) ∈ monomialCode I :=
  ltaAct_mem_monomialCode hI σ seed.poly_mem

/-- Every element $\sigma \cdot P$ in the $\mathrm{LTA}(m, 2)$-orbit of a nested rank-$\ell$
degree-drop seed ($2 \le r \le m$) has Hamming weight $\mathrm{wt}(\sigma \cdot P) =
2^{m - r + 1}$. -/
theorem hammingNorm_ltaAct_nestedSeedPoly {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m)
    {I : Finset (Finset (Fin m))} (seed : NestedRankLDegDropSeed I r)
    (σ : lowerTriangularAffineSubgroup m) :
    hammingNorm (aglFuncRep (ZMod 2) m σ.1 (nestedSeedPoly seed.h seed.S seed.j)) =
      2 ^ (m - r + 1) := by
  rw [hammingNorm_aglFuncRep_lta]; exact hammingNorm_nestedSeedPoly hr hrm seed

/-- In any nonempty monomial code $\mathcal{C}(\mathcal{I})$ of maximum degree $r \ge 2$, every
orbit element $\sigma \cdot P$ has Hamming weight $2 \, d_{\min}(\mathcal{C}(\mathcal{I}))$. -/
theorem hammingNorm_ltaAct_nestedSeedPoly_eq_two_mul_minDist {m r : ℕ} (hr : 2 ≤ r)
    {I : Finset (Finset (Fin m))} (hI : I.Nonempty) (hmax : maxMonomialDeg I = r)
    (seed : NestedRankLDegDropSeed I r) (σ : lowerTriangularAffineSubgroup m) :
    hammingNorm (aglFuncRep (ZMod 2) m σ.1 (nestedSeedPoly seed.h seed.S seed.j)) =
      2 * Set.hammingMinDist (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)) := by
  have hrm : r ≤ m := by
    rw [← hmax, maxMonomialDeg_def]
    exact Finset.sup_le fun f _ ↦ by simpa using card_le_univ f
  rw [hammingNorm_ltaAct_nestedSeedPoly hr hrm seed σ, hammingMinDist_monomialCode_eq hI, hmax,
    ← pow_succ']

/-- The seed exponent $E(h; S; x_j)$ defined in Proposition 3. -/
def nestedRankLDegDropExp {m : ℕ} (r : ℕ) (h : Finset (Fin m))
    (S : Finset (Finset (Fin m))) (j : Fin m) : ℕ :=
  (r - 2) + 2 * S.card + monomialFreedom h +
    (∑ f ∈ S, relativePartitionWeight f (f \ h)) -
    (∑ p ∈ S.offDiag with monomialToNat p.1 < monomialToNat p.2,
      symplecticCollisionExp (p.1 \ h) (p.2 \ h)) +
    1 + relativePartitionWeight (S.biUnion id) {j}

theorem nestedRankLDegDropExp_def {m : ℕ} (r : ℕ) (h : Finset (Fin m))
    (S : Finset (Finset (Fin m))) (j : Fin m) :
    nestedRankLDegDropExp r h S j =
      (r - 2) + 2 * S.card + monomialFreedom h +
        (∑ f ∈ S, relativePartitionWeight f (f \ h)) -
        (∑ p ∈ S.offDiag with monomialToNat p.1 < monomialToNat p.2,
          symplecticCollisionExp (p.1 \ h) (p.2 \ h)) +
        1 + relativePartitionWeight (S.biUnion id) {j} := by rfl

/-- The Proposition 3 enumerator sum $\sum_{(h; S; x_j)} 2^{E(h; S; x_j)}$ over a finite family of
nested rank-$\ell$ degree-drop seeds. -/
def nestedRankLDegDropEnum {m r : ℕ} {I : Finset (Finset (Fin m))}
    (seeds : Finset (NestedRankLDegDropSeed I r)) : ℕ :=
  ∑ seed ∈ seeds, 2 ^ nestedRankLDegDropExp r seed.h seed.S seed.j

theorem nestedRankLDegDropEnum_def {m r : ℕ} {I : Finset (Finset (Fin m))}
    (seeds : Finset (NestedRankLDegDropSeed I r)) :
    nestedRankLDegDropEnum seeds =
      ∑ seed ∈ seeds, 2 ^ nestedRankLDegDropExp r seed.h seed.S seed.j := by rfl

/-! ### 2. Coordinate projection, collision bound, and hyperplane rigidity -/

/-- Projection of a monomial $f \subseteq \{0, \dots, m - 1\}$ onto the complement variables
$\{0, \dots, m - 1\} \setminus h$ indexed by `Fin (m - h.card)`. -/
def qProj {m : ℕ} (h f : Finset (Fin m)) : Finset (Fin (m - h.card)) :=
  Finset.univ.filter fun k : Fin (m - h.card) ↦ (coordComplOrderIso h k).1 ∈ f

theorem qProj_def {m : ℕ} (h f : Finset (Fin m)) :
    qProj h f =
      Finset.univ.filter fun k : Fin (m - h.card) ↦ (coordComplOrderIso h k).1 ∈ f := by rfl

@[simp, grind =]
theorem mem_qProj {m : ℕ} {h f : Finset (Fin m)} {k : Fin (m - h.card)} :
    k ∈ qProj h f ↔ (coordComplOrderIso h k).1 ∈ f := by simp [qProj]

/-- Coordinate index in `Fin (m - h.card)` corresponding to $j \notin h$. -/
def projIdx {m : ℕ} (h : Finset (Fin m)) {j : Fin m} (hj : j ∉ h) : Fin (m - h.card) :=
  (coordComplOrderIso h).symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩

theorem projIdx_def {m : ℕ} (h : Finset (Fin m)) {j : Fin m} (hj : j ∉ h) :
    projIdx h hj = (coordComplOrderIso h).symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩ := by rfl

@[simp]
theorem coordComplOrderIso_projIdx {m : ℕ} (h : Finset (Fin m)) {j : Fin m} (hj : j ∉ h) :
    (coordComplOrderIso h (projIdx h hj)).1 = j := by
  simp [projIdx]

private lemma coordComplOrderIso_val_injective {m : ℕ} (h : Finset (Fin m)) :
    Function.Injective fun k : Fin (m - h.card) ↦ (coordComplOrderIso h k).1 :=
  Subtype.coe_injective.comp (coordComplOrderIso h).injective

private lemma image_coordComplOrderIso_qProj {m : ℕ} (h f : Finset (Fin m)) :
    (qProj h f).image (fun k ↦ (coordComplOrderIso h k).1) = f \ h := by
  ext a; simp only [mem_image, mem_qProj, mem_sdiff]; constructor
  · rintro ⟨k, hkf, rfl⟩; exact ⟨hkf, (mem_sdiff.mp (coordComplOrderIso h k).2).2⟩
  · rintro ⟨haf, hah⟩; exact ⟨projIdx h hah, by simpa using haf, coordComplOrderIso_projIdx h hah⟩

private lemma qProj_inj_of_subset {m : ℕ} {h fa fb : Finset (Fin m)} (hfa : h ⊆ fa) (hfb : h ⊆ fb)
    (heq : qProj h fa = qProj h fb) : fa = fb := by
  have hs : fa \ h = fb \ h := by
    rw [← image_coordComplOrderIso_qProj h fa, ← image_coordComplOrderIso_qProj h fb, heq]
  rw [← union_sdiff_of_subset hfa, ← union_sdiff_of_subset hfb, hs]

private lemma projIdx_inj {m : ℕ} {h : Finset (Fin m)} {j₁ j₂ : Fin m} (hj₁ : j₁ ∉ h)
    (hj₂ : j₂ ∉ h) (heq : projIdx h hj₁ = projIdx h hj₂) : j₁ = j₂ := by
  simpa [coordComplOrderIso_projIdx] using congr_arg (fun k ↦ (coordComplOrderIso h k).1) heq

private lemma card_qProj {m : ℕ} {h f : Finset (Fin m)} : (qProj h f).card = (f \ h).card := by
  rw [← image_coordComplOrderIso_qProj h f,
    card_image_of_injective _ (coordComplOrderIso_val_injective h)]

private lemma disjoint_qProj {m : ℕ} {h fa fb : Finset (Fin m)} (hinter : fa ∩ fb = h) :
    Disjoint (qProj h fa) (qProj h fb) := by
  rw [disjoint_left]; intro k hka hkb
  have hmem : (coordComplOrderIso h k).1 ∈ fa ∩ fb :=
    mem_inter.mpr ⟨mem_qProj.mp hka, mem_qProj.mp hkb⟩
  rw [hinter] at hmem; exact (mem_sdiff.mp (coordComplOrderIso h k).2).2 hmem

private lemma projIdx_notMem_qProj {m : ℕ} {h f : Finset (Fin m)} {j : Fin m} (hj : j ∉ h)
    (hjf : j ∉ f \ h) : projIdx h hj ∉ qProj h f := fun hk ↦ by
  rw [mem_qProj, coordComplOrderIso_projIdx] at hk; exact hjf (mem_sdiff.mpr ⟨hk, hj⟩)

/-- Restricting `nestedSeedPoly h S j` to the slice $x_i = 1$ ($i \in h$) yields the projected
quadratic+linear seed polynomial `quadLinearSeedPoly (S.image (qProj h)) (projIdx h hj)`. -/
theorem restrictCoordOne_nestedSeedPoly {m : ℕ} {h : Finset (Fin m)}
    {S : Finset (Finset (Fin m))} {j : Fin m} (hS : ∀ f ∈ S, h ⊆ f) (hj : j ∉ h) :
    restrictCoordOne h (nestedSeedPoly h S j) =
      quadLinearSeedPoly (S.image (qProj h)) (projIdx h hj) := by
  ext z; simp only [restrictCoordOne_apply, nestedSeedPoly_apply, quadLinearSeedPoly_apply]
  have hj_eval : liftCoordOne h z j = z (projIdx h hj) := by
    simpa [coordComplOrderIso_projIdx] using liftCoordOne_compl h z (projIdx h hj)
  rw [prod_eq_one fun a ha ↦ liftCoordOne_of_mem z ha, one_mul, hj_eval]; congr 1
  rw [sum_image fun fa hfa fb hfb heq ↦ qProj_inj_of_subset (hS fa hfa) (hS fb hfb) heq]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [← image_coordComplOrderIso_qProj h f,
    prod_image fun k₁ _ k₂ _ hk ↦ coordComplOrderIso_val_injective h hk, monomialEval_apply]
  exact prod_congr rfl fun k _ ↦ liftCoordOne_compl h z k

private lemma restrictCoordOne_nestedSeedTail_eq {m : ℕ} {h : Finset (Fin m)}
    {S : Finset (Finset (Fin m))} {j : Fin m} (hS : ∀ f ∈ S, h ⊆ f) (hj : j ∉ h) :
    restrictCoordOne h (nestedSeedTail h S j) =
      quadLinearSeedPoly (S.image (qProj h)) (projIdx h hj) := by
  have h_eq : restrictCoordOne h (nestedSeedTail h S j) =
      restrictCoordOne h (nestedSeedPoly h S j) := by
    ext z; simp [restrictCoordOne_apply, nestedSeedPoly_apply, nestedSeedTail_apply,
      prod_eq_one fun a ha ↦ liftCoordOne_of_mem z ha]
  exact h_eq.trans (restrictCoordOne_nestedSeedPoly hS hj)

private lemma monomialFreedom_qProj {m : ℕ} {h f : Finset (Fin m)} (hhf : h ⊆ f) :
    monomialFreedom (qProj h f) = relativePartitionWeight f (f \ h) := by
  have hfu : f ∪ (f \ h) = f := by ext a; simp only [mem_union, mem_sdiff]; tauto
  rw [monomialFreedom_eq_sum_card_notMem, relativePartitionWeight_eq_sum_card_notMem]
  simp_rw [hfu]
  rw [← image_coordComplOrderIso_qProj h f,
    sum_image fun k₁ _ k₂ _ hk ↦ coordComplOrderIso_val_injective h hk]
  refine sum_congr rfl fun k _ ↦ card_bij (fun u _ ↦ (coordComplOrderIso h u).1)
    (fun u hu ↦ by
      rcases mem_filter.mp hu with ⟨_, huk, huq⟩
      exact mem_filter.mpr ⟨mem_univ _,
        Subtype.coe_lt_coe.mpr ((coordComplOrderIso h).strictMono huk),
        fun huf ↦ huq (mem_qProj.mpr huf)⟩)
    (fun u₁ _ u₂ _ h_eq ↦ coordComplOrderIso_val_injective h h_eq)
    (fun a ha ↦ by
      rcases mem_filter.mp ha with ⟨_, hak, haf⟩
      have hah : a ∉ h := fun hmem ↦ haf (hhf hmem)
      refine ⟨projIdx h hah, mem_filter.mpr ⟨mem_univ _, ?_, fun hmem ↦ ?_⟩,
        coordComplOrderIso_projIdx h hah⟩
      · exact (coordComplOrderIso h).lt_iff_lt.mp
          (Subtype.coe_lt_coe.mp (by simpa [coordComplOrderIso_projIdx] using hak))
      · exact haf (by simpa [coordComplOrderIso_projIdx] using mem_qProj.mp hmem))

private lemma monomialFreedomAt_biUnion_qProj {m : ℕ} {h : Finset (Fin m)}
    {S : Finset (Finset (Fin m))} {j : Fin m} (hS_ne : S.Nonempty) (hS_sub : ∀ f ∈ S, h ⊆ f)
    (hj : j ∉ h) :
    monomialFreedomAt ((S.image (qProj h)).biUnion id) (projIdx h hj) =
      relativePartitionWeight (S.biUnion id) {j} := by
  rw [monomialFreedomAt_def, relativePartitionWeight_def, monomialFreedomOn_singleton,
    monomialFreedomAt_def]
  have hsub : h ⊆ S.biUnion id := by
    rcases hS_ne with ⟨f₀, hf₀⟩; exact (hS_sub f₀ hf₀).trans (subset_biUnion_of_mem id hf₀)
  refine card_bij (fun u _ ↦ (coordComplOrderIso h u).1) ?_
    (fun u₁ _ u₂ _ h_eq ↦ coordComplOrderIso_val_injective h h_eq) ?_
  · intro u hu; rcases mem_sdiff.mp hu with ⟨hult, huU⟩
    have h1 : (coordComplOrderIso h u).1 < j := by
      have hlt := Subtype.coe_lt_coe.mpr ((coordComplOrderIso h).strictMono (mem_Iio.mp hult))
      rwa [coordComplOrderIso_projIdx] at hlt
    refine mem_sdiff.mpr ⟨mem_Iio.mpr h1, fun hU ↦ ?_⟩
    rcases mem_union.mp hU with hU1 | hU2
    · rcases mem_biUnion.mp hU1 with ⟨f, hfS, huf⟩
      exact huU (mem_biUnion.mpr ⟨qProj h f, mem_image_of_mem _ hfS, mem_qProj.mpr huf⟩)
    · exact h1.ne (mem_singleton.mp hU2)
  · intro a ha; rcases mem_sdiff.mp ha with ⟨halt, haU⟩
    have haS : a ∉ S.biUnion id := fun hmem ↦ haU (mem_union_left _ hmem)
    have hah : a ∉ h := fun hmem ↦ haS (hsub hmem)
    refine ⟨projIdx h hah, mem_sdiff.mpr ⟨mem_Iio.mpr ?_, fun hq ↦ ?_⟩,
      coordComplOrderIso_projIdx h hah⟩
    · exact (coordComplOrderIso h).lt_iff_lt.mp
        (Subtype.coe_lt_coe.mp (by simpa [coordComplOrderIso_projIdx] using mem_Iio.mp halt))
    · rcases mem_biUnion.mp hq with ⟨q, hqimg, hmemq⟩
      rcases mem_image.mp hqimg with ⟨f, hfS, rfl⟩
      rw [id_eq, mem_qProj, coordComplOrderIso_projIdx] at hmemq
      exact haS (mem_biUnion.mpr ⟨f, hfS, hmemq⟩)

private lemma symplectic_interlaced_imp {m : ℕ} {qa qb : Finset (Fin m)} (hdisj : Disjoint qa qb)
    (hn : ¬ (∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∀ v ∈ qb, u₁ < v ∧ v < u₂))
    (h : ∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∃ v ∈ qb, u₁ < v ∧ v < u₂) :
    ∃ v₁ ∈ qb, ∃ v₂ ∈ qb, ∃ u ∈ qa, v₁ < u ∧ u < v₂ := by
  rcases h with ⟨u₁, hu₁, u₂, hu₂, v, hv, hu₁v, hvu₂⟩
  have h_not : ¬ ∀ w ∈ qb, u₁ < w ∧ w < u₂ := fun h_all ↦ hn ⟨u₁, hu₁, u₂, hu₂, h_all⟩
  push Not at h_not; rcases h_not with ⟨w, hw, hw_le⟩
  rcases le_or_gt w u₁ with hwu₁ | hu₁w
  · exact ⟨w, hw, v, hv, u₁, hu₁,
      lt_of_le_of_ne hwu₁ (fun h ↦ disjoint_right.mp hdisj hw (h ▸ hu₁)), hu₁v⟩
  · exact ⟨v, hv, w, hw, u₂, hu₂, hvu₂,
      lt_of_le_of_ne (hw_le hu₁w) (fun h ↦ disjoint_left.mp hdisj hu₂ (h ▸ hw))⟩

private lemma symplecticCollisionExp_comm' {m : ℕ} {qa qb : Finset (Fin m)}
    (hdisj : Disjoint qa qb) : symplecticCollisionExp qa qb = symplecticCollisionExp qb qa := by
  rw [symplecticCollisionExp_def, symplecticCollisionExp_def]
  by_cases hn : (∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∀ v ∈ qb, u₁ < v ∧ v < u₂) ∨
      (∃ v₁ ∈ qb, ∃ v₂ ∈ qb, ∀ u ∈ qa, v₁ < u ∧ u < v₂)
  · simp [hn, or_comm.mp hn]
  · have hn' : ¬ ((∃ v₁ ∈ qb, ∃ v₂ ∈ qb, ∀ u ∈ qa, v₁ < u ∧ u < v₂) ∨
        (∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∀ v ∈ qb, u₁ < v ∧ v < u₂)) := by rwa [or_comm]
    simp only [hn, hn', ↓reduceIte]
    have h_inter : (∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∃ v ∈ qb, u₁ < v ∧ v < u₂) ↔
        (∃ v₁ ∈ qb, ∃ v₂ ∈ qb, ∃ u ∈ qa, v₁ < u ∧ u < v₂) :=
      ⟨symplectic_interlaced_imp hdisj (fun h ↦ hn (Or.inl h)),
        symplectic_interlaced_imp hdisj.symm (fun h ↦ hn (Or.inr h))⟩
    by_cases hi : ∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∃ v ∈ qb, u₁ < v ∧ v < u₂
    · simp [hi, h_inter.mp hi]
    · simp [hi, mt h_inter.mpr hi]

private lemma symplecticCollisionExp_qProj {m : ℕ} (h fa fb : Finset (Fin m)) :
    symplecticCollisionExp (qProj h fa) (qProj h fb) =
      symplecticCollisionExp (fa \ h) (fb \ h) := by
  rw [symplecticCollisionExp_def, symplecticCollisionExp_def]
  have hall_eq : ∀ (A B : Finset (Fin m)),
      (∃ u₁ ∈ qProj h A, ∃ u₂ ∈ qProj h A, ∀ v ∈ qProj h B, u₁ < v ∧ v < u₂) ↔
        (∃ a₁ ∈ A \ h, ∃ a₂ ∈ A \ h, ∀ b ∈ B \ h, a₁ < b ∧ b < a₂) := by
    intro A B; rw [← image_coordComplOrderIso_qProj h A, ← image_coordComplOrderIso_qProj h B]
    simp only [mem_image]; constructor
    · rintro ⟨u₁, hu₁, u₂, hu₂, h_all⟩
      exact ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, fun _ ⟨v, hv, hv'⟩ ↦ hv' ▸
        ⟨(coordComplOrderIso h).strictMono (h_all v hv).1,
          (coordComplOrderIso h).strictMono (h_all v hv).2⟩⟩
    · rintro ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, h_all⟩
      refine ⟨u₁, hu₁, u₂, hu₂, fun v hv ↦ ?_⟩
      rw [← (coordComplOrderIso h).lt_iff_lt, ← (coordComplOrderIso h).lt_iff_lt]
      exact h_all _ ⟨v, hv, rfl⟩
  have hex_eq : (∃ u₁ ∈ qProj h fa, ∃ u₂ ∈ qProj h fa, ∃ v ∈ qProj h fb, u₁ < v ∧ v < u₂) ↔
      (∃ a₁ ∈ fa \ h, ∃ a₂ ∈ fa \ h, ∃ b ∈ fb \ h, a₁ < b ∧ b < a₂) := by
    rw [← image_coordComplOrderIso_qProj h fa, ← image_coordComplOrderIso_qProj h fb]
    simp only [mem_image]; constructor
    · rintro ⟨u₁, hu₁, u₂, hu₂, v, hv, h1, h2⟩
      exact ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, _, ⟨v, hv, rfl⟩,
        (coordComplOrderIso h).strictMono h1, (coordComplOrderIso h).strictMono h2⟩
    · rintro ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, _, ⟨v, hv, rfl⟩, h1, h2⟩
      refine ⟨u₁, hu₁, u₂, hu₂, v, hv, ?_, ?_⟩ <;>
        rw [← (coordComplOrderIso h).lt_iff_lt] <;> assumption
  simp only [hall_eq, hex_eq]

private lemma two_mul_sum_offDiag_filter_lt {α : Type*} {M : ℕ} (T : Finset α)
    (φ : α → Fin M) (hφ : Function.Injective φ) (g : α → α → ℕ)
    (hg : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → g a b = g b a) :
    2 * (∑ p ∈ T.offDiag with φ p.1 < φ p.2, g p.1 p.2) =
      ∑ p ∈ T.offDiag, g p.1 p.2 := by
  classical
  let F₁ : Finset (α × α) := T.offDiag.filter fun p ↦ φ p.1 < φ p.2
  let F₂ : Finset (α × α) := T.offDiag.filter fun p ↦ φ p.2 < φ p.1
  have hdisj : Disjoint F₁ F₂ := by
    rw [disjoint_left]; intro p hp1 hp2
    exact lt_asymm (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
  have hunion : F₁ ∪ F₂ = T.offDiag := by
    ext p; dsimp only [F₁, F₂]; simp only [mem_union, mem_filter, mem_offDiag]; constructor
    · rintro (h | h) <;> exact h.1
    · intro hp; rcases lt_or_gt_of_ne (fun heq ↦ hp.2.2 (hφ heq)) with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hswap : ∑ p ∈ F₂, g p.1 p.2 = ∑ p ∈ F₁, g p.1 p.2 :=
    Finset.sum_nbij' Prod.swap Prod.swap
      (fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hpo, hlt⟩; rcases mem_offDiag.mp hpo with ⟨h1, h2, hne⟩
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, hlt⟩)
      (fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hpo, hlt⟩; rcases mem_offDiag.mp hpo with ⟨h1, h2, hne⟩
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, hlt⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun p hp ↦ by
        rcases mem_offDiag.mp (mem_filter.mp hp).1 with ⟨hp1, hp2, hne⟩
        exact (hg p.2 hp2 p.1 hp1 hne.symm).symm)
  have h_all : ∑ p ∈ T.offDiag, g p.1 p.2 = 2 * ∑ p ∈ F₁, g p.1 p.2 := by
    rw [← hunion, sum_union hdisj, hswap, two_mul]
  exact h_all.symm

private lemma sum_collision_qProj {m : ℕ} {h : Finset (Fin m)} {S : Finset (Finset (Fin m))}
    (hS_sub : ∀ f ∈ S, h ⊆ f) (hS_inter : ∀ fa ∈ S, ∀ fb ∈ S, fa ≠ fb → fa ∩ fb = h) :
    (∑ p ∈ (S.image (qProj h)).offDiag with monomialToNat p.1 < monomialToNat p.2,
        symplecticCollisionExp p.1 p.2) =
      ∑ p ∈ S.offDiag with monomialToNat p.1 < monomialToNat p.2,
        symplecticCollisionExp (p.1 \ h) (p.2 \ h) := by
  have h1 := two_mul_sum_offDiag_filter_lt (S.image (qProj h)) monomialToNat
    monomialToNat_injective' symplecticCollisionExp (fun qa hqa qb hqb hne ↦ by
      rcases mem_image.mp hqa with ⟨fa, hfa, rfl⟩; rcases mem_image.mp hqb with ⟨fb, hfb, rfl⟩
      exact symplecticCollisionExp_comm'
        (disjoint_qProj (hS_inter fa hfa fb hfb fun heq ↦ hne (heq ▸ rfl))))
  have h2 := two_mul_sum_offDiag_filter_lt S monomialToNat monomialToNat_injective'
    (fun fa fb ↦ symplecticCollisionExp (fa \ h) (fb \ h)) (fun fa hfa fb hfb hne ↦ by
      refine symplecticCollisionExp_comm' (disjoint_left.mpr fun u hua hub ↦ (mem_sdiff.mp hua).2
        (hS_inter fa hfa fb hfb hne ▸ mem_inter.mpr ⟨(mem_sdiff.mp hua).1, (mem_sdiff.mp hub).1⟩)))
  have hoff : (∑ p ∈ (S.image (qProj h)).offDiag, symplecticCollisionExp p.1 p.2) =
      ∑ p ∈ S.offDiag, symplecticCollisionExp (p.1 \ h) (p.2 \ h) := by
    symm; refine Finset.sum_bij (fun p _ ↦ (qProj h p.1, qProj h p.2)) ?_ ?_ ?_ ?_
    · intro p hp; rcases mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
      exact mem_offDiag.mpr ⟨mem_image_of_mem _ hp1, mem_image_of_mem _ hp2,
        fun heq ↦ hne (qProj_inj_of_subset (hS_sub p.1 hp1) (hS_sub p.2 hp2) heq)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases mem_offDiag.mp hp₁ with ⟨h1a, h1b, _⟩; rcases mem_offDiag.mp hp₂ with ⟨h2a, h2b, _⟩
      exact Prod.ext
        (qProj_inj_of_subset (hS_sub p₁.1 h1a) (hS_sub p₂.1 h2a) (congr_arg Prod.fst heq))
        (qProj_inj_of_subset (hS_sub p₁.2 h1b) (hS_sub p₂.2 h2b) (congr_arg Prod.snd heq))
    · intro q hq; rcases mem_offDiag.mp hq with ⟨hq1, hq2, hne⟩
      rcases mem_image.mp hq1 with ⟨fa, hfa, hfa_eq⟩; rcases mem_image.mp hq2 with ⟨fb, hfb, hfb_eq⟩
      exact ⟨(fa, fb), mem_offDiag.mpr ⟨hfa, hfb, fun heq ↦ by
        dsimp only at heq; exact hne (by rw [← hfa_eq, ← hfb_eq, heq])⟩, Prod.ext hfa_eq hfb_eq⟩
    · exact fun p _ ↦ (symplecticCollisionExp_qProj h p.1 p.2).symm
  omega

/-- Truncation-free bound: the pairwise collision sum never exceeds the sum of relative partition
weights $\sum_{f \in S} \lvert\lambda_f(f/h)\rvert$. -/
theorem collisionSum_le_sum_relativePartitionWeight {m r : ℕ} (hr : 2 ≤ r)
    {h : Finset (Fin m)} {S : Finset (Finset (Fin m))}
    (hh : h.card = r - 2) (hS_sub : ∀ f ∈ S, f.card = r ∧ h ⊆ f)
    (hS_inter : ∀ fa ∈ S, ∀ fb ∈ S, fa ≠ fb → fa ∩ fb = h) :
    (∑ p ∈ S.offDiag with monomialToNat p.1 < monomialToNat p.2,
      symplecticCollisionExp (p.1 \ h) (p.2 \ h)) ≤
      ∑ f ∈ S, relativePartitionWeight f (f \ h) := by
  let innerCount : Finset (Fin m) → Finset (Fin m) → ℕ := fun qa qb ↦
    (qb.filter fun v ↦ ∃ u₁ ∈ qa, ∃ u₂ ∈ qa, u₁ < v ∧ v < u₂).card
  have hdisj_sdiff : ∀ fa ∈ S, ∀ fb ∈ S, fa ≠ fb → Disjoint (fa \ h) (fb \ h) := by
    intro fa hfa fb hfb hne; rw [disjoint_left]; intro u hua hub
    exact (mem_sdiff.mp hua).2
      (hS_inter fa hfa fb hfb hne ▸ mem_inter.mpr ⟨(mem_sdiff.mp hua).1, (mem_sdiff.mp hub).1⟩)
  have hcard_sdiff : ∀ f ∈ S, (f \ h).card = 2 := fun f hf ↦ by
    rw [card_sdiff_of_subset (hS_sub f hf).2, (hS_sub f hf).1, hh]; omega
  have hpair_le : ∀ p ∈ S.offDiag, symplecticCollisionExp (p.1 \ h) (p.2 \ h) ≤
      innerCount (p.1 \ h) (p.2 \ h) + innerCount (p.2 \ h) (p.1 \ h) := by
    intro p hp; rcases mem_offDiag.mp hp with ⟨hp1, hp2, _⟩; rw [symplecticCollisionExp_def]
    split_ifs with h1 h2
    · rcases h1 with ⟨u₁, hu₁, u₂, hu₂, hall⟩ | ⟨v₁, hv₁, v₂, hv₂, hall⟩
      · have hfilt : ((p.2 \ h).filter fun v ↦ ∃ a₁ ∈ p.1 \ h, ∃ a₂ ∈ p.1 \ h,
            a₁ < v ∧ v < a₂) = p.2 \ h :=
              filter_true_of_mem fun v hv ↦ ⟨u₁, hu₁, u₂, hu₂, hall v hv⟩
        have hc : innerCount (p.1 \ h) (p.2 \ h) = 2 := by
          dsimp only [innerCount]; rw [hfilt, hcard_sdiff p.2 hp2]
        omega
      · have hfilt : ((p.1 \ h).filter fun u ↦ ∃ b₁ ∈ p.2 \ h, ∃ b₂ ∈ p.2 \ h,
            b₁ < u ∧ u < b₂) = p.1 \ h :=
              filter_true_of_mem fun u hu ↦ ⟨v₁, hv₁, v₂, hv₂, hall u hu⟩
        have hc : innerCount (p.2 \ h) (p.1 \ h) = 2 := by
          dsimp only [innerCount]; rw [hfilt, hcard_sdiff p.1 hp1]
        omega
    · rcases h2 with ⟨u₁, hu₁, u₂, hu₂, v, hv, hlt1, hlt2⟩
      have hpos : 0 < innerCount (p.1 \ h) (p.2 \ h) :=
        Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, u₁, hu₁, u₂, hu₂, hlt1, hlt2⟩⟩
      omega
    · omega
  have hrow_le : ∀ fa ∈ S,
      (∑ fb ∈ S.erase fa, innerCount (fa \ h) (fb \ h)) ≤ relativePartitionWeight fa (fa \ h) := by
    intro fa hfa
    have hne_fa : (fa \ h).Nonempty := Finset.card_pos.mp (by rw [hcard_sdiff fa hfa]; omega)
    let uM := (fa \ h).max' hne_fa
    let piece : Finset (Fin m) → Finset (Fin m) := fun fb ↦
      (fb \ h).filter fun v ↦ ∃ u₁ ∈ fa \ h, ∃ u₂ ∈ fa \ h, u₁ < v ∧ v < u₂
    have hdisj_piece : Set.PairwiseDisjoint (S.erase fa : Set (Finset (Fin m))) piece :=
      fun fb₁ hfb₁ fb₂ hfb₂ hne ↦ by
        rw [Function.onFun, disjoint_left]; intro v hv₁ hv₂
        exact disjoint_left.mp (hdisj_sdiff fb₁ (mem_of_mem_erase hfb₁) fb₂
          (mem_of_mem_erase hfb₂) hne) (mem_filter.mp hv₁).1 (mem_filter.mp hv₂).1
    have hsub_uM : (S.erase fa).biUnion piece ⊆ Finset.Iio uM \ fa := fun v hv ↦ by
      rcases mem_biUnion.mp hv with ⟨fb, hfb, hvp⟩
      rcases mem_filter.mp hvp with ⟨hvfb, _, _, u₂, hu₂, _, hvu₂⟩
      refine mem_sdiff.mpr ⟨mem_Iio.mpr (lt_of_lt_of_le hvu₂ (le_max' _ u₂ hu₂)), fun hvfa ↦ ?_⟩
      exact (mem_sdiff.mp hvfb).2 (hS_inter fa hfa fb (mem_of_mem_erase hfb)
        (mem_erase.mp hfb).1.symm ▸ mem_inter.mpr ⟨hvfa, (mem_sdiff.mp hvfb).1⟩)
    have hfa_union : fa ∪ (fa \ h) = fa := by ext x; simp only [mem_union, mem_sdiff]; tauto
    refine ((card_biUnion hdisj_piece).symm.trans_le (card_le_card hsub_uM)).trans ?_
    rw [relativePartitionWeight_def, monomialFreedomOn_def, hfa_union, ← monomialFreedomAt_def]
    exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (max'_mem _ hne_fa)
  have h1 := two_mul_sum_offDiag_filter_lt S monomialToNat monomialToNat_injective'
    (fun fa fb ↦ symplecticCollisionExp (fa \ h) (fb \ h)) (fun fa hfa fb hfb hne ↦
      symplecticCollisionExp_comm' (hdisj_sdiff fa hfa fb hfb hne))
  have hswap_inner : (∑ p ∈ S.offDiag, innerCount (p.2 \ h) (p.1 \ h)) =
      ∑ p ∈ S.offDiag, innerCount (p.1 \ h) (p.2 \ h) :=
    Finset.sum_nbij' Prod.swap Prod.swap
      (fun p hp ↦ by
        rcases mem_offDiag.mp hp with ⟨h1', h2', hn⟩
        exact mem_offDiag.mpr ⟨h2', h1', hn.symm⟩)
      (fun p hp ↦ by
        rcases mem_offDiag.mp hp with ⟨h1', h2', hn⟩
        exact mem_offDiag.mpr ⟨h2', h1', hn.symm⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hoff_eq : (∑ p ∈ S.offDiag, innerCount (p.1 \ h) (p.2 \ h)) =
      ∑ fa ∈ S, ∑ fb ∈ S.erase fa, innerCount (fa \ h) (fb \ h) := by
    symm
    rw [Finset.sum_sigma' (s := S) (t := fun fa ↦ S.erase fa)
      (f := fun fa fb ↦ innerCount (fa \ h) (fb \ h))]
    exact Finset.sum_nbij' (fun p ↦ (p.1, p.2)) (fun p ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ by
        rcases mem_sigma.mp hp with ⟨hp1, hp2⟩; rcases mem_erase.mp hp2 with ⟨hne, hp2'⟩
        exact mem_offDiag.mpr ⟨hp1, hp2', hne.symm⟩)
      (fun p hp ↦ by
        rcases mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
        exact mem_sigma.mpr ⟨hp1, mem_erase.mpr ⟨hne.symm, hp2⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have htot : (∑ p ∈ S.offDiag, (innerCount (p.1 \ h) (p.2 \ h) +
      innerCount (p.2 \ h) (p.1 \ h))) ≤ 2 * ∑ fa ∈ S, relativePartitionWeight fa (fa \ h) := by
    rw [sum_add_distrib, hswap_inner, hoff_eq, ← two_mul]
    exact Nat.mul_le_mul_left 2 (sum_le_sum hrow_le)
  have hsum_le := sum_le_sum hpair_le
  omega

/-- Reduction of `nestedRankLDegDropExp` to head contribution plus projected `quadLinearExp`. -/
theorem nestedRankLDegDropExp_eq_head_add_quadLinearExp {m r : ℕ} (hr : 2 ≤ r)
    {I : Finset (Finset (Fin m))} (seed : NestedRankLDegDropSeed I r)
    (hS : seed.S.Nonempty) :
    nestedRankLDegDropExp r seed.h seed.S seed.j =
      seed.h.card + monomialFreedom seed.h +
        quadLinearExp (seed.S.image (qProj seed.h)) (projIdx seed.h seed.j_not_mem_h) := by
  have hS_sub : ∀ f ∈ seed.S, seed.h ⊆ f := fun f hf ↦ (seed.S_subset f hf).2.2
  have hcard_img : (seed.S.image (qProj seed.h)).card = seed.S.card :=
    card_image_of_injOn fun fa hfa fb hfb heq ↦ qProj_inj_of_subset (hS_sub fa hfa)
      (hS_sub fb hfb) heq
  have hsum_free : (∑ q ∈ seed.S.image (qProj seed.h), monomialFreedom q) =
      ∑ f ∈ seed.S, relativePartitionWeight f (f \ seed.h) := by
    rw [sum_image fun fa hfa fb hfb heq ↦ qProj_inj_of_subset (hS_sub fa hfa) (hS_sub fb hfb) heq]
    exact sum_congr rfl fun f hf ↦ monomialFreedom_qProj (hS_sub f hf)
  have hcol_eq := sum_collision_qProj hS_sub seed.S_pairwise_inter
  have hcol_le := collisionSum_le_sum_relativePartitionWeight hr seed.h_card
    (fun f hf ↦ ⟨(seed.S_subset f hf).2.1, (seed.S_subset f hf).2.2⟩) seed.S_pairwise_inter
  have hlin_eq := monomialFreedomAt_biUnion_qProj hS hS_sub seed.j_not_mem_h
  rw [nestedRankLDegDropExp_def, quadLinearExp_def, hcard_img, hsum_free, hcol_eq, hlin_eq,
    seed.h_card]
  omega

/-- Hyperplane rigidity for $\ell \ge 1$ nested degree-drop seeds ($r \ge 2$, $S \ne \varnothing$):
any affine hyperplane containing the support of $P = h \bigl(\sum_{f \in S} (f/h) + X_j\bigr)$
depends only on variables in $h$ and evaluates to $1$ at $\mathbf{1}_h$. -/
theorem nestedSeedPoly_affine_hyperplane {m r : ℕ} (hr : 2 ≤ r)
    {I : Finset (Finset (Fin m))} (seed : NestedRankLDegDropSeed I r)
    (hS : seed.S.Nonempty) (w : Fin m → ZMod 2) (c : ZMod 2)
    (hwc : ∀ x : Fin m → ZMod 2,
      nestedSeedPoly seed.h seed.S seed.j x = 1 → (w ⬝ᵥ x) + c = 1) :
    (∀ u ∉ seed.h, w u = 0) ∧ (∑ a ∈ seed.h, w a) + c = 1 := by
  have hcard_sdiff : ∀ f ∈ seed.S, (f \ seed.h).card = 2 := fun f hf ↦ by
    rw [card_sdiff_of_subset (seed.S_subset f hf).2.2, (seed.S_subset f hf).2.1, seed.h_card]; omega
  let x₀ : Fin m → ZMod 2 := fun i ↦ if i ∈ seed.h ∨ i = seed.j then 1 else 0
  have hx₀_poly : nestedSeedPoly seed.h seed.S seed.j x₀ = 1 := by
    rw [nestedSeedPoly_apply, prod_eq_one fun a ha ↦ by simp [x₀, ha],
      sum_eq_zero fun f hf ↦ by
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hcard_sdiff f hf]; omega)
        have hyj : y ≠ seed.j := fun heq ↦ seed.j_disjoint_quad f hf (heq ▸ hy)
        exact prod_eq_zero hy (by simp [x₀, (mem_sdiff.mp hy).2, hyj]),
      show x₀ seed.j = 1 by simp [x₀], zero_add, mul_one]
  have hx₀_dot : w ⬝ᵥ x₀ = w seed.j + ∑ a ∈ seed.h, w a := by
    simp only [dotProduct, x₀, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, show (Finset.univ.filter fun i : Fin m ↦ i ∈ seed.h ∨ i = seed.j) =
        insert seed.j seed.h from by ext i; simp [or_comm], sum_insert seed.j_not_mem_h]
  have hx₀_eq : (w seed.j + ∑ a ∈ seed.h, w a) + c = 1 := hx₀_dot ▸ hwc x₀ hx₀_poly
  have hu_ne : ∀ u ∉ seed.h, u ≠ seed.j → w u = 0 := by
    intro u huh huj
    let x₀' : Fin m → ZMod 2 := fun i ↦ if i ∈ seed.h ∨ i = seed.j ∨ i = u then 1 else 0
    have hx₀'_poly : nestedSeedPoly seed.h seed.S seed.j x₀' = 1 := by
      rw [nestedSeedPoly_apply, prod_eq_one fun a ha ↦ by simp [x₀', ha],
        sum_eq_zero fun f hf ↦ by
          have her : 0 < ((f \ seed.h).erase u).card := by
            by_cases hu : u ∈ f \ seed.h
            · rw [card_erase_of_mem hu, hcard_sdiff f hf]; omega
            · rw [erase_eq_of_notMem hu, hcard_sdiff f hf]; omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp her
          rcases mem_erase.mp hy with ⟨hyu, hyf⟩
          have hyj : y ≠ seed.j := fun heq ↦ seed.j_disjoint_quad f hf (heq ▸ hyf)
          exact prod_eq_zero hyf (by simp [x₀', (mem_sdiff.mp hyf).2, hyj, hyu]),
        show x₀' seed.j = 1 by simp [x₀'], zero_add, mul_one]
    have hx₀'_dot : w ⬝ᵥ x₀' = w u + (w seed.j + ∑ a ∈ seed.h, w a) := by
      simp only [dotProduct, x₀', mul_ite, mul_one, mul_zero]
      rw [← sum_filter, show (Finset.univ.filter fun i : Fin m ↦
            i ∈ seed.h ∨ i = seed.j ∨ i = u) = insert u (insert seed.j seed.h) from by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]; tauto,
        sum_insert (by simp [huh, huj]), sum_insert seed.j_not_mem_h]
    have hx₀'_eq : w u + ((w seed.j + ∑ a ∈ seed.h, w a) + c) = 1 := by
      rw [← add_assoc, ← hx₀'_dot]; exact hwc x₀' hx₀'_poly
    rw [hx₀_eq] at hx₀'_eq
    have hzero : w u + (1 + 1) = 1 + 1 := by
      calc w u + (1 + 1) = (w u + 1) + 1 := by ring
        _ = 1 + 1 := by rw [hx₀'_eq]
    simpa [zmod_two_add_self''''] using hzero
  rcases hS with ⟨f₀, hf₀⟩
  let x₁ : Fin m → ZMod 2 := fun i ↦ if i ∈ f₀ then 1 else 0
  have hx₁_poly : nestedSeedPoly seed.h seed.S seed.j x₁ = 1 := by
    have hjf₀ : seed.j ∉ f₀ := fun hj ↦
      seed.j_disjoint_quad f₀ hf₀ (mem_sdiff.mpr ⟨hj, seed.j_not_mem_h⟩)
    rw [nestedSeedPoly_apply,
      prod_eq_one fun a ha ↦ by simp [x₁, (seed.S_subset f₀ hf₀).2.2 ha],
      sum_eq_single f₀ (fun f hf hne ↦ by
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hcard_sdiff f hf]; omega)
        have hyf₀ : y ∉ f₀ := fun hy₀ ↦ (mem_sdiff.mp hy).2
          (seed.S_pairwise_inter f hf f₀ hf₀ hne ▸ mem_inter.mpr ⟨(mem_sdiff.mp hy).1, hy₀⟩)
        exact prod_eq_zero hy (by simp [x₁, hyf₀])) (fun hnot ↦ (hnot hf₀).elim),
      prod_eq_one fun i hi ↦ by simp [x₁, (mem_sdiff.mp hi).1],
      show x₁ seed.j = 0 by simp [x₁, hjf₀], add_zero, mul_one]
  have hx₁_dot : w ⬝ᵥ x₁ = ∑ a ∈ seed.h, w a := by
    simp only [dotProduct, x₁, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, show (Finset.univ.filter fun i : Fin m ↦ i ∈ f₀) = f₀ from by ext; simp,
      ← union_sdiff_of_subset (seed.S_subset f₀ hf₀).2.2, sum_union disjoint_sdiff_self_right,
      sum_eq_zero fun i hi ↦ hu_ne i (mem_sdiff.mp hi).2
        (fun heq ↦ seed.j_disjoint_quad f₀ hf₀ (heq ▸ hi)), add_zero]
  have hsum_eq : (∑ a ∈ seed.h, w a) + c = 1 := hx₁_dot ▸ hwc x₁ hx₁_poly
  have hwj : w seed.j = 0 := by
    have h1 : w seed.j + ((∑ a ∈ seed.h, w a) + c) = 1 := by simpa [add_assoc] using hx₀_eq
    rw [hsum_eq] at h1
    have h2 : w seed.j + (1 + 1) = 1 + 1 := by rw [← add_assoc, h1]
    simpa [zmod_two_add_self''''] using h2
  exact ⟨fun u huh ↦ if huj : u = seed.j then huj ▸ hwj else hu_ne u huh huj, hsum_eq⟩

private lemma head_subset_and_coord_of_aglFuncRep {m r₁ r₂ : ℕ} (hr₂ : 2 ≤ r₂)
    {I₁ : Finset (Finset (Fin m))} {I₂ : Finset (Finset (Fin m))}
    {s₁ : NestedRankLDegDropSeed I₁ r₁} {s₂ : NestedRankLDegDropSeed I₂ r₂}
    (hS₂ : s₂.S.Nonempty) {σ : lowerTriangularAffineSubgroup m}
    (hσ : aglFuncRep (ZMod 2) m σ.1 (nestedSeedPoly s₁.h s₁.S s₁.j) =
      nestedSeedPoly s₂.h s₂.S s₂.j) :
    s₁.h ⊆ s₂.h ∧
      ∀ a ∈ s₁.h, (∀ i < a, i ∉ s₂.h → (aglLinearPartHom σ.1).val i a = 0) ∧
        (∑ b ∈ s₂.h ∩ Finset.Iio a, (aglLinearPartHom σ.1).val b a) +
          aglTranslationVec σ.1 a = 0 := by
  have hcoord : ∀ a ∈ s₁.h, a ∈ s₂.h ∧
      (∀ i < a, i ∉ s₂.h → (aglLinearPartHom σ.1).val i a = 0) ∧
      (∑ b ∈ s₂.h ∩ Finset.Iio a, (aglLinearPartHom σ.1).val b a) +
        aglTranslationVec σ.1 a = 0 := by
    intro a ha
    let w : Fin m → ZMod 2 := fun i ↦
      if i = a then 1 else if i < a then (aglLinearPartHom σ.1).val i a else 0
    let c : ZMod 2 := aglTranslationVec σ.1 a
    have hwa : w a = 1 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    have hw_lt : ∀ i, i < a → w i = (aglLinearPartHom σ.1).val i a := fun i hi ↦ by
      dsimp only [w]
      rw [ite_eq_right_iff.mpr (fun h ↦ (ne_of_lt hi h).elim),
        ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
    have hw_nlt : ∀ i, i ≠ a → ¬ i < a → w i = 0 := fun i hne hnlt ↦ by
      dsimp only [w]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), ite_eq_right_iff.mpr (fun h ↦ (hnlt h).elim)]
    have hwc : ∀ x : Fin m → ZMod 2,
        nestedSeedPoly s₂.h s₂.S s₂.j x = 1 → (w ⬝ᵥ x) + c = 1 := by
      intro x hx
      have h1 : aglFuncRep (ZMod 2) m σ.1 (nestedSeedPoly s₁.h s₁.S s₁.j) x = 1 := by rw [hσ, hx]
      rw [aglFuncRep_apply, nestedSeedPoly_apply, zmod_two_mul_eq_one_iff'''',
        zmod_two_prod_eq_one_iff''''] at h1
      have hact := h1.1 a ha
      rw [aglActVec_apply_of_mem_lowerTriangularAffineSubgroup σ.2 x a] at hact
      have hdot : w ⬝ᵥ x =
          x a + ∑ i ∈ Finset.Iio a, (aglLinearPartHom σ.1).val i a * x i := by
        rw [dotProduct, ← add_sum_erase Finset.univ (fun i ↦ w i * x i) (mem_univ a), hwa, one_mul]
        congr 1
        have hsplit : Finset.univ.erase a =
          Finset.Iio a ∪ (Finset.univ.erase a \ Finset.Iio a) := by
          ext i; simp only [mem_union, mem_sdiff, mem_erase, mem_Iio, mem_univ, and_true]
          exact ⟨fun hne ↦ if hi : i < a then Or.inl hi else Or.inr ⟨hne, hi⟩,
            fun h ↦ h.elim ne_of_lt And.left⟩
        have h1' : (∑ i ∈ Finset.Iio a, w i * x i) =
            ∑ i ∈ Finset.Iio a, (aglLinearPartHom σ.1).val i a * x i :=
          sum_congr rfl fun i hi ↦ by rw [hw_lt i (mem_Iio.mp hi)]
        have h2' : (∑ i ∈ Finset.univ.erase a \ Finset.Iio a, w i * x i) = 0 :=
          sum_eq_zero fun i hi ↦ by
            rcases mem_sdiff.mp hi with ⟨hne, hnlt⟩
            rw [hw_nlt i (mem_erase.mp hne).1 (mem_Iio.not.mp hnlt), zero_mul]
        rw [hsplit, sum_union disjoint_sdiff_self_right, h1', h2', add_zero]
      rwa [hdot]
    obtain ⟨hw0, hwsum⟩ := nestedSeedPoly_affine_hyperplane hr₂ s₂ hS₂ w c hwc
    have ha₂ : a ∈ s₂.h := by_contra fun ha_not ↦ by
      have h0 := hw0 a ha_not; rw [hwa] at h0; exact one_ne_zero h0
    refine ⟨ha₂, fun i hia hi_not ↦ ?_, ?_⟩
    · have h0 := hw0 i hi_not; rwa [hw_lt i hia] at h0
    · rw [← add_sum_erase s₂.h w ha₂, hwa] at hwsum
      have hs' : (s₂.h.erase a).filter (· < a) = s₂.h ∩ Finset.Iio a := by
        ext b; simp only [mem_filter, mem_erase, mem_inter, mem_Iio]
        exact ⟨fun ⟨⟨_, hb⟩, hlt⟩ ↦ ⟨hb, hlt⟩, fun ⟨hb, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hb⟩, hlt⟩⟩
      have hzero : (∑ b ∈ (s₂.h.erase a).filter (fun b ↦ ¬ b < a), w b) = 0 :=
        sum_eq_zero fun b hb ↦ by
          rcases mem_filter.mp hb with ⟨hber, hnlt⟩
          exact hw_nlt b (mem_erase.mp hber).1 hnlt
      have hpos_sum : (∑ b ∈ s₂.h ∩ Finset.Iio a, w b) =
          ∑ b ∈ s₂.h ∩ Finset.Iio a, (aglLinearPartHom σ.1).val b a :=
        sum_congr rfl fun b hb ↦ hw_lt b (mem_Iio.mp (mem_inter.mp hb).2)
      have hser : (∑ b ∈ s₂.h.erase a, w b) =
          ∑ b ∈ s₂.h ∩ Finset.Iio a, (aglLinearPartHom σ.1).val b a := by
        rw [← sum_filter_add_sum_filter_not (s₂.h.erase a) (· < a), hs', hzero, add_zero, hpos_sum]
      rw [hser] at hwsum
      have h1 : (∑ b ∈ s₂.h ∩ Finset.Iio a, (aglLinearPartHom σ.1).val b a) + c + (1 + 1) =
          1 + 1 := by
        calc (∑ b ∈ s₂.h ∩ Finset.Iio a, (aglLinearPartHom σ.1).val b a) + c + (1 + 1)
            = 1 + ((∑ b ∈ s₂.h ∩ Finset.Iio a, (aglLinearPartHom σ.1).val b a) + c) + 1 := by ring
          _ = 1 + 1 := by rw [← add_assoc, hwsum]
      simpa [c, zmod_two_add_self''''] using h1
  exact ⟨fun a ha ↦ (hcoord a ha).1, fun a ha ↦ (hcoord a ha).2⟩

/-- Head-invariance and head-stabilizer reduction: if an element $\sigma \in \mathrm{LTA}(m, 2)$
maps the seed polynomial of $s_1$ ($r_1 \ge 2$, $S_1 \ne \varnothing$) to the seed polynomial of
$s_2$ ($r_2 \ge 2$, $S_2 \ne \varnothing$), then $s_1.h = s_2.h$ and
$\sigma \in G_{s_1.h}$. -/
theorem head_eq_and_mem_headStabilizer_of_aglFuncRep_nestedSeedPoly {m r₁ r₂ : ℕ}
    (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂)
    {I₁ : Finset (Finset (Fin m))} {I₂ : Finset (Finset (Fin m))}
    {s₁ : NestedRankLDegDropSeed I₁ r₁} {s₂ : NestedRankLDegDropSeed I₂ r₂}
    (hS₁ : s₁.S.Nonempty) (hS₂ : s₂.S.Nonempty)
    {σ : lowerTriangularAffineSubgroup m}
    (hσ : aglFuncRep (ZMod 2) m σ.1 (nestedSeedPoly s₁.h s₁.S s₁.j) =
      nestedSeedPoly s₂.h s₂.S s₂.j) :
    s₁.h = s₂.h ∧ σ ∈ headStabilizer s₁.h := by
  obtain ⟨h12, hcond⟩ := head_subset_and_coord_of_aglFuncRep hr₂ hS₂ hσ
  have hσ_inv : aglFuncRep (ZMod 2) m σ⁻¹.1 (nestedSeedPoly s₂.h s₂.S s₂.j) =
      nestedSeedPoly s₁.h s₁.S s₁.j := by rw [← hσ, aglFuncRep_lta_inv_apply']
  obtain ⟨h21, _⟩ := head_subset_and_coord_of_aglFuncRep hr₁ hS₁ hσ_inv
  have heq : s₁.h = s₂.h := Subset.antisymm h12 h21
  refine ⟨heq, mem_headStabilizer.mpr ?_⟩
  ext x; rw [aglFuncRep_apply, monomialEval_apply, monomialEval_apply]
  have hsum_restrict : ∀ (a : Fin m) (ha : a ∈ s₁.h)
      (hxs : ∀ b ∈ s₂.h ∩ Finset.Iio a, x b = 1),
      (∑ i ∈ Finset.Iio a, (aglLinearPartHom σ.1).val i a * x i) =
        ∑ b ∈ s₂.h ∩ Finset.Iio a, (aglLinearPartHom σ.1).val b a := by
    intro a ha hxs
    have hfilt_eq : (Finset.Iio a).filter (· ∈ s₂.h) = s₂.h ∩ Finset.Iio a := by
      ext b; simp [and_comm]
    have hzero : (∑ i ∈ (Finset.Iio a).filter (fun i ↦ ¬ i ∈ s₂.h),
        (aglLinearPartHom σ.1).val i a * x i) = 0 :=
      sum_eq_zero fun i hi ↦ by
        rcases mem_filter.mp hi with ⟨hlt, hnot⟩
        rw [(hcond a ha).1 i (mem_Iio.mp hlt) hnot, zero_mul]
    have hpos : (∑ b ∈ s₂.h ∩ Finset.Iio a, (aglLinearPartHom σ.1).val b a * x b) =
        ∑ b ∈ s₂.h ∩ Finset.Iio a, (aglLinearPartHom σ.1).val b a :=
      sum_congr rfl fun b hb ↦ by rw [hxs b hb, mul_one]
    rw [← sum_filter_add_sum_filter_not (Finset.Iio a) (· ∈ s₂.h), hfilt_eq, hzero, add_zero, hpos]
  by_cases hx : ∀ a ∈ s₁.h, x a = 1
  · have h1 : (∏ a ∈ s₁.h, aglActVec σ.1 x a) = 1 := prod_eq_one fun a ha ↦ by
      rw [aglActVec_apply_of_mem_lowerTriangularAffineSubgroup σ.2 x a, hx a ha,
        hsum_restrict a ha (fun b hb ↦ hx b (heq ▸ (mem_inter.mp hb).1)),
        add_assoc, (hcond a ha).2, add_zero]
    rw [h1, prod_eq_one fun a ha ↦ hx a ha]
  · push Not at hx
    let S₀ := s₁.h.filter fun a ↦ x a = 0
    have hS₀_ne : S₀.Nonempty := by
      rcases hx with ⟨a, ha, hxa⟩
      exact ⟨a, mem_filter.mpr ⟨ha, (zmod_two_eq_zero_or_one'''' (x a)).resolve_right hxa⟩⟩
    let a₀ := S₀.min' hS₀_ne
    have ha₀_h : a₀ ∈ s₁.h := (mem_filter.mp (min'_mem _ hS₀_ne)).1
    have ha₀_0 : x a₀ = 0 := (mem_filter.mp (min'_mem _ hS₀_ne)).2
    have hact₀ : aglActVec σ.1 x a₀ = 0 := by
      rw [aglActVec_apply_of_mem_lowerTriangularAffineSubgroup σ.2 x a₀, ha₀_0, zero_add,
        hsum_restrict a₀ ha₀_h
          (fun b hb ↦ (zmod_two_eq_zero_or_one'''' (x b)).resolve_left fun hb0 ↦
            not_lt_of_ge (min'_le S₀ b (mem_filter.mpr ⟨heq ▸ (mem_inter.mp hb).1, hb0⟩))
              (mem_Iio.mp (mem_inter.mp hb).2)),
        (hcond a₀ ha₀_h).2]
    rw [prod_eq_zero ha₀_h hact₀, prod_eq_zero ha₀_h ha₀_0]

/-! ### 3. Proposition 3 for all $\ell \ge 1$ (`seed.S.Nonempty`) -/

/-- Exact $\mathrm{LTA}(m, 2)$-orbit cardinality for any nested rank-$\ell$ degree-drop seed with
$r \ge 2$ and $\ell \ge 1$ (`seed.S.Nonempty`), proving Proposition 3. -/
theorem card_ltaOrbit_nestedSeedPoly_of_nonempty {m r : ℕ} (hr : 2 ≤ r)
    {I : Finset (Finset (Fin m))} (seed : NestedRankLDegDropSeed I r)
    (hS : seed.S.Nonempty) :
    (ltaOrbit (nestedSeedPoly seed.h seed.S seed.j)).card =
      2 ^ nestedRankLDegDropExp r seed.h seed.S seed.j := by
  rw [nestedSeedPoly_eq_nestedPolyEval]
  have hdisj := isDisjointFromMonomial_nestedSeedTail seed.S seed.j_not_mem_h
  have hStab : ∀ σ : lowerTriangularAffineSubgroup m,
      aglFuncRep (ZMod 2) m σ.1 (nestedPolyEval seed.h (nestedSeedTail seed.h seed.S seed.j)) =
        nestedPolyEval seed.h (nestedSeedTail seed.h seed.S seed.j) →
      σ ∈ headStabilizer seed.h := fun σ hσ ↦
    (head_eq_and_mem_headStabilizer_of_aglFuncRep_nestedSeedPoly hr hr hS hS
      (by simpa [nestedSeedPoly_eq_nestedPolyEval] using hσ)).2
  rw [card_ltaOrbit_nestedPolyEval_of_stabilizer_subset seed.h hdisj hStab,
    restrictCoordOne_nestedSeedTail_eq (fun f hf ↦ (seed.S_subset f hf).2.2) seed.j_not_mem_h,
    card_ltaOrbit_quadLinearSeedPoly (hS.image _)
      (fun q hq ↦ by
        rcases mem_image.mp hq with ⟨f, hf, rfl⟩
        rw [card_qProj, card_sdiff_of_subset (seed.S_subset f hf).2.2,
          (seed.S_subset f hf).2.1, seed.h_card]; omega)
      (fun q₁ hq₁ q₂ hq₂ hne ↦ by
        rcases mem_image.mp hq₁ with ⟨fa, hfa, rfl⟩
        rcases mem_image.mp hq₂ with ⟨fb, hfb, rfl⟩
        exact disjoint_qProj (seed.S_pairwise_inter fa hfa fb hfb fun heq ↦ hne (heq ▸ rfl)))
      (fun q hq ↦ by
        rcases mem_image.mp hq with ⟨f, hf, rfl⟩
        exact projIdx_notMem_qProj seed.j_not_mem_h (seed.j_disjoint_quad f hf)),
    ← pow_add, nestedRankLDegDropExp_eq_head_add_quadLinearExp hr seed hS]

/-- Pairwise $\mathrm{LTA}(m, 2)$-orbit disjointness for distinct nested rank-$\ell$ degree-drop
seeds with $r \ge 2$ and $\ell \ge 1$. -/
theorem disjoint_ltaOrbit_nestedSeedPoly_of_nonempty {m r₁ r₂ : ℕ}
    (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂)
    {I₁ : Finset (Finset (Fin m))} {I₂ : Finset (Finset (Fin m))}
    {s₁ : NestedRankLDegDropSeed I₁ r₁} {s₂ : NestedRankLDegDropSeed I₂ r₂}
    (hS₁ : s₁.S.Nonempty) (hS₂ : s₂.S.Nonempty)
    (hne : (s₁.h, s₁.S, s₁.j) ≠ (s₂.h, s₂.S, s₂.j)) :
    Disjoint (ltaOrbit (nestedSeedPoly s₁.h s₁.S s₁.j))
      (ltaOrbit (nestedSeedPoly s₂.h s₂.S s₂.j)) := by
  rw [disjoint_left]; intro P hP₁ hP₂
  rcases mem_ltaOrbit.mp hP₁ with ⟨σ₁, rfl⟩; rcases mem_ltaOrbit.mp hP₂ with ⟨σ₂, hP⟩
  let σ := σ₂⁻¹ * σ₁
  have hσ : aglFuncRep (ZMod 2) m σ.1 (nestedSeedPoly s₁.h s₁.S s₁.j) =
      nestedSeedPoly s₂.h s₂.S s₂.j := by
    dsimp only [σ]; rw [aglFuncRep_lta_mul', ← hP, aglFuncRep_lta_inv_apply']
  obtain ⟨h_eq, hσ_stab⟩ :=
    head_eq_and_mem_headStabilizer_of_aglFuncRep_nestedSeedPoly hr₁ hr₂ hS₁ hS₂ hσ
  have hQ_eq :
      aglFuncRep (ZMod 2) (m - s₁.h.card) (headStabilizerRestrict s₁.h σ hσ_stab).1
          (quadLinearSeedPoly (s₁.S.image (qProj s₁.h)) (projIdx s₁.h s₁.j_not_mem_h)) =
        quadLinearSeedPoly (s₂.S.image (qProj s₁.h)) (projIdx s₁.h (h_eq ▸ s₂.j_not_mem_h)) := by
    ext z; have hz := congr_fun hσ (liftCoordOne s₁.h z)
    rw [nestedSeedPoly_eq_nestedPolyEval,
      aglFuncRep_restrictCoordOne hσ_stab
        (isDisjointFromMonomial_nestedSeedTail s₁.S s₁.j_not_mem_h),
      nestedPolyEval_apply, prod_eq_one fun a ha ↦ liftCoordOne_of_mem z ha, one_mul,
      show projCoordCompl s₁.h (liftCoordOne s₁.h z) = z from
        funext fun k ↦ by rw [projCoordCompl_apply, liftCoordOne_compl],
      restrictCoordOne_nestedSeedTail_eq (fun f hf ↦ (s₁.S_subset f hf).2.2) s₁.j_not_mem_h] at hz
    have hz_rhs : nestedSeedPoly s₂.h s₂.S s₂.j (liftCoordOne s₁.h z) =
        quadLinearSeedPoly (s₂.S.image (qProj s₁.h))
          (projIdx s₁.h (h_eq ▸ s₂.j_not_mem_h)) z := by
      rw [← restrictCoordOne_nestedSeedPoly (h := s₁.h)
        (fun f hf ↦ h_eq ▸ (s₂.S_subset f hf).2.2) (h_eq ▸ s₂.j_not_mem_h),
        restrictCoordOne_apply]
      simp only [nestedSeedPoly_apply]
      congr 1; · simp [h_eq]
      · congr 1; exact sum_congr rfl fun f _ ↦ by simp [h_eq]
    exact hz.trans hz_rhs
  have h_res := disjoint_ltaOrbit_quadLinearSeedPoly (hS₁.image _)
    (fun q hq ↦ by
      rcases mem_image.mp hq with ⟨f, hf, rfl⟩
      rw [card_qProj, card_sdiff_of_subset (s₁.S_subset f hf).2.2, (s₁.S_subset f hf).2.1,
        s₁.h_card]; omega)
    (fun q₁ hq₁ q₂ hq₂ hqne ↦ by
      rcases mem_image.mp hq₁ with ⟨fa, hfa, rfl⟩; rcases mem_image.mp hq₂ with ⟨fb, hfb, rfl⟩
      exact disjoint_qProj (s₁.S_pairwise_inter fa hfa fb hfb fun heq ↦ hqne (heq ▸ rfl)))
    (fun q hq ↦ by
      rcases mem_image.mp hq with ⟨f, hf, rfl⟩
      exact projIdx_notMem_qProj s₁.j_not_mem_h (s₁.j_disjoint_quad f hf))
    (hS₂.image _)
    (fun q hq ↦ by
      rcases mem_image.mp hq with ⟨f, hf, rfl⟩
      rw [card_qProj, card_sdiff_of_subset (h_eq ▸ (s₂.S_subset f hf).2.2),
        (s₂.S_subset f hf).2.1, h_eq, s₂.h_card]; omega)
    (fun q₁ hq₁ q₂ hq₂ hqne ↦ by
      rcases mem_image.mp hq₁ with ⟨fa, hfa, rfl⟩; rcases mem_image.mp hq₂ with ⟨fb, hfb, rfl⟩
      exact disjoint_qProj (h_eq ▸ s₂.S_pairwise_inter fa hfa fb hfb fun heq ↦ hqne (heq ▸ rfl)))
    (fun q hq ↦ by
      rcases mem_image.mp hq with ⟨f, hf, rfl⟩
      exact projIdx_notMem_qProj (h_eq ▸ s₂.j_not_mem_h) (h_eq ▸ s₂.j_disjoint_quad f hf))
    hQ_eq
  have hS_eq : s₁.S = s₂.S := by
    ext f; constructor <;> intro hf
    · rcases mem_image.mp (h_res.1 ▸ mem_image_of_mem _ hf) with ⟨f', hf', hfeq⟩
      rwa [qProj_inj_of_subset (h_eq ▸ (s₂.S_subset f' hf').2.2) (s₁.S_subset f hf).2.2 hfeq] at hf'
    · rcases mem_image.mp (h_res.1.symm ▸ mem_image_of_mem _ hf) with ⟨f', hf', hfeq⟩
      rwa [qProj_inj_of_subset (s₁.S_subset f' hf').2.2 (h_eq ▸ (s₂.S_subset f hf).2.2) hfeq] at hf'
  exact hne (by simp [h_eq, hS_eq, projIdx_inj s₁.j_not_mem_h (h_eq ▸ s₂.j_not_mem_h) h_res.2])

/-- Canonical finset of all nested rank-$\ell$ degree-drop seeds in $\mathcal{I}$ of degree $r$. -/
noncomputable def allNestedRankLDegDropSeeds {m : ℕ} (I : Finset (Finset (Fin m))) (r : ℕ) :
    Finset (NestedRankLDegDropSeed I r) := by
  classical
  let raw := (I ×ˢ I.powerset ×ˢ (Finset.univ : Finset (Fin m))).filter
    fun p : Finset (Fin m) × Finset (Finset (Fin m)) × Fin m ↦
      p.1.card = r - 2 ∧
      (∀ f ∈ p.2.1, f ∈ I ∧ f.card = r ∧ p.1 ⊆ f) ∧
      (∀ fa ∈ p.2.1, ∀ fb ∈ p.2.1, fa ≠ fb → fa ∩ fb = p.1) ∧
      p.2.2 ∉ p.1 ∧
      (∀ f ∈ p.2.1, p.2.2 ∉ f \ p.1) ∧
      nestedSeedPoly p.1 p.2.1 p.2.2 ∈ monomialCode I
  let mkSeed : {p // p ∈ raw} → NestedRankLDegDropSeed I r := fun ⟨p, hp⟩ ↦
    let hmem := Finset.mem_filter.mp hp
    { h := p.1
      S := p.2.1
      j := p.2.2
      h_mem := (Finset.mem_product.mp hmem.1).1
      h_card := hmem.2.1
      S_subset := hmem.2.2.1
      S_pairwise_inter := hmem.2.2.2.1
      j_not_mem_h := hmem.2.2.2.2.1
      j_disjoint_quad := hmem.2.2.2.2.2.1
      poly_mem := hmem.2.2.2.2.2.2 }
  have hmk_inj : Function.Injective mkSeed := fun ⟨_, _⟩ ⟨_, _⟩ h_eq ↦
    Subtype.ext (Prod.ext (congr_arg NestedRankLDegDropSeed.h h_eq)
      (Prod.ext (congr_arg NestedRankLDegDropSeed.S h_eq)
        (congr_arg NestedRankLDegDropSeed.j h_eq)))
  exact raw.attach.map ⟨mkSeed, hmk_inj⟩

@[simp]
theorem mem_allNestedRankLDegDropSeeds {m r : ℕ} {I : Finset (Finset (Fin m))}
    (seed : NestedRankLDegDropSeed I r) :
    seed ∈ allNestedRankLDegDropSeeds I r := by
  classical
  unfold allNestedRankLDegDropSeeds; rw [mem_map]
  have hp : (seed.h, seed.S, seed.j) ∈
      (I ×ˢ I.powerset ×ˢ (Finset.univ : Finset (Fin m))).filter
        (fun p : Finset (Fin m) × Finset (Finset (Fin m)) × Fin m ↦
          p.1.card = r - 2 ∧
          (∀ f ∈ p.2.1, f ∈ I ∧ f.card = r ∧ p.1 ⊆ f) ∧
          (∀ fa ∈ p.2.1, ∀ fb ∈ p.2.1, fa ≠ fb → fa ∩ fb = p.1) ∧
          p.2.2 ∉ p.1 ∧
          (∀ f ∈ p.2.1, p.2.2 ∉ f \ p.1) ∧
          nestedSeedPoly p.1 p.2.1 p.2.2 ∈ monomialCode I) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨seed.h_mem, Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr fun f hf ↦ (seed.S_subset f hf).1, Finset.mem_univ _⟩⟩,
      seed.h_card, seed.S_subset, seed.S_pairwise_inter, seed.j_not_mem_h, seed.j_disjoint_quad,
      seed.poly_mem⟩
  exact ⟨⟨(seed.h, seed.S, seed.j), hp⟩, mem_attach _ _, NestedRankLDegDropSeed.ext rfl rfl rfl⟩

/-- Canonical finset of all $\ell \ge 1$ (`seed.S.Nonempty`) nested rank-$\ell$ degree-drop seeds
in $\mathcal{I}$ of degree $r$. -/
noncomputable def allNonemptyNestedRankLDegDropSeeds {m : ℕ}
    (I : Finset (Finset (Fin m))) (r : ℕ) : Finset (NestedRankLDegDropSeed I r) := by
  classical
  exact (allNestedRankLDegDropSeeds I r).filter fun seed ↦ seed.S.Nonempty

@[simp, grind =]
theorem mem_allNonemptyNestedRankLDegDropSeeds {m r : ℕ} {I : Finset (Finset (Fin m))}
    {seed : NestedRankLDegDropSeed I r} :
    seed ∈ allNonemptyNestedRankLDegDropSeeds I r ↔ seed.S.Nonempty := by
  classical
  simp [allNonemptyNestedRankLDegDropSeeds]

/-- Union of $\mathrm{LTA}(m, 2)$-orbits generated by a finite family of nested rank-$\ell$
degree-drop seeds. -/
noncomputable def nestedRankLDegDropCodewords {m r : ℕ} {I : Finset (Finset (Fin m))}
    (seeds : Finset (NestedRankLDegDropSeed I r)) : Finset ((Fin m → ZMod 2) → ZMod 2) :=
  seeds.biUnion fun s ↦ ltaOrbit (nestedSeedPoly s.h s.S s.j)

theorem nestedRankLDegDropCodewords_def {m r : ℕ} {I : Finset (Finset (Fin m))}
    (seeds : Finset (NestedRankLDegDropSeed I r)) :
    nestedRankLDegDropCodewords seeds =
      seeds.biUnion fun s ↦ ltaOrbit (nestedSeedPoly s.h s.S s.j) := by rfl

@[simp, grind =]
theorem mem_nestedRankLDegDropCodewords {m r : ℕ} {I : Finset (Finset (Fin m))}
    {seeds : Finset (NestedRankLDegDropSeed I r)} {P : (Fin m → ZMod 2) → ZMod 2} :
    P ∈ nestedRankLDegDropCodewords seeds ↔
      ∃ s ∈ seeds, P ∈ ltaOrbit (nestedSeedPoly s.h s.S s.j) := by
  simp [nestedRankLDegDropCodewords]

/-- In a decreasing monomial code $\mathcal{C}(\mathcal{I})$, every codeword generated by
`nestedRankLDegDropCodewords seeds` belongs to $\mathcal{C}(\mathcal{I})$. -/
theorem nestedRankLDegDropCodewords_subset_monomialCode {m r : ℕ}
    {I : Finset (Finset (Fin m))} (hI : IsDecreasingMonomialSet I)
    (seeds : Finset (NestedRankLDegDropSeed I r)) :
    (nestedRankLDegDropCodewords seeds : Set ((Fin m → ZMod 2) → ZMod 2)) ⊆ monomialCode I := by
  intro P hP; rcases mem_nestedRankLDegDropCodewords.mp (mem_coe.mp hP) with ⟨s, _, hsP⟩
  rcases mem_ltaOrbit.mp hsP with ⟨σ, rfl⟩; exact ltaAct_nestedSeedPoly_mem_monomialCode hI s σ

/-- Every codeword in `nestedRankLDegDropCodewords seeds` ($2 \le r \le m$) has Hamming weight
$2^{m - r + 1} = 2 d_{\min}$. -/
theorem hammingNorm_mem_nestedRankLDegDropCodewords {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m)
    {I : Finset (Finset (Fin m))} {seeds : Finset (NestedRankLDegDropSeed I r)}
    {P : (Fin m → ZMod 2) → ZMod 2} (hP : P ∈ nestedRankLDegDropCodewords seeds) :
    hammingNorm P = 2 ^ (m - r + 1) := by
  rcases mem_nestedRankLDegDropCodewords.mp hP with ⟨s, _, hsP⟩
  rcases mem_ltaOrbit.mp hsP with ⟨σ, rfl⟩; exact hammingNorm_ltaAct_nestedSeedPoly hr hrm s σ

/-- Exact Proposition 3 enumeration (`\label{prop:nested-rank-l-deg-drop-enum}`, Eq. (14)) for
any family of $\ell \ge 1$ seeds with $r \ge 2$. -/
theorem card_nestedRankLDegDropCodewords {m r : ℕ} (hr : 2 ≤ r)
    {I : Finset (Finset (Fin m))} (seeds : Finset (NestedRankLDegDropSeed I r))
    (hS : ∀ s ∈ seeds, s.S.Nonempty) :
    (nestedRankLDegDropCodewords seeds).card = nestedRankLDegDropEnum seeds := by
  rw [nestedRankLDegDropCodewords_def, nestedRankLDegDropEnum_def, card_biUnion]
  · exact sum_congr rfl fun s hs ↦ card_ltaOrbit_nestedSeedPoly_of_nonempty hr s (hS s hs)
  · intro s₁ hs₁ s₂ hs₂ hne
    refine disjoint_ltaOrbit_nestedSeedPoly_of_nonempty hr hr (hS s₁ hs₁) (hS s₂ hs₂)
      fun heq ↦ hne (NestedRankLDegDropSeed.ext (congr_arg Prod.fst heq)
        (congr_arg (fun z ↦ z.2.1) heq) (congr_arg (fun z ↦ z.2.2) heq))

/-- Exact Proposition 3 enumeration over `allNonemptyNestedRankLDegDropSeeds I r` ($2 \le r$). -/
theorem card_nestedRankLDegDropCodewords_all_nonempty {m r : ℕ} (hr : 2 ≤ r)
    (I : Finset (Finset (Fin m))) :
    (nestedRankLDegDropCodewords (allNonemptyNestedRankLDegDropSeeds I r)).card =
      nestedRankLDegDropEnum (allNonemptyNestedRankLDegDropSeeds I r) :=
  card_nestedRankLDegDropCodewords hr _ fun _ hs ↦ mem_allNonemptyNestedRankLDegDropSeeds.mp hs

/-! ### 4. The $\ell = 0$ Case-2 disproof, non-vacuity, and concrete examples -/

/-- For $\ell = 0$ ($S = \varnothing$), a nested degree-drop seed reduces to $P = h X_j$
(`insert j h`), whose exact global $\mathrm{LTA}(m, 2)$-orbit size is
$2^{(r - 1) + \lvert\lambda_{h X_j}\rvert}$. -/
theorem card_ltaOrbit_nestedSeedPoly_empty {m r : ℕ} (hr : 2 ≤ r)
    {h : Finset (Fin m)} {j : Fin m} (hh : h.card = r - 2) (hj : j ∉ h) :
    (ltaOrbit (nestedSeedPoly h ∅ j)).card = 2 ^ ((r - 1) + monomialFreedom (insert j h)) := by
  have h_poly : nestedSeedPoly h ∅ j = monomialEval (insert j h) := by
    ext x; simp [nestedSeedPoly_apply, monomialEval_apply, prod_insert hj, mul_comm]
  rw [h_poly, card_ltaOrbit_monomialEval, card_insert_of_notMem hj, hh]; congr 2; omega

/-- Concrete counterexamples ($m = 3, r = 3, \ell = 0$) for Proposition 3:
$4 \neq 8$ on $(\{0\}; \varnothing; x_1)$ and on $(\{1\}; \varnothing; x_0)$ even under
head-constrained $\lvert\lambda_h(x_j)\rvert$, plus identical orbits. -/
theorem nestedRankLDegDrop_ell_zero_orbit_counterexample :
    let I := reedMullerMonomialSet 3 3
    let h₁ : Finset (Fin 3) := {0}
    let j₁ : Fin 3 := 1
    let h₂ : Finset (Fin 3) := {1}
    let j₂ : Fin 3 := 0
    IsDecreasingMonomialSet I ∧
      maxMonomialDeg I = 3 ∧
      I.Nonempty ∧
      (ltaOrbit (nestedSeedPoly h₁ ∅ j₁)).card = 4 ∧
      2 ^ nestedRankLDegDropExp 3 h₁ ∅ j₁ = 8 ∧
      (ltaOrbit (nestedSeedPoly h₂ ∅ j₂)).card = 4 ∧
      2 ^ ((3 - 2) + monomialFreedom h₂ + 1 + relativePartitionWeight h₂ {j₂}) = 8 ∧
      2 ^ nestedRankLDegDropExp 3 h₂ ∅ j₂ = 8 ∧
      nestedSeedPoly h₁ ∅ j₁ = nestedSeedPoly h₂ ∅ j₂ ∧
      ltaOrbit (nestedSeedPoly h₁ ∅ j₁) = ltaOrbit (nestedSeedPoly h₂ ∅ j₂) := by
  intro I h₁ j₁ h₂ j₂
  have hdec := isDecreasingMonomialSet_reedMullerMonomialSet 3 3
  have hmax : maxMonomialDeg I = 3 := by
    rw [maxMonomialDeg_def]
    exact le_antisymm (Finset.sup_le fun _ hf ↦ mem_reedMullerMonomialSet.mp hf)
      (le_trans (by decide : (Finset.univ : Finset (Fin 3)).card = 3).ge
        (le_sup (mem_reedMullerMonomialSet.mpr (by decide))))
  have hne : I.Nonempty := ⟨∅, mem_reedMullerMonomialSet.mpr (by simp)⟩
  have horb₁ : (ltaOrbit (nestedSeedPoly h₁ ∅ j₁)).card = 4 := by
    rw [card_ltaOrbit_nestedSeedPoly_empty (r := 3) (by norm_num) (by decide) (by decide),
      monomialFreedom_def, monomialFreedomOn_def]; simp only [monomialFreedomAt_def]; decide
  have hexp₁ : 2 ^ nestedRankLDegDropExp 3 h₁ ∅ j₁ = 8 := by
    rw [nestedRankLDegDropExp_def, monomialFreedom_def, relativePartitionWeight_def,
      monomialFreedomOn_def]
    simp only [monomialFreedomAt_def, sum_empty, biUnion_empty, empty_union]; decide
  have hpoly : nestedSeedPoly h₁ ∅ j₁ = nestedSeedPoly h₂ ∅ j₂ := by
    ext x; simp [nestedSeedPoly_apply, h₁, j₁, h₂, j₂, mul_comm]
  have hhead₂ : 2 ^ ((3 - 2) + monomialFreedom h₂ + 1 + relativePartitionWeight h₂ {j₂}) = 8 := by
    rw [monomialFreedom_def, relativePartitionWeight_def, monomialFreedomOn_def]
    simp only [monomialFreedomAt_def]; decide
  have hexp₂ : 2 ^ nestedRankLDegDropExp 3 h₂ ∅ j₂ = 8 := by
    rw [nestedRankLDegDropExp_def, monomialFreedom_def, relativePartitionWeight_def,
      monomialFreedomOn_def]
    simp only [monomialFreedomAt_def, sum_empty, biUnion_empty, empty_union]; decide
  exact ⟨hdec, hmax, hne, horb₁, hexp₁, hpoly ▸ horb₁, hhead₂, hexp₂, hpoly,
    congr_arg ltaOrbit hpoly⟩

/-- Case-2 disproof of Proposition 3 / Eq. (14) when $\ell = 0$ is included on
$\mathcal{I}_{\mathrm{RM}}(3, 3)$ ($m = 3, r = 3$). -/
theorem prop_three_ell_zero_enum_disproof :
    let I := reedMullerMonomialSet 3 3
    IsDecreasingMonomialSet I ∧
      maxMonomialDeg I = 3 ∧
      I.Nonempty ∧
      (nestedRankLDegDropCodewords (allNestedRankLDegDropSeeds I 3)).card <
        nestedRankLDegDropEnum (allNestedRankLDegDropSeeds I 3) := by
  intro I
  obtain ⟨hdec, hmax, hne, horb₁, hexp₁, _⟩ := nestedRankLDegDrop_ell_zero_orbit_counterexample
  let s₀ : NestedRankLDegDropSeed I 3 :=
    { h := {0}, S := ∅, j := 1
      h_mem := mem_reedMullerMonomialSet.mpr (by decide), h_card := by decide
      S_subset := fun _ hf ↦ (notMem_empty _ hf).elim
      S_pairwise_inter := fun _ hf ↦ (notMem_empty _ hf).elim
      j_not_mem_h := by decide, j_disjoint_quad := fun _ hf ↦ (notMem_empty _ hf).elim
      poly_mem := by
        rw [show nestedSeedPoly ({0} : Finset (Fin 3)) ∅ 1 = monomialEval {0, 1} from by
          ext x; simp [nestedSeedPoly_apply, monomialEval_apply]]
        exact monomialEval_mem_monomialCode_iff.mpr (mem_reedMullerMonomialSet.mpr (by decide)) }
  have hle_each : ∀ s ∈ allNestedRankLDegDropSeeds I 3,
      (ltaOrbit (nestedSeedPoly s.h s.S s.j)).card ≤
        2 ^ nestedRankLDegDropExp 3 s.h s.S s.j := by
    intro s _
    by_cases hS : s.S.Nonempty
    · exact (card_ltaOrbit_nestedSeedPoly_of_nonempty (by norm_num) s hS).le
    · have hsub : s.S = ∅ := not_nonempty_iff_eq_empty.mp hS
      rw [hsub, card_ltaOrbit_nestedSeedPoly_empty (by norm_num) s.h_card s.j_not_mem_h,
        nestedRankLDegDropExp_def, card_empty, mul_zero, sum_empty, offDiag_empty, filter_empty,
        sum_empty, biUnion_empty, add_zero, add_zero, tsub_zero]
      have hfree : monomialFreedom (insert s.j s.h) ≤
          monomialFreedom s.h + relativePartitionWeight ∅ {s.j} := by
        have hdec' := monomialFreedom_add_relativePartitionWeight_singleton s.j_not_mem_h
        have hrel_le : relativePartitionWeight s.h {s.j} ≤ relativePartitionWeight ∅ {s.j} := by
          rw [relativePartitionWeight_def, monomialFreedomOn_singleton, monomialFreedomAt_def,
            relativePartitionWeight_def, monomialFreedomOn_singleton, monomialFreedomAt_def]
          exact card_le_card (sdiff_subset_sdiff Subset.rfl
            (union_subset_union (empty_subset _) Subset.rfl))
        omega
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt_s₀ : (ltaOrbit (nestedSeedPoly s₀.h s₀.S s₀.j)).card <
      2 ^ nestedRankLDegDropExp 3 s₀.h s₀.S s₀.j := by
    change (ltaOrbit (nestedSeedPoly ({0} : Finset (Fin 3)) ∅ 1)).card <
      2 ^ nestedRankLDegDropExp 3 ({0} : Finset (Fin 3)) ∅ 1
    omega
  have hsum_lt : (∑ s ∈ allNestedRankLDegDropSeeds I 3,
        (ltaOrbit (nestedSeedPoly s.h s.S s.j)).card) <
      nestedRankLDegDropEnum (allNestedRankLDegDropSeeds I 3) := by
    rw [nestedRankLDegDropEnum_def]
    exact sum_lt_sum hle_each ⟨s₀, mem_allNestedRankLDegDropSeeds s₀, hlt_s₀⟩
  exact ⟨hdec, hmax, hne,
    lt_of_le_of_lt (Finset.card_biUnion_le (s := allNestedRankLDegDropSeeds I 3)) hsum_lt⟩

/-- Non-vacuity witness for Proposition 3 ($\ell = 1$, $m = 4, r = 3$) on
$\mathcal{I}_{\mathrm{RM}}(3, 4)$ with $h = \{2\}$, $S = \{\{0, 2, 3\}\}$, $j = 1$. -/
theorem nestedRankLDegDrop_nonvacuity :
    let I := reedMullerMonomialSet 4 3
    IsDecreasingMonomialSet I ∧
      maxMonomialDeg I = 3 ∧
      I.Nonempty ∧
      ∃ seed ∈ allNonemptyNestedRankLDegDropSeeds I 3,
        seed.h = {2} ∧ seed.S = {{0, 2, 3}} ∧ seed.j = 1 ∧
          nestedSeedPoly seed.h seed.S seed.j ∈
            nestedRankLDegDropCodewords (allNonemptyNestedRankLDegDropSeeds I 3) ∧
          hammingNorm (nestedSeedPoly seed.h seed.S seed.j) = 4 := by
  intro I
  let seed : NestedRankLDegDropSeed I 3 :=
    { h := {2}, S := {{0, 2, 3}}, j := 1
      h_mem := mem_reedMullerMonomialSet.mpr (by decide), h_card := by decide
      S_subset := fun f hf ↦ by
        rcases mem_singleton.mp hf with rfl
        exact ⟨mem_reedMullerMonomialSet.mpr (by decide), by decide, by decide⟩
      S_pairwise_inter := fun fa hfa fb hfb hne ↦ by
        rcases mem_singleton.mp hfa with rfl; rcases mem_singleton.mp hfb with rfl
        exact (hne rfl).elim
      j_not_mem_h := by decide
      j_disjoint_quad := fun f hf ↦ by rcases mem_singleton.mp hf with rfl; decide
      poly_mem := by
        have hpoly : nestedSeedPoly ({2} : Finset (Fin 4)) {{0, 2, 3}} 1 =
            monomialEval {0, 2, 3} + monomialEval {1, 2} := by
          ext x
          have hs : ({0, 2, 3} : Finset (Fin 4)) \ {2} = {0, 3} := by decide
          simp only [nestedSeedPoly_apply, sum_singleton, hs, prod_singleton,
            prod_insert (by decide : (0 : Fin 4) ∉ ({3} : Finset (Fin 4))), Pi.add_apply,
            monomialEval_apply, prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
            prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
            prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)))]
          ring
        rw [hpoly]
        exact Submodule.add_mem _
          (monomialEval_mem_monomialCode_iff.mpr (mem_reedMullerMonomialSet.mpr (by decide)))
          (monomialEval_mem_monomialCode_iff.mpr (mem_reedMullerMonomialSet.mpr (by decide))) }
  have hmax : maxMonomialDeg I = 3 := by
    rw [maxMonomialDeg_def]
    exact le_antisymm (Finset.sup_le fun _ hf ↦ mem_reedMullerMonomialSet.mp hf)
      (le_trans (by decide : ({0, 1, 2} : Finset (Fin 4)).card = 3).ge
        (le_sup (mem_reedMullerMonomialSet.mpr (by decide))))
  have hseed_mem : seed ∈ allNonemptyNestedRankLDegDropSeeds I 3 :=
    mem_allNonemptyNestedRankLDegDropSeeds.mpr ⟨{0, 2, 3}, mem_singleton_self _⟩
  exact ⟨isDecreasingMonomialSet_reedMullerMonomialSet 4 3, hmax,
    ⟨∅, mem_reedMullerMonomialSet.mpr (by simp)⟩, seed, hseed_mem, rfl, rfl, rfl,
    mem_nestedRankLDegDropCodewords.mpr ⟨seed, hseed_mem, mem_ltaOrbit.mpr ⟨1,
      aglFuncRep_lta_one' _⟩⟩,
    by simpa using hammingNorm_nestedSeedPoly (by norm_num) (by norm_num) seed⟩

/-- Exact $\mathrm{LTA}(4, 2)$-orbit size for the $\ell = 1$ seed ($m = 4, r = 3$) with
$h = \{2\}$, $S = \{\{0, 2, 3\}\}$, and $j = 1$ ($\lvert\mathrm{LTA}(4, 2) \cdot P\rvert = 128 =
2^{E}$). -/
theorem card_ltaOrbit_nestedSeedPoly_sample :
    let h : Finset (Fin 4) := {2}
    let S : Finset (Finset (Fin 4)) := {{0, 2, 3}}
    let j : Fin 4 := 1
    (ltaOrbit (nestedSeedPoly h S j)).card = 128 ∧
      2 ^ nestedRankLDegDropExp 3 h S j = 128 := by
  intro h S j
  obtain ⟨_, _, _, seed, _, hh, hS, hj, _, _⟩ := nestedRankLDegDrop_nonvacuity
  have hh' : seed.h = h := hh
  have hS' : seed.S = S := hS
  have hj' : seed.j = j := hj
  have hexp : 2 ^ nestedRankLDegDropExp 3 h S j = 128 := by
    rw [nestedRankLDegDropExp_def, monomialFreedom_def, relativePartitionWeight_def,
      monomialFreedomOn_def]; simp only [monomialFreedomAt_def, h, S, j]; decide
  have hcard : (ltaOrbit (nestedSeedPoly h S j)).card = 128 := by
    rw [← hh', ← hS', ← hj', card_ltaOrbit_nestedSeedPoly_of_nonempty (by norm_num) seed
      (by rw [hS']; exact ⟨{0, 2, 3}, mem_singleton_self _⟩), hh', hS', hj', hexp]
  exact ⟨hcard, hexp⟩

/-- Orbit size lower bound ($m = 5, r = 2, \ell = 2$) for Proposition 3: for $h = \varnothing$,
$S = \{\{0, 1\}, \{2, 3\}\}$, and $j = 4$, $\lvert\mathrm{LTA}(5, 2) \cdot P\rvert = 512 = 2^E$. -/
theorem card_ltaOrbit_nestedSeedPoly_ell_two_lowerBound :
    let h : Finset (Fin 5) := ∅
    let S : Finset (Finset (Fin 5)) := {{0, 1}, {2, 3}}
    let j : Fin 5 := 4
    512 ≤ (ltaOrbit (nestedSeedPoly h S j)).card ∧
      2 ^ nestedRankLDegDropExp 2 h S j = 512 := by
  intro h S j
  let I := reedMullerMonomialSet 5 2
  let seed : NestedRankLDegDropSeed I 2 :=
    { h := h, S := S, j := j
      h_mem := mem_reedMullerMonomialSet.mpr (by decide), h_card := by decide
      S_subset := fun f hf ↦ by
        rcases mem_insert.mp hf with rfl | hf2
        · exact ⟨mem_reedMullerMonomialSet.mpr (by decide), by decide, by decide⟩
        · rw [mem_singleton.mp hf2]
          exact ⟨mem_reedMullerMonomialSet.mpr (by decide), by decide, by decide⟩
      S_pairwise_inter := fun fa hfa fb hfb hne ↦ by
        rcases mem_insert.mp hfa with rfl | hfa2 <;> rcases mem_insert.mp hfb with rfl | hfb2
        · exact (hne rfl).elim
        · rw [mem_singleton.mp hfb2]; decide
        · rw [mem_singleton.mp hfa2]; decide
        · exact (hne ((mem_singleton.mp hfa2).trans (mem_singleton.mp hfb2).symm)).elim
      j_not_mem_h := by decide
      j_disjoint_quad := fun f hf ↦ by
        rcases mem_insert.mp hf with rfl | hf2
        · decide
        · rw [mem_singleton.mp hf2]; decide
      poly_mem := by
        have hpoly : nestedSeedPoly h S j =
            monomialEval {0, 1} + monomialEval {2, 3} + monomialEval {4} := by
          ext x
          have hne : ({0, 1} : Finset (Fin 5)) ∉ ({{2, 3}} : Finset (Finset (Fin 5))) := by decide
          simp only [nestedSeedPoly_apply, h, S, j, prod_empty, one_mul, sum_insert hne,
            sum_singleton, sdiff_empty, Pi.add_apply, monomialEval_apply, prod_singleton]
        rw [hpoly]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
          exact monomialEval_mem_monomialCode_iff.mpr (mem_reedMullerMonomialSet.mpr (by decide)) }
  have hcol0 : symplecticCollisionExp (({0, 1} : Finset (Fin 5)) \ ∅) ({2, 3} \ ∅) = 0 := by
    rw [symplecticCollisionExp_def]; decide
  have hcol1 : symplecticCollisionExp (({2, 3} : Finset (Fin 5)) \ ∅) ({0, 1} \ ∅) = 0 := by
    rw [symplecticCollisionExp_def]; decide
  have hsum_col : (∑ p ∈ S.offDiag with monomialToNat p.1 < monomialToNat p.2,
      symplecticCollisionExp (p.1 \ h) (p.2 \ h)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    rcases mem_offDiag.mp (mem_filter.mp hp).1 with ⟨hp1, hp2, hpne⟩
    rcases mem_insert.mp hp1 with hpa | hpb <;> rcases mem_insert.mp hp2 with hpa' | hpb'
    · exact (hpne (hpa.trans hpa'.symm)).elim
    · rw [hpa, mem_singleton.mp hpb']; exact hcol0
    · rw [mem_singleton.mp hpb, hpa']; exact hcol1
    · exact (hpne ((mem_singleton.mp hpb).trans (mem_singleton.mp hpb').symm)).elim
  have hexp : 2 ^ nestedRankLDegDropExp 2 h S j = 512 := by
    rw [nestedRankLDegDropExp_def, hsum_col, monomialFreedom_def, relativePartitionWeight_def,
      monomialFreedomOn_def]; simp only [monomialFreedomAt_def, h, S, j]; decide
  have hcard : (ltaOrbit (nestedSeedPoly h S j)).card = 512 := by
    rw [card_ltaOrbit_nestedSeedPoly_of_nonempty (by norm_num) seed ⟨{0, 1}, mem_insert_self _ _⟩,
      hexp]
  exact ⟨hcard.ge, hexp⟩

end NestedRankLDegDropEnumeration

end Papers.arxiv_2601_10362
