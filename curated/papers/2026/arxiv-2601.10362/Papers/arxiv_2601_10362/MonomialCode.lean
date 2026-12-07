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

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import PaperLib.InformationTheory.Coding.DecreasingMonomial.MinimumWeight
public import PaperLib.RingTheory.MvPolynomial.BooleanRing

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Monomial Representation, Decreasing Monomial Codes, and LTA Orbits

This module formalizes Section II of `arXiv:2601.10362v1` on top of the
canonical `PaperLib` and `TauCeti` binary decreasing-monomial, Boolean polynomial ring, and
Reed–Muller coding carriers (`MvPolynomial.fieldEqIdeal`, `MvPolynomial.BooleanPolynomialRing`,
`MvPolynomial.BooleanPolynomialRing.equivFun`, `BooleanFunction.anfCoeff`,
`InformationTheory.monomialEval`, `InformationTheory.monomialCode`,
`InformationTheory.monomialRelLE`, `InformationTheory.IsDecreasingMonomialSet`,
`InformationTheory.lowerTriangularAffineSubgroup`, `InformationTheory.monomialFreedom`,
`TauCeti.reedMullerCode`, and `Set.hammingMinDist`), under standard Lean axioms.

## Main declarations

* `booleanIdeal`, `booleanIdeal_def`, `BooleanPolyRing`, `booleanRingEvalEquiv`,
  `booleanRingEvalEquiv_mk`, `booleanRingEvalEquiv_mk_monomialMvPoly`,
  `booleanRingEvalEquiv_mul`, `booleanRingEvalEquiv_one`: the Boolean quotient ring
  $\mathbb{R}_m = \mathbb{F}_2[x_0, \dots, x_{m-1}] / \langle x_j^2 - x_j \rangle$ and the
  evaluation ring isomorphism $\mathrm{ev} : \mathbb{R}_m \xrightarrow{\sim} \mathbb{F}_2^{2^m}$,
  reusing `MvPolynomial.BooleanPolynomialRing` and `MvPolynomial.BooleanPolynomialRing.equivFun`.
* `monomialEval_singleton`, `monomialEval_union_of_disjoint`, `monomialEval_union`,
  `monomialEval_mul_self`, `monomialEval_injective`: algebraic identities and injectivity for
  `InformationTheory.monomialEval` (together with `InformationTheory.hammingNorm_monomialEval`).
* `booleanPolyEval`, `booleanPolyEval_def`, `booleanPolyEval_apply`, `booleanPolyCoeff`,
  `booleanPolyCoeff_def`, `booleanPolyCoeff_apply`, `booleanPolyCoeff_booleanPolyEval`,
  `booleanPolyEval_booleanPolyCoeff`, `booleanPolyEvalLinearEquiv`,
  `booleanPolyEvalLinearEquiv_apply`, `booleanPolyEvalLinearEquiv_symm_apply`: characteristic-2
  Möbius inversion on Boolean functions via `BooleanFunction.anfCoeff` and
  `BooleanFunction.anfPoly`.
* `maxMonomialDeg`, `maxMonomialDeg_def`, `mem_monomialCode_iff`, `card_le_maxMonomialDeg`,
  `le_hammingNorm_of_mem_monomialCode`, `hammingMinDist_monomialCode_eq`,
  `exists_mem_monomialCode_hammingNorm_eq_minDist`: maximum degree $r^+(\mathcal{C})$ and
  minimum distance $d_{\min}(\mathcal{C}(\mathcal{I})) = 2^{m - r^+(\mathcal{C})}$ via
  `Set.hammingMinDist`.
* `monomialRelLE_iff_exists_inj`, `monomialRelLE_erase_insert`, `reedMullerMonomialSet`,
  `reedMullerMonomialSet_def`, `mem_reedMullerMonomialSet`,
  `isDecreasingMonomialSet_reedMullerMonomialSet`, `monomialCode_reedMullerMonomialSet_eq`:
  variable-matching characterization of `InformationTheory.monomialRelLE` and Reed–Muller
  decreasing sets.
* `ltaOfParams`, `aglLinearPartHom_ltaOfParams`, `aglTranslationVec_ltaOfParams`,
  `aglActVec_ltaOfParams`, `ltaEquivParams`, `ltaEquivParams_apply`,
  `ltaEquivParams_symm_apply`, `lta_card_eq`, `hammingNorm_aglFuncRep_lta`,
  `ltaAct_monomialEval_mem_monomialCode`, `ltaAct_mem_monomialCode`: explicit parameter
  coordinates, cardinality, weight preservation, and decreasing-code invariance for
  $\mathrm{LTA}(m, 2) = \mathrm{InformationTheory.lowerTriangularAffineSubgroup}\, m$.
* `relativePartitionWeight`, `relativePartitionWeight_def`,
  `relativePartitionWeight_empty_right`, `relativePartitionWeight_self`,
  `relativePartitionWeight_eq_sum_card_notMem`, `monomialFreedom_eq_sum_card_notMem`,
  `monomialFreedom_add_relativePartitionWeight_singleton`: partition weights $\lvert\lambda_f\rvert$
  and $\lvert\lambda_f(g)\rvert$.
* `ltaOrbit`, `ltaOrbit_def`, `mem_ltaOrbit`, `card_ltaOrbit_monomialEval`,
  `disjoint_ltaOrbit_monomialEval_of_card_eq`,
  `exists_maxDeg_mem_ltaOrbit_of_hammingNorm_eq_minDist`: single-monomial LTA orbit size
  $2^{\deg(f) + \lvert\lambda_f\rvert}$, pairwise disjointness at equal degree, and generation of
  all minimum-weight codewords of a decreasing monomial code.

## Source correspondence

* Section II, Subsection II-A (Boolean functions and monomials),
  Equation (1) -> `booleanIdeal`, `BooleanPolyRing`,
  `booleanRingEvalEquiv`, `booleanRingEvalEquiv_mk_monomialMvPoly`, `monomialEval_union`,
  `monomialEval_mul_self`, `monomialEval_injective`, `booleanPolyEval`, `booleanPolyCoeff`,
  `booleanPolyEvalLinearEquiv`, `InformationTheory.hammingNorm_monomialEval`.
* Section II, Subsection II-B (Monomial codes and decreasing sets), Definition 1 (Monomial code)
  and Definition 2 (Decreasing set and decreasing monomial code) -> `maxMonomialDeg`,
  `le_hammingNorm_of_mem_monomialCode`, `hammingMinDist_monomialCode_eq`,
  `exists_mem_monomialCode_hammingNorm_eq_minDist`, `monomialRelLE_iff_exists_inj`,
  `monomialRelLE_erase_insert`, `reedMullerMonomialSet`,
  `isDecreasingMonomialSet_reedMullerMonomialSet`, `monomialCode_reedMullerMonomialSet_eq`.
* Section II, Subsection II-C (LTA group and orbits), Definition 3 (Partition weights
  $\lvert\lambda_f\rvert$ and $\lvert\lambda_f(g)\rvert$), Equation (2) -> `ltaOfParams`,
  `ltaEquivParams`, `lta_card_eq`,
  `hammingNorm_aglFuncRep_lta`, `ltaAct_monomialEval_mem_monomialCode`, `ltaAct_mem_monomialCode`,
  `relativePartitionWeight`, `relativePartitionWeight_eq_sum_card_notMem`,
  `monomialFreedom_eq_sum_card_notMem`, `monomialFreedom_add_relativePartitionWeight_singleton`,
  `ltaOrbit`, `card_ltaOrbit_monomialEval`, `disjoint_ltaOrbit_monomialEval_of_card_eq`,
  `exists_maxDeg_mem_ltaOrbit_of_hammingNorm_eq_minDist`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10362

open Finset Function InformationTheory TauCeti
open scoped BigOperators

/-! ### 1. Boolean quotient ring, monomial evaluation, and Möbius inversion -/

section BooleanMonomials

private lemma zmod_two_mul_self : ∀ z : ZMod 2, z * z = z := by
  decide

private lemma zmod_two_add_self : ∀ z : ZMod 2, z + z = 0 := by
  decide

private lemma zmod_two_mul_eq_one_iff : ∀ u v : ZMod 2, u * v = 1 ↔ u = 1 ∧ v = 1 := by
  decide

private lemma zmod_two_prod_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, f i = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, zmod_two_mul_eq_one_iff, ih, forall_mem_insert]

/-- The Boolean quotient ideal $\langle x_0^2 - x_0, \dots, x_{m-1}^2 - x_{m-1} \rangle$ in
$\mathbb{F}_2[x_0, \dots, x_{m-1}]$, reusing `MvPolynomial.fieldEqIdeal`. -/
noncomputable abbrev booleanIdeal (m : ℕ) : Ideal (MvPolynomial (Fin m) (ZMod 2)) :=
  MvPolynomial.fieldEqIdeal (ZMod 2) m

/-- Definitional formula for `booleanIdeal`. -/
theorem booleanIdeal_def (m : ℕ) :
    booleanIdeal m =
      Ideal.span (Set.range fun j : Fin m ↦ MvPolynomial.X j ^ 2 - MvPolynomial.X j) :=
  MvPolynomial.fieldEqIdeal_def (ZMod 2) m

/-- The Boolean quotient ring $\mathbb{R}_m = \mathbb{F}_2[x_0, \dots, x_{m-1}] /
\langle x_j^2 - x_j \rangle_{j=0}^{m-1}$, reusing `MvPolynomial.BooleanPolynomialRing`. -/
abbrev BooleanPolyRing (m : ℕ) :=
  MvPolynomial.BooleanPolynomialRing (ZMod 2) m

/-- The evaluation isomorphism $\mathrm{ev} : \mathbb{R}_m \xrightarrow{\sim} \mathbb{F}_2^{2^m}$
from the Boolean quotient ring to $\mathbb{F}_2$-valued Boolean functions, reusing
`MvPolynomial.BooleanPolynomialRing.equivFun`. -/
noncomputable abbrev booleanRingEvalEquiv (m : ℕ) :
    BooleanPolyRing m ≃+* ((Fin m → ZMod 2) → ZMod 2) :=
  MvPolynomial.BooleanPolynomialRing.equivFun m

/-- Evaluating a coset `Ideal.Quotient.mk (booleanIdeal m) p` under `booleanRingEvalEquiv`
agrees with `TauCeti.evalFuncLinearMap (ZMod 2) m p`. -/
@[simp]
theorem booleanRingEvalEquiv_mk {m : ℕ} (p : MvPolynomial (Fin m) (ZMod 2)) :
    booleanRingEvalEquiv m (Ideal.Quotient.mk (booleanIdeal m) p) =
      evalFuncLinearMap (ZMod 2) m p := by
  ext x
  change MvPolynomial.BooleanPolynomialRing.equivFun m
      (MvPolynomial.BooleanPolynomialRing.mk (ZMod 2) m p) x =
    evalFuncLinearMap (ZMod 2) m p x
  rw [MvPolynomial.BooleanPolynomialRing.equivFun_apply,
    MvPolynomial.BooleanPolynomialRing.evalZMod_mk, evalFuncLinearMap_apply]

/-- The evaluation isomorphism sends the quotient class of `InformationTheory.monomialMvPoly A` to
`InformationTheory.monomialEval A`. -/
theorem booleanRingEvalEquiv_mk_monomialMvPoly {m : ℕ} (A : Finset (Fin m)) :
    booleanRingEvalEquiv m (Ideal.Quotient.mk (booleanIdeal m) (monomialMvPoly A)) =
      monomialEval A := by
  rw [booleanRingEvalEquiv_mk]
  ext x
  rw [evalFuncLinearMap_apply, eval_monomialMvPoly]

/-- `booleanRingEvalEquiv` preserves multiplication on $\mathbb{R}_m$. -/
theorem booleanRingEvalEquiv_mul {m : ℕ} (x y : BooleanPolyRing m) :
    booleanRingEvalEquiv m (x * y) = booleanRingEvalEquiv m x * booleanRingEvalEquiv m y :=
  map_mul (booleanRingEvalEquiv m) x y

/-- `booleanRingEvalEquiv` maps `1 : BooleanPolyRing m` to `1`. -/
theorem booleanRingEvalEquiv_one {m : ℕ} :
    booleanRingEvalEquiv m 1 = 1 :=
  map_one (booleanRingEvalEquiv m)

/-- Evaluating a singleton monomial $\{j\}$ gives the coordinate projection $x \mapsto x_j$. -/
theorem monomialEval_singleton {m : ℕ} (j : Fin m) :
    monomialEval ({j} : Finset (Fin m)) = fun x : Fin m → ZMod 2 ↦ x j := by
  ext x
  simp

/-- For disjoint variable supports $A$ and $B$, `monomialEval (A ∪ B)` is the pointwise product of
`monomialEval A` and `monomialEval B`. -/
theorem monomialEval_union_of_disjoint {m : ℕ} {A B : Finset (Fin m)} (h : Disjoint A B) :
    monomialEval (A ∪ B) = monomialEval A * monomialEval B := by
  ext x
  simp [prod_union h]

/-- In $\mathbb{R}_m$, multiplying two square-free monomials takes the union of their variable
supports. -/
theorem monomialEval_union {m : ℕ} (A B : Finset (Fin m)) :
    monomialEval (A ∪ B) = monomialEval A * monomialEval B := by
  ext x
  simp only [Pi.mul_apply, monomialEval_apply]
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [insert_union, prod_insert ha]
    by_cases haB : a ∈ B
    · have haAB : a ∈ A ∪ B := mem_union_right A haB
      rw [insert_eq_of_mem haAB, ih]
      have hB : ∏ j ∈ B, x j = x a * ∏ j ∈ B.erase a, x j :=
        (mul_prod_erase B _ haB).symm
      calc
        (∏ j ∈ A, x j) * ∏ j ∈ B, x j
          = (∏ j ∈ A, x j) * (x a * ∏ j ∈ B.erase a, x j) := by rw [hB]
        _ = (x a * x a) * (∏ j ∈ A, x j) * ∏ j ∈ B.erase a, x j := by
          rw [zmod_two_mul_self (x a)]
          ring
        _ = (x a * ∏ j ∈ A, x j) * (x a * ∏ j ∈ B.erase a, x j) := by ring
        _ = (x a * ∏ j ∈ A, x j) * ∏ j ∈ B, x j := by rw [← hB]
    · have haAB : a ∉ A ∪ B := by simp [ha, haB]
      rw [prod_insert haAB, ih, mul_assoc]

/-- Every binary square-free monomial evaluation is idempotent: `f * f = f`. -/
theorem monomialEval_mul_self {m : ℕ} (A : Finset (Fin m)) :
    monomialEval A * monomialEval A = monomialEval A := by
  rw [← monomialEval_union, union_idempotent]

/-- Distinct variable subsets define distinct Boolean monomial functions on $\mathbb{F}_2^m$. -/
theorem monomialEval_injective {m : ℕ} :
    Function.Injective (monomialEval (m := m)) :=
  (linearIndependent_monomialEval m).injective

/-- Evaluation map sending a monomial coefficient vector `c : Finset (Fin m) → ZMod 2` to the
Boolean function $x \mapsto \sum_{A \subseteq \{0, \dots, m-1\}} c_A \prod_{j \in A} x_j$. -/
def booleanPolyEval {m : ℕ} (c : Finset (Fin m) → ZMod 2) (x : Fin m → ZMod 2) : ZMod 2 :=
  ∑ A : Finset (Fin m), c A * monomialEval A x

/-- Definitional formula for `booleanPolyEval`. -/
theorem booleanPolyEval_def {m : ℕ} (c : Finset (Fin m) → ZMod 2) :
    booleanPolyEval c = fun x : Fin m → ZMod 2 ↦ ∑ A : Finset (Fin m), c A * monomialEval A x := by
  rfl

@[simp, grind =]
theorem booleanPolyEval_apply {m : ℕ} (c : Finset (Fin m) → ZMod 2) (x : Fin m → ZMod 2) :
    booleanPolyEval c x = ∑ A : Finset (Fin m), c A * monomialEval A x := by
  rfl

/-- Characteristic-2 Möbius inversion extracting the monomial coefficient $c_A$ of a Boolean
function $P$ via $c_A = \sum_{B \subseteq A} P(\mathbf{1}_B)$, reusing
`BooleanFunction.anfCoeff`. -/
abbrev booleanPolyCoeff {m : ℕ} (P : (Fin m → ZMod 2) → ZMod 2) (A : Finset (Fin m)) : ZMod 2 :=
  BooleanFunction.anfCoeff P A

/-- Definitional formula for `booleanPolyCoeff`. -/
theorem booleanPolyCoeff_def {m : ℕ} (P : (Fin m → ZMod 2) → ZMod 2) :
    booleanPolyCoeff P =
      fun A : Finset (Fin m) ↦ ∑ B ∈ A.powerset, P (fun j ↦ if j ∈ B then 1 else 0) := by
  ext A
  exact BooleanFunction.anfCoeff_def P A

/-- Applying `booleanPolyCoeff P` at $A$ yields $\sum_{B \subseteq A} P(\mathbf{1}_B)$. -/
@[simp, grind =]
theorem booleanPolyCoeff_apply {m : ℕ} (P : (Fin m → ZMod 2) → ZMod 2) (A : Finset (Fin m)) :
    booleanPolyCoeff P A = ∑ B ∈ A.powerset, P (fun j ↦ if j ∈ B then 1 else 0) :=
  BooleanFunction.anfCoeff_def P A

private noncomputable def multilinearDeg {m : ℕ} (A : Finset (Fin m)) : Fin m →₀ ℕ :=
  ∑ i ∈ A, Finsupp.single i 1

private lemma multilinearDeg_apply {m : ℕ} (A : Finset (Fin m)) (j : Fin m) :
    multilinearDeg A j = if j ∈ A then 1 else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [multilinearDeg]
  | insert a A ha ih =>
    have hdeg : multilinearDeg (insert a A) = Finsupp.single a 1 + multilinearDeg A := by
      simp [multilinearDeg, sum_insert ha]
    rw [hdeg, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hja : a = j
    · subst hja
      simp [ha]
    · simp [hja, Ne.symm hja]

private lemma multilinearDeg_injective {m : ℕ} :
    Function.Injective (multilinearDeg (m := m)) := by
  intro A B hAB
  ext j
  have hj := congr_arg (fun d : Fin m →₀ ℕ ↦ d j) hAB
  rw [multilinearDeg_apply, multilinearDeg_apply] at hj
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp_all

private lemma prod_X_eq_monomial_multilinearDeg {m : ℕ} (A : Finset (Fin m)) :
    (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))) =
      MvPolynomial.monomial (multilinearDeg A) 1 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [multilinearDeg]
  | insert a A ha ih =>
    have hdeg : multilinearDeg (insert a A) = Finsupp.single a 1 + multilinearDeg A := by
      simp [multilinearDeg, sum_insert ha]
    rw [prod_insert ha, ih, hdeg]
    change MvPolynomial.monomial (Finsupp.single a 1) (1 : ZMod 2) *
        MvPolynomial.monomial (multilinearDeg A) 1 =
      MvPolynomial.monomial (Finsupp.single a 1 + multilinearDeg A) 1
    rw [MvPolynomial.monomial_mul_monomial, mul_one]

private lemma c_mul_prod_X_eq_monomial {m : ℕ} (a : ZMod 2) (A : Finset (Fin m)) :
    MvPolynomial.C a * (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))) =
      MvPolynomial.monomial (multilinearDeg A) a := by
  rw [prod_X_eq_monomial_multilinearDeg, MvPolynomial.C_mul_monomial, mul_one]

/-- Characteristic-2 Möbius inversion recovers the coefficient vector `c` from
`booleanPolyEval c`. -/
@[simp]
theorem booleanPolyCoeff_booleanPolyEval {m : ℕ} (c : Finset (Fin m) → ZMod 2) :
    booleanPolyCoeff (booleanPolyEval c) = c := by
  let p : MvPolynomial (Fin m) (ZMod 2) :=
    ∑ A : Finset (Fin m), MvPolynomial.C (c A) * ∏ i ∈ A, MvPolynomial.X i
  have hp_eq : p = ∑ A : Finset (Fin m), MvPolynomial.monomial (multilinearDeg A) (c A) :=
    sum_congr rfl fun A _ ↦ c_mul_prod_X_eq_monomial (c A) A
  have hp_ml : BooleanFunction.IsMultilinearPoly p := by
    rw [BooleanFunction.isMultilinearPoly_iff]
    intro d hd i
    rw [MvPolynomial.mem_support_iff, hp_eq, MvPolynomial.coeff_sum] at hd
    obtain ⟨A, -, hA⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [MvPolynomial.coeff_monomial] at hA
    split_ifs at hA with hAd
    · rw [← hAd, multilinearDeg_apply]
      split_ifs <;> omega
    · exact absurd rfl hA
  have hp_eval : ∀ x : Fin m → ZMod 2, MvPolynomial.eval x p = booleanPolyEval c x := by
    intro x
    simp [p, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      booleanPolyEval_apply, monomialEval_apply]
  have hanf_eq : BooleanFunction.anfPoly (booleanPolyEval c) = p :=
    BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
      (BooleanFunction.isMultilinearPoly_anfPoly _) hp_ml fun x ↦ by
        rw [BooleanFunction.eval_anfPoly, hp_eval]
  ext A
  have hcoeff := congr_arg (fun q : MvPolynomial (Fin m) (ZMod 2) ↦ q.coeff (multilinearDeg A))
    hanf_eq
  rw [BooleanFunction.anfPoly_def] at hcoeff
  have h_lhs :
      (∑ S : Finset (Fin m),
          MvPolynomial.C (BooleanFunction.anfCoeff (booleanPolyEval c) S) *
            ∏ i ∈ S, MvPolynomial.X i).coeff (multilinearDeg A) =
        BooleanFunction.anfCoeff (booleanPolyEval c) A := by
    simp_rw [c_mul_prod_X_eq_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single A
      (fun S _ hSA ↦ by simp [show multilinearDeg S ≠ multilinearDeg A from
        fun h ↦ hSA (multilinearDeg_injective h)])
      (fun hA ↦ absurd (mem_univ A) hA)]
    simp
  have h_rhs :
      p.coeff (multilinearDeg A) = c A := by
    rw [hp_eq]
    simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single A
      (fun S _ hSA ↦ by simp [show multilinearDeg S ≠ multilinearDeg A from
        fun h ↦ hSA (multilinearDeg_injective h)])
      (fun hA ↦ absurd (mem_univ A) hA)]
    simp
  rw [h_lhs, h_rhs] at hcoeff
  exact hcoeff

/-- Evaluating the Möbius coefficients `booleanPolyCoeff P` reproduces the Boolean function `P`. -/
@[simp]
theorem booleanPolyEval_booleanPolyCoeff {m : ℕ} (P : (Fin m → ZMod 2) → ZMod 2) :
    booleanPolyEval (booleanPolyCoeff P) = P := by
  ext x
  have h := BooleanFunction.eval_anfPoly P x
  simpa [BooleanFunction.anfPoly_def, booleanPolyEval_apply, monomialEval_apply] using h

/-- The linear equivalence between monomial coefficient vectors and Boolean functions via
`booleanPolyEval` and Möbius inversion `booleanPolyCoeff`. -/
def booleanPolyEvalLinearEquiv (m : ℕ) :
    (Finset (Fin m) → ZMod 2) ≃ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) where
  toFun := booleanPolyEval
  invFun := booleanPolyCoeff
  map_add' c₁ c₂ := by
    ext x
    simp [booleanPolyEval, add_mul, sum_add_distrib]
  map_smul' r c := by
    ext x
    simp [booleanPolyEval, mul_sum, mul_assoc]
  left_inv := booleanPolyCoeff_booleanPolyEval
  right_inv := booleanPolyEval_booleanPolyCoeff

@[simp]
theorem booleanPolyEvalLinearEquiv_apply (m : ℕ) (c : Finset (Fin m) → ZMod 2) :
    booleanPolyEvalLinearEquiv m c = booleanPolyEval c := by
  rfl

@[simp]
theorem booleanPolyEvalLinearEquiv_symm_apply (m : ℕ) (P : (Fin m → ZMod 2) → ZMod 2) :
    (booleanPolyEvalLinearEquiv m).symm P = booleanPolyCoeff P := by
  rfl

end BooleanMonomials

/-! ### 2. Monomial codes, minimum distance, and decreasing monomial sets -/

section MonomialCodes

/-- The maximum degree $r^+(\mathcal{C}) = \max_{f \in \mathcal{I}} \deg(f)$ of a monomial set
$\mathcal{I}$. -/
def maxMonomialDeg {m : ℕ} (I : Finset (Finset (Fin m))) : ℕ :=
  I.sup Finset.card

/-- Definitional formula for `maxMonomialDeg`. -/
theorem maxMonomialDeg_def {m : ℕ} (I : Finset (Finset (Fin m))) :
    maxMonomialDeg I = I.sup Finset.card := by
  rfl

/-- Every monomial in $\mathcal{I}$ has degree at most `maxMonomialDeg I`. -/
theorem card_le_maxMonomialDeg {m : ℕ} {I : Finset (Finset (Fin m))} {f : Finset (Fin m)}
    (hf : f ∈ I) :
    f.card ≤ maxMonomialDeg I :=
  le_sup hf

/-- A Boolean function $P$ belongs to the monomial code `InformationTheory.monomialCode I` if and
only if it is an $\mathbb{F}_2$-linear combination of evaluations of monomials in $\mathcal{I}$. -/
theorem mem_monomialCode_iff {m : ℕ} {I : Finset (Finset (Fin m))}
    {P : (Fin m → ZMod 2) → ZMod 2} :
    P ∈ monomialCode I ↔
      ∃ c : Finset (Fin m) → ZMod 2, ∑ A ∈ I, c A • monomialEval A = P := by
  constructor
  · intro hP
    rw [monomialCode_def] at hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨A, hA, rfl⟩
      rw [mem_coe] at hA
      refine ⟨fun B ↦ if B = A then 1 else 0, ?_⟩
      simp [ite_smul, hA]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨cx, rfl⟩
      rcases ihy with ⟨cy, rfl⟩
      exact ⟨cx + cy, by simp [add_smul, sum_add_distrib]⟩
    | smul a x _ ihx =>
      rcases ihx with ⟨cx, rfl⟩
      refine ⟨a • cx, ?_⟩
      rw [smul_sum]
      refine sum_congr rfl fun A _ ↦ ?_
      simp [mul_smul]
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun A hA ↦
      Submodule.smul_mem _ _ (monomialEval_mem_monomialCode_iff.mpr hA)

/-- Every nonzero codeword in `monomialCode I` has Hamming weight at least
$2^{m - r^+(\mathcal{C})}$. -/
theorem le_hammingNorm_of_mem_monomialCode {m : ℕ} {I : Finset (Finset (Fin m))}
    {P : (Fin m → ZMod 2) → ZMod 2} (hP : P ∈ monomialCode I) (hP0 : P ≠ 0) :
    2 ^ (m - maxMonomialDeg I) ≤ hammingNorm P := by
  have hrm : maxMonomialDeg I ≤ m :=
    Finset.sup_le fun S _ ↦ by simpa using Finset.card_le_univ S
  have hsub : monomialCode I ≤ reedMullerCode (ZMod 2) (maxMonomialDeg I : ℤ) m :=
    monomialCode_le_reedMullerCode fun S hS ↦ card_le_maxMonomialDeg hS
  exact TauCeti.le_hammingNorm_of_mem_reedMullerCode_zmod_two hrm (hsub hP) hP0

/-- Minimum distance formula $d_{\min}(\mathcal{C}(\mathcal{I})) = 2^{m - r^+(\mathcal{C})}$ for
any nonempty monomial set $\mathcal{I}$ (without requiring $\mathcal{I}$ to be decreasing). -/
theorem hammingMinDist_monomialCode_eq {m : ℕ} {I : Finset (Finset (Fin m))}
    (hI : I.Nonempty) :
    Set.hammingMinDist (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)) =
      2 ^ (m - maxMonomialDeg I) := by
  obtain ⟨f, hfI, hf_sup⟩ := exists_mem_eq_sup I hI Finset.card
  have hw_mem : monomialEval f ∈ monomialCode I := monomialEval_mem_monomialCode_iff.mpr hfI
  have hw0 : monomialEval f ≠ 0 := by
    intro h0
    have h1 : monomialEval f (fun _ ↦ 1) = 0 := congr_fun h0 (fun _ ↦ 1)
    simp at h1
  have hw_norm : hammingNorm (monomialEval f) = 2 ^ (m - maxMonomialDeg I) := by
    rw [InformationTheory.hammingNorm_monomialEval, maxMonomialDeg_def, hf_sup]
  have hne_bot : (monomialCode I).toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hmem' : monomialEval f ∈ (monomialCode I).toAddSubgroup := hw_mem
    rw [hbot, AddSubgroup.mem_bot] at hmem'
    exact hw0 hmem'
  refine le_antisymm ?_ ?_
  · rw [← hw_norm]
    exact Set.hammingMinDist_le_hammingNorm (monomialCode I).zero_mem hw_mem hw0
  · exact (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun P hP hP0 ↦
      le_hammingNorm_of_mem_monomialCode hP hP0

/-- For any nonempty monomial set $\mathcal{I}$, there exists a nonzero codeword in
$\mathcal{C}(\mathcal{I})$ achieving Hamming weight `Set.hammingMinDist`. -/
theorem exists_mem_monomialCode_hammingNorm_eq_minDist {m : ℕ} {I : Finset (Finset (Fin m))}
    (hI : I.Nonempty) :
    ∃ P ∈ monomialCode I, P ≠ 0 ∧
      hammingNorm P = Set.hammingMinDist (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)) := by
  obtain ⟨f, hfI, hf_sup⟩ := exists_mem_eq_sup I hI Finset.card
  refine ⟨monomialEval f, monomialEval_mem_monomialCode_iff.mpr hfI, ?_, ?_⟩
  · intro h0
    have h1 : monomialEval f (fun _ ↦ 1) = 0 := congr_fun h0 (fun _ ↦ 1)
    simp at h1
  · rw [InformationTheory.hammingNorm_monomialEval, hammingMinDist_monomialCode_eq hI,
      maxMonomialDeg_def, hf_sup]

/-- Variable-matching characterization of `InformationTheory.monomialRelLE`: $f \preceq g$ if and
only if there is an injective variable map $\varphi : f \to g$ with $i \le \varphi(i)$ for every
$i \in f$. -/
theorem monomialRelLE_iff_exists_inj {m : ℕ} {f g : Finset (Fin m)} :
    monomialRelLE f g ↔
      ∃ φ : f → g, Function.Injective φ ∧ ∀ i : f, (i : Fin m) ≤ (φ i : Fin m) := by
  constructor
  · intro h
    rw [monomialRelLE_def] at h
    rcases h with ⟨gStar, hsh, hsub⟩
    obtain ⟨hcard, hk⟩ := monomialShiftLE_iff_orderEmb.mp hsh
    let e := f.orderIsoOfFin rfl
    refine ⟨fun i ↦ ⟨gStar.orderEmbOfFin hcard.symm (e.symm i),
      hsub (Finset.orderEmbOfFin_mem gStar hcard.symm (e.symm i))⟩, ?_, ?_⟩
    · intro i₁ i₂ h_eq
      exact e.symm.injective ((gStar.orderEmbOfFin hcard.symm).injective (Subtype.mk.inj h_eq))
    · intro i
      have hi_eq : (i : Fin m) = f.orderEmbOfFin rfl (e.symm i) := by
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val (e.apply_symm_apply i).symm
      rw [hi_eq]
      exact hk (e.symm i)
  · rintro ⟨φ, hφ_inj, hφ_le⟩
    let gStar : Finset (Fin m) := Finset.univ.image fun i : f ↦ (φ i).1
    have h_inj : Function.Injective fun i : f ↦ (φ i).1 := Subtype.coe_injective.comp hφ_inj
    refine ⟨gStar, ⟨?_, fun t ↦ ?_⟩, ?_⟩
    · simp [gStar, Finset.card_image_of_injective _ h_inj]
    · have hfilt : gStar.filter (· ≤ t) =
          (Finset.univ.filter fun i : f ↦ (φ i).1 ≤ t).image fun i : f ↦ (φ i).1 := by
        ext y
        simp only [gStar, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨i, hi⟩, hyt⟩ ↦ ⟨i, hi.symm ▸ hyt, hi⟩,
          fun ⟨i, hit, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hit⟩⟩
      rw [hfilt, Finset.card_image_of_injective _ h_inj]
      have hsub : (Finset.univ.filter fun i : f ↦ (φ i).1 ≤ t) ⊆
          Finset.univ.filter fun i : f ↦ (i : Fin m) ≤ t := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, le_trans (hφ_le i) hi.2⟩
      have h_f : (Finset.univ.filter fun i : f ↦ (i : Fin m) ≤ t).card =
          (f.filter (· ≤ t)).card := by
        have himg : f.filter (· ≤ t) =
            (Finset.univ.filter fun i : f ↦ (i : Fin m) ≤ t).image Subtype.val := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hyf, hyt⟩ ↦ ⟨⟨y, hyf⟩, hyt, rfl⟩, fun ⟨i, hit, hi⟩ ↦ hi ▸ ⟨i.2, hit⟩⟩
        rw [himg, Finset.card_image_of_injective _ Subtype.coe_injective]
      rw [← h_f]
      exact Finset.card_le_card hsub
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact (φ i).2

/-- Replacing a variable $x_i$ ($i \in f$) by a variable $x_j$ with $j \le i$ produces a monomial
below $f$ in `InformationTheory.monomialRelLE`. -/
theorem monomialRelLE_erase_insert {m : ℕ} {f : Finset (Fin m)} {i j : Fin m} (hi : i ∈ f)
    (hij : j ≤ i) :
    monomialRelLE (insert j (f.erase i)) f := by
  by_cases hj : j ∈ f.erase i
  · rw [insert_eq_of_mem hj]
    exact monomialRelLE_of_subset (erase_subset i f)
  · rw [monomialRelLE_iff_exists_inj]
    refine ⟨fun k ↦
      if hkj : (k : Fin m) = j then ⟨i, hi⟩
      else ⟨k.1, mem_of_mem_erase ((mem_insert.mp k.2).resolve_left hkj)⟩, ?_, ?_⟩
    · intro k₁ k₂ h_eq
      apply Subtype.ext
      by_cases h1 : (k₁ : Fin m) = j <;> by_cases h2 : (k₂ : Fin m) = j
      · rw [h1, h2]
      · simp only [h1, ↓reduceDIte, h2, Subtype.mk.injEq] at h_eq
        have hk₂_erase : (k₂ : Fin m) ∈ f.erase i := (mem_insert.mp k₂.2).resolve_left h2
        exact ((mem_erase.mp hk₂_erase).1 h_eq.symm).elim
      · simp only [h1, ↓reduceDIte, h2, Subtype.mk.injEq] at h_eq
        have hk₁_erase : (k₁ : Fin m) ∈ f.erase i := (mem_insert.mp k₁.2).resolve_left h1
        exact ((mem_erase.mp hk₁_erase).1 h_eq).elim
      · simp only [h1, ↓reduceDIte, h2, Subtype.mk.injEq] at h_eq
        exact h_eq
    · intro k
      by_cases hkj : (k : Fin m) = j
      · simp [hkj, hij]
      · simp [hkj]

/-- The generating monomial set $\mathcal{I}_{\mathrm{RM}}(r, m) = \{f \in \mathcal{M}_m \mid
\deg(f) \le r\}$ of the binary Reed–Muller code $\mathrm{RM}(r, m)$. -/
def reedMullerMonomialSet (m r : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun f : Finset (Fin m) ↦ f.card ≤ r)

/-- Definitional formula for `reedMullerMonomialSet`. -/
theorem reedMullerMonomialSet_def (m r : ℕ) :
    reedMullerMonomialSet m r = Finset.univ.filter (fun f : Finset (Fin m) ↦ f.card ≤ r) := by
  rfl

@[simp, grind =]
theorem mem_reedMullerMonomialSet {m r : ℕ} {f : Finset (Fin m)} :
    f ∈ reedMullerMonomialSet m r ↔ f.card ≤ r := by
  simp [reedMullerMonomialSet]

/-- The Reed–Muller monomial set `reedMullerMonomialSet m r` is decreasing. -/
theorem isDecreasingMonomialSet_reedMullerMonomialSet (m r : ℕ) :
    IsDecreasingMonomialSet (reedMullerMonomialSet m r) :=
  isDecreasingMonomialSet_filter_card_le m r

/-- Identification of the monomial code generated by `reedMullerMonomialSet m r` with the binary
Reed–Muller code `TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem monomialCode_reedMullerMonomialSet_eq (m r : ℕ) :
    (monomialCode (reedMullerMonomialSet m r) : LinearCode (ZMod 2) (Fin m → ZMod 2)) =
      reedMullerCode (ZMod 2) (r : ℤ) m :=
  monomialCode_filter_card_le_eq_reedMullerCode m r

end MonomialCodes

/-! ### 3. $\mathrm{LTA}(m, 2)$, partition weights, and single-monomial orbits -/

section LTAGroupAndOrbits

/-- Construct an element of `InformationTheory.lowerTriangularAffineSubgroup m` from its strictly
upper-triangular coefficients `b` (indexed by `(j, i)` with `i < j`) and translation vector
`eps`. -/
noncomputable def ltaOfParams {m : ℕ}
    (b : (p : Σ j : Fin m, Finset.Iio j) → ZMod 2) (eps : Fin m → ZMod 2) :
    lowerTriangularAffineSubgroup m :=
  let B : Matrix (Fin m) (Fin m) (ZMod 2) := Matrix.of fun i j ↦
    if i = j then 1 else if h : i ∈ Finset.Iio j then b ⟨j, ⟨i, h⟩⟩ else 0
  have hB_lt : ∀ i j : Fin m, j < i → B i j = 0 := by
    intro i j hji
    have hne : i ≠ j := ne_of_gt hji
    simp [B, hne, not_lt_of_gt hji]
  have hB_diag : ∀ i : Fin m, B i i = 1 := fun i ↦ by simp [B]
  have hdet : B.det = 1 := by
    have htri : B.BlockTriangular id := fun i j hji ↦ hB_lt i j hji
    rw [Matrix.det_of_isUpperTriangular htri]
    exact prod_eq_one fun i _ ↦ hB_diag i
  let A : GL (Fin m) (ZMod 2) := Matrix.nonsingInvUnit B (by rw [hdet]; exact isUnit_one)
  ⟨aglOfBlock A eps, (mem_lowerTriangularAffineSubgroup_iff).mpr
    (by simpa [A] using ⟨hB_lt, hB_diag⟩)⟩

/-- Entrywise formula for the linear part of `ltaOfParams b eps`. -/
theorem aglLinearPartHom_ltaOfParams {m : ℕ}
    (b : (p : Σ j : Fin m, Finset.Iio j) → ZMod 2) (eps : Fin m → ZMod 2) (i j : Fin m) :
    (aglLinearPartHom (ltaOfParams b eps).1).val i j =
      if i = j then 1 else if h : i ∈ Finset.Iio j then b ⟨j, ⟨i, h⟩⟩ else 0 := by
  dsimp only [ltaOfParams]
  rw [aglLinearPartHom_ofBlock]
  rfl

/-- Translation vector of `ltaOfParams b eps`. -/
@[simp]
theorem aglTranslationVec_ltaOfParams {m : ℕ}
    (b : (p : Σ j : Fin m, Finset.Iio j) → ZMod 2) (eps : Fin m → ZMod 2) :
    aglTranslationVec (ltaOfParams b eps).1 = eps := by
  dsimp only [ltaOfParams]
  rw [aglTranslationVec_ofBlock]

/-- Coordinatewise affine action of `ltaOfParams b eps` on $x \in \mathbb{F}_2^m$. -/
@[simp]
theorem aglActVec_ltaOfParams {m : ℕ}
    (b : (p : Σ j : Fin m, Finset.Iio j) → ZMod 2) (eps : Fin m → ZMod 2)
    (x : Fin m → ZMod 2) (j : Fin m) :
    aglActVec (ltaOfParams b eps).1 x j =
      x j + (∑ i : Finset.Iio j, b ⟨j, i⟩ * x i.1) + eps j := by
  rw [aglActVec_apply_of_mem_lowerTriangularAffineSubgroup (ltaOfParams b eps).2,
    aglTranslationVec_ltaOfParams]
  congr 2
  rw [← Finset.sum_coe_sort (Finset.Iio j)]
  refine sum_congr rfl fun i _ ↦ ?_
  have hne : i.1 ≠ j := ne_of_lt (Finset.mem_Iio.mp i.2)
  rw [aglLinearPartHom_ltaOfParams, ite_eq_right hne, dite_eq_left i.2]

/-- Coordinate bijection between `InformationTheory.lowerTriangularAffineSubgroup m` and pairs
of strictly lower-triangular coefficients and translation vectors. -/
noncomputable def ltaEquivParams (m : ℕ) :
    lowerTriangularAffineSubgroup m ≃
      ((p : Σ j : Fin m, Finset.Iio j) → ZMod 2) × (Fin m → ZMod 2) where
  toFun σ := (fun p ↦ (aglLinearPartHom σ.1).val p.2.1 p.1, aglTranslationVec σ.1)
  invFun q := ltaOfParams q.1 q.2
  left_inv σ := by
    apply Subtype.ext
    let b : (p : Σ j : Fin m, Finset.Iio j) → ZMod 2 :=
      fun p ↦ (aglLinearPartHom σ.1).val p.2.1 p.1
    let eps := aglTranslationVec σ.1
    have hlin : aglLinearPartHom (ltaOfParams b eps).1 = aglLinearPartHom σ.1 := by
      ext i j
      rw [aglLinearPartHom_ltaOfParams]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hne : i ≠ j := ne_of_lt hij
        have hi : i ∈ Finset.Iio j := Finset.mem_Iio.mpr hij
        simp [b, hne, hi]
      · simp [(mem_lowerTriangularAffineSubgroup_iff.mp σ.2).2 i]
      · have hne : i ≠ j := ne_of_gt hji
        have hi : i ∉ Finset.Iio j := by simp [not_lt_of_gt hji]
        simp [hne, hi, ((mem_lowerTriangularAffineSubgroup_iff.mp σ.2).1 i j hji).symm]
    have htr : aglTranslationVec (ltaOfParams b eps).1 = aglTranslationVec σ.1 :=
      aglTranslationVec_ltaOfParams b eps
    change (ltaOfParams b eps).1 = σ.1
    rw [← aglOfBlock_aglLinearPartHom_aglTranslationVec (ltaOfParams b eps).1, hlin, htr,
      aglOfBlock_aglLinearPartHom_aglTranslationVec]
  right_inv q := by
    refine Prod.ext (funext fun p ↦ ?_) (aglTranslationVec_ltaOfParams q.1 q.2)
    change (aglLinearPartHom (ltaOfParams q.1 q.2).1).val p.2.1 p.1 = q.1 p
    rw [aglLinearPartHom_ltaOfParams]
    have hne : p.2.1 ≠ p.1 := ne_of_lt (Finset.mem_Iio.mp p.2.2)
    simp [hne, p.2.2]

@[simp]
theorem ltaEquivParams_apply {m : ℕ} (σ : lowerTriangularAffineSubgroup m) :
    ltaEquivParams m σ =
      (fun p ↦ (aglLinearPartHom σ.1).val p.2.1 p.1, aglTranslationVec σ.1) := by
  rfl

@[simp]
theorem ltaEquivParams_symm_apply {m : ℕ}
    (q : ((p : Σ j : Fin m, Finset.Iio j) → ZMod 2) × (Fin m → ZMod 2)) :
    (ltaEquivParams m).symm q = ltaOfParams q.1 q.2 := by
  rfl

/-- Exact cardinality of the lower triangular affine group $\mathrm{LTA}(m, 2)$:
$\lvert\mathrm{LTA}(m, 2)\rvert = 2^{m + \sum_{j=0}^{m-1} j}$. -/
theorem lta_card_eq (m : ℕ) :
    Nat.card (lowerTriangularAffineSubgroup m) = 2 ^ (m + ∑ j : Fin m, j.val) := by
  rw [Nat.card_congr (ltaEquivParams m), Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_zmod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_sigma]
  simp_rw [Fintype.card_coe, Fin.card_Iio, ← pow_add, add_comm (∑ j : Fin m, j.val) m]

/-- The action of $\mathrm{LTA}(m, 2)$ permutes coordinates of $\mathbb{F}_2^m$ and therefore
preserves Hamming weight: $\mathrm{wt}(\sigma \cdot P) = \mathrm{wt}(P)$. -/
theorem hammingNorm_aglFuncRep_lta {m : ℕ} (σ : lowerTriangularAffineSubgroup m)
    (P : (Fin m → ZMod 2) → ZMod 2) :
    hammingNorm (aglFuncRep (ZMod 2) m σ.1 P) = hammingNorm P := by
  let e : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) :=
    Equiv.ofBijective (aglActVec σ.1) (aglActVec_bijective σ.1)
  have hcomp : aglFuncRep (ZMod 2) m σ.1 P = P ∘ e := by
    ext x
    simp [aglFuncRep_apply, e]
  rw [hcomp]
  exact Equiv.hammingNorm_comp e P

/-- For any decreasing monomial set $\mathcal{I}$, $\mathrm{LTA}(m, 2)$ maps every generating
monomial $f \in \mathcal{I}$ into $\mathcal{C}(\mathcal{I})$. -/
theorem ltaAct_monomialEval_mem_monomialCode {m : ℕ} {I : Finset (Finset (Fin m))}
    (hI : IsDecreasingMonomialSet I) (σ : lowerTriangularAffineSubgroup m)
    {f : Finset (Fin m)} (hf : f ∈ I) :
    aglFuncRep (ZMod 2) m σ.1 (monomialEval f) ∈ monomialCode I :=
  aglFuncRep_monomialEval_mem_monomialCode hI hf σ.2

/-- $\mathrm{LTA}(m, 2)$ preserves every decreasing monomial code $\mathcal{C}(\mathcal{I})$. -/
theorem ltaAct_mem_monomialCode {m : ℕ} {I : Finset (Finset (Fin m))}
    (hI : IsDecreasingMonomialSet I) (σ : lowerTriangularAffineSubgroup m)
    {P : (Fin m → ZMod 2) → ZMod 2} (hP : P ∈ monomialCode I) :
    aglFuncRep (ZMod 2) m σ.1 P ∈ monomialCode I :=
  aglFuncRep_mem_monomialCode hI σ.2 hP

/-- The relative partition weight
$\lvert\lambda_f(g)\rvert = \mathrm{monomialFreedomOn}\,(f \cup g)\,g$ counting for each
$j \in \mathrm{ind}(g)$ the variable indices $u < j$ not occupied by
$\mathrm{ind}(f) \cup \mathrm{ind}(g)$. -/
abbrev relativePartitionWeight {m : ℕ} (f g : Finset (Fin m)) : ℕ :=
  monomialFreedomOn (f ∪ g) g

/-- Definitional formula for `relativePartitionWeight`. -/
theorem relativePartitionWeight_def {m : ℕ} (f g : Finset (Fin m)) :
    relativePartitionWeight f g = monomialFreedomOn (f ∪ g) g := by
  rfl

/-- Relative partition weight with empty right argument vanishes. -/
theorem relativePartitionWeight_empty_right {m : ℕ} (f : Finset (Fin m)) :
    relativePartitionWeight f ∅ = 0 :=
  monomialFreedomOn_empty (f ∪ ∅)

/-- Self-relative partition weight equals `InformationTheory.monomialFreedom`. -/
theorem relativePartitionWeight_self {m : ℕ} (f : Finset (Fin m)) :
    relativePartitionWeight f f = monomialFreedom f := by
  rw [relativePartitionWeight_def, union_idempotent, monomialFreedom_def]

private lemma card_Iio_sdiff_eq_card_filter {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    (Finset.Iio j \ S).card = (Finset.univ.filter (fun u : Fin m ↦ u < j ∧ u ∉ S)).card := by
  congr 1
  ext u
  simp

/-- Equivalently, `relativePartitionWeight f g` counts for each $j \in g$ the variable indices
$u < j$ outside $f \cup g$. -/
theorem relativePartitionWeight_eq_sum_card_notMem {m : ℕ} (f g : Finset (Fin m)) :
    relativePartitionWeight f g =
      ∑ j ∈ g, (Finset.univ.filter (fun u : Fin m ↦ u < j ∧ u ∉ f ∪ g)).card := by
  rw [relativePartitionWeight_def, monomialFreedomOn_def]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [monomialFreedomAt_def, card_Iio_sdiff_eq_card_filter]

/-- Equivalently, `InformationTheory.monomialFreedom f` counts for each $i \in f$ the variable
indices $u < i$ outside $f$. -/
theorem monomialFreedom_eq_sum_card_notMem {m : ℕ} (f : Finset (Fin m)) :
    monomialFreedom f =
      ∑ i ∈ f, (Finset.univ.filter (fun u : Fin m ↦ u < i ∧ u ∉ f)).card := by
  rw [← relativePartitionWeight_self, relativePartitionWeight_eq_sum_card_notMem, union_idempotent]

/-- Single-variable partition-weight decomposition: for $j \notin h$,
$\lvert\lambda_h\rvert + \lvert\lambda_h(x_j)\rvert = \lvert\lambda_{h x_j}\rvert +
\lvert\{i \in h : j < i\}\rvert$. -/
theorem monomialFreedom_add_relativePartitionWeight_singleton {m : ℕ} {h : Finset (Fin m)}
    {j : Fin m} (hj : j ∉ h) :
    monomialFreedom h + relativePartitionWeight h {j} =
      monomialFreedom (insert j h) + (h.filter (fun i ↦ j < i)).card := by
  rw [monomialFreedom_eq_sum_card_notMem h, relativePartitionWeight_eq_sum_card_notMem h {j},
    monomialFreedom_eq_sum_card_notMem (insert j h), sum_singleton, sum_insert hj]
  have h_head :
      Finset.univ.filter (fun u : Fin m ↦ u < j ∧ u ∉ h ∪ {j}) =
        Finset.univ.filter (fun u : Fin m ↦ u < j ∧ u ∉ insert j h) := by
    ext u
    simp
  rw [h_head, add_comm (∑ i ∈ h, _), add_assoc]
  congr 1
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hji : j < i
  · simp only [hji, ↓reduceIte]
    have hj_mem : j ∈ Finset.univ.filter (fun u : Fin m ↦ u < i ∧ u ∉ h) := by
      simp [hji, hj]
    have h_erase :
        Finset.univ.filter (fun u : Fin m ↦ u < i ∧ u ∉ insert j h) =
          (Finset.univ.filter (fun u : Fin m ↦ u < i ∧ u ∉ h)).erase j := by
      ext u
      simp [and_left_comm]
    rw [h_erase, card_erase_add_one hj_mem]
  · simp only [hji, ↓reduceIte, add_zero]
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_or]
    exact ⟨fun hu ↦ ⟨hu.1, fun huj ↦ hji (huj ▸ hu.1), hu.2⟩, fun hu ↦ ⟨hu.1, hu.2.2⟩⟩

/-- The orbit $\mathrm{LTA}(m, 2) \cdot P = \{\sigma \cdot P \mid \sigma \in \mathrm{LTA}(m, 2)\}$
of a Boolean function $P$ under `InformationTheory.lowerTriangularAffineSubgroup m`. -/
noncomputable def ltaOrbit {m : ℕ} (P : (Fin m → ZMod 2) → ZMod 2) :
    Finset ((Fin m → ZMod 2) → ZMod 2) :=
  Finset.univ.image fun p : ((p : Σ j : Fin m, Finset.Iio j) → ZMod 2) × (Fin m → ZMod 2) ↦
    aglFuncRep (ZMod 2) m ((ltaEquivParams m).symm p).1 P

/-- Definitional formula for `ltaOrbit`. -/
theorem ltaOrbit_def {m : ℕ} (P : (Fin m → ZMod 2) → ZMod 2) :
    ltaOrbit P =
      Finset.univ.image fun p : ((p : Σ j : Fin m, Finset.Iio j) → ZMod 2) × (Fin m → ZMod 2) ↦
        aglFuncRep (ZMod 2) m ((ltaEquivParams m).symm p).1 P := by
  rfl

@[simp, grind =]
theorem mem_ltaOrbit {m : ℕ} {P Q : (Fin m → ZMod 2) → ZMod 2} :
    Q ∈ ltaOrbit P ↔ ∃ σ : lowerTriangularAffineSubgroup m, aglFuncRep (ZMod 2) m σ.1 P = Q := by
  simp only [ltaOrbit_def, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(ltaEquivParams m).symm p, rfl⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨ltaEquivParams m σ, ?_⟩
    rw [Equiv.symm_apply_apply]

private def monomialLexLt {m : ℕ} (k f : Finset (Fin m)) : Prop :=
  k.card < f.card ∨ (k.card = f.card ∧ ∑ i ∈ k, i.val < ∑ i ∈ f, i.val)

private lemma monomialLexLt_irrefl {m : ℕ} (f : Finset (Fin m)) : ¬ monomialLexLt f f := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma monomialLexLt_trans {m : ℕ} {a b c : Finset (Fin m)} (hab : monomialLexLt a b)
    (hbc : monomialLexLt b c) : monomialLexLt a c := by
  rcases hab with ha | ⟨ha1, ha2⟩ <;> rcases hbc with hb | ⟨hb1, hb2⟩
  · exact Or.inl (lt_trans ha hb)
  · exact Or.inl (hb1 ▸ ha)
  · exact Or.inl (ha1.symm ▸ hb)
  · exact Or.inr ⟨ha1.trans hb1, lt_trans ha2 hb2⟩

private lemma mul_x_monomialEval_mem_lex {m : ℕ} {k f : Finset (Fin m)} {u a : Fin m}
    (hk : monomialLexLt k f) (hua : u ≤ a) (ha : a ∉ f) (J : Finset (Finset (Fin m)))
    (hJ : ∀ h, h ∈ J ↔ monomialLexLt h (insert a f)) :
    (fun x : Fin m → ZMod 2 ↦ x u * monomialEval k x) ∈ monomialCode J := by
  have h_eq : (fun x : Fin m → ZMod 2 ↦ x u * monomialEval k x) =
      if u ∈ k then monomialEval k else monomialEval (insert u k) := by
    ext x
    by_cases huk : u ∈ k
    · have hk_ins : insert u (k.erase u) = k := insert_erase huk
      simp only [huk, ↓reduceIte]
      conv_lhs => rw [← hk_ins]
      conv_rhs => rw [← hk_ins]
      rw [monomialEval_insert (notMem_erase u k), ← mul_assoc, zmod_two_mul_self]
    · simp only [huk, ↓reduceIte, monomialEval_insert huk]
  rw [h_eq]
  split_ifs with huk
  · refine monomialEval_mem_monomialCode_iff.mpr ((hJ k).mpr (Or.inl ?_))
    rw [card_insert_of_notMem ha]
    rcases hk with h1 | ⟨h1, _⟩ <;> omega
  · refine monomialEval_mem_monomialCode_iff.mpr ((hJ (insert u k)).mpr ?_)
    dsimp only [monomialLexLt]
    rw [card_insert_of_notMem huk, card_insert_of_notMem ha]
    rcases hk with h1 | ⟨h1, h2⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, ?_⟩
      rw [sum_insert huk, sum_insert ha]
      have hua' : u.val ≤ a.val := hua
      omega

private lemma aglFuncRep_monomialEval_sub_lex {m : ℕ}
    (σ : lowerTriangularAffineSubgroup m) (f : Finset (Fin m)) (J : Finset (Finset (Fin m)))
    (hJ : ∀ k, k ∈ J ↔ monomialLexLt k f) :
    aglFuncRep (ZMod 2) m σ.1 (monomialEval f) - monomialEval f ∈ monomialCode J := by
  classical
  induction f using Finset.induction_on generalizing J with
  | empty =>
    have h0 : aglFuncRep (ZMod 2) m σ.1 (monomialEval (∅ : Finset (Fin m))) = monomialEval ∅ := by
      ext x
      simp [aglFuncRep_apply]
    rw [h0, sub_self]
    exact Submodule.zero_mem _
  | insert a s ha ih =>
    let Js : Finset (Finset (Fin m)) := Finset.univ.filter fun k ↦ monomialLexLt k s
    have hJs : ∀ k, k ∈ Js ↔ monomialLexLt k s := fun k ↦ by simp [Js]
    have ihs := ih Js hJs
    let w : (Fin m → ZMod 2) → ZMod 2 :=
      aglFuncRep (ZMod 2) m σ.1 (monomialEval s) - monomialEval s
    have h_split :
        aglFuncRep (ZMod 2) m σ.1 (monomialEval (insert a s)) - monomialEval (insert a s) =
          (fun x ↦ (aglActVec σ.1 x a - x a) * monomialEval s x) +
            (fun x ↦ aglActVec σ.1 x a * w x) := by
      ext x
      simp only [w, Pi.sub_apply, Pi.add_apply, aglFuncRep_apply]
      rw [monomialEval_insert ha, monomialEval_insert ha]
      ring
    rw [h_split]
    have hs_mem : monomialEval s ∈ monomialCode J :=
      monomialEval_mem_monomialCode_iff.mpr
        ((hJ s).mpr (Or.inl (by rw [card_insert_of_notMem ha]; omega)))
    have h_mul_s : ∀ i ∈ Finset.Iio a,
        (fun x : Fin m → ZMod 2 ↦ x i * monomialEval s x) ∈ monomialCode J := by
      intro i hi
      have h_eq : (fun x : Fin m → ZMod 2 ↦ x i * monomialEval s x) =
          if i ∈ s then monomialEval s else monomialEval (insert i s) := by
        ext x
        by_cases his : i ∈ s
        · have hs_ins : insert i (s.erase i) = s := insert_erase his
          simp only [his, ↓reduceIte]
          conv_lhs => rw [← hs_ins]
          conv_rhs => rw [← hs_ins]
          rw [monomialEval_insert (notMem_erase i s), ← mul_assoc, zmod_two_mul_self]
        · simp only [his, ↓reduceIte, monomialEval_insert his]
      rw [h_eq]
      split_ifs with his
      · exact hs_mem
      · refine monomialEval_mem_monomialCode_iff.mpr ((hJ (insert i s)).mpr (Or.inr ?_))
        rw [card_insert_of_notMem his, card_insert_of_notMem ha, sum_insert his, sum_insert ha]
        have hia : i < a := mem_Iio.mp hi
        have hia' : i.val < a.val := hia
        exact ⟨rfl, by omega⟩
    have h_head : (fun x ↦ (aglActVec σ.1 x a - x a) * monomialEval s x) ∈ monomialCode J := by
      have h_decomp :
          (fun x ↦ (aglActVec σ.1 x a - x a) * monomialEval s x) =
            (∑ i ∈ Finset.Iio a,
              (aglLinearPartHom σ.1).val i a • (fun x ↦ x i * monomialEval s x)) +
            aglTranslationVec σ.1 a • monomialEval s := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_apply, aglActVec_apply_of_mem_lowerTriangularAffineSubgroup σ.2 x a]
        have h_sub : x a + (∑ i ∈ Finset.Iio a, (aglLinearPartHom σ.1).val i a * x i) +
            aglTranslationVec σ.1 a - x a =
            (∑ i ∈ Finset.Iio a, (aglLinearPartHom σ.1).val i a * x i) +
              aglTranslationVec σ.1 a := by ring
        rw [h_sub, add_mul, sum_mul]
        congr 1
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h_decomp]
      exact Submodule.add_mem _
        (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (h_mul_s i hi))
        (Submodule.smul_mem _ _ hs_mem)
    have h_tail : (fun x ↦ aglActVec σ.1 x a * w x) ∈ monomialCode J := by
      change w ∈ monomialCode Js at ihs
      rw [monomialCode_def] at ihs
      refine Submodule.span_induction ?_ (by
        have hz : (fun x ↦ aglActVec σ.1 x a * (0 : (Fin m → ZMod 2) → ZMod 2) x) = 0 := by
          ext x; simp
        rw [hz]; exact Submodule.zero_mem _)
        (fun u v _ _ hu hv ↦ by
          have ha' : (fun x ↦ aglActVec σ.1 x a * (u + v) x) =
              (fun x ↦ aglActVec σ.1 x a * u x) + (fun x ↦ aglActVec σ.1 x a * v x) := by
            ext x; simp [mul_add]
          rw [ha']; exact Submodule.add_mem _ hu hv)
        (fun c u _ hu ↦ by
          have hs' : (fun x ↦ aglActVec σ.1 x a * (c • u) x) =
              c • (fun x ↦ aglActVec σ.1 x a * u x) := by
            ext x; simp [mul_left_comm]
          rw [hs']; exact Submodule.smul_mem _ c hu) ihs
      rintro _ ⟨k, hk, rfl⟩
      have hk_lt : monomialLexLt k s := (hJs k).mp hk
      have hk_mem : monomialEval k ∈ monomialCode J := by
        refine monomialEval_mem_monomialCode_iff.mpr ((hJ k).mpr (Or.inl ?_))
        rw [card_insert_of_notMem ha]
        rcases hk_lt with h1 | ⟨h1, _⟩ <;> omega
      have h_k_decomp :
          (fun x ↦ aglActVec σ.1 x a * monomialEval k x) =
            (fun x ↦ x a * monomialEval k x) +
            (∑ i ∈ Finset.Iio a,
              (aglLinearPartHom σ.1).val i a • (fun x ↦ x i * monomialEval k x)) +
            aglTranslationVec σ.1 a • monomialEval k := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_apply, aglActVec_apply_of_mem_lowerTriangularAffineSubgroup σ.2 x a,
          add_mul, add_mul, sum_mul]
        congr 1; congr 1
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h_k_decomp]
      refine Submodule.add_mem _ (Submodule.add_mem _
        (mul_x_monomialEval_mem_lex hk_lt le_rfl ha J hJ)
        (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
          (mul_x_monomialEval_mem_lex hk_lt (le_of_lt (mem_Iio.mp hi)) ha J hJ)))
        (Submodule.smul_mem _ _ hk_mem)
    exact Submodule.add_mem _ h_head h_tail

/-- Distinct monomials of equal degree have pairwise disjoint $\mathrm{LTA}(m, 2)$-orbits: if
$\deg(f) = \deg(g)$ and $f \neq g$, then $\mathrm{LTA}(m, 2) \cdot f$ and
$\mathrm{LTA}(m, 2) \cdot g$ are disjoint. -/
theorem disjoint_ltaOrbit_monomialEval_of_card_eq {m : ℕ} {f g : Finset (Fin m)}
    (hcard : f.card = g.card) (hne : f ≠ g) :
    Disjoint (ltaOrbit (monomialEval f)) (ltaOrbit (monomialEval g)) := by
  classical
  rw [Finset.disjoint_left]
  intro P hPf hPg
  rcases mem_ltaOrbit.mp hPf with ⟨σ, rfl⟩
  rcases mem_ltaOrbit.mp hPg with ⟨τ, hτ⟩
  suffices h_abs : ∀ {a b : Finset (Fin m)} {σ₁ σ₂ : lowerTriangularAffineSubgroup m},
      a.card = b.card → a ≠ b → ∑ i ∈ a, i.val ≤ ∑ i ∈ b, i.val →
      aglFuncRep (ZMod 2) m σ₁.1 (monomialEval a) =
        aglFuncRep (ZMod 2) m σ₂.1 (monomialEval b) → False by
    rcases le_total (∑ i ∈ f, i.val) (∑ i ∈ g, i.val) with hfg | hgf
    · exact h_abs hcard hne hfg hτ.symm
    · exact h_abs hcard.symm hne.symm hgf hτ
  intro a b σ₁ σ₂ h_ab_card h_ab_ne h_ab_sum h_eq
  let Ja : Finset (Finset (Fin m)) := Finset.univ.filter fun k ↦ monomialLexLt k a
  let Jb : Finset (Finset (Fin m)) := Finset.univ.filter fun k ↦ monomialLexLt k b
  have hJa : ∀ k, k ∈ Ja ↔ monomialLexLt k a := fun k ↦ by simp [Ja]
  have hJb : ∀ k, k ∈ Jb ↔ monomialLexLt k b := fun k ↦ by simp [Jb]
  have hsub_a : Ja ⊆ Jb := by
    intro k hk
    rw [hJb]
    rcases lt_or_eq_of_le h_ab_sum with hlt | heq
    · exact monomialLexLt_trans ((hJa k).mp hk) (Or.inr ⟨h_ab_card, hlt⟩)
    · rcases (hJa k).mp hk with u1 | ⟨u1, u2⟩
      · exact Or.inl (h_ab_card ▸ u1)
      · exact Or.inr ⟨u1.trans h_ab_card, heq ▸ u2⟩
  have ha_mem : aglFuncRep (ZMod 2) m σ₁.1 (monomialEval a) - monomialEval a ∈
      monomialCode Jb :=
    monomialCode_mono hsub_a (aglFuncRep_monomialEval_sub_lex σ₁ a Ja hJa)
  have hb_mem : aglFuncRep (ZMod 2) m σ₁.1 (monomialEval a) - monomialEval b ∈
      monomialCode Jb := by
    rw [h_eq]
    exact aglFuncRep_monomialEval_sub_lex σ₂ b Jb hJb
  have hdiff : monomialEval b - monomialEval a ∈ monomialCode Jb := by
    simpa using Submodule.sub_mem _ ha_mem hb_mem
  have h_b_in : monomialEval b ∈ monomialCode (insert a Jb) := by
    have hadd : monomialEval b = (monomialEval b - monomialEval a) + monomialEval a := by ring
    rw [hadd]
    exact Submodule.add_mem _ (monomialCode_mono (subset_insert a Jb) hdiff)
      (monomialEval_mem_monomialCode_iff.mpr (mem_insert_self a Jb))
  rw [monomialEval_mem_monomialCode_iff, mem_insert] at h_b_in
  rcases h_b_in with rfl | hbJb
  · exact h_ab_ne rfl
  · exact monomialLexLt_irrefl b ((hJb b).mp hbJb)

private def ltaFreePairs {m : ℕ} (f : Finset (Fin m)) : Finset (Σ j : Fin m, Finset.Iio j) :=
  f.sigma fun j ↦ (Finset.Iio j).attach.filter fun u ↦ u.1 ∉ f

private lemma mem_ltaFreePairs {m : ℕ} {f : Finset (Fin m)} {j : Fin m}
    {u : Finset.Iio j} :
    (⟨j, u⟩ : Σ j : Fin m, Finset.Iio j) ∈ ltaFreePairs f ↔ j ∈ f ∧ u.1 ∉ f := by
  simp [ltaFreePairs]

private lemma card_ltaFreePairs {m : ℕ} (f : Finset (Fin m)) :
    (ltaFreePairs f).card = monomialFreedom f := by
  rw [ltaFreePairs, card_sigma, monomialFreedom_eq_sum_card_notMem]
  refine sum_congr rfl fun j _ ↦ ?_
  have himg : ((Finset.Iio j).attach.filter fun u ↦ u.1 ∉ f).image Subtype.val =
      Finset.univ.filter fun u : Fin m ↦ u < j ∧ u ∉ f := by
    ext u
    simp only [mem_image, mem_filter, mem_attach, true_and, mem_univ, Subtype.exists]
    exact ⟨fun ⟨v, hv, hvnot, hvu⟩ ↦ ⟨hvu ▸ mem_Iio.mp hv, hvu ▸ hvnot⟩,
      fun ⟨hu1, hu2⟩ ↦ ⟨u, mem_Iio.mpr hu1, hu2, rfl⟩⟩
  rw [← himg, card_image_of_injective _ Subtype.coe_injective]

private noncomputable def ltaOfMonomialParam {m : ℕ} {f : Finset (Fin m)}
    (p : (f → ZMod 2) × (ltaFreePairs f → ZMod 2)) : lowerTriangularAffineSubgroup m :=
  ltaOfParams
    (fun q ↦ if h : q ∈ ltaFreePairs f then p.2 ⟨q, h⟩ else 0)
    (fun j ↦ if hj : j ∈ f then p.1 ⟨j, hj⟩ else 0)

private lemma aglActVec_ltaOfMonomialParam_eval {m : ℕ} {f : Finset (Fin m)}
    (p : (f → ZMod 2) × (ltaFreePairs f → ZMod 2)) (x : Fin m → ZMod 2) {j : Fin m}
    (hj : j ∈ f) :
    aglActVec (ltaOfMonomialParam p).1 x j =
      x j + (∑ u : Finset.Iio j,
        (if h : (⟨j, u⟩ : Σ j : Fin m, Finset.Iio j) ∈ ltaFreePairs f then
          p.2 ⟨⟨j, u⟩, h⟩ else 0) * x u.1) + p.1 ⟨j, hj⟩ := by
  simp [ltaOfMonomialParam, hj]

private lemma card_ltaOrbit_monomialEval_ge {m : ℕ} (f : Finset (Fin m)) :
    2 ^ (f.card + monomialFreedom f) ≤ (ltaOrbit (monomialEval f)).card := by
  classical
  let φ : (f → ZMod 2) × (ltaFreePairs f → ZMod 2) → (Fin m → ZMod 2) → ZMod 2 :=
    fun p ↦ aglFuncRep (ZMod 2) m (ltaOfMonomialParam p).1 (monomialEval f)
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    let linForm (r : (f → ZMod 2) × (ltaFreePairs f → ZMod 2)) (y : Fin m → ZMod 2)
        (j : Fin m) (hj : j ∈ f) : ZMod 2 :=
      (∑ u : Finset.Iio j,
        (if h : (⟨j, u⟩ : Σ j : Fin m, Finset.Iio j) ∈ ltaFreePairs f then
          r.2 ⟨⟨j, u⟩, h⟩ else 0) * y u.1) + r.1 ⟨j, hj⟩
    have h_eq : ∀ (y : Fin m → ZMod 2) (j : Fin m) (hj : j ∈ f),
        linForm p y j hj = linForm q y j hj := by
      intro y j hj
      let x : Fin m → ZMod 2 := fun k ↦ if hk : k ∈ f then linForm p y k hk + 1 else y k
      have hx_lin : ∀ (r : (f → ZMod 2) × (ltaFreePairs f → ZMod 2)) (k : Fin m) (hk : k ∈ f),
          linForm r x k hk = linForm r y k hk := by
        intro r k hk
        simp only [linForm, add_left_inj]
        refine sum_congr rfl fun u _ ↦ ?_
        by_cases h : (⟨k, u⟩ : Σ j : Fin m, Finset.Iio j) ∈ ltaFreePairs f
        · have hu_not : u.1 ∉ f := (mem_ltaFreePairs.mp h).2
          simp [h, x, hu_not]
        · simp [h]
      have hp_one : φ p x = 1 := by
        simp only [φ, aglFuncRep_apply, monomialEval_apply, zmod_two_prod_eq_one_iff]
        intro k hk
        rw [aglActVec_ltaOfMonomialParam_eval p x hk, add_assoc]
        change x k + linForm p x k hk = 1
        rw [hx_lin p k hk]
        have hxk : x k = linForm p y k hk + 1 := by simp [x, hk]
        rw [hxk, add_right_comm, zmod_two_add_self, zero_add]
      have hq_one : φ q x = 1 := (congr_fun hpq x).symm.trans hp_one
      simp only [φ, aglFuncRep_apply, monomialEval_apply, zmod_two_prod_eq_one_iff] at hq_one
      have hqj := hq_one j hj
      rw [aglActVec_ltaOfMonomialParam_eval q x hj, add_assoc] at hqj
      change x j + linForm q x j hj = 1 at hqj
      rw [hx_lin q j hj] at hqj
      have hxj : x j = linForm p y j hj + 1 := by simp [x, hj]
      rw [hxj] at hqj
      have hz : linForm p y j hj + linForm q y j hj = 0 := by
        have h1 : linForm p y j hj + linForm q y j hj + 1 = 0 + 1 := by
          calc
            linForm p y j hj + linForm q y j hj + 1
              = linForm p y j hj + 1 + linForm q y j hj := by ring
            _ = 1 := hqj
            _ = 0 + 1 := by ring
        exact add_right_cancel h1
      calc
        linForm p y j hj
          = linForm p y j hj + (linForm q y j hj + linForm q y j hj) := by
            rw [zmod_two_add_self, add_zero]
        _ = (linForm p y j hj + linForm q y j hj) + linForm q y j hj := by ring
        _ = linForm q y j hj := by rw [hz, zero_add]
    have hp1 : p.1 = q.1 := by
      ext ⟨j, hj⟩
      simpa [linForm] using h_eq 0 j hj
    refine Prod.ext hp1 ?_
    ext ⟨⟨j, u₀⟩, h₀⟩
    rcases mem_ltaFreePairs.mp h₀ with ⟨hj, _⟩
    have h_diff := h_eq (fun u ↦ if u = u₀.1 then 1 else 0) j hj
    simp only [linForm, hp1] at h_diff
    have h_sum_cancel := add_right_cancel h_diff
    have h_eval_single : ∀ r : (f → ZMod 2) × (ltaFreePairs f → ZMod 2),
        (∑ u : Finset.Iio j,
          (if h : (⟨j, u⟩ : Σ j : Fin m, Finset.Iio j) ∈ ltaFreePairs f then
            r.2 ⟨⟨j, u⟩, h⟩ else 0) *
            (if u.1 = u₀.1 then (1 : ZMod 2) else 0)) = r.2 ⟨⟨j, u₀⟩, h₀⟩ := by
      intro r
      rw [Fintype.sum_eq_single u₀]
      · simp [h₀]
      · intro u hu
        have hne : u.1 ≠ u₀.1 := fun h ↦ hu (Subtype.ext h)
        simp [hne]
    rwa [h_eval_single p, h_eval_single q] at h_sum_cancel
  have hsub : Finset.univ.image φ ⊆ ltaOrbit (monomialEval f) := by
    intro P hP
    rcases mem_image.mp hP with ⟨p, _, rfl⟩
    exact mem_ltaOrbit.mpr ⟨ltaOfMonomialParam p, rfl⟩
  have hcard_dom : Fintype.card ((f → ZMod 2) × (ltaFreePairs f → ZMod 2)) =
      2 ^ (f.card + monomialFreedom f) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe,
      Fintype.card_coe, card_ltaFreePairs, ← pow_add]
  rw [← hcard_dom, ← card_univ, ← card_image_of_injective _ hφ_inj]
  exact card_le_card hsub

private lemma biUnion_ltaOrbit_subset_minWeight {m : ℕ} {I : Finset (Finset (Fin m))}
    (hdec : IsDecreasingMonomialSet I) (W : Finset ((Fin m → ZMod 2) → ZMod 2))
    (hW : ∀ c, c ∈ W ↔ c ∈ monomialCode I ∧ hammingNorm c = 2 ^ (m - I.sup Finset.card)) :
    ((I.filter (·.card = I.sup Finset.card)).biUnion fun f ↦ ltaOrbit (monomialEval f)) ⊆ W := by
  intro c hc
  rcases mem_biUnion.mp hc with ⟨f, hf, hcf⟩
  rcases mem_filter.mp hf with ⟨hfI, hfc⟩
  rcases mem_ltaOrbit.mp hcf with ⟨σ, rfl⟩
  refine (hW _).mpr ⟨ltaAct_monomialEval_mem_monomialCode hdec σ hfI, ?_⟩
  rw [hammingNorm_aglFuncRep_lta, InformationTheory.hammingNorm_monomialEval, hfc]

private lemma card_biUnion_ltaOrbit_eq_sum {m : ℕ} (I : Finset (Finset (Fin m))) (r : ℕ) :
    ((I.filter (·.card = r)).biUnion fun f ↦ ltaOrbit (monomialEval f)).card =
      ∑ f ∈ I.filter (·.card = r), (ltaOrbit (monomialEval f)).card := by
  refine card_biUnion fun f hf g hg hfg ↦ ?_
  exact disjoint_ltaOrbit_monomialEval_of_card_eq
    ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm) hfg

/-- The $\mathrm{LTA}(m, 2)$-orbit of a single monomial $f$ has cardinality
$\lvert\mathrm{LTA}(m, 2) \cdot f\rvert = 2^{\deg(f) + \lvert\lambda_f\rvert}$. -/
theorem card_ltaOrbit_monomialEval {m : ℕ} (f : Finset (Fin m)) :
    (ltaOrbit (monomialEval f)).card = 2 ^ (f.card + monomialFreedom f) := by
  classical
  let I : Finset (Finset (Fin m)) := Finset.univ.filter fun g ↦ monomialRelLE g f
  have hdec : IsDecreasingMonomialSet I := fun g h hg hhg ↦
    mem_filter.mpr ⟨mem_univ _, monomialRelLE_trans hhg (mem_filter.mp hg).2⟩
  have hsup : I.sup Finset.card = f.card :=
    le_antisymm (Finset.sup_le fun g hg ↦ monomialRelLE_card_le (mem_filter.mp hg).2)
      (le_sup (mem_filter.mpr ⟨mem_univ _, monomialRelLE_refl f⟩))
  have hf_mem : f ∈ I.filter (·.card = I.sup Finset.card) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, monomialRelLE_refl f⟩, hsup.symm⟩
  let W : Finset ((Fin m → ZMod 2) → ZMod 2) := Finset.univ.filter fun c ↦
    c ∈ monomialCode I ∧ hammingNorm c = 2 ^ (m - I.sup Finset.card)
  have hW : ∀ c, c ∈ W ↔ c ∈ monomialCode I ∧ hammingNorm c = 2 ^ (m - I.sup Finset.card) :=
    fun c ↦ by simp [W]
  have hW_card : W.card =
      ∑ g ∈ I.filter (·.card = I.sup Finset.card),
        2 ^ (I.sup Finset.card + monomialFreedom g) := by
    have hwd := InformationTheory.weightDistribution_hammingMinDist_monomialCode hdec
    rw [Set.weightDistribution_def, Nat.card_eq_fintype_card, Fintype.card_subtype] at hwd
    simpa [W] using hwd
  have h_sum_le :
      (∑ g ∈ I.filter (·.card = I.sup Finset.card), (ltaOrbit (monomialEval g)).card) ≤
        ∑ g ∈ I.filter (·.card = I.sup Finset.card),
          2 ^ (I.sup Finset.card + monomialFreedom g) := by
    rw [← card_biUnion_ltaOrbit_eq_sum, ← hW_card]
    exact card_le_card (biUnion_ltaOrbit_subset_minWeight hdec W hW)
  have h_ge : ∀ g ∈ I.filter (·.card = I.sup Finset.card),
      2 ^ (I.sup Finset.card + monomialFreedom g) ≤ (ltaOrbit (monomialEval g)).card := by
    intro g hg
    rw [← (mem_filter.mp hg).2]
    exact card_ltaOrbit_monomialEval_ge g
  have h_split_le := h_sum_le
  rw [← add_sum_erase _ _ hf_mem, ← add_sum_erase _ _ hf_mem] at h_split_le
  have h_rest_ge :
      (∑ g ∈ (I.filter (·.card = I.sup Finset.card)).erase f,
        2 ^ (I.sup Finset.card + monomialFreedom g)) ≤
      ∑ g ∈ (I.filter (·.card = I.sup Finset.card)).erase f,
        (ltaOrbit (monomialEval g)).card :=
    sum_le_sum fun g hg ↦ h_ge g (mem_of_mem_erase hg)
  have h_le : (ltaOrbit (monomialEval f)).card ≤
      2 ^ (I.sup Finset.card + monomialFreedom f) := by omega
  rw [hsup] at h_le
  exact le_antisymm h_le (card_ltaOrbit_monomialEval_ge f)

/-- Minimum-weight orbit generation: in any nonempty decreasing monomial code
$\mathcal{C}(\mathcal{I})$, every minimum-weight codeword lies in the $\mathrm{LTA}(m, 2)$-orbit
of some maximum-degree monomial $f \in \mathcal{I}$. -/
theorem exists_maxDeg_mem_ltaOrbit_of_hammingNorm_eq_minDist {m : ℕ}
    {I : Finset (Finset (Fin m))} (hI : I.Nonempty) (hdec : IsDecreasingMonomialSet I)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ monomialCode I)
    (hwt : hammingNorm c =
      Set.hammingMinDist (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2))) :
    ∃ f ∈ I, f.card = maxMonomialDeg I ∧ c ∈ ltaOrbit (monomialEval f) := by
  classical
  let U : Finset ((Fin m → ZMod 2) → ZMod 2) :=
    (I.filter (·.card = I.sup Finset.card)).biUnion fun f ↦ ltaOrbit (monomialEval f)
  let W : Finset ((Fin m → ZMod 2) → ZMod 2) := Finset.univ.filter fun c ↦
    c ∈ monomialCode I ∧ hammingNorm c = 2 ^ (m - I.sup Finset.card)
  have hW : ∀ c, c ∈ W ↔ c ∈ monomialCode I ∧ hammingNorm c = 2 ^ (m - I.sup Finset.card) :=
    fun c ↦ by simp [W]
  have hU_card : U.card =
      ∑ f ∈ I.filter (·.card = I.sup Finset.card),
        2 ^ (I.sup Finset.card + monomialFreedom f) := by
    rw [card_biUnion_ltaOrbit_eq_sum]
    refine sum_congr rfl fun f hf ↦ ?_
    rw [card_ltaOrbit_monomialEval, (mem_filter.mp hf).2]
  have hW_card : W.card =
      ∑ f ∈ I.filter (·.card = I.sup Finset.card),
        2 ^ (I.sup Finset.card + monomialFreedom f) := by
    have hwd := InformationTheory.weightDistribution_hammingMinDist_monomialCode hdec
    rw [Set.weightDistribution_def, Nat.card_eq_fintype_card, Fintype.card_subtype] at hwd
    simpa [W] using hwd
  have hUW : U = W :=
    eq_of_subset_of_card_le (biUnion_ltaOrbit_subset_minWeight hdec W hW) (by omega)
  have hcW : c ∈ W := by
    rw [hammingMinDist_monomialCode_eq hI, maxMonomialDeg_def] at hwt
    exact mem_filter.mpr ⟨mem_univ _, hc, hwt⟩
  rw [← hUW, mem_biUnion] at hcW
  rcases hcW with ⟨f, hf, hcf⟩
  rcases mem_filter.mp hf with ⟨hfI, hfc⟩
  exact ⟨f, hfI, hfc.trans (maxMonomialDeg_def I).symm, hcf⟩

end LTAGroupAndOrbits

end Papers.arxiv_2601_10362
