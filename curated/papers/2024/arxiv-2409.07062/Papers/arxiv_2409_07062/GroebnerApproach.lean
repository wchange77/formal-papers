module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janet D. Godolphin, James D. E. Grant,
   "Identifiability of Polynomial Models from First Principles and via a Gr\"obner Basis
   Approach", arXiv:2409.07062, https://arxiv.org/abs/2409.07062. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.RingTheory.Nullstellensatz
public import Papers.arxiv_2409_07062.Defs
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

/-!
# Identification of `HIS` Models via Gröbner Bases

Formalization of Section 5 of Godolphin and Grant (`arXiv:2409.07062`):
- Monomial orderings: lexicographic (`MonomialOrder.lex`), graded lexicographic
  (`MonomialOrder.degLex`), and graded reverse lexicographic (`TauCeti.MonomialOrder.degRevLex`),
  together with the illustrative 3-variable comparisons from Section 5.2.
- The vanishing ideal `I_𝒟` of a design `𝒟`, the `n`-dimensional quotient
  `ℝ[x_1, ..., x_r] / I_𝒟`, standard monomials (`\eqref{quotientbasis}`), and the inclusion of the
  algebraic fan inside the statistical fan.
- Construction of design `𝒟3` (`\label{ex:byebyeGroebner}`, `\eqref{desmat3}`), proof that the
  monomial set `{1, x_1, x_2, x_3, x_4, x_1 x_2, x_3 x_4}` (`\eqref{monoms}`) forms a `HIS` model
  for `𝒟3`, and proof of the main theorem of Section 5 (Theorem at line 800) that this `HIS`
  model does not arise from the Gröbner basis construction for any monomial ordering.

## Main declarations

- `lex_chain_example`, `grlex_chain_example`, `grevlex_chain_example`: verification of the three
  monomial ordering chains on 3 indeterminates from Section 5.2.
- `Design.vanishingIdeal`, `Design.vanishingIdeal_eq_ker`: the ideal
  `I_𝒟 ⊆ MvPolynomial (Fin r) ℝ` of polynomials vanishing on all `n` design points of `𝒟`.
- `Design.quotientVanishingIdealEquiv`: the `ℝ`-linear isomorphism
  `MvPolynomial (Fin r) ℝ ⧸ D.vanishingIdeal ≃ₗ[ℝ] (Fin n → ℝ)` via Lagrange interpolation.
- `Design.standardMonomialsFinset`, `Design.standardMonomialsFinset_isHIS`,
  `Design.algebraicFan_subset_statisticalFan`: every monomial ordering produces a `HIS` model via
  standard monomials of `I_𝒟`.
- `designD3`, `modelD3NonGroebner`, `modelD3NonGroebner_isHIS`,
  `modelD3NonGroebner_not_mem_algebraicFan`: Section 5 theorem.

## Source correspondence

Corresponds to `main.tex`, Section 5:
- Monomial orderings `lex`, `grlex`, `grevlex` (`\label{order}`, lines 648–681) →
  `MonomialOrder.lex`, `MonomialOrder.degLex`, `TauCeti.MonomialOrder.degRevLex`,
  `lex_chain_example`, `grlex_chain_example`, `grevlex_chain_example`.
- Vanishing ideal `I_𝒟`, quotient `ℝ[x]/I_𝒟`, and standard monomials (`\eqref{quotientbasis}`,
  lines 685–711) → `Design.vanishingIdeal`, `Design.quotientVanishingIdealEquiv`,
  `Design.standardMonomialsFinset`, `Design.standardMonomialsFinset_isHIS`,
  `Design.algebraicFan_subset_statisticalFan`.
- Design `𝒟3` (`\eqref{desmat3}`, `\eqref{monoms}`, Theorem at line 800) → `designD3`,
  `modelD3NonGroebner`, `modelD3NonGroebner_isHIS`, `modelD3NonGroebner_not_mem_algebraicFan`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_07062

open MvPolynomial
open scoped MonomialOrder

/-! ### 1. Monomial orderings (`lex`, `grlex`, `grevlex`) comparison chains (Section 5.2) -/

/-- Verification of the `lex` chain from Section 5.2 (line 672):
`(1,2,3) ≺_{lex} (2,0,4) ≺_{lex} (2,1,0) ≺_{lex} (2,1,3) ≺_{lex} (3,0,0)`. -/
theorem lex_chain_example :
    let m1 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 3
    let m2 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 4
    let m3 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
    let m4 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 3
    let m5 : Fin 3 →₀ ℕ := Finsupp.single 0 3
    m1 ≺[MonomialOrder.lex] m2 ∧ m2 ≺[MonomialOrder.lex] m3 ∧
      m3 ≺[MonomialOrder.lex] m4 ∧ m4 ≺[MonomialOrder.lex] m5 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    refine ⟨0, fun j hj ↦ ?_, by simp⟩
    fin_cases j <;> simp at hj
  · rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    refine ⟨1, fun j hj ↦ ?_, by simp⟩
    fin_cases j <;> simp at hj ⊢
  · rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    refine ⟨2, fun j hj ↦ ?_, by simp⟩
    fin_cases j <;> simp at hj ⊢
  · rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    refine ⟨0, fun j hj ↦ ?_, by simp⟩
    fin_cases j <;> simp at hj

/-- Verification of the `grlex` chain from Section 5.2 (line 676):
`(2,1,0) ≺_{grlex} (3,0,0) ≺_{grlex} (1,2,3) ≺_{grlex} (2,0,4) ≺_{grlex} (2,1,3)`. -/
theorem grlex_chain_example :
    let m1 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
    let m2 : Fin 3 →₀ ℕ := Finsupp.single 0 3
    let m3 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 3
    let m4 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 4
    let m5 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 3
    m1 ≺[MonomialOrder.degLex] m2 ∧ m2 ≺[MonomialOrder.degLex] m3 ∧
      m3 ≺[MonomialOrder.degLex] m4 ∧ m4 ≺[MonomialOrder.degLex] m5 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    right
    refine ⟨by simp, 0, fun j hj ↦ ?_, by simp⟩
    fin_cases j <;> simp at hj
  · rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    left; simp
  · rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    right
    refine ⟨by simp, 0, fun j hj ↦ ?_, by simp⟩
    fin_cases j <;> simp at hj
  · rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    right
    refine ⟨by simp, 1, fun j hj ↦ ?_, by simp⟩
    fin_cases j <;> simp at hj ⊢

/-- Verification of the `grevlex` chain from Section 5.2 (line 680) using
`TauCeti.MonomialOrder.degRevLex`:
`(2,1,0) ≺_{grevlex} (3,0,0) ≺_{grevlex} (2,0,4) ≺_{grevlex} (1,2,3) ≺_{grevlex} (2,1,3)`. -/
theorem grevlex_chain_example :
    let m1 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
    let m2 : Fin 3 →₀ ℕ := Finsupp.single 0 3
    let m3 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 4
    let m4 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 3
    let m5 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 3
    m1 ≺[TauCeti.MonomialOrder.degRevLex] m2 ∧ m2 ≺[TauCeti.MonomialOrder.degRevLex] m3 ∧
      m3 ≺[TauCeti.MonomialOrder.degRevLex] m4 ∧ m4 ≺[TauCeti.MonomialOrder.degRevLex] m5 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
    right
    refine ⟨by simp, 1, fun j hj ↦ ?_, by simp⟩
    fin_cases j <;> simp at hj ⊢
  · rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
    left; simp
  · rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
    right
    refine ⟨by simp, 2, fun j hj ↦ ?_, by simp⟩
    fin_cases j <;> simp at hj
  · rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
    right
    refine ⟨by simp, 1, fun j hj ↦ ?_, by simp⟩
    fin_cases j <;> simp at hj ⊢

/-! ### 2. Vanishing ideal `I_𝒟` and standard monomials (Section 5.3) -/

namespace Design

variable {n r : ℕ} (D : Design n r)

/-- Evaluation of multivariate polynomials at the `n` design points of `𝒟`. -/
noncomputable def evalAlgHom : MvPolynomial (Fin r) ℝ →ₐ[ℝ] (Fin n → ℝ) where
  toFun f i := MvPolynomial.eval (D.matrix i) f
  map_one' := by ext i; simp
  map_mul' f g := by ext i; simp
  map_zero' := by ext i; simp
  map_add' f g := by ext i; simp
  commutes' c := by ext i; simp

@[simp]
theorem evalAlgHom_apply (f : MvPolynomial (Fin r) ℝ) (i : Fin n) :
    D.evalAlgHom f i = MvPolynomial.eval (D.matrix i) f := rfl

/-- The vanishing ideal `I_𝒟 = {f ∈ ℝ[x_1, ..., x_r] | f(p_1) = ... = f(p_n) = 0}` of `𝒟`
(Section 5.3, line 700), defined as `MvPolynomial.vanishingIdeal ℝ (Set.range D.matrix)`. -/
noncomputable def vanishingIdeal : Ideal (MvPolynomial (Fin r) ℝ) :=
  MvPolynomial.vanishingIdeal ℝ (Set.range D.matrix)

theorem mem_vanishingIdeal_iff {f : MvPolynomial (Fin r) ℝ} :
    f ∈ D.vanishingIdeal ↔ ∀ i : Fin n, MvPolynomial.eval (D.matrix i) f = 0 := by
  rw [vanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
  exact ⟨fun h i ↦ h (D.matrix i) (Set.mem_range_self i), by rintro h _ ⟨i, rfl⟩; exact h i⟩

theorem vanishingIdeal_eq_ker :
    D.vanishingIdeal = RingHom.ker D.evalAlgHom.toRingHom := by
  ext f
  rw [mem_vanishingIdeal_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    funext_iff]
  rfl

/-- Lagrange indicator polynomial `L_i ∈ ℝ[x_1, ..., x_r]` evaluating to `1` at the `i`-th design
point and `0` at all other design points. -/
private noncomputable def lagrangeIndicator (i : Fin n) : MvPolynomial (Fin r) ℝ :=
  ∏ k ∈ (Finset.univ.erase i).attach,
    let hne : D.matrix k.1 ≠ D.matrix i :=
      D.distinct_points.ne (Finset.ne_of_mem_erase k.2)
    let j : Fin r := Classical.choose (Function.ne_iff.mp hne)
    C ((D.matrix i j - D.matrix k.1 j)⁻¹) * (X j - C (D.matrix k.1 j))

private lemma eval_lagrangeIndicator_self (i : Fin n) :
    MvPolynomial.eval (D.matrix i) (D.lagrangeIndicator i) = 1 := by
  rw [lagrangeIndicator, MvPolynomial.eval_prod]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  dsimp only
  set hne : D.matrix k.1 ≠ D.matrix i := D.distinct_points.ne (Finset.ne_of_mem_erase k.2)
  set j : Fin r := Classical.choose (Function.ne_iff.mp hne)
  have hj : D.matrix k.1 j ≠ D.matrix i j := Classical.choose_spec (Function.ne_iff.mp hne)
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_sub, MvPolynomial.eval_X]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr hj.symm)

private lemma eval_lagrangeIndicator_of_ne {i m : Fin n} (hmi : m ≠ i) :
    MvPolynomial.eval (D.matrix m) (D.lagrangeIndicator i) = 0 := by
  rw [lagrangeIndicator, MvPolynomial.eval_prod]
  have hm : m ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩
  refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨m, hm⟩) ?_
  dsimp only
  set hne : D.matrix m ≠ D.matrix i := D.distinct_points.ne (Finset.ne_of_mem_erase hm)
  set j : Fin r := Classical.choose (Function.ne_iff.mp hne)
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    sub_self, mul_zero]

/-- Evaluation at the `n` distinct design points is surjective onto `ℝ^n`. -/
theorem evalAlgHom_surjective : Function.Surjective D.evalAlgHom := by
  intro y
  refine ⟨∑ i : Fin n, C (y i) * D.lagrangeIndicator i, ?_⟩
  ext m
  simp only [evalAlgHom_apply, MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  rw [Finset.sum_eq_single m]
  · rw [D.eval_lagrangeIndicator_self, mul_one]
  · intro i _ him
    rw [D.eval_lagrangeIndicator_of_ne him.symm, mul_zero]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- The canonical `ℝ`-linear isomorphism `ℝ[x_1, ..., x_r] / I_𝒟 ≃ₗ[ℝ] ℝ^n` induced by evaluation
at the `n` design points (Section 5.3, line 702). -/
noncomputable def quotientVanishingIdealEquiv :
    (MvPolynomial (Fin r) ℝ ⧸ D.vanishingIdeal) ≃ₗ[ℝ] (Fin n → ℝ) :=
  (Submodule.quotEquivOfEq (D.vanishingIdeal.restrictScalars ℝ)
      (LinearMap.ker D.evalAlgHom.toLinearMap) (by
        ext f
        rw [Submodule.restrictScalars_mem, D.vanishingIdeal_eq_ker]
        rfl)).trans
    (LinearMap.quotKerEquivOfSurjective D.evalAlgHom.toLinearMap D.evalAlgHom_surjective)

@[simp]
theorem quotientVanishingIdealEquiv_mk_monomial (α : Fin r →₀ ℕ) :
    D.quotientVanishingIdealEquiv (Ideal.Quotient.mk D.vanishingIdeal (monomial α 1)) =
      D.monomialVec α := by
  ext i
  simp only [quotientVanishingIdealEquiv]
  change D.evalAlgHom (monomial α 1) i = D.monomialVec α i
  rw [evalAlgHom_apply, monomialVec_eq_eval_monomial]

/-- The quotient ring `ℝ[x_1, ..., x_r] / I_𝒟` has dimension `n` over `ℝ`. -/
theorem finrank_quotient_vanishingIdeal :
    Module.finrank ℝ (MvPolynomial (Fin r) ℝ ⧸ D.vanishingIdeal) = n := by
  rw [D.quotientVanishingIdealEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Linear independence of the monomial vectors indexed by the standard monomials of `I_𝒟`
with respect to any monomial ordering `m`. -/
theorem linearIndependent_standardMonomials (m : MonomialOrder (Fin r)) :
    LinearIndependent ℝ (fun c : m.standardMonomials D.vanishingIdeal ↦ D.monomialVec c.1) := by
  let gb := m.isGroebnerBasis_self D.vanishingIdeal
  let bQuot := gb.basisQuotient (fun _ _ h0 ↦ m.isUnit_leadingCoeff.mpr h0)
  let bVec := bQuot.map D.quotientVanishingIdealEquiv
  have hfun : (⇑bVec : m.standardMonomials D.vanishingIdeal → (Fin n → ℝ)) =
      fun c ↦ D.monomialVec c.1 := by
    ext c
    simp [bVec, bQuot]
  rw [← hfun]
  exact bVec.linearIndependent

/-- The set of standard monomials of `I_𝒟` for any monomial ordering `m` is finite. -/
theorem finite_standardMonomials (m : MonomialOrder (Fin r)) :
    (m.standardMonomials D.vanishingIdeal).Finite := by
  have hfin : Finite (m.standardMonomials D.vanishingIdeal) :=
    Module.Finite.finite_basis ((m.isGroebnerBasis_self D.vanishingIdeal).basisQuotient
      (fun _ _ h0 ↦ m.isUnit_leadingCoeff.mpr h0) |>.map D.quotientVanishingIdealEquiv)
  exact Set.toFinite _

/-- The finite set of standard monomials of `I_𝒟` with respect to a monomial ordering `m`,
corresponding to `\eqref{quotientbasis}` for any Gröbner basis of `I_𝒟`. -/
noncomputable def standardMonomialsFinset (m : MonomialOrder (Fin r)) :
    Finset (Fin r →₀ ℕ) :=
  (D.finite_standardMonomials m).toFinset

@[simp]
theorem mem_standardMonomialsFinset_iff (m : MonomialOrder (Fin r)) (α : Fin r →₀ ℕ) :
    α ∈ D.standardMonomialsFinset m ↔ α ∈ m.standardMonomials D.vanishingIdeal :=
  Set.Finite.mem_toFinset _

/-- Characterization `\eqref{quotientbasis}` via any Gröbner basis `G` of `I_𝒟`: the standard
monomials are precisely the monomials not divisible by `LT(g)` for any nonzero `g ∈ G`. -/
theorem mem_standardMonomialsFinset_iff_of_isGroebnerBasis {m : MonomialOrder (Fin r)}
    {G : Set (MvPolynomial (Fin r) ℝ)} (hG : m.IsGroebnerBasis G D.vanishingIdeal)
    (α : Fin r →₀ ℕ) :
    α ∈ D.standardMonomialsFinset m ↔ ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ α := by
  rw [mem_standardMonomialsFinset_iff, hG.mem_standardMonomials_iff]

/-- **Section 5.3 (`\eqref{quotientbasis}`)**: For every monomial ordering `m`, the standard
monomials of `I_𝒟` form a `HIS` model for `𝒟`. -/
theorem standardMonomialsFinset_isHIS (m : MonomialOrder (Fin r)) :
    D.IsHIS (D.standardMonomialsFinset m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β hα hβα
    rw [mem_standardMonomialsFinset_iff, MonomialOrder.mem_standardMonomials_iff] at hα ⊢
    intro p hp hp0 hdeg
    exact hα p hp hp0 (hdeg.trans hβα)
  · rw [isIdentifiable_iff_linearIndependent]
    let e : D.standardMonomialsFinset m ≃ m.standardMonomials D.vanishingIdeal :=
      Equiv.subtypeEquivRight (fun α ↦ D.mem_standardMonomialsFinset_iff m α)
    have hcomp : (fun α : D.standardMonomialsFinset m ↦ D.monomialVec α.1) =
        (fun c : m.standardMonomials D.vanishingIdeal ↦ D.monomialVec c.1) ∘ e := rfl
    rw [hcomp]
    exact (D.linearIndependent_standardMonomials m).comp e e.injective
  · let gb := m.isGroebnerBasis_self D.vanishingIdeal
    let bVec := (gb.basisQuotient (fun _ _ h0 ↦ m.isUnit_leadingCoeff.mpr h0)).map
      D.quotientVanishingIdealEquiv
    let instFin : Fintype (m.standardMonomials D.vanishingIdeal) :=
      (D.finite_standardMonomials m).fintype
    have hcard : (D.standardMonomialsFinset m).card =
        @Fintype.card (m.standardMonomials D.vanishingIdeal) instFin := by
      simp [standardMonomialsFinset, instFin]
    rw [hcard, ← @Module.finrank_eq_card_basis _ _ _ _ _ _ _ instFin bVec, Module.finrank_fin_fun]

/-- The *algebraic fan* of `𝒟` (Section 5.1, line 638): the set of `HIS` models obtained from
monomial orderings via the Gröbner basis / standard monomial construction. -/
noncomputable def algebraicFan : Set (Finset (Fin r →₀ ℕ)) :=
  {M | ∃ m : MonomialOrder.{0, 0} (Fin r), D.standardMonomialsFinset m = M}

/-- Every model in the algebraic fan of `𝒟` belongs to the statistical fan of `𝒟`
(Section 5.1, line 638). -/
theorem algebraicFan_subset_statisticalFan : D.algebraicFan ⊆ D.statisticalFan := by
  rintro M ⟨m, rfl⟩
  exact D.standardMonomialsFinset_isHIS m

end Design

/-! ### 3. Design `𝒟3` and a `HIS` model outside the algebraic fan (Theorem at line 800) -/

/-- The `7 × 4` design matrix `X_{𝒟3}` from equation `\eqref{desmat3}`. -/
def designD3Matrix : Matrix (Fin 7) (Fin 4) ℝ :=
  Matrix.of fun i : Fin 7 ↦
    match i with
    | 0 => ![1, 1, 1, 1]
    | 1 => ![1, 1, -1, 1]
    | 2 => ![1, -1, 1, 1]
    | 3 => ![1, -1, -1, -1]
    | 4 => ![-1, 1, 1, -1]
    | 5 => ![-1, 1, -1, -1]
    | 6 => ![-1, -1, 1, -1]

theorem designD3Matrix_injective : Function.Injective designD3Matrix := by
  intro i₁ i₂ h
  fin_cases i₁ <;> fin_cases i₂ <;> first
    | rfl
    | (exfalso
       have h0 := congrFun h 0
       have h1 := congrFun h 1
       have h2 := congrFun h 2
       have h3 := congrFun h 3
       simp [designD3Matrix] at h0 h1 h2 h3
       linarith)

theorem designD3Matrix_one_lt_levels (j : Fin 4) :
    1 < (Finset.univ.image (fun i : Fin 7 ↦ designD3Matrix i j)).card := by
  have hsub : ({1, -1} : Finset ℝ) ⊆
      Finset.univ.image (fun i : Fin 7 ↦ designD3Matrix i j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, ?_⟩
      fin_cases j <;> simp [designD3Matrix]
    · fin_cases j
      · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ 4, by simp [designD3Matrix]⟩
      · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ 3, by simp [designD3Matrix]⟩
      · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ 3, by simp [designD3Matrix]⟩
      · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ 4, by simp [designD3Matrix]⟩
  have hcard : ({1, -1} : Finset ℝ).card = 2 := by
    rw [Finset.card_pair]
    norm_num
  have hle := Finset.card_le_card hsub
  omega

/-- Design `𝒟3` with `n = 7` points and `r = 4` indeterminates. -/
def designD3 : Design 7 4 where
  matrix := designD3Matrix
  distinct_points := designD3Matrix_injective
  one_lt_points := by decide
  one_lt_levels := designD3Matrix_one_lt_levels

/-- The 7 monomials `{1, x_1, x_2, x_3, x_4, x_1 x_2, x_3 x_4}` of `\eqref{monoms}` indexed by
`Fin 7`. -/
noncomputable def monomD3 : Fin 7 → (Fin 4 →₀ ℕ)
  | 0 => 0
  | 1 => Finsupp.single 0 1
  | 2 => Finsupp.single 1 1
  | 3 => Finsupp.single 2 1
  | 4 => Finsupp.single 3 1
  | 5 => Finsupp.single 0 1 + Finsupp.single 1 1
  | 6 => Finsupp.single 2 1 + Finsupp.single 3 1

theorem monomD3_injective : Function.Injective monomD3 := by
  intro k₁ k₂ h
  fin_cases k₁ <;> fin_cases k₂ <;> first
    | rfl
    | (exfalso
       have h0 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h
       have h1 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) h
       have h2 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h
       have h3 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 3) h
       simp [monomD3] at h0 h1 h2 h3)

/-- The `HIS` model `{1, x_1, x_2, x_3, x_4, x_1 x_2, x_3 x_4}` from equation `\eqref{monoms}`. -/
noncomputable def modelD3NonGroebner : Finset (Fin 4 →₀ ℕ) :=
  Finset.univ.image monomD3

theorem mem_modelD3NonGroebner_iff {α : Fin 4 →₀ ℕ} :
    α ∈ modelD3NonGroebner ↔ ∃ k : Fin 7, monomD3 k = α := by
  simp [modelD3NonGroebner]

/-- The monomial set `\eqref{monoms}` is a `HIS` model for `𝒟3` (line 794). -/
theorem modelD3NonGroebner_isHIS : designD3.IsHIS modelD3NonGroebner := by
  have hcard : modelD3NonGroebner.card = 7 := by
    rw [modelD3NonGroebner, Finset.card_image_of_injective _ monomD3_injective, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨?_, ?_, hcard⟩
  · intro α β hα hβα
    obtain ⟨k, rfl⟩ := mem_modelD3NonGroebner_iff.mp hα
    rw [mem_modelD3NonGroebner_iff]
    have h0 : β 0 ≤ monomD3 k 0 := hβα 0
    have h1 : β 1 ≤ monomD3 k 1 := hβα 1
    have h2 : β 2 ≤ monomD3 k 2 := hβα 2
    have h3 : β 3 ≤ monomD3 k 3 := hβα 3
    fin_cases k <;> simp [monomD3] at h0 h1 h2 h3
    · refine ⟨0, ?_⟩
      ext j; fin_cases j <;> simp [monomD3, h0, h1, h2, h3]
    · interval_cases h0' : β 0
      · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0', h1, h2, h3]
      · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0', h1, h2, h3]
    · interval_cases h1' : β 1
      · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0, h1', h2, h3]
      · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0, h1', h2, h3]
    · interval_cases h2' : β 2
      · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0, h1, h2', h3]
      · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0, h1, h2', h3]
    · interval_cases h3' : β 3
      · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0, h1, h2, h3']
      · refine ⟨4, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0, h1, h2, h3']
    · interval_cases h0' : β 0 <;> interval_cases h1' : β 1
      · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0', h1', h2, h3]
      · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0', h1', h2, h3]
      · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0', h1', h2, h3]
      · refine ⟨5, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0', h1', h2, h3]
    · interval_cases h2' : β 2 <;> interval_cases h3' : β 3
      · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0, h1, h2', h3']
      · refine ⟨4, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0, h1, h2', h3']
      · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0, h1, h2', h3']
      · refine ⟨6, ?_⟩; ext j; fin_cases j <;> simp [monomD3, h0, h1, h2', h3']
  · rw [Design.isIdentifiable_iff_linearIndependent, Fintype.linearIndependent_iff]
    intro g hg ⟨α, hα⟩
    let c : Fin 7 → ℝ := fun k ↦ g ⟨monomD3 k, mem_modelD3NonGroebner_iff.mpr ⟨k, rfl⟩⟩
    have hsum_row : ∀ i : Fin 7,
        (∑ x : modelD3NonGroebner, g x * designD3.monomialVec x.1 i) =
          ∑ k : Fin 7, c k * designD3.monomialVec (monomD3 k) i := by
      intro i
      refine (Finset.sum_bij (fun (k : Fin 7) _ ↦
        (⟨monomD3 k, mem_modelD3NonGroebner_iff.mpr ⟨k, rfl⟩⟩ : modelD3NonGroebner))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ k₂ _ h ↦ monomD3_injective (Subtype.mk.inj h))
        (fun ⟨β, hβ⟩ _ ↦ by
          obtain ⟨k, rfl⟩ := mem_modelD3NonGroebner_iff.mp hβ
          exact ⟨k, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    have hr0 := congrFun hg 0
    have hr1 := congrFun hg 1
    have hr2 := congrFun hg 2
    have hr3 := congrFun hg 3
    have hr4 := congrFun hg 4
    have hr5 := congrFun hg 5
    have hr6 := congrFun hg 6
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hr0 hr1 hr2 hr3 hr4 hr5 hr6
    rw [hsum_row] at hr0 hr1 hr2 hr3 hr4 hr5 hr6
    simp only [Fin.sum_univ_seven, Design.monomialVec_apply, designD3, designD3Matrix, monomD3,
      Fin.prod_univ_four] at hr0 hr1 hr2 hr3 hr4 hr5 hr6
    norm_num at hr0 hr1 hr2 hr3 hr4 hr5 hr6
    obtain ⟨k, rfl⟩ := mem_modelD3NonGroebner_iff.mp hα
    change c k = 0
    fin_cases k <;> dsimp [c] <;> linarith

/-- The polynomial `g_5 = x_1 x_2 - x_2 x_4 + x_1 - x_4` from `\eqref{GBlex}` (0-indexed). -/
private noncomputable def polyG5 : MvPolynomial (Fin 4) ℝ :=
  monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 -
  monomial (Finsupp.single 1 1 + Finsupp.single 3 1) 1 +
  monomial (Finsupp.single 0 1) 1 -
  monomial (Finsupp.single 3 1) 1

/-- The polynomial `g_6 = x_1 x_3 - x_3 x_4 + x_1 - x_4` from `\eqref{GBlex}` (0-indexed). -/
private noncomputable def polyG6 : MvPolynomial (Fin 4) ℝ :=
  monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 -
  monomial (Finsupp.single 2 1 + Finsupp.single 3 1) 1 +
  monomial (Finsupp.single 0 1) 1 -
  monomial (Finsupp.single 3 1) 1

private lemma polyG5_mem_vanishingIdeal : polyG5 ∈ designD3.vanishingIdeal := by
  rw [Design.mem_vanishingIdeal_iff]
  intro i
  simp only [polyG5, MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_monomial,
    one_mul, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  fin_cases i <;> simp [designD3, designD3Matrix]

private lemma polyG6_mem_vanishingIdeal : polyG6 ∈ designD3.vanishingIdeal := by
  rw [Design.mem_vanishingIdeal_iff]
  intro i
  simp only [polyG6, MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_monomial,
    one_mul, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  fin_cases i <;> simp [designD3, designD3Matrix]

private lemma polyG5_ne_zero : polyG5 ≠ 0 := by
  intro h
  have hc := congrArg (fun p : MvPolynomial (Fin 4) ℝ ↦
    p.coeff (Finsupp.single 1 1 + Finsupp.single 3 1)) h
  have h1 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 ≠
      Finsupp.single 1 1 + Finsupp.single 3 1 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq) (by simp)
  have h2 : Finsupp.single (0 : Fin 4) 1 ≠
      Finsupp.single 1 1 + Finsupp.single 3 1 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq) (by simp)
  have h3 : Finsupp.single (3 : Fin 4) 1 ≠
      Finsupp.single 1 1 + Finsupp.single 3 1 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq) (by simp)
  simp [polyG5, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_monomial, h1, h2, h3] at hc

private lemma polyG6_ne_zero : polyG6 ≠ 0 := by
  intro h
  have hc := congrArg (fun p : MvPolynomial (Fin 4) ℝ ↦
    p.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)) h
  have h1 : Finsupp.single (2 : Fin 4) 1 + Finsupp.single 3 1 ≠
      Finsupp.single 0 1 + Finsupp.single 2 1 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq) (by simp)
  have h2 : Finsupp.single (0 : Fin 4) 1 ≠
      Finsupp.single 0 1 + Finsupp.single 2 1 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq) (by simp)
  have h3 : Finsupp.single (3 : Fin 4) 1 ≠
      Finsupp.single 0 1 + Finsupp.single 2 1 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq) (by simp)
  simp [polyG6, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_monomial, h1, h2, h3] at hc

private lemma polyG5_coeff_x1x2 :
    polyG5.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 := by
  simp only [polyG5, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add,
    MvPolynomial.coeff_monomial]
  have h1 : Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1 ≠
      Finsupp.single 0 1 + Finsupp.single 1 1 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq) (by simp)
  have h2 : Finsupp.single (0 : Fin 4) 1 ≠
      Finsupp.single 0 1 + Finsupp.single 1 1 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq) (by simp)
  have h3 : Finsupp.single (3 : Fin 4) 1 ≠
      Finsupp.single 0 1 + Finsupp.single 1 1 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq) (by simp)
  simp [h1, h2, h3]

private lemma polyG6_coeff_x3x4 :
    polyG6.coeff (Finsupp.single 2 1 + Finsupp.single 3 1) ≠ 0 := by
  simp only [polyG6, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add,
    MvPolynomial.coeff_monomial]
  have h1 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 ≠
      Finsupp.single 2 1 + Finsupp.single 3 1 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq) (by simp)
  have h2 : Finsupp.single (0 : Fin 4) 1 ≠
      Finsupp.single 2 1 + Finsupp.single 3 1 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq) (by simp)
  have h3 : Finsupp.single (3 : Fin 4) 1 ≠
      Finsupp.single 2 1 + Finsupp.single 3 1 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq) (by simp)
  simp [h1, h2, h3]

/-- **Section 5 Main Theorem (line 800)**: The `HIS` model
`{1, x_1, x_2, x_3, x_4, x_1 x_2, x_3 x_4}` (`\eqref{monoms}`) for `𝒟3` does not arise from the
Gröbner basis / standard monomial construction for any monomial ordering. -/
theorem modelD3NonGroebner_not_mem_algebraicFan :
    modelD3NonGroebner ∉ designD3.algebraicFan := by
  rintro ⟨m, hm⟩
  let e0 : Fin 4 →₀ ℕ := Finsupp.single 0 1
  let e1 : Fin 4 →₀ ℕ := Finsupp.single 1 1
  let e2 : Fin 4 →₀ ℕ := Finsupp.single 2 1
  let e3 : Fin 4 →₀ ℕ := Finsupp.single 3 1
  have hnot_deg5 : ¬ m.degree polyG5 ≤ e0 + e1 ∧ ¬ m.degree polyG5 ≤ e0 ∧
      ¬ m.degree polyG5 ≤ e3 := by
    have he01 : e0 + e1 ∈ designD3.standardMonomialsFinset m := by
      rw [hm, mem_modelD3NonGroebner_iff]; exact ⟨5, rfl⟩
    have he0 : e0 ∈ designD3.standardMonomialsFinset m := by
      rw [hm, mem_modelD3NonGroebner_iff]; exact ⟨1, rfl⟩
    have he3 : e3 ∈ designD3.standardMonomialsFinset m := by
      rw [hm, mem_modelD3NonGroebner_iff]; exact ⟨4, rfl⟩
    rw [Design.mem_standardMonomialsFinset_iff, MonomialOrder.mem_standardMonomials_iff] at he01
    rw [Design.mem_standardMonomialsFinset_iff, MonomialOrder.mem_standardMonomials_iff] at he0
    rw [Design.mem_standardMonomialsFinset_iff, MonomialOrder.mem_standardMonomials_iff] at he3
    exact ⟨he01 polyG5 polyG5_mem_vanishingIdeal polyG5_ne_zero,
      he0 polyG5 polyG5_mem_vanishingIdeal polyG5_ne_zero,
      he3 polyG5 polyG5_mem_vanishingIdeal polyG5_ne_zero⟩
  have hsupp5 : m.degree polyG5 ∈ ({e0 + e1, e1 + e3, e0, e3} : Finset (Fin 4 →₀ ℕ)) := by
    have hmem := m.degree_mem_support polyG5_ne_zero
    have hsub : polyG5.support ⊆ {e0 + e1, e1 + e3, e0, e3} := by
      intro α hα
      rw [MvPolynomial.mem_support_iff] at hα
      simp only [polyG5, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add,
        MvPolynomial.coeff_monomial] at hα
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : e0 + e1 = α
      · exact Or.inl h1.symm
      · by_cases h2 : e1 + e3 = α
        · exact Or.inr (Or.inl h2.symm)
        · by_cases h3 : e0 = α
          · exact Or.inr (Or.inr (Or.inl h3.symm))
          · by_cases h4 : e3 = α
            · exact Or.inr (Or.inr (Or.inr h4.symm))
            · simp [e0, e1, e3] at h1 h2 h3 h4
              simp [h1, h2, h3, h4] at hα
    exact hsub hmem
  have hdeg5 : m.degree polyG5 = e1 + e3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsupp5
    rcases hsupp5 with h | h | h | h
    · exact absurd (h ▸ le_rfl) hnot_deg5.1
    · exact h
    · exact absurd (h ▸ le_rfl) hnot_deg5.2.1
    · exact absurd (h ▸ le_rfl) hnot_deg5.2.2
  have hnot_deg6 : ¬ m.degree polyG6 ≤ e2 + e3 ∧ ¬ m.degree polyG6 ≤ e0 ∧
      ¬ m.degree polyG6 ≤ e3 := by
    have he23 : e2 + e3 ∈ designD3.standardMonomialsFinset m := by
      rw [hm, mem_modelD3NonGroebner_iff]; exact ⟨6, rfl⟩
    have he0 : e0 ∈ designD3.standardMonomialsFinset m := by
      rw [hm, mem_modelD3NonGroebner_iff]; exact ⟨1, rfl⟩
    have he3 : e3 ∈ designD3.standardMonomialsFinset m := by
      rw [hm, mem_modelD3NonGroebner_iff]; exact ⟨4, rfl⟩
    rw [Design.mem_standardMonomialsFinset_iff, MonomialOrder.mem_standardMonomials_iff] at he23
    rw [Design.mem_standardMonomialsFinset_iff, MonomialOrder.mem_standardMonomials_iff] at he0
    rw [Design.mem_standardMonomialsFinset_iff, MonomialOrder.mem_standardMonomials_iff] at he3
    exact ⟨he23 polyG6 polyG6_mem_vanishingIdeal polyG6_ne_zero,
      he0 polyG6 polyG6_mem_vanishingIdeal polyG6_ne_zero,
      he3 polyG6 polyG6_mem_vanishingIdeal polyG6_ne_zero⟩
  have hsupp6 : m.degree polyG6 ∈ ({e0 + e2, e2 + e3, e0, e3} : Finset (Fin 4 →₀ ℕ)) := by
    have hmem := m.degree_mem_support polyG6_ne_zero
    have hsub : polyG6.support ⊆ {e0 + e2, e2 + e3, e0, e3} := by
      intro α hα
      rw [MvPolynomial.mem_support_iff] at hα
      simp only [polyG6, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add,
        MvPolynomial.coeff_monomial] at hα
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : e0 + e2 = α
      · exact Or.inl h1.symm
      · by_cases h2 : e2 + e3 = α
        · exact Or.inr (Or.inl h2.symm)
        · by_cases h3 : e0 = α
          · exact Or.inr (Or.inr (Or.inl h3.symm))
          · by_cases h4 : e3 = α
            · exact Or.inr (Or.inr (Or.inr h4.symm))
            · simp [e0, e2, e3] at h1 h2 h3 h4
              simp [h1, h2, h3, h4] at hα
    exact hsub hmem
  have hdeg6 : m.degree polyG6 = e0 + e2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsupp6
    rcases hsupp6 with h | h | h | h
    · exact h
    · exact absurd (h ▸ le_rfl) hnot_deg6.1
    · exact absurd (h ▸ le_rfl) hnot_deg6.2.1
    · exact absurd (h ▸ le_rfl) hnot_deg6.2.2
  have hle5 : e0 + e1 ≼[m] e1 + e3 := by
    rw [← hdeg5]
    exact m.le_degree (MvPolynomial.mem_support_iff.mpr polyG5_coeff_x1x2)
  have hne5 : e0 + e1 ≠ e1 + e3 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq) (by simp [e0, e1, e3])
  have hlt5 : e0 + e1 ≺[m] e1 + e3 :=
    lt_of_le_of_ne hle5 (fun h ↦ hne5 (m.toSyn.injective h))
  have hle6 : e2 + e3 ≼[m] e0 + e2 := by
    rw [← hdeg6]
    exact m.le_degree (MvPolynomial.mem_support_iff.mpr polyG6_coeff_x3x4)
  have hne6 : e2 + e3 ≠ e0 + e2 := fun heq ↦
    absurd (congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq) (by simp [e0, e2, e3])
  have hlt6 : e2 + e3 ≺[m] e0 + e2 :=
    lt_of_le_of_ne hle6 (fun h ↦ hne6 (m.toSyn.injective h))
  have hstep1 : m.toSyn (e0 + e1 + e2) < m.toSyn (e1 + e2 + e3) := by
    have hadd := add_lt_add_left hlt5 (m.toSyn e2)
    rw [← map_add, ← map_add] at hadd
    have heqR : e1 + e3 + e2 = e1 + e2 + e3 := by abel
    rwa [heqR] at hadd
  have hstep2 : m.toSyn (e1 + e2 + e3) < m.toSyn (e0 + e1 + e2) := by
    have hadd := add_lt_add_left hlt6 (m.toSyn e1)
    rw [← map_add, ← map_add] at hadd
    have heqL : e2 + e3 + e1 = e1 + e2 + e3 := by abel
    have heqR : e0 + e2 + e1 = e0 + e1 + e2 := by abel
    rwa [heqL, heqR] at hadd
  exact lt_irrefl _ (lt_trans hstep1 hstep2)

end Papers.arxiv_2409_07062
