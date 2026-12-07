module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi,
   "Data-driven discovery of polynomial ODEs with provably bounded solutions", arXiv:2604.26933v1,
   https://arxiv.org/abs/2604.26933v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.WeightedLeastSquares
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Papers.arxiv_2604_26933.PolynomialSOS
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Discovering Polynomial Lyapunov Functions from Data

Formalization of Section 2.3 ("Discovering Lyapunov functions from data", together with the
snapshot dataset setup of Section 2) of Albert Alcalde and Giovanni Fantuzzi, *Data-driven discovery
of polynomial ODEs with provably bounded solutions* (`arXiv:2604.26933`), proved in Lean with
standard axioms:

1. **Polynomial basis parameterization and dimension counts**: exact dimensions $\binom{d+n}{n}$
   of `restrictTotalDegree (Fin n) ℝ d` via `TauCeti.finrank_restrictTotalDegree`, canonical
   `Fin`-indexed bases (`nonempty_basis_fin_choose`), and the linear basis-expansion map
   `basisPolyLin` with evaluation, degree-bound, injectivity, and surjectivity APIs.
2. **Generator EDMD (gEDMD) weighted least squares (`\label{e:lsq}`)**: design matrices
   `gedmdMatrixA` ($\langle y_i, \nabla \varphi_j(x_i) \rangle$) and `gedmdMatrixB`
   ($\vartheta_k(x_i)$), objective `gedmdLeastSquaresObj`, and closed-form pseudoinverse estimator
   `gedmdMatrixG = (A W Bᵀ) (B W Bᵀ)†`. Without rank assumptions, we prove global optimality,
   the weighted normal equation, normal-equation characterization of minimizers, strict minimal
   Frobenius norm, uniqueness under invertible Gram matrix, uniform-weight specializations, and
   exact zero-error recovery on noiseless polynomial ODE data of degree at most `d_f`.
3. **Data-driven Lyapunov SOS optimization problems**:
   * Constrained (`\label{e:lyap-opt-data-cnstr}`): `IsFeasibleDataLyapCNSTR`, norm-coercivity under
     invertible `Λ`, and compact absorbing-set certification on exact generator expansions.
   * Penalized (`\label{e:lyap-opt-data-penalized}`): `polyCoeffL2Norm`,
     `IsFeasibleDataLyapPenalized`, `dataLyapPenalizedObj`, unconditional feasibility for `2 ≤ d_v`
     and `1 ≤ d_f`, and the `sInf` relaxation bound against the constrained problem.
4. **Concrete `Fin 2` active and rank-deficient witnesses**: `gedmd_finTwo_exact_witness` and
   `gedmd_finTwo_rank_deficient_witness`.

## Main declarations

* `finrank_restrictTotalDegree_fin`, `finrank_restrictTotalDegree_lyap`,
  `finrank_restrictTotalDegree_dissip`, `card_eq_choose_of_basis`, `nonempty_basis_fin_choose`.
* `basisPolyLin`, `basisPolyLin_def`, `basisPolyLin_eq_coe_equivFun_symm`, `eval_basisPolyLin`,
  `polyScalarEval_basisPolyLin`, `basisPolyLin_mem_restrictTotalDegree`,
  `basisPolyLin_totalDegree_le`, `basisPolyLin_injective`, `basisPolyLin_repr_eq_self`,
  `basisPolyLin_surjective`, `basisPolyLin_range`, `pderiv_basisPolyLin`,
  `lieDerivPoly_basisPolyLin`.
* `gedmdMatrixA`, `gedmdMatrixB`, `gedmdLeastSquaresObj`,
  `gedmdLeastSquaresObj_eq_weightedLeastSquaresObj`, `gedmdMatrixG`, `isMinOn_gedmdMatrixG`,
  `gedmdMatrixG_mul_gram`, `isMinOn_gedmdLeastSquaresObj_iff`,
  `norm_gedmdMatrixG_lt_of_isMinOn_of_ne`, `unique_isMinOn_gedmdLeastSquaresObj_of_isUnit`,
  `gedmdExactLieMatrix`, `gedmd_exact_polynomial_zero`, `gedmdMatrixG_eq_exactLieMatrix_of_isUnit`,
  `isUnit_weightedLeastSquaresGram_gedmdMatrixB_iff`.
* `gedmdLieApproxPoly`, `dataLyapDissipPoly`, `dataLyapDissipElem`,
  `IsFeasibleDataLyapCNSTR`, `IsFeasibleDataLyapCNSTR.isCoercive`,
  `IsFeasibleDataLyapCNSTR.to_feasibleLyapSOS`, `IsFeasibleDataLyapCNSTR.exactODE_isAbsorbingSet`,
  `IsFeasibleDataLyapCNSTR.exactODE_isAbsorbingSet_of_isUnit_gram`.
* `polyCoeffL2Norm`, `polyCoeffL2Norm_apply`, `polyCoeffL2Norm_sq`, `polyCoeffL2Norm_eq_zero_iff`,
  `IsFeasibleDataLyapPenalized`, `dataLyapPenalizedObj`, `exists_feasible_dataLyapPenalized`,
  `feasible_dataLyapPenalized_zero_witness`, `IsFeasibleDataLyapCNSTR.to_penalized`,
  `sInf_dataLyapPenalizedObj_le_cnstr`, `sInf_dataLyapPenalizedObj_polyCoeffL2Norm_le_cnstr`.
* `witnessGrid2`, `isUnit_weightedLeastSquaresGram_witnessGrid2`,
  `gedmd_finTwo_exact_witness`, `gedmd_finTwo_rank_deficient_witness`.

## Source correspondence

Corresponds to `sections/02-methods.tex`:
- `\label{e:dataset}`: dataset pairs `xData yData : Fin m → Fin n → ℝ`.
- `\label{ss:data-driven-lyap}`:
  - Polynomial spaces and dimensions $p = \binom{n+d_v}{n}$,
    $q = \binom{n+d_v+d_f-1}{n}$: `finrank_restrictTotalDegree_lyap`,
    `finrank_restrictTotalDegree_dissip`, `nonempty_basis_fin_choose`, `basisPolyLin`.
  - `\label{e:lsq}` and pseudoinverse formula `G = (A W Bᵀ)(B W Bᵀ)†`:
    `gedmdMatrixA`, `gedmdMatrixB`, `gedmdLeastSquaresObj`, `gedmdMatrixG`,
    `isMinOn_gedmdMatrixG`, `gedmdMatrixG_mul_gram`, `isMinOn_gedmdLeastSquaresObj_iff`,
    `norm_gedmdMatrixG_lt_of_isMinOn_of_ne`, `unique_isMinOn_gedmdLeastSquaresObj_of_isUnit`,
    `gedmd_exact_polynomial_zero`.
  - `\label{e:lyap-opt-data-cnstr}`: `gedmdLieApproxPoly`, `dataLyapDissipPoly`,
    `IsFeasibleDataLyapCNSTR`, `IsFeasibleDataLyapCNSTR.isCoercive`,
    `IsFeasibleDataLyapCNSTR.exactODE_isAbsorbingSet`.
  - `\label{e:lyap-opt-data-penalized}`: `polyCoeffL2Norm`,
    `IsFeasibleDataLyapPenalized`, `dataLyapPenalizedObj`, `exists_feasible_dataLyapPenalized`,
    `sInf_dataLyapPenalizedObj_le_cnstr`.

-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2604_26933

/-! ## 1. Polynomial Basis Parameterization and Dimension Counts -/

section BasisParameterization

/-- The space `restrictTotalDegree (Fin n) ℝ d` of `n`-variate real polynomials of total degree
at most `d` has dimension `(d + n).choose n`. -/
theorem finrank_restrictTotalDegree_fin (n d : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin n) ℝ d) = (d + n).choose n := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]

/-- Dimension formula `(n + d_v).choose n` for the Lyapunov polynomial space
`restrictTotalDegree (Fin n) ℝ d_v`. -/
theorem finrank_restrictTotalDegree_lyap (n d_v : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin n) ℝ d_v) = (n + d_v).choose n := by
  rw [finrank_restrictTotalDegree_fin, add_comm]

/-- Dimension formula `(n + (d_v + d_f - 1)).choose n` for the dissipation polynomial space
`restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)`. -/
theorem finrank_restrictTotalDegree_dissip (n d_v d_f : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)) =
      (n + (d_v + d_f - 1)).choose n := by
  rw [finrank_restrictTotalDegree_fin, add_comm]

/-- Any `Fin p`-indexed basis of `restrictTotalDegree (Fin n) ℝ d` satisfies
`p = (d + n).choose n`. -/
theorem card_eq_choose_of_basis {n d p : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d)) :
    p = (d + n).choose n := by
  rw [← Fintype.card_fin p, ← Module.finrank_eq_card_basis φ, finrank_restrictTotalDegree_fin]

/-- Existence of a canonical `Fin ((d + n).choose n)`-indexed basis for
`restrictTotalDegree (Fin n) ℝ d`. -/
theorem nonempty_basis_fin_choose (n d : ℕ) :
    Nonempty (Module.Basis (Fin ((d + n).choose n)) ℝ (restrictTotalDegree (Fin n) ℝ d)) := by
  have hfree : Module.Free ℝ (restrictTotalDegree (Fin n) ℝ d) :=
    Module.Free.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ d)
  exact ⟨Module.finBasisOfFinrankEq ℝ (restrictTotalDegree (Fin n) ℝ d)
    (finrank_restrictTotalDegree_fin n d)⟩

/-- Linear parameterization `(Fin p → ℝ) →ₗ[ℝ] MvPolynomial (Fin n) ℝ` sending a coefficient
vector `u` to the polynomial combination `∑ j, C (u j) * (φ j : MvPolynomial (Fin n) ℝ)`. -/
noncomputable def basisPolyLin {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d)) :
    (Fin p → ℝ) →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun u := ∑ j : Fin p, C (u j) * (φ j : MvPolynomial (Fin n) ℝ)
  map_add' u v := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_C_mul, ← mul_assoc, ← map_mul]

/-- Definitional formula for `basisPolyLin`. -/
theorem basisPolyLin_def {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d)) (u : Fin p → ℝ) :
    basisPolyLin φ u = ∑ j : Fin p, C (u j) * (φ j : MvPolynomial (Fin n) ℝ) := rfl

/-- Identification of `basisPolyLin φ u` with the underlying polynomial of `φ.equivFun.symm u`. -/
theorem basisPolyLin_eq_coe_equivFun_symm {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d)) (u : Fin p → ℝ) :
    basisPolyLin φ u = (φ.equivFun.symm u : MvPolynomial (Fin n) ℝ) := by
  rw [basisPolyLin_def, φ.equivFun_symm_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Submodule.coe_smul, smul_eq_C_mul]

/-- Pointwise evaluation formula for `basisPolyLin φ u` as a dot product. -/
@[simp, grind =]
theorem eval_basisPolyLin {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d))
    (u : Fin p → ℝ) (x : Fin n → ℝ) :
    eval x (basisPolyLin φ u) =
      dotProduct u (fun j ↦ eval x (φ j : MvPolynomial (Fin n) ℝ)) := by
  rw [basisPolyLin_def, map_sum, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, eval_C]

/-- Euclidean-space scalar evaluation formula for `basisPolyLin φ u`. -/
theorem polyScalarEval_basisPolyLin {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d))
    (u : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyScalarEval (basisPolyLin φ u) x =
      dotProduct u (fun j ↦ polyScalarEval (φ j : MvPolynomial (Fin n) ℝ) x) := by
  simp only [polyScalarEval_apply, eval_basisPolyLin]

/-- Every polynomial parameterized by `basisPolyLin φ u` lies in
`restrictTotalDegree (Fin n) ℝ d`. -/
theorem basisPolyLin_mem_restrictTotalDegree {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d)) (u : Fin p → ℝ) :
    basisPolyLin φ u ∈ restrictTotalDegree (Fin n) ℝ d := by
  rw [basisPolyLin_eq_coe_equivFun_symm]
  exact (φ.equivFun.symm u).2

/-- Every polynomial parameterized by `basisPolyLin φ u` has total degree at most `d`. -/
theorem basisPolyLin_totalDegree_le {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d)) (u : Fin p → ℝ) :
    (basisPolyLin φ u).totalDegree ≤ d :=
  (mem_restrictTotalDegree _ _ _).mp (basisPolyLin_mem_restrictTotalDegree φ u)

/-- Injectivity of the basis parameterization `basisPolyLin φ`. -/
theorem basisPolyLin_injective {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d)) :
    Function.Injective (basisPolyLin φ) := by
  intro u v huv
  apply φ.equivFun.symm.injective
  apply Subtype.ext
  rwa [← basisPolyLin_eq_coe_equivFun_symm, ← basisPolyLin_eq_coe_equivFun_symm]

/-- Expanding the basis coordinate vector `fun j ↦ φ.repr ⟨v, hv⟩ j` via `basisPolyLin φ`
recovers `v`. -/
theorem basisPolyLin_repr_eq_self {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d))
    {v : MvPolynomial (Fin n) ℝ} (hv : v ∈ restrictTotalDegree (Fin n) ℝ d) :
    basisPolyLin φ (fun j ↦ φ.repr ⟨v, hv⟩ j) = v := by
  rw [basisPolyLin_eq_coe_equivFun_symm]
  have hfun : (fun j ↦ φ.repr ⟨v, hv⟩ j) = φ.equivFun ⟨v, hv⟩ := rfl
  rw [hfun, φ.equivFun.symm_apply_apply]

/-- Surjectivity of `basisPolyLin φ` onto `restrictTotalDegree (Fin n) ℝ d`. -/
theorem basisPolyLin_surjective {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d)) :
    ∀ v ∈ restrictTotalDegree (Fin n) ℝ d, ∃ u : Fin p → ℝ, basisPolyLin φ u = v :=
  fun v hv ↦ ⟨fun j ↦ φ.repr ⟨v, hv⟩ j, basisPolyLin_repr_eq_self φ hv⟩

/-- The range of `basisPolyLin φ` equals `restrictTotalDegree (Fin n) ℝ d`. -/
theorem basisPolyLin_range {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d)) :
    LinearMap.range (basisPolyLin φ) = restrictTotalDegree (Fin n) ℝ d := by
  ext v
  simp only [LinearMap.mem_range]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ basisPolyLin_mem_restrictTotalDegree φ u,
    basisPolyLin_surjective φ v⟩

/-- Formal partial derivative of `basisPolyLin φ u`. -/
theorem pderiv_basisPolyLin {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d))
    (l : Fin n) (u : Fin p → ℝ) :
    pderiv l (basisPolyLin φ u) =
      ∑ j : Fin p, C (u j) * pderiv l (φ j : MvPolynomial (Fin n) ℝ) := by
  rw [basisPolyLin_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pderiv_mul, pderiv_C, zero_mul, zero_add]

/-- Formal Lie derivative of `basisPolyLin φ u` along a polynomial vector field `f`. -/
theorem lieDerivPoly_basisPolyLin {n p d : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d))
    (f : Fin n → MvPolynomial (Fin n) ℝ) (u : Fin p → ℝ) :
    lieDerivPoly f (basisPolyLin φ u) =
      ∑ j : Fin p, C (u j) * lieDerivPoly f (φ j : MvPolynomial (Fin n) ℝ) := by
  rw [lieDerivPoly_def]
  simp_rw [pderiv_basisPolyLin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lieDerivPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

end BasisParameterization

/-! ## 2. Generator EDMD Weighted Least Squares -/

section GeneratorEDMD

/-- The `p × m` Koopman-generator data matrix `A` with `(j, i)`-entry
`⟨yData i, ∇ (φ j)(xData i)⟩ = ∑ l, yData i l * eval (xData i) (pderiv l (φ j))`. -/
noncomputable def gedmdMatrixA {n p m d_v : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (xData yData : Fin m → Fin n → ℝ) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun j i ↦
    ∑ l : Fin n, yData i l * eval (xData i) (pderiv l (φ j : MvPolynomial (Fin n) ℝ))

/-- Definitional formula for `gedmdMatrixA`. -/
theorem gedmdMatrixA_def {n p m d_v : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (xData yData : Fin m → Fin n → ℝ) :
    gedmdMatrixA φ xData yData = Matrix.of fun j i ↦
      ∑ l : Fin n, yData i l * eval (xData i) (pderiv l (φ j : MvPolynomial (Fin n) ℝ)) := rfl

/-- Entrywise evaluation formula for `gedmdMatrixA`. -/
@[simp, grind =]
theorem gedmdMatrixA_apply {n p m d_v : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (xData yData : Fin m → Fin n → ℝ) (j : Fin p) (i : Fin m) :
    gedmdMatrixA φ xData yData j i =
      ∑ l : Fin n, yData i l * eval (xData i) (pderiv l (φ j : MvPolynomial (Fin n) ℝ)) := rfl

/-- The `q × m` dictionary evaluation matrix `B` with `(k, i)`-entry `eval (xData i) (ϑ k)`. -/
noncomputable def gedmdMatrixB {n q m d_q : ℕ}
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData : Fin m → Fin n → ℝ) : Matrix (Fin q) (Fin m) ℝ :=
  Matrix.of fun k i ↦ eval (xData i) (ϑ k : MvPolynomial (Fin n) ℝ)

/-- Definitional formula for `gedmdMatrixB`. -/
theorem gedmdMatrixB_def {n q m d_q : ℕ}
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData : Fin m → Fin n → ℝ) :
    gedmdMatrixB ϑ xData =
      Matrix.of fun k i ↦ eval (xData i) (ϑ k : MvPolynomial (Fin n) ℝ) := rfl

/-- Entrywise evaluation formula for `gedmdMatrixB`. -/
@[simp, grind =]
theorem gedmdMatrixB_apply {n q m d_q : ℕ}
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData : Fin m → Fin n → ℝ) (k : Fin q) (i : Fin m) :
    gedmdMatrixB ϑ xData k i = eval (xData i) (ϑ k : MvPolynomial (Fin n) ℝ) := rfl

/-- Weighted gEDMD least-squares objective
`∑ i, ∑ j, w i * (⟨yData i, ∇ (φ j)(xData i)⟩ - ∑ k, G j k * ϑ k (xData i)) ^ 2`. -/
noncomputable def gedmdLeastSquaresObj {n p q m d_v d_q : ℕ} (w : Fin m → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) (G : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin p, w i *
    ((∑ l : Fin n, yData i l * eval (xData i) (pderiv l (φ j : MvPolynomial (Fin n) ℝ))) -
      ∑ k : Fin q, G j k * eval (xData i) (ϑ k : MvPolynomial (Fin n) ℝ)) ^ 2

/-- Definitional formula for `gedmdLeastSquaresObj`. -/
theorem gedmdLeastSquaresObj_def {n p q m d_v d_q : ℕ} (w : Fin m → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) (G : Matrix (Fin p) (Fin q) ℝ) :
    gedmdLeastSquaresObj w φ ϑ xData yData G =
      ∑ i : Fin m, ∑ j : Fin p, w i *
        ((∑ l : Fin n, yData i l * eval (xData i) (pderiv l (φ j : MvPolynomial (Fin n) ℝ))) -
          ∑ k : Fin q, G j k * eval (xData i) (ϑ k : MvPolynomial (Fin n) ℝ)) ^ 2 := rfl

/-- Identification of `gedmdLeastSquaresObj` with the general matrix weighted least-squares
objective `Matrix.weightedLeastSquaresObj w (gedmdMatrixA φ xData yData) (gedmdMatrixB ϑ xData)`.
-/
theorem gedmdLeastSquaresObj_eq_weightedLeastSquaresObj {n p q m d_v d_q : ℕ} (w : Fin m → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) (G : Matrix (Fin p) (Fin q) ℝ) :
    gedmdLeastSquaresObj w φ ϑ xData yData G =
      Matrix.weightedLeastSquaresObj w (gedmdMatrixA φ xData yData)
        (gedmdMatrixB ϑ xData) G := by
  simp only [gedmdLeastSquaresObj_def, Matrix.weightedLeastSquaresObj_def, Matrix.mul_apply,
    gedmdMatrixA_apply, gedmdMatrixB_apply]

/-- Nonnegativity of `gedmdLeastSquaresObj` for nonnegative weights. -/
theorem gedmdLeastSquaresObj_nonneg {n p q m d_v d_q : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) (G : Matrix (Fin p) (Fin q) ℝ) :
    0 ≤ gedmdLeastSquaresObj w φ ϑ xData yData G := by
  rw [gedmdLeastSquaresObj_eq_weightedLeastSquaresObj]
  exact Matrix.weightedLeastSquaresObj_nonneg hw _ _ G

/-- Closed-form pseudoinverse gEDMD estimator `(A W Bᵀ)(B W Bᵀ)†`. -/
noncomputable def gedmdMatrixG {n p q m d_v d_q : ℕ} (w : Fin m → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.weightedLeastSquares w (gedmdMatrixA φ xData yData) (gedmdMatrixB ϑ xData)

/-- Definitional formula for `gedmdMatrixG`. -/
theorem gedmdMatrixG_def {n p q m d_v d_q : ℕ} (w : Fin m → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) :
    gedmdMatrixG w φ ϑ xData yData =
      Matrix.weightedLeastSquares w (gedmdMatrixA φ xData yData) (gedmdMatrixB ϑ xData) := rfl

/-- When the weighted Gram matrix `B W Bᵀ` is invertible, `gedmdMatrixG` equals
`(A W Bᵀ) (B W Bᵀ)⁻¹`. -/
theorem gedmdMatrixG_eq_mul_inv {n p q m d_v d_q : ℕ} (w : Fin m → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ)
    (hGram : IsUnit (Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData))) :
    gedmdMatrixG w φ ϑ xData yData =
      Matrix.weightedLeastSquaresCross w (gedmdMatrixA φ xData yData) (gedmdMatrixB ϑ xData) *
        (Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData))⁻¹ := by
  rw [gedmdMatrixG_def, Matrix.weightedLeastSquares_eq_mul_inv _ _ _ hGram]

/-- Global optimality of `gedmdMatrixG` for any nonnegative weights without rank assumptions. -/
theorem isMinOn_gedmdMatrixG {n p q m d_v d_q : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) :
    IsMinOn (gedmdLeastSquaresObj w φ ϑ xData yData) Set.univ
      (gedmdMatrixG w φ ϑ xData yData) := by
  have hfun : gedmdLeastSquaresObj w φ ϑ xData yData =
      Matrix.weightedLeastSquaresObj w (gedmdMatrixA φ xData yData) (gedmdMatrixB ϑ xData) :=
    funext (gedmdLeastSquaresObj_eq_weightedLeastSquaresObj w φ ϑ xData yData)
  rw [hfun, gedmdMatrixG_def]
  exact Matrix.isMinOn_weightedLeastSquares hw _ _

/-- Unconditional weighted normal equation `G (B W Bᵀ) = A W Bᵀ` for `gedmdMatrixG` under
nonnegative weights. -/
theorem gedmdMatrixG_mul_gram {n p q m d_v d_q : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) :
    gedmdMatrixG w φ ϑ xData yData *
        Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData) =
      Matrix.weightedLeastSquaresCross w (gedmdMatrixA φ xData yData)
        (gedmdMatrixB ϑ xData) := by
  rw [gedmdMatrixG_def]
  exact Matrix.weightedLeastSquares_mul_gram hw _ _

/-- Normal-equation characterization of all global minimizers of `gedmdLeastSquaresObj` for
nonnegative weights without rank assumptions. -/
theorem isMinOn_gedmdLeastSquaresObj_iff {n p q m d_v d_q : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) (G : Matrix (Fin p) (Fin q) ℝ) :
    IsMinOn (gedmdLeastSquaresObj w φ ϑ xData yData) Set.univ G ↔
      G * Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData) =
        Matrix.weightedLeastSquaresCross w (gedmdMatrixA φ xData yData)
          (gedmdMatrixB ϑ xData) := by
  have hfun : gedmdLeastSquaresObj w φ ϑ xData yData =
      Matrix.weightedLeastSquaresObj w (gedmdMatrixA φ xData yData) (gedmdMatrixB ϑ xData) :=
    funext (gedmdLeastSquaresObj_eq_weightedLeastSquaresObj w φ ϑ xData yData)
  rw [hfun]
  exact Matrix.isMinOn_weightedLeastSquaresObj_iff hw _ _ G

/-- Strict minimal Frobenius norm property: among all global minimizers of `gedmdLeastSquaresObj`
for nonnegative weights, `gedmdMatrixG` is the unique minimizer of minimum Frobenius norm. -/
theorem norm_gedmdMatrixG_lt_of_isMinOn_of_ne {n p q m d_v d_q : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) {G : Matrix (Fin p) (Fin q) ℝ}
    (hG : IsMinOn (gedmdLeastSquaresObj w φ ϑ xData yData) Set.univ G)
    (hne : G ≠ gedmdMatrixG w φ ϑ xData yData) :
    ‖gedmdMatrixG w φ ϑ xData yData‖ < ‖G‖ := by
  have hfun : gedmdLeastSquaresObj w φ ϑ xData yData =
      Matrix.weightedLeastSquaresObj w (gedmdMatrixA φ xData yData) (gedmdMatrixB ϑ xData) :=
    funext (gedmdLeastSquaresObj_eq_weightedLeastSquaresObj w φ ϑ xData yData)
  rw [hfun] at hG
  rw [gedmdMatrixG_def] at hne ⊢
  exact Matrix.norm_weightedLeastSquares_lt_of_isMinOn_of_ne hw hG hne

/-- Uniqueness of the global minimizer of `gedmdLeastSquaresObj` when the weighted Gram matrix
is invertible and weights are nonnegative. -/
theorem unique_isMinOn_gedmdLeastSquaresObj_of_isUnit {n p q m d_v d_q : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ)
    (hGram : IsUnit (Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData)))
    (G : Matrix (Fin p) (Fin q) ℝ) :
    IsMinOn (gedmdLeastSquaresObj w φ ϑ xData yData) Set.univ G ↔
      G = gedmdMatrixG w φ ϑ xData yData := by
  have hfun : gedmdLeastSquaresObj w φ ϑ xData yData =
      Matrix.weightedLeastSquaresObj w (gedmdMatrixA φ xData yData) (gedmdMatrixB ϑ xData) :=
    funext (gedmdLeastSquaresObj_eq_weightedLeastSquaresObj w φ ϑ xData yData)
  rw [hfun, gedmdMatrixG_def]
  exact Matrix.unique_isMinOn_weightedLeastSquaresObj_of_isUnit hw _ _ hGram G

private lemma uniform_weights_nonneg (m : ℕ) (_ : Fin m) : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by
  positivity

/-- Uniform-weight specialization (`w i = 1 / m`) of global optimality of `gedmdMatrixG`. -/
theorem isMinOn_gedmdMatrixG_uniform {n p q m d_v d_q : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) :
    IsMinOn (gedmdLeastSquaresObj (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData) Set.univ
      (gedmdMatrixG (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData) :=
  isMinOn_gedmdMatrixG (uniform_weights_nonneg m) φ ϑ xData yData

/-- Uniform-weight specialization (`w i = 1 / m`) of the weighted normal equation. -/
theorem gedmdMatrixG_mul_gram_uniform {n p q m d_v d_q : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) :
    gedmdMatrixG (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData *
        Matrix.weightedLeastSquaresGram (fun _ ↦ (m : ℝ)⁻¹) (gedmdMatrixB ϑ xData) =
      Matrix.weightedLeastSquaresCross (fun _ ↦ (m : ℝ)⁻¹) (gedmdMatrixA φ xData yData)
        (gedmdMatrixB ϑ xData) :=
  gedmdMatrixG_mul_gram (uniform_weights_nonneg m) φ ϑ xData yData

/-- Uniform-weight specialization (`w i = 1 / m`) of the normal-equation minimizer
characterization. -/
theorem isMinOn_gedmdLeastSquaresObj_uniform_iff {n p q m d_v d_q : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) (G : Matrix (Fin p) (Fin q) ℝ) :
    IsMinOn (gedmdLeastSquaresObj (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData) Set.univ G ↔
      G * Matrix.weightedLeastSquaresGram (fun _ ↦ (m : ℝ)⁻¹) (gedmdMatrixB ϑ xData) =
        Matrix.weightedLeastSquaresCross (fun _ ↦ (m : ℝ)⁻¹) (gedmdMatrixA φ xData yData)
          (gedmdMatrixB ϑ xData) :=
  isMinOn_gedmdLeastSquaresObj_iff (uniform_weights_nonneg m) φ ϑ xData yData G

/-- Uniform-weight specialization (`w i = 1 / m`) of strict minimal Frobenius norm. -/
theorem norm_gedmdMatrixG_uniform_lt_of_isMinOn_of_ne {n p q m d_v d_q : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ) {G : Matrix (Fin p) (Fin q) ℝ}
    (hG : IsMinOn (gedmdLeastSquaresObj (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData) Set.univ G)
    (hne : G ≠ gedmdMatrixG (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData) :
    ‖gedmdMatrixG (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData‖ < ‖G‖ :=
  norm_gedmdMatrixG_lt_of_isMinOn_of_ne (uniform_weights_nonneg m) φ ϑ xData yData hG hne

/-- Uniform-weight specialization (`w i = 1 / m`) of minimizer uniqueness under invertible Gram
matrix. -/
theorem unique_isMinOn_gedmdLeastSquaresObj_uniform_of_isUnit {n p q m d_v d_q : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData yData : Fin m → Fin n → ℝ)
    (hGram : IsUnit (Matrix.weightedLeastSquaresGram (fun _ ↦ (m : ℝ)⁻¹)
      (gedmdMatrixB ϑ xData)))
    (G : Matrix (Fin p) (Fin q) ℝ) :
    IsMinOn (gedmdLeastSquaresObj (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData) Set.univ G ↔
      G = gedmdMatrixG (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData :=
  unique_isMinOn_gedmdLeastSquaresObj_of_isUnit (uniform_weights_nonneg m) φ ϑ xData yData hGram G

/-- Exact matrix representation of the Koopman generator `v ↦ lieDerivPoly f v` with respect to
bases `φ` of `restrictTotalDegree (Fin n) ℝ d_v` and `ϑ` of
`restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)`, for a polynomial vector field `f` of total degree
at most `d_f`. -/
noncomputable def gedmdExactLieMatrix {n p q d_v d_f : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (f : Fin n → MvPolynomial (Fin n) ℝ) (hf : ∀ l, (f l).totalDegree ≤ d_f) :
    Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun j k ↦
    ϑ.repr ⟨lieDerivPoly f (φ j : MvPolynomial (Fin n) ℝ),
      (mem_restrictTotalDegree _ _ _).mpr
        (totalDegree_lieDerivPoly_le ((mem_restrictTotalDegree _ _ _).mp (φ j).2) hf)⟩ k

/-- Definitional formula for `gedmdExactLieMatrix`. -/
theorem gedmdExactLieMatrix_def {n p q d_v d_f : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (f : Fin n → MvPolynomial (Fin n) ℝ) (hf : ∀ l, (f l).totalDegree ≤ d_f) :
    gedmdExactLieMatrix φ ϑ f hf = Matrix.of fun j k ↦
      ϑ.repr ⟨lieDerivPoly f (φ j : MvPolynomial (Fin n) ℝ),
        (mem_restrictTotalDegree _ _ _).mpr
          (totalDegree_lieDerivPoly_le ((mem_restrictTotalDegree _ _ _).mp (φ j).2) hf)⟩ k :=
  rfl

/-- Entrywise coordinate formula for `gedmdExactLieMatrix`. -/
theorem gedmdExactLieMatrix_apply {n p q d_v d_f : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (f : Fin n → MvPolynomial (Fin n) ℝ) (hf : ∀ l, (f l).totalDegree ≤ d_f)
    (j : Fin p) (k : Fin q) :
    gedmdExactLieMatrix φ ϑ f hf j k =
      ϑ.repr ⟨lieDerivPoly f (φ j : MvPolynomial (Fin n) ℝ),
        (mem_restrictTotalDegree _ _ _).mpr
          (totalDegree_lieDerivPoly_le ((mem_restrictTotalDegree _ _ _).mp (φ j).2) hf)⟩ k :=
  rfl

/-- Expanding row `j` of `gedmdExactLieMatrix` against the basis `ϑ` reproduces
`lieDerivPoly f (φ j)`. -/
theorem sum_gedmdExactLieMatrix_mul_basis {n p q d_v d_f : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (f : Fin n → MvPolynomial (Fin n) ℝ) (hf : ∀ l, (f l).totalDegree ≤ d_f) (j : Fin p) :
    ∑ k : Fin q, C (gedmdExactLieMatrix φ ϑ f hf j k) * (ϑ k : MvPolynomial (Fin n) ℝ) =
      lieDerivPoly f (φ j : MvPolynomial (Fin n) ℝ) := by
  have hmem : lieDerivPoly f (φ j : MvPolynomial (Fin n) ℝ) ∈
      restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1) :=
    (mem_restrictTotalDegree _ _ _).mpr
      (totalDegree_lieDerivPoly_le ((mem_restrictTotalDegree _ _ _).mp (φ j).2) hf)
  rw [← basisPolyLin_def ϑ]
  exact basisPolyLin_repr_eq_self ϑ hmem

/-- On exact polynomial ODE data `yData i l = eval (xData i) (f l)` of degree at most `d_f`, the
data matrix `gedmdMatrixA` factors exactly as `gedmdExactLieMatrix * gedmdMatrixB`. -/
theorem gedmdMatrixA_eq_exactLieMatrix_mul_gedmdMatrixB {n p q m d_v d_f : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (xData yData : Fin m → Fin n → ℝ)
    {f : Fin n → MvPolynomial (Fin n) ℝ} (hf : ∀ l, (f l).totalDegree ≤ d_f)
    (hy : ∀ i l, yData i l = eval (xData i) (f l)) :
    gedmdMatrixA φ xData yData = gedmdExactLieMatrix φ ϑ f hf * gedmdMatrixB ϑ xData := by
  ext j i
  rw [gedmdMatrixA_apply, Matrix.mul_apply]
  have hev := congrArg (eval (xData i)) (sum_gedmdExactLieMatrix_mul_basis φ ϑ f hf j)
  simp only [map_sum, map_mul, eval_C, eval_lieDerivPoly] at hev
  calc ∑ l : Fin n, yData i l * eval (xData i) (pderiv l (φ j : MvPolynomial (Fin n) ℝ))
      = ∑ l : Fin n, eval (xData i) (f l) *
          eval (xData i) (pderiv l (φ j : MvPolynomial (Fin n) ℝ)) := by
          refine Finset.sum_congr rfl fun l _ ↦ by rw [hy i l]
    _ = ∑ k : Fin q, gedmdExactLieMatrix φ ϑ f hf j k *
          eval (xData i) (ϑ k : MvPolynomial (Fin n) ℝ) := hev.symm
    _ = ∑ k : Fin q, gedmdExactLieMatrix φ ϑ f hf j k * gedmdMatrixB ϑ xData k i := rfl

/-- **Zero-error exact polynomial data theorem**: when `yData` comes exactly from a polynomial
vector field `f` of total degree at most `d_f`, `gedmdExactLieMatrix φ ϑ f hf` achieves zero
least-squares objective, `gedmdMatrixG` also achieves zero objective for any nonnegative weights,
and if the weighted Gram matrix is invertible then `gedmdMatrixG` uniquely recovers
`gedmdExactLieMatrix φ ϑ f hf`. -/
theorem gedmd_exact_polynomial_zero {n p q m d_v d_f : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (xData yData : Fin m → Fin n → ℝ)
    {f : Fin n → MvPolynomial (Fin n) ℝ} (hf : ∀ l, (f l).totalDegree ≤ d_f)
    (hy : ∀ i l, yData i l = eval (xData i) (f l)) :
    gedmdLeastSquaresObj w φ ϑ xData yData (gedmdExactLieMatrix φ ϑ f hf) = 0 ∧
      gedmdLeastSquaresObj w φ ϑ xData yData (gedmdMatrixG w φ ϑ xData yData) = 0 ∧
      (IsUnit (Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData)) →
        gedmdMatrixG w φ ϑ xData yData = gedmdExactLieMatrix φ ϑ f hf) := by
  have htrue : gedmdLeastSquaresObj w φ ϑ xData yData (gedmdExactLieMatrix φ ϑ f hf) = 0 := by
    rw [gedmdLeastSquaresObj_eq_weightedLeastSquaresObj,
      gedmdMatrixA_eq_exactLieMatrix_mul_gedmdMatrixB φ ϑ xData yData hf hy,
      Matrix.weightedLeastSquaresObj_self_mul]
  have hG_le : gedmdLeastSquaresObj w φ ϑ xData yData (gedmdMatrixG w φ ϑ xData yData) ≤
      gedmdLeastSquaresObj w φ ϑ xData yData (gedmdExactLieMatrix φ ϑ f hf) :=
    (isMinOn_univ_iff.mp (isMinOn_gedmdMatrixG hw φ ϑ xData yData)) _
  have hG_zero : gedmdLeastSquaresObj w φ ϑ xData yData (gedmdMatrixG w φ ϑ xData yData) = 0 :=
    le_antisymm (htrue ▸ hG_le) (gedmdLeastSquaresObj_nonneg hw φ ϑ xData yData _)
  refine ⟨htrue, hG_zero, fun hGram ↦ ?_⟩
  have hmin_true : IsMinOn (gedmdLeastSquaresObj w φ ϑ xData yData) Set.univ
      (gedmdExactLieMatrix φ ϑ f hf) := by
    rw [isMinOn_univ_iff]
    intro G
    rw [htrue]
    exact gedmdLeastSquaresObj_nonneg hw φ ϑ xData yData G
  exact ((unique_isMinOn_gedmdLeastSquaresObj_of_isUnit hw φ ϑ xData yData hGram _).mp
    hmin_true).symm

/-- Direct corollary of `gedmd_exact_polynomial_zero`: when the weighted Gram matrix is invertible
on exact polynomial data of degree at most `d_f`, `gedmdMatrixG` equals `gedmdExactLieMatrix`. -/
theorem gedmdMatrixG_eq_exactLieMatrix_of_isUnit {n p q m d_v d_f : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (xData yData : Fin m → Fin n → ℝ)
    (hGram : IsUnit (Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData)))
    {f : Fin n → MvPolynomial (Fin n) ℝ} (hf : ∀ l, (f l).totalDegree ≤ d_f)
    (hy : ∀ i l, yData i l = eval (xData i) (f l)) :
    gedmdMatrixG w φ ϑ xData yData = gedmdExactLieMatrix φ ϑ f hf :=
  (gedmd_exact_polynomial_zero hw φ ϑ xData yData hf hy).2.2 hGram

/-- Uniform-weight specialization (`w i = 1 / m`) of `gedmd_exact_polynomial_zero`. -/
theorem gedmd_exact_polynomial_zero_uniform {n p q m d_v d_f : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (xData yData : Fin m → Fin n → ℝ)
    {f : Fin n → MvPolynomial (Fin n) ℝ} (hf : ∀ l, (f l).totalDegree ≤ d_f)
    (hy : ∀ i l, yData i l = eval (xData i) (f l)) :
    gedmdLeastSquaresObj (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData
        (gedmdExactLieMatrix φ ϑ f hf) = 0 ∧
      gedmdLeastSquaresObj (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData
        (gedmdMatrixG (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData) = 0 ∧
      (IsUnit (Matrix.weightedLeastSquaresGram (fun _ ↦ (m : ℝ)⁻¹)
          (gedmdMatrixB ϑ xData)) →
        gedmdMatrixG (fun _ ↦ (m : ℝ)⁻¹) φ ϑ xData yData =
          gedmdExactLieMatrix φ ϑ f hf) :=
  gedmd_exact_polynomial_zero (uniform_weights_nonneg m) φ ϑ xData yData hf hy

private lemma dotProduct_weightedGram_mulVec {n q m d_q : ℕ} (w : Fin m → ℝ)
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData : Fin m → Fin n → ℝ) (v : Fin q → ℝ) :
    star v ⬝ᵥ (Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData) *ᵥ v) =
      ∑ i : Fin m, w i * (eval (xData i) (basisPolyLin ϑ v)) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.weightedLeastSquaresGram_apply,
    gedmdMatrixB_apply, eval_basisPolyLin, Finset.mul_sum, Finset.sum_mul]
  calc ∑ j : Fin q, ∑ k : Fin q, ∑ i : Fin m,
        v j * (eval (xData i) (ϑ j : MvPolynomial (Fin n) ℝ) * w i *
          eval (xData i) (ϑ k : MvPolynomial (Fin n) ℝ) * v k)
      = ∑ j : Fin q, ∑ i : Fin m, ∑ k : Fin q,
          v j * (eval (xData i) (ϑ j : MvPolynomial (Fin n) ℝ) * w i *
            eval (xData i) (ϑ k : MvPolynomial (Fin n) ℝ) * v k) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j : Fin q, ∑ k : Fin q,
          v j * (eval (xData i) (ϑ j : MvPolynomial (Fin n) ℝ) * w i *
            eval (xData i) (ϑ k : MvPolynomial (Fin n) ℝ) * v k) := Finset.sum_comm
    _ = ∑ i : Fin m, w i *
          (∑ j : Fin q, v j * eval (xData i) (ϑ j : MvPolynomial (Fin n) ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Characterization of weighted Gram matrix invertibility for strictly positive weights:
`Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData)` is invertible if and only if
`xData` is unisolvent on `restrictTotalDegree (Fin n) ℝ d_q`. -/
theorem isUnit_weightedLeastSquaresGram_gedmdMatrixB_iff {n q m d_q : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i)
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (xData : Fin m → Fin n → ℝ) :
    IsUnit (Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData)) ↔
      ∀ p ∈ restrictTotalDegree (Fin n) ℝ d_q, (∀ i : Fin m, eval (xData i) p = 0) → p = 0 := by
  have hpsd : (Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData)).PosSemidef :=
    Matrix.weightedLeastSquaresGram_posSemidef (fun i ↦ (hw i).le) _
  rw [← hpsd.posDef_iff_isUnit, hpsd.posDef_iff_mulVec_injective]
  constructor
  · intro hinj p hp heval
    obtain ⟨v, rfl⟩ := basisPolyLin_surjective ϑ p hp
    have hdot : star v ⬝ᵥ
        (Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData) *ᵥ v) = 0 := by
      rw [dotProduct_weightedGram_mulVec]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [heval i, zero_pow two_ne_zero, mul_zero]
    have hv0 : Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData) *ᵥ v = 0 :=
      hpsd.dotProduct_mulVec_zero_iff.mp hdot
    have hv_eq : v = 0 := hinj (hv0.trans (Matrix.mulVec_zero _).symm)
    rw [hv_eq, map_zero]
  · intro huni u v huv
    have hsub : Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData) *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hdot : star (u - v) ⬝ᵥ
        (Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData) *ᵥ (u - v)) = 0 := by
      rw [hsub, dotProduct_zero]
    rw [dotProduct_weightedGram_mulVec] at hdot
    have hterm : ∀ i : Fin m,
        w i * (eval (xData i) (basisPolyLin ϑ (u - v))) ^ 2 = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hw j).le (sq_nonneg _)).mp hdot i (Finset.mem_univ i)
    have hev : ∀ i : Fin m, eval (xData i) (basisPolyLin ϑ (u - v)) = 0 := fun i ↦ by
      rcases mul_eq_zero.mp (hterm i) with hwi | hsq
      · exact absurd hwi (hw i).ne'
      · exact sq_eq_zero_iff.mp hsq
    have hp0 : basisPolyLin ϑ (u - v) = 0 :=
      huni _ (basisPolyLin_mem_restrictTotalDegree ϑ (u - v)) hev
    exact sub_eq_zero.mp (basisPolyLin_injective ϑ (hp0.trans (map_zero _).symm))

end GeneratorEDMD

/-! ## 3. Data-Driven Lyapunov SOS Optimization Problems -/

section DataDrivenLyapunov

/-- Polynomial approximation of the Lie derivative `⟨f, ∇ v⟩` for `v = basisPolyLin φ u` built
from the gEDMD matrix `G` and basis `ϑ`: `∑ j, C (u j) * ∑ k, C (G j k) * ϑ k`. -/
noncomputable def gedmdLieApproxPoly {n p q d_q : ℕ}
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin p, C (u j) * (∑ k : Fin q, C (G j k) * (ϑ k : MvPolynomial (Fin n) ℝ))

/-- Definitional formula for `gedmdLieApproxPoly`. -/
theorem gedmdLieApproxPoly_def {n p q d_q : ℕ}
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) :
    gedmdLieApproxPoly ϑ G u =
      ∑ j : Fin p, C (u j) * (∑ k : Fin q, C (G j k) * (ϑ k : MvPolynomial (Fin n) ℝ)) := rfl

/-- Pointwise evaluation formula for `gedmdLieApproxPoly`. -/
@[simp, grind =]
theorem eval_gedmdLieApproxPoly {n p q d_q : ℕ}
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (x : Fin n → ℝ) :
    eval x (gedmdLieApproxPoly ϑ G u) =
      ∑ j : Fin p, u j * ∑ k : Fin q, G j k * eval x (ϑ k : MvPolynomial (Fin n) ℝ) := by
  simp only [gedmdLieApproxPoly_def, map_sum, map_mul, eval_C]

/-- The gEDMD Lie-derivative approximation polynomial `gedmdLieApproxPoly ϑ G u` has total
degree at most `d_q`. -/
theorem gedmdLieApproxPoly_totalDegree_le {n p q d_q : ℕ}
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ d_q))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) :
    (gedmdLieApproxPoly ϑ G u).totalDegree ≤ d_q := by
  rw [gedmdLieApproxPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦ (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (mem_restrictTotalDegree _ _ _).mp (ϑ k).2

/-- When `G` equals the exact generator representation matrix `gedmdExactLieMatrix φ ϑ f hf`,
`gedmdLieApproxPoly ϑ G u` equals `lieDerivPoly f (basisPolyLin φ u)`. -/
theorem gedmdLieApproxPoly_exactLieMatrix {n p q d_v d_f : ℕ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    {f : Fin n → MvPolynomial (Fin n) ℝ} (hf : ∀ l, (f l).totalDegree ≤ d_f) (u : Fin p → ℝ) :
    gedmdLieApproxPoly ϑ (gedmdExactLieMatrix φ ϑ f hf) u =
      lieDerivPoly f (basisPolyLin φ u) := by
  rw [gedmdLieApproxPoly_def, lieDerivPoly_basisPolyLin]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [sum_gedmdExactLieMatrix_mul_basis]

/-- Data-driven Lyapunov dissipation polynomial
`C b - (basisPolyLin φ u + C α * gedmdLieApproxPoly ϑ G u)`. -/
noncomputable def dataLyapDissipPoly {n p q d_v d_f : ℕ} (α : ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ) : MvPolynomial (Fin n) ℝ :=
  C b - (basisPolyLin φ u + C α * gedmdLieApproxPoly ϑ G u)

/-- Definitional formula for `dataLyapDissipPoly`. -/
theorem dataLyapDissipPoly_def {n p q d_v d_f : ℕ} (α : ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ) :
    dataLyapDissipPoly α φ ϑ G u b =
      C b - (basisPolyLin φ u + C α * gedmdLieApproxPoly ϑ G u) := rfl

/-- Pointwise evaluation formula for `dataLyapDissipPoly`. -/
@[simp, grind =]
theorem eval_dataLyapDissipPoly {n p q d_v d_f : ℕ} (α : ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    eval x (dataLyapDissipPoly α φ ϑ G u b) =
      b - (dotProduct u (fun j ↦ eval x (φ j : MvPolynomial (Fin n) ℝ)) +
        α * ∑ j : Fin p, u j *
          ∑ k : Fin q, G j k * eval x (ϑ k : MvPolynomial (Fin n) ℝ)) := by
  simp only [dataLyapDissipPoly_def, map_sub, map_add, map_mul, eval_C, eval_basisPolyLin,
    eval_gedmdLieApproxPoly]

private lemma totalDegree_sub_le' {σ : Type*} {p q : MvPolynomial σ ℝ} :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (totalDegree_add p (-q)).trans (max_le_max_left _ ?_)
  simpa only [neg_one_smul] using totalDegree_smul_le (-1 : ℝ) q

/-- When `1 ≤ d_f`, `dataLyapDissipPoly α φ ϑ G u b` has total degree at most `d_v + d_f - 1`. -/
theorem dataLyapDissipPoly_totalDegree_le {n p q d_v d_f : ℕ} (hdf : 1 ≤ d_f) (α : ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ) :
    (dataLyapDissipPoly α φ ϑ G u b).totalDegree ≤ d_v + d_f - 1 := by
  rw [dataLyapDissipPoly_def]
  refine totalDegree_sub_le'.trans (max_le (by simp) ?_)
  refine (totalDegree_add _ _).trans (max_le ((basisPolyLin_totalDegree_le φ u).trans (by omega))
    ((totalDegree_mul _ _).trans (by simp [gedmdLieApproxPoly_totalDegree_le])))

/-- Membership of `dataLyapDissipPoly α φ ϑ G u b` in
`restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)` when `1 ≤ d_f`. -/
theorem dataLyapDissipPoly_mem_restrictTotalDegree {n p q d_v d_f : ℕ} (hdf : 1 ≤ d_f) (α : ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ) :
    dataLyapDissipPoly α φ ϑ G u b ∈ restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1) :=
  (mem_restrictTotalDegree _ _ _).mpr (dataLyapDissipPoly_totalDegree_le hdf α φ ϑ G u b)

/-- Bundled element of `restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)` representing
`dataLyapDissipPoly α φ ϑ G u b` when `1 ≤ d_f`. -/
noncomputable def dataLyapDissipElem {n p q d_v d_f : ℕ} (hdf : 1 ≤ d_f) (α : ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ) :
    restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1) :=
  ⟨dataLyapDissipPoly α φ ϑ G u b, dataLyapDissipPoly_mem_restrictTotalDegree hdf α φ ϑ G u b⟩

/-- Underlying polynomial coercion of `dataLyapDissipElem`. -/
@[simp]
theorem coe_dataLyapDissipElem {n p q d_v d_f : ℕ} (hdf : 1 ≤ d_f) (α : ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ) :
    (dataLyapDissipElem hdf α φ ϑ G u b : MvPolynomial (Fin n) ℝ) =
      dataLyapDissipPoly α φ ϑ G u b := rfl

/-- Feasibility predicate for the constrained data-driven Lyapunov SOS optimization problem. -/
def IsFeasibleDataLyapCNSTR {n p q : ℕ} (d_v d_f : ℕ) (α : ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ) : Prop :=
  IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u - quadPenaltyPoly Λ μ) ∧
    IsBoundedDegreeSOS ((d_v + d_f - 1) / 2) (dataLyapDissipPoly α φ ϑ G u b)

/-- Definitional formula for `IsFeasibleDataLyapCNSTR`. -/
theorem isFeasibleDataLyapCNSTR_def {n p q : ℕ} (d_v d_f : ℕ) (α : ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ) :
    IsFeasibleDataLyapCNSTR d_v d_f α Λ μ φ ϑ G u b =
      (IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u - quadPenaltyPoly Λ μ) ∧
        IsBoundedDegreeSOS ((d_v + d_f - 1) / 2) (dataLyapDissipPoly α φ ϑ G u b)) := rfl

/-- Characterization of `IsFeasibleDataLyapCNSTR`. -/
@[grind =]
theorem isFeasibleDataLyapCNSTR_iff {n p q d_v d_f : ℕ} {α : ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1))}
    {G : Matrix (Fin p) (Fin q) ℝ} {u : Fin p → ℝ} {b : ℝ} :
    IsFeasibleDataLyapCNSTR d_v d_f α Λ μ φ ϑ G u b ↔
      IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u - quadPenaltyPoly Λ μ) ∧
        IsBoundedDegreeSOS ((d_v + d_f - 1) / 2) (dataLyapDissipPoly α φ ϑ G u b) := Iff.rfl

/-- Any feasible coefficient vector `u` for the constrained data-driven Lyapunov SOS problem
with invertible `Λ` induces a norm-coercive polynomial `polyScalarEval (basisPolyLin φ u)`. -/
theorem IsFeasibleDataLyapCNSTR.isCoercive {n p q d_v d_f : ℕ} {α b : ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1))}
    {G : Matrix (Fin p) (Fin q) ℝ} {u : Fin p → ℝ}
    (hΛ : IsUnit Λ) (hfeas : IsFeasibleDataLyapCNSTR d_v d_f α Λ μ φ ϑ G u b) :
    ODE.IsCoercive (polyScalarEval (basisPolyLin φ u)) := by
  refine isCoercive_polyScalarEval_of_quadPenaltyPoly_le (μ := μ) hΛ fun x ↦ ?_
  have hx := hfeas.1.eval_nonneg x
  rw [map_sub] at hx; linarith

/-- If the `ϑ`-expansion of `G` reproduces `lieDerivPoly f (φ j)` for every basis function `φ j`,
then any feasible pair `(u, b)` for `IsFeasibleDataLyapCNSTR` yields an SOS-feasible Lyapunov pair
`(basisPolyLin φ u, b)` for the polynomial ODE `f`. -/
theorem IsFeasibleDataLyapCNSTR.to_feasibleLyapSOS {n p q d_v d_f : ℕ} {α b : ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1))}
    {G : Matrix (Fin p) (Fin q) ℝ} {u : Fin p → ℝ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    (hexact : ∀ j : Fin p,
      ∑ k : Fin q, C (G j k) * (ϑ k : MvPolynomial (Fin n) ℝ) =
        lieDerivPoly f (φ j : MvPolynomial (Fin n) ℝ))
    (hfeas : IsFeasibleDataLyapCNSTR d_v d_f α Λ μ φ ϑ G u b) :
    IsFeasibleLyapSOS α d_v d_f Λ μ f (basisPolyLin φ u) b := by
  have hlie : gedmdLieApproxPoly ϑ G u = lieDerivPoly f (basisPolyLin φ u) := by
    rw [gedmdLieApproxPoly_def, lieDerivPoly_basisPolyLin]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hexact j]
  have hdiss : C b - basisPolyLin φ u - C α * lieDerivPoly f (basisPolyLin φ u) =
      dataLyapDissipPoly α φ ϑ G u b := by rw [dataLyapDissipPoly_def, hlie]; ring
  exact ⟨basisPolyLin_totalDegree_le φ u, hfeas.1, hdiss ▸ hfeas.2⟩

/-- When `G` reproduces `lieDerivPoly f (φ j)` for a polynomial vector field `f`, `Λ` is
invertible, and `0 < α`, any feasible solution `(u, b)` of `IsFeasibleDataLyapCNSTR` produces a
compact absorbing set `{x | polyScalarEval (basisPolyLin φ u) x ≤ b}` for `polyVectorFieldEval f`.
-/
theorem IsFeasibleDataLyapCNSTR.exactODE_isAbsorbingSet {n p q d_v d_f : ℕ} {α b : ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1))}
    {G : Matrix (Fin p) (Fin q) ℝ} {u : Fin p → ℝ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    (hΛ : IsUnit Λ) (hα : 0 < α)
    (hexact : ∀ j : Fin p,
      ∑ k : Fin q, C (G j k) * (ϑ k : MvPolynomial (Fin n) ℝ) =
        lieDerivPoly f (φ j : MvPolynomial (Fin n) ℝ))
    (hfeas : IsFeasibleDataLyapCNSTR d_v d_f α Λ μ φ ϑ G u b) :
    ODE.IsAbsorbingSet (polyVectorFieldEval f)
      {x : EuclideanSpace ℝ (Fin n) | polyScalarEval (basisPolyLin φ u) x ≤ b} :=
  (hfeas.to_feasibleLyapSOS hexact).isAbsorbingSet hΛ hα

/-- Absorbing-set certificate directly from gEDMD estimation on exact polynomial data of degree at
most `d_f` when the weighted Gram matrix is invertible and weights are nonnegative. -/
theorem IsFeasibleDataLyapCNSTR.exactODE_isAbsorbingSet_of_isUnit_gram {n p q m d_v d_f : ℕ}
    {α b : ℝ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1))}
    {xData yData : Fin m → Fin n → ℝ} {u : Fin p → ℝ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    (hΛ : IsUnit Λ) (hα : 0 < α)
    (hGram : IsUnit (Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ xData)))
    (hf : ∀ l, (f l).totalDegree ≤ d_f) (hy : ∀ i l, yData i l = eval (xData i) (f l))
    (hfeas : IsFeasibleDataLyapCNSTR d_v d_f α Λ μ φ ϑ
      (gedmdMatrixG w φ ϑ xData yData) u b) :
    ODE.IsAbsorbingSet (polyVectorFieldEval f)
      {x : EuclideanSpace ℝ (Fin n) | polyScalarEval (basisPolyLin φ u) x ≤ b} := by
  have hG := gedmdMatrixG_eq_exactLieMatrix_of_isUnit hw φ ϑ xData yData hGram hf hy
  rw [hG] at hfeas
  exact hfeas.exactODE_isAbsorbingSet hΛ hα (sum_gedmdExactLieMatrix_mul_basis φ ϑ f hf)

/-- Canonical `ℓ²` norm of basis coefficients on `restrictTotalDegree (Fin n) ℝ D` with respect
to a `Fin q`-indexed basis `ϑ`, packaged as a `Seminorm`. -/
noncomputable def polyCoeffL2Norm {n q D : ℕ}
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ D)) :
    Seminorm ℝ (restrictTotalDegree (Fin n) ℝ D) :=
  (normSeminorm ℝ (EuclideanSpace ℝ (Fin q))).comp
    ((WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toLinearMap.comp ϑ.equivFun.toLinearMap)

/-- Definitional formula for `polyCoeffL2Norm`. -/
theorem polyCoeffL2Norm_def {n q D : ℕ}
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ D)) :
    polyCoeffL2Norm ϑ = (normSeminorm ℝ (EuclideanSpace ℝ (Fin q))).comp
      ((WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toLinearMap.comp ϑ.equivFun.toLinearMap) := rfl

/-- Explicit `ℓ²` coordinate formula `√(∑ k, (ϑ.repr σ k) ^ 2)` for `polyCoeffL2Norm ϑ σ`. -/
theorem polyCoeffL2Norm_apply {n q D : ℕ}
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ D))
    (σ : restrictTotalDegree (Fin n) ℝ D) :
    polyCoeffL2Norm ϑ σ = Real.sqrt (∑ k : Fin q, (ϑ.repr σ k) ^ 2) := by
  rw [polyCoeffL2Norm_def, Seminorm.comp_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, coe_normSeminorm]
  change ‖WithLp.toLp 2 (ϑ.equivFun σ)‖ = Real.sqrt (∑ k : Fin q, (ϑ.repr σ k) ^ 2)
  rw [EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun k _ ↦ by
    rw [Real.norm_eq_abs, sq_abs, ϑ.equivFun_apply])

/-- Squared `ℓ²` coordinate formula for `polyCoeffL2Norm ϑ σ`. -/
theorem polyCoeffL2Norm_sq {n q D : ℕ}
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ D))
    (σ : restrictTotalDegree (Fin n) ℝ D) :
    polyCoeffL2Norm ϑ σ ^ 2 = ∑ k : Fin q, (ϑ.repr σ k) ^ 2 := by
  rw [polyCoeffL2Norm_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Definiteness of `polyCoeffL2Norm`: `polyCoeffL2Norm ϑ σ = 0` if and only if `σ = 0`. -/
theorem polyCoeffL2Norm_eq_zero_iff {n q D : ℕ}
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ D))
    (σ : restrictTotalDegree (Fin n) ℝ D) :
    polyCoeffL2Norm ϑ σ = 0 ↔ σ = 0 := by
  rw [polyCoeffL2Norm_def, Seminorm.comp_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, coe_normSeminorm, norm_eq_zero]
  simp only [EmbeddingLike.map_eq_zero_iff]

/-- Feasibility predicate for the penalized data-driven Lyapunov SOS problem. -/
def IsFeasibleDataLyapPenalized {n p : ℕ} (d_v d_f : ℕ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (u : Fin p → ℝ) (σ : restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)) : Prop :=
  IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u - quadPenaltyPoly Λ μ) ∧
    IsBoundedDegreeSOS ((d_v + d_f - 1) / 2) (σ : MvPolynomial (Fin n) ℝ)

/-- Definitional formula for `IsFeasibleDataLyapPenalized`. -/
theorem isFeasibleDataLyapPenalized_def {n p : ℕ} (d_v d_f : ℕ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (u : Fin p → ℝ) (σ : restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)) :
    IsFeasibleDataLyapPenalized d_v d_f Λ μ φ u σ =
      (IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u - quadPenaltyPoly Λ μ) ∧
        IsBoundedDegreeSOS ((d_v + d_f - 1) / 2) (σ : MvPolynomial (Fin n) ℝ)) := rfl

/-- Characterization of `IsFeasibleDataLyapPenalized`. -/
@[grind =]
theorem isFeasibleDataLyapPenalized_iff {n p d_v d_f : ℕ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {u : Fin p → ℝ} {σ : restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)} :
    IsFeasibleDataLyapPenalized d_v d_f Λ μ φ u σ ↔
      IsBoundedDegreeSOS (d_v / 2) (basisPolyLin φ u - quadPenaltyPoly Λ μ) ∧
        IsBoundedDegreeSOS ((d_v + d_f - 1) / 2) (σ : MvPolynomial (Fin n) ℝ) := Iff.rfl

/-- Any feasible coefficient vector `u` for the penalized data-driven Lyapunov SOS problem with
invertible `Λ` induces a norm-coercive polynomial `polyScalarEval (basisPolyLin φ u)`. -/
theorem IsFeasibleDataLyapPenalized.isCoercive {n p d_v d_f : ℕ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {u : Fin p → ℝ} {σ : restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)}
    (hΛ : IsUnit Λ) (hfeas : IsFeasibleDataLyapPenalized d_v d_f Λ μ φ u σ) :
    ODE.IsCoercive (polyScalarEval (basisPolyLin φ u)) := by
  refine isCoercive_polyScalarEval_of_quadPenaltyPoly_le (μ := μ) hΛ fun x ↦ ?_
  have hx := hfeas.1.eval_nonneg x
  rw [map_sub] at hx; linarith

/-- Objective of the penalized data-driven Lyapunov SOS optimization problem with respect to an
arbitrary polynomial-space seminorm `N` on `restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)`. -/
noncomputable def dataLyapPenalizedObj {n p q d_v d_f : ℕ} (hdf : 1 ≤ d_f) (α κ : ℝ)
    (N : Seminorm ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ)
    (σ : restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)) : ℝ :=
  |b| + κ * N (dataLyapDissipElem hdf α φ ϑ G u b - σ)

/-- Definitional formula for `dataLyapPenalizedObj`. -/
theorem dataLyapPenalizedObj_def {n p q d_v d_f : ℕ} (hdf : 1 ≤ d_f) (α κ : ℝ)
    (N : Seminorm ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ)
    (σ : restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)) :
    dataLyapPenalizedObj hdf α κ N φ ϑ G u b σ =
      |b| + κ * N (dataLyapDissipElem hdf α φ ϑ G u b - σ) := rfl

/-- Nonnegativity of `dataLyapPenalizedObj` when `0 ≤ κ`. -/
theorem dataLyapPenalizedObj_nonneg {n p q d_v d_f : ℕ} (hdf : 1 ≤ d_f) {α κ : ℝ}
    (hκ : 0 ≤ κ) (N : Seminorm ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ)
    (σ : restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)) :
    0 ≤ dataLyapPenalizedObj hdf α κ N φ ϑ G u b σ :=
  add_nonneg (abs_nonneg b) (mul_nonneg hκ (apply_nonneg N _))

/-- Under `0 < κ` and the canonical `ℓ²` norm `polyCoeffL2Norm ϑ`, a penalized-feasible triple
`(u, b, σ)` achieves objective `|b|` if and only if `(u, b)` is feasible for the constrained
problem and `σ` matches `dataLyapDissipPoly α φ ϑ G u b`. -/
theorem dataLyapPenalizedObj_polyCoeffL2Norm_eq_abs_iff {n p q d_v d_f : ℕ}
    (hdf : 1 ≤ d_f) {α κ : ℝ} (hκ : 0 < κ) {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (b : ℝ)
    (σ : restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1))
    (hpen : IsFeasibleDataLyapPenalized d_v d_f Λ μ φ u σ) :
    dataLyapPenalizedObj hdf α κ (polyCoeffL2Norm ϑ) φ ϑ G u b σ = |b| ↔
      IsFeasibleDataLyapCNSTR d_v d_f α Λ μ φ ϑ G u b ∧
        (σ : MvPolynomial (Fin n) ℝ) = dataLyapDissipPoly α φ ϑ G u b := by
  rw [dataLyapPenalizedObj_def, add_eq_left, mul_eq_zero, polyCoeffL2Norm_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (rfl | hσ)
    · exact absurd rfl hκ.ne'
    · have hσ_coe : (σ : MvPolynomial (Fin n) ℝ) = dataLyapDissipPoly α φ ϑ G u b := by
        rw [← hσ, coe_dataLyapDissipElem]
      exact ⟨⟨hpen.1, hσ_coe ▸ hpen.2⟩, hσ_coe⟩
  · rintro ⟨_, hσ_coe⟩
    exact Or.inr (Subtype.ext (by rw [coe_dataLyapDissipElem, hσ_coe]))

/-- **Unconditional feasibility of the penalized data-driven Lyapunov SOS problem**: for `2 ≤ d_v`,
expanding `quadPenaltyPoly Λ μ` in the basis `φ` and choosing `σ = 0` yields a feasible point with
`basisPolyLin φ u = quadPenaltyPoly Λ μ`. -/
theorem exists_feasible_dataLyapPenalized {n p d_v : ℕ} (d_f : ℕ) (hdv : 2 ≤ d_v)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)) :
    ∃ (u : Fin p → ℝ) (σ : restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)),
      IsFeasibleDataLyapPenalized d_v d_f Λ μ φ u σ ∧
        basisPolyLin φ u = quadPenaltyPoly Λ μ ∧ σ = 0 := by
  have hmem : quadPenaltyPoly Λ μ ∈ restrictTotalDegree (Fin n) ℝ d_v :=
    (mem_restrictTotalDegree _ _ _).mpr ((quadPenaltyPoly_totalDegree_le Λ μ).trans hdv)
  let u : Fin p → ℝ := fun j ↦ φ.repr ⟨quadPenaltyPoly Λ μ, hmem⟩ j
  have hu : basisPolyLin φ u = quadPenaltyPoly Λ μ := basisPolyLin_repr_eq_self φ hmem
  exact ⟨u, 0, ⟨by rw [hu, sub_self]; exact isBoundedDegreeSOS_zero _,
    isBoundedDegreeSOS_zero _⟩, hu, rfl⟩

/-- Explicit `(u, b = 0, σ = 0)` feasibility witness for the penalized problem together with its
exact objective value when `2 ≤ d_v` and `1 ≤ d_f`. -/
theorem feasible_dataLyapPenalized_zero_witness {n p q d_v d_f : ℕ} (hdv : 2 ≤ d_v)
    (hdf : 1 ≤ d_f) (α κ : ℝ) (N : Seminorm ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ) :
    let u : Fin p → ℝ := fun j ↦ φ.repr ⟨quadPenaltyPoly Λ μ,
      (mem_restrictTotalDegree _ _ _).mpr ((quadPenaltyPoly_totalDegree_le Λ μ).trans hdv)⟩ j
    IsFeasibleDataLyapPenalized d_v d_f Λ μ φ u 0 ∧
      basisPolyLin φ u = quadPenaltyPoly Λ μ ∧
      dataLyapPenalizedObj hdf α κ N φ ϑ G u 0 0 =
        κ * N (dataLyapDissipElem hdf α φ ϑ G u 0) := by
  intro u
  have hmem : quadPenaltyPoly Λ μ ∈ restrictTotalDegree (Fin n) ℝ d_v :=
    (mem_restrictTotalDegree _ _ _).mpr ((quadPenaltyPoly_totalDegree_le Λ μ).trans hdv)
  have hu : basisPolyLin φ u = quadPenaltyPoly Λ μ := basisPolyLin_repr_eq_self φ hmem
  exact ⟨⟨by rw [hu, sub_self]; exact isBoundedDegreeSOS_zero _, isBoundedDegreeSOS_zero _⟩, hu,
    by simp [dataLyapPenalizedObj_def]⟩

/-- Any feasible solution `(u, b)` of the constrained data-driven Lyapunov problem lifts to a
feasible point `(u, b, dataLyapDissipElem hdf α φ ϑ G u b)` of the penalized problem with zero
penalty and objective value `|b|`. -/
theorem IsFeasibleDataLyapCNSTR.to_penalized {n p q d_v d_f : ℕ} (hdf : 1 ≤ d_f)
    {α : ℝ} (κ : ℝ) (N : Seminorm ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v)}
    {ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1))}
    {G : Matrix (Fin p) (Fin q) ℝ} {u : Fin p → ℝ} {b : ℝ}
    (hfeas : IsFeasibleDataLyapCNSTR d_v d_f α Λ μ φ ϑ G u b) :
    IsFeasibleDataLyapPenalized d_v d_f Λ μ φ u (dataLyapDissipElem hdf α φ ϑ G u b) ∧
      dataLyapPenalizedObj hdf α κ N φ ϑ G u b (dataLyapDissipElem hdf α φ ϑ G u b) = |b| :=
  ⟨⟨hfeas.1, by rw [coe_dataLyapDissipElem]; exact hfeas.2⟩,
    by rw [dataLyapPenalizedObj_def, sub_self, map_zero, mul_zero, add_zero]⟩

/-- Whenever the constrained data-driven Lyapunov problem is feasible, the `sInf` optimal value
of the penalized problem is at most the `sInf` optimal value of the constrained problem. -/
theorem sInf_dataLyapPenalizedObj_le_cnstr {n p q d_v d_f : ℕ} (hdf : 1 ≤ d_f) {α κ : ℝ}
    (hκ : 0 ≤ κ) (N : Seminorm ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ)
    (hfeas : ∃ u b, IsFeasibleDataLyapCNSTR d_v d_f α Λ μ φ ϑ G u b) :
    sInf {r : ℝ | ∃ u b σ, IsFeasibleDataLyapPenalized d_v d_f Λ μ φ u σ ∧
        r = dataLyapPenalizedObj hdf α κ N φ ϑ G u b σ} ≤
      sInf {r : ℝ | ∃ u b, IsFeasibleDataLyapCNSTR d_v d_f α Λ μ φ ϑ G u b ∧ r = |b|} := by
  obtain ⟨u₀, b₀, h₀⟩ := hfeas
  refine csInf_le_csInf ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact
    dataLyapPenalizedObj_nonneg hdf hκ N φ ϑ G _ _ _⟩ ⟨|b₀|, u₀, b₀, h₀, rfl⟩ ?_
  rintro r ⟨u, b, h, rfl⟩
  obtain ⟨hpen, hobj⟩ := h.to_penalized hdf κ N
  exact ⟨u, b, dataLyapDissipElem hdf α φ ϑ G u b, hpen, hobj.symm⟩

/-- Specialization of `sInf_dataLyapPenalizedObj_le_cnstr` to the canonical `ℓ²` coefficient norm
`polyCoeffL2Norm ϑ`. -/
theorem sInf_dataLyapPenalizedObj_polyCoeffL2Norm_le_cnstr {n p q d_v d_f : ℕ} (hdf : 1 ≤ d_f)
    {α κ : ℝ} (hκ : 0 ≤ κ) {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (φ : Module.Basis (Fin p) ℝ (restrictTotalDegree (Fin n) ℝ d_v))
    (ϑ : Module.Basis (Fin q) ℝ (restrictTotalDegree (Fin n) ℝ (d_v + d_f - 1)))
    (G : Matrix (Fin p) (Fin q) ℝ)
    (hfeas : ∃ u b, IsFeasibleDataLyapCNSTR d_v d_f α Λ μ φ ϑ G u b) :
    sInf {r : ℝ | ∃ u b σ, IsFeasibleDataLyapPenalized d_v d_f Λ μ φ u σ ∧
        r = dataLyapPenalizedObj hdf α κ (polyCoeffL2Norm ϑ) φ ϑ G u b σ} ≤
      sInf {r : ℝ | ∃ u b, IsFeasibleDataLyapCNSTR d_v d_f α Λ μ φ ϑ G u b ∧ r = |b|} :=
  sInf_dataLyapPenalizedObj_le_cnstr hdf hκ (polyCoeffL2Norm ϑ) φ ϑ G hfeas

end DataDrivenLyapunov

/-! ## 4. Concrete `Fin 2` Active and Rank-Deficient Witnesses -/

section Witnesses

/-- Standard 6-point triangular lattice `{(0,0), (1,0), (0,1), (2,0), (1,1), (0,2)}` in `ℝ²`,
unisolvent for `restrictTotalDegree (Fin 2) ℝ 2`. -/
def witnessGrid2 : Fin 6 → Fin 2 → ℝ :=
  ![![0, 0], ![1, 0], ![0, 1], ![2, 0], ![1, 1], ![0, 2]]

private lemma deg_le_two_monomial_expansion (r : MvPolynomial (Fin 2) ℝ) (hr : r.totalDegree ≤ 2) :
    let e00 : Fin 2 →₀ ℕ := 0
    let e10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
    let e01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
    let e20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
    let e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let e02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
    r = monomial e00 (r.coeff e00) + monomial e10 (r.coeff e10) +
      monomial e01 (r.coeff e01) + monomial e20 (r.coeff e20) +
      monomial e11 (r.coeff e11) + monomial e02 (r.coeff e02) := by
  classical
  intro e00 e10 e01 e20 e11 e02
  let p := monomial e00 (r.coeff e00) + monomial e10 (r.coeff e10) +
    monomial e01 (r.coeff e01) + monomial e20 (r.coeff e20) +
    monomial e11 (r.coeff e11) + monomial e02 (r.coeff e02)
  change r = p
  have hp_deg : p.totalDegree ≤ 2 := by
    have he11_sum : (e11.sum fun _ ↦ id) = 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp [e11]
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_monomial_le _ _).trans
      (by simp [e02])))
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_monomial_le _ _).trans
      (by rw [he11_sum])))
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_monomial_le _ _).trans
      (by simp [e20])))
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_monomial_le _ _).trans
      (by simp [e01])))
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_monomial_le _ _).trans
      (by simp [e00])) ((totalDegree_monomial_le _ _).trans (by simp [e10])))
  ext s
  by_cases hdeg : s.degree ≤ 2
  · have hsum : s 0 + s 1 ≤ 2 := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hdeg
    have hs : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext i; fin_cases i <;> simp
    have ha2 : s 0 ≤ 2 := by omega
    have hb2 : s 1 ≤ 2 := by omega
    interval_cases s 0 <;> interval_cases s 1 <;> (try omega) <;>
      (subst hs; simp [p, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two, e00, e10, e01,
        e20, e11, e02])
  · have hlt : 2 < s.degree := Nat.lt_of_not_ge hdeg
    rw [coeff_eq_zero_of_totalDegree_lt (hr.trans_lt hlt),
      coeff_eq_zero_of_totalDegree_lt (hp_deg.trans_lt hlt)]

private lemma eq_zero_of_eval_witnessGrid2_eq_zero {r : MvPolynomial (Fin 2) ℝ}
    (hr : r.totalDegree ≤ 2) (heval : ∀ i : Fin 6, eval (witnessGrid2 i) r = 0) : r = 0 := by
  have hexp := deg_le_two_monomial_expansion r hr
  dsimp only at hexp
  set e00 : Fin 2 →₀ ℕ := 0; set e10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  set e01 : Fin 2 →₀ ℕ := Finsupp.single 1 1; set e20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  set e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  set e02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  set c00 := r.coeff e00; set c10 := r.coeff e10; set c01 := r.coeff e01
  set c20 := r.coeff e20; set c11 := r.coeff e11; set c02 := r.coeff e02
  have hev : ∀ i : Fin 6, eval (witnessGrid2 i)
      (monomial e00 c00 + monomial e10 c10 + monomial e01 c01 +
        monomial e20 c20 + monomial e11 c11 + monomial e02 c02) = 0 := fun i ↦ by
    rw [← hexp]; exact heval i
  have h0 := hev 0; have h1 := hev 1; have h2 := hev 2
  have h3 := hev 3; have h4 := hev 4; have h5 := hev 5
  simp only [map_add, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two, witnessGrid2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue] at h0 h1 h2 h3 h4 h5
  norm_num [e00, e10, e01, e20, e11, e02] at h0 h1 h2 h3 h4 h5
  have hc00 : c00 = 0 := by linarith
  have hc10 : c10 = 0 := by linarith
  have hc01 : c01 = 0 := by linarith
  have hc20 : c20 = 0 := by linarith
  have hc11 : c11 = 0 := by linarith
  have hc02 : c02 = 0 := by linarith
  rw [hexp, hc00, hc10, hc01, hc20, hc11, hc02]; simp

/-- Invertibility of `Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ witnessGrid2)` for every
basis `ϑ` of `restrictTotalDegree (Fin 2) ℝ 2` and strictly positive `w : Fin 6 → ℝ`. -/
theorem isUnit_weightedLeastSquaresGram_witnessGrid2 {w : Fin 6 → ℝ} (hw : ∀ i, 0 < w i)
    (ϑ : Module.Basis (Fin 6) ℝ (restrictTotalDegree (Fin 2) ℝ 2)) :
    IsUnit (Matrix.weightedLeastSquaresGram w (gedmdMatrixB ϑ witnessGrid2)) := by
  rw [isUnit_weightedLeastSquaresGram_gedmdMatrixB_iff hw ϑ witnessGrid2]
  intro r hr heval
  exact eq_zero_of_eval_witnessGrid2_eq_zero ((mem_restrictTotalDegree _ _ _).mp hr) heval

private lemma witnessLinearField2_totalDegree_le (l : Fin 2) :
    (witnessLinearField2 l).totalDegree ≤ 1 := by
  fin_cases l
  · change (-X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1
    rw [show (-X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) = (-1 : ℝ) • X 0 by simp]
    exact (totalDegree_smul_le (-1 : ℝ) _).trans (by simp [totalDegree_X])
  · change (-X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1
    rw [show (-X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) = (-1 : ℝ) • X 1 by simp]
    exact (totalDegree_smul_le (-1 : ℝ) _).trans (by simp [totalDegree_X])

private lemma exists_finTwo_degTwo_basis :
    Nonempty (Module.Basis (Fin 6) ℝ (restrictTotalDegree (Fin 2) ℝ 2)) := by
  have hfree : Module.Free ℝ (restrictTotalDegree (Fin 2) ℝ 2) :=
    Module.Free.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin 2) ℝ 2)
  have hfin : Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ 2) = 6 := by
    rw [finrank_restrictTotalDegree_fin]; decide
  exact ⟨Module.finBasisOfFinrankEq ℝ (restrictTotalDegree (Fin 2) ℝ 2) hfin⟩

/-- **Active `Fin 2` data-driven Lyapunov discovery witness**: instantiating the canonical
`Fin 6`-indexed basis `φ` on `restrictTotalDegree (Fin 2) ℝ 2` and the 6-point dataset
`(witnessGrid2, witnessLinearField2)` with uniform weights `1 / 6` achieves Gram invertibility,
zero least-squares error, exact generator recovery, feasibility of both data-driven Lyapunov
problems with penalized objective `0`, and compact absorbing set `{0}`. -/
theorem gedmd_finTwo_exact_witness :
    ∃ (φ : Module.Basis (Fin 6) ℝ (restrictTotalDegree (Fin 2) ℝ 2)),
      let w : Fin 6 → ℝ := fun _ ↦ (6 : ℝ)⁻¹
      let yData : Fin 6 → Fin 2 → ℝ := fun i l ↦ eval (witnessGrid2 i) (witnessLinearField2 l)
      let G := gedmdMatrixG w φ φ witnessGrid2 yData
      let u : Fin 6 → ℝ := fun j ↦
        φ.repr ⟨witnessQuadraticLyap2,
          (mem_restrictTotalDegree _ _ _).mpr isFeasibleLyapSOS_witnessLinear2.1⟩ j
      let σ : restrictTotalDegree (Fin 2) ℝ 2 :=
        dataLyapDissipElem (d_v := 2) (d_f := 1) (Nat.le_refl 1) 1 φ φ G u 0
      IsUnit (Matrix.weightedLeastSquaresGram w (gedmdMatrixB φ witnessGrid2)) ∧
        gedmdLeastSquaresObj w φ φ witnessGrid2 yData G = 0 ∧
        (∀ v : Fin 6 → ℝ,
          gedmdLieApproxPoly φ G v = lieDerivPoly witnessLinearField2 (basisPolyLin φ v)) ∧
        IsFeasibleDataLyapCNSTR 2 1 1 1 0 φ φ G u 0 ∧
        IsFeasibleDataLyapPenalized 2 1 1 0 φ u σ ∧
        dataLyapPenalizedObj (d_v := 2) (d_f := 1) (Nat.le_refl 1) 1 1 (polyCoeffL2Norm φ)
          φ φ G u 0 σ = 0 ∧
        ODE.IsAbsorbingSet (polyVectorFieldEval witnessLinearField2)
          {x : EuclideanSpace ℝ (Fin 2) | polyScalarEval (basisPolyLin φ u) x ≤ 0} ∧
        {x : EuclideanSpace ℝ (Fin 2) | polyScalarEval (basisPolyLin φ u) x ≤ 0} =
          {(0 : EuclideanSpace ℝ (Fin 2))} := by
  obtain ⟨φ⟩ := exists_finTwo_degTwo_basis
  refine ⟨φ, ?_⟩
  intro w yData G u σ
  have hw_pos : ∀ i : Fin 6, 0 < w i := fun _ ↦ by norm_num [w]
  have hw_nn : ∀ i : Fin 6, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hGram := isUnit_weightedLeastSquaresGram_witnessGrid2 hw_pos φ
  have hzero := gedmd_exact_polynomial_zero hw_nn φ φ witnessGrid2 yData
    witnessLinearField2_totalDegree_le fun _ _ ↦ rfl
  have hG_exact : G = gedmdExactLieMatrix φ φ witnessLinearField2
      witnessLinearField2_totalDegree_le := hzero.2.2 hGram
  have hlie_all : ∀ v : Fin 6 → ℝ,
      gedmdLieApproxPoly φ G v = lieDerivPoly witnessLinearField2 (basisPolyLin φ v) := fun v ↦ by
    have h := gedmdLieApproxPoly_exactLieMatrix (d_v := 2) (d_f := 1) φ φ
      witnessLinearField2_totalDegree_le v
    rw [hG_exact]; exact h
  have hu_eq : basisPolyLin φ u = witnessQuadraticLyap2 :=
    basisPolyLin_repr_eq_self φ
      ((mem_restrictTotalDegree _ _ _).mpr isFeasibleLyapSOS_witnessLinear2.1)
  have hcnstr : IsFeasibleDataLyapCNSTR 2 1 1 1 0 φ φ G u 0 := by
    refine ⟨by rw [hu_eq]; exact isFeasibleLyapSOS_witnessLinear2.2.1, ?_⟩
    have hdiss_eq : dataLyapDissipPoly (d_v := 2) (d_f := 1) 1 φ φ G u 0 =
        C 0 - witnessQuadraticLyap2 - C 1 * lieDerivPoly witnessLinearField2
          witnessQuadraticLyap2 := by
      rw [dataLyapDissipPoly_def, hlie_all u, hu_eq]; ring
    change IsBoundedDegreeSOS ((2 + 1 - 1) / 2)
      (dataLyapDissipPoly (d_v := 2) (d_f := 1) 1 φ φ G u 0)
    rw [hdiss_eq]; exact isFeasibleLyapSOS_witnessLinear2.2.2
  have hpen := (hcnstr.to_penalized (Nat.le_refl 1) 1 (polyCoeffL2Norm φ)).1
  have hobj : dataLyapPenalizedObj (d_v := 2) (d_f := 1) (Nat.le_refl 1) 1 1 (polyCoeffL2Norm φ)
      φ φ G u 0 σ = 0 := by
    rw [dataLyapPenalizedObj_def]
    have hσ_eq : dataLyapDissipElem (d_v := 2) (d_f := 1) (Nat.le_refl 1) 1 φ φ G u 0 = σ := rfl
    rw [hσ_eq, sub_self, map_zero, mul_zero, add_zero, abs_zero]
  have hAbs := IsFeasibleDataLyapCNSTR.exactODE_isAbsorbingSet_of_isUnit_gram
    (d_v := 2) (d_f := 1) hw_nn (isUnit_one : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ))
    zero_lt_one hGram witnessLinearField2_totalDegree_le (fun _ _ ↦ rfl) hcnstr
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | polyScalarEval (basisPolyLin φ u) x ≤ 0} =
      {(0 : EuclideanSpace ℝ (Fin 2))} := by
    ext x; rw [hu_eq]
    have hq : witnessQuadraticLyap2 = X 0 ^ 2 + X 1 ^ 2 := rfl
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, polyScalarEval_apply, hq,
      map_add, map_pow, eval_X]
    have hnorm : (x 0) ^ 2 + (x 1) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hnorm]
    exact ⟨fun hle ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg ‖x‖))),
      fun hx ↦ by simp [hx]⟩
  exact ⟨hGram, hzero.2.1, hlie_all, hcnstr, hpen, hobj, hAbs, hsub⟩

/-- **Rank-deficient `Fin 2` gEDMD sharpness witness**: on the 2-point collinear dataset
`![![0, 0], ![1, 0]]` with exact data from `witnessLinearField2` and uniform weights `1 / 2`,
the weighted Gram matrix is singular, multiple global minimizers achieve zero objective,
`gedmdMatrixG` strictly minimizes Frobenius norm among all minimizers, and global generator
recovery fails on `X 1`. -/
theorem gedmd_finTwo_rank_deficient_witness :
    ∃ (φ : Module.Basis (Fin 6) ℝ (restrictTotalDegree (Fin 2) ℝ 2)),
      let w : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
      let xData : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, 0]]
      let yData : Fin 2 → Fin 2 → ℝ := fun i l ↦ eval (xData i) (witnessLinearField2 l)
      let G := gedmdMatrixG w φ φ xData yData
      let u₁ : Fin 6 → ℝ := fun j ↦
        φ.repr ⟨X (1 : Fin 2), (mem_restrictTotalDegree _ _ _).mpr (by simp [totalDegree_X])⟩ j
      ∃ G₁ : Matrix (Fin 6) (Fin 6) ℝ,
        ¬ IsUnit (Matrix.weightedLeastSquaresGram w (gedmdMatrixB φ xData)) ∧
        G₁ ≠ G ∧
        gedmdLeastSquaresObj w φ φ xData yData G = 0 ∧
        gedmdLeastSquaresObj w φ φ xData yData G₁ = 0 ∧
        IsMinOn (gedmdLeastSquaresObj w φ φ xData yData) Set.univ G₁ ∧
        ‖G‖ < ‖G₁‖ ∧
        gedmdLieApproxPoly φ G u₁ = 0 ∧
        lieDerivPoly witnessLinearField2 (basisPolyLin φ u₁) = -X 1 ∧
        gedmdLieApproxPoly φ G u₁ ≠ lieDerivPoly witnessLinearField2 (basisPolyLin φ u₁) := by
  obtain ⟨φ⟩ := exists_finTwo_degTwo_basis
  refine ⟨φ, ?_⟩
  intro w xData yData G u₁
  have hw_pos : ∀ i : Fin 2, 0 < w i := fun _ ↦ by norm_num [w]
  have hw_nn : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hX1_mem : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ∈ restrictTotalDegree (Fin 2) ℝ 2 :=
    (mem_restrictTotalDegree _ _ _).mpr (by simp [totalDegree_X])
  have hu₁_eq : basisPolyLin φ u₁ = X 1 := basisPolyLin_repr_eq_self φ hX1_mem
  have hX1_eval : ∀ i : Fin 2, eval (xData i) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) = 0 :=
    fun i ↦ by fin_cases i <;> simp [xData]
  have hSing : ¬ IsUnit (Matrix.weightedLeastSquaresGram w (gedmdMatrixB φ xData)) := by
    rw [isUnit_weightedLeastSquaresGram_gedmdMatrixB_iff hw_pos φ xData]; push Not
    exact ⟨X 1, hX1_mem, hX1_eval, X_ne_zero 1⟩
  let Δ : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun j k ↦ if j = 0 then u₁ k else 0
  let G₁ : Matrix (Fin 6) (Fin 6) ℝ := G + Δ
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0; have heq := hu₁_eq; rw [h0, map_zero] at heq; exact X_ne_zero 1 heq.symm
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hu₁_ne (funext fun k ↦ by
    have h0k := congrFun (congrFun h0 0) k; simpa [Δ] using h0k)
  have hG₁_ne : G₁ ≠ G := fun h ↦ hΔ_ne (by simpa [G₁] using congrArg (· - G) h)
  have hΔB : Δ * gedmdMatrixB φ xData = 0 := by
    ext j i; rw [Matrix.mul_apply, Matrix.zero_apply]; dsimp [Δ]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      have hev := hX1_eval i; rwa [← hu₁_eq, eval_basisPolyLin, dotProduct] at hev
    · simp [hj]
  have hzero := gedmd_exact_polynomial_zero hw_nn φ φ xData yData
    witnessLinearField2_totalDegree_le fun _ _ ↦ rfl
  have hG₁_obj : gedmdLeastSquaresObj w φ φ xData yData G₁ = 0 := by
    rw [gedmdLeastSquaresObj_eq_weightedLeastSquaresObj, Matrix.weightedLeastSquaresObj_def]
    have hmul : G₁ * gedmdMatrixB φ xData = G * gedmdMatrixB φ xData := by
      dsimp [G₁]; rw [Matrix.add_mul, hΔB, add_zero]
    simp_rw [hmul]
    rw [← Matrix.weightedLeastSquaresObj_def, ← gedmdLeastSquaresObj_eq_weightedLeastSquaresObj]
    exact hzero.2.1
  have hG₁_min : IsMinOn (gedmdLeastSquaresObj w φ φ xData yData) Set.univ G₁ := by
    rw [isMinOn_univ_iff]; intro G'; rw [hG₁_obj]
    exact gedmdLeastSquaresObj_nonneg hw_nn φ φ xData yData G'
  have hnorm_lt := norm_gedmdMatrixG_lt_of_isMinOn_of_ne hw_nn φ φ xData yData hG₁_min hG₁_ne
  have hlie_true : lieDerivPoly witnessLinearField2 (basisPolyLin φ u₁) = -X 1 := by
    rw [hu₁_eq, lieDerivPoly_def, Fin.sum_univ_two]
    have hl0 : witnessLinearField2 0 = -X 0 := rfl
    have hl1 : witnessLinearField2 1 = -X 1 := rfl
    rw [hl0, hl1]; simp
  have hu₁A : ∀ i : Fin 2, ∑ j : Fin 6, u₁ j * gedmdMatrixA φ xData yData j i = 0 := fun i ↦ by
    have hsum : (∑ j : Fin 6, u₁ j * gedmdMatrixA φ xData yData j i) =
        eval (xData i) (lieDerivPoly witnessLinearField2 (basisPolyLin φ u₁)) := by
      rw [lieDerivPoly_basisPolyLin, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, eval_C, gedmdMatrixA_apply, eval_lieDerivPoly]
    rw [hsum, hlie_true, map_neg, hX1_eval i, neg_zero]
  have hu₁G : ∀ k : Fin 6, ∑ j : Fin 6, u₁ j * G j k = 0 := fun k ↦ by
    have hG_def : G = Matrix.weightedLeastSquaresCross w
          (gedmdMatrixA φ xData yData) (gedmdMatrixB φ xData) *
        (Matrix.weightedLeastSquaresGram w (gedmdMatrixB φ xData)).pinv := rfl
    rw [hG_def]
    simp_rw [Matrix.mul_apply, Matrix.weightedLeastSquaresCross_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfactor : (∑ j : Fin 6, u₁ j * (gedmdMatrixA φ xData yData j i * w i *
        gedmdMatrixB φ xData c i *
        (Matrix.weightedLeastSquaresGram w (gedmdMatrixB φ xData)).pinv c k)) =
        (∑ j : Fin 6, u₁ j * gedmdMatrixA φ xData yData j i) * (w i * gedmdMatrixB φ xData c i *
        (Matrix.weightedLeastSquaresGram w (gedmdMatrixB φ xData)).pinv c k) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor, hu₁A i, zero_mul]
  have happ_zero : gedmdLieApproxPoly φ G u₁ = 0 := by
    rw [gedmdLieApproxPoly_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hfactor : (∑ j : Fin 6, C (u₁ j) * (C (G j k) * (φ k : MvPolynomial (Fin 2) ℝ))) =
        C (∑ j : Fin 6, u₁ j * G j k) * (φ k : MvPolynomial (Fin 2) ℝ) := by
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
    rw [hfactor, hu₁G k, map_zero, zero_mul]
  have hne_lie : gedmdLieApproxPoly φ G u₁ ≠ lieDerivPoly witnessLinearField2 (basisPolyLin φ u₁) :=
    by rw [happ_zero, hlie_true, ne_eq, eq_comm, neg_eq_zero]; exact X_ne_zero 1
  exact ⟨G₁, hSing, hG₁_ne, hzero.2.1, hG₁_obj, hG₁_min, hnorm_lt, happ_zero, hlie_true, hne_lie⟩

end Witnesses

end Papers.arxiv_2604_26933
