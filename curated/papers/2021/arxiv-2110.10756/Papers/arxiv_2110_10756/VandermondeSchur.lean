module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic Matter, Tobias Fischer, Marius
   Pesavento, Marc E. Pfetsch, "Ambiguities in Direction-of-Arrival Estimation with Linear
   Arrays", arXiv:2110.10756 (v1), https://arxiv.org/abs/2110.10756, DOI:
   https://doi.org/10.1109/TSP.2022.3200548. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.SchurQuotient
public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2110_10756.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Interlacing
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Generalized Vandermonde Determinants, Schur Polynomials, and Young's Rule

Formalization of Sections 3.1–3.2 (`sec:vandermonde`, `sec:youngtableaux`) of
`TSP_identifiability.tex` (`arXiv:2110.10756v1`) under standard Lean axioms:

1. Generalized/classical Vandermonde determinants (`eq:GVD`) and ULA unambiguity (`0 < d ≤ 1`).
2. Schur quotient identity (`eq:SchurPoly`) and ambiguity equivalence via `diagramSchurPoly`.
3. Young's Rule (`Lem_YoungRule`), degree `(arrayShape r).card = ∑ i, (r i - i)`, homogeneity,
   and scaling / electrical-angle phase rotation.
4. All 26 entries of Table 1 (`tab:SSYTs`) and Example 3.2 (`Ex_young`, `fig_young`).

## Source correspondence

* `sec:vandermonde`: `genVandermondeDet`, `classicalVandermondeDet`, `not_isAmbiguousElec_ula`,
  `not_isAmbiguousDoA_ula`, `genVandermondeDet_eq_eval_diagramSchurPoly_mul`,
  `eval_diagramSchurPoly_eq_genVandermondeDet_div`,
  `isAmbiguousElec_iff_eval_diagramSchurPoly_eq_zero`,
  `isAmbiguousDoA_iff_eval_diagramSchurPoly_eq_zero`.
* `sec:youngtableaux`: `lem_youngRule`, `lem_youngRule_weightMatrix`, `arrayShape_card_eq_sum`,
  `isHomogeneous_diagramSchurPoly_arrayShape`, `totalDegree_diagramSchurPoly_arrayShape`,
  `eval_smul_diagramSchurPoly_arrayShape`, `eval_diagramSchurPoly_shift_elec`, `ssytCard_02` ..
  `ssytCard_02345`, `table1_fin2` .. `table1_fin5`, `arrayShape_125`, `ssytCard_125`,
  `diagramSchurPoly_125`, `eval_diagramSchurPoly_125`, `eval_diagramSchurPoly_125_eq_zero_iff`,
  `eval_diagramSchurPoly_125_eq_zero_iff_sqrt`, `ex_young_ambiguousElec_witness`,
  `ex_young_ambiguousDoA_witness`.
-/

public section

namespace Papers.arxiv_2110_10756

/-! ### 1. Generalized Vandermonde determinants and ULA unambiguity (`eq:GVD`) -/

/-- The generalized Vandermonde determinant $V_{\mathbf{r}}(\mathbf{z}) =
\det(\mathbf{B}_{\mathbf{r}}(\mathbf{z}))$ for `r : Fin M → ℕ` and `z : Fin M → ℂ`
(`eq:GVD`). -/
noncomputable def genVandermondeDet {M : ℕ} (r : Fin M → ℕ) (z : Fin M → ℂ) : ℂ :=
  (Matrix.genVandermonde z r).det

/-- Definitional unfolding of `genVandermondeDet`. -/
theorem genVandermondeDet_def {M : ℕ} (r : Fin M → ℕ) :
    genVandermondeDet r = fun z : Fin M → ℂ ↦ (Matrix.genVandermonde z r).det := by rfl

/-- Evaluation of `genVandermondeDet`. -/
@[simp]
theorem genVandermondeDet_apply {M : ℕ} (r : Fin M → ℕ) (z : Fin M → ℂ) :
    genVandermondeDet r z = (Matrix.genVandermonde z r).det := by rfl

/-- The classical Vandermonde determinant
$V(\mathbf{z}) = \det(\mathbf{B}_{(0,\dots,M-1)}(\mathbf{z}))$ over $\mathbb{C}^M$. -/
noncomputable def classicalVandermondeDet {M : ℕ} (z : Fin M → ℂ) : ℂ :=
  (Matrix.vandermonde z).det

/-- Definitional unfolding of `classicalVandermondeDet`. -/
theorem classicalVandermondeDet_def {M : ℕ} :
    (classicalVandermondeDet (M := M)) = fun z : Fin M → ℂ ↦ (Matrix.vandermonde z).det := by rfl

/-- Evaluation of `classicalVandermondeDet`. -/
@[simp]
theorem classicalVandermondeDet_apply {M : ℕ} (z : Fin M → ℂ) :
    classicalVandermondeDet z = (Matrix.vandermonde z).det := by rfl

/-- Product formula $V(\mathbf{z}) = \prod_{i < k} (z_k - z_i)$ for `classicalVandermondeDet`. -/
theorem classicalVandermondeDet_eq_prod {M : ℕ} (z : Fin M → ℂ) :
    classicalVandermondeDet z = ∏ i : Fin M, ∏ k ∈ Finset.Ioi i, (z k - z i) := by
  rw [classicalVandermondeDet_apply, Matrix.det_vandermonde]

/-- For the ULA `r m = m`, `genVandermondeDet` equals `classicalVandermondeDet`. -/
theorem genVandermondeDet_ula {M : ℕ} (z : Fin M → ℂ) :
    genVandermondeDet (fun m : Fin M ↦ m.1) z = classicalVandermondeDet z := by
  rw [genVandermondeDet_apply, classicalVandermondeDet_apply,
    Matrix.genVandermonde_eq_vandermonde]

/-- Determinant of a square natural-exponent steering matrix via `genVandermondeDet`. -/
theorem det_steeringMatrix_nat_eq_genVandermondeDet {M : ℕ} (r : Fin M → ℕ) (Φ : Fin M → ℝ) :
    (steeringMatrix (fun m ↦ (r m : ℝ)) Φ).det =
      genVandermondeDet r (fun l ↦ Complex.exp (Complex.I * ↑(Φ l))) := by
  rw [det_steeringMatrix_nat_eq, genVandermondeDet_apply]

/-- Classical Vandermonde determinant vanishes if and only if two nodes coincide. -/
theorem classicalVandermondeDet_eq_zero_iff {M : ℕ} (z : Fin M → ℂ) :
    classicalVandermondeDet z = 0 ↔ ∃ i j : Fin M, i ≠ j ∧ z i = z j := by
  rw [classicalVandermondeDet_apply, Matrix.det_vandermonde_eq_zero_iff]
  exact ⟨fun ⟨i, j, hij, hne⟩ ↦ ⟨i, j, hne, hij⟩, fun ⟨i, j, hne, hij⟩ ↦ ⟨i, j, hij, hne⟩⟩

/-- Classical Vandermonde determinant is nonzero if and only if `z` is injective. -/
theorem classicalVandermondeDet_ne_zero_iff {M : ℕ} (z : Fin M → ℂ) :
    classicalVandermondeDet z ≠ 0 ↔ Function.Injective z := by
  rw [classicalVandermondeDet_apply, Matrix.det_vandermonde_ne_zero_iff]

/-- Square ULA ambiguity equivalence on unit-circle nodes `exp (I * Φ i)`. -/
theorem isAmbiguousElec_ula_iff {M : ℕ} (Φ : Fin M → ℝ) :
    IsAmbiguousElec (fun m : Fin M ↦ (m.1 : ℝ)) Φ ↔
      ∃ i j : Fin M, i ≠ j ∧
        Complex.exp (Complex.I * ↑(Φ i)) = Complex.exp (Complex.I * ↑(Φ j)) := by
  rw [isAmbiguousElec_square_iff_det_eq_zero, det_steeringMatrix_nat_eq_genVandermondeDet,
    genVandermondeDet_ula, classicalVandermondeDet_eq_zero_iff]

/-- In `elecAngleDomain d` (`0 < d ≤ 1`), a square ULA is ambiguous iff two angles coincide. -/
theorem isAmbiguousElec_ula_iff_exists_eq {M : ℕ} {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1)
    {Φ : Fin M → ℝ} (hΦ : ∀ l, Φ l ∈ elecAngleDomain d) :
    IsAmbiguousElec (fun m : Fin M ↦ (m.1 : ℝ)) Φ ↔ ∃ i j : Fin M, i ≠ j ∧ Φ i = Φ j := by
  rw [isAmbiguousElec_ula_iff]
  have hinj := injOn_cexp_I_mul_elecAngleDomain hd_pos hd_le
  exact ⟨fun ⟨i, j, hne, heq⟩ ↦ ⟨i, j, hne, hinj (hΦ i) (hΦ j) heq⟩,
    fun ⟨i, j, hne, heq⟩ ↦ ⟨i, j, hne, by rw [heq]⟩⟩

/-- For `L ≤ M` and distinct angles in `elecAngleDomain d` (`0 < d ≤ 1`), the ULA
`(0, 1, …, M - 1)` has no electrical-angle ambiguity. -/
theorem not_isAmbiguousElec_ula_of_le {M L : ℕ} (hLM : L ≤ M) {d : ℝ} (hd_pos : 0 < d)
    (hd_le : d ≤ 1) {Φ : Fin L → ℝ} (hΦ_mem : ∀ l, Φ l ∈ elecAngleDomain d)
    (hΦ_inj : Function.Injective Φ) :
    ¬ IsAmbiguousElec (fun m : Fin M ↦ (m.1 : ℝ)) Φ := by
  intro hamb; rw [isAmbiguousElec_iff] at hamb; rcases hamb with ⟨_, hrank⟩
  let A := steeringMatrix (fun m : Fin M ↦ (m.1 : ℝ)) Φ
  let B := steeringMatrix (fun m : Fin L ↦ (m.1 : ℝ)) Φ
  have hB_det : B.det ≠ 0 := by
    rw [det_steeringMatrix_nat_eq_genVandermondeDet, genVandermondeDet_ula,
      classicalVandermondeDet_ne_zero_iff]
    exact fun i j heq ↦
      hΦ_inj (injOn_cexp_I_mul_elecAngleDomain hd_pos hd_le (hΦ_mem i) (hΦ_mem j) heq)
  have hB_eq : B = A.submatrix (Fin.castLE hLM) id := by
    ext i j; simp [A, B, steeringMatrix_apply]
  have hli : LinearIndependent ℂ A.col := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hBc : B.mulVec c = 0 := by
      ext i; have hi := congrFun hc (Fin.castLE hLM i)
      simpa [hB_eq, Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using hi
    have hc0 : c = 0 := by
      calc c = (1 : Matrix (Fin L) (Fin L) ℂ).mulVec c := (Matrix.one_mulVec c).symm
        _ = (B⁻¹ * B).mulVec c := by rw [Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB_det)]
        _ = B⁻¹.mulVec (B.mulVec c) := (Matrix.mulVec_mulVec c B⁻¹ B).symm
        _ = 0 := by rw [hBc, Matrix.mulVec_zero]
    exact fun l ↦ congrFun hc0 l
  have hrank_eq : A.rank = L := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
  change A.rank < L at hrank; omega

/-- Square ULA specialization (`L = M`): distinct electrical angles in `elecAngleDomain d`
(`0 < d ≤ 1`) are unambiguous. -/
theorem not_isAmbiguousElec_ula {M : ℕ} {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1)
    {Φ : Fin M → ℝ} (hΦ_mem : ∀ l, Φ l ∈ elecAngleDomain d)
    (hΦ_inj : Function.Injective Φ) :
    ¬ IsAmbiguousElec (fun m : Fin M ↦ (m.1 : ℝ)) Φ :=
  not_isAmbiguousElec_ula_of_le le_rfl hd_pos hd_le hΦ_mem hΦ_inj

/-- Any `L ≤ M` distinct DoAs in `doaAngleDomain d` (`0 < d ≤ 1`) are unambiguous for the ULA
`(0, 1, …, M - 1)`. -/
theorem not_isAmbiguousDoA_ula {M L : ℕ} (hLM : L ≤ M) {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1)
    {Θ : Fin L → ℝ} (hΘ_mem : ∀ l, Θ l ∈ doaAngleDomain d) (hΘ_inj : Function.Injective Θ) :
    ¬ IsAmbiguousDoA d (fun m : Fin M ↦ (m.1 : ℝ)) Θ := by
  have hbij := electricalAngle_bijOn hd_pos hd_le
  have hno := not_isAmbiguousElec_ula_of_le hLM hd_pos hd_le (fun l ↦ hbij.mapsTo (hΘ_mem l))
    (fun i j heq ↦ hΘ_inj (hbij.injOn (hΘ_mem i) (hΘ_mem j) heq))
  simpa only [isAmbiguousDoA_iff, isAmbiguousElec_iff, doaSteeringMatrix_def] using hno

/-! ### 2. Schur quotient identity and ambiguity equivalence (`eq:SchurPoly`) -/

private lemma strictMono_bounds {M : ℕ} {r : Fin M → ℕ} (hr : StrictMono r) :
    (∀ i : Fin M, i.1 ≤ r i) ∧ Monotone (fun i : Fin M ↦ r i - i.1) := by
  have hge : ∀ i : Fin M, i.1 ≤ r i := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < M := Nat.lt_of_succ_lt hk
      have hlt : r ⟨k, hk'⟩ < r ⟨k + 1, hk⟩ := hr (Fin.lt_def.mpr (Nat.lt_succ_self k))
      have hih : (⟨k, hk'⟩ : Fin M).1 ≤ r ⟨k, hk'⟩ := ih hk'
      change k ≤ r ⟨k, hk'⟩ at hih
      change k + 1 ≤ r ⟨k + 1, hk⟩
      omega
  refine ⟨hge, ?_⟩
  cases M with
  | zero => exact fun i ↦ i.elim0
  | succ n =>
    refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
    have hlt : r i.castSucc < r i.succ := hr (Fin.castSucc_lt_succ (i := i))
    have h1 := hge i.castSucc
    have h2 : i.succ.1 = i.castSucc.1 + 1 := Fin.val_succ i
    omega

/-- **Generalized Vandermonde factorization**: for `r : Fin M → ℕ` with `∀ i, i ≤ r i` and
`Monotone (fun i ↦ r i - i)`, `genVandermondeDet r z` factors as
`eval z (diagramSchurPoly M ℂ (arrayShape r)) * classicalVandermondeDet z`. -/
theorem genVandermondeDet_eq_eval_diagramSchurPoly_mul {M : ℕ} {r : Fin M → ℕ}
    (hr_ge : ∀ i : Fin M, i.1 ≤ r i) (hr : Monotone (fun i : Fin M ↦ r i - i.1))
    (z : Fin M → ℂ) :
    genVandermondeDet r z =
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) *
        classicalVandermondeDet z := by
  rw [genVandermondeDet_apply, classicalVandermondeDet_apply, arrayShape_def]
  exact Matrix.det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde hr_ge hr z

/-- Strictly monotone specialization of `genVandermondeDet_eq_eval_diagramSchurPoly_mul`. -/
theorem genVandermondeDet_eq_eval_diagramSchurPoly_mul_of_strictMono {M : ℕ} {r : Fin M → ℕ}
    (hr : StrictMono r) (z : Fin M → ℂ) :
    genVandermondeDet r z =
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) *
        classicalVandermondeDet z :=
  genVandermondeDet_eq_eval_diagramSchurPoly_mul
    (strictMono_bounds hr).1 (strictMono_bounds hr).2 z

/-- Determinant of a square natural-exponent steering matrix as Schur evaluation times
`classicalVandermondeDet`. -/
theorem det_steeringMatrix_nat_eq_eval_diagramSchurPoly_mul {M : ℕ} {r : Fin M → ℕ}
    (hr_ge : ∀ i : Fin M, i.1 ≤ r i) (hr : Monotone (fun i : Fin M ↦ r i - i.1))
    (Φ : Fin M → ℝ) :
    (steeringMatrix (fun m ↦ (r m : ℝ)) Φ).det =
      MvPolynomial.eval (fun l ↦ Complex.exp (Complex.I * ↑(Φ l)))
          (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) *
        classicalVandermondeDet (fun l ↦ Complex.exp (Complex.I * ↑(Φ l))) := by
  rw [det_steeringMatrix_nat_eq_genVandermondeDet,
    genVandermondeDet_eq_eval_diagramSchurPoly_mul hr_ge hr]

/-- Strictly monotone specialization of `det_steeringMatrix_nat_eq_eval_diagramSchurPoly_mul`. -/
theorem det_steeringMatrix_nat_eq_eval_diagramSchurPoly_mul_of_strictMono {M : ℕ} {r : Fin M → ℕ}
    (hr : StrictMono r) (Φ : Fin M → ℝ) :
    (steeringMatrix (fun m ↦ (r m : ℝ)) Φ).det =
      MvPolynomial.eval (fun l ↦ Complex.exp (Complex.I * ↑(Φ l)))
          (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) *
        classicalVandermondeDet (fun l ↦ Complex.exp (Complex.I * ↑(Φ l))) :=
  det_steeringMatrix_nat_eq_eval_diagramSchurPoly_mul
    (strictMono_bounds hr).1 (strictMono_bounds hr).2 Φ

/-- **Jacobi's Schur quotient identity (`eq:SchurPoly`)**: over `ℂ`, when `z : Fin M → ℂ` is
injective, `eval z (diagramSchurPoly M ℂ (arrayShape r))` equals
`genVandermondeDet r z / classicalVandermondeDet z`. -/
theorem eval_diagramSchurPoly_eq_genVandermondeDet_div {M : ℕ} {r : Fin M → ℕ}
    (hr_ge : ∀ i : Fin M, i.1 ≤ r i) (hr : Monotone (fun i : Fin M ↦ r i - i.1))
    {z : Fin M → ℂ} (hz : Function.Injective z) :
    MvPolynomial.eval z (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) =
      genVandermondeDet r z / classicalVandermondeDet z := by
  rw [genVandermondeDet_apply, classicalVandermondeDet_apply, arrayShape_def]
  exact (Matrix.det_genVandermonde_div_det_vandermonde hr_ge hr hz).symm

/-- Strictly monotone specialization of `eval_diagramSchurPoly_eq_genVandermondeDet_div`. -/
theorem eval_diagramSchurPoly_eq_genVandermondeDet_div_of_strictMono {M : ℕ} {r : Fin M → ℕ}
    (hr : StrictMono r) {z : Fin M → ℂ} (hz : Function.Injective z) :
    MvPolynomial.eval z (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) =
      genVandermondeDet r z / classicalVandermondeDet z :=
  eval_diagramSchurPoly_eq_genVandermondeDet_div
    (strictMono_bounds hr).1 (strictMono_bounds hr).2 hz

/-- Translation between `IsAmbiguousDoA` and `IsAmbiguousElec` via `electricalAngle`. -/
theorem isAmbiguousDoA_iff_isAmbiguousElec {M L : ℕ} (d : ℝ) (r : Fin M → ℝ) (Θ : Fin L → ℝ) :
    IsAmbiguousDoA d r Θ ↔ IsAmbiguousElec r (fun l ↦ electricalAngle d (Θ l)) := by
  simp only [isAmbiguousDoA_iff, isAmbiguousElec_iff, doaSteeringMatrix_def]

/-- For distinct angles in `elecAngleDomain d` (`0 < d ≤ 1`), `r` is ambiguous iff
`diagramSchurPoly M ℂ (arrayShape r)` vanishes at `z l = exp (I * Φ l)`. -/
theorem isAmbiguousElec_iff_eval_diagramSchurPoly_eq_zero {M : ℕ} {r : Fin M → ℕ}
    (hr_ge : ∀ i : Fin M, i.1 ≤ r i) (hr : Monotone (fun i : Fin M ↦ r i - i.1))
    {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1) {Φ : Fin M → ℝ}
    (hΦ_mem : ∀ l, Φ l ∈ elecAngleDomain d) (hΦ_inj : Function.Injective Φ) :
    IsAmbiguousElec (fun m ↦ (r m : ℝ)) Φ ↔
      MvPolynomial.eval (fun l ↦ Complex.exp (Complex.I * ↑(Φ l)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 := by
  have hz_inj : Function.Injective (fun l ↦ Complex.exp (Complex.I * ↑(Φ l))) := fun i j heq ↦
    hΦ_inj (injOn_cexp_I_mul_elecAngleDomain hd_pos hd_le (hΦ_mem i) (hΦ_mem j) heq)
  rw [isAmbiguousElec_square_iff_det_eq_zero, det_steeringMatrix_nat_eq, arrayShape_def]
  exact Matrix.det_genVandermonde_eq_zero_iff_eval_diagramSchurPoly_eq_zero hr_ge hr hz_inj

/-- Strictly monotone specialization of `isAmbiguousElec_iff_eval_diagramSchurPoly_eq_zero`. -/
theorem isAmbiguousElec_iff_eval_diagramSchurPoly_eq_zero_of_strictMono {M : ℕ} {r : Fin M → ℕ}
    (hr : StrictMono r) {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1) {Φ : Fin M → ℝ}
    (hΦ_mem : ∀ l, Φ l ∈ elecAngleDomain d) (hΦ_inj : Function.Injective Φ) :
    IsAmbiguousElec (fun m ↦ (r m : ℝ)) Φ ↔
      MvPolynomial.eval (fun l ↦ Complex.exp (Complex.I * ↑(Φ l)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 :=
  isAmbiguousElec_iff_eval_diagramSchurPoly_eq_zero
    (strictMono_bounds hr).1 (strictMono_bounds hr).2 hd_pos hd_le hΦ_mem hΦ_inj

/-- DoA corollary: for distinct DoAs in `doaAngleDomain d` (`0 < d ≤ 1`), `r` is ambiguous iff
`diagramSchurPoly M ℂ (arrayShape r)` vanishes at
`z l = exp (I * electricalAngle d (Θ l))`. -/
theorem isAmbiguousDoA_iff_eval_diagramSchurPoly_eq_zero {M : ℕ} {r : Fin M → ℕ}
    (hr_ge : ∀ i : Fin M, i.1 ≤ r i) (hr : Monotone (fun i : Fin M ↦ r i - i.1))
    {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1) {Θ : Fin M → ℝ}
    (hΘ_mem : ∀ l, Θ l ∈ doaAngleDomain d) (hΘ_inj : Function.Injective Θ) :
    IsAmbiguousDoA d (fun m ↦ (r m : ℝ)) Θ ↔
      MvPolynomial.eval (fun l ↦ Complex.exp (Complex.I * ↑(electricalAngle d (Θ l))))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 := by
  have hbij := electricalAngle_bijOn hd_pos hd_le
  have hΦ_mem : ∀ l, electricalAngle d (Θ l) ∈ elecAngleDomain d := fun l ↦ hbij.mapsTo (hΘ_mem l)
  have hΦ_inj : Function.Injective (fun l ↦ electricalAngle d (Θ l)) := fun i j heq ↦
    hΘ_inj (hbij.injOn (hΘ_mem i) (hΘ_mem j) heq)
  rw [isAmbiguousDoA_iff_isAmbiguousElec]
  exact isAmbiguousElec_iff_eval_diagramSchurPoly_eq_zero hr_ge hr hd_pos hd_le hΦ_mem hΦ_inj

/-- Strictly monotone specialization of `isAmbiguousDoA_iff_eval_diagramSchurPoly_eq_zero`. -/
theorem isAmbiguousDoA_iff_eval_diagramSchurPoly_eq_zero_of_strictMono {M : ℕ} {r : Fin M → ℕ}
    (hr : StrictMono r) {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1) {Θ : Fin M → ℝ}
    (hΘ_mem : ∀ l, Θ l ∈ doaAngleDomain d) (hΘ_inj : Function.Injective Θ) :
    IsAmbiguousDoA d (fun m ↦ (r m : ℝ)) Θ ↔
      MvPolynomial.eval (fun l ↦ Complex.exp (Complex.I * ↑(electricalAngle d (Θ l))))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) = 0 :=
  isAmbiguousDoA_iff_eval_diagramSchurPoly_eq_zero
    (strictMono_bounds hr).1 (strictMono_bounds hr).2 hd_pos hd_le hΘ_mem hΘ_inj

/-! ### 3. Young's Rule, degree, homogeneity, and phase rotation (`Lem_YoungRule`) -/

/-- **Young's Rule (`Lem_YoungRule`)**: over any commutative semiring `R`, evaluating
`diagramSchurPoly M R (arrayShape r)` at `z` equals the sum over all bounded SSYTs of shape
`arrayShape r` of the monomial weights `∏ i, z i ^ T.weight i`. -/
theorem lem_youngRule {M : ℕ} {R : Type*} [CommSemiring R] (r : Fin M → ℕ) (z : Fin M → R) :
    MvPolynomial.eval z (TauCeti.diagramSchurPoly M R (arrayShape r)) =
      ∑ T : TauCeti.BoundedSSYT M (arrayShape r), ∏ i : Fin M, z i ^ T.weight i :=
  TauCeti.eval_diagramSchurPoly z

/-- Weight-matrix form of Young's Rule (`Lem_YoungRule`) in terms of `ssytCard r` and
`ssytWeightMatrix r`. -/
theorem lem_youngRule_weightMatrix {M : ℕ} {R : Type*} [CommRing R] (r : Fin M → ℕ)
    (z : Fin M → R) :
    MvPolynomial.eval z (TauCeti.diagramSchurPoly M R (arrayShape r)) =
      ∑ l : Fin (ssytCard r), ∏ m : Fin M, z m ^ ssytWeightMatrix r l m :=
  eval_diagramSchurPoly_eq_sum_ssytWeightMatrix r z

private def revFinEquiv (M : ℕ) : Fin M ≃ Fin M :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

/-- Under `Monotone (fun i ↦ r i - i)`, the number of boxes in `arrayShape r` equals
`∑ i : Fin M, (r i - i)`. -/
theorem arrayShape_card_eq_sum {M : ℕ} {r : Fin M → ℕ}
    (hr : Monotone (fun i : Fin M ↦ r i - i.1)) :
    (arrayShape r).card = ∑ i : Fin M, (r i - i.1) := by
  rw [arrayShape_def,
    YoungDiagram.card_eq_sum_range_rowLen _ (YoungDiagram.colLen_zero_diagramOfArray_le r),
    ← Fin.sum_univ_eq_sum_range]
  have hrow :
      ∑ i : Fin M, (YoungDiagram.diagramOfArray r).rowLen i.1 =
        ∑ i : Fin M, (r (Fin.rev i) - (Fin.rev i).1) :=
    Finset.sum_congr rfl fun i _ ↦ YoungDiagram.rowLen_diagramOfArray_of_monotone hr i
  rw [hrow]
  exact Equiv.sum_comp (revFinEquiv M) (fun i : Fin M ↦ r i - i.1)

/-- Every bounded SSYT of shape `arrayShape r` has total weight `∑ i, (r i - i)`. -/
theorem sum_weight_arrayShape {M : ℕ} {r : Fin M → ℕ}
    (hr : Monotone (fun i : Fin M ↦ r i - i.1))
    (T : TauCeti.BoundedSSYT M (arrayShape r)) :
    ∑ i : Fin M, T.weight i = ∑ i : Fin M, (r i - i.1) :=
  (TauCeti.BoundedSSYT.sum_weight T).trans (arrayShape_card_eq_sum hr)

/-- Every row of `ssytWeightMatrix r` sums to `∑ i, (r i - i)`. -/
theorem sum_ssytWeightMatrix {M : ℕ} {r : Fin M → ℕ}
    (hr : Monotone (fun i : Fin M ↦ r i - i.1)) (l : Fin (ssytCard r)) :
    ∑ m : Fin M, ssytWeightMatrix r l m = ∑ i : Fin M, (r i - i.1) := by
  simpa only [ssytWeightMatrix_apply] using sum_weight_arrayShape hr (ssytEnum r l)

/-- `diagramSchurPoly M R (arrayShape r)` is homogeneous of degree `∑ i : Fin M, (r i - i)`. -/
theorem isHomogeneous_diagramSchurPoly_arrayShape {M : ℕ} {R : Type*} [CommSemiring R]
    {r : Fin M → ℕ} (hr : Monotone (fun i : Fin M ↦ r i - i.1)) :
    (TauCeti.diagramSchurPoly M R (arrayShape r)).IsHomogeneous (∑ i : Fin M, (r i - i.1)) := by
  rw [← arrayShape_card_eq_sum hr]
  exact TauCeti.isHomogeneous_diagramSchurPoly

/-- Over any nontrivial commutative semiring `R`, the total degree of
`diagramSchurPoly M R (arrayShape r)` is `∑ i : Fin M, (r i - i)`. -/
theorem totalDegree_diagramSchurPoly_arrayShape {M : ℕ} {R : Type*} [CommSemiring R]
    [Nontrivial R] {r : Fin M → ℕ} (hr : Monotone (fun i : Fin M ↦ r i - i.1)) :
    (TauCeti.diagramSchurPoly M R (arrayShape r)).totalDegree = ∑ i : Fin M, (r i - i.1) := by
  rw [TauCeti.totalDegree_diagramSchurPoly
      (by rw [arrayShape_def]; exact YoungDiagram.colLen_zero_diagramOfArray_le r),
    arrayShape_card_eq_sum hr]

/-- Global scaling homogeneity of `diagramSchurPoly M R (arrayShape r)`. -/
theorem eval_smul_diagramSchurPoly_arrayShape {M : ℕ} {R : Type*} [CommSemiring R]
    {r : Fin M → ℕ} (hr : Monotone (fun i : Fin M ↦ r i - i.1)) (c : R) (z : Fin M → R) :
    MvPolynomial.eval (c • z) (TauCeti.diagramSchurPoly M R (arrayShape r)) =
      c ^ (∑ i : Fin M, (r i - i.1)) *
        MvPolynomial.eval z (TauCeti.diagramSchurPoly M R (arrayShape r)) := by
  have h := (isHomogeneous_diagramSchurPoly_arrayShape (R := R) hr).eval_smul c z
  simpa only [smul_eq_mul] using h

/-- Global electrical-angle shift factors out a unit-modulus phase power from
`diagramSchurPoly M ℂ (arrayShape r)` (justifying Assumption (A3)). -/
theorem eval_diagramSchurPoly_shift_elec {M : ℕ} {r : Fin M → ℕ}
    (hr : Monotone (fun i : Fin M ↦ r i - i.1)) (Φ : Fin M → ℝ) (δ : ℝ) :
    MvPolynomial.eval (fun l ↦ Complex.exp (Complex.I * ↑(Φ l + δ)))
        (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) =
      Complex.exp (Complex.I * ↑δ) ^ (∑ i : Fin M, (r i - i.1)) *
        MvPolynomial.eval (fun l ↦ Complex.exp (Complex.I * ↑(Φ l)))
          (TauCeti.diagramSchurPoly M ℂ (arrayShape r)) := by
  rw [lem_youngRule, lem_youngRule, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hterm :
      (fun l : Fin M ↦ Complex.exp (Complex.I * ↑(Φ l + δ)) ^ T.weight l) =
        fun l : Fin M ↦
          Complex.exp (Complex.I * ↑δ) ^ T.weight l *
            Complex.exp (Complex.I * ↑(Φ l)) ^ T.weight l := by
    funext l
    rw [← mul_pow]
    congr 1
    simp only [Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  rw [Finset.prod_congr rfl (fun l _ ↦ congrFun hterm l), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, sum_weight_arrayShape hr T]

/-! ### 4. Branching evaluator and all 26 entries of Table 1 (`tab:SSYTs`) -/

private def gtCard : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | n + 1, f =>
    ∑ s ∈ Fintype.piFinset (fun j : Fin n ↦ Finset.Icc (f j.succ) (f j.castSucc)), gtCard n s

private lemma card_ofRowLensFin_eq_gtCard :
    ∀ (n : ℕ) (f : Fin n → ℕ) (hf : Antitone f),
      Fintype.card (TauCeti.BoundedSSYT n (YoungDiagram.ofRowLensFin f hf)) = gtCard n f
  | 0, f, hf => by
    have hbot : YoungDiagram.ofRowLensFin f hf = ⊥ := by
      have h0 : (YoungDiagram.ofRowLensFin f hf).colLen 0 = 0 :=
        Nat.le_zero.mp (YoungDiagram.colLen_zero_ofRowLensFin_le f hf)
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hc
      have hi : i < (YoungDiagram.ofRowLensFin f hf).colLen 0 :=
        YoungDiagram.lt_colLen_zero_of_mem hc
      omega
    rw [hbot, gtCard]
    exact Fintype.card_unique
  | n + 1, f, hf => by
    let μ := YoungDiagram.ofRowLensFin f hf
    have hμ : μ.colLen 0 ≤ n + 1 := YoungDiagram.colLen_zero_ofRowLensFin_le f hf
    rw [TauCeti.BoundedSSYT.card_eq_sum_interlacingShapes]
    have hpi := YoungDiagram.sum_interlacingShapes_eq_sum_piFinset hμ (fun r : Fin n → ℕ ↦
      if hr : Antitone r then
        Fintype.card (TauCeti.BoundedSSYT n (YoungDiagram.ofRowLensFin r hr))
      else 0)
    have hL :
        ∑ ν ∈ YoungDiagram.interlacingShapes n μ, Fintype.card (TauCeti.BoundedSSYT n ν) =
          ∑ ν ∈ YoungDiagram.interlacingShapes n μ,
            if hr : Antitone (fun j : Fin n ↦ ν.rowLen j.1) then
              Fintype.card (TauCeti.BoundedSSYT n
                (YoungDiagram.ofRowLensFin (fun j : Fin n ↦ ν.rowLen j.1) hr)) else 0 := by
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      have hanti : Antitone (fun j : Fin n ↦ ν.rowLen j.1) := fun _ _ h ↦ ν.rowLen_anti _ _ h
      split_ifs
      rw [YoungDiagram.ofRowLensFin_rowLen ν (YoungDiagram.mem_interlacingShapes.mp hν).2]
    have hIcc :
        (fun j : Fin n ↦ Finset.Icc (μ.rowLen (j.1 + 1)) (μ.rowLen j.1)) =
          (fun j : Fin n ↦ Finset.Icc (f j.succ) (f j.castSucc)) := by
      funext j
      change Finset.Icc ((YoungDiagram.ofRowLensFin f hf).rowLen j.succ.1)
          ((YoungDiagram.ofRowLensFin f hf).rowLen j.castSucc.1) =
        Finset.Icc (f j.succ) (f j.castSucc)
      rw [YoungDiagram.rowLen_ofRowLensFin f hf j.castSucc,
        YoungDiagram.rowLen_ofRowLensFin f hf j.succ]
    rw [hL, hpi, hIcc, gtCard]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' : ∀ j : Fin n, f j.succ ≤ s j ∧ s j ≤ f j.castSucc := fun j ↦
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hs j)
    have hs_anti : Antitone s := fun j k hjk ↦ by
      rcases hjk.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact ((hs' k).2.trans
          (hf (Fin.le_def.mpr (by rw [Fin.val_succ, Fin.val_castSucc]; exact hlt)))).trans
            (hs' j).1
    split_ifs
    exact card_ofRowLensFin_eq_gtCard n s hs_anti

private lemma ssytCard_row {n : ℕ} {r : Fin (n + 2) → ℕ}
    (hr : ∀ i : Fin (n + 1), r i.castSucc - i.castSucc.1 ≤ r i.succ - i.succ.1) (m ans : ℕ)
    (h0 : r ⟨n + 1, by omega⟩ - (n + 1) = m) (h1 : r ⟨n, by omega⟩ - n = 0)
    (hans : (n + 2 + m - 1).choose m = ans) :
    ssytCard r = ans := by
  have hmono : Monotone (fun i : Fin (n + 2) ↦ r i - i.1) := Fin.monotone_iff_le_succ.mpr hr
  have hrow0 : (arrayShape r).rowLen 0 = m := by
    have heq := YoungDiagram.rowLen_diagramOfArray_of_monotone hmono ⟨0, by omega⟩
    have hrev : Fin.rev (⟨0, by omega⟩ : Fin (n + 2)) = ⟨n + 1, by omega⟩ :=
      Fin.ext (by dsimp only [Fin.rev]; omega)
    rw [arrayShape_def]; rwa [hrev, h0] at heq
  have hrow1 : (arrayShape r).rowLen 1 = 0 := by
    have heq := YoungDiagram.rowLen_diagramOfArray_of_monotone hmono ⟨1, by omega⟩
    have hrev : Fin.rev (⟨1, by omega⟩ : Fin (n + 2)) = ⟨n, by omega⟩ :=
      Fin.ext (by dsimp only [Fin.rev]; omega)
    rw [arrayShape_def]; rwa [hrev, h1] at heq
  have hcol : (arrayShape r).colLen 0 ≤ 1 := by
    by_contra hlt
    have hmem : ((1, 0) : ℕ × ℕ) ∈ arrayShape r :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hlt)
    have hlt0 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    omega
  rw [ssytCard_def, TauCeti.BoundedSSYT.card_of_colLen_le_one (n + 2) hcol, hrow0,
    Nat.multichoose_eq, hans]

private lemma ssytCard_col {n : ℕ} {r : Fin (n + 1) → ℕ}
    (hr : ∀ i : Fin n, r i.castSucc - i.castSucc.1 ≤ r i.succ - i.succ.1) (k ans : ℕ)
    (hk : 0 < k) (hkM : k < n + 1) (h0 : r ⟨n, by omega⟩ - n = 1)
    (hk1 : r ⟨n + 1 - k, by omega⟩ - (n + 1 - k) = 1)
    (hk0 : r ⟨n - k, by omega⟩ - (n - k) = 0) (hans : (n + 1).choose k = ans) :
    ssytCard r = ans := by
  have hmono : Monotone (fun i : Fin (n + 1) ↦ r i - i.1) := Fin.monotone_iff_le_succ.mpr hr
  have hrow0 : (arrayShape r).rowLen 0 = 1 := by
    have heq := YoungDiagram.rowLen_diagramOfArray_of_monotone hmono ⟨0, Nat.succ_pos n⟩
    have hrev : Fin.rev (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = ⟨n, by omega⟩ :=
      Fin.ext (by dsimp only [Fin.rev]; omega)
    rw [arrayShape_def]; rwa [hrev, h0] at heq
  have hrow_k1 : (arrayShape r).rowLen (k - 1) = 1 := by
    have heq := YoungDiagram.rowLen_diagramOfArray_of_monotone hmono ⟨k - 1, by omega⟩
    have hrev : Fin.rev (⟨k - 1, by omega⟩ : Fin (n + 1)) = ⟨n + 1 - k, by omega⟩ :=
      Fin.ext (by dsimp only [Fin.rev]; omega)
    rw [arrayShape_def]; rwa [hrev, hk1] at heq
  have hrow_k : (arrayShape r).rowLen k = 0 := by
    have heq := YoungDiagram.rowLen_diagramOfArray_of_monotone hmono ⟨k, hkM⟩
    have hrev : Fin.rev (⟨k, hkM⟩ : Fin (n + 1)) = ⟨n - k, by omega⟩ :=
      Fin.ext (by dsimp only [Fin.rev]; omega)
    rw [arrayShape_def]; rwa [hrev, hk0] at heq
  have hcol_ge : k ≤ (arrayShape r).colLen 0 := by
    have hmem : ((k - 1, 0) : ℕ × ℕ) ∈ arrayShape r := by
      rw [YoungDiagram.mem_iff_lt_rowLen, hrow_k1]; exact Nat.zero_lt_one
    have hlt := YoungDiagram.lt_colLen_zero_of_mem hmem
    omega
  have hcol_le : (arrayShape r).colLen 0 ≤ k := by
    by_contra hlt
    have hmem : ((k, 0) : ℕ × ℕ) ∈ arrayShape r :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hlt)
    have hrow_pos := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    omega
  rw [ssytCard_def, TauCeti.BoundedSSYT.card_of_rowLen_le_one (n + 1) (by omega),
    le_antisymm hcol_le hcol_ge, hans]

private lemma ssytCard_gt {n : ℕ} {r f : Fin (n + 1) → ℕ}
    (hr : ∀ i : Fin n, r i.castSucc - i.castSucc.1 ≤ r i.succ - i.succ.1)
    (hf_eq : ∀ i : Fin (n + 1), f i = r (Fin.rev i) - (Fin.rev i).1)
    (hf : ∀ i : Fin n, f i.succ ≤ f i.castSucc) {ans : ℕ} (hans : gtCard (n + 1) f = ans) :
    ssytCard r = ans := by
  have hmono : Monotone (fun i : Fin (n + 1) ↦ r i - i.1) := Fin.monotone_iff_le_succ.mpr hr
  have hanti : Antitone f := Fin.antitone_iff_succ_le.mpr hf
  have hshape : arrayShape r = YoungDiagram.ofRowLensFin f hanti := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rcases lt_or_ge i (n + 1) with hi | hi
    · let j : Fin (n + 1) := ⟨i, hi⟩
      change (arrayShape r).rowLen j.1 = (YoungDiagram.ofRowLensFin f hanti).rowLen j.1
      rw [arrayShape_def, YoungDiagram.rowLen_diagramOfArray_of_monotone hmono j,
        YoungDiagram.rowLen_ofRowLensFin f hanti j, hf_eq]
    · rw [arrayShape_def, YoungDiagram.rowLen_diagramOfArray_eq_zero_of_le r hi,
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hanti hi]
  rw [ssytCard_def, hshape, card_ofRowLensFin_eq_gtCard, hans]

/-- `tab:SSYTs` ($M = 2$): `ssytCard ![0, 2] = 2`. -/
theorem ssytCard_02 : ssytCard (![0, 2] : Fin 2 → ℕ) = 2 :=
  ssytCard_row (by decide) 1 2 rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 2$): `ssytCard ![0, 3] = 3`. -/
theorem ssytCard_03 : ssytCard (![0, 3] : Fin 2 → ℕ) = 3 :=
  ssytCard_row (by decide) 2 3 rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 2$): `ssytCard ![0, 4] = 4`. -/
theorem ssytCard_04 : ssytCard (![0, 4] : Fin 2 → ℕ) = 4 :=
  ssytCard_row (by decide) 3 4 rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 2$): `ssytCard ![0, 5] = 5`. -/
theorem ssytCard_05 : ssytCard (![0, 5] : Fin 2 → ℕ) = 5 :=
  ssytCard_row (by decide) 4 5 rfl rfl (by decide)

/-- All $M = 2$ entries of `tab:SSYTs`. -/
theorem table1_fin2 :
    ssytCard (![0, 2] : Fin 2 → ℕ) = 2 ∧ ssytCard (![0, 3] : Fin 2 → ℕ) = 3 ∧
      ssytCard (![0, 4] : Fin 2 → ℕ) = 4 ∧ ssytCard (![0, 5] : Fin 2 → ℕ) = 5 :=
  ⟨ssytCard_02, ssytCard_03, ssytCard_04, ssytCard_05⟩

/-- `tab:SSYTs` ($M = 3$): `ssytCard ![0, 1, 3] = 3`. -/
theorem ssytCard_013 : ssytCard (![0, 1, 3] : Fin 3 → ℕ) = 3 :=
  ssytCard_row (by decide) 1 3 rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 3$): `ssytCard ![0, 1, 4] = 6`. -/
theorem ssytCard_014 : ssytCard (![0, 1, 4] : Fin 3 → ℕ) = 6 :=
  ssytCard_row (by decide) 2 6 rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 3$): `ssytCard ![0, 1, 5] = 10`. -/
theorem ssytCard_015 : ssytCard (![0, 1, 5] : Fin 3 → ℕ) = 10 :=
  ssytCard_row (by decide) 3 10 rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 3$): `ssytCard ![0, 2, 3] = 3`. -/
theorem ssytCard_023 : ssytCard (![0, 2, 3] : Fin 3 → ℕ) = 3 :=
  ssytCard_col (by decide) 2 3 (by decide) (by decide) rfl rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 3$): `ssytCard ![0, 2, 4] = 8`. -/
theorem ssytCard_024 : ssytCard (![0, 2, 4] : Fin 3 → ℕ) = 8 :=
  ssytCard_gt (f := ![2, 1, 0]) (by decide) (by decide) (by decide) (by decide)

/-- `tab:SSYTs` ($M = 3$): `ssytCard ![0, 2, 5] = 15`. -/
theorem ssytCard_025 : ssytCard (![0, 2, 5] : Fin 3 → ℕ) = 15 :=
  ssytCard_gt (f := ![3, 1, 0]) (by decide) (by decide) (by decide) (by decide)

/-- `tab:SSYTs` ($M = 3$): `ssytCard ![0, 3, 4] = 6`. -/
theorem ssytCard_034 : ssytCard (![0, 3, 4] : Fin 3 → ℕ) = 6 :=
  ssytCard_gt (f := ![2, 2, 0]) (by decide) (by decide) (by decide) (by decide)

/-- `tab:SSYTs` ($M = 3$): `ssytCard ![0, 3, 5] = 15`. -/
theorem ssytCard_035 : ssytCard (![0, 3, 5] : Fin 3 → ℕ) = 15 :=
  ssytCard_gt (f := ![3, 2, 0]) (by decide) (by decide) (by decide) (by decide)

/-- `tab:SSYTs` ($M = 3$): `ssytCard ![0, 4, 5] = 10`. -/
theorem ssytCard_045 : ssytCard (![0, 4, 5] : Fin 3 → ℕ) = 10 :=
  ssytCard_gt (f := ![3, 3, 0]) (by decide) (by decide) (by decide) (by decide)

/-- All $M = 3$ entries of `tab:SSYTs`. -/
theorem table1_fin3 :
    ssytCard (![0, 1, 3] : Fin 3 → ℕ) = 3 ∧ ssytCard (![0, 1, 4] : Fin 3 → ℕ) = 6 ∧
      ssytCard (![0, 1, 5] : Fin 3 → ℕ) = 10 ∧ ssytCard (![0, 2, 3] : Fin 3 → ℕ) = 3 ∧
      ssytCard (![0, 2, 4] : Fin 3 → ℕ) = 8 ∧ ssytCard (![0, 2, 5] : Fin 3 → ℕ) = 15 ∧
      ssytCard (![0, 3, 4] : Fin 3 → ℕ) = 6 ∧ ssytCard (![0, 3, 5] : Fin 3 → ℕ) = 15 ∧
      ssytCard (![0, 4, 5] : Fin 3 → ℕ) = 10 :=
  ⟨ssytCard_013, ssytCard_014, ssytCard_015, ssytCard_023, ssytCard_024, ssytCard_025,
    ssytCard_034, ssytCard_035, ssytCard_045⟩

/-- `tab:SSYTs` ($M = 4$): `ssytCard ![0, 1, 2, 4] = 4`. -/
theorem ssytCard_0124 : ssytCard (![0, 1, 2, 4] : Fin 4 → ℕ) = 4 :=
  ssytCard_row (by decide) 1 4 rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 4$): `ssytCard ![0, 1, 2, 5] = 10`. -/
theorem ssytCard_0125 : ssytCard (![0, 1, 2, 5] : Fin 4 → ℕ) = 10 :=
  ssytCard_row (by decide) 2 10 rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 4$): `ssytCard ![0, 1, 3, 4] = 6`. -/
theorem ssytCard_0134 : ssytCard (![0, 1, 3, 4] : Fin 4 → ℕ) = 6 :=
  ssytCard_col (by decide) 2 6 (by decide) (by decide) rfl rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 4$): `ssytCard ![0, 1, 3, 5] = 20`. -/
theorem ssytCard_0135 : ssytCard (![0, 1, 3, 5] : Fin 4 → ℕ) = 20 :=
  ssytCard_gt (f := ![2, 1, 0, 0]) (by decide) (by decide) (by decide) (by decide)

/-- `tab:SSYTs` ($M = 4$): `ssytCard ![0, 1, 4, 5] = 20`. -/
theorem ssytCard_0145 : ssytCard (![0, 1, 4, 5] : Fin 4 → ℕ) = 20 :=
  ssytCard_gt (f := ![2, 2, 0, 0]) (by decide) (by decide) (by decide) (by decide)

/-- `tab:SSYTs` ($M = 4$): `ssytCard ![0, 2, 3, 4] = 4`. -/
theorem ssytCard_0234 : ssytCard (![0, 2, 3, 4] : Fin 4 → ℕ) = 4 :=
  ssytCard_col (by decide) 3 4 (by decide) (by decide) rfl rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 4$): `ssytCard ![0, 2, 3, 5] = 15`. -/
theorem ssytCard_0235 : ssytCard (![0, 2, 3, 5] : Fin 4 → ℕ) = 15 :=
  ssytCard_gt (f := ![2, 1, 1, 0]) (by decide) (by decide) (by decide) (by decide)

/-- `tab:SSYTs` ($M = 4$): `ssytCard ![0, 2, 4, 5] = 20`. -/
theorem ssytCard_0245 : ssytCard (![0, 2, 4, 5] : Fin 4 → ℕ) = 20 :=
  ssytCard_gt (f := ![2, 2, 1, 0]) (by decide) (by decide) (by decide) (by decide)

/-- `tab:SSYTs` ($M = 4$): `ssytCard ![0, 3, 4, 5] = 10`. -/
theorem ssytCard_0345 : ssytCard (![0, 3, 4, 5] : Fin 4 → ℕ) = 10 :=
  ssytCard_gt (f := ![2, 2, 2, 0]) (by decide) (by decide) (by decide) (by decide)

/-- All $M = 4$ entries of `tab:SSYTs`. -/
theorem table1_fin4 :
    ssytCard (![0, 1, 2, 4] : Fin 4 → ℕ) = 4 ∧ ssytCard (![0, 1, 2, 5] : Fin 4 → ℕ) = 10 ∧
      ssytCard (![0, 1, 3, 4] : Fin 4 → ℕ) = 6 ∧ ssytCard (![0, 1, 3, 5] : Fin 4 → ℕ) = 20 ∧
      ssytCard (![0, 1, 4, 5] : Fin 4 → ℕ) = 20 ∧ ssytCard (![0, 2, 3, 4] : Fin 4 → ℕ) = 4 ∧
      ssytCard (![0, 2, 3, 5] : Fin 4 → ℕ) = 15 ∧ ssytCard (![0, 2, 4, 5] : Fin 4 → ℕ) = 20 ∧
      ssytCard (![0, 3, 4, 5] : Fin 4 → ℕ) = 10 :=
  ⟨ssytCard_0124, ssytCard_0125, ssytCard_0134, ssytCard_0135, ssytCard_0145, ssytCard_0234,
    ssytCard_0235, ssytCard_0245, ssytCard_0345⟩

/-- `tab:SSYTs` ($M = 5$): `ssytCard ![0, 1, 2, 3, 5] = 5`. -/
theorem ssytCard_01235 : ssytCard (![0, 1, 2, 3, 5] : Fin 5 → ℕ) = 5 :=
  ssytCard_row (by decide) 1 5 rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 5$): `ssytCard ![0, 1, 2, 4, 5] = 10`. -/
theorem ssytCard_01245 : ssytCard (![0, 1, 2, 4, 5] : Fin 5 → ℕ) = 10 :=
  ssytCard_col (by decide) 2 10 (by decide) (by decide) rfl rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 5$): `ssytCard ![0, 1, 3, 4, 5] = 10`. -/
theorem ssytCard_01345 : ssytCard (![0, 1, 3, 4, 5] : Fin 5 → ℕ) = 10 :=
  ssytCard_col (by decide) 3 10 (by decide) (by decide) rfl rfl rfl (by decide)

/-- `tab:SSYTs` ($M = 5$): `ssytCard ![0, 2, 3, 4, 5] = 5`. -/
theorem ssytCard_02345 : ssytCard (![0, 2, 3, 4, 5] : Fin 5 → ℕ) = 5 :=
  ssytCard_col (by decide) 4 5 (by decide) (by decide) rfl rfl rfl (by decide)

/-- All $M = 5$ entries of `tab:SSYTs`. -/
theorem table1_fin5 :
    ssytCard (![0, 1, 2, 3, 5] : Fin 5 → ℕ) = 5 ∧
      ssytCard (![0, 1, 2, 4, 5] : Fin 5 → ℕ) = 10 ∧
      ssytCard (![0, 1, 3, 4, 5] : Fin 5 → ℕ) = 10 ∧
      ssytCard (![0, 2, 3, 4, 5] : Fin 5 → ℕ) = 5 :=
  ⟨ssytCard_01235, ssytCard_01245, ssytCard_01345, ssytCard_02345⟩

/-! ### 5. Example 3.2 (`Ex_young`, `fig_young`) -/

/-- For `r = ![1, 2, 5]`, `arrayShape r` has row lengths `[3, 1, 1]` (`Ex_young`). -/
theorem arrayShape_125 :
    arrayShape (![1, 2, 5] : Fin 3 → ℕ) = YoungDiagram.ofRowLens [3, 1, 1] (by decide) := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  have hmono : Monotone (fun k : Fin 3 ↦ (![1, 2, 5] : Fin 3 → ℕ) k - k.1) :=
    Fin.monotone_iff_le_succ.mpr (by decide)
  rcases lt_or_ge i 3 with hi | hi
  · change (arrayShape _).rowLen (⟨i, hi⟩ : Fin 3).1 = _
    rw [arrayShape_def, YoungDiagram.rowLen_diagramOfArray_of_monotone hmono ⟨i, hi⟩,
      YoungDiagram.rowLen_ofRowLens (w := [3, 1, 1]) (hw := by decide) ⟨i, hi⟩]
    interval_cases i <;> rfl
  · rw [arrayShape_def, YoungDiagram.rowLen_diagramOfArray_eq_zero_of_le _ hi,
      YoungDiagram.rowLen_eq_zero_of_colLen_le]
    rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]
    exact le_trans (by decide) hi

/-- Number of SSYTs for `r = ![1, 2, 5]` equals `6` (`fig_young`, `Ex_young`). -/
theorem ssytCard_125 : ssytCard (![1, 2, 5] : Fin 3 → ℕ) = 6 :=
  ssytCard_gt (f := ![3, 1, 1]) (by decide) (by decide) (by decide) (by decide)

/-- Explicit Schur polynomial identity for `r = ![1, 2, 5]` over any commutative ring `R`
(`Ex_young`). -/
theorem diagramSchurPoly_125 (R : Type*) [CommRing R] :
    TauCeti.diagramSchurPoly 3 R (arrayShape ![1, 2, 5]) =
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 *
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 +
          MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.X 2 ^ 2) := by
  let pℤ : MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 *
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 2 ^ 2)
  have hℤ : TauCeti.diagramSchurPoly 3 ℤ (arrayShape ![1, 2, 5]) = pℤ := by
    have hcol : (arrayShape (![1, 2, 5] : Fin 3 → ℕ)).colLen 0 ≤ 3 := by
      rw [arrayShape_def]; exact YoungDiagram.colLen_zero_diagramOfArray_le _
    have hbeta : (arrayShape (![1, 2, 5] : Fin 3 → ℕ)).betaRev 3 = ![1, 2, 5] := by
      funext i; rw [arrayShape_def]
      exact YoungDiagram.betaRev_diagramOfArray (by decide)
        (Fin.monotone_iff_le_succ.mpr (by decide)) i
    have hbialt := Matrix.det_genVandermonde_X_betaRev (R := ℤ) hcol
    rw [hbeta] at hbialt
    have hdet_eq :
        (Matrix.genVandermonde
            (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℤ) ![1, 2, 5]).det =
          pℤ * (Matrix.vandermonde (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℤ)).det := by
      have h0 : (![1, 2, 5] : Fin 3 → ℕ) 0 = 1 := rfl
      have h1 : (![1, 2, 5] : Fin 3 → ℕ) 1 = 2 := rfl
      have h2 : (![1, 2, 5] : Fin 3 → ℕ) 2 = 5 := rfl
      have hv0 : ((0 : Fin 3) : ℕ) = 0 := rfl; have hv1 : ((1 : Fin 3) : ℕ) = 1 := rfl
      have hv2 : ((2 : Fin 3) : ℕ) = 2 := rfl
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [Matrix.genVandermonde_apply, Matrix.vandermonde_apply,
        h0, h1, h2, hv0, hv1, hv2, pℤ]
      ring
    have hvan_ne :
        (Matrix.vandermonde (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℤ)).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr MvPolynomial.X_injective
    exact mul_right_cancel₀ hvan_ne (hbialt.symm.trans hdet_eq)
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) hℤ
  rw [TauCeti.map_diagramSchurPoly] at hmap
  simpa [pℤ] using hmap

/-- Evaluation of the Schur polynomial for `r = ![1, 2, 5]` (`Ex_young`). -/
theorem eval_diagramSchurPoly_125 (z : Fin 3 → ℂ) :
    MvPolynomial.eval z (TauCeti.diagramSchurPoly 3 ℂ (arrayShape ![1, 2, 5])) =
      z 0 * z 1 * z 2 *
        (z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 + z 0 * z 2 + z 1 * z 2 + z 2 ^ 2) := by
  rw [diagramSchurPoly_125]; simp only [map_mul, map_add, map_pow, MvPolynomial.eval_X]

/-- Root characterization of the Schur polynomial for `r = ![1, 2, 5]` (`Ex_young`). -/
theorem eval_diagramSchurPoly_125_eq_zero_iff (z : Fin 3 → ℂ) :
    MvPolynomial.eval z (TauCeti.diagramSchurPoly 3 ℂ (arrayShape ![1, 2, 5])) = 0 ↔
      z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0 ∨
        (2 * z 0 + z 1 + z 2) ^ 2 = -(3 * z 1 ^ 2 + 2 * z 1 * z 2 + 3 * z 2 ^ 2) := by
  rw [eval_diagramSchurPoly_125]; simp only [mul_eq_zero]
  have h4 :
      4 * (z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 + z 0 * z 2 + z 1 * z 2 + z 2 ^ 2) =
        (2 * z 0 + z 1 + z 2) ^ 2 + (3 * z 1 ^ 2 + 2 * z 1 * z 2 + 3 * z 2 ^ 2) := by ring
  have hquad :
      z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 + z 0 * z 2 + z 1 * z 2 + z 2 ^ 2 = 0 ↔
        (2 * z 0 + z 1 + z 2) ^ 2 = -(3 * z 1 ^ 2 + 2 * z 1 * z 2 + 3 * z 2 ^ 2) :=
    ⟨fun h ↦ eq_neg_of_add_eq_zero_left (by rw [← h4, h, mul_zero]),
     fun h ↦ (mul_eq_zero.mp (by rw [h4, h, neg_add_cancel])).resolve_left (by norm_num)⟩
  tauto

/-- Explicit quadratic-root characterization with `Complex.sqrt` for `r = ![1, 2, 5]`
(`Ex_young`). -/
theorem eval_diagramSchurPoly_125_eq_zero_iff_sqrt (z : Fin 3 → ℂ) :
    MvPolynomial.eval z (TauCeti.diagramSchurPoly 3 ℂ (arrayShape ![1, 2, 5])) = 0 ↔
      z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0 ∨
        z 0 = (1 / 2 : ℂ) * (-z 1 - z 2 +
          Complex.sqrt (-3 * z 1 ^ 2 - 2 * z 2 * z 1 - 3 * z 2 ^ 2)) ∨
        z 0 = (1 / 2 : ℂ) * (-z 1 - z 2 -
          Complex.sqrt (-3 * z 1 ^ 2 - 2 * z 2 * z 1 - 3 * z 2 ^ 2)) := by
  rw [eval_diagramSchurPoly_125_eq_zero_iff]
  have hsqrt :
      (2 * z 0 + z 1 + z 2) ^ 2 = -(3 * z 1 ^ 2 + 2 * z 1 * z 2 + 3 * z 2 ^ 2) ↔
        z 0 = (1 / 2 : ℂ) * (-z 1 - z 2 +
          Complex.sqrt (-3 * z 1 ^ 2 - 2 * z 2 * z 1 - 3 * z 2 ^ 2)) ∨
        z 0 = (1 / 2 : ℂ) * (-z 1 - z 2 -
          Complex.sqrt (-3 * z 1 ^ 2 - 2 * z 2 * z 1 - 3 * z 2 ^ 2)) := by
    let Δ : ℂ := -3 * z 1 ^ 2 - 2 * z 2 * z 1 - 3 * z 2 ^ 2
    have hΔ : -(3 * z 1 ^ 2 + 2 * z 1 * z 2 + 3 * z 2 ^ 2) = Δ := by ring
    rw [hΔ, ← Complex.sq_sqrt Δ, sq_eq_sq_iff_eq_or_eq_neg]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by linear_combination (1 / 2 : ℂ) * h))
        (fun h ↦ Or.inr (by linear_combination (1 / 2 : ℂ) * h)),
      fun h ↦ h.elim (fun h ↦ Or.inl (by linear_combination 2 * h))
        (fun h ↦ Or.inr (by linear_combination 2 * h))⟩
  tauto

/-- Concrete unit-circle ambiguous electrical-angle triple `(-π, -π/2, π/2)` for
`r = ![1, 2, 5]` at baseline `d = 1` (`Ex_young`). -/
theorem ex_young_ambiguousElec_witness :
    let Φ : Fin 3 → ℝ := ![-Real.pi, -Real.pi / 2, Real.pi / 2]
    (∀ l, Φ l ∈ elecAngleDomain 1) ∧ StrictMono Φ ∧
      IsAmbiguousElec (fun m ↦ ((![1, 2, 5] : Fin 3 → ℕ) m : ℝ)) Φ := by
  let Φ : Fin 3 → ℝ := ![-Real.pi, -Real.pi / 2, Real.pi / 2]
  have hmem : ∀ l, Φ l ∈ elecAngleDomain 1 := fun l ↦ by
    rw [elecAngleDomain_one, Set.mem_Ico]
    fin_cases l
    · change -Real.pi ≤ -Real.pi ∧ -Real.pi < Real.pi
      exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    · change -Real.pi ≤ -Real.pi / 2 ∧ -Real.pi / 2 < Real.pi
      constructor <;> linarith [Real.pi_pos]
    · change -Real.pi ≤ Real.pi / 2 ∧ Real.pi / 2 < Real.pi
      constructor <;> linarith [Real.pi_pos]
  have hmono : StrictMono Φ := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · change -Real.pi < -Real.pi / 2; linarith [Real.pi_pos]
    · change -Real.pi / 2 < Real.pi / 2; linarith [Real.pi_pos]
  have hz : (fun l ↦ Complex.exp (Complex.I * ↑(Φ l))) = ![-1, -Complex.I, Complex.I] := by
    funext l
    fin_cases l
    · change Complex.exp (Complex.I * ↑(-Real.pi)) = -1
      have h : Complex.I * ↑(-Real.pi) = -(↑Real.pi * Complex.I) := by push_cast; ring
      rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    · change Complex.exp (Complex.I * ↑(-Real.pi / 2)) = -Complex.I
      have h : Complex.I * ↑(-Real.pi / 2) = -(↑Real.pi / 2 * Complex.I) := by push_cast; ring
      rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    · change Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I
      have h : Complex.I * ↑(Real.pi / 2) = ↑Real.pi / 2 * Complex.I := by push_cast; ring
      rw [h, Complex.exp_pi_div_two_mul_I]
  have heval :
      MvPolynomial.eval (fun l ↦ Complex.exp (Complex.I * ↑(Φ l)))
        (TauCeti.diagramSchurPoly 3 ℂ (arrayShape ![1, 2, 5])) = 0 := by
    rw [hz, eval_diagramSchurPoly_125]
    have hvec : (-1 : ℂ) * (-Complex.I) * Complex.I *
        ((-1) ^ 2 + (-1) * (-Complex.I) + (-Complex.I) ^ 2 +
          (-1) * Complex.I + (-Complex.I) * Complex.I + Complex.I ^ 2) = 0 := by
      ring_nf; simp [Complex.I_sq]
    exact hvec
  exact ⟨hmem, hmono, (isAmbiguousElec_iff_eval_diagramSchurPoly_eq_zero_of_strictMono
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) zero_lt_one le_rfl
    hmem hmono.injective).mpr heval⟩

/-- Concrete ambiguous DoA triple `(0, π/3, 2π/3)` for `r = ![1, 2, 5]` at baseline `d = 1`
(`Ex_young`). -/
theorem ex_young_ambiguousDoA_witness :
    let Θ : Fin 3 → ℝ := ![0, Real.pi / 3, 2 * Real.pi / 3]
    (∀ l, Θ l ∈ doaAngleDomain 1) ∧ StrictMono Θ ∧
      IsAmbiguousDoA 1 (fun m ↦ ((![1, 2, 5] : Fin 3 → ℕ) m : ℝ)) Θ := by
  let Θ : Fin 3 → ℝ := ![0, Real.pi / 3, 2 * Real.pi / 3]
  have hmem : ∀ l, Θ l ∈ doaAngleDomain 1 := fun l ↦ by
    rw [doaAngleDomain_one, Set.mem_Ico]
    fin_cases l
    · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) < Real.pi
      exact ⟨le_rfl, Real.pi_pos⟩
    · change 0 ≤ Real.pi / 3 ∧ Real.pi / 3 < Real.pi
      constructor <;> linarith [Real.pi_pos]
    · change 0 ≤ 2 * Real.pi / 3 ∧ 2 * Real.pi / 3 < Real.pi
      constructor <;> linarith [Real.pi_pos]
  have hmono : StrictMono Θ := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · change (0 : ℝ) < Real.pi / 3; linarith [Real.pi_pos]
    · change Real.pi / 3 < 2 * Real.pi / 3; linarith [Real.pi_pos]
  have helec :
      (fun l ↦ electricalAngle 1 (Θ l)) = ![-Real.pi, -Real.pi / 2, Real.pi / 2] := by
    funext l
    fin_cases l
    · change electricalAngle 1 0 = -Real.pi
      simp [electricalAngle_apply]
    · change electricalAngle 1 (Real.pi / 3) = -Real.pi / 2
      rw [electricalAngle_apply, mul_one, Real.cos_pi_div_three]; ring
    · change electricalAngle 1 (2 * Real.pi / 3) = Real.pi / 2
      have hsub : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [electricalAngle_apply, mul_one, hsub, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hamb : IsAmbiguousDoA 1 (fun m ↦ ((![1, 2, 5] : Fin 3 → ℕ) m : ℝ)) Θ := by
    rw [isAmbiguousDoA_iff_isAmbiguousElec, helec]
    exact ex_young_ambiguousElec_witness.2.2
  exact ⟨hmem, hmono, hamb⟩

end Papers.arxiv_2110_10756
