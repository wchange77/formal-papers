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
public import PaperLib.RingTheory.RootsOfUnity.MinimalVanishingSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definitions for Linear-Array DoA Ambiguities and MIP Enumeration

This module defines the linear-array direction-of-arrival (DoA) steering model, ambiguity rank,
electrical-angle correspondence, Young diagram and SSYT weight-matrix encoding, normalized minimal
vanishing sum phase angles, and the mixed-integer feasibility formulation from
`TSP_identifiability.tex` (`arXiv:2110.10756v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_10756.electricalAngle`: electrical angle $\Phi = -\pi d \cos\theta$.
* `Papers.arxiv_2110_10756.steeringVector`, `Papers.arxiv_2110_10756.steeringMatrix`,
  `Papers.arxiv_2110_10756.doaSteeringMatrix`: steering vector $\mathbf{a}(\theta)$ and
  steering matrices $\mathbf{A}(\mathbf{\Phi})$, $\mathbf{A}(\mathbf{\Theta})$.
* `Papers.arxiv_2110_10756.ambiguityRank`, `Papers.arxiv_2110_10756.elecAmbiguityRank`,
  `Papers.arxiv_2110_10756.IsAmbiguousDoA`, `Papers.arxiv_2110_10756.IsAmbiguousElec`:
  ambiguous DoA / electrical-angle vectors and rank of ambiguity (`def:ambiguoussetarclengths`).
* `Papers.arxiv_2110_10756.elecAngleDomain`, `Papers.arxiv_2110_10756.doaAngleDomain`:
  canonical domains for electrical angles and DoAs under Assumption (A2), with bijection
  `Papers.arxiv_2110_10756.electricalAngle_bijOn` and circle-map injectivity
  `Papers.arxiv_2110_10756.injOn_cexp_I_mul_elecAngleDomain`.
* `Papers.arxiv_2110_10756.arrayShape`, `Papers.arxiv_2110_10756.ssytEnum`,
  `Papers.arxiv_2110_10756.ssytWeightMatrix`: Young diagram $\boldsymbol{\lambda}$ and SSYT
  weight matrix $\boldsymbol{\alpha} \in \mathbb{N}^{N \times M}$ for a linear array $\mathbf{r}$.
* `Papers.arxiv_2110_10756.mvsAngle`, `Papers.arxiv_2110_10756.mipBlockSizes`,
  `Papers.arxiv_2110_10756.AmbiguityMIPSolution`,
  `Papers.arxiv_2110_10756.AmbiguityMIPSolution.IsFull`:
  mixed-integer feasibility problem `(9)` (`eq:FeasibilityProblem`, constraints `(9a)`–`(9k)` and
  variable-domain constraints).

## Source correspondence

* Section 2 (`sec:problemdescription`), Eqs. (`steering_model`), (`eq:SteeringVector`), Definition
  (`def:ambiguoussetarclengths`), and Assumptions (A1)–(A3) (`assump:FixFirstSensorPosition`,
  `assump:BoundsTheta`, `assump:FixFirstDoA`).
* Section 3.1–3.2 (`sec:vandermonde`, `sec:youngtableaux`): Young shape `arrayShape`, SSYT
  weight matrix `ssytWeightMatrix`.
* Section 4.1 (`sec:MIPFormulation`), Figure (`fig:MIP`), Eq. `(9)` (`eq:FeasibilityProblem`).
-/

public section

namespace Papers.arxiv_2110_10756

/-! ### 1. Steering model, electrical angles, and ambiguities -/

/-- The electrical angle $\Phi = -\pi d \cos(\theta)$ associated with DoA $\theta$ and
baseline $d$ measured in half wavelengths. -/
noncomputable def electricalAngle (d θ : ℝ) : ℝ :=
  -Real.pi * d * Real.cos θ

/-- Definitional unfolding of `electricalAngle`. -/
theorem electricalAngle_def : electricalAngle = fun d θ ↦ -Real.pi * d * Real.cos θ := by
  rfl

/-- Evaluation of `electricalAngle`. -/
@[simp]
theorem electricalAngle_apply (d θ : ℝ) : electricalAngle d θ = -Real.pi * d * Real.cos θ := by
  rfl

/-- Steering vector $\mathbf{a}(\Phi) = [\exp(j r_1 \Phi), \dots, \exp(j r_M \Phi)]^\top$ for
sensor positions `r : Fin M → ℝ` and electrical angle `Φ : ℝ`. -/
noncomputable def steeringVector {M : ℕ} (r : Fin M → ℝ) (Φ : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (Complex.I * ↑(r m * Φ))

/-- Definitional unfolding of `steeringVector`. -/
theorem steeringVector_def {M : ℕ} (r : Fin M → ℝ) (Φ : ℝ) :
    steeringVector r Φ = fun m ↦ Complex.exp (Complex.I * ↑(r m * Φ)) := by
  rfl

/-- Entrywise evaluation of `steeringVector`. -/
@[simp]
theorem steeringVector_apply {M : ℕ} (r : Fin M → ℝ) (Φ : ℝ) (m : Fin M) :
    steeringVector r Φ m = Complex.exp (Complex.I * ↑(r m * Φ)) := by
  rfl

/-- Steering matrix $\mathbf{A}(\mathbf{\Phi}) \in \mathbb{C}^{M \times L}$ associated with
sensor positions `r : Fin M → ℝ` and electrical angles `Φ : Fin L → ℝ`. -/
noncomputable def steeringMatrix {M L : ℕ} (r : Fin M → ℝ) (Φ : Fin L → ℝ) :
    Matrix (Fin M) (Fin L) ℂ :=
  Matrix.of fun m l ↦ steeringVector r (Φ l) m

/-- Definitional unfolding of `steeringMatrix`. -/
theorem steeringMatrix_def {M L : ℕ} (r : Fin M → ℝ) (Φ : Fin L → ℝ) :
    steeringMatrix r Φ = Matrix.of fun m l ↦ Complex.exp (Complex.I * ↑(r m * Φ l)) := by
  rfl

/-- Entrywise evaluation of `steeringMatrix`. -/
@[simp]
theorem steeringMatrix_apply {M L : ℕ} (r : Fin M → ℝ) (Φ : Fin L → ℝ) (m : Fin M) (l : Fin L) :
    steeringMatrix r Φ m l = Complex.exp (Complex.I * ↑(r m * Φ l)) := by
  rfl

/-- Steering matrix $\mathbf{A}(\mathbf{\Theta}) \in \mathbb{C}^{M \times L}$ associated with
baseline `d`, sensor positions `r : Fin M → ℝ`, and DoAs `Θ : Fin L → ℝ`. -/
noncomputable def doaSteeringMatrix {M L : ℕ} (d : ℝ) (r : Fin M → ℝ) (Θ : Fin L → ℝ) :
    Matrix (Fin M) (Fin L) ℂ :=
  steeringMatrix r (fun l ↦ electricalAngle d (Θ l))

/-- Definitional unfolding of `doaSteeringMatrix`. -/
theorem doaSteeringMatrix_def {M L : ℕ} (d : ℝ) (r : Fin M → ℝ) (Θ : Fin L → ℝ) :
    doaSteeringMatrix d r Θ = steeringMatrix r (fun l ↦ electricalAngle d (Θ l)) := by
  rfl

/-- Entrywise evaluation of `doaSteeringMatrix`. -/
@[simp]
theorem doaSteeringMatrix_apply {M L : ℕ} (d : ℝ) (r : Fin M → ℝ) (Θ : Fin L → ℝ)
    (m : Fin M) (l : Fin L) :
    doaSteeringMatrix d r Θ m l = Complex.exp (Complex.I * ↑(r m * electricalAngle d (Θ l))) := by
  rfl

/-- The rank of ambiguity $\rho_a = \mathrm{rank}(\mathbf{A}(\mathbf{\Theta}))$
(`def:ambiguoussetarclengths`). -/
noncomputable def ambiguityRank {M L : ℕ} (d : ℝ) (r : Fin M → ℝ) (Θ : Fin L → ℝ) : ℕ :=
  (doaSteeringMatrix d r Θ).rank

/-- Definitional unfolding of `ambiguityRank`. -/
theorem ambiguityRank_def {M L : ℕ} (d : ℝ) (r : Fin M → ℝ) (Θ : Fin L → ℝ) :
    ambiguityRank d r Θ = (doaSteeringMatrix d r Θ).rank := by
  rfl

/-- Rank of the electrical-angle steering matrix $\mathrm{rank}(\mathbf{A}(\mathbf{\Phi}))$. -/
noncomputable def elecAmbiguityRank {M L : ℕ} (r : Fin M → ℝ) (Φ : Fin L → ℝ) : ℕ :=
  (steeringMatrix r Φ).rank

/-- Definitional unfolding of `elecAmbiguityRank`. -/
theorem elecAmbiguityRank_def {M L : ℕ} (r : Fin M → ℝ) (Φ : Fin L → ℝ) :
    elecAmbiguityRank r Φ = (steeringMatrix r Φ).rank := by
  rfl

/-- An ordered vector of DoAs $\mathbf{\Theta} \in \mathbb{R}^L$ with $L \le M$ is ambiguous for
array `r` and baseline `d` if $\mathrm{rank}(\mathbf{A}(\mathbf{\Theta})) < L$
(`def:ambiguoussetarclengths`). -/
def IsAmbiguousDoA {M L : ℕ} (d : ℝ) (r : Fin M → ℝ) (Θ : Fin L → ℝ) : Prop :=
  L ≤ M ∧ (doaSteeringMatrix d r Θ).rank < L

/-- Definitional unfolding of `IsAmbiguousDoA`. -/
theorem isAmbiguousDoA_def {M L : ℕ} (d : ℝ) (r : Fin M → ℝ) (Θ : Fin L → ℝ) :
    IsAmbiguousDoA d r Θ = (L ≤ M ∧ (doaSteeringMatrix d r Θ).rank < L) := by
  rfl

/-- Characterization equivalence for `IsAmbiguousDoA`. -/
@[simp]
theorem isAmbiguousDoA_iff {M L : ℕ} (d : ℝ) (r : Fin M → ℝ) (Θ : Fin L → ℝ) :
    IsAmbiguousDoA d r Θ ↔ L ≤ M ∧ (doaSteeringMatrix d r Θ).rank < L := by
  rfl

/-- An electrical-angle vector $\mathbf{\Phi} \in \mathbb{R}^L$ with $L \le M$ is ambiguous for
array `r` if $\mathrm{rank}(\mathbf{A}(\mathbf{\Phi})) < L$. -/
def IsAmbiguousElec {M L : ℕ} (r : Fin M → ℝ) (Φ : Fin L → ℝ) : Prop :=
  L ≤ M ∧ (steeringMatrix r Φ).rank < L

/-- Definitional unfolding of `IsAmbiguousElec`. -/
theorem isAmbiguousElec_def {M L : ℕ} (r : Fin M → ℝ) (Φ : Fin L → ℝ) :
    IsAmbiguousElec r Φ = (L ≤ M ∧ (steeringMatrix r Φ).rank < L) := by
  rfl

/-- Characterization equivalence for `IsAmbiguousElec`. -/
@[simp]
theorem isAmbiguousElec_iff {M L : ℕ} (r : Fin M → ℝ) (Φ : Fin L → ℝ) :
    IsAmbiguousElec r Φ ↔ L ≤ M ∧ (steeringMatrix r Φ).rank < L := by
  rfl

/-- Canonical domain $\Omega$ for electrical angles under Assumption (A2): $[-\pi, \pi)$ when
$d = 1$, and $[-\pi d, \pi d]$ otherwise. -/
noncomputable def elecAngleDomain (d : ℝ) : Set ℝ :=
  if d = 1 then Set.Ico (-Real.pi) Real.pi else Set.Icc (-Real.pi * d) (Real.pi * d)

/-- Definitional unfolding of `elecAngleDomain`. -/
theorem elecAngleDomain_def (d : ℝ) :
    elecAngleDomain d =
      if d = 1 then Set.Ico (-Real.pi) Real.pi else Set.Icc (-Real.pi * d) (Real.pi * d) := by
  rfl

/-- At baseline $d = 1$, `elecAngleDomain 1 = Set.Ico (-Real.pi) Real.pi`. -/
@[simp]
theorem elecAngleDomain_one : elecAngleDomain 1 = Set.Ico (-Real.pi) Real.pi := by
  simp [elecAngleDomain]

/-- For $d \ne 1$, `elecAngleDomain d = Set.Icc (-Real.pi * d) (Real.pi * d)`. -/
@[simp]
theorem elecAngleDomain_of_ne_one {d : ℝ} (hd : d ≠ 1) :
    elecAngleDomain d = Set.Icc (-Real.pi * d) (Real.pi * d) := by
  simp [elecAngleDomain, hd]

/-- Canonical DoA domain under Assumption (A2): $[0, \pi)$ when $d = 1$, and $[0, \pi]$
otherwise. -/
noncomputable def doaAngleDomain (d : ℝ) : Set ℝ :=
  if d = 1 then Set.Ico 0 Real.pi else Set.Icc 0 Real.pi

/-- Definitional unfolding of `doaAngleDomain`. -/
theorem doaAngleDomain_def (d : ℝ) :
    doaAngleDomain d = if d = 1 then Set.Ico 0 Real.pi else Set.Icc 0 Real.pi := by
  rfl

/-- At baseline $d = 1$, `doaAngleDomain 1 = Set.Ico 0 Real.pi`. -/
@[simp]
theorem doaAngleDomain_one : doaAngleDomain 1 = Set.Ico 0 Real.pi := by
  simp [doaAngleDomain]

/-- For $d \ne 1$, `doaAngleDomain d = Set.Icc 0 Real.pi`. -/
@[simp]
theorem doaAngleDomain_of_ne_one {d : ℝ} (hd : d ≠ 1) :
    doaAngleDomain d = Set.Icc 0 Real.pi := by
  simp [doaAngleDomain, hd]

/-! ### 2. Structural matrix identities and Assumptions (A1)–(A3) -/

/-- When sensor positions are natural numbers `r : Fin M → ℕ`, the square steering matrix
`steeringMatrix (fun m ↦ (r m : ℝ)) Φ` is the transpose of the generalized Vandermonde matrix
`Matrix.genVandermonde (fun l ↦ Complex.exp (Complex.I * Φ l)) r`. -/
theorem steeringMatrix_nat_eq_transpose_genVandermonde {M : ℕ} (r : Fin M → ℕ) (Φ : Fin M → ℝ) :
    steeringMatrix (fun m ↦ (r m : ℝ)) Φ =
      Matrix.transpose (Matrix.genVandermonde (fun l ↦ Complex.exp (Complex.I * ↑(Φ l))) r) := by
  ext m l
  rw [steeringMatrix_apply, Matrix.transpose_apply, Matrix.genVandermonde_apply,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Determinant of a square natural-exponent steering matrix equals the generalized Vandermonde
determinant at nodes `z l = Complex.exp (Complex.I * Φ l)`. -/
theorem det_steeringMatrix_nat_eq {M : ℕ} (r : Fin M → ℕ) (Φ : Fin M → ℝ) :
    (steeringMatrix (fun m ↦ (r m : ℝ)) Φ).det =
      (Matrix.genVandermonde (fun l ↦ Complex.exp (Complex.I * ↑(Φ l))) r).det := by
  rw [steeringMatrix_nat_eq_transpose_genVandermonde, Matrix.det_transpose]

/-- Over a field, a square `M × M` matrix has `rank < M` if and only if its determinant is `0`. -/
theorem rank_lt_iff_det_eq_zero {K : Type*} [Field K] {M : ℕ} (A : Matrix (Fin M) (Fin M) K) :
    A.rank < M ↔ A.det = 0 := by
  have hle : A.rank ≤ M := A.rank_le_height
  have hneq : A.rank = M ↔ A.det ≠ 0 := by
    constructor
    · intro hrank hdet
      obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      rw [Matrix.rank_eq_finrank_span_cols] at hrank
      have htop : Submodule.span K (Set.range A.col) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_pi, Fintype.card_fin])
      have hli : LinearIndependent K A.col :=
        linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge
          (by rw [Module.finrank_pi, Fintype.card_fin])
      have hsum : ∑ j : Fin M, v j • A.col j = 0 := by
        ext i
        have hi := congrFun hv_mul i
        simpa [Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using hi
      exact hv_ne (funext fun j ↦ (Fintype.linearIndependent_iff.mp hli v hsum) j)
    · intro hdet
      have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
      have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
      have hli : LinearIndependent K A.col := by
        rw [Fintype.linearIndependent_iff]
        intro v hv
        have hmul : Matrix.mulVec A v = 0 := by
          ext i
          have hi := congrFun hv i
          simpa [Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using hi
        have hv0 : v = 0 := by
          calc
            v = Matrix.mulVec (1 : Matrix (Fin M) (Fin M) K) v := (Matrix.one_mulVec v).symm
            _ = Matrix.mulVec (A⁻¹ * A) v := by rw [hinv]
            _ = Matrix.mulVec A⁻¹ (Matrix.mulVec A v) := (Matrix.mulVec_mulVec v A⁻¹ A).symm
            _ = 0 := by rw [hmul, Matrix.mulVec_zero]
        exact fun j ↦ congrFun hv0 j
      rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
  have hlt : A.rank < M ↔ A.rank ≠ M := ⟨fun h ↦ h.ne, fun h ↦ lt_of_le_of_ne hle h⟩
  exact hlt.trans ((not_congr hneq).trans not_not)

/-- A square electrical-angle steering matrix (`L = M`) is ambiguous if and only if its
determinant vanishes. -/
theorem isAmbiguousElec_square_iff_det_eq_zero {M : ℕ} (r : Fin M → ℝ) (Φ : Fin M → ℝ) :
    IsAmbiguousElec r Φ ↔ (steeringMatrix r Φ).det = 0 := by
  simp only [isAmbiguousElec_iff, le_refl, true_and, rank_lt_iff_det_eq_zero]

/-- On `elecAngleDomain d` for $0 < d \le 1$, the unit-circle map $\Phi \mapsto \exp(j \Phi)$ is
injective (Assumption (A2)). -/
theorem injOn_cexp_I_mul_elecAngleDomain {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1) :
    Set.InjOn (fun Φ : ℝ ↦ Complex.exp (Complex.I * ↑Φ)) (elecAngleDomain d) := by
  intro Φ₁ h₁ Φ₂ h₂ heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hdiff : Φ₁ - Φ₂ = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, add_zero, Complex.add_im, Complex.intCast_im,
      Complex.mul_re, Complex.intCast_re, sub_zero, mul_zero, zero_add] at him
    have hre2 : (2 : ℂ).re = 2 := rfl
    rw [hre2] at him
    linarith
  have hlt : |Φ₁ - Φ₂| < 2 * Real.pi := by
    by_cases hd1 : d = 1
    · subst hd1
      rw [elecAngleDomain_one] at h₁ h₂
      exact abs_lt.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
    · rw [elecAngleDomain_of_ne_one hd1] at h₁ h₂
      have hdlt : d < 1 := lt_of_le_of_ne hd_le hd1
      have hpi : 0 < Real.pi := Real.pi_pos
      have habs : |Φ₁ - Φ₂| ≤ 2 * Real.pi * d :=
        abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
      have hmul : 2 * Real.pi * d < 2 * Real.pi * 1 := by nlinarith
      linarith
  have hk0 : k = 0 := by
    by_contra hk_ne
    have h1k : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    have hge : 2 * Real.pi ≤ |Φ₁ - Φ₂| := by
      rw [hdiff, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.two_pi_pos]
    linarith
  rw [hk0, Int.cast_zero, zero_mul] at hdiff
  linarith

/-- For $0 < d \le 1$, `electricalAngle d` restricts to a strictly increasing bijection from
`doaAngleDomain d` onto `elecAngleDomain d` (Assumption (A2)). -/
theorem electricalAngle_bijOn {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ 1) :
    Set.BijOn (electricalAngle d) (doaAngleDomain d) (elecAngleDomain d) := by
  have hanti : StrictAntiOn Real.cos (Set.Icc 0 Real.pi) := Real.strictAntiOn_cos
  have hpid : 0 < Real.pi * d := mul_pos Real.pi_pos hd_pos
  have hmono : StrictMonoOn (electricalAngle d) (Set.Icc 0 Real.pi) := by
    intro a ha b hb hab
    simp only [electricalAngle_apply]
    have hcos : Real.cos b < Real.cos a := hanti ha hb hab
    nlinarith [hpid]
  by_cases hd1 : d = 1
  · subst hd1
    rw [doaAngleDomain_one, elecAngleDomain_one]
    refine ⟨?_, ?_, ?_⟩
    · intro θ hθ
      simp only [electricalAngle_apply, mul_one, Set.mem_Ico] at hθ ⊢
      refine ⟨by nlinarith [Real.pi_pos, Real.cos_le_one θ], ?_⟩
      have hcos : Real.cos θ > Real.cos Real.pi :=
        hanti ⟨hθ.1, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
      rw [Real.cos_pi] at hcos
      nlinarith [Real.pi_pos]
    · exact hmono.injOn.mono Set.Ico_subset_Icc_self
    · intro Φ hΦ
      rw [Set.mem_Ico] at hΦ
      have ht : -Φ / Real.pi ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor <;> rw [div_eq_mul_inv]
        · nlinarith [inv_pos.mpr Real.pi_pos, mul_inv_cancel₀ Real.pi_pos.ne']
        · nlinarith [inv_pos.mpr Real.pi_pos, mul_inv_cancel₀ Real.pi_pos.ne']
      refine ⟨Real.arccos (-Φ / Real.pi), ⟨Real.arccos_nonneg _, ?_⟩, ?_⟩
      · by_contra hge
        have hle : Real.pi ≤ Real.arccos (-Φ / Real.pi) := not_lt.mp hge
        have heq : Real.arccos (-Φ / Real.pi) = Real.pi := le_antisymm (Real.arccos_le_pi _) hle
        have hcos := congrArg Real.cos heq
        rw [Real.cos_arccos ht.1 ht.2, Real.cos_pi] at hcos
        have hΦpi : Φ = Real.pi := by
          field_simp [Real.pi_pos.ne'] at hcos
          linarith
        linarith [hΦ.2]
      · simp only [electricalAngle_apply, mul_one, Real.cos_arccos ht.1 ht.2]
        field_simp [Real.pi_pos.ne']
  · rw [doaAngleDomain_of_ne_one hd1, elecAngleDomain_of_ne_one hd1]
    refine ⟨?_, hmono.injOn, ?_⟩
    · intro θ hθ
      simp only [electricalAngle_apply, Set.mem_Icc] at hθ ⊢
      constructor <;> nlinarith [hpid, Real.neg_one_le_cos θ, Real.cos_le_one θ]
    · intro Φ hΦ
      rw [Set.mem_Icc] at hΦ
      have ht : -Φ / (Real.pi * d) ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor
        · rw [le_div_iff₀ hpid]; linarith [hΦ.2]
        · rw [div_le_iff₀ hpid]; linarith [hΦ.1]
      refine ⟨Real.arccos (-Φ / (Real.pi * d)), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
      simp only [electricalAngle_apply, Real.cos_arccos ht.1 ht.2]
      field_simp [Real.pi_pos.ne', hd_pos.ne']

/-- Right-multiplication by an invertible diagonal matrix preserves matrix rank. -/
private lemma rank_mul_diagonal_of_ne_zero {M L : ℕ} (A : Matrix (Fin M) (Fin L) ℂ)
    (w : Fin L → ℂ) (hw : ∀ l, w l ≠ 0) :
    (A * Matrix.diagonal w).rank = A.rank := by
  refine le_antisymm (le_trans (Matrix.rank_mul_le A _) (min_le_left _ _)) ?_
  have hinv : A * Matrix.diagonal w * Matrix.diagonal (fun l ↦ (w l)⁻¹) = A := by
    rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun l ↦ w l * (w l)⁻¹) = fun _ ↦ (1 : ℂ) := by
      ext l; exact mul_inv_cancel₀ (hw l)
    rw [hdiag, Matrix.diagonal_one, Matrix.mul_one]
  conv_lhs => rw [← hinv]
  exact le_trans (Matrix.rank_mul_le _ _) (min_le_left _ _)

/-- Left-multiplication by an invertible diagonal matrix preserves matrix rank. -/
private lemma rank_diagonal_mul_of_ne_zero {M L : ℕ} (w : Fin M → ℂ) (hw : ∀ m, w m ≠ 0)
    (A : Matrix (Fin M) (Fin L) ℂ) :
    (Matrix.diagonal w * A).rank = A.rank := by
  refine le_antisymm (le_trans (Matrix.rank_mul_le _ A) (min_le_right _ _)) ?_
  have hinv : Matrix.diagonal (fun m ↦ (w m)⁻¹) * (Matrix.diagonal w * A) = A := by
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun m ↦ (w m)⁻¹ * w m) = fun _ ↦ (1 : ℂ) := by
      ext m; exact inv_mul_cancel₀ (hw m)
    rw [hdiag, Matrix.diagonal_one, Matrix.one_mul]
  conv_lhs => rw [← hinv]
  exact le_trans (Matrix.rank_mul_le _ _) (min_le_right _ _)

/-- Global shift of sensor positions multiplies columns of `steeringMatrix` by unit-modulus
scalars, leaving the rank unchanged (Assumption (A1)). -/
theorem steeringMatrix_shift_pos {M L : ℕ} (r : Fin M → ℝ) (Φ : Fin L → ℝ) (c : ℝ) :
    steeringMatrix (fun m ↦ r m + c) Φ =
      steeringMatrix r Φ * Matrix.diagonal (fun l ↦ Complex.exp (Complex.I * ↑(c * Φ l))) := by
  ext m l
  simp only [steeringMatrix_apply, Matrix.mul_diagonal]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Global shift of sensor positions preserves electrical-angle ambiguity rank (Assumption (A1)). -/
theorem elecAmbiguityRank_shift_pos {M L : ℕ} (r : Fin M → ℝ) (Φ : Fin L → ℝ) (c : ℝ) :
    elecAmbiguityRank (fun m ↦ r m + c) Φ = elecAmbiguityRank r Φ := by
  rw [elecAmbiguityRank_def, elecAmbiguityRank_def, steeringMatrix_shift_pos]
  exact rank_mul_diagonal_of_ne_zero _ _ (fun _ ↦ Complex.exp_ne_zero _)

/-- Global rotation of electrical angles multiplies rows of `steeringMatrix` by unit-modulus
scalars, leaving the rank unchanged (Assumption (A3)). -/
theorem steeringMatrix_shift_elec {M L : ℕ} (r : Fin M → ℝ) (Φ : Fin L → ℝ) (δ : ℝ) :
    steeringMatrix r (fun l ↦ Φ l + δ) =
      Matrix.diagonal (fun m ↦ Complex.exp (Complex.I * ↑(r m * δ))) * steeringMatrix r Φ := by
  ext m l
  simp only [steeringMatrix_apply, Matrix.diagonal_mul]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Global shift of electrical angles preserves ambiguity rank (Assumption (A3)). -/
theorem elecAmbiguityRank_shift_elec {M L : ℕ} (r : Fin M → ℝ) (Φ : Fin L → ℝ) (δ : ℝ) :
    elecAmbiguityRank r (fun l ↦ Φ l + δ) = elecAmbiguityRank r Φ := by
  rw [elecAmbiguityRank_def, elecAmbiguityRank_def, steeringMatrix_shift_elec]
  exact rank_diagonal_mul_of_ne_zero _ (fun _ ↦ Complex.exp_ne_zero _) _

/-- Baseline rescaling $\tilde{\mathbf{r}} = d \mathbf{r}$ relates electrical angles at baseline
$1$ and baseline $d$ (`prop:FindAllUniformAGS`). -/
theorem steeringMatrix_rescale_baseline {M L : ℕ} (d : ℝ) (r : Fin M → ℝ) (Φ : Fin L → ℝ) :
    steeringMatrix (fun m ↦ d * r m) Φ = steeringMatrix r (fun l ↦ d * Φ l) := by
  ext m l
  simp only [steeringMatrix_apply]
  congr 2
  push_cast
  ring

/-! ### 3. Young diagram shape and SSYT weight matrix -/

/-- The Young diagram $\boldsymbol{\lambda}$ associated with a linear array `r : Fin M → ℕ`
via `YoungDiagram.diagramOfArray r` (rows $M - 1 - i$ have length $r_i - i$). -/
def arrayShape {M : ℕ} (r : Fin M → ℕ) : YoungDiagram :=
  YoungDiagram.diagramOfArray r

/-- Definitional unfolding of `arrayShape`. -/
theorem arrayShape_def {M : ℕ} (r : Fin M → ℕ) :
    arrayShape r = YoungDiagram.diagramOfArray r := by
  rfl

/-- Number of bounded semistandard Young tableaux of shape `arrayShape r` with entries in
`Fin M`. -/
noncomputable def ssytCard {M : ℕ} (r : Fin M → ℕ) : ℕ :=
  Fintype.card (TauCeti.BoundedSSYT M (arrayShape r))

/-- Definitional unfolding of `ssytCard`. -/
theorem ssytCard_def {M : ℕ} (r : Fin M → ℕ) :
    ssytCard r = Fintype.card (TauCeti.BoundedSSYT M (arrayShape r)) := by
  rfl

/-- Canonical enumeration `Fin (ssytCard r) ≃ TauCeti.BoundedSSYT M (arrayShape r)`. -/
noncomputable def ssytEnum {M : ℕ} (r : Fin M → ℕ) :
    Fin (ssytCard r) ≃ TauCeti.BoundedSSYT M (arrayShape r) :=
  (Fintype.equivFin (TauCeti.BoundedSSYT M (arrayShape r))).symm

/-- Weight matrix $\boldsymbol{\alpha} \in \mathbb{N}^{N \times M}$ whose $\ell$-th row gives
the weight vector $(\alpha_{1,\ell}, \dots, \alpha_{M,\ell})$ of the $\ell$-th SSYT. -/
noncomputable def ssytWeightMatrix {M : ℕ} (r : Fin M → ℕ) : Fin (ssytCard r) → Fin M → ℕ :=
  fun l m ↦ (ssytEnum r l).weight m

/-- Evaluation of `ssytWeightMatrix`. -/
theorem ssytWeightMatrix_apply {M : ℕ} (r : Fin M → ℕ) (l : Fin (ssytCard r)) (m : Fin M) :
    ssytWeightMatrix r l m = (ssytEnum r l).weight m := by
  rfl

/-- Evaluating the Schur polynomial `diagramSchurPoly M R (arrayShape r)` at `z : Fin M → R`
sums `∏ m, z m ^ ssytWeightMatrix r l m` over `l : Fin (ssytCard r)`. -/
theorem eval_diagramSchurPoly_eq_sum_ssytWeightMatrix {R : Type*} [CommRing R] {M : ℕ}
    (r : Fin M → ℕ) (z : Fin M → R) :
    MvPolynomial.eval z (TauCeti.diagramSchurPoly M R (arrayShape r)) =
      ∑ l : Fin (ssytCard r), ∏ m : Fin M, z m ^ ssytWeightMatrix r l m := by
  rw [TauCeti.eval_diagramSchurPoly]
  refine Equiv.sum_comp (ssytEnum r) (fun T : TauCeti.BoundedSSYT M (arrayShape r) ↦
    ∏ m : Fin M, z m ^ T.weight m) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun m _ ↦ rfl

/-! ### 4. Normalized minimal vanishing sum angles and the MIP formulation -/

/-- Canonical phase angle in $[0, 2\pi)$ of a complex number $z$ on the unit circle. -/
noncomputable def mvsAngle (z : ℂ) : ℝ :=
  let a := Complex.arg z
  if 0 ≤ a then a else a + 2 * Real.pi

/-- Definitional unfolding of `mvsAngle`. -/
theorem mvsAngle_def (z : ℂ) :
    mvsAngle z = if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi := by
  rfl

/-- Every `mvsAngle z` lies in $[0, 2\pi)$. -/
theorem mvsAngle_mem_Ico (z : ℂ) : mvsAngle z ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [mvsAngle_def]
  have hgt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
  have hle : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
  split_ifs with h0
  · exact ⟨h0, lt_of_le_of_lt hle (by linarith [Real.pi_pos])⟩
  · exact ⟨by linarith [Real.pi_pos], by linarith⟩

/-- For any unit-modulus complex number `z` (`‖z‖ = 1`), `Complex.exp (Complex.I * mvsAngle z) = z`.
-/
theorem cexp_I_mul_mvsAngle {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * ↑(mvsAngle z)) = z := by
  have hnorm_arg := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at hnorm_arg
  rw [mvsAngle_def]
  split_ifs with h0
  · rw [mul_comm Complex.I _, hnorm_arg]
  · rw [Complex.ofReal_add, Complex.ofReal_mul, mul_add, Complex.exp_add]
    have h2pi : Complex.exp (Complex.I * (↑(2 : ℝ) * ↑Real.pi)) = 1 := by
      have : Complex.I * (↑(2 : ℝ) * ↑Real.pi) = ↑(2 * Real.pi) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_mul_I]
      simp [Complex.cos_two_pi, Complex.sin_two_pi]
    rw [mul_comm Complex.I _, hnorm_arg]
    simpa [Complex.ofReal_ofNat] using congrArg (z * ·) h2pi

/-- Block-size list $\mathbf{P}$ for partitions of $N$ into parts from $[N] \setminus \{1, 4\}$,
containing $\lfloor N / p \rfloor$ copies of each $p \in [N] \setminus \{1, 4\}$
(`sec:MIPFormulation`). -/
def mipBlockSizes (N : ℕ) : List ℕ :=
  ((List.range (N + 1)).filter (fun p ↦ p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 4)).flatMap
    (fun p ↦ List.replicate (N / p) p)

/-- Definitional unfolding of `mipBlockSizes`. -/
theorem mipBlockSizes_def (N : ℕ) :
    mipBlockSizes N =
      ((List.range (N + 1)).filter (fun p ↦ p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 4)).flatMap
        (fun p ↦ List.replicate (N / p) p) := by
  rfl

/-- Exact membership criterion for `mipBlockSizes N`. -/
theorem mem_mipBlockSizes_iff {N p : ℕ} :
    p ∈ mipBlockSizes N ↔ 2 ≤ p ∧ p ≤ N ∧ p ≠ 4 := by
  simp only [mipBlockSizes_def, List.mem_flatMap, List.mem_filter, List.mem_range,
    decide_eq_true_eq, List.mem_replicate]
  constructor
  · rintro ⟨q, ⟨hq_lt, hq0, hq1, hq4⟩, _, rfl⟩
    refine ⟨by omega, by omega, hq4⟩
  · rintro ⟨hp2, hpN, hp4⟩
    refine ⟨p, ⟨by omega, by omega, by omega, hp4⟩, ?_, rfl⟩
    exact (Nat.div_pos hpN (by omega)).ne'

private lemma count_flatMap_replicate (N p : ℕ) :
    ∀ L : List ℕ, L.Nodup → p ∈ L →
      (L.flatMap (fun q ↦ List.replicate (N / q) q)).count p = N / p
  | [], _, hmem => by simp at hmem
  | hd :: tl, hnodup, hmem => by
    rw [List.nodup_cons] at hnodup
    rw [List.flatMap_cons, List.count_append]
    rcases List.mem_cons.mp hmem with rfl | hmem_tl
    · rw [List.count_replicate_self]
      have hzero : (tl.flatMap (fun q ↦ List.replicate (N / q) q)).count p = 0 := by
        rw [List.count_eq_zero, List.mem_flatMap]
        rintro ⟨q, hq_mem, hq_rep⟩
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hq_rep
        exact hnodup.1 hq_mem
      rw [hzero, add_zero]
    · have hrep0 : (List.replicate (N / hd) hd).count p = 0 := by
        rw [List.count_eq_zero]
        intro hp_rep
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hp_rep
        exact hnodup.1 hmem_tl
      rw [hrep0, zero_add]
      exact count_flatMap_replicate N p tl hnodup.2 hmem_tl

/-- Multiplicity of `p` in `mipBlockSizes N`. -/
theorem count_mipBlockSizes {N p : ℕ} (hp2 : 2 ≤ p) (hpN : p ≤ N) (hp4 : p ≠ 4) :
    (mipBlockSizes N).count p = N / p := by
  rw [mipBlockSizes_def]
  refine count_flatMap_replicate N p _ (List.nodup_range.filter _) ?_
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

/-- A feasible point `(b, q, x, z, v, w, Φ, σ)` of the unordered MIP constraints `(9a)`–`(9i)`
and unnumbered variable-domain constraints for SSYT weight matrix `α : Fin N → Fin M → ℕ` and
baseline `d : ℝ` (`(9)`, `eq:FeasibilityProblem`). -/
structure AmbiguityMIPSolution {M N : ℕ} (α : Fin N → Fin M → ℕ) (d : ℝ) where
  /-- Binary block selection `q^{(i)}_t ∈ {0, 1}`. -/
  q : (i : Fin (mipBlockSizes N).length) →
    Complex.normalizedMinimalVanishingSums ((mipBlockSizes N)[i]) → ℕ
  /-- Binary assignment `b^{(i)}_{t,k,ℓ} ∈ {0, 1}` of `k`-th root of block `(i, t)` to `σ_ℓ`. -/
  b : (i : Fin (mipBlockSizes N).length) →
    Complex.normalizedMinimalVanishingSums ((mipBlockSizes N)[i]) →
    Fin ((mipBlockSizes N)[i]) → Fin N → ℕ
  /-- Integer wrap variables `x_ℓ ∈ ℤ` in `(9i)`. -/
  x : Fin N → ℤ
  /-- Binary wrap variables `z_ℓ ∈ {0, 1}` in `(9f)`. -/
  z : Fin N → ℕ
  /-- Rotation angles `v^{(i)}_t ∈ [0, 2π)` for selected minimal vanishing sums. -/
  v : (i : Fin (mipBlockSizes N).length) →
    Complex.normalizedMinimalVanishingSums ((mipBlockSizes N)[i]) → ℝ
  /-- Linearized product variables `w^{(i)}_{t,k,ℓ} = v^{(i)}_t b^{(i)}_{t,k,ℓ} ∈ [0, 2π)`. -/
  w : (i : Fin (mipBlockSizes N).length) →
    Complex.normalizedMinimalVanishingSums ((mipBlockSizes N)[i]) →
    Fin ((mipBlockSizes N)[i]) → Fin N → ℝ
  /-- Electrical angles `Φ_m ∈ [-π d, π d]`. -/
  Φ : Fin M → ℝ
  /-- Exponent angles `σ_ℓ ∈ [0, 2π)` modulo `2π`. -/
  σ : Fin N → ℝ
  /-- Variable-domain binary condition on `q`. -/
  q_bin : ∀ i t, q i t = 0 ∨ q i t = 1
  /-- Variable-domain binary condition on `b`. -/
  b_bin : ∀ i t k l, b i t k l = 0 ∨ b i t k l = 1
  /-- Variable-domain binary condition on `z`. -/
  z_bin : ∀ l, z l = 0 ∨ z l = 1
  /-- Variable-domain bounds on `v`. -/
  v_mem : ∀ i t, v i t ∈ Set.Ico 0 (2 * Real.pi)
  /-- Variable-domain bounds on `w`. -/
  w_mem : ∀ i t k l, w i t k l ∈ Set.Ico 0 (2 * Real.pi)
  /-- Variable-domain bounds on `Φ`. -/
  Φ_mem : ∀ m, Φ m ∈ Set.Icc (-Real.pi * d) (Real.pi * d)
  /-- Variable-domain bounds on `σ`. -/
  σ_mem : ∀ l, σ l ∈ Set.Ico 0 (2 * Real.pi)
  /-- Constraint `(9a)`: selected partition sizes sum to `N`. -/
  partition_sum :
    ∑ i : Fin (mipBlockSizes N).length, ((mipBlockSizes N)[i]) * ∑ t, q i t = N
  /-- Constraint `(9b)`: at most one minimal vanishing sum selected per slot `i`. -/
  partition_le_one : ∀ i, ∑ t, q i t ≤ 1
  /-- Constraint `(9c)`: coupling `b^{(i)}_{t,k,ℓ} ≤ q^{(i)}_t`. -/
  couple_bq : ∀ i t k l, b i t k l ≤ q i t
  /-- Constraint `(9d)`: each `σ_ℓ` receives exactly one assigned root. -/
  choose_roots_sum : ∀ l : Fin N, ∑ i, ∑ t, ∑ k, b i t k l = 1
  /-- Constraint `(9e)`: each root `(i, t, k)` is assigned to at most one `σ_ℓ`. -/
  choose_roots_le_one : ∀ i t k, ∑ l : Fin N, b i t k l ≤ 1
  /-- Constraint `(9f)`: rotated phase relation for `σ_ℓ`. -/
  assign_roots_eq : ∀ l : Fin N,
    (∑ i : Fin (mipBlockSizes N).length,
      ∑ t : Complex.normalizedMinimalVanishingSums ((mipBlockSizes N)[i]),
      ∑ k : Fin ((mipBlockSizes N)[i]),
        (w i t k l + (b i t k l : ℝ) * mvsAngle ((t.1 k : ℂˣ) : ℂ))) -
      2 * Real.pi * (z l : ℝ) = σ l
  /-- Constraint `(9g)`: `w^{(i)}_{t,k,ℓ} ≤ 2π b^{(i)}_{t,k,ℓ}`. -/
  assign_roots_upper : ∀ i t k l, w i t k l ≤ (b i t k l : ℝ) * (2 * Real.pi)
  /-- Constraint `(9h)`: Big-M McCormick linearization `w^{(i)}_{t,k,ℓ} = v^{(i)}_t` when
  `b^{(i)}_{t,k,ℓ} = 1`. -/
  assign_roots_linear : ∀ i t k l,
    2 * Real.pi * (-1 + (b i t k l : ℝ)) + w i t k l ≤ v i t ∧
      v i t ≤ 2 * Real.pi * (1 - (b i t k l : ℝ)) + w i t k l
  /-- Constraint `(9i)`: Young tableaux modulo-`2π` congruence for `σ_ℓ`. -/
  young_tableaux_eq : ∀ l : Fin N,
    (∑ m : Fin M, (α l m : ℝ) * Φ m) - 2 * Real.pi * (x l : ℝ) = σ l

namespace AmbiguityMIPSolution

/-- Constraint `(9j)` (`eq:UniquePhi`): first electrical angle fixed at $-\pi d$ and strictly
increasing ordering $-\pi d = \Phi_1 < \Phi_2 < \cdots < \Phi_M \le \pi d$. -/
def HasUniquePhi {M N : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution α d) : Prop :=
  (∀ hM : 0 < M, X.Φ ⟨0, hM⟩ = -Real.pi * d) ∧ StrictMono X.Φ

/-- Definitional unfolding of `HasUniquePhi`. -/
theorem hasUniquePhi_def {M N : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution α d) :
    X.HasUniquePhi = ((∀ hM : 0 < M, X.Φ ⟨0, hM⟩ = -Real.pi * d) ∧ StrictMono X.Φ) := by
  rfl

/-- Characterization equivalence for `HasUniquePhi`. -/
@[simp]
theorem hasUniquePhi_iff {M N : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution α d) :
    X.HasUniquePhi ↔ (∀ hM : 0 < M, X.Φ ⟨0, hM⟩ = -Real.pi * d) ∧ StrictMono X.Φ := by
  rfl

/-- Constraint `(9k)` (`eq:Boundx`): tight integer bounds on `x_ℓ` under `HasUniquePhi`. -/
def HasBoundX {M N : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution α d) : Prop :=
  ∀ (hM : 0 < M) (l : Fin N),
    -(1 / 2 : ℝ) * d * (∑ m : Fin M, (α l m : ℝ)) - 1 ≤ (X.x l : ℝ) ∧
      (X.x l : ℝ) ≤
        (1 / 2 : ℝ) * d *
          ((∑ m ∈ Finset.univ.erase ⟨0, hM⟩, (α l m : ℝ)) - (α l ⟨0, hM⟩ : ℝ))

/-- Definitional unfolding of `HasBoundX`. -/
theorem hasBoundX_def {M N : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution α d) :
    X.HasBoundX =
      (∀ (hM : 0 < M) (l : Fin N),
        -(1 / 2 : ℝ) * d * (∑ m : Fin M, (α l m : ℝ)) - 1 ≤ (X.x l : ℝ) ∧
          (X.x l : ℝ) ≤
            (1 / 2 : ℝ) * d *
              ((∑ m ∈ Finset.univ.erase ⟨0, hM⟩, (α l m : ℝ)) - (α l ⟨0, hM⟩ : ℝ))) := by
  rfl

/-- Characterization equivalence for `HasBoundX`. -/
@[simp]
theorem hasBoundX_iff {M N : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution α d) :
    X.HasBoundX ↔
      ∀ (hM : 0 < M) (l : Fin N),
        -(1 / 2 : ℝ) * d * (∑ m : Fin M, (α l m : ℝ)) - 1 ≤ (X.x l : ℝ) ∧
          (X.x l : ℝ) ≤
            (1 / 2 : ℝ) * d *
              ((∑ m ∈ Finset.univ.erase ⟨0, hM⟩, (α l m : ℝ)) - (α l ⟨0, hM⟩ : ℝ)) := by
  rfl

/-- Full feasibility for MIP `(9)` (`eq:FeasibilityProblem`, `(9a)`–`(9k)` and variable-domain
constraints). -/
def IsFull {M N : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution α d) : Prop :=
  X.HasUniquePhi ∧ X.HasBoundX

/-- Definitional unfolding of `IsFull`. -/
theorem isFull_def {M N : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution α d) :
    X.IsFull = (X.HasUniquePhi ∧ X.HasBoundX) := by
  rfl

/-- Characterization equivalence for `IsFull`. -/
@[simp]
theorem isFull_iff {M N : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ}
    (X : AmbiguityMIPSolution α d) :
    X.IsFull ↔ X.HasUniquePhi ∧ X.HasBoundX := by
  rfl

/-- Reindex an `AmbiguityMIPSolution` along an SSYT-index bijection `e : Fin N ≃ Fin N'`,
preserving `q`, `v`, and `Φ` verbatim. -/
def reindex {M N N' : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ} (hN : N = N')
    (e : Fin N ≃ Fin N') (X : AmbiguityMIPSolution α d) :
    AmbiguityMIPSolution (α ∘ e.symm) d := by
  subst hN
  exact
    { q := X.q
      b := fun i t k l' ↦ X.b i t k (e.symm l')
      x := X.x ∘ e.symm
      z := X.z ∘ e.symm
      v := X.v
      w := fun i t k l' ↦ X.w i t k (e.symm l')
      Φ := X.Φ
      σ := X.σ ∘ e.symm
      q_bin := X.q_bin
      b_bin := fun i t k l' ↦ X.b_bin i t k (e.symm l')
      z_bin := fun l' ↦ X.z_bin (e.symm l')
      v_mem := X.v_mem
      w_mem := fun i t k l' ↦ X.w_mem i t k (e.symm l')
      Φ_mem := X.Φ_mem
      σ_mem := fun l' ↦ X.σ_mem (e.symm l')
      partition_sum := X.partition_sum
      partition_le_one := X.partition_le_one
      couple_bq := fun i t k l' ↦ X.couple_bq i t k (e.symm l')
      choose_roots_sum := fun l' ↦ X.choose_roots_sum (e.symm l')
      choose_roots_le_one := fun i t k ↦ by
        simpa only [Equiv.sum_comp] using X.choose_roots_le_one i t k
      assign_roots_eq := fun l' ↦ X.assign_roots_eq (e.symm l')
      assign_roots_upper := fun i t k l' ↦ X.assign_roots_upper i t k (e.symm l')
      assign_roots_linear := fun i t k l' ↦ X.assign_roots_linear i t k (e.symm l')
      young_tableaux_eq := fun l' ↦ X.young_tableaux_eq (e.symm l') }

/-- Reindexing along `e : Fin N ≃ Fin N'` preserves the electrical-angle vector `Φ`. -/
@[simp]
theorem reindex_Φ {M N N' : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ} (hN : N = N')
    (e : Fin N ≃ Fin N') (X : AmbiguityMIPSolution α d) :
    (X.reindex hN e).Φ = X.Φ := by
  subst hN
  rfl

/-- Reindexing preserves `HasUniquePhi`. -/
theorem reindex_hasUniquePhi {M N N' : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ} (hN : N = N')
    (e : Fin N ≃ Fin N') (X : AmbiguityMIPSolution α d) (h : X.HasUniquePhi) :
    (X.reindex hN e).HasUniquePhi := by
  subst hN
  exact h

/-- Reindexing preserves `HasBoundX`. -/
theorem reindex_hasBoundX {M N N' : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ} (hN : N = N')
    (e : Fin N ≃ Fin N') (X : AmbiguityMIPSolution α d) (h : X.HasBoundX) :
    (X.reindex hN e).HasBoundX := by
  subst hN
  intro hM l'
  exact h hM (e.symm l')

/-- Reindexing preserves full feasibility `IsFull`. -/
theorem reindex_isFull {M N N' : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ} (hN : N = N')
    (e : Fin N ≃ Fin N') (X : AmbiguityMIPSolution α d) (h : X.IsFull) :
    (X.reindex hN e).IsFull :=
  ⟨X.reindex_hasUniquePhi hN e h.1, X.reindex_hasBoundX hN e h.2⟩

/-- Transport an `AmbiguityMIPSolution` across a matrix equality `hα : α = α'`. -/
def castWeight {M N : ℕ} {α α' : Fin N → Fin M → ℕ} {d : ℝ} (hα : α = α')
    (X : AmbiguityMIPSolution α d) : AmbiguityMIPSolution α' d := by
  subst hα
  exact X

/-- `castWeight` preserves `Φ`. -/
@[simp]
theorem castWeight_Φ {M N : ℕ} {α α' : Fin N → Fin M → ℕ} {d : ℝ} (hα : α = α')
    (X : AmbiguityMIPSolution α d) :
    (X.castWeight hα).Φ = X.Φ := by
  subst hα
  rfl

/-- `castWeight` preserves `IsFull`. -/
theorem castWeight_isFull {M N : ℕ} {α α' : Fin N → Fin M → ℕ} {d : ℝ} (hα : α = α')
    (X : AmbiguityMIPSolution α d) (h : X.IsFull) :
    (X.castWeight hα).IsFull := by
  subst hα
  exact h

end AmbiguityMIPSolution

/-- Convenience predicate: electrical-angle vector `Φ : Fin M → ℝ` is realized by a full feasible
solution of the MIP `(9)` (`(9a)`–`(9k)` and variable-domain constraints) for linear array
`r : Fin M → ℕ` and baseline `d`. -/
def MIPFeasible {M : ℕ} (r : Fin M → ℕ) (d : ℝ) (Φ : Fin M → ℝ) : Prop :=
  ∃ X : AmbiguityMIPSolution (ssytWeightMatrix r) d, X.IsFull ∧ X.Φ = Φ

/-- Definitional unfolding of `MIPFeasible`. -/
theorem mipFeasible_def {M : ℕ} (r : Fin M → ℕ) (d : ℝ) (Φ : Fin M → ℝ) :
    MIPFeasible r d Φ =
      (∃ X : AmbiguityMIPSolution (ssytWeightMatrix r) d, X.IsFull ∧ X.Φ = Φ) := by
  rfl

/-- Characterization equivalence for `MIPFeasible`. -/
@[simp]
theorem mipFeasible_iff {M : ℕ} (r : Fin M → ℕ) (d : ℝ) (Φ : Fin M → ℝ) :
    MIPFeasible r d Φ ↔
      ∃ X : AmbiguityMIPSolution (ssytWeightMatrix r) d, X.IsFull ∧ X.Φ = Φ := by
  rfl

/-- Transfer any `AmbiguityMIPSolution α d` along a weight-preserving equivalence
`e : Fin N ≃ TauCeti.BoundedSSYT M (arrayShape r)` to `AmbiguityMIPSolution (ssytWeightMatrix r) d`.
-/
theorem exists_full_mip_of_equiv {M N : ℕ} {α : Fin N → Fin M → ℕ} {d : ℝ} (r : Fin M → ℕ)
    (e : Fin N ≃ TauCeti.BoundedSSYT M (arrayShape r))
    (he : ∀ l m, α l m = (e l).weight m)
    (X : AmbiguityMIPSolution α d) (hfull : X.IsFull) :
    MIPFeasible r d X.Φ := by
  have hN : N = ssytCard r := by
    rw [ssytCard_def, ← Fintype.card_fin N]
    exact Fintype.card_congr e
  let eFin : Fin N ≃ Fin (ssytCard r) := e.trans (ssytEnum r).symm
  have hα : α ∘ eFin.symm = ssytWeightMatrix r := by
    funext l m
    simp only [Function.comp_apply, eFin, Equiv.symm_trans_apply, Equiv.symm_symm,
      ssytWeightMatrix_apply, he]
    rw [e.apply_symm_apply]
  refine ⟨((X.reindex hN eFin).castWeight hα), ?_, ?_⟩
  · exact AmbiguityMIPSolution.castWeight_isFull hα _ (X.reindex_isFull hN eFin hfull)
  · simp

end Papers.arxiv_2110_10756
