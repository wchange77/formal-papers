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

public import Papers.arxiv_2109_03349.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!
# Outlier-Robust Geometric Perception Examples and Polynomial Expressibility

This module formalizes the six outlier-robust geometric perception problems, their basic closed
semialgebraic domains, polynomial expressibility, truncated least squares (TLS) polynomial
optimization models, and Archimedeanness properties from Heng Yang and Luca Carlone
(`arXiv:2109.03349v1`), verified under standard Lean axioms:
1. Semialgebraic building blocks (`\label{sec:app-proof-polynomial-express}`,
   `\eqref{eq:2Drotationparam}`, `\eqref{eq:3Drotationunit}`–`\eqref{eq:3Drotationrighthand}`):
   `SO(2)` parametrization, `SO(3)` 9-variable column vectorization with 15-constraint quadratic
   characterization and 12-constraint sufficiency, Euclidean balls, and 3D camera FOV cones.
2. Six outlier-robust perception formulations (`\label{ex:singlerotation}`–`\label{ex:category}`):
   single and multiple rotation averaging (2D/3D), 3D point cloud registration, 3D mesh
   registration, absolute camera pose estimation, and category-level pose and shape estimation.
3. Polynomial expressibility, exact quadratic degrees, TLS optimal-value bridges, and
   Archimedeanness.
-/

public section
namespace Papers.arxiv_2109_03349
open Optimization.SumOfSquares MvPolynomial
open scoped Matrix

/-! ### Internal Degree, Bridge, and Archimedeanness Helpers -/

private theorem eval_add_sub_deg1 {σ : Type*} {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 1)
    (x₀ v : σ → ℝ) : eval (x₀ + v) p + eval (x₀ - v) p = 2 * eval x₀ p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : (m.sum fun _ e ↦ e) ≤ 1 := (le_totalDegree hm).trans hp
  rw [Finsupp.sum] at hdeg
  by_cases hm0 : m = 0
  · subst hm0; simp only [monomial_zero', eval_C]; ring
  · obtain ⟨k, hmk⟩ : ∃ k, m k ≠ 0 := by by_contra h; push Not at h; exact hm0 (Finsupp.ext h)
    have h1 := Finset.add_sum_erase m.support (fun j ↦ m j) (Finsupp.mem_support_iff.mpr hmk)
    have hme : m = Finsupp.single k 1 := by
      ext j; by_cases hjk : j = k
      · subst hjk; simp [show m j = 1 by omega]
      · simp only [Finsupp.single_apply]; split_ifs with hkj
        · exact (hjk hkj.symm).elim
        · by_contra hj0
          have := Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hjk, Finsupp.mem_support_iff.mpr hj0⟩); omega
    have hev (y : σ → ℝ) : eval y (monomial (Finsupp.single k 1)
        (p.coeff (Finsupp.single k 1))) = p.coeff (Finsupp.single k 1) * y k := by
      rw [eval_monomial, Finsupp.prod_single_index (by simp), pow_one]
    rw [hme, hev, hev, hev]; simp only [Pi.add_apply, Pi.sub_apply]; ring

private theorem deg_eq_two {σ : Type*} {p : MvPolynomial σ ℝ} (hle : p.totalDegree ≤ 2)
    {v : σ → ℝ} (hne : eval v p + eval (-v) p ≠ 2 * eval (fun _ ↦ 0) p) :
    p.totalDegree = 2 := by
  by_contra h
  have heq := eval_add_sub_deg1 (by omega : p.totalDegree ≤ 1) 0 v
  rw [zero_add, zero_sub] at heq; exact hne heq

private theorem deg_eq_two_nn {σ : Type*} {p : MvPolynomial σ ℝ} (hle : p.totalDegree ≤ 2)
    (hz : eval (fun _ ↦ 0) p = 0) (hnn : ∀ z, 0 ≤ eval z p) {y : σ → ℝ} (hpos : 0 < eval y p) :
    p.totalDegree = 2 := deg_eq_two hle (v := y) (by linarith [hnn (-y)])

private theorem deg_sq {σ : Type*} {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 1) :
    (p ^ 2).totalDegree ≤ 2 := (totalDegree_pow p 2).trans (by omega)
private theorem deg_add {σ : Type*} {p q : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (totalDegree_add p q).trans (max_le hp hq)
private theorem deg_sub {σ : Type*} {p q : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p - q).totalDegree ≤ d :=
  (totalDegree_sub p q).trans (max_le hp hq)
private theorem deg_C {σ : Type*} (c : ℝ) (d : ℕ) : (C c : MvPolynomial σ ℝ).totalDegree ≤ d :=
  (totalDegree_C c).trans_le (Nat.zero_le _)
private theorem deg_C_mul {σ : Type*} (c : ℝ) {p : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) : (C c * p).totalDegree ≤ d :=
  (totalDegree_mul _ _).trans (by simp [hp])
private theorem deg_ren {σ τ : Type*} (f : σ → τ) {p : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) : (rename f p).totalDegree ≤ d :=
  (totalDegree_rename_le f p).trans hp
private theorem deg_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact deg_add (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (by grind))
private theorem unit_norm_sq {v : Fin 3 → ℝ} (hv : ‖WithLp.toLp 2 v‖ = 1) :
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 ↦ ℝ) (WithLp.toLp 2 v)).symm
  rw [hv, one_pow] at h; simpa [Fin.sum_univ_three] using h

private theorem archimedean_of_bound {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (hvar : ∀ a : Fin d, ∃ (B : ℝ) (q : ℕ) (emb : Fin q → Fin d) (b₀ : Fin q), emb b₀ = a ∧
      (C B - ∑ b : Fin q, X (emb b) ^ 2) ∈
        Set.range T.eqConstraint ∪ Set.range T.ineqConstraint) :
    T.toSemialgebraicPOP.IsArchimedean := by
  rw [SemialgebraicPOP.isArchimedean_iff, SemialgebraicPOP.popQuadraticModule_def,
    AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq]
  let G : Set (MvPolynomial (Fin d ⊕ Fin N) ℝ) :=
    Set.range T.toSemialgebraicPOP.ineqCon ∪ Set.range T.toSemialgebraicPOP.eqCon ∪
      Set.range (fun i ↦ -T.toSemialgebraicPOP.eqCon i)
  have hQM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
  refine ⟨hQM, fun v ↦ ?_⟩; rcases v with a | i
  · obtain ⟨B, q, emb, b₀, hb₀, hmem⟩ := hvar a; let K : ℕ := Nat.ceil B; refine ⟨K, ?_⟩
    have hsq : C (Real.sqrt ((K : ℝ) - B)) ^ 2 = (K : MvPolynomial (Fin d ⊕ Fin N) ℝ) - C B := by
      rw [← map_pow, Real.sq_sqrt (sub_nonneg.mpr (Nat.le_ceil B)), map_sub, map_natCast]
    have hgen : rename Sum.inl (C B - ∑ b : Fin q, X (emb b) ^ 2) ∈
        AddSubmonoid.quadraticModuleClosure G := by
      apply AddSubmonoid.subset_quadraticModuleClosure
      rcases hmem with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inl (Or.inr ⟨Sum.inl i, by simp [hi]⟩)
      · exact Or.inl (Or.inl ⟨j, by simp [hj]⟩)
    have htot := add_mem (add_mem hgen (hQM.sq_mem (C (Real.sqrt ((K : ℝ) - B)))))
      (sum_mem fun b (_ : b ∈ Finset.univ.erase b₀) ↦ hQM.sq_mem (X (Sum.inl (emb b))))
    convert htot using 1; rw [hsq, map_sub, rename_C, map_sum]; simp only [map_pow, rename_X]
    rw [← Finset.add_sum_erase Finset.univ
      (fun b : Fin q ↦ (X (Sum.inl (emb b)) : MvPolynomial (Fin d ⊕ Fin N) ℝ) ^ 2)
      (Finset.mem_univ b₀), hb₀]; ring
  · refine ⟨1, ?_⟩
    have hgen : -T.toSemialgebraicPOP.eqCon (Sum.inr i) ∈
        AddSubmonoid.quadraticModuleClosure G := by
      apply AddSubmonoid.subset_quadraticModuleClosure
      exact Or.inr ⟨Sum.inr i, rfl⟩
    convert hgen using 1; simp [sub_eq_add_neg, add_comm]

private theorem tls_bridge {d N lh lg : ℕ} {Z : Type*} (R : RobustEstProblem d N Z)
    (P : PolyTLSProblem d N lh lg) (hdom : R.domain = P.domain) (hbeta : R.beta = P.beta)
    (hres : ∀ k x, (R.residual x (R.meas k)) ^ 2 = eval x (P.resSq k))
    (hreg : ∀ x, R.regularizer x = eval x P.reg) (hreg_le : P.reg.totalDegree ≤ 2)
    (hdeg : ∀ k : Fin N, (P.resSq k).totalDegree = 2)
    (heq : ∀ i : Fin lh, (P.eqConstraint i).totalDegree ≤ 2)
    (hineq : ∀ j : Fin lg, (P.ineqConstraint j).totalDegree ≤ 2)
    (harch : P.toSemialgebraicPOP.IsArchimedean) :
    R.domain = P.domain ∧ IsPolyExpressibleRobust R ∧
      R.optVal tlsCost = P.toSemialgebraicPOP.popInf ∧ P.IsQuadraticConstrained ∧
      (∀ k : Fin N, (P.resSq k).totalDegree = 2) ∧ P.toSemialgebraicPOP.IsArchimedean := by
  refine ⟨hdom, isPolyExpressibleRobust_iff.mpr ⟨fun i ↦ ⟨P.resSq i, hres i⟩, ⟨P.reg, hreg⟩,
    lh, lg, P.eqConstraint, P.ineqConstraint, hdom.trans P.domain_def⟩, ?_,
    PolyTLSProblem.isQuadraticConstrained_iff.mpr ⟨fun k ↦ (hdeg k).le, hreg_le, heq, hineq⟩,
    hdeg, harch⟩
  rw [R.optVal_def, P.popInf_toSemialgebraicPOP_eq.2, hdom]; congr 1; ext v
  simp only [Set.mem_image]
  refine ⟨fun ⟨x, hx, hxv⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hxv⟩ ↦ ⟨x, hx, ?_⟩⟩ <;>
    (rw [← hxv, R.objective_apply]; congr 1; simp only [tlsCost_apply, hres, hbeta, hreg])

/-! ### Semialgebraic Building Blocks: 2D Rotations, 3D Rotations, Balls, and FOV Cones -/

/-- Squared Frobenius distance `∑ i, ∑ j, (A i j - B i j) ^ 2` between matrices. -/
def matFrobSq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j - B i j) ^ 2
@[simp, grind =] theorem matFrobSq_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matFrobSq A B = ∑ i : Fin m, ∑ j : Fin n, (A i j - B i j) ^ 2 := by rfl
private theorem matFrobSq_pos {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ} (i : Fin m) (j : Fin n)
    (h : A i j ≠ B i j) : 0 < matFrobSq A B := by
  rw [matFrobSq_apply]; exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    ((Finset.single_le_sum (f := fun c ↦ (A i c - B i c) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun r ↦ ∑ c, (A r c - B r c) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)))

/-- Parametrization matrix `[[r_0, -r_1], [r_1, r_0]]` for 2D rotations from `r : Fin 2 → ℝ`. -/
def so2ParamMatrix (r : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![r 0, -r 1], ![r 1, r 0]]
theorem so2ParamMatrix_def :
    so2ParamMatrix = fun r : Fin 2 → ℝ ↦ Matrix.of ![![r 0, -r 1], ![r 1, r 0]] := by rfl
@[simp, grind =] theorem so2ParamMatrix_zero_zero (r : Fin 2 → ℝ) :
    so2ParamMatrix r 0 0 = r 0 := by rfl
@[simp, grind =] theorem so2ParamMatrix_zero_one (r : Fin 2 → ℝ) :
    so2ParamMatrix r 0 1 = -r 1 := by rfl
@[simp, grind =] theorem so2ParamMatrix_one_zero (r : Fin 2 → ℝ) :
    so2ParamMatrix r 1 0 = r 1 := by rfl
@[simp, grind =] theorem so2ParamMatrix_one_one (r : Fin 2 → ℝ) :
    so2ParamMatrix r 1 1 = r 0 := by rfl
private noncomputable def so2EntryPoly : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℝ :=
  Matrix.of ![![X 0, -X 1], ![X 1, X 0]]
private theorem eval_so2EntryPoly (r : Fin 2 → ℝ) (i j : Fin 2) :
    eval r (so2EntryPoly i j) = so2ParamMatrix r i j := by
  fin_cases i <;> fin_cases j <;> simp [so2EntryPoly]
private theorem deg_so2EntryPoly (i j : Fin 2) : (so2EntryPoly i j).totalDegree ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [so2EntryPoly]

/-- Unit-circle quadratic polynomial `1 - (X_0^2 + X_1^2)` cutting out `SO(2)`. -/
noncomputable def so2EqPoly : MvPolynomial (Fin 2) ℝ := 1 - (X 0 ^ 2 + X 1 ^ 2)
theorem so2EqPoly_def : so2EqPoly = 1 - (X 0 ^ 2 + X 1 ^ 2) := by rfl
@[simp, grind =] theorem eval_so2EqPoly (r : Fin 2 → ℝ) :
    eval r so2EqPoly = 1 - (r 0 ^ 2 + r 1 ^ 2) := by simp [so2EqPoly_def]
theorem totalDegree_so2EqPoly : so2EqPoly.totalDegree = 2 := by
  have hle : so2EqPoly.totalDegree ≤ 2 := by
    rw [so2EqPoly_def]
    exact deg_sub (by simp) (deg_add (deg_sq (by simp)) (deg_sq (by simp)))
  refine deg_eq_two hle (v := ![1, 0]) ?_
  simp only [eval_so2EqPoly]; simp
theorem so2ParamMatrix_mem_specialOrthogonalGroup_iff {r : Fin 2 → ℝ} :
    so2ParamMatrix r ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ↔ eval r so2EqPoly = 0 := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff, eval_so2EqPoly]
  simp only [so2ParamMatrix_zero_zero, so2ParamMatrix_zero_one, so2ParamMatrix_one_zero,
    so2ParamMatrix_one_one, neg_sq, true_and]; constructor <;> intro h <;> linarith
theorem mem_specialOrthogonalGroup_fin_two_iff_exists_so2ParamMatrix
    {R : Matrix (Fin 2) (Fin 2) ℝ} :
    Function.Injective so2ParamMatrix ∧ (R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ↔
      R = so2ParamMatrix ![R 0 0, R 1 0] ∧ R 0 0 ^ 2 + R 1 0 ^ 2 = 1) := by
  refine ⟨fun r₁ r₂ h ↦ ?_, ?_⟩
  · ext i; fin_cases i <;>
      [exact congr_fun (congr_fun h 0) 0; exact congr_fun (congr_fun h 1) 0]
  · rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    refine ⟨fun ⟨h00, h01, hsq⟩ ↦ ⟨?_, by rw [h01, neg_sq] at hsq; exact hsq⟩, fun ⟨hR, hsq⟩ ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [so2ParamMatrix_def, h00, h01]
    · have h01 : R 0 1 = -R 1 0 := by simpa using congr_fun (congr_fun hR 0) 1
      have h11 : R 0 0 = R 1 1 := by simpa using (congr_fun (congr_fun hR 1) 1).symm
      exact ⟨h11, h01, by rw [h01, neg_sq]; exact hsq⟩

/-- Squared Frobenius chordal residual polynomial `‖so2ParamMatrix r - Rt‖_F^2` on `ℝ²`. -/
noncomputable def so2ChordalSqPoly (Rt : Matrix (Fin 2) (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  (X 0 - C (Rt 0 0)) ^ 2 + (-X 1 - C (Rt 0 1)) ^ 2 + (X 1 - C (Rt 1 0)) ^ 2 +
    (X 0 - C (Rt 1 1)) ^ 2
theorem so2ChordalSqPoly_def (Rt : Matrix (Fin 2) (Fin 2) ℝ) : so2ChordalSqPoly Rt =
    (X 0 - C (Rt 0 0)) ^ 2 + (-X 1 - C (Rt 0 1)) ^ 2 + (X 1 - C (Rt 1 0)) ^ 2 +
      (X 0 - C (Rt 1 1)) ^ 2 := by rfl
@[simp, grind =] theorem eval_so2ChordalSqPoly (Rt : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → ℝ) :
    eval r (so2ChordalSqPoly Rt) = matFrobSq (so2ParamMatrix r) Rt := by
  simp [so2ChordalSqPoly_def, Fin.sum_univ_two]; ring
theorem totalDegree_so2ChordalSqPoly (Rt : Matrix (Fin 2) (Fin 2) ℝ) :
    (so2ChordalSqPoly Rt).totalDegree = 2 := by
  have hle : (so2ChordalSqPoly Rt).totalDegree ≤ 2 := by
    rw [so2ChordalSqPoly_def]; refine deg_add (deg_add (deg_add ?_ ?_) ?_) ?_ <;>
      exact deg_sq (deg_sub (by simp) (deg_C _ 1))
  refine deg_eq_two hle (v := ![1, 0]) ?_
  simp only [eval_so2ChordalSqPoly, matFrobSq_apply, Fin.sum_univ_two]; simp; linarith

/-- Column-major index `3 * c + i` in `Fin 9` for row `i : Fin 3` and column `c : Fin 3`. -/
def so3ColIdx (c i : Fin 3) : Fin 9 := ⟨3 * c.1 + i.1, by omega⟩
theorem so3ColIdx_def (c i : Fin 3) : so3ColIdx c i = ⟨3 * c.1 + i.1, by omega⟩ := by rfl
/-- Column-major linear equivalence `Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] (Fin 9 → ℝ)`. -/
def so3VecEquiv : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] (Fin 9 → ℝ) where
  toFun R k := R ⟨k.1 % 3, by omega⟩ ⟨k.1 / 3, by omega⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun r := Matrix.of fun i c ↦ r (so3ColIdx c i)
  left_inv R := by
    ext i c; simp only [Matrix.of_apply, so3ColIdx_def]
    congr 1 <;> ext <;> dsimp only <;> omega
  right_inv r := by
    ext k; simp only [Matrix.of_apply, so3ColIdx_def]; congr 1; ext; dsimp only; omega
@[simp, grind =] theorem so3VecEquiv_symm_apply (r : Fin 9 → ℝ) (i c : Fin 3) :
    so3VecEquiv.symm r i c = r (so3ColIdx c i) := by rfl
@[simp, grind =] theorem so3VecEquiv_so3ColIdx (R : Matrix (Fin 3) (Fin 3) ℝ) (c i : Fin 3) :
    so3VecEquiv R (so3ColIdx c i) = R i c := by
  change R ⟨(3 * c.1 + i.1) % 3, _⟩ ⟨(3 * c.1 + i.1) / 3, _⟩ = R i c
  congr 1 <;> ext <;> dsimp only <;> omega
private noncomputable def so3ColVar (c : Fin 3) : Fin 3 → MvPolynomial (Fin 9) ℝ :=
  fun i ↦ X (so3ColIdx c i)
/-- The `15` quadratic equality polynomials in `9` variables cutting out `SO(3)`: unit column
norms (`0..2`), cyclic column inner products (`3..5`), and right-hand cross products (`6..14`). -/
noncomputable def so3EqPoly (k : Fin 15) : MvPolynomial (Fin 9) ℝ :=
  if h : k.1 < 3 then 1 - ∑ i : Fin 3, so3ColVar ⟨k.1, h⟩ i ^ 2
  else if h2 : k.1 < 6 then
    let c : Fin 3 := ⟨k.1 - 3, by omega⟩; ∑ i : Fin 3, so3ColVar c i * so3ColVar (c + 1) i
  else
    let c : Fin 3 := ⟨(k.1 - 6) / 3, by omega⟩
    (crossProduct (so3ColVar c) (so3ColVar (c + 1)) - so3ColVar (c + 2)) ⟨(k.1 - 6) % 3, by omega⟩
theorem so3EqPoly_unit (c : Fin 3) :
    so3EqPoly ⟨c.1, by omega⟩ = 1 - ∑ i : Fin 3, X (so3ColIdx c i) ^ 2 := by
  simp [so3EqPoly, c.isLt, so3ColVar]
@[simp, grind =] theorem eval_so3EqPoly_unit (c : Fin 3) (r : Fin 9 → ℝ) :
    eval r (so3EqPoly ⟨c.1, by omega⟩) = 1 - ∑ i : Fin 3, r (so3ColIdx c i) ^ 2 := by
  rw [so3EqPoly_unit]; simp
private theorem so3EqPoly_orth (c : Fin 3) :
    so3EqPoly ⟨3 + c.1, by omega⟩ = ∑ i : Fin 3, so3ColVar c i * so3ColVar (c + 1) i := by
  have h1 : ¬ (3 + c.1 < 3) := by omega
  have h2 : 3 + c.1 < 6 := by omega
  simp only [so3EqPoly, h1, ↓reduceDIte, h2, Nat.add_sub_cancel_left, Fin.eta]
private theorem so3EqPoly_rh (c i : Fin 3) : so3EqPoly ⟨6 + (3 * c.1 + i.1), by omega⟩ =
    (crossProduct (so3ColVar c) (so3ColVar (c + 1)) - so3ColVar (c + 2)) i := by
  have h1 : ¬ (6 + (3 * c.1 + i.1) < 3) := by omega
  have h2 : ¬ (6 + (3 * c.1 + i.1) < 6) := by omega
  have hd : (3 * c.1 + i.1) / 3 = c.1 := by omega
  have hm : (3 * c.1 + i.1) % 3 = i.1 := by omega
  simp [so3EqPoly, h1, h2, hd, hm]

theorem totalDegree_so3EqPoly (k : Fin 15) : (so3EqPoly k).totalDegree = 2 := by
  have hmul (a b : Fin 9) : ((X a : MvPolynomial (Fin 9) ℝ) * X b).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by simp)
  by_cases h1 : k.1 < 3
  · rw [show k = ⟨(⟨k.1, h1⟩ : Fin 3).1, by omega⟩ from Fin.ext rfl, so3EqPoly_unit]
    refine deg_eq_two (deg_sub (by simp) (deg_sum _ _ 2 fun _ _ ↦ deg_sq (by simp)))
      (v := fun j ↦ if j = so3ColIdx ⟨k.1, h1⟩ 0 then 1 else 0) ?_
    have hk : ∀ c : Fin 3, eval (fun j ↦ if j = so3ColIdx c 0 then (1 : ℝ) else 0)
        (1 - ∑ i, (X (so3ColIdx c i) : MvPolynomial (Fin 9) ℝ) ^ 2) +
        eval (-fun j ↦ if j = so3ColIdx c 0 then (1 : ℝ) else 0)
        (1 - ∑ i, (X (so3ColIdx c i) : MvPolynomial (Fin 9) ℝ) ^ 2) ≠
        2 * eval (fun _ ↦ (0 : ℝ)) (1 - ∑ i, (X (so3ColIdx c i) : MvPolynomial (Fin 9) ℝ) ^ 2) :=
      fun c ↦ by fin_cases c <;> simp [Fin.sum_univ_three, so3ColIdx_def]
    exact hk ⟨k.1, h1⟩
  · by_cases h2 : k.1 < 6
    · rw [show k = ⟨3 + (⟨k.1 - 3, by omega⟩ : Fin 3).1, by omega⟩ from
        Fin.ext (by dsimp only; omega), so3EqPoly_orth]
      refine deg_eq_two (deg_sum _ _ 2 fun _ _ ↦ hmul _ _) (v := fun j ↦
        if j = so3ColIdx ⟨k.1 - 3, by omega⟩ 0 ∨ j = so3ColIdx (⟨k.1 - 3, by omega⟩ + 1) 0
        then 1 else 0) ?_
      have hc : ∀ c : Fin 3,
          eval (fun j ↦ if j = so3ColIdx c 0 ∨ j = so3ColIdx (c + 1) 0 then 1 else 0)
            (∑ i, so3ColVar c i * so3ColVar (c + 1) i) +
          eval (-fun j ↦ if j = so3ColIdx c 0 ∨ j = so3ColIdx (c + 1) 0 then 1 else 0)
            (∑ i, so3ColVar c i * so3ColVar (c + 1) i) ≠
          2 * eval (fun _ ↦ 0) (∑ i, so3ColVar c i * so3ColVar (c + 1) i) := fun c ↦ by
        fin_cases c <;> simp [so3ColVar, Fin.sum_univ_three, so3ColIdx_def]
      exact hc ⟨k.1 - 3, by omega⟩
    · rw [show k = ⟨6 + (3 * (⟨(k.1 - 6) / 3, by omega⟩ : Fin 3).1 +
          (⟨(k.1 - 6) % 3, by omega⟩ : Fin 3).1), by omega⟩ from Fin.ext (by dsimp only; omega),
        so3EqPoly_rh]
      have hrh : ∀ c i : Fin 3, ((crossProduct (so3ColVar c) (so3ColVar (c + 1)) -
          so3ColVar (c + 2)) i).totalDegree = 2 := fun c i ↦ by
        have hle' : ((crossProduct (so3ColVar c) (so3ColVar (c + 1)) -
            so3ColVar (c + 2)) i).totalDegree ≤ 2 := by
          fin_cases i <;> exact deg_sub (deg_sub (hmul _ _) (hmul _ _)) (by simp [so3ColVar])
        refine deg_eq_two hle' (v := fun j ↦
          if j = so3ColIdx c (i + 1) ∨ j = so3ColIdx (c + 1) (i + 2) then 1 else 0) ?_
        fin_cases c <;> fin_cases i <;> simp [cross_apply, so3ColVar, so3ColIdx_def]
      exact hrh ⟨(k.1 - 6) / 3, by omega⟩ ⟨(k.1 - 6) % 3, by omega⟩

theorem mem_specialOrthogonalGroup_of_so3EqPoly_unit_and_rightHand
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hunit : ∀ c : Fin 3, eval (so3VecEquiv R) (so3EqPoly ⟨c.1, by omega⟩) = 0)
    (hrh : ∀ m : Fin 9, eval (so3VecEquiv R) (so3EqPoly ⟨6 + m.1, by omega⟩) = 0) :
    R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let col (c : Fin 3) : Fin 3 → ℝ := fun i ↦ R i c
  have hcr (c : Fin 3) : crossProduct (col c) (col (c + 1)) = col (c + 2) := by
    ext i; have h := hrh ⟨3 * c.1 + i.1, by omega⟩; rw [so3EqPoly_rh c i] at h
    fin_cases i <;> (simp [cross_apply, so3ColVar, col] at h ⊢; linarith)
  have hnorm (c : Fin 3) : col c ⬝ᵥ col c = 1 := by
    have h := hunit c; simp only [eval_so3EqPoly_unit, so3VecEquiv_so3ColIdx, sub_eq_zero] at h
    simpa [dotProduct, sq, col] using h.symm
  have ho (c : Fin 3) : col c ⬝ᵥ col (c + 1) = 0 := by
    have hc := hcr (c + 2)
    have h1 : c + 2 + 1 = c := by fin_cases c <;> decide
    have h2 : c + 2 + 2 = c + 1 := by fin_cases c <;> decide
    rw [h1, h2] at hc; rw [← hc]; exact dot_cross_self (col (c + 2)) (col c)
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext a b; change col a ⬝ᵥ col b = if a = b then 1 else 0
    have ho01 : col 0 ⬝ᵥ col 1 = 0 := by simpa using ho 0
    have ho12 : col 1 ⬝ᵥ col 2 = 0 := by simpa using ho 1
    have ho20 : col 2 ⬝ᵥ col 0 = 0 := by simpa using ho 2
    have ho10 : col 1 ⬝ᵥ col 0 = 0 := by rw [dotProduct_comm]; exact ho01
    have ho21 : col 2 ⬝ᵥ col 1 = 0 := by rw [dotProduct_comm]; exact ho12
    have ho02 : col 0 ⬝ᵥ col 2 = 0 := by rw [dotProduct_comm]; exact ho20
    fin_cases a <;> fin_cases b <;> simp [hnorm, ho01, ho12, ho20, ho10, ho21, ho02]
  · have hRT : Rᵀ = ![col 0, col 1, col 2] := by ext a i; fin_cases a <;> rfl
    have hc1 : crossProduct (col 1) (col 2) = col 0 := by simpa using hcr 1
    rw [← Matrix.det_transpose, hRT, ← triple_product_eq_det, hc1, hnorm 0]

theorem mem_specialOrthogonalGroup_iff_eval_so3EqPoly {R : Matrix (Fin 3) (Fin 3) ℝ} :
    R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ↔
      ∀ k : Fin 15, eval (so3VecEquiv R) (so3EqPoly k) = 0 := by
  refine ⟨fun hR ↦ ?_, fun hall ↦ mem_specialOrthogonalGroup_of_so3EqPoly_unit_and_rightHand
    (fun c ↦ hall ⟨c.1, by omega⟩) (fun m ↦ hall ⟨6 + m.1, by omega⟩)⟩
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hR
  let col (c : Fin 3) : Fin 3 → ℝ := fun i ↦ R i c
  have hcol (a b : Fin 3) : col a ⬝ᵥ col b = if a = b then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, col] using
      congr_fun (congr_fun hR.1 a) b
  have hu (c : Fin 3) : col c ⬝ᵥ col c = 1 := by simpa using hcol c c
  have htriple : col 0 ⬝ᵥ crossProduct (col 1) (col 2) = 1 := by
    have hRT : Rᵀ = ![col 0, col 1, col 2] := by ext a i; fin_cases a <;> rfl
    rw [triple_product_eq_det, ← hRT, Matrix.det_transpose, hR.2]
  have hcross {u v w : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
      (huv : u ⬝ᵥ v = 0) (ht : w ⬝ᵥ crossProduct u v = 1) : crossProduct u v = w := by
    have hcc : crossProduct u v ⬝ᵥ crossProduct u v = 1 := by
      rw [cross_dot_cross, hu, hv, huv]; ring
    have hd : (crossProduct u v - w) ⬝ᵥ (crossProduct u v - w) = 0 := by
      have : (crossProduct u v - w) ⬝ᵥ (crossProduct u v - w) =
          crossProduct u v ⬝ᵥ crossProduct u v - 2 * (w ⬝ᵥ crossProduct u v) + w ⬝ᵥ w := by
        simp [dotProduct, Fin.sum_univ_three]; ring
      rw [this, hcc, ht, hw]; ring
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at hd
    ext i; fin_cases i <;> simp only [Fin.reduceFinMk] <;> nlinarith
  have hc12 := hcross (hu 1) (hu 2) (hu 0) (hcol 1 2) htriple
  have hc20 := hcross (hu 2) (hu 0) (hu 1) (hcol 2 0)
    (by rw [← triple_product_permutation (col 0) (col 1) (col 2)]; exact htriple)
  have hc01 := hcross (hu 0) (hu 1) (hu 2) (hcol 0 1)
    (by rw [← triple_product_permutation (col 1) (col 2) (col 0),
      ← triple_product_permutation (col 0) (col 1) (col 2)]; exact htriple)
  have hcr (c : Fin 3) : crossProduct (col c) (col (c + 1)) = col (c + 2) := by
    fin_cases c <;> assumption
  intro k; by_cases h1 : k.1 < 3
  · rw [show k = ⟨(⟨k.1, h1⟩ : Fin 3).1, by omega⟩ from Fin.ext rfl, eval_so3EqPoly_unit]
    simpa [sub_eq_zero, dotProduct, sq, col] using (hu ⟨k.1, h1⟩).symm
  · by_cases h2 : k.1 < 6
    · rw [show k = ⟨3 + (⟨k.1 - 3, by omega⟩ : Fin 3).1, by omega⟩ from
        Fin.ext (by dsimp only; omega), so3EqPoly_orth]
      have ho : ∀ c : Fin 3, col c ⬝ᵥ col (c + 1) = 0 := fun c ↦ by
        fin_cases c <;> simp [hcol 0 1, hcol 1 2, hcol 2 0]
      simpa [so3ColVar, dotProduct, col] using ho ⟨k.1 - 3, by omega⟩
    · rw [show k = ⟨6 + (3 * (⟨(k.1 - 6) / 3, by omega⟩ : Fin 3).1 +
          (⟨(k.1 - 6) % 3, by omega⟩ : Fin 3).1), by omega⟩ from Fin.ext (by dsimp only; omega),
        so3EqPoly_rh]
      have hev : ∀ c i : Fin 3, eval (so3VecEquiv R)
          ((crossProduct (so3ColVar c) (so3ColVar (c + 1)) - so3ColVar (c + 2)) i) = 0 := by
        intro c i; have hi := sub_eq_zero.mpr (congr_fun (hcr c) i)
        fin_cases i <;> simpa [cross_apply, so3ColVar, col] using hi
      exact hev ⟨(k.1 - 6) / 3, by omega⟩ ⟨(k.1 - 6) % 3, by omega⟩

/-- Squared Frobenius chordal residual polynomial `‖so3VecEquiv.symm r - Rt‖_F^2` on `ℝ⁹`. -/
noncomputable def so3ChordalSqPoly (Rt : Matrix (Fin 3) (Fin 3) ℝ) : MvPolynomial (Fin 9) ℝ :=
  ∑ i : Fin 3, ∑ c : Fin 3, (X (so3ColIdx c i) - C (Rt i c)) ^ 2
theorem so3ChordalSqPoly_def (Rt : Matrix (Fin 3) (Fin 3) ℝ) : so3ChordalSqPoly Rt =
    ∑ i : Fin 3, ∑ c : Fin 3, (X (so3ColIdx c i) - C (Rt i c)) ^ 2 := by rfl
@[simp, grind =] theorem eval_so3ChordalSqPoly (Rt : Matrix (Fin 3) (Fin 3) ℝ)
    (r : Fin 9 → ℝ) :
    eval r (so3ChordalSqPoly Rt) = matFrobSq (so3VecEquiv.symm r) Rt := by
  simp [so3ChordalSqPoly_def]
theorem totalDegree_so3ChordalSqPoly (Rt : Matrix (Fin 3) (Fin 3) ℝ) :
    (so3ChordalSqPoly Rt).totalDegree = 2 := by
  have hle : (so3ChordalSqPoly Rt).totalDegree ≤ 2 := by
    rw [so3ChordalSqPoly_def]; exact deg_sum _ _ 2 fun _ _ ↦ deg_sum _ _ 2 fun _ _ ↦
      deg_sq (deg_sub (by simp) (deg_C _ 1))
  refine deg_eq_two hle (v := so3VecEquiv 1) ?_
  have hneg : so3VecEquiv.symm (-so3VecEquiv 1) = (-1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [map_neg, LinearEquiv.symm_apply_apply]
  have hzero : so3VecEquiv.symm (fun _ ↦ 0) = (0 : Matrix (Fin 3) (Fin 3) ℝ) := map_zero _
  simp only [eval_so3ChordalSqPoly, matFrobSq_apply, LinearEquiv.symm_apply_apply, hneg, hzero]
  simp [Fin.sum_univ_three]; linarith

/-- Quadratic polynomial `T^2 - ∑ i, X_i^2` cutting out the closed Euclidean ball in `ℝ^q`. -/
noncomputable def ballPoly {q : ℕ} (T : ℝ) : MvPolynomial (Fin q) ℝ :=
  C (T ^ 2) - ∑ i : Fin q, X i ^ 2
theorem ballPoly_def {q : ℕ} (T : ℝ) :
    ballPoly (q := q) T = C (T ^ 2) - ∑ i : Fin q, X i ^ 2 := by rfl
@[simp, grind =] theorem eval_ballPoly {q : ℕ} (T : ℝ) (t : Fin q → ℝ) :
    eval t (ballPoly T) = T ^ 2 - ∑ i : Fin q, t i ^ 2 := by simp [ballPoly_def]
theorem totalDegree_ballPoly {q : ℕ} (T : ℝ) :
    (ballPoly (q := q) T).totalDegree ≤ 2 ∧ (0 < q → (ballPoly (q := q) T).totalDegree = 2) := by
  have hle : (ballPoly (q := q) T).totalDegree ≤ 2 := by
    rw [ballPoly_def]; exact deg_sub (deg_C _ 2) (deg_sum _ _ 2 fun _ _ ↦ deg_sq (by simp))
  refine ⟨hle, fun hq ↦ deg_eq_two hle (v := fun _ ↦ 1) ?_⟩
  simp only [eval_ballPoly, Pi.neg_apply, one_pow, neg_one_sq, ne_eq, zero_pow two_ne_zero,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, mul_zero]
  linarith [show (0 : ℝ) < q from Nat.cast_pos.mpr hq]
theorem euclideanBall_eq_basicClosed_ballPoly {q : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    {t : Fin q → ℝ | ‖WithLp.toLp 2 t‖ ≤ T} = {t : Fin q → ℝ | 0 ≤ eval t (ballPoly T)} := by
  ext t; simp only [Set.mem_ofPred, eval_ballPoly, sub_nonneg, PiLp.norm_eq_of_L2,
    Real.norm_eq_abs, sq_abs]; exact Real.sqrt_le_left hT

/-- 3D camera field-of-view (FOV) cone `{t ∈ ℝ³ | √(t_0^2 + t_1^2) ≤ tan(α / 2) * t_2}`. -/
def fovConeSet (α : ℝ) : Set (Fin 3 → ℝ) :=
  {t | Real.sqrt (t 0 ^ 2 + t 1 ^ 2) ≤ Real.tan (α / 2) * t 2}
theorem fovConeSet_def (α : ℝ) :
    fovConeSet α = {t | Real.sqrt (t 0 ^ 2 + t 1 ^ 2) ≤ Real.tan (α / 2) * t 2} := by rfl
@[simp, grind =] theorem mem_fovConeSet_iff {α : ℝ} {t : Fin 3 → ℝ} :
    t ∈ fovConeSet α ↔ Real.sqrt (t 0 ^ 2 + t 1 ^ 2) ≤ Real.tan (α / 2) * t 2 := by rfl

/-- The two inequality polynomials cutting out `fovConeSet α` for `α ∈ (0, π)`. -/
noncomputable def fovConePoly (α : ℝ) (j : Fin 2) : MvPolynomial (Fin 3) ℝ :=
  match j with | ⟨0, _⟩ => C (Real.tan (α / 2) ^ 2) * X 2 ^ 2 - X 0 ^ 2 - X 1 ^ 2 | ⟨1, _⟩ => X 2
@[simp, grind =] theorem eval_fovConePoly_zero (α : ℝ) (t : Fin 3 → ℝ) :
    eval t (fovConePoly α 0) =
      Real.tan (α / 2) ^ 2 * t 2 ^ 2 - t 0 ^ 2 - t 1 ^ 2 := by simp [fovConePoly]
@[simp, grind =] theorem eval_fovConePoly_one (α : ℝ) (t : Fin 3 → ℝ) :
    eval t (fovConePoly α 1) = t 2 := by simp [fovConePoly]
theorem totalDegree_fovConePoly (α : ℝ) : (fovConePoly α 0).totalDegree = 2 ∧
    (fovConePoly α 1).totalDegree = 1 ∧ ∀ j : Fin 2, (fovConePoly α j).totalDegree ≤ 2 := by
  have h0 : (fovConePoly α 0).totalDegree = 2 := by
    refine deg_eq_two (deg_sub (deg_sub (deg_C_mul _ (deg_sq (by simp))) (deg_sq (by simp)))
      (deg_sq (by simp))) (v := ![1, 0, 0]) ?_; simp only [eval_fovConePoly_zero]; simp
  have h1 : (fovConePoly α 1).totalDegree = 1 := totalDegree_X 2
  exact ⟨h0, h1, fun j ↦ match j with | ⟨0, _⟩ => h0.le | ⟨1, _⟩ => h1.le.trans (by omega)⟩
theorem fovConeSet_eq_basicClosed_fovConePoly {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    fovConeSet α = {t : Fin 3 → ℝ | ∀ j : Fin 2, 0 ≤ eval t (fovConePoly α j)} := by
  have htan : 0 < Real.tan (α / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hα.1]) (by linarith [hα.2])
  ext t; simp only [mem_fovConeSet_iff, Set.mem_ofPred, Fin.forall_fin_two, eval_fovConePoly_zero,
    eval_fovConePoly_one]
  refine ⟨fun h ↦ ?_, fun ⟨hsq, ht2⟩ ↦ ?_⟩
  · have hnn : 0 ≤ Real.tan (α / 2) * t 2 := (Real.sqrt_nonneg _).trans h
    exact ⟨by nlinarith [(Real.sqrt_le_left hnn).mp h], nonneg_of_mul_nonneg_right hnn htan⟩
  · rw [Real.sqrt_le_left (mul_nonneg htan.le ht2)]; nlinarith

/-! ### Single Rotation Averaging -/

section SingleRotAvg
variable {N : ℕ}

/-- 2D single rotation averaging over `SO(2)` with Frobenius chordal residuals. -/
noncomputable def singleRotAvg2D (meas : Fin N → Matrix (Fin 2) (Fin 2) ℝ) (beta : Fin N → ℝ) :
    RobustEstProblem 2 N (Matrix (Fin 2) (Fin 2) ℝ) :=
  { domain := {r | so2ParamMatrix r ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ}, meas := meas
    residual := fun r Rt ↦ Real.sqrt (matFrobSq (so2ParamMatrix r) Rt)
    beta := beta, regularizer := fun _ ↦ 0 }
theorem singleRotAvg2D_def (meas : Fin N → Matrix (Fin 2) (Fin 2) ℝ) (beta : Fin N → ℝ) :
    singleRotAvg2D meas beta =
      { domain := {r | so2ParamMatrix r ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ}, meas := meas
        residual := fun r Rt ↦ Real.sqrt (matFrobSq (so2ParamMatrix r) Rt)
        beta := beta, regularizer := fun _ ↦ 0 } := by rfl
/-- Polynomial TLS model for 2D single rotation averaging. -/
noncomputable def singleRotAvg2DTLS (meas : Fin N → Matrix (Fin 2) (Fin 2) ℝ) (beta : Fin N → ℝ) :
    PolyTLSProblem 2 N 1 0 :=
  { resSq := fun k ↦ so2ChordalSqPoly (meas k), beta := beta, reg := 0
    eqConstraint := fun _ ↦ so2EqPoly, ineqConstraint := Fin.elim0 }
theorem singleRotAvg2DTLS_def (meas : Fin N → Matrix (Fin 2) (Fin 2) ℝ) (beta : Fin N → ℝ) :
    singleRotAvg2DTLS meas beta =
      { resSq := fun k ↦ so2ChordalSqPoly (meas k), beta := beta, reg := 0
        eqConstraint := fun _ ↦ so2EqPoly, ineqConstraint := Fin.elim0 } := by rfl
theorem singleRotAvg2D_expressible_and_archimedean (meas : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (beta : Fin N → ℝ) :
    (singleRotAvg2D meas beta).domain = (singleRotAvg2DTLS meas beta).domain ∧
      IsPolyExpressibleRobust (singleRotAvg2D meas beta) ∧ (singleRotAvg2D meas beta).optVal
        tlsCost = (singleRotAvg2DTLS meas beta).toSemialgebraicPOP.popInf ∧
      (singleRotAvg2DTLS meas beta).IsQuadraticConstrained ∧
      (∀ k : Fin N, ((singleRotAvg2DTLS meas beta).resSq k).totalDegree = 2) ∧
      (singleRotAvg2DTLS meas beta).toSemialgebraicPOP.IsArchimedean :=
  tls_bridge _ _ (by ext r; simp [singleRotAvg2D_def, singleRotAvg2DTLS_def,
      PolyTLSProblem.mem_domain_iff, so2ParamMatrix_mem_specialOrthogonalGroup_iff]) rfl
    (fun k r ↦ by
      simp only [singleRotAvg2D_def, singleRotAvg2DTLS_def, eval_so2ChordalSqPoly, matFrobSq_apply]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (fun _ ↦ by simp [singleRotAvg2D_def, singleRotAvg2DTLS_def])
    (by simp [singleRotAvg2DTLS_def]) (fun k ↦ totalDegree_so2ChordalSqPoly (meas k))
    (fun _ ↦ totalDegree_so2EqPoly.le) (fun j ↦ Fin.elim0 j)
    (archimedean_of_bound _ fun a ↦ ⟨1, 2, id, a, rfl, Or.inl ⟨0, by
      simp [singleRotAvg2DTLS_def, so2EqPoly_def, Fin.sum_univ_two]⟩⟩)

/-- 3D single rotation averaging over `SO(3)` with Frobenius chordal residuals. -/
noncomputable def singleRotAvg3D (meas : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (beta : Fin N → ℝ) :
    RobustEstProblem 9 N (Matrix (Fin 3) (Fin 3) ℝ) :=
  { domain := {r | so3VecEquiv.symm r ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}, meas := meas
    residual := fun r Rt ↦ Real.sqrt (matFrobSq (so3VecEquiv.symm r) Rt)
    beta := beta, regularizer := fun _ ↦ 0 }
theorem singleRotAvg3D_def (meas : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (beta : Fin N → ℝ) :
    singleRotAvg3D meas beta =
      { domain := {r | so3VecEquiv.symm r ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}, meas := meas
        residual := fun r Rt ↦ Real.sqrt (matFrobSq (so3VecEquiv.symm r) Rt)
        beta := beta, regularizer := fun _ ↦ 0 } := by rfl
/-- Polynomial TLS model for 3D single rotation averaging. -/
noncomputable def singleRotAvg3DTLS (meas : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (beta : Fin N → ℝ) :
    PolyTLSProblem 9 N 15 0 :=
  { resSq := fun k ↦ so3ChordalSqPoly (meas k), beta := beta, reg := 0
    eqConstraint := so3EqPoly, ineqConstraint := Fin.elim0 }
theorem singleRotAvg3DTLS_def (meas : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (beta : Fin N → ℝ) :
    singleRotAvg3DTLS meas beta =
      { resSq := fun k ↦ so3ChordalSqPoly (meas k), beta := beta, reg := 0
        eqConstraint := so3EqPoly, ineqConstraint := Fin.elim0 } := by rfl
theorem singleRotAvg3D_expressible_and_archimedean (meas : Fin N → Matrix (Fin 3) (Fin 3) ℝ)
    (beta : Fin N → ℝ) :
    (singleRotAvg3D meas beta).domain = (singleRotAvg3DTLS meas beta).domain ∧
      IsPolyExpressibleRobust (singleRotAvg3D meas beta) ∧ (singleRotAvg3D meas beta).optVal
        tlsCost = (singleRotAvg3DTLS meas beta).toSemialgebraicPOP.popInf ∧
      (singleRotAvg3DTLS meas beta).IsQuadraticConstrained ∧
      (∀ k : Fin N, ((singleRotAvg3DTLS meas beta).resSq k).totalDegree = 2) ∧
      (singleRotAvg3DTLS meas beta).toSemialgebraicPOP.IsArchimedean :=
  tls_bridge _ _ (by ext r; simp [singleRotAvg3D_def, singleRotAvg3DTLS_def,
      PolyTLSProblem.mem_domain_iff, mem_specialOrthogonalGroup_iff_eval_so3EqPoly]) rfl
    (fun k r ↦ by
      simp only [singleRotAvg3D_def, singleRotAvg3DTLS_def, eval_so3ChordalSqPoly, matFrobSq_apply]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (fun _ ↦ by simp [singleRotAvg3D_def, singleRotAvg3DTLS_def])
    (by simp [singleRotAvg3DTLS_def]) (fun k ↦ totalDegree_so3ChordalSqPoly (meas k))
    (fun i ↦ (totalDegree_so3EqPoly i).le) (fun j ↦ Fin.elim0 j)
    (archimedean_of_bound _ fun a ↦ ⟨1, 3, so3ColIdx ⟨a.1 / 3, by omega⟩, ⟨a.1 % 3, by omega⟩,
      by ext; simp [so3ColIdx_def]; omega, Or.inl ⟨⟨a.1 / 3, by omega⟩, by
        simp [singleRotAvg3DTLS_def, so3EqPoly_unit (⟨a.1 / 3, by omega⟩ : Fin 3)]⟩⟩)
end SingleRotAvg

/-! ### Multiple Rotation Averaging over a Graph -/

private theorem mra_bridge {d n q lh M N : ℕ} (G : SimpleGraph (Fin n))
    (meas : Fin N → Fin n × Fin n × Matrix (Fin q) (Fin q) ℝ)
    (odom : Fin M → Fin n × Fin n × Matrix (Fin q) (Fin q) ℝ)
    (hG : ∀ k : Fin N, G.Adj (meas k).1 (meas k).2.1)
    (R : RobustEstProblem d N (Fin n × Fin n × Matrix (Fin q) (Fin q) ℝ))
    (P : PolyTLSProblem d N lh 0)
    (edgePoly : Fin n × Fin n × Matrix (Fin q) (Fin q) ℝ → MvPolynomial (Fin d) ℝ)
    (hdom : R.domain = P.domain) (hbeta : R.beta = P.beta)
    (hresP : P.resSq = fun k ↦ edgePoly (meas k)) (hregP : P.reg = ∑ r : Fin M, edgePoly (odom r))
    (hres : ∀ k x, (R.residual x (R.meas k)) ^ 2 = eval x (edgePoly (meas k)))
    (hreg : ∀ x, R.regularizer x = ∑ r : Fin M, eval x (edgePoly (odom r)))
    (hle : ∀ e, (edgePoly e).totalDegree ≤ 2) (hz : ∀ e, eval (fun _ ↦ 0) (edgePoly e) = 0)
    (hnn : ∀ z e, 0 ≤ eval z (edgePoly e))
    (hpos : ∀ {e : Fin n × Fin n × Matrix (Fin q) (Fin q) ℝ}, e.1 ≠ e.2.1 →
      ∃ y : Fin d → ℝ, 0 < eval y (edgePoly e))
    (heq : ∀ i : Fin lh, (P.eqConstraint i).totalDegree ≤ 2)
    (harch : P.toSemialgebraicPOP.IsArchimedean) :
    R.domain = P.domain ∧ IsPolyExpressibleRobust R ∧
      R.optVal tlsCost = P.toSemialgebraicPOP.popInf ∧ P.IsQuadraticConstrained ∧
      (∀ k : Fin N, (P.resSq k).totalDegree = 2) ∧
      ((∃ r : Fin M, G.Adj (odom r).1 (odom r).2.1) → P.reg.totalDegree = 2) ∧
      P.toSemialgebraicPOP.IsArchimedean := by
  have hreg_le : P.reg.totalDegree ≤ 2 := by rw [hregP]; exact deg_sum _ _ 2 fun r _ ↦ hle _
  have hdeg : ∀ k : Fin N, (P.resSq k).totalDegree = 2 := fun k ↦ by
    obtain ⟨y, hy⟩ := hpos (G.ne_of_adj (hG k))
    rw [hresP]; exact deg_eq_two_nn (hle _) (hz _) (fun z ↦ hnn z _) hy
  obtain ⟨_, hexp, hopt, hqc, _, _⟩ := tls_bridge R P hdom hbeta
    (fun k x ↦ by rw [hresP]; exact hres k x) (fun x ↦ by rw [hregP, map_sum]; exact hreg x)
    hreg_le hdeg heq (fun j ↦ Fin.elim0 j) harch
  refine ⟨hdom, hexp, hopt, hqc, hdeg, fun ⟨r₀, hr₀⟩ ↦ ?_, harch⟩
  obtain ⟨y, hy⟩ := hpos (G.ne_of_adj hr₀)
  refine deg_eq_two_nn hreg_le (by rw [hregP, map_sum]; simp only [hz, Finset.sum_const_zero])
    (fun z ↦ by rw [hregP, map_sum]; exact Finset.sum_nonneg fun r _ ↦ hnn z (odom r)) (y := y) ?_
  rw [hregP, map_sum]
  exact lt_of_lt_of_le hy (Finset.single_le_sum (fun r _ ↦ hnn y (odom r)) (Finset.mem_univ r₀))

/-- Variable index `2 * v + a` in `Fin (2 * n)` for vertex `v : Fin n` and entry `a : Fin 2`. -/
def mra2DVarIdx {n : ℕ} (v : Fin n) (a : Fin 2) : Fin (2 * n) := ⟨2 * v.1 + a.1, by omega⟩
theorem mra2DVarIdx_def {n : ℕ} (v : Fin n) (a : Fin 2) :
    mra2DVarIdx v a = ⟨2 * v.1 + a.1, by omega⟩ := by rfl
/-- 2D rotation matrix at vertex `v : Fin n` from `x : Fin (2 * n) → ℝ`. -/
def mra2DRot {n : ℕ} (x : Fin (2 * n) → ℝ) (v : Fin n) : Matrix (Fin 2) (Fin 2) ℝ :=
  so2ParamMatrix fun a ↦ x (mra2DVarIdx v a)
@[simp, grind =] theorem mra2DRot_apply {n : ℕ} (x : Fin (2 * n) → ℝ) (v : Fin n) :
    mra2DRot x v = so2ParamMatrix fun a ↦ x (mra2DVarIdx v a) := by rfl
/-- Squared Frobenius chordal residual polynomial `‖R_u * Rtilde - R_w‖_F^2` in 2D MRA. -/
noncomputable def mra2DEdgeSqPoly {n : ℕ} (e : Fin n × Fin n × Matrix (Fin 2) (Fin 2) ℝ) :
    MvPolynomial (Fin (2 * n)) ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ((∑ l : Fin 2, C (e.2.2 l j) *
    rename (mra2DVarIdx e.1) (so2EntryPoly i l)) -
      rename (mra2DVarIdx e.2.1) (so2EntryPoly i j)) ^ 2
@[simp, grind =] theorem eval_mra2DEdgeSqPoly {n : ℕ}
    (e : Fin n × Fin n × Matrix (Fin 2) (Fin 2) ℝ) (x : Fin (2 * n) → ℝ) :
    eval x (mra2DEdgeSqPoly e) = matFrobSq (mra2DRot x e.1 * e.2.2) (mra2DRot x e.2.1) := by
  simp only [mra2DEdgeSqPoly, matFrobSq_apply, map_sum, map_pow, map_sub, map_mul, eval_C,
    eval_rename, Function.comp_def, eval_so2EntryPoly, mra2DRot_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

section MRA2D
variable {n N M : ℕ} (meas : Fin N → Fin n × Fin n × Matrix (Fin 2) (Fin 2) ℝ)
  (beta : Fin N → ℝ) (odom : Fin M → Fin n × Fin n × Matrix (Fin 2) (Fin 2) ℝ)

/-- 2D multiple rotation averaging over `n` vertices with `N` relative measurements and `M`
outlier-free odometry regularization measurements. -/
noncomputable def multiRotAvg2D :
    RobustEstProblem (2 * n) N (Fin n × Fin n × Matrix (Fin 2) (Fin 2) ℝ) :=
  { domain := {x | ∀ v : Fin n, mra2DRot x v ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ}
    meas := meas
    residual := fun x e ↦ Real.sqrt (matFrobSq (mra2DRot x e.1 * e.2.2) (mra2DRot x e.2.1))
    beta := beta, regularizer := fun x ↦
      ∑ r : Fin M, matFrobSq (mra2DRot x (odom r).1 * (odom r).2.2) (mra2DRot x (odom r).2.1) }
theorem multiRotAvg2D_def : multiRotAvg2D meas beta odom =
    { domain := {x | ∀ v : Fin n, mra2DRot x v ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ}
      meas := meas
      residual := fun x e ↦ Real.sqrt (matFrobSq (mra2DRot x e.1 * e.2.2) (mra2DRot x e.2.1))
      beta := beta, regularizer := fun x ↦ ∑ r : Fin M,
        matFrobSq (mra2DRot x (odom r).1 * (odom r).2.2) (mra2DRot x (odom r).2.1) } := by rfl
/-- Polynomial TLS model for 2D multiple rotation averaging. -/
noncomputable def multiRotAvg2DTLS : PolyTLSProblem (2 * n) N n 0 :=
  { resSq := fun k ↦ mra2DEdgeSqPoly (meas k), beta := beta
    reg := ∑ r : Fin M, mra2DEdgeSqPoly (odom r)
    eqConstraint := fun v ↦ rename (mra2DVarIdx v) so2EqPoly, ineqConstraint := Fin.elim0 }
theorem multiRotAvg2DTLS_def : multiRotAvg2DTLS meas beta odom =
    { resSq := fun k ↦ mra2DEdgeSqPoly (meas k), beta := beta
      reg := ∑ r : Fin M, mra2DEdgeSqPoly (odom r)
      eqConstraint := fun v ↦ rename (mra2DVarIdx v) so2EqPoly
      ineqConstraint := Fin.elim0 } := by rfl
theorem multiRotAvg2D_expressible_and_archimedean (G : SimpleGraph (Fin n))
    (hG : ∀ k : Fin N, G.Adj (meas k).1 (meas k).2.1) :
    (multiRotAvg2D meas beta odom).domain = (multiRotAvg2DTLS meas beta odom).domain ∧
      IsPolyExpressibleRobust (multiRotAvg2D meas beta odom) ∧
      (multiRotAvg2D meas beta odom).optVal tlsCost =
        (multiRotAvg2DTLS meas beta odom).toSemialgebraicPOP.popInf ∧
      (multiRotAvg2DTLS meas beta odom).IsQuadraticConstrained ∧
      (∀ k : Fin N, ((multiRotAvg2DTLS meas beta odom).resSq k).totalDegree = 2) ∧
      ((∃ r : Fin M, G.Adj (odom r).1 (odom r).2.1) →
        (multiRotAvg2DTLS meas beta odom).reg.totalDegree = 2) ∧
      (multiRotAvg2DTLS meas beta odom).toSemialgebraicPOP.IsArchimedean := by
  refine mra_bridge G meas odom hG _ _ mra2DEdgeSqPoly (by ext x; simp [multiRotAvg2D_def,
      multiRotAvg2DTLS_def, PolyTLSProblem.mem_domain_iff,
      so2ParamMatrix_mem_specialOrthogonalGroup_iff, eval_rename, Function.comp_def])
    rfl rfl rfl (fun k x ↦ by
      simp only [multiRotAvg2D_def, eval_mra2DEdgeSqPoly, matFrobSq_apply]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (fun x ↦ by simp [multiRotAvg2D_def])
    (fun e ↦ deg_sum _ _ 2 fun i _ ↦ deg_sum _ _ 2 fun j _ ↦ deg_sq (deg_sub
      (deg_sum _ _ 1 fun l _ ↦ deg_C_mul _ (deg_ren _ (deg_so2EntryPoly i l)))
      (deg_ren _ (deg_so2EntryPoly i j))))
    (fun e ↦ by
      have h0 (v : Fin n) : mra2DRot (fun _ ↦ 0) v = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [eval_mra2DEdgeSqPoly, h0, h0]; simp)
    (fun z e ↦ by rw [eval_mra2DEdgeSqPoly, matFrobSq_apply]; positivity)
    (fun {e} hne ↦ ?_) (fun _ ↦ deg_ren _ totalDegree_so2EqPoly.le)
    (archimedean_of_bound _ fun a ↦ ⟨1, 2, mra2DVarIdx ⟨a.1 / 2, by omega⟩, ⟨a.1 % 2, by omega⟩,
      by ext; simp [mra2DVarIdx_def]; omega, Or.inl ⟨⟨a.1 / 2, by omega⟩, by
        simp [multiRotAvg2DTLS_def, so2EqPoly_def, Fin.sum_univ_two]⟩⟩)
  let y : Fin (2 * n) → ℝ := fun k ↦ if k = mra2DVarIdx e.2.1 0 then 1 else 0
  have hne0 (a : Fin 2) : mra2DVarIdx e.1 a ≠ mra2DVarIdx e.2.1 0 := fun h ↦
    hne (by ext; have := congr_arg Fin.val h; simp [mra2DVarIdx_def] at this; omega)
  have hu : mra2DRot y e.1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [y, hne0 0, hne0 1]
  exact ⟨y, by
    rw [eval_mra2DEdgeSqPoly, hu, zero_mul]
    exact matFrobSq_pos 0 0 (by simp [show mra2DRot y e.2.1 0 0 = 1 by simp [y]])⟩
end MRA2D

/-- Variable index `9 * v + a` in `Fin (9 * n)` for vertex `v : Fin n` and entry `a : Fin 9`. -/
def mra3DVarIdx {n : ℕ} (v : Fin n) (a : Fin 9) : Fin (9 * n) := ⟨9 * v.1 + a.1, by omega⟩
theorem mra3DVarIdx_def {n : ℕ} (v : Fin n) (a : Fin 9) :
    mra3DVarIdx v a = ⟨9 * v.1 + a.1, by omega⟩ := by rfl
/-- 3D rotation matrix at vertex `v : Fin n` from `x : Fin (9 * n) → ℝ`. -/
def mra3DRot {n : ℕ} (x : Fin (9 * n) → ℝ) (v : Fin n) : Matrix (Fin 3) (Fin 3) ℝ :=
  so3VecEquiv.symm fun a ↦ x (mra3DVarIdx v a)
@[simp, grind =] theorem mra3DRot_apply {n : ℕ} (x : Fin (9 * n) → ℝ) (v : Fin n) :
    mra3DRot x v = so3VecEquiv.symm fun a ↦ x (mra3DVarIdx v a) := by rfl
/-- Squared Frobenius chordal residual polynomial `‖R_u * Rtilde - R_w‖_F^2` in 3D MRA. -/
noncomputable def mra3DEdgeSqPoly {n : ℕ} (e : Fin n × Fin n × Matrix (Fin 3) (Fin 3) ℝ) :
    MvPolynomial (Fin (9 * n)) ℝ :=
  ∑ i : Fin 3, ∑ c : Fin 3, ((∑ l : Fin 3, C (e.2.2 l c) *
    X (mra3DVarIdx e.1 (so3ColIdx l i))) - X (mra3DVarIdx e.2.1 (so3ColIdx c i))) ^ 2
@[simp, grind =] theorem eval_mra3DEdgeSqPoly {n : ℕ}
    (e : Fin n × Fin n × Matrix (Fin 3) (Fin 3) ℝ) (x : Fin (9 * n) → ℝ) :
    eval x (mra3DEdgeSqPoly e) = matFrobSq (mra3DRot x e.1 * e.2.2) (mra3DRot x e.2.1) := by
  simp only [mra3DEdgeSqPoly, matFrobSq_apply, map_sum, map_pow, map_sub, map_mul, eval_C, eval_X,
    mra3DRot_apply, so3VecEquiv_symm_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

section MRA3D
variable {n N M : ℕ} (meas : Fin N → Fin n × Fin n × Matrix (Fin 3) (Fin 3) ℝ)
  (beta : Fin N → ℝ) (odom : Fin M → Fin n × Fin n × Matrix (Fin 3) (Fin 3) ℝ)

/-- 3D multiple rotation averaging over `n` vertices with `N` relative measurements and `M`
outlier-free odometry regularization measurements. -/
noncomputable def multiRotAvg3D :
    RobustEstProblem (9 * n) N (Fin n × Fin n × Matrix (Fin 3) (Fin 3) ℝ) :=
  { domain := {x | ∀ v : Fin n, mra3DRot x v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    meas := meas
    residual := fun x e ↦ Real.sqrt (matFrobSq (mra3DRot x e.1 * e.2.2) (mra3DRot x e.2.1))
    beta := beta, regularizer := fun x ↦
      ∑ r : Fin M, matFrobSq (mra3DRot x (odom r).1 * (odom r).2.2) (mra3DRot x (odom r).2.1) }
theorem multiRotAvg3D_def : multiRotAvg3D meas beta odom =
    { domain := {x | ∀ v : Fin n, mra3DRot x v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}
      meas := meas
      residual := fun x e ↦ Real.sqrt (matFrobSq (mra3DRot x e.1 * e.2.2) (mra3DRot x e.2.1))
      beta := beta, regularizer := fun x ↦ ∑ r : Fin M,
        matFrobSq (mra3DRot x (odom r).1 * (odom r).2.2) (mra3DRot x (odom r).2.1) } := by rfl
/-- Polynomial TLS model for 3D multiple rotation averaging. -/
noncomputable def multiRotAvg3DTLS : PolyTLSProblem (9 * n) N (15 * n) 0 :=
  { resSq := fun k ↦ mra3DEdgeSqPoly (meas k), beta := beta
    reg := ∑ r : Fin M, mra3DEdgeSqPoly (odom r)
    eqConstraint := fun idx ↦
      rename (mra3DVarIdx ⟨idx.1 / 15, by omega⟩) (so3EqPoly ⟨idx.1 % 15, by omega⟩)
    ineqConstraint := Fin.elim0 }
theorem multiRotAvg3DTLS_def : multiRotAvg3DTLS meas beta odom =
    { resSq := fun k ↦ mra3DEdgeSqPoly (meas k), beta := beta
      reg := ∑ r : Fin M, mra3DEdgeSqPoly (odom r)
      eqConstraint := fun idx ↦
        rename (mra3DVarIdx ⟨idx.1 / 15, by omega⟩) (so3EqPoly ⟨idx.1 % 15, by omega⟩)
      ineqConstraint := Fin.elim0 } := by rfl
theorem multiRotAvg3D_expressible_and_archimedean (G : SimpleGraph (Fin n))
    (hG : ∀ k : Fin N, G.Adj (meas k).1 (meas k).2.1) :
    (multiRotAvg3D meas beta odom).domain = (multiRotAvg3DTLS meas beta odom).domain ∧
      IsPolyExpressibleRobust (multiRotAvg3D meas beta odom) ∧
      (multiRotAvg3D meas beta odom).optVal tlsCost =
        (multiRotAvg3DTLS meas beta odom).toSemialgebraicPOP.popInf ∧
      (multiRotAvg3DTLS meas beta odom).IsQuadraticConstrained ∧
      (∀ k : Fin N, ((multiRotAvg3DTLS meas beta odom).resSq k).totalDegree = 2) ∧
      ((∃ r : Fin M, G.Adj (odom r).1 (odom r).2.1) →
        (multiRotAvg3DTLS meas beta odom).reg.totalDegree = 2) ∧
      (multiRotAvg3DTLS meas beta odom).toSemialgebraicPOP.IsArchimedean := by
  have hdom :
      (multiRotAvg3D meas beta odom).domain = (multiRotAvg3DTLS meas beta odom).domain := by
    ext x; simp only [multiRotAvg3D_def, multiRotAvg3DTLS_def, PolyTLSProblem.mem_domain_iff,
      Set.mem_ofPred, mra3DRot_apply, mem_specialOrthogonalGroup_iff_eval_so3EqPoly,
      LinearEquiv.apply_symm_apply, eval_rename, Function.comp_def, IsEmpty.forall_iff, and_true]
    refine ⟨fun h idx ↦ h ⟨idx.1 / 15, by omega⟩ ⟨idx.1 % 15, by omega⟩, fun h v k ↦ ?_⟩
    have hidx := h ⟨15 * v.1 + k.1, by omega⟩
    rwa [show (⟨(15 * v.1 + k.1) / 15, by omega⟩ : Fin n) = v by ext; dsimp only; omega,
      show (⟨(15 * v.1 + k.1) % 15, by omega⟩ : Fin 15) = k by ext; dsimp only; omega] at hidx
  refine mra_bridge G meas odom hG _ _ mra3DEdgeSqPoly hdom rfl rfl rfl
    (fun k x ↦ by
      simp only [multiRotAvg3D_def, eval_mra3DEdgeSqPoly, matFrobSq_apply]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (fun x ↦ by simp [multiRotAvg3D_def])
    (fun _ ↦ deg_sum _ _ 2 fun _ _ ↦ deg_sum _ _ 2 fun _ _ ↦
      deg_sq (deg_sub (deg_sum _ _ 1 fun _ _ ↦ deg_C_mul _ (by simp)) (by simp)))
    (fun e ↦ by
      have h0 (v : Fin n) : mra3DRot (fun _ ↦ 0) v = 0 := by ext i c; simp
      rw [eval_mra3DEdgeSqPoly, h0, h0]; simp)
    (fun z e ↦ by rw [eval_mra3DEdgeSqPoly, matFrobSq_apply]; positivity)
    (fun {e} hne ↦ ?_) (fun _ ↦ deg_ren _ (totalDegree_so3EqPoly _).le)
    (archimedean_of_bound _ fun a ↦
      ⟨1, 3, fun b ↦ mra3DVarIdx ⟨a.1 / 9, by omega⟩ (so3ColIdx ⟨(a.1 % 9) / 3, by omega⟩ b),
        ⟨(a.1 % 9) % 3, by omega⟩, by ext; simp [mra3DVarIdx_def, so3ColIdx_def]; omega,
        Or.inl ⟨⟨15 * (a.1 / 9) + (a.1 % 9) / 3, by omega⟩, by
          rw [multiRotAvg3DTLS_def]; dsimp only
          rw [show (⟨(15 * (a.1 / 9) + (a.1 % 9) / 3) / 15, by omega⟩ : Fin n) =
              ⟨a.1 / 9, by omega⟩ by ext; dsimp only; omega,
            show (⟨(15 * (a.1 / 9) + (a.1 % 9) / 3) % 15, by omega⟩ : Fin 15) =
              ⟨(⟨(a.1 % 9) / 3, by omega⟩ : Fin 3).1, by omega⟩ by ext; dsimp only; omega,
            so3EqPoly_unit]; simp⟩⟩)
  let y : Fin (9 * n) → ℝ := fun k ↦ if k = mra3DVarIdx e.2.1 (so3ColIdx 0 0) then 1 else 0
  have hne0 (a : Fin 9) : mra3DVarIdx e.1 a ≠ mra3DVarIdx e.2.1 (so3ColIdx 0 0) := fun h ↦
    hne (by ext; have := congr_arg Fin.val h; simp [mra3DVarIdx_def] at this; omega)
  have hu : mra3DRot y e.1 = 0 := by ext i c; simp [y, hne0]
  exact ⟨y, by
    rw [eval_mra3DEdgeSqPoly, hu, zero_mul]
    exact matFrobSq_pos 0 0 (by simp [show mra3DRot y e.2.1 0 0 = 1 by simp [y]])⟩
end MRA3D

/-! ### Rigid Pose and Camera Pose (`\label{ex:pointcloud}`–`\label{ex:absolutepose}`) -/

/-- Embedding `Fin 9 → Fin 12` of the vectorized rotation variables in a 3D rigid pose. -/
def poseRotVarIdx (a : Fin 9) : Fin 12 := ⟨a.1, by omega⟩
theorem poseRotVarIdx_def (a : Fin 9) : poseRotVarIdx a = ⟨a.1, by omega⟩ := by rfl
/-- Embedding `Fin 3 → Fin 12` of the translation variables in a 3D rigid pose. -/
def poseTransVarIdx (i : Fin 3) : Fin 12 := ⟨9 + i.1, by omega⟩
theorem poseTransVarIdx_def (i : Fin 3) : poseTransVarIdx i = ⟨9 + i.1, by omega⟩ := by rfl
/-- 3D rotation matrix extracted from `x : Fin 12 → ℝ`. -/
def poseRot (x : Fin 12 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  so3VecEquiv.symm fun a ↦ x (poseRotVarIdx a)
@[simp, grind =] theorem poseRot_apply (x : Fin 12 → ℝ) :
    poseRot x = so3VecEquiv.symm fun a ↦ x (poseRotVarIdx a) := by rfl
/-- 3D translation vector extracted from `x : Fin 12 → ℝ`. -/
def poseTrans (x : Fin 12 → ℝ) : Fin 3 → ℝ := fun i ↦ x (poseTransVarIdx i)
@[simp, grind =] theorem poseTrans_apply (x : Fin 12 → ℝ) (i : Fin 3) :
    poseTrans x i = x (poseTransVarIdx i) := by rfl
/-- Linear polynomial for the `i`-th coordinate of `(poseRot x).mulVec p`. -/
noncomputable def poseRotMulVecPoly (p : Fin 3 → ℝ) (i : Fin 3) : MvPolynomial (Fin 12) ℝ :=
  ∑ c : Fin 3, C (p c) * X (poseRotVarIdx (so3ColIdx c i))
@[simp, grind =] theorem eval_poseRotMulVecPoly (p : Fin 3 → ℝ) (i : Fin 3) (x : Fin 12 → ℝ) :
    eval x (poseRotMulVecPoly p i) = ((poseRot x).mulVec p) i := by
  simp only [poseRotMulVecPoly, map_sum, map_mul, eval_C, eval_X, Matrix.mulVec, dotProduct,
    poseRot_apply, so3VecEquiv_symm_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private theorem deg_poseRotMulVecPoly (p : Fin 3 → ℝ) (i : Fin 3) :
    (poseRotMulVecPoly p i).totalDegree ≤ 1 := deg_sum _ _ 1 fun _ _ ↦ deg_C_mul _ (by simp)
private theorem poseRot_zero_of_transOnly {y : Fin 12 → ℝ}
    (hy : ∀ j : Fin 12, j.1 < 9 → y j = 0) :
    poseRot y = 0 ∧ poseRot (-y) = 0 ∧ poseRot (fun _ ↦ 0) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i c <;>
    simp [hy (poseRotVarIdx (so3ColIdx c i)) (by simp [poseRotVarIdx_def, so3ColIdx_def]; omega)]
private noncomputable def poseEqPoly (k : Fin 15) : MvPolynomial (Fin 12) ℝ :=
  rename poseRotVarIdx (so3EqPoly k)
private noncomputable def poseBallPoly (T : ℝ) : MvPolynomial (Fin 12) ℝ :=
  rename poseTransVarIdx (ballPoly T)
private def poseBallDomain (T : ℝ) : Set (Fin 12 → ℝ) :=
  {x | poseRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ ‖WithLp.toLp 2 (poseTrans x)‖ ≤ T}
private theorem archimedean_poseTLS {N lg : ℕ} (T_rad : ℝ) (P : PolyTLSProblem 12 N 15 lg)
    (heq : P.eqConstraint = poseEqPoly)
    (hineq : poseBallPoly T_rad ∈ Set.range P.ineqConstraint) :
    P.toSemialgebraicPOP.IsArchimedean := by
  refine archimedean_of_bound P fun a ↦ ?_
  by_cases ha : a.1 < 9
  · refine ⟨1, 3, fun b ↦ poseRotVarIdx (so3ColIdx ⟨a.1 / 3, by omega⟩ b), ⟨a.1 % 3, by omega⟩,
      by ext; simp [poseRotVarIdx_def, so3ColIdx_def]; omega, Or.inl ⟨⟨a.1 / 3, by omega⟩, ?_⟩⟩
    simp [heq, poseEqPoly, so3EqPoly_unit (⟨a.1 / 3, by omega⟩ : Fin 3)]
  · obtain ⟨j₀, hj₀⟩ := hineq
    refine ⟨T_rad ^ 2, 3, poseTransVarIdx, ⟨a.1 - 9, by omega⟩,
      by ext; simp [poseTransVarIdx_def]; omega,
      Or.inr ⟨j₀, by rw [hj₀]; simp [poseBallPoly, ballPoly_def]⟩⟩
private theorem poseBall_bridge {N : ℕ} {Z : Type*} {T : ℝ} (hT : 0 ≤ T)
    (R : RobustEstProblem 12 N Z) (P : PolyTLSProblem 12 N 15 1)
    (hrd : R.domain = poseBallDomain T) (hbeta : R.beta = P.beta) (hrr : ∀ x, R.regularizer x = 0)
    (htr : P.reg = 0) (heq : P.eqConstraint = poseEqPoly)
    (hineq : P.ineqConstraint = fun _ ↦ poseBallPoly T)
    (hres : ∀ k x, (R.residual x (R.meas k)) ^ 2 = eval x (P.resSq k))
    (hdeg : ∀ k : Fin N, (P.resSq k).totalDegree = 2) :
    R.domain = P.domain ∧ IsPolyExpressibleRobust R ∧
      R.optVal tlsCost = P.toSemialgebraicPOP.popInf ∧ P.IsQuadraticConstrained ∧
      (∀ k : Fin N, (P.resSq k).totalDegree = 2) ∧ P.toSemialgebraicPOP.IsArchimedean := by
  have hball := Set.ext_iff.mp (euclideanBall_eq_basicClosed_ballPoly (q := 3) hT)
  have hdom : R.domain = P.domain := by
    ext x; simp only [hrd, poseBallDomain, PolyTLSProblem.mem_domain_iff, heq, hineq, poseEqPoly,
      poseBallPoly, Set.mem_ofPred, poseRot_apply, mem_specialOrthogonalGroup_iff_eval_so3EqPoly,
      LinearEquiv.apply_symm_apply, eval_rename, Function.comp_def, Fin.forall_fin_one]
    exact and_congr_right fun _ ↦ hball (poseTrans x)
  exact tls_bridge R P hdom hbeta hres (fun x ↦ by simp [hrr x, htr]) (by simp [htr]) hdeg
    (fun k ↦ by rw [heq]; exact deg_ren _ (totalDegree_so3EqPoly k).le)
    (fun _ ↦ by rw [hineq]; exact deg_ren _ (totalDegree_ballPoly T).1)
    (archimedean_poseTLS T P heq ⟨0, by rw [hineq]⟩)

section PointCloud
variable {N : ℕ} (T : ℝ) (meas : Fin N → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (beta : Fin N → ℝ)

/-- 3D point cloud registration over `SO(3) × B_T^3`. -/
noncomputable def pointCloudReg : RobustEstProblem 12 N ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  { domain := poseBallDomain T, meas := meas
    residual := fun x pq ↦ ‖WithLp.toLp 2 (pq.2 - (poseRot x).mulVec pq.1 - poseTrans x)‖
    beta := beta, regularizer := fun _ ↦ 0 }
theorem pointCloudReg_def : pointCloudReg T meas beta =
    { domain := {x | poseRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
        ‖WithLp.toLp 2 (poseTrans x)‖ ≤ T}, meas := meas
      residual := fun x pq ↦ ‖WithLp.toLp 2 (pq.2 - (poseRot x).mulVec pq.1 - poseTrans x)‖
      beta := beta, regularizer := fun _ ↦ 0 } := by rfl
/-- Polynomial TLS model for 3D point cloud registration. -/
noncomputable def pointCloudRegTLS : PolyTLSProblem 12 N 15 1 :=
  { resSq := fun k ↦ ∑ i : Fin 3, (C ((meas k).2 i) -
      poseRotMulVecPoly (meas k).1 i - X (poseTransVarIdx i)) ^ 2
    beta := beta, reg := 0, eqConstraint := poseEqPoly, ineqConstraint := fun _ ↦ poseBallPoly T }
theorem pointCloudRegTLS_def : pointCloudRegTLS T meas beta =
    { resSq := fun k ↦ ∑ i : Fin 3, (C ((meas k).2 i) -
        poseRotMulVecPoly (meas k).1 i - X (poseTransVarIdx i)) ^ 2
      beta := beta, reg := 0, eqConstraint := fun k ↦ rename poseRotVarIdx (so3EqPoly k)
      ineqConstraint := fun _ ↦ rename poseTransVarIdx (ballPoly T) } := by rfl
theorem pointCloudReg_expressible_and_archimedean (hT : 0 ≤ T) :
    (pointCloudReg T meas beta).domain = (pointCloudRegTLS T meas beta).domain ∧
      IsPolyExpressibleRobust (pointCloudReg T meas beta) ∧ (pointCloudReg T meas beta).optVal
        tlsCost = (pointCloudRegTLS T meas beta).toSemialgebraicPOP.popInf ∧
      (pointCloudRegTLS T meas beta).IsQuadraticConstrained ∧
      (∀ k : Fin N, ((pointCloudRegTLS T meas beta).resSq k).totalDegree = 2) ∧
      (pointCloudRegTLS T meas beta).toSemialgebraicPOP.IsArchimedean := by
  refine poseBall_bridge hT _ _ rfl rfl (fun _ ↦ rfl) rfl rfl rfl (fun k x ↦ by
      simp only [pointCloudReg, pointCloudRegTLS, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
        Pi.sub_apply, map_sum, map_pow, map_sub, eval_C, eval_poseRotMulVecPoly, eval_X,
        poseTrans_apply]) fun k ↦ ?_
  have hle : ((pointCloudRegTLS T meas beta).resSq k).totalDegree ≤ 2 :=
    deg_sum _ _ 2 fun i _ ↦
      deg_sq (deg_sub (deg_sub (deg_C _ 1) (deg_poseRotMulVecPoly _ i)) (by simp))
  let y : Fin 12 → ℝ := fun j ↦ if j = poseTransVarIdx 0 then 1 else 0
  have hr := poseRot_zero_of_transOnly (y := y) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
    exfalso; have := congr_arg Fin.val h; simp [poseTransVarIdx_def] at this; omega
  refine deg_eq_two hle (v := y) ?_
  simp only [pointCloudRegTLS, map_sum, map_pow, map_sub, eval_C, eval_poseRotMulVecPoly, eval_X,
    hr.1, hr.2.1, hr.2.2, Matrix.zero_mulVec]
  simp [Fin.sum_univ_three, y, poseTransVarIdx_def]; linarith
end PointCloud

section MeshReg
variable {N : ℕ} (T : ℝ)
  (meas : Fin N → (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) (beta : Fin N → ℝ)

/-- 3D mesh registration over `SO(3) × B_T^3` with point-to-plane and normal-to-normal
residuals. -/
noncomputable def meshReg :
    RobustEstProblem 12 N ((Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  { domain := poseBallDomain T, meas := meas
    residual := fun x z ↦ Real.sqrt
      ((z.2.2.2 ⬝ᵥ (z.2.2.1 - (poseRot x).mulVec z.1 - poseTrans x)) ^ 2 +
        ‖WithLp.toLp 2 (z.2.2.2 - (poseRot x).mulVec z.2.1)‖ ^ 2)
    beta := beta, regularizer := fun _ ↦ 0 }
theorem meshReg_def : meshReg T meas beta =
    { domain := {x | poseRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
        ‖WithLp.toLp 2 (poseTrans x)‖ ≤ T}, meas := meas
      residual := fun x z ↦ Real.sqrt
        ((z.2.2.2 ⬝ᵥ (z.2.2.1 - (poseRot x).mulVec z.1 - poseTrans x)) ^ 2 +
          ‖WithLp.toLp 2 (z.2.2.2 - (poseRot x).mulVec z.2.1)‖ ^ 2)
      beta := beta, regularizer := fun _ ↦ 0 } := by rfl
/-- Polynomial TLS model for 3D mesh registration. -/
noncomputable def meshRegTLS : PolyTLSProblem 12 N 15 1 :=
  { resSq := fun k ↦ (∑ i : Fin 3, C ((meas k).2.2.2 i) *
        (C ((meas k).2.2.1 i) - poseRotMulVecPoly (meas k).1 i - X (poseTransVarIdx i))) ^ 2 +
      ∑ i : Fin 3, (C ((meas k).2.2.2 i) - poseRotMulVecPoly (meas k).2.1 i) ^ 2
    beta := beta, reg := 0, eqConstraint := poseEqPoly, ineqConstraint := fun _ ↦ poseBallPoly T }
theorem meshRegTLS_def : meshRegTLS T meas beta =
    { resSq := fun k ↦ (∑ i : Fin 3, C ((meas k).2.2.2 i) *
          (C ((meas k).2.2.1 i) - poseRotMulVecPoly (meas k).1 i - X (poseTransVarIdx i))) ^ 2 +
        ∑ i : Fin 3, (C ((meas k).2.2.2 i) - poseRotMulVecPoly (meas k).2.1 i) ^ 2
      beta := beta, reg := 0, eqConstraint := fun k ↦ rename poseRotVarIdx (so3EqPoly k)
      ineqConstraint := fun _ ↦ rename poseTransVarIdx (ballPoly T) } := by rfl
theorem meshReg_expressible_and_archimedean (hT : 0 ≤ T)
    (hv : ∀ k : Fin N, ‖WithLp.toLp 2 (meas k).2.2.2‖ = 1) :
    (meshReg T meas beta).domain = (meshRegTLS T meas beta).domain ∧
      IsPolyExpressibleRobust (meshReg T meas beta) ∧ (meshReg T meas beta).optVal tlsCost =
        (meshRegTLS T meas beta).toSemialgebraicPOP.popInf ∧
      (meshRegTLS T meas beta).IsQuadraticConstrained ∧
      (∀ k : Fin N, ((meshRegTLS T meas beta).resSq k).totalDegree = 2) ∧
      (meshRegTLS T meas beta).toSemialgebraicPOP.IsArchimedean := by
  refine poseBall_bridge hT _ _ rfl rfl (fun _ ↦ rfl) rfl rfl rfl (fun k x ↦ by
      simp only [meshReg, meshRegTLS]
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), PiLp.norm_sq_eq_of_L2]
      simp [dotProduct]) fun k ↦ ?_
  have hle : ((meshRegTLS T meas beta).resSq k).totalDegree ≤ 2 :=
    deg_add (deg_sq (deg_sum _ _ 1 fun i _ ↦ deg_C_mul _ (deg_sub (deg_sub (deg_C _ 1)
      (deg_poseRotMulVecPoly _ i)) (by simp))))
      (deg_sum _ _ 2 fun i _ ↦ deg_sq (deg_sub (deg_C _ 1) (deg_poseRotMulVecPoly _ i)))
  let vk := (meas k).2.2.2; have hvk := unit_norm_sq (hv k)
  let y : Fin 12 → ℝ := fun j ↦ if h : 9 ≤ j.1 then vk ⟨j.1 - 9, by omega⟩ else 0
  have hr := poseRot_zero_of_transOnly (y := y) fun j hj ↦
    dite_eq_right_iff.mpr fun h ↦ (by omega : False).elim
  refine deg_eq_two hle (v := y) ?_
  have hy_t (i : Fin 3) : y (poseTransVarIdx i) = vk i := by simp [poseTransVarIdx_def, y]
  have hny_t (i : Fin 3) : (-y) (poseTransVarIdx i) = -vk i := by simp [poseTransVarIdx_def, y]
  simp only [meshRegTLS, map_add, map_pow, map_mul, map_sub, eval_C, eval_poseRotMulVecPoly,
    eval_X, hr.1, hr.2.1, hr.2.2, Matrix.zero_mulVec, hy_t, hny_t, Pi.zero_apply,
    Fin.sum_univ_three]
  dsimp only [vk] at hvk ⊢; nlinarith
end MeshReg

private noncomputable def absPoseIneqPoly (T α : ℝ) (j : Fin 3) : MvPolynomial (Fin 12) ℝ :=
  match j with
  | ⟨0, _⟩ => poseBallPoly T
  | ⟨1, _⟩ => rename poseTransVarIdx (fovConePoly α 0)
  | ⟨2, _⟩ => rename poseTransVarIdx (fovConePoly α 1)

section AbsPose
variable {N : ℕ} (T α : ℝ) (meas : Fin N → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (beta : Fin N → ℝ)

/-- Absolute camera pose estimation over `SO(3) × (B_T^3 ∩ fovConeSet α)` with point-to-line
bearing residuals. -/
noncomputable def absPoseEst : RobustEstProblem 12 N ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  { domain := {x | poseRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      ‖WithLp.toLp 2 (poseTrans x)‖ ≤ T ∧ poseTrans x ∈ fovConeSet α}, meas := meas
    residual := fun x pu ↦ Real.sqrt (((poseRot x).mulVec pu.1 + poseTrans x) ⬝ᵥ
      ((1 - Matrix.vecMulVec pu.2 pu.2).mulVec ((poseRot x).mulVec pu.1 + poseTrans x)))
    beta := beta, regularizer := fun _ ↦ 0 }
theorem absPoseEst_def : absPoseEst T α meas beta =
    { domain := {x | poseRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
        ‖WithLp.toLp 2 (poseTrans x)‖ ≤ T ∧ poseTrans x ∈ fovConeSet α}, meas := meas
      residual := fun x pu ↦ Real.sqrt (((poseRot x).mulVec pu.1 + poseTrans x) ⬝ᵥ
        ((1 - Matrix.vecMulVec pu.2 pu.2).mulVec ((poseRot x).mulVec pu.1 + poseTrans x)))
      beta := beta, regularizer := fun _ ↦ 0 } := by rfl
/-- Polynomial TLS model for absolute camera pose estimation. -/
noncomputable def absPoseEstTLS : PolyTLSProblem 12 N 15 3 :=
  { resSq := fun k ↦
      let w := fun i : Fin 3 ↦ poseRotMulVecPoly (meas k).1 i + X (poseTransVarIdx i)
      (∑ i : Fin 3, w i ^ 2) - (∑ i : Fin 3, C ((meas k).2 i) * w i) ^ 2
    beta := beta, reg := 0, eqConstraint := poseEqPoly, ineqConstraint := absPoseIneqPoly T α }
theorem absPoseEstTLS_def : absPoseEstTLS T α meas beta =
    { resSq := fun k ↦
        let w := fun i : Fin 3 ↦ poseRotMulVecPoly (meas k).1 i + X (poseTransVarIdx i)
        (∑ i : Fin 3, w i ^ 2) - (∑ i : Fin 3, C ((meas k).2 i) * w i) ^ 2
      beta := beta, reg := 0, eqConstraint := fun k ↦ rename poseRotVarIdx (so3EqPoly k)
      ineqConstraint := fun j ↦ match j with
        | ⟨0, _⟩ => rename poseTransVarIdx (ballPoly T)
        | ⟨1, _⟩ => rename poseTransVarIdx (fovConePoly α 0)
        | ⟨2, _⟩ => rename poseTransVarIdx (fovConePoly α 1) } := by rfl
theorem absPoseEst_expressible_and_archimedean (hT : 0 ≤ T) (hα : α ∈ Set.Ioo 0 Real.pi)
    (hu : ∀ k : Fin N, ‖WithLp.toLp 2 (meas k).2‖ = 1) :
    (absPoseEst T α meas beta).domain = (absPoseEstTLS T α meas beta).domain ∧
      IsPolyExpressibleRobust (absPoseEst T α meas beta) ∧ (absPoseEst T α meas beta).optVal
        tlsCost = (absPoseEstTLS T α meas beta).toSemialgebraicPOP.popInf ∧
      (absPoseEstTLS T α meas beta).IsQuadraticConstrained ∧
      (∀ k : Fin N, ((absPoseEstTLS T α meas beta).resSq k).totalDegree = 2) ∧
      (absPoseEstTLS T α meas beta).toSemialgebraicPOP.IsArchimedean := by
  have hball := Set.ext_iff.mp (euclideanBall_eq_basicClosed_ballPoly (q := 3) hT)
  have hcone := Set.ext_iff.mp (fovConeSet_eq_basicClosed_fovConePoly hα)
  have hdom : (absPoseEst T α meas beta).domain = (absPoseEstTLS T α meas beta).domain := by
    ext x; simp only [absPoseEst_def, absPoseEstTLS_def, PolyTLSProblem.mem_domain_iff,
      Set.mem_ofPred, poseRot_apply, mem_specialOrthogonalGroup_iff_eval_so3EqPoly,
      LinearEquiv.apply_symm_apply, eval_rename, Function.comp_def]
    refine and_congr_right fun _ ↦ ?_
    have hb := hball (poseTrans x); have hc := hcone (poseTrans x)
    simp only [Set.mem_ofPred, Fin.forall_fin_two, Fin.isValue] at hb hc
    rw [hb, hc, Fin.forall_fin_succ, Fin.forall_fin_two]
    simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, eval_rename,
      Function.comp_def]; exact Iff.rfl
  have hres (k : Fin N) (x : Fin 12 → ℝ) :
      ((absPoseEst T α meas beta).residual x ((absPoseEst T α meas beta).meas k)) ^ 2 =
        eval x ((absPoseEstTLS T α meas beta).resSq k) := by
    let u := (meas k).2; let w := (poseRot x).mulVec (meas k).1 + poseTrans x
    have hu2 := unit_norm_sq (hu k)
    have hquad : w ⬝ᵥ ((1 - Matrix.vecMulVec u u).mulVec w) =
        (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) - (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        Fin.sum_univ_three]; ring
    have hnn : 0 ≤ w ⬝ᵥ ((1 - Matrix.vecMulVec u u).mulVec w) := by
      have hlag : (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) - (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) ^ 2 =
          (u 1 * w 2 - u 2 * w 1) ^ 2 + (u 2 * w 0 - u 0 * w 2) ^ 2 +
            (u 0 * w 1 - u 1 * w 0) ^ 2 +
            (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) := by ring
      rw [hquad, hlag, hu2, sub_self, mul_zero, add_zero]; positivity
    simp only [absPoseEst_def, absPoseEstTLS]
    change (Real.sqrt (w ⬝ᵥ ((1 - Matrix.vecMulVec u u).mulVec w))) ^ 2 = _
    rw [Real.sq_sqrt hnn, hquad]; simp [Fin.sum_univ_three, w, u]
  refine tls_bridge _ _ hdom rfl hres (fun _ ↦ rfl) (by simp [absPoseEstTLS]) (fun k ↦ ?_)
    (fun k ↦ deg_ren _ (totalDegree_so3EqPoly k).le)
    (fun j ↦ match j with
      | ⟨0, _⟩ => deg_ren _ (totalDegree_ballPoly T).1
      | ⟨1, _⟩ => deg_ren _ ((totalDegree_fovConePoly α).2.2 0)
      | ⟨2, _⟩ => deg_ren _ ((totalDegree_fovConePoly α).2.2 1))
    (archimedean_poseTLS T _ rfl ⟨0, rfl⟩)
  have hw_le (i : Fin 3) :
      (poseRotMulVecPoly (meas k).1 i + X (poseTransVarIdx i)).totalDegree ≤ 1 :=
    deg_add (deg_poseRotMulVecPoly _ i) (by simp)
  have hle : ((absPoseEstTLS T α meas beta).resSq k).totalDegree ≤ 2 :=
    deg_sub (deg_sum _ _ 2 fun i _ ↦ deg_sq (hw_le i))
      (deg_sq (deg_sum _ _ 1 fun i _ ↦ deg_C_mul _ (hw_le i)))
  let u := (meas k).2; have hu2 := unit_norm_sq (hu k)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, u i₀ ^ 2 < 1 := by by_contra! h; linarith [h 0, h 1, h 2]
  let y : Fin 12 → ℝ := fun j ↦ if j = poseTransVarIdx i₀ then 1 else 0
  have hr := poseRot_zero_of_transOnly (y := y) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
    exfalso; have := congr_arg Fin.val h; simp [poseTransVarIdx_def] at this; omega
  refine deg_eq_two_nn hle (by
      simp only [absPoseEstTLS, map_sub, map_pow, map_add, map_mul, eval_C,
        eval_poseRotMulVecPoly, eval_X, hr.2.2, Matrix.zero_mulVec, Fin.sum_univ_three]; norm_num)
    (fun z ↦ by rw [← hres k z]; positivity) (y := y) ?_
  simp only [absPoseEstTLS, map_sub, map_pow, map_add, map_mul, eval_C, eval_poseRotMulVecPoly,
    eval_X, hr.1, Matrix.zero_mulVec, Fin.sum_univ_three]
  dsimp only [y, u] at hi₀ ⊢
  have habs : |(meas k).2 i₀| < 1 := by simpa using hi₀
  fin_cases i₀ <;> simp only [Fin.reduceFinMk] at habs ⊢ <;>
    (norm_num [poseTransVarIdx_def, Fin.ext_iff]; linarith)
end AbsPose

/-! ### Category-Level Object Pose and Shape Estimation -/

/-- Embedding `Fin 12 → Fin (12 + K)` of the rigid pose coordinates. -/
def catPoseVarIdx {K : ℕ} (a : Fin 12) : Fin (12 + K) := ⟨a.1, by omega⟩
theorem catPoseVarIdx_def {K : ℕ} (a : Fin 12) :
    catPoseVarIdx (K := K) a = ⟨a.1, by omega⟩ := by rfl
/-- Embedding `Fin K → Fin (12 + K)` of the active shape basis weights. -/
def catShapeVarIdx {K : ℕ} (k : Fin K) : Fin (12 + K) := ⟨12 + k.1, by omega⟩
theorem catShapeVarIdx_def {K : ℕ} (k : Fin K) : catShapeVarIdx k = ⟨12 + k.1, by omega⟩ := by rfl
/-- 3D rotation matrix extracted from `x : Fin (12 + K) → ℝ`. -/
def catRot {K : ℕ} (x : Fin (12 + K) → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  poseRot fun a ↦ x (catPoseVarIdx a)
@[simp, grind =] theorem catRot_apply {K : ℕ} (x : Fin (12 + K) → ℝ) :
    catRot x = poseRot fun a ↦ x (catPoseVarIdx a) := by rfl
/-- 3D translation vector extracted from `x : Fin (12 + K) → ℝ`. -/
def catTrans {K : ℕ} (x : Fin (12 + K) → ℝ) : Fin 3 → ℝ := poseTrans fun a ↦ x (catPoseVarIdx a)
@[simp, grind =] theorem catTrans_apply {K : ℕ} (x : Fin (12 + K) → ℝ) (i : Fin 3) :
    catTrans x i = x (catPoseVarIdx (poseTransVarIdx i)) := by rfl
/-- Active shape weight vector `c : Fin K → ℝ` extracted from `x : Fin (12 + K) → ℝ`. -/
def catShape {K : ℕ} (x : Fin (12 + K) → ℝ) : Fin K → ℝ := fun k ↦ x (catShapeVarIdx k)
@[simp, grind =] theorem catShape_apply {K : ℕ} (x : Fin (12 + K) → ℝ) (k : Fin K) :
    catShape x k = x (catShapeVarIdx k) := by rfl
private noncomputable def catIneqPoly {K : ℕ} (T : ℝ) (j : Fin (2 + K)) :
    MvPolynomial (Fin (12 + K)) ℝ :=
  if h0 : j.1 = 0 then rename (catPoseVarIdx ∘ poseTransVarIdx) (ballPoly T)
  else if h1 : j.1 = 1 then rename catShapeVarIdx (ballPoly T)
  else X (catShapeVarIdx ⟨j.1 - 2, by omega⟩)

section CategoryPerception
variable {N K : ℕ} (T lam : ℝ)
  (meas : Fin N → (Fin 3 → ℝ) × (Fin K → Fin 3 → ℝ)) (beta : Fin N → ℝ)

/-- Category-level object pose and shape estimation over `SO(3) × B_T^3 × (ℝ_+^K ∩ B_T^K)` with
`λ ‖c‖^2` regularization. -/
noncomputable def categoryPerception :
    RobustEstProblem (12 + K) N ((Fin 3 → ℝ) × (Fin K → Fin 3 → ℝ)) :=
  { domain := {x | catRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      ‖WithLp.toLp 2 (catTrans x)‖ ≤ T ∧ (∀ k : Fin K, 0 ≤ catShape x k) ∧
      ‖WithLp.toLp 2 (catShape x)‖ ≤ T}, meas := meas
    residual := fun x pq ↦
      ‖WithLp.toLp 2 ((catRot x).mulVec pq.1 + catTrans x - ∑ k : Fin K, catShape x k • pq.2 k)‖
    beta := beta, regularizer := fun x ↦ lam * ∑ k : Fin K, (catShape x k) ^ 2 }
theorem categoryPerception_def : categoryPerception T lam meas beta =
    { domain := {x | catRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
        ‖WithLp.toLp 2 (catTrans x)‖ ≤ T ∧ (∀ k : Fin K, 0 ≤ catShape x k) ∧
        ‖WithLp.toLp 2 (catShape x)‖ ≤ T}, meas := meas
      residual := fun x pq ↦ ‖WithLp.toLp 2
        ((catRot x).mulVec pq.1 + catTrans x - ∑ k : Fin K, catShape x k • pq.2 k)‖
      beta := beta, regularizer := fun x ↦ lam * ∑ k : Fin K, (catShape x k) ^ 2 } := by rfl
/-- Polynomial TLS model for category-level object pose and shape estimation. -/
noncomputable def categoryPerceptionTLS : PolyTLSProblem (12 + K) N 15 (2 + K) :=
  { resSq := fun idx ↦ ∑ i : Fin 3,
      (rename catPoseVarIdx (poseRotMulVecPoly (meas idx).1 i + X (poseTransVarIdx i)) -
        ∑ k : Fin K, C ((meas idx).2 k i) * X (catShapeVarIdx k)) ^ 2
    beta := beta, reg := C lam * ∑ k : Fin K, X (catShapeVarIdx k) ^ 2
    eqConstraint := fun k ↦ rename (catPoseVarIdx ∘ poseRotVarIdx) (so3EqPoly k)
    ineqConstraint := catIneqPoly T }
theorem categoryPerceptionTLS_def : categoryPerceptionTLS T lam meas beta =
    { resSq := fun idx ↦ ∑ i : Fin 3,
        (rename catPoseVarIdx (poseRotMulVecPoly (meas idx).1 i + X (poseTransVarIdx i)) -
          ∑ k : Fin K, C ((meas idx).2 k i) * X (catShapeVarIdx k)) ^ 2
      beta := beta, reg := C lam * ∑ k : Fin K, X (catShapeVarIdx k) ^ 2
      eqConstraint := fun k ↦ rename (catPoseVarIdx ∘ poseRotVarIdx) (so3EqPoly k)
      ineqConstraint := fun j ↦
        if h0 : j.1 = 0 then rename (catPoseVarIdx ∘ poseTransVarIdx) (ballPoly T)
        else if h1 : j.1 = 1 then rename catShapeVarIdx (ballPoly T)
        else X (catShapeVarIdx ⟨j.1 - 2, by omega⟩) } := by rfl
theorem categoryPerception_expressible_and_archimedean (hT : 0 ≤ T) :
    (categoryPerception T lam meas beta).domain = (categoryPerceptionTLS T lam meas beta).domain ∧
      IsPolyExpressibleRobust (categoryPerception T lam meas beta) ∧
      (categoryPerception T lam meas beta).optVal tlsCost =
        (categoryPerceptionTLS T lam meas beta).toSemialgebraicPOP.popInf ∧
      (categoryPerceptionTLS T lam meas beta).IsQuadraticConstrained ∧
      (∀ idx : Fin N, ((categoryPerceptionTLS T lam meas beta).resSq idx).totalDegree = 2) ∧
      (lam ≠ 0 → 0 < K → (categoryPerceptionTLS T lam meas beta).reg.totalDegree = 2) ∧
      (categoryPerceptionTLS T lam meas beta).toSemialgebraicPOP.IsArchimedean := by
  have hball3 := Set.ext_iff.mp (euclideanBall_eq_basicClosed_ballPoly (q := 3) hT)
  have hballK := Set.ext_iff.mp (euclideanBall_eq_basicClosed_ballPoly (q := K) hT)
  have hdom : (categoryPerception T lam meas beta).domain =
      (categoryPerceptionTLS T lam meas beta).domain := by
    ext x; simp only [categoryPerception_def, categoryPerceptionTLS_def,
      PolyTLSProblem.mem_domain_iff, Set.mem_ofPred, catRot_apply, poseRot_apply,
      mem_specialOrthogonalGroup_iff_eval_so3EqPoly, LinearEquiv.apply_symm_apply,
      eval_rename, Function.comp_def]
    refine and_congr_right fun _ ↦ ?_
    have hb3 := hball3 (catTrans x); have hbK := hballK (catShape x)
    simp only [Set.mem_ofPred] at hb3 hbK; rw [hb3, hbK]
    refine ⟨fun ⟨ht, hc_nn, hc_b⟩ j ↦ ?_, fun hj ↦ ⟨?_, fun k ↦ ?_, ?_⟩⟩
    · split_ifs with h0 h1
      · simpa [eval_rename, Function.comp_def, sub_nonneg] using ht
      · simpa [eval_rename, sub_nonneg] using hc_b
      · simpa using hc_nn ⟨j.1 - 2, by omega⟩
    · simpa [eval_rename, Function.comp_def, sub_nonneg] using hj ⟨0, by omega⟩
    · have hk := hj ⟨2 + k.1, by omega⟩
      simp only [show ¬(2 + k.1 = 0) by omega, show ¬(2 + k.1 = 1) by omega,
        ↓reduceDIte, eval_X] at hk
      rwa [show (⟨2 + k.1 - 2, by omega⟩ : Fin K) = k by ext; dsimp only; omega] at hk
    · simpa [eval_rename, sub_nonneg] using hj ⟨1, by omega⟩
  have hres_eval (idx : Fin N) (x : Fin (12 + K) → ℝ) :
      ((categoryPerception T lam meas beta).residual x
          ((categoryPerception T lam meas beta).meas idx)) ^ 2 =
        eval x ((categoryPerceptionTLS T lam meas beta).resSq idx) := by
    simp only [categoryPerception_def, categoryPerceptionTLS_def, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_pow, map_sub, eval_rename, Function.comp_def, map_add,
      eval_poseRotMulVecPoly, eval_X, map_mul, eval_C, catRot_apply, catTrans_apply, catShape_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hreg_le : (categoryPerceptionTLS T lam meas beta).reg.totalDegree ≤ 2 :=
    deg_C_mul _ (deg_sum _ _ 2 fun _ _ ↦ deg_sq (by simp))
  have hres_deg (idx : Fin N) :
      ((categoryPerceptionTLS T lam meas beta).resSq idx).totalDegree = 2 := by
    have hle : ((categoryPerceptionTLS T lam meas beta).resSq idx).totalDegree ≤ 2 :=
      deg_sum _ _ 2 fun i _ ↦ deg_sq (deg_sub
        (deg_ren _ (deg_add (deg_poseRotMulVecPoly _ i) (by simp)))
        (deg_sum _ _ 1 fun _ _ ↦ deg_C_mul _ (by simp)))
    let y : Fin (12 + K) → ℝ := fun j ↦ if j = catPoseVarIdx (poseTransVarIdx 0) then 1 else 0
    have hr := poseRot_zero_of_transOnly (y := fun a ↦ y (catPoseVarIdx a)) fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ by
        exfalso; have := congr_arg Fin.val h
        simp [catPoseVarIdx_def, poseTransVarIdx_def] at this; omega
    have hc0 (k : Fin K) : y (catShapeVarIdx k) = 0 ∧ (-y) (catShapeVarIdx k) = 0 := by
      have hne : catShapeVarIdx k ≠ catPoseVarIdx (poseTransVarIdx 0) := fun h ↦ by
        have := congr_arg Fin.val h
        simp [catShapeVarIdx_def, catPoseVarIdx_def, poseTransVarIdx_def] at this; omega
      simp [y, hne]
    refine deg_eq_two hle (v := y) ?_
    rw [← hres_eval idx y, ← hres_eval idx (-y), ← hres_eval idx (fun _ : Fin (12 + K) ↦ (0 : ℝ))]
    have hsn : (fun a ↦ (-y) (catPoseVarIdx a)) = -(fun a ↦ y (catPoseVarIdx a)) := rfl
    simp only [categoryPerception_def, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
      catRot_apply, hsn, hr.1, hr.2.1, hr.2.2, Matrix.zero_mulVec, zero_add, catShape_apply,
      fun k ↦ (hc0 k).1, fun k ↦ (hc0 k).2, zero_smul, Finset.sum_const_zero, sub_zero]
    simp [y, catPoseVarIdx_def, poseTransVarIdx_def]
  have ⟨_, hexp, hopt, hqc, _, harch⟩ := tls_bridge _ _ hdom rfl hres_eval
    (fun x ↦ by simp [categoryPerception_def, categoryPerceptionTLS_def]) hreg_le hres_deg
    (fun k ↦ deg_ren _ (totalDegree_so3EqPoly k).le)
    (fun j ↦ by
      rw [categoryPerceptionTLS_def]; dsimp only; split_ifs
      · exact deg_ren _ (totalDegree_ballPoly T).1
      · exact deg_ren _ (totalDegree_ballPoly T).1
      · exact (totalDegree_X _).le.trans (by omega))
    (archimedean_of_bound _ fun a ↦ by
      by_cases ha9 : a.1 < 9
      · refine ⟨1, 3, fun b ↦ catPoseVarIdx (poseRotVarIdx (so3ColIdx ⟨a.1 / 3, by omega⟩ b)),
          ⟨a.1 % 3, by omega⟩, by
            ext; simp [catPoseVarIdx_def, poseRotVarIdx_def, so3ColIdx_def]; omega,
          Or.inl ⟨⟨a.1 / 3, by omega⟩, by
            simp [categoryPerceptionTLS, so3EqPoly_unit (⟨a.1 / 3, by omega⟩ : Fin 3),
              Function.comp_def]⟩⟩
      · by_cases ha12 : a.1 < 12
        · refine ⟨T ^ 2, 3, fun b ↦ catPoseVarIdx (poseTransVarIdx b), ⟨a.1 - 9, by omega⟩,
            by ext; simp [catPoseVarIdx_def, poseTransVarIdx_def]; omega, Or.inr ⟨⟨0, by omega⟩, by
              simp [categoryPerceptionTLS, catIneqPoly, ballPoly_def, Function.comp_def]⟩⟩
        · refine ⟨T ^ 2, K, catShapeVarIdx, ⟨a.1 - 12, by omega⟩,
            by ext; simp [catShapeVarIdx_def]; omega, Or.inr ⟨⟨1, by omega⟩, by
              simp [categoryPerceptionTLS, catIneqPoly, ballPoly_def]⟩⟩)
  refine ⟨hdom, hexp, hopt, hqc, hres_deg, fun hlam hK ↦ ?_, harch⟩
  refine deg_eq_two hreg_le (v := fun _ ↦ 1) ?_
  simp only [categoryPerceptionTLS, map_mul, eval_C, map_sum, map_pow, eval_X, Pi.neg_apply,
    one_pow, neg_one_sq, zero_pow two_ne_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one, mul_zero]
  intro h; apply mul_ne_zero hlam (Nat.cast_ne_zero.mpr hK.ne'); linarith
end CategoryPerception

end Papers.arxiv_2109_03349
