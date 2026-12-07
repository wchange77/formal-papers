module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Gramian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_03610.ControlInterpretation
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Relaxed LTI Sensor Design, KKT Stationarity, and Advantage Reduction

Formalization of the second half of Section 13 (`\label{sec:lti-example}`, relaxed sensor design,
KKT first-order stationarity, and Loewner residual-to-advantage reduction) of
*Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations*
(`main.tex`, `arXiv:2607.03610v1`).

## Main declarations (`Papers.arxiv_2607_03610.*`)

- `sensorGramian`, `sensorGramian_eq_transpose_mul_observabilityStackMatrix`,
  `sensorGramian_row_eq_transpose_mul`, `sensorGramian_posSemidef`,
  `dotProduct_sensorGramian_mulVec`: finite-horizon sensor Gramians via
  `Matrix.observabilityGramian`.
- `infoMatrix`, `infoMatrix_posDef`, `infoMatrix_posSemidef`, `infoMatrix_sub_posSemidef_of_le`,
  `hasDerivAt_neg_log_det_infoMatrix`, `coordProj`: affine information matrix and Jacobi
  derivative (`PaperLib.Analysis.Matrix.LogDet`).
- `convexOn_relaxedObserverObj`, `convexOn_relaxedObserverObj_feasibleSet`,
  `relaxedDesignFeasibleSet`, `mem_relaxedDesignFeasibleSet_iff`,
  `convex_relaxedDesignFeasibleSet`, `kkt_stationarity_relaxed_observer_design`: convexity and
  KKT stationarity under Slater's condition.
- `redesignDenom`, `redesignPointResidual`, `redesignResidual`, `redesignDenom_eq_norm_cfcSqrt`,
  `norm_toEuclideanLin_cfcSqrt_le_of_posSemidef`, `redesignResidual_le_of_posSemidef`,
  `observer_redesign_advantage_reduction`, `observer_redesign_advantage_reduction_of_posSemidef`,
  `observer_redesign_advantage_reduction_of_loewner`: Loewner square-root monotonicity and bounded
  advantage reduction.

## Formalization notes

- Section 13, Theorem "KKT stationarity for relaxed observer design", writes `+ ν_i^+ - ν_i^-`
  with `ν_i^+, ν_i^- ≥ 0`, `ν_i^+ s_i⋆ = 0`, and `ν_i^- (1 - s_i⋆) = 0`. Minimization over
  `s ∈ [0, 1]^m` with nonnegative multipliers requires `- ν_i^+ + ν_i^-`. Theorem
  `kkt_stationarity_relaxed_observer_design` formalizes the corrected sign `-ν_pos i + ν_neg i`.
-/

public section

open Filter Set
open scoped BigOperators Matrix MatrixOrder Topology

namespace Papers.arxiv_2607_03610

section LTISensorRelaxation

/-! ### Candidate Sensor Gramians and Affine Information Matrix -/

/-- Finite-horizon observability Gramian `G_i = 𝒪_T(C)ᵀ 𝒪_T(C)` of a candidate sensor block
`C` over horizon `T` (`t = 0, ..., T`), defined via `Matrix.observabilityGramian A C (T + 1)`. -/
def sensorGramian {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.observabilityGramian A C (T + 1)

/-- Definitional unfolding of `sensorGramian`. -/
theorem sensorGramian_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℕ) : sensorGramian A C T = Matrix.observabilityGramian A C (T + 1) := by rfl

/-- Entrywise evaluation of `sensorGramian`. -/
@[simp, grind =]
theorem sensorGramian_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℕ) (i j : Fin n) :
    sensorGramian A C T i j = Matrix.observabilityGramian A C (T + 1) i j := by rfl

/-- Factorization of `sensorGramian` as
`(observabilityStackMatrix A C T)ᵀ * observabilityStackMatrix A C T`. -/
theorem sensorGramian_eq_transpose_mul_observabilityStackMatrix {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) :
    sensorGramian A C T = (observabilityStackMatrix A C T)ᵀ * observabilityStackMatrix A C T := by
  ext i j
  rw [sensorGramian_apply, Matrix.observabilityGramian_def, Matrix.sum_apply,
    ← Fin.sum_univ_eq_sum_range (fun t ↦ ((C * A ^ t)ᵀ * (C * A ^ t)) i j),
    Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun t _ ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, observabilityStackMatrix_apply]

/-- Single-row observability matrix factorization `sensorGramian A C_row T = Oᵀ * O` for a
candidate sensor row `C_row : Matrix (Fin 1) (Fin n) ℝ`. -/
theorem sensorGramian_row_eq_transpose_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C_row : Matrix (Fin 1) (Fin n) ℝ) (T : ℕ) :
    let O : Matrix (Fin (T + 1)) (Fin n) ℝ := Matrix.of fun t j ↦ (C_row * A ^ (t : ℕ)) 0 j
    sensorGramian A C_row T = Oᵀ * O := by
  intro O; rw [sensorGramian_eq_transpose_mul_observabilityStackMatrix]; ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, observabilityStackMatrix_apply, O, Matrix.of_apply]

/-- Every candidate sensor Gramian `sensorGramian A C T` is positive semidefinite. -/
theorem sensorGramian_posSemidef {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) : (sensorGramian A C T).PosSemidef := by
  rw [sensorGramian_def]; exact Matrix.posSemidef_observabilityGramian A C (T + 1)

/-- Quadratic form identity for `sensorGramian`. -/
theorem dotProduct_sensorGramian_mulVec {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) (x : Fin n → ℝ) :
    x ⬝ᵥ (sensorGramian A C T *ᵥ x) =
      ∑ k ∈ Finset.range (T + 1), ((C * A ^ k) *ᵥ x) ⬝ᵥ ((C * A ^ k) *ᵥ x) := by
  rw [sensorGramian_def]; exact Matrix.dotProduct_observabilityGramian_mulVec A C (T + 1) x

/-- Affine regularized sensor information matrix `G(s) = θ • 1 + ∑ i, s i • G i`. -/
def infoMatrix {n m : ℕ} (θ : ℝ) (G : Fin m → Matrix (Fin n) (Fin n) ℝ) (s : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := θ • 1 + ∑ i, s i • G i

/-- Definitional unfolding of `infoMatrix`. -/
theorem infoMatrix_def {n m : ℕ} (θ : ℝ) (G : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    infoMatrix θ G = fun s ↦ θ • 1 + ∑ i, s i • G i := by rfl

/-- Evaluation of `infoMatrix` at `s`. -/
@[simp, grind =]
theorem infoMatrix_apply {n m : ℕ} (θ : ℝ) (G : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (s : Fin m → ℝ) : infoMatrix θ G s = θ • 1 + ∑ i, s i • G i := by rfl

/-- Positive definiteness of `infoMatrix θ G s` when `θ > 0`, `s ≥ 0`, and each `G i` is positive
semidefinite. -/
theorem infoMatrix_posDef {n m : ℕ} {θ : ℝ} {G : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {s : Fin m → ℝ} (hθ : 0 < θ) (hs : ∀ i, 0 ≤ s i) (hG : ∀ i, (G i).PosSemidef) :
    (infoMatrix θ G s).PosDef :=
  (Matrix.PosDef.one.smul hθ).add_posSemidef
    (Matrix.posSemidef_sum Finset.univ fun i _ ↦ (hG i).smul (hs i))

/-- Positive semidefiniteness of `infoMatrix θ G s` when `0 ≤ θ`, `s ≥ 0`, and each `G i` is
positive semidefinite. -/
theorem infoMatrix_posSemidef {n m : ℕ} {θ : ℝ} {G : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {s : Fin m → ℝ} (hθ : 0 ≤ θ) (hs : ∀ i, 0 ≤ s i) (hG : ∀ i, (G i).PosSemidef) :
    (infoMatrix θ G s).PosSemidef :=
  (Matrix.PosSemidef.one.smul hθ).add
    (Matrix.posSemidef_sum Finset.univ fun i _ ↦ (hG i).smul (hs i))

/-- Coordinatewise monotonicity `s ≤ s'` induces Loewner dominance `G(s') - G(s) ⪰ 0` when each
`G i` is positive semidefinite. -/
theorem infoMatrix_sub_posSemidef_of_le {n m : ℕ} (θ : ℝ)
    {G : Fin m → Matrix (Fin n) (Fin n) ℝ} {s s' : Fin m → ℝ}
    (hs : ∀ i, s i ≤ s' i) (hG : ∀ i, (G i).PosSemidef) :
    (infoMatrix θ G s' - infoMatrix θ G s).PosSemidef := by
  rw [show infoMatrix θ G s' - infoMatrix θ G s = ∑ i, (s' i - s i) • G i by
    simp only [infoMatrix_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_smul]]
  exact Matrix.posSemidef_sum Finset.univ fun i _ ↦ (hG i).smul (sub_nonneg.mpr (hs i))

private lemma infoMatrix_update_add {n m : ℕ} (θ : ℝ) (G : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (s : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    infoMatrix θ G (Function.update s i (s i + t)) = infoMatrix θ G s + t • G i := by
  simp only [infoMatrix_apply]
  have hsum : (∑ j : Fin m, Function.update s i (s i + t) j • G j) =
      (∑ j : Fin m, s j • G j) + t • G i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ s j • G j) (Finset.mem_univ i),
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
      Function.update_self, add_smul]
    abel
  rw [hsum, add_assoc]

/-- **Jacobi's derivative for `infoMatrix`**: at any `s` where `infoMatrix θ G s` is positive
definite, the directional derivative of
`t ↦ -Real.log (infoMatrix θ G (Function.update s i (s i + t))).det` at `t = 0` equals
`-Matrix.trace ((infoMatrix θ G s)⁻¹ * G i)`. -/
theorem hasDerivAt_neg_log_det_infoMatrix {n m : ℕ} {θ : ℝ}
    {G : Fin m → Matrix (Fin n) (Fin n) ℝ} {s : Fin m → ℝ}
    (hpos : (infoMatrix θ G s).PosDef) (i : Fin m) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (infoMatrix θ G (Function.update s i (s i + t))).det)
      (-Matrix.trace ((infoMatrix θ G s)⁻¹ * G i)) 0 := by
  rw [show (fun t : ℝ ↦ -Real.log (infoMatrix θ G (Function.update s i (s i + t))).det) =
      fun t : ℝ ↦ -Real.log (infoMatrix θ G s + t • G i).det from
    funext fun t ↦ by rw [infoMatrix_update_add]]
  exact (Matrix.hasDerivAt_log_det_add_smul hpos (G i)).neg

/-- Coordinate projection functional `d ↦ d i` on `Fin m → ℝ`. -/
noncomputable def coordProj {m : ℕ} (i : Fin m) : StrongDual ℝ (Fin m → ℝ) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i

/-- Definitional unfolding of `coordProj`. -/
theorem coordProj_def {m : ℕ} (i : Fin m) :
    coordProj i = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i := by rfl

/-- Evaluation of `coordProj`. -/
@[simp, grind =]
theorem coordProj_apply {m : ℕ} (i : Fin m) (d : Fin m → ℝ) : coordProj i d = d i := by rfl

section MatrixNormedFDeriv

open scoped Matrix.Norms.Operator

private noncomputable def infoMatrixLin {n m : ℕ} (G : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    (Fin m → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin m, (coordProj i).smulRight (G i)

private lemma infoMatrixLin_apply {n m : ℕ} (G : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (d : Fin m → ℝ) : infoMatrixLin G d = ∑ i : Fin m, d i • G i := by simp [infoMatrixLin]

private lemma hasFDerivAt_infoMatrix {n m : ℕ} (θ : ℝ)
    (G : Fin m → Matrix (Fin n) (Fin n) ℝ) (s : Fin m → ℝ) :
    HasFDerivAt (infoMatrix θ G) (infoMatrixLin G) s := by
  rw [show infoMatrix θ G = fun x ↦ θ • 1 + infoMatrixLin G x from
    funext fun x ↦ by rw [infoMatrix_apply, infoMatrixLin_apply]]
  exact (infoMatrixLin G).hasFDerivAt.const_add (θ • (1 : Matrix (Fin n) (Fin n) ℝ))

private lemma hasFDerivAt_neg_log_det_infoMatrix_full {n m : ℕ} {θ : ℝ}
    {G : Fin m → Matrix (Fin n) (Fin n) ℝ} {s : Fin m → ℝ}
    (hpos : (infoMatrix θ G s).PosDef) :
    HasFDerivAt (fun x ↦ -Real.log (infoMatrix θ G x).det)
      (∑ i : Fin m, (-Matrix.trace ((infoMatrix θ G s)⁻¹ * G i)) • coordProj i) s := by
  refine ((Matrix.hasFDerivAt_log_det_of_posDef hpos).differentiableAt.hasFDerivAt.comp s
    (hasFDerivAt_infoMatrix θ G s)).neg.congr_fderiv ?_
  ext d
  change -(fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ ↦ Real.log M.det)
      (infoMatrix θ G s) (infoMatrixLin G d)) =
    (∑ i : Fin m, (-Matrix.trace ((infoMatrix θ G s)⁻¹ * G i)) • coordProj i) d
  rw [Matrix.fderiv_log_det_apply_of_posDef hpos (infoMatrixLin G d),
    infoMatrixLin_apply, Matrix.mul_sum, Matrix.trace_sum, ← Finset.sum_neg_distrib]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, coordProj_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

end MatrixNormedFDeriv

/-! ### Convex Relaxation and KKT First-Order Stationarity -/

/-- Convexity of the relaxed observer-design objective
`J(s) = -α * Real.log (infoMatrix θ G s).det + β * trSigma s + ∑ i, γ * c i * s i` on the
nonnegative orthant `{s | ∀ i, 0 ≤ s i}` when `θ > 0`, `G i ≥ 0`, `α ≥ 0`, `β ≥ 0`, and
`trSigma` is convex. -/
theorem convexOn_relaxedObserverObj {n m : ℕ} {θ : ℝ}
    {G : Fin m → Matrix (Fin n) (Fin n) ℝ} {α β γ : ℝ}
    {trSigma : (Fin m → ℝ) → ℝ} {c : Fin m → ℝ}
    (hθ : 0 < θ) (hG : ∀ i, (G i).PosSemidef) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (htr : ConvexOn ℝ {s : Fin m → ℝ | ∀ i, 0 ≤ s i} trSigma) :
    ConvexOn ℝ {s : Fin m → ℝ | ∀ i, 0 ≤ s i}
      (fun s ↦ -α * Real.log (infoMatrix θ G s).det + β * trSigma s + ∑ i, γ * c i * s i) := by
  let S : Set (Fin m → ℝ) := {s | ∀ i, 0 ≤ s i}
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hlog_conv : ConvexOn ℝ S (fun s ↦ -Real.log (infoMatrix θ G s).det) := by
    refine ⟨hS_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have haff : infoMatrix θ G (a • x + b • y) = a • infoMatrix θ G x + b • infoMatrix θ G y := by
      simp only [infoMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, smul_add,
        Finset.smul_sum, smul_smul]
      conv_rhs =>
        rw [add_add_add_comm, ← add_smul, ← add_mul, hab, one_mul, ← Finset.sum_add_distrib]
    change -Real.log (infoMatrix θ G (a • x + b • y)).det ≤
      a * (-Real.log (infoMatrix θ G x).det) + b * (-Real.log (infoMatrix θ G y).det)
    rw [haff]
    simpa [smul_eq_mul] using Matrix.convexOn_neg_log_det_posDef.2
      (infoMatrix_posDef hθ hx hG) (infoMatrix_posDef hθ hy hG) ha hb hab
  have hterm3 : ConvexOn ℝ S (fun s : Fin m → ℝ ↦ ∑ i, γ * c i * s i) := by
    refine ⟨hS_conv, fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact (((by simpa [neg_mul] using hlog_conv.smul hα :
      ConvexOn ℝ S (fun s ↦ -α * Real.log (infoMatrix θ G s).det)).add
    (by simpa [smul_eq_mul] using htr.smul hβ : ConvexOn ℝ S (fun s ↦ β * trSigma s))).add hterm3)

/-- Feasible set `{s ∈ [0, 1]^m | ∑ i, c i * s i ≤ C_max}` for the relaxed observer-design
problem. -/
def relaxedDesignFeasibleSet {m : ℕ} (c : Fin m → ℝ) (C_max : ℝ) : Set (Fin m → ℝ) :=
  {s | (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ ∑ i, c i * s i ≤ C_max}

/-- Definitional unfolding of `relaxedDesignFeasibleSet`. -/
theorem relaxedDesignFeasibleSet_def {m : ℕ} (c : Fin m → ℝ) (C_max : ℝ) :
    relaxedDesignFeasibleSet c C_max =
      {s | (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ ∑ i, c i * s i ≤ C_max} := by rfl

/-- Membership characterization for `relaxedDesignFeasibleSet`. -/
@[simp, grind =]
theorem mem_relaxedDesignFeasibleSet_iff {m : ℕ} (c : Fin m → ℝ) (C_max : ℝ) {s : Fin m → ℝ} :
    s ∈ relaxedDesignFeasibleSet c C_max ↔
      (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ ∑ i, c i * s i ≤ C_max := by rfl

/-- Convexity of the relaxed observer-design feasible set `relaxedDesignFeasibleSet c C_max`. -/
theorem convex_relaxedDesignFeasibleSet {m : ℕ} (c : Fin m → ℝ) (C_max : ℝ) :
    Convex ℝ (relaxedDesignFeasibleSet c C_max) := by
  intro x hx y hy a b ha hb hab
  rw [mem_relaxedDesignFeasibleSet_iff] at hx hy ⊢
  refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1), ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hx.1 i).2, (hy.1 i).2]
  · have hsum : ∑ i, c i * (a • x + b • y) i =
        a * (∑ i, c i * x i) + b * (∑ i, c i * y i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb,
      show a * C_max + b * C_max = C_max by linear_combination C_max * hab]

/-- Convexity of the relaxed observer-design objective on `relaxedDesignFeasibleSet c C_max`. -/
theorem convexOn_relaxedObserverObj_feasibleSet {n m : ℕ} {θ : ℝ}
    {G : Fin m → Matrix (Fin n) (Fin n) ℝ} {α β γ : ℝ} {trSigma : (Fin m → ℝ) → ℝ}
    {c : Fin m → ℝ} {C_max : ℝ} (hθ : 0 < θ) (hG : ∀ i, (G i).PosSemidef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (htr : ConvexOn ℝ {s : Fin m → ℝ | ∀ i, 0 ≤ s i} trSigma) :
    ConvexOn ℝ (relaxedDesignFeasibleSet c C_max)
      (fun s ↦ -α * Real.log (infoMatrix θ G s).det + β * trSigma s + ∑ i, γ * c i * s i) :=
  (convexOn_relaxedObserverObj hθ hG hα hβ htr).subset
    (fun _ hs i ↦ ((mem_relaxedDesignFeasibleSet_iff c C_max).mp hs).1 i |>.1)
    (convex_relaxedDesignFeasibleSet c C_max)

private lemma eventually_affine_le_of_lt_or_neg {a₀ b : ℝ} (m : ℝ)
    (hle : a₀ ≤ b) (hm : a₀ = b → m < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a₀ + t * m ≤ b := by
  by_cases heq : a₀ = b
  · filter_upwards [self_mem_nhdsWithin] with t ht
    nlinarith [hm heq, Set.mem_Ioi.mp ht]
  · have hc : ContinuousAt (fun t : ℝ ↦ a₀ + t * m) 0 := by fun_prop
    have ht : Tendsto (fun t : ℝ ↦ a₀ + t * m) (𝓝[>] 0) (𝓝 a₀) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact (ht.eventually (Iio_mem_nhds (lt_of_le_of_ne hle heq))).mono fun _ ht ↦ ht.le

private lemma eventually_mem_relaxedDesignFeasibleSet_of_slater {m : ℕ}
    {c : Fin m → ℝ} {C_max : ℝ} {s_star s₀ d : Fin m → ℝ}
    (hs_star : s_star ∈ relaxedDesignFeasibleSet c C_max)
    (hs₀ : (∀ i, 0 < s₀ i ∧ s₀ i < 1) ∧ ∑ i, c i * s₀ i < C_max)
    (hpos_dir : ∀ i, s_star i = 0 → 0 ≤ d i) (hneg_dir : ∀ i, s_star i = 1 → d i ≤ 0)
    (hbud_dir : ∑ i, c i * s_star i = C_max → ∑ i, c i * d i ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      s_star + t • (d + ε • (s₀ - s_star)) ∈ relaxedDesignFeasibleSet c C_max := by
  rw [mem_relaxedDesignFeasibleSet_iff] at hs_star
  let d_eps : Fin m → ℝ := d + ε • (s₀ - s_star)
  have hlow : ∀ i : Fin m, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ (s_star + t • d_eps) i := fun i ↦
    (eventually_affine_le_of_lt_or_neg (-d_eps i) (neg_nonpos.mpr (hs_star.1 i).1) fun hi0 ↦ by
      have hi : s_star i = 0 := neg_eq_zero.mp hi0
      simp only [d_eps, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hi, sub_zero]
      linarith [mul_pos hε (hs₀.1 i).1, hpos_dir i hi]).mono fun t ht ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢; linarith
  have hhigh : ∀ i : Fin m, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (s_star + t • d_eps) i ≤ 1 := fun i ↦
    eventually_affine_le_of_lt_or_neg (d_eps i) (hs_star.1 i).2 fun hi1 ↦ by
      simp only [d_eps, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hi1]
      linarith [mul_pos hε (sub_pos.mpr (hs₀.1 i).2), hneg_dir i hi1]
  have hbud : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∑ i, c i * (s_star + t • d_eps) i ≤ C_max := by
    simp_rw [show ∀ t : ℝ, ∑ i, c i * (s_star + t • d_eps) i =
        (∑ i, c i * s_star i) + t * (∑ i, c i * d_eps i) from fun t ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring]
    refine eventually_affine_le_of_lt_or_neg (∑ i, c i * d_eps i) hs_star.2 fun hbc ↦ ?_
    rw [show ∑ i, c i * d_eps i =
        (∑ i, c i * d i) - ε * ((∑ i, c i * s_star i) - (∑ i, c i * s₀ i)) by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [d_eps, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring, hbc]
    linarith [mul_pos hε (sub_pos.mpr hs₀.2), hbud_dir hbc]
  filter_upwards [Filter.eventually_all.mpr hlow, Filter.eventually_all.mpr hhigh, hbud]
    with t ht_low ht_high ht_bud
  exact (mem_relaxedDesignFeasibleSet_iff c C_max).mpr ⟨fun i ↦ ⟨ht_low i, ht_high i⟩, ht_bud⟩

private lemma sum_subtype_ite_eq {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (w : {j : α // P j} → ℝ) (i : α) :
    (∑ j : {j : α // P j}, if j.1 = i then w j else 0) =
      if h : P i then w ⟨i, h⟩ else 0 := by
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ (hj (Subtype.ext h)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ (hi (h ▸ j.2)).elim

private lemma kkt_box_budget_of_hasFDerivAt {m : ℕ}
    {J : (Fin m → ℝ) → ℝ} {gradJ c : Fin m → ℝ} {C_max : ℝ} {s_star : Fin m → ℝ}
    (hs_star : s_star ∈ relaxedDesignFeasibleSet c C_max)
    (hslater : ∃ s₀ : Fin m → ℝ, (∀ i, 0 < s₀ i ∧ s₀ i < 1) ∧ ∑ i, c i * s₀ i < C_max)
    (hJ_deriv : HasFDerivAt J (∑ i, gradJ i • coordProj i) s_star)
    (hmin : IsLocalMinOn J (relaxedDesignFeasibleSet c C_max) s_star) :
    ∃ (lam : ℝ) (ν_pos ν_neg : Fin m → ℝ),
      0 ≤ lam ∧ (∀ i, 0 ≤ ν_pos i) ∧ (∀ i, 0 ≤ ν_neg i) ∧
      (∀ i, gradJ i + lam * c i - ν_pos i + ν_neg i = 0) ∧
      lam * (∑ i, c i * s_star i - C_max) = 0 ∧
      (∀ i, ν_pos i * s_star i = 0) ∧ (∀ i, ν_neg i * (1 - s_star i) = 0) := by
  classical
  let g : StrongDual ℝ (Fin m → ℝ) := ∑ i, gradJ i • coordProj i
  let I_pos := {i : Fin m // s_star i = 0}
  let I_neg := {i : Fin m // s_star i = 1}
  let I_bud := {_u : Unit // ∑ i, c i * s_star i = C_max}
  let f : (I_pos ⊕ I_neg ⊕ I_bud) → StrongDual ℝ (Fin m → ℝ) :=
    Sum.elim (fun i ↦ coordProj i.1)
      (Sum.elim (fun i ↦ -coordProj i.1) (fun _ ↦ -∑ i, c i • coordProj i))
  have hfarkas : ∀ d : Fin m → ℝ, (∀ k, 0 ≤ f k d) → 0 ≤ g d := by
    intro d hd
    obtain ⟨s₀, hs₀⟩ := hslater
    have hpos_dir : ∀ i, s_star i = 0 → 0 ≤ d i := fun i hi ↦ by simpa [f] using hd (.inl ⟨i, hi⟩)
    have hneg_dir : ∀ i, s_star i = 1 → d i ≤ 0 := fun i hi ↦ by
      simpa only [f, Sum.elim_inr, Sum.elim_inl, neg_apply, coordProj_apply, neg_nonneg] using
        hd (Sum.inr (Sum.inl ⟨i, hi⟩))
    have hbud_dir : ∑ i, c i * s_star i = C_max → ∑ i, c i * d i ≤ 0 := fun hb ↦ by
      simpa only [f, Sum.elim_inr, neg_apply, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordProj_apply, neg_nonneg] using
        hd (Sum.inr (Sum.inr ⟨(), hb⟩))
    have heps : ∀ ε : ℝ, 0 < ε → 0 ≤ g (d + ε • (s₀ - s_star)) := fun ε hε ↦ by
      let d_eps := d + ε • (s₀ - s_star)
      let γ_path : ℝ → Fin m → ℝ := fun t ↦ s_star + t • d_eps
      have hγ_deriv : HasDerivAt γ_path d_eps 0 := by
        simpa only [id_eq, one_smul] using
          ((hasDerivAt_id (0 : ℝ)).smul_const d_eps).const_add s_star
      have hslope : Tendsto (fun t : ℝ ↦ (J (γ_path t) - J s_star) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 (g d_eps)) := by
        have hcomp := (by simpa [γ_path] using hJ_deriv :
          HasFDerivAt J g (γ_path 0)).comp_hasDerivAt 0 hγ_deriv
        refine ((hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field, γ_path]
      have htend_γ : Tendsto γ_path (𝓝[>] 0) (𝓝[relaxedDesignFeasibleSet c C_max] s_star) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa [γ_path] using hγ_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_mem_relaxedDesignFeasibleSet_of_slater hs_star hs₀
              hpos_dir hneg_dir hbud_dir hε⟩
      refine ge_of_tendsto hslope ?_
      filter_upwards [htend_γ.eventually hmin, self_mem_nhdsWithin] with t ht ht0
      exact div_nonneg (sub_nonneg.mpr ht) ht0.le
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (-g d) / (2 * (|g (s₀ - s_star)| + 1))
    have hden_pos : 0 < 2 * (|g (s₀ - s_star)| + 1) := by positivity
    have hε_pos : 0 < ε := div_pos (neg_pos.mpr hlt) hden_pos
    have hge := heps ε hε_pos
    rw [map_add, map_smul, smul_eq_mul] at hge
    have hmul_le : ε * |g (s₀ - s_star)| ≤ (-g d) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos zero_lt_two]
      nlinarith [abs_nonneg (g (s₀ - s_star))]
    linarith [(mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le).trans hmul_le]
  obtain ⟨mult, hmult_nn, hmult_sum⟩ :=
    Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f g hfarkas
  let lam := if h : ∑ i, c i * s_star i = C_max then mult (Sum.inr (Sum.inr ⟨(), h⟩)) else 0
  let ν_pos : Fin m → ℝ := fun i ↦ if h : s_star i = 0 then mult (Sum.inl ⟨i, h⟩) else 0
  let ν_neg : Fin m → ℝ := fun i ↦ if h : s_star i = 1 then mult (Sum.inr (Sum.inl ⟨i, h⟩)) else 0
  refine ⟨lam, ν_pos, ν_neg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [lam]; split_ifs <;> [exact hmult_nn _; exact le_rfl]
  · intro i; dsimp only [ν_pos]; split_ifs <;> [exact hmult_nn _; exact le_rfl]
  · intro i; dsimp only [ν_neg]; split_ifs <;> [exact hmult_nn _; exact le_rfl]
  · intro i
    have heval := DFunLike.congr_fun hmult_sum (Pi.single i (1 : ℝ))
    simp only [f, g, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      add_apply, neg_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, coordProj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_neg, Finset.sum_neg_distrib] at heval
    have hbud_sum : (∑ u : I_bud, mult (Sum.inr (Sum.inr u)) * c i) = lam * c i := by
      rw [← Finset.sum_mul]; congr 1
      simpa [lam] using sum_subtype_ite_eq (fun _ : Unit ↦ ∑ k, c k * s_star k = C_max)
        (fun u ↦ mult (Sum.inr (Sum.inr u))) ()
    rw [sum_subtype_ite_eq (fun k ↦ s_star k = 0) (fun j ↦ mult (Sum.inl j)),
      sum_subtype_ite_eq (fun k ↦ s_star k = 1) (fun j ↦ mult (Sum.inr (Sum.inl j))),
      hbud_sum] at heval
    linarith
  · dsimp only [lam]; split_ifs with hb <;> simp [hb]
  · intro i; dsimp only [ν_pos]; split_ifs with hi <;> simp [hi]
  · intro i; dsimp only [ν_neg]; split_ifs with hi <;> simp [hi]

/-- **KKT stationarity for relaxed observer design (repaired multiplier signs)**: at any local
or global minimizer `s_star` of the relaxed observer-design program over `[0, 1]^m` with budget
constraint `∑ i, c i * s i ≤ C_max` satisfying Slater's strict feasibility condition, there exist
multipliers `lam ≥ 0`, `ν_pos ≥ 0`, `ν_neg ≥ 0` satisfying stationarity with `-ν_pos i + ν_neg i`
and complementary slackness. -/
theorem kkt_stationarity_relaxed_observer_design {n m : ℕ} {θ : ℝ}
    {G : Fin m → Matrix (Fin n) (Fin n) ℝ} {α β γ : ℝ} {trSigma : (Fin m → ℝ) → ℝ}
    {dTrSigma c : Fin m → ℝ} {C_max : ℝ} {s_star : Fin m → ℝ}
    (hθ : 0 < θ) (hG : ∀ i, (G i).PosSemidef) (hs_star : s_star ∈ relaxedDesignFeasibleSet c C_max)
    (hslater : ∃ s₀ : Fin m → ℝ, (∀ i, 0 < s₀ i ∧ s₀ i < 1) ∧ ∑ i, c i * s₀ i < C_max)
    (htrSigma : HasFDerivAt trSigma (∑ i, dTrSigma i • coordProj i) s_star)
    (hmin : IsLocalMinOn
      (fun s ↦ -α * Real.log (infoMatrix θ G s).det + β * trSigma s + ∑ i, γ * c i * s i)
      (relaxedDesignFeasibleSet c C_max) s_star) :
    ∃ (lam : ℝ) (ν_pos ν_neg : Fin m → ℝ),
      0 ≤ lam ∧ (∀ i, 0 ≤ ν_pos i) ∧ (∀ i, 0 ≤ ν_neg i) ∧
      (∀ i, -α * Matrix.trace ((infoMatrix θ G s_star)⁻¹ * G i) +
        β * dTrSigma i + γ * c i + lam * c i - ν_pos i + ν_neg i = 0) ∧
      lam * (∑ i, c i * s_star i - C_max) = 0 ∧
      (∀ i, ν_pos i * s_star i = 0) ∧ (∀ i, ν_neg i * (1 - s_star i) = 0) := by
  let gradJ : Fin m → ℝ := fun i ↦
    -α * Matrix.trace ((infoMatrix θ G s_star)⁻¹ * G i) + β * dTrSigma i + γ * c i
  have hpos : (infoMatrix θ G s_star).PosDef := infoMatrix_posDef hθ
    (fun i ↦ ((mem_relaxedDesignFeasibleSet_iff c C_max).mp hs_star).1 i |>.1) hG
  let L_cost : StrongDual ℝ (Fin m → ℝ) := ∑ i, (γ * c i) • coordProj i
  refine kkt_box_budget_of_hasFDerivAt hs_star hslater ?_ hmin
  have h123 := (((hasFDerivAt_neg_log_det_infoMatrix_full hpos).const_mul α).fun_add
    (htrSigma.const_mul β)).fun_add ((show (fun s : Fin m → ℝ ↦ ∑ i, γ * c i * s i) = L_cost from
      funext fun s ↦ by simp only [L_cost, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, coordProj_apply]) ▸ L_cost.hasFDerivAt)
  rw [show (fun s ↦ -α * Real.log (infoMatrix θ G s).det + β * trSigma s +
      ∑ i, γ * c i * s i) = fun s ↦ α * -Real.log (infoMatrix θ G s).det +
      β * trSigma s + ∑ i, γ * c i * s i from funext fun s ↦ by ring]
  refine h123.congr_fderiv ?_
  ext d
  simp only [L_cost, add_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, coordProj_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Loewner Square-Root Monotonicity and Redesign Advantage Reduction -/

/-- Regularized denominator `max (‖G(s)^{1/2} v‖, θ^{1/2} ‖v‖)` for continuation vector `v`. -/
noncomputable def redesignDenom {n : ℕ} (θ : ℝ) (G_mat : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : ℝ :=
  max (Real.sqrt (v ⬝ᵥ (G_mat *ᵥ v))) (Real.sqrt θ * Real.sqrt (v ⬝ᵥ v))

/-- Definitional unfolding of `redesignDenom`. -/
theorem redesignDenom_def {n : ℕ} (θ : ℝ) (G_mat : Matrix (Fin n) (Fin n) ℝ) :
    redesignDenom θ G_mat =
      fun v ↦ max (Real.sqrt (v ⬝ᵥ (G_mat *ᵥ v))) (Real.sqrt θ * Real.sqrt (v ⬝ᵥ v)) := by rfl

/-- Evaluation of `redesignDenom`. -/
@[simp, grind =]
theorem redesignDenom_apply {n : ℕ} (θ : ℝ) (G_mat : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    redesignDenom θ G_mat v =
      max (Real.sqrt (v ⬝ᵥ (G_mat *ᵥ v))) (Real.sqrt θ * Real.sqrt (v ⬝ᵥ v)) := by rfl

/-- Per-continuation residual `χ_bar(s) / (a * μ) + ε_stat / max (‖G(s)^{1/2} v‖, θ^{1/2} ‖v‖)`. -/
noncomputable def redesignPointResidual {n m : ℕ} (θ : ℝ)
    (G_mat : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (χ_bar : (Fin m → ℝ) → ℝ)
    (a μ ε_stat : ℝ) (s : Fin m → ℝ) (v : Fin n → ℝ) : ℝ :=
  χ_bar s / (a * μ) + ε_stat / redesignDenom θ (G_mat s) v

/-- Definitional unfolding of `redesignPointResidual`. -/
theorem redesignPointResidual_def {n m : ℕ} (θ : ℝ)
    (G_mat : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (χ_bar : (Fin m → ℝ) → ℝ)
    (a μ ε_stat : ℝ) : redesignPointResidual θ G_mat χ_bar a μ ε_stat =
      fun s v ↦ χ_bar s / (a * μ) + ε_stat / redesignDenom θ (G_mat s) v := by rfl

/-- Evaluation of `redesignPointResidual`. -/
@[grind =]
theorem redesignPointResidual_apply {n m : ℕ} (θ : ℝ)
    (G_mat : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (χ_bar : (Fin m → ℝ) → ℝ)
    (a μ ε_stat : ℝ) (s : Fin m → ℝ) (v : Fin n → ℝ) :
    redesignPointResidual θ G_mat χ_bar a μ ε_stat s v =
      χ_bar s / (a * μ) + ε_stat / redesignDenom θ (G_mat s) v := by rfl

/-- Worst-case redesign residual `R(s)` over a tested continuation set `V`. -/
noncomputable def redesignResidual {n m : ℕ} (θ : ℝ)
    (G_mat : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (χ_bar : (Fin m → ℝ) → ℝ)
    (a μ ε_stat : ℝ) (V : Set (Fin n → ℝ)) (s : Fin m → ℝ) : ℝ :=
  χ_bar s / (a * μ) + sSup ((fun v ↦ ε_stat / redesignDenom θ (G_mat s) v) '' V)

/-- Definitional unfolding of `redesignResidual`. -/
theorem redesignResidual_def {n m : ℕ} (θ : ℝ)
    (G_mat : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (χ_bar : (Fin m → ℝ) → ℝ)
    (a μ ε_stat : ℝ) (V : Set (Fin n → ℝ)) : redesignResidual θ G_mat χ_bar a μ ε_stat V =
      fun s ↦ χ_bar s / (a * μ) + sSup ((fun v ↦ ε_stat / redesignDenom θ (G_mat s) v) '' V) := by
  rfl

/-- Evaluation of `redesignResidual`. -/
@[grind =]
theorem redesignResidual_apply {n m : ℕ} (θ : ℝ)
    (G_mat : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (χ_bar : (Fin m → ℝ) → ℝ)
    (a μ ε_stat : ℝ) (V : Set (Fin n → ℝ)) (s : Fin m → ℝ) :
    redesignResidual θ G_mat χ_bar a μ ε_stat V s =
      χ_bar s / (a * μ) + sSup ((fun v ↦ ε_stat / redesignDenom θ (G_mat s) v) '' V) := by rfl

/-- Euclidean norm of `WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)` equals `√(v ⬝ᵥ v)`. -/
theorem norm_toLp_two_eq_sqrt_dotProduct {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ = Real.sqrt (v ⬝ᵥ v) := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- For a real positive-semidefinite matrix `G_mat`, the Euclidean norm of
`(CFC.sqrt G_mat).toEuclideanLin (WithLp.toLp 2 v)` equals `√(v ⬝ᵥ (G_mat *ᵥ v))`. -/
theorem norm_toEuclideanLin_cfcSqrt_eq_sqrt_dotProduct {n : ℕ}
    {G_mat : Matrix (Fin n) (Fin n) ℝ} (hG : G_mat.PosSemidef) (v : Fin n → ℝ) :
    ‖(CFC.sqrt G_mat).toEuclideanLin (WithLp.toLp 2 v)‖ = Real.sqrt (v ⬝ᵥ (G_mat *ᵥ v)) := by
  change ‖WithLp.toLp 2 (CFC.sqrt G_mat *ᵥ v)‖ = Real.sqrt (v ⬝ᵥ (G_mat *ᵥ v))
  rw [norm_toLp_two_eq_sqrt_dotProduct]; congr 1
  have hsym : (CFC.sqrt G_mat)ᵀ = CFC.sqrt G_mat := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg G_mat)).isHermitian.eq]
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsym, Matrix.vecMul_vecMul,
    CFC.sqrt_mul_sqrt_self G_mat hG.nonneg, ← Matrix.dotProduct_mulVec]

/-- Identification of `redesignDenom θ G_mat v` with
`max ‖(CFC.sqrt G_mat).toEuclideanLin (WithLp.toLp 2 v)‖ (√θ * ‖WithLp.toLp 2 v‖)` when
`G_mat` is positive semidefinite. -/
theorem redesignDenom_eq_norm_cfcSqrt {n : ℕ} (θ : ℝ)
    {G_mat : Matrix (Fin n) (Fin n) ℝ} (hG : G_mat.PosSemidef) (v : Fin n → ℝ) :
    redesignDenom θ G_mat v = max ‖(CFC.sqrt G_mat).toEuclideanLin (WithLp.toLp 2 v)‖
      (Real.sqrt θ * ‖WithLp.toLp 2 v‖) := by
  rw [redesignDenom_apply, norm_toEuclideanLin_cfcSqrt_eq_sqrt_dotProduct hG v,
    norm_toLp_two_eq_sqrt_dotProduct v]

/-- **Loewner monotonicity of the square-root norm**: if `G₁` is positive semidefinite and
`G₂ - G₁` is positive semidefinite (`G₂ ⪰ G₁`), then
`‖(CFC.sqrt G₁).toEuclideanLin (WithLp.toLp 2 v)‖ ≤
  ‖(CFC.sqrt G₂).toEuclideanLin (WithLp.toLp 2 v)‖` for all `v : Fin n → ℝ`. -/
theorem norm_toEuclideanLin_cfcSqrt_le_of_posSemidef {n : ℕ}
    {G₁ G₂ : Matrix (Fin n) (Fin n) ℝ} (hG₁ : G₁.PosSemidef) (hloew : (G₂ - G₁).PosSemidef)
    (v : Fin n → ℝ) :
    ‖(CFC.sqrt G₁).toEuclideanLin (WithLp.toLp 2 v)‖ ≤
      ‖(CFC.sqrt G₂).toEuclideanLin (WithLp.toLp 2 v)‖ := by
  have hG₂ : G₂.PosSemidef := (show G₂ = G₁ + (G₂ - G₁) by abel) ▸ hG₁.add hloew
  rw [norm_toEuclideanLin_cfcSqrt_eq_sqrt_dotProduct hG₁ v,
    norm_toEuclideanLin_cfcSqrt_eq_sqrt_dotProduct hG₂ v]
  refine Real.sqrt_le_sqrt ?_
  have hnn := hloew.dotProduct_mulVec_nonneg v
  rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn

private lemma redesignDenom_pos {n : ℕ} {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (M : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ} (hv : δ ≤ v ⬝ᵥ v) :
    Real.sqrt θ * Real.sqrt δ ≤ redesignDenom θ M v ∧ 0 < redesignDenom θ M v := by
  have hle : Real.sqrt θ * Real.sqrt δ ≤ redesignDenom θ M v := by
    rw [redesignDenom_apply]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg θ)).trans
      (le_max_right _ _)
  exact ⟨hle, lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr hθ) (Real.sqrt_pos.mpr hδ)) hle⟩

private lemma bddAbove_redesignDenom_image {n : ℕ} {θ δ ε_stat : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hε : 0 < ε_stat) (M : Matrix (Fin n) (Fin n) ℝ) {V : Set (Fin n → ℝ)}
    (hV : ∀ v ∈ V, δ ≤ v ⬝ᵥ v) : BddAbove ((fun v ↦ ε_stat / redesignDenom θ M v) '' V) := by
  refine ⟨ε_stat / (Real.sqrt θ * Real.sqrt δ), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact div_le_div_of_nonneg_left hε.le (mul_pos (Real.sqrt_pos.mpr hθ) (Real.sqrt_pos.mpr hδ))
    (redesignDenom_pos hθ hδ M (hV v hv)).1

private lemma redesignDenom_le_of_posSemidef {n : ℕ} (θ : ℝ)
    {G₁ G₂ : Matrix (Fin n) (Fin n) ℝ} (hG : (G₂ - G₁).PosSemidef) (v : Fin n → ℝ) :
    redesignDenom θ G₁ v ≤ redesignDenom θ G₂ v := by
  have hquad : v ⬝ᵥ (G₁ *ᵥ v) ≤ v ⬝ᵥ (G₂ *ᵥ v) := by
    have hnn := hG.dotProduct_mulVec_nonneg v
    rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  simp only [redesignDenom_apply]; exact max_le_max (Real.sqrt_le_sqrt hquad) le_rfl

private lemma sSup_redesignDenom_le_of_posSemidef {n m : ℕ} {θ δ ε_stat : ℝ}
    {G_mat : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ} {V : Set (Fin n → ℝ)} {s s' : Fin m → ℝ}
    (hG : (G_mat s' - G_mat s).PosSemidef) (hθ : 0 < θ) (hδ : 0 < δ) (hε : 0 < ε_stat)
    (hV_ne : V.Nonempty) (hV_δ : ∀ v ∈ V, δ ≤ v ⬝ᵥ v) :
    sSup ((fun v ↦ ε_stat / redesignDenom θ (G_mat s') v) '' V) ≤
      sSup ((fun v ↦ ε_stat / redesignDenom θ (G_mat s) v) '' V) := by
  have hbdd := bddAbove_redesignDenom_image hθ hδ hε (G_mat s) hV_δ
  refine csSup_le (Set.Nonempty.image _ hV_ne) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (div_le_div_of_nonneg_left hε.le (redesignDenom_pos hθ hδ (G_mat s) (hV_δ v hv)).2
    (redesignDenom_le_of_posSemidef θ hG v)).trans (le_csSup hbdd ⟨v, hv, rfl⟩)

/-- Loewner dominance `(G_mat s' - G_mat s).PosSemidef` and `χ_bar s' ≤ χ_bar s` imply
`redesignResidual ... s' ≤ redesignResidual ... s`. -/
theorem redesignResidual_le_of_posSemidef {n m : ℕ} {θ : ℝ}
    {G_mat : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ} {χ_bar : (Fin m → ℝ) → ℝ}
    {a μ ε_stat : ℝ} {V : Set (Fin n → ℝ)} {s s' : Fin m → ℝ}
    (hG : (G_mat s' - G_mat s).PosSemidef) (hχ : χ_bar s' ≤ χ_bar s) (ha : 0 < a) (hμ : 0 < μ)
    (hθ : 0 < θ) (hε : 0 < ε_stat) (hV_ne : V.Nonempty) (hV_lb : ∃ δ > 0, ∀ v ∈ V, δ ≤ v ⬝ᵥ v) :
    redesignResidual θ G_mat χ_bar a μ ε_stat V s' ≤
      redesignResidual θ G_mat χ_bar a μ ε_stat V s := by
  obtain ⟨δ, hδ, hV_δ⟩ := hV_lb
  rw [redesignResidual_apply, redesignResidual_apply]
  exact add_le_add (div_le_div_of_nonneg_right hχ (mul_pos ha hμ).le)
    (sSup_redesignDenom_le_of_posSemidef hG hθ hδ hε hV_ne hV_δ)

/-- **Observer redesign to bounded advantage reduction**: when `R s' < R s` with `ρ` monotone on
`[0, ∞)` and strictly increasing on `[R s', R s]`, the worst-case distinguishing advantage over `V`
under `s'` satisfies `sSup (Adv s' '' V) ≤ ρ (R s') < ρ (R s)`. -/
theorem observer_redesign_advantage_reduction {n m : ℕ} {θ : ℝ}
    {G_mat : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ} {χ_bar : (Fin m → ℝ) → ℝ}
    {a μ ε_stat : ℝ} {V : Set (Fin n → ℝ)} {Adv : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {ρ : ℝ → ℝ} {s s' : Fin m → ℝ} (ha : 0 < a) (hμ : 0 < μ) (hθ : 0 < θ) (hε : 0 < ε_stat)
    (hχ_nn : 0 ≤ χ_bar s') (hV_ne : V.Nonempty) (hV_lb : ∃ δ > 0, ∀ v ∈ V, δ ≤ v ⬝ᵥ v)
    (hAdv : ∀ v ∈ V, Adv s' v ≤ ρ (redesignPointResidual θ G_mat χ_bar a μ ε_stat s' v))
    (hR_lt : redesignResidual θ G_mat χ_bar a μ ε_stat V s' <
      redesignResidual θ G_mat χ_bar a μ ε_stat V s) (hρ_mono : MonotoneOn ρ (Set.Ici 0))
    (hρ_strict : StrictMonoOn ρ (Set.Icc (redesignResidual θ G_mat χ_bar a μ ε_stat V s')
      (redesignResidual θ G_mat χ_bar a μ ε_stat V s))) :
    sSup (Adv s' '' V) ≤ ρ (redesignResidual θ G_mat χ_bar a μ ε_stat V s') ∧
      ρ (redesignResidual θ G_mat χ_bar a μ ε_stat V s') <
        ρ (redesignResidual θ G_mat χ_bar a μ ε_stat V s) := by
  obtain ⟨δ, hδ, hV_δ⟩ := hV_lb
  set R' := redesignResidual θ G_mat χ_bar a μ ε_stat V s'
  have hbdd := bddAbove_redesignDenom_image hθ hδ hε (G_mat s') hV_δ
  have hpt : ∀ v ∈ V, 0 ≤ redesignPointResidual θ G_mat χ_bar a μ ε_stat s' v ∧
      redesignPointResidual θ G_mat χ_bar a μ ε_stat s' v ≤ R' := fun v hv ↦ by
    have hden_pos := (redesignDenom_pos hθ hδ (G_mat s') (hV_δ v hv)).2
    refine ⟨add_nonneg (div_nonneg hχ_nn (mul_pos ha hμ).le) (div_nonneg hε.le hden_pos.le), ?_⟩
    dsimp only [R']; rw [redesignPointResidual_apply, redesignResidual_apply]; gcongr
    exact le_csSup hbdd ⟨v, hv, rfl⟩
  have ⟨v₀, hv₀⟩ := hV_ne
  have hR'_nn : 0 ≤ R' := (hpt v₀ hv₀).1.trans (hpt v₀ hv₀).2
  refine ⟨csSup_le (Set.Nonempty.image (Adv s') hV_ne) ?_,
    hρ_strict ⟨le_rfl, hR_lt.le⟩ ⟨hR_lt.le, le_rfl⟩ hR_lt⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (hAdv v hv).trans (hρ_mono (hpt v hv).1 hR'_nn (hpt v hv).2)

/-- Loewner-monotone variant of `observer_redesign_advantage_reduction` when
`(G_mat s' - G_mat s).PosSemidef` and `χ_bar s' < χ_bar s`. -/
theorem observer_redesign_advantage_reduction_of_posSemidef {n m : ℕ} {θ : ℝ}
    {G_mat : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ} {χ_bar : (Fin m → ℝ) → ℝ}
    {a μ ε_stat : ℝ} {V : Set (Fin n → ℝ)} {Adv : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {ρ : ℝ → ℝ} {s s' : Fin m → ℝ} (hG : (G_mat s' - G_mat s).PosSemidef)
    (hχ_nn : 0 ≤ χ_bar s') (hχ_lt : χ_bar s' < χ_bar s) (ha : 0 < a) (hμ : 0 < μ)
    (hθ : 0 < θ) (hε : 0 < ε_stat) (hV_ne : V.Nonempty) (hV_lb : ∃ δ > 0, ∀ v ∈ V, δ ≤ v ⬝ᵥ v)
    (hAdv : ∀ v ∈ V, Adv s' v ≤ ρ (redesignPointResidual θ G_mat χ_bar a μ ε_stat s' v))
    (hρ_mono : MonotoneOn ρ (Set.Ici 0))
    (hρ_strict : StrictMonoOn ρ (Set.Icc (redesignResidual θ G_mat χ_bar a μ ε_stat V s')
      (redesignResidual θ G_mat χ_bar a μ ε_stat V s))) :
    sSup (Adv s' '' V) ≤ ρ (redesignResidual θ G_mat χ_bar a μ ε_stat V s') ∧
      ρ (redesignResidual θ G_mat χ_bar a μ ε_stat V s') <
        ρ (redesignResidual θ G_mat χ_bar a μ ε_stat V s) := by
  obtain ⟨δ, hδ, hV_δ⟩ := hV_lb
  refine observer_redesign_advantage_reduction ha hμ hθ hε hχ_nn hV_ne ⟨δ, hδ, hV_δ⟩ hAdv ?_
    hρ_mono hρ_strict
  rw [redesignResidual_apply, redesignResidual_apply]
  exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right hχ_lt (mul_pos ha hμ))
    (sSup_redesignDenom_le_of_posSemidef hG hθ hδ hε hV_ne hV_δ)

/-- **Loewner square-root monotonicity to advantage reduction**: if `G_mat s` is positive
semidefinite and `G_mat s' - G_mat s` is positive semidefinite (`G(s') ⪰ G(s)`), then every
continuation vector satisfies `‖G(s)^{1/2} v‖ ≤ ‖G(s')^{1/2} v‖`, hence (together with
`χ_bar s' ≤ χ_bar s`) `redesignResidual ... s' ≤ redesignResidual ... s`; whenever
`redesignResidual ... s' < redesignResidual ... s`, `observer_redesign_advantage_reduction`
yields `sSup (Adv s' '' V) ≤ ρ (R(s')) < ρ (R(s))`. -/
theorem observer_redesign_advantage_reduction_of_loewner {n m : ℕ} {θ : ℝ}
    {G_mat : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ} {χ_bar : (Fin m → ℝ) → ℝ}
    {a μ ε_stat : ℝ} {V : Set (Fin n → ℝ)} {Adv : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {ρ : ℝ → ℝ} {s s' : Fin m → ℝ} (hGs : (G_mat s).PosSemidef)
    (hG : (G_mat s' - G_mat s).PosSemidef) (hχ_nn : 0 ≤ χ_bar s') (hχ_le : χ_bar s' ≤ χ_bar s)
    (ha : 0 < a) (hμ : 0 < μ) (hθ : 0 < θ) (hε : 0 < ε_stat)
    (hV_ne : V.Nonempty) (hV_lb : ∃ δ > 0, ∀ v ∈ V, δ ≤ v ⬝ᵥ v)
    (hAdv : ∀ v ∈ V, Adv s' v ≤ ρ (redesignPointResidual θ G_mat χ_bar a μ ε_stat s' v))
    (hR_lt : redesignResidual θ G_mat χ_bar a μ ε_stat V s' <
      redesignResidual θ G_mat χ_bar a μ ε_stat V s) (hρ_mono : MonotoneOn ρ (Set.Ici 0))
    (hρ_strict : StrictMonoOn ρ (Set.Icc (redesignResidual θ G_mat χ_bar a μ ε_stat V s')
      (redesignResidual θ G_mat χ_bar a μ ε_stat V s))) :
    (∀ v : Fin n → ℝ,
      ‖(CFC.sqrt (G_mat s)).toEuclideanLin (WithLp.toLp 2 v)‖ ≤
        ‖(CFC.sqrt (G_mat s')).toEuclideanLin (WithLp.toLp 2 v)‖) ∧
      redesignResidual θ G_mat χ_bar a μ ε_stat V s' ≤
        redesignResidual θ G_mat χ_bar a μ ε_stat V s ∧
      sSup (Adv s' '' V) ≤ ρ (redesignResidual θ G_mat χ_bar a μ ε_stat V s') ∧
      ρ (redesignResidual θ G_mat χ_bar a μ ε_stat V s') <
        ρ (redesignResidual θ G_mat χ_bar a μ ε_stat V s) :=
  ⟨fun v ↦ norm_toEuclideanLin_cfcSqrt_le_of_posSemidef hGs hG v,
    redesignResidual_le_of_posSemidef hG hχ_le ha hμ hθ hε hV_ne hV_lb,
    observer_redesign_advantage_reduction ha hμ hθ hε hχ_nn hV_ne hV_lb hAdv hR_lt hρ_mono
      hρ_strict⟩

end LTISensorRelaxation

end Papers.arxiv_2607_03610
