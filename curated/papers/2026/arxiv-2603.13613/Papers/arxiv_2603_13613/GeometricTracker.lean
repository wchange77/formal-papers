module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos C. Rodriguez, "Robust Sequential
   Tracking via Bounded Information Geometry and Non-Parametric Field Actions", arXiv:2603.13613
   (v1), https://arxiv.org/abs/2603.13613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13613.Defs
public import Mathlib.Analysis.Convex.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Fixed-Point Geometric Tracking Operators, Breakdown Invariance, and Droplet Containment

Formalization of the fixed-point geometric tracking operators, exact Mahalanobis cutoff,
ghost-cluster breakdown invariance across single-step, iterated Phase-2, and full three-phase
updates, unbounded sample divergence, droplet containment, Phase-2 fixed points, and
positive-definiteness preservation from Carlos C. Rodriguez, *Robust Sequential Tracking via
Bounded Information Geometry and Non-Parametric Field Actions* (`arXiv:2603.13613v1`), proved
under standard Lean axioms.
-/

public section

noncomputable section

open Filter InformationTheory Matrix MeasureTheory PaperLib PaperLib.InformationTheory
  ProbabilityTheory Real Set
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_13613

/-! ### Section 1: Definitional and Entry Lemmas -/

section DefinitionalLemmas

/-- Matrix algebraic expansion `phase1PredCov F Q Sprev = F * Sprev * Fᵀ + Q`. -/
theorem phase1PredCov_eq {nx : ℕ} (F Q Sprev : Matrix (Fin nx) (Fin nx) ℝ) :
    phase1PredCov F Q Sprev = F * Sprev * Fᵀ + Q := by
  rw [phase1PredCov_def, kalmanTimeUpdateCov_def, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one]
/-- Entry `(i, j)` of `phase1PredCov F Q Sprev`. -/
@[simp, grind =]
theorem phase1PredCov_apply {nx : ℕ} (F Q Sprev : Matrix (Fin nx) (Fin nx) ℝ) (i j : Fin nx) :
    phase1PredCov F Q Sprev i j = (F * Sprev * Fᵀ + Q) i j := by rw [phase1PredCov_eq]
/-- Entry `(i, j)` of `phase3UpdateCov H S₀ Sk`. -/
@[simp, grind =]
theorem phase3UpdateCov_apply {nx nz : ℕ} (H : Matrix (Fin nz) (Fin nx) ℝ)
    (S₀ : Matrix (Fin nx) (Fin nx) ℝ) (Sk : Matrix (Fin nz) (Fin nz) ℝ) (i j : Fin nx) :
    phase3UpdateCov H S₀ Sk i j =
      (((1 : Matrix (Fin nx) (Fin nx) ℝ) -
        ProbabilityTheory.kalmanFilterGain H Sk S₀ * H) * S₀) i j := by
  rw [phase3UpdateCov_def, kalmanMeasUpdateCov_apply]

end DefinitionalLemmas

/-! ### Section 2: Pointwise Overlap, Cutoff, and Bridge to `deltaDiv` -/

section OverlapAndCutoff

private lemma inner_toEuclideanLin_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = star u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, star_trivial, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_vecMulVec_mulVec {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    star u.ofLp ⬝ᵥ (Matrix.vecMulVec v.ofLp v.ofLp *ᵥ u.ofLp) = ⟪u, v⟫ ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum, sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Strict positivity of `pointOverlap`. -/
theorem pointOverlap_pos {d : ℕ} (δ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ y : EuclideanSpace ℝ (Fin d)) : 0 < pointOverlap δ S μ y := by
  rw [pointOverlap_def]; exact Real.exp_pos _
/-- Self-overlap equals `1`. -/
@[simp, grind =]
theorem pointOverlap_self {d : ℕ} (δ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) : pointOverlap δ S μ μ = 1 := by
  rw [pointOverlap_def, ProbabilityTheory.mahalanobisSq_self, mul_zero, Real.exp_zero]
/-- Upper bound `pointOverlap δ S μ y ≤ 1` for $\delta \in (0, 1)$ and positive-definite $S$. -/
theorem pointOverlap_le_one {d : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (μ y : EuclideanSpace ℝ (Fin d)) :
    pointOverlap δ S μ y ≤ 1 := by
  rw [pointOverlap_def, Real.exp_le_one_iff]
  nlinarith [mul_nonneg (mul_nonneg hδ.1.le (sub_pos.2 hδ.2).le)
    (ProbabilityTheory.mahalanobisSq_nonneg hS.posSemidef μ y)]
/-- Equivalence between `pointOverlap δ S μ y` and `gaussianOverlapCoeff δ y μ S S`. -/
theorem pointOverlap_eq_gaussianOverlapCoeff {d : ℕ} (δ : ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (μ y : EuclideanSpace ℝ (Fin d)) :
    pointOverlap δ S μ y = gaussianOverlapCoeff δ y μ S S := by
  rw [pointOverlap_def, ProbabilityTheory.mahalanobisSq_def,
    gaussianOverlapCoeff_same_cov δ y μ hS]
/-- For $\delta \in (0, 1)$ and $\nu, \alpha > 0$, `dropletThreshold δ ν α < 1`. -/
theorem dropletThreshold_lt_one {δ ν α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hν : 0 < ν) (hα : 0 < α) : dropletThreshold δ ν α < 1 := by
  rw [dropletThreshold_def]
  linarith [div_pos (mul_pos hδ.1 (sub_pos.2 hδ.2)) (mul_pos hν hα)]
/-- Equivalence between `dropletThreshold δ ν α ≤ A` and
$1 - \nu \alpha \frac{1 - A}{\delta(1 - \delta)} \ge 0$. -/
theorem dropletThreshold_le_iff_deltaDiv_le {δ ν α A : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hν : 0 < ν) (hα : 0 < α) :
    dropletThreshold δ ν α ≤ A ↔ 1 - ν * α * ((1 - A) / (δ * (1 - δ))) ≥ 0 := by
  have hden : 0 < δ * (1 - δ) := mul_pos hδ.1 (sub_pos.2 hδ.2)
  have hna : 0 < ν * α := mul_pos hν hα
  rw [dropletThreshold_def, ge_iff_le, sub_nonneg, ← le_div_iff₀' hna, div_le_iff₀ hden,
    one_div_mul_eq_div]
  exact sub_le_comm
/-- Measure-level bridge showing `dropletThreshold δ ν α ≤ pointOverlap δ S μ y` iff
$1 - \nu \alpha D^{(\delta)}(\mathcal{N}(y, S) \Vert \mathcal{N}(\mu, S)) \ge 0$. -/
theorem dropletThreshold_le_pointOverlap_iff_deltaDiv {d : ℕ} {δ ν α : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hν : 0 < ν) (hα : 0 < α)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (μ y : EuclideanSpace ℝ (Fin d)) :
    dropletThreshold δ ν α ≤ pointOverlap δ S μ y ↔
      1 - ν * α * deltaDiv δ (multivariateGaussian y S) (multivariateGaussian μ S) ≥ 0 := by
  rw [pointOverlap_eq_gaussianOverlapCoeff δ hS μ y,
    deltaDiv_multivariateGaussian_of_posDef hδ y μ hS hS]
  exact dropletThreshold_le_iff_deltaDiv_le hδ hν hα
/-- Positivity of `mahalanobisCutoffSq` when $\delta \in (0, 1)$ and `dropletThreshold ∈ (0, 1)`. -/
theorem mahalanobisCutoffSq_pos {δ ν α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ht₀ : 0 < dropletThreshold δ ν α) (ht₁ : dropletThreshold δ ν α < 1) :
    0 < mahalanobisCutoffSq δ ν α := by
  rw [mahalanobisCutoffSq_def]
  nlinarith [Real.log_neg ht₀ ht₁, div_pos zero_lt_two (mul_pos hδ.1 (sub_pos.2 hδ.2))]
/-- Nonnegativity of `dropletPointWeight`. -/
theorem dropletPointWeight_nonneg {d : ℕ} (δ ν α : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ y : EuclideanSpace ℝ (Fin d)) : 0 ≤ dropletPointWeight δ ν α S μ y := by
  rw [dropletPointWeight_def]; split_ifs <;> [exact le_rfl; exact (pointOverlap_pos δ S μ y).le]
/-- Upper bound `dropletPointWeight δ ν α S μ y ≤ 1`. -/
theorem dropletPointWeight_le_one {d : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (ν α : ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (μ y : EuclideanSpace ℝ (Fin d)) :
    dropletPointWeight δ ν α S μ y ≤ 1 := by
  rw [dropletPointWeight_def]
  split_ifs <;> [exact zero_le_one; exact pointOverlap_le_one hδ hS μ y]
/-- Exact truncation characterization: `dropletPointWeight δ ν α S μ y = 0` iff
`mahalanobisCutoffSq δ ν α < ProbabilityTheory.mahalanobisSq μ S y`. -/
theorem dropletPointWeight_eq_zero_iff {d : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ν α : ℝ} (ht : 0 < dropletThreshold δ ν α)
    (S : Matrix (Fin d) (Fin d) ℝ) (μ y : EuclideanSpace ℝ (Fin d)) :
    dropletPointWeight δ ν α S μ y = 0 ↔
      mahalanobisCutoffSq δ ν α < ProbabilityTheory.mahalanobisSq μ S y := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have h0 : dropletPointWeight δ ν α S μ y = 0 ↔
      pointOverlap δ S μ y < dropletThreshold δ ν α := by
    rw [dropletPointWeight_def]; split_ifs with hlt
    · exact ⟨fun _ ↦ hlt, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ False.elim ((pointOverlap_pos δ S μ y).ne' h), fun h ↦ False.elim (hlt h)⟩
  have hc : -(1 / 2) * δ * (1 - δ) < 0 := by nlinarith [hδ.1, h1δ]
  have hsimp : -(1 / 2) * δ * (1 - δ) *
      (-(2 / (δ * (1 - δ))) * Real.log (dropletThreshold δ ν α)) =
      Real.log (dropletThreshold δ ν α) := by field_simp [hδ.1.ne', h1δ.ne']
  rw [h0, pointOverlap_def, ← Real.lt_log_iff_exp_lt ht, mahalanobisCutoffSq_def]
  nth_rw 1 [← hsimp]
  constructor <;> intro h
  · exact lt_of_mul_lt_mul_of_nonpos_left h hc.le
  · exact mul_lt_mul_of_neg_left h hc
/-- Nonnegativity of `dropletTotalWeight`. -/
theorem dropletTotalWeight_nonneg {n d : ℕ} (δ ν α : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ dropletTotalWeight δ ν α S μ Y := by
  rw [dropletTotalWeight_def]
  exact Finset.sum_nonneg fun i _ ↦ dropletPointWeight_nonneg δ ν α S μ (Y i)
/-- Positive semidefiniteness of `Matrix.vecMulVec u.ofLp u.ofLp`. -/
theorem posSemidef_vecMulVec_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec u.ofLp u.ofLp).PosSemidef := by
  have hsymm : (Matrix.vecMulVec u.ofLp u.ofLp).IsHermitian := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  rw [dotProduct_vecMulVec_mulVec (WithLp.toLp 2 x) u]; exact sq_nonneg _
/-- Positive semidefiniteness of `phase1PredCov` for positive-semidefinite covariances. -/
theorem posSemidef_phase1PredCov {nx : ℕ} (F : Matrix (Fin nx) (Fin nx) ℝ)
    {Q Sprev : Matrix (Fin nx) (Fin nx) ℝ} (hS : Sprev.PosSemidef) (hQ : Q.PosSemidef) :
    (phase1PredCov F Q Sprev).PosSemidef := by
  rw [phase1PredCov_def]; exact posSemidef_kalmanTimeUpdateCov F 1 hS hQ
/-- Positive definiteness of `phase1PredCov F Q Sprev` for invertible `F` and `Sprev.PosDef`. -/
theorem posDef_phase1PredCov_of_isUnit {nx : ℕ} {F Q Sprev : Matrix (Fin nx) (Fin nx) ℝ}
    (hF : IsUnit F) (hS : Sprev.PosDef) (hQ : Q.PosSemidef) :
    (phase1PredCov F Q Sprev).PosDef := by
  rw [phase1PredCov_eq]
  have hsymm : (F * Sprev * Fᵀ + Q).IsHermitian :=
    ((hS.posSemidef.mul_mul_conjTranspose_same F).add hQ).isHermitian
  have hFT_det : IsUnit Fᵀ.det := by
    simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det F).1 hF
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hFTv : Fᵀ *ᵥ v ≠ 0 := fun hzero ↦ hv <| by
    rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul Fᵀ hFT_det,
      ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
  have hquad1 : star v ⬝ᵥ ((F * Sprev * Fᵀ) *ᵥ v) =
      star (Fᵀ *ᵥ v) ⬝ᵥ (Sprev *ᵥ (Fᵀ *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]; simp
  rw [Matrix.add_mulVec, dotProduct_add, hquad1]
  exact add_pos_of_pos_of_nonneg (hS.dotProduct_mulVec_pos hFTv) (hQ.dotProduct_mulVec_nonneg v)

end OverlapAndCutoff

/-! ### Section 3: Ghost-Cluster Breakdown Invariance -/

section BreakdownInvariance

/-- **Ghost-cluster total-weight invariance** under outliers exceeding `mahalanobisCutoffSq`. -/
theorem dropletTotalWeight_append_ghosts {n m d : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ν α : ℝ} (ht : 0 < dropletThreshold δ ν α)
    (S : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (Yvalid : Fin n → EuclideanSpace ℝ (Fin d)) (Yghost : Fin m → EuclideanSpace ℝ (Fin d))
    (hghost : ∀ j : Fin m,
      mahalanobisCutoffSq δ ν α < ProbabilityTheory.mahalanobisSq μ S (Yghost j)) :
    dropletTotalWeight δ ν α S μ (Fin.append Yvalid Yghost) =
      dropletTotalWeight δ ν α S μ Yvalid := by
  rw [dropletTotalWeight_def, dropletTotalWeight_def, Fin.sum_univ_add]
  have hzero : ∀ j : Fin m, dropletPointWeight δ ν α S μ (Yghost j) = 0 :=
    fun j ↦ (dropletPointWeight_eq_zero_iff hδ ht S μ (Yghost j)).2 (hghost j)
  simp [Fin.append_left, Fin.append_right, hzero]

/-- **Ghost-cluster mean invariance** under outliers exceeding `mahalanobisCutoffSq`. -/
theorem dropletUpdateMean_append_ghosts {n m d : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ν α : ℝ} (ht : 0 < dropletThreshold δ ν α)
    (S : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (Yvalid : Fin n → EuclideanSpace ℝ (Fin d)) (Yghost : Fin m → EuclideanSpace ℝ (Fin d))
    (hghost : ∀ j : Fin m,
      mahalanobisCutoffSq δ ν α < ProbabilityTheory.mahalanobisSq μ S (Yghost j)) :
    dropletUpdateMean δ ν α S μ (Fin.append Yvalid Yghost) =
      dropletUpdateMean δ ν α S μ Yvalid := by
  have hW := dropletTotalWeight_append_ghosts hδ ht S μ Yvalid Yghost hghost
  have hzero : ∀ j : Fin m, dropletPointWeight δ ν α S μ (Yghost j) = 0 :=
    fun j ↦ (dropletPointWeight_eq_zero_iff hδ ht S μ (Yghost j)).2 (hghost j)
  have hsum : ∑ i : Fin (n + m),
      dropletPointWeight δ ν α S μ (Fin.append Yvalid Yghost i) • Fin.append Yvalid Yghost i =
      ∑ i : Fin n, dropletPointWeight δ ν α S μ (Yvalid i) • Yvalid i := by
    rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right, hzero]
  rw [dropletUpdateMean_def, dropletUpdateMean_def, hW, hsum]

/-- **Ghost-cluster covariance invariance** under outliers exceeding `mahalanobisCutoffSq`. -/
theorem dropletUpdateCov_append_ghosts {n m d : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ν α : ℝ} (ht : 0 < dropletThreshold δ ν α)
    (S Rmin : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (Yvalid : Fin n → EuclideanSpace ℝ (Fin d)) (Yghost : Fin m → EuclideanSpace ℝ (Fin d))
    (hghost : ∀ j : Fin m,
      mahalanobisCutoffSq δ ν α < ProbabilityTheory.mahalanobisSq μ S (Yghost j)) :
    dropletUpdateCov δ ν α S Rmin μ (Fin.append Yvalid Yghost) =
      dropletUpdateCov δ ν α S Rmin μ Yvalid := by
  have hW := dropletTotalWeight_append_ghosts hδ ht S μ Yvalid Yghost hghost
  have hmean := dropletUpdateMean_append_ghosts hδ ht S μ Yvalid Yghost hghost
  have hzero : ∀ j : Fin m, dropletPointWeight δ ν α S μ (Yghost j) = 0 :=
    fun j ↦ (dropletPointWeight_eq_zero_iff hδ ht S μ (Yghost j)).2 (hghost j)
  rw [dropletUpdateCov_def, dropletUpdateCov_def]; dsimp only; rw [hW, hmean]; split_ifs
  · rfl
  · let f : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
      Matrix.vecMulVec (y - dropletUpdateMean δ ν α S μ Yvalid).ofLp
        (y - dropletUpdateMean δ ν α S μ Yvalid).ofLp
    have hsum : ∑ i : Fin (n + m),
        dropletPointWeight δ ν α S μ (Fin.append Yvalid Yghost i) •
          f (Fin.append Yvalid Yghost i) =
        ∑ i : Fin n, dropletPointWeight δ ν α S μ (Yvalid i) • f (Yvalid i) := by
      rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right, hzero]
    rw [hsum]

/-- **Iterated Phase-2 breakdown invariance** across intermediate iterates `s < k`. -/
theorem phase2Iterate_append_ghosts {n m d : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ν α : ℝ} (ht : 0 < dropletThreshold δ ν α) (Rmin : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (Yvalid : Fin n → EuclideanSpace ℝ (Fin d)) (Yghost : Fin m → EuclideanSpace ℝ (Fin d))
    (k : ℕ)
    (hghost : ∀ s < k, ∀ j : Fin m,
      let st := phase2Iterate δ ν α Rmin Yvalid s (μ, S)
      mahalanobisCutoffSq δ ν α < ProbabilityTheory.mahalanobisSq st.1 st.2 (Yghost j)) :
    phase2Iterate δ ν α Rmin (Fin.append Yvalid Yghost) k (μ, S) =
      phase2Iterate δ ν α Rmin Yvalid k (μ, S) := by
  induction k with
  | zero => simp [phase2Iterate_def]
  | succ k ih =>
    have hprev := ih (fun s hs ↦ hghost s (Nat.lt_succ_of_lt hs))
    rw [phase2Iterate_def, phase2Iterate_def, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ← phase2Iterate_def, ← phase2Iterate_def, hprev]
    set st := phase2Iterate δ ν α Rmin Yvalid k (μ, S)
    have hk := hghost k (Nat.lt_succ_self k)
    rw [phase2Step_def, phase2Step_def,
      dropletUpdateMean_append_ghosts hδ ht st.2 st.1 Yvalid Yghost hk,
      dropletUpdateCov_append_ghosts hδ ht st.2 Rmin st.1 Yvalid Yghost hk]

/-- **Full three-phase tracker breakdown invariance** across all `k` Phase-2 iterates. -/
theorem geometricTrackerStep_append_ghosts {n m nx nz : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ν α : ℝ} (ht : 0 < dropletThreshold δ ν α)
    (F Q : Matrix (Fin nx) (Fin nx) ℝ) (H : Matrix (Fin nz) (Fin nx) ℝ)
    (Rmin : Matrix (Fin nz) (Fin nz) ℝ) (k : ℕ)
    (μprev : EuclideanSpace ℝ (Fin nx)) (Sprev : Matrix (Fin nx) (Fin nx) ℝ)
    (Yvalid : Fin n → EuclideanSpace ℝ (Fin nz)) (Yghost : Fin m → EuclideanSpace ℝ (Fin nz))
    (hghost : ∀ s < k, ∀ j : Fin m,
      let μ₀ := phase1PredMean F μprev; let S₀ := phase1PredCov F Q Sprev
      let st := phase2Iterate δ ν α Rmin Yvalid s (H.toEuclideanLin μ₀, H * S₀ * Hᵀ)
      mahalanobisCutoffSq δ ν α < ProbabilityTheory.mahalanobisSq st.1 st.2 (Yghost j)) :
    geometricTrackerStep δ ν α F Q H Rmin k μprev Sprev (Fin.append Yvalid Yghost) =
      geometricTrackerStep δ ν α F Q H Rmin k μprev Sprev Yvalid := by
  rw [geometricTrackerStep_def, geometricTrackerStep_def]; dsimp only
  rw [phase2Iterate_append_ghosts hδ ht Rmin _ _ Yvalid Yghost k hghost]

end BreakdownInvariance

/-! ### Section 4: Unbounded Divergence vs. Bounded Droplet Containment -/

section DivergenceAndContainment

private lemma sq_inner_le_quad_mul_mahalanobisForm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (u z : EuclideanSpace ℝ (Fin d)) :
    ⟪u, z⟫ ^ 2 ≤
      (star u.ofLp ⬝ᵥ (S *ᵥ u.ofLp)) * ProbabilityTheory.mahalanobisForm S z := by
  set R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR_det : IsUnit R.det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hS.det_pos; rw [← hR_sq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp
  have hR_symm : Rᵀ = R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_psd.isHermitian.eq
  have hinner : ⟪u, z⟫ = ⟪R.toEuclideanLin u, R⁻¹.toEuclideanLin z⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
    change z.ofLp ⬝ᵥ u.ofLp = (R⁻¹ *ᵥ z.ofLp) ⬝ᵥ (R *ᵥ u.ofLp)
    rw [dotProduct_comm (R⁻¹ *ᵥ z.ofLp), ← hR_symm, Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hR_symm,
      Matrix.mul_nonsing_inv R hR_det, Matrix.vecMul_one, dotProduct_comm]
  have hnorm1 : ‖R.toEuclideanLin u‖ ^ 2 = star u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_eq_dotProduct]
    simp only [star_trivial, Matrix.toLpLin_apply]
    calc (R *ᵥ u.ofLp) ⬝ᵥ (R *ᵥ u.ofLp)
        = (u.ofLp ᵥ* R) ⬝ᵥ (R *ᵥ u.ofLp) := by
            conv_lhs => lhs; rw [← hR_symm, Matrix.mulVec_transpose]
      _ = ((u.ofLp ᵥ* R) ᵥ* R) ⬝ᵥ u.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = (u.ofLp ᵥ* S) ⬝ᵥ u.ofLp := by rw [Matrix.vecMul_vecMul, hR_sq]
      _ = u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) := (Matrix.dotProduct_mulVec _ _ _).symm
  have hcs := real_inner_mul_inner_self_le (R.toEuclideanLin u) (R⁻¹.toEuclideanLin z)
  rwa [← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← hinner, hnorm1,
    (ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS z).symm] at hcs

/-- **Exact centroid drag of the unconstrained sample mean** under an appended ghost cluster. -/
theorem unconstrainedSampleMean_append_eq {n m d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (Yvalid : Fin n → EuclideanSpace ℝ (Fin d)) (Yghost : Fin m → EuclideanSpace ℝ (Fin d)) :
    unconstrainedSampleMean (Fin.append Yvalid Yghost) =
      ((n : ℝ) / (n + m)) • unconstrainedSampleMean Yvalid +
        ((m : ℝ) / (n + m)) • unconstrainedSampleMean Yghost := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [unconstrainedSampleMean_def, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Nat.cast_add, smul_add, smul_smul]
  congr 2
  · field_simp [hn']
  · field_simp [hm']

/-- **Unbounded breakdown of the unconstrained sample mean** as a single outlier escapes. -/
theorem norm_unconstrainedSampleMean_append_single_tendsto_atTop {n d : ℕ}
    (Yvalid : Fin n → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    Tendsto
      (fun R : ℝ ↦ ‖unconstrainedSampleMean (Fin.append Yvalid (fun _ : Fin 1 ↦ R • u))‖)
      atTop atTop := by
  set S_valid : EuclideanSpace ℝ (Fin d) := ∑ i : Fin n, Yvalid i
  rw [tendsto_atTop_atTop]; intro b
  refine ⟨(n + 1 : ℝ) * max b 0 + ‖S_valid‖, fun R hR ↦ ?_⟩
  have hmax_nn : 0 ≤ max b 0 := le_max_right b 0
  have hR_nn : 0 ≤ R := by nlinarith [norm_nonneg S_valid]
  have htri : R - ‖S_valid‖ ≤ ‖S_valid + R • u‖ := by
    have h := norm_sub_norm_le (R • u) (-S_valid)
    rwa [norm_neg, sub_neg_eq_add, add_comm, norm_smul, Real.norm_of_nonneg hR_nn,
      hu, mul_one] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum_eq :
      ‖unconstrainedSampleMean (Fin.append Yvalid (fun _ : Fin 1 ↦ R • u))‖ =
        ((n + 1 : ℝ)⁻¹) * ‖S_valid + R • u‖ := by
    rw [unconstrainedSampleMean_def, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_one, Nat.cast_add, Nat.cast_one,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]; rfl
  rw [hsum_eq]
  calc b ≤ max b 0 := le_max_left b 0
    _ = ((n + 1 : ℝ)⁻¹) * ((n + 1 : ℝ) * max b 0) := by field_simp [hn_pos.ne']
    _ ≤ ((n + 1 : ℝ)⁻¹) * (R - ‖S_valid‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hn_pos.le)
    _ ≤ ((n + 1 : ℝ)⁻¹) * ‖S_valid + R • u‖ :=
      mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hn_pos.le)

/-- **Unbounded quadratic divergence of the unconstrained sample covariance** for `n ≥ 1`. -/
theorem tendsto_unconstrainedSampleCov_quad_atTop {n d : ℕ} (hn : 0 < n)
    (Rmin : Matrix (Fin d) (Fin d) ℝ) (Yvalid : Fin n → EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    Tendsto
      (fun R : ℝ ↦
        star u.ofLp ⬝ᵥ
          (unconstrainedSampleCov Rmin (Fin.append Yvalid (fun _ : Fin 1 ↦ R • u)) *ᵥ u.ofLp))
      atTop atTop := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hu_sq : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hle : ∀ R : ℝ,
      ((n + 1 : ℝ)⁻¹ * (1 / 2 : ℝ)) * (R - ⟪u, Yvalid i₀⟫) ^ 2 +
          star u.ofLp ⬝ᵥ (Rmin *ᵥ u.ofLp) ≤
        star u.ofLp ⬝ᵥ
          (unconstrainedSampleCov Rmin
            (Fin.append Yvalid (fun _ : Fin 1 ↦ R • u)) *ᵥ u.ofLp) := by
    intro R
    set Y := Fin.append Yvalid (fun _ : Fin 1 ↦ R • u)
    set μ_bar := unconstrainedSampleMean Y
    have hquad :
        star u.ofLp ⬝ᵥ (unconstrainedSampleCov Rmin Y *ᵥ u.ofLp) =
          ((n + 1 : ℝ)⁻¹) * (∑ i : Fin (n + 1), ⟪u, Y i - μ_bar⟫ ^ 2) +
            star u.ofLp ⬝ᵥ (Rmin *ᵥ u.ofLp) := by
      rw [unconstrainedSampleCov_def]; dsimp only
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      congr 2; rw [Matrix.sum_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ ↦ dotProduct_vecMulVec_mulVec u (Y i - μ_bar)
    have hsplit : ∑ i : Fin (n + 1), ⟪u, Y i - μ_bar⟫ ^ 2 =
        (∑ i : Fin n, ⟪u, Yvalid i - μ_bar⟫ ^ 2) + ⟪u, R • u - μ_bar⟫ ^ 2 := by
      rw [Fin.sum_univ_add, Fin.sum_univ_one]; simp [Y]
    have hsingle : ⟪u, Yvalid i₀ - μ_bar⟫ ^ 2 ≤ ∑ i : Fin n, ⟪u, Yvalid i - μ_bar⟫ ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin n ↦ ⟪u, Yvalid i - μ_bar⟫ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    have hdiff_eq : ⟪u, R • u - μ_bar⟫ - ⟪u, Yvalid i₀ - μ_bar⟫ = R - ⟪u, Yvalid i₀⟫ := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right, inner_sub_right, real_inner_smul_right,
        hu_sq, mul_one]
    have hsq_bound :
        (1 / 2 : ℝ) * (R - ⟪u, Yvalid i₀⟫) ^ 2 ≤ ∑ i : Fin (n + 1), ⟪u, Y i - μ_bar⟫ ^ 2 := by
      rw [← hdiff_eq]; nlinarith [sq_nonneg (⟪u, R • u - μ_bar⟫ + ⟪u, Yvalid i₀ - μ_bar⟫)]
    rw [hquad]
    refine add_le_add_left ?_ (star u.ofLp ⬝ᵥ (Rmin *ᵥ u.ofLp))
    calc ((n + 1 : ℝ)⁻¹ * (1 / 2 : ℝ)) * (R - ⟪u, Yvalid i₀⟫) ^ 2
        = (n + 1 : ℝ)⁻¹ * ((1 / 2 : ℝ) * (R - ⟪u, Yvalid i₀⟫) ^ 2) := by ring
      _ ≤ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), ⟪u, Y i - μ_bar⟫ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_bound (by positivity)
  have hsub : Tendsto (fun R : ℝ ↦ R - ⟪u, Yvalid i₀⟫) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b + ⟪u, Yvalid i₀⟫, fun R hR ↦ by linarith⟩
  exact tendsto_atTop_mono hle
    (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub).const_mul_atTop
      (by positivity) |>.atTop_add tendsto_const_nhds)

/-- Convexity of `y ↦ ProbabilityTheory.mahalanobisSq μ S y` for positive-definite $S$. -/
theorem convexOn_mahalanobisSq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun y ↦ ProbabilityTheory.mahalanobisSq μ S y) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set A := S⁻¹.toEuclideanLin
  have hA_symm : ∀ u v : EuclideanSpace ℝ (Fin d), ⟪u, A v⟫ = ⟪v, A u⟫ := fun u v ↦ by
    rw [real_inner_comm, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hS.inv.isHermitian.eq]
  have hA_nn : ∀ u : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪u, A u⟫ := fun u ↦ by
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact hS.inv.posSemidef.dotProduct_mulVec_nonneg u.ofLp
  set u := x - μ; set v := y - μ
  have huv_sub : (a • x + b • y) - μ = a • u + b • v := by
    calc (a • x + b • y) - μ = (a • x + b • y) - (a + b) • μ := by rw [hab, one_smul]
      _ = a • (x - μ) + b • (y - μ) := by simp only [add_smul, smul_sub]; abel
  have hexp1 : ⟪a • u + b • v, A (a • u + b • v)⟫ =
      a ^ 2 * ⟪u, A u⟫ + 2 * a * b * ⟪u, A v⟫ + b ^ 2 * ⟪v, A v⟫ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, hA_symm v u]; ring
  have hexp2 : ⟪u - v, A (u - v)⟫ = ⟪u, A u⟫ - 2 * ⟪u, A v⟫ + ⟪v, A v⟫ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hA_symm v u]; ring
  have hdiff : (a + b) * (a * ⟪u, A u⟫ + b * ⟪v, A v⟫) - ⟪a • u + b • v, A (a • u + b • v)⟫ =
      (a * b) * ⟪u - v, A (u - v)⟫ := by rw [hexp1, hexp2]; ring
  rw [hab, one_mul] at hdiff
  have hdiff_nn : 0 ≤ a * ⟪u, A u⟫ + b * ⟪v, A v⟫ - ⟪a • u + b • v, A (a • u + b • v)⟫ := by
    rw [hdiff]; exact mul_nonneg (mul_nonneg ha hb) (hA_nn (u - v))
  dsimp only
  rw [ProbabilityTheory.mahalanobisSq_def, ProbabilityTheory.mahalanobisSq_def,
    ProbabilityTheory.mahalanobisSq_def, huv_sub]
  change ⟪a • u + b • v, A (a • u + b • v)⟫ ≤ a * ⟪u, A u⟫ + b * ⟪v, A v⟫
  linarith

/-- **Active droplet containment (squared-Mahalanobis form)**: `dropletUpdateMean δ ν α S μ Y`
satisfies `ProbabilityTheory.mahalanobisSq μ S _ ≤ mahalanobisCutoffSq δ ν α`. -/
theorem mahalanobisSq_dropletUpdateMean_le {n d : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ν α : ℝ} (ht₀ : 0 < dropletThreshold δ ν α) (ht₁ : dropletThreshold δ ν α < 1)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (μ : EuclideanSpace ℝ (Fin d))
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.mahalanobisSq μ S (dropletUpdateMean δ ν α S μ Y) ≤
      mahalanobisCutoffSq δ ν α := by
  have hcut_pos : 0 < mahalanobisCutoffSq δ ν α := mahalanobisCutoffSq_pos hδ ht₀ ht₁
  rw [dropletUpdateMean_def]; split_ifs with hW0
  · rw [ProbabilityTheory.mahalanobisSq_self]; exact hcut_pos.le
  · set W : ℝ := dropletTotalWeight δ ν α S μ Y
    have hW_pos : 0 < W := lt_of_le_of_ne (dropletTotalWeight_nonneg δ ν α S μ Y) (Ne.symm hW0)
    let w : Fin n → ℝ := fun i ↦ dropletPointWeight δ ν α S μ (Y i) / W
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i :=
      fun i _ ↦ div_nonneg (dropletPointWeight_nonneg δ ν α S μ (Y i)) hW_pos.le
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), w i = 1 := by
      simp only [w, ← Finset.sum_div, ← dropletTotalWeight_def]; exact div_self hW_pos.ne'
    have hcomb : W⁻¹ • ∑ i : Fin n, dropletPointWeight δ ν α S μ (Y i) • Y i =
        ∑ i ∈ (Finset.univ : Finset (Fin n)), w i • Y i := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [w]; rw [smul_smul, div_eq_inv_mul]
    rw [hcomb]
    refine ((convexOn_mahalanobisSq hS μ).map_sum_le (p := Y) hw_nn hw_sum
      (fun _ _ ↦ Set.mem_univ _)).trans ?_
    calc ∑ i : Fin n, w i * ProbabilityTheory.mahalanobisSq μ S (Y i)
        ≤ ∑ i : Fin n, w i * mahalanobisCutoffSq δ ν α := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hwi : dropletPointWeight δ ν α S μ (Y i) = 0
          · simp [w, hwi]
          · exact mul_le_mul_of_nonneg_left
              (le_of_not_gt ((dropletPointWeight_eq_zero_iff hδ ht₀ S μ (Y i)).not.1 hwi))
              (hw_nn i (Finset.mem_univ i))
      _ = mahalanobisCutoffSq δ ν α := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- **Active droplet containment (Mahalanobis-ball form)**: `dropletUpdateMean δ ν α S μ Y` lies
in `EuclideanSpace.mahalanobisBall (Real.sqrt (mahalanobisCutoffSq δ ν α)) μ S⁻¹`. -/
theorem dropletUpdateMean_mem_mahalanobisBall {n d : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ν α : ℝ} (ht₀ : 0 < dropletThreshold δ ν α)
    (ht₁ : dropletThreshold δ ν α < 1) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    dropletUpdateMean δ ν α S μ Y ∈
      EuclideanSpace.mahalanobisBall (Real.sqrt (mahalanobisCutoffSq δ ν α)) μ S⁻¹ := by
  rw [EuclideanSpace.mem_mahalanobisBall_iff, EuclideanSpace.mahalanobisNormSq_eq_inner,
    ← ProbabilityTheory.mahalanobisSq_def, Real.sq_sqrt (mahalanobisCutoffSq_pos hδ ht₀ ht₁).le]
  exact mahalanobisSq_dropletUpdateMean_le hδ ht₀ ht₁ hS μ Y

/-- **Bounded droplet covariance compression**: the directional quadratic form of
`dropletUpdateCov δ ν α S Rmin μ Y` is bounded uniformly by
`max 1 (mahalanobisCutoffSq δ ν α) * (star u.ofLp ⬝ᵥ (S *ᵥ u.ofLp)) +
star u.ofLp ⬝ᵥ (Rmin *ᵥ u.ofLp)`. -/
theorem dropletUpdateCov_quad_le {n d : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ν α : ℝ} (ht₀ : 0 < dropletThreshold δ ν α)
    {S Rmin : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hRmin : Rmin.PosSemidef)
    (μ : EuclideanSpace ℝ (Fin d)) (Y : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    star u.ofLp ⬝ᵥ (dropletUpdateCov δ ν α S Rmin μ Y *ᵥ u.ofLp) ≤
      max 1 (mahalanobisCutoffSq δ ν α) * (star u.ofLp ⬝ᵥ (S *ᵥ u.ofLp)) +
        star u.ofLp ⬝ᵥ (Rmin *ᵥ u.ofLp) := by
  set qS : ℝ := star u.ofLp ⬝ᵥ (S *ᵥ u.ofLp)
  set qR : ℝ := star u.ofLp ⬝ᵥ (Rmin *ᵥ u.ofLp)
  have hqS_nn : 0 ≤ qS := hS.posSemidef.dotProduct_mulVec_nonneg u.ofLp
  have hqR_nn : 0 ≤ qR := hRmin.dotProduct_mulVec_nonneg u.ofLp
  rw [dropletUpdateCov_def]; dsimp only; split_ifs with hW0
  · nlinarith [le_max_left 1 (mahalanobisCutoffSq δ ν α)]
  · set W : ℝ := dropletTotalWeight δ ν α S μ Y
    set w : Fin n → ℝ := fun i ↦ dropletPointWeight δ ν α S μ (Y i)
    set μ_next : EuclideanSpace ℝ (Fin d) := dropletUpdateMean δ ν α S μ Y
    have hW_pos : 0 < W := lt_of_le_of_ne (dropletTotalWeight_nonneg δ ν α S μ Y) (Ne.symm hW0)
    have hW_eq : ∑ i : Fin n, w i = W := (dropletTotalWeight_def δ ν α S μ Y).symm
    have hμ_next : μ_next = W⁻¹ • ∑ i : Fin n, w i • Y i := by
      dsimp only [μ_next]; rw [dropletUpdateMean_def]; exact ite_eq_right hW0
    have hquad_cov :
        star u.ofLp ⬝ᵥ
            ((W⁻¹ • ∑ i : Fin n, w i •
              Matrix.vecMulVec (Y i - μ_next).ofLp (Y i - μ_next).ofLp + Rmin) *ᵥ u.ofLp) =
          W⁻¹ * (∑ i : Fin n, w i * ⟪u, Y i - μ_next⟫ ^ 2) + qR := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 2; rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec]
    have hsum_w_sub : ∑ i : Fin n, w i * ⟪u, Y i - μ_next⟫ = 0 := by
      have hsum_w : (∑ i : Fin n, w i) • μ_next = ∑ i : Fin n, w i • Y i := by
        rw [hW_eq, hμ_next, smul_smul, mul_inv_cancel₀ hW_pos.ne', one_smul]
      have hvec : ∑ i : Fin n, w i • (Y i - μ_next) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, sub_self]
      calc ∑ i : Fin n, w i * ⟪u, Y i - μ_next⟫
          = ∑ i : Fin n, ⟪u, w i • (Y i - μ_next)⟫ :=
              Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
        _ = ⟪u, ∑ i : Fin n, w i • (Y i - μ_next)⟫ := (inner_sum _ _ _).symm
        _ = 0 := by rw [hvec, inner_zero_right]
    have hvar_red :
        ∑ i : Fin n, w i * ⟪u, Y i - μ_next⟫ ^ 2 ≤ ∑ i : Fin n, w i * ⟪u, Y i - μ⟫ ^ 2 := by
      have hid :
          ∑ i : Fin n, w i * ⟪u, Y i - μ⟫ ^ 2 =
            (∑ i : Fin n, w i * ⟪u, Y i - μ_next⟫ ^ 2) +
              2 * ⟪u, μ_next - μ⟫ * (∑ i : Fin n, w i * ⟪u, Y i - μ_next⟫) +
              W * ⟪u, μ_next - μ⟫ ^ 2 := by
        rw [← hW_eq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show Y i - μ = (Y i - μ_next) + (μ_next - μ) from (sub_add_sub_cancel _ _ _).symm,
          inner_add_right]; ring
      rw [hsum_w_sub, mul_zero, add_zero] at hid
      nlinarith [mul_nonneg hW_pos.le (sq_nonneg ⟪u, μ_next - μ⟫)]
    have hpoint_bound :
        ∑ i : Fin n, w i * ⟪u, Y i - μ⟫ ^ 2 ≤ W * (mahalanobisCutoffSq δ ν α * qS) := by
      rw [← hW_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hwi_nn : 0 ≤ w i := dropletPointWeight_nonneg δ ν α S μ (Y i)
      by_cases hwi : w i = 0
      · simp [hwi]
      · have hmah_le := le_of_not_gt ((dropletPointWeight_eq_zero_iff hδ ht₀ S μ (Y i)).not.1 hwi)
        have hcs : ⟪u, Y i - μ⟫ ^ 2 ≤ qS * ProbabilityTheory.mahalanobisSq μ S (Y i) := by
          rw [ProbabilityTheory.mahalanobisSq_eq_mahalanobisForm]
          exact sq_inner_le_quad_mul_mahalanobisForm hS u (Y i - μ)
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [mul_le_mul_of_nonneg_left hmah_le hqS_nn]) hwi_nn
    rw [hquad_cov]
    have hstep1 :
        W⁻¹ * (∑ i : Fin n, w i * ⟪u, Y i - μ_next⟫ ^ 2) ≤ mahalanobisCutoffSq δ ν α * qS := by
      calc W⁻¹ * (∑ i : Fin n, w i * ⟪u, Y i - μ_next⟫ ^ 2)
          ≤ W⁻¹ * (W * (mahalanobisCutoffSq δ ν α * qS)) :=
              mul_le_mul_of_nonneg_left (hvar_red.trans hpoint_bound) (inv_nonneg.2 hW_pos.le)
        _ = mahalanobisCutoffSq δ ν α * qS := by
              rw [← mul_assoc, inv_mul_cancel₀ hW_pos.ne', one_mul]
    nlinarith [mul_le_mul_of_nonneg_right (le_max_right 1 (mahalanobisCutoffSq δ ν α)) hqS_nn]

end DivergenceAndContainment

/-! ### Section 5: Phase-2 Fixed Points and Positive-Definiteness Preservation -/

section FixedPointsAndPosDef

/-- When `dropletTotalWeight δ ν α S μ Y = 0`, `phase2Step δ ν α Rmin Y (μ, S)` is `(μ, S)`. -/
theorem phase2Step_eq_self_of_totalWeight_eq_zero {n d : ℕ} (δ ν α : ℝ)
    (Rmin S : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) (hW : dropletTotalWeight δ ν α S μ Y = 0) :
    phase2Step δ ν α Rmin Y (μ, S) = (μ, S) := by
  rw [phase2Step_def, dropletUpdateMean_def, dropletUpdateCov_def]; simp [hW]

private lemma phase2Step_singleton_eq {d : ℕ} (δ ν α : ℝ)
    (Rmin S : Matrix (Fin d) (Fin d) ℝ) (μ y : EuclideanSpace ℝ (Fin d))
    (hov : dropletThreshold δ ν α ≤ pointOverlap δ S μ y) :
    phase2Step δ ν α Rmin (fun _ : Fin 1 ↦ y) (μ, S) = (y, Rmin) := by
  set Y : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ y
  have hw : dropletPointWeight δ ν α S μ y = pointOverlap δ S μ y := by
    rw [dropletPointWeight_def]; exact ite_eq_right (not_lt.2 hov)
  have hW : dropletTotalWeight δ ν α S μ Y = pointOverlap δ S μ y := by
    rw [dropletTotalWeight_def, Fin.sum_univ_one]; exact hw
  have hW_ne : dropletTotalWeight δ ν α S μ Y ≠ 0 := by
    rw [hW]; exact (pointOverlap_pos δ S μ y).ne'
  have hmean : dropletUpdateMean δ ν α S μ Y = y := by
    rw [dropletUpdateMean_def, ite_eq_right hW_ne, Fin.sum_univ_one]
    dsimp [Y]; rw [hw, hW, smul_smul, inv_mul_cancel₀ (pointOverlap_pos δ S μ y).ne', one_smul]
  have hcov : dropletUpdateCov δ ν α S Rmin μ Y = Rmin := by
    rw [dropletUpdateCov_def, ite_eq_right hW_ne]
    dsimp only; rw [hmean, Fin.sum_univ_one]; simp [Y]
  rw [phase2Step_def]; exact Prod.ext hmean hcov

/-- **Singleton fixed point of `phase2Step`** for an accepted single observation `y`. -/
theorem phase2Step_singleton_fixedPoint {d : ℕ} (δ ν α : ℝ)
    (Rmin S : Matrix (Fin d) (Fin d) ℝ) (μ y : EuclideanSpace ℝ (Fin d))
    (hov : dropletThreshold δ ν α ≤ pointOverlap δ S μ y)
    (ht₁ : dropletThreshold δ ν α ≤ 1) :
    phase2Step δ ν α Rmin (fun _ : Fin 1 ↦ y) (μ, S) = (y, Rmin) ∧
      phase2Step δ ν α Rmin (fun _ : Fin 1 ↦ y) (y, Rmin) = (y, Rmin) :=
  ⟨phase2Step_singleton_eq δ ν α Rmin S μ y hov,
    phase2Step_singleton_eq δ ν α Rmin Rmin y y (by rw [pointOverlap_self]; exact ht₁)⟩

/-- **Positive-definiteness preservation for `dropletUpdateCov`** when $S, R_{\min} \succ 0$. -/
theorem posDef_dropletUpdateCov {n d : ℕ} (δ ν α : ℝ)
    {S Rmin : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hRmin : Rmin.PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (dropletUpdateCov δ ν α S Rmin μ Y).PosDef := by
  rw [dropletUpdateCov_def]; dsimp only; split_ifs with hW0
  · exact hS
  · have hsum_psd :
        (∑ i : Fin n, dropletPointWeight δ ν α S μ (Y i) •
          Matrix.vecMulVec
            (Y i - dropletUpdateMean δ ν α S μ Y).ofLp
            (Y i - dropletUpdateMean δ ν α S μ Y).ofLp).PosSemidef := by
      refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
        (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun i _ ↦ ?_
      exact (posSemidef_vecMulVec_self _).smul (dropletPointWeight_nonneg δ ν α S μ (Y i))
    exact hRmin.posSemidef_add
      (hsum_psd.smul (inv_nonneg.2 (dropletTotalWeight_nonneg δ ν α S μ Y)))

/-- **Positive-definiteness preservation across iterated Phase-2 steps**. -/
theorem posDef_phase2Iterate {n d : ℕ} (δ ν α : ℝ)
    {S Rmin : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hRmin : Rmin.PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) (Y : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (phase2Iterate δ ν α Rmin Y k (μ, S)).2.PosDef := by
  induction k generalizing S μ with
  | zero => simpa [phase2Iterate_def] using hS
  | succ k ih =>
    rw [phase2Iterate_def, Function.iterate_succ_apply, ← phase2Iterate_def, phase2Step_def]
    exact ih (posDef_dropletUpdateCov δ ν α hS hRmin μ Y) _

/-- **Positive-definiteness preservation for `phase3UpdateCov`**. -/
theorem posDef_phase3UpdateCov {nx nz : ℕ} (H : Matrix (Fin nz) (Fin nx) ℝ)
    {S₀ : Matrix (Fin nx) (Fin nx) ℝ} {Sk : Matrix (Fin nz) (Fin nz) ℝ}
    (hS₀ : S₀.PosDef) (hSk : Sk.PosDef) :
    (phase3UpdateCov H S₀ Sk).PosDef := by
  rw [phase3UpdateCov_def]; exact posDef_kalmanMeasUpdateCov_of_posDef H hS₀ hSk

/-- Precision-matrix additive identity `(phase3UpdateCov H S₀ Sk)⁻¹ = S₀⁻¹ + Hᵀ * Sk⁻¹ * H`. -/
theorem inv_phase3UpdateCov_eq_precision {nx nz : ℕ} (H : Matrix (Fin nz) (Fin nx) ℝ)
    {S₀ : Matrix (Fin nx) (Fin nx) ℝ} {Sk : Matrix (Fin nz) (Fin nz) ℝ}
    (hS₀ : S₀.PosDef) (hSk : Sk.PosDef) :
    (phase3UpdateCov H S₀ Sk)⁻¹ = S₀⁻¹ + Hᵀ * Sk⁻¹ * H := by
  rw [phase3UpdateCov_def]; exact inv_kalmanMeasUpdateCov_eq_precision H hS₀ hSk

end FixedPointsAndPosDef

end Papers.arxiv_2603_13613
