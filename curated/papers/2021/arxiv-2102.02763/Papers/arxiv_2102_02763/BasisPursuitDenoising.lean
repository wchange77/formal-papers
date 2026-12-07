module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Flamant, Sebastian Miron, David
   Brie, "A general framework for constrained convex quaternion optimization", arXiv:2102.02763
   (v1), https://arxiv.org/abs/2102.02763, DOI: https://doi.org/10.1109/TSP.2021.3137746.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02763.ConstrainedWLLS
public import Papers.arxiv_2102_02763.QuaternionADMM
public import Papers.arxiv_2102_02763.QuaternionConvexOptim
public import PaperLib.Optimization.NonlinearProgramming.ConvexSlater
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# 3D Basis Pursuit Denoising and Source Discrepancy Counterexamples

Formalizes Section VI-B (`\label{sub:3DLasso}`, eqs. (102)–(114)) of Flamant, Miron, and Brie
(`arXiv:2102.02763v1`) under standard Lean axioms, together with compiling counterexamples for the
typographical/algebraic discrepancies in Section VI-B and Appendix A of `arXiv:2102.02763v1`
(see `Papers.«arxiv-2102.02763».BasisPursuitADMM` for the Q-ADMM trajectory and Section V-D
convergence instantiation):

- **Quaternion `ℓ₁`-norm, objective convexity, and pure-quaternion output constraint**:
  `quatL1Norm`, `convexOn_quatL1Norm`, `bpdnObj`, `convexOn_bpdnObj`, `bpdnSubproblemObj`, and
  `pureQuat_output_iff_widelyAffine` characterizing `Re(D q) = 0` as
  `D q + (D q)^i + (D q)^j + (D q)^k = 0`.
- **Quaternion soft-thresholding proximal operator and `p`-update**: `quatSoftThreshold`,
  `quatSoftThreshold_eq_proximalOp`, `quatSoftThreshold_isMinOn`, and
  `bpdn_admm_zMin_iff_quatSoftThreshold` proving exact equivalence with the Q-ADMM `p`-subproblem
  (eq. (110)).
- **Repaired KKT conditions and closed-form `q`-update (eqs. (111)–(114))**: `bpdnSubproblemKKT`,
  `bpdnSubproblem_isQuatKKT_iff`, `bpdnSubproblem_kkt_sufficient`,
  `bpdnSubproblem_kkt_unique_min`, `bpdnSubproblem_stdKKT_bridge`, `exists_bpdn_normalMat_inv`,
  `bpdnSubproblem_closedForm_kkt`, `exists_bpdnSubproblem_closedForm_kkt`, and
  `bpdnSubproblem_unconstrained_feasible_kkt`.
- **Compiling source discrepancy counterexamples**: `erratum_appendixA_counterexample` and
  `erratum_sectionVIB_rho_counterexample`.

## Main declarations

- `Papers.«arxiv-2102.02763».quatL1Norm`, `Papers.«arxiv-2102.02763».convexOn_quatL1Norm`,
  `Papers.«arxiv-2102.02763».convexOn_bpdnObj`,
  `Papers.«arxiv-2102.02763».pureQuat_output_iff_widelyAffine`,
  `Papers.«arxiv-2102.02763».pureQuat_output_iff_widelyAffine_of_real`
- `Papers.«arxiv-2102.02763».quatSoftThreshold`,
  `Papers.«arxiv-2102.02763».quatSoftThreshold_eq_proximalOp`,
  `Papers.«arxiv-2102.02763».quatSoftThreshold_isMinOn`,
  `Papers.«arxiv-2102.02763».quatSoftThreshold_unique_min`,
  `Papers.«arxiv-2102.02763».bpdn_scaled_admm_zMin_iff_quatSoftThreshold`,
  `Papers.«arxiv-2102.02763».bpdn_admm_zMin_iff_quatSoftThreshold`
- `Papers.«arxiv-2102.02763».bpdnSubproblemKKT`,
  `Papers.«arxiv-2102.02763».bpdnSubproblem_isQuatKKT_iff`,
  `Papers.«arxiv-2102.02763».bpdnSubproblem_kkt_sufficient`,
  `Papers.«arxiv-2102.02763».bpdnSubproblem_stdKKT_bridge`,
  `Papers.«arxiv-2102.02763».exists_bpdn_normalMat_inv`,
  `Papers.«arxiv-2102.02763».bpdnSubproblem_closedForm_kkt`,
  `Papers.«arxiv-2102.02763».exists_bpdnSubproblem_closedForm_kkt`,
  `Papers.«arxiv-2102.02763».bpdnSubproblem_unconstrained_feasible_kkt`
- `Papers.«arxiv-2102.02763».erratum_appendixA_counterexample`,
  `Papers.«arxiv-2102.02763».erratum_sectionVIB_rho_counterexample`

## Source correspondence

Anchored to `quaternionConvexOptimization.tex`
(`\label{sub:3DLasso}`, `prob:3DLasso`–`eq:realLambdasparseADMM`, lines 1356–1457):

- Quaternion `ℓ₁`-norm, objective convexity, and pure-quaternion output constraint (eqs.
  (102)–(104)):
  `quatL1Norm`, `convexOn_quatL1Norm`, `bpdnObj`, `convexOn_bpdnObj`, `bpdnSubproblemObj`,
  `pureQuat_output_iff_widelyAffine`, `pureQuat_output_iff_widelyAffine_of_real`.
- Quaternion soft-thresholding proximal operator (Section VI-B, eq. (110)):
  `quatSoftThreshold`, `quatSoftThreshold_eq_proximalOp`, `quatSoftThreshold_isMinOn`,
  `quatSoftThreshold_unique_min`, `bpdn_scaled_admm_zMin_iff_quatSoftThreshold`,
  `bpdn_admm_zMin_iff_quatSoftThreshold`.
- Repaired KKT optimality and closed-form `q`-update (`eq:tildeqsparseADMM`,
  `eq:realLambdasparseADMM`, eqs. (111)–(114)): `bpdnSubproblemKKT`,
  `bpdnSubproblem_isQuatKKT_iff`, `bpdnSubproblem_kkt_sufficient`,
  `bpdnSubproblem_kkt_unique_min`, `bpdnSubproblem_stdKKT_bridge`,
  `exists_bpdn_normalMat_inv`, `bpdnSubproblem_closedForm_kkt`,
  `exists_bpdnSubproblem_closedForm_kkt`, `bpdnSubproblem_unconstrained_feasible_kkt`.
-/

namespace Papers.arxiv_2102_02763

open Quaternion Matrix
open scoped RealInnerProductSpace ENNReal NNReal

public section

private lemma hasFDerivAt_half_norm_sq_clm_sub' {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →L[ℝ] F) (b : F) (x : E) :
    HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖L y - b‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (L x - b)).comp L)) x :=
  ((L.hasFDerivAt (x := x)).sub_const b).norm_sq.const_mul (1 / 2 : ℝ)

private lemma finset_sum_hom' {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (f : α → β) (hf0 : f 0 = 0) (hfadd : ∀ x y, f (x + y) = f x + f y)
    (s : Finset ι) (g : ι → α) : f (∑ x ∈ s, g x) = ∑ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf0]
  | @insert a s ha ih => rw [Finset.sum_insert ha, hfadd, ih, Finset.sum_insert ha]

/-! ### Section VI-B: 3D Basis Pursuit Denoising -/

/-- Quaternion `ℓ₁`-norm `‖q‖₁ = ∑ i, ‖q i‖` (Section VI-B). -/
noncomputable def quatL1Norm {n : ℕ} (q : QVec n) : ℝ := ∑ i : Fin n, ‖q i‖

/-- Definitional unfolding of `quatL1Norm`. -/
theorem quatL1Norm_def {n : ℕ} (q : QVec n) : quatL1Norm q = ∑ i : Fin n, ‖q i‖ := by
  unfold quatL1Norm; rfl

theorem quatL1Norm_nonneg {n : ℕ} (q : QVec n) : 0 ≤ quatL1Norm q := by
  rw [quatL1Norm_def]; exact Finset.sum_nonneg fun i _ ↦ norm_nonneg (q i)

theorem quatL1Norm_eq_zero_iff {n : ℕ} (q : QVec n) : quatL1Norm q = 0 ↔ q = 0 := by
  rw [quatL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ norm_nonneg (q i))]
  simp only [Finset.mem_univ, forall_true_left, norm_eq_zero]
  exact ⟨fun h ↦ by ext i : 1; exact h i, fun h i ↦ by rw [h]; rfl⟩

theorem quatL1Norm_add_le {n : ℕ} (q p : QVec n) :
    quatL1Norm (q + p) ≤ quatL1Norm q + quatL1Norm p := by
  rw [quatL1Norm_def, quatL1Norm_def, quatL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ norm_add_le (q i) (p i)

theorem quatL1Norm_smul {n : ℕ} (c : ℝ) (q : QVec n) : quatL1Norm (c • q) = |c| * quatL1Norm q := by
  rw [quatL1Norm_def, quatL1Norm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, norm_smul, Real.norm_eq_abs]

/-- Convexity of the quaternion `ℓ₁`-norm on `QVec n` (`Section VI-B`). -/
theorem convexOn_quatL1Norm (n : ℕ) : ConvexOn ℝ Set.univ (quatL1Norm (n := n)) := by
  refine ⟨convex_univ, fun q _ p _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc quatL1Norm (a • q + b • p)
      ≤ quatL1Norm (a • q) + quatL1Norm (b • p) := quatL1Norm_add_le _ _
    _ = |a| * quatL1Norm q + |b| * quatL1Norm p := by rw [quatL1Norm_smul, quatL1Norm_smul]
    _ = a * quatL1Norm q + b * quatL1Norm p := by rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- 3D basis pursuit denoising objective `(1 / 2) * ‖y - D q‖₂² + β * ‖q‖₁`
(`prob:3DLasso`, eq. (102)). -/
noncomputable def bpdnObj {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (beta : ℝ) (q : QVec n) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ q.ofLp - y)‖ ^ 2 + beta * quatL1Norm q

/-- Definitional unfolding of `bpdnObj`. -/
theorem bpdnObj_def {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (beta : ℝ) (q : QVec n) :
    bpdnObj D y beta q =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ q.ofLp - y)‖ ^ 2 + beta * quatL1Norm q := by
  unfold bpdnObj; rfl

/-- Convexity of the 3D basis pursuit denoising objective (`prob:3DLasso`, eqs. (102)–(104)). -/
theorem convexOn_bpdnObj {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    {beta : ℝ} (hbeta : 0 ≤ beta) :
    ConvexOn ℝ Set.univ (bpdnObj D y beta) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : WithLp.toLp 2 (D *ᵥ (a • q₁ + b • q₂).ofLp - y) =
      a • WithLp.toLp 2 (D *ᵥ q₁.ofLp - y) + b • WithLp.toLp 2 (D *ᵥ q₂.ofLp - y) := by
    ext i : 1
    change (D *ᵥ (a • q₁.ofLp + b • q₂.ofLp)) i - y i =
      a • ((D *ᵥ q₁.ofLp) i - y i) + b • ((D *ᵥ q₂.ofLp) i - y i)
    have hmul : ∀ (r : ℝ) (v : Fin n → ℍ), D *ᵥ (r • v) = r • (D *ᵥ v) := fun r v ↦ by
      ext j : 1
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum]
    rw [Matrix.mulVec_add, hmul a, hmul b]
    simp only [Pi.add_apply, Pi.smul_apply]
    have hy : (a + b) • y i = y i := by rw [hab, one_smul]
    conv_lhs => rw [← hy, add_smul]
    simp only [smul_sub]
    abel
  have htri : ‖WithLp.toLp 2 (D *ᵥ (a • q₁ + b • q₂).ofLp - y)‖ ≤
      a * ‖WithLp.toLp 2 (D *ᵥ q₁.ofLp - y)‖ + b * ‖WithLp.toLp 2 (D *ᵥ q₂.ofLp - y)‖ := by
    rw [hlin]
    calc ‖a • WithLp.toLp 2 (D *ᵥ q₁.ofLp - y) + b • WithLp.toLp 2 (D *ᵥ q₂.ofLp - y)‖
        ≤ ‖a • WithLp.toLp 2 (D *ᵥ q₁.ofLp - y)‖ +
            ‖b • WithLp.toLp 2 (D *ᵥ q₂.ofLp - y)‖ := norm_add_le _ _
      _ = a * ‖WithLp.toLp 2 (D *ᵥ q₁.ofLp - y)‖ +
            b * ‖WithLp.toLp 2 (D *ᵥ q₂.ofLp - y)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : ‖WithLp.toLp 2 (D *ᵥ (a • q₁ + b • q₂).ofLp - y)‖ ^ 2 ≤
      (a * ‖WithLp.toLp 2 (D *ᵥ q₁.ofLp - y)‖ + b * ‖WithLp.toLp 2 (D *ᵥ q₂.ofLp - y)‖) ^ 2 :=
    sq_le_sq.2 (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
      exact htri)
  have hsq2 :
      (a * ‖WithLp.toLp 2 (D *ᵥ q₁.ofLp - y)‖ + b * ‖WithLp.toLp 2 (D *ᵥ q₂.ofLp - y)‖) ^ 2 ≤
        a * ‖WithLp.toLp 2 (D *ᵥ q₁.ofLp - y)‖ ^ 2 +
          b * ‖WithLp.toLp 2 (D *ᵥ q₂.ofLp - y)‖ ^ 2 := by
    set u := ‖WithLp.toLp 2 (D *ᵥ q₁.ofLp - y)‖
    set v := ‖WithLp.toLp 2 (D *ᵥ q₂.ofLp - y)‖
    have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]
  have hl1 := (convexOn_quatL1Norm n).2 (Set.mem_univ q₁) (Set.mem_univ q₂) ha hb hab
  have hbeta_l1 :
      beta * quatL1Norm (a • q₁ + b • q₂) ≤
        a * (beta * quatL1Norm q₁) + b * (beta * quatL1Norm q₂) := by
    simp only [smul_eq_mul] at hl1
    nlinarith [mul_le_mul_of_nonneg_left hl1 hbeta]
  simp only [bpdnObj_def, smul_eq_mul]
  linarith [hsq1.trans hsq2]

/-- Q-ADMM `q`-subproblem objective `(1 / 2) * ‖y - D q‖₂² + (ρ / 2) * ‖q - v‖₂²` for 3D BPDN
(`eq:quaternionSparseADMM1`, Section VI-B). -/
noncomputable def bpdnSubproblemObj {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (v : QVec n) (ρ : ℝ) (q : QVec n) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ q.ofLp - y)‖ ^ 2 + (ρ / 2 : ℝ) * ‖q - v‖ ^ 2

/-- Definitional unfolding of `bpdnSubproblemObj`. -/
theorem bpdnSubproblemObj_def {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (v : QVec n) (ρ : ℝ) (q : QVec n) :
    bpdnSubproblemObj D y v ρ q =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ q.ofLp - y)‖ ^ 2 + (ρ / 2 : ℝ) * ‖q - v‖ ^ 2 := by
  unfold bpdnSubproblemObj; rfl

/-- **Pure-quaternion output characterization (Section VI-B)**: `Re(D q) = 0` holds iff
`D q + (D q)^i + (D q)^j + (D q)^k = 0`, which is the widely affine constraint with coefficients
`(D, D^i, D^j, D^k)`. -/
theorem pureQuat_output_iff_widelyAffine {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (q : QVec n) :
    (∀ i : Fin m, ((D *ᵥ q.ofLp) i).re = 0) ↔
      widelyAffineMap D (D.map quatInvolI) (D.map quatInvolJ) (D.map quatInvolK) q = 0 := by
  have hwidely : ∀ i : Fin m,
      widelyAffineMap D (D.map quatInvolI) (D.map quatInvolJ) (D.map quatInvolK) q i =
        ((4 : ℝ) : ℍ) * (((D *ᵥ q.ofLp) i).re : ℍ) := by
    intro i; rw [widelyAffineMap_apply]
    simp only [Matrix.map_apply, ← quatInvolI_mul, ← quatInvolJ_mul, ← quatInvolK_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← finset_sum_hom' quatInvolI
        (by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp) quatInvolI_add,
      ← finset_sum_hom' quatInvolJ
        (by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp) quatInvolJ_add,
      ← finset_sum_hom' quatInvolK
        (by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp) quatInvolK_add]
    have h4 := congrArg (fun z : ℍ ↦ ((4 : ℝ) : ℍ) * z) (re_eq_involution_sum ((D *ᵥ q.ofLp) i))
    rw [Algebra.smul_def, ← mul_assoc] at h4
    have h41 : ((4 : ℝ) : ℍ) * algebraMap ℝ ℍ (1 / 4 : ℝ) = 1 := by
      change ((4 : ℝ) : ℍ) * ((1 / 4 : ℝ) : ℍ) = 1
      rw [← Quaternion.coe_mul]; norm_num
    rw [h41, one_mul] at h4; exact h4.symm
  constructor
  · intro hre; ext i : 1; rw [hwidely i, hre i]; simp
  · intro hw i; have hi := congrFun hw i; rw [hwidely i, Pi.zero_apply] at hi
    have h4ne : ((4 : ℝ) : ℍ) ≠ 0 := fun h0 ↦ by
      have := congrArg QuaternionAlgebra.re h0; norm_num at this
    rcases mul_eq_zero.mp hi with h4 | hre0
    · exact (h4ne h4).elim
    · exact congrArg QuaternionAlgebra.re hre0

/-- When `D` has real entries, `Re(D q) = 0` simplifies to `widelyAffineMap D D D D q = 0`. -/
theorem pureQuat_output_iff_widelyAffine_of_real {m n : ℕ} (D₀ : Matrix (Fin m) (Fin n) ℝ)
    (q : QVec n) :
    let D := D₀.map (algebraMap ℝ ℍ)
    (∀ i : Fin m, ((D *ᵥ q.ofLp) i).re = 0) ↔ widelyAffineMap D D D D q = 0 := by
  intro D
  have hi : D.map quatInvolI = D := by
    ext i j : 1; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [D]
  have hj : D.map quatInvolJ = D := by
    ext i j : 1; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [D]
  have hk : D.map quatInvolK = D := by
    ext i j : 1; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [D]
  rw [pureQuat_output_iff_widelyAffine, hi, hj, hk]

/-- Quaternion soft-thresholding operator
`S_λ(q) = [max(0, 1 - λ / ‖q_i‖) • q_i]_{i=1..n}` (Section VI-B, eq. (110)). -/
noncomputable def quatSoftThreshold {n : ℕ} (lam : ℝ) (q : QVec n) : QVec n :=
  WithLp.toLp 2 fun i : Fin n ↦ max 0 (1 - lam / ‖q i‖) • q i

/-- Definitional unfolding of `quatSoftThreshold`. -/
theorem quatSoftThreshold_def {n : ℕ} (lam : ℝ) (q : QVec n) :
    quatSoftThreshold lam q = WithLp.toLp 2 fun i : Fin n ↦ max 0 (1 - lam / ‖q i‖) • q i := by
  unfold quatSoftThreshold; rfl

@[simp]
theorem quatSoftThreshold_apply {n : ℕ} (lam : ℝ) (q : QVec n) (i : Fin n) :
    quatSoftThreshold lam q i = max 0 (1 - lam / ‖q i‖) • q i := by
  unfold quatSoftThreshold; rfl

private lemma max_sub_div_smul_eq_ite (lam : ℝ) (z : ℍ) :
    max 0 (1 - lam / ‖z‖) • z = if ‖z‖ ≤ lam then 0 else (1 - lam / ‖z‖) • z := by
  by_cases hz : ‖z‖ ≤ lam
  · simp only [hz, ↓reduceIte]
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
    · have hz_eq : z = 0 := norm_eq_zero.mp hz0.symm; simp [hz_eq]
    · have h1 : 1 ≤ lam / ‖z‖ := (one_le_div hzpos).mpr hz
      rw [max_eq_left (by linarith), zero_smul]
  · simp only [hz, ↓reduceIte]
    have hgt : lam < ‖z‖ := not_le.mp hz
    have h1 : lam / ‖z‖ ≤ 1 := by
      by_cases hz0 : z = 0
      · simp [hz0]
      · exact (div_le_one (norm_pos_iff.mpr hz0)).mpr hgt.le
    rw [max_eq_right (by linarith)]

/-- Componentwise characterization of `quatSoftThreshold` via `VariationalAnalysis.proximalOp_norm`
(Section VI-B, eq. (110)). -/
theorem quatSoftThreshold_eq_proximalOp {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (q : QVec n) (i : Fin n) :
    quatSoftThreshold lam q i =
      VariationalAnalysis.proximalOp (fun z : ℍ ↦ (‖z‖ : EReal)) ⟨lam, hlam.le⟩ (q i) := by
  have hτ : (0 : ℝ≥0) < ⟨lam, hlam.le⟩ := Subtype.mk_lt_mk.mpr hlam
  rw [quatSoftThreshold_apply, max_sub_div_smul_eq_ite, VariationalAnalysis.proximalOp_norm hτ]; rfl

/-- **Quaternion soft-thresholding proximal optimality (Section VI-B, eq. (110))**:
for `λ > 0`, `quatSoftThreshold lam q` globally minimizes
`p ↦ λ * ‖p‖₁ + (1 / 2) * ‖p - q‖₂²` over `QVec n`. -/
theorem quatSoftThreshold_isMinOn {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (q : QVec n) :
    IsMinOn (fun p : QVec n ↦ lam * quatL1Norm p + (1 / 2 : ℝ) * ‖p - q‖ ^ 2)
      Set.univ (quatSoftThreshold lam q) := by
  let τ : ℝ≥0 := ⟨lam, hlam.le⟩
  have hτ : (0 : ℝ≥0) < τ := Subtype.mk_lt_mk.mpr hlam
  have hcomp : ∀ (i : Fin n) (z : ℍ),
      lam * ‖quatSoftThreshold lam q i‖ + (1 / 2 : ℝ) * ‖quatSoftThreshold lam q i - q i‖ ^ 2 ≤
        lam * ‖z‖ + (1 / 2 : ℝ) * ‖z - q i‖ ^ 2 := by
    intro i z
    have hres : quatSoftThreshold lam q i ∈
        TauCeti.moreauYosidaResolvent (fun w : ℍ ↦ (‖w‖ : EReal)) τ (q i) := by
      rw [VariationalAnalysis.moreauYosidaResolvent_norm hτ (q i), Set.mem_singleton_iff,
        quatSoftThreshold_apply, max_sub_div_smul_eq_ite]; rfl
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at hres
    have hle := hres z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hscale := mul_le_mul_of_nonneg_left hle hlam.le
    change lam * (‖quatSoftThreshold lam q i‖ + ‖q i - quatSoftThreshold lam q i‖ ^ 2 / (2 * lam)) ≤
      lam * (‖z‖ + ‖q i - z‖ ^ 2 / (2 * lam)) at hscale
    have hcancel : ∀ w : ℍ,
        lam * (‖w‖ + ‖q i - w‖ ^ 2 / (2 * lam)) = lam * ‖w‖ + (1 / 2 : ℝ) * ‖w - q i‖ ^ 2 :=
      fun w ↦ by rw [norm_sub_rev (q i) w]; field_simp [hlam.ne']
    rwa [hcancel, hcancel] at hscale
  rw [isMinOn_univ_iff]; intro p
  rw [quatL1Norm_def, quatL1Norm_def, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ hcomp i (p i)

/-- Uniqueness of the quaternion soft-thresholding proximal minimizer for `λ > 0`. -/
theorem quatSoftThreshold_unique_min {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (q p : QVec n)
    (hp : lam * quatL1Norm p + (1 / 2 : ℝ) * ‖p - q‖ ^ 2 ≤
      lam * quatL1Norm (quatSoftThreshold lam q) +
        (1 / 2 : ℝ) * ‖quatSoftThreshold lam q - q‖ ^ 2) :
    p = quatSoftThreshold lam q := by
  by_contra hne
  let s := quatSoftThreshold lam q
  let m := (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • p
  have hconv_l1 : quatL1Norm m ≤ (1 / 2 : ℝ) * quatL1Norm s + (1 / 2 : ℝ) * quatL1Norm p := by
    simpa only [smul_eq_mul] using
      (convexOn_quatL1Norm n).2 (Set.mem_univ s) (Set.mem_univ p)
        (by norm_num) (by norm_num) (by norm_num)
  have hstrict_sq : ‖m - q‖ ^ 2 < (1 / 2 : ℝ) * ‖s - q‖ ^ 2 + (1 / 2 : ℝ) * ‖p - q‖ ^ 2 := by
    have hmid : m - q = (1 / 2 : ℝ) • (s - q) + (1 / 2 : ℝ) • (p - q) := by dsimp only [m]; module
    have hsp : (s - q) - (p - q) = s - p := by abel
    have hpol := norm_sub_sq_real (s - q) (p - q); rw [hsp] at hpol
    have hsum := norm_add_sq_real ((1 / 2 : ℝ) • (s - q)) ((1 / 2 : ℝ) • (p - q))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      real_inner_smul_left, real_inner_smul_right] at hsum
    have hsp_pos : 0 < (1 / 4 : ℝ) * ‖s - p‖ ^ 2 := by
      have := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)); positivity
    rw [hmid]; linarith
  have hmin_m :
      lam * quatL1Norm s + (1 / 2 : ℝ) * ‖s - q‖ ^ 2 ≤
        lam * quatL1Norm m + (1 / 2 : ℝ) * ‖m - q‖ ^ 2 :=
    quatSoftThreshold_isMinOn hlam q (Set.mem_univ m)
  have hconv_lam := mul_le_mul_of_nonneg_left hconv_l1 hlam.le
  linarith

/-- **Scaled 3D BPDN Q-ADMM `p`-update (Section VI-B, eq. (110))**:
for `β > 0` and `ρ > 0`, `pVec` solves the scaled `p`-subproblem for `g(p) = β * ‖p‖₁` under the
splitting constraint `q - p = 0` iff `pVec = quatSoftThreshold (β / ρ) (q + u)`. -/
theorem bpdn_scaled_admm_zMin_iff_quatSoftThreshold {n : ℕ} {beta ρ : ℝ}
    (hbeta : 0 < beta) (hρ : 0 < ρ) (q u pVec : QVec n) :
    IsScaledQuatAdmmZMin (fun p ↦ ((beta * quatL1Norm p : ℝ) : EReal))
        (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ q u pVec ↔
      pVec = quatSoftThreshold (beta / ρ) (q + u) := by
  have hnorm_eq : ∀ w : QVec n,
      ‖qadmmResidual (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 q w + u‖ ^ 2 =
        ‖w - (q + u)‖ ^ 2 := fun w ↦ by
    rw [qadmmResidual_eq_sub, ← norm_neg]
    congr 2
    ext i : 1
    simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply]
    abel
  have hobj_eq : ∀ w : QVec n,
      beta * quatL1Norm w + (ρ / 2) * ‖w - (q + u)‖ ^ 2 =
        ρ * ((beta / ρ) * quatL1Norm w + (1 / 2 : ℝ) * ‖w - (q + u)‖ ^ 2) := fun w ↦ by
    field_simp [hρ.ne']
  rw [isScaledQuatAdmmZMin_iff]
  constructor
  · intro hmin
    have hw := hmin (quatSoftThreshold (beta / ρ) (q + u))
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hnorm_eq, hnorm_eq,
      hobj_eq pVec, hobj_eq] at hw
    have hdiv := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hρ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul,
      ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at hdiv
    exact quatSoftThreshold_unique_min (div_pos hbeta hρ) (q + u) pVec hdiv
  · rintro rfl w
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hnorm_eq, hnorm_eq,
      hobj_eq, hobj_eq]
    exact mul_le_mul_of_nonneg_left
      (quatSoftThreshold_isMinOn (div_pos hbeta hρ) (q + u) (Set.mem_univ w)) hρ.le

/-- **Unscaled 3D BPDN Q-ADMM `p`-update (Section VI-B, eq. (110))**:
for `β > 0` and `ρ > 0`, `pVec` solves the unscaled `p`-subproblem for `g(p) = β * ‖p‖₁` under
the splitting constraint `q - p = 0` iff `pVec = quatSoftThreshold (β / ρ) (q + ρ⁻¹ • lam)`. -/
theorem bpdn_admm_zMin_iff_quatSoftThreshold {n : ℕ} {beta ρ : ℝ}
    (hbeta : 0 < beta) (hρ : 0 < ρ) (q lam pVec : QVec n) :
    IsQuatAdmmZMin (fun p ↦ ((beta * quatL1Norm p : ℝ) : EReal))
        (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ q lam pVec ↔
      pVec = quatSoftThreshold (beta / ρ) (q + (1 / ρ) • lam) := by
  rw [isQuatAdmmZMin_iff_scaled hρ.ne']
  exact bpdn_scaled_admm_zMin_iff_quatSoftThreshold hbeta hρ q ((1 / ρ) • lam) pVec

/-- **Repaired KKT conditions for the 3D BPDN `q`-subproblem (eqs. (111)–(112))**:
`Re(D qStar) = 0` and `(Dᴴ * D + ρ • 1) qStar = ρ • v + Dᴴ y - Dᴴ (4 Re(lamTilde))`. -/
def bpdnSubproblemKKT {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (v : QVec n) (ρ : ℝ) (qStar : QVec n) (lamTilde : Fin m → ℍ) : Prop :=
  (∀ i : Fin m, ((D *ᵥ qStar.ofLp) i).re = 0) ∧
    (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp =
      ((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
        Dᴴ *ᵥ (fun i : Fin m ↦ ((4 * (lamTilde i).re : ℝ) : ℍ))

/-- Definitional unfolding of `bpdnSubproblemKKT`. -/
theorem bpdnSubproblemKKT_def {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (v : QVec n) (ρ : ℝ) (qStar : QVec n) (lamTilde : Fin m → ℍ) :
    bpdnSubproblemKKT D y v ρ qStar lamTilde =
      ((∀ i : Fin m, ((D *ᵥ qStar.ofLp) i).re = 0) ∧
        (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp =
          ((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
            Dᴴ *ᵥ (fun i : Fin m ↦ ((4 * (lamTilde i).re : ℝ) : ℍ))) := by
  unfold bpdnSubproblemKKT; rfl

@[simp]
theorem bpdnSubproblemKKT_iff {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℍ} {y : Fin m → ℍ}
    {v : QVec n} {ρ : ℝ} {qStar : QVec n} {lamTilde : Fin m → ℍ} :
    bpdnSubproblemKKT D y v ρ qStar lamTilde ↔
      (∀ i : Fin m, ((D *ᵥ qStar.ofLp) i).re = 0) ∧
        (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp =
          ((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
            Dᴴ *ᵥ (fun i : Fin m ↦ ((4 * (lamTilde i).re : ℝ) : ℍ)) := by
  unfold bpdnSubproblemKKT; exact Iff.rfl

private lemma inner_quatVec_eq_re_dot {n : ℕ} (a b : QVec n) :
    ⟪a, b⟫ = (∑ j : Fin n, star (b j) * a j).re := by
  simp_rw [PiLp.inner_apply, Quaternion.inner_def]
  rw [finset_sum_hom' QuaternionAlgebra.re rfl QuaternionAlgebra.re_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp; ring

private lemma inner_bpdn_grad_eq_re_dot {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ : ℝ) (qStar d : QVec n) :
    ⟪WithLp.toLp 2 (D *ᵥ qStar.ofLp - y), WithLp.toLp 2 (D *ᵥ d.ofLp)⟫ + ρ * ⟪qStar - v, d⟫ =
      (∑ j : Fin n,
        star (d j) *
          ((Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp -
            (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y)) j).re := by
  have hinner1 :
      ⟪WithLp.toLp 2 (D *ᵥ qStar.ofLp - y), WithLp.toLp 2 (D *ᵥ d.ofLp)⟫ =
        (∑ j : Fin n, star (d j) * ((Dᴴ * D) *ᵥ qStar.ofLp - Dᴴ *ᵥ y) j).re := by
    rw [inner_quatVec_eq_re_dot]; congr 1
    calc ∑ i : Fin m, star ((D *ᵥ d.ofLp) i) * (D *ᵥ qStar.ofLp - y) i
        = ∑ i : Fin m, (∑ j : Fin n, star (d j) * star (D i j)) * ((D *ᵥ qStar.ofLp) i - y i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Pi.sub_apply]
      _ = ∑ j : Fin n, star (d j) * (∑ i : Fin m, star (D i j) * ((D *ᵥ qStar.ofLp) i - y i)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
      _ = ∑ j : Fin n, star (d j) * ((Dᴴ * D) *ᵥ qStar.ofLp - Dᴴ *ᵥ y) j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
          simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            Matrix.conjTranspose_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
            (mul_assoc _ _ _).symm
  have hinner2 :
      ρ * ⟪qStar - v, d⟫ =
        (∑ j : Fin n,
          star (d j) *
            ((((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp -
              ((ρ : ℝ) : ℍ) • v.ofLp) j).re := by
    rw [inner_quatVec_eq_re_dot]
    have hre_mul :
        ρ * (∑ j : Fin n, star (d j) * (qStar - v) j).re =
          (((ρ : ℝ) : ℍ) * ∑ j : Fin n, star (d j) * (qStar - v) j).re := by simp
    rw [hre_mul]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.sub_apply]
    rw [← mul_assoc, Quaternion.coe_commutes ρ, mul_assoc, mul_sub, mul_sub]
  rw [hinner1, hinner2, ← re_add, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply, ← mul_add]; congr 1; abel

private lemma bpdnSubproblemObj_expand {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ : ℝ) (qStar q : QVec n) :
    bpdnSubproblemObj D y v ρ q - bpdnSubproblemObj D y v ρ qStar =
      (∑ j : Fin n,
        star (q j - qStar j) *
          ((Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp -
            (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y)) j).re +
      ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ (q - qStar).ofLp)‖ ^ 2 +
        (ρ / 2 : ℝ) * ‖q - qStar‖ ^ 2) := by
  rw [bpdnSubproblemObj_def, bpdnSubproblemObj_def]
  have h1 : WithLp.toLp 2 (D *ᵥ q.ofLp - y) =
      WithLp.toLp 2 (D *ᵥ qStar.ofLp - y) + WithLp.toLp 2 (D *ᵥ (q - qStar).ofLp) := by
    ext i : 1; simp [Matrix.mulVec_sub]
  have h2 : q - v = (qStar - v) + (q - qStar) := by abel
  rw [h1, h2, norm_add_sq_real, norm_add_sq_real]
  have hgrad := inner_bpdn_grad_eq_re_dot D y v ρ qStar (q - qStar)
  simp only [PiLp.sub_apply] at hgrad; linarith

private lemma bpdnSubproblem_dual_zero {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ : ℝ) {qStar q : QVec n} {lamTilde : Fin m → ℍ}
    (hfeas : ∀ i : Fin m, ((D *ᵥ qStar.ofLp) i).re = 0)
    (hstat : (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp =
      ((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
        Dᴴ *ᵥ (fun i : Fin m ↦ ((4 * (lamTilde i).re : ℝ) : ℍ)))
    (hq : ∀ i : Fin m, ((D *ᵥ q.ofLp) i).re = 0) :
    (∑ j : Fin n,
      star (q j - qStar j) *
        ((Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp -
          (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y)) j).re = 0 := by
  have hstat_diff :
      (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp -
        (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y) =
      -(Dᴴ *ᵥ (fun i : Fin m ↦ ((4 * (lamTilde i).re : ℝ) : ℍ))) := by rw [hstat]; abel
  rw [hstat_diff]
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, re_neg, neg_eq_zero,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum]
  rw [Finset.sum_comm, finset_sum_hom' QuaternionAlgebra.re rfl QuaternionAlgebra.re_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdiff : (D *ᵥ q.ofLp) i - (D *ᵥ qStar.ofLp) i = (D *ᵥ (q - qStar).ofLp) i := by
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  have hterm :
      (∑ j : Fin n, star (q j - qStar j) * (star (D i j) * ((4 * (lamTilde i).re : ℝ) : ℍ))) =
      ((4 * (lamTilde i).re : ℝ) : ℍ) * star ((D *ᵥ q.ofLp) i - (D *ᵥ qStar.ofLp) i) := by
    rw [hdiff]
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum, PiLp.sub_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm : ∀ x : ℍ,
        x * ((4 * (lamTilde i).re : ℝ) : ℍ) = ((4 * (lamTilde i).re : ℝ) : ℍ) * x :=
      fun x ↦ (Quaternion.coe_commutes _ x).symm
    rw [hcomm (star (D i j)), ← mul_assoc, hcomm _, mul_assoc]
  rw [hterm]; simp [hq i, hfeas i]

/-- **Repaired KKT global optimality sufficiency for 3D BPDN (`eq:quaternionSparseADMM1`)**:
for `ρ ≥ 0`, `(qStar, lamTilde)` in `bpdnSubproblemKKT` minimizes `bpdnSubproblemObj`
over `{q : QVec n | ∀ i, ((D *ᵥ q.ofLp) i).re = 0}`. -/
theorem bpdnSubproblem_kkt_sufficient {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (v : QVec n) {ρ : ℝ} (hρ : 0 ≤ ρ) {qStar : QVec n} {lamTilde : Fin m → ℍ}
    (hkkt : bpdnSubproblemKKT D y v ρ qStar lamTilde) :
    IsMinOn (bpdnSubproblemObj D y v ρ)
      {q : QVec n | ∀ i : Fin m, ((D *ᵥ q.ofLp) i).re = 0} qStar := by
  intro q hq; obtain ⟨hfeas, hstat⟩ := hkkt
  have hex := bpdnSubproblemObj_expand D y v ρ qStar q
  have hdual := bpdnSubproblem_dual_zero D y v ρ hfeas hstat hq
  have hnonneg :
      0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ (q - qStar).ofLp)‖ ^ 2 +
        (ρ / 2 : ℝ) * ‖q - qStar‖ ^ 2 := by positivity
  change bpdnSubproblemObj D y v ρ qStar ≤ bpdnSubproblemObj D y v ρ q; linarith

/-- Uniqueness of the constrained 3D BPDN `q`-subproblem minimizer when `ρ > 0`. -/
theorem bpdnSubproblem_kkt_unique_min {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (v : QVec n) {ρ : ℝ} (hρ : 0 < ρ) {qStar q : QVec n} {lamTilde : Fin m → ℍ}
    (hkkt : bpdnSubproblemKKT D y v ρ qStar lamTilde)
    (hq : ∀ i : Fin m, ((D *ᵥ q.ofLp) i).re = 0)
    (hle : bpdnSubproblemObj D y v ρ q ≤ bpdnSubproblemObj D y v ρ qStar) :
    q = qStar := by
  by_contra hne; obtain ⟨hfeas, hstat⟩ := hkkt
  have hex := bpdnSubproblemObj_expand D y v ρ qStar q
  have hdual := bpdnSubproblem_dual_zero D y v ρ hfeas hstat hq
  have hpos :
      0 < (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ (q - qStar).ofLp)‖ ^ 2 +
        (ρ / 2 : ℝ) * ‖q - qStar‖ ^ 2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hne); positivity
  linarith

/-- Real-linear equality constraint operator `x ↦ Re(D ((augRealEquiv n).symm x))` for the 3D
BPDN `q`-subproblem on `RVec n`. -/
noncomputable def bpdnRealEqOp {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) :
    RVec n →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        WithLp.toLp 2 (fun i : Fin m ↦ ((D *ᵥ ((augRealEquiv n).symm x).ofLp) i).re)
      map_add' := fun x₁ x₂ ↦ by ext i : 1; simp [map_add, Matrix.mulVec_add]
      map_smul' := fun r x ↦ by ext i : 1; simp [map_smul, Matrix.mulVec_smul] }

/-- **Standard-form KKT bridge (`Optimization.IsStdKKT`)**: any repaired KKT pair
`(qStar, lamTilde)` yields a standard-form KKT point in `RVec n` for `bpdnSubproblemObj`
subject to `bpdnRealEqOp D x = 0`, with equality multiplier `ν_i = 4 * (lamTilde i).re`. -/
theorem bpdnSubproblem_stdKKT_bridge {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (v : QVec n) (ρ : ℝ) {qStar : QVec n} {lamTilde : Fin m → ℍ}
    (hkkt : bpdnSubproblemKKT D y v ρ qStar lamTilde) :
    Optimization.IsStdKKT Set.univ
      (fun x : RVec n ↦ bpdnSubproblemObj D y v ρ ((augRealEquiv n).symm x))
      (fun (_ : Fin 0) (_ : RVec n) ↦ (0 : ℝ))
      (bpdnRealEqOp D) 0 (augRealEquiv n qStar) (fun _ : Fin 0 ↦ 0)
      (WithLp.toLp 2 fun i : Fin m ↦ 4 * (lamTilde i).re) := by
  obtain ⟨hfeas, hstat⟩ := hkkt
  rw [Optimization.isStdKKT_iff]
  refine ⟨Set.mem_univ _, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
  · ext i : 1
    simp only [bpdnRealEqOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, LinearIsometryEquiv.symm_apply_apply, PiLp.zero_apply,
      WithLp.ofLp_toLp, sub_zero]
    exact hfeas i
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    let fR : RVec n → ℝ := fun x ↦ bpdnSubproblemObj D y v ρ ((augRealEquiv n).symm x)
    let xStar := augRealEquiv n qStar
    let ν : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i : Fin m ↦ 4 * (lamTilde i).re
    let LD : RVec n →L[ℝ] QVec m := LinearMap.toContinuousLinearMap
      { toFun := fun z : RVec n ↦ WithLp.toLp 2 (D *ᵥ ((augRealEquiv n).symm z).ofLp)
        map_add' := fun z₁ z₂ ↦ by ext i : 1; simp [map_add, Matrix.mulVec_add]
        map_smul' := fun r z ↦ by ext i : 1; simp [map_smul, Matrix.mulVec_smul] }
    let yQ : QVec m := WithLp.toLp 2 y
    let vR := augRealEquiv n v
    have hfR_eq : fR = fun x : RVec n ↦
        (1 / 2 : ℝ) * ‖LD x - yQ‖ ^ 2 + (ρ / 2 : ℝ) * ‖x - vR‖ ^ 2 := by
      ext x; dsimp only [fR, LD, yQ, vR]
      rw [bpdnSubproblemObj_def, (conservation_norm_sq (((augRealEquiv n).symm x) - v)).1,
        map_sub, LinearIsometryEquiv.apply_symm_apply]; rfl
    have hgrad : HasGradientAt fR (-((bpdnRealEqOp D).adjoint ν)) xStar := by
      rw [hasGradientAt_iff_hasFDerivAt, hfR_eq]
      have hd1 := hasFDerivAt_half_norm_sq_clm_sub' LD yQ xStar
      have hd2' := (hasFDerivAt_half_norm_sq_clm_sub'
        (ContinuousLinearMap.id ℝ (RVec n)) vR xStar).const_mul ρ
      have hd2 : HasFDerivAt (fun x : RVec n ↦ (ρ / 2 : ℝ) * ‖x - vR‖ ^ 2)
          (ρ • ((1 / 2 : ℝ) •
            (2 • (innerSL ℝ ((ContinuousLinearMap.id ℝ (RVec n)) xStar - vR)).comp
              (ContinuousLinearMap.id ℝ (RVec n))))) xStar := by
        refine hd2'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [ContinuousLinearMap.coe_id', id_eq]; ring
      refine HasFDerivAt.congr_fderiv (hd1.add hd2) ?_
      ext h
      simp only [InnerProductSpace.toDual_apply_apply, inner_neg_left,
        ContinuousLinearMap.adjoint_inner_left, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.coe_id', id_eq,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      have h1 :
          (1 / 2 : ℝ) * (2 * ⟪LD xStar - yQ, LD h⟫) +
            ρ * ((1 / 2 : ℝ) * (2 * ⟪xStar - vR, h⟫)) =
          ⟪WithLp.toLp 2 (D *ᵥ qStar.ofLp - y),
              WithLp.toLp 2 (D *ᵥ ((augRealEquiv n).symm h).ofLp)⟫ +
            ρ * ⟪qStar - v, (augRealEquiv n).symm h⟫ := by
        have hlin1 : LD xStar - yQ = WithLp.toLp 2 (D *ᵥ qStar.ofLp - y) := by
          ext i : 1; dsimp only [LD, xStar, yQ]; simp [LinearIsometryEquiv.symm_apply_apply]
        have hlin2 : LD h = WithLp.toLp 2 (D *ᵥ ((augRealEquiv n).symm h).ofLp) := rfl
        have hlin3 : ⟪xStar - vR, h⟫ = ⟪qStar - v, (augRealEquiv n).symm h⟫ := by
          rw [← (augRealEquiv n).inner_map_map (qStar - v) ((augRealEquiv n).symm h),
            map_sub, LinearIsometryEquiv.apply_symm_apply]
        rw [hlin1, hlin2, hlin3]; ring
      have hstat_diff :
          (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp -
            (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y) =
          -(Dᴴ *ᵥ (fun i : Fin m ↦ ((4 * (lamTilde i).re : ℝ) : ℍ))) := by rw [hstat]; abel
      rw [h1, inner_bpdn_grad_eq_re_dot, hstat_diff]
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, re_neg, neg_inj,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      dsimp only [ν, bpdnRealEqOp]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum]
      rw [Finset.sum_comm, finset_sum_hom' QuaternionAlgebra.re rfl QuaternionAlgebra.re_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm :
          (∑ j : Fin n,
            star (((augRealEquiv n).symm h) j) *
              (star (D i j) * ((4 * (lamTilde i).re : ℝ) : ℍ))) =
          ((4 * (lamTilde i).re : ℝ) : ℍ) *
            star (∑ j : Fin n, D i j * ((augRealEquiv n).symm h) j) := by
        simp only [star_sum, star_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomm : ∀ x : ℍ,
            x * ((4 * (lamTilde i).re : ℝ) : ℍ) = ((4 * (lamTilde i).re : ℝ) : ℍ) * x :=
          fun x ↦ (Quaternion.coe_commutes _ x).symm
        rw [hcomm (star (D i j)), ← mul_assoc, hcomm _, mul_assoc]
      rw [hterm]
      set s : ℍ := ∑ j : Fin n, D i j * ((augRealEquiv n).symm h) j
      have hre_coe : (((4 * (lamTilde i).re : ℝ) : ℍ) * star s).re =
          (4 * (lamTilde i).re) * (star s).re := by simp
      rw [hre_coe, QuaternionAlgebra.re_star, mul_comm]
      ring
    rw [hgrad.gradient, neg_add_cancel]

/-- **Repaired closed-form `q`-update (`eq:tildeqsparseADMM`, `eq:realLambdasparseADMM`,
eqs. (113)–(114))**: given a right inverse `Ainv` of `Dᴴ * D + ρ Iₙ`, the unconstrained minimizer
`qUn = Ainv (ρ v + Dᴴ y)`, and a multiplier `lamTilde` solving
`Re(D Ainv Dᴴ) (4 Re(lamTilde)) = Re(D qUn)`, the closed-form iterate
`qStar = Ainv (ρ v + Dᴴ y - Dᴴ (4 Re(lamTilde)))` satisfies `bpdnSubproblemKKT`. -/
theorem bpdnSubproblem_closedForm_kkt {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (v : QVec n) (ρ : ℝ) (Ainv : Matrix (Fin n) (Fin n) ℍ)
    (hInv : (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) * Ainv = 1)
    {qUn : QVec n}
    (hqUn : qUn.ofLp = Ainv *ᵥ (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y))
    {lamTilde : Fin m → ℍ}
    (hlam : ∀ i : Fin m,
      (((D * Ainv * Dᴴ) *ᵥ (fun j : Fin m ↦ ((4 * (lamTilde j).re : ℝ) : ℍ)) -
        D *ᵥ qUn.ofLp) i).re = 0) :
    let qStar : QVec n := WithLp.toLp 2
      (Ainv *ᵥ (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
        Dᴴ *ᵥ (fun j : Fin m ↦ ((4 * (lamTilde j).re : ℝ) : ℍ))))
    bpdnSubproblemKKT D y v ρ qStar lamTilde := by
  intro qStar
  have hstat :
      (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp =
        ((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
          Dᴴ *ᵥ (fun j : Fin m ↦ ((4 * (lamTilde j).re : ℝ) : ℍ)) := by
    change (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ
      (Ainv *ᵥ (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
        Dᴴ *ᵥ (fun j : Fin m ↦ ((4 * (lamTilde j).re : ℝ) : ℍ)))) = _
    rw [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
  refine ⟨fun i ↦ ?_, hstat⟩
  have hq_decomp :
      qStar.ofLp =
        qUn.ofLp - Ainv *ᵥ (Dᴴ *ᵥ (fun j : Fin m ↦ ((4 * (lamTilde j).re : ℝ) : ℍ))) := by
    change Ainv *ᵥ (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
      Dᴴ *ᵥ (fun j : Fin m ↦ ((4 * (lamTilde j).re : ℝ) : ℍ))) = _
    rw [hqUn, Matrix.mulVec_sub]
  have hDq :
      D *ᵥ qStar.ofLp =
        D *ᵥ qUn.ofLp - (D * Ainv * Dᴴ) *ᵥ (fun j : Fin m ↦ ((4 * (lamTilde j).re : ℝ) : ℍ)) := by
    rw [hq_decomp, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hDq, Pi.sub_apply, QuaternionAlgebra.re_sub, sub_eq_zero]
  have hi := hlam i
  rw [Pi.sub_apply, QuaternionAlgebra.re_sub, sub_eq_zero] at hi
  exact hi.symm

/-- **Unconstrained-feasible special case (line 1433)**: if the unconstrained solution `qUn`
satisfies `Re(D qUn) = 0`, then `lamTilde = 0` and `qStar = qUn` satisfy `bpdnSubproblemKKT`. -/
theorem bpdnSubproblem_unconstrained_feasible_kkt {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ : ℝ) {qUn : QVec n}
    (hun : (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qUn.ofLp =
      ((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y)
    (hfeas : ∀ i : Fin m, ((D *ᵥ qUn.ofLp) i).re = 0) :
    bpdnSubproblemKKT D y v ρ qUn (0 : Fin m → ℍ) := by
  rw [bpdnSubproblemKKT_iff]; refine ⟨hfeas, ?_⟩; rw [hun]
  have h0 : (fun i : Fin m ↦ ((4 * ((0 : Fin m → ℍ) i).re : ℝ) : ℍ)) = 0 := by
    ext i : 1; simp
  rw [h0, Matrix.mulVec_zero, sub_zero]

private lemma quatInvol_conjTranspose_mulVec {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ)
    (lam : Fin m → ℍ) (j : Fin n) :
    quatInvolI (((D.map quatInvolI)ᴴ *ᵥ lam) j) = (Dᴴ *ᵥ (fun i ↦ quatInvolI (lam i))) j ∧
      quatInvolJ (((D.map quatInvolJ)ᴴ *ᵥ lam) j) = (Dᴴ *ᵥ (fun i ↦ quatInvolJ (lam i))) j ∧
      quatInvolK (((D.map quatInvolK)ᴴ *ᵥ lam) j) = (Dᴴ *ᵥ (fun i ↦ quatInvolK (lam i))) j := by
  have hi0 : quatInvolI 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  have hj0 : quatInvolJ 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  have hk0 : quatInvolK 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.map_apply]
    rw [finset_sum_hom' quatInvolI hi0 quatInvolI_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quatInvolI_mul, quatInvolI_star, quatInvolI_invol]
  · simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.map_apply]
    rw [finset_sum_hom' quatInvolJ hj0 quatInvolJ_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quatInvolJ_mul, quatInvolJ_star, quatInvolJ_invol]
  · simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.map_apply]
    rw [finset_sum_hom' quatInvolK hk0 quatInvolK_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quatInvolK_mul, quatInvolK_star, quatInvolK_invol]

/-- **KKT bridge from `Proposition 4` / `Proposition 5` (`IsQuatKKT`) to `bpdnSubproblemKKT`
(eqs. (111)–(112))**: formulating the pure-quaternion output constraint `Re(D q) = 0` as the widely
affine equality constraint `(D, D^i, D^j, D^k)` makes `IsQuatKKT` equivalent to
`bpdnSubproblemKKT`. -/
theorem bpdnSubproblem_isQuatKKT_iff {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ : ℝ) (qStar : QVec n) (lamTilde : Fin m → ℍ) :
    IsQuatKKT Set.univ (bpdnSubproblemObj D y v ρ) (fun (_ : Fin 0) _ ↦ 0)
        D (D.map quatInvolI) (D.map quatInvolJ) (D.map quatInvolK) 0 qStar (fun _ ↦ 0)
        lamTilde ↔
      bpdnSubproblemKKT D y v ρ qStar lamTilde := by
  have hbpdn_split : bpdnSubproblemObj D y v ρ =
      fun u : QVec n ↦ widelyLsObj D 0 0 0 y u + ρ * ((1 / 2 : ℝ) * ‖u - v‖ ^ 2) := by
    ext u; rw [bpdnSubproblemObj_def, widelyLsObj_def]
    have hwa : widelyAffineMap D 0 0 0 u = D *ᵥ u.ofLp := by
      ext i : 1; simp [widelyAffineMap_apply, Matrix.mulVec, dotProduct]
    rw [hwa]; ring
  have hdiff1 : DifferentiableAt ℝ
      (fun x : RVec n ↦ widelyLsObj D 0 0 0 y ((augRealEquiv n).symm x))
      (augRealEquiv n qStar) := by
    have hf : (fun x : RVec n ↦ widelyLsObj D 0 0 0 y ((augRealEquiv n).symm x)) =
        fun x ↦ (1 / 2 : ℝ) *
          ‖realAugLinOfWidely D 0 0 0 x - augRealEquiv m (WithLp.toLp 2 y)‖ ^ 2 :=
      funext fun x ↦ by rw [widelyLsObj_eq_realAug, LinearIsometryEquiv.apply_symm_apply]
    rw [hf]
    exact (hasFDerivAt_half_norm_sq_clm_sub' (realAugLinOfWidely D 0 0 0)
      (augRealEquiv m (WithLp.toLp 2 y)) (augRealEquiv n qStar)).differentiableAt
  have hdiff2 : DifferentiableAt ℝ
      (fun x : RVec n ↦ ρ * ((1 / 2 : ℝ) * ‖(augRealEquiv n).symm x - v‖ ^ 2))
      (augRealEquiv n qStar) := by
    have hf : (fun x : RVec n ↦ ρ * ((1 / 2 : ℝ) * ‖(augRealEquiv n).symm x - v‖ ^ 2)) =
        fun x ↦ ρ * ((1 / 2 : ℝ) * ‖x - augRealEquiv n v‖ ^ 2) :=
      funext fun x ↦ by
        rw [(conservation_norm_sq _).1, map_sub, LinearIsometryEquiv.apply_symm_apply]
    rw [hf]
    exact (hasFDerivAt_half_norm_sq_clm_sub' (ContinuousLinearMap.id ℝ (RVec n))
      (augRealEquiv n v) (augRealEquiv n qStar)).differentiableAt.const_mul ρ
  have hf₀_diff : DifferentiableAt ℝ (augRealFun (bpdnSubproblemObj D y v ρ))
      (augRealEquiv n qStar) := by
    have hfun : augRealFun (bpdnSubproblemObj D y v ρ) =
        fun x : RVec n ↦
          widelyLsObj D 0 0 0 y ((augRealEquiv n).symm x) +
            ρ * ((1 / 2 : ℝ) * ‖(augRealEquiv n).symm x - v‖ ^ 2) := by
      ext x; rw [augRealFun_apply, hbpdn_split]
    rw [hfun]; exact hdiff1.add hdiff2
  have hg_diff : ∀ i : Fin 0,
      DifferentiableAt ℝ (augRealFun (fun _ ↦ (0 : ℝ))) (augRealEquiv n qStar) :=
    fun i ↦ Fin.elim0 i
  have hgrad_obj :
      quatConjGrad (bpdnSubproblemObj D y v ρ) qStar =
        ((1 / 4 : ℝ) : ℍ) •
          WithLp.toLp 2 (Dᴴ *ᵥ (D *ᵥ qStar.ofLp - y) + ((ρ : ℝ) : ℍ) • (qStar.ofLp - v.ofLp)) := by
    have hi0 : quatInvolI 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
    have hj0 : quatInvolJ 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
    have hk0 : quatInvolK 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
    rw [hbpdn_split, quatConjGrad_add hdiff1 hdiff2, quatConjGrad_smul,
      quatConjGrad_half_norm_sq_widelyAffine, quatConjGrad_half_norm_sq_sub]
    ext j : 1
    simp only [PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.conjTranspose_zero, Matrix.zero_mulVec, Pi.zero_apply, hi0, hj0, hk0, add_zero,
      PiLp.sub_apply]
    have hwa : widelyAffineMap D 0 0 0 qStar = D *ᵥ qStar.ofLp := by
      ext i : 1; simp [widelyAffineMap_apply, Matrix.mulVec, dotProduct]
    rw [hwa, ← mul_assoc ((ρ : ℝ) : ℍ), Quaternion.coe_commutes ρ ((1 / 4 : ℝ) : ℍ), mul_assoc]
    change ((1 / 4 : ℝ) : ℍ) * (Dᴴ *ᵥ (D *ᵥ qStar.ofLp - y)) j +
        ((1 / 4 : ℝ) : ℍ) * ((ρ : ℍ) * (qStar j - v j)) =
      ((1 / 4 : ℝ) : ℍ) * ((Dᴴ *ᵥ (D *ᵥ qStar.ofLp - y)) j + (ρ : ℍ) * (qStar j - v j))
    rw [mul_add]
  have hmult :
      WithLp.toLp 2 (fun j : Fin n ↦
          (Dᴴ *ᵥ lamTilde) j + quatInvolI (((D.map quatInvolI)ᴴ *ᵥ lamTilde) j) +
            quatInvolJ (((D.map quatInvolJ)ᴴ *ᵥ lamTilde) j) +
            quatInvolK (((D.map quatInvolK)ᴴ *ᵥ lamTilde) j)) =
        WithLp.toLp 2 (Dᴴ *ᵥ (fun i : Fin m ↦ ((4 * (lamTilde i).re : ℝ) : ℍ))) := by
    ext j : 1
    dsimp only
    obtain ⟨hI, hJ, hK⟩ := quatInvol_conjTranspose_mulVec D lamTilde j
    rw [hI, hJ, hK]
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have h4 := congrArg (fun z : ℍ ↦ ((4 : ℝ) : ℍ) * z) (re_eq_involution_sum (lamTilde i))
    rw [Algebra.smul_def, ← mul_assoc] at h4
    have h41 : ((4 : ℝ) : ℍ) * algebraMap ℝ ℍ (1 / 4 : ℝ) = 1 := by
      change ((4 : ℝ) : ℍ) * ((1 / 4 : ℝ) : ℍ) = 1
      rw [← Quaternion.coe_mul]; norm_num
    rw [h41, one_mul] at h4
    rw [Quaternion.coe_mul, ← h4]
  have hstat_iff :
      quatConjGrad (fun q ↦ quatLagrangian (bpdnSubproblemObj D y v ρ) (fun (_ : Fin 0) _ ↦ 0)
          D (D.map quatInvolI) (D.map quatInvolJ) (D.map quatInvolK) 0 q (fun _ ↦ 0) lamTilde)
          qStar = 0 ↔
        (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp =
          ((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
            Dᴴ *ᵥ (fun i : Fin m ↦ ((4 * (lamTilde i).re : ℝ) : ℍ)) := by
    rw [quatLagrangian_stationarity_iff hf₀_diff hg_diff, hgrad_obj, hmult]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hlhs_eq :
        ((1 / 4 : ℝ) : ℍ) •
            WithLp.toLp 2 (Dᴴ *ᵥ (D *ᵥ qStar.ofLp - y) + ((ρ : ℝ) : ℍ) • (qStar.ofLp - v.ofLp)) +
          ((1 / 4 : ℝ) : ℍ) •
            WithLp.toLp 2 (Dᴴ *ᵥ (fun i : Fin m ↦ ((4 * (lamTilde i).re : ℝ) : ℍ))) =
          ((1 / 4 : ℝ) : ℍ) • WithLp.toLp 2
            ((Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp -
              (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
                Dᴴ *ᵥ (fun i : Fin m ↦ ((4 * (lamTilde i).re : ℝ) : ℍ)))) := by
      ext j : 1
      simp only [PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ← mul_add]
      congr 1
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sub]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
      abel
    rw [hlhs_eq]
    constructor
    · intro h0
      have h41 : (4 : ℍ) * ((1 / 4 : ℝ) : ℍ) = 1 := by
        change ((4 : ℝ) : ℍ) * ((1 / 4 : ℝ) : ℍ) = 1
        rw [← Quaternion.coe_mul]; norm_num
      have hscaled := congrArg (fun w : QVec n ↦ (4 : ℍ) • w) h0
      rw [smul_smul, h41, one_smul, smul_zero] at hscaled
      have hvec := congrArg WithLp.ofLp hscaled
      rw [WithLp.ofLp_toLp, WithLp.ofLp_zero, sub_eq_zero] at hvec
      exact hvec
    · intro heq
      rw [heq, sub_self]
      ext j : 1; simp
  rw [isQuatKKT_iff, bpdnSubproblemKKT_iff]
  constructor
  · rintro ⟨_, _, haff, _, _, hstat⟩
    rw [sub_zero, ← pureQuat_output_iff_widelyAffine] at haff
    exact ⟨haff, hstat_iff.mp hstat⟩
  · rintro ⟨hfeas, hstat⟩
    refine ⟨Set.mem_univ _, fun i ↦ Fin.elim0 i, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      hstat_iff.mpr hstat⟩
    rw [sub_zero, ← pureQuat_output_iff_widelyAffine]
    exact hfeas

/-- **Invertibility of the 3D BPDN subproblem normal matrix (eqs. (113)–(114))**: for `ρ > 0`,
`Dᴴ * D + ρ • 1` has a two-sided inverse over `ℍ`. -/
theorem exists_bpdn_normalMat_inv {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Ainv : Matrix (Fin n) (Fin n) ℍ,
      (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) * Ainv = 1 ∧
        Ainv * (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) = 1 :=
  exists_quat_gram_normalMat_inv D hρ

/-- **Existence and explicit closed-form 3D BPDN `q`-update (`eq:tildeqsparseADMM`,
`eq:realLambdasparseADMM`, eqs. (113)–(114))**: for `ρ > 0` and real row-independence
`∀ u : Fin m → ℝ, Dᴴ *ᵥ (fun j ↦ (u j : ℍ)) = 0 → u = 0`, the normal matrix
`Dᴴ * D + ρ Iₙ` has a two-sided inverse `Ainv`, the real projection matrix `S = Re(D Ainv Dᴴ)`
is invertible (`IsUnit S`), and `Re(lamTilde) = (1 / 4) S⁻¹ Re(D qUn)` with
`qStar = Ainv (ρ v + Dᴴ y - Dᴴ (4 Re(lamTilde)))` satisfies `bpdnSubproblemKKT`. -/
theorem exists_bpdnSubproblem_closedForm_kkt {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) {ρ : ℝ} (hρ : 0 < ρ)
    (hrow : ∀ u : Fin m → ℝ, Dᴴ *ᵥ (fun j : Fin m ↦ (u j : ℍ)) = 0 → u = 0) :
    ∃ (Ainv : Matrix (Fin n) (Fin n) ℍ) (lamTilde : Fin m → ℍ) (qStar : QVec n),
      let S : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ((D * Ainv * Dᴴ) i j).re
      let qUn : QVec n := WithLp.toLp 2 (Ainv *ᵥ (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y))
      (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) * Ainv = 1 ∧
        Ainv * (Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) = 1 ∧
        IsUnit S ∧
        (∀ i : Fin m, (lamTilde i).re =
          (1 / 4 : ℝ) * (S⁻¹ *ᵥ fun k : Fin m ↦ ((D *ᵥ qUn.ofLp) k).re) i) ∧
        qStar = WithLp.toLp 2 (Ainv *ᵥ (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
          Dᴴ *ᵥ (fun j : Fin m ↦ ((4 * (lamTilde j).re : ℝ) : ℍ)))) ∧
        bpdnSubproblemKKT D y v ρ qStar lamTilde := by
  obtain ⟨Ainv, hMR, hML⟩ := exists_bpdn_normalMat_inv D hρ
  let M : Matrix (Fin n) (Fin n) ℍ :=
    Dᴴ * D + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)
  let S : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ((D * Ainv * Dᴴ) i j).re
  have hS_unit : IsUnit S := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u₁ u₂ hu
    let u : Fin m → ℝ := u₁ - u₂
    have hu0 : S *ᵥ u = 0 := by
      dsimp only [u]; rw [Matrix.mulVec_sub, hu, sub_self]
    have hdot0 : u ⬝ᵥ (S *ᵥ u) = 0 := by rw [hu0, dotProduct_zero]
    let uH : Fin m → ℍ := fun i ↦ (u i : ℍ)
    let w : Fin n → ℍ := Dᴴ *ᵥ uH
    let z : Fin n → ℍ := Ainv *ᵥ w
    have hdot_eq : u ⬝ᵥ (S *ᵥ u) = (∑ i : Fin m, star (uH i) * ((D * Ainv * Dᴴ) *ᵥ uH) i).re := by
      rw [finset_sum_hom' QuaternionAlgebra.re rfl QuaternionAlgebra.re_add]
      simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [finset_sum_hom' QuaternionAlgebra.re rfl QuaternionAlgebra.re_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hstar_uH : star (uH i) = (u i : ℍ) := by simp [uH]
      have hre1 : (((u i : ℍ) * ((D * Ainv * Dᴴ) i j * (u j : ℍ))).re) =
          u i * ((D * Ainv * Dᴴ) i j).re * u j := by
        rw [← Quaternion.coe_commutes (u j) ((D * Ainv * Dᴴ) i j)]
        have h2 : (((u j : ℍ) * (D * Ainv * Dᴴ) i j).re) =
            u j * ((D * Ainv * Dᴴ) i j).re := by simp
        have h1 : (((u i : ℍ) * ((u j : ℍ) * (D * Ainv * Dᴴ) i j)).re) =
            u i * ((u j : ℍ) * (D * Ainv * Dᴴ) i j).re := by simp
        rw [h1, h2]; ring
      rw [hstar_uH]
      change u i * (((D * Ainv * Dᴴ) i j).re * u j) =
        ((u i : ℍ) * ((D * Ainv * Dᴴ) i j * (u j : ℍ))).re
      rw [hre1]; ring
    have hMz_eq : M *ᵥ z = w := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, hMR, Matrix.one_mulVec]
    have hDu_eq : (D * Ainv * Dᴴ) *ᵥ uH = D *ᵥ z := by
      dsimp only [z, w]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hw_eq : (∑ i : Fin m, star (uH i) * (D *ᵥ z) i).re =
        (∑ k : Fin n, star (z k) * (M *ᵥ z) k).re := by
      have hstar_w : ∀ k : Fin n, star (w k) = ∑ i : Fin m, star (uH i) * D i k := by
        intro k
        simp only [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
          star_star]
      have hsum_Dz :
          (∑ i : Fin m, star (uH i) * (D *ᵥ z) i) = ∑ k : Fin n, star (w k) * z k := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hstar_w k, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
      rw [hsum_Dz, hMz_eq, finset_sum_hom' QuaternionAlgebra.re rfl QuaternionAlgebra.re_add,
        finset_sum_hom' QuaternionAlgebra.re rfl QuaternionAlgebra.re_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hre_rev : (star (w k) * z k).re = (star (z k) * w k).re := by
        simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
          QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
        ring
      exact hre_rev
    have hnormSq : ∀ q : ℍ, (star q * q).re = ‖q‖ ^ 2 := fun q ↦ by
      rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
      ring
    have hquad :
        (∑ k : Fin n, star (z k) * (M *ᵥ z) k).re =
          (∑ i : Fin m, ‖(D *ᵥ z) i‖ ^ 2) + ρ * ∑ k : Fin n, ‖z k‖ ^ 2 := by
      have hMz : M *ᵥ z = Dᴴ *ᵥ (D *ᵥ z) + ((ρ : ℝ) : ℍ) • z := by
        dsimp only [M]
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hreD :
          (∑ k : Fin n, star (z k) * (Dᴴ *ᵥ (D *ᵥ z)) k).re = ∑ i : Fin m, ‖(D *ᵥ z) i‖ ^ 2 := by
        have hsum_eq :
            (∑ k : Fin n, star (z k) * (Dᴴ *ᵥ (D *ᵥ z)) k) =
              ∑ i : Fin m, star ((D *ᵥ z) i) * (D *ᵥ z) i := by
          have h1 :
              (∑ k : Fin n, star (z k) * (Dᴴ *ᵥ (D *ᵥ z)) k) =
                ∑ k : Fin n, ∑ i : Fin m, star (z k) * (star (D i k) * (D *ᵥ z) i) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum]
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hstar_Dz : star ((D *ᵥ z) i) = ∑ k : Fin n, star (z k) * star (D i k) := by
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
          rw [hstar_Dz, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
        rw [hsum_eq, finset_sum_hom' QuaternionAlgebra.re rfl QuaternionAlgebra.re_add]
        exact Finset.sum_congr rfl fun i _ ↦ hnormSq ((D *ᵥ z) i)
      have hre_rho :
          (∑ k : Fin n, star (z k) * (((ρ : ℝ) : ℍ) • z) k).re = ρ * ∑ k : Fin n, ‖z k‖ ^ 2 := by
        rw [finset_sum_hom' QuaternionAlgebra.re rfl QuaternionAlgebra.re_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (star (z k) * ((ρ : ℍ) * z k)).re = ρ * ‖z k‖ ^ 2
        rw [← mul_assoc, ← Quaternion.coe_commutes ρ (star (z k)), mul_assoc]
        have hre_mul : ((ρ : ℍ) * (star (z k) * z k)).re = ρ * (star (z k) * z k).re := by simp
        rw [hre_mul, hnormSq]
      rw [hMz]
      simp_rw [Pi.add_apply, mul_add]
      rw [Finset.sum_add_distrib, QuaternionAlgebra.re_add, hreD, hre_rho]
    rw [hdot_eq, hDu_eq, hw_eq, hquad] at hdot0
    have hD_nn : 0 ≤ ∑ i : Fin m, ‖(D *ᵥ z) i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hz_nn : 0 ≤ ∑ k : Fin n, ‖z k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmul_le : ρ * ∑ k : Fin n, ‖z k‖ ^ 2 ≤ 0 := by linarith
    have hmul_nn : 0 ≤ ρ * ∑ k : Fin n, ‖z k‖ ^ 2 := mul_nonneg hρ.le hz_nn
    have hz_sum0 : ∑ k : Fin n, ‖z k‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (le_antisymm hmul_le hmul_nn)).resolve_left hρ.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hz_sum0
    have hz0 : z = 0 := by
      ext k : 1
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hz_sum0 k (Finset.mem_univ _)))
    have hw0 : Dᴴ *ᵥ uH = 0 := by
      change w = 0
      rw [← hMz_eq, hz0, Matrix.mulVec_zero]
    have hu_eq : u = 0 := hrow u hw0
    ext i : 1
    exact sub_eq_zero.mp (congrFun hu_eq i)
  let qUn : QVec n := WithLp.toLp 2 (Ainv *ᵥ (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y))
  let lamRe : Fin m → ℝ := (1 / 4 : ℝ) • (S⁻¹ *ᵥ fun k : Fin m ↦ ((D *ᵥ qUn.ofLp) k).re)
  let lamTilde : Fin m → ℍ := fun i ↦ (lamRe i : ℍ)
  let qStar : QVec n := WithLp.toLp 2 (Ainv *ᵥ (((ρ : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
    Dᴴ *ᵥ (fun j : Fin m ↦ ((4 * (lamTilde j).re : ℝ) : ℍ))))
  refine ⟨Ainv, lamTilde, qStar, hMR, hML, hS_unit, fun i ↦ rfl, rfl, ?_⟩
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  refine bpdnSubproblem_closedForm_kkt D y v ρ Ainv hMR (qUn := qUn) rfl fun i ↦ ?_
  have h4_lam : (fun j : Fin m ↦ 4 * (lamTilde j).re) =
      S⁻¹ *ᵥ fun k : Fin m ↦ ((D *ᵥ qUn.ofLp) k).re := by
    ext j : 1
    change 4 * ((1 / 4 : ℝ) * (S⁻¹ *ᵥ fun k : Fin m ↦ ((D *ᵥ qUn.ofLp) k).re) j) = _
    ring
  have hre_mul :
      (((D * Ainv * Dᴴ) *ᵥ (fun j : Fin m ↦ ((4 * (lamTilde j).re : ℝ) : ℍ))) i).re =
        (S *ᵥ fun j : Fin m ↦ 4 * (lamTilde j).re) i := by
    simp only [Matrix.mulVec, dotProduct, S, Matrix.of_apply]
    rw [finset_sum_hom' QuaternionAlgebra.re rfl QuaternionAlgebra.re_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((D * Ainv * Dᴴ) i j * ((4 * (lamTilde j).re : ℝ) : ℍ)).re = _
    simp
  rw [Pi.sub_apply, QuaternionAlgebra.re_sub, hre_mul, h4_lam, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv S hS_det, Matrix.one_mulVec, sub_self]

/-! ### Compiling Source Discrepancy Counterexamples -/

/-- **Counterexample 1 (Appendix A, line 1490)**: for `p = 1, n = 1`, `A₁ = 0, A₂ = 0`,
`A₃ = Matrix.of fun _ _ ↦ 1`, `A₄ = 0`, `q = WithLp.toLp 2 ![1]`, `b = ![0]`, the true gradient
`quatConjGrad` has `(0)`-entry `(1 / 4 : ℝ) ≠ 0`, whereas the paper's formula with `A₂ᴴ` repeated in
place of `A₃ᴴ, A₄ᴴ` evaluates to `0`. -/
theorem erratum_appendixA_counterexample :
    let A₁ : Matrix (Fin 1) (Fin 1) ℍ := 0
    let A₂ : Matrix (Fin 1) (Fin 1) ℍ := 0
    let A₃ : Matrix (Fin 1) (Fin 1) ℍ := Matrix.of fun _ _ ↦ 1
    let A₄ : Matrix (Fin 1) (Fin 1) ℍ := 0
    let q : QVec 1 := WithLp.toLp 2 ![1]
    let b : Fin 1 → ℍ := ![0]
    let r : QVec 1 := WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q - b)
    let paperGrad : QVec 1 := ((1 / 4 : ℝ) : ℍ) •
      WithLp.toLp 2 (fun i : Fin 1 ↦
        (A₁ᴴ *ᵥ r.ofLp) i + quatInvolI ((A₂ᴴ *ᵥ r.ofLp) i) +
          quatInvolJ ((A₂ᴴ *ᵥ r.ofLp) i) + quatInvolK ((A₂ᴴ *ᵥ r.ofLp) i))
    quatConjGrad (widelyLsObj A₁ A₂ A₃ A₄ b) q ≠ paperGrad ∧
      quatConjGrad (widelyLsObj A₁ A₂ A₃ A₄ b) q 0 = ((1 / 4 : ℝ) : ℍ) ∧
      paperGrad 0 = 0 := by
  intro A₁ A₂ A₃ A₄ q b r paperGrad
  have htrue : quatConjGrad (widelyLsObj A₁ A₂ A₃ A₄ b) q 0 = ((1 / 4 : ℝ) : ℍ) := by
    rw [quatConjGrad_half_norm_sq_widelyAffine]
    simp only [A₁, A₂, A₃, A₄, q, b, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_fin_one, widelyAffineMap_apply,
      Pi.sub_apply, sub_zero]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  have hpaper : paperGrad 0 = 0 := by
    dsimp only [paperGrad]
    simp only [A₁, A₂, Matrix.conjTranspose_zero, Matrix.zero_mulVec, Pi.zero_apply]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  refine ⟨fun heq ↦ ?_, htrue, hpaper⟩
  have h0 := congrFun (congrArg WithLp.ofLp heq) 0
  change quatConjGrad (widelyLsObj A₁ A₂ A₃ A₄ b) q 0 = paperGrad 0 at h0
  rw [htrue, hpaper] at h0
  have hre : (((1 / 4 : ℝ) : ℍ)).re = (0 : ℍ).re := congrArg QuaternionAlgebra.re h0
  have hre1 : (((1 / 4 : ℝ) : ℍ)).re = (1 / 4 : ℝ) := rfl
  rw [hre1, QuaternionAlgebra.re_zero] at hre
  norm_num at hre

/-- **Counterexample 2 (Section VI-B, eqs. (113)–(114), lines 1419–1424)**: for `m = 1, n = 1`,
`ρ = 2`, `D = Matrix.of fun _ _ ↦ 1`, `y = ![0]`, `v = WithLp.toLp 2 ![qi]`, the repaired KKT
solution `qStar = WithLp.toLp 2 ![(2 / 3 : ℝ) • qi]` satisfies `bpdnSubproblemKKT` with
`lamTilde = ![0]`, whereas the paper's formula with `Dᴴ D + I` in place of `Dᴴ D + ρ I` gives
`qPaper = WithLp.toLp 2 ![qi]`, which violates stationarity (`3 • qi ≠ 2 • qi`). -/
theorem erratum_sectionVIB_rho_counterexample :
    let D : Matrix (Fin 1) (Fin 1) ℍ := Matrix.of fun _ _ ↦ 1
    let y : Fin 1 → ℍ := ![0]
    let v : QVec 1 := WithLp.toLp 2 ![qi]
    let qStar : QVec 1 := WithLp.toLp 2 ![(2 / 3 : ℝ) • qi]
    let qPaper : QVec 1 := WithLp.toLp 2 ![qi]
    bpdnSubproblemKKT D y v 2 qStar ![0] ∧
      (Dᴴ * D + (1 : Matrix (Fin 1) (Fin 1) ℍ)) *ᵥ qPaper.ofLp =
        ((2 : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
          Dᴴ *ᵥ (fun i : Fin 1 ↦ ((4 * ((![0] : Fin 1 → ℍ) i).re : ℝ) : ℍ)) ∧
      ¬ bpdnSubproblemKKT D y v 2 qPaper ![0] := by
  intro D y v qStar qPaper
  have hkkt_star : bpdnSubproblemKKT D y v 2 qStar ![0] := by
    rw [bpdnSubproblemKKT_iff]; refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i; simp [D, qStar, Matrix.mulVec, dotProduct]
    · ext i : 1; fin_cases i
      simp only [D, y, v, qStar, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.mul_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_fin_one, QuaternionAlgebra.re_zero]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
      · simp [qi_def]
      · simp [qi_def]; norm_num
      · simp [qi_def]
      · simp [qi_def]
  have hpaper_eq :
      (Dᴴ * D + (1 : Matrix (Fin 1) (Fin 1) ℍ)) *ᵥ qPaper.ofLp =
        ((2 : ℝ) : ℍ) • v.ofLp + Dᴴ *ᵥ y -
          Dᴴ *ᵥ (fun i : Fin 1 ↦ ((4 * ((![0] : Fin 1 → ℍ) i).re : ℝ) : ℍ)) := by
    ext i : 1; fin_cases i
    simp only [D, y, v, qPaper, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.mul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_fin_one,
      QuaternionAlgebra.re_zero]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · simp [qi_def]
    · simp [qi_def]; norm_num
    · simp [qi_def]
    · simp [qi_def]
  refine ⟨hkkt_star, hpaper_eq, fun hbad ↦ ?_⟩
  rw [bpdnSubproblemKKT_iff] at hbad
  have h0 := congrFun hbad.2 0
  simp only [D, y, v, qPaper, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.mul_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.cons_val_fin_one, QuaternionAlgebra.re_zero] at h0
  have himI := congrArg QuaternionAlgebra.imI h0; simp [qi_def] at himI

end

end Papers.arxiv_2102_02763
