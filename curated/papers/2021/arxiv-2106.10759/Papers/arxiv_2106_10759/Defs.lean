module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armin Moharrer, Khashayar Kamran, Edmund
   Yeh, Stratis Ioannidis, "Robust Regression via Model Based Methods", arXiv:2106.10759 (v1),
   https://arxiv.org/abs/2106.10759. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Robust Regression Problem Formulation, Applications, and MBO/SADM Definitions

This module formalizes the core mathematical objects of Moharrer, Kamran, Yeh, and Ioannidis,
*Robust Regression via Model Based Methods* (`arXiv:2106.10759v1`), Sections 3, 4, and 5.1, on
canonical `EuclideanSpace`, `PiLp`, `fderiv`, `VariationalAnalysis.charIndicator`, and
`VariationalAnalysis.limitingSubdiff` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10759.lpNorm` and `Papers.arxiv_2106_10759.linfNorm`: the $\ell_p$ and
  $\ell_\infty$ norms on `EuclideanSpace ℝ (Fin N)` via Mathlib's `PiLp`.
- `Papers.arxiv_2106_10759.jacobianEntry` and `Papers.arxiv_2106_10759.jacobianMatrix`:
  entries and matrix representation of the Jacobian $D_{F_i}(\theta)$ of
  $\theta \mapsto F(\theta; x)$ with respect to the standard orthonormal basis.
- `Papers.arxiv_2106_10759.robustRegFiniteObj` and `Papers.arxiv_2106_10759.robustRegObj`:
  the constrained $\ell_p$ robust regression objective of Problem ``.
- `Papers.arxiv_2106_10759.lassoReg`, `Papers.arxiv_2106_10759.ridgeReg`,
  `Papers.arxiv_2106_10759.autoencoderResidual`, `Papers.arxiv_2106_10759.multiTargetResidual`,
  `Papers.arxiv_2106_10759.matrixFactorizationResidual`,
  `Papers.arxiv_2106_10759.matrixFactorizationPackedResidual`, `Papers.arxiv_2106_10759.lpBall`,
  `Papers.arxiv_2106_10759.nonnegLpBall`, and `Papers.arxiv_2106_10759.stackedAutoencoderSet`:
  concrete regularizers, residual maps, and constraint sets from Section ``.
- `Papers.arxiv_2106_10759.modelFiniteObj`, `Papers.arxiv_2106_10759.modelObj`,
  `Papers.arxiv_2106_10759.proxModelFiniteObj`, `Papers.arxiv_2106_10759.proxModelObj`,
  `Papers.arxiv_2106_10759.modelImprove`, `Papers.arxiv_2106_10759.mboStep`,
  `Papers.arxiv_2106_10759.SatisfiesArmijo`, and `Papers.arxiv_2106_10759.IsStationaryPoint`:
  model-based optimization (MBO) objects from Section `` and Appendix
  ``.
- `Papers.arxiv_2106_10759.sadmSampleObj`, `Papers.arxiv_2106_10759.sadmAvgObj`,
  `Papers.arxiv_2106_10759.sadmRegObj`, and `Papers.arxiv_2106_10759.sadmBatchSampleObj`:
  inner subproblem splitting functions from Section `` and Appendix
  ``.

## Source correspondence

- Problem formulation: `main.tex`, lines 241--248 (``).
- Applications (auto-encoders, multi-target regression, matrix factorization): `main.tex`,
  lines 287--335 (``).
- Model function and MBO iterations: `main.tex`, lines 354--365 (``,
  ``, ``) and `suppl.tex`, lines 7--29 (``,
  ``).
- SADM objective splitting: `main.tex`, lines 458--473 (``,
  ``, ``) and `suppl.tex`, lines 257--259
  (``).

## Formalization notes

None in this module; see `Papers/arxiv_2106_10759/README.md` (`## Formalization Notes`) for
statement discrepancies in Section 5 and Appendices C--D.
-/

public section

namespace Papers.arxiv_2106_10759

open Filter Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### $\ell_p$ and $\ell_\infty$ norms and Jacobian representation on `EuclideanSpace` -/

/-- The $\ell_p$ norm $\|v\|_p$ of a vector $v \in \mathbb{R}^N$ (`EuclideanSpace ℝ (Fin N)`),
realized via Mathlib's `PiLp (ENNReal.ofReal p)`. -/
noncomputable def lpNorm (p : ℝ) {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp v)‖

theorem lpNorm_def (p : ℝ) {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    lpNorm p v = ‖WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp v)‖ := by
  rfl

/-- Explicit coordinate sum formula $\|v\|_p = (\sum_{i=1}^N |v_i|^p)^{1/p}$ for $p > 0$. -/
theorem lpNorm_eq_sum {p : ℝ} (hp : 0 < p) {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    lpNorm p v = (∑ i : Fin N, |v i| ^ p) ^ (1 / p) := by
  have htoReal : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp.le]
    exact hp
  rw [lpNorm_def, PiLp.norm_eq_sum htoReal, ENNReal.toReal_ofReal hp.le]
  simp [Real.norm_eq_abs]

@[simp]
theorem lpNorm_zero {p : ℝ} (h0 : 0 < p) (N : ℕ) :
    lpNorm p (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  rw [lpNorm_eq_sum h0]
  simp [Real.zero_rpow h0.ne', Real.zero_rpow (inv_ne_zero h0.ne')]

theorem lpNorm_nonneg {p : ℝ} (hp : 0 < p) {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    0 ≤ lpNorm p v := by
  rw [lpNorm_eq_sum hp]
  positivity

@[simp]
theorem lpNorm_neg {p : ℝ} (hp : 0 < p) {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    lpNorm p (-v) = lpNorm p v := by
  rw [lpNorm_eq_sum hp, lpNorm_eq_sum hp]
  simp

theorem lpNorm_smul {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    lpNorm p (c • v) = |c| * lpNorm p v := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_def, lpNorm_def]
  change ‖c • WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp v)‖ =
    |c| * ‖WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp v)‖
  rw [norm_smul, Real.norm_eq_abs]

theorem lpNorm_add_le {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_def, lpNorm_def, lpNorm_def]
  exact norm_add_le (WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp u))
    (WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp v))

theorem lpNorm_sub_le {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (u v w : EuclideanSpace ℝ (Fin N)) :
    lpNorm p (u - w) ≤ lpNorm p (u - v) + lpNorm p (v - w) := by
  have heq : u - w = (u - v) + (v - w) := (sub_add_sub_cancel u v w).symm
  rw [heq]
  exact lpNorm_add_le hp (u - v) (v - w)

theorem abs_lpNorm_sub_lpNorm_le {p : ℝ} (hp : 1 ≤ p) {N : ℕ}
    (u v : EuclideanSpace ℝ (Fin N)) :
    |lpNorm p u - lpNorm p v| ≤ lpNorm p (u - v) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_def, lpNorm_def, lpNorm_def]
  exact abs_norm_sub_norm_le (WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp u))
    (WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp v))

theorem convexOn_lpNorm {p : ℝ} (hp : 1 ≤ p) (N : ℕ) :
    ConvexOn ℝ Set.univ (lpNorm p : EuclideanSpace ℝ (Fin N) → ℝ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _hab ↦ ?_⟩
  calc lpNorm p (a • u + b • v)
      ≤ lpNorm p (a • u) + lpNorm p (b • v) := lpNorm_add_le hp _ _
    _ = |a| * lpNorm p u + |b| * lpNorm p v := by rw [lpNorm_smul hp, lpNorm_smul hp]
    _ = a * lpNorm p u + b * lpNorm p v := by rw [abs_of_nonneg ha, abs_of_nonneg hb]

theorem lpNorm_one_eq_sum {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    lpNorm 1 v = ∑ i : Fin N, |v i| := by
  simp [lpNorm_eq_sum zero_lt_one]

theorem lpNorm_two_eq_norm {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    lpNorm 2 v = ‖v‖ := by
  rw [lpNorm_def]
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [h2]

/-- The $\ell_\infty$ norm $\|v\|_\infty = \sup_i |v_i|$ on `EuclideanSpace ℝ (Fin N)` via
`PiLp ∞`. -/
noncomputable def linfNorm {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖WithLp.toLp ⊤ (WithLp.ofLp v)‖

theorem linfNorm_def {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    linfNorm v = ‖WithLp.toLp ⊤ (WithLp.ofLp v)‖ := by
  rfl

theorem linfNorm_eq_norm_ofLp {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    linfNorm v = ‖WithLp.ofLp v‖ := by
  rw [linfNorm_def]
  exact PiLp.norm_toLp (WithLp.ofLp v)

theorem abs_apply_le_linfNorm {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    |v i| ≤ linfNorm v := by
  rw [linfNorm_eq_norm_ofLp, ← Real.norm_eq_abs]
  exact norm_le_pi_norm (WithLp.ofLp v) i

theorem linfNorm_le_iff {N : ℕ} {v : EuclideanSpace ℝ (Fin N)} {M : ℝ} (hM : 0 ≤ M) :
    linfNorm v ≤ M ↔ ∀ i : Fin N, |v i| ≤ M := by
  rw [linfNorm_eq_norm_ofLp, pi_norm_le_iff_of_nonneg hM]
  simp [Real.norm_eq_abs]

/-- Coordinatewise bound $\|v\|_p \le N^{1/p} M$ whenever $|v_i| \le M$ for all $i$. -/
theorem lpNorm_le_rpow_card_mul {p : ℝ} (hp : 0 < p) {N : ℕ}
    {v : EuclideanSpace ℝ (Fin N)} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ i : Fin N, |v i| ≤ M) :
    lpNorm p v ≤ (N : ℝ) ^ (1 / p) * M := by
  rw [lpNorm_eq_sum hp]
  have hsum : ∑ i : Fin N, |v i| ^ p ≤ (N : ℝ) * M ^ p := by
    calc ∑ i : Fin N, |v i| ^ p
        ≤ ∑ _i : Fin N, M ^ p := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Real.rpow_le_rpow (abs_nonneg _) (hv i) hp.le
      _ = (N : ℝ) * M ^ p := by simp
  calc (∑ i : Fin N, |v i| ^ p) ^ (1 / p)
      ≤ ((N : ℝ) * M ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow ?_ hsum (by positivity)
        exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    _ = (N : ℝ) ^ (1 / p) * (M ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (Nat.cast_nonneg N) (Real.rpow_nonneg hM p)]
    _ = (N : ℝ) ^ (1 / p) * M := by
        rw [← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Entry $(r, j)$ of the Jacobian matrix $D_F(\theta) \in \mathbb{R}^{N \times d}$ of
$\theta \mapsto F(\theta; x)$ at $\theta$. -/
noncomputable def jacobianEntry {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin d))
    (r : Fin N) (j : Fin d) : ℝ :=
  (fderiv ℝ (fun θ' ↦ F θ' x) θ (EuclideanSpace.single j 1)) r

theorem jacobianEntry_def {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin d))
    (r : Fin N) (j : Fin d) :
    jacobianEntry F x θ r j =
      (fderiv ℝ (fun θ' ↦ F θ' x) θ (EuclideanSpace.single j 1)) r := by
  rfl

/-- The Jacobian matrix $D_F(\theta) \in \mathbb{R}^{N \times d}$ of $\theta \mapsto F(\theta; x)$
at $\theta$. -/
noncomputable def jacobianMatrix {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of (jacobianEntry F x θ)

theorem jacobianMatrix_def {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin d)) :
    jacobianMatrix F x θ = Matrix.of (jacobianEntry F x θ) := by
  rfl

@[simp]
theorem jacobianMatrix_apply {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin d))
    (r : Fin N) (j : Fin d) :
    jacobianMatrix F x θ r j = jacobianEntry F x θ r j := by
  rfl

/-- Coordinate expansion $(D_F(\theta) v)_r = \sum_{j=1}^d (D_F(\theta))_{r,j} v_j$. -/
theorem fderiv_apply_eq_sum_jacobianEntry {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin m)) (θ v : EuclideanSpace ℝ (Fin d)) (r : Fin N) :
    (fderiv ℝ (fun θ' ↦ F θ' x) θ v) r =
      ∑ j : Fin d, jacobianEntry F x θ r j * v j := by
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp [jacobianEntry_def, mul_comm]

/-! ### Section 3: Constrained $\ell_p$ Robust Regression and Concrete Applications -/

/-- The finite-valued part $\frac{1}{n} \sum_{i=1}^n \|F(\theta; x_i)\|_p + g(\theta)$ of the
robust regression objective on $\mathbb{R}^d$. -/
noncomputable def robustRegFiniteObj (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * (∑ i : Fin n, lpNorm p (F θ (x i))) + g θ

theorem robustRegFiniteObj_def (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    robustRegFiniteObj p F x g =
      fun θ ↦ (1 / (n : ℝ)) * (∑ i : Fin n, lpNorm p (F θ (x i))) + g θ := by
  rfl

@[simp]
theorem robustRegFiniteObj_apply (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    robustRegFiniteObj p F x g θ =
      (1 / (n : ℝ)) * (∑ i : Fin n, lpNorm p (F θ (x i))) + g θ := by
  rfl

/-- The full extended-real objective
$\frac{1}{n} \sum_{i=1}^n \|F(\theta; x_i)\|_p + g(\theta) + \chi_{\mathcal{C}}(\theta)$
of Problem ``. -/
noncomputable def robustRegObj (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d)) : EReal :=
  (robustRegFiniteObj p F x g θ : EReal) + VariationalAnalysis.charIndicator C θ

theorem robustRegObj_def (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    robustRegObj p F x g C =
      fun θ ↦ (robustRegFiniteObj p F x g θ : EReal) + VariationalAnalysis.charIndicator C θ := by
  rfl

@[simp]
theorem robustRegObj_apply (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d)) :
    robustRegObj p F x g C θ =
      (robustRegFiniteObj p F x g θ : EReal) + VariationalAnalysis.charIndicator C θ := by
  rfl

theorem robustRegObj_of_mem (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {C : Set (EuclideanSpace ℝ (Fin d))} {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ C) :
    robustRegObj p F x g C θ = (robustRegFiniteObj p F x g θ : EReal) := by
  simp [hθ]

theorem robustRegObj_of_notMem (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {C : Set (EuclideanSpace ℝ (Fin d))} {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∉ C) :
    robustRegObj p F x g C θ = ⊤ := by
  rw [robustRegObj_apply, VariationalAnalysis.charIndicator_of_notMem hθ, EReal.coe_add_top]

/-- The lasso regularizer $g(\theta) = \|\theta\|_1$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def lassoReg {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lpNorm 1 θ

theorem lassoReg_def {d : ℕ} :
    (lassoReg : EuclideanSpace ℝ (Fin d) → ℝ) = lpNorm 1 := by
  rfl

@[simp]
theorem lassoReg_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    lassoReg θ = lpNorm 1 θ := by
  rfl

theorem lassoReg_zero {d : ℕ} :
    lassoReg (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [zero_lt_one]
theorem lassoReg_nonneg {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ lassoReg θ :=
  lpNorm_nonneg zero_lt_one θ
theorem convexOn_lassoReg {d : ℕ} :
    ConvexOn ℝ Set.univ (lassoReg : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [lassoReg_def]; exact convexOn_lpNorm le_rfl d
theorem abs_lassoReg_sub_le {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |lassoReg θ₁ - lassoReg θ₂| ≤ Real.sqrt d * ‖θ₁ - θ₂‖ := by
  rw [lassoReg_apply, lassoReg_apply]; refine (abs_lpNorm_sub_lpNorm_le le_rfl θ₁ θ₂).trans ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun _ : Fin d ↦ (1 : ℝ)) (fun j : Fin d ↦ |(θ₁ - θ₂) j|)
  have hnorm : Real.sqrt (∑ j : Fin d, |(θ₁ - θ₂) j| ^ 2) = ‖θ₁ - θ₂‖ := by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs]
  rw [lpNorm_one_eq_sum]; simpa only [one_mul, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hnorm] using hcs
theorem continuous_lassoReg {d : ℕ} : Continuous (lassoReg : EuclideanSpace ℝ (Fin d) → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨Real.sqrt d, Real.sqrt_nonneg d⟩) fun θ₁ θ₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact abs_lassoReg_sub_le θ₁ θ₂).continuous

/-- The weighted ridge regularizer $g(\theta) = \frac{\beta}{2} \|\theta\|_2^2$ on
`EuclideanSpace ℝ (Fin d)` (reducing to $\|\theta\|_2^2$ at $\beta = 2$). -/
noncomputable def ridgeReg (β : ℝ) {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (β / 2) * ‖θ‖ ^ 2

theorem ridgeReg_def (β : ℝ) {d : ℕ} :
    (ridgeReg β : EuclideanSpace ℝ (Fin d) → ℝ) = fun θ ↦ (β / 2) * ‖θ‖ ^ 2 := by
  rfl

@[simp]
theorem ridgeReg_apply (β : ℝ) {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    ridgeReg β θ = (β / 2) * ‖θ‖ ^ 2 := by
  rfl

theorem ridgeReg_two_eq {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) : ridgeReg 2 θ = ‖θ‖ ^ 2 := by
  rw [ridgeReg_apply]; ring
theorem ridgeReg_zero (β : ℝ) {d : ℕ} :
    ridgeReg β (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [ridgeReg_apply]
theorem ridgeReg_nonneg {β : ℝ} (hβ : 0 ≤ β) {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ridgeReg β θ := by rw [ridgeReg_apply]; positivity
theorem continuous_ridgeReg (β : ℝ) {d : ℕ} :
    Continuous (ridgeReg β : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [ridgeReg_def]; exact continuous_const.mul (continuous_norm.pow 2)
theorem strongConvexOn_ridgeReg (β : ℝ) {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C) : StrongConvexOn C β (ridgeReg β) := by
  rw [strongConvexOn_iff_convex, ridgeReg_def, show (fun θ : EuclideanSpace ℝ (Fin d) ↦
    (β / 2) * ‖θ‖ ^ 2 - β / 2 * ‖θ‖ ^ 2) = fun _ ↦ 0 by ext; ring]; exact convexOn_const 0 hC
theorem convexOn_ridgeReg {β : ℝ} (hβ : 0 ≤ β) {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C) : ConvexOn ℝ C (ridgeReg β) :=
  strongConvexOn_zero.mp ((strongConvexOn_ridgeReg β hC).mono hβ)
theorem abs_ridgeReg_sub_le {β B : ℝ} (hβ : 0 ≤ β) {d : ℕ}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin d)} (h₁ : ‖θ₁‖ ≤ B) (h₂ : ‖θ₂‖ ≤ B) :
    |ridgeReg β θ₁ - ridgeReg β θ₂| ≤ β * B * ‖θ₁ - θ₂‖ := by
  have hB : 0 ≤ B := (norm_nonneg θ₁).trans h₁
  rw [ridgeReg_apply, ridgeReg_apply, show (β / 2) * ‖θ₁‖ ^ 2 - (β / 2) * ‖θ₂‖ ^ 2 =
    (β / 2) * (‖θ₁‖ + ‖θ₂‖) * (‖θ₁‖ - ‖θ₂‖) by ring, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by nlinarith) (abs_norm_sub_norm_le θ₁ θ₂) (abs_nonneg _) (by positivity)

/-- Auto-encoder reconstruction residual
$F([\theta_{\mathrm{dec}}; \theta_{\mathrm{enc}}]; x) = x - F_{\mathrm{dec}}(\theta_{\mathrm{dec}};
F_{\mathrm{enc}}(\theta_{\mathrm{enc}}; x))$ from Section ``. -/
noncomputable def autoencoderResidual {dDec dEnc m m' : ℕ}
    (FDec : EuclideanSpace ℝ (Fin dDec) → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (FEnc : EuclideanSpace ℝ (Fin dEnc) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (θ : EuclideanSpace ℝ (Fin (dDec + dEnc)))
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  let p := EuclideanSpace.finAddEquivProd θ
  x - FDec p.1 (FEnc p.2 x)

theorem autoencoderResidual_def {dDec dEnc m m' : ℕ}
    (FDec : EuclideanSpace ℝ (Fin dDec) → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (FEnc : EuclideanSpace ℝ (Fin dEnc) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) :
    autoencoderResidual FDec FEnc = fun θ x ↦
      x - FDec (EuclideanSpace.finAddEquivProd θ).1
        (FEnc (EuclideanSpace.finAddEquivProd θ).2 x) := by
  rfl

@[simp]
theorem autoencoderResidual_apply {dDec dEnc m m' : ℕ}
    (FDec : EuclideanSpace ℝ (Fin dDec) → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (FEnc : EuclideanSpace ℝ (Fin dEnc) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (θ : EuclideanSpace ℝ (Fin (dDec + dEnc))) (x : EuclideanSpace ℝ (Fin m)) :
    autoencoderResidual FDec FEnc θ x =
      x - FDec (EuclideanSpace.finAddEquivProd θ).1
        (FEnc (EuclideanSpace.finAddEquivProd θ).2 x) := by
  rfl

/-- Smoothness of the auto-encoder residual in $\theta$ when the encoder and decoder are $C^1$. -/
theorem contDiff_autoencoderResidual {dDec dEnc m m' : ℕ}
    {FDec : EuclideanSpace ℝ (Fin dDec) → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m)}
    {FEnc : EuclideanSpace ℝ (Fin dEnc) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')}
    (hDec : ContDiff ℝ 1 (Function.uncurry FDec))
    (x : EuclideanSpace ℝ (Fin m))
    (hEnc : ContDiff ℝ 1 (fun θEnc ↦ FEnc θEnc x)) :
    ContDiff ℝ 1 (fun θ ↦ autoencoderResidual FDec FEnc θ x) := by
  have hp : ContDiff ℝ 1
      (EuclideanSpace.finAddEquivProd :
        EuclideanSpace ℝ (Fin (dDec + dEnc)) →
          EuclideanSpace ℝ (Fin dDec) × EuclideanSpace ℝ (Fin dEnc)) :=
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := dDec) (m := dEnc)).toContinuousLinearMap.contDiff
  have h1 : ContDiff ℝ 1 (fun θ ↦ (EuclideanSpace.finAddEquivProd θ).1) :=
    contDiff_fst.comp hp
  have h2 : ContDiff ℝ 1 (fun θ ↦ FEnc (EuclideanSpace.finAddEquivProd θ).2 x) :=
    hEnc.comp (contDiff_snd.comp hp)
  exact ContDiff.sub contDiff_const (hDec.comp (h1.prodMk h2))

/-- Multi-target regression residual $F(\theta; (x, y)) = y - f(\theta; x)$ from Section
`` on stacked sample pair $(x, y) \in \mathbb{R}^{m + m'}$. -/
noncomputable def multiTargetResidual {d m m' : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (θ : EuclideanSpace ℝ (Fin d))
    (xy : EuclideanSpace ℝ (Fin (m + m'))) : EuclideanSpace ℝ (Fin m') :=
  let p := EuclideanSpace.finAddEquivProd xy
  p.2 - f θ p.1

theorem multiTargetResidual_def {d m m' : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) :
    multiTargetResidual f = fun θ xy ↦
      (EuclideanSpace.finAddEquivProd xy).2 - f θ (EuclideanSpace.finAddEquivProd xy).1 := by
  rfl

@[simp]
theorem multiTargetResidual_apply {d m m' : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (θ : EuclideanSpace ℝ (Fin d)) (xy : EuclideanSpace ℝ (Fin (m + m'))) :
    multiTargetResidual f θ xy =
      (EuclideanSpace.finAddEquivProd xy).2 - f θ (EuclideanSpace.finAddEquivProd xy).1 := by
  rfl

/-- Smoothness of the multi-target regression residual in $\theta$ when the predictor $f$ is
$C^1$. -/
theorem contDiff_multiTargetResidual {d m m' : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')}
    (xy : EuclideanSpace ℝ (Fin (m + m')))
    (hf : ContDiff ℝ 1 (fun θ ↦ f θ (EuclideanSpace.finAddEquivProd xy).1)) :
    ContDiff ℝ 1 (fun θ ↦ multiTargetResidual f θ xy) :=
  ContDiff.sub contDiff_const hf

/-- Matrix factorization row residual $x_i - G h_i$ for factor matrices
$G \in \mathbb{R}^{m \times m'}$ and $H \in \mathbb{R}^{n \times m'}$ from Section
``. -/
noncomputable def matrixFactorizationResidual {n m m' : ℕ}
    (G : Matrix (Fin m) (Fin m') ℝ) (H : Matrix (Fin n) (Fin m') ℝ)
    (i : Fin n) (xi : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun r : Fin m ↦ xi r - G.mulVec (H i) r)

theorem matrixFactorizationResidual_def {n m m' : ℕ}
    (G : Matrix (Fin m) (Fin m') ℝ) (H : Matrix (Fin n) (Fin m') ℝ)
    (i : Fin n) (xi : EuclideanSpace ℝ (Fin m)) :
    matrixFactorizationResidual G H i xi =
      WithLp.toLp 2 (fun r : Fin m ↦ xi r - G.mulVec (H i) r) := by
  rfl

@[simp]
theorem matrixFactorizationResidual_apply {n m m' : ℕ}
    (G : Matrix (Fin m) (Fin m') ℝ) (H : Matrix (Fin n) (Fin m') ℝ)
    (i : Fin n) (xi : EuclideanSpace ℝ (Fin m)) (r : Fin m) :
    matrixFactorizationResidual G H i xi r = xi r - G.mulVec (H i) r := by
  rfl

/-- Packed matrix factorization residual $x_i - G (H^\top w)$ on $\theta = (G, H)$ and
$(x_i, w) \in \mathbb{R}^{m + n}$ from Section ``. -/
noncomputable def matrixFactorizationPackedResidual {n m m' : ℕ}
    (θ : EuclideanSpace ℝ (Fin (m * m' + n * m')))
    (xe : EuclideanSpace ℝ (Fin (m + n))) : EuclideanSpace ℝ (Fin m) :=
  let gh := EuclideanSpace.finAddEquivProd θ; let xw := EuclideanSpace.finAddEquivProd xe
  WithLp.toLp 2 fun r : Fin m ↦ xw.1 r - ∑ i : Fin n, ∑ k : Fin m',
    gh.1 (finProdFinEquiv (r, k)) * gh.2 (finProdFinEquiv (i, k)) * xw.2 i
theorem matrixFactorizationPackedResidual_def {n m m' : ℕ} :
    (matrixFactorizationPackedResidual (n := n) (m := m) (m' := m')) = fun θ xe ↦
      WithLp.toLp 2 fun r : Fin m ↦ (EuclideanSpace.finAddEquivProd xe).1 r -
        ∑ i : Fin n, ∑ k : Fin m', (EuclideanSpace.finAddEquivProd θ).1 (finProdFinEquiv (r, k)) *
          (EuclideanSpace.finAddEquivProd θ).2 (finProdFinEquiv (i, k)) *
          (EuclideanSpace.finAddEquivProd xe).2 i := by rfl
@[simp] theorem matrixFactorizationPackedResidual_apply {n m m' : ℕ}
    (θ : EuclideanSpace ℝ (Fin (m * m' + n * m')))
    (xe : EuclideanSpace ℝ (Fin (m + n))) (r : Fin m) :
    matrixFactorizationPackedResidual θ xe r = (EuclideanSpace.finAddEquivProd xe).1 r -
      ∑ i : Fin n, ∑ k : Fin m', (EuclideanSpace.finAddEquivProd θ).1 (finProdFinEquiv (r, k)) *
        (EuclideanSpace.finAddEquivProd θ).2 (finProdFinEquiv (i, k)) *
        (EuclideanSpace.finAddEquivProd xe).2 i := by rfl
theorem matrixFactorizationPackedResidual_eq_matrixFactorizationResidual {n m m' : ℕ}
    (G : Matrix (Fin m) (Fin m') ℝ) (H : Matrix (Fin n) (Fin m') ℝ) (i : Fin n)
    (xi : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin (m * m' + n * m')))
    (hG : ∀ r k, (EuclideanSpace.finAddEquivProd θ).1 (finProdFinEquiv (r, k)) = G r k)
    (hH : ∀ j k, (EuclideanSpace.finAddEquivProd θ).2 (finProdFinEquiv (j, k)) = H j k) :
    matrixFactorizationPackedResidual θ
        (EuclideanSpace.finAddEquivProd.symm (xi, EuclideanSpace.single i 1)) =
      matrixFactorizationResidual G H i xi := by
  ext r; rw [matrixFactorizationPackedResidual_apply, matrixFactorizationResidual_apply,
    EuclideanSpace.finAddEquivProd.apply_symm_apply]
  simp_rw [hG, hH]; simp [Matrix.mulVec, dotProduct]
theorem contDiff_matrixFactorizationPackedResidual {n m m' : ℕ}
    (xe : EuclideanSpace ℝ (Fin (m + n))) :
    ContDiff ℝ 1 (fun θ : EuclideanSpace ℝ (Fin (m * m' + n * m')) ↦
      matrixFactorizationPackedResidual θ xe) := by
  rw [matrixFactorizationPackedResidual_def]
  have hp := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m * m')
    (m := n * m')).toContinuousLinearMap.contDiff (n := 1)
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr fun r ↦
    contDiff_const.sub (ContDiff.sum fun i _ ↦ ContDiff.sum fun k _ ↦
      (((EuclideanSpace.proj _).contDiff.comp (contDiff_fst.comp hp)).mul
        ((EuclideanSpace.proj _).contDiff.comp (contDiff_snd.comp hp))).mul contDiff_const))

/-- Continuity of the $\ell_p$ norm on `EuclideanSpace ℝ (Fin N)` for $p \ge 1$. -/
theorem continuous_lpNorm_of_one_le {p : ℝ} (hp : 1 ≤ p) (N : ℕ) :
    Continuous (lpNorm p : EuclideanSpace ℝ (Fin N) → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨(N : ℝ) ^ (1 / p), by positivity⟩) fun u v ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_lpNorm_sub_lpNorm_le hp u v).trans
      (lpNorm_le_rpow_card_mul (zero_lt_one.trans_le hp) (norm_nonneg _) fun i ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i)).continuous

/-- Coordinate bound $|v_i| \le \|v\|_p$ for $p > 0$. -/
theorem abs_apply_le_lpNorm {p : ℝ} (hp : 0 < p) {N : ℕ}
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) : |v i| ≤ lpNorm p v := by
  rw [lpNorm_eq_sum hp]
  conv_lhs => rw [← Real.rpow_one |v i|, ← mul_one_div_cancel hp.ne', Real.rpow_mul (abs_nonneg _)]
  exact Real.rpow_le_rpow (by positivity) (Finset.single_le_sum (f := fun j ↦ |v j| ^ p)
    (fun j _ ↦ by positivity) (Finset.mem_univ i)) (by positivity)

/-- The $\ell_p$-norm ball $\{\theta \in \mathbb{R}^d \mid \|\theta\|_p \le r\}$
(``). -/
def lpBall (p r : ℝ) (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {θ | lpNorm p θ ≤ r}
theorem lpBall_def (p r : ℝ) (d : ℕ) : lpBall p r d = {θ | lpNorm p θ ≤ r} := by rfl
@[simp] theorem mem_lpBall_iff (p r : ℝ) {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ lpBall p r d ↔ lpNorm p θ ≤ r := by rfl
theorem zero_mem_lpBall {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ lpBall p r d := by simp [lpNorm_zero hp, hr]
theorem convex_lpBall {p : ℝ} (hp : 1 ≤ p) (r : ℝ) (d : ℕ) : Convex ℝ (lpBall p r d) := by
  simpa [lpBall_def] using (convexOn_lpNorm hp d).convex_le r
theorem isClosed_lpBall {p : ℝ} (hp : 1 ≤ p) (r : ℝ) (d : ℕ) : IsClosed (lpBall p r d) :=
  isClosed_le (continuous_lpNorm_of_one_le hp d) continuous_const
theorem isBounded_lpBall {p : ℝ} (hp : 1 ≤ p) (r : ℝ) (d : ℕ) :
    Bornology.IsBounded (lpBall p r d) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt d * r, fun θ hθ ↦ ?_⟩
  have hp0 := zero_lt_one.trans_le hp
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq ((lpNorm_nonneg hp0 θ).trans hθ),
    ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt <| (Finset.sum_le_sum (g := fun _ : Fin d ↦ r ^ 2) fun i _ ↦ by
    have hi := (abs_apply_le_lpNorm hp0 θ i).trans hθ
    rw [Real.norm_eq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (θ i)]) hi).trans_eq (by simp)

/-- Nonnegative $\ell_p$ ball
$\{\theta \in \mathbb{R}^d \mid (\forall j,\, 0 \le \theta_j) \land \|\theta\|_p \le r\}$. -/
def nonnegLpBall (p r : ℝ) (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | (∀ j : Fin d, 0 ≤ θ j) ∧ lpNorm p θ ≤ r}
theorem nonnegLpBall_def (p r : ℝ) (d : ℕ) :
    nonnegLpBall p r d = {θ | (∀ j : Fin d, 0 ≤ θ j) ∧ lpNorm p θ ≤ r} := by rfl
@[simp] theorem mem_nonnegLpBall_iff (p r : ℝ) {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ nonnegLpBall p r d ↔ (∀ j : Fin d, 0 ≤ θ j) ∧ lpNorm p θ ≤ r := by rfl
theorem zero_mem_nonnegLpBall {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegLpBall p r d := by simp [lpNorm_zero hp, hr]
theorem convex_nonnegLpBall {p : ℝ} (hp : 1 ≤ p) (r : ℝ) (d : ℕ) :
    Convex ℝ (nonnegLpBall p r d) :=
  have hnn : Convex ℝ {θ : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, 0 ≤ θ j} :=
    fun _ hu _ hv _ _ ha hb _ j ↦ add_nonneg (mul_nonneg ha (hu j)) (mul_nonneg hb (hv j))
  hnn.inter (convex_lpBall hp r d)
theorem isClosed_nonnegLpBall {p : ℝ} (hp : 1 ≤ p) (r : ℝ) (d : ℕ) :
    IsClosed (nonnegLpBall p r d) :=
  have hnn : IsClosed {θ : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, 0 ≤ θ j} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun j : Fin d ↦
      isClosed_le continuous_const (EuclideanSpace.proj j).continuous
  hnn.inter (isClosed_lpBall hp r d)
theorem isBounded_nonnegLpBall {p : ℝ} (hp : 1 ≤ p) (r : ℝ) (d : ℕ) :
    Bornology.IsBounded (nonnegLpBall p r d) := (isBounded_lpBall hp r d).subset fun _ h ↦ h.2

/-- Stacked auto-encoder weight-tying set
$\{\theta = [\theta_{\mathrm{dec}}; \theta_{\mathrm{enc}}] \in \mathbb{R}^{d+d} \mid
\theta_{\mathrm{dec}} = \theta_{\mathrm{enc}}\}$ (``). -/
def stackedAutoencoderSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + d))) :=
  {θ | (EuclideanSpace.finAddEquivProd θ).1 = (EuclideanSpace.finAddEquivProd θ).2}
theorem stackedAutoencoderSet_def (d : ℕ) : stackedAutoencoderSet d =
    {θ | (EuclideanSpace.finAddEquivProd θ).1 = (EuclideanSpace.finAddEquivProd θ).2} := by rfl
@[simp] theorem mem_stackedAutoencoderSet_iff {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + d))) :
    θ ∈ stackedAutoencoderSet d ↔
      (EuclideanSpace.finAddEquivProd θ).1 = (EuclideanSpace.finAddEquivProd θ).2 := by rfl
theorem zero_mem_stackedAutoencoderSet (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (d + d))) ∈ stackedAutoencoderSet d := by simp
theorem convex_stackedAutoencoderSet (d : ℕ) : Convex ℝ (stackedAutoencoderSet d) := by
  intro _ hu _ hv a b _ _ _; simp only [mem_stackedAutoencoderSet_iff, map_add, map_smul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hu hv ⊢; rw [hu, hv]
theorem isClosed_stackedAutoencoderSet (d : ℕ) : IsClosed (stackedAutoencoderSet d) :=
  isClosed_eq
    (continuous_fst.comp (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d) (m := d)).continuous)
    (continuous_snd.comp (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d) (m := d)).continuous)

/-! ### Section 4 & Appendix A: Model-Based Optimization (MBO) and Armijo Line Search -/

/-- The per-sample first-order linearized $\ell_p$ loss
$F_{\bar{\theta}}(\theta; x) = \|F(\bar{\theta}; x) + D_F(\bar{\theta})(\theta - \bar{\theta})\|_p$
around $\bar{\theta}$. -/
noncomputable def linearizedSampleLoss (p : ℝ) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θBar : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lpNorm p (F θBar x + fderiv ℝ (fun θ' ↦ F θ' x) θBar (θ - θBar))

theorem linearizedSampleLoss_def (p : ℝ) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θBar : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin m)) :
    linearizedSampleLoss p F θBar x =
      fun θ ↦ lpNorm p (F θBar x + fderiv ℝ (fun θ' ↦ F θ' x) θBar (θ - θBar)) := by
  rfl

@[simp]
theorem linearizedSampleLoss_apply (p : ℝ) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θBar : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin d)) :
    linearizedSampleLoss p F θBar x θ =
      lpNorm p (F θBar x + fderiv ℝ (fun θ' ↦ F θ' x) θBar (θ - θBar)) := by
  rfl

theorem linearizedSampleLoss_self (p : ℝ) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θBar : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin m)) :
    linearizedSampleLoss p F θBar x θBar = lpNorm p (F θBar x) := by
  simp

/-- Finite-valued part of the MBO model function
$\frac{1}{n} \sum_{i=1}^n \|F(\theta^k; x_i) + D_{F_i}(\theta^k)(\theta - \theta^k)\|_p + g(\theta)$
from Equation ``. -/
noncomputable def modelFiniteObj (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θBar θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * (∑ i : Fin n, linearizedSampleLoss p F θBar (x i) θ) + g θ

theorem modelFiniteObj_def (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θBar : EuclideanSpace ℝ (Fin d)) :
    modelFiniteObj p F x g θBar =
      fun θ ↦ (1 / (n : ℝ)) * (∑ i : Fin n, linearizedSampleLoss p F θBar (x i) θ) + g θ := by
  rfl

@[simp]
theorem modelFiniteObj_apply (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θBar θ : EuclideanSpace ℝ (Fin d)) :
    modelFiniteObj p F x g θBar θ =
      (1 / (n : ℝ)) * (∑ i : Fin n, linearizedSampleLoss p F θBar (x i) θ) + g θ := by
  rfl

theorem modelFiniteObj_self (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θBar : EuclideanSpace ℝ (Fin d)) :
    modelFiniteObj p F x g θBar θBar = robustRegFiniteObj p F x g θBar := by
  simp

/-- Full extended-real MBO model function $F_{\bar{\theta}}(\theta)$ including the indicator
$\chi_{\mathcal{C}}(\theta)$ from Equation ``. -/
noncomputable def modelObj (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θBar θ : EuclideanSpace ℝ (Fin d)) : EReal :=
  (modelFiniteObj p F x g θBar θ : EReal) + VariationalAnalysis.charIndicator C θ

theorem modelObj_def (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θBar : EuclideanSpace ℝ (Fin d)) :
    modelObj p F x g C θBar =
      fun θ ↦ (modelFiniteObj p F x g θBar θ : EReal) + VariationalAnalysis.charIndicator C θ := by
  rfl

@[simp]
theorem modelObj_apply (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θBar θ : EuclideanSpace ℝ (Fin d)) :
    modelObj p F x g C θBar θ =
      (modelFiniteObj p F x g θBar θ : EReal) + VariationalAnalysis.charIndicator C θ := by
  rfl

theorem modelObj_self (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θBar : EuclideanSpace ℝ (Fin d)) :
    modelObj p F x g C θBar θBar = robustRegObj p F x g C θBar := by
  simp

/-- Finite-valued proximal model objective
$F_{\bar{\theta}}(\theta) + \frac{h}{2} \|\theta - \bar{\theta}\|_2^2$ on $\mathcal{C}$ from
Equation ``. -/
noncomputable def proxModelFiniteObj (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θBar θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  modelFiniteObj p F x g θBar θ + (h / 2) * ‖θ - θBar‖ ^ 2

theorem proxModelFiniteObj_def (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θBar : EuclideanSpace ℝ (Fin d)) :
    proxModelFiniteObj p h F x g θBar =
      fun θ ↦ modelFiniteObj p F x g θBar θ + (h / 2) * ‖θ - θBar‖ ^ 2 := by
  rfl

@[simp]
theorem proxModelFiniteObj_apply (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θBar θ : EuclideanSpace ℝ (Fin d)) :
    proxModelFiniteObj p h F x g θBar θ =
      modelFiniteObj p F x g θBar θ + (h / 2) * ‖θ - θBar‖ ^ 2 := by
  rfl

theorem proxModelFiniteObj_self (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θBar : EuclideanSpace ℝ (Fin d)) :
    proxModelFiniteObj p h F x g θBar θBar = robustRegFiniteObj p F x g θBar := by
  simp

/-- Full extended-real proximal model objective
$F_{\bar{\theta}}(\theta) + \frac{h}{2} \|\theta - \bar{\theta}\|_2^2$ from Equation
``. -/
noncomputable def proxModelObj (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θBar θ : EuclideanSpace ℝ (Fin d)) : EReal :=
  (proxModelFiniteObj p h F x g θBar θ : EReal) + VariationalAnalysis.charIndicator C θ

theorem proxModelObj_def (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θBar : EuclideanSpace ℝ (Fin d)) :
    proxModelObj p h F x g C θBar = fun θ ↦
      (proxModelFiniteObj p h F x g θBar θ : EReal) + VariationalAnalysis.charIndicator C θ := by
  rfl

@[simp]
theorem proxModelObj_apply (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θBar θ : EuclideanSpace ℝ (Fin d)) :
    proxModelObj p h F x g C θBar θ =
      (proxModelFiniteObj p h F x g θBar θ : EReal) + VariationalAnalysis.charIndicator C θ := by
  rfl

/-- Model improvement $\Delta_k = F_{\theta^k}(\tilde{\theta}^k) + \frac{h}{2}\|\tilde{\theta}^k -
\theta^k\|_2^2 - F_{\theta^k}(\theta^k)$ on feasible iterates $\theta^k, \tilde{\theta}^k \in
\mathcal{C}$ from Equation ``. -/
noncomputable def modelImprove (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θk θTilde : EuclideanSpace ℝ (Fin d)) : ℝ :=
  proxModelFiniteObj p h F x g θk θTilde - modelFiniteObj p F x g θk θk

theorem modelImprove_def (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θk θTilde : EuclideanSpace ℝ (Fin d)) :
    modelImprove p h F x g θk θTilde =
      proxModelFiniteObj p h F x g θk θTilde - modelFiniteObj p F x g θk θk := by
  rfl

/-- Convex interpolation update $\theta^{k+1} = (1 - \eta^k)\theta^k + \eta^k \tilde{\theta}^k$
from Equation ``. -/
def mboStep {d : ℕ} (η : ℝ) (θk θTilde : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 - η) • θk + η • θTilde

theorem mboStep_def {d : ℕ} (η : ℝ) (θk θTilde : EuclideanSpace ℝ (Fin d)) :
    mboStep η θk θTilde = (1 - η) • θk + η • θTilde := by
  rfl

@[simp]
theorem mboStep_zero {d : ℕ} (θk θTilde : EuclideanSpace ℝ (Fin d)) :
    mboStep 0 θk θTilde = θk := by
  simp [mboStep_def]

@[simp]
theorem mboStep_one {d : ℕ} (θk θTilde : EuclideanSpace ℝ (Fin d)) :
    mboStep 1 θk θTilde = θTilde := by
  simp [mboStep_def]

theorem mboStep_eq_add_smul_sub {d : ℕ} (η : ℝ) (θk θTilde : EuclideanSpace ℝ (Fin d)) :
    mboStep η θk θTilde = θk + η • (θTilde - θk) := by
  rw [mboStep_def, sub_smul, one_smul, smul_sub]
  abel

/-- The Armijo decrease condition
$\Phi(\theta^{k+1}) - \Phi(\theta^k) \le \gamma \eta \Delta_k$ with feasibility
$\theta^{k+1} \in \mathcal{C}$ from Algorithm ``. -/
def SatisfiesArmijo (p h γ : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θk θTilde : EuclideanSpace ℝ (Fin d)) (η : ℝ) : Prop :=
  mboStep η θk θTilde ∈ C ∧
    robustRegFiniteObj p F x g (mboStep η θk θTilde) - robustRegFiniteObj p F x g θk ≤
      γ * η * modelImprove p h F x g θk θTilde

theorem satisfiesArmijo_def (p h γ : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θk θTilde : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    SatisfiesArmijo p h γ F x g C θk θTilde η ↔
      mboStep η θk θTilde ∈ C ∧
        robustRegFiniteObj p F x g (mboStep η θk θTilde) - robustRegFiniteObj p F x g θk ≤
          γ * η * modelImprove p h F x g θk θTilde := by
  rfl

/-- Limiting (Mordukhovich) stationarity $0 \in \partial f(\theta^*)$ of a point $\theta^*$ for the
constrained robust regression Problem `` (matching Definition 2.4 of Ochs et al.,
2019). -/
def IsStationaryPoint (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∈
    VariationalAnalysis.limitingSubdiff (robustRegObj p F x g C) θStar

theorem isStationaryPoint_def (p : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θStar : EuclideanSpace ℝ (Fin d)) :
    IsStationaryPoint p F x g C θStar ↔
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (robustRegObj p F x g C) θStar := by
  rfl

/-! ### Section 5.1 & Appendix E: SADM Objective Splitting Functions -/

/-- Per-sample inner objective
$F^{(k)}(\theta; x) = \|F(\theta^k; x) + D_F(\theta^k)(\theta - \theta^k)\|_p +
\frac{h}{2}\|\theta - \theta^k\|_2^2$ from Equation ``. -/
noncomputable def sadmSampleObj (p h : ℝ) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  linearizedSampleLoss p F θk x θ + (h / 2) * ‖θ - θk‖ ^ 2

theorem sadmSampleObj_def (p h : ℝ) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin m)) :
    sadmSampleObj p h F θk x =
      fun θ ↦ linearizedSampleLoss p F θk x θ + (h / 2) * ‖θ - θk‖ ^ 2 := by
  rfl

@[simp]
theorem sadmSampleObj_apply (p h : ℝ) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin d)) :
    sadmSampleObj p h F θk x θ =
      linearizedSampleLoss p F θk x θ + (h / 2) * ‖θ - θk‖ ^ 2 := by
  rfl

/-- Empirical average inner objective
$F^{(k)}(\theta) = \frac{1}{n}\sum_{i=1}^n F^{(k)}(\theta; x_i)$ from Equation ``. -/
noncomputable def sadmAvgObj (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (θk θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, sadmSampleObj p h F θk (x i) θ

theorem sadmAvgObj_def (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (θk : EuclideanSpace ℝ (Fin d)) :
    sadmAvgObj p h F x θk =
      fun θ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, sadmSampleObj p h F θk (x i) θ := by
  rfl

@[simp]
theorem sadmAvgObj_apply (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (θk θ : EuclideanSpace ℝ (Fin d)) :
    sadmAvgObj p h F x θk θ =
      (1 / (n : ℝ)) * ∑ i : Fin n, sadmSampleObj p h F θk (x i) θ := by
  rfl

/-- Regularizer-plus-indicator splitting term $G(\theta) = g(\theta) + \chi_{\mathcal{C}}(\theta)$
from Equation ``. -/
noncomputable def sadmRegObj {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d)) : EReal :=
  (g θ : EReal) + VariationalAnalysis.charIndicator C θ

theorem sadmRegObj_def {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    sadmRegObj g C = fun θ ↦ (g θ : EReal) + VariationalAnalysis.charIndicator C θ := by
  rfl

@[simp]
theorem sadmRegObj_apply {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d)) :
    sadmRegObj g C θ = (g θ : EReal) + VariationalAnalysis.charIndicator C θ := by
  rfl

theorem sadmRegObj_of_mem {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {C : Set (EuclideanSpace ℝ (Fin d))} {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ C) :
    sadmRegObj g C θ = (g θ : EReal) := by
  simp [hθ]

/-- Equivalence of the consensus objective $F^{(k)}(\theta) + G(\theta)$ of Problem
`` with the MBO proximal subproblem objective ``
when $n \ge 1$. -/
theorem sadmAvgObj_add_sadmRegObj_eq_proxModelObj {p h : ℝ} {d m N n : ℕ} (hn : 0 < n)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (θk θ : EuclideanSpace ℝ (Fin d)) :
    (sadmAvgObj p h F x θk θ : EReal) + sadmRegObj g C θ = proxModelObj p h F x g C θk θ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfin : sadmAvgObj p h F x θk θ + g θ = proxModelFiniteObj p h F x g θk θ := by
    simp only [sadmAvgObj_apply, sadmSampleObj_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, proxModelFiniteObj_apply,
      modelFiniteObj_apply]
    field_simp [hn']
    ring
  rw [sadmRegObj_apply, proxModelObj_apply, ← add_assoc, ← EReal.coe_add, hfin]

/-- Mini-batch inner objective
$F^{(k)}(\theta; [x^j]_{j \in [J]}) = \frac{1}{J}\sum_{j=1}^J F_{\theta^k}(\theta; x^j) +
\frac{h}{2}\|\theta - \theta^k\|_2^2$ from Equation ``. -/
noncomputable def sadmBatchSampleObj (p h : ℝ) {d m N J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d))
    (xBatch : Fin J → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (J : ℝ)) * (∑ j : Fin J, linearizedSampleLoss p F θk (xBatch j) θ) +
    (h / 2) * ‖θ - θk‖ ^ 2

theorem sadmBatchSampleObj_def (p h : ℝ) {d m N J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d))
    (xBatch : Fin J → EuclideanSpace ℝ (Fin m)) :
    sadmBatchSampleObj p h F θk xBatch =
      fun θ ↦ (1 / (J : ℝ)) * (∑ j : Fin J, linearizedSampleLoss p F θk (xBatch j) θ) +
        (h / 2) * ‖θ - θk‖ ^ 2 := by
  rfl

@[simp]
theorem sadmBatchSampleObj_apply (p h : ℝ) {d m N J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d))
    (xBatch : Fin J → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin d)) :
    sadmBatchSampleObj p h F θk xBatch θ =
      (1 / (J : ℝ)) * (∑ j : Fin J, linearizedSampleLoss p F θk (xBatch j) θ) +
        (h / 2) * ‖θ - θk‖ ^ 2 := by
  rfl

theorem sadmBatchSampleObj_eq_avg_sadmSampleObj {p h : ℝ} {d m N J : ℕ} (hJ : 0 < J)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d))
    (xBatch : Fin J → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin d)) :
    sadmBatchSampleObj p h F θk xBatch θ =
      (1 / (J : ℝ)) * ∑ j : Fin J, sadmSampleObj p h F θk (xBatch j) θ := by
  have hJ' : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  simp only [sadmBatchSampleObj_apply, sadmSampleObj_apply, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hJ']

end Papers.arxiv_2106_10759
