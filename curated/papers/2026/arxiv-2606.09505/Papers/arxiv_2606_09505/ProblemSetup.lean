module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, "Guaranteed Fast Implementation of
   the Split Covariance Intersection Filter: Nested Newton Method Thanks to the Fourth-Order
   Convexity of w-Optimization", arXiv:2606.09505 (v1), https://arxiv.org/abs/2606.09505v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Order.Field

/-!
# Split Covariance Intersection Filter: $w$-Optimization Problem Setup

Formalization of the $w$-optimization problem setup for the Split Covariance Intersection Filter
(Split CIF), corresponding to Section 2 (`sec:woptprob`) of Hao Li, *"Guaranteed Fast Implementation
of the Split Covariance Intersection Filter: Nested Newton Method Thanks to the Fourth-Order
Convexity of $w$-Optimization"*, `arXiv:2606.09505v1`.

Given positive semidefinite real matrices $\mathbf{P}_{1d}, \mathbf{P}_{1i}, \mathbf{P}_{2d},
\mathbf{P}_{2i}$ and a scalar weight $w \in (0, 1)$, the Split CIF forms the primary and
secondary inflated covariance matrices
$$\mathbf{P}_1(w) = w^{-1} \mathbf{P}_{1d} + \mathbf{P}_{1i}, \qquad
  \mathbf{P}_2(w) = (1 - w)^{-1} \mathbf{P}_{2d} + \mathbf{P}_{2i},$$
their sum $\mathbf{P}_1(w) + \mathbf{P}_2(w)$, and the fused covariance matrix
$$\mathbf{P}(w) = \bigl(\mathbf{P}_1(w)^{-1} + \mathbf{P}_2(w)^{-1}\bigr)^{-1}.$$
When $\mathbf{P}_1(w)$ and $\mathbf{P}_2(w)$ are positive definite on $(0, 1)$, $\mathbf{P}(w)$ is
positive definite with $\det(\mathbf{P}(w)) > 0$, so minimizing $\det(\mathbf{P}(w))$ is
equivalent to minimizing $\ln \det(\mathbf{P}(w))$. The paper studies higher-order convexity of
the objective via nonnegativity of its $m$-th derivative, in particular second-order convexity
($m = 2$) and fourth-order convexity ($m = 4$).

## Main declarations

* Covariance matrix constructions: `splitCovPrimary`, `splitCovSecondary`, `splitCovSum`,
  `splitCovFused`, `splitCovDet`, `splitCovLogDet`, together with `_def` unfolding lemmas,
  `splitCovSum_eq_add`, and `splitCovLogDet_eq_log_det`.
* `SplitCovariance`: extensional bundle of four positive semidefinite covariance components
  `(P₁d, P₁i, P₂d, P₂i)` with projection abbreviations `.primary`, `.secondary`, `.sum`, `.fused`,
  `.det`, and `.logDet`.
* Symmetry, positive definiteness, and boundary limits: `isSymm_splitCovPrimary`,
  `isSymm_splitCovSecondary`, `isSymm_splitCovSum`, `isSymm_splitCovFused`,
  `posSemidef_splitCovPrimary`, `posSemidef_splitCovSecondary`, `posDef_splitCovSum`,
  `posDef_splitCovFused`, `det_splitCovFused_pos`, `posDef_splitCovPrimary_of_add`,
  `posDef_splitCovSecondary_of_add`, `posDef_splitCovPrimary_of_indep`,
  `posDef_splitCovSecondary_of_indep`, and boundary limit theorems as $w \to 0^+$ and $w \to 1^-$.
* Objective equivalence: `IsStrictMinOn`, `isMinOn_splitCovDet_iff_logDet`,
  `isStrictMinOn_splitCovDet_iff_logDet`, `isLocalMinOn_splitCovDet_iff_logDet`, and
  monotonicity / order equivalences between `splitCovDet` and `splitCovLogDet`.
* Higher-order convexity predicates: `IsOrderConvexOn`, `IsSecondOrderConvexOn`,
  `IsFourthOrderConvexOn`, `_def` lemmas, `isOrderConvexOn_two_eq`, `isOrderConvexOn_four_eq`, and
  `convexOn_of_isSecondOrderConvexOn`.

## Source correspondence

* `LI_Hao_EFISCIF.tex`:
  * `\label{eq:defineP}`: `splitCovPrimary`, `splitCovSecondary`, `splitCovSum`, `splitCovFused`,
    `splitCovDet`, `splitCovLogDet`, `SplitCovariance`, symmetry and positive-definiteness lemmas,
    and boundary limit theorems at $w = 0$ and $w = 1$.
  * `\label{eq:wopt_org}`, `\label{eq:wopt}`: `isMinOn_splitCovDet_iff_logDet`,
    `isStrictMinOn_splitCovDet_iff_logDet`, `strictMonoOn_splitCovDet_iff_logDet`.
  * `\label{eq:convexC2}`, `\label{eq:m_order_convexity}`:
    `IsOrderConvexOn`, `IsSecondOrderConvexOn`, `IsFourthOrderConvexOn`,
    `isOrderConvexOn_two_eq`, `isOrderConvexOn_four_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_09505

open Filter Matrix

section Definitions

variable {ι : Type*}

/-- Primary inflated covariance matrix `w⁻¹ • P₁d + P₁i` for weight `w`. -/
noncomputable def splitCovPrimary (P₁d P₁i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  w⁻¹ • P₁d + P₁i

/-- Secondary inflated covariance matrix `(1 - w)⁻¹ • P₂d + P₂i` for weight `w`. -/
noncomputable def splitCovSecondary (P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  (1 - w)⁻¹ • P₂d + P₂i

/-- Sum of the primary and secondary inflated covariance matrices. -/
noncomputable def splitCovSum (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  splitCovPrimary P₁d P₁i w + splitCovSecondary P₂d P₂i w

/-- Fused covariance matrix `((splitCovPrimary P₁d P₁i w)⁻¹ + (splitCovSecondary P₂d P₂i w)⁻¹)⁻¹`.
-/
noncomputable def splitCovFused [Fintype ι] [DecidableEq ι]
    (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  ((splitCovPrimary P₁d P₁i w)⁻¹ + (splitCovSecondary P₂d P₂i w)⁻¹)⁻¹

/-- Determinant of the fused covariance matrix. -/
noncomputable def splitCovDet [Fintype ι] [DecidableEq ι]
    (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : ℝ :=
  (splitCovFused P₁d P₁i P₂d P₂i w).det

/-- Natural logarithm of the determinant of the fused covariance matrix. -/
noncomputable def splitCovLogDet [Fintype ι] [DecidableEq ι]
    (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : ℝ :=
  Real.log (splitCovDet P₁d P₁i P₂d P₂i w)

/-- Unfolding lemma for `splitCovPrimary`. -/
theorem splitCovPrimary_def (P₁d P₁i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovPrimary P₁d P₁i w = w⁻¹ • P₁d + P₁i :=
  rfl

/-- Unfolding lemma for `splitCovSecondary`. -/
theorem splitCovSecondary_def (P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovSecondary P₂d P₂i w = (1 - w)⁻¹ • P₂d + P₂i :=
  rfl

/-- Unfolding lemma for `splitCovSum`. -/
theorem splitCovSum_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovSum P₁d P₁i P₂d P₂i w =
      splitCovPrimary P₁d P₁i w + splitCovSecondary P₂d P₂i w :=
  rfl

/-- Expanded sum formula for `splitCovSum`. -/
theorem splitCovSum_eq_add (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovSum P₁d P₁i P₂d P₂i w =
      (w⁻¹ • P₁d + P₁i) + ((1 - w)⁻¹ • P₂d + P₂i) :=
  rfl

/-- Unfolding lemma for `splitCovFused`. -/
theorem splitCovFused_def [Fintype ι] [DecidableEq ι]
    (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovFused P₁d P₁i P₂d P₂i w =
      ((splitCovPrimary P₁d P₁i w)⁻¹ + (splitCovSecondary P₂d P₂i w)⁻¹)⁻¹ :=
  rfl

/-- Unfolding lemma for `splitCovDet`. -/
theorem splitCovDet_def [Fintype ι] [DecidableEq ι]
    (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovDet P₁d P₁i P₂d P₂i w = (splitCovFused P₁d P₁i P₂d P₂i w).det :=
  rfl

/-- Unfolding lemma for `splitCovLogDet`. -/
theorem splitCovLogDet_def [Fintype ι] [DecidableEq ι]
    (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovLogDet P₁d P₁i P₂d P₂i w = Real.log (splitCovDet P₁d P₁i P₂d P₂i w) :=
  rfl

/-- Expanded log-determinant formula for `splitCovLogDet`. -/
theorem splitCovLogDet_eq_log_det [Fintype ι] [DecidableEq ι]
    (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovLogDet P₁d P₁i P₂d P₂i w =
      Real.log (splitCovFused P₁d P₁i P₂d P₂i w).det :=
  rfl

@[simp]
theorem splitCovPrimary_zero_left (P₁i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovPrimary 0 P₁i w = P₁i := by
  simp [splitCovPrimary_def]

@[simp]
theorem splitCovSecondary_zero_left (P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovSecondary 0 P₂i w = P₂i := by
  simp [splitCovSecondary_def]

theorem splitCovPrimary_one_sub (P₁d P₁i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovPrimary P₁d P₁i (1 - w) = splitCovSecondary P₁d P₁i w :=
  rfl

theorem splitCovSecondary_one_sub (P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovSecondary P₂d P₂i (1 - w) = splitCovPrimary P₂d P₂i w := by
  simp [splitCovSecondary_def, splitCovPrimary_def]

theorem splitCovFused_one_sub [Fintype ι] [DecidableEq ι]
    (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovFused P₁d P₁i P₂d P₂i (1 - w) = splitCovFused P₂d P₂i P₁d P₁i w := by
  simp [splitCovFused_def, splitCovPrimary_one_sub, splitCovSecondary_one_sub, add_comm]

theorem splitCovDet_one_sub [Fintype ι] [DecidableEq ι]
    (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovDet P₁d P₁i P₂d P₂i (1 - w) = splitCovDet P₂d P₂i P₁d P₁i w := by
  simp [splitCovDet_def, splitCovFused_one_sub]

theorem splitCovLogDet_one_sub [Fintype ι] [DecidableEq ι]
    (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovLogDet P₁d P₁i P₂d P₂i (1 - w) = splitCovLogDet P₂d P₂i P₁d P₁i w := by
  simp [splitCovLogDet_def, splitCovDet_one_sub]

end Definitions

section StructureBundle

/-- A split covariance pair consisting of dependent and independent positive semidefinite
covariance components `(P₁d, P₁i)` and `(P₂d, P₂i)`. -/
@[ext]
structure SplitCovariance (ι : Type*) [Fintype ι] where
  /-- Dependent covariance component of the first estimate. -/
  P₁d : Matrix ι ι ℝ
  /-- Independent covariance component of the first estimate. -/
  P₁i : Matrix ι ι ℝ
  /-- Dependent covariance component of the second estimate. -/
  P₂d : Matrix ι ι ℝ
  /-- Independent covariance component of the second estimate. -/
  P₂i : Matrix ι ι ℝ
  /-- Positive semidefiniteness of `P₁d`. -/
  posSemidef₁d : P₁d.PosSemidef
  /-- Positive semidefiniteness of `P₁i`. -/
  posSemidef₁i : P₁i.PosSemidef
  /-- Positive semidefiniteness of `P₂d`. -/
  posSemidef₂d : P₂d.PosSemidef
  /-- Positive semidefiniteness of `P₂i`. -/
  posSemidef₂i : P₂i.PosSemidef

namespace SplitCovariance

variable {ι : Type*} [Fintype ι] (C : SplitCovariance ι)

/-- Primary inflated covariance matrix `P₁(w)` of `C`. -/
noncomputable abbrev primary (w : ℝ) : Matrix ι ι ℝ :=
  splitCovPrimary C.P₁d C.P₁i w

/-- Secondary inflated covariance matrix `P₂(w)` of `C`. -/
noncomputable abbrev secondary (w : ℝ) : Matrix ι ι ℝ :=
  splitCovSecondary C.P₂d C.P₂i w

/-- Sum `P₁(w) + P₂(w)` of the primary and secondary covariances of `C`. -/
noncomputable abbrev sum (w : ℝ) : Matrix ι ι ℝ :=
  splitCovSum C.P₁d C.P₁i C.P₂d C.P₂i w

/-- Fused covariance matrix `P(w)` of `C`. -/
noncomputable abbrev fused [DecidableEq ι] (w : ℝ) : Matrix ι ι ℝ :=
  splitCovFused C.P₁d C.P₁i C.P₂d C.P₂i w

/-- Determinant `det P(w)` of the fused covariance matrix of `C`. -/
noncomputable abbrev det [DecidableEq ι] (w : ℝ) : ℝ :=
  splitCovDet C.P₁d C.P₁i C.P₂d C.P₂i w

/-- Log-determinant `ln det P(w)` of the fused covariance matrix of `C`. -/
noncomputable abbrev logDet [DecidableEq ι] (w : ℝ) : ℝ :=
  splitCovLogDet C.P₁d C.P₁i C.P₂d C.P₂i w

end SplitCovariance

end StructureBundle

section SymmetryAndPositivity

variable {ι : Type*}

/-- Symmetry of the primary inflated covariance matrix `splitCovPrimary P₁d P₁i w`. -/
theorem isSymm_splitCovPrimary {P₁d P₁i : Matrix ι ι ℝ}
    (h₁d : P₁d.IsSymm) (h₁i : P₁i.IsSymm) (w : ℝ) :
    (splitCovPrimary P₁d P₁i w).IsSymm := by
  rw [splitCovPrimary_def]
  exact (h₁d.smul w⁻¹).add h₁i

/-- Symmetry of the secondary inflated covariance matrix `splitCovSecondary P₂d P₂i w`. -/
theorem isSymm_splitCovSecondary {P₂d P₂i : Matrix ι ι ℝ}
    (h₂d : P₂d.IsSymm) (h₂i : P₂i.IsSymm) (w : ℝ) :
    (splitCovSecondary P₂d P₂i w).IsSymm := by
  rw [splitCovSecondary_def]
  exact (h₂d.smul (1 - w)⁻¹).add h₂i

/-- Symmetry of the sum `splitCovSum P₁d P₁i P₂d P₂i w`. -/
theorem isSymm_splitCovSum {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₁d : P₁d.IsSymm) (h₁i : P₁i.IsSymm) (h₂d : P₂d.IsSymm) (h₂i : P₂i.IsSymm) (w : ℝ) :
    (splitCovSum P₁d P₁i P₂d P₂i w).IsSymm := by
  rw [splitCovSum_def]
  exact (isSymm_splitCovPrimary h₁d h₁i w).add (isSymm_splitCovSecondary h₂d h₂i w)

private theorem isSymm_inv [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA.eq]

/-- Symmetry of the fused covariance matrix `splitCovFused P₁d P₁i P₂d P₂i w`. -/
theorem isSymm_splitCovFused [Fintype ι] [DecidableEq ι] {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₁d : P₁d.IsSymm) (h₁i : P₁i.IsSymm) (h₂d : P₂d.IsSymm) (h₂i : P₂i.IsSymm) (w : ℝ) :
    (splitCovFused P₁d P₁i P₂d P₂i w).IsSymm := by
  rw [splitCovFused_def]
  exact isSymm_inv ((isSymm_inv (isSymm_splitCovPrimary h₁d h₁i w)).add
    (isSymm_inv (isSymm_splitCovSecondary h₂d h₂i w)))

/-- Positive semidefiniteness of `splitCovPrimary P₁d P₁i w` for `w ∈ (0, 1)`. -/
theorem posSemidef_splitCovPrimary {P₁d P₁i : Matrix ι ι ℝ}
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (splitCovPrimary P₁d P₁i w).PosSemidef := by
  rw [splitCovPrimary_def]
  exact (h₁d.smul (inv_pos.mpr hw.1).le).add h₁i

/-- Positive semidefiniteness of `splitCovSecondary P₂d P₂i w` for `w ∈ (0, 1)`. -/
theorem posSemidef_splitCovSecondary {P₂d P₂i : Matrix ι ι ℝ}
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (splitCovSecondary P₂d P₂i w).PosSemidef := by
  rw [splitCovSecondary_def]
  exact (h₂d.smul (inv_pos.mpr (sub_pos.mpr hw.2)).le).add h₂i

/-- Positive definiteness of `splitCovSum` when both `splitCovPrimary` and `splitCovSecondary`
are positive definite. -/
theorem posDef_splitCovSum {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovSum P₁d P₁i P₂d P₂i w).PosDef := by
  rw [splitCovSum_def]
  exact h₁.add h₂

/-- Positive definiteness of `splitCovFused` when both `splitCovPrimary` and `splitCovSecondary`
are positive definite. -/
theorem posDef_splitCovFused [Fintype ι] [DecidableEq ι]
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovFused P₁d P₁i P₂d P₂i w).PosDef := by
  rw [splitCovFused_def]
  exact (h₁.inv.add h₂.inv).inv

/-- Positivity of `splitCovDet` when both `splitCovPrimary` and `splitCovSecondary` are
positive definite. -/
theorem det_splitCovFused_pos [Fintype ι] [DecidableEq ι]
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    0 < splitCovDet P₁d P₁i P₂d P₂i w := by
  rw [splitCovDet_def]
  exact (posDef_splitCovFused h₁ h₂).det_pos

/-- Positive definiteness of `splitCovPrimary P₁d P₁i w` on `(0, 1)` when `P₁d` is positive
semidefinite and `P₁d + P₁i` is positive definite. -/
theorem posDef_splitCovPrimary_of_add {P₁d P₁i : Matrix ι ι ℝ}
    (h₁d : P₁d.PosSemidef) (h₁_add : (P₁d + P₁i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (splitCovPrimary P₁d P₁i w).PosDef := by
  have hdecomp : splitCovPrimary P₁d P₁i w = (w⁻¹ - 1) • P₁d + (P₁d + P₁i) := by
    rw [splitCovPrimary_def, sub_smul, one_smul]
    abel_nf
  have hcoeff : 0 ≤ w⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hw.1).mpr hw.2.le)
  rw [hdecomp]
  exact h₁_add.posSemidef_add (h₁d.smul hcoeff)

/-- Positive definiteness of `splitCovSecondary P₂d P₂i w` on `(0, 1)` when `P₂d` is positive
semidefinite and `P₂d + P₂i` is positive definite. -/
theorem posDef_splitCovSecondary_of_add {P₂d P₂i : Matrix ι ι ℝ}
    (h₂d : P₂d.PosSemidef) (h₂_add : (P₂d + P₂i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (splitCovSecondary P₂d P₂i w).PosDef := by
  rw [← splitCovPrimary_one_sub]
  exact posDef_splitCovPrimary_of_add h₂d h₂_add ⟨sub_pos.mpr hw.2, sub_lt_self 1 hw.1⟩

/-- Positive definiteness of `splitCovPrimary P₁d P₁i w` on `(0, 1)` when `P₁d` is positive
semidefinite and `P₁i` is positive definite. -/
theorem posDef_splitCovPrimary_of_indep {P₁d P₁i : Matrix ι ι ℝ}
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (splitCovPrimary P₁d P₁i w).PosDef := by
  rw [splitCovPrimary_def]
  exact h₁i.posSemidef_add (h₁d.smul (inv_pos.mpr hw.1).le)

/-- Positive definiteness of `splitCovSecondary P₂d P₂i w` on `(0, 1)` when `P₂d` is positive
semidefinite and `P₂i` is positive definite. -/
theorem posDef_splitCovSecondary_of_indep {P₂d P₂i : Matrix ι ι ℝ}
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (splitCovSecondary P₂d P₂i w).PosDef := by
  rw [splitCovSecondary_def]
  exact h₂i.posSemidef_add (h₂d.smul (inv_pos.mpr (sub_pos.mpr hw.2)).le)

namespace SplitCovariance

variable [Fintype ι] (C : SplitCovariance ι)

theorem isSymm₁d : C.P₁d.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp C.posSemidef₁d.isHermitian

theorem isSymm₁i : C.P₁i.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp C.posSemidef₁i.isHermitian

theorem isSymm₂d : C.P₂d.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp C.posSemidef₂d.isHermitian

theorem isSymm₂i : C.P₂i.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp C.posSemidef₂i.isHermitian

theorem isSymm_primary (w : ℝ) : (C.primary w).IsSymm :=
  isSymm_splitCovPrimary C.isSymm₁d C.isSymm₁i w

theorem isSymm_secondary (w : ℝ) : (C.secondary w).IsSymm :=
  isSymm_splitCovSecondary C.isSymm₂d C.isSymm₂i w

theorem isSymm_sum (w : ℝ) : (C.sum w).IsSymm :=
  isSymm_splitCovSum C.isSymm₁d C.isSymm₁i C.isSymm₂d C.isSymm₂i w

theorem isSymm_fused [DecidableEq ι] (w : ℝ) : (C.fused w).IsSymm :=
  isSymm_splitCovFused C.isSymm₁d C.isSymm₁i C.isSymm₂d C.isSymm₂i w

theorem posSemidef_primary {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) : (C.primary w).PosSemidef :=
  posSemidef_splitCovPrimary C.posSemidef₁d C.posSemidef₁i hw

theorem posSemidef_secondary {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) : (C.secondary w).PosSemidef :=
  posSemidef_splitCovSecondary C.posSemidef₂d C.posSemidef₂i hw

theorem posDef_primary_of_add (h₁ : (C.P₁d + C.P₁i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) : (C.primary w).PosDef :=
  posDef_splitCovPrimary_of_add C.posSemidef₁d h₁ hw

theorem posDef_secondary_of_add (h₂ : (C.P₂d + C.P₂i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) : (C.secondary w).PosDef :=
  posDef_splitCovSecondary_of_add C.posSemidef₂d h₂ hw

theorem posDef_primary_of_indep (h₁i : C.P₁i.PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) : (C.primary w).PosDef :=
  posDef_splitCovPrimary_of_indep C.posSemidef₁d h₁i hw

theorem posDef_secondary_of_indep (h₂i : C.P₂i.PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) : (C.secondary w).PosDef :=
  posDef_splitCovSecondary_of_indep C.posSemidef₂d h₂i hw

end SplitCovariance

end SymmetryAndPositivity

section BoundaryLimits

/-- Limit of `splitCovSecondary P₂d P₂i w` as `w → 0`. -/
theorem tendsto_splitCovSecondary_zero {ι : Type*} (P₂d P₂i : Matrix ι ι ℝ) :
    Tendsto (splitCovSecondary P₂d P₂i) (nhds (0 : ℝ)) (nhds (P₂d + P₂i)) := by
  have h1 : Tendsto (fun w : ℝ => 1 - w) (nhds (0 : ℝ)) (nhds (1 - 0 : ℝ)) :=
    tendsto_const_nhds.sub tendsto_id
  rw [sub_zero] at h1
  have hsub : Tendsto (fun w : ℝ => (1 - w)⁻¹) (nhds (0 : ℝ)) (nhds (1⁻¹ : ℝ)) :=
    h1.inv₀ one_ne_zero
  rw [inv_one] at hsub
  have h_fn : splitCovSecondary P₂d P₂i = fun w => (1 - w)⁻¹ • P₂d + P₂i := rfl
  rw [h_fn]
  have h_lim : Tendsto (fun w : ℝ => (1 - w)⁻¹ • P₂d + P₂i)
      (nhds (0 : ℝ)) (nhds ((1 : ℝ) • P₂d + P₂i)) :=
    (hsub.smul tendsto_const_nhds).add tendsto_const_nhds
  rwa [one_smul] at h_lim

/-- Limit of `splitCovPrimary P₁d P₁i w` as `w → 1`. -/
theorem tendsto_splitCovPrimary_one {ι : Type*} (P₁d P₁i : Matrix ι ι ℝ) :
    Tendsto (splitCovPrimary P₁d P₁i) (nhds (1 : ℝ)) (nhds (P₁d + P₁i)) := by
  have hinv : Tendsto (fun w : ℝ => w⁻¹) (nhds (1 : ℝ)) (nhds (1⁻¹ : ℝ)) :=
    tendsto_id.inv₀ one_ne_zero
  rw [inv_one] at hinv
  have h_fn : splitCovPrimary P₁d P₁i = fun w => w⁻¹ • P₁d + P₁i := rfl
  rw [h_fn]
  have h_lim : Tendsto (fun w : ℝ => w⁻¹ • P₁d + P₁i)
      (nhds (1 : ℝ)) (nhds ((1 : ℝ) • P₁d + P₁i)) :=
    (hinv.smul tendsto_const_nhds).add tendsto_const_nhds
  rwa [one_smul] at h_lim

private lemma tendsto_matrix_mul {ι α : Type*} [Fintype ι] {l : Filter α}
    {f g : α → Matrix ι ι ℝ} {A B : Matrix ι ι ℝ}
    (hf : Tendsto f l (nhds A)) (hg : Tendsto g l (nhds B)) :
    Tendsto (fun x => f x * g x) l (nhds (A * B)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hg)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuousAt_matrix_inv {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    ContinuousAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) A := by
  have h_eq : (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun M => (M.det)⁻¹ • M.adjugate := by
    ext M i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [h_eq]
  exact ((continuous_id (X := Matrix ι ι ℝ)).matrix_det.continuousAt.inv₀ hA).smul
    (continuous_id (X := Matrix ι ι ℝ)).matrix_adjugate.continuousAt

private lemma tendsto_matrix_inv {α : Type*} {l : Filter α}
    {f : α → Matrix ι ι ℝ} {A : Matrix ι ι ℝ}
    (hf : Tendsto f l (nhds A)) (hA : A.det ≠ 0) :
    Tendsto (fun x => (f x)⁻¹) l (nhds A⁻¹) :=
  (continuousAt_matrix_inv hA).tendsto.comp hf

private lemma matrix_inv_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0)
    {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv A (Ne.isUnit hA)]

/-- Boundary limit of `splitCovFused 0 P₁i P₂d P₂i w` as `w → 0` when `P₁i` and `P₂d + P₂i` are
positive definite. -/
theorem tendsto_splitCovFused_zero_of_P₁d_eq_zero
    {P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₁i : P₁i.PosDef) (h₂ : (P₂d + P₂i).PosDef) :
    Tendsto (splitCovFused 0 P₁i P₂d P₂i) (nhds (0 : ℝ))
      (nhds (P₁i⁻¹ + (P₂d + P₂i)⁻¹)⁻¹) := by
  have hsum_pos : (P₁i⁻¹ + (P₂d + P₂i)⁻¹).PosDef := h₁i.inv.add h₂.inv
  have h1 : Tendsto (fun w => (splitCovPrimary (0 : Matrix ι ι ℝ) P₁i w)⁻¹)
      (nhds (0 : ℝ)) (nhds P₁i⁻¹) := by
    simp [splitCovPrimary_zero_left]
  have h2 : Tendsto (fun w => (splitCovSecondary P₂d P₂i w)⁻¹)
      (nhds (0 : ℝ)) (nhds (P₂d + P₂i)⁻¹) :=
    tendsto_matrix_inv (tendsto_splitCovSecondary_zero P₂d P₂i) h₂.det_pos.ne'
  have h_fn : splitCovFused (0 : Matrix ι ι ℝ) P₁i P₂d P₂i =
      fun w => ((splitCovPrimary (0 : Matrix ι ι ℝ) P₁i w)⁻¹ +
        (splitCovSecondary P₂d P₂i w)⁻¹)⁻¹ := rfl
  rw [h_fn]
  exact tendsto_matrix_inv (h1.add h2) hsum_pos.det_pos.ne'

/-- Boundary limit of `splitCovFused P₁d P₁i 0 P₂i w` as `w → 1` when `P₁d + P₁i` and `P₂i` are
positive definite. -/
theorem tendsto_splitCovFused_one_of_P₂d_eq_zero
    {P₁d P₁i P₂i : Matrix ι ι ℝ}
    (h₁ : (P₁d + P₁i).PosDef) (h₂i : P₂i.PosDef) :
    Tendsto (splitCovFused P₁d P₁i 0 P₂i) (nhds (1 : ℝ))
      (nhds ((P₁d + P₁i)⁻¹ + P₂i⁻¹)⁻¹) := by
  have hsub : Tendsto (fun w : ℝ => 1 - w) (nhds (1 : ℝ)) (nhds (1 - 1 : ℝ)) :=
    tendsto_const_nhds.sub tendsto_id
  rw [sub_self] at hsub
  have hcomp : Tendsto (fun w => splitCovFused 0 P₂i P₁d P₁i (1 - w))
      (nhds (1 : ℝ)) (nhds (P₂i⁻¹ + (P₁d + P₁i)⁻¹)⁻¹) :=
    (tendsto_splitCovFused_zero_of_P₁d_eq_zero h₂i h₁).comp hsub
  simpa [splitCovFused_one_sub, add_comm] using hcomp

/-- Boundary limit of `splitCovFused P₁d P₁i P₂d P₂i w` as `w → 0⁺` when `P₁d` and `P₂d + P₂i`
are positive definite. -/
theorem tendsto_splitCovFused_zero_of_posDef
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₁d : P₁d.PosDef) (h₂ : (P₂d + P₂i).PosDef) :
    Tendsto (splitCovFused P₁d P₁i P₂d P₂i) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (P₂d + P₂i)) := by
  have h1_inv : Tendsto (fun w => (splitCovPrimary P₁d P₁i w)⁻¹)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : Matrix ι ι ℝ)) := by
    have h_inner : Tendsto (fun w : ℝ => P₁d + w • P₁i)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (P₁d + (0 : ℝ) • P₁i)) :=
      tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).smul tendsto_const_nhds)
    rw [zero_smul, add_zero] at h_inner
    have h_det_ne : ∀ᶠ w in nhdsWithin (0 : ℝ) (Set.Ioi 0), (P₁d + w • P₁i).det ≠ 0 :=
      ((continuous_id (X := Matrix ι ι ℝ)).matrix_det.continuousAt.tendsto.comp
        h_inner).eventually_ne h₁d.det_pos.ne'
    have h_ev : (fun w => (splitCovPrimary P₁d P₁i w)⁻¹) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun w : ℝ => w • (P₁d + w • P₁i)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin, h_det_ne] with w (hw : 0 < w) hw_det
      have hw_ne : w ≠ 0 := hw.ne'
      have h_eq : splitCovPrimary P₁d P₁i w = w⁻¹ • (P₁d + w • P₁i) := by
        rw [splitCovPrimary_def, smul_add, smul_smul, inv_mul_cancel₀ hw_ne, one_smul]
      rw [h_eq, matrix_inv_smul_of_ne_zero (inv_ne_zero hw_ne) hw_det, inv_inv]
    have h_lim : Tendsto (fun w : ℝ => w • (P₁d + w • P₁i)⁻¹)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((0 : ℝ) • P₁d⁻¹)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).smul
        (tendsto_matrix_inv h_inner h₁d.det_pos.ne')
    rw [zero_smul] at h_lim
    exact h_lim.congr' h_ev.symm
  have h2_inv : Tendsto (fun w => (splitCovSecondary P₂d P₂i w)⁻¹)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (P₂d + P₂i)⁻¹) :=
    (tendsto_matrix_inv (tendsto_splitCovSecondary_zero P₂d P₂i) h₂.det_pos.ne').mono_left
      nhdsWithin_le_nhds
  have h_sum := h1_inv.add h2_inv
  rw [zero_add] at h_sum
  have h_fused := tendsto_matrix_inv h_sum h₂.inv.det_pos.ne'
  have h_inv_inv : (P₂d + P₂i)⁻¹⁻¹ = P₂d + P₂i := by
    let _ := h₂.isUnit.invertible
    exact Matrix.inv_inv_of_invertible (P₂d + P₂i)
  have h_fn : splitCovFused P₁d P₁i P₂d P₂i =
      fun w => ((splitCovPrimary P₁d P₁i w)⁻¹ + (splitCovSecondary P₂d P₂i w)⁻¹)⁻¹ := rfl
  rw [h_fn]
  rwa [h_inv_inv] at h_fused

private lemma tendsto_one_sub_Iio_one :
    Tendsto (fun w : ℝ => 1 - w)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h1 : Tendsto (fun w : ℝ => 1 - w) (nhds (1 : ℝ)) (nhds (1 - 1 : ℝ)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w (hw : w < 1)
    exact sub_pos.mpr hw

/-- Boundary limit of `splitCovFused P₁d P₁i P₂d P₂i w` as `w → 1⁻` when `P₂d` and `P₁d + P₁i`
are positive definite. -/
theorem tendsto_splitCovFused_one_of_posDef
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₂d : P₂d.PosDef) (h₁ : (P₁d + P₁i).PosDef) :
    Tendsto (splitCovFused P₁d P₁i P₂d P₂i) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (P₁d + P₁i)) := by
  have hcomp : Tendsto (fun w => splitCovFused P₂d P₂i P₁d P₁i (1 - w))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (P₁d + P₁i)) :=
    (tendsto_splitCovFused_zero_of_posDef h₂d h₁).comp tendsto_one_sub_Iio_one
  simpa [splitCovFused_one_sub] using hcomp

private lemma unitary_conj_diagonal_mul
    (U : Matrix.unitaryGroup ι ℝ) (f g : ι → ℝ) :
    ((U : Matrix ι ι ℝ) * diagonal f * star (U : Matrix ι ι ℝ)) *
      ((U : Matrix ι ι ℝ) * diagonal g * star (U : Matrix ι ι ℝ)) =
      (U : Matrix ι ι ℝ) * diagonal (fun i => f i * g i) * star (U : Matrix ι ι ℝ) := by
  calc
    ((U : Matrix ι ι ℝ) * diagonal f * star (U : Matrix ι ι ℝ)) *
        ((U : Matrix ι ι ℝ) * diagonal g * star (U : Matrix ι ι ℝ))
      = (U : Matrix ι ι ℝ) * diagonal f * (star (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)) *
          diagonal g * star (U : Matrix ι ι ℝ) := by simp only [mul_assoc]
    _ = (U : Matrix ι ι ℝ) * (diagonal f * diagonal g) * star (U : Matrix ι ι ℝ) := by
          rw [Unitary.coe_star_mul_self, mul_one]
          simp only [mul_assoc]
    _ = (U : Matrix ι ι ℝ) * diagonal (fun i => f i * g i) * star (U : Matrix ι ι ℝ) := by
          rw [diagonal_mul_diagonal]

private lemma unitary_conj_diagonal_one (U : Matrix.unitaryGroup ι ℝ) :
    (U : Matrix ι ι ℝ) * diagonal (fun _ => (1 : ℝ)) * star (U : Matrix ι ι ℝ) = 1 := by
  have h1 : diagonal (fun _ : ι => (1 : ℝ)) = 1 := diagonal_one
  rw [h1, mul_one]
  exact congrArg Subtype.val (Unitary.mul_star_self U)

/-- General boundary limit existence for `splitCovFused P₁d P₁i P₂d P₂i w` as `w → 0⁺` under
positive semidefiniteness of `P₁d` and positive definiteness of `P₁d + P₁i` and `P₂d + P₂i`. -/
theorem exists_tendsto_splitCovFused_zero
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₁d : P₁d.PosSemidef) (h₁ : (P₁d + P₁i).PosDef) (h₂ : (P₂d + P₂i).PosDef) :
    ∃ P₀ : Matrix ι ι ℝ, P₀.PosDef ∧
      Tendsto (splitCovFused P₁d P₁i P₂d P₂i) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds P₀) := by
  set Q := P₁d + P₁i
  have hQ_herm : Q.IsHermitian := h₁.isHermitian
  set U := hQ_herm.eigenvectorUnitary
  set d := hQ_herm.eigenvalues
  have hd_pos : ∀ i, 0 < d i := h₁.eigenvalues_pos
  have hQ_spec : Q = (U : Matrix ι ι ℝ) * diagonal d * star (U : Matrix ι ι ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hQ_herm.spectral_theorem
  set S : Matrix ι ι ℝ :=
    (U : Matrix ι ι ℝ) * diagonal (fun i => Real.sqrt (d i)) * star (U : Matrix ι ι ℝ)
  set Sinv : Matrix ι ι ℝ :=
    (U : Matrix ι ι ℝ) * diagonal (fun i => (Real.sqrt (d i))⁻¹) * star (U : Matrix ι ι ℝ)
  have hSS : S * S = Q := by
    rw [unitary_conj_diagonal_mul, hQ_spec]
    have hdiag : (fun i => Real.sqrt (d i) * Real.sqrt (d i)) = d := by
      ext i; exact Real.mul_self_sqrt (hd_pos i).le
    rw [hdiag]
  have hSinvS : Sinv * S = 1 := by
    rw [unitary_conj_diagonal_mul]
    have hdiag : (fun i => (Real.sqrt (d i))⁻¹ * Real.sqrt (d i)) = fun _ => (1 : ℝ) := by
      ext i; exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hd_pos i))
    rw [hdiag, unitary_conj_diagonal_one]
  have hSSinv : S * Sinv = 1 := by
    rw [unitary_conj_diagonal_mul]
    have hdiag : (fun i => Real.sqrt (d i) * (Real.sqrt (d i))⁻¹) = fun _ => (1 : ℝ) := by
      ext i; exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hd_pos i))
    rw [hdiag, unitary_conj_diagonal_one]
  have hSinv_herm : Sinvᴴ = Sinv := by
    dsimp [Sinv]
    rw [← Matrix.star_eq_conjTranspose, star_mul, star_mul, star_star,
      Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
    simp only [star_trivial, mul_assoc]
  set M : Matrix ι ι ℝ := Sinv * P₁d * Sinv
  have hM_psd : M.PosSemidef := by
    have h := h₁d.conjTranspose_mul_mul_same Sinv
    rwa [hSinv_herm] at h
  have hM_herm : M.IsHermitian := hM_psd.isHermitian
  set V := hM_herm.eigenvectorUnitary
  set μ := hM_herm.eigenvalues
  have hμ_nonneg : ∀ i, 0 ≤ μ i := hM_psd.eigenvalues_nonneg
  have hM_spec : M = (V : Matrix ι ι ℝ) * diagonal μ * star (V : Matrix ι ι ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hM_herm.spectral_theorem
  set diagLim : ι → ℝ := fun i => if μ i = 0 then 1 else 0
  set L₁ : Matrix ι ι ℝ :=
    Sinv * ((V : Matrix ι ι ℝ) * diagonal diagLim * star (V : Matrix ι ι ℝ)) * Sinv
  have hL₁_psd : L₁.PosSemidef := by
    have hdiag_psd : (diagonal diagLim).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => by
        dsimp [diagLim]; split_ifs <;> norm_num
    have hV_psd :
        ((V : Matrix ι ι ℝ) * diagonal diagLim * star (V : Matrix ι ι ℝ)).PosSemidef := by
      have h := hdiag_psd.mul_mul_conjTranspose_same (V : Matrix ι ι ℝ)
      rwa [← Matrix.star_eq_conjTranspose] at h
    have h := hV_psd.conjTranspose_mul_mul_same Sinv
    rwa [hSinv_herm] at h
  have h_inv_eq : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      (splitCovPrimary P₁d P₁i w)⁻¹ =
        Sinv * ((V : Matrix ι ι ℝ) * diagonal (fun i => ((w⁻¹ - 1) * μ i + 1)⁻¹) *
          star (V : Matrix ι ι ℝ)) * Sinv := by
    intro w hw
    have hP₁_eq : splitCovPrimary P₁d P₁i w =
        S * ((V : Matrix ι ι ℝ) * diagonal (fun i => (w⁻¹ - 1) * μ i + 1) *
          star (V : Matrix ι ι ℝ)) * S := by
      have hP₁d_eq : P₁d = S * M * S := by
        calc
          P₁d = 1 * P₁d * 1 := by simp
          _ = (S * Sinv) * P₁d * (Sinv * S) := by rw [hSSinv, hSinvS]
          _ = S * M * S := by simp only [M, mul_assoc]
      have h1_eq : (1 : Matrix ι ι ℝ) =
          (V : Matrix ι ι ℝ) * diagonal (fun _ => (1 : ℝ)) * star (V : Matrix ι ι ℝ) :=
        (unitary_conj_diagonal_one V).symm
      have h_add_decomp : (w⁻¹ - 1) • P₁d + Q = w⁻¹ • P₁d + P₁i := by
        dsimp [Q]
        rw [sub_smul, one_smul]
        abel_nf
      rw [splitCovPrimary_def, ← h_add_decomp]
      calc
        (w⁻¹ - 1) • P₁d + Q
          = (w⁻¹ - 1) • (S * M * S) + (S * 1 * S) := by rw [hP₁d_eq, mul_one, hSS]
        _ = S * ((w⁻¹ - 1) • M + 1) * S := by
              simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
        _ = S * ((V : Matrix ι ι ℝ) * diagonal (fun i => (w⁻¹ - 1) * μ i + 1) *
              star (V : Matrix ι ι ℝ)) * S := by
              congr 1
              rw [hM_spec, h1_eq]
              have h_lhs : (w⁻¹ - 1) •
                  ((V : Matrix ι ι ℝ) * diagonal μ * star (V : Matrix ι ι ℝ)) =
                  (V : Matrix ι ι ℝ) * diagonal (fun i => (w⁻¹ - 1) * μ i) *
                    star (V : Matrix ι ι ℝ) := by
                rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
                rfl
              rw [h_lhs, ← add_mul, ← mul_add, diagonal_add]
    set D := (V : Matrix ι ι ℝ) * diagonal (fun i => ((w⁻¹ - 1) * μ i + 1)⁻¹) *
      star (V : Matrix ι ι ℝ)
    have hcoeff_pos : ∀ i, 0 < (w⁻¹ - 1) * μ i + 1 := fun i => by
      have h0 : 0 ≤ w⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hw.1).mpr hw.2.le)
      linarith [mul_nonneg h0 (hμ_nonneg i)]
    have h_right : splitCovPrimary P₁d P₁i w * (Sinv * D * Sinv) = 1 := by
      rw [hP₁_eq]
      calc
        (S * ((V : Matrix ι ι ℝ) * diagonal (fun i => (w⁻¹ - 1) * μ i + 1) *
            star (V : Matrix ι ι ℝ)) * S) * (Sinv * D * Sinv)
          = S * (((V : Matrix ι ι ℝ) * diagonal (fun i => (w⁻¹ - 1) * μ i + 1) *
              star (V : Matrix ι ι ℝ)) * ((S * Sinv) * D)) * Sinv := by simp only [mul_assoc]
        _ = S * (1 : Matrix ι ι ℝ) * Sinv := by
              rw [hSSinv, one_mul]
              dsimp [D]
              rw [unitary_conj_diagonal_mul]
              have hdiag : (fun i => ((w⁻¹ - 1) * μ i + 1) * ((w⁻¹ - 1) * μ i + 1)⁻¹) =
                  fun _ => (1 : ℝ) := by
                ext i; exact mul_inv_cancel₀ (hcoeff_pos i).ne'
              rw [hdiag, unitary_conj_diagonal_one]
        _ = 1 := by rw [mul_one, hSSinv]
    exact Matrix.inv_eq_right_inv h_right
  have h_diag_lim : ∀ i,
      Tendsto (fun w : ℝ => ((w⁻¹ - 1) * μ i + 1)⁻¹)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (diagLim i)) := by
    intro i
    have h_ev : (fun w : ℝ => ((w⁻¹ - 1) * μ i + 1)⁻¹) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun w : ℝ => w / (μ i + w * (1 - μ i)) := by
      filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
      have hw_ne : w ≠ 0 := hw.ne'
      field_simp
      ring
    refine Tendsto.congr' h_ev.symm ?_
    by_cases hμ0 : μ i = 0
    · have h_ev1 : (fun w : ℝ => w / (μ i + w * (1 - μ i))) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
          fun _ => (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
        simp [hμ0, div_self hw.ne']
      refine Tendsto.congr' h_ev1.symm ?_
      simp [diagLim, hμ0]
    · have h_denom : Tendsto (fun w : ℝ => μ i + w * (1 - μ i))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (μ i + 0 * (1 - μ i))) :=
        tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
      rw [zero_mul, add_zero] at h_denom
      have h_div : Tendsto (fun w : ℝ => w / (μ i + w * (1 - μ i)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 / μ i)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).div h_denom hμ0
      simpa [diagLim, hμ0] using h_div
  have h1_lim : Tendsto (fun w => (splitCovPrimary P₁d P₁i w)⁻¹)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds L₁) := by
    have h_Ioo_mem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT zero_lt_one
    have h_ev : (fun w => (splitCovPrimary P₁d P₁i w)⁻¹) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun w => Sinv * ((V : Matrix ι ι ℝ) * diagonal (fun i => ((w⁻¹ - 1) * μ i + 1)⁻¹) *
          star (V : Matrix ι ι ℝ)) * Sinv := by
      filter_upwards [h_Ioo_mem] with w hw
      exact h_inv_eq w hw
    refine Tendsto.congr' h_ev.symm ?_
    have h_diag_mat : Tendsto (fun w : ℝ => diagonal (fun i => ((w⁻¹ - 1) * μ i + 1)⁻¹))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (diagonal diagLim)) := by
      refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
      by_cases hij : i = j
      · subst hij; simpa using h_diag_lim i
      · simp [diagonal_apply_ne _ hij]
    have h_mid1 := tendsto_matrix_mul (tendsto_const_nhds (x := (V : Matrix ι ι ℝ))) h_diag_mat
    have h_mid2 := tendsto_matrix_mul h_mid1 (tendsto_const_nhds (x := star (V : Matrix ι ι ℝ)))
    have h_mid3 := tendsto_matrix_mul (tendsto_const_nhds (x := Sinv)) h_mid2
    exact tendsto_matrix_mul h_mid3 (tendsto_const_nhds (x := Sinv))
  have h2_lim : Tendsto (fun w => (splitCovSecondary P₂d P₂i w)⁻¹)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (P₂d + P₂i)⁻¹) :=
    (tendsto_matrix_inv (tendsto_splitCovSecondary_zero P₂d P₂i) h₂.det_pos.ne').mono_left
      nhdsWithin_le_nhds
  have hK_pos : (L₁ + (P₂d + P₂i)⁻¹).PosDef := h₂.inv.posSemidef_add hL₁_psd
  refine ⟨(L₁ + (P₂d + P₂i)⁻¹)⁻¹, hK_pos.inv, ?_⟩
  have h_fn : splitCovFused P₁d P₁i P₂d P₂i =
      fun w => ((splitCovPrimary P₁d P₁i w)⁻¹ + (splitCovSecondary P₂d P₂i w)⁻¹)⁻¹ := rfl
  rw [h_fn]
  exact tendsto_matrix_inv (h1_lim.add h2_lim) hK_pos.det_pos.ne'

/-- General boundary limit existence for `splitCovFused P₁d P₁i P₂d P₂i w` as `w → 1⁻` under
positive semidefiniteness of `P₂d` and positive definiteness of `P₁d + P₁i` and `P₂d + P₂i`. -/
theorem exists_tendsto_splitCovFused_one
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₂d : P₂d.PosSemidef) (h₁ : (P₁d + P₁i).PosDef) (h₂ : (P₂d + P₂i).PosDef) :
    ∃ P₁ : Matrix ι ι ℝ, P₁.PosDef ∧
      Tendsto (splitCovFused P₁d P₁i P₂d P₂i) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds P₁) := by
  obtain ⟨P₁, hP₁_pos, hlim⟩ := exists_tendsto_splitCovFused_zero h₂d h₂ h₁
  refine ⟨P₁, hP₁_pos, ?_⟩
  have hcomp : Tendsto (fun w => splitCovFused P₂d P₂i P₁d P₁i (1 - w))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds P₁) :=
    hlim.comp tendsto_one_sub_Iio_one
  simpa [splitCovFused_one_sub] using hcomp

/-- General boundary limit existence for `splitCovDet P₁d P₁i P₂d P₂i w` and
`splitCovLogDet P₁d P₁i P₂d P₂i w` as `w → 0⁺`. -/
theorem exists_tendsto_splitCovDet_and_logDet_zero
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₁d : P₁d.PosSemidef) (h₁ : (P₁d + P₁i).PosDef) (h₂ : (P₂d + P₂i).PosDef) :
    ∃ d₀ : ℝ, 0 < d₀ ∧
      Tendsto (splitCovDet P₁d P₁i P₂d P₂i) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds d₀) ∧
      Tendsto (splitCovLogDet P₁d P₁i P₂d P₂i) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (Real.log d₀)) := by
  obtain ⟨P₀, hP₀_pos, hlim⟩ := exists_tendsto_splitCovFused_zero h₁d h₁ h₂
  have hdet : Tendsto (splitCovDet P₁d P₁i P₂d P₂i)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds P₀.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hlim
  have hlog : Tendsto (splitCovLogDet P₁d P₁i P₂d P₂i)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Real.log P₀.det)) :=
    (Real.continuousAt_log hP₀_pos.det_pos.ne').tendsto.comp hdet
  exact ⟨P₀.det, hP₀_pos.det_pos, hdet, hlog⟩

/-- General boundary limit existence for `splitCovDet P₁d P₁i P₂d P₂i w` and
`splitCovLogDet P₁d P₁i P₂d P₂i w` as `w → 1⁻`. -/
theorem exists_tendsto_splitCovDet_and_logDet_one
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₂d : P₂d.PosSemidef) (h₁ : (P₁d + P₁i).PosDef) (h₂ : (P₂d + P₂i).PosDef) :
    ∃ d₁ : ℝ, 0 < d₁ ∧
      Tendsto (splitCovDet P₁d P₁i P₂d P₂i) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds d₁) ∧
      Tendsto (splitCovLogDet P₁d P₁i P₂d P₂i) (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (nhds (Real.log d₁)) := by
  obtain ⟨P₁, hP₁_pos, hlim⟩ := exists_tendsto_splitCovFused_one h₂d h₁ h₂
  have hdet : Tendsto (splitCovDet P₁d P₁i P₂d P₂i)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds P₁.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hlim
  have hlog : Tendsto (splitCovLogDet P₁d P₁i P₂d P₂i)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (Real.log P₁.det)) :=
    (Real.continuousAt_log hP₁_pos.det_pos.ne').tendsto.comp hdet
  exact ⟨P₁.det, hP₁_pos.det_pos, hdet, hlog⟩

end BoundaryLimits

section ObjectiveEquivalence

/-- A function `f : ℝ → ℝ` has a strict minimum on `s` at `w₀` if `f w₀ < f w` for all
`w ∈ s` with `w ≠ w₀`. -/
def IsStrictMinOn (f : ℝ → ℝ) (s : Set ℝ) (w₀ : ℝ) : Prop :=
  ∀ w ∈ s, w ≠ w₀ → f w₀ < f w

/-- Unfolding lemma for `IsStrictMinOn`. -/
theorem isStrictMinOn_def (f : ℝ → ℝ) (s : Set ℝ) (w₀ : ℝ) :
    IsStrictMinOn f s w₀ = ∀ w ∈ s, w ≠ w₀ → f w₀ < f w :=
  rfl

@[simp, grind =]
theorem isStrictMinOn_iff {f : ℝ → ℝ} {s : Set ℝ} {w₀ : ℝ} :
    IsStrictMinOn f s w₀ ↔ ∀ w ∈ s, w ≠ w₀ → f w₀ < f w :=
  Iff.rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise non-strict order equivalence between `splitCovDet` and `splitCovLogDet` when both
inflated covariances are positive definite. -/
theorem splitCovDet_le_iff_logDet_le {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w₁ w₂ : ℝ}
    (h₁₁ : (splitCovPrimary P₁d P₁i w₁).PosDef)
    (h₂₁ : (splitCovSecondary P₂d P₂i w₁).PosDef)
    (h₁₂ : (splitCovPrimary P₁d P₁i w₂).PosDef)
    (h₂₂ : (splitCovSecondary P₂d P₂i w₂).PosDef) :
    splitCovDet P₁d P₁i P₂d P₂i w₁ ≤ splitCovDet P₁d P₁i P₂d P₂i w₂ ↔
      splitCovLogDet P₁d P₁i P₂d P₂i w₁ ≤ splitCovLogDet P₁d P₁i P₂d P₂i w₂ := by
  rw [splitCovLogDet_def, splitCovLogDet_def]
  exact (Real.log_le_log_iff (det_splitCovFused_pos h₁₁ h₂₁) (det_splitCovFused_pos h₁₂ h₂₂)).symm

/-- Pointwise strict order equivalence between `splitCovDet` and `splitCovLogDet` when both
inflated covariances are positive definite. -/
theorem splitCovDet_lt_iff_logDet_lt {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w₁ w₂ : ℝ}
    (h₁₁ : (splitCovPrimary P₁d P₁i w₁).PosDef)
    (h₂₁ : (splitCovSecondary P₂d P₂i w₁).PosDef)
    (h₁₂ : (splitCovPrimary P₁d P₁i w₂).PosDef)
    (h₂₂ : (splitCovSecondary P₂d P₂i w₂).PosDef) :
    splitCovDet P₁d P₁i P₂d P₂i w₁ < splitCovDet P₁d P₁i P₂d P₂i w₂ ↔
      splitCovLogDet P₁d P₁i P₂d P₂i w₁ < splitCovLogDet P₁d P₁i P₂d P₂i w₂ := by
  rw [splitCovLogDet_def, splitCovLogDet_def]
  exact (Real.log_lt_log_iff (det_splitCovFused_pos h₁₁ h₂₁) (det_splitCovFused_pos h₁₂ h₂₂)).symm

/-- Equivalence of minimizing `splitCovDet` and minimizing `splitCovLogDet` on `s`. -/
theorem isMinOn_splitCovDet_iff_logDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {s : Set ℝ} {w₀ : ℝ}
    (hw₀ : w₀ ∈ s)
    (h₁ : ∀ w ∈ s, (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : ∀ w ∈ s, (splitCovSecondary P₂d P₂i w).PosDef) :
    IsMinOn (splitCovDet P₁d P₁i P₂d P₂i) s w₀ ↔
      IsMinOn (splitCovLogDet P₁d P₁i P₂d P₂i) s w₀ := by
  simp only [isMinOn_iff]
  refine forall₂_congr fun w hw => ?_
  exact splitCovDet_le_iff_logDet_le (h₁ w₀ hw₀) (h₂ w₀ hw₀) (h₁ w hw) (h₂ w hw)

/-- Equivalence of minimizing `splitCovDet` and minimizing `splitCovLogDet` on a subset
`s ⊆ Set.Ioo (0 : ℝ) 1`. -/
theorem isMinOn_splitCovDet_iff_logDet_of_subset
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {s : Set ℝ} {w₀ : ℝ}
    (hs : s ⊆ Set.Ioo (0 : ℝ) 1) (hw₀ : w₀ ∈ s)
    (h₁ : ∀ w ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : ∀ w ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i w).PosDef) :
    IsMinOn (splitCovDet P₁d P₁i P₂d P₂i) s w₀ ↔
      IsMinOn (splitCovLogDet P₁d P₁i P₂d P₂i) s w₀ :=
  isMinOn_splitCovDet_iff_logDet hw₀ (fun w hw => h₁ w (hs hw)) (fun w hw => h₂ w (hs hw))

/-- Equivalence of strict minimizers of `splitCovDet` and `splitCovLogDet` on `s`. -/
theorem isStrictMinOn_splitCovDet_iff_logDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {s : Set ℝ} {w₀ : ℝ}
    (hw₀ : w₀ ∈ s)
    (h₁ : ∀ w ∈ s, (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : ∀ w ∈ s, (splitCovSecondary P₂d P₂i w).PosDef) :
    IsStrictMinOn (splitCovDet P₁d P₁i P₂d P₂i) s w₀ ↔
      IsStrictMinOn (splitCovLogDet P₁d P₁i P₂d P₂i) s w₀ := by
  simp only [isStrictMinOn_iff]
  refine forall₂_congr fun w hw => forall_congr' fun _ => ?_
  exact splitCovDet_lt_iff_logDet_lt (h₁ w₀ hw₀) (h₂ w₀ hw₀) (h₁ w hw) (h₂ w hw)

/-- Equivalence of strict minimizers of `splitCovDet` and `splitCovLogDet` on a subset
`s ⊆ Set.Ioo (0 : ℝ) 1`. -/
theorem isStrictMinOn_splitCovDet_iff_logDet_of_subset
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {s : Set ℝ} {w₀ : ℝ}
    (hs : s ⊆ Set.Ioo (0 : ℝ) 1) (hw₀ : w₀ ∈ s)
    (h₁ : ∀ w ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : ∀ w ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i w).PosDef) :
    IsStrictMinOn (splitCovDet P₁d P₁i P₂d P₂i) s w₀ ↔
      IsStrictMinOn (splitCovLogDet P₁d P₁i P₂d P₂i) s w₀ :=
  isStrictMinOn_splitCovDet_iff_logDet hw₀ (fun w hw => h₁ w (hs hw)) (fun w hw => h₂ w (hs hw))

/-- Equivalence of local minimizers of `splitCovDet` and `splitCovLogDet` on `s`. -/
theorem isLocalMinOn_splitCovDet_iff_logDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {s : Set ℝ} {w₀ : ℝ}
    (hw₀ : w₀ ∈ s)
    (h₁ : ∀ w ∈ s, (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : ∀ w ∈ s, (splitCovSecondary P₂d P₂i w).PosDef) :
    IsLocalMinOn (splitCovDet P₁d P₁i P₂d P₂i) s w₀ ↔
      IsLocalMinOn (splitCovLogDet P₁d P₁i P₂d P₂i) s w₀ := by
  simp only [IsLocalMinOn, IsMinFilter, Filter.Eventually]
  refine eventually_congr ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact splitCovDet_le_iff_logDet_le (h₁ w₀ hw₀) (h₂ w₀ hw₀) (h₁ w hw) (h₂ w hw)

/-- Equivalence of strict monotonicity of `splitCovDet` and `splitCovLogDet` on `s`. -/
theorem strictMonoOn_splitCovDet_iff_logDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {s : Set ℝ}
    (h₁ : ∀ w ∈ s, (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : ∀ w ∈ s, (splitCovSecondary P₂d P₂i w).PosDef) :
    StrictMonoOn (splitCovDet P₁d P₁i P₂d P₂i) s ↔
      StrictMonoOn (splitCovLogDet P₁d P₁i P₂d P₂i) s := by
  refine ⟨fun h a ha b hb hab => ?_, fun h a ha b hb hab => ?_⟩
  · exact (splitCovDet_lt_iff_logDet_lt (h₁ a ha) (h₂ a ha) (h₁ b hb) (h₂ b hb)).mp
      (h ha hb hab)
  · exact (splitCovDet_lt_iff_logDet_lt (h₁ a ha) (h₂ a ha) (h₁ b hb) (h₂ b hb)).mpr
      (h ha hb hab)

/-- Equivalence of monotonicity of `splitCovDet` and `splitCovLogDet` on `s`. -/
theorem monotoneOn_splitCovDet_iff_logDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {s : Set ℝ}
    (h₁ : ∀ w ∈ s, (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : ∀ w ∈ s, (splitCovSecondary P₂d P₂i w).PosDef) :
    MonotoneOn (splitCovDet P₁d P₁i P₂d P₂i) s ↔
      MonotoneOn (splitCovLogDet P₁d P₁i P₂d P₂i) s := by
  refine ⟨fun h a ha b hb hab => ?_, fun h a ha b hb hab => ?_⟩
  · exact (splitCovDet_le_iff_logDet_le (h₁ a ha) (h₂ a ha) (h₁ b hb) (h₂ b hb)).mp
      (h ha hb hab)
  · exact (splitCovDet_le_iff_logDet_le (h₁ a ha) (h₂ a ha) (h₁ b hb) (h₂ b hb)).mpr
      (h ha hb hab)

/-- Equivalence of strict antitonicity of `splitCovDet` and `splitCovLogDet` on `s`. -/
theorem strictAntiOn_splitCovDet_iff_logDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {s : Set ℝ}
    (h₁ : ∀ w ∈ s, (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : ∀ w ∈ s, (splitCovSecondary P₂d P₂i w).PosDef) :
    StrictAntiOn (splitCovDet P₁d P₁i P₂d P₂i) s ↔
      StrictAntiOn (splitCovLogDet P₁d P₁i P₂d P₂i) s := by
  refine ⟨fun h a ha b hb hab => ?_, fun h a ha b hb hab => ?_⟩
  · exact (splitCovDet_lt_iff_logDet_lt (h₁ b hb) (h₂ b hb) (h₁ a ha) (h₂ a ha)).mp
      (h ha hb hab)
  · exact (splitCovDet_lt_iff_logDet_lt (h₁ b hb) (h₂ b hb) (h₁ a ha) (h₂ a ha)).mpr
      (h ha hb hab)

/-- Equivalence of antitonicity of `splitCovDet` and `splitCovLogDet` on `s`. -/
theorem antitoneOn_splitCovDet_iff_logDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {s : Set ℝ}
    (h₁ : ∀ w ∈ s, (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : ∀ w ∈ s, (splitCovSecondary P₂d P₂i w).PosDef) :
    AntitoneOn (splitCovDet P₁d P₁i P₂d P₂i) s ↔
      AntitoneOn (splitCovLogDet P₁d P₁i P₂d P₂i) s := by
  refine ⟨fun h a ha b hb hab => ?_, fun h a ha b hb hab => ?_⟩
  · exact (splitCovDet_le_iff_logDet_le (h₁ b hb) (h₂ b hb) (h₁ a ha) (h₂ a ha)).mp
      (h ha hb hab)
  · exact (splitCovDet_le_iff_logDet_le (h₁ b hb) (h₂ b hb) (h₁ a ha) (h₂ a ha)).mpr
      (h ha hb hab)

/-- Equality of the sets of minimizers of `splitCovDet` and `splitCovLogDet` on `s`. -/
theorem setOf_isMinOn_splitCovDet_eq_logDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {s : Set ℝ}
    (h₁ : ∀ w ∈ s, (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : ∀ w ∈ s, (splitCovSecondary P₂d P₂i w).PosDef) :
    {w ∈ s | IsMinOn (splitCovDet P₁d P₁i P₂d P₂i) s w} =
      {w ∈ s | IsMinOn (splitCovLogDet P₁d P₁i P₂d P₂i) s w} := by
  ext w
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hw
  exact isMinOn_splitCovDet_iff_logDet hw h₁ h₂

end ObjectiveEquivalence

section HigherOrderConvexity

/-- A function `f : ℝ → ℝ` has `m`-th-order convexity on `s` if its `m`-th iterated derivative
is nonnegative at every point of `s`. -/
def IsOrderConvexOn (m : ℕ) (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, 0 ≤ iteratedDeriv m f x

/-- A function `f : ℝ → ℝ` has second-order convexity on `s` if its second derivative is
nonnegative at every point of `s`. -/
def IsSecondOrderConvexOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, 0 ≤ iteratedDeriv 2 f x

/-- A function `f : ℝ → ℝ` has fourth-order convexity on `s` if its fourth derivative is
nonnegative at every point of `s`. -/
def IsFourthOrderConvexOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, 0 ≤ iteratedDeriv 4 f x

/-- Unfolding lemma for `IsOrderConvexOn`. -/
theorem isOrderConvexOn_def (m : ℕ) (f : ℝ → ℝ) (s : Set ℝ) :
    IsOrderConvexOn m f s = ∀ x ∈ s, 0 ≤ iteratedDeriv m f x :=
  rfl

/-- Unfolding lemma for `IsSecondOrderConvexOn`. -/
theorem isSecondOrderConvexOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    IsSecondOrderConvexOn f s = ∀ x ∈ s, 0 ≤ iteratedDeriv 2 f x :=
  rfl

/-- Unfolding lemma for `IsFourthOrderConvexOn`. -/
theorem isFourthOrderConvexOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    IsFourthOrderConvexOn f s = ∀ x ∈ s, 0 ≤ iteratedDeriv 4 f x :=
  rfl

/-- Second-order convexity coincides with `IsOrderConvexOn 2`. -/
theorem isOrderConvexOn_two_eq (f : ℝ → ℝ) (s : Set ℝ) :
    IsOrderConvexOn 2 f s = IsSecondOrderConvexOn f s :=
  rfl

/-- Fourth-order convexity coincides with `IsOrderConvexOn 4`. -/
theorem isOrderConvexOn_four_eq (f : ℝ → ℝ) (s : Set ℝ) :
    IsOrderConvexOn 4 f s = IsFourthOrderConvexOn f s :=
  rfl

@[simp, grind =]
theorem isOrderConvexOn_iff {m : ℕ} {f : ℝ → ℝ} {s : Set ℝ} :
    IsOrderConvexOn m f s ↔ ∀ x ∈ s, 0 ≤ iteratedDeriv m f x :=
  Iff.rfl

@[simp, grind =]
theorem isSecondOrderConvexOn_iff {f : ℝ → ℝ} {s : Set ℝ} :
    IsSecondOrderConvexOn f s ↔ ∀ x ∈ s, 0 ≤ iteratedDeriv 2 f x :=
  Iff.rfl

@[simp, grind =]
theorem isFourthOrderConvexOn_iff {f : ℝ → ℝ} {s : Set ℝ} :
    IsFourthOrderConvexOn f s ↔ ∀ x ∈ s, 0 ≤ iteratedDeriv 4 f x :=
  Iff.rfl

theorem isOrderConvexOn_zero_eq (f : ℝ → ℝ) (s : Set ℝ) :
    IsOrderConvexOn 0 f s ↔ ∀ x ∈ s, 0 ≤ f x := by
  simp [IsOrderConvexOn]

theorem isOrderConvexOn_one_eq (f : ℝ → ℝ) (s : Set ℝ) :
    IsOrderConvexOn 1 f s ↔ ∀ x ∈ s, 0 ≤ deriv f x := by
  simp [IsOrderConvexOn]

theorem IsOrderConvexOn.mono {m : ℕ} {f : ℝ → ℝ} {s t : Set ℝ}
    (hf : IsOrderConvexOn m f t) (hst : s ⊆ t) :
    IsOrderConvexOn m f s :=
  fun x hx => hf x (hst hx)

theorem isFourthOrderConvexOn_iff_isSecondOrderConvexOn_iteratedDeriv_two
    (f : ℝ → ℝ) (s : Set ℝ) :
    IsFourthOrderConvexOn f s ↔ IsSecondOrderConvexOn (iteratedDeriv 2 f) s := by
  simp only [isFourthOrderConvexOn_iff, isSecondOrderConvexOn_iff, iteratedDeriv_eq_iterate]
  have h4 : (deriv^[4] f) = deriv^[2] (deriv^[2] f) := by
    ext x; simp
  rw [h4]

/-- On a convex set `s ⊆ ℝ`, a twice-differentiable function satisfying `IsSecondOrderConvexOn`
is convex in the standard sense. -/
theorem convexOn_of_isSecondOrderConvexOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hf₁ : DifferentiableOn ℝ f s)
    (hf₂ : DifferentiableOn ℝ (deriv f) s)
    (hconv : IsSecondOrderConvexOn f s) :
    ConvexOn ℝ s f := by
  refine convexOn_of_deriv2_nonneg' hs hf₁ hf₂ fun x hx => ?_
  rw [← iteratedDeriv_eq_iterate]
  exact hconv x hx

end HigherOrderConvexity

section BenchmarkWitness

/-- Canonical non-diagonal `2 × 2` split covariance witness demonstrating joint consistency of all
standing positive-semidefiniteness and positive-definiteness assumptions. -/
def sampleSplitCovariance : SplitCovariance (Fin 2) where
  P₁d := Matrix.of (fun i j : Fin 2 => if i = j then 2 else 1)
  P₁i := 1
  P₂d := Matrix.of (fun i j : Fin 2 => if i = j then 3 else -1)
  P₂i := 1
  posSemidef₁d := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j; simp [eq_comm]
    · simp only [Fin.sum_univ_two, dotProduct, mulVec, Matrix.of_apply, star_trivial,
        ↓reduceIte, Fin.isValue]
      have h01 : ((0 : Fin 2) = 1) = False := by decide
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [h01, h10, ↓reduceIte]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  posSemidef₁i := Matrix.PosSemidef.one
  posSemidef₂d := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j; simp [eq_comm]
    · simp only [Fin.sum_univ_two, dotProduct, mulVec, Matrix.of_apply, star_trivial,
        ↓reduceIte, Fin.isValue]
      have h01 : ((0 : Fin 2) = 1) = False := by decide
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [h01, h10, ↓reduceIte]
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  posSemidef₂i := Matrix.PosSemidef.one

/-- Positivity of the fused determinant for `sampleSplitCovariance` on `(0, 1)`. -/
theorem sampleSplitCovariance_det_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    0 < sampleSplitCovariance.det w := by
  have h₁i : sampleSplitCovariance.P₁i.PosDef := Matrix.PosDef.one
  have h₂i : sampleSplitCovariance.P₂i.PosDef := Matrix.PosDef.one
  exact det_splitCovFused_pos
    (sampleSplitCovariance.posDef_primary_of_indep h₁i hw)
    (sampleSplitCovariance.posDef_secondary_of_indep h₂i hw)

end BenchmarkWitness

end Papers.arxiv_2606_09505
