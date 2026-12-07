module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Zozoulenko, Daniel Falkowski, Thomas
   Cass, Lukas Gonon, "Affine-invariant Cubic Newton with Weak Learners", arXiv:2610.33516 (v1),
   https://arxiv.org/abs/2610.33516. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33516.Defs
public import Papers.arxiv_2610_33516.EmpiricalSpace

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# Fixed-Sample Decision Tree Cosine Geometry and Obstructions

This module formalizes fixed-sample decision tree cosine geometry, deterministic finite-depth
exactness and suboptimality obstructions, and the Boolean hypercube parity obstruction from
Appendix F.1 and Appendix F.2 (`app:fixed-sample-tree-geometry`,
`prop:tree-finite-depth-exactness`, `ex:tree-parity-obstruction`) of Nikita Zozoulenko,
Daniel Falkowski, Thomas Cass, and Lukas Gonon, *Affine-invariant Cubic Newton with Weak Learners*
(`arXiv:2610.33516v1`).

## Main declarations

- **Fixed-sample tree cosine geometry**: `empMetricInner`, `empMetricNorm`, `empMetricProj`,
  orthogonal projection identities (`mem_empMetricProj`, `empMetricInner_sub_empMetricProj_eq_zero`,
  `empMetricNorm_proj_sq_add_sub_sq`), `empiricalTreeCosine`, `empiricalTreeCosineId`,
  `empiricalTreeCosine_eq_sup_proj`, `empiricalTreeCosine_sq_eq_one_sub_inf`, and the bridge to
  the general weak-learner cosine angle `weakCosineAngle_treeClass_eq_empiricalTreeCosine`.
- **Deterministic exactness and leaf-count obstruction**:
  `exists_notMem_leafSubspace_of_two_pow_lt`, `treeClass_ne_univ_of_two_pow_lt`,
  `empiricalTreeCosine_lt_one_of_notMem_treeClass`,
  `exists_empiricalTreeCosine_lt_one_of_two_pow_lt`, `mem_treeClass_of_le_depth_of_injective`, and
  `empiricalTreeCosine_eq_one_of_le_depth`.
- **Parity obstruction**: `cubePoints`, `injective_cubePoints`, `parityVec`,
  `inner_parityVec_eq_zero_of_mem_leafSubspace`, and `empiricalTreeCosineId_parityVec_eq_zero`.

## Source correspondence

Reference: `references.tex` (`arXiv:2610.33516v1`).

- `app:fixed-sample-tree-geometry` — `empMetricInner`, `empMetricNorm`, `empMetricProj`,
  `empiricalTreeCosine`, `empiricalTreeCosineId`, `empiricalTreeCosine_eq_sup_proj`,
  `empiricalTreeCosine_sq_eq_one_sub_inf`, `weakCosineAngle_treeClass_eq_empiricalTreeCosine`,
  `weakCosineAngle_treeClass_neg_hessian`.
- `prop:tree-finite-depth-exactness` — `exists_notMem_leafSubspace_of_two_pow_lt`,
  `treeClass_ne_univ_of_two_pow_lt`, `empiricalTreeCosine_lt_one_of_notMem_treeClass`,
  `exists_empiricalTreeCosine_lt_one_of_two_pow_lt`, `mem_treeClass_of_le_depth_of_injective`,
  `empiricalTreeCosine_eq_one_of_le_depth`.
- `ex:tree-parity-obstruction` — `cubePoints`, `injective_cubePoints`, `parityVec`,
  `inner_parityVec_eq_zero_of_mem_leafSubspace`, `empiricalTreeCosineId_parityVec_eq_zero`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2610_33516

/-! ### Fixed-sample tree cosine geometry -/

section MetricTreeGeometry

variable {n p : ℕ}

/-- Operator-induced inner product `⟨u, v⟩_A = ⟨u, A v⟩_X` on `EmpiricalVec n`. -/
noncomputable def empMetricInner (A : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (u v : EmpiricalVec n) : ℝ :=
  ⟪u, A v⟫_ℝ

/-- Unfolding lemma for `empMetricInner`. -/
theorem empMetricInner_def (A : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (u v : EmpiricalVec n) : empMetricInner A u v = ⟪u, A v⟫_ℝ := (rfl)

/-- Operator-induced norm `‖u‖_A = √⟨u, A u⟩_X` on `EmpiricalVec n`. -/
noncomputable def empMetricNorm (A : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (u : EmpiricalVec n) : ℝ :=
  Real.sqrt (empMetricInner A u u)

/-- Unfolding lemma for `empMetricNorm`. -/
theorem empMetricNorm_def (A : EmpiricalVec n →L[ℝ] EmpiricalVec n) (u : EmpiricalVec n) :
    empMetricNorm A u = Real.sqrt (empMetricInner A u u) := (rfl)

/-- `empMetricInner` coincides definitionally with `hessianInner` on `EmpiricalVec n`. -/
theorem empMetricInner_eq_hessianInner (A : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (u v : EmpiricalVec n) : empMetricInner A u v = hessianInner A u v := (rfl)

/-- `empMetricNorm` coincides definitionally with `hessianNorm` on `EmpiricalVec n`. -/
theorem empMetricNorm_eq_hessianNorm (A : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (u : EmpiricalVec n) : empMetricNorm A u = hessianNorm A u := (rfl)

/-- `A`-orthogonal projection of `f` onto a subspace `V ⊆ EmpiricalVec n`, pulled back along
`A ^ (-1/2)` from the Hilbert orthogonal projection onto `(CFC.sqrt A) '' V`. -/
noncomputable def empMetricProj (A : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (V : Submodule ℝ (EmpiricalVec n)) (f : EmpiricalVec n) : EmpiricalVec n :=
  (A ^ (-(1 / 2 : ℝ)))
    ((V.map (CFC.sqrt A).toLinearMap).starProjection (CFC.sqrt A f))

/-- Unfolding lemma for `empMetricProj`. -/
theorem empMetricProj_def (A : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (V : Submodule ℝ (EmpiricalVec n)) (f : EmpiricalVec n) :
    empMetricProj A V f =
      (A ^ (-(1 / 2 : ℝ)))
        ((V.map (CFC.sqrt A).toLinearMap).starProjection (CFC.sqrt A f)) :=
  (rfl)

private lemma sqrt_mul_rpow_neg_half {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) : CFC.sqrt A * A ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [CFC.sqrt_eq_rpow, CFC.rpow_mul_rpow_neg (1 / 2) hA]

private lemma rpow_neg_half_mul_sqrt {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) : A ^ (-(1 / 2 : ℝ)) * CFC.sqrt A = 1 := by
  rw [CFC.sqrt_eq_rpow, CFC.rpow_neg_mul_rpow (1 / 2) hA]

private lemma sqrt_rpow_neg_half_apply {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (y : EmpiricalVec n) :
    CFC.sqrt A ((A ^ (-(1 / 2 : ℝ))) y) = y := by
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using congr($(sqrt_mul_rpow_neg_half hA) y)

private lemma rpow_neg_half_sqrt_apply {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (y : EmpiricalVec n) :
    (A ^ (-(1 / 2 : ℝ))) (CFC.sqrt A y) = y := by
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using congr($(rpow_neg_half_mul_sqrt hA) y)

/-- Metric inner product expressed via `CFC.sqrt A`. -/
theorem empMetricInner_eq_inner_sqrt {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (u v : EmpiricalVec n) :
    empMetricInner A u v = ⟪CFC.sqrt A u, CFC.sqrt A v⟫_ℝ := by
  rw [empMetricInner_def, ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner hA.nonneg,
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA.nonneg).inner_left_eq_inner_right]

/-- Symmetry of `empMetricInner A` when `A` is strictly positive. -/
theorem empMetricInner_symm {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (u v : EmpiricalVec n) :
    empMetricInner A u v = empMetricInner A v u := by
  rw [empMetricInner_eq_inner_sqrt hA, empMetricInner_eq_inner_sqrt hA, real_inner_comm]

/-- Left additivity of `empMetricInner`. -/
theorem empMetricInner_add_left (A : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (u v w : EmpiricalVec n) :
    empMetricInner A (u + v) w = empMetricInner A u w + empMetricInner A v w := by
  simp [empMetricInner_def, inner_add_left]

/-- Left subtraction of `empMetricInner`. -/
theorem empMetricInner_sub_left (A : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (u v w : EmpiricalVec n) :
    empMetricInner A (u - v) w = empMetricInner A u w - empMetricInner A v w := by
  simp [empMetricInner_def, inner_sub_left]

/-- Right additivity of `empMetricInner`. -/
theorem empMetricInner_add_right (A : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (u v w : EmpiricalVec n) :
    empMetricInner A u (v + w) = empMetricInner A u v + empMetricInner A u w := by
  simp [empMetricInner_def, map_add, inner_add_right]

/-- Right subtraction of `empMetricInner`. -/
theorem empMetricInner_sub_right (A : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (u v w : EmpiricalVec n) :
    empMetricInner A u (v - w) = empMetricInner A u v - empMetricInner A u w := by
  simp [empMetricInner_def, map_sub, inner_sub_right]

/-- Left scalar multiplication of `empMetricInner`. -/
theorem empMetricInner_smul_left (A : EmpiricalVec n →L[ℝ] EmpiricalVec n) (c : ℝ)
    (u v : EmpiricalVec n) :
    empMetricInner A (c • u) v = c * empMetricInner A u v := by
  simp [empMetricInner_def, inner_smul_left]

/-- Right scalar multiplication of `empMetricInner`. -/
theorem empMetricInner_smul_right (A : EmpiricalVec n →L[ℝ] EmpiricalVec n) (c : ℝ)
    (u v : EmpiricalVec n) :
    empMetricInner A u (c • v) = c * empMetricInner A u v := by
  simp [empMetricInner_def, map_smul, inner_smul_right]

/-- Nonnegativity of `empMetricInner A u u` for strictly positive `A`. -/
theorem empMetricInner_self_nonneg {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (u : EmpiricalVec n) : 0 ≤ empMetricInner A u u := by
  rw [empMetricInner_eq_inner_sqrt hA]; exact real_inner_self_nonneg

/-- Identification `empMetricNorm A u = ‖CFC.sqrt A u‖` for strictly positive `A`. -/
theorem empMetricNorm_eq_norm_sqrt {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (u : EmpiricalVec n) :
    empMetricNorm A u = ‖CFC.sqrt A u‖ := by
  rw [empMetricNorm_def, empMetricInner_eq_inner_sqrt hA, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- Nonnegativity of `empMetricNorm`. -/
theorem empMetricNorm_nonneg (A : EmpiricalVec n →L[ℝ] EmpiricalVec n) (u : EmpiricalVec n) :
    0 ≤ empMetricNorm A u := Real.sqrt_nonneg _

/-- Squared metric norm equals `empMetricInner A u u` for strictly positive `A`. -/
theorem empMetricNorm_sq {A : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hA : IsStrictlyPositive A)
    (u : EmpiricalVec n) : empMetricNorm A u ^ 2 = empMetricInner A u u := by
  rw [empMetricNorm_def, Real.sq_sqrt (empMetricInner_self_nonneg hA u)]

/-- `empMetricNorm` vanishes at `0`. -/
@[simp] theorem empMetricNorm_zero (A : EmpiricalVec n →L[ℝ] EmpiricalVec n) :
    empMetricNorm A 0 = 0 := by simp [empMetricNorm_def, empMetricInner_def]

/-- Positive homogeneity of `empMetricNorm` for strictly positive `A`. -/
theorem empMetricNorm_smul {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (c : ℝ) (u : EmpiricalVec n) :
    empMetricNorm A (c • u) = |c| * empMetricNorm A u := by
  rw [empMetricNorm_eq_norm_sqrt hA, map_smul, norm_smul, Real.norm_eq_abs,
    empMetricNorm_eq_norm_sqrt hA]

/-- Strict positivity of `empMetricNorm A u` characterizes `u ≠ 0` when `A` is strictly positive. -/
theorem empMetricNorm_pos_iff {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) {u : EmpiricalVec n} : 0 < empMetricNorm A u ↔ u ≠ 0 := by
  rw [empMetricNorm_eq_norm_sqrt hA, norm_pos_iff]
  refine ⟨fun h0 hu ↦ h0 (by simp [hu]), fun hu hsqrt ↦ hu ?_⟩
  simpa [hsqrt] using (rpow_neg_half_sqrt_apply hA u).symm

/-- Cauchy–Schwarz inequality for `empMetricInner A` when `A` is strictly positive. -/
theorem abs_empMetricInner_le {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (u v : EmpiricalVec n) :
    |empMetricInner A u v| ≤ empMetricNorm A u * empMetricNorm A v := by
  rw [empMetricInner_eq_inner_sqrt hA, empMetricNorm_eq_norm_sqrt hA,
    empMetricNorm_eq_norm_sqrt hA]
  exact abs_real_inner_le_norm (CFC.sqrt A u) (CFC.sqrt A v)

/-- Upper Cauchy–Schwarz inequality `empMetricInner A u v ≤ empMetricNorm A u * empMetricNorm A v`.
-/
theorem empMetricInner_le {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (u v : EmpiricalVec n) :
    empMetricInner A u v ≤ empMetricNorm A u * empMetricNorm A v :=
  (le_abs_self _).trans (abs_empMetricInner_le hA u v)

/-- The `A`-orthogonal projection `empMetricProj A V f` belongs to `V`. -/
theorem mem_empMetricProj {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (V : Submodule ℝ (EmpiricalVec n)) (f : EmpiricalVec n) :
    empMetricProj A V f ∈ V := by
  have hmem := Submodule.starProjection_apply_mem
    (V.map (CFC.sqrt A).toLinearMap) (CFC.sqrt A f)
  rcases Submodule.mem_map.mp hmem with ⟨v, hv, hv_eq⟩
  change CFC.sqrt A v = _ at hv_eq
  rw [empMetricProj_def, ← hv_eq, rpow_neg_half_sqrt_apply hA]
  exact hv

/-- Image of `empMetricProj A V f` under `CFC.sqrt A` is the Euclidean orthogonal projection onto
`V.map (CFC.sqrt A)`. -/
theorem sqrt_empMetricProj {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (V : Submodule ℝ (EmpiricalVec n)) (f : EmpiricalVec n) :
    CFC.sqrt A (empMetricProj A V f) =
      (V.map (CFC.sqrt A).toLinearMap).starProjection (CFC.sqrt A f) :=
  sqrt_rpow_neg_half_apply hA _

/-- Orthogonality of the projection residual `f - empMetricProj A V f` to every `v ∈ V` in the
`A`-inner product. -/
theorem empMetricInner_sub_empMetricProj_eq_zero {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (V : Submodule ℝ (EmpiricalVec n)) (f : EmpiricalVec n)
    {v : EmpiricalVec n} (hv : v ∈ V) : empMetricInner A (f - empMetricProj A V f) v = 0 := by
  rw [empMetricInner_eq_inner_sqrt hA, map_sub, sqrt_empMetricProj hA]
  exact Submodule.starProjection_inner_eq_zero (CFC.sqrt A f) (CFC.sqrt A v)
    (Submodule.mem_map_of_mem hv)

/-- Equivalence of `A`-inner products `⟨Π^A_V f, v⟩_A = ⟨f, v⟩_A` for every `v ∈ V`. -/
theorem empMetricInner_empMetricProj_eq {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (V : Submodule ℝ (EmpiricalVec n)) (f : EmpiricalVec n)
    {v : EmpiricalVec n} (hv : v ∈ V) :
    empMetricInner A (empMetricProj A V f) v = empMetricInner A f v := by
  have h0 := empMetricInner_sub_empMetricProj_eq_zero hA V f hv
  rw [empMetricInner_sub_left] at h0; linarith

/-- Pythagorean identity for `A`-orthogonal vectors. -/
theorem empMetricNorm_add_sq_of_orthog {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) {u v : EmpiricalVec n} (huv : empMetricInner A u v = 0) :
    empMetricNorm A (u + v) ^ 2 = empMetricNorm A u ^ 2 + empMetricNorm A v ^ 2 := by
  rw [empMetricNorm_sq hA, empMetricNorm_sq hA, empMetricNorm_sq hA, empMetricInner_add_left,
    empMetricInner_add_right, empMetricInner_add_right, huv, empMetricInner_symm hA v u, huv]
  ring

/-- Pythagorean decomposition `‖Π^A_V f‖_A² + ‖f - Π^A_V f‖_A² = ‖f‖_A²`. -/
theorem empMetricNorm_proj_sq_add_sub_sq {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (V : Submodule ℝ (EmpiricalVec n)) (f : EmpiricalVec n) :
    empMetricNorm A (empMetricProj A V f) ^ 2 + empMetricNorm A (f - empMetricProj A V f) ^ 2 =
      empMetricNorm A f ^ 2 := by
  have horth : empMetricInner A (empMetricProj A V f) (f - empMetricProj A V f) = 0 := by
    rw [empMetricInner_symm hA]
    exact empMetricInner_sub_empMetricProj_eq_zero hA V f (mem_empMetricProj hA V f)
  simpa [add_sub_cancel] using (empMetricNorm_add_sq_of_orthog hA horth).symm

/-- Best-approximation Pythagorean decomposition `‖f - v‖_A² = ‖f - Π^A_V f‖_A² + ‖Π^A_V f - v‖_A²`
for any `v ∈ V`. -/
theorem empMetricNorm_sub_sq_eq_proj_add {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (V : Submodule ℝ (EmpiricalVec n)) (f : EmpiricalVec n)
    {v : EmpiricalVec n} (hv : v ∈ V) :
    empMetricNorm A (f - v) ^ 2 =
      empMetricNorm A (f - empMetricProj A V f) ^ 2 +
        empMetricNorm A (empMetricProj A V f - v) ^ 2 := by
  have horth : empMetricInner A (f - empMetricProj A V f) (empMetricProj A V f - v) = 0 :=
    empMetricInner_sub_empMetricProj_eq_zero hA V f (V.sub_mem (mem_empMetricProj hA V f) hv)
  simpa [sub_add_sub_cancel] using empMetricNorm_add_sq_of_orthog hA horth

/-- Contraction property `‖Π^A_V f‖_A ≤ ‖f‖_A` of the `A`-orthogonal projection. -/
theorem empMetricNorm_empMetricProj_le {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (V : Submodule ℝ (EmpiricalVec n)) (f : EmpiricalVec n) :
    empMetricNorm A (empMetricProj A V f) ≤ empMetricNorm A f := by
  rw [← sq_le_sq₀ (empMetricNorm_nonneg A _) (empMetricNorm_nonneg A _),
    ← empMetricNorm_proj_sq_add_sub_sq hA V f]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Primitive depth-`J` tree cosine $\Theta_J(X; f \mid A)$ on fixed sample `X` in the `A`-metric.
-/
noncomputable def empiricalTreeCosine (J : ℕ) (X : Fin n → Fin p → ℝ)
    (f : EmpiricalVec n) (A : EmpiricalVec n →L[ℝ] EmpiricalVec n) : ℝ :=
  sSup ((fun g ↦ empMetricInner A f g / (empMetricNorm A f * empMetricNorm A g)) ''
    (treeClass J X \ {0}))

/-- Identity-metric depth-`J` tree cosine $\Theta_J(X; f) = \Theta_J(X; f \mid I)$. -/
noncomputable def empiricalTreeCosineId (J : ℕ) (X : Fin n → Fin p → ℝ) (f : EmpiricalVec n) : ℝ :=
  empiricalTreeCosine J X f 1

/-- Unfolding lemma for `empiricalTreeCosine`. -/
theorem empiricalTreeCosine_def (J : ℕ) (X : Fin n → Fin p → ℝ)
    (f : EmpiricalVec n) (A : EmpiricalVec n →L[ℝ] EmpiricalVec n) :
    empiricalTreeCosine J X f A =
      sSup ((fun g ↦ empMetricInner A f g / (empMetricNorm A f * empMetricNorm A g)) ''
        (treeClass J X \ {0})) := (rfl)

/-- Unfolding lemma for `empiricalTreeCosineId`. -/
theorem empiricalTreeCosineId_def (J : ℕ) (X : Fin n → Fin p → ℝ) (f : EmpiricalVec n) :
    empiricalTreeCosineId J X f = empiricalTreeCosine J X f 1 := (rfl)

private lemma pos_of_ne_zero_empiricalVec {f : EmpiricalVec n} (hf : f ≠ 0) : 0 < n := by
  by_contra hn; have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0; exact hf (by ext i; exact Fin.elim0 i)

private lemma one_mem_treeClass_diff_zero (hn : 0 < n) (J : ℕ) (X : Fin n → Fin p → ℝ) :
    (⟨fun _ ↦ 1⟩ : EmpiricalVec n) ∈ treeClass J X \ {0} := by
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rw [mem_treeClass_iff_exists_leafSubspace]
    exact ⟨.leaf 0, by simp, mem_leafSubspace.mpr fun _ _ _ ↦ rfl⟩
  · have := congrArg (fun u : EmpiricalVec n ↦ u.ofFun ⟨0, hn⟩) h0; simp at this

/-- `empiricalTreeCosine` vanishes when `f = 0`. -/
@[simp] theorem empiricalTreeCosine_zero_arg (J : ℕ) (X : Fin n → Fin p → ℝ)
    (A : EmpiricalVec n →L[ℝ] EmpiricalVec n) : empiricalTreeCosine J X 0 A = 0 := by
  rw [empiricalTreeCosine_def]
  by_cases hne : (treeClass J X \ {0}).Nonempty
  · obtain ⟨g₀, hg₀⟩ := hne
    have himg_ne : ((fun g ↦ empMetricInner A 0 g / (empMetricNorm A 0 * empMetricNorm A g)) ''
        (treeClass J X \ {0})).Nonempty := ⟨_, ⟨g₀, hg₀, rfl⟩⟩
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt himg_ne ?_ ?_
    · rintro _ ⟨g, _, rfl⟩; simp [empMetricInner_def]
    · intro w hw; exact ⟨0, ⟨g₀, hg₀, by simp [empMetricInner_def]⟩, hw⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]

/-- Projection-maximum representation of `empiricalTreeCosine J X f A` over finite tree templates
`TreeTemplate n p J`. -/
theorem empiricalTreeCosine_eq_sup_proj {J : ℕ} {X : Fin n → Fin p → ℝ}
    {f : EmpiricalVec n} {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (hf : f ≠ 0) :
    empiricalTreeCosine J X f A =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun B : TreeTemplate n p J ↦
          empMetricNorm A (empMetricProj A (leafSubspace (B.toTree X) X) f) /
            empMetricNorm A f) := by
  classical
  have hn : 0 < n := pos_of_ne_zero_empiricalVec hf
  have hnf : 0 < empMetricNorm A f := (empMetricNorm_pos_iff hA).mpr hf
  let φ : TreeTemplate n p J → ℝ := fun B ↦
    empMetricNorm A (empMetricProj A (leafSubspace (B.toTree X) X) f) / empMetricNorm A f
  let M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty φ
  let S : Set ℝ :=
    (fun g ↦ empMetricInner A f g / (empMetricNorm A f * empMetricNorm A g)) ''
      (treeClass J X \ {0})
  have hSne : S.Nonempty := ⟨_, ⟨_, one_mem_treeClass_diff_zero hn J X, rfl⟩⟩
  have hS_le : ∀ r ∈ S, r ≤ M := by
    rintro _ ⟨g, ⟨hg, hg0⟩, rfl⟩
    rw [mem_treeClass_iff_exists_leafSubspace] at hg
    rcases hg with ⟨T, hT, hgT⟩
    obtain ⟨B, hB⟩ := TreeTemplate.exists_template_leafSubspace_eq X T hT
    have hgB : g ∈ leafSubspace (B.toTree X) X := hB ▸ hgT
    have hng : 0 < empMetricNorm A g := (empMetricNorm_pos_iff hA).mpr hg0
    let pB := empMetricProj A (leafSubspace (B.toTree X) X) f
    have hinner : empMetricInner A f g = empMetricInner A pB g :=
      (empMetricInner_empMetricProj_eq hA (leafSubspace (B.toTree X) X) f hgB).symm
    have hcs : empMetricInner A pB g ≤ empMetricNorm A pB * empMetricNorm A g :=
      empMetricInner_le hA pB g
    have hquot : empMetricInner A f g / (empMetricNorm A f * empMetricNorm A g) ≤ φ B := by
      rw [hinner, div_le_div_iff₀ (mul_pos hnf hng) hnf]
      calc
        empMetricInner A pB g * empMetricNorm A f
          ≤ (empMetricNorm A pB * empMetricNorm A g) * empMetricNorm A f :=
            mul_le_mul_of_nonneg_right hcs hnf.le
        _ = empMetricNorm A pB * (empMetricNorm A f * empMetricNorm A g) := by ring
    exact hquot.trans (Finset.le_sup' φ (Finset.mem_univ B))
  obtain ⟨B₀, _, hB₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty φ
  let V₀ := leafSubspace (B₀.toTree X) X
  let p₀ := empMetricProj A V₀ f
  have hM_mem : M ∈ S := by
    by_cases hp₀ : p₀ = 0
    · have hM0 : M = 0 := by simp [M, hB₀, φ, V₀, p₀, hp₀]
      rw [hM0]
      let g₁ : EmpiricalVec n := ⟨fun _ ↦ 1⟩
      refine ⟨g₁, one_mem_treeClass_diff_zero hn J X, ?_⟩
      have hinner0 : empMetricInner A f g₁ = 0 := by
        rw [← empMetricInner_empMetricProj_eq hA V₀ f (mem_leafSubspace.mpr fun _ _ _ ↦ rfl)]
        change empMetricInner A p₀ g₁ = 0
        simp [hp₀, empMetricInner_def]
      simp [hinner0]
    · have hp₀_mem : p₀ ∈ treeClass J X \ {0} := by
        refine ⟨?_, hp₀⟩
        rw [mem_treeClass_iff_exists_leafSubspace]
        exact ⟨B₀.toTree X, B₀.toTree_depth_le X, mem_empMetricProj hA V₀ f⟩
      refine ⟨p₀, hp₀_mem, ?_⟩
      have hnp₀ : 0 < empMetricNorm A p₀ := (empMetricNorm_pos_iff hA).mpr hp₀
      have hinner : empMetricInner A f p₀ = empMetricNorm A p₀ ^ 2 := by
        rw [← empMetricInner_empMetricProj_eq hA V₀ f (mem_empMetricProj hA V₀ f)]
        exact (empMetricNorm_sq hA p₀).symm
      dsimp only [M]
      rw [hB₀, hinner]
      change empMetricNorm A p₀ ^ 2 / (empMetricNorm A f * empMetricNorm A p₀) =
        empMetricNorm A p₀ / empMetricNorm A f
      field_simp [hnf.ne', hnp₀.ne']
  exact le_antisymm (csSup_le hSne hS_le) (le_csSup ⟨M, hS_le⟩ hM_mem)

/-- Attainment of `empiricalTreeCosine J X f A` by an explicit axis-aligned tree `T` of depth
`≤ J`. -/
theorem exists_tree_empiricalTreeCosine_eq_proj {J : ℕ} {X : Fin n → Fin p → ℝ}
    {f : EmpiricalVec n} {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (hf : f ≠ 0) :
    ∃ T : AxisAlignedTree p, T.depth ≤ J ∧
      empiricalTreeCosine J X f A =
        empMetricNorm A (empMetricProj A (leafSubspace T X) f) / empMetricNorm A f := by
  let φ : TreeTemplate n p J → ℝ := fun B ↦
    empMetricNorm A (empMetricProj A (leafSubspace (B.toTree X) X) f) / empMetricNorm A f
  obtain ⟨B₀, _, hB₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty φ
  exact ⟨B₀.toTree X, B₀.toTree_depth_le X, (empiricalTreeCosine_eq_sup_proj hA hf).trans hB₀⟩

/-- Nonnegativity of `empiricalTreeCosine J X f A` for strictly positive `A` and nonzero `f`. -/
theorem empiricalTreeCosine_nonneg {J : ℕ} {X : Fin n → Fin p → ℝ}
    {f : EmpiricalVec n} {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (hf : f ≠ 0) :
    0 ≤ empiricalTreeCosine J X f A := by
  obtain ⟨T, _, hT⟩ := exists_tree_empiricalTreeCosine_eq_proj hA hf
  rw [hT]
  exact div_nonneg (empMetricNorm_nonneg A _) (empMetricNorm_nonneg A _)

/-- Upper bound `empiricalTreeCosine J X f A ≤ 1` for strictly positive `A` and nonzero `f`. -/
theorem empiricalTreeCosine_le_one {J : ℕ} {X : Fin n → Fin p → ℝ}
    {f : EmpiricalVec n} {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (hf : f ≠ 0) :
    empiricalTreeCosine J X f A ≤ 1 := by
  obtain ⟨T, _, hT⟩ := exists_tree_empiricalTreeCosine_eq_proj hA hf
  rw [hT]
  exact div_le_one_of_le₀ (empMetricNorm_empMetricProj_le hA (leafSubspace T X) f)
    (empMetricNorm_nonneg A _)

/-- Complementary squared-approximation identity
`Θ_J(X; f | A)² = 1 - inf_{g ∈ T_J(X)} ‖f - g‖_A² / ‖f‖_A²`. -/
theorem empiricalTreeCosine_sq_eq_one_sub_inf {J : ℕ} {X : Fin n → Fin p → ℝ}
    {f : EmpiricalVec n} {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (hf : f ≠ 0) :
    empiricalTreeCosine J X f A ^ 2 =
      1 - sInf
        ((fun g ↦ empMetricNorm A (f - g) ^ 2 / empMetricNorm A f ^ 2) '' treeClass J X) := by
  classical
  have hnf : 0 < empMetricNorm A f := (empMetricNorm_pos_iff hA).mpr hf
  have hnf2 : 0 < empMetricNorm A f ^ 2 := sq_pos_of_pos hnf
  let φ : TreeTemplate n p J → ℝ := fun B ↦
    empMetricNorm A (empMetricProj A (leafSubspace (B.toTree X) X) f) / empMetricNorm A f
  let M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty φ
  have hcos : empiricalTreeCosine J X f A = M := empiricalTreeCosine_eq_sup_proj hA hf
  let R : Set ℝ :=
    (fun g ↦ empMetricNorm A (f - g) ^ 2 / empMetricNorm A f ^ 2) '' treeClass J X
  have hRne : R.Nonempty := ⟨_, ⟨_, zero_mem_treeClass J X, rfl⟩⟩
  have hR_ge : ∀ r ∈ R, 1 - M ^ 2 ≤ r := by
    rintro _ ⟨g, hg, rfl⟩
    rw [mem_treeClass_iff_exists_leafSubspace] at hg
    rcases hg with ⟨T, hT, hgT⟩
    obtain ⟨B, hB⟩ := TreeTemplate.exists_template_leafSubspace_eq X T hT
    let V := leafSubspace (B.toTree X) X
    let pB := empMetricProj A V f
    have hgB : g ∈ V := by dsimp [V]; exact hB ▸ hgT
    have hmin : empMetricNorm A (f - pB) ^ 2 ≤ empMetricNorm A (f - g) ^ 2 := by
      rw [empMetricNorm_sub_sq_eq_proj_add hA V f hgB]
      exact le_add_of_nonneg_right (sq_nonneg (empMetricNorm A (pB - g)))
    have hpyth : empMetricNorm A (f - pB) ^ 2 = empMetricNorm A f ^ 2 - empMetricNorm A pB ^ 2 := by
      linarith [empMetricNorm_proj_sq_add_sub_sq hA V f]
    have hφB2 : (empMetricNorm A pB / empMetricNorm A f) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (empMetricNorm_nonneg A _) hnf.le)
        (Finset.le_sup' φ (Finset.mem_univ B)) 2
    calc
      1 - M ^ 2 ≤ 1 - (empMetricNorm A pB / empMetricNorm A f) ^ 2 := sub_le_sub_left hφB2 1
      _ = (empMetricNorm A f ^ 2 - empMetricNorm A pB ^ 2) / empMetricNorm A f ^ 2 := by
          field_simp [hnf.ne']
      _ = empMetricNorm A (f - pB) ^ 2 / empMetricNorm A f ^ 2 := by rw [hpyth]
      _ ≤ empMetricNorm A (f - g) ^ 2 / empMetricNorm A f ^ 2 :=
          div_le_div_of_nonneg_right hmin hnf2.le
  obtain ⟨B₀, _, hB₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty φ
  let V₀ := leafSubspace (B₀.toTree X) X
  let p₀ := empMetricProj A V₀ f
  have hp₀_mem : p₀ ∈ treeClass J X := by
    rw [mem_treeClass_iff_exists_leafSubspace]
    exact ⟨B₀.toTree X, B₀.toTree_depth_le X, mem_empMetricProj hA V₀ f⟩
  have hmem_one_sub : 1 - M ^ 2 ∈ R := by
    refine ⟨p₀, hp₀_mem, ?_⟩
    have hpyth : empMetricNorm A (f - p₀) ^ 2 = empMetricNorm A f ^ 2 - empMetricNorm A p₀ ^ 2 := by
      linarith [empMetricNorm_proj_sq_add_sub_sq hA V₀ f]
    dsimp only [M]
    rw [hpyth, hB₀]
    change (empMetricNorm A f ^ 2 - empMetricNorm A p₀ ^ 2) / empMetricNorm A f ^ 2 =
      1 - (empMetricNorm A p₀ / empMetricNorm A f) ^ 2
    field_simp [hnf.ne']
  have hinf : sInf R = 1 - M ^ 2 :=
    le_antisymm (csInf_le ⟨1 - M ^ 2, hR_ge⟩ hmem_one_sub) (le_csInf hRne hR_ge)
  rw [hcos, hinf]
  ring

/-- **Cosine-angle bridge (`app:fixed-sample-tree-geometry`)**: for any strictly positive operator
`H` on `EmpiricalVec n` and any gradient `g`, the general weak-learner cosine angle
`weakCosineAngle H (treeClass J X) g` coincides with the fixed-sample depth-`J` tree cosine
`empiricalTreeCosine J X (exactNewtonStep H g) H`. -/
theorem weakCosineAngle_treeClass_eq_empiricalTreeCosine {J : ℕ} {X : Fin n → Fin p → ℝ}
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    (g : EmpiricalVec n) :
    weakCosineAngle H (treeClass J X) g =
      empiricalTreeCosine J X (exactNewtonStep H g) H := by
  by_cases hg : g = 0
  · subst hg
    rw [weakCosineAngle_zero_grad, exactNewtonStep_zero, empiricalTreeCosine_zero_arg]
  · have hn : 0 < n := pos_of_ne_zero_empiricalVec hg
    have hdual_ne : hessianDualNorm H g ≠ 0 := (hessianDualNorm_eq_zero_iff hH g).not.mpr hg
    have hdual_pos : 0 < hessianDualNorm H g :=
      lt_of_le_of_ne (hessianDualNorm_nonneg H g) hdual_ne.symm
    have hN_norm : empMetricNorm H (exactNewtonStep H g) = hessianDualNorm H g := by
      rw [empMetricNorm_eq_hessianNorm, hessianNorm_exactNewtonStep hH g]
    have hne_tree : (treeClass J X \ {0}).Nonempty :=
      ⟨_, one_mem_treeClass_diff_zero hn J X⟩
    have hset :
        ((fun f ↦ empMetricInner H (exactNewtonStep H g) f /
            (empMetricNorm H (exactNewtonStep H g) * empMetricNorm H f)) ''
          (treeClass J X \ {0})) =
        ((fun r ↦ r / hessianDualNorm H g) ''
          (directionalImprovement H g '' (treeClass J X \ {0}))) := by
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨f, hf, rfl⟩
        refine ⟨directionalImprovement H g f, ⟨f, hf, rfl⟩, ?_⟩
        rw [directionalImprovement_def, ← hessianInner_exactNewtonStep_left hH g f,
          ← empMetricInner_eq_hessianInner, ← empMetricNorm_eq_hessianNorm, hN_norm, div_div,
          mul_comm (empMetricNorm H f) (hessianDualNorm H g)]
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        refine ⟨f, hf, ?_⟩
        rw [directionalImprovement_def, ← hessianInner_exactNewtonStep_left hH g f,
          ← empMetricInner_eq_hessianInner, ← empMetricNorm_eq_hessianNorm, hN_norm, div_div,
          mul_comm (empMetricNorm H f) (hessianDualNorm H g)]
    have hbdd : BddAbove (directionalImprovement H g '' (treeClass J X \ {0})) :=
      bddAbove_directionalImprovement_image hH (treeClass J X) g
    have himg_ne : (directionalImprovement H g '' (treeClass J X \ {0})).Nonempty :=
      hne_tree.image _
    have h_upper : ∀ y ∈ (fun r ↦ r / hessianDualNorm H g) ''
        (directionalImprovement H g '' (treeClass J X \ {0})),
        y ≤ sSup (directionalImprovement H g '' (treeClass J X \ {0})) /
          hessianDualNorm H g := by
      rintro _ ⟨r, hr, rfl⟩
      exact div_le_div_of_nonneg_right (le_csSup hbdd hr) hdual_pos.le
    have hsup_div :
        sSup ((fun r ↦ r / hessianDualNorm H g) ''
            (directionalImprovement H g '' (treeClass J X \ {0}))) =
          sSup (directionalImprovement H g '' (treeClass J X \ {0})) /
            hessianDualNorm H g := by
      refine le_antisymm (csSup_le (himg_ne.image _) h_upper) ?_
      rw [div_le_iff₀ hdual_pos]
      refine csSup_le himg_ne fun r hr ↦ (div_le_iff₀ hdual_pos).mp ?_
      exact le_csSup ⟨_, h_upper⟩ ⟨r, hr, rfl⟩
    rw [weakCosineAngle_def, ite_eq_right hdual_ne, maxDirectionalImprovement_def,
      empiricalTreeCosine_def, hset, hsup_div]

/-- Specialization of `weakCosineAngle_treeClass_eq_empiricalTreeCosine` to gradient
`g = -(H f)`: `weakCosineAngle H (treeClass J X) (-(H f)) = empiricalTreeCosine J X f H`. -/
theorem weakCosineAngle_treeClass_neg_hessian {J : ℕ} {X : Fin n → Fin p → ℝ}
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    (f : EmpiricalVec n) :
    weakCosineAngle H (treeClass J X) (-(H f)) = empiricalTreeCosine J X f H := by
  rw [weakCosineAngle_treeClass_eq_empiricalTreeCosine hH, exactNewtonStep_def, map_neg, neg_neg,
    inverse_H_apply hH]

end MetricTreeGeometry

/-! ### Deterministic empirical tree exactness and leaf-count obstruction -/

section DeterministicExactness

private lemma exists_notMem_finset_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset (Submodule ℝ E)) (hS : ∀ V ∈ S, V ≠ ⊤) :
    ∃ x : E, ∀ V ∈ S, x ∉ V := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert V S hVS ih =>
      have hV : V ≠ ⊤ := hS V (Finset.mem_insert_self V S)
      obtain ⟨x, hx⟩ := ih fun W hW ↦ hS W (Finset.mem_insert_of_mem hW)
      obtain ⟨y, hy⟩ : ∃ y : E, y ∉ V := by
        by_contra htop; push Not at htop; exact hV (eq_top_iff.mpr fun z _ ↦ htop z)
      let bad : Submodule ℝ E → Finset ℝ := fun W ↦
        if h : ∃ t : ℝ, x + t • y ∈ W then {h.choose} else ∅
      obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset ((insert V S).biUnion bad)
      refine ⟨x + t₀ • y, fun W hW hmem ↦ ?_⟩
      have hbad : ∃ t : ℝ, x + t • y ∈ W := ⟨t₀, hmem⟩
      have huniq : ∀ t₁ t₂ : ℝ, x + t₁ • y ∈ W → x + t₂ • y ∈ W → t₁ = t₂ := by
        intro t₁ t₂ h1 h2
        rcases Finset.mem_insert.mp hW with rfl | hWS
        · have hsub : (t₁ - t₂) • y ∈ W := by
            simpa [sub_smul, add_sub_add_left_eq_sub] using W.sub_mem h1 h2
          by_contra hne
          exact hy (by simpa [sub_ne_zero.mpr hne] using W.smul_mem (t₁ - t₂)⁻¹ hsub)
        · have hdiff : (t₂ - t₁) • x ∈ W := by
            have := W.sub_mem (W.smul_mem t₂ h1) (W.smul_mem t₁ h2)
            simpa [smul_add, smul_smul, sub_smul, mul_comm] using this
          by_contra hne
          exact hx W hWS
            (by simpa [sub_ne_zero.mpr (Ne.symm hne)] using W.smul_mem (t₂ - t₁)⁻¹ hdiff)
      have ht_eq : t₀ = hbad.choose := huniq t₀ hbad.choose hmem hbad.choose_spec
      exact ht₀ (Finset.mem_biUnion.mpr ⟨W, hW, by simp [bad, hbad, ht_eq]⟩)

/-- Leaf-count obstruction: whenever `2 ^ J < n`, there is an empirical vector not contained in
`leafSubspace T X` for any axis-aligned decision tree `T` of depth `≤ J`. -/
theorem exists_notMem_leafSubspace_of_two_pow_lt {n p J : ℕ} (X : Fin n → Fin p → ℝ)
    (hJ : 2 ^ J < n) :
    ∃ f : EmpiricalVec n, ∀ T : AxisAlignedTree p, T.depth ≤ J → f ∉ leafSubspace T X := by
  classical
  let S : Finset (Submodule ℝ (EmpiricalVec n)) :=
    Finset.univ.image (fun B : TreeTemplate n p J ↦ leafSubspace (B.toTree X) X)
  have hS : ∀ V ∈ S, V ≠ ⊤ := by
    intro V hV htop; rcases Finset.mem_image.mp hV with ⟨B, _, rfl⟩
    have h1 : Module.finrank ℝ (leafSubspace (B.toTree X) X) = n := by
      rw [htop, finrank_top, finrank_empiricalVec]
    have h2 : Module.finrank ℝ (leafSubspace (B.toTree X) X) ≤ 2 ^ J :=
      (finrank_leafSubspace_le_two_pow (B.toTree X) X).trans
        (Nat.pow_le_pow_right (by omega) (B.toTree_depth_le X))
    omega
  obtain ⟨f, hf⟩ := exists_notMem_finset_submodule S hS
  refine ⟨f, fun T hT hmem ↦ ?_⟩
  obtain ⟨B, hB⟩ := TreeTemplate.exists_template_leafSubspace_eq X T hT
  exact hf _ (Finset.mem_image_of_mem _ (Finset.mem_univ B)) (hB ▸ hmem)

/-- Non-universality of `treeClass J X` whenever `2 ^ J < n`. -/
theorem treeClass_ne_univ_of_two_pow_lt {n p J : ℕ} (X : Fin n → Fin p → ℝ)
    (hJ : 2 ^ J < n) : treeClass J X ≠ Set.univ := by
  obtain ⟨f, hf⟩ := exists_notMem_leafSubspace_of_two_pow_lt X hJ
  intro huniv
  have hmem : f ∈ treeClass J X := by rw [huniv]; trivial
  rw [mem_treeClass_iff_exists_leafSubspace] at hmem
  rcases hmem with ⟨T, hT, hg⟩; exact hf T hT hg

/-- Strict suboptimality (`Θ_J(X; f | A) < 1`) whenever `f ∉ treeClass J X` and `A` is strictly
positive. -/
theorem empiricalTreeCosine_lt_one_of_notMem_treeClass {n p J : ℕ} {X : Fin n → Fin p → ℝ}
    {f : EmpiricalVec n} {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (hf : f ∉ treeClass J X) :
    empiricalTreeCosine J X f A < 1 := by
  have hf0 : f ≠ 0 := fun h0 ↦ hf (h0 ▸ zero_mem_treeClass J X)
  refine lt_of_le_of_ne (empiricalTreeCosine_le_one hA hf0) fun h1 ↦ hf ?_
  obtain ⟨T, hT, hcos⟩ := exists_tree_empiricalTreeCosine_eq_proj (J := J) (X := X) hA hf0
  rw [h1] at hcos
  have hnf : empMetricNorm A f ≠ 0 := ((empMetricNorm_pos_iff hA).mpr hf0).ne'
  have hnorm_proj : empMetricNorm A (empMetricProj A (leafSubspace T X) f) = empMetricNorm A f :=
    (div_eq_one_iff_eq hnf).mp hcos.symm
  have hpyth := empMetricNorm_proj_sq_add_sub_sq hA (leafSubspace T X) f
  have hsub_sq : empMetricNorm A (f - empMetricProj A (leafSubspace T X) f) ^ 2 = 0 := by
    rw [hnorm_proj] at hpyth; linarith
  have hsub_zero : empMetricNorm A (f - empMetricProj A (leafSubspace T X) f) = 0 :=
    sq_eq_zero_iff.mp hsub_sq
  have hdiff : f - empMetricProj A (leafSubspace T X) f = 0 := by
    by_contra hne
    exact ((empMetricNorm_pos_iff hA).mpr hne).ne' hsub_zero
  have hfeq : f = empMetricProj A (leafSubspace T X) f := sub_eq_zero.mp hdiff
  rw [mem_treeClass_iff_exists_leafSubspace]
  exact ⟨T, hT, hfeq ▸ mem_empMetricProj hA (leafSubspace T X) f⟩

/-- **Leaf-count obstruction cosine bound (`prop:tree-finite-depth-exactness`, Part 1)**: whenever
`2 ^ J < n` and `A` is strictly positive, there exists a nonzero empirical vector
`f : EmpiricalVec n` satisfying `empiricalTreeCosine J X f A < 1`. -/
theorem exists_empiricalTreeCosine_lt_one_of_two_pow_lt {n p J : ℕ} (X : Fin n → Fin p → ℝ)
    (hJ : 2 ^ J < n) {A : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hA : IsStrictlyPositive A) :
    ∃ f : EmpiricalVec n, f ≠ 0 ∧ empiricalTreeCosine J X f A < 1 := by
  obtain ⟨f, hf⟩ := exists_notMem_leafSubspace_of_two_pow_lt X hJ
  have hnot : f ∉ treeClass J X := by
    rw [mem_treeClass_iff_exists_leafSubspace]
    rintro ⟨T, hT, hg⟩
    exact hf T hT hg
  exact ⟨f, fun h0 ↦ hnot (h0 ▸ zero_mem_treeClass J X),
    empiricalTreeCosine_lt_one_of_notMem_treeClass hA hnot⟩

private lemma exists_separating_tree_finset {n p : ℕ} {X : Fin n → Fin p → ℝ}
    (hx : Function.Injective X) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      ∃ T : AxisAlignedTree p, T.depth ≤ S.card - 1 ∧
        ∀ i ∈ S, ∀ j ∈ S, T.leafPath (X i) = T.leafPath (X j) → i = j := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard
    by_cases hk : k ≤ 1
    · exact ⟨.leaf 0, by simp, fun i hi j hj _ ↦ Finset.card_le_one.mp (hcard ▸ hk) i hi j hj⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      obtain ⟨c, hc⟩ := Function.ne_iff.mp (hx.ne hab)
      obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ S, ∃ v ∈ S, X u c < X v c := by
        rcases lt_or_gt_of_ne hc with hlt | hgt
        · exact ⟨a, ha, b, hb, hlt⟩
        · exact ⟨b, hb, a, ha, hgt⟩
      let S₁ : Finset (Fin n) := S.filter (fun i ↦ X i c ≤ X u c)
      let S₂ : Finset (Fin n) := S.filter (fun i ↦ ¬ X i c ≤ X u c)
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
      have hunion : S₁ ∪ S₂ = S := by
        ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
      have hsum : S₁.card + S₂.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hc₁_pos : 0 < S₁.card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, le_rfl⟩⟩
      have hc₂_pos : 0 < S₂.card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv.not_ge⟩⟩
      obtain ⟨T₁, hT₁d, hT₁sep⟩ := ih S₁.card (by omega) S₁ rfl
      obtain ⟨T₂, hT₂d, hT₂sep⟩ := ih S₂.card (by omega) S₂ rfl
      refine ⟨.split c (X u c) T₁ T₂, by simp only [AxisAlignedTree.depth_split]; omega, ?_⟩
      intro i hi j hj hpath; simp only [AxisAlignedTree.leafPath_split] at hpath
      by_cases hic : X i c ≤ X u c <;> by_cases hjc : X j c ≤ X u c
      · simp only [hic, hjc, ↓reduceIte, List.cons.injEq, true_and] at hpath
        exact hT₁sep i (Finset.mem_filter.mpr ⟨hi, hic⟩) j (Finset.mem_filter.mpr ⟨hj, hjc⟩) hpath
      · simp [hic, hjc] at hpath
      · simp [hic, hjc] at hpath
      · simp only [hic, hjc, ↓reduceIte, List.cons.injEq, true_and] at hpath
        exact hT₂sep i (Finset.mem_filter.mpr ⟨hi, hic⟩) j (Finset.mem_filter.mpr ⟨hj, hjc⟩) hpath

/-- Separation of an injective `n`-point sample by an axis-aligned tree of depth at most `n - 1`.
-/
theorem exists_separating_tree_of_injective {n p : ℕ} {X : Fin n → Fin p → ℝ}
    (hx : Function.Injective X) :
    ∃ T : AxisAlignedTree p, T.depth ≤ n - 1 ∧
      ∀ i j : Fin n, T.leafPath (X i) = T.leafPath (X j) → i = j := by
  obtain ⟨T, hTd, hTsep⟩ := exists_separating_tree_finset hx n Finset.univ (by simp)
  exact ⟨T, by simpa using hTd, fun i j hij ↦ hTsep i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩

/-- Exact representation converse: when `n - 1 ≤ J` and the sample points `X` are pairwise
distinct, every empirical vector belongs to `treeClass J X`. -/
theorem mem_treeClass_of_le_depth_of_injective {n p J : ℕ} {X : Fin n → Fin p → ℝ}
    (hx : Function.Injective X) (hJ : n - 1 ≤ J) (f : EmpiricalVec n) : f ∈ treeClass J X := by
  obtain ⟨T, hTd, hTsep⟩ := exists_separating_tree_of_injective hx
  rw [mem_treeClass_iff_exists_leafSubspace]
  exact ⟨T, hTd.trans hJ, mem_leafSubspace.mpr (fun i j hij ↦ congrArg f.ofFun (hTsep i j hij))⟩

/-- Universality `treeClass J X = Set.univ` when `n - 1 ≤ J` and `X` is injective. -/
theorem treeClass_eq_univ_of_le_depth_of_injective {n p J : ℕ} {X : Fin n → Fin p → ℝ}
    (hx : Function.Injective X) (hJ : n - 1 ≤ J) : treeClass J X = Set.univ :=
  Set.eq_univ_iff_forall.mpr (mem_treeClass_of_le_depth_of_injective hx hJ)

/-- Exact cosine attainment: when `n - 1 ≤ J` and `X` is injective,
`empiricalTreeCosine J X f A = 1` for every strictly positive `A` and `f ≠ 0`. -/
theorem empiricalTreeCosine_eq_one_of_le_depth {n p J : ℕ} {X : Fin n → Fin p → ℝ}
    (hx : Function.Injective X) (hJ : n - 1 ≤ J) {f : EmpiricalVec n}
    {A : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hA : IsStrictlyPositive A) (hf : f ≠ 0) :
    empiricalTreeCosine J X f A = 1 := by
  refine le_antisymm (empiricalTreeCosine_le_one hA hf) ?_
  have hnf : 0 < empMetricNorm A f := (empMetricNorm_pos_iff hA).mpr hf
  have hf_mem : f ∈ treeClass J X \ {0} :=
    ⟨mem_treeClass_of_le_depth_of_injective hx hJ f, hf⟩
  have hbdd : BddAbove
      ((fun g ↦ empMetricInner A f g / (empMetricNorm A f * empMetricNorm A g)) ''
        (treeClass J X \ {0})) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨g, ⟨_, hg0⟩, rfl⟩
    exact div_le_one_of_le₀ (empMetricInner_le hA f g)
      (mul_pos hnf ((empMetricNorm_pos_iff hA).mpr hg0)).le
  refine (le_of_eq ?_).trans (le_csSup hbdd ⟨f, hf_mem, rfl⟩)
  dsimp only
  rw [← empMetricNorm_sq hA f, pow_two, div_self (mul_pos hnf hnf).ne']

end DeterministicExactness

/-! ### Parity obstruction on the Boolean hypercube -/

section ParityObstruction

/-- Canonical enumeration of the Boolean hypercube `{0, 1} ^ d` via binary bits of `i < 2 ^ d`. -/
def cubePoints (d : ℕ) (i : Fin (2 ^ d)) (k : Fin d) : ℝ :=
  if (i : ℕ).testBit k then 1 else 0

/-- Every coordinate of `cubePoints d` lies in `{0, 1}`. -/
theorem cubePoints_mem_zero_one (d : ℕ) (i : Fin (2 ^ d)) (k : Fin d) :
    cubePoints d i k = 0 ∨ cubePoints d i k = 1 := by
  dsimp [cubePoints]; split_ifs <;> simp

/-- Distinctness of the `2 ^ d` vertices `cubePoints d`. -/
theorem injective_cubePoints (d : ℕ) : Function.Injective (cubePoints d) := by
  intro i j hij
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · have hcoord := congrFun hij ⟨k, hk⟩
    dsimp [cubePoints] at hcoord
    cases hi : (i : ℕ).testBit k <;> cases hj : (j : ℕ).testBit k <;> simp_all
  · have hge : d ≤ k := Nat.le_of_not_lt hk
    have hi_lt : (i : ℕ) < 2 ^ k := i.isLt.trans_le (Nat.pow_le_pow_right (by omega) hge)
    have hj_lt : (j : ℕ) < 2 ^ k := j.isLt.trans_le (Nat.pow_le_pow_right (by omega) hge)
    rw [Nat.testBit_lt_two_pow hi_lt, Nat.testBit_lt_two_pow hj_lt]

/-- Parity function $f(x) = (-1)^{x_1 + \cdots + x_d}$ on `cubePoints d`. -/
def parityVec (d : ℕ) : EmpiricalVec (2 ^ d) :=
  ⟨fun i ↦ (-1 : ℝ) ^ (∑ k : Fin d, if (i : ℕ).testBit k then (1 : ℕ) else 0)⟩

/-- Coordinate formula for `parityVec d` in terms of `cubePoints d`. -/
theorem parityVec_ofFun (d : ℕ) (i : Fin (2 ^ d)) :
    (parityVec d).ofFun i =
      (-1 : ℝ) ^ (∑ k : Fin d, if cubePoints d i k = 1 then (1 : ℕ) else 0) := by
  dsimp [parityVec, cubePoints]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hbit : (i : ℕ).testBit k <;> simp [hbit]

/-- `parityVec d` is nonzero for every `d : ℕ`. -/
theorem parityVec_ne_zero (d : ℕ) : parityVec d ≠ 0 := by
  intro h0
  have hz := congrArg (fun u : EmpiricalVec (2 ^ d) ↦ u.ofFun ⟨0, Nat.two_pow_pos d⟩) h0
  simp [parityVec] at hz

private def flipCubeBit (d : ℕ) (k₀ : Fin d) (i : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨(i : ℕ) ^^^ (2 ^ (k₀ : ℕ)),
    Nat.xor_lt_two_pow i.isLt (Nat.pow_lt_pow_right (by omega) k₀.isLt)⟩

private lemma flipCubeBit_involutive (d : ℕ) (k₀ : Fin d) (i : Fin (2 ^ d)) :
    flipCubeBit d k₀ (flipCubeBit d k₀ i) = i := by
  ext; simp [flipCubeBit, Nat.xor_assoc]

private lemma cubePoints_flipCubeBit_of_ne {d : ℕ} {k₀ k : Fin d} (hk : k ≠ k₀)
    (i : Fin (2 ^ d)) :
    cubePoints d (flipCubeBit d k₀ i) k = cubePoints d i k := by
  have hkval : (k₀ : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
  simp [cubePoints, flipCubeBit, Nat.testBit_xor, Nat.testBit_two_pow_of_ne hkval]

private lemma parityVec_flipCubeBit (d : ℕ) (k₀ : Fin d) (i : Fin (2 ^ d)) :
    (parityVec d).ofFun (flipCubeBit d k₀ i) = -(parityVec d).ofFun i := by
  have hprod : ∀ j : Fin (2 ^ d),
      (parityVec d).ofFun j =
        ∏ k : Fin d, (-1 : ℝ) ^ (if (j : ℕ).testBit k then (1 : ℕ) else 0) := by
    intro j; dsimp [parityVec]; rw [← Finset.prod_pow_eq_pow_sum]
  rw [hprod (flipCubeBit d k₀ i), hprod i, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
  have hrest :
      ∏ k ∈ Finset.univ.erase k₀,
          (-1 : ℝ) ^ (if (flipCubeBit d k₀ i : ℕ).testBit k then (1 : ℕ) else 0) =
        ∏ k ∈ Finset.univ.erase k₀,
          (-1 : ℝ) ^ (if (i : ℕ).testBit k then (1 : ℕ) else 0) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkne : (k₀ : ℕ) ≠ (k : ℕ) := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h.symm)
    simp [flipCubeBit, Nat.testBit_xor, Nat.testBit_two_pow_of_ne hkne]
  have hflipbit : (flipCubeBit d k₀ i : ℕ).testBit k₀ = !((i : ℕ).testBit k₀) := by
    simp [flipCubeBit, Nat.testBit_xor]
  rw [hrest, hflipbit]
  cases (i : ℕ).testBit k₀ <;> simp

private def coordsOnPath {p : ℕ} : AxisAlignedTree p → List Bool → Finset (Fin p)
  | .leaf _, _ => ∅
  | .split _ _ _ _, [] => ∅
  | .split c _ left _, false :: path => insert c (coordsOnPath left path)
  | .split c _ _ right, true :: path => insert c (coordsOnPath right path)

private noncomputable def pathCoords {p : ℕ} (T : AxisAlignedTree p) (x : Fin p → ℝ) :
    Finset (Fin p) :=
  match T with
  | .leaf _ => ∅
  | .split c t left right =>
      insert c (if x c ≤ t then pathCoords left x else pathCoords right x)

private lemma coordsOnPath_leafPath {p : ℕ} (T : AxisAlignedTree p) (x : Fin p → ℝ) :
    coordsOnPath T (T.leafPath x) = pathCoords T x := by
  induction T with
  | leaf _ => rfl
  | split c t left right ihl ihr =>
      simp only [AxisAlignedTree.leafPath_split, pathCoords]
      split_ifs
      · simp [coordsOnPath, ihl]
      · simp [coordsOnPath, ihr]

private lemma card_coordsOnPath_le_depth {p : ℕ} (T : AxisAlignedTree p) (path : List Bool) :
    (coordsOnPath T path).card ≤ T.depth := by
  induction T generalizing path with
  | leaf _ => simp [coordsOnPath]
  | split c t left right ihl ihr =>
      cases path with
      | nil => simp [coordsOnPath]
      | cons b path' =>
          cases b
          · simp only [coordsOnPath, AxisAlignedTree.depth_split]
            exact (Finset.card_insert_le _ _).trans (by have := ihl path'; omega)
          · simp only [coordsOnPath, AxisAlignedTree.depth_split]
            exact (Finset.card_insert_le _ _).trans (by have := ihr path'; omega)

private lemma leafPath_eq_of_eq_on_pathCoords {p : ℕ} (T : AxisAlignedTree p) {x y : Fin p → ℝ}
    (h : ∀ k ∈ pathCoords T x, y k = x k) :
    T.leafPath y = T.leafPath x := by
  induction T with
  | leaf _ => simp
  | split c t left right ihl ihr =>
      have hc : y c = x c := h c (by simp [pathCoords])
      simp only [AxisAlignedTree.leafPath_split, hc]
      split_ifs with hxc
      · congr 1; exact ihl fun k hk ↦ h k (by simp [pathCoords, hxc, hk])
      · congr 1; exact ihr fun k hk ↦ h k (by simp [pathCoords, hxc, hk])

/-- Orthogonality of `parityVec d` to every depth-`≤ d - 1` leaf subspace on the hypercube. -/
theorem inner_parityVec_eq_zero_of_mem_leafSubspace {d : ℕ} (hd : 1 ≤ d)
    {T : AxisAlignedTree d} (hT : T.depth ≤ d - 1) {g : EmpiricalVec (2 ^ d)}
    (hg : g ∈ leafSubspace T (cubePoints d)) :
    ⟪parityVec d, g⟫_ℝ = 0 := by
  classical
  rw [inner_eq]
  suffices hsum : ∑ i : Fin (2 ^ d), (parityVec d).ofFun i * g.ofFun i = 0 by
    rw [hsum, mul_zero]
  let pathOf : Fin (2 ^ d) → List Bool := fun i ↦ T.leafPath (cubePoints d i)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image pathOf)
    (fun i _ ↦ Finset.mem_image_of_mem pathOf (Finset.mem_univ i))]
  refine Finset.sum_eq_zero fun path hpath ↦ ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hpath
  let F := Finset.univ.filter (fun j : Fin (2 ^ d) ↦ pathOf j = path)
  have hconst : ∀ i ∈ F, g.ofFun i = g.ofFun i₀ := fun i hi ↦
    mem_leafSubspace.mp hg i i₀ ((Finset.mem_filter.mp hi).2.trans hi₀.symm)
  have hfactor : ∑ i ∈ F, (parityVec d).ofFun i * g.ofFun i =
      (∑ i ∈ F, (parityVec d).ofFun i) * g.ofFun i₀ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hconst i hi]
  rw [hfactor]
  have hcard : (coordsOnPath T path).card < d :=
    (card_coordsOnPath_le_depth T path).trans_lt (lt_of_le_of_lt hT (by omega))
  have hne : coordsOnPath T path ≠ Finset.univ := fun heq ↦ by
    have := congrArg Finset.card heq
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin d, k₀ ∉ coordsOnPath T path := by
    by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
  have hF_flip : ∀ i ∈ F, flipCubeBit d k₀ i ∈ F := by
    intro i hi
    have hπi : pathOf i = path := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hπi]; dsimp [pathOf]
    refine leafPath_eq_of_eq_on_pathCoords T fun k hk ↦ ?_
    have hkne : k ≠ k₀ := fun heq ↦ hk₀ (by
      have hπi' : T.leafPath (cubePoints d i) = path := hπi
      rw [heq] at hk; rw [← coordsOnPath_leafPath, hπi'] at hk; exact hk)
    exact cubePoints_flipCubeBit_of_ne hkne i
  have hsum_flip : ∑ i ∈ F, (parityVec d).ofFun i = - ∑ i ∈ F, (parityVec d).ofFun i := by
    have hbij : ∑ i ∈ F, (parityVec d).ofFun i =
        ∑ i ∈ F, (parityVec d).ofFun (flipCubeBit d k₀ i) := by
      refine Finset.sum_bij (fun i _ ↦ flipCubeBit d k₀ i) hF_flip ?_ ?_ ?_
      · intro a _ b _ hab; simpa [flipCubeBit_involutive] using congrArg (flipCubeBit d k₀) hab
      · exact fun b hb ↦ ⟨flipCubeBit d k₀ b, hF_flip b hb, flipCubeBit_involutive d k₀ b⟩
      · exact fun i _ ↦ by rw [flipCubeBit_involutive]
    conv_lhs => rw [hbij]
    simp_rw [parityVec_flipCubeBit, Finset.sum_neg_distrib]
  have hpar0 : ∑ i ∈ F, (parityVec d).ofFun i = 0 := by linarith
  rw [hpar0, zero_mul]

/-- Parity obstruction: on the Boolean hypercube `{0, 1}^d` with `d ≥ 1`, the parity function
has zero Euclidean tree cosine at depth `J = d - 1`. -/
theorem empiricalTreeCosineId_parityVec_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    empiricalTreeCosineId (d - 1) (cubePoints d) (parityVec d) = 0 := by
  rw [empiricalTreeCosineId_def, empiricalTreeCosine_def]
  have hn : 0 < 2 ^ d := Nat.two_pow_pos d
  let S : Set ℝ :=
    (fun g ↦ empMetricInner (1 : EmpiricalVec (2 ^ d) →L[ℝ] EmpiricalVec (2 ^ d))
        (parityVec d) g /
        (empMetricNorm 1 (parityVec d) * empMetricNorm 1 g)) ''
      (treeClass (d - 1) (cubePoints d) \ {0})
  have hS_eq_zero : ∀ r ∈ S, r = 0 := by
    rintro _ ⟨g, ⟨hg, _⟩, rfl⟩
    rw [mem_treeClass_iff_exists_leafSubspace] at hg
    rcases hg with ⟨T, hT, hgT⟩
    have h0 : ⟪parityVec d, g⟫_ℝ = 0 := inner_parityVec_eq_zero_of_mem_leafSubspace hd hT hgT
    simp [empMetricInner_def, h0]
  have hSne : S.Nonempty := ⟨_, ⟨_, one_mem_treeClass_diff_zero hn (d - 1) (cubePoints d), rfl⟩⟩
  have h0_mem : (0 : ℝ) ∈ S := by
    obtain ⟨r, hr⟩ := hSne; simpa [hS_eq_zero r hr] using hr
  exact le_antisymm (csSup_le hSne fun r hr ↦ (hS_eq_zero r hr).le)
    (le_csSup ⟨0, fun r hr ↦ (hS_eq_zero r hr).le⟩ h0_mem)

end ParityObstruction

end Papers.arxiv_2610_33516
