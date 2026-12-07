module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Paweł Maczuga,
   Askold Vilkha, Carlos Uriarte, Maciej Paszyński, "Collocation-based Robust Variational
   Physics-Informed Neural Networks (CRVPINN)", arXiv:2401.02300 (v1),
   https://arxiv.org/abs/2401.02300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Tactic

/-!
# Discrete Grid, Function Spaces, and Finite-Difference Operators

This module formalizes Section 2 (eqs. (1)–(10)) of *Collocation-based Robust Variational
Physics-Informed Neural Networks (CRVPINN)* (`arXiv:2401.02300v1`):
- the uniform `(N + 1) × (N + 1)` collocation grid on `[0, 1]^2` with mesh size `h = 1 / N`;
- `Dh N`, instantiated on `NumericalAnalysis.DiscreteL2Space`, with weighted inner product
  `(u, v)_h = h^2 ∑_{p ∈ Ω_h} u(p) v(p)`;
- Kronecker delta functions `delta` and normalized orthonormal deltas `deltaNorm`;
- forward and backward finite-difference gradient operators `nablaXPos`, `nablaYPos`,
  `nablaXNeg`, `nablaYNeg`, and the discrete gradient inner product `gradInner`;
- the homogeneous Dirichlet subspace `D0h N`, equipped with its canonical Hilbert space structure
  induced by `gradInner`, interior delta basis `deltaInterior`, and `finrank ℝ (D0h N) = (N - 1)^2`.
-/

namespace Papers.arxiv_2401_02300

open scoped BigOperators InnerProductSpace

public section

/-- Grid index type for the `(N + 1) × (N + 1)` uniform collocation mesh on `[0, 1]^2`. -/
abbrev GridPt (N : ℕ) : Type := Fin (N + 1) × Fin (N + 1)

/-- Interior grid index type `{1, ..., N - 1}^2`, modeled as `Fin (N - 1) × Fin (N - 1)`. -/
abbrev InteriorPt (N : ℕ) : Type := Fin (N - 1) × Fin (N - 1)

/-- Uniform grid spacing `h = 1 / N`. -/
noncomputable def stepSize (N : ℕ) : ℝ := (1 : ℝ) / (N : ℝ)

theorem stepSize_def (N : ℕ) : stepSize N = (1 : ℝ) / (N : ℝ) := by rfl

lemma stepSize_pos (N : ℕ) [NeZero N] : 0 < stepSize N := by
  rw [stepSize_def]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  positivity

lemma stepSize_ne_zero (N : ℕ) [NeZero N] : stepSize N ≠ 0 :=
  (stepSize_pos N).ne'

lemma stepSize_sq_pos (N : ℕ) [NeZero N] : 0 < stepSize N ^ 2 :=
  sq_pos_of_pos (stepSize_pos N)

lemma stepSize_mul_cast (N : ℕ) [NeZero N] : stepSize N * (N : ℝ) = 1 := by
  rw [stepSize_def, one_div_mul_cancel]
  exact Nat.cast_ne_zero.mpr (NeZero.ne N)

/-- Physical coordinates `(i * h, j * h) ∈ [0, 1]^2` of a grid point `(i, j)`. -/
noncomputable def gridCoord (N : ℕ) (p : GridPt N) : ℝ × ℝ :=
  ((p.1.1 : ℝ) * stepSize N, (p.2.1 : ℝ) * stepSize N)

theorem gridCoord_def (N : ℕ) (p : GridPt N) :
    gridCoord N p = ((p.1.1 : ℝ) * stepSize N, (p.2.1 : ℝ) * stepSize N) := by rfl

lemma gridCoord_mem_unitSquare {N : ℕ} [NeZero N] (p : GridPt N) :
    (gridCoord N p).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (gridCoord N p).2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < stepSize N := stepSize_pos N
  have hi : (p.1.1 : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp p.1.2
  have hj : (p.2.1 : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp p.2.2
  refine ⟨⟨mul_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩,
    ⟨mul_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩⟩
  · calc (p.1.1 : ℝ) * stepSize N ≤ (N : ℝ) * stepSize N :=
          mul_le_mul_of_nonneg_right hi hpos.le
      _ = 1 := stepSize_mul_cast N ▸ mul_comm (N : ℝ) (stepSize N)
  · calc (p.2.1 : ℝ) * stepSize N ≤ (N : ℝ) * stepSize N :=
          mul_le_mul_of_nonneg_right hj hpos.le
      _ = 1 := stepSize_mul_cast N ▸ mul_comm (N : ℝ) (stepSize N)

/-- Discrepancy witness for eq. (1): the `(0, 0)` grid point lies on
`∂([0, 1]^2)`, hence outside the open square `(0, 1)^2`. -/
theorem boundary_gridCoord_not_mem_openSquare (N : ℕ) :
    (gridCoord N (0, 0)).1 ∉ Set.Ioo (0 : ℝ) 1 := by
  simp [gridCoord_def]

/-- Predicate characterizing interior collocation indices `0 < i < N` and `0 < j < N`. -/
def isInteriorIdx (N : ℕ) (p : GridPt N) : Prop :=
  0 < p.1.1 ∧ p.1.1 < N ∧ 0 < p.2.1 ∧ p.2.1 < N

lemma isInteriorIdx_iff (N : ℕ) (p : GridPt N) :
    isInteriorIdx N p ↔ 0 < p.1.1 ∧ p.1.1 < N ∧ 0 < p.2.1 ∧ p.2.1 < N := by rfl

instance instDecidablePredIsInteriorIdx (N : ℕ) : DecidablePred (isInteriorIdx N) :=
  fun p ↦ decidable_of_iff (0 < p.1.1 ∧ p.1.1 < N ∧ 0 < p.2.1 ∧ p.2.1 < N)
    (isInteriorIdx_iff N p).symm

/-- Predicate characterizing boundary collocation indices `i = 0 ∨ i = N ∨ j = 0 ∨ j = N`. -/
def isBoundaryIdx (N : ℕ) (p : GridPt N) : Prop :=
  p.1.1 = 0 ∨ p.1.1 = N ∨ p.2.1 = 0 ∨ p.2.1 = N

lemma isBoundaryIdx_iff (N : ℕ) (p : GridPt N) :
    isBoundaryIdx N p ↔ p.1.1 = 0 ∨ p.1.1 = N ∨ p.2.1 = 0 ∨ p.2.1 = N := by rfl

instance instDecidablePredIsBoundaryIdx (N : ℕ) : DecidablePred (isBoundaryIdx N) :=
  fun p ↦ decidable_of_iff (p.1.1 = 0 ∨ p.1.1 = N ∨ p.2.1 = 0 ∨ p.2.1 = N)
    (isBoundaryIdx_iff N p).symm

lemma not_isInteriorIdx_iff_isBoundaryIdx {N : ℕ} (p : GridPt N) :
    ¬ isInteriorIdx N p ↔ isBoundaryIdx N p := by
  rw [isInteriorIdx_iff, isBoundaryIdx_iff]
  have hi : p.1.1 ≤ N := Nat.lt_succ_iff.mp p.1.2
  have hj : p.2.1 ≤ N := Nat.lt_succ_iff.mp p.2.2
  omega

/-- Embedding `InteriorPt N → GridPt N` sending `(i, j)` to `(i + 1, j + 1)`. -/
def interiorToGrid (N : ℕ) (q : InteriorPt N) : GridPt N :=
  (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1 + 1, by omega⟩)

@[simp]
lemma interiorToGrid_fst (N : ℕ) (q : InteriorPt N) :
    (interiorToGrid N q).1.1 = q.1.1 + 1 := by rfl

@[simp]
lemma interiorToGrid_snd (N : ℕ) (q : InteriorPt N) :
    (interiorToGrid N q).2.1 = q.2.1 + 1 := by rfl

lemma interiorToGrid_injective (N : ℕ) : Function.Injective (interiorToGrid N) := by
  intro a b hab
  have h1 : a.1.1 + 1 = b.1.1 + 1 := congrArg (fun p : GridPt N ↦ p.1.1) hab
  have h2 : a.2.1 + 1 = b.2.1 + 1 := congrArg (fun p : GridPt N ↦ p.2.1) hab
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

lemma isInteriorIdx_interiorToGrid (N : ℕ) (q : InteriorPt N) :
    isInteriorIdx N (interiorToGrid N q) := by
  have hq1 : q.1.1 < N - 1 := q.1.2
  have hq2 : q.2.1 < N - 1 := q.2.2
  rw [isInteriorIdx_iff]
  refine ⟨by simp, ?_, by simp, ?_⟩ <;> simp only [interiorToGrid_fst, interiorToGrid_snd] <;>
    omega

lemma exists_interiorToGrid_eq_of_isInteriorIdx {N : ℕ} {p : GridPt N}
    (hp : isInteriorIdx N p) : ∃ q : InteriorPt N, interiorToGrid N q = p := by
  rw [isInteriorIdx_iff] at hp
  refine ⟨(⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 - 1, by omega⟩), ?_⟩
  ext <;> simp only [interiorToGrid_fst, interiorToGrid_snd] <;> omega

/-- Discrete `L^2` grid function space `D_h` on `(N + 1) × (N + 1)` collocation points,
reusing `NumericalAnalysis.DiscreteL2Space` with mesh area weight `h^2`. -/
abbrev Dh (N : ℕ) : Type := NumericalAnalysis.DiscreteL2Space (GridPt N) (stepSize N ^ 2)

/-- Discrete `L^2_h` inner product `(u, v)_h = h^2 ∑_{p} u(p) v(p)` (eq. (3)). -/
noncomputable def l2Inner (N : ℕ) (u v : Dh N) : ℝ :=
  stepSize N ^ 2 * ∑ p : GridPt N, u p * v p

theorem l2Inner_def (N : ℕ) (u v : Dh N) :
    l2Inner N u v = stepSize N ^ 2 * ∑ p : GridPt N, u p * v p := by rfl

/-- Induced discrete `L^2_h` norm `‖u‖_h = √((u, u)_h)`. -/
noncomputable def l2Norm (N : ℕ) (u : Dh N) : ℝ :=
  Real.sqrt (l2Inner N u u)

theorem l2Norm_def (N : ℕ) (u : Dh N) : l2Norm N u = Real.sqrt (l2Inner N u u) := by rfl

lemma l2Inner_eq_inner (N : ℕ) [Fact (0 < stepSize N ^ 2)] (u v : Dh N) :
    l2Inner N u v = ⟪u, v⟫_ℝ := by
  rw [l2Inner_def, NumericalAnalysis.DiscreteL2Space.inner_eq_sum]

lemma l2Inner_self_nonneg (N : ℕ) (u : Dh N) : 0 ≤ l2Inner N u u := by
  rw [l2Inner_def]
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (u p))

lemma l2Norm_nonneg (N : ℕ) (u : Dh N) : 0 ≤ l2Norm N u :=
  Real.sqrt_nonneg _

lemma l2Norm_sq (N : ℕ) (u : Dh N) : l2Norm N u ^ 2 = l2Inner N u u :=
  Real.sq_sqrt (l2Inner_self_nonneg N u)

lemma l2Inner_comm (N : ℕ) (u v : Dh N) : l2Inner N u v = l2Inner N v u := by
  simp only [l2Inner_def]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

lemma l2Inner_add_left (N : ℕ) (u₁ u₂ v : Dh N) :
    l2Inner N (u₁ + u₂) v = l2Inner N u₁ v + l2Inner N u₂ v := by
  simp only [l2Inner_def, NumericalAnalysis.DiscreteL2Space.add_apply, add_mul,
    Finset.sum_add_distrib, mul_add]

lemma l2Inner_add_right (N : ℕ) (u v₁ v₂ : Dh N) :
    l2Inner N u (v₁ + v₂) = l2Inner N u v₁ + l2Inner N u v₂ := by
  rw [l2Inner_comm, l2Inner_add_left, l2Inner_comm N v₁ u, l2Inner_comm N v₂ u]

lemma l2Inner_sub_left (N : ℕ) (u₁ u₂ v : Dh N) :
    l2Inner N (u₁ - u₂) v = l2Inner N u₁ v - l2Inner N u₂ v := by
  simp only [l2Inner_def, NumericalAnalysis.DiscreteL2Space.sub_apply, sub_mul,
    Finset.sum_sub_distrib, mul_sub]

lemma l2Inner_sub_right (N : ℕ) (u v₁ v₂ : Dh N) :
    l2Inner N u (v₁ - v₂) = l2Inner N u v₁ - l2Inner N u v₂ := by
  rw [l2Inner_comm, l2Inner_sub_left, l2Inner_comm N v₁ u, l2Inner_comm N v₂ u]

lemma l2Inner_smul_left (N : ℕ) (c : ℝ) (u v : Dh N) :
    l2Inner N (c • u) v = c * l2Inner N u v := by
  simp only [l2Inner_def, NumericalAnalysis.DiscreteL2Space.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

lemma l2Inner_smul_right (N : ℕ) (c : ℝ) (u v : Dh N) :
    l2Inner N u (c • v) = c * l2Inner N u v := by
  rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]

@[simp]
lemma l2Inner_zero_left (N : ℕ) (v : Dh N) : l2Inner N 0 v = 0 := by
  simp [l2Inner_def]

@[simp]
lemma l2Inner_zero_right (N : ℕ) (u : Dh N) : l2Inner N u 0 = 0 := by
  simp [l2Inner_def]

@[simp]
lemma l2Norm_zero (N : ℕ) : l2Norm N 0 = 0 := by
  simp [l2Norm_def]

lemma l2Norm_smul (N : ℕ) (c : ℝ) (u : Dh N) :
    l2Norm N (c • u) = |c| * l2Norm N u := by
  rw [l2Norm_def, l2Inner_smul_left, l2Inner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, l2Norm_def]

/-- Cauchy-Schwarz inequality for `l2Inner` and `l2Norm`. -/
lemma abs_l2Inner_le (N : ℕ) (u v : Dh N) :
    |l2Inner N u v| ≤ l2Norm N u * l2Norm N v := by
  by_cases hN : N = 0
  · subst hN
    simp [l2Inner_def, l2Norm_def, stepSize_def]
  · have : NeZero N := ⟨hN⟩
    have : Fact (0 < stepSize N ^ 2) := ⟨stepSize_sq_pos N⟩
    rw [l2Inner_eq_inner, l2Norm_def, l2Norm_def, l2Inner_eq_inner, l2Inner_eq_inner,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)]
    exact abs_real_inner_le_norm u v

lemma l2Inner_le_mul_l2Norm (N : ℕ) (u v : Dh N) :
    l2Inner N u v ≤ l2Norm N u * l2Norm N v :=
  (le_abs_self _).trans (abs_l2Inner_le N u v)

lemma l2Norm_add_le (N : ℕ) (u v : Dh N) :
    l2Norm N (u + v) ≤ l2Norm N u + l2Norm N v := by
  rw [← sq_le_sq₀ (l2Norm_nonneg _ _) (add_nonneg (l2Norm_nonneg _ _) (l2Norm_nonneg _ _))]
  rw [l2Norm_sq, l2Inner_add_left, l2Inner_add_right, l2Inner_add_right, l2Inner_comm N v u]
  have hcs := l2Inner_le_mul_l2Norm N u v
  rw [add_sq, l2Norm_sq, l2Norm_sq]
  linarith

/-- Kronecker delta grid function `δ_{i,j}` in `Dh N` (eq. (5)). -/
def delta (N : ℕ) (p : GridPt N) : Dh N :=
  ⟨fun q ↦ if q = p then 1 else 0⟩

@[simp, grind =]
lemma delta_apply (N : ℕ) (p q : GridPt N) :
    delta N p q = if q = p then 1 else 0 := by rfl

/-- Pointwise expansion of any grid function in the Kronecker delta basis. -/
lemma eq_sum_smul_delta (N : ℕ) (u : Dh N) :
    u = ∑ p : GridPt N, u p • delta N p := by
  ext q
  change u q = (∑ p : GridPt N, u p • delta N p) q
  have hsum : ∀ s : Finset (GridPt N),
      (∑ p ∈ s, u p • delta N p) q = ∑ p ∈ s, (u p • delta N p) q := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum Finset.univ]
  simp [delta_apply]

lemma l2Inner_delta_left (N : ℕ) (p : GridPt N) (v : Dh N) :
    l2Inner N (delta N p) v = stepSize N ^ 2 * v p := by
  simp [l2Inner_def, delta_apply]

lemma l2Inner_delta_right (N : ℕ) (u : Dh N) (p : GridPt N) :
    l2Inner N u (delta N p) = stepSize N ^ 2 * u p := by
  rw [l2Inner_comm, l2Inner_delta_left]

lemma l2Inner_delta_delta (N : ℕ) (p q : GridPt N) :
    l2Inner N (delta N p) (delta N q) = if p = q then stepSize N ^ 2 else 0 := by
  rw [l2Inner_delta_left, delta_apply]
  by_cases hpq : p = q <;> simp [hpq]

/-- `L^2_h`-normalized Kronecker delta `δ̃_{i,j} = h⁻¹ δ_{i,j} = N δ_{i,j}` (which is genuinely
orthonormal for `(·, ·)_h` when `N ≥ 1`). -/
noncomputable def deltaNorm (N : ℕ) (p : GridPt N) : Dh N :=
  (N : ℝ) • delta N p

@[simp]
lemma deltaNorm_apply (N : ℕ) (p q : GridPt N) :
    deltaNorm N p q = if q = p then (N : ℝ) else 0 := by
  simp [deltaNorm, delta_apply]

lemma l2Inner_deltaNorm_deltaNorm (N : ℕ) [NeZero N] (p q : GridPt N) :
    l2Inner N (deltaNorm N p) (deltaNorm N q) = if p = q then 1 else 0 := by
  rw [deltaNorm, deltaNorm, l2Inner_smul_left, l2Inner_smul_right, l2Inner_delta_delta]
  split_ifs with hpq
  · have hmul : stepSize N * (N : ℝ) = 1 := stepSize_mul_cast N
    calc (N : ℝ) * ((N : ℝ) * stepSize N ^ 2) = (stepSize N * (N : ℝ)) ^ 2 := by ring
      _ = 1 := by rw [hmul, one_pow]
  · ring

/-- Discrepancy witness for line 224: for `N ≥ 2`, the unnormalized Kronecker deltas `delta N p`
have squared `L^2_h`-norm `h^2 = 1 / N^2 ≠ 1`, so they are orthogonal rather than orthonormal. -/
theorem delta_norm_sq_ne_one (N : ℕ) (hN : 2 ≤ N) (p : GridPt N) :
    l2Inner N (delta N p) (delta N p) ≠ 1 := by
  have : NeZero N := ⟨by omega⟩
  simp only [l2Inner_delta_delta, ↓reduceIte, stepSize_def]
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  intro heq
  have h1 : (1 : ℝ) / (N : ℝ) ^ 2 = 1 := by simpa [div_pow] using heq
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  rw [div_eq_iff hNpos.ne', one_mul] at h1
  nlinarith

/-- Forward finite difference in the `x`-direction `∇_{x+} u` (eq. (6)), padded by `0` at
`i = N` where `i + 1 > N`. -/
noncomputable def nablaXPos (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u := ⟨fun p ↦
    if h : p.1.1 < N then (u (⟨p.1.1 + 1, by omega⟩, p.2) - u p) / stepSize N else 0⟩
  map_add' u v := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.add_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.smul_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply, RingHom.id_apply]
    split_ifs <;> ring

/-- Forward finite difference in the `y`-direction `∇_{y+} u` (eq. (6)), padded by `0` at
`j = N` where `j + 1 > N`. -/
noncomputable def nablaYPos (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u := ⟨fun p ↦
    if h : p.2.1 < N then (u (p.1, ⟨p.2.1 + 1, by omega⟩) - u p) / stepSize N else 0⟩
  map_add' u v := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.add_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.smul_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply, RingHom.id_apply]
    split_ifs <;> ring

/-- Backward finite difference in the `x`-direction `∇_{x-} u` (eq. (7)), padded by `0` at
`i = 0` where `i - 1 < 0`. -/
noncomputable def nablaXNeg (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u := ⟨fun p ↦
    if h : 0 < p.1.1 then (u p - u (⟨p.1.1 - 1, by omega⟩, p.2)) / stepSize N else 0⟩
  map_add' u v := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.add_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.smul_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply, RingHom.id_apply]
    split_ifs <;> ring

/-- Backward finite difference in the `y`-direction `∇_{y-} u` (eq. (7)), padded by `0` at
`j = 0` where `j - 1 < 0`. -/
noncomputable def nablaYNeg (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u := ⟨fun p ↦
    if h : 0 < p.2.1 then (u p - u (p.1, ⟨p.2.1 - 1, by omega⟩)) / stepSize N else 0⟩
  map_add' u v := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.add_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.smul_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply, RingHom.id_apply]
    split_ifs <;> ring

lemma nablaXPos_apply (N : ℕ) (u : Dh N) (p : GridPt N) :
    nablaXPos N u p =
      if h : p.1.1 < N then (u (⟨p.1.1 + 1, by omega⟩, p.2) - u p) / stepSize N else 0 := by rfl

lemma nablaYPos_apply (N : ℕ) (u : Dh N) (p : GridPt N) :
    nablaYPos N u p =
      if h : p.2.1 < N then (u (p.1, ⟨p.2.1 + 1, by omega⟩) - u p) / stepSize N else 0 := by rfl

lemma nablaXNeg_apply (N : ℕ) (u : Dh N) (p : GridPt N) :
    nablaXNeg N u p =
      if h : 0 < p.1.1 then (u p - u (⟨p.1.1 - 1, by omega⟩, p.2)) / stepSize N else 0 := by rfl

lemma nablaYNeg_apply (N : ℕ) (u : Dh N) (p : GridPt N) :
    nablaYNeg N u p =
      if h : 0 < p.2.1 then (u p - u (p.1, ⟨p.2.1 - 1, by omega⟩)) / stepSize N else 0 := by rfl

lemma nablaXPos_eq_shift_nablaXNeg (N : ℕ) (u : Dh N) (i : Fin (N + 1)) (hi : i.1 < N)
    (j : Fin (N + 1)) :
    nablaXPos N u (i, j) = nablaXNeg N u (⟨i.1 + 1, by omega⟩, j) := by
  simp [nablaXPos_apply, nablaXNeg_apply, hi]

lemma nablaYPos_eq_shift_nablaYNeg (N : ℕ) (u : Dh N) (i j : Fin (N + 1)) (hj : j.1 < N) :
    nablaYPos N u (i, j) = nablaYNeg N u (i, ⟨j.1 + 1, by omega⟩) := by
  simp [nablaYPos_apply, nablaYNeg_apply, hj]

lemma l2Inner_nablaXPos_eq_nablaXNeg (N : ℕ) (u v : Dh N) :
    l2Inner N (nablaXPos N u) (nablaXPos N v) = l2Inner N (nablaXNeg N u) (nablaXNeg N v) := by
  simp only [l2Inner_def]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hL : ∑ i : Fin (N + 1), nablaXPos N u (i, j) * nablaXPos N v (i, j) =
      ∑ k : Fin N,
        ((u (k.succ, j) - u (k.castSucc, j)) / stepSize N) *
        ((v (k.succ, j) - v (k.castSucc, j)) / stepSize N) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : nablaXPos N u (Fin.last N, j) * nablaXPos N v (Fin.last N, j) = 0 := by
      simp [nablaXPos_apply]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.castSucc.1 < N := k.isLt
    simp only [nablaXPos_apply, hk, ↓reduceDIte]
    rfl
  have hR : ∑ i : Fin (N + 1), nablaXNeg N u (i, j) * nablaXNeg N v (i, j) =
      ∑ k : Fin N,
        ((u (k.succ, j) - u (k.castSucc, j)) / stepSize N) *
        ((v (k.succ, j) - v (k.castSucc, j)) / stepSize N) := by
    rw [Fin.sum_univ_succ]
    have hzero : nablaXNeg N u (0, j) * nablaXNeg N v (0, j) = 0 := by
      simp [nablaXNeg_apply]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : 0 < k.succ.1 := Nat.succ_pos _
    simp only [nablaXNeg_apply, hk, ↓reduceDIte]
    rfl
  rw [hL, hR]

lemma l2Inner_nablaYPos_eq_nablaYNeg (N : ℕ) (u v : Dh N) :
    l2Inner N (nablaYPos N u) (nablaYPos N v) = l2Inner N (nablaYNeg N u) (nablaYNeg N v) := by
  simp only [l2Inner_def]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hL : ∑ j : Fin (N + 1), nablaYPos N u (i, j) * nablaYPos N v (i, j) =
      ∑ k : Fin N,
        ((u (i, k.succ) - u (i, k.castSucc)) / stepSize N) *
        ((v (i, k.succ) - v (i, k.castSucc)) / stepSize N) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : nablaYPos N u (i, Fin.last N) * nablaYPos N v (i, Fin.last N) = 0 := by
      simp [nablaYPos_apply]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.castSucc.1 < N := k.isLt
    simp only [nablaYPos_apply, hk, ↓reduceDIte]
    rfl
  have hR : ∑ j : Fin (N + 1), nablaYNeg N u (i, j) * nablaYNeg N v (i, j) =
      ∑ k : Fin N,
        ((u (i, k.succ) - u (i, k.castSucc)) / stepSize N) *
        ((v (i, k.succ) - v (i, k.castSucc)) / stepSize N) := by
    rw [Fin.sum_univ_succ]
    have hzero : nablaYNeg N u (i, 0) * nablaYNeg N v (i, 0) = 0 := by
      simp [nablaYNeg_apply]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : 0 < k.succ.1 := Nat.succ_pos _
    simp only [nablaYNeg_apply, hk, ↓reduceDIte]
    rfl
  rw [hL, hR]

/-- Discrete `H^1_0` gradient inner product `(u, v)_{∇,h}` (eq. (8)). -/
noncomputable def gradInner (N : ℕ) (u v : Dh N) : ℝ :=
  l2Inner N (nablaXPos N u) (nablaXPos N v) + l2Inner N (nablaYPos N u) (nablaYPos N v)

theorem gradInner_def (N : ℕ) (u v : Dh N) :
    gradInner N u v =
      l2Inner N (nablaXPos N u) (nablaXPos N v) +
        l2Inner N (nablaYPos N u) (nablaYPos N v) := by rfl

/-- Equivalence of the forward and backward definitions of `(u, v)_{∇,h}` (eq. (8)). -/
theorem gradInner_eq_neg (N : ℕ) (u v : Dh N) :
    gradInner N u v =
      l2Inner N (nablaXNeg N u) (nablaXNeg N v) + l2Inner N (nablaYNeg N u) (nablaYNeg N v) := by
  rw [gradInner_def, l2Inner_nablaXPos_eq_nablaXNeg, l2Inner_nablaYPos_eq_nablaYNeg]

/-- Induced discrete gradient norm `‖u‖_{∇,h}` (eq. (9)). -/
noncomputable def gradNorm (N : ℕ) (u : Dh N) : ℝ :=
  Real.sqrt (gradInner N u u)

lemma gradNorm_def (N : ℕ) (u : Dh N) : gradNorm N u = Real.sqrt (gradInner N u u) := by rfl

lemma gradInner_comm (N : ℕ) (u v : Dh N) : gradInner N u v = gradInner N v u := by
  simp only [gradInner_def, l2Inner_comm]

lemma gradInner_self_nonneg (N : ℕ) (u : Dh N) : 0 ≤ gradInner N u u :=
  add_nonneg (l2Inner_self_nonneg _ _) (l2Inner_self_nonneg _ _)

lemma gradNorm_nonneg (N : ℕ) (u : Dh N) : 0 ≤ gradNorm N u :=
  Real.sqrt_nonneg _

lemma gradNorm_sq (N : ℕ) (u : Dh N) : gradNorm N u ^ 2 = gradInner N u u :=
  Real.sq_sqrt (gradInner_self_nonneg N u)

lemma gradInner_add_left (N : ℕ) (u₁ u₂ v : Dh N) :
    gradInner N (u₁ + u₂) v = gradInner N u₁ v + gradInner N u₂ v := by
  simp only [gradInner_def, map_add, l2Inner_add_left]
  ring

lemma gradInner_smul_left (N : ℕ) (c : ℝ) (u v : Dh N) :
    gradInner N (c • u) v = c * gradInner N u v := by
  simp only [gradInner_def, map_smul, l2Inner_smul_left]
  ring

/-- Submodule `D_{0,h}` of grid functions vanishing on the discrete boundary `∂Ω_h` (eq. (10)). -/
def d0hSubmodule (N : ℕ) : Submodule ℝ (Dh N) where
  carrier := {u : Dh N | ∀ p : GridPt N, isBoundaryIdx N p → u p = 0}
  zero_mem' p _ := rfl
  add_mem' hu hv p hp := by simp [hu p hp, hv p hp]
  smul_mem' c u hu p hp := by simp [hu p hp]

@[simp]
lemma mem_d0hSubmodule_iff {N : ℕ} {u : Dh N} :
    u ∈ d0hSubmodule N ↔ ∀ p : GridPt N, isBoundaryIdx N p → u p = 0 := by rfl

/-- Hilbert space `D_{0,h}` of homogeneous Dirichlet grid functions equipped with the discrete
gradient inner product `(·, ·)_{∇,h}` and norm `‖·‖_{∇,h}`. -/
structure D0h (N : ℕ) where
  /-- Underlying function in `Dh N`. -/
  toDh : Dh N
  /-- Homogeneous boundary vanishing condition on `∂Ω_h`. -/
  boundary_zero : toDh ∈ d0hSubmodule N

namespace D0h

section VectorSpace

variable {N : ℕ}

/-- Coercion from `D0h N` to `GridPt N → ℝ`. -/
noncomputable instance instFunLike : FunLike (D0h N) (GridPt N) ℝ where
  coe u p := u.toDh p
  coe_injective := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    have huv : u = v := NumericalAnalysis.DiscreteL2Space.ext (congrFun h)
    subst huv
    rfl

@[ext]
theorem ext {u v : D0h N} (h : ∀ p : GridPt N, u p = v p) : u = v :=
  DFunLike.ext u v h

@[simp, grind =]
theorem coe_toDh (u : D0h N) (p : GridPt N) : u.toDh p = u p := by rfl

lemma eq_zero_of_isBoundaryIdx (u : D0h N) {p : GridPt N} (hp : isBoundaryIdx N p) : u p = 0 :=
  (mem_d0hSubmodule_iff.mp u.boundary_zero) p hp

noncomputable instance instZero : Zero (D0h N) := ⟨⟨0, (d0hSubmodule N).zero_mem⟩⟩
noncomputable instance instAdd : Add (D0h N) :=
  ⟨fun u v ↦ ⟨u.toDh + v.toDh, (d0hSubmodule N).add_mem u.boundary_zero v.boundary_zero⟩⟩
noncomputable instance instNeg : Neg (D0h N) :=
  ⟨fun u ↦ ⟨-u.toDh, (d0hSubmodule N).neg_mem u.boundary_zero⟩⟩
noncomputable instance instSub : Sub (D0h N) :=
  ⟨fun u v ↦ ⟨u.toDh - v.toDh, (d0hSubmodule N).sub_mem u.boundary_zero v.boundary_zero⟩⟩
noncomputable instance instSMulNat : SMul ℕ (D0h N) :=
  ⟨fun n u ↦ ⟨n • u.toDh, (d0hSubmodule N).smul_of_tower_mem n u.boundary_zero⟩⟩
noncomputable instance instSMulInt : SMul ℤ (D0h N) :=
  ⟨fun n u ↦ ⟨n • u.toDh, (d0hSubmodule N).smul_of_tower_mem n u.boundary_zero⟩⟩
noncomputable instance instSMulReal : SMul ℝ (D0h N) :=
  ⟨fun r u ↦ ⟨r • u.toDh, (d0hSubmodule N).smul_mem r u.boundary_zero⟩⟩

@[simp, grind =]
theorem zero_apply (p : GridPt N) : (0 : D0h N) p = 0 := by rfl

@[simp, grind =]
theorem add_apply (u v : D0h N) (p : GridPt N) : (u + v) p = u p + v p := by rfl

@[simp, grind =]
theorem neg_apply (u : D0h N) (p : GridPt N) : (-u) p = -u p := by rfl

@[simp, grind =]
theorem sub_apply (u v : D0h N) (p : GridPt N) : (u - v) p = u p - v p := by rfl

@[simp, grind =]
theorem smul_apply (r : ℝ) (u : D0h N) (p : GridPt N) : (r • u) p = r * u p := by rfl

@[simp]
theorem toDh_zero : (0 : D0h N).toDh = 0 := by rfl

@[simp]
theorem toDh_add (u v : D0h N) : (u + v).toDh = u.toDh + v.toDh := by rfl

@[simp]
theorem toDh_neg (u : D0h N) : (-u).toDh = -u.toDh := by rfl

@[simp]
theorem toDh_sub (u v : D0h N) : (u - v).toDh = u.toDh - v.toDh := by rfl

@[simp]
theorem toDh_smul (r : ℝ) (u : D0h N) : (r • u).toDh = r • u.toDh := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (D0h N) :=
  Function.Injective.addCommGroup D0h.toDh
    (fun _ _ h ↦ ext fun p ↦ congrArg (fun f : Dh N ↦ f p) h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule : Module ℝ (D0h N) :=
  Function.Injective.module ℝ
    (AddMonoidHom.mk' D0h.toDh fun _ _ ↦ rfl)
    (fun _ _ h ↦ ext fun p ↦ congrArg (fun f : Dh N ↦ f p) h)
    (fun _ _ ↦ rfl)

/-- Canonical `ℝ`-linear inclusion `D0h N →ₗ[ℝ] Dh N`. -/
noncomputable def toDhLinear (N : ℕ) : D0h N →ₗ[ℝ] Dh N where
  toFun := D0h.toDh
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma toDhLinear_apply (u : D0h N) : toDhLinear N u = u.toDh := by rfl

/-- Coordinate map between `D0h N` and interior grid values `InteriorPt N → ℝ`. -/
noncomputable def toInteriorEquiv (N : ℕ) : D0h N ≃ₗ[ℝ] (InteriorPt N → ℝ) where
  toFun u q := u (interiorToGrid N q)
  invFun f :=
    ⟨⟨fun p ↦ if hp : isInteriorIdx N p then
      f (⟨p.1.1 - 1, by rw [isInteriorIdx_iff] at hp; omega⟩,
         ⟨p.2.1 - 1, by rw [isInteriorIdx_iff] at hp; omega⟩) else 0⟩, by
      rw [mem_d0hSubmodule_iff]
      intro p hp
      have hnot : ¬ isInteriorIdx N p := (not_isInteriorIdx_iff_isBoundaryIdx p).mpr hp
      simp [hnot]⟩
  left_inv u := by
    ext p
    change (if hp : isInteriorIdx N p then
      u (interiorToGrid N (⟨p.1.1 - 1, _⟩, ⟨p.2.1 - 1, _⟩)) else 0) = u p
    split_ifs with hp
    · rw [isInteriorIdx_iff] at hp
      congr 1
      ext <;> simp [interiorToGrid] <;> omega
    · exact (u.eq_zero_of_isBoundaryIdx ((not_isInteriorIdx_iff_isBoundaryIdx p).mp hp)).symm
  right_inv f := by
    ext q
    have hq : isInteriorIdx N (interiorToGrid N q) := isInteriorIdx_interiorToGrid N q
    change (if hp : isInteriorIdx N (interiorToGrid N q) then
      f (⟨(interiorToGrid N q).1.1 - 1, _⟩, ⟨(interiorToGrid N q).2.1 - 1, _⟩) else 0) = f q
    simp only [hq, ↓reduceDIte]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma toInteriorEquiv_apply (u : D0h N) (q : InteriorPt N) :
    toInteriorEquiv N u q = u (interiorToGrid N q) := by rfl

/-- Interior Kronecker delta `δ_{i,j}` viewed in `D0h N` for `(i, j) ∈ InteriorPt N`. -/
noncomputable def deltaInterior (N : ℕ) (q : InteriorPt N) : D0h N :=
  ⟨delta N (interiorToGrid N q), by
    rw [mem_d0hSubmodule_iff]
    intro p hp
    have hne : p ≠ interiorToGrid N q := by
      intro hpeq
      have hint := isInteriorIdx_interiorToGrid N q
      rw [← hpeq] at hint
      exact ((not_isInteriorIdx_iff_isBoundaryIdx p).mpr hp) hint
    simp [delta_apply, hne]⟩

@[simp]
lemma toDh_deltaInterior (N : ℕ) (q : InteriorPt N) :
    (deltaInterior N q).toDh = delta N (interiorToGrid N q) := by rfl

lemma deltaInterior_apply (N : ℕ) (q : InteriorPt N) (p : GridPt N) :
    deltaInterior N q p = if p = interiorToGrid N q then 1 else 0 := by rfl

lemma toInteriorEquiv_deltaInterior (N : ℕ) (q : InteriorPt N) :
    toInteriorEquiv N (deltaInterior N q) = Pi.single q 1 := by
  ext r
  rw [toInteriorEquiv_apply, deltaInterior_apply, Pi.single_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (interiorToGrid_injective N h1) h2
  · exact absurd (congrArg (interiorToGrid N) h3) h1
  · rfl

/-- Canonical interior delta basis `{δ_{i,j}}_{0 < i, j < N}` of `D0h N` (line 261). -/
noncomputable def deltaInteriorBasis (N : ℕ) : Module.Basis (InteriorPt N) ℝ (D0h N) :=
  (Pi.basisFun ℝ (InteriorPt N)).map (toInteriorEquiv N).symm

@[simp]
lemma deltaInteriorBasis_apply (N : ℕ) (q : InteriorPt N) :
    deltaInteriorBasis N q = deltaInterior N q := by
  apply (toInteriorEquiv N).injective
  simp [deltaInteriorBasis, toInteriorEquiv_deltaInterior]

lemma deltaInterior_linearIndependent (N : ℕ) : LinearIndependent ℝ (deltaInterior N) := by
  convert (deltaInteriorBasis N).linearIndependent using 1
  ext q
  rw [deltaInteriorBasis_apply]

/-- `L^2_h`-normalized interior Kronecker deltas `δ̃_{i,j} = N δ_{i,j}` in `D0h N`. -/
noncomputable def deltaNormInterior (N : ℕ) (q : InteriorPt N) : D0h N :=
  (N : ℝ) • deltaInterior N q

@[simp]
lemma toDh_deltaNormInterior (N : ℕ) (q : InteriorPt N) :
    (deltaNormInterior N q).toDh = deltaNorm N (interiorToGrid N q) := by rfl

/-- Normalized interior delta basis `{N δ_{i,j}}` of `D0h N`. -/
noncomputable def deltaNormInteriorBasis (N : ℕ) [NeZero N] :
    Module.Basis (InteriorPt N) ℝ (D0h N) :=
  (deltaInteriorBasis N).unitsSMul
    (fun _ ↦ Units.mk0 (N : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne N)))

@[simp]
lemma deltaNormInteriorBasis_apply (N : ℕ) [NeZero N] (q : InteriorPt N) :
    deltaNormInteriorBasis N q = deltaNormInterior N q := by
  simp [deltaNormInteriorBasis, deltaNormInterior, Module.Basis.unitsSMul_apply]

lemma deltaNormInterior_linearIndependent (N : ℕ) [NeZero N] :
    LinearIndependent ℝ (deltaNormInterior N) := by
  convert (deltaNormInteriorBasis N).linearIndependent using 1
  ext q
  rw [deltaNormInteriorBasis_apply]

noncomputable instance instFiniteDimensional : FiniteDimensional ℝ (D0h N) :=
  Module.Finite.equiv (toInteriorEquiv N).symm

end VectorSpace

section PositiveDefinite

lemma gradInner_self_eq_zero_iff {N : ℕ} [NeZero N] (u : D0h N) :
    gradInner N u.toDh u.toDh = 0 ↔ u = 0 := by
  constructor
  · intro hgrad
    have hxnonneg : 0 ≤ l2Inner N (nablaXPos N u.toDh) (nablaXPos N u.toDh) :=
      l2Inner_self_nonneg _ _
    have hynonneg : 0 ≤ l2Inner N (nablaYPos N u.toDh) (nablaYPos N u.toDh) :=
      l2Inner_self_nonneg _ _
    have hxzero : l2Inner N (nablaXPos N u.toDh) (nablaXPos N u.toDh) = 0 := by
      rw [gradInner_def] at hgrad
      linarith
    have hhpos : 0 < stepSize N ^ 2 := stepSize_sq_pos N
    rw [l2Inner_def, mul_eq_zero] at hxzero
    rcases hxzero with h0 | hsum
    · exact absurd h0 hhpos.ne'
    · have hpt : ∀ p : GridPt N, nablaXPos N u.toDh p * nablaXPos N u.toDh p = 0 := by
        intro p
        exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_self_nonneg _).mp hsum p
          (Finset.mem_univ p)
      have hdiff : ∀ (i : ℕ) (hi : i < N) (j : Fin (N + 1)),
          u (⟨i + 1, by omega⟩, j) = u (⟨i, by omega⟩, j) := by
        intro i hi j
        have hsq := mul_self_eq_zero.mp (hpt (⟨i, by omega⟩, j))
        simp only [nablaXPos_apply, hi, ↓reduceDIte, div_eq_zero_iff, stepSize_ne_zero N,
          or_false, coe_toDh] at hsq
        exact sub_eq_zero.mp hsq
      ext p
      rcases p with ⟨⟨i, hi⟩, j⟩
      rw [zero_apply]
      induction i with
      | zero =>
        exact u.eq_zero_of_isBoundaryIdx (p := (⟨0, hi⟩, j)) (Or.inl rfl)
      | succ k ih =>
        have hk : k < N := by omega
        have hstep := hdiff k hk j
        have heq : (⟨k + 1, hi⟩ : Fin (N + 1)) = ⟨k + 1, by omega⟩ := rfl
        rw [heq, hstep]
        exact ih (by omega)
  · rintro rfl
    simp [gradInner_def]

end PositiveDefinite

section HilbertSpace

/-- Isometric embedding of `D0h N` into `EuclideanSpace ℝ (GridPt N × Fin 2)` sending `u` to
`(h ∇_{x+} u, h ∇_{y+} u)`. -/
noncomputable def toGradEuclidean (N : ℕ) :
    D0h N →ₗ[ℝ] EuclideanSpace ℝ (GridPt N × Fin 2) where
  toFun u := WithLp.toLp 2 fun pd ↦
    if pd.2 = 0 then stepSize N * nablaXPos N u.toDh pd.1
    else stepSize N * nablaYPos N u.toDh pd.1
  map_add' u v := by
    ext pd
    simp only [PiLp.add_apply, toDh_add, map_add, NumericalAnalysis.DiscreteL2Space.add_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext pd
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, toDh_smul, map_smul,
      NumericalAnalysis.DiscreteL2Space.smul_apply]
    split_ifs <;> ring

lemma inner_toGradEuclidean {N : ℕ} (u v : D0h N) :
    ⟪toGradEuclidean N u, toGradEuclidean N v⟫_ℝ = gradInner N u.toDh v.toDh := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have h1 : ∀ p : GridPt N,
      ∑ d : Fin 2, ⟪(toGradEuclidean N u) (p, d), (toGradEuclidean N v) (p, d)⟫_ℝ =
        stepSize N ^ 2 * (nablaXPos N u.toDh p * nablaXPos N v.toDh p) +
        stepSize N ^ 2 * (nablaYPos N u.toDh p * nablaYPos N v.toDh p) := by
    intro p
    rw [Fin.sum_univ_two]
    simp only [toGradEuclidean, LinearMap.coe_mk, AddHom.coe_mk,
      RCLike.inner_apply, conj_trivial]
    dsimp [WithLp.toLp]
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, gradInner_def, l2Inner_def]

lemma toGradEuclidean_injective {N : ℕ} [NeZero N] : Function.Injective (toGradEuclidean N) := by
  intro u v huv
  have hzero : gradInner N (u - v).toDh (u - v).toDh = 0 := by
    rw [← inner_toGradEuclidean, map_sub, huv, sub_self, inner_zero_left]
  exact sub_eq_zero.mp ((gradInner_self_eq_zero_iff (u - v)).mp hzero)

noncomputable instance instNormedAddCommGroup {N : ℕ} [NeZero N] :
    NormedAddCommGroup (D0h N) :=
  fast_instance% NormedAddCommGroup.induced _ _
    (toGradEuclidean N) (toGradEuclidean_injective (N := N))

noncomputable instance instInnerProductSpace {N : ℕ} [NeZero N] :
    InnerProductSpace ℝ (D0h N) :=
  fast_instance% InnerProductSpace.induced (toGradEuclidean N)

theorem inner_eq_gradInner {N : ℕ} [NeZero N] (u v : D0h N) :
    ⟪u, v⟫_ℝ = gradInner N u.toDh v.toDh :=
  inner_toGradEuclidean u v

theorem norm_sq_eq_gradInner {N : ℕ} [NeZero N] (u : D0h N) :
    ‖u‖ ^ 2 = gradInner N u.toDh u.toDh := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_gradInner u u]

theorem norm_eq_gradNorm {N : ℕ} [NeZero N] (u : D0h N) : ‖u‖ = gradNorm N u.toDh := by
  rw [gradNorm_def, ← norm_sq_eq_gradInner, Real.sqrt_sq (norm_nonneg u)]

noncomputable instance instCompleteSpace {N : ℕ} [NeZero N] : CompleteSpace (D0h N) :=
  FiniteDimensional.completeSpace ℝ (D0h N)

/-- Dimension formula `dim D_{0,h} = (N - 1)^2` (eq. (10) / line 261). -/
theorem finrank_eq (N : ℕ) : Module.finrank ℝ (D0h N) = (N - 1) ^ 2 := by
  rw [(toInteriorEquiv N).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp [Fintype.card_prod, sq]

end HilbertSpace

end D0h

end

end Papers.arxiv_2401_02300
