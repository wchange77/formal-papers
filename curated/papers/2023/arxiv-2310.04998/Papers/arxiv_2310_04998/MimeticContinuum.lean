module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Jose E. Castillo, "High
   Order Mimetic Symplectic Methods For Hamiltonian Systems", arXiv:2310.04998 (v1),
   https://arxiv.org/abs/2310.04998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuum Divergence Identities, Staggered 1D Grids, and Mimetic Boundary Operators

This module formalizes the continuum vector-calculus foundations, staggered 1D grid geometry,
weighted diagonal quadrature inner products, discrete extended Gauss divergence identities, and
the second-order exact-duality staggered mimetic family from Section 2 ("Mimetic Discretization
Methods") of Srinivasan and Castillo, *High Order Mimetic Symplectic Methods For Hamiltonian
Systems* (`arXiv:2310.04998v1`), under standard Lean axioms.

## Main declarations

- Continuum identities:
  - `Papers.«arxiv-2310.04998».extended_gauss_divergence_box3D`
  - `Papers.«arxiv-2310.04998».integration_by_parts_unitInterval`
  - `Papers.«arxiv-2310.04998».integration_by_parts_unitInterval_of_contDiff`
  - `Papers.«arxiv-2310.04998».integral_deriv_unitInterval_eq_sub`
- Staggered 1D grid & vector/matrix augmentations:
  - `Papers.«arxiv-2310.04998».gridStep`, `Papers.«arxiv-2310.04998».cellCenter`,
    `Papers.«arxiv-2310.04998».gridNode`, `Papers.«arxiv-2310.04998».extCellNode`
  - `Papers.«arxiv-2310.04998».extendCellScalar`, `Papers.«arxiv-2310.04998».dirichletExtend`,
    `Papers.«arxiv-2310.04998».interiorExtract`, `Papers.«arxiv-2310.04998».IsDirichletVec`,
    `Papers.«arxiv-2310.04998».augmentDiv`
- Weighted diagonal quadrature inner product & time-differentiation rules:
  - `Papers.«arxiv-2310.04998».quadInner`, `Papers.«arxiv-2310.04998».sq_quadInner_le`,
    `Papers.«arxiv-2310.04998».hasDerivAt_quadInner`,
    `Papers.«arxiv-2310.04998».hasDerivAt_half_quadInner_self`
- Discrete extended Gauss divergence & interior duality:
  - `Papers.«arxiv-2310.04998».exactBoundaryMatrix`,
    `Papers.«arxiv-2310.04998».mimeticBoundaryOp`,
    `Papers.«arxiv-2310.04998».discrete_gauss_divergence_mimetic`,
    `Papers.«arxiv-2310.04998».discrete_gauss_divergence_of_exact_boundary`,
    `Papers.«arxiv-2310.04998».HasInteriorDuality`
- Second-order exact-duality staggered mimetic operators:
  - `Papers.«arxiv-2310.04998».staggeredDiv2`, `Papers.«arxiv-2310.04998».staggeredGrad2`,
    `Papers.«arxiv-2310.04998».staggeredQuadQ2`, `Papers.«arxiv-2310.04998».staggeredQuadP2`,
    `Papers.«arxiv-2310.04998».mimeticBoundaryOp_staggered2`

## Source correspondence

- `SymplecticMethods_Report.tex`, Section 2 ("Mimetic Discretization Methods", lines 104–146).
  See `README.md` (`## Formalization Notes`) for dimension notes on $I_D$, $I_G$, and $\mathbf{B}$
  (`exactBoundaryMatrix`, `boundaryMatrix_dim_ne`).
-/

public section

namespace Papers.arxiv_2310_04998

open MeasureTheory Set Filter Matrix
open scoped Topology Interval

/-! ### Part 1: Continuum Extended Gauss Divergence Theorem and 1D Integration by Parts -/

/-- Three-dimensional extended Gauss divergence theorem on a rectangular box $[a, b] \subset
\mathbb{R}^3$: the volume integral of $f (\nabla \cdot v) + v \cdot \nabla f$ equals the sum of
oriented boundary face integrals of $f v_i$. -/
theorem extended_gauss_divergence_box3D {a b : Fin 3 → ℝ} (hle : a ≤ b)
    {f : (Fin 3 → ℝ) → ℝ} {v : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hv_cont : ContinuousOn v (Icc a b))
    (hf_diff : ∀ x ∈ pi univ fun i ↦ Ioo (a i) (b i), DifferentiableAt ℝ f x)
    (hv_diff : ∀ x ∈ pi univ fun i ↦ Ioo (a i) (b i), ∀ i : Fin 3,
      DifferentiableAt ℝ (fun y ↦ v y i) x)
    (h_int_div : IntegrableOn
      (fun x ↦ f x * ∑ i : Fin 3, fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1)) (Icc a b))
    (h_int_grad : IntegrableOn
      (fun x ↦ ∑ i : Fin 3, v x i * fderiv ℝ f x (Pi.single i 1)) (Icc a b)) :
    (∫ x in Icc a b, f x * ∑ i : Fin 3, fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1)) +
      (∫ x in Icc a b, ∑ i : Fin 3, v x i * fderiv ℝ f x (Pi.single i 1)) =
      ∑ i : Fin 3,
        ((∫ y in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
            f (i.insertNth (b i) y) * v (i.insertNth (b i) y) i) -
          (∫ y in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
            f (i.insertNth (a i) y) * v (i.insertNth (a i) y) i)) := by
  let F : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i x ↦ f x * v x i
  let F' : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i x ↦
    (f x) • fderiv ℝ (fun y ↦ v y i) x + (v x i) • fderiv ℝ f x
  have hF_cont : ∀ i : Fin 3, ContinuousOn (F i) (Icc a b) := fun i ↦
    hf_cont.mul ((continuous_apply i).comp_continuousOn hv_cont)
  have hF_diff : ∀ x ∈ (pi univ fun i ↦ Ioo (a i) (b i)) \ (∅ : Set (Fin 3 → ℝ)),
      ∀ i : Fin 3, HasFDerivAt (F i) (F' i x) x := by
    intro x hx i
    have hfx := (hf_diff x hx.1).hasFDerivAt
    have hvx := (hv_diff x hx.1 i).hasFDerivAt
    simpa only [F, F', add_comm] using hfx.fun_mul hvx
  have hsum_eq : ∀ x, (∑ i : Fin 3, F' i x (Pi.single i 1)) =
      f x * (∑ i : Fin 3, fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1)) +
        ∑ i : Fin 3, v x i * fderiv ℝ f x (Pi.single i 1) := by
    intro x
    simp only [F', add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hF_int : IntegrableOn (fun x ↦ ∑ i : Fin 3, F' i x (Pi.single i 1)) (Icc a b) := by
    simp_rw [hsum_eq]
    exact h_int_div.add h_int_grad
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle F F'
    ∅ countable_empty hF_cont hF_diff hF_int
  rw [← integral_add h_int_div h_int_grad]
  simpa only [F, hsum_eq] using hdiv

/-- One-dimensional integration by parts on the unit interval $[0, 1]$: for functions $f, v$
differentiable on $[0, 1]$ with interval-integrable derivatives, the sum of $\int_0^1 f v'$ and
$\int_0^1 f' v$ equals $v(1) f(1) - v(0) f(0)$. -/
theorem integration_by_parts_unitInterval {f v f' v' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hf_int : IntervalIntegrable f' volume 0 1)
    (hv_int : IntervalIntegrable v' volume 0 1) :
    (∫ x in (0 : ℝ)..1, f x * deriv v x) + (∫ x in (0 : ℝ)..1, deriv f x * v x) =
      v 1 * f 1 - v 0 * f 0 := by
  have huIcc : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have hf_u : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x := by rwa [huIcc]
  have hv_u : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := by rwa [huIcc]
  have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_u hv_u hf_int hv_int
  have h1 : (∫ x in (0 : ℝ)..1, f x * deriv v x) = ∫ x in (0 : ℝ)..1, f x * v' x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [(hv_u x hx).deriv]
  have h2 : (∫ x in (0 : ℝ)..1, deriv f x * v x) = ∫ x in (0 : ℝ)..1, f' x * v x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [(hf_u x hx).deriv]
  rw [h1, h2, h_ibp]
  ring

/-- Convenient $C^1$ specialization of one-dimensional integration by parts on $[0, 1]$. -/
theorem integration_by_parts_unitInterval_of_contDiff {f v : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) :
    (∫ x in (0 : ℝ)..1, f x * deriv v x) + (∫ x in (0 : ℝ)..1, deriv f x * v x) =
      v 1 * f 1 - v 0 * f 0 :=
  integration_by_parts_unitInterval
    (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hv.differentiable one_ne_zero x).hasDerivAt)
    (hf.continuous_deriv_one.intervalIntegrable 0 1)
    (hv.continuous_deriv_one.intervalIntegrable 0 1)

/-- One-dimensional continuum conservation law on $[0, 1]$ obtained by setting one factor equal
to $1$ in integration by parts. -/
theorem integral_deriv_unitInterval_eq_sub {v v' : ℝ → ℝ}
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hv_int : IntervalIntegrable v' volume 0 1) :
    (∫ x in (0 : ℝ)..1, deriv v x) = v 1 - v 0 := by
  have h := integration_by_parts_unitInterval
    (f := fun _ ↦ (1 : ℝ)) (f' := fun _ ↦ (0 : ℝ))
    (fun x _ ↦ hasDerivAt_const x (1 : ℝ)) hv
    IntervalIntegrable.zero hv_int
  have hzero : (∫ x in (0 : ℝ)..1, deriv (fun _ : ℝ ↦ (1 : ℝ)) x * v x) = 0 := by
    simp [deriv_const]
  rw [hzero, add_zero] at h
  simpa using h

/-! ### Part 2: Staggered 1D Grid, Scalar/Operator Augmentations, and Quadrature Inner Products -/

/-- Uniform spatial step size $h = 1 / N$ on the unit interval $[0, 1]$ divided into $N$ cells. -/
noncomputable def gridStep (N : ℕ) : ℝ := 1 / (N : ℝ)

theorem gridStep_def (N : ℕ) : gridStep N = 1 / (N : ℝ) := by rfl

@[simp, grind =]
theorem gridStep_eq_inv (N : ℕ) : gridStep N = (N : ℝ)⁻¹ := one_div (N : ℝ)

theorem gridStep_pos {N : ℕ} (hN : 0 < N) : 0 < gridStep N :=
  one_div_pos.mpr (Nat.cast_pos.mpr hN)

theorem gridStep_nonneg (N : ℕ) : 0 ≤ gridStep N :=
  one_div_nonneg.mpr (Nat.cast_nonneg N)

theorem mul_gridStep_cancel {N : ℕ} (hN : 0 < N) : (N : ℝ) * gridStep N = 1 := by
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [gridStep, hne]

theorem gridStep_mul_cancel {N : ℕ} (hN : 0 < N) : gridStep N * (N : ℝ) = 1 := by
  rw [mul_comm, mul_gridStep_cancel hN]

/-- Staggered cell-center coordinate $\mathcal{C}_i = (i + 1/2) h$ for $i \in \{0, \dots, N-1\}$. -/
noncomputable def cellCenter (N : ℕ) (i : Fin N) : ℝ :=
  ((i.1 : ℝ) + 1 / 2) * gridStep N

theorem cellCenter_def (N : ℕ) (i : Fin N) :
    cellCenter N i = ((i.1 : ℝ) + 1 / 2) * gridStep N := by rfl

@[simp, grind =]
theorem cellCenter_apply (N : ℕ) (i : Fin N) :
    cellCenter N i = ((i.1 : ℝ) + 1 / 2) / (N : ℝ) := by
  rw [cellCenter, gridStep, mul_one_div]

theorem cellCenter_mem_Ioo (N : ℕ) (i : Fin N) : cellCenter N i ∈ Ioo (0 : ℝ) 1 := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [cellCenter_apply, mem_Ioo, div_pos_iff_of_pos_right hN_pos, div_lt_one hN_pos]
  have hi : (i.1 : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  constructor <;> linarith

/-- Staggered grid node coordinate $\mathcal{N}_j = j h$ for $j \in \{0, \dots, N\}$. -/
noncomputable def gridNode (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  (j.1 : ℝ) * gridStep N

theorem gridNode_def (N : ℕ) (j : Fin (N + 1)) :
    gridNode N j = (j.1 : ℝ) * gridStep N := by rfl

@[simp]
theorem gridNode_zero (N : ℕ) : gridNode N 0 = 0 := by
  simp [gridNode]

@[simp]
theorem gridNode_last {N : ℕ} (hN : 0 < N) : gridNode N (Fin.last N) = 1 := by
  simpa [gridNode] using mul_gridStep_cancel hN

theorem gridNode_mem_Icc {N : ℕ} (hN : 0 < N) (j : Fin (N + 1)) :
    gridNode N j ∈ Icc (0 : ℝ) 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [gridNode, gridStep, mul_one_div, mem_Icc]
  have hj : (j.1 : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr hj⟩

/-- Extended cell-center coordinate $\hat{\mathcal{C}}_k$ for $k \in \{0, \dots, N+1\}$ obtained
by appending the boundary nodes $0$ and $1$ to the $N$ cell centers. -/
noncomputable def extCellNode (N : ℕ) (k : Fin (N + 2)) : ℝ :=
  if k.1 = 0 then 0
  else if k.1 = N + 1 then 1
  else (((k.1 - 1 : ℕ) : ℝ) + 1 / 2) * gridStep N

theorem extCellNode_def (N : ℕ) (k : Fin (N + 2)) :
    extCellNode N k =
      if k.1 = 0 then 0
      else if k.1 = N + 1 then 1
      else (((k.1 - 1 : ℕ) : ℝ) + 1 / 2) * gridStep N := by rfl

@[simp, grind =]
theorem extCellNode_zero (N : ℕ) : extCellNode N 0 = 0 := by
  simp [extCellNode]

@[simp, grind =]
theorem extCellNode_last (N : ℕ) : extCellNode N (Fin.last (N + 1)) = 1 := by
  simp [extCellNode]

@[simp, grind =]
theorem extCellNode_castSucc_succ (N : ℕ) (i : Fin N) :
    extCellNode N i.castSucc.succ = cellCenter N i := by
  rw [extCellNode_def, cellCenter_def]
  split_ifs with h0 hN
  · simp [Fin.val_castSucc] at h0
  · simp [Fin.val_castSucc] at hN
    omega
  · simp [Fin.val_castSucc]

theorem extCellNode_succ_castSucc (N : ℕ) (i : Fin N) :
    extCellNode N i.succ.castSucc = cellCenter N i := by
  rw [Fin.castSucc_succ, extCellNode_castSucc_succ]

theorem extCellNode_mem_Icc (N : ℕ) (k : Fin (N + 2)) :
    extCellNode N k ∈ Icc (0 : ℝ) 1 := by
  by_cases hk0 : k.1 = 0
  · simp [extCellNode, hk0]
  · by_cases hkN : k.1 = N + 1
    · simp [extCellNode, hkN]
    · have hi_lt : k.1 - 1 < N := by omega
      let i : Fin N := ⟨k.1 - 1, hi_lt⟩
      have hk_eq : k = i.castSucc.succ := by
        ext
        simp only [i, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [hk_eq, extCellNode_castSucc_succ]
      exact Ioo_subset_Icc_self (cellCenter_mem_Ioo N i)

/-- Case analysis principle for `Fin (N + 2)` splitting into left boundary `0`, interior indices
`i.castSucc.succ` (`i : Fin N`), and right boundary `Fin.last (N + 1)`. -/
theorem fin_add_two_cases {N : ℕ} {P : Fin (N + 2) → Prop}
    (h0 : P 0) (hint : ∀ i : Fin N, P i.castSucc.succ) (hlast : P (Fin.last (N + 1)))
    (k : Fin (N + 2)) : P k := by
  cases k using Fin.cases with
  | zero => exact h0
  | succ m =>
    cases m using Fin.lastCases with
    | last => exact hlast
    | cast i => exact hint i

/-- Sum decomposition over `Fin (N + 2)` into left boundary, interior cells, and right boundary. -/
theorem sum_fin_add_two {N : ℕ} {α : Type*} [AddCommMonoid α] (g : Fin (N + 2) → α) :
    (∑ k : Fin (N + 2), g k) =
      g 0 + (∑ i : Fin N, g i.castSucc.succ) + g (Fin.last (N + 1)) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  rw [Fin.sum_univ_succ]
  simp [Fin.castSucc_zero, Fin.castSucc_succ]

/-- Scalar augmentation $\hat{\mathbf{f}} = [f_0, f_{1/2}, \dots, f_{N-1/2}, f_N]^T$ appending
boundary values `f₀` and `fN` to cell-centered values `f : Fin N → ℝ`. -/
def extendCellScalar {N : ℕ} (f₀ : ℝ) (f : Fin N → ℝ) (fN : ℝ) : Fin (N + 2) → ℝ :=
  Fin.cons f₀ (Fin.snoc f fN)

theorem extendCellScalar_def {N : ℕ} (f₀ : ℝ) (f : Fin N → ℝ) (fN : ℝ) :
    extendCellScalar f₀ f fN = Fin.cons f₀ (Fin.snoc f fN) := by rfl

@[simp, grind =]
theorem extendCellScalar_zero {N : ℕ} (f₀ : ℝ) (f : Fin N → ℝ) (fN : ℝ) :
    extendCellScalar f₀ f fN 0 = f₀ := by
  simp [extendCellScalar]

@[simp, grind =]
theorem extendCellScalar_last {N : ℕ} (f₀ : ℝ) (f : Fin N → ℝ) (fN : ℝ) :
    extendCellScalar f₀ f fN (Fin.last (N + 1)) = fN := by
  have hlast : (Fin.last (N + 1) : Fin (N + 2)) = (Fin.last N).succ := by rfl
  rw [extendCellScalar_def, hlast, Fin.cons_succ, Fin.snoc_last]

@[simp, grind =]
theorem extendCellScalar_castSucc_succ {N : ℕ} (f₀ : ℝ) (f : Fin N → ℝ) (fN : ℝ) (i : Fin N) :
    extendCellScalar f₀ f fN i.castSucc.succ = f i := by
  simp [extendCellScalar]

/-- Homogeneous Dirichlet extension of a cell-centered vector `f : Fin N → ℝ` by zero at both
boundary endpoints. -/
def dirichletExtend {N : ℕ} (f : Fin N → ℝ) : Fin (N + 2) → ℝ :=
  extendCellScalar 0 f 0

theorem dirichletExtend_def {N : ℕ} (f : Fin N → ℝ) :
    dirichletExtend f = extendCellScalar 0 f 0 := by rfl

@[simp, grind =]
theorem dirichletExtend_zero {N : ℕ} (f : Fin N → ℝ) : dirichletExtend f 0 = 0 := by
  simp [dirichletExtend]

@[simp, grind =]
theorem dirichletExtend_last {N : ℕ} (f : Fin N → ℝ) :
    dirichletExtend f (Fin.last (N + 1)) = 0 := by
  simp [dirichletExtend]

@[simp, grind =]
theorem dirichletExtend_castSucc_succ {N : ℕ} (f : Fin N → ℝ) (i : Fin N) :
    dirichletExtend f i.castSucc.succ = f i := by
  simp [dirichletExtend]

/-- Restriction of an extended cell vector `u : Fin (N + 2) → ℝ` to the $N$ interior cell
centers. -/
def interiorExtract {N : ℕ} (u : Fin (N + 2) → ℝ) : Fin N → ℝ :=
  fun i ↦ u i.castSucc.succ

theorem interiorExtract_def {N : ℕ} (u : Fin (N + 2) → ℝ) :
    interiorExtract u = fun i ↦ u i.castSucc.succ := by rfl

@[simp, grind =]
theorem interiorExtract_apply {N : ℕ} (u : Fin (N + 2) → ℝ) (i : Fin N) :
    interiorExtract u i = u i.castSucc.succ := by rfl

/-- Homogeneous Dirichlet boundary predicate on extended cell vectors `u : Fin (N + 2) → ℝ`. -/
@[expose]
def IsDirichletVec {N : ℕ} (u : Fin (N + 2) → ℝ) : Prop :=
  u 0 = 0 ∧ u (Fin.last (N + 1)) = 0

theorem isDirichletVec_def {N : ℕ} (u : Fin (N + 2) → ℝ) :
    IsDirichletVec u = (u 0 = 0 ∧ u (Fin.last (N + 1)) = 0) := by rfl

@[simp, grind =]
theorem isDirichletVec_iff {N : ℕ} (u : Fin (N + 2) → ℝ) :
    IsDirichletVec u ↔ u 0 = 0 ∧ u (Fin.last (N + 1)) = 0 := Iff.rfl

theorem isDirichletVec_dirichletExtend {N : ℕ} (f : Fin N → ℝ) :
    IsDirichletVec (dirichletExtend f) :=
  ⟨dirichletExtend_zero f, dirichletExtend_last f⟩

@[simp]
theorem interiorExtract_extendCellScalar {N : ℕ} (f₀ : ℝ) (f : Fin N → ℝ) (fN : ℝ) :
    interiorExtract (extendCellScalar f₀ f fN) = f := by
  ext i
  simp

@[simp]
theorem interiorExtract_dirichletExtend {N : ℕ} (f : Fin N → ℝ) :
    interiorExtract (dirichletExtend f) = f := by
  ext i
  simp

theorem dirichletExtend_interiorExtract {N : ℕ} {u : Fin (N + 2) → ℝ} (hu : IsDirichletVec u) :
    dirichletExtend (interiorExtract u) = u := by
  ext k
  refine fin_add_two_cases (P := fun k ↦ dirichletExtend (interiorExtract u) k = u k)
    ?_ ?_ ?_ k
  · simp [hu.1]
  · intro i
    simp
  · simp [hu.2]

@[simp]
theorem dirichletExtend_add {N : ℕ} (f g : Fin N → ℝ) :
    dirichletExtend (f + g) = dirichletExtend f + dirichletExtend g := by
  ext k
  refine fin_add_two_cases
    (P := fun k ↦ dirichletExtend (f + g) k = (dirichletExtend f + dirichletExtend g) k)
    (by simp) (fun i ↦ by simp) (by simp) k

@[simp]
theorem dirichletExtend_smul {N : ℕ} (c : ℝ) (f : Fin N → ℝ) :
    dirichletExtend (c • f) = c • dirichletExtend f := by
  ext k
  refine fin_add_two_cases
    (P := fun k ↦ dirichletExtend (c • f) k = (c • dirichletExtend f) k)
    (by simp) (fun i ↦ by simp) (by simp) k

@[simp]
theorem dirichletExtend_zero_vec (N : ℕ) :
    dirichletExtend (0 : Fin N → ℝ) = 0 := by
  ext k
  refine fin_add_two_cases
    (P := fun k ↦ dirichletExtend (0 : Fin N → ℝ) k = (0 : Fin (N + 2) → ℝ) k)
    (by simp) (fun i ↦ by simp) (by simp) k

@[simp]
theorem interiorExtract_add {N : ℕ} (u v : Fin (N + 2) → ℝ) :
    interiorExtract (u + v) = interiorExtract u + interiorExtract v := by rfl

@[simp]
theorem interiorExtract_smul {N : ℕ} (c : ℝ) (u : Fin (N + 2) → ℝ) :
    interiorExtract (c • u) = c • interiorExtract u := by rfl

/-- Augmented divergence operator $\hat{\mathbf{D}} \in \mathbb{R}^{(N+2) \times (N+1)}$ obtained
by padding zero rows at the top (`0`) and bottom (`Fin.last (N + 1)`) of `D`. -/
def augmentDiv {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ) :
    Matrix (Fin (N + 2)) (Fin (N + 1)) ℝ :=
  Matrix.of fun k j ↦ dirichletExtend (fun i ↦ D i j) k

theorem augmentDiv_def {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ) :
    augmentDiv D = Matrix.of fun k j ↦ dirichletExtend (fun i ↦ D i j) k := by rfl

@[simp, grind =]
theorem augmentDiv_zero_row {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ) (j : Fin (N + 1)) :
    augmentDiv D 0 j = 0 := by
  simp [augmentDiv]

@[simp, grind =]
theorem augmentDiv_last_row {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ) (j : Fin (N + 1)) :
    augmentDiv D (Fin.last (N + 1)) j = 0 := by
  simp [augmentDiv]

@[simp, grind =]
theorem augmentDiv_castSucc_succ_row {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (i : Fin N) (j : Fin (N + 1)) :
    augmentDiv D i.castSucc.succ j = D i j := by
  simp [augmentDiv]

@[simp, grind =]
theorem augmentDiv_mulVec_zero {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (v : Fin (N + 1) → ℝ) :
    (augmentDiv D *ᵥ v) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem augmentDiv_mulVec_last {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (v : Fin (N + 1) → ℝ) :
    (augmentDiv D *ᵥ v) (Fin.last (N + 1)) = 0 := by
  simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem augmentDiv_mulVec_castSucc_succ {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (v : Fin (N + 1) → ℝ) (i : Fin N) :
    (augmentDiv D *ᵥ v) i.castSucc.succ = (D *ᵥ v) i := by
  simp [Matrix.mulVec, dotProduct]

theorem augmentDiv_mulVec_eq_dirichletExtend {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (v : Fin (N + 1) → ℝ) :
    augmentDiv D *ᵥ v = dirichletExtend (D *ᵥ v) := by
  ext k
  refine fin_add_two_cases
    (P := fun k ↦ (augmentDiv D *ᵥ v) k = dirichletExtend (D *ᵥ v) k)
    (by simp) (fun i ↦ by simp) (by simp) k

theorem isDirichletVec_augmentDiv_mulVec {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (v : Fin (N + 1) → ℝ) :
    IsDirichletVec (augmentDiv D *ᵥ v) :=
  ⟨augmentDiv_mulVec_zero D v, augmentDiv_mulVec_last D v⟩

/-! ### Weighted Diagonal Quadrature Inner Product -/

/-- Weighted discrete quadrature inner product $\langle u, v \rangle_W = \sum_i u_i w_i v_i$
associated with diagonal weights `w : ι → ℝ`. -/
def quadInner {ι : Type*} [Fintype ι] (w : ι → ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, u i * w i * v i

theorem quadInner_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (u v : ι → ℝ) :
    quadInner w u v = ∑ i : ι, u i * w i * v i := by rfl

@[simp, grind =]
theorem quadInner_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) (u v : ι → ℝ) :
    quadInner w u v = ∑ i : ι, u i * w i * v i := by rfl

theorem quadInner_eq_dotProduct_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (u v : ι → ℝ) :
    quadInner w u v = dotProduct u (Matrix.diagonal w *ᵥ v) := by
  simp [quadInner, dotProduct, Matrix.mulVec_diagonal, mul_assoc]

theorem quadInner_comm {ι : Type*} [Fintype ι] (w : ι → ℝ) (u v : ι → ℝ) :
    quadInner w u v = quadInner w v u := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem quadInner_zero_left {ι : Type*} [Fintype ι] (w : ι → ℝ) (v : ι → ℝ) :
    quadInner w 0 v = 0 := by
  simp [quadInner]

theorem quadInner_zero_right {ι : Type*} [Fintype ι] (w : ι → ℝ) (u : ι → ℝ) :
    quadInner w u 0 = 0 := by
  simp [quadInner]

theorem quadInner_add_left {ι : Type*} [Fintype ι] (w : ι → ℝ) (u₁ u₂ v : ι → ℝ) :
    quadInner w (u₁ + u₂) v = quadInner w u₁ v + quadInner w u₂ v := by
  simp only [quadInner, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem quadInner_add_right {ι : Type*} [Fintype ι] (w : ι → ℝ) (u v₁ v₂ : ι → ℝ) :
    quadInner w u (v₁ + v₂) = quadInner w u v₁ + quadInner w u v₂ := by
  simp only [quadInner, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem quadInner_smul_left {ι : Type*} [Fintype ι] (w : ι → ℝ) (c : ℝ) (u v : ι → ℝ) :
    quadInner w (c • u) v = c * quadInner w u v := by
  simp only [quadInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem quadInner_smul_right {ι : Type*} [Fintype ι] (w : ι → ℝ) (c : ℝ) (u v : ι → ℝ) :
    quadInner w u (c • v) = c * quadInner w u v := by
  simp only [quadInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem quadInner_neg_left {ι : Type*} [Fintype ι] (w : ι → ℝ) (u v : ι → ℝ) :
    quadInner w (-u) v = -quadInner w u v := by
  have h := quadInner_smul_left w (-1) u v
  simpa only [neg_one_smul, neg_one_mul] using h

theorem quadInner_neg_right {ι : Type*} [Fintype ι] (w : ι → ℝ) (u v : ι → ℝ) :
    quadInner w u (-v) = -quadInner w u v := by
  have h := quadInner_smul_right w (-1) u v
  simpa only [neg_one_smul, neg_one_mul] using h

theorem quadInner_sub_left {ι : Type*} [Fintype ι] (w : ι → ℝ) (u₁ u₂ v : ι → ℝ) :
    quadInner w (u₁ - u₂) v = quadInner w u₁ v - quadInner w u₂ v := by
  rw [sub_eq_add_neg, quadInner_add_left, quadInner_neg_left, sub_eq_add_neg]

theorem quadInner_sub_right {ι : Type*} [Fintype ι] (w : ι → ℝ) (u v₁ v₂ : ι → ℝ) :
    quadInner w u (v₁ - v₂) = quadInner w u v₁ - quadInner w u v₂ := by
  rw [sub_eq_add_neg, quadInner_add_right, quadInner_neg_right, sub_eq_add_neg]

theorem quadInner_self_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (u : ι → ℝ) :
    0 ≤ quadInner w u u := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hsq : 0 ≤ u i ^ 2 := sq_nonneg (u i)
  have hmul : 0 ≤ w i * u i ^ 2 := mul_nonneg (hw i) hsq
  linarith [show u i * w i * u i = w i * u i ^ 2 by ring]

theorem quadInner_self_eq_zero_iff {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (u : ι → ℝ) :
    quadInner w u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hterm_nonneg : ∀ i ∈ Finset.univ, 0 ≤ u i * w i * u i := fun i _ ↦ by
      have : u i * w i * u i = w i * u i ^ 2 := by ring
      rw [this]
      exact mul_nonneg (hw i).le (sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp h
    ext i
    have hi := hall i (Finset.mem_univ i)
    have hwi : w i ≠ 0 := (hw i).ne'
    have hsq : u i ^ 2 = 0 := by
      have : w i * u i ^ 2 = 0 := by linarith [show u i * w i * u i = w i * u i ^ 2 by ring]
      exact (mul_eq_zero.mp this).resolve_left hwi
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    exact quadInner_zero_left w 0

theorem quadInner_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {u : ι → ℝ} (hu : u ≠ 0) :
    0 < quadInner w u u :=
  lt_of_le_of_ne (quadInner_self_nonneg (fun i ↦ (hw i).le) u)
    (Ne.symm ((quadInner_self_eq_zero_iff hw u).not.mpr hu))

/-- Discrete Cauchy–Schwarz inequality for a nonnegative diagonal quadrature inner product. -/
theorem sq_quadInner_le {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (u v : ι → ℝ) :
    quadInner w u v ^ 2 ≤ quadInner w u u * quadInner w v v := by
  let A := quadInner w u u
  let B := quadInner w u v
  let C := quadInner w v v
  change B ^ 2 ≤ A * C
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have h0 := quadInner_self_nonneg hw (u + t • v)
    have hexp : quadInner w (u + t • v) (u + t • v) = A + 2 * t * B + t ^ 2 * C := by
      rw [quadInner_add_left, quadInner_add_right, quadInner_add_right,
        quadInner_smul_left, quadInner_smul_right, quadInner_smul_left, quadInner_smul_right,
        quadInner_comm w v u]
      dsimp [A, B, C]
      ring
    linarith
  by_cases hC : C = 0
  · by_cases hB : B = 0
    · rw [hB, hC]
      norm_num
    · exfalso
      have ht := hquad (-(A + 1) / (2 * B))
      rw [hC] at ht
      have hne2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      have hcancel : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by
        field_simp [hB]
      linarith
  · have hC_pos : 0 < C := lt_of_le_of_ne (quadInner_self_nonneg hw v) (Ne.symm hC)
    have ht := hquad (-B / C)
    have hmul : 0 ≤ C * (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) :=
      mul_nonneg hC_pos.le ht
    have hsimp : C * (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hC]
      ring
    linarith

/-- Product rule for differentiating a time-dependent quadrature inner product. -/
theorem hasDerivAt_quadInner {ι : Type*} [Fintype ι] (w : ι → ℝ)
    {u v u' v' : ℝ → ι → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (u' t i) t)
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' t i) t) :
    HasDerivAt (fun s ↦ quadInner w (u s) (v s))
      (quadInner w (u' t) (v t) + quadInner w (u t) (v' t)) t := by
  simp only [quadInner, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have h1 : HasDerivAt (fun s ↦ u s i * w i) (u' t i * w i) t := (hu i).mul_const (w i)
  exact h1.mul (hv i)

/-- Chain rule for differentiating the quadratic energy
$\frac{1}{2} \langle u(s), u(s) \rangle_W$. -/
theorem hasDerivAt_half_quadInner_self {ι : Type*} [Fintype ι] (w : ι → ℝ)
    {u u' : ℝ → ι → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (u' t i) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * quadInner w (u s) (u s))
      (quadInner w (u t) (u' t)) t := by
  have h := (hasDerivAt_quadInner w hu hu).const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) * (quadInner w (u' t) (u t) + quadInner w (u t) (u' t)) =
      quadInner w (u t) (u' t) := by
    rw [quadInner_comm w (u' t) (u t)]
    ring
  rwa [heq] at h

/-! ### Boundary Operators, Discrete Extended Gauss Divergence, and Interior Duality -/

/-- Exact rectangular boundary operator $\mathbf{B} \in \mathbb{R}^{(N+2) \times (N+1)}$ with
$-1$ in the top-left corner `(0, 0)`, $+1$ in the bottom-right corner
`(Fin.last (N + 1), Fin.last N)`, and $0$ elsewhere. -/
def exactBoundaryMatrix (N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 1)) ℝ :=
  Matrix.of fun k j ↦
    if k = 0 ∧ j = 0 then -1
    else if k = Fin.last (N + 1) ∧ j = Fin.last N then 1
    else 0

theorem exactBoundaryMatrix_def (N : ℕ) :
    exactBoundaryMatrix N = Matrix.of fun k j ↦
      if k = 0 ∧ j = 0 then -1
      else if k = Fin.last (N + 1) ∧ j = Fin.last N then 1
      else 0 := by rfl

@[simp, grind =]
theorem exactBoundaryMatrix_apply (N : ℕ) (k : Fin (N + 2)) (j : Fin (N + 1)) :
    exactBoundaryMatrix N k j =
      if k = 0 ∧ j = 0 then -1
      else if k = Fin.last (N + 1) ∧ j = Fin.last N then 1
      else 0 := by rfl

/-- Witness for the typographic dimension discrepancy $N + 2 \ne N + 1$ for $\mathbf{B}$ in
Section 2, line 131 (see `README.md`, `## Formalization Notes`). -/
theorem boundaryMatrix_dim_ne (N : ℕ) : N + 2 ≠ N + 1 := by omega

@[simp]
theorem exactBoundaryMatrix_zero_row_mulVec (N : ℕ) (v : Fin (N + 1) → ℝ) :
    (exactBoundaryMatrix N *ᵥ v) 0 = -v 0 := by
  have hne : (0 : Fin (N + 2)) ≠ Fin.last (N + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single 0]
  · simp [exactBoundaryMatrix]
  · intro j _ hj
    simp [exactBoundaryMatrix, hj, hne]
  · simp

@[simp]
theorem exactBoundaryMatrix_last_row_mulVec (N : ℕ) (v : Fin (N + 1) → ℝ) :
    (exactBoundaryMatrix N *ᵥ v) (Fin.last (N + 1)) = v (Fin.last N) := by
  have hne : (Fin.last (N + 1) : Fin (N + 2)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (Fin.last N)]
  · simp [exactBoundaryMatrix, hne]
  · intro j _ hj
    simp [exactBoundaryMatrix, hj, hne]
  · simp

theorem exactBoundaryMatrix_castSucc_succ_row (N : ℕ) (i : Fin N) (j : Fin (N + 1)) :
    exactBoundaryMatrix N i.castSucc.succ j = 0 := by
  have h0 : i.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
  have hN : i.castSucc.succ ≠ Fin.last (N + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp [Fin.val_castSucc] at hv
    omega
  simp [exactBoundaryMatrix, h0, hN]

@[simp]
theorem exactBoundaryMatrix_castSucc_succ_mulVec (N : ℕ) (v : Fin (N + 1) → ℝ) (i : Fin N) :
    (exactBoundaryMatrix N *ᵥ v) i.castSucc.succ = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Exact discrete boundary pairing $\langle \mathbf{B} \mathbf{v}, \hat{\mathbf{f}} \rangle =
v_N \hat{f}_{N+1} - v_0 \hat{f}_0$. -/
theorem dotProduct_exactBoundaryMatrix_mulVec (N : ℕ)
    (v : Fin (N + 1) → ℝ) (fHat : Fin (N + 2) → ℝ) :
    dotProduct (exactBoundaryMatrix N *ᵥ v) fHat =
      v (Fin.last N) * fHat (Fin.last (N + 1)) - v 0 * fHat 0 := by
  rw [dotProduct, sum_fin_add_two]
  simp
  ring

/-- Homogeneous Dirichlet vectors annihilate the exact discrete boundary pairing. -/
theorem dotProduct_exactBoundaryMatrix_mulVec_eq_zero_of_dirichlet {N : ℕ}
    (v : Fin (N + 1) → ℝ) {fHat : Fin (N + 2) → ℝ} (hf : IsDirichletVec fHat) :
    dotProduct (exactBoundaryMatrix N *ᵥ v) fHat = 0 := by
  rw [dotProduct_exactBoundaryMatrix_mulVec, hf.1, hf.2]
  ring

/-- Mimetic boundary operator $\hat{\mathbf{B}} = Q \hat{\mathbf{D}} + \mathbf{G}^T P$
associated with diagonal quadrature weights `q`, `p` and discrete divergence/gradient matrices
`D`, `G`. -/
def mimeticBoundaryOp {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin N) (Fin (N + 1)) ℝ) (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) :
    Matrix (Fin (N + 2)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal q * augmentDiv D + Gᵀ * Matrix.diagonal p

theorem mimeticBoundaryOp_def {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin N) (Fin (N + 1)) ℝ) (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) :
    mimeticBoundaryOp q p D G =
      Matrix.diagonal q * augmentDiv D + Gᵀ * Matrix.diagonal p := by rfl

@[simp, grind =]
theorem mimeticBoundaryOp_apply {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin N) (Fin (N + 1)) ℝ) (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (k : Fin (N + 2)) (j : Fin (N + 1)) :
    mimeticBoundaryOp q p D G k j = q k * augmentDiv D k j + G j k * p j := by
  simp [mimeticBoundaryOp, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Discrete extended Gauss divergence identity for general staggered operators:
$\langle \hat{\mathbf{D}} \mathbf{v}, \hat{\mathbf{f}} \rangle_Q +
\langle \mathbf{v}, \mathbf{G} \hat{\mathbf{f}} \rangle_P =
\langle \hat{\mathbf{B}} \mathbf{v}, \hat{\mathbf{f}} \rangle$. -/
theorem discrete_gauss_divergence_mimetic {N : ℕ}
    (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin N) (Fin (N + 1)) ℝ) (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (v : Fin (N + 1) → ℝ) (fHat : Fin (N + 2) → ℝ) :
    quadInner q (augmentDiv D *ᵥ v) fHat + quadInner p v (G *ᵥ fHat) =
      dotProduct (mimeticBoundaryOp q p D G *ᵥ v) fHat := by
  simp only [quadInner_apply, dotProduct, Matrix.mulVec, mimeticBoundaryOp_apply]
  have h1 : (∑ k : Fin (N + 2), (∑ j : Fin (N + 1), augmentDiv D k j * v j) * q k * fHat k) =
      ∑ k : Fin (N + 2), ∑ j : Fin (N + 1), q k * augmentDiv D k j * v j * fHat k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : (∑ j : Fin (N + 1), v j * p j * ∑ k : Fin (N + 2), G j k * fHat k) =
      ∑ k : Fin (N + 2), ∑ j : Fin (N + 1), G j k * p j * v j * fHat k := by
    have h2a : (∑ j : Fin (N + 1), v j * p j * ∑ k : Fin (N + 2), G j k * fHat k) =
        ∑ j : Fin (N + 1), ∑ k : Fin (N + 2), G j k * p j * v j * fHat k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h2a, Finset.sum_comm]
  have h3 : (∑ k : Fin (N + 2),
      (∑ j : Fin (N + 1), (q k * augmentDiv D k j + G j k * p j) * v j) * fHat k) =
      ∑ k : Fin (N + 2), ∑ j : Fin (N + 1),
        (q k * augmentDiv D k j * v j * fHat k + G j k * p j * v j * fHat k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact Finset.sum_add_distrib.symm

/-- Exact discrete extended Gauss divergence theorem when $\hat{\mathbf{B}} = \mathbf{B}$. -/
theorem discrete_gauss_divergence_of_exact_boundary {N : ℕ}
    {q : Fin (N + 2) → ℝ} {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hB : mimeticBoundaryOp q p D G = exactBoundaryMatrix N)
    (v : Fin (N + 1) → ℝ) (fHat : Fin (N + 2) → ℝ) :
    quadInner q (augmentDiv D *ᵥ v) fHat + quadInner p v (G *ᵥ fHat) =
      v (Fin.last N) * fHat (Fin.last (N + 1)) - v 0 * fHat 0 := by
  rw [discrete_gauss_divergence_mimetic, hB, dotProduct_exactBoundaryMatrix_mulVec]

/-- Interior duality predicate stating that all interior rows `i.castSucc.succ` (`i : Fin N`) of
the mimetic boundary operator $\hat{\mathbf{B}} = Q \hat{\mathbf{D}} + \mathbf{G}^T P$ vanish. -/
@[expose]
def HasInteriorDuality {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin N) (Fin (N + 1)) ℝ) (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) : Prop :=
  ∀ (i : Fin N) (j : Fin (N + 1)), mimeticBoundaryOp q p D G i.castSucc.succ j = 0

theorem hasInteriorDuality_def {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin N) (Fin (N + 1)) ℝ) (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) :
    HasInteriorDuality q p D G =
      (∀ (i : Fin N) (j : Fin (N + 1)), mimeticBoundaryOp q p D G i.castSucc.succ j = 0) := by rfl

@[simp, grind =]
theorem hasInteriorDuality_iff {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin N) (Fin (N + 1)) ℝ) (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) :
    HasInteriorDuality q p D G ↔
      ∀ (i : Fin N) (j : Fin (N + 1)), mimeticBoundaryOp q p D G i.castSucc.succ j = 0 :=
  Iff.rfl

/-- Exact mimetic boundary equality $\hat{\mathbf{B}} = \mathbf{B}$ implies interior duality. -/
theorem hasInteriorDuality_of_eq_exactBoundaryMatrix {N : ℕ}
    {q : Fin (N + 2) → ℝ} {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hB : mimeticBoundaryOp q p D G = exactBoundaryMatrix N) :
    HasInteriorDuality q p D G := by
  intro i j
  rw [hB, exactBoundaryMatrix_castSucc_succ_row]

/-- Under interior duality, any extended scalar field satisfying homogeneous Dirichlet boundary
conditions annihilates $\langle \hat{\mathbf{B}} v, \hat{f} \rangle$. -/
theorem dotProduct_mimeticBoundaryOp_mulVec_eq_zero_of_dirichlet {N : ℕ}
    {q : Fin (N + 2) → ℝ} {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hInt : HasInteriorDuality q p D G)
    (v : Fin (N + 1) → ℝ) {fHat : Fin (N + 2) → ℝ} (hf : IsDirichletVec fHat) :
    dotProduct (mimeticBoundaryOp q p D G *ᵥ v) fHat = 0 := by
  rw [dotProduct, sum_fin_add_two]
  have hint_zero : ∀ i : Fin N, (mimeticBoundaryOp q p D G *ᵥ v) i.castSucc.succ = 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hInt i j, zero_mul]
  simp [hf.1, hf.2, hint_zero]

/-- Under interior duality and homogeneous Dirichlet scalar boundary conditions, the discrete
divergence and gradient operators are skew-adjoint:
$\langle \hat{\mathbf{D}} v, \hat{f} \rangle_Q = - \langle v, \mathbf{G} \hat{f} \rangle_P$. -/
theorem quadInner_augmentDiv_eq_neg_of_dirichlet {N : ℕ}
    {q : Fin (N + 2) → ℝ} {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hInt : HasInteriorDuality q p D G)
    (v : Fin (N + 1) → ℝ) {fHat : Fin (N + 2) → ℝ} (hf : IsDirichletVec fHat) :
    quadInner q (augmentDiv D *ᵥ v) fHat = -quadInner p v (G *ᵥ fHat) := by
  have h := discrete_gauss_divergence_mimetic q p D G v fHat
  rw [dotProduct_mimeticBoundaryOp_mulVec_eq_zero_of_dirichlet hInt v hf] at h
  linarith

/-- When $\hat{\mathbf{B}} = \mathbf{B}$ and the nodal vector field vanishes at the boundaries
($v_0 = 0$ and $v_N = 0$), skew-adjointness
$\langle \hat{\mathbf{D}} v, \hat{f} \rangle_Q = - \langle v, \mathbf{G} \hat{f} \rangle_P$
holds for all extended scalar fields $\hat{f}$. -/
theorem quadInner_augmentDiv_eq_neg_of_zero_nodal_boundary {N : ℕ}
    {q : Fin (N + 2) → ℝ} {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hB : mimeticBoundaryOp q p D G = exactBoundaryMatrix N)
    {v : Fin (N + 1) → ℝ} (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 0)
    (fHat : Fin (N + 2) → ℝ) :
    quadInner q (augmentDiv D *ᵥ v) fHat = -quadInner p v (G *ᵥ fHat) := by
  have h := discrete_gauss_divergence_of_exact_boundary hB v fHat
  rw [hv0, hvN] at h
  linarith

/-! ### Part 3: Second-Order Exact-Duality Staggered Mimetic Operators (`N ≥ 1`) -/

/-- Second-order staggered divergence matrix $\mathbf{D}_2 \in \mathbb{R}^{N \times (N+1)}$
with entries $(v_{i+1} - v_i) / h = N (v_{i+1} - v_i)$. -/
def staggeredDiv2 (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    (N : ℝ) * ((if j = i.succ then (1 : ℝ) else 0) - (if j = i.castSucc then (1 : ℝ) else 0))

theorem staggeredDiv2_def (N : ℕ) :
    staggeredDiv2 N = Matrix.of fun i j ↦
      (N : ℝ) * ((if j = i.succ then (1 : ℝ) else 0) -
        (if j = i.castSucc then (1 : ℝ) else 0)) := by rfl

@[simp, grind =]
theorem staggeredDiv2_apply (N : ℕ) (i : Fin N) (j : Fin (N + 1)) :
    staggeredDiv2 N i j =
      (N : ℝ) * ((if j = i.succ then (1 : ℝ) else 0) -
        (if j = i.castSucc then (1 : ℝ) else 0)) := by rfl

@[simp]
theorem staggeredDiv2_mulVec_apply (N : ℕ) (v : Fin (N + 1) → ℝ) (i : Fin N) :
    (staggeredDiv2 N *ᵥ v) i = (N : ℝ) * (v i.succ - v i.castSucc) := by
  simp only [Matrix.mulVec, dotProduct, staggeredDiv2_apply]
  have hsum : (∑ j : Fin (N + 1),
      (N : ℝ) * ((if j = i.succ then (1 : ℝ) else 0) -
        (if j = i.castSucc then (1 : ℝ) else 0)) * v j) =
      (N : ℝ) * ((∑ j : Fin (N + 1), if j = i.succ then v j else 0) -
        (∑ j : Fin (N + 1), if j = i.castSucc then v j else 0)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  simp

theorem staggeredDiv2_mulVec_eq_div_gridStep {N : ℕ} (hN : 0 < N)
    (v : Fin (N + 1) → ℝ) (i : Fin N) :
    (staggeredDiv2 N *ᵥ v) i = (v i.succ - v i.castSucc) / gridStep N := by
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [staggeredDiv2_mulVec_apply, gridStep_def]
  field_simp [hne]

/-- Second-order staggered gradient matrix $\mathbf{G}_2 \in \mathbb{R}^{(N+1) \times (N+2)}$
using one-sided half-cell differences $2(\hat{f}_1 - \hat{f}_0)/h$ and
$2(\hat{f}_{N+1} - \hat{f}_N)/h$ at the boundaries and centered differences
$(\hat{f}_{j+1} - \hat{f}_j)/h$ at interior nodes. -/
def staggeredGrad2 (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ :=
  Matrix.of fun j k ↦
    let scale : ℝ := if j.1 = 0 ∨ j.1 = N then 2 * (N : ℝ) else (N : ℝ)
    scale * ((if k.1 = j.1 + 1 then (1 : ℝ) else 0) - (if k.1 = j.1 then (1 : ℝ) else 0))

theorem staggeredGrad2_def (N : ℕ) :
    staggeredGrad2 N = Matrix.of fun j k ↦
      let scale : ℝ := if j.1 = 0 ∨ j.1 = N then 2 * (N : ℝ) else (N : ℝ)
      scale * ((if k.1 = j.1 + 1 then (1 : ℝ) else 0) -
        (if k.1 = j.1 then (1 : ℝ) else 0)) := by rfl

@[simp, grind =]
theorem staggeredGrad2_apply (N : ℕ) (j : Fin (N + 1)) (k : Fin (N + 2)) :
    staggeredGrad2 N j k =
      (if j.1 = 0 ∨ j.1 = N then 2 * (N : ℝ) else (N : ℝ)) *
        ((if k.1 = j.1 + 1 then (1 : ℝ) else 0) - (if k.1 = j.1 then (1 : ℝ) else 0)) := by rfl

@[simp]
theorem staggeredGrad2_mulVec_apply (N : ℕ) (fHat : Fin (N + 2) → ℝ) (j : Fin (N + 1)) :
    (staggeredGrad2 N *ᵥ fHat) j =
      (if j.1 = 0 ∨ j.1 = N then 2 * (N : ℝ) else (N : ℝ)) *
        (fHat j.succ - fHat j.castSucc) := by
  simp only [Matrix.mulVec, dotProduct, staggeredGrad2_apply]
  let c : ℝ := if j.1 = 0 ∨ j.1 = N then 2 * (N : ℝ) else (N : ℝ)
  have h1 : ∀ k : Fin (N + 2), (k.1 = j.1 + 1) ↔ (k = j.succ) :=
    fun k ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
  have h2 : ∀ k : Fin (N + 2), (k.1 = j.1) ↔ (k = j.castSucc) :=
    fun k ↦ ⟨fun h ↦ Fin.ext (by simpa [Fin.val_castSucc] using h),
      fun h ↦ by subst h; simp [Fin.val_castSucc]⟩
  simp_rw [h1, h2]
  have hsum : (∑ k : Fin (N + 2),
      c * ((if k = j.succ then (1 : ℝ) else 0) -
        (if k = j.castSucc then (1 : ℝ) else 0)) * fHat k) =
      c * ((∑ k : Fin (N + 2), if k = j.succ then fHat k else 0) -
        (∑ k : Fin (N + 2), if k = j.castSucc then fHat k else 0)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  simp [c]

/-- Second-order cell quadrature weight vector $q_2 \in \mathbb{R}^{N+2}$ with uniform weight
$h$. -/
noncomputable def staggeredQuadQ2 (N : ℕ) : Fin (N + 2) → ℝ :=
  fun _ ↦ gridStep N

theorem staggeredQuadQ2_def (N : ℕ) : staggeredQuadQ2 N = fun _ ↦ gridStep N := by rfl

@[simp, grind =]
theorem staggeredQuadQ2_apply (N : ℕ) (k : Fin (N + 2)) :
    staggeredQuadQ2 N k = gridStep N := by rfl

theorem staggeredQuadQ2_pos {N : ℕ} (hN : 0 < N) (k : Fin (N + 2)) :
    0 < staggeredQuadQ2 N k :=
  gridStep_pos hN

/-- Second-order nodal trapezoidal quadrature weight vector $p_2 \in \mathbb{R}^{N+1}$ with
$h/2$ at endpoints $0, N$ and $h$ at interior nodes. -/
noncomputable def staggeredQuadP2 (N : ℕ) : Fin (N + 1) → ℝ :=
  fun j ↦ if j.1 = 0 ∨ j.1 = N then gridStep N / 2 else gridStep N

theorem staggeredQuadP2_def (N : ℕ) :
    staggeredQuadP2 N =
      fun j ↦ if j.1 = 0 ∨ j.1 = N then gridStep N / 2 else gridStep N := by rfl

@[simp, grind =]
theorem staggeredQuadP2_apply (N : ℕ) (j : Fin (N + 1)) :
    staggeredQuadP2 N j =
      if j.1 = 0 ∨ j.1 = N then gridStep N / 2 else gridStep N := by rfl

theorem staggeredQuadP2_pos {N : ℕ} (hN : 0 < N) (j : Fin (N + 1)) :
    0 < staggeredQuadP2 N j := by
  rw [staggeredQuadP2_apply]
  split_ifs
  · exact half_pos (gridStep_pos hN)
  · exact gridStep_pos hN

/-- Exact mimetic boundary identity for the second-order staggered family: for every $N > 0$,
$Q_2 \hat{\mathbf{D}}_2 + \mathbf{G}_2^T P_2 = \mathbf{B}$. -/
theorem mimeticBoundaryOp_staggered2 {N : ℕ} (hN : 0 < N) :
    mimeticBoundaryOp (staggeredQuadQ2 N) (staggeredQuadP2 N)
      (staggeredDiv2 N) (staggeredGrad2 N) = exactBoundaryMatrix N := by
  ext k j
  have hmul : gridStep N * (N : ℝ) = 1 := gridStep_mul_cancel hN
  let d : ℝ := (if k.1 = j.1 + 1 then (1 : ℝ) else 0) - (if k.1 = j.1 then (1 : ℝ) else 0)
  have hG : staggeredGrad2 N j k * staggeredQuadP2 N j = d := by
    rw [staggeredGrad2_apply, staggeredQuadP2_apply]
    change (if j.1 = 0 ∨ j.1 = N then 2 * (N : ℝ) else (N : ℝ)) * d *
      (if j.1 = 0 ∨ j.1 = N then gridStep N / 2 else gridStep N) = d
    by_cases hj : j.1 = 0 ∨ j.1 = N
    · simp only [hj, ↓reduceIte]
      calc 2 * (N : ℝ) * d * (gridStep N / 2)
        _ = (gridStep N * (N : ℝ)) * d := by ring
        _ = d := by rw [hmul, one_mul]
    · simp only [hj, ↓reduceIte]
      calc (N : ℝ) * d * gridStep N
        _ = (gridStep N * (N : ℝ)) * d := by ring
        _ = d := by rw [hmul, one_mul]
  rw [mimeticBoundaryOp_apply, hG, exactBoundaryMatrix_apply]
  dsimp only [d]
  refine fin_add_two_cases
    (P := fun k ↦ staggeredQuadQ2 N k * augmentDiv (staggeredDiv2 N) k j +
      ((if k.1 = j.1 + 1 then (1 : ℝ) else 0) - (if k.1 = j.1 then (1 : ℝ) else 0)) =
      if k = 0 ∧ j = 0 then -1 else if k = Fin.last (N + 1) ∧ j = Fin.last N then 1 else 0)
    ?_ ?_ ?_ k
  · have h0last : (0 : Fin (N + 2)) ≠ Fin.last (N + 1) := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    have hjnot : ¬(0 = j.1 + 1) := by omega
    have hj0 : (0 = j.1) ↔ (j = 0) :=
      ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
    simp only [staggeredQuadQ2_apply, augmentDiv_zero_row, mul_zero, zero_add, Fin.val_zero,
      hjnot, ↓reduceIte, zero_sub, hj0, true_and, h0last, false_and]
    split_ifs <;> ring
  · intro i
    have hi0 : i.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
    have hiN : i.castSucc.succ ≠ Fin.last (N + 1) := by
      intro h; have hv := congrArg Fin.val h; simp [Fin.val_castSucc] at hv; omega
    have hD : staggeredQuadQ2 N i.castSucc.succ *
        augmentDiv (staggeredDiv2 N) i.castSucc.succ j =
        (if j = i.succ then (1 : ℝ) else 0) - (if j = i.castSucc then (1 : ℝ) else 0) := by
      rw [staggeredQuadQ2_apply, augmentDiv_castSucc_succ_row, staggeredDiv2_apply]
      calc gridStep N * ((N : ℝ) *
          ((if j = i.succ then (1 : ℝ) else 0) - (if j = i.castSucc then (1 : ℝ) else 0)))
        _ = (gridStep N * (N : ℝ)) *
          ((if j = i.succ then (1 : ℝ) else 0) - (if j = i.castSucc then (1 : ℝ) else 0)) := by ring
        _ = _ := by rw [hmul, one_mul]
    rw [hD]
    have hsucc : (i.castSucc.succ.1 = j.1 + 1) ↔ (j = i.castSucc) := by
      constructor
      · intro h
        ext
        simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
        omega
      · rintro rfl
        simp [Fin.val_castSucc]
    have hcast : (i.castSucc.succ.1 = j.1) ↔ (j = i.succ) := by
      constructor
      · intro h
        ext
        simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
        omega
      · rintro rfl
        simp [Fin.val_castSucc]
    simp only [hsucc, hcast, hi0, hiN, false_and, ↓reduceIte]
    ring
  · have hlast0 : (Fin.last (N + 1) : Fin (N + 2)) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    have hjlast : (N + 1 = j.1 + 1) ↔ (j = Fin.last N) :=
      ⟨fun h ↦ Fin.ext (by simp only [Fin.val_last]; omega), fun h ↦ by subst h; simp⟩
    have hjnot : ¬(N + 1 = j.1) := by have := j.isLt; omega
    simp only [staggeredQuadQ2_apply, augmentDiv_last_row, mul_zero, zero_add, Fin.val_last,
      hjlast, hjnot, ↓reduceIte, sub_zero, hlast0, false_and, true_and]

/-- The second-order staggered mimetic operators satisfy exact interior duality for all $N > 0$. -/
theorem hasInteriorDuality_staggered2 {N : ℕ} (hN : 0 < N) :
    HasInteriorDuality (staggeredQuadQ2 N) (staggeredQuadP2 N)
      (staggeredDiv2 N) (staggeredGrad2 N) :=
  hasInteriorDuality_of_eq_exactBoundaryMatrix (mimeticBoundaryOp_staggered2 hN)

/-- Exact discrete conservation law for the second-order staggered divergence operator:
$\langle \hat{\mathbf{D}}_2 v, \mathbf{1} \rangle_{Q_2} = v_N - v_0$. -/
theorem quadInner_staggeredDiv2_one {N : ℕ} (hN : 0 < N) (v : Fin (N + 1) → ℝ) :
    quadInner (staggeredQuadQ2 N) (augmentDiv (staggeredDiv2 N) *ᵥ v) 1 =
      v (Fin.last N) - v 0 := by
  have h := discrete_gauss_divergence_of_exact_boundary (mimeticBoundaryOp_staggered2 hN) v 1
  have hG1 : staggeredGrad2 N *ᵥ (1 : Fin (N + 2) → ℝ) = 0 := by
    ext j
    simp
  rw [hG1, quadInner_zero_right, add_zero] at h
  simpa using h

/-- Exact discrete conservation law for the second-order staggered gradient operator:
$\langle \mathbf{1}, \mathbf{G}_2 \hat{f} \rangle_{P_2} = \hat{f}_{N+1} - \hat{f}_0$. -/
theorem quadInner_one_staggeredGrad2 {N : ℕ} (hN : 0 < N) (fHat : Fin (N + 2) → ℝ) :
    quadInner (staggeredQuadP2 N) 1 (staggeredGrad2 N *ᵥ fHat) =
      fHat (Fin.last (N + 1)) - fHat 0 := by
  have h := discrete_gauss_divergence_of_exact_boundary (mimeticBoundaryOp_staggered2 hN) 1 fHat
  have hD1 : augmentDiv (staggeredDiv2 N) *ᵥ (1 : Fin (N + 1) → ℝ) = 0 := by
    ext k
    refine fin_add_two_cases
      (P := fun k ↦ (augmentDiv (staggeredDiv2 N) *ᵥ (1 : Fin (N + 1) → ℝ)) k = 0)
      (by simp) (fun i ↦ by simp) (by simp) k
  rw [hD1, quadInner_zero_left, zero_add] at h
  simpa using h

/-- Exactness of `staggeredDiv2` on affine functions $x \mapsto a + b x$. -/
theorem staggeredDiv2_mulVec_affine (N : ℕ) (a b : ℝ) (i : Fin N) :
    (staggeredDiv2 N *ᵥ fun j ↦ a + b * gridNode N j) i = b := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel hN
  rw [staggeredDiv2_mulVec_apply]
  simp only [gridNode_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  calc (N : ℝ) * (a + b * (((i.1 : ℝ) + 1) * gridStep N) - (a + b * ((i.1 : ℝ) * gridStep N)))
    _ = b * ((N : ℝ) * gridStep N) := by ring
    _ = b := by rw [hmul, mul_one]

/-- Exactness of `staggeredGrad2` on affine functions $x \mapsto a + b x$ sampled at the extended
cell nodes. -/
theorem staggeredGrad2_mulVec_affine {N : ℕ} (hN : 0 < N) (a b : ℝ) (j : Fin (N + 1)) :
    (staggeredGrad2 N *ᵥ fun k ↦ a + b * extCellNode N k) j = b := by
  have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel hN
  rw [staggeredGrad2_mulVec_apply]
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    let i0 : Fin N := ⟨0, hN⟩
    have hsucc : (0 : Fin (N + 1)).succ = i0.castSucc.succ := by
      ext; simp [i0]
    have hcast : (0 : Fin (N + 1)).castSucc = 0 := by rfl
    rw [hsucc, hcast, extCellNode_castSucc_succ, extCellNode_zero, cellCenter_def]
    simp only [Fin.val_zero, true_or, ↓reduceIte, i0, Nat.cast_zero, zero_add]
    calc 2 * (N : ℝ) * (a + b * (1 / 2 * gridStep N) - (a + b * 0))
      _ = b * ((N : ℝ) * gridStep N) := by ring
      _ = b := by rw [hmul, mul_one]
  · by_cases hjN : j.1 = N
    · have hj_eq : j = Fin.last N := Fin.ext hjN
      subst hj_eq
      let iL : Fin N := ⟨N - 1, by omega⟩
      have hsucc : (Fin.last N).succ = Fin.last (N + 1) := by rfl
      have hcast : (Fin.last N).castSucc = iL.castSucc.succ := by
        ext; simp only [Fin.val_castSucc, Fin.val_last, Fin.val_succ, iL]; omega
      have hiL : ((iL.1 : ℝ) + 1 / 2) * gridStep N = 1 - (1 / 2) * gridStep N := by
        have hN1 : (iL.1 : ℝ) + 1 = N := by
          simp only [iL]
          exact_mod_cast Nat.sub_add_cancel hN
        calc ((iL.1 : ℝ) + 1 / 2) * gridStep N
          _ = ((iL.1 : ℝ) + 1) * gridStep N - (1 / 2) * gridStep N := by ring
          _ = (N : ℝ) * gridStep N - (1 / 2) * gridStep N := by rw [hN1]
          _ = 1 - (1 / 2) * gridStep N := by rw [hmul]
      rw [hsucc, hcast, extCellNode_last, extCellNode_castSucc_succ, cellCenter_def, hiL]
      simp only [Fin.val_last, or_true, ↓reduceIte]
      calc 2 * (N : ℝ) * (a + b * 1 - (a + b * (1 - 1 / 2 * gridStep N)))
        _ = b * ((N : ℝ) * gridStep N) := by ring
        _ = b := by rw [hmul, mul_one]
    · have hj_lt : j.1 < N := by have := j.isLt; omega
      let i1 : Fin N := ⟨j.1, hj_lt⟩
      let i2 : Fin N := ⟨j.1 - 1, by omega⟩
      have hsucc : j.succ = i1.castSucc.succ := by
        ext; simp [i1]
      have hcast : j.castSucc = i2.castSucc.succ := by
        ext; simp only [Fin.val_castSucc, Fin.val_succ, i2]; omega
      have hdiff : (i1.1 : ℝ) - (i2.1 : ℝ) = 1 := by
        have hpos : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
        simp only [i1, i2, Nat.cast_sub hpos, Nat.cast_one]
        ring
      rw [hsucc, hcast, extCellNode_castSucc_succ, extCellNode_castSucc_succ,
        cellCenter_def, cellCenter_def]
      simp only [hj0, hjN, or_self, ↓reduceIte]
      calc (N : ℝ) * (a + b * (((i1.1 : ℝ) + 1 / 2) * gridStep N) -
            (a + b * (((i2.1 : ℝ) + 1 / 2) * gridStep N)))
        _ = b * ((i1.1 : ℝ) - (i2.1 : ℝ)) * ((N : ℝ) * gridStep N) := by ring
        _ = b := by rw [hdiff, hmul]; ring

attribute [nolint defsWithUnderscore] gridStep cellCenter gridNode extCellNode extendCellScalar
  dirichletExtend interiorExtract IsDirichletVec augmentDiv quadInner exactBoundaryMatrix
  mimeticBoundaryOp HasInteriorDuality staggeredDiv2 staggeredGrad2 staggeredQuadQ2 staggeredQuadP2

end Papers.arxiv_2310_04998
