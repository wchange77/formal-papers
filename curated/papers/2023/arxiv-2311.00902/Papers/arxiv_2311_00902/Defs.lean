module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-Driven Model Selections of Second-Order Particle Dynamics via Integrating Gaussian
   Processes with Low-Dimensional Interacting Structures", arXiv:2311.00902 (v1),
   https://arxiv.org/abs/2311.00902. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge

/-!
# Core Particle Dynamics, RKHS Assumptions, and Exploration Measures

This module defines the shared phase-space configurations, radial energy and alignment interaction
force fields, Mercer-kernel RKHS hypotheses, exploration measures $\tilde{\rho}_r^E,
\tilde{\rho}_r^A$, normalized state $L^2(\rho_{\mathbf{Y}})$ squared norm, coercivity condition, and
open-positivity non-degeneracy for `arXiv:2311.00902v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_00902.PosConfig`, `Papers.arxiv_2311_00902.StateConfig`: $N$-agent
  position/velocity configurations in $\mathbb{R}^d$ and joint phase-space snapshots
  $\mathbf{Y} = (\mathbf{X}, \mathbf{V})$.
* `Papers.arxiv_2311_00902.interactionForce`, `Papers.arxiv_2311_00902.interactionForceIcc`,
  `Papers.arxiv_2311_00902.secondOrderRHS`: energy- and alignment-based radial interaction force
  fields $\mathbf{f}_{\boldsymbol{\phi}}(\mathbf{Y})$ and full second-order RHS
  $F_{\boldsymbol{\alpha}}(\mathbf{Y}) + \mathbf{f}_{\boldsymbol{\phi}}(\mathbf{Y})$.
* `Papers.arxiv_2311_00902.IsMercerKernel`, `Papers.arxiv_2311_00902.MercerKernelAssump`:
  Mercer kernel predicate on $[0, R] \times [0, R]$ and bounded-diagonal RKHS assumption.
* `Papers.arxiv_2311_00902.tildeRhoE`, `Papers.arxiv_2311_00902.tildeRhoA`,
  `Papers.arxiv_2311_00902.stateL2NormSq`, `Papers.arxiv_2311_00902.SatisfiesCoercivity`,
  `Papers.arxiv_2311_00902.IsNonDegeneratePairMeasure`: weighted pairwise-distance exploration
  measures $\tilde{\rho}_r^E, \tilde{\rho}_r^A$, normalized state $L^2(\rho_{\mathbf{Y}})$ squared
  norm, RKHS coercivity condition, and open-positivity non-degeneracy on $[0, R]^2$.

## Source correspondence

* Equations `\label{eq:2ndOrder}` (`ms.tex:454–456`), `\label{eq:2ndOrder_compact}`
  (`ms.tex:461–466`), `\label{normed}` (`ms.tex:601–603`), `\label{secondorder}` (`ms.tex:921–923`),
  `\label{eq:pairdistances}` (`ms.tex:931–934`), and `\label{def1}`–`\label{def2}`
  (`ms.tex:985–990`).
* `\label{assump1}` (`ms.tex:937–940`), `\label{coercivityrkhs}` (`ms.tex:996–1002`), and
  `\label{assump2}` (`ms.tex:1021–1023`).
* See `Papers/arxiv_2311_00902/README.md` (`## Formalization Notes`) for mathematical notes on
  `Representer.lean` and `IllPosedness.lean`.
-/

public section

namespace Papers.arxiv_2311_00902

open MeasureTheory
open scoped RealInnerProductSpace Matrix ENNReal

/-! ### Configuration and trajectory index types -/

/-- Configuration of $N$ vectors in $\mathbb{R}^d$, used for $N$-agent positions $\mathbf{X}$ or
velocities $\mathbf{V}$. -/
abbrev PosConfig (d N : ℕ) : Type := Fin N → EuclideanSpace ℝ (Fin d)

/-- Joint phase-space snapshot $\mathbf{Y} = (\mathbf{X}, \mathbf{V}) \in \mathbb{R}^{2dN}$ of $N$
agents in $\mathbb{R}^d$. -/
abbrev StateConfig (d N : ℕ) : Type := PosConfig d N × PosConfig d N

/-- Flat coordinate index $(i, a)$ for a single $N$-agent snapshot in $\mathbb{R}^{dN}$. -/
abbrev SnapIdx (N d : ℕ) : Type := Fin N × Fin d

/-- Flat coordinate index $(m, l, i, a)$ for $M$ trajectories, $L$ observation times, $N$ agents,
and $d$ spatial coordinates in $\mathbb{R}^{dNML}$. -/
abbrev TrajIdx (M L N d : ℕ) : Type := Fin M × Fin L × Fin N × Fin d

/-- Ordered agent-pair index $(m, l, i, j)$ across $M$ trajectories and $L$ observation times in
$\mathbb{R}^{MLN^2}$. -/
abbrev TrajPairIdx (M L N : ℕ) : Type := Fin M × Fin L × Fin N × Fin N

/-! ### Pairwise differences, distances, and interaction force fields -/

/-- Pairwise difference vector $\mathbf{r}_{ij}^{\mathbf{x}} = \mathbf{x}_j - \mathbf{x}_i \in
\mathbb{R}^d$. -/
def pairDiff {d N : ℕ} (X : PosConfig d N) (i j : Fin N) : EuclideanSpace ℝ (Fin d) :=
  X j - X i

theorem pairDiff_def {d N : ℕ} (X : PosConfig d N) :
    pairDiff X = fun i j ↦ X j - X i := by rfl

@[simp]
theorem pairDiff_apply {d N : ℕ} (X : PosConfig d N) (i j : Fin N) :
    pairDiff X i j = X j - X i := by rfl

theorem pairDiff_self {d N : ℕ} (X : PosConfig d N) (i : Fin N) :
    pairDiff X i i = 0 := by simp [pairDiff_apply]

/-- Pairwise Euclidean distance $r_{ij}^{\mathbf{x}} = \|\mathbf{x}_j - \mathbf{x}_i\| \ge 0$. -/
noncomputable def pairDist {d N : ℕ} (X : PosConfig d N) (i j : Fin N) : ℝ :=
  ‖X j - X i‖

theorem pairDist_def {d N : ℕ} (X : PosConfig d N) :
    pairDist X = fun i j ↦ ‖X j - X i‖ := by rfl

@[simp]
theorem pairDist_apply {d N : ℕ} (X : PosConfig d N) (i j : Fin N) :
    pairDist X i j = ‖X j - X i‖ := by rfl

theorem pairDist_self {d N : ℕ} (X : PosConfig d N) (i : Fin N) :
    pairDist X i i = 0 := by simp [pairDist_apply]

theorem pairDist_nonneg {d N : ℕ} (X : PosConfig d N) (i j : Fin N) :
    0 ≤ pairDist X i j := by
  rw [pairDist_apply]
  exact norm_nonneg _

theorem pairDist_symm {d N : ℕ} (X : PosConfig d N) (i j : Fin N) :
    pairDist X i j = pairDist X j i := by
  simp only [pairDist_apply]
  exact norm_sub_rev (X j) (X i)

/-- Domain guard stating that all pairwise Euclidean distances of `X` lie in $[0, R]$. -/
def PairDistBounded {d N : ℕ} (R : ℝ) (X : PosConfig d N) : Prop :=
  ∀ i j : Fin N, ‖X j - X i‖ ≤ R

theorem pairDistBounded_def {d N : ℕ} (R : ℝ) (X : PosConfig d N) :
    PairDistBounded R X = (∀ i j : Fin N, ‖X j - X i‖ ≤ R) := by rfl

@[simp]
theorem pairDistBounded_iff {d N : ℕ} {R : ℝ} {X : PosConfig d N} :
    PairDistBounded R X ↔ ∀ i j : Fin N, ‖X j - X i‖ ≤ R := by rfl

/-- Pairwise distance valued in `Set.Icc (0 : ℝ) R` (clamped outside $[0, R]$ for totality, and
equal to `‖X j - X i‖` whenever `PairDistBounded R X` holds). -/
noncomputable def pairDistIcc {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (X : PosConfig d N)
    (i j : Fin N) : Set.Icc (0 : ℝ) R :=
  Set.projIcc 0 R hR ‖X j - X i‖

theorem pairDistIcc_def {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (X : PosConfig d N) :
    pairDistIcc R hR X = fun i j ↦ Set.projIcc 0 R hR ‖X j - X i‖ := by rfl

@[simp]
theorem pairDistIcc_apply {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (X : PosConfig d N) (i j : Fin N) :
    pairDistIcc R hR X i j = Set.projIcc 0 R hR ‖X j - X i‖ := by rfl

theorem pairDistIcc_coe_of_bounded {d N : ℕ} {R : ℝ} (hR : 0 ≤ R) {X : PosConfig d N}
    (hX : PairDistBounded R X) (i j : Fin N) :
    (pairDistIcc R hR X i j : ℝ) = ‖X j - X i‖ := by
  rw [pairDistIcc_apply, Set.projIcc_of_mem hR ⟨norm_nonneg _, hX i j⟩]

theorem pairDistIcc_self {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (X : PosConfig d N) (i : Fin N) :
    pairDistIcc R hR X i i = ⟨0, Set.left_mem_Icc.mpr hR⟩ := by
  simp [pairDistIcc_apply]

/-- Energy-based radial interaction force $\mathbf{f}_{\phi^E}(\mathbf{X})$,
with $i$-th block $\frac{1}{N}\sum_{j=1}^N \phi^E(\|\mathbf{x}_j - \mathbf{x}_i\|)(\mathbf{x}_j -
\mathbf{x}_i)$. -/
noncomputable def energyForce {d N : ℕ} (φE : ℝ → ℝ) (X : PosConfig d N) : PosConfig d N :=
  fun i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, φE ‖X j - X i‖ • (X j - X i)

theorem energyForce_def {d N : ℕ} (φE : ℝ → ℝ) (X : PosConfig d N) :
    energyForce φE X = fun i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, φE ‖X j - X i‖ • (X j - X i) := by rfl

@[simp]
theorem energyForce_apply {d N : ℕ} (φE : ℝ → ℝ) (X : PosConfig d N) (i : Fin N) :
    energyForce φE X i = (N : ℝ)⁻¹ • ∑ j : Fin N, φE ‖X j - X i‖ • (X j - X i) := by rfl

/-- Alignment-based radial interaction force $\mathbf{f}_{\phi^A}(\mathbf{Y})$, with $i$-th
block $\frac{1}{N}\sum_{j=1}^N \phi^A(\|\mathbf{x}_j -
\mathbf{x}_i\|)(\mathbf{v}_j - \mathbf{v}_i)$. -/
noncomputable def alignmentForce {d N : ℕ} (φA : ℝ → ℝ) (Y : StateConfig d N) : PosConfig d N :=
  fun i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, φA ‖Y.1 j - Y.1 i‖ • (Y.2 j - Y.2 i)

theorem alignmentForce_def {d N : ℕ} (φA : ℝ → ℝ) (Y : StateConfig d N) :
    alignmentForce φA Y =
      fun i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, φA ‖Y.1 j - Y.1 i‖ • (Y.2 j - Y.2 i) := by rfl

@[simp]
theorem alignmentForce_apply {d N : ℕ} (φA : ℝ → ℝ) (Y : StateConfig d N) (i : Fin N) :
    alignmentForce φA Y i =
      (N : ℝ)⁻¹ • ∑ j : Fin N, φA ‖Y.1 j - Y.1 i‖ • (Y.2 j - Y.2 i) := by rfl

/-- Combined energy- and alignment-based interaction force field
$\mathbf{f}_{\boldsymbol{\phi}}(\mathbf{Y}) = \mathbf{f}_{\phi^E}(\mathbf{X}) +
\mathbf{f}_{\phi^A}(\mathbf{Y})$. -/
noncomputable def interactionForce {d N : ℕ} (φE φA : ℝ → ℝ) (Y : StateConfig d N) :
    PosConfig d N :=
  fun i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N,
    (φE ‖Y.1 j - Y.1 i‖ • (Y.1 j - Y.1 i) + φA ‖Y.1 j - Y.1 i‖ • (Y.2 j - Y.2 i))

theorem interactionForce_def {d N : ℕ} (φE φA : ℝ → ℝ) (Y : StateConfig d N) :
    interactionForce φE φA Y = fun i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N,
      (φE ‖Y.1 j - Y.1 i‖ • (Y.1 j - Y.1 i) + φA ‖Y.1 j - Y.1 i‖ • (Y.2 j - Y.2 i)) := by rfl

@[simp]
theorem interactionForce_apply {d N : ℕ} (φE φA : ℝ → ℝ) (Y : StateConfig d N) (i : Fin N) :
    interactionForce φE φA Y i = (N : ℝ)⁻¹ • ∑ j : Fin N,
      (φE ‖Y.1 j - Y.1 i‖ • (Y.1 j - Y.1 i) + φA ‖Y.1 j - Y.1 i‖ • (Y.2 j - Y.2 i)) := by rfl

theorem interactionForce_eq_add {d N : ℕ} (φE φA : ℝ → ℝ) (Y : StateConfig d N) :
    interactionForce φE φA Y = energyForce φE Y.1 + alignmentForce φA Y := by
  ext i a
  simp [Finset.sum_add_distrib, smul_add]

theorem interactionForce_apply_erase_self {d N : ℕ} (φE φA : ℝ → ℝ) (Y : StateConfig d N)
    (i : Fin N) :
    interactionForce φE φA Y i = (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
      (φE ‖Y.1 j - Y.1 i‖ • (Y.1 j - Y.1 i) + φA ‖Y.1 j - Y.1 i‖ • (Y.2 j - Y.2 i)) := by
  rw [interactionForce_apply]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp

/-- Interaction force field evaluated on kernels $\phi^E, \phi^A : [0, R] \to \mathbb{R}$ via
`pairDistIcc R hR`. -/
noncomputable def interactionForceIcc {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) : PosConfig d N :=
  fun i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N,
    (φE (pairDistIcc R hR Y.1 i j) • (Y.1 j - Y.1 i) +
      φA (pairDistIcc R hR Y.1 i j) • (Y.2 j - Y.2 i))

theorem interactionForceIcc_def {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) :
    interactionForceIcc R hR φE φA Y = fun i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N,
      (φE (pairDistIcc R hR Y.1 i j) • (Y.1 j - Y.1 i) +
        φA (pairDistIcc R hR Y.1 i j) • (Y.2 j - Y.2 i)) := by rfl

@[simp]
theorem interactionForceIcc_apply {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) (i : Fin N) :
    interactionForceIcc R hR φE φA Y i = (N : ℝ)⁻¹ • ∑ j : Fin N,
      (φE (pairDistIcc R hR Y.1 i j) • (Y.1 j - Y.1 i) +
        φA (pairDistIcc R hR Y.1 i j) • (Y.2 j - Y.2 i)) := by rfl

theorem interactionForceIcc_apply_erase_self {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) (i : Fin N) :
    interactionForceIcc R hR φE φA Y i = (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
      (φE (pairDistIcc R hR Y.1 i j) • (Y.1 j - Y.1 i) +
        φA (pairDistIcc R hR Y.1 i j) • (Y.2 j - Y.2 i)) := by
  rw [interactionForceIcc_apply]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp

theorem interactionForceIcc_comp_val_of_bounded {d N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (φE φA : ℝ → ℝ) {Y : StateConfig d N} (hY : PairDistBounded R Y.1) :
    interactionForceIcc R hR (fun r ↦ φE r.1) (fun r ↦ φA r.1) Y = interactionForce φE φA Y := by
  ext i a
  simp only [interactionForceIcc_apply, interactionForce_apply,
    pairDistIcc_coe_of_bounded hR hY]

/-- Compact right-hand side $F_{\boldsymbol{\alpha}}(\mathbf{Y}) +
\mathbf{f}_{\boldsymbol{\phi}}(\mathbf{Y})$ of the general second-order particle system
`\label{eq:2ndOrder_compact}`. -/
noncomputable def secondOrderRHS {d N : ℕ} (Fα : StateConfig d N → PosConfig d N)
    (R : ℝ) (hR : 0 ≤ R) (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) : PosConfig d N :=
  Fα Y + interactionForceIcc R hR φE φA Y

theorem secondOrderRHS_def {d N : ℕ} (Fα : StateConfig d N → PosConfig d N)
    (R : ℝ) (hR : 0 ≤ R) (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) :
    secondOrderRHS Fα R hR φE φA Y = Fα Y + interactionForceIcc R hR φE φA Y := by rfl

@[simp]
theorem secondOrderRHS_apply {d N : ℕ} (Fα : StateConfig d N → PosConfig d N)
    (R : ℝ) (hR : 0 ≤ R) (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) (i : Fin N) :
    secondOrderRHS Fα R hR φE φA Y i = Fα Y i + interactionForceIcc R hR φE φA Y i := by rfl

/-! ### Mercer kernel and RKHS assumptions -/

/-- A kernel $K : [0, R] \times [0, R] \to \mathbb{R}$ is a Mercer kernel (`ms.tex:613`) if it is
continuous on $[0, R] \times [0, R]$ and positive semidefinite (which over $\mathbb{R}$ includes
symmetry $K(r, r') = K(r', r)$ and finite Gram positive semidefiniteness). -/
def IsMercerKernel (R : ℝ) (K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ) : Prop :=
  Continuous (Function.uncurry K) ∧ Matrix.PosSemidef K

theorem isMercerKernel_def (R : ℝ) (K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ) :
    IsMercerKernel R K = (Continuous (Function.uncurry K) ∧ Matrix.PosSemidef K) := by rfl

@[simp]
theorem isMercerKernel_iff {R : ℝ} {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ} :
    IsMercerKernel R K ↔ Continuous (Function.uncurry K) ∧ Matrix.PosSemidef K := by rfl

theorem IsMercerKernel.symm {R : ℝ} {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hK : IsMercerKernel R K) (r r' : Set.Icc (0 : ℝ) R) :
    K r r' = K r' r := by
  simpa using (hK.2.isHermitian.apply r' r)

theorem IsMercerKernel.diag_nonneg {R : ℝ} {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hK : IsMercerKernel R K) (r : Set.Icc (0 : ℝ) R) :
    0 ≤ K r r :=
  hK.2.diag_nonneg

theorem IsMercerKernel.bddAbove_diag {R : ℝ}
    {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ} (hK : IsMercerKernel R K) :
    BddAbove (Set.range fun r : Set.Icc (0 : ℝ) R ↦ K r r) := by
  have hCont : Continuous (fun r : Set.Icc (0 : ℝ) R ↦ K r r) :=
    hK.1.comp (continuous_id.prodMk continuous_id)
  rw [← Set.image_univ]
  exact (isCompact_univ.image hCont).bddAbove

/-- Two-kernel Mercer RKHS hypothesis bundle corresponding to `\label{assump1}`
(`ms.tex:937–940`): $R > 0$, $K^E, K^A$ are Mercer kernels on $[0, R] \times [0, R]$ representing
the scalar-valued RKHSs `HE` and `HA`, so their diagonals are bounded above on $[0, R]$. -/
def MercerKernelAssump (R : ℝ)
    (HE HA : Type*) [NormedAddCommGroup HE] [InnerProductSpace ℝ HE] [CompleteSpace HE]
    [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
    [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ) : Prop :=
  0 < R ∧ IsMercerKernel R KE ∧ IsMercerKernel R KA ∧
    RKHS.IsScalarIdKernel HE KE ∧ RKHS.IsScalarIdKernel HA KA

theorem mercerKernelAssump_def (R : ℝ)
    (HE HA : Type*) [NormedAddCommGroup HE] [InnerProductSpace ℝ HE] [CompleteSpace HE]
    [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
    [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ) :
    MercerKernelAssump R HE HA KE KA =
      (0 < R ∧ IsMercerKernel R KE ∧ IsMercerKernel R KA ∧
        RKHS.IsScalarIdKernel HE KE ∧ RKHS.IsScalarIdKernel HA KA) := by rfl

@[simp]
theorem mercerKernelAssump_iff {R : ℝ}
    {HE HA : Type*} [NormedAddCommGroup HE] [InnerProductSpace ℝ HE] [CompleteSpace HE]
    [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
    [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ} :
    MercerKernelAssump R HE HA KE KA ↔
      0 < R ∧ IsMercerKernel R KE ∧ IsMercerKernel R KA ∧
        RKHS.IsScalarIdKernel HE KE ∧ RKHS.IsScalarIdKernel HA KA := by rfl

/-! ### Exploration measures, state $L^2$ norm, coercivity, and non-degeneracy -/

/-- Energy exploration measure $\tilde{\rho}_r^E$ on $[0, R]$ (`\label{def1}`, `ms.tex:986`):
$\int h \, d\tilde{\rho}_r^E = \frac{1}{N(N-1)}\sum_{i \ne j}\int h(r_{ij}^{\mathbf{X}})
(r_{ij}^{\mathbf{X}})^2 \, d\rho_{\mathbf{X}}$. -/
noncomputable def tildeRhoE {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (ρX : Measure (PosConfig d N)) :
    Measure (Set.Icc (0 : ℝ) R) :=
  ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞))⁻¹ •
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
      (ρX.withDensity fun X ↦ ENNReal.ofReal (‖X p.2 - X p.1‖ ^ 2)).map
        (fun X ↦ pairDistIcc R hR X p.1 p.2)

theorem tildeRhoE_def {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (ρX : Measure (PosConfig d N)) :
    tildeRhoE R hR ρX =
      ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞))⁻¹ •
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          (ρX.withDensity fun X ↦ ENNReal.ofReal (‖X p.2 - X p.1‖ ^ 2)).map
            (fun X ↦ pairDistIcc R hR X p.1 p.2) := by rfl

/-- Alignment exploration measure $\tilde{\rho}_r^A$ on $[0, R]$ (`\label{def2}`, `ms.tex:989`):
$\int h \, d\tilde{\rho}_r^A = \frac{1}{N(N-1)}\sum_{i \ne j}\int h(r_{ij}^{\mathbf{X}})
(r_{ij}^{\mathbf{V}})^2 \, d\rho_{\mathbf{Y}}$. -/
noncomputable def tildeRhoA {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (ρY : Measure (StateConfig d N)) :
    Measure (Set.Icc (0 : ℝ) R) :=
  ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞))⁻¹ •
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
      (ρY.withDensity fun Y ↦ ENNReal.ofReal (‖Y.2 p.2 - Y.2 p.1‖ ^ 2)).map
        (fun Y ↦ pairDistIcc R hR Y.1 p.1 p.2)

theorem tildeRhoA_def {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (ρY : Measure (StateConfig d N)) :
    tildeRhoA R hR ρY =
      ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞))⁻¹ •
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          (ρY.withDensity fun Y ↦ ENNReal.ofReal (‖Y.2 p.2 - Y.2 p.1‖ ^ 2)).map
            (fun Y ↦ pairDistIcc R hR Y.1 p.1 p.2) := by rfl

/-- Normalized squared $L^2(\rho_{\mathbf{Y}})$ norm `\label{normed}` (`ms.tex:601–603`):
$\|\mathbf{g}\|_{L^2(\rho_{\mathbf{Y}})}^2 =
\frac{1}{N}\int \sum_{i=1}^N \|\mathbf{g}_i(\mathbf{y})\|^2 \, d\rho_{\mathbf{Y}}(\mathbf{y})$. -/
noncomputable def stateL2NormSq {d N : ℕ} (ρY : Measure (StateConfig d N))
    (g : StateConfig d N → PosConfig d N) : ℝ :=
  (N : ℝ)⁻¹ * ∫ Y, (∑ i : Fin N, ‖g Y i‖ ^ 2) ∂ρY

theorem stateL2NormSq_def {d N : ℕ} (ρY : Measure (StateConfig d N))
    (g : StateConfig d N → PosConfig d N) :
    stateL2NormSq ρY g = (N : ℝ)⁻¹ * ∫ Y, (∑ i : Fin N, ‖g Y i‖ ^ 2) ∂ρY := by rfl

@[simp]
theorem stateL2NormSq_apply {d N : ℕ} (ρY : Measure (StateConfig d N))
    (g : StateConfig d N → PosConfig d N) :
    stateL2NormSq ρY g = (N : ℝ)⁻¹ * ∫ Y, (∑ i : Fin N, ‖g Y i‖ ^ 2) ∂ρY := by rfl

/-- Coercivity condition `\label{coercivityrkhs}` (`ms.tex:996–1002`): for $N \ge 2$ agents with
finite exploration measures $\tilde{\rho}_r^E, \tilde{\rho}_r^A$ (equivalently, finite pairwise
second moments under $\rho_{\mathbf{Y}}$), there exist constants
$c_{\mathcal{H}_{K^E}}, c_{\mathcal{H}_{K^A}} > 0$ such that for all
$(\varphi^E, \varphi^A) \in \mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$, all $L^2$ integrands are
integrable and
$\|\mathbf{f}_{\boldsymbol{\varphi}}\|_{L^2(\rho_{\mathbf{Y}})}^2 \ge
c_{\mathcal{H}_{K^E}} \|\varphi^E\|_{L^2(\tilde{\rho}_r^E)}^2 +
c_{\mathcal{H}_{K^A}} \|\varphi^A\|_{L^2(\tilde{\rho}_r^A)}^2$. -/
def SatisfiesCoercivity {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (HE HA : Type*) [NormedAddCommGroup HE] [InnerProductSpace ℝ HE]
    [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
    [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
    (ρY : Measure (StateConfig d N)) : Prop :=
  2 ≤ N ∧
    IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst)) ∧
    IsFiniteMeasure (tildeRhoA R hR ρY) ∧
    ∃ cE > 0, ∃ cA > 0, ∀ (φE : HE) (φA : HA),
      Integrable (fun r ↦ (φE r) ^ 2) (tildeRhoE R hR (ρY.map Prod.fst)) ∧
      Integrable (fun r ↦ (φA r) ^ 2) (tildeRhoA R hR ρY) ∧
      Integrable (fun Y ↦ ∑ i : Fin N, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2) ρY ∧
      cE * (∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
          cA * (∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY) ≤
        stateL2NormSq ρY (interactionForceIcc R hR φE φA)

theorem satisfiesCoercivity_def {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (HE HA : Type*) [NormedAddCommGroup HE] [InnerProductSpace ℝ HE]
    [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
    [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
    (ρY : Measure (StateConfig d N)) :
    SatisfiesCoercivity R hR HE HA ρY =
      (2 ≤ N ∧
        IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst)) ∧
        IsFiniteMeasure (tildeRhoA R hR ρY) ∧
        ∃ cE > 0, ∃ cA > 0, ∀ (φE : HE) (φA : HA),
          Integrable (fun r ↦ (φE r) ^ 2) (tildeRhoE R hR (ρY.map Prod.fst)) ∧
          Integrable (fun r ↦ (φA r) ^ 2) (tildeRhoA R hR ρY) ∧
          Integrable (fun Y ↦ ∑ i : Fin N, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2) ρY ∧
          cE * (∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
              cA * (∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY) ≤
            stateL2NormSq ρY (interactionForceIcc R hR φE φA)) := by rfl

theorem satisfiesCoercivity_iff {d N : ℕ} {R : ℝ} {hR : 0 ≤ R}
    {HE HA : Type*} [NormedAddCommGroup HE] [InnerProductSpace ℝ HE]
    [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
    [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
    {ρY : Measure (StateConfig d N)} :
    SatisfiesCoercivity R hR HE HA ρY ↔
      2 ≤ N ∧
        IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst)) ∧
        IsFiniteMeasure (tildeRhoA R hR ρY) ∧
        ∃ cE > 0, ∃ cA > 0, ∀ (φE : HE) (φA : HA),
          Integrable (fun r ↦ (φE r) ^ 2) (tildeRhoE R hR (ρY.map Prod.fst)) ∧
          Integrable (fun r ↦ (φA r) ^ 2) (tildeRhoA R hR ρY) ∧
          Integrable (fun Y ↦ ∑ i : Fin N, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2) ρY ∧
          cE * (∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
              cA * (∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY) ≤
            stateL2NormSq ρY (interactionForceIcc R hR φE φA) := by rfl

/-- Non-degeneracy of $\tilde{\rho}_r = \tilde{\rho}_r^E \times \tilde{\rho}_r^A$ on
$[0, R] \times [0, R]$ (`\label{assump2}`, `ms.tex:1021–1023`), expressed canonically via
`Measure.IsOpenPosMeasure` on `(tildeRhoE R hR (ρY.map Prod.fst)).prod (tildeRhoA R hR ρY)`. -/
def IsNonDegeneratePairMeasure {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N)) : Prop :=
  ((tildeRhoE R hR (ρY.map Prod.fst)).prod (tildeRhoA R hR ρY)).IsOpenPosMeasure

theorem isNonDegeneratePairMeasure_def {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N)) :
    IsNonDegeneratePairMeasure R hR ρY =
      ((tildeRhoE R hR (ρY.map Prod.fst)).prod (tildeRhoA R hR ρY)).IsOpenPosMeasure := by rfl

@[simp]
theorem isNonDegeneratePairMeasure_iff {d N : ℕ} {R : ℝ} {hR : 0 ≤ R}
    {ρY : Measure (StateConfig d N)} :
    IsNonDegeneratePairMeasure R hR ρY ↔
      ((tildeRhoE R hR (ρY.map Prod.fst)).prod (tildeRhoA R hR ρY)).IsOpenPosMeasure := by rfl

end Papers.arxiv_2311_00902
