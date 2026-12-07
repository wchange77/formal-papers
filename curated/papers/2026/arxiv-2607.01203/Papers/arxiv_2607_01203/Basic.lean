module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Fang, Keyi Shen, Anutam Srinivasan,
   Glen Chou, "GPU-Parallel Linearization Error Bounds for Real-Time Robust Optimal Control of
   Nonlinear and Neural Network Dynamics", arXiv:2607.01203 (v1),
   https://arxiv.org/abs/2607.01203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Carriers, Zonotopes, and Nonlinear Control Preliminaries

Shared definitions and foundational lemmas for `arXiv:2607.01203v1`:
- Multi-dimensional interval boxes (`Box`) built on `NumericalAnalysis.RealInterval`, interval
  vector arithmetic, and exact box inclusions.
- Unit $\ell_\infty$-ball $\mathcal{E}_n$, shifted symmetric zonotopes $c \oplus G \mathcal{E}_d$,
  bridged to `Convex.zonotope`, together with row-wise $\ell_1$ dual-norm bounds via
  `Matrix.rowL1Norm`.
- Uncertain nonlinear discrete-time dynamics, causal control policy rollouts, exact closed-loop
  reachable sets $\Omega_k$, nominal trajectories, first-order LTV approximations $(A_k, B_k, E_k)$,
  and Lagrange / disturbance linearization error decomposition
  $d_k = E_k w_k + r_k^{\mathrm{lin}} + r_k^{\mathrm{dist}}$.

## Main declarations

- `Papers.arxiv_2607_01203.Box`, `boxMem`, `boxSet`, `boxSubset`, `centerRadiusBox`,
  `intervalSum`.
- `Papers.arxiv_2607_01203.unitBall`, `zonoSet`, `zonoSet_eq_translate_convexZonotope`,
  `abs_mulVec_le_rowL1Norm_of_mem_unitBall`, `mem_centerRadiusBox_of_mem_zonoSet`.
- `Papers.arxiv_2607_01203.concatStateInput`, `splitState`, `splitInput`,
  `causalRollout`, `reachableSet`, `reachableStateSet`, `reachableInputSet`.
- `Papers.arxiv_2607_01203.linearizationA`, `linearizationB`,
  `taylorRemainderVec`, `linError`, `distError`, `residualError`, `totalError`.

## Source correspondence

From `arxiv.tex` (`arXiv:2607.01203v1`, Section 3):
- `\label{eq:nmpc_dynamics}` (`causalRollout`).
- `\label{eq:reach}` (`reachableSet`, `reachableStateSet`, `reachableInputSet`).
- `\label{eq:linearizations}` (`linearizationA`, `linearizationB`).
- `\label{eq:linearization_error}` (`totalError`, `distError`, `linError`, `residualError`).
- `\label{eq:linear_error_def}` (`taylorRemainderVec`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01203

open scoped Pointwise Matrix

/-! ### Interval boxes and multi-dimensional interval arithmetic -/

/-- An `n`-dimensional closed real interval box in $\mathbb{I}_n$, given coordinatewise by
`NumericalAnalysis.RealInterval`. -/
abbrev Box (n : ℕ) : Type := Fin n → NumericalAnalysis.RealInterval

/-- Coordinatewise membership in a box `I : Box n`. -/
def boxMem {n : ℕ} (I : Box n) (x : Fin n → ℝ) : Prop :=
  ∀ i, (I i).mem (x i)

theorem boxMem_def {n : ℕ} (I : Box n) (x : Fin n → ℝ) :
    boxMem I x = ∀ i, (I i).mem (x i) := by rw [boxMem]

@[simp, grind =]
lemma boxMem_iff {n : ℕ} {I : Box n} {x : Fin n → ℝ} :
    boxMem I x ↔ ∀ i, (I i).mem (x i) := by rw [boxMem]

/-- Set realization `{x | boxMem I x}` of a box `I : Box n`. -/
def boxSet {n : ℕ} (I : Box n) : Set (Fin n → ℝ) :=
  {x | boxMem I x}

theorem boxSet_def {n : ℕ} (I : Box n) : boxSet I = {x | boxMem I x} := by rw [boxSet]

@[simp, grind =]
lemma mem_boxSet_iff {n : ℕ} {I : Box n} {x : Fin n → ℝ} :
    x ∈ boxSet I ↔ boxMem I x := by rw [boxSet]; rfl

/-- Box realization equals `Set.Icc` of coordinatewise lower and upper bounds. -/
theorem boxSet_eq_Icc {n : ℕ} (I : Box n) :
    boxSet I = Set.Icc (fun i ↦ (I i).lo) (fun i ↦ (I i).hi) := by
  ext x
  simp only [mem_boxSet_iff, boxMem_iff, NumericalAnalysis.RealInterval.mem_def,
    Set.mem_Icc, Pi.le_def]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩

/-- Componentwise inclusion of boxes: `I` is enclosed in `J`. -/
def boxSubset {n : ℕ} (I J : Box n) : Prop :=
  ∀ i, (J i).lo ≤ (I i).lo ∧ (I i).hi ≤ (J i).hi

theorem boxSubset_def {n : ℕ} (I J : Box n) :
    boxSubset I J = ∀ i, (J i).lo ≤ (I i).lo ∧ (I i).hi ≤ (J i).hi := by rw [boxSubset]

@[simp, grind =]
lemma boxSubset_iff {n : ℕ} {I J : Box n} :
    boxSubset I J ↔ ∀ i, (J i).lo ≤ (I i).lo ∧ (I i).hi ≤ (J i).hi := by rw [boxSubset]

theorem boxMem_of_boxSubset {n : ℕ} {I J : Box n} {x : Fin n → ℝ}
    (hIJ : boxSubset I J) (hx : boxMem I x) : boxMem J x :=
  fun i ↦ NumericalAnalysis.RealInterval.mem_of_le ((boxSubset_iff.mp hIJ) i).1
    ((boxSubset_iff.mp hIJ) i).2 (hx i)

theorem boxSet_subset_of_boxSubset {n : ℕ} {I J : Box n} (hIJ : boxSubset I J) :
    boxSet I ⊆ boxSet J :=
  fun _ hx ↦ boxMem_of_boxSubset hIJ hx

/-- Lower corner vector of a box `I : Box n`. -/
def boxLo {n : ℕ} (I : Box n) : Fin n → ℝ := fun i ↦ (I i).lo

/-- Upper corner vector of a box `I : Box n`. -/
def boxHi {n : ℕ} (I : Box n) : Fin n → ℝ := fun i ↦ (I i).hi

@[simp, grind =]
lemma boxLo_apply {n : ℕ} (I : Box n) (i : Fin n) : boxLo I i = (I i).lo := by rw [boxLo]

@[simp, grind =]
lemma boxHi_apply {n : ℕ} (I : Box n) (i : Fin n) : boxHi I i = (I i).hi := by rw [boxHi]

theorem boxLo_mem {n : ℕ} (I : Box n) : boxMem I (boxLo I) :=
  fun i ↦ (I i).mem_lo

theorem boxHi_mem {n : ℕ} (I : Box n) : boxMem I (boxHi I) :=
  fun i ↦ (I i).mem_hi

/-- A box `I : Box n` is compact in `Fin n → ℝ`. -/
theorem isCompact_boxSet {n : ℕ} (I : Box n) : IsCompact (boxSet I) := by
  rw [boxSet_eq_Icc]
  exact isCompact_Icc

/-- A box `I : Box n` is nonempty in `Fin n → ℝ`. -/
theorem nonempty_boxSet {n : ℕ} (I : Box n) : (boxSet I).Nonempty :=
  ⟨boxLo I, boxLo_mem I⟩

/-- A box `I : Box n` is convex over `ℝ`. -/
theorem convex_boxSet {n : ℕ} (I : Box n) : Convex ℝ (boxSet I) := by
  rw [boxSet_eq_Icc]
  exact convex_Icc _ _

/-- Symmetric coordinatewise box `c +ᵥ diag(σ) [-1, 1]^n` given center `c` and nonneg radius `σ`. -/
def centerRadiusBox {n : ℕ} (c : Fin n → ℝ) (σ : Fin n → ℝ) (hσ : ∀ i, 0 ≤ σ i) : Box n :=
  fun i ↦ NumericalAnalysis.RealInterval.ofMidRad (c i) (σ i) (hσ i)

theorem centerRadiusBox_def {n : ℕ} (c σ : Fin n → ℝ) (hσ : ∀ i, 0 ≤ σ i) :
    centerRadiusBox c σ hσ =
      fun i ↦ NumericalAnalysis.RealInterval.ofMidRad (c i) (σ i) (hσ i) := by
  funext i; rw [centerRadiusBox]

@[simp, grind =]
lemma centerRadiusBox_apply {n : ℕ} (c σ : Fin n → ℝ) (hσ : ∀ i, 0 ≤ σ i) (i : Fin n) :
    centerRadiusBox c σ hσ i = NumericalAnalysis.RealInterval.ofMidRad (c i) (σ i) (hσ i) := by
  rw [centerRadiusBox]

theorem mem_centerRadiusBox_iff {n : ℕ} (c σ : Fin n → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (x : Fin n → ℝ) :
    boxMem (centerRadiusBox c σ hσ) x ↔ ∀ i, |x i - c i| ≤ σ i := by
  simp only [boxMem_iff, centerRadiusBox_apply,
    NumericalAnalysis.RealInterval.mem_ofMidRad_iff]

/-- Coordinatewise interval addition `I + J` of two `n`-dimensional boxes. -/
def boxAdd {n : ℕ} (I J : Box n) : Box n :=
  fun i ↦ (I i).add (J i)

theorem boxAdd_def {n : ℕ} (I J : Box n) :
    boxAdd I J = fun i ↦ (I i).add (J i) := by
  funext i; rw [boxAdd]

@[simp, grind =]
lemma boxAdd_apply {n : ℕ} (I J : Box n) (i : Fin n) :
    boxAdd I J i = (I i).add (J i) := by rw [boxAdd]

theorem boxMem_boxAdd {n : ℕ} {I J : Box n} {x y : Fin n → ℝ}
    (hx : boxMem I x) (hy : boxMem J y) : boxMem (boxAdd I J) (x + y) :=
  fun i ↦ (I i).mem_add (hx i) (hy i)

/-- Coordinatewise interval displacement `I ⊖ a` of a box `I : Box n` about a point `a`. -/
def boxDisp {n : ℕ} (I : Box n) (a : Fin n → ℝ) : Box n :=
  fun i ↦ (I i).sub (NumericalAnalysis.RealInterval.singleton (a i))

theorem boxDisp_def {n : ℕ} (I : Box n) (a : Fin n → ℝ) :
    boxDisp I a = fun i ↦ (I i).sub (NumericalAnalysis.RealInterval.singleton (a i)) := by
  funext i; rw [boxDisp]

@[simp, grind =]
lemma boxDisp_apply {n : ℕ} (I : Box n) (a : Fin n → ℝ) (i : Fin n) :
    boxDisp I a i = (I i).sub (NumericalAnalysis.RealInterval.singleton (a i)) := by rw [boxDisp]

theorem boxMem_boxDisp {n : ℕ} {I : Box n} {a x : Fin n → ℝ} (hx : boxMem I x) :
    boxMem (boxDisp I a) (x - a) :=
  fun i ↦ (I i).mem_sub (hx i) ((NumericalAnalysis.RealInterval.mem_singleton _ _).mpr rfl)

theorem mem_boxDisp_iff {n : ℕ} {I : Box n} {a δ : Fin n → ℝ} :
    boxMem (boxDisp I a) δ ↔ boxMem I (δ + a) := by
  simp only [boxMem_iff, boxDisp_apply, NumericalAnalysis.RealInterval.mem_def,
    NumericalAnalysis.RealInterval.sub_lo, NumericalAnalysis.RealInterval.sub_hi,
    NumericalAnalysis.RealInterval.singleton_lo, NumericalAnalysis.RealInterval.singleton_hi,
    Pi.add_apply]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Finite sum of real closed intervals `[∑ i ∈ s, (f i).lo, ∑ i ∈ s, (f i).hi]`. -/
def intervalSum {ι : Type*} (s : Finset ι) (f : ι → NumericalAnalysis.RealInterval) :
    NumericalAnalysis.RealInterval :=
  ⟨∑ i ∈ s, (f i).lo, ∑ i ∈ s, (f i).hi, Finset.sum_le_sum fun i _ ↦ (f i).le⟩

@[simp, grind =]
lemma intervalSum_lo {ι : Type*} (s : Finset ι) (f : ι → NumericalAnalysis.RealInterval) :
    (intervalSum s f).lo = ∑ i ∈ s, (f i).lo := by rw [intervalSum]

@[simp, grind =]
lemma intervalSum_hi {ι : Type*} (s : Finset ι) (f : ι → NumericalAnalysis.RealInterval) :
    (intervalSum s f).hi = ∑ i ∈ s, (f i).hi := by rw [intervalSum]

/-- Empty interval sum equals `RealInterval.singleton 0`. -/
theorem intervalSum_empty {ι : Type*} (f : ι → NumericalAnalysis.RealInterval) :
    intervalSum ∅ f = NumericalAnalysis.RealInterval.singleton 0 := by ext <;> simp

/-- Insertion step for `intervalSum` matching `RealInterval.add`. -/
theorem intervalSum_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (f : ι → NumericalAnalysis.RealInterval) :
    intervalSum (insert a s) f = (f a).add (intervalSum s f) := by
  ext <;> simp [Finset.sum_insert ha]

/-- Soundness of finite interval summation. -/
theorem mem_intervalSum {ι : Type*} {s : Finset ι} {f : ι → NumericalAnalysis.RealInterval}
    {x : ι → ℝ} (hx : ∀ i ∈ s, (f i).mem (x i)) :
    (intervalSum s f).mem (∑ i ∈ s, x i) := by
  rw [NumericalAnalysis.RealInterval.mem_def, intervalSum_lo, intervalSum_hi]
  exact ⟨Finset.sum_le_sum fun i hi ↦ (hx i hi).1, Finset.sum_le_sum fun i hi ↦ (hx i hi).2⟩

/-- Nonnegative scalar multiplication distributes over `intervalSum`. -/
theorem intervalSum_smul_of_nonneg {ι : Type*} {c : ℝ} (hc : 0 ≤ c) (s : Finset ι)
    (f : ι → NumericalAnalysis.RealInterval) :
    NumericalAnalysis.RealInterval.smul c (intervalSum s f) =
      intervalSum s (fun i ↦ NumericalAnalysis.RealInterval.smul c (f i)) := by
  ext
  · rw [NumericalAnalysis.RealInterval.smul_lo_of_nonneg hc, intervalSum_lo, intervalSum_lo,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (NumericalAnalysis.RealInterval.smul_lo_of_nonneg hc (f i)).symm
  · rw [NumericalAnalysis.RealInterval.smul_hi_of_nonneg hc, intervalSum_hi, intervalSum_hi,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (NumericalAnalysis.RealInterval.smul_hi_of_nonneg hc (f i)).symm

/-! ### Unit $\ell_\infty$-ball, zonotopes, and row-$\ell_1$ dual-norm bounds -/

/-- The unit $\ell_\infty$-ball $\mathcal{E}_n := \{w \in \mathbb{R}^n \mid \|w\|_\infty \le 1\}$.
-/
def unitBall (n : ℕ) : Set (Fin n → ℝ) :=
  {w | ∀ i, |w i| ≤ 1}

theorem unitBall_def (n : ℕ) : unitBall n = {w | ∀ i, |w i| ≤ 1} := by rw [unitBall]

@[simp, grind =]
lemma mem_unitBall_iff {n : ℕ} {w : Fin n → ℝ} : w ∈ unitBall n ↔ ∀ i, |w i| ≤ 1 := by
  rw [unitBall]; rfl

theorem zero_mem_unitBall (n : ℕ) : (0 : Fin n → ℝ) ∈ unitBall n := by
  rw [mem_unitBall_iff]
  intro i; simp

/-- Unit $\ell_\infty$-ball coincides with the Cartesian product of `unitInterval` `[-1, 1]`. -/
theorem unitBall_eq_boxSet (n : ℕ) :
    unitBall n = boxSet (fun _ : Fin n ↦ NumericalAnalysis.RealInterval.unitInterval) := by
  ext w
  simp only [mem_unitBall_iff, mem_boxSet_iff, boxMem_iff,
    NumericalAnalysis.RealInterval.mem_unitInterval_iff_abs]

/-- Shifted symmetric zonotope $c \oplus G \mathcal{E}_d = \{c + G w \mid w \in \mathcal{E}_d\}$.
-/
def zonoSet {n d : ℕ} (c : Fin n → ℝ) (G : Matrix (Fin n) (Fin d) ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ w ∈ unitBall d, x = c + G *ᵥ w}

theorem zonoSet_def {n d : ℕ} (c : Fin n → ℝ) (G : Matrix (Fin n) (Fin d) ℝ) :
    zonoSet c G = {x | ∃ w ∈ unitBall d, x = c + G *ᵥ w} := by rw [zonoSet]

@[simp, grind =]
lemma mem_zonoSet_iff {n d : ℕ} {c : Fin n → ℝ} {G : Matrix (Fin n) (Fin d) ℝ}
    {x : Fin n → ℝ} :
    x ∈ zonoSet c G ↔ ∃ w ∈ unitBall d, x = c + G *ᵥ w := by rw [zonoSet]; rfl

theorem center_mem_zonoSet {n d : ℕ} (c : Fin n → ℝ) (G : Matrix (Fin n) (Fin d) ℝ) :
    c ∈ zonoSet c G :=
  ⟨0, zero_mem_unitBall d, by simp⟩

/-- Dual-norm inequality: for every matrix `M : Matrix (Fin m) (Fin d) ℝ` and disturbance
`w ∈ unitBall d`, each component of `M *ᵥ w` is bounded in magnitude by `M.rowL1Norm i`. -/
theorem abs_mulVec_le_rowL1Norm_of_mem_unitBall {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    {w : Fin d → ℝ} (hw : w ∈ unitBall d) (i : Fin m) :
    |(M *ᵥ w) i| ≤ M.rowL1Norm i := by
  rw [Matrix.rowL1Norm_def]
  change |∑ j : Fin d, M i j * w j| ≤ ∑ j : Fin d, |M i j|
  calc |∑ j : Fin d, M i j * w j|
      ≤ ∑ j : Fin d, |M i j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |M i j| * |w j| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin d, |M i j| * 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
    _ = ∑ j : Fin d, |M i j| := by simp

/-- Sharpness of the row-$\ell_1$ dual-norm bound: for every matrix `M` and row `i`, there exists
`w ∈ unitBall d` attaining `(M *ᵥ w) i = M.rowL1Norm i`. -/
theorem exists_mem_unitBall_mulVec_eq_rowL1Norm {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (i : Fin m) :
    ∃ w ∈ unitBall d, (M *ᵥ w) i = M.rowL1Norm i := by
  refine ⟨fun j ↦ if 0 ≤ M i j then 1 else -1, fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Matrix.rowL1Norm_def]
    change (∑ j : Fin d, M i j * if 0 ≤ M i j then (1 : ℝ) else -1) = ∑ j : Fin d, |M i j|
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · simp [abs_of_nonneg h]
    · have hlt : M i j < 0 := lt_of_not_ge h
      simp [abs_of_neg hlt]

/-- Containment of a shifted symmetric zonotope inside its row-$\ell_1$ bounding box. -/
theorem mem_centerRadiusBox_of_mem_zonoSet {n d : ℕ} (c : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin d) ℝ) {x : Fin n → ℝ} (hx : x ∈ zonoSet c G) :
    boxMem (centerRadiusBox c (G.rowL1Norm) (fun i ↦ G.rowL1Norm_nonneg i)) x := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [mem_centerRadiusBox_iff]
  intro i
  simpa [sub_eq_add_neg] using abs_mulVec_le_rowL1Norm_of_mem_unitBall G hw i

/-- Componentwise tightest box enclosing a shifted symmetric zonotope `zonoSet c G`: its lower and
upper bounds equal `c i - G.rowL1Norm i` and `c i + G.rowL1Norm i`. -/
theorem zonoSet_subset_centerRadiusBox {n d : ℕ} (c : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin d) ℝ) :
    zonoSet c G ⊆
      boxSet (centerRadiusBox c (G.rowL1Norm) (fun i ↦ G.rowL1Norm_nonneg i)) :=
  fun _ hx ↦ mem_centerRadiusBox_of_mem_zonoSet c G hx

/-- Box realization `boxSet I` equals the diagonal zonotope centered at midpoints with radii. -/
theorem boxSet_eq_zonoSet {n : ℕ} (I : Box n) :
    boxSet I =
      zonoSet (fun i ↦ (I i).mid) (Matrix.diagonal fun i ↦ (I i).rad) := by
  ext x
  rw [mem_boxSet_iff, boxMem_iff, mem_zonoSet_iff]
  constructor
  · intro hx
    refine ⟨fun i ↦ if (I i).rad = 0 then 0 else (x i - (I i).mid) / (I i).rad, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs with h0
      · simp
      · have hpos : 0 < (I i).rad := lt_of_le_of_ne (I i).rad_nonneg (Ne.symm h0)
        rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        exact (I i).abs_sub_mid_le_rad (hx i)
    · ext i
      simp only [Pi.add_apply, Matrix.mulVec_diagonal]
      split_ifs with h0
      · have hle := (I i).abs_sub_mid_le_rad (hx i)
        rw [h0, abs_nonpos_iff, sub_eq_zero] at hle
        linarith
      · field_simp [h0]
        ring
  · rintro ⟨w, hw, rfl⟩ i
    rw [NumericalAnalysis.RealInterval.mem_iff_abs_sub_mid_le_rad]
    simp only [Pi.add_apply, Matrix.mulVec_diagonal, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (I i).rad_nonneg]
    calc (I i).rad * |w i| ≤ (I i).rad * 1 :=
          mul_le_mul_of_nonneg_left (hw i) (I i).rad_nonneg
      _ = (I i).rad := mul_one _

/-- Bridge connecting `zonoSet c G` to `Convex.zonotope` from `PaperLib`:
$c \oplus G \mathcal{E}_d$ is an affine translate of the `[0, 1]`-zonotope with generators
$2 G_{\cdot, j}$. -/
theorem zonoSet_eq_translate_convexZonotope {n d : ℕ} (c : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin d) ℝ) :
    zonoSet c G =
      (fun y : Fin n → ℝ ↦ (c - ∑ j : Fin d, fun i ↦ G i j) + y) ''
        Convex.zonotope Finset.univ (fun j i ↦ (2 : ℝ) * G i j) := by
  ext x
  simp only [mem_zonoSet_iff, Set.mem_image, Convex.mem_zonotope_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨∑ j : Fin d, ((w j + 1) / 2) • (fun i ↦ (2 : ℝ) * G i j),
      ⟨fun j ↦ ((w j + 1) / 2), fun j _ ↦ ?_, rfl⟩, ?_⟩
    · have h1 := abs_le.mp (hw j)
      constructor <;> linarith
    · ext i
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct]
      calc (c i - ∑ j : Fin d, G i j) + ∑ j : Fin d, (w j + 1) / 2 * (2 * G i j)
          = c i + ∑ j : Fin d, ((w j + 1) / 2 * (2 * G i j) - G i j) := by
              rw [Finset.sum_sub_distrib]; ring
        _ = c i + ∑ j : Fin d, G i j * w j := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · rintro ⟨y, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨fun j ↦ 2 * t j - 1, fun j ↦ ?_, ?_⟩
    · have h0 := (ht j (Finset.mem_univ j)).1
      have h1 := (ht j (Finset.mem_univ j)).2
      rw [abs_le]; constructor <;> linarith
    · ext i
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct]
      calc (c i - ∑ j : Fin d, G i j) + ∑ j : Fin d, t j * (2 * G i j)
          = c i + ∑ j : Fin d, (t j * (2 * G i j) - G i j) := by
              rw [Finset.sum_sub_distrib]; ring
        _ = c i + ∑ j : Fin d, G i j * (2 * t j - 1) := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Every shifted symmetric zonotope `zonoSet c G` is convex. -/
theorem convex_zonoSet {n d : ℕ} (c : Fin n → ℝ) (G : Matrix (Fin n) (Fin d) ℝ) :
    Convex ℝ (zonoSet c G) := by
  rw [zonoSet_eq_translate_convexZonotope]
  have hconv := Convex.convex_zonotope (s := (Finset.univ : Finset (Fin d)))
    (v := fun j i ↦ (2 : ℝ) * G i j)
  exact hconv.translate (c - ∑ j : Fin d, fun i ↦ G i j)

/-- Image of a shifted symmetric zonotope under matrix left multiplication. -/
theorem image_mulVec_zonoSet {m n d : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin d) ℝ) :
    (M *ᵥ ·) '' zonoSet c G = zonoSet (M *ᵥ c) (M * G) := by
  ext y
  simp only [Set.mem_image, mem_zonoSet_iff]
  constructor
  · rintro ⟨x, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, by rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨c + G *ᵥ w, ⟨w, hw, rfl⟩, by rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]⟩

/-- Minkowski sum of two shifted symmetric zonotopes equals the zonotope of added centers and
column-concatenated generators `Matrix.fromCols G₁ G₂` (modulo `finSumFinEquiv`). -/
theorem zonoSet_add_zonoSet {n d₁ d₂ : ℕ} (c₁ c₂ : Fin n → ℝ)
    (G₁ : Matrix (Fin n) (Fin d₁) ℝ) (G₂ : Matrix (Fin n) (Fin d₂) ℝ) :
    zonoSet c₁ G₁ + zonoSet c₂ G₂ =
      zonoSet (c₁ + c₂) (Matrix.of fun i (k : Fin (d₁ + d₂)) ↦
        (Matrix.fromCols G₁ G₂) i (finSumFinEquiv.symm k)) := by
  ext x
  simp only [Set.mem_add, mem_zonoSet_iff]
  constructor
  · rintro ⟨x₁, ⟨w₁, hw₁, rfl⟩, x₂, ⟨w₂, hw₂, rfl⟩, rfl⟩
    refine ⟨fun k ↦ Sum.elim w₁ w₂ (finSumFinEquiv.symm k), fun k ↦ ?_, ?_⟩
    · dsimp only
      rcases finSumFinEquiv.symm k with j | j
      · exact hw₁ j
      · exact hw₂ j
    · ext i
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hsum :
          ∑ k : Fin (d₁ + d₂),
            Matrix.fromCols G₁ G₂ i (finSumFinEquiv.symm k) *
              Sum.elim w₁ w₂ (finSumFinEquiv.symm k) =
            (∑ j : Fin d₁, G₁ i j * w₁ j) + ∑ j : Fin d₂, G₂ i j * w₂ j := by
        calc ∑ k : Fin (d₁ + d₂),
              Matrix.fromCols G₁ G₂ i (finSumFinEquiv.symm k) *
                Sum.elim w₁ w₂ (finSumFinEquiv.symm k)
            = ∑ s : Fin d₁ ⊕ Fin d₂,
                Matrix.fromCols G₁ G₂ i s * Sum.elim w₁ w₂ s :=
              Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ ↦ rfl
          _ = (∑ j : Fin d₁, G₁ i j * w₁ j) + ∑ j : Fin d₂, G₂ i j * w₂ j := by
              simp [Fintype.sum_sum_type]
      rw [hsum]
      ring
  · rintro ⟨w, hw, rfl⟩
    refine ⟨c₁ + G₁ *ᵥ fun j ↦ w (finSumFinEquiv (Sum.inl j)),
      ⟨fun j ↦ w (finSumFinEquiv (Sum.inl j)), fun j ↦ hw _, rfl⟩,
      c₂ + G₂ *ᵥ fun j ↦ w (finSumFinEquiv (Sum.inr j)),
      ⟨fun j ↦ w (finSumFinEquiv (Sum.inr j)), fun j ↦ hw _, rfl⟩, ?_⟩
    ext i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hsum :
        ∑ k : Fin (d₁ + d₂), Matrix.fromCols G₁ G₂ i (finSumFinEquiv.symm k) * w k =
          (∑ j : Fin d₁, G₁ i j * w (finSumFinEquiv (Sum.inl j))) +
            ∑ j : Fin d₂, G₂ i j * w (finSumFinEquiv (Sum.inr j)) := by
      calc ∑ k : Fin (d₁ + d₂), Matrix.fromCols G₁ G₂ i (finSumFinEquiv.symm k) * w k
          = ∑ s : Fin d₁ ⊕ Fin d₂,
              Matrix.fromCols G₁ G₂ i s * w (finSumFinEquiv s) := by
            refine Fintype.sum_equiv finSumFinEquiv.symm _ _ fun k ↦ ?_
            simp
        _ = (∑ j : Fin d₁, G₁ i j * w (finSumFinEquiv (Sum.inl j))) +
              ∑ j : Fin d₂, G₂ i j * w (finSumFinEquiv (Sum.inr j)) := by
            simp [Fintype.sum_sum_type]
    rw [hsum]
    ring

/-! ### Concatenation of state-input vectors, rollouts, and reachable sets -/

/-- Concatenate state `x : Fin nx → ℝ` and control input `u : Fin nu → ℝ` into
`[xᵀ, uᵀ]ᵀ : Fin (nx + nu) → ℝ`. -/
def concatStateInput {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) : Fin (nx + nu) → ℝ :=
  fun k ↦ Sum.elim x u (finSumFinEquiv.symm k)

/-- Extract the state prefix `x : Fin nx → ℝ` from an augmented vector `α : Fin (nx + nu) → ℝ`. -/
def splitState {nx nu : ℕ} (α : Fin (nx + nu) → ℝ) : Fin nx → ℝ :=
  fun i ↦ α (finSumFinEquiv (Sum.inl i))

/-- Extract the input suffix `u : Fin nu → ℝ` from an augmented vector `α : Fin (nx + nu) → ℝ`. -/
def splitInput {nx nu : ℕ} (α : Fin (nx + nu) → ℝ) : Fin nu → ℝ :=
  fun j ↦ α (finSumFinEquiv (Sum.inr j))

theorem concatStateInput_apply {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ)
    (k : Fin (nx + nu)) :
    concatStateInput x u k = Sum.elim x u (finSumFinEquiv.symm k) := by
  rw [concatStateInput]

@[simp, grind =]
lemma concatStateInput_castAdd {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin nx) :
    concatStateInput x u (Fin.castAdd nu i) = x i := by
  rw [← finSumFinEquiv_apply_left, concatStateInput_apply, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp, grind =]
lemma concatStateInput_natAdd {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) (j : Fin nu) :
    concatStateInput x u (Fin.natAdd nx j) = u j := by
  rw [← finSumFinEquiv_apply_right, concatStateInput_apply, Equiv.symm_apply_apply, Sum.elim_inr]

lemma concatStateInput_inl {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin nx) :
    concatStateInput x u (finSumFinEquiv (Sum.inl i)) = x i := by
  rw [concatStateInput_apply, Equiv.symm_apply_apply, Sum.elim_inl]

lemma concatStateInput_inr {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) (j : Fin nu) :
    concatStateInput x u (finSumFinEquiv (Sum.inr j)) = u j := by
  rw [concatStateInput_apply, Equiv.symm_apply_apply, Sum.elim_inr]

@[simp, grind =]
lemma splitState_apply {nx nu : ℕ} (α : Fin (nx + nu) → ℝ) (i : Fin nx) :
    splitState α i = α (finSumFinEquiv (Sum.inl i)) := by rw [splitState]

@[simp, grind =]
lemma splitInput_apply {nx nu : ℕ} (α : Fin (nx + nu) → ℝ) (j : Fin nu) :
    splitInput α j = α (finSumFinEquiv (Sum.inr j)) := by rw [splitInput]

@[simp, grind =]
lemma splitState_concatStateInput {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    splitState (concatStateInput x u) = x := by
  ext i; simp [splitState, concatStateInput]

@[simp, grind =]
lemma splitInput_concatStateInput {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    splitInput (concatStateInput x u) = u := by
  ext j; simp [splitInput, concatStateInput]

@[simp, grind =]
lemma concatStateInput_split {nx nu : ℕ} (α : Fin (nx + nu) → ℝ) :
    concatStateInput (splitState α) (splitInput α) = α := by
  ext k
  simp only [concatStateInput]
  rcases h : finSumFinEquiv.symm k with i | j
  · simp only [Sum.elim_inl, splitState]
    have hk : finSumFinEquiv (Sum.inl i) = k := by
      simpa [h] using finSumFinEquiv.apply_symm_apply k
    rw [hk]
  · simp only [Sum.elim_inr, splitInput]
    have hk : finSumFinEquiv (Sum.inr j) = k := by
      simpa [h] using finSumFinEquiv.apply_symm_apply k
    rw [hk]

@[simp, grind =]
lemma concatStateInput_sub {nx nu : ℕ} (x₁ x₂ : Fin nx → ℝ) (u₁ u₂ : Fin nu → ℝ) :
    concatStateInput x₁ u₁ - concatStateInput x₂ u₂ =
      concatStateInput (x₁ - x₂) (u₁ - u₂) := by
  ext k
  simp only [Pi.sub_apply, concatStateInput]
  rcases finSumFinEquiv.symm k with i | j <;> rfl

/-- A causal discrete-time feedback policy sequence: at step `k`, `π k` maps the state history
`Fin (k + 1) → (Fin nx → ℝ)` to a control input `Fin nu → ℝ`. -/
abbrev CausalPolicy (nx nu : ℕ) : Type :=
  (k : ℕ) → (Fin (k + 1) → (Fin nx → ℝ)) → (Fin nu → ℝ)

/-- Closed-loop state trajectory of `x_{k+1} = f(x_k, u_k) + E(x_k) w_k` starting from `x₀` under
causal policy `π` and disturbance sequence `w`. -/
noncomputable def causalRollout {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (π : CausalPolicy nx nu) (x₀ : Fin nx → ℝ)
    (w : ℕ → Fin nx → ℝ) : (k : ℕ) → Fin nx → ℝ
  | 0 => x₀
  | k + 1 =>
    let xk := causalRollout f E π x₀ w k
    let hist : Fin (k + 1) → (Fin nx → ℝ) := fun j ↦ causalRollout f E π x₀ w j
    let uk := π k hist
    f xk uk + E xk *ᵥ w k

@[simp, grind =]
lemma causalRollout_zero {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (π : CausalPolicy nx nu) (x₀ : Fin nx → ℝ) (w : ℕ → Fin nx → ℝ) :
    causalRollout f E π x₀ w 0 = x₀ := by rw [causalRollout]

lemma causalRollout_succ {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (π : CausalPolicy nx nu) (x₀ : Fin nx → ℝ) (w : ℕ → Fin nx → ℝ) (k : ℕ) :
    causalRollout f E π x₀ w (k + 1) =
      f (causalRollout f E π x₀ w k)
        (π k fun j ↦ causalRollout f E π x₀ w j) +
      E (causalRollout f E π x₀ w k) *ᵥ w k := by rw [causalRollout]

/-- Closed-loop control input `u_k = π_k(x_0, ..., x_k)` along a `causalRollout`. -/
noncomputable def causalRolloutInput {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (π : CausalPolicy nx nu) (x₀ : Fin nx → ℝ)
    (w : ℕ → Fin nx → ℝ) (k : ℕ) : Fin nu → ℝ :=
  π k fun j ↦ causalRollout f E π x₀ w j

theorem causalRolloutInput_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (π : CausalPolicy nx nu) (x₀ : Fin nx → ℝ) (w : ℕ → Fin nx → ℝ) (k : ℕ) :
    causalRolloutInput f E π x₀ w k =
      π k fun j ↦ causalRollout f E π x₀ w j := by rw [causalRolloutInput]

/-- Exact closed-loop state-input reachable set $\Omega_k$ of \eqref{eq:reach} at step `k` over all
admissible disturbance sequences `w_j ∈ unitBall nx`. -/
def reachableSet {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (π : CausalPolicy nx nu) (x₀ : Fin nx → ℝ) (k : ℕ) :
    Set ((Fin nx → ℝ) × (Fin nu → ℝ)) :=
  {p | ∃ w : ℕ → Fin nx → ℝ, (∀ j, w j ∈ unitBall nx) ∧
    p = (causalRollout f E π x₀ w k, causalRolloutInput f E π x₀ w k)}

theorem mem_reachableSet_iff {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (π : CausalPolicy nx nu) (x₀ : Fin nx → ℝ) (k : ℕ)
    (p : (Fin nx → ℝ) × (Fin nu → ℝ)) :
    p ∈ reachableSet f E π x₀ k ↔
      ∃ w : ℕ → Fin nx → ℝ, (∀ j, w j ∈ unitBall nx) ∧
        p = (causalRollout f E π x₀ w k, causalRolloutInput f E π x₀ w k) := by
  rw [reachableSet]; rfl

/-- State projection $\Omega_k^x$ of the exact closed-loop reachable set. -/
def reachableStateSet {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (π : CausalPolicy nx nu) (x₀ : Fin nx → ℝ) (k : ℕ) :
    Set (Fin nx → ℝ) :=
  Prod.fst '' reachableSet f E π x₀ k

theorem mem_reachableStateSet_iff {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (π : CausalPolicy nx nu) (x₀ : Fin nx → ℝ) (k : ℕ) (x : Fin nx → ℝ) :
    x ∈ reachableStateSet f E π x₀ k ↔ ∃ u, (x, u) ∈ reachableSet f E π x₀ k := by
  rw [reachableStateSet]; simp

/-- Input projection $\Omega_k^u$ of the exact closed-loop reachable set. -/
def reachableInputSet {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (π : CausalPolicy nx nu) (x₀ : Fin nx → ℝ) (k : ℕ) :
    Set (Fin nu → ℝ) :=
  Prod.snd '' reachableSet f E π x₀ k

theorem mem_reachableInputSet_iff {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (π : CausalPolicy nx nu) (x₀ : Fin nx → ℝ) (k : ℕ) (u : Fin nu → ℝ) :
    u ∈ reachableInputSet f E π x₀ k ↔ ∃ x, (x, u) ∈ reachableSet f E π x₀ k := by
  rw [reachableInputSet]; simp

/-! ### LTV linearization and residual error decomposition -/

/-- State Jacobian matrix $A(z, v) = \partial f / \partial x \mid_{(z, v)}$ in
`Matrix (Fin nx) (Fin nx) ℝ`. -/
noncomputable def linearizationA {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ (fun x ↦ f x v) z (Pi.single j 1)) i

@[simp, grind =]
lemma linearizationA_apply {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) (i j : Fin nx) :
    linearizationA f z v i j = (fderiv ℝ (fun x ↦ f x v) z (Pi.single j 1)) i := by
  rw [linearizationA]; rfl

/-- Input Jacobian matrix $B(z, v) = \partial f / \partial u \mid_{(z, v)}$ in
`Matrix (Fin nx) (Fin nu) ℝ`. -/
noncomputable def linearizationB {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) : Matrix (Fin nx) (Fin nu) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ (fun u ↦ f z u) v (Pi.single j 1)) i

@[simp, grind =]
lemma linearizationB_apply {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) (i : Fin nx) (j : Fin nu) :
    linearizationB f z v i j = (fderiv ℝ (fun u ↦ f z u) v (Pi.single j 1)) i := by
  rw [linearizationB]; rfl

private lemma vec_eq_sum_pi_single {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ j : Fin n, v j • (Pi.single j (1 : ℝ)) := by
  ext i
  simp [Pi.single_apply]

lemma linearizationA_mulVec {nx nu : ℕ}
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {z : Fin nx → ℝ} {v : Fin nu → ℝ}
    (dx : Fin nx → ℝ) :
    linearizationA f z v *ᵥ dx = fderiv ℝ (fun x ↦ f x v) z dx := by
  ext i
  simp only [Matrix.mulVec, dotProduct, linearizationA_apply]
  conv_rhs => rw [vec_eq_sum_pi_single dx, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

lemma linearizationB_mulVec {nx nu : ℕ}
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {z : Fin nx → ℝ} {v : Fin nu → ℝ}
    (du : Fin nu → ℝ) :
    linearizationB f z v *ᵥ du = fderiv ℝ (fun u ↦ f z u) v du := by
  ext i
  simp only [Matrix.mulVec, dotProduct, linearizationB_apply]
  conv_rhs => rw [vec_eq_sum_pi_single du, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- First-order Taylor remainder $\mathbf{r}(\alpha; \tilde{\alpha}) =
p(\alpha) - p(\tilde{\alpha}) - Dp(\tilde{\alpha})(\alpha - \tilde{\alpha})$ of
\eqref{eq:linear_error_def}. -/
noncomputable def taylorRemainderVec {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ))
    (α αtilde : Fin n → ℝ) : Fin m → ℝ :=
  p α - p αtilde - fderiv ℝ p αtilde (α - αtilde)

theorem taylorRemainderVec_def {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ))
    (α αtilde : Fin n → ℝ) :
    taylorRemainderVec p α αtilde = p α - p αtilde - fderiv ℝ p αtilde (α - αtilde) := by
  rw [taylorRemainderVec]

@[simp, grind =]
lemma taylorRemainderVec_apply {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ))
    (α αtilde : Fin n → ℝ) (i : Fin m) :
    taylorRemainderVec p α αtilde i =
      p α i - p αtilde i - fderiv ℝ p αtilde (α - αtilde) i := by
  rw [taylorRemainderVec]; rfl

/-- Linearization remainder $r^{\mathrm{lin}} = f(x, u) - f(z, v) - A(x - z) - B(u - v)$ of
\eqref{eq:linearization_error_lagrange}. -/
def linError {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z x : Fin nx → ℝ) (v u : Fin nu → ℝ) : Fin nx → ℝ :=
  f x u - f z v - A *ᵥ (x - z) - B *ᵥ (u - v)

theorem linError_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z x : Fin nx → ℝ) (v u : Fin nu → ℝ) :
    linError f A B z x v u = f x u - f z v - A *ᵥ (x - z) - B *ᵥ (u - v) := by
  rw [linError]

@[simp, grind =]
lemma linError_apply {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z x : Fin nx → ℝ) (v u : Fin nu → ℝ) (i : Fin nx) :
    linError f A B z x v u i =
      f x u i - f z v i - (A *ᵥ (x - z)) i - (B *ᵥ (u - v)) i := by
  rw [linError]; rfl

/-- State-dependent disturbance mismatch $r^{\mathrm{dist}} = (E(x) - E(z)) w$ of
\eqref{eq:linearization_error_dist}. -/
def distError {nx : ℕ}
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (z x w : Fin nx → ℝ) : Fin nx → ℝ :=
  (E x - E z) *ᵥ w

theorem distError_def {nx : ℕ}
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ) (z x w : Fin nx → ℝ) :
    distError E z x w = (E x - E z) *ᵥ w := by
  rw [distError]

@[simp, grind =]
lemma distError_apply {nx : ℕ}
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (z x w : Fin nx → ℝ) (i : Fin nx) :
    distError E z x w i = ((E x - E z) *ᵥ w) i := by
  rw [distError]

/-- Combined residual error $r(x, u, w) = r^{\mathrm{lin}} + r^{\mathrm{dist}}$ of
\eqref{eq:linearization_error_all}. -/
def residualError {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z x : Fin nx → ℝ) (v u : Fin nu → ℝ) (w : Fin nx → ℝ) : Fin nx → ℝ :=
  linError f A B z x v u + distError E z x w

theorem residualError_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z x : Fin nx → ℝ) (v u : Fin nu → ℝ) (w : Fin nx → ℝ) :
    residualError f E A B z x v u w =
      linError f A B z x v u + distError E z x w := by
  rw [residualError]

@[simp, grind =]
lemma residualError_apply {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z x : Fin nx → ℝ) (v u : Fin nu → ℝ) (w : Fin nx → ℝ) (i : Fin nx) :
    residualError f E A B z x v u w i =
      linError f A B z x v u i + distError E z x w i := by
  rw [residualError]; rfl

/-- Total LTV tracking error perturbation $d(x, u, w) = E(z) w + r(x, u, w)$ of
\eqref{eq:linearization_error_all}. -/
def totalError {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z x : Fin nx → ℝ) (v u : Fin nu → ℝ) (w : Fin nx → ℝ) : Fin nx → ℝ :=
  E z *ᵥ w + residualError f E A B z x v u w

theorem totalError_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z x : Fin nx → ℝ) (v u : Fin nu → ℝ) (w : Fin nx → ℝ) :
    totalError f E A B z x v u w =
      E z *ᵥ w + residualError f E A B z x v u w := by
  rw [totalError]

@[simp, grind =]
lemma totalError_apply {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z x : Fin nx → ℝ) (v u : Fin nu → ℝ) (w : Fin nx → ℝ) (i : Fin nx) :
    totalError f E A B z x v u w i =
      (E z *ᵥ w) i + residualError f E A B z x v u w i := by
  rw [totalError]; rfl

/-- Exact algebraic decomposition of nonlinear next-state error `f x u + E x *ᵥ w - f z v` into
linearized LTV propagation plus `totalError`. -/
theorem nonlinear_step_sub_nominal_eq {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z x : Fin nx → ℝ) (v u : Fin nu → ℝ) (w : Fin nx → ℝ) :
    (f x u + E x *ᵥ w) - f z v =
      A *ᵥ (x - z) + B *ᵥ (u - v) + totalError f E A B z x v u w := by
  simp only [totalError_def, residualError_def, linError_def, distError_def, Matrix.sub_mulVec]
  abel

/-- Relation between `linError` at `(A(z,v), B(z,v))` and `taylorRemainderVec` of the
augmented map `α ↦ f (splitState α) (splitInput α)` when `f` is differentiable at `(z, v)`. -/
theorem linError_eq_taylorRemainderVec {nx nu : ℕ}
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {z x : Fin nx → ℝ} {v u : Fin nu → ℝ}
    (hf : DifferentiableAt ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f p.1 p.2) (z, v)) :
    linError f (linearizationA f z v) (linearizationB f z v) z x v u =
      taylorRemainderVec (fun α ↦ f (splitState α) (splitInput α))
        (concatStateInput x u) (concatStateInput z v) := by
  let splitL : (Fin (nx + nu) → ℝ) →L[ℝ] ((Fin nx → ℝ) × (Fin nu → ℝ)) :=
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (nx + nu) ↦ ℝ) (finSumFinEquiv (Sum.inl i))).prod
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (nx + nu) ↦ ℝ) (finSumFinEquiv (Sum.inr j)))
  have hsplitL : ∀ α, splitL α = (splitState α, splitInput α) := fun _ ↦ rfl
  have hcomp : (fun α ↦ f (splitState α) (splitInput α)) =
      (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f p.1 p.2) ∘ splitL := rfl
  have hpt : splitL (concatStateInput z v) = (z, v) := by simp [hsplitL]
  have hderiv : HasFDerivAt (fun α ↦ f (splitState α) (splitInput α))
      ((fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f p.1 p.2) (z, v)).comp splitL)
      (concatStateInput z v) := by
    rw [hcomp]
    exact HasFDerivAt.comp (concatStateInput z v) (hpt ▸ hf.hasFDerivAt) splitL.hasFDerivAt
  have hf_x : HasFDerivAt (fun y ↦ f y v)
      ((fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f p.1 p.2) (z, v)).comp
        (ContinuousLinearMap.inl ℝ (Fin nx → ℝ) (Fin nu → ℝ))) z := by
    have hinl : (fun y ↦ f y v) =
        (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f p.1 p.2) ∘ fun y ↦ (y, v) := rfl
    rw [hinl]
    have hpair : HasFDerivAt (fun y : Fin nx → ℝ ↦ (y, v))
        (ContinuousLinearMap.inl ℝ (Fin nx → ℝ) (Fin nu → ℝ)) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const v z)
    exact HasFDerivAt.comp z hf.hasFDerivAt hpair
  have hf_u : HasFDerivAt (fun y ↦ f z y)
      ((fderiv ℝ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f p.1 p.2) (z, v)).comp
        (ContinuousLinearMap.inr ℝ (Fin nx → ℝ) (Fin nu → ℝ))) v := by
    have hinr : (fun y ↦ f z y) =
        (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f p.1 p.2) ∘ fun y ↦ (z, y) := rfl
    rw [hinr]
    have hpair : HasFDerivAt (fun y : Fin nu → ℝ ↦ (z, y))
        (ContinuousLinearMap.inr ℝ (Fin nx → ℝ) (Fin nu → ℝ)) v :=
      (hasFDerivAt_const z v).prodMk (hasFDerivAt_id v)
    exact HasFDerivAt.comp v hf.hasFDerivAt hpair
  rw [linError_def, taylorRemainderVec_def, hderiv.fderiv,
    linearizationA_mulVec, linearizationB_mulVec, hf_x.fderiv, hf_u.fderiv,
    concatStateInput_sub]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, hsplitL, splitState_concatStateInput,
    splitInput_concatStateInput]
  have hsum_pair : ((x - z, u - v) : (Fin nx → ℝ) × (Fin nu → ℝ)) =
      (x - z, 0) + (0, u - v) := by
    ext <;> simp
  conv_rhs => rw [hsum_pair, map_add]
  abel

end Papers.arxiv_2607_01203
