module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Henzinger, Konstantin Kueffner,
   Emily Yu, "Formal Verification of Neural Certificates Done Dynamically", arXiv:2507.11987,
   https://arxiv.org/abs/2507.11987. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2507_11987.MonitoringFramework
public import Papers.arxiv_2507_11987.ReLUNetwork

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Online Verification of ReLU-Based Control Barrier Functions

Formalization of Section 4 (lines 430–637) of Henzinger, Kueffner, and Yu,
*Formal Verification of Neural Certificates Done Dynamically* (`arXiv:2507.11987`), covering
Algorithms 2, 3, and 4 (`alg:monitor-main`, `alg:expand`, `alg:verify`), boundary bisection,
BFS reachability soundness, and concrete intended-domain joint non-vacuity witnesses.

## Main definitions

* `Papers.arxiv_2507_11987.ConeResult`, `Papers.arxiv_2507_11987.iterExpand`, and
  `Papers.arxiv_2507_11987.constructCone`: Algorithm 3 (`alg:expand`, `ConstructCone`,
  `main.tex:569-586`).
* `Papers.arxiv_2507_11987.bisectStep` and `Papers.arxiv_2507_11987.binarySearch`: segment
  bisection between the current state and an unsafe state (`main.tex:593, 627`).
* `Papers.arxiv_2507_11987.VerifyResult`, `Papers.arxiv_2507_11987.bfsExpand`, and
  `Papers.arxiv_2507_11987.verifyCubesOnBoundary`: Algorithm 4 (`alg:verify`,
  `VerifyCubesOnBoundary`, `main.tex:588-625`).
* `Papers.arxiv_2507_11987.ReLUMonitorState`, `Papers.arxiv_2507_11987.reluMonitorInit`, and
  `Papers.arxiv_2507_11987.reluMonitorNext`: Algorithm 2 (`alg:monitor-main`,
  `main.tex:541-568`).

## Main results

* `Papers.arxiv_2507_11987.constructCone_none_no_unsafe_reachable`: when `ConstructCone`
  returns no unsafe state and `expand` overapproximates 1-step dynamics, no unsafe state is
  reachable within $h$ steps.
* `Papers.arxiv_2507_11987.exists_relu_boundary_cube_on_segment` and
  `Papers.arxiv_2507_11987.binarySearch_converges_to_zero`: intermediate-value existence and
  exponential convergence of bisection to a zero of the ReLU barrier on $[x, x_{\mathrm{unsafe}}]$.
* `Papers.arxiv_2507_11987.verifyCubesOnBoundary_verified_sound`,
  `Papers.arxiv_2507_11987.verifyCubesOnBoundary_failsafe_witness`, and
  `Papers.arxiv_2507_11987.verifyCubesOnBoundary_complete_on_initCone`: soundness, no-false-alarm,
  and 1-bit Hamming graph-reachability completeness of Algorithm 4.
* `Papers.arxiv_2507_11987.witness_2d_control_barrier`,
  `Papers.arxiv_2507_11987.witness_2d_relu_cbf`, and
  `Papers.arxiv_2507_11987.witness_monitor_sound_joint`: concrete non-degenerate 2D witnesses
  establishing joint non-vacuity of the main definitions and theorems.
-/

public section

namespace Papers.arxiv_2507_11987

open Set Filter Matrix
open scoped Topology

section ConstructCone

variable {X : Type*}

/-- Output triple `(cone, x_unsafe, i)` of Algorithm 3 (`alg:expand`, `ConstructCone`,
`main.tex:569-586`). -/
@[ext]
structure ConeResult (X : Type*) where
  /-- Over-approximated lookahead cone constructed so far. -/
  cone : Set X
  /-- Witness unsafe state discovered in the cone, or `none` ($\bot$) if none was found. -/
  unsafeState : Option X
  /-- Step index `i` at which construction stopped (`< h` on early exit, `= h` otherwise). -/
  step : ℕ

/-- Iterated cone expansion: `cone_0 = S`, `cone_{k+1} = cone_k ∪ expand cone_k`. -/
def iterExpand (expand : Set X → Set X) (S : Set X) : ℕ → Set X
  | 0 => S
  | k + 1 => iterExpand expand S k ∪ expand (iterExpand expand S k)

/-- Monotonicity of `iterExpand`: the seed set is contained in every iterate. -/
theorem subset_iterExpand (expand : Set X → Set X) (S : Set X) (k : ℕ) :
    S ⊆ iterExpand expand S k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact ih.trans subset_union_left

/-- Monotonicity of `iterExpand` in the step count. -/
theorem iterExpand_mono (expand : Set X → Set X) (S : Set X) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    iterExpand expand S k₁ ⊆ iterExpand expand S k₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

/-- Multi-step reachability in at most $k$ transitions of a discrete step relation `Step`. -/
inductive ReachableIn (Step : X → X → Prop) : ℕ → X → X → Prop
  | zero (x : X) : ReachableIn Step 0 x x
  | stay {k : ℕ} {x y : X} : ReachableIn Step k x y → ReachableIn Step (k + 1) x y
  | step {k : ℕ} {x y z : X} : ReachableIn Step k x y → Step y z → ReachableIn Step (k + 1) x z

/-- If `expand` overapproximates 1-step transitions of `Step`, then `iterExpand expand {x} k`
contains every state reachable from `x` in at most `k` steps. -/
theorem iterExpand_overapprox_reachable {expand : Set X → Set X} {Step : X → X → Prop}
    (hover : ∀ (S : Set X) (y z : X), y ∈ S → Step y z → z ∈ S ∪ expand S)
    {k : ℕ} {x y : X} (hreach : ReachableIn Step k x y) :
    y ∈ iterExpand expand {x} k := by
  induction hreach with
  | zero x => exact mem_singleton x
  | stay _ ih => exact Or.inl ih
  | step _ hstep ih => exact hover _ _ _ ih hstep

/-- Loop body of Algorithm 3 (`alg:expand`, `ConstructCone`, `main.tex:573-584`) parameterized by
current step `i` and remaining budget `rem = h - i`. -/
noncomputable def constructConeAux (expand : Set X → Set X) (pick : Set X → Option X)
    (X_u : Set X) : ℕ → ℕ → Set X → ConeResult X
  | i, 0, cone => ⟨cone, none, i⟩
  | i, rem + 1, cone => by
      classical
      exact
        if ((expand cone \ cone) ∩ X_u).Nonempty then
          ⟨cone ∪ (expand cone \ cone), pick ((expand cone \ cone) ∩ X_u), i⟩
        else
          constructConeAux expand pick X_u (i + 1) rem (cone ∪ (expand cone \ cone))

/-- Algorithm 3 (`alg:expand`, `ConstructCone`, `main.tex:569-586`): starting from `cone = {x}`,
iteratively expands `cone` up to horizon `h`, exiting early if a newly reached slice intersects
the unsafe set `X_u`. -/
noncomputable def constructCone (expand : Set X → Set X) (pick : Set X → Option X)
    (X_u : Set X) (x : X) (h : ℕ) : ConeResult X :=
  constructConeAux expand pick X_u 0 h {x}

private theorem constructConeAux_subset (expand : Set X → Set X) (pick : Set X → Option X)
    (X_u : Set X) (i rem : ℕ) (cone : Set X) :
    cone ⊆ (constructConeAux expand pick X_u i rem cone).cone := by
  induction rem generalizing i cone with
  | zero => exact Subset.rfl
  | succ rem ih =>
    unfold constructConeAux
    split_ifs
    · exact subset_union_left
    · exact subset_union_left.trans (ih (i + 1) _)

/-- The initial state $x$ always belongs to the cone returned by `ConstructCone`. -/
theorem constructCone_mem_cone (expand : Set X → Set X) (pick : Set X → Option X)
    (X_u : Set X) (x : X) (h : ℕ) :
    x ∈ (constructCone expand pick X_u x h).cone :=
  constructConeAux_subset expand pick X_u 0 h {x} (mem_singleton x)

private theorem constructConeAux_step_le (expand : Set X → Set X) (pick : Set X → Option X)
    (X_u : Set X) (i rem : ℕ) (cone : Set X) :
    (constructConeAux expand pick X_u i rem cone).step ≤ i + rem := by
  induction rem generalizing i cone with
  | zero => simp [constructConeAux]
  | succ rem ih =>
    unfold constructConeAux
    split_ifs
    · dsimp only
      omega
    · have hle := ih (i + 1) (cone ∪ (expand cone \ cone))
      omega

/-- `ConstructCone` always terminates within `h` steps (`res.step ≤ h`). -/
theorem constructCone_step_le (expand : Set X → Set X) (pick : Set X → Option X)
    (X_u : Set X) (x : X) (h : ℕ) :
    (constructCone expand pick X_u x h).step ≤ h := by
  simpa [constructCone] using constructConeAux_step_le expand pick X_u 0 h {x}

private theorem constructConeAux_spec {expand : Set X → Set X} {pick : Set X → Option X}
    {X_u : Set X} (hpick : ∀ S : Set X, S.Nonempty → ∃ y, pick S = some y ∧ y ∈ S)
    (i rem : ℕ) (cone : Set X) (hdisj : Disjoint cone X_u) :
    let res := constructConeAux expand pick X_u i rem cone
    (∀ x_u, res.unsafeState = some x_u → x_u ∈ res.cone ∧ x_u ∈ X_u ∧ res.step < i + rem) ∧
    (res.unsafeState = none →
      res.step = i + rem ∧ res.cone = iterExpand expand cone rem ∧ Disjoint res.cone X_u) := by
  induction rem generalizing i cone with
  | zero =>
    simp [constructConeAux, iterExpand, hdisj]
  | succ rem ih =>
    dsimp only
    unfold constructConeAux
    split_ifs with hne
    · rcases hpick _ hne with ⟨y, hpy, hy⟩
      refine ⟨fun x_u hEq ↦ ?_, fun hnone ↦ ?_⟩
      · simp only [hpy, Option.some.injEq] at hEq
        subst hEq
        exact ⟨Or.inr hy.1, hy.2, by dsimp only; omega⟩
      · simp [hpy] at hnone
    · have hslice_disj : Disjoint (expand cone \ cone) X_u := by
        rw [Set.disjoint_iff_inter_eq_empty]
        exact Set.not_nonempty_iff_eq_empty.mp hne
      have hdisj' : Disjoint (cone ∪ (expand cone \ cone)) X_u :=
        Disjoint.union_left hdisj hslice_disj
      have hih := ih (i + 1) (cone ∪ (expand cone \ cone)) hdisj'
      have hiter : iterExpand expand (cone ∪ (expand cone \ cone)) rem =
          iterExpand expand cone (rem + 1) := by
        rw [Set.union_sdiff_self]
        clear hih hdisj' hslice_disj hne hdisj ih
        induction rem with
        | zero => rfl
        | succ r ihr => simp only [iterExpand, ihr]
      refine ⟨fun x_u hEq ↦ ?_, fun hnone ↦ ?_⟩
      · rcases hih.1 x_u hEq with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by omega⟩
      · rcases hih.2 hnone with ⟨h1, h2, h3⟩
        exact ⟨by omega, h2.trans hiter, h3⟩

/-- Soundness of early unsafe-state discovery in `ConstructCone`: whenever an unsafe state
`x_u` is returned, it belongs to `res.cone ∩ X_u` and was discovered at step `res.step < h`. -/
theorem constructCone_unsafe_spec {expand : Set X → Set X} {pick : Set X → Option X}
    {X_u : Set X} {x x_u : X} {h : ℕ}
    (hpick : ∀ S : Set X, S.Nonempty → ∃ y, pick S = some y ∧ y ∈ S)
    (hx : x ∉ X_u)
    (hres : (constructCone expand pick X_u x h).unsafeState = some x_u) :
    x_u ∈ (constructCone expand pick X_u x h).cone ∧
      x_u ∈ X_u ∧ (constructCone expand pick X_u x h).step < h := by
  have hdisj : Disjoint ({x} : Set X) X_u := Set.disjoint_singleton_left.mpr hx
  have hspec := (constructConeAux_spec hpick 0 h {x} hdisj).1 x_u hres
  simpa [constructCone] using hspec

/-- Soundness of safe completion in `ConstructCone`: if $x \notin \mathcal{X}_u$ and
`ConstructCone` returns `none`, then the full $h$-step iterated cone is disjoint from
$\mathcal{X}_u$. -/
theorem constructCone_none_spec {expand : Set X → Set X} {pick : Set X → Option X}
    {X_u : Set X} {x : X} {h : ℕ}
    (hpick : ∀ S : Set X, S.Nonempty → ∃ y, pick S = some y ∧ y ∈ S)
    (hx : x ∉ X_u)
    (hres : (constructCone expand pick X_u x h).unsafeState = none) :
    (constructCone expand pick X_u x h).step = h ∧
      (constructCone expand pick X_u x h).cone = iterExpand expand {x} h ∧
      Disjoint (constructCone expand pick X_u x h).cone X_u := by
  have hdisj : Disjoint ({x} : Set X) X_u := Set.disjoint_singleton_left.mpr hx
  have hspec := (constructConeAux_spec hpick 0 h {x} hdisj).2 hres
  simpa [constructCone] using hspec

/-- Reachability safety guarantee for Algorithm 3 (`main.tex:569-586, 627`): if `expand`
overapproximates 1-step dynamics of `Step`, $x \notin \mathcal{X}_u$, and `ConstructCone`
returns `none`, then no unsafe state is reachable from $x$ within $h$ steps. -/
theorem constructCone_none_no_unsafe_reachable {expand : Set X → Set X} {pick : Set X → Option X}
    {Step : X → X → Prop} {X_u : Set X} {x : X} {h : ℕ}
    (hpick : ∀ S : Set X, S.Nonempty → ∃ y, pick S = some y ∧ y ∈ S)
    (hover : ∀ (S : Set X) (y z : X), y ∈ S → Step y z → z ∈ S ∪ expand S)
    (hx : x ∉ X_u)
    (hres : (constructCone expand pick X_u x h).unsafeState = none)
    {k : ℕ} (hk : k ≤ h) {y : X} (hreach : ReachableIn Step k x y) :
    y ∉ X_u := by
  rcases constructCone_none_spec hpick hx hres with ⟨-, hcone, hdisj⟩
  have hy : y ∈ (constructCone expand pick X_u x h).cone := by
    rw [hcone]
    exact iterExpand_mono expand {x} hk (iterExpand_overapprox_reachable hover hreach)
  exact Set.disjoint_left.mp hdisj hy

end ConstructCone

section BoundaryBinarySearch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Intermediate-value existence of a barrier boundary point ($B(y) = 0$) on the line segment
$[x, x_{\mathrm{unsafe}}]$ whenever $B$ is continuous, $B(x) \ge 0$, and
$B(x_{\mathrm{unsafe}}) < 0$ (`main.tex:593, 627`). -/
theorem exists_barrier_zero_on_segment {B : E → ℝ} {x x_u : E}
    (hB : Continuous B) (hx : 0 ≤ B x) (hxu : B x_u < 0) :
    ∃ y ∈ segment ℝ x x_u, B y = 0 := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • x_u
  have hcont : ContinuousOn (B ∘ γ) (Icc (0 : ℝ) 1) := by
    have hγ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact (hB.comp hγ).continuousOn
  have h0mem : (0 : ℝ) ∈ Icc ((B ∘ γ) 1) ((B ∘ γ) 0) := by
    simp only [Function.comp_apply, γ, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero]
    exact ⟨hxu.le, hx⟩
  rcases intermediate_value_Icc' zero_le_one hcont h0mem with ⟨t, ht, hBt⟩
  refine ⟨γ t, ?_, hBt⟩
  exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩

/-- Every ReLU barrier network has an activation cube containing a boundary state $B(y) = 0$ on
the line segment between any safe state $x \in \mathcal{C}$ and any unsafe state $x_u$ with
$B(x_u) < 0$ (`main.tex:441, 593, 627`). -/
theorem exists_relu_boundary_cube_on_segment {L : ℕ} {width : Fin (L + 2) → ℕ}
    {hOut : width (Fin.last (L + 1)) = 1}
    (θ : (reluMLPSpec L width).Parameters)
    {x x_u : EuclideanSpace ℝ (Fin (width 0))}
    (hx : 0 ≤ reluBarrier hOut θ x) (hxu : reluBarrier hOut θ x_u < 0) :
    ∃ (y : EuclideanSpace ℝ (Fin (width 0))) (A : ActivationPattern L width),
      y ∈ segment ℝ x x_u ∧ y ∈ closedCubeSet θ A ∧ reluBarrier hOut θ y = 0 := by
  rcases exists_barrier_zero_on_segment (continuous_reluBarrier hOut θ) hx hxu with ⟨y, hy, hBy⟩
  have hmem : WithLp.ofLp y ∈ ⋃ A : ActivationPattern L width, closedCube θ A := by
    rw [iUnion_closedCube_eq_univ]
    trivial
  rcases mem_iUnion.mp hmem with ⟨A, hA⟩
  exact ⟨y, A, hy, (mem_closedCubeSet_iff θ A).mpr hA, hBy⟩

/-- Single bisection step of `BinarySearch` (`main.tex:593, 627`): evaluates $B$ at the midpoint
of `(a, b)` and retains the sub-interval preserving $B(a) \ge 0$ and $B(b) < 0$. -/
noncomputable def bisectStep (B : E → ℝ) (p : E × E) : E × E := by
  classical
  exact if 0 ≤ B ((1 / 2 : ℝ) • (p.1 + p.2)) then ((1 / 2 : ℝ) • (p.1 + p.2), p.2)
    else (p.1, (1 / 2 : ℝ) • (p.1 + p.2))

/-- $n$ iterations of `BinarySearch(x, x_unsafe)` (`main.tex:593, 627`). -/
noncomputable def binarySearch (B : E → ℝ) (x x_u : E) (n : ℕ) : E × E :=
  (bisectStep B)^[n] (x, x_u)

/-- Loop invariant of `binarySearch`: after $n$ bisection steps, the bracket `(a, b)` stays on the
segment $[x, x_u]$, maintains $B(a) \ge 0 > B(b)$, and has width $2^{-n} \|x_u - x\|$. -/
theorem binarySearch_invariant (B : E → ℝ) {x x_u : E}
    (hx : 0 ≤ B x) (hxu : B x_u < 0) (n : ℕ) :
    let p := binarySearch B x x_u n
    0 ≤ B p.1 ∧ B p.2 < 0 ∧
      p.1 ∈ segment ℝ x x_u ∧ p.2 ∈ segment ℝ x x_u ∧
      ‖p.2 - p.1‖ = (1 / 2 : ℝ) ^ n * ‖x_u - x‖ := by
  induction n with
  | zero =>
    exact ⟨hx, hxu, left_mem_segment ℝ x x_u, right_mem_segment ℝ x x_u,
      by simp only [binarySearch, Function.iterate_zero, id_eq, pow_zero, one_mul]⟩
  | succ n ih =>
    rcases ih with ⟨ha, hb, haseg, hbseg, hdist⟩
    have hstep : binarySearch B x x_u (n + 1) = bisectStep B (binarySearch B x x_u n) := by
      simp [binarySearch, Function.iterate_succ_apply']
    dsimp only
    rw [hstep]
    set p := binarySearch B x x_u n
    set m := (1 / 2 : ℝ) • (p.1 + p.2)
    have hmseg : m ∈ segment ℝ x x_u := by
      have hconv : Convex ℝ (segment ℝ x x_u) := convex_segment x x_u
      have hm_eq : m = (1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.2 := smul_add (1 / 2 : ℝ) p.1 p.2
      rw [hm_eq]
      exact hconv haseg hbseg (by norm_num) (by norm_num) (by norm_num)
    have hhalf₁ : p.2 - m = (1 / 2 : ℝ) • (p.2 - p.1) := by
      simp only [m, smul_add, smul_sub]
      module
    have hhalf₂ : m - p.1 = (1 / 2 : ℝ) • (p.2 - p.1) := by
      simp only [m, smul_add, smul_sub]
      module
    unfold bisectStep
    split_ifs with hm
    · refine ⟨hm, hb, hmseg, hbseg, ?_⟩
      change ‖p.2 - m‖ = (1 / 2 : ℝ) ^ (n + 1) * ‖x_u - x‖
      rw [hhalf₁, norm_smul, Real.norm_of_nonneg (by norm_num), hdist, pow_succ', mul_assoc]
    · refine ⟨ha, not_le.mp hm, haseg, hmseg, ?_⟩
      change ‖m - p.1‖ = (1 / 2 : ℝ) ^ (n + 1) * ‖x_u - x‖
      rw [hhalf₂, norm_smul, Real.norm_of_nonneg (by norm_num), hdist, pow_succ', mul_assoc]

private theorem isClosed_segment_normed (x y : E) : IsClosed (segment ℝ x y) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • y) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hEq : segment ℝ x y = (fun t : ℝ ↦ (1 - t) • x + t • y) '' Icc (0 : ℝ) 1 := by
    ext z
    simp only [segment, mem_ofPred_eq, mem_image, mem_Icc]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
  rw [hEq]
  exact (isCompact_Icc.image hcont).isClosed

/-- Convergence of `binarySearch`: on a complete normed space (such as `EuclideanSpace ℝ (Fin m)`),
both endpoints of `binarySearch B x x_u n` converge to a barrier boundary point $y \in [x, x_u]$
with $B(y) = 0$ (`main.tex:593, 627`). -/
theorem binarySearch_converges_to_zero [CompleteSpace E] {B : E → ℝ} {x x_u : E}
    (hB : Continuous B) (hx : 0 ≤ B x) (hxu : B x_u < 0) :
    ∃ y ∈ segment ℝ x x_u, B y = 0 ∧
      Tendsto (fun n ↦ (binarySearch B x x_u n).1) atTop (𝓝 y) ∧
      Tendsto (fun n ↦ (binarySearch B x x_u n).2) atTop (𝓝 y) := by
  have hstep_dist : ∀ n : ℕ,
      dist ((binarySearch B x x_u n).1) ((binarySearch B x x_u (n + 1)).1) ≤
        ‖x_u - x‖ * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have hinv := binarySearch_invariant B hx hxu n
    have hnext : binarySearch B x x_u (n + 1) = bisectStep B (binarySearch B x x_u n) := by
      simp [binarySearch, Function.iterate_succ_apply']
    rw [hnext]
    set p := binarySearch B x x_u n
    unfold bisectStep
    split_ifs with hm
    · rw [dist_eq_norm]
      have hsub : p.1 - (1 / 2 : ℝ) • (p.1 + p.2) = -((1 / 2 : ℝ) • (p.2 - p.1)) := by
        simp only [smul_add, smul_sub]
        module
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), hinv.2.2.2.2, pow_succ']
      ring_nf
      exact le_rfl
    · simp only [dist_self]
      positivity
  have hcauchy : CauchySeq (fun n ↦ (binarySearch B x x_u n).1) := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) ((1 / 2 : ℝ) * ‖x_u - x‖) (by norm_num) ?_
    intro n
    have hle := hstep_dist n
    have heq : ‖x_u - x‖ * (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * ‖x_u - x‖ * (1 / 2 : ℝ) ^ n := by
      rw [pow_succ']
      ring
    linarith
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨y, hy1⟩
  have hdiff_zero : Tendsto (fun n ↦ (binarySearch B x x_u n).2 - (binarySearch B x x_u n).1)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n ↦ ‖(binarySearch B x x_u n).2 - (binarySearch B x x_u n).1‖) =
        fun n ↦ (1 / 2 : ℝ) ^ n * ‖x_u - x‖ := by
      ext n
      exact (binarySearch_invariant B hx hxu n).2.2.2.2
    rw [hnorm]
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa using hpow.mul_const ‖x_u - x‖
  have hy2 : Tendsto (fun n ↦ (binarySearch B x x_u n).2) atTop (𝓝 y) := by
    have hadd := hy1.add hdiff_zero
    simpa [add_sub_cancel] using hadd
  have hyseg : y ∈ segment ℝ x x_u :=
    (isClosed_segment_normed x x_u).mem_of_tendsto hy1
      (Eventually.of_forall fun n ↦ (binarySearch_invariant B hx hxu n).2.2.1)
  have hBge : 0 ≤ B y :=
    ge_of_tendsto (hB.continuousAt.tendsto.comp hy1)
      (Eventually.of_forall fun n ↦ (binarySearch_invariant B hx hxu n).1)
  have hBle : B y ≤ 0 :=
    le_of_tendsto (hB.continuousAt.tendsto.comp hy2)
      (Eventually.of_forall fun n ↦ (binarySearch_invariant B hx hxu n).2.1.le)
  exact ⟨y, hyseg, le_antisymm hBle hBge, hy1, hy2⟩

end BoundaryBinarySearch

section VerifyCubesOnBoundary

variable {L : ℕ} {width : Fin (L + 2) → ℕ} {X : Type*}

/-- Result of Algorithm 4 (`alg:verify`, `VerifyCubesOnBoundary`, `main.tex:588-625`). -/
@[ext]
structure VerifyResult (L : ℕ) (width : Fin (L + 2) → ℕ) (X : Type*) where
  /-- All activation cubes successfully verified by `verifyLinear`. -/
  verified : Finset (ActivationPattern L width)
  /-- Unexplored boundary cubes lying outside the current lookahead cone. -/
  boundary : Finset (ActivationPattern L width)
  /-- Final expanded lookahead cone upon termination. -/
  cone : Set X
  /-- Whether `fail-safe()` was triggered due to a cube failing `verifyLinear`. -/
  failSafe : Bool

/-- Reachability between activation patterns via 1-bit Hamming steps (`hammingNeighbors`)
staying within a subset `S` of activation patterns (`main.tex:607, 633`). -/
inductive HammingReachableIn (S : Set (ActivationPattern L width)) :
    ActivationPattern L width → ActivationPattern L width → Prop
  | refl {c : ActivationPattern L width} : c ∈ S → HammingReachableIn S c c
  | step {c₁ c₂ c₃ : ActivationPattern L width} :
      HammingReachableIn S c₁ c₂ → c₃ ∈ hammingNeighbors c₂ → c₃ ∈ S →
        HammingReachableIn S c₁ c₃

private noncomputable def bfsNb
    (cubeSet : ActivationPattern L width → Set X) (stateSpace : Set X)
    (verified queue : Finset (ActivationPattern L width)) :
    Finset (ActivationPattern L width) := by
  classical
  exact (queue.biUnion hammingNeighbors).filter fun c' ↦
    c' ∉ verified ∧ (cubeSet c' ∩ stateSpace).Nonempty

private noncomputable def bfsOutside
    (cubeSet : ActivationPattern L width → Set X) (stateSpace cone : Set X)
    (verified queue : Finset (ActivationPattern L width)) :
    Finset (ActivationPattern L width) := by
  classical
  exact (bfsNb cubeSet stateSpace verified queue).filter fun c' ↦
    ¬ (cubeSet c' ∩ stateSpace ∩ cone).Nonempty

private noncomputable def bfsInside
    (cubeSet : ActivationPattern L width → Set X) (stateSpace cone : Set X)
    (verified queue : Finset (ActivationPattern L width)) :
    Finset (ActivationPattern L width) := by
  classical
  exact (bfsNb cubeSet stateSpace verified queue).filter fun c' ↦
    (cubeSet c' ∩ stateSpace ∩ cone).Nonempty

/-- Level-synchronous inner BFS loop of Algorithm 4 (`main.tex:606-618`). Each non-empty
iteration strictly increases the size of `verified`, so fuel `Fintype.card (ActivationPattern L
width) + 1` guarantees complete exploration. -/
noncomputable def bfsExpandAux
    (cubeSet : ActivationPattern L width → Set X)
    (stateSpace : Set X)
    (verifyLinear : ActivationPattern L width → Bool)
    (cone : Set X) :
    ℕ → Finset (ActivationPattern L width) → Finset (ActivationPattern L width) →
      Finset (ActivationPattern L width) →
      Finset (ActivationPattern L width) × Finset (ActivationPattern L width) × Bool
  | 0, verified, _, nextBoundary => (verified, nextBoundary, false)
  | fuel + 1, verified, queue, nextBoundary => by
      classical
      exact
        if queue = ∅ then
          (verified, nextBoundary, false)
        else if ∃ c' ∈ bfsInside cubeSet stateSpace cone verified queue,
            verifyLinear c' = false then
          (verified, nextBoundary ∪ bfsOutside cubeSet stateSpace cone verified queue, true)
        else
          bfsExpandAux cubeSet stateSpace verifyLinear cone fuel
            (verified ∪ bfsInside cubeSet stateSpace cone verified queue)
            (bfsInside cubeSet stateSpace cone verified queue)
            (nextBoundary ∪ bfsOutside cubeSet stateSpace cone verified queue)

/-- Inner BFS loop of Algorithm 4 (`main.tex:606-618`) with sufficient fuel for exact
termination over the finite space of activation patterns. -/
noncomputable def bfsExpand
    (cubeSet : ActivationPattern L width → Set X)
    (stateSpace : Set X)
    (verifyLinear : ActivationPattern L width → Bool)
    (cone : Set X)
    (verified queue nextBoundary : Finset (ActivationPattern L width)) :
    Finset (ActivationPattern L width) × Finset (ActivationPattern L width) × Bool :=
  bfsExpandAux cubeSet stateSpace verifyLinear cone
    (Fintype.card (ActivationPattern L width) + 1) verified queue nextBoundary

private theorem bfsExpandAux_sound
    {cubeSet : ActivationPattern L width → Set X}
    {stateSpace : Set X}
    {verifyLinear : ActivationPattern L width → Bool}
    {cone : Set X}
    (fuel : ℕ)
    (verified queue nextBoundary : Finset (ActivationPattern L width))
    (hver : ∀ c ∈ verified, verifyLinear c = true) :
    let res := bfsExpandAux cubeSet stateSpace verifyLinear cone fuel verified queue nextBoundary
    verified ⊆ res.1 ∧
    (∀ c ∈ res.1, verifyLinear c = true) ∧
    (res.2.2 = true → ∃ c, (cubeSet c ∩ stateSpace ∩ cone).Nonempty ∧ verifyLinear c = false) := by
  induction fuel generalizing verified queue nextBoundary with
  | zero =>
    exact ⟨Finset.Subset.rfl, hver, fun h ↦ by simp [bfsExpandAux] at h⟩
  | succ fuel ih =>
    dsimp only
    unfold bfsExpandAux
    split_ifs with hq hbad
    · exact ⟨Finset.Subset.rfl, hver, fun h ↦ by simp at h⟩
    · refine ⟨Finset.Subset.rfl, hver, fun _ ↦ ?_⟩
      rcases hbad with ⟨c', hc', hfalse⟩
      simp only [bfsInside, Finset.mem_filter] at hc'
      exact ⟨c', hc'.2, hfalse⟩
    · have hver' : ∀ c ∈ verified ∪ bfsInside cubeSet stateSpace cone verified queue,
          verifyLinear c = true := by
        intro c hc
        rcases Finset.mem_union.mp hc with h1 | h2
        · exact hver c h1
        · by_contra hne
          exact hbad ⟨c, h2, Bool.eq_false_iff.mpr hne⟩
      rcases ih _ _ _ hver' with ⟨hsub, hgood, hfail⟩
      exact ⟨Finset.subset_union_left.trans hsub, hgood, hfail⟩

private theorem bfsExpandAux_complete
    {cubeSet : ActivationPattern L width → Set X}
    {stateSpace : Set X}
    {verifyLinear : ActivationPattern L width → Bool}
    {cone : Set X}
    (fuel : ℕ)
    (verified queue nextBoundary : Finset (ActivationPattern L width))
    (hfuel : Fintype.card (ActivationPattern L width) - verified.card < fuel)
    (hclosed : ∀ c ∈ verified, c ∉ queue →
      ∀ c' ∈ hammingNeighbors c, (cubeSet c' ∩ stateSpace).Nonempty →
        c' ∈ verified ∨ (¬ (cubeSet c' ∩ stateSpace ∩ cone).Nonempty ∧ c' ∈ nextBoundary)) :
    let res := bfsExpandAux cubeSet stateSpace verifyLinear cone fuel verified queue nextBoundary
    res.2.2 = false →
      ∀ c ∈ res.1, ∀ c' ∈ hammingNeighbors c, (cubeSet c' ∩ stateSpace).Nonempty →
        c' ∈ res.1 ∨ (¬ (cubeSet c' ∩ stateSpace ∩ cone).Nonempty ∧ c' ∈ res.2.1) := by
  classical
  induction fuel generalizing verified queue nextBoundary with
  | zero =>
    omega
  | succ fuel ih =>
    dsimp only
    unfold bfsExpandAux
    split_ifs with hq hbad
    · intro _ c hc c' hc' hne
      have hnotq : c ∉ queue := by simp [hq]
      exact hclosed c hc hnotq c' hc' hne
    · intro hfalse
      simp at hfalse
    · intro hfalse
      set inside := bfsInside cubeSet stateSpace cone verified queue
      set outside := bfsOutside cubeSet stateSpace cone verified queue
      have hclosed' : ∀ c ∈ verified ∪ inside, c ∉ inside →
          ∀ c' ∈ hammingNeighbors c, (cubeSet c' ∩ stateSpace).Nonempty →
            c' ∈ verified ∪ inside ∨
              (¬ (cubeSet c' ∩ stateSpace ∩ cone).Nonempty ∧ c' ∈ nextBoundary ∪ outside) := by
        intro c hc hnoti c' hc' hne
        have hcver : c ∈ verified := by
          rcases Finset.mem_union.mp hc with h1 | h2
          · exact h1
          · exact absurd h2 hnoti
        by_cases hcq : c ∈ queue
        · by_cases hc'ver : c' ∈ verified
          · exact Or.inl (Finset.mem_union_left _ hc'ver)
          · have hc'nb : c' ∈ bfsNb cubeSet stateSpace verified queue := by
              simp only [bfsNb, Finset.mem_filter, Finset.mem_biUnion]
              exact ⟨⟨c, hcq, hc'⟩, hc'ver, hne⟩
            by_cases hc'cone : (cubeSet c' ∩ stateSpace ∩ cone).Nonempty
            · left
              apply Finset.mem_union_right
              exact Finset.mem_filter.mpr ⟨hc'nb, hc'cone⟩
            · right
              refine ⟨hc'cone, Finset.mem_union_right _ ?_⟩
              exact Finset.mem_filter.mpr ⟨hc'nb, hc'cone⟩
        · rcases hclosed c hcver hcq c' hc' hne with h1 | ⟨h1, h2⟩
          · exact Or.inl (Finset.mem_union_left _ h1)
          · exact Or.inr ⟨h1, Finset.mem_union_left _ h2⟩
      by_cases hinside : inside = ∅
      · cases fuel with
        | zero =>
          simp only [bfsExpandAux, hinside, Finset.union_empty]
          intro c hc c' hc' hne
          have := hclosed' c (by simpa [hinside] using hc) (by simp [hinside]) c' hc' hne
          simpa [hinside] using this
        | succ fuel' =>
          simp only [bfsExpandAux, hinside, ↓reduceIte, Finset.union_empty]
          intro c hc c' hc' hne
          have := hclosed' c (by simpa [hinside] using hc) (by simp [hinside]) c' hc' hne
          simpa [hinside] using this
      · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hinside
        have hw_not_ver : w ∉ verified := by
          simp only [inside, bfsInside, bfsNb, Finset.mem_filter] at hw
          exact hw.1.2.1
        have hstrict : verified.card < (verified ∪ inside).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_union_left, fun hEq ↦ hw_not_ver ?_⟩
          rw [hEq]
          exact Finset.mem_union_right _ hw
        have hcard_le : (verified ∪ inside).card ≤ Fintype.card (ActivationPattern L width) :=
          Finset.card_le_univ _
        have hfuel' :
            Fintype.card (ActivationPattern L width) - (verified ∪ inside).card < fuel := by
          omega
        exact ih (verified ∪ inside) inside (nextBoundary ∪ outside) hfuel' hclosed' hfalse

private noncomputable def activeBoundary
    (cubeSet : ActivationPattern L width → Set X) (stateSpace cone : Set X)
    (boundary : Finset (ActivationPattern L width)) :
    Finset (ActivationPattern L width) := by
  classical
  exact boundary.filter fun c ↦ (cubeSet c ∩ stateSpace ∩ cone).Nonempty

/-- Outer loop of Algorithm 4 (`alg:verify`, `VerifyCubesOnBoundary`, `main.tex:595-622`),
running for `rem = h + 1 - i` outer cone-expansion iterations. -/
noncomputable def verifyCubesOnBoundaryLoop
    (cubeSet : ActivationPattern L width → Set X)
    (stateSpace : Set X)
    (expand : Set X → Set X)
    (verifyLinear : ActivationPattern L width → Bool) :
    ℕ → Finset (ActivationPattern L width) → Finset (ActivationPattern L width) → Set X →
      VerifyResult L width X
  | 0, verified, boundary, cone => ⟨verified, boundary, cone, false⟩
  | rem + 1, verified, boundary, cone => by
      classical
      exact
        if boundary = ∅ then
          ⟨verified, ∅, cone, false⟩
        else if ∃ c ∈ activeBoundary cubeSet stateSpace cone boundary,
            verifyLinear c = false then
          ⟨verified, boundary, cone, true⟩
        else if (bfsExpand cubeSet stateSpace verifyLinear cone
            (verified ∪ activeBoundary cubeSet stateSpace cone boundary)
            (activeBoundary cubeSet stateSpace cone boundary) ∅).2.2 then
          ⟨(bfsExpand cubeSet stateSpace verifyLinear cone
              (verified ∪ activeBoundary cubeSet stateSpace cone boundary)
              (activeBoundary cubeSet stateSpace cone boundary) ∅).1,
            (bfsExpand cubeSet stateSpace verifyLinear cone
              (verified ∪ activeBoundary cubeSet stateSpace cone boundary)
              (activeBoundary cubeSet stateSpace cone boundary) ∅).2.1,
            cone, true⟩
        else
          verifyCubesOnBoundaryLoop cubeSet stateSpace expand verifyLinear rem
            (bfsExpand cubeSet stateSpace verifyLinear cone
              (verified ∪ activeBoundary cubeSet stateSpace cone boundary)
              (activeBoundary cubeSet stateSpace cone boundary) ∅).1
            (bfsExpand cubeSet stateSpace verifyLinear cone
              (verified ∪ activeBoundary cubeSet stateSpace cone boundary)
              (activeBoundary cubeSet stateSpace cone boundary) ∅).2.1
            (cone ∪ expand cone)

/-- Algorithm 4 (`alg:verify`, `VerifyCubesOnBoundary`, `main.tex:588-625`): given an initial
boundary cube, cone, current step `i`, and lookahead horizon `h`, iteratively verifies boundary
cubes and explores their 1-bit Hamming neighborhoods within the expanding cone until `boundary`
is empty, `i > h`, or `fail-safe()` triggers. -/
noncomputable def verifyCubesOnBoundary
    (cubeSet : ActivationPattern L width → Set X)
    (stateSpace : Set X)
    (expand : Set X → Set X)
    (verifyLinear : ActivationPattern L width → Bool)
    (initialCube : ActivationPattern L width)
    (initCone : Set X) (i h : ℕ) :
    VerifyResult L width X :=
  verifyCubesOnBoundaryLoop cubeSet stateSpace expand verifyLinear
    (if i ≤ h then h - i + 1 else 0) ∅ {initialCube} initCone

private theorem verifyCubesOnBoundaryLoop_sound
    {cubeSet : ActivationPattern L width → Set X}
    {stateSpace : Set X}
    {expand : Set X → Set X}
    {verifyLinear : ActivationPattern L width → Bool}
    (rem : ℕ)
    (verified boundary : Finset (ActivationPattern L width))
    (cone : Set X)
    (hver : ∀ c ∈ verified, verifyLinear c = true) :
    let res := verifyCubesOnBoundaryLoop cubeSet stateSpace expand verifyLinear
      rem verified boundary cone
    verified ⊆ res.verified ∧
    cone ⊆ res.cone ∧
    (∀ c ∈ res.verified, verifyLinear c = true) ∧
    (res.failSafe = true →
      ∃ c, (cubeSet c ∩ stateSpace ∩ res.cone).Nonempty ∧ verifyLinear c = false) := by
  induction rem generalizing verified boundary cone with
  | zero =>
    exact ⟨Finset.Subset.rfl, Subset.rfl, hver, fun h ↦ by simp [verifyCubesOnBoundaryLoop] at h⟩
  | succ rem ih =>
    dsimp only
    unfold verifyCubesOnBoundaryLoop
    split_ifs with hb hbad hbfs
    · exact ⟨Finset.Subset.rfl, Subset.rfl, hver, fun h ↦ by simp at h⟩
    · refine ⟨Finset.Subset.rfl, Subset.rfl, hver, fun _ ↦ ?_⟩
      rcases hbad with ⟨c, hc, hf⟩
      simp only [activeBoundary, Finset.mem_filter] at hc
      exact ⟨c, hc.2, hf⟩
    · have hver1 : ∀ c ∈ verified ∪ activeBoundary cubeSet stateSpace cone boundary,
          verifyLinear c = true := by
        intro c hc
        rcases Finset.mem_union.mp hc with h1 | h2
        · exact hver c h1
        · by_contra hne
          exact hbad ⟨c, h2, Bool.eq_false_iff.mpr hne⟩
      rcases bfsExpandAux_sound _ _ _ _ hver1 with ⟨hsub, hgood, hfail⟩
      exact ⟨Finset.subset_union_left.trans hsub, Subset.rfl, hgood, fun _ ↦ hfail hbfs⟩
    · have hver1 : ∀ c ∈ verified ∪ activeBoundary cubeSet stateSpace cone boundary,
          verifyLinear c = true := by
        intro c hc
        rcases Finset.mem_union.mp hc with h1 | h2
        · exact hver c h1
        · by_contra hne
          exact hbad ⟨c, h2, Bool.eq_false_iff.mpr hne⟩
      rcases bfsExpandAux_sound _ _ _ _ hver1 with ⟨hsub, hgood, _⟩
      rcases ih _ _ _ hgood with ⟨hsub2, hcone2, hgood2, hfail2⟩
      exact ⟨(Finset.subset_union_left.trans hsub).trans hsub2,
        subset_union_left.trans hcone2, hgood2, hfail2⟩

/-- Soundness of verified cubes in Algorithm 4: every activation cube recorded in `res.verified`
satisfies `verifyLinear`. -/
theorem verifyCubesOnBoundary_verified_sound
    {cubeSet : ActivationPattern L width → Set X}
    {stateSpace : Set X}
    {expand : Set X → Set X}
    {verifyLinear : ActivationPattern L width → Bool}
    {initialCube : ActivationPattern L width}
    {initCone : Set X} {i h : ℕ} :
    ∀ c ∈ (verifyCubesOnBoundary cubeSet stateSpace expand verifyLinear
      initialCube initCone i h).verified,
      verifyLinear c = true :=
  (verifyCubesOnBoundaryLoop_sound _ ∅ {initialCube} initCone (by simp)).2.2.1

/-- No-false-alarm soundness of `fail-safe()` in Algorithm 4: whenever `failSafe = true`, there
exists an activation cube intersecting `stateSpace ∩ res.cone` on which `verifyLinear` fails. -/
theorem verifyCubesOnBoundary_failsafe_witness
    {cubeSet : ActivationPattern L width → Set X}
    {stateSpace : Set X}
    {expand : Set X → Set X}
    {verifyLinear : ActivationPattern L width → Bool}
    {initialCube : ActivationPattern L width}
    {initCone : Set X} {i h : ℕ}
    (hfail : (verifyCubesOnBoundary cubeSet stateSpace expand verifyLinear
      initialCube initCone i h).failSafe = true) :
    ∃ c, (cubeSet c ∩ stateSpace ∩
      (verifyCubesOnBoundary cubeSet stateSpace expand verifyLinear
        initialCube initCone i h).cone).Nonempty ∧ verifyLinear c = false :=
  (verifyCubesOnBoundaryLoop_sound _ ∅ {initialCube} initCone (by simp)).2.2.2 hfail

/-- Graph-reachability completeness of Algorithm 4 (`main.tex:588-634`): if `verifyCubesOnBoundary`
terminates without triggering `fail-safe()` with `i ≤ h` and `initialCube` intersecting
`stateSpace ∩ initCone`, then every cube reachable from `initialCube` by 1-bit Hamming steps
staying inside `{c | (cubeSet c ∩ stateSpace ∩ initCone).Nonempty}` is verified and satisfies
`verifyLinear`. -/
theorem verifyCubesOnBoundary_complete_on_initCone
    {cubeSet : ActivationPattern L width → Set X}
    {stateSpace : Set X}
    {expand : Set X → Set X}
    {verifyLinear : ActivationPattern L width → Bool}
    {initialCube : ActivationPattern L width}
    {initCone : Set X} {i h : ℕ}
    (hih : i ≤ h)
    (hinit_inter : (cubeSet initialCube ∩ stateSpace ∩ initCone).Nonempty)
    (hok : (verifyCubesOnBoundary cubeSet stateSpace expand verifyLinear
      initialCube initCone i h).failSafe = false)
    {c : ActivationPattern L width}
    (hreach : HammingReachableIn
      {c' | (cubeSet c' ∩ stateSpace ∩ initCone).Nonempty} initialCube c) :
    c ∈ (verifyCubesOnBoundary cubeSet stateSpace expand verifyLinear
      initialCube initCone i h).verified ∧ verifyLinear c = true := by
  classical
  have hres_def : verifyCubesOnBoundary cubeSet stateSpace expand verifyLinear
      initialCube initCone i h =
      verifyCubesOnBoundaryLoop cubeSet stateSpace expand verifyLinear
        (h - i + 1) ∅ {initialCube} initCone := by
    simp [verifyCubesOnBoundary, hih]
  rw [hres_def] at hok ⊢
  unfold verifyCubesOnBoundaryLoop at hok ⊢
  have hne : ({initialCube} : Finset (ActivationPattern L width)) ≠ ∅ := Finset.singleton_ne_empty _
  simp only [hne, ↓reduceIte] at hok ⊢
  set active := activeBoundary cubeSet stateSpace initCone {initialCube}
  have hinit_act : initialCube ∈ active := by
    simp only [active, activeBoundary, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨trivial, hinit_inter⟩
  have hnotbad : ¬ (∃ c' ∈ active, verifyLinear c' = false) := by
    intro hbad
    simp only [hbad, ↓reduceIte] at hok
    exact Bool.noConfusion hok
  simp only [hnotbad, ↓reduceIte] at hok ⊢
  set bfsRes := bfsExpand cubeSet stateSpace verifyLinear initCone (∅ ∪ active) active ∅
  have hbfs_ok : bfsRes.2.2 = false := by
    by_contra hne_f
    have htrue : bfsRes.2.2 = true := Bool.eq_true_of_not_eq_false hne_f
    simp only [htrue, ↓reduceIte] at hok
    exact Bool.noConfusion hok
  simp only [hbfs_ok, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hact_ver : ∀ c' ∈ ∅ ∪ active, verifyLinear c' = true := by
    intro c' hc'
    simp only [Finset.empty_union] at hc'
    by_contra hne'
    exact hnotbad ⟨c', hc', Bool.eq_false_iff.mpr hne'⟩
  have hbfs_sound := bfsExpandAux_sound (cubeSet := cubeSet) (stateSpace := stateSpace)
    (cone := initCone)
    (Fintype.card (ActivationPattern L width) + 1) (∅ ∪ active) active ∅ hact_ver
  have hbfs_closed : ∀ u ∈ bfsRes.1, ∀ v ∈ hammingNeighbors u,
      (cubeSet v ∩ stateSpace).Nonempty →
        v ∈ bfsRes.1 ∨ (¬ (cubeSet v ∩ stateSpace ∩ initCone).Nonempty ∧ v ∈ bfsRes.2.1) := by
    apply bfsExpandAux_complete (Fintype.card (ActivationPattern L width) + 1)
      (∅ ∪ active) active ∅ (by omega)
    · intro u hu hnotq
      simp only [Finset.empty_union] at hu
      exact absurd hu hnotq
    · exact hbfs_ok
  have hc_bfs : c ∈ bfsRes.1 := by
    induction hreach with
    | refl _ =>
      exact hbfs_sound.1 (Finset.mem_union_right _ hinit_act)
    | @step c₂ c₃ _ hnb hmem ih =>
      have hstate : (cubeSet c₃ ∩ stateSpace).Nonempty := by
        rcases hmem with ⟨x, ⟨hx1, hx2⟩, _⟩
        exact ⟨x, hx1, hx2⟩
      rcases hbfs_closed c₂ ih c₃ hnb hstate with h1 | ⟨hnotcone, _⟩
      · exact h1
      · exact absurd hmem hnotcone
  have hloop_sound := verifyCubesOnBoundaryLoop_sound (cubeSet := cubeSet)
    (stateSpace := stateSpace) (expand := expand) (h - i) bfsRes.1 bfsRes.2.1
    (initCone ∪ expand initCone) hbfs_sound.2.1
  have hc_final : c ∈ (verifyCubesOnBoundaryLoop cubeSet stateSpace expand verifyLinear
      (h - i) bfsRes.1 bfsRes.2.1 (initCone ∪ expand initCone)).verified :=
    hloop_sound.1 hc_bfs
  exact ⟨hc_final, hloop_sound.2.2.1 c hc_final⟩

end VerifyCubesOnBoundary

section MainReLUMonitor

variable {L : ℕ} {width : Fin (L + 2) → ℕ} {X : Type*}

/-- State of the ReLU-CBF online monitor (Algorithm 2, `alg:monitor-main`, `main.tex:541-568`). -/
@[ext]
structure ReLUMonitorState (X : Type*) where
  /-- Current verdict (`true` = 1, `false` = 0). -/
  verdict : Bool
  /-- Safe state region $\mathcal{X}_{\mathrm{safe}} = \mathcal{X} \setminus \mathcal{X}_u$. -/
  safeSet : Set X

/-- `Init` subroutine of Algorithm 2 (`main.tex:546-548`). -/
def reluMonitorInit (stateSpace X_u : Set X) : ReLUMonitorState X where
  verdict := true
  safeSet := stateSpace \ X_u

/-- `Next` subroutine of Algorithm 2 (`alg:monitor-main`, `main.tex:549-566`): runs
`ConstructCone` and, if an unsafe state is found, locates a boundary cube and runs
`VerifyCubesOnBoundary`, latching `false` on any detected violation. -/
noncomputable def reluMonitorNext
    (cubeSet : ActivationPattern L width → Set X)
    (stateSpace X_u : Set X)
    (expand : Set X → Set X)
    (pick : Set X → Option X)
    (locateBoundary : X → X → ActivationPattern L width)
    (verifyLinear : ActivationPattern L width → Bool)
    (h : ℕ)
    (st : ReLUMonitorState X) (x : X) : ReLUMonitorState X :=
  match (constructCone expand pick X_u x h).unsafeState with
  | none => st
  | some x_u =>
      ⟨if st.verdict then
          !(verifyCubesOnBoundary cubeSet stateSpace expand verifyLinear
            (locateBoundary x x_u) (constructCone expand pick X_u x h).cone
            (constructCone expand pick X_u x h).step h).failSafe
        else false, st.safeSet⟩

/-- Sticky-false property of Algorithm 2 (`main.tex:556`): once the monitor verdict is `false`,
subsequent `Next` calls preserve `false`. -/
theorem reluMonitorNext_sticky_false
    (cubeSet : ActivationPattern L width → Set X)
    (stateSpace X_u : Set X)
    (expand : Set X → Set X) (pick : Set X → Option X)
    (locateBoundary : X → X → ActivationPattern L width)
    (verifyLinear : ActivationPattern L width → Bool) (h : ℕ)
    {st : ReLUMonitorState X} (hf : st.verdict = false) (x : X) :
    (reluMonitorNext cubeSet stateSpace X_u expand pick locateBoundary
      verifyLinear h st x).verdict = false := by
  unfold reluMonitorNext
  cases hcone : (constructCone expand pick X_u x h).unsafeState with
  | none => exact hf
  | some x_u => simp [hf]

/-- When `ConstructCone` finds no unsafe state within horizon $h$, Algorithm 2 preserves the
current verdict and guarantees no unsafe state is reachable in $\le h$ steps (`main.tex:627`). -/
theorem reluMonitorNext_safe_of_no_unsafe
    {cubeSet : ActivationPattern L width → Set X}
    {stateSpace X_u : Set X}
    {expand : Set X → Set X} {pick : Set X → Option X}
    {Step : X → X → Prop}
    {locateBoundary : X → X → ActivationPattern L width}
    {verifyLinear : ActivationPattern L width → Bool} {h : ℕ}
    (hpick : ∀ S : Set X, S.Nonempty → ∃ y, pick S = some y ∧ y ∈ S)
    (hover : ∀ (S : Set X) (y z : X), y ∈ S → Step y z → z ∈ S ∪ expand S)
    {st : ReLUMonitorState X} {x : X} (hx : x ∉ X_u)
    (hnone : (constructCone expand pick X_u x h).unsafeState = none) :
    (reluMonitorNext cubeSet stateSpace X_u expand pick locateBoundary
      verifyLinear h st x).verdict = st.verdict ∧
    ∀ k ≤ h, ∀ y, ReachableIn Step k x y → y ∉ X_u := by
  refine ⟨by simp [reluMonitorNext, hnone], fun k hk y hreach ↦
    constructCone_none_no_unsafe_reachable hpick hover hx hnone hk hreach⟩

/-- Whenever Algorithm 2 flips from `true` to `false`, `ConstructCone` detected an unsafe state in
the lookahead cone and `VerifyCubesOnBoundary` found a cube violating `verifyLinear`. -/
theorem reluMonitorNext_failsafe_witness
    {cubeSet : ActivationPattern L width → Set X}
    {stateSpace X_u : Set X}
    {expand : Set X → Set X} {pick : Set X → Option X}
    {locateBoundary : X → X → ActivationPattern L width}
    {verifyLinear : ActivationPattern L width → Bool} {h : ℕ}
    (hpick : ∀ S : Set X, S.Nonempty → ∃ y, pick S = some y ∧ y ∈ S)
    {st : ReLUMonitorState X} {x : X} (hx : x ∉ X_u)
    (htrue : st.verdict = true)
    (hflip : (reluMonitorNext cubeSet stateSpace X_u expand pick locateBoundary
      verifyLinear h st x).verdict = false) :
    ∃ x_u, x_u ∈ (constructCone expand pick X_u x h).cone ∧ x_u ∈ X_u ∧
      ∃ c, verifyLinear c = false := by
  unfold reluMonitorNext at hflip
  cases hcone : (constructCone expand pick X_u x h).unsafeState with
  | none =>
    simp [hcone, htrue] at hflip
  | some x_u =>
    simp only [hcone, htrue, ↓reduceIte, Bool.not_eq_false'] at hflip
    rcases constructCone_unsafe_spec hpick hx hcone with ⟨h1, h2, _⟩
    rcases verifyCubesOnBoundary_failsafe_witness hflip with ⟨c, _, hcf⟩
    exact ⟨x_u, h1, h2, c, hcf⟩

end MainReLUMonitor

section IntendedDomainWitnesses

/-- Joint non-vacuity witness for Definition 1 (`IsControlBarrierFunction`) and
`cbf_forward_invariant_of_linear_bound` on a non-degenerate 2D control-affine system with
state space $\mathbb{R}^2$, 1D control input, linear class-$\mathcal{K}$ function
$\alpha = \mathrm{id}$, and trajectory $\gamma(t) = (2t, 0)$. -/
theorem witness_2d_control_barrier :
    ∃ (sys : ControlAffineSystem 2 1)
      (π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (X₀ X_u : Set (EuclideanSpace ℝ (Fin 2)))
      (B : EuclideanSpace ℝ (Fin 2) → ℝ)
      (α : ℝ → ℝ)
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsControlBarrierFunction sys π X₀ X_u B α ∧
      sys.IsAdmissiblePolicy π ∧
      sys.IsClosedLoopTrajectory π γ ∧
      γ 0 ∈ X₀ ∧
      X_u.Nonempty ∧
      ∀ t ≥ 0, γ t ∈ forwardInvariantSet sys.stateSpace B ∧ γ t ∉ X_u := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let sys : ControlAffineSystem 2 1 :=
    { stateSpace := Set.univ
      actionSpace := Set.univ
      drift := fun _ ↦ e0
      controlMatrix := fun _ ↦ Matrix.of ![![1], ![0]] }
  let π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ WithLp.toLp 2 ![1]
  let X₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0}
  let X_u : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0}
  let B : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (2 * t) • e0
  have hcl : ∀ x, sys.closedLoop π x = (2 : ℝ) • e0 := by
    intro x
    ext i
    fin_cases i
    · simp [sys, π, e0, ControlAffineSystem.closedLoop_apply, Matrix.mulVec, dotProduct]
      norm_num
    · simp [sys, π, e0, ControlAffineSystem.closedLoop_apply, Matrix.mulVec, dotProduct]
  have hgrad : ∀ x, gradient B x = e0 := by
    intro x
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e0 =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
      ext y
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      change dotProduct (WithLp.ofLp y) (star (WithLp.ofLp e0)) = y 0
      simp [e0, dotProduct, Fin.sum_univ_two]
    rw [hdual]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hcontDiff : ContDiff ℝ 1 B := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have htraj : sys.IsClosedLoopTrajectory π γ := by
    rw [ControlAffineSystem.isClosedLoopTrajectory_iff]
    refine ⟨fun t _ ↦ ?_, fun _ _ ↦ trivial⟩
    dsimp only
    rw [hcl]
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact (hmul.smul_const e0).hasDerivWithinAt
  have hinner : ∀ x, inner ℝ (gradient B x) (sys.closedLoop π x) = 2 := by
    intro x
    rw [hgrad x, hcl x, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [e0, dotProduct]
  have hCBF : IsControlBarrierFunction sys π X₀ X_u B id :=
    { contDiff := hcontDiff
      classK := isClassK_id
      init_nonneg := fun _ hx ↦ hx
      unsafe_neg := fun _ hx ↦ hx
      barrier_cond := fun x hx ↦ by
        rw [hinner x]
        dsimp only [id_eq]
        linarith [(mem_forwardInvariantSet.mp hx).2] }
  have hinv := cbf_forward_invariant_of_linear_bound (L := 0) (X_u := X_u) hcontDiff
    (fun _ hx ↦ hx) (fun x _ ↦ by rw [hinner x]; norm_num) htraj (by simp [B, γ])
  refine ⟨sys, π, X₀, X_u, B, id, γ, hCBF,
    ControlAffineSystem.isAdmissiblePolicy_iff.mpr fun _ _ ↦ trivial,
    htraj, by simp [X₀, γ], ⟨-e0, by simp [X_u, e0]⟩, hinv⟩

/-- Width profile `(2, 2, 1)` for the 2D, 2-hidden-neuron ReLU barrier witness. -/
abbrev witnessTwoLayerWidth : Fin 3 → ℕ :=
  fun i ↦ if i.val < 2 then 2 else 1

/-- Joint non-vacuity witness for Definition 2 (`IsReLUControlBarrierFunction`), per-cube
`IsLocalReLUCBFOnCube`, IVT boundary existence, and Algorithm 4 (`verifyCubesOnBoundary`) on a
genuine 2D, 2-hidden-neuron, 4-activation-cube ReLU network
$B(x_0, x_1) = \max(0, x_0) + \max(0, x_1) - 1$. -/
theorem witness_2d_relu_cbf :
    ∃ (hOut : witnessTwoLayerWidth (Fin.last 2) = 1)
      (θ : (reluMLPSpec 1 witnessTwoLayerWidth).Parameters)
      (sys : ControlAffineSystem 2 1)
      (π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (X_u : Set (EuclideanSpace ℝ (Fin 2))),
      IsReLUControlBarrierFunction hOut θ sys π X_u ∧
      (∀ A : ActivationPattern 1 witnessTwoLayerWidth, IsLocalReLUCBFOnCube hOut θ sys π X_u A) ∧
      (X_u ∩ sys.stateSpace).Nonempty ∧
      (∃ x ∈ sys.stateSpace, 0 < reluBarrier hOut θ x) ∧
      (∀ A : ActivationPattern 1 witnessTwoLayerWidth,
        (closedCubeSet θ A ∩ sys.stateSpace).Nonempty) ∧
      (verifyCubesOnBoundary (closedCubeSet θ) sys.stateSpace id (fun _ ↦ true)
        (fun _ ↦ true) sys.stateSpace 0 1).failSafe = false := by
  have hOut : witnessTwoLayerWidth (Fin.last 2) = 1 := rfl
  let W1 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b1 : Fin 2 → ℝ := 0
  let W2 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let b2 : Fin 1 → ℝ := ![-1]
  let θ : (reluMLPSpec 1 witnessTwoLayerWidth).Parameters := fun i ↦
    match i with
    | ⟨0, _⟩ => (W1, b1)
    | ⟨1, _⟩ => (W2, b2)
  let sys : ControlAffineSystem 2 1 :=
    { stateSpace := {x | -(1 / 2 : ℝ) ≤ x 0 ∧ -(1 / 2 : ℝ) ≤ x 1}
      actionSpace := Set.univ
      drift := id
      controlMatrix := fun _ ↦ 0 }
  let π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let X_u : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0 ∧ x 1 < 0}
  have hcl : ∀ x, sys.closedLoop π x = x := by
    intro x
    ext i
    simp [sys, ControlAffineSystem.closedLoop_apply]
  have hB_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      reluBarrier hOut θ x = max 0 (x 0) + max 0 (x 1) - 1 := by
    intro x
    have h1 : (reluMLPSpec 1 witnessTwoLayerWidth).evalPrefix θ (WithLp.ofLp x) (1 : Fin 3) =
        fun j : Fin 2 ↦ max 0 (x j) := by
      ext j
      have hsucc := TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ
        (reluMLPSpec 1 witnessTwoLayerWidth) θ (WithLp.ofLp x) (0 : Fin 2)
      have hj := congrFun hsucc j
      have hzero : (reluMLPSpec 1 witnessTwoLayerWidth).evalPrefix θ (WithLp.ofLp x) 0 =
          WithLp.ofLp x :=
        TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero (reluMLPSpec 1 witnessTwoLayerWidth) θ
          (WithLp.ofLp x)
      have hact : (reluMLPSpec 1 witnessTwoLayerWidth).layerActivation (0 : Fin 2) = reluScalar :=
        TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt _ (0 : Fin 2) (by decide)
      rw [hact] at hj
      change (reluMLPSpec 1 witnessTwoLayerWidth).evalPrefix θ (WithLp.ofLp x) 1 j =
        reluScalar (((W1 *ᵥ
          (reluMLPSpec 1 witnessTwoLayerWidth).evalPrefix θ (WithLp.ofLp x) 0) j) + b1 j) at hj
      rw [hj, hzero, reluScalar_eq_max]
      simp [W1, b1]
    rw [reluBarrier_eq, TauCeti.Neuromanifold.MLPSpec.realize_succ]
    change ((W2 *ᵥ (reluMLPSpec 1 witnessTwoLayerWidth).evalPrefix θ (WithLp.ofLp x) 1) 0 +
      b2 0) = _
    rw [h1]
    simp [W2, b2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hpre_val : ∀ (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2),
      preActivation θ (WithLp.ofLp x) ⟨0, j⟩ = x j := by
    intro x j
    rw [preActivation_eq]
    have hzero : (reluMLPSpec 1 witnessTwoLayerWidth).evalPrefix θ (WithLp.ofLp x) 0 =
        WithLp.ofLp x :=
      TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero (reluMLPSpec 1 witnessTwoLayerWidth) θ
        (WithLp.ofLp x)
    change ((W1 *ᵥ (reluMLPSpec 1 witnessTwoLayerWidth).evalPrefix θ (WithLp.ofLp x) 0) j +
      b1 j) = x j
    rw [hzero]
    simp [W1, b1]
  have hpre_eq : ∀ (A : ActivationPattern 1 witnessTwoLayerWidth) (j : Fin 2),
      preActivationWeight θ A ⟨0, j⟩ = fun c ↦ if j = c then 1 else 0 := by
    intro A j
    ext c
    rw [preActivationWeight_eq]
    simp only [Fin.castSucc_zero, maskedWeight_zero]
    change (W1 * (1 : Matrix (Fin 2) (Fin 2) ℝ)) j c = _
    rw [Matrix.mul_one]
    exact Matrix.one_apply
  have hpre_dot : ∀ (A : ActivationPattern 1 witnessTwoLayerWidth) (j : Fin 2) x,
      dotProduct (preActivationWeight θ A ⟨0, j⟩) (WithLp.ofLp (sys.closedLoop π x)) = x j := by
    intro A j x
    rw [hpre_eq A j, hcl x]
    fin_cases j <;> simp [dotProduct]
  have heff_dot : ∀ (A : ActivationPattern 1 witnessTwoLayerWidth) x,
      dotProduct (effectiveGrad hOut θ A) (WithLp.ofLp (sys.closedLoop π x)) =
        (if A ⟨0, 0⟩ then x 0 else 0) + (if A ⟨0, 1⟩ then x 1 else 0) := by
    intro A x
    rw [hcl x, effectiveGrad_eq, effectiveWeight_eq]
    have hmw : ∀ (j c : Fin 2), maskedWeight θ A 1 j c =
        if A ⟨0, j⟩ then (if j = c then 1 else 0) else 0 := by
      intro j c
      have h1 := maskedWeight_first (L' := 0) (w := witnessTwoLayerWidth) θ A j c
      simpa [θ, W1, Matrix.one_apply] using h1
    change ∑ c : Fin 2, (∑ k : Fin 2, W2 0 k * maskedWeight θ A 1 k c) * x c = _
    by_cases h0 : A ⟨0, 0⟩ <;> by_cases h1 : A ⟨0, 1⟩ <;>
      simp [Fin.sum_univ_two, hmw, W2, h0, h1]
  have hdisj_all : ∀ A : ActivationPattern 1 witnessTwoLayerWidth,
      closedCubeSet θ A ∩ forwardInvariantSet sys.stateSpace (reluBarrier hOut θ) ∩ X_u = ∅ := by
    intro A
    ext x
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hxC⟩, hxu⟩
    have hBx : reluBarrier hOut θ x = -1 := by
      rw [hB_eval x, max_eq_left hxu.1.le, max_eq_left hxu.2.le]
      norm_num
    linarith [(mem_forwardInvariantSet.mp hxC).2]
  have hlocal : ∀ A : ActivationPattern 1 witnessTwoLayerWidth,
      IsLocalReLUCBFOnCube hOut θ sys π X_u A := by
    intro A
    refine ⟨hdisj_all A, fun x _ hxCube hBx0 ↦ ?_⟩
    refine ⟨fun ⟨i, j⟩ hp _ ↦ ?_, fun ⟨i, j⟩ hp _ ↦ ?_, ?_⟩
    · fin_cases i
      change 0 ≤ dotProduct (preActivationWeight θ A ⟨0, j⟩) (WithLp.ofLp (sys.closedLoop π x))
      rw [hpre_dot A j x]
      have h0 : x j = 0 := by
        rw [← hpre_val x j]
        exact (mem_unstableNeurons_iff θ (WithLp.ofLp x)).mp hp
      linarith
    · fin_cases i
      change dotProduct (preActivationWeight θ A ⟨0, j⟩) (WithLp.ofLp (sys.closedLoop π x)) ≤ 0
      rw [hpre_dot A j x]
      have h0 : x j = 0 := by
        rw [← hpre_val x j]
        exact (mem_unstableNeurons_iff θ (WithLp.ofLp x)).mp hp
      linarith
    · rw [heff_dot A x]
      have hsigns := (mem_closedCube_iff_preActivation θ A (WithLp.ofLp x)).mp
        ((mem_closedCubeSet_iff θ A).mp hxCube)
      have hs0 := hsigns ⟨0, 0⟩
      have hs1 := hsigns ⟨0, 1⟩
      rw [hpre_val x 0] at hs0
      rw [hpre_val x 1] at hs1
      have hBval : max 0 (x 0) + max 0 (x 1) = 1 := by
        have := hB_eval x
        linarith
      by_cases hA0 : A ⟨0, 0⟩ <;> by_cases hA1 : A ⟨0, 1⟩ <;>
        simp only [hA0, hA1, Bool.false_eq_true, ↓reduceIte] at hs0 hs1 ⊢
      · rw [max_eq_right hs0, max_eq_right hs1] at hBval
        linarith
      · rw [max_eq_right hs0, max_eq_left hs1] at hBval
        linarith
      · rw [max_eq_left hs0, max_eq_right hs1] at hBval
        linarith
      · rw [max_eq_left hs0, max_eq_left hs1] at hBval
        linarith
  have hglobal : IsReLUControlBarrierFunction hOut θ sys π X_u := by
    refine ⟨hdisj_all, ⟨fun _ ↦ true, fun x hxS hBx0 ↦ ?_⟩⟩
    refine ⟨fun ⟨i, j⟩ hp _ ↦ ?_, fun _ _ hfalse ↦ absurd hfalse (by decide), ?_⟩
    · fin_cases i
      change 0 ≤ dotProduct (preActivationWeight θ (fun _ ↦ true) ⟨0, j⟩)
        (WithLp.ofLp (sys.closedLoop π x))
      rw [hpre_dot _ j x]
      have h0 : x j = 0 := by
        rw [← hpre_val x j]
        exact (mem_unstableNeurons_iff θ (WithLp.ofLp x)).mp hp
      linarith
    · rw [heff_dot (fun _ ↦ true) x]
      simp only [↓reduceIte]
      have hBval : max 0 (x 0) + max 0 (x 1) = 1 := by
        have := hB_eval x
        linarith
      rcases le_or_gt (0 : ℝ) (x 0) with hx0 | hx0 <;>
        rcases le_or_gt (0 : ℝ) (x 1) with hx1 | hx1
      · rw [max_eq_right hx0, max_eq_right hx1] at hBval
        linarith
      · rw [max_eq_right hx0, max_eq_left hx1.le] at hBval
        linarith [hxS.2]
      · rw [max_eq_left hx0.le, max_eq_right hx1] at hBval
        linarith [hxS.1]
      · rw [max_eq_left hx0.le, max_eq_left hx1.le] at hBval
        linarith
  have hxu_ne : (X_u ∩ sys.stateSpace).Nonempty := by
    refine ⟨WithLp.toLp 2 ![-(1 / 4 : ℝ), -(1 / 4 : ℝ)], by simp [X_u], by simp [sys]; norm_num⟩
  have hpos_ex : ∃ x ∈ sys.stateSpace, 0 < reluBarrier hOut θ x := by
    refine ⟨WithLp.toLp 2 ![(2 : ℝ), (2 : ℝ)], by simp [sys]; norm_num, ?_⟩
    rw [hB_eval]
    simp
    norm_num
  have hcubes_ne : ∀ A : ActivationPattern 1 witnessTwoLayerWidth,
      (closedCubeSet θ A ∩ sys.stateSpace).Nonempty := by
    intro A
    let x : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![if A ⟨0, 0⟩ then (1 / 4 : ℝ) else -(1 / 4 : ℝ),
        if A ⟨0, 1⟩ then (1 / 4 : ℝ) else -(1 / 4 : ℝ)]
    have hx0 : x 0 = if A ⟨0, 0⟩ then (1 / 4 : ℝ) else -(1 / 4 : ℝ) := rfl
    have hx1 : x 1 = if A ⟨0, 1⟩ then (1 / 4 : ℝ) else -(1 / 4 : ℝ) := rfl
    refine ⟨x, ?_, ?_⟩
    · rw [mem_closedCubeSet_iff, mem_closedCube_iff_preActivation]
      rintro ⟨i, j⟩
      fin_cases i
      fin_cases j
      · change if A ⟨0, 0⟩ then 0 ≤ preActivation θ (WithLp.ofLp x) ⟨0, 0⟩
          else preActivation θ (WithLp.ofLp x) ⟨0, 0⟩ ≤ 0
        rw [hpre_val x 0, hx0]
        by_cases h0 : A ⟨0, 0⟩ <;> simp only [h0, Bool.false_eq_true, ↓reduceIte] <;> norm_num
      · change if A ⟨0, 1⟩ then 0 ≤ preActivation θ (WithLp.ofLp x) ⟨0, 1⟩
          else preActivation θ (WithLp.ofLp x) ⟨0, 1⟩ ≤ 0
        rw [hpre_val x 1, hx1]
        by_cases h1 : A ⟨0, 1⟩ <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> norm_num
    · refine ⟨?_, ?_⟩
      · rw [hx0]
        by_cases h0 : A ⟨0, 0⟩ <;> simp only [h0, Bool.false_eq_true, ↓reduceIte] <;> norm_num
      · rw [hx1]
        by_cases h1 : A ⟨0, 1⟩ <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> norm_num
  have hvis_ok : (verifyCubesOnBoundary (closedCubeSet θ) sys.stateSpace id (fun _ ↦ true)
      (fun _ ↦ true) sys.stateSpace 0 1).failSafe = false := by
    by_contra hne
    have hfail : (verifyCubesOnBoundary (closedCubeSet θ) sys.stateSpace id (fun _ ↦ true)
        (fun _ ↦ true) sys.stateSpace 0 1).failSafe = true := Bool.eq_true_of_not_eq_false hne
    rcases verifyCubesOnBoundary_failsafe_witness hfail with ⟨_, _, hf⟩
    exact absurd hf (by decide)
  exact ⟨hOut, θ, sys, π, X_u, hglobal, hlocal, hxu_ne, hpos_ex, hcubes_ne, hvis_ok⟩

/-- Joint non-vacuity witness for Theorem 1 (`theorem_monitor_timed_sound` and
`theorem_monitor_sound`) and Remark 1 (`parallel_monitor_timed_sound`) on a non-degenerate 2D
system with $\varepsilon = 1$, $h = 2$, and $\tau \equiv 1/2 < \varepsilon$. -/
theorem witness_monitor_sound_joint :
    ∃ (w : Trace (EuclideanSpace ℝ (Fin 2)))
      (φ : Set (EuclideanSpace ℝ (Fin 2)) → Bool)
      (A : List (EuclideanSpace ℝ (Fin 2)) → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
      (V : Set (EuclideanSpace ℝ (Fin 2)) → Bool)
      (τ : ℕ → ℝ),
      IsPointwiseCondition φ ∧
      IsSoundAbstraction A w 1 ∧
      IsSoundVerifier V φ ∧
      (∀ j, 0 ≤ τ j ∧ τ j < 1) ∧
      (∀ t ≥ 0, timedMonitorVerdict (schematicInitVerified A V 1 2) A V 1 2 w τ t = true) ∧
      (∀ t ≥ 0, φ (traceSegment w 0 (t + 2)) = true) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let w : Trace (EuclideanSpace ℝ (Fin 2)) := fun t ↦ (t + 1) • e0
  let φ : Set (EuclideanSpace ℝ (Fin 2)) → Bool := pointwiseCondition fun x ↦ 0 ≤ x 0
  let A : List (EuclideanSpace ℝ (Fin 2)) → ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun _ _ ↦ {x | 0 ≤ x 0}
  let τ : ℕ → ℝ := fun _ ↦ 1 / 2
  have hA : IsSoundAbstraction A w 1 := by
    rw [isSoundAbstraction_iff]
    intro t ht H _ y hy
    rcases (mem_traceSegment_iff).mp hy with ⟨s, ⟨hts, _⟩, rfl⟩
    simp only [A, mem_ofPred_eq, w, e0, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_one]
    linarith
  have hV : IsSoundVerifier φ φ := isSoundVerifier_self φ
  have hτ : ∀ j, 0 ≤ τ j ∧ τ j < 1 := fun _ ↦ by norm_num [τ]
  have htrue_all : ∀ k : ℕ,
      (monitorStateAt (schematicInitVerified A φ 1 2) A φ 1 (2 * 1 + 2) w k).verdict = true := by
    intro k
    induction k with
    | zero =>
      rw [monitorStateAt_zero, schematicInitVerified_verdict]
      exact (pointwiseCondition_eq_true_iff _ _).mpr fun _ hx ↦ hx
    | succ k ih =>
      rw [monitorStateAt_succ _ A φ zero_lt_one, monitorNextWithHorizon_verdict]
      simp only [ih, ↓reduceIte]
      exact (pointwiseCondition_eq_true_iff _ _).mpr fun _ hx ↦ hx
  have htimed : ∀ t ≥ 0,
      timedMonitorVerdict (schematicInitVerified A φ 1 2) A φ 1 2 w τ t = true :=
    fun t _ ↦ by
      rw [timedMonitorVerdict_eq]
      exact htrue_all (completedSteps 1 τ t)
  have hφ : ∀ t ≥ 0, φ (traceSegment w 0 (t + 2)) = true := by
    intro t ht
    exact theorem_monitor_timed_sound zero_lt_one (by norm_num) hA hV
      (isPointwiseCondition_pointwiseCondition _).downwardClosed
      (isPointwiseCondition_pointwiseCondition _).unionClosed hτ ht (htimed t ht)
  exact ⟨w, φ, A, φ, τ, isPointwiseCondition_pointwiseCondition _, hA, hV, hτ, htimed, hφ⟩

end IntendedDomainWitnesses

end Papers.arxiv_2507_11987
