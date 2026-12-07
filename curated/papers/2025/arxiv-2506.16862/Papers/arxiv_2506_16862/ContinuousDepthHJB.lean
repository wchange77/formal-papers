module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Qi, "Optimal Depth of Neural
   Networks", arXiv:2506.16862 (v1), https://arxiv.org/abs/2506.16862. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Viscosity.HamiltonJacobi

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Continuous-Depth Limit and Hamilton–Jacobi–Bellman Variational Inequality

Formalization of Section 7 (*Continuous-Depth Limit and Free-Boundary Problems*) of
Qian Qi, *"Optimal Depth of Neural Networks"* (`arXiv:2506.16862v1`).

In the continuous-depth limit, residual propagation on a real Hilbert/Euclidean representation
space $E$ over depth horizon $[0, T]$ is governed by an ordinary differential equation
$$\frac{d\mathbf{h}(t)}{dt} = f(\mathbf{h}(t), t), \quad \mathbf{h}(0) = \mathbf{h}_0,$$
generating a two-parameter flow $\Phi(s, t, \mathbf{h})$ for $0 \le t \le s \le T$. Given a
utility function $g : E \to \mathbb{R}$ and running depth cost rate $c \in \mathbb{R}$, the
continuous-time optimal stopping value function is
$$V(\mathbf{h}, t) = \sup_{s \in [t, T]} \bigl(g(\Phi(s, t, \mathbf{h})) - c(s - t)\bigr).$$
This partitions $E \times [0, T]$ into the continuation region $\mathcal{C}$, the stopping region
$\mathcal{S}$, and the free boundary $\partial\mathcal{C}$, and characterizes $V$ via the
Hamilton–Jacobi–Bellman (HJB) variational inequality
$$\max\left(\frac{\partial V}{\partial t} + \langle \nabla_{\mathbf{h}} V, f \rangle - c,
  \quad g(\mathbf{h}) - V(\mathbf{h}, t)\right) = 0$$
both classically at differentiability points and in the Crandall–Lions viscosity sense.

## Main declarations

* `Papers.arxiv_2506_16862.IsODEFlowOn`: two-parameter ODE flow predicate on $[0, T]$.
* `Papers.arxiv_2506_16862.contValueFn`: continuous-depth optimal stopping value function
  $V(\mathbf{h}, t)$.
* `Papers.arxiv_2506_16862.continuationRegion`, `Papers.arxiv_2506_16862.stoppingRegion`,
  `Papers.arxiv_2506_16862.freeBoundary`: state-depth region partition and free boundary
  $\partial\mathcal{C}$.
* `Papers.arxiv_2506_16862.contValueFn_terminal`, `Papers.arxiv_2506_16862.le_contValueFn`,
  `Papers.arxiv_2506_16862.contValueFn_eq_on_stopping`,
  `Papers.arxiv_2506_16862.eq_on_freeBoundary`,
  `Papers.arxiv_2506_16862.continuationRegion_union_stoppingRegion`,
  `Papers.arxiv_2506_16862.disjoint_continuationRegion_stoppingRegion`.
* `Papers.arxiv_2506_16862.contValueFn_dpp`,
  `Papers.arxiv_2506_16862.contValueFn_le_along_flow`,
  `Papers.arxiv_2506_16862.contValueFn_eq_along_flow_of_continuation`: Dynamic Programming
  Principle and submartingale/martingale flow properties.
* `Papers.arxiv_2506_16862.hjb_ineq_of_differentiable`,
  `Papers.arxiv_2506_16862.hjb_eq_on_continuation`,
  `Papers.arxiv_2506_16862.hjb_variational_inequality_classical`: classical HJB variational
  inequality and backward HJB equation on the continuation region.
* `Papers.arxiv_2506_16862.IsHJBVariationalSubsolutionOn`,
  `Papers.arxiv_2506_16862.IsHJBVariationalSupersolutionOn`,
  `Papers.arxiv_2506_16862.IsHJBVariationalSolutionOn`,
  `Papers.arxiv_2506_16862.hjb_viscosity_subsolution`,
  `Papers.arxiv_2506_16862.hjb_viscosity_supersolution`,
  `Papers.arxiv_2506_16862.isHJBVariationalSolutionOn_iff_classical`,
  `Papers.arxiv_2506_16862.isEvolutiveHJSolutionOn_continuation`: viscosity solution
  characterization bridged to `TauCeti.PDE.TouchesEvoFromAboveOn`,
  `TauCeti.PDE.TouchesEvoFromBelowOn`, and `TauCeti.PDE.IsEvolutiveHJSolutionOn`.
* `Papers.arxiv_2506_16862.contractionField`, `Papers.arxiv_2506_16862.contractionFlow`,
  `Papers.arxiv_2506_16862.quadNegUtility`,
  `Papers.arxiv_2506_16862.exists_nonempty_regions_and_hjb_witness_fin2`: non-trivial concrete
  ODE flow witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Corresponds to Section 7 of
`neurips_2025.tex` (`arXiv:2506.16862v1`):
* `\eqref{eq:ode}`: `IsODEFlowOn`.
* Continuation region $\mathcal{C}$, stopping region $\mathcal{S}$, and free boundary
  $\partial\mathcal{C}$: `continuationRegion`, `stoppingRegion`, `freeBoundary`,
  `contValueFn_eq_on_stopping`, `eq_on_freeBoundary`,
  `continuationRegion_union_stoppingRegion`, `disjoint_continuationRegion_stoppingRegion`.
* Remark 7.1, `\eqref{eq:hjb_variational}`, and `\eqref{eq:hjb}`: `contValueFn`,
  `contValueFn_terminal`, `le_contValueFn`, `contValueFn_dpp`, `contValueFn_le_along_flow`,
  `contValueFn_eq_along_flow_of_continuation`, `hjb_ineq_of_differentiable`,
  `hjb_eq_on_continuation`, `hjb_variational_inequality_classical`,
  `hjb_viscosity_subsolution`, `hjb_viscosity_supersolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2506_16862

/-! ### Section 1: Continuous-Depth ODE Flow and Value Function -/

section FlowAndValue

section ODEFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate asserting that `Φ : ℝ → ℝ → E → E` is a two-parameter flow generated by the
time-dependent vector field `f : E → ℝ → E` on the depth horizon `[0, T]`:
1. `Φ t t h = h` for all `0 ≤ t ≤ T` and `h : E`;
2. semigroup composition `Φ s r (Φ r t h) = Φ s t h` for `0 ≤ t ≤ r ≤ s ≤ T`;
3. `HasDerivWithinAt (fun u ↦ Φ u t h) (f (Φ s t h) s) (Set.Icc t T) s` for
   `0 ≤ t ≤ s ≤ T`. -/
def IsODEFlowOn (f : E → ℝ → E) (Φ : ℝ → ℝ → E → E) (T : ℝ) : Prop :=
  (∀ t, 0 ≤ t → t ≤ T → ∀ h, Φ t t h = h) ∧
  (∀ t r s, 0 ≤ t → t ≤ r → r ≤ s → s ≤ T → ∀ h, Φ s r (Φ r t h) = Φ s t h) ∧
  (∀ t s, 0 ≤ t → t ≤ s → s ≤ T → ∀ h,
    HasDerivWithinAt (fun u ↦ Φ u t h) (f (Φ s t h) s) (Set.Icc t T) s)

/-- Definitional unfolding of `IsODEFlowOn`. -/
theorem isODEFlowOn_def (f : E → ℝ → E) (Φ : ℝ → ℝ → E → E) (T : ℝ) :
    IsODEFlowOn f Φ T =
      ((∀ t, 0 ≤ t → t ≤ T → ∀ h, Φ t t h = h) ∧
      (∀ t r s, 0 ≤ t → t ≤ r → r ≤ s → s ≤ T → ∀ h, Φ s r (Φ r t h) = Φ s t h) ∧
      (∀ t s, 0 ≤ t → t ≤ s → s ≤ T → ∀ h,
        HasDerivWithinAt (fun u ↦ Φ u t h) (f (Φ s t h) s) (Set.Icc t T) s)) := by
  rw [IsODEFlowOn]

@[simp, grind =]
theorem isODEFlowOn_iff {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {T : ℝ} :
    IsODEFlowOn f Φ T ↔
      (∀ t, 0 ≤ t → t ≤ T → ∀ h, Φ t t h = h) ∧
      (∀ t r s, 0 ≤ t → t ≤ r → r ≤ s → s ≤ T → ∀ h, Φ s r (Φ r t h) = Φ s t h) ∧
      (∀ t s, 0 ≤ t → t ≤ s → s ≤ T → ∀ h,
        HasDerivWithinAt (fun u ↦ Φ u t h) (f (Φ s t h) s) (Set.Icc t T) s) := by
  rw [isODEFlowOn_def]

private lemma continuousOn_flow {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) {t : ℝ} (ht0 : 0 ≤ t) (h : E) :
    ContinuousOn (fun u ↦ Φ u t h) (Set.Icc t T) := by
  intro s hs
  exact ((isODEFlowOn_iff.mp hFlow).2.2 t s ht0 hs.1 hs.2 h).continuousWithinAt

end ODEFlow

section ValueDef

variable {E : Type*}

/-- Continuous-time optimal stopping value function `V(h, t)` starting at state `h : E` and
depth `t : ℝ` over horizon `T` with utility `g : E → ℝ` and running cost rate `c : ℝ`. -/
def contValueFn (Φ : ℝ → ℝ → E → E) (g : E → ℝ) (c T : ℝ) (h : E) (t : ℝ) : ℝ :=
  sSup ((fun s ↦ g (Φ s t h) - c * (s - t)) '' Set.Icc t T)

/-- Definitional unfolding of `contValueFn`. -/
theorem contValueFn_def (Φ : ℝ → ℝ → E → E) (g : E → ℝ) (c T : ℝ) (h : E) (t : ℝ) :
    contValueFn Φ g c T h t = sSup ((fun s ↦ g (Φ s t h) - c * (s - t)) '' Set.Icc t T) := by
  rw [contValueFn]

private lemma bddAbove_payoff_image_of_continuousOn {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ}
    {h : E} {t : ℝ} (hcont : ContinuousOn (fun s ↦ g (Φ s t h)) (Set.Icc t T)) :
    BddAbove ((fun s ↦ g (Φ s t h) - c * (s - t)) '' Set.Icc t T) := by
  have hsub : ContinuousOn (fun s ↦ g (Φ s t h) - c * (s - t)) (Set.Icc t T) :=
    hcont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  exact (isCompact_Icc.image_of_continuousOn hsub).bddAbove

end ValueDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma continuousOn_comp_flow {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g) {t : ℝ} (ht0 : 0 ≤ t) (h : E) :
    ContinuousOn (fun s ↦ g (Φ s t h)) (Set.Icc t T) :=
  hg.continuousOn.comp (continuousOn_flow hFlow ht0 h) (Set.mapsTo_image _ _)

/-- Terminal boundary condition: at depth `T ≥ 0`, `contValueFn Φ g c T h T = g h`. -/
theorem contValueFn_terminal {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hT : 0 ≤ T) (h : E) :
    contValueFn Φ g c T h T = g h := by
  rw [contValueFn_def, Set.Icc_self, Set.image_singleton]
  rw [(isODEFlowOn_iff.mp hFlow).1 T hT le_rfl h, sub_self, mul_zero, sub_zero]
  exact csSup_singleton (g h)

private lemma le_contValueFn_of_continuousOn {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ}
    {c T : ℝ} (hFlow : IsODEFlowOn f Φ T) {h : E} {t : ℝ}
    (hcont : ContinuousOn (fun s ↦ g (Φ s t h)) (Set.Icc t T))
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    g h ≤ contValueFn Φ g c T h t := by
  rw [contValueFn_def]
  have hmem : g h ∈ (fun s ↦ g (Φ s t h) - c * (s - t)) '' Set.Icc t T := by
    refine ⟨t, ⟨le_rfl, htT⟩, ?_⟩
    dsimp only
    rw [(isODEFlowOn_iff.mp hFlow).1 t ht0 htT h, sub_self, mul_zero, sub_zero]
  exact le_csSup (bddAbove_payoff_image_of_continuousOn hcont) hmem

/-- Obstacle domination: for `0 ≤ t ≤ T` and continuous utility `g`, immediate stopping payoff
`g h` is bounded above by the continuation value `contValueFn Φ g c T h t`. -/
theorem le_contValueFn {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g) (h : E) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    g h ≤ contValueFn Φ g c T h t :=
  le_contValueFn_of_continuousOn hFlow (continuousOn_comp_flow hFlow hg ht0 h) ht0 htT

end FlowAndValue

/-! ### Section 2: Continuation Region, Stopping Region, and Free Boundary -/

section Regions

section BasicRegions

variable {E : Type*}

/-- Continuation region `\mathcal{C} \subseteq E \times [0, T]`, consisting of state-depth
pairs `(h, t)` where continuing yields strictly higher value than immediate stopping
(`g h < V h t`). -/
def continuationRegion (V : E → ℝ → ℝ) (g : E → ℝ) (T : ℝ) : Set (E × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ T ∧ g p.1 < V p.1 p.2}

/-- Stopping region `\mathcal{S} \subseteq E \times [0, T]`, consisting of state-depth pairs
`(h, t)` where immediate stopping is optimal (`V h t ≤ g h`). -/
def stoppingRegion (V : E → ℝ → ℝ) (g : E → ℝ) (T : ℝ) : Set (E × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ T ∧ V p.1 p.2 ≤ g p.1}

/-- Definitional unfolding of `continuationRegion`. -/
theorem continuationRegion_def (V : E → ℝ → ℝ) (g : E → ℝ) (T : ℝ) :
    continuationRegion V g T = {p | 0 ≤ p.2 ∧ p.2 ≤ T ∧ g p.1 < V p.1 p.2} := by
  rw [continuationRegion]

/-- Definitional unfolding of `stoppingRegion`. -/
theorem stoppingRegion_def (V : E → ℝ → ℝ) (g : E → ℝ) (T : ℝ) :
    stoppingRegion V g T = {p | 0 ≤ p.2 ∧ p.2 ≤ T ∧ V p.1 p.2 ≤ g p.1} := by
  rw [stoppingRegion]

@[simp, grind =]
theorem mem_continuationRegion_iff {V : E → ℝ → ℝ} {g : E → ℝ} {T : ℝ} {p : E × ℝ} :
    p ∈ continuationRegion V g T ↔ 0 ≤ p.2 ∧ p.2 ≤ T ∧ g p.1 < V p.1 p.2 := by
  rw [continuationRegion_def]
  rfl

@[simp, grind =]
theorem mem_stoppingRegion_iff {V : E → ℝ → ℝ} {g : E → ℝ} {T : ℝ} {p : E × ℝ} :
    p ∈ stoppingRegion V g T ↔ 0 ≤ p.2 ∧ p.2 ≤ T ∧ V p.1 p.2 ≤ g p.1 := by
  rw [stoppingRegion_def]
  rfl

/-- The continuation and stopping regions partition `E \times [0, T]`: their union is
`Set.univ ×ˢ Set.Icc 0 T`. -/
theorem continuationRegion_union_stoppingRegion (V : E → ℝ → ℝ) (g : E → ℝ) (T : ℝ) :
    continuationRegion V g T ∪ stoppingRegion V g T = (Set.univ : Set E) ×ˢ Set.Icc 0 T := by
  ext p
  simp only [Set.mem_union, mem_continuationRegion_iff, mem_stoppingRegion_iff, Set.mem_prod,
    Set.mem_univ, Set.mem_Icc, true_and]
  constructor
  · rintro (⟨h0, hT, _⟩ | ⟨h0, hT, _⟩) <;> exact ⟨h0, hT⟩
  · rintro ⟨h0, hT⟩
    rcases lt_or_ge (g p.1) (V p.1 p.2) with hlt | hle
    · exact Or.inl ⟨h0, hT, hlt⟩
    · exact Or.inr ⟨h0, hT, hle⟩

/-- The continuation and stopping regions are disjoint. -/
theorem disjoint_continuationRegion_stoppingRegion (V : E → ℝ → ℝ) (g : E → ℝ) (T : ℝ) :
    Disjoint (continuationRegion V g T) (stoppingRegion V g T) := by
  rw [Set.disjoint_left]
  intro p hpC hpS
  rw [mem_continuationRegion_iff] at hpC
  rw [mem_stoppingRegion_iff] at hpS
  exact not_le_of_gt hpC.2.2 hpS.2.2

end BasicRegions

variable {E : Type*} [TopologicalSpace E]

/-- Free boundary `\partial\mathcal{C}` separating the continuation and stopping regions. -/
def freeBoundary (V : E → ℝ → ℝ) (g : E → ℝ) (T : ℝ) : Set (E × ℝ) :=
  frontier (continuationRegion V g T)

/-- Definitional unfolding of `freeBoundary`. -/
theorem freeBoundary_def (V : E → ℝ → ℝ) (g : E → ℝ) (T : ℝ) :
    freeBoundary V g T = frontier (continuationRegion V g T) := by
  rw [freeBoundary]

@[simp, grind =]
theorem mem_freeBoundary_iff {V : E → ℝ → ℝ} {g : E → ℝ} {T : ℝ} {p : E × ℝ} :
    p ∈ freeBoundary V g T ↔
      p ∈ closure (continuationRegion V g T) ∧ p ∉ interior (continuationRegion V g T) := by
  rw [freeBoundary_def, frontier]
  rfl

/-- On the interior depth strip `E \times (0, T)`, any point `p` on the free boundary
`\partial\mathcal{C}` satisfies `V p.1 p.2 = g p.1` whenever `V` and `g` are continuous. -/
theorem eq_on_freeBoundary {V : E → ℝ → ℝ} {g : E → ℝ} {T : ℝ}
    (hV : Continuous (Function.uncurry V)) (hg : Continuous g) {p : E × ℝ}
    (hp : p ∈ freeBoundary V g T) (hp0 : 0 < p.2) (hpT : p.2 < T) :
    V p.1 p.2 = g p.1 := by
  rw [mem_freeBoundary_iff] at hp
  have hclosed : IsClosed {q : E × ℝ | g q.1 ≤ V q.1 q.2} :=
    isClosed_le (hg.comp continuous_fst) hV
  have hle : g p.1 ≤ V p.1 p.2 := by
    have hsub : continuationRegion V g T ⊆ {q : E × ℝ | g q.1 ≤ V q.1 q.2} :=
      fun _ hq ↦ hq.2.2.le
    exact hclosed.closure_subset_iff.mpr hsub hp.1
  have hopen : IsOpen {q : E × ℝ | (0 < q.2 ∧ q.2 < T) ∧ g q.1 < V q.1 q.2} :=
    (isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt (hg.comp continuous_fst) hV)
  have hge : V p.1 p.2 ≤ g p.1 := by
    by_contra! hlt
    have hsub : {q : E × ℝ | (0 < q.2 ∧ q.2 < T) ∧ g q.1 < V q.1 q.2} ⊆
        continuationRegion V g T :=
      fun _ hq ↦ ⟨hq.1.1.le, hq.1.2.le, hq.2⟩
    exact hp.2 (interior_maximal hsub hopen ⟨⟨hp0, hpT⟩, hlt⟩)
  exact le_antisymm hge hle

end Regions

/-- On the stopping region `\mathcal{S}`, `contValueFn Φ g c T h t = g h`. -/
theorem contValueFn_eq_on_stopping {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g) {h : E} {t : ℝ}
    (hS : (h, t) ∈ stoppingRegion (contValueFn Φ g c T) g T) :
    contValueFn Φ g c T h t = g h := by
  rw [mem_stoppingRegion_iff] at hS
  exact le_antisymm hS.2.2 (le_contValueFn hFlow hg h hS.1 hS.2.1)

/-! ### Section 3: Dynamic Programming Principle and Flow Properties -/

section DynamicProgramming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sSup_image_sub_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) (a : ℝ) :
    sSup ((fun y ↦ y - a) '' S) = sSup S - a := by
  have hbdd' : BddAbove ((fun y ↦ y - a) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M - a, fun z ⟨y, hy, hz⟩ ↦ hz ▸ sub_le_sub_right (hM hy) a⟩
  apply le_antisymm
  · refine csSup_le (hne.image _) fun z ⟨y, hy, hz⟩ ↦ ?_
    rw [← hz]
    exact sub_le_sub_right (le_csSup hbdd hy) a
  · rw [sub_le_iff_le_add]
    refine csSup_le hne fun y hy ↦ ?_
    rw [← sub_le_iff_le_add]
    exact le_csSup hbdd' ⟨y, hy, rfl⟩

/-- **Dynamic Programming Principle**: for `0 ≤ t ≤ r ≤ T`, the continuous-depth value
`contValueFn Φ g c T h t` equals the maximum of the optimal stopping payoff on `[t, r]` and
the discounted continuation value `contValueFn Φ g c T (Φ r t h) r - c * (r - t)`. -/
theorem contValueFn_dpp {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g) (h : E) {t r : ℝ}
    (ht0 : 0 ≤ t) (htr : t ≤ r) (hrT : r ≤ T) :
    contValueFn Φ g c T h t =
      max (sSup ((fun s ↦ g (Φ s t h) - c * (s - t)) '' Set.Icc t r))
        (contValueFn Φ g c T (Φ r t h) r - c * (r - t)) := by
  let F : ℝ → ℝ := fun s ↦ g (Φ s t h) - c * (s - t)
  let G : ℝ → ℝ := fun s ↦ g (Φ s r (Φ r t h)) - c * (s - r)
  have hr0 : 0 ≤ r := ht0.trans htr
  have hcont_tT : ContinuousOn (fun s ↦ g (Φ s t h)) (Set.Icc t T) :=
    continuousOn_comp_flow hFlow hg ht0 h
  have hcont_tr : ContinuousOn (fun s ↦ g (Φ s t h)) (Set.Icc t r) :=
    hcont_tT.mono (Set.Icc_subset_Icc_right hrT)
  have hcont_rT : ContinuousOn (fun s ↦ g (Φ s r (Φ r t h))) (Set.Icc r T) :=
    continuousOn_comp_flow hFlow hg hr0 (Φ r t h)
  have himg_eq : F '' Set.Icc r T = (fun y ↦ y - c * (r - t)) '' (G '' Set.Icc r T) := by
    ext z
    simp only [Set.mem_image, F, G]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨g (Φ s r (Φ r t h)) - c * (s - r), ⟨s, hs, rfl⟩, ?_⟩
      rw [(isODEFlowOn_iff.mp hFlow).2.1 t r s ht0 htr hs.1 hs.2 h]
      ring
    · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      rw [(isODEFlowOn_iff.mp hFlow).2.1 t r s ht0 htr hs.1 hs.2 h]
      ring
  have hne_tr : (F '' Set.Icc t r).Nonempty := (Set.nonempty_Icc.mpr htr).image F
  have hne_G : (G '' Set.Icc r T).Nonempty := (Set.nonempty_Icc.mpr hrT).image G
  have hne_rT : (F '' Set.Icc r T).Nonempty := by rw [himg_eq]; exact hne_G.image _
  have hbdd_tr : BddAbove (F '' Set.Icc t r) :=
    bddAbove_payoff_image_of_continuousOn hcont_tr
  have hbdd_G : BddAbove (G '' Set.Icc r T) :=
    bddAbove_payoff_image_of_continuousOn hcont_rT
  have hbdd_rT : BddAbove (F '' Set.Icc r T) :=
    (bddAbove_payoff_image_of_continuousOn hcont_tT).mono
      (Set.image_mono (Set.Icc_subset_Icc_left htr))
  rw [contValueFn_def, ← Set.Icc_union_Icc_eq_Icc htr hrT, Set.image_union,
    csSup_union hbdd_tr hne_tr hbdd_rT hne_rT]
  congr 1
  rw [himg_eq, sSup_image_sub_const hne_G hbdd_G (c * (r - t)), contValueFn_def]

private lemma contValueFn_le_along_flow_of_continuousOn {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E}
    {g : E → ℝ} {c T : ℝ} (hFlow : IsODEFlowOn f Φ T) {h : E} {t r : ℝ}
    (hcont : ContinuousOn (fun s ↦ g (Φ s t h)) (Set.Icc t T))
    (ht0 : 0 ≤ t) (htr : t ≤ r) (hrT : r ≤ T) :
    contValueFn Φ g c T (Φ r t h) r - c * (r - t) ≤ contValueFn Φ g c T h t := by
  let F : ℝ → ℝ := fun s ↦ g (Φ s t h) - c * (s - t)
  let G : ℝ → ℝ := fun s ↦ g (Φ s r (Φ r t h)) - c * (s - r)
  have hcont_G : ContinuousOn (fun s ↦ g (Φ s r (Φ r t h))) (Set.Icc r T) := by
    refine (hcont.mono (Set.Icc_subset_Icc_left htr : Set.Icc r T ⊆ Set.Icc t T)).congr
      fun s hs ↦ ?_
    rw [(isODEFlowOn_iff.mp hFlow).2.1 t r s ht0 htr hs.1 hs.2 h]
  have hne_G : (G '' Set.Icc r T).Nonempty := (Set.nonempty_Icc.mpr hrT).image G
  have hbdd_F : BddAbove (F '' Set.Icc t T) := bddAbove_payoff_image_of_continuousOn hcont
  rw [contValueFn_def, contValueFn_def, sub_le_iff_le_add]
  refine csSup_le hne_G fun y ⟨s, hs, hy⟩ ↦ ?_
  rw [← hy, ← sub_le_iff_le_add]
  have hmem : G s - c * (r - t) ∈ F '' Set.Icc t T := by
    refine ⟨s, ⟨htr.trans hs.1, hs.2⟩, ?_⟩
    simp only [F, G, (isODEFlowOn_iff.mp hFlow).2.1 t r s ht0 htr hs.1 hs.2 h]
    ring
  exact le_csSup hbdd_F hmem

/-- Supermartingale inequality along the ODE flow: for `0 ≤ t ≤ r ≤ T` and continuous `g`,
`contValueFn Φ g c T (Φ r t h) r - c * (r - t) ≤ contValueFn Φ g c T h t`. -/
theorem contValueFn_le_along_flow {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g) (h : E) {t r : ℝ}
    (ht0 : 0 ≤ t) (htr : t ≤ r) (hrT : r ≤ T) :
    contValueFn Φ g c T (Φ r t h) r - c * (r - t) ≤ contValueFn Φ g c T h t :=
  contValueFn_le_along_flow_of_continuousOn hFlow
    (continuousOn_comp_flow hFlow hg ht0 h) ht0 htr hrT

private lemma contValueFn_eq_along_flow_of_continuationOn {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E}
    {g : E → ℝ} {c T : ℝ} (hFlow : IsODEFlowOn f Φ T) {h : E} {t : ℝ}
    (hcont : ContinuousOn (fun s ↦ g (Φ s t h)) (Set.Icc t T))
    (hC : (h, t) ∈ continuationRegion (contValueFn Φ g c T) g T) (htT : t < T) :
    ∃ s₀ ∈ Set.Ioc t T, ∀ r ∈ Set.Icc t s₀,
      contValueFn Φ g c T (Φ r t h) r - c * (r - t) = contValueFn Φ g c T h t := by
  rw [mem_continuationRegion_iff] at hC
  rcases hC with ⟨ht0, _, hlt⟩
  let P : ℝ → ℝ := fun s ↦ g (Φ s t h) - c * (s - t)
  have hP_cont : ContinuousOn P (Set.Icc t T) :=
    hcont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr htT.le) hP_cont
  have hV_eq : contValueFn Φ g c T h t = P s₀ := by
    rw [contValueFn_def]
    refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr htT.le).image P) ?_)
      (le_csSup (bddAbove_payoff_image_of_continuousOn hcont) ⟨s₀, hs₀_mem, rfl⟩)
    rintro y ⟨s, hs, rfl⟩
    exact hs₀_max hs
  have hs₀_ne : s₀ ≠ t := by
    intro hs₀_eq
    rw [hs₀_eq] at hV_eq
    have hPt : P t = g h := by
      simp [P, (isODEFlowOn_iff.mp hFlow).1 t ht0 htT.le h]
    linarith
  have hs₀_Ioc : s₀ ∈ Set.Ioc t T := ⟨lt_of_le_of_ne hs₀_mem.1 hs₀_ne.symm, hs₀_mem.2⟩
  refine ⟨s₀, hs₀_Ioc, fun r hr ↦ ?_⟩
  have hrT : r ≤ T := hr.2.trans hs₀_mem.2
  refine le_antisymm (contValueFn_le_along_flow_of_continuousOn hFlow hcont ht0 hr.1 hrT) ?_
  have hcont_r : ContinuousOn (fun s ↦ g (Φ s r (Φ r t h))) (Set.Icc r T) := by
    refine (hcont.mono (Set.Icc_subset_Icc_left hr.1 : Set.Icc r T ⊆ Set.Icc t T)).congr
      fun s hs ↦ ?_
    rw [(isODEFlowOn_iff.mp hFlow).2.1 t r s ht0 hr.1 hs.1 hs.2 h]
  have hbdd_r : BddAbove ((fun s ↦ g (Φ s r (Φ r t h)) - c * (s - r)) '' Set.Icc r T) :=
    bddAbove_payoff_image_of_continuousOn hcont_r
  have hmem_s₀ : g (Φ s₀ r (Φ r t h)) - c * (s₀ - r) ∈
      (fun s ↦ g (Φ s r (Φ r t h)) - c * (s - r)) '' Set.Icc r T :=
    ⟨s₀, ⟨hr.2, hs₀_mem.2⟩, rfl⟩
  have hle_s₀ : g (Φ s₀ r (Φ r t h)) - c * (s₀ - r) ≤ contValueFn Φ g c T (Φ r t h) r := by
    rw [contValueFn_def]
    exact le_csSup hbdd_r hmem_s₀
  have hP_eq : P s₀ = g (Φ s₀ r (Φ r t h)) - c * (s₀ - r) - c * (r - t) := by
    simp only [P, (isODEFlowOn_iff.mp hFlow).2.1 t r s₀ ht0 hr.1 hr.2 hs₀_mem.2 h]
    ring
  linarith

/-- Martingale optimality along the ODE flow in the continuation region: if `(h, t) ∈ \mathcal{C}`
with `t < T` and `s ↦ g (Φ s t h)` is continuous, there exists `s₀ ∈ (t, T]` such that
`contValueFn Φ g c T (Φ r t h) r - c * (r - t) = contValueFn Φ g c T h t` for all `r ∈ [t, s₀]`. -/
theorem contValueFn_eq_along_flow_of_continuation {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E}
    {g : E → ℝ} {c T : ℝ} (hFlow : IsODEFlowOn f Φ T)
    {h : E} {t : ℝ} (hcont : Continuous (fun s ↦ g (Φ s t h)))
    (hC : (h, t) ∈ continuationRegion (contValueFn Φ g c T) g T) (htT : t < T) :
    ∃ s₀ ∈ Set.Ioc t T, ∀ r ∈ Set.Icc t s₀,
      contValueFn Φ g c T (Φ r t h) r - c * (r - t) = contValueFn Φ g c T h t :=
  contValueFn_eq_along_flow_of_continuationOn hFlow hcont.continuousOn hC htT

private lemma tendsto_flow_nhdsWithin_Ioo {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (t₀ : ℝ) (h₀ : E) (ht₀ : t₀ ∈ Set.Ioo 0 T) :
    Tendsto (fun r ↦ (r, Φ r t₀ h₀)) (𝓝[Set.Ioo t₀ T] t₀)
      (𝓝[(Set.Ioo 0 T) ×ˢ (Set.univ : Set E)] (t₀, h₀)) := by
  have hΦ_cont : ContinuousWithinAt (fun r ↦ Φ r t₀ h₀) (Set.Icc t₀ T) t₀ :=
    continuousOn_flow hFlow ht₀.1.le h₀ t₀ ⟨le_rfl, ht₀.2.le⟩
  have hΦ_tend : Tendsto (fun r ↦ Φ r t₀ h₀) (𝓝[Set.Ioo t₀ T] t₀) (𝓝 h₀) := by
    have hle : 𝓝[Set.Ioo t₀ T] t₀ ≤ 𝓝[Set.Icc t₀ T] t₀ :=
      nhdsWithin_mono t₀ Set.Ioo_subset_Icc_self
    have heq : Φ t₀ t₀ h₀ = h₀ := (isODEFlowOn_iff.mp hFlow).1 t₀ ht₀.1.le ht₀.2.le h₀
    have h1 := hΦ_cont.tendsto.mono_left hle
    rwa [heq] at h1
  have hid_tend : Tendsto (fun r : ℝ ↦ r) (𝓝[Set.Ioo t₀ T] t₀) (𝓝 t₀) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  rw [tendsto_nhdsWithin_iff]
  refine ⟨hid_tend.prodMk_nhds hΦ_tend, eventually_nhdsWithin_of_forall fun r hr ↦ ?_⟩
  exact ⟨⟨ht₀.1.trans hr.1, hr.2⟩, trivial⟩

end DynamicProgramming

/-! ### Section 4: Classical HJB Variational Inequality -/

section ClassicalHJB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma tendsto_slope_Ioo_of_hasDerivWithinAt {F : ℝ → ℝ} {F' t T : ℝ}
    (hF : HasDerivWithinAt F F' (Set.Icc t T) t) :
    Tendsto (slope F t) (𝓝[Set.Ioo t T] t) (𝓝 F') := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hF
  rw [Set.Icc_sdiff_left] at h1
  exact h1.mono_left (nhdsWithin_mono t Set.Ioo_subset_Ioc_self)

private lemma neBot_nhdsWithin_Ioo {t T : ℝ} (htT : t < T) :
    (𝓝[Set.Ioo t T] t).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo htT.ne]; exact ⟨le_rfl, htT.le⟩)

private lemma hasDerivWithinAt_value_comp_flow {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) {V : E → ℝ → ℝ} {h : E} {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hV : DifferentiableAt ℝ (Function.uncurry V) (h, t)) :
    HasDerivWithinAt (fun r ↦ V (Φ r t h) r)
      (deriv (fun s ↦ V h s) t + ⟪gradient (fun x ↦ V x t) h, f h t⟫_ℝ)
      (Set.Icc t T) t := by
  have hΦt : Φ t t h = h := (isODEFlowOn_iff.mp hFlow).1 t ht0 htT h
  have hode : HasDerivWithinAt (fun r ↦ Φ r t h) (f h t) (Set.Icc t T) t := by
    have hraw := (isODEFlowOn_iff.mp hFlow).2.2 t t ht0 le_rfl htT h
    rwa [hΦt] at hraw
  have hγ : HasDerivWithinAt (fun r : ℝ ↦ (Φ r t h, r)) (f h t, (1 : ℝ)) (Set.Icc t T) t :=
    hode.prodMk (hasDerivAt_id t).hasDerivWithinAt
  have hVf : HasFDerivAt (Function.uncurry V)
      (fderiv ℝ (Function.uncurry V) (h, t)) (Φ t t h, t) := by
    rw [hΦt]
    exact hV.hasFDerivAt
  have hcomp : HasDerivWithinAt (fun r ↦ V (Φ r t h) r)
      (fderiv ℝ (Function.uncurry V) (h, t) (f h t, (1 : ℝ))) (Set.Icc t T) t := by
    simpa [Function.comp_def] using
      hVf.comp_hasDerivWithinAt (f := fun r : ℝ ↦ (Φ r t h, r)) t hγ
  have hline_t : HasDerivAt (fun s : ℝ ↦ (h, s)) ((0 : E), (1 : ℝ)) t :=
    (hasDerivAt_const t h).prodMk (hasDerivAt_id t)
  have hVt : HasDerivAt (fun s ↦ V h s)
      (fderiv ℝ (Function.uncurry V) (h, t) ((0 : E), (1 : ℝ))) t := by
    simpa [Function.comp_def] using hV.hasFDerivAt.comp_hasDerivAt t hline_t
  have hd_eq : deriv (fun s ↦ V h s) t =
      fderiv ℝ (Function.uncurry V) (h, t) ((0 : E), (1 : ℝ)) := hVt.deriv
  have hline_x : HasFDerivAt (fun x : E ↦ (x, t)) (ContinuousLinearMap.inl ℝ E ℝ) h :=
    (hasFDerivAt_id h).prodMk (hasFDerivAt_const t h)
  have hVx : HasFDerivAt (fun x ↦ V x t)
      ((fderiv ℝ (Function.uncurry V) (h, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) h := by
    simpa [Function.comp_def] using hV.hasFDerivAt.comp h hline_x
  have hg_eq : ⟪gradient (fun x ↦ V x t) h, f h t⟫_ℝ =
      fderiv ℝ (Function.uncurry V) (h, t) (f h t, (0 : ℝ)) := by
    rw [gradient, hVx.fderiv, InnerProductSpace.toDual_symm_apply]
    rfl
  have hsum : fderiv ℝ (Function.uncurry V) (h, t) (f h t, (1 : ℝ)) =
      deriv (fun s ↦ V h s) t + ⟪gradient (fun x ↦ V x t) h, f h t⟫_ℝ := by
    rw [hd_eq, hg_eq, add_comm, ← map_add]
    congr 1
    ext <;> simp
  rwa [hsum] at hcomp

/-- Classical HJB differential inequality at any differentiability point `(h, t)` with `0 ≤ t < T`:
`\partial_t V(h, t) + \langle \nabla_h V(h, t), f(h, t) \rangle - c \le 0`. -/
theorem hjb_ineq_of_differentiable {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g) (h : E) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t < T)
    (hV : DifferentiableAt ℝ (Function.uncurry (contValueFn Φ g c T)) (h, t)) :
    deriv (fun s ↦ contValueFn Φ g c T h s) t +
      ⟪gradient (fun x ↦ contValueFn Φ g c T x t) h, f h t⟫_ℝ - c ≤ 0 := by
  let V := contValueFn Φ g c T
  have hΦt : Φ t t h = h := (isODEFlowOn_iff.mp hFlow).1 t ht0 htT.le h
  have hderiv := hasDerivWithinAt_value_comp_flow hFlow ht0 htT.le hV
  have hslope := tendsto_slope_Ioo_of_hasDerivWithinAt hderiv
  have hne : (𝓝[Set.Ioo t T] t).NeBot := neBot_nhdsWithin_Ioo htT
  have hev : ∀ᶠ r in 𝓝[Set.Ioo t T] t, slope (fun r ↦ V (Φ r t h) r) t r ≤ c := by
    refine eventually_nhdsWithin_of_forall fun r hr ↦ ?_
    have hpos : 0 < r - t := sub_pos.mpr hr.1
    have hle : V (Φ r t h) r - c * (r - t) ≤ V h t :=
      contValueFn_le_along_flow hFlow hg h ht0 hr.1.le hr.2.le
    rw [slope_def_field, hΦt, div_le_iff₀ hpos]
    linarith
  have hle_c := le_of_tendsto hslope hev
  linarith

/-- Classical HJB partial differential equation on the continuation region `\mathcal{C}`:
at any differentiability point `(h, t) \in \mathcal{C}` with `t < T`,
`-\partial_t V(h, t) = \langle \nabla_h V(h, t), f(h, t) \rangle - c`. -/
theorem hjb_eq_on_continuation {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g) {h : E} {t : ℝ}
    (hC : (h, t) ∈ continuationRegion (contValueFn Φ g c T) g T) (htT : t < T)
    (hV : DifferentiableAt ℝ (Function.uncurry (contValueFn Φ g c T)) (h, t)) :
    -deriv (fun s ↦ contValueFn Φ g c T h s) t =
      ⟪gradient (fun x ↦ contValueFn Φ g c T x t) h, f h t⟫_ℝ - c := by
  let V := contValueFn Φ g c T
  have ht0 : 0 ≤ t := (mem_continuationRegion_iff.mp hC).1
  have hΦt : Φ t t h = h := (isODEFlowOn_iff.mp hFlow).1 t ht0 htT.le h
  have hcont : ContinuousOn (fun s ↦ g (Φ s t h)) (Set.Icc t T) :=
    continuousOn_comp_flow hFlow hg ht0 h
  obtain ⟨s₀, hs₀, heq_seg⟩ := contValueFn_eq_along_flow_of_continuationOn hFlow hcont hC htT
  have hderiv := hasDerivWithinAt_value_comp_flow hFlow ht0 htT.le hV
  have hslope := tendsto_slope_Ioo_of_hasDerivWithinAt hderiv
  have hne : (𝓝[Set.Ioo t T] t).NeBot := neBot_nhdsWithin_Ioo htT
  have hev : ∀ᶠ r in 𝓝[Set.Ioo t T] t, slope (fun r ↦ V (Φ r t h) r) t r = c := by
    have hmem : Set.Ioo t s₀ ∈ 𝓝[Set.Ioo t T] t :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioo t T) (Iio_mem_nhds hs₀.1))
        fun r ⟨hr1, hr2⟩ ↦ ⟨hr1.1, hr2⟩
    refine Filter.mem_of_superset hmem fun r hr ↦ ?_
    have hpos : 0 < r - t := sub_pos.mpr hr.1
    have hVr : V (Φ r t h) r - c * (r - t) = V h t := heq_seg r ⟨hr.1.le, hr.2.le⟩
    change slope (fun r ↦ V (Φ r t h) r) t r = c
    rw [slope_def_field, hΦt, div_eq_iff hpos.ne']
    linarith
  have heq_c : deriv (fun s ↦ V h s) t + ⟪gradient (fun x ↦ V x t) h, f h t⟫_ℝ = c :=
    tendsto_nhds_unique hslope (tendsto_const_nhds.congr' (hev.mono fun _ hx ↦ hx.symm))
  linarith

/-- Classical HJB variational inequality: at any differentiability point `(h, t)` with `0 ≤ t < T`,
$$\max\left(\frac{\partial V}{\partial t}(h, t) + \langle \nabla_h V(h, t), f(h, t) \rangle - c,
  \quad g(h) - V(h, t)\right) = 0.$$ -/
theorem hjb_variational_inequality_classical {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ}
    {c T : ℝ} (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g) (h : E) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t < T)
    (hV : DifferentiableAt ℝ (Function.uncurry (contValueFn Φ g c T)) (h, t)) :
    max (deriv (fun s ↦ contValueFn Φ g c T h s) t +
      ⟪gradient (fun x ↦ contValueFn Φ g c T x t) h, f h t⟫_ℝ - c)
      (g h - contValueFn Φ g c T h t) = 0 := by
  let V := contValueFn Φ g c T
  have hineq := hjb_ineq_of_differentiable hFlow hg h ht0 htT hV
  have hobs : g h - V h t ≤ 0 := sub_nonpos.mpr (le_contValueFn hFlow hg h ht0 htT.le)
  refine le_antisymm (max_le hineq hobs) ?_
  rcases lt_or_ge (g h) (V h t) with hlt | hle
  · have hC : (h, t) ∈ continuationRegion V g T := ⟨ht0, htT.le, hlt⟩
    have heq := hjb_eq_on_continuation hFlow hg hC htT hV
    exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (sub_nonneg.mpr hle)

end ClassicalHJB

/-! ### Section 5: Viscosity Subsolution and Supersolution Characterization -/

section ViscosityHJB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Viscosity subsolution of the HJB variational inequality on `I ×ˢ Ω`: whenever a `C^1` test
function `φ` touches `(t, x) ↦ V x t` from above at `(t₀, h₀)` relative to `I ×ˢ Ω`
(`TauCeti.PDE.TouchesEvoFromAboveOn`),
$$0 \le \max\left(\frac{\partial \varphi}{\partial t}(t_0, h_0)
  + \langle \nabla_h \varphi(t_0, h_0), f(h_0, t_0) \rangle - c,
  \quad g(h_0) - V(h_0, t_0)\right).$$ -/
def IsHJBVariationalSubsolutionOn (f : E → ℝ → E) (g : E → ℝ) (c : ℝ)
    (I : Set ℝ) (Ω : Set E) (V : E → ℝ → ℝ) : Prop :=
  ∀ t₀ h₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, h₀) →
    TauCeti.PDE.TouchesEvoFromAboveOn I Ω (fun t x ↦ V x t) φ t₀ h₀ →
    0 ≤ max (deriv (fun s ↦ φ s h₀) t₀ +
      ⟪gradient (φ t₀) h₀, f h₀ t₀⟫_ℝ - c) (g h₀ - V h₀ t₀)

/-- Viscosity supersolution of the HJB variational inequality on `I ×ˢ Ω`: whenever a `C^1` test
function `φ` touches `(t, x) ↦ V x t` from below at `(t₀, h₀)` relative to `I ×ˢ Ω`
(`TauCeti.PDE.TouchesEvoFromBelowOn`),
$$\max\left(\frac{\partial \varphi}{\partial t}(t_0, h_0)
  + \langle \nabla_h \varphi(t_0, h_0), f(h_0, t_0) \rangle - c,
  \quad g(h_0) - V(h_0, t_0)\right) \le 0.$$ -/
def IsHJBVariationalSupersolutionOn (f : E → ℝ → E) (g : E → ℝ) (c : ℝ)
    (I : Set ℝ) (Ω : Set E) (V : E → ℝ → ℝ) : Prop :=
  ∀ t₀ h₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, h₀) →
    TauCeti.PDE.TouchesEvoFromBelowOn I Ω (fun t x ↦ V x t) φ t₀ h₀ →
    max (deriv (fun s ↦ φ s h₀) t₀ +
      ⟪gradient (φ t₀) h₀, f h₀ t₀⟫_ℝ - c) (g h₀ - V h₀ t₀) ≤ 0

/-- Viscosity solution of the HJB variational inequality on `I ×ˢ Ω`. -/
def IsHJBVariationalSolutionOn (f : E → ℝ → E) (g : E → ℝ) (c : ℝ)
    (I : Set ℝ) (Ω : Set E) (V : E → ℝ → ℝ) : Prop :=
  IsHJBVariationalSubsolutionOn f g c I Ω V ∧
    IsHJBVariationalSupersolutionOn f g c I Ω V

/-- Definitional unfolding of `IsHJBVariationalSubsolutionOn`. -/
theorem isHJBVariationalSubsolutionOn_def (f : E → ℝ → E) (g : E → ℝ) (c : ℝ)
    (I : Set ℝ) (Ω : Set E) (V : E → ℝ → ℝ) :
    IsHJBVariationalSubsolutionOn f g c I Ω V =
      (∀ t₀ h₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, h₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn I Ω (fun t x ↦ V x t) φ t₀ h₀ →
        0 ≤ max (deriv (fun s ↦ φ s h₀) t₀ +
          ⟪gradient (φ t₀) h₀, f h₀ t₀⟫_ℝ - c) (g h₀ - V h₀ t₀)) := by
  rw [IsHJBVariationalSubsolutionOn]

/-- Definitional unfolding of `IsHJBVariationalSupersolutionOn`. -/
theorem isHJBVariationalSupersolutionOn_def (f : E → ℝ → E) (g : E → ℝ) (c : ℝ)
    (I : Set ℝ) (Ω : Set E) (V : E → ℝ → ℝ) :
    IsHJBVariationalSupersolutionOn f g c I Ω V =
      (∀ t₀ h₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, h₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I Ω (fun t x ↦ V x t) φ t₀ h₀ →
        max (deriv (fun s ↦ φ s h₀) t₀ +
          ⟪gradient (φ t₀) h₀, f h₀ t₀⟫_ℝ - c) (g h₀ - V h₀ t₀) ≤ 0) := by
  rw [IsHJBVariationalSupersolutionOn]

/-- Definitional unfolding of `IsHJBVariationalSolutionOn`. -/
theorem isHJBVariationalSolutionOn_def (f : E → ℝ → E) (g : E → ℝ) (c : ℝ)
    (I : Set ℝ) (Ω : Set E) (V : E → ℝ → ℝ) :
    IsHJBVariationalSolutionOn f g c I Ω V =
      (IsHJBVariationalSubsolutionOn f g c I Ω V ∧
        IsHJBVariationalSupersolutionOn f g c I Ω V) := by
  rw [IsHJBVariationalSolutionOn]

@[simp, grind =]
theorem isHJBVariationalSubsolutionOn_iff {f : E → ℝ → E} {g : E → ℝ} {c : ℝ}
    {I : Set ℝ} {Ω : Set E} {V : E → ℝ → ℝ} :
    IsHJBVariationalSubsolutionOn f g c I Ω V ↔
      ∀ t₀ h₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, h₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn I Ω (fun t x ↦ V x t) φ t₀ h₀ →
        0 ≤ max (deriv (fun s ↦ φ s h₀) t₀ +
          ⟪gradient (φ t₀) h₀, f h₀ t₀⟫_ℝ - c) (g h₀ - V h₀ t₀) := by
  rw [isHJBVariationalSubsolutionOn_def]

@[simp, grind =]
theorem isHJBVariationalSupersolutionOn_iff {f : E → ℝ → E} {g : E → ℝ} {c : ℝ}
    {I : Set ℝ} {Ω : Set E} {V : E → ℝ → ℝ} :
    IsHJBVariationalSupersolutionOn f g c I Ω V ↔
      ∀ t₀ h₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, h₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I Ω (fun t x ↦ V x t) φ t₀ h₀ →
        max (deriv (fun s ↦ φ s h₀) t₀ +
          ⟪gradient (φ t₀) h₀, f h₀ t₀⟫_ℝ - c) (g h₀ - V h₀ t₀) ≤ 0 := by
  rw [isHJBVariationalSupersolutionOn_def]

@[simp, grind =]
theorem isHJBVariationalSolutionOn_iff {f : E → ℝ → E} {g : E → ℝ} {c : ℝ}
    {I : Set ℝ} {Ω : Set E} {V : E → ℝ → ℝ} :
    IsHJBVariationalSolutionOn f g c I Ω V ↔
      IsHJBVariationalSubsolutionOn f g c I Ω V ∧
        IsHJBVariationalSupersolutionOn f g c I Ω V := by
  rw [isHJBVariationalSolutionOn_def]

private lemma hasDerivWithinAt_test_comp_flow {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) {φ : ℝ → E → ℝ} {t₀ : ℝ} {h₀ : E}
    (ht0 : 0 ≤ t₀) (htT : t₀ ≤ T)
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, h₀)) :
    HasDerivWithinAt (fun r ↦ φ r (Φ r t₀ h₀))
      (deriv (fun s ↦ φ s h₀) t₀ + ⟪gradient (φ t₀) h₀, f h₀ t₀⟫_ℝ)
      (Set.Icc t₀ T) t₀ := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, h₀) :=
    hφ.differentiableAt one_ne_zero
  have hΦt : Φ t₀ t₀ h₀ = h₀ := (isODEFlowOn_iff.mp hFlow).1 t₀ ht0 htT h₀
  have hode : HasDerivWithinAt (fun r ↦ Φ r t₀ h₀) (f h₀ t₀) (Set.Icc t₀ T) t₀ := by
    have hraw := (isODEFlowOn_iff.mp hFlow).2.2 t₀ t₀ ht0 le_rfl htT h₀
    rwa [hΦt] at hraw
  have hγ : HasDerivWithinAt (fun r : ℝ ↦ (r, Φ r t₀ h₀)) ((1 : ℝ), f h₀ t₀)
      (Set.Icc t₀ T) t₀ :=
    (hasDerivAt_id t₀).hasDerivWithinAt.prodMk hode
  have hφ_at : HasFDerivAt (Function.uncurry φ)
      (fderiv ℝ (Function.uncurry φ) (t₀, h₀)) (t₀, Φ t₀ t₀ h₀) := by
    rw [hΦt]
    exact hdiff.hasFDerivAt
  have hcomp : HasDerivWithinAt (fun r ↦ φ r (Φ r t₀ h₀))
      (fderiv ℝ (Function.uncurry φ) (t₀, h₀) ((1 : ℝ), f h₀ t₀)) (Set.Icc t₀ T) t₀ := by
    simpa [Function.comp_def] using
      hφ_at.comp_hasDerivWithinAt (f := fun r : ℝ ↦ (r, Φ r t₀ h₀)) t₀ hγ
  have hline_t : HasDerivAt (fun s : ℝ ↦ (s, h₀)) ((1 : ℝ), (0 : E)) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ h₀)
  have hφt : HasDerivAt (fun s ↦ φ s h₀)
      (fderiv ℝ (Function.uncurry φ) (t₀, h₀) ((1 : ℝ), (0 : E))) t₀ := by
    simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt t₀ hline_t
  have hd_eq : deriv (fun s ↦ φ s h₀) t₀ =
      fderiv ℝ (Function.uncurry φ) (t₀, h₀) ((1 : ℝ), (0 : E)) := hφt.deriv
  have hline_x : HasFDerivAt (fun x : E ↦ (t₀, x)) (ContinuousLinearMap.inr ℝ ℝ E) h₀ :=
    (hasFDerivAt_const t₀ h₀).prodMk (hasFDerivAt_id h₀)
  have hφx : HasFDerivAt (φ t₀)
      ((fderiv ℝ (Function.uncurry φ) (t₀, h₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) h₀ := by
    simpa [Function.comp_def] using hdiff.hasFDerivAt.comp h₀ hline_x
  have hg_eq : ⟪gradient (φ t₀) h₀, f h₀ t₀⟫_ℝ =
      fderiv ℝ (Function.uncurry φ) (t₀, h₀) ((0 : ℝ), f h₀ t₀) := by
    rw [gradient, hφx.fderiv, InnerProductSpace.toDual_symm_apply]
    rfl
  have hsum : fderiv ℝ (Function.uncurry φ) (t₀, h₀) ((1 : ℝ), f h₀ t₀) =
      deriv (fun s ↦ φ s h₀) t₀ + ⟪gradient (φ t₀) h₀, f h₀ t₀⟫_ℝ := by
    rw [hd_eq, hg_eq, add_comm, ← map_add]
    congr 1
    ext <;> simp
  rwa [hsum] at hcomp

/-- Viscosity subsolution property: for any ODE flow `Φ` on `[0, T]` and continuous utility `g`,
`contValueFn Φ g c T` is a viscosity subsolution of the HJB variational inequality on
`(0, T) × E` in the sense of `TauCeti.PDE.TouchesEvoFromAboveOn`. -/
theorem hjb_viscosity_subsolution {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g) :
    IsHJBVariationalSubsolutionOn f g c (Set.Ioo 0 T) Set.univ (contValueFn Φ g c T) := by
  rw [isHJBVariationalSubsolutionOn_iff]
  intro t₀ h₀ φ hφ htouch
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at htouch
  rcases htouch with ⟨ht₀, _, heq, hle⟩
  let V := contValueFn Φ g c T
  rcases le_or_gt (V h₀ t₀) (g h₀) with hstop | hcont_reg
  · exact le_max_of_le_right (sub_nonneg.mpr hstop)
  · have hΦt : Φ t₀ t₀ h₀ = h₀ := (isODEFlowOn_iff.mp hFlow).1 t₀ ht₀.1.le ht₀.2.le h₀
    have hC : (h₀, t₀) ∈ continuationRegion V g T := ⟨ht₀.1.le, ht₀.2.le, hcont_reg⟩
    have hcont : ContinuousOn (fun s ↦ g (Φ s t₀ h₀)) (Set.Icc t₀ T) :=
      continuousOn_comp_flow hFlow hg ht₀.1.le h₀
    obtain ⟨s₀, hs₀, heq_seg⟩ :=
      contValueFn_eq_along_flow_of_continuationOn hFlow hcont hC ht₀.2
    have hderiv := hasDerivWithinAt_test_comp_flow hFlow ht₀.1.le ht₀.2.le hφ
    have hslope := tendsto_slope_Ioo_of_hasDerivWithinAt hderiv
    have htend_flow := tendsto_flow_nhdsWithin_Ioo hFlow t₀ h₀ ht₀
    have htouch_ev : ∀ᶠ r in 𝓝[Set.Ioo t₀ T] t₀, V (Φ r t₀ h₀) r ≤ φ r (Φ r t₀ h₀) :=
      htend_flow.eventually hle
    have hseg_ev : ∀ᶠ r in 𝓝[Set.Ioo t₀ T] t₀,
        V (Φ r t₀ h₀) r = V h₀ t₀ + c * (r - t₀) := by
      have hmem : Set.Ioo t₀ s₀ ∈ 𝓝[Set.Ioo t₀ T] t₀ :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioo t₀ T) (Iio_mem_nhds hs₀.1))
          fun r ⟨hr1, hr2⟩ ↦ ⟨hr1.1, hr2⟩
      refine Filter.mem_of_superset hmem fun r hr ↦ ?_
      change contValueFn Φ g c T (Φ r t₀ h₀) r = contValueFn Φ g c T h₀ t₀ + c * (r - t₀)
      rw [← heq_seg r ⟨hr.1.le, hr.2.le⟩]
      ring
    have hslope_ev : ∀ᶠ r in 𝓝[Set.Ioo t₀ T] t₀,
        c ≤ slope (fun r ↦ φ r (Φ r t₀ h₀)) t₀ r := by
      filter_upwards [htouch_ev, hseg_ev, self_mem_nhdsWithin] with r htr hsr hrIoo
      have hpos : 0 < r - t₀ := sub_pos.mpr hrIoo.1
      rw [slope_def_field, hΦt, le_div_iff₀ hpos]
      change V h₀ t₀ = φ t₀ h₀ at heq
      linarith
    have hne : (𝓝[Set.Ioo t₀ T] t₀).NeBot := neBot_nhdsWithin_Ioo ht₀.2
    have hle_deriv := le_of_tendsto_of_tendsto tendsto_const_nhds hslope hslope_ev
    exact le_max_of_le_left (by linarith)

/-- Viscosity supersolution property: for any ODE flow `Φ` on `[0, T]` and continuous utility
`g`, `contValueFn Φ g c T` is a viscosity supersolution of the HJB variational inequality on
`(0, T) × E` in the sense of `TauCeti.PDE.TouchesEvoFromBelowOn`. -/
theorem hjb_viscosity_supersolution {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g) :
    IsHJBVariationalSupersolutionOn f g c (Set.Ioo 0 T) Set.univ (contValueFn Φ g c T) := by
  rw [isHJBVariationalSupersolutionOn_iff]
  intro t₀ h₀ φ hφ htouch
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at htouch
  rcases htouch with ⟨ht₀, _, heq, hle⟩
  let V := contValueFn Φ g c T
  have hΦt : Φ t₀ t₀ h₀ = h₀ := (isODEFlowOn_iff.mp hFlow).1 t₀ ht₀.1.le ht₀.2.le h₀
  have hobs : g h₀ - V h₀ t₀ ≤ 0 := sub_nonpos.mpr (le_contValueFn hFlow hg h₀ ht₀.1.le ht₀.2.le)
  have hderiv := hasDerivWithinAt_test_comp_flow hFlow ht₀.1.le ht₀.2.le hφ
  have hslope := tendsto_slope_Ioo_of_hasDerivWithinAt hderiv
  have htend_flow := tendsto_flow_nhdsWithin_Ioo hFlow t₀ h₀ ht₀
  have htouch_ev : ∀ᶠ r in 𝓝[Set.Ioo t₀ T] t₀, φ r (Φ r t₀ h₀) ≤ V (Φ r t₀ h₀) r :=
    htend_flow.eventually hle
  have hslope_ev : ∀ᶠ r in 𝓝[Set.Ioo t₀ T] t₀,
      slope (fun r ↦ φ r (Φ r t₀ h₀)) t₀ r ≤ c := by
    filter_upwards [htouch_ev, self_mem_nhdsWithin] with r htr hrIoo
    have hpos : 0 < r - t₀ := sub_pos.mpr hrIoo.1
    have hflow_le : V (Φ r t₀ h₀) r - c * (r - t₀) ≤ V h₀ t₀ :=
      contValueFn_le_along_flow hFlow hg h₀ ht₀.1.le hrIoo.1.le hrIoo.2.le
    rw [slope_def_field, hΦt, div_le_iff₀ hpos]
    change V h₀ t₀ = φ t₀ h₀ at heq
    linarith
  have hne : (𝓝[Set.Ioo t₀ T] t₀).NeBot := neBot_nhdsWithin_Ioo ht₀.2
  have hderiv_le := le_of_tendsto hslope hslope_ev
  exact max_le (by linarith) hobs

/-- Viscosity solution property: `contValueFn Φ g c T` is a viscosity solution of the HJB
variational inequality on `(0, T) × E`. -/
theorem hjb_viscosity_solution {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g) :
    IsHJBVariationalSolutionOn f g c (Set.Ioo 0 T) Set.univ (contValueFn Φ g c T) :=
  ⟨hjb_viscosity_subsolution hFlow hg, hjb_viscosity_supersolution hFlow hg⟩

private lemma deriv_eq_and_gradient_eq_of_touchesEvoFromAboveOn {I : Set ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {h₀ : E} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, h₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, h₀))
    (ht : TauCeti.PDE.TouchesEvoFromAboveOn I Ω u φ t₀ h₀) :
    deriv (fun s ↦ φ s h₀) t₀ = deriv (fun s ↦ u s h₀) t₀ ∧
      gradient (φ t₀) h₀ = gradient (u t₀) h₀ := by
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
  rcases ht with ⟨ht₀, hh₀, _, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (hIΩ.mem_nhds ⟨ht₀, hh₀⟩)] at hle
  have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (t₀, h₀) := hu.differentiableAt one_ne_zero
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, h₀) := hφ.differentiableAt one_ne_zero
  have hline_t : DifferentiableAt ℝ (fun t : ℝ ↦ (t, h₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const h₀)
  have hline_x : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) h₀ :=
    (differentiableAt_const t₀).prodMk differentiableAt_id
  have hut : DifferentiableAt ℝ (fun t ↦ u t h₀) t₀ := by
    simpa [Function.comp_def] using hu_diff.comp t₀ hline_t
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t h₀) t₀ := by
    simpa [Function.comp_def] using hφ_diff.comp t₀ hline_t
  have hux : DifferentiableAt ℝ (u t₀) h₀ := by
    simpa [Function.comp_def] using hu_diff.comp h₀ hline_x
  have hφx : DifferentiableAt ℝ (φ t₀) h₀ := by
    simpa [Function.comp_def] using hφ_diff.comp h₀ hline_x
  have hmax_t : IsLocalMax (fun t ↦ u t h₀ - φ t h₀) t₀ := by
    have hslice : ∀ᶠ t in 𝓝 t₀, u t h₀ ≤ φ t h₀ :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with t ht_le
    linarith
  have hd_eq : deriv (fun t ↦ φ t h₀) t₀ = deriv (fun t ↦ u t h₀) t₀ := by
    have h0 := hmax_t.deriv_eq_zero
    have hsub : deriv (fun t ↦ u t h₀ - φ t h₀) t₀ =
        deriv (fun t ↦ u t h₀) t₀ - deriv (fun t ↦ φ t h₀) t₀ :=
      (hut.hasDerivAt.sub hφt.hasDerivAt).deriv
    linarith
  have hmax_x : IsLocalMax (fun x ↦ u t₀ x - φ t₀ x) h₀ := by
    have hslice : ∀ᶠ x in 𝓝 h₀, u t₀ x ≤ φ t₀ x :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with x hx_le
    linarith
  have hf_eq : fderiv ℝ (φ t₀) h₀ = fderiv ℝ (u t₀) h₀ := by
    have h0 := hmax_x.fderiv_eq_zero
    have hsub : fderiv ℝ (fun x ↦ u t₀ x - φ t₀ x) h₀ =
        fderiv ℝ (u t₀) h₀ - fderiv ℝ (φ t₀) h₀ :=
      fderiv_sub hux hφx
    exact (sub_eq_zero.mp (hsub.symm.trans h0)).symm
  exact ⟨hd_eq, by simp only [gradient, hf_eq]⟩

/-- Classical `C^1` equivalence for the HJB variational inequality: on an open set `I ×ˢ Ω`, a
`C^1` function `V` is a viscosity solution of the HJB variational inequality if and only if
the pointwise variational inequality holds on `I ×ˢ Ω`. -/
theorem isHJBVariationalSolutionOn_iff_classical {f : E → ℝ → E} {g : E → ℝ} {c : ℝ}
    {I : Set ℝ} {Ω : Set E} {V : E → ℝ → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hV : ContDiffOn ℝ 1 (fun q : ℝ × E ↦ V q.2 q.1) (I ×ˢ Ω)) :
    IsHJBVariationalSolutionOn f g c I Ω V ↔
      ∀ t₀ ∈ I, ∀ h₀ ∈ Ω,
        max (deriv (fun s ↦ V h₀ s) t₀ +
          ⟪gradient (fun x ↦ V x t₀) h₀, f h₀ t₀⟫_ℝ - c) (g h₀ - V h₀ t₀) = 0 := by
  let u : ℝ → E → ℝ := fun t x ↦ V x t
  have hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Ω) := hV
  rw [isHJBVariationalSolutionOn_iff, isHJBVariationalSubsolutionOn_iff,
    isHJBVariationalSupersolutionOn_iff]
  constructor
  · rintro ⟨hsub, hsup⟩ t₀ ht₀ h₀ hh₀
    have hu_at : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, h₀) :=
      hu.contDiffAt (hIΩ.mem_nhds ⟨ht₀, hh₀⟩)
    have ha := hsub t₀ h₀ u hu_at
      (TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr ⟨ht₀, hh₀, rfl, .of_forall fun _ ↦ le_rfl⟩)
    have hb := hsup t₀ h₀ u hu_at
      (TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr ⟨ht₀, hh₀, rfl, .of_forall fun _ ↦ le_rfl⟩)
    exact le_antisymm hb ha
  · intro hpt
    refine ⟨fun t₀ h₀ φ hφ htouch ↦ ?_, fun t₀ h₀ φ hφ htouch ↦ ?_⟩
    · have hmem := TauCeti.PDE.touchesEvoFromAboveOn_iff.mp htouch
      have hu_at : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, h₀) :=
        hu.contDiffAt (hIΩ.mem_nhds ⟨hmem.1, hmem.2.1⟩)
      obtain ⟨hd, hg⟩ := deriv_eq_and_gradient_eq_of_touchesEvoFromAboveOn hIΩ hu_at hφ htouch
      rw [hd, hg]
      exact (hpt t₀ hmem.1 h₀ hmem.2.1).ge
    · have hmem := TauCeti.PDE.touchesEvoFromBelowOn_iff.mp htouch
      have hu_at : ContDiffAt ℝ 1 (Function.uncurry (fun t x ↦ -u t x)) (t₀, h₀) := by
        change ContDiffAt ℝ 1 (fun q : ℝ × E ↦ -Function.uncurry u q) (t₀, h₀)
        exact (hu.contDiffAt (hIΩ.mem_nhds ⟨hmem.1, hmem.2.1⟩)).neg
      have hφ_at : ContDiffAt ℝ 1 (Function.uncurry (fun t x ↦ -φ t x)) (t₀, h₀) := by
        change ContDiffAt ℝ 1 (fun q : ℝ × E ↦ -Function.uncurry φ q) (t₀, h₀)
        exact hφ.neg
      obtain ⟨hd, hg⟩ := deriv_eq_and_gradient_eq_of_touchesEvoFromAboveOn hIΩ hu_at hφ_at
        (TauCeti.PDE.touchesEvoFromBelowOn_iff_neg.mp htouch)
      have hd' : deriv (fun s ↦ φ s h₀) t₀ = deriv (fun s ↦ u s h₀) t₀ := by
        have h1 : deriv (fun s ↦ -φ s h₀) t₀ = -deriv (fun s ↦ φ s h₀) t₀ := deriv.neg
        have h2 : deriv (fun s ↦ -u s h₀) t₀ = -deriv (fun s ↦ u s h₀) t₀ := deriv.neg
        linarith
      have hg' : gradient (φ t₀) h₀ = gradient (u t₀) h₀ := by
        have h1 : gradient (fun x ↦ -φ t₀ x) h₀ = -gradient (φ t₀) h₀ := TauCeti.gradient_neg
        have h2 : gradient (fun x ↦ -u t₀ x) h₀ = -gradient (u t₀) h₀ := TauCeti.gradient_neg
        rw [← neg_inj, ← h1, ← h2]
        exact hg
      rw [hd', hg']
      exact (hpt t₀ hmem.1 h₀ hmem.2.1).le

end ViscosityHJB

section TimeRevHelpers

private lemma touchesEvoFromAboveOn_timeRev {E : Type*} [TopologicalSpace E]
    {I : Set ℝ} {Ω : Set E} {V : E → ℝ → ℝ} {ψ : ℝ → E → ℝ} {T τ₀ : ℝ} {h₀ : E}
    (hIΩ : IsOpen (I ×ˢ Ω)) (hI : I ⊆ Set.Ioo 0 T)
    (htouch : TauCeti.PDE.TouchesEvoFromAboveOn ((fun t ↦ T - t) '' I) Ω
      (fun τ x ↦ V x (T - τ)) ψ τ₀ h₀) :
    TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ (fun t x ↦ V x t)
      (fun t x ↦ ψ (T - t) x) (T - τ₀) h₀ := by
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at htouch ⊢
  rcases htouch with ⟨⟨t₁, ht₁, rfl⟩, hh₀, heq, hle⟩
  have ht₀ : T - (T - t₁) = t₁ := sub_sub_cancel T t₁
  rw [ht₀] at heq ⊢
  refine ⟨hI ht₁, trivial, heq, ?_⟩
  have hmap_cont : Continuous (fun q : ℝ × E ↦ (T - q.1, q.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hmem_nhds : I ×ˢ Ω ∈ 𝓝 (t₁, h₀) := hIΩ.mem_nhds ⟨ht₁, hh₀⟩
  have hpull : ∀ᶠ q : ℝ × E in 𝓝 (t₁, h₀),
      q ∈ I ×ˢ Ω → V q.2 q.1 ≤ ψ (T - q.1) q.2 := by
    have htend : Tendsto (fun q : ℝ × E ↦ (T - q.1, q.2)) (𝓝 (t₁, h₀))
        (𝓝[((fun t ↦ T - t) '' I) ×ˢ Ω] (T - t₁, h₀)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.mem_of_superset hmem_nhds fun q hq ↦ ⟨⟨q.1, hq.1, rfl⟩, hq.2⟩⟩
      simpa using hmap_cont.continuousAt.tendsto
    filter_upwards [htend.eventually hle] with q hq _
    simpa [sub_sub_cancel] using hq
  have hev : ∀ᶠ q : ℝ × E in 𝓝 (t₁, h₀), V q.2 q.1 ≤ ψ (T - q.1) q.2 := by
    filter_upwards [hmem_nhds, hpull] with q hq1 hq2 using hq2 hq1
  exact nhdsWithin_le_nhds hev

private lemma deriv_comp_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ → E → ℝ) (T t₀ : ℝ) (h₀ : E)
    (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) (T - t₀, h₀)) :
    deriv (fun s ↦ ψ (T - s) h₀) t₀ = -deriv (fun τ ↦ ψ τ h₀) (T - t₀) := by
  have hψd : DifferentiableAt ℝ (Function.uncurry ψ) (T - t₀, h₀) :=
    hψ.differentiableAt one_ne_zero
  have hline : DifferentiableAt ℝ (fun τ : ℝ ↦ (τ, h₀)) (T - t₀) :=
    differentiableAt_id.prodMk (differentiableAt_const h₀)
  have hψτ : DifferentiableAt ℝ (fun τ ↦ ψ τ h₀) (T - t₀) := by
    simpa [Function.comp_def] using hψd.comp (T - t₀) hline
  have hrev : HasDerivAt (fun s : ℝ ↦ T - s) (-1 : ℝ) t₀ := by
    simpa [Pi.sub_def] using (hasDerivAt_const t₀ T).sub (hasDerivAt_id t₀)
  have hc : HasDerivAt (fun s ↦ ψ (T - s) h₀)
      (deriv (fun τ ↦ ψ τ h₀) (T - t₀) * (-1 : ℝ)) t₀ :=
    hψτ.hasDerivAt.comp t₀ hrev
  simpa using hc.deriv

end TimeRevHelpers

section EvolutiveBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Bridge to `TauCeti.PDE.IsEvolutiveHJSolutionOn` on the continuation region**: for an
autonomous ODE flow `f₀ : E → E`, on any open space-time cylinder `I ×ˢ Ω` with `I ⊆ (0, T)`
contained in `continuationRegion V g T`, the time-reversed value function
`w(τ, h) = V(h, T - τ)` is an evolutionary Hamilton–Jacobi viscosity solution of
`\partial_τ w + (c - \langle \nabla_h w, f_0(h) \rangle) = 0`. -/
theorem isEvolutiveHJSolutionOn_continuation {f₀ : E → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ}
    {c T : ℝ} (hFlow : IsODEFlowOn (fun h _ ↦ f₀ h) Φ T) (hg : Continuous g)
    {I : Set ℝ} {Ω : Set E} (hI : I ⊆ Set.Ioo 0 T) (hIΩ : IsOpen (I ×ˢ Ω))
    (hC : ∀ t ∈ I, ∀ h ∈ Ω, (h, t) ∈ continuationRegion (contValueFn Φ g c T) g T) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun x p ↦ c - ⟪p, f₀ x⟫_ℝ)
      ((fun t ↦ T - t) '' I) Ω (fun τ h ↦ contValueFn Φ g c T h (T - τ)) := by
  let V := contValueFn Φ g c T
  let I' : Set ℝ := (fun t ↦ T - t) '' I
  have hsub_visc := hjb_viscosity_subsolution (c := c) hFlow hg
  have hsup_visc := hjb_viscosity_supersolution (c := c) hFlow hg
  rw [TauCeti.PDE.isEvolutiveHJSolutionOn_iff, TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff,
    TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff]
  refine ⟨fun τ₀ h₀ ψ hψ htouch ↦ ?_, fun τ₀ h₀ ψ hψ htouch ↦ ?_⟩
  · have hmem := (TauCeti.PDE.touchesEvoFromAboveOn_iff.mp htouch)
    rcases hmem.1 with ⟨t₀, ht₀, rfl⟩
    have hh₀ := hmem.2.1
    let φ : ℝ → E → ℝ := fun t x ↦ ψ (T - t) x
    have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, h₀) := by
      have hmap : ContDiff ℝ 1 (fun q : ℝ × E ↦ (T - q.1, q.2)) :=
        (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
      have hψ' : ContDiffAt ℝ 1 (Function.uncurry ψ) (T - t₀, h₀) := hψ
      exact hψ'.comp (t₀, h₀) hmap.contDiffAt
    have htouch' : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ
        (fun t x ↦ V x t) φ t₀ h₀ := by
      simpa [φ, sub_sub_cancel] using touchesEvoFromAboveOn_timeRev hIΩ hI htouch
    have hineq := (isHJBVariationalSubsolutionOn_iff.mp hsub_visc) t₀ h₀ φ hφ_cd htouch'
    have hlt : g h₀ - V h₀ t₀ < 0 :=
      sub_neg.mpr (mem_continuationRegion_iff.mp (hC t₀ ht₀ h₀ hh₀)).2.2
    have hfirst : 0 ≤ deriv (fun s ↦ φ s h₀) t₀ + ⟪gradient (φ t₀) h₀, f₀ h₀⟫_ℝ - c := by
      rcases le_max_iff.mp hineq with h1 | h2
      · exact h1
      · exact absurd h2 (not_le_of_gt hlt)
    have hd : deriv (fun s ↦ φ s h₀) t₀ = -deriv (fun τ ↦ ψ τ h₀) (T - t₀) :=
      deriv_comp_sub_const ψ T t₀ h₀ hψ
    have hg_eq : gradient (φ t₀) h₀ = gradient (ψ (T - t₀)) h₀ := rfl
    rw [hd, hg_eq] at hfirst
    linarith
  · have hmem := (TauCeti.PDE.touchesEvoFromBelowOn_iff.mp htouch)
    rcases hmem.1 with ⟨t₀, ht₀, rfl⟩
    let φ : ℝ → E → ℝ := fun t x ↦ ψ (T - t) x
    have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, h₀) := by
      have hmap : ContDiff ℝ 1 (fun q : ℝ × E ↦ (T - q.1, q.2)) :=
        (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
      exact hψ.comp (t₀, h₀) hmap.contDiffAt
    have htouch_neg : TauCeti.PDE.TouchesEvoFromAboveOn I' Ω
        (fun τ x ↦ (-V x (T - τ))) (fun τ x ↦ -ψ τ x) (T - t₀) h₀ :=
      TauCeti.PDE.touchesEvoFromBelowOn_iff_neg.mp htouch
    have htouch' : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ
        (fun t x ↦ V x t) φ t₀ h₀ := by
      rw [TauCeti.PDE.touchesEvoFromBelowOn_iff_neg]
      simpa [φ, sub_sub_cancel] using touchesEvoFromAboveOn_timeRev (V := fun x t ↦ -V x t)
        hIΩ hI htouch_neg
    have hineq := (isHJBVariationalSupersolutionOn_iff.mp hsup_visc) t₀ h₀ φ hφ_cd htouch'
    have hfirst : deriv (fun s ↦ φ s h₀) t₀ + ⟪gradient (φ t₀) h₀, f₀ h₀⟫_ℝ - c ≤ 0 :=
      (max_le_iff.mp hineq).1
    have hd : deriv (fun s ↦ φ s h₀) t₀ = -deriv (fun τ ↦ ψ τ h₀) (T - t₀) :=
      deriv_comp_sub_const ψ T t₀ h₀ hψ
    have hg_eq : gradient (φ t₀) h₀ = gradient (ψ (T - t₀)) h₀ := rfl
    rw [hd, hg_eq] at hfirst
    linarith

end EvolutiveBridge

/-! ### Section 6: Non-Trivial Concrete ODE Flow Witness on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitness

/-- Linear contraction vector field `f(h, t) = -h` on `EuclideanSpace ℝ (Fin 2)`. -/
def contractionField (h : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) : EuclideanSpace ℝ (Fin 2) := -h

/-- Explicit two-parameter ODE flow `Φ(s, t, h) = exp(-(s - t)) • h` generated by
`contractionField` on `EuclideanSpace ℝ (Fin 2)`. -/
def contractionFlow (s t : ℝ) (h : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-(s - t)) • h

/-- Smooth quadratic negative-loss utility `g(h) = -(1 / 2) * ‖h‖ ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def quadNegUtility (h : EuclideanSpace ℝ (Fin 2)) : ℝ := -(1 / 2 : ℝ) * ‖h‖ ^ 2

/-- `contractionFlow` satisfies `IsODEFlowOn contractionField contractionFlow T` for every `T`. -/
theorem isODEFlowOn_contraction (T : ℝ) :
    IsODEFlowOn contractionField contractionFlow T := by
  rw [isODEFlowOn_iff]
  refine ⟨fun t _ _ h ↦ ?_, fun t r s _ _ _ _ h ↦ ?_, fun t s _ _ _ h ↦ ?_⟩
  · simp [contractionFlow]
  · simp only [contractionFlow, smul_smul, ← Real.exp_add]
    congr 2
    ring
  · have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u - t))) (-Real.exp (-(s - t))) s := by
      have hsub : HasDerivAt (fun u : ℝ ↦ -(u - t)) (-1 : ℝ) s :=
        ((hasDerivAt_id s).sub_const t).neg
      simpa [mul_comm] using hsub.exp
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u - t)) • h)
        ((-Real.exp (-(s - t))) • h) s := h1.smul_const h
    simpa [contractionFlow, contractionField, neg_smul] using h2.hasDerivWithinAt

private lemma quadNegUtility_flow_eq (s t : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    quadNegUtility (contractionFlow s t h) =
      -(1 / 2 : ℝ) * Real.exp (-2 * (s - t)) * ‖h‖ ^ 2 := by
  simp only [quadNegUtility, contractionFlow, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, ← Real.exp_nat_mul]
  have hexp : Real.exp ((2 : ℕ) * -(s - t)) = Real.exp (-2 * (s - t)) := by
    congr 1
    ring
  rw [hexp]
  ring

/-- Explicit value function in the stopping regime (`‖h‖ ≤ 1`, `0 ≤ t ≤ 1`):
`contValueFn contractionFlow quadNegUtility 1 1 h t = -(1 / 2) * ‖h‖ ^ 2`. -/
theorem contValueFn_contraction_stopping {h : EuclideanSpace ℝ (Fin 2)} (hh : ‖h‖ ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    contValueFn contractionFlow quadNegUtility 1 1 h t = -(1 / 2 : ℝ) * ‖h‖ ^ 2 := by
  have hFlow := isODEFlowOn_contraction 1
  have hg : Continuous quadNegUtility :=
    continuous_const.mul (continuous_norm.pow 2)
  refine le_antisymm ?_ (le_contValueFn hFlow hg h ht0 ht1)
  rw [contValueFn_def]
  refine csSup_le ((Set.nonempty_Icc.mpr ht1).image _) ?_
  rintro y ⟨s, hs, rfl⟩
  dsimp only
  rw [quadNegUtility_flow_eq, one_mul]
  have hlin : -2 * (s - t) + 1 ≤ Real.exp (-2 * (s - t)) :=
    Real.add_one_le_exp (-2 * (s - t))
  have hexp_le1 : Real.exp (-2 * (s - t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [hs.1])
  have hnorm_sq : ‖h‖ ^ 2 ≤ 1 := by
    have : ‖h‖ * ‖h‖ ≤ 1 * 1 := mul_le_mul hh hh (norm_nonneg h) zero_le_one
    linarith [sq ‖h‖]
  have h1 : 1 - Real.exp (-2 * (s - t)) ≤ 2 * (s - t) := by linarith
  have h2 : (1 / 2 : ℝ) * ‖h‖ ^ 2 * (1 - Real.exp (-2 * (s - t))) ≤
      (1 / 2 : ℝ) * 1 * (2 * (s - t)) := by
    refine mul_le_mul (by linarith [sq_nonneg ‖h‖]) h1 (by linarith) (by positivity)
  linarith

/-- Explicit value function in the terminal continuation regime
(`Real.exp (1 - t) ≤ ‖h‖`, `0 ≤ t ≤ 1`):
`contValueFn contractionFlow quadNegUtility 1 1 h t` equals
`-(1 / 2) * exp(-2 * (1 - t)) * ‖h‖ ^ 2 - (1 - t)`. -/
theorem contValueFn_contraction_continuation {h : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hh : Real.exp (1 - t) ≤ ‖h‖) :
    contValueFn contractionFlow quadNegUtility 1 1 h t =
      -(1 / 2 : ℝ) * Real.exp (-2 * (1 - t)) * ‖h‖ ^ 2 - (1 - t) := by
  have hFlow := isODEFlowOn_contraction 1
  have hg : Continuous quadNegUtility :=
    continuous_const.mul (continuous_norm.pow 2)
  have hcont : ContinuousOn (fun s ↦ quadNegUtility (contractionFlow s t h)) (Set.Icc t 1) :=
    continuousOn_comp_flow hFlow hg ht0 h
  rw [contValueFn_def]
  apply le_antisymm
  · refine csSup_le ((Set.nonempty_Icc.mpr ht1).image _) ?_
    rintro y ⟨s, hs, rfl⟩
    dsimp only
    rw [quadNegUtility_flow_eq, one_mul]
    have hexp_pos : 0 < Real.exp (1 - t) := Real.exp_pos (1 - t)
    have hsq : Real.exp (2 * (1 - t)) ≤ ‖h‖ ^ 2 := by
      have hmul : Real.exp (1 - t) * Real.exp (1 - t) ≤ ‖h‖ * ‖h‖ :=
        mul_le_mul hh hh hexp_pos.le (norm_nonneg h)
      rw [← Real.exp_add, ← sq] at hmul
      convert hmul using 2
      ring
    have hA : 1 ≤ ‖h‖ ^ 2 * Real.exp (-2 * (1 - t)) := by
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-2 * (1 - t))).le
      rw [← Real.exp_add] at hmul
      have hzero : 2 * (1 - t) + -2 * (1 - t) = 0 := by ring
      rwa [hzero, Real.exp_zero] at hmul
    have hB : 2 * (1 - s) ≤ Real.exp (2 * (1 - s)) - 1 := by
      linarith [Real.add_one_le_exp (2 * (1 - s))]
    have hnonnegB : 0 ≤ 2 * (1 - s) := by linarith [hs.2]
    have hprod : 1 * (2 * (1 - s)) ≤
        (‖h‖ ^ 2 * Real.exp (-2 * (1 - t))) * (Real.exp (2 * (1 - s)) - 1) :=
      mul_le_mul hA hB hnonnegB (by positivity)
    have hexp_split : Real.exp (-2 * (1 - t)) * Real.exp (2 * (1 - s)) =
        Real.exp (-2 * (s - t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    nlinarith
  · refine le_csSup (bddAbove_payoff_image_of_continuousOn hcont) ⟨1, ⟨ht1, le_rfl⟩, ?_⟩
    dsimp only
    rw [quadNegUtility_flow_eq, one_mul]

/-- Non-trivial concrete ODE flow witness on `EuclideanSpace ℝ (Fin 2)`: instantiates
`IsODEFlowOn`, exhibits nonempty `continuationRegion`, `stoppingRegion`, and `freeBoundary`,
exhibits explicit differentiability points in both `continuationRegion` and `stoppingRegion`,
and verifies `hjb_variational_inequality_classical` on both regions. -/
theorem exists_nonempty_regions_and_hjb_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsODEFlowOn f Φ 1 ∧
      f ≠ 0 ∧
      (∃ p ∈ continuationRegion (contValueFn Φ g 1 1) g 1,
        p.2 < 1 ∧ DifferentiableAt ℝ (Function.uncurry (contValueFn Φ g 1 1)) p) ∧
      (∃ p ∈ stoppingRegion (contValueFn Φ g 1 1) g 1,
        p.2 < 1 ∧ DifferentiableAt ℝ (Function.uncurry (contValueFn Φ g 1 1)) p) ∧
      (freeBoundary (contValueFn Φ g 1 1) g 1).Nonempty ∧
      (∀ p ∈ continuationRegion (contValueFn Φ g 1 1) g 1,
        p.2 < 1 →
        DifferentiableAt ℝ (Function.uncurry (contValueFn Φ g 1 1)) p →
        max (deriv (fun s ↦ contValueFn Φ g 1 1 p.1 s) p.2 +
          ⟪gradient (fun x ↦ contValueFn Φ g 1 1 x p.2) p.1, f p.1 p.2⟫_ℝ - 1)
          (g p.1 - contValueFn Φ g 1 1 p.1 p.2) = 0) ∧
      (∀ p ∈ stoppingRegion (contValueFn Φ g 1 1) g 1,
        p.2 < 1 →
        DifferentiableAt ℝ (Function.uncurry (contValueFn Φ g 1 1)) p →
        max (deriv (fun s ↦ contValueFn Φ g 1 1 p.1 s) p.2 +
          ⟪gradient (fun x ↦ contValueFn Φ g 1 1 x p.2) p.1, f p.1 p.2⟫_ℝ - 1)
          (g p.1 - contValueFn Φ g 1 1 p.1 p.2) = 0) := by
  have hFlow := isODEFlowOn_contraction 1
  have hg : Continuous quadNegUtility :=
    continuous_const.mul (continuous_norm.pow 2)
  let V := contValueFn contractionFlow quadNegUtility 1 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  have hf_ne : contractionField ≠ 0 := by
    intro hzero
    have h1 := congrFun (congrFun hzero e₀) 0
    simp only [contractionField, Pi.zero_apply, neg_eq_zero] at h1
    rw [h1, norm_zero] at he₀_norm
    norm_num at he₀_norm
  -- Stopping region witness: (0, 1/2)
  have hS_mem : ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 2 : ℝ)) ∈
      stoppingRegion V quadNegUtility 1 := by
    rw [mem_stoppingRegion_iff]
    refine ⟨by norm_num, by norm_num, ?_⟩
    dsimp only [V]
    rw [contValueFn_contraction_stopping (by simp) (by norm_num) (by norm_num)]
    simp [quadNegUtility]
  have hS_diff : DifferentiableAt ℝ (Function.uncurry V)
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 2 : ℝ)) := by
    let U : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Set.Ioo (0 : ℝ) 1
    have hU_open : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioo
    have hU_mem : ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 2 : ℝ)) ∈ U :=
      ⟨Metric.mem_ball_self zero_lt_one, by norm_num, by norm_num⟩
    have heq : Function.uncurry V =ᶠ[𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 2 : ℝ))]
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ -(1 / 2 : ℝ) * ‖q.1‖ ^ 2) := by
      refine Filter.mem_of_superset (hU_open.mem_nhds hU_mem) fun q hq ↦ ?_
      have hnorm : ‖q.1‖ ≤ 1 := (mem_ball_zero_iff.mp hq.1).le
      exact contValueFn_contraction_stopping hnorm hq.2.1.le hq.2.2.le
    have hsmooth : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ -(1 / 2 : ℝ) * ‖q.1‖ ^ 2)
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 2 : ℝ)) :=
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_fst)).differentiable
        one_ne_zero _
    exact hsmooth.congr_of_eventuallyEq heq
  -- Continuation region witness: (5 • e₀, 1/2)
  let h₁ : EuclideanSpace ℝ (Fin 2) := (5 : ℝ) • e₀
  have hh₁_norm : ‖h₁‖ = 5 := by
    simp [h₁, norm_smul, he₀_norm]
  have hexp_34_le4 : Real.exp (3 / 4 : ℝ) ≤ 4 := by
    have h1 : -(3 / 4 : ℝ) + 1 ≤ Real.exp (-(3 / 4 : ℝ)) :=
      Real.add_one_le_exp (-(3 / 4 : ℝ))
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    linarith
  have hexp_half : Real.exp (1 - (1 / 2 : ℝ)) ≤ ‖h₁‖ := by
    have h1 : Real.exp (1 - (1 / 2 : ℝ)) ≤ Real.exp (3 / 4 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    linarith [hh₁_norm, hexp_34_le4]
  have hC_mem : (h₁, (1 / 2 : ℝ)) ∈ continuationRegion V quadNegUtility 1 := by
    rw [mem_continuationRegion_iff]
    refine ⟨by norm_num, by norm_num, ?_⟩
    dsimp only [V]
    rw [contValueFn_contraction_continuation (by norm_num) (by norm_num) hexp_half]
    simp only [quadNegUtility, hh₁_norm]
    have hexp_neg : Real.exp (-2 * (1 - (1 / 2 : ℝ))) = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hexp_neg]
    have hexp_gt : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hinv_lt : (Real.exp 1)⁻¹ < (1 / 2 : ℝ) := by
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    nlinarith
  have hC_diff : DifferentiableAt ℝ (Function.uncurry V) (h₁, (1 / 2 : ℝ)) := by
    let U : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      {x : EuclideanSpace ℝ (Fin 2) | 4 < ‖x‖} ×ˢ Set.Ioo (1 / 4 : ℝ) 1
    have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_norm).prod isOpen_Ioo
    have hU_mem : (h₁, (1 / 2 : ℝ)) ∈ U := by
      refine ⟨?_, by norm_num, by norm_num⟩
      change 4 < ‖h₁‖
      rw [hh₁_norm]
      norm_num
    have heq : Function.uncurry V =ᶠ[𝓝 (h₁, (1 / 2 : ℝ))]
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          -(1 / 2 : ℝ) * Real.exp (-2 * (1 - q.2)) * ‖q.1‖ ^ 2 - (1 - q.2)) := by
      refine Filter.mem_of_superset (hU_open.mem_nhds hU_mem) fun q hq ↦ ?_
      have hq1 : 4 < ‖q.1‖ := hq.1
      have hle34 : 1 - q.2 ≤ 3 / 4 := by linarith [hq.2.1]
      have hexp_le : Real.exp (1 - q.2) ≤ ‖q.1‖ := by
        have h1 : Real.exp (1 - q.2) ≤ Real.exp (3 / 4 : ℝ) := Real.exp_le_exp.mpr hle34
        linarith [hq1, hexp_34_le4]
      exact contValueFn_contraction_continuation (by linarith [hq.2.1]) hq.2.2.le hexp_le
    have hsmooth : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          -(1 / 2 : ℝ) * Real.exp (-2 * (1 - q.2)) * ‖q.1‖ ^ 2 - (1 - q.2))
        (h₁, (1 / 2 : ℝ)) := by
      have hexp_cd : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          Real.exp (-2 * (1 - q.2))) :=
        (contDiff_const.mul (contDiff_const.sub contDiff_snd)).exp
      have hnorm_cd : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖q.1‖ ^ 2) :=
        (contDiff_norm_sq ℝ).comp contDiff_fst
      have hfull : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          -(1 / 2 : ℝ) * Real.exp (-2 * (1 - q.2)) * ‖q.1‖ ^ 2 - (1 - q.2)) :=
        ((contDiff_const.mul hexp_cd).mul hnorm_cd).sub (contDiff_const.sub contDiff_snd)
      exact hfull.differentiable one_ne_zero _
    exact hsmooth.congr_of_eventuallyEq heq
  -- Free boundary witness: (e₀, 1/2)
  have hFB_mem : (e₀, (1 / 2 : ℝ)) ∈ freeBoundary V quadNegUtility 1 := by
    rw [mem_freeBoundary_iff]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      set δ : ℝ := min (1 / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_le_eps : δ ≤ ε / 2 := min_le_right _ _
      let h_pert : EuclideanSpace ℝ (Fin 2) := (1 + δ) • e₀
      refine ⟨(h_pert, (1 / 2 : ℝ)), ?_, ?_⟩
      · rw [mem_continuationRegion_iff]
        refine ⟨by norm_num, by norm_num, ?_⟩
        have hnorm_pert : ‖h_pert‖ = 1 + δ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), he₀_norm, mul_one]
        have hcont_pert : ContinuousOn (fun s ↦ quadNegUtility (contractionFlow s (1 / 2) h_pert))
            (Set.Icc (1 / 2 : ℝ) 1) :=
          continuousOn_comp_flow hFlow hg (by norm_num) h_pert
        have hs_mem : (1 / 2 : ℝ) + δ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
          ⟨by linarith, by linarith⟩
        have hle_sup : quadNegUtility (contractionFlow ((1 / 2 : ℝ) + δ) (1 / 2) h_pert) -
            1 * (((1 / 2 : ℝ) + δ) - 1 / 2) ≤ V h_pert (1 / 2) := by
          dsimp only [V]
          rw [contValueFn_def]
          exact le_csSup (bddAbove_payoff_image_of_continuousOn hcont_pert)
            ⟨(1 / 2 : ℝ) + δ, hs_mem, rfl⟩
        rw [quadNegUtility_flow_eq, hnorm_pert] at hle_sup
        simp only [quadNegUtility, hnorm_pert]
        have h2δ : 0 < 2 * δ := by linarith
        have hexp_bd : 1 + 2 * δ < Real.exp (2 * δ) := by
          linarith [Real.add_one_lt_exp h2δ.ne']
        have hexp_neg_bd : Real.exp (-2 * δ) < (1 + 2 * δ)⁻¹ := by
          rw [show (-2 : ℝ) * δ = -(2 * δ) by ring, Real.exp_neg,
            inv_lt_inv₀ (Real.exp_pos _) (by linarith)]
          exact hexp_bd
        have hexp_simp : Real.exp (-2 * (((1 / 2 : ℝ) + δ) - 1 / 2)) = Real.exp (-2 * δ) := by
          congr 1
          ring
        rw [hexp_simp] at hle_sup
        have hstrict : δ * (1 + 2 * δ) < (1 / 2 : ℝ) * (1 + δ) ^ 2 * (2 * δ) := by
          have hsq_gt : 1 + 2 * δ < (1 + δ) ^ 2 := by nlinarith [sq_pos_of_pos hδ_pos]
          nlinarith
        have hdiv : δ < (1 / 2 : ℝ) * (1 + δ) ^ 2 * (1 - (1 + 2 * δ)⁻¹) := by
          have h12δ : 0 < 1 + 2 * δ := by linarith
          have hrew : 1 - (1 + 2 * δ)⁻¹ = (2 * δ) * (1 + 2 * δ)⁻¹ := by
            field_simp
            ring
          rw [hrew, ← mul_assoc, lt_mul_inv_iff₀ h12δ]
          exact hstrict
        have hcomb : (1 / 2 : ℝ) * (1 + δ) ^ 2 * (1 - (1 + 2 * δ)⁻¹) <
            (1 / 2 : ℝ) * (1 + δ) ^ 2 * (1 - Real.exp (-2 * δ)) := by
          refine mul_lt_mul_of_pos_left (by linarith) (by positivity)
        linarith
      · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        have hsub : e₀ - h_pert = (-δ) • e₀ := by
          simp only [h_pert, add_smul, one_smul, neg_smul]
          abel
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonpos (by linarith), he₀_norm, mul_one]
        linarith
    · intro hint
      have hmemC := interior_subset hint
      rw [mem_continuationRegion_iff] at hmemC
      dsimp only [V, quadNegUtility] at hmemC
      have hval := contValueFn_contraction_stopping (t := (1 / 2 : ℝ))
        he₀_norm.le (by norm_num) (by norm_num)
      linarith
  refine ⟨contractionField, contractionFlow, quadNegUtility, hFlow, hf_ne,
    ⟨_, hC_mem, by norm_num, hC_diff⟩, ⟨_, hS_mem, by norm_num, hS_diff⟩, ⟨_, hFB_mem⟩, ?_, ?_⟩
  · intro p hpC hp1 hdiff
    exact hjb_variational_inequality_classical hFlow hg p.1 (mem_continuationRegion_iff.mp hpC).1
      hp1 hdiff
  · intro p hpS hp1 hdiff
    exact hjb_variational_inequality_classical hFlow hg p.1 (mem_stoppingRegion_iff.mp hpS).1
      hp1 hdiff

end ConcreteWitness

end Papers.arxiv_2506_16862
