module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2603_23249.SGSTrace

/-!
# Reachable Schedules, Fiber Decomposition, and Order-Covering Optimality

Formalization of reachable schedule sets, optimality gaps, fiber decomposition of $\mathcal{X}(P)$,
the order-covering optimal (OCO) condition (Definition 2), zero optimality gap under OCO
(Proposition 4), OCO of $S_{\mathrm{SGS}}$ (Proposition 5), and attainment of minimum makespan
on finite instances from Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen,
*A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*,
`arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`):

- **Reachable schedules, optimality gap, and fiber decomposition (Section 3.3, eqs. (4)–(5))**:
  `reachableSchedules`, `minMakespan`, `generatorMinMakespan`, `optimalityGap`,
  `minMakespan_le_makespan`, `generatorMinMakespan_le_makespan`, `optimalityGap_nonneg`,
  `orderFiber`, `feasibleSchedules_eq_biUnion_orderFiber`, `orderFiber_disjoint_of_ne`,
  `orderFiber_pairwiseDisjoint`.
- **Order-covering optimality and SGS optimality (Section 3.4, Definition 2, Propositions 4–5)**:
  `IsStrictOCO`, `IsOrderCompatibleOCO`, `optimalityGap_eq_zero_of_isStrictOCO`,
  `exists_reachable_optimal_in_fiber_of_isStrictOCO`,
  `optimalityGap_eq_zero_of_isOrderCompatibleOCO`,
  `exists_reachable_optimal_compatible_of_isOrderCompatibleOCO`,
  `sgsSchedule_isOrderCompatibleOCO`, `optimalityGap_sgsSchedule_eq_zero`,
  `sgsSchedule_isStrictOCO_of_strict`, `exists_optimal_feasibleSchedule`.

## Main declarations

- `Papers.arxiv_2603_23249.reachableSchedules`, `Papers.arxiv_2603_23249.minMakespan`,
  `Papers.arxiv_2603_23249.generatorMinMakespan`, `Papers.arxiv_2603_23249.optimalityGap`
- `Papers.arxiv_2603_23249.orderFiber`,
  `Papers.arxiv_2603_23249.feasibleSchedules_eq_biUnion_orderFiber`,
  `Papers.arxiv_2603_23249.orderFiber_pairwiseDisjoint`
- `Papers.arxiv_2603_23249.IsStrictOCO`, `Papers.arxiv_2603_23249.IsOrderCompatibleOCO`,
  `Papers.arxiv_2603_23249.optimalityGap_eq_zero_of_isStrictOCO`,
  `Papers.arxiv_2603_23249.optimalityGap_eq_zero_of_isOrderCompatibleOCO`,
  `Papers.arxiv_2603_23249.sgsSchedule_isOrderCompatibleOCO`,
  `Papers.arxiv_2603_23249.optimalityGap_sgsSchedule_eq_zero`,
  `Papers.arxiv_2603_23249.exists_optimal_feasibleSchedule`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 3.3, eqs. (4)–(5): `reachableSchedules`, `minMakespan`, `generatorMinMakespan`,
    `optimalityGap`, `optimalityGap_nonneg`, `orderFiber`,
    `feasibleSchedules_eq_biUnion_orderFiber`, `orderFiber_pairwiseDisjoint`.
  - Section 3.4, Definition 2, Proposition 4,
    and Proposition 5: `IsStrictOCO`, `IsOrderCompatibleOCO`,
    `optimalityGap_eq_zero_of_isStrictOCO`, `exists_reachable_optimal_in_fiber_of_isStrictOCO`,
    `optimalityGap_eq_zero_of_isOrderCompatibleOCO`,
    `exists_reachable_optimal_compatible_of_isOrderCompatibleOCO`,
    `sgsSchedule_isOrderCompatibleOCO`, `optimalityGap_sgsSchedule_eq_zero`,
    `sgsSchedule_isStrictOCO_of_strict`.

## Formalization notes

- **Tie-breaking in Proposition 5**: Because concurrent same-pool tasks in
  $S_{\mathrm{SGS}}(w)$ can share equal start times, distinct feasible orders can map to the
  same `extractOrder`-fiber with different makespans. Both `IsOrderCompatibleOCO` (satisfied
  unconditionally by `sgsSchedule` via `sgsSchedule_isOrderCompatibleOCO`) and `IsStrictOCO`
  (satisfied under distinct same-pool start times via `sgsSchedule_isStrictOCO_of_strict`) are
  formalized.
- **Codomain feasibility and empty feasible sets in Definition 2 and Proposition 4**: Both
  `optimalityGap_eq_zero_of_isStrictOCO` and `optimalityGap_eq_zero_of_isOrderCompatibleOCO`
  include `reachableSchedules valid S ⊆ {x | IsFeasibleSchedule P x}` and hold even when
  `{x | IsFeasibleSchedule P x} = ∅` (where both `sInf` values equal `sInf ∅`).
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section ReachableSchedulesAndFibers

variable {V C : Type*} {r : ℕ}

/-- The reachable schedule set `X(P; S) = {S(w) | valid w}` induced by a generation map `S` on
domain `W` with validity predicate `valid`. -/
@[expose] def reachableSchedules {W : Type*}
    (valid : W → Prop) (S : W → Schedule V C) : Set (Schedule V C) :=
  {x | ∃ w, valid w ∧ S w = x}

lemma reachableSchedules_def {W : Type*}
    (valid : W → Prop) (S : W → Schedule V C) :
    reachableSchedules valid S = {x | ∃ w, valid w ∧ S w = x} := rfl

@[simp, grind =] theorem mem_reachableSchedules
    {W : Type*} {valid : W → Prop} {S : W → Schedule V C} {x : Schedule V C} :
    x ∈ reachableSchedules valid S ↔ ∃ w, valid w ∧ S w = x := .rfl

/-- Minimum feasible makespan `min_{x ∈ X(P)} f(x)` over all feasible schedules of `P`. -/
@[expose] noncomputable def minMakespan [Fintype V] [DecidableEq C] (P : Problem V C r) : ℝ :=
  sInf (makespan P '' {x | IsFeasibleSchedule P x})

lemma minMakespan_def [Fintype V] [DecidableEq C] (P : Problem V C r) :
    minMakespan P = sInf (makespan P '' {x | IsFeasibleSchedule P x}) := rfl

/-- Minimum reachable makespan `min_{x ∈ X(P; S)} f(x)` over all schedules produced by `S`. -/
@[expose] noncomputable def generatorMinMakespan [Fintype V] (P : Problem V C r) {W : Type*}
    (valid : W → Prop) (S : W → Schedule V C) : ℝ :=
  sInf (makespan P '' reachableSchedules valid S)

lemma generatorMinMakespan_def [Fintype V] (P : Problem V C r) {W : Type*}
    (valid : W → Prop) (S : W → Schedule V C) :
    generatorMinMakespan P valid S = sInf (makespan P '' reachableSchedules valid S) := rfl

/-- Generation-induced optimality gap `δ(P, S) = min_{x ∈ X(P; S)} f(x) - min_{x ∈ X(P)} f(x)`
(`eq. (4)`). -/
@[expose] noncomputable def optimalityGap [Fintype V] [DecidableEq C] (P : Problem V C r)
    {W : Type*} (valid : W → Prop) (S : W → Schedule V C) : ℝ :=
  generatorMinMakespan P valid S - minMakespan P

lemma optimalityGap_def [Fintype V] [DecidableEq C] (P : Problem V C r) {W : Type*}
    (valid : W → Prop) (S : W → Schedule V C) :
    optimalityGap P valid S = generatorMinMakespan P valid S - minMakespan P := rfl

/-- On a well-formed instance `P`, the minimum feasible makespan is at most the makespan of any
feasible schedule `x`. -/
theorem minMakespan_le_makespan [Fintype V] [DecidableEq C] {P : Problem V C r}
    (hP : P.IsWellFormed) {x : Schedule V C} (hx : IsFeasibleSchedule P x) :
    minMakespan P ≤ makespan P x :=
  csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact makespan_nonneg hP hy⟩ ⟨x, hx, rfl⟩

/-- On a well-formed instance `P`, when `S` produces feasible schedules, `generatorMinMakespan`
is at most the makespan of `S w` for every valid `w`. -/
theorem generatorMinMakespan_le_makespan [Fintype V] [DecidableEq C] {P : Problem V C r}
    {W : Type*} {valid : W → Prop} {S : W → Schedule V C} (hP : P.IsWellFormed)
    (hsub : reachableSchedules valid S ⊆ {x | IsFeasibleSchedule P x}) {w : W} (hw : valid w) :
    generatorMinMakespan P valid S ≤ makespan P (S w) :=
  csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact makespan_nonneg hP (hsub hy)⟩
    ⟨S w, ⟨w, hw, rfl⟩, rfl⟩

/-- Nonnegativity of the generation-induced optimality gap whenever `S` produces feasible
schedules on a well-formed instance `P` and its valid domain is nonempty. -/
theorem optimalityGap_nonneg [Fintype V] [DecidableEq C] {P : Problem V C r} {W : Type*}
    {valid : W → Prop} {S : W → Schedule V C} (hP : P.IsWellFormed)
    (hsub : reachableSchedules valid S ⊆ {x | IsFeasibleSchedule P x}) (hne : ∃ w, valid w) :
    0 ≤ optimalityGap P valid S := by
  have hbdd : BddBelow (makespan P '' {x | IsFeasibleSchedule P x}) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact makespan_nonneg hP hx⟩
  have hne_img : (makespan P '' reachableSchedules valid S).Nonempty := by
    obtain ⟨w, hw⟩ := hne
    exact ⟨makespan P (S w), S w, ⟨w, hw, rfl⟩, rfl⟩
  have hle : minMakespan P ≤ generatorMinMakespan P valid S :=
    csInf_le_csInf hbdd hne_img (Set.image_mono hsub)
  rw [optimalityGap_def]
  linarith

/-- Schedule-order fiber `T⁻¹(w) ∩ X(P) = {x ∈ X(P) | extractOrder x = w}` (`eq. (5)`). -/
@[expose] def orderFiber [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (P : Problem V C r) (w : ScheduleOrder V C) : Set (Schedule V C) :=
  {x | IsFeasibleSchedule P x ∧ extractOrder x = w}

lemma orderFiber_def [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (P : Problem V C r) (w : ScheduleOrder V C) :
    orderFiber P w = {x | IsFeasibleSchedule P x ∧ extractOrder x = w} := rfl

@[simp, grind =] theorem mem_orderFiber [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    {P : Problem V C r} {w : ScheduleOrder V C} {x : Schedule V C} :
    x ∈ orderFiber P w ↔ IsFeasibleSchedule P x ∧ extractOrder x = w := .rfl

/-- Fiber decomposition of the feasible schedule space (`eq. (5)`):
`X(P) = ⋃_{w ∈ B_f(P)} (T⁻¹(w) ∩ X(P))`. -/
theorem feasibleSchedules_eq_biUnion_orderFiber [Fintype V] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] (P : Problem V C r) (hP : P.IsWellFormed) :
    {x | IsFeasibleSchedule P x} = ⋃ w ∈ {w | IsFeasibleOrder P w}, orderFiber P w := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_orderFiber, exists_prop]
  exact ⟨fun hx ↦ ⟨extractOrder x, isFeasibleOrder_extractOrder hP hx, hx, rfl⟩,
    fun ⟨_, _, hx, _⟩ ↦ hx⟩

/-- Distinct schedule orders have disjoint fibers. -/
theorem orderFiber_disjoint_of_ne [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (P : Problem V C r) {w₁ w₂ : ScheduleOrder V C} (hne : w₁ ≠ w₂) :
    Disjoint (orderFiber P w₁) (orderFiber P w₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.2.symm.trans hx₂.2)

/-- Pairwise disjointness of the fiber family `{orderFiber P w}_{w ∈ B_f(P)}` (`eq. (5)`). -/
theorem orderFiber_pairwiseDisjoint [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (P : Problem V C r) :
    ({w | IsFeasibleOrder P w} : Set (ScheduleOrder V C)).PairwiseDisjoint (orderFiber P) :=
  fun _ _ _ _ hne ↦ orderFiber_disjoint_of_ne P hne

end ReachableSchedulesAndFibers

section OrderCoveringOptimality

variable {V C : Type*} {r : ℕ}

/-- Literal `extractOrder` formulation of the Order-Covering Optimal (OCO) condition
(Definition 2):
- **(O1)** Every feasible schedule order `w` is realized by `extractOrder (S u)` for some valid
  `u`.
- **(O2)** Every `S u` attains minimal makespan among all feasible schedules in its own
  `extractOrder`-fiber. -/
@[expose] def IsStrictOCO [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (P : Problem V C r) {W : Type*} (valid : W → Prop) (S : W → Schedule V C) : Prop :=
  (∀ w : ScheduleOrder V C, IsFeasibleOrder P w → ∃ u : W, valid u ∧ extractOrder (S u) = w) ∧
    (∀ u : W, valid u → ∀ x : Schedule V C, IsFeasibleSchedule P x →
      extractOrder x = extractOrder (S u) → makespan P (S u) ≤ makespan P x)

lemma isStrictOCO_def [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (P : Problem V C r) {W : Type*} (valid : W → Prop) (S : W → Schedule V C) :
    IsStrictOCO P valid S =
      ((∀ w : ScheduleOrder V C, IsFeasibleOrder P w →
          ∃ u : W, valid u ∧ extractOrder (S u) = w) ∧
        (∀ u : W, valid u → ∀ x : Schedule V C, IsFeasibleSchedule P x →
          extractOrder x = extractOrder (S u) → makespan P (S u) ≤ makespan P x)) := rfl

@[simp, grind =] theorem isStrictOCO_iff [Fintype V] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] {P : Problem V C r} {W : Type*} {valid : W → Prop} {S : W → Schedule V C} :
    IsStrictOCO P valid S ↔
      (∀ w : ScheduleOrder V C, IsFeasibleOrder P w →
          ∃ u : W, valid u ∧ extractOrder (S u) = w) ∧
        (∀ u : W, valid u → ∀ x : Schedule V C, IsFeasibleSchedule P x →
          extractOrder x = extractOrder (S u) → makespan P (S u) ≤ makespan P x) := .rfl

/-- Tie-breaking-invariant `IsOrderCompatible` formulation of the Order-Covering Optimal (OCO)
condition: for every feasible schedule order `w`, there is a valid `u` such that `S u` is
order-compatible with `w` and attains minimal makespan among all feasible schedules compatible
with `w`. -/
@[expose] def IsOrderCompatibleOCO [Fintype V] [DecidableEq C] (P : Problem V C r)
    {W : Type*} (valid : W → Prop) (S : W → Schedule V C) : Prop :=
  ∀ w : ScheduleOrder V C, IsFeasibleOrder P w →
    ∃ u : W, valid u ∧ IsOrderCompatible (S u) w ∧
      ∀ x : Schedule V C, IsFeasibleSchedule P x → IsOrderCompatible x w →
        makespan P (S u) ≤ makespan P x

lemma isOrderCompatibleOCO_def [Fintype V] [DecidableEq C] (P : Problem V C r)
    {W : Type*} (valid : W → Prop) (S : W → Schedule V C) :
    IsOrderCompatibleOCO P valid S =
      (∀ w : ScheduleOrder V C, IsFeasibleOrder P w →
        ∃ u : W, valid u ∧ IsOrderCompatible (S u) w ∧
          ∀ x : Schedule V C, IsFeasibleSchedule P x → IsOrderCompatible x w →
            makespan P (S u) ≤ makespan P x) := rfl

@[simp, grind =] theorem isOrderCompatibleOCO_iff [Fintype V] [DecidableEq C]
    {P : Problem V C r} {W : Type*} {valid : W → Prop} {S : W → Schedule V C} :
    IsOrderCompatibleOCO P valid S ↔
      ∀ w : ScheduleOrder V C, IsFeasibleOrder P w →
        ∃ u : W, valid u ∧ IsOrderCompatible (S u) w ∧
          ∀ x : Schedule V C, IsFeasibleSchedule P x → IsOrderCompatible x w →
            makespan P (S u) ≤ makespan P x := .rfl

/-- **Proposition 4 (`\label{thm:oco-gap-zero}`, strict OCO)**: any feasible generation map
satisfying `IsStrictOCO` has zero optimality gap (`optimalityGap P valid S = 0`). -/
theorem optimalityGap_eq_zero_of_isStrictOCO [Fintype V] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] {P : Problem V C r} {W : Type*} {valid : W → Prop} {S : W → Schedule V C}
    (hP : P.IsWellFormed) (hsub : reachableSchedules valid S ⊆ {x | IsFeasibleSchedule P x})
    (hoco : IsStrictOCO P valid S) :
    optimalityGap P valid S = 0 := by
  by_cases hfeas : ∃ x : Schedule V C, IsFeasibleSchedule P x
  · obtain ⟨x₀, hx₀⟩ := hfeas
    obtain ⟨u₀, hu₀, _⟩ := hoco.1 (extractOrder x₀) (isFeasibleOrder_extractOrder hP hx₀)
    have hnonneg := optimalityGap_nonneg hP hsub ⟨u₀, hu₀⟩
    have hle : generatorMinMakespan P valid S ≤ minMakespan P := by
      refine le_csInf ⟨makespan P x₀, x₀, hx₀, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨u, hu, heq⟩ := hoco.1 (extractOrder x) (isFeasibleOrder_extractOrder hP hx)
      exact (generatorMinMakespan_le_makespan hP hsub hu).trans (hoco.2 u hu x hx heq.symm)
    rw [optimalityGap_def] at hnonneg ⊢
    linarith
  · have hemp1 : ({x : Schedule V C | IsFeasibleSchedule P x}) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hfeas ⟨x, hx⟩
    have hemp2 : reachableSchedules valid S = ∅ :=
      Set.subset_empty_iff.mp (hemp1 ▸ hsub)
    rw [optimalityGap_def, generatorMinMakespan_def, minMakespan_def, hemp1, hemp2]
    simp

/-- **Proposition 4 (`\label{thm:oco-gap-zero}`, fiber-preserving optimal realization under
strict OCO)**: for any optimal feasible schedule `xStar`, a feasible generation map satisfying
`IsStrictOCO` contains a reachable optimal schedule `xHat` in the same `extractOrder`-fiber as
`xStar`. -/
theorem exists_reachable_optimal_in_fiber_of_isStrictOCO [Fintype V] [DecidableEq V]
    [DecidableEq C] [LinearOrder V] {P : Problem V C r} {W : Type*} {valid : W → Prop}
    {S : W → Schedule V C} (hP : P.IsWellFormed)
    (hsub : reachableSchedules valid S ⊆ {x | IsFeasibleSchedule P x})
    (hoco : IsStrictOCO P valid S) {xStar : Schedule V C} (hxStar : IsFeasibleSchedule P xStar)
    (hopt : ∀ x : Schedule V C, IsFeasibleSchedule P x → makespan P xStar ≤ makespan P x) :
    ∃ xHat ∈ reachableSchedules valid S,
      IsFeasibleSchedule P xHat ∧ extractOrder xHat = extractOrder xStar ∧
        ∀ x : Schedule V C, IsFeasibleSchedule P x → makespan P xHat ≤ makespan P x := by
  obtain ⟨u, hu, heq⟩ := hoco.1 (extractOrder xStar) (isFeasibleOrder_extractOrder hP hxStar)
  have hreach : S u ∈ reachableSchedules valid S := ⟨u, hu, rfl⟩
  have hle : makespan P (S u) ≤ makespan P xStar := hoco.2 u hu xStar hxStar heq.symm
  exact ⟨S u, hreach, hsub hreach, heq, fun x hx ↦ hle.trans (hopt x hx)⟩

/-- **Proposition 4 (`\label{thm:oco-gap-zero}`, compatibility OCO)**: any feasible generation
map satisfying `IsOrderCompatibleOCO` has zero optimality gap (`optimalityGap P valid S = 0`),
without requiring a vertex tie-breaking order. -/
theorem optimalityGap_eq_zero_of_isOrderCompatibleOCO [Fintype V] [DecidableEq C]
    {P : Problem V C r} {W : Type*} {valid : W → Prop} {S : W → Schedule V C}
    (hP : P.IsWellFormed) (hsub : reachableSchedules valid S ⊆ {x | IsFeasibleSchedule P x})
    (hoco : IsOrderCompatibleOCO P valid S) :
    optimalityGap P valid S = 0 := by
  classical
  obtain ⟨linV, -⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hP.isAcyclic
  by_cases hfeas : ∃ x : Schedule V C, IsFeasibleSchedule P x
  · obtain ⟨x₀, hx₀⟩ := hfeas
    let w₀ := @extractOrder V C _ (Classical.decEq V) _ linV x₀
    have hw₀ : IsFeasibleOrder P w₀ :=
      @isFeasibleOrder_extractOrder V C r _ (Classical.decEq V) _ linV P x₀ hP hx₀
    obtain ⟨u₀, hu₀, _, _⟩ := hoco w₀ hw₀
    have hnonneg := optimalityGap_nonneg hP hsub ⟨u₀, hu₀⟩
    have hle : generatorMinMakespan P valid S ≤ minMakespan P := by
      refine le_csInf ⟨makespan P x₀, x₀, hx₀, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      let wx := @extractOrder V C _ (Classical.decEq V) _ linV x
      have hwx : IsFeasibleOrder P wx :=
        @isFeasibleOrder_extractOrder V C r _ (Classical.decEq V) _ linV P x hP hx
      have hcompx : IsOrderCompatible x wx :=
        @isOrderCompatible_extractOrder V C _ (Classical.decEq V) _ linV x
      obtain ⟨u, hu, _, hmin⟩ := hoco wx hwx
      exact (generatorMinMakespan_le_makespan hP hsub hu).trans (hmin x hx hcompx)
    rw [optimalityGap_def] at hnonneg ⊢
    linarith
  · have hemp1 : ({x : Schedule V C | IsFeasibleSchedule P x}) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hfeas ⟨x, hx⟩
    have hemp2 : reachableSchedules valid S = ∅ :=
      Set.subset_empty_iff.mp (hemp1 ▸ hsub)
    rw [optimalityGap_def, generatorMinMakespan_def, minMakespan_def, hemp1, hemp2]
    simp

/-- **Proposition 4 (`\label{thm:oco-gap-zero}`, fiber-compatible optimal realization under
compatibility OCO)**: for any optimal feasible schedule `xStar`, a feasible generation map
satisfying `IsOrderCompatibleOCO` contains a reachable optimal schedule `xHat` order-compatible
with `extractOrder xStar`. -/
theorem exists_reachable_optimal_compatible_of_isOrderCompatibleOCO [Fintype V] [DecidableEq V]
    [DecidableEq C] [LinearOrder V] {P : Problem V C r} {W : Type*} {valid : W → Prop}
    {S : W → Schedule V C} (hP : P.IsWellFormed)
    (hsub : reachableSchedules valid S ⊆ {x | IsFeasibleSchedule P x})
    (hoco : IsOrderCompatibleOCO P valid S) {xStar : Schedule V C}
    (hxStar : IsFeasibleSchedule P xStar)
    (hopt : ∀ x : Schedule V C, IsFeasibleSchedule P x → makespan P xStar ≤ makespan P x) :
    ∃ xHat ∈ reachableSchedules valid S,
      IsFeasibleSchedule P xHat ∧ IsOrderCompatible xHat (extractOrder xStar) ∧
        ∀ x : Schedule V C, IsFeasibleSchedule P x → makespan P xHat ≤ makespan P x := by
  obtain ⟨u, hu, hcomp, hmin⟩ :=
    hoco (extractOrder xStar) (isFeasibleOrder_extractOrder hP hxStar)
  have hreach : S u ∈ reachableSchedules valid S := ⟨u, hu, rfl⟩
  have hle : makespan P (S u) ≤ makespan P xStar :=
    hmin xStar hxStar (isOrderCompatible_extractOrder xStar)
  exact ⟨S u, hreach, hsub hreach, hcomp, fun x hx ↦ hle.trans (hopt x hx)⟩

/-- **Proposition 5 (`\label{pro:SGS-oco}`, compatibility OCO of `sgsSchedule`)**: for every
well-formed scheduling instance `P`, `sgsSchedule P` satisfies `IsOrderCompatibleOCO`
unconditionally. -/
theorem sgsSchedule_isOrderCompatibleOCO [Fintype V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed) :
    IsOrderCompatibleOCO P (IsFeasibleOrder P) (sgsSchedule P) :=
  fun w hw ↦ ⟨w, hw, isOrderCompatible_sgsSchedule hw,
    fun _ hx hcomp ↦ (sgsSchedule_dominates_compatible hP hw hx hcomp).2⟩

/-- **Proposition 5 (`\label{pro:SGS-oco}`, zero optimality gap of `sgsSchedule`)**: for every
well-formed scheduling instance `P`, the optimality gap of `sgsSchedule P` is `0`. -/
theorem optimalityGap_sgsSchedule_eq_zero [Fintype V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed) :
    optimalityGap P (IsFeasibleOrder P) (sgsSchedule P) = 0 :=
  optimalityGap_eq_zero_of_isOrderCompatibleOCO hP
    (by rintro _ ⟨w, hw, rfl⟩; exact isFeasibleSchedule_sgsSchedule hP hw)
    (sgsSchedule_isOrderCompatibleOCO hP)

/-- **Proposition 5 (`\label{pro:SGS-oco}`, strict OCO of `sgsSchedule` under distinct same-pool
start times)**: if same-pool tasks receive pairwise distinct start times under `sgsSchedule P w`
for every `w ∈ B_f(P)`, then `sgsSchedule P` satisfies `IsStrictOCO`. -/
theorem sgsSchedule_isStrictOCO_of_strict [Fintype V] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] {P : Problem V C r} (hP : P.IsWellFormed)
    (hstrict : ∀ w : ScheduleOrder V C, IsFeasibleOrder P w →
      ∀ u v : V, u ≠ v → w.pool u = w.pool v →
        (sgsSchedule P w).start u ≠ (sgsSchedule P w).start v) :
    IsStrictOCO P (IsFeasibleOrder P) (sgsSchedule P) := by
  refine ⟨fun w hw ↦ ⟨w, hw, extractOrder_sgsSchedule_eq_of_strict hw (hstrict w hw)⟩,
    fun w hw x hx heq ↦ ?_⟩
  rw [extractOrder_sgsSchedule_eq_of_strict hw (hstrict w hw)] at heq
  have hcomp : IsOrderCompatible x w := heq ▸ isOrderCompatible_extractOrder x
  exact (sgsSchedule_dominates_compatible hP hw hx hcomp).2

/-- Attainment of global minimum makespan: on any well-formed finite scheduling instance `P`
admitting at least one feasible schedule, there exists an optimal feasible schedule `xStar`
attaining `makespan P xStar ≤ makespan P x` for every feasible `x` (and hence
`makespan P xStar = minMakespan P`). -/
theorem exists_optimal_feasibleSchedule [Fintype V] [DecidableEq C] [Finite C]
    {P : Problem V C r} (hP : P.IsWellFormed) (hfeas : ∃ x : Schedule V C, IsFeasibleSchedule P x) :
    ∃ xStar : Schedule V C, IsFeasibleSchedule P xStar ∧
      ∀ x : Schedule V C, IsFeasibleSchedule P x → makespan P xStar ≤ makespan P x := by
  classical
  let instF : Fintype {w : ScheduleOrder V C // IsScheduleOrder P w} :=
    @Fintype.ofFinite _ (finite_subtype_isScheduleOrder P)
  obtain ⟨linV, -⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hP.isAcyclic
  obtain ⟨x₀, hx₀⟩ := hfeas
  let w₀ := @extractOrder V C _ (Classical.decEq V) _ linV x₀
  have hw₀ : IsFeasibleOrder P w₀ :=
    @isFeasibleOrder_extractOrder V C r _ (Classical.decEq V) _ linV P x₀ hP hx₀
  let S : Finset {w : ScheduleOrder V C // IsScheduleOrder P w} :=
    (@Finset.univ _ instF).filter fun w ↦ IsFeasibleOrder P w.1
  have hSne : S.Nonempty := ⟨⟨w₀, hw₀.1⟩, Finset.mem_filter.mpr ⟨@Finset.mem_univ _ instF _, hw₀⟩⟩
  obtain ⟨wStar, hwStar_mem, hwStar_min⟩ :=
    Finset.exists_min_image S (fun w ↦ makespan P (sgsSchedule P w.1)) hSne
  have hwStar : IsFeasibleOrder P wStar.1 := (Finset.mem_filter.mp hwStar_mem).2
  refine ⟨sgsSchedule P wStar.1, isFeasibleSchedule_sgsSchedule hP hwStar, fun x hx ↦ ?_⟩
  let wx := @extractOrder V C _ (Classical.decEq V) _ linV x
  have hwx : IsFeasibleOrder P wx :=
    @isFeasibleOrder_extractOrder V C r _ (Classical.decEq V) _ linV P x hP hx
  have hcompx : IsOrderCompatible x wx :=
    @isOrderCompatible_extractOrder V C _ (Classical.decEq V) _ linV x
  have hmem_wx : (⟨wx, hwx.1⟩ : {w : ScheduleOrder V C // IsScheduleOrder P w}) ∈ S :=
    Finset.mem_filter.mpr ⟨@Finset.mem_univ _ instF _, hwx⟩
  exact (hwStar_min ⟨wx, hwx.1⟩ hmem_wx).trans (sgsSchedule_dominates_compatible hP hwx hx hcompx).2

end OrderCoveringOptimality

end Papers.arxiv_2603_23249
