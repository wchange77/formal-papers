module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssouf Emine, Alexandre Forel, Idriss
   Malek, Thibaut Vidal, "Free Lunch in the Forest: Functionally-Identical Pruning of Boosted
   Tree Ensembles", arXiv:2408.16167 (v1), https://arxiv.org/abs/2408.16167. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16167.Defs

import Mathlib.Tactic.Linarith

/-!
# Finite-Set Faithful Pruning: Margin Formulations, MILP, and $\ell_1$ Relaxation

Formalizes the finite-set pruning subproblems from Section 3.1 of
Emine, Forel, Malek, and Vidal (`arXiv:2408.16167v1`):

- Strict-inequality faithfulness constraints (`SatisfiesStrictFiniteMargins`) and linearized
  unit-margin constraints (`SatisfiesLinearFiniteMargins`), together with their positive-rescaling
  equivalence preserving $\ell_0$ support (`exists_linearMargins_of_strictMargins`).
- Exact minimal-size MILP formulation (`IsMILPFinitePrunerFeasible`, `IsMILPFinitePrunerOptimal`)
  minimizing active-learner indicators $u_m \in \{0, 1\}$ subject to $w_m \le W u_m$, and proof
  that optimal MILP solutions achieve the minimum $\ell_0$ support cardinality.
- Fast $\ell_1$-norm linear programming relaxation (`l1WeightNorm`, `IsLPFinitePrunerFeasible`,
  `IsLPFinitePrunerOptimal`) and guarantee that every feasible and optimal LP solution remains
  functionally identical to the original ensemble on the finite point set $\mathcal{D}$.
- Faithful pruner interface (`IsFaithfulPruner`) and canonical minimal-support realization
  (`canonicalMinimalPruner`).

## Main declarations

- `Papers.arxiv_2408_16167.SatisfiesStrictFiniteMargins`,
  `Papers.arxiv_2408_16167.SatisfiesLinearFiniteMargins`,
  `Papers.arxiv_2408_16167.isFunctionallyIdenticalOn_of_strictMargins`,
  `Papers.arxiv_2408_16167.isFunctionallyIdenticalOn_of_linearMargins`,
  `Papers.arxiv_2408_16167.exists_linearMargins_of_strictMargins`: strict and linearized
  finite-set faithfulness constraints and support-preserving rescaling equivalence.
- `Papers.arxiv_2408_16167.IsMILPFinitePrunerFeasible`,
  `Papers.arxiv_2408_16167.IsMILPFinitePrunerOptimal`,
  `Papers.arxiv_2408_16167.milpOptimal_achieves_minLinearSupport`: exact $\ell_0$ MILP pruner
  and optimality certificate.
- `Papers.arxiv_2408_16167.l1WeightNorm`, `Papers.arxiv_2408_16167.IsLPFinitePrunerFeasible`,
  `Papers.arxiv_2408_16167.IsLPFinitePrunerOptimal`,
  `Papers.arxiv_2408_16167.isFunctionallyIdenticalOn_of_lpOptimal`: $\ell_1$-norm LP relaxation
  and faithfulness guarantee.
- `Papers.arxiv_2408_16167.IsFaithfulPruner`,
  `Papers.arxiv_2408_16167.canonicalMinimalPruner`: pruner specification for FIPE.

## Source correspondence

Corresponds to `sections/3-prune.tex` (`arXiv:2408.16167v1`):

- `\label{subsec:finite-pruning}`: finite-set pruning setup on $\mathcal{D} \subset \mathcal{X}$.
- `\label{eq:finite-pruning-problem-cons}`: `SatisfiesStrictFiniteMargins`,
  `isFunctionallyIdenticalOn_of_strictMargins`.
- `\label{eq:finite-pruning-problem-cons-linear}`: `SatisfiesLinearFiniteMargins`,
  `isFunctionallyIdenticalOn_of_linearMargins`, `exists_linearMargins_of_strictMargins`.
- `\label{eq:finite-pruning-problem-integer}`: `IsMILPFinitePrunerFeasible`,
  `IsMILPFinitePrunerOptimal`, `supportCard_le_milpObjective_of_feasible`,
  `milpOptimal_achieves_minLinearSupport`.
- `\label{eq:finite-pruning-problem-relaxation}`: `l1WeightNorm`, `IsLPFinitePrunerFeasible`,
  `IsLPFinitePrunerOptimal`, `isFunctionallyIdenticalOn_of_lpFeasible`,
  `isFunctionallyIdenticalOn_of_lpOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16167

section FiniteMargins

variable {M C : ℕ} [NeZero C] {X : Type*}

/-- Strict finite-set faithfulness margin condition:
$w \ge 0$ and for every $x_i \in \mathcal{D}$ with $c_i = H(x_i; \alpha)$ and every class
$c \ne c_i$, $\sum_{m=1}^M w_m (h_m^{(c_i)}(x_i) - h_m^{(c)}(x_i)) > 0$. -/
def SatisfiesStrictFiniteMargins (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (w : Fin M → ℝ) : Prop :=
  (∀ m : Fin M, 0 ≤ w m) ∧
    ∀ x ∈ D, ∀ c : Fin C, c ≠ ensemblePredict h α x →
      0 < ∑ m : Fin M, w m * (h m x (ensemblePredict h α x) - h m x c)

/-- Definitional equality for `SatisfiesStrictFiniteMargins`. -/
lemma satisfiesStrictFiniteMargins_def (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (w : Fin M → ℝ) :
    SatisfiesStrictFiniteMargins h α D w =
      ((∀ m : Fin M, 0 ≤ w m) ∧
        ∀ x ∈ D, ∀ c : Fin C, c ≠ ensemblePredict h α x →
          0 < ∑ m : Fin M, w m * (h m x (ensemblePredict h α x) - h m x c)) := by
  unfold SatisfiesStrictFiniteMargins; rfl

/-- Unfolding equivalence for `SatisfiesStrictFiniteMargins`. -/
@[simp, grind =]
lemma satisfiesStrictFiniteMargins_iff (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (w : Fin M → ℝ) :
    SatisfiesStrictFiniteMargins h α D w ↔
      (∀ m : Fin M, 0 ≤ w m) ∧
        ∀ x ∈ D, ∀ c : Fin C, c ≠ ensemblePredict h α x →
          0 < ∑ m : Fin M, w m * (h m x (ensemblePredict h α x) - h m x c) := by
  unfold SatisfiesStrictFiniteMargins; rfl

/-- Linearized unit-margin faithfulness constraint: $w \ge 0$ and for every $x_i \in \mathcal{D}$
and $c \ne c_i$, $\sum_{m=1}^M w_m (h_m^{(c_i)}(x_i) - h_m^{(c)}(x_i)) \ge 1$. -/
def SatisfiesLinearFiniteMargins (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (w : Fin M → ℝ) : Prop :=
  (∀ m : Fin M, 0 ≤ w m) ∧
    ∀ x ∈ D, ∀ c : Fin C, c ≠ ensemblePredict h α x →
      1 ≤ ∑ m : Fin M, w m * (h m x (ensemblePredict h α x) - h m x c)

/-- Definitional equality for `SatisfiesLinearFiniteMargins`. -/
lemma satisfiesLinearFiniteMargins_def (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (w : Fin M → ℝ) :
    SatisfiesLinearFiniteMargins h α D w =
      ((∀ m : Fin M, 0 ≤ w m) ∧
        ∀ x ∈ D, ∀ c : Fin C, c ≠ ensemblePredict h α x →
          1 ≤ ∑ m : Fin M, w m * (h m x (ensemblePredict h α x) - h m x c)) := by
  unfold SatisfiesLinearFiniteMargins; rfl

/-- Unfolding equivalence for `SatisfiesLinearFiniteMargins`. -/
@[simp, grind =]
lemma satisfiesLinearFiniteMargins_iff (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (w : Fin M → ℝ) :
    SatisfiesLinearFiniteMargins h α D w ↔
      (∀ m : Fin M, 0 ≤ w m) ∧
        ∀ x ∈ D, ∀ c : Fin C, c ≠ ensemblePredict h α x →
          1 ≤ ∑ m : Fin M, w m * (h m x (ensemblePredict h α x) - h m x c) := by
  unfold SatisfiesLinearFiniteMargins; rfl

/-- Unit-margin constraints imply strict positive margins. -/
lemma satisfiesStrictFiniteMargins_of_linear {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ}
    {D : Finset X} {w : Fin M → ℝ} (hw : SatisfiesLinearFiniteMargins h α D w) :
    SatisfiesStrictFiniteMargins h α D w := by
  rw [satisfiesLinearFiniteMargins_iff] at hw
  rw [satisfiesStrictFiniteMargins_iff]
  exact ⟨hw.1, fun x hx c hc ↦ lt_of_lt_of_le zero_lt_one (hw.2 x hx c hc)⟩

/-- Any weight vector satisfying strict finite margins is functionally identical to $\alpha$ on
$\mathcal{D}$. -/
theorem isFunctionallyIdenticalOn_of_strictMargins {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ}
    {D : Finset X} {w : Fin M → ℝ} (hw : SatisfiesStrictFiniteMargins h α D w) :
    IsFunctionallyIdenticalOn (↑D) h α w := by
  rw [satisfiesStrictFiniteMargins_iff] at hw
  rw [isFunctionallyIdenticalOn_iff]
  intro x hx
  have hxD : x ∈ D := Finset.mem_coe.mp hx
  apply ensemblePredict_eq_of_strict
  intro c hc
  have hpos := hw.2 x hxD c hc
  have hsub : ∑ m : Fin M, w m * (h m x (ensemblePredict h α x) - h m x c) =
      ensembleClassScore h w x (ensemblePredict h α x) - ensembleClassScore h w x c := by
    simp only [ensembleClassScore_apply, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Any weight vector satisfying the linearized unit-margin constraints is functionally identical
to $\alpha$ on $\mathcal{D}$. -/
theorem isFunctionallyIdenticalOn_of_linearMargins {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ}
    {D : Finset X} {w : Fin M → ℝ} (hw : SatisfiesLinearFiniteMargins h α D w) :
    IsFunctionallyIdenticalOn (↑D) h α w :=
  isFunctionallyIdenticalOn_of_strictMargins (satisfiesStrictFiniteMargins_of_linear hw)

/-- Support-preserving rescaling equivalence (`sections/3-prune.tex:38`): any solution $w$ of
the strict-margin inequality system rescales to a
solution $w'$ of the linearized unit-margin system
with $\|w'\|_0 \le \|w\|_0$ (and equal support whenever active constraints exist). -/
theorem exists_linearMargins_of_strictMargins {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ}
    {D : Finset X} {w : Fin M → ℝ} (hw : SatisfiesStrictFiniteMargins h α D w) :
    ∃ w' : Fin M → ℝ, SatisfiesLinearFiniteMargins h α D w' ∧ supportCard w' ≤ supportCard w := by
  classical
  rw [satisfiesStrictFiniteMargins_iff] at hw
  let pairs : Finset (X × Fin C) :=
    (D ×ˢ (Finset.univ : Finset (Fin C))).filter fun p ↦ p.2 ≠ ensemblePredict h α p.1
  by_cases hemp : pairs.Nonempty
  · let margin : X × Fin C → ℝ := fun p ↦
      ∑ m : Fin M, w m * (h m p.1 (ensemblePredict h α p.1) - h m p.1 p.2)
    let vals : Finset ℝ := pairs.image margin
    have hvals : vals.Nonempty := hemp.image margin
    let δ : ℝ := vals.min' hvals
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      have hp' := Finset.mem_filter.mp hp
      have hxD : p.1 ∈ D := (Finset.mem_product.mp hp'.1).1
      exact hw.2 p.1 hxD p.2 hp'.2
    let γ : ℝ := 1 / δ
    have hγ_pos : 0 < γ := one_div_pos.mpr hδ_pos
    let w' : Fin M → ℝ := fun m ↦ γ * w m
    refine ⟨w', ?_, ?_⟩
    · rw [satisfiesLinearFiniteMargins_iff]
      refine ⟨fun m ↦ mul_nonneg (le_of_lt hγ_pos) (hw.1 m), ?_⟩
      intro x hxD c hc
      have hp : (x, c) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxD, Finset.mem_univ c⟩, hc⟩
      have hδ_le : δ ≤ margin (x, c) :=
        Finset.min'_le vals (margin (x, c)) (Finset.mem_image_of_mem margin hp)
      have hsum : ∑ m : Fin M, w' m * (h m x (ensemblePredict h α x) - h m x c) =
          γ * margin (x, c) := by
        simp only [w', margin, mul_assoc, ← Finset.mul_sum]
      rw [hsum]
      calc
        (1 : ℝ) = γ * δ := by simp [γ, ne_of_gt hδ_pos]
        _ ≤ γ * margin (x, c) := mul_le_mul_of_nonneg_left hδ_le (le_of_lt hγ_pos)
    · rw [supportCard_smul (ne_of_gt hγ_pos) w]
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine ⟨0, ?_, by simp⟩
    rw [satisfiesLinearFiniteMargins_iff]
    refine ⟨fun _ ↦ le_rfl, ?_⟩
    intro x hxD c hc
    have hp : (x, c) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxD, Finset.mem_univ c⟩, hc⟩
    rw [hemp] at hp
    exact absurd hp (Finset.notMem_empty _)

/-- If the original ensemble $\alpha \ge 0$ separates its predicted class strictly on $\mathcal{D}$,
then the linearized margin-1 pruning problem on $\mathcal{D}$ is guaranteed feasible. -/
theorem satisfiesLinearFiniteMargins_rescaled_self {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ}
    (hα : ∀ m : Fin M, 0 ≤ α m) (D : Finset X)
    (hstrict : ∀ x ∈ D, ∀ c : Fin C, c ≠ ensemblePredict h α x →
      ensembleClassScore h α x c < ensembleClassScore h α x (ensemblePredict h α x)) :
    ∃ w' : Fin M → ℝ, SatisfiesLinearFiniteMargins h α D w' ∧ supportCard w' ≤ supportCard α := by
  apply exists_linearMargins_of_strictMargins
  rw [satisfiesStrictFiniteMargins_iff]
  refine ⟨hα, fun x hxD c hc ↦ ?_⟩
  have hsub : ∑ m : Fin M, α m * (h m x (ensemblePredict h α x) - h m x c) =
      ensembleClassScore h α x (ensemblePredict h α x) - ensembleClassScore h α x c := by
    simp only [ensembleClassScore_apply, mul_sub, Finset.sum_sub_distrib]
  linarith [hstrict x hxD c hc]

end FiniteMargins

/-! ### Section 2: Minimal-Size MILP Pruner -/

section MILPPruner

variable {M C : ℕ} [NeZero C] {X : Type*}

/-- Feasibility predicate for the minimal-size MILP finite-set pruner: continuous weights $w \ge
0$, binary activation
indicators $u \in \{0, 1\}^M$, linking constraints $w_m \le W u_m$, and linearized unit margins on
$\mathcal{D}$. -/
def IsMILPFinitePrunerFeasible (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (W : ℝ) (w u : Fin M → ℝ) : Prop :=
  (∀ m : Fin M, 0 ≤ w m) ∧
    (∀ m : Fin M, u m = 0 ∨ u m = 1) ∧
    (∀ m : Fin M, w m ≤ W * u m) ∧
    SatisfiesLinearFiniteMargins h α D w

/-- Definitional equality for `IsMILPFinitePrunerFeasible`. -/
lemma isMILPFinitePrunerFeasible_def (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (W : ℝ) (w u : Fin M → ℝ) :
    IsMILPFinitePrunerFeasible h α D W w u =
      ((∀ m : Fin M, 0 ≤ w m) ∧
        (∀ m : Fin M, u m = 0 ∨ u m = 1) ∧
        (∀ m : Fin M, w m ≤ W * u m) ∧
        SatisfiesLinearFiniteMargins h α D w) := by
  unfold IsMILPFinitePrunerFeasible; rfl

/-- Unfolding equivalence for `IsMILPFinitePrunerFeasible`. -/
@[simp, grind =]
lemma isMILPFinitePrunerFeasible_iff (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (W : ℝ) (w u : Fin M → ℝ) :
    IsMILPFinitePrunerFeasible h α D W w u ↔
      (∀ m : Fin M, 0 ≤ w m) ∧
        (∀ m : Fin M, u m = 0 ∨ u m = 1) ∧
        (∀ m : Fin M, w m ≤ W * u m) ∧
        SatisfiesLinearFiniteMargins h α D w := by
  unfold IsMILPFinitePrunerFeasible; rfl

/-- Objective function $\sum_{m=1}^M u_m$ of the minimal-size MILP pruner. -/
def milpObjective (u : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, u m

/-- Definitional equality for `milpObjective`. -/
lemma milpObjective_def (u : Fin M → ℝ) :
    milpObjective u = ∑ m : Fin M, u m := by
  unfold milpObjective; rfl

/-- Evaluation formula for `milpObjective`. -/
@[simp, grind =]
lemma milpObjective_apply (u : Fin M → ℝ) :
    milpObjective u = ∑ m : Fin M, u m := by
  unfold milpObjective; rfl

/-- Optimality predicate for the minimal-size MILP finite-set pruner. -/
def IsMILPFinitePrunerOptimal (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (W : ℝ) (w u : Fin M → ℝ) : Prop :=
  IsMILPFinitePrunerFeasible h α D W w u ∧
    ∀ w' u' : Fin M → ℝ, IsMILPFinitePrunerFeasible h α D W w' u' →
      milpObjective u ≤ milpObjective u'

/-- Definitional equality for `IsMILPFinitePrunerOptimal`. -/
lemma isMILPFinitePrunerOptimal_def (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (W : ℝ) (w u : Fin M → ℝ) :
    IsMILPFinitePrunerOptimal h α D W w u =
      (IsMILPFinitePrunerFeasible h α D W w u ∧
        ∀ w' u' : Fin M → ℝ, IsMILPFinitePrunerFeasible h α D W w' u' →
          milpObjective u ≤ milpObjective u') := by
  unfold IsMILPFinitePrunerOptimal; rfl

/-- Unfolding equivalence for `IsMILPFinitePrunerOptimal`. -/
@[simp, grind =]
lemma isMILPFinitePrunerOptimal_iff (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (W : ℝ) (w u : Fin M → ℝ) :
    IsMILPFinitePrunerOptimal h α D W w u ↔
      IsMILPFinitePrunerFeasible h α D W w u ∧
        ∀ w' u' : Fin M → ℝ, IsMILPFinitePrunerFeasible h α D W w' u' →
          milpObjective u ≤ milpObjective u' := by
  unfold IsMILPFinitePrunerOptimal; rfl

/-- Every MILP-feasible weight vector is functionally identical to $\alpha$ on $\mathcal{D}$. -/
theorem isFunctionallyIdenticalOn_of_milpFeasible {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ}
    {D : Finset X} {W : ℝ} {w u : Fin M → ℝ}
    (hfeas : IsMILPFinitePrunerFeasible h α D W w u) :
    IsFunctionallyIdenticalOn (↑D) h α w := by
  rw [isMILPFinitePrunerFeasible_iff] at hfeas
  exact isFunctionallyIdenticalOn_of_linearMargins hfeas.2.2.2

/-- For any MILP-feasible pair $(w, u)$, the active learner count $\|w\|_0$ is bounded above by
the MILP objective $\sum_{m=1}^M u_m$. -/
theorem supportCard_le_milpObjective_of_feasible {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ}
    {D : Finset X} {W : ℝ} {w u : Fin M → ℝ}
    (hfeas : IsMILPFinitePrunerFeasible h α D W w u) :
    (supportCard w : ℝ) ≤ milpObjective u := by
  classical
  rw [isMILPFinitePrunerFeasible_iff] at hfeas
  have hsub : (Finset.univ.filter fun m : Fin M ↦ w m ≠ 0) ⊆
      (Finset.univ.filter fun m : Fin M ↦ u m = 1) := by
    intro m hm
    have hne : w m ≠ 0 := (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩
    rcases hfeas.2.1 m with hu0 | hu1
    · have hwle : w m ≤ 0 := by simpa [hu0] using hfeas.2.2.1 m
      have hwge : 0 ≤ w m := hfeas.1 m
      exact absurd (le_antisymm hwle hwge) hne
    · exact hu1
  have hcard_le : supportCard w ≤ (Finset.univ.filter fun m : Fin M ↦ u m = 1).card := by
    rw [supportCard_def]
    exact Finset.card_le_card hsub
  have hsum_eq : milpObjective u = ((Finset.univ.filter fun m : Fin M ↦ u m = 1).card : ℝ) := by
    rw [milpObjective_apply]
    have hite : ∀ m : Fin M, u m = if u m = 1 then (1 : ℝ) else 0 := by
      intro m
      rcases hfeas.2.1 m with hu0 | hu1
      · simp [hu0]
      · simp [hu1]
    calc
      ∑ m : Fin M, u m = ∑ m : Fin M, (if u m = 1 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun m _ ↦ hite m
      _ = ((Finset.univ.filter fun m : Fin M ↦ u m = 1).card : ℝ) := by
        simp
  rw [hsum_eq]
  exact Nat.cast_le.mpr hcard_le

/-- Exact $\ell_0$-minimality of the MILP pruner (`sections/3-prune.tex:63`): any optimal MILP
solution $(w^*, u^*)$ achieves minimum $\ell_0$ support size among all unit-margin faithful
weight vectors bounded above by $W$. -/
theorem milpOptimal_achieves_minLinearSupport {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ}
    {D : Finset X} {W : ℝ} {wStar uStar : Fin M → ℝ}
    (hopt : IsMILPFinitePrunerOptimal h α D W wStar uStar) {w' : Fin M → ℝ}
    (hw'_lin : SatisfiesLinearFiniteMargins h α D w') (hw'_bound : ∀ m : Fin M, w' m ≤ W) :
    supportCard wStar ≤ supportCard w' := by
  classical
  rw [isMILPFinitePrunerOptimal_iff] at hopt
  let u' : Fin M → ℝ := fun m ↦ if w' m ≠ 0 then 1 else 0
  have hu'_bin : ∀ m : Fin M, u' m = 0 ∨ u' m = 1 := by
    intro m
    simp only [u']
    split_ifs <;> simp
  have hu'_link : ∀ m : Fin M, w' m ≤ W * u' m := by
    intro m
    simp only [u']
    split_ifs with hne
    · simpa using hw'_bound m
    · push Not at hne
      simp [hne]
  have hw'_lin' := hw'_lin
  rw [satisfiesLinearFiniteMargins_iff] at hw'_lin'
  have hfeas' : IsMILPFinitePrunerFeasible h α D W w' u' := by
    rw [isMILPFinitePrunerFeasible_iff]
    exact ⟨hw'_lin'.1, hu'_bin, hu'_link, hw'_lin⟩
  have hobj_le : milpObjective uStar ≤ milpObjective u' := hopt.2 w' u' hfeas'
  have hobj_u' : milpObjective u' = (supportCard w' : ℝ) := by
    rw [milpObjective_apply, supportCard_def]
    simp [u', Finset.sum_ite]
  have hcard_le : (supportCard wStar : ℝ) ≤ (supportCard w' : ℝ) := by
    linarith [supportCard_le_milpObjective_of_feasible hopt.1]
  exact Nat.cast_le.mp hcard_le

end MILPPruner

/-! ### Section 3: $\ell_1$-Norm Linear Programming Relaxation -/

section LPPruner

variable {M C : ℕ} [NeZero C] {X : Type*}

/-- $\ell_1$ weight objective $\sum_{m=1}^M w_m$ for nonnegative weight vectors. -/
def l1WeightNorm (w : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, w m

/-- Definitional equality for `l1WeightNorm`. -/
lemma l1WeightNorm_def (w : Fin M → ℝ) :
    l1WeightNorm w = ∑ m : Fin M, w m := by
  unfold l1WeightNorm; rfl

/-- Evaluation formula for `l1WeightNorm`. -/
@[simp, grind =]
lemma l1WeightNorm_apply (w : Fin M → ℝ) :
    l1WeightNorm w = ∑ m : Fin M, w m := by
  unfold l1WeightNorm; rfl

/-- For nonnegative weights $w \ge 0$, `l1WeightNorm w` coincides with $\sum_{m=1}^M |w_m|$. -/
lemma l1WeightNorm_eq_sum_abs_of_nonneg {w : Fin M → ℝ} (hw : ∀ m : Fin M, 0 ≤ w m) :
    l1WeightNorm w = ∑ m : Fin M, |w m| := by
  simp only [l1WeightNorm_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [abs_of_nonneg (hw m)]

/-- Feasibility predicate for the $\ell_1$-norm LP finite-set pruner. -/
def IsLPFinitePrunerFeasible (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (w : Fin M → ℝ) : Prop :=
  SatisfiesLinearFiniteMargins h α D w

/-- Definitional equality for `IsLPFinitePrunerFeasible`. -/
lemma isLPFinitePrunerFeasible_def (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (w : Fin M → ℝ) :
    IsLPFinitePrunerFeasible h α D w = SatisfiesLinearFiniteMargins h α D w := by
  unfold IsLPFinitePrunerFeasible; rfl

/-- Unfolding equivalence for `IsLPFinitePrunerFeasible`. -/
@[simp, grind =]
lemma isLPFinitePrunerFeasible_iff (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (w : Fin M → ℝ) :
    IsLPFinitePrunerFeasible h α D w ↔ SatisfiesLinearFiniteMargins h α D w := by
  unfold IsLPFinitePrunerFeasible; rfl

/-- Optimality predicate for the $\ell_1$-norm LP finite-set pruner. -/
def IsLPFinitePrunerOptimal (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (w : Fin M → ℝ) : Prop :=
  IsLPFinitePrunerFeasible h α D w ∧
    ∀ w' : Fin M → ℝ, IsLPFinitePrunerFeasible h α D w' →
      l1WeightNorm w ≤ l1WeightNorm w'

/-- Definitional equality for `IsLPFinitePrunerOptimal`. -/
lemma isLPFinitePrunerOptimal_def (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (w : Fin M → ℝ) :
    IsLPFinitePrunerOptimal h α D w =
      (IsLPFinitePrunerFeasible h α D w ∧
        ∀ w' : Fin M → ℝ, IsLPFinitePrunerFeasible h α D w' →
          l1WeightNorm w ≤ l1WeightNorm w') := by
  unfold IsLPFinitePrunerOptimal; rfl

/-- Unfolding equivalence for `IsLPFinitePrunerOptimal`. -/
@[simp, grind =]
lemma isLPFinitePrunerOptimal_iff (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (D : Finset X) (w : Fin M → ℝ) :
    IsLPFinitePrunerOptimal h α D w ↔
      IsLPFinitePrunerFeasible h α D w ∧
        ∀ w' : Fin M → ℝ, IsLPFinitePrunerFeasible h α D w' →
          l1WeightNorm w ≤ l1WeightNorm w' := by
  unfold IsLPFinitePrunerOptimal; rfl

/-- Every feasible solution of the $\ell_1$-norm LP relaxation is guaranteed functionally identical
to the original ensemble on $\mathcal{D}$ (`sections/3-prune.tex:75`). -/
theorem isFunctionallyIdenticalOn_of_lpFeasible {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ}
    {D : Finset X} {w : Fin M → ℝ} (hfeas : IsLPFinitePrunerFeasible h α D w) :
    IsFunctionallyIdenticalOn (↑D) h α w := by
  rw [isLPFinitePrunerFeasible_iff] at hfeas
  exact isFunctionallyIdenticalOn_of_linearMargins hfeas

/-- Every optimal solution of the $\ell_1$-norm LP relaxation is guaranteed functionally identical
to the original ensemble on $\mathcal{D}$. -/
theorem isFunctionallyIdenticalOn_of_lpOptimal {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ}
    {D : Finset X} {w : Fin M → ℝ} (hopt : IsLPFinitePrunerOptimal h α D w) :
    IsFunctionallyIdenticalOn (↑D) h α w := by
  rw [isLPFinitePrunerOptimal_iff] at hopt
  exact isFunctionallyIdenticalOn_of_lpFeasible hopt.1

end LPPruner

/-! ### Section 4: Faithful Pruner Specification for FIPE -/

section PrunerSpec

variable {M C : ℕ} [NeZero C] {X : Type*}

/-- Specification of a faithful finite-set pruner component (`sections/3-prune.tex:12`): given any
finite set $\mathcal{D} \subset X$, it returns nonnegative weights $w \ge 0$ that are functionally
identical to $\alpha$ on $\mathcal{D}$. -/
def IsFaithfulPruner (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (pruner : Finset X → Fin M → ℝ) : Prop :=
  ∀ D : Finset X, (∀ m : Fin M, 0 ≤ pruner D m) ∧ IsFunctionallyIdenticalOn (↑D) h α (pruner D)

/-- Definitional equality for `IsFaithfulPruner`. -/
lemma isFaithfulPruner_def (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (pruner : Finset X → Fin M → ℝ) :
    IsFaithfulPruner h α pruner =
      ∀ D : Finset X,
        (∀ m : Fin M, 0 ≤ pruner D m) ∧ IsFunctionallyIdenticalOn (↑D) h α (pruner D) := by
  unfold IsFaithfulPruner; rfl

/-- Unfolding equivalence for `IsFaithfulPruner`. -/
@[simp, grind =]
lemma isFaithfulPruner_iff (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (pruner : Finset X → Fin M → ℝ) :
    IsFaithfulPruner h α pruner ↔
      ∀ D : Finset X,
        (∀ m : Fin M, 0 ≤ pruner D m) ∧ IsFunctionallyIdenticalOn (↑D) h α (pruner D) := by
  unfold IsFaithfulPruner; rfl

private theorem canonicalMinimalPruner_exists {h : Fin M → X → Fin C → ℝ}
    {α : Fin M → ℝ} (hα : ∀ m : Fin M, 0 ≤ α m) (D : Finset X) :
    ∃ k : ℕ, ∃ w : Fin M → ℝ,
      (∀ m, 0 ≤ w m) ∧ IsFunctionallyIdenticalOn (↑D) h α w ∧ supportCard w = k :=
  ⟨supportCard α, α, hα, isFunctionallyIdenticalOn_refl (↑D) h α, rfl⟩

/-- Canonical minimal-support finite-set pruner returning, for each finite subset $\mathcal{D}$, a
nonnegative weight vector $w$ of minimum $\ell_0$ support that is functionally identical to $\alpha$
on $\mathcal{D}$. -/
noncomputable def canonicalMinimalPruner (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (hα : ∀ m : Fin M, 0 ≤ α m) (D : Finset X) : Fin M → ℝ := by
  classical
  exact Classical.choose (Nat.find_spec (canonicalMinimalPruner_exists (h := h) hα D))

/-- `canonicalMinimalPruner` satisfies `IsFaithfulPruner`. -/
theorem canonicalMinimalPruner_isFaithfulPruner (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (hα : ∀ m : Fin M, 0 ≤ α m) :
    IsFaithfulPruner h α (canonicalMinimalPruner h α hα) := by
  rw [isFaithfulPruner_iff]
  intro D
  classical
  have hspec := Classical.choose_spec
    (Nat.find_spec (canonicalMinimalPruner_exists (h := h) hα D))
  exact ⟨hspec.1, hspec.2.1⟩

/-- `canonicalMinimalPruner` achieves minimal $\ell_0$ support size among all nonnegative weight
vectors faithful on $\mathcal{D}$. -/
theorem canonicalMinimalPruner_min_support (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (hα : ∀ m : Fin M, 0 ≤ α m) (D : Finset X) {w' : Fin M → ℝ}
    (hw'_nonneg : ∀ m : Fin M, 0 ≤ w' m)
    (hw'_faith : IsFunctionallyIdenticalOn (↑D) h α w') :
    supportCard (canonicalMinimalPruner h α hα D) ≤ supportCard w' := by
  classical
  have hspec := Classical.choose_spec
    (Nat.find_spec (canonicalMinimalPruner_exists (h := h) hα D))
  have hcard : supportCard (canonicalMinimalPruner h α hα D) =
      @Nat.find (fun k ↦ ∃ w : Fin M → ℝ,
        (∀ m, 0 ≤ w m) ∧ IsFunctionallyIdenticalOn (↑D) h α w ∧ supportCard w = k)
        (Classical.decPred _) (canonicalMinimalPruner_exists (h := h) hα D) := by
    simpa [canonicalMinimalPruner] using hspec.2.2
  rw [hcard]
  exact Nat.find_min' (canonicalMinimalPruner_exists (h := h) hα D) ⟨w', hw'_nonneg, hw'_faith, rfl⟩

end PrunerSpec

end Papers.arxiv_2408_16167
