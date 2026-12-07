module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Becker, Holger Hermanns, "Stability
   Checking of Markov Jump Linear Systems via Probabilistic Temporal Logic (Extended Version)",
   arXiv:2606.24880, https://arxiv.org/abs/2606.24880. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24880.Defs
public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Computation Tree Logic (PCTL) for MJLS (`main.tex` Section 3)

This module formalizes Section 3 and the Appendix proofs (`thm:pctl-measurability`,
`lem:gmp-equiv-algo`, `thm:correctness-mc-boundedpctl`) of Lena Becker and Holger Hermanns,
*Stability Checking of Markov Jump Linear Systems via Probabilistic Temporal Logic (Extended
Version)* (`arXiv:2606.24880`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2606_24880.PCTLStateFormula`, `PCTLPathFormula`: PCTL state and path
  formulas parameterized over an arbitrary atomic-proposition type `AP`.
* `Papers.arxiv_2606_24880.PCTLStateFormula.IsPCTLMinus`: the step-bounded fragment `PCTL⁻`
  excluding unbounded until.
* `Papers.arxiv_2606_24880.BaseLabeling`: continuous convex-polytope labeling
  (`Cslib.Polyhedra.IsPolytope`) on `AP_x` and discrete mode labeling on `AP_θ`.
* `Papers.arxiv_2606_24880.SatState`, `SatPath`, `satSet`: PCTL semantics on an MJLS.
* `Papers.arxiv_2606_24880.MJLS.gmpUntilProb`, `MJLS.gmpUntilLimit`, `SatGMP`: GMP-lifted
  PCTL semantics `⊨_GMP` following Ramponi et al. (2010).
* `Papers.arxiv_2606_24880.MJLS.boundedUntilProb`, `mcSatSet`: step-bounded model-checking
  recursion `U_k` and bottom-up satisfaction-set computation for `PCTL⁻`.

## Main results

* `Papers.arxiv_2606_24880.measurableSet_pctlPath`: Theorem 2 (`thm:pctl-measurability`).
* `Papers.arxiv_2606_24880.satGMP_iff_satState`: Lemma 1 (`lem:gmp-equiv-algo`).
* `Papers.arxiv_2606_24880.satSet_eq_mcSatSet` (plus per-connective equations): Theorem 3
  (`thm:correctness-mc-boundedpctl`).
-/

public section

namespace Papers.arxiv_2606_24880

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix ENNReal

universe u

mutual
/-- PCTL state formulas over atomic propositions `AP` (`main.tex` Section 3). -/
inductive PCTLStateFormula (AP : Type u) : Type u
  /-- Constant truth `true`. -/
  | tt : PCTLStateFormula AP
  /-- Atomic proposition `a ∈ AP`. -/
  | atom : AP → PCTLStateFormula AP
  /-- Conjunction `Φ₁ ∧ Φ₂`. -/
  | and : PCTLStateFormula AP → PCTLStateFormula AP → PCTLStateFormula AP
  /-- Negation `¬ Φ`. -/
  | not : PCTLStateFormula AP → PCTLStateFormula AP
  /-- Probabilistic operator `P_J(φ)`. -/
  | prob : Set ℝ → PCTLPathFormula AP → PCTLStateFormula AP

/-- PCTL path formulas over atomic propositions `AP` (`main.tex` Section 3). -/
inductive PCTLPathFormula (AP : Type u) : Type u
  /-- Next operator `X Φ`. -/
  | next : PCTLStateFormula AP → PCTLPathFormula AP
  /-- Step-bounded until `Φ₁ U^{≤ k} Φ₂`. -/
  | boundedUntil : PCTLStateFormula AP → PCTLStateFormula AP → ℕ → PCTLPathFormula AP
  /-- Unbounded until `Φ₁ U Φ₂`. -/
  | unboundedUntil : PCTLStateFormula AP → PCTLStateFormula AP → PCTLPathFormula AP
end

mutual
/-- Predicate characterizing the step-bounded fragment `PCTL⁻` (excluding unbounded until). -/
def PCTLStateFormula.IsPCTLMinus {AP : Type u} : PCTLStateFormula AP → Prop
  | .tt => True
  | .atom _ => True
  | .and Φ₁ Φ₂ => Φ₁.IsPCTLMinus ∧ Φ₂.IsPCTLMinus
  | .not Φ => Φ.IsPCTLMinus
  | .prob _ φ => φ.IsPCTLMinus

/-- Predicate characterizing `PCTL⁻` path formulas (next and bounded until only). -/
def PCTLPathFormula.IsPCTLMinus {AP : Type u} : PCTLPathFormula AP → Prop
  | .next Φ => Φ.IsPCTLMinus
  | .boundedUntil Φ₁ Φ₂ _ => Φ₁.IsPCTLMinus ∧ Φ₂.IsPCTLMinus
  | .unboundedUntil _ _ => False
end

/-- Every atomic formula belongs to `PCTL⁻`. -/
theorem PCTLStateFormula.isPCTLMinus_atom {AP : Type u} (a : AP) :
    (PCTLStateFormula.atom a).IsPCTLMinus := by
  unfold PCTLStateFormula.IsPCTLMinus; trivial

/-- Bounded-until probability formulas built from `PCTL⁻` subformulas belong to `PCTL⁻`. -/
theorem PCTLStateFormula.isPCTLMinus_prob_boundedUntil {AP : Type u} (I : Set ℝ)
    {Φ₁ Φ₂ : PCTLStateFormula AP} (h₁ : Φ₁.IsPCTLMinus) (h₂ : Φ₂.IsPCTLMinus) (k : ℕ) :
    (PCTLStateFormula.prob I (.boundedUntil Φ₁ Φ₂ k)).IsPCTLMinus := by
  unfold PCTLStateFormula.IsPCTLMinus PCTLPathFormula.IsPCTLMinus
  exact ⟨h₁, h₂⟩

/-- Base atomic-proposition labeling for an MJLS: continuous propositions `APx` are labeled by
convex polytopes `Π_a ⊆ ℝ^n` (`Cslib.Polyhedra.IsPolytope`), and discrete propositions `APθ` by
a mode labeling `L_θ : Fin m → Set APθ` (`main.tex` Section 3). -/
structure BaseLabeling (m n : ℕ) (APx APθ : Type*) where
  /-- Convex polytope `Π_a ⊆ ℝ^n` assigned to each continuous proposition `a ∈ AP_x`. -/
  polytope : APx → Set (Fin n → ℝ)
  /-- Each continuous region `Π_a` is a convex polytope. -/
  isPolytope : ∀ a : APx, Cslib.Polyhedra.IsPolytope (polytope a)
  /-- Discrete propositions holding in each mode `θ`. -/
  modeLabel : Fin m → Set APθ

/-- State labeling `L(x, θ) = {a ∈ AP_x | x ∈ Π_a} ⊔ {a ∈ AP_θ | a ∈ L_θ(θ)}` induced by a
`BaseLabeling`. -/
def BaseLabeling.toStateLabeling {m n : ℕ} {APx APθ : Type*}
    (L : BaseLabeling m n APx APθ) : MJLSState m n → Set (APx ⊕ APθ) :=
  fun s ↦ {a | match a with
    | Sum.inl ax => s.1 ∈ L.polytope ax
    | Sum.inr aθ => aθ ∈ L.modeLabel s.2}

namespace MJLS

variable {m n : ℕ} (J : MJLS m n)

/-- Path-level next event `{π ∈ Paths(s) | π[1] ∈ S}`. -/
def nextEvent (s : MJLSState m n) (S : Set (MJLSState m n)) : Set (ℕ → MJLSState m n) :=
  {π ∈ J.infPaths s | π 1 ∈ S}

/-- Path-level step-bounded until event
`{π ∈ Paths(s) | ∃ j ≤ k, π[j] ∈ S₂ ∧ ∀ i < j, π[i] ∈ S₁}`. -/
def boundedUntilEvent (s : MJLSState m n) (S₁ S₂ : Set (MJLSState m n)) (k : ℕ) :
    Set (ℕ → MJLSState m n) :=
  {π ∈ J.infPaths s | ∃ j ≤ k, π j ∈ S₂ ∧ ∀ i < j, π i ∈ S₁}

/-- Path-level unbounded until event
`{π ∈ Paths(s) | ∃ j, π[j] ∈ S₂ ∧ ∀ i < j, π[i] ∈ S₁}`. -/
def untilEvent (s : MJLSState m n) (S₁ S₂ : Set (MJLSState m n)) : Set (ℕ → MJLSState m n) :=
  {π ∈ J.infPaths s | ∃ j : ℕ, π j ∈ S₂ ∧ ∀ i < j, π i ∈ S₁}

/-- Next events are measurable in `Σ^J` (finite union of length-1 cylinder sets). -/
theorem measurableSet_nextEvent (s : MJLSState m n) (S : Set (MJLSState m n)) :
    MeasurableSet[J.sigmaAlgebra] (J.nextEvent s S) := by
  classical
  let T : Finset (Fin m) :=
    Finset.univ.filter fun θ' ↦ 0 < J.transition s.2 θ' ∧ (J.stateMatrix s.2 *ᵥ s.1, θ') ∈ S
  have hEq : J.nextEvent s S =
      ⋃ θ' ∈ T, J.cylinder (fun i : Fin 2 ↦
        if i = 0 then s else (J.stateMatrix s.2 *ᵥ s.1, θ')) := by
    ext π
    simp only [nextEvent, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, T, Finset.mem_filter,
      Finset.mem_univ, true_and, J.mem_cylinder_iff, J.mem_infPaths_iff]
    constructor
    · rintro ⟨⟨h0, hvalid⟩, h1⟩
      have hstep0 := (J.isValidInfPath_iff π).mp hvalid 0
      rw [h0] at hstep0
      refine ⟨(π 1).2, ⟨hstep0.1, ?_⟩, hvalid, fun i ↦ ?_⟩
      · have hpi1 : (J.stateMatrix s.2 *ᵥ s.1, (π 1).2) = π 1 :=
          Prod.ext hstep0.2.symm rfl
        rwa [hpi1]
      · fin_cases i
        · simpa using h0
        · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
          exact Prod.ext hstep0.2 rfl
    · rintro ⟨θ', ⟨_, hmem⟩, hvalid, hcyl⟩
      have h0 : π 0 = s := by simpa using hcyl 0
      have h1 : π 1 = (J.stateMatrix s.2 *ᵥ s.1, θ') := by simpa using hcyl 1
      exact ⟨⟨h0, hvalid⟩, h1 ▸ hmem⟩
  rw [hEq]
  refine Finset.measurableSet_biUnion T fun θ' hθ' ↦ ?_
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hθ'
  refine J.measurableSet_cylinder ((J.isValidFinPath_iff _).mpr fun i ↦ ?_)
  fin_cases i
  simp [hθ'.1]

/-- Step-bounded until events are measurable in `Σ^J` (finite union of finite-path cylinders). -/
theorem measurableSet_boundedUntilEvent (s : MJLSState m n)
    (S₁ S₂ : Set (MJLSState m n)) (k : ℕ) :
    MeasurableSet[J.sigmaAlgebra] (J.boundedUntilEvent s S₁ S₂ k) := by
  classical
  have hEq : J.boundedUntilEvent s S₁ S₂ k =
      ⋃ j ∈ Finset.range (k + 1),
        ⋃ π₀ ∈ (J.finite_finPaths j s).toFinset.filter
            (fun π₀ ↦ π₀ (Fin.last j) ∈ S₂ ∧ ∀ i : Fin j, π₀ i.castSucc ∈ S₁),
          J.cylinder π₀ := by
    ext π
    simp only [boundedUntilEvent, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
      Finset.mem_range, Nat.lt_succ_iff, Finset.mem_filter, Set.Finite.mem_toFinset,
      J.mem_cylinder_iff, J.mem_infPaths_iff, J.mem_finPaths_iff]
    constructor
    · rintro ⟨⟨h0, hvalid⟩, j, hj, hS₂, hS₁⟩
      let π₀ : Fin (j + 1) → MJLSState m n := fun i ↦ π i.1
      have hfin : J.IsValidFinPath π₀ := (J.isValidFinPath_iff π₀).mpr fun i ↦
        (J.isValidInfPath_iff π).mp hvalid i.1
      refine ⟨j, hj, π₀, ⟨⟨h0, hfin⟩, hS₂, fun i ↦ hS₁ i.1 i.2⟩, hvalid, fun _ ↦ rfl⟩
    · rintro ⟨j, hj, π₀, ⟨⟨h0, _⟩, hS₂, hS₁⟩, hvalid, hcyl⟩
      refine ⟨⟨(hcyl 0).trans h0, hvalid⟩, j, hj, ?_, fun i hi ↦ ?_⟩
      · have hlast : π j = π₀ (Fin.last j) := hcyl (Fin.last j)
        rwa [hlast]
      · have hi' : π i = π₀ (⟨i, hi⟩ : Fin j).castSucc := hcyl (⟨i, hi⟩ : Fin j).castSucc
        rw [hi']
        exact hS₁ ⟨i, hi⟩
  rw [hEq]
  refine Finset.measurableSet_biUnion _ fun j _ ↦ Finset.measurableSet_biUnion _ fun π₀ hπ₀ ↦ ?_
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, J.mem_finPaths_iff] at hπ₀
  exact J.measurableSet_cylinder hπ₀.1.2

/-- Unbounded until events are measurable in `Σ^J` (countable union of step-bounded events). -/
theorem measurableSet_untilEvent (s : MJLSState m n) (S₁ S₂ : Set (MJLSState m n)) :
    MeasurableSet[J.sigmaAlgebra] (J.untilEvent s S₁ S₂) := by
  have hEq : J.untilEvent s S₁ S₂ = ⋃ k : ℕ, J.boundedUntilEvent s S₁ S₂ k := by
    ext π
    simp only [untilEvent, boundedUntilEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hinf, j, h2, h1⟩
      exact ⟨j, hinf, j, le_rfl, h2, h1⟩
    · rintro ⟨_, hinf, j, _, h2, h1⟩
      exact ⟨hinf, j, h2, h1⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun k ↦ J.measurableSet_boundedUntilEvent s S₁ S₂ k

/-- Measure of `nextEvent s S` equals `Q(s, S)`. -/
theorem pathMeasure_nextEvent_eq_gmpKernel (s : MJLSState m n) (S : Set (MJLSState m n)) :
    J.pathMeasure s (J.nextEvent s S) = J.gmpKernel s S := by
  classical
  let T : Finset (Fin m) :=
    Finset.univ.filter fun θ' ↦ 0 < J.transition s.2 θ' ∧ (J.stateMatrix s.2 *ᵥ s.1, θ') ∈ S
  let cyl : Fin m → Set (ℕ → MJLSState m n) :=
    fun θ' ↦ J.cylinder (fun i : Fin 2 ↦ if i = 0 then s else (J.stateMatrix s.2 *ᵥ s.1, θ'))
  have hEq : J.nextEvent s S = ⋃ θ' ∈ T, cyl θ' := by
    ext π
    simp only [nextEvent, cyl, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, T,
      Finset.mem_filter, Finset.mem_univ, true_and, J.mem_cylinder_iff, J.mem_infPaths_iff]
    constructor
    · rintro ⟨⟨h0, hvalid⟩, h1⟩
      have hstep0 := (J.isValidInfPath_iff π).mp hvalid 0
      rw [h0] at hstep0
      refine ⟨(π 1).2, ⟨hstep0.1, ?_⟩, hvalid, fun i ↦ ?_⟩
      · have hpi1 : (J.stateMatrix s.2 *ᵥ s.1, (π 1).2) = π 1 :=
          Prod.ext hstep0.2.symm rfl
        rwa [hpi1]
      · fin_cases i
        · simpa using h0
        · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
          exact Prod.ext hstep0.2 rfl
    · rintro ⟨θ', ⟨_, hmem⟩, hvalid, hcyl⟩
      have h0 : π 0 = s := by simpa using hcyl 0
      have h1 : π 1 = (J.stateMatrix s.2 *ᵥ s.1, θ') := by simpa using hcyl 1
      exact ⟨⟨h0, hvalid⟩, h1 ▸ hmem⟩
  have hdisj : Set.PairwiseDisjoint (T : Set (Fin m)) cyl := by
    intro θ₁ _ θ₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro π h₁ h₂
    have e1 : π 1 = (J.stateMatrix s.2 *ᵥ s.1, θ₁) := by
      simpa using ((J.mem_cylinder_iff _ π).mp h₁).2 1
    have e2 : π 1 = (J.stateMatrix s.2 *ᵥ s.1, θ₂) := by
      simpa using ((J.mem_cylinder_iff _ π).mp h₂).2 1
    exact hne (congrArg Prod.snd (e1.symm.trans e2))
  have hmeas : ∀ θ' ∈ T, MeasurableSet (cyl θ') := by
    intro θ' hθ'
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hθ'
    refine J.sigmaAlgebra_le_pi _
      (J.measurableSet_cylinder ((J.isValidFinPath_iff _).mpr fun i ↦ ?_))
    fin_cases i
    simp [hθ'.1]
  rw [hEq, measure_biUnion_finset hdisj hmeas, J.gmpKernel_apply_set]
  have hterm : ∀ θ' ∈ T, J.pathMeasure s (cyl θ') = ENNReal.ofReal (J.transition s.2 θ') := by
    intro θ' hθ'
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hθ'
    have hfin : (fun i : Fin 2 ↦ if i = 0 then s else (J.stateMatrix s.2 *ᵥ s.1, θ')) ∈
        J.finPaths 1 s := by
      rw [J.mem_finPaths_iff]
      refine ⟨rfl, (J.isValidFinPath_iff _).mpr fun i ↦ ?_⟩
      fin_cases i
      simp [hθ'.1]
    rw [J.pathMeasure_cylinder hfin]
    congr 1
    have hsnoc : (fun i : Fin 2 ↦
        (if i = 0 then s else (J.stateMatrix s.2 *ᵥ s.1, θ')).2) =
        Fin.snoc (α := fun _ ↦ Fin m) (fun _ : Fin 1 ↦ s.2) θ' := by
      funext i
      fin_cases i
      · simp
      · exact (Fin.snoc_last (α := fun _ ↦ Fin m) θ' (fun _ : Fin 1 ↦ s.2)).symm
    rw [hsnoc, J.modeProb_snoc, J.modeProb_zero, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hsum : ∑ θ' ∈ T, ENNReal.ofReal (J.transition s.2 θ') =
      ∑ θ' : Fin m, if θ' ∈ T then ENNReal.ofReal (J.transition s.2 θ') else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext θ'; simp
  rw [hsum]
  refine Finset.sum_congr rfl fun θ' _ ↦ ?_
  by_cases hmem : (J.stateMatrix s.2 *ᵥ s.1, θ') ∈ S
  · rw [Set.indicator_of_mem hmem, one_mul]
    by_cases hpos : 0 < J.transition s.2 θ'
    · simp [T, hpos, hmem]
    · have hzero : J.transition s.2 θ' = 0 :=
        le_antisymm (not_lt.mp hpos) (J.transition_nonneg _ _)
      simp [T, hzero]
  · rw [Set.indicator_of_notMem hmem, zero_mul]
    simp [T, hmem]

/-- Real-valued probability of `nextEvent s S`:
`Pr(X S) = ∑_{θ'} 1_S(A_θ x, θ') · P(θ, θ')`. -/
theorem pathMeasure_nextEvent_toReal (s : MJLSState m n) (S : Set (MJLSState m n)) :
    (J.pathMeasure s (J.nextEvent s S)).toReal =
      ∑ θ' : Fin m, S.indicator (fun _ ↦ (1 : ℝ)) (J.stateMatrix s.2 *ᵥ s.1, θ') *
        J.transition s.2 θ' := by
  rw [J.pathMeasure_nextEvent_eq_gmpKernel, J.gmpKernel_apply_set]
  have hne : ∀ θ' ∈ (Finset.univ : Finset (Fin m)),
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (J.stateMatrix s.2 *ᵥ s.1, θ') *
        ENNReal.ofReal (J.transition s.2 θ') ≠ ⊤ := by
    intro θ' _
    by_cases h : (J.stateMatrix s.2 *ᵥ s.1, θ') ∈ S
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  rw [ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun θ' _ ↦ ?_
  by_cases h : (J.stateMatrix s.2 *ᵥ s.1, θ') ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul, one_mul,
      ENNReal.toReal_ofReal (J.transition_nonneg _ _)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul, zero_mul,
      ENNReal.toReal_zero]

/-- GMP bounded-until probability recursion `V_k` from Ramponi et al. (2010) and `main.tex`
lines 994–1014. -/
noncomputable def gmpUntilProb (S₁ S₂ : Set (MJLSState m n)) : ℕ → MJLSState m n → ℝ
  | 0 => S₂.indicator (fun _ ↦ (1 : ℝ))
  | k + 1 => fun s ↦
      S₂.indicator (fun _ ↦ (1 : ℝ)) s +
        (S₁ \ S₂).indicator (fun _ ↦ (1 : ℝ)) s *
          ∫ ξ, gmpUntilProb S₁ S₂ k ξ ∂(J.gmpKernel s)

/-- Direct model-checking recursion `U_k` from Theorem 3 (`thm:correctness-mc-boundedpctl`,
`main.tex` lines 584–590). -/
noncomputable def boundedUntilProb (S₁ S₂ : Set (MJLSState m n)) : ℕ → MJLSState m n → ℝ
  | 0 => S₂.indicator (fun _ ↦ (1 : ℝ))
  | k + 1 => fun s ↦
      S₂.indicator (fun _ ↦ (1 : ℝ)) s +
        (S₁ \ S₂).indicator (fun _ ↦ (1 : ℝ)) s *
          ∑ θ' : Fin m, J.transition s.2 θ' *
            boundedUntilProb S₁ S₂ k (J.stateMatrix s.2 *ᵥ s.1, θ')

/-- The GMP integral recursion `V_k` coincides identically with the explicit MJLS recursion
`U_k`. -/
theorem gmpUntilProb_eq_boundedUntilProb (S₁ S₂ : Set (MJLSState m n)) (k : ℕ)
    (s : MJLSState m n) :
    J.gmpUntilProb S₁ S₂ k s = J.boundedUntilProb S₁ S₂ k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold gmpUntilProb boundedUntilProb
    rw [J.integral_gmpKernel]
    congr 2
    refine Finset.sum_congr rfl fun θ' _ ↦ ?_
    rw [ih]

/-- Both `V_k` and `U_k` equal the path probability of `boundedUntilEvent` (`main.tex` lines
995–1014 and 1044–1082). -/
theorem boundedUntilProb_eq_pathMeasure (S₁ S₂ : Set (MJLSState m n)) (k : ℕ)
    (s : MJLSState m n) :
    J.boundedUntilProb S₁ S₂ k s = (J.pathMeasure s (J.boundedUntilEvent s S₁ S₂ k)).toReal := by
  induction k generalizing s with
  | zero =>
    unfold boundedUntilProb
    by_cases h2 : s ∈ S₂
    · rw [Set.indicator_of_mem h2]
      have hEq : J.boundedUntilEvent s S₁ S₂ 0 = J.infPaths s := by
        ext π
        simp only [boundedUntilEvent, Set.mem_ofPred_eq, Nat.le_zero, exists_eq_left,
          not_lt_zero, IsEmpty.forall_iff, imp_true_iff, and_true]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        have h0 := ((J.mem_infPaths_iff s π).mp h).1
        rwa [h0]
      rw [hEq, J.pathMeasure_infPaths, ENNReal.toReal_one]
    · rw [Set.indicator_of_notMem h2]
      have hEq : J.boundedUntilEvent s S₁ S₂ 0 = ∅ := by
        ext π
        simp only [boundedUntilEvent, Set.mem_ofPred_eq, Nat.le_zero, exists_eq_left,
          not_lt_zero, IsEmpty.forall_iff, imp_true_iff, and_true, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hinf hmem
        have h0 := ((J.mem_infPaths_iff s π).mp hinf).1
        exact h2 (h0 ▸ hmem)
      rw [hEq, measure_empty, ENNReal.toReal_zero]
  | succ k ih =>
    unfold boundedUntilProb
    by_cases h2 : s ∈ S₂
    · have hnot : s ∉ S₁ \ S₂ := fun h ↦ h.2 h2
      rw [Set.indicator_of_mem h2, Set.indicator_of_notMem hnot, zero_mul, add_zero]
      have hEq : J.boundedUntilEvent s S₁ S₂ (k + 1) = J.infPaths s := by
        ext π
        simp only [boundedUntilEvent, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, 0, Nat.zero_le _, ?_, by simp⟩⟩
        have h0 := ((J.mem_infPaths_iff s π).mp h).1
        rwa [h0]
      rw [hEq, J.pathMeasure_infPaths, ENNReal.toReal_one]
    · by_cases h1 : s ∈ S₁
      · have h12 : s ∈ S₁ \ S₂ := ⟨h1, h2⟩
        rw [Set.indicator_of_notMem h2, Set.indicator_of_mem h12, zero_add, one_mul]
        let E : Set (ℕ → MJLSState m n) :=
          ⋃ θ' : Fin m, J.boundedUntilEvent (J.stateMatrix s.2 *ᵥ s.1, θ') S₁ S₂ k
        have hEmeas : MeasurableSet E :=
          MeasurableSet.iUnion fun θ' ↦
            J.sigmaAlgebra_le_pi _ (J.measurableSet_boundedUntilEvent _ S₁ S₂ k)
        have hAe : J.boundedUntilEvent s S₁ S₂ (k + 1) =ᵐ[J.pathMeasure s]
            {ω | (fun t ↦ ω (t + 1)) ∈ E} := by
          filter_upwards [J.pathMeasure_ae_mem_infPaths s] with ω hω
          have hω' := (J.mem_infPaths_iff s ω).mp hω
          change (ω ∈ J.boundedUntilEvent s S₁ S₂ (k + 1)) ↔ ((fun t ↦ ω (t + 1)) ∈ E)
          simp only [boundedUntilEvent, E, Set.mem_ofPred_eq, Set.mem_iUnion, J.mem_infPaths_iff]
          constructor
          · rintro ⟨_, j, hj, hj2, hlt1⟩
            cases j with
            | zero => exact absurd (hω'.1 ▸ hj2) h2
            | succ j' =>
              have hstep0 := (J.isValidInfPath_iff ω).mp hω'.2 0
              rw [hω'.1] at hstep0
              have hshiftValid : J.IsValidInfPath (fun t ↦ ω (t + 1)) :=
                (J.isValidInfPath_iff _).mpr fun t ↦ (J.isValidInfPath_iff ω).mp hω'.2 (t + 1)
              refine ⟨(ω 1).2, ⟨?_, hshiftValid⟩, j', Nat.le_of_succ_le_succ hj, hj2,
                fun i hi ↦ hlt1 (i + 1) (Nat.succ_lt_succ hi)⟩
              exact Prod.ext hstep0.2 rfl
          · rintro ⟨θ', ⟨_, _⟩, j', hj', hj2, hlt1⟩
            refine ⟨hω', j' + 1, Nat.succ_le_succ hj', hj2, fun i hi ↦ ?_⟩
            cases i with
            | zero => exact hω'.1.symm ▸ h1
            | succ i' => exact hlt1 i' (Nat.lt_of_succ_lt_succ hi)
        rw [measure_congr hAe, J.pathMeasure_step s hEmeas]
        have hslice : ∀ θ' : Fin m,
            J.pathMeasure (J.stateMatrix s.2 *ᵥ s.1, θ') E =
              J.pathMeasure (J.stateMatrix s.2 *ᵥ s.1, θ')
                (J.boundedUntilEvent (J.stateMatrix s.2 *ᵥ s.1, θ') S₁ S₂ k) := by
          intro θ'
          refine measure_congr ?_
          filter_upwards [J.pathMeasure_ae_mem_infPaths (J.stateMatrix s.2 *ᵥ s.1, θ')] with ω hω
          have hω' := (J.mem_infPaths_iff _ ω).mp hω
          change (ω ∈ E) ↔ (ω ∈ J.boundedUntilEvent (J.stateMatrix s.2 *ᵥ s.1, θ') S₁ S₂ k)
          simp only [E, Set.mem_iUnion, boundedUntilEvent, Set.mem_ofPred_eq, J.mem_infPaths_iff]
          constructor
          · rintro ⟨θ'', hinf'', hrest⟩
            have hθeq : θ'' = θ' := congrArg Prod.snd (hinf''.1.symm.trans hω'.1)
            subst hθeq
            exact ⟨hω', hrest⟩
          · intro h
            exact ⟨θ', h⟩
        simp_rw [hslice]
        have hne : ∀ θ' ∈ (Finset.univ : Finset (Fin m)),
            ENNReal.ofReal (J.transition s.2 θ') *
              J.pathMeasure (J.stateMatrix s.2 *ᵥ s.1, θ')
                (J.boundedUntilEvent (J.stateMatrix s.2 *ᵥ s.1, θ') S₁ S₂ k) ≠ ⊤ :=
          fun θ' _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
        rw [ENNReal.toReal_sum hne]
        refine Finset.sum_congr rfl fun θ' _ ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (J.transition_nonneg _ _), ih]
      · have hnot : s ∉ S₁ \ S₂ := fun h ↦ h1 h.1
        rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem hnot, zero_mul, add_zero]
        have hEq : J.boundedUntilEvent s S₁ S₂ (k + 1) = ∅ := by
          ext π
          simp only [boundedUntilEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and, not_exists]
          intro hinf j _ hj2 hlt1
          have h0 := ((J.mem_infPaths_iff s π).mp hinf).1
          cases j with
          | zero => exact h2 (h0 ▸ hj2)
          | succ j' => exact h1 (h0 ▸ hlt1 0 (Nat.zero_lt_succ j'))
        rw [hEq, measure_empty, ENNReal.toReal_zero]

/-- GMP unbounded-until limit `lim_{k → ∞} V_k(s)` (`main.tex` line 1017). -/
noncomputable def gmpUntilLimit (S₁ S₂ : Set (MJLSState m n)) (s : MJLSState m n) : ℝ :=
  limUnder atTop fun k ↦ J.gmpUntilProb S₁ S₂ k s

/-- `V_k(s)` converges to the unbounded-until path probability as `k → ∞` (`main.tex` lines
1015–1021). -/
theorem tendsto_gmpUntilProb_untilEvent (S₁ S₂ : Set (MJLSState m n)) (s : MJLSState m n) :
    Tendsto (fun k ↦ J.gmpUntilProb S₁ S₂ k s) atTop
      (𝓝 (J.pathMeasure s (J.untilEvent s S₁ S₂)).toReal) := by
  have hmono : Monotone fun k ↦ J.boundedUntilEvent s S₁ S₂ k := by
    intro k₁ k₂ hle π ⟨hinf, j, hj, h2, h1⟩
    exact ⟨hinf, j, le_trans hj hle, h2, h1⟩
  have hunion : (⋃ k : ℕ, J.boundedUntilEvent s S₁ S₂ k) = J.untilEvent s S₁ S₂ := by
    ext π
    simp only [Set.mem_iUnion, boundedUntilEvent, untilEvent, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hinf, j, _, h2, h1⟩ ↦ ⟨hinf, j, h2, h1⟩,
      fun ⟨hinf, j, h2, h1⟩ ↦ ⟨j, hinf, j, le_rfl, h2, h1⟩⟩
  have ht : Tendsto (fun k ↦ J.pathMeasure s (J.boundedUntilEvent s S₁ S₂ k)) atTop
      (𝓝 (J.pathMeasure s (J.untilEvent s S₁ S₂))) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  have htReal : Tendsto (fun k ↦ (J.pathMeasure s (J.boundedUntilEvent s S₁ S₂ k)).toReal) atTop
      (𝓝 (J.pathMeasure s (J.untilEvent s S₁ S₂)).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht
  refine htReal.congr fun k ↦ ?_
  rw [J.gmpUntilProb_eq_boundedUntilProb, J.boundedUntilProb_eq_pathMeasure]

/-- `gmpUntilLimit` equals the unbounded-until path probability. -/
theorem gmpUntilLimit_eq_pathMeasure (S₁ S₂ : Set (MJLSState m n)) (s : MJLSState m n) :
    J.gmpUntilLimit S₁ S₂ s = (J.pathMeasure s (J.untilEvent s S₁ S₂)).toReal :=
  (J.tendsto_gmpUntilProb_untilEvent S₁ S₂ s).limUnder_eq

end MJLS

section Semantics

variable {m n : ℕ} {AP : Type u} (J : MJLS m n) (L : MJLSState m n → Set AP)

mutual
/-- PCTL state satisfaction relation `(x, θ) ⊨ Φ` on an MJLS `J` (`main.tex` Section 3). -/
noncomputable def SatState (s : MJLSState m n) : PCTLStateFormula AP → Prop
  | .tt => True
  | .atom a => a ∈ L s
  | .and Φ₁ Φ₂ => SatState s Φ₁ ∧ SatState s Φ₂
  | .not Φ => ¬ SatState s Φ
  | .prob I φ => (J.pathMeasure s {π ∈ J.infPaths s | SatPath π φ}).toReal ∈ I

/-- PCTL path satisfaction relation `π ⊨ φ` on infinite paths `π ∈ S_J^ω` (`main.tex`
Section 3). -/
noncomputable def SatPath (π : ℕ → MJLSState m n) : PCTLPathFormula AP → Prop
  | .next Φ => SatState (π 1) Φ
  | .boundedUntil Φ₁ Φ₂ k => ∃ j ≤ k, SatState (π j) Φ₂ ∧ ∀ i < j, SatState (π i) Φ₁
  | .unboundedUntil Φ₁ Φ₂ => ∃ j : ℕ, SatState (π j) Φ₂ ∧ ∀ i < j, SatState (π i) Φ₁
end

/-- Satisfaction set `Sat(Φ) = {s ∈ S_J | s ⊨ Φ}` (`main.tex` Section 3). -/
noncomputable def satSet (Φ : PCTLStateFormula AP) : Set (MJLSState m n) :=
  {s | SatState J L s Φ}

/-- Membership characterization for atomic state formulas in `satSet`. -/
theorem mem_satSet_atom_iff (a : AP) (s : MJLSState m n) :
    s ∈ satSet J L (.atom a) ↔ a ∈ L s := by
  unfold satSet SatState
  rfl

/-- **Theorem 2 (`thm:pctl-measurability`)**: for every PCTL path formula `φ` and initial state
`s ∈ S_J`, the set `{π ∈ Paths(s) | π ⊨ φ}` is measurable in `Σ^J`. -/
theorem measurableSet_pctlPath (φ : PCTLPathFormula AP) (s : MJLSState m n) :
    MeasurableSet[J.sigmaAlgebra] {π ∈ J.infPaths s | SatPath J L π φ} := by
  cases φ with
  | next Φ =>
    exact J.measurableSet_nextEvent s (satSet J L Φ)
  | boundedUntil Φ₁ Φ₂ k =>
    exact J.measurableSet_boundedUntilEvent s (satSet J L Φ₁) (satSet J L Φ₂) k
  | unboundedUntil Φ₁ Φ₂ =>
    exact J.measurableSet_untilEvent s (satSet J L Φ₁) (satSet J L Φ₂)

/-- GMP-lifted PCTL satisfaction relation `(x, θ) ⊨_GMP Φ` from Ramponi et al. (2010) and
`main.tex` Section 3 (`lem:gmp-equiv-algo`). -/
noncomputable def SatGMP (s : MJLSState m n) : PCTLStateFormula AP → Prop
  | .tt => True
  | .atom a => a ∈ L s
  | .and Φ₁ Φ₂ => SatGMP s Φ₁ ∧ SatGMP s Φ₂
  | .not Φ => ¬ SatGMP s Φ
  | .prob I (.next Φ) => (J.gmpKernel s {t | SatGMP t Φ}).toReal ∈ I
  | .prob I (.boundedUntil Φ₁ Φ₂ k) =>
      J.gmpUntilProb {t | SatGMP t Φ₁} {t | SatGMP t Φ₂} k s ∈ I
  | .prob I (.unboundedUntil Φ₁ Φ₂) =>
      J.gmpUntilLimit {t | SatGMP t Φ₁} {t | SatGMP t Φ₂} s ∈ I

/-- **Lemma 1 (`lem:gmp-equiv-algo`)**: for every PCTL formula `Φ` and state `s ∈ S_J`,
`s ⊨_GMP Φ ↔ s ⊨ Φ`. -/
theorem satGMP_iff_satState (Φ : PCTLStateFormula AP) :
    ∀ s : MJLSState m n, SatGMP J L s Φ ↔ SatState J L s Φ := by
  cases Φ with
  | tt => intro _; rfl
  | atom a => intro _; rfl
  | and Φ₁ Φ₂ =>
    have ih₁ := satGMP_iff_satState Φ₁
    have ih₂ := satGMP_iff_satState Φ₂
    intro s
    exact and_congr (ih₁ s) (ih₂ s)
  | not Φ =>
    have ih := satGMP_iff_satState Φ
    intro s
    exact not_congr (ih s)
  | prob I φ =>
    cases φ with
    | next Φ =>
      have ih : ∀ t, SatGMP J L t Φ ↔ SatState J L t Φ := satGMP_iff_satState Φ
      intro s
      have hset : {t | SatGMP J L t Φ} = satSet J L Φ := Set.ext ih
      change (J.gmpKernel s {t | SatGMP J L t Φ}).toReal ∈ I ↔
        (J.pathMeasure s (J.nextEvent s (satSet J L Φ))).toReal ∈ I
      rw [hset, J.pathMeasure_nextEvent_eq_gmpKernel]
    | boundedUntil Φ₁ Φ₂ k =>
      have ih₁ : ∀ t, SatGMP J L t Φ₁ ↔ SatState J L t Φ₁ := satGMP_iff_satState Φ₁
      have ih₂ : ∀ t, SatGMP J L t Φ₂ ↔ SatState J L t Φ₂ := satGMP_iff_satState Φ₂
      intro s
      have hset₁ : {t | SatGMP J L t Φ₁} = satSet J L Φ₁ := Set.ext ih₁
      have hset₂ : {t | SatGMP J L t Φ₂} = satSet J L Φ₂ := Set.ext ih₂
      change J.gmpUntilProb {t | SatGMP J L t Φ₁} {t | SatGMP J L t Φ₂} k s ∈ I ↔
        (J.pathMeasure s (J.boundedUntilEvent s (satSet J L Φ₁) (satSet J L Φ₂) k)).toReal ∈ I
      rw [hset₁, hset₂, J.gmpUntilProb_eq_boundedUntilProb, J.boundedUntilProb_eq_pathMeasure]
    | unboundedUntil Φ₁ Φ₂ =>
      have ih₁ : ∀ t, SatGMP J L t Φ₁ ↔ SatState J L t Φ₁ := satGMP_iff_satState Φ₁
      have ih₂ : ∀ t, SatGMP J L t Φ₂ ↔ SatState J L t Φ₂ := satGMP_iff_satState Φ₂
      intro s
      have hset₁ : {t | SatGMP J L t Φ₁} = satSet J L Φ₁ := Set.ext ih₁
      have hset₂ : {t | SatGMP J L t Φ₂} = satSet J L Φ₂ := Set.ext ih₂
      change J.gmpUntilLimit {t | SatGMP J L t Φ₁} {t | SatGMP J L t Φ₂} s ∈ I ↔
        (J.pathMeasure s (J.untilEvent s (satSet J L Φ₁) (satSet J L Φ₂))).toReal ∈ I
      rw [hset₁, hset₂, J.gmpUntilLimit_eq_pathMeasure]

/-- Bottom-up satisfaction-set algorithm for `PCTL⁻` (`thm:correctness-mc-boundedpctl`,
`main.tex` lines 569–591). -/
noncomputable def mcSatSet : PCTLStateFormula AP → Set (MJLSState m n)
  | .tt => Set.univ
  | .atom a => {s | a ∈ L s}
  | .not Φ => Set.univ \ mcSatSet Φ
  | .and Φ₁ Φ₂ => mcSatSet Φ₁ ∩ mcSatSet Φ₂
  | .prob I (.next Φ) =>
      {s | ∑ θ' : Fin m, (mcSatSet Φ).indicator (fun _ ↦ (1 : ℝ)) (J.stateMatrix s.2 *ᵥ s.1, θ') *
        J.transition s.2 θ' ∈ I}
  | .prob I (.boundedUntil Φ₁ Φ₂ k) =>
      {s | J.boundedUntilProb (mcSatSet Φ₁) (mcSatSet Φ₂) k s ∈ I}
  | .prob _ (.unboundedUntil _ _) => ∅

/-- `Sat(true) = S_J`. -/
theorem satSet_tt : satSet J L .tt = Set.univ := by
  ext s; simp [satSet, SatState]

/-- `Sat(¬ Φ) = S_J \ Sat(Φ)`. -/
theorem satSet_not (Φ : PCTLStateFormula AP) :
    satSet J L (.not Φ) = Set.univ \ satSet J L Φ := by
  ext s; simp [satSet, SatState]

/-- `Sat(Φ₁ ∧ Φ₂) = Sat(Φ₁) ∩ Sat(Φ₂)`. -/
theorem satSet_and (Φ₁ Φ₂ : PCTLStateFormula AP) :
    satSet J L (.and Φ₁ Φ₂) = satSet J L Φ₁ ∩ satSet J L Φ₂ := by
  ext s; simp [satSet, SatState]

/-- `Sat(P_I(X Φ))` characterization from Theorem 3 (`thm:correctness-mc-boundedpctl`). -/
theorem satSet_prob_next (I : Set ℝ) (Φ : PCTLStateFormula AP) :
    satSet J L (.prob I (.next Φ)) =
      {s | ∑ θ' : Fin m, (satSet J L Φ).indicator (fun _ ↦ (1 : ℝ))
        (J.stateMatrix s.2 *ᵥ s.1, θ') * J.transition s.2 θ' ∈ I} := by
  ext s
  change (J.pathMeasure s (J.nextEvent s (satSet J L Φ))).toReal ∈ I ↔
    ∑ θ' : Fin m, (satSet J L Φ).indicator (fun _ ↦ (1 : ℝ))
      (J.stateMatrix s.2 *ᵥ s.1, θ') * J.transition s.2 θ' ∈ I
  rw [J.pathMeasure_nextEvent_toReal]

/-- `Sat(P_I(Φ₁ U^{≤ k} Φ₂))` characterization from Theorem 3 (`thm:correctness-mc-boundedpctl`). -/
theorem satSet_prob_boundedUntil (I : Set ℝ) (Φ₁ Φ₂ : PCTLStateFormula AP) (k : ℕ) :
    satSet J L (.prob I (.boundedUntil Φ₁ Φ₂ k)) =
      {s | J.boundedUntilProb (satSet J L Φ₁) (satSet J L Φ₂) k s ∈ I} := by
  ext s
  change (J.pathMeasure s (J.boundedUntilEvent s (satSet J L Φ₁) (satSet J L Φ₂) k)).toReal ∈ I ↔
    J.boundedUntilProb (satSet J L Φ₁) (satSet J L Φ₂) k s ∈ I
  rw [J.boundedUntilProb_eq_pathMeasure]

/-- Continuous atomic proposition case of Theorem 3 (`thm:correctness-mc-boundedpctl`):
`Sat(a) = Π_a × {1, ..., m}` for `a ∈ AP_x`. -/
theorem satSet_atom_cont {APx APθ : Type u} (BL : BaseLabeling m n APx APθ) (a : APx) :
    satSet J BL.toStateLabeling (.atom (Sum.inl a)) =
      BL.polytope a ×ˢ (Set.univ : Set (Fin m)) := by
  ext ⟨x, θ⟩
  simp [satSet, SatState, BaseLabeling.toStateLabeling]

/-- Discrete atomic proposition case of Theorem 3 (`thm:correctness-mc-boundedpctl`):
`Sat(a) = ℝ^n × {θ | a ∈ L_θ(θ)}` for `a ∈ AP_θ`. -/
theorem satSet_atom_disc {APx APθ : Type u} (BL : BaseLabeling m n APx APθ) (a : APθ) :
    satSet J BL.toStateLabeling (.atom (Sum.inr a)) =
      (Set.univ : Set (Fin n → ℝ)) ×ˢ {θ : Fin m | a ∈ BL.modeLabel θ} := by
  ext ⟨x, θ⟩
  simp [satSet, SatState, BaseLabeling.toStateLabeling]

/-- **Theorem 3 (`thm:correctness-mc-boundedpctl`)**: for every `PCTL⁻` formula `Φ`, the bottom-up
model-checking algorithm `mcSatSet` computes the exact satisfaction set `Sat(Φ)`. -/
theorem satSet_eq_mcSatSet (Φ : PCTLStateFormula AP) (hΦ : Φ.IsPCTLMinus) :
    satSet J L Φ = mcSatSet J L Φ := by
  cases Φ with
  | tt =>
    exact satSet_tt J L
  | atom a =>
    ext s; simp [satSet, SatState, mcSatSet]
  | not Φ =>
    rw [satSet_not, satSet_eq_mcSatSet Φ hΦ]
    rfl
  | and Φ₁ Φ₂ =>
    rw [satSet_and, satSet_eq_mcSatSet Φ₁ hΦ.1, satSet_eq_mcSatSet Φ₂ hΦ.2]
    rfl
  | prob I φ =>
    cases φ with
    | next Φ =>
      rw [satSet_prob_next, satSet_eq_mcSatSet Φ hΦ]
      rfl
    | boundedUntil Φ₁ Φ₂ k =>
      rw [satSet_prob_boundedUntil, satSet_eq_mcSatSet Φ₁ hΦ.1, satSet_eq_mcSatSet Φ₂ hΦ.2]
      rfl
    | unboundedUntil _ _ =>
      exact False.elim hΦ

end Semantics

end Papers.arxiv_2606_24880
