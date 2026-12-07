module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanmin Li, Yury Demidovich, Peter
   Richtárik, "Parallel AI Agent Collaboration as Graph-Structured Distributed Block
   Optimization", arXiv:2610.30074 (v1), https://arxiv.org/abs/2610.30074. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30074.Defs
public import Papers.arxiv_2610_30074.Integration
public import Papers.arxiv_2610_30074.Tightness
public import Papers.arxiv_2610_30074.Convergence
public import Papers.arxiv_2610_30074.Examples
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Papers.arxiv_2610_30074.Allocation
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Joint Non-Vacuity Witness for Geometric Convergence

Constructs an explicit non-degenerate infinite-product probability space (`Ω = ℕ → Bool` under
`Measure.infinitePi` of fair Bernoulli(1/2) coin flips) jointly satisfying all hypotheses of
Theorem 5 (`geometricConvergence_safe` and `geometricConvergence_optimistic`) on the coupled
three-block objective `runningObj` (`G ≠ ⊥`, $\Lambda = 2$, $\eta = 1/2$, $\mu = 1/2$,
$\theta = 1/8$, initial gap $3 > 0$), from Hanmin Li, Yury Demidovich, and Peter Richtárik,
*Parallel AI Agent Collaboration as Graph-Structured Distributed Block Optimization*
(`arXiv:2610.30074v1`), using standard Lean axioms.

## Main declarations

- **Probability space and trajectory**: `witnessBernoulliHalf`, `witnessMeasure`,
  `witnessFiltration`, `witnessMatching`, `witnessSwappedMatching`, `witnessMatchProc`,
  `witnessMatchProb`, `witnessBestVal`, `witnessX`, `witnessY`, `witnessEta`,
  `witness_contractionFactor_eq`.
- **Joint non-vacuity witnesses**: `geometricConvergence_safe_jointWitness`,
  `geometricConvergence_optimistic_jointWitness`.

## Source correspondence

- `main.tex` (`sec:theory` `thm:rate` jointly instantiated on the
  coupled objective `eq:running`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_30074

open Finset
open MeasureTheory (Measure)
open scoped MeasureTheory

section JointWitness

/-- Bernoulli(1/2) probability measure on `Bool`. -/
noncomputable def witnessBernoulliHalf : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

theorem witnessBernoulliHalf_def :
    witnessBernoulliHalf =
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := by rfl

/-- Infinite product probability measure on `Ω := ℕ → Bool` of i.i.d. Bernoulli(1/2) flips. -/
noncomputable def witnessMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ witnessBernoulliHalf)

theorem witnessMeasure_def :
    witnessMeasure = Measure.infinitePi (fun _ : ℕ ↦ witnessBernoulliHalf) := by rfl

private instance instIsProbabilityMeasureWitnessBernoulliHalf :
    MeasureTheory.IsProbabilityMeasure witnessBernoulliHalf := by
  rw [witnessBernoulliHalf_def]; infer_instance

instance instIsProbabilityMeasureWitnessMeasure :
    MeasureTheory.IsProbabilityMeasure witnessMeasure := by
  rw [witnessMeasure_def]; infer_instance

/-- Two-coin-per-round filtration $\mathcal{H}_k = \sigma(\omega_0, \ldots, \omega_{2k-1})$. -/
def witnessFiltration :
    MeasureTheory.Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) where
  seq k := ⨆ j ∈ {j : ℕ | j < 2 * k},
    MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance
  mono' _ _ hle := iSup₂_le fun j hj ↦
    le_iSup₂_of_le j (lt_of_lt_of_le (Set.mem_ofPred_eq.mp hj) (Nat.mul_le_mul_left 2 hle)) le_rfl
  le' _ := iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le

theorem witnessFiltration_apply (k : ℕ) :
    witnessFiltration k = ⨆ j ∈ {j : ℕ | j < 2 * k},
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance := by rfl

/-- First perfect matching `{(0,0), (1,1), (2,2)}` on `Fin 3`. -/
def witnessMatching : Matching (Fin 3) (Fin 3) :=
  ⟨diagMatching (Fin 3), isMatching_diagMatching (Fin 3)⟩

theorem witnessMatching_def :
    witnessMatching = ⟨diagMatching (Fin 3), isMatching_diagMatching (Fin 3)⟩ := by rfl

/-- Swapped perfect matching `{(1,0), (0,1), (2,2)}` on `Fin 3`. -/
def witnessSwappedMatching : Matching (Fin 3) (Fin 3) :=
  ⟨{(1, 0), (0, 1), (2, 2)}, by
    rw [isMatching_def]
    refine ⟨fun p hp q hq heq ↦ ?_, fun p hp q hq heq ↦ ?_⟩ <;>
    · rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all⟩

theorem witnessSwappedMatching_def :
    witnessSwappedMatching.1 = ({(1, 0), (0, 1), (2, 2)} : Finset (Fin 3 × Fin 3)) := by rfl

theorem witnessMatching_ne_swapped : witnessMatching ≠ witnessSwappedMatching := by
  intro h
  have hmem : ((0 : Fin 3), (0 : Fin 3)) ∈ witnessMatching.1 := by
    rw [witnessMatching_def, mem_diagMatching_iff]
  rw [h, witnessSwappedMatching_def] at hmem; revert hmem; decide

/-- Randomized assignment process `M k ω` selecting `witnessMatching` vs
`witnessSwappedMatching` via coin `ω (2 * k)`. -/
def witnessMatchProc (k : ℕ) (ω : ℕ → Bool) : Matching (Fin 3) (Fin 3) :=
  if ω (2 * k) then witnessMatching else witnessSwappedMatching

theorem witnessMatchProc_def (k : ℕ) (ω : ℕ → Bool) :
    witnessMatchProc k ω = if ω (2 * k) then witnessMatching else witnessSwappedMatching := by
  rfl

/-- Assignment distribution `p` giving weight `1/2` to each of the two matchings. -/
noncomputable def witnessMatchProb (m : Matching (Fin 3) (Fin 3)) : ℝ :=
  if m = witnessMatching then 1 / 2 else if m = witnessSwappedMatching then 1 / 2 else 0

theorem witnessMatchProb_def (m : Matching (Fin 3) (Fin 3)) :
    witnessMatchProb m =
      if m = witnessMatching then 1 / 2 else if m = witnessSwappedMatching then 1 / 2 else 0 := by
  rfl

/-- Best single-block update on `runningObj` at state `z` and block `b`. -/
noncomputable def witnessBestVal (z : Fin 3 → Bool) (b : Fin 3) : Bool :=
  let _ := Classical.dec
    (runningObj (Function.update z b true) ≤ runningObj (Function.update z b false))
  if runningObj (Function.update z b true) ≤ runningObj (Function.update z b false) then
    true
  else false

theorem witnessBestVal_def (z : Fin 3 → Bool) (b : Fin 3) :
    witnessBestVal z b =
      let _ := Classical.dec
        (runningObj (Function.update z b true) ≤ runningObj (Function.update z b false))
      if runningObj (Function.update z b true) ≤ runningObj (Function.update z b false) then
        true
      else false := by rfl

private lemma singletonGain_witnessBestVal (z : Fin 3 → Bool) (b : Fin 3) :
    singletonGain runningObj z b (witnessBestVal z b) = blockImprove b runningObj z := by
  rw [singletonGain_def, blockImprove_def, blockMin_bool_eq, witnessBestVal_def]
  dsimp only; split_ifs with h
  · rw [min_eq_right h]
  · rw [min_eq_left (not_le.mp h).le]

/-- Coupled trajectory `witnessX k ω` generated by `safeCandidate` on `runningObj`. -/
noncomputable def witnessX : ℕ → (ℕ → Bool) → (Fin 3 → Bool)
  | 0, _ => zeroAssignment
  | k + 1, ω =>
      let Yk : Fin 3 → Fin 3 → Bool := fun _ b ↦
        if ω (2 * k + 1) then witnessBestVal (witnessX k ω) b else witnessX k ω b
      safeCandidate runningDecomp.inducedGraph runningObj (witnessX k ω)
        (witnessMatchProc k ω).1 Yk runningColoring.integralWeight

theorem witnessX_zero (ω : ℕ → Bool) : witnessX 0 ω = zeroAssignment := by rfl

/-- Agent proposals `witnessY k ω`: optimal move when `ω (2 * k + 1)` is `true`, else `x k ω b`. -/
noncomputable def witnessY (k : ℕ) (ω : ℕ → Bool) (_i b : Fin 3) : Bool :=
  if ω (2 * k + 1) then witnessBestVal (witnessX k ω) b else witnessX k ω b

theorem witnessY_def (k : ℕ) (ω : ℕ → Bool) (i b : Fin 3) :
    witnessY k ω i b =
      if ω (2 * k + 1) then witnessBestVal (witnessX k ω) b else witnessX k ω b := by rfl

theorem witnessX_succ_eq_safeCandidate (k : ℕ) (ω : ℕ → Bool) :
    witnessX (k + 1) ω =
      safeCandidate runningDecomp.inducedGraph runningObj (witnessX k ω)
        (witnessMatchProc k ω).1 (witnessY k ω) runningColoring.integralWeight := by rfl

/-- Uniform local solver quality parameter $\eta_{ib} = 1/2$. -/
noncomputable def witnessEta (_i _b : Fin 3) : ℝ := 1 / 2

theorem witnessEta_def (i b : Fin 3) : witnessEta i b = 1 / 2 := by rfl

private lemma measurable_top_of_finite {α β : Type*} (mα : MeasurableSpace α)
    [MeasurableSpace β] [Finite β] [MeasurableSingletonClass β] {f : α → β}
    (hf : @Measurable α β mα inferInstance f) : @Measurable α β mα ⊤ f :=
  fun s _ ↦ hf (Set.Finite.measurableSet (Set.toFinite s))

private lemma measurable_eval_witnessFiltration {j k : ℕ} (hjk : j < 2 * k) :
    @Measurable (ℕ → Bool) Bool (witnessFiltration k) ⊤ (fun ω ↦ ω j) := by
  have h1 : @Measurable (ℕ → Bool) Bool
      (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) inferInstance
      (fun ω ↦ ω j) := comap_measurable (fun ω : ℕ → Bool ↦ ω j)
  have h2 : MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance ≤
      witnessFiltration k := by
    rw [witnessFiltration_apply]
    exact le_iSup₂ (f := fun j (_ : j < 2 * k) ↦
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) j hjk
  exact measurable_top_of_finite (witnessFiltration k) (h1.mono h2 le_rfl)

private lemma measurable_top_pair {Ω α β : Type*} [Finite α] [Finite β]
    {m : MeasurableSpace Ω} {f : Ω → α} {g : Ω → β}
    (hf : @Measurable Ω α m ⊤ f) (hg : @Measurable Ω β m ⊤ g) :
    @Measurable Ω (α × β) m ⊤ (fun ω ↦ (f ω, g ω)) := by
  intro s _
  have hs : (fun ω ↦ (f ω, g ω)) ⁻¹' s = ⋃ p ∈ s, (f ⁻¹' {p.1} ∩ g ⁻¹' {p.2}) := by ext ω; simp
  rw [hs]
  exact MeasurableSet.biUnion s.toFinite.countable fun p _ ↦
    (hf MeasurableSpace.measurableSet_top).inter (hg MeasurableSpace.measurableSet_top)

private lemma witnessX_measurable (k : ℕ) :
    @Measurable (ℕ → Bool) (Fin 3 → Bool) (witnessFiltration k) ⊤ (witnessX k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      have hxk := ih.mono (witnessFiltration.mono (Nat.le_succ k)) le_rfl
      have h2k := measurable_eval_witnessFiltration (j := 2 * k) (k := k + 1) (by omega)
      have h2k1 := measurable_eval_witnessFiltration (j := 2 * k + 1) (k := k + 1) (by omega)
      let step : (Fin 3 → Bool) × Bool × Bool → (Fin 3 → Bool) := fun z ↦
        let Mz := if z.2.1 then witnessMatching else witnessSwappedMatching
        let Yz : Fin 3 → Fin 3 → Bool := fun _ b ↦ if z.2.2 then witnessBestVal z.1 b else z.1 b
        safeCandidate runningDecomp.inducedGraph runningObj z.1 Mz.1 Yz
          runningColoring.integralWeight
      have hcomp : witnessX (k + 1) =
          step ∘ (fun ω ↦ (witnessX k ω, ω (2 * k), ω (2 * k + 1))) := by
        ext ω b; rw [Function.comp_apply, witnessX_succ_eq_safeCandidate]; rfl
      rw [hcomp]
      exact (@measurable_from_top _ (Fin 3 → Bool) ⊤ _).comp
        (measurable_top_pair hxk (measurable_top_pair h2k h2k1))

private lemma witnessMatchProc_measurable (k : ℕ) :
    @Measurable (ℕ → Bool) (Matching (Fin 3) (Fin 3)) inferInstance ⊤ (witnessMatchProc k) := by
  have heval := measurable_top_of_finite (inferInstance : MeasurableSpace (ℕ → Bool))
    (measurable_pi_apply (2 * k))
  change @Measurable (ℕ → Bool) (Matching (Fin 3) (Fin 3)) inferInstance ⊤
    ((fun b : Bool ↦ if b then witnessMatching else witnessSwappedMatching) ∘ fun ω ↦ ω (2 * k))
  exact (@measurable_from_top _ (Matching (Fin 3) (Fin 3)) ⊤ _).comp heval

private lemma witnessY_measurable (k : ℕ) :
    @Measurable (ℕ → Bool) (Fin 3 → Fin 3 → Bool) inferInstance ⊤ (witnessY k) := by
  have hxk := (witnessX_measurable k).mono (witnessFiltration.le k) le_rfl
  have h2k1 := measurable_top_of_finite (inferInstance : MeasurableSpace (ℕ → Bool))
    (measurable_pi_apply (2 * k + 1))
  let combine : (Fin 3 → Bool) × Bool → (Fin 3 → Fin 3 → Bool) := fun z _ b ↦
    if z.2 then witnessBestVal z.1 b else z.1 b
  have hcomp : witnessY k = combine ∘ (fun ω ↦ (witnessX k ω, ω (2 * k + 1))) := by
    ext ω i b; rw [Function.comp_apply, witnessY_def]
  rw [hcomp]
  exact (@measurable_from_top _ (Fin 3 → Fin 3 → Bool) ⊤ _).comp (measurable_top_pair hxk h2k1)

private lemma witnessMatchProb_isProbDist : IsProbDist witnessMatchProb := by
  rw [isProbDist_def]
  refine ⟨fun m ↦ by rw [witnessMatchProb_def]; split_ifs <;> norm_num, ?_⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ witnessMatching),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨witnessMatching_ne_swapped.symm, Finset.mem_univ _⟩)]
  have hrest : ∑ m ∈ (Finset.univ.erase witnessMatching).erase witnessSwappedMatching,
      witnessMatchProb m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hm
      rw [witnessMatchProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm.2.1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm.1]
  rw [hrest, add_zero, witnessMatchProb_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    witnessMatchProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h witnessMatching_ne_swapped.symm,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  norm_num

private lemma witness_coord_indep_lt (n : ℕ) :
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance)
      (⨆ j ∈ {j : ℕ | j < n}, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance)
      witnessMeasure := by
  have hi : ProbabilityTheory.iIndep
      (fun j ↦ MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) witnessMeasure := by
    rw [witnessMeasure_def]
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) ↦ b)
      (fun _ ↦ measurable_id)
  have hle : ∀ j, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance ≤
      (inferInstance : MeasurableSpace (ℕ → Bool)) := fun j ↦ (measurable_pi_apply j).comap_le
  simpa [_root_.iSup_singleton] using ProbabilityTheory.indep_iSup_of_disjoint hle hi
    (S := ({n} : Set ℕ)) (T := {j : ℕ | j < n}) (Set.disjoint_singleton_left.mpr (lt_irrefl n))

private lemma witness_integral_eval_bernoulli (j : ℕ) (f : Bool → ℝ) :
    ∫ ω, f (ω j) ∂witnessMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have hmeas : AEMeasurable (fun ω : ℕ → Bool ↦ ω j) witnessMeasure :=
    (measurable_pi_apply j).aemeasurable
  have hf_meas : MeasureTheory.AEStronglyMeasurable f (witnessMeasure.map (fun ω ↦ ω j)) := by
    rw [witnessMeasure_def, Measure.infinitePi_map_eval, witnessBernoulliHalf_def]
    exact (ProbabilityTheory.integrable_bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ f).1
  rw [← MeasureTheory.integral_map hmeas hf_meas, witnessMeasure_def, Measure.infinitePi_map_eval,
    witnessBernoulliHalf_def, ProbabilityTheory.integral_bernoulliMeasure]
  change (1 / 2 : ℝ) * f true + (1 - 1 / 2 : ℝ) * f false = _
  ring

private lemma witness_condAssignDist :
    CondAssignDist witnessMeasure witnessFiltration witnessMatchProc witnessMatchProb := by
  classical
  rw [condAssignDist_def]
  intro k m
  let m1 : MeasurableSpace (ℕ → Bool) :=
    MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (2 * k)) inferInstance
  let g : Bool → ℝ := fun b ↦
    if (if b then witnessMatching else witnessSwappedMatching) = m then 1 else 0
  have hf_eq : (witnessMatchProc k ⁻¹' {m}).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ g (ω (2 * k)) := by
    ext ω; rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, witnessMatchProc_def]
    split_ifs <;> simp [g, *]
  have hf_sm : @MeasureTheory.StronglyMeasurable (ℕ → Bool) ℝ _ m1 (fun ω ↦ g (ω (2 * k))) :=
    (((@measurable_from_top Bool ℝ inferInstance g).comp
      (measurable_top_of_finite inferInstance measurable_id)).comp
        (comap_measurable (fun ω : ℕ → Bool ↦ ω (2 * k)))).stronglyMeasurable
  have hind : ProbabilityTheory.Indep m1 (witnessFiltration k) witnessMeasure := by
    rw [witnessFiltration_apply]; exact witness_coord_indep_lt (2 * k)
  have hce := MeasureTheory.condExp_indep_eq (m₁ := m1) (m₂ := witnessFiltration k)
    ((measurable_pi_apply (2 * k)).comap_le) (witnessFiltration.le k) hf_sm hind
  rw [hf_eq]
  refine hce.trans (Filter.EventuallyEq.of_eq ?_)
  ext ω; rw [witness_integral_eval_bernoulli, witnessMatchProb_def]
  by_cases hm0 : m = witnessMatching
  · subst hm0; simp [g, witnessMatching_ne_swapped.symm]
  · by_cases hm1 : m = witnessSwappedMatching
    · subst hm1; simp [g, witnessMatching_ne_swapped]
    · simp [g, hm0, hm1, Ne.symm hm0, Ne.symm hm1]

private lemma witness_condLocalImprove :
    CondLocalImprove witnessMeasure witnessFiltration witnessMatchProc witnessX witnessY
      runningObj witnessMatchProb witnessEta := by
  rw [condLocalImprove_def]
  intro k m _ i b _
  let m2k1 : MeasurableSpace (ℕ → Bool) :=
    MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (2 * k + 1)) inferInstance
  let 𝒢 : MeasurableSpace (ℕ → Bool) :=
    witnessFiltration k ⊔ MeasurableSpace.comap (witnessMatchProc k) ⊤
  have hM_le : MeasurableSpace.comap (witnessMatchProc k) ⊤ ≤
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (2 * k)) inferInstance := by
    rintro s ⟨t, _, rfl⟩
    refine ⟨{b' : Bool | (if b' then witnessMatching else witnessSwappedMatching) ∈ t},
      Set.Finite.measurableSet (Set.toFinite _), ?_⟩
    ext ω; simp [witnessMatchProc_def]
  have h𝒢_le : 𝒢 ≤ ⨆ j ∈ {j : ℕ | j < 2 * k + 1},
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance := by
    refine sup_le ?_ (hM_le.trans (le_iSup₂ (f := fun j (_ : j < 2 * k + 1) ↦
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) (2 * k) (by omega)))
    rw [witnessFiltration_apply]
    exact iSup₂_le fun j hj ↦
      le_iSup₂_of_le j (Nat.lt_succ_of_lt (Set.mem_ofPred_eq.mp hj)) le_rfl
  have hind : ProbabilityTheory.Indep m2k1 𝒢 witnessMeasure :=
    ProbabilityTheory.indep_of_indep_of_le_right (witness_coord_indep_lt (2 * k + 1)) h𝒢_le
  let cBool : Bool → ℝ := fun b' ↦ if b' then 1 else 0
  let C : (ℕ → Bool) → ℝ := fun ω ↦ cBool (ω (2 * k + 1))
  let D : (ℕ → Bool) → ℝ := fun ω ↦ blockImprove b runningObj (witnessX k ω)
  have hgain_eq : (fun ω' ↦ singletonGain runningObj (witnessX k ω') b (witnessY k ω' i b)) =
      C * D := by
    ext ω'; rw [Pi.mul_apply, witnessY_def]
    by_cases hcoin : ω' (2 * k + 1)
    · simp [C, D, cBool, hcoin, singletonGain_witnessBestVal]
    · simp [C, D, cBool, hcoin]
  have hC_sm : @MeasureTheory.StronglyMeasurable (ℕ → Bool) ℝ _ m2k1 C :=
    (((@measurable_from_top Bool ℝ inferInstance cBool).comp
      (measurable_top_of_finite inferInstance measurable_id)).comp
        (comap_measurable (fun ω : ℕ → Bool ↦ ω (2 * k + 1)))).stronglyMeasurable
  have h𝒢_mΩ : 𝒢 ≤ (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) :=
    sup_le (witnessFiltration.le k) (hM_le.trans (measurable_pi_apply (2 * k)).comap_le)
  have hX_meas_𝒢 : @Measurable (ℕ → Bool) (Fin 3 → Bool) 𝒢 ⊤ (witnessX k) :=
    (witnessX_measurable k).mono
      (le_sup_left : (witnessFiltration k : MeasurableSpace (ℕ → Bool)) ≤ 𝒢) le_rfl
  have hD_sm : @MeasureTheory.StronglyMeasurable (ℕ → Bool) ℝ _ 𝒢 D :=
    ((@measurable_from_top (Fin 3 → Bool) ℝ inferInstance
      (fun z ↦ blockImprove b runningObj z)).comp hX_meas_𝒢).stronglyMeasurable
  have hC_int : MeasureTheory.Integrable C witnessMeasure :=
    MeasureTheory.Integrable.of_bound
      (hC_sm.mono (measurable_pi_apply (2 * k + 1)).comap_le).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by by_cases h : ω (2 * k + 1) <;> simp [C, cBool, h])
  have hCD_int : MeasureTheory.Integrable (C * D) witnessMeasure := by
    refine MeasureTheory.Integrable.of_bound
      ((hC_sm.mono (measurable_pi_apply (2 * k + 1)).comap_le).mul
        (hD_sm.mono h𝒢_mΩ)).aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hD_le : |D ω| ≤ 3 := by
      have h0 := blockImprove_nonneg b runningObj (witnessX k ω)
      have hgap := (blockImprove_le_objGap b runningObj (witnessX k ω)).trans_eq
        (by rw [objGap_def, optVal_runningObj, sub_zero])
      have htop : runningObj (witnessX k ω) ≤ 3 := by
        rw [runningObj_def]; cases witnessX k ω 0 <;> cases witnessX k ω 1 <;>
          cases witnessX k ω 2 <;> norm_num
      rw [abs_of_nonneg h0]; exact hgap.trans htop
    by_cases h : ω (2 * k + 1)
    · simpa [C, D, cBool, h, Real.norm_eq_abs] using hD_le
    · simp [C, cBool, h]
  have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_right hD_sm hCD_int hC_int
  have hind_ce := MeasureTheory.condExp_indep_eq ((measurable_pi_apply (2 * k + 1)).comap_le)
    h𝒢_mΩ hC_sm hind
  have hC_mean : ∫ ω', C ω' ∂witnessMeasure = 1 / 2 := by
    dsimp only [C]; rw [witness_integral_eval_bernoulli]; norm_num [cBool]
  rw [hgain_eq]
  filter_upwards [hpull, hind_ce] with ω h1 h2 _
  rw [h1, Pi.mul_apply, h2, hC_mean, witnessEta_def]

private lemma witness_blockErrorBound :
    BlockErrorBound witnessMeasure witnessX runningObj (1 / 2) := by
  rw [blockErrorBound_def]
  refine ⟨⟨by norm_num, by norm_num⟩, fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_⟩
  rw [objGap_def, optVal_runningObj, sub_zero, Fin.sum_univ_three,
    blockImprove_def, blockImprove_def, blockImprove_def,
    blockMin_bool_eq, blockMin_bool_eq, blockMin_bool_eq, runningObj_def]
  cases hz0 : witnessX k ω 0 <;> cases hz1 : witnessX k ω 1 <;> cases hz2 : witnessX k ω 2 <;>
    simp only [Function.update_apply, hz0, hz1, hz2, runningObj_def] <;> norm_num

private lemma witness_singletonGain_nonneg (k : ℕ) (ω : ℕ → Bool) :
    ∀ pair ∈ (witnessMatchProc k ω).1,
      0 ≤ singletonGain runningObj (witnessX k ω) pair.2 (witnessY k ω pair.1 pair.2) := by
  intro pair _; rw [witnessY_def]
  by_cases hcoin : ω (2 * k + 1)
  · simp only [hcoin, ↓reduceIte, singletonGain_witnessBestVal]
    exact blockImprove_nonneg pair.2 runningObj (witnessX k ω)
  · simp only [hcoin, Bool.false_eq_true, ↓reduceIte, singletonGain_self, le_rfl]

theorem witness_contractionFactor_eq :
    contractionFactor (1 / 2) witnessEta witnessMatchProb runningDecomp.inducedGraph
      runningColoring.integralWeight = 1 / 8 := by
  have hcov : ∀ b : Fin 3, blockCoverage witnessEta witnessMatchProb b = 1 / 2 := by
    intro b
    rw [blockCoverage_eq_sum_matching_mem,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ witnessMatching),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨witnessMatching_ne_swapped.symm, Finset.mem_univ _⟩)]
    have hrest : ∑ m ∈ (Finset.univ.erase witnessMatching).erase witnessSwappedMatching,
        witnessMatchProb m * ∑ i : Fin 3, (if (i, b) ∈ m.1 then witnessEta i b else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hm
        rw [witnessMatchProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm.2.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm.1, zero_mul]
    have hp0 : witnessMatchProb witnessMatching = 1 / 2 := by
      rw [witnessMatchProb_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hp1 : witnessMatchProb witnessSwappedMatching = 1 / 2 := by
      rw [witnessMatchProb_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h witnessMatching_ne_swapped.symm,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hrest, add_zero, hp0, hp1]
    fin_cases b <;>
    · dsimp
      rw [Fin.sum_univ_three, Fin.sum_univ_three, witnessMatching_def, witnessSwappedMatching_def]
      simp [mem_diagMatching_iff, witnessEta_def]; norm_num
  have hmin : minCoverage witnessEta witnessMatchProb = 1 / 2 := by
    rw [minCoverage_def]; simp_rw [hcov]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  rw [contractionFactor_def, hmin, runningColoring_totalWeight]; norm_num

/-- **Joint non-vacuity witness for Theorem 5 (`geometricConvergence_safe`)**:
all hypotheses of `geometricConvergence_safe` hold jointly on `Ω = ℕ → Bool` with
`Measure.infinitePi` of Bernoulli(1/2) flips, coupled objective `runningObj` (`G ≠ ⊥`),
deterministic start `zeroAssignment` (`objGap = 3 > 0`), proper 2-coloring (`Λ = 2`),
`η = 1/2`, `μ = 1/2`, and `θ = 1/8`. -/
theorem geometricConvergence_safe_jointWitness :
    runningDecomp.IsDependencyCertificate runningDecomp.inducedGraph ∧
      runningDecomp.inducedGraph ≠ ⊥ ∧
      runningDecomp.inducedGraph.Adj 0 1 ∧
      runningDecomp.inducedGraph.IsFractionalColoring runningColoring.integralWeight ∧
      runningDecomp.inducedGraph.totalWeight runningColoring.integralWeight = 2 ∧
      witnessMeasure {ω : ℕ → Bool | ω 0 = true} = 1 / 2 ∧
      (∀ k, @Measurable (ℕ → Bool) (Fin 3 → Bool) (witnessFiltration k) ⊤ (witnessX k)) ∧
      (∀ k, @Measurable (ℕ → Bool) (Matching (Fin 3) (Fin 3)) inferInstance ⊤
        (witnessMatchProc k)) ∧
      (∀ k, @Measurable (ℕ → Bool) (Fin 3 → Fin 3 → Bool) inferInstance ⊤ (witnessY k)) ∧
      IsProbDist witnessMatchProb ∧
      CondAssignDist witnessMeasure witnessFiltration witnessMatchProc witnessMatchProb ∧
      (∀ i b, witnessEta i b ∈ Set.Icc (0 : ℝ) 1) ∧
      CondLocalImprove witnessMeasure witnessFiltration witnessMatchProc witnessX witnessY
        runningObj witnessMatchProb witnessEta ∧
      BlockErrorBound witnessMeasure witnessX runningObj (1 / 2) ∧
      (∀ k ω, ∀ pair ∈ (witnessMatchProc k ω).1,
        0 ≤ singletonGain runningObj (witnessX k ω) pair.2 (witnessY k ω pair.1 pair.2)) ∧
      (∀ k ω, witnessX (k + 1) ω =
        safeCandidate runningDecomp.inducedGraph runningObj (witnessX k ω)
          (witnessMatchProc k ω).1 (witnessY k ω) runningColoring.integralWeight) ∧
      (∀ ω, witnessX 0 ω = zeroAssignment) ∧
      objGap runningObj zeroAssignment = 3 ∧
      contractionFactor (1 / 2) witnessEta witnessMatchProb runningDecomp.inducedGraph
        runningColoring.integralWeight = 1 / 8 ∧
      ∀ K : ℕ, ∫ ω, objGap runningObj (witnessX K ω) ∂witnessMeasure ≤ (7 / 8 : ℝ) ^ K * 3 := by
  have hcert := runningDecomp.isDependencyCertificate_inducedGraph
  have hγ := runningColoring.isFractionalColoring_integralWeight
  have hη : ∀ i b, witnessEta i b ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ by
    rw [witnessEta_def]; exact ⟨by norm_num, by norm_num⟩
  have hevent0 : witnessMeasure {ω : ℕ → Bool | ω 0 = true} = 1 / 2 := by
    have hpre : {ω : ℕ → Bool | ω 0 = true} = (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {true} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
      witnessMeasure_def, Measure.infinitePi_map_eval, witnessBernoulliHalf_def,
      ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        rfl (by decide)]
    have hnn : unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = 2⁻¹ := by ext; norm_num
    rw [hnn, ENNReal.coe_inv two_ne_zero]; simp
  refine ⟨hcert, runningDecomp_inducedGraph_ne_bot, runningDecomp_inducedGraph_adj_01, hγ,
    runningColoring_totalWeight, hevent0, witnessX_measurable, witnessMatchProc_measurable,
    witnessY_measurable, witnessMatchProb_isProbDist, witness_condAssignDist, hη,
    witness_condLocalImprove, witness_blockErrorBound, witness_singletonGain_nonneg,
    witnessX_succ_eq_safeCandidate, witnessX_zero, objGap_runningObj_zeroAssignment,
    witness_contractionFactor_eq, fun K ↦ ?_⟩
  have hconv := geometricConvergence_safe runningDecomp hcert hγ witnessX_measurable
    witnessMatchProc_measurable witnessY_measurable witnessMatchProb_isProbDist
    witness_condAssignDist hη witness_condLocalImprove witness_blockErrorBound
    witness_singletonGain_nonneg witnessX_succ_eq_safeCandidate witnessX_zero K
  rw [witness_contractionFactor_eq, objGap_runningObj_zeroAssignment] at hconv
  norm_num at hconv; exact hconv

/-- **Joint non-vacuity witness for Theorem 5 (`geometricConvergence_optimistic`)**:
all hypotheses of `geometricConvergence_optimistic` hold jointly on the same coupled trajectory
`witnessX` (with `unionValid = fun _ _ ↦ False`). -/
theorem geometricConvergence_optimistic_jointWitness :
    (∀ k ω, witnessX (k + 1) ω =
      optimisticCandidate runningDecomp.inducedGraph runningObj (witnessX k ω)
        (witnessMatchProc k ω).1 (witnessY k ω) runningColoring.integralWeight False) ∧
      ∀ K : ℕ, ∫ ω, objGap runningObj (witnessX K ω) ∂witnessMeasure ≤ (7 / 8 : ℝ) ^ K * 3 := by
  have hrule : ∀ k ω, witnessX (k + 1) ω =
      optimisticCandidate runningDecomp.inducedGraph runningObj (witnessX k ω)
        (witnessMatchProc k ω).1 (witnessY k ω) runningColoring.integralWeight False := fun k ω ↦ by
    rw [witnessX_succ_eq_safeCandidate,
      optimisticCandidate_of_not_valid _ _ _ _ _ _ (not_false)]
  refine ⟨hrule, fun K ↦ ?_⟩
  have hcert := runningDecomp.isDependencyCertificate_inducedGraph
  have hγ := runningColoring.isFractionalColoring_integralWeight
  have hη : ∀ i b, witnessEta i b ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ by
    rw [witnessEta_def]; exact ⟨by norm_num, by norm_num⟩
  have hconv := geometricConvergence_optimistic runningDecomp hcert hγ witnessX_measurable
    witnessMatchProc_measurable witnessY_measurable witnessMatchProb_isProbDist
    witness_condAssignDist hη witness_condLocalImprove witness_blockErrorBound
    witness_singletonGain_nonneg hrule witnessX_zero K
  rw [witness_contractionFactor_eq, objGap_runningObj_zeroAssignment] at hconv
  norm_num at hconv; exact hconv

end JointWitness

end Papers.arxiv_2610_30074
