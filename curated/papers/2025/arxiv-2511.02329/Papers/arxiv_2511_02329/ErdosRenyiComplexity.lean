module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.Complexity
public import Papers.arxiv_2511_02329.TaabInitialization

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Kernel.IndepFun
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős–Rényi Random Graph and Independent Edge-Corruption Sample Complexity

This module constructs the canonical finite product probability space `erMeasure n p q` for the
Erdős–Rényi viewing graph $G(n, p)$ paired with independent edge corruptions of probability $q$,
connects `commonNeighborCount_lower_tail_le` (`eq:nij`) and `badCycleRatio_tail_le` (`eq:lambdaij`)
via `edge_badCycleRatio_tail_le` and `graph_badCycleRatio_union_tail_le`, proves the polynomial
high-probability exact-recovery sample complexity bound `taab_erdos_renyi_sample_complexity` under
the sharp connectivity regime $p \ge c_0 n^{-1/2} (\log n)^{3/4}$, and provides a fully coupled
non-vacuity witness `complexity_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2511_02329

open MeasureTheory ProbabilityTheory Real

/-! ### 1. Erdős–Rényi + Independent Edge-Corruption Probability Space -/

/-- Sample space of an `n`-vertex random viewing graph (`ω.1`) and independent edge-corruption
indicators (`ω.2`) indexed by unordered vertex pairs `Sym2 (Fin n)`. -/
abbrev erOmega (n : ℕ) : Type :=
  (Sym2 (Fin n) → Bool) × (Sym2 (Fin n) → Bool)

/-- Product probability measure on `erOmega n` where each unordered pair is present independently
with probability `p` and corrupted independently with probability `q`. -/
noncomputable def erMeasure (n : ℕ) (p q : unitInterval) : Measure (erOmega n) :=
  (Measure.pi fun _ : Sym2 (Fin n) ↦ bernoulliMeasure true false p).prod
    (Measure.pi fun _ : Sym2 (Fin n) ↦ bernoulliMeasure true false q)

private instance instIsProbabilityMeasureErMeasure (n : ℕ) (p q : unitInterval) :
    IsProbabilityMeasure (erMeasure n p q) := by
  unfold erMeasure
  infer_instance

/-- Random viewing graph `G(n, p)` induced by `ω : erOmega n`. -/
def erGraph {n : ℕ} (ω : erOmega n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ω.1 s(u, v) = true
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

instance instDecidableRelErGraph {n : ℕ} (ω : erOmega n) : DecidableRel (erGraph ω).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ω.1 s(u, v) = true))

/-- Clean edge finset of `erGraph ω` (edges present in `erGraph ω` with `ω.2 e = false`). -/
def erGoodEdges {n : ℕ} (ω : erOmega n) : Finset (Sym2 (Fin n)) :=
  (erGraph ω).edgeFinset.filter fun e ↦ ω.2 e = false

private lemma erGraph_badCommonNeighbors_eq {n : ℕ} (ω : erOmega n) (u v : Fin n) :
    badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u v =
      (commonNeighborsFinset (erGraph ω) u v).filter
        fun k ↦ ω.2 s(u, k) = true ∨ ω.2 s(v, k) = true := by
  ext k
  rw [mem_badCommonNeighborsFinset, Finset.mem_filter, mem_commonNeighborsFinset, and_assoc]
  refine and_congr_right fun huk ↦ and_congr_right fun hvk ↦ ?_
  simp only [erGoodEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, huk, hvk, true_and]
  cases ω.2 s(u, k) <;> cases ω.2 s(v, k) <;> decide

private lemma iIndepFun_pair_bool_pi {EIdx ι : Type*} [Fintype EIdx]
    {ν : EIdx → Measure Bool} [∀ e, IsProbabilityMeasure (ν e)]
    (a b : ι → EIdx) (target : Bool)
    (hab : ∀ k, a k ≠ b k)
    (hdisj : Pairwise fun k₁ k₂ ↦
      a k₁ ≠ a k₂ ∧ a k₁ ≠ b k₂ ∧ b k₁ ≠ a k₂ ∧ b k₁ ≠ b k₂) :
    ProbabilityTheory.iIndepFun
      (fun (k : ι) (ω : EIdx → Bool) ↦
        if ω (a k) = target ∧ ω (b k) = target then (1 : ℝ) else 0)
      (Measure.pi ν) := by
  classical
  let E : ι → Set (EIdx → Bool) := fun k ↦ {ω | ω (a k) = target ∧ ω (b k) = target}
  have hE_pi : ∀ t : Finset ι,
      (⋂ k ∈ t, E k) =
        Set.univ.pi (fun e : EIdx ↦
          if e ∈ t.biUnion (fun k ↦ ({a k, b k} : Finset EIdx))
          then ({target} : Set Bool) else Set.univ) := by
    intro t
    ext ω
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro h e
      by_cases he : e ∈ t.biUnion (fun k ↦ ({a k, b k} : Finset EIdx))
      · simp only [he, ↓reduceIte]
        rcases Finset.mem_biUnion.mp he with ⟨k, hk, hmem⟩
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact (h k hk).1
        · rw [Finset.mem_singleton.mp hmem']
          exact (h k hk).2
      · simp only [he, ↓reduceIte]
        exact Set.mem_univ _
    · intro h k hk
      have ha := h (a k)
      have hmem_a : a k ∈ t.biUnion (fun k ↦ ({a k, b k} : Finset EIdx)) :=
        Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_insert_self _ _⟩
      simp only [hmem_a, ↓reduceIte, Set.mem_singleton_iff] at ha
      have hb := h (b k)
      have hmem_b : b k ∈ t.biUnion (fun k ↦ ({a k, b k} : Finset EIdx)) :=
        Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      simp only [hmem_b, ↓reduceIte, Set.mem_singleton_iff] at hb
      exact ⟨ha, hb⟩
  have hE_meas : ∀ t : Finset ι,
      Measure.pi ν (⋂ k ∈ t, E k) =
        ∏ k ∈ t, (ν (a k) {target} * ν (b k) {target}) := by
    intro t
    let S : Finset EIdx := t.biUnion fun k ↦ ({a k, b k} : Finset EIdx)
    rw [hE_pi t, Measure.pi_pi]
    have hprod1 : (∏ e : EIdx, ν e (if e ∈ S then ({target} : Set Bool) else Set.univ)) =
        ∏ e ∈ S, ν e {target} := by
      have hite : ∀ e : EIdx,
          ν e (if e ∈ S then ({target} : Set Bool) else Set.univ) =
            if e ∈ S then ν e {target} else 1 := fun e ↦ by
        by_cases he : e ∈ S
        · simp only [he, ↓reduceIte]
        · simp only [he, ↓reduceIte, measure_univ]
      simp_rw [hite, Finset.prod_ite_mem, Finset.univ_inter]
    rw [hprod1, Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Finset.prod_pair (hab k)]
    · intro k₁ _ k₂ _ hne
      rcases hdisj hne with ⟨h11, h12, h21, h22⟩
      simp [Finset.disjoint_left, h11, h12, h21, h22]
  have hIndepSet : ProbabilityTheory.iIndepSet E (Measure.pi ν) := by
    rw [ProbabilityTheory.iIndepSet_iff_meas_biInter (fun _ ↦ MeasurableSet.of_discrete)]
    intro t
    rw [hE_meas t]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hsing := hE_meas {k}
    simpa using hsing.symm
  have hIndepInd : ProbabilityTheory.iIndepFun
      (fun k ↦ (E k).indicator fun _ ↦ (1 : ℝ)) (Measure.pi ν) :=
    hIndepSet.iIndepFun_indicator
  refine hIndepInd.congr fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  simp [E, Set.indicator_apply]

private lemma iIndepFun_fst_of_prod {Ω₁ Ω₂ ι : Type*}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {f : ι → Ω₁ → ℝ}
    (hf_indep : ProbabilityTheory.iIndepFun f μ₁) :
    ProbabilityTheory.iIndepFun (fun k (ω : Ω₁ × Ω₂) ↦ f k ω.1) (μ₁.prod μ₂) := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s S hS
  have hinter : (⋂ k ∈ s, (fun ω : Ω₁ × Ω₂ ↦ f k ω.1) ⁻¹' S k) =
      (⋂ k ∈ s, f k ⁻¹' S k) ×ˢ Set.univ := by
    ext ω
    simp
  have hpre : ∀ k, (fun ω : Ω₁ × Ω₂ ↦ f k ω.1) ⁻¹' S k = (f k ⁻¹' S k) ×ˢ Set.univ := by
    intro k
    ext ω
    simp
  rw [hinter, Measure.prod_prod, measure_univ, mul_one]
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hf_indep
  rw [hf_indep s hS]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [hpre k, Measure.prod_prod, measure_univ, mul_one]

private lemma iIndepFun_snd_of_cond_prod {Ω₁ Ω₂ ι : Type*}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {A : Set Ω₁} (hA_meas : MeasurableSet A) (hA0 : μ₁ A ≠ 0)
    {g : ι → Ω₂ → ℝ} (hg_meas : ∀ k, Measurable (g k))
    (hg_indep : ProbabilityTheory.iIndepFun g μ₂) :
    ProbabilityTheory.iIndepFun
      (fun k (ω : Ω₁ × Ω₂) ↦ g k ω.2) ((μ₁.prod μ₂)[|A ×ˢ Set.univ]) := by
  let ν : Measure (Ω₁ × Ω₂) := (μ₁.prod μ₂)[|A ×ˢ Set.univ]
  have hν_snd : ∀ B : Set Ω₂, MeasurableSet B → ν (Set.univ ×ˢ B) = μ₂ B := by
    intro B hB
    rw [ProbabilityTheory.cond_apply (hA_meas.prod MeasurableSet.univ),
      Measure.prod_prod, measure_univ, mul_one,
      Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, Measure.prod_prod,
      ← mul_assoc, ENNReal.inv_mul_cancel hA0 (measure_ne_top μ₁ A), one_mul]
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s S hS
  have hinter : (⋂ k ∈ s, (fun ω : Ω₁ × Ω₂ ↦ g k ω.2) ⁻¹' S k) =
      Set.univ ×ˢ (⋂ k ∈ s, g k ⁻¹' S k) := by
    ext ω
    simp
  have hpre : ∀ k, (fun ω : Ω₁ × Ω₂ ↦ g k ω.2) ⁻¹' S k = Set.univ ×ˢ (g k ⁻¹' S k) := by
    intro k
    ext ω
    simp
  rw [hinter, hν_snd _ (Finset.measurableSet_biInter s fun k hk ↦ (hg_meas k) (hS k hk))]
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hg_indep
  rw [hg_indep s hS]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [hpre k, hν_snd _ ((hg_meas k) (hS k hk))]

private lemma integral_snd_cond_prod {Ω₁ Ω₂ : Type*}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {A : Set Ω₁} (hA_meas : MeasurableSet A) (hA0 : μ₁ A ≠ 0)
    {g : Ω₂ → ℝ} (hg_meas : Measurable g) :
    ((μ₁.prod μ₂)[|A ×ˢ Set.univ])[fun ω ↦ g ω.2] = μ₂[g] := by
  let ν : Measure (Ω₁ × Ω₂) := (μ₁.prod μ₂)[|A ×ˢ Set.univ]
  have hmap : ν.map Prod.snd = μ₂ := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply measurable_snd hB]
    have hpre : Prod.snd ⁻¹' B = (Set.univ : Set Ω₁) ×ˢ B := by ext ω; simp
    rw [hpre, ProbabilityTheory.cond_apply (hA_meas.prod MeasurableSet.univ),
      Measure.prod_prod, measure_univ, mul_one,
      Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, Measure.prod_prod,
      ← mul_assoc, ENNReal.inv_mul_cancel hA0 (measure_ne_top μ₁ A), one_mul]
  have hInt : μ₂[g] = ν[fun ω ↦ g ω.2] := by
    rw [← hmap, integral_map measurable_snd.aemeasurable hg_meas.aestronglyMeasurable]
  exact hInt.symm

private lemma pair_sym2_disjoint {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (∀ k : ((Finset.univ.erase u).erase v), s(u, k.1) ≠ s(v, k.1)) ∧
      Pairwise fun k₁ k₂ : ((Finset.univ.erase u).erase v) ↦
        s(u, k₁.1) ≠ s(u, k₂.1) ∧ s(u, k₁.1) ≠ s(v, k₂.1) ∧
        s(v, k₁.1) ≠ s(u, k₂.1) ∧ s(v, k₁.1) ≠ s(v, k₂.1) := by
  refine ⟨fun k h ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩
  · have hkv : k.1 ≠ v := (Finset.mem_erase.mp k.2).1
    rcases Sym2.eq_iff.mp h with ⟨huv', _⟩ | ⟨_, hkv'⟩
    · exact huv huv'
    · exact hkv hkv'
  · have hk1u : k₁.1 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp k₁.2).2).1
    have hk1v : k₁.1 ≠ v := (Finset.mem_erase.mp k₁.2).1
    have hk2u : k₂.1 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp k₂.2).2).1
    have hk2v : k₂.1 ≠ v := (Finset.mem_erase.mp k₂.2).1
    have hval : k₁.1 ≠ k₂.1 := fun h ↦ hne (Subtype.ext h)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases Sym2.eq_iff.mp h with ⟨_, h12⟩ | ⟨_, h1u⟩
      · exact hval h12
      · exact hk1u h1u
    · rcases Sym2.eq_iff.mp h with ⟨huv', _⟩ | ⟨_, h1v⟩
      · exact huv huv'
      · exact hk1v h1v
    · rcases Sym2.eq_iff.mp h with ⟨hvu', _⟩ | ⟨_, h1u⟩
      · exact huv hvu'.symm
      · exact hk1u h1u
    · rcases Sym2.eq_iff.mp h with ⟨_, h12⟩ | ⟨_, h1v⟩
      · exact hval h12
      · exact hk1v h1v

private lemma integral_bernoulli_pair_true {EIdx : Type*} [Fintype EIdx]
    (p : unitInterval) {a b : EIdx} (hab : a ≠ b) :
    (∫ ω, (if ω a = true ∧ ω b = true then (1 : ℝ) else 0)
      ∂(Measure.pi fun _ : EIdx ↦ bernoulliMeasure true false p)) = (p : ℝ) ^ 2 := by
  classical
  let ν : EIdx → Measure Bool := fun _ ↦ bernoulliMeasure true false p
  let A : Set (EIdx → Bool) := {ω | ω a = true ∧ ω b = true}
  have hind : (fun ω : EIdx → Bool ↦ if ω a = true ∧ ω b = true then (1 : ℝ) else 0) =
      A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp [A, Set.indicator_apply]
  rw [hind, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def]
  have hA_pi : A = Set.univ.pi (fun e : EIdx ↦
      if e ∈ ({a, b} : Finset EIdx) then ({true} : Set Bool) else Set.univ) := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · rintro ⟨ha, hb⟩ e
      by_cases he : e ∈ ({a, b} : Finset EIdx)
      · simp only [he, ↓reduceIte]
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ha
        · rw [Finset.mem_singleton.mp he']
          exact hb
      · simp only [he, ↓reduceIte]
        exact Set.mem_univ _
    · intro h
      have ha := h a
      have hma : a ∈ ({a, b} : Finset EIdx) := Finset.mem_insert_self a _
      simp only [hma, ↓reduceIte, Set.mem_singleton_iff] at ha
      have hb := h b
      have hmb : b ∈ ({a, b} : Finset EIdx) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [hmb, ↓reduceIte, Set.mem_singleton_iff] at hb
      exact ⟨ha, hb⟩
  rw [hA_pi, Measure.pi_pi]
  have hprod :
      (∏ e : EIdx, ν e (if e ∈ ({a, b} : Finset EIdx) then ({true} : Set Bool) else Set.univ)) =
        ν a {true} * ν b {true} := by
    have hite : ∀ e : EIdx,
        ν e (if e ∈ ({a, b} : Finset EIdx) then ({true} : Set Bool) else Set.univ) =
          if e ∈ ({a, b} : Finset EIdx) then ν e {true} else 1 := fun e ↦ by
      by_cases he : e ∈ ({a, b} : Finset EIdx)
      · simp only [he, ↓reduceIte]
      · simp only [he, ↓reduceIte, measure_univ]
    simp_rw [hite, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pair hab]
  have htrue : (ν a {true}).toReal = (p : ℝ) ∧ (ν b {true}).toReal = (p : ℝ) := by
    have h1 : (ν a).real {true} = (p : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem p MeasurableSet.of_discrete
        (Set.mem_singleton true) (by decide)
    have h2 : (ν b).real {true} = (p : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem p MeasurableSet.of_discrete
        (Set.mem_singleton true) (by decide)
    simp only [Measure.real] at h1 h2
    exact ⟨h1, h2⟩
  rw [hprod, ENNReal.toReal_mul, htrue.1, ← sq]

private lemma integral_bernoulli_pair_false {EIdx : Type*} [Fintype EIdx]
    (q : unitInterval) {a b : EIdx} (hab : a ≠ b) :
    (∫ ω, (if ω a = false ∧ ω b = false then (1 : ℝ) else 0)
      ∂(Measure.pi fun _ : EIdx ↦ bernoulliMeasure true false q)) = (1 - (q : ℝ)) ^ 2 := by
  classical
  let ν : EIdx → Measure Bool := fun _ ↦ bernoulliMeasure true false q
  let A : Set (EIdx → Bool) := {ω | ω a = false ∧ ω b = false}
  have hind : (fun ω : EIdx → Bool ↦ if ω a = false ∧ ω b = false then (1 : ℝ) else 0) =
      A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp [A, Set.indicator_apply]
  rw [hind, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def]
  have hA_pi : A = Set.univ.pi (fun e : EIdx ↦
      if e ∈ ({a, b} : Finset EIdx) then ({false} : Set Bool) else Set.univ) := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · rintro ⟨ha, hb⟩ e
      by_cases he : e ∈ ({a, b} : Finset EIdx)
      · simp only [he, ↓reduceIte]
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ha
        · rw [Finset.mem_singleton.mp he']
          exact hb
      · simp only [he, ↓reduceIte]
        exact Set.mem_univ _
    · intro h
      have ha := h a
      have hma : a ∈ ({a, b} : Finset EIdx) := Finset.mem_insert_self a _
      simp only [hma, ↓reduceIte, Set.mem_singleton_iff] at ha
      have hb := h b
      have hmb : b ∈ ({a, b} : Finset EIdx) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [hmb, ↓reduceIte, Set.mem_singleton_iff] at hb
      exact ⟨ha, hb⟩
  rw [hA_pi, Measure.pi_pi]
  have hprod :
      (∏ e : EIdx, ν e (if e ∈ ({a, b} : Finset EIdx) then ({false} : Set Bool) else Set.univ)) =
        ν a {false} * ν b {false} := by
    have hite : ∀ e : EIdx,
        ν e (if e ∈ ({a, b} : Finset EIdx) then ({false} : Set Bool) else Set.univ) =
          if e ∈ ({a, b} : Finset EIdx) then ν e {false} else 1 := fun e ↦ by
      by_cases he : e ∈ ({a, b} : Finset EIdx)
      · simp only [he, ↓reduceIte]
      · simp only [he, ↓reduceIte, measure_univ]
    simp_rw [hite, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pair hab]
  have hfalse : (ν a {false}).toReal = 1 - (q : ℝ) ∧ (ν b {false}).toReal = 1 - (q : ℝ) := by
    have h1 : (ν a).real {false} = 1 - (q : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem q MeasurableSet.of_discrete
        (by decide) (Set.mem_singleton false)
    have h2 : (ν b).real {false} = 1 - (q : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem q MeasurableSet.of_discrete
        (by decide) (Set.mem_singleton false)
    simp only [Measure.real] at h1 h2
    exact ⟨h1, h2⟩
  rw [hprod, ENNReal.toReal_mul, hfalse.1, ← sq]

private lemma er_pair_badCycleRatio_tail_le {n : ℕ} (hn : 4 ≤ n) (p q : unitInterval)
    {c₁ sqrtLogN : ℝ} (hc1 : 0 ≤ c₁) (hlog : 0 < sqrtLogN)
    (hq : (q : ℝ) ≤ c₁ / sqrtLogN) {u v : Fin n} (huv : u ≠ v) :
    (erMeasure n p q).real
        {ω | (4 * c₁ / sqrtLogN) * ((commonNeighborsFinset (erGraph ω) u v).card : ℝ) ≤
          ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u v).card : ℝ)} ≤
      Real.exp (-(c₁ / (3 * sqrtLogN)) * (((n : ℝ) / 2) * (p : ℝ) ^ 2)) +
        2 * Real.exp (-(1 / 12 : ℝ) * (p : ℝ) ^ 2 * ((n : ℝ) / 2)) := by
  let S : Finset (Fin n) := (Finset.univ.erase u).erase v
  let s : Finset S := Finset.univ
  have hs_card : s.card = n - 2 := by
    change S.attach.card = n - 2
    rw [Finset.card_attach]
    dsimp [S]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  have hm_ge : (n : ℝ) / 2 ≤ (s.card : ℝ) := by
    rw [hs_card]
    have hle : n ≤ 2 * (n - 2) := by omega
    have hleR : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  let N_map : erOmega n → Finset S :=
    fun ω ↦ (commonNeighborsFinset (erGraph ω) u v).attach.map
      ⟨fun k ↦ ⟨k.1, by
        have hk := (mem_commonNeighborsFinset (erGraph ω) u v k.1).mp k.2
        exact Finset.mem_erase.mpr ⟨hk.2.ne.symm,
          Finset.mem_erase.mpr ⟨hk.1.ne.symm, Finset.mem_univ k.1⟩⟩⟩,
       fun k₁ k₂ h ↦ by cases k₁; cases k₂; injection h with h'; subst h'; rfl⟩
  have hN_card : ∀ ω, (N_map ω).card = (commonNeighborsFinset (erGraph ω) u v).card := fun ω ↦ by
    dsimp [N_map]
    rw [Finset.card_map, Finset.card_attach]
  have hN_mem : ∀ ω (k : S), k ∈ N_map ω ↔ k.1 ∈ commonNeighborsFinset (erGraph ω) u v :=
    fun ω k ↦ by
      dsimp [N_map]
      rw [Finset.mem_map]
      refine ⟨fun ⟨x, _, hEq⟩ ↦ ?_, fun hx ↦ ⟨⟨k.1, hx⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩⟩
      cases hEq
      exact x.2
  let X : S → erOmega n → ℝ :=
    fun k ω ↦ if ω.2 s(u, k.1) = true ∨ ω.2 s(v, k.1) = true then (1 : ℝ) else 0
  have hX_sum : ∀ ω,
      ∑ k ∈ N_map ω, X k ω =
        ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u v).card : ℝ) := fun ω ↦ by
    rw [erGraph_badCommonNeighbors_eq ω u v]
    dsimp [N_map, X]
    rw [Finset.sum_map]
    change (∑ x ∈ (commonNeighborsFinset (erGraph ω) u v).attach,
        if ω.2 s(u, x.1) = true ∨ ω.2 s(v, x.1) = true then (1 : ℝ) else 0) =
      ((Finset.filter (fun k ↦ ω.2 s(u, k) = true ∨ ω.2 s(v, k) = true)
        (commonNeighborsFinset (erGraph ω) u v)).card : ℝ)
    rw [Finset.sum_attach (commonNeighborsFinset (erGraph ω) u v)
      (fun k ↦ if ω.2 s(u, k) = true ∨ ω.2 s(v, k) = true then (1 : ℝ) else 0),
      Finset.sum_boole]
  let ν₁ : Sym2 (Fin n) → Measure Bool := fun _ ↦ bernoulliMeasure true false p
  let ν₂ : Sym2 (Fin n) → Measure Bool := fun _ ↦ bernoulliMeasure true false q
  have hμ_eq : erMeasure n p q = (Measure.pi ν₁).prod (Measure.pi ν₂) := rfl
  obtain ⟨hab, hdisj⟩ := pair_sym2_disjoint huv
  let Y_fst : S → (Sym2 (Fin n) → Bool) → ℝ :=
    fun k g ↦ if g s(u, k.1) = true ∧ g s(v, k.1) = true then (1 : ℝ) else 0
  have hY_fst_eq : ∀ (k : S) (ω : erOmega n),
      (if k ∈ N_map ω then (1 : ℝ) else 0) = Y_fst k ω.1 := fun k ω ↦ by
    have hku : u ≠ k.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1.symm
    have hkv : v ≠ k.1 := (Finset.mem_erase.mp k.2).1.symm
    have hiff : k ∈ N_map ω ↔ ω.1 s(u, k.1) = true ∧ ω.1 s(v, k.1) = true := by
      rw [hN_mem ω k, mem_commonNeighborsFinset]
      simp [erGraph, hku, hkv]
    by_cases hmem : k ∈ N_map ω
    · have hiff_mem := hiff.mp hmem
      simp only [hmem, ↓reduceIte, Y_fst, hiff_mem, and_self]
    · have hiff_not : ¬ (ω.1 s(u, k.1) = true ∧ ω.1 s(v, k.1) = true) :=
        fun h ↦ hmem (hiff.mpr h)
      simp only [hmem, ↓reduceIte, Y_fst, hiff_not]
  have hY_indep_fst : ProbabilityTheory.iIndepFun Y_fst (Measure.pi ν₁) :=
    iIndepFun_pair_bool_pi (fun k : S ↦ s(u, k.1)) (fun k : S ↦ s(v, k.1)) true hab hdisj
  have hY_indep : ProbabilityTheory.iIndepFun
      (fun k ω ↦ if k ∈ N_map ω then (1 : ℝ) else 0) (erMeasure n p q) := by
    have hcongr : (fun (k : S) (ω : erOmega n) ↦ if k ∈ N_map ω then (1 : ℝ) else 0) =
        fun (k : S) (ω : erOmega n) ↦ Y_fst k ω.1 := by
      ext k ω
      exact hY_fst_eq k ω
    rw [hcongr, hμ_eq]
    exact iIndepFun_fst_of_prod hY_indep_fst
  have hY_mean : ∑ k ∈ s, (erMeasure n p q)[fun ω ↦ if k ∈ N_map ω then (1 : ℝ) else 0] =
      (s.card : ℝ) * (p : ℝ) ^ 2 := by
    have hterm : ∀ k ∈ s,
        (erMeasure n p q)[fun ω ↦ if k ∈ N_map ω then (1 : ℝ) else 0] = (p : ℝ) ^ 2 := by
      intro k _
      have hfn : (fun ω : erOmega n ↦ if k ∈ N_map ω then (1 : ℝ) else 0) =
          fun ω : erOmega n ↦ Y_fst k ω.1 * (1 : ℝ) := by
        ext ω
        rw [hY_fst_eq k ω, mul_one]
      rw [hfn, hμ_eq, integral_prod_mul (Y_fst k) (fun _ ↦ (1 : ℝ)), integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one, mul_one]
      exact integral_bernoulli_pair_true p (hab k)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hX_clean_indep : ProbabilityTheory.iIndepFun
      (fun (k : S) (h : Sym2 (Fin n) → Bool) ↦
        if h s(u, k.1) = false ∧ h s(v, k.1) = false then (1 : ℝ) else 0)
      (Measure.pi ν₂) :=
    iIndepFun_pair_bool_pi (fun k : S ↦ s(u, k.1)) (fun k : S ↦ s(v, k.1)) false hab hdisj
  have hX_snd_indep : ProbabilityTheory.iIndepFun
      (fun (k : S) (h : Sym2 (Fin n) → Bool) ↦
        if h s(u, k.1) = true ∨ h s(v, k.1) = true then (1 : ℝ) else 0)
      (Measure.pi ν₂) := by
    have hcomp := hX_clean_indep.comp (fun _ (x : ℝ) ↦ 1 - x)
      (fun _ ↦ measurable_const.sub measurable_id)
    refine hcomp.congr fun k ↦ Filter.Eventually.of_forall fun h ↦ ?_
    dsimp only [Function.comp_apply]
    cases h1 : h s(u, k.1) <;> cases h2 : h s(v, k.1) <;> norm_num
  have hN_prod_eq : ∀ K : Finset S,
      {ω : erOmega n | N_map ω = K} =
        {g : Sym2 (Fin n) → Bool |
          s.filter (fun k ↦ g s(u, k.1) = true ∧ g s(v, k.1) = true) = K} ×ˢ Set.univ := by
    intro K
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, Finset.ext_iff,
      Finset.mem_filter, hN_mem ω, mem_commonNeighborsFinset]
    refine forall_congr' fun k ↦ ?_
    have hku : u ≠ k.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1.symm
    have hkv : v ≠ k.1 := (Finset.mem_erase.mp k.2).1.symm
    simp [s, erGraph, hku, hkv]
  have hX_cond_indep : ∀ K ∈ s.powerset,
      (1 / 2 : ℝ) * ((s.card : ℝ) * (p : ℝ) ^ 2) < (K.card : ℝ) →
      (erMeasure n p q) {ω | N_map ω = K} ≠ 0 →
      ProbabilityTheory.iIndepFun X ((erMeasure n p q)[|{ω | N_map ω = K}]) := by
    intro K _ _ hAK0
    let A_fst : Set (Sym2 (Fin n) → Bool) :=
      {g | s.filter (fun k ↦ g s(u, k.1) = true ∧ g s(v, k.1) = true) = K}
    have hA_fst0 : Measure.pi ν₁ A_fst ≠ 0 := by
      intro h0
      apply hAK0
      rw [hN_prod_eq K, hμ_eq, Measure.prod_prod, h0, zero_mul]
    rw [hN_prod_eq K, hμ_eq]
    exact iIndepFun_snd_of_cond_prod MeasurableSet.of_discrete hA_fst0
      (fun _ ↦ Measurable.of_discrete) hX_snd_indep
  have hX_cond_mean : ∀ K ∈ s.powerset,
      (1 / 2 : ℝ) * ((s.card : ℝ) * (p : ℝ) ^ 2) < (K.card : ℝ) →
      (erMeasure n p q) {ω | N_map ω = K} ≠ 0 →
      ∑ k ∈ K, ((erMeasure n p q)[|{ω | N_map ω = K}])[X k] ≤
        (K.card : ℝ) * (2 * (c₁ / sqrtLogN)) := by
    intro K _ _ hAK0
    let A_fst : Set (Sym2 (Fin n) → Bool) :=
      {g | s.filter (fun k ↦ g s(u, k.1) = true ∧ g s(v, k.1) = true) = K}
    have hA_fst0 : Measure.pi ν₁ A_fst ≠ 0 := by
      intro h0
      apply hAK0
      rw [hN_prod_eq K, hμ_eq, Measure.prod_prod, h0, zero_mul]
    have hterm : ∀ k ∈ K,
        ((erMeasure n p q)[|{ω | N_map ω = K}])[X k] ≤ 2 * (c₁ / sqrtLogN) := by
      intro k _
      let g : (Sym2 (Fin n) → Bool) → ℝ :=
        fun h ↦ if h s(u, k.1) = true ∨ h s(v, k.1) = true then (1 : ℝ) else 0
      have hcond_eq : ((erMeasure n p q)[|{ω | N_map ω = K}])[X k] = (Measure.pi ν₂)[g] := by
        rw [hN_prod_eq K, hμ_eq]
        exact integral_snd_cond_prod (g := g) MeasurableSet.of_discrete hA_fst0
          Measurable.of_discrete
      rw [hcond_eq]
      have hsub_fn : ∀ h : Sym2 (Fin n) → Bool,
          g h = (1 : ℝ) -
            (if h s(u, k.1) = false ∧ h s(v, k.1) = false then (1 : ℝ) else 0) := by
        intro h
        dsimp [g]
        cases h1 : h s(u, k.1) <;> cases h2 : h s(v, k.1) <;> norm_num
      simp_rw [hsub_fn]
      rw [integral_sub (integrable_const 1) Integrable.of_finite, integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
        integral_bernoulli_pair_false q (hab k)]
      exact (corruptedWedgeProb_le q.2.1).trans (mul_le_mul_of_nonneg_left hq zero_le_two)
    calc ∑ k ∈ K, ((erMeasure n p q)[|{ω | N_map ω = K}])[X k]
        ≤ ∑ _k ∈ K, (2 * (c₁ / sqrtLogN)) := Finset.sum_le_sum hterm
      _ = (K.card : ℝ) * (2 * (c₁ / sqrtLogN)) := by simp
  have hedge := edge_badCycleRatio_tail_le (s := s) N_map (fun _ ↦ Finset.subset_univ _)
    (fun _ _ ↦ MeasurableSet.of_discrete) X
    (fun _ _ ↦ (Measurable.of_discrete : Measurable _).aemeasurable)
    (fun _ _ ↦ Filter.Eventually.of_forall fun ω ↦ by dsimp [X]; split_ifs <;> norm_num)
    (sq_nonneg (p : ℝ)) hc1 hlog hY_indep hY_mean hX_cond_indep hX_cond_mean
  have hset_eq :
      {ω : erOmega n |
          (4 * c₁ / sqrtLogN) * ((commonNeighborsFinset (erGraph ω) u v).card : ℝ) ≤
            ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u v).card : ℝ)} =
        {ω : erOmega n |
          (4 * c₁ / sqrtLogN) * ((N_map ω).card : ℝ) ≤ ∑ k ∈ N_map ω, X k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hN_card ω, hX_sum ω]
  rw [hset_eq]
  refine hedge.trans (add_le_add (Real.exp_le_exp.mpr ?_) (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) zero_le_two))
  · have hrate_nn : 0 ≤ c₁ / (3 * sqrtLogN) := by positivity
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm_ge (sq_nonneg (p : ℝ))) hrate_nn
    linarith
  · have hrate_nn : 0 ≤ (1 / 12 : ℝ) * (p : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hm_ge hrate_nn
    linarith

private lemma card_offDiag_sym2_le_sq (n : ℕ) :
    (((Finset.univ : Finset (Sym2 (Fin n))).filter fun e ↦ ¬ e.IsDiag).card : ℝ) ≤
      (n : ℝ) ^ 2 := by
  have hnat : ((Finset.univ : Finset (Sym2 (Fin n))).filter fun e ↦ ¬ e.IsDiag).card ≤
      n ^ 2 := by
    calc ((Finset.univ : Finset (Sym2 (Fin n))).filter fun e ↦ ¬ e.IsDiag).card
        = ((⊤ : SimpleGraph (Fin n)).edgeFinset).card := by
          congr 1
          ext e
          induction e using Sym2.ind with
          | _ u v => simp
      _ ≤ (Fintype.card (Fin n)).choose 2 :=
          (⊤ : SimpleGraph (Fin n)).card_edgeFinset_le_card_choose_two
      _ = n.choose 2 := by rw [Fintype.card_fin]
      _ ≤ n ^ 2 := by
          rw [Nat.choose_two_right]
          have hsub : n - 1 ≤ 2 * n := by omega
          have hmul : n * (n - 1) ≤ 2 * n ^ 2 := by
            calc n * (n - 1) ≤ n * (2 * n) := Nat.mul_le_mul_left n hsub
              _ = 2 * n ^ 2 := by ring
          exact Nat.div_le_of_le_mul hmul
  exact_mod_cast hnat

/-- **Erdős–Rényi T-AAB Sample Complexity Bound (Appendix Section B / Table 1)**:
on the Erdős–Rényi + independent edge-corruption probability space `(erOmega n, erMeasure n p q)`
with `4 ≤ n`, connection probability `p ≥ c₀ * (Real.log n) ^ (3 / 4 : ℝ) / Real.sqrt n`
(`0 ≤ c₀`), corruption probability `q ≤ c₁ / Real.sqrt (Real.log n)`, opening angle
`α ∈ (0, π / 2)`, clean-wedge ratio `μ ∈ [c / Real.sqrt (Real.log n), 1]` (`0 < c`), and
`c₁ < c / (12 * Real.exp 1 * stabilityConst α)`:
1. The upper-tail corruption threshold `4 * c₁ / Real.sqrt (Real.log n)` satisfies the
   deterministic exact-recovery condition `< recoveryThreshold (stabilityConst α) μ`
   (`eq:lambda_mu`, `eq:lower2`);
2. With probability at least `1 - 3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2)`, every
   distinct vertex pair `(u, v)` satisfies
   `|B_{uv}| < (4 * c₁ / Real.sqrt (Real.log n)) * |N_{uv}|`. -/
theorem taab_erdos_renyi_sample_complexity {n : ℕ} (hn : 4 ≤ n) (p q : unitInterval)
    {α c μ c₀ c₁ : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi / 2)
    (hc : 0 < c)
    (hμ_low : c / Real.sqrt (Real.log (n : ℝ)) ≤ μ) (hμ_high : μ ≤ 1)
    (hc1_lt : c₁ < c / (12 * Real.exp 1 * stabilityConst α))
    (hc0_nn : 0 ≤ c₀)
    (hp_lb : c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ) ≤ (p : ℝ))
    (hq_ub : (q : ℝ) ≤ c₁ / Real.sqrt (Real.log (n : ℝ))) :
    4 * c₁ / Real.sqrt (Real.log (n : ℝ)) < recoveryThreshold (stabilityConst α) μ ∧
      1 - 3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) ≤
        (erMeasure n p q).real
          {ω | ∀ u v : Fin n, u ≠ v →
            ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u v).card : ℝ) <
              (4 * c₁ / Real.sqrt (Real.log (n : ℝ))) *
                ((commonNeighborsFinset (erGraph ω) u v).card : ℝ)} := by
  have hn3 : 3 ≤ n := by omega
  have h3_le : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have h1_lt_log : 1 < Real.log (n : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h3_le
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans h1_lt_log
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hc1_nn : 0 ≤ c₁ := by
    have h1 := mul_nonneg q.2.1 hsqrt_pos.le
    have h2 : (q : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ c₁ := (le_div_iff₀ hsqrt_pos).mp hq_ub
    exact h1.trans h2
  refine ⟨corruption_rate_below_recoveryThreshold hα0 hαpi hc hsqrt_pos hμ_low hμ_high hc1_lt, ?_⟩
  let E_off : Finset (Sym2 (Fin n)) :=
    (Finset.univ : Finset (Sym2 (Fin n))).filter fun e ↦ ¬ e.IsDiag
  let E_bad : Sym2 (Fin n) → Set (erOmega n) :=
    Sym2.lift ⟨fun u v ↦
      {ω : erOmega n |
        (4 * c₁ / Real.sqrt (Real.log (n : ℝ))) *
            ((commonNeighborsFinset (erGraph ω) u v).card : ℝ) ≤
          ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u v).card : ℝ)},
      fun u v ↦ by
        ext ω
        simp only [Set.mem_ofPred_eq]
        have h1 : commonNeighborsFinset (erGraph ω) u v =
            commonNeighborsFinset (erGraph ω) v u := by
          ext k
          simp [and_comm]
        have h2 : badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u v =
            badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) v u := by
          ext k
          simp only [mem_badCommonNeighborsFinset]
          tauto
        rw [h1, h2]⟩
  have hEdge : ∀ e ∈ E_off,
      (erMeasure n p q).real (E_bad e) ≤
        Real.exp (-(c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) * (((n : ℝ) / 2) * (p : ℝ) ^ 2)) +
          2 * Real.exp (-(1 / 12 : ℝ) * (p : ℝ) ^ 2 * ((n : ℝ) / 2)) := by
    intro e he
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa using hnd
      exact er_pair_badCycleRatio_tail_le hn p q hc1_nn hsqrt_pos hq_ub huv
  have hunion := graph_badCycleRatio_union_tail_le (n := n) E_off (card_offDiag_sym2_le_sq n)
    E_bad (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) (sq_nonneg (p : ℝ)) hEdge
  have hsucc := complexity_success_prob_ge hn3 (le_refl ((n : ℝ) / 2)) hc1_nn hc0_nn hp_lb hunion
  let GoodEv : Set (erOmega n) :=
    {ω | ∀ u v : Fin n, u ≠ v →
      ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u v).card : ℝ) <
        (4 * c₁ / Real.sqrt (Real.log (n : ℝ))) *
          ((commonNeighborsFinset (erGraph ω) u v).card : ℝ)}
  have hcompl_sub : (⋃ e ∈ E_off, E_bad e)ᶜ ⊆ GoodEv := by
    intro ω hω u v huv
    have hmem : s(u, v) ∈ E_off :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using huv⟩
    have hnot : ω ∉ E_bad s(u, v) := fun hbad ↦ hω (Set.mem_biUnion hmem hbad)
    exact lt_of_not_ge hnot
  have hcompl_eq : (erMeasure n p q).real (⋃ e ∈ E_off, E_bad e)ᶜ =
      1 - (erMeasure n p q).real (⋃ e ∈ E_off, E_bad e) := by
    rw [measureReal_compl (Finset.measurableSet_biUnion _ fun _ _ ↦ MeasurableSet.of_discrete),
      measureReal_def, measure_univ, ENNReal.toReal_one]
  exact hsucc.trans (hcompl_eq ▸ measureReal_mono hcompl_sub)

/-- **Joint non-vacuity witness for Appendix Section B (`taab_erdos_renyi_sample_complexity`)**:
constructs a coupled Erdős–Rényi + independent edge-corruption probability space
`(erOmega n, erMeasure n p q)` (`n = 2 ^ 60`, `p = c₀ * (Real.log n) ^ (3 / 4) / Real.sqrt n ∈
(0, 1)`, `q = c₁ / Real.sqrt (Real.log n) ∈ (0, 1)`) and geometric parameters `(α, c, μ, c₀, c₁)`
satisfying all hypotheses of `taab_erdos_renyi_sample_complexity` simultaneously with strictly
positive global recovery probability `0 < 1 - 3 * n ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2)`. -/
theorem complexity_nonvacuity_witness :
    ∃ (n : ℕ) (p q : unitInterval) (α c μ c₀ c₁ : ℝ),
      4 ≤ n ∧
      0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧
      0 < α ∧ α < Real.pi / 2 ∧
      2 < stabilityConst α ∧
      0 < c ∧ c / Real.sqrt (Real.log (n : ℝ)) ≤ μ ∧ μ ≤ 1 ∧
      0 ≤ c₀ ∧
      c₁ < c / (12 * Real.exp 1 * stabilityConst α) ∧
      c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ) ≤ (p : ℝ) ∧
      (q : ℝ) ≤ c₁ / Real.sqrt (Real.log (n : ℝ)) ∧
      4 * c₁ / Real.sqrt (Real.log (n : ℝ)) < recoveryThreshold (stabilityConst α) μ ∧
      0 < 1 - 3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) ∧
      1 - 3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) ≤
        (erMeasure n p q).real
          {ω | ∀ u v : Fin n, u ≠ v →
            ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u v).card : ℝ) <
              (4 * c₁ / Real.sqrt (Real.log (n : ℝ))) *
                ((commonNeighborsFinset (erGraph ω) u v).card : ℝ)} := by
  let n : ℕ := 2 ^ 60
  have hn4 : 4 ≤ n := by norm_num [n]
  set L : ℝ := Real.log (n : ℝ)
  set S : ℝ := Real.sqrt L
  have hlog_eq : L = 60 * Real.log 2 := by
    dsimp [L]
    rw [show (n : ℝ) = (2 : ℝ) ^ 60 by norm_num [n], Real.log_pow]
    norm_num
  have hlog_lo : 36 < L := by
    linarith [hlog_eq, Real.log_two_gt_d9]
  have hlog_hi : L < 49 := by
    linarith [hlog_eq, Real.log_two_lt_d9]
  have hlog_pos : 0 < L := by linarith
  have hsqrt_lo : 6 < S := by
    dsimp [S]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsqrt_hi : S < 7 := by
    dsimp [S]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    exact Real.sqrt_lt_sqrt hlog_pos.le (by linarith)
  have hsqrt_n_eq : Real.sqrt (n : ℝ) = (2 : ℝ) ^ 30 := by
    rw [show (n : ℝ) = ((2 : ℝ) ^ 30) ^ 2 by norm_num [n], Real.sqrt_sq (by positivity)]
  let c₀ : ℝ := 60
  let c₁ : ℝ := 1 / 100
  let c : ℝ := 3
  let μ : ℝ := 1 / 2
  let α : ℝ := Real.pi / 3
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hαpi : α < Real.pi / 2 := by dsimp [α]; linarith [Real.pi_pos]
  have hC_gt : 2 < stabilityConst α := stabilityConst_gt_two hα0 hαpi
  have hC_eq : stabilityConst α = 20 / 3 := by
    rw [stabilityConst_def]; dsimp [α]
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsin_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [show (5 : ℝ) - 4 * (1 / 2 : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      hsin_sq]
    norm_num
  set R : ℝ := L ^ (3 / 4 : ℝ)
  let pVal : ℝ := c₀ * R / Real.sqrt (n : ℝ)
  have hp_pos : 0 < pVal := by dsimp [pVal, c₀, R]; positivity
  have hp_lt_one : pVal < 1 := by
    have hrpow_le : R ≤ L := by
      calc R = L ^ (3 / 4 : ℝ) := rfl
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = L := Real.rpow_one L
    have h230 : (60 : ℝ) * 49 < (2 : ℝ) ^ 30 := by norm_num
    have hnum_lt : c₀ * R < (2 : ℝ) ^ 30 := by
      dsimp [c₀]
      linarith
    dsimp [pVal]
    rw [hsqrt_n_eq, div_lt_one (by positivity)]
    exact hnum_lt
  let p : unitInterval := ⟨pVal, ⟨hp_pos.le, hp_lt_one.le⟩⟩
  let qVal : ℝ := c₁ / S
  have hq_pos : 0 < qVal := by dsimp [qVal, c₁, S]; positivity
  have hq_lt_one : qVal < 1 := by
    have hq_lt : (1 / 100 : ℝ) < S := by linarith
    dsimp [qVal, c₁]
    exact (div_lt_one (by linarith)).mpr hq_lt
  let q : unitInterval := ⟨qVal, ⟨hq_pos.le, hq_lt_one.le⟩⟩
  have hμ_low : c / S ≤ μ := by
    have h6_le : (3 : ℝ) ≤ (1 / 2 : ℝ) * S := by linarith
    dsimp [c, μ]
    exact (div_le_iff₀ (by linarith)).mpr h6_le
  have hc1_lt : c₁ < c / (12 * Real.exp 1 * stabilityConst α) := by
    rw [hC_eq]; dsimp [c, c₁]
    have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hden_pos : 0 < 12 * Real.exp 1 * (20 / 3 : ℝ) := by positivity
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hc_pos : 0 < c := by norm_num [c]
  have hμ_high : μ ≤ 1 := by norm_num [μ]
  have hc0_nn : 0 ≤ c₀ := by norm_num [c₀]
  have hp_lb : c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ) ≤ (p : ℝ) := le_rfl
  have hq_ub : (q : ℝ) ≤ c₁ / Real.sqrt (Real.log (n : ℝ)) := le_rfl
  obtain ⟨hthr_lt, hprob_ge⟩ := taab_erdos_renyi_sample_complexity hn4 p q hα0 hαpi
    hc_pos hμ_low hμ_high hc1_lt hc0_nn hp_lb hq_ub
  have htail_lt_one : 3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) < 1 := by
    have hexp_eq : (2 : ℝ) - min (c₁ / 6) (1 / 24) * c₀ ^ 2 = ((-4 : ℤ) : ℝ) := by
      dsimp [c₁, c₀]; norm_num
    rw [hexp_eq, Real.rpow_intCast, zpow_neg]
    dsimp [n]
    norm_num
  exact ⟨n, p, q, α, c, μ, c₀, c₁, hn4, hp_pos, hp_lt_one, hq_pos, hq_lt_one, hα0, hαpi,
    hC_gt, hc_pos, hμ_low, hμ_high, hc0_nn, hc1_lt, hp_lb, hq_ub, hthr_lt,
    sub_pos.mpr htail_lt_one, hprob_ge⟩

end Papers.arxiv_2511_02329

end
