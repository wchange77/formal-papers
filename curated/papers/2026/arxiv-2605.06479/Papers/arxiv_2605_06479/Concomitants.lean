module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, "Risk-Controlled Post-Processing of
Decision Policies", arXiv:2605.06479 (v1), https://arxiv.org/abs/2605.06479. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2605_06479.RankDefs
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import TauCeti.Probability.Distributions.OrderStatistic.Joint
public import TauCeti.MeasureTheory.Measure.ProductKernel

import TauCeti.MeasureTheory.Integral.Pi

/-!
# Conditional Independence and Law of Concomitants of Order Statistics

Formalizes Lemma `lem:concomitants` and its Fubini and `condExp` / `condDistrib` marginal
transfer bridges for Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, *"Risk-Controlled
Post-Processing of Decision Policies"* (`arXiv:2605.06479v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.06479».orderedScoreVec`, `Papers.«arxiv-2605.06479».concomitantVec`:
  order-statistic and concomitant vectors, `measurable_concomitantVec`, and `RankDefs` bridges.
- `Papers.«arxiv-2605.06479».piEvalKernel`: coordinatewise product Markov kernel
  $z \mapsto \bigotimes_j \kappa(z_j)$ with `iIndepFun_piEvalKernel` and `piEvalKernel_map_eval`.
- `Papers.«arxiv-2605.06479».map_orderStat_concomitants_eq_compProd`,
  `Papers.«arxiv-2605.06479».condDistrib_concomitants_ae`,
  `Papers.«arxiv-2605.06479».condDistrib_concomitant_coord_ae`: joint and conditional laws of
  concomitants given the order statistics (`lem:concomitants`).
- `Papers.«arxiv-2605.06479».integral_concomitants_eq`,
  `Papers.«arxiv-2605.06479».ae_forall_integral_piEvalKernel_eq_of_condExp`: Fubini disintegration
  and marginal conditional-expectation transfer lemmas.

## Source correspondence

`arxiv.tex` (`arXiv:2605.06479v1`), Appendix C.7 (`lem:concomitants`)
and Appendix D.13 (`sec:proof-lem-concomitants`).
-/

@[expose] public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped ENNReal NNReal Topology

section OrderStatAndConcomitantDefs

/-- Vector of order statistics $(Z_{(1)}, \dots, Z_{(n)})$ of a real tuple
$z : \mathrm{Fin}\,n \to \mathbb{R}$. -/
def orderedScoreVec {n : ℕ} (z : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ TauCeti.orderStatistic j z

theorem orderedScoreVec_def {n : ℕ} (z : Fin n → ℝ) :
    orderedScoreVec z = fun j ↦ TauCeti.orderStatistic j z := rfl

@[simp]
theorem orderedScoreVec_apply {n : ℕ} (z : Fin n → ℝ) (j : Fin n) :
    orderedScoreVec z j = TauCeti.orderStatistic j z := rfl

theorem orderedScoreVec_eq_comp_sort {n : ℕ} (z : Fin n → ℝ) (j : Fin n) :
    orderedScoreVec z j = z (Tuple.sort z j) :=
  TauCeti.orderStatistic_def j z

theorem measurable_orderedScoreVec {n : ℕ} : Measurable (orderedScoreVec (n := n)) :=
  measurable_pi_iff.mpr fun j ↦ TauCeti.measurable_orderStatistic j

/-- Concomitant vector $(U_{(1)}, \dots, U_{(n)})$ induced by sorting $z : \mathrm{Fin}\,n \to
\mathbb{R}$ via `Tuple.sort z`: `concomitantVec z u j = u (Tuple.sort z j)`. -/
def concomitantVec {𝓨 : Type*} {n : ℕ} (z : Fin n → ℝ) (u : Fin n → 𝓨) : Fin n → 𝓨 :=
  fun j ↦ u (Tuple.sort z j)

theorem concomitantVec_def {𝓨 : Type*} {n : ℕ} (z : Fin n → ℝ) (u : Fin n → 𝓨) :
    concomitantVec z u = fun j ↦ u (Tuple.sort z j) := rfl

@[simp]
theorem concomitantVec_apply {𝓨 : Type*} {n : ℕ} (z : Fin n → ℝ) (u : Fin n → 𝓨) (j : Fin n) :
    concomitantVec z u j = u (Tuple.sort z j) := rfl

theorem concomitantVec_eq_comp_scoreSortPerm {𝓨 : Type*} {n : ℕ}
    (z : Fin n → ℝ) (u : Fin n → 𝓨) (j : Fin n) :
    concomitantVec z u j = u (scoreSortPerm z j) := rfl

/-- For every permutation $\sigma$ of $\mathrm{Fin}\,n$, the set
$\{z : \mathrm{Fin}\,n \to \mathbb{R} \mid \mathrm{Tuple.sort}\,z = \sigma\}$ is measurable. -/
theorem measurableSet_tuple_sort_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {z : Fin n → ℝ | Tuple.sort z = σ} := by
  have heq : {z : Fin n → ℝ | Tuple.sort z = σ} =
      (⋂ i : Fin n, ⋂ j : Fin n,
        if i ≤ j then {z | z (σ i) ≤ z (σ j)} else Set.univ) ∩
      (⋂ i : Fin n, ⋂ j : Fin n,
        if i ≤ j ∧ ¬ σ i ≤ σ j then {z | z (σ i) ≠ z (σ j)} else Set.univ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq_comm, Tuple.eq_sort_iff]
    constructor
    · rintro ⟨hm, hs⟩
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · split_ifs with hij <;> [exact hm hij; trivial]
      · split_ifs with h <;> [exact fun hzeq ↦ h.2 (hs h.1 hzeq); trivial]
    · rintro ⟨hm, hs⟩
      refine ⟨fun i j hij ↦ ?_, fun i j hij hzeq ↦ ?_⟩
      · have h := hm i j; simp only [hij, ↓reduceIte, Set.mem_ofPred_eq] at h; exact h
      · by_contra hnot
        have h := hs i j
        simp only [hij, hnot, not_false_eq_true, and_self, ↓reduceIte,
          Set.mem_ofPred_eq, ne_eq] at h
        exact h hzeq
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs <;> [exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _);
      exact MeasurableSet.univ]
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs <;> [exact (measurableSet_eq_fun
      (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl; exact MeasurableSet.univ]

/-- Joint measurability of the concomitant map $(z, u) \mapsto (j \mapsto
u_{\mathrm{Tuple.sort}\,z\,j})$. -/
theorem measurable_concomitantVec {𝓨 : Type*} [MeasurableSpace 𝓨] {n : ℕ} :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → 𝓨) ↦ concomitantVec p.1 p.2) := by
  intro s hs
  have hpre : (fun p : (Fin n → ℝ) × (Fin n → 𝓨) ↦ concomitantVec p.1 p.2) ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin n),
        {z : Fin n → ℝ | Tuple.sort z = σ} ×ˢ {u : Fin n → 𝓨 | (fun j ↦ u (σ j)) ∈ s} := by
    ext ⟨z, u⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨Tuple.sort z, rfl, hz⟩,
      fun ⟨σ, hσ, hu⟩ ↦ by simpa only [concomitantVec_def, hσ] using hu⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun σ ↦ (measurableSet_tuple_sort_eq σ).prod
    ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (σ j)) hs)

/-- Composition measurability of `concomitantVec` for measurable families `Z` and `U`. -/
theorem measurable_concomitantVec_comp {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {n : ℕ} {Z : Fin n → Ω → ℝ} (hZ : ∀ i, Measurable (Z i))
    {U : Fin n → Ω → 𝓨} (hU : ∀ i, Measurable (U i)) :
    Measurable (fun ω ↦ concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω)) :=
  measurable_concomitantVec.comp ((measurable_pi_iff.mpr hZ).prodMk (measurable_pi_iff.mpr hU))

theorem rankObs_succ_eq_sort {n : ℕ} [NeZero n] (z : Fin n → ℝ) (j : Fin n) :
    rankObs z ((j : ℕ) + 1) = Tuple.sort z j := by
  rw [rankObs_def, scoreSortPerm_def]
  congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]

theorem concomitantVec_eq_apply_rankObs {𝓨 : Type*} {n : ℕ} [NeZero n]
    (z : Fin n → ℝ) (u : Fin n → 𝓨) (j : Fin n) :
    concomitantVec z u j = u (rankObs z ((j : ℕ) + 1)) := by
  rw [concomitantVec_apply, rankObs_succ_eq_sort]

theorem orderedScoreVec_eq_apply_rankObs {n : ℕ} [NeZero n] (z : Fin n → ℝ) (j : Fin n) :
    orderedScoreVec z j = z (rankObs z ((j : ℕ) + 1)) := by
  rw [orderedScoreVec_eq_comp_sort, rankObs_succ_eq_sort]

theorem extOrderStat_succ_eq_ofReal_orderedScoreVec {n : ℕ} [NeZero n]
    (z : Fin n → ℝ) (j : Fin n) :
    extOrderStat z ((j : ℕ) + 1) = ExtThreshold.ofReal (orderedScoreVec z j) := by
  rw [extOrderStat_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _),
    ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt j.isLt) h,
    orderedScoreVec_eq_apply_rankObs]

theorem extOrderStat_rank_eq_ofReal_orderedScoreVec {n : ℕ} [NeZero n] (z : Fin n → ℝ)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    extOrderStat z t = ExtThreshold.ofReal (orderedScoreVec z ⟨t - 1, by omega⟩) := by
  have h := extOrderStat_succ_eq_ofReal_orderedScoreVec z ⟨t - 1, by omega⟩
  rwa [show (⟨t - 1, by omega⟩ : Fin n).1 + 1 = t from Nat.sub_add_cancel ht1] at h

theorem concomitantVec_sub_one_eq_apply_rankObs {𝓨 : Type*} {n : ℕ} [NeZero n]
    (z : Fin n → ℝ) (u : Fin n → 𝓨) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    concomitantVec z u ⟨t - 1, by omega⟩ = u (rankObs z t) := by
  have h := concomitantVec_eq_apply_rankObs z u ⟨t - 1, by omega⟩
  rwa [show (⟨t - 1, by omega⟩ : Fin n).1 + 1 = t from Nat.sub_add_cancel ht1] at h

end OrderStatAndConcomitantDefs

section ProductEvalKernel

/-- Product Markov kernel sending a parameter vector $z : \iota \to \alpha$ to the product law
$\bigotimes_{i \in \iota} \kappa(z_i)$ on $\iota \to \beta$. -/
def piEvalKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (ι : Type*) [Fintype ι] :
    Kernel (ι → α) (ι → β) where
  toFun z := (ProbabilityMeasure.pi fun i : ι ↦
    (⟨κ (z i), IsMarkovKernel.isProbabilityMeasure (z i)⟩ : ProbabilityMeasure β)).toMeasure
  measurable' :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
      (fun i (z : ι → α) ↦
        (⟨κ (z i), IsMarkovKernel.isProbabilityMeasure (z i)⟩ : ProbabilityMeasure β))
      (fun i ↦ ((κ.measurable).comp (measurable_pi_apply i)).subtype_mk)

@[simp]
theorem piEvalKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (ι : Type*) [Fintype ι] (z : ι → α) :
    piEvalKernel κ ι z = Measure.pi fun i ↦ κ (z i) := by
  dsimp only [piEvalKernel]; exact ProbabilityMeasure.toMeasure_pi _

instance instIsMarkovKernelPiEvalKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (ι : Type*) [Fintype ι] :
    IsMarkovKernel (piEvalKernel κ ι) :=
  ⟨fun z ↦ by rw [piEvalKernel_apply]; infer_instance⟩

theorem piEvalKernel_map_eval {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] {ι : Type*} [Fintype ι] (z : ι → α) (j : ι) :
    (piEvalKernel κ ι z).map (fun u ↦ u j) = κ (z j) := by
  classical
  rw [piEvalKernel_apply, Measure.pi_map_eval]; simp [measure_univ]

/-- Under `piEvalKernel κ ι z`, the coordinate projections are mutually independent. -/
theorem iIndepFun_piEvalKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (ι : Type*) [Fintype ι] (z : ι → α) :
    iIndepFun (fun j (u : ι → β) ↦ u j) (piEvalKernel κ ι z) := by
  rw [piEvalKernel_apply]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- Coordinatewise measurable functions of `piEvalKernel κ ι z` are mutually independent. -/
theorem iIndepFun_comp_piEvalKernel {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) [IsMarkovKernel κ] (ι : Type*) [Fintype ι]
    (z : ι → α) (g : ι → β → γ) (hg : ∀ j, Measurable (g j)) :
    iIndepFun (fun j (u : ι → β) ↦ g j (u j)) (piEvalKernel κ ι z) :=
  (iIndepFun_piEvalKernel κ ι z).comp g hg

end ProductEvalKernel

section ConcomitantsJointLaw

/-- An atomless measure on a space with measurable singletons satisfies `NullSingletonClass`. -/
theorem nullSingletonClass_of_isAtomless {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} (h : IsAtomless μ) :
    NullSingletonClass μ :=
  @instNullSingletonClassOfIsAtomless X _ μ h _

private theorem map_arrowProd_pi_eq_compProd {𝓨 : Type*} [MeasurableSpace 𝓨]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] {n : ℕ}
    (ν : Measure (ℝ × 𝓨)) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin n ↦ ν).map
        (fun p : Fin n → ℝ × 𝓨 ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2)) =
      (Measure.pi fun _ : Fin n ↦ ν.map Prod.fst) ⊗ₘ
        piEvalKernel (condDistrib Prod.snd Prod.fst ν) (Fin n) := by
  let κ := condDistrib Prod.snd Prod.fst ν
  let e : (Fin n → ℝ × 𝓨) → (Fin n → ℝ) × (Fin n → 𝓨) :=
    fun p ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2)
  have he : Measurable e :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have hdisint : (ν.map Prod.fst) ⊗ₘ κ = ν := by
    have h := compProd_map_condDistrib (μ := ν)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
    rwa [show (fun a : ℝ × 𝓨 ↦ (a.1, a.2)) = id from rfl, Measure.map_id] at h
  let C1 : Set (Set (Fin n → ℝ)) :=
    Set.univ.pi '' Set.univ.pi fun _ : Fin n ↦ {s : Set ℝ | MeasurableSet s}
  let C2 : Set (Set (Fin n → 𝓨)) :=
    Set.univ.pi '' Set.univ.pi fun _ : Fin n ↦ {t : Set 𝓨 | MeasurableSet t}
  refine MeasureTheory.ext_of_generate_finite (Set.image2 (· ×ˢ ·) C1 C2) ?_ ?_ ?_ (by simp)
  · exact (generateFrom_eq_prod generateFrom_pi generateFrom_pi
      (IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet)
      (IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet)).symm
  · exact isPiSystem_pi.prod isPiSystem_pi
  · rintro _ ⟨_, ⟨S, hS, rfl⟩, _, ⟨T, hT, rfl⟩, rfl⟩
    have hSm : ∀ i, MeasurableSet (S i) := fun i ↦ hS i (Set.mem_univ i)
    have hTm : ∀ i, MeasurableSet (T i) := fun i ↦ hT i (Set.mem_univ i)
    have hpre : e ⁻¹' (Set.univ.pi S ×ˢ Set.univ.pi T) = Set.univ.pi fun i ↦ S i ×ˢ T i := by
      ext p; simp [e, Set.mem_pi, forall_and]
    rw [Measure.map_apply he ((MeasurableSet.univ_pi hSm).prod (MeasurableSet.univ_pi hTm)),
      hpre, Measure.pi_pi,
      Measure.compProd_apply_prod (MeasurableSet.univ_pi hSm) (MeasurableSet.univ_pi hTm)]
    have hLHS_i : ∀ i : Fin n,
        ν (S i ×ˢ T i) = ∫⁻ z₀, (S i).indicator (fun z ↦ κ z (T i)) z₀ ∂(ν.map Prod.fst) :=
      fun i ↦ by
        conv_lhs => rw [← hdisint]
        rw [Measure.compProd_apply_prod (hSm i) (hTm i), ← lintegral_indicator (hSm i)]
    simp_rw [hLHS_i]
    have hRHS_ind :
        ∫⁻ z in Set.univ.pi S, (piEvalKernel κ (Fin n) z) (Set.univ.pi T)
            ∂(Measure.pi fun _ : Fin n ↦ ν.map Prod.fst) =
          ∫⁻ z, ∏ i : Fin n, (S i).indicator (fun w ↦ κ w (T i)) (z i)
            ∂(Measure.pi fun _ : Fin n ↦ ν.map Prod.fst) := by
      rw [← lintegral_indicator (MeasurableSet.univ_pi hSm)]
      refine lintegral_congr fun z ↦ ?_
      simp_rw [piEvalKernel_apply, Measure.pi_pi]
      by_cases hz : z ∈ Set.univ.pi S
      · rw [Set.indicator_of_mem hz]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact (Set.indicator_of_mem (hz i (Set.mem_univ i)) (fun w ↦ κ w (T i))).symm
      · rw [Set.indicator_of_notMem hz]
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
        obtain ⟨i₀, hi₀⟩ := hz
        refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
        exact Set.indicator_of_notMem hi₀ (fun w ↦ κ w (T i₀))
    rw [hRHS_ind, TauCeti.lintegral_fintype_prod_eq_prod]
    exact fun i ↦ (Kernel.measurable_coe _ (hTm i)).indicator (hSm i)

private theorem ae_pairwise_ne_pi {n : ℕ} (μZ : Measure ℝ) [IsProbabilityMeasure μZ]
    [NullSingletonClass μZ] :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ μZ), ∀ i j : Fin n, i ≠ j → z i ≠ z j := by
  let ρZ := Measure.pi fun _ : Fin n ↦ μZ
  have hind : iIndepFun (fun i (z : Fin n → ℝ) ↦ z i) ρZ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hpair : ∀ i j : Fin n, i ≠ j → ∀ᵐ z ∂ρZ, z i ≠ z j := fun i j hij ↦ by
    have hm : Measurable (fun z : Fin n → ℝ ↦ (z i, z j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hmap_eval : ∀ k : Fin n, ρZ.map (fun z : Fin n → ℝ ↦ z k) = μZ := fun k ↦ by
      classical
      rw [Measure.pi_map_eval]; simp [measure_univ]
    have hnull : ρZ {z : Fin n → ℝ | ¬ z i ≠ z j} = 0 := by
      have hpre : {z : Fin n → ℝ | ¬ z i ≠ z j} =
          (fun z ↦ (z i, z j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by ext z; simp
      rw [hpre, ← Measure.map_apply hm hdiag,
        (hind.indepFun hij).map_prod_eq_prod_map_map
          (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
        hmap_eval i, hmap_eval j, Measure.prod_apply hdiag]
      have h0 : ∀ x : ℝ, μZ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
        rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm]]
        exact measure_singleton x
      simp_rw [h0]; simp
    exact ae_iff.mpr hnull
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
  · exact (hpair i j hij).mono fun _ h _ ↦ h

private theorem tuple_sort_eq_of_strictMono_comp {n : ℕ} {z : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} (hσ : StrictMono (z ∘ σ)) :
    Tuple.sort z = σ := by
  symm
  rw [Tuple.eq_sort_iff]
  exact ⟨hσ.monotone, fun _ _ _ hzeq ↦ le_of_eq (congrArg σ (hσ.injective hzeq))⟩

private theorem restrict_compProd_prod_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (η : Kernel α β) [IsSFiniteKernel η]
    {s : Set α} (hs : MeasurableSet s) :
    (μ ⊗ₘ η).restrict (s ×ˢ Set.univ) = (μ.restrict s) ⊗ₘ η := by
  ext E hE
  rw [Measure.restrict_apply hE, Measure.compProd_apply (hE.inter (hs.prod MeasurableSet.univ)),
    Measure.compProd_apply hE, ← lintegral_indicator hs]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ s
  · rw [Set.indicator_of_mem hz]; congr 1; ext u; simp [hz]
  · rw [Set.indicator_of_notMem hz]
    have hempty : Prod.mk z ⁻¹' (E ∩ s ×ˢ Set.univ) = ∅ := by ext u; simp [hz]
    rw [hempty, measure_empty]

private theorem piEvalKernel_map_piCongrLeft {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → α) :
    (piEvalKernel κ (Fin n) z).map (fun u : Fin n → β ↦ fun j ↦ u (σ j)) =
      piEvalKernel κ (Fin n) (fun j ↦ z (σ j)) := by
  rw [piEvalKernel_apply, piEvalKernel_apply]
  have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin n ↦ β) (fun j ↦ κ (z (σ j))) σ.symm
  have heq : (fun i' : Fin n ↦ κ (z (σ (σ.symm i')))) = fun i' ↦ κ (z i') :=
    funext fun i' ↦ by simp
  rw [heq] at hmp
  convert hmp.map_eq using 2
  ext u j; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- **Joint law of order statistics and concomitants** (`lem:concomitants`):
for i.i.d. pairs $(Z_i, U_i)_{i=1}^n \sim \nu$ with atomless first marginal (vanishing on
singletons), the joint law of $(Z_{(\cdot)}, U_{(\cdot)})$ equals the composition-product of the
marginal law of $Z_{(\cdot)}$ with `piEvalKernel (condDistrib Prod.snd Prod.fst ν) (Fin n)`. -/
theorem map_orderStat_concomitants_eq_compProd {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    (P : Measure Ω) {n : ℕ}
    (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (U : Fin n → Ω → 𝓨) (hU : ∀ i, Measurable (U i))
    (hind : iIndepFun (fun i ω ↦ (Z i ω, U i ω)) P)
    (ν : Measure (ℝ × 𝓨)) [IsProbabilityMeasure ν]
    (hident : ∀ i, P.map (fun ω ↦ (Z i ω, U i ω)) = ν)
    [NullSingletonClass (ν.map Prod.fst)] :
    P.map (fun ω ↦ (orderedScoreVec (fun i ↦ Z i ω),
        concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω))) =
      (P.map (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω))) ⊗ₘ
        piEvalKernel (condDistrib Prod.snd Prod.fst ν) (Fin n) := by
  let κ := condDistrib Prod.snd Prod.fst ν
  let μZ := ν.map Prod.fst
  let ρZ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μZ
  let η : Kernel (Fin n → ℝ) (Fin n → 𝓨) := piEvalKernel κ (Fin n)
  let sortPair : (Fin n → ℝ) × (Fin n → 𝓨) → (Fin n → ℝ) × (Fin n → 𝓨) :=
    fun p ↦ (orderedScoreVec p.1, concomitantVec p.1 p.2)
  have hsortPair : Measurable sortPair :=
    (measurable_orderedScoreVec.comp measurable_fst).prodMk measurable_concomitantVec
  have hZU_meas : Measurable (fun ω i ↦ (Z i ω, U i ω)) :=
    measurable_pi_iff.mpr fun i ↦ (hZ i).prodMk (hU i)
  have hZU_law : P.map (fun ω i ↦ (Z i ω, U i ω)) = Measure.pi fun _ : Fin n ↦ ν := by
    rw [hind.map_fun_eq_pi_map fun i ↦ ((hZ i).prodMk (hU i)).aemeasurable]; simp_rw [hident]
  have he_meas : Measurable (fun p : Fin n → ℝ × 𝓨 ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have hpair_law : P.map (fun ω ↦ (fun i ↦ Z i ω, fun i ↦ U i ω)) = ρZ ⊗ₘ η := by
    have hcomp : (fun ω ↦ (fun i ↦ Z i ω, fun i ↦ U i ω)) =
        (fun p : Fin n → ℝ × 𝓨 ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2)) ∘
          (fun ω i ↦ (Z i ω, U i ω)) := rfl
    rw [hcomp, ← Measure.map_map he_meas hZU_meas, hZU_law]
    exact map_arrowProd_pi_eq_compProd ν
  have hZ_ident : ∀ i, P.map (Z i) = μZ := fun i ↦ by
    have hcomp : Z i = Prod.fst ∘ (fun ω ↦ (Z i ω, U i ω)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst ((hZ i).prodMk (hU i)), hident i]
  have hZ_vec_law : P.map (fun ω i ↦ Z i ω) = ρZ := by
    rw [(hind.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)).map_fun_eq_pi_map
      fun i ↦ (hZ i).aemeasurable]
    simp_rw [hZ_ident]; rfl
  have hZord_law : P.map (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)) =
      n.factorial • ρZ.restrict {z | StrictMono z} := by
    have hcomp : (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)) =
        orderedScoreVec ∘ (fun ω i ↦ Z i ω) := rfl
    rw [hcomp, ← Measure.map_map measurable_orderedScoreVec (measurable_pi_iff.mpr hZ), hZ_vec_law]
    exact TauCeti.Probability.map_orderStatistics_pi
  have hLHS_sort : P.map (fun ω ↦ (orderedScoreVec (fun i ↦ Z i ω),
      concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω))) = (ρZ ⊗ₘ η).map sortPair := by
    have hcomp : (fun ω ↦ (orderedScoreVec (fun i ↦ Z i ω),
        concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω))) =
        sortPair ∘ (fun ω ↦ (fun i ↦ Z i ω, fun i ↦ U i ω)) := rfl
    rw [hcomp, ← Measure.map_map hsortPair
      ((measurable_pi_iff.mpr hZ).prodMk (measurable_pi_iff.mpr hU)), hpair_law]
  rw [hLHS_sort, hZord_law]
  let C : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun σ ↦ {z | StrictMono (z ∘ σ)}
  let D : Equiv.Perm (Fin n) → Set ((Fin n → ℝ) × (Fin n → 𝓨)) := fun σ ↦ C σ ×ˢ Set.univ
  have hmono : MeasurableSet {z : Fin n → ℝ | StrictMono z} :=
    TauCeti.measurableSet_setOf_strictMono
  have hC : ∀ σ, MeasurableSet (C σ) := fun σ ↦
    hmono.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))
  have hD : ∀ σ, MeasurableSet (D σ) := fun σ ↦ (hC σ).prod MeasurableSet.univ
  have hdisC : Pairwise (Disjoint on C) := fun σ τ hστ ↦ disjoint_left.mpr fun z hzσ hzτ ↦ hστ <|
    DFunLike.ext _ _ fun i ↦ (hzσ.injective.of_comp_right σ.surjective)
      (congrFun (Tuple.unique_monotone hzσ.monotone hzτ.monotone) i)
  have hdisD : Pairwise (Disjoint on D) := fun σ τ hστ ↦
    disjoint_left.mpr fun _ hz1 hz2 ↦ disjoint_left.mp (hdisC hστ) hz1.1 hz2.1
  have hcoverZ : ∀ᵐ z ∂ρZ, z ∈ ⋃ σ, C σ := by
    filter_upwards [ae_pairwise_ne_pi μZ] with z hz
    exact Set.mem_iUnion.mpr ⟨Tuple.sort z, (Tuple.monotone_sort z).strictMono_of_injective
      ((injective_iff_pairwise_ne.mpr hz).comp (Tuple.sort z).injective)⟩
  have hcoverD : ∀ᵐ p ∂(ρZ ⊗ₘ η), p ∈ ⋃ σ, D σ := by
    filter_upwards [Measure.ae_compProd_of_ae_fst η (MeasurableSet.iUnion hC) hcoverZ] with p hp
    rcases Set.mem_iUnion.mp hp with ⟨σ, hσ⟩
    exact Set.mem_iUnion.mpr ⟨σ, hσ, Set.mem_univ _⟩
  have hpart : ρZ ⊗ₘ η = Measure.sum fun σ ↦ (ρZ ⊗ₘ η).restrict (D σ) := by
    rw [← Measure.restrict_iUnion hdisD hD, Measure.restrict_eq_self_of_ae_mem hcoverD]
  have hmapσ : ∀ σ : Equiv.Perm (Fin n),
      ((ρZ ⊗ₘ η).restrict (D σ)).map sortPair = (ρZ.restrict {z | StrictMono z}) ⊗ₘ η := by
    intro σ
    rw [show D σ = C σ ×ˢ Set.univ from rfl, restrict_compProd_prod_univ ρZ η (hC σ)]
    let permZ : (Fin n → ℝ) → (Fin n → ℝ) := fun z j ↦ z (σ j)
    let permU : (Fin n → 𝓨) → (Fin n → 𝓨) := fun u j ↦ u (σ j)
    have hpermZ_meas : Measurable permZ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (σ j)
    have hpermU_meas : Measurable permU := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (σ j)
    have hcongr : sortPair =ᵐ[(ρZ.restrict (C σ)) ⊗ₘ η] Prod.map permZ permU := by
      refine Measure.ae_compProd_of_ae_ae
        (measurableSet_eq_fun hsortPair (hpermZ_meas.prodMap hpermU_meas)) ?_
      filter_upwards [ae_restrict_mem (hC σ)] with z hz
      refine Filter.Eventually.of_forall fun u ↦ ?_
      have hts := tuple_sort_eq_of_strictMono_comp hz
      ext1 <;> ext j <;> simp [sortPair, TauCeti.orderStatistic_def, hts, permZ, permU]
    rw [Measure.map_congr hcongr]
    have hZ_perm : (ρZ.restrict (C σ)).map permZ = ρZ.restrict {z | StrictMono z} := by
      have hmp : MeasurePreserving permZ ρZ ρZ := by
        convert measurePreserving_piCongrLeft (α := fun _ : Fin n ↦ ℝ) (fun _ ↦ μZ) σ.symm using 1
        ext z j; simp [permZ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      conv_rhs => rw [← hmp.map_eq, Measure.restrict_map hmp.measurable hmono]
      rfl
    ext E hE
    rw [Measure.map_apply (hpermZ_meas.prodMap hpermU_meas) hE,
      Measure.compProd_apply (hE.preimage (hpermZ_meas.prodMap hpermU_meas)),
      Measure.compProd_apply hE]
    have hinner : ∀ z, η z (Prod.mk z ⁻¹' (Prod.map permZ permU ⁻¹' E)) =
        η (permZ z) (Prod.mk (permZ z) ⁻¹' E) := fun z ↦ by
      rw [← piEvalKernel_map_piCongrLeft κ σ z,
        Measure.map_apply hpermU_meas (measurable_prodMk_left hE)]
      rfl
    simp_rw [hinner]
    rw [← lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hpermZ_meas, hZ_perm]
  calc
    (ρZ ⊗ₘ η).map sortPair
        = (Measure.sum fun σ ↦ (ρZ ⊗ₘ η).restrict (D σ)).map sortPair :=
          congrArg (Measure.map sortPair) hpart
    _ = Measure.sum fun _ : Equiv.Perm (Fin n) ↦ (ρZ.restrict {z | StrictMono z}) ⊗ₘ η := by
          rw [Measure.map_sum hsortPair.aemeasurable]; simp_rw [hmapσ]
    _ = n.factorial • ((ρZ.restrict {z | StrictMono z}) ⊗ₘ η) := by
          rw [Measure.sum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin]
    _ = (n.factorial • ρZ.restrict {z | StrictMono z}) ⊗ₘ η := by
          rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, ← Measure.compProd_smul_left, Nat.cast_smul_eq_nsmul]

/-- **Conditional distribution of concomitants given the order statistics** (`lem:concomitants`):
almost surely under the law of $(Z_{(1)}, \dots, Z_{(n)})$, the regular conditional distribution
of $(U_{(1)}, \dots, U_{(n)})$ given $(Z_{(1)}, \dots, Z_{(n)})$ equals
`piEvalKernel (condDistrib Prod.snd Prod.fst ν) (Fin n)`. -/
theorem condDistrib_concomitants_ae {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (U : Fin n → Ω → 𝓨) (hU : ∀ i, Measurable (U i))
    (hind : iIndepFun (fun i ω ↦ (Z i ω, U i ω)) P)
    (ν : Measure (ℝ × 𝓨)) [IsProbabilityMeasure ν]
    (hident : ∀ i, P.map (fun ω ↦ (Z i ω, U i ω)) = ν)
    [NullSingletonClass (ν.map Prod.fst)] :
    condDistrib (fun ω ↦ concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω))
        (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)) P =ᵐ[
      P.map (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω))]
      piEvalKernel (condDistrib Prod.snd Prod.fst ν) (Fin n) := by
  have hZord : Measurable (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)) :=
    measurable_orderedScoreVec.comp (measurable_pi_iff.mpr hZ)
  have hUcon : Measurable (fun ω ↦ concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω)) :=
    measurable_concomitantVec_comp hZ hU
  exact condDistrib_ae_eq_of_measure_eq_compProd hZord.aemeasurable hUcon.aemeasurable
    (map_orderStat_concomitants_eq_compProd P Z hZ U hU hind ν hident)

/-- **Conditional distribution of each coordinate concomitant given the order statistics**
(`lem:concomitants`): for each $j \in \mathrm{Fin}\,n$, almost surely in $z = (z_0, \dots,
z_{n-1})$ under the law of $Z_{(\cdot)}$, the conditional law of $U_{(j)}$ given $Z_{(\cdot)} = z$
equals the single-pair conditional law `condDistrib Prod.snd Prod.fst ν (z j)`. -/
theorem condDistrib_concomitant_coord_ae {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (U : Fin n → Ω → 𝓨) (hU : ∀ i, Measurable (U i))
    (hind : iIndepFun (fun i ω ↦ (Z i ω, U i ω)) P)
    (ν : Measure (ℝ × 𝓨)) [IsProbabilityMeasure ν]
    (hident : ∀ i, P.map (fun ω ↦ (Z i ω, U i ω)) = ν)
    [NullSingletonClass (ν.map Prod.fst)] (j : Fin n) :
    ∀ᵐ z ∂P.map (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)),
      condDistrib (fun ω ↦ concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω) j)
        (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)) P z =
        condDistrib Prod.snd Prod.fst ν (z j) := by
  have hZord : Measurable (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)) :=
    measurable_orderedScoreVec.comp (measurable_pi_iff.mpr hZ)
  have hUcon : Measurable (fun ω ↦ concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω)) :=
    measurable_concomitantVec_comp hZ hU
  have hcomp := condDistrib_comp (μ := P) hZord.aemeasurable hUcon.aemeasurable
    (measurable_pi_apply j)
  have hvec := condDistrib_concomitants_ae P Z hZ U hU hind ν hident
  filter_upwards [hcomp, hvec] with z hzcomp hzvec
  change condDistrib ((fun u : Fin n → 𝓨 ↦ u j) ∘
    (fun ω ↦ concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω)))
    (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)) P z = _
  rw [hzcomp, Kernel.map_apply _ (measurable_pi_apply j), hzvec, piEvalKernel_map_eval]

/-- Almost-everywhere identification of `condDistrib U₀ Z₀ P` with `condDistrib Prod.snd Prod.fst ν`
whenever `(Z₀, U₀)` has law `ν`. -/
theorem condDistrib_ae_eq_condDistrib_prod {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    (P : Measure Ω) [IsFiniteMeasure P] {Z₀ : Ω → ℝ} (hZ₀ : Measurable Z₀)
    {U₀ : Ω → 𝓨} (hU₀ : Measurable U₀) {ν : Measure (ℝ × 𝓨)} [IsFiniteMeasure ν]
    (hν : P.map (fun ω ↦ (Z₀ ω, U₀ ω)) = ν) :
    condDistrib U₀ Z₀ P =ᵐ[ν.map Prod.fst] condDistrib Prod.snd Prod.fst ν := by
  have hZ₀_law : P.map Z₀ = ν.map Prod.fst := by
    have hcomp : Z₀ = Prod.fst ∘ (fun ω ↦ (Z₀ ω, U₀ ω)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (hZ₀.prodMk hU₀), hν]
  rw [← hZ₀_law]
  refine condDistrib_ae_eq_of_measure_eq_compProd hZ₀.aemeasurable hU₀.aemeasurable ?_
  rw [hν, hZ₀_law]
  have h := (compProd_map_condDistrib (μ := ν)
    measurable_fst.aemeasurable measurable_snd.aemeasurable).symm
  rwa [show (fun a : ℝ × 𝓨 ↦ (a.1, a.2)) = id from rfl, Measure.map_id] at h

end ConcomitantsJointLaw

section ConcomitantsIntegrationAndTransfer

/-- Conditional expectation of a function of $(Z_{(\cdot)}, U_{(\cdot)})$ given $Z_{(\cdot)}$
equals the integral against `piEvalKernel (condDistrib Prod.snd Prod.fst ν) (Fin n)`. -/
theorem condExp_concomitants_ae_eq_integral {Ω 𝓨 E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (U : Fin n → Ω → 𝓨) (hU : ∀ i, Measurable (U i))
    (hind : iIndepFun (fun i ω ↦ (Z i ω, U i ω)) P)
    (ν : Measure (ℝ × 𝓨)) [IsProbabilityMeasure ν]
    (hident : ∀ i, P.map (fun ω ↦ (Z i ω, U i ω)) = ν)
    [NullSingletonClass (ν.map Prod.fst)]
    (F : (Fin n → ℝ) → (Fin n → 𝓨) → E)
    (hF_meas : StronglyMeasurable (Function.uncurry F))
    (hF_int : Integrable (fun ω ↦ F (orderedScoreVec (fun i ↦ Z i ω))
      (concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω))) P) :
    P[fun ω ↦ F (orderedScoreVec (fun i ↦ Z i ω))
        (concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω)) |
        MeasurableSpace.comap (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)) inferInstance] =ᵐ[P]
      fun ω ↦ ∫ u, F (orderedScoreVec (fun i ↦ Z i ω)) u
        ∂(piEvalKernel (condDistrib Prod.snd Prod.fst ν) (Fin n)
          (orderedScoreVec (fun i ↦ Z i ω))) := by
  let Zord : Ω → Fin n → ℝ := fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)
  let Ucon : Ω → Fin n → 𝓨 := fun ω ↦ concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω)
  have hZord : Measurable Zord := measurable_orderedScoreVec.comp (measurable_pi_iff.mpr hZ)
  have hUcon : Measurable Ucon := measurable_concomitantVec_comp hZ hU
  have hce : P[fun ω ↦ F (Zord ω) (Ucon ω) | MeasurableSpace.comap Zord inferInstance] =ᵐ[P]
      fun ω ↦ ∫ u, F (Zord ω) u ∂(condDistrib Ucon Zord P (Zord ω)) :=
    condExp_prod_ae_eq_integral_condDistrib (μ := P) hZord hUcon.aemeasurable hF_meas hF_int
  have hcd := ae_of_ae_map hZord.aemeasurable
    (condDistrib_concomitants_ae P Z hZ U hU hind ν hident)
  filter_upwards [hce, hcd] with ω hω1 hω2
  exact hω1.trans (by dsimp only [Zord, Ucon] at hω2 ⊢; rw [hω2])

/-- **Fubini disintegration for concomitants**: expectation of any integrable measurable function of
$(Z_{(\cdot)}, U_{(\cdot)})$ factors as the outer integral over `P.map orderedScoreVec` and the
inner integral over `Measure.pi fun j ↦ condDistrib Prod.snd Prod.fst ν (z j)`. -/
theorem integral_concomitants_eq {Ω 𝓨 E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (U : Fin n → Ω → 𝓨) (hU : ∀ i, Measurable (U i))
    (hind : iIndepFun (fun i ω ↦ (Z i ω, U i ω)) P)
    (ν : Measure (ℝ × 𝓨)) [IsProbabilityMeasure ν]
    (hident : ∀ i, P.map (fun ω ↦ (Z i ω, U i ω)) = ν)
    [NullSingletonClass (ν.map Prod.fst)]
    (F : (Fin n → ℝ) → (Fin n → 𝓨) → E)
    (hF_meas : AEStronglyMeasurable (Function.uncurry F)
      (P.map fun ω ↦ (orderedScoreVec (fun i ↦ Z i ω),
        concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω))))
    (hF_int : Integrable (fun ω ↦ F (orderedScoreVec (fun i ↦ Z i ω))
      (concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω))) P) :
    ∫ ω, F (orderedScoreVec (fun i ↦ Z i ω))
        (concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω)) ∂P =
      ∫ z, (∫ u, F z u ∂(Measure.pi fun j ↦ condDistrib Prod.snd Prod.fst ν (z j)))
        ∂(P.map (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω))) := by
  let Zord : Ω → Fin n → ℝ := fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)
  let Ucon : Ω → Fin n → 𝓨 := fun ω ↦ concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω)
  have hpair : Measurable (fun ω ↦ (Zord ω, Ucon ω)) :=
    (measurable_orderedScoreVec.comp (measurable_pi_iff.mpr hZ)).prodMk
      (measurable_concomitantVec_comp hZ hU)
  have hF_int_map : Integrable (Function.uncurry F) (P.map fun ω ↦ (Zord ω, Ucon ω)) :=
    (integrable_map_measure hF_meas hpair.aemeasurable).mpr hF_int
  have hmap_eq : (∫ ω, F (Zord ω) (Ucon ω) ∂P) =
      ∫ p, Function.uncurry F p ∂(P.map fun ω ↦ (Zord ω, Ucon ω)) :=
    (integral_map hpair.aemeasurable hF_meas).symm
  rw [hmap_eq]
  have hcomp_law := map_orderStat_concomitants_eq_compProd P Z hZ U hU hind ν hident
  rw [hcomp_law] at hF_int_map ⊢
  rw [Measure.integral_compProd hF_int_map]
  simp_rw [piEvalKernel_apply]
  rfl

/-- Bounded-measurable specialization of `integral_concomitants_eq`. -/
theorem integral_concomitants_eq_of_bound {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (U : Fin n → Ω → 𝓨) (hU : ∀ i, Measurable (U i))
    (hind : iIndepFun (fun i ω ↦ (Z i ω, U i ω)) P)
    (ν : Measure (ℝ × 𝓨)) [IsProbabilityMeasure ν]
    (hident : ∀ i, P.map (fun ω ↦ (Z i ω, U i ω)) = ν)
    [NullSingletonClass (ν.map Prod.fst)]
    (F : (Fin n → ℝ) → (Fin n → 𝓨) → ℝ)
    (hF_meas : Measurable (Function.uncurry F))
    {C : ℝ} (hF_bdd : ∀ z u, |F z u| ≤ C) :
    ∫ ω, F (orderedScoreVec (fun i ↦ Z i ω))
        (concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω)) ∂P =
      ∫ z, (∫ u, F z u ∂(Measure.pi fun j ↦ condDistrib Prod.snd Prod.fst ν (z j)))
        ∂(P.map (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω))) := by
  have hpair : Measurable (fun ω ↦ (orderedScoreVec (fun i ↦ Z i ω),
      concomitantVec (fun i ↦ Z i ω) (fun i ↦ U i ω))) :=
    (measurable_orderedScoreVec.comp (measurable_pi_iff.mpr hZ)).prodMk
      (measurable_concomitantVec_comp hZ hU)
  exact integral_concomitants_eq P Z hZ U hU hind ν hident F
    hF_meas.stronglyMeasurable.aestronglyMeasurable
    (Integrable.of_bound (hF_meas.comp hpair).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by simpa using hF_bdd _ _))

/-- Each coordinate evaluation $z \mapsto z_j$ is quasi-measure-preserving from
`P.map orderedScoreVec` to the common marginal law $\mu_Z$. -/
theorem quasiMeasurePreserving_eval_map_orderedScoreVec {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (μZ : Measure ℝ) (hZ_ident : ∀ i, P.map (Z i) = μZ) (j : Fin n) :
    QuasiMeasurePreserving (fun z : Fin n → ℝ ↦ z j)
      (P.map (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω))) μZ := by
  have hZord : Measurable (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)) :=
    measurable_orderedScoreVec.comp (measurable_pi_iff.mpr hZ)
  refine ⟨(measurable_pi_apply j).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply (measurable_pi_apply j) hs,
    Measure.map_apply hZord ((measurable_pi_apply j) hs)]
  have hsub : (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω) j) ⁻¹' s ⊆ ⋃ i : Fin n, Z i ⁻¹' s := by
    intro ω hω
    rw [Set.mem_preimage, orderedScoreVec_eq_comp_sort] at hω
    exact Set.mem_iUnion.mpr ⟨Tuple.sort (fun i ↦ Z i ω) j, hω⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [← Measure.map_apply (hZ i) hs, hZ_ident i, hs0]

/-- Transfer any $\mu_Z$-almost-everywhere property to all coordinates $z_j$ simultaneously,
almost everywhere under `P.map orderedScoreVec`. -/
theorem ae_forall_of_ae_map_orderedScoreVec {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (μZ : Measure ℝ) (hZ_ident : ∀ i, P.map (Z i) = μZ)
    {Q : ℝ → Prop} (hQ : ∀ᵐ z₀ ∂μZ, Q z₀) :
    ∀ᵐ z ∂P.map (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)), ∀ j : Fin n, Q (z j) :=
  ae_all_iff.mpr fun j ↦
    (quasiMeasurePreserving_eval_map_orderedScoreVec P Z hZ μZ hZ_ident j).ae hQ

/-- Under independence and atomlessness of the common score law, the order-statistic vector is
strictly increasing almost surely under its pushforward law. -/
theorem ae_strictMono_map_orderedScoreVec {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ}
    (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P)
    (μZ : Measure ℝ) [IsProbabilityMeasure μZ]
    (hZ_ident : ∀ i, P.map (Z i) = μZ) [NullSingletonClass μZ] :
    ∀ᵐ z ∂P.map (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)), StrictMono z := by
  have hZ_vec : P.map (fun ω i ↦ Z i ω) = Measure.pi fun _ : Fin n ↦ μZ := by
    rw [hind.map_fun_eq_pi_map fun i ↦ (hZ i).aemeasurable]; simp_rw [hZ_ident]
  have hZord : P.map (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)) =
      n.factorial • (Measure.pi fun _ : Fin n ↦ μZ).restrict {z | StrictMono z} := by
    have hcomp : (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)) =
        orderedScoreVec ∘ (fun ω i ↦ Z i ω) := rfl
    rw [hcomp, ← Measure.map_map measurable_orderedScoreVec (measurable_pi_iff.mpr hZ), hZ_vec]
    exact TauCeti.Probability.map_orderStatistics_pi
  rw [hZord, ae_iff, smul_apply,
    show {a : Fin n → ℝ | ¬ StrictMono a} = {z : Fin n → ℝ | StrictMono z}ᶜ from rfl,
    Measure.restrict_apply TauCeti.measurableSet_setOf_strictMono.compl,
    Set.compl_inter_self, measure_empty, smul_zero]

/-- Transfer a single-pair conditional expectation identity $\mathbb{E}[f(U_0) \mid Z_0] =
\mu_f(Z_0)$ a.s. to $\int f\,d\kappa(z_0) = \mu_f(z_0)$ for $(\nu.\mathrm{map}\,\mathrm{fst})$-a.e.
$z_0$. -/
theorem ae_integral_condDistrib_eq_of_condExp {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    (P : Measure Ω) [IsFiniteMeasure P] {Z₀ : Ω → ℝ} (hZ₀ : Measurable Z₀)
    {U₀ : Ω → 𝓨} (hU₀ : Measurable U₀) {ν : Measure (ℝ × 𝓨)} [IsFiniteMeasure ν]
    (hν : P.map (fun ω ↦ (Z₀ ω, U₀ ω)) = ν) {f : 𝓨 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (U₀ ω)) P)
    {μf : ℝ → ℝ} (hμf : AEMeasurable μf (ν.map Prod.fst))
    (hce : P[fun ω ↦ f (U₀ ω) | MeasurableSpace.comap Z₀ inferInstance] =ᵐ[P]
      fun ω ↦ μf (Z₀ ω)) :
    ∀ᵐ z₀ ∂(ν.map Prod.fst), ∫ u, f u ∂condDistrib Prod.snd Prod.fst ν z₀ = μf z₀ := by
  have hcond := condExp_ae_eq_integral_condDistrib (μ := P) hZ₀ hU₀.aemeasurable
    hf.stronglyMeasurable hf_int
  have hZ₀_law : P.map Z₀ = ν.map Prod.fst := by
    have hcomp : Z₀ = Prod.fst ∘ (fun ω ↦ (Z₀ ω, U₀ ω)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (hZ₀.prodMk hU₀), hν]
  have hcd_eq := ae_of_ae_map hZ₀.aemeasurable
    (by rw [hZ₀_law]; exact condDistrib_ae_eq_condDistrib_prod P hZ₀ hU₀ hν)
  let g := hμf.mk μf
  have hg_ae : μf =ᵐ[P.map Z₀] g := by rw [hZ₀_law]; exact hμf.ae_eq_mk
  have hg_comp : (fun ω ↦ μf (Z₀ ω)) =ᵐ[P] (fun ω ↦ g (Z₀ ω)) :=
    ae_of_ae_map hZ₀.aemeasurable hg_ae
  have hker_meas : Measurable (fun z₀ ↦ ∫ u, f u ∂condDistrib Prod.snd Prod.fst ν z₀) :=
    ((hf.stronglyMeasurable.comp_measurable measurable_snd).integral_condDistrib).measurable
  have hω_ae : ∀ᵐ ω ∂P, ∫ u, f u ∂condDistrib Prod.snd Prod.fst ν (Z₀ ω) = g (Z₀ ω) := by
    filter_upwards [hcond, hce, hg_comp, hcd_eq] with ω h1 h2 h3 h4
    rw [← h4, ← h1, h2, h3]
  have hz_ae : ∀ᵐ z₀ ∂(ν.map Prod.fst),
      ∫ u, f u ∂condDistrib Prod.snd Prod.fst ν z₀ = g z₀ := by
    rw [← hZ₀_law, ae_map_iff hZ₀.aemeasurable (measurableSet_eq_fun hker_meas hμf.measurable_mk)]
    exact hω_ae
  filter_upwards [hz_ae, hμf.ae_eq_mk] with z₀ hz1 hz2
  rw [hz1, hz2]

/-- Transfer a $(\nu.\mathrm{map}\,\mathrm{fst})$-a.e. kernel expectation identity
$\int f\,d\kappa(z_0) = \mu_f(z_0)$ to every coordinate concomitant under `piEvalKernel κ (Fin n)`,
almost everywhere under `P.map orderedScoreVec`. -/
theorem ae_forall_integral_piEvalKernel_eq {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] (P : Measure Ω) {n : ℕ} (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (κ : Kernel ℝ 𝓨) [IsMarkovKernel κ] (μZ : Measure ℝ) (hZ_ident : ∀ i, P.map (Z i) = μZ)
    {f : 𝓨 → ℝ} (hf : Measurable f) {μf : ℝ → ℝ}
    (hker : ∀ᵐ z₀ ∂μZ, ∫ u, f u ∂κ z₀ = μf z₀) :
    ∀ᵐ z ∂P.map (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)),
      ∀ j : Fin n, ∫ u, f (u j) ∂piEvalKernel κ (Fin n) z = μf (z j) := by
  filter_upwards [ae_forall_of_ae_map_orderedScoreVec P Z hZ μZ hZ_ident hker] with z hz j
  rw [← integral_map (measurable_pi_apply j).aemeasurable
    hf.stronglyMeasurable.aestronglyMeasurable, piEvalKernel_map_eval, hz j]

/-- Direct `condExp` / `condDistrib` marginal expectation transfer needed for the conditional
random-walk drift bound: from $\mathbb{E}[f(U_0) \mid Z_0] = \mu_f(Z_0)$ a.s., conclude that for
`P.map orderedScoreVec`-a.e. $z$, every $j \in \mathrm{Fin}\,n$ satisfies
$\int f(u_j)\,d(\mathrm{piEvalKernel}\,\kappa\,(\mathrm{Fin}\,n)\,z)(u) = \mu_f(z_j)$. -/
theorem ae_forall_integral_piEvalKernel_eq_of_condExp {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    (P : Measure Ω) [IsFiniteMeasure P] {n : ℕ} (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    {Z₀ : Ω → ℝ} (hZ₀ : Measurable Z₀) {U₀ : Ω → 𝓨} (hU₀ : Measurable U₀)
    {ν : Measure (ℝ × 𝓨)} [IsProbabilityMeasure ν] (hν : P.map (fun ω ↦ (Z₀ ω, U₀ ω)) = ν)
    (hZ_ident : ∀ i, P.map (Z i) = ν.map Prod.fst)
    {f : 𝓨 → ℝ} (hf : Measurable f) (hf_int : Integrable (fun ω ↦ f (U₀ ω)) P)
    {μf : ℝ → ℝ} (hμf : AEMeasurable μf (ν.map Prod.fst))
    (hce : P[fun ω ↦ f (U₀ ω) | MeasurableSpace.comap Z₀ inferInstance] =ᵐ[P]
      fun ω ↦ μf (Z₀ ω)) :
    ∀ᵐ z ∂P.map (fun ω ↦ orderedScoreVec (fun i ↦ Z i ω)),
      ∀ j : Fin n,
        ∫ u, f (u j) ∂piEvalKernel (condDistrib Prod.snd Prod.fst ν) (Fin n) z = μf (z j) :=
  ae_forall_integral_piEvalKernel_eq P Z hZ (condDistrib Prod.snd Prod.fst ν) (ν.map Prod.fst)
    hZ_ident hf (ae_integral_condDistrib_eq_of_condExp P hZ₀ hU₀ hν hf hf_int hμf hce)

end ConcomitantsIntegrationAndTransfer

end

end Papers.arxiv_2605_06479
