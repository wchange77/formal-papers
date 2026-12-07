module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Real-time Tracking of Markov Remote Sources",
   arXiv:2102.03245 (v1), https://arxiv.org/abs/2102.03245. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03245.Defs
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Kernel.PMF

/-!
# Source Markov Chain Realization, Belief Evolution, and Age of Incorrect Information Law

Canonical Markov chain realization, filtered belief evolution, pathwise monitor dynamics, and the
exact distribution and expectation of the Age of Incorrect Information random variable for Saad
Kriouile and Mohamad Assaad, *Minimizing the Age of Incorrect Information for Real-time Tracking of
Markov Remote Sources* (`arXiv:2102.03245v1`), Section II and Appendices A–B.

All proofs use standard Lean axioms.

## Source correspondence (`age_belief.tex`, `arXiv:2102.03245v1`)

* Sec. II-A (`\label{subsec:Net_descrip}`): `sourceChainLaw`, `isMarkovChain_sourceChainLaw`,
  `sourceKernel_pow_apply_singleton_eq`, `sourceKernel_pow_apply_singleton_ne`, `estimateStep`,
  `estimateProcess`.
* Sec. II-B & II-C (`\label{subsec:metrics_evolution}`): `aoiProcessStep`, `aoiProcess`,
  `lastSuccessOffset`, `aoiProcess_eq_sub_lastSuccess`, `beliefProcess`, `maoiiProcess`,
  `maoiiProcess_succ`.
* Lemma 1 (`\label{lem:pi_evolution}`, App. A): `condExp_eq_update_of_isMarkovChain`,
  `condExp_eq_const_of_isMarkovChain`, `condProb_ne_eq_of_isMarkovChain`,
  `prob_eq_of_isMarkovChain`, `prob_eq_const_of_isMarkovChain`,
  `prob_estimateProcess_eq_beliefProcess`.
* Lemma 2 (`\label{lem:random_variable}`, App. B): `lastMatchTime`, `incorrectAgeRV`,
  `sourceChainLaw_incorrectAgeRV_zero`, `sourceChainLaw_incorrectAgeRV_mid`,
  `sourceChainLaw_incorrectAgeRV_top`, `sourceChainLaw_incorrectAgeRV_gt`,
  `integral_incorrectAgeRV_eq_maoiiCost`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2102_03245

/-! ### 1. Canonical Source Markov Chain Realization and Kernel Powers -/

section SourceChainRealization

/-- The symmetric $N$-state source kernel is a Markov kernel. -/
instance instIsMarkovKernelSourceKernel (N : ℕ) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1) :
    IsMarkovKernel (sourceKernel N p r hp hr hsum) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have huniv : (Set.univ : Set (Fin N)) = ⋃ y ∈ (Finset.univ : Finset (Fin N)), {y} := by
    ext y; simp
  rw [huniv, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun _ _ ↦ measurableSet_singleton _)]
  simp_rw [sourceKernel_apply_singleton]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Finset.sum_congr rfl fun y hy ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hy)],
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add hp (mul_nonneg (Nat.cast_nonneg _) hr),
    Nat.cast_sub (Fin.pos x), Nat.cast_one, hsum, ENNReal.ofReal_one]

private lemma source_prob_bounds {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1) : p ≤ 1 ∧ r ≤ 1 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨by nlinarith, by nlinarith⟩

private lemma eq_one_of_not_two_le {N : ℕ} (hN1 : 1 ≤ N) (hN2 : ¬ 2 ≤ N) {p r : ℝ}
    (hsum : p + ((N : ℝ) - 1) * r = 1) : N = 1 ∧ p = 1 := by
  have h1 : N = 1 := by omega
  refine ⟨h1, ?_⟩; subst h1; simp at hsum; linarith

private lemma beliefSeq_of_one (r : ℝ) (k : ℕ) : beliefSeq 1 r k = 1 := by
  induction k with | zero => simp | succ k ih => simp [ih]

/-- The inductive belief sequence lies in `[0, 1]` whenever `1 ≤ N`, `0 ≤ p`, `0 ≤ r`, and
`p + (N - 1) r = 1`. -/
lemma beliefSeq_nonneg_and_le_one {N : ℕ} (hN : 1 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (k : ℕ) :
    0 ≤ beliefSeq p r k ∧ beliefSeq p r k ≤ 1 := by
  by_cases hN2 : 2 ≤ N
  · obtain ⟨hp1, hr1⟩ := source_prob_bounds hN2 hp hr hsum
    induction k with
    | zero => simp
    | succ k ih =>
      rw [beliefSeq_succ]
      exact ⟨add_nonneg (mul_nonneg hp ih.1) (mul_nonneg hr (sub_nonneg.mpr ih.2)), by nlinarith⟩
  · obtain ⟨rfl, rfl⟩ := eq_one_of_not_two_le hN hN2 hsum
    rw [beliefSeq_of_one]; exact ⟨by norm_num, le_rfl⟩

private lemma sourceKernel_pow_apply_singleton_of_two_le {N : ℕ} (hN : 2 ≤ N) (p r : ℝ)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hsum : p + ((N : ℝ) - 1) * r = 1) (k : ℕ) :
    ∀ x y : Fin N,
      ((sourceKernel N p r hp hr hsum) ^ k) x {y} =
        ENNReal.ofReal (if y = x then beliefSeq p r k else
          (1 - beliefSeq p r k) / ((N : ℝ) - 1)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN1ne : (N : ℝ) - 1 ≠ 0 := hN1pos.ne'
  have hN2nn : (0 : ℝ) ≤ (N : ℝ) - 2 := by linarith
  induction k with
  | zero =>
    intro x y
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hyx : y = x
    · rcases hyx with rfl; simp
    · simp [hyx, Ne.symm hyx]
  | succ k ih =>
    intro x y
    let b := beliefSeq p r k; let q := (1 - b) / ((N : ℝ) - 1)
    have hbk : 0 ≤ b ∧ b ≤ 1 := beliefSeq_nonneg_and_le_one (by omega) hp hr hsum k
    have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr hbk.2) hN1pos.le
    rw [Kernel.pow_add_apply_singleton _ k 1 x y, tsum_fintype]
    simp_rw [pow_one, ih, sourceKernel_apply_singleton]
    by_cases hyx : y = x
    · rcases hyx with rfl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_congr rfl fun c hc ↦ by
          have hcy : c ≠ y := Finset.ne_of_mem_erase hc
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcy,
            ite_eq_right_iff.mpr fun h ↦ absurd h hcy.symm, ← ENNReal.ofReal_mul hq_nn],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_fin,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, ← ENNReal.ofReal_mul hbk.1,
        ← ENNReal.ofReal_add (mul_nonneg hbk.1 hp) (mul_nonneg hN1pos.le (mul_nonneg hq_nn hr)),
        beliefSeq_succ]
      congr 1; simp only [q, b]; field_simp [hN1ne]
    · have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyx,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase (Finset.univ.erase x) _ hy_mem,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h hyx,
        ite_eq_right_iff.mpr fun h ↦ absurd h hyx, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_congr rfl fun c hc ↦ by
          have hcy : c ≠ y := Finset.ne_of_mem_erase hc
          have hcx : c ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcx,
            ite_eq_right_iff.mpr fun h ↦ absurd h hcy.symm, ← ENNReal.ofReal_mul hq_nn],
        Finset.sum_const, Finset.card_erase_of_mem hy_mem,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        show N - 1 - 1 = N - 2 by omega, Nat.cast_sub hN, Nat.cast_ofNat,
        ← ENNReal.ofReal_mul hbk.1, ← ENNReal.ofReal_mul hq_nn,
        ← ENNReal.ofReal_add (mul_nonneg hq_nn hp) (mul_nonneg hN2nn (mul_nonneg hq_nn hr)),
        ← ENNReal.ofReal_add (mul_nonneg hbk.1 hr)
          (add_nonneg (mul_nonneg hq_nn hp) (mul_nonneg hN2nn (mul_nonneg hq_nn hr))),
        beliefSeq_succ]
      congr 1; simp only [q, b]; field_simp [hN1ne]; linear_combination hsum

variable (N : ℕ) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hsum : p + ((N : ℝ) - 1) * r = 1)

/-- Canonical path law on `ℕ → Fin N` of the symmetric $N$-state source Markov chain started at
`x₀`. -/
noncomputable def sourceChainLaw (x₀ : Fin N) : Measure (ℕ → Fin N) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (sourceKernel N p r hp hr hsum)

lemma sourceChainLaw_def (x₀ : Fin N) :
    sourceChainLaw N p r hp hr hsum x₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (sourceKernel N p r hp hr hsum) := rfl

/-- `sourceChainLaw` is a probability measure on path space `ℕ → Fin N`. -/
instance instIsProbabilityMeasureSourceChainLaw (x₀ : Fin N) :
    IsProbabilityMeasure (sourceChainLaw N p r hp hr hsum x₀) :=
  inferInstanceAs (IsProbabilityMeasure
    (TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (sourceKernel N p r hp hr hsum)))

/-- The coordinate process on `ℕ → Fin N` under `sourceChainLaw` is a filtered Markov chain
relative to `Filtration.piLE` with transition kernel `sourceKernel`. -/
theorem isMarkovChain_sourceChainLaw (x₀ : Fin N) :
    TauCeti.Probability.IsMarkovChain Filtration.piLE (fun t (ω : ℕ → Fin N) ↦ ω t)
      (sourceKernel N p r hp hr hsum) (sourceChainLaw N p r hp hr hsum x₀) :=
  TauCeti.Probability.isMarkovChain_markovChainLaw (Measure.dirac x₀)
    (sourceKernel N p r hp hr hsum)

/-- Diagonal $k$-step transition probability of `sourceKernel` equals `beliefSeq p r k`. -/
theorem sourceKernel_pow_apply_singleton_eq (x₀ : Fin N) (k : ℕ) :
    ((sourceKernel N p r hp hr hsum) ^ k) x₀ {x₀} = ENNReal.ofReal (beliefSeq p r k) := by
  by_cases hN : 2 ≤ N
  · simpa using sourceKernel_pow_apply_singleton_of_two_le hN p r hp hr hsum k x₀ x₀
  · obtain ⟨rfl, rfl⟩ := eq_one_of_not_two_le (Fin.pos x₀) hN hsum
    have hsing : ({x₀} : Set (Fin 1)) = Set.univ := by ext y; simp [Subsingleton.elim y x₀]
    rw [hsing, measure_univ, beliefSeq_of_one, ENNReal.ofReal_one]

/-- Off-diagonal $k$-step transition probability of `sourceKernel` equals
`(1 - beliefSeq p r k) / (N - 1)`. -/
theorem sourceKernel_pow_apply_singleton_ne {x₀ y : Fin N} (hy : y ≠ x₀) (k : ℕ) :
    ((sourceKernel N p r hp hr hsum) ^ k) x₀ {y} =
      ENNReal.ofReal ((1 - beliefSeq p r k) / ((N : ℝ) - 1)) := by
  have hN : 2 ≤ N := by
    have hlt : 1 < Fintype.card (Fin N) := Fintype.one_lt_card_iff.mpr ⟨y, x₀, hy⟩
    rw [Fintype.card_fin] at hlt; omega
  simpa [hy] using sourceKernel_pow_apply_singleton_of_two_le hN p r hp hr hsum k x₀ y

/-- Exact time-`t` match probability under `sourceChainLaw` in `ℝ≥0∞`. -/
theorem sourceChainLaw_eval_eq (x₀ : Fin N) (t : ℕ) :
    sourceChainLaw N p r hp hr hsum x₀ {ω | ω t = x₀} = ENNReal.ofReal (beliefSeq p r t) := by
  rw [sourceChainLaw_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind (Kernel.measurable _), sourceKernel_pow_apply_singleton_eq]

/-- Exact time-`t` match probability under `sourceChainLaw` in `ℝ`. -/
theorem sourceChainLaw_real_eval_eq (x₀ : Fin N) (t : ℕ) :
    (sourceChainLaw N p r hp hr hsum x₀).real {ω | ω t = x₀} = beliefSeq p r t := by
  rw [Measure.real_def, sourceChainLaw_eval_eq,
    ENNReal.toReal_ofReal (beliefSeq_nonneg_and_le_one (Fin.pos x₀) hp hr hsum t).1]

end SourceChainRealization

/-! ### 2. Filtered Belief Evolution and Marginal Recursion -/

section BeliefEvolution

private lemma integral_ite_one_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet {ω | P ω}) :
    ∫ ω, (if P ω then (1 : ℝ) else 0) ∂μ = μ.real {ω | P ω} := by
  have hind : (fun ω ↦ if P ω then (1 : ℝ) else 0) =
      ({ω | P ω}).indicator (fun _ ↦ (1 : ℝ)) := by ext ω; by_cases h : P ω <;> simp [h]
  rw [hind, integral_indicator_const (1 : ℝ) hP, smul_eq_mul, mul_one]

private lemma measureReal_eq_sum_erase {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → Fin N} (hY : Measurable Y) {A : Set Ω} (hA : MeasurableSet A)
    (x₀ : Fin N) :
    μ.real {ω | ω ∈ A ∧ Y ω ≠ x₀} = ∑ S ∈ Finset.univ.erase x₀, μ.real {ω | ω ∈ A ∧ Y ω = S} := by
  have hpart : {ω | ω ∈ A ∧ Y ω ≠ x₀} = ⋃ S ∈ Finset.univ.erase x₀, {ω | ω ∈ A ∧ Y ω = S} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ,
      and_true]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Y ω, h2, h1, rfl⟩, fun ⟨S, hS, h1, h2⟩ ↦ ⟨h1, h2.symm ▸ hS⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ.erase x₀ : Set (Fin N))
      fun S ↦ {ω | ω ∈ A ∧ Y ω = S} :=
    fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hab (h1.2.symm.trans h2.2)
  rw [Measure.real_def, hpart,
    measure_biUnion_finset hdisj fun S _ ↦ hA.inter (hY (measurableSet_singleton S)),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]; rfl

private lemma integral_indicator_sourceKernel {N : ℕ} {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (x z : Fin N) :
    ∫ y, (if y = z then (1 : ℝ) else 0) ∂(sourceKernel N p r hp hr hsum x) =
      if x = z then p else r := by
  rw [integral_ite_one_zero (measurableSet_singleton z), Measure.real_def,
    Set.ofPred_eq_eq_singleton, sourceKernel_apply_singleton]
  by_cases hxz : x = z
  · rcases hxz with rfl; simp [ENNReal.toReal_ofReal hp]
  · simp [hxz, Ne.symm hxz, ENNReal.toReal_ofReal hr]

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → Fin N} {μ : Measure Ω} {p r : ℝ}

/-- Filtered conditional expectation of matching an `ℱ t`-measurable estimate `Xhat` at time
`t + 1` under any Markov realization with transition kernel `sourceKernel`. -/
theorem condExp_eq_const_of_isMarkovChain [IsFiniteMeasure μ] (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1)
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X (sourceKernel N p r hp hr hsum) μ)
    (t : ℕ) {Xhat : Ω → Fin N} (hXhat : Measurable[ℱ t] Xhat) :
    μ[fun ω ↦ if X (t + 1) ω = Xhat ω then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
      fun ω ↦ if X t ω = Xhat ω then p else r := by
  have hXnext : Measurable (X (t + 1)) := (hMC.adapted (t + 1)).mono (ℱ.le (t + 1)) le_rfl
  let g : Fin N → Ω → ℝ := fun z ω ↦ if Xhat ω = z then (1 : ℝ) else 0
  let f : Fin N → Fin N → ℝ := fun z y ↦ if y = z then (1 : ℝ) else 0
  have hdecomp : (fun ω ↦ if X (t + 1) ω = Xhat ω then (1 : ℝ) else 0) =
      ∑ z : Fin N, g z * fun ω ↦ f z (X (t + 1) ω) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (Xhat ω)]
    · simp [g, f]
    · intro z _ hz; simp [g, Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm_int : ∀ z : Fin N, Integrable (g z * fun ω ↦ f z (X (t + 1) ω)) μ := fun z ↦
    ⟨((Measurable.ite ((hXhat.mono (ℱ.le t) le_rfl) (measurableSet_singleton z))
        measurable_const measurable_const).mul
        ((measurable_of_countable (f z)).comp hXnext)).aestronglyMeasurable,
      .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ by
        simp only [Pi.mul_apply, g, f]; split_ifs <;> norm_num)⟩
  have hterm_ce : ∀ z : Fin N,
      μ[g z * fun ω ↦ f z (X (t + 1) ω) | ℱ t] =ᵐ[μ]
        fun ω ↦ g z ω * (if X t ω = z then p else r) := fun z ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (Measurable.ite (hXhat (measurableSet_singleton z)) measurable_const
        measurable_const).stronglyMeasurable (hterm_int z)
      ⟨((measurable_of_countable (f z)).comp hXnext).aestronglyMeasurable,
        .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ by
          simp only [f]; split_ifs <;> norm_num)⟩
    have hstep := hMC.condExp_eq t (f z) (measurable_of_countable _)
      ⟨1, fun y ↦ by simp only [f]; split_ifs <;> norm_num⟩
    filter_upwards [hpull, hstep] with ω hω1 hω2
    have heval := integral_indicator_sourceKernel hp hr hsum (X t ω) z
    simpa only [Pi.mul_apply, hω2, f, heval, g, Set.mem_singleton_iff] using hω1
  have hsum_ce := condExp_finsetSum (μ := μ) (m := ℱ t) (s := Finset.univ)
    (f := fun z ↦ g z * fun ω ↦ f z (X (t + 1) ω)) fun z _ ↦ hterm_int z
  rw [hdecomp]
  filter_upwards [hsum_ce, ae_all_iff.mpr hterm_ce] with ω hω1 hω2
  rw [hω1, Finset.sum_apply, Finset.sum_congr rfl fun z _ ↦ hω2 z, Finset.sum_eq_single (Xhat ω)]
  · simp only [g, ↓reduceIte, one_mul]
  · intro z _ hz; simp [g, Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Filtered conditional probability of remaining at the updated state `X t` equals `p`. -/
theorem condExp_eq_update_of_isMarkovChain [IsFiniteMeasure μ] (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1)
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X (sourceKernel N p r hp hr hsum) μ) (t : ℕ) :
    μ[fun ω ↦ if X (t + 1) ω = X t ω then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ] fun _ ↦ p := by
  filter_upwards [condExp_eq_const_of_isMarkovChain hp hr hsum hMC t (hMC.adapted t)] with ω hω
  simpa using hω

/-- Off-diagonal conditional transition probability decomposition over all states `S ≠ x₀`:
conditioned on `X t ≠ x₀`, the probability that `X (t + 1) = x₀` equals `r`. -/
theorem condProb_ne_eq_of_isMarkovChain [IsFiniteMeasure μ] (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1)
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X (sourceKernel N p r hp hr hsum) μ)
    (t : ℕ) (x₀ : Fin N) (hne : μ.real {ω | X t ω ≠ x₀} ≠ 0) :
    μ.real {ω | X (t + 1) ω = x₀ ∧ X t ω ≠ x₀} / μ.real {ω | X t ω ≠ x₀} = r := by
  have hXt : Measurable (X t) := (hMC.adapted t).mono (ℱ.le t) le_rfl
  have hnext_ms : MeasurableSet {ω | X (t + 1) ω = x₀} :=
    ((hMC.adapted (t + 1)).mono (ℱ.le (t + 1)) le_rfl) (measurableSet_singleton x₀)
  have hind_eq : (fun ω ↦ if X (t + 1) ω = x₀ then (1 : ℝ) else 0) =
      ({ω | X (t + 1) ω = x₀}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h : X (t + 1) ω = x₀ <;> simp [h]
  have hint : Integrable (fun ω ↦ if X (t + 1) ω = x₀ then (1 : ℝ) else 0) μ := by
    rw [hind_eq]; exact (integrable_const (1 : ℝ)).indicator hnext_ms
  have hterm : ∀ S ∈ Finset.univ.erase x₀,
      μ.real {ω | X (t + 1) ω = x₀ ∧ X t ω = S} = r * μ.real {ω | X t ω = S} := fun S hS ↦ by
    have hAS : MeasurableSet[ℱ t] {ω | X t ω = S} := (hMC.adapted t) (measurableSet_singleton S)
    have hlhs : ∫ ω in {ω | X t ω = S}, (if X (t + 1) ω = x₀ then (1 : ℝ) else 0) ∂μ =
        μ.real {ω | X (t + 1) ω = x₀ ∧ X t ω = S} := by
      rw [hind_eq, setIntegral_indicator hnext_ms, setIntegral_const, smul_eq_mul, mul_one,
        Set.inter_comm]; rfl
    rw [← hlhs, ← setIntegral_condExp (ℱ.le t) hint hAS,
      setIntegral_congr_ae (g := fun _ ↦ r) (ℱ.le t _ hAS)
        ((condExp_eq_const_of_isMarkovChain hp hr hsum hMC t (Xhat := fun _ ↦ x₀)
          measurable_const).mono fun ω hω hmem ↦ by
          dsimp only [Set.mem_ofPred_eq] at hω hmem
          rw [hω, hmem, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hS)]),
      setIntegral_const, smul_eq_mul, mul_comm]
  have hnum := measureReal_eq_sum_erase (μ := μ) hXt hnext_ms x₀
  simp_rw [Set.mem_ofPred_eq] at hnum
  have hden : μ.real {ω | X t ω ≠ x₀} = ∑ S ∈ Finset.univ.erase x₀, μ.real {ω | X t ω = S} := by
    simpa using measureReal_eq_sum_erase (μ := μ) hXt MeasurableSet.univ x₀
  rw [hnum, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hden,
    mul_div_cancel_right₀ r hne]

/-- Unconditional probability of staying at the current state after a fresh update equals `p`. -/
theorem prob_eq_update_of_isMarkovChain [IsProbabilityMeasure μ] (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1)
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X (sourceKernel N p r hp hr hsum) μ) (t : ℕ) :
    μ.real {ω | X (t + 1) ω = X t ω} = p := by
  have hms : MeasurableSet {ω | X (t + 1) ω = X t ω} :=
    measurableSet_eq_fun ((hMC.adapted (t + 1)).mono (ℱ.le (t + 1)) le_rfl)
      ((hMC.adapted t).mono (ℱ.le t) le_rfl)
  calc μ.real {ω | X (t + 1) ω = X t ω}
      = ∫ ω, (if X (t + 1) ω = X t ω then (1 : ℝ) else 0) ∂μ := (integral_ite_one_zero hms).symm
    _ = ∫ ω, μ[fun ω ↦ if X (t + 1) ω = X t ω then (1 : ℝ) else 0 | ℱ t] ω ∂μ :=
          (integral_condExp (ℱ.le t)).symm
    _ = ∫ _ω, p ∂μ := integral_congr_ae (condExp_eq_update_of_isMarkovChain hp hr hsum hMC t)
    _ = p := by simp [Measure.real_def]

/-- Marginal correctness-probability recursion for any `ℱ t`-measurable estimate `Xhat` when no
new update is received: `Pr(X(t+1) = Xhat) = p * Pr(X(t) = Xhat) + r * (1 - Pr(X(t) = Xhat))`. -/
theorem prob_eq_of_isMarkovChain [IsProbabilityMeasure μ] (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1)
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X (sourceKernel N p r hp hr hsum) μ)
    (t : ℕ) {Xhat : Ω → Fin N} (hXhat : Measurable[ℱ t] Xhat) :
    μ.real {ω | X (t + 1) ω = Xhat ω} =
      p * μ.real {ω | X t ω = Xhat ω} + r * (1 - μ.real {ω | X t ω = Xhat ω}) := by
  have hXhat_amb : Measurable Xhat := hXhat.mono (ℱ.le t) le_rfl
  have hms_next : MeasurableSet {ω | X (t + 1) ω = Xhat ω} :=
    measurableSet_eq_fun ((hMC.adapted (t + 1)).mono (ℱ.le (t + 1)) le_rfl) hXhat_amb
  have hms_eq : MeasurableSet {ω | X t ω = Xhat ω} :=
    measurableSet_eq_fun ((hMC.adapted t).mono (ℱ.le t) le_rfl) hXhat_amb
  have hms_ne : MeasurableSet {ω | X t ω ≠ Xhat ω} := hms_eq.compl
  have hrhs_fun : (fun ω ↦ if X t ω = Xhat ω then p else r) =
      fun ω ↦ ({ω | X t ω = Xhat ω}).indicator (fun _ ↦ p) ω +
        ({ω | X t ω ≠ Xhat ω}).indicator (fun _ ↦ r) ω := by
    ext ω; by_cases h : X t ω = Xhat ω <;> simp [h]
  have hcompl : μ.real {ω | X t ω ≠ Xhat ω} = 1 - μ.real {ω | X t ω = Xhat ω} := by
    change μ.real {ω | ¬ X t ω = Xhat ω} = 1 - μ.real {ω | X t ω = Xhat ω}
    rw [← Set.compl_ofPred, measureReal_compl hms_eq, Measure.real_def, measure_univ,
      ENNReal.toReal_one]
  calc μ.real {ω | X (t + 1) ω = Xhat ω}
      = ∫ ω, (if X (t + 1) ω = Xhat ω then (1 : ℝ) else 0) ∂μ :=
          (integral_ite_one_zero hms_next).symm
    _ = ∫ ω, μ[fun ω ↦ if X (t + 1) ω = Xhat ω then (1 : ℝ) else 0 | ℱ t] ω ∂μ :=
          (integral_condExp (ℱ.le t)).symm
    _ = ∫ ω, (if X t ω = Xhat ω then p else r) ∂μ :=
          integral_congr_ae (condExp_eq_const_of_isMarkovChain hp hr hsum hMC t hXhat)
    _ = p * μ.real {ω | X t ω = Xhat ω} + r * (1 - μ.real {ω | X t ω = Xhat ω}) := by
          rw [hrhs_fun,
            integral_add ((integrable_const p).indicator hms_eq)
              ((integrable_const r).indicator hms_ne),
            integral_indicator_const p hms_eq, integral_indicator_const r hms_ne,
            smul_eq_mul, smul_eq_mul, hcompl]; ring

/-- Marginal recursion for the probability of matching a fixed state `x₀`. -/
theorem prob_eq_const_of_isMarkovChain [IsProbabilityMeasure μ] (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1)
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X (sourceKernel N p r hp hr hsum) μ)
    (t : ℕ) (x₀ : Fin N) :
    μ.real {ω | X (t + 1) ω = x₀} =
      p * μ.real {ω | X t ω = x₀} + r * (1 - μ.real {ω | X t ω = x₀}) :=
  prob_eq_of_isMarkovChain hp hr hsum hMC t (Xhat := fun _ ↦ x₀) measurable_const

end BeliefEvolution

/-! ### 3. Pathwise System Dynamics -/

section PathwiseDynamics

/-- One-step monitor estimate update: adopts `x` when `d && c = true`, else retains `xhat`. -/
def estimateStep {N : ℕ} (x xhat : Fin N) (d c : Bool) : Fin N := if d && c then x else xhat

lemma estimateStep_def {N : ℕ} (x xhat : Fin N) (d c : Bool) :
    estimateStep x xhat d c = if d && c then x else xhat := rfl
@[simp, grind =] lemma estimateStep_true_true {N : ℕ} (x xhat : Fin N) :
    estimateStep x xhat true true = x := rfl
@[simp, grind =] lemma estimateStep_false_left {N : ℕ} (x xhat : Fin N) (c : Bool) :
    estimateStep x xhat false c = xhat := rfl
@[simp, grind =] lemma estimateStep_false_right {N : ℕ} (x xhat : Fin N) (d : Bool) :
    estimateStep x xhat d false = xhat := by cases d <;> rfl

/-- Pathwise monitor estimate process `Xhat(t)` driven by source trajectory `x`, actions `d`,
channel realizations `c`, and initial estimate `xhat₀`. -/
def estimateProcess {N : ℕ} (x : ℕ → Fin N) (d c : ℕ → Bool) (xhat₀ : Fin N) : ℕ → Fin N
  | 0 => xhat₀
  | t + 1 => estimateStep (x t) (estimateProcess x d c xhat₀ t) (d t) (c t)

@[simp, grind =] lemma estimateProcess_zero {N : ℕ} (x : ℕ → Fin N) (d c : ℕ → Bool)
    (xhat₀ : Fin N) : estimateProcess x d c xhat₀ 0 = xhat₀ := rfl
@[simp, grind =] lemma estimateProcess_succ {N : ℕ} (x : ℕ → Fin N) (d c : ℕ → Bool)
    (xhat₀ : Fin N) (t : ℕ) :
    estimateProcess x d c xhat₀ (t + 1) =
      estimateStep (x t) (estimateProcess x d c xhat₀ t) (d t) (c t) := rfl

/-- One-step Age of Information update on `ℕ+`: resets to `1` on `d && c`, else increments. -/
def aoiProcessStep (a : ℕ+) (d c : Bool) : ℕ+ := if d && c then 1 else a + 1

lemma aoiProcessStep_def (a : ℕ+) (d c : Bool) :
    aoiProcessStep a d c = if d && c then 1 else a + 1 := rfl

/-- Pathwise Age of Information process `a(t)` on `ℕ+`. -/
def aoiProcess (d c : ℕ → Bool) (a₀ : ℕ+) : ℕ → ℕ+
  | 0 => a₀
  | t + 1 => aoiProcessStep (aoiProcess d c a₀ t) (d t) (c t)

@[simp, grind =] lemma aoiProcess_zero (d c : ℕ → Bool) (a₀ : ℕ+) : aoiProcess d c a₀ 0 = a₀ := rfl
@[simp, grind =] lemma aoiProcess_succ (d c : ℕ → Bool) (a₀ : ℕ+) (t : ℕ) :
    aoiProcess d c a₀ (t + 1) = aoiProcessStep (aoiProcess d c a₀ t) (d t) (c t) := rfl

/-- Sampling timestamp `g(t) ∈ ℤ` of the last successfully received update, initialized at `g₀`. -/
def lastSuccessOffset (d c : ℕ → Bool) (g₀ : ℤ) : ℕ → ℤ
  | 0 => g₀
  | t + 1 => if d t && c t then (t : ℤ) else lastSuccessOffset d c g₀ t

@[simp, grind =] lemma lastSuccessOffset_zero (d c : ℕ → Bool) (g₀ : ℤ) :
    lastSuccessOffset d c g₀ 0 = g₀ := rfl
@[simp, grind =] lemma lastSuccessOffset_succ (d c : ℕ → Bool) (g₀ : ℤ) (t : ℕ) :
    lastSuccessOffset d c g₀ (t + 1) =
      if d t && c t then (t : ℤ) else lastSuccessOffset d c g₀ t := rfl

/-- Exact timestamp identity `a(t) = t - g(t)` for every time slot `t : ℕ` when `g(0) = -a(0)`. -/
theorem aoiProcess_eq_sub_lastSuccess (d c : ℕ → Bool) (a₀ : ℕ+) (t : ℕ) :
    ((aoiProcess d c a₀ t : ℕ) : ℤ) = (t : ℤ) - lastSuccessOffset d c (-(a₀ : ℤ)) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [aoiProcess_succ, aoiProcessStep_def, lastSuccessOffset_succ]
    cases d t && c t
    · simp only [Bool.false_eq_true, ↓reduceIte, PNat.add_coe, PNat.val_ofNat, Nat.cast_add,
        Nat.cast_one]; linarith
    · simp only [↓reduceIte, PNat.val_ofNat, Nat.cast_one, Nat.cast_add]; ring

/-- Once at least one successful update has been received (`0 ≤ g(t)`), the monitor estimate at
time `t` equals the source state sampled at `g(t)`. -/
theorem estimateProcess_eq_at_lastSuccess {N : ℕ} (x : ℕ → Fin N) (d c : ℕ → Bool) (xhat₀ : Fin N)
    (a₀ : ℕ+) (t : ℕ) (hg : 0 ≤ lastSuccessOffset d c (-(a₀ : ℤ)) t) :
    estimateProcess x d c xhat₀ t = x (lastSuccessOffset d c (-(a₀ : ℤ)) t).toNat := by
  induction t with
  | zero =>
    exfalso; simp only [lastSuccessOffset_zero, Left.nonneg_neg_iff] at hg
    have : (0 : ℤ) < (a₀ : ℕ) := Nat.cast_pos.mpr a₀.pos; linarith
  | succ t ih =>
    rw [estimateProcess_succ, estimateStep_def]; rw [lastSuccessOffset_succ] at hg ⊢
    cases h : d t && c t
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hg ⊢; exact ih hg
    · simp only [↓reduceIte, Int.toNat_natCast]

/-- Pathwise belief sequence driven by deterministic actions `d` and channel realizations `c`. -/
def beliefProcess (p r : ℝ) (d c : ℕ → Bool) (π₀ : ℝ) : ℕ → ℝ
  | 0 => π₀
  | t + 1 =>
    if d t && c t then p else
      p * beliefProcess p r d c π₀ t + r * (1 - beliefProcess p r d c π₀ t)

@[simp, grind =] lemma beliefProcess_zero (p r : ℝ) (d c : ℕ → Bool) (π₀ : ℝ) :
    beliefProcess p r d c π₀ 0 = π₀ := rfl
@[simp, grind =] lemma beliefProcess_succ (p r : ℝ) (d c : ℕ → Bool) (π₀ : ℝ) (t : ℕ) :
    beliefProcess p r d c π₀ (t + 1) =
      if d t && c t then p else
        p * beliefProcess p r d c π₀ t + r * (1 - beliefProcess p r d c π₀ t) := rfl

/-- When initialized consistently with `a₀`, `beliefProcess` depends only on the current AoI
index via `beliefSeq`. -/
theorem beliefProcess_eq_beliefSeq_aoiProcess (p r : ℝ) (d c : ℕ → Bool) (a₀ : ℕ+) (t : ℕ) :
    beliefProcess p r d c (beliefSeq p r (a₀ : ℕ)) t =
      beliefSeq p r (aoiProcess d c a₀ t : ℕ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [beliefProcess_succ, aoiProcess_succ, aoiProcessStep_def]
    cases d t && c t
    · simp only [Bool.false_eq_true, ↓reduceIte, PNat.add_coe, PNat.val_ofNat, ih, beliefSeq_succ]
    · simp only [↓reduceIte, PNat.val_ofNat, beliefSeq_one]

/-- The pathwise monitor estimate is adapted to `ℱ` for deterministic action and channel sequences.
-/
lemma measurable_estimateProcess {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → Fin N} (hX : Adapted ℱ X) (d c : ℕ → Bool)
    {Xhat₀ : Ω → Fin N} (hXhat₀ : Measurable[ℱ 0] Xhat₀) (t : ℕ) :
    Measurable[ℱ t] (fun ω ↦ estimateProcess (fun s ↦ X s ω) d c (Xhat₀ ω) t) := by
  induction t with
  | zero => simpa using hXhat₀
  | succ t ih =>
    simp only [estimateProcess_succ, estimateStep_def]
    cases d t && c t
    · exact ih.mono (ℱ.mono (Nat.le_succ t)) le_rfl
    · exact (hX t).mono (ℱ.mono (Nat.le_succ t)) le_rfl

/-- Under any Markov realization of the source, the monitor correctness probability along
`estimateProcess` satisfies the exact belief evolution `beliefProcess`. -/
theorem prob_estimateProcess_eq_beliefProcess {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → Fin N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hsum : p + ((N : ℝ) - 1) * r = 1)
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X (sourceKernel N p r hp hr hsum) μ)
    (d c : ℕ → Bool) {Xhat₀ : Ω → Fin N} (hXhat₀ : Measurable[ℱ 0] Xhat₀) (t : ℕ) :
    μ.real {ω | X t ω = estimateProcess (fun s ↦ X s ω) d c (Xhat₀ ω) t} =
      beliefProcess p r d c (μ.real {ω | X 0 ω = Xhat₀ ω}) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [beliefProcess_succ]; simp only [estimateProcess_succ, estimateStep_def]
    cases d t && c t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [prob_eq_of_isMarkovChain hp hr hsum hMC t
        (measurable_estimateProcess hMC.adapted d c hXhat₀ t), ih]
    · simp only [↓reduceIte]; exact prob_eq_update_of_isMarkovChain hp hr hsum hMC t

/-- Pathwise Mean Age of Incorrect Information process `b(t) = b^{j(t)}` driven by actions `d`
and channel realizations `c`. -/
def maoiiProcess (p r : ℝ) (d c : ℕ → Bool) (j₀ : ℕ+) (t : ℕ) : ℝ :=
  maoiiCost p r (aoiProcess d c j₀ t)

lemma maoiiProcess_def (p r : ℝ) (d c : ℕ → Bool) (j₀ : ℕ+) (t : ℕ) :
    maoiiProcess p r d c j₀ t = maoiiCost p r (aoiProcess d c j₀ t) := rfl
@[simp, grind =] lemma maoiiProcess_zero (p r : ℝ) (d c : ℕ → Bool) (j₀ : ℕ+) :
    maoiiProcess p r d c j₀ 0 = maoiiCost p r j₀ := rfl

/-- One-step evolution of `maoiiProcess`: resets to `maoiiCost p r 1` on a scheduled successful
transmission and advances to `maoiiCost p r (j(t) + 1)` otherwise. -/
theorem maoiiProcess_succ (p r : ℝ) (d c : ℕ → Bool) (j₀ : ℕ+) (t : ℕ) :
    maoiiProcess p r d c j₀ (t + 1) =
      if d t && c t then maoiiCost p r 1 else maoiiCost p r (aoiProcess d c j₀ t + 1) := by
  rw [maoiiProcess_def, aoiProcess_succ, aoiProcessStep_def]; cases d t && c t <;> rfl

end PathwiseDynamics

/-! ### 4. Age of Incorrect Information Random Variable Law and Expectation -/

section IncorrectAgeLaw

/-- Last time index in `{0, …, j}` at which the trajectory `ω` equals `x₀` (defaulting to `0` if
no match occurs). -/
def lastMatchTime {N : ℕ} (x₀ : Fin N) (j : ℕ) (ω : ℕ → Fin N) : ℕ :=
  ((Finset.range (j + 1)).filter fun s ↦ ω s = x₀).sup id

lemma lastMatchTime_def {N : ℕ} (x₀ : Fin N) (j : ℕ) (ω : ℕ → Fin N) :
    lastMatchTime x₀ j ω = ((Finset.range (j + 1)).filter fun s ↦ ω s = x₀).sup id := rfl

/-- `lastMatchTime x₀ j ω` never exceeds `j`. -/
theorem lastMatchTime_le {N : ℕ} (x₀ : Fin N) (j : ℕ) (ω : ℕ → Fin N) :
    lastMatchTime x₀ j ω ≤ j := by
  rw [lastMatchTime_def]; refine Finset.sup_le fun s hs ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hs; dsimp only [id]; omega

private lemma lastMatchTime_eq_iff {N : ℕ} {x₀ : Fin N} {j m : ℕ} {ω : ℕ → Fin N}
    (hm : m ≤ j) (h0 : ω 0 = x₀ ∨ 0 < m) :
    lastMatchTime x₀ j ω = m ↔ ω m = x₀ ∧ ∀ s, m < s → s ≤ j → ω s ≠ x₀ := by
  constructor
  · intro heq
    have hne : ((Finset.range (j + 1)).filter fun s ↦ ω s = x₀).Nonempty := by
      rcases h0 with hω0 | hmpos
      · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos j), hω0⟩⟩
      · by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [lastMatchTime_def, hemp, Finset.sup_empty, Nat.bot_eq_zero] at heq; omega
    obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [lastMatchTime_def] at heq; rw [Finset.mem_filter] at hs
    have hsm : s = m := by simpa only [id] using hsup.symm.trans heq
    refine ⟨hsm ▸ hs.2, fun u hu1 hu2 hux ↦ ?_⟩
    have hule : u ≤ lastMatchTime x₀ j ω := Finset.le_sup (f := id) (b := u)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hux⟩)
    rw [lastMatchTime_def] at hule; omega
  · rintro ⟨hmx, hne⟩
    have hge : m ≤ lastMatchTime x₀ j ω := Finset.le_sup (f := id) (b := m)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmx⟩)
    have hle : lastMatchTime x₀ j ω ≤ m := by
      rw [lastMatchTime_def]; refine Finset.sup_le fun s hs ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hs; dsimp only [id]
      by_contra hlt; exact hne s (by omega) (by omega) hs.2
    omega

/-- Measurability of `lastMatchTime x₀ j` on path space `ℕ → Fin N`. -/
theorem measurable_lastMatchTime {N : ℕ} (x₀ : Fin N) (j : ℕ) :
    Measurable (lastMatchTime x₀ j) := by
  let g : (Fin (j + 1) → Fin N) → ℕ := fun w ↦
    ((Finset.univ : Finset (Fin (j + 1))).filter fun i ↦ w i = x₀).sup Fin.val
  have hcomp : lastMatchTime x₀ j = g ∘ fun (ω : ℕ → Fin N) (i : Fin (j + 1)) ↦ ω i.1 := by
    ext ω; rw [Function.comp_apply, lastMatchTime_def]
    refine le_antisymm (Finset.sup_le fun s hs ↦ ?_) (Finset.sup_le fun i hi ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hs
      exact Finset.le_sup (f := Fin.val) (b := ⟨s, hs.1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩)
    · rw [Finset.mem_filter] at hi
      exact Finset.le_sup (f := id) (b := i.1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi.2⟩)
  rw [hcomp]
  exact (measurable_of_countable g).comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)

/-- Age of Incorrect Information random variable `j - lastMatchTime x₀ j ω` at elapsed time `j`
since the last successfully received state `x₀`. -/
def incorrectAgeRV {N : ℕ} (x₀ : Fin N) (j : ℕ) (ω : ℕ → Fin N) : ℕ := j - lastMatchTime x₀ j ω

lemma incorrectAgeRV_def {N : ℕ} (x₀ : Fin N) (j : ℕ) (ω : ℕ → Fin N) :
    incorrectAgeRV x₀ j ω = j - lastMatchTime x₀ j ω := rfl

/-- `incorrectAgeRV x₀ j ω` never exceeds `j`. -/
theorem incorrectAgeRV_le {N : ℕ} (x₀ : Fin N) (j : ℕ) (ω : ℕ → Fin N) :
    incorrectAgeRV x₀ j ω ≤ j := Nat.sub_le j _

/-- Measurability of `incorrectAgeRV x₀ j` on path space `ℕ → Fin N`. -/
theorem measurable_incorrectAgeRV {N : ℕ} (x₀ : Fin N) (j : ℕ) :
    Measurable (incorrectAgeRV x₀ j) :=
  (measurable_of_countable fun m : ℕ ↦ j - m).comp (measurable_lastMatchTime x₀ j)

private lemma sourceChainLaw_prefix_set {N : ℕ} {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (x₀ : Fin N) (n : ℕ)
    (P : (Fin (n + 1) → Fin N) → Prop) [DecidablePred P] :
    sourceChainLaw N p r hp hr hsum x₀ {ω | P (fun i : Fin (n + 1) ↦ ω i.1)} =
      ∑ w ∈ Finset.univ.filter P,
        Measure.dirac x₀ {w 0} *
          ∏ i : Fin n, sourceKernel N p r hp hr hsum (w i.castSucc) {w i.succ} := by
  let proj : (ℕ → Fin N) → (Fin (n + 1) → Fin N) := fun ω i ↦ ω i.1
  have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hset : {ω : ℕ → Fin N | P (proj ω)} = proj ⁻¹' (⋃ w ∈ Finset.univ.filter P, {w}) := by
    ext ω; simp [proj]
  rw [hset, ← Measure.map_apply hproj
      (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun w _ ↦
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
      (Measure.dirac x₀) (sourceKernel N p r hp hr hsum) n w

private lemma sum_sourceKernel_erase {N : ℕ} {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (x₀ z : Fin N) :
    ∑ y ∈ Finset.univ.erase x₀, sourceKernel N p r hp hr hsum z {y} =
      ENNReal.ofReal (if z = x₀ then 1 - p else 1 - r) := by
  have huniv : ∑ y : Fin N, sourceKernel N p r hp hr hsum z {y} = 1 := by
    have hset : (Set.univ : Set (Fin N)) = ⋃ y ∈ (Finset.univ : Finset (Fin N)), {y} := by
      ext y; simp
    rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _), ← hset, measure_univ]
  have hadd := Finset.add_sum_erase Finset.univ
    (fun y : Fin N ↦ sourceKernel N p r hp hr hsum z {y}) (Finset.mem_univ x₀)
  rw [huniv, sourceKernel_apply_singleton] at hadd
  rw [show ∑ y ∈ Finset.univ.erase x₀, sourceKernel N p r hp hr hsum z {y} =
        1 - ENNReal.ofReal (if x₀ = z then p else r) by
      rw [← hadd, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top],
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by split_ifs <;> assumption)]
  by_cases hz : z = x₀
  · rcases hz with rfl; simp
  · simp [hz, Ne.symm hz]

private lemma sourceChainLaw_tailAvoid {N : ℕ} {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (x₀ : Fin N) (m : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      sourceChainLaw N p r hp hr hsum x₀
        {ω | ω m = x₀ ∧ ∀ s, m < s → s ≤ m + k → ω s ≠ x₀} =
        ENNReal.ofReal (beliefSeq p r m * (1 - p) * (1 - r) ^ (k - 1)) := by
  by_cases hN : 2 ≤ N
  · obtain ⟨hp1, hr1⟩ := source_prob_bounds hN hp hr hsum
    have hbm := beliefSeq_nonneg_and_le_one (by omega) hp hr hsum m
    let κ := sourceKernel N p r hp hr hsum
    let P : ∀ n : ℕ, (Fin (n + 1) → Fin N) → Prop := fun n w ↦
      ∀ i : Fin (n + 1), (i.1 = m → w i = x₀) ∧ (m < i.1 → w i ≠ x₀)
    have hset_eq : ∀ n : ℕ, m ≤ n →
        {ω : ℕ → Fin N | ω m = x₀ ∧ ∀ s, m < s → s ≤ n → ω s ≠ x₀} =
        {ω : ℕ → Fin N | P n (fun i : Fin (n + 1) ↦ ω i.1)} := fun n hmn ↦ by
      ext ω
      exact ⟨fun ⟨hm, hne⟩ i ↦ ⟨fun hi ↦ by simpa [hi] using hm, fun hi ↦ hne i.1 hi (by omega)⟩,
        fun h ↦ ⟨(h ⟨m, by omega⟩).1 rfl, fun s hs1 hs2 ↦ (h ⟨s, by omega⟩).2 hs1⟩⟩
    have hstep : ∀ n : ℕ, m ≤ n →
        sourceChainLaw N p r hp hr hsum x₀ {ω | P (n + 1) (fun i : Fin (n + 2) ↦ ω i.1)} =
        sourceChainLaw N p r hp hr hsum x₀ {ω | P n (fun i : Fin (n + 1) ↦ ω i.1)} *
          ENNReal.ofReal (if n = m then 1 - p else 1 - r) := fun n hmn ↦ by
      rw [sourceChainLaw_prefix_set hp hr hsum x₀ (n + 1) (P (n + 1)),
        sourceChainLaw_prefix_set hp hr hsum x₀ n (P n)]
      let e : (Fin (n + 1) → Fin N) × Fin N ≃ (Fin (n + 2) → Fin N) :=
        ⟨fun q ↦ Fin.snoc q.1 q.2, fun w ↦ (Fin.init w, w (Fin.last (n + 1))),
          fun q ↦ Prod.ext (funext fun i ↦ by simp [Fin.init]) (by simp),
          fun w ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i⟩
      have hbij :
          ∑ w ∈ Finset.univ.filter (P (n + 1)),
            Measure.dirac x₀ {w 0} * ∏ i : Fin (n + 1), κ (w i.castSucc) {w i.succ} =
          ∑ v ∈ Finset.univ.filter (P n),
            (Measure.dirac x₀ {v 0} * ∏ i : Fin n, κ (v i.castSucc) {v i.succ}) *
            ∑ y ∈ Finset.univ.erase x₀, κ (v (Fin.last n)) {y} := by
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
        refine Finset.sum_bij (fun w _ ↦ e.symm w) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_ ?_
        · intro w hw; rw [Finset.mem_filter] at hw
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_erase]
          exact ⟨⟨Finset.mem_univ _, fun i ↦ hw.2 i.castSucc⟩,
            (hw.2 (Fin.last (n + 1))).2 (by simp [Fin.val_last]; omega), Finset.mem_univ _⟩
        · intro q hq; rw [Finset.mem_product, Finset.mem_filter, Finset.mem_erase] at hq
          refine ⟨e q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦
            Fin.lastCases ⟨fun h ↦ by simp [Fin.val_last] at h; omega,
              fun _ ↦ by simpa [e] using hq.2.1⟩ (fun j ↦ by simpa [e] using hq.1.2 j) i⟩,
            e.symm_apply_apply q⟩
        · intro w _
          rw [Fin.prod_univ_castSucc, mul_assoc]; rfl
      rw [hbij, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.mem_filter] at hv
      rw [show ∑ y ∈ Finset.univ.erase x₀, κ (v (Fin.last n)) {y} =
        ENNReal.ofReal (if v (Fin.last n) = x₀ then 1 - p else 1 - r) from
        sum_sourceKernel_erase hp hr hsum x₀ _]
      congr 2
      by_cases hnm : n = m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnm h,
          ite_eq_left_iff.mpr fun h ↦ absurd ((hv.2 (Fin.last n)).1 (by simp [hnm])) h]
      · have hne : v (Fin.last n) ≠ x₀ := (hv.2 (Fin.last n)).2 (by simp; omega)
        simp [hnm, hne]
    intro k hk
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 1 := ⟨k - 1, by omega⟩
    induction d with
    | zero =>
      rw [hset_eq (m + 1) (by omega), hstep m le_rfl, ← hset_eq m le_rfl]
      have h0 : {ω : ℕ → Fin N | ω m = x₀ ∧ ∀ s, m < s → s ≤ m → ω s ≠ x₀} =
          {ω : ℕ → Fin N | ω m = x₀} := by
        ext ω; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun s h1 h2 ↦ by omega⟩⟩
      rw [h0, sourceChainLaw_eval_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ← ENNReal.ofReal_mul hbm.1]; simp
    | succ d ih =>
      rw [show m + (d + 1 + 1) = (m + (d + 1)) + 1 by omega,
        hset_eq ((m + (d + 1)) + 1) (by omega), hstep (m + (d + 1)) (by omega),
        ← hset_eq (m + (d + 1)) (by omega), ih (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hbm.1 (sub_nonneg.mpr hp1))
          (pow_nonneg (sub_nonneg.mpr hr1) _))]
      congr 1; rw [show d + 1 + 1 - 1 = (d + 1 - 1) + 1 by omega, pow_succ]; ring
  · intro k hk
    obtain ⟨rfl, rfl⟩ := eq_one_of_not_two_le (Fin.pos x₀) hN hsum
    have hempty : {ω : ℕ → Fin 1 | ω m = x₀ ∧ ∀ s, m < s → s ≤ m + k → ω s ≠ x₀} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall,
        Classical.not_not]
      exact fun _ ↦ ⟨m + k, by omega, le_rfl, Subsingleton.elim _ _⟩
    rw [hempty, measure_empty]; simp

variable (N : ℕ) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hsum : p + ((N : ℝ) - 1) * r = 1)
  (x₀ : Fin N)

/-- Probability that `incorrectAgeRV x₀ j = 0` under `sourceChainLaw` equals `beliefSeq p r j`. -/
theorem sourceChainLaw_incorrectAgeRV_zero (j : ℕ) :
    sourceChainLaw N p r hp hr hsum x₀ {ω | incorrectAgeRV x₀ j ω = 0} =
      ENNReal.ofReal (beliefSeq p r j) := by
  by_cases hj : j = 0
  · subst hj
    rw [show {ω : ℕ → Fin N | incorrectAgeRV x₀ 0 ω = 0} = Set.univ by
        ext ω; simp [incorrectAgeRV_def], measure_univ, beliefSeq_zero, ENNReal.ofReal_one]
  · have hset : {ω : ℕ → Fin N | incorrectAgeRV x₀ j ω = 0} = {ω | ω j = x₀} := by
      ext ω; have hle := lastMatchTime_le x₀ j ω
      have hiff : incorrectAgeRV x₀ j ω = 0 ↔ lastMatchTime x₀ j ω = j := by
        rw [incorrectAgeRV_def]; omega
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hiff,
        lastMatchTime_eq_iff le_rfl (Or.inr (by omega))]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun s h1 h2 ↦ by omega⟩⟩
    rw [hset, sourceChainLaw_eval_eq]

/-- Probability that `incorrectAgeRV x₀ j = k` for `1 ≤ k < j` under `sourceChainLaw` equals
`beliefSeq p r (j - k) * (1 - p) * (1 - r)^(k - 1)`. -/
theorem sourceChainLaw_incorrectAgeRV_mid (j k : ℕ) (hk1 : 1 ≤ k) (hkj : k < j) :
    sourceChainLaw N p r hp hr hsum x₀ {ω | incorrectAgeRV x₀ j ω = k} =
      ENNReal.ofReal (beliefSeq p r (j - k) * (1 - p) * (1 - r) ^ (k - 1)) := by
  have hset : {ω : ℕ → Fin N | incorrectAgeRV x₀ j ω = k} =
      {ω | ω (j - k) = x₀ ∧ ∀ s, j - k < s → s ≤ (j - k) + k → ω s ≠ x₀} := by
    ext ω; have hle := lastMatchTime_le x₀ j ω
    have hiff : incorrectAgeRV x₀ j ω = k ↔ lastMatchTime x₀ j ω = j - k := by
      rw [incorrectAgeRV_def]; omega
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hiff,
      show (j - k) + k = j by omega, lastMatchTime_eq_iff (by omega) (Or.inr (by omega))]
  rw [hset]; exact sourceChainLaw_tailAvoid hp hr hsum x₀ (j - k) k hk1

/-- Probability that `incorrectAgeRV x₀ j = j` (for `j : ℕ+`) under `sourceChainLaw` equals
`(1 - p) * (1 - r)^(j - 1)`. -/
theorem sourceChainLaw_incorrectAgeRV_top (j : ℕ+) :
    sourceChainLaw N p r hp hr hsum x₀ {ω | incorrectAgeRV x₀ (j : ℕ) ω = (j : ℕ)} =
      ENNReal.ofReal ((1 - p) * (1 - r) ^ ((j : ℕ) - 1)) := by
  have hae : ∀ᵐ ω ∂(sourceChainLaw N p r hp hr hsum x₀), ω 0 = x₀ :=
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (sourceKernel N p r hp hr hsum) x₀
  have hcongr :
      sourceChainLaw N p r hp hr hsum x₀ {ω | incorrectAgeRV x₀ (j : ℕ) ω = (j : ℕ)} =
      sourceChainLaw N p r hp hr hsum x₀
        {ω | ω 0 = x₀ ∧ ∀ s, 0 < s → s ≤ 0 + (j : ℕ) → ω s ≠ x₀} := by
    refine measure_congr ?_
    filter_upwards [hae] with ω hω0
    have hle := lastMatchTime_le x₀ (j : ℕ) ω
    have hiff : incorrectAgeRV x₀ (j : ℕ) ω = (j : ℕ) ↔ lastMatchTime x₀ (j : ℕ) ω = 0 := by
      rw [incorrectAgeRV_def]; omega
    simp only [Nat.zero_add]
    rw [hiff, lastMatchTime_eq_iff (Nat.zero_le _) (Or.inl hω0)]
  rw [hcongr, sourceChainLaw_tailAvoid hp hr hsum x₀ 0 (j : ℕ) j.pos, beliefSeq_zero, one_mul]

/-- Probability that `incorrectAgeRV x₀ j = k` vanishes whenever `j < k`. -/
theorem sourceChainLaw_incorrectAgeRV_gt (j k : ℕ) (hjk : j < k) :
    sourceChainLaw N p r hp hr hsum x₀ {ω | incorrectAgeRV x₀ j ω = k} = 0 := by
  rw [show {ω : ℕ → Fin N | incorrectAgeRV x₀ j ω = k} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hle := incorrectAgeRV_le x₀ j ω; omega, measure_empty]

/-- Exact Bochner expectation of the Age of Incorrect Information random variable under
`sourceChainLaw`: `E[A(j)] = maoiiCost p r j` for every elapsed time `j : ℕ+`. -/
theorem integral_incorrectAgeRV_eq_maoiiCost (j : ℕ+) :
    ∫ ω, (incorrectAgeRV x₀ (j : ℕ) ω : ℝ) ∂(sourceChainLaw N p r hp hr hsum x₀) =
      maoiiCost p r j := by
  let μ := sourceChainLaw N p r hp hr hsum x₀
  have hdecomp : (fun ω ↦ (incorrectAgeRV x₀ (j : ℕ) ω : ℝ)) =
      fun ω ↦ ∑ k ∈ Finset.range ((j : ℕ) + 1),
        ({ω : ℕ → Fin N | incorrectAgeRV x₀ (j : ℕ) ω = k}).indicator (fun _ ↦ (k : ℝ)) ω := by
    ext ω; rw [Finset.sum_eq_single (incorrectAgeRV x₀ (j : ℕ) ω)]
    · simp
    · intro k _ hk; simp [Set.indicator, hk.symm]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (incorrectAgeRV_le x₀ (j : ℕ) ω))) h
  have hms : ∀ k : ℕ, MeasurableSet {ω : ℕ → Fin N | incorrectAgeRV x₀ (j : ℕ) ω = k} :=
    fun k ↦ (measurable_incorrectAgeRV x₀ (j : ℕ)) (measurableSet_singleton k)
  have hsum_int :
      ∫ ω, (incorrectAgeRV x₀ (j : ℕ) ω : ℝ) ∂μ =
      ∑ k ∈ Finset.range ((j : ℕ) + 1),
        μ.real {ω | incorrectAgeRV x₀ (j : ℕ) ω = k} * (k : ℝ) := by
    rw [hdecomp, integral_finsetSum (Finset.range ((j : ℕ) + 1))
      fun k _ ↦ (integrable_const (k : ℝ)).indicator (hms k)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_indicator_const (k : ℝ) (hms k), smul_eq_mul]
  have hnn : ∀ n : ℕ, 0 ≤ (1 - p) * (1 - r) ^ n := fun n ↦ by
    by_cases hN : 2 ≤ N
    · obtain ⟨hp1, hr1⟩ := source_prob_bounds hN hp hr hsum
      exact mul_nonneg (sub_nonneg.mpr hp1) (pow_nonneg (sub_nonneg.mpr hr1) n)
    · obtain ⟨rfl, rfl⟩ := eq_one_of_not_two_le (Fin.pos x₀) hN hsum; simp
  rw [hsum_int, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot j.pos, Nat.cast_zero, mul_zero, zero_add, maoiiCost_def]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [Measure.real_def, sourceChainLaw_incorrectAgeRV_mid N p r hp hr hsum x₀ (j : ℕ) k
      hk.1 hk.2, mul_assoc, ENNReal.toReal_ofReal
      (mul_nonneg (beliefSeq_nonneg_and_le_one (Fin.pos x₀) hp hr hsum ((j : ℕ) - k)).1
        (hnn (k - 1)))]
    ring
  · rw [Measure.real_def, sourceChainLaw_incorrectAgeRV_top N p r hp hr hsum x₀ j,
      ENNReal.toReal_ofReal (hnn ((j : ℕ) - 1))]
    ring

end IncorrectAgeLaw

end Papers.arxiv_2102_03245
