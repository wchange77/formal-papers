module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexuan Liu, Yuning Yang, Tiancheng Zhao,
   "Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
   Feedback", arXiv:2610.11007 (v1), https://arxiv.org/abs/2610.11007. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2610_11007.Admission.Process

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProductMeasure

/-!
# False Inclusion and Expected Delay Bounds for Sliding-Window Admission

This module proves the false-inclusion probability bounds (Appendix C.4, Lemma C.8) and the
expected admission delay bounds and exact formulas for $k = 1$ and $k = 2$ (Appendix C.4,
Lemma C.9) for the sliding-window candidate admission policy from Section 4.3 and Appendix C.4
of Zexuan Liu, Yuning Yang, and Tiancheng Zhao, *Curating Always-Loaded Context for LLM Agents:
A Capacitated Assortment Model with Censored Feedback* (`arXiv:2610.11007v1`), in Lean with
standard axioms.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2610_11007

private lemma measureReal_map_apply_bounds
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  rw [measureReal_def, Measure.map_apply hf hs, ← measureReal_def]

/-! ### False Inclusion Bounds -/

private def prevWindow (W u : ℕ) : Finset ℕ := sightingWindow W u \ {u}

private lemma card_prevWindow_le {W : ℕ} (hW : 1 ≤ W) (u : ℕ) :
    (prevWindow W u).card ≤ W - 1 := by
  rw [prevWindow,
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (self_mem_sightingWindow hW u)),
    Finset.card_singleton]
  have hcard := card_sightingWindow_le W u; omega

private lemma notMem_prevWindow (W u : ℕ) : u ∉ prevWindow W u := by simp [prevWindow]

private lemma admissionTime_eq_succ_subset
    {k W u : ℕ} (hk : 1 ≤ k) (hW : 1 ≤ W) (ω : ℕ → Bool)
    (hω : admissionTime k W ω = (u + 1 : ℕ∞)) :
    ω u = true ∧ k - 1 ≤ ∑ s ∈ prevWindow W u, if ω s then 1 else 0 := by
  have hle : admissionTime k W ω ≤ ((u + 1 : ℕ) : ℕ∞) := by rw [hω]; push_cast; rfl
  rw [admissionTime_le_natCast_iff] at hle; obtain ⟨v, hv_le, hkv⟩ := hle
  have huv : u = v := by
    by_contra hne
    have hadm : admissionTime k W ω ≤ (u : ℕ∞) :=
      (admissionTime_le_natCast_iff k W u ω).mpr ⟨v, by omega, hkv⟩
    rw [hω] at hadm
    exact (by exact_mod_cast Nat.lt_succ_self u : (u : ℕ∞) < (u + 1 : ℕ∞)).not_ge hadm
  subst huv
  cases u with
  | zero =>
    have hprev_empty : prevWindow W 0 = ∅ := by
      ext s; simp only [prevWindow, Finset.mem_sdiff, mem_sightingWindow_iff,
        Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]; omega
    have hwin0 : sightingWindow W 0 = {0} := by
      ext s; simp only [mem_sightingWindow_iff, Finset.mem_singleton]; omega
    rw [windowSightings_def, hwin0, Finset.sum_singleton] at hkv
    cases hval : ω 0 with
    | false => rw [hval] at hkv; simp at hkv; omega
    | true =>
      rw [hval] at hkv; simp at hkv
      rw [hprev_empty, Finset.sum_empty]
      exact ⟨rfl, by omega⟩
  | succ v =>
    rw [windowSightings_def] at hkv
    have hsplit :
        (∑ s ∈ sightingWindow W (v + 1), if ω s then 1 else 0) =
          (if ω (v + 1) then 1 else 0) + ∑ s ∈ prevWindow W (v + 1), if ω s then 1 else 0 := by
      rw [prevWindow, ← Finset.add_sum_erase _ _ (self_mem_sightingWindow hW (v + 1)),
        Finset.erase_eq]
    have hprev_lt : windowSightings W ω v < k := by
      by_contra hge; rw [not_lt] at hge
      have hadm : admissionTime k W ω ≤ ((v + 1 : ℕ) : ℕ∞) :=
        (admissionTime_le_natCast_iff k W (v + 1) ω).mpr ⟨v, le_rfl, hge⟩
      rw [hω] at hadm
      exact (by exact_mod_cast Nat.lt_succ_self (v + 1) :
        ((v + 1 : ℕ) : ℕ∞) < (v + 1 + 1 : ℕ∞)).not_ge hadm
    have hsub : prevWindow W (v + 1) ⊆ sightingWindow W v := fun s hs ↦ by
      simp only [prevWindow, Finset.mem_sdiff, mem_sightingWindow_iff, Finset.mem_singleton] at hs
      rw [mem_sightingWindow_iff]; omega
    have hprev_le :
        (∑ s ∈ prevWindow W (v + 1), if ω s then 1 else 0) ≤ windowSightings W ω v := by
      rw [windowSightings_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    cases hval : ω (v + 1) with
    | false =>
      rw [hval] at hsplit; simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hsplit; omega
    | true =>
      rw [hval] at hsplit; simp only [↓reduceIte] at hsplit; exact ⟨rfl, by omega⟩

private def countTrue (n : ℕ) (v : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if v i then 1 else 0

private lemma map_countTrue_infinitePi (n : ℕ) (p : unitInterval) :
    (Measure.infinitePi (fun _ : Fin n ↦ bernoulliMeasure true false p)).map (countTrue n) =
      ProbabilityTheory.binomial n p := by
  refine Measure.ext_of_measureReal_singleton fun m ↦ ?_
  rw [measureReal_map_apply_bounds Measurable.of_discrete (measurableSet_singleton m),
    ProbabilityTheory.binomial_real_singleton]
  let S_of : (Fin n → Bool) → Finset (Fin n) := fun v ↦ Finset.univ.filter (fun i ↦ v i = true)
  have hcount_eq : ∀ v : Fin n → Bool, countTrue n v = (S_of v).card := fun v ↦ by
    dsimp only [S_of]; rw [countTrue, Finset.card_filter]
  let F : Finset (Finset (Fin n)) := Finset.univ.powersetCard m
  have hpre_eq : countTrue n ⁻¹' {m} = ⋃ A ∈ F, {v : Fin n → Bool | S_of v = A} := by
    ext v; dsimp only [F]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun hv ↦ ⟨S_of v, (hcount_eq v).symm.trans hv, rfl⟩,
      fun ⟨A, hA, hSA⟩ ↦ (hcount_eq v).trans (hSA ▸ hA)⟩
  have hdisj :
      Set.PairwiseDisjoint (F : Set (Finset (Fin n))) (fun A ↦ {v : Fin n → Bool | S_of v = A}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne (hv₁.symm.trans hv₂)
  rw [hpre_eq, measureReal_biUnion_finset hdisj
    (fun _ _ ↦ (measurableSet_singleton _).preimage Measurable.of_discrete)]
  have hterm :
      ∀ A ∈ F,
        (Measure.infinitePi (fun _ : Fin n ↦ bernoulliMeasure true false p)).real
            {v : Fin n → Bool | S_of v = A} =
          (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m) := by
    intro A hA; rw [Finset.mem_powersetCard] at hA
    have hpi :
        {v : Fin n → Bool | S_of v = A} =
          ((Finset.univ : Finset (Fin n)) : Set (Fin n)).pi
            (fun i ↦ if i ∈ A then {true} else {false}) := by
      ext v; dsimp only [S_of]
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_univ, forall_const,
        Finset.ext_iff, Finset.mem_filter, true_and]
      refine ⟨fun hv i ↦ ?_, fun hv i ↦ ?_⟩
      · by_cases hi : i ∈ A
        · rw [ite_eq_left hi, Set.mem_singleton_iff]; exact (hv i).mpr hi
        · rw [ite_eq_right hi, Set.mem_singleton_iff]
          cases hvi : v i with | false => rfl | true => exact False.elim (hi ((hv i).mp hvi))
      · by_cases hi : i ∈ A
        · have hvi := hv i; rw [ite_eq_left hi, Set.mem_singleton_iff] at hvi
          exact ⟨fun _ ↦ hi, fun _ ↦ hvi⟩
        · have hvi := hv i; rw [ite_eq_right hi, Set.mem_singleton_iff] at hvi
          exact ⟨fun ht ↦ False.elim (Bool.false_ne_true (hvi.symm.trans ht)),
            fun hm ↦ False.elim (hi hm)⟩
    rw [measureReal_def, hpi,
      Measure.infinitePi_pi (fun _ : Fin n ↦ bernoulliMeasure true false p)
        (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hsplit :
        ∏ i : Fin n,
            bernoulliMeasure true false p (if i ∈ A then ({true} : Set Bool) else {false}) =
          (∏ _i ∈ A, (unitInterval.toNNReal p : ℝ≥0∞)) *
            (∏ _i ∈ Finset.univ \ A, (unitInterval.toNNReal (σ p) : ℝ≥0∞)) := by
      conv_lhs => rw [(Finset.union_sdiff_of_subset (Finset.subset_univ A)).symm,
        Finset.prod_union Finset.disjoint_sdiff]
      congr 1
      · exact Finset.prod_congr rfl fun i hi ↦ by
          rw [ite_eq_left hi]
          exact bernoulliMeasure_apply_of_mem_of_notMem p MeasurableSet.of_discrete
            (Set.mem_singleton true) (by simp)
      · exact Finset.prod_congr rfl fun i hi ↦ by
          rw [ite_eq_right (Finset.mem_sdiff.mp hi).2]
          exact bernoulliMeasure_apply_of_notMem_of_mem p MeasurableSet.of_discrete
            (by simp) (Set.mem_singleton false)
    rw [hsplit, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hA.2,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal,
      ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, mul_assoc]

private lemma measureReal_admissionTime_eq_succ_le
    (ε : unitInterval) {k W : ℕ} (hk : 1 ≤ k) (hW : 1 ≤ W) (u : ℕ) :
    (sightingMeasure ε).real {ω : ℕ → Bool | admissionTime k W ω = (u + 1 : ℕ∞)} ≤
      (ε : ℝ) * (ProbabilityTheory.binomial (W - 1) ε).real {m | k - 1 ≤ m} := by
  let P := prevWindow W u; let m := P.card
  have hm_le : m ≤ W - 1 := card_prevWindow_le hW u
  let eP : P ≃ Fin m := P.equivFin; let M : ℕ := (insert u P).sup id + 1
  have hu_lt_M : u < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_insert_self u P))
  have hP_lt_M : ∀ s ∈ P, s < M := fun s hs ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_insert_of_mem hs))
  let g : Option (Fin (W - 1)) → ℕ
    | none => u
    | some j => if hj : j.val < m then (eP.symm ⟨j.val, hj⟩).val else M + j.val
  have hg_inj : Function.Injective g := by
    rintro (x | j₁) (y | j₂) heq
    · rfl
    · dsimp [g] at heq; split_ifs at heq with hj₂
      · have hmem : u ∈ P := by nth_rw 1 [heq]; exact (eP.symm ⟨j₂.val, hj₂⟩).2
        exact False.elim (notMem_prevWindow W u hmem)
      · omega
    · dsimp [g] at heq; split_ifs at heq with hj₁
      · have hmem : u ∈ P := by nth_rw 1 [← heq]; exact (eP.symm ⟨j₁.val, hj₁⟩).2
        exact False.elim (notMem_prevWindow W u hmem)
      · omega
    · dsimp [g] at heq; split_ifs at heq with hj₁ hj₂
      · exact congrArg some (Fin.ext (congrArg (fun x : Fin m ↦ (x : ℕ))
          (eP.symm.injective (Subtype.ext heq))))
      · have hlt := hP_lt_M _ (eP.symm ⟨j₁.val, hj₁⟩).2; omega
      · have hlt := hP_lt_M _ (eP.symm ⟨j₂.val, ‹_›⟩).2; omega
      · exact congrArg some (Fin.ext (by omega))
  let Φ : (ℕ → Bool) → Bool × (Fin (W - 1) → Bool) :=
    fun ω ↦ (ω (g none), fun j ↦ ω (g (some j)))
  have hΦ_meas : Measurable Φ := (measurable_pi_apply (g none)).prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (g (some j)))
  have hmap_Φ :
      (sightingMeasure ε).map Φ =
        (bernoulliMeasure true false ε).prod
          (Measure.infinitePi (fun _ : Fin (W - 1) ↦ bernoulliMeasure true false ε)) := by
    have hcomp : Φ = (fun x : Option (Fin (W - 1)) → Bool ↦ (x none, fun j ↦ x (some j))) ∘
        (fun ω (x : Option (Fin (W - 1))) ↦ ω (g x)) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), sightingMeasure_def,
      Measure.map_infinitePi_infinitePi_of_inj hg_inj,
      TauCeti.MeasureTheory.Measure.infinitePi_map_none_some]
  let E₁ : Set Bool := {true}
  let E₂ : Set (Fin (W - 1) → Bool) := {v : Fin (W - 1) → Bool | k - 1 ≤ countTrue (W - 1) v}
  have hsub :
      {ω : ℕ → Bool | admissionTime k W ω = (u + 1 : ℕ∞)} ⊆ Φ ⁻¹' (E₁ ×ˢ E₂) := by
    intro ω hω; obtain ⟨hu_true, hsum⟩ := admissionTime_eq_succ_subset hk hW ω hω
    refine ⟨hu_true, ?_⟩; dsimp [E₂, countTrue]
    have hP_sum :
        ∑ s ∈ P, (if ω s then 1 else 0) =
          ∑ i : Fin m, if ω (g (some (Fin.castLE hm_le i))) then 1 else 0 := by
      rw [← Finset.sum_coe_sort P]; refine Fintype.sum_equiv eP _ _ fun s ↦ ?_
      rw [show g (some (Fin.castLE hm_le (eP s))) = s.val by
        dsimp [g]; rw [ite_eq_left (eP s).isLt, Equiv.symm_apply_apply]]
    have himg_eq :
        ∑ i : Fin m, (if ω (g (some (Fin.castLE hm_le i))) then 1 else 0) =
          ∑ j ∈ Finset.univ.image (Fin.castLE hm_le), if ω (g (some j)) then 1 else 0 :=
      (Finset.sum_image (f := fun j : Fin (W - 1) ↦ if ω (g (some j)) then 1 else 0)
        fun a _ b _ h ↦ Fin.castLE_injective hm_le h).symm
    exact hsum.trans ((hP_sum.trans himg_eq).trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _))
  have hE_meas : MeasurableSet (E₁ ×ˢ E₂) :=
    (measurableSet_singleton true).prod MeasurableSet.of_discrete
  have hmono := measureReal_mono hsub (measure_ne_top (sightingMeasure ε) _)
  have hprod_eq :
      (sightingMeasure ε).real (Φ ⁻¹' (E₁ ×ˢ E₂)) =
        (ε : ℝ) * (ProbabilityTheory.binomial (W - 1) ε).real {m | k - 1 ≤ m} := by
    rw [← measureReal_map_apply_bounds hΦ_meas hE_meas, hmap_Φ, measureReal_def,
      Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      bernoulliMeasure_real_apply_of_mem_of_notMem ε MeasurableSet.of_discrete
        (Set.mem_singleton true) (by simp),
      ← map_countTrue_infinitePi (W - 1) ε,
      measureReal_map_apply_bounds Measurable.of_discrete MeasurableSet.of_discrete]; rfl
  exact hmono.trans_eq hprod_eq

/-- Exact false-inclusion probability for threshold `k = 1`:
`falseInclusionProb ε 1 W T = 1 - (1 - (ε : ℝ)) ^ T` whenever `W ≥ 1`. -/
theorem falseInclusionProb_one (ε : unitInterval) {W : ℕ} (hW : 1 ≤ W) (T : ℕ) :
    falseInclusionProb ε 1 W T = 1 - (1 - (ε : ℝ)) ^ T := by
  rw [falseInclusionProb_def]
  have hcompl :
      {ω : ℕ → Bool | admissionTime 1 W ω ≤ (T : ℕ∞)}ᶜ =
        {ω : ℕ → Bool | ∀ u ∈ Finset.range T, ω u = false} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, admissionTime_le_natCast_iff,
      Finset.mem_range, Nat.lt_iff_add_one_le]; push Not
    refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
    · have hlt : windowSightings W ω u < 1 := h u hu
      have hle : (if ω u then 1 else 0) ≤ windowSightings W ω u := by
        rw [windowSightings_def]
        exact Finset.single_le_sum (f := fun s ↦ if ω s then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (self_mem_sightingWindow hW u)
      cases hval : ω u with | false => rfl | true => rw [hval] at hle; simp at hle; omega
    · rw [windowSightings_def]
      have hsum0 : ∑ s ∈ sightingWindow W u, (if ω s then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          rw [mem_sightingWindow_iff] at hs; rw [h s (by omega)]; rfl
      omega
  have hmeas : MeasurableSet {ω : ℕ → Bool | admissionTime 1 W ω ≤ (T : ℕ∞)} :=
    measurableSet_admissionTime_le 1 W T
  rw [← compl_compl {ω : ℕ → Bool | admissionTime 1 W ω ≤ (T : ℕ∞)},
    probReal_compl_eq_one_sub hmeas.compl, hcompl, sightingMeasure_real_allFalse ε (Finset.range T),
    Finset.card_range]

/-- Binomial-tail upper bound on the false-inclusion probability for `k ≥ 1`, `W ≥ 1`:
`falseInclusionProb ε k W T ≤ (T : ℝ) * (ε : ℝ) * (binomial (W - 1) ε).real {m | k - 1 ≤ m}`. -/
theorem falseInclusionProb_le_mul_binomial_tail
    (ε : unitInterval) {k W : ℕ} (hk : 1 ≤ k) (hW : 1 ≤ W) (T : ℕ) :
    falseInclusionProb ε k W T ≤
      (T : ℝ) * (ε : ℝ) * (ProbabilityTheory.binomial (W - 1) ε).real {m | k - 1 ≤ m} := by
  rw [falseInclusionProb_def]
  have hcov :
      {ω : ℕ → Bool | admissionTime k W ω ≤ (T : ℕ∞)} ⊆
        ⋃ u ∈ Finset.range T, {ω : ℕ → Bool | admissionTime k W ω = (u + 1 : ℕ∞)} := by
    intro ω hω
    have hlt : admissionTime k W ω < ⊤ := lt_of_le_of_lt hω (ENat.natCast_lt_top T)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    have h1 := one_le_admissionTime k W ω; rw [← hn] at h1
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, (Nat.sub_add_cancel (Nat.cast_le.mp h1)).symm⟩
    have hn' : admissionTime k W ω = ((u + 1 : ℕ) : ℕ∞) := hn.symm
    have hle : u + 1 ≤ T := Nat.cast_le.mp (by rw [← hn']; exact hω : ((u + 1 : ℕ) : ℕ∞) ≤ T)
    exact Set.mem_biUnion (x := u) (Finset.mem_range.mpr (by omega))
      (by change admissionTime k W ω = (u + 1 : ℕ∞); rw [hn']; push_cast; rfl)
  have hle1 := measureReal_mono hcov (measure_ne_top (sightingMeasure ε) _)
  have hle2 := measureReal_biUnion_finset_le (Finset.range T)
    (fun u ↦ {ω : ℕ → Bool | admissionTime k W ω = (u + 1 : ℕ∞)}) (μ := sightingMeasure ε)
  have hle3 :
      (∑ u ∈ Finset.range T,
          (sightingMeasure ε).real {ω : ℕ → Bool | admissionTime k W ω = (u + 1 : ℕ∞)}) ≤
        ∑ _u ∈ Finset.range T,
          (ε : ℝ) * (ProbabilityTheory.binomial (W - 1) ε).real {m | k - 1 ≤ m} :=
    Finset.sum_le_sum fun u _ ↦ measureReal_admissionTime_eq_succ_le ε hk hW u
  have hsum :
      (∑ _u ∈ Finset.range T,
          (ε : ℝ) * (ProbabilityTheory.binomial (W - 1) ε).real {m | k - 1 ≤ m}) =
        (T : ℝ) * (ε : ℝ) * (ProbabilityTheory.binomial (W - 1) ε).real {m | k - 1 ≤ m} := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  exact ((hle1.trans hle2).trans hle3).trans_eq hsum

/-- Binomial-coefficient upper bound on the false-inclusion probability for `k ≥ 1`, `W ≥ 1`. -/
theorem falseInclusionProb_le_mul_choose_mul_pow
    (ε : unitInterval) {k W : ℕ} (hk : 1 ≤ k) (hW : 1 ≤ W) (T : ℕ) :
    falseInclusionProb ε k W T ≤
      (T : ℝ) * (ε : ℝ) * ((W - 1).choose (k - 1) : ℝ) * (ε : ℝ) ^ (k - 1) := by
  have h1 := falseInclusionProb_le_mul_binomial_tail ε hk hW T
  have h2 := binomial_tail_le_choose_mul_pow (W - 1) (k - 1) ε
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg T) ε.2.1)).trans_eq
    (by ring))

/-- Factorial upper bound on the false-inclusion probability for `k ≥ 1`, `W ≥ 1`. -/
theorem falseInclusionProb_le_mul_pow_div_factorial
    (ε : unitInterval) {k W : ℕ} (hk : 1 ≤ k) (hW : 1 ≤ W) (T : ℕ) :
    falseInclusionProb ε k W T ≤
      (T : ℝ) * (ε : ℝ) * (((W - 1 : ℕ) : ℝ) * (ε : ℝ)) ^ (k - 1) /
        ((k - 1).factorial : ℝ) := by
  have h1 := falseInclusionProb_le_mul_choose_mul_pow ε hk hW T
  have h2 := binomial_tail_le_pow_div_factorial (W - 1) (k - 1) ε
  have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg T) ε.2.1)
  exact h1.trans ((hmul.trans_eq (by ring)).trans_eq' (by ring))

/-! ### Expected Delay Bounds -/

private def totalSightings (n : ℕ) (ω : ℕ → Bool) : ℕ :=
  ∑ s ∈ Finset.range n, if ω s then 1 else 0

private lemma measurable_totalSightings (n : ℕ) : Measurable (totalSightings n) := by
  change Measurable (fun ω : ℕ → Bool ↦ ∑ s ∈ Finset.range n, if ω s then 1 else 0)
  exact Finset.measurable_sum (Finset.range n) fun s _ ↦
    Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply s))
      measurable_const measurable_const

private lemma totalSightings_lt_subset_admissionTime (k W n : ℕ) :
    {ω : ℕ → Bool | totalSightings n ω < k} ⊆
      {ω : ℕ → Bool | (n : ℕ∞) < admissionTime k W ω} := by
  intro ω hω; dsimp only [Set.mem_ofPred_eq] at hω ⊢
  rw [natCast_lt_admissionTime_iff]; intro u hu
  have hwin : windowSightings W ω u ≤ totalSightings n ω := by
    rw [windowSightings_def, totalSightings]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (sightingWindow_subset_range (Finset.mem_range.mp hu)) fun _ _ _ ↦ Nat.zero_le _
  omega

private lemma totalSightings_consBool (b : Bool) (n : ℕ) (ω : ℕ → Bool) :
    totalSightings (n + 1) (consBool b ω) = (if b then 1 else 0) + totalSightings n ω := by
  rw [totalSightings, Finset.sum_range_succ', totalSightings, add_comm]
  rfl

private lemma totalSightings_lt_recurrence (π : unitInterval) (k n : ℕ) :
    (sightingMeasure π).real {ω : ℕ → Bool | totalSightings (n + 1) ω < k + 1} =
      (1 - (π : ℝ)) * (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < k + 1} +
        (π : ℝ) * (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < k} := by
  have hmeas : MeasurableSet {ω : ℕ → Bool | totalSightings (n + 1) ω < k + 1} :=
    measurableSet_lt (measurable_totalSightings (n + 1)) measurable_const
  rw [sightingMeasure_real_consBool π hmeas]
  have htrue :
      {ω : ℕ → Bool | consBool true ω ∈ {ω' : ℕ → Bool | totalSightings (n + 1) ω' < k + 1}} =
        {ω : ℕ → Bool | totalSightings n ω < k} := by
    ext ω; simp only [Set.mem_ofPred_eq, totalSightings_consBool, ↓reduceIte]; omega
  have hfalse :
      {ω : ℕ → Bool | consBool false ω ∈ {ω' : ℕ → Bool | totalSightings (n + 1) ω' < k + 1}} =
        {ω : ℕ → Bool | totalSightings n ω < k + 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, totalSightings_consBool, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [htrue, hfalse, add_comm]

private lemma tendsto_linear_recurrence_zero
    {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hp : 0 < p) (hrp : r + p = 1)
    {x y : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n) (hx1 : ∀ n, x n ≤ 1)
    (hrec : ∀ n, x (n + 1) = r * x n + p * y n)
    (hy : Filter.Tendsto y Filter.atTop (nhds 0)) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε)
  have hbound : ∀ m : ℕ, x (M + m) ≤ r ^ m * x M + (1 - r ^ m) * (ε / 2) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show M + (m + 1) = (M + m) + 1 by omega, hrec (M + m)]
      have hym : y (M + m) ≤ ε / 2 := by
        have hdist := hM (M + m) (Nat.le_add_right M m)
        rw [Real.dist_eq, sub_zero] at hdist; exact (le_abs_self _).trans hdist.le
      have halg :
          r * (r ^ m * x M + (1 - r ^ m) * (ε / 2)) + p * (ε / 2) =
            r ^ (m + 1) * x M + (1 - r ^ (m + 1)) * (ε / 2) := by
        rw [show p = 1 - r by linarith]; ring
      exact (add_le_add (mul_le_mul_of_nonneg_left ih hr0)
        (mul_le_mul_of_nonneg_left hym hp.le)).trans_eq halg
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) (ε / 2) (half_pos hε)
  refine ⟨M + K, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = M + m :=
    ⟨n - M, (Nat.add_sub_cancel' (le_trans (Nat.le_add_right M K) hn)).symm⟩
  have hrm : r ^ m < ε / 2 := by
    have hdist := hK m (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr0 m)] at hdist; exact hdist
  have hxm_lt : x (M + m) < ε := by
    have h1 : r ^ m * x M ≤ r ^ m := mul_le_of_le_one_right (pow_nonneg hr0 m) (hx1 M)
    have h2 : (1 - r ^ m) * (ε / 2) ≤ ε / 2 :=
      mul_le_of_le_one_left (half_pos hε).le (sub_le_self 1 (pow_nonneg hr0 m))
    linarith [hbound m]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx0 (M + m))]; exact hxm_lt

private lemma tendsto_totalSightings_lt_zero
    (π : unitInterval) (hπ : 0 < (π : ℝ)) (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < k})
      Filter.atTop (nhds 0) := by
  induction k with
  | zero =>
    rw [show (fun n : ℕ ↦ (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < 0}) =
      fun _ ↦ 0 by ext n; rw [show {ω : ℕ → Bool | totalSightings n ω < 0} = ∅ by ext ω; simp,
        measureReal_empty]]
    exact tendsto_const_nhds
  | succ k ih =>
    exact tendsto_linear_recurrence_zero (sub_nonneg.mpr π.2.2) (sub_lt_self 1 hπ) hπ
      (by ring) (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
      (fun n ↦ totalSightings_lt_recurrence π k n) ih

private lemma tsum_totalSightings_lt
    (π : unitInterval) (hπ : 0 < (π : ℝ)) (k : ℕ) :
    Summable (fun n : ℕ ↦ (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < k}) ∧
      ∑' n : ℕ, (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < k} =
        (k : ℝ) / (π : ℝ) := by
  induction k with
  | zero =>
    rw [show (fun n : ℕ ↦ (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < 0}) =
      fun _ ↦ 0 by ext n; rw [show {ω : ℕ → Bool | totalSightings n ω < 0} = ∅ by ext ω; simp,
        measureReal_empty]]
    simp
  | succ k ih =>
    rcases ih with ⟨ih_sum, ih_val⟩
    let Q : ℕ → ℝ :=
      fun n ↦ (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < k + 1}
    let P_eq : ℕ → ℝ :=
      fun n ↦ (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω = k}
    have hQ_eq : ∀ n : ℕ,
        Q n = (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < k} + P_eq n := by
      intro n
      have hunion :
          {ω : ℕ → Bool | totalSightings n ω < k + 1} =
            {ω : ℕ → Bool | totalSightings n ω < k} ∪ {ω : ℕ → Bool | totalSightings n ω = k} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
      have hdisj :
          Disjoint {ω : ℕ → Bool | totalSightings n ω < k}
            {ω : ℕ → Bool | totalSightings n ω = k} :=
        Set.disjoint_left.mpr fun _ hlt heq ↦ by simp only [Set.mem_ofPred_eq] at hlt heq; omega
      dsimp only [Q, P_eq]
      rw [hunion, measureReal_union hdisj
        (measurableSet_eq_fun (measurable_totalSightings n) measurable_const)]
    have hP_step : ∀ n : ℕ, (π : ℝ) * P_eq n = Q n - Q (n + 1) := by
      intro n; have hrec := totalSightings_lt_recurrence π k n; have hQn := hQ_eq n
      dsimp only [Q, P_eq] at hQn ⊢; rw [hrec, hQn]; ring
    have hP_part : ∀ N : ℕ,
        ∑ n ∈ Finset.range (N + 1), P_eq n = (1 - Q (N + 1)) / (π : ℝ) := by
      intro N
      have hmul : (π : ℝ) * ∑ n ∈ Finset.range (N + 1), P_eq n = 1 - Q (N + 1) := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun n _ ↦ hP_step n,
          Finset.sum_range_sub' Q (N + 1)]
        have hQ0 : Q 0 = 1 := by
          have huniv : {ω : ℕ → Bool | totalSightings 0 ω < k + 1} = Set.univ := by
            ext ω; simp [totalSightings]
          dsimp only [Q]; rw [huniv, probReal_univ]
        rw [hQ0]
      exact (eq_div_iff hπ.ne').mpr (by linarith)
    have hP_tend : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), P_eq n)
        Filter.atTop (nhds (1 / (π : ℝ))) := by
      simp_rw [hP_part]
      have hQ_tend : Filter.Tendsto (fun N : ℕ ↦ Q (N + 1)) Filter.atTop (nhds 0) :=
        (tendsto_totalSightings_lt_zero π hπ (k + 1)).comp (Filter.tendsto_add_atTop_nat 1)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hQ_tend).div_const (π : ℝ)
    have hP_sum : Summable P_eq := by
      refine summable_of_sum_range_le (c := 1 / (π : ℝ)) (fun _ ↦ measureReal_nonneg) fun N ↦ ?_
      have hle1 : ∑ n ∈ Finset.range N, P_eq n ≤ ∑ n ∈ Finset.range (N + 1), P_eq n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
          fun _ _ _ ↦ measureReal_nonneg
      rw [hP_part] at hle1; have hQ_nonneg : 0 ≤ Q (N + 1) := measureReal_nonneg
      exact hle1.trans (div_le_div_of_nonneg_right (by linarith) hπ.le)
    have hP_val : ∑' n : ℕ, P_eq n = 1 / (π : ℝ) :=
      tendsto_nhds_unique (hP_sum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
        hP_tend
    have hQ_eq_fun :
        (fun n : ℕ ↦ (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < k + 1}) =
          fun n : ℕ ↦ (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < k} + P_eq n :=
      funext hQ_eq
    refine ⟨?_, ?_⟩
    · rw [hQ_eq_fun]; exact ih_sum.add hP_sum
    · rw [hQ_eq_fun, Summable.tsum_add ih_sum hP_sum, ih_val, hP_val]; push_cast; ring

/-- General lower bound on expected admission delay in `ℝ≥0∞`:
`((k : ℝ≥0∞) / ENNReal.ofReal (π : ℝ)) ≤ expectedDelayENNReal π k W` for all `k, W`. -/
theorem expectedDelayENNReal_ge_div
    (π : unitInterval) (hπ : 0 < (π : ℝ)) (k W : ℕ) :
    ((k : ℝ≥0∞) / ENNReal.ofReal (π : ℝ)) ≤ expectedDelayENNReal π k W := by
  rw [expectedDelayENNReal_eq_tsum]
  have htsum_le := tsum_le_tsum (fun n : ℕ ↦
    measure_mono (totalSightings_lt_subset_admissionTime k W n) (μ := sightingMeasure π))
  obtain ⟨hsum, hval⟩ := tsum_totalSightings_lt π hπ k
  have htsum_eq :
      ∑' n : ℕ, (sightingMeasure π) {ω : ℕ → Bool | totalSightings n ω < k} =
        ((k : ℝ≥0∞) / ENNReal.ofReal (π : ℝ)) := by
    have hofReal :
        ∑' n : ℕ, (sightingMeasure π) {ω : ℕ → Bool | totalSightings n ω < k} =
          ENNReal.ofReal
            (∑' n : ℕ, (sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < k}) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
      exact tsum_congr fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hofReal, hval, ENNReal.ofReal_div_of_pos hπ, ENNReal.ofReal_natCast]
  exact htsum_eq.symm.trans_le htsum_le

/-- General lower bound on real expected admission delay when `k = 0` or `1 ≤ k ≤ W`:
`(k : ℝ) / (π : ℝ) ≤ expectedDelayReal π k W`. -/
theorem expectedDelayReal_ge_div
    (π : unitInterval) (hπ : 0 < (π : ℝ)) {k W : ℕ} (hk : k = 0 ∨ (1 ≤ k ∧ k ≤ W)) :
    (k : ℝ) / (π : ℝ) ≤ expectedDelayReal π k W := by
  rcases hk with rfl | ⟨hk1, hkW⟩
  · simp [expectedDelayReal_nonneg]
  · have hfin := expectedDelayENNReal_ne_top π hπ hk1 hkW
    have henn := expectedDelayENNReal_ge_div π hπ k W
    have hcast :
        ENNReal.ofReal ((k : ℝ) / (π : ℝ)) = ((k : ℝ≥0∞) / ENNReal.ofReal (π : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hπ, ENNReal.ofReal_natCast]
    rw [← hcast] at henn; exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp henn

/-- Positivity of the two-sighting window coincidence probability
$\psi_W = 1 - (1 - \pi)^{W - 1}$ for $\pi \in (0, 1]$ and $W \ge 2$. -/
theorem twoSightingWindowProb_pos
    (π : unitInterval) (hπ : 0 < (π : ℝ)) {W : ℕ} (hW : 2 ≤ W) :
    0 < 1 - (1 - (π : ℝ)) ^ (W - 1) := by
  have hpow : (1 - (π : ℝ)) ^ (W - 1) < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr π.2.2) (sub_lt_self 1 hπ) (by omega)
  linarith

/-- Exact expected delay for threshold `k = 1` in `ℝ≥0∞` when `W ≥ 1` and `0 < (π : ℝ)`:
`expectedDelayENNReal π 1 W = ENNReal.ofReal (1 / (π : ℝ))`. -/
theorem expectedDelayENNReal_one
    (π : unitInterval) (hπ : 0 < (π : ℝ)) {W : ℕ} (hW : 1 ≤ W) :
    expectedDelayENNReal π 1 W = ENNReal.ofReal (1 / (π : ℝ)) := by
  rw [expectedDelayENNReal_eq_tsum]
  have hset :
      ∀ n : ℕ,
        {ω : ℕ → Bool | (n : ℕ∞) < admissionTime 1 W ω} =
          {ω : ℕ → Bool | totalSightings n ω < 1} := by
    intro n; ext ω
    simp only [Set.mem_ofPred_eq, natCast_lt_admissionTime_iff, Finset.mem_range, totalSightings]
    refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
    · have hzero : ∀ s ∈ Finset.range n, ω s = false := by
        intro s hs; have hlt := h s (Finset.mem_range.mp hs)
        have hle : (if ω s then 1 else 0) ≤ windowSightings W ω s := by
          rw [windowSightings_def]
          exact Finset.single_le_sum (f := fun x ↦ if ω x then 1 else 0)
            (fun _ _ ↦ Nat.zero_le _) (self_mem_sightingWindow hW s)
        cases hval : ω s with | false => rfl | true => rw [hval] at hle; simp at hle; omega
      have hsum : ∑ s ∈ Finset.range n, (if ω s then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by rw [hzero s hs]; rfl
      omega
    · have hzero : ∀ s ∈ Finset.range n, ω s = false := by
        intro s hs; by_contra hne
        have hpos : 0 < ∑ x ∈ Finset.range n, if ω x then 1 else 0 :=
          Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨s, hs, by rw [Bool.eq_true_of_not_eq_false hne]; decide⟩
        omega
      rw [windowSightings_def]
      have hsum : ∑ s ∈ sightingWindow W u, (if ω s then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by rw [hzero s (sightingWindow_subset_range hu hs)]; rfl
      rw [hsum]; decide
  simp_rw [hset]; obtain ⟨hsum, hval⟩ := tsum_totalSightings_lt π hπ 1
  have hcongr :
      ∑' n : ℕ, (sightingMeasure π) {ω : ℕ → Bool | totalSightings n ω < 1} =
        ∑' n : ℕ, ENNReal.ofReal
          ((sightingMeasure π).real {ω : ℕ → Bool | totalSightings n ω < 1}) :=
    tsum_congr fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum, hval, Nat.cast_one]

/-- Exact expected delay for threshold `k = 1` in `ℝ` when `W ≥ 1` and `0 < (π : ℝ)`:
`expectedDelayReal π 1 W = 1 / (π : ℝ)`. -/
theorem expectedDelayReal_one
    (π : unitInterval) (hπ : 0 < (π : ℝ)) {W : ℕ} (hW : 1 ≤ W) :
    expectedDelayReal π 1 W = 1 / (π : ℝ) := by
  rw [expectedDelayReal_def, expectedDelayENNReal_one π hπ hW,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one hπ.le)]

private lemma natCast_lt_admissionTime_two_iff
    {W : ℕ} (hW : 2 ≤ W) (n : ℕ) (ω : ℕ → Bool) :
    (n : ℕ∞) < admissionTime 2 W ω ↔
      ∀ i j : ℕ, i < j → j < n → ω i = true → ω j = true → W ≤ j - i := by
  rw [natCast_lt_admissionTime_iff]
  refine ⟨fun hu i j hij hjn hi hj ↦ ?_, fun hgap u hu ↦ ?_⟩
  · by_contra hnot; rw [not_le] at hnot
    have hlt := hu j (Finset.mem_range.mpr hjn)
    have hsub : ({i, j} : Finset ℕ) ⊆ sightingWindow W j :=
      Finset.insert_subset_iff.mpr ⟨by rw [mem_sightingWindow_iff]; omega,
        Finset.singleton_subset_iff.mpr (self_mem_sightingWindow (by omega : 1 ≤ W) j)⟩
    have hsum_le :
        (∑ s ∈ ({i, j} : Finset ℕ), if ω s then 1 else 0) ≤ windowSightings W ω j := by
      rw [windowSightings_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    have hinj : i ∉ ({j} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
    rw [Finset.sum_insert hinj, Finset.sum_singleton, hi, hj] at hsum_le; simp at hsum_le; omega
  · have hun : u < n := Finset.mem_range.mp hu
    by_contra hge; rw [not_lt] at hge
    let S : Finset ℕ := (sightingWindow W u).filter (fun s ↦ ω s = true)
    have hcard : 1 < S.card := by
      have hEq : windowSightings W ω u = S.card := by
        dsimp only [S]; rw [windowSightings_def, Finset.card_filter]
      omega
    obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp hcard
    rw [Finset.mem_filter, mem_sightingWindow_iff] at haS hbS
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hWba := hgap a b hlt (by omega) haS.2 hbS.2; omega
    · have hWab := hgap b a hgt (by omega) hbS.2 haS.2; omega

private lemma tail_two_consBool_false {W : ℕ} (hW : 2 ≤ W) (n : ℕ) :
    {ω : ℕ → Bool |
        consBool false ω ∈ {ω' : ℕ → Bool | ((n + 1 : ℕ) : ℕ∞) < admissionTime 2 W ω'}} =
      {ω : ℕ → Bool | (n : ℕ∞) < admissionTime 2 W ω} := by
  ext ω; simp only [Set.mem_ofPred_eq, natCast_lt_admissionTime_two_iff hW]
  refine ⟨fun h i j hij hjn hi hj ↦ ?_, fun h i j hij hjn hi hj ↦ ?_⟩
  · have h1 := h (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hjn) hi hj; omega
  · cases i with
    | zero => simp at hi
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have h1 := h i' j' (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hjn) hi hj; omega

private lemma tail_two_recurrence_lt
    (π : unitInterval) {W : ℕ} (hW : 2 ≤ W) {n : ℕ} (hn : n < W - 1) :
    (sightingMeasure π).real {ω : ℕ → Bool | ((n + 1 : ℕ) : ℕ∞) < admissionTime 2 W ω} =
      (1 - (π : ℝ)) *
          (sightingMeasure π).real {ω : ℕ → Bool | (n : ℕ∞) < admissionTime 2 W ω} +
        (π : ℝ) * (1 - (π : ℝ)) ^ n := by
  rw [sightingMeasure_real_consBool π (measurableSet_natCast_lt_admissionTime 2 W (n + 1)),
    tail_two_consBool_false hW n]
  have htrue :
      {ω : ℕ → Bool |
          consBool true ω ∈ {ω' : ℕ → Bool | ((n + 1 : ℕ) : ℕ∞) < admissionTime 2 W ω'}} =
        {ω : ℕ → Bool | ∀ j ∈ Finset.range n, ω j = false} := by
    ext ω; simp only [Set.mem_ofPred_eq, natCast_lt_admissionTime_two_iff hW, Finset.mem_range]
    refine ⟨fun h j hj ↦ ?_, fun h i j hij hjn hi hj ↦ ?_⟩
    · by_contra hne
      have h1 := h 0 (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj) (by simp)
        (by simpa using Bool.eq_true_of_not_eq_false hne)
      omega
    · cases j with
      | zero => omega
      | succ j' =>
        have hfalse_j : ω j' = false := h j' (Nat.lt_of_succ_lt_succ hjn)
        simp only [consBool_succ, hfalse_j] at hj; exact absurd hj Bool.false_ne_true
  rw [htrue, sightingMeasure_real_allFalse π (Finset.range n), Finset.card_range, add_comm]

private lemma tail_two_recurrence_ge
    (π : unitInterval) {W : ℕ} (hW : 2 ≤ W) {n : ℕ} (hn : W - 1 ≤ n) :
    (sightingMeasure π).real {ω : ℕ → Bool | ((n + 1 : ℕ) : ℕ∞) < admissionTime 2 W ω} =
      (1 - (π : ℝ)) *
          (sightingMeasure π).real {ω : ℕ → Bool | (n : ℕ∞) < admissionTime 2 W ω} +
        (π : ℝ) * (1 - (π : ℝ)) ^ (W - 1) *
          (sightingMeasure π).real
            {ω : ℕ → Bool | ((n - (W - 1) : ℕ) : ℕ∞) < admissionTime 2 W ω} := by
  rw [sightingMeasure_real_consBool π (measurableSet_natCast_lt_admissionTime 2 W (n + 1)),
    tail_two_consBool_false hW n]
  let m := W - 1
  have htrue :
      {ω : ℕ → Bool |
          consBool true ω ∈ {ω' : ℕ → Bool | ((n + 1 : ℕ) : ℕ∞) < admissionTime 2 W ω'}} =
        {ω : ℕ → Bool |
          (∀ j < m, ω j = false) ∧
            (fun t ↦ ω (m + t)) ∈
              {ω' : ℕ → Bool | ((n - m : ℕ) : ℕ∞) < admissionTime 2 W ω'}} := by
    ext ω; simp only [Set.mem_ofPred_eq, natCast_lt_admissionTime_two_iff hW]
    refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun i' j' hij' hj'n hi' hj' ↦ ?_⟩,
      fun ⟨hzero, hshift⟩ i j hij hjn hi hj ↦ ?_⟩
    · by_contra hne
      have h1 := h 0 (j + 1) (Nat.succ_pos j) (by omega) (by simp)
        (by simpa using Bool.eq_true_of_not_eq_false hne)
      omega
    · have h1 := h (m + i' + 1) (m + j' + 1) (by omega) (by omega) (by simpa using hi')
        (by simpa using hj')
      omega
    · cases j with
      | zero => omega
      | succ j' =>
        simp only [consBool_succ] at hj
        have hmj' : m ≤ j' := by
          by_contra hlt; rw [not_le] at hlt; rw [hzero j' hlt] at hj
          exact absurd hj Bool.false_ne_true
        cases i with
        | zero => omega
        | succ i' =>
          simp only [consBool_succ] at hi
          have hmi' : m ≤ i' := by
            by_contra hlt; rw [not_le] at hlt; rw [hzero i' hlt] at hi
            exact absurd hi Bool.false_ne_true
          have heqi : m + (i' - m) = i' := by omega
          have heqj : m + (j' - m) = j' := by omega
          have h1 := hshift (i' - m) (j' - m) (by omega) (by omega)
            (by rw [heqi]; exact hi) (by rw [heqj]; exact hj)
          omega
  have htrue_prob :
      (sightingMeasure π).real
          {ω : ℕ → Bool |
            consBool true ω ∈ {ω' : ℕ → Bool | ((n + 1 : ℕ) : ℕ∞) < admissionTime 2 W ω'}} =
        (1 - (π : ℝ)) ^ m *
          (sightingMeasure π).real
            {ω : ℕ → Bool | ((n - m : ℕ) : ℕ∞) < admissionTime 2 W ω} := by
    rw [htrue]
    simpa using sightingMeasure_real_prefix_and_shift π false m
      (measurableSet_natCast_lt_admissionTime 2 W (n - m))
  rw [htrue_prob]; ring

private lemma sum_tail_two_identity
    (π : unitInterval) {W : ℕ} (hW : 2 ≤ W) (N : ℕ) :
    let a : ℕ → ℝ :=
      fun n ↦ (sightingMeasure π).real {ω : ℕ → Bool | (n : ℕ∞) < admissionTime 2 W ω}
    let S : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range (k + 1), a n
    let ψ : ℝ := 1 - (1 - (π : ℝ)) ^ (W - 1)
    (π : ℝ) * S (N + (W - 1)) + a (N + W) =
      (1 + ψ) + (π : ℝ) * (1 - ψ) * S N := by
  intro a S ψ; set m := W - 1
  have hS_split : S (N + m + 1) = a 0 + ∑ n ∈ Finset.range (N + m + 1), a (n + 1) := by
    dsimp only [S]; rw [Finset.sum_range_succ', add_comm]
  have ha0 : a 0 = 1 := by
    have huniv : {ω : ℕ → Bool | ((0 : ℕ) : ℕ∞) < admissionTime 2 W ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Nat.cast_zero, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) (one_le_admissionTime 2 W ω)
    dsimp only [a]; rw [huniv, probReal_univ]
  have hrange_split :
      ∑ n ∈ Finset.range (N + m + 1), a (n + 1) =
        (∑ n ∈ Finset.range m, a (n + 1)) + ∑ n ∈ Finset.range (N + 1), a (m + n + 1) := by
    rw [show N + m + 1 = m + (N + 1) by omega, Finset.sum_range_add]
  have hsum_lt :
      ∑ n ∈ Finset.range m, a (n + 1) =
        (1 - (π : ℝ)) * (∑ n ∈ Finset.range m, a n) +
          (π : ℝ) * ∑ n ∈ Finset.range m, (1 - (π : ℝ)) ^ n := by
    rw [Finset.sum_congr rfl fun n hn ↦ tail_two_recurrence_lt π hW (Finset.mem_range.mp hn),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_ge :
      ∑ n ∈ Finset.range (N + 1), a (m + n + 1) =
        (1 - (π : ℝ)) * (∑ n ∈ Finset.range (N + 1), a (m + n)) +
          (π : ℝ) * (1 - (π : ℝ)) ^ m * S N := by
    have hcongr :
        ∑ n ∈ Finset.range (N + 1), a (m + n + 1) =
          ∑ n ∈ Finset.range (N + 1),
            ((1 - (π : ℝ)) * a (m + n) + (π : ℝ) * (1 - (π : ℝ)) ^ m * a n) :=
      Finset.sum_congr rfl fun n _ ↦ by
        have hrec := tail_two_recurrence_ge π hW (Nat.le_add_right m n)
        rwa [Nat.add_sub_cancel_left m n] at hrec
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS_Nm :
      (∑ n ∈ Finset.range m, a n) + ∑ n ∈ Finset.range (N + 1), a (m + n) = S (N + m) := by
    symm; dsimp only [S]; rw [show N + m + 1 = m + (N + 1) by omega, Finset.sum_range_add]
  have hgeom : (π : ℝ) * ∑ n ∈ Finset.range m, (1 - (π : ℝ)) ^ n = ψ := by
    have hmul := geom_sum_mul (1 - (π : ℝ)) m
    rw [show 1 - (π : ℝ) - 1 = -(π : ℝ) by ring] at hmul
    dsimp only [ψ]; linarith
  have hS_succ : S (N + m + 1) = S (N + m) + a (N + m + 1) := by
    dsimp only [S]; rw [Finset.sum_range_succ]
  have hNW : N + m + 1 = N + W := by omega
  have hpsi_sub : (1 - (π : ℝ)) ^ m = 1 - ψ := by dsimp only [ψ]; ring
  rw [hS_succ, ha0, hrange_split, hsum_lt, hsum_ge, hNW] at hS_split
  calc
    (π : ℝ) * S (N + m) + a (N + W)
      = S (N + m) + a (N + W) - (1 - (π : ℝ)) * S (N + m) := by ring
    _ = 1 + (1 - (π : ℝ)) * ((∑ n ∈ Finset.range m, a n) +
          ∑ n ∈ Finset.range (N + 1), a (m + n)) +
          (π : ℝ) * ∑ n ∈ Finset.range m, (1 - (π : ℝ)) ^ n +
          (π : ℝ) * (1 - (π : ℝ)) ^ m * S N - (1 - (π : ℝ)) * S (N + m) := by rw [hS_split]; ring
    _ = (1 + ψ) + (π : ℝ) * (1 - ψ) * S N := by rw [hS_Nm, hgeom, hpsi_sub]; ring

/-- Exact expected delay for threshold `k = 2` in `ℝ≥0∞` when `W ≥ 2` and `0 < (π : ℝ)`, equal
to `ENNReal.ofReal ((1 / (π : ℝ)) * (1 + 1 / (1 - (1 - (π : ℝ)) ^ (W - 1))))`. -/
theorem expectedDelayENNReal_two
    (π : unitInterval) (hπ : 0 < (π : ℝ)) {W : ℕ} (hW : 2 ≤ W) :
    expectedDelayENNReal π 2 W =
      ENNReal.ofReal ((1 / (π : ℝ)) * (1 + 1 / (1 - (1 - (π : ℝ)) ^ (W - 1)))) := by
  let a : ℕ → ℝ :=
    fun n ↦ (sightingMeasure π).real {ω : ℕ → Bool | (n : ℕ∞) < admissionTime 2 W ω}
  let S : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range (k + 1), a n
  let ψ : ℝ := 1 - (1 - (π : ℝ)) ^ (W - 1)
  have hψ_pos : 0 < ψ := twoSightingWindowProb_pos π hπ hW
  have h1mψ_nonneg : 0 ≤ 1 - ψ := by
    rw [show 1 - ψ = (1 - (π : ℝ)) ^ (W - 1) by dsimp only [ψ]; ring]
    exact pow_nonneg (sub_nonneg.mpr π.2.2) (W - 1)
  let M : ℝ := (1 / (π : ℝ)) * (1 + 1 / ψ)
  have hS_mono : Monotone S := fun i j hij ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hij))
      fun _ _ _ ↦ measureReal_nonneg
  have hS_bound : ∀ N : ℕ, S N ≤ M := by
    intro N; have hid := sum_tail_two_identity π hW N; dsimp only at hid
    have hle1 : S N ≤ S (N + (W - 1)) := hS_mono (Nat.le_add_right N (W - 1))
    have ha_nonneg : 0 ≤ a (N + W) := measureReal_nonneg
    have hle2 :
        (π : ℝ) * (1 - ψ) * S N ≤ (π : ℝ) * (1 - ψ) * S (N + (W - 1)) :=
      mul_le_mul_of_nonneg_left hle1 (mul_nonneg hπ.le h1mψ_nonneg)
    have hpi_psi_le : (π : ℝ) * ψ * S (N + (W - 1)) ≤ 1 + ψ := by linarith
    have hSNm_le : S (N + (W - 1)) ≤ M := by
      have hdiv : S (N + (W - 1)) ≤ (1 + ψ) / ((π : ℝ) * ψ) :=
        (le_div_iff₀' (mul_pos hπ hψ_pos)).mpr hpi_psi_le
      have hMeq : (1 + ψ) / ((π : ℝ) * ψ) = M := by
        dsimp only [M]; field_simp [hπ.ne', hψ_pos.ne']; ring
      exact hdiv.trans_eq hMeq
    exact hle1.trans hSNm_le
  have ha_sum : Summable a := by
    refine summable_of_sum_range_le (c := M) (fun _ ↦ measureReal_nonneg) fun N ↦ ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
      fun _ _ _ ↦ measureReal_nonneg).trans (hS_bound N)
  have hS_tend : Filter.Tendsto S Filter.atTop (nhds (∑' n : ℕ, a n)) :=
    ha_sum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hS_shift_tend :
      Filter.Tendsto (fun N : ℕ ↦ S (N + (W - 1))) Filter.atTop (nhds (∑' n : ℕ, a n)) :=
    hS_tend.comp (Filter.tendsto_add_atTop_nat (W - 1))
  have ha_shift_tend : Filter.Tendsto (fun N : ℕ ↦ a (N + W)) Filter.atTop (nhds 0) :=
    ha_sum.tendsto_atTop_zero.comp (Filter.tendsto_add_atTop_nat W)
  have hlim :
      (π : ℝ) * (∑' n : ℕ, a n) + 0 = (1 + ψ) + (π : ℝ) * (1 - ψ) * (∑' n : ℕ, a n) := by
    have h_eq :
        (fun N : ℕ ↦ (π : ℝ) * S (N + (W - 1)) + a (N + W)) =
          fun N : ℕ ↦ (1 + ψ) + (π : ℝ) * (1 - ψ) * S N :=
      funext (sum_tail_two_identity π hW)
    have hL := ((tendsto_const_nhds (x := (π : ℝ))).mul hS_shift_tend).add ha_shift_tend
    have hR := (tendsto_const_nhds (x := 1 + ψ)).add
      ((tendsto_const_nhds (x := (π : ℝ) * (1 - ψ))).mul hS_tend)
    rw [h_eq] at hL; exact tendsto_nhds_unique hL hR
  have htsum_eq : ∑' n : ℕ, a n = M := by
    have hdiv : ∑' n : ℕ, a n = (1 + ψ) / ((π : ℝ) * ψ) :=
      (eq_div_iff (mul_pos hπ hψ_pos).ne').mpr (by linarith)
    have hMeq : (1 + ψ) / ((π : ℝ) * ψ) = M := by
      dsimp only [M]; field_simp [hπ.ne', hψ_pos.ne']; ring
    exact hdiv.trans hMeq
  rw [expectedDelayENNReal_eq_tsum]
  have hcongr :
      ∑' n : ℕ, (sightingMeasure π) {ω : ℕ → Bool | (n : ℕ∞) < admissionTime 2 W ω} =
        ∑' n : ℕ, ENNReal.ofReal (a n) :=
    tsum_congr fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) ha_sum, htsum_eq]

/-- Exact expected delay for threshold `k = 2` in `ℝ` when `W ≥ 2` and `0 < (π : ℝ)`:
`expectedDelayReal π 2 W = (1 / (π : ℝ)) * (1 + 1 / (1 - (1 - (π : ℝ)) ^ (W - 1)))`. -/
theorem expectedDelayReal_two
    (π : unitInterval) (hπ : 0 < (π : ℝ)) {W : ℕ} (hW : 2 ≤ W) :
    expectedDelayReal π 2 W =
      (1 / (π : ℝ)) * (1 + 1 / (1 - (1 - (π : ℝ)) ^ (W - 1))) := by
  have hψ_pos : 0 < 1 - (1 - (π : ℝ)) ^ (W - 1) := twoSightingWindowProb_pos π hπ hW
  rw [expectedDelayReal_def, expectedDelayENNReal_two π hπ hW,
    ENNReal.toReal_ofReal (by positivity)]

end Papers.arxiv_2610_11007
