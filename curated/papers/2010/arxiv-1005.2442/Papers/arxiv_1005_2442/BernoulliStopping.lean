module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilin Mo and Bruno Sinopoli, "Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations", arXiv:1005.2442 (v1), https://arxiv.org/abs/1005.2442v1. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1005_2442.DeterminantAsymptotics

/-!
# Shifted Geometric Stopping Times and Two-Stage Filtered Stopping Times for Bernoulli Arrivals

This module formalizes the probabilistic stopping-time constructions and exact `lintegral` /
integrability criteria on `(ℕ → Bool)` under
`Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))`, supporting Sections V.B and VI
of Mo–Sinopoli (`arXiv:1005.2442v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1005_2442`:

- **Bernoulli product measure & shifts**: `isProbabilityMeasure_infinitePi_bernoulliBoolMeasure`,
  `isIIDSample_eval_bernoulliBoolMeasure`, `measurePreserving_add_bernoulliBoolMeasure`,
  `measurePreserving_shift_bernoulliBoolMeasure`, `ae_frequently_true_bernoulliBoolMeasure`,
  `ae_exists_true_bernoulliBoolMeasure`.
- **Multi-step shifted geometric times & gaps**: `shiftedArrivalAux`, `shiftedArrival`,
  `shiftedGap`, `gapCylinderEvent`, `le_shiftedGap_of_frequently_true`,
  `cumGap_shiftedGap_of_frequently_true`, `shiftedArrival_strictMono_of_frequently_true`,
  `lintegral_shiftedGap_prod_pow`, `lintegral_shiftedGap_prod_pow_lt_top_iff`,
  `integrable_shiftedGap_prod_pow`, `integral_shiftedGap_prod_pow`.
- **Subset-filtered two-stage stopping times**: `firstHit`, `secondFilteredHit`,
  `firstHit_and_secondFilteredHit_not_dvd_le`, `two_mul_tsum_gamma_inv_pow_bounds`,
  `le_tsum_gamma_filtered_pair_sum`, `tsum_gamma_not_dvd_pair_sum_le`,
  `ae_exists_secondFilteredHit`, `twoStageCylinder`, `measure_twoStageCylinder`,
  `lintegral_pow_firstHit`, `integrable_pow_firstHit_iff`, `lintegral_pow_secondFilteredHit`,
  `lintegral_pow_secondFilteredHit_lt_top_iff`, `integrable_pow_secondFilteredHit_iff`.

## Source correspondence

- Section V.B (`\label{theorem:bound}` proof, lines 737–759): `shiftedArrival`, `shiftedGap`,
  `gapCylinderEvent`, `measure_gapCylinderEvent`, `integrable_shiftedGap_prod_pow`,
  `integral_shiftedGap_prod_pow`.
- Section VI (`\label{theorem:criticalvaluefordegsystem}` &
  `\label{theorem:criticalvaluefordegsystem2}`, lines 1013–1085): `firstHit`, `secondFilteredHit`,
  `firstHit_and_secondFilteredHit_not_dvd_le`, `two_mul_tsum_gamma_inv_pow_bounds`,
  `le_tsum_gamma_filtered_pair_sum`, `tsum_gamma_not_dvd_pair_sum_le`, `twoStageCylinder`,
  `measure_twoStageCylinder`, `lintegral_pow_secondFilteredHit_lt_top_iff`,
  `integrable_pow_secondFilteredHit_iff`.

## Formalization Notes

In `journal2009kalman.tex` (lines 746, 753), the shifted geometric gap probability is printed with
exponent `(1 - p)^{k - \xi_j - 1} p` rather than `(1 - p)^{k - \xi_j} p` (there are `k - \xi_j`
misses on `[i_{j-1} + \xi_j, i_{j-1} + k)`). `measure_gapCylinderEvent` and
`integral_shiftedGap_prod_pow` use the exact `(1 - p)^{δ j - ξ j}` law.
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Bernoulli Product Measure, Shift Invariance, and Almost-Sure Recurrence -/

section BernoulliSequenceMeasure

/-- `Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))` is a probability measure. -/
theorem isProbabilityMeasure_infinitePi_bernoulliBoolMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) := by
  have : ∀ i : ℕ, IsProbabilityMeasure (Function.const ℕ (bernoulliBoolMeasure p) i) :=
    fun _ ↦ isProbabilityMeasure_bernoulliBoolMeasure hp
  infer_instance

/-- Coordinate evaluation `i ↦ (γ ↦ γ i)` is an i.i.d. `bernoulliBoolMeasure p` sequence. -/
theorem isIIDSample_eval_bernoulliBoolMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsIIDSample (fun (i : ℕ) (γ : ℕ → Bool) ↦ γ i) (bernoulliBoolMeasure p)
      (Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hp
  exact isIIDSample_eval_infinitePi (bernoulliBoolMeasure p)

/-- Left shift by `k` coordinates preserves the infinite-product `bernoulliBoolMeasure p` law. -/
theorem measurePreserving_add_bernoulliBoolMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    MeasurePreserving (fun (γ : ℕ → Bool) (i : ℕ) ↦ γ (i + k))
      (Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p)))
      (Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) := by
  have : ∀ i : ℕ, IsProbabilityMeasure (Function.const ℕ (bernoulliBoolMeasure p) i) :=
    fun _ ↦ isProbabilityMeasure_bernoulliBoolMeasure hp
  exact ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + k),
    Measure.map_infinitePi_infinitePi_of_inj
      (P := Function.const ℕ (bernoulliBoolMeasure p)) (add_left_injective k)⟩

/-- One-step left shift `γ ↦ fun i ↦ γ (i + 1)` preserves `bernoulliBoolMeasure p` product law. -/
theorem measurePreserving_shift_bernoulliBoolMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (fun (γ : ℕ → Bool) (i : ℕ) ↦ γ (i + 1))
      (Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p)))
      (Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) :=
  measurePreserving_add_bernoulliBoolMeasure hp 1

/-- For `p ∈ (0, 1]`, `γ i = true` occurs infinitely often almost surely. -/
theorem ae_frequently_true_bernoulliBoolMeasure {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᵐ γ ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))),
      ∀ N : ℕ, ∃ i ≥ N, γ i = true := by
  have hfreq := (isIIDSample_eval_bernoulliBoolMeasure
    ⟨hp.1.le, hp.2⟩).ae_frequently_mem_of_measure_ne_zero (measurableSet_singleton true)
    (by simp [hp.1])
  filter_upwards [hfreq] with γ hγ N
  obtain ⟨i, hiN, hi⟩ := frequently_atTop.mp hγ N
  exact ⟨i, hiN, by simpa using hi⟩

/-- For `p ∈ (0, 1]`, there exists `i : ℕ` with `γ i = true` almost surely. -/
theorem ae_exists_true_bernoulliBoolMeasure {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᵐ γ ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))),
      ∃ i : ℕ, γ i = true := by
  filter_upwards [ae_frequently_true_bernoulliBoolMeasure hp] with γ hγ
  obtain ⟨i, _, hi⟩ := hγ 0; exact ⟨i, hi⟩

end BernoulliSequenceMeasure

/-! ### 2. Helpers for `Nat.sInf`, Cylinders, Partitions, and `ENNReal` Sums -/

section Helpers

private lemma measurable_nat_sInf {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → Prop} (hP : ∀ i : ℕ, MeasurableSet {ω : Ω | P i ω}) :
    Measurable (fun ω : Ω ↦ sInf {i : ℕ | P i ω}) := by
  refine measurable_to_countable' fun m ↦ ?_
  rcases m with _ | k
  · have hpre : (fun ω : Ω ↦ sInf {i : ℕ | P i ω}) ⁻¹' {0} =
        {ω : Ω | P 0 ω} ∪ ⋂ i : ℕ, {ω : Ω | ¬ P i ω} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
        Set.mem_ofPred_eq]
      refine ⟨fun hs ↦ ?_, ?_⟩
      · by_cases hne : {i : ℕ | P i ω}.Nonempty
        · exact Or.inl (hs ▸ Nat.sInf_mem hne)
        · exact Or.inr fun i hi ↦ hne ⟨i, hi⟩
      · rintro (h0 | hall)
        · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
        · have hemp : {i : ℕ | P i ω} = ∅ := Set.eq_empty_iff_forall_notMem.mpr hall
          rw [hemp, Nat.sInf_empty]
    rw [hpre]; exact (hP 0).union (MeasurableSet.iInter fun i ↦ (hP i).compl)
  · have hpre : (fun ω : Ω ↦ sInf {i : ℕ | P i ω}) ⁻¹' {k + 1} =
        {ω : Ω | P (k + 1) ω} ∩ ⋂ i < k + 1, {ω : Ω | ¬ P i ω} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      refine ⟨fun hs ↦ ?_, fun ⟨hk, hlt⟩ ↦ ?_⟩
      · have hne : {i : ℕ | P i ω}.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, Nat.sInf_empty] at hs
          exact Nat.succ_ne_zero k hs.symm
        exact ⟨hs ▸ Nat.sInf_mem hne, fun i hi hPi ↦ by
          have := Nat.sInf_le (s := {i : ℕ | P i ω}) hPi; omega⟩
      · refine le_antisymm (Nat.sInf_le hk) (le_csInf ⟨k + 1, hk⟩ fun i hi ↦ ?_)
        by_contra hlti; exact hlt i (by omega) hi
    rw [hpre]
    exact (hP (k + 1)).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ ↦ (hP i).compl)

private lemma measurableSet_pi_eq_bool (i : ℕ) (b : Bool) :
    MeasurableSet {γ : ℕ → Bool | γ i = b} :=
  (measurableSet_singleton b).preimage (measurable_pi_apply i)

private lemma measure_biInter_bool_cylinders {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {I_true I_false : Finset ℕ} (hdisj : Disjoint I_true I_false) :
    Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))
        ((⋂ i ∈ I_true, {γ : ℕ → Bool | γ i = true}) ∩
          (⋂ i ∈ I_false, {γ : ℕ → Bool | γ i = false})) =
      ENNReal.ofReal (p ^ I_true.card * (1 - p) ^ I_false.card) := by
  have heq : ((⋂ i ∈ I_true, {γ : ℕ → Bool | γ i = true}) ∩
      (⋂ i ∈ I_false, {γ : ℕ → Bool | γ i = false})) =
      ⋂ i ∈ I_true ∪ I_false, (fun γ : ℕ → Bool ↦ γ i) ⁻¹'
        (if i ∈ I_true then {true} else {false}) := by
    ext γ; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage,
      Finset.mem_union]
    refine ⟨?_, fun h ↦ ⟨fun i hiT ↦ ?_, fun i hiF ↦ ?_⟩⟩
    · rintro ⟨hT, hF⟩ i (hiT | hiF)
      · simp [hiT, hT i hiT]
      · simp [Finset.disjoint_right.mp hdisj hiF, hF i hiF]
    · simpa [hiT] using h i (Or.inl hiT)
    · simpa [Finset.disjoint_right.mp hdisj hiF] using h i (Or.inr hiF)
  rw [heq, (isIIDSample_eval_bernoulliBoolMeasure hp).measure_biInter_preimage_eq_prod _
    fun _ _ ↦ by split_ifs <;> exact measurableSet_singleton _, Finset.prod_union hdisj]
  have hT : (∏ i ∈ I_true, bernoulliBoolMeasure p (if i ∈ I_true then {true} else {false})) =
      ENNReal.ofReal p ^ I_true.card := by
    rw [← Finset.prod_const (b := ENNReal.ofReal p)]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  have hF : (∏ i ∈ I_false, bernoulliBoolMeasure p (if i ∈ I_true then {true} else {false})) =
      ENNReal.ofReal (1 - p) ^ I_false.card := by
    rw [← Finset.prod_const (b := ENNReal.ofReal (1 - p))]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.disjoint_right.mp hdisj hi]
  rw [hT, hF, ← ENNReal.ofReal_pow hp.1, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp.2),
    ← ENNReal.ofReal_mul (pow_nonneg hp.1 _)]

private lemma lintegral_eq_tsum_of_partition {α β : Type*} [MeasurableSpace α] [Countable β]
    {μ : Measure α} {C : β → Set α} (hCm : ∀ b, MeasurableSet (C b))
    (hCd : Pairwise fun b₁ b₂ ↦ Disjoint (C b₁) (C b₂)) (hae : ∀ᵐ x ∂μ, x ∈ ⋃ b, C b)
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (hfg : ∀ b, ∀ x ∈ C b, f x = g b) :
    ∫⁻ x, f x ∂μ = ∑' b : β, g b * μ (C b) := by
  have heq : (⋃ b, C b) =ᵐ[μ] Set.univ := Filter.eventuallyEqSet_univ.mpr hae
  rw [← setLIntegral_univ, ← setLIntegral_congr heq, lintegral_iUnion hCm hCd]
  refine tsum_congr fun b ↦ ?_
  rw [setLIntegral_congr_fun (hCm b) (fun x hx ↦ hfg b x hx), setLIntegral_const]

private lemma ofReal_mul_one_sub_inv_lt_top_iff {a b : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * (1 - ENNReal.ofReal b)⁻¹ < ⊤ ↔ b < 1 := by
  rw [ENNReal.mul_lt_top_iff]
  refine ⟨?_, fun hlt ↦ Or.inl ⟨ENNReal.ofReal_lt_top, ?_⟩⟩
  · rintro (⟨_, hinv⟩ | h0 | hinv)
    · rwa [← ENNReal.tsum_geometric, tsum_geometric_lt_top, ENNReal.ofReal_lt_one] at hinv
    · exact absurd h0 (ENNReal.ofReal_pos.mpr ha).ne'
    · simp at hinv
  · rw [← ENNReal.tsum_geometric, tsum_geometric_lt_top, ENNReal.ofReal_lt_one]; exact hlt

private lemma cumGap_fin_zero {d : ℕ} (δ : Fin d → ℕ) (j : Fin d) (hj : j.1 = 0) :
    cumGap δ j = δ j := by
  have hd : d ≠ 0 := by have := j.2; omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hj0 : j = 0 := Fin.ext hj
  subst hj0; exact cumGap_zero δ

private lemma cumGap_fin_succ {d : ℕ} (δ : Fin d → ℕ) (j : Fin d) (k : ℕ) (hj : j.1 = k + 1) :
    cumGap δ ⟨k, by have := j.2; omega⟩ + δ j = cumGap δ j := by
  have hd : d ≠ 0 := by have := j.2; omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  let k' : Fin n := ⟨k, by have := j.2; omega⟩
  have hj_eq : j = k'.succ := Fin.ext hj
  have hk_eq : (⟨k, by have := j.2; omega⟩ : Fin (n + 1)) = k'.castSucc := rfl
  rw [hk_eq, hj_eq]; exact cumGap_castSucc_add_succ δ k'

private lemma tsum_pi_fin_prod {d : ℕ} (g : Fin d → ℕ → ℝ≥0∞) :
    (∑' k : Fin d → ℕ, ∏ j : Fin d, g j (k j)) = ∏ j : Fin d, ∑' m : ℕ, g j m := by
  induction d with
  | zero => simp
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℕ)
    rw [← e.tsum_eq (fun k ↦ ∏ j : Fin (d + 1), g j (k j))]
    have hrewrite : (fun x : ℕ × (Fin d → ℕ) ↦ ∏ j : Fin (d + 1), g j (e x j)) =
        fun x ↦ g 0 x.1 * ∏ j : Fin d, g j.succ (x.2 j) := by
      funext ⟨m, k⟩; rw [Fin.prod_univ_succ]; simp [e, Fin.consEquiv_apply]
    rw [hrewrite, tsum_prod'
      (f := fun x : ℕ × (Fin d → ℕ) ↦ g 0 x.1 * ∏ j : Fin d, g j.succ (x.2 j))]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih (fun j ↦ g j.succ),
      Fin.prod_univ_succ]

private lemma tsum_ofReal_lt_top_iff_summable {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    (∑' a : α, ENNReal.ofReal (f a)) < ⊤ ↔ Summable f := by
  refine ⟨fun hlt ↦ ?_, fun hs ↦ hs.tsum_ofReal_lt_top⟩
  let g : α → ℝ≥0 := fun a ↦ ⟨f a, hf a⟩
  have hg : (∑' a : α, (g a : ℝ≥0∞)) ≠ ⊤ := by
    rw [show (fun a ↦ (g a : ℝ≥0∞)) = fun a ↦ ENNReal.ofReal (f a) from
      funext fun a ↦ (ENNReal.ofReal_eq_coe_nnreal (hf a)).symm]
    exact hlt.ne
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hg)

end Helpers

/-! ### 3. Multi-Step Shifted Geometric Arrival Times and Gaps (Section V.B) -/

section ShiftedGeometricStopping

/-- Auxiliary `ℕ`-indexed multi-step shifted geometric arrival time. -/
noncomputable def shiftedArrivalAux (ξ : ℕ → ℕ) (γ : ℕ → Bool) : ℕ → ℕ
  | 0 => sInf {i : ℕ | ξ 0 ≤ i ∧ γ i = true}
  | k + 1 => sInf {i : ℕ | shiftedArrivalAux ξ γ k + ξ (k + 1) ≤ i ∧ γ i = true}

lemma shiftedArrivalAux_def (ξ : ℕ → ℕ) (γ : ℕ → Bool) :
    shiftedArrivalAux ξ γ = Nat.rec (sInf {i : ℕ | ξ 0 ≤ i ∧ γ i = true})
      (fun k prev ↦ sInf {i : ℕ | prev + ξ (k + 1) ≤ i ∧ γ i = true}) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [shiftedArrivalAux, ih]

@[simp, grind =] lemma shiftedArrivalAux_zero (ξ : ℕ → ℕ) (γ : ℕ → Bool) :
    shiftedArrivalAux ξ γ 0 = sInf {i : ℕ | ξ 0 ≤ i ∧ γ i = true} := rfl

@[simp, grind =] lemma shiftedArrivalAux_succ (ξ : ℕ → ℕ) (γ : ℕ → Bool) (k : ℕ) :
    shiftedArrivalAux ξ γ (k + 1) =
      sInf {i : ℕ | shiftedArrivalAux ξ γ k + ξ (k + 1) ≤ i ∧ γ i = true} := rfl

/-- Multi-step shifted geometric arrival times `i_0, ..., i_{d-1}` defined recursively by
`i_0 = inf {i ≥ ξ 0 | γ i = true}` and `i_{j+1} = inf {i ≥ i_j + ξ (j+1) | γ i = true}`. -/
noncomputable def shiftedArrival {d : ℕ} (ξ : Fin d → ℕ) (γ : ℕ → Bool) (j : Fin d) : ℕ :=
  shiftedArrivalAux (fun k ↦ if h : k < d then ξ ⟨k, h⟩ else 1) γ j.1

lemma shiftedArrival_def {d : ℕ} (ξ : Fin d → ℕ) (γ : ℕ → Bool) (j : Fin d) :
    shiftedArrival ξ γ j =
      shiftedArrivalAux (fun k ↦ if h : k < d then ξ ⟨k, h⟩ else 1) γ j.1 := rfl

@[simp, grind =] lemma shiftedArrival_zero {d : ℕ} (ξ : Fin (d + 1) → ℕ) (γ : ℕ → Bool) :
    shiftedArrival ξ γ 0 = sInf {i : ℕ | ξ 0 ≤ i ∧ γ i = true} := by simp [shiftedArrival_def]

@[simp, grind =] lemma shiftedArrival_succ {d : ℕ} (ξ : Fin (d + 1) → ℕ) (γ : ℕ → Bool)
    (k : Fin d) : shiftedArrival ξ γ k.succ =
      sInf {i : ℕ | shiftedArrival ξ γ k.castSucc + ξ k.succ ≤ i ∧ γ i = true} := by
  simp [shiftedArrival_def, Fin.val_succ, Fin.val_castSucc]; rfl

/-- Incremental inter-arrival gaps `Δ i_0 = i_0` and `Δ i_j = i_j - i_{j-1}` for `j ≥ 1`. -/
noncomputable def shiftedGap {d : ℕ} (ξ : Fin d → ℕ) (γ : ℕ → Bool) (j : Fin d) : ℕ :=
  if j.1 = 0 then shiftedArrival ξ γ j
  else shiftedArrival ξ γ j - shiftedArrival ξ γ ⟨j.1 - 1, by omega⟩

lemma shiftedGap_def {d : ℕ} (ξ : Fin d → ℕ) (γ : ℕ → Bool) (j : Fin d) :
    shiftedGap ξ γ j = if j.1 = 0 then shiftedArrival ξ γ j
      else shiftedArrival ξ γ j - shiftedArrival ξ γ ⟨j.1 - 1, by omega⟩ := rfl

@[simp, grind =] lemma shiftedGap_zero {d : ℕ} (ξ : Fin (d + 1) → ℕ) (γ : ℕ → Bool) :
    shiftedGap ξ γ 0 = shiftedArrival ξ γ 0 := by simp [shiftedGap_def]

@[simp, grind =] lemma shiftedGap_succ {d : ℕ} (ξ : Fin (d + 1) → ℕ) (γ : ℕ → Bool) (k : Fin d) :
    shiftedGap ξ γ k.succ = shiftedArrival ξ γ k.succ - shiftedArrival ξ γ k.castSucc := by
  simp [shiftedGap_def, Fin.val_succ, Fin.castSucc]; rfl

private lemma shiftedArrivalAux_zero_spec (ξ : ℕ → ℕ) {γ : ℕ → Bool}
    (hinf : ∀ N : ℕ, ∃ i ≥ N, γ i = true) :
    ξ 0 ≤ shiftedArrivalAux ξ γ 0 ∧ γ (shiftedArrivalAux ξ γ 0) = true ∧
      ∀ t : ℕ, ξ 0 ≤ t → t < shiftedArrivalAux ξ γ 0 → γ t = false := by
  obtain ⟨i, hi, hγi⟩ := hinf (ξ 0)
  have hmem := Nat.sInf_mem (s := {i : ℕ | ξ 0 ≤ i ∧ γ i = true}) ⟨i, hi, hγi⟩
  refine ⟨hmem.1, hmem.2, fun t ht1 ht2 ↦ ?_⟩
  by_contra htrue
  have hle : shiftedArrivalAux ξ γ 0 ≤ t := Nat.sInf_le (s := {i : ℕ | ξ 0 ≤ i ∧ γ i = true})
    ⟨ht1, Bool.eq_true_of_not_eq_false htrue⟩
  omega

private lemma shiftedArrivalAux_succ_spec (ξ : ℕ → ℕ) {γ : ℕ → Bool}
    (hinf : ∀ N : ℕ, ∃ i ≥ N, γ i = true) (k : ℕ) :
    shiftedArrivalAux ξ γ k + ξ (k + 1) ≤ shiftedArrivalAux ξ γ (k + 1) ∧
      γ (shiftedArrivalAux ξ γ (k + 1)) = true ∧
      ∀ t : ℕ, shiftedArrivalAux ξ γ k + ξ (k + 1) ≤ t →
        t < shiftedArrivalAux ξ γ (k + 1) → γ t = false := by
  obtain ⟨i, hi, hγi⟩ := hinf (shiftedArrivalAux ξ γ k + ξ (k + 1))
  have hmem := Nat.sInf_mem
    (s := {i : ℕ | shiftedArrivalAux ξ γ k + ξ (k + 1) ≤ i ∧ γ i = true}) ⟨i, hi, hγi⟩
  refine ⟨hmem.1, hmem.2, fun t ht1 ht2 ↦ ?_⟩
  by_contra htrue
  have hle : shiftedArrivalAux ξ γ (k + 1) ≤ t := Nat.sInf_le
    (s := {i : ℕ | shiftedArrivalAux ξ γ k + ξ (k + 1) ≤ i ∧ γ i = true})
    ⟨ht1, Bool.eq_true_of_not_eq_false htrue⟩
  omega

/-- Whenever `γ` has infinitely many arrivals, every shifted gap satisfies
`ξ j ≤ shiftedGap ξ γ j`. -/
theorem le_shiftedGap_of_frequently_true {d : ℕ} (ξ : Fin d → ℕ) {γ : ℕ → Bool}
    (hinf : ∀ N : ℕ, ∃ i ≥ N, γ i = true) (j : Fin d) : ξ j ≤ shiftedGap ξ γ j := by
  let ξ' : ℕ → ℕ := fun k ↦ if h : k < d then ξ ⟨k, h⟩ else 1
  by_cases hj : j.1 = 0
  · have h0 := (shiftedArrivalAux_zero_spec ξ' hinf).1
    have hd0 : 0 < d := by have := j.2; omega
    have hj0 : (⟨0, hd0⟩ : Fin d) = j := Fin.ext hj.symm
    have hξ0 : ξ' 0 = ξ j := by simp [ξ', hd0, hj0]
    simp only [shiftedGap_def, hj, ↓reduceIte, shiftedArrival_def]; rw [← hξ0]; exact h0
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hs := (shiftedArrivalAux_succ_spec ξ' hinf k).1
    have hk1 : k + 1 < d := by have := j.2; omega
    have hjk : (⟨k + 1, hk1⟩ : Fin d) = j := Fin.ext hk.symm
    have hξk : ξ' (k + 1) = ξ j := by simp [ξ', hk1, hjk]
    have hk_eq : (⟨j.1 - 1, by omega⟩ : Fin d) = ⟨k, by omega⟩ :=
      Fin.ext (show j.1 - 1 = k by omega)
    have hle : shiftedArrivalAux (fun m ↦ if h : m < d then ξ ⟨m, h⟩ else 1) γ k + ξ j ≤
        shiftedArrivalAux (fun m ↦ if h : m < d then ξ ⟨m, h⟩ else 1) γ (k + 1) := by
      rw [← hξk]; exact hs
    have hgap : shiftedGap ξ γ j =
        shiftedArrivalAux (fun m ↦ if h : m < d then ξ ⟨m, h⟩ else 1) γ (k + 1) -
          shiftedArrivalAux (fun m ↦ if h : m < d then ξ ⟨m, h⟩ else 1) γ k := by
      rw [shiftedGap_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), hk_eq,
        shiftedArrival_def, shiftedArrival_def, hk]
    omega

/-- Whenever `γ` has infinitely many arrivals, `γ (shiftedArrival ξ γ j) = true` for all `j`. -/
theorem gamma_shiftedArrival_of_frequently_true {d : ℕ} (ξ : Fin d → ℕ) {γ : ℕ → Bool}
    (hinf : ∀ N : ℕ, ∃ i ≥ N, γ i = true) (j : Fin d) : γ (shiftedArrival ξ γ j) = true := by
  rcases Nat.eq_zero_or_pos j.1 with hj | hj
  · simpa [shiftedArrival_def, hj] using
      (shiftedArrivalAux_zero_spec (fun k ↦ if h : k < d then ξ ⟨k, h⟩ else 1) hinf).2.1
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simpa [shiftedArrival_def, hk] using
      (shiftedArrivalAux_succ_spec (fun k ↦ if h : k < d then ξ ⟨k, h⟩ else 1) hinf k).2.1

/-- Whenever `γ` has infinitely many arrivals, `shiftedArrival ξ γ` is monotone. -/
theorem shiftedArrival_monotone_of_frequently_true {d : ℕ} (ξ : Fin d → ℕ) {γ : ℕ → Bool}
    (hinf : ∀ N : ℕ, ∃ i ≥ N, γ i = true) : Monotone (shiftedArrival ξ γ) := by
  let ξ' : ℕ → ℕ := fun k ↦ if h : k < d then ξ ⟨k, h⟩ else 1
  have hmono_aux : Monotone (shiftedArrivalAux ξ' γ) :=
    monotone_nat_of_le_succ fun k ↦ le_self_add.trans (shiftedArrivalAux_succ_spec ξ' hinf k).1
  exact fun a b hab ↦ hmono_aux (Fin.le_def.mp hab)

/-- Whenever `γ` has infinitely many arrivals,
`cumGap (shiftedGap ξ γ) = shiftedArrival ξ γ`. -/
theorem cumGap_shiftedGap_of_frequently_true {d : ℕ} (ξ : Fin d → ℕ) {γ : ℕ → Bool}
    (hinf : ∀ N : ℕ, ∃ i ≥ N, γ i = true) :
    cumGap (shiftedGap ξ γ) = shiftedArrival ξ γ := by
  ext ⟨j, hj⟩
  induction j with
  | zero => rw [cumGap_fin_zero _ _ rfl, shiftedGap_def]; simp
  | succ k ih =>
    rw [← cumGap_fin_succ (shiftedGap ξ γ) ⟨k + 1, hj⟩ k rfl, ih (by omega), shiftedGap_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hmono := shiftedArrival_monotone_of_frequently_true ξ hinf
      (Fin.le_def.mpr (Nat.le_succ k) : (⟨k, by omega⟩ : Fin d) ≤ ⟨k + 1, hj⟩)
    omega

/-- Whenever `1 ≤ ξ j` and `γ` has infinitely many arrivals, `shiftedArrival ξ γ` is strictly
monotone. -/
theorem shiftedArrival_strictMono_of_frequently_true {d : ℕ} {ξ : Fin d → ℕ}
    (hξ : ∀ j : Fin d, 1 ≤ ξ j) {γ : ℕ → Bool} (hinf : ∀ N : ℕ, ∃ i ≥ N, γ i = true) :
    StrictMono (shiftedArrival ξ γ) := by
  rw [← cumGap_shiftedGap_of_frequently_true ξ hinf]
  exact cumGap_strictMono_of_pos fun j ↦
    (hξ j).trans (le_shiftedGap_of_frequently_true ξ hinf j)

/-- Whenever `1 ≤ ξ j` and `γ` has infinitely many arrivals, `1 ≤ shiftedArrival ξ γ j`. -/
theorem one_le_shiftedArrival_of_frequently_true {d : ℕ} {ξ : Fin d → ℕ}
    (hξ : ∀ j : Fin d, 1 ≤ ξ j) {γ : ℕ → Bool} (hinf : ∀ N : ℕ, ∃ i ≥ N, γ i = true)
    (j : Fin d) : 1 ≤ shiftedArrival ξ γ j := by
  let j0 : Fin d := ⟨0, by have := j.2; omega⟩
  have h0 : 1 ≤ shiftedArrival ξ γ j0 := by
    have hle := le_shiftedGap_of_frequently_true ξ hinf j0
    have hgap : shiftedGap ξ γ j0 = shiftedArrival ξ γ j0 := by simp [shiftedGap_def, j0]
    linarith [hξ j0]
  exact h0.trans (shiftedArrival_monotone_of_frequently_true ξ hinf
    (Fin.le_def.mpr (Nat.zero_le _)))

/-- Finite-prefix cylinder event where the multi-step shifted gaps equal `δ : Fin d → ℕ`. -/
def gapCylinderEvent {d : ℕ} (ξ δ : Fin d → ℕ) : Set (ℕ → Bool) :=
  {γ : ℕ → Bool | ∀ j : Fin d, γ (cumGap δ j) = true ∧
    ∀ t : ℕ, (if j.1 = 0 then 0 else cumGap δ ⟨j.1 - 1, by omega⟩) + ξ j ≤ t →
      t < cumGap δ j → γ t = false}

lemma gapCylinderEvent_def {d : ℕ} (ξ δ : Fin d → ℕ) :
    gapCylinderEvent ξ δ =
      {γ : ℕ → Bool | ∀ j : Fin d, γ (cumGap δ j) = true ∧
        ∀ t : ℕ, (if j.1 = 0 then 0 else cumGap δ ⟨j.1 - 1, by omega⟩) + ξ j ≤ t →
          t < cumGap δ j → γ t = false} := rfl

@[simp, grind =] lemma mem_gapCylinderEvent_iff {d : ℕ} (ξ δ : Fin d → ℕ) (γ : ℕ → Bool) :
    γ ∈ gapCylinderEvent ξ δ ↔
      ∀ j : Fin d, γ (cumGap δ j) = true ∧
        ∀ t : ℕ, (if j.1 = 0 then 0 else cumGap δ ⟨j.1 - 1, by omega⟩) + ξ j ≤ t →
          t < cumGap δ j → γ t = false := Iff.rfl

/-- Every sequence `γ` with infinitely many arrivals belongs to
`gapCylinderEvent ξ (shiftedGap ξ γ)`. -/
theorem mem_gapCylinderEvent_shiftedGap_of_frequently_true {d : ℕ} (ξ : Fin d → ℕ) {γ : ℕ → Bool}
    (hinf : ∀ N : ℕ, ∃ i ≥ N, γ i = true) : γ ∈ gapCylinderEvent ξ (shiftedGap ξ γ) := by
  rw [mem_gapCylinderEvent_iff]; intro j
  rw [cumGap_shiftedGap_of_frequently_true ξ hinf]
  refine ⟨gamma_shiftedArrival_of_frequently_true ξ hinf j, fun t ht1 ht2 ↦ ?_⟩
  let ξ' : ℕ → ℕ := fun k ↦ if h : k < d then ξ ⟨k, h⟩ else 1
  by_cases hj : j.1 = 0
  · have hd0 : 0 < d := by have := j.2; omega
    have hj0 : (⟨0, hd0⟩ : Fin d) = j := Fin.ext hj.symm
    have hξ0 : ξ' 0 = ξ j := by simp [ξ', hd0, hj0]
    simp only [hj, ↓reduceIte, zero_add] at ht1
    exact (shiftedArrivalAux_zero_spec ξ' hinf).2.2 t (hξ0 ▸ ht1)
      (by simpa [shiftedArrival_def, hj] using ht2)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hk1 : k + 1 < d := by have := j.2; omega
    have hjk : (⟨k + 1, hk1⟩ : Fin d) = j := Fin.ext hk.symm
    have hξk : ξ' (k + 1) = ξ j := by simp [ξ', hk1, hjk]
    have hk_eq : (⟨j.1 - 1, by omega⟩ : Fin d) = ⟨k, by omega⟩ :=
      Fin.ext (show j.1 - 1 = k by omega)
    simp only [hj, ↓reduceIte, hk_eq] at ht1
    have ht1' : shiftedArrivalAux ξ' γ k + ξ' (k + 1) ≤ t := by
      rw [hξk]; exact ht1
    have ht2' : t < shiftedArrivalAux ξ' γ (k + 1) := by
      rw [← hjk] at ht2; exact ht2
    exact (shiftedArrivalAux_succ_spec ξ' hinf k).2.2 t ht1' ht2'

/-- Every `γ ∈ gapCylinderEvent ξ δ` (with `ξ ≤ δ`) has `shiftedArrival ξ γ = cumGap δ`. -/
theorem shiftedArrival_eq_cumGap_of_mem_gapCylinderEvent {d : ℕ} {ξ δ : Fin d → ℕ}
    (hδ : ∀ j : Fin d, ξ j ≤ δ j) {γ : ℕ → Bool} (hγ : γ ∈ gapCylinderEvent ξ δ) :
    shiftedArrival ξ γ = cumGap δ := by
  ext ⟨j, hj⟩
  induction j with
  | zero =>
    obtain ⟨hm_true, hm_false⟩ := (mem_gapCylinderEvent_iff ξ δ γ).mp hγ ⟨0, hj⟩
    have hmem : cumGap δ ⟨0, hj⟩ ∈ {i : ℕ | ξ ⟨0, hj⟩ ≤ i ∧ γ i = true} :=
      ⟨cumGap_fin_zero δ ⟨0, hj⟩ rfl ▸ hδ ⟨0, hj⟩, hm_true⟩
    have hsInf : sInf {i : ℕ | ξ ⟨0, hj⟩ ≤ i ∧ γ i = true} = cumGap δ ⟨0, hj⟩ := by
      refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun t ht ↦ ?_)
      by_contra hlt; have hfl := hm_false t (by simpa using ht.1) (by omega); simp_all
    rw [show shiftedArrival ξ γ ⟨0, hj⟩ = sInf {i : ℕ | ξ ⟨0, hj⟩ ≤ i ∧ γ i = true} by
      simp only [shiftedArrival_def, shiftedArrivalAux_zero, hj, ↓reduceDIte]]
    exact hsInf
  | succ k ih =>
    have hih := ih (by omega)
    obtain ⟨hm_true, hm_false⟩ := (mem_gapCylinderEvent_iff ξ δ γ).mp hγ ⟨k + 1, hj⟩
    have hcum_succ := cumGap_fin_succ δ ⟨k + 1, hj⟩ k rfl
    have hmem : cumGap δ ⟨k + 1, hj⟩ ∈
        {i : ℕ | cumGap δ ⟨k, by omega⟩ + ξ ⟨k + 1, hj⟩ ≤ i ∧ γ i = true} :=
      ⟨by have := hδ ⟨k + 1, hj⟩; omega, hm_true⟩
    have hsInf : sInf {i : ℕ | cumGap δ ⟨k, by omega⟩ + ξ ⟨k + 1, hj⟩ ≤ i ∧ γ i = true} =
        cumGap δ ⟨k + 1, hj⟩ := by
      refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun t ht ↦ ?_)
      by_contra hlt; have hfl := hm_false t (by simpa using ht.1) (by omega); simp_all
    rw [show shiftedArrival ξ γ ⟨k + 1, hj⟩ = sInf {i : ℕ |
      shiftedArrival ξ γ ⟨k, by omega⟩ + ξ ⟨k + 1, hj⟩ ≤ i ∧ γ i = true} by
      simp only [shiftedArrival_def, shiftedArrivalAux_succ, hj, ↓reduceDIte],
      hih]
    exact hsInf

/-- Every `γ ∈ gapCylinderEvent ξ δ` (with `ξ ≤ δ`) satisfies `shiftedGap ξ γ = δ`. -/
theorem shiftedGap_eq_of_mem_gapCylinderEvent {d : ℕ} {ξ δ : Fin d → ℕ}
    (hδ : ∀ j : Fin d, ξ j ≤ δ j) {γ : ℕ → Bool} (hγ : γ ∈ gapCylinderEvent ξ δ) :
    shiftedGap ξ γ = δ := by
  have harr := shiftedArrival_eq_cumGap_of_mem_gapCylinderEvent hδ hγ
  ext j
  by_cases hj : j.1 = 0
  · simp only [shiftedGap_def, hj, ↓reduceIte, harr, cumGap_fin_zero δ j hj]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp only [shiftedGap_def, hj, ↓reduceIte, harr]
    have hj_lt : j.1 < d := j.2
    have hsub := cumGap_fin_succ δ j k hk
    have hk_eq : (⟨j.1 - 1, by omega⟩ : Fin d) = ⟨k, by omega⟩ :=
      Fin.ext (show j.1 - 1 = k by omega)
    rw [hk_eq]; omega

/-- Cylinder events `gapCylinderEvent ξ δ` for distinct gap vectors `δ ≥ ξ` are disjoint. -/
theorem pairwise_disjoint_gapCylinderEvent {d : ℕ} (ξ : Fin d → ℕ) :
    Pairwise fun δ₁ δ₂ : {δ : Fin d → ℕ // ∀ j, ξ j ≤ δ j} ↦
      Disjoint (gapCylinderEvent ξ δ₁.1) (gapCylinderEvent ξ δ₂.1) := by
  intro δ₁ δ₂ hne
  refine Set.disjoint_left.mpr fun γ hγ₁ hγ₂ ↦ hne (Subtype.ext ?_)
  rw [← shiftedGap_eq_of_mem_gapCylinderEvent δ₁.2 hγ₁,
    shiftedGap_eq_of_mem_gapCylinderEvent δ₂.2 hγ₂]

/-- `gapCylinderEvent ξ δ` is measurable. -/
theorem measurableSet_gapCylinderEvent {d : ℕ} (ξ δ : Fin d → ℕ) :
    MeasurableSet (gapCylinderEvent ξ δ) := by
  have heq : gapCylinderEvent ξ δ =
      ⋂ j : Fin d, {γ : ℕ → Bool | γ (cumGap δ j) = true} ∩
        ⋂ t ∈ Finset.Ico ((if j.1 = 0 then 0 else cumGap δ ⟨j.1 - 1, by omega⟩) + ξ j)
          (cumGap δ j), {γ : ℕ → Bool | γ t = false} := by
    ext γ; simp [Finset.mem_Ico]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ (measurableSet_pi_eq_bool _ true).inter
    (Finset.measurableSet_biInter _ fun t _ ↦ measurableSet_pi_eq_bool t false)

/-- Exact `Bernoulli(p)` infinite-product probability of `gapCylinderEvent ξ δ`. -/
theorem measure_gapCylinderEvent {d : ℕ} {ξ δ : Fin d → ℕ} (hξ : ∀ j : Fin d, 1 ≤ ξ j)
    (hδ : ∀ j : Fin d, ξ j ≤ δ j) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p)) (gapCylinderEvent ξ δ) =
      ENNReal.ofReal (∏ j : Fin d, p * (1 - p) ^ (δ j - ξ j)) := by
  let lo : Fin d → ℕ := fun j ↦
    (if j.1 = 0 then 0 else cumGap δ ⟨j.1 - 1, by omega⟩) + ξ j
  let hi : Fin d → ℕ := fun j ↦ cumGap δ j
  have hcum_sub : ∀ j : Fin d, hi j - lo j = δ j - ξ j := fun j ↦ by
    dsimp only [lo, hi]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte, zero_add]; rw [cumGap_fin_zero δ j hj]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have hj_lt : j.1 < d := j.2
      have hsucc := cumGap_fin_succ δ j k hk
      have hk_eq : (⟨j.1 - 1, by omega⟩ : Fin d) = ⟨k, by omega⟩ :=
        Fin.ext (show j.1 - 1 = k by omega)
      simp only [hj, ↓reduceIte, hk_eq]; have := hδ j; omega
  have hhi_lt_lo : ∀ {j₁ j₂ : Fin d}, j₁ < j₂ → hi j₁ < lo j₂ := fun {j₁ j₂} hlt ↦ by
    have hj12 : j₁.1 < j₂.1 := Fin.lt_def.mp hlt
    have hj2_lt : j₂.1 < d := j₂.2
    have hj2 : j₂.1 ≠ 0 := by omega
    have hle : j₁ ≤ (⟨j₂.1 - 1, by omega⟩ : Fin d) := Fin.le_def.mpr (show j₁.1 ≤ j₂.1 - 1 by omega)
    have hm : cumGap δ j₁ ≤ cumGap δ ⟨j₂.1 - 1, by omega⟩ :=
      cumGap_monotone δ hle
    have := hξ j₂; dsimp only [hi, lo]; simp only [hj2, ↓reduceIte]; omega
  let S_true : Finset ℕ := Finset.univ.image hi
  let S_false : Finset ℕ := Finset.univ.biUnion fun j ↦ Finset.Ico (lo j) (hi j)
  have hdisj : Disjoint S_true S_false := Finset.disjoint_left.mpr fun t htT htF ↦ by
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp htT
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_biUnion.mp htF; rw [Finset.mem_Ico] at hj₂
    rcases lt_trichotomy j₁ j₂ with h12 | rfl | h21
    · have := hhi_lt_lo h12; omega
    · omega
    · have hm : hi j₂ ≤ hi j₁ := cumGap_monotone δ h21.le; omega
  have hS_true_card : S_true.card = d := by
    rw [Finset.card_image_of_injective _
      (cumGap_strictMono_of_pos fun j ↦ (hξ j).trans (hδ j)).injective, Finset.card_fin]
  have hS_false_card : S_false.card = ∑ j : Fin d, (δ j - ξ j) := by
    have hdisj_ico : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d))
        (fun j ↦ Finset.Ico (lo j) (hi j)) := fun j₁ _ j₂ _ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t ht1 ht2
      rw [Finset.mem_Ico] at ht1 ht2
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have := hhi_lt_lo h12; omega
      · have := hhi_lt_lo h21; omega
    rw [Finset.card_biUnion hdisj_ico]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.card_Ico, hcum_sub j]
  have heq : gapCylinderEvent ξ δ =
      (⋂ i ∈ S_true, {γ : ℕ → Bool | γ i = true}) ∩
        (⋂ i ∈ S_false, {γ : ℕ → Bool | γ i = false}) := by
    ext γ
    simp only [mem_gapCylinderEvent_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hT, hF⟩ j ↦ ⟨?_, fun t ht1 ht2 ↦ ?_⟩⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact (h j).1
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi; rw [Finset.mem_Ico] at hj
      exact (h j).2 i hj.1 hj.2
    · exact hT (hi j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · exact hF t (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_Ico.mpr ⟨ht1, ht2⟩⟩)
  rw [heq, measure_biInter_bool_cylinders hp hdisj, hS_true_card, hS_false_card]
  congr 1; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    Finset.prod_pow_eq_pow_sum]

/-- Each `shiftedArrivalAux ξ · k` is measurable on `ℕ → Bool`. -/
theorem measurable_shiftedArrivalAux (ξ : ℕ → ℕ) (k : ℕ) :
    Measurable (fun γ : ℕ → Bool ↦ shiftedArrivalAux ξ γ k) := by
  induction k with
  | zero =>
    refine measurable_nat_sInf fun i ↦ ?_
    by_cases hi : ξ 0 ≤ i
    · simpa [hi] using measurableSet_pi_eq_bool i true
    · simp [hi]
  | succ k ih =>
    refine measurable_nat_sInf fun i ↦ ?_
    exact ((ih.add_const _) measurableSet_Iic).inter (measurableSet_pi_eq_bool i true)

/-- Each `shiftedArrival ξ · j` is measurable on `ℕ → Bool`. -/
@[fun_prop]
theorem measurable_shiftedArrival {d : ℕ} (ξ : Fin d → ℕ) (j : Fin d) :
    Measurable (fun γ : ℕ → Bool ↦ shiftedArrival ξ γ j) :=
  measurable_shiftedArrivalAux _ j.1

/-- Each `shiftedGap ξ · j` is measurable on `ℕ → Bool`. -/
@[fun_prop]
theorem measurable_shiftedGap {d : ℕ} (ξ : Fin d → ℕ) (j : Fin d) :
    Measurable (fun γ : ℕ → Bool ↦ shiftedGap ξ γ j) := by
  by_cases hj : j.1 = 0
  · simpa [shiftedGap_def, hj] using measurable_shiftedArrival ξ j
  · simp only [shiftedGap_def, hj, ↓reduceIte]
    exact (measurable_of_countable (fun p : ℕ × ℕ ↦ p.1 - p.2)).comp
      ((measurable_shiftedArrival ξ j).prodMk (measurable_shiftedArrival ξ ⟨j.1 - 1, by omega⟩))

/-- General Lebesgue integral factorization over the gap cylinder partition for `shiftedGap`. -/
theorem lintegral_shiftedGap_comp {d : ℕ} {ξ : Fin d → ℕ} (hξ : ∀ j : Fin d, 1 ≤ ξ j)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (f : (Fin d → ℕ) → ℝ≥0∞) :
    ∫⁻ γ : ℕ → Bool, f (shiftedGap ξ γ)
        ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) =
      ∑' δ : {δ : Fin d → ℕ // ∀ j, ξ j ≤ δ j},
        f δ.1 * ENNReal.ofReal (∏ j : Fin d, p * (1 - p) ^ (δ.1 j - ξ j)) := by
  have hae : ∀ᵐ γ ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))),
      γ ∈ ⋃ δ : {δ : Fin d → ℕ // ∀ j, ξ j ≤ δ j}, gapCylinderEvent ξ δ.1 := by
    filter_upwards [ae_frequently_true_bernoulliBoolMeasure hp] with γ hinf
    exact Set.mem_iUnion.mpr ⟨⟨shiftedGap ξ γ, le_shiftedGap_of_frequently_true ξ hinf⟩,
      mem_gapCylinderEvent_shiftedGap_of_frequently_true ξ hinf⟩
  have hpart := @lintegral_eq_tsum_of_partition (ℕ → Bool)
    {δ : Fin d → ℕ // ∀ j, ξ j ≤ δ j} _ _
    (Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p)))
    (fun δ ↦ gapCylinderEvent ξ δ.1)
    (fun δ ↦ measurableSet_gapCylinderEvent ξ δ.1)
    (pairwise_disjoint_gapCylinderEvent ξ) hae
    (fun γ ↦ f (shiftedGap ξ γ)) (fun δ ↦ f δ.1)
    (fun δ γ hγ ↦ congrArg f (shiftedGap_eq_of_mem_gapCylinderEvent δ.2 hγ))
  refine hpart.trans (tsum_congr fun δ ↦ ?_)
  rw [measure_gapCylinderEvent hξ δ.2 ⟨hp.1.le, hp.2⟩]

/-- Exact Lebesgue integral of `∏ j, (w j) ^ (shiftedGap ξ γ j)` over `Bernoulli(p)^⊗ℕ`. -/
theorem lintegral_shiftedGap_prod_pow {d : ℕ} {ξ : Fin d → ℕ} (hξ : ∀ j : Fin d, 1 ≤ ξ j)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) {w : Fin d → ℝ} (hw : ∀ j : Fin d, 0 ≤ w j) :
    ∫⁻ γ : ℕ → Bool, ENNReal.ofReal (∏ j : Fin d, w j ^ shiftedGap ξ γ j)
        ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) =
      ∏ j : Fin d,
        ENNReal.ofReal (p * w j ^ ξ j) * (1 - ENNReal.ofReal ((1 - p) * w j))⁻¹ := by
  rw [lintegral_shiftedGap_comp hξ hp (fun δ ↦ ENNReal.ofReal (∏ j : Fin d, w j ^ δ j))]
  let e : (Fin d → ℕ) ≃ {δ : Fin d → ℕ // ∀ j, ξ j ≤ δ j} :=
    { toFun := fun k ↦ ⟨fun j ↦ ξ j + k j, fun j ↦ Nat.le_add_right _ _⟩
      invFun := fun δ j ↦ δ.1 j - ξ j
      left_inv := fun k ↦ funext fun j ↦ Nat.add_sub_cancel_left _ _
      right_inv := fun δ ↦ Subtype.ext (funext fun j ↦ Nat.add_sub_of_le (δ.2 j)) }
  rw [← e.tsum_eq]
  have hterm : ∀ k : Fin d → ℕ,
      ENNReal.ofReal (∏ j : Fin d, w j ^ (e k).1 j) *
          ENNReal.ofReal (∏ j : Fin d, p * (1 - p) ^ ((e k).1 j - ξ j)) =
        ∏ j : Fin d,
          ENNReal.ofReal (p * w j ^ ξ j) * ENNReal.ofReal ((1 - p) * w j) ^ k j := fun k ↦ by
    simp only [e, Equiv.coe_fn_mk, Nat.add_sub_cancel_left]
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hw j) _),
      ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ mul_nonneg
        (pow_nonneg (hw j) _) (mul_nonneg hp.1.le (pow_nonneg (sub_nonneg.mpr hp.2) _))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← ENNReal.ofReal_pow (mul_nonneg (sub_nonneg.mpr hp.2) (hw j)),
      ← ENNReal.ofReal_mul (mul_nonneg hp.1.le (pow_nonneg (hw j) _))]
    congr 1; rw [pow_add, mul_pow]; ring
  rw [tsum_congr hterm, tsum_pi_fin_prod
    (fun j m ↦ ENNReal.ofReal (p * w j ^ ξ j) * ENNReal.ofReal ((1 - p) * w j) ^ m)]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- Finiteness of `∫⁻ γ, ENNReal.ofReal (∏ j, (w j) ^ (shiftedGap ξ γ j))` iff `(1 - p) * w j < 1`
for all `j` (assuming `0 < w j`). -/
theorem lintegral_shiftedGap_prod_pow_lt_top_iff {d : ℕ} {ξ : Fin d → ℕ}
    (hξ : ∀ j : Fin d, 1 ≤ ξ j) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    {w : Fin d → ℝ} (hw : ∀ j : Fin d, 0 < w j) :
    (∫⁻ γ : ℕ → Bool, ENNReal.ofReal (∏ j : Fin d, w j ^ shiftedGap ξ γ j)
        ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) < ⊤) ↔
      ∀ j : Fin d, (1 - p) * w j < 1 := by
  rw [lintegral_shiftedGap_prod_pow hξ hp (fun j ↦ (hw j).le)]
  have hlt_iff : ∀ j : Fin d,
      ENNReal.ofReal (p * w j ^ ξ j) * (1 - ENNReal.ofReal ((1 - p) * w j))⁻¹ < ⊤ ↔
        (1 - p) * w j < 1 :=
    fun j ↦ ofReal_mul_one_sub_inv_lt_top_iff (mul_pos hp.1 (pow_pos (hw j) _))
  refine ⟨fun hprod j ↦ ?_, fun hlt ↦ ENNReal.prod_lt_top fun j _ ↦ (hlt_iff j).mpr (hlt j)⟩
  by_contra hnot
  have htop : ENNReal.ofReal (p * w j ^ ξ j) * (1 - ENNReal.ofReal ((1 - p) * w j))⁻¹ = ⊤ :=
    top_unique (not_lt.mp ((hlt_iff j).not.mpr hnot))
  have hpos : ∀ i : Fin d,
      ENNReal.ofReal (p * w i ^ ξ i) * (1 - ENNReal.ofReal ((1 - p) * w i))⁻¹ ≠ 0 := fun i ↦
    mul_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos hp.1 (pow_pos (hw i) _))).ne'
      (ENNReal.inv_ne_zero.mpr (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have hprod_top : ∏ i : Fin d, ENNReal.ofReal (p * w i ^ ξ i) *
      (1 - ENNReal.ofReal ((1 - p) * w i))⁻¹ = ⊤ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), htop,
      ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hpos i)]
  exact hprod.ne hprod_top

/-- Integrability of `∏ j, (w j) ^ (shiftedGap ξ γ j)` whenever `(1 - p) * w j < 1` for all `j`. -/
theorem integrable_shiftedGap_prod_pow {d : ℕ} {ξ : Fin d → ℕ} (hξ : ∀ j : Fin d, 1 ≤ ξ j)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) {w : Fin d → ℝ} (hw : ∀ j : Fin d, 0 ≤ w j)
    (hconv : ∀ j : Fin d, (1 - p) * w j < 1) :
    Integrable (fun γ : ℕ → Bool ↦ ∏ j : Fin d, w j ^ shiftedGap ξ γ j)
      (Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) := by
  let μ := Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))
  have hmeas : Measurable (fun γ : ℕ → Bool ↦ ∏ j : Fin d, w j ^ shiftedGap ξ γ j) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      measurable_from_top.comp (measurable_shiftedGap ξ j)
  have hnn : 0 ≤ᵐ[μ] fun γ : ℕ → Bool ↦ ∏ j : Fin d, w j ^ shiftedGap ξ γ j :=
    ae_of_all μ fun γ ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hw j) _
  refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
  rw [lintegral_shiftedGap_prod_pow hξ hp hw]
  refine ENNReal.prod_lt_top fun j _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [← ENNReal.tsum_geometric, tsum_geometric_lt_top, ENNReal.ofReal_lt_one]; exact hconv j

/-- Exact expectation formula for `∏ j, (w j) ^ (shiftedGap ξ γ j)` when `(1 - p) * w j < 1`. -/
theorem integral_shiftedGap_prod_pow {d : ℕ} {ξ : Fin d → ℕ} (hξ : ∀ j : Fin d, 1 ≤ ξ j)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) {w : Fin d → ℝ} (hw : ∀ j : Fin d, 0 ≤ w j)
    (hconv : ∀ j : Fin d, (1 - p) * w j < 1) :
    ∫ γ : ℕ → Bool, (∏ j : Fin d, w j ^ shiftedGap ξ γ j)
        ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) =
      ∏ j : Fin d, (p * w j ^ ξ j / (1 - (1 - p) * w j)) := by
  let μ := Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))
  have hmeas : Measurable (fun γ : ℕ → Bool ↦ ∏ j : Fin d, w j ^ shiftedGap ξ γ j) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      measurable_from_top.comp (measurable_shiftedGap ξ j)
  have hnn : 0 ≤ᵐ[μ] fun γ : ℕ → Bool ↦ ∏ j : Fin d, w j ^ shiftedGap ξ γ j :=
    ae_of_all μ fun γ ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hw j) _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable,
    lintegral_shiftedGap_prod_pow hξ hp hw]
  have hfac : ∀ j : Fin d,
      ENNReal.ofReal (p * w j ^ ξ j) * (1 - ENNReal.ofReal ((1 - p) * w j))⁻¹ =
        ENNReal.ofReal (p * w j ^ ξ j / (1 - (1 - p) * w j)) := fun j ↦ by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (mul_nonneg (sub_nonneg.mpr hp.2) (hw j)),
      ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr (hconv j)),
      ← ENNReal.ofReal_mul (mul_nonneg hp.1.le (pow_nonneg (hw j) _)), div_eq_mul_inv]
  simp_rw [hfac, ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦
    div_nonneg (mul_nonneg hp.1.le (pow_nonneg (hw j) _)) (sub_pos.mpr (hconv j)).le]
  exact ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦
    div_nonneg (mul_nonneg hp.1.le (pow_nonneg (hw j) _)) (sub_pos.mpr (hconv j)).le)

end ShiftedGeometricStopping

/-! ### 4. Subset-Filtered Two-Stage Stopping Times (Section VI) -/

section TwoStageFilteredStopping

/-- First arrival index `firstHit γ = sInf {i : ℕ | γ i = true}` (`τ₁ = firstHit γ + 1`). -/
noncomputable def firstHit (γ : ℕ → Bool) : ℕ := sInf {i : ℕ | γ i = true}
lemma firstHit_def (γ : ℕ → Bool) : firstHit γ = sInf {i : ℕ | γ i = true} := rfl

/-- Second arrival index filtered by gap set `S : Set ℕ`:
`secondFilteredHit S γ = sInf {j : ℕ | firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true}`
(`τ₂ = secondFilteredHit S γ + 1`). -/
noncomputable def secondFilteredHit (S : Set ℕ) (γ : ℕ → Bool) : ℕ :=
  sInf {j : ℕ | firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true}
lemma secondFilteredHit_def (S : Set ℕ) (γ : ℕ → Bool) :
    secondFilteredHit S γ =
      sInf {j : ℕ | firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true} := rfl

/-- `firstHit` is measurable on `ℕ → Bool`. -/
@[fun_prop] theorem measurable_firstHit : Measurable firstHit :=
  measurable_nat_sInf fun i ↦ measurableSet_pi_eq_bool i true

/-- `secondFilteredHit S` is measurable on `ℕ → Bool` for every `S : Set ℕ`. -/
@[fun_prop] theorem measurable_secondFilteredHit (S : Set ℕ) :
    Measurable (secondFilteredHit S) := by
  refine measurable_nat_sInf fun j ↦ ?_
  have hset : {γ : ℕ → Bool | firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true} =
      (firstHit ⁻¹' {a : ℕ | a < j ∧ j - a ∈ S}) ∩ {γ : ℕ → Bool | γ j = true} := by
    ext γ; simp [and_assoc]
  rw [hset]
  exact ((MeasurableSet.of_discrete).preimage measurable_firstHit).inter
    (measurableSet_pi_eq_bool j true)

/-- When some arrival occurs, `γ (firstHit γ) = true`. -/
theorem gamma_firstHit {γ : ℕ → Bool} (h1 : ∃ i : ℕ, γ i = true) : γ (firstHit γ) = true :=
  Nat.sInf_mem (s := {i : ℕ | γ i = true}) h1

/-- Any arrival `γ a = true` satisfies `firstHit γ ≤ a`. -/
theorem firstHit_le {γ : ℕ → Bool} {a : ℕ} (ha : γ a = true) : firstHit γ ≤ a :=
  Nat.sInf_le (s := {i : ℕ | γ i = true}) ha

/-- Strictly prior indices satisfy `γ i = false`. -/
theorem gamma_eq_false_of_lt_firstHit {γ : ℕ → Bool} {i : ℕ} (hi : i < firstHit γ) :
    γ i = false := by
  by_contra htrue; have := firstHit_le (Bool.eq_true_of_not_eq_false htrue); omega

/-- When a filtered second arrival exists, `firstHit γ < secondFilteredHit S γ`. -/
theorem firstHit_lt_secondFilteredHit {S : Set ℕ} {γ : ℕ → Bool}
    (h2 : ∃ j : ℕ, firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true) :
    firstHit γ < secondFilteredHit S γ :=
  (Nat.sInf_mem (s := {j : ℕ | firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true}) h2).1

/-- When a filtered second arrival exists, `secondFilteredHit S γ - firstHit γ ∈ S`. -/
theorem secondFilteredHit_sub_mem {S : Set ℕ} {γ : ℕ → Bool}
    (h2 : ∃ j : ℕ, firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true) :
    secondFilteredHit S γ - firstHit γ ∈ S :=
  (Nat.sInf_mem (s := {j : ℕ | firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true}) h2).2.1

/-- When a filtered second arrival exists, `γ (secondFilteredHit S γ) = true`. -/
theorem gamma_secondFilteredHit {S : Set ℕ} {γ : ℕ → Bool}
    (h2 : ∃ j : ℕ, firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true) :
    γ (secondFilteredHit S γ) = true :=
  (Nat.sInf_mem (s := {j : ℕ | firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true}) h2).2.2

/-- Any filtered arrival `b > firstHit γ` with `b - firstHit γ ∈ S` bounds
`secondFilteredHit S γ`. -/
theorem secondFilteredHit_le {S : Set ℕ} {γ : ℕ → Bool} {b : ℕ}
    (hgt : firstHit γ < b) (hsub : b - firstHit γ ∈ S) (hb : γ b = true) :
    secondFilteredHit S γ ≤ b :=
  Nat.sInf_le (s := {j : ℕ | firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true}) ⟨hgt, hsub, hb⟩

/-- Between `firstHit γ` and `secondFilteredHit S γ`, indices `j` with `j - firstHit γ ∈ S` satisfy
`γ j = false`. -/
theorem gamma_eq_false_of_lt_secondFilteredHit {S : Set ℕ} {γ : ℕ → Bool} {j : ℕ}
    (hgt : firstHit γ < j) (hlt : j < secondFilteredHit S γ) (hsub : j - firstHit γ ∈ S) :
    γ j = false := by
  by_contra htrue; have := secondFilteredHit_le hgt hsub (Bool.eq_true_of_not_eq_false htrue); omega

/-- Key minimality lemma for modular gap sets `S_q = {d | ¬ q ∣ d}`: for any active pair `a < b`
with `γ a = true`, `γ b = true`, and `¬ q ∣ (b - a)`, we have `firstHit γ ≤ a` and
`secondFilteredHit {d | ¬ q ∣ d} γ ≤ b`. -/
theorem firstHit_and_secondFilteredHit_not_dvd_le {q : ℕ} {γ : ℕ → Bool} {a b : ℕ}
    (hab : a < b) (ha : γ a = true) (hb : γ b = true) (hdvd : ¬ q ∣ (b - a)) :
    firstHit γ ≤ a ∧
      (∃ j : ℕ, firstHit γ < j ∧ ¬ q ∣ (j - firstHit γ) ∧ γ j = true) ∧
      secondFilteredHit {d : ℕ | ¬ q ∣ d} γ ≤ b := by
  have h1 : firstHit γ ≤ a := firstHit_le ha
  by_cases ha_not : ¬ q ∣ (a - firstHit γ)
  · have hlt : firstHit γ < a := by
      rcases eq_or_lt_of_le h1 with h_eq | hlt
      · exact absurd (by rw [h_eq, Nat.sub_self]; exact dvd_zero q) ha_not
      · exact hlt
    exact ⟨h1, ⟨a, hlt, ha_not, ha⟩,
      (secondFilteredHit_le (S := {d : ℕ | ¬ q ∣ d}) hlt ha_not ha).trans hab.le⟩
  · push Not at ha_not
    have hb_not : ¬ q ∣ (b - firstHit γ) := fun hbdvd ↦
      hdvd ((show b - a = (b - firstHit γ) - (a - firstHit γ) by omega) ▸ Nat.dvd_sub hbdvd ha_not)
    exact ⟨h1, ⟨b, h1.trans_lt hab, hb_not, hb⟩,
      secondFilteredHit_le (S := {d : ℕ | ¬ q ∣ d}) (h1.trans_lt hab) hb_not hb⟩

private lemma summable_inv_pow_two_mul {r : ℝ} (hr : 1 < r) :
    Summable (fun i : ℕ ↦ (r ^ (2 * (i + 1)))⁻¹) := by
  have hgeom : Summable (fun i : ℕ ↦ (r ^ 2)⁻¹ * ((r ^ 2)⁻¹) ^ i) :=
    (summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by nlinarith))).mul_left _
  exact hgeom.congr fun i ↦ by rw [← pow_succ', inv_pow, ← pow_mul]

/-- Exact geometric tail sum from index `t : ℕ`. -/
theorem tsum_inv_pow_two_mul_from {r : ℝ} (hr : 1 < r) (t : ℕ) :
    (∑' i : ℕ, if t ≤ i then (r ^ (2 * (i + 1)))⁻¹ else 0) =
      (1 - (r ^ 2)⁻¹)⁻¹ * (r ^ (2 * (t + 1)))⁻¹ := by
  have hr2_lt : (r ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hsum : Summable (fun i : ℕ ↦ if t ≤ i then (r ^ (2 * (i + 1)))⁻¹ else 0) :=
    Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
      (fun i ↦ by split_ifs; exacts [le_rfl, by positivity]) (summable_inv_pow_two_mul hr)
  rw [← hsum.sum_add_tsum_nat_add t, Finset.sum_eq_zero (fun i hi ↦ by
    simp [not_le.mpr (Finset.mem_range.mp hi)]), zero_add]
  have hrewrite : (fun k : ℕ ↦ if t ≤ k + t then (r ^ (2 * (k + t + 1)))⁻¹ else 0) =
      fun k ↦ (r ^ (2 * (t + 1)))⁻¹ * ((r ^ 2)⁻¹) ^ k := by
    funext k; simp only [Nat.le_add_left, ↓reduceIte]
    rw [show 2 * (k + t + 1) = 2 * (t + 1) + 2 * k by ring, pow_add, mul_inv, pow_mul, inv_pow,
      pow_mul]
  rw [hrewrite, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr2_lt, mul_comm]

/-- Trace-sum sandwich at `firstHit γ` for `1 < r`. -/
theorem tsum_gamma_inv_pow_bounds {r : ℝ} (hr : 1 < r) {γ : ℕ → Bool}
    (h1 : ∃ i : ℕ, γ i = true) :
    (r ^ (2 * (firstHit γ + 1)))⁻¹ ≤
        (∑' i : ℕ, if γ i then (r ^ (2 * (i + 1)))⁻¹ else 0) ∧
      (∑' i : ℕ, if γ i then (r ^ (2 * (i + 1)))⁻¹ else 0) ≤
        (1 - (r ^ 2)⁻¹)⁻¹ * (r ^ (2 * (firstHit γ + 1)))⁻¹ := by
  have hsum_γ : Summable (fun i : ℕ ↦ if γ i then (r ^ (2 * (i + 1)))⁻¹ else 0) :=
    Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
      (fun i ↦ by split_ifs; exacts [le_rfl, by positivity]) (summable_inv_pow_two_mul hr)
  have hsum_tail : Summable (fun i : ℕ ↦ if firstHit γ ≤ i then (r ^ (2 * (i + 1)))⁻¹ else 0) :=
    Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
      (fun i ↦ by split_ifs; exacts [le_rfl, by positivity]) (summable_inv_pow_two_mul hr)
  refine ⟨by simpa [gamma_firstHit h1] using
    hsum_γ.le_tsum (firstHit γ) fun i _ ↦ by split_ifs <;> positivity, ?_⟩
  rw [← tsum_inv_pow_two_mul_from hr (firstHit γ)]
  refine hsum_γ.tsum_le_tsum (fun i ↦ ?_) hsum_tail
  by_cases hγi : γ i = true
  · simp [hγi, firstHit_le hγi]
  · simp only [hγi, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> positivity

/-- Doubled trace-sum sandwich at `firstHit γ` for `1 < r`. -/
theorem two_mul_tsum_gamma_inv_pow_bounds {r : ℝ} (hr : 1 < r) {γ : ℕ → Bool}
    (h1 : ∃ i : ℕ, γ i = true) :
    2 * (r ^ (2 * (firstHit γ + 1)))⁻¹ ≤
        (∑' i : ℕ, if γ i then 2 * (r ^ (2 * (i + 1)))⁻¹ else 0) ∧
      (∑' i : ℕ, if γ i then 2 * (r ^ (2 * (i + 1)))⁻¹ else 0) ≤
        (2 / (1 - (r ^ 2)⁻¹)) * (r ^ (2 * (firstHit γ + 1)))⁻¹ := by
  obtain ⟨hlo, hhi⟩ := tsum_gamma_inv_pow_bounds hr h1
  have heq : (∑' i : ℕ, if γ i then 2 * (r ^ (2 * (i + 1)))⁻¹ else 0) =
      2 * ∑' i : ℕ, if γ i then (r ^ (2 * (i + 1)))⁻¹ else 0 := by
    rw [← tsum_mul_left]; exact tsum_congr fun i ↦ by split_ifs <;> ring
  rw [heq, div_eq_mul_inv, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hlo (by norm_num), mul_le_mul_of_nonneg_left hhi (by norm_num)⟩

private lemma summable_gamma_pair_inv_pow {r : ℝ} (hr : 1 < r) (S : Set ℕ)
    [DecidablePred (· ∈ S)] (γ : ℕ → Bool) :
    Summable (fun p : ℕ × ℕ ↦
      if p.1 < p.2 ∧ γ p.1 = true ∧ γ p.2 = true ∧ p.2 - p.1 ∈ S then
        (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ else 0) :=
  Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity)
    (fun p ↦ by split_ifs; exacts [le_rfl, by positivity])
    (summable_mul_of_summable_norm (summable_inv_pow_two_mul hr).norm
      (summable_inv_pow_two_mul hr).norm)

/-- Lower bound for the filtered active-pair sum, valid for any `S : Set ℕ`. -/
theorem le_tsum_gamma_filtered_pair_sum {r : ℝ} (hr : 1 < r) (S : Set ℕ)
    [DecidablePred (· ∈ S)] {γ : ℕ → Bool} (h1 : ∃ i : ℕ, γ i = true)
    (h2 : ∃ j : ℕ, firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true) :
    (r ^ (2 * (firstHit γ + 1)))⁻¹ * (r ^ (2 * (secondFilteredHit S γ + 1)))⁻¹ ≤
      ∑' i : ℕ, ∑' j : ℕ,
        if i < j ∧ γ i = true ∧ γ j = true ∧ j - i ∈ S then
          (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ else 0 := by
  have hsum := summable_gamma_pair_inv_pow hr S γ
  have hcond : firstHit γ < secondFilteredHit S γ ∧ γ (firstHit γ) = true ∧
      γ (secondFilteredHit S γ) = true ∧ secondFilteredHit S γ - firstHit γ ∈ S :=
    ⟨firstHit_lt_secondFilteredHit h2, gamma_firstHit h1, gamma_secondFilteredHit h2,
      secondFilteredHit_sub_mem h2⟩
  have hinner_le : (r ^ (2 * (firstHit γ + 1)))⁻¹ * (r ^ (2 * (secondFilteredHit S γ + 1)))⁻¹ ≤
      ∑' j : ℕ, if firstHit γ < j ∧ γ (firstHit γ) = true ∧ γ j = true ∧ j - firstHit γ ∈ S then
        (r ^ (2 * (firstHit γ + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ else 0 := by
    simpa [hcond] using (hsum.prod_factor (firstHit γ)).le_tsum (secondFilteredHit S γ)
      fun j _ ↦ by split_ifs <;> positivity
  exact hinner_le.trans (hsum.prod.le_tsum (firstHit γ)
    fun i _ ↦ tsum_nonneg fun j ↦ by split_ifs <;> positivity)

/-- Upper bound for the modular active-pair sum with `S_q = {d | ¬ q ∣ d}`. -/
theorem tsum_gamma_not_dvd_pair_sum_le {r : ℝ} (hr : 1 < r) (q : ℕ) (γ : ℕ → Bool) :
    (∑' i : ℕ, ∑' j : ℕ,
        if i < j ∧ γ i = true ∧ γ j = true ∧ ¬ q ∣ (j - i) then
          (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ else 0) ≤
      (1 - (r ^ 2)⁻¹)⁻¹ ^ 2 *
        ((r ^ (2 * (firstHit γ + 1)))⁻¹ *
          (r ^ (2 * (secondFilteredHit {d : ℕ | ¬ q ∣ d} γ + 1)))⁻¹) := by
  let S : Set ℕ := {d : ℕ | ¬ q ∣ d}
  have hsum := summable_gamma_pair_inv_pow hr S γ
  have htail_sum : ∀ t : ℕ, Summable (fun i : ℕ ↦ if t ≤ i then (r ^ (2 * (i + 1)))⁻¹ else 0) :=
    fun t ↦ Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
      (fun i ↦ by split_ifs; exacts [le_rfl, by positivity]) (summable_inv_pow_two_mul hr)
  have hrow_le : ∀ i : ℕ,
      (∑' j : ℕ, if i < j ∧ γ i = true ∧ γ j = true ∧ j - i ∈ S then
        (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ else 0) ≤
      (if firstHit γ ≤ i then (r ^ (2 * (i + 1)))⁻¹ else 0) *
        ∑' j : ℕ, if secondFilteredHit S γ ≤ j then (r ^ (2 * (j + 1)))⁻¹ else 0 := fun i ↦ by
    rw [← tsum_mul_left]
    refine (hsum.prod_factor i).tsum_le_tsum (fun j ↦ ?_)
      ((htail_sum (secondFilteredHit S γ)).mul_left _)
    by_cases hcond : i < j ∧ γ i = true ∧ γ j = true ∧ j - i ∈ S
    · obtain ⟨hij, hγi, hγj, hndvd⟩ := hcond
      obtain ⟨h1, _, h2⟩ := firstHit_and_secondFilteredHit_not_dvd_le hij hγi hγj hndvd
      have h2' : secondFilteredHit S γ ≤ j := h2
      simp [hij, hγi, hγj, hndvd, h1, h2']
    · simp only [hcond, ↓reduceIte]; split_ifs <;> positivity
  have houter_le : (∑' i : ℕ, ∑' j : ℕ,
      if i < j ∧ γ i = true ∧ γ j = true ∧ j - i ∈ S then
        (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ else 0) ≤
      (∑' i : ℕ, if firstHit γ ≤ i then (r ^ (2 * (i + 1)))⁻¹ else 0) *
        ∑' j : ℕ, if secondFilteredHit S γ ≤ j then (r ^ (2 * (j + 1)))⁻¹ else 0 := by
    rw [← tsum_mul_right]
    exact hsum.prod.tsum_le_tsum hrow_le ((htail_sum (firstHit γ)).mul_right _)
  refine houter_le.trans_eq ?_
  rw [tsum_inv_pow_two_mul_from hr (firstHit γ),
    tsum_inv_pow_two_mul_from hr (secondFilteredHit S γ)]
  ring

/-- For `p ∈ (0, 1]` and an infinite `S ⊆ ℕ` with `0 ∉ S`, both `firstHit` and
`secondFilteredHit S` are finite almost surely. -/
theorem ae_exists_secondFilteredHit {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) {S : Set ℕ}
    (h0 : 0 ∉ S) (hSinf : S.Infinite) :
    ∀ᵐ γ ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))),
      (∃ i : ℕ, γ i = true) ∧
        (∃ j : ℕ, firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true) := by
  let e : ℕ ↪ S := hSinf.natEmbedding
  have hae_shift : ∀ a : ℕ,
      ∀ᵐ γ ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))),
        ∃ j : ℕ, a < j ∧ j - a ∈ S ∧ γ j = true := fun a ↦ by
    have hinj : Function.Injective (fun k : ℕ ↦ a + (e k).1) := fun _ _ h ↦
      e.injective (Subtype.ext (Nat.add_left_cancel h))
    have hiid := (isIIDSample_eval_bernoulliBoolMeasure ⟨hp.1.le, hp.2⟩).comp_injective hinj
    have hhit := hiid.ae_exists_mem_of_measure_ne_zero (measurableSet_singleton true)
      (by simp [hp.1])
    filter_upwards [hhit] with γ ⟨k, hk⟩
    have he_pos : 0 < (e k).1 := Nat.pos_of_ne_zero fun hz ↦ h0 (hz ▸ (e k).2)
    exact ⟨a + (e k).1, by omega, by simp [(e k).2], hk⟩
  filter_upwards [ae_exists_true_bernoulliBoolMeasure hp, ae_all_iff.mpr hae_shift] with γ h1 hall
  exact ⟨h1, hall (firstHit γ)⟩

/-- Two-stage cylinder event where `firstHit γ = a` and `secondFilteredHit S γ = a + d.1`. -/
def twoStageCylinder (S : Set ℕ) (a : ℕ) (d : S) : Set (ℕ → Bool) :=
  {γ : ℕ → Bool | (∀ i < a, γ i = false) ∧ γ a = true ∧
    (∀ l < d.1, l ∈ S → γ (a + l) = false) ∧ γ (a + d.1) = true}

lemma twoStageCylinder_def (S : Set ℕ) (a : ℕ) (d : S) :
    twoStageCylinder S a d =
      {γ : ℕ → Bool | (∀ i < a, γ i = false) ∧ γ a = true ∧
        (∀ l < d.1, l ∈ S → γ (a + l) = false) ∧ γ (a + d.1) = true} := rfl

@[simp, grind =] lemma mem_twoStageCylinder_iff (S : Set ℕ) (a : ℕ) (d : S) (γ : ℕ → Bool) :
    γ ∈ twoStageCylinder S a d ↔
      (∀ i < a, γ i = false) ∧ γ a = true ∧
        (∀ l < d.1, l ∈ S → γ (a + l) = false) ∧ γ (a + d.1) = true := Iff.rfl

/-- Every sequence in `twoStageCylinder S a d` satisfies `firstHit γ = a`. -/
theorem firstHit_eq_of_mem_twoStageCylinder {S : Set ℕ} {a : ℕ} {d : S} {γ : ℕ → Bool}
    (hγ : γ ∈ twoStageCylinder S a d) : firstHit γ = a := by
  obtain ⟨hpre, ha, _, _⟩ := (mem_twoStageCylinder_iff S a d γ).mp hγ
  refine le_antisymm (firstHit_le ha) (le_csInf ⟨a, ha⟩ fun i hi ↦ ?_)
  by_contra hlt; have hfl := hpre i (by omega); simp_all

/-- Every sequence in `twoStageCylinder S a d` (with `0 ∉ S`) satisfies
`secondFilteredHit S γ = a + d.1`. -/
theorem secondFilteredHit_eq_of_mem_twoStageCylinder {S : Set ℕ} (h0 : 0 ∉ S) {a : ℕ} {d : S}
    {γ : ℕ → Bool} (hγ : γ ∈ twoStageCylinder S a d) : secondFilteredHit S γ = a + d.1 := by
  have hfh : firstHit γ = a := firstHit_eq_of_mem_twoStageCylinder hγ
  obtain ⟨_, _, hmid, hd⟩ := (mem_twoStageCylinder_iff S a d γ).mp hγ
  have hd_pos : 0 < d.1 := Nat.pos_of_ne_zero fun hz ↦ h0 (hz ▸ d.2)
  have hmem : a + d.1 ∈ {j : ℕ | firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true} := by
    rw [hfh]; exact ⟨by omega, by simp [d.2], hd⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun j hj ↦ ?_)
  rw [hfh] at hj; have hlt_a : a < j := hj.1; by_contra hlt
  have hfl := hmid (j - a) (by omega) hj.2.1
  have hj_eq : a + (j - a) = j := by omega
  have htrue : γ j = true := hj.2.2; simp_all

/-- Any sequence admitting `firstHit` and `secondFilteredHit S` lies in its `twoStageCylinder`. -/
theorem mem_twoStageCylinder_of_exists {S : Set ℕ} (h0 : 0 ∉ S) {γ : ℕ → Bool}
    (h1 : ∃ i : ℕ, γ i = true)
    (h2 : ∃ j : ℕ, firstHit γ < j ∧ j - firstHit γ ∈ S ∧ γ j = true) :
    γ ∈ twoStageCylinder S (firstHit γ) ⟨secondFilteredHit S γ - firstHit γ,
      secondFilteredHit_sub_mem h2⟩ := by
  have hlt : firstHit γ < secondFilteredHit S γ := firstHit_lt_secondFilteredHit h2
  rw [mem_twoStageCylinder_iff]
  refine ⟨fun i hi ↦ gamma_eq_false_of_lt_firstHit hi, gamma_firstHit h1, fun l hl hlS ↦ ?_, ?_⟩
  · have hl_pos : 0 < l := Nat.pos_of_ne_zero fun hz ↦ h0 (hz ▸ hlS)
    dsimp at hl
    exact gamma_eq_false_of_lt_secondFilteredHit (S := S)
      (Nat.lt_add_of_pos_right hl_pos) (by omega) (by simpa using hlS)
  · simpa [Nat.add_sub_of_le hlt.le] using gamma_secondFilteredHit h2

/-- Distinct pairs `(a, d)` yield disjoint `twoStageCylinder S a d` events when `0 ∉ S`. -/
theorem pairwise_disjoint_twoStageCylinder {S : Set ℕ} (h0 : 0 ∉ S) :
    Pairwise fun p₁ p₂ : ℕ × S ↦
      Disjoint (twoStageCylinder S p₁.1 p₁.2) (twoStageCylinder S p₂.1 p₂.2) := by
  intro p₁ p₂ hne
  obtain ⟨a₁, d₁⟩ := p₁
  obtain ⟨a₂, d₂⟩ := p₂
  refine Set.disjoint_left.mpr fun γ h1 h2 ↦ hne ?_
  dsimp only at h1 h2
  have ha : a₁ = a₂ :=
    (firstHit_eq_of_mem_twoStageCylinder h1).symm.trans (firstHit_eq_of_mem_twoStageCylinder h2)
  have hd : a₁ + d₁.1 = a₂ + d₂.1 :=
    (secondFilteredHit_eq_of_mem_twoStageCylinder h0 h1).symm.trans
      (secondFilteredHit_eq_of_mem_twoStageCylinder h0 h2)
  have hd_eq : d₁ = d₂ := Subtype.ext (by omega)
  exact Prod.ext ha hd_eq

/-- `twoStageCylinder S a d` is measurable. -/
theorem measurableSet_twoStageCylinder (S : Set ℕ) (a : ℕ) (d : S) :
    MeasurableSet (twoStageCylinder S a d) := by
  classical
  have heq : twoStageCylinder S a d =
      (⋂ i ∈ Finset.range a, {γ : ℕ → Bool | γ i = false}) ∩ {γ : ℕ → Bool | γ a = true} ∩
        (⋂ l ∈ (Finset.range d.1).filter (· ∈ S), {γ : ℕ → Bool | γ (a + l) = false}) ∩
        {γ : ℕ → Bool | γ (a + d.1) = true} := by
    ext γ; simp [Finset.mem_range, Finset.mem_filter, and_assoc]
  rw [heq]
  exact (((Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_pi_eq_bool i false).inter
    (measurableSet_pi_eq_bool a true)).inter
    (Finset.measurableSet_biInter _ fun l _ ↦ measurableSet_pi_eq_bool (a + l) false)).inter
    (measurableSet_pi_eq_bool (a + d.1) true)

/-- Exact `Bernoulli(p)` infinite-product probability of `twoStageCylinder S a d`. -/
theorem measure_twoStageCylinder {S : Set ℕ} [DecidablePred (· ∈ S)] (h0 : 0 ∉ S) (a : ℕ)
    (d : S) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p)) (twoStageCylinder S a d) =
      ENNReal.ofReal
        ((p * (1 - p) ^ a) * (p * (1 - p) ^ ((Finset.range d.1).filter (· ∈ S)).card)) := by
  have hd_pos : 0 < d.1 := Nat.pos_of_ne_zero fun hz ↦ h0 (hz ▸ d.2)
  let I_false : Finset ℕ :=
    Finset.range a ∪ ((Finset.range d.1).filter (· ∈ S)).image (fun l ↦ a + l)
  let I_true : Finset ℕ := {a, a + d.1}
  have hdisj_f : Disjoint (Finset.range a)
      (((Finset.range d.1).filter (· ∈ S)).image (fun l ↦ a + l)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx2; rw [Finset.mem_range] at hx1; omega
  have hdisj : Disjoint I_true I_false := Finset.disjoint_left.mpr fun x hxT hxF ↦ by
    simp only [I_true, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases Finset.mem_union.mp hxF with hx1 | hx2
    · rw [Finset.mem_range] at hx1; rcases hxT with rfl | rfl <;> omega
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx2
      rw [Finset.mem_filter, Finset.mem_range] at hl
      have hl_pos : 0 < l := Nat.pos_of_ne_zero fun hz ↦ h0 (hz ▸ hl.2)
      rcases hxT with h1 | h2 <;> omega
  have heq : twoStageCylinder S a d =
      (⋂ i ∈ I_true, {γ : ℕ → Bool | γ i = true}) ∩
        (⋂ i ∈ I_false, {γ : ℕ → Bool | γ i = false}) := by
    ext γ
    simp only [mem_twoStageCylinder_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hpre, ha, hmid, hd⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
      fun ⟨hT, hF⟩ ↦ ⟨fun i hi ↦ ?_, ?_, fun l hl hlS ↦ ?_, ?_⟩⟩
    · simp only [I_true, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    · rcases Finset.mem_union.mp hi with hx1 | hx2
      · exact hpre i (Finset.mem_range.mp hx1)
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx2
        rw [Finset.mem_filter, Finset.mem_range] at hl; exact hmid l hl.1 hl.2
    · exact hF i (Finset.mem_union_left _ (Finset.mem_range.mpr hi))
    · exact hT a (by simp [I_true])
    · exact hF (a + l) (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, hlS⟩)))
    · exact hT (a + d.1) (by simp [I_true])
  rw [heq, measure_biInter_bool_cylinders hp hdisj, Finset.card_pair (by omega),
    Finset.card_union_of_disjoint hdisj_f, Finset.card_range,
    Finset.card_image_of_injective _ (add_right_injective a)]
  congr 1; rw [pow_two, pow_add]; ring

/-- Exact Lebesgue integral of `w ^ (firstHit γ + 1)` under `Bernoulli(p)^⊗ℕ`. -/
theorem lintegral_pow_firstHit {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) {w : ℝ} (hw : 0 ≤ w) :
    ∫⁻ γ : ℕ → Bool, ENNReal.ofReal (w ^ (firstHit γ + 1))
        ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) =
      ENNReal.ofReal (p * w) * (1 - ENNReal.ofReal ((1 - p) * w))⁻¹ := by
  let C : ℕ → Set (ℕ → Bool) := fun a ↦ {γ : ℕ → Bool | (∀ i < a, γ i = false) ∧ γ a = true}
  have hC_meas : ∀ a : ℕ, MeasurableSet (C a) := fun a ↦ by
    have heq : C a = (⋂ i ∈ Finset.range a, {γ : ℕ → Bool | γ i = false}) ∩
        {γ : ℕ → Bool | γ a = true} := by ext γ; simp [C, Finset.mem_range]
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_pi_eq_bool i false).inter
      (measurableSet_pi_eq_bool a true)
  have hC_fh : ∀ a : ℕ, ∀ γ ∈ C a, firstHit γ = a := fun a γ hγ ↦ by
    refine le_antisymm (firstHit_le hγ.2) (le_csInf ⟨a, hγ.2⟩ fun i hi ↦ ?_)
    by_contra hlt; have hfl := hγ.1 i (by omega); simp_all
  have hC_disj : Pairwise fun a₁ a₂ ↦ Disjoint (C a₁) (C a₂) := fun a₁ a₂ hne ↦
    Set.disjoint_left.mpr fun γ h1 h2 ↦ hne ((hC_fh a₁ γ h1).symm.trans (hC_fh a₂ γ h2))
  have hU_ae : ∀ᵐ γ ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))),
      γ ∈ ⋃ a : ℕ, C a := by
    filter_upwards [ae_exists_true_bernoulliBoolMeasure hp] with γ h1
    exact Set.mem_iUnion.mpr ⟨firstHit γ, fun _ hi ↦ gamma_eq_false_of_lt_firstHit hi,
      gamma_firstHit h1⟩
  have hC_prob : ∀ a : ℕ, Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p)) (C a) =
      ENNReal.ofReal (p * (1 - p) ^ a) := fun a ↦ by
    have heq : C a = (⋂ i ∈ ({a} : Finset ℕ), {γ : ℕ → Bool | γ i = true}) ∩
        (⋂ i ∈ Finset.range a, {γ : ℕ → Bool | γ i = false}) := by
      ext γ; simp [C, Finset.mem_range, and_comm]
    rw [heq, measure_biInter_bool_cylinders ⟨hp.1.le, hp.2⟩
      (Finset.disjoint_singleton_left.mpr (by simp)),
      Finset.card_singleton, pow_one, Finset.card_range]
  rw [lintegral_eq_tsum_of_partition hC_meas hC_disj hU_ae
    (fun γ ↦ ENNReal.ofReal (w ^ (firstHit γ + 1))) (fun a ↦ ENNReal.ofReal (w ^ (a + 1)))
    (fun a γ hγ ↦ congrArg (fun k ↦ ENNReal.ofReal (w ^ (k + 1))) (hC_fh a γ hγ))]
  have hterm : ∀ a : ℕ, ENNReal.ofReal (w ^ (a + 1)) *
      Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p)) (C a) =
      ENNReal.ofReal (p * w) * ENNReal.ofReal ((1 - p) * w) ^ a := fun a ↦ by
    rw [hC_prob a, ← ENNReal.ofReal_mul (pow_nonneg hw _),
      ← ENNReal.ofReal_pow (mul_nonneg (sub_nonneg.mpr hp.2) hw),
      ← ENNReal.ofReal_mul (mul_nonneg hp.1.le hw)]
    congr 1; rw [pow_succ, mul_pow]; ring
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- Integrability of `w ^ (firstHit γ + 1)` iff `(1 - p) * w < 1` (for `0 < w`, `p ∈ (0, 1]`). -/
theorem integrable_pow_firstHit_iff {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) {w : ℝ} (hw : 0 < w) :
    Integrable (fun γ : ℕ → Bool ↦ w ^ (firstHit γ + 1))
        (Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) ↔
      (1 - p) * w < 1 := by
  let μ := Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))
  have hmeas : Measurable (fun γ : ℕ → Bool ↦ w ^ (firstHit γ + 1)) :=
    measurable_from_top.comp (measurable_firstHit.add_const 1)
  have hnn : 0 ≤ᵐ[μ] fun γ : ℕ → Bool ↦ w ^ (firstHit γ + 1) :=
    ae_of_all μ fun γ ↦ pow_nonneg hw.le _
  have hint : Integrable (fun γ : ℕ → Bool ↦ w ^ (firstHit γ + 1)) μ ↔
      ∫⁻ γ, ENNReal.ofReal (w ^ (firstHit γ + 1)) ∂μ < ⊤ :=
    ⟨fun h ↦ (hasFiniteIntegral_iff_ofReal hnn).mp h.hasFiniteIntegral,
      fun h ↦ ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr h⟩⟩
  rw [hint, lintegral_pow_firstHit hp hw.le]
  exact ofReal_mul_one_sub_inv_lt_top_iff (mul_pos hp.1 hw)

/-- Exact `lintegral` factorization for `w ^ (secondFilteredHit S γ + 1)` under
`Bernoulli(p)^⊗ℕ`. -/
theorem lintegral_pow_secondFilteredHit {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) {S : Set ℕ}
    [DecidablePred (· ∈ S)] (h0 : 0 ∉ S) (hSinf : S.Infinite) {w : ℝ} (hw : 0 ≤ w) :
    ∫⁻ γ : ℕ → Bool, ENNReal.ofReal (w ^ (secondFilteredHit S γ + 1))
        ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) =
      (∑' a : ℕ, ENNReal.ofReal (p * (1 - p) ^ a * w ^ (a + 1))) *
        (∑' d : S, ENNReal.ofReal
          (p * (1 - p) ^ ((Finset.range d.1).filter (· ∈ S)).card * w ^ d.1)) := by
  have hU_ae : ∀ᵐ γ ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))),
      γ ∈ ⋃ q : ℕ × S, twoStageCylinder S q.1 q.2 := by
    filter_upwards [ae_exists_secondFilteredHit hp h0 hSinf] with γ ⟨h1, h2⟩
    exact Set.mem_iUnion.mpr
      ⟨(firstHit γ, ⟨secondFilteredHit S γ - firstHit γ, secondFilteredHit_sub_mem h2⟩),
        mem_twoStageCylinder_of_exists h0 h1 h2⟩
  rw [lintegral_eq_tsum_of_partition (fun q : ℕ × S ↦ measurableSet_twoStageCylinder S q.1 q.2)
    (pairwise_disjoint_twoStageCylinder h0) hU_ae
    (fun γ ↦ ENNReal.ofReal (w ^ (secondFilteredHit S γ + 1)))
    (fun q : ℕ × S ↦ ENNReal.ofReal (w ^ (q.1 + 1 + q.2.1)))
    (fun ⟨a, d⟩ γ hγ ↦ congrArg (fun k ↦ ENNReal.ofReal (w ^ k))
      (by rw [secondFilteredHit_eq_of_mem_twoStageCylinder h0 hγ, add_right_comm]))]
  have hterm : ∀ q : ℕ × S, ENNReal.ofReal (w ^ (q.1 + 1 + q.2.1)) *
      Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))
        (twoStageCylinder S q.1 q.2) =
      ENNReal.ofReal (p * (1 - p) ^ q.1 * w ^ (q.1 + 1)) *
        ENNReal.ofReal (p * (1 - p) ^ ((Finset.range q.2.1).filter (· ∈ S)).card * w ^ q.2.1) :=
    fun ⟨a, d⟩ ↦ by
      rw [measure_twoStageCylinder h0 a d ⟨hp.1.le, hp.2⟩, ← ENNReal.ofReal_mul (pow_nonneg hw _),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hp.1.le (pow_nonneg (sub_nonneg.mpr hp.2) _))
          (pow_nonneg hw _))]
      congr 1; rw [pow_add]; ring
  simp_rw [hterm]
  rw [tsum_prod' (f := fun q : ℕ × S ↦ ENNReal.ofReal (p * (1 - p) ^ q.1 * w ^ (q.1 + 1)) *
    ENNReal.ofReal (p * (1 - p) ^ ((Finset.range q.2.1).filter (· ∈ S)).card * w ^ q.2.1))]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- Finiteness of `∫⁻ γ, ENNReal.ofReal (w ^ (secondFilteredHit S γ + 1))` iff
`(1 - p) * w < 1` and the filtered gap series is summable. -/
theorem lintegral_pow_secondFilteredHit_lt_top_iff {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    {S : Set ℕ} [DecidablePred (· ∈ S)] (h0 : 0 ∉ S) (hSinf : S.Infinite)
    {w : ℝ} (hw : 0 < w) :
    (∫⁻ γ : ℕ → Bool, ENNReal.ofReal (w ^ (secondFilteredHit S γ + 1))
        ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) < ⊤) ↔
      (1 - p) * w < 1 ∧
        Summable (fun d : S ↦
          p * (1 - p) ^ ((Finset.range d.1).filter (· ∈ S)).card * w ^ d.1) := by
  rw [lintegral_pow_secondFilteredHit hp h0 hSinf hw.le]
  let A : ℝ≥0∞ := ∑' a : ℕ, ENNReal.ofReal (p * (1 - p) ^ a * w ^ (a + 1))
  let B : ℝ≥0∞ := ∑' d : S, ENNReal.ofReal
    (p * (1 - p) ^ ((Finset.range d.1).filter (· ∈ S)).card * w ^ d.1)
  have hA_eq : A = ENNReal.ofReal (p * w) * (1 - ENNReal.ofReal ((1 - p) * w))⁻¹ := by
    have hterm : ∀ a : ℕ, ENNReal.ofReal (p * (1 - p) ^ a * w ^ (a + 1)) =
        ENNReal.ofReal (p * w) * ENNReal.ofReal ((1 - p) * w) ^ a := fun a ↦ by
      rw [← ENNReal.ofReal_pow (mul_nonneg (sub_nonneg.mpr hp.2) hw.le),
        ← ENNReal.ofReal_mul (mul_nonneg hp.1.le hw.le)]
      congr 1; rw [pow_succ, mul_pow]; ring
    simp only [A, hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hA_pos : 0 < A := (ENNReal.ofReal_pos.mpr (mul_pos hp.1 hw)).trans_le
    (by simpa using le_tsum (fun a : ℕ ↦ ENNReal.ofReal (p * (1 - p) ^ a * w ^ (a + 1))) 0)
  have hB_pos : 0 < B := by
    let d₀ : S := ⟨sInf S, Nat.sInf_mem hSinf.nonempty⟩
    have hemp : (Finset.range d₀.1).filter (· ∈ S) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun l hl hlS ↦ by
        have hlt : l < sInf S := Finset.mem_range.mp hl
        have hle := Nat.sInf_le hlS; omega
    have hterm_pos : 0 < ENNReal.ofReal
        (p * (1 - p) ^ ((Finset.range d₀.1).filter (· ∈ S)).card * w ^ d₀.1) := by
      rw [hemp, Finset.card_empty, pow_zero, mul_one]
      exact ENNReal.ofReal_pos.mpr (mul_pos hp.1 (pow_pos hw _))
    exact hterm_pos.trans_le (le_tsum (fun d : S ↦ ENNReal.ofReal
      (p * (1 - p) ^ ((Finset.range d.1).filter (· ∈ S)).card * w ^ d.1)) d₀)
  have hA_lt : A < ⊤ ↔ (1 - p) * w < 1 :=
    hA_eq ▸ ofReal_mul_one_sub_inv_lt_top_iff (mul_pos hp.1 hw)
  have hB_lt : B < ⊤ ↔ Summable (fun d : S ↦
      p * (1 - p) ^ ((Finset.range d.1).filter (· ∈ S)).card * w ^ d.1) :=
    tsum_ofReal_lt_top_iff_summable fun d ↦
      mul_nonneg (mul_nonneg hp.1.le (pow_nonneg (sub_nonneg.mpr hp.2) _)) (pow_nonneg hw.le _)
  rw [← hA_lt, ← hB_lt, ENNReal.mul_lt_top_iff]
  refine ⟨?_, fun ⟨hA, hB⟩ ↦ Or.inl ⟨hA, hB⟩⟩
  rintro (⟨hA, hB⟩ | hA0 | hB0)
  · exact ⟨hA, hB⟩
  · exact absurd hA0 hA_pos.ne'
  · exact absurd hB0 hB_pos.ne'

/-- Integrability of `w ^ (secondFilteredHit S γ + 1)` iff `(1 - p) * w < 1` and the filtered gap
series is summable. -/
theorem integrable_pow_secondFilteredHit_iff {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    {S : Set ℕ} [DecidablePred (· ∈ S)] (h0 : 0 ∉ S) (hSinf : S.Infinite)
    {w : ℝ} (hw : 0 < w) :
    Integrable (fun γ : ℕ → Bool ↦ w ^ (secondFilteredHit S γ + 1))
        (Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) ↔
      (1 - p) * w < 1 ∧
        Summable (fun d : S ↦
          p * (1 - p) ^ ((Finset.range d.1).filter (· ∈ S)).card * w ^ d.1) := by
  let μ := Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))
  have hmeas : Measurable (fun γ : ℕ → Bool ↦ w ^ (secondFilteredHit S γ + 1)) :=
    measurable_from_top.comp ((measurable_secondFilteredHit S).add_const 1)
  have hnn : 0 ≤ᵐ[μ] fun γ : ℕ → Bool ↦ w ^ (secondFilteredHit S γ + 1) :=
    ae_of_all μ fun γ ↦ pow_nonneg hw.le _
  have hint_iff : Integrable (fun γ : ℕ → Bool ↦ w ^ (secondFilteredHit S γ + 1)) μ ↔
      ∫⁻ γ, ENNReal.ofReal (w ^ (secondFilteredHit S γ + 1)) ∂μ < ⊤ :=
    ⟨fun h ↦ (hasFiniteIntegral_iff_ofReal hnn).mp h.hasFiniteIntegral,
      fun h ↦ ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr h⟩⟩
  exact hint_iff.trans (lintegral_pow_secondFilteredHit_lt_top_iff hp h0 hSinf hw)

end TwoStageFilteredStopping

end Papers.arxiv_1005_2442
