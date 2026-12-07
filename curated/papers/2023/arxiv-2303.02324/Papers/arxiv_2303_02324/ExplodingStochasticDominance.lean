module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Brucks, Taposh Banerjee, Rahul Mishra,
   "Modeling and Quickest Detection of a Rapidly Approaching Object", arXiv:2303.02324 (v1),
   https://arxiv.org/abs/2303.02324v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Papers.arxiv_2303_02324.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Stochastic Dominance and Simplified Deviation Conditions (Sections 2.1, 5.1, 5.3)

Formalization of Sections 2.1, 5.1, and 5.3 of Brucks, Banerjee, and Mishra (`arXiv:2303.02324v1`):

- **Section 2.1** (`\eqref{eq:161}`): `mlrDominates_implies_tail_le` and
  `mlrDominates_implies_isStochasticallyDominated` (`MLR` implies first-order stochastic dominance).
- **Observation-filtration block independence & shift-invariance**:
  `indepFun_obsFiltration_block`, `measurable_of_obsFiltration`,
  `condEssSup_indicator_le_of_iIndepFun`, `map_block_eq_pi`, `prob_block_eq_shift`.
- **Theorem 5.1**: `thm_simplecondLB`, reducing `\eqref{eq:Znnu_LB}`
  to almost-sure convergence under `P_nu 1`.
- **Lemma 5.3**: `lem_stocdom` and `lem_stocdom_continuous`, establishing
  multivariate first-order stochastic dominance along time shifts of an exploding process.
- **Theorem 5.4**: `thm_simplecondUB`, reducing `\eqref{eq:Znnu_UB}`
  to almost-sure convergence under `P_nu 1`.

## Main declarations

- `Papers.arxiv_2303_02324.mlrDominates_implies_tail_le`
- `Papers.arxiv_2303_02324.mlrDominates_implies_isStochasticallyDominated`
- `Papers.arxiv_2303_02324.indepFun_obsFiltration_block`
- `Papers.arxiv_2303_02324.measurable_of_obsFiltration`
- `Papers.arxiv_2303_02324.map_block_eq_pi`
- `Papers.arxiv_2303_02324.thm_simplecondLB`
- `Papers.arxiv_2303_02324.lem_stocdom`
- `Papers.arxiv_2303_02324.lem_stocdom_continuous`
- `Papers.arxiv_2303_02324.thm_simplecondUB`

## Source correspondence

- `SQA_exploding_qcd.tex` Section 2.1 (lines 159–162): Eq. `\eqref{eq:161}`.
- `SQA_exploding_qcd.tex` Section 5.1 (lines 360–401): Theorem 5.1.
- `SQA_exploding_qcd.tex` Section 5.3 (lines 464–526): Lemma 5.3 and
  Theorem 5.4.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_02324

/-! ### 1. MLR Dominance Implies First-Order Stochastic Dominance (Section 2.1) -/

section MLRToStochasticDominance

/-- Under `MLRDominates μ f h`, `∫ t in Set.Ioi x, f t ∂μ ≤ ∫ t in Set.Ioi x, h t ∂μ`
(Section 2.1, Eq. 161). -/
theorem mlrDominates_implies_tail_le {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) (x : ℝ) :
    ∫ t in Set.Ioi x, f t ∂μ ≤ ∫ t in Set.Ioi x, h t ∂μ := by
  have hf_int : Integrable f μ := hmlr.integrable_left
  have hh_int : Integrable h μ := hmlr.integrable_right
  have hmul : ∀ {s t : ℝ}, s ≤ t → h s * f t ≤ h t * f s := fun hst ↦ hmlr.mul_le_mul hst
  obtain ⟨_, _, _, _, hf_one, hh_one, _⟩ := mlrDominates_iff.mp hmlr
  have hinner : ∀ t ∈ Set.Ioi x,
      (∫ s in Set.Iic x, h s ∂μ) * f t ≤ (∫ s in Set.Iic x, f s ∂μ) * h t := fun t ht ↦ by
    rw [← integral_mul_const, ← integral_mul_const]
    exact setIntegral_mono_on (hh_int.integrableOn.mul_const _) (hf_int.integrableOn.mul_const _)
      measurableSet_Iic fun s hs ↦ (hmul (hs.trans (le_of_lt ht))).trans_eq (mul_comm _ _)
  have hcross : (∫ s in Set.Iic x, h s ∂μ) * (∫ t in Set.Ioi x, f t ∂μ) ≤
      (∫ s in Set.Iic x, f s ∂μ) * (∫ t in Set.Ioi x, h t ∂μ) := by
    have houter := setIntegral_mono_on (hf_int.integrableOn.const_mul _)
      (hh_int.integrableOn.const_mul _) measurableSet_Ioi hinner
    rwa [integral_const_mul, integral_const_mul] at houter
  have hsplit_f : (∫ s in Set.Iic x, f s ∂μ) + (∫ t in Set.Ioi x, f t ∂μ) = 1 := by
    rw [← Set.compl_Iic, integral_add_compl measurableSet_Iic hf_int, hf_one]
  have hsplit_h : (∫ s in Set.Iic x, h s ∂μ) + (∫ t in Set.Ioi x, h t ∂μ) = 1 := by
    rw [← Set.compl_Iic, integral_add_compl measurableSet_Iic hh_int, hh_one]
  have hAf : ∫ s in Set.Iic x, f s ∂μ = 1 - ∫ t in Set.Ioi x, f t ∂μ := by linarith
  have hAh : ∫ s in Set.Iic x, h s ∂μ = 1 - ∫ t in Set.Ioi x, h t ∂μ := by linarith
  rw [hAf, hAh] at hcross; linarith

/-- Under `MLRDominates μ f h`, `μ.withDensity (ofReal ∘ f)` is stochastically dominated by
`μ.withDensity (ofReal ∘ h)`. -/
theorem mlrDominates_implies_isStochasticallyDominated {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) :
    IsStochasticallyDominated
      (μ.withDensity (fun t ↦ ENNReal.ofReal (f t)))
      (μ.withDensity (fun t ↦ ENNReal.ofReal (h t))) := by
  have hf_int : Integrable f μ := hmlr.integrable_left
  have hh_int : Integrable h μ := hmlr.integrable_right
  have htail := mlrDominates_implies_tail_le hmlr
  have hP_prob : IsProbabilityMeasure (μ.withDensity fun t ↦ ENNReal.ofReal (f t)) :=
    hmlr.isProbabilityMeasure_left
  have hQ_prob : IsProbabilityMeasure (μ.withDensity fun t ↦ ENNReal.ofReal (h t)) :=
    hmlr.isProbabilityMeasure_right
  obtain ⟨_, _, hf_pos, hh_nn, hf_one, hh_one, _⟩ := mlrDominates_iff.mp hmlr
  let P := μ.withDensity (fun t ↦ ENNReal.ofReal (f t))
  let Q := μ.withDensity (fun t ↦ ENNReal.ofReal (h t))
  refine (isStochasticallyDominated_iff_cdf_le P Q).2 fun x ↦ ?_
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
  have hP_Iic : P (Set.Iic x) = ENNReal.ofReal (∫ t in Set.Iic x, f t ∂μ) := by
    rw [withDensity_apply _ measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal
      hf_int.integrableOn (Eventually.of_forall fun t ↦ (hf_pos t).le)]
  have hQ_Iic : Q (Set.Iic x) = ENNReal.ofReal (∫ t in Set.Iic x, h t ∂μ) := by
    rw [withDensity_apply _ measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal
      hh_int.integrableOn (Eventually.of_forall hh_nn)]
  have hsplit_f : (∫ t in Set.Iic x, f t ∂μ) + (∫ t in Set.Ioi x, f t ∂μ) = 1 := by
    rw [← Set.compl_Iic, integral_add_compl measurableSet_Iic hf_int, hf_one]
  have hsplit_h : (∫ t in Set.Iic x, h t ∂μ) + (∫ t in Set.Ioi x, h t ∂μ) = 1 := by
    rw [← Set.compl_Iic, integral_add_compl measurableSet_Iic hh_int, hh_one]
  have htx := htail x
  rw [hP_Iic, hQ_Iic, ENNReal.toReal_ofReal (integral_nonneg hh_nn),
    ENNReal.toReal_ofReal (integral_nonneg fun t ↦ (hf_pos t).le)]; linarith

end MLRToStochasticDominance

/-! ### 2. Independence, Shift Invariance, and Tail Convergence Helpers -/

section Helpers

private lemma sum_Icc_eq_sum_range (a t : ℕ) (u : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc a (a + t), u (i - a) = ∑ k ∈ Finset.range (t + 1), u k := by
  refine (Finset.sum_bij (fun k _ ↦ a + k)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _,
      Nat.add_le_add_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _⟩)
    (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
    (fun i hi ↦ ⟨i - a, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
      Nat.add_sub_of_le (Finset.mem_Icc.mp hi).1⟩)
    (fun _ _ ↦ by rw [Nat.add_sub_cancel_left])).symm

/-- Disjointness of prefix observations `X_1, ..., X_m` from a future block `X_a, ..., X_{a+L-1}`
for `m < a` under joint independence. -/
theorem indepFun_obsFiltration_block {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX_meas : ∀ n ≥ 1, Measurable (X n))
    (hX_indep : iIndepFun (fun k : ℕ ↦ X (k + 1)) P) {m a L : ℕ} (hma : m < a) :
    IndepFun (fun ω (i : Finset.range m) ↦ X (i.1 + 1) ω)
      (fun ω (j : Fin L) ↦ X (a + j.1) ω) P := by
  let J : Finset ℕ := (Finset.range L).image (fun j ↦ a + j - 1)
  have hIJ : Disjoint (Finset.range m) J := by
    rw [Finset.disjoint_left]; intro r hr hJ; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hJ
    have hr_lt : a + j - 1 < m := Finset.mem_range.mp hr; omega
  have hind_fin := hX_indep.indepFun_finset (Finset.range m) J hIJ fun r ↦
    hX_meas (r + 1) (Nat.succ_pos r)
  let gJ : (J → ℝ) → (Fin L → ℝ) := fun f j ↦
    f ⟨a + j.1 - 1, Finset.mem_image_of_mem _ (Finset.mem_range.mpr j.2)⟩
  rw [show (fun ω (j : Fin L) ↦ X (a + j.1) ω) = gJ ∘ (fun ω (j : J) ↦ X (j.1 + 1) ω) by
    ext ω j; dsimp only [gJ, Function.comp_apply]; congr 1; omega]
  exact hind_fin.comp measurable_id (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)

/-- Every event measurable with respect to `obsFiltration X hX_meas m` is a Borel preimage of the
first `m` observations `(X_1, ..., X_m)`. -/
theorem measurable_of_obsFiltration {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n ≥ 1, Measurable (X n)) (m : ℕ) {B : Set Ω}
    (hB : MeasurableSet[obsFiltration X hX_meas m] B) :
    MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Finset.range m) ↦ X (i.1 + 1) ω) inferInstance] B := by
  have hm_le : obsFiltration X hX_meas m ≤
      MeasurableSpace.comap (fun ω (i : Finset.range m) ↦ X (i.1 + 1) ω) inferInstance := by
    rw [obsFiltration_apply]; refine iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
    rw [show X r = (fun f : Finset.range m → ℝ ↦ f ⟨r - 1, Finset.mem_range.mpr (by omega)⟩) ∘
      (fun ω (i : Finset.range m) ↦ X (i.1 + 1) ω) by ext ω; simp [Nat.sub_add_cancel hr1],
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  exact hm_le B hB

private lemma condEssSup_indicator_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n ≥ 1, Measurable (X n)) (hX_indep : iIndepFun (fun k : ℕ ↦ X (k + 1)) P)
    {m a L : ℕ} (hma : m < a) {S : Set (Fin L → ℝ)} (hS : MeasurableSet S) :
    condEssSup P (obsFiltration X hX_meas m)
      (({ω | (fun j : Fin L ↦ X (a + j) ω) ∈ S}).indicator 1) ≤
      P {ω | (fun j : Fin L ↦ X (a + j) ω) ∈ S} := by
  let A : Set Ω := {ω | (fun j : Fin L ↦ X (a + j) ω) ∈ S}
  have hblock_meas : Measurable (fun ω (j : Fin L) ↦ X (a + j.1) ω) :=
    measurable_pi_iff.2 fun j ↦ hX_meas (a + j.1) (by omega)
  have hA_le : MeasurableSet A := hblock_meas hS
  refine condEssSup_le_of_setLIntegral_le fun B hB ↦ ?_
  have hB_le : MeasurableSet B := (obsFiltration X hX_meas).le m B hB
  obtain ⟨SB, hSB, rfl⟩ := measurable_of_obsFiltration hX_meas m hB
  let Φ : Ω → (Finset.range m → ℝ) := fun ω (i : Finset.range m) ↦ X (i.1 + 1) ω
  let Ψ : Ω → (Fin L → ℝ) := fun ω (j : Fin L) ↦ X (a + j.1) ω
  have hind := (indepFun_obsFiltration_block hX_meas hX_indep hma).measure_inter_preimage_eq_mul
    SB S hSB hS
  have hA_pre : A = Ψ ⁻¹' S := rfl
  rw [lintegral_indicator_one hA_le, Measure.restrict_apply hA_le]
  change P (A ∩ Φ ⁻¹' SB) ≤ P A * P (Φ ⁻¹' SB)
  rw [Set.inter_comm, hA_pre, hind, mul_comm]

/-- Finite-block joint law factorization under `iIndepFun`. -/
theorem map_block_eq_pi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n ≥ 1, Measurable (X n)) (hX_indep : iIndepFun (fun k : ℕ ↦ X (k + 1)) P)
    {a : ℕ} (ha : 1 ≤ a) (L : ℕ) :
    P.map (fun ω (j : Fin L) ↦ X (a + j) ω) =
      Measure.pi (fun j : Fin L ↦ P.map (X (a + j))) := by
  have hprob : ∀ j : Fin L, IsProbabilityMeasure (P.map (X (a + j))) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hX_meas (a + j) (by omega)).aemeasurable).2 inferInstance
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hvec_meas : Measurable (fun ω (j : Fin L) ↦ X (a + j) ω) :=
    measurable_pi_iff.2 fun j ↦ hX_meas (a + j) (by omega)
  rw [Measure.map_apply hvec_meas (MeasurableSet.univ_pi hs)]
  let idx : Fin L → ℕ := fun j ↦ a + j.1 - 1
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by ext; dsimp only [idx] at hij; omega
  have hpre : ((fun ω (j : Fin L) ↦ X (a + j) ω) ⁻¹' Set.pi univ s) =
      ⋂ k ∈ Finset.univ.image idx,
        (X (k + 1)) ⁻¹' (if hk : ∃ j : Fin L, idx j = k then s hk.choose else univ) := by
    ext ω; simp only [mem_preimage, Set.mem_pi, mem_iInter, Finset.mem_image,
      forall_exists_index, and_imp]
    refine ⟨fun h k j _ hjk ↦ ?_, fun h j _ ↦ ?_⟩
    · have hex : ∃ j' : Fin L, idx j' = k := ⟨j, hjk⟩
      have hchoose : hex.choose = j := hidx_inj (hex.choose_spec.trans hjk.symm)
      have hidx_eq : k + 1 = a + j.1 := by dsimp only [idx] at hjk; omega
      simp [hex, hchoose, hidx_eq, h j (mem_univ j)]
    · have hex : ∃ j' : Fin L, idx j' = idx j := ⟨j, rfl⟩
      have hchoose : hex.choose = j := hidx_inj hex.choose_spec
      have hidx_eq : idx j + 1 = a + j.1 := by dsimp only [idx]; omega
      simpa [hex, hchoose, hidx_eq] using h (idx j) j (Finset.mem_univ j) rfl
  rw [hpre, hX_indep.meas_biInter (m := fun _ ↦ inferInstance) fun k _ ↦ ?_]
  · rw [Finset.prod_image (fun i _ j _ hij ↦ hidx_inj hij)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hex : ∃ j' : Fin L, idx j' = idx j := ⟨j, rfl⟩
    have hchoose : hex.choose = j := hidx_inj hex.choose_spec
    have hidx_eq : idx j + 1 = a + j.1 := by dsimp only [idx]; omega
    rw [Measure.map_apply (hX_meas (a + j) (by omega)) (hs j)]; simp [hex, hchoose, hidx_eq]
  · refine ⟨_, ?_, rfl⟩; split_ifs with hex
    · exact hs hex.choose
    · exact MeasurableSet.univ

private lemma prob_block_eq_shift {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hmodel : IsExplodingChangePointModel P_inf P_nu μ X g f)
    {k ν L : ℕ} (hν : 1 ≤ ν) (hνk : ν ≤ k) (hk1 : 1 ≤ k)
    {S : Set (Fin L → ℝ)} (hS : MeasurableSet S) :
    P_nu ν {ω | (fun j : Fin L ↦ X (k + j.1) ω) ∈ S} =
      P_nu 1 {ω | (fun j : Fin L ↦ X (1 + (k - ν) + j.1) ω) ∈ S} := by
  obtain ⟨_, hP_nu_prob, hX_meas, _, _, _, _, hind_nu, _, hpost⟩ :=
    isExplodingChangePointModel_iff.mp hmodel
  let _ : IsProbabilityMeasure (P_nu ν) := hP_nu_prob ν hν
  let _ : IsProbabilityMeasure (P_nu 1) := hP_nu_prob 1 le_rfl
  have hm1 : Measurable (fun ω (j : Fin L) ↦ X (k + j.1) ω) :=
    measurable_pi_iff.2 fun j ↦ hX_meas (k + j.1) (by omega)
  have hm2 : Measurable (fun ω (j : Fin L) ↦ X (1 + (k - ν) + j.1) ω) :=
    measurable_pi_iff.2 fun j ↦ hX_meas (1 + (k - ν) + j.1) (by omega)
  have h1 : P_nu ν {ω | (fun j : Fin L ↦ X (k + j.1) ω) ∈ S} =
      ((P_nu ν).map (fun ω (j : Fin L) ↦ X (k + j.1) ω)) S := by rw [Measure.map_apply hm1 hS]; rfl
  have h2 : P_nu 1 {ω | (fun j : Fin L ↦ X (1 + (k - ν) + j.1) ω) ∈ S} =
      ((P_nu 1).map (fun ω (j : Fin L) ↦ X (1 + (k - ν) + j.1) ω)) S := by
    rw [Measure.map_apply hm2 hS]; rfl
  rw [h1, h2, map_block_eq_pi hX_meas (hind_nu ν hν) hk1 L,
    map_block_eq_pi hX_meas (hind_nu 1 le_rfl) (by omega : 1 ≤ 1 + (k - ν)) L]
  congr 2 with j
  rw [hpost ν hν (k + j.1) (by omega) (by omega),
    hpost 1 le_rfl (1 + (k - ν) + j.1) (by omega) (by omega),
    show k + j.1 - ν = 1 + (k - ν) + j.1 - 1 by omega]

private lemma tendsto_measure_event_zero_of_ae_eventually_notMem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {E : ℕ → Set Ω}
    (hE_meas : ∀ n, MeasurableSet (E n)) (hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n) :
    Tendsto (fun n ↦ P (E n)) atTop (nhds 0) := by
  let B : ℕ → Set Ω := fun N ↦ ⋃ n ≥ N, E n
  have hB_meas : ∀ N, MeasurableSet (B N) := fun N ↦
    MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hE_meas n
  have hB_anti : Antitone B := fun _ _ hmn ↦
    iUnion₂_mono' fun k hk ↦ ⟨k, le_trans hmn hk, Subset.rfl⟩
  have hB_inter : P (⋂ N, B N) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
    rw [mem_ofPred_eq, Filter.eventually_atTop]; rintro ⟨N, hN⟩
    obtain ⟨n, hnN, hnE⟩ := mem_iUnion₂.mp (mem_iInter.mp hω N); exact hN n hnN hnE
  have htend_B : Tendsto (fun N ↦ P (B N)) atTop (nhds 0) := by
    rw [← hB_inter]; exact tendsto_measure_iInter_atTop
      (fun N ↦ (hB_meas N).nullMeasurableSet) hB_anti ⟨0, measure_ne_top P (B 0)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_B
    (fun _ ↦ bot_le) (fun n ↦ measure_mono (subset_iUnion₂_of_subset n (le_rfl : n ≤ n) Subset.rfl))

end Helpers

/-! ### 3. Simplifying the Lower-Bound Condition (Section 5.1, Theorem 5.1) -/

section Theorem5_1

private lemma eventually_sup_lt_of_tendsto_div {u : ℕ → ℝ} {I δ : ℝ}
    (hI : 0 < I) (hδ : 0 < δ)
    (hu : Tendsto (fun m : ℕ ↦ (1 / (m : ℝ)) * u m) atTop (nhds I)) :
    ∀ᶠ n in atTop,
      ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun t ↦ u (t + 1)) <
        I * (1 + δ) * (n : ℝ) := by
  have hlt : I < I * (1 + δ / 2) := by nlinarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds hlt))
  let B : ℝ := (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one (fun m ↦ |u m|)
  have hu_le : ∀ m : ℕ, u m ≤ B + I * (1 + δ / 2) * (m : ℝ) := fun m ↦ by
    by_cases hm : m ≤ M
    · have h1 : u m ≤ B := (le_abs_self _).trans
        (Finset.le_sup' (fun k ↦ |u k|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
      have h2 : 0 ≤ I * (1 + δ / 2) * (m : ℝ) := by positivity
      linarith
    · push Not at hm; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 := hM m hm.le
      have h2 : u m < I * (1 + δ / 2) * (m : ℝ) := by
        have := mul_lt_mul_of_pos_left h1 hm_pos; field_simp at this; linarith
      have hB_nn : 0 ≤ B := (abs_nonneg (u 0)).trans
        (Finset.le_sup' (fun k ↦ |u k|) (Finset.mem_range.mpr (Nat.succ_pos M)))
      linarith
  have hev_lin : ∀ᶠ n in atTop,
      B + I * (1 + δ / 2) * ((n + 1 : ℕ) : ℝ) < I * (1 + δ) * (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((B + I * (1 + δ / 2)) / (I * (δ / 2)))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn_gt : (B + I * (1 + δ / 2)) / (I * (δ / 2)) < (n : ℝ) :=
      hN.trans_le (Nat.cast_le.mpr hn)
    rw [div_lt_iff₀ (by positivity : 0 < I * (δ / 2))] at hn_gt; push_cast; linarith
  filter_upwards [hev_lin] with n hn
  refine (Finset.sup'_lt_iff Finset.nonempty_range_add_one).2 fun t ht ↦ ?_
  have ht_le : ((t + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
  have hmono : I * (1 + δ / 2) * ((t + 1 : ℕ) : ℝ) ≤ I * (1 + δ / 2) * ((n + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left ht_le (by positivity)
  linarith [hu_le (t + 1)]

/-- **Theorem 5.1**: almost-sure log-likelihood convergence under `P_1`
implies the uniform conditional upper-deviation condition `\eqref{eq:Znnu_LB_2}`. -/
theorem thm_simplecondLB {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hmodel : IsExplodingChangePointModel P_inf P_nu μ X g f)
    {I : ℝ} (hI_pos : 0 < I)
    (has_conv : ∀ᵐ ω ∂P_nu 1,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∑ k ∈ Finset.Icc 1 n, Real.log (f (k - 1) (X k ω) / g (X k ω))) atTop (nhds I))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν),
      condEssSup (P_nu ν) (obsFiltration X hmodel.measurable_X (ν - 1))
        (fun ω ↦ ({ω' | I * (1 + δ) * (n : ℝ) ≤
          ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            fun t ↦ ∑ i ∈ Finset.Icc ν (ν + t),
              Real.log (f (i - ν) (X i ω') / g (X i ω')))}).indicator 1 ω))
      atTop (nhds 0) := by
  have hshift_prob := fun {k ν L : ℕ} (hν : 1 ≤ ν) (hνk : ν ≤ k) (hk1 : 1 ≤ k)
      {S : Set (Fin L → ℝ)} (hS : MeasurableSet S) ↦ prob_block_eq_shift hmodel hν hνk hk1 hS
  obtain ⟨_, hP_nu_prob, hX_meas, hg_mlr, hf_mlr, _, _, hind_nu, _, _⟩ :=
    isExplodingChangePointModel_iff.mp hmodel
  have hg_meas : Measurable g := hg_mlr.measurable_left
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ (hf_mlr k).measurable_left
  let φ : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ := fun n x ↦
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun t ↦ ∑ k ∈ (Finset.range (t + 1)).attach,
        if hk : k.1 < n + 1 then Real.log (f k.1 (x ⟨k.1, hk⟩) / g (x ⟨k.1, hk⟩)) else 0
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦ by
    rw [show φ n = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun t (x : Fin (n + 1) → ℝ) ↦ ∑ k ∈ (Finset.range (t + 1)).attach,
          if hk : k.1 < n + 1 then Real.log (f k.1 (x ⟨k.1, hk⟩) / g (x ⟨k.1, hk⟩)) else 0 by
      ext x; simp [φ, Finset.sup'_apply]]
    refine Finset.measurable_sup' _ fun t _ ↦ Finset.measurable_fun_sum _ fun k _ ↦ ?_
    split_ifs with hk
    · exact Real.measurable_log.comp (((hf_meas k.1).comp (measurable_pi_apply _)).div
        (hg_meas.comp (measurable_pi_apply _)))
    · exact measurable_const
  have hsum_eq : ∀ (ν n : ℕ) (ω : Ω),
      ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun t ↦ ∑ i ∈ Finset.Icc ν (ν + t), Real.log (f (i - ν) (X i ω) / g (X i ω))) =
      φ n (fun j : Fin (n + 1) ↦ X (ν + j.1) ω) := fun ν n ω ↦ by
    dsimp only [φ]; refine Finset.sup'_congr Finset.nonempty_range_add_one rfl fun t ht ↦ ?_
    have hrew : ∑ i ∈ Finset.Icc ν (ν + t), Real.log (f (i - ν) (X i ω) / g (X i ω)) =
        ∑ i ∈ Finset.Icc ν (ν + t),
          Real.log (f (i - ν) (X (ν + (i - ν)) ω) / g (X (ν + (i - ν)) ω)) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [Nat.add_sub_of_le (Finset.mem_Icc.mp hi).1]
    rw [hrew, sum_Icc_eq_sum_range ν t (fun k ↦ Real.log (f k (X (ν + k) ω) / g (X (ν + k) ω))),
      ← Finset.sum_attach (Finset.range (t + 1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_lt : k.1 < n + 1 := Nat.lt_of_lt_of_le (Finset.mem_range.mp k.2)
      (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
    simp [hk_lt]
  have hE_eq : ∀ (ν n : ℕ),
      {ω' | I * (1 + δ) * (n : ℝ) ≤
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun t ↦ ∑ i ∈ Finset.Icc ν (ν + t), Real.log (f (i - ν) (X i ω') / g (X i ω')))} =
      {ω' | (fun j : Fin (n + 1) ↦ X (ν + j.1) ω') ∈ (φ n) ⁻¹' Set.Ici (I * (1 + δ) * n)} :=
    fun ν n ↦ by ext ω'; simp only [mem_ofPred_eq, mem_preimage, mem_Ici, hsum_eq ν n ω']
  let E₁ : ℕ → Set Ω := fun n ↦
    {ω' | I * (1 + δ) * (n : ℝ) ≤
      ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun t ↦ ∑ i ∈ Finset.Icc 1 (1 + t), Real.log (f (i - 1) (X i ω') / g (X i ω')))}
  have hE₁_meas : ∀ n, MeasurableSet (E₁ n) := fun n ↦ by
    change MeasurableSet {ω' | I * (1 + δ) * (n : ℝ) ≤ _}; simp_rw [hsum_eq 1 n]
    exact ((hφ_meas n).comp (measurable_pi_iff.2 fun j ↦ hX_meas (1 + j.1) (by omega)))
      measurableSet_Ici
  have hae_notMem : ∀ᵐ ω ∂P_nu 1, ∀ᶠ n in atTop, ω ∉ E₁ n := by
    filter_upwards [has_conv] with ω hω
    filter_upwards [eventually_sup_lt_of_tendsto_div hI_pos hδ hω] with n hn
    simp only [E₁, mem_ofPred_eq, not_le]
    have hsup_eq : ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun t ↦ ∑ i ∈ Finset.Icc 1 (t + 1), Real.log (f (i - 1) (X i ω) / g (X i ω))) =
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun t ↦ ∑ i ∈ Finset.Icc 1 (1 + t), Real.log (f (i - 1) (X i ω) / g (X i ω))) :=
      Finset.sup'_congr Finset.nonempty_range_add_one rfl fun t _ ↦ by rw [add_comm 1 t]
    exact hsup_eq ▸ hn
  let _ : IsProbabilityMeasure (P_nu 1) := hP_nu_prob 1 le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_event_zero_of_ae_eventually_notMem hE₁_meas hae_notMem)
    (fun _ ↦ bot_le) (fun n ↦ iSup_le fun ν ↦ iSup_le fun hν ↦ ?_)
  let _ : IsProbabilityMeasure (P_nu ν) := hP_nu_prob ν hν; rw [hE_eq ν n]
  refine (condEssSup_indicator_le_of_iIndepFun hX_meas (hind_nu ν hν) (by omega)
    ((hφ_meas n) measurableSet_Ici)).trans_eq ?_
  have h1 : {ω' | (fun j : Fin (n + 1) ↦ X (1 + (ν - ν) + j.1) ω') ∈
      (φ n) ⁻¹' Set.Ici (I * (1 + δ) * n)} =
      {ω' | (fun j : Fin (n + 1) ↦ X (1 + j.1) ω') ∈ (φ n) ⁻¹' Set.Ici (I * (1 + δ) * n)} := by
    ext ω'; simp
  rw [hshift_prob hν le_rfl hν ((hφ_meas n) measurableSet_Ici), h1, ← hE_eq 1 n]

end Theorem5_1

/-! ### 4. Multivariate Stochastic Dominance and Delay Upper Bound (Section 5.3) -/

section Section5_3

/-- **Lemma 5.3**: multivariate first-order stochastic dominance along
time shifts of an exploding process. -/
theorem lem_stocdom {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {f : ℕ → ℝ → ℝ}
    (hexp : IsExplodingProcess P μ X f)
    {m : ℕ} {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_mono : Monotone φ)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    P {ω | t ≤ φ (fun j : Fin (m + 1) ↦ X (n + j) ω)} ≤
      P {ω | t ≤ φ (fun j : Fin (m + 1) ↦ X (n + 1 + j) ω)} := by
  obtain ⟨hX_meas, hX_indep, hX_law, hmlr_f⟩ := isExplodingProcess_iff.mp hexp
  have : SigmaFinite μ := (hmlr_f 0).sigmaFinite
  let ν₀ : Fin (m + 1) → Measure ℝ := fun j ↦ P.map (X (n + j.1))
  let ν₁ : Fin (m + 1) → Measure ℝ := fun j ↦ P.map (X (n + 1 + j.1))
  have hprob₀ : ∀ j : Fin (m + 1), IsProbabilityMeasure (ν₀ j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hX_meas (n + j.1) (by omega)).aemeasurable).2
      inferInstance
  have hprob₁ : ∀ j : Fin (m + 1), IsProbabilityMeasure (ν₁ j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hX_meas (n + 1 + j.1) (by omega)).aemeasurable).2
      inferInstance
  have hdom : ∀ j : Fin (m + 1), IsStochasticallyDominated (ν₀ j) (ν₁ j) := fun j ↦ by
    dsimp only [ν₀, ν₁]
    rw [hX_law (n + j.1) (by omega), hX_law (n + 1 + j.1) (by omega),
      show n + 1 + j.1 - 1 = (n + j.1 - 1) + 1 by omega]
    exact mlrDominates_implies_isStochasticallyDominated (hmlr_f _)
  choose π hπ using fun j : Fin (m + 1) ↦
    (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real (ν₀ j) (ν₁ j)).2 (hdom j)
  have hprob_π : ∀ j : Fin (m + 1), IsProbabilityMeasure (π j) := fun j ↦ ⟨by
    rw [← Set.univ_prod_univ, (hπ j).isCoupling.measure_prod_univ MeasurableSet.univ]
    exact @measure_univ _ _ _ (hprob₀ j)⟩
  let piProd : Measure (Fin (m + 1) → ℝ × ℝ) := Measure.pi π
  let proj₁ : (Fin (m + 1) → ℝ × ℝ) → (Fin (m + 1) → ℝ) := fun z j ↦ (z j).1
  let proj₂ : (Fin (m + 1) → ℝ × ℝ) → (Fin (m + 1) → ℝ) := fun z j ↦ (z j).2
  have hproj₁_meas : Measurable proj₁ :=
    measurable_pi_iff.2 fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  have hproj₂_meas : Measurable proj₂ :=
    measurable_pi_iff.2 fun j ↦ measurable_snd.comp (measurable_pi_apply j)
  have hmap₁ : piProd.map proj₁ = Measure.pi ν₀ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hproj₁_meas (MeasurableSet.univ_pi hs),
      show proj₁ ⁻¹' Set.pi univ s = Set.pi univ (fun j ↦ (s j) ×ˢ univ) by
        ext z; simp [proj₁, Set.mem_pi], Measure.pi_pi]
    exact Finset.prod_congr rfl fun j _ ↦ (hπ j).isCoupling.measure_prod_univ (hs j)
  have hmap₂ : piProd.map proj₂ = Measure.pi ν₁ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hproj₂_meas (MeasurableSet.univ_pi hs),
      show proj₂ ⁻¹' Set.pi univ s = Set.pi univ (fun j ↦ univ ×ˢ (s j)) by
        ext z; simp [proj₂, Set.mem_pi], Measure.pi_pi]
    exact Finset.prod_congr rfl fun j _ ↦ (hπ j).isCoupling.measure_univ_prod (hs j)
  have hae_le : ∀ᵐ z ∂piProd, proj₁ z ≤ proj₂ z := by
    simp only [Pi.le_def]; rw [ae_all_iff]; intro j; rw [ae_iff]
    let bad : Set (ℝ × ℝ) := {p : ℝ × ℝ | ¬ p.1 ≤ p.2}
    have hsub : {z : Fin (m + 1) → ℝ × ℝ | ¬ proj₁ z j ≤ proj₂ z j} ⊆
        Set.pi univ (Function.update (fun _ ↦ univ) j bad) := by
      intro z hz; simp only [Set.mem_pi, mem_univ, true_implies]; intro i
      by_cases hij : i = j
      · subst hij; simpa [bad, proj₁, proj₂] using hz
      · simp [hij]
    refine measure_mono_null hsub ?_
    rw [Measure.pi_pi]; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [Function.update_self]; exact ae_iff.1 (hπ j).ae_le
  let U : Set (Fin (m + 1) → ℝ) := φ ⁻¹' Set.Ici t
  have hU_meas : MeasurableSet U := hφ_meas measurableSet_Ici
  have hvec₀_meas : Measurable (fun ω (j : Fin (m + 1)) ↦ X (n + j.1) ω) :=
    measurable_pi_iff.2 fun j ↦ hX_meas (n + j.1) (by omega)
  have hvec₁_meas : Measurable (fun ω (j : Fin (m + 1)) ↦ X (n + 1 + j.1) ω) :=
    measurable_pi_iff.2 fun j ↦ hX_meas (n + 1 + j.1) (by omega)
  have hP₀ : P {ω | t ≤ φ (fun j : Fin (m + 1) ↦ X (n + j) ω)} = (Measure.pi ν₀) U := by
    rw [← map_block_eq_pi hX_meas hX_indep hn (m + 1), Measure.map_apply hvec₀_meas hU_meas]; rfl
  have hP₁ : P {ω | t ≤ φ (fun j : Fin (m + 1) ↦ X (n + 1 + j) ω)} = (Measure.pi ν₁) U := by
    rw [← map_block_eq_pi hX_meas hX_indep (by omega : 1 ≤ n + 1) (m + 1),
      Measure.map_apply hvec₁_meas hU_meas]; rfl
  rw [hP₀, hP₁, ← hmap₁, ← hmap₂, Measure.map_apply hproj₁_meas hU_meas,
    Measure.map_apply hproj₂_meas hU_meas]
  refine measure_mono_ae ?_; filter_upwards [hae_le] with z hz hzu; exact le_trans hzu (hφ_mono hz)

/-- Continuous specialization of **Lemma 5.3**: literal wording of Lemma
5.3 for continuous coordinatewise-monotone `φ : (Fin (m + 1) → ℝ) → ℝ`. -/
theorem lem_stocdom_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {f : ℕ → ℝ → ℝ}
    (hexp : IsExplodingProcess P μ X f)
    {m : ℕ} {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ_cont : Continuous φ) (hφ_mono : Monotone φ)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    P {ω | t ≤ φ (fun j : Fin (m + 1) ↦ X (n + j) ω)} ≤
      P {ω | t ≤ φ (fun j : Fin (m + 1) ↦ X (n + 1 + j) ω)} :=
  lem_stocdom hexp hφ_cont.measurable hφ_mono hn t

/-- **Theorem 5.4**: almost-sure log-likelihood convergence under `P_1`
implies the uniform conditional lower-deviation condition `\eqref{eq:Znnu_UB_2}`. -/
theorem thm_simplecondUB {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hmodel : IsExplodingChangePointModel P_inf P_nu μ X g f)
    {I : ℝ}
    (has_conv : ∀ᵐ ω ∂P_nu 1,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∑ k ∈ Finset.Icc 1 n, Real.log (f (k - 1) (X k ω) / g (X k ω))) atTop (nhds I))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ⨆ (k : ℕ) (ν : ℕ) (_ : 1 ≤ ν) (_ : ν ≤ k),
      condEssSup (P_nu ν) (obsFiltration X hmodel.measurable_X (k - 1))
        (fun ω ↦ ({ω' | ∑ i ∈ Finset.Icc k (k + n),
          Real.log (f (i - k) (X i ω') / g (X i ω')) ≤ (I - δ) * (n : ℝ)}).indicator 1 ω))
      atTop (nhds 0) := by
  have hexp1 : IsExplodingProcess (P_nu 1) μ X f := hmodel.isExplodingProcess_one
  have hshift_prob := fun {k ν L : ℕ} (hν : 1 ≤ ν) (hνk : ν ≤ k) (hk1 : 1 ≤ k)
      {S : Set (Fin L → ℝ)} (hS : MeasurableSet S) ↦ prob_block_eq_shift hmodel hν hνk hk1 hS
  have hmlr_all : ∀ m : ℕ, MLRDominates μ g (f m) := hmodel.mlr_g_f
  obtain ⟨_, hP_nu_prob, hX_meas, hmlr0, hmlr_f, _, _, hind_nu, _, _⟩ :=
    isExplodingChangePointModel_iff.mp hmodel
  have hg_meas : Measurable g := hmlr0.measurable_left
  have hg_pos : ∀ x, 0 < g x := hmlr0.pos_left
  have hf_meas : ∀ m, Measurable (f m) := fun m ↦ (hmlr_all m).measurable_right
  have hf_pos : ∀ m x, 0 < f m x := fun m x ↦ (hmlr_f m).pos_left x
  let φ : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ := fun n x ↦
    ∑ j : Fin (n + 1), Real.log (f j.1 (x j) / g (x j))
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦ Finset.measurable_fun_sum _ fun j _ ↦
    Real.measurable_log.comp (((hf_meas j.1).comp (measurable_pi_apply j)).div
      (hg_meas.comp (measurable_pi_apply j)))
  have hφ_mono : ∀ n, Monotone (φ n) := fun n x y hxy ↦ Finset.sum_le_sum fun j _ ↦
    Real.log_le_log (div_pos (hf_pos _ _) (hg_pos _)) ((hmlr_all j.1).monotone_ratio (hxy j))
  have hsum_eq : ∀ (k n : ℕ) (ω : Ω),
      (∑ i ∈ Finset.Icc k (k + n), Real.log (f (i - k) (X i ω) / g (X i ω))) =
      φ n (fun j : Fin (n + 1) ↦ X (k + j.1) ω) := fun k n ω ↦ by
    have hrew : ∑ i ∈ Finset.Icc k (k + n), Real.log (f (i - k) (X i ω) / g (X i ω)) =
        ∑ i ∈ Finset.Icc k (k + n),
          Real.log (f (i - k) (X (k + (i - k)) ω) / g (X (k + (i - k)) ω)) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [Nat.add_sub_of_le (Finset.mem_Icc.mp hi).1]
    rw [hrew, sum_Icc_eq_sum_range k n (fun r ↦ Real.log (f r (X (k + r) ω) / g (X (k + r) ω)))]
    dsimp only [φ]; rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; simp [Finset.mem_range.mp hr]
  have hE_eq : ∀ (k n : ℕ),
      {ω' | ∑ i ∈ Finset.Icc k (k + n),
        Real.log (f (i - k) (X i ω') / g (X i ω')) ≤ (I - δ) * (n : ℝ)} =
      {ω' | (fun j : Fin (n + 1) ↦ X (k + j.1) ω') ∈ (φ n) ⁻¹' Set.Iic ((I - δ) * n)} :=
    fun k n ↦ by ext ω'; simp only [mem_ofPred_eq, mem_preimage, mem_Iic, hsum_eq k n ω']
  have hmono_P1 : ∀ (d n : ℕ),
      P_nu 1 {ω' | (I - δ) * (n : ℝ) + 1 ≤ φ n (fun j : Fin (n + 1) ↦ X (1 + j.1) ω')} ≤
      P_nu 1 {ω' | (I - δ) * (n : ℝ) + 1 ≤ φ n (fun j : Fin (n + 1) ↦ X (1 + d + j.1) ω')} := by
    intro d n; let _ : IsProbabilityMeasure (P_nu 1) := hP_nu_prob 1 le_rfl
    induction d with | zero => simp | succ d ih =>
      refine ih.trans ?_
      have hstep := lem_stocdom hexp1 (hφ_meas n) (hφ_mono n)
        (n := 1 + d) (by omega) ((I - δ) * n + 1)
      have heq_set : {ω' | (I - δ) * (n : ℝ) + 1 ≤
          φ n (fun j : Fin (n + 1) ↦ X (1 + d + 1 + j.1) ω')} =
          {ω' | (I - δ) * (n : ℝ) + 1 ≤
          φ n (fun j : Fin (n + 1) ↦ X (1 + (d + 1) + j.1) ω')} := by congr 1 with ω'
      rwa [heq_set] at hstep
  let E₁ : ℕ → Set Ω := fun n ↦
    {ω' | φ n (fun j : Fin (n + 1) ↦ X (1 + j.1) ω') < (I - δ) * (n : ℝ) + (1 : ℝ)}
  have hE₁_meas : ∀ n, MeasurableSet (E₁ n) := fun n ↦
    ((hφ_meas n).comp (measurable_pi_iff.2 fun j ↦ hX_meas (1 + j.1) (by omega)))
      measurableSet_Iio
  have hae_notMem : ∀ᵐ ω ∂P_nu 1, ∀ᶠ n in atTop, ω ∉ E₁ n := by
    filter_upwards [has_conv] with ω hω
    have hshift_conv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        φ n (fun j : Fin (n + 1) ↦ X (1 + j.1) ω)) atTop (nhds I) := by
      have hsub := hω.comp (tendsto_add_atTop_nat 1)
      have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
        rw [add_zero] at h1; refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp
      have hmul := hratio.mul hsub; rw [one_mul] at hmul; refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_apply]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← hsum_eq 1 n ω, add_comm 1 n]; field_simp
    have hlow_lim : Tendsto (fun n : ℕ ↦ (I - δ) + 1 / (n : ℝ)) atTop (nhds (I - δ)) := by
      simpa using (tendsto_const_nhds (x := I - δ)).add tendsto_one_div_atTop_nhds_zero_nat
    have hev_lt := Filter.Tendsto.eventually_lt hlow_lim hshift_conv (by linarith)
    filter_upwards [hev_lt, eventually_ge_atTop 1] with n hlt hn1
    simp only [E₁, mem_ofPred_eq, not_lt]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmul := mul_lt_mul_of_pos_left hlt hn_pos
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp at hmul; linarith
  let _ : IsProbabilityMeasure (P_nu 1) := hP_nu_prob 1 le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_event_zero_of_ae_eventually_notMem hE₁_meas hae_notMem)
    (fun _ ↦ bot_le) (fun n ↦ iSup_le fun k ↦ iSup_le fun ν ↦ iSup_le fun hν ↦
      iSup_le fun hνk ↦ ?_)
  have hk1 : 1 ≤ k := le_trans hν hνk
  let _ : IsProbabilityMeasure (P_nu ν) := hP_nu_prob ν hν; rw [hE_eq k n]
  refine (condEssSup_indicator_le_of_iIndepFun hX_meas (hind_nu ν hν) (by omega)
    ((hφ_meas n) measurableSet_Iic)).trans ?_
  let U_k : Set Ω :=
    {ω' | (I - δ) * (n : ℝ) + (1 : ℝ) ≤ φ n (fun j : Fin (n + 1) ↦ X (k + j.1) ω')}
  have hUk_meas : MeasurableSet U_k :=
    ((hφ_meas n).comp (measurable_pi_iff.2 fun j ↦ hX_meas (k + j.1) (by omega)))
      measurableSet_Ici
  have hsub : {ω' | (fun j : Fin (n + 1) ↦ X (k + j.1) ω') ∈ (φ n) ⁻¹' Set.Iic ((I - δ) * n)} ⊆
      U_kᶜ := fun ω' hω' ↦ by
    simp only [U_k, mem_compl_iff, mem_ofPred_eq, mem_preimage, mem_Iic, not_le] at hω' ⊢; linarith
  refine (measure_mono hsub).trans ?_; rw [prob_compl_eq_one_sub hUk_meas]
  change 1 - P_nu ν {ω' | (fun j : Fin (n + 1) ↦ X (k + j.1) ω') ∈
    (φ n) ⁻¹' Set.Ici ((I - δ) * (n : ℝ) + (1 : ℝ))} ≤ _
  rw [hshift_prob hν hνk hk1 ((hφ_meas n) measurableSet_Ici)]
  have hE₁_compl : E₁ n =
      {ω' | (I - δ) * (n : ℝ) + (1 : ℝ) ≤ φ n (fun j : Fin (n + 1) ↦ X (1 + j.1) ω')}ᶜ := by
    ext ω'; simp only [E₁, mem_ofPred_eq, mem_compl_iff]; exact not_le.symm
  have hE₁_ge_meas : MeasurableSet
      {ω' | (I - δ) * (n : ℝ) + (1 : ℝ) ≤ φ n (fun j : Fin (n + 1) ↦ X (1 + j.1) ω')} :=
    ((hφ_meas n).comp (measurable_pi_iff.2 fun j ↦ hX_meas (1 + j.1) (by omega)))
      measurableSet_Ici
  rw [hE₁_compl, prob_compl_eq_one_sub hE₁_ge_meas]; exact tsub_le_tsub_left (hmono_P1 (k - ν) n) 1

end Section5_3

end Papers.arxiv_2303_02324
