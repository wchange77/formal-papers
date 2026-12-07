module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Gazin, Ruth Heller, Ariane Marandon,
   Etienne Roquain, "Selecting informative conformal prediction sets with false coverage rate
   control", arXiv:2403.12295 (v2), https://arxiv.org/abs/2403.12295, DOI:
   https://doi.org/10.1093/jrsssb/qkae120. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12295.AlternativePRDSProof
public import Papers.arxiv_2403_12295.CalibrationSplitting
public import Papers.arxiv_2403_12295.InfoSPResults

/-!
# Main Results for `InfoSP` and `InfoSCOP` (Section 3, F.1, F.2, H.2)

Unifies the main FCR and informative FDR guarantees of Gazin, Heller, Marandon, and Roquain,
*Selecting informative conformal prediction sets with false coverage rate control*
(`arXiv:2403.12295v2`, `GHRM24_Rev.tex`):

- **`InfoSP` FCR and FDR control** (re-exported via `Papers.«arxiv-2403.12295».InfoSPResults`):
  Theorem `\label{thm-gen-basic}` (`infoSP_fullCalib_fcr_le`,
  `infoSP_classCalib_fcr_le`, finite-label, interval-downward, i.i.d., and
  classification post-processed variants) and the informative FDR corollary
  (`infoSP_fullCalib_fdr_le`, `infoSP_classCalib_fdr_le`, and finite-label
  specializations).
- **Alternative PRDS proof** (re-exported via `Papers.«arxiv-2403.12295».AlternativePRDSProof`):
  Section H.2 (`\label{sec:alternativeproof}`) (`infoSP_fullCalib_fcr_le_via_PRDS`,
  `infoSP_classCalib_fcr_le_via_PRDS`).
- **`InfoSCOP` FCR and FDR control** (Theorem `\label{thm-iid-withpreprocess}`, Section F.2):
  `infoSCOP_fcr_le`, `infoSCOP_fcr_le_of_finite`,
  `infoSCOP_iid_fcr_le`, `infoSCOP_iid_fcr_le_of_finite`,
  `infoSCOP_postProcessClassif_fcr_le`, `infoSCOP_fdr_le`, and
  `infoSCOP_fdr_le_of_finite`.
- **Concrete intended-domain joint non-vacuity witness**:
  `main_results_nonvacuous` (continuous `[0, 1]` covariates with `Fin 2` labels verifying
  `infoSP_fullCalib_fcr_le_of_finite`, `infoSP_classCalib_fcr_le_of_finite`,
  `infoSP_fullCalib_fdr_le_of_finite`, `infoSP_fullCalib_fcr_le_via_PRDS`, and `infoSCOP_fcr_le`
  simultaneously).

## Main declarations

- `infoSCOP_fcr_le`, `infoSCOP_fcr_le_of_finite`,
  `infoSCOP_iid_fcr_le`, `infoSCOP_iid_fcr_le_of_finite`,
  `infoSCOP_postProcessClassif_fcr_le`, `infoSCOP_fdr_le`,
  `infoSCOP_fdr_le_of_finite`.
- `main_results_nonvacuous`.

## Source correspondence

From `GHRM24_Rev.tex`:
- `\label{sec:BasicMethod}`, `\label{thm-gen-basic}`, `\label{sec:thm-gen-basic}`,
  `\label{sec:alternativeproof}`, and lines 638--640: exported from `InfoSPResults` and
  `AlternativePRDSProof`.
- `\label{subsec-preprocess}`, `\label{thm-iid-withpreprocess}`,
  `\label{proof:thm-iid-withpreprocess}`: `infoSCOP_fcr_le`, `infoSCOP_fcr_le_of_finite`,
  `infoSCOP_iid_fcr_le`, `infoSCOP_iid_fcr_le_of_finite`,
  `infoSCOP_postProcessClassif_fcr_le`, `infoSCOP_fdr_le`, `infoSCOP_fdr_le_of_finite`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal NNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Theorem `thm-iid-withpreprocess`: `InfoSCOP` FCR and FDR control (Section F.2) -/

section InfoSCOPFCRAndFDR

private theorem selectiveFCP_infoSPProc_equiv {ι ι' 𝒴 : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (ℐ : Set (Set 𝒴)) (p : ι' → 𝒴 → ℝ) (Y : ι' → 𝒴) (α : ℝ) :
    selectiveFCP (infoSPProc ℐ (fun i ↦ p (e i)) α) (fun i ↦ Y (e i)) =
      selectiveFCP (infoSPProc ℐ p α) Y := by
  classical
  let q : ι' → ℝ := fun j ↦ adjustedPValue ℐ (p j)
  have hcard_eq : Fintype.card ι = Fintype.card ι' := Fintype.card_congr e
  have hthr_eq : bhThreshold ι α = bhThreshold ι' α := by
    funext k
    simp [bhThreshold_def, hcard_eq]
  have hcount_eq : bhCount α (fun i ↦ q (e i)) = bhCount α q := by
    rw [bhCount_def, bhCount_def, hthr_eq, stepUpCount_def, stepUpCount_def, hcard_eq]
    refine Finset.sup_congr rfl fun k _ ↦ ?_
    have hbij : #(@Finset.filter ι (fun i ↦ q (e i) ≤ bhThreshold ι' α k)
        (Classical.decPred _) Finset.univ) =
        #(@Finset.filter ι' (fun j ↦ q j ≤ bhThreshold ι' α k)
          (Classical.decPred _) Finset.univ) := by
      refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro j hj
        refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa [e.apply_symm_apply] using hj
    rw [hbij]
  have hmem_iff : ∀ i : ι,
      i ∈ infoSPSelection ℐ (fun i ↦ p (e i)) α ↔ e i ∈ infoSPSelection ℐ p α := by
    intro i
    simp only [infoSPSelection_def, bhRejectionSet_def, mem_stepUpSet_iff, ← bhCount_def]
    rw [hthr_eq, hcount_eq]
  have hsel_card : #(infoSPSelection ℐ (fun i ↦ p (e i)) α) = #(infoSPSelection ℐ p α) :=
    Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ (hmem_iff i).mp hi)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, (hmem_iff (e.symm j)).mpr (by simpa using hj),
        e.apply_symm_apply j⟩)
  have hsp_thr : infoSPThreshold ℐ (fun i ↦ p (e i)) α = infoSPThreshold ℐ p α := by
    simp only [infoSPThreshold_def, hsel_card, hcard_eq]
  rw [selectiveFCP_def, selectiveFCP_def, infoSPProc_sel, infoSPProc_sel, hsel_card]
  congr 2
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i hi
    have hi' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨(hmem_iff i).mp hi'.1, ?_⟩
    simpa only [infoSPProc_pred, hsp_thr] using hi'.2
  · intro j hj
    have hj' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hj
    refine ⟨e.symm j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨(hmem_iff (e.symm j)).mpr ?_, ?_⟩, e.apply_symm_apply j⟩
    · rw [e.apply_symm_apply]; exact hj'.1
    · simpa only [infoSPProc_pred, hsp_thr, e.apply_symm_apply] using hj'.2

private theorem measurable_preprocessedPValue_at {n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟]
    {Z : Ω → Fin n₂ ⊕ Fin m → 𝒳 × 𝒴} {D : Ω → 𝒟}
    (hZ : Measurable Z) (hD : Measurable D)
    {S : 𝒟 → 𝒴 → 𝒳 → ℝ} (hS_meas : Measurable fun p : 𝒟 × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    (Scal : Finset (Fin n₂)) (i : Fin m) (y : 𝒴) :
    Measurable fun ω ↦
      preprocessedPValue Scal (S (D ω)) (fun j ↦ (Z ω (Sum.inl j)).1)
        (fun j ↦ (Z ω (Sum.inl j)).2) (Z ω (Sum.inr i)).1 y := by
  classical
  have h_eq : (fun ω ↦ preprocessedPValue Scal (S (D ω)) (fun j ↦ (Z ω (Sum.inl j)).1)
        (fun j ↦ (Z ω (Sum.inl j)).2) (Z ω (Sum.inr i)).1 y) =
      fun ω ↦ ((1 + ∑ j ∈ Scal, (if S (D ω) y (Z ω (Sum.inr i)).1 ≤
          S (D ω) (Z ω (Sum.inl j)).2 (Z ω (Sum.inl j)).1 then (1 : ℕ) else 0) : ℕ) : ℝ) /
        ((#Scal + 1 : ℕ) : ℝ) := by
    ext ω
    rw [preprocessedPValue_eq_card_filter, Finset.card_filter]
  rw [h_eq]
  have htest : Measurable fun ω ↦ S (D ω) y (Z ω (Sum.inr i)).1 :=
    hS_meas.comp (hD.prodMk (measurable_const.prodMk
      (measurable_fst.comp ((measurable_pi_apply (Sum.inr i)).comp hZ))))
  have hsum : Measurable fun ω ↦
      ∑ j ∈ Scal, if S (D ω) y (Z ω (Sum.inr i)).1 ≤
        S (D ω) (Z ω (Sum.inl j)).2 (Z ω (Sum.inl j)).1 then (1 : ℕ) else 0 :=
    Finset.measurable_fun_sum Scal fun j _ ↦ Measurable.ite
      (measurableSet_le htest (hS_meas.comp (hD.prodMk
        ((measurable_snd.comp ((measurable_pi_apply (Sum.inl j)).comp hZ)).prodMk
         (measurable_fst.comp ((measurable_pi_apply (Sum.inl j)).comp hZ))))))
      measurable_const measurable_const
  exact ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
    (measurable_const.add hsum)).div_const _

private theorem measurable_preprocessedPValue_true {n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟]
    {Z : Ω → Fin n₂ ⊕ Fin m → 𝒳 × 𝒴} {D : Ω → 𝒟}
    (hZ : Measurable Z) (hD : Measurable D)
    {S : 𝒟 → 𝒴 → 𝒳 → ℝ} (hS_meas : Measurable fun p : 𝒟 × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    (Scal : Finset (Fin n₂)) (i : Fin m) :
    Measurable fun ω ↦
      preprocessedPValue Scal (S (D ω)) (fun j ↦ (Z ω (Sum.inl j)).1)
        (fun j ↦ (Z ω (Sum.inl j)).2) (Z ω (Sum.inr i)).1 (Z ω (Sum.inr i)).2 := by
  classical
  have h_eq : (fun ω ↦ preprocessedPValue Scal (S (D ω)) (fun j ↦ (Z ω (Sum.inl j)).1)
        (fun j ↦ (Z ω (Sum.inl j)).2) (Z ω (Sum.inr i)).1 (Z ω (Sum.inr i)).2) =
      fun ω ↦ ((1 + ∑ j ∈ Scal, (if S (D ω) (Z ω (Sum.inr i)).2 (Z ω (Sum.inr i)).1 ≤
          S (D ω) (Z ω (Sum.inl j)).2 (Z ω (Sum.inl j)).1 then (1 : ℕ) else 0) : ℕ) : ℝ) /
        ((#Scal + 1 : ℕ) : ℝ) := by
    ext ω
    rw [preprocessedPValue_eq_card_filter, Finset.card_filter]
  rw [h_eq]
  have htest : Measurable fun ω ↦ S (D ω) (Z ω (Sum.inr i)).2 (Z ω (Sum.inr i)).1 :=
    hS_meas.comp (hD.prodMk
      ((measurable_snd.comp ((measurable_pi_apply (Sum.inr i)).comp hZ)).prodMk
       (measurable_fst.comp ((measurable_pi_apply (Sum.inr i)).comp hZ))))
  have hsum : Measurable fun ω ↦
      ∑ j ∈ Scal, if S (D ω) (Z ω (Sum.inr i)).2 (Z ω (Sum.inr i)).1 ≤
        S (D ω) (Z ω (Sum.inl j)).2 (Z ω (Sum.inl j)).1 then (1 : ℕ) else 0 :=
    Finset.measurable_fun_sum Scal fun j _ ↦ Measurable.ite
      (measurableSet_le htest (hS_meas.comp (hD.prodMk
        ((measurable_snd.comp ((measurable_pi_apply (Sum.inl j)).comp hZ)).prodMk
         (measurable_fst.comp ((measurable_pi_apply (Sum.inl j)).comp hZ))))))
      measurable_const measurable_const
  exact ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
    (measurable_const.add hsum)).div_const _

private theorem preprocessedPValue_equiv {n₂ : ℕ} {𝒳 𝒴 : Type*} (Scal : Finset (Fin n₂))
    {n' : ℕ} (e : Scal ≃ Fin n') (S : 𝒴 → 𝒳 → ℝ) (X₂ : Fin n₂ → 𝒳) (Y₂ : Fin n₂ → 𝒴)
    (x : 𝒳) (y : 𝒴) :
    fullCalibratedPValue S (fun j : Fin n' ↦ X₂ (e.symm j).1)
        (fun j : Fin n' ↦ Y₂ (e.symm j).1) x y =
      preprocessedPValue Scal S X₂ Y₂ x y := by
  classical
  have hcard : ((n' + 1 : ℕ) : ℝ) = ((#Scal + 1 : ℕ) : ℝ) := by
    have heq : n' = #Scal := by
      simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr e).symm
    exact_mod_cast congrArg (· + 1) heq
  rw [preprocessedPValue_def, fullCalibratedPValue_def, fullCalibratedPValue_def,
    Fintype.card_coe, Fintype.card_fin]
  refine congrArg₂ (· / ·) ?_ hcard
  congr 2
  refine Finset.card_bij (fun j _ ↦ e.symm j) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j hj
    refine ⟨e j, ?_, e.symm_apply_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [e.symm_apply_apply] using hj

private theorem measurable_fullCalibPsi_fin_of_finite {n m : ℕ} {𝒴 : Type*} [Finite 𝒴]
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ)
    {i j : Fin m} (hj : j ≠ i) (u : ℝ) {P : FullCalibCondSpace n 𝒴 i → Prop} :
    Measurable fun w : {w : FullCalibCondSpace n 𝒴 i // P w} ↦
      adjustedPValue ℐ (fullCalibPsi n i u w.1 j) := by
  have hmeas : Measurable fun w : FullCalibCondSpace n 𝒴 i ↦
      adjustedPValue ℐ (fullCalibPsi n i u w j) := by
    refine measurable_adjustedPValue_of_finite ℐ hdown fun y ↦ ?_
    have h_eq : (fun w : FullCalibCondSpace n 𝒴 i ↦ fullCalibPsi n i u w j y) =
        fun w ↦ conformalRankTerm w.1 u (w.2 ⟨j, hj⟩ y) := by
      funext w
      change (if h : j = i then u else conformalRankTerm w.1 u (w.2 ⟨j, h⟩ y)) = _
      simp [hj]
    rw [h_eq]
    exact measurable_conformalRankTerm measurable_fst ((measurable_pi_apply y).comp
      ((measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp measurable_snd)) u
  exact hmeas.comp measurable_subtype_coe

private theorem integrable_sum_indicator_sel {κ Ω : Type*} [Finite κ] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] [MeasurableSpace Ω]
    {μ : Measure Ω} (sel : Ω → κ) (hsel : Measurable sel) (f : κ → Ω → ℝ)
    (hf : ∀ k : κ, Integrable (f k) μ) :
    Integrable (fun ω ↦ f (sel ω) ω) μ := by
  classical
  cases nonempty_fintype κ
  have hE : ∀ k : κ, MeasurableSet {ω | sel ω = k} := fun k ↦
    (measurableSet_singleton k).preimage hsel
  have hdecomp : (fun ω ↦ f (sel ω) ω) =
      fun ω ↦ ∑ k : κ, {ω' | sel ω' = k}.indicator (f k) ω := by
    ext ω
    rw [Finset.sum_eq_single (sel ω)]
    · simp [Set.indicator_of_mem]
    · intro k _ hne
      simp [Set.indicator_of_notMem (fun h : ω ∈ {ω' | sel ω' = k} ↦ hne h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp]
  exact integrable_finsetSum Finset.univ fun k _ ↦ (hf k).indicator (hE k)

private theorem infoSCOP_cond_fcr_le {n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟]
    {μ ν : Measure Ω} [IsProbabilityMeasure ν] (hνα : ν ≪ μ)
    {Z : Ω → Fin n₂ ⊕ Fin m → 𝒳 × 𝒴} {D : Ω → 𝒟} (hZ : Measurable Z) (hD : Measurable D)
    {S : 𝒟 → 𝒴 → 𝒳 → ℝ}
    (hS_meas : Measurable fun p : 𝒟 × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    (hinj : ∀ᵐ ω ∂μ,
      Function.Injective fun k : Fin n₂ ⊕ Fin m ↦ S (D ω) (Z ω k).2 (Z ω k).1)
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hq_meas : ∀ (Scal : Finset (Fin n₂)) (i : Fin m),
      Measurable fun ω ↦ adjustedPValue ℐ
        (preprocessedPValue Scal (S (D ω)) (fun j ↦ (Z ω (Sum.inl j)).1)
          (fun j ↦ (Z ω (Sum.inl j)).2) (Z ω (Sum.inr i)).1))
    (hΨ_meas : ∀ (n' m' : ℕ), n' ≤ n₂ → m' ≤ m → ∀ i j : Fin m', j ≠ i →
      ∀ k : Fin (n' + 1),
      Measurable fun w : {w : FullCalibCondSpace n' 𝒴 i //
          ∀ r, ∃ d x, w.2 r = fun y ↦ S d y x} ↦
        adjustedPValue ℐ (fullCalibPsi n' i (((k.1 + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) w.1 j))
    (S₀ : Finset (Fin n₂ ⊕ Fin m)) (htest : (testPart S₀).Nonempty)
    (hν_inv : ∀ π : Equiv.Perm (calPart S₀ ⊕ testPart S₀),
      Measure.map (fun ω ↦
        (fun k : calPart S₀ ⊕ testPart S₀ ↦
          Z ω ((π k).elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) ν =
      Measure.map (fun ω ↦
        (fun k : calPart S₀ ⊕ testPart S₀ ↦
          Z ω (k.elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) ν) :
    ∫ ω, selectiveFCP
      (infoSPProc ℐ (fun (i : testPart S₀) y ↦
        preprocessedPValue (calPart S₀) (S (D ω)) (fun j ↦ (Z ω (Sum.inl j)).1)
          (fun j ↦ (Z ω (Sum.inl j)).2) (Z ω (Sum.inr i.1)).1 y) α)
      (fun i : testPart S₀ ↦ (Z ω (Sum.inr i.1)).2) ∂ν ≤ α := by
  let n' := #(calPart S₀)
  let m' := #(testPart S₀)
  have hm' : 0 < m' := Finset.Nonempty.card_pos htest
  let e_cal : calPart S₀ ≃ Fin n' := (calPart S₀).equivFin
  let e_test : testPart S₀ ≃ Fin m' := (testPart S₀).equivFin
  let e_sum : Fin (n' + m') ≃ calPart S₀ ⊕ testPart S₀ :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr e_cal.symm e_test.symm)
  let toIdx : Fin (n' + m') → Fin n₂ ⊕ Fin m := fun k ↦
    (e_sum k).elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)
  have htoIdx_inj : Function.Injective toIdx := by
    intro k₁ k₂ heq
    apply e_sum.injective
    cases hk₁ : e_sum k₁ with
    | inl j₁ =>
      cases hk₂ : e_sum k₂ with
      | inl j₂ =>
        have heq' : Sum.inl j₁.1 = (Sum.inl j₂.1 : Fin n₂ ⊕ Fin m) := by
          simpa [toIdx, hk₁, hk₂] using heq
        exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj heq'))
      | inr i₂ =>
        exfalso
        simp [toIdx, hk₁, hk₂] at heq
    | inr i₁ =>
      cases hk₂ : e_sum k₂ with
      | inl j₂ =>
        exfalso
        simp [toIdx, hk₁, hk₂] at heq
      | inr i₂ =>
        have heq' : Sum.inr i₁.1 = (Sum.inr i₂.1 : Fin n₂ ⊕ Fin m) := by
          simpa [toIdx, hk₁, hk₂] using heq
        exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj heq'))
  have htoIdx_cast : ∀ j : Fin n', toIdx (Fin.castAdd m' j) = Sum.inl (e_cal.symm j).1 := by
    intro j; simp [toIdx, e_sum]
  have htoIdx_nat : ∀ i : Fin m', toIdx (Fin.natAdd n' i) = Sum.inr (e_test.symm i).1 := by
    intro i; simp [toIdx, e_sum]
  let S' : (Fin (n' + m') → 𝒳 × 𝒟) → 𝒴 → (𝒳 × 𝒟) → ℝ := fun _ y xd ↦ S xd.2 y xd.1
  let X' : Ω → Fin (n' + m') → 𝒳 × 𝒟 := fun ω k ↦ ((Z ω (toIdx k)).1, D ω)
  let Y' : Ω → Fin (n' + m') → 𝒴 := fun ω k ↦ (Z ω (toIdx k)).2
  have hS'_inv : IsPermInvariantScore S' := isPermInvariantScore_const _
  have hS'_meas : Measurable fun p : (Fin (n' + m') → 𝒳 × 𝒟) × 𝒴 × (𝒳 × 𝒟) ↦
      S' p.1 p.2.1 p.2.2 := by
    change Measurable fun p : (Fin (n' + m') → 𝒳 × 𝒟) × 𝒴 × (𝒳 × 𝒟) ↦ S p.2.2.2 p.2.1 p.2.2.1
    exact hS_meas.comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hXY'_meas : Measurable fun ω (k : Fin (n' + m')) ↦ (X' ω k, Y' ω k) :=
    Measurable.of_eval fun k ↦
      (((measurable_fst.comp ((measurable_pi_apply (toIdx k)).comp hZ)).prodMk hD).prodMk
        (measurable_snd.comp ((measurable_pi_apply (toIdx k)).comp hZ)))
  have h_exch' : IsExchangeable (fun ω k ↦ (X' ω k, Y' ω k)) ν := by
    intro σ
    let π : Equiv.Perm (calPart S₀ ⊕ testPart S₀) := e_sum.permCongr σ
    let G : (calPart S₀ ⊕ testPart S₀ → 𝒳 × 𝒴) × 𝒟 → Fin (n' + m') → (𝒳 × 𝒟) × 𝒴 :=
      fun p k ↦ (((p.1 (e_sum k)).1, p.2), (p.1 (e_sum k)).2)
    have hG_meas : Measurable G := Measurable.of_eval fun k ↦
      (((measurable_fst.comp ((measurable_pi_apply (e_sum k)).comp measurable_fst)).prodMk
        measurable_snd).prodMk
        (measurable_snd.comp ((measurable_pi_apply (e_sum k)).comp measurable_fst)))
    have h1 : (fun ω k ↦ (X' ω (σ k), Y' ω (σ k))) =
        G ∘ (fun ω ↦ (fun r : calPart S₀ ⊕ testPart S₀ ↦
          Z ω ((π r).elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) := by
      ext ω k <;> simp [X', Y', G, π, toIdx]
    have h2 : (fun ω k ↦ (X' ω k, Y' ω k)) =
        G ∘ (fun ω ↦ (fun r : calPart S₀ ⊕ testPart S₀ ↦
          Z ω (r.elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) := rfl
    have hZ_sub_meas : Measurable fun ω ↦ (fun r : calPart S₀ ⊕ testPart S₀ ↦
        Z ω (Sum.elim (fun j : calPart S₀ ↦ Sum.inl j.1)
          (fun i : testPart S₀ ↦ Sum.inr i.1) r), D ω) :=
      (Measurable.of_eval fun r : calPart S₀ ⊕ testPart S₀ ↦
        (measurable_pi_apply (Sum.elim (fun j : calPart S₀ ↦ Sum.inl j.1)
          (fun i : testPart S₀ ↦ Sum.inr i.1) r)).comp hZ).prodMk hD
    have hZ_π_meas : Measurable fun ω ↦ (fun r : calPart S₀ ⊕ testPart S₀ ↦
        Z ω (Sum.elim (fun j : calPart S₀ ↦ Sum.inl j.1)
          (fun i : testPart S₀ ↦ Sum.inr i.1) (π r)), D ω) :=
      (Measurable.of_eval fun r : calPart S₀ ⊕ testPart S₀ ↦
        (measurable_pi_apply (Sum.elim (fun j : calPart S₀ ↦ Sum.inl j.1)
          (fun i : testPart S₀ ↦ Sum.inr i.1) (π r))).comp hZ).prodMk hD
    rw [h1, h2, ← Measure.map_map hG_meas hZ_π_meas, ← Measure.map_map hG_meas hZ_sub_meas,
      hν_inv π]
  have hinj' : ∀ᵐ ω ∂ν, Function.Injective fun k : Fin (n' + m') ↦ S' (X' ω) (Y' ω k) (X' ω k) := by
    filter_upwards [hνα.ae_le hinj] with ω hω
    exact hω.comp htoIdx_inj
  have hp_eq' : ∀ ω (i : Fin m'),
      fullCalibP S' (X' ω) (Y' ω) i =
        preprocessedPValue (calPart S₀) (S (D ω)) (fun j ↦ (Z ω (Sum.inl j)).1)
          (fun j ↦ (Z ω (Sum.inl j)).2) (Z ω (Sum.inr (e_test.symm i).1)).1 := by
    intro ω i
    ext y
    change fullCalibratedPValue (S (D ω)) (fun j : Fin n' ↦ (Z ω (toIdx (Fin.castAdd m' j))).1)
        (fun j : Fin n' ↦ (Z ω (toIdx (Fin.castAdd m' j))).2)
        (Z ω (toIdx (Fin.natAdd n' i))).1 y = _
    simp_rw [htoIdx_cast, htoIdx_nat]
    exact preprocessedPValue_equiv (calPart S₀) e_cal (S (D ω))
      (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
      (Z ω (Sum.inr (e_test.symm i).1)).1 y
  have hq_meas' : ∀ j : Fin m',
      Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP S' (X' ω) (Y' ω) j) :=
    fun j ↦ by
      have hfun : (fun ω ↦ adjustedPValue ℐ (fullCalibP S' (X' ω) (Y' ω) j)) =
          fun ω ↦ adjustedPValue ℐ (preprocessedPValue (calPart S₀) (S (D ω))
            (fun l ↦ (Z ω (Sum.inl l)).1) (fun l ↦ (Z ω (Sum.inl l)).2)
            (Z ω (Sum.inr (e_test.symm j).1)).1) := funext fun ω ↦ by rw [hp_eq']
      rw [hfun]
      exact hq_meas (calPart S₀) (e_test.symm j).1
  have hΨ_meas' : ∀ i j : Fin m', j ≠ i → ∀ k : Fin (n' + 1),
      Measurable fun w : {w : FullCalibCondSpace n' 𝒴 i //
          w ∈ Set.range fun ω ↦ fullCalibW S' (X' ω) (Y' ω) i} ↦
        adjustedPValue ℐ (fullCalibPsi n' i (((k.1 + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) w.1 j) := by
    intro i j hj k
    have hn'_le : n' ≤ n₂ := (Finset.card_le_univ (calPart S₀)).trans_eq (Fintype.card_fin n₂)
    have hm'_le : m' ≤ m := (Finset.card_le_univ (testPart S₀)).trans_eq (Fintype.card_fin m)
    let φ : {w : FullCalibCondSpace n' 𝒴 i //
          w ∈ Set.range fun ω ↦ fullCalibW S' (X' ω) (Y' ω) i} →
        {w : FullCalibCondSpace n' 𝒴 i // ∀ r, ∃ d x, w.2 r = fun y ↦ S d y x} :=
      fun w ↦ ⟨w.1, fun r ↦ by
        rcases w.2 with ⟨ω, hω⟩
        refine ⟨D ω, (Z ω (toIdx (Fin.natAdd n' r.1))).1, ?_⟩
        rw [← hω]
        rfl⟩
    have hφ_meas : Measurable φ := measurable_subtype_coe.subtype_mk
    have hcomp : (fun w : {w : FullCalibCondSpace n' 𝒴 i //
          w ∈ Set.range fun ω ↦ fullCalibW S' (X' ω) (Y' ω) i} ↦
          adjustedPValue ℐ
            (fullCalibPsi n' i (((k.1 + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) w.1 j)) =
        (fun w : {w : FullCalibCondSpace n' 𝒴 i // ∀ r, ∃ d x, w.2 r = fun y ↦ S d y x} ↦
          adjustedPValue ℐ
            (fullCalibPsi n' i (((k.1 + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) w.1 j)) ∘ φ := rfl
    rw [hcomp]
    exact Measurable.comp (hΨ_meas n' m' hn'_le hm'_le i j hj k) hφ_meas
  have hfcr_sub := infoSP_fullCalib_fcr_le (μ := ν) hm' hS'_inv hS'_meas hXY'_meas h_exch'
    hinj' ℐ hdown hα0 hα1 hq_meas' hΨ_meas'
  rw [selectiveFCR_def] at hfcr_sub
  refine (le_of_eq (integral_congr_ae (ae_of_all ν fun ω ↦ ?_))).trans hfcr_sub
  let p_test : testPart S₀ → 𝒴 → ℝ := fun i y ↦
    preprocessedPValue (calPart S₀) (S (D ω)) (fun j ↦ (Z ω (Sum.inl j)).1)
      (fun j ↦ (Z ω (Sum.inl j)).2) (Z ω (Sum.inr i.1)).1 y
  have hp_comp : (fun i : Fin m' ↦ p_test (e_test.symm i)) = fullCalibP S' (X' ω) (Y' ω) := by
    ext i y
    exact (congrFun (hp_eq' ω i) y).symm
  have hY_comp : (fun i : Fin m' ↦ (Z ω (Sum.inr (e_test.symm i).1)).2) =
      fun i : Fin m' ↦ Y' ω (testIdx i) := by
    ext i
    change (Z ω (Sum.inr (e_test.symm i).1)).2 = (Z ω (toIdx (Fin.natAdd n' i))).2
    rw [htoIdx_nat]
  rw [← selectiveFCP_infoSPProc_equiv e_test.symm ℐ p_test (fun i ↦ (Z ω (Sum.inr i.1)).2) α,
    hp_comp, hY_comp]

/-- Finite-sample FCR control for `InfoSCOP`: given conditional exchangeability of the
second calibration split and test sample `(Z_cal₂, Z_test)` given `D`, score `S : 𝒟 → 𝒴 → 𝒳 → ℝ`
with a.s. no ties, measurable permutation-preserving initial selection rule `S0`, downward-closed
`ℐ`, and target level `α ∈ [0, 1)`, `InfoSCOP` controls the FCR at level `α`. -/
theorem infoSCOP_fcr_le {n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → Fin n₂ ⊕ Fin m → 𝒳 × 𝒴} {D : Ω → 𝒟}
    (hZ : Measurable Z) (hD : Measurable D)
    (hinv : ∀ σ : Equiv.Perm (Fin n₂ ⊕ Fin m),
      Measure.map (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) μ =
        Measure.map (fun ω ↦ (Z ω, D ω)) μ)
    {S : 𝒟 → 𝒴 → 𝒳 → ℝ}
    (hS_meas : Measurable fun p : 𝒟 × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    (hinj : ∀ᵐ ω ∂μ,
      Function.Injective fun k : Fin n₂ ⊕ Fin m ↦ S (D ω) (Z ω k).2 (Z ω k).1)
    {S0 : 𝒟 → (Fin n₂ ⊕ Fin m → 𝒳) → Finset (Fin n₂ ⊕ Fin m)}
    (hS0_meas : Measurable fun x : 𝒟 × (Fin n₂ ⊕ Fin m → 𝒳) ↦ S0 x.1 x.2)
    (hS0_perm : IsPermPreservingSel S0)
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hq_meas : ∀ (Scal : Finset (Fin n₂)) (i : Fin m),
      Measurable fun ω ↦ adjustedPValue ℐ
        (preprocessedPValue Scal (S (D ω)) (fun j ↦ (Z ω (Sum.inl j)).1)
          (fun j ↦ (Z ω (Sum.inl j)).2) (Z ω (Sum.inr i)).1))
    (hΨ_meas : ∀ (n' m' : ℕ), n' ≤ n₂ → m' ≤ m → ∀ i j : Fin m', j ≠ i →
      ∀ k : Fin (n' + 1),
      Measurable fun w : {w : FullCalibCondSpace n' 𝒴 i //
          ∀ r, ∃ d x, w.2 r = fun y ↦ S d y x} ↦
        adjustedPValue ℐ (fullCalibPsi n' i (((k.1 + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) w.1 j)) :
    selectiveFCR μ
      (fun ω ↦ infoSCOPProc
        (calPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
        (testPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
        ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1)
        (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1)
        α)
      (fun ω i ↦ (Z ω (Sum.inr i)).2) ≤ α := by
  classical
  let err : ∀ (Scal : Finset (Fin n₂)) (Stest : Finset (Fin m)),
      (Scal → 𝒳 × 𝒴) → (Stest → 𝒳 × 𝒴) → 𝒟 → ℝ :=
    fun Scal Stest Zcal Ztest d ↦
      let p : Stest → 𝒴 → ℝ := fun i y ↦
        fullCalibratedPValue (S d) (fun j : Scal ↦ (Zcal j).1) (fun j : Scal ↦ (Zcal j).2)
          (Ztest i).1 y
      selectiveFCP (infoSPProc ℐ p α) (fun i ↦ (Ztest i).2)
  have herr_eq : ∀ (S₀ : Finset (Fin n₂ ⊕ Fin m)) (ω : Ω),
      err (calPart S₀) (testPart S₀)
        (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω) =
      selectiveFCP (infoSCOPProc (calPart S₀) (testPart S₀) ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1) α) (fun i ↦ (Z ω (Sum.inr i)).2) := by
    intro S₀ ω
    rw [selectiveFCP_infoSCOPProc_eq]
    rfl
  have hint : ∀ S₀ : Finset (Fin n₂ ⊕ Fin m),
      Integrable (fun ω ↦ err (calPart S₀) (testPart S₀)
        (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω)) μ := by
    intro S₀
    exact integrable_selectiveFCP_infoSPProc ℐ α
      (fun i ↦ hq_meas (calPart S₀) i.1)
      (fun i ↦ measurable_preprocessedPValue_true hZ hD hS_meas (calPart S₀) i.1)
  have hcond : ∀ (S₀ : Finset (Fin n₂ ⊕ Fin m)),
      μ {ω | S0 (D ω) (fun j ↦ (Z ω j).1) = S₀} ≠ 0 →
      ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ μ →
        (∀ π : Equiv.Perm (calPart S₀ ⊕ testPart S₀),
          Measure.map (fun ω ↦
            (fun k : calPart S₀ ⊕ testPart S₀ ↦
              Z ω ((π k).elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) ν =
          Measure.map (fun ω ↦
            (fun k : calPart S₀ ⊕ testPart S₀ ↦
              Z ω (k.elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) ν) →
        ∫ ω, err (calPart S₀) (testPart S₀)
          (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω) ∂ν ≤ α := by
    intro S₀ _ ν _ hνα hν_inv
    by_cases htest : (testPart S₀).Nonempty
    · exact infoSCOP_cond_fcr_le hνα hZ hD hS_meas hinj ℐ hdown hα0 hα1 hq_meas hΨ_meas S₀
        htest hν_inv
    · rw [Finset.not_nonempty_iff_eq_empty] at htest
      have hem : ∀ ω,
          err (calPart S₀) (testPart S₀) (fun j ↦ Z ω (Sum.inl j.1))
            (fun i ↦ Z ω (Sum.inr i.1)) (D ω) = 0 := fun ω ↦ by
        refine selectiveFCP_of_sel_empty _ ?_ _
        rw [infoSPProc_sel, htest]
        exact Finset.eq_empty_of_isEmpty _
      simp_rw [hem, integral_zero]
      exact hα0
  have hmain := calibrationSplitting_error_le hZ hD hinv hS0_meas hS0_perm err hint hcond
  rw [selectiveFCR_def]
  refine (le_of_eq (integral_congr_ae (ae_of_all μ fun ω ↦ ?_))).trans hmain
  exact (herr_eq _ ω).symm

/-- Classification (`[Finite 𝒴]`) specialization of `infoSCOP_fcr_le`: all adjusted `p`-value
measurability obligations hold automatically. -/
theorem infoSCOP_fcr_le_of_finite {n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟 : Type*} [Finite 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → Fin n₂ ⊕ Fin m → 𝒳 × 𝒴} {D : Ω → 𝒟}
    (hZ : Measurable Z) (hD : Measurable D)
    (hinv : ∀ σ : Equiv.Perm (Fin n₂ ⊕ Fin m),
      Measure.map (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) μ =
        Measure.map (fun ω ↦ (Z ω, D ω)) μ)
    {S : 𝒟 → 𝒴 → 𝒳 → ℝ}
    (hS_meas : Measurable fun p : 𝒟 × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    (hinj : ∀ᵐ ω ∂μ,
      Function.Injective fun k : Fin n₂ ⊕ Fin m ↦ S (D ω) (Z ω k).2 (Z ω k).1)
    {S0 : 𝒟 → (Fin n₂ ⊕ Fin m → 𝒳) → Finset (Fin n₂ ⊕ Fin m)}
    (hS0_meas : Measurable fun x : 𝒟 × (Fin n₂ ⊕ Fin m → 𝒳) ↦ S0 x.1 x.2)
    (hS0_perm : IsPermPreservingSel S0)
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    selectiveFCR μ
      (fun ω ↦ infoSCOPProc
        (calPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
        (testPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
        ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1)
        (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1)
        α)
      (fun ω i ↦ (Z ω (Sum.inr i)).2) ≤ α := by
  refine infoSCOP_fcr_le hZ hD hinv hS_meas hinj hS0_meas hS0_perm ℐ hdown hα0 hα1
    (fun Scal i ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
      measurable_preprocessedPValue_at hZ hD hS_meas Scal i y)
    (fun _ _ _ _ _ _ hj k ↦ measurable_fullCalibPsi_fin_of_finite ℐ hdown hj _)

private theorem inv_of_iid_split {n₁ n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟_train : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟_train]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_all : Ω → Fin n₁ ⊕ (Fin n₂ ⊕ Fin m) → 𝒳 × 𝒴} {D_train : Ω → 𝒟_train}
    (hZ_meas : Measurable Z_all) (hD_meas : Measurable D_train)
    (h_indep : iIndepFun (fun k ω ↦ Z_all ω k) μ)
    (h_ident : ∀ k l : Fin n₁ ⊕ (Fin n₂ ⊕ Fin m),
      IdentDistrib (fun ω ↦ Z_all ω k) (fun ω ↦ Z_all ω l) μ μ)
    (h_train : IndepFun Z_all D_train μ) :
    let Z : Ω → Fin n₂ ⊕ Fin m → 𝒳 × 𝒴 := fun ω k ↦ Z_all ω (Sum.inr k)
    let D : Ω → 𝒟_train × (Fin n₁ → 𝒳 × 𝒴) := fun ω ↦ (D_train ω, fun j ↦ Z_all ω (Sum.inl j))
    ∀ σ : Equiv.Perm (Fin n₂ ⊕ Fin m),
      Measure.map (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) μ =
        Measure.map (fun ω ↦ (Z ω, D ω)) μ := by
  intro Z D σ
  let Z₁ : Ω → Fin n₁ → 𝒳 × 𝒴 := fun ω j ↦ Z_all ω (Sum.inl j)
  have hZ1_meas : Measurable Z₁ :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply (Sum.inl j)).comp hZ_meas
  have hZ2_meas : Measurable Z :=
    Measurable.of_eval fun k ↦ (measurable_pi_apply (Sum.inr k)).comp hZ_meas
  have hD_prod_meas : Measurable D := hD_meas.prodMk hZ1_meas
  have hZ2_exch : IsExchangeable Z μ :=
    IsExchangeable.of_iIndepFun_of_identDistrib
      (h_indep.precomp Sum.inr_injective) (fun k l ↦ h_ident (Sum.inr k) (Sum.inr l))
  have hZ12_indep : IndepFun Z₁ Z μ := by
    have hdisj : Disjoint (Set.range (Sum.inl : Fin n₁ → Fin n₁ ⊕ (Fin n₂ ⊕ Fin m)))
        (Set.range (Sum.inr : Fin n₂ ⊕ Fin m → Fin n₁ ⊕ (Fin n₂ ⊕ Fin m))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨j, rfl⟩ ⟨k, hk⟩
      exact Sum.inl_ne_inr hk.symm
    have hset := h_indep.indepFun_set _ _ hdisj (fun k ↦ (measurable_pi_apply k).comp hZ_meas)
    exact hset.comp
      (Measurable.of_eval fun j ↦ measurable_pi_apply ⟨Sum.inl j, Set.mem_range_self j⟩)
      (Measurable.of_eval fun k ↦ measurable_pi_apply ⟨Sum.inr k, Set.mem_range_self k⟩)
  have hDZ1_indep : IndepFun D_train Z₁ μ := by
    let π₁ : (Fin n₁ ⊕ (Fin n₂ ⊕ Fin m) → 𝒳 × 𝒴) → (Fin n₁ → 𝒳 × 𝒴) := fun z j ↦ z (Sum.inl j)
    have hπ₁ : Measurable π₁ := Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inl j)
    exact h_train.symm.comp measurable_id hπ₁
  have hD_map : Measure.map D μ = (Measure.map D_train μ).prod (Measure.map Z₁ μ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hD_meas.aemeasurable hZ1_meas.aemeasurable).mp
      hDZ1_indep
  have hZD_indep : IndepFun Z D μ := by
    refine IndepFun.symm ?_
    rw [indepFun_iff_map_prod_eq_prod_map_map hD_prod_meas.aemeasurable hZ2_meas.aemeasurable]
    let ψ : (Fin n₁ ⊕ (Fin n₂ ⊕ Fin m) → 𝒳 × 𝒴) →
        (Fin n₁ → 𝒳 × 𝒴) × (Fin n₂ ⊕ Fin m → 𝒳 × 𝒴) :=
      fun z ↦ (fun j ↦ z (Sum.inl j), fun k ↦ z (Sum.inr k))
    have hψ : Measurable ψ :=
      (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inl j)).prodMk
        (Measurable.of_eval fun k ↦ measurable_pi_apply (Sum.inr k))
    let φ : 𝒟_train × ((Fin n₁ → 𝒳 × 𝒴) × (Fin n₂ ⊕ Fin m → 𝒳 × 𝒴)) →
        (𝒟_train × (Fin n₁ → 𝒳 × 𝒴)) × (Fin n₂ ⊕ Fin m → 𝒳 × 𝒴) :=
      fun p ↦ ((p.1, p.2.1), p.2.2)
    have hφ : Measurable φ :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)
    have hprod1 : Measure.map (fun ω ↦ (D_train ω, Z_all ω)) μ =
        (Measure.map D_train μ).prod (Measure.map Z_all μ) :=
      (indepFun_iff_map_prod_eq_prod_map_map hD_meas.aemeasurable hZ_meas.aemeasurable).mp
        h_train.symm
    have hprod2 : Measure.map ψ (Measure.map Z_all μ) =
        (Measure.map Z₁ μ).prod (Measure.map Z μ) := by
      rw [Measure.map_map hψ hZ_meas]
      exact (indepFun_iff_map_prod_eq_prod_map_map hZ1_meas.aemeasurable hZ2_meas.aemeasurable).mp
        hZ12_indep
    have h_comp : (fun ω ↦ (D ω, Z ω)) =
        (φ ∘ Prod.map id ψ) ∘ (fun ω ↦ (D_train ω, Z_all ω)) := rfl
    have h_assoc : Measure.map φ
        ((Measure.map D_train μ).prod ((Measure.map Z₁ μ).prod (Measure.map Z μ))) =
        ((Measure.map D_train μ).prod (Measure.map Z₁ μ)).prod (Measure.map Z μ) := by
      change Measure.map (MeasurableEquiv.prodAssoc ..).symm _ = _
      exact (MeasureTheory.measurePreserving_prodAssoc (Measure.map D_train μ)
        (Measure.map Z₁ μ) (Measure.map Z μ)).symm.map_eq
    have hmap_comp : Measure.map (fun ω ↦ (D ω, Z ω)) μ =
        Measure.map (φ ∘ Prod.map id ψ) (Measure.map (fun ω ↦ (D_train ω, Z_all ω)) μ) := by
      rw [Measure.map_map (hφ.comp (measurable_id.prodMap hψ)) (hD_meas.prodMk hZ_meas)]
      rfl
    have hZ_prob : IsProbabilityMeasure (Measure.map Z_all μ) :=
      Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable |>.mpr inferInstance
    rw [hmap_comp, hprod1, ← Measure.map_map hφ (measurable_id.prodMap hψ),
      ← Measure.map_prod_map _ _ measurable_id hψ, Measure.map_id, hprod2, h_assoc, hD_map]
  let permZ : (Fin n₂ ⊕ Fin m → 𝒳 × 𝒴) → (Fin n₂ ⊕ Fin m → 𝒳 × 𝒴) := fun z j ↦ z (σ j)
  have hpermZ : Measurable permZ := Measurable.of_eval fun j ↦ measurable_pi_apply (σ j)
  have hcomp_perm : (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) =
      (Prod.map permZ id) ∘ (fun ω ↦ (Z ω, D ω)) := rfl
  have hmap_ZD : Measure.map (fun ω ↦ (Z ω, D ω)) μ =
      (Measure.map Z μ).prod (Measure.map D μ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ2_meas.aemeasurable hD_prod_meas.aemeasurable).mp
      hZD_indep
  have hD_prob : IsProbabilityMeasure (Measure.map D μ) :=
    Measure.isProbabilityMeasure_map_iff hD_prod_meas.aemeasurable |>.mpr inferInstance
  have hperm_eq : Measure.map (permZ ∘ Z) μ = Measure.map Z μ := hZ2_exch σ
  rw [hcomp_perm, ← Measure.map_map (hpermZ.prodMap measurable_id) (hZ2_meas.prodMk hD_prod_meas),
    hmap_ZD, ← Measure.map_prod_map _ _ hpermZ measurable_id, Measure.map_id,
    Measure.map_map hpermZ hZ2_meas, hperm_eq]

/-- i.i.d. specialization of `infoSCOP_fcr_le`: given independent training data `D_train` and
i.i.d. split calibration + test sample `Z_all : Fin n₁ ⊕ (Fin n₂ ⊕ Fin m) → 𝒳 × 𝒴` (`n₁ + n₂`
calibration examples plus `m` test examples), `InfoSCOP` controls the FCR at level `α`. -/
theorem infoSCOP_iid_fcr_le {n₁ n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟_train : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟_train]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_all : Ω → Fin n₁ ⊕ (Fin n₂ ⊕ Fin m) → 𝒳 × 𝒴} {D_train : Ω → 𝒟_train}
    (hZ_meas : Measurable Z_all) (hD_meas : Measurable D_train)
    (h_indep : iIndepFun (fun k ω ↦ Z_all ω k) μ)
    (h_ident : ∀ k l : Fin n₁ ⊕ (Fin n₂ ⊕ Fin m),
      IdentDistrib (fun ω ↦ Z_all ω k) (fun ω ↦ Z_all ω l) μ μ)
    (h_train : IndepFun Z_all D_train μ)
    {S : 𝒟_train × (Fin n₁ → 𝒳 × 𝒴) → 𝒴 → 𝒳 → ℝ}
    (hS_meas : Measurable fun p : (𝒟_train × (Fin n₁ → 𝒳 × 𝒴)) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    (hinj : ∀ᵐ ω ∂μ,
      Function.Injective fun k : Fin n₂ ⊕ Fin m ↦
        S (D_train ω, fun j ↦ Z_all ω (Sum.inl j))
          (Z_all ω (Sum.inr k)).2 (Z_all ω (Sum.inr k)).1)
    {S0 : 𝒟_train × (Fin n₁ → 𝒳 × 𝒴) → (Fin n₂ ⊕ Fin m → 𝒳) → Finset (Fin n₂ ⊕ Fin m)}
    (hS0_meas : Measurable fun x : (𝒟_train × (Fin n₁ → 𝒳 × 𝒴)) × (Fin n₂ ⊕ Fin m → 𝒳) ↦
      S0 x.1 x.2)
    (hS0_perm : IsPermPreservingSel S0)
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hq_meas : ∀ (Scal : Finset (Fin n₂)) (i : Fin m),
      Measurable fun ω ↦ adjustedPValue ℐ
        (preprocessedPValue Scal (S (D_train ω, fun j ↦ Z_all ω (Sum.inl j)))
          (fun j ↦ (Z_all ω (Sum.inr (Sum.inl j))).1)
          (fun j ↦ (Z_all ω (Sum.inr (Sum.inl j))).2)
          (Z_all ω (Sum.inr (Sum.inr i))).1))
    (hΨ_meas : ∀ (n' m' : ℕ), n' ≤ n₂ → m' ≤ m → ∀ i j : Fin m', j ≠ i →
      ∀ k : Fin (n' + 1),
      Measurable fun w : {w : FullCalibCondSpace n' 𝒴 i //
          ∀ r, ∃ d x, w.2 r = fun y ↦ S d y x} ↦
        adjustedPValue ℐ (fullCalibPsi n' i (((k.1 + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) w.1 j)) :
    selectiveFCR μ
      (fun ω ↦ infoSCOPProc
        (calPart (S0 (D_train ω, fun j ↦ Z_all ω (Sum.inl j))
          (fun k ↦ (Z_all ω (Sum.inr k)).1)))
        (testPart (S0 (D_train ω, fun j ↦ Z_all ω (Sum.inl j))
          (fun k ↦ (Z_all ω (Sum.inr k)).1)))
        ℐ (S (D_train ω, fun j ↦ Z_all ω (Sum.inl j)))
        (fun j ↦ (Z_all ω (Sum.inr (Sum.inl j))).1)
        (fun j ↦ (Z_all ω (Sum.inr (Sum.inl j))).2)
        (fun i ↦ (Z_all ω (Sum.inr (Sum.inr i))).1)
        α)
      (fun ω i ↦ (Z_all ω (Sum.inr (Sum.inr i))).2) ≤ α :=
  infoSCOP_fcr_le
    (Z := fun ω k ↦ Z_all ω (Sum.inr k))
    (D := fun ω ↦ (D_train ω, fun j ↦ Z_all ω (Sum.inl j)))
    (Measurable.of_eval fun k ↦ (measurable_pi_apply (Sum.inr k)).comp hZ_meas)
    (hD_meas.prodMk (Measurable.of_eval fun j ↦ (measurable_pi_apply (Sum.inl j)).comp hZ_meas))
    (inv_of_iid_split hZ_meas hD_meas h_indep h_ident h_train)
    hS_meas hinj hS0_meas hS0_perm ℐ hdown hα0 hα1 hq_meas hΨ_meas

/-- Classification (`[Finite 𝒴]`) i.i.d. specialization of `infoSCOP_iid_fcr_le`. -/
theorem infoSCOP_iid_fcr_le_of_finite {n₁ n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟_train : Type*} [Finite 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟_train]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_all : Ω → Fin n₁ ⊕ (Fin n₂ ⊕ Fin m) → 𝒳 × 𝒴} {D_train : Ω → 𝒟_train}
    (hZ_meas : Measurable Z_all) (hD_meas : Measurable D_train)
    (h_indep : iIndepFun (fun k ω ↦ Z_all ω k) μ)
    (h_ident : ∀ k l : Fin n₁ ⊕ (Fin n₂ ⊕ Fin m),
      IdentDistrib (fun ω ↦ Z_all ω k) (fun ω ↦ Z_all ω l) μ μ)
    (h_train : IndepFun Z_all D_train μ)
    {S : 𝒟_train × (Fin n₁ → 𝒳 × 𝒴) → 𝒴 → 𝒳 → ℝ}
    (hS_meas : Measurable fun p : (𝒟_train × (Fin n₁ → 𝒳 × 𝒴)) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    (hinj : ∀ᵐ ω ∂μ,
      Function.Injective fun k : Fin n₂ ⊕ Fin m ↦
        S (D_train ω, fun j ↦ Z_all ω (Sum.inl j))
          (Z_all ω (Sum.inr k)).2 (Z_all ω (Sum.inr k)).1)
    {S0 : 𝒟_train × (Fin n₁ → 𝒳 × 𝒴) → (Fin n₂ ⊕ Fin m → 𝒳) → Finset (Fin n₂ ⊕ Fin m)}
    (hS0_meas : Measurable fun x : (𝒟_train × (Fin n₁ → 𝒳 × 𝒴)) × (Fin n₂ ⊕ Fin m → 𝒳) ↦
      S0 x.1 x.2)
    (hS0_perm : IsPermPreservingSel S0)
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    selectiveFCR μ
      (fun ω ↦ infoSCOPProc
        (calPart (S0 (D_train ω, fun j ↦ Z_all ω (Sum.inl j))
          (fun k ↦ (Z_all ω (Sum.inr k)).1)))
        (testPart (S0 (D_train ω, fun j ↦ Z_all ω (Sum.inl j))
          (fun k ↦ (Z_all ω (Sum.inr k)).1)))
        ℐ (S (D_train ω, fun j ↦ Z_all ω (Sum.inl j)))
        (fun j ↦ (Z_all ω (Sum.inr (Sum.inl j))).1)
        (fun j ↦ (Z_all ω (Sum.inr (Sum.inl j))).2)
        (fun i ↦ (Z_all ω (Sum.inr (Sum.inr i))).1)
        α)
      (fun ω i ↦ (Z_all ω (Sum.inr (Sum.inr i))).2) ≤ α :=
  infoSCOP_fcr_le_of_finite
    (Z := fun ω k ↦ Z_all ω (Sum.inr k))
    (D := fun ω ↦ (D_train ω, fun j ↦ Z_all ω (Sum.inl j)))
    (Measurable.of_eval fun k ↦ (measurable_pi_apply (Sum.inr k)).comp hZ_meas)
    (hD_meas.prodMk (Measurable.of_eval fun j ↦ (measurable_pi_apply (Sum.inl j)).comp hZ_meas))
    (inv_of_iid_split hZ_meas hD_meas h_indep h_ident h_train)
    hS_meas hinj hS0_meas hS0_perm ℐ hdown hα0 hα1

private theorem selectiveFCP_postProcess_infoSCOPProc_eq {n₂ m : ℕ} {𝒳 𝒴 : Type*}
    (Scal : Finset (Fin n₂)) (Stest : Finset (Fin m)) (ℐ : Set (Set 𝒴)) (S : 𝒴 → 𝒳 → ℝ)
    (X₂ : Fin n₂ → 𝒳) (Y₂ : Fin n₂ → 𝒴) (Xtest : Fin m → 𝒳) (Ytest : Fin m → 𝒴) (α : ℝ)
    (y₀ : Fin m → 𝒴) :
    selectiveFCP (postProcessClassif y₀ (infoSCOPProc Scal Stest ℐ S X₂ Y₂ Xtest α)) Ytest =
      selectiveFCP (postProcessClassif (fun i : Stest ↦ y₀ i.1)
        (infoSCOPSubProc Scal Stest ℐ S X₂ Y₂ Xtest α)) (fun i : Stest ↦ Ytest i.1) := by
  classical
  rw [selectiveFCP_def, selectiveFCP_def]
  have hsel1 : (postProcessClassif y₀ (infoSCOPProc Scal Stest ℐ S X₂ Y₂ Xtest α)).sel =
      (infoSCOPSubProc Scal Stest ℐ S X₂ Y₂ Xtest α).sel.map (Function.Embedding.subtype _) := rfl
  have hsel2 : (postProcessClassif (fun i : Stest ↦ y₀ i.1)
      (infoSCOPSubProc Scal Stest ℐ S X₂ Y₂ Xtest α)).sel =
      (infoSCOPSubProc Scal Stest ℐ S X₂ Y₂ Xtest α).sel := rfl
  rw [hsel1, hsel2, Finset.card_map]
  congr 2
  refine (Finset.card_bij (fun (j : Stest) _ ↦ j.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_).symm
  · intro j hj
    have hj' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hj
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_map_of_mem (Function.Embedding.subtype _) hj'.1, hj'.2⟩
  · intro i hi
    have hi' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi'.1
    exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hj, hi'.2⟩, rfl⟩

/-- Post-processed classification variant of `infoSCOP_fcr_le_of_finite`: replacing empty
prediction sets via `postProcessClassif` preserves FCR control at level `α`. -/
theorem infoSCOP_postProcessClassif_fcr_le {n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟 : Type*} [Finite 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    [MeasurableSpace 𝒟] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → Fin n₂ ⊕ Fin m → 𝒳 × 𝒴} {D : Ω → 𝒟}
    (hZ : Measurable Z) (hD : Measurable D)
    (hinv : ∀ σ : Equiv.Perm (Fin n₂ ⊕ Fin m),
      Measure.map (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) μ =
        Measure.map (fun ω ↦ (Z ω, D ω)) μ)
    {S : 𝒟 → 𝒴 → 𝒳 → ℝ}
    (hS_meas : Measurable fun p : 𝒟 × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    (hinj : ∀ᵐ ω ∂μ,
      Function.Injective fun k : Fin n₂ ⊕ Fin m ↦ S (D ω) (Z ω k).2 (Z ω k).1)
    {S0 : 𝒟 → (Fin n₂ ⊕ Fin m → 𝒳) → Finset (Fin n₂ ⊕ Fin m)}
    (hS0_meas : Measurable fun x : 𝒟 × (Fin n₂ ⊕ Fin m → 𝒳) ↦ S0 x.1 x.2)
    (hS0_perm : IsPermPreservingSel S0)
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (y₀ : Ω → Fin m → 𝒴) (hy₀_meas : ∀ i, Measurable fun ω ↦ y₀ ω i) :
    selectiveFCR μ
      (fun ω ↦ postProcessClassif (y₀ ω)
        (infoSCOPProc
          (calPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
          (testPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
          ℐ (S (D ω))
          (fun j ↦ (Z ω (Sum.inl j)).1)
          (fun j ↦ (Z ω (Sum.inl j)).2)
          (fun i ↦ (Z ω (Sum.inr i)).1)
          α))
      (fun ω i ↦ (Z ω (Sum.inr i)).2) ≤ α := by
  classical
  let sel : Ω → Finset (Fin n₂ ⊕ Fin m) := fun ω ↦ S0 (D ω) (fun j ↦ (Z ω j).1)
  have hX_meas : Measurable fun ω (j : Fin n₂ ⊕ Fin m) ↦ (Z ω j).1 :=
    Measurable.of_eval fun j ↦ measurable_fst.comp ((measurable_pi_apply j).comp hZ)
  have hsel_meas : Measurable sel := hS0_meas.comp (hD.prodMk hX_meas)
  have hE_meas : ∀ S₀ : Finset (Fin n₂ ⊕ Fin m), MeasurableSet {ω | sel ω = S₀} := fun S₀ ↦
    (measurableSet_singleton S₀).preimage hsel_meas
  let f_post : Finset (Fin n₂ ⊕ Fin m) → Ω → ℝ := fun S₀ ω ↦
    selectiveFCP (postProcessClassif (y₀ ω) (infoSCOPProc (calPart S₀) (testPart S₀) ℐ (S (D ω))
      (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
      (fun i ↦ (Z ω (Sum.inr i)).1) α)) (fun i ↦ (Z ω (Sum.inr i)).2)
  let f_raw : Finset (Fin n₂ ⊕ Fin m) → Ω → ℝ := fun S₀ ω ↦
    selectiveFCP (infoSCOPProc (calPart S₀) (testPart S₀) ℐ (S (D ω))
      (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
      (fun i ↦ (Z ω (Sum.inr i)).1) α) (fun i ↦ (Z ω (Sum.inr i)).2)
  have hpost_int : ∀ S₀, Integrable (f_post S₀) μ := fun S₀ ↦ by
    let p_sub : Ω → testPart S₀ → 𝒴 → ℝ := fun ω i y ↦
      preprocessedPValue (calPart S₀) (S (D ω)) (fun j ↦ (Z ω (Sum.inl j)).1)
        (fun j ↦ (Z ω (Sum.inl j)).2) (Z ω (Sum.inr i.1)).1 y
    let y₀_sub : Ω → testPart S₀ → 𝒴 := fun ω i ↦ y₀ ω i.1
    let Y_sub : Ω → testPart S₀ → 𝒴 := fun ω i ↦ (Z ω (Sum.inr i.1)).2
    have h_eq : f_post S₀ =
        fun ω ↦ selectiveFCP (postProcessClassif (y₀_sub ω) (infoSPProc ℐ (p_sub ω) α))
          (Y_sub ω) := by
      ext ω
      exact selectiveFCP_postProcess_infoSCOPProc_eq (calPart S₀) (testPart S₀) ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1) (fun i ↦ (Z ω (Sum.inr i)).2) α (y₀ ω)
    have hmeas : Measurable (f_post S₀) := by
      rw [h_eq]
      exact measurable_selectiveFCP_postProcess_infoSPProc (p := p_sub) (Y := Y_sub) ℐ hdown
        (fun i y ↦ measurable_preprocessedPValue_at hZ hD hS_meas (calPart S₀) i.1 y)
        (fun i ↦ measurable_snd.comp ((measurable_pi_apply (Sum.inr i.1)).comp hZ))
        α y₀_sub (fun i ↦ hy₀_meas i.1)
    exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ by
      rw [Real.norm_of_nonneg (selectiveFCP_nonneg _ _)]; exact selectiveFCP_le_one _ _)
  have hraw_int : ∀ S₀, Integrable (f_raw S₀) μ := fun S₀ ↦ by
    have h_eq : f_raw S₀ = fun ω ↦ selectiveFCP
        (infoSPProc ℐ (fun (i : testPart S₀) y ↦ preprocessedPValue (calPart S₀) (S (D ω))
          (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2) (Z ω (Sum.inr i.1)).1 y)
          α) (fun i : testPart S₀ ↦ (Z ω (Sum.inr i.1)).2) := by
      ext ω
      exact selectiveFCP_infoSCOPProc_eq (calPart S₀) (testPart S₀) ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1) (fun i ↦ (Z ω (Sum.inr i)).2) α
    rw [h_eq]
    exact integrable_selectiveFCP_infoSPProc ℐ α
      (fun i ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
        measurable_preprocessedPValue_at hZ hD hS_meas (calPart S₀) i.1 y)
      (fun i ↦ measurable_preprocessedPValue_true hZ hD hS_meas (calPart S₀) i.1)
  have hint_all_post : Integrable (fun ω ↦ f_post (sel ω) ω) μ :=
    integrable_sum_indicator_sel sel hsel_meas f_post hpost_int
  have hint_all_raw : Integrable (fun ω ↦ f_raw (sel ω) ω) μ :=
    integrable_sum_indicator_sel sel hsel_meas f_raw hraw_int
  have hmono : selectiveFCR μ
      (fun ω ↦ postProcessClassif (y₀ ω)
        (infoSCOPProc (calPart (sel ω)) (testPart (sel ω)) ℐ (S (D ω))
          (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
          (fun i ↦ (Z ω (Sum.inr i)).1) α))
      (fun ω i ↦ (Z ω (Sum.inr i)).2) ≤
      selectiveFCR μ
      (fun ω ↦ infoSCOPProc (calPart (sel ω)) (testPart (sel ω)) ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1) α)
      (fun ω i ↦ (Z ω (Sum.inr i)).2) := by
    rw [selectiveFCR_def, selectiveFCR_def]
    exact integral_mono hint_all_post hint_all_raw fun ω ↦
      selectiveFCP_postProcessClassif_le (y₀ ω) _ _
  exact hmono.trans (infoSCOP_fcr_le_of_finite hZ hD hinv hS_meas hinj hS0_meas hS0_perm
    ℐ hdown hα0 hα1)

/-- Finite-sample informative FDR control for `InfoSCOP`: under the hypotheses of
`infoSCOP_fcr_le` with `α ∈ (0, 1)`, measurable null set `⋃₀ ℐ`, and a.s. right-continuity on
the initially selected test examples, `InfoSCOP` controls informative FDR at level `α`. -/
theorem infoSCOP_fdr_le {n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → Fin n₂ ⊕ Fin m → 𝒳 × 𝒴} {D : Ω → 𝒟}
    (hZ : Measurable Z) (hD : Measurable D)
    (hinv : ∀ σ : Equiv.Perm (Fin n₂ ⊕ Fin m),
      Measure.map (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) μ =
        Measure.map (fun ω ↦ (Z ω, D ω)) μ)
    {S : 𝒟 → 𝒴 → 𝒳 → ℝ}
    (hS_meas : Measurable fun p : 𝒟 × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    (hinj : ∀ᵐ ω ∂μ,
      Function.Injective fun k : Fin n₂ ⊕ Fin m ↦ S (D ω) (Z ω k).2 (Z ω k).1)
    {S0 : 𝒟 → (Fin n₂ ⊕ Fin m → 𝒳) → Finset (Fin n₂ ⊕ Fin m)}
    (hS0_meas : Measurable fun x : 𝒟 × (Fin n₂ ⊕ Fin m → 𝒳) ↦ S0 x.1 x.2)
    (hS0_perm : IsPermPreservingSel S0)
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsU_meas : MeasurableSet (⋃₀ ℐ))
    (hrc : ∀ᵐ ω ∂μ, ∀ i ∈ testPart (S0 (D ω) (fun j ↦ (Z ω j).1)),
      IsRightContInformativeAt ℐ
        (preprocessedPValue (calPart (S0 (D ω) (fun j ↦ (Z ω j).1))) (S (D ω))
          (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
          (Z ω (Sum.inr i)).1))
    (hq_meas : ∀ (Scal : Finset (Fin n₂)) (i : Fin m),
      Measurable fun ω ↦ adjustedPValue ℐ
        (preprocessedPValue Scal (S (D ω)) (fun j ↦ (Z ω (Sum.inl j)).1)
          (fun j ↦ (Z ω (Sum.inl j)).2) (Z ω (Sum.inr i)).1))
    (hΨ_meas : ∀ (n' m' : ℕ), n' ≤ n₂ → m' ≤ m → ∀ i j : Fin m', j ≠ i →
      ∀ k : Fin (n' + 1),
      Measurable fun w : {w : FullCalibCondSpace n' 𝒴 i //
          ∀ r, ∃ d x, w.2 r = fun y ↦ S d y x} ↦
        adjustedPValue ℐ (fullCalibPsi n' i (((k.1 + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) w.1 j)) :
    informativeFDR μ ℐ
      (fun ω ↦ (infoSCOPProc
        (calPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
        (testPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
        ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1)
        (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1)
        α).sel)
      (fun ω i ↦ (Z ω (Sum.inr i)).2) ≤ α := by
  classical
  let sel : Ω → Finset (Fin n₂ ⊕ Fin m) := fun ω ↦ S0 (D ω) (fun j ↦ (Z ω j).1)
  have hX_meas : Measurable fun ω (j : Fin n₂ ⊕ Fin m) ↦ (Z ω j).1 :=
    Measurable.of_eval fun j ↦ measurable_fst.comp ((measurable_pi_apply j).comp hZ)
  have hsel_meas : Measurable sel := hS0_meas.comp (hD.prodMk hX_meas)
  have hE_meas : ∀ S₀ : Finset (Fin n₂ ⊕ Fin m), MeasurableSet {ω | sel ω = S₀} := fun S₀ ↦
    (measurableSet_singleton S₀).preimage hsel_meas
  have hnull_meas : ∀ i : Fin m, MeasurableSet {ω | (Z ω (Sum.inr i)).2 ∉ ⋃₀ ℐ} := fun i ↦
    (hsU_meas.preimage (measurable_snd.comp ((measurable_pi_apply (Sum.inr i)).comp hZ))).compl
  have hinf : ∀ᵐ ω ∂μ,
      (infoSCOPProc (calPart (sel ω)) (testPart (sel ω)) ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1) α).IsInformative ℐ :=
    hrc.mono fun ω hω ↦ infoSCOPProc_isInformative _ _ ℐ _ _ _ _ hα0 hα1 hdown hω
  let f_fdp : Finset (Fin n₂ ⊕ Fin m) → Ω → ℝ := fun S₀ ω ↦
    informativeFDP ℐ
      (infoSCOPSubProc (calPart S₀) (testPart S₀) ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1) α).sel
      (fun i : testPart S₀ ↦ (Z ω (Sum.inr i.1)).2)
  let f_fcp : Finset (Fin n₂ ⊕ Fin m) → Ω → ℝ := fun S₀ ω ↦
    selectiveFCP
      (infoSCOPSubProc (calPart S₀) (testPart S₀) ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1) α)
      (fun i : testPart S₀ ↦ (Z ω (Sum.inr i.1)).2)
  have hfdp_int_S : ∀ S₀, Integrable (f_fdp S₀) μ := fun S₀ ↦
    integrable_informativeFDP_infoSPSelection (μ := μ) ℐ α
      (fun i ↦ hq_meas (calPart S₀) i.1) (fun i ↦ hnull_meas i.1)
  have hfcp_int_S : ∀ S₀, Integrable (f_fcp S₀) μ := fun S₀ ↦
    integrable_selectiveFCP_infoSPProc (μ := μ) ℐ α
      (fun i ↦ hq_meas (calPart S₀) i.1)
      (fun i ↦ measurable_preprocessedPValue_true hZ hD hS_meas (calPart S₀) i.1)
  have hintFDP : Integrable (fun ω ↦ informativeFDP ℐ
      (infoSCOPProc (calPart (sel ω)) (testPart (sel ω)) ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1) α).sel
      (fun i ↦ (Z ω (Sum.inr i)).2)) μ := by
    have h_eq : (fun ω ↦ informativeFDP ℐ
          (infoSCOPProc (calPart (sel ω)) (testPart (sel ω)) ℐ (S (D ω))
            (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
            (fun i ↦ (Z ω (Sum.inr i)).1) α).sel
          (fun i ↦ (Z ω (Sum.inr i)).2)) =
        fun ω ↦ f_fdp (sel ω) ω := by
      ext ω; exact informativeFDP_infoSCOPProc_eq ..
    rw [h_eq]
    exact integrable_sum_indicator_sel sel hsel_meas f_fdp hfdp_int_S
  have hintFCP : Integrable (fun ω ↦ selectiveFCP
      (infoSCOPProc (calPart (sel ω)) (testPart (sel ω)) ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1) α)
      (fun i ↦ (Z ω (Sum.inr i)).2)) μ := by
    have h_eq : (fun ω ↦ selectiveFCP
          (infoSCOPProc (calPart (sel ω)) (testPart (sel ω)) ℐ (S (D ω))
            (fun j ↦ (Z ω (Sum.inl j)).1) (fun j ↦ (Z ω (Sum.inl j)).2)
            (fun i ↦ (Z ω (Sum.inr i)).1) α)
          (fun i ↦ (Z ω (Sum.inr i)).2)) =
        fun ω ↦ f_fcp (sel ω) ω := by
      ext ω; exact selectiveFCP_infoSCOPProc_eq ..
    rw [h_eq]
    exact integrable_sum_indicator_sel sel hsel_meas f_fcp hfcp_int_S
  exact (informativeFDR_le_selectiveFCR ℐ _ _ hinf hintFDP hintFCP).trans
    (infoSCOP_fcr_le hZ hD hinv hS_meas hinj hS0_meas hS0_perm ℐ hdown hα0.le hα1 hq_meas hΨ_meas)

/-- Classification (`[Finite 𝒴]`) specialization of `infoSCOP_fdr_le`. -/
theorem infoSCOP_fdr_le_of_finite {n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟 : Type*} [Finite 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    [MeasurableSpace 𝒟] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → Fin n₂ ⊕ Fin m → 𝒳 × 𝒴} {D : Ω → 𝒟}
    (hZ : Measurable Z) (hD : Measurable D)
    (hinv : ∀ σ : Equiv.Perm (Fin n₂ ⊕ Fin m),
      Measure.map (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) μ =
        Measure.map (fun ω ↦ (Z ω, D ω)) μ)
    {S : 𝒟 → 𝒴 → 𝒳 → ℝ}
    (hS_meas : Measurable fun p : 𝒟 × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    (hinj : ∀ᵐ ω ∂μ,
      Function.Injective fun k : Fin n₂ ⊕ Fin m ↦ S (D ω) (Z ω k).2 (Z ω k).1)
    {S0 : 𝒟 → (Fin n₂ ⊕ Fin m → 𝒳) → Finset (Fin n₂ ⊕ Fin m)}
    (hS0_meas : Measurable fun x : 𝒟 × (Fin n₂ ⊕ Fin m → 𝒳) ↦ S0 x.1 x.2)
    (hS0_perm : IsPermPreservingSel S0)
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    informativeFDR μ ℐ
      (fun ω ↦ (infoSCOPProc
        (calPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
        (testPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
        ℐ (S (D ω))
        (fun j ↦ (Z ω (Sum.inl j)).1)
        (fun j ↦ (Z ω (Sum.inl j)).2)
        (fun i ↦ (Z ω (Sum.inr i)).1)
        α).sel)
      (fun ω i ↦ (Z ω (Sum.inr i)).2) ≤ α := by
  refine infoSCOP_fdr_le hZ hD hinv hS_meas hinj hS0_meas hS0_perm ℐ hdown hα0 hα1
    MeasurableSet.of_discrete
    (ae_of_all μ fun _ _ _ ↦ isRightContInformativeAt_of_finite ℐ _)
    (fun Scal i ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
      measurable_preprocessedPValue_at hZ hD hS_meas Scal i y)
    (fun n' _ _ _ _ _ hj k ↦ measurable_fullCalibPsi_fin_of_finite ℐ hdown hj
      (((k.1 + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)))

end InfoSCOPFCRAndFDR

/-! ### 2. Concrete intended-domain joint non-vacuity witnesses -/

section Witnesses

private noncomputable def witNuY : Measure (Fin 2) :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1

private noncomputable def witNuXY : Measure (ℝ × Fin 2) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod witNuY

private abbrev WitSpace : Type :=
  (Fin (1 + 2) → ℝ) × (Fin 1 ⊕ Fin 2 → ℝ × Fin 2) × (Fin 1 → ℝ × Fin 2)

private noncomputable def witMu : Measure WitSpace :=
  (unitCubeMeasure (Fin (1 + 2))).prod
    ((Measure.pi fun _ : Fin 1 ⊕ Fin 2 ↦ witNuXY).prod
      (Measure.pi fun _ : Fin 1 ↦ witNuXY))

private def witInfo : Set (Set (Fin 2)) := {C | (0 : Fin 2) ∉ C}

private def witSAdapt (X_all : Fin (1 + 2) → ℝ) (y : Fin 2) (x : ℝ) : ℝ :=
  (if y = 0 then x else x + 2) + ∑ k : Fin (1 + 2), X_all k

private def witYDet : Fin (1 + 2) → Fin 2 := ![0, 0, 1]

private def witXIid (ω : WitSpace) (k : Fin (1 + 2)) : ℝ :=
  (ω.2.1 (finSumFinEquiv.symm k)).1

private def witYIid (ω : WitSpace) (k : Fin (1 + 2)) : Fin 2 :=
  (ω.2.1 (finSumFinEquiv.symm k)).2

private def witSScop (d : Fin 1 → ℝ × Fin 2) (y : Fin 2) (x : ℝ) : ℝ :=
  (if y = 0 then x else x + 2) + (d 0).1

private noncomputable def witS0 (d : Fin 1 → ℝ × Fin 2) (X : Fin 1 ⊕ Fin 2 → ℝ) :
    Finset (Fin 1 ⊕ Fin 2) := by
  classical
  exact Finset.univ.filter fun j ↦ (d 0).1 / 2 ≤ X j

private instance : IsProbabilityMeasure witNuY := ⟨by
  simp only [witNuY, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast (by norm_num : ((1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) : ℝ≥0) = 1)⟩

private instance : IsProbabilityMeasure witNuXY := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  exact Measure.prod.instIsProbabilityMeasure _ _

private instance : IsProbabilityMeasure witMu := by
  unfold witMu
  exact Measure.prod.instIsProbabilityMeasure _ _

private theorem witInfo_downward : IsDownwardClosed witInfo :=
  fun _ _ hsub hC h0 ↦ hC (hsub h0)

private theorem witSAdapt_inv : IsPermInvariantScore witSAdapt := fun X_all σ y x ↦ by
  simp only [witSAdapt]
  congr 1
  exact Equiv.sum_comp σ X_all

private theorem witSAdapt_meas :
    Measurable fun p : (Fin (1 + 2) → ℝ) × Fin 2 × ℝ ↦ witSAdapt p.1 p.2.1 p.2.2 := by
  refine Measurable.add ?_ (Finset.measurable_fun_sum Finset.univ fun k _ ↦
    (measurable_pi_apply k).comp measurable_fst)
  exact Measurable.ite
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
    (measurable_snd.comp measurable_snd)
    ((measurable_snd.comp measurable_snd).add_const 2)

private theorem wit_hinj_sep {κ : Type} (x : κ → ℝ) (y : κ → Fin 2) (c : ℝ)
    (hx : Function.Injective x) (hIcc : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    Function.Injective fun k ↦ (if y k = 0 then x k else x k + 2) + c := by
  intro k₁ k₂ heq
  apply hx
  have h1 := hIcc k₁
  have h2 := hIcc k₂
  have heq' : (if y k₁ = 0 then x k₁ else x k₁ + 2) =
      (if y k₂ = 0 then x k₂ else x k₂ + 2) := by linarith
  split_ifs at heq' <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem wit_Z_map :
    Measure.map (fun ω : WitSpace ↦ ω.2.1) witMu =
      Measure.pi fun _ : Fin 1 ⊕ Fin 2 ↦ witNuXY := by
  have hZD : Measure.map Prod.snd witMu =
      (Measure.pi fun _ : Fin 1 ⊕ Fin 2 ↦ witNuXY).prod
        (Measure.pi fun _ : Fin 1 ↦ witNuXY) := by
    unfold witMu
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hcomp : (fun ω : WitSpace ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_snd, hZD,
    Measure.map_fst_prod, measure_univ, one_smul]

private theorem wit_Z_exch : IsExchangeable (fun ω : WitSpace ↦ ω.2.1) witMu := by
  have hZ_meas : Measurable (fun ω : WitSpace ↦ ω.2.1) := measurable_fst.comp measurable_snd
  have hZ_ident : ∀ k l : Fin 1 ⊕ Fin 2,
      IdentDistrib (fun ω : WitSpace ↦ ω.2.1 k) (fun ω : WitSpace ↦ ω.2.1 l) witMu witMu :=
    fun k l ↦ by
      have h1 := measurePreserving_eval (fun _ : Fin 1 ⊕ Fin 2 ↦ witNuXY) k
      have h2 := measurePreserving_eval (fun _ : Fin 1 ⊕ Fin 2 ↦ witNuXY) l
      exact ⟨((measurable_pi_apply k).comp hZ_meas).aemeasurable,
        ((measurable_pi_apply l).comp hZ_meas).aemeasurable, by
        change Measure.map ((fun z ↦ z k) ∘ fun ω : WitSpace ↦ ω.2.1) witMu =
          Measure.map ((fun z ↦ z l) ∘ fun ω : WitSpace ↦ ω.2.1) witMu
        rw [← Measure.map_map (measurable_pi_apply k) hZ_meas,
          ← Measure.map_map (measurable_pi_apply l) hZ_meas, wit_Z_map, h1.map_eq, h2.map_eq]⟩
  have hZ_indep : iIndepFun (fun (k : Fin 1 ⊕ Fin 2) (ω : WitSpace) ↦ ω.2.1 k) witMu := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦
      ((measurable_pi_apply k).comp hZ_meas).aemeasurable).mpr ?_
    have h_marg : (fun k : Fin 1 ⊕ Fin 2 ↦ Measure.map (fun ω : WitSpace ↦ ω.2.1 k) witMu) =
        fun _ ↦ witNuXY := by
      funext k
      have h1 := measurePreserving_eval (fun _ : Fin 1 ⊕ Fin 2 ↦ witNuXY) k
      change Measure.map ((fun z ↦ z k) ∘ fun ω : WitSpace ↦ ω.2.1) witMu = witNuXY
      rw [← Measure.map_map (measurable_pi_apply k) hZ_meas, wit_Z_map, h1.map_eq]
    change Measure.map (fun ω : WitSpace ↦ ω.2.1) witMu =
      Measure.pi fun k : Fin 1 ⊕ Fin 2 ↦ Measure.map (fun ω : WitSpace ↦ ω.2.1 k) witMu
    rw [h_marg]
    exact wit_Z_map
  exact IsExchangeable.of_iIndepFun_of_identDistrib hZ_indep hZ_ident

private theorem wit_Z_inj_and_Icc :
    (∀ᵐ ω ∂witMu, Function.Injective (fun j : Fin 1 ⊕ Fin 2 ↦ (ω.2.1 j).1)) ∧
      (∀ᵐ ω ∂witMu, ∀ j : Fin 1 ⊕ Fin 2, (ω.2.1 j).1 ∈ Set.Icc (0 : ℝ) 1) := by
  have hZ_meas : Measurable (fun ω : WitSpace ↦ ω.2.1) := measurable_fst.comp measurable_snd
  have hmeas_X : Measurable fun (ω : WitSpace) (j : Fin 1 ⊕ Fin 2) ↦ (ω.2.1 j).1 :=
    Measurable.of_eval fun j ↦ measurable_fst.comp ((measurable_pi_apply j).comp hZ_meas)
  have hX_map_cc : Measure.map (fun (ω : WitSpace) (j : Fin 1 ⊕ Fin 2) ↦ (ω.2.1 j).1) witMu =
      unitCubeMeasure (Fin 1 ⊕ Fin 2) := by
    have hfst : Measure.map Prod.fst witNuXY = volume.restrict (Set.Icc (0 : ℝ) 1) := by
      unfold witNuXY; rw [Measure.map_fst_prod, measure_univ, one_smul]
    let proj : (Fin 1 ⊕ Fin 2 → ℝ × Fin 2) → (Fin 1 ⊕ Fin 2 → ℝ) := fun z j ↦ (z j).1
    have hproj : Measurable proj :=
      Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j)
    have hcomp : (fun (ω : WitSpace) (j : Fin 1 ⊕ Fin 2) ↦ (ω.2.1 j).1) =
        proj ∘ (fun ω : WitSpace ↦ ω.2.1) := rfl
    rw [hcomp, ← Measure.map_map hproj hZ_meas, wit_Z_map]
    simpa [proj, unitCubeMeasure_def, hfst] using Measure.pi_map_pi
      (μ := fun _ : Fin 1 ⊕ Fin 2 ↦ witNuXY) (f := fun _ ↦ Prod.fst)
      (fun _ ↦ measurable_fst.aemeasurable)
  refine ⟨ae_injective_of_map_absolutelyContinuous hmeas_X.aemeasurable
      (hX_map_cc.symm ▸ unitCubeMeasure_absolutelyContinuous_volume (Fin 1 ⊕ Fin 2)), ?_⟩
  refine (ae_map_iff hmeas_X.aemeasurable (by
    rw [show {x : Fin 1 ⊕ Fin 2 → ℝ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} =
          Set.univ.pi fun _ ↦ Set.Icc 0 1 by
            ext; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mp ?_
  rw [hX_map_cc]
  have hcompl : unitCubeMeasure (Fin 1 ⊕ Fin 2)
      (Set.univ.pi fun _ : Fin 1 ⊕ Fin 2 ↦ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      unitCubeMeasure_univ_pi]
    norm_num [Real.volume_Icc]
  rw [ae_iff]
  exact measure_mono_null (fun _ h ↦ by
    simpa only [Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_ofPred_eq] using h) hcompl

private theorem wit_iid_bounds :
    selectiveFCR witMu
        (fun ω ↦ infoSPProc witInfo (fullCalibP witSAdapt (witXIid ω) (witYIid ω)) (1 / 2))
        (fun ω i ↦ witYIid ω (testIdx i)) ≤ 1 / 2 ∧
      selectiveFCR witMu
        (fun ω ↦ infoSPProc witInfo (fullCalibP witSAdapt (witXIid ω) (witYIid ω)) (1 / 3))
        (fun ω i ↦ witYIid ω (testIdx i)) ≤ 1 / 3 ∧
      informativeFDR witMu witInfo
        (fun ω ↦ infoSPSelection witInfo (fullCalibP witSAdapt (witXIid ω) (witYIid ω)) (1 / 2))
        (fun ω i ↦ witYIid ω (testIdx i)) ≤ 1 / 2 := by
  have hZ_meas : Measurable (fun ω : WitSpace ↦ ω.2.1) := measurable_fst.comp measurable_snd
  have hXY_meas : Measurable fun ω (k : Fin (1 + 2)) ↦ (witXIid ω k, witYIid ω k) :=
    Measurable.of_eval fun k ↦ (measurable_pi_apply (finSumFinEquiv.symm k)).comp hZ_meas
  have hiid_exch : IsExchangeable (fun ω k ↦ (witXIid ω k, witYIid ω k)) witMu := fun σ ↦ by
    let σ' : Equiv.Perm (Fin 1 ⊕ Fin 2) := finSumFinEquiv.symm.permCongr σ
    let ψ : (Fin 1 ⊕ Fin 2 → ℝ × Fin 2) → (Fin (1 + 2) → ℝ × Fin 2) :=
      fun z k ↦ z (finSumFinEquiv.symm k)
    have hψ : Measurable ψ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have h1 : (fun ω k ↦ (witXIid ω (σ k), witYIid ω (σ k))) =
        ψ ∘ (fun ω j ↦ ω.2.1 (σ' j)) := by
      ext ω k <;> simp [witXIid, witYIid, ψ, σ']
    have h2 : (fun ω k ↦ (witXIid ω k, witYIid ω k)) = ψ ∘ (fun ω : WitSpace ↦ ω.2.1) := rfl
    rw [h1, h2, ← Measure.map_map hψ (measurable_comp_perm hZ_meas σ'),
      ← Measure.map_map hψ hZ_meas, wit_Z_exch σ']
  have hiid_inj : ∀ᵐ ω ∂witMu,
      Function.Injective fun k : Fin (1 + 2) ↦
        witSAdapt (witXIid ω) (witYIid ω k) (witXIid ω k) := by
    filter_upwards [wit_Z_inj_and_Icc.1, wit_Z_inj_and_Icc.2] with ω h1 h2
    exact wit_hinj_sep (witXIid ω) (witYIid ω) (∑ k, witXIid ω k)
      (h1.comp finSumFinEquiv.symm.injective) (fun k ↦ h2 (finSumFinEquiv.symm k))
  have hPsi_meas : ∀ i j : Fin 2, j ≠ i → ∀ k : Fin (1 + 1),
      Measurable fun w : FullCalibCondSpace 1 (Fin 2) i ↦
        adjustedPValue witInfo
          (fullCalibPsi 1 i (((k.1 + 1 : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ)) w j) := by
    intro i j hj k
    let u_k : ℝ := ((k.1 + 1 : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ)
    refine measurable_adjustedPValue_of_finite witInfo witInfo_downward fun y ↦ ?_
    have h_eq : (fun w : FullCalibCondSpace 1 (Fin 2) i ↦ fullCalibPsi 1 i u_k w j y) =
        fun w ↦ conformalRankTerm w.1 u_k (w.2 ⟨j, hj⟩ y) := by
      funext w
      change (if h : j = i then u_k else conformalRankTerm w.1 u_k (w.2 ⟨j, h⟩ y)) = _
      simp [hj]
    rw [h_eq]
    exact measurable_conformalRankTerm measurable_fst ((measurable_pi_apply y).comp
      ((measurable_pi_apply (⟨j, hj⟩ : {l : Fin 2 // l ≠ i})).comp measurable_snd)) u_k
  refine ⟨infoSP_fullCalib_fcr_le_of_finite (n := 1) (m := 2) (by omega) witSAdapt_inv
      witSAdapt_meas hXY_meas hiid_exch hiid_inj witInfo witInfo_downward
      (by norm_num) (by norm_num),
    infoSP_fullCalib_fcr_le_via_PRDS (n := 1) (m := 2) (by omega) witSAdapt_inv
      witSAdapt_meas hXY_meas hiid_exch hiid_inj witInfo witInfo_downward (by norm_num)
      (fun j ↦ measurable_adjustedPValue_of_finite witInfo witInfo_downward fun y ↦
        measurable_fullCalibP witSAdapt witXIid witYIid witSAdapt_meas hXY_meas j y)
      hPsi_meas,
    infoSP_fullCalib_fdr_le_of_finite (n := 1) (m := 2) (by omega) witSAdapt_inv
      witSAdapt_meas hXY_meas hiid_exch hiid_inj witInfo witInfo_downward
      (by norm_num) (by norm_num)⟩

private theorem wit_cc_bound :
    selectiveFCR witMu (fun ω ↦ infoSPProc witInfo (classCalibP witSAdapt ω.1 witYDet) (1 / 2))
      (fun _ i ↦ witYDet (testIdx i)) ≤ 1 / 2 := by
  have hfst_map : Measure.map (fun ω : WitSpace ↦ ω.1) witMu = unitCubeMeasure (Fin (1 + 2)) := by
    change Measure.map Prod.fst ((unitCubeMeasure (Fin (1 + 2))).prod _) = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hXcc_meas : Measurable (fun ω : WitSpace ↦ ω.1) := measurable_fst
  have hcc_exch : IsClassExchangeable witYDet (fun ω : WitSpace ↦ ω.1) witMu := fun σ _ ↦ by
    have h1 : (fun ω k ↦ (ω : WitSpace).1 (σ k)) =
        (fun (x : Fin (1 + 2) → ℝ) k ↦ id x (σ k)) ∘ (fun ω : WitSpace ↦ ω.1) := rfl
    rw [h1, ← Measure.map_map (measurable_comp_perm measurable_id σ) hXcc_meas, hfst_map,
      isExchangeable_id_unitCubeMeasure (Fin (1 + 2)) σ, Measure.map_id]
  have hcc_Icc : ∀ᵐ x ∂unitCubeMeasure (Fin (1 + 2)), ∀ k : Fin (1 + 2),
      x k ∈ Set.Icc (0 : ℝ) 1 := by
    have hcompl : unitCubeMeasure (Fin (1 + 2))
        (Set.univ.pi fun _ : Fin (1 + 2) ↦ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
        unitCubeMeasure_univ_pi]
      norm_num [Real.volume_Icc]
    rw [ae_iff]
    exact measure_mono_null (fun _ hω ↦ by
      simpa only [Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_ofPred_eq] using hω) hcompl
  have hcc_inj_μ : ∀ᵐ ω ∂witMu,
      Function.Injective fun k : Fin (1 + 2) ↦ witSAdapt ω.1 (witYDet k) (ω.1 k) := by
    have h1 : ∀ᵐ ω ∂witMu, Function.Injective ω.1 :=
      ae_injective_of_map_absolutelyContinuous hXcc_meas.aemeasurable
        (hfst_map.symm ▸ unitCubeMeasure_absolutelyContinuous_volume (Fin (1 + 2)))
    have h2 : ∀ᵐ ω ∂witMu, ∀ k : Fin (1 + 2), ω.1 k ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_map_iff hXcc_meas.aemeasurable
        (by rw [show {x : Fin (1 + 2) → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} =
              Set.univ.pi fun _ ↦ Set.Icc 0 1 by
                ext; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]]
            exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mp
        (hfst_map.symm ▸ hcc_Icc)
    filter_upwards [h1, h2] with ω hω1 hω2
    exact wit_hinj_sep ω.1 witYDet (∑ k, ω.1 k) hω1 hω2
  exact infoSP_classCalib_fcr_le_of_finite (n := 1) (m := 2) (by omega) witSAdapt_inv
    (fun y ↦ witSAdapt_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    hXcc_meas witYDet hcc_exch hcc_inj_μ witInfo witInfo_downward (by norm_num) (by norm_num)

private theorem wit_scop_bound :
    selectiveFCR witMu
      (fun ω ↦ infoSCOPProc
        (calPart (witS0 ω.2.2 (fun j ↦ (ω.2.1 j).1)))
        (testPart (witS0 ω.2.2 (fun j ↦ (ω.2.1 j).1)))
        witInfo (witSScop ω.2.2)
        (fun j ↦ (ω.2.1 (Sum.inl j)).1)
        (fun j ↦ (ω.2.1 (Sum.inl j)).2)
        (fun i ↦ (ω.2.1 (Sum.inr i)).1)
        (1 / 2))
      (fun ω i ↦ (ω.2.1 (Sum.inr i)).2) ≤ 1 / 2 := by
  have hZ_meas : Measurable (fun ω : WitSpace ↦ ω.2.1) := measurable_fst.comp measurable_snd
  have hD_meas : Measurable (fun ω : WitSpace ↦ ω.2.2) := measurable_snd.comp measurable_snd
  have hZD_map : Measure.map Prod.snd witMu =
      (Measure.pi fun _ : Fin 1 ⊕ Fin 2 ↦ witNuXY).prod
        (Measure.pi fun _ : Fin 1 ↦ witNuXY) := by
    unfold witMu
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hD_map : Measure.map (fun ω : WitSpace ↦ ω.2.2) witMu =
      Measure.pi fun _ : Fin 1 ↦ witNuXY := by
    have hcomp : (fun ω : WitSpace ↦ ω.2.2) = Prod.snd ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_snd, hZD_map,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hinv_scop : ∀ σ : Equiv.Perm (Fin 1 ⊕ Fin 2),
      Measure.map (fun ω : WitSpace ↦ (fun j ↦ ω.2.1 (σ j), ω.2.2)) witMu =
        Measure.map (fun ω : WitSpace ↦ (ω.2.1, ω.2.2)) witMu := fun σ ↦ by
    let permZ : (Fin 1 ⊕ Fin 2 → ℝ × Fin 2) → (Fin 1 ⊕ Fin 2 → ℝ × Fin 2) := fun z j ↦ z (σ j)
    have hpermZ : Measurable permZ := Measurable.of_eval fun j ↦ measurable_pi_apply (σ j)
    have hmap_ZD : Measure.map (fun ω : WitSpace ↦ (ω.2.1, ω.2.2)) witMu =
        (Measure.map (fun ω : WitSpace ↦ ω.2.1) witMu).prod
          (Measure.map (fun ω : WitSpace ↦ ω.2.2) witMu) := by
      change Measure.map Prod.snd witMu = _
      rw [hZD_map, wit_Z_map, hD_map]
    have hD_prob : IsProbabilityMeasure (Measure.map (fun ω : WitSpace ↦ ω.2.2) witMu) :=
      Measure.isProbabilityMeasure_map_iff hD_meas.aemeasurable |>.mpr inferInstance
    have hperm_eq : Measure.map (permZ ∘ fun ω : WitSpace ↦ ω.2.1) witMu =
        Measure.map (fun ω : WitSpace ↦ ω.2.1) witMu := wit_Z_exch σ
    have h1 : (fun ω : WitSpace ↦ (fun j ↦ ω.2.1 (σ j), ω.2.2)) =
        (Prod.map permZ id) ∘ (fun ω : WitSpace ↦ (ω.2.1, ω.2.2)) := rfl
    rw [h1, ← Measure.map_map (hpermZ.prodMap measurable_id) (hZ_meas.prodMk hD_meas),
      hmap_ZD, ← Measure.map_prod_map _ _ hpermZ measurable_id, Measure.map_id,
      Measure.map_map hpermZ hZ_meas, hperm_eq]
  have hS_scop_meas : Measurable fun p : (Fin 1 → ℝ × Fin 2) × Fin 2 × ℝ ↦
      witSScop p.1 p.2.1 p.2.2 :=
    (Measurable.ite
      (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
      (measurable_snd.comp measurable_snd)
      ((measurable_snd.comp measurable_snd).add_const 2)).add
      (measurable_fst.comp ((measurable_pi_apply 0).comp
        (measurable_fst (α := Fin 1 → ℝ × Fin 2) (β := Fin 2 × ℝ))))
  have hS0_meas : Measurable fun x : (Fin 1 → ℝ × Fin 2) × (Fin 1 ⊕ Fin 2 → ℝ) ↦
      witS0 x.1 x.2 := by
    classical
    unfold witS0
    rw [measurable_finset_iff]
    intro j
    refine measurableSet_setOfPred.mp ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_le
      ((measurable_fst.comp ((measurable_pi_apply 0).comp
        (measurable_fst (α := Fin 1 → ℝ × Fin 2) (β := Fin 1 ⊕ Fin 2 → ℝ)))).div_const 2)
      ((measurable_pi_apply j).comp measurable_snd)
  have hS0_perm : IsPermPreservingSel witS0 := fun d X σ i ↦ by
    classical simp [witS0]
  have hscop_inj : ∀ᵐ ω ∂witMu,
      Function.Injective fun k : Fin 1 ⊕ Fin 2 ↦ witSScop ω.2.2 (ω.2.1 k).2 (ω.2.1 k).1 := by
    filter_upwards [wit_Z_inj_and_Icc.1, wit_Z_inj_and_Icc.2] with ω h1 h2
    exact wit_hinj_sep (fun j ↦ (ω.2.1 j).1) (fun j ↦ (ω.2.1 j).2) (ω.2.2 0).1 h1 h2
  exact infoSCOP_fcr_le_of_finite hZ_meas hD_meas hinv_scop hS_scop_meas hscop_inj
    hS0_meas hS0_perm witInfo witInfo_downward (by norm_num) (by norm_num)

/-- Concrete nontrivial joint witness on continuous `[0, 1]` covariates and `Fin 2` labels
(`n = 1`, `m = 2`, `ℐ = {C | 0 ∉ C}`): on a single product probability space `(Ω, μ)` with
genuinely adaptive permutation-invariant scores and a nontrivial `D`-dependent initial selection
rule `S0`, all hypotheses of `infoSP_fullCalib_fcr_le_of_finite`,
`infoSP_fullCalib_fcr_le_via_PRDS`, `infoSP_classCalib_fcr_le_of_finite`,
`infoSP_fullCalib_fdr_le_of_finite`, and `infoSCOP_fcr_le_of_finite` hold simultaneously. -/
theorem main_results_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (S_adapt : (Fin (1 + 2) → ℝ) → Fin 2 → ℝ → ℝ)
      (X_iid : Ω → Fin (1 + 2) → ℝ) (Y_iid : Ω → Fin (1 + 2) → Fin 2)
      (X_cc : Ω → Fin (1 + 2) → ℝ) (Y_det : Fin (1 + 2) → Fin 2)
      (Z_scop : Ω → Fin 1 ⊕ Fin 2 → ℝ × Fin 2) (D_scop : Ω → Fin 1 → ℝ × Fin 2)
      (S_scop : (Fin 1 → ℝ × Fin 2) → Fin 2 → ℝ → ℝ)
      (S0 : (Fin 1 → ℝ × Fin 2) → (Fin 1 ⊕ Fin 2 → ℝ) → Finset (Fin 1 ⊕ Fin 2)),
      let ℐ : Set (Set (Fin 2)) := {C | (0 : Fin 2) ∉ C}
      Nontrivial (Fin 2) ∧ IsPermInvariantScore S_adapt ∧ IsPermPreservingSel S0 ∧
        selectiveFCR μ (fun ω ↦ infoSPProc ℐ (fullCalibP S_adapt (X_iid ω) (Y_iid ω)) (1 / 2))
          (fun ω i ↦ Y_iid ω (testIdx i)) ≤ 1 / 2 ∧
        selectiveFCR μ (fun ω ↦ infoSPProc ℐ (fullCalibP S_adapt (X_iid ω) (Y_iid ω)) (1 / 3))
          (fun ω i ↦ Y_iid ω (testIdx i)) ≤ 1 / 3 ∧
        selectiveFCR μ (fun ω ↦ infoSPProc ℐ (classCalibP S_adapt (X_cc ω) Y_det) (1 / 2))
          (fun _ i ↦ Y_det (testIdx i)) ≤ 1 / 2 ∧
        informativeFDR μ ℐ
          (fun ω ↦ infoSPSelection ℐ (fullCalibP S_adapt (X_iid ω) (Y_iid ω)) (1 / 2))
          (fun ω i ↦ Y_iid ω (testIdx i)) ≤ 1 / 2 ∧
        selectiveFCR μ
          (fun ω ↦ infoSCOPProc
            (calPart (S0 (D_scop ω) (fun j ↦ (Z_scop ω j).1)))
            (testPart (S0 (D_scop ω) (fun j ↦ (Z_scop ω j).1)))
            ℐ (S_scop (D_scop ω))
            (fun j ↦ (Z_scop ω (Sum.inl j)).1)
            (fun j ↦ (Z_scop ω (Sum.inl j)).2)
            (fun i ↦ (Z_scop ω (Sum.inr i)).1)
            (1 / 2))
          (fun ω i ↦ (Z_scop ω (Sum.inr i)).2) ≤ 1 / 2 :=
  ⟨WitSpace, inferInstance, witMu, inferInstance, witSAdapt, witXIid, witYIid,
    fun ω ↦ ω.1, witYDet, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2, witSScop, witS0,
    inferInstance, witSAdapt_inv, fun _ _ _ _ ↦ by classical simp [witS0],
    wit_iid_bounds.1, wit_iid_bounds.2.1, wit_cc_bound, wit_iid_bounds.2.2, wit_scop_bound⟩

end Witnesses

end Papers.arxiv_2403_12295
