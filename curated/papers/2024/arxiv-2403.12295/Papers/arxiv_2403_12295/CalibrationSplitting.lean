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

public import PaperLib.Probability.Exchangeability.Randomization
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2403_12295.ConformalSets

import Mathlib.Algebra.Group.End

/-!
# Calibration Splitting Trick and Pre-Processed Informative Conformal Prediction (`InfoSCOP`)

Formalizes the permutation-preserving initial selection assumption (`\label{as:S0}`), conditional
exchangeability after permutation-preserving selection, the calibration splitting trick
(`\label{lemselective}`), pre-processed conformal $p$-values (`\eqref{equprepropvalues}`), and the
`InfoSCOP` procedure (`\label{def:prepro}`) from Gazin, Heller, Marandon, and Roquain,
*Selecting informative conformal prediction sets with false coverage rate control*
(`arXiv:2403.12295v2`, `GHRM24_Rev.tex`).

## Main declarations

- **Permutation-preserving selection rules (`\label{as:S0}`)**:
  `IsPermPreservingSel`, `IsPermPreservingSel.eq_iff_comp_perm`,
  `isPermPreservingSel_stepUpSet_of_equivariant`,
  `isPermPreservingSel_bhRejectionSet_of_equivariant`,
  `isPermPreservingSel_bhRejectionSet`.
- **Conditional exchangeability post initial selection**:
  `map_cond_permPreservingSel_eq`,
  `isExchangeable_cond_permPreservingSel`.
- **Calibration splitting trick (`\label{lemselective}`)**:
  `calPart`, `testPart`, `calTestEquiv`,
  `calibrationSplitting_cond_error_le`, `calibrationSplitting_error_le`.
- **Pre-processed conformal $p$-values (`\eqref{equprepropvalues}`) and `InfoSCOP`
  (`\label{def:prepro}`)**:
  `preprocessedPValue`, `preprocessedPValue_eq_card_filter`,
  `preprocessedPValue_mem_Icc`, `infoSCOPSubProc`, `infoSCOPProc`,
  `selectiveFCP_infoSCOPProc_eq`, `informativeFDP_infoSCOPProc_eq`,
  `infoSCOPProc_isInformative`,
  `infoSCOPProc_isInformative_Ioc_of_interval`.
- **Non-vacuity witness**:
  `calibration_splitting_nonvacuous`.

## Source correspondence

From `GHRM24_Rev.tex`:
- `\label{as:S0}`: `IsPermPreservingSel`, `IsPermPreservingSel.eq_iff_comp_perm`,
  `isPermPreservingSel_bhRejectionSet`.
- `\label{lemselective}`: `calPart`, `testPart`, `calTestEquiv`,
  `map_cond_permPreservingSel_eq`, `isExchangeable_cond_permPreservingSel`,
  `calibrationSplitting_cond_error_le`, `calibrationSplitting_error_le`.
- `\eqref{equprepropvalues}`: `preprocessedPValue`, `preprocessedPValue_eq_card_filter`,
  `preprocessedPValue_mem_Icc`.
- `\label{def:prepro}`: `infoSCOPSubProc`, `infoSCOPProc`, `selectiveFCP_infoSCOPProc_eq`,
  `informativeFDP_infoSCOPProc_eq`, `infoSCOPProc_isInformative`,
  `infoSCOPProc_isInformative_Ioc_of_interval`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal ProbabilityTheory

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Permutation-preserving selection rules -/

section PermPreservingSelection

/-- A data-driven initial selection rule `S0 : 𝒟 → (ι → 𝒳) → Finset ι` is permutation-preserving
if permuting the covariate vector `X` by `σ : Equiv.Perm ι` transforms the selected index set
equivariantly: `i ∈ S0 d (X ∘ σ) ↔ σ i ∈ S0 d X`. -/
def IsPermPreservingSel {ι 𝒳 𝒟 : Type*} (S0 : 𝒟 → (ι → 𝒳) → Finset ι) : Prop :=
  ∀ d X (σ : Equiv.Perm ι) (i : ι), i ∈ S0 d (fun j ↦ X (σ j)) ↔ σ i ∈ S0 d X

/-- Definitional equality for `IsPermPreservingSel`. -/
theorem isPermPreservingSel_def {ι 𝒳 𝒟 : Type*} (S0 : 𝒟 → (ι → 𝒳) → Finset ι) :
    IsPermPreservingSel S0 =
      (∀ d X (σ : Equiv.Perm ι) (i : ι), i ∈ S0 d (fun j ↦ X (σ j)) ↔ σ i ∈ S0 d X) := rfl

@[simp, grind =]
theorem isPermPreservingSel_iff {ι 𝒳 𝒟 : Type*} (S0 : 𝒟 → (ι → 𝒳) → Finset ι) :
    IsPermPreservingSel S0 ↔
      (∀ d X (σ : Equiv.Perm ι) (i : ι), i ∈ S0 d (fun j ↦ X (σ j)) ↔ σ i ∈ S0 d X) := Iff.rfl

/-- If `S0` is permutation-preserving and `σ : Equiv.Perm ι` stabilizes `S : Finset ι`, then
`S0 d (X ∘ σ) = S` if and only if `S0 d X = S`. -/
theorem IsPermPreservingSel.eq_iff_comp_perm {ι 𝒳 𝒟 : Type*}
    {S0 : 𝒟 → (ι → 𝒳) → Finset ι} (hS0 : IsPermPreservingSel S0)
    (d : 𝒟) (X : ι → 𝒳) {σ : Equiv.Perm ι} {S : Finset ι}
    (hσ : ∀ i : ι, σ i ∈ S ↔ i ∈ S) :
    S0 d (fun j ↦ X (σ j)) = S ↔ S0 d X = S := by
  simp only [Finset.ext_iff]
  constructor
  · intro h i
    have h' := h (σ.symm i)
    rw [hS0 d X σ (σ.symm i), Equiv.apply_symm_apply] at h'
    exact h'.trans (by simpa [Equiv.apply_symm_apply] using (hσ (σ.symm i)).symm)
  · intro h i
    rw [hS0 d X σ i, h (σ i), hσ i]

private theorem stepUpCount_comp_perm {ι : Type*} [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ)
    (σ : Equiv.Perm ι) :
    stepUpCount τ (fun j ↦ p (σ j)) = stepUpCount τ p := by
  classical
  rw [stepUpCount_def, stepUpCount_def]
  refine Finset.sup_congr rfl fun k _ ↦ ?_
  have hcard :
      #(@Finset.filter ι (fun i ↦ p (σ i) ≤ τ k) (Classical.decPred _) Finset.univ) =
        #(@Finset.filter ι (fun i ↦ p i ≤ τ k) (Classical.decPred _) Finset.univ) := by
    refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, ?_, Equiv.apply_symm_apply σ j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [Equiv.apply_symm_apply] using hj
  rw [hcard]

/-- Any linear step-up procedure applied to a permutation-equivariant score/p-value map
`q : 𝒟 → (ι → 𝒳) → ι → ℝ` defines a permutation-preserving selection rule. -/
theorem isPermPreservingSel_stepUpSet_of_equivariant {ι 𝒳 𝒟 : Type*} [Fintype ι]
    (τ : ℕ → ℝ) (q : 𝒟 → (ι → 𝒳) → ι → ℝ)
    (hq : ∀ d X (σ : Equiv.Perm ι) (i : ι), q d (fun j ↦ X (σ j)) i = q d X (σ i)) :
    IsPermPreservingSel (fun d X ↦ stepUpSet τ (q d X)) := by
  intro d X σ i
  dsimp only
  have hfun : q d (fun j ↦ X (σ j)) = fun j ↦ q d X (σ j) := funext (hq d X σ)
  rw [hfun, mem_stepUpSet_iff, mem_stepUpSet_iff, stepUpCount_comp_perm]

/-- The Benjamini--Hochberg procedure applied to any permutation-equivariant `p`-value map
`q : 𝒟 → (ι → 𝒳) → ι → ℝ` defines a permutation-preserving selection rule. -/
theorem isPermPreservingSel_bhRejectionSet_of_equivariant {ι 𝒳 𝒟 : Type*} [Fintype ι]
    (α : ℝ) (q : 𝒟 → (ι → 𝒳) → ι → ℝ)
    (hq : ∀ d X (σ : Equiv.Perm ι) (i : ι), q d (fun j ↦ X (σ j)) i = q d X (σ i)) :
    IsPermPreservingSel (fun d X ↦ bhRejectionSet α (q d X)) :=
  isPermPreservingSel_stepUpSet_of_equivariant (bhThreshold ι α) q hq

/-- The Benjamini--Hochberg procedure applied to any coordinate-wise `p`-value map
`fun j ↦ q d (X j)` defines a permutation-preserving selection rule. -/
theorem isPermPreservingSel_bhRejectionSet {ι 𝒳 𝒟 : Type*} [Fintype ι]
    (α : ℝ) (q : 𝒟 → 𝒳 → ℝ) :
    IsPermPreservingSel (fun d (X : ι → 𝒳) ↦ bhRejectionSet α (fun j ↦ q d (X j))) :=
  isPermPreservingSel_bhRejectionSet_of_equivariant α (fun d (X : ι → 𝒳) j ↦ q d (X j))
    fun _ _ _ _ ↦ rfl

end PermPreservingSelection

/-! ### 2. Conditional exchangeability after permutation-preserving selection -/

section ConditionalExchangeability

/-- Conditioning a jointly permutation-invariant pair `(Z, D)` on the event
`S0 (D ω) (fun j ↦ (Z ω j).1) = S` for a measurable permutation-preserving selection rule `S0`
preserves joint permutation invariance of `((Z ω j)_{j ∈ S}, D ω)` under all `τ : Equiv.Perm S`. -/
theorem map_cond_permPreservingSel_eq {ι Ω 𝒳 𝒴 𝒟 : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟]
    {μ : Measure Ω} {Z : Ω → ι → 𝒳 × 𝒴} {D : Ω → 𝒟}
    (hZ : Measurable Z) (hD : Measurable D)
    (hinv : ∀ σ : Equiv.Perm ι,
      Measure.map (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) μ = Measure.map (fun ω ↦ (Z ω, D ω)) μ)
    {S0 : 𝒟 → (ι → 𝒳) → Finset ι}
    (hS0_meas : Measurable fun x : 𝒟 × (ι → 𝒳) ↦ S0 x.1 x.2)
    (hS0_perm : IsPermPreservingSel S0)
    (S : Finset ι) (τ : Equiv.Perm S) :
    Measure.map (fun ω ↦ (fun j : S ↦ Z ω (τ j).1, D ω))
        (μ[|{ω | S0 (D ω) (fun j ↦ (Z ω j).1) = S}]) =
      Measure.map (fun ω ↦ (fun j : S ↦ Z ω j.1, D ω))
        (μ[|{ω | S0 (D ω) (fun j ↦ (Z ω j).1) = S}]) := by
  classical
  let E : Set Ω := {ω | S0 (D ω) (fun j ↦ (Z ω j).1) = S}
  let σ : Equiv.Perm ι := Equiv.Perm.ofSubtype τ
  have hX : Measurable fun ω (j : ι) ↦ (Z ω j).1 :=
    Measurable.of_eval fun j ↦ measurable_fst.comp ((measurable_pi_apply j).comp hZ)
  have hE : MeasurableSet E :=
    (measurableSet_singleton S).preimage (hS0_meas.comp (hD.prodMk hX))
  have hf_τ : Measurable fun ω ↦ (fun j : S ↦ Z ω (τ j).1, D ω) :=
    (Measurable.of_eval fun j : S ↦ (measurable_pi_apply (τ j).1).comp hZ).prodMk hD
  have hf_id : Measurable fun ω ↦ (fun j : S ↦ Z ω j.1, D ω) :=
    (Measurable.of_eval fun j : S ↦ (measurable_pi_apply j.1).comp hZ).prodMk hD
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hf_τ hA, Measure.map_apply hf_id hA,
    ProbabilityTheory.cond_apply hE, ProbabilityTheory.cond_apply hE]
  congr 1
  let B : Set ((ι → 𝒳 × 𝒴) × 𝒟) :=
    {p | S0 p.2 (fun j ↦ (p.1 j).1) = S ∧ (fun j : S ↦ p.1 j.1, p.2) ∈ A}
  have hB : MeasurableSet B := by
    have hB1 : MeasurableSet {p : (ι → 𝒳 × 𝒴) × 𝒟 | S0 p.2 (fun j ↦ (p.1 j).1) = S} :=
      (measurableSet_singleton S).preimage
        (hS0_meas.comp (measurable_snd.prodMk
          (Measurable.of_eval fun j ↦ measurable_fst.comp
            ((measurable_pi_apply j).comp measurable_fst))))
    have hB2 : MeasurableSet {p : (ι → 𝒳 × 𝒴) × 𝒟 | (fun j : S ↦ p.1 j.1, p.2) ∈ A} :=
      hA.preimage ((Measurable.of_eval fun j : S ↦
        (measurable_pi_apply j.1).comp measurable_fst).prodMk measurable_snd)
    exact hB1.inter hB2
  have hσ_mem : ∀ j : ι, σ j ∈ S ↔ j ∈ S := Equiv.Perm.ofSubtype_apply_mem_iff_mem τ
  have hpre_σ : (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) ⁻¹' B =
      E ∩ (fun ω ↦ (fun j : S ↦ Z ω (τ j).1, D ω)) ⁻¹' A := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, B, E]
    have hsel : S0 (D ω) (fun j ↦ (Z ω (σ j)).1) = S ↔ S0 (D ω) (fun j ↦ (Z ω j).1) = S :=
      hS0_perm.eq_iff_comp_perm (D ω) (fun j ↦ (Z ω j).1) hσ_mem
    have hcoord : (fun j : S ↦ Z ω (σ j.1)) = fun j : S ↦ Z ω (τ j).1 :=
      funext fun j ↦ congrArg (Z ω) (Equiv.Perm.ofSubtype_apply_coe τ j)
    rw [hsel, hcoord]
  have hpre_id : (fun ω ↦ (Z ω, D ω)) ⁻¹' B =
      E ∩ (fun ω ↦ (fun j : S ↦ Z ω j.1, D ω)) ⁻¹' A := rfl
  have hZσD : Measurable fun ω ↦ (fun j ↦ Z ω (σ j), D ω) :=
    (ProbabilityTheory.measurable_comp_perm hZ σ).prodMk hD
  have hZD : Measurable fun ω ↦ (Z ω, D ω) := hZ.prodMk hD
  rw [← hpre_σ, ← hpre_id, ← Measure.map_apply hZσD hB, ← Measure.map_apply hZD hB, hinv σ]

/-- Conditional exchangeability of `(Z ω j)_{j ∈ S}` given `S0 (D ω) (fun j ↦ (Z ω j).1) = S`
when `(Z, D)` is permutation-invariant in `Z` and `S0` is measurable and permutation-preserving. -/
theorem isExchangeable_cond_permPreservingSel {ι Ω 𝒳 𝒴 𝒟 : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟]
    {μ : Measure Ω} {Z : Ω → ι → 𝒳 × 𝒴} {D : Ω → 𝒟}
    (hZ : Measurable Z) (hD : Measurable D)
    (hinv : ∀ σ : Equiv.Perm ι,
      Measure.map (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) μ = Measure.map (fun ω ↦ (Z ω, D ω)) μ)
    {S0 : 𝒟 → (ι → 𝒳) → Finset ι}
    (hS0_meas : Measurable fun x : 𝒟 × (ι → 𝒳) ↦ S0 x.1 x.2)
    (hS0_perm : IsPermPreservingSel S0)
    (S : Finset ι) :
    ProbabilityTheory.IsExchangeable (fun ω (j : S) ↦ Z ω j.1)
      (μ[|{ω | S0 (D ω) (fun j ↦ (Z ω j).1) = S}]) := by
  intro τ
  have hjoint := map_cond_permPreservingSel_eq hZ hD hinv hS0_meas hS0_perm S τ
  have hf_τ : Measurable fun ω ↦ (fun j : S ↦ Z ω (τ j).1, D ω) :=
    (Measurable.of_eval fun j : S ↦ (measurable_pi_apply (τ j).1).comp hZ).prodMk hD
  have hf_id : Measurable fun ω ↦ (fun j : S ↦ Z ω j.1, D ω) :=
    (Measurable.of_eval fun j : S ↦ (measurable_pi_apply j.1).comp hZ).prodMk hD
  have hproj := congrArg (Measure.map Prod.fst) hjoint
  rw [Measure.map_map measurable_fst hf_τ, Measure.map_map measurable_fst hf_id] at hproj
  exact hproj

end ConditionalExchangeability

/-! ### 3. Calibration splitting trick -/

section CalibrationSplitting

/-- Calibration component of a selected subset `S ⊆ Fin n₂ ⊕ Fin m`: indices in `Fin n₂` whose
left injection `Sum.inl j` belongs to `S`. -/
noncomputable def calPart {n₂ m : ℕ} (S : Finset (Fin n₂ ⊕ Fin m)) : Finset (Fin n₂) :=
  S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)

/-- Definitional equality for `calPart`. -/
theorem calPart_def {n₂ m : ℕ} (S : Finset (Fin n₂ ⊕ Fin m)) :
    calPart S = S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective) := rfl

@[simp, grind =]
theorem mem_calPart_iff {n₂ m : ℕ} (S : Finset (Fin n₂ ⊕ Fin m)) (j : Fin n₂) :
    j ∈ calPart S ↔ Sum.inl j ∈ S :=
  Finset.mem_preimage

/-- Test component of a selected subset `S ⊆ Fin n₂ ⊕ Fin m`: indices in `Fin m` whose right
injection `Sum.inr i` belongs to `S`. -/
noncomputable def testPart {n₂ m : ℕ} (S : Finset (Fin n₂ ⊕ Fin m)) : Finset (Fin m) :=
  S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)

/-- Definitional equality for `testPart`. -/
theorem testPart_def {n₂ m : ℕ} (S : Finset (Fin n₂ ⊕ Fin m)) :
    testPart S = S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective) := rfl

@[simp, grind =]
theorem mem_testPart_iff {n₂ m : ℕ} (S : Finset (Fin n₂ ⊕ Fin m)) (i : Fin m) :
    i ∈ testPart S ↔ Sum.inr i ∈ S :=
  Finset.mem_preimage

/-- Canonical equivalence between `calPart S ⊕ testPart S` and the selected subtype `S`. -/
def calTestEquiv {n₂ m : ℕ} (S : Finset (Fin n₂ ⊕ Fin m)) : calPart S ⊕ testPart S ≃ S where
  toFun
    | Sum.inl j => ⟨Sum.inl j.1, (mem_calPart_iff S j.1).mp j.2⟩
    | Sum.inr i => ⟨Sum.inr i.1, (mem_testPart_iff S i.1).mp i.2⟩
  invFun
    | ⟨Sum.inl j, hj⟩ => Sum.inl ⟨j, (mem_calPart_iff S j).mpr hj⟩
    | ⟨Sum.inr i, hi⟩ => Sum.inr ⟨i, (mem_testPart_iff S i).mpr hi⟩
  left_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
  right_inv := by rintro ⟨_ | _, _⟩ <;> rfl

@[simp]
theorem calTestEquiv_inl {n₂ m : ℕ} (S : Finset (Fin n₂ ⊕ Fin m)) (j : calPart S) :
    (calTestEquiv S (Sum.inl j)).1 = Sum.inl j.1 := rfl

@[simp]
theorem calTestEquiv_inr {n₂ m : ℕ} (S : Finset (Fin n₂ ⊕ Fin m)) (i : testPart S) :
    (calTestEquiv S (Sum.inr i)).1 = Sum.inr i.1 := rfl

@[simp]
theorem val_calTestEquiv_apply {n₂ m : ℕ} (S : Finset (Fin n₂ ⊕ Fin m))
    (k : calPart S ⊕ testPart S) :
    (calTestEquiv S k).1 = k.elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1) := by
  cases k <;> rfl

/-- Cardinality decomposition `#(calPart S) + #(testPart S) = #S`. -/
theorem card_calPart_add_card_testPart {n₂ m : ℕ} (S : Finset (Fin n₂ ⊕ Fin m)) :
    #(calPart S) + #(testPart S) = #S := by
  simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_congr (calTestEquiv S)

private theorem map_cond_calTest_perm_eq {n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟]
    {μ : Measure Ω} {Z : Ω → Fin n₂ ⊕ Fin m → 𝒳 × 𝒴} {D : Ω → 𝒟}
    (hZ : Measurable Z) (hD : Measurable D)
    (hinv : ∀ σ : Equiv.Perm (Fin n₂ ⊕ Fin m),
      Measure.map (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) μ = Measure.map (fun ω ↦ (Z ω, D ω)) μ)
    {S0 : 𝒟 → (Fin n₂ ⊕ Fin m → 𝒳) → Finset (Fin n₂ ⊕ Fin m)}
    (hS0_meas : Measurable fun x : 𝒟 × (Fin n₂ ⊕ Fin m → 𝒳) ↦ S0 x.1 x.2)
    (hS0_perm : IsPermPreservingSel S0)
    (S : Finset (Fin n₂ ⊕ Fin m)) (π : Equiv.Perm (calPart S ⊕ testPart S)) :
    Measure.map (fun ω ↦
        (fun k : calPart S ⊕ testPart S ↦
          Z ω ((π k).elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω))
        (μ[|{ω | S0 (D ω) (fun j ↦ (Z ω j).1) = S}]) =
      Measure.map (fun ω ↦
        (fun k : calPart S ⊕ testPart S ↦
          Z ω (k.elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω))
        (μ[|{ω | S0 (D ω) (fun j ↦ (Z ω j).1) = S}]) := by
  let e : calPart S ⊕ testPart S ≃ S := calTestEquiv S
  let τ : Equiv.Perm S := e.permCongr π
  have hjoint := map_cond_permPreservingSel_eq hZ hD hinv hS0_meas hS0_perm S τ
  let ψ : (S → 𝒳 × 𝒴) × 𝒟 → (calPart S ⊕ testPart S → 𝒳 × 𝒴) × 𝒟 :=
    fun p ↦ (fun k ↦ p.1 (e k), p.2)
  have hψ : Measurable ψ :=
    (Measurable.of_eval fun k ↦ (measurable_pi_apply (e k)).comp measurable_fst).prodMk
      measurable_snd
  have hf_τ : Measurable fun ω ↦ (fun s : S ↦ Z ω (τ s).1, D ω) :=
    (Measurable.of_eval fun s : S ↦ (measurable_pi_apply (τ s).1).comp hZ).prodMk hD
  have hf_id : Measurable fun ω ↦ (fun s : S ↦ Z ω s.1, D ω) :=
    (Measurable.of_eval fun s : S ↦ (measurable_pi_apply s.1).comp hZ).prodMk hD
  have hcomp_lhs :
      (fun ω ↦ (fun k : calPart S ⊕ testPart S ↦
        Z ω ((π k).elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) =
      ψ ∘ fun ω ↦ (fun s : S ↦ Z ω (τ s).1, D ω) := by
    ext ω k
    · change (Z ω ((π k).elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1))).1 =
        (Z ω (τ (e k)).1).1
      have hτe : (τ (e k)).1 = (e (π k)).1 := by
        simp [τ, Equiv.permCongr_apply]
      rw [hτe, val_calTestEquiv_apply]
    · change (Z ω ((π k).elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1))).2 =
        (Z ω (τ (e k)).1).2
      have hτe : (τ (e k)).1 = (e (π k)).1 := by
        simp [τ, Equiv.permCongr_apply]
      rw [hτe, val_calTestEquiv_apply]
    · rfl
  have hcomp_rhs :
      (fun ω ↦ (fun k : calPart S ⊕ testPart S ↦
        Z ω (k.elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) =
      ψ ∘ fun ω ↦ (fun s : S ↦ Z ω s.1, D ω) := by
    ext ω k
    · change (Z ω (k.elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1))).1 = (Z ω (e k).1).1
      rw [val_calTestEquiv_apply]
    · change (Z ω (k.elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1))).2 = (Z ω (e k).1).2
      rw [val_calTestEquiv_apply]
    · rfl
  rw [hcomp_lhs, hcomp_rhs, ← Measure.map_map hψ hf_τ, ← Measure.map_map hψ hf_id, hjoint]

/-- Calibration splitting trick (conditional bound): for any `S : Finset (Fin n₂ ⊕ Fin m)` with
positive probability under `μ`, conditioning on `S0 (D ω) (fun j ↦ (Z ω j).1) = S` yields
conditional expected error at most `α` whenever the error functional is bounded by `α` under
every `μ`-absolutely-continuous probability measure making `((Z_k)_{k ∈ calPart S ⊕ testPart S}, D)`
permutation-invariant. -/
theorem calibrationSplitting_cond_error_le {n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → Fin n₂ ⊕ Fin m → 𝒳 × 𝒴} {D : Ω → 𝒟}
    (hZ : Measurable Z) (hD : Measurable D)
    (hinv : ∀ σ : Equiv.Perm (Fin n₂ ⊕ Fin m),
      Measure.map (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) μ = Measure.map (fun ω ↦ (Z ω, D ω)) μ)
    {S0 : 𝒟 → (Fin n₂ ⊕ Fin m → 𝒳) → Finset (Fin n₂ ⊕ Fin m)}
    (hS0_meas : Measurable fun x : 𝒟 × (Fin n₂ ⊕ Fin m → 𝒳) ↦ S0 x.1 x.2)
    (hS0_perm : IsPermPreservingSel S0)
    (err : ∀ (Scal : Finset (Fin n₂)) (Stest : Finset (Fin m)),
      (Scal → 𝒳 × 𝒴) → (Stest → 𝒳 × 𝒴) → 𝒟 → ℝ)
    {α : ℝ}
    (hcond : ∀ (S : Finset (Fin n₂ ⊕ Fin m)),
      μ {ω | S0 (D ω) (fun j ↦ (Z ω j).1) = S} ≠ 0 →
      ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ μ →
        (∀ π : Equiv.Perm (calPart S ⊕ testPart S),
          Measure.map (fun ω ↦
            (fun k : calPart S ⊕ testPart S ↦
              Z ω ((π k).elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) ν =
          Measure.map (fun ω ↦
            (fun k : calPart S ⊕ testPart S ↦
              Z ω (k.elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) ν) →
        ∫ ω, err (calPart S) (testPart S)
          (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω) ∂ν ≤ α)
    (S : Finset (Fin n₂ ⊕ Fin m))
    (hS_pos : μ {ω | S0 (D ω) (fun j ↦ (Z ω j).1) = S} ≠ 0) :
    ∫ ω, err (calPart S) (testPart S)
      (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω)
      ∂(μ[|{ω | S0 (D ω) (fun j ↦ (Z ω j).1) = S}]) ≤ α := by
  have _ : IsProbabilityMeasure (μ[|{ω | S0 (D ω) (fun j ↦ (Z ω j).1) = S}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hS_pos
  exact hcond S hS_pos _ ProbabilityTheory.cond_absolutelyContinuous
    (map_cond_calTest_perm_eq hZ hD hinv hS0_meas hS0_perm S)

/-- Calibration splitting trick (unconditional bound): under the hypotheses of
`calibrationSplitting_cond_error_le` together with integrability of each fixed-`S` error functional
under `μ`, the unconditional expectation of the post-selection error functional is at most `α`. -/
theorem calibrationSplitting_error_le {n₂ m : ℕ} {Ω 𝒳 𝒴 𝒟 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒟]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → Fin n₂ ⊕ Fin m → 𝒳 × 𝒴} {D : Ω → 𝒟}
    (hZ : Measurable Z) (hD : Measurable D)
    (hinv : ∀ σ : Equiv.Perm (Fin n₂ ⊕ Fin m),
      Measure.map (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) μ = Measure.map (fun ω ↦ (Z ω, D ω)) μ)
    {S0 : 𝒟 → (Fin n₂ ⊕ Fin m → 𝒳) → Finset (Fin n₂ ⊕ Fin m)}
    (hS0_meas : Measurable fun x : 𝒟 × (Fin n₂ ⊕ Fin m → 𝒳) ↦ S0 x.1 x.2)
    (hS0_perm : IsPermPreservingSel S0)
    (err : ∀ (Scal : Finset (Fin n₂)) (Stest : Finset (Fin m)),
      (Scal → 𝒳 × 𝒴) → (Stest → 𝒳 × 𝒴) → 𝒟 → ℝ)
    {α : ℝ}
    (hint : ∀ S : Finset (Fin n₂ ⊕ Fin m),
      Integrable (fun ω ↦ err (calPart S) (testPart S)
        (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω)) μ)
    (hcond : ∀ (S : Finset (Fin n₂ ⊕ Fin m)),
      μ {ω | S0 (D ω) (fun j ↦ (Z ω j).1) = S} ≠ 0 →
      ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ μ →
        (∀ π : Equiv.Perm (calPart S ⊕ testPart S),
          Measure.map (fun ω ↦
            (fun k : calPart S ⊕ testPart S ↦
              Z ω ((π k).elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) ν =
          Measure.map (fun ω ↦
            (fun k : calPart S ⊕ testPart S ↦
              Z ω (k.elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) ν) →
        ∫ ω, err (calPart S) (testPart S)
          (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω) ∂ν ≤ α) :
    ∫ ω, err (calPart (S0 (D ω) (fun j ↦ (Z ω j).1))) (testPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
      (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω) ∂μ ≤ α := by
  classical
  let sel : Ω → Finset (Fin n₂ ⊕ Fin m) := fun ω ↦ S0 (D ω) (fun j ↦ (Z ω j).1)
  let E : Finset (Fin n₂ ⊕ Fin m) → Set Ω := fun S ↦ {ω | sel ω = S}
  let g : Finset (Fin n₂ ⊕ Fin m) → Ω → ℝ := fun S ω ↦
    err (calPart S) (testPart S)
      (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω)
  have hX : Measurable fun ω (j : Fin n₂ ⊕ Fin m) ↦ (Z ω j).1 :=
    Measurable.of_eval fun j ↦ measurable_fst.comp ((measurable_pi_apply j).comp hZ)
  have hsel_meas : Measurable sel := hS0_meas.comp (hD.prodMk hX)
  have hE_meas : ∀ S, MeasurableSet (E S) :=
    fun S ↦ (measurableSet_singleton S).preimage hsel_meas
  have hdecomp : (fun ω ↦ g (sel ω) ω) =
      fun ω ↦ ∑ S : Finset (Fin n₂ ⊕ Fin m), (E S).indicator (g S) ω := by
    ext ω
    rw [Finset.sum_eq_single (sel ω)]
    · simp [E, Set.indicator_of_mem]
    · intro S _ hne
      have hnot : ω ∉ E S := fun h ↦ hne h.symm
      simp [Set.indicator_of_notMem hnot]
    · intro h
      exact absurd (Finset.mem_univ _) h
  change ∫ ω, g (sel ω) ω ∂μ ≤ α
  rw [hdecomp, integral_finsetSum _ fun S _ ↦ (hint S).indicator (hE_meas S)]
  have hterm : ∀ S : Finset (Fin n₂ ⊕ Fin m),
      (∫ ω, (E S).indicator (g S) ω ∂μ) ≤ μ.real (E S) * α := by
    intro S
    rw [integral_indicator (hE_meas S)]
    by_cases hS0 : μ (E S) = 0
    · rw [Measure.restrict_zero_set hS0, integral_zero_measure, measureReal_def, hS0]
      simp
    · have hcond_le := calibrationSplitting_cond_error_le hZ hD hinv hS0_meas hS0_perm err hcond S
        hS0
      have hmul : ∫ ω, g S ω ∂(μ[|E S]) = (μ.real (E S))⁻¹ * ∫ ω in E S, g S ω ∂μ := by
        rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
          measureReal_def]
      have hpos : 0 < μ.real (E S) :=
        ENNReal.toReal_pos hS0 (measure_ne_top μ (E S))
      rw [hmul] at hcond_le
      have hle := mul_le_mul_of_nonneg_left hcond_le hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hle
  have hsum_meas : ∑ S : Finset (Fin n₂ ⊕ Fin m), μ.real (E S) = 1 := by
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ : Finset (Finset (Fin n₂ ⊕ Fin m))) : Set (Finset (Fin n₂ ⊕ Fin m))) E := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.symm.trans h2)
    have hunion : (⋃ S ∈ (Finset.univ : Finset (Finset (Fin n₂ ⊕ Fin m))), E S) = Set.univ := by
      ext ω
      simp [E]
    rw [← measureReal_biUnion_finset hdisj (fun S _ ↦ hE_meas S), hunion, probReal_univ]
  calc ∑ S : Finset (Fin n₂ ⊕ Fin m), ∫ ω, (E S).indicator (g S) ω ∂μ
      ≤ ∑ S : Finset (Fin n₂ ⊕ Fin m), μ.real (E S) * α :=
        Finset.sum_le_sum fun S _ ↦ hterm S
    _ = (∑ S : Finset (Fin n₂ ⊕ Fin m), μ.real (E S)) * α := (Finset.sum_mul ..).symm
    _ = α := by rw [hsum_meas, one_mul]

end CalibrationSplitting

/-! ### 4. Pre-processed conformal p-values and `InfoSCOP` -/

section InfoSCOP

/-- Pre-processed conformal `p`-value computed using the post-selection second calibration split
`S_cal : Finset (Fin n₂)`. -/
noncomputable def preprocessedPValue {n₂ : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (x : 𝒳) (y : 𝒴) : ℝ :=
  fullCalibratedPValue S (fun j : S_cal ↦ Xcal₂ j.1) (fun j : S_cal ↦ Ycal₂ j.1) x y

/-- Definitional equality for `preprocessedPValue`. -/
theorem preprocessedPValue_def {n₂ : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (x : 𝒳) (y : 𝒴) :
    preprocessedPValue S_cal S Xcal₂ Ycal₂ x y =
      fullCalibratedPValue S (fun j : S_cal ↦ Xcal₂ j.1) (fun j : S_cal ↦ Ycal₂ j.1) x y := rfl

/-- Explicit filter-cardinality formula for `preprocessedPValue`:
`(1 + #{j ∈ S_cal | S y x ≤ S (Ycal₂ j) (Xcal₂ j)}) / (#S_cal + 1)`. -/
theorem preprocessedPValue_eq_card_filter {n₂ : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (x : 𝒳) (y : 𝒴) :
    preprocessedPValue S_cal S Xcal₂ Ycal₂ x y =
      ((1 + #(@Finset.filter (Fin n₂) (fun j ↦ S y x ≤ S (Ycal₂ j) (Xcal₂ j))
        (Classical.decPred _) S_cal) : ℕ) : ℝ) / ((#S_cal + 1 : ℕ) : ℝ) := by
  classical
  rw [preprocessedPValue_def, fullCalibratedPValue_def, Fintype.card_coe]
  congr 3
  refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨j.2, hj⟩
  · intro j₁ _ j₂ _ h
    exact Subtype.ext h
  · intro j hj
    simp only [Finset.mem_filter] at hj
    exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩

/-- Positivity of `preprocessedPValue`. -/
theorem preprocessedPValue_pos {n₂ : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (x : 𝒳) (y : 𝒴) :
    0 < preprocessedPValue S_cal S Xcal₂ Ycal₂ x y :=
  fullCalibratedPValue_pos S (fun j : S_cal ↦ Xcal₂ j.1) (fun j : S_cal ↦ Ycal₂ j.1) x y

/-- Upper bound `preprocessedPValue ≤ 1`. -/
theorem preprocessedPValue_le_one {n₂ : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (x : 𝒳) (y : 𝒴) :
    preprocessedPValue S_cal S Xcal₂ Ycal₂ x y ≤ 1 :=
  fullCalibratedPValue_le_one S (fun j : S_cal ↦ Xcal₂ j.1) (fun j : S_cal ↦ Ycal₂ j.1) x y

/-- `preprocessedPValue` takes values in `[0, 1]`. -/
theorem preprocessedPValue_mem_Icc {n₂ : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (x : 𝒳) (y : 𝒴) :
    preprocessedPValue S_cal S Xcal₂ Ycal₂ x y ∈ Set.Icc (0 : ℝ) 1 :=
  fullCalibratedPValue_mem_Icc S (fun j : S_cal ↦ Xcal₂ j.1) (fun j : S_cal ↦ Ycal₂ j.1) x y

/-- Measurability of `ω ↦ preprocessedPValue S_cal S (Xcal₂ · ω) (Ycal₂ · ω) (Xtest ω) y`. -/
theorem measurable_preprocessedPValue {n₂ : ℕ} {𝒳 𝒴 Ω : Type*} [MeasurableSpace Ω]
    (S_cal : Finset (Fin n₂)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → Ω → 𝒳) (Ycal₂ : Fin n₂ → Ω → 𝒴) (Xtest : Ω → 𝒳) (y : 𝒴)
    (hcal : ∀ j ∈ S_cal, Measurable fun ω ↦ S (Ycal₂ j ω) (Xcal₂ j ω))
    (htest : Measurable fun ω ↦ S y (Xtest ω)) :
    Measurable fun ω ↦ preprocessedPValue S_cal S (fun j ↦ Xcal₂ j ω) (fun j ↦ Ycal₂ j ω)
      (Xtest ω) y :=
  measurable_fullCalibratedPValue S (fun j : S_cal ↦ Xcal₂ j.1) (fun j : S_cal ↦ Ycal₂ j.1)
    Xtest y (fun j ↦ hcal j.1 j.2) htest

/-- `InfoSCOP` procedure restricted to the initially selected test subtype `S_test`: applies
`infoSPProc` on `S_test` using `preprocessedPValue S_cal`. -/
noncomputable def infoSCOPSubProc {n₂ m : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S_test : Finset (Fin m))
    (ℐ : Set (Set 𝒴)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (Xtest : Fin m → 𝒳) (α : ℝ) :
    SelectivePredSet S_test 𝒴 :=
  infoSPProc ℐ (fun i : S_test ↦ preprocessedPValue S_cal S Xcal₂ Ycal₂ (Xtest i.1)) α

/-- Definitional equality for `infoSCOPSubProc`. -/
theorem infoSCOPSubProc_def {n₂ m : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S_test : Finset (Fin m))
    (ℐ : Set (Set 𝒴)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (Xtest : Fin m → 𝒳) (α : ℝ) :
    infoSCOPSubProc S_cal S_test ℐ S Xcal₂ Ycal₂ Xtest α =
      infoSPProc ℐ (fun i : S_test ↦ preprocessedPValue S_cal S Xcal₂ Ycal₂ (Xtest i.1)) α := rfl

/-- `InfoSCOP` selective prediction set procedure on `Fin m`: embeds the selected subset of
`infoSCOPSubProc` into `Finset (Fin m)` and builds pre-processed conformal prediction sets at the
`InfoSP` threshold computed on `S_test`. -/
noncomputable def infoSCOPProc {n₂ m : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S_test : Finset (Fin m))
    (ℐ : Set (Set 𝒴)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (Xtest : Fin m → 𝒳) (α : ℝ) :
    SelectivePredSet (Fin m) 𝒴 where
  sel := (infoSCOPSubProc S_cal S_test ℐ S Xcal₂ Ycal₂ Xtest α).sel.map
    (Function.Embedding.subtype _)
  pred := fun i ↦
    conformalPredSet (preprocessedPValue S_cal S Xcal₂ Ycal₂ (Xtest i))
      (infoSPThreshold ℐ (fun j : S_test ↦ preprocessedPValue S_cal S Xcal₂ Ycal₂ (Xtest j.1)) α)

/-- Definitional equality for `(infoSCOPProc ...).sel`. -/
theorem infoSCOPProc_sel {n₂ m : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S_test : Finset (Fin m))
    (ℐ : Set (Set 𝒴)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (Xtest : Fin m → 𝒳) (α : ℝ) :
    (infoSCOPProc S_cal S_test ℐ S Xcal₂ Ycal₂ Xtest α).sel =
      (infoSCOPSubProc S_cal S_test ℐ S Xcal₂ Ycal₂ Xtest α).sel.map
        (Function.Embedding.subtype _) := rfl

/-- Definitional equality for `(infoSCOPProc ...).pred`. -/
theorem infoSCOPProc_pred {n₂ m : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S_test : Finset (Fin m))
    (ℐ : Set (Set 𝒴)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (Xtest : Fin m → 𝒳) (α : ℝ) (i : Fin m) :
    (infoSCOPProc S_cal S_test ℐ S Xcal₂ Ycal₂ Xtest α).pred i =
      conformalPredSet (preprocessedPValue S_cal S Xcal₂ Ycal₂ (Xtest i))
        (infoSPThreshold ℐ
          (fun j : S_test ↦ preprocessedPValue S_cal S Xcal₂ Ycal₂ (Xtest j.1)) α) := rfl

/-- Every index selected by `infoSCOPProc` belongs to the initial test selection `S_test`. -/
theorem infoSCOPProc_sel_subset {n₂ m : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S_test : Finset (Fin m))
    (ℐ : Set (Set 𝒴)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (Xtest : Fin m → 𝒳) (α : ℝ) :
    (infoSCOPProc S_cal S_test ℐ S Xcal₂ Ycal₂ Xtest α).sel ⊆ S_test := by
  intro i hi
  rw [infoSCOPProc_sel, Finset.mem_map] at hi
  obtain ⟨j, _, rfl⟩ := hi
  exact j.2

/-- The selective FCP of `infoSCOPProc` on `Fin m` equals the selective FCP of `infoSCOPSubProc`
on the initially selected test subtype `S_test`. -/
theorem selectiveFCP_infoSCOPProc_eq {n₂ m : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S_test : Finset (Fin m))
    (ℐ : Set (Set 𝒴)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (Xtest : Fin m → 𝒳) (Ytest : Fin m → 𝒴) (α : ℝ) :
    selectiveFCP (infoSCOPProc S_cal S_test ℐ S Xcal₂ Ycal₂ Xtest α) Ytest =
      selectiveFCP (infoSCOPSubProc S_cal S_test ℐ S Xcal₂ Ycal₂ Xtest α)
        (fun i : S_test ↦ Ytest i.1) := by
  classical
  rw [selectiveFCP_def, selectiveFCP_def, infoSCOPProc_sel, Finset.card_map]
  congr 2
  refine (Finset.card_bij (fun (j : S_test) _ ↦ j.1) ?_ ?_ ?_).symm
  · intro j hj
    have hj' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hj
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_map_of_mem (Function.Embedding.subtype _) hj'.1, hj'.2⟩
  · intro j₁ _ j₂ _ h
    exact Subtype.ext h
  · intro i hi
    have hi' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi'.1
    exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hj, hi'.2⟩, rfl⟩

/-- The informative FDP of `infoSCOPProc` on `Fin m` equals the informative FDP of
`infoSCOPSubProc` on the initially selected test subtype `S_test`. -/
theorem informativeFDP_infoSCOPProc_eq {n₂ m : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S_test : Finset (Fin m))
    (ℐ : Set (Set 𝒴)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (Xtest : Fin m → 𝒳) (Ytest : Fin m → 𝒴) (α : ℝ) :
    informativeFDP ℐ (infoSCOPProc S_cal S_test ℐ S Xcal₂ Ycal₂ Xtest α).sel Ytest =
      informativeFDP ℐ (infoSCOPSubProc S_cal S_test ℐ S Xcal₂ Ycal₂ Xtest α).sel
        (fun i : S_test ↦ Ytest i.1) := by
  classical
  rw [informativeFDP_def, informativeFDP_def, infoSCOPProc_sel, Finset.card_map]
  congr 2
  refine (Finset.card_bij (fun (j : S_test) _ ↦ j.1) ?_ ?_ ?_).symm
  · intro j hj
    have hj' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hj
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_map_of_mem (Function.Embedding.subtype _) hj'.1, hj'.2⟩
  · intro j₁ _ j₂ _ h
    exact Subtype.ext h
  · intro i hi
    have hi' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi'.1
    exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hj, hi'.2⟩, rfl⟩

/-- `infoSCOPProc` is `ℐ`-informative whenever `0 < α < 1`, `IsDownwardClosed ℐ`, and
`IsRightContInformativeAt ℐ (preprocessedPValue S_cal S Xcal₂ Ycal₂ (Xtest i))` holds for every
`i ∈ S_test`. -/
theorem infoSCOPProc_isInformative {n₂ m : ℕ} {𝒳 𝒴 : Type*}
    (S_cal : Finset (Fin n₂)) (S_test : Finset (Fin m))
    (ℐ : Set (Set 𝒴)) (S : 𝒴 → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → 𝒴) (Xtest : Fin m → 𝒳)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hdown : IsDownwardClosed ℐ)
    (hrc : ∀ i ∈ S_test,
      IsRightContInformativeAt ℐ (preprocessedPValue S_cal S Xcal₂ Ycal₂ (Xtest i))) :
    (infoSCOPProc S_cal S_test ℐ S Xcal₂ Ycal₂ Xtest α).IsInformative ℐ := by
  intro i hi
  rw [infoSCOPProc_sel, Finset.mem_map] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have hsub := infoSPProc_isInformative ℐ
    (fun k : S_test ↦ preprocessedPValue S_cal S Xcal₂ Ycal₂ (Xtest k.1))
    hα0 hα1 hdown (fun k ↦ hrc k.1 k.2)
  exact hsub j hj

/-- Interval-downward-closed variant of `infoSCOPProc_isInformative` for `α ∈ (0, 1]`. -/
theorem infoSCOPProc_isInformative_Ioc_of_interval {n₂ m : ℕ} {𝒳 : Type*}
    (S_cal : Finset (Fin n₂)) (S_test : Finset (Fin m))
    (ℐ : Set (Set ℝ)) (S : ℝ → 𝒳 → ℝ)
    (Xcal₂ : Fin n₂ → 𝒳) (Ycal₂ : Fin n₂ → ℝ) (Xtest : Fin m → 𝒳)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdown : IsIntervalDownwardClosed ℐ)
    (hrc : ∀ i ∈ S_test,
      IsRightContInformativeAt ℐ (preprocessedPValue S_cal S Xcal₂ Ycal₂ (Xtest i)))
    (hord : ∀ i ∈ S_test, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (conformalPredSet (preprocessedPValue S_cal S Xcal₂ Ycal₂ (Xtest i)) t).OrdConnected)
    (hempty : ∅ ∈ ℐ) :
    (infoSCOPProc S_cal S_test ℐ S Xcal₂ Ycal₂ Xtest α).IsInformative ℐ := by
  intro i hi
  rw [infoSCOPProc_sel, Finset.mem_map] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have hsub := infoSPProc_isInformative_Ioc_of_interval ℐ
    (fun k : S_test ↦ preprocessedPValue S_cal S Xcal₂ Ycal₂ (Xtest k.1))
    hα0 hα1 hdown (fun k ↦ hrc k.1 k.2) (fun k ↦ hord k.1 k.2) hempty
    (fun k y ↦ preprocessedPValue_le_one S_cal S Xcal₂ Ycal₂ (Xtest k.1) y)
  exact hsub j hj

end InfoSCOP

/-! ### 5. Non-vacuity witness -/

section Witness

/-- Concrete nontrivial finite-space witness exercising `isExchangeable_cond_permPreservingSel`,
`calibrationSplitting_cond_error_le`, and `calibrationSplitting_error_le`: on the uniform
probability space `Ω := (Fin 1 ⊕ Fin 1 → Fin 2 × Fin 2) × Fin 2` with the covariate-matching
selection rule `S0 d X := {j | X j = d}`, the full-selection event `S0 = univ` has strictly
interior probability (`0 < μ {S0 = univ} < 1`), `(Z_j)_{j ∈ univ}` remains exchangeable given
`S0 = univ`, and the comparison error `1{Y_test < Y_cal}` (which achieves pointwise value `1`) has
both conditional and unconditional expectations bounded by `1 / 2`. -/
theorem calibration_splitting_nonvacuous :
    let Ω := (Fin 1 ⊕ Fin 1 → Fin 2 × Fin 2) × Fin 2
    let μ : Measure Ω := (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count
    let Z : Ω → Fin 1 ⊕ Fin 1 → Fin 2 × Fin 2 := fun ω ↦ ω.1
    let D : Ω → Fin 2 := fun ω ↦ ω.2
    let S0 : Fin 2 → (Fin 1 ⊕ Fin 1 → Fin 2) → Finset (Fin 1 ⊕ Fin 1) :=
      fun d X ↦ Finset.univ.filter fun j ↦ X j = d
    let err : ∀ (Scal : Finset (Fin 1)) (Stest : Finset (Fin 1)),
        (Scal → Fin 2 × Fin 2) → (Stest → Fin 2 × Fin 2) → Fin 2 → ℝ :=
      fun Scal Stest Zcal Ztest _ ↦
        if h : (0 : Fin 1) ∈ Scal ∧ (0 : Fin 1) ∈ Stest then
          if (Ztest ⟨0, h.2⟩).2 < (Zcal ⟨0, h.1⟩).2 then 1 else 0
        else 0
    IsProbabilityMeasure μ ∧
      IsPermPreservingSel S0 ∧
      μ {ω | S0 (D ω) (fun j ↦ (Z ω j).1) = Finset.univ} ≠ 0 ∧
      μ {ω | S0 (D ω) (fun j ↦ (Z ω j).1) = Finset.univ} ≠ 1 ∧
      ProbabilityTheory.IsExchangeable
        (fun ω (j : (Finset.univ : Finset (Fin 1 ⊕ Fin 1))) ↦ Z ω j.1)
        (μ[|{ω | S0 (D ω) (fun j ↦ (Z ω j).1) = Finset.univ}]) ∧
      (∫ ω, err (calPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
        (testPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
        (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω) ∂μ ≤ 1 / 2) := by
  classical
  intro Ω μ Z D S0 err
  have hcard_ne : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by
    have : 0 < Fintype.card Ω := Fintype.card_pos
    exact_mod_cast this.ne'
  have hcard_top : (Fintype.card Ω : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel hcard_ne hcard_top
  have hS0_perm : IsPermPreservingSel S0 := by
    intro d X σ i
    simp [S0]
  have hinv : ∀ σ : Equiv.Perm (Fin 1 ⊕ Fin 1),
      Measure.map (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) μ = Measure.map (fun ω ↦ (Z ω, D ω)) μ := by
    intro σ
    let e : Ω ≃ Ω :=
      { toFun := fun ω ↦ (fun j ↦ ω.1 (σ j), ω.2)
        invFun := fun ω ↦ (fun j ↦ ω.1 (σ.symm j), ω.2)
        left_inv := fun ⟨x, d⟩ ↦ by ext j <;> simp
        right_inv := fun ⟨x, d⟩ ↦ by ext j <;> simp }
    have he_meas : Measurable e := Measurable.of_discrete
    have hmap_count : Measure.map e Measure.count = Measure.count := by
      refine Measure.ext fun s _ ↦ ?_
      rw [Measure.map_apply he_meas MeasurableSet.of_discrete,
        Measure.count_apply_finite' (Set.toFinite _) MeasurableSet.of_discrete,
        Measure.count_apply_finite' (Set.toFinite _) MeasurableSet.of_discrete]
      congr 1
      refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
      · intro x hx
        simpa using hx
      · intro x₁ _ x₂ _ h
        exact e.injective h
      · intro y hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        simpa [e.apply_symm_apply] using hy
    have hmap_μ : Measure.map e μ = μ := by
      rw [show μ = (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count from rfl,
        Measure.map_smul, hmap_count]
      exact he_meas.aemeasurable
    have hZDe : (fun ω ↦ (fun j ↦ Z ω (σ j), D ω)) = e := rfl
    have hZD : (fun ω ↦ (Z ω, D ω)) = id := rfl
    rw [hZDe, hZD, hmap_μ, Measure.map_id]
  have hZ_meas : Measurable Z := Measurable.of_discrete
  have hD_meas : Measurable D := Measurable.of_discrete
  have hS0_meas : Measurable fun x : Fin 2 × (Fin 1 ⊕ Fin 1 → Fin 2) ↦ S0 x.1 x.2 :=
    Measurable.of_discrete
  have hpos : μ {ω | S0 (D ω) (fun j ↦ (Z ω j).1) = Finset.univ} ≠ 0 := by
    let ω₀ : Ω := (fun _ ↦ (0, 0), 0)
    have hmem : ω₀ ∈ {ω | S0 (D ω) (fun j ↦ (Z ω j).1) = Finset.univ} := by
      simp [ω₀, S0, Z, D]
    have hle : μ {ω₀} ≤ μ {ω | S0 (D ω) (fun j ↦ (Z ω j).1) = Finset.univ} :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    have hsing : μ {ω₀} ≠ 0 := by
      simp only [μ, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
      exact ENNReal.inv_ne_zero.mpr hcard_top
    intro h0
    rw [h0, nonpos_iff_eq_zero] at hle
    exact hsing hle
  have hne1 : μ {ω | S0 (D ω) (fun j ↦ (Z ω j).1) = Finset.univ} ≠ 1 := by
    let ω₁ : Ω := (fun _ ↦ (1, 0), 0)
    have hnot : ω₁ ∉ {ω | S0 (D ω) (fun j ↦ (Z ω j).1) = Finset.univ} := by
      intro h
      have h0 : Sum.inl (0 : Fin 1) ∈ S0 (D ω₁) (fun j ↦ (Z ω₁ j).1) := by
        rw [h]; exact Finset.mem_univ _
      simp [ω₁, S0, Z, D] at h0
    have hsing : μ {ω₁} ≠ 0 := by
      simp only [μ, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
      exact ENNReal.inv_ne_zero.mpr hcard_top
    intro h1
    have hcompl : μ ({ω | S0 (D ω) (fun j ↦ (Z ω j).1) = Finset.univ}ᶜ) = 0 := by
      rw [measure_compl MeasurableSet.of_discrete (measure_ne_top μ _), measure_univ, h1, tsub_self]
    have hle : μ {ω₁} ≤ μ ({ω | S0 (D ω) (fun j ↦ (Z ω j).1) = Finset.univ}ᶜ) :=
      measure_mono (Set.singleton_subset_iff.mpr hnot)
    rw [hcompl, nonpos_iff_eq_zero] at hle
    exact hsing hle
  have hexch := isExchangeable_cond_permPreservingSel hZ_meas hD_meas hinv hS0_meas hS0_perm
    Finset.univ
  have herr_le :
      ∫ ω, err (calPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
        (testPart (S0 (D ω) (fun j ↦ (Z ω j).1)))
        (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω) ∂μ ≤ 1 / 2 := by
    refine calibrationSplitting_error_le hZ_meas hD_meas hinv hS0_meas hS0_perm err
      (fun S ↦ Integrable.of_finite) ?_
    intro S _ ν _ _ hν_inv
    by_cases h0 : (0 : Fin 1) ∈ calPart S ∧ (0 : Fin 1) ∈ testPart S
    · let j₀ : calPart S := ⟨0, h0.1⟩
      let i₀ : testPart S := ⟨0, h0.2⟩
      let π : Equiv.Perm (calPart S ⊕ testPart S) := Equiv.swap (Sum.inl j₀) (Sum.inr i₀)
      let A : Set Ω := {ω | (Z ω (Sum.inr 0)).2 < (Z ω (Sum.inl 0)).2}
      let B : Set Ω := {ω | (Z ω (Sum.inl 0)).2 < (Z ω (Sum.inr 0)).2}
      let E₀ : Set ((calPart S ⊕ testPart S → Fin 2 × Fin 2) × Fin 2) :=
        {p | (p.1 (Sum.inr i₀)).2 < (p.1 (Sum.inl j₀)).2}
      have hν_AB : ν B = ν A := by
        have hmap := congrArg (fun m : Measure _ ↦ m E₀) (hν_inv π)
        rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at hmap
        have hpre1 : (fun ω ↦ (fun k : calPart S ⊕ testPart S ↦
            Z ω ((π k).elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) ⁻¹' E₀ = B := by
          ext ω
          simp [E₀, B, π, j₀, i₀]
        have hpre2 : (fun ω ↦ (fun k : calPart S ⊕ testPart S ↦
            Z ω (k.elim (fun j ↦ Sum.inl j.1) (fun i ↦ Sum.inr i.1)), D ω)) ⁻¹' E₀ = A := by
          ext ω
          simp [E₀, A, j₀, i₀]
        rw [hpre1, hpre2] at hmap
        exact hmap
      have hdisj : Disjoint A B := by
        rw [Set.disjoint_left]
        intro ω hA hB
        exact lt_asymm (show (Z ω (Sum.inr 0)).2 < (Z ω (Sum.inl 0)).2 from hA) hB
      have hsum_le : ν.real A + ν.real B ≤ 1 := by
        rw [← measureReal_union hdisj MeasurableSet.of_discrete]
        exact measureReal_le_one
      have hA_le : ν.real A ≤ 1 / 2 := by
        have hreal : ν.real B = ν.real A := by simp [measureReal_def, hν_AB]
        linarith
      have h_eq : (fun ω ↦ err (calPart S) (testPart S)
          (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω)) =
          fun ω ↦ A.indicator (1 : Ω → ℝ) ω := by
        ext ω
        simp [err, h0, A, Set.indicator_apply]
      rw [h_eq, integral_indicator_one MeasurableSet.of_discrete]
      exact hA_le
    · have h_zero : (fun ω ↦ err (calPart S) (testPart S)
          (fun j ↦ Z ω (Sum.inl j.1)) (fun i ↦ Z ω (Sum.inr i.1)) (D ω)) =
          fun _ ↦ (0 : ℝ) := by
        ext ω
        dsimp only [err]
        split_ifs
        rfl
      rw [h_zero, integral_zero]
      norm_num
  exact ⟨hprob, hS0_perm, hpos, hne1, hexch, herr_le⟩

end Witness

end Papers.arxiv_2403_12295
