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

public import PaperLib.Statistics.MultipleTesting.PRDS
public import Papers.arxiv_2403_12295.ConformalSets

import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# General Benjamini--Yekutieli FCR Control and Concordant Selection Rules

Formalizes Sections C.1, C.2, and C.4 of Gazin, Heller, Marandon, and Roquain,
*Selecting informative conformal prediction sets with false coverage rate control*
(`arXiv:2403.12295v2`, `GHRM24_Rev.tex`):

1. **Leave-one-out minimal selection cardinality and concordance**:
   `selFeasibleSet`, `selMinCard`, and `IsConcordantSel`.
2. **Conditional super-uniformity, disintegration Blanchard--Roquain bounds, and general BY FCR
   control**: `IsCondSuperUniform`,
   `integrable_inv_of_isCondSuperUniform_antitoneOn_fun`,
   `integral_inv_le_of_isCondSuperUniform_antitoneOn_fun`,
   `integrable_inv_of_isCondSuperUniform_antitoneOn`,
   `integral_inv_le_of_isCondSuperUniform_antitoneOn`,
   `generalBYProc`, `IsGeneralPValueModel`,
   `integrable_selectiveFCP_generalBYProc`, and `generalBY_fcr_le`.
3. **Concordant selection rules**: `InfoSP` leave-one-out characterization and concordance
   (`selMinCard_infoSPSelection_eq_leaveOneOut`,
   `selMinCard_infoSPSelection_eq_card_of_mem`,
   `isConcordantSel_infoSPSelection`,
   `generalBYProc_infoSPSelection_eq_infoSPProc`), monotone `p`-value thresholding rules
   (`monotoneThresholdSel`, `selMinCard_monotoneThresholdSel`,
   `isConcordantSel_monotoneThresholdSel`), top-`k` tie counterexample
   (`exists_topK_not_isConcordantSel`), and top-`k` concordance under nonemptiness
   (`selMinCard_eq_const_of_card_eq_and_nonempty`,
   `isConcordantSel_of_card_eq_and_nonempty`,
   `selMinCard_eq_const_of_topK_surjective`).
4. **Non-vacuity witness**: `general_by_infoSP_nonvacuous` on `Fin 2`.

## Main declarations

- `selFeasibleSet`, `selMinCard`, `IsConcordantSel`.
- `IsCondSuperUniform`, `IsCondSuperUniform.of_indepFun`,
  `integrable_inv_of_isCondSuperUniform_antitoneOn_fun`,
  `integral_inv_le_of_isCondSuperUniform_antitoneOn_fun`,
  `integrable_inv_of_isCondSuperUniform_antitoneOn`,
  `integral_inv_le_of_isCondSuperUniform_antitoneOn`.
- `generalBYProc`, `IsGeneralPValueModel`,
  `integrable_selectiveFCP_generalBYProc`, `generalBY_fcr_le`.
- `selMinCard_infoSPSelection_eq_leaveOneOut`,
  `selMinCard_infoSPSelection_eq_card_of_mem`,
  `one_le_selMinCard_infoSPSelection`,
  `isConcordantSel_infoSPSelection`,
  `generalBYProc_infoSPSelection_eq_infoSPProc`,
  `selectiveFCP_generalBYProc_infoSPSelection_eq`.
- `monotoneThresholdSel`, `selMinCard_monotoneThresholdSel`,
  `isConcordantSel_monotoneThresholdSel`.
- `exists_topK_not_isConcordantSel`,
  `selMinCard_eq_const_of_card_eq_and_nonempty`,
  `isConcordantSel_of_card_eq_and_nonempty`,
  `selMinCard_eq_const_of_topK_surjective`.
- `general_by_infoSP_nonvacuous`.

## Source correspondence

From `GHRM24_Rev.tex`:
- `\label{sec:genBYresult}`, `\label{as:generalpvalues}`, `\eqref{equ:superunifgen}`,
  `\eqref{equsmin}`, `\label{as:nonincreasingSelect}`:
  `selFeasibleSet`, `selMinCard`, `IsConcordantSel`, `IsCondSuperUniform`, `generalBYProc`,
  `IsGeneralPValueModel`.
- `\label{th:generalBY}`, `\label{proof:th:generalBY}`:
  `integrable_inv_of_isCondSuperUniform_antitoneOn_fun`,
  `integral_inv_le_of_isCondSuperUniform_antitoneOn_fun`,
  `integrable_inv_of_isCondSuperUniform_antitoneOn`,
  `integral_inv_le_of_isCondSuperUniform_antitoneOn`,
  `integrable_selectiveFCP_generalBYProc`, `generalBY_fcr_le`.
- `\label{sec:as:nonincreasingSelect}`, `\label{prop:inforuleok}`:
  `selMinCard_infoSPSelection_eq_leaveOneOut`, `selMinCard_infoSPSelection_eq_card_of_mem`,
  `isConcordantSel_infoSPSelection`, `generalBYProc_infoSPSelection_eq_infoSPProc`,
  `monotoneThresholdSel`, `selMinCard_monotoneThresholdSel`,
  `isConcordantSel_monotoneThresholdSel`, `exists_topK_not_isConcordantSel`,
  `selMinCard_eq_const_of_card_eq_and_nonempty`, `isConcordantSel_of_card_eq_and_nonempty`,
  `selMinCard_eq_const_of_topK_surjective`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal NNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Leave-one-out minimal selection cardinality and concordance -/

section ConcordantSelection

/-- Feasible `[0, 1]`-valued replacements `z` at coordinate `i` causing a selection rule `S` to
include `i`: `{z | (∀ y, z y ∈ [0, 1]) ∧ i ∈ S (Function.update p i z)}`. -/
noncomputable def selFeasibleSet {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) (i : ι)
    (p : ι → 𝒴 → ℝ) : Set (𝒴 → ℝ) := by
  classical
  exact {z | (∀ y, z y ∈ Set.Icc (0 : ℝ) 1) ∧ i ∈ S (Function.update p i z)}

/-- Definitional equality for `selFeasibleSet`. -/
theorem selFeasibleSet_def {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) (i : ι)
    (p : ι → 𝒴 → ℝ) :
    selFeasibleSet S i p =
      {z | (∀ y, z y ∈ Set.Icc (0 : ℝ) 1) ∧
        i ∈ S (@Function.update ι (fun _ ↦ 𝒴 → ℝ) (Classical.decEq ι) p i z)} := rfl

@[simp, grind =]
theorem mem_selFeasibleSet_iff {ι 𝒴 : Type*} [DecidableEq ι] (S : (ι → 𝒴 → ℝ) → Finset ι)
    (i : ι) (p : ι → 𝒴 → ℝ) (z : 𝒴 → ℝ) :
    z ∈ selFeasibleSet S i p ↔
      (∀ y, z y ∈ Set.Icc (0 : ℝ) 1) ∧ i ∈ S (Function.update p i z) := by
  rw [selFeasibleSet_def]
  simp only [Set.mem_ofPred_eq]
  have hupd : @Function.update ι (fun _ ↦ 𝒴 → ℝ) (Classical.decEq ι) p i z =
      Function.update p i z := by
    congr 1
    exact Subsingleton.elim _ _
  rw [hupd]

/-- If `p i` takes values in `[0, 1]` and `i ∈ S p`, then `p i ∈ selFeasibleSet S i p`. -/
theorem self_mem_selFeasibleSet {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) {i : ι}
    {p : ι → 𝒴 → ℝ} (hp : ∀ y, p i y ∈ Set.Icc (0 : ℝ) 1) (hi : i ∈ S p) :
    p i ∈ selFeasibleSet S i p := by
  classical
  rw [mem_selFeasibleSet_iff]
  simpa [Function.update_eq_self] using ⟨hp, hi⟩

/-- `selFeasibleSet S i p` depends on `p` only through coordinates `j ≠ i`. -/
theorem selFeasibleSet_eq_of_eq_ne {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) {i : ι}
    {p p' : ι → 𝒴 → ℝ} (h : ∀ j ≠ i, p j = p' j) :
    selFeasibleSet S i p = selFeasibleSet S i p' := by
  classical
  ext z
  simp only [mem_selFeasibleSet_iff]
  have hupd : Function.update p i z = Function.update p' i z := by
    ext j y
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, h j hji]
  rw [hupd]

/-- Minimal selection cardinality when coordinate `i` is selected by varying `p i` over `[0, 1]^𝒴`,
returning `0` when `selFeasibleSet S i p` is empty (since `sInf ∅ = 0` in `ℕ`). -/
noncomputable def selMinCard {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) (i : ι)
    (p : ι → 𝒴 → ℝ) : ℕ := by
  classical
  exact sInf ((fun z ↦ #(S (Function.update p i z))) '' selFeasibleSet S i p)

/-- Definitional equality for `selMinCard`. -/
theorem selMinCard_def {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) (i : ι) (p : ι → 𝒴 → ℝ) :
    selMinCard S i p =
      sInf ((fun z ↦ #(S (@Function.update ι (fun _ ↦ 𝒴 → ℝ) (Classical.decEq ι) p i z))) ''
        selFeasibleSet S i p) := rfl

/-- Characterization of `selMinCard` using an arbitrary `[DecidableEq ι]` instance. -/
theorem selMinCard_eq_sInf {ι 𝒴 : Type*} [DecidableEq ι] (S : (ι → 𝒴 → ℝ) → Finset ι)
    (i : ι) (p : ι → 𝒴 → ℝ) :
    selMinCard S i p = sInf ((fun z ↦ #(S (Function.update p i z))) '' selFeasibleSet S i p) := by
  rw [selMinCard_def]
  have hfun : (fun z ↦ #(S (@Function.update ι (fun _ ↦ 𝒴 → ℝ) (Classical.decEq ι) p i z))) =
      fun z ↦ #(S (Function.update p i z)) := by
    funext z
    refine congrArg (fun q ↦ #(S q)) ?_
    congr 1
    exact Subsingleton.elim _ _
  rw [hfun]

/-- When `selFeasibleSet S i p` is empty, `selMinCard S i p = 0`. -/
theorem selMinCard_eq_zero_of_empty {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) {i : ι}
    {p : ι → 𝒴 → ℝ} (hem : selFeasibleSet S i p = ∅) :
    selMinCard S i p = 0 := by
  rw [selMinCard_def, hem, Set.image_empty, Nat.sInf_empty]

/-- For any feasible replacement `z ∈ selFeasibleSet S i p`,
`selMinCard S i p ≤ #(S (Function.update p i z))`. -/
theorem selMinCard_le_card_of_mem {ι 𝒴 : Type*} [DecidableEq ι] (S : (ι → 𝒴 → ℝ) → Finset ι)
    {i : ι} {p : ι → 𝒴 → ℝ} {z : 𝒴 → ℝ} (hz : z ∈ selFeasibleSet S i p) :
    selMinCard S i p ≤ #(S (Function.update p i z)) := by
  rw [selMinCard_eq_sInf]
  exact Nat.sInf_le ⟨z, hz, rfl⟩

/-- When `p i` takes values in `[0, 1]` and `i ∈ S p`, `selMinCard S i p ≤ #(S p)`. -/
theorem selMinCard_le_card {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) {i : ι}
    {p : ι → 𝒴 → ℝ} (hp : ∀ y, p i y ∈ Set.Icc (0 : ℝ) 1) (hi : i ∈ S p) :
    selMinCard S i p ≤ #(S p) := by
  classical
  have hle := selMinCard_le_card_of_mem S (self_mem_selFeasibleSet S hp hi)
  simpa [Function.update_eq_self] using hle

/-- Whenever `selFeasibleSet S i p` is nonempty, `1 ≤ selMinCard S i p`. -/
theorem one_le_selMinCard_of_nonempty {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) {i : ι}
    {p : ι → 𝒴 → ℝ} (hne : (selFeasibleSet S i p).Nonempty) :
    1 ≤ selMinCard S i p := by
  classical
  rw [selMinCard_eq_sInf]
  have himg : ((fun z ↦ #(S (Function.update p i z))) '' selFeasibleSet S i p).Nonempty :=
    hne.image _
  obtain ⟨z, hz, hzeq⟩ := Nat.sInf_mem himg
  rw [← hzeq]
  exact Finset.card_pos.mpr ⟨i, ((mem_selFeasibleSet_iff S i p z).mp hz).2⟩

/-- Lower bound on `selMinCard S i p` from a uniform lower bound over `selFeasibleSet S i p`. -/
theorem le_selMinCard_of_forall_mem {ι 𝒴 : Type*} [DecidableEq ι] (S : (ι → 𝒴 → ℝ) → Finset ι)
    {i : ι} {p : ι → 𝒴 → ℝ} {k : ℕ} (hne : (selFeasibleSet S i p).Nonempty)
    (hk : ∀ z ∈ selFeasibleSet S i p, k ≤ #(S (Function.update p i z))) :
    k ≤ selMinCard S i p := by
  rw [selMinCard_eq_sInf]
  obtain ⟨z, hz, hzeq⟩ := Nat.sInf_mem (hne.image (fun z ↦ #(S (Function.update p i z))))
  exact hzeq ▸ hk z hz

/-- `selMinCard S i p` depends on `p` only through coordinates `j ≠ i`. -/
theorem selMinCard_eq_of_eq_ne {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) {i : ι}
    {p p' : ι → 𝒴 → ℝ} (h : ∀ j ≠ i, p j = p' j) :
    selMinCard S i p = selMinCard S i p' := by
  classical
  rw [selMinCard_eq_sInf, selMinCard_eq_sInf, selFeasibleSet_eq_of_eq_ne S h]
  congr 1
  ext n
  simp only [Set.mem_image]
  constructor <;> rintro ⟨z, hz, rfl⟩
  · refine ⟨z, hz, ?_⟩
    have hupd : Function.update p i z = Function.update p' i z := by
      ext j y
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, h j hji]
    rw [hupd]
  · refine ⟨z, hz, ?_⟩
    have hupd : Function.update p' i z = Function.update p i z := by
      ext j y
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, h j hji]
    rw [hupd]

/-- Concordance of a selection rule `S`: for every index `i`, `selMinCard S i p` is
coordinate-wise nonincreasing in the remaining `p`-values `(p j y)_{j ≠ i, y ∈ 𝒴}` on `[0, 1]`. -/
def IsConcordantSel {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) : Prop :=
  ∀ (i : ι) (p p' : ι → 𝒴 → ℝ),
    (∀ j ≠ i, ∀ y, p j y ∈ Set.Icc (0 : ℝ) 1 ∧ p' j y ∈ Set.Icc (0 : ℝ) 1 ∧ p j y ≤ p' j y) →
      selMinCard S i p' ≤ selMinCard S i p

/-- Definitional equality for `IsConcordantSel`. -/
theorem isConcordantSel_def {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) :
    IsConcordantSel S =
      ∀ (i : ι) (p p' : ι → 𝒴 → ℝ),
        (∀ j ≠ i, ∀ y, p j y ∈ Set.Icc (0 : ℝ) 1 ∧ p' j y ∈ Set.Icc (0 : ℝ) 1 ∧ p j y ≤ p' j y) →
          selMinCard S i p' ≤ selMinCard S i p := rfl

@[simp, grind =]
theorem isConcordantSel_iff {ι 𝒴 : Type*} (S : (ι → 𝒴 → ℝ) → Finset ι) :
    IsConcordantSel S ↔
      ∀ (i : ι) (p p' : ι → 𝒴 → ℝ),
        (∀ j ≠ i, ∀ y, p j y ∈ Set.Icc (0 : ℝ) 1 ∧ p' j y ∈ Set.Icc (0 : ℝ) 1 ∧ p j y ≤ p' j y) →
          selMinCard S i p' ≤ selMinCard S i p := Iff.rfl

end ConcordantSelection

/-! ### 2. Conditional super-uniformity, disintegration, and general BY FCR control -/

section GeneralBY

/-- Conditional super-uniformity of a real random variable `U` given `W` under `μ`: there exists a
regular conditional probability kernel `κ : 𝒲 → Measure ℝ` for `U` given `W` such that
`(κ w).real (Set.Iic t) ≤ t` for all `w` and all `t ∈ [0, 1]`. -/
def IsCondSuperUniform {Ω 𝒲 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (U : Ω → ℝ) (W : Ω → 𝒲) (μ : Measure Ω) : Prop :=
  ∃ κ : 𝒲 → Measure ℝ,
    (∀ w, IsProbabilityMeasure (κ w)) ∧
    (∀ ⦃A : Set ℝ⦄, MeasurableSet A → Measurable fun w ↦ κ w A) ∧
    (∀ ⦃A : Set ℝ⦄, MeasurableSet A → ∀ ⦃B : Set 𝒲⦄, MeasurableSet B →
      μ {ω | U ω ∈ A ∧ W ω ∈ B} = ∫⁻ w in B, κ w A ∂(Measure.map W μ)) ∧
    (∀ w, ∀ t ∈ Set.Icc (0 : ℝ) 1, (κ w).real (Set.Iic t) ≤ t)

/-- Definitional equality for `IsCondSuperUniform`. -/
theorem isCondSuperUniform_def {Ω 𝒲 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (U : Ω → ℝ) (W : Ω → 𝒲) (μ : Measure Ω) :
    IsCondSuperUniform U W μ =
      (∃ κ : 𝒲 → Measure ℝ,
        (∀ w, IsProbabilityMeasure (κ w)) ∧
        (∀ ⦃A : Set ℝ⦄, MeasurableSet A → Measurable fun w ↦ κ w A) ∧
        (∀ ⦃A : Set ℝ⦄, MeasurableSet A → ∀ ⦃B : Set 𝒲⦄, MeasurableSet B →
          μ {ω | U ω ∈ A ∧ W ω ∈ B} = ∫⁻ w in B, κ w A ∂(Measure.map W μ)) ∧
        (∀ w, ∀ t ∈ Set.Icc (0 : ℝ) 1, (κ w).real (Set.Iic t) ≤ t)) := rfl

@[simp, grind =]
theorem isCondSuperUniform_iff {Ω 𝒲 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (U : Ω → ℝ) (W : Ω → 𝒲) (μ : Measure Ω) :
    IsCondSuperUniform U W μ ↔
      (∃ κ : 𝒲 → Measure ℝ,
        (∀ w, IsProbabilityMeasure (κ w)) ∧
        (∀ ⦃A : Set ℝ⦄, MeasurableSet A → Measurable fun w ↦ κ w A) ∧
        (∀ ⦃A : Set ℝ⦄, MeasurableSet A → ∀ ⦃B : Set 𝒲⦄, MeasurableSet B →
          μ {ω | U ω ∈ A ∧ W ω ∈ B} = ∫⁻ w in B, κ w A ∂(Measure.map W μ)) ∧
        (∀ w, ∀ t ∈ Set.Icc (0 : ℝ) 1, (κ w).real (Set.Iic t) ≤ t)) := Iff.rfl

/-- An independent super-uniform random variable is conditionally super-uniform via the constant
kernel `w ↦ Measure.map U μ`. -/
theorem IsCondSuperUniform.of_indepFun {Ω 𝒲 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ} {W : Ω → 𝒲}
    (hU : Measurable U) (hW : Measurable W) (hindep : IndepFun U W μ)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | U ω ≤ t} ≤ t) :
    IsCondSuperUniform U W μ := by
  refine ⟨fun _ ↦ Measure.map U μ, fun _ ↦ ⟨by rw [Measure.map_apply hU .univ, Set.preimage_univ,
    measure_univ]⟩,
    fun _ _ ↦ measurable_const, fun A hA B hB ↦ ?_, fun _ t ht ↦ ?_⟩
  · have hset : {ω | U ω ∈ A ∧ W ω ∈ B} = U ⁻¹' A ∩ W ⁻¹' B := rfl
    rw [hset, (indepFun_iff_measure_inter_preimage_eq_mul.mp hindep) A B hA hB,
      setLIntegral_const, Measure.map_apply hU hA, Measure.map_apply hW hB]
  · rw [Measure.real, Measure.map_apply hU measurableSet_Iic]
    exact hsup t ht

/-- A conditionally super-uniform random variable is almost surely strictly positive. -/
theorem IsCondSuperUniform.ae_pos {Ω 𝒲 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    {μ : Measure Ω} {U : Ω → ℝ} {W : Ω → 𝒲} (hU : IsCondSuperUniform U W μ) :
    ∀ᵐ ω ∂μ, 0 < U ω := by
  obtain ⟨κ, hκ_prob, _, hκ_dis, hκ_sup⟩ := hU
  have hzero : μ {ω | U ω ≤ 0} = 0 := by
    have hset : {ω | U ω ≤ 0} = {ω | U ω ∈ Set.Iic (0 : ℝ) ∧ W ω ∈ Set.univ} := by
      ext ω; simp
    rw [hset, hκ_dis measurableSet_Iic MeasurableSet.univ]
    have hκ0 : ∀ w, κ w (Set.Iic (0 : ℝ)) = 0 := fun w ↦ by
      have := hκ_prob w
      have hreal : (κ w).real (Set.Iic (0 : ℝ)) = 0 :=
        le_antisymm (hκ_sup w 0 ⟨le_rfl, zero_le_one⟩) MeasureTheory.measureReal_nonneg
      exact (measureReal_eq_zero_iff).mp hreal
    simp [hκ0]
  have hcompl : {ω | ¬ 0 < U ω} = {ω | U ω ≤ 0} := by ext ω; simp [not_lt]
  rw [ae_iff, hcompl]
  exact hzero

private theorem inv_of_isCondSuperUniform_antitoneOn_fun_aux {Ω 𝒲 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒲] {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → ℝ} {W : Ω → 𝒲}
    (hU_meas : Measurable U) (hW_meas : Measurable W) (hU_le : ∀ᵐ ω ∂μ, U ω ≤ 1)
    (hU_cond : IsCondSuperUniform U W μ) {g : ℝ → 𝒲 → ℝ}
    (hg_meas : Measurable fun x : ℝ × 𝒲 ↦ g x.1 x.2)
    (hg_anti : ∀ w, AntitoneOn (fun u ↦ g u w) (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ w, ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u w)
    {c : 𝒲 → ℝ} (hc_meas : Measurable c) (hc_nonneg : ∀ w, 0 ≤ c w)
    (hc_int : Integrable (fun ω ↦ c (W ω)) μ) :
    let f : Ω → ℝ := fun ω ↦ if U ω ≤ c (W ω) * g (U ω) (W ω) then (g (U ω) (W ω))⁻¹ else 0
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ ∫ ω, c (W ω) ∂μ := by
  intro f
  obtain ⟨κ, hκ_prob, hκ_meas, hκ_dis, hκ_sup⟩ := hU_cond
  let K : Kernel 𝒲 ℝ := ⟨κ, Measure.measurable_of_measurable_coe κ hκ_meas⟩
  have hK_markov : IsMarkovKernel K := ⟨hκ_prob⟩
  have hWU_meas : Measurable fun ω ↦ (W ω, U ω) := hW_meas.prodMk hU_meas
  have hjoint : Measure.map (fun ω ↦ (W ω, U ω)) μ = (Measure.map W μ) ⊗ₘ K := by
    refine Measure.ext_prod fun {B A} hB hA ↦ ?_
    rw [Measure.map_apply hWU_meas (hB.prod hA), Measure.compProd_apply_prod hB hA]
    have hpre : (fun ω ↦ (W ω, U ω)) ⁻¹' (B ×ˢ A) = {ω | U ω ∈ A ∧ W ω ∈ B} := by
      ext ω; simp [and_comm]
    rw [hpre]
    exact hκ_dis hA hB
  have hae_le : ∀ᵐ w ∂(Measure.map W μ), ∀ᵐ u ∂(κ w), u ≤ 1 := by
    have hmap_le : ∀ᵐ x ∂(Measure.map (fun ω ↦ (W ω, U ω)) μ), x.2 ≤ 1 := by
      rw [ae_map_iff hWU_meas.aemeasurable (measurableSet_le measurable_snd measurable_const)]
      exact hU_le
    rw [hjoint] at hmap_le
    exact Measure.ae_ae_of_ae_compProd hmap_le
  let F : 𝒲 × ℝ → ℝ := fun x ↦ if x.2 ≤ c x.1 * g x.2 x.1 then (g x.2 x.1)⁻¹ else 0
  have hg_swap : Measurable fun x : 𝒲 × ℝ ↦ g x.2 x.1 := hg_meas.comp measurable_swap
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_le measurable_snd ((hc_meas.comp measurable_fst).mul hg_swap))
      hg_swap.inv measurable_const
  have hf_meas : Measurable f := hF_meas.comp hWU_meas
  have h_ae_pos : ∀ᵐ ω ∂μ, 0 < U ω :=
    IsCondSuperUniform.ae_pos ⟨κ, hκ_prob, hκ_meas, hκ_dis, hκ_sup⟩
  have hf_nonneg : ∀ᵐ ω ∂μ, 0 ≤ f ω := by
    filter_upwards [h_ae_pos, hU_le] with ω h0 h1
    simp only [f]
    split_ifs
    · exact inv_nonneg.mpr (hg_pos (W ω) (U ω) ⟨h0.le, h1⟩).le
    · exact le_rfl
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ =
      ∫⁻ w, ∫⁻ u, ENNReal.ofReal (F (w, u)) ∂(κ w) ∂(Measure.map W μ) := by
    calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ
        = ∫⁻ x, ENNReal.ofReal (F x) ∂(Measure.map (fun ω ↦ (W ω, U ω)) μ) :=
          (lintegral_map (ENNReal.measurable_ofReal.comp hF_meas) hWU_meas).symm
      _ = ∫⁻ x, ENNReal.ofReal (F x) ∂((Measure.map W μ) ⊗ₘ K) := by rw [hjoint]
      _ = ∫⁻ w, ∫⁻ u, ENNReal.ofReal (F (w, u)) ∂(κ w) ∂(Measure.map W μ) :=
          Measure.lintegral_compProd (ENNReal.measurable_ofReal.comp hF_meas)
  have hinner : ∀ᵐ w ∂(Measure.map W μ),
      ∫⁻ u, ENNReal.ofReal (F (w, u)) ∂(κ w) ≤ ENNReal.ofReal (c w) := by
    filter_upwards [hae_le] with w hw_le
    have := hκ_prob w
    have hκ_pos : ∀ᵐ u ∂(κ w), 0 < u := by
      have hreal : (κ w).real (Set.Iic (0 : ℝ)) = 0 :=
        le_antisymm (hκ_sup w 0 ⟨le_rfl, zero_le_one⟩) MeasureTheory.measureReal_nonneg
      have h0 : κ w (Set.Iic (0 : ℝ)) = 0 := (measureReal_eq_zero_iff).mp hreal
      have hset : {u : ℝ | ¬ 0 < u} = Set.Iic (0 : ℝ) := by ext u; simp [not_lt]
      rw [ae_iff, hset]
      exact h0
    have hFw_nonneg : ∀ᵐ u ∂(κ w), 0 ≤ F (w, u) := by
      filter_upwards [hκ_pos, hw_le] with u hu0 hu1
      simp only [F]
      split_ifs
      · exact inv_nonneg.mpr (hg_pos w u ⟨hu0.le, hu1⟩).le
      · exact le_rfl
    have hFw_int : Integrable (fun u ↦ F (w, u)) (κ w) :=
      integrable_inv_of_superUniform_antitoneOn measurable_id hw_le (hκ_sup w) (hg_anti w)
        (hg_pos w) (hc_nonneg w)
    have hFw_le : ∫ u, F (w, u) ∂(κ w) ≤ c w :=
      integral_inv_le_of_superUniform_antitoneOn measurable_id hw_le (hκ_sup w) (hg_anti w)
        (hg_pos w) (hc_nonneg w)
    rw [← ofReal_integral_eq_lintegral_ofReal hFw_int hFw_nonneg]
    exact ENNReal.ofReal_le_ofReal hFw_le
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal (∫ ω, c (W ω) ∂μ) := by
    calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ
        = ∫⁻ w, ∫⁻ u, ENNReal.ofReal (F (w, u)) ∂(κ w) ∂(Measure.map W μ) := hlint_eq
      _ ≤ ∫⁻ w, ENNReal.ofReal (c w) ∂(Measure.map W μ) := lintegral_mono_ae hinner
      _ = ∫⁻ ω, ENNReal.ofReal (c (W ω)) ∂μ :=
          lintegral_map (ENNReal.measurable_ofReal.comp hc_meas) hW_meas
      _ = ENNReal.ofReal (∫ ω, c (W ω) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hc_int (ae_of_all μ fun ω ↦ hc_nonneg (W ω))).symm
  have hf_int : Integrable f μ :=
    ⟨hf_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hf_nonneg).mpr (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hf_int, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ω ↦ hc_nonneg (W ω))).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg]
  exact hlint_le

/-- Conditional Blanchard--Roquain integrability with `W`-measurable threshold scale `c : 𝒲 → ℝ`:
under `IsCondSuperUniform U W μ` with `U ≤ 1` a.e., jointly measurable `g` that is positive and
antitone in `u ∈ [0, 1]` for each `w`, and nonnegative measurable `c` with `c ∘ W` integrable,
`ω ↦ if U ω ≤ c (W ω) * g (U ω) (W ω) then (g (U ω) (W ω))⁻¹ else 0` is `μ`-integrable. -/
theorem integrable_inv_of_isCondSuperUniform_antitoneOn_fun {Ω 𝒲 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒲] {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → ℝ} {W : Ω → 𝒲}
    (hU_meas : Measurable U) (hW_meas : Measurable W) (hU_le : ∀ᵐ ω ∂μ, U ω ≤ 1)
    (hU_cond : IsCondSuperUniform U W μ) {g : ℝ → 𝒲 → ℝ}
    (hg_meas : Measurable fun x : ℝ × 𝒲 ↦ g x.1 x.2)
    (hg_anti : ∀ w, AntitoneOn (fun u ↦ g u w) (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ w, ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u w)
    {c : 𝒲 → ℝ} (hc_meas : Measurable c) (hc_nonneg : ∀ w, 0 ≤ c w)
    (hc_int : Integrable (fun ω ↦ c (W ω)) μ) :
    Integrable (fun ω ↦ if U ω ≤ c (W ω) * g (U ω) (W ω) then (g (U ω) (W ω))⁻¹ else 0) μ :=
  (inv_of_isCondSuperUniform_antitoneOn_fun_aux hU_meas hW_meas hU_le hU_cond hg_meas hg_anti
    hg_pos hc_meas hc_nonneg hc_int).1

/-- Conditional Blanchard--Roquain bound with `W`-measurable threshold scale `c : 𝒲 → ℝ`:
under the hypotheses of `integrable_inv_of_isCondSuperUniform_antitoneOn_fun`,
`∫ ω, (if U ω ≤ c (W ω) * g (U ω) (W ω) then (g (U ω) (W ω))⁻¹ else 0) ∂μ ≤ ∫ ω, c (W ω) ∂μ`. -/
theorem integral_inv_le_of_isCondSuperUniform_antitoneOn_fun {Ω 𝒲 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒲] {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → ℝ} {W : Ω → 𝒲}
    (hU_meas : Measurable U) (hW_meas : Measurable W) (hU_le : ∀ᵐ ω ∂μ, U ω ≤ 1)
    (hU_cond : IsCondSuperUniform U W μ) {g : ℝ → 𝒲 → ℝ}
    (hg_meas : Measurable fun x : ℝ × 𝒲 ↦ g x.1 x.2)
    (hg_anti : ∀ w, AntitoneOn (fun u ↦ g u w) (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ w, ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u w)
    {c : 𝒲 → ℝ} (hc_meas : Measurable c) (hc_nonneg : ∀ w, 0 ≤ c w)
    (hc_int : Integrable (fun ω ↦ c (W ω)) μ) :
    ∫ ω, (if U ω ≤ c (W ω) * g (U ω) (W ω) then (g (U ω) (W ω))⁻¹ else 0) ∂μ ≤
      ∫ ω, c (W ω) ∂μ :=
  (inv_of_isCondSuperUniform_antitoneOn_fun_aux hU_meas hW_meas hU_le hU_cond hg_meas hg_anti
    hg_pos hc_meas hc_nonneg hc_int).2

/-- Conditional Blanchard--Roquain integrability for a constant threshold scale `c ≥ 0`. -/
theorem integrable_inv_of_isCondSuperUniform_antitoneOn {Ω 𝒲 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒲] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ} {W : Ω → 𝒲}
    (hU_meas : Measurable U) (hW_meas : Measurable W) (hU_le : ∀ᵐ ω ∂μ, U ω ≤ 1)
    (hU_cond : IsCondSuperUniform U W μ) {g : ℝ → 𝒲 → ℝ}
    (hg_meas : Measurable fun x : ℝ × 𝒲 ↦ g x.1 x.2)
    (hg_anti : ∀ w, AntitoneOn (fun u ↦ g u w) (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ w, ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u w)
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun ω ↦ if U ω ≤ c * g (U ω) (W ω) then (g (U ω) (W ω))⁻¹ else 0) μ :=
  integrable_inv_of_isCondSuperUniform_antitoneOn_fun hU_meas hW_meas hU_le hU_cond hg_meas
    hg_anti hg_pos measurable_const (fun _ ↦ hc) (integrable_const c)

/-- Conditional Blanchard--Roquain bound for a constant threshold scale `c ≥ 0`:
`∫ ω, (if U ω ≤ c * g (U ω) (W ω) then (g (U ω) (W ω))⁻¹ else 0) ∂μ ≤ c`. -/
theorem integral_inv_le_of_isCondSuperUniform_antitoneOn {Ω 𝒲 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒲] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ} {W : Ω → 𝒲}
    (hU_meas : Measurable U) (hW_meas : Measurable W) (hU_le : ∀ᵐ ω ∂μ, U ω ≤ 1)
    (hU_cond : IsCondSuperUniform U W μ) {g : ℝ → 𝒲 → ℝ}
    (hg_meas : Measurable fun x : ℝ × 𝒲 ↦ g x.1 x.2)
    (hg_anti : ∀ w, AntitoneOn (fun u ↦ g u w) (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ w, ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u w)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω, (if U ω ≤ c * g (U ω) (W ω) then (g (U ω) (W ω))⁻¹ else 0) ∂μ ≤ c := by
  simpa using integral_inv_le_of_isCondSuperUniform_antitoneOn_fun hU_meas hW_meas hU_le hU_cond
    hg_meas hg_anti hg_pos measurable_const (fun _ ↦ hc) (integrable_const c)

/-- General Benjamini--Yekutieli selective prediction procedure for selection rule `S` at target
FCR level `α`: selects `S p` and constructs `conformalPredSet (p i)` at level
`α * (max 1 (selMinCard S i p)) / #ι`. -/
noncomputable def generalBYProc {ι 𝒴 : Type*} [Fintype ι]
    (S : (ι → 𝒴 → ℝ) → Finset ι) (α : ℝ) (p : ι → 𝒴 → ℝ) : SelectivePredSet ι 𝒴 where
  sel := S p
  pred := fun i ↦
    conformalPredSet (p i) (α * ((max 1 (selMinCard S i p) : ℕ) : ℝ) / (Fintype.card ι : ℝ))

/-- Definitional equality for `(generalBYProc S α p).sel`. -/
theorem generalBYProc_sel {ι 𝒴 : Type*} [Fintype ι]
    (S : (ι → 𝒴 → ℝ) → Finset ι) (α : ℝ) (p : ι → 𝒴 → ℝ) :
    (generalBYProc S α p).sel = S p := rfl

/-- Definitional equality for `(generalBYProc S α p).pred`. -/
theorem generalBYProc_pred {ι 𝒴 : Type*} [Fintype ι]
    (S : (ι → 𝒴 → ℝ) → Finset ι) (α : ℝ) (p : ι → 𝒴 → ℝ) (i : ι) :
    (generalBYProc S α p).pred i =
      conformalPredSet (p i) (α * ((max 1 (selMinCard S i p) : ℕ) : ℝ) / (Fintype.card ι : ℝ)) :=
  rfl

/-- General `p`-value model condition: for every `i : ι`, the remaining `p`-values
`(p ω j y)_{j ≠ i, y}` admit an a.s. representation `Ψ i (p ω i (Y ω i)) (W i ω) j y` that is
coordinate-wise nondecreasing and `[0, 1]`-valued in `u ∈ [0, 1]`, and `p ω i (Y ω i)` is
conditionally super-uniform given `W i ω`. -/
def IsGeneralPValueModel {ι 𝒴 Ω 𝒲 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (p : Ω → ι → 𝒴 → ℝ) (Y : Ω → ι → 𝒴) (W : ι → Ω → 𝒲)
    (Ψ : ι → ℝ → 𝒲 → ι → 𝒴 → ℝ) (μ : Measure Ω) : Prop :=
  (∀ i, ∀ᵐ ω ∂μ, ∀ j ≠ i, ∀ y, p ω j y = Ψ i (p ω i (Y ω i)) (W i ω) j y) ∧
  (∀ i w, ∀ j ≠ i, ∀ y, MonotoneOn (fun u ↦ Ψ i u w j y) (Set.Icc (0 : ℝ) 1)) ∧
  (∀ i w, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j ≠ i, ∀ y, Ψ i u w j y ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i, IsCondSuperUniform (fun ω ↦ p ω i (Y ω i)) (W i) μ)

/-- Definitional equality for `IsGeneralPValueModel`. -/
theorem isGeneralPValueModel_def {ι 𝒴 Ω 𝒲 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (p : Ω → ι → 𝒴 → ℝ) (Y : Ω → ι → 𝒴) (W : ι → Ω → 𝒲)
    (Ψ : ι → ℝ → 𝒲 → ι → 𝒴 → ℝ) (μ : Measure Ω) :
    IsGeneralPValueModel p Y W Ψ μ =
      ((∀ i, ∀ᵐ ω ∂μ, ∀ j ≠ i, ∀ y, p ω j y = Ψ i (p ω i (Y ω i)) (W i ω) j y) ∧
      (∀ i w, ∀ j ≠ i, ∀ y, MonotoneOn (fun u ↦ Ψ i u w j y) (Set.Icc (0 : ℝ) 1)) ∧
      (∀ i w, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j ≠ i, ∀ y, Ψ i u w j y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, IsCondSuperUniform (fun ω ↦ p ω i (Y ω i)) (W i) μ)) := rfl

@[simp, grind =]
theorem isGeneralPValueModel_iff {ι 𝒴 Ω 𝒲 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (p : Ω → ι → 𝒴 → ℝ) (Y : Ω → ι → 𝒴) (W : ι → Ω → 𝒲)
    (Ψ : ι → ℝ → 𝒲 → ι → 𝒴 → ℝ) (μ : Measure Ω) :
    IsGeneralPValueModel p Y W Ψ μ ↔
      ((∀ i, ∀ᵐ ω ∂μ, ∀ j ≠ i, ∀ y, p ω j y = Ψ i (p ω i (Y ω i)) (W i ω) j y) ∧
      (∀ i w, ∀ j ≠ i, ∀ y, MonotoneOn (fun u ↦ Ψ i u w j y) (Set.Icc (0 : ℝ) 1)) ∧
      (∀ i w, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j ≠ i, ∀ y, Ψ i u w j y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, IsCondSuperUniform (fun ω ↦ p ω i (Y ω i)) (W i) μ)) := Iff.rfl

private theorem measurable_of_finite_domain {α β : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-- Integrability of `ω ↦ selectiveFCP (generalBYProc S α (p ω)) (Y ω)` under a finite measure
when `S ∘ p` is a.e. measurable and the true-label `p`-values, conditioning variables, and
represented `selMinCard` maps are measurable. -/
theorem integrable_selectiveFCP_generalBYProc {ι 𝒴 Ω 𝒲 : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace 𝒲] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : (ι → 𝒴 → ℝ) → Finset ι} {α : ℝ}
    {p : Ω → ι → 𝒴 → ℝ} {Y : Ω → ι → 𝒴} {W : ι → Ω → 𝒲}
    {Ψ : ι → ℝ → 𝒲 → ι → 𝒴 → ℝ}
    (hrep : ∀ i, ∀ᵐ ω ∂μ, ∀ j ≠ i, ∀ y, p ω j y = Ψ i (p ω i (Y ω i)) (W i ω) j y)
    (hp_meas : ∀ i, Measurable fun ω ↦ p ω i (Y ω i))
    (hW_meas : ∀ i, Measurable (W i))
    (hS_meas : AEMeasurable (fun ω ↦ S (p ω)) μ)
    (hsmin_meas : ∀ i, Measurable fun x : ℝ × 𝒲 ↦ selMinCard S i (Ψ i x.1 x.2)) :
    Integrable (fun ω ↦ selectiveFCP (generalBYProc S α (p ω)) (Y ω)) μ := by
  classical
  have hrep_all : ∀ᵐ ω ∂μ, ∀ i, ∀ j ≠ i, ∀ y, p ω j y = Ψ i (p ω i (Y ω i)) (W i ω) j y :=
    ae_all_iff.mpr hrep
  let g : ι → Ω → ℝ := fun i ω ↦
    if i ∈ S (p ω) ∧
        p ω i (Y ω i) ≤
          α * ((max 1 (selMinCard S i (Ψ i (p ω i (Y ω i)) (W i ω))) : ℕ) : ℝ) /
            (Fintype.card ι : ℝ)
      then (1 : ℝ) else 0
  let num : Ω → ℝ := fun ω ↦ ∑ i : ι, g i ω
  let den : Ω → ℝ := fun ω ↦ ((max 1 #(S (p ω)) : ℕ) : ℝ)
  have h_ae_eq : (fun ω ↦ selectiveFCP (generalBYProc S α (p ω)) (Y ω)) =ᵐ[μ]
      fun ω ↦ num ω / den ω := by
    filter_upwards [hrep_all] with ω hω
    rw [selectiveFCP_def, generalBYProc_sel]
    simp only [num, den, g]
    congr 1
    have hcard :
        #(@Finset.filter ι (fun i ↦ Y ω i ∉ (generalBYProc S α (p ω)).pred i)
          (Classical.decPred _) (S (p ω))) =
        ∑ i : ι, if i ∈ S (p ω) ∧
            p ω i (Y ω i) ≤
              α * ((max 1 (selMinCard S i (Ψ i (p ω i (Y ω i)) (W i ω))) : ℕ) : ℝ) /
                (Fintype.card ι : ℝ)
          then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (S (p ω)))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hsmin : selMinCard S i (p ω) = selMinCard S i (Ψ i (p ω i (Y ω i)) (W i ω)) :=
          selMinCard_eq_of_eq_ne S fun j hji ↦ funext fun y ↦ hω i j hji y
        simp only [generalBYProc_pred, mem_conformalPredSet_iff, not_lt, hi, true_and, hsmin]
      · intro i _ hi
        simp [hi]
    rw [hcard]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hg_meas : ∀ i, AEMeasurable (g i) μ := by
    intro i
    have hmem : AEMeasurable (fun ω ↦ if i ∈ S (p ω) then (1 : ℝ) else 0) μ :=
      (measurable_of_finite_domain
        (fun T : Finset ι ↦ if i ∈ T then (1 : ℝ) else 0)).comp_aemeasurable hS_meas
    have hthr_meas : Measurable fun ω ↦
        α * ((max 1 (selMinCard S i (Ψ i (p ω i (Y ω i)) (W i ω))) : ℕ) : ℝ) /
          (Fintype.card ι : ℝ) := by
      have h1 : Measurable fun ω ↦ selMinCard S i (Ψ i (p ω i (Y ω i)) (W i ω)) :=
        (hsmin_meas i).comp ((hp_meas i).prodMk (hW_meas i))
      have h2 : Measurable fun ω ↦
          ((max 1 (selMinCard S i (Ψ i (p ω i (Y ω i)) (W i ω))) : ℕ) : ℝ) :=
        (Measurable.of_discrete (f := fun n : ℕ ↦ ((max 1 n : ℕ) : ℝ))).comp h1
      exact (measurable_const.mul h2).div_const _
    have hle_meas : Measurable fun ω ↦
        if p ω i (Y ω i) ≤
            α * ((max 1 (selMinCard S i (Ψ i (p ω i (Y ω i)) (W i ω))) : ℕ) : ℝ) /
              (Fintype.card ι : ℝ)
          then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_le (hp_meas i) hthr_meas) measurable_const measurable_const
    have hprod : g i = fun ω ↦
        (if i ∈ S (p ω) then (1 : ℝ) else 0) *
          (if p ω i (Y ω i) ≤
              α * ((max 1 (selMinCard S i (Ψ i (p ω i (Y ω i)) (W i ω))) : ℕ) : ℝ) /
                (Fintype.card ι : ℝ)
            then (1 : ℝ) else 0) := by
      ext ω
      simp only [g]
      by_cases h1 : i ∈ S (p ω)
      · simp [h1]
      · simp [h1]
    rw [hprod]
    exact hmem.mul hle_meas.aemeasurable
  have hnum_meas : AEMeasurable num μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hg_meas i
  have hden_meas : AEMeasurable den μ :=
    (measurable_of_finite_domain (fun T : Finset ι ↦ ((max 1 #T : ℕ) : ℝ))).comp_aemeasurable
      hS_meas
  have hfcp_meas : AEStronglyMeasurable (fun ω ↦ selectiveFCP (generalBYProc S α (p ω)) (Y ω)) μ :=
    ((hnum_meas.div hden_meas).congr h_ae_eq.symm).aestronglyMeasurable
  refine Integrable.of_bound hfcp_meas 1 (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (selectiveFCP_nonneg _ _)]
  exact selectiveFCP_le_one _ _

/-- General Benjamini--Yekutieli FCR control: under the general `p`-value model
`IsGeneralPValueModel` and a concordant selection rule `IsConcordantSel S`, the selective
prediction procedure `generalBYProc S α` controls FCR at level `α`. -/
theorem generalBY_fcr_le {ι 𝒴 Ω 𝒲 : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    [MeasurableSpace 𝒲] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (ι → 𝒴 → ℝ) → Finset ι} {α : ℝ} (hα : 0 ≤ α)
    {p : Ω → ι → 𝒴 → ℝ} {Y : Ω → ι → 𝒴} {W : ι → Ω → 𝒲}
    {Ψ : ι → ℝ → 𝒲 → ι → 𝒴 → ℝ}
    (hmodel : IsGeneralPValueModel p Y W Ψ μ)
    (hconc : IsConcordantSel S)
    (hp_meas : ∀ i, Measurable fun ω ↦ p ω i (Y ω i))
    (hp_Icc : ∀ᵐ ω ∂μ, ∀ j y, p ω j y ∈ Set.Icc (0 : ℝ) 1)
    (hW_meas : ∀ i, Measurable (W i))
    (hS_meas : AEMeasurable (fun ω ↦ S (p ω)) μ)
    (hsmin_meas : ∀ i, Measurable fun x : ℝ × 𝒲 ↦ selMinCard S i (Ψ i x.1 x.2)) :
    selectiveFCR μ (fun ω ↦ generalBYProc S α (p ω)) Y ≤ α := by
  classical
  obtain ⟨hrep, hΨ_mono, hΨ_Icc, hcond⟩ := hmodel
  have hfcp_int : Integrable (fun ω ↦ selectiveFCP (generalBYProc S α (p ω)) (Y ω)) μ :=
    integrable_selectiveFCP_generalBYProc hrep hp_meas hW_meas hS_meas hsmin_meas
  let c : ℝ := α / (Fintype.card ι : ℝ)
  have hc_nonneg : 0 ≤ c := div_nonneg hα (Nat.cast_nonneg _)
  let g : ι → ℝ → 𝒲 → ℝ := fun i u w ↦ ((max 1 (selMinCard S i (Ψ i u w)) : ℕ) : ℝ)
  let term : ι → Ω → ℝ := fun i ω ↦
    if p ω i (Y ω i) ≤ c * g i (p ω i (Y ω i)) (W i ω)
      then (g i (p ω i (Y ω i)) (W i ω))⁻¹ else 0
  have hg_meas : ∀ i, Measurable fun x : ℝ × 𝒲 ↦ g i x.1 x.2 := fun i ↦
    (Measurable.of_discrete (f := fun n : ℕ ↦ ((max 1 n : ℕ) : ℝ))).comp (hsmin_meas i)
  have hg_anti : ∀ i w, AntitoneOn (fun u ↦ g i u w) (Set.Icc (0 : ℝ) 1) := by
    intro i w u₁ hu₁ u₂ hu₂ hu
    simp only [g]
    have hle : selMinCard S i (Ψ i u₂ w) ≤ selMinCard S i (Ψ i u₁ w) :=
      hconc i (Ψ i u₁ w) (Ψ i u₂ w) fun j hji y ↦
        ⟨hΨ_Icc i w u₁ hu₁ j hji y, hΨ_Icc i w u₂ hu₂ j hji y,
          hΨ_mono i w j hji y hu₁ hu₂ hu⟩
    exact Nat.cast_le.mpr (max_le_max_left 1 hle)
  have hg_pos : ∀ i w, ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g i u w := by
    intro i w u _
    simp only [g]
    have h1 : 1 ≤ max 1 (selMinCard S i (Ψ i u w)) := le_max_left 1 _
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1)
  have hterm_int : ∀ i, Integrable (term i) μ := fun i ↦
    integrable_inv_of_isCondSuperUniform_antitoneOn (hp_meas i) (hW_meas i)
      (hp_Icc.mono fun ω hω ↦ (hω i (Y ω i)).2) (hcond i)
      (hg_meas i) (hg_anti i) (hg_pos i) hc_nonneg
  have hterm_le : ∀ i, ∫ ω, term i ω ∂μ ≤ c := fun i ↦
    integral_inv_le_of_isCondSuperUniform_antitoneOn (hp_meas i) (hW_meas i)
      (hp_Icc.mono fun ω hω ↦ (hω i (Y ω i)).2) (hcond i)
      (hg_meas i) (hg_anti i) (hg_pos i) hc_nonneg
  have hrep_all : ∀ᵐ ω ∂μ, ∀ i, ∀ j ≠ i, ∀ y, p ω j y = Ψ i (p ω i (Y ω i)) (W i ω) j y :=
    ae_all_iff.mpr hrep
  have hpointwise : ∀ᵐ ω ∂μ,
      selectiveFCP (generalBYProc S α (p ω)) (Y ω) ≤ ∑ i : ι, term i ω := by
    filter_upwards [hp_Icc, hrep_all] with ω hIcc hω
    rw [selectiveFCP_def, generalBYProc_sel]
    have hnum_eq :
        ((#(@Finset.filter ι (fun i ↦ Y ω i ∉ (generalBYProc S α (p ω)).pred i)
          (Classical.decPred _) (S (p ω))) : ℕ) : ℝ) / ((max 1 #(S (p ω)) : ℕ) : ℝ) =
        ∑ i ∈ S (p ω),
          if p ω i (Y ω i) ≤
              α * ((max 1 (selMinCard S i (p ω)) : ℕ) : ℝ) / (Fintype.card ι : ℝ)
            then ((max 1 #(S (p ω)) : ℕ) : ℝ)⁻¹ else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [generalBYProc_pred, mem_conformalPredSet_iff, not_lt]
      split_ifs <;> simp [div_eq_mul_inv]
    rw [hnum_eq]
    have hsum_le :
        ∑ i ∈ S (p ω),
          (if p ω i (Y ω i) ≤
              α * ((max 1 (selMinCard S i (p ω)) : ℕ) : ℝ) / (Fintype.card ι : ℝ)
            then ((max 1 #(S (p ω)) : ℕ) : ℝ)⁻¹ else 0) ≤
        ∑ i ∈ S (p ω), term i ω := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hsmin_eq : selMinCard S i (p ω) = selMinCard S i (Ψ i (p ω i (Y ω i)) (W i ω)) :=
        selMinCard_eq_of_eq_ne S fun j hji ↦ funext fun y ↦ hω i j hji y
      have hthr_eq :
          α * ((max 1 (selMinCard S i (p ω)) : ℕ) : ℝ) / (Fintype.card ι : ℝ) =
            c * g i (p ω i (Y ω i)) (W i ω) := by
        simp only [c, g, hsmin_eq]
        ring
      have hsmin_le : selMinCard S i (p ω) ≤ #(S (p ω)) :=
        selMinCard_le_card S (fun y ↦ hIcc i y) hi
      have hmax_le : ((max 1 (selMinCard S i (p ω)) : ℕ) : ℝ) ≤ ((max 1 #(S (p ω)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (max_le_max_left 1 hsmin_le)
      have hmax_pos : (0 : ℝ) < ((max 1 (selMinCard S i (p ω)) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
      simp only [term, hthr_eq]
      split_ifs
      · rw [show g i (p ω i (Y ω i)) (W i ω) = ((max 1 (selMinCard S i (p ω)) : ℕ) : ℝ) by
          simp [g, hsmin_eq]]
        exact inv_anti₀ hmax_pos hmax_le
      · exact le_rfl
    refine hsum_le.trans (Finset.sum_le_univ_sum_of_nonneg fun i ↦ ?_)
    simp only [term, g]
    split_ifs <;> positivity
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [selectiveFCR_def]
  calc ∫ ω, selectiveFCP (generalBYProc S α (p ω)) (Y ω) ∂μ
      ≤ ∫ ω, ∑ i : ι, term i ω ∂μ :=
        integral_mono_ae hfcp_int (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i)
          hpointwise
    _ = ∑ i : ι, ∫ ω, term i ω ∂μ := integral_finsetSum Finset.univ fun i _ ↦ hterm_int i
    _ ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = α := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
        field_simp [hcard_ne]

end GeneralBY

/-! ### 3. Concordant selection rules -/

section ConcordantExamples

/-- Leave-one-out characterization of `selMinCard` for the `InfoSP` selection rule: for `0 ≤ α`
and `∅ ∈ ℐ`, `selMinCard (fun p ↦ infoSPSelection ℐ p α) i p` equals the BH leave-one-out count
`stepUpLeaveOneOutCount (bhThreshold ι α) (fun j ↦ adjustedPValue ℐ (p j)) i`. -/
theorem selMinCard_infoSPSelection_eq_leaveOneOut {ι 𝒴 : Type*} [Fintype ι] [DecidableEq ι]
    (ℐ : Set (Set 𝒴)) {α : ℝ} (hα : 0 ≤ α) (hempty : ∅ ∈ ℐ) (i : ι) (p : ι → 𝒴 → ℝ) :
    selMinCard (fun p ↦ infoSPSelection ℐ p α) i p =
      stepUpLeaveOneOutCount (bhThreshold ι α) (fun j ↦ adjustedPValue ℐ (p j)) i := by
  let S : (ι → 𝒴 → ℝ) → Finset ι := fun p ↦ infoSPSelection ℐ p α
  let q : ι → ℝ := fun j ↦ adjustedPValue ℐ (p j)
  let τ : ℕ → ℝ := bhThreshold ι α
  let k : ℕ := stepUpLeaveOneOutCount τ q i
  have hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι)) :=
    (monotone_bhThreshold ι hα).monotoneOn _
  have hzero_mem : (fun _ : 𝒴 ↦ (0 : ℝ)) ∈ selFeasibleSet S i p := by
    rw [mem_selFeasibleSet_iff]
    refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    let p₀ : ι → 𝒴 → ℝ := Function.update p i (fun _ ↦ 0)
    let q₀ : ι → ℝ := fun j ↦ adjustedPValue ℐ (p₀ j)
    change i ∈ bhRejectionSet α q₀
    rw [bhRejectionSet_def, mem_stepUpSet_iff_le_stepUpLeaveOneOutCount hτ q₀ i]
    have hq0_i : q₀ i = 0 := by
      simp only [q₀, p₀, Function.update_self]
      exact adjustedPValue_zero_of_empty_mem hempty
    rw [hq0_i]
    exact bhThreshold_nonneg ι hα _
  have hcard_eq : ∀ z ∈ selFeasibleSet S i p, #(S (Function.update p i z)) = k := by
    intro z hz
    rw [mem_selFeasibleSet_iff] at hz
    let p_z : ι → 𝒴 → ℝ := Function.update p i z
    let q_z : ι → ℝ := fun j ↦ adjustedPValue ℐ (p_z j)
    have hi : i ∈ stepUpSet τ q_z := hz.2
    have hm1 : 1 ≤ #(stepUpSet τ q_z) := Finset.card_pos.mpr ⟨i, hi⟩
    have hm2 : #(stepUpSet τ q_z) ≤ Fintype.card ι := Finset.card_le_univ _
    have hloo := ((mem_stepUpSet_and_card_eq_iff hτ q_z hm1 hm2).mp ⟨hi, rfl⟩).2
    have hcongr : stepUpLeaveOneOutCount τ q_z i = k :=
      stepUpLeaveOneOutCount_congr τ fun j hji ↦ by simp [q_z, p_z, q, hji]
    exact hloo.symm.trans hcongr
  refine le_antisymm ?_ ?_
  · exact (selMinCard_le_card_of_mem S hzero_mem).trans (hcard_eq _ hzero_mem).le
  · exact le_selMinCard_of_forall_mem S ⟨fun _ ↦ 0, hzero_mem⟩ fun z hz ↦ (hcard_eq z hz).ge

/-- Whenever `i ∈ infoSPSelection ℐ p α` (with `0 ≤ α` and `∅ ∈ ℐ`),
`selMinCard (fun p ↦ infoSPSelection ℐ p α) i p = #(infoSPSelection ℐ p α)`. -/
theorem selMinCard_infoSPSelection_eq_card_of_mem {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    {α : ℝ} (hα : 0 ≤ α) (hempty : ∅ ∈ ℐ) {i : ι} {p : ι → 𝒴 → ℝ}
    (hi : i ∈ infoSPSelection ℐ p α) :
    selMinCard (fun p ↦ infoSPSelection ℐ p α) i p = #(infoSPSelection ℐ p α) := by
  classical
  rw [selMinCard_infoSPSelection_eq_leaveOneOut ℐ hα hempty i p]
  have hτ : MonotoneOn (bhThreshold ι α) (Set.Icc 1 (Fintype.card ι)) :=
    (monotone_bhThreshold ι hα).monotoneOn _
  have hi' : i ∈ stepUpSet (bhThreshold ι α) (fun j ↦ adjustedPValue ℐ (p j)) := hi
  exact ((mem_stepUpSet_and_card_eq_iff hτ _ (Finset.card_pos.mpr ⟨i, hi'⟩)
    (Finset.card_le_univ _)).mp ⟨hi', rfl⟩).2

/-- For `0 ≤ α` and `∅ ∈ ℐ`, `selMinCard` of `infoSPSelection` is always at least `1`. -/
theorem one_le_selMinCard_infoSPSelection {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    {α : ℝ} (hα : 0 ≤ α) (hempty : ∅ ∈ ℐ) (i : ι) (p : ι → 𝒴 → ℝ) :
    1 ≤ selMinCard (fun p ↦ infoSPSelection ℐ p α) i p := by
  classical
  rw [selMinCard_infoSPSelection_eq_leaveOneOut ℐ hα hempty i p]
  exact one_le_stepUpLeaveOneOutCount _ _ i

/-- Concordance of the `InfoSP` selection rule: for `0 ≤ α`, `IsDownwardClosed ℐ`, and `∅ ∈ ℐ`,
`fun p ↦ infoSPSelection ℐ p α` is concordant. -/
theorem isConcordantSel_infoSPSelection {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    {α : ℝ} (hα : 0 ≤ α) (hdown : IsDownwardClosed ℐ) (hempty : ∅ ∈ ℐ) :
    IsConcordantSel (fun p : ι → 𝒴 → ℝ ↦ infoSPSelection ℐ p α) := by
  classical
  intro i p p' hpp'
  rw [selMinCard_infoSPSelection_eq_leaveOneOut ℐ hα hempty i p,
    selMinCard_infoSPSelection_eq_leaveOneOut ℐ hα hempty i p']
  let τ := bhThreshold ι α
  let q := fun j ↦ adjustedPValue ℐ (p j)
  let q' := fun j ↦ adjustedPValue ℐ (p' j)
  refine le_stepUpLeaveOneOutCount_of_le τ q i (one_le_stepUpLeaveOneOutCount τ q' i)
    (stepUpLeaveOneOutCount_le_card τ q' i) ?_
  refine (stepUpLeaveOneOutCount_le_one_add_card_filter τ q' i).trans ?_
  refine Nat.add_le_add_left (Finset.card_le_card fun j hj ↦ ?_) 1
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
  refine ⟨hj.1, (adjustedPValue_mono_of_downward hdown fun y ↦ (hpp' j hj.1 y).2.2).trans hj.2⟩

/-- On every selected index, `generalBYProc` instantiated with `infoSPSelection` produces the exact
same selection set and prediction sets as `infoSPProc`. -/
theorem generalBYProc_infoSPSelection_eq_infoSPProc {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    {α : ℝ} (hα : 0 ≤ α) (hempty : ∅ ∈ ℐ) (p : ι → 𝒴 → ℝ) :
    (generalBYProc (fun p ↦ infoSPSelection ℐ p α) α p).sel = (infoSPProc ℐ p α).sel ∧
      ∀ i ∈ (infoSPProc ℐ p α).sel,
        (generalBYProc (fun p ↦ infoSPSelection ℐ p α) α p).pred i = (infoSPProc ℐ p α).pred i := by
  refine ⟨rfl, fun i hi ↦ ?_⟩
  rw [infoSPProc_sel] at hi
  rw [generalBYProc_pred, infoSPProc_pred, infoSPThreshold_def,
    selMinCard_infoSPSelection_eq_card_of_mem ℐ hα hempty hi]
  have h1 : 1 ≤ #(infoSPSelection ℐ p α) := Finset.card_pos.mpr ⟨i, hi⟩
  rw [max_eq_right h1]

/-- For `0 ≤ α` and `∅ ∈ ℐ`, `generalBYProc` with `infoSPSelection` has the exact same FCP as
`infoSPProc`. -/
theorem selectiveFCP_generalBYProc_infoSPSelection_eq {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    {α : ℝ} (hα : 0 ≤ α) (hempty : ∅ ∈ ℐ) (p : ι → 𝒴 → ℝ) (Y : ι → 𝒴) :
    selectiveFCP (generalBYProc (fun p ↦ infoSPSelection ℐ p α) α p) Y =
      selectiveFCP (infoSPProc ℐ p α) Y := by
  classical
  obtain ⟨hsel, hpred⟩ := generalBYProc_infoSPSelection_eq_infoSPProc ℐ hα hempty p
  rw [selectiveFCP_def, selectiveFCP_def, hsel]
  have hfilt :
      @Finset.filter ι
        (fun i ↦ Y i ∉ (generalBYProc (fun p ↦ infoSPSelection ℐ p α) α p).pred i)
        (Classical.decPred _) (infoSPProc ℐ p α).sel =
      @Finset.filter ι
        (fun i ↦ Y i ∉ (infoSPProc ℐ p α).pred i)
        (Classical.decPred _) (infoSPProc ℐ p α).sel := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, hnot⟩
      rw [hpred i hi] at hnot
      exact ⟨hi, hnot⟩
    · rintro ⟨hi, hnot⟩
      rw [← hpred i hi] at hnot
      exact ⟨hi, hnot⟩
  rw [hfilt]

/-- Monotone `p`-value-based thresholding selection rule: `{i | f (p i) ≤ t}`. -/
noncomputable def monotoneThresholdSel {ι 𝒴 : Type*} [Fintype ι] (f : (𝒴 → ℝ) → ℝ) (t : ℝ)
    (p : ι → 𝒴 → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ f (p i) ≤ t

/-- Definitional equality for `monotoneThresholdSel`. -/
theorem monotoneThresholdSel_def {ι 𝒴 : Type*} [Fintype ι] (f : (𝒴 → ℝ) → ℝ) (t : ℝ)
    (p : ι → 𝒴 → ℝ) :
    monotoneThresholdSel f t p =
      @Finset.filter ι (fun i ↦ f (p i) ≤ t) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_monotoneThresholdSel_iff {ι 𝒴 : Type*} [Fintype ι] (f : (𝒴 → ℝ) → ℝ) (t : ℝ)
    (p : ι → 𝒴 → ℝ) (i : ι) :
    i ∈ monotoneThresholdSel f t p ↔ f (p i) ≤ t := by
  classical
  simp [monotoneThresholdSel_def]

/-- Exact formula for `selMinCard` of `monotoneThresholdSel f t`:
`(1 + #{j ≠ i | f (p j) ≤ t})` if some `z ∈ [0, 1]^𝒴` satisfies `f z ≤ t`, and `0` otherwise. -/
theorem selMinCard_monotoneThresholdSel {ι 𝒴 : Type*} [Fintype ι] [DecidableEq ι]
    (f : (𝒴 → ℝ) → ℝ) (t : ℝ) (i : ι) (p : ι → 𝒴 → ℝ) :
    selMinCard (monotoneThresholdSel f t) i p =
      @ite ℕ (∃ z : 𝒴 → ℝ, (∀ y, z y ∈ Set.Icc (0 : ℝ) 1) ∧ f z ≤ t) (Classical.propDecidable _)
        (1 + #(@Finset.filter ι (fun j ↦ f (p j) ≤ t) (Classical.decPred _) (Finset.univ.erase i)))
        0 := by
  classical
  have hfeas : selFeasibleSet (monotoneThresholdSel f t) i p =
      {z : 𝒴 → ℝ | (∀ y, z y ∈ Set.Icc (0 : ℝ) 1) ∧ f z ≤ t} := by
    ext z
    simp [mem_selFeasibleSet_iff, mem_monotoneThresholdSel_iff]
  split_ifs with hex
  · obtain ⟨z₀, hz₀_Icc, hz₀_le⟩ := hex
    have hz₀_mem : z₀ ∈ selFeasibleSet (monotoneThresholdSel f t) i p := by
      rw [hfeas]; exact ⟨hz₀_Icc, hz₀_le⟩
    have hcard : ∀ z ∈ selFeasibleSet (monotoneThresholdSel f t) i p,
        #(monotoneThresholdSel f t (Function.update p i z)) =
          1 + #((Finset.univ.erase i).filter fun j ↦ f (p j) ≤ t) := by
      intro z hz
      rw [hfeas] at hz
      have hsplit : monotoneThresholdSel f t (Function.update p i z) =
          insert i ((Finset.univ.erase i).filter fun j ↦ f (p j) ≤ t) := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp [mem_monotoneThresholdSel_iff, hz.2]
        · simp [mem_monotoneThresholdSel_iff, hji]
      rw [hsplit, Finset.card_insert_of_notMem (by simp), add_comm]
    refine le_antisymm ?_ ?_
    · exact (selMinCard_le_card_of_mem _ hz₀_mem).trans (hcard z₀ hz₀_mem).le
    · exact le_selMinCard_of_forall_mem _ ⟨z₀, hz₀_mem⟩ fun z hz ↦ (hcard z hz).ge
  · have hem : selFeasibleSet (monotoneThresholdSel f t) i p = ∅ := by
      rw [hfeas, Set.eq_empty_iff_forall_notMem]
      intro z hz
      exact hex ⟨z, hz⟩
    exact selMinCard_eq_zero_of_empty _ hem

/-- Every monotone `p`-value-based thresholding rule `monotoneThresholdSel f t` is concordant. -/
theorem isConcordantSel_monotoneThresholdSel {ι 𝒴 : Type*} [Fintype ι] (f : (𝒴 → ℝ) → ℝ)
    (hf : ∀ ⦃z z' : 𝒴 → ℝ⦄, (∀ y, z y ∈ Set.Icc (0 : ℝ) 1) → (∀ y, z' y ∈ Set.Icc (0 : ℝ) 1) →
      (∀ y, z y ≤ z' y) → f z ≤ f z')
    (t : ℝ) :
    IsConcordantSel (monotoneThresholdSel (ι := ι) f t) := by
  classical
  intro i p p' hpp'
  rw [selMinCard_monotoneThresholdSel f t i p, selMinCard_monotoneThresholdSel f t i p']
  split_ifs
  · refine Nat.add_le_add_left (Finset.card_le_card fun j hj ↦ ?_) 1
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact ⟨hj.1, (hf (fun y ↦ (hpp' j hj.1 y).1) (fun y ↦ (hpp' j hj.1 y).2.1)
      (fun y ↦ (hpp' j hj.1 y).2.2)).trans hj.2⟩
  · exact le_rfl

/-- Top-`k` selection counterexample with ties on `Fin 3` (`k = 2`): there exists a deterministic
top-2 selection rule selecting the 2 smallest `p i y₀` values (breaking ties by index) that is
not concordant. -/
theorem exists_topK_not_isConcordantSel {𝒴 : Type*} (y₀ : 𝒴) :
    ∃ S : (Fin 3 → 𝒴 → ℝ) → Finset (Fin 3),
      (∀ p, #(S p) = 2) ∧
      (∀ p, ∀ i ∈ S p, ∀ j ∉ S p, p i y₀ ≤ p j y₀) ∧
      ¬ IsConcordantSel S := by
  classical
  let S : (Fin 3 → 𝒴 → ℝ) → Finset (Fin 3) := fun p ↦
    if p 0 y₀ ≤ p 2 y₀ ∧ p 1 y₀ ≤ p 2 y₀ then ({0, 1} : Finset (Fin 3))
    else if p 0 y₀ ≤ p 1 y₀ ∧ p 2 y₀ < p 1 y₀ then ({0, 2} : Finset (Fin 3))
    else ({1, 2} : Finset (Fin 3))
  have hcard : ∀ p, #(S p) = 2 := by
    intro p
    simp only [S]
    split_ifs <;> decide
  have htop : ∀ p, ∀ i ∈ S p, ∀ j ∉ S p, p i y₀ ≤ p j y₀ := by
    intro p i hi j hj
    simp only [S] at hi hj
    split_ifs at hi hj with h1 h2
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> fin_cases j <;> simp_all [le_of_lt]
    · have h01 : p 1 y₀ ≤ p 0 y₀ := by
        by_contra hlt
        push Not at hlt
        have h12 : p 1 y₀ ≤ p 2 y₀ := by
          by_contra hgt
          exact h2 ⟨hlt.le, not_le.mp hgt⟩
        exact h1 ⟨hlt.le.trans h12, h12⟩
      have h20 : p 2 y₀ < p 0 y₀ := by
        by_contra hle
        exact h1 ⟨not_lt.mp hle, h01.trans (not_lt.mp hle)⟩
      fin_cases i <;> fin_cases j <;> simp_all [le_of_lt]
  refine ⟨S, hcard, htop, ?_⟩
  intro hconc
  let p : Fin 3 → 𝒴 → ℝ := fun _ _ ↦ 0
  let p' : Fin 3 → 𝒴 → ℝ := fun j _ ↦ if j = 1 then 1 / 2 else 0
  have hpp' : ∀ j ≠ (2 : Fin 3), ∀ y,
      p j y ∈ Set.Icc (0 : ℝ) 1 ∧ p' j y ∈ Set.Icc (0 : ℝ) 1 ∧ p j y ≤ p' j y := by
    intro j _ _
    simp only [p, p']
    split_ifs <;> constructor <;> norm_num
  have hle := hconc 2 p p' hpp'
  have hem : selFeasibleSet S 2 p = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    rw [mem_selFeasibleSet_iff] at hz
    have hz0 : 0 ≤ z y₀ := (hz.1 y₀).1
    have hS : S (Function.update p 2 z) = ({0, 1} : Finset (Fin 3)) := by
      simp only [S]
      rw [ite_eq_left_iff]
      intro hnot
      exfalso
      apply hnot
      constructor <;> simp [p, hz0]
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := hS ▸ hz.2
    revert h2; decide
  have hs0 : selMinCard S 2 p = 0 := selMinCard_eq_zero_of_empty S hem
  have hz'_mem : (fun _ : 𝒴 ↦ (0 : ℝ)) ∈ selFeasibleSet S 2 p' := by
    rw [mem_selFeasibleSet_iff]
    refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hS : S (Function.update p' 2 (fun _ ↦ 0)) = ({0, 2} : Finset (Fin 3)) := by
      simp only [S]
      split_ifs with h1 h2
      · exfalso; simp [p'] at h1; norm_num at h1
      · rfl
      · exfalso; apply h2; simp [p']
    rw [hS]
    decide
  have hs2 : 2 ≤ selMinCard S 2 p' :=
    le_selMinCard_of_forall_mem S ⟨fun _ ↦ 0, hz'_mem⟩ fun z _ ↦ (hcard _).ge
  omega

/-- If a selection rule `S` always has constant cardinality `k` and `selFeasibleSet S i p` is
nonempty, then `selMinCard S i p = k`. -/
theorem selMinCard_eq_const_of_card_eq_and_nonempty {ι 𝒴 : Type*} {S : (ι → 𝒴 → ℝ) → Finset ι}
    {k : ℕ} (hcard : ∀ q, #(S q) = k) {i : ι} {p : ι → 𝒴 → ℝ}
    (hne : (selFeasibleSet S i p).Nonempty) :
    selMinCard S i p = k := by
  classical
  obtain ⟨z, hz⟩ := hne
  refine le_antisymm ?_ ?_
  · exact (selMinCard_le_card_of_mem S hz).trans (hcard _).le
  · exact le_selMinCard_of_forall_mem S ⟨z, hz⟩ fun _ _ ↦ (hcard _).ge

/-- A constant-cardinality selection rule whose feasible set `selFeasibleSet S i p` is always
nonempty on `[0, 1]`-valued `p_{-i}` is concordant. -/
theorem isConcordantSel_of_card_eq_and_nonempty {ι 𝒴 : Type*} {S : (ι → 𝒴 → ℝ) → Finset ι}
    {k : ℕ} (hcard : ∀ q, #(S q) = k)
    (hne : ∀ (i : ι) (p : ι → 𝒴 → ℝ),
      (∀ j ≠ i, ∀ y, p j y ∈ Set.Icc (0 : ℝ) 1) → (selFeasibleSet S i p).Nonempty) :
    IsConcordantSel S := by
  intro i p p' hpp'
  rw [selMinCard_eq_const_of_card_eq_and_nonempty hcard (hne i p fun j hj y ↦ (hpp' j hj y).1),
    selMinCard_eq_const_of_card_eq_and_nonempty hcard (hne i p' fun j hj y ↦ (hpp' j hj y).2.1)]

/-- Top-`k` minimal cardinality under a score `f : (𝒴 → ℝ) → ℝ` taking arbitrarily small positive
values on `[0, 1]^𝒴`: if `S` has constant cardinality `k` and always selects any index strictly
minimizing `f (q ·)`, and `0 < f (p j)` for all `j ≠ i`, then `selMinCard S i p = k`. -/
theorem selMinCard_eq_const_of_topK_surjective {ι 𝒴 : Type*} [Finite ι]
    {S : (ι → 𝒴 → ℝ) → Finset ι} {k : ℕ} (hcard : ∀ q, #(S q) = k)
    (f : (𝒴 → ℝ) → ℝ)
    (hselect : ∀ (q : ι → 𝒴 → ℝ) (i : ι), (∀ j ≠ i, f (q i) < f (q j)) → i ∈ S q)
    (hsmall : ∀ r > 0, ∃ z : 𝒴 → ℝ, (∀ y, z y ∈ Set.Icc (0 : ℝ) 1) ∧ f z < r)
    {i : ι} {p : ι → 𝒴 → ℝ} (hpos : ∀ j ≠ i, 0 < f (p j)) :
    selMinCard S i p = k := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine selMinCard_eq_const_of_card_eq_and_nonempty hcard ?_
  by_cases hother : (Finset.univ.erase i).Nonempty
  · obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image (Finset.univ.erase i)
      (fun j ↦ f (p j)) hother
    have hr : 0 < f (p j₀) := hpos j₀ (Finset.mem_erase.mp hj₀_mem).1
    obtain ⟨z, hz_Icc, hz_lt⟩ := hsmall (f (p j₀)) hr
    refine ⟨z, (mem_selFeasibleSet_iff S i p z).mpr ⟨hz_Icc, ?_⟩⟩
    refine hselect (Function.update p i z) i fun j hji ↦ ?_
    simp only [Function.update_self, Function.update_of_ne hji]
    exact hz_lt.trans_le (hj₀_min j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
  · obtain ⟨z, hz_Icc, _⟩ := hsmall 1 zero_lt_one
    refine ⟨z, (mem_selFeasibleSet_iff S i p z).mpr ⟨hz_Icc, ?_⟩⟩
    refine hselect (Function.update p i z) i fun j hji ↦ ?_
    exfalso
    exact hother ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩

end ConcordantExamples

/-! ### 4. Concrete `[Nontrivial]` non-vacuity witness -/

section Witness

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 2` jointly verifying
`IsGeneralPValueModel`, `isConcordantSel_infoSPSelection`, and `generalBY_fcr_le` with strictly
positive FCR (`selectiveFCR = 1 / 4 ≤ 1 / 2`). -/
theorem general_by_infoSP_nonvacuous :
    ∃ (μ : Measure (Fin 2 × Fin 2)) (p : Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℝ)
      (Y : Fin 2 × Fin 2 → Fin 2 → Fin 2) (W : Fin 2 → Fin 2 × Fin 2 → Fin 2)
      (Ψ : Fin 2 → ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ),
      let ℐ : Set (Set (Fin 2)) := {C | (0 : Fin 2) ∉ C}
      let S : (Fin 2 → Fin 2 → ℝ) → Finset (Fin 2) := fun q ↦ infoSPSelection ℐ q (1 / 2)
      Nontrivial (Fin 2) ∧
      IsProbabilityMeasure μ ∧
      IsGeneralPValueModel p Y W Ψ μ ∧
      IsConcordantSel S ∧
      selectiveFCR μ (fun ω ↦ generalBYProc S (1 / 2) (p ω)) Y = 1 / 4 ∧
      0 < selectiveFCR μ (fun ω ↦ generalBYProc S (1 / 2) (p ω)) Y ∧
      selectiveFCR μ (fun ω ↦ generalBYProc S (1 / 2) (p ω)) Y ≤ 1 / 2 := by
  classical
  let w : ℝ≥0 := 1 / 2
  let ν : Measure (Fin 2) := (w : ℝ≥0∞) • Measure.dirac 0 + (w : ℝ≥0∞) • Measure.dirac 1
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact_mod_cast (by norm_num [w] : (w + w : ℝ≥0) = 1)⟩
  let μ : Measure (Fin 2 × Fin 2) := ν.prod ν
  have hμ_prob : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure ν ν
  let u : Fin 2 → ℝ := fun a ↦ if a = 0 then 1 / 2 else 1
  let ℐ : Set (Set (Fin 2)) := {C | (0 : Fin 2) ∉ C}
  let S : (Fin 2 → Fin 2 → ℝ) → Finset (Fin 2) := fun q ↦ infoSPSelection ℐ q (1 / 2)
  let p : Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℝ := fun ω i y ↦
    if i = 0 then (if y = 0 then u ω.1 else 1) else (if y = 0 then u ω.2 else 1)
  let Y : Fin 2 × Fin 2 → Fin 2 → Fin 2 := fun _ _ ↦ 0
  let W : Fin 2 → Fin 2 × Fin 2 → Fin 2 := fun i ω ↦ if i = 0 then ω.2 else ω.1
  let Ψ : Fin 2 → ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ := fun i _ w' j y ↦
    if j = i then 1 else (if y = 0 then u w' else 1)
  have hu_Icc : ∀ a : Fin 2, u a ∈ Set.Icc (0 : ℝ) 1 := fun a ↦ by
    fin_cases a
    · simp [u]; norm_num
    · simp [u]
  have hu_sup : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Measure.map u ν).real (Set.Iic t) ≤ t := by
    intro t ht
    rw [Measure.real, Measure.map_apply Measurable.of_discrete measurableSet_Iic]
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply, Set.mem_preimage,
      Set.mem_Iic, Set.indicator_apply, Pi.one_apply, smul_eq_mul]
    have h0 : ((w : ℝ≥0∞) * if u 0 ≤ t then 1 else 0) ≠ ∞ := by split_ifs <;> simp
    have h1 : ((w : ℝ≥0∞) * if u 1 ≤ t then 1 else 0) ≠ ∞ := by split_ifs <;> simp
    rw [ENNReal.toReal_add h0 h1, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    have hu0 : u 0 = 1 / 2 := rfl
    have hu1 : u 1 = 1 := rfl
    rw [hu0, hu1]
    split_ifs <;> simp [w] <;> linarith [ht.1, ht.2]
  have hcond : ∀ i, IsCondSuperUniform (fun ω ↦ p ω i (Y ω i)) (W i) μ := by
    intro i
    refine ⟨fun _ ↦ Measure.map u ν,
      fun _ ↦ ⟨by rw [Measure.map_apply Measurable.of_discrete .univ, Set.preimage_univ,
        measure_univ]⟩,
      fun _ _ ↦ measurable_const, fun A hA B hB ↦ ?_, fun _ t ht ↦ hu_sup t ht⟩
    rw [setLIntegral_const, Measure.map_apply Measurable.of_discrete hA,
      Measure.map_apply Measurable.of_discrete hB]
    fin_cases i
    · have hset : {ω : Fin 2 × Fin 2 | p ω 0 (Y ω 0) ∈ A ∧ W 0 ω ∈ B} = (u ⁻¹' A) ×ˢ B := by
        ext ⟨a, b⟩; simp [p, Y, W]
      have hpre : W 0 ⁻¹' B = Set.univ ×ˢ B := by ext ⟨a, b⟩; simp [W]
      change μ {ω : Fin 2 × Fin 2 | p ω 0 (Y ω 0) ∈ A ∧ W 0 ω ∈ B} =
        ν (u ⁻¹' A) * μ (W 0 ⁻¹' B)
      rw [hset, hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
    · have hset : {ω : Fin 2 × Fin 2 | p ω 1 (Y ω 1) ∈ A ∧ W 1 ω ∈ B} = B ×ˢ (u ⁻¹' A) := by
        ext ⟨a, b⟩; simp [p, Y, W, and_comm]
      have hpre : W 1 ⁻¹' B = B ×ˢ Set.univ := by ext ⟨a, b⟩; simp [W]
      change μ {ω : Fin 2 × Fin 2 | p ω 1 (Y ω 1) ∈ A ∧ W 1 ω ∈ B} =
        ν (u ⁻¹' A) * μ (W 1 ⁻¹' B)
      rw [hset, hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_comm]
  have hmodel : IsGeneralPValueModel p Y W Ψ μ := by
    refine ⟨fun i ↦ ae_of_all μ fun ω j hji y ↦ ?_,
      fun i w' j hji y _ _ _ _ _ ↦ le_rfl,
      fun i w' _ _ j hji y ↦ ?_, hcond⟩
    · fin_cases i <;> fin_cases j <;> simp [p, W, Ψ] at hji ⊢
    · simp only [Ψ, hji, ↓reduceIte]
      split_ifs
      · exact hu_Icc w'
      · exact ⟨zero_le_one, le_rfl⟩
  have hdown : IsDownwardClosed ℐ := fun _ _ hsub hC h0 ↦ hC (hsub h0)
  have hempty : ∅ ∈ ℐ := by simp [ℐ]
  have hconc : IsConcordantSel S :=
    isConcordantSel_infoSPSelection ℐ (by norm_num) hdown hempty
  have hfcr_le : selectiveFCR μ (fun ω ↦ generalBYProc S (1 / 2) (p ω)) Y ≤ 1 / 2 :=
    generalBY_fcr_le (by norm_num) hmodel hconc
      (fun _ ↦ Measurable.of_discrete)
      (ae_of_all μ fun ω j y ↦ by
        simp only [p]
        split_ifs
        · exact hu_Icc ω.1
        · exact ⟨zero_le_one, le_rfl⟩
        · exact hu_Icc ω.2
        · exact ⟨zero_le_one, le_rfl⟩)
      (fun _ ↦ Measurable.of_discrete)
      Measurable.of_discrete.aemeasurable
      (fun i ↦ (Measurable.of_discrete (f := fun w' : Fin 2 ↦ selMinCard S i (Ψ i 0 w'))).comp
        measurable_snd)
  have hq_eval : ∀ ω i, adjustedPValue ℐ (p ω i) = p ω i 0 := fun ω i ↦ by
    have h01 : p ω i 0 ∈ Set.Icc (0 : ℝ) 1 := by
      fin_cases i
      · simpa [p] using hu_Icc ω.1
      · simpa [p] using hu_Icc ω.2
    exact adjustedPValue_excludeOne (0 : Fin 2) h01.1 h01.2
  have hS_00 : S (p (0, 0)) = Finset.univ := by
    ext i
    simp only [S, infoSPSelection_def, bhRejectionSet_def, mem_stepUpSet_iff, Finset.mem_univ,
      iff_true, hq_eval]
    have hτ2 : bhThreshold (Fin 2) (1 / 2) 2 = 1 / 2 := by rw [bhThreshold_def]; norm_num
    have hge : 2 ≤ stepUpCount (bhThreshold (Fin 2) (1 / 2)) (fun j ↦ p (0, 0) j 0) := by
      refine le_stepUpCount_of_le_card_filter _ _ (by norm_num) (by simp) ?_
      rw [hτ2]
      have hall : (Finset.univ.filter fun j : Fin 2 ↦ p (0, 0) j 0 ≤ 1 / 2) = Finset.univ := by
        ext j; fin_cases j <;> simp [p, u]
      rw [hall, Finset.card_univ, Fintype.card_fin]
    have hle : stepUpCount (bhThreshold (Fin 2) (1 / 2)) (fun j ↦ p (0, 0) j 0) ≤ 2 :=
      stepUpCount_le_card _ _
    have heq : stepUpCount (bhThreshold (Fin 2) (1 / 2)) (fun j ↦ p (0, 0) j 0) = 2 :=
      le_antisymm hle hge
    rw [heq, hτ2]
    refine ⟨by norm_num, ?_⟩
    fin_cases i <;> simp [p, u]
  have hS_ne00 : ∀ ω : Fin 2 × Fin 2, ω ≠ (0, 0) → S (p ω) = ∅ := by
    intro ω hne
    rw [show S (p ω) = stepUpSet (bhThreshold (Fin 2) (1 / 2)) (fun j ↦ p ω j 0) by
      simp [S, infoSPSelection_def, bhRejectionSet_def, hq_eval]]
    rw [stepUpSet_eq_empty_iff]
    by_contra h0
    have hpos : 0 < stepUpCount (bhThreshold (Fin 2) (1 / 2)) (fun j ↦ p ω j 0) :=
      Nat.pos_of_ne_zero h0
    have hle2 : stepUpCount (bhThreshold (Fin 2) (1 / 2)) (fun j ↦ p ω j 0) ≤ 2 :=
      stepUpCount_le_card _ _
    have hcard := stepUpCount_le_card_filter_of_pos (bhThreshold (Fin 2) (1 / 2))
      (fun j ↦ p ω j 0) hpos
    have hτ1 : bhThreshold (Fin 2) (1 / 2) 1 = 1 / 4 := by rw [bhThreshold_def]; norm_num
    have hτ2 : bhThreshold (Fin 2) (1 / 2) 2 = 1 / 2 := by rw [bhThreshold_def]; norm_num
    have hcases : stepUpCount (bhThreshold (Fin 2) (1 / 2)) (fun j ↦ p ω j 0) = 1 ∨
        stepUpCount (bhThreshold (Fin 2) (1 / 2)) (fun j ↦ p ω j 0) = 2 := by omega
    rcases hcases with h1 | h2
    · rw [h1, hτ1] at hcard
      have hem : (Finset.univ.filter fun j : Fin 2 ↦ p ω j 0 ≤ 1 / 4) = ∅ := by
        ext j
        rcases ω with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> fin_cases j <;> simp [p, u] <;> norm_num
      rw [hem] at hcard
      simp at hcard
    · rw [h2, hτ2] at hcard
      rcases ω with ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · exact hne rfl
      · have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ p (0, 1) j 0 ≤ 1 / 2) = {0} := by
          ext j; fin_cases j
          · simp [p, u]
          · simp [p, u]; norm_num
        change 2 ≤ #(Finset.univ.filter fun j : Fin 2 ↦ p (0, 1) j 0 ≤ 1 / 2) at hcard
        rw [hfilt] at hcard
        simp at hcard
      · have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ p (1, 0) j 0 ≤ 1 / 2) = {1} := by
          ext j; fin_cases j
          · simp [p, u]; norm_num
          · simp [p, u]
        change 2 ≤ #(Finset.univ.filter fun j : Fin 2 ↦ p (1, 0) j 0 ≤ 1 / 2) at hcard
        rw [hfilt] at hcard
        simp at hcard
      · have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ p (1, 1) j 0 ≤ 1 / 2) = ∅ := by
          ext j; fin_cases j <;> simp [p, u] <;> norm_num
        change 2 ≤ #(Finset.univ.filter fun j : Fin 2 ↦ p (1, 1) j 0 ≤ 1 / 2) at hcard
        rw [hfilt] at hcard
        simp at hcard
  have hfcp_eval : ∀ ω : Fin 2 × Fin 2,
      selectiveFCP (generalBYProc S (1 / 2) (p ω)) (Y ω) = if ω = (0, 0) then 1 else 0 := by
    intro ω
    rw [selectiveFCP_generalBYProc_infoSPSelection_eq ℐ (by norm_num) hempty]
    split_ifs with h00
    · subst h00
      have hsel00 : infoSPSelection ℐ (p (0, 0)) (1 / 2) = Finset.univ := hS_00
      rw [selectiveFCP_def, infoSPProc_sel, hsel00]
      have hthr : infoSPThreshold ℐ (p (0, 0)) (1 / 2) = 1 / 2 := by
        rw [infoSPThreshold_def, hsel00]
        norm_num
      have hfilt : @Finset.filter (Fin 2)
          (fun i ↦ Y (0, 0) i ∉ (infoSPProc ℐ (p (0, 0)) (1 / 2)).pred i)
          (Classical.decPred _) Finset.univ = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, infoSPProc_pred,
          mem_conformalPredSet_iff, not_lt, hthr, Y]
        fin_cases i <;> simp [p, u]
      rw [hfilt]
      norm_num
    · exact selectiveFCP_of_sel_empty _ (hS_ne00 ω h00) _
  have hfcr_eq : selectiveFCR μ (fun ω ↦ generalBYProc S (1 / 2) (p ω)) Y = 1 / 4 := by
    rw [selectiveFCR_def]
    simp_rw [hfcp_eval]
    have hind : (fun ω : Fin 2 × Fin 2 ↦ if ω = (0, 0) then (1 : ℝ) else 0) =
        ({(0, 0)} : Set (Fin 2 × Fin 2)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Set.indicator_apply]
    rw [hind, integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul,
      mul_one, Measure.real]
    have hsing : ({(0, 0)} : Set (Fin 2 × Fin 2)) = ({0} : Set (Fin 2)) ×ˢ ({0} : Set (Fin 2)) := by
      ext ⟨a, b⟩; simp
    rw [hsing, Measure.prod_prod]
    have hν0 : ν {0} = (w : ℝ≥0∞) := by
      simp [ν]
    rw [hν0, ENNReal.toReal_mul, ENNReal.coe_toReal]
    norm_num [w]
  exact ⟨μ, p, Y, W, Ψ, inferInstance, hμ_prob, hmodel, hconc, hfcr_eq,
    by rw [hfcr_eq]; norm_num, hfcr_le⟩

end Witness

end Papers.arxiv_2403_12295
