module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simone Cuonzo and Nina Deliu, "Conformal Prediction Intervals with Tail-Specific Guarantees",
arXiv:2606.18199v1 (2026-06-16), https://arxiv.org/abs/2606.18199v1. Original paper copyright
(c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_18199.Scores
public import Papers.arxiv_2606_18199.ShortTerm

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Short-Term DtACI Conditional Intersection Coverage and Lipschitz Local Coverage Control

Formalization of two-sided conditional intersection-coverage bridges, Lipschitz local conditional
coverage deviation bounds, and concrete intended-domain joint non-vacuity witnesses for parallel
`DtACI` from `arXiv:2606.18199` (2026-06-16).

## Main declarations

- **Online intersection sets, clipping invariance & conditional-coverage bridges**:
  `Papers.«arxiv-2606.18199».onlineIntersectionSet`,
  `Papers.«arxiv-2606.18199».onlineIntersectionSet_conformalQuantileFun`,
  `Papers.«arxiv-2606.18199».onlineIntersectionSet_clipUnitLevel_eq`,
  `Papers.«arxiv-2606.18199».splitIntersectionSet_clipUnitLevel_eq`,
  `Papers.«arxiv-2606.18199».dtaciJointCondCov`,
  `Papers.«arxiv-2606.18199».dtaciJointCondCov_comp_ae_eq_condExp`,
  `Papers.«arxiv-2606.18199».dtaciJointCondCov_ae_eq_condExp_onlineIntersectionSet`,
  `Papers.«arxiv-2606.18199».dtaciJointCondCov_clip_ae_eq_condExp_onlineIntersectionSet`,
  `Papers.«arxiv-2606.18199».dtaciJointCondCov_ae_eq_condExp_splitIntersectionSet`.
- **Lipschitz local conditional coverage deviation bounds**:
  `Papers.«arxiv-2606.18199».dtaci_total_local_coverage_le_of_lipschitz`,
  `Papers.«arxiv-2606.18199».dtaci_onlineIntersectionSet_local_coverage_le_of_lipschitz`.
- **Concrete intended-domain joint non-vacuity witness**:
  `Papers.«arxiv-2606.18199».exists_dtaci_shortTerm_local_coverage_witness`.

## Source correspondence

From `main.tex` (Section 4.2 and Appendix C,
`arXiv:2606.18199` (2026-06-16)):

- `\label{thr:pinball_to_alpha_total_improved}` / `\label{_thr:pinball_to_alpha_total_improved}`
  (`\label{eq:short_term_total_like6_improved}` / `\label{_eq:short_term_total_like6_improved}`):
  `Papers.«arxiv-2606.18199».dtaciJointCondCov`,
  `Papers.«arxiv-2606.18199».dtaciJointCondCov_ae_eq_condExp_splitIntersectionSet`,
  `Papers.«arxiv-2606.18199».dtaci_total_local_coverage_le_of_lipschitz`,
  `Papers.«arxiv-2606.18199».dtaci_onlineIntersectionSet_local_coverage_le_of_lipschitz`,
  `Papers.«arxiv-2606.18199».exists_dtaci_shortTerm_local_coverage_witness`.

-/

public section

namespace Papers.arxiv_2606_18199

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Online intersection sets and clipping invariance -/

/-- Two-sided online conformal prediction set obtained by intersecting lower and upper
`onlineConformalSet` instances at miscoverage levels `αLo` and `αHi`. -/
@[expose]
def onlineIntersectionSet {𝒴 : Type*} (QL QU : ℝ → EReal) (sL sU : 𝒴 → ℝ)
    (αLo αHi : ℝ) : Set 𝒴 :=
  onlineConformalSet QL sL αLo ∩ onlineConformalSet QU sU αHi

/-- Definitional unfolding of `Papers.«arxiv-2606.18199».onlineIntersectionSet`. -/
theorem onlineIntersectionSet_def {𝒴 : Type*} (QL QU : ℝ → EReal) (sL sU : 𝒴 → ℝ)
    (αLo αHi : ℝ) :
    onlineIntersectionSet QL QU sL sU αLo αHi =
      onlineConformalSet QL sL αLo ∩ onlineConformalSet QU sU αHi := rfl

/-- Membership characterization for `Papers.«arxiv-2606.18199».onlineIntersectionSet`. -/
@[simp, grind =]
theorem mem_onlineIntersectionSet_iff {𝒴 : Type*} (QL QU : ℝ → EReal) (sL sU : 𝒴 → ℝ)
    (αLo αHi : ℝ) (y : 𝒴) :
    y ∈ onlineIntersectionSet QL QU sL sU αLo αHi ↔
      (sL y : EReal) ≤ QL (1 - αLo) ∧ (sU y : EReal) ≤ QU (1 - αHi) := Iff.rfl

/-- Specializing `onlineIntersectionSet` to `conformalQuantileFun` recovers
`splitIntersectionSet`. -/
theorem onlineIntersectionSet_conformalQuantileFun {𝒳 : Type*} (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (αLo αHi : ℝ) :
    onlineIntersectionSet (conformalQuantileFun fun i ↦ sL (cal i).1 (cal i).2)
      (conformalQuantileFun fun i ↦ sU (cal i).1 (cal i).2) (sL x) (sU x) αLo αHi =
      splitIntersectionSet sL sU cal x αLo αHi := by
  rw [onlineIntersectionSet_def, splitIntersectionSet_def,
    onlineConformalSet_conformalQuantileFun, onlineConformalSet_conformalQuantileFun]

/-- Clipping `(αLo, αHi)` to `[0, 1]^2` leaves `onlineIntersectionSet` unchanged when `QL, QU`
send `(−∞, 0]` to `⊥` and `[1, ∞)` to `⊤`. -/
theorem onlineIntersectionSet_clipUnitLevel_eq {𝒴 : Type*} {QL QU : ℝ → EReal}
    (hQL_bot : ∀ x ≤ 0, QL x = ⊥) (hQL_top : ∀ x ≥ 1, QL x = ⊤)
    (hQU_bot : ∀ x ≤ 0, QU x = ⊥) (hQU_top : ∀ x ≥ 1, QU x = ⊤)
    (sL sU : 𝒴 → ℝ) (αLo αHi : ℝ) :
    onlineIntersectionSet QL QU sL sU (clipUnitLevel αLo) (clipUnitLevel αHi) =
      onlineIntersectionSet QL QU sL sU αLo αHi := by
  rw [onlineIntersectionSet_def, onlineIntersectionSet_def,
    onlineConformalSet_clipUnitLevel_eq hQL_bot hQL_top,
    onlineConformalSet_clipUnitLevel_eq hQU_bot hQU_top]

/-- Clipping `(αLo, αHi)` to `[0, 1]^2` leaves `splitIntersectionSet` identically unchanged. -/
theorem splitIntersectionSet_clipUnitLevel_eq {𝒳 : Type*} (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (αLo αHi : ℝ) :
    splitIntersectionSet sL sU cal x (clipUnitLevel αLo) (clipUnitLevel αHi) =
      splitIntersectionSet sL sU cal x αLo αHi := by
  rw [splitIntersectionSet_def, splitIntersectionSet_def,
    splitConformalSet_clipUnitLevel_eq, splitConformalSet_clipUnitLevel_eq]

/-! ### 2. Joint conditional coverage and two-sided conditional-coverage bridges -/

/-- Conditional joint coverage probability of the two-sided intersection interval given `ℱ t`,
represented via the regular conditional distribution of `(βL t, βU t)`. -/
@[expose]
noncomputable def dtaciJointCondCov {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (P : Measure Ω) [IsProbabilityMeasure P]
    (βL βU : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (a : ℝ × ℝ) : ℝ :=
  (@condDistrib Ω Ω (ℝ × ℝ) _ _ _ m₀ (ℱ t) (fun ω' ↦ (βL t ω', βU t ω')) id P _ ω).real
    {b : ℝ × ℝ | a.1 ≤ b.1 ∧ a.2 ≤ b.2}

/-- Definitional expansion of `Papers.«arxiv-2606.18199».dtaciJointCondCov`. -/
theorem dtaciJointCondCov_def {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (P : Measure Ω) [IsProbabilityMeasure P]
    (βL βU : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (a : ℝ × ℝ) :
    dtaciJointCondCov ℱ P βL βU t ω a =
      (@condDistrib Ω Ω (ℝ × ℝ) _ _ _ m₀ (ℱ t) (fun ω' ↦ (βL t ω', βU t ω')) id P _ ω).real
        {b : ℝ × ℝ | a.1 ≤ b.1 ∧ a.2 ≤ b.2} := rfl

/-- `dtaciJointCondCov` takes values in `[0, 1]`. -/
theorem dtaciJointCondCov_mem_Icc {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (P : Measure Ω) [IsProbabilityMeasure P]
    (βL βU : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (a : ℝ × ℝ) :
    dtaciJointCondCov ℱ P βL βU t ω a ∈ Icc (0 : ℝ) 1 := by
  rw [dtaciJointCondCov_def]; exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- For any fixed threshold pair `a : ℝ × ℝ`, `dtaciJointCondCov` agrees a.e. with the
conditional probability of `{ω' | a.1 ≤ βL t ω' ∧ a.2 ≤ βU t ω'}` given `ℱ t`. -/
theorem dtaciJointCondCov_ae_eq_condExp {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (P : Measure Ω) [IsProbabilityMeasure P]
    {βL βU : ℕ → Ω → ℝ} {t : ℕ} (hβL : Measurable (βL t)) (hβU : Measurable (βU t))
    (a : ℝ × ℝ) :
    (fun ω ↦ dtaciJointCondCov ℱ P βL βU t ω a) =ᵐ[P]
      P⟦{ω' | a.1 ≤ βL t ω' ∧ a.2 ≤ βU t ω'} | ℱ t⟧ := by
  have hS : MeasurableSet {b : ℝ × ℝ | a.1 ≤ b.1 ∧ a.2 ≤ b.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  have h := condDistrib_ae_eq_condExp (mβ := ℱ t) (X := id)
    (Y := fun ω' ↦ (βL t ω', βU t ω')) (μ := P)
    (measurable_id'' (ℱ.le t)) (hβL.prodMk hβU) hS
  rw [MeasurableSpace.comap_id] at h
  simpa only [dtaciJointCondCov_def, preimage_ofPred_eq, id_eq] using h

private lemma stronglyMeasurable_rect_indicator {Ω : Type*} [m : MeasurableSpace Ω]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    StronglyMeasurable
      (Set.indicator {q : Ω × (ℝ × ℝ) | f q.1 ≤ q.2.1 ∧ g q.1 ≤ q.2.2}
        (1 : Ω × (ℝ × ℝ) → ℝ)) :=
  stronglyMeasurable_one.indicator
    ((measurableSet_le (hf.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (hg.comp measurable_fst) (measurable_snd.comp measurable_snd)))

/-- For any `ℱ t`-measurable levels `f, g : Ω → ℝ`, evaluating `dtaciJointCondCov` at `(f ω, g ω)`
equals the conditional probability `P({ω' | f ω' ≤ βL t ω' ∧ g ω' ≤ βU t ω'} | ℱ t)` a.e. -/
theorem dtaciJointCondCov_comp_ae_eq_condExp {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (P : Measure Ω) [IsProbabilityMeasure P]
    {βL βU : ℕ → Ω → ℝ} {f g : Ω → ℝ} {t : ℕ}
    (hβL : Measurable (βL t)) (hβU : Measurable (βU t))
    (hf : Measurable[ℱ t] f) (hg : Measurable[ℱ t] g) :
    (fun ω ↦ dtaciJointCondCov ℱ P βL βU t ω (f ω, g ω)) =ᵐ[P]
      P⟦{ω' | f ω' ≤ βL t ω' ∧ g ω' ≤ βU t ω'} | ℱ t⟧ := by
  let h : Ω × (ℝ × ℝ) → ℝ :=
    Set.indicator {q : Ω × (ℝ × ℝ) | f q.1 ≤ q.2.1 ∧ g q.1 ≤ q.2.2} 1
  have hh_sm :
      @StronglyMeasurable (Ω × (ℝ × ℝ)) ℝ inferInstance ((ℱ t).prod inferInstance) h :=
    @stronglyMeasurable_rect_indicator Ω (ℱ t) f g hf hg
  have hS : MeasurableSet {ω' : Ω | f ω' ≤ βL t ω' ∧ g ω' ≤ βU t ω'} :=
    (measurableSet_le (hf.mono (ℱ.le t) le_rfl) hβL).inter
      (measurableSet_le (hg.mono (ℱ.le t) le_rfl) hβU)
  have hh_eq : (fun ω' ↦ h (id ω', (βL t ω', βU t ω'))) =
      {ω' : Ω | f ω' ≤ βL t ω' ∧ g ω' ≤ βU t ω'}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω'; by_cases h1 : f ω' ≤ βL t ω' ∧ g ω' ≤ βU t ω' <;> simp [h, h1]
  have hh_int : Integrable (fun ω' ↦ h (id ω', (βL t ω', βU t ω'))) P := by
    rw [hh_eq]; exact (integrable_const (1 : ℝ)).indicator hS
  have hce := @condExp_prod_ae_eq_integral_condDistrib Ω Ω (ℝ × ℝ) ℝ _ _ _ _ m₀ P _ id
    (fun ω' ↦ (βL t ω', βU t ω')) (ℱ t) h _ _
    (measurable_id'' (ℱ.le t)) (hβL.prodMk hβU).aemeasurable hh_sm hh_int
  rw [MeasurableSpace.comap_id, hh_eq] at hce
  filter_upwards [hce] with ω hω
  rw [hω]; dsimp only [id_eq]
  have hsec : (fun b : ℝ × ℝ ↦ h (ω, b)) =
      ({b : ℝ × ℝ | f ω ≤ b.1 ∧ g ω ≤ b.2}).indicator (1 : ℝ × ℝ → ℝ) := by
    ext b; by_cases hb : f ω ≤ b.1 ∧ g ω ≤ b.2 <;> simp [h, hb]
  have hsec_m : MeasurableSet {b : ℝ × ℝ | f ω ≤ b.1 ∧ g ω ≤ b.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  rw [hsec, integral_indicator_one hsec_m, dtaciJointCondCov_def]

/-- Two-sided conditional-coverage bridge for `onlineIntersectionSet`: under conditional
atomlessness of `βL t` at `f` and `βU t` at `g`, `dtaciJointCondCov` at `(f ω, g ω)` agrees a.e.
with `P(Y t ∈ onlineIntersectionSet (QL t) (QU t) (s_L t) (s_U t) f g | ℱ t)`. -/
theorem dtaciJointCondCov_ae_eq_condExp_onlineIntersectionSet {Ω 𝒴 : Type*}
    {m₀ : MeasurableSpace Ω} (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {QL QU : ℕ → Ω → ℝ → EReal} {s_L s_U : ℕ → Ω → 𝒴 → ℝ} {Y : ℕ → Ω → 𝒴}
    {f g : Ω → ℝ} (t : ℕ)
    (hQL_mono : ∀ ω, Monotone (QL t ω)) (hQU_mono : ∀ ω, Monotone (QU t ω))
    (hQL_bot : ∀ ω, ∀ x < 0, QL t ω x = ⊥) (hQU_bot : ∀ ω, ∀ x < 0, QU t ω x = ⊥)
    (hQL_top : ∀ ω, ∀ x > 1, QL t ω x = ⊤) (hQU_top : ∀ ω, ∀ x > 1, QU t ω x = ⊤)
    (hβL_meas : Measurable (fun ω ↦ dtaciPinnedBeta (QL t ω) (s_L t ω (Y t ω))))
    (hβU_meas : Measurable (fun ω ↦ dtaciPinnedBeta (QU t ω) (s_U t ω (Y t ω))))
    (hf : Measurable[ℱ t] f) (hg : Measurable[ℱ t] g)
    (h_atomL : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (QL t ω') (s_L t ω' (Y t ω'))) id P _ ω) {f ω} = 0)
    (h_atomU : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (QU t ω') (s_U t ω' (Y t ω'))) id P _ ω) {g ω} = 0) :
    (fun ω ↦ dtaciJointCondCov ℱ P
        (fun n ω' ↦ dtaciPinnedBeta (QL n ω') (s_L n ω' (Y n ω')))
        (fun n ω' ↦ dtaciPinnedBeta (QU n ω') (s_U n ω' (Y n ω'))) t ω (f ω, g ω)) =ᵐ[P]
      P⟦{ω' | Y t ω' ∈ onlineIntersectionSet (QL t ω') (QU t ω')
        (s_L t ω') (s_U t ω') (f ω') (g ω')} | ℱ t⟧ := by
  let βL : ℕ → Ω → ℝ := fun n ω' ↦ dtaciPinnedBeta (QL n ω') (s_L n ω' (Y n ω'))
  let βU : ℕ → Ω → ℝ := fun n ω' ↦ dtaciPinnedBeta (QU n ω') (s_U n ω' (Y n ω'))
  have hneL := ae_ne_of_condDistrib_singleton_zero ℱ t hβL_meas hf h_atomL
  have hneU := ae_ne_of_condDistrib_singleton_zero ℱ t hβU_meas hg h_atomU
  have hind_ae : ({ω' | f ω' ≤ βL t ω' ∧ g ω' ≤ βU t ω'}.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[P]
      ({ω' | Y t ω' ∈ onlineIntersectionSet (QL t ω') (QU t ω')
        (s_L t ω') (s_U t ω') (f ω') (g ω')}.indicator (fun _ ↦ (1 : ℝ))) := by
    filter_upwards [hneL, hneU] with ω' hωL hωU
    have hiffL := le_quantile_iff_le_dtaciPinnedBeta_of_ne (hQL_mono ω') (hQL_bot ω')
      (hQL_top ω') hωL
    have hiffU := le_quantile_iff_le_dtaciPinnedBeta_of_ne (hQU_mono ω') (hQU_bot ω')
      (hQU_top ω') hωU
    have hmem : (Y t ω' ∈ onlineIntersectionSet (QL t ω') (QU t ω')
        (s_L t ω') (s_U t ω') (f ω') (g ω')) ↔ (f ω' ≤ βL t ω' ∧ g ω' ≤ βU t ω') := by
      rw [mem_onlineIntersectionSet_iff, hiffL, hiffU]
    by_cases h : f ω' ≤ βL t ω' ∧ g ω' ≤ βU t ω'
    · have hm : ω' ∈ {ω'' | Y t ω'' ∈ onlineIntersectionSet (QL t ω'') (QU t ω'')
          (s_L t ω'') (s_U t ω'') (f ω'') (g ω'')} := hmem.mpr h
      rw [indicator_of_mem h, indicator_of_mem hm]
    · have hm : ω' ∉ {ω'' | Y t ω'' ∈ onlineIntersectionSet (QL t ω'') (QU t ω'')
          (s_L t ω'') (s_U t ω'') (f ω'') (g ω'')} := fun hc ↦ h (hmem.mp hc)
      rw [indicator_of_notMem h, indicator_of_notMem hm]
  exact (dtaciJointCondCov_comp_ae_eq_condExp ℱ P hβL_meas hβU_meas hf hg).trans
    (condExp_congr_ae hind_ae)

/-- Unclipped-level conditional-coverage bridge for `onlineIntersectionSet`: when `QL t ω, QU t ω`
send `(−∞, 0]` to `⊥` and `[1, ∞)` to `⊤`, the conditional coverage of `onlineIntersectionSet` at
arbitrary `ℱ t`-measurable levels `(f, g)` agrees a.e. with `dtaciJointCondCov` evaluated at
`(clipUnitLevel (f ω), clipUnitLevel (g ω))`. -/
theorem dtaciJointCondCov_clip_ae_eq_condExp_onlineIntersectionSet {Ω 𝒴 : Type*}
    {m₀ : MeasurableSpace Ω} (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {QL QU : ℕ → Ω → ℝ → EReal} {s_L s_U : ℕ → Ω → 𝒴 → ℝ} {Y : ℕ → Ω → 𝒴}
    {f g : Ω → ℝ} (t : ℕ)
    (hQL_mono : ∀ ω, Monotone (QL t ω)) (hQU_mono : ∀ ω, Monotone (QU t ω))
    (hQL_bot : ∀ ω, ∀ x ≤ 0, QL t ω x = ⊥) (hQU_bot : ∀ ω, ∀ x ≤ 0, QU t ω x = ⊥)
    (hQL_top : ∀ ω, ∀ x ≥ 1, QL t ω x = ⊤) (hQU_top : ∀ ω, ∀ x ≥ 1, QU t ω x = ⊤)
    (hβL_meas : Measurable (fun ω ↦ dtaciPinnedBeta (QL t ω) (s_L t ω (Y t ω))))
    (hβU_meas : Measurable (fun ω ↦ dtaciPinnedBeta (QU t ω) (s_U t ω (Y t ω))))
    (hf : Measurable[ℱ t] f) (hg : Measurable[ℱ t] g)
    (h_atomL : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (QL t ω') (s_L t ω' (Y t ω'))) id P _ ω)
      {clipUnitLevel (f ω)} = 0)
    (h_atomU : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (QU t ω') (s_U t ω' (Y t ω'))) id P _ ω)
      {clipUnitLevel (g ω)} = 0) :
    (fun ω ↦ dtaciJointCondCov ℱ P
        (fun n ω' ↦ dtaciPinnedBeta (QL n ω') (s_L n ω' (Y n ω')))
        (fun n ω' ↦ dtaciPinnedBeta (QU n ω') (s_U n ω' (Y n ω'))) t ω
        (clipUnitLevel (f ω), clipUnitLevel (g ω))) =ᵐ[P]
      P⟦{ω' | Y t ω' ∈ onlineIntersectionSet (QL t ω') (QU t ω')
        (s_L t ω') (s_U t ω') (f ω') (g ω')} | ℱ t⟧ := by
  have hcf : Measurable[ℱ t] (fun ω ↦ clipUnitLevel (f ω)) := by
    simp_rw [clipUnitLevel_apply]; exact (hf.max measurable_const).min measurable_const
  have hcg : Measurable[ℱ t] (fun ω ↦ clipUnitLevel (g ω)) := by
    simp_rw [clipUnitLevel_apply]; exact (hg.max measurable_const).min measurable_const
  have hbr := dtaciJointCondCov_ae_eq_condExp_onlineIntersectionSet ℱ t hQL_mono hQU_mono
    (fun ω x hx ↦ hQL_bot ω x hx.le) (fun ω x hx ↦ hQU_bot ω x hx.le)
    (fun ω x hx ↦ hQL_top ω x hx.le) (fun ω x hx ↦ hQU_top ω x hx.le)
    hβL_meas hβU_meas hcf hcg h_atomL h_atomU
  have heq : {ω' | Y t ω' ∈ onlineIntersectionSet (QL t ω') (QU t ω')
        (s_L t ω') (s_U t ω') (clipUnitLevel (f ω')) (clipUnitLevel (g ω'))} =
      {ω' | Y t ω' ∈ onlineIntersectionSet (QL t ω') (QU t ω')
        (s_L t ω') (s_U t ω') (f ω') (g ω')} := by
    ext ω'; simp only [mem_ofPred_eq]
    rw [onlineIntersectionSet_clipUnitLevel_eq (hQL_bot ω') (hQL_top ω')
      (hQU_bot ω') (hQU_top ω')]
  rwa [heq] at hbr

/-- Conditional-coverage bridge for `splitIntersectionSet`: under conditional atomlessness of
the lower and upper `dtaciPinnedBeta` scores at `(clipUnitLevel (f ω), clipUnitLevel (g ω))`,
the conditional coverage `P(Y t ∈ splitIntersectionSet (s_L t) (s_U t) (cal t) (X t) f g | ℱ t)`
of `splitIntersectionSet` (even for unclipped `ℱ t`-measurable levels `f, g`) equals
`dtaciJointCondCov` at `(clipUnitLevel (f ω), clipUnitLevel (g ω))` almost everywhere. -/
theorem dtaciJointCondCov_ae_eq_condExp_splitIntersectionSet {Ω 𝒳 : Type*}
    {m₀ : MeasurableSpace Ω} (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    (s_L s_U : ℕ → 𝒳 → ℝ → ℝ) {n : ℕ} (cal : ℕ → Ω → Fin n → 𝒳 × ℝ)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ) {f g : Ω → ℝ} (t : ℕ)
    (hβL_meas : Measurable (fun ω ↦ dtaciPinnedBeta
      (conformalQuantileFun fun i ↦ s_L t (cal t ω i).1 (cal t ω i).2)
      (s_L t (X t ω) (Y t ω))))
    (hβU_meas : Measurable (fun ω ↦ dtaciPinnedBeta
      (conformalQuantileFun fun i ↦ s_U t (cal t ω i).1 (cal t ω i).2)
      (s_U t (X t ω) (Y t ω))))
    (hf : Measurable[ℱ t] f) (hg : Measurable[ℱ t] g)
    (h_atomL : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta
      (conformalQuantileFun fun i ↦ s_L t (cal t ω' i).1 (cal t ω' i).2)
      (s_L t (X t ω') (Y t ω'))) id P _ ω) {clipUnitLevel (f ω)} = 0)
    (h_atomU : ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta
      (conformalQuantileFun fun i ↦ s_U t (cal t ω' i).1 (cal t ω' i).2)
      (s_U t (X t ω') (Y t ω'))) id P _ ω) {clipUnitLevel (g ω)} = 0) :
    (fun ω ↦ dtaciJointCondCov ℱ P
        (fun m ω' ↦ dtaciPinnedBeta
          (conformalQuantileFun fun i ↦ s_L m (cal m ω' i).1 (cal m ω' i).2)
          (s_L m (X m ω') (Y m ω')))
        (fun m ω' ↦ dtaciPinnedBeta
          (conformalQuantileFun fun i ↦ s_U m (cal m ω' i).1 (cal m ω' i).2)
          (s_U m (X m ω') (Y m ω'))) t ω (clipUnitLevel (f ω), clipUnitLevel (g ω))) =ᵐ[P]
      P⟦{ω' | Y t ω' ∈ splitIntersectionSet (s_L t) (s_U t) (cal t ω')
        (X t ω') (f ω') (g ω')} | ℱ t⟧ := by
  have hcf : Measurable[ℱ t] (fun ω ↦ clipUnitLevel (f ω)) := by
    simp_rw [clipUnitLevel_apply]; exact (hf.max measurable_const).min measurable_const
  have hcg : Measurable[ℱ t] (fun ω ↦ clipUnitLevel (g ω)) := by
    simp_rw [clipUnitLevel_apply]; exact (hg.max measurable_const).min measurable_const
  have hbr := dtaciJointCondCov_ae_eq_condExp_onlineIntersectionSet ℱ t
    (QL := fun m ω' ↦ conformalQuantileFun fun i ↦ s_L m (cal m ω' i).1 (cal m ω' i).2)
    (QU := fun m ω' ↦ conformalQuantileFun fun i ↦ s_U m (cal m ω' i).1 (cal m ω' i).2)
    (s_L := fun m ω' ↦ s_L m (X m ω')) (s_U := fun m ω' ↦ s_U m (X m ω')) (Y := Y)
    (fun _ ↦ monotone_conformalQuantileFun _) (fun _ ↦ monotone_conformalQuantileFun _)
    (fun _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx)
    (fun _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx)
    hβL_meas hβU_meas hcf hcg h_atomL h_atomU
  have heq : {ω' | Y t ω' ∈ onlineIntersectionSet
        (conformalQuantileFun fun i ↦ s_L t (cal t ω' i).1 (cal t ω' i).2)
        (conformalQuantileFun fun i ↦ s_U t (cal t ω' i).1 (cal t ω' i).2)
        (s_L t (X t ω')) (s_U t (X t ω')) (clipUnitLevel (f ω')) (clipUnitLevel (g ω'))} =
      {ω' | Y t ω' ∈ splitIntersectionSet (s_L t) (s_U t) (cal t ω')
        (X t ω') (f ω') (g ω')} := by
    ext ω'; simp only [mem_ofPred_eq, onlineIntersectionSet_conformalQuantileFun,
      splitIntersectionSet_clipUnitLevel_eq]
  rwa [heq] at hbr

/-! ### 3. Lipschitz local conditional coverage deviation bounds -/

private lemma measurable_condKernel_rect {Ω : Type*} [m : MeasurableSpace Ω]
    (κ : Kernel Ω (ℝ × ℝ)) [IsSFiniteKernel κ] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ (κ ω).real {b : ℝ × ℝ | f ω ≤ b.1 ∧ g ω ≤ b.2}) := by
  let E : Set (Ω × (ℝ × ℝ)) := {p | f p.1 ≤ p.2.1 ∧ g p.1 ≤ p.2.2}
  have hE : MeasurableSet E :=
    (measurableSet_le (hf.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (hg.comp measurable_fst) (measurable_snd.comp measurable_snd))
  have hm := Measurable.lintegral_kernel_prod_right' (κ := κ) (measurable_one.indicator hE)
  convert hm.ennreal_toReal using 1; ext ω
  have hsec_m : MeasurableSet {b : ℝ × ℝ | f ω ≤ b.1 ∧ g ω ≤ b.2} :=
    measurable_prodMk_left (x := ω) hE
  rw [measureReal_def, ← lintegral_indicator_one hsec_m]; rfl

private lemma measurable_dtaciJointCondCov_comp {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (P : Measure Ω) [IsProbabilityMeasure P]
    (βL βU : ℕ → Ω → ℝ) (t : ℕ) {f g : Ω → ℝ}
    (hf : Measurable[ℱ t] f) (hg : Measurable[ℱ t] g) :
    Measurable[ℱ t] (fun ω ↦ dtaciJointCondCov ℱ P βL βU t ω (f ω, g ω)) := by
  simp_rw [dtaciJointCondCov_def]
  exact @measurable_condKernel_rect Ω (ℱ t)
    (@condDistrib Ω Ω (ℝ × ℝ) _ _ _ m₀ (ℱ t) (fun ω' ↦ (βL t ω', βU t ω')) id P _) _ f g hf hg

private lemma sigma_mem_Icc_of_lt' {r s : ℕ} (hrs : r < s) {σ : ℕ → ℝ}
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ))) : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
  have hl : (1 : ℝ) ≤ ((s - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hrs
  rw [hσ t]; exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

private lemma integrable_jointProb_sum' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {kL kU : ℕ} {pL : Fin kL → Ω → ℝ} {pU : Fin kU → Ω → ℝ}
    {g : Fin kL → Fin kU → Ω → ℝ}
    (hpL_meas : ∀ jL, Measurable (pL jL)) (hpU_meas : ∀ jU, Measurable (pU jU))
    (hg_meas : ∀ jL jU, Measurable (g jL jU))
    (hpL_nn : ∀ jL ω, 0 ≤ pL jL ω) (hpU_nn : ∀ jU ω, 0 ≤ pU jU ω)
    (hpL_sum : ∀ ω, ∑ jL : Fin kL, pL jL ω = 1) (hpU_sum : ∀ ω, ∑ jU : Fin kU, pU jU ω = 1)
    {M : ℝ} (hg_bdd : ∀ jL jU ω, 0 ≤ g jL jU ω ∧ g jL jU ω ≤ M) :
    Integrable (fun ω ↦ ∑ jL : Fin kL, ∑ jU : Fin kU, pL jL ω * pU jU ω * g jL jU ω) P :=
  Integrable.of_bound (Finset.measurable_sum _ fun jL _ ↦ Finset.measurable_sum _ fun jU _ ↦
    ((hpL_meas jL).mul (hpU_meas jU)).mul (hg_meas jL jU)).aestronglyMeasurable M
    (ae_of_all P fun ω ↦ by
      have h0 : 0 ≤ ∑ jL : Fin kL, ∑ jU : Fin kU, pL jL ω * pU jU ω * g jL jU ω :=
        Finset.sum_nonneg fun jL _ ↦ Finset.sum_nonneg fun jU _ ↦
          mul_nonneg (mul_nonneg (hpL_nn jL ω) (hpU_nn jU ω)) (hg_bdd jL jU ω).1
      have h1 : ∑ jL : Fin kL, ∑ jU : Fin kU, pL jL ω * pU jU ω * g jL jU ω ≤ M := calc
        ∑ jL : Fin kL, ∑ jU : Fin kU, pL jL ω * pU jU ω * g jL jU ω
            ≤ ∑ jL : Fin kL, ∑ jU : Fin kU, pL jL ω * pU jU ω * M :=
              Finset.sum_le_sum fun jL _ ↦ Finset.sum_le_sum fun jU _ ↦
                mul_le_mul_of_nonneg_left (hg_bdd jL jU ω).2
                  (mul_nonneg (hpL_nn jL ω) (hpU_nn jU ω))
        _ = ∑ jL : Fin kL, (∑ jU : Fin kU, pL jL ω * pU jU ω) * M :=
              Finset.sum_congr rfl fun jL _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ jL : Fin kL, pL jL ω * M :=
              Finset.sum_congr rfl fun jL _ ↦ by rw [← Finset.mul_sum, hpU_sum ω, mul_one]
        _ = M := by rw [← Finset.sum_mul, hpL_sum ω, one_mul]
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)

/-- Local conditional coverage deviation corollary under the `L_∩`-Lipschitz assumption on
`[0, 1] × [0, 1]` for `[0, 1]`-clipped DtACI levels. -/
theorem dtaci_total_local_coverage_le_of_lipschitz {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {kL kU : ℕ} [NeZero kL] [NeZero kU]
    {αL αU : ℝ} {γL α₀L w₀L : Fin kL → ℝ} {γU α₀U w₀U : Fin kU → ℝ} {η₀L η₀U : ℝ} {σ : ℕ → ℝ}
    {QL QU : ℕ → Ω → ℝ → EReal} {sL sU αStarL αStarU : ℕ → Ω → ℝ} {r s : ℕ} (hrs : r < s)
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1)
    (hw₀L : ∀ j, 0 < w₀L j) (hw₀U : ∀ j, 0 < w₀U j)
    (hw₀L_eq : r = 0 → ∀ i j, w₀L i = w₀L j) (hw₀U_eq : r = 0 → ∀ i j, w₀U i = w₀U j)
    (hα₀L : ∀ j, α₀L j ∈ Icc (-γL j) (1 + γL j)) (hα₀U : ∀ j, α₀U j ∈ Icc (-γU j) (1 + γU j))
    (hγL_pos : ∀ j, 0 < γL j) (hγU_pos : ∀ j, 0 < γU j)
    (hγL_ratio : ∀ (j : ℕ) (hj : j + 1 < kL), γL ⟨j + 1, hj⟩ / γL ⟨j, by omega⟩ ≤ 2)
    (hγU_ratio : ∀ (j : ℕ) (hj : j + 1 < kU), γU ⟨j + 1, hj⟩ / γU ⟨j, by omega⟩ ≤ 2)
    (hγL_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γL ⟨kL - 1, Nat.sub_lt (NeZero.pos kL) Nat.one_pos⟩)
    (hγU_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γU ⟨kU - 1, Nat.sub_lt (NeZero.pos kU) Nat.one_pos⟩)
    (hγL_bot : γL 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStarL t ω - αStarL (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hγU_bot : γU 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStarU t ω - αStarU (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη₀L : η₀L = Real.sqrt ((Real.log ((kL : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq αL γL α₀L w₀L (fun _ ↦ η₀L) σ
        (fun n ↦ QL n ω) (fun n ↦ sL n ω) t ∂P))
    (hη₀U : η₀U = Real.sqrt ((Real.log ((kU : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq αU γU α₀U w₀U (fun _ ↦ η₀U) σ
        (fun n ↦ QU n ω) (fun n ↦ sU n ω) t ∂P))
    (hQL_mono : ∀ t ω, Monotone (QL t ω)) (hQU_mono : ∀ t ω, Monotone (QU t ω))
    (hQL_bot : ∀ t ω, ∀ x < 0, QL t ω x = ⊥) (hQU_bot : ∀ t ω, ∀ x < 0, QU t ω x = ⊥)
    (hQL_top : ∀ t ω, ∀ x > 1, QL t ω x = ⊤) (hQU_top : ∀ t ω, ∀ x > 1, QU t ω x = ⊤)
    (hβL_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (QL t ω) (sL t ω)))
    (hβU_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (QU t ω) (sU t ω)))
    (hαL_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω) (fun n ↦ sL n ω) t j))
    (hαU_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω) (fun n ↦ sU n ω) t j))
    (hαStarL_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStarL t))
    (hαStarU_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStarU t))
    (hαStarL_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStarL t ω ∈ Icc (0 : ℝ) 1)
    (hαStarU_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStarU t ω ∈ Icc (0 : ℝ) 1)
    {pL pU : ℝ} (hpL : 0 < pL) (hpU : 0 < pU)
    (h_quantL : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta (QL t ω') (sL t ω'))
        id P _ ω).real (Iio (αStarL t ω)) = αL)
    (h_quantU : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta (QU t ω') (sU t ω'))
        id P _ ω).real (Iio (αStarU t ω)) = αU)
    (h_densL : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      pL * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (QL t ω') (sL t ω')) id P _ ω).real u)
    (h_densU : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      pU * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (QU t ω') (sU t ω')) id P _ ω).real u)
    {L : ℝ} (hL : 0 ≤ L)
    (h_lip : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ a₁ a₂ : ℝ × ℝ,
      a₁ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → a₂ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
        |dtaciJointCondCov ℱ P (fun t ω ↦ dtaciPinnedBeta (QL t ω) (sL t ω))
            (fun t ω ↦ dtaciPinnedBeta (QU t ω) (sU t ω)) t ω a₁ -
          dtaciJointCondCov ℱ P (fun t ω ↦ dtaciPinnedBeta (QL t ω) (sL t ω))
            (fun t ω ↦ dtaciPinnedBeta (QU t ω) (sU t ω)) t ω a₂| ≤
          L * |(a₁.1 + a₁.2) - (a₂.1 + a₂.2)|) :
    let len : ℝ := ((s - r : ℕ) : ℝ)
    let p_min : ℝ := min pL pU
    let βL : ℕ → Ω → ℝ := fun t ω ↦ dtaciPinnedBeta (QL t ω) (sL t ω)
    let βU : ℕ → Ω → ℝ := fun t ω ↦ dtaciPinnedBeta (QU t ω) (sU t ω)
    let cov := dtaciJointCondCov ℱ P βL βU
    let boundL : ℝ := dtaciShortTermBound P αL γL α₀L w₀L η₀L σ QL sL αStarL r s
    let boundU : ℝ := dtaciShortTermBound P αU γU α₀U w₀U η₀U σ QU sU αStarU r s
    (len⁻¹ * ∑ t ∈ Finset.Ico r s, (p_min / 4) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL n ω) t jL *
          dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU n ω) t jU *
          (cov t ω (clipUnitLevel (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω)
              (fun n ↦ sL n ω) t jL),
            clipUnitLevel (dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω)
              (fun n ↦ sU n ω) t jU)) -
            cov t ω (αStarL t ω, αStarU t ω)) ^ 2 ∂P ≤
      L ^ 2 * (boundL + boundU)) ∧
    (len⁻¹ * ∑ t ∈ Finset.Ico r s, ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL n ω) t jL *
          dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU n ω) t jU *
          |cov t ω (clipUnitLevel (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω)
              (fun n ↦ sL n ω) t jL),
            clipUnitLevel (dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω)
              (fun n ↦ sU n ω) t jU)) -
            cov t ω (αStarL t ω, αStarU t ω)| ∂P ≤
      L * Real.sqrt ((4 / p_min) * (boundL + boundU))) := by
  intro len p_min βL βU cov boundL boundU
  have hlp : 0 < len := by change (0 : ℝ) < ((s - r : ℕ) : ℝ); exact_mod_cast Nat.sub_pos_of_lt hrs
  have hσ_all := sigma_mem_Icc_of_lt' hrs hσ
  have hp_min : 0 < p_min := lt_min hpL hpU
  have hmse := dtaci_total_mse_bound_clipped ℱ hrs hαL hαU hw₀L hw₀U hw₀L_eq hw₀U_eq hα₀L hα₀U
    hγL_pos hγU_pos hγL_ratio hγU_ratio hγL_top hγU_top hγL_bot hγU_bot hσ hη₀L hη₀U hQL_mono
    hQU_mono hQL_bot hQU_bot hQL_top hQU_top hβL_meas hβU_meas hαL_meas hαU_meas hαStarL_meas
    hαStarU_meas hαStarL_mem hαStarU_mem hpL hpU h_quantL h_quantU h_densL h_densU
  let pL_prob : ℕ → Fin kL → Ω → ℝ := fun t j ω ↦
    dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL n ω) t j
  let pU_prob : ℕ → Fin kU → Ω → ℝ := fun t j ω ↦
    dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU n ω) t j
  let clipL : ℕ → Fin kL → Ω → ℝ := fun t j ω ↦
    clipUnitLevel (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω) (fun n ↦ sL n ω) t j)
  let clipU : ℕ → Fin kU → Ω → ℝ := fun t j ω ↦
    clipUnitLevel (dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω) (fun n ↦ sU n ω) t j)
  have hclipL_meas : ∀ t j, Measurable[ℱ t] (clipL t j) := fun t j ↦ by
    simp_rw [clipL, clipUnitLevel_apply]; exact ((hαL_meas t j).max measurable_const).min
      measurable_const
  have hclipU_meas : ∀ t j, Measurable[ℱ t] (clipU t j) := fun t j ↦ by
    simp_rw [clipU, clipUnitLevel_apply]; exact ((hαU_meas t j).max measurable_const).min
      measurable_const
  let D : ℕ → Ω → Fin kL → Fin kU → ℝ := fun t ω jL jU ↦
    |cov t ω (clipL t jL ω, clipU t jU ω) - cov t ω (αStarL t ω, αStarU t ω)|
  have hD_meas : ∀ t ∈ Finset.Ico r s, ∀ jL jU, Measurable (fun ω ↦ D t ω jL jU) :=
    fun t ht jL jU ↦ continuous_abs.measurable.comp
      (((measurable_dtaciJointCondCov_comp ℱ P βL βU t (hclipL_meas t jL)
        (hclipU_meas t jU)).mono (ℱ.le t) le_rfl).sub
        ((measurable_dtaciJointCondCov_comp ℱ P βL βU t (hαStarL_meas t ht)
          (hαStarU_meas t ht)).mono (ℱ.le t) le_rfl))
  have hD_le1 : ∀ t ω jL jU, D t ω jL jU ≤ 1 := fun t ω jL jU ↦ by
    have h1 := dtaciJointCondCov_mem_Icc ℱ P βL βU t ω (clipL t jL ω, clipU t jU ω)
    have h2 := dtaciJointCondCov_mem_Icc ℱ P βL βU t ω (αStarL t ω, αStarU t ω)
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hpL_meas : ∀ t jL, Measurable (pL_prob t jL) :=
    fun t jL ↦ (dtaciProb_measurable ℱ hβL_meas hαL_meas t jL).mono (ℱ.le t) le_rfl
  have hpU_meas : ∀ t jU, Measurable (pU_prob t jU) :=
    fun t jU ↦ (dtaciProb_measurable ℱ hβU_meas hαU_meas t jU).mono (ℱ.le t) le_rfl
  have hpL_sum : ∀ t ω, ∑ jL : Fin kL, pL_prob t jL ω = 1 :=
    fun t ω ↦ sum_dtaciProb_eq_one hw₀L hσ_all t
  have hpU_sum : ∀ t ω, ∑ jU : Fin kU, pU_prob t jU ω = 1 :=
    fun t ω ↦ sum_dtaciProb_eq_one hw₀U hσ_all t
  have hD_sq_le1 : ∀ t ω jL jU, 0 ≤ D t ω jL jU ^ 2 ∧ D t ω jL jU ^ 2 ≤ 1 := fun t ω jL jU ↦
    ⟨sq_nonneg _, by
      have h0 : 0 ≤ D t ω jL jU := abs_nonneg _
      nlinarith [h0, hD_le1 t ω jL jU]⟩
  have h_part1 : len⁻¹ * ∑ t ∈ Finset.Ico r s, (p_min / 4) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
      pL_prob t jL ω * pU_prob t jU ω * D t ω jL jU ^ 2 ∂P ≤ L ^ 2 * (boundL + boundU) := by
    have h_t_le : ∀ t ∈ Finset.Ico r s, (p_min / 4) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        pL_prob t jL ω * pU_prob t jU ω * D t ω jL jU ^ 2 ∂P ≤
        L ^ 2 * ((p_min / 4) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
          pL_prob t jL ω * pU_prob t jU ω *
            (clipL t jL ω + clipU t jU ω - (αStarL t ω + αStarU t ω)) ^ 2 ∂P) := fun t ht ↦ by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      have h_lhs_int := (integrable_jointProb_sum' (P := P) (hpL_meas t) (hpU_meas t)
        (fun jL jU ↦ (hD_meas t ht jL jU).pow_const 2) (fun jL _ ↦ dtaciProb_nonneg hw₀L hσ_all
        t jL) (fun jU _ ↦ dtaciProb_nonneg hw₀U hσ_all t jU) (hpL_sum t) (hpU_sum t)
        (M := (1 : ℝ)) fun jL jU ω ↦ hD_sq_le1 t ω jL jU).const_mul (p_min / 4)
      have h_rhs_int := ((integrable_jointProb_sum' (P := P) (hpL_meas t) (hpU_meas t) (fun jL jU ↦
        (((hclipL_meas t jL).mono (ℱ.le t) le_rfl).add ((hclipU_meas t jU).mono (ℱ.le t)
          le_rfl) |>.sub (((hαStarL_meas t ht).mono (ℱ.le t) le_rfl).add
          ((hαStarU_meas t ht).mono (ℱ.le t) le_rfl))).pow_const 2)
        (fun jL _ ↦ dtaciProb_nonneg hw₀L hσ_all t jL)
        (fun jU _ ↦ dtaciProb_nonneg hw₀U hσ_all t jU) (hpL_sum t) (hpU_sum t)
        (M := (4 : ℝ)) fun jL jU ω ↦ ⟨sq_nonneg _, by
          have hmL := clipUnitLevel_mem_Icc (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω)
            (fun n ↦ sL n ω) t jL)
          have hmU := clipUnitLevel_mem_Icc (dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω)
            (fun n ↦ sU n ω) t jU)
          have haL := hαStarL_mem t ht ω; have haU := hαStarU_mem t ht ω
          have habs : |clipL t jL ω + clipU t jU ω - (αStarL t ω + αStarU t ω)| ≤ 2 :=
            abs_le.mpr ⟨by linarith [hmL.1, hmU.1, haL.2, haU.2],
              by linarith [hmL.2, hmU.2, haL.1, haU.1]⟩
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by norm_num)⟩).const_mul
        (p_min / 4)).const_mul (L ^ 2)
      refine integral_mono_ae h_lhs_int h_rhs_int ?_
      filter_upwards [h_lip t ht] with ω hω
      rw [← mul_assoc, mul_comm (L ^ 2) (p_min / 4), mul_assoc]
      refine mul_le_mul_of_nonneg_left (by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun jL _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun jU _ ↦ by
            rw [show L ^ 2 * (pL_prob t jL ω * pU_prob t jU ω *
                (clipL t jL ω + clipU t jU ω - (αStarL t ω + αStarU t ω)) ^ 2) =
              pL_prob t jL ω * pU_prob t jU ω *
                (L ^ 2 * (clipL t jL ω + clipU t jU ω - (αStarL t ω + αStarU t ω)) ^ 2) by ring]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
              (dtaciProb_nonneg hw₀L hσ_all t jL) (dtaciProb_nonneg hw₀U hσ_all t jU))
            have hsq := pow_le_pow_left₀ (abs_nonneg _) (hω (clipL t jL ω, clipU t jU ω)
              (αStarL t ω, αStarU t ω) ⟨clipUnitLevel_mem_Icc _, clipUnitLevel_mem_Icc _⟩
              ⟨hαStarL_mem t ht ω, hαStarU_mem t ht ω⟩) 2
            rw [mul_pow, sq_abs] at hsq; dsimp only [D, cov, βL, βU] at *; rw [sq_abs] at hsq ⊢
            exact hsq) (div_nonneg hp_min.le (by norm_num))
    calc len⁻¹ * ∑ t ∈ Finset.Ico r s, (p_min / 4) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
          pL_prob t jL ω * pU_prob t jU ω * D t ω jL jU ^ 2 ∂P
        ≤ len⁻¹ * ∑ t ∈ Finset.Ico r s, L ^ 2 * ((p_min / 4) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
            pL_prob t jL ω * pU_prob t jU ω *
              (clipL t jL ω + clipU t jU ω - (αStarL t ω + αStarU t ω)) ^ 2 ∂P) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_t_le) (inv_nonneg.mpr hlp.le)
      _ = L ^ 2 * (len⁻¹ * ∑ t ∈ Finset.Ico r s, (p_min / 4) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
            pL_prob t jL ω * pU_prob t jU ω *
              (clipL t jL ω + clipU t jU ω - (αStarL t ω + αStarU t ω)) ^ 2 ∂P) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ L ^ 2 * (boundL + boundU) := mul_le_mul_of_nonneg_left hmse (sq_nonneg L)
  have h_part1_sq : len⁻¹ * ∑ t ∈ Finset.Ico r s, ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
      pL_prob t jL ω * pU_prob t jU ω * D t ω jL jU ^ 2 ∂P ≤
      (4 * L ^ 2 / p_min) * (boundL + boundU) := by
    have hpull : len⁻¹ * ∑ t ∈ Finset.Ico r s, (p_min / 4) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        pL_prob t jL ω * pU_prob t jU ω * D t ω jL jU ^ 2 ∂P =
        (p_min / 4) * (len⁻¹ * ∑ t ∈ Finset.Ico r s, ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
          pL_prob t jL ω * pU_prob t jU ω * D t ω jL jU ^ 2 ∂P) := by
      rw [← Finset.mul_sum]; ring
    rw [hpull] at h_part1
    exact (div_le_div_of_nonneg_right h_part1 (show (0 : ℝ) ≤ p_min / 4 by positivity)).trans_eq
      (by field_simp [hp_min.ne']) |>.trans_eq' (by field_simp [hp_min.ne'])
  let F : ℕ → Ω → ℝ := fun t ω ↦
    ∑ jL : Fin kL, ∑ jU : Fin kU, pL_prob t jL ω * pU_prob t jU ω * D t ω jL jU
  have hF_nn : ∀ t ω, 0 ≤ F t ω := fun t ω ↦ Finset.sum_nonneg fun jL _ ↦
    Finset.sum_nonneg fun jU _ ↦ mul_nonneg (mul_nonneg (dtaciProb_nonneg hw₀L hσ_all t jL)
      (dtaciProb_nonneg hw₀U hσ_all t jU)) (abs_nonneg _)
  have h_l1_sq : (len⁻¹ * ∑ t ∈ Finset.Ico r s, ∫ ω, F t ω ∂P) ^ 2 ≤
      len⁻¹ * ∑ t ∈ Finset.Ico r s, ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        pL_prob t jL ω * pU_prob t jU ω * D t ω jL jU ^ 2 ∂P := by
    let F2 : ℕ → Ω → ℝ := fun t ω ↦
      ∑ jL : Fin kL, ∑ jU : Fin kU, pL_prob t jL ω * pU_prob t jU ω * D t ω jL jU ^ 2
    have hF_sq : ∀ t ω, F t ω ^ 2 ≤ F2 t ω := fun t ω ↦ by
      have hconv := (convexOn_pow (𝕜 := ℝ) 2).map_sum_le
        (t := Finset.univ ×ˢ (Finset.univ : Finset (Fin kU)))
        (w := fun p : Fin kL × Fin kU ↦ pL_prob t p.1 ω * pU_prob t p.2 ω)
        (p := fun p : Fin kL × Fin kU ↦ D t ω p.1 p.2)
        (fun p _ ↦ mul_nonneg (dtaciProb_nonneg hw₀L hσ_all t p.1)
          (dtaciProb_nonneg hw₀U hσ_all t p.2))
        (by rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, hpU_sum t ω, mul_one, hpL_sum t ω])
        (fun _ _ ↦ show D t ω _ _ ∈ Ici 0 from abs_nonneg _)
      simpa only [F, F2, smul_eq_mul, Finset.sum_product] using hconv
    have h_int_sq : ∀ t ∈ Finset.Ico r s, (∫ ω, F t ω ∂P) ^ 2 ≤ ∫ ω, F2 t ω ∂P := fun t ht ↦ by
      have hF_int := integrable_jointProb_sum' (P := P) (hpL_meas t) (hpU_meas t) (hD_meas t ht)
        (fun jL _ ↦ dtaciProb_nonneg hw₀L hσ_all t jL)
        (fun jU _ ↦ dtaciProb_nonneg hw₀U hσ_all t jU) (hpL_sum t) (hpU_sum t)
        (M := (1 : ℝ)) fun jL jU ω ↦ ⟨abs_nonneg _, hD_le1 t ω jL jU⟩
      have hFsq_int := Integrable.of_bound ((Finset.measurable_sum _ fun jL _ ↦
          Finset.measurable_sum _ fun jU _ ↦ ((hpL_meas t jL).mul (hpU_meas t jU)).mul
            (hD_meas t ht jL jU)).pow_const 2).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
          have h0 := hF_nn t ω
          have h1 : F t ω ≤ 1 := (Finset.sum_le_sum fun jL _ ↦ Finset.sum_le_sum fun jU _ ↦
              mul_le_mul_of_nonneg_left (hD_le1 t ω jL jU) (mul_nonneg
                (dtaciProb_nonneg hw₀L hσ_all t jL) (dtaciProb_nonneg hw₀U hσ_all t jU))).trans_eq
            (by simp_rw [mul_one]; rw [Finset.sum_congr rfl fun jL _ ↦ by
                  rw [← Finset.mul_sum, hpU_sum t ω, mul_one], hpL_sum t ω])
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; change (F t ω) ^ 2 ≤ 1; nlinarith)
      have hF2_int := integrable_jointProb_sum' (P := P) (hpL_meas t) (hpU_meas t)
        (fun jL jU ↦ (hD_meas t ht jL jU).pow_const 2) (fun jL _ ↦ dtaciProb_nonneg hw₀L hσ_all
        t jL) (fun jU _ ↦ dtaciProb_nonneg hw₀U hσ_all t jU) (hpL_sum t) (hpU_sum t)
        (M := (1 : ℝ)) fun jL jU ω ↦ hD_sq_le1 t ω jL jU
      exact ((convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_pow 2).continuousOn
        isClosed_Ici (ae_of_all P fun ω ↦ show F t ω ∈ Ici 0 from hF_nn t ω)
        hF_int hFsq_int).trans (integral_mono hFsq_int hF2_int (hF_sq t))
    have h_avg_sq : (len⁻¹ * ∑ t ∈ Finset.Ico r s, ∫ ω, F t ω ∂P) ^ 2 ≤
        len⁻¹ * ∑ t ∈ Finset.Ico r s, (∫ ω, F t ω ∂P) ^ 2 := by
      have hconv := (convexOn_pow (𝕜 := ℝ) 2).map_sum_le (t := Finset.Ico r s)
        (w := fun _ ↦ len⁻¹) (p := fun t ↦ ∫ ω, F t ω ∂P) (fun _ _ ↦ inv_nonneg.mpr hlp.le)
        (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; exact mul_inv_cancel₀ hlp.ne')
        (fun t _ ↦ show ∫ ω, F t ω ∂P ∈ Ici 0 from integral_nonneg (hF_nn t))
      simpa only [smul_eq_mul, ← Finset.mul_sum] using hconv
    exact h_avg_sq.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_int_sq)
      (inv_nonneg.mpr hlp.le))
  refine ⟨by simpa only [D, pL_prob, pU_prob, clipL, clipU, sq_abs] using h_part1, ?_⟩
  have h_sqrt := Real.sqrt_le_sqrt (h_l1_sq.trans h_part1_sq)
  rw [Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hlp.le)
    (Finset.sum_nonneg fun t _ ↦ integral_nonneg (hF_nn t)))] at h_sqrt
  exact h_sqrt.trans_eq (by
    rw [show (4 * L ^ 2 / p_min) * (boundL + boundU) =
        L ^ 2 * ((4 / p_min) * (boundL + boundU)) by ring,
      Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL])

/-- Theorem 4.4's local conditional coverage deviation bound stated directly on the conditional
coverage `P(Y t ∈ onlineIntersectionSet (QL t) (QU t) (s_L t) (s_U t) ... | ℱ t)` of unclipped
`DtACI` expert trajectories, with oracle levels characterized by one-sided conditional
`onlineConformalSet` coverage. -/
theorem dtaci_onlineIntersectionSet_local_coverage_le_of_lipschitz {Ω 𝒴 : Type*}
    {m₀ : MeasurableSpace Ω} (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {kL kU : ℕ} [NeZero kL] [NeZero kU]
    {αL αU : ℝ} {γL α₀L w₀L : Fin kL → ℝ} {γU α₀U w₀U : Fin kU → ℝ} {η₀L η₀U : ℝ} {σ : ℕ → ℝ}
    {QL QU : ℕ → Ω → ℝ → EReal} {s_L s_U : ℕ → Ω → 𝒴 → ℝ} {Y : ℕ → Ω → 𝒴}
    {αStarL αStarU : ℕ → Ω → ℝ} {r s : ℕ} (hrs : r < s)
    (hαL : αL ∈ Icc (0 : ℝ) 1) (hαU : αU ∈ Icc (0 : ℝ) 1)
    (hw₀L : ∀ j, 0 < w₀L j) (hw₀U : ∀ j, 0 < w₀U j)
    (hw₀L_eq : r = 0 → ∀ i j, w₀L i = w₀L j) (hw₀U_eq : r = 0 → ∀ i j, w₀U i = w₀U j)
    (hα₀L : ∀ j, α₀L j ∈ Icc (-γL j) (1 + γL j)) (hα₀U : ∀ j, α₀U j ∈ Icc (-γU j) (1 + γU j))
    (hγL_pos : ∀ j, 0 < γL j) (hγU_pos : ∀ j, 0 < γU j)
    (hγL_ratio : ∀ (j : ℕ) (hj : j + 1 < kL), γL ⟨j + 1, hj⟩ / γL ⟨j, by omega⟩ ≤ 2)
    (hγU_ratio : ∀ (j : ℕ) (hj : j + 1 < kU), γU ⟨j + 1, hj⟩ / γU ⟨j, by omega⟩ ≤ 2)
    (hγL_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γL ⟨kL - 1, Nat.sub_lt (NeZero.pos kL) Nat.one_pos⟩)
    (hγU_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γU ⟨kU - 1, Nat.sub_lt (NeZero.pos kU) Nat.one_pos⟩)
    (hγL_bot : γL 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStarL t ω - αStarL (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hγU_bot : γU 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      ∫ ω, |αStarU t ω - αStarU (t - 1) ω| ∂P + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη₀L : η₀L = Real.sqrt ((Real.log ((kL : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq αL γL α₀L w₀L (fun _ ↦ η₀L) σ
        (fun n ↦ QL n ω) (fun n ↦ s_L n ω (Y n ω)) t ∂P))
    (hη₀U : η₀U = Real.sqrt ((Real.log ((kU : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq αU γU α₀U w₀U (fun _ ↦ η₀U) σ
        (fun n ↦ QU n ω) (fun n ↦ s_U n ω (Y n ω)) t ∂P))
    (hQL_mono : ∀ t ω, Monotone (QL t ω)) (hQU_mono : ∀ t ω, Monotone (QU t ω))
    (hQL_bot : ∀ t ω, ∀ x ≤ 0, QL t ω x = ⊥) (hQU_bot : ∀ t ω, ∀ x ≤ 0, QU t ω x = ⊥)
    (hQL_top : ∀ t ω, ∀ x ≥ 1, QL t ω x = ⊤) (hQU_top : ∀ t ω, ∀ x ≥ 1, QU t ω x = ⊤)
    (hβL_meas : ∀ t, Measurable[ℱ (t + 1)]
      (fun ω ↦ dtaciPinnedBeta (QL t ω) (s_L t ω (Y t ω))))
    (hβU_meas : ∀ t, Measurable[ℱ (t + 1)]
      (fun ω ↦ dtaciPinnedBeta (QU t ω) (s_U t ω (Y t ω))))
    (hαL_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω) (fun n ↦ s_L n ω (Y n ω)) t j))
    (hαU_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω) (fun n ↦ s_U n ω (Y n ω)) t j))
    (hαStarL_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStarL t))
    (hαStarU_meas : ∀ t ∈ Finset.Ico r s, Measurable[ℱ t] (αStarU t))
    (hαStarL_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStarL t ω ∈ Icc (0 : ℝ) 1)
    (hαStarU_mem : ∀ t ∈ Finset.Ico r s, ∀ ω, αStarU t ω ∈ Icc (0 : ℝ) 1)
    {pL pU : ℝ} (hpL : 0 < pL) (hpU : 0 < pU)
    (h_acL : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (QL t ω') (s_L t ω' (Y t ω'))) id P _ ω) ≪ volume)
    (h_acU : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (QU t ω') (s_U t ω' (Y t ω'))) id P _ ω) ≪ volume)
    (h_covL : ∀ t ∈ Finset.Ico r s,
      P⟦{ω' | Y t ω' ∈ onlineConformalSet (QL t ω') (s_L t ω') (αStarL t ω')} | ℱ t⟧ =ᵐ[P]
        fun _ ↦ 1 - αL)
    (h_covU : ∀ t ∈ Finset.Ico r s,
      P⟦{ω' | Y t ω' ∈ onlineConformalSet (QU t ω') (s_U t ω') (αStarU t ω')} | ℱ t⟧ =ᵐ[P]
        fun _ ↦ 1 - αU)
    (h_densL : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      pL * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (QL t ω') (s_L t ω' (Y t ω'))) id P _ ω).real u)
    (h_densU : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      pU * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (QU t ω') (s_U t ω' (Y t ω'))) id P _ ω).real u)
    {L : ℝ} (hL : 0 ≤ L)
    (h_lip : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P, ∀ a₁ a₂ : ℝ × ℝ,
      a₁ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → a₂ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
        |dtaciJointCondCov ℱ P (fun n ω' ↦ dtaciPinnedBeta (QL n ω') (s_L n ω' (Y n ω')))
            (fun n ω' ↦ dtaciPinnedBeta (QU n ω') (s_U n ω' (Y n ω'))) t ω a₁ -
          dtaciJointCondCov ℱ P (fun n ω' ↦ dtaciPinnedBeta (QL n ω') (s_L n ω' (Y n ω')))
            (fun n ω' ↦ dtaciPinnedBeta (QU n ω') (s_U n ω' (Y n ω'))) t ω a₂| ≤
          L * |(a₁.1 + a₁.2) - (a₂.1 + a₂.2)|) :
    let len : ℝ := ((s - r : ℕ) : ℝ)
    let p_min : ℝ := min pL pU
    let sL_seq : ℕ → Ω → ℝ := fun n ω ↦ s_L n ω (Y n ω)
    let sU_seq : ℕ → Ω → ℝ := fun n ω ↦ s_U n ω (Y n ω)
    let boundL : ℝ := dtaciShortTermBound P αL γL α₀L w₀L η₀L σ QL sL_seq αStarL r s
    let boundU : ℝ := dtaciShortTermBound P αU γU α₀U w₀U η₀U σ QU sU_seq αStarU r s
    let covSet : ℕ → Fin kL → Fin kU → Ω → ℝ := fun t jL jU ↦
      P⟦{ω' | Y t ω' ∈ onlineIntersectionSet (QL t ω') (QU t ω') (s_L t ω') (s_U t ω')
        (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω') (fun n ↦ sL_seq n ω') t jL)
        (dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω') (fun n ↦ sU_seq n ω') t jU)} | ℱ t⟧
    let covStar : ℕ → Ω → ℝ := fun t ↦
      P⟦{ω' | Y t ω' ∈ onlineIntersectionSet (QL t ω') (QU t ω') (s_L t ω') (s_U t ω')
        (αStarL t ω') (αStarU t ω')} | ℱ t⟧
    (len⁻¹ * ∑ t ∈ Finset.Ico r s, (p_min / 4) * ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL_seq n ω) t jL *
          dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU_seq n ω) t jU *
          (covSet t jL jU ω - covStar t ω) ^ 2 ∂P ≤
      L ^ 2 * (boundL + boundU)) ∧
    (len⁻¹ * ∑ t ∈ Finset.Ico r s, ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL_seq n ω) t jL *
          dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU_seq n ω) t jU *
          |covSet t jL jU ω - covStar t ω| ∂P ≤
      L * Real.sqrt ((4 / p_min) * (boundL + boundU))) := by
  intro len p_min sL_seq sU_seq boundL boundU covSet covStar
  have h_quantL : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (QL t ω') (sL_seq t ω')) id P _ ω).real
        (Iio (αStarL t ω)) = αL := fun t ht ↦
    (condExp_mem_onlineConformalSet_eq_iff ℱ t αL (hQL_mono t) (fun ω _ hx ↦ hQL_bot t ω _ hx.le)
      (fun ω _ hx ↦ hQL_top t ω _ hx.le) ((hβL_meas t).mono (ℱ.le (t + 1)) le_rfl)
      (hαStarL_meas t ht) (condDistrib_singleton_zero_of_absolutelyContinuous ℱ (αStarL t) t
        (h_acL t ht))).mp (h_covL t ht)
  have h_quantU : ∀ t ∈ Finset.Ico r s, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (QU t ω') (sU_seq t ω')) id P _ ω).real
        (Iio (αStarU t ω)) = αU := fun t ht ↦
    (condExp_mem_onlineConformalSet_eq_iff ℱ t αU (hQU_mono t) (fun ω _ hx ↦ hQU_bot t ω _ hx.le)
      (fun ω _ hx ↦ hQU_top t ω _ hx.le) ((hβU_meas t).mono (ℱ.le (t + 1)) le_rfl)
      (hαStarU_meas t ht) (condDistrib_singleton_zero_of_absolutelyContinuous ℱ (αStarU t) t
        (h_acU t ht))).mp (h_covU t ht)
  have hmain := dtaci_total_local_coverage_le_of_lipschitz ℱ hrs hαL hαU hw₀L hw₀U hw₀L_eq hw₀U_eq
    hα₀L hα₀U hγL_pos hγU_pos hγL_ratio hγU_ratio hγL_top hγU_top hγL_bot hγU_bot hσ hη₀L hη₀U
    hQL_mono hQU_mono (fun t ω _ hx ↦ hQL_bot t ω _ hx.le) (fun t ω _ hx ↦ hQU_bot t ω _ hx.le)
    (fun t ω _ hx ↦ hQL_top t ω _ hx.le) (fun t ω _ hx ↦ hQU_top t ω _ hx.le)
    hβL_meas hβU_meas hαL_meas hαU_meas hαStarL_meas hαStarU_meas hαStarL_mem hαStarU_mem
    hpL hpU h_quantL h_quantU h_densL h_densU hL h_lip
  let βL : ℕ → Ω → ℝ := fun n ω' ↦ dtaciPinnedBeta (QL n ω') (sL_seq n ω')
  let βU : ℕ → Ω → ℝ := fun n ω' ↦ dtaciPinnedBeta (QU n ω') (sU_seq n ω')
  let cov := dtaciJointCondCov ℱ P βL βU
  have h_ae_set : ∀ t ∈ Finset.Ico r s, ∀ jL jU,
      (fun ω ↦ cov t ω
        (clipUnitLevel (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω) (fun n ↦ sL_seq n ω) t jL),
         clipUnitLevel (dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω)
           (fun n ↦ sU_seq n ω) t jU))) =ᵐ[P] covSet t jL jU := fun t ht jL jU ↦
    dtaciJointCondCov_clip_ae_eq_condExp_onlineIntersectionSet ℱ t (hQL_mono t) (hQU_mono t)
      (hQL_bot t) (hQU_bot t) (hQL_top t) (hQU_top t)
      ((hβL_meas t).mono (ℱ.le (t + 1)) le_rfl) ((hβU_meas t).mono (ℱ.le (t + 1)) le_rfl)
      (hαL_meas t jL) (hαU_meas t jU)
      (condDistrib_singleton_zero_of_absolutelyContinuous ℱ _ t (h_acL t ht))
      (condDistrib_singleton_zero_of_absolutelyContinuous ℱ _ t (h_acU t ht))
  have h_ae_star : ∀ t ∈ Finset.Ico r s,
      (fun ω ↦ cov t ω (αStarL t ω, αStarU t ω)) =ᵐ[P] covStar t := fun t ht ↦
    dtaciJointCondCov_ae_eq_condExp_onlineIntersectionSet ℱ t (hQL_mono t) (hQU_mono t)
      (fun ω _ hx ↦ hQL_bot t ω _ hx.le) (fun ω _ hx ↦ hQU_bot t ω _ hx.le)
      (fun ω _ hx ↦ hQL_top t ω _ hx.le) (fun ω _ hx ↦ hQU_top t ω _ hx.le)
      ((hβL_meas t).mono (ℱ.le (t + 1)) le_rfl) ((hβU_meas t).mono (ℱ.le (t + 1)) le_rfl)
      (hαStarL_meas t ht) (hαStarU_meas t ht)
      (condDistrib_singleton_zero_of_absolutelyContinuous ℱ _ t (h_acL t ht))
      (condDistrib_singleton_zero_of_absolutelyContinuous ℱ _ t (h_acU t ht))
  have h_sq_eq : ∀ t ∈ Finset.Ico r s,
      (∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL_seq n ω) t jL *
          dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU_seq n ω) t jU *
          (covSet t jL jU ω - covStar t ω) ^ 2 ∂P) =
      ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL_seq n ω) t jL *
          dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU_seq n ω) t jU *
          (cov t ω
            (clipUnitLevel (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω) (fun n ↦ sL_seq n ω) t jL),
             clipUnitLevel (dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω)
               (fun n ↦ sU_seq n ω) t jU)) -
            cov t ω (αStarL t ω, αStarU t ω)) ^ 2 ∂P := fun t ht ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun jL ↦ ae_all_iff.mpr fun jU ↦ h_ae_set t ht jL jU,
      h_ae_star t ht] with ω hω1 hω2
    refine Finset.sum_congr rfl fun jL _ ↦ Finset.sum_congr rfl fun jU _ ↦ ?_
    rw [← hω1 jL jU, ← hω2]
  have h_abs_eq : ∀ t ∈ Finset.Ico r s,
      (∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL_seq n ω) t jL *
          dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU_seq n ω) t jU *
          |covSet t jL jU ω - covStar t ω| ∂P) =
      ∫ ω, ∑ jL : Fin kL, ∑ jU : Fin kU,
        dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL_seq n ω) t jL *
          dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU_seq n ω) t jU *
          |cov t ω
            (clipUnitLevel (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω) (fun n ↦ sL_seq n ω) t jL),
             clipUnitLevel (dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω)
               (fun n ↦ sU_seq n ω) t jU)) -
            cov t ω (αStarL t ω, αStarU t ω)| ∂P := fun t ht ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun jL ↦ ae_all_iff.mpr fun jU ↦ h_ae_set t ht jL jU,
      h_ae_star t ht] with ω hω1 hω2
    refine Finset.sum_congr rfl fun jL _ ↦ Finset.sum_congr rfl fun jU _ ↦ ?_
    rw [← hω1 jL jU, ← hω2]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl fun t ht ↦ by rw [h_sq_eq t ht]]; exact hmain.1
  · rw [Finset.sum_congr rfl fun t ht ↦ by rw [h_abs_eq t ht]]; exact hmain.2

/-! ### 4. Concrete intended-domain joint non-vacuity witness -/

private noncomputable def smoothUnitQuantile (x : ℝ) : EReal :=
  if x ≤ 0 then ⊥ else if 1 ≤ x then ⊤ else (x : EReal)

private lemma smoothUnitQuantile_mono : Monotone smoothUnitQuantile := fun x y hxy ↦ by
  by_cases hx0 : x ≤ 0
  · simp [smoothUnitQuantile, hx0]
  · by_cases hy0 : y ≤ 0
    · exact absurd (hxy.trans hy0) hx0
    · by_cases hx1 : 1 ≤ x
      · have hy1 : 1 ≤ y := hx1.trans hxy
        simp [smoothUnitQuantile, hx0, hy0, hx1, hy1]
      · by_cases hy1 : 1 ≤ y
        · simp [smoothUnitQuantile, hx0, hy0, hx1, hy1]
        · simp [smoothUnitQuantile, hx0, hy0, hx1, hy1, hxy]

private lemma smoothUnitQuantile_of_nonpos {x : ℝ} (hx : x ≤ 0) : smoothUnitQuantile x = ⊥ := by
  simp [smoothUnitQuantile, hx]

private lemma smoothUnitQuantile_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothUnitQuantile x = ⊤ := by
  have hn : ¬ x ≤ 0 := by linarith
  simp [smoothUnitQuantile, hn, hx]

private lemma smoothUnitQuantile_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    smoothUnitQuantile x = (x : EReal) := by
  have hn0 : ¬ x ≤ 0 := not_le.mpr hx0
  have hn1 : ¬ 1 ≤ x := not_le.mpr hx1
  simp [smoothUnitQuantile, hn0, hn1]

private lemma dtaciPinnedBeta_smoothUnitQuantile {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    dtaciPinnedBeta smoothUnitQuantile z = 1 - z := by
  let S : Set ℝ := {β ∈ Icc (0 : ℝ) 1 | (z : EReal) ≤ smoothUnitQuantile (1 - β)}
  change sSup S = 1 - z
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by
    rw [sub_zero, smoothUnitQuantile_of_one_le le_rfl]; exact le_top⟩
  have hbdd : BddAbove S := ⟨1, fun _ h ↦ h.1.2⟩
  have hub : ∀ β ∈ S, β ≤ 1 - z := fun β hβ ↦ by
    rcases eq_or_lt_of_le hβ.1.1 with rfl | hb0
    · linarith [hz.2]
    · rcases eq_or_lt_of_le hβ.1.2 with rfl | hb1
      · have hbot : smoothUnitQuantile (1 - 1) = ⊥ := smoothUnitQuantile_of_nonpos (by norm_num)
        have hle := hβ.2; rw [hbot] at hle
        exact absurd hle (not_le_of_gt (EReal.bot_lt_coe z))
      · have hm : smoothUnitQuantile (1 - β) = ((1 - β : ℝ) : EReal) :=
          smoothUnitQuantile_of_mem_Ioo (by linarith) (by linarith)
        have hle := hβ.2; rw [hm, EReal.coe_le_coe_iff] at hle; linarith
  refine le_antisymm (csSup_le ⟨0, h0S⟩ hub) ?_
  by_contra hlt
  have hlt' : sSup S < 1 - z := lt_of_not_ge hlt
  have h0le : 0 ≤ sSup S := le_csSup hbdd h0S
  let β' : ℝ := (sSup S + (1 - z)) / 2
  have hb0 : 0 < β' := by dsimp [β']; linarith
  have hb1 : β' < 1 := by dsimp [β']; linarith [hz.1]
  have hbS : β' ∈ S := ⟨⟨hb0.le, hb1.le⟩, by
    rw [smoothUnitQuantile_of_mem_Ioo (by linarith) (by linarith), EReal.coe_le_coe_iff]
    dsimp [β']; linarith⟩
  have hle := le_csSup hbdd hbS; dsimp [β'] at hle; linarith

private lemma aciErr_smoothUnitQuantile_measurable {Ω : Type*} [m : MeasurableSpace Ω]
    {z τ : Ω → ℝ} (hz : Measurable z) (hτ : Measurable τ) :
    Measurable (fun ω ↦ aciErr smoothUnitQuantile (z ω) (τ ω)) := by
  have hset : {ω : Ω | (z ω : EReal) ≤ smoothUnitQuantile (1 - τ ω)} =
      {ω : Ω | τ ω ≤ 0} ∪ ({ω : Ω | τ ω < 1} ∩ {ω : Ω | z ω ≤ 1 - τ ω}) := by
    ext ω; simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
    rcases le_or_gt (τ ω) 0 with h0 | h0
    · rw [smoothUnitQuantile_of_one_le (by linarith)]
      exact ⟨fun _ ↦ Or.inl h0, fun _ ↦ le_top⟩
    · rcases le_or_gt 1 (τ ω) with h1 | h1
      · rw [smoothUnitQuantile_of_nonpos (by linarith)]
        exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _)),
          fun h ↦ h.elim (fun h' ↦ absurd h' (not_le_of_gt h0))
            (fun h' ↦ absurd h'.1 (not_lt_of_ge h1))⟩
      · rw [smoothUnitQuantile_of_mem_Ioo (by linarith) (by linarith), EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ Or.inr ⟨h1, h⟩,
          fun h ↦ h.elim (fun h' ↦ absurd h' (not_le_of_gt h0)) (fun h' ↦ h'.2)⟩
  have hm : MeasurableSet {ω : Ω | (z ω : EReal) ≤ smoothUnitQuantile (1 - τ ω)} := by
    rw [hset]
    exact (measurableSet_le hτ measurable_const).union
      ((measurableSet_lt hτ measurable_const).inter
        (measurableSet_le hz (measurable_const.sub hτ)))
  have heq : (fun ω ↦ aciErr smoothUnitQuantile (z ω) (τ ω)) =
      fun ω ↦ 1 - {ω' : Ω | (z ω' : EReal) ≤ smoothUnitQuantile (1 - τ ω')}.indicator
        (1 : Ω → ℝ) ω := by
    ext ω; rw [aciErr_apply]
    by_cases h : (z ω : EReal) ≤ smoothUnitQuantile (1 - τ ω) <;> simp [h]
  rw [heq]; exact measurable_const.sub (measurable_one.indicator hm)

private lemma condDistrib_ae_eq_const_of_indep_aux {Ω β E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} {Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    (h_indep : ∀ s u, MeasurableSet s → MeasurableSet u →
      P (X ⁻¹' s ∩ Y ⁻¹' u) = P (X ⁻¹' s) * P (Y ⁻¹' u)) :
    condDistrib Y X P =ᵐ[P.map X] Kernel.const β (P.map Y) := by
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have : IsFiniteMeasure (P.map Y) := Measure.isFiniteMeasure_map P Y
  have hXY : Measurable (fun x ↦ (X x, Y x)) := hX.prodMk hY
  have h_eq : P.map (fun x ↦ (X x, Y x)) = (P.map X).compProd (Kernel.const β (P.map Y)) := by
    rw [Measure.compProd_const]
    refine Measure.ext_prod fun {s} {u} hs hu ↦ ?_
    rw [Measure.map_apply hXY (hs.prod hu), Measure.prod_prod,
      Measure.map_apply hX hs, Measure.map_apply hY hu]
    exact h_indep s u hs hu
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY h_eq

private lemma condDistrib_ae_eq_const_of_indep {Ω E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → E} (hY : Measurable Y) (t : ℕ)
    (h_indep : ∀ s u, MeasurableSet[ℱ t] s → MeasurableSet u →
      P (s ∩ Y ⁻¹' u) = P s * P (Y ⁻¹' u)) :
    ∀ᵐ ω ∂P, (@condDistrib Ω Ω E _ _ _ m₀ (ℱ t) Y id P _ ω) = P.map Y := by
  have hX : @Measurable Ω Ω m₀ (ℱ t) id := measurable_id'' (ℱ.le t)
  have hae := @condDistrib_ae_eq_const_of_indep_aux Ω Ω E m₀ (ℱ t) _ _ _ P _ id Y hX hY
    (fun s u hs hu ↦ h_indep s u hs hu)
  obtain ⟨N, hsub, hNm, hN0⟩ :=
    @exists_measurable_superset_of_null Ω (ℱ t) (@Measure.map Ω Ω m₀ (ℱ t) id P) _
      (ae_iff.mp hae)
  have hPN0 : P N = 0 := by
    have hmap := @Measure.map_apply Ω Ω m₀ (ℱ t) P id hX N hNm
    simpa only [preimage_id] using hmap.symm.trans hN0
  have hnull : P {ω : Ω | ¬ (@condDistrib Ω Ω E _ _ _ m₀ (ℱ t) Y id P _ ω) = P.map Y} = 0 :=
    measure_mono_null (fun ω hω ↦ hsub (by simpa only [Kernel.const_apply] using hω)) hPN0
  exact ae_iff.mpr hnull

private lemma unitIntervalMeasure_props :
    let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    IsProbabilityMeasure μ₀ ∧ μ₀ ≪ volume ∧
      μ₀.map clipUnitLevel = μ₀ ∧ μ₀.map (fun x : ℝ ↦ 1 - x) = μ₀ ∧
      μ₀.real (Iio (1 / 5 : ℝ)) = 1 / 5 ∧ μ₀.real (Iio (1 / 4 : ℝ)) = 1 / 4 ∧
      (∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 → (1 : ℝ) * volume.real u ≤ μ₀.real u) ∧
      (∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (μ₀.map (fun x : ℝ ↦ (x, 1 - x))).real {b : ℝ × ℝ | a.1 ≤ b.1 ∧ a.2 ≤ b.2} =
          max (1 - (a.1 + a.2)) 0) := by
  intro μ₀
  have hIcc : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    change volume.restrict (Icc (0 : ℝ) 1) Set.univ = 1
    rw [Measure.restrict_apply_univ]; exact hIcc⟩
  have hac : μ₀ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hsupp : μ₀ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    dsimp only [μ₀]
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hclip_ae : clipUnitLevel =ᵐ[μ₀] id := by
    filter_upwards [ae_iff.mpr hsupp] with x hx; exact clipUnitLevel_eq_self hx
  have hmap_clip : μ₀.map clipUnitLevel = μ₀ :=
    (Measure.map_congr hclip_ae).trans Measure.map_id
  have hmp_sub : MeasurePreserving (fun x : ℝ ↦ 1 - x) μ₀ μ₀ := by
    have hmp := ((volume : Measure ℝ).measurePreserving_sub_left 1).restrict_preimage
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
      ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
    rwa [hpre] at hmp
  have hquant : ∀ c : ℝ, c ∈ Icc (0 : ℝ) 1 → μ₀.real (Iio c) = c := fun c hc ↦ by
    dsimp only [μ₀]
    rw [Measure.real, Measure.restrict_apply measurableSet_Iio]
    have hinter : Iio c ∩ Icc (0 : ℝ) 1 = Ico (0 : ℝ) c := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.le.trans hc.2⟩⟩
    rw [hinter, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith [hc.1]), sub_zero]
  have hdens : ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      (1 : ℝ) * volume.real u ≤ μ₀.real u := fun u hu hsub ↦ by
    dsimp only [μ₀]
    rw [one_mul, Measure.real, Measure.real, Measure.restrict_apply hu, inter_eq_left.mpr hsub]
  have hcov : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (μ₀.map (fun x : ℝ ↦ (x, 1 - x))).real {b : ℝ × ℝ | a.1 ≤ b.1 ∧ a.2 ≤ b.2} =
        max (1 - (a.1 + a.2)) 0 := fun a ha ↦ by
    have hS : MeasurableSet {b : ℝ × ℝ | a.1 ≤ b.1 ∧ a.2 ≤ b.2} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)
    have hf : Measurable (fun x : ℝ ↦ (x, 1 - x)) := measurable_id.prodMk (measurable_const.sub
      measurable_id)
    rw [map_measureReal_apply hf hS]
    have hpre : (fun x : ℝ ↦ (x, 1 - x)) ⁻¹' {b : ℝ × ℝ | a.1 ≤ b.1 ∧ a.2 ≤ b.2} =
        Icc a.1 (1 - a.2) := by
      ext x; simp only [mem_preimage, mem_ofPred_eq, mem_Icc]
      exact ⟨fun h ↦ ⟨h.1, by linarith [h.2]⟩, fun h ↦ ⟨h.1, by linarith [h.2]⟩⟩
    have hsub : Icc a.1 (1 - a.2) ⊆ Icc (0 : ℝ) 1 := fun x hx ↦
      ⟨ha.1.1.trans hx.1, hx.2.trans (by linarith [ha.2.1])⟩
    dsimp only [μ₀]
    rw [hpre, Measure.real, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
      ← Measure.real, Real.volume_real_Icc]
    congr 1; ring
  exact ⟨hprob, hac, hmap_clip, hmp_sub.map_eq, hquant (1 / 5) ⟨by norm_num, by norm_num⟩,
    hquant (1 / 4) ⟨by norm_num, by norm_num⟩, hdens, hcov⟩

/-- Concrete intended-domain joint non-vacuity witness for Theorem 4.4 (`kL = kU = 2`,
`r = 0 < 2 = s`, `αL = 1/5`, `αU = 1/4`, `pL = pU = 1`, `L = 1`): constructs a filtered product
Lebesgue probability space `(ℝ × ℝ, ℱ, μ₀.prod μ₀)` with coupled continuous two-sided scores,
smooth threshold functions, and fixed-point learning rates `(η₀L, η₀U)` simultaneously satisfying
every hypothesis (and hence every MSE and local conditional coverage conclusion) of
`dtaci_total_mse_bound_clipped`, `dtaci_total_mse_bound_unclipped`,
`dtaci_total_local_coverage_le_of_lipschitz`, and
`dtaci_onlineIntersectionSet_local_coverage_le_of_lipschitz`. -/
theorem exists_dtaci_shortTerm_local_coverage_witness :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (ℱ : Filtration ℕ m₀) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (γL α₀L w₀L γU α₀U w₀U : Fin 2 → ℝ) (η₀L η₀U : ℝ)
      (σ : ℕ → ℝ) (QL QU : ℕ → Ω → ℝ → EReal) (s_L s_U : ℕ → Ω → ℝ → ℝ)
      (Y αStarL αStarU : ℕ → Ω → ℝ),
      let αL : ℝ := 1 / 5
      let αU : ℝ := 1 / 4
      let sL_seq : ℕ → Ω → ℝ := fun n ω ↦ s_L n ω (Y n ω)
      let sU_seq : ℕ → Ω → ℝ := fun n ω ↦ s_U n ω (Y n ω)
      let boundL : ℝ := dtaciShortTermBound P αL γL α₀L w₀L η₀L σ QL sL_seq αStarL 0 2
      let boundU : ℝ := dtaciShortTermBound P αU γU α₀U w₀U η₀U σ QU sU_seq αStarU 0 2
      let covSet : ℕ → Fin 2 → Fin 2 → Ω → ℝ := fun t jL jU ↦
        P⟦{ω' | Y t ω' ∈ onlineIntersectionSet (QL t ω') (QU t ω') (s_L t ω') (s_U t ω')
          (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω') (fun n ↦ sL_seq n ω') t jL)
          (dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω') (fun n ↦ sU_seq n ω') t jU)} | ℱ t⟧
      let covStar : ℕ → Ω → ℝ := fun t ↦
        P⟦{ω' | Y t ω' ∈ onlineIntersectionSet (QL t ω') (QU t ω') (s_L t ω') (s_U t ω')
          (αStarL t ω') (αStarU t ω')} | ℱ t⟧
      (∀ j, 0 < γL j) ∧ (∀ j, 0 < γU j) ∧ 0 ≤ η₀L ∧ 0 ≤ η₀U ∧
      (∀ t ∈ Finset.Ico 0 2, ∀ᵐ ω ∂P, ∀ a₁ a₂ : ℝ × ℝ,
        a₁ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → a₂ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
          |dtaciJointCondCov ℱ P (fun n ω' ↦ dtaciPinnedBeta (QL n ω') (sL_seq n ω'))
              (fun n ω' ↦ dtaciPinnedBeta (QU n ω') (sU_seq n ω')) t ω a₁ -
            dtaciJointCondCov ℱ P (fun n ω' ↦ dtaciPinnedBeta (QL n ω') (sL_seq n ω'))
              (fun n ω' ↦ dtaciPinnedBeta (QU n ω') (sU_seq n ω')) t ω a₂| ≤
            1 * |(a₁.1 + a₁.2) - (a₂.1 + a₂.2)|) ∧
      (((2 - 0 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ico 0 2, (min (1 : ℝ) 1 / 4) *
          ∫ ω, ∑ jL : Fin 2, ∑ jU : Fin 2,
            dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL_seq n ω) t jL *
              dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU_seq n ω) t jU *
              (clipUnitLevel (dtaciExpertLevel αL γL α₀L (fun n ↦ QL n ω)
                  (fun n ↦ sL_seq n ω) t jL) +
                clipUnitLevel (dtaciExpertLevel αU γU α₀U (fun n ↦ QU n ω)
                  (fun n ↦ sU_seq n ω) t jU) -
                (αStarL t ω + αStarU t ω)) ^ 2 ∂P ≤
        boundL + boundU) ∧
      (((2 - 0 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ico 0 2, ((1 : ℝ) / 4) *
          ∫ ω, ∑ jL : Fin 2, ∑ jU : Fin 2,
            dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL_seq n ω) t jL *
              dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU_seq n ω) t jU *
              (covSet t jL jU ω - covStar t ω) ^ 2 ∂P ≤
        1 ^ 2 * (boundL + boundU)) ∧
      (((2 - 0 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ico 0 2,
          ∫ ω, ∑ jL : Fin 2, ∑ jU : Fin 2,
            dtaciProb αL γL α₀L w₀L (fun _ ↦ η₀L) σ (fun n ↦ QL n ω) (fun n ↦ sL_seq n ω) t jL *
              dtaciProb αU γU α₀U w₀U (fun _ ↦ η₀U) σ (fun n ↦ QU n ω) (fun n ↦ sU_seq n ω) t jU *
              |covSet t jL jU ω - covStar t ω| ∂P ≤
        1 * Real.sqrt ((4 / 1) * (boundL + boundU))) := by
  obtain ⟨hprob₀, hac₀, hmap_clip, hmap_sub, hq5, hq4, hdens₀, hcov₀⟩ := unitIntervalMeasure_props
  let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₀ := hprob₀
  let Ω : Type := ℝ × ℝ
  let m₀ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := μ₀.prod μ₀
  have : IsProbabilityMeasure P := inferInstance
  let mSeq : ℕ → MeasurableSpace Ω
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst inferInstance
    | _ + 2 => m₀
  have hm_le : ∀ n, mSeq n ≤ m₀ := fun n ↦ by
    match n with
    | 0 => exact bot_le
    | 1 => exact measurable_fst.comap_le
    | _ + 2 => exact le_rfl
  have hm_mono : Monotone mSeq := monotone_nat_of_le_succ fun n ↦ by
    match n with
    | 0 => exact bot_le
    | 1 => exact measurable_fst.comap_le
    | _ + 2 => exact le_rfl
  let ℱ : Filtration ℕ m₀ := ⟨mSeq, hm_mono, hm_le⟩
  let γ : Fin 2 → ℝ := ![2 / 3, 4 / 3]
  let α₀L : Fin 2 → ℝ := ![1 / 5, 1 / 5]
  let α₀U : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  let w₀ : Fin 2 → ℝ := ![1, 1]
  let σ : ℕ → ℝ := fun _ ↦ 1 / (2 * ((2 - 0 : ℕ) : ℝ))
  let QL : ℕ → Ω → ℝ → EReal := fun _ _ ↦ smoothUnitQuantile
  let QU : ℕ → Ω → ℝ → EReal := fun _ _ ↦ smoothUnitQuantile
  let s_L : ℕ → Ω → ℝ → ℝ := fun _ _ y ↦ 1 - y
  let s_U : ℕ → Ω → ℝ → ℝ := fun _ _ y ↦ y
  let Y : ℕ → Ω → ℝ
    | 0, ω => clipUnitLevel ω.1
    | 1, ω => clipUnitLevel ω.2
    | _ + 2, _ => 1 / 2
  let αStarL : ℕ → Ω → ℝ := fun _ _ ↦ 1 / 5
  let αStarU : ℕ → Ω → ℝ := fun _ _ ↦ 1 / 4
  have hY_mem : ∀ t ω, Y t ω ∈ Icc (0 : ℝ) 1 := fun t ω ↦ by
    match t with
    | 0 => exact clipUnitLevel_mem_Icc ω.1
    | 1 => exact clipUnitLevel_mem_Icc ω.2
    | _ + 2 => exact ⟨by norm_num, by norm_num⟩
  have hclip_cont : Measurable clipUnitLevel := by
    have heq : clipUnitLevel = fun x : ℝ ↦ min (max x 0) 1 := by ext x; rfl
    rw [heq]; exact (measurable_id.max measurable_const).min measurable_const
  have hY_meas : ∀ t, Measurable[ℱ (t + 1)] (Y t) := fun t ↦ by
    match t with
    | 0 => exact hclip_cont.comp (Measurable.of_comap_le le_rfl)
    | 1 => exact hclip_cont.comp measurable_snd
    | _ + 2 => exact measurable_const
  let sL_seq : ℕ → Ω → ℝ := fun n ω ↦ s_L n ω (Y n ω)
  let sU_seq : ℕ → Ω → ℝ := fun n ω ↦ s_U n ω (Y n ω)
  have hsL_mem : ∀ t ω, sL_seq t ω ∈ Icc (0 : ℝ) 1 := fun t ω ↦ by
    have h := hY_mem t ω; exact ⟨by dsimp [sL_seq, s_L]; linarith [h.2],
      by dsimp [sL_seq, s_L]; linarith [h.1]⟩
  have hβL_eq : ∀ t ω, dtaciPinnedBeta (QL t ω) (sL_seq t ω) = Y t ω := fun t ω ↦ by
    dsimp [QL, sL_seq, s_L]
    rw [dtaciPinnedBeta_smoothUnitQuantile (hsL_mem t ω)]; dsimp [sL_seq, s_L]; ring
  have hβU_eq : ∀ t ω, dtaciPinnedBeta (QU t ω) (sU_seq t ω) = 1 - Y t ω := fun t ω ↦ by
    dsimp [QU, sU_seq, s_U]
    exact dtaciPinnedBeta_smoothUnitQuantile (hY_mem t ω)
  have hβL_meas : ∀ t, Measurable[ℱ (t + 1)]
      (fun ω ↦ dtaciPinnedBeta (QL t ω) (sL_seq t ω)) := fun t ↦ by
    simp_rw [hβL_eq]; exact hY_meas t
  have hβU_meas : ∀ t, Measurable[ℱ (t + 1)]
      (fun ω ↦ dtaciPinnedBeta (QU t ω) (sU_seq t ω)) := fun t ↦ by
    simp_rw [hβU_eq]; exact measurable_const.sub (hY_meas t)
  have hα_meas_gen : ∀ (α : ℝ) (α₀ : Fin 2 → ℝ) (s_seq : ℕ → Ω → ℝ),
      (∀ t, Measurable[ℱ (t + 1)] (s_seq t)) →
      ∀ t j, Measurable[ℱ t] (fun ω ↦ dtaciExpertLevel α γ α₀
        (fun n ↦ smoothUnitQuantile) (fun n ↦ s_seq n ω) t j) := by
    intro α α₀ s_seq hs_meas t
    induction t with
    | zero => intro j; simp only [dtaciExpertLevel_def, aciLevel_zero]; exact measurable_const
    | succ t ih =>
      intro j; simp only [dtaciExpertLevel_def, aciLevel_succ]
      have hl : Measurable[ℱ (t + 1)] (fun ω ↦ aciLevel α (γ j) (α₀ j)
          (fun _ ↦ smoothUnitQuantile) (fun n ↦ s_seq n ω) t) :=
        (ih j).mono (ℱ.mono t.le_succ) le_rfl
      have herr : Measurable[ℱ (t + 1)] (fun ω ↦ aciErr smoothUnitQuantile (s_seq t ω)
          (aciLevel α (γ j) (α₀ j) (fun _ ↦ smoothUnitQuantile) (fun n ↦ s_seq n ω) t)) :=
        @aciErr_smoothUnitQuantile_measurable Ω (ℱ (t + 1)) (s_seq t) _ (hs_meas t) hl
      exact hl.add (measurable_const.mul (measurable_const.sub herr))
  have hαL_meas := hα_meas_gen (1 / 5) α₀L sL_seq
    (fun t ↦ measurable_const.sub (hY_meas t))
  have hαU_meas := hα_meas_gen (1 / 4) α₀U sU_seq hY_meas
  have hγ_pos : ∀ j : Fin 2, 0 < γ j := fun j ↦ by fin_cases j <;> norm_num [γ]
  have hw₀_pos : ∀ j : Fin 2, 0 < w₀ j := fun j ↦ by fin_cases j <;> norm_num [w₀]
  have hα₀L_mem : ∀ j : Fin 2, α₀L j ∈ Icc (-γ j) (1 + γ j) := fun j ↦ by
    fin_cases j <;> constructor <;> norm_num [α₀L, γ]
  have hα₀U_mem : ∀ j : Fin 2, α₀U j ∈ Icc (-γ j) (1 + γ j) := fun j ↦ by
    fin_cases j <;> constructor <;> norm_num [α₀U, γ]
  obtain ⟨η₀L, hη₀L_nn, hη₀L_eq⟩ := exists_dtaci_optimal_eta_integral (P := P) (α := 1 / 5)
    (γ := γ) (α₀ := α₀L) (w₀ := w₀) (Q := QL) (s_seq := sL_seq) (r := 0) (s := 2) (by omega)
    ⟨by norm_num, by norm_num⟩ (fun j ↦ (hγ_pos j).le) hα₀L_mem hw₀_pos
    (fun _ _ _ hx ↦ smoothUnitQuantile_of_nonpos hx.le)
    (fun _ _ _ hx ↦ smoothUnitQuantile_of_one_le hx.le)
    (fun t ↦ (hβL_meas t).mono (ℱ.le (t + 1)) le_rfl)
    (fun t j ↦ (hαL_meas t j).mono (ℱ.le t) le_rfl)
  obtain ⟨η₀U, hη₀U_nn, hη₀U_eq⟩ := exists_dtaci_optimal_eta_integral (P := P) (α := 1 / 4)
    (γ := γ) (α₀ := α₀U) (w₀ := w₀) (Q := QU) (s_seq := sU_seq) (r := 0) (s := 2) (by omega)
    ⟨by norm_num, by norm_num⟩ (fun j ↦ (hγ_pos j).le) hα₀U_mem hw₀_pos
    (fun _ _ _ hx ↦ smoothUnitQuantile_of_nonpos hx.le)
    (fun _ _ _ hx ↦ smoothUnitQuantile_of_one_le hx.le)
    (fun t ↦ (hβU_meas t).mono (ℱ.le (t + 1)) le_rfl)
    (fun t j ↦ (hαU_meas t j).mono (ℱ.le t) le_rfl)
  have hmap_Y : ∀ t ∈ Finset.Ico 0 2, P.map (Y t) = μ₀ := fun t ht ↦ by
    obtain ⟨_, ht2⟩ := Finset.mem_Ico.mp ht
    interval_cases t
    · change (μ₀.prod μ₀).map (clipUnitLevel ∘ Prod.fst) = μ₀
      rw [← Measure.map_map hclip_cont measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul, hmap_clip]
    · change (μ₀.prod μ₀).map (clipUnitLevel ∘ Prod.snd) = μ₀
      rw [← Measure.map_map hclip_cont measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul, hmap_clip]
  have hindep_Y : ∀ t ∈ Finset.Ico 0 2, ∀ s u, MeasurableSet[ℱ t] s → MeasurableSet u →
      P (s ∩ Y t ⁻¹' u) = P s * P (Y t ⁻¹' u) := fun t ht s u hs hu ↦ by
    obtain ⟨_, ht2⟩ := Finset.mem_Ico.mp ht
    interval_cases t
    · rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · simp [measure_univ]
    · obtain ⟨A, _, rfl⟩ := hs
      have hpre : (Prod.fst ⁻¹' A : Set Ω) ∩ Y 1 ⁻¹' u = A ×ˢ (clipUnitLevel ⁻¹' u) := by
        ext ⟨x₁, x₂⟩; exact Iff.rfl
      have hs1 : (Prod.fst ⁻¹' A : Set Ω) = A ×ˢ Set.univ := by
        ext ⟨x₁, x₂⟩; exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
      have hu1 : (Y 1 ⁻¹' u : Set Ω) = Set.univ ×ˢ (clipUnitLevel ⁻¹' u) := by
        ext ⟨x₁, x₂⟩; exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
      rw [hpre, hs1, hu1]
      dsimp only [P]
      rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
  have hcondL : ∀ t ∈ Finset.Ico 0 2, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta (QL t ω') (sL_seq t ω'))
        id P _ ω) = μ₀ := fun t ht ↦ by
    simp_rw [hβL_eq]
    have hc := condDistrib_ae_eq_const_of_indep ℱ ((hY_meas t).mono (ℱ.le (t + 1)) le_rfl) t
      (hindep_Y t ht)
    rwa [hmap_Y t ht] at hc
  have hcondU : ∀ t ∈ Finset.Ico 0 2, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t) (fun ω' ↦ dtaciPinnedBeta (QU t ω') (sU_seq t ω'))
        id P _ ω) = μ₀ := fun t ht ↦ by
    simp_rw [hβU_eq]
    have h1m : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
    have hc := condDistrib_ae_eq_const_of_indep (Y := fun ω' ↦ 1 - Y t ω') ℱ
      (h1m.comp ((hY_meas t).mono (ℱ.le (t + 1)) le_rfl)) t
      (fun s u hs hu ↦ hindep_Y t ht s ((fun x : ℝ ↦ 1 - x) ⁻¹' u) hs (h1m hu))
    have hmapU : P.map (fun ω' ↦ 1 - Y t ω') = μ₀ := by
      change P.map ((fun x : ℝ ↦ 1 - x) ∘ Y t) = μ₀
      rw [← Measure.map_map h1m ((hY_meas t).mono (ℱ.le (t + 1)) le_rfl), hmap_Y t ht, hmap_sub]
    rwa [hmapU] at hc
  have hcondJoint : ∀ t ∈ Finset.Ico 0 2, ∀ᵐ ω ∂P,
      (@condDistrib Ω Ω (ℝ × ℝ) _ _ _ m₀ (ℱ t)
        (fun ω' ↦ (dtaciPinnedBeta (QL t ω') (sL_seq t ω'),
          dtaciPinnedBeta (QU t ω') (sU_seq t ω'))) id P _ ω) =
        μ₀.map (fun x : ℝ ↦ (x, 1 - x)) := fun t ht ↦ by
    simp_rw [hβL_eq, hβU_eq]
    have hgm : Measurable (fun x : ℝ ↦ (x, 1 - x)) :=
      measurable_id.prodMk (measurable_const.sub measurable_id)
    have hc := condDistrib_ae_eq_const_of_indep (Y := fun ω' ↦ (Y t ω', 1 - Y t ω')) ℱ
      (hgm.comp ((hY_meas t).mono (ℱ.le (t + 1)) le_rfl)) t
      (fun s u hs hu ↦ hindep_Y t ht s ((fun x : ℝ ↦ (x, 1 - x)) ⁻¹' u) hs (hgm hu))
    have hmapJ : P.map (fun ω' ↦ (Y t ω', 1 - Y t ω')) = μ₀.map (fun x : ℝ ↦ (x, 1 - x)) := by
      change P.map ((fun x : ℝ ↦ (x, 1 - x)) ∘ Y t) = _
      rw [← Measure.map_map hgm ((hY_meas t).mono (ℱ.le (t + 1)) le_rfl), hmap_Y t ht]
    rwa [hmapJ] at hc
  have h_acL : ∀ t ∈ Finset.Ico 0 2, ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (QL t ω') (sL_seq t ω')) id P _ ω) ≪ volume := fun t ht ↦ by
    filter_upwards [hcondL t ht] with ω hω; rw [hω]; exact hac₀
  have h_acU : ∀ t ∈ Finset.Ico 0 2, ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (QU t ω') (sU_seq t ω')) id P _ ω) ≪ volume := fun t ht ↦ by
    filter_upwards [hcondU t ht] with ω hω; rw [hω]; exact hac₀
  have h_quantL : ∀ t ∈ Finset.Ico 0 2, ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (QL t ω') (sL_seq t ω')) id P _ ω).real (Iio (αStarL t ω)) =
        1 / 5 := fun t ht ↦ by
    filter_upwards [hcondL t ht] with ω hω; rw [hω]; exact hq5
  have h_quantU : ∀ t ∈ Finset.Ico 0 2, ∀ᵐ ω ∂P, (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
      (fun ω' ↦ dtaciPinnedBeta (QU t ω') (sU_seq t ω')) id P _ ω).real (Iio (αStarU t ω)) =
        1 / 4 := fun t ht ↦ by
    filter_upwards [hcondU t ht] with ω hω; rw [hω]; exact hq4
  have h_covL : ∀ t ∈ Finset.Ico 0 2,
      P⟦{ω' | Y t ω' ∈ onlineConformalSet (QL t ω') (s_L t ω') (αStarL t ω')} | ℱ t⟧ =ᵐ[P]
        fun _ ↦ 1 - (1 / 5 : ℝ) := fun t ht ↦
    (condExp_mem_onlineConformalSet_eq_iff ℱ t (1 / 5) (fun _ ↦ smoothUnitQuantile_mono)
      (fun _ _ hx ↦ smoothUnitQuantile_of_nonpos hx.le)
      (fun _ _ hx ↦ smoothUnitQuantile_of_one_le hx.le)
      ((hβL_meas t).mono (ℱ.le (t + 1)) le_rfl) measurable_const
      (condDistrib_singleton_zero_of_absolutelyContinuous ℱ _ t (h_acL t ht))).mpr (h_quantL t ht)
  have h_covU : ∀ t ∈ Finset.Ico 0 2,
      P⟦{ω' | Y t ω' ∈ onlineConformalSet (QU t ω') (s_U t ω') (αStarU t ω')} | ℱ t⟧ =ᵐ[P]
        fun _ ↦ 1 - (1 / 4 : ℝ) := fun t ht ↦
    (condExp_mem_onlineConformalSet_eq_iff ℱ t (1 / 4) (fun _ ↦ smoothUnitQuantile_mono)
      (fun _ _ hx ↦ smoothUnitQuantile_of_nonpos hx.le)
      (fun _ _ hx ↦ smoothUnitQuantile_of_one_le hx.le)
      ((hβU_meas t).mono (ℱ.le (t + 1)) le_rfl) measurable_const
      (condDistrib_singleton_zero_of_absolutelyContinuous ℱ _ t (h_acU t ht))).mpr (h_quantU t ht)
  have h_densL : ∀ t ∈ Finset.Ico 0 2, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      (1 : ℝ) * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (QL t ω') (sL_seq t ω')) id P _ ω).real u := fun t ht ↦ by
    filter_upwards [hcondL t ht] with ω hω; rw [hω]; exact hdens₀
  have h_densU : ∀ t ∈ Finset.Ico 0 2, ∀ᵐ ω ∂P, ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 →
      (1 : ℝ) * volume.real u ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ (ℱ t)
        (fun ω' ↦ dtaciPinnedBeta (QU t ω') (sU_seq t ω')) id P _ ω).real u := fun t ht ↦ by
    filter_upwards [hcondU t ht] with ω hω; rw [hω]; exact hdens₀
  have h_lip : ∀ t ∈ Finset.Ico 0 2, ∀ᵐ ω ∂P, ∀ a₁ a₂ : ℝ × ℝ,
      a₁ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → a₂ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
        |dtaciJointCondCov ℱ P (fun n ω' ↦ dtaciPinnedBeta (QL n ω') (sL_seq n ω'))
            (fun n ω' ↦ dtaciPinnedBeta (QU n ω') (sU_seq n ω')) t ω a₁ -
          dtaciJointCondCov ℱ P (fun n ω' ↦ dtaciPinnedBeta (QL n ω') (sL_seq n ω'))
            (fun n ω' ↦ dtaciPinnedBeta (QU n ω') (sU_seq n ω')) t ω a₂| ≤
          1 * |(a₁.1 + a₁.2) - (a₂.1 + a₂.2)| := fun t ht ↦ by
    filter_upwards [hcondJoint t ht] with ω hω a₁ a₂ ha₁ ha₂
    rw [dtaciJointCondCov_def, dtaciJointCondCov_def, hω, hcov₀ a₁ ha₁, hcov₀ a₂ ha₂, one_mul]
    rcases le_total 0 (1 - (a₁.1 + a₁.2)) with h1 | h1 <;>
      rcases le_total 0 (1 - (a₂.1 + a₂.2)) with h2 | h2 <;>
      simp only [max_eq_left, max_eq_right, h1, h2] <;>
      exact abs_le.mpr ⟨by cases abs_cases ((a₁.1 + a₁.2) - (a₂.1 + a₂.2)) <;> linarith,
        by cases abs_cases ((a₁.1 + a₁.2) - (a₂.1 + a₂.2)) <;> linarith⟩
  have hγ_ratio : ∀ (j : ℕ) (hj : j + 1 < 2), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2 := by
    intro j hj; have hj0 : j = 0 := by omega
    subst hj0; norm_num [γ]
  have hγ_top : Real.sqrt (1 + 1 / ((2 - 0 : ℕ) : ℝ)) ≤
      γ ⟨2 - 1, Nat.sub_lt (NeZero.pos 2) Nat.one_pos⟩ := by
    change Real.sqrt (1 + 1 / 2) ≤ 4 / 3
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hγL_bot : γ 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (0 + 1) 2,
      ∫ ω, |αStarL t ω - αStarL (t - 1) ω| ∂P + 1) / ((2 - 0 : ℕ) : ℝ)) := by
    have h0 : ∑ t ∈ Finset.Ico (0 + 1) 2, ∫ ω, |αStarL t ω - αStarL (t - 1) ω| ∂P = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [αStarL]
    rw [h0]; change (2 / 3 : ℝ) ≤ Real.sqrt ((0 + 1) / 2)
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hγU_bot : γ 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (0 + 1) 2,
      ∫ ω, |αStarU t ω - αStarU (t - 1) ω| ∂P + 1) / ((2 - 0 : ℕ) : ℝ)) := by
    have h0 : ∑ t ∈ Finset.Ico (0 + 1) 2, ∫ ω, |αStarU t ω - αStarU (t - 1) ω| ∂P = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [αStarU]
    rw [h0]; change (2 / 3 : ℝ) ≤ Real.sqrt ((0 + 1) / 2)
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hmse := dtaci_total_mse_bound_clipped ℱ (r := 0) (s := 2) (by omega)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hw₀_pos hw₀_pos
    (fun _ i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun _ i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    hα₀L_mem hα₀U_mem hγ_pos hγ_pos hγ_ratio hγ_ratio hγ_top hγ_top hγL_bot hγU_bot
    (fun _ ↦ rfl) hη₀L_eq hη₀U_eq
    (fun _ _ ↦ smoothUnitQuantile_mono) (fun _ _ ↦ smoothUnitQuantile_mono)
    (fun _ _ _ hx ↦ smoothUnitQuantile_of_nonpos hx.le)
    (fun _ _ _ hx ↦ smoothUnitQuantile_of_nonpos hx.le)
    (fun _ _ _ hx ↦ smoothUnitQuantile_of_one_le hx.le)
    (fun _ _ _ hx ↦ smoothUnitQuantile_of_one_le hx.le)
    hβL_meas hβU_meas hαL_meas hαU_meas
    (fun _ _ ↦ measurable_const) (fun _ _ ↦ measurable_const)
    (fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
    zero_lt_one zero_lt_one h_quantL h_quantU h_densL h_densU
  have hloc := dtaci_onlineIntersectionSet_local_coverage_le_of_lipschitz
    (s_L := s_L) (s_U := s_U) (Y := Y) ℱ (r := 0) (s := 2)
    (by omega) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hw₀_pos hw₀_pos
    (fun _ i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun _ i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    hα₀L_mem hα₀U_mem hγ_pos hγ_pos hγ_ratio hγ_ratio hγ_top hγ_top hγL_bot hγU_bot
    (fun _ ↦ rfl) hη₀L_eq hη₀U_eq
    (fun _ _ ↦ smoothUnitQuantile_mono) (fun _ _ ↦ smoothUnitQuantile_mono)
    (fun _ _ _ hx ↦ smoothUnitQuantile_of_nonpos hx)
    (fun _ _ _ hx ↦ smoothUnitQuantile_of_nonpos hx)
    (fun _ _ _ hx ↦ smoothUnitQuantile_of_one_le hx)
    (fun _ _ _ hx ↦ smoothUnitQuantile_of_one_le hx)
    hβL_meas hβU_meas hαL_meas hαU_meas
    (fun _ _ ↦ measurable_const) (fun _ _ ↦ measurable_const)
    (fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
    zero_lt_one zero_lt_one h_acL h_acU h_covL h_covU h_densL h_densU zero_le_one h_lip
  refine ⟨Ω, m₀, ℱ, P, inferInstance, γ, α₀L, w₀, γ, α₀U, w₀, η₀L, η₀U, σ, QL, QU,
    s_L, s_U, Y, αStarL, αStarU, hγ_pos, hγ_pos, hη₀L_nn, hη₀U_nn, h_lip,
    hmse, ?_, ?_⟩
  · simpa only [min_self] using hloc.1
  · simpa only [min_self] using hloc.2

end Papers.arxiv_2606_18199
