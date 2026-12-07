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

/-!
# Finite-Sample Tail-Specific and Global Coverage under Exchangeability

Formalization of finite-sample tail-specific and global coverage guarantees under exchangeability,
covering one-sided split conformal validity across all four one-sided score families, global
coverage of the intersection prediction interval, the truncated-vs-signed quantile tie-overcoverage
mechanism, and an asymmetric intended-domain non-vacuity witness from
`main.tex`.

## Main declarations

- **Measurability helpers**:
  `Papers.«arxiv-2606.18199».measurableSet_mem_splitConformalSet`,
  `Papers.«arxiv-2606.18199».nullMeasurableSet_mem_splitConformalSet`,
  `Papers.«arxiv-2606.18199».measurableSet_prod_mem_splitConformalSet`,
  `Papers.«arxiv-2606.18199».nullMeasurableSet_prod_mem_splitConformalSet`,
  `Papers.«arxiv-2606.18199».measurableSet_mem_splitIntersectionSet`,
  `Papers.«arxiv-2606.18199».nullMeasurableSet_mem_splitIntersectionSet`,
  `Papers.«arxiv-2606.18199».measurableSet_prod_mem_splitIntersectionSet`,
  `Papers.«arxiv-2606.18199».nullMeasurableSet_prod_mem_splitIntersectionSet`.
- **One-sided finite-sample validity across score families**:
  lower bounds (`_ge`) and a.s.-distinctness upper bounds (`_le_of_ae_injective`) on both `(Ω, P)`
  and `(Θ × Ω, μ.prod P)` for `lowerResidualScore` / `upperResidualScore`,
  `lowerStdResidualScore` / `upperStdResidualScore`,
  `lowerTruncQuantileScore` / `upperTruncQuantileScore`, and
  `lowerSignedQuantileScore` / `upperSignedQuantileScore`.
- **Intersection interval global coverage**:
  `Papers.«arxiv-2606.18199».measureReal_mem_splitIntersectionSet_ge`,
  `Papers.«arxiv-2606.18199».measureReal_mem_splitIntersectionSet_le_of_ae_injective`,
  `Papers.«arxiv-2606.18199».measureReal_mem_splitIntersectionSet_equalTail`,
  `Papers.«arxiv-2606.18199».measureReal_prod_mem_splitIntersectionSet_ge`,
  `Papers.«arxiv-2606.18199».measureReal_prod_mem_splitIntersectionSet_le_of_ae_injective`,
  `Papers.«arxiv-2606.18199».measureReal_prod_mem_splitIntersectionSet_equalTail`,
  together with `OrdConnected` interval characterizations, explicit `Set.Icc` representations for
  `αLo, αHi ∈ [1 / (n + 1), 1)`, and instantiations for all four one-sided score pairs.
- **Truncated vs. signed tie-overcoverage mechanism**:
  `Papers.«arxiv-2606.18199».mem_splitConformalSet_upperTruncQuantileScore_of_le`,
  `Papers.«arxiv-2606.18199».mem_splitConformalSet_lowerTruncQuantileScore_of_le`,
  `Papers.«arxiv-2606.18199».exists_truncQuantile_ties_overcoverage_vs_signed`.
- **Asymmetric non-vacuity witness**:
  `Papers.«arxiv-2606.18199».exists_asymmetric_splitIntersectionSet_witness`.

## Source correspondence

From `main.tex`:

- Section 4.1 (`\label{thm:onesided_validity_three_families}`,
  `\label{eq:onesided_lower_bounds_general}`, `\label{eq:onesided_upper_bounds_general}`):
  one-sided validity theorems across all four one-sided score pairs.
- Section 4.1 and Appendix C (`\label{thm:two_sided_coverage}`,
  `\label{_thm:two_sided_coverage}`):
  `Papers.«arxiv-2606.18199».measureReal_mem_splitIntersectionSet_ge`,
  `Papers.«arxiv-2606.18199».measureReal_mem_splitIntersectionSet_le_of_ae_injective`,
  `Papers.«arxiv-2606.18199».measureReal_mem_splitIntersectionSet_equalTail`,
  and their product-measure and score-family instantiations.
- Appendix E.1 (technical details on overcoverage of the truncated quantile score):
  `Papers.«arxiv-2606.18199».mem_splitConformalSet_upperTruncQuantileScore_of_le`,
  `Papers.«arxiv-2606.18199».exists_truncQuantile_ties_overcoverage_vs_signed`.

-/

@[expose] public section

namespace Papers.arxiv_2606_18199

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

/-! ### 1. Measurability helpers for split conformal and intersection events -/

section Measurability

/-- Measurability of the fixed-predictor split conformal coverage event. -/
theorem measurableSet_mem_splitConformalSet {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴}
    (hZ_meas : Measurable Z) {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s)) (α : ℝ) :
    MeasurableSet {ω | (Z ω (Fin.last n)).2 ∈
      splitConformalSet s (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} := by
  have hlhs : Measurable (fun ω ↦ (s (Z ω (Fin.last n)).1 (Z ω (Fin.last n)).2 : EReal)) :=
    continuous_coe_real_ereal.measurable.comp
      (hs.comp ((measurable_pi_apply (Fin.last n)).comp hZ_meas))
  have hrhs : Measurable (fun ω ↦ conformalQuantile α
      (fun i : Fin n ↦ s (Z ω i.castSucc).1 (Z ω i.castSucc).2)) :=
    (measurable_conformalQuantile α).comp
      (Measurable.of_eval fun i ↦ hs.comp ((measurable_pi_apply i.castSucc).comp hZ_meas))
  simpa only [Set.mem_ofPred_eq, mem_splitConformalSet_iff] using measurableSet_le hlhs hrhs

private lemma ae_eq_splitConformal_mk {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure Ω} {n : ℕ}
    {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴} (hZ_meas : AEMeasurable Z P) (s : 𝒳 → 𝒴 → ℝ) (α : ℝ) :
    ({ω | (Z ω (Fin.last n)).2 ∈
        splitConformalSet s (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} : Set Ω) =ᵐ[P]
      {ω | (hZ_meas.mk Z ω (Fin.last n)).2 ∈
        splitConformalSet s (fun i ↦ hZ_meas.mk Z ω i.castSucc)
          (hZ_meas.mk Z ω (Fin.last n)).1 α} := by
  filter_upwards [hZ_meas.ae_eq_mk] with ω hω
  simp only [mem_splitConformalSet_iff, hω]

/-- Null-measurability of the fixed-predictor split conformal coverage event under `P`. -/
theorem nullMeasurableSet_mem_splitConformalSet {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure Ω} {n : ℕ}
    {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴} (hZ_meas : AEMeasurable Z P)
    {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s)) (α : ℝ) :
    NullMeasurableSet {ω | (Z ω (Fin.last n)).2 ∈
      splitConformalSet s (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} P :=
  (measurableSet_mem_splitConformalSet hZ_meas.measurable_mk hs α).nullMeasurableSet.congr
    (ae_eq_splitConformal_mk hZ_meas s α).symm

/-- Measurability of the random-predictor split conformal coverage event on `Θ × Ω`. -/
theorem measurableSet_prod_mem_splitConformalSet {Θ Ω 𝒳 𝒴 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ}
    {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴} (hZ_meas : Measurable Z)
    {s : Θ → 𝒳 → 𝒴 → ℝ} (hs : Measurable (fun p : Θ × 𝒳 × 𝒴 ↦ s p.1 p.2.1 p.2.2)) (α : ℝ) :
    MeasurableSet {p : Θ × Ω | (Z p.2 (Fin.last n)).2 ∈
      splitConformalSet (s p.1) (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 α} := by
  have hlhs : Measurable (fun p : Θ × Ω ↦
      (s p.1 (Z p.2 (Fin.last n)).1 (Z p.2 (Fin.last n)).2 : EReal)) :=
    continuous_coe_real_ereal.measurable.comp
      (hs.comp (measurable_fst.prodMk ((measurable_pi_apply (Fin.last n)).comp
        (hZ_meas.comp measurable_snd))))
  have hrhs : Measurable (fun p : Θ × Ω ↦ conformalQuantile α
      (fun i : Fin n ↦ s p.1 (Z p.2 i.castSucc).1 (Z p.2 i.castSucc).2)) :=
    (measurable_conformalQuantile α).comp (Measurable.of_eval fun i ↦
      hs.comp (measurable_fst.prodMk ((measurable_pi_apply i.castSucc).comp
        (hZ_meas.comp measurable_snd))))
  simpa only [Set.mem_ofPred_eq, mem_splitConformalSet_iff] using measurableSet_le hlhs hrhs

private lemma ae_eq_prod_splitConformal_mk {Θ Ω 𝒳 𝒴 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure Θ) (P : Measure Ω) {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴}
    (hZ_meas : AEMeasurable Z P) (s : Θ → 𝒳 → 𝒴 → ℝ) (α : ℝ) :
    ({p : Θ × Ω | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet (s p.1)
        (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 α} : Set (Θ × Ω)) =ᵐ[μ.prod P]
      {p : Θ × Ω | (hZ_meas.mk Z p.2 (Fin.last n)).2 ∈ splitConformalSet (s p.1)
        (fun i ↦ hZ_meas.mk Z p.2 i.castSucc) (hZ_meas.mk Z p.2 (Fin.last n)).1 α} := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hZ_meas.ae_eq_mk] with p hp
  simp only [mem_splitConformalSet_iff, hp]

/-- Null-measurability of the random-predictor split conformal coverage event under `μ.prod P`. -/
theorem nullMeasurableSet_prod_mem_splitConformalSet {Θ Ω 𝒳 𝒴 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure Θ) (P : Measure Ω) {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴}
    (hZ_meas : AEMeasurable Z P)
    {s : Θ → 𝒳 → 𝒴 → ℝ} (hs : Measurable (fun p : Θ × 𝒳 × 𝒴 ↦ s p.1 p.2.1 p.2.2)) (α : ℝ) :
    NullMeasurableSet {p : Θ × Ω | (Z p.2 (Fin.last n)).2 ∈
      splitConformalSet (s p.1) (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 α} (μ.prod P) :=
  (measurableSet_prod_mem_splitConformalSet hZ_meas.measurable_mk hs α).nullMeasurableSet.congr
    (ae_eq_prod_splitConformal_mk μ P hZ_meas s α).symm

private lemma splitIntersectionEvent_eq_inter {Ω 𝒳 : Type*} {n : ℕ}
    (Z : Ω → Fin (n + 1) → 𝒳 × ℝ) (sL sU : 𝒳 → ℝ → ℝ) (αLo αHi : ℝ) :
    {ω | (Z ω (Fin.last n)).2 ∈
        splitIntersectionSet sL sU (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} =
      {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalSet sL (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo} ∩
      {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalSet sU (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αHi} := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_splitIntersectionSet_iff]

private lemma prodSplitIntersectionEvent_eq_inter {Θ Ω 𝒳 : Type*} {n : ℕ}
    (Z : Ω → Fin (n + 1) → 𝒳 × ℝ) (sL sU : Θ → 𝒳 → ℝ → ℝ) (αLo αHi : ℝ) :
    {p : Θ × Ω | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet (sL p.1) (sU p.1)
        (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo αHi} =
      {p : Θ × Ω | (Z p.2 (Fin.last n)).2 ∈
        splitConformalSet (sL p.1) (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo} ∩
      {p : Θ × Ω | (Z p.2 (Fin.last n)).2 ∈
        splitConformalSet (sU p.1) (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αHi} := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_splitIntersectionSet_iff]

/-- Measurability of the fixed-predictor two-sided intersection coverage event. -/
theorem measurableSet_mem_splitIntersectionSet {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × ℝ} (hZ_meas : Measurable Z)
    {sL sU : 𝒳 → ℝ → ℝ} (hsL : Measurable (Function.uncurry sL))
    (hsU : Measurable (Function.uncurry sU)) (αLo αHi : ℝ) :
    MeasurableSet {ω | (Z ω (Fin.last n)).2 ∈
      splitIntersectionSet sL sU (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} := by
  rw [splitIntersectionEvent_eq_inter]
  exact (measurableSet_mem_splitConformalSet hZ_meas hsL αLo).inter
    (measurableSet_mem_splitConformalSet hZ_meas hsU αHi)

/-- Null-measurability of the fixed-predictor two-sided intersection coverage event under `P`. -/
theorem nullMeasurableSet_mem_splitIntersectionSet {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}
    (hZ_meas : AEMeasurable Z P) {sL sU : 𝒳 → ℝ → ℝ}
    (hsL : Measurable (Function.uncurry sL)) (hsU : Measurable (Function.uncurry sU))
    (αLo αHi : ℝ) :
    NullMeasurableSet {ω | (Z ω (Fin.last n)).2 ∈
      splitIntersectionSet sL sU (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} P := by
  rw [splitIntersectionEvent_eq_inter]
  exact (nullMeasurableSet_mem_splitConformalSet hZ_meas hsL αLo).inter
    (nullMeasurableSet_mem_splitConformalSet hZ_meas hsU αHi)

/-- Measurability of the random-predictor two-sided intersection coverage event on `Θ × Ω`. -/
theorem measurableSet_prod_mem_splitIntersectionSet {Θ Ω 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}
    (hZ_meas : Measurable Z) {sL sU : Θ → 𝒳 → ℝ → ℝ}
    (hsL : Measurable (fun p : Θ × 𝒳 × ℝ ↦ sL p.1 p.2.1 p.2.2))
    (hsU : Measurable (fun p : Θ × 𝒳 × ℝ ↦ sU p.1 p.2.1 p.2.2)) (αLo αHi : ℝ) :
    MeasurableSet {p : Θ × Ω | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet (sL p.1) (sU p.1)
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo αHi} := by
  rw [prodSplitIntersectionEvent_eq_inter]
  exact (measurableSet_prod_mem_splitConformalSet hZ_meas hsL αLo).inter
    (measurableSet_prod_mem_splitConformalSet hZ_meas hsU αHi)

/-- Null-measurability of the random-predictor two-sided intersection event under `μ.prod P`. -/
theorem nullMeasurableSet_prod_mem_splitIntersectionSet {Θ Ω 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] (μ : Measure Θ) (P : Measure Ω) {n : ℕ}
    {Z : Ω → Fin (n + 1) → 𝒳 × ℝ} (hZ_meas : AEMeasurable Z P) {sL sU : Θ → 𝒳 → ℝ → ℝ}
    (hsL : Measurable (fun p : Θ × 𝒳 × ℝ ↦ sL p.1 p.2.1 p.2.2))
    (hsU : Measurable (fun p : Θ × 𝒳 × ℝ ↦ sU p.1 p.2.1 p.2.2)) (αLo αHi : ℝ) :
    NullMeasurableSet {p : Θ × Ω | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet (sL p.1)
      (sU p.1) (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo αHi} (μ.prod P) := by
  rw [prodSplitIntersectionEvent_eq_inter]
  exact (nullMeasurableSet_prod_mem_splitConformalSet μ P hZ_meas hsL αLo).inter
    (nullMeasurableSet_prod_mem_splitConformalSet μ P hZ_meas hsU αHi)

end Measurability

/-! ### 2. One-sided finite-sample validity across score families -/

section OneSidedValidity

private lemma measurable_prod_pred {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {f : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ f p.1 p.2.1) :=
  hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

private lemma measurable_prod_sub_snd {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {f : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ f p.1 p.2.1 - p.2.2) :=
  (measurable_prod_pred hf).sub (measurable_snd.comp measurable_snd)

private lemma measurable_prod_snd_sub {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {f : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ p.2.2 - f p.1 p.2.1) :=
  (measurable_snd.comp measurable_snd).sub (measurable_prod_pred hf)

private lemma measurable_prod_lowerResidual {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {fhat : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry fhat)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ lowerResidualScore (fhat p.1) p.2.1 p.2.2) := by
  simpa only [lowerResidualScore_apply] using measurable_prod_sub_snd hf

private lemma measurable_prod_upperResidual {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {fhat : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry fhat)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ upperResidualScore (fhat p.1) p.2.1 p.2.2) := by
  simpa only [upperResidualScore_apply] using measurable_prod_snd_sub hf

private lemma measurable_prod_lowerStdResidual {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {fhat sigmahat : Θ → 𝒳 → ℝ}
    (hf : Measurable (Function.uncurry fhat)) (hσ : Measurable (Function.uncurry sigmahat)) :
    Measurable
      (fun p : Θ × 𝒳 × ℝ ↦ lowerStdResidualScore (fhat p.1) (sigmahat p.1) p.2.1 p.2.2) := by
  simpa only [lowerStdResidualScore_apply] using show
      Measurable (fun p : Θ × 𝒳 × ℝ ↦ (fhat p.1 p.2.1 - p.2.2) / sigmahat p.1 p.2.1) from
    (measurable_prod_sub_snd hf).div (measurable_prod_pred hσ)

private lemma measurable_prod_upperStdResidual {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {fhat sigmahat : Θ → 𝒳 → ℝ}
    (hf : Measurable (Function.uncurry fhat)) (hσ : Measurable (Function.uncurry sigmahat)) :
    Measurable
      (fun p : Θ × 𝒳 × ℝ ↦ upperStdResidualScore (fhat p.1) (sigmahat p.1) p.2.1 p.2.2) := by
  simpa only [upperStdResidualScore_apply] using show
      Measurable (fun p : Θ × 𝒳 × ℝ ↦ (p.2.2 - fhat p.1 p.2.1) / sigmahat p.1 p.2.1) from
    (measurable_prod_snd_sub hf).div (measurable_prod_pred hσ)

private lemma measurable_prod_lowerTruncQuantile {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {qhatLo : Θ → 𝒳 → ℝ} (hlo : Measurable (Function.uncurry qhatLo)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ lowerTruncQuantileScore (qhatLo p.1) p.2.1 p.2.2) := by
  simpa only [lowerTruncQuantileScore_apply] using
    (measurable_prod_sub_snd hlo).max measurable_const

private lemma measurable_prod_upperTruncQuantile {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {qhatHi : Θ → 𝒳 → ℝ} (hhi : Measurable (Function.uncurry qhatHi)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ upperTruncQuantileScore (qhatHi p.1) p.2.1 p.2.2) := by
  simpa only [upperTruncQuantileScore_apply] using
    (measurable_prod_snd_sub hhi).max measurable_const

private lemma measurable_prod_lowerSignedQuantile {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {qhatLo : Θ → 𝒳 → ℝ} (hlo : Measurable (Function.uncurry qhatLo)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ lowerSignedQuantileScore (qhatLo p.1) p.2.1 p.2.2) := by
  simpa only [lowerSignedQuantileScore_apply] using measurable_prod_sub_snd hlo

private lemma measurable_prod_upperSignedQuantile {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {qhatHi : Θ → 𝒳 → ℝ} (hhi : Measurable (Function.uncurry qhatHi)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ upperSignedQuantileScore (qhatHi p.1) p.2.1 p.2.2) := by
  simpa only [upperSignedQuantileScore_apply] using measurable_prod_snd_sub hhi

/-! #### 2.1 Fixed-predictor one-sided validity on `(Ω, P)` -/

section FixedPredictor

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}
  (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)

include hZ hZ_meas

/-- Finite-sample lower coverage bound for `lowerResidualScore`. -/
theorem measureReal_mem_splitConformalSet_lowerResidual_ge {fhat : 𝒳 → ℝ} (hf : Measurable fhat)
    {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet
      (lowerResidualScore fhat) (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} :=
  measureReal_mem_splitConformalSet_ge hZ hZ_meas (measurable_lowerResidualScore hf) hα

/-- Finite-sample upper coverage bound for `lowerResidualScore` under a.s. distinctness. -/
theorem measureReal_mem_splitConformalSet_lowerResidual_le_of_ae_injective {fhat : 𝒳 → ℝ}
    (hf : Measurable fhat)
    (hZ_inj : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ lowerResidualScore fhat (Z ω i).1 (Z ω i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet (lowerResidualScore fhat)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas
    (measurable_lowerResidualScore hf) hZ_inj hα

/-- Finite-sample lower coverage bound for `upperResidualScore`. -/
theorem measureReal_mem_splitConformalSet_upperResidual_ge {fhat : 𝒳 → ℝ} (hf : Measurable fhat)
    {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet
      (upperResidualScore fhat) (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} :=
  measureReal_mem_splitConformalSet_ge hZ hZ_meas (measurable_upperResidualScore hf) hα

/-- Finite-sample upper coverage bound for `upperResidualScore` under a.s. distinctness. -/
theorem measureReal_mem_splitConformalSet_upperResidual_le_of_ae_injective {fhat : 𝒳 → ℝ}
    (hf : Measurable fhat)
    (hZ_inj : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ upperResidualScore fhat (Z ω i).1 (Z ω i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet (upperResidualScore fhat)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas
    (measurable_upperResidualScore hf) hZ_inj hα

/-- Finite-sample lower coverage bound for `lowerStdResidualScore`. -/
theorem measureReal_mem_splitConformalSet_lowerStdResidual_ge {fhat sigmahat : 𝒳 → ℝ}
    (hf : Measurable fhat) (hσ : Measurable sigmahat) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet
      (lowerStdResidualScore fhat sigmahat) (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} :=
  measureReal_mem_splitConformalSet_ge hZ hZ_meas (measurable_lowerStdResidualScore hf hσ) hα

/-- Finite-sample upper coverage bound for `lowerStdResidualScore` under a.s. distinctness. -/
theorem measureReal_mem_splitConformalSet_lowerStdResidual_le_of_ae_injective
    {fhat sigmahat : 𝒳 → ℝ} (hf : Measurable fhat) (hσ : Measurable sigmahat)
    (hZ_inj : ∀ᵐ ω ∂P, Function.Injective
      (fun i ↦ lowerStdResidualScore fhat sigmahat (Z ω i).1 (Z ω i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet (lowerStdResidualScore fhat sigmahat)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas
    (measurable_lowerStdResidualScore hf hσ) hZ_inj hα

/-- Finite-sample lower coverage bound for `upperStdResidualScore`. -/
theorem measureReal_mem_splitConformalSet_upperStdResidual_ge {fhat sigmahat : 𝒳 → ℝ}
    (hf : Measurable fhat) (hσ : Measurable sigmahat) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet
      (upperStdResidualScore fhat sigmahat) (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} :=
  measureReal_mem_splitConformalSet_ge hZ hZ_meas (measurable_upperStdResidualScore hf hσ) hα

/-- Finite-sample upper coverage bound for `upperStdResidualScore` under a.s. distinctness. -/
theorem measureReal_mem_splitConformalSet_upperStdResidual_le_of_ae_injective
    {fhat sigmahat : 𝒳 → ℝ} (hf : Measurable fhat) (hσ : Measurable sigmahat)
    (hZ_inj : ∀ᵐ ω ∂P, Function.Injective
      (fun i ↦ upperStdResidualScore fhat sigmahat (Z ω i).1 (Z ω i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet (upperStdResidualScore fhat sigmahat)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas
    (measurable_upperStdResidualScore hf hσ) hZ_inj hα

/-- Finite-sample lower coverage bound for `lowerTruncQuantileScore`. -/
theorem measureReal_mem_splitConformalSet_lowerTruncQuantile_ge {qhatLo : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet
      (lowerTruncQuantileScore qhatLo) (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} :=
  measureReal_mem_splitConformalSet_ge hZ hZ_meas (measurable_lowerTruncQuantileScore hlo) hα

/-- Finite-sample upper coverage bound for `lowerTruncQuantileScore` under a.s. distinctness. -/
theorem measureReal_mem_splitConformalSet_lowerTruncQuantile_le_of_ae_injective {qhatLo : 𝒳 → ℝ}
    (hlo : Measurable qhatLo)
    (hZ_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ lowerTruncQuantileScore qhatLo (Z ω i).1 (Z ω i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet (lowerTruncQuantileScore qhatLo)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas
    (measurable_lowerTruncQuantileScore hlo) hZ_inj hα

/-- Finite-sample lower coverage bound for `upperTruncQuantileScore`. -/
theorem measureReal_mem_splitConformalSet_upperTruncQuantile_ge {qhatHi : 𝒳 → ℝ}
    (hhi : Measurable qhatHi) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet
      (upperTruncQuantileScore qhatHi) (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} :=
  measureReal_mem_splitConformalSet_ge hZ hZ_meas (measurable_upperTruncQuantileScore hhi) hα

/-- Finite-sample upper coverage bound for `upperTruncQuantileScore` under a.s. distinctness. -/
theorem measureReal_mem_splitConformalSet_upperTruncQuantile_le_of_ae_injective {qhatHi : 𝒳 → ℝ}
    (hhi : Measurable qhatHi)
    (hZ_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ upperTruncQuantileScore qhatHi (Z ω i).1 (Z ω i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet (upperTruncQuantileScore qhatHi)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas
    (measurable_upperTruncQuantileScore hhi) hZ_inj hα

/-- Finite-sample lower coverage bound for `lowerSignedQuantileScore`. -/
theorem measureReal_mem_splitConformalSet_lowerSignedQuantile_ge {qhatLo : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet
      (lowerSignedQuantileScore qhatLo) (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} :=
  measureReal_mem_splitConformalSet_ge hZ hZ_meas (measurable_lowerSignedQuantileScore hlo) hα

/-- Finite-sample upper coverage bound for `lowerSignedQuantileScore` under a.s. distinctness. -/
theorem measureReal_mem_splitConformalSet_lowerSignedQuantile_le_of_ae_injective {qhatLo : 𝒳 → ℝ}
    (hlo : Measurable qhatLo)
    (hZ_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ lowerSignedQuantileScore qhatLo (Z ω i).1 (Z ω i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet (lowerSignedQuantileScore qhatLo)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas
    (measurable_lowerSignedQuantileScore hlo) hZ_inj hα

/-- Finite-sample lower coverage bound for `upperSignedQuantileScore`. -/
theorem measureReal_mem_splitConformalSet_upperSignedQuantile_ge {qhatHi : 𝒳 → ℝ}
    (hhi : Measurable qhatHi) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet
      (upperSignedQuantileScore qhatHi) (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} :=
  measureReal_mem_splitConformalSet_ge hZ hZ_meas (measurable_upperSignedQuantileScore hhi) hα

/-- Finite-sample upper coverage bound for `upperSignedQuantileScore` under a.s. distinctness. -/
theorem measureReal_mem_splitConformalSet_upperSignedQuantile_le_of_ae_injective {qhatHi : 𝒳 → ℝ}
    (hhi : Measurable qhatHi)
    (hZ_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ upperSignedQuantileScore qhatHi (Z ω i).1 (Z ω i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitConformalSet (upperSignedQuantileScore qhatHi)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas
    (measurable_upperSignedQuantileScore hhi) hZ_inj hα

end FixedPredictor

/-! #### 2.2 Random-training-fold one-sided validity on `(Θ × Ω, μ.prod P)` -/

section RandomPredictor

variable {Θ Ω 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}
  (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)

include hZ hZ_meas

/-- Random-training-fold lower coverage bound for `lowerResidualScore`. -/
theorem measureReal_prod_mem_splitConformalSet_lowerResidual_ge {fhat : Θ → 𝒳 → ℝ}
    (hf : Measurable (Function.uncurry fhat)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (lowerResidualScore (fhat p.1)) (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 α} :=
  measureReal_prod_mem_splitConformalSet_ge (μ := μ) (s := fun θ ↦ lowerResidualScore (fhat θ))
    hZ hZ_meas (measurable_prod_lowerResidual hf) hα

/-- Random-training-fold upper coverage bound for `lowerResidualScore` under a.s. distinctness. -/
theorem measureReal_prod_mem_splitConformalSet_lowerResidual_le_of_ae_injective
    {fhat : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry fhat))
    (h_inj : ∀ᵐ p ∂(μ.prod P),
      Function.Injective (fun i ↦ lowerResidualScore (fhat p.1) (Z p.2 i).1 (Z p.2 i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet (lowerResidualScore (fhat p.1))
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_prod_mem_splitConformalSet_le_of_ae_injective (μ := μ)
    (s := fun θ ↦ lowerResidualScore (fhat θ)) hZ hZ_meas (measurable_prod_lowerResidual hf)
    h_inj hα

/-- Random-training-fold lower coverage bound for `upperResidualScore`. -/
theorem measureReal_prod_mem_splitConformalSet_upperResidual_ge {fhat : Θ → 𝒳 → ℝ}
    (hf : Measurable (Function.uncurry fhat)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (upperResidualScore (fhat p.1)) (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 α} :=
  measureReal_prod_mem_splitConformalSet_ge (μ := μ) (s := fun θ ↦ upperResidualScore (fhat θ))
    hZ hZ_meas (measurable_prod_upperResidual hf) hα

/-- Random-training-fold upper coverage bound for `upperResidualScore` under a.s. distinctness. -/
theorem measureReal_prod_mem_splitConformalSet_upperResidual_le_of_ae_injective
    {fhat : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry fhat))
    (h_inj : ∀ᵐ p ∂(μ.prod P),
      Function.Injective (fun i ↦ upperResidualScore (fhat p.1) (Z p.2 i).1 (Z p.2 i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet (upperResidualScore (fhat p.1))
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_prod_mem_splitConformalSet_le_of_ae_injective (μ := μ)
    (s := fun θ ↦ upperResidualScore (fhat θ)) hZ hZ_meas (measurable_prod_upperResidual hf)
    h_inj hα

/-- Random-training-fold lower coverage bound for `lowerStdResidualScore`. -/
theorem measureReal_prod_mem_splitConformalSet_lowerStdResidual_ge {fhat sigmahat : Θ → 𝒳 → ℝ}
    (hf : Measurable (Function.uncurry fhat)) (hσ : Measurable (Function.uncurry sigmahat))
    {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (lowerStdResidualScore (fhat p.1) (sigmahat p.1)) (fun i ↦ Z p.2 i.castSucc)
      (Z p.2 (Fin.last n)).1 α} :=
  measureReal_prod_mem_splitConformalSet_ge (μ := μ)
    (s := fun θ ↦ lowerStdResidualScore (fhat θ) (sigmahat θ))
    hZ hZ_meas (measurable_prod_lowerStdResidual hf hσ) hα

/-- Random-training-fold upper coverage bound for `lowerStdResidualScore` (a.s. distinct). -/
theorem measureReal_prod_mem_splitConformalSet_lowerStdResidual_le_of_ae_injective
    {fhat sigmahat : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry fhat))
    (hσ : Measurable (Function.uncurry sigmahat))
    (h_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective
      (fun i ↦ lowerStdResidualScore (fhat p.1) (sigmahat p.1) (Z p.2 i).1 (Z p.2 i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (lowerStdResidualScore (fhat p.1) (sigmahat p.1)) (fun i ↦ Z p.2 i.castSucc)
      (Z p.2 (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_prod_mem_splitConformalSet_le_of_ae_injective (μ := μ)
    (s := fun θ ↦ lowerStdResidualScore (fhat θ) (sigmahat θ))
    hZ hZ_meas (measurable_prod_lowerStdResidual hf hσ) h_inj hα

/-- Random-training-fold lower coverage bound for `upperStdResidualScore`. -/
theorem measureReal_prod_mem_splitConformalSet_upperStdResidual_ge {fhat sigmahat : Θ → 𝒳 → ℝ}
    (hf : Measurable (Function.uncurry fhat)) (hσ : Measurable (Function.uncurry sigmahat))
    {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (upperStdResidualScore (fhat p.1) (sigmahat p.1)) (fun i ↦ Z p.2 i.castSucc)
      (Z p.2 (Fin.last n)).1 α} :=
  measureReal_prod_mem_splitConformalSet_ge (μ := μ)
    (s := fun θ ↦ upperStdResidualScore (fhat θ) (sigmahat θ))
    hZ hZ_meas (measurable_prod_upperStdResidual hf hσ) hα

/-- Random-training-fold upper coverage bound for `upperStdResidualScore` (a.s. distinct). -/
theorem measureReal_prod_mem_splitConformalSet_upperStdResidual_le_of_ae_injective
    {fhat sigmahat : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry fhat))
    (hσ : Measurable (Function.uncurry sigmahat))
    (h_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective
      (fun i ↦ upperStdResidualScore (fhat p.1) (sigmahat p.1) (Z p.2 i).1 (Z p.2 i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (upperStdResidualScore (fhat p.1) (sigmahat p.1)) (fun i ↦ Z p.2 i.castSucc)
      (Z p.2 (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_prod_mem_splitConformalSet_le_of_ae_injective (μ := μ)
    (s := fun θ ↦ upperStdResidualScore (fhat θ) (sigmahat θ))
    hZ hZ_meas (measurable_prod_upperStdResidual hf hσ) h_inj hα

/-- Random-training-fold lower coverage bound for `lowerTruncQuantileScore`. -/
theorem measureReal_prod_mem_splitConformalSet_lowerTruncQuantile_ge {qhatLo : Θ → 𝒳 → ℝ}
    (hlo : Measurable (Function.uncurry qhatLo)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (lowerTruncQuantileScore (qhatLo p.1)) (fun i ↦ Z p.2 i.castSucc)
      (Z p.2 (Fin.last n)).1 α} :=
  measureReal_prod_mem_splitConformalSet_ge (μ := μ)
    (s := fun θ ↦ lowerTruncQuantileScore (qhatLo θ)) hZ hZ_meas
    (measurable_prod_lowerTruncQuantile hlo) hα

/-- Random-training-fold upper coverage bound for `lowerTruncQuantileScore` (a.s. distinct). -/
theorem measureReal_prod_mem_splitConformalSet_lowerTruncQuantile_le_of_ae_injective
    {qhatLo : Θ → 𝒳 → ℝ} (hlo : Measurable (Function.uncurry qhatLo))
    (h_inj : ∀ᵐ p ∂(μ.prod P),
      Function.Injective (fun i ↦ lowerTruncQuantileScore (qhatLo p.1) (Z p.2 i).1 (Z p.2 i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (lowerTruncQuantileScore (qhatLo p.1)) (fun i ↦ Z p.2 i.castSucc)
      (Z p.2 (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_prod_mem_splitConformalSet_le_of_ae_injective (μ := μ)
    (s := fun θ ↦ lowerTruncQuantileScore (qhatLo θ)) hZ hZ_meas
    (measurable_prod_lowerTruncQuantile hlo) h_inj hα

/-- Random-training-fold lower coverage bound for `upperTruncQuantileScore`. -/
theorem measureReal_prod_mem_splitConformalSet_upperTruncQuantile_ge {qhatHi : Θ → 𝒳 → ℝ}
    (hhi : Measurable (Function.uncurry qhatHi)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (upperTruncQuantileScore (qhatHi p.1)) (fun i ↦ Z p.2 i.castSucc)
      (Z p.2 (Fin.last n)).1 α} :=
  measureReal_prod_mem_splitConformalSet_ge (μ := μ)
    (s := fun θ ↦ upperTruncQuantileScore (qhatHi θ)) hZ hZ_meas
    (measurable_prod_upperTruncQuantile hhi) hα

/-- Random-training-fold upper coverage bound for `upperTruncQuantileScore` (a.s. distinct). -/
theorem measureReal_prod_mem_splitConformalSet_upperTruncQuantile_le_of_ae_injective
    {qhatHi : Θ → 𝒳 → ℝ} (hhi : Measurable (Function.uncurry qhatHi))
    (h_inj : ∀ᵐ p ∂(μ.prod P),
      Function.Injective (fun i ↦ upperTruncQuantileScore (qhatHi p.1) (Z p.2 i).1 (Z p.2 i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (upperTruncQuantileScore (qhatHi p.1)) (fun i ↦ Z p.2 i.castSucc)
      (Z p.2 (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_prod_mem_splitConformalSet_le_of_ae_injective (μ := μ)
    (s := fun θ ↦ upperTruncQuantileScore (qhatHi θ)) hZ hZ_meas
    (measurable_prod_upperTruncQuantile hhi) h_inj hα

/-- Random-training-fold lower coverage bound for `lowerSignedQuantileScore`. -/
theorem measureReal_prod_mem_splitConformalSet_lowerSignedQuantile_ge {qhatLo : Θ → 𝒳 → ℝ}
    (hlo : Measurable (Function.uncurry qhatLo)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (lowerSignedQuantileScore (qhatLo p.1)) (fun i ↦ Z p.2 i.castSucc)
      (Z p.2 (Fin.last n)).1 α} :=
  measureReal_prod_mem_splitConformalSet_ge (μ := μ)
    (s := fun θ ↦ lowerSignedQuantileScore (qhatLo θ)) hZ hZ_meas
    (measurable_prod_lowerSignedQuantile hlo) hα

/-- Random-training-fold upper coverage bound for `lowerSignedQuantileScore` (a.s. distinct). -/
theorem measureReal_prod_mem_splitConformalSet_lowerSignedQuantile_le_of_ae_injective
    {qhatLo : Θ → 𝒳 → ℝ} (hlo : Measurable (Function.uncurry qhatLo))
    (h_inj : ∀ᵐ p ∂(μ.prod P),
      Function.Injective (fun i ↦ lowerSignedQuantileScore (qhatLo p.1) (Z p.2 i).1 (Z p.2 i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (lowerSignedQuantileScore (qhatLo p.1)) (fun i ↦ Z p.2 i.castSucc)
      (Z p.2 (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_prod_mem_splitConformalSet_le_of_ae_injective (μ := μ)
    (s := fun θ ↦ lowerSignedQuantileScore (qhatLo θ)) hZ hZ_meas
    (measurable_prod_lowerSignedQuantile hlo) h_inj hα

/-- Random-training-fold lower coverage bound for `upperSignedQuantileScore`. -/
theorem measureReal_prod_mem_splitConformalSet_upperSignedQuantile_ge {qhatHi : Θ → 𝒳 → ℝ}
    (hhi : Measurable (Function.uncurry qhatHi)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (upperSignedQuantileScore (qhatHi p.1)) (fun i ↦ Z p.2 i.castSucc)
      (Z p.2 (Fin.last n)).1 α} :=
  measureReal_prod_mem_splitConformalSet_ge (μ := μ)
    (s := fun θ ↦ upperSignedQuantileScore (qhatHi θ)) hZ hZ_meas
    (measurable_prod_upperSignedQuantile hhi) hα

/-- Random-training-fold upper coverage bound for `upperSignedQuantileScore` (a.s. distinct). -/
theorem measureReal_prod_mem_splitConformalSet_upperSignedQuantile_le_of_ae_injective
    {qhatHi : Θ → 𝒳 → ℝ} (hhi : Measurable (Function.uncurry qhatHi))
    (h_inj : ∀ᵐ p ∂(μ.prod P),
      Function.Injective (fun i ↦ upperSignedQuantileScore (qhatHi p.1) (Z p.2 i).1 (Z p.2 i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitConformalSet
      (upperSignedQuantileScore (qhatHi p.1)) (fun i ↦ Z p.2 i.castSucc)
      (Z p.2 (Fin.last n)).1 α} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  measureReal_prod_mem_splitConformalSet_le_of_ae_injective (μ := μ)
    (s := fun θ ↦ upperSignedQuantileScore (qhatHi θ)) hZ hZ_meas
    (measurable_prod_upperSignedQuantile hhi) h_inj hα

end RandomPredictor

end OneSidedValidity

/-! ### 3. Intersection interval global coverage (general theory) -/

section IntersectionValidity

private lemma one_sub_add_le_measureReal_inter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {αLo αHi : ℝ}
    (hlo : 1 - αLo ≤ P.real A) (hhi : 1 - αHi ≤ P.real B) :
    1 - (αLo + αHi) ≤ P.real (A ∩ B) := by
  have hsub : P.real (A ∩ B)ᶜ ≤ P.real Aᶜ + P.real Bᶜ := by
    rw [Set.compl_inter]
    exact measureReal_union_le _ _
  rw [measureReal_compl (hA.inter hB), measureReal_compl hA, measureReal_compl hB,
    probReal_univ] at hsub
  linarith

private lemma measureReal_inter_le_sub_max {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} {αLo αHi c : ℝ}
    (hlo : P.real A ≤ 1 - αLo + c) (hhi : P.real B ≤ 1 - αHi + c) :
    P.real (A ∩ B) ≤ 1 - max αLo αHi + c := by
  have hL : P.real (A ∩ B) ≤ 1 - αLo + c := (measureReal_mono Set.inter_subset_left).trans hlo
  have hR : P.real (A ∩ B) ≤ 1 - αHi + c := (measureReal_mono Set.inter_subset_right).trans hhi
  rcases max_choice αLo αHi with h | h <;> rw [h] <;> linarith

section FixedIntersection

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}

/-- Finite-sample global coverage lower bound for `splitIntersectionSet` under exchangeability:
coverage is at least `1 - (αLo + αHi)`. -/
theorem measureReal_mem_splitIntersectionSet_ge (hZ : IsExchangeable Z P)
    (hZ_meas : AEMeasurable Z P) {sL sU : 𝒳 → ℝ → ℝ}
    (hsL : Measurable (Function.uncurry sL)) (hsU : Measurable (Function.uncurry sU))
    {αLo αHi : ℝ} (hαLo : 0 ≤ αLo) (hαHi : 0 ≤ αHi) :
    1 - (αLo + αHi) ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈
      splitIntersectionSet sL sU (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} := by
  have hL_ae := ae_eq_splitConformal_mk hZ_meas sL αLo
  have hU_ae := ae_eq_splitConformal_mk hZ_meas sU αHi
  have hL_ge := measureReal_mem_splitConformalSet_ge hZ hZ_meas hsL hαLo
  have hU_ge := measureReal_mem_splitConformalSet_ge hZ hZ_meas hsU hαHi
  rw [measureReal_congr hL_ae] at hL_ge
  rw [measureReal_congr hU_ae] at hU_ge
  rw [splitIntersectionEvent_eq_inter, measureReal_congr (hL_ae.inter hU_ae)]
  exact one_sub_add_le_measureReal_inter
    (measurableSet_mem_splitConformalSet hZ_meas.measurable_mk hsL αLo)
    (measurableSet_mem_splitConformalSet hZ_meas.measurable_mk hsU αHi) hL_ge hU_ge

/-- Finite-sample global coverage upper bound for `splitIntersectionSet` (a.s. distinct). -/
theorem measureReal_mem_splitIntersectionSet_le_of_ae_injective (hZ : IsExchangeable Z P)
    (hZ_meas : AEMeasurable Z P) {sL sU : 𝒳 → ℝ → ℝ}
    (hsL : Measurable (Function.uncurry sL)) (hsU : Measurable (Function.uncurry sU))
    (hL_inj : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ sL (Z ω i).1 (Z ω i).2))
    (hU_inj : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ sU (Z ω i).1 (Z ω i).2))
    {αLo αHi : ℝ} (hαLo : αLo ≤ 1 + 1 / ((n : ℝ) + 1)) (hαHi : αHi ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈
      splitIntersectionSet sL sU (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) := by
  rw [splitIntersectionEvent_eq_inter]
  exact measureReal_inter_le_sub_max
    (measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas hsL hL_inj hαLo)
    (measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas hsU hU_inj hαHi)

/-- Equal-tail specialization (`αLo = α / 2`, `αHi = α / 2`) of the finite-sample global
coverage sandwich for `splitIntersectionSet`. -/
theorem measureReal_mem_splitIntersectionSet_equalTail (hZ : IsExchangeable Z P)
    (hZ_meas : AEMeasurable Z P) {sL sU : 𝒳 → ℝ → ℝ}
    (hsL : Measurable (Function.uncurry sL)) (hsU : Measurable (Function.uncurry sU))
    (hL_inj : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ sL (Z ω i).1 (Z ω i).2))
    (hU_inj : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ sU (Z ω i).1 (Z ω i).2))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α / 2 ≤ 1 + 1 / ((n : ℝ) + 1)) :
    1 - α ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitIntersectionSet sL sU
        (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 (α / 2) (α / 2)} ∧
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitIntersectionSet sL sU
        (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 (α / 2) (α / 2)} ≤
      1 - α / 2 + 1 / ((n : ℝ) + 1) := by
  have hge := measureReal_mem_splitIntersectionSet_ge hZ hZ_meas hsL hsU
    (αLo := α / 2) (αHi := α / 2) (by linarith) (by linarith)
  have hle := measureReal_mem_splitIntersectionSet_le_of_ae_injective hZ hZ_meas hsL hsU
    hL_inj hU_inj hα1 hα1
  rw [add_halves] at hge; rw [max_self] at hle; exact ⟨hge, hle⟩

end FixedIntersection

section RandomIntersection

variable {Θ Ω 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}

/-- Random-training-fold global coverage lower bound for `splitIntersectionSet` under `μ.prod P`.
-/
theorem measureReal_prod_mem_splitIntersectionSet_ge (hZ : IsExchangeable Z P)
    (hZ_meas : AEMeasurable Z P) {sL sU : Θ → 𝒳 → ℝ → ℝ}
    (hsL : Measurable (fun p : Θ × 𝒳 × ℝ ↦ sL p.1 p.2.1 p.2.2))
    (hsU : Measurable (fun p : Θ × 𝒳 × ℝ ↦ sU p.1 p.2.1 p.2.2))
    {αLo αHi : ℝ} (hαLo : 0 ≤ αLo) (hαHi : 0 ≤ αHi) :
    1 - (αLo + αHi) ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈
      splitIntersectionSet (sL p.1) (sU p.1) (fun i ↦ Z p.2 i.castSucc)
        (Z p.2 (Fin.last n)).1 αLo αHi} := by
  have hL_ae := ae_eq_prod_splitConformal_mk μ P hZ_meas sL αLo
  have hU_ae := ae_eq_prod_splitConformal_mk μ P hZ_meas sU αHi
  have hL_ge := measureReal_prod_mem_splitConformalSet_ge (μ := μ) hZ hZ_meas hsL hαLo
  have hU_ge := measureReal_prod_mem_splitConformalSet_ge (μ := μ) hZ hZ_meas hsU hαHi
  rw [measureReal_congr hL_ae] at hL_ge
  rw [measureReal_congr hU_ae] at hU_ge
  rw [prodSplitIntersectionEvent_eq_inter, measureReal_congr (hL_ae.inter hU_ae)]
  exact one_sub_add_le_measureReal_inter
    (measurableSet_prod_mem_splitConformalSet hZ_meas.measurable_mk hsL αLo)
    (measurableSet_prod_mem_splitConformalSet hZ_meas.measurable_mk hsU αHi) hL_ge hU_ge

/-- Random-training-fold global coverage upper bound for `splitIntersectionSet` (a.s. distinct). -/
theorem measureReal_prod_mem_splitIntersectionSet_le_of_ae_injective (hZ : IsExchangeable Z P)
    (hZ_meas : AEMeasurable Z P) {sL sU : Θ → 𝒳 → ℝ → ℝ}
    (hsL : Measurable (fun p : Θ × 𝒳 × ℝ ↦ sL p.1 p.2.1 p.2.2))
    (hsU : Measurable (fun p : Θ × 𝒳 × ℝ ↦ sU p.1 p.2.1 p.2.2))
    (hL_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective (fun i ↦ sL p.1 (Z p.2 i).1 (Z p.2 i).2))
    (hU_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective (fun i ↦ sU p.1 (Z p.2 i).1 (Z p.2 i).2))
    {αLo αHi : ℝ} (hαLo : αLo ≤ 1 + 1 / ((n : ℝ) + 1)) (hαHi : αHi ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈
      splitIntersectionSet (sL p.1) (sU p.1) (fun i ↦ Z p.2 i.castSucc)
        (Z p.2 (Fin.last n)).1 αLo αHi} ≤ 1 - max αLo αHi + 1 / ((n : ℝ) + 1) := by
  rw [prodSplitIntersectionEvent_eq_inter]
  exact measureReal_inter_le_sub_max
    (measureReal_prod_mem_splitConformalSet_le_of_ae_injective (μ := μ)
      hZ hZ_meas hsL hL_inj hαLo)
    (measureReal_prod_mem_splitConformalSet_le_of_ae_injective (μ := μ)
      hZ hZ_meas hsU hU_inj hαHi)

/-- Equal-tail specialization (`αLo = α / 2`, `αHi = α / 2`) of the random-training-fold
finite-sample global coverage sandwich for `splitIntersectionSet` under `μ.prod P`. -/
theorem measureReal_prod_mem_splitIntersectionSet_equalTail (hZ : IsExchangeable Z P)
    (hZ_meas : AEMeasurable Z P) {sL sU : Θ → 𝒳 → ℝ → ℝ}
    (hsL : Measurable (fun p : Θ × 𝒳 × ℝ ↦ sL p.1 p.2.1 p.2.2))
    (hsU : Measurable (fun p : Θ × 𝒳 × ℝ ↦ sU p.1 p.2.1 p.2.2))
    (hL_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective (fun i ↦ sL p.1 (Z p.2 i).1 (Z p.2 i).2))
    (hU_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective (fun i ↦ sU p.1 (Z p.2 i).1 (Z p.2 i).2))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α / 2 ≤ 1 + 1 / ((n : ℝ) + 1)) :
    1 - α ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet (sL p.1) (sU p.1)
        (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 (α / 2) (α / 2)} ∧
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet (sL p.1) (sU p.1)
        (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 (α / 2) (α / 2)} ≤
      1 - α / 2 + 1 / ((n : ℝ) + 1) := by
  have hge := measureReal_prod_mem_splitIntersectionSet_ge (μ := μ) hZ hZ_meas hsL hsU
    (αLo := α / 2) (αHi := α / 2) (by linarith) (by linarith)
  have hle := measureReal_prod_mem_splitIntersectionSet_le_of_ae_injective (μ := μ)
    hZ hZ_meas hsL hsU hL_inj hU_inj hα1 hα1
  rw [add_halves] at hge; rw [max_self] at hle; exact ⟨hge, hle⟩

end RandomIntersection

end IntersectionValidity

/-! ### 4. Score-family instantiations and explicit interval forms -/

section ScoreFamilyIntersection

private lemma conformalQuantile_eq_coe_toReal {α : ℝ} {n : ℕ} (s : Fin n → ℝ)
    (hα : α ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    conformalQuantile α s = ((conformalQuantile α s).toReal : EReal) := by
  rw [conformalQuantile_eq_coe_of_mem_Ico s hα.1 hα.2, EReal.toReal_coe]

section IntervalFormulas

variable {𝒳 : Type*}

/-- Order-connected interval property of `splitIntersectionSet` for the residual score pair. -/
theorem ordConnected_splitIntersectionSet_residual (fhat : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ)
    (x : 𝒳) (αLo αHi : ℝ) :
    (splitIntersectionSet (lowerResidualScore fhat) (upperResidualScore fhat)
      cal x αLo αHi).OrdConnected :=
  ordConnected_splitIntersectionSet_of_quasiconvexOn _ _ cal x αLo αHi
    (quasiconvexOn_lowerResidualScore fhat x) (quasiconvexOn_upperResidualScore fhat x)

/-- Order-connected interval property of `splitIntersectionSet` for standardized residuals
(`0 ≤ sigmahat x`). -/
theorem ordConnected_splitIntersectionSet_stdResidual (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) {x : 𝒳} (hσ : 0 ≤ sigmahat x) (αLo αHi : ℝ) :
    (splitIntersectionSet (lowerStdResidualScore fhat sigmahat)
      (upperStdResidualScore fhat sigmahat) cal x αLo αHi).OrdConnected :=
  ordConnected_splitIntersectionSet_of_quasiconvexOn _ _ cal x αLo αHi
    (quasiconvexOn_lowerStdResidualScore fhat sigmahat hσ)
    (quasiconvexOn_upperStdResidualScore fhat sigmahat hσ)

/-- Order-connected interval property of `splitIntersectionSet` for truncated quantiles. -/
theorem ordConnected_splitIntersectionSet_truncQuantile (qhatLo qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (αLo αHi : ℝ) :
    (splitIntersectionSet (lowerTruncQuantileScore qhatLo) (upperTruncQuantileScore qhatHi)
      cal x αLo αHi).OrdConnected :=
  ordConnected_splitIntersectionSet_of_quasiconvexOn _ _ cal x αLo αHi
    (quasiconvexOn_lowerTruncQuantileScore qhatLo x)
    (quasiconvexOn_upperTruncQuantileScore qhatHi x)

/-- Order-connected interval property of `splitIntersectionSet` for signed quantiles. -/
theorem ordConnected_splitIntersectionSet_signedQuantile (qhatLo qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (αLo αHi : ℝ) :
    (splitIntersectionSet (lowerSignedQuantileScore qhatLo) (upperSignedQuantileScore qhatHi)
      cal x αLo αHi).OrdConnected :=
  ordConnected_splitIntersectionSet_of_quasiconvexOn _ _ cal x αLo αHi
    (quasiconvexOn_lowerSignedQuantileScore qhatLo x)
    (quasiconvexOn_upperSignedQuantileScore qhatHi x)

/-- Explicit `Set.Icc` formula for the residual intersection set on `[1 / (n + 1), 1)`. -/
theorem splitIntersectionSet_residual_eq_Icc_of_mem_Ico (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo αHi : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    splitIntersectionSet (lowerResidualScore fhat) (upperResidualScore fhat) cal x αLo αHi =
      Set.Icc
        (fhat x - (conformalQuantile αLo
          (fun i ↦ lowerResidualScore fhat (cal i).1 (cal i).2)).toReal)
        (fhat x + (conformalQuantile αHi
          (fun i ↦ upperResidualScore fhat (cal i).1 (cal i).2)).toReal) :=
  splitIntersectionSet_residual_eq_Icc fhat cal x
    (conformalQuantile_eq_coe_toReal _ hαLo) (conformalQuantile_eq_coe_toReal _ hαHi)

/-- Explicit `Set.Icc` formula for standardized residuals (`0 < sigmahat x`, `[1 / (n + 1), 1)`).
-/
theorem splitIntersectionSet_stdResidual_eq_Icc_of_mem_Ico (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) {x : 𝒳} (hσ : 0 < sigmahat x) {αLo αHi : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    splitIntersectionSet (lowerStdResidualScore fhat sigmahat)
      (upperStdResidualScore fhat sigmahat) cal x αLo αHi =
      Set.Icc
        (fhat x - sigmahat x * (conformalQuantile αLo
          (fun i ↦ lowerStdResidualScore fhat sigmahat (cal i).1 (cal i).2)).toReal)
        (fhat x + sigmahat x * (conformalQuantile αHi
          (fun i ↦ upperStdResidualScore fhat sigmahat (cal i).1 (cal i).2)).toReal) :=
  splitIntersectionSet_stdResidual_eq_Icc fhat sigmahat cal hσ
    (conformalQuantile_eq_coe_toReal _ hαLo) (conformalQuantile_eq_coe_toReal _ hαHi)

/-- Explicit `Set.Icc` formula for truncated quantiles on `[1 / (n + 1), 1)`, with quantile
nonnegativity. -/
theorem splitIntersectionSet_truncQuantile_eq_Icc_of_mem_Ico (qhatLo qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo αHi : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    0 ≤ (conformalQuantile αLo (fun i ↦ lowerTruncQuantileScore qhatLo (cal i).1 (cal i).2)).toReal
      ∧
    0 ≤ (conformalQuantile αHi (fun i ↦ upperTruncQuantileScore qhatHi (cal i).1 (cal i).2)).toReal
      ∧
    splitIntersectionSet (lowerTruncQuantileScore qhatLo) (upperTruncQuantileScore qhatHi)
      cal x αLo αHi =
      Set.Icc
        (qhatLo x - (conformalQuantile αLo
          (fun i ↦ lowerTruncQuantileScore qhatLo (cal i).1 (cal i).2)).toReal)
        (qhatHi x + (conformalQuantile αHi
          (fun i ↦ upperTruncQuantileScore qhatHi (cal i).1 (cal i).2)).toReal) :=
  splitIntersectionSet_truncQuantile_eq_Icc qhatLo qhatHi cal x
    (conformalQuantile_eq_coe_toReal _ hαLo) (conformalQuantile_eq_coe_toReal _ hαHi)

/-- Explicit `Set.Icc` formula for signed quantiles on `[1 / (n + 1), 1)`. -/
theorem splitIntersectionSet_signedQuantile_eq_Icc_of_mem_Ico (qhatLo qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo αHi : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    splitIntersectionSet (lowerSignedQuantileScore qhatLo) (upperSignedQuantileScore qhatHi)
      cal x αLo αHi =
      Set.Icc
        (qhatLo x - (conformalQuantile αLo
          (fun i ↦ lowerSignedQuantileScore qhatLo (cal i).1 (cal i).2)).toReal)
        (qhatHi x + (conformalQuantile αHi
          (fun i ↦ upperSignedQuantileScore qhatHi (cal i).1 (cal i).2)).toReal) :=
  splitIntersectionSet_signedQuantile_eq_Icc qhatLo qhatHi cal x
    (conformalQuantile_eq_coe_toReal _ hαLo) (conformalQuantile_eq_coe_toReal _ hαHi)

end IntervalFormulas

section FixedScoreIntersection

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}
  (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)

include hZ hZ_meas

/-- Global finite-sample lower coverage bound for the residual intersection set. -/
theorem measureReal_mem_splitIntersectionSet_residual_ge {fhat : 𝒳 → ℝ} (hf : Measurable fhat)
    {αLo αHi : ℝ} (hαLo : 0 ≤ αLo) (hαHi : 0 ≤ αHi) :
    1 - (αLo + αHi) ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerResidualScore fhat) (upperResidualScore fhat)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} :=
  measureReal_mem_splitIntersectionSet_ge hZ hZ_meas
    (measurable_lowerResidualScore hf) (measurable_upperResidualScore hf) hαLo hαHi

/-- Global finite-sample upper coverage bound for the residual intersection set (a.s. distinct). -/
theorem measureReal_mem_splitIntersectionSet_residual_le_of_ae_injective {fhat : 𝒳 → ℝ}
    (hf : Measurable fhat)
    (hL_inj : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ lowerResidualScore fhat (Z ω i).1 (Z ω i).2))
    (hU_inj : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ upperResidualScore fhat (Z ω i).1 (Z ω i).2))
    {αLo αHi : ℝ} (hαLo : αLo ≤ 1 + 1 / ((n : ℝ) + 1)) (hαHi : αHi ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerResidualScore fhat) (upperResidualScore fhat)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) :=
  measureReal_mem_splitIntersectionSet_le_of_ae_injective hZ hZ_meas
    (measurable_lowerResidualScore hf) (measurable_upperResidualScore hf) hL_inj hU_inj hαLo hαHi

/-- Global finite-sample lower coverage bound for the standardized residual intersection set. -/
theorem measureReal_mem_splitIntersectionSet_stdResidual_ge {fhat sigmahat : 𝒳 → ℝ}
    (hf : Measurable fhat) (hσ : Measurable sigmahat) {αLo αHi : ℝ}
    (hαLo : 0 ≤ αLo) (hαHi : 0 ≤ αHi) :
    1 - (αLo + αHi) ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerStdResidualScore fhat sigmahat) (upperStdResidualScore fhat sigmahat)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} :=
  measureReal_mem_splitIntersectionSet_ge hZ hZ_meas
    (measurable_lowerStdResidualScore hf hσ) (measurable_upperStdResidualScore hf hσ) hαLo hαHi

/-- Global finite-sample upper coverage bound for standardized residuals (a.s. distinct). -/
theorem measureReal_mem_splitIntersectionSet_stdResidual_le_of_ae_injective
    {fhat sigmahat : 𝒳 → ℝ} (hf : Measurable fhat) (hσ : Measurable sigmahat)
    (hL_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ lowerStdResidualScore fhat sigmahat (Z ω i).1 (Z ω i).2))
    (hU_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ upperStdResidualScore fhat sigmahat (Z ω i).1 (Z ω i).2))
    {αLo αHi : ℝ} (hαLo : αLo ≤ 1 + 1 / ((n : ℝ) + 1)) (hαHi : αHi ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerStdResidualScore fhat sigmahat) (upperStdResidualScore fhat sigmahat)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) :=
  measureReal_mem_splitIntersectionSet_le_of_ae_injective hZ hZ_meas
    (measurable_lowerStdResidualScore hf hσ) (measurable_upperStdResidualScore hf hσ)
    hL_inj hU_inj hαLo hαHi

/-- Global finite-sample lower coverage bound for the truncated quantile intersection set. -/
theorem measureReal_mem_splitIntersectionSet_truncQuantile_ge {qhatLo qhatHi : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) (hhi : Measurable qhatHi) {αLo αHi : ℝ}
    (hαLo : 0 ≤ αLo) (hαHi : 0 ≤ αHi) :
    1 - (αLo + αHi) ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerTruncQuantileScore qhatLo) (upperTruncQuantileScore qhatHi)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} :=
  measureReal_mem_splitIntersectionSet_ge hZ hZ_meas
    (measurable_lowerTruncQuantileScore hlo) (measurable_upperTruncQuantileScore hhi) hαLo hαHi

/-- Global finite-sample upper coverage bound for truncated quantiles (a.s. distinct). -/
theorem measureReal_mem_splitIntersectionSet_truncQuantile_le_of_ae_injective
    {qhatLo qhatHi : 𝒳 → ℝ} (hlo : Measurable qhatLo) (hhi : Measurable qhatHi)
    (hL_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ lowerTruncQuantileScore qhatLo (Z ω i).1 (Z ω i).2))
    (hU_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ upperTruncQuantileScore qhatHi (Z ω i).1 (Z ω i).2))
    {αLo αHi : ℝ} (hαLo : αLo ≤ 1 + 1 / ((n : ℝ) + 1)) (hαHi : αHi ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerTruncQuantileScore qhatLo) (upperTruncQuantileScore qhatHi)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) :=
  measureReal_mem_splitIntersectionSet_le_of_ae_injective hZ hZ_meas
    (measurable_lowerTruncQuantileScore hlo) (measurable_upperTruncQuantileScore hhi)
    hL_inj hU_inj hαLo hαHi

/-- Global finite-sample lower coverage bound for the signed quantile intersection set. -/
theorem measureReal_mem_splitIntersectionSet_signedQuantile_ge {qhatLo qhatHi : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) (hhi : Measurable qhatHi) {αLo αHi : ℝ}
    (hαLo : 0 ≤ αLo) (hαHi : 0 ≤ αHi) :
    1 - (αLo + αHi) ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerSignedQuantileScore qhatLo) (upperSignedQuantileScore qhatHi)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} :=
  measureReal_mem_splitIntersectionSet_ge hZ hZ_meas
    (measurable_lowerSignedQuantileScore hlo) (measurable_upperSignedQuantileScore hhi) hαLo hαHi

/-- Global finite-sample upper coverage bound for signed quantiles (a.s. distinct). -/
theorem measureReal_mem_splitIntersectionSet_signedQuantile_le_of_ae_injective
    {qhatLo qhatHi : 𝒳 → ℝ} (hlo : Measurable qhatLo) (hhi : Measurable qhatHi)
    (hL_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ lowerSignedQuantileScore qhatLo (Z ω i).1 (Z ω i).2))
    (hU_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ upperSignedQuantileScore qhatHi (Z ω i).1 (Z ω i).2))
    {αLo αHi : ℝ} (hαLo : αLo ≤ 1 + 1 / ((n : ℝ) + 1)) (hαHi : αHi ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerSignedQuantileScore qhatLo) (upperSignedQuantileScore qhatHi)
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) :=
  measureReal_mem_splitIntersectionSet_le_of_ae_injective hZ hZ_meas
    (measurable_lowerSignedQuantileScore hlo) (measurable_upperSignedQuantileScore hhi)
    hL_inj hU_inj hαLo hαHi

end FixedScoreIntersection

section RandomScoreIntersection

variable {Θ Ω 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}
  (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)

include hZ hZ_meas

/-- Random-training-fold global coverage lower bound for the residual intersection set. -/
theorem measureReal_prod_mem_splitIntersectionSet_residual_ge {fhat : Θ → 𝒳 → ℝ}
    (hf : Measurable (Function.uncurry fhat)) {αLo αHi : ℝ} (hαLo : 0 ≤ αLo) (hαHi : 0 ≤ αHi) :
    1 - (αLo + αHi) ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerResidualScore (fhat p.1)) (upperResidualScore (fhat p.1))
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo αHi} :=
  measureReal_prod_mem_splitIntersectionSet_ge (μ := μ)
    (sL := fun θ ↦ lowerResidualScore (fhat θ)) (sU := fun θ ↦ upperResidualScore (fhat θ))
    hZ hZ_meas (measurable_prod_lowerResidual hf) (measurable_prod_upperResidual hf) hαLo hαHi

/-- Random-training-fold global coverage upper bound for residuals (a.s. distinct). -/
theorem measureReal_prod_mem_splitIntersectionSet_residual_le_of_ae_injective
    {fhat : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry fhat))
    (hL_inj : ∀ᵐ p ∂(μ.prod P),
      Function.Injective (fun i ↦ lowerResidualScore (fhat p.1) (Z p.2 i).1 (Z p.2 i).2))
    (hU_inj : ∀ᵐ p ∂(μ.prod P),
      Function.Injective (fun i ↦ upperResidualScore (fhat p.1) (Z p.2 i).1 (Z p.2 i).2))
    {αLo αHi : ℝ} (hαLo : αLo ≤ 1 + 1 / ((n : ℝ) + 1)) (hαHi : αHi ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerResidualScore (fhat p.1)) (upperResidualScore (fhat p.1))
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo αHi} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) :=
  measureReal_prod_mem_splitIntersectionSet_le_of_ae_injective (μ := μ)
    (sL := fun θ ↦ lowerResidualScore (fhat θ)) (sU := fun θ ↦ upperResidualScore (fhat θ))
    hZ hZ_meas (measurable_prod_lowerResidual hf) (measurable_prod_upperResidual hf)
    hL_inj hU_inj hαLo hαHi

/-- Random-training-fold global coverage lower bound for standardized residuals. -/
theorem measureReal_prod_mem_splitIntersectionSet_stdResidual_ge {fhat sigmahat : Θ → 𝒳 → ℝ}
    (hf : Measurable (Function.uncurry fhat)) (hσ : Measurable (Function.uncurry sigmahat))
    {αLo αHi : ℝ} (hαLo : 0 ≤ αLo) (hαHi : 0 ≤ αHi) :
    1 - (αLo + αHi) ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerStdResidualScore (fhat p.1) (sigmahat p.1))
      (upperStdResidualScore (fhat p.1) (sigmahat p.1))
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo αHi} :=
  measureReal_prod_mem_splitIntersectionSet_ge (μ := μ)
    (sL := fun θ ↦ lowerStdResidualScore (fhat θ) (sigmahat θ))
    (sU := fun θ ↦ upperStdResidualScore (fhat θ) (sigmahat θ)) hZ hZ_meas
    (measurable_prod_lowerStdResidual hf hσ) (measurable_prod_upperStdResidual hf hσ) hαLo hαHi

/-- Random-training-fold global coverage upper bound for standardized residuals (a.s. distinct). -/
theorem measureReal_prod_mem_splitIntersectionSet_stdResidual_le_of_ae_injective
    {fhat sigmahat : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry fhat))
    (hσ : Measurable (Function.uncurry sigmahat))
    (hL_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective
      (fun i ↦ lowerStdResidualScore (fhat p.1) (sigmahat p.1) (Z p.2 i).1 (Z p.2 i).2))
    (hU_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective
      (fun i ↦ upperStdResidualScore (fhat p.1) (sigmahat p.1) (Z p.2 i).1 (Z p.2 i).2))
    {αLo αHi : ℝ} (hαLo : αLo ≤ 1 + 1 / ((n : ℝ) + 1)) (hαHi : αHi ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerStdResidualScore (fhat p.1) (sigmahat p.1))
      (upperStdResidualScore (fhat p.1) (sigmahat p.1))
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo αHi} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) :=
  measureReal_prod_mem_splitIntersectionSet_le_of_ae_injective (μ := μ)
    (sL := fun θ ↦ lowerStdResidualScore (fhat θ) (sigmahat θ))
    (sU := fun θ ↦ upperStdResidualScore (fhat θ) (sigmahat θ)) hZ hZ_meas
    (measurable_prod_lowerStdResidual hf hσ) (measurable_prod_upperStdResidual hf hσ)
    hL_inj hU_inj hαLo hαHi

/-- Random-training-fold global coverage lower bound for truncated quantiles. -/
theorem measureReal_prod_mem_splitIntersectionSet_truncQuantile_ge {qhatLo qhatHi : Θ → 𝒳 → ℝ}
    (hlo : Measurable (Function.uncurry qhatLo)) (hhi : Measurable (Function.uncurry qhatHi))
    {αLo αHi : ℝ} (hαLo : 0 ≤ αLo) (hαHi : 0 ≤ αHi) :
    1 - (αLo + αHi) ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerTruncQuantileScore (qhatLo p.1)) (upperTruncQuantileScore (qhatHi p.1))
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo αHi} :=
  measureReal_prod_mem_splitIntersectionSet_ge (μ := μ)
    (sL := fun θ ↦ lowerTruncQuantileScore (qhatLo θ))
    (sU := fun θ ↦ upperTruncQuantileScore (qhatHi θ)) hZ hZ_meas
    (measurable_prod_lowerTruncQuantile hlo) (measurable_prod_upperTruncQuantile hhi) hαLo hαHi

/-- Random-training-fold global coverage upper bound for truncated quantiles (a.s. distinct). -/
theorem measureReal_prod_mem_splitIntersectionSet_truncQuantile_le_of_ae_injective
    {qhatLo qhatHi : Θ → 𝒳 → ℝ} (hlo : Measurable (Function.uncurry qhatLo))
    (hhi : Measurable (Function.uncurry qhatHi))
    (hL_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective
      (fun i ↦ lowerTruncQuantileScore (qhatLo p.1) (Z p.2 i).1 (Z p.2 i).2))
    (hU_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective
      (fun i ↦ upperTruncQuantileScore (qhatHi p.1) (Z p.2 i).1 (Z p.2 i).2))
    {αLo αHi : ℝ} (hαLo : αLo ≤ 1 + 1 / ((n : ℝ) + 1)) (hαHi : αHi ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerTruncQuantileScore (qhatLo p.1)) (upperTruncQuantileScore (qhatHi p.1))
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo αHi} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) :=
  measureReal_prod_mem_splitIntersectionSet_le_of_ae_injective (μ := μ)
    (sL := fun θ ↦ lowerTruncQuantileScore (qhatLo θ))
    (sU := fun θ ↦ upperTruncQuantileScore (qhatHi θ)) hZ hZ_meas
    (measurable_prod_lowerTruncQuantile hlo) (measurable_prod_upperTruncQuantile hhi)
    hL_inj hU_inj hαLo hαHi

/-- Random-training-fold global coverage lower bound for signed quantiles. -/
theorem measureReal_prod_mem_splitIntersectionSet_signedQuantile_ge {qhatLo qhatHi : Θ → 𝒳 → ℝ}
    (hlo : Measurable (Function.uncurry qhatLo)) (hhi : Measurable (Function.uncurry qhatHi))
    {αLo αHi : ℝ} (hαLo : 0 ≤ αLo) (hαHi : 0 ≤ αHi) :
    1 - (αLo + αHi) ≤ (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerSignedQuantileScore (qhatLo p.1)) (upperSignedQuantileScore (qhatHi p.1))
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo αHi} :=
  measureReal_prod_mem_splitIntersectionSet_ge (μ := μ)
    (sL := fun θ ↦ lowerSignedQuantileScore (qhatLo θ))
    (sU := fun θ ↦ upperSignedQuantileScore (qhatHi θ)) hZ hZ_meas
    (measurable_prod_lowerSignedQuantile hlo) (measurable_prod_upperSignedQuantile hhi) hαLo hαHi

/-- Random-training-fold global coverage upper bound for signed quantiles (a.s. distinct). -/
theorem measureReal_prod_mem_splitIntersectionSet_signedQuantile_le_of_ae_injective
    {qhatLo qhatHi : Θ → 𝒳 → ℝ} (hlo : Measurable (Function.uncurry qhatLo))
    (hhi : Measurable (Function.uncurry qhatHi))
    (hL_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective
      (fun i ↦ lowerSignedQuantileScore (qhatLo p.1) (Z p.2 i).1 (Z p.2 i).2))
    (hU_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective
      (fun i ↦ upperSignedQuantileScore (qhatHi p.1) (Z p.2 i).1 (Z p.2 i).2))
    {αLo αHi : ℝ} (hαLo : αLo ≤ 1 + 1 / ((n : ℝ) + 1)) (hαHi : αHi ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p | (Z p.2 (Fin.last n)).2 ∈ splitIntersectionSet
      (lowerSignedQuantileScore (qhatLo p.1)) (upperSignedQuantileScore (qhatHi p.1))
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo αHi} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) :=
  measureReal_prod_mem_splitIntersectionSet_le_of_ae_injective (μ := μ)
    (sL := fun θ ↦ lowerSignedQuantileScore (qhatLo θ))
    (sU := fun θ ↦ upperSignedQuantileScore (qhatHi θ)) hZ hZ_meas
    (measurable_prod_lowerSignedQuantile hlo) (measurable_prod_upperSignedQuantile hhi)
    hL_inj hU_inj hαLo hαHi

end RandomScoreIntersection

section ExplicitIntervalCoverage

private lemma nonneg_of_mem_Ico_inv_succ {n : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) : 0 ≤ α :=
  le_trans (by positivity) hα.1

private lemma le_one_add_inv_succ_of_mem_Ico {n : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) : α ≤ 1 + 1 / ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith [hα.2]

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}
  (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)

include hZ hZ_meas

/-- Explicit `Set.Icc` global coverage lower bound for residuals on `[1 / (n + 1), 1)`. -/
theorem measureReal_mem_Icc_residual_ge {fhat : 𝒳 → ℝ} (hf : Measurable fhat) {αLo αHi : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    1 - (αLo + αHi) ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ Set.Icc
      (fhat (Z ω (Fin.last n)).1 - (conformalQuantile αLo
        (fun i ↦ lowerResidualScore fhat (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)
      (fhat (Z ω (Fin.last n)).1 + (conformalQuantile αHi
        (fun i ↦ upperResidualScore fhat (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)} := by
  simpa only [← splitIntersectionSet_residual_eq_Icc_of_mem_Ico fhat _ _ hαLo hαHi] using
    measureReal_mem_splitIntersectionSet_residual_ge hZ hZ_meas hf
      (nonneg_of_mem_Ico_inv_succ hαLo) (nonneg_of_mem_Ico_inv_succ hαHi)

/-- Explicit `Set.Icc` global coverage upper bound for residuals (a.s. distinct). -/
theorem measureReal_mem_Icc_residual_le_of_ae_injective {fhat : 𝒳 → ℝ} (hf : Measurable fhat)
    (hL_inj : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ lowerResidualScore fhat (Z ω i).1 (Z ω i).2))
    (hU_inj : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ upperResidualScore fhat (Z ω i).1 (Z ω i).2))
    {αLo αHi : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ Set.Icc
      (fhat (Z ω (Fin.last n)).1 - (conformalQuantile αLo
        (fun i ↦ lowerResidualScore fhat (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)
      (fhat (Z ω (Fin.last n)).1 + (conformalQuantile αHi
        (fun i ↦ upperResidualScore fhat (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) := by
  simpa only [← splitIntersectionSet_residual_eq_Icc_of_mem_Ico fhat _ _ hαLo hαHi] using
    measureReal_mem_splitIntersectionSet_residual_le_of_ae_injective hZ hZ_meas hf
      hL_inj hU_inj (le_one_add_inv_succ_of_mem_Ico hαLo) (le_one_add_inv_succ_of_mem_Ico hαHi)

/-- Explicit `Set.Icc` global coverage lower bound for standardized residuals (`0 < sigmahat`). -/
theorem measureReal_mem_Icc_stdResidual_ge {fhat sigmahat : 𝒳 → ℝ} (hf : Measurable fhat)
    (hσ : Measurable sigmahat) (hσ_pos : ∀ x, 0 < sigmahat x) {αLo αHi : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    1 - (αLo + αHi) ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ Set.Icc
      (fhat (Z ω (Fin.last n)).1 - sigmahat (Z ω (Fin.last n)).1 * (conformalQuantile αLo
        (fun i ↦ lowerStdResidualScore fhat sigmahat
          (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)
      (fhat (Z ω (Fin.last n)).1 + sigmahat (Z ω (Fin.last n)).1 * (conformalQuantile αHi
        (fun i ↦ upperStdResidualScore fhat sigmahat
          (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)} := by
  simpa only [← splitIntersectionSet_stdResidual_eq_Icc_of_mem_Ico fhat sigmahat _
      (hσ_pos _) hαLo hαHi] using
    measureReal_mem_splitIntersectionSet_stdResidual_ge hZ hZ_meas hf hσ
      (nonneg_of_mem_Ico_inv_succ hαLo) (nonneg_of_mem_Ico_inv_succ hαHi)

/-- Explicit `Set.Icc` global coverage upper bound for standardized residuals (a.s. distinct). -/
theorem measureReal_mem_Icc_stdResidual_le_of_ae_injective {fhat sigmahat : 𝒳 → ℝ}
    (hf : Measurable fhat) (hσ : Measurable sigmahat) (hσ_pos : ∀ x, 0 < sigmahat x)
    (hL_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ lowerStdResidualScore fhat sigmahat (Z ω i).1 (Z ω i).2))
    (hU_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ upperStdResidualScore fhat sigmahat (Z ω i).1 (Z ω i).2))
    {αLo αHi : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ Set.Icc
      (fhat (Z ω (Fin.last n)).1 - sigmahat (Z ω (Fin.last n)).1 * (conformalQuantile αLo
        (fun i ↦ lowerStdResidualScore fhat sigmahat
          (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)
      (fhat (Z ω (Fin.last n)).1 + sigmahat (Z ω (Fin.last n)).1 * (conformalQuantile αHi
        (fun i ↦ upperStdResidualScore fhat sigmahat
          (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) := by
  simpa only [← splitIntersectionSet_stdResidual_eq_Icc_of_mem_Ico fhat sigmahat _
      (hσ_pos _) hαLo hαHi] using
    measureReal_mem_splitIntersectionSet_stdResidual_le_of_ae_injective hZ hZ_meas hf hσ
      hL_inj hU_inj (le_one_add_inv_succ_of_mem_Ico hαLo) (le_one_add_inv_succ_of_mem_Ico hαHi)

/-- Explicit `Set.Icc` global coverage lower bound for truncated quantiles on `[1 / (n + 1), 1)`.
-/
theorem measureReal_mem_Icc_truncQuantile_ge {qhatLo qhatHi : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) (hhi : Measurable qhatHi) {αLo αHi : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    1 - (αLo + αHi) ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ Set.Icc
      (qhatLo (Z ω (Fin.last n)).1 - (conformalQuantile αLo
        (fun i ↦ lowerTruncQuantileScore qhatLo (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)
      (qhatHi (Z ω (Fin.last n)).1 + (conformalQuantile αHi (fun i ↦
        upperTruncQuantileScore qhatHi (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)} := by
  simpa only [← (splitIntersectionSet_truncQuantile_eq_Icc_of_mem_Ico
      qhatLo qhatHi _ _ hαLo hαHi).2.2] using
    measureReal_mem_splitIntersectionSet_truncQuantile_ge hZ hZ_meas hlo hhi
      (nonneg_of_mem_Ico_inv_succ hαLo) (nonneg_of_mem_Ico_inv_succ hαHi)

/-- Explicit `Set.Icc` global coverage upper bound for truncated quantiles (a.s. distinct). -/
theorem measureReal_mem_Icc_truncQuantile_le_of_ae_injective {qhatLo qhatHi : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) (hhi : Measurable qhatHi)
    (hL_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ lowerTruncQuantileScore qhatLo (Z ω i).1 (Z ω i).2))
    (hU_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ upperTruncQuantileScore qhatHi (Z ω i).1 (Z ω i).2))
    {αLo αHi : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ Set.Icc
      (qhatLo (Z ω (Fin.last n)).1 - (conformalQuantile αLo
        (fun i ↦ lowerTruncQuantileScore qhatLo (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)
      (qhatHi (Z ω (Fin.last n)).1 + (conformalQuantile αHi (fun i ↦
        upperTruncQuantileScore qhatHi (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) := by
  simpa only [← (splitIntersectionSet_truncQuantile_eq_Icc_of_mem_Ico
      qhatLo qhatHi _ _ hαLo hαHi).2.2] using
    measureReal_mem_splitIntersectionSet_truncQuantile_le_of_ae_injective hZ hZ_meas hlo hhi
      hL_inj hU_inj (le_one_add_inv_succ_of_mem_Ico hαLo) (le_one_add_inv_succ_of_mem_Ico hαHi)

/-- Explicit `Set.Icc` global coverage lower bound for signed quantiles on `[1 / (n + 1), 1)`. -/
theorem measureReal_mem_Icc_signedQuantile_ge {qhatLo qhatHi : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) (hhi : Measurable qhatHi) {αLo αHi : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    1 - (αLo + αHi) ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ Set.Icc
      (qhatLo (Z ω (Fin.last n)).1 - (conformalQuantile αLo
        (fun i ↦ lowerSignedQuantileScore qhatLo (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)
      (qhatHi (Z ω (Fin.last n)).1 + (conformalQuantile αHi (fun i ↦
        upperSignedQuantileScore qhatHi (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)} := by
  simpa only [← splitIntersectionSet_signedQuantile_eq_Icc_of_mem_Ico
      qhatLo qhatHi _ _ hαLo hαHi] using
    measureReal_mem_splitIntersectionSet_signedQuantile_ge hZ hZ_meas hlo hhi
      (nonneg_of_mem_Ico_inv_succ hαLo) (nonneg_of_mem_Ico_inv_succ hαHi)

/-- Explicit `Set.Icc` global coverage upper bound for signed quantiles (a.s. distinct). -/
theorem measureReal_mem_Icc_signedQuantile_le_of_ae_injective {qhatLo qhatHi : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) (hhi : Measurable qhatHi)
    (hL_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ lowerSignedQuantileScore qhatLo (Z ω i).1 (Z ω i).2))
    (hU_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ upperSignedQuantileScore qhatHi (Z ω i).1 (Z ω i).2))
    {αLo αHi : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    P.real {ω | (Z ω (Fin.last n)).2 ∈ Set.Icc
      (qhatLo (Z ω (Fin.last n)).1 - (conformalQuantile αLo
        (fun i ↦ lowerSignedQuantileScore qhatLo (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)
      (qhatHi (Z ω (Fin.last n)).1 + (conformalQuantile αHi (fun i ↦
        upperSignedQuantileScore qhatHi (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal)} ≤
      1 - max αLo αHi + 1 / ((n : ℝ) + 1) := by
  simpa only [← splitIntersectionSet_signedQuantile_eq_Icc_of_mem_Ico
      qhatLo qhatHi _ _ hαLo hαHi] using
    measureReal_mem_splitIntersectionSet_signedQuantile_le_of_ae_injective hZ hZ_meas hlo hhi
      hL_inj hU_inj (le_one_add_inv_succ_of_mem_Ico hαLo) (le_one_add_inv_succ_of_mem_Ico hαHi)

end ExplicitIntervalCoverage

end ScoreFamilyIntersection

/-! ### 5. Truncated vs. signed quantile tie-overcoverage mechanism -/

section TieOvercoverage

/-- Whenever `α < 1` and `y ≤ qhatHi x`, `y` belongs to the upper truncated-quantile conformal
prediction set regardless of the calibration sample (truncation at `0` prevents the upper endpoint
from dropping below `qhatHi x`). -/
theorem mem_splitConformalSet_upperTruncQuantileScore_of_le {𝒳 : Type*} (qhatHi : 𝒳 → ℝ)
    {n : ℕ} (cal : Fin n → 𝒳 × ℝ) {x : 𝒳} {y α : ℝ} (hα : α < 1) (hy : y ≤ qhatHi x) :
    y ∈ splitConformalSet (upperTruncQuantileScore qhatHi) cal x α := by
  rw [mem_splitConformalSet_iff, upperTruncQuantileScore_apply, max_eq_right (sub_nonpos.mpr hy)]
  exact conformalQuantile_upperTruncQuantileScore_nonneg qhatHi cal hα

/-- Symmetric lower-tail truncation guard: whenever `α < 1` and `qhatLo x ≤ y`, `y` belongs to
the lower truncated-quantile conformal prediction set regardless of the calibration sample. -/
theorem mem_splitConformalSet_lowerTruncQuantileScore_of_le {𝒳 : Type*} (qhatLo : 𝒳 → ℝ)
    {n : ℕ} (cal : Fin n → 𝒳 × ℝ) {x : 𝒳} {y α : ℝ} (hα : α < 1) (hy : qhatLo x ≤ y) :
    y ∈ splitConformalSet (lowerTruncQuantileScore qhatLo) cal x α := by
  rw [mem_splitConformalSet_iff, lowerTruncQuantileScore_apply, max_eq_right (sub_nonpos.mpr hy)]
  exact conformalQuantile_lowerTruncQuantileScore_nonneg qhatLo cal hα

private lemma ae_mem_unitCube (ι : Type*) [Fintype ι] :
    ∀ᵐ ω ∂unitCubeMeasure ι, ∀ i : ι, ω i ∈ Set.Icc (0 : ℝ) 1 := by
  have hcube : (unitCubeMeasure ι) (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [unitCubeMeasure_univ_pi]; simp [Real.volume_Icc]
  have hcompl : (unitCubeMeasure ι) (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) (measure_ne_top _ _),
      hcube, measure_univ, tsub_self]
  filter_upwards [mem_ae_iff.mpr hcompl] with ω hω i using hω i (Set.mem_univ i)

private lemma ae_injective_unitCube (ι : Type*) [Fintype ι] :
    ∀ᵐ ω ∂unitCubeMeasure ι, Function.Injective ω := by
  have h_ac : Measure.map (id : (ι → ℝ) → ι → ℝ) (unitCubeMeasure ι) ≪ volume := by
    rw [Measure.map_id]; exact unitCubeMeasure_absolutelyContinuous_volume ι
  exact ae_injective_of_map_absolutelyContinuous measurable_id.aemeasurable h_ac

/-- Concrete separation on `unitCubeMeasure (Fin 3)` (`n = 2`, `α = 1 / 2`) between truncated
and signed upper quantile scores: with `Z ω i = (ω i, ω i)` and `qhatHi _ = 1`, truncation at `0`
forces tied scores and exact coverage `1 > 5 / 6 = 1 - α + 1 / (n + 1)`, whereas
`upperSignedQuantileScore qhatHi` satisfies almost-sure score distinctness and coverage in
`[1 / 2, 5 / 6]`. -/
theorem exists_truncQuantile_ties_overcoverage_vs_signed :
    ∃ (Z : (Fin 3 → ℝ) → Fin 3 → ℝ × ℝ) (qhatHi : ℝ → ℝ),
      IsExchangeable Z (unitCubeMeasure (Fin 3)) ∧ Measurable Z ∧ Measurable qhatHi ∧
      (∀ᵐ ω ∂unitCubeMeasure (Fin 3), ¬ Function.Injective
        (fun i ↦ upperTruncQuantileScore qhatHi (Z ω i).1 (Z ω i).2)) ∧
      (unitCubeMeasure (Fin 3)).real {ω | (Z ω (Fin.last 2)).2 ∈ splitConformalSet
        (upperTruncQuantileScore qhatHi) (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).1 (1 / 2)} =
        1 ∧
      (5 / 6 : ℝ) < (unitCubeMeasure (Fin 3)).real {ω | (Z ω (Fin.last 2)).2 ∈ splitConformalSet
        (upperTruncQuantileScore qhatHi) (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).1 (1 / 2)} ∧
      (∀ᵐ ω ∂unitCubeMeasure (Fin 3), Function.Injective
        (fun i ↦ upperSignedQuantileScore qhatHi (Z ω i).1 (Z ω i).2)) ∧
      (1 / 2 : ℝ) ≤ (unitCubeMeasure (Fin 3)).real {ω | (Z ω (Fin.last 2)).2 ∈ splitConformalSet
        (upperSignedQuantileScore qhatHi) (fun i ↦ Z ω i.castSucc)
        (Z ω (Fin.last 2)).1 (1 / 2)} ∧
      (unitCubeMeasure (Fin 3)).real {ω | (Z ω (Fin.last 2)).2 ∈ splitConformalSet
        (upperSignedQuantileScore qhatHi) (fun i ↦ Z ω i.castSucc)
        (Z ω (Fin.last 2)).1 (1 / 2)} ≤ (5 / 6 : ℝ) := by
  let f : ℝ → ℝ × ℝ := fun t ↦ (t, t); let Z : (Fin 3 → ℝ) → Fin 3 → ℝ × ℝ := fun ω i ↦ f (ω i)
  let qhatHi : ℝ → ℝ := fun _ ↦ 1; have hf : Measurable f := by fun_prop
  have hZ : IsExchangeable Z (unitCubeMeasure (Fin 3)) :=
    (isExchangeable_id_unitCubeMeasure (Fin 3)).comp_post measurable_id.aemeasurable hf
  have hZ_meas : Measurable Z := Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have hq_meas : Measurable qhatHi := measurable_const
  have h_not_inj : ∀ᵐ ω ∂unitCubeMeasure (Fin 3), ¬ Function.Injective
      (fun i ↦ upperTruncQuantileScore qhatHi (Z ω i).1 (Z ω i).2) := by
    filter_upwards [ae_mem_unitCube (Fin 3)] with ω hω hinj
    have h0 : upperTruncQuantileScore qhatHi (Z ω 0).1 (Z ω 0).2 = 0 := by
      simp [upperTruncQuantileScore_apply, Z, f, qhatHi, (hω 0).2]
    have h1 : upperTruncQuantileScore qhatHi (Z ω 1).1 (Z ω 1).2 = 0 := by
      simp [upperTruncQuantileScore_apply, Z, f, qhatHi, (hω 1).2]
    exact absurd (hinj (h0.trans h1.symm)) (by decide)
  have h_trunc_ae : ∀ᵐ ω ∂unitCubeMeasure (Fin 3), (Z ω (Fin.last 2)).2 ∈ splitConformalSet
      (upperTruncQuantileScore qhatHi) (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).1 (1 / 2) := by
    filter_upwards [ae_mem_unitCube (Fin 3)] with ω hω using
      mem_splitConformalSet_upperTruncQuantileScore_of_le qhatHi _ (by norm_num) (hω (Fin.last 2)).2
  have h_trunc_eq : {ω | (Z ω (Fin.last 2)).2 ∈ splitConformalSet
      (upperTruncQuantileScore qhatHi) (fun i ↦ Z ω i.castSucc)
      (Z ω (Fin.last 2)).1 (1 / 2)} =ᵐ[unitCubeMeasure (Fin 3)] Set.univ := by
    filter_upwards [h_trunc_ae] with ω hω; exact ⟨fun _ ↦ Set.mem_univ ω, fun _ ↦ hω⟩
  have h_trunc_one : (unitCubeMeasure (Fin 3)).real {ω | (Z ω (Fin.last 2)).2 ∈ splitConformalSet
      (upperTruncQuantileScore qhatHi) (fun i ↦ Z ω i.castSucc)
      (Z ω (Fin.last 2)).1 (1 / 2)} = 1 := by rw [measureReal_congr h_trunc_eq, probReal_univ]
  have h_sgn_inj : ∀ᵐ ω ∂unitCubeMeasure (Fin 3), Function.Injective
      (fun i ↦ upperSignedQuantileScore qhatHi (Z ω i).1 (Z ω i).2) := by
    filter_upwards [ae_injective_unitCube (Fin 3)] with ω hω i j hij
    simp only [upperSignedQuantileScore_apply, Z, f, qhatHi] at hij; exact hω (by linarith)
  have h_sgn_ge := measureReal_mem_splitConformalSet_upperSignedQuantile_ge hZ
    hZ_meas.aemeasurable hq_meas (α := 1 / 2) (by norm_num)
  have h_sgn_le := measureReal_mem_splitConformalSet_upperSignedQuantile_le_of_ae_injective hZ
    hZ_meas.aemeasurable hq_meas h_sgn_inj (α := 1 / 2) (by norm_num)
  refine ⟨Z, qhatHi, hZ, hZ_meas, hq_meas, h_not_inj, h_trunc_one, ?_, h_sgn_inj, ?_, ?_⟩
  · rw [h_trunc_one]; norm_num
  · norm_num at h_sgn_ge; exact h_sgn_ge
  · norm_num at h_sgn_le; exact h_sgn_le
end TieOvercoverage

/-! ### 6. Asymmetric intended-domain non-vacuity witness -/
section AsymmetricWitness

/-- Intended-domain non-vacuity witness for asymmetric global intersection coverage on
`unitCubeMeasure (Fin 4)` (`n = 3`, `αLo = 1 / 3`, `αHi = 1 / 4`): all hypotheses of the
signed-quantile intersection coverage bounds are jointly inhabited, each realized interval is
order-connected in `[1 / 4, 1)`, and coverage lies in `[5 / 12, 11 / 12]`. -/
theorem exists_asymmetric_splitIntersectionSet_witness :
    ∃ (Z : (Fin 4 → ℝ) → Fin 4 → ℝ × ℝ) (qhatLo qhatHi : ℝ → ℝ),
      IsExchangeable Z (unitCubeMeasure (Fin 4)) ∧ Measurable Z ∧
      Measurable qhatLo ∧ Measurable qhatHi ∧
      (1 / 3 : ℝ) ∈ Set.Ico (1 / ((3 : ℝ) + 1)) 1 ∧
      (1 / 4 : ℝ) ∈ Set.Ico (1 / ((3 : ℝ) + 1)) 1 ∧
      (∀ᵐ ω ∂unitCubeMeasure (Fin 4), Function.Injective
        (fun i ↦ lowerSignedQuantileScore qhatLo (Z ω i).1 (Z ω i).2)) ∧
      (∀ᵐ ω ∂unitCubeMeasure (Fin 4), Function.Injective
        (fun i ↦ upperSignedQuantileScore qhatHi (Z ω i).1 (Z ω i).2)) ∧
      (∀ ω, (splitIntersectionSet (lowerSignedQuantileScore qhatLo)
        (upperSignedQuantileScore qhatHi) (fun i ↦ Z ω i.castSucc)
        (Z ω (Fin.last 3)).1 (1 / 3) (1 / 4)).OrdConnected) ∧
      (5 / 12 : ℝ) ≤ (unitCubeMeasure (Fin 4)).real {ω | (Z ω (Fin.last 3)).2 ∈
        splitIntersectionSet (lowerSignedQuantileScore qhatLo) (upperSignedQuantileScore qhatHi)
          (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last 3)).1 (1 / 3) (1 / 4)} ∧
      (unitCubeMeasure (Fin 4)).real {ω | (Z ω (Fin.last 3)).2 ∈ splitIntersectionSet
        (lowerSignedQuantileScore qhatLo) (upperSignedQuantileScore qhatHi)
        (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last 3)).1 (1 / 3) (1 / 4)} ≤ (11 / 12 : ℝ) := by
  let f : ℝ → ℝ × ℝ := fun t ↦ (t, 2 * t); let Z : (Fin 4 → ℝ) → Fin 4 → ℝ × ℝ := fun ω i ↦ f (ω i)
  let qhatLo : ℝ → ℝ := fun x ↦ x / 2; let qhatHi : ℝ → ℝ := fun x ↦ x + 1
  have hf : Measurable f := by fun_prop
  have hZ : IsExchangeable Z (unitCubeMeasure (Fin 4)) :=
    (isExchangeable_id_unitCubeMeasure (Fin 4)).comp_post measurable_id.aemeasurable hf
  have hZ_meas : Measurable Z := Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have hlo_meas : Measurable qhatLo := by fun_prop
  have hhi_meas : Measurable qhatHi := by fun_prop
  have hL_inj : ∀ᵐ ω ∂unitCubeMeasure (Fin 4), Function.Injective
      (fun i ↦ lowerSignedQuantileScore qhatLo (Z ω i).1 (Z ω i).2) := by
    filter_upwards [ae_injective_unitCube (Fin 4)] with ω hω i j hij
    simp only [lowerSignedQuantileScore_apply, Z, f, qhatLo] at hij; exact hω (by linarith)
  have hU_inj : ∀ᵐ ω ∂unitCubeMeasure (Fin 4), Function.Injective
      (fun i ↦ upperSignedQuantileScore qhatHi (Z ω i).1 (Z ω i).2) := by
    filter_upwards [ae_injective_unitCube (Fin 4)] with ω hω i j hij
    simp only [upperSignedQuantileScore_apply, Z, f, qhatHi] at hij; exact hω (by linarith)
  have hge := measureReal_mem_splitIntersectionSet_signedQuantile_ge hZ hZ_meas.aemeasurable
    hlo_meas hhi_meas (αLo := 1 / 3) (αHi := 1 / 4) (by norm_num) (by norm_num)
  have hle := measureReal_mem_splitIntersectionSet_signedQuantile_le_of_ae_injective hZ
    hZ_meas.aemeasurable hlo_meas hhi_meas hL_inj hU_inj (αLo := 1 / 3) (αHi := 1 / 4)
    (by norm_num) (by norm_num)
  refine ⟨Z, qhatLo, qhatHi, hZ, hZ_meas, hlo_meas, hhi_meas,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hL_inj, hU_inj,
    fun ω ↦ ordConnected_splitIntersectionSet_signedQuantile qhatLo qhatHi _ _ _ _, ?_, ?_⟩
  · norm_num at hge; exact hge
  · norm_num at hle; exact hle
end AsymmetricWitness

end Papers.arxiv_2606_18199
