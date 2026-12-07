module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Zhimei Ren, "Confidence on the
   Focal: Conformal Prediction with Selection-Conditional Coverage", arXiv:2403.03868 (v3),
   https://arxiv.org/abs/2403.03868. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2403_03868.SelectiveCoverage

import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Asymptotic Equivalence of FCR and Selection-Conditional Coverage

Formalization of Appendix E.1, **Lemma 1** (`\label{lem:scc_fcr}`, `appendix.tex:2338-2466`,
cited at `setup.tex:213`) of Jin and Ren, *Confidence on the Focal: Conformal Prediction with
Selection-Conditional Coverage* (`arXiv:2403.03868v3`), under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2403_03868.IsTestPermEquivariant`: test-permutation equivariance.
- `Papers.arxiv_2403_03868.thresholdSelectionSet`: limiting threshold selection set
  `\widehat{\mathcal{S}}^* = \{j \in [m] : f(X_{n+j}) \ge \tau\}`.
- `Papers.arxiv_2403_03868.relSymmDiff`: guarded relative symmetric difference
  `|\widehat{\mathcal{S}} \Delta \widehat{\mathcal{S}}^*| / (1 \vee |\widehat{\mathcal{S}}|)`.
- `Papers.arxiv_2403_03868.thresholdPredictionSet`: threshold prediction set
  `\{y \in \mathcal{Y} : V(X_{n+j}, y) \le q\}`.

## Main results

- `Papers.arxiv_2403_03868.tendsto_fcr_and_condMiscoverage_eq_triangular`: triangular i.i.d.
  convergence of `FCR` and selection-conditional miscoverage at unit `0` along
  `Filter.atTop ×ˢ Filter.atTop` to `\mathbb{P}(V(X, Y) > q^* \mid f(X) \ge \tau)`.
- `Papers.arxiv_2403_03868.tendsto_fcr_and_condMiscoverage_eq` and
  `Papers.arxiv_2403_03868.tendsto_fcr_and_condMiscoverage_eq_of_continuous`: i.i.d. sequence
  forms under continuity at `q^*` and global continuity, respectively.
- `Papers.arxiv_2403_03868.exists_asymptoticFCR_witness`: non-degenerate `Uniform(0, 1)` witness.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Topology Finset

namespace Papers.arxiv_2403_03868

/-! ### Threshold selection rules, relative symmetric difference, and prediction sets -/

section AsymptoticSelectionDefs

variable {𝒳 𝒴 ι : Type*} {n m : ℕ}

/-- **Test-permutation equivariance** (`appendix.tex:2350`): permuting test covariates `dt`
permutes the selected test indices accordingly. -/
def IsTestPermEquivariant (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)) : Prop :=
  ∀ (π : Equiv.Perm (Fin m)) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m),
    j ∈ S dc (dt ∘ π) ↔ π j ∈ S dc dt

theorem isTestPermEquivariant_iff (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)) :
    IsTestPermEquivariant S ↔
      ∀ (π : Equiv.Perm (Fin m)) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m),
        j ∈ S dc (dt ∘ π) ↔ π j ∈ S dc dt := by rfl

/-- Symmetric difference of two test-permutation equivariant selection rules is equivariant. -/
theorem IsTestPermEquivariant.symmDiff
    {S₁ S₂ : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)}
    (h₁ : IsTestPermEquivariant S₁) (h₂ : IsTestPermEquivariant S₂) :
    IsTestPermEquivariant (fun dc dt ↦ symmDiff (S₁ dc dt) (S₂ dc dt)) := by
  intro π dc dt j; simp only [Finset.mem_symmDiff, h₁ π dc dt j, h₂ π dc dt j]

/-- Limiting threshold selection set `\widehat{\mathcal{S}}^* = \{j \in [m] : f(X_{n+j}) \ge \tau\}`
(`appendix.tex:2349`). -/
noncomputable def thresholdSelectionSet (f : 𝒳 → ℝ) (τ : ℝ) (dt : Fin m → 𝒳) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ τ ≤ f (dt j)) (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_thresholdSelectionSet_iff (f : 𝒳 → ℝ) (τ : ℝ) (dt : Fin m → 𝒳) (j : Fin m) :
    j ∈ thresholdSelectionSet f τ dt ↔ τ ≤ f (dt j) := by simp [thresholdSelectionSet]

/-- `thresholdSelectionSet` is antitone in the threshold `τ`. -/
theorem thresholdSelectionSet_antitone (f : 𝒳 → ℝ) (dt : Fin m → 𝒳) :
    Antitone (fun τ : ℝ ↦ thresholdSelectionSet f τ dt) := fun _ _ hτ _ hj ↦
  (mem_thresholdSelectionSet_iff f _ dt _).mpr
    (hτ.trans ((mem_thresholdSelectionSet_iff f _ dt _).mp hj))

/-- `thresholdSelectionSet` is test-permutation equivariant. -/
theorem isTestPermEquivariant_thresholdSelectionSet (f : 𝒳 → ℝ) (τ : ℝ) :
    IsTestPermEquivariant
      (fun (_ : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) ↦ thresholdSelectionSet f τ dt) := by
  intro π _ dt j; simp

/-- If `f` is measurable, then `thresholdSelectionSet f τ` is measurable. -/
@[fun_prop]
theorem measurable_thresholdSelectionSet [MeasurableSpace 𝒳] {f : 𝒳 → ℝ} (hMeasF : Measurable f)
    (τ : ℝ) : Measurable (fun dt : Fin m → 𝒳 ↦ thresholdSelectionSet f τ dt) := by
  intro t _; rw [← Set.biUnion_of_singleton t, Set.preimage_iUnion₂]
  refine (Set.toFinite t).measurableSet_biUnion fun S _ ↦ ?_
  have hpre : (fun dt : Fin m → 𝒳 ↦ thresholdSelectionSet f τ dt) ⁻¹' {S} = ⋂ j : Fin m,
      if j ∈ S then (fun dt ↦ f (dt j)) ⁻¹' Set.Ici τ else (fun dt ↦ f (dt j)) ⁻¹' Set.Iio τ := by
    ext dt; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Finset.ext_iff,
      mem_thresholdSelectionSet_iff]
    refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
    · by_cases hj : j ∈ S
      · simp [hj, (h j).mpr hj]
      · simp only [hj, ↓reduceIte, Set.mem_preimage, Set.mem_Iio]
        exact not_le.mp fun hle ↦ hj ((h j).mp hle)
    · specialize h j; by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte, Set.mem_preimage, Set.mem_Ici] at h
        exact ⟨fun _ ↦ hj, fun _ ↦ h⟩
      · simp only [hj, ↓reduceIte, Set.mem_preimage, Set.mem_Iio] at h
        exact ⟨fun hle ↦ (not_le_of_gt h hle).elim, fun hm ↦ (hj hm).elim⟩
  rw [hpre]; refine MeasurableSet.iInter fun j ↦ ?_
  by_cases hj : j ∈ S <;> simp only [hj, ↓reduceIte]
  · exact (hMeasF.comp (measurable_pi_apply j)) measurableSet_Ici
  · exact (hMeasF.comp (measurable_pi_apply j)) measurableSet_Iio

/-- Guarded relative symmetric difference `|A \Delta B| / (|A| \vee 1)` (`appendix.tex:2348`,
matching the `1 \vee |\widehat{\mathcal{S}}|` denominator convention of `\label{eq:def_fcr}`). -/
noncomputable def relSymmDiff [DecidableEq ι] (A B : Finset ι) : ℝ :=
  (#(symmDiff A B) : ℝ) / max (#A : ℝ) 1

theorem relSymmDiff_eq [DecidableEq ι] (A B : Finset ι) :
    relSymmDiff A B = (#(symmDiff A B) : ℝ) / max (#A : ℝ) 1 := by rfl

@[simp]
theorem relSymmDiff_nonneg [DecidableEq ι] (A B : Finset ι) : 0 ≤ relSymmDiff A B := by
  rw [relSymmDiff_eq]; positivity

@[simp]
theorem relSymmDiff_self [DecidableEq ι] (A : Finset ι) : relSymmDiff A A = 0 := by
  simp [relSymmDiff_eq]

@[simp]
theorem relSymmDiff_empty_left [DecidableEq ι] (B : Finset ι) : relSymmDiff ∅ B = (#B : ℝ) := by
  rw [relSymmDiff_eq, ← Finset.bot_eq_empty, bot_symmDiff, Finset.bot_eq_empty, Finset.card_empty,
    Nat.cast_zero, max_eq_right zero_le_one, div_one]

theorem relSymmDiff_eq_of_nonempty [DecidableEq ι] {A : Finset ι} (hA : A.Nonempty)
    (B : Finset ι) : relSymmDiff A B = (#(symmDiff A B) : ℝ) / (#A : ℝ) := by
  rw [relSymmDiff_eq, max_eq_left (by exact_mod_cast hA.card_pos)]

/-- Threshold prediction set `\{y \in \mathcal{Y} : V(X_{n+j}, y) \le q\}`
(`appendix.tex:2351`). -/
def thresholdPredictionSet (V : 𝒳 → 𝒴 → ℝ) (q : ℝ) (dt : Fin m → 𝒳) (j : Fin m) : Set 𝒴 :=
  {y : 𝒴 | V (dt j) y ≤ q}

@[simp, grind =]
theorem mem_thresholdPredictionSet_iff (V : 𝒳 → 𝒴 → ℝ) (q : ℝ) (dt : Fin m → 𝒳) (j : Fin m)
    (y : 𝒴) : y ∈ thresholdPredictionSet V q dt j ↔ V (dt j) y ≤ q := by rfl

/-- Conditional miscoverage expressed as a ratio of joint and selection probabilities. -/
theorem cond_tail_measureReal_eq_div [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure (𝒳 × 𝒴)) (f : 𝒳 → ℝ) (hMeasF : Measurable f) (V : 𝒳 → 𝒴 → ℝ) (τ q : ℝ) :
    (P[|{z : 𝒳 × 𝒴 | τ ≤ f z.1}]).real {z : 𝒳 × 𝒴 | q < V z.1 z.2} =
      P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ q < V z.1 z.2} / P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1} := by
  have hms : MeasurableSet {z : 𝒳 × 𝒴 | τ ≤ f z.1} :=
    (hMeasF.comp measurable_fst) measurableSet_Ici
  rw [measureReal_def, measureReal_def, measureReal_def, cond_apply hms, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul]; rfl

end AsymptoticSelectionDefs

/-! ### Combinatorial bounds, L² concentration, and bounded convergence -/

section Helpers

private lemma card_symmDiff_ge_abs_sub {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    |(#A : ℝ) - (#B : ℝ)| ≤ (#(symmDiff A B) : ℝ) := by
  have hA : (#A : ℝ) = (#(A ∩ B) : ℝ) + (#(A \ B) : ℝ) := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff A B).symm
  have hB : (#B : ℝ) = (#(B ∩ A) : ℝ) + (#(B \ A) : ℝ) := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff B A).symm
  have hsd : (#(symmDiff A B) : ℝ) = (#(A \ B) : ℝ) + (#(B \ A) : ℝ) := by
    rw [symmDiff_def]; exact_mod_cast Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  rw [hA, hB, Finset.inter_comm B A, hsd,
    show ((#(A ∩ B) : ℝ) + (#(A \ B) : ℝ)) - ((#(A ∩ B) : ℝ) + (#(B \ A) : ℝ)) =
      (#(A \ B) : ℝ) - (#(B \ A) : ℝ) by ring]
  exact (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)])

private lemma abs_fcp_sub_le_two_mul_relSymmDiff {m : ℕ} (A B M : Finset (Fin m)) :
    |(#(A ∩ M) : ℝ) / max (#A : ℝ) 1 - (#(B ∩ M) : ℝ) / max (#B : ℝ) 1| ≤
      2 * relSymmDiff A B := by
  let dA : ℝ := max (#A : ℝ) 1; let dB : ℝ := max (#B : ℝ) 1
  have hdA : 0 < dA := by dsimp [dA]; positivity
  have hdB : 0 < dB := by dsimp [dB]; positivity
  have hid : (#(A ∩ M) : ℝ) / dA - (#(B ∩ M) : ℝ) / dB =
      ((#(A ∩ M) : ℝ) - (#(B ∩ M) : ℝ)) / dA + ((#(B ∩ M) : ℝ) / dB) * ((dB - dA) / dA) := by
    field_simp [hdA.ne', hdB.ne']; ring
  have h1 : |(#(A ∩ M) : ℝ) - (#(B ∩ M) : ℝ)| ≤ (#(symmDiff A B) : ℝ) := by
    refine (card_symmDiff_ge_abs_sub (A ∩ M) (B ∩ M)).trans ?_
    exact_mod_cast Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_symmDiff, Finset.mem_inter] at hj ⊢
      rcases hj with ⟨⟨hA, hM⟩, hn⟩ | ⟨⟨hB, hM⟩, hn⟩
      · exact Or.inl ⟨hA, fun hB ↦ hn ⟨hB, hM⟩⟩
      · exact Or.inr ⟨hB, fun hA ↦ hn ⟨hA, hM⟩⟩
  have h2 : |(#(B ∩ M) : ℝ) / dB| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hdB]
    exact (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left :
      (#(B ∩ M) : ℝ) ≤ (#B : ℝ)).trans (le_max_left _ _)
  have hmax : |dB - dA| ≤ |(#B : ℝ) - (#A : ℝ)| := by
    rcases le_total (#B : ℝ) 1 with hy | hy <;> rcases le_total (#A : ℝ) 1 with hx | hx
    · simp [dB, dA, max_eq_right hy, max_eq_right hx]
    · simp [dB, dA, max_eq_right hy, max_eq_left hx, abs_of_nonpos,
        show (1 : ℝ) - #A ≤ 0 by linarith, show (#B : ℝ) - #A ≤ 0 by linarith]; linarith
    · simp [dB, dA, max_eq_left hy, max_eq_right hx, abs_of_nonneg,
        show (0 : ℝ) ≤ #B - 1 by linarith, show (0 : ℝ) ≤ #B - #A by linarith]; linarith
    · simp [dB, dA, max_eq_left hy, max_eq_left hx]
  have h3 : |dB - dA| ≤ (#(symmDiff A B) : ℝ) :=
    hmax.trans ((card_symmDiff_ge_abs_sub B A).trans_eq (by rw [symmDiff_comm]))
  calc |(#(A ∩ M) : ℝ) / dA - (#(B ∩ M) : ℝ) / dB|
      = |((#(A ∩ M) : ℝ) - (#(B ∩ M) : ℝ)) / dA +
          ((#(B ∩ M) : ℝ) / dB) * ((dB - dA) / dA)| := by rw [hid]
    _ ≤ |(#(A ∩ M) : ℝ) - (#(B ∩ M) : ℝ)| / dA +
          |(#(B ∩ M) : ℝ) / dB| * (|dB - dA| / dA) := by
          refine (abs_add_le _ _).trans_eq ?_; simp only [abs_div, abs_mul, abs_of_pos hdA]
    _ ≤ (#(symmDiff A B) : ℝ) / dA + 1 * ((#(symmDiff A B) : ℝ) / dA) := by gcongr
    _ = 2 * relSymmDiff A B := by rw [relSymmDiff_eq]; ring

private lemma relSymmDiff_ge_of_card_symmDiff_div_ge {m : ℕ} (hm : 0 < m)
    {A B : Finset (Fin m)} {ε : ℝ} (hε : 0 < ε)
    (hdiv : ε ≤ (#(symmDiff A B) : ℝ) / (m : ℝ)) : min (1 / 2) (ε / 4) ≤ relSymmDiff A B := by
  by_contra hlt; rw [not_le] at hlt
  have hM_pos : 0 < max (#A : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hA_le : (#A : ℝ) ≤ (#B : ℝ) + (#(symmDiff A B) : ℝ) := by
    have hsub : A ⊆ B ∪ symmDiff A B := fun j hj ↦ by
      by_cases hjB : j ∈ B
      · exact Finset.mem_union_left _ hjB
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hj, hjB⟩))
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hB_le : (#B : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ B).trans_eq (Fintype.card_fin m)
  have hM_le : max (#A : ℝ) 1 ≤ 2 * (m : ℝ) + (#(symmDiff A B) : ℝ) :=
    max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (#(symmDiff A B))])
  have hs_half : (#(symmDiff A B) : ℝ) < (1 / 2) * max (#A : ℝ) 1 := by
    have := hlt.trans_le (min_le_left _ _); rwa [relSymmDiff_eq, div_lt_iff₀ hM_pos] at this
  have hM_four : max (#A : ℝ) 1 ≤ 4 * (m : ℝ) := by linarith
  have hs_eps : (#(symmDiff A B) : ℝ) < (ε / 4) * max (#A : ℝ) 1 := by
    have := hlt.trans_le (min_le_right _ _); rwa [relSymmDiff_eq, div_lt_iff₀ hM_pos] at this
  exact absurd ((div_lt_iff₀ hm_pos).mpr (hs_eps.trans_le
    ((mul_le_mul_of_nonneg_left hM_four (by positivity)).trans_eq (by ring)))) (not_lt.mpr hdiv)

private lemma tendsto_integral_of_tendstoInMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {l : Filter ι} {F : ι → Ω → ℝ} {c M : ℝ}
    (hM : 0 ≤ M) (hMeas : ∀ i, Measurable (F i))
    (hBound : ∀ᶠ i in l, ∀ ω, |F i ω - c| ≤ M) (hLim : TendstoInMeasure μ F l (fun _ ↦ c)) :
    Filter.Tendsto (fun i ↦ ∫ ω, F i ω ∂μ) l (𝓝 c) := by
  rw [Metric.tendsto_nhds]; intro η hη
  have hSmall : ∀ᶠ i in l, M * μ.real {ω | η / 2 ≤ |F i ω - c|} < η / 2 := by
    have hM_lim : Filter.Tendsto (fun i ↦ M * μ.real {ω | η / 2 ≤ dist (F i ω) c}) l (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul ((tendstoInMeasure_iff_measureReal_dist.mp hLim) (η / 2)
          (half_pos hη))
    filter_upwards [Metric.tendsto_nhds.mp hM_lim (η / 2) (half_pos hη)] with i hi
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM measureReal_nonneg)] using hi
  filter_upwards [hBound, hSmall] with i hiB hiS
  have hIntSub : Integrable (fun ω ↦ F i ω - c) μ :=
    Integrable.mono' (integrable_const M) ((hMeas i).sub measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hiB ω)
  have hIntF : Integrable (F i) μ := by
    have : F i = fun ω ↦ (F i ω - c) + c := by ext ω; ring
    rw [this]; exact hIntSub.add (integrable_const c)
  have hA : MeasurableSet {ω | η / 2 ≤ |F i ω - c|} :=
    (continuous_abs.measurable.comp ((hMeas i).sub measurable_const)) measurableSet_Ici
  have hpt : ∀ ω : Ω,
      |F i ω - c| ≤ η / 2 + M * {ω | η / 2 ≤ |F i ω - c|}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω; by_cases hω : η / 2 ≤ |F i ω - c|
    · rw [Set.indicator_of_mem (show ω ∈ {ω | η / 2 ≤ |F i ω - c|} from hω), mul_one]
      linarith [hiB ω]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | η / 2 ≤ |F i ω - c|} from hω), mul_zero, add_zero]
      exact (not_le.mp hω).le
  have hint_le : ∫ ω, |F i ω - c| ∂μ ≤ η / 2 + M * μ.real {ω | η / 2 ≤ |F i ω - c|} := by
    refine (integral_mono hIntSub.abs ((integrable_const (η / 2)).add
      (((integrable_const (1 : ℝ)).indicator hA).const_mul M)) hpt).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (integrable_const (η / 2))
        (((integrable_const (1 : ℝ)).indicator hA).const_mul M),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_indicator_const 1 hA, smul_eq_mul, mul_one]
  have heq : (∫ ω, F i ω ∂μ) - c = ∫ ω, (F i ω - c) ∂μ := by
    rw [integral_sub hIntF (integrable_const c), integral_const, probReal_univ, one_smul]
  have hnorm : |∫ ω, (F i ω - c) ∂μ| ≤ ∫ ω, |F i ω - c| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ F i ω - c)
  rw [Real.dist_eq, heq]; linarith

private lemma measureReal_abs_sub_ge_le_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {W : Fin m → Ω → ℝ}
    (hMeas : ∀ j, Measurable (W j)) (hIndep : Pairwise (fun j₁ j₂ ↦ IndepFun (W j₁) (W j₂) μ))
    (hBound : ∀ j ω, W j ω ∈ Set.Icc (0 : ℝ) 1) {c : ℝ} (hMean : ∀ j, ∫ ω, W j ω ∂μ = c)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |(∑ j : Fin m, W j ω) / (m : ℝ) - c|} ≤ 1 / (ε ^ 2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hMem : ∀ j : Fin m, MemLp (W j) 2 μ := fun j ↦
    memLp_of_bounded (Filter.Eventually.of_forall (hBound j)) (hMeas j).aestronglyMeasurable 2
  have hsum_fn : (∑ j : Fin m, W j) = fun ω ↦ ∑ j : Fin m, W j ω := by ext ω; simp
  let avg : Ω → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, W j ω
  have hMemSum : MemLp (fun ω ↦ ∑ j : Fin m, W j ω) 2 μ :=
    hsum_fn ▸ memLp_finsetSum' Finset.univ fun j _ ↦ hMem j
  have hMeanAvg : μ[avg] = c := by
    change ∫ ω, (m : ℝ)⁻¹ * ∑ j : Fin m, W j ω ∂μ = c
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ (hMem j).integrable one_le_two]
    simp_rw [hMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hVarW : ∀ j : Fin m, Var[W j; μ] ≤ 1 / 4 := fun j ↦
    (variance_le_sq_of_bounded (Filter.Eventually.of_forall (hBound j))
      (hMeas j).aemeasurable).trans_eq (by norm_num)
  have hVarAvg : Var[avg; μ] ≤ 1 / (m : ℝ) := by
    have hsm : Var[avg; μ] = ((m : ℝ)⁻¹) ^ 2 * Var[∑ j : Fin m, W j; μ] := by
      simpa [avg, hsum_fn] using variance_const_mul (m : ℝ)⁻¹ (fun ω ↦ ∑ j : Fin m, W j ω) μ
    rw [hsm, IndepFun.variance_sum (fun j _ ↦ hMem j) (fun i _ j _ hij ↦ hIndep hij)]
    have hsum_le : ∑ j : Fin m, Var[W j; μ] ≤ (m : ℝ) * (1 / 4) :=
      (Finset.sum_le_sum fun j _ ↦ hVarW j).trans_eq (by simp)
    calc ((m : ℝ)⁻¹) ^ 2 * ∑ j : Fin m, Var[W j; μ]
        ≤ ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * (1 / 4)) := by gcongr
      _ = 1 / (4 * (m : ℝ)) := by field_simp [hm_pos.ne']
      _ ≤ 1 / (m : ℝ) := by gcongr; linarith
  have hCheb := meas_ge_le_variance_div_sq (hMemSum.const_smul (m : ℝ)⁻¹) hε
  rw [show ((m : ℝ)⁻¹ • fun ω ↦ ∑ j : Fin m, W j ω) = avg from rfl, hMeanAvg] at hCheb
  have hReal : μ.real {ω | ε ≤ |avg ω - c|} ≤ Var[avg; μ] / ε ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hCheb
  rw [show {ω | ε ≤ |(∑ j : Fin m, W j ω) / (m : ℝ) - c|} = {ω | ε ≤ |avg ω - c|} by
    ext ω; simp [avg, div_eq_inv_mul]]
  exact hReal.trans ((div_le_div_of_nonneg_right hVarAvg (sq_nonneg _)).trans_eq (by ring))

private lemma tendstoInMeasure_avg_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : (n m : ℕ) → Fin m → Ω → ℝ)
    (hMeas : ∀ n m j, Measurable (W n m j))
    (hIndep : ∀ n m, Pairwise (fun j₁ j₂ ↦ IndepFun (W n m j₁) (W n m j₂) μ))
    (hBound : ∀ n m j ω, W n m j ω ∈ Set.Icc (0 : ℝ) 1)
    {c : ℝ} (hMean : ∀ n m j, ∫ ω, W n m j ω ∂μ = c) :
    TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦ (∑ j : Fin p.2, W p.1 p.2 j ω) / (p.2 : ℝ))
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  have hsnd : Filter.Tendsto (Prod.snd : ℕ × ℕ → ℕ) (Filter.atTop ×ˢ Filter.atTop) Filter.atTop :=
    Filter.tendsto_snd
  have hzero : Filter.Tendsto (fun p : ℕ × ℕ ↦ (1 : ℝ) / (ε ^ 2 * (p.2 : ℝ)))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) :=
    tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hε)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hsnd))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hsnd (Filter.eventually_ge_atTop 1)] with p hp
  simpa only [Real.dist_eq] using measureReal_abs_sub_ge_le_of_pairwise_indep hp
    (hMeas p.1 p.2) (hIndep p.1 p.2) (hBound p.1 p.2) (hMean p.1 p.2) hε

private lemma tendstoInMeasure_div_const {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι} {A B : ι → Ω → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hA : TendstoInMeasure μ A l (fun _ ↦ a))
    (hB : TendstoInMeasure μ B l (fun _ ↦ b)) :
    TendstoInMeasure μ (fun i ω ↦ A i ω / B i ω) l (fun _ ↦ a / b) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hA hB ⊢; intro ε hε
  let δ : ℝ := min (b / 2) (ε * b / 4)
  have hLimSum : Filter.Tendsto (fun i ↦ μ.real {ω | δ ≤ dist (B i ω) b} +
      μ.real {ω | ε * b / 4 ≤ dist (A i ω) a}) l (𝓝 0) := by
    simpa only [add_zero] using
      (hB δ (lt_min (half_pos hb) (by positivity))).add (hA (ε * b / 4) (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimSum
    (fun _ ↦ measureReal_nonneg) fun i ↦ ?_
  have hsub : {ω | ε ≤ dist (A i ω / B i ω) (a / b)} ⊆
      {ω | δ ≤ dist (B i ω) b} ∪ {ω | ε * b / 4 ≤ dist (A i ω) a} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq]
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hB_lt, hA_lt⟩
    have hB_half : |B i ω - b| < b / 2 := hB_lt.trans_le (min_le_left _ _)
    have hB_eps : |B i ω - b| < ε * b / 4 := hB_lt.trans_le (min_le_right _ _)
    have hB_pos : b / 2 < B i ω := by linarith [(abs_lt.mp hB_half).1]
    have hB_gt0 : 0 < B i ω := (half_pos hb).trans hB_pos
    have hid : A i ω / B i ω - a / b =
        (A i ω - a) / B i ω + (a / b) * ((b - B i ω) / B i ω) := by
      field_simp [hB_gt0.ne', hb.ne']; ring
    have hab_le : |a / b| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg ha hb.le), div_le_one hb]; exact hab
    have htri : |A i ω / B i ω - a / b| ≤
        |A i ω - a| / B i ω + |a / b| * (|B i ω - b| / B i ω) := by
      calc |A i ω / B i ω - a / b|
          = |(A i ω - a) / B i ω + (a / b) * ((b - B i ω) / B i ω)| := by rw [hid]
        _ ≤ |(A i ω - a) / B i ω| + |(a / b) * ((b - B i ω) / B i ω)| := abs_add_le _ _
        _ = |A i ω - a| / B i ω + |a / b| * (|B i ω - b| / B i ω) := by
              rw [abs_div, abs_of_pos hB_gt0, abs_mul, abs_div (b - B i ω), abs_of_pos hB_gt0,
                abs_sub_comm b (B i ω)]
    have h1 := div_le_div_of_nonneg_left (abs_nonneg (A i ω - a)) (half_pos hb) hB_pos.le
    have h2 := div_le_div_of_nonneg_left (abs_nonneg (B i ω - b)) (half_pos hb) hB_pos.le
    have h3 : |a / b| * (|B i ω - b| / B i ω) ≤ 1 * (|B i ω - b| / (b / 2)) :=
      mul_le_mul hab_le h2 (div_nonneg (abs_nonneg _) hB_gt0.le) zero_le_one
    have h4 : |A i ω - a| / (b / 2) + 1 * (|B i ω - b| / (b / 2)) <
        (ε * b / 4) / (b / 2) + (ε * b / 4) / (b / 2) := by
      gcongr; simp only [one_mul]; gcongr
    have h5 : (ε * b / 4) / (b / 2) + (ε * b / 4) / (b / 2) = ε := by field_simp [hb.ne']; ring
    linarith
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)

end Helpers

/-! ### Concentration of threshold averages and test-permutation symmetry -/

section AsymptoticHelpers

private lemma measurable_card_finset {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {S : Ω → Finset (Fin m)} (hS : Measurable S) :
    Measurable (fun ω ↦ (#(S ω) : ℝ)) := by
  have heq : (fun ω ↦ (#(S ω) : ℝ)) =
      fun ω ↦ ∑ j : Fin m, (selectionEvent S j).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; rw [show (#(S ω) : ℝ) = ∑ j : Fin m, if j ∈ S ω then (1 : ℝ) else 0 by simp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S ω <;> simp [selectionEvent_def, hj]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.indicator (measurableSet_selectionEvent hS j)

private lemma measurable_card_symmDiff_div {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {S₁ S₂ : Ω → Finset (Fin m)} (hS₁ : Measurable S₁) (hS₂ : Measurable S₂) :
    Measurable (fun ω ↦ (#(symmDiff (S₁ ω) (S₂ ω)) : ℝ) / (n : ℝ)) := by
  have heq : (fun ω ↦ (#(symmDiff (S₁ ω) (S₂ ω)) : ℝ)) = fun ω ↦ ∑ j : Fin m,
      ((selectionEvent S₁ j \ selectionEvent S₂ j) ∪
        (selectionEvent S₂ j \ selectionEvent S₁ j)).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; rw [show (#(symmDiff (S₁ ω) (S₂ ω)) : ℝ) =
      ∑ j : Fin m, if j ∈ symmDiff (S₁ ω) (S₂ ω) then (1 : ℝ) else 0 by simp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : j ∈ S₁ ω <;> by_cases h2 : j ∈ S₂ ω <;>
      simp [selectionEvent_def, Finset.mem_symmDiff, h1, h2]
  have hsum : Measurable (fun ω ↦ (#(symmDiff (S₁ ω) (S₂ ω)) : ℝ)) := by
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator ?_
    exact ((measurableSet_selectionEvent hS₁ j).diff (measurableSet_selectionEvent hS₂ j)).union
      ((measurableSet_selectionEvent hS₂ j).diff (measurableSet_selectionEvent hS₁ j))
  exact hsum.div_const _

private lemma tendstoInMeasure_eventAvg {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (𝒳 × 𝒴)}
    {Z : (n m : ℕ) → Fin (n + m) → Ω → 𝒳 × 𝒴}
    (hMeasZ : ∀ n m k, Measurable (Z n m k)) (hMap : ∀ n m k, μ.map (Z n m k) = P)
    (hIndep : ∀ n m, iIndepFun (Z n m) μ) {A : Set (𝒳 × 𝒴)} (hA : MeasurableSet A) :
    TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦
        (∑ j : Fin p.2, A.indicator (fun _ ↦ (1 : ℝ)) (Z p.1 p.2 (Fin.natAdd p.1 j) ω)) /
          (p.2 : ℝ))
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ P.real A) := by
  let φ : 𝒳 × 𝒴 → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hφ : Measurable φ := measurable_const.indicator hA
  let W : (n m : ℕ) → Fin m → Ω → ℝ := fun n m j ω ↦ φ (Z n m (Fin.natAdd n j) ω)
  refine tendstoInMeasure_avg_of_pairwise_indep W (fun n m j ↦ hφ.comp (hMeasZ n m _))
    (fun n m _ _ hj ↦ ((hIndep n m).indepFun ((Fin.natAdd_injective m n).ne hj)).comp hφ hφ)
    (fun n m j ω ↦ by by_cases h : Z n m (Fin.natAdd n j) ω ∈ A <;> simp [W, φ, h])
    fun n m j ↦ ?_
  have hind : W n m j = (Z n m (Fin.natAdd n j) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h : Z n m (Fin.natAdd n j) ω ∈ A <;> simp [W, φ, h]
  rw [hind, integral_indicator_const 1 ((hMeasZ n m _) hA), smul_eq_mul, mul_one,
    ← map_measureReal_apply (hMeasZ n m _) hA, hMap n m _]

private lemma tendstoInMeasure_thresholdTailAvg {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (𝒳 × 𝒴)}
    {Z : (n m : ℕ) → Fin (n + m) → Ω → 𝒳 × 𝒴}
    (hMeasZ : ∀ n m k, Measurable (Z n m k)) (hMap : ∀ n m k, μ.map (Z n m k) = P)
    (hIndep : ∀ n m, iIndepFun (Z n m) μ) {f : 𝒳 → ℝ} (hMeasF : Measurable f) (τ : ℝ)
    {V : 𝒳 → 𝒴 → ℝ} (hMeasV : Measurable (Function.uncurry V))
    {qHat : ℕ → ℕ → Ω → ℝ} {qStar : ℝ}
    (hqHat : TendstoInMeasure μ (fun p : ℕ × ℕ ↦ qHat p.1 p.2)
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ qStar))
    (hCont : ContinuousAt
      (fun t : ℝ ↦ P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ t < V z.1 z.2}) qStar) :
    TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦ (∑ j : Fin p.2, if τ ≤ f (Z p.1 p.2
          (Fin.natAdd p.1 j) ω).1 ∧ qHat p.1 p.2 ω < V (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1
            (Z p.1 p.2 (Fin.natAdd p.1 j) ω).2 then (1 : ℝ) else 0) / (p.2 : ℝ))
      (Filter.atTop ×ˢ Filter.atTop)
      (fun _ ↦ P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ qStar < V z.1 z.2}) := by
  let G : ℝ → ℝ := fun t ↦ P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ t < V z.1 z.2}
  let avg : (n m : ℕ) → ℝ → Ω → ℝ := fun n m t ω ↦ (∑ j : Fin m, if τ ≤
      f (Z n m (Fin.natAdd n j) ω).1 ∧ t < V (Z n m (Fin.natAdd n j) ω).1
        (Z n m (Fin.natAdd n j) ω).2 then (1 : ℝ) else 0) / (m : ℝ)
  have havg_fixed : ∀ t : ℝ, TendstoInMeasure μ (fun p : ℕ × ℕ ↦ avg p.1 p.2 t)
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ G t) := fun t ↦ by
    have hA : MeasurableSet {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ t < V z.1 z.2} :=
      ((hMeasF.comp measurable_fst) measurableSet_Ici).inter
        (measurableSet_lt measurable_const hMeasV)
    refine (tendstoInMeasure_eventAvg hMeasZ hMap hIndep hA).congr_left fun p ↦
      Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [avg]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : τ ≤ f (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1 ∧
        t < V (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1 (Z p.1 p.2 (Fin.natAdd p.1 j) ω).2 <;> simp [h]
  have havg_anti : ∀ n m {q₁ q₂ : ℝ} (_ : q₁ ≤ q₂) (ω : Ω),
      avg n m q₂ ω ≤ avg n m q₁ ω := fun n m q₁ q₂ hq ω ↦ by
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
    by_cases h2 : τ ≤ f (Z n m (Fin.natAdd n j) ω).1 ∧
        q₂ < V (Z n m (Fin.natAdd n j) ω).1 (Z n m (Fin.natAdd n j) ω).2
    · have h1 : τ ≤ f (Z n m (Fin.natAdd n j) ω).1 ∧
          q₁ < V (Z n m (Fin.natAdd n j) ω).1 (Z n m (Fin.natAdd n j) ω).2 :=
        ⟨h2.1, hq.trans_lt h2.2⟩
      simp [h1, h2]
    · simp only [h2, ↓reduceIte]; split_ifs <;> norm_num
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousAt_iff.mp hCont (ε / 2) (half_pos hε)
  let u : ℝ := qStar + δ / 2; let l : ℝ := qStar - δ / 2
  have hGu : |G u - G qStar| < ε / 2 := hGδ (by
    rw [Real.dist_eq, show u - qStar = δ / 2 by ring, abs_of_pos (half_pos hδ)]; linarith)
  have hGl : |G l - G qStar| < ε / 2 := hGδ (by
    rw [Real.dist_eq, show l - qStar = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
    linarith)
  have hsum_lim : Filter.Tendsto (fun p : ℕ × ℕ ↦
      μ.real {ω | δ / 2 ≤ dist (qHat p.1 p.2 ω) qStar} +
        μ.real {ω | ε / 2 ≤ dist (avg p.1 p.2 u ω) (G u)} +
        μ.real {ω | ε / 2 ≤ dist (avg p.1 p.2 l ω) (G l)})
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
    simpa only [add_zero] using
      (((tendstoInMeasure_iff_measureReal_dist.mp hqHat) (δ / 2) (half_pos hδ)).add
        ((tendstoInMeasure_iff_measureReal_dist.mp (havg_fixed u)) (ε / 2) (half_pos hε))).add
        ((tendstoInMeasure_iff_measureReal_dist.mp (havg_fixed l)) (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun _ ↦ measureReal_nonneg) fun p ↦ ?_
  change μ.real {ω | ε ≤ dist (avg p.1 p.2 (qHat p.1 p.2 ω) ω) (G qStar)} ≤ _
  have hsub : {ω | ε ≤ dist (avg p.1 p.2 (qHat p.1 p.2 ω) ω) (G qStar)} ⊆
      {ω | δ / 2 ≤ dist (qHat p.1 p.2 ω) qStar} ∪ {ω | ε / 2 ≤ dist (avg p.1 p.2 u ω) (G u)} ∪
        {ω | ε / 2 ≤ dist (avg p.1 p.2 l ω) (G l)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq]
    by_contra hnot; push Not at hnot; rcases hnot with ⟨⟨hq_lt, hu_lt⟩, hl_lt⟩
    obtain ⟨hq1, hq2⟩ := abs_lt.mp hq_lt
    have hlo := havg_anti p.1 p.2 (show qHat p.1 p.2 ω ≤ u by dsimp [u]; linarith) ω
    have hhi := havg_anti p.1 p.2 (show l ≤ qHat p.1 p.2 ω by dsimp [l]; linarith) ω
    rw [abs_lt] at hu_lt hl_lt hGu hGl
    exact absurd hω (not_le_of_gt (abs_lt.mpr ⟨by linarith, by linarith⟩))
  have hu1 := measureReal_union_le (μ := μ)
    ({ω | δ / 2 ≤ dist (qHat p.1 p.2 ω) qStar} ∪ {ω | ε / 2 ≤ dist (avg p.1 p.2 u ω) (G u)})
    {ω | ε / 2 ≤ dist (avg p.1 p.2 l ω) (G l)}
  have hu2 := measureReal_union_le (μ := μ) {ω | δ / 2 ≤ dist (qHat p.1 p.2 ω) qStar}
    {ω | ε / 2 ≤ dist (avg p.1 p.2 u ω) (G u)}
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans (by linarith)

private lemma tendstoInMeasure_card_thresholdSelectionSet_div {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (𝒳 × 𝒴)}
    {Z : (n m : ℕ) → Fin (n + m) → Ω → 𝒳 × 𝒴}
    (hMeasZ : ∀ n m k, Measurable (Z n m k)) (hMap : ∀ n m k, μ.map (Z n m k) = P)
    (hIndep : ∀ n m, iIndepFun (Z n m) μ) {f : 𝒳 → ℝ} (hMeasF : Measurable f) (τ : ℝ) :
    TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦
        (#(thresholdSelectionSet f τ (fun j : Fin p.2 ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1)) : ℝ) /
          (p.2 : ℝ))
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1}) := by
  have hA : MeasurableSet {z : 𝒳 × 𝒴 | τ ≤ f z.1} := (hMeasF.comp measurable_fst) measurableSet_Ici
  refine (tendstoInMeasure_eventAvg hMeasZ hMap hIndep hA).congr_left fun p ↦
    Filter.Eventually.of_forall fun ω ↦ ?_
  dsimp only; congr 1; classical
  have hfilt : thresholdSelectionSet f τ (fun j : Fin p.2 ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1) =
      Finset.univ.filter fun j : Fin p.2 ↦ τ ≤ f (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1 := by
    ext j; simp
  rw [hfilt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : τ ≤ f (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1 <;> simp [hj]

private lemma tendsto_integral_card_symmDiff_div_zero {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : (n m : ℕ) → Fin (n + m) → Ω → 𝒳 × 𝒴} (hMeasZ : ∀ n m k, Measurable (Z n m k))
    {f : 𝒳 → ℝ} (hMeasF : Measurable f) (τ : ℝ)
    (Shat : (n m : ℕ) → (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (hMeasS : ∀ n m, Measurable (Function.uncurry (Shat n m)))
    (hApprox : TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦ relSymmDiff
        (Shat p.1 p.2 (fun i : Fin p.1 ↦ Z p.1 p.2 (Fin.castAdd p.2 i) ω)
          (fun j : Fin p.2 ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1))
        (thresholdSelectionSet f τ (fun j : Fin p.2 ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1)))
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ (0 : ℝ))) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ ∫ ω, (#(symmDiff
        (Shat p.1 p.2 (fun i : Fin p.1 ↦ Z p.1 p.2 (Fin.castAdd p.2 i) ω)
          (fun j : Fin p.2 ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1))
        (thresholdSelectionSet f τ
          (fun j : Fin p.2 ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1))) : ℝ) / (p.2 : ℝ) ∂μ)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
  let F : ℕ × ℕ → Ω → ℝ := fun p ω ↦ (#(symmDiff
      (Shat p.1 p.2 (fun i : Fin p.1 ↦ Z p.1 p.2 (Fin.castAdd p.2 i) ω)
        (fun j : Fin p.2 ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1))
      (thresholdSelectionSet f τ
        (fun j : Fin p.2 ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1))) : ℝ) / (p.2 : ℝ)
  have hMeasF_fn : ∀ p : ℕ × ℕ, Measurable (F p) := fun p ↦ by
    have hdc := Measurable.of_eval fun i : Fin p.1 ↦ hMeasZ p.1 p.2 (Fin.castAdd p.2 i)
    have hdt := Measurable.of_eval fun j : Fin p.2 ↦
      measurable_fst.comp (hMeasZ p.1 p.2 (Fin.natAdd p.1 j))
    exact measurable_card_symmDiff_div ((hMeasS p.1 p.2).comp (hdc.prodMk hdt))
      ((measurable_thresholdSelectionSet hMeasF τ).comp hdt)
  have hBound : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop, ∀ ω, |F p ω - 0| ≤ 1 := by
    filter_upwards [Filter.tendsto_snd (Filter.eventually_ge_atTop 1)] with p hp ω
    rw [sub_zero, abs_of_nonneg (by dsimp [F]; positivity), div_le_one (Nat.cast_pos.mpr hp)]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin p.2)
  have hLim : TendstoInMeasure μ F (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_measureReal_dist] at hApprox ⊢; intro ε hε
    have hδ : 0 < min (1 / 2 : ℝ) (ε / 4) := lt_min (by norm_num) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hApprox (min (1 / 2) (ε / 4)) hδ) (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [Filter.tendsto_snd (Filter.eventually_ge_atTop 1)] with p hp
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
    rw [abs_of_nonneg (relSymmDiff_nonneg _ _)]
    rw [abs_of_nonneg (by dsimp [F]; positivity)] at hω
    exact relSymmDiff_ge_of_card_symmDiff_div_ge hp hε hω
  exact tendsto_integral_of_tendstoInMeasure zero_le_one hMeasF_fn hBound hLim

private lemma measureReal_selectionEvent_eq_integral_card_div {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (𝒳 × 𝒴)}
    {n m : ℕ} {Z : Fin (n + (m + 1)) → Ω → 𝒳 × 𝒴}
    (hMeasZ : ∀ k, Measurable (Z k)) (hMap : ∀ k, μ.map (Z k) = P) (hIndep : iIndepFun Z μ)
    (R : (Fin n → 𝒳 × 𝒴) → (Fin (m + 1) → 𝒳) → Finset (Fin (m + 1)))
    (hMeasR : ∀ j : Fin (m + 1),
      MeasurableSet {p : (Fin n → 𝒳 × 𝒴) × (Fin (m + 1) → 𝒳) | j ∈ R p.1 p.2})
    (hEquivR : IsTestPermEquivariant R) :
    μ.real (selectionEvent (fun ω ↦ R (fun i ↦ Z (Fin.castAdd (m + 1) i) ω)
        (fun j ↦ (Z (Fin.natAdd n j) ω).1)) 0) =
      ∫ ω, (#(R (fun i ↦ Z (Fin.castAdd (m + 1) i) ω)
        (fun j ↦ (Z (Fin.natAdd n j) ω).1)) : ℝ) / ((m + 1 : ℕ) : ℝ) ∂μ := by
  let dc : Ω → Fin n → 𝒳 × 𝒴 := fun ω i ↦ Z (Fin.castAdd (m + 1) i) ω
  let zt : Ω → Fin (m + 1) → 𝒳 × 𝒴 := fun ω j ↦ Z (Fin.natAdd n j) ω
  let Rω : Ω → Finset (Fin (m + 1)) := fun ω ↦ R (dc ω) (fun j ↦ (zt ω j).1)
  have hdc : Measurable dc := Measurable.of_eval fun i ↦ hMeasZ _
  have hzt : Measurable zt := Measurable.of_eval fun j ↦ hMeasZ _
  have hSelMeas : ∀ j : Fin (m + 1), MeasurableSet (selectionEvent Rω j) := fun j ↦
    (hMeasR j).preimage (hdc.prodMk (Measurable.of_eval fun ℓ ↦ measurable_fst.comp (hMeasZ _)))
  have hperm_sel : ∀ j : Fin (m + 1),
      μ.real (selectionEvent Rω j) = μ.real (selectionEvent Rω 0) := fun j ↦ by
    let π : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
    let σ : Equiv.Perm (Fin (n + (m + 1))) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin n)) π).trans finSumFinEquiv)
    have hmap_full : μ.map (fun ω k ↦ Z (σ k) ω) = μ.map (fun ω k ↦ Z k ω) := by
      rw [(hIndep.precomp σ.injective).map_fun_eq_pi_map (fun k ↦ (hMeasZ (σ k)).aemeasurable),
        hIndep.map_fun_eq_pi_map (fun k ↦ (hMeasZ k).aemeasurable)]
      congr 1; ext k; rw [hMap (σ k), hMap k]
    let split : (Fin (n + (m + 1)) → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) × (Fin (m + 1) → 𝒳 × 𝒴) :=
      fun g ↦ (fun i ↦ g (Fin.castAdd (m + 1) i), fun ℓ ↦ g (Fin.natAdd n ℓ))
    have hsplit : Measurable split :=
      (Measurable.of_eval fun i ↦ measurable_pi_apply _).prodMk
        (Measurable.of_eval fun ℓ ↦ measurable_pi_apply _)
    have hpair : μ.map (fun ω ↦ (dc ω, fun ℓ ↦ zt ω (π ℓ))) = μ.map (fun ω ↦ (dc ω, zt ω)) := by
      have hL : (μ.map (fun ω k ↦ Z (σ k) ω)).map split =
          μ.map (fun ω ↦ (dc ω, fun ℓ ↦ zt ω (π ℓ))) := by
        rw [Measure.map_map hsplit (Measurable.of_eval fun k ↦ hMeasZ (σ k))]
        refine congrArg μ.map (funext fun ω ↦ Prod.ext (funext fun i ↦ ?_) (funext fun ℓ ↦ ?_))
        · simp [split, dc, σ, finSumFinEquiv_apply_left]
        · simp [split, zt, σ, finSumFinEquiv_apply_right]
      have hR : (μ.map (fun ω k ↦ Z k ω)).map split = μ.map (fun ω ↦ (dc ω, zt ω)) := by
        rw [Measure.map_map hsplit (Measurable.of_eval fun k ↦ hMeasZ k)]; rfl
      rw [← hL, ← hR, hmap_full]
    let E : Set ((Fin n → 𝒳 × 𝒴) × (Fin (m + 1) → 𝒳 × 𝒴)) :=
      {p | (0 : Fin (m + 1)) ∈ R p.1 (fun ℓ ↦ (p.2 ℓ).1)}
    have hE : MeasurableSet E := (hMeasR 0).preimage (measurable_fst.prodMk
      (Measurable.of_eval fun ℓ ↦
        measurable_fst.comp ((measurable_pi_apply ℓ).comp measurable_snd)))
    have hpreL : (fun ω ↦ (dc ω, fun ℓ ↦ zt ω (π ℓ))) ⁻¹' E = selectionEvent Rω j := by
      ext ω; simp only [Set.mem_preimage, E, mem_selectionEvent_iff, Rω]
      change 0 ∈ R (dc ω) ((fun ℓ ↦ (zt ω ℓ).1) ∘ π) ↔ j ∈ R (dc ω) (fun ℓ ↦ (zt ω ℓ).1)
      rw [hEquivR π (dc ω) (fun ℓ ↦ (zt ω ℓ).1) 0]; simp [π]
    have hmeas_eq := congrArg (fun ν : Measure _ ↦ ν.real E) hpair
    rw [map_measureReal_apply (hdc.prodMk (Measurable.of_eval fun ℓ ↦ hMeasZ _)) hE,
      map_measureReal_apply (hdc.prodMk hzt) hE, hpreL] at hmeas_eq
    exact hmeas_eq
  have hsum_sel : ∑ j : Fin (m + 1), μ.real (selectionEvent Rω j) = ∫ ω, (#(Rω ω) : ℝ) ∂μ := by
    have hind : ∀ j : Fin (m + 1), μ.real (selectionEvent Rω j) =
        ∫ ω, (selectionEvent Rω j).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := fun j ↦ by
      rw [integral_indicator_const 1 (hSelMeas j), smul_eq_mul, mul_one]
    simp_rw [hind]
    rw [← integral_finsetSum Finset.univ fun j _ ↦
      (integrable_const (1 : ℝ)).indicator (hSelMeas j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hcard : (#(Rω ω) : ℝ) = ∑ j : Fin (m + 1), if j ∈ Rω ω then (1 : ℝ) else 0 := by simp
    dsimp only; rw [hcard]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ Rω ω <;> simp [selectionEvent_def, hj]
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  calc μ.real (selectionEvent Rω 0)
      = (∑ j : Fin (m + 1), μ.real (selectionEvent Rω j)) / ((m + 1 : ℕ) : ℝ) := by
          simp_rw [hperm_sel]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hm1_pos.ne']
    _ = (∫ ω, (#(Rω ω) : ℝ) ∂μ) / ((m + 1 : ℕ) : ℝ) := by rw [hsum_sel]
    _ = ∫ ω, (#(Rω ω) : ℝ) / ((m + 1 : ℕ) : ℝ) ∂μ := by rw [← integral_div]

end AsymptoticHelpers

/-! ### Main Theorem: Appendix E.1, Lemma 1 -/

section MainTheorem

/-- **Appendix E.1, Lemma 1** (`\label{lem:scc_fcr}`, `appendix.tex:2345-2361`), triangular-array
form: if `{Z_i^{(n, m)}}_{i=1}^{n+m}` are i.i.d. with law `P`, `Ŝ` is test-permutation equivariant
with `relSymmDiff(Ŝ, Ŝ^*) →ᵖ 0`, `\hat{q}_{n, m} →ᵖ q^*`, `ℙ(f(X) ≥ τ) > 0`, and
`G(t) = ℙ(f(X) ≥ τ, V(X, Y) > t)` is continuous at `q^*`, then both `FCR` and the
selection-conditional miscoverage `ℙ(Y_{n+1} ∉ Ĉ_{α,n+1} | 1 ∈ Ŝ)` converge to
`ℙ(V(X, Y) > q^* | f(X) ≥ τ)`. -/
theorem tendsto_fcr_and_condMiscoverage_eq_triangular
    {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (𝒳 × 𝒴)}
    (Z : (n m : ℕ) → Fin (n + m) → Ω → 𝒳 × 𝒴)
    (hMeasZ : ∀ n m k, Measurable (Z n m k)) (hMap : ∀ n m k, μ.map (Z n m k) = P)
    (hIndep : ∀ n m, iIndepFun (Z n m) μ)
    {f : 𝒳 → ℝ} (hMeasF : Measurable f) {τ : ℝ}
    {V : 𝒳 → 𝒴 → ℝ} (hMeasV : Measurable (Function.uncurry V))
    (hPos : 0 < P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1})
    (Shat : (n m : ℕ) → (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (hEquiv : ∀ n m, IsTestPermEquivariant (Shat n m))
    (hMeasS : ∀ n m, Measurable (Function.uncurry (Shat n m)))
    (hApprox : TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦ relSymmDiff
        (Shat p.1 p.2 (fun i : Fin p.1 ↦ Z p.1 p.2 (Fin.castAdd p.2 i) ω)
          (fun j : Fin p.2 ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1))
        (thresholdSelectionSet f τ (fun j : Fin p.2 ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1)))
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ (0 : ℝ)))
    (qHat : ℕ → ℕ → Ω → ℝ) (hMeasQ : ∀ n m, Measurable (qHat n m)) {qStar : ℝ}
    (hqHat : TendstoInMeasure μ (fun p : ℕ × ℕ ↦ qHat p.1 p.2)
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ qStar))
    (hCont : ContinuousAt
      (fun t : ℝ ↦ P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ t < V z.1 z.2}) qStar) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ fcr μ
        (fun ω ↦ Shat p.1 p.2 (fun i : Fin p.1 ↦ Z p.1 p.2 (Fin.castAdd p.2 i) ω)
          (fun j : Fin p.2 ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1))
        (fun j : Fin p.2 ↦ fun ω ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).2)
        (fun j : Fin p.2 ↦ fun ω ↦ thresholdPredictionSet V (qHat p.1 p.2 ω)
          (fun ℓ : Fin p.2 ↦ (Z p.1 p.2 (Fin.natAdd p.1 ℓ) ω).1) j))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 ((P[|{z : 𝒳 × 𝒴 | τ ≤ f z.1}]).real {z : 𝒳 × 𝒴 | qStar < V z.1 z.2})) ∧
    Filter.Tendsto (fun p : ℕ × ℕ ↦ (μ[|selectionEvent (fun ω ↦ Shat p.1 (p.2 + 1)
          (fun i : Fin p.1 ↦ Z p.1 (p.2 + 1) (Fin.castAdd (p.2 + 1) i) ω)
          (fun j : Fin (p.2 + 1) ↦ (Z p.1 (p.2 + 1) (Fin.natAdd p.1 j) ω).1)) 0]).real
        (miscoverageEvent
          (fun j : Fin (p.2 + 1) ↦ fun ω ↦ (Z p.1 (p.2 + 1) (Fin.natAdd p.1 j) ω).2)
          (fun j : Fin (p.2 + 1) ↦ fun ω ↦ thresholdPredictionSet V (qHat p.1 (p.2 + 1) ω)
            (fun ℓ : Fin (p.2 + 1) ↦ (Z p.1 (p.2 + 1) (Fin.natAdd p.1 ℓ) ω).1) j) 0))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 ((P[|{z : 𝒳 × 𝒴 | τ ≤ f z.1}]).real {z : 𝒳 × 𝒴 | qStar < V z.1 z.2})) := by
  have : IsProbabilityMeasure P :=
    (hMap 0 1 0) ▸
      (Measure.isProbabilityMeasure_map_iff (hMeasZ 0 1 0).aemeasurable).mpr inferInstance
  let dt : (p : ℕ × ℕ) → Ω → Fin p.2 → 𝒳 := fun p ω j ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1
  let Shatω : (p : ℕ × ℕ) → Ω → Finset (Fin p.2) := fun p ω ↦
    Shat p.1 p.2 (fun i : Fin p.1 ↦ Z p.1 p.2 (Fin.castAdd p.2 i) ω) (dt p ω)
  let Sstarω : (p : ℕ × ℕ) → Ω → Finset (Fin p.2) := fun p ω ↦ thresholdSelectionSet f τ (dt p ω)
  let Yω : (p : ℕ × ℕ) → Fin p.2 → Ω → 𝒴 := fun p j ω ↦ (Z p.1 p.2 (Fin.natAdd p.1 j) ω).2
  let Chatω : (p : ℕ × ℕ) → Fin p.2 → Ω → Set 𝒴 :=
    fun p j ω ↦ thresholdPredictionSet V (qHat p.1 p.2 ω) (dt p ω) j
  let Mω : (p : ℕ × ℕ) → Ω → Finset (Fin p.2) := fun p ω ↦
    @Finset.filter (Fin p.2) (fun j ↦ qHat p.1 p.2 ω < V (dt p ω j) (Yω p j ω))
      (Classical.decPred _) Finset.univ
  have hMeasShat : ∀ p, Measurable (Shatω p) := fun p ↦
    (hMeasS p.1 p.2).comp ((Measurable.of_eval fun i ↦ hMeasZ p.1 p.2 _).prodMk
      (Measurable.of_eval fun j ↦ measurable_fst.comp (hMeasZ p.1 p.2 _)))
  have hMeasSstar : ∀ p, Measurable (Sstarω p) := fun p ↦
    (measurable_thresholdSelectionSet hMeasF τ).comp
      (Measurable.of_eval fun j ↦ measurable_fst.comp (hMeasZ p.1 p.2 _))
  have hMeasMis : ∀ p (j : Fin p.2), MeasurableSet (miscoverageEvent (Yω p) (Chatω p) j) := by
    intro p j
    have hV : Measurable (fun ω ↦ V (dt p ω j) (Yω p j ω)) :=
      hMeasV.comp ((measurable_fst.comp (hMeasZ p.1 p.2 _)).prodMk
        (measurable_snd.comp (hMeasZ p.1 p.2 _)))
    simpa [miscoverageEvent_def, Chatω, Yω, dt, mem_thresholdPredictionSet_iff, not_le] using
      measurableSet_lt (hMeasQ p.1 p.2) hV
  have hfcp_eq : ∀ (Sω : (p : ℕ × ℕ) → Ω → Finset (Fin p.2)) (p : ℕ × ℕ) (ω : Ω),
      fcp (Sω p) (Yω p) (Chatω p) ω = (#(Sω p ω ∩ Mω p ω) : ℝ) / max (#(Sω p ω) : ℝ) 1 := by
    intro Sω p ω
    rw [fcp_def]
    congr 1
    have hcard : (#(Sω p ω ∩ Mω p ω) : ℝ) =
        ∑ j : Fin p.2, if j ∈ Sω p ω ∩ Mω p ω then (1 : ℝ) else 0 := by
      symm; rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hcard]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ Sω p ω ∧ qHat p.1 p.2 ω < V (dt p ω j) (Yω p j ω)
    · have hm1 : ω ∈ selectionEvent (Sω p) j ∩ miscoverageEvent (Yω p) (Chatω p) j :=
        ⟨hj.1, by simpa [miscoverageEvent_def, Chatω, not_le] using hj.2⟩
      have hm2 : j ∈ Sω p ω ∩ Mω p ω := Finset.mem_inter.mpr ⟨hj.1, by simp [Mω, hj.2]⟩
      rw [Set.indicator_of_mem hm1, ite_eq_left_iff.mpr fun h ↦ (h hm2).elim]
    · have hn1 : ω ∉ selectionEvent (Sω p) j ∩ miscoverageEvent (Yω p) (Chatω p) j :=
        fun ⟨h1, h2⟩ ↦ hj ⟨h1, by simpa [miscoverageEvent_def, Chatω, not_le] using h2⟩
      have hn2 : j ∉ Sω p ω ∩ Mω p ω := fun h ↦ by
        rw [Finset.mem_inter] at h; exact hj ⟨h.1, by simpa [Mω] using h.2⟩
      rw [Set.indicator_of_notMem hn1, ite_eq_right_iff.mpr fun h ↦ (hn2 h).elim]
  have hMeasFcp : ∀ (Sω : (p : ℕ × ℕ) → Ω → Finset (Fin p.2)),
      (∀ p, Measurable (Sω p)) → ∀ p, Measurable (fcp (Sω p) (Yω p) (Chatω p)) := fun Sω hS p ↦ by
    change Measurable fun ω ↦ fcp (Sω p) (Yω p) (Chatω p) ω
    simp_rw [fcp_def]
    exact Measurable.div (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.indicator ((measurableSet_selectionEvent (hS p) j).inter (hMeasMis p j)))
      ((measurable_card_finset (hS p)).max measurable_const)
  let pSel : ℝ := P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1}
  let G : ℝ → ℝ := fun t ↦ P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ t < V z.1 z.2}
  have hFcr : Filter.Tendsto (fun p : ℕ × ℕ ↦ fcr μ (Shatω p) (Yω p) (Chatω p))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (G qStar / pSel)) := by
    have hDiff_inMeas : TendstoInMeasure μ
        (fun p ω ↦ fcp (Shatω p) (Yω p) (Chatω p) ω - fcp (Sstarω p) (Yω p) (Chatω p) ω)
        (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ (0 : ℝ)) := by
      rw [tendstoInMeasure_iff_measureReal_dist] at hApprox ⊢; intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hApprox (ε / 2) (half_pos hε)) (fun _ ↦ measureReal_nonneg) fun p ↦ ?_
      refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
      rw [abs_of_nonneg (relSymmDiff_nonneg _ _)]
      have hb := abs_fcp_sub_le_two_mul_relSymmDiff (Shatω p ω) (Sstarω p ω) (Mω p ω)
      rw [← hfcp_eq Shatω p ω, ← hfcp_eq Sstarω p ω] at hb; linarith
    have hDiff_zero : Filter.Tendsto (fun p : ℕ × ℕ ↦ fcr μ (Shatω p) (Yω p) (Chatω p) -
          fcr μ (Sstarω p) (Yω p) (Chatω p)) (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
      have hIntDiff := tendsto_integral_of_tendstoInMeasure zero_le_one
        (fun p ↦ (hMeasFcp Shatω hMeasShat p).sub (hMeasFcp Sstarω hMeasSstar p))
        (Filter.Eventually.of_forall fun p ω ↦ by
          dsimp only [Pi.sub_apply]
          rw [sub_zero, abs_sub_le_iff]
          exact ⟨by linarith [fcp_le_one (Shatω p) (Yω p) (Chatω p) ω,
              fcp_nonneg (Sstarω p) (Yω p) (Chatω p) ω],
            by linarith [fcp_nonneg (Shatω p) (Yω p) (Chatω p) ω,
              fcp_le_one (Sstarω p) (Yω p) (Chatω p) ω]⟩) hDiff_inMeas
      refine hIntDiff.congr fun p ↦ ?_
      have hInt1 := Integrable.mono' (integrable_const (μ := μ) (1 : ℝ))
        (hMeasFcp Shatω hMeasShat p).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (fcp_nonneg _ _ _ _)]; exact fcp_le_one _ _ _ _)
      have hInt2 := Integrable.mono' (integrable_const (μ := μ) (1 : ℝ))
        (hMeasFcp Sstarω hMeasSstar p).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (fcp_nonneg _ _ _ _)]; exact fcp_le_one _ _ _ _)
      change ∫ ω, fcp (Shatω p) (Yω p) (Chatω p) ω - fcp (Sstarω p) (Yω p) (Chatω p) ω ∂μ =
        fcr μ (Shatω p) (Yω p) (Chatω p) - fcr μ (Sstarω p) (Yω p) (Chatω p)
      rw [fcr_def, fcr_def]
      exact integral_sub hInt1 hInt2
    have hD_lim : TendstoInMeasure μ
        (fun p : ℕ × ℕ ↦ fun ω ↦ max (#(Sstarω p ω) : ℝ) 1 / (p.2 : ℝ))
        (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ pSel) := by
      have hS_lim := tendstoInMeasure_card_thresholdSelectionSet_div hMeasZ hMap hIndep hMeasF τ
      rw [tendstoInMeasure_iff_measureReal_dist] at hS_lim ⊢; intro ε hε
      have hsnd : Filter.Tendsto (Prod.snd : ℕ × ℕ → ℕ)
          (Filter.atTop ×ˢ Filter.atTop) Filter.atTop := Filter.tendsto_snd
      have hm1 : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop, (2 / ε : ℝ) < (p.2 : ℝ) :=
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hsnd)
          (Filter.eventually_gt_atTop (2 / ε : ℝ))
      have hm2 : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop, 1 ≤ p.2 :=
        hsnd (Filter.eventually_ge_atTop 1)
      have hm_large := hm1.and hm2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hS_lim (ε / 2) (half_pos hε)) (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hm_large] with p ⟨hp_big, hp1⟩
      refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)
      simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
      have hp_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hp1
      have hinv_lt : (1 : ℝ) / (p.2 : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ hp_pos]; linarith [(div_lt_iff₀ hε).mp hp_big]
      have hdiff_le : |max (#(Sstarω p ω) : ℝ) 1 / (p.2 : ℝ) - pSel| ≤
          |(#(Sstarω p ω) : ℝ) / (p.2 : ℝ) - pSel| + (1 : ℝ) / (p.2 : ℝ) := by
        rcases le_total (#(Sstarω p ω) : ℝ) 1 with hle | hle
        · rw [max_eq_right hle]
          have hgap : |1 / (p.2 : ℝ) - (#(Sstarω p ω) : ℝ) / (p.2 : ℝ)| ≤ 1 / (p.2 : ℝ) := by
            rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right hle hp_pos.le)),
              div_sub_div_same]
            exact div_le_div_of_nonneg_right
              (by linarith [Nat.cast_nonneg (α := ℝ) (#(Sstarω p ω))]) hp_pos.le
          linarith [abs_sub_le (1 / (p.2 : ℝ)) ((#(Sstarω p ω) : ℝ) / (p.2 : ℝ)) pSel]
        · rw [max_eq_left hle]; linarith [show (0 : ℝ) ≤ 1 / (p.2 : ℝ) by positivity]
      linarith
    have hT_lim := tendstoInMeasure_thresholdTailAvg hMeasZ hMap hIndep hMeasF τ hMeasV hqHat hCont
    have hfcpStar_lim : TendstoInMeasure μ (fun p ↦ fcp (Sstarω p) (Yω p) (Chatω p))
        (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ G qStar / pSel) := by
      have hG_le_pSel : G qStar ≤ pSel := measureReal_mono fun z hz ↦ hz.1
      have hdiv := tendstoInMeasure_div_const measureReal_nonneg hG_le_pSel hPos hT_lim hD_lim
      refine hdiv.congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards [Filter.tendsto_snd (Filter.eventually_ge_atTop 1)] with p hp
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hp_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hp
      dsimp only
      rw [hfcp_eq Sstarω p ω, div_div_div_cancel_right₀ hp_pos.ne']; congr 1; classical
      have hfilt : Sstarω p ω ∩ Mω p ω = Finset.univ.filter fun j : Fin p.2 ↦
          τ ≤ f (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1 ∧ qHat p.1 p.2 ω <
            V (Z p.1 p.2 (Fin.natAdd p.1 j) ω).1 (Z p.1 p.2 (Fin.natAdd p.1 j) ω).2 := by
        ext j; simp [Sstarω, Mω, dt, Yω]
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    have hStar_lim := tendsto_integral_of_tendstoInMeasure zero_le_one
      (hMeasFcp Sstarω hMeasSstar) (Filter.Eventually.of_forall fun p ω ↦ by
        have h01 : 0 ≤ G qStar / pSel ∧ G qStar / pSel ≤ 1 :=
          ⟨div_nonneg measureReal_nonneg hPos.le,
            (div_le_one hPos).mpr (measureReal_mono fun z hz ↦ hz.1)⟩
        rw [abs_sub_le_iff]
        exact ⟨by linarith [fcp_le_one (Sstarω p) (Yω p) (Chatω p) ω, h01.1],
          by linarith [fcp_nonneg (Sstarω p) (Yω p) (Chatω p) ω, h01.2]⟩) hfcpStar_lim
    have hsum : (fun p ↦ (fcr μ (Shatω p) (Yω p) (Chatω p) - fcr μ (Sstarω p) (Yω p) (Chatω p)) +
        fcr μ (Sstarω p) (Yω p) (Chatω p)) = fun p ↦ fcr μ (Shatω p) (Yω p) (Chatω p) := by
      ext p; ring
    rw [← hsum, show G qStar / pSel = 0 + G qStar / pSel by ring]
    exact hDiff_zero.add hStar_lim
  have hCond : Filter.Tendsto (fun p : ℕ × ℕ ↦ (μ[|selectionEvent (Shatω (p.1, p.2 + 1)) 0]).real
        (miscoverageEvent (Yω (p.1, p.2 + 1)) (Chatω (p.1, p.2 + 1)) 0))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (G qStar / pSel)) := by
    let shift : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 + 1)
    have hshift : Filter.Tendsto shift (Filter.atTop ×ˢ Filter.atTop)
        (Filter.atTop ×ˢ Filter.atTop) :=
      Filter.tendsto_fst.prodMk ((Filter.tendsto_add_atTop_nat 1).comp Filter.tendsto_snd)
    have hSymmZero : Filter.Tendsto (fun p : ℕ × ℕ ↦ μ.real (selectionEvent
          (fun ω ↦ symmDiff (Shatω (shift p) ω) (Sstarω (shift p) ω)) 0))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
      have hInt := (tendsto_integral_card_symmDiff_div_zero hMeasZ hMeasF τ Shat hMeasS
        hApprox).comp hshift
      refine hInt.congr fun p ↦ (measureReal_selectionEvent_eq_integral_card_div
        (hMeasZ p.1 (p.2 + 1)) (hMap p.1 (p.2 + 1)) (hIndep p.1 (p.2 + 1))
        (fun dc dt' ↦ symmDiff (Shat p.1 (p.2 + 1) dc dt') (thresholdSelectionSet f τ dt'))
        (fun j ↦ by
          let R₁ : (Fin p.1 → 𝒳 × 𝒴) × (Fin (p.2 + 1) → 𝒳) → Finset (Fin (p.2 + 1)) :=
            Function.uncurry (Shat p.1 (p.2 + 1))
          let R₂ : (Fin p.1 → 𝒳 × 𝒴) × (Fin (p.2 + 1) → 𝒳) → Finset (Fin (p.2 + 1)) :=
            fun q ↦ thresholdSelectionSet f τ q.2
          have hA : MeasurableSet (selectionEvent R₁ j) :=
            measurableSet_selectionEvent (hMeasS p.1 (p.2 + 1)) j
          have hB : MeasurableSet (selectionEvent R₂ j) :=
            measurableSet_selectionEvent
              ((measurable_thresholdSelectionSet hMeasF τ).comp measurable_snd) j
          have heq : {q : (Fin p.1 → 𝒳 × 𝒴) × (Fin (p.2 + 1) → 𝒳) |
              j ∈ symmDiff (R₁ q) (R₂ q)} =
              (selectionEvent R₁ j \ selectionEvent R₂ j) ∪
              (selectionEvent R₂ j \ selectionEvent R₁ j) := by
            ext q; simp [selectionEvent_def, Finset.mem_symmDiff]
          change MeasurableSet {q : (Fin p.1 → 𝒳 × 𝒴) × (Fin (p.2 + 1) → 𝒳) |
            j ∈ symmDiff (R₁ q) (R₂ q)}
          rw [heq]; exact (hA.diff hB).union (hB.diff hA))
        ((hEquiv p.1 (p.2 + 1)).symmDiff (isTestPermEquivariant_thresholdSelectionSet f τ))).symm
    have hSelStar : ∀ p : ℕ × ℕ, μ.real (selectionEvent (Sstarω (shift p)) 0) = pSel := fun p ↦ by
      have hA : MeasurableSet {z : 𝒳 × 𝒴 | τ ≤ f z.1} :=
        (hMeasF.comp measurable_fst) measurableSet_Ici
      have hpre : selectionEvent (Sstarω (shift p)) 0 =
          Z p.1 (p.2 + 1) (Fin.natAdd p.1 0) ⁻¹' {z : 𝒳 × 𝒴 | τ ≤ f z.1} := by
        ext ω; simp [Sstarω, dt, shift, selectionEvent_def]
      rw [hpre, ← map_measureReal_apply (hMeasZ p.1 (p.2 + 1) _) hA, hMap p.1 (p.2 + 1) _]
    have hDen : Filter.Tendsto (fun p : ℕ × ℕ ↦ μ.real (selectionEvent (Shatω (shift p)) 0))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 pSel) := by
      rw [Metric.tendsto_nhds] at hSymmZero ⊢; intro ε hε
      filter_upwards [hSymmZero ε hε] with p hp
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hp
      have h1 : selectionEvent (Shatω (shift p)) 0 ⊆ selectionEvent (Sstarω (shift p)) 0 ∪
          selectionEvent (fun ω ↦ symmDiff (Shatω (shift p) ω) (Sstarω (shift p) ω)) 0 :=
        fun ω hω ↦ by
          by_cases h2 : ω ∈ selectionEvent (Sstarω (shift p)) 0
          · exact Or.inl h2
          · exact Or.inr (Finset.mem_symmDiff.mpr (Or.inl ⟨hω, h2⟩))
      have h2 : selectionEvent (Sstarω (shift p)) 0 ⊆ selectionEvent (Shatω (shift p)) 0 ∪
          selectionEvent (fun ω ↦ symmDiff (Shatω (shift p) ω) (Sstarω (shift p) ω)) 0 :=
        fun ω hω ↦ by
          by_cases h1' : ω ∈ selectionEvent (Shatω (shift p)) 0
          · exact Or.inl h1'
          · exact Or.inr (Finset.mem_symmDiff.mpr (Or.inr ⟨hω, h1'⟩))
      have hm1 := (measureReal_mono h1 (measure_ne_top μ _)).trans (measureReal_union_le _ _)
      have hm2 := (measureReal_mono h2 (measure_ne_top μ _)).trans (measureReal_union_le _ _)
      rw [hSelStar p] at hm1 hm2
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hNum : Filter.Tendsto (fun p : ℕ × ℕ ↦ μ.real (selectionEvent (Shatω (shift p)) 0 ∩
          miscoverageEvent (Yω (shift p)) (Chatω (shift p)) 0))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (G qStar)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousAt_iff.mp hCont (ε / 4) (by positivity)
      let u : ℝ := qStar + δ / 2; let l : ℝ := qStar - δ / 2
      have hGu : |G u - G qStar| < ε / 4 := hGδ (by
        rw [Real.dist_eq, show u - qStar = δ / 2 by ring, abs_of_pos (half_pos hδ)]; linarith)
      have hGl : |G l - G qStar| < ε / 4 := hGδ (by
        rw [Real.dist_eq, show l - qStar = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
        linarith)
      have hq_ev : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop,
          μ.real {ω | δ / 2 ≤ |qHat p.1 (p.2 + 1) ω - qStar|} < ε / 4 := by
        have hq_lim := ((tendstoInMeasure_iff_measureReal_dist.mp hqHat) (δ / 2)
          (half_pos hδ)).comp hshift
        filter_upwards [Metric.tendsto_nhds.mp hq_lim (ε / 4) (by positivity)] with p hp
        simpa only [Function.comp_apply, shift, Real.dist_eq, sub_zero,
          abs_of_nonneg measureReal_nonneg] using hp
      have hSymm_ev : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop,
          μ.real (selectionEvent
            (fun ω ↦ symmDiff (Shatω (shift p) ω) (Sstarω (shift p) ω)) 0) < ε / 4 := by
        filter_upwards [Metric.tendsto_nhds.mp hSymmZero (ε / 4) (by positivity)] with p hp
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hp
      filter_upwards [hq_ev, hSymm_ev] with p hqp hsp
      let z0 := Z p.1 (p.2 + 1) (Fin.natAdd p.1 0)
      let A₀ : Set Ω :=
        selectionEvent (Shatω (shift p)) 0 ∩ miscoverageEvent (Yω (shift p)) (Chatω (shift p)) 0
      let B₀ : Set Ω := {ω | τ ≤ f (z0 ω).1 ∧ qStar < V (z0 ω).1 (z0 ω).2}
      have hB₀_meas : μ.real B₀ = G qStar := by
        have hGset : MeasurableSet {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ qStar < V z.1 z.2} :=
          ((hMeasF.comp measurable_fst) measurableSet_Ici).inter
            (measurableSet_lt measurable_const hMeasV)
        have hpre : B₀ = z0 ⁻¹' {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ qStar < V z.1 z.2} := rfl
        rw [hpre, ← map_measureReal_apply (hMeasZ p.1 (p.2 + 1) _) hGset, hMap p.1 (p.2 + 1) _]
      let E_q : Set Ω := {ω | δ / 2 ≤ |qHat p.1 (p.2 + 1) ω - qStar|}
      let E_band : Set Ω :=
        {ω | τ ≤ f (z0 ω).1 ∧ l < V (z0 ω).1 (z0 ω).2 ∧ V (z0 ω).1 (z0 ω).2 ≤ u}
      let E_symm : Set Ω :=
        selectionEvent (fun ω ↦ symmDiff (Shatω (shift p) ω) (Sstarω (shift p) ω)) 0
      have hband_le : μ.real E_band < ε / 2 := by
        have hM_u : MeasurableSet {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ u < V z.1 z.2} :=
          ((hMeasF.comp measurable_fst) measurableSet_Ici).inter
            (measurableSet_lt measurable_const hMeasV)
        have hM_l : MeasurableSet {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ l < V z.1 z.2} :=
          ((hMeasF.comp measurable_fst) measurableSet_Ici).inter
            (measurableSet_lt measurable_const hMeasV)
        have hdiff_set : {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ l < V z.1 z.2} \
            {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ u < V z.1 z.2} =
            {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ l < V z.1 z.2 ∧ V z.1 z.2 ≤ u} := by
          ext z; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
          exact ⟨fun ⟨⟨hf, hl⟩, hu⟩ ↦ ⟨hf, hl, hu hf⟩, fun ⟨hf, hl, hu⟩ ↦ ⟨⟨hf, hl⟩, fun _ ↦ hu⟩⟩
        have hsub_lu : {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ u < V z.1 z.2} ⊆
            {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ l < V z.1 z.2} := fun z ⟨hf, hu⟩ ↦
          ⟨hf, lt_of_le_of_lt (show l ≤ u by dsimp [l, u]; linarith) hu⟩
        have hM_band := hdiff_set ▸ hM_l.diff hM_u
        have hpre : E_band = z0 ⁻¹' {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ l < V z.1 z.2 ∧ V z.1 z.2 ≤ u} := rfl
        rw [hpre, ← map_measureReal_apply (hMeasZ p.1 (p.2 + 1) _) hM_band, hMap p.1 (p.2 + 1) _,
          ← hdiff_set, measureReal_sdiff hsub_lu hM_u]
        rw [abs_lt] at hGu hGl; change G l - G u < ε / 2; linarith
      have hAB_sub : A₀ ⊆ B₀ ∪ (E_symm ∪ E_q ∪ E_band) := fun ω hω ↦ by
        by_cases hB : ω ∈ B₀
        · exact Or.inl hB
        · right
          have hq_lt_V : qHat p.1 (p.2 + 1) ω < V (z0 ω).1 (z0 ω).2 := by
            simpa [A₀, miscoverageEvent_def, Chatω, Yω, dt, shift, z0, not_le] using hω.2
          by_cases h0_Sstar : 0 ∈ Sstarω (shift p) ω
          · have hfτ : τ ≤ f (z0 ω).1 := by simpa [Sstarω, dt, shift, z0] using h0_Sstar
            have hV_le_q : V (z0 ω).1 (z0 ω).2 ≤ qStar := not_lt.mp fun hgt ↦ hB ⟨hfτ, hgt⟩
            by_cases hq_far : δ / 2 ≤ |qHat p.1 (p.2 + 1) ω - qStar|
            · exact Or.inl (Or.inr hq_far)
            · rw [not_le, abs_lt] at hq_far
              exact Or.inr ⟨hfτ, by dsimp [l]; linarith, by dsimp [u]; linarith⟩
          · exact Or.inl (Or.inl (Finset.mem_symmDiff.mpr (Or.inl ⟨hω.1, h0_Sstar⟩)))
      have hBA_sub : B₀ ⊆ A₀ ∪ (E_symm ∪ E_q ∪ E_band) := fun ω hω ↦ by
        by_cases hA : ω ∈ A₀
        · exact Or.inl hA
        · right
          have h0_Sstar : 0 ∈ Sstarω (shift p) ω := by simpa [Sstarω, dt, shift, z0] using hω.1
          by_cases h0_Shat : 0 ∈ Shatω (shift p) ω
          · have hV_le_qhat : V (z0 ω).1 (z0 ω).2 ≤ qHat p.1 (p.2 + 1) ω := not_lt.mp fun hlt ↦
              hA ⟨h0_Shat, by simpa [miscoverageEvent_def, Chatω, Yω, dt, shift, z0,
                not_le] using hlt⟩
            by_cases hq_far : δ / 2 ≤ |qHat p.1 (p.2 + 1) ω - qStar|
            · exact Or.inl (Or.inr hq_far)
            · rw [not_le, abs_lt] at hq_far
              exact Or.inr ⟨hω.1, by dsimp [l]; linarith [hω.2, hδ], by dsimp [u]; linarith⟩
          · exact Or.inl (Or.inl (Finset.mem_symmDiff.mpr (Or.inr ⟨h0_Sstar, h0_Shat⟩)))
      have hE_lt : μ.real (E_symm ∪ E_q ∪ E_band) < ε := by
        linarith [measureReal_union_le (μ := μ) (E_symm ∪ E_q) E_band,
          measureReal_union_le (μ := μ) E_symm E_q]
      have hm1 := (measureReal_mono hAB_sub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
      have hm2 := (measureReal_mono hBA_sub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
      rw [Real.dist_eq, ← hB₀_meas, abs_lt]; constructor <;> linarith
    refine (hNum.div hDen hPos.ne').congr fun p ↦ ?_
    have hms := measurableSet_selectionEvent (hMeasShat (shift p)) 0
    dsimp only [Pi.div_apply, shift] at hms ⊢
    rw [measureReal_def, measureReal_def, measureReal_def, cond_apply hms, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_inv_mul]
  rw [cond_tail_measureReal_eq_div P f hMeasF V τ qStar]
  exact ⟨hFcr, hCond⟩

/-- **Appendix E.1, Lemma 1** (`\label{lem:scc_fcr}`, `appendix.tex:2345-2361`), i.i.d. sequence
form with continuity at `q^*`. -/
theorem tendsto_fcr_and_condMiscoverage_eq
    {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (𝒳 × 𝒴)}
    {Z : ℕ → Ω → 𝒳 × 𝒴} (hMeasZ : ∀ i, Measurable (Z i)) (hMap : ∀ i, μ.map (Z i) = P)
    (hIndep : iIndepFun Z μ) {f : 𝒳 → ℝ} (hMeasF : Measurable f) {τ : ℝ}
    {V : 𝒳 → 𝒴 → ℝ} (hMeasV : Measurable (Function.uncurry V))
    (hPos : 0 < P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1})
    (Shat : (n m : ℕ) → (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (hEquiv : ∀ n m, IsTestPermEquivariant (Shat n m))
    (hMeasS : ∀ n m, Measurable (Function.uncurry (Shat n m)))
    (hApprox : TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦ relSymmDiff
        (Shat p.1 p.2 (fun i : Fin p.1 ↦ Z i.1 ω) (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1))
        (thresholdSelectionSet f τ (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1)))
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ (0 : ℝ)))
    (qHat : ℕ → ℕ → Ω → ℝ) (hMeasQ : ∀ n m, Measurable (qHat n m)) {qStar : ℝ}
    (hqHat : TendstoInMeasure μ (fun p : ℕ × ℕ ↦ qHat p.1 p.2)
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ qStar))
    (hCont : ContinuousAt
      (fun t : ℝ ↦ P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ t < V z.1 z.2}) qStar) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ fcr μ
        (fun ω ↦ Shat p.1 p.2 (fun i : Fin p.1 ↦ Z i.1 ω)
          (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1))
        (fun j : Fin p.2 ↦ fun ω ↦ (Z (p.1 + j.1) ω).2)
        (fun j : Fin p.2 ↦ fun ω ↦ thresholdPredictionSet V (qHat p.1 p.2 ω)
          (fun ℓ : Fin p.2 ↦ (Z (p.1 + ℓ.1) ω).1) j))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 ((P[|{z : 𝒳 × 𝒴 | τ ≤ f z.1}]).real {z : 𝒳 × 𝒴 | qStar < V z.1 z.2})) ∧
    Filter.Tendsto (fun p : ℕ × ℕ ↦ (μ[|selectionEvent (fun ω ↦ Shat p.1 (p.2 + 1)
          (fun i : Fin p.1 ↦ Z i.1 ω) (fun j : Fin (p.2 + 1) ↦ (Z (p.1 + j.1) ω).1)) 0]).real
        (miscoverageEvent (fun j : Fin (p.2 + 1) ↦ fun ω ↦ (Z (p.1 + j.1) ω).2)
          (fun j : Fin (p.2 + 1) ↦ fun ω ↦ thresholdPredictionSet V (qHat p.1 (p.2 + 1) ω)
            (fun ℓ : Fin (p.2 + 1) ↦ (Z (p.1 + ℓ.1) ω).1) j) 0))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 ((P[|{z : 𝒳 × 𝒴 | τ ≤ f z.1}]).real {z : 𝒳 × 𝒴 | qStar < V z.1 z.2})) :=
  tendsto_fcr_and_condMiscoverage_eq_triangular (fun _ _ k ↦ Z k.1)
    (fun _ _ k ↦ hMeasZ k.1) (fun _ _ k ↦ hMap k.1)
    (fun _ _ ↦ hIndep.precomp Fin.val_injective) hMeasF hMeasV hPos Shat hEquiv hMeasS
    hApprox qHat hMeasQ hqHat hCont

/-- **Appendix E.1, Lemma 1** (`\label{lem:scc_fcr}`, `appendix.tex:2345-2361`), global
continuity form matching `appendix.tex:2353`. -/
theorem tendsto_fcr_and_condMiscoverage_eq_of_continuous
    {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (𝒳 × 𝒴)}
    {Z : ℕ → Ω → 𝒳 × 𝒴} (hMeasZ : ∀ i, Measurable (Z i)) (hMap : ∀ i, μ.map (Z i) = P)
    (hIndep : iIndepFun Z μ) {f : 𝒳 → ℝ} (hMeasF : Measurable f) {τ : ℝ}
    {V : 𝒳 → 𝒴 → ℝ} (hMeasV : Measurable (Function.uncurry V))
    (hPos : 0 < P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1})
    (Shat : (n m : ℕ) → (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (hEquiv : ∀ n m, IsTestPermEquivariant (Shat n m))
    (hMeasS : ∀ n m, Measurable (Function.uncurry (Shat n m)))
    (hApprox : TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦ relSymmDiff
        (Shat p.1 p.2 (fun i : Fin p.1 ↦ Z i.1 ω) (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1))
        (thresholdSelectionSet f τ (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1)))
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ (0 : ℝ)))
    (qHat : ℕ → ℕ → Ω → ℝ) (hMeasQ : ∀ n m, Measurable (qHat n m)) {qStar : ℝ}
    (hqHat : TendstoInMeasure μ (fun p : ℕ × ℕ ↦ qHat p.1 p.2)
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ qStar))
    (hCont : Continuous (fun t : ℝ ↦ P.real {z : 𝒳 × 𝒴 | τ ≤ f z.1 ∧ t < V z.1 z.2})) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ fcr μ
        (fun ω ↦ Shat p.1 p.2 (fun i : Fin p.1 ↦ Z i.1 ω)
          (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1))
        (fun j : Fin p.2 ↦ fun ω ↦ (Z (p.1 + j.1) ω).2)
        (fun j : Fin p.2 ↦ fun ω ↦ thresholdPredictionSet V (qHat p.1 p.2 ω)
          (fun ℓ : Fin p.2 ↦ (Z (p.1 + ℓ.1) ω).1) j))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 ((P[|{z : 𝒳 × 𝒴 | τ ≤ f z.1}]).real {z : 𝒳 × 𝒴 | qStar < V z.1 z.2})) ∧
    Filter.Tendsto (fun p : ℕ × ℕ ↦ (μ[|selectionEvent (fun ω ↦ Shat p.1 (p.2 + 1)
          (fun i : Fin p.1 ↦ Z i.1 ω) (fun j : Fin (p.2 + 1) ↦ (Z (p.1 + j.1) ω).1)) 0]).real
        (miscoverageEvent (fun j : Fin (p.2 + 1) ↦ fun ω ↦ (Z (p.1 + j.1) ω).2)
          (fun j : Fin (p.2 + 1) ↦ fun ω ↦ thresholdPredictionSet V (qHat p.1 (p.2 + 1) ω)
            (fun ℓ : Fin (p.2 + 1) ↦ (Z (p.1 + ℓ.1) ω).1) j) 0))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 ((P[|{z : 𝒳 × 𝒴 | τ ≤ f z.1}]).real {z : 𝒳 × 𝒴 | qStar < V z.1 z.2})) :=
  tendsto_fcr_and_condMiscoverage_eq hMeasZ hMap hIndep hMeasF hMeasV hPos Shat hEquiv hMeasS
    hApprox qHat hMeasQ hqHat hCont.continuousAt

end MainTheorem

/-! ### Non-degenerate i.i.d. `Uniform(0, 1)` joint-hypothesis witness -/

section Witness

private lemma uniformZeroOne_measureReal_Ioi (t : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).real {x : ℝ | t < x} = max 0 (min 1 (1 - t)) := by
  rw [Measure.real, TauCeti.Probability.uniformMeasure_apply,
    show (ENNReal.ofReal (1 - 0))⁻¹ = 1 by norm_num, one_mul]
  change (volume (Set.Ioi t ∩ Set.Ioc 0 1)).toReal = max 0 (min 1 (1 - t))
  rcases le_or_gt t 0 with ht0 | ht0
  · have hi : Set.Ioi t ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 1 :=
      Set.ext fun x ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨ht0.trans_lt h.1, h⟩⟩
    rw [hi, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num),
      min_eq_left (by linarith), max_eq_right (by norm_num)]; norm_num
  · rcases le_or_gt t 1 with ht1 | ht1
    · have hi : Set.Ioi t ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc t 1 :=
        Set.ext fun x ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨ht0.trans h.1, h.2⟩⟩⟩
      rw [hi, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
        min_eq_right (by linarith), max_eq_right (sub_nonneg.mpr ht1)]
    · have hi : Set.Ioi t ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false, not_and]; intro hx _ h1; linarith
      rw [hi, measure_empty, ENNReal.toReal_zero, min_eq_right (by linarith),
        max_eq_left (by linarith)]

private lemma uniformZeroOne_measureReal_Ici_half :
    (TauCeti.Probability.uniformMeasure 0 1).real {x : ℝ | (1 / 2 : ℝ) ≤ x} = 1 / 2 := by
  rw [Measure.real, TauCeti.Probability.uniformMeasure_apply,
    show (ENNReal.ofReal (1 - 0))⁻¹ = 1 by norm_num, one_mul]
  have hi : Set.Ici (1 / 2 : ℝ) ∩ Set.Ioc 0 1 = Set.Icc (1 / 2 : ℝ) 1 :=
    Set.ext fun x ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨by linarith [h.1], h.2⟩⟩⟩
  change (volume (Set.Ici (1 / 2 : ℝ) ∩ Set.Ioc 0 1)).toReal = 1 / 2
  rw [hi, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num

private lemma tendsto_one_half_add_inv_nat_prod :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ (1 / 2 : ℝ) + 1 / ((p.1 : ℝ) + (p.2 : ℝ) + 1))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (1 / 2 : ℝ)) := by
  have hden : Filter.Tendsto (fun p : ℕ × ℕ ↦ (p.1 : ℝ) + (p.2 : ℝ) + 1)
      (Filter.atTop ×ˢ Filter.atTop) Filter.atTop :=
    Filter.tendsto_atTop_mono
      (fun p ↦ by simp only [Function.comp_apply]; linarith [Nat.cast_nonneg (α := ℝ) p.2])
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp Filter.tendsto_fst)
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
    (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hden)

/-- Non-degenerate joint witness for Lemma 1 (`exists_asymptoticFCR_witness`): on an i.i.d.
product `Uniform(0, 1) × Uniform(0, 1)` sequence `Z_i = (X_i, Y_i)` with `f(x) = x`,
`τ = 1 / 2`, `V(x, y) = y`, `qHat n m = 1 / 2 + 1 / (n + m + 1)`, `q^* = 1 / 2`, and
`Shat = thresholdSelectionSet id (1 / 2)`, all hypotheses hold and both `FCR` and conditional
miscoverage converge to `1 / 2`. -/
theorem exists_asymptoticFCR_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : Measure (ℝ × ℝ)) (Z : ℕ → Ω → ℝ × ℝ)
      (Shat : (n m : ℕ) → (Fin n → ℝ × ℝ) → (Fin m → ℝ) → Finset (Fin m))
      (qHat : ℕ → ℕ → Ω → ℝ),
      (∀ i, Measurable (Z i)) ∧ (∀ i, μ.map (Z i) = P) ∧ iIndepFun Z μ ∧
      0 < P.real {z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1} ∧
      (∀ n m, IsTestPermEquivariant (Shat n m)) ∧
      (∀ n m, Measurable (Function.uncurry (Shat n m))) ∧
      TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦ relSymmDiff
          (Shat p.1 p.2 (fun i : Fin p.1 ↦ Z i.1 ω) (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1))
          (thresholdSelectionSet id (1 / 2) (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1)))
        (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ (0 : ℝ)) ∧
      (∀ n m, Measurable (qHat n m)) ∧
      TendstoInMeasure μ (fun p : ℕ × ℕ ↦ qHat p.1 p.2)
        (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ (1 / 2 : ℝ)) ∧
      Continuous (fun t : ℝ ↦ P.real {z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1 ∧ t < z.2}) ∧
      (P[|{z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1}]).real {z : ℝ × ℝ | (1 / 2 : ℝ) < z.2} = 1 / 2 ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ fcr μ
          (fun ω ↦ Shat p.1 p.2 (fun i : Fin p.1 ↦ Z i.1 ω)
            (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1))
          (fun j : Fin p.2 ↦ fun ω ↦ (Z (p.1 + j.1) ω).2)
          (fun j : Fin p.2 ↦ fun ω ↦ thresholdPredictionSet (fun _ y ↦ y) (qHat p.1 p.2 ω)
            (fun ℓ : Fin p.2 ↦ (Z (p.1 + ℓ.1) ω).1) j))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (1 / 2 : ℝ)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ (μ[|selectionEvent (fun ω ↦ Shat p.1 (p.2 + 1)
            (fun i : Fin p.1 ↦ Z i.1 ω) (fun j : Fin (p.2 + 1) ↦ (Z (p.1 + j.1) ω).1)) 0]).real
          (miscoverageEvent (fun j : Fin (p.2 + 1) ↦ fun ω ↦ (Z (p.1 + j.1) ω).2)
            (fun j : Fin (p.2 + 1) ↦ fun ω ↦ thresholdPredictionSet (fun _ y ↦ y)
              (qHat p.1 (p.2 + 1) ω)
              (fun ℓ : Fin (p.2 + 1) ↦ (Z (p.1 + ℓ.1) ω).1) j) 0))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (1 / 2 : ℝ)) := by
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let P : Measure (ℝ × ℝ) := ν.prod ν
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ P)
  let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ := fun i ω ↦ ω i
  let Shat : (n m : ℕ) → (Fin n → ℝ × ℝ) → (Fin m → ℝ) → Finset (Fin m) :=
    fun _ _ _ dt ↦ thresholdSelectionSet id (1 / 2) dt
  let qHat : ℕ → ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n m _ ↦ 1 / 2 + 1 / ((n : ℝ) + (m : ℝ) + 1)
  have hMeasZ : ∀ i, Measurable (Z i) := fun i ↦ measurable_pi_apply i
  have hMap : ∀ i, μ.map (Z i) = P := fun i ↦ by
    simpa [Z] using Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) i
  have hIndep : iIndepFun Z μ := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ P)
  have hSelProb : P.real {z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1} = 1 / 2 := by
    have heq : {z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1} = {x : ℝ | (1 / 2 : ℝ) ≤ x} ×ˢ Set.univ := by
      ext z; simp
    rw [heq, measureReal_def, show P = ν.prod ν from rfl, Measure.prod_prod, ENNReal.toReal_mul,
      measure_univ, ENNReal.toReal_one, mul_one]
    exact uniformZeroOne_measureReal_Ici_half
  have hPos : 0 < P.real {z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1} := by rw [hSelProb]; norm_num
  have hEquiv : ∀ n m, IsTestPermEquivariant (Shat n m) := fun n m ↦
    isTestPermEquivariant_thresholdSelectionSet (n := n) (m := m) id (1 / 2)
  have hMeasS : ∀ n m, Measurable (Function.uncurry (Shat n m)) := fun n m ↦
    (measurable_thresholdSelectionSet measurable_id (1 / 2)).comp measurable_snd
  have hApprox : TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦ relSymmDiff
      (Shat p.1 p.2 (fun i : Fin p.1 ↦ Z i.1 ω) (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1))
      (thresholdSelectionSet id (1 / 2) (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1)))
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
    have h0 : ∀ p : ℕ × ℕ, {ω : ℕ → ℝ × ℝ | ε ≤ dist (relSymmDiff
        (Shat p.1 p.2 (fun i : Fin p.1 ↦ Z i.1 ω) (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1))
        (thresholdSelectionSet id (1 / 2) (fun j : Fin p.2 ↦ (Z (p.1 + j.1) ω).1))) 0} = ∅ :=
      fun p ↦ by ext ω; simp [Shat, hε.not_ge]
    simp_rw [h0, measureReal_empty]; exact tendsto_const_nhds
  have hMeasQ : ∀ n m, Measurable (qHat n m) := fun _ _ ↦ measurable_const
  have hqHat : TendstoInMeasure μ (fun p : ℕ × ℕ ↦ qHat p.1 p.2)
      (Filter.atTop ×ˢ Filter.atTop) (fun _ ↦ (1 / 2 : ℝ)) := by
    rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [Metric.tendsto_nhds.mp tendsto_one_half_add_inv_nat_prod ε hε] with p hp
    have h0 : {ω : ℕ → ℝ × ℝ | ε ≤ dist (qHat p.1 p.2 ω) (1 / 2 : ℝ)} = ∅ := by
      ext ω; exact ⟨fun h ↦ not_le_of_gt hp h, False.elim⟩
    rw [h0, measureReal_empty]
  have hG : (fun t : ℝ ↦ P.real {z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1 ∧ t < z.2}) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * max 0 (min 1 (1 - t)) := by
    ext t
    have heq : {z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1 ∧ t < z.2} =
        {x : ℝ | (1 / 2 : ℝ) ≤ x} ×ˢ {y : ℝ | t < y} := by ext z; simp
    rw [heq, measureReal_def, show P = ν.prod ν from rfl, Measure.prod_prod, ENNReal.toReal_mul,
      show (ν {x : ℝ | (1 / 2 : ℝ) ≤ x}).toReal = 1 / 2 from uniformZeroOne_measureReal_Ici_half,
      show (ν {y : ℝ | t < y}).toReal = max 0 (min 1 (1 - t)) from
        uniformZeroOne_measureReal_Ioi t]
  have hCont : Continuous (fun t : ℝ ↦ P.real {z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1 ∧ t < z.2}) := by
    rw [hG]; fun_prop
  have hCondVal :
      (P[|{z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1}]).real {z : ℝ × ℝ | (1 / 2 : ℝ) < z.2} = 1 / 2 := by
    have heq := cond_tail_measureReal_eq_div P id measurable_id (fun _ y ↦ y) (1 / 2) (1 / 2)
    change (P[|{z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1}]).real {z : ℝ × ℝ | (1 / 2 : ℝ) < z.2} =
        P.real {z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1 ∧ (1 / 2 : ℝ) < z.2} /
          P.real {z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1} at heq
    have hnum : P.real {z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1 ∧ (1 / 2 : ℝ) < z.2} = 1 / 4 := by
      rw [congrFun hG (1 / 2)]; norm_num
    rw [heq, hnum, hSelProb]; norm_num
  have hMain := tendsto_fcr_and_condMiscoverage_eq_of_continuous hMeasZ hMap hIndep
    measurable_id (show Measurable (Function.uncurry (fun (_ : ℝ) (y : ℝ) ↦ y)) from
      measurable_snd)
    hPos Shat hEquiv hMeasS hApprox qHat hMeasQ hqHat hCont
  change Filter.Tendsto _ _ (𝓝 ((P[|{z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1}]).real
      {z : ℝ × ℝ | (1 / 2 : ℝ) < z.2})) ∧
    Filter.Tendsto _ _ (𝓝 ((P[|{z : ℝ × ℝ | (1 / 2 : ℝ) ≤ z.1}]).real
      {z : ℝ × ℝ | (1 / 2 : ℝ) < z.2})) at hMain
  rw [hCondVal] at hMain
  exact ⟨ℕ → ℝ × ℝ, inferInstance, μ, inferInstance, P, Z, Shat, qHat,
    hMeasZ, hMap, hIndep, hPos, hEquiv, hMeasS, hApprox, hMeasQ, hqHat, hCont,
    hCondVal, hMain.1, hMain.2⟩

end Witness

end Papers.arxiv_2403_03868
