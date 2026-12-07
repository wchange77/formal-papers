module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan Nageswaran, Prakash Narayan,
   "List Privacy Under Function Recoverability", arXiv:2307.05828,
   https://arxiv.org/abs/2307.05828. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05828.SliceMonotonicity
public import Papers.arxiv_2307_05828.UpperBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary List-Privacy Achievability, Add-Noise Realization, and Benchmarks

Tight achievability of the list-privacy converse upper bound for binary-valued target functions
`f : X → Fin 2`, independent modular add-noise realization, and worked finite benchmarks
(`arXiv:2307.05828`).

1. **Binary achieving channel and independent add-noise realization**: `binaryAchievChannel` (`W_o`
   in `\eqref{eq:achiev-scheme}`), transition probabilities, `ρ`-recoverability, constancy on
   `[0, ρ_1]`, and coupled `F(X) = f(X) + N mod 2` realization with `N` independent of `f(X)`.
2. **Binary list-privacy achievability**: 4-step proof of `channelListPrivacy_binaryAchievChannel`,
   MAP optimality `isMAPListEstimator_binaryAchievChannel`, tightness
   `listRhoPrivacy_binary_eq_listPrivacyUpperBound`, add-noise attainment
   `exists_isAddNoiseChannel_achieves_binary_listRhoPrivacy`, and maximizer closed forms.
3. **Uniform four-element benchmark (`Fin 4 → Fin 2`)**: closed-form `dataRhoPrivacy` and
   `listRhoPrivacy` for `l = 1, 2, 3, 4` and strict ordering across `l` on `0 ≤ ρ < 1`.
4. **Seven-element four-piece benchmark (`Fin 7 → Fin 2`, `l = 3`)**: intended-domain non-vacuity
   model `(figOnePMF, figOneMap)` with breakpoints `(0, 3 / 5, 2 / 3, 3 / 4, 1)` and four-piece
   `listRhoPrivacy` curve.

## Main declarations

* `Papers.arxiv_2307_05828.binaryAchievChannel`,
  `Papers.arxiv_2307_05828.toReal_binaryAchievChannel_apply_self`,
  `Papers.arxiv_2307_05828.toReal_binaryAchievChannel_apply_of_ne`,
  `Papers.arxiv_2307_05828.binaryAchievChannel_eq_at_maximizerBreakpoint_of_le`,
  `Papers.arxiv_2307_05828.isAddNoiseChannel_binaryAchievChannel`,
  `Papers.arxiv_2307_05828.isRhoRecoverable_binaryAchievChannel`,
  `Papers.arxiv_2307_05828.exists_indep_addModFin_realization_binaryAchievChannel`.
* `Papers.arxiv_2307_05828.channelListPrivacy_binaryAchievChannel`,
  `Papers.arxiv_2307_05828.isMAPListEstimator_binaryAchievChannel`,
  `Papers.arxiv_2307_05828.listRhoPrivacy_binary_eq_listPrivacyUpperBound`,
  `Papers.arxiv_2307_05828.exists_isAddNoiseChannel_achieves_binary_listRhoPrivacy`,
  `Papers.arxiv_2307_05828.IsLambdaMaximizer.listRhoPrivacy_binary_eq`,
  `Papers.arxiv_2307_05828.exists_maximizer_listRhoPrivacy_binary_min_eq_sub`.
* `Papers.arxiv_2307_05828.binaryExampleMap`, `Papers.arxiv_2307_05828.unifFourPMF`,
  `Papers.arxiv_2307_05828.dataRhoPrivacy_binaryExample`,
  `Papers.arxiv_2307_05828.listRhoPrivacy_binaryExample_one`,
  `Papers.arxiv_2307_05828.listRhoPrivacy_binaryExample_two`,
  `Papers.arxiv_2307_05828.listRhoPrivacy_binaryExample_three`,
  `Papers.arxiv_2307_05828.listRhoPrivacy_binaryExample_four`,
  `Papers.arxiv_2307_05828.listRhoPrivacy_binaryExample_strictChain`.
* `figOneMap`, `figOnePMF`, `figOnePMF_pos`,
  `surjective_figOneMap`, `maximizerBreakpoint_figOne`,
  `listPrivacyUpperBound_figOne`, `listRhoPrivacy_figOne`,
  `Papers.arxiv_2307_05828.listRhoPrivacy_figOne_of_le_three_fifths`,
  `Papers.arxiv_2307_05828.listRhoPrivacy_figOne_one`.

## Source correspondence

* `an-pn-IT2024.tex`:
  - Achieving scheme (`\eqref{eq:achiev-scheme}`, lines 620–643): `binaryAchievChannel` and
    `exists_indep_addModFin_realization_binaryAchievChannel`.
  - Binary achievability (`\label{thm:achiev}`, `\eqref{eq:list-priv-binary}`, `\eqref{eq:claim}`–
    `\eqref{eq:lcnaka}`, lines 434–448, 594–760): `channelListPrivacy_binaryAchievChannel`,
    `isMAPListEstimator_binaryAchievChannel`, `listRhoPrivacy_binary_eq_listPrivacyUpperBound`,
    `exists_isAddNoiseChannel_achieves_binary_listRhoPrivacy`,
    `IsLambdaMaximizer.listRhoPrivacy_binary_eq`,
    `exists_maximizer_listRhoPrivacy_binary_min_eq_sub`.
  - Uniform example (lines 450–474) and four-piece benchmark (`\label{fig:list-priv}`, lines
    370–406): `UniformFourBinaryExample` and `FigOneBenchmark`.
-/

public section

open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2307_05828

open MeasureTheory ProbabilityTheory

/-! ### Explicit binary achieving channel and independent add-noise realization -/

section BinaryAchievChannel

universe u

variable {X : Type u} [Fintype X]

/-- Explicit binary add-noise query-response channel assigning probability
$\min(1, \max(0, \max(\rho, \rho_1)))$ to $i = f(x)$ and complementary probability to $i \ne f(x)$,
where $\rho_1 = \mathrm{maximizerBreakpoint}\,P_X\,f\,l\,1$. -/
noncomputable def binaryAchievChannel (P_X : PMF X) (f : X → Fin 2) (l : ℕ) (ρ : ℝ)
    (x : X) : PMF (Fin 2) :=
  let q := min 1 (max 0 (max ρ (maximizerBreakpoint P_X f l 1)))
  PMF.ofFintype (fun i : Fin 2 ↦ if i = f x then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    have hq₀ : 0 ≤ q := le_min zero_le_one (le_max_left _ _)
    have hq₁ : 0 ≤ 1 - q := sub_nonneg.mpr (min_le_left _ _)
    rw [Fin.sum_univ_two]; generalize f x = z
    fin_cases z <;> simp [← ENNReal.ofReal_add, hq₀, hq₁])

/-- Unfolding formula for `Papers.arxiv_2307_05828.binaryAchievChannel`. -/
lemma binaryAchievChannel_def (P_X : PMF X) (f : X → Fin 2) (l : ℕ) (ρ : ℝ) (x : X) :
    binaryAchievChannel P_X f l ρ x =
      let q := min 1 (max 0 (max ρ (maximizerBreakpoint P_X f l 1)))
      PMF.ofFintype
        (fun i : Fin 2 ↦ if i = f x then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
          have hq₀ : 0 ≤ q := le_min zero_le_one (le_max_left _ _)
          have hq₁ : 0 ≤ 1 - q := sub_nonneg.mpr (min_le_left _ _)
          rw [Fin.sum_univ_two]; generalize f x = z
          fin_cases z <;> simp [← ENNReal.ofReal_add, hq₀, hq₁]) := by rfl

/-- Point-mass evaluation of `Papers.arxiv_2307_05828.binaryAchievChannel` in `ℝ≥0∞`. -/
@[simp, grind =] lemma binaryAchievChannel_apply (P_X : PMF X) (f : X → Fin 2) (l : ℕ) (ρ : ℝ)
    (x : X) (i : Fin 2) :
    binaryAchievChannel P_X f l ρ x i =
      if i = f x then ENNReal.ofReal (min 1 (max 0 (max ρ (maximizerBreakpoint P_X f l 1))))
      else ENNReal.ofReal (1 - min 1 (max 0 (max ρ (maximizerBreakpoint P_X f l 1)))) := by rfl

private lemma clamp_max_breakpoint_eq {P_X : PMF X} {f : X → Fin 2} {l : ℕ} {ρ : ℝ}
    (hl : l ≤ Fintype.card X) (hρ₁ : ρ ≤ 1) :
    min 1 (max 0 (max ρ (maximizerBreakpoint P_X f l 1))) =
      max ρ (maximizerBreakpoint P_X f l 1) := by
  have hbp := maximizerBreakpoint_mem_Icc (P_X := P_X) (f := f) hl 1
  rw [max_eq_right (hbp.1.trans (le_max_right _ _)), min_eq_right (max_le hρ₁ hbp.2)]

/-- For $l \le |X|$ and $\rho \le 1$, `binaryAchievChannel P_X f l ρ x` assigns real probability
$\max(\rho, \mathrm{maximizerBreakpoint}\,P_X\,f\,l\,1)$ to $f(x)$. -/
@[grind =] theorem toReal_binaryAchievChannel_apply_self {P_X : PMF X} {f : X → Fin 2}
    {l : ℕ} {ρ : ℝ} (hl : l ≤ Fintype.card X) (hρ₁ : ρ ≤ 1) (x : X) :
    (binaryAchievChannel P_X f l ρ x (f x)).toReal = max ρ (maximizerBreakpoint P_X f l 1) := by
  have hbp := maximizerBreakpoint_mem_Icc (P_X := P_X) (f := f) hl 1
  simp only [binaryAchievChannel_apply, ↓reduceIte, clamp_max_breakpoint_eq hl hρ₁,
    ENNReal.toReal_ofReal (hbp.1.trans (le_max_right _ _))]

/-- For $l \le |X|$, $\rho \le 1$, and $i \ne f(x)$, `binaryAchievChannel P_X f l ρ x` assigns real
probability $1 - \max(\rho, \mathrm{maximizerBreakpoint}\,P_X\,f\,l\,1)$ to $i$. -/
@[grind =] theorem toReal_binaryAchievChannel_apply_of_ne {P_X : PMF X} {f : X → Fin 2}
    {l : ℕ} {ρ : ℝ} (hl : l ≤ Fintype.card X) (hρ₁ : ρ ≤ 1) {x : X} {i : Fin 2} (hi : i ≠ f x) :
    (binaryAchievChannel P_X f l ρ x i).toReal = 1 - max ρ (maximizerBreakpoint P_X f l 1) := by
  have hbp := maximizerBreakpoint_mem_Icc (P_X := P_X) (f := f) hl 1
  simp only [binaryAchievChannel_apply, hi, ↓reduceIte, clamp_max_breakpoint_eq hl hρ₁,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (max_le hρ₁ hbp.2))]

/-- When $\rho \le \mathrm{maximizerBreakpoint}\,P_X\,f\,l\,1$, `binaryAchievChannel P_X f l ρ`
coincides with `binaryAchievChannel` evaluated at `maximizerBreakpoint P_X f l 1`. -/
theorem binaryAchievChannel_eq_at_maximizerBreakpoint_of_le {P_X : PMF X} {f : X → Fin 2}
    {l : ℕ} {ρ : ℝ} (hρ : ρ ≤ maximizerBreakpoint P_X f l 1) :
    binaryAchievChannel P_X f l ρ =
      binaryAchievChannel P_X f l (maximizerBreakpoint P_X f l 1) := by
  ext x i; simp only [binaryAchievChannel_apply, max_eq_right hρ, max_self]

/-- `binaryAchievChannel P_X f l ρ` is an add-noise mechanism with respect to $f$. -/
theorem isAddNoiseChannel_binaryAchievChannel (P_X : PMF X) (f : X → Fin 2) (l : ℕ) (ρ : ℝ) :
    IsAddNoiseChannel f (binaryAchievChannel P_X f l ρ) := by
  rw [isAddNoiseChannel_iff]; intro x₁ x₂ hf; ext i; simp [hf]

/-- For $l \le |X|$ and $\rho \le 1$, `binaryAchievChannel P_X f l ρ` is $\rho$-recoverable with
respect to $f$. -/
theorem isRhoRecoverable_binaryAchievChannel {P_X : PMF X} {f : X → Fin 2} {l : ℕ} {ρ : ℝ}
    (hl : l ≤ Fintype.card X) (hρ₁ : ρ ≤ 1) :
    IsRhoRecoverable f ρ (binaryAchievChannel P_X f l ρ) := by
  rw [isRhoRecoverable_iff]; intro x
  rw [toReal_binaryAchievChannel_apply_self hl hρ₁]; exact le_max_left _ _

private lemma addModFin_two_eq_iff (a n i : Fin 2) :
    addModFin a n = i ↔ n = (if i = a then 0 else 1) := by
  rw [Fin.ext_iff, val_addModFin]
  fin_cases a <;> fin_cases n <;> fin_cases i <;> decide

/-- Independent modular add-noise realization of `binaryAchievChannel`: for $l \le |X|$ and
$\rho \le 1$, there exist a probability space $(\Omega, P)$ and random variables $X_{\mathrm{rv}}$
and $N_{\mathrm{rv}}$ such that $(X_{\mathrm{rv}}, f(X_{\mathrm{rv}}) + N_{\mathrm{rv}} \bmod 2)$
realizes `binaryAchievChannel P_X f l ρ`, both Markov chains $N - f(X) - X$ and $X - f(X) - F(X)$
hold, $N_{\mathrm{rv}}$ is statistically independent of $f \circ X_{\mathrm{rv}}$, and
$P(N_{\mathrm{rv}} = 0) = \max(\rho, \mathrm{maximizerBreakpoint}\,P_X\,f\,l\,1)$. -/
theorem exists_indep_addModFin_realization_binaryAchievChannel (P_X : PMF X) (f : X → Fin 2)
    {l : ℕ} (hl : l ≤ Fintype.card X) {ρ : ℝ} (hρ₁ : ρ ≤ 1) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X_rv : Ω → X) (N_rv : Ω → Fin 2),
      IsCoupledQR P P_X (binaryAchievChannel P_X f l ρ) X_rv
        (fun ω ↦ addModFin (f (X_rv ω)) (N_rv ω)) ∧
      IsDiscreteMarkovChain P N_rv (f ∘ X_rv) X_rv ∧
      IsDiscreteMarkovChain P X_rv (f ∘ X_rv) (fun ω ↦ addModFin (f (X_rv ω)) (N_rv ω)) ∧
      (∀ n i : Fin 2,
        P.real {ω | N_rv ω = n ∧ f (X_rv ω) = i} =
          P.real {ω | N_rv ω = n} * P.real {ω | f (X_rv ω) = i}) ∧
      P.real {ω | N_rv ω = 0} = max ρ (maximizerBreakpoint P_X f l 1) := by
  classical
  let q := max ρ (maximizerBreakpoint P_X f l 1)
  have hbp := maximizerBreakpoint_mem_Icc (P_X := P_X) (f := f) hl 1
  have hq₀ : 0 ≤ q := hbp.1.trans (le_max_right _ _)
  have hq₁ : q ≤ 1 := max_le hρ₁ hbp.2
  let noisePMF : PMF (Fin 2) :=
    PMF.ofFintype (fun n : Fin 2 ↦ if n = 0 then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
      rw [Fin.sum_univ_two]; simp [← ENNReal.ofReal_add, hq₀, sub_nonneg.mpr hq₁])
  have hnoise_toReal : ∀ n : Fin 2, (noisePMF n).toReal = if n = 0 then q else 1 - q := fun n ↦ by
    fin_cases n <;>
      simp [noisePMF, ENNReal.toReal_ofReal hq₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hq₁)]
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let P : Measure (X × Fin 2) := (jointPMF P_X (fun _ ↦ noisePMF)).toMeasure
  have hProb : IsProbabilityMeasure P := inferInstance
  have hsingle : ∀ p : X × Fin 2, P.real {p} = (P_X p.1).toReal * (noisePMF p.2).toReal :=
    fun p ↦ by
      rw [MeasureTheory.measureReal_def,
        PMF.toMeasure_apply_singleton _ p (measurableSet_singleton p), toReal_jointPMF_apply]
  have hreal : ∀ B : Set (X × Fin 2), P.real B =
      ∑ x : X, ∑ n : Fin 2, if (x, n) ∈ B then (P_X x).toReal * (noisePMF n).toReal else 0 :=
    fun B ↦ by
      have hB : B = ⋃ p ∈ Finset.univ.filter (· ∈ B), ({p} : Set (X × Fin 2)) := by
        ext p; simp
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (· ∈ B)))
          (fun p : X × Fin 2 ↦ ({p} : Set (X × Fin 2))) :=
        fun _ _ _ _ hpq ↦ Set.disjoint_singleton.mpr hpq
      rw [hB, measureReal_biUnion_finset hdisj (fun p _ ↦ measurableSet_singleton p),
        Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hmem : (x, n) ∈ B <;> simp [hmem, hsingle (x, n)]
  have hN_prob : ∀ n : Fin 2, P.real {ω | ω.2 = n} = (noisePMF n).toReal := fun n ↦ by
    rw [hreal]; fin_cases n <;> simp [← Finset.sum_mul]
  have hf_prob : ∀ i : Fin 2, P.real {ω | f ω.1 = i} =
      ∑ x : X, if f x = i then (P_X x).toReal else 0 := fun i ↦ by
    rw [hreal]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hfx : f x = i <;> simp [hfx, ← Finset.mul_sum, noisePMF.sum_toReal_eq_one]
  have hNf_prob : ∀ n i : Fin 2, P.real {ω | ω.2 = n ∧ f ω.1 = i} =
      (noisePMF n).toReal * ∑ x : X, if f x = i then (P_X x).toReal else 0 := fun n i ↦ by
    rw [hreal, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hfx : f x = i <;> simp [hfx, mul_comm]
  have hMC_noise : IsDiscreteMarkovChain P Prod.snd (f ∘ Prod.fst) Prod.fst := by
    rw [isDiscreteMarkovChain_iff]; intro n i x
    have htr : P.real {ω : X × Fin 2 | ω.2 = n ∧ (f ∘ Prod.fst) ω = i ∧ ω.1 = x} =
        if f x = i then (P_X x).toReal * (noisePMF n).toReal else 0 := by
      rw [hreal, Finset.sum_eq_single x]
      · by_cases hfx : f x = i <;> simp [hfx]
      · intro x' _ hx'; simp [hx']
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    have hpr : P.real {ω : X × Fin 2 | (f ∘ Prod.fst) ω = i ∧ ω.1 = x} =
        if f x = i then (P_X x).toReal else 0 := by
      rw [hreal, Finset.sum_eq_single x]
      · by_cases hfx : f x = i <;> simp [hfx, ← Finset.mul_sum, noisePMF.sum_toReal_eq_one]
      · intro x' _ hx'; simp [hx']
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    change _ * P.real {ω | f ω.1 = i} = P.real {ω | ω.2 = n ∧ f ω.1 = i} * _
    rw [htr, hpr, hNf_prob n i, hf_prob i]; by_cases hfx : f x = i <;> simp [hfx]; ring
  refine ⟨X × Fin 2, inferInstance, P, hProb, Prod.fst, Prod.snd, ?_, hMC_noise,
    hMC_noise.addModFin_of_noise,
    fun n i ↦ by rw [hNf_prob, hN_prob, hf_prob], by rw [hN_prob 0, hnoise_toReal 0]; simp [q]⟩
  rw [isCoupledQR_iff]; intro x i
  let n₀ : Fin 2 := if i = f x then 0 else 1
  have hset : {ω : X × Fin 2 | ω.1 = x ∧ addModFin (f ω.1) ω.2 = i} = {(x, n₀)} := by
    ext ⟨x', n'⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨hx, hadd⟩ ↦ ⟨hx, by subst hx; exact (addModFin_two_eq_iff _ _ _).mp hadd⟩,
      fun ⟨hx, hn⟩ ↦ ⟨hx, by subst hx hn; exact (addModFin_two_eq_iff _ _ _).mpr rfl⟩⟩
  rw [hset, hsingle (x, n₀), hnoise_toReal n₀]
  by_cases hi : i = f x
  · subst hi; rw [toReal_binaryAchievChannel_apply_self hl hρ₁]; simp [n₀, q]
  · rw [toReal_binaryAchievChannel_apply_of_ne hl hρ₁ hi]; simp [n₀, hi, q]

end BinaryAchievChannel

/-! ### Binary achievability theorem and two-fiber MAP estimator -/

section BinaryAchievabilityProof

variable {X : Type*} [Fintype X]

private noncomputable def fiberTopProb (P_X : PMF X) (f : X → Fin 2) (i : Fin 2) (t : ℕ) : ℝ :=
  pmfSetProb P_X (topSubset P_X (fiberFinset f i) t)

private noncomputable def binaryCanonSet [DecidableEq X] (P_X : PMF X) (f : X → Fin 2)
    (b : Fin 2 → ℕ) : Finset X :=
  topSubset P_X (fiberFinset f 0) (b 0) ∪ topSubset P_X (fiberFinset f 1) (b 1)

private lemma disjoint_binary_topSubset (P_X : PMF X) (f : X → Fin 2) (t₀ t₁ : ℕ) :
    Disjoint (topSubset P_X (fiberFinset f 0) t₀) (topSubset P_X (fiberFinset f 1) t₁) :=
  (disjoint_fiberFinset (by decide : (0 : Fin 2) ≠ 1)).mono
    (topSubset_subset _ _ _) (topSubset_subset _ _ _)

private lemma union_binary_fiberFinset [DecidableEq X] (f : X → Fin 2) :
    fiberFinset f 0 ∪ fiberFinset f 1 = Finset.univ := by
  ext x; simp only [Finset.mem_union, mem_fiberFinset_iff, Finset.mem_univ, iff_true]
  rcases Fin.exists_fin_two.mp ⟨f x, rfl⟩ with h | h <;> simp [h]

private lemma card_binaryCanonSet [DecidableEq X] {P_X : PMF X} {f : X → Fin 2} {b : Fin 2 → ℕ}
    (hb : ∀ i : Fin 2, b i ≤ (fiberFinset f i).card) :
    (binaryCanonSet P_X f b).card = b 0 + b 1 := by
  rw [binaryCanonSet, Finset.card_union_of_disjoint (disjoint_binary_topSubset P_X f _ _),
    card_topSubset_of_le (hb 0), card_topSubset_of_le (hb 1)]

private lemma sdiff_binaryCanonSet [DecidableEq X] (P_X : PMF X) (f : X → Fin 2) (b : Fin 2 → ℕ)
    (i : Fin 2) :
    fiberFinset f i \ binaryCanonSet P_X f b =
      fiberFinset f i \ topSubset P_X (fiberFinset f i) (b i) := by
  ext x; simp only [binaryCanonSet, Finset.mem_sdiff, Finset.mem_union, mem_fiberFinset_iff]
  fin_cases i
  · exact ⟨fun ⟨h0, hn⟩ ↦ ⟨h0, fun h ↦ hn (Or.inl h)⟩, fun ⟨h0, hn0⟩ ↦ ⟨h0, fun h ↦
      h.elim hn0 fun h1 ↦ absurd (mem_fiberFinset_iff.mp (topSubset_subset _ _ _ h1))
        (by rw [h0]; decide)⟩⟩
  · exact ⟨fun ⟨h1, hn⟩ ↦ ⟨h1, fun h ↦ hn (Or.inr h)⟩, fun ⟨h1, hn1⟩ ↦ ⟨h1, fun h ↦
      h.elim (fun h0 ↦ absurd (mem_fiberFinset_iff.mp (topSubset_subset _ _ _ h0))
        (by rw [h1]; decide)) hn1⟩⟩

private lemma upperBoundObj_binaryCanonSet [DecidableEq X] {P_X : PMF X} {f : X → Fin 2}
    {l : ℕ} {ρ : ℝ} {b : Fin 2 → ℕ} (hb : ∀ i : Fin 2, b i ≤ (fiberFinset f i).card) :
    upperBoundObj P_X f l ρ (binaryCanonSet P_X f b) =
      ((1 - ρ) * fiberTopProb P_X f 0 (b 0) +
        ρ * fiberTopProb P_X f 0 (b 0 + (l - (b 0 + b 1)))) +
      ((1 - ρ) * fiberTopProb P_X f 1 (b 1) +
        ρ * fiberTopProb P_X f 1 (b 1 + (l - (b 0 + b 1)))) := by
  have hprob_sdiff : ∀ i : Fin 2,
      pmfSetProb P_X (topSubset P_X (fiberFinset f i \ topSubset P_X (fiberFinset f i) (b i))
        (l - (b 0 + b 1))) =
        fiberTopProb P_X f i (b i + (l - (b 0 + b 1))) - fiberTopProb P_X f i (b i) := fun i ↦ by
    refine eq_sub_of_add_eq' ?_; dsimp only [fiberTopProb]
    rw [← pmfSetProb_union_disjoint (disjoint_topSubset_sdiff P_X _ _ _), union_topSubset_sdiff]
  rw [upperBoundObj_eq, card_binaryCanonSet hb, Fin.sum_univ_two, sdiff_binaryCanonSet,
    sdiff_binaryCanonSet, hprob_sdiff 0, hprob_sdiff 1, binaryCanonSet,
    pmfSetProb_union_disjoint (disjoint_binary_topSubset P_X f _ _)]
  dsimp only [fiberTopProb]; ring

private lemma upperBoundObj_le_binaryCanonSet [DecidableEq X] {P_X : PMF X} {f : X → Fin 2}
    {l : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (Λ : Finset X) :
    (Λ ∩ fiberFinset f 0).card + (Λ ∩ fiberFinset f 1).card = Λ.card ∧
      upperBoundObj P_X f l ρ Λ ≤
        upperBoundObj P_X f l ρ (binaryCanonSet P_X f (fun i ↦ (Λ ∩ fiberFinset f i).card)) := by
  let a : Fin 2 → ℕ := fun i ↦ (Λ ∩ fiberFinset f i).card
  have ha : ∀ i : Fin 2, a i ≤ (fiberFinset f i).card :=
    fun _ ↦ Finset.card_le_card Finset.inter_subset_right
  have hdisj_Λ : Disjoint (Λ ∩ fiberFinset f 0) (Λ ∩ fiberFinset f 1) :=
    (disjoint_fiberFinset (by decide : (0 : Fin 2) ≠ 1)).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hunion_Λ : (Λ ∩ fiberFinset f 0) ∪ (Λ ∩ fiberFinset f 1) = Λ := by
    rw [← Finset.inter_union_distrib_left, union_binary_fiberFinset, Finset.inter_univ]
  have hcard_Λ : a 0 + a 1 = Λ.card := by
    dsimp only [a]; rw [← Finset.card_union_of_disjoint hdisj_Λ, hunion_Λ]
  refine ⟨hcard_Λ, ?_⟩
  rw [upperBoundObj_binaryCanonSet ha, hcard_Λ, upperBoundObj_eq, Fin.sum_univ_two]
  have hpmf_Λ : pmfSetProb P_X Λ =
      pmfSetProb P_X (Λ ∩ fiberFinset f 0) + pmfSetProb P_X (Λ ∩ fiberFinset f 1) := by
    nth_rw 1 [← hunion_Λ]; exact pmfSetProb_union_disjoint hdisj_Λ
  have hterm : ∀ i : Fin 2,
      (1 - ρ) * pmfSetProb P_X (Λ ∩ fiberFinset f i) + ρ * (pmfSetProb P_X (Λ ∩ fiberFinset f i) +
        pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card))) ≤
      (1 - ρ) * fiberTopProb P_X f i (a i) + ρ * fiberTopProb P_X f i (a i + (l - Λ.card)) :=
    fun i ↦ by
      have hd : Disjoint (Λ ∩ fiberFinset f i)
          (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) :=
        Finset.disjoint_left.mpr fun _ hxB hxC ↦
          (Finset.mem_sdiff.mp (topSubset_subset P_X _ _ hxC)).2 (Finset.mem_inter.mp hxB).1
      have hB : pmfSetProb P_X (Λ ∩ fiberFinset f i) ≤ fiberTopProb P_X f i (a i) :=
        pmfSetProb_le_topSubset (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩)
      have hsdiff_c : (fiberFinset f i \ Λ).card = (fiberFinset f i).card - a i := by
        rw [← Finset.card_sdiff_of_subset (Finset.inter_subset_right (s₁ := Λ)),
          Finset.sdiff_inter_self_right]
      have hmem : (Λ ∩ fiberFinset f i) ∪ topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card) ∈
          (fiberFinset f i).powersetCard (min (a i + (l - Λ.card)) (fiberFinset f i).card) := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.union_subset Finset.inter_subset_right
          ((topSubset_subset P_X _ _).trans Finset.sdiff_subset), ?_⟩
        rw [Finset.card_union_of_disjoint hd, card_topSubset, hsdiff_c]
        have := ha i; dsimp only [a] at this ⊢; omega
      have hBC : pmfSetProb P_X (Λ ∩ fiberFinset f i) +
          pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) ≤
          fiberTopProb P_X f i (a i + (l - Λ.card)) := by
        rw [← pmfSetProb_union_disjoint hd, fiberTopProb]
        have hle := pmfSetProb_le_topSubset (P_X := P_X) hmem
        rwa [topSubset_min_card] at hle
      exact add_le_add (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hρ₁))
        (mul_le_mul_of_nonneg_left hBC hρ₀)
  rw [hpmf_Λ]; linarith [hterm 0, hterm 1]

private lemma cardSliceMax_binary_le_of_tuples {P_X : PMF X} {f : X → Fin 2}
    {l m : ℕ} (hm : m ≤ Fintype.card X) {ρ B : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hub : ∀ a₀ a₁ : ℕ, a₀ ≤ (fiberFinset f 0).card → a₁ ≤ (fiberFinset f 1).card →
      a₀ + a₁ = m →
      ((1 - ρ) * fiberTopProb P_X f 0 a₀ + ρ * fiberTopProb P_X f 0 (a₀ + (l - m))) +
        ((1 - ρ) * fiberTopProb P_X f 1 a₁ + ρ * fiberTopProb P_X f 1 (a₁ + (l - m))) ≤ B) :
    cardSliceMax P_X f l ρ m ≤ B := by
  classical
  rw [cardSliceMax_eq_sup' hm, Finset.sup'_le_iff]; intro Λ hΛ
  have hcard : Λ.card = m := (Finset.mem_powersetCard.mp hΛ).2
  obtain ⟨ha_sum, hle⟩ := upperBoundObj_le_binaryCanonSet (l := l) hρ₀ hρ₁ Λ
  have ha_le : ∀ i : Fin 2, (Λ ∩ fiberFinset f i).card ≤ (fiberFinset f i).card :=
    fun _ ↦ Finset.card_le_card Finset.inter_subset_right
  rw [upperBoundObj_binaryCanonSet ha_le, ha_sum, hcard] at hle
  exact hle.trans (hub _ _ (ha_le 0) (ha_le 1) (ha_sum.trans hcard))

private lemma le_cardSliceMax_of_tuple {P_X : PMF X} {f : X → Fin 2}
    (l : ℕ) (ρ : ℝ) (b₀ b₁ : ℕ) (hb₀ : b₀ ≤ (fiberFinset f 0).card)
    (hb₁ : b₁ ≤ (fiberFinset f 1).card) :
    ((1 - ρ) * fiberTopProb P_X f 0 b₀ + ρ * fiberTopProb P_X f 0 (b₀ + (l - (b₀ + b₁)))) +
      ((1 - ρ) * fiberTopProb P_X f 1 b₁ + ρ * fiberTopProb P_X f 1 (b₁ + (l - (b₀ + b₁)))) ≤
        cardSliceMax P_X f l ρ (b₀ + b₁) := by
  classical
  have hb : ∀ i : Fin 2, (![b₀, b₁] : Fin 2 → ℕ) i ≤ (fiberFinset f i).card :=
    fun i ↦ by fin_cases i <;> assumption
  have hobj := upperBoundObj_binaryCanonSet (P_X := P_X) (l := l) (ρ := ρ) hb
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hobj
  exact hobj ▸ upperBoundObj_le_cardSliceMax (card_binaryCanonSet hb)

private lemma cardSliceMax_binary_zero (P_X : PMF X) (f : X → Fin 2) (l : ℕ) (ρ : ℝ) :
    cardSliceMax P_X f l ρ 0 = ρ * (fiberTopProb P_X f 0 l + fiberTopProb P_X f 1 l) := by
  classical
  have hp0 : (Finset.univ : Finset X).powersetCard 0 = {∅} := by simp
  rw [cardSliceMax_eq_sup' (Nat.zero_le _)]
  simp only [hp0, Finset.sup'_singleton, upperBoundObj_eq, pmfSetProb_empty, zero_add,
    Finset.sdiff_empty, Finset.card_empty, Nat.sub_zero, Fin.sum_univ_two, fiberTopProb]

private lemma binary_sum_two_eq {α : Type*} [AddCommMonoid α] (g : Fin 2 → α) (u : Fin 2) :
    g 0 + g 1 = g u + g (1 - u) := by fin_cases u <;> simp [add_comm]

private lemma upperBoundObj_binaryCanonSet_symm [DecidableEq X] {P_X : PMF X} {f : X → Fin 2}
    {l : ℕ} {ρ : ℝ} {c : Fin 2 → ℕ} (hc : ∀ i : Fin 2, c i ≤ (fiberFinset f i).card)
    (u : Fin 2) :
    upperBoundObj P_X f l ρ (binaryCanonSet P_X f c) =
      ((1 - ρ) * fiberTopProb P_X f u (c u) +
        ρ * fiberTopProb P_X f u (c u + (l - (c u + c (1 - u))))) +
      ((1 - ρ) * fiberTopProb P_X f (1 - u) (c (1 - u)) +
        ρ * fiberTopProb P_X f (1 - u) (c (1 - u) + (l - (c u + c (1 - u))))) := by
  rw [upperBoundObj_binaryCanonSet hc, ← binary_sum_two_eq c u]
  exact binary_sum_two_eq
    (fun i ↦ (1 - ρ) * fiberTopProb P_X f i (c i) +
      ρ * fiberTopProb P_X f i (c i + (l - (c 0 + c 1)))) u

private lemma update_le_fiberFinset {f : X → Fin 2} {b : Fin 2 → ℕ}
    (hb : ∀ i : Fin 2, b i ≤ (fiberFinset f i).card) (u : Fin 2) {k : ℕ}
    (hk : k ≤ (fiberFinset f u).card) (i : Fin 2) :
    Function.update b u k i ≤ (fiberFinset f i).card := by
  by_cases hi : i = u
  · subst hi; simpa using hk
  · simpa [Function.update_of_ne hi] using hb i

private lemma binary_exchange_inc [DecidableEq X] {P_X : PMF X} {f : X → Fin 2} {l : ℕ} {q : ℝ}
    {b : Fin 2 → ℕ} (hb : ∀ i : Fin 2, b i ≤ (fiberFinset f i).card)
    (hsum : b 0 + b 1 ≤ l - 1) (hl₁ : 1 ≤ l)
    (hmax : IsLambdaMaximizer P_X f l q (binaryCanonSet P_X f b))
    (u : Fin 2) (hu_lt : b u < (fiberFinset f u).card)
    (hv_le : b (1 - u) + (l - (b 0 + b 1)) ≤ (fiberFinset f (1 - u)).card) :
    (1 - q) * (P_X (nthTopElem P_X (fiberFinset f u) (b u) hu_lt)).toReal ≤
      q * (P_X (nthTopElem P_X (fiberFinset f (1 - u)) (b (1 - u) + (l - (b 0 + b 1)) - 1)
        (by omega))).toReal := by
  have huv : 1 - u ≠ u := by fin_cases u <;> decide
  let b' : Fin 2 → ℕ := Function.update b u (b u + 1)
  have hb'_le := update_le_fiberFinset hb u (by omega : b u + 1 ≤ (fiberFinset f u).card)
  have hb_uv : b 0 + b 1 = b u + b (1 - u) := binary_sum_two_eq b u
  have hcard' : (binaryCanonSet P_X f b').card ≤ l := by
    rw [card_binaryCanonSet hb'_le, binary_sum_two_eq b' u]
    dsimp only [b']; rw [Function.update_self, Function.update_of_ne huv]; omega
  have hle := (isLambdaMaximizer_iff.mp hmax).2 (binaryCanonSet P_X f b') hcard'
  rw [upperBoundObj_binaryCanonSet_symm hb'_le u, upperBoundObj_binaryCanonSet_symm hb u,
    Function.update_self, Function.update_of_ne huv, ← hb_uv,
    show b u + 1 + (l - (b u + 1 + b (1 - u))) = b u + (l - (b 0 + b 1)) by omega,
    show b (1 - u) + (l - (b u + 1 + b (1 - u))) = b (1 - u) + (l - (b 0 + b 1)) - 1 by omega]
    at hle
  have hkv_lt : b (1 - u) + (l - (b 0 + b 1)) - 1 < (fiberFinset f (1 - u)).card := by omega
  have hstep_v : fiberTopProb P_X f (1 - u) (b (1 - u) + (l - (b 0 + b 1))) =
      fiberTopProb P_X f (1 - u) (b (1 - u) + (l - (b 0 + b 1)) - 1) +
        (P_X (nthTopElem P_X (fiberFinset f (1 - u))
          (b (1 - u) + (l - (b 0 + b 1)) - 1) hkv_lt)).toReal := by
    dsimp only [fiberTopProb]
    simpa only [show b (1 - u) + (l - (b 0 + b 1)) - 1 + 1 = b (1 - u) + (l - (b 0 + b 1)) by omega]
      using pmfSetProb_topSubset_succ hkv_lt
  have hstep_u : fiberTopProb P_X f u (b u + 1) = fiberTopProb P_X f u (b u) +
      (P_X (nthTopElem P_X (fiberFinset f u) (b u) hu_lt)).toReal :=
    pmfSetProb_topSubset_succ hu_lt
  rw [hstep_u, hstep_v] at hle; linarith

private lemma binary_exchange_dec [DecidableEq X] {P_X : PMF X} {f : X → Fin 2} {l : ℕ} {q : ℝ}
    {b : Fin 2 → ℕ} (hb : ∀ i : Fin 2, b i ≤ (fiberFinset f i).card)
    (hsum : b 0 + b 1 ≤ l - 1)
    (hmax : IsLambdaMaximizer P_X f l q (binaryCanonSet P_X f b))
    (u : Fin 2) (hu_pos : 0 < b u)
    (hv_lt : b (1 - u) + (l - (b 0 + b 1)) < (fiberFinset f (1 - u)).card) :
    q * (P_X (nthTopElem P_X (fiberFinset f (1 - u)) (b (1 - u) + (l - (b 0 + b 1))) hv_lt)).toReal
      ≤ (1 - q) * (P_X (nthTopElem P_X (fiberFinset f u) (b u - 1)
          (Nat.lt_of_lt_of_le (Nat.sub_lt hu_pos Nat.zero_lt_one) (hb u)))).toReal := by
  have huv : 1 - u ≠ u := by fin_cases u <;> decide
  let b' : Fin 2 → ℕ := Function.update b u (b u - 1)
  have hb'_le := update_le_fiberFinset hb u ((Nat.sub_le (b u) 1).trans (hb u))
  have hb_uv : b 0 + b 1 = b u + b (1 - u) := binary_sum_two_eq b u
  have hcard' : (binaryCanonSet P_X f b').card ≤ l := by
    rw [card_binaryCanonSet hb'_le, binary_sum_two_eq b' u]
    dsimp only [b']; rw [Function.update_self, Function.update_of_ne huv]; omega
  have hle := (isLambdaMaximizer_iff.mp hmax).2 (binaryCanonSet P_X f b') hcard'
  rw [upperBoundObj_binaryCanonSet_symm hb'_le u, upperBoundObj_binaryCanonSet_symm hb u,
    Function.update_self, Function.update_of_ne huv, ← hb_uv,
    show b u - 1 + (l - (b u - 1 + b (1 - u))) = b u + (l - (b 0 + b 1)) by omega,
    show b (1 - u) + (l - (b u - 1 + b (1 - u))) = (b (1 - u) + (l - (b 0 + b 1))) + 1 by omega]
    at hle
  have hku_lt : b u - 1 < (fiberFinset f u).card :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hu_pos Nat.zero_lt_one) (hb u)
  have hstep_u : fiberTopProb P_X f u (b u) = fiberTopProb P_X f u (b u - 1) +
      (P_X (nthTopElem P_X (fiberFinset f u) (b u - 1) hku_lt)).toReal := by
    dsimp only [fiberTopProb]
    simpa only [Nat.sub_add_cancel hu_pos] using pmfSetProb_topSubset_succ hku_lt
  have hstep_v : fiberTopProb P_X f (1 - u) ((b (1 - u) + (l - (b 0 + b 1))) + 1) =
      fiberTopProb P_X f (1 - u) (b (1 - u) + (l - (b 0 + b 1))) +
        (P_X (nthTopElem P_X (fiberFinset f (1 - u))
          (b (1 - u) + (l - (b 0 + b 1))) hv_lt)).toReal :=
    pmfSetProb_topSubset_succ hv_lt
  rw [hstep_u, hstep_v] at hle; linarith

private lemma le_channelListPrivacy_of_canonical_tuple [DecidableEq X] {P_X : PMF X}
    {f : X → Fin 2} {l : ℕ} (hl₁ : 1 ≤ l) (hl : l ≤ Fintype.card X) {q : ℝ}
    (hq_ge : maximizerBreakpoint P_X f l 1 ≤ q) (hq₁ : q ≤ 1)
    {b : Fin 2 → ℕ} (hb : ∀ i : Fin 2, b i ≤ (fiberFinset f i).card)
    (hsum : b 0 + b 1 ≤ l - 1)
    (hcap : ∀ i : Fin 2, b i + (l - (b 0 + b 1)) ≤ (fiberFinset f i).card)
    (hmax : IsLambdaMaximizer P_X f l q (binaryCanonSet P_X f b)) :
    listPrivacyUpperBound P_X f l q ≤
      channelListPrivacy P_X l (binaryAchievChannel P_X f l q) := by
  let d := l - (b 0 + b 1)
  let w : X → ℝ := fun x ↦ (P_X x).toReal
  let W := binaryAchievChannel P_X f l q
  have hq₀ : 0 ≤ q := (maximizerBreakpoint_mem_Icc hl 1).1.trans hq_ge
  have hdisj := disjoint_fiberFinset (f := f) (by decide : (0 : Fin 2) ≠ 1)
  have huniv := union_binary_fiberFinset f
  have hW_self : ∀ x : X, (W x (f x)).toReal = q := fun x ↦ by
    rw [toReal_binaryAchievChannel_apply_self hl hq₁, max_eq_left hq_ge]
  have hW_ne : ∀ {x : X} {i : Fin 2}, i ≠ f x → (W x i).toReal = 1 - q := fun hi ↦ by
    rw [toReal_binaryAchievChannel_apply_of_ne hl hq₁ hi, max_eq_left hq_ge]
  have hrew0 : ∀ L : Finset X, ∑ x ∈ L, (P_X x).toReal * (W x 0).toReal =
      ∑ x ∈ L, (if x ∈ fiberFinset f 0 then q * w x else (1 - q) * w x) := fun L ↦
    Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : x ∈ fiberFinset f 0
      · simp only [hx, ↓reduceIte, w]
        rw [← mem_fiberFinset_iff.mp hx, hW_self x, mul_comm]
      · simp only [hx, ↓reduceIte, w]
        rw [hW_ne fun h ↦ hx (mem_fiberFinset_iff.mpr h.symm), mul_comm]
  have hrew1 : ∀ L : Finset X, ∑ x ∈ L, (P_X x).toReal * (W x 1).toReal =
      ∑ x ∈ L, (if x ∈ fiberFinset f 0 then (1 - q) * w x else q * w x) := fun L ↦
    Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : x ∈ fiberFinset f 0
      · simp only [hx, ↓reduceIte, w]
        have hne : (1 : Fin 2) ≠ f x := by rw [mem_fiberFinset_iff.mp hx]; decide
        rw [hW_ne hne, mul_comm]
      · simp only [hx, ↓reduceIte, w]
        have hfx : f x = 1 := by
          have h0 : f x ≠ 0 := fun h ↦ hx (mem_fiberFinset_iff.mpr h)
          rcases Fin.exists_fin_two.mp ⟨f x, rfl⟩ with h | h <;> simp_all
        rw [← hfx, hW_self x, mul_comm]
  have hopt0 := (sum_le_two_fiber_topWeightSubset (w := w) hdisj huniv hq₀ (sub_nonneg.mpr hq₁)
    (hcap 0) (hb 1) (by omega : (b 0 + d) + b 1 = l)
    (fun hm₁ hm₀ ↦ by
      simpa only [topSubset_def, nthTopElem_def, show (1 : Fin 2) - 1 = 0 by decide] using
        binary_exchange_dec hb hsum hmax 1 hm₁ hm₀)
    (fun _ hm₁ ↦ by
      simpa only [topSubset_def, nthTopElem_def, show (1 : Fin 2) - 1 = 0 by decide] using
        binary_exchange_inc hb hsum hl₁ hmax 1 hm₁ (hcap 0))).2
  have hopt1 := (sum_le_two_fiber_topWeightSubset (w := w) hdisj huniv (sub_nonneg.mpr hq₁) hq₀
    (hb 0) (hcap 1) (by omega : b 0 + (b 1 + d) = l)
    (fun _ hm₀ ↦ by
      simpa only [topSubset_def, nthTopElem_def, show (1 : Fin 2) - 0 = 1 by decide] using
        binary_exchange_inc hb hsum hl₁ hmax 0 hm₀ (hcap 1))
    (fun hm₀ hm₁ ↦ by
      simpa only [topSubset_def, nthTopElem_def, show (1 : Fin 2) - 0 = 1 by decide] using
        binary_exchange_dec hb hsum hmax 0 hm₀ hm₁)).2
  have hsup0 : (listCandidates X l).sup' (listCandidates_nonempty hl)
      (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x 0).toReal) ≤
      q * fiberTopProb P_X f 0 (b 0 + d) + (1 - q) * fiberTopProb P_X f 1 (b 1) :=
    Finset.sup'_le _ _ fun L hL ↦ by
      simpa only [fiberTopProb, pmfSetProb_def, topSubset_def, w] using
        (hrew0 L).trans_le (hopt0 L (by rwa [← listCandidates_def]))
  have hsup1 : (listCandidates X l).sup' (listCandidates_nonempty hl)
      (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x 1).toReal) ≤
      (1 - q) * fiberTopProb P_X f 0 (b 0) + q * fiberTopProb P_X f 1 (b 1 + d) :=
    Finset.sup'_le _ _ fun L hL ↦ by
      simpa only [fiberTopProb, pmfSetProb_def, topSubset_def, w] using
        (hrew1 L).trans_le (hopt1 L (by rwa [← listCandidates_def]))
  have h1_sub := one_sub_channelListPrivacy_eq_sum_sup' P_X hl W
  rw [Fin.sum_univ_two] at h1_sub
  have hub := hmax.listPrivacyUpperBound_eq
  rw [upperBoundObj_binaryCanonSet hb] at hub; linarith

private lemma le_channelListPrivacy_of_topUnivSubset_eq_one {P_X : PMF X} {f : X → Fin 2}
    {l : ℕ} (hl : l ≤ Fintype.card X) (ρ : ℝ) (W : X → PMF (Fin 2))
    (htop : pmfSetProb P_X (topUnivSubset P_X l) = 1) :
    listPrivacyUpperBound P_X f l ρ ≤ channelListPrivacy P_X l W := by
  have hub := listPrivacyUpperBound_le_one_sub_topUnivSubset P_X f hl ρ
  obtain ⟨g, hg⟩ := exists_isMAPListEstimator P_X hl W
  linarith [hg.listEstErrorProb_eq_channelListPrivacy, listEstErrorProb_nonneg P_X W g]

private lemma fiber_saturation_step [DecidableEq X] {P_X : PMF X} {f : X → Fin 2}
    {l : ℕ} (hl : l < Fintype.card X) {q : ℝ} (hq_lt : q < 1)
    {a : Fin 2 → ℕ} (ha : ∀ z : Fin 2, a z ≤ (fiberFinset f z).card)
    (hmax : IsLambdaMaximizer P_X f l q (binaryCanonSet P_X f a))
    (i : Fin 2) (hfail : a (1 - i) < l - (fiberFinset f i).card) :
    let b := Function.update a (1 - i) (l - (fiberFinset f i).card)
    (∀ z : Fin 2, b z ≤ (fiberFinset f z).card) ∧
      IsLambdaMaximizer P_X f l q (binaryCanonSet P_X f b) ∧
      fiberTopProb P_X f (1 - i) (l - (fiberFinset f i).card) =
        fiberTopProb P_X f (1 - i) (a (1 - i)) := by
  have hij : 1 - i ≠ i := by fin_cases i <;> decide
  have hn_sum : (fiberFinset f i).card + (fiberFinset f (1 - i)).card = Fintype.card X := by
    have h := sum_card_fiberFinset f
    rwa [Fin.sum_univ_two, binary_sum_two_eq (fun z ↦ (fiberFinset f z).card) i] at h
  have ha_ij : a 0 + a 1 = a i + a (1 - i) := binary_sum_two_eq a i
  have hbj_lt_nj : l - (fiberFinset f i).card < (fiberFinset f (1 - i)).card := by omega
  let b : Fin 2 → ℕ := Function.update a (1 - i) (l - (fiberFinset f i).card)
  have hb_le := update_le_fiberFinset ha (1 - i) hbj_lt_nj.le
  have hb_card : (binaryCanonSet P_X f b).card ≤ l := by
    rw [card_binaryCanonSet hb_le, binary_sum_two_eq b i]
    dsimp only [b]; rw [Function.update_of_ne hij.symm, Function.update_self]
    have := ha i; omega
  have hdiff : upperBoundObj P_X f l q (binaryCanonSet P_X f b) -
      upperBoundObj P_X f l q (binaryCanonSet P_X f a) =
      (1 - q) * (fiberTopProb P_X f (1 - i) (l - (fiberFinset f i).card) -
        fiberTopProb P_X f (1 - i) (a (1 - i))) :=
    by
      rw [upperBoundObj_binaryCanonSet_symm hb_le i, upperBoundObj_binaryCanonSet_symm ha i,
        Function.update_of_ne hij.symm, Function.update_self]
      have hsat_a : fiberTopProb P_X f i (a i + (l - (a i + a (1 - i)))) =
          pmfSetProb P_X (fiberFinset f i) := by
        rw [fiberTopProb, topSubset_of_card_le (by omega)]
      have hsat_b : fiberTopProb P_X f i (a i + (l - (a i + (l - (fiberFinset f i).card)))) =
          pmfSetProb P_X (fiberFinset f i) := by
        rw [fiberTopProb, topSubset_of_card_le (by have := ha i; omega)]
      rw [hsat_a, hsat_b, show l - (fiberFinset f i).card +
        (l - (a i + (l - (fiberFinset f i).card))) = a (1 - i) + (l - (a i + a (1 - i))) by
          have := ha i; omega]; ring
  have hmono_j : fiberTopProb P_X f (1 - i) (a (1 - i)) ≤
      fiberTopProb P_X f (1 - i) (l - (fiberFinset f i).card) :=
    pmfSetProb_mono (topSubset_mono hfail.le)
  have hge_obj : upperBoundObj P_X f l q (binaryCanonSet P_X f a) ≤
      upperBoundObj P_X f l q (binaryCanonSet P_X f b) := by
    linarith [mul_nonneg (sub_pos.mpr hq_lt).le (sub_nonneg.mpr hmono_j)]
  have hle_obj := (isLambdaMaximizer_iff.mp hmax).2 (binaryCanonSet P_X f b) hb_card
  exact ⟨hb_le, isLambdaMaximizer_iff.mpr ⟨hb_card, fun Λ' hΛ' ↦
    ((isLambdaMaximizer_iff.mp hmax).2 Λ' hΛ').trans hge_obj⟩,
    by nlinarith [sub_pos.mpr hq_lt, hge_obj, hle_obj, hdiff]⟩

private lemma pmfSetProb_topUnivSubset_eq_one_of_full_fiber {P_X : PMF X}
    {f : X → Fin 2} {l : ℕ} (hl : l < Fintype.card X)
    {a : Fin 2 → ℕ} (ha : ∀ z : Fin 2, a z ≤ (fiberFinset f z).card) (ha_sum : a 0 + a 1 ≤ l - 1)
    (i : Fin 2) (hfail : a (1 - i) < l - (fiberFinset f i).card)
    (hai_eq : a i = (fiberFinset f i).card)
    (hFeq : fiberTopProb P_X f (1 - i) (l - (fiberFinset f i).card) =
      fiberTopProb P_X f (1 - i) (a (1 - i))) :
    pmfSetProb P_X (topUnivSubset P_X l) = 1 := by
  classical
  have hn_sum : (fiberFinset f i).card + (fiberFinset f (1 - i)).card = Fintype.card X := by
    have h := sum_card_fiberFinset f
    rwa [Fin.sum_univ_two, binary_sum_two_eq (fun z ↦ (fiberFinset f z).card) i] at h
  have haj_lt : a (1 - i) < (fiberFinset f (1 - i)).card := by omega
  let S := fiberFinset f (1 - i) \ topSubset P_X (fiberFinset f (1 - i)) (a (1 - i))
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (topSubset_subset _ _ _),
      card_topSubset_of_le (ha (1 - i))]; omega)
  have htop1_zero : pmfSetProb P_X (topSubset P_X S 1) = 0 := by
    have hu : fiberTopProb P_X f (1 - i) (a (1 - i)) + pmfSetProb P_X (topSubset P_X S 1) =
        fiberTopProb P_X f (1 - i) (a (1 - i) + 1) := by
      dsimp only [fiberTopProb, S]
      rw [← pmfSetProb_union_disjoint (disjoint_topSubset_sdiff P_X _ _ _), union_topSubset_sdiff]
    have h1 : fiberTopProb P_X f (1 - i) (a (1 - i) + 1) ≤
        fiberTopProb P_X f (1 - i) (l - (fiberFinset f i).card) :=
      pmfSetProb_mono (topSubset_mono hfail)
    linarith [pmfSetProb_nonneg P_X (topSubset P_X S 1)]
  have hsup0 := (pmfSetProb_topSubset_one_eq_sup' (P_X := P_X) hS_ne).symm.trans htop1_zero
  have hS_prob : pmfSetProb P_X S = 0 := by
    rw [pmfSetProb_def]; exact Finset.sum_eq_zero fun x hx ↦ le_antisymm
      ((Finset.le_sup' (fun z ↦ (P_X z).toReal) hx).trans_eq hsup0) ENNReal.toReal_nonneg
  have hFj : fiberTopProb P_X f (1 - i) (a (1 - i)) = pmfSetProb P_X (fiberFinset f (1 - i)) := by
    have hs := pmfSetProb_sdiff (P_X := P_X)
      (topSubset_subset P_X (fiberFinset f (1 - i)) (a (1 - i)))
    dsimp only [fiberTopProb]; linarith
  have hFi : fiberTopProb P_X f i (a i) = pmfSetProb P_X (fiberFinset f i) := by
    rw [fiberTopProb, topSubset_of_card_le hai_eq.symm.le]
  have hcanon_one : pmfSetProb P_X (binaryCanonSet P_X f a) = 1 := by
    rw [binaryCanonSet, pmfSetProb_union_disjoint (disjoint_binary_topSubset P_X f _ _)]
    change fiberTopProb P_X f 0 (a 0) + fiberTopProb P_X f 1 (a 1) = 1
    rw [binary_sum_two_eq (fun z ↦ fiberTopProb P_X f z (a z)) i, hFi, hFj,
      ← binary_sum_two_eq (fun z ↦ pmfSetProb P_X (fiberFinset f z)) i]
    have hsum1 := sum_pmfSetProb_fiberFinset P_X f
    rwa [Fin.sum_univ_two] at hsum1
  obtain ⟨L, hsubL, hL_card⟩ := Finset.exists_superset_card_eq
    ((card_binaryCanonSet ha).trans_le (ha_sum.trans (Nat.sub_le l 1))) hl.le
  exact le_antisymm (pmfSetProb_le_one _ _) ((hcanon_one ▸ pmfSetProb_mono hsubL).trans
    (pmfSetProb_le_topUnivSubset (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ L, hL_card⟩)))

private lemma channelListPrivacy_binaryAchievChannel_of_ge_breakpoint {P_X : PMF X}
    {f : X → Fin 2} {l : ℕ} (hl₁ : 1 ≤ l) (hl : l < Fintype.card X) {q : ℝ}
    (hq_ge : maximizerBreakpoint P_X f l 1 ≤ q) (hq₁ : q ≤ 1) :
    channelListPrivacy P_X l (binaryAchievChannel P_X f l q) =
      listPrivacyUpperBound P_X f l q := by
  classical
  refine le_antisymm
    (channelListPrivacy_le_listPrivacyUpperBound P_X hl.le
      (isRhoRecoverable_binaryAchievChannel hl.le hq₁)) ?_
  rcases eq_or_lt_of_le hq₁ with rfl | hq_lt
  · have hdet : binaryAchievChannel P_X f l 1 = detChannel f :=
      isRhoRecoverable_one_iff_eq_detChannel.mp (isRhoRecoverable_binaryAchievChannel hl.le le_rfl)
    rw [hdet, channelListPrivacy_detChannel P_X f hl.le, listPrivacyUpperBound_one P_X f hl.le]
  · have hq₀ : 0 ≤ q := (maximizerBreakpoint_mem_Icc hl.le 1).1.trans hq_ge
    have hmin_le := minMaximizerCard_le_sub_of_maximizerBreakpoint_le
      (P_X := P_X) (f := f) hl₁ hl.le hq_ge hq_lt.le
    obtain ⟨Λ₀, hΛ₀_card, hΛ₀_max⟩ := exists_isLambdaMaximizer_card_eq_minMaximizerCard P_X f l q
    let a₀ : Fin 2 → ℕ := fun i ↦ (Λ₀ ∩ fiberFinset f i).card
    have ha₀_le : ∀ i : Fin 2, a₀ i ≤ (fiberFinset f i).card :=
      fun _ ↦ Finset.card_le_card Finset.inter_subset_right
    obtain ⟨ha₀_sum_eq, ha₀_obj⟩ :=
      upperBoundObj_le_binaryCanonSet (P_X := P_X) (f := f) (l := l) hq₀ hq_lt.le Λ₀
    have ha₀_sum : a₀ 0 + a₀ 1 ≤ l - 1 := by dsimp only [a₀]; omega
    have ha₀_max : IsLambdaMaximizer P_X f l q (binaryCanonSet P_X f a₀) :=
      isLambdaMaximizer_iff.mpr
        ⟨(card_binaryCanonSet ha₀_le).trans_le (ha₀_sum.trans (Nat.sub_le l 1)),
          fun Λ' hΛ' ↦ ((isLambdaMaximizer_iff.mp hΛ₀_max).2 Λ' hΛ').trans ha₀_obj⟩
    have hstep1 : (pmfSetProb P_X (topUnivSubset P_X l) = 1) ∨
        ∃ a₁ : Fin 2 → ℕ, (∀ i, a₁ i ≤ (fiberFinset f i).card) ∧ a₁ 0 + a₁ 1 ≤ l - 1 ∧
          l - (fiberFinset f 0).card ≤ a₁ 1 ∧
          IsLambdaMaximizer P_X f l q (binaryCanonSet P_X f a₁) := by
      rcases le_or_gt (l - (fiberFinset f 0).card) (a₀ 1) with hc0 | hc0
      · exact Or.inr ⟨a₀, ha₀_le, ha₀_sum, hc0, ha₀_max⟩
      · have hc0' : a₀ (1 - 0) < l - (fiberFinset f 0).card := hc0
        obtain ⟨hb_le, hb_max, hFeq⟩ := fiber_saturation_step hl hq_lt ha₀_le ha₀_max 0 hc0'
        rcases lt_or_eq_of_le (ha₀_le 0) with hlt0 | heq0
        · refine Or.inr ⟨Function.update a₀ 1 (l - (fiberFinset f 0).card), hb_le, ?_,
            by simp, hb_max⟩
          simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
          omega
        · exact Or.inl
            (pmfSetProb_topUnivSubset_eq_one_of_full_fiber hl ha₀_le ha₀_sum 0 hc0' heq0 hFeq)
    rcases hstep1 with htop1 | ⟨a₁, ha₁_le, ha₁_sum, ha₁_c0, ha₁_max⟩
    · exact le_channelListPrivacy_of_topUnivSubset_eq_one hl.le q _ htop1
    · rcases le_or_gt (l - (fiberFinset f 1).card) (a₁ 0) with hc1 | hc1
      · exact le_channelListPrivacy_of_canonical_tuple hl₁ hl.le hq_ge hq_lt.le ha₁_le ha₁_sum
          (fun i ↦ by
            have := ha₁_le 0; have := ha₁_le 1
            rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> omega) ha₁_max
      · have hc1' : a₁ (1 - 1) < l - (fiberFinset f 1).card := hc1
        obtain ⟨hb_le, hb_max, hFeq⟩ := fiber_saturation_step hl hq_lt ha₁_le ha₁_max 1 hc1'
        rcases lt_or_eq_of_le (ha₁_le 1) with hlt1 | heq1
        · exact le_channelListPrivacy_of_canonical_tuple hl₁ hl.le hq_ge hq_lt.le hb_le
            (by
              simp only [show (1 : Fin 2) - 1 = 0 by decide, Function.update_self,
                Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
              omega)
            (fun i ↦ by
              have h0 := hb_le 0
              simp only [show (1 : Fin 2) - 1 = 0 by decide, Function.update_self] at h0
              rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
                simp only [show (1 : Fin 2) - 1 = 0 by decide, Function.update_self,
                  Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] <;>
                omega)
            hb_max
        · exact le_channelListPrivacy_of_topUnivSubset_eq_one hl.le q _
            (pmfSetProb_topUnivSubset_eq_one_of_full_fiber hl ha₁_le ha₁_sum 1 hc1' heq1 hFeq)

/-- Exact $l$-list privacy of `binaryAchievChannel`: for any $P_X : \mathrm{PMF}\,X$,
$f : X \to \mathrm{Fin}\,2$, $l \le |X|$, and $0 \le \rho \le 1$,
`channelListPrivacy P_X l (binaryAchievChannel P_X f l ρ) = listPrivacyUpperBound P_X f l ρ`. -/
theorem channelListPrivacy_binaryAchievChannel (P_X : PMF X) (f : X → Fin 2) {l : ℕ}
    (hl : l ≤ Fintype.card X) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    channelListPrivacy P_X l (binaryAchievChannel P_X f l ρ) =
      listPrivacyUpperBound P_X f l ρ := by
  rcases eq_or_ne l 0 with rfl | hl_ne0
  · have h1 := one_sub_channelListPrivacy_eq_sum_sup' P_X (Nat.zero_le _)
      (binaryAchievChannel P_X f 0 ρ)
    have hsup0 : ∀ i : Fin 2, (listCandidates X 0).sup' (listCandidates_nonempty (Nat.zero_le _))
        (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (binaryAchievChannel P_X f 0 ρ x i).toReal) = 0 :=
      fun i ↦ le_antisymm
        (Finset.sup'_le _ _ fun L hL ↦ by
          rw [Finset.card_eq_zero.mp (mem_listCandidates_iff.mp hL)]; simp)
        ((Finset.sum_empty (f := fun x : X ↦
          (P_X x).toReal * (binaryAchievChannel P_X f 0 ρ x i).toReal)).symm.trans_le
          (Finset.le_sup' (fun L : Finset X ↦
            ∑ x ∈ L, (P_X x).toReal * (binaryAchievChannel P_X f 0 ρ x i).toReal)
            (mem_listCandidates_iff.mpr Finset.card_empty)))
    obtain ⟨Λ, hΛ⟩ := exists_isLambdaMaximizer P_X f 0 ρ
    have hΛ_empty : Λ = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (isLambdaMaximizer_iff.mp hΛ).1)
    have hub0 : listPrivacyUpperBound P_X f 0 ρ = 1 := by
      classical
      rw [hΛ.listPrivacyUpperBound_eq, hΛ_empty, upperBoundObj_of_card_eq Finset.card_empty,
        pmfSetProb_empty, sub_zero]
    simp only [hsup0, Finset.sum_const_zero] at h1; linarith
  · rcases eq_or_lt_of_le hl with rfl | hl_lt
    · refine le_antisymm
        (channelListPrivacy_le_listPrivacyUpperBound P_X le_rfl
          (isRhoRecoverable_binaryAchievChannel le_rfl hρ₁))
        (le_channelListPrivacy_of_topUnivSubset_eq_one le_rfl ρ _ ?_)
      rw [topUnivSubset_def, topSubset_of_card_le (by simp), pmfSetProb_univ]
    · have hl₁ : 1 ≤ l := Nat.pos_of_ne_zero hl_ne0
      rcases le_or_gt (maximizerBreakpoint P_X f l 1) ρ with hge | hlt
      · exact channelListPrivacy_binaryAchievChannel_of_ge_breakpoint hl₁ hl_lt hge hρ₁
      · have hbp := maximizerBreakpoint_mem_Icc (P_X := P_X) (f := f) hl 1
        rw [binaryAchievChannel_eq_at_maximizerBreakpoint_of_le hlt.le,
          channelListPrivacy_binaryAchievChannel_of_ge_breakpoint hl₁ hl_lt le_rfl hbp.2,
          listPrivacyUpperBound_eq_of_le_maximizerBreakpoint_one hl hbp.1 le_rfl,
          ← listPrivacyUpperBound_eq_of_le_maximizerBreakpoint_one hl hρ₀ hlt.le]

/-- Two-fiber MAP list estimator characterization: for $l \le |X|$,
$\mathrm{maximizerBreakpoint}\,P_X\,f\,l\,1 \le \rho \le 1$, and any maximizer $\Lambda$ of
`upperBoundObj P_X f l ρ` satisfying $l - |\Lambda| \le |f^{-1}(i) \setminus \Lambda|$ for
$i = 0, 1$, the estimator $i \mapsto \Lambda \cup [f^{-1}(i) \setminus \Lambda]_{l - |\Lambda|}$ is
MAP-optimal for `binaryAchievChannel P_X f l ρ`. -/
theorem isMAPListEstimator_binaryAchievChannel [DecidableEq X] {P_X : PMF X} {f : X → Fin 2}
    {l : ℕ} (hl : l ≤ Fintype.card X) {ρ : ℝ}
    (hρ₁ : maximizerBreakpoint P_X f l 1 ≤ ρ) (hρ₂ : ρ ≤ 1) {Λ : Finset X}
    (hΛ : IsLambdaMaximizer P_X f l ρ Λ)
    (hcap : ∀ i : Fin 2, l - Λ.card ≤ (fiberFinset f i \ Λ).card) :
    IsMAPListEstimator P_X l (binaryAchievChannel P_X f l ρ)
      (fun i ↦ Λ ∪ topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)) := by
  let W := binaryAchievChannel P_X f l ρ
  let B : Fin 2 → Finset X := fun i ↦ topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card)
  let g : Fin 2 → Finset X := fun i ↦ Λ ∪ B i
  have hρ₀ : 0 ≤ ρ := (maximizerBreakpoint_mem_Icc hl 1).1.trans hρ₁
  have hΛ_le : Λ.card ≤ l := (isLambdaMaximizer_iff.mp hΛ).1
  have hdisj : ∀ i : Fin 2, Disjoint Λ (B i) :=
    fun _ ↦ disjoint_sdiff_self_right.mono_right (topSubset_subset _ _ _)
  have hg_card : ∀ i : Fin 2, (g i).card = l := fun i ↦ by
    rw [Finset.card_union_of_disjoint (hdisj i), card_topSubset_of_le (hcap i)]; omega
  have hg_le_sup : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      ∑ x ∈ g i, (P_X x).toReal * (W x i).toReal ≤
        (listCandidates X l).sup' (listCandidates_nonempty hl)
          (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x i).toReal) := fun i _ ↦
    Finset.le_sup' (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x i).toReal)
      (mem_listCandidates_iff.mpr (hg_card i))
  have hsum_g : ∑ i : Fin 2, ∑ x ∈ g i, (P_X x).toReal * (W x i).toReal =
      upperBoundObj P_X f l ρ Λ := by
    have hsplit : ∑ i : Fin 2, ∑ x ∈ g i, (P_X x).toReal * (W x i).toReal =
        (∑ i : Fin 2, ∑ x ∈ Λ, (P_X x).toReal * (W x i).toReal) +
          ∑ i : Fin 2, ∑ x ∈ B i, (P_X x).toReal * (W x i).toReal := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_union (hdisj i)
    have hΛ_part : ∑ i : Fin 2, ∑ x ∈ Λ, (P_X x).toReal * (W x i).toReal = pmfSetProb P_X Λ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (W _).sum_toReal_eq_one, mul_one, ← pmfSetProb_def]
    have hB_part : ∑ i : Fin 2, ∑ x ∈ B i, (P_X x).toReal * (W x i).toReal =
        ρ * ∑ i : Fin 2, pmfSetProb P_X (B i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pmfSetProb_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hfx : f x = i := mem_fiberFinset_iff.mp (Finset.sdiff_subset (topSubset_subset _ _ _ hx))
      rw [← hfx, toReal_binaryAchievChannel_apply_self hl hρ₂, max_eq_left hρ₁, mul_comm]
    rw [hsplit, hΛ_part, hB_part, upperBoundObj_eq]
  have hsum_eq : ∑ i : Fin 2, ∑ x ∈ g i, (P_X x).toReal * (W x i).toReal =
      ∑ i : Fin 2, (listCandidates X l).sup' (listCandidates_nonempty hl)
        (fun L ↦ ∑ x ∈ L, (P_X x).toReal * (W x i).toReal) := by
    linarith [one_sub_channelListPrivacy_eq_sum_sup' P_X hl W,
      channelListPrivacy_binaryAchievChannel P_X f hl hρ₀ hρ₂, hΛ.listPrivacyUpperBound_eq]
  have hall_eq := (Finset.sum_eq_sum_iff_of_le hg_le_sup).mp hsum_eq
  refine isMAPListEstimator_iff.mpr ⟨hg_card, fun i L hL ↦ ?_⟩
  rw [hall_eq i (Finset.mem_univ i)]
  exact Finset.le_sup' (fun L' ↦ ∑ x ∈ L', (P_X x).toReal * (W x i).toReal)
    (mem_listCandidates_iff.mpr hL)

/-- Tightness of the converse upper bound for binary-valued functions: for
$f : X \to \mathrm{Fin}\,2$, $l \le |X|$, and $0 \le \rho \le 1$,
`listRhoPrivacy P_X f l ρ = listPrivacyUpperBound P_X f l ρ`. -/
theorem listRhoPrivacy_binary_eq_listPrivacyUpperBound (P_X : PMF X) (f : X → Fin 2) {l : ℕ}
    (hl : l ≤ Fintype.card X) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    listRhoPrivacy P_X f l ρ = listPrivacyUpperBound P_X f l ρ :=
  le_antisymm (listRhoPrivacy_le_listPrivacyUpperBound P_X f hl hρ₁)
    ((channelListPrivacy_binaryAchievChannel P_X f hl hρ₀ hρ₁) ▸
      le_listRhoPrivacy_of_isRhoRecoverable P_X hl (isRhoRecoverable_binaryAchievChannel hl hρ₁))

/-- Binary list $\rho$-privacy is achieved by an add-noise $\rho$-recoverable channel: for
$f : X \to \mathrm{Fin}\,2$, $l \le |X|$, and $0 \le \rho \le 1$, there exists a $\rho$-recoverable
add-noise channel $W$ attaining both `listRhoPrivacy P_X f l ρ` and
`listPrivacyUpperBound P_X f l ρ`. -/
theorem exists_isAddNoiseChannel_achieves_binary_listRhoPrivacy (P_X : PMF X) (f : X → Fin 2)
    {l : ℕ} (hl : l ≤ Fintype.card X) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    ∃ W : X → PMF (Fin 2), IsRhoRecoverable f ρ W ∧ IsAddNoiseChannel f W ∧
      channelListPrivacy P_X l W = listRhoPrivacy P_X f l ρ ∧
      channelListPrivacy P_X l W = listPrivacyUpperBound P_X f l ρ :=
  ⟨binaryAchievChannel P_X f l ρ, isRhoRecoverable_binaryAchievChannel hl hρ₁,
    isAddNoiseChannel_binaryAchievChannel P_X f l ρ,
    (channelListPrivacy_binaryAchievChannel P_X f hl hρ₀ hρ₁).trans
      (listRhoPrivacy_binary_eq_listPrivacyUpperBound P_X f hl hρ₀ hρ₁).symm,
    channelListPrivacy_binaryAchievChannel P_X f hl hρ₀ hρ₁⟩

/-- Closed-form binary list $\rho$-privacy evaluated at any maximizer $\Lambda$ of
`upperBoundObj P_X f l ρ` for $l \le |X|$ and $0 \le \rho \le 1$. -/
theorem IsLambdaMaximizer.listRhoPrivacy_binary_eq [DecidableEq X] {P_X : PMF X} {f : X → Fin 2}
    {l : ℕ} (hl : l ≤ Fintype.card X) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {Λ : Finset X}
    (hΛ : IsLambdaMaximizer P_X f l ρ Λ) :
    listRhoPrivacy P_X f l ρ = 1 - (pmfSetProb P_X Λ +
      ρ * ∑ i : Fin 2, pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card))) := by
  rw [listRhoPrivacy_binary_eq_listPrivacyUpperBound P_X f hl hρ₀ hρ₁,
    hΛ.listPrivacyUpperBound_eq, upperBoundObj_eq]

/-- Under strictly positive point masses and $l < |X|$ on $0 \le \rho \le 1$, there exists a
maximizer $\Lambda$ of `upperBoundObj P_X f l ρ` at which $\min(l - |\Lambda|,
|f^{-1}(i) \setminus \Lambda|) = l - |\Lambda|$ for $i = 0, 1$ and `listRhoPrivacy P_X f l ρ`
equals $1 - (P_X(\Lambda) + \rho \sum_{i \in \{0, 1\}} P_X([f^{-1}(i) \setminus \Lambda]_{l -
|\Lambda|}))$. -/
theorem exists_maximizer_listRhoPrivacy_binary_min_eq_sub [DecidableEq X] (P_X : PMF X)
    (hpos : ∀ x, 0 < (P_X x).toReal) (f : X → Fin 2) {l : ℕ} (hl : l < Fintype.card X)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    ∃ Λ : Finset X, IsLambdaMaximizer P_X f l ρ Λ ∧
      (∀ i : Fin 2, min (l - Λ.card) (fiberFinset f i \ Λ).card = l - Λ.card) ∧
      listRhoPrivacy P_X f l ρ = 1 - (pmfSetProb P_X Λ +
        ρ * ∑ i : Fin 2, pmfSetProb P_X (topSubset P_X (fiberFinset f i \ Λ) (l - Λ.card))) := by
  obtain ⟨Λ, hΛ, _, hcap⟩ := exists_canonical_binary_isLambdaMaximizer P_X hpos f hl hρ₀ hρ₁
  exact ⟨Λ, hΛ, fun i ↦ Nat.min_eq_left (hcap i), hΛ.listRhoPrivacy_binary_eq hl.le hρ₀ hρ₁⟩

end BinaryAchievabilityProof

/-! ### Worked uniform four-element binary benchmark (`Fin 4 → Fin 2`) -/

section UniformFourBinaryExample

/-- Balanced binary mapping $f = ![0, 0, 1, 1] : \mathrm{Fin}\,4 \to \mathrm{Fin}\,2$. -/
def binaryExampleMap : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- Unfolding formula for `Papers.arxiv_2307_05828.binaryExampleMap`. -/
lemma binaryExampleMap_def : binaryExampleMap = ![0, 0, 1, 1] := by rfl

/-- Uniform PMF on `Fin 4` assigning probability $1 / 4$ to every element. -/
noncomputable def unifFourPMF : PMF (Fin 4) :=
  PMF.ofFintype (fun _ : Fin 4 ↦ (4 : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)])

/-- Unfolding formula for `Papers.arxiv_2307_05828.unifFourPMF`. -/
lemma unifFourPMF_def :
    unifFourPMF = PMF.ofFintype (fun _ : Fin 4 ↦ (4 : ℝ≥0∞)⁻¹) (by
      simp [ENNReal.mul_inv_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)]) := by rfl

/-- Point-mass evaluation of `Papers.arxiv_2307_05828.unifFourPMF` in `ℝ≥0∞`. -/
@[simp, grind =] lemma unifFourPMF_apply (x : Fin 4) : unifFourPMF x = (4 : ℝ≥0∞)⁻¹ := by rfl

/-- Real point-mass evaluation of `Papers.arxiv_2307_05828.unifFourPMF`. -/
@[grind =] lemma toReal_unifFourPMF_apply (x : Fin 4) : (unifFourPMF x).toReal = 1 / 4 := by
  rw [unifFourPMF_apply, ENNReal.toReal_inv]; norm_num

/-- Subset probability mass under `unifFourPMF`: $|A| / 4$. -/
theorem pmfSetProb_unifFourPMF (A : Finset (Fin 4)) :
    pmfSetProb unifFourPMF A = (A.card : ℝ) / 4 := by
  rw [pmfSetProb_def]; simp only [toReal_unifFourPMF_apply, Finset.sum_const, nsmul_eq_mul]; ring

private lemma fiberFinset_binaryExampleMap :
    fiberFinset binaryExampleMap 0 = {0, 1} ∧ fiberFinset binaryExampleMap 1 = {2, 3} := by
  refine ⟨?_, ?_⟩ <;> (ext x; fin_cases x <;> simp [binaryExampleMap])

private lemma fiberTopProb_binaryExample (i : Fin 2) (t : ℕ) :
    fiberTopProb unifFourPMF binaryExampleMap i t =
      if t = 0 then 0 else if t = 1 then 1 / 4 else 1 / 2 := by
  obtain ⟨h0, h1⟩ := fiberFinset_binaryExampleMap
  have hc : (fiberFinset binaryExampleMap i).card = 2 := by fin_cases i <;> simp [h0, h1]
  rw [fiberTopProb, pmfSetProb_unifFourPMF, card_topSubset, hc]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · rcases eq_or_ne t 1 with rfl | ht1
    · simp
    · simp only [ht0, ht1, ↓reduceIte, Nat.min_eq_right (by omega : 2 ≤ t)]; norm_num

/-- List $\rho$-privacy of list size $1$ on `(unifFourPMF, binaryExampleMap)` for
$0 \le \rho \le 1$: $1 - \max(1 / 4, (1 / 2)\,\rho)$. -/
theorem listRhoPrivacy_binaryExample_one {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    listRhoPrivacy unifFourPMF binaryExampleMap 1 ρ = 1 - max (1 / 4) ((1 / 2) * ρ) := by
  rw [listRhoPrivacy_binary_eq_listPrivacyUpperBound unifFourPMF binaryExampleMap (by simp)
    hρ₀ hρ₁, listPrivacyUpperBound_one_listSize]
  have hsup : (Finset.univ : Finset (Fin 4)).sup' Finset.univ_nonempty
      (fun x ↦ (unifFourPMF x).toReal) = 1 / 4 := by simp
  have hsum : ∑ i : Fin 2, pmfSetProb unifFourPMF
      (topSubset unifFourPMF (fiberFinset binaryExampleMap i) 1) = 1 / 2 := by
    rw [Fin.sum_univ_two]
    change fiberTopProb unifFourPMF binaryExampleMap 0 1 +
      fiberTopProb unifFourPMF binaryExampleMap 1 1 = 1 / 2
    rw [fiberTopProb_binaryExample, fiberTopProb_binaryExample]; norm_num
  rw [hsup, hsum, mul_comm ρ (1 / 2)]

/-- Data $\rho$-privacy on `(unifFourPMF, binaryExampleMap)` for $0 \le \rho \le 1$:
$1 - \max(1 / 4, (1 / 2)\,\rho)$. -/
theorem dataRhoPrivacy_binaryExample {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    dataRhoPrivacy unifFourPMF binaryExampleMap ρ = 1 - max (1 / 4) ((1 / 2) * ρ) := by
  rw [dataRhoPrivacy_def]; exact listRhoPrivacy_binaryExample_one hρ₀ hρ₁

/-- List $\rho$-privacy of list size $2$ on `(unifFourPMF, binaryExampleMap)` for
$0 \le \rho \le 1$: $1 - \max(1 / 2, \rho)$. -/
theorem listRhoPrivacy_binaryExample_two {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    listRhoPrivacy unifFourPMF binaryExampleMap 2 ρ = 1 - max (1 / 2) ρ := by
  rw [listRhoPrivacy_binary_eq_listPrivacyUpperBound unifFourPMF binaryExampleMap (by simp) hρ₀ hρ₁]
  have hsup := one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax
    (P_X := unifFourPMF) (f := binaryExampleMap) (ρ := ρ) (by simp : 2 ≤ Fintype.card (Fin 4))
  obtain ⟨hf0, hf1⟩ := fiberFinset_binaryExampleMap
  have hs0 : cardSliceMax unifFourPMF binaryExampleMap 2 ρ 0 = ρ := by
    rw [cardSliceMax_binary_zero, fiberTopProb_binaryExample, fiberTopProb_binaryExample]
    norm_num
  have hs2 : cardSliceMax unifFourPMF binaryExampleMap 2 ρ 2 = 1 / 2 := by
    rw [cardSliceMax_self_eq_pmfSetProb_topUnivSubset (by simp), pmfSetProb_unifFourPMF,
      card_topUnivSubset_of_le (by simp)]; norm_num
  have hs1 : cardSliceMax unifFourPMF binaryExampleMap 2 ρ 1 ≤ max (1 / 2) ρ := by
    refine cardSliceMax_binary_le_of_tuples (by simp) hρ₀ hρ₁ fun a₀ a₁ _ _ hsum ↦ ?_
    have ha₀_le : a₀ ≤ 1 := by omega
    have ha₁_le : a₁ ≤ 1 := by omega
    interval_cases a₀ <;> interval_cases a₁ <;> try omega
    all_goals
      rw [fiberTopProb_binaryExample, fiberTopProb_binaryExample, fiberTopProb_binaryExample,
        fiberTopProb_binaryExample]
      rcases le_total (1 / 2 : ℝ) ρ with h | h
      · rw [max_eq_right h]; norm_num; linarith
      · rw [max_eq_left h]; norm_num; linarith
  have hmax : (Finset.range 3).sup' Finset.nonempty_range_add_one
      (cardSliceMax unifFourPMF binaryExampleMap 2 ρ) = max (1 / 2) ρ := by
    have hr3 : Finset.range 3 = ({0, 1, 2} : Finset ℕ) := by decide
    simp only [hr3, Finset.sup'_insert (H := Finset.insert_nonempty 1 {2}),
      Finset.sup'_insert (H := Finset.singleton_nonempty 2), Finset.sup'_singleton, hs0, hs2]
    exact le_antisymm (max_le (le_max_right _ _) (max_le hs1 (le_max_left _ _)))
      (max_le ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _))
  linarith

/-- List $\rho$-privacy of list size $3$ on `(unifFourPMF, binaryExampleMap)` for
$0 \le \rho \le 1$: $1 - \max(3 / 4, 1 / 2 + (1 / 2)\,\rho)$. -/
theorem listRhoPrivacy_binaryExample_three {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    listRhoPrivacy unifFourPMF binaryExampleMap 3 ρ = 1 - max (3 / 4) (1 / 2 + (1 / 2) * ρ) := by
  rw [listRhoPrivacy_binary_eq_listPrivacyUpperBound unifFourPMF binaryExampleMap (by simp) hρ₀ hρ₁]
  have hsup := one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax
    (P_X := unifFourPMF) (f := binaryExampleMap) (ρ := ρ) (by simp : 3 ≤ Fintype.card (Fin 4))
  obtain ⟨hf0, hf1⟩ := fiberFinset_binaryExampleMap
  have hs3 : cardSliceMax unifFourPMF binaryExampleMap 3 ρ 3 = 3 / 4 := by
    rw [cardSliceMax_self_eq_pmfSetProb_topUnivSubset (by simp), pmfSetProb_unifFourPMF,
      card_topUnivSubset_of_le (by simp)]; norm_num
  have hs2_ge : 1 / 2 + (1 / 2) * ρ ≤ cardSliceMax unifFourPMF binaryExampleMap 3 ρ 2 := by
    have hle := le_cardSliceMax_of_tuple (P_X := unifFourPMF) (f := binaryExampleMap) 3 ρ 1 1
      (by simp [hf0]) (by simp [hf1])
    rw [fiberTopProb_binaryExample, fiberTopProb_binaryExample, fiberTopProb_binaryExample,
      fiberTopProb_binaryExample] at hle; norm_num at hle; linarith
  have hslice_ub : ∀ m : ℕ, m ≤ 2 →
      cardSliceMax unifFourPMF binaryExampleMap 3 ρ m ≤ 1 / 2 + (1 / 2) * ρ := fun m hm ↦ by
    refine cardSliceMax_binary_le_of_tuples (by simp; omega) hρ₀ hρ₁ fun a₀ a₁ ha₀ ha₁ hsum ↦ ?_
    have h0 : a₀ ≤ 2 := by simpa [hf0] using ha₀
    have h1 : a₁ ≤ 2 := by simpa [hf1] using ha₁
    interval_cases m <;> interval_cases a₀ <;> interval_cases a₁ <;> try omega
    all_goals
      rw [fiberTopProb_binaryExample, fiberTopProb_binaryExample, fiberTopProb_binaryExample,
        fiberTopProb_binaryExample]; norm_num; linarith
  have hmax : (Finset.range 4).sup' Finset.nonempty_range_add_one
      (cardSliceMax unifFourPMF binaryExampleMap 3 ρ) = max (3 / 4) (1 / 2 + (1 / 2) * ρ) := by
    refine le_antisymm (Finset.sup'_le _ _ fun m hm ↦ ?_) (max_le
      (hs3 ▸ Finset.le_sup' (cardSliceMax unifFourPMF binaryExampleMap 3 ρ) (by decide))
      (hs2_ge.trans (Finset.le_sup' (cardSliceMax unifFourPMF binaryExampleMap 3 ρ) (by decide))))
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) with rfl | hlt
    · rw [hs3]; exact le_max_left _ _
    · exact (hslice_ub m (by omega)).trans (le_max_right _ _)
  linarith

/-- List $\rho$-privacy of full list size $4$ on `(unifFourPMF, binaryExampleMap)` for
$0 \le \rho \le 1$: identically $0$. -/
theorem listRhoPrivacy_binaryExample_four {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    listRhoPrivacy unifFourPMF binaryExampleMap 4 ρ = 0 := by
  have hl : 4 ≤ Fintype.card (Fin 4) := by simp
  rw [listRhoPrivacy_binary_eq_listPrivacyUpperBound unifFourPMF binaryExampleMap hl hρ₀ hρ₁]
  have htop : pmfSetProb unifFourPMF (topUnivSubset unifFourPMF 4) = 1 := by
    rw [pmfSetProb_unifFourPMF, card_topUnivSubset_of_le hl]; norm_num
  have hle0 : listPrivacyUpperBound unifFourPMF binaryExampleMap 4 ρ ≤ 0 := by
    linarith [listPrivacyUpperBound_le_one_sub_topUnivSubset unifFourPMF binaryExampleMap hl ρ]
  have hge0 : 0 ≤ listPrivacyUpperBound unifFourPMF binaryExampleMap 4 ρ := by
    rw [← channelListPrivacy_binaryAchievChannel unifFourPMF binaryExampleMap hl hρ₀ hρ₁]
    obtain ⟨g, hg⟩ := exists_isMAPListEstimator unifFourPMF hl
      (binaryAchievChannel unifFourPMF binaryExampleMap 4 ρ)
    linarith [hg.listEstErrorProb_eq_channelListPrivacy, listEstErrorProb_nonneg unifFourPMF
      (binaryAchievChannel unifFourPMF binaryExampleMap 4 ρ) g]
  linarith

/-- Strict ordering chain $\pi^{(4)}(\rho) < \pi^{(3)}(\rho) < \pi^{(2)}(\rho) < \pi^{(1)}(\rho)$
on `(unifFourPMF, binaryExampleMap)` for every $0 \le \rho < 1$. -/
theorem listRhoPrivacy_binaryExample_strictChain {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    listRhoPrivacy unifFourPMF binaryExampleMap 4 ρ <
        listRhoPrivacy unifFourPMF binaryExampleMap 3 ρ ∧
      listRhoPrivacy unifFourPMF binaryExampleMap 3 ρ <
        listRhoPrivacy unifFourPMF binaryExampleMap 2 ρ ∧
      listRhoPrivacy unifFourPMF binaryExampleMap 2 ρ <
        listRhoPrivacy unifFourPMF binaryExampleMap 1 ρ := by
  rw [listRhoPrivacy_binaryExample_four hρ₀ hρ₁.le, listRhoPrivacy_binaryExample_three hρ₀ hρ₁.le,
    listRhoPrivacy_binaryExample_two hρ₀ hρ₁.le, listRhoPrivacy_binaryExample_one hρ₀ hρ₁.le]
  have h1 : max (3 / 4) (1 / 2 + (1 / 2) * ρ) < 1 := max_lt (by norm_num) (by linarith)
  have h2 : max (1 / 2) ρ < max (3 / 4) (1 / 2 + (1 / 2) * ρ) :=
    max_lt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have h3 : max (1 / 4) ((1 / 2) * ρ) < max (1 / 2) ρ := by
    refine max_lt (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) ?_
    rcases le_or_gt ρ (1 / 2) with hle | hgt
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  exact ⟨by linarith, by linarith, by linarith⟩

end UniformFourBinaryExample

/-! ### Seven-element four-piece benchmark and intended-domain non-vacuity (`Fin 7 → Fin 2`) -/

section FigOneBenchmark

/-- Unbalanced binary mapping $f = ![0, 0, 0, 1, 1, 1, 1] : \mathrm{Fin}\,7 \to \mathrm{Fin}\,2$. -/
def figOneMap : Fin 7 → Fin 2 := ![0, 0, 0, 1, 1, 1, 1]

/-- Unfolding formula for `Papers.arxiv_2307_05828.figOneMap`. -/
lemma figOneMap_def : figOneMap = ![0, 0, 0, 1, 1, 1, 1] := by rfl

/-- Non-uniform PMF on `Fin 7` with point masses
$![3 / 10, 1 / 5, 3 / 20, 1 / 10, 1 / 10, 1 / 10, 1 / 20]$. -/
noncomputable def figOnePMF : PMF (Fin 7) :=
  PMF.ofFintype
    (fun x : Fin 7 ↦ ENNReal.ofReal
      (![3 / 10, 1 / 5, 3 / 20, 1 / 10, 1 / 10, 1 / 10, 1 / 20] x)) (by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        add_zero]
      repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Unfolding formula for `Papers.arxiv_2307_05828.figOnePMF`. -/
lemma figOnePMF_def :
    figOnePMF = PMF.ofFintype
      (fun x : Fin 7 ↦ ENNReal.ofReal
        (![3 / 10, 1 / 5, 3 / 20, 1 / 10, 1 / 10, 1 / 10, 1 / 20] x)) (by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
          Matrix.cons_val_succ, add_zero]
        repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num) := by rfl

/-- Point-mass evaluation of `Papers.arxiv_2307_05828.figOnePMF` in `ℝ≥0∞`. -/
@[simp, grind =] lemma figOnePMF_apply (x : Fin 7) :
    figOnePMF x =
      ENNReal.ofReal (![3 / 10, 1 / 5, 3 / 20, 1 / 10, 1 / 10, 1 / 10, 1 / 20] x) := by rfl

/-- Real point-mass evaluation of `Papers.arxiv_2307_05828.figOnePMF`. -/
@[grind =] lemma toReal_figOnePMF_apply (x : Fin 7) :
    (figOnePMF x).toReal = ![3 / 10, 1 / 5, 3 / 20, 1 / 10, 1 / 10, 1 / 10, 1 / 20] x := by
  fin_cases x <;> (rw [figOnePMF_apply]; exact ENNReal.toReal_ofReal (by norm_num))

/-- Every element of `Fin 7` has strictly positive real probability under `figOnePMF`. -/
theorem figOnePMF_pos (x : Fin 7) : 0 < (figOnePMF x).toReal := by
  rw [toReal_figOnePMF_apply]; fin_cases x <;> norm_num

/-- `figOneMap : Fin 7 → Fin 2` is surjective. -/
theorem surjective_figOneMap : Function.Surjective figOneMap := fun i ↦ by
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩

private def figOneNum : Fin 7 → ℕ := ![6, 4, 3, 2, 2, 2, 1]

private lemma toReal_figOnePMF_eq_num (x : Fin 7) :
    (figOnePMF x).toReal = (figOneNum x : ℝ) / 20 := by
  rw [toReal_figOnePMF_apply]; fin_cases x <;> norm_num [figOneNum]

private lemma pmfSetProb_figOne_eq_num (B : Finset (Fin 7)) :
    pmfSetProb figOnePMF B = ((∑ x ∈ B, figOneNum x : ℕ) : ℝ) / 20 := by
  simp_rw [pmfSetProb_def, toReal_figOnePMF_eq_num, ← Finset.sum_div, Nat.cast_sum]

private lemma pmfSetProb_topSubset_figOne_eq {A B : Finset (Fin 7)} {t : ℕ}
    (hsub : B ⊆ A) (hcard : B.card = t)
    (hord : ∀ x ∈ B, ∀ y ∈ A, y ∉ B → figOneNum y ≤ figOneNum x) :
    pmfSetProb figOnePMF (topSubset figOnePMF A t) = ((∑ x ∈ B, figOneNum x : ℕ) : ℝ) / 20 := by
  rw [← pmfSetProb_figOne_eq_num]
  refine (pmfSetProb_eq_of_isTopSubset (isTopSubset_iff.mpr ⟨hsub, hcard, ?_⟩)).symm
  intro x hx y hy hyn
  rw [toReal_figOnePMF_eq_num, toReal_figOnePMF_eq_num]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hord x hx y hy hyn)) (by norm_num)

private lemma fiberFinset_figOneMap :
    fiberFinset figOneMap 0 = {0, 1, 2} ∧ fiberFinset figOneMap 1 = {3, 4, 5, 6} := by
  refine ⟨?_, ?_⟩ <;> (ext x; fin_cases x <;> simp [figOneMap])

private lemma fiberTopProb_figOne_zero (t : ℕ) :
    fiberTopProb figOnePMF figOneMap 0 t =
      if t = 0 then 0 else if t = 1 then 3 / 10 else if t = 2 then 1 / 2 else 13 / 20 := by
  rw [fiberTopProb, fiberFinset_figOneMap.1]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · rcases eq_or_ne t 1 with rfl | ht1
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      rw [pmfSetProb_topSubset_figOne_eq (A := {0, 1, 2}) (B := {0}) (t := 1)
        (by decide) (by decide) (by decide),
        show (∑ x ∈ ({0} : Finset (Fin 7)), figOneNum x) = 6 by decide]; norm_num
    · rcases eq_or_ne t 2 with rfl | ht2
      · simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        rw [pmfSetProb_topSubset_figOne_eq (A := {0, 1, 2}) (B := {0, 1}) (t := 2)
          (by decide) (by decide) (by decide),
          show (∑ x ∈ ({0, 1} : Finset (Fin 7)), figOneNum x) = 10 by decide]; norm_num
      · have hc : ({0, 1, 2} : Finset (Fin 7)).card ≤ t := by
          have : ({0, 1, 2} : Finset (Fin 7)).card = 3 := by decide
          omega
        simp only [ht0, ht1, ht2, ↓reduceIte]
        rw [topSubset_of_card_le hc, pmfSetProb_figOne_eq_num,
          show (∑ x ∈ ({0, 1, 2} : Finset (Fin 7)), figOneNum x) = 13 by decide]; norm_num

private lemma fiberTopProb_figOne_one (t : ℕ) :
    fiberTopProb figOnePMF figOneMap 1 t =
      if t = 0 then 0 else if t = 1 then 1 / 10 else if t = 2 then 1 / 5
      else if t = 3 then 3 / 10 else 7 / 20 := by
  rw [fiberTopProb, fiberFinset_figOneMap.2]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · rcases eq_or_ne t 1 with rfl | ht1
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      rw [pmfSetProb_topSubset_figOne_eq (A := {3, 4, 5, 6}) (B := {3}) (t := 1)
        (by decide) (by decide) (by decide),
        show (∑ x ∈ ({3} : Finset (Fin 7)), figOneNum x) = 2 by decide]; norm_num
    · rcases eq_or_ne t 2 with rfl | ht2
      · simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        rw [pmfSetProb_topSubset_figOne_eq (A := {3, 4, 5, 6}) (B := {3, 4}) (t := 2)
          (by decide) (by decide) (by decide),
          show (∑ x ∈ ({3, 4} : Finset (Fin 7)), figOneNum x) = 4 by decide]; norm_num
      · rcases eq_or_ne t 3 with rfl | ht3
        · simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
          rw [pmfSetProb_topSubset_figOne_eq (A := {3, 4, 5, 6}) (B := {3, 4, 5}) (t := 3)
            (by decide) (by decide) (by decide),
            show (∑ x ∈ ({3, 4, 5} : Finset (Fin 7)), figOneNum x) = 6 by decide]; norm_num
        · have hc : ({3, 4, 5, 6} : Finset (Fin 7)).card ≤ t := by
            have : ({3, 4, 5, 6} : Finset (Fin 7)).card = 4 := by decide
            omega
          simp only [ht0, ht1, ht2, ht3, ↓reduceIte]
          rw [topSubset_of_card_le hc, pmfSetProb_figOne_eq_num,
            show (∑ x ∈ ({3, 4, 5, 6} : Finset (Fin 7)), figOneNum x) = 7 by decide]; norm_num

private lemma cardSliceMax_figOne_eval {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    cardSliceMax figOnePMF figOneMap 3 ρ 3 = 13 / 20 ∧
    cardSliceMax figOnePMF figOneMap 3 ρ 2 = 1 / 2 + (1 / 4) * ρ ∧
    cardSliceMax figOnePMF figOneMap 3 ρ 1 = 3 / 10 + (11 / 20) * ρ ∧
    cardSliceMax figOnePMF figOneMap 3 ρ 0 = (19 / 20) * ρ := by
  obtain ⟨hf0, hf1⟩ := fiberFinset_figOneMap
  have hs3 : cardSliceMax figOnePMF figOneMap 3 ρ 3 = 13 / 20 := by
    rw [cardSliceMax_self_eq_pmfSetProb_topUnivSubset (by simp), topUnivSubset_def,
      pmfSetProb_topSubset_figOne_eq (B := {0, 1, 2}) (Finset.subset_univ _) (by decide)
        (by decide), show (∑ x ∈ ({0, 1, 2} : Finset (Fin 7)), figOneNum x) = 13 by decide]
    norm_num
  have hs2 : cardSliceMax figOnePMF figOneMap 3 ρ 2 = 1 / 2 + (1 / 4) * ρ := by
    refine le_antisymm
      (cardSliceMax_binary_le_of_tuples (by simp) hρ₀ hρ₁ fun a₀ a₁ _ _ hsum ↦ ?_) ?_
    · have h0 : a₀ ≤ 2 := by omega
      have h1 : a₁ ≤ 2 := by omega
      interval_cases a₀ <;> interval_cases a₁ <;> try omega
      all_goals
        rw [fiberTopProb_figOne_zero, fiberTopProb_figOne_zero, fiberTopProb_figOne_one,
          fiberTopProb_figOne_one]; norm_num; linarith
    · have hle := le_cardSliceMax_of_tuple (P_X := figOnePMF) (f := figOneMap) 3 ρ 2 0
        (by simp [hf0]) (by simp [hf1])
      rw [fiberTopProb_figOne_zero, fiberTopProb_figOne_zero, fiberTopProb_figOne_one,
        fiberTopProb_figOne_one] at hle; norm_num at hle; linarith
  have hs1 : cardSliceMax figOnePMF figOneMap 3 ρ 1 = 3 / 10 + (11 / 20) * ρ := by
    refine le_antisymm
      (cardSliceMax_binary_le_of_tuples (by simp) hρ₀ hρ₁ fun a₀ a₁ _ _ hsum ↦ ?_) ?_
    · have h0 : a₀ ≤ 1 := by omega
      have h1 : a₁ ≤ 1 := by omega
      interval_cases a₀ <;> interval_cases a₁ <;> try omega
      all_goals
        rw [fiberTopProb_figOne_zero, fiberTopProb_figOne_zero, fiberTopProb_figOne_one,
          fiberTopProb_figOne_one]; norm_num; linarith
    · have hle := le_cardSliceMax_of_tuple (P_X := figOnePMF) (f := figOneMap) 3 ρ 1 0
        (by simp [hf0]) (by simp [hf1])
      rw [fiberTopProb_figOne_zero, fiberTopProb_figOne_zero, fiberTopProb_figOne_one,
        fiberTopProb_figOne_one] at hle; norm_num at hle; linarith
  have hs0 : cardSliceMax figOnePMF figOneMap 3 ρ 0 = (19 / 20) * ρ := by
    rw [cardSliceMax_binary_zero, fiberTopProb_figOne_zero, fiberTopProb_figOne_one]
    norm_num; ring
  exact ⟨hs3, hs2, hs1, hs0⟩

/-- Exact cardinality-transition breakpoints `(0, 3 / 5, 2 / 3, 3 / 4, 1)` for `(figOnePMF,
figOneMap)` at list size $l = 3$. -/
theorem maximizerBreakpoint_figOne :
    maximizerBreakpoint figOnePMF figOneMap 3 0 = 0 ∧
    maximizerBreakpoint figOnePMF figOneMap 3 1 = 3 / 5 ∧
    maximizerBreakpoint figOnePMF figOneMap 3 2 = 2 / 3 ∧
    maximizerBreakpoint figOnePMF figOneMap 3 3 = 3 / 4 ∧
    maximizerBreakpoint figOnePMF figOneMap 3 4 = 1 := by
  refine ⟨maximizerBreakpoint_zero _ _ _, ?_, ?_, ?_, maximizerBreakpoint_succ_self _ _ _⟩
  · have hm := maximizerBreakpoint_mem_Icc (P_X := figOnePMF) (f := figOneMap) (l := 3) (by simp) 1
    obtain ⟨h3, h2, _, _⟩ := cardSliceMax_figOne_eval hm.1 hm.2
    linarith [cardSliceMax_eq_at_maximizerBreakpoint (P_X := figOnePMF) (f := figOneMap)
      (l := 3) (j := 1) le_rfl (by omega) (by simp)]
  · have hm := maximizerBreakpoint_mem_Icc (P_X := figOnePMF) (f := figOneMap) (l := 3) (by simp) 2
    obtain ⟨_, h2, h1, _⟩ := cardSliceMax_figOne_eval hm.1 hm.2
    linarith [cardSliceMax_eq_at_maximizerBreakpoint (P_X := figOnePMF) (f := figOneMap)
      (l := 3) (j := 2) (by omega) (by omega) (by simp)]
  · have hm := maximizerBreakpoint_mem_Icc (P_X := figOnePMF) (f := figOneMap) (l := 3) (by simp) 3
    obtain ⟨_, _, h1, h0⟩ := cardSliceMax_figOne_eval hm.1 hm.2
    linarith [cardSliceMax_eq_at_maximizerBreakpoint (P_X := figOnePMF) (f := figOneMap)
      (l := 3) (j := 3) (by omega) le_rfl (by simp)]

/-- Exact four-piece affine formula for `listPrivacyUpperBound figOnePMF figOneMap 3 ρ` on
$0 \le \rho \le 1$. -/
theorem listPrivacyUpperBound_figOne {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    listPrivacyUpperBound figOnePMF figOneMap 3 ρ =
      1 - max (max (13 / 20) (1 / 2 + (1 / 4) * ρ))
        (max (3 / 10 + (11 / 20) * ρ) ((19 / 20) * ρ)) := by
  obtain ⟨hs3, hs2, hs1, hs0⟩ := cardSliceMax_figOne_eval hρ₀ hρ₁
  have hsup := one_sub_listPrivacyUpperBound_eq_sup'_cardSliceMax
    (P_X := figOnePMF) (f := figOneMap) (ρ := ρ) (by simp : 3 ≤ Fintype.card (Fin 7))
  have hr4 : Finset.range 4 = ({3, 2, 1, 0} : Finset ℕ) := by decide
  simp only [hr4, Finset.sup'_insert (H := Finset.insert_nonempty 2 {1, 0}),
    Finset.sup'_insert (H := Finset.insert_nonempty 1 {0}),
    Finset.sup'_insert (H := Finset.singleton_nonempty 0), Finset.sup'_singleton,
    hs3, hs2, hs1, hs0] at hsup
  have hmax : max (13 / 20) (max (1 / 2 + (1 / 4) * ρ)
        (max (3 / 10 + (11 / 20) * ρ) ((19 / 20) * ρ))) =
      max (max (13 / 20) (1 / 2 + (1 / 4) * ρ))
        (max (3 / 10 + (11 / 20) * ρ) ((19 / 20) * ρ)) := (max_assoc _ _ _).symm
  linarith

/-- Exact four-piece affine formula for `listRhoPrivacy figOnePMF figOneMap 3 ρ` on
$0 \le \rho \le 1$. -/
theorem listRhoPrivacy_figOne {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    listRhoPrivacy figOnePMF figOneMap 3 ρ =
      1 - max (max (13 / 20) (1 / 2 + (1 / 4) * ρ))
        (max (3 / 10 + (11 / 20) * ρ) ((19 / 20) * ρ)) :=
  (listRhoPrivacy_binary_eq_listPrivacyUpperBound figOnePMF figOneMap (by simp) hρ₀ hρ₁).trans
    (listPrivacyUpperBound_figOne hρ₀ hρ₁)

/-- On the initial plateau $0 \le \rho \le 3 / 5$, `listRhoPrivacy figOnePMF figOneMap 3 ρ` equals
$7 / 20$. -/
theorem listRhoPrivacy_figOne_of_le_three_fifths {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 3 / 5) :
    listRhoPrivacy figOnePMF figOneMap 3 ρ = 7 / 20 := by
  rw [listRhoPrivacy_figOne hρ₀ (by linarith)]
  have hmax : max (max (13 / 20) (1 / 2 + (1 / 4) * ρ))
      (max (3 / 10 + (11 / 20) * ρ) ((19 / 20) * ρ)) = 13 / 20 :=
    le_antisymm (max_le (max_le le_rfl (by linarith)) (max_le (by linarith) (by linarith)))
      ((le_max_left _ _).trans (le_max_left _ _))
  linarith

/-- At full recoverability $\rho = 1$, `listRhoPrivacy figOnePMF figOneMap 3 1` equals $1 / 20$. -/
theorem listRhoPrivacy_figOne_one : listRhoPrivacy figOnePMF figOneMap 3 1 = 1 / 20 := by
  rw [listRhoPrivacy_figOne zero_le_one le_rfl]; norm_num

end FigOneBenchmark

end Papers.arxiv_2307_05828
