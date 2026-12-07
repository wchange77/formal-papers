module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmehdi Jafari Fesharaki, Mohammadamin
   Rami, Aslan Tchamkerten, "Effective Context in Transformers: An Analysis of Fragmentation and
   Tokenization", arXiv:2605.13485 (v1), https://arxiv.org/abs/2605.13485. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13485.Defs

import PaperLib.Dynamics.Ergodic.BilateralBernoulli
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Fragmentation Maps, Phase Randomization, and the Fragmentation Theorem

Formalizes Section 3 (`sec:fragmentation`) and Appendix Proof A.1 (`proof:fragmentation`) of
`arXiv:2605.13485v1`: `FragmentationMap`, `fragmentedProcess`, fragmented population/empirical
log-loss with Birkhoff convergence, cyclostationarity, `phaseRandomizedProcess`,
`thm:fragmentation` (`contextDeficit` and `phaseAmbiguity`), `fig:motivating_example`, and a
strict-gap witness.

## Main declarations

- `FragmentationMap`, `FragmentationMap.card_le_pow`, `fragmentedProcess`,
  `fragmentedProcess_block`, `fragmentString`.
- `fragPopulationLossENNReal`, `fragPopulationLossReal`, `optimalFragLoss`,
  `tendsto_ae_empiricalFragLoss`, `isTwoSidedCyclostationary_fragmentedProcess`,
  `phaseRandomizedProcess`, `isTwoSidedStationary_phaseRandomizedProcess`,
  `optimalFragLoss_eq_mul_condEntropy2`, `optimalFragLoss_antitone`.
- `contextDeficit`, `phaseAmbiguity`, `fragmentation_decomposition`, `contextDeficit_nonneg`,
  `phaseAmbiguity_nonneg`, `optimalSourceLoss_le_optimalFragLoss`,
  `contextDeficit_eq_zero_of_isKthOrderMarkov`, `fragmentation_theorem`.
- `motivatingFragMap`, `motivatingExample_context_101`, `isTwoSidedErgodic_coord_infinitePi`,
  `isKthOrderMarkov_zero_of_iIndepFun`, `motivatingSourcePMF`, `motivatingSourceLaw`,
  `motivatingSource_strict_fragmentation_gap`, `exists_strict_fragmentation_gap`.

## Source correspondence

In `main.tex` (`sec:fragmentation`, `proof:fragmentation`):
`fig:motivating_example` (`motivatingFragMap`, `motivatingExample_context_101`); Def. Fragmentation
(`FragmentationMap`, `fragmentedProcess`, `fragmentString`); `eq:fragmented-population-loss` +
footnote (`fragPopulationLossENNReal`, `tendsto_ae_empiricalFragLoss`);
`eq:optimal-fragmented-loss`, `eq:frag-loss-phase-randomized` (`optimalFragLoss`,
`phaseRandomizedProcess`, `optimalFragLoss_eq_mul_condEntropy2`); `thm:fragmentation`
(`contextDeficit`, `phaseAmbiguity`, `fragmentation_theorem`).

## Formalization Notes

None in Section 3 and Appendix Proof A.1.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2605_13485

/-! ### 1. Fragmentation Maps, Fragmented Processes, and Fragmented Strings -/

section FragmentationDefs

/-- An injective fixed-length fragmentation map `φ : 𝒴 → (Fin M → 𝒳)` with `1 < M`. -/
structure FragmentationMap (M : ℕ) (𝒴 𝒳 : Type*) where
  /-- Number of fragments per source symbol exceeds `1`. -/
  one_lt_M : 1 < M
  /-- Underlying encoding from source symbols to length-`M` fragment blocks. -/
  toFun : 𝒴 → Fin M → 𝒳
  /-- Injectivity (losslessness) of the encoding. -/
  inj : Function.Injective toFun

instance {M : ℕ} {𝒴 𝒳 : Type*} :
    CoeFun (FragmentationMap M 𝒴 𝒳) (fun _ ↦ 𝒴 → Fin M → 𝒳) where
  coe φ := φ.toFun

@[ext]
lemma FragmentationMap.ext {M : ℕ} {𝒴 𝒳 : Type*} {φ₁ φ₂ : FragmentationMap M 𝒴 𝒳}
    (h : ∀ y, φ₁ y = φ₂ y) : φ₁ = φ₂ := by
  cases φ₁; cases φ₂; congr 1; exact funext h

lemma FragmentationMap.injective {M : ℕ} {𝒴 𝒳 : Type*} (φ : FragmentationMap M 𝒴 𝒳) :
    Function.Injective φ := φ.inj

lemma FragmentationMap.M_pos {M : ℕ} {𝒴 𝒳 : Type*} (φ : FragmentationMap M 𝒴 𝒳) : 0 < M :=
  lt_trans Nat.zero_lt_one φ.one_lt_M

/-- Necessary cardinality bound `|𝒴| ≤ |𝒳|^M` for any fragmentation map `φ : 𝒴 → (Fin M → 𝒳)`. -/
theorem FragmentationMap.card_le_pow {M : ℕ} {𝒴 𝒳 : Type*} [Fintype 𝒴] [Fintype 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) : Fintype.card 𝒴 ≤ Fintype.card 𝒳 ^ M := by
  simpa using Fintype.card_le_of_injective φ φ.inj

private lemma mod_toNat_lt {M : ℕ} (hM : 0 < M) (j : ℤ) : ((j - 1) % (M : ℤ)).toNat < M :=
  (Int.toNat_lt (Int.emod_nonneg (j - 1) (Int.natCast_ne_zero.mpr hM.ne'))).mpr
    (Int.emod_lt_of_pos (j - 1) (Int.natCast_pos.mpr hM))

/-- Fragmented two-sided process `{X_j}_{j ∈ ℤ}` obtained by replacing each `Y_i` with `φ(Y_i)`,
satisfying `X_{M(i-1)+θ} = φ(Y_i)_θ` (`0`-based `θ : Fin M`). -/
def fragmentedProcess {M : ℕ} {Ω 𝒴 𝒳 : Type*} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) : ℤ → Ω → 𝒳 :=
  fun j ω ↦ φ (Y ((j - 1) / (M : ℤ) + 1) ω) ⟨((j - 1) % (M : ℤ)).toNat, mod_toNat_lt φ.M_pos j⟩

lemma fragmentedProcess_def {M : ℕ} {Ω 𝒴 𝒳 : Type*} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) :
    fragmentedProcess φ Y = fun j ω ↦
      φ (Y ((j - 1) / (M : ℤ) + 1) ω) ⟨((j - 1) % (M : ℤ)).toNat,
        (Int.toNat_lt (Int.emod_nonneg (j - 1) (Int.natCast_ne_zero.mpr φ.M_pos.ne'))).mpr
          (Int.emod_lt_of_pos (j - 1) (Int.natCast_pos.mpr φ.M_pos))⟩ := by rfl

/-- Block-phase indexing identity `X_{M(i - 1) + θ} = φ(Y_i)_θ` (`0`-based `θ : Fin M`). -/
@[simp, grind =]
lemma fragmentedProcess_block {M : ℕ} {Ω 𝒴 𝒳 : Type*} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) (i : ℤ) (θ : Fin M) (ω : Ω) :
    fragmentedProcess φ Y ((M : ℤ) * (i - 1) + (θ.1 + 1 : ℤ)) ω = φ (Y i ω) θ := by
  have hm0 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr φ.M_pos.ne'
  have hsub : (M : ℤ) * (i - 1) + (θ.1 + 1 : ℤ) - 1 = (θ.1 : ℤ) + (M : ℤ) * (i - 1) := by ring
  have hdiv : ((M : ℤ) * (i - 1) + (θ.1 + 1 : ℤ) - 1) / (M : ℤ) + 1 = i := by
    rw [hsub, Int.add_mul_ediv_left _ _ hm0, Int.ediv_eq_zero_of_lt (by omega) (by omega)]; ring
  have hmod : (((M : ℤ) * (i - 1) + (θ.1 + 1 : ℤ) - 1) % (M : ℤ)).toNat = θ.1 := by
    rw [hsub, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  rw [fragmentedProcess_def]; dsimp only; rw [hdiv]; exact congrArg (φ (Y i ω)) (Fin.ext hmod)

lemma fragmentedProcess_add_mul_period {M : ℕ} {Ω 𝒴 𝒳 : Type*} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) (t j : ℤ) (ω : Ω) :
    fragmentedProcess φ Y (j + (M : ℤ) * t) ω =
      fragmentedProcess φ (fun i ω' ↦ Y (i + t) ω') j ω := by
  have hm0 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr φ.M_pos.ne'
  have hsub : j + (M : ℤ) * t - 1 = (j - 1) + (M : ℤ) * t := by ring
  have hdiv : (j + (M : ℤ) * t - 1) / (M : ℤ) + 1 = (j - 1) / (M : ℤ) + 1 + t := by
    rw [hsub, Int.add_mul_ediv_left _ _ hm0]; ring
  have hmod : (j + (M : ℤ) * t - 1) % (M : ℤ) = (j - 1) % (M : ℤ) := by
    rw [hsub, Int.add_mul_emod_self_left]
  simp only [fragmentedProcess_def, hdiv, hmod]

private lemma measurable_of_finite_msc {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (f : X → Y) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

lemma measurable_fragmentedProcess {M : ℕ} {Ω 𝒴 𝒳 : Type*} [MeasurableSpace Ω]
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} (hY : ∀ i, Measurable (Y i)) (j : ℤ) :
    Measurable (fragmentedProcess φ Y j) :=
  (measurable_of_finite_msc
    (fun y : 𝒴 ↦ φ y ⟨((j - 1) % (M : ℤ)).toNat, mod_toNat_lt φ.M_pos j⟩)).comp
    (hY ((j - 1) / (M : ℤ) + 1))

lemma aemeasurable_fragmentedProcess {M : ℕ} {Ω 𝒴 𝒳 : Type*} [MeasurableSpace Ω]
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω}
    (hY : ∀ i, AEMeasurable (Y i) μ) (j : ℤ) :
    AEMeasurable (fragmentedProcess φ Y j) μ :=
  (measurable_of_finite_msc
    (fun y : 𝒴 ↦ φ y ⟨((j - 1) % (M : ℤ)).toNat, mod_toNat_lt φ.M_pos j⟩)).comp_aemeasurable
    (hY ((j - 1) / (M : ℤ) + 1))

/-- Concatenated fragmented string `φ(Y_1) φ(Y_2) ... φ(Y_n) ∈ 𝒳^{Mn}` of a source block `s`. -/
def fragmentString {M : ℕ} {𝒴 𝒳 : Type*} (φ : FragmentationMap M 𝒴 𝒳) (s : List 𝒴) : List 𝒳 :=
  s.flatMap fun y ↦ List.ofFn (φ y)

lemma fragmentString_def {M : ℕ} {𝒴 𝒳 : Type*} (φ : FragmentationMap M 𝒴 𝒳) (s : List 𝒴) :
    fragmentString φ s = s.flatMap fun y ↦ List.ofFn (φ y) := by rfl

@[simp]
lemma fragmentString_length {M : ℕ} {𝒴 𝒳 : Type*} (φ : FragmentationMap M 𝒴 𝒳) (s : List 𝒴) :
    (fragmentString φ s).length = M * s.length := by
  rw [fragmentString_def, List.length_flatMap,
    show (s.map fun y ↦ (List.ofFn (φ y)).length) = List.replicate s.length M from
      List.ext_getElem (by simp) fun i _ _ ↦ by simp,
    List.sum_replicate, smul_eq_mul, mul_comm]

private lemma flatMap_getElem_of_const_len {α β : Type*} {M : ℕ} (hM : 0 < M)
    (f : α → List β) (hf : ∀ a, (f a).length = M) (s : List α) {k : ℕ} (hk : k < M * s.length) :
    (s.flatMap f)[k]'(by
      rw [List.length_flatMap, show (s.map fun a ↦ (f a).length) = List.replicate s.length M from
        List.ext_getElem (by simp) fun i _ _ ↦ by simp [hf],
        List.sum_replicate, smul_eq_mul, mul_comm]; exact hk) =
      (f (s[k / M]'(Nat.div_lt_of_lt_mul hk)))[k % M]'((hf _).symm ▸ Nat.mod_lt k hM) := by
  induction s generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    simp only [List.flatMap_cons]
    by_cases hlt : k < M
    · rw [List.getElem_append_left (by rw [hf a]; exact hlt)]
      simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    · have hge : M ≤ k := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by rw [hf a]; exact hge)]
      simp only [hf a, Nat.div_eq_sub_div hM hge, List.getElem_cons_succ, Nat.mod_eq_sub_mod hge]
      exact ih (by simp only [List.length_cons, Nat.mul_succ] at hk; omega)

lemma fragmentString_ofFn {M : ℕ} {Ω 𝒴 𝒳 : Type*} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) (n : ℕ) (ω : Ω) :
    fragmentString φ (List.ofFn fun i : Fin n ↦ Y (i.1 + 1) ω) =
      List.ofFn fun j : Fin (M * n) ↦ fragmentedProcess φ Y (j.1 + 1) ω := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  have hk : k < M * n := by simp only [List.length_ofFn] at hk₂; exact hk₂
  simp only [fragmentString_def]
  rw [flatMap_getElem_of_const_len φ.M_pos _ (fun _ ↦ List.length_ofFn) _ (by simpa using hk)]
  simp only [List.getElem_ofFn]
  have hdm : (k : ℤ) = (M : ℤ) * (k / M : ℕ) + (k % M : ℕ) := by
    exact_mod_cast (Nat.div_add_mod k M).symm
  have hidx : (k : ℤ) + 1 = (M : ℤ) * (((k / M + 1 : ℕ) : ℤ) - 1) + ((k % M : ℕ) + 1 : ℤ) := by
    rw [Nat.cast_add, Nat.cast_one]; linarith
  rw [hidx, fragmentedProcess_block φ Y (↑(k / M + 1)) ⟨k % M, Nat.mod_lt k φ.M_pos⟩ ω]
  exact congrArg (fun i : ℤ ↦ φ (Y i ω) _) (by simp)

end FragmentationDefs

/-! ### 2. Fragmented Loss, Cyclostationarity, Phase Randomization, and Birkhoff Convergence -/

section FragmentedLossAndPhase

variable {Ω 𝒴 𝒳 : Type*}

/-- Extended fragmented population log-loss
`L_X^{frag}(q) = ∑_{θ=1}^M E[-log₂ q(X_θ ∣ X_{θ-w}^{θ-1})]` (`eq:fragmented-population-loss`). -/
def fragPopulationLossENNReal [MeasurableSpace Ω] {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (w : ℕ) (q : ContextPredictor w 𝒳) : ℝ≥0∞ :=
  ∑ θ : Fin M, ∫⁻ ω, negLog2ENNReal (q (pastWindow (fragmentedProcess φ Y) (θ.1 + 1) w ω)
    (fragmentedProcess φ Y (θ.1 + 1) ω)) ∂μ

lemma fragPopulationLossENNReal_def [MeasurableSpace Ω] {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (w : ℕ) (q : ContextPredictor w 𝒳) :
    fragPopulationLossENNReal φ Y μ w q = ∑ θ : Fin M,
      ∫⁻ ω, negLog2ENNReal (q (pastWindow (fragmentedProcess φ Y) (θ.1 + 1) w ω)
        (fragmentedProcess φ Y (θ.1 + 1) ω)) ∂μ := by rfl

/-- Real-valued fragmented population log-loss `L_X^{frag}(q)` in bits per source symbol. -/
def fragPopulationLossReal [MeasurableSpace Ω] {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (w : ℕ) (q : ContextPredictor w 𝒳) : ℝ :=
  (fragPopulationLossENNReal φ Y μ w q).toReal

lemma fragPopulationLossReal_def [MeasurableSpace Ω] {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (w : ℕ) (q : ContextPredictor w 𝒳) :
    fragPopulationLossReal φ Y μ w q = (fragPopulationLossENNReal φ Y μ w q).toReal := by rfl

/-- Optimal fragmented `w`-context log-loss `ℒ_X^{frag}(w) = min_{q ∈ 𝒬_w^𝒳} L_X^{frag}(q)`
(`eq:optimal-fragmented-loss`). -/
def optimalFragLoss [MeasurableSpace Ω] {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (w : ℕ) : ℝ :=
  (⨅ q : ContextPredictor w 𝒳, fragPopulationLossENNReal φ Y μ w q).toReal

lemma optimalFragLoss_def [MeasurableSpace Ω] {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (w : ℕ) :
    optimalFragLoss φ Y μ w =
      (⨅ q : ContextPredictor w 𝒳, fragPopulationLossENNReal φ Y μ w q).toReal := by rfl

private def fragPathMap {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳) : (ℤ → 𝒴) → (ℤ → 𝒳) :=
  fun y j ↦ φ (y ((j - 1) / (M : ℤ) + 1)) ⟨((j - 1) % (M : ℤ)).toNat, mod_toNat_lt φ.M_pos j⟩

private lemma measurable_fragPathMap {M : ℕ} [Finite 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒳] (φ : FragmentationMap M 𝒴 𝒳) :
    Measurable (fragPathMap φ) :=
  measurable_pi_iff.mpr fun j ↦
    (measurable_of_finite_msc
      (fun y : 𝒴 ↦ φ y ⟨((j - 1) % (M : ℤ)).toNat, mod_toNat_lt φ.M_pos j⟩)).comp
      (measurable_pi_apply _)

private lemma fragPathMap_semiconj {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳) :
    shiftInt 𝒳 M ∘ fragPathMap φ = fragPathMap φ ∘ shiftInt 𝒴 1 := by
  ext y j
  have hm0 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr φ.M_pos.ne'
  have hsub : j + (M : ℤ) - 1 = (j - 1) + (M : ℤ) * 1 := by ring
  have hdiv : (j + (M : ℤ) - 1) / (M : ℤ) + 1 = (j - 1) / (M : ℤ) + 1 + 1 := by
    rw [hsub, Int.add_mul_ediv_left _ _ hm0]
  have hmod : (j + (M : ℤ) - 1) % (M : ℤ) = (j - 1) % (M : ℤ) := by
    rw [hsub, Int.add_mul_emod_self_left]
  simp only [Function.comp_apply, shiftInt_apply, fragPathMap, hdiv, hmod]

/-- **Cyclostationarity of the fragmented process:** if `{Y_i}` is two-sided stationary, then
`fragmentedProcess φ Y` is two-sided cyclostationary with period `M`. -/
theorem isTwoSidedCyclostationary_fragmentedProcess [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω}
    (hY : IsTwoSidedStationary Y μ) :
    IsTwoSidedCyclostationary (fragmentedProcess φ Y) μ M := by
  have hY' := isTwoSidedStationary_iff.mp hY
  refine isTwoSidedCyclostationary_iff.mpr
    ⟨aemeasurable_fragmentedProcess φ hY'.1, measurable_shiftInt M, ?_⟩
  have hlaw : pathLawZ μ (fragmentedProcess φ Y) = (pathLawZ μ Y).map (fragPathMap φ) := by
    rw [pathLawZ_def, pathLawZ_def,
      AEMeasurable.map_map_of_aemeasurable (measurable_fragPathMap φ).aemeasurable
        hY.aemeasurable_path]; rfl
  rw [hlaw, Measure.map_map (measurable_shiftInt M) (measurable_fragPathMap φ),
    fragPathMap_semiconj φ, ← Measure.map_map (measurable_fragPathMap φ) (measurable_shiftInt 1),
    hY'.2.map_eq]

/-- The phase-randomized fragmented process `X'_j(ω, θ) = X_{j + θ + 1}(ω)` on `Ω × Fin M`
(`proof:fragmentation`). -/
def phaseRandomizedProcess {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳) (Y : ℤ → Ω → 𝒴) :
    ℤ → (Ω × Fin M) → 𝒳 :=
  fun j p ↦ fragmentedProcess φ Y (j + (p.2.1 + 1)) p.1

lemma phaseRandomizedProcess_def {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳) (Y : ℤ → Ω → 𝒴) :
    phaseRandomizedProcess φ Y = fun j p ↦ fragmentedProcess φ Y (j + (p.2.1 + 1)) p.1 := by rfl

@[simp, grind =]
lemma phaseRandomizedProcess_apply {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳) (Y : ℤ → Ω → 𝒴)
    (j : ℤ) (ω : Ω) (θ : Fin M) :
    phaseRandomizedProcess φ Y j (ω, θ) = fragmentedProcess φ Y (j + (θ.1 + 1)) ω := by rfl

@[simp]
lemma pastWindow_phaseRandomizedProcess_zero {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) (v : ℕ) (ω : Ω) (θ : Fin M) :
    pastWindow (phaseRandomizedProcess φ Y) 0 v (ω, θ) =
      pastWindow (fragmentedProcess φ Y) (θ.1 + 1) v ω := by
  ext r; simp only [pastWindow_apply, phaseRandomizedProcess_apply]; congr 1; omega

private lemma measurable_eval_fin {M : ℕ} [MeasurableSpace 𝒳] :
    Measurable (fun q : (Fin M → 𝒳) × Fin M ↦ q.1 q.2) := by
  intro s hs
  rw [show (fun q : (Fin M → 𝒳) × Fin M ↦ q.1 q.2) ⁻¹' s =
      ⋃ θ : Fin M, ((fun f : Fin M → 𝒳 ↦ f θ) ⁻¹' s) ×ˢ {θ} by ext ⟨f, θ⟩; simp]
  exact MeasurableSet.iUnion fun θ ↦ ((measurable_pi_apply θ) hs).prod (measurableSet_singleton θ)

lemma measurable_phaseRandomizedProcess {M : ℕ} {Ω 𝒴 𝒳 : Type*} [MeasurableSpace Ω]
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} (hY : ∀ i, Measurable (Y i)) (j : ℤ) :
    Measurable (phaseRandomizedProcess φ Y j) := by
  let g : Ω → (Fin M → 𝒳) := fun ω θ ↦ fragmentedProcess φ Y (j + (θ.1 + 1)) ω
  have hg : Measurable g :=
    measurable_pi_iff.mpr fun θ ↦ measurable_fragmentedProcess φ hY (j + (θ.1 + 1))
  exact measurable_eval_fin.comp ((hg.comp measurable_fst).prodMk measurable_snd)

lemma aemeasurable_phaseRandomizedProcess [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω}
    (hY : ∀ i, AEMeasurable (Y i) μ) (j : ℤ) :
    let _ : NeZero M := ⟨φ.M_pos.ne'⟩
    AEMeasurable (phaseRandomizedProcess φ Y j)
      (μ.prod (PMF.uniformFintype (Fin M)).toMeasure) := by
  have _ : NeZero M := ⟨φ.M_pos.ne'⟩
  have hg : AEMeasurable (fun ω (θ : Fin M) ↦ fragmentedProcess φ Y (j + (θ.1 + 1)) ω) μ :=
    AEMeasurable.of_eval fun θ ↦ aemeasurable_fragmentedProcess φ hY (j + (θ.1 + 1))
  exact measurable_eval_fin.comp_aemeasurable
    ((hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable)

private lemma measurable_phaseShiftMap {M : ℕ} [MeasurableSpace 𝒳] :
    Measurable (fun q : (ℤ → 𝒳) × Fin M ↦ shiftInt 𝒳 (q.2.1 + 1) q.1) := by
  refine measurable_pi_iff.mpr fun j s hs ↦ ?_
  rw [show (fun q : (ℤ → 𝒳) × Fin M ↦ shiftInt 𝒳 (q.2.1 + 1) q.1 j) ⁻¹' s =
      ⋃ θ : Fin M, ((fun x : ℤ → 𝒳 ↦ x (j + (θ.1 + 1))) ⁻¹' s) ×ˢ {θ} by
    ext ⟨x, θ⟩; simp [shiftInt_apply]]
  exact MeasurableSet.iUnion fun θ ↦
    ((measurable_pi_apply (j + (θ.1 + 1))) hs).prod (measurableSet_singleton θ)

private def succFinMod (M : ℕ) [NeZero M] (θ : Fin M) : Fin M :=
  if h : θ.1 + 1 < M then ⟨θ.1 + 1, h⟩ else 0

private lemma succFinMod_bijective (M : ℕ) [NeZero M] : Function.Bijective (succFinMod M) := by
  refine (Fintype.bijective_iff_injective_and_card (succFinMod M)).mpr ⟨fun a b hab ↦ ?_, rfl⟩
  dsimp only [succFinMod] at hab
  split_ifs at hab with ha hb hb <;> simp only [Fin.ext_iff, Fin.val_zero] at hab <;>
    exact Fin.ext (by have := a.isLt; have := b.isLt; omega)

/-- **Stationarity of the phase-randomized process:** if `{Y_i}` is two-sided stationary, then
`phaseRandomizedProcess φ Y` is stationary under `μ.prod (PMF.uniformFintype (Fin M)).toMeasure`. -/
theorem isTwoSidedStationary_phaseRandomizedProcess [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [SFinite μ]
    (hY : IsTwoSidedStationary Y μ) :
    let _ : NeZero M := ⟨φ.M_pos.ne'⟩
    IsTwoSidedStationary (phaseRandomizedProcess φ Y)
      (μ.prod (PMF.uniformFintype (Fin M)).toMeasure) := by
  have _ : NeZero M := ⟨φ.M_pos.ne'⟩
  let νM : Measure (Fin M) := (PMF.uniformFintype (Fin M)).toMeasure
  have hX_cyc := isTwoSidedCyclostationary_iff.mp (isTwoSidedCyclostationary_fragmentedProcess φ hY)
  have hpX : AEMeasurable (fun ω j ↦ fragmentedProcess φ Y j ω) μ := AEMeasurable.of_eval hX_cyc.1
  let pXm := hpX.mk (fun ω j ↦ fragmentedProcess φ Y j ω)
  let Q := pathLawZ μ (fragmentedProcess φ Y)
  have hQ_map : μ.map pXm = Q := by
    dsimp only [Q]; rw [pathLawZ_def, ← Measure.map_congr hpX.ae_eq_mk]
  have _ : SFinite Q := by dsimp only [Q]; rw [pathLawZ_def]; exact inferInstance
  let F : (ℤ → 𝒳) × Fin M → (ℤ → 𝒳) := fun q ↦ shiftInt 𝒳 (q.2.1 + 1) q.1
  have hlaw : pathLawZ (μ.prod νM) (phaseRandomizedProcess φ Y) = (Q.prod νM).map F := by
    have hae : (fun p : Ω × Fin M ↦ fun j ↦ phaseRandomizedProcess φ Y j p) =ᵐ[μ.prod νM]
        F ∘ Prod.map pXm id := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := νM)).ae hpX.ae_eq_mk]
        with ⟨ω, θ⟩ hω
      ext j; simpa [F, shiftInt_apply] using congrFun hω (j + (θ.1 + 1))
    rw [pathLawZ_def, Measure.map_congr hae,
      ← Measure.map_map measurable_phaseShiftMap (hpX.measurable_mk.prodMap measurable_id),
      ← Measure.map_prod_map μ νM hpX.measurable_mk measurable_id, hQ_map, Measure.map_id]
  let T : (ℤ → 𝒳) × Fin M → (ℤ → 𝒳) × Fin M :=
    fun q ↦ (if q.2.1 + 1 = M then shiftInt 𝒳 M q.1 else q.1, succFinMod M q.2)
  have hT_meas : Measurable T :=
    (Measurable.ite
      ((MeasurableSet.of_discrete (s := {θ : Fin M | θ.1 + 1 = M})).preimage measurable_snd)
      ((measurable_shiftInt M).comp measurable_fst) measurable_fst).prodMk
      ((measurable_of_finite_msc (succFinMod M)).comp measurable_snd)
  have hT_mp : MeasurePreserving T (Q.prod νM) (Q.prod νM) := by
    refine ⟨hT_meas, ?_⟩; ext A hA
    rw [Measure.map_apply hT_meas hA, Measure.prod_apply_symm (hT_meas hA),
      Measure.prod_apply_symm hA, lintegral_fintype, lintegral_fintype]
    refine Fintype.sum_bijective (succFinMod M) (succFinMod_bijective M) _ _ fun θ ↦ ?_
    rw [show νM {θ} = νM {succFinMod M θ} by simp [νM]]; congr 1
    by_cases hθ : θ.1 + 1 = M
    · rw [show (fun x ↦ (x, θ)) ⁻¹' (T ⁻¹' A) =
          (shiftInt 𝒳 M) ⁻¹' ((fun x ↦ (x, succFinMod M θ)) ⁻¹' A) by ext x; simp [T, hθ]]
      exact hX_cyc.2.measure_preimage
        ((hA.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)
    · rw [show (fun x ↦ (x, θ)) ⁻¹' (T ⁻¹' A) =
          (fun x ↦ (x, succFinMod M θ)) ⁻¹' A by ext x; simp [T, hθ]]
  have hcomm : shiftInt 𝒳 1 ∘ F = F ∘ T := by
    ext ⟨x, θ⟩ j; dsimp only [Function.comp_apply, F, T, succFinMod]
    split_ifs with h1 h2 h2 <;> simp only [shiftInt_apply]
    · exfalso; omega
    · congr 1; omega
    · rw [show ((0 : Fin M) : ℕ) = 0 from rfl]; congr 1; omega
    · exfalso; have := θ.isLt; omega
  refine isTwoSidedStationary_iff.mpr
    ⟨aemeasurable_phaseRandomizedProcess φ hY.aemeasurable, measurable_shiftInt 1, ?_⟩
  rw [hlaw, Measure.map_map (measurable_shiftInt 1) measurable_phaseShiftMap, hcomm,
    ← Measure.map_map measurable_phaseShiftMap hT_meas, hT_mp.map_eq]

lemma fragPopulationLossENNReal_eq_mul_sourceLossENNReal [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [SFinite μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (v : ℕ) (q : ContextPredictor v 𝒳) :
    let _ : NeZero M := ⟨φ.M_pos.ne'⟩
    (M : ℝ≥0∞) * sourceLossENNReal (phaseRandomizedProcess φ Y)
        (μ.prod (PMF.uniformFintype (Fin M)).toMeasure) v q =
      fragPopulationLossENNReal φ Y μ v q := by
  dsimp only; have _ : NeZero M := ⟨φ.M_pos.ne'⟩
  let νM : Measure (Fin M) := (PMF.uniformFintype (Fin M)).toMeasure
  have hX' := aemeasurable_phaseRandomizedProcess φ hY
  have hf_ae : AEMeasurable (fun p : Ω × Fin M ↦
      negLog2ENNReal (q (pastWindow (phaseRandomizedProcess φ Y) 0 v p)
        (phaseRandomizedProcess φ Y 0 p))) (μ.prod νM) :=
    (measurable_of_finite_msc
      (fun z : (Fin v → 𝒳) × 𝒳 ↦ negLog2ENNReal (q z.1 z.2))).comp_aemeasurable
      ((aemeasurable_pastWindow hX' 0 v).prodMk (hX' 0))
  rw [sourceLossENNReal_def, lintegral_prod_symm _ hf_ae, lintegral_fintype, Finset.mul_sum,
    fragPopulationLossENNReal_def]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [show νM {θ} = (M : ℝ≥0∞)⁻¹ by simp [νM], mul_comm (∫⁻ ω, _ ∂μ) _, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr φ.M_pos.ne') (ENNReal.natCast_ne_top M), one_mul]
  simp_rw [pastWindow_phaseRandomizedProcess_zero, phaseRandomizedProcess_apply, zero_add]

lemma optimalFragLoss_eq_mul_optimalSourceLoss [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (v : ℕ) :
    let _ : NeZero M := ⟨φ.M_pos.ne'⟩
    optimalFragLoss φ Y μ v = (M : ℝ) *
      optimalSourceLoss (phaseRandomizedProcess φ Y)
        (μ.prod (PMF.uniformFintype (Fin M)).toMeasure) v := by
  dsimp only; have _ : NeZero M := ⟨φ.M_pos.ne'⟩
  have hinf : (⨅ q : ContextPredictor v 𝒳, fragPopulationLossENNReal φ Y μ v q) =
      (M : ℝ≥0∞) * ⨅ q : ContextPredictor v 𝒳, sourceLossENNReal (phaseRandomizedProcess φ Y)
        (μ.prod (PMF.uniformFintype (Fin M)).toMeasure) v q := by
    simp_rw [← fragPopulationLossENNReal_eq_mul_sourceLossENNReal φ hY v]
    exact (ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.mpr φ.M_pos.ne')
      (ENNReal.natCast_ne_top M)).symm
  rw [optimalFragLoss_def, optimalSourceLoss_def, hinf, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Optimal fragmented `w`-context log-loss equals `M` times the conditional entropy of the
phase-randomized process (`eq:frag-loss-phase-randomized`). -/
theorem optimalFragLoss_eq_mul_condEntropy2 [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (v : ℕ) :
    let _ : NeZero M := ⟨φ.M_pos.ne'⟩
    optimalFragLoss φ Y μ v = (M : ℝ) *
      condEntropy2 (phaseRandomizedProcess φ Y 0)
        (pastWindow (phaseRandomizedProcess φ Y) 0 v)
        (μ.prod (PMF.uniformFintype (Fin M)).toMeasure) := by
  dsimp only; have _ : NeZero M := ⟨φ.M_pos.ne'⟩
  rw [optimalFragLoss_eq_mul_optimalSourceLoss φ hY v,
    optimalSourceLoss_eq_condEntropy2 (aemeasurable_phaseRandomizedProcess φ hY) v]

theorem optimalFragLoss_antitone [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) {v₁ v₂ : ℕ} (hv : v₁ ≤ v₂) :
    optimalFragLoss φ Y μ v₂ ≤ optimalFragLoss φ Y μ v₁ := by
  have _ : Fintype 𝒳 := Fintype.ofFinite 𝒳; have _ : NeZero M := ⟨φ.M_pos.ne'⟩
  rw [optimalFragLoss_eq_mul_optimalSourceLoss φ hY v₂,
    optimalFragLoss_eq_mul_optimalSourceLoss φ hY v₁]
  exact mul_le_mul_of_nonneg_left
    (optimalSourceLoss_antitone (aemeasurable_phaseRandomizedProcess φ hY) hv) (Nat.cast_nonneg M)

private lemma fragBlock_idx_bounds {M : ℕ} (hM : 1 < M) (w : ℕ) {j : ℤ}
    (hj1 : 1 - (w : ℤ) ≤ j) (hj2 : j ≤ M) :
    0 ≤ (j - 1) / (M : ℤ) + w ∧ (j - 1) / (M : ℤ) + w ≤ w := by
  have hm_pos : (0 : ℤ) < M := Int.natCast_pos.mpr (lt_trans Nat.zero_lt_one hM)
  have hmw : -(M : ℤ) * (w : ℤ) ≤ j - 1 := by
    nlinarith [show (1 : ℤ) ≤ M by omega, Nat.cast_nonneg (α := ℤ) w]
  have hdiv_ge : -(w : ℤ) ≤ (j - 1) / (M : ℤ) := by
    have hmul := Int.ediv_le_ediv hm_pos hmw
    rwa [neg_mul, Int.neg_ediv_of_dvd (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ hm_pos.ne'] at hmul
  have hdiv_le : (j - 1) / (M : ℤ) ≤ 0 := by
    rcases le_or_gt 0 (j - 1) with h0 | h0
    · exact le_of_eq (Int.ediv_eq_zero_of_lt h0 (by omega))
    · exact le_of_lt (Int.ediv_neg_of_neg_of_pos h0 hm_pos)
  omega

private lemma integrable_comp_finite {Ω α : Type*} [MeasurableSpace Ω] [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → α} (hZ : AEMeasurable Z μ) (f : α → ℝ) : Integrable (fun ω ↦ f (Z ω)) μ := by
  have _ : Fintype α := Fintype.ofFinite α
  exact Integrable.of_bound ((measurable_of_finite_msc f).comp_aemeasurable hZ).aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun u : α ↦ |f u|) (ae_of_all μ fun ω ↦ by
      simpa only [Real.norm_eq_abs] using Finset.le_sup' (f := fun u : α ↦ |f u|)
        (Finset.mem_univ (Z ω)))

private lemma integral_fin_sum {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {μ : Measure Ω}
    {f : Fin M → Ω → ℝ} (hf : ∀ θ, Integrable (f θ) μ) :
    ∫ ω, (∑ θ : Fin M, f θ ω) ∂μ = ∑ θ : Fin M, ∫ ω, f θ ω ∂μ := by
  have hint : ∀ (k : ℕ) (g : Fin k → Ω → ℝ), (∀ j, Integrable (g j) μ) →
      Integrable (fun ω ↦ ∑ j : Fin k, g j ω) μ ∧
      ∫ ω, (∑ j : Fin k, g j ω) ∂μ = ∑ j : Fin k, ∫ ω, g j ω ∂μ := fun k g hg ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      obtain ⟨hi, heq⟩ := ih (fun j ↦ g j.castSucc) fun j ↦ hg j.castSucc
      simp_rw [Fin.sum_univ_castSucc]
      exact ⟨hi.add (hg (Fin.last m)), by rw [integral_add hi (hg (Fin.last m)), heq]⟩
  exact (hint M f hf).2

/-- **Ergodic empirical-to-population fragmented log-loss convergence** (`main.tex` footnote at
`eq:fragmented-population-loss`): for any two-sided ergodic source `{Y_i}` and any predictor `q`
with finite fragmented loss, `n⁻¹ * empiricalLossReal q (fragmentString φ (Y_1^n)) → L_X^{frag}(q)`
`μ`-almost surely. -/
theorem tendsto_ae_empiricalFragLoss [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedErgodic Y μ) (w : ℕ) {q : ContextPredictor w 𝒳}
    (hq : fragPopulationLossENNReal φ Y μ w q ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      empiricalLossReal q (fragmentString φ (List.ofFn fun i : Fin n ↦ Y (i.1 + 1) ω)))
      atTop (𝓝 (fragPopulationLossReal φ Y μ w q)) := by
  have _ : Fintype 𝒳 := Fintype.ofFinite 𝒳; have _ : Fintype 𝒴 := Fintype.ofFinite 𝒴
  have _ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  have _ : Nonempty 𝒴 := ⟨Y 0 (Classical.arbitrary Ω)⟩
  have hstat := hY.isTwoSidedStationary
  let W : ℕ → Ω → Fin (w + 1) → 𝒴 :=
    slidingBlockFactor (fun (y : ℕ → 𝒴) (r : Fin (w + 1)) ↦ y r.1) (posView Y (1 - (w : ℤ)))
  have hW_erg : IsErgodicProcess W μ :=
    (hY.isErgodicProcess_posView (1 - (w : ℤ))).slidingBlockFactor
      (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1)
  let X := fragmentedProcess φ Y
  let evalF : (Fin (w + 1) → 𝒴) → (j : ℤ) → 1 - (w : ℤ) ≤ j → j ≤ M → 𝒳 :=
    fun u j hj1 hj2 ↦ φ (u ⟨((j - 1) / (M : ℤ) + w).toNat, by
      have hb := fragBlock_idx_bounds φ.one_lt_M w hj1 hj2; omega⟩)
      ⟨((j - 1) % (M : ℤ)).toNat, mod_toNat_lt φ.M_pos j⟩
  have hevalF_eq : ∀ (k : ℕ) (ω : Ω) (j : ℤ) (hj1 : 1 - (w : ℤ) ≤ j) (hj2 : j ≤ M),
      evalF (W k ω) j hj1 hj2 = X (j + (M : ℤ) * k) ω := fun k ω j hj1 hj2 ↦ by
    have hb := (fragBlock_idx_bounds φ.one_lt_M w hj1 hj2).1
    simp only [evalF, W, slidingBlockFactor_apply, TauCeti.Probability.processShift_apply,
      posView_apply, X]
    rw [fragmentedProcess_add_mul_period φ Y k j ω, fragmentedProcess_def]
    exact congrArg (fun y ↦ φ y ⟨((j - 1) % (M : ℤ)).toNat, mod_toNat_lt φ.M_pos j⟩)
      (congrArg (Y · ω) (by omega))
  let evalPast : (Fin (w + 1) → 𝒴) → Fin M → Fin w → 𝒳 := fun u θ r ↦
    evalF u ((θ.1 + 1 : ℤ) - w + r.1) (by omega) (by have := r.isLt; have := θ.isLt; omega)
  let evalCur : (Fin (w + 1) → 𝒴) → Fin M → 𝒳 := fun u θ ↦
    evalF u (θ.1 + 1) (by omega) (by have := θ.isLt; omega)
  have hevalPast_eq : ∀ k θ ω,
      evalPast (W k ω) θ = pastWindow X ((M : ℤ) * k + (θ.1 + 1)) w ω := fun k θ ω ↦ by
    ext r; simp only [evalPast, pastWindow_apply, hevalF_eq]; exact congrArg (X · ω) (by ring)
  have hevalCur_eq : ∀ k θ ω, evalCur (W k ω) θ = X ((M : ℤ) * k + (θ.1 + 1)) ω := fun k θ ω ↦ by
    simp only [evalCur, hevalF_eq, add_comm]
  let termLoss : Fin M → (Fin (w + 1) → 𝒴) → ℝ := fun θ u ↦
    (negLog2ENNReal (q (evalPast u θ) (evalCur u θ))).toReal
  let blockLoss : (Fin (w + 1) → 𝒴) → ℝ := fun u ↦ ∑ θ : Fin M, termLoss θ u
  have hbirkhoff := hW_erg.ae_tendsto_cesaro_integral (measurable_of_finite_msc blockLoss)
    (integrable_comp_finite (hW_erg.aemeasurable 0) blockLoss)
  have hsum_top : ∀ θ ∈ (Finset.univ : Finset (Fin M)),
      ∫⁻ ω, negLog2ENNReal (q (pastWindow X (θ.1 + 1) w ω) (X (θ.1 + 1) ω)) ∂μ ≠ ∞ :=
    fun θ hθ ↦ ENNReal.sum_ne_top.mp (fragPopulationLossENNReal_def φ Y μ w q ▸ hq) θ hθ
  have hθ_meas : ∀ θ : Fin M, AEMeasurable (fun ω ↦
      negLog2ENNReal (q (pastWindow X (θ.1 + 1) w ω) (X (θ.1 + 1) ω))) μ := fun θ ↦
    (measurable_of_finite_msc
      (fun p : (Fin w → 𝒳) × 𝒳 ↦ negLog2ENNReal (q p.1 p.2))).comp_aemeasurable
      ((aemeasurable_pastWindow (aemeasurable_fragmentedProcess φ hstat.aemeasurable)
        (θ.1 + 1) w).prodMk (aemeasurable_fragmentedProcess φ hstat.aemeasurable (θ.1 + 1)))
  have hae_0 : ∀ θ : Fin M, ∀ᵐ ω ∂μ, q (evalPast (W 0 ω) θ) (evalCur (W 0 ω) θ) ≠ 0 := fun θ ↦ by
    filter_upwards [ae_lt_top' (hθ_meas θ) (hsum_top θ (Finset.mem_univ θ))] with ω hω
    simpa [hevalPast_eq 0 θ ω, hevalCur_eq 0 θ ω] using
      (negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).1 hω.ne
  have hae_k : ∀ᵐ ω ∂μ, ∀ (k : ℕ) (θ : Fin M),
      q (evalPast (W k ω) θ) (evalCur (W k ω) θ) ≠ 0 := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro θ
    have hm : MeasurableSet {u : Fin (w + 1) → 𝒴 | q (evalPast u θ) (evalCur u θ) = 0} :=
      (Set.toFinite _).measurableSet
    have h0 := hae_0 θ; rw [ae_iff] at h0 ⊢; simp only [not_not] at h0 ⊢
    exact ((hW_erg.isStationaryProcess.identDistrib_coord k).measure_mem_eq hm).trans h0
  have hint_eq : ∫ ω', blockLoss (W 0 ω') ∂μ = fragPopulationLossReal φ Y μ w q := by
    rw [integral_fin_sum fun θ ↦ integrable_comp_finite (hW_erg.aemeasurable 0) (termLoss θ),
      fragPopulationLossReal_def, fragPopulationLossENNReal_def, ENNReal.toReal_sum hsum_top]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [← integral_toReal (hθ_meas θ) (by
      filter_upwards [hae_0 θ] with ω hω
      rw [hevalPast_eq 0 θ ω, hevalCur_eq 0 θ ω, Nat.cast_zero, mul_zero, zero_add] at hω
      exact lt_top_iff_ne_top.mpr ((negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).2 hω))]
    refine integral_congr_ae (ae_of_all μ fun ω' ↦ ?_); dsimp only [termLoss]
    rw [hevalPast_eq 0 θ ω', hevalCur_eq 0 θ ω', Nat.cast_zero, mul_zero, zero_add]
  filter_upwards [hbirkhoff, hae_k] with ω hω_birk hω_nz
  rw [hint_eq] at hω_birk
  let lossAt : ℕ → ℝ := fun u ↦
    (negLog2ENNReal (q (pastWindow X (u + 1 : ℤ) w ω) (X (u + 1 : ℤ) ω))).toReal
  let C : ℝ := ∑ u ∈ Finset.range w, lossAt u
  have hsub_lim := hω_birk.sub (by
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C)
  rw [sub_zero] at hsub_lim; refine hsub_lim.congr' ?_
  rw [Filter.EventuallyEq, eventually_atTop]; refine ⟨w, fun n hn ↦ ?_⟩
  have hwm : w ≤ M * n := le_trans hn (Nat.le_mul_of_pos_left n φ.M_pos)
  have hnz_u : ∀ u : ℕ, q (pastWindow X (u + 1 : ℤ) w ω) (X (u + 1 : ℤ) ω) ≠ 0 := fun u ↦ by
    have h := hω_nz (u / M) ⟨u % M, Nat.mod_lt u φ.M_pos⟩
    have hidx : (M : ℤ) * ↑(u / M) + (↑(u % M) + 1) = (u : ℤ) + 1 := by
      exact_mod_cast (by have := Nat.div_add_mod u M; omega : M * (u / M) + (u % M + 1) = u + 1)
    rwa [hevalPast_eq (u / M) ⟨u % M, Nat.mod_lt u φ.M_pos⟩ ω,
      hevalCur_eq (u / M) ⟨u % M, Nat.mod_lt u φ.M_pos⟩ ω, hidx] at h
  have hfull : ∀ m : ℕ, ∑ k ∈ Finset.range m, blockLoss (W k ω) =
      ∑ u ∈ Finset.range (M * m), lossAt u := fun m ↦ by
    have hblk : ∀ k : ℕ, blockLoss (W k ω) = ∑ t ∈ Finset.range M, lossAt (M * k + t) := fun k ↦ by
      rw [← Fin.sum_univ_eq_sum_range (fun t ↦ lossAt (M * k + t)) M]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_; dsimp only [termLoss, lossAt]
      rw [hevalPast_eq k θ ω, hevalCur_eq k θ ω,
        show (M : ℤ) * k + (θ.1 + 1 : ℤ) = ((M * k + θ.1 : ℕ) : ℤ) + 1 by push_cast; ring]
    rw [Finset.sum_congr rfl fun k _ ↦ hblk k]
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
  let sX : List 𝒳 := List.ofFn fun k : Fin (M * n) ↦ X (k.1 + 1) ω
  have hlen : sX.length = M * n := List.length_ofFn
  have h1 (i : Fin (sX.length - w)) :
      (fun j : Fin w ↦ sX[i.1 + j.1]'(by omega)) = pastWindow X ((i.1 + w : ℕ) + 1 : ℤ) w ω :=
    funext fun j ↦ by
      simp only [sX, List.getElem_ofFn, pastWindow_apply]; exact congrArg (X · ω) (by omega)
  have h2 (i : Fin (sX.length - w)) :
      sX[i.1 + w]'(by omega) = X ((i.1 + w : ℕ) + 1 : ℤ) ω := by simp only [sX, List.getElem_ofFn]
  have hsum_split : (∑ k ∈ Finset.range n, blockLoss (W k ω)) - C =
      empiricalLossReal q (fragmentString φ (List.ofFn fun i : Fin n ↦ Y (i.1 + 1) ω)) := by
    rw [hfull n, ← Finset.sum_range_add_sum_Ico lossAt hwm, add_sub_cancel_left,
      fragmentString_ofFn]; change _ = empiricalLossReal q sX
    rw [empiricalLossReal_eq_sum_of_ne_top (q := q) (s := sX) fun i ↦ by
      rw [h1 i, h2 i]; exact hnz_u (i.1 + w)]; symm
    refine Finset.sum_bij (fun (i : Fin (sX.length - w)) _ ↦ i.1 + w)
      (fun i _ ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_left w i.1, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun u hu ↦ ⟨⟨u - w, by rw [Finset.mem_Ico] at hu; omega⟩, Finset.mem_univ _, by
        dsimp; rw [Finset.mem_Ico] at hu; omega⟩) fun i _ ↦ by
      rw [h1 i, h2 i]; exact (toReal_negLog2ENNReal (hnz_u (i.1 + w)) (PMF.coe_le_one _ _)).symm
  rw [← mul_sub, hsum_split]

end FragmentedLossAndPhase

/-! ### 3. The Fragmentation Excess-Loss Theorem (`thm:fragmentation`) -/

section FragmentationTheorem

variable {Ω 𝒴 𝒳 : Type*}

private lemma condEntropy2_subsingleton_left [MeasurableSpace Ω] {α β : Type*}
    [Fintype α] [Subsingleton α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (U : Ω → α) {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    condEntropy2 U V P = 0 := by
  have _ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  let c : α := U (Classical.arbitrary Ω)
  have hU_eq : U = fun _ ↦ c := funext fun ω ↦ Subsingleton.elim (U ω) c
  rw [condEntropy2_def, hU_eq, condEntropyRVReal_const_left c hV, zero_div]

private lemma condMutualInfo2_subsingleton_snd [MeasurableSpace Ω] {α β γ : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [Subsingleton β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} (V : Ω → β) {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hW : AEMeasurable W P) :
    condMutualInfo2 U V W P = 0 := by
  have _ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hV : AEMeasurable V P :=
    (show V = fun _ ↦ V (Classical.arbitrary Ω) from funext fun ω ↦ Subsingleton.elim _ _) ▸
      aemeasurable_const
  rw [condMutualInfo2_def, (condMutualInfoRVReal_eq_zero_iff hU hV hW).mpr fun x y w ↦ ?_,
    zero_div]
  simp [show V ⁻¹' {y} = Set.univ from by ext ω; simp [Subsingleton.elim (V ω) y]]

private lemma shannonEntropyRVReal_comp_injective [MeasurableSpace Ω] {α β : Type*}
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {f : α → β} (hf : Function.Injective f) {U : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    shannonEntropyRVReal (f ∘ U) P = shannonEntropyRVReal U P := by
  have _ : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  have hmap : P.map (f ∘ U) = ((P.map U).toPMF.map f).toMeasure := by
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_of_finite_msc f).aemeasurable hU]
    conv_lhs => rw [← (P.map U).toPMF_toMeasure]
    exact PMF.toMeasure_map f (P.map U).toPMF (measurable_of_finite_msc f)
  rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_map_of_injective _ hf, shannonEntropyRVReal_def,
    ← shannonEntropyReal_toMeasure, (P.map U).toPMF_toMeasure]

private lemma condEntropy2_comp_injective_left [MeasurableSpace Ω] {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {f : α → β} (hf : Function.Injective f) {U : Ω → α}
    {V : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropy2 (f ∘ U) V P = condEntropy2 U V P := by
  have h1 := shannonEntropyRVReal_prod_eq_right
    ((measurable_of_finite_msc f).comp_aemeasurable hU) hV
  have h2 := shannonEntropyRVReal_prod_eq_right hU hV
  have hjoint : shannonEntropyRVReal (fun ω ↦ ((f ∘ U) ω, V ω)) P =
      shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P :=
    shannonEntropyRVReal_comp_injective (f := Prod.map f (id : γ → γ))
      (fun a b h ↦ Prod.ext (hf (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2) (hU.prodMk hV)
  rw [condEntropy2_def, condEntropy2_def]; congr 1; linarith

private lemma condEntropy2_comp_injective_right [MeasurableSpace Ω] {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {g : β → γ} (hg : Function.Injective g) {U : Ω → α}
    {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropy2 U (g ∘ V) P = condEntropy2 U V P := by
  have _ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have _ : Nonempty β := ⟨V (Classical.arbitrary Ω)⟩
  have hgV : AEMeasurable (g ∘ V) P := (measurable_of_finite_msc g).comp_aemeasurable hV
  refine le_antisymm ?_ (condEntropy2_le_comp_right hU hV (measurable_of_finite_msc g))
  conv_rhs => rw [← show Function.invFun g ∘ (g ∘ V) = V from
    funext fun ω ↦ Function.leftInverse_invFun hg (V ω)]
  exact condEntropy2_le_comp_right hU hgV (measurable_of_finite_msc (Function.invFun g))

private lemma condEntropy2_pi_fin [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {γ : Type*} [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ∀ k : Fin n, Ω → α k} (hU : ∀ k, AEMeasurable (U k) P)
    {W : Ω → γ} (hW : AEMeasurable W P) :
    condEntropy2 (fun ω (k : Fin n) ↦ U k ω) W P = ∑ k : Fin n,
      condEntropy2 (U k) (fun ω ↦ (fun j : Fin k.1 ↦ U ⟨j.1, j.isLt.trans k.isLt⟩ ω, W ω)) P := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]; exact condEntropy2_subsingleton_left _ hW
  | @succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, measurable_of_finite_msc _, measurable_of_finite_msc _⟩
    have hcomp : (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
        e ∘ fun ω (k : Fin (m + 1)) ↦ U k ω :=
      funext fun ω ↦ Prod.ext rfl (funext fun _ ↦ rfl)
    rw [← condEntropy2_comp_equiv_left e (AEMeasurable.of_eval hU) hW, ← hcomp,
      condEntropy2_prod_left (hU (Fin.last m)) (AEMeasurable.of_eval fun j ↦ hU j.castSucc) hW,
      ih (fun j ↦ hU j.castSucc), Fin.sum_univ_castSucc]
    rfl

private lemma measurable_eval_fin_pair {M : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {f : Fin M → Ω → α} (hf : ∀ θ, Measurable (f θ)) :
    Measurable (fun p : Ω × Fin M ↦ f p.2 p.1) :=
  measurable_eval_fin.comp (((measurable_pi_iff.mpr hf).comp measurable_fst).prodMk measurable_snd)

private lemma condEntropy2_phase_cond [MeasurableSpace Ω] {M : ℕ} [NeZero M]
    {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Fin M → Ω → α} {V : Fin M → Ω → β}
    (hU : ∀ θ, AEMeasurable (U θ) μ) (hV : ∀ θ, AEMeasurable (V θ) μ) :
    (M : ℝ) * condEntropy2 (fun p : Ω × Fin M ↦ U p.2 p.1)
        (fun p : Ω × Fin M ↦ (p.2, V p.2 p.1))
        (μ.prod (PMF.uniformFintype (Fin M)).toMeasure) =
      ∑ θ : Fin M, condEntropy2 (U θ) (V θ) μ := by
  set νM : Measure (Fin M) := (PMF.uniformFintype (Fin M)).toMeasure
  let Um : Fin M → Ω → α := fun θ ↦ (hU θ).mk (U θ)
  let Vm : Fin M → Ω → β := fun θ ↦ (hV θ).mk (V θ)
  have hUm_meas : ∀ θ, Measurable (Um θ) := fun θ ↦ (hU θ).measurable_mk
  have hVm_meas : ∀ θ, Measurable (Vm θ) := fun θ ↦ (hV θ).measurable_mk
  have hUm_prod : Measurable (fun p : Ω × Fin M ↦ Um p.2 p.1) := measurable_eval_fin_pair hUm_meas
  have hVm_prod : Measurable (fun p : Ω × Fin M ↦ (p.2, Vm p.2 p.1)) :=
    measurable_snd.prodMk (measurable_eval_fin_pair hVm_meas)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hU_ae : (fun p : Ω × Fin M ↦ U p.2 p.1) =ᵐ[μ.prod νM] fun p ↦ Um p.2 p.1 :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := νM)).ae
      (ae_all_iff.mpr fun θ ↦ (hU θ).ae_eq_mk)).mono fun p hp ↦ hp p.2
  have hV_ae : (fun p : Ω × Fin M ↦ (p.2, V p.2 p.1)) =ᵐ[μ.prod νM]
      fun p ↦ (p.2, Vm p.2 p.1) :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := νM)).ae
      (ae_all_iff.mpr fun θ ↦ (hV θ).ae_eq_mk)).mono fun p hp ↦ Prod.ext rfl (hp p.2)
  let Pprod := (μ.prod νM).map (fun p : Ω × Fin M ↦ (Um p.2 p.1, (p.2, Vm p.2 p.1)))
  let Pω : Fin M → Measure (α × β) := fun θ ↦ μ.map (fun ω ↦ (Um θ ω, Vm θ ω))
  have hprod_fib : ∀ (θ : Fin M) {S : Set (Ω × Fin M)} (hS : MeasurableSet S) {A : Set Ω},
      (∀ ω θ', (ω, θ') ∈ S ↔ θ' = θ ∧ ω ∈ A) → (μ.prod νM) S = (M : ℝ≥0∞)⁻¹ * μ A := by
    intro θ S hS A hSA
    rw [Measure.prod_apply_symm hS, lintegral_fintype, Finset.sum_eq_single θ (fun θ' _ hne ↦ by
      rw [show (fun ω ↦ (ω, θ')) ⁻¹' S = ∅ by ext ω; simp [hSA, hne], measure_empty, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ θ) h), show νM {θ} = (M : ℝ≥0∞)⁻¹ by simp [νM], mul_comm]
    congr 2; ext ω; simp [hSA]
  have hpt : ∀ (θ : Fin M) (a : α) (b : β),
      Pprod.real {(a, (θ, b))} = (M : ℝ)⁻¹ * (Pω θ).real {(a, b)} := fun θ a b ↦ by
    have hS := hprod_fib θ ((hUm_prod.prodMk hVm_prod) (measurableSet_singleton _))
      (S := (fun p ↦ (Um p.2 p.1, (p.2, Vm p.2 p.1))) ⁻¹' {(a, (θ, b))})
      (A := (fun ω ↦ (Um θ ω, Vm θ ω)) ⁻¹' {(a, b)}) fun ω θ' ↦ by
        rcases eq_or_ne θ' θ with rfl | hne <;> [simp; simp [hne]]
    rw [Measure.real, Measure.map_apply (hUm_prod.prodMk hVm_prod) (measurableSet_singleton _), hS,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Measure.real,
      Measure.map_apply ((hUm_meas θ).prodMk (hVm_meas θ)) (measurableSet_singleton _)]
  have hsnd : ∀ (θ : Fin M) (b : β),
      Pprod.snd.real {(θ, b)} = (M : ℝ)⁻¹ * (Pω θ).snd.real {b} := fun θ b ↦ by
    have hS := hprod_fib θ (hVm_prod (measurableSet_singleton _))
      (S := (fun p ↦ (p.2, Vm p.2 p.1)) ⁻¹' {(θ, b)}) (A := Vm θ ⁻¹' {b}) fun ω θ' ↦ by
        rcases eq_or_ne θ' θ with rfl | hne <;> [simp; simp [hne]]
    rw [Measure.snd_map_prodMk hUm_prod hVm_prod, Measure.snd_map_prodMk (hUm_meas θ) (hVm_meas θ),
      Measure.real, Measure.map_apply hVm_prod (measurableSet_singleton _), hS, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Measure.real,
      Measure.map_apply (hVm_meas θ) (measurableSet_singleton _)]
  simp_rw [condEntropy2_def, condEntropyRVReal_def]
  rw [Measure.map_congr (hU_ae.prodMk hV_ae)]
  simp_rw [fun θ ↦ Measure.map_congr ((hU θ).ae_eq_mk.prodMk (hV θ).ae_eq_mk), condEntropyReal_def]
  rw [mul_div_assoc', ← Finset.sum_div]; congr 1; rw [Fintype.sum_prod_type]
  have hsum_eq : ∑ θ : Fin M, ∑ b : β, ∑ a : α,
      Pprod.real {(a, (θ, b))} * Real.log (Pprod.snd.real {(θ, b)} / Pprod.real {(a, (θ, b))}) =
      (M : ℝ)⁻¹ * ∑ θ : Fin M, ∑ b : β, ∑ a : α,
        (Pω θ).real {(a, b)} * Real.log ((Pω θ).snd.real {b} / (Pω θ).real {(a, b)}) := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hpt θ a b, hsnd θ b]
    by_cases ha : (Pω θ).real {(a, b)} = 0
    · simp [ha]
    · rw [mul_div_mul_left _ _ (inv_ne_zero hM_ne)]; ring
  rw [hsum_eq, ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]

/-- The **context deficit** term `∑_{θ=2}^M I₂(X_θ ; X_{1-Mw}^{θ-Mw-1} ∣ X_{θ-Mw}^{θ-1})`
in the Fragmentation Theorem (`thm:fragmentation`, `eq:fragmentation-theorem`). -/
def contextDeficit [MeasurableSpace Ω] {M : ℕ} [Fintype 𝒳] [MeasurableSpace 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (w : ℕ) : ℝ :=
  let X := fragmentedProcess φ Y
  ∑ θ : Fin M, if 0 < θ.1 then
    condMutualInfo2 (X (θ.1 + 1)) (fun ω (r : Fin θ.1) ↦ X (1 - (M * w : ℤ) + r.1) ω)
      (pastWindow X (θ.1 + 1) (M * w)) μ
  else 0

lemma contextDeficit_def [MeasurableSpace Ω] {M : ℕ} [Fintype 𝒳] [MeasurableSpace 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (w : ℕ) :
    contextDeficit φ Y μ w = ∑ θ : Fin M, if 0 < θ.1 then
      condMutualInfo2 (fragmentedProcess φ Y (θ.1 + 1))
        (fun ω (r : Fin θ.1) ↦ fragmentedProcess φ Y (1 - (M * w : ℤ) + r.1) ω)
        (pastWindow (fragmentedProcess φ Y) (θ.1 + 1) (M * w)) μ
    else 0 := by rfl

private lemma contextDeficit_eq_sum [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (w : ℕ) :
    contextDeficit φ Y μ w = ∑ θ : Fin M,
      condMutualInfo2 (fragmentedProcess φ Y (θ.1 + 1))
        (fun ω (r : Fin θ.1) ↦ fragmentedProcess φ Y (1 - (M * w : ℤ) + r.1) ω)
        (pastWindow (fragmentedProcess φ Y) (θ.1 + 1) (M * w)) μ := by
  rw [contextDeficit_def]; refine Finset.sum_congr rfl fun θ _ ↦ ?_; split_ifs with hθ
  · rfl
  · have _ : Subsingleton (Fin θ.1 → 𝒳) :=
      ⟨fun _ _ ↦ funext fun i ↦ False.elim (by have := i.isLt; omega)⟩
    exact (condMutualInfo2_subsingleton_snd _ (aemeasurable_fragmentedProcess φ hY _)
      (aemeasurable_pastWindow (aemeasurable_fragmentedProcess φ hY) _ _)).symm

/-- The **phase ambiguity** term `M · I₂(Θ ; X_Θ ∣ X_{Θ-Mw}^{Θ-1})` in the Fragmentation
Theorem (`thm:fragmentation`, `eq:fragmentation-theorem`). -/
def phaseAmbiguity [MeasurableSpace Ω] {M : ℕ} [Fintype 𝒳] [MeasurableSpace 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (w : ℕ) : ℝ :=
  let _ : NeZero M := ⟨φ.M_pos.ne'⟩
  (M : ℝ) * condMutualInfo2 (Prod.snd : Ω × Fin M → Fin M) (phaseRandomizedProcess φ Y 0)
    (pastWindow (phaseRandomizedProcess φ Y) 0 (M * w))
    (μ.prod (PMF.uniformFintype (Fin M)).toMeasure)

lemma phaseAmbiguity_def [MeasurableSpace Ω] {M : ℕ} [Fintype 𝒳] [MeasurableSpace 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (w : ℕ) :
    let _ : NeZero M := ⟨φ.M_pos.ne'⟩
    phaseAmbiguity φ Y μ w = (M : ℝ) *
      condMutualInfo2 (Prod.snd : Ω × Fin M → Fin M) (phaseRandomizedProcess φ Y 0)
        (pastWindow (phaseRandomizedProcess φ Y) 0 (M * w))
        (μ.prod (PMF.uniformFintype (Fin M)).toMeasure) := by rfl

private def fragWindow {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳) (w : ℕ)
    (c : Fin w → 𝒴) : Fin (M * w) → 𝒳 :=
  fun r ↦ φ (c ⟨r.1 / M, Nat.div_lt_of_lt_mul r.isLt⟩) ⟨r.1 % M, Nat.mod_lt r.1 φ.M_pos⟩

private lemma fragWindow_injective {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳) (w : ℕ) :
    Function.Injective (fragWindow φ w) := by
  intro c₁ c₂ hc; ext j; refine φ.inj (funext fun θ ↦ ?_)
  have hlt : M * j.1 + θ.1 < M * w := by have := j.isLt; have := θ.isLt; nlinarith
  have h := congrFun hc ⟨M * j.1 + θ.1, hlt⟩
  have hdiv : (M * j.1 + θ.1) / M = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ φ.M_pos, Nat.div_eq_of_lt θ.isLt, zero_add]
  have hmod : (M * j.1 + θ.1) % M = θ.1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt θ.isLt]
  dsimp only [fragWindow] at h
  rwa [show (⟨(M * j.1 + θ.1) / M, _⟩ : Fin w) = j from Fin.ext hdiv,
    show (⟨(M * j.1 + θ.1) % M, _⟩ : Fin M) = θ from Fin.ext hmod] at h

private lemma fragWindow_comp_pastWindow {M : ℕ} (φ : FragmentationMap M 𝒴 𝒳)
    (Y : ℤ → Ω → 𝒴) (w : ℕ) :
    fragWindow φ w ∘ pastWindow Y 1 w = pastWindow (fragmentedProcess φ Y) 1 (M * w) := by
  ext ω r; dsimp only [Function.comp_apply, fragWindow]; rw [pastWindow_apply, pastWindow_apply]
  have hdm : (r.1 : ℤ) = (M : ℤ) * (r.1 / M : ℕ) + (r.1 % M : ℕ) := by
    exact_mod_cast (Nat.div_add_mod r.1 M).symm
  rw [show (1 : ℤ) - (M * w : ℕ) + r.1 = (M : ℤ) * ((1 - (w : ℤ) + (r.1 / M : ℕ)) - 1) +
      ((r.1 % M : ℕ) + 1 : ℤ) by rw [Nat.cast_mul]; linarith,
    fragmentedProcess_block φ Y _ ⟨r.1 % M, Nat.mod_lt r.1 φ.M_pos⟩ ω]

private def shiftContextEquiv (L k : ℕ) (α : Type*) [MeasurableSpace α] :
    ((Fin k → α) × (Fin L → α)) ≃ᵐ ((Fin k → α) × (Fin L → α)) where
  toEquiv :=
    { toFun := fun p ↦
        (fun i : Fin k ↦ if h : i.1 < L then p.2 ⟨i.1, h⟩ else p.1 ⟨i.1 - L, by omega⟩,
         fun j : Fin L ↦ if h : k + j.1 < L then p.2 ⟨k + j.1, h⟩ else p.1 ⟨k + j.1 - L, by omega⟩)
      invFun := fun q ↦
        (fun i : Fin k ↦ if h : L + i.1 < k then q.1 ⟨L + i.1, h⟩ else q.2 ⟨L + i.1 - k, by omega⟩,
         fun j : Fin L ↦ if h : j.1 < k then q.1 ⟨j.1, h⟩ else q.2 ⟨j.1 - k, by omega⟩)
      left_inv := fun ⟨u, v⟩ ↦ Prod.ext
        (funext fun i ↦ by dsimp only; split_ifs <;>
          first | (exfalso; omega) | exact congrArg u (Fin.ext (by dsimp; omega)))
        (funext fun j ↦ by have := j.isLt; dsimp only; split_ifs <;>
          first | (exfalso; omega) | rfl | exact congrArg v (Fin.ext (by dsimp; omega)))
      right_inv := fun ⟨u, v⟩ ↦ Prod.ext
        (funext fun i ↦ by have := i.isLt; dsimp only; split_ifs <;>
          first | (exfalso; omega) | rfl | exact congrArg u (Fin.ext (by dsimp; omega)))
        (funext fun j ↦ by dsimp only; split_ifs <;>
          first | (exfalso; omega) | exact congrArg v (Fin.ext (by dsimp; omega))) }
  measurable_toFun :=
    (measurable_pi_iff.mpr fun _ ↦ by
      split_ifs <;> [exact (measurable_pi_apply _).comp measurable_snd;
        exact (measurable_pi_apply _).comp measurable_fst]).prodMk
      (measurable_pi_iff.mpr fun _ ↦ by
        split_ifs <;> [exact (measurable_pi_apply _).comp measurable_snd;
          exact (measurable_pi_apply _).comp measurable_fst])
  measurable_invFun :=
    (measurable_pi_iff.mpr fun _ ↦ by
      split_ifs <;> [exact (measurable_pi_apply _).comp measurable_fst;
        exact (measurable_pi_apply _).comp measurable_snd]).prodMk
      (measurable_pi_iff.mpr fun _ ↦ by
        split_ifs <;> [exact (measurable_pi_apply _).comp measurable_fst;
          exact (measurable_pi_apply _).comp measurable_snd])

@[simp]
private lemma shiftContextEquiv_apply (L k : ℕ) (α : Type*) [MeasurableSpace α]
    (p : (Fin k → α) × (Fin L → α)) :
    shiftContextEquiv L k α p =
      (fun i : Fin k ↦ if h : i.1 < L then p.2 ⟨i.1, h⟩ else p.1 ⟨i.1 - L, by omega⟩,
       fun j : Fin L ↦ if h : k + j.1 < L then p.2 ⟨k + j.1, h⟩ else p.1 ⟨k + j.1 - L, by omega⟩) :=
  rfl

/-- **Exact excess-loss decomposition (`thm:fragmentation`, `eq:fragmentation-theorem`):** for
every two-sided stationary process `{Y_i}` on finite alphabets and every context length `w : ℕ`,
`ℒ_X^{frag}(Mw) - ℒ_Y(w) = contextDeficit φ Y μ w + phaseAmbiguity φ Y μ w`. -/
theorem fragmentation_decomposition [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (w : ℕ) :
    optimalFragLoss φ Y μ (M * w) - optimalSourceLoss Y μ w =
      contextDeficit φ Y μ w + phaseAmbiguity φ Y μ w := by
  have _ : Fintype 𝒴 := Fintype.ofFinite 𝒴; have _ : NeZero M := ⟨φ.M_pos.ne'⟩
  let X := fragmentedProcess φ Y; let X' := phaseRandomizedProcess φ Y
  set P : Measure (Ω × Fin M) := μ.prod (PMF.uniformFintype (Fin M)).toMeasure
  have hX_ae : ∀ j, AEMeasurable (X j) μ := aemeasurable_fragmentedProcess φ hY.aemeasurable
  have hX'_ae : ∀ j, AEMeasurable (X' j) P := aemeasurable_phaseRandomizedProcess φ hY.aemeasurable
  have hfrag : optimalFragLoss φ Y μ (M * w) =
      (M : ℝ) * condEntropy2 (X' 0) (pastWindow X' 0 (M * w)) P :=
    optimalFragLoss_eq_mul_condEntropy2 φ hY.aemeasurable (M * w)
  have hphase : phaseAmbiguity φ Y μ w =
      (M : ℝ) * condEntropy2 (X' 0) (pastWindow X' 0 (M * w)) P -
        ∑ θ : Fin M, condEntropy2 (X (θ.1 + 1)) (pastWindow X (θ.1 + 1) (M * w)) μ := by
    have hsnd_ae : AEMeasurable (Prod.snd : Ω × Fin M → Fin M) P := measurable_snd.aemeasurable
    have hcomm : condMutualInfo2 (Prod.snd : Ω × Fin M → Fin M) (X' 0) (pastWindow X' 0 (M * w)) P =
        condMutualInfo2 (X' 0) Prod.snd (pastWindow X' 0 (M * w)) P := by
      rw [condMutualInfo2_def, condMutualInfo2_def,
        condMutualInfoRVReal_comm hsnd_ae (hX'_ae 0) (aemeasurable_pastWindow hX'_ae 0 (M * w))]
    rw [phaseAmbiguity_def, hcomm,
      condMutualInfo2_eq_cond_sub (hX'_ae 0) hsnd_ae (aemeasurable_pastWindow hX'_ae 0 (M * w)),
      mul_sub]; congr 1
    have hpc := condEntropy2_phase_cond
      (U := fun θ : Fin M ↦ X (θ.1 + 1)) (V := fun θ : Fin M ↦ pastWindow X (θ.1 + 1) (M * w))
      (fun θ ↦ hX_ae (θ.1 + 1)) (fun θ ↦ aemeasurable_pastWindow hX_ae (θ.1 + 1) (M * w))
    rwa [show (fun p : Ω × Fin M ↦ (fun θ : Fin M ↦ X (θ.1 + 1)) p.2 p.1) = X' 0 from
        funext fun ⟨ω, θ⟩ ↦ by dsimp only [X, X']; rw [phaseRandomizedProcess_apply, zero_add],
      show (fun p : Ω × Fin M ↦ (p.2, (fun θ : Fin M ↦ pastWindow X (θ.1 + 1) (M * w)) p.2 p.1)) =
        fun p ↦ (p.2, pastWindow X' 0 (M * w) p) from funext fun ⟨ω, θ⟩ ↦
        Prod.ext rfl (pastWindow_phaseRandomizedProcess_zero φ Y (M * w) ω θ).symm] at hpc
  have hsrc : optimalSourceLoss Y μ w = ∑ θ : Fin M,
      condEntropy2 (X (θ.1 + 1))
        (fun ω ↦ (fun r : Fin θ.1 ↦ X (1 - (M * w : ℤ) + r.1) ω,
          pastWindow X (θ.1 + 1) (M * w) ω)) μ := by
    have hid : IdentDistrib (fun ω ↦ (Y 0 ω, pastWindow Y 0 w ω))
        (fun ω ↦ (Y 1 ω, pastWindow Y 1 w ω)) μ μ := by
      let idx : Fin (w + 1) → ℤ := fun j ↦ if j.1 = 0 then 0 else (0 : ℤ) - w + (j.1 - 1)
      let split : (Fin (w + 1) → 𝒴) → 𝒴 × (Fin w → 𝒴) :=
        fun u ↦ (u 0, fun j : Fin w ↦ u ⟨j.1 + 1, by omega⟩)
      simpa only [show split ∘ (fun ω i ↦ Y (idx i) ω) = fun ω ↦ (Y 0 ω, pastWindow Y 0 w ω) from
          funext fun ω ↦ Prod.ext rfl (funext fun j ↦ by simp [split, idx, pastWindow_apply]),
        show split ∘ (fun ω i ↦ Y (idx i + 1) ω) = fun ω ↦ (Y 1 ω, pastWindow Y 1 w ω) from
          funext fun ω ↦ Prod.ext (by simp [split, idx])
            (funext fun j ↦ by simp [split, idx, pastWindow_apply]; congr 1; omega)] using
        (hY.identDistrib_fin idx 1).comp (measurable_of_finite_msc split)
    have hshift_ent : condEntropy2 (Y 0) (pastWindow Y 0 w) μ =
        condEntropy2 (Y 1) (pastWindow Y 1 w) μ := by
      rw [condEntropy2_def, condEntropy2_def, condEntropyRVReal_def, condEntropyRVReal_def,
        hid.map_eq]
    rw [optimalSourceLoss_eq_condEntropy2 hY.aemeasurable w, hshift_ent,
      ← condEntropy2_comp_injective_left φ.inj (hY.aemeasurable 1)
        (aemeasurable_pastWindow hY.aemeasurable 1 w),
      ← condEntropy2_comp_injective_right (fragWindow_injective φ w)
        ((measurable_of_finite_msc φ).comp_aemeasurable (hY.aemeasurable 1))
        (aemeasurable_pastWindow hY.aemeasurable 1 w),
      ← show (fun ω (θ : Fin M) ↦ X (θ.1 + 1) ω) = φ ∘ Y 1 from
        funext fun ω ↦ funext fun θ ↦ by simpa using fragmentedProcess_block φ Y 1 θ ω,
      fragWindow_comp_pastWindow,
      condEntropy2_pi_fin (fun θ : Fin M ↦ hX_ae (θ.1 + 1))
        (aemeasurable_pastWindow hX_ae 1 (M * w))]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    have hcomp_ctx : (fun ω ↦ (fun r : Fin θ.1 ↦ X (1 - (M * w : ℤ) + r.1) ω,
          pastWindow X (θ.1 + 1) (M * w) ω)) =
        shiftContextEquiv (M * w) θ.1 𝒳 ∘
          fun ω ↦ (fun r : Fin θ.1 ↦ X ((r.1 : ℤ) + 1) ω, pastWindow X 1 (M * w) ω) :=
      funext fun ω ↦ Prod.ext
        (funext fun i ↦ by
          dsimp only [Function.comp_apply]; rw [shiftContextEquiv_apply]; dsimp only
          split_ifs with h
          · rw [pastWindow_apply]; exact congrArg (X · ω) (by push_cast; omega)
          · exact congrArg (X · ω) (by rw [Int.ofNat_sub (Nat.le_of_not_lt h)]; push_cast; omega))
        (funext fun j ↦ by
          dsimp only [Function.comp_apply]
          rw [shiftContextEquiv_apply, pastWindow_apply]; dsimp only
          split_ifs with h
          · rw [pastWindow_apply]; exact congrArg (X · ω) (by push_cast; omega)
          · exact congrArg (X · ω) (by rw [Int.ofNat_sub (Nat.le_of_not_lt h)]; push_cast; omega))
    rw [hcomp_ctx]
    exact (condEntropy2_comp_equiv_right (shiftContextEquiv (M * w) θ.1 𝒳) (hX_ae (θ.1 + 1))
      ((AEMeasurable.of_eval fun r : Fin θ.1 ↦ hX_ae (r.1 + 1)).prodMk
        (aemeasurable_pastWindow hX_ae 1 (M * w)))).symm
  rw [hfrag, hsrc, hphase, contextDeficit_eq_sum φ hY.aemeasurable w]
  rw [Finset.sum_congr rfl fun θ _ ↦ condMutualInfo2_eq_cond_sub (hX_ae (θ.1 + 1))
      (AEMeasurable.of_eval fun _ ↦ hX_ae _) (aemeasurable_pastWindow hX_ae (θ.1 + 1) (M * w)),
    Finset.sum_sub_distrib]; ring

theorem contextDeficit_nonneg [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (w : ℕ) :
    0 ≤ contextDeficit φ Y μ w := by
  rw [contextDeficit_def]; refine Finset.sum_nonneg fun θ _ ↦ ?_; split_ifs
  · exact condMutualInfo2_nonneg (aemeasurable_fragmentedProcess φ hY _)
      (AEMeasurable.of_eval fun _ ↦ aemeasurable_fragmentedProcess φ hY _)
      (aemeasurable_pastWindow (aemeasurable_fragmentedProcess φ hY) _ _)
  · exact le_rfl

theorem phaseAmbiguity_nonneg [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (w : ℕ) :
    0 ≤ phaseAmbiguity φ Y μ w := by
  have _ : NeZero M := ⟨φ.M_pos.ne'⟩
  rw [phaseAmbiguity_def]
  exact mul_nonneg (Nat.cast_nonneg M)
    (condMutualInfo2_nonneg measurable_snd.aemeasurable
      (aemeasurable_phaseRandomizedProcess φ hY 0)
      (aemeasurable_pastWindow (aemeasurable_phaseRandomizedProcess φ hY) 0 (M * w)))

theorem optimalSourceLoss_le_optimalFragLoss_mul [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (w : ℕ) :
    optimalSourceLoss Y μ w ≤ optimalFragLoss φ Y μ (M * w) := by
  have _ : Fintype 𝒳 := Fintype.ofFinite 𝒳
  linarith [fragmentation_decomposition φ hY w,
    contextDeficit_nonneg φ hY.aemeasurable w, phaseAmbiguity_nonneg φ hY.aemeasurable w]

theorem optimalSourceLoss_le_optimalFragLoss [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (w : ℕ) :
    optimalSourceLoss Y μ w ≤ optimalFragLoss φ Y μ w :=
  (optimalSourceLoss_le_optimalFragLoss_mul φ hY w).trans
    (optimalFragLoss_antitone φ hY.aemeasurable (Nat.le_mul_of_pos_left w φ.M_pos))

private lemma comap_frag_pi_le_blockSigma {Ω ι : Type*} {M : ℕ} {𝒴 𝒳 : Type*} [Finite 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) (Y : ℤ → Ω → 𝒴) {S : Set ℤ} (idx : ι → ℤ)
    (hidx : ∀ r, idx r ∈ S) (phase : ι → Fin M) :
    MeasurableSpace.comap (fun ω r ↦ φ (Y (idx r) ω) (phase r)) inferInstance ≤
      blockSigma Y S := by
  let _ : MeasurableSpace Ω := blockSigma Y S
  exact (measurable_pi_iff.mpr fun r ↦
    (measurable_of_finite_msc (fun y ↦ φ y (phase r))).comp
      (measurable_blockSigma_of_mem (Z := Y) (hidx r))).comap_le

private lemma comap_comp_le {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {f : Ω → α} {g : α → β} (hg : Measurable g) :
    MeasurableSpace.comap (g ∘ f) mβ ≤ MeasurableSpace.comap f mα := by
  rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hg.comap_le

private lemma comap_eq_sup_of_factor {Ω α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Finite α] [Finite β] [Finite γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] {W : Ω → γ} {A : Ω → α} {B : Ω → β}
    {combine : α × β → γ} {projA : γ → α} {projB : γ → β}
    (hW : W = combine ∘ fun ω ↦ (A ω, B ω)) (hA : A = projA ∘ W) (hB : B = projB ∘ W) :
    MeasurableSpace.comap W inferInstance =
      MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance := by
  refine le_antisymm ?_ (sup_le (hA ▸ comap_comp_le (measurable_of_finite_msc projA))
    (hB ▸ comap_comp_le (measurable_of_finite_msc projB)))
  let _ : MeasurableSpace Ω :=
    MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance
  have hAB : Measurable (fun ω ↦ (A ω, B ω)) :=
    (comap_measurable A |>.mono le_sup_left le_rfl).prodMk
      (comap_measurable B |>.mono le_sup_right le_rfl)
  exact hW ▸ ((measurable_of_finite_msc combine).comp hAB).comap_le

/-- **Vanishing of context deficit (`thm:fragmentation`):** if `{Y_i}` is `k`-th order Markov
and `k < w`, then `contextDeficit φ Y μ w = 0`. -/
theorem contextDeficit_eq_zero_of_isKthOrderMarkov [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, Measurable (Y i)) {k w : ℕ} (hM : IsKthOrderMarkov Y μ k) (hkw : k < w) :
    contextDeficit φ Y μ w = 0 := by
  classical
  have _ : Fintype 𝒴 := Fintype.ofFinite 𝒴
  have _ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  have _ : Nonempty 𝒴 := ⟨Y 0 (Classical.arbitrary Ω)⟩
  rw [contextDeficit_def]; refine Finset.sum_eq_zero fun θ _ ↦ ?_; split_ifs with hθ0
  · let X := fragmentedProcess φ Y
    have hX_meas : ∀ j, Measurable (X j) := measurable_fragmentedProcess φ hY
    have hθ_mw : θ.1 ≤ M * w := le_trans θ.isLt.le (Nat.le_mul_of_pos_right M (by omega))
    let U : Ω → 𝒳 := X (θ.1 + 1)
    let V : Ω → Fin θ.1 → 𝒳 := fun ω r ↦ X (1 - (M * w : ℤ) + r.1) ω
    let W : Ω → Fin (M * w) → 𝒳 := pastWindow X (θ.1 + 1) (M * w)
    let Wp : Ω → Fin (M * w - θ.1) → 𝒳 := fun ω r ↦ X ((θ.1 + 1 : ℤ) - (M * w : ℤ) + r.1) ω
    let Wc : Ω → Fin θ.1 → 𝒳 := fun ω r ↦ X (r.1 + 1) ω
    have hU_meas : Measurable U := hX_meas _
    have hV_meas : Measurable V := measurable_pi_iff.mpr fun _ ↦ hX_meas _
    have hW_meas : Measurable W := measurable_pastWindow hX_meas _ _
    have hWp_meas : Measurable Wp := measurable_pi_iff.mpr fun _ ↦ hX_meas _
    have hWc_meas : Measurable Wc := measurable_pi_iff.mpr fun _ ↦ hX_meas _
    have hmU_le : MeasurableSpace.comap U inferInstance ≤ blockSigma Y {1} := by
      rw [show U = (fun y : 𝒴 ↦ φ y θ) ∘ Y 1 from
        funext fun ω ↦ by simpa [U, X] using fragmentedProcess_block φ Y 1 θ ω]
      exact (comap_comp_le (measurable_of_finite_msc _)).trans
        ((measurable_blockSigma_of_mem (Z := Y) (Set.mem_singleton (1 : ℤ))).comap_le)
    have hmWc_le : MeasurableSpace.comap Wc inferInstance ≤ blockSigma Y {1} := by
      rw [show Wc = fun ω r ↦ φ (Y 1 ω) ⟨r.1, r.isLt.trans θ.isLt⟩ from
        funext fun ω ↦ funext fun r ↦ by
          simpa [Wc, X] using fragmentedProcess_block φ Y 1 ⟨r.1, r.isLt.trans θ.isLt⟩ ω]
      exact comap_frag_pi_le_blockSigma φ Y (fun _ ↦ 1) (fun _ ↦ Set.mem_singleton 1) _
    have hm_neg_div : ∀ a : ℤ, a ≤ -1 → a / (M : ℤ) + 1 < 1 := fun a ha ↦ by
      have hdiv := Int.ediv_neg_of_neg_of_pos (lt_of_le_of_lt ha (by decide))
        (Int.natCast_pos.mpr φ.M_pos); omega
    have hmV_le : MeasurableSpace.comap V inferInstance ≤ blockSigma Y (Set.Iio 1) :=
      comap_frag_pi_le_blockSigma φ Y (fun r : Fin θ.1 ↦ (1 - (M * w : ℤ) + r.1 - 1) / (M : ℤ) + 1)
        (fun r ↦ hm_neg_div _ (by have := r.isLt; have := θ.isLt; nlinarith)) _
    have hmWp_le : MeasurableSpace.comap Wp inferInstance ≤ blockSigma Y (Set.Iio 1) :=
      comap_frag_pi_le_blockSigma φ Y
        (fun r : Fin (M * w - θ.1) ↦ ((θ.1 + 1 : ℤ) - (M * w : ℤ) + r.1 - 1) / (M : ℤ) + 1)
        (fun r ↦ hm_neg_div _ (by have := r.isLt; omega)) _
    have hmC_le :
        blockSigma Y (Set.Ico (1 - (k : ℤ)) 1) ≤ MeasurableSpace.comap Wp inferInstance := by
      refine blockSigma_le_iff.mpr fun i hi ↦ ?_; rw [Set.mem_Ico] at hi
      have hlo : (θ.1 + 1 : ℤ) - (M * w : ℤ) ≤ (M : ℤ) * (i - 1) + 1 := by
        have := mul_le_mul_of_nonneg_left (show 1 - (w : ℤ) ≤ i - 1 by omega) (Nat.cast_nonneg M)
        have := θ.isLt; linarith
      have hhi : (M : ℤ) * (i - 1) + (M : ℤ) ≤ 0 := by nlinarith [φ.M_pos]
      let readBlock : (Fin (M * w - θ.1) → 𝒳) → (Fin M → 𝒳) := fun z α ↦
        z ⟨((M : ℤ) * (i - 1) + (α.1 + 1) - ((θ.1 + 1 : ℤ) - (M * w : ℤ))).toNat, by
          have := α.isLt; omega⟩
      rw [show Y i = (Function.invFun φ ∘ readBlock) ∘ Wp from funext fun ω ↦ by
        have hread : readBlock (Wp ω) = φ (Y i ω) := funext fun α ↦ by
          dsimp only [readBlock, Wp]
          rw [show (θ.1 + 1 : ℤ) - (M * w : ℤ) +
              (((M : ℤ) * (i - 1) + (α.1 + 1) - ((θ.1 + 1 : ℤ) - (M * w : ℤ))).toNat : ℤ) =
              (M : ℤ) * (i - 1) + (α.1 + 1 : ℤ) from by have := α.isLt; omega]
          exact fragmentedProcess_block φ Y i α ω
        dsimp only [Function.comp_apply]; rw [hread]
        exact (Function.leftInverse_invFun φ.inj (Y i ω)).symm]
      let _ : MeasurableSpace Ω := MeasurableSpace.comap Wp inferInstance
      exact (measurable_of_finite_msc _).comp (comap_measurable Wp)
    have hmW_eq : MeasurableSpace.comap W inferInstance =
        MeasurableSpace.comap Wp inferInstance ⊔ MeasurableSpace.comap Wc inferInstance := by
      have hsub : ((M * w - θ.1 : ℕ) : ℤ) = (M : ℤ) * (w : ℤ) - θ.1 := by
        rw [Int.ofNat_sub hθ_mw, Nat.cast_mul]
      exact comap_eq_sup_of_factor
        (combine := fun p r ↦ if h : r.1 < M * w - θ.1 then p.1 ⟨r.1, h⟩
          else p.2 ⟨r.1 - (M * w - θ.1), by omega⟩)
        (projA := fun z r ↦ z ⟨r.1, by omega⟩) (projB := fun z r ↦ z ⟨M * w - θ.1 + r.1, by omega⟩)
        (by ext ω r; dsimp only [Function.comp_apply, W, Wp, Wc]; rw [pastWindow_apply]
            split_ifs
            · exact congrArg (X · ω) (by push_cast; omega)
            · exact congrArg (X · ω) (by push_cast [hsub]; omega))
        (by ext ω r; dsimp only [Function.comp_apply, W, Wp]; rw [pastWindow_apply]
            exact congrArg (X · ω) (by push_cast; omega))
        (by ext ω r; dsimp only [Function.comp_apply, W, Wc]; rw [pastWindow_apply]
            exact congrArg (X · ω) (by push_cast [hsub]; omega))
    have hCI2 := ((blockCondIndep_iff.mp ((isKthOrderMarkov_iff.mp hM) 1)).mono_right
        (sup_le hmV_le hmWp_le)).weak_union_sup
      (blockSigma_le _ fun t _ ↦ hY t) (blockSigma_le _ fun t _ ↦ hY t)
      hV_meas.comap_le hWp_meas.comap_le
    rw [sup_of_le_right hmC_le] at hCI2
    have hCI5 : SubsigmaCondIndep (MeasurableSpace.comap W inferInstance)
        (MeasurableSpace.comap U inferInstance) (MeasurableSpace.comap V inferInstance) μ := by
      rw [hmW_eq]
      exact (((hCI2.mono_left (sup_le hmU_le hmWc_le)).symm).weak_union_sup
        hWp_meas.comap_le hV_meas.comap_le hU_meas.comap_le hWc_meas.comap_le).symm
    rw [condMutualInfo2_def,
      (subsigmaCondIndep_comap_iff_condMutualInfoRVReal_eq_zero hU_meas hV_meas hW_meas).mp hCI5,
      zero_div]
  · rfl

/-- **Fragmentation Theorem (`thm:fragmentation`, `eq:fragmentation-theorem`).** -/
theorem fragmentation_theorem [MeasurableSpace Ω] {M : ℕ}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (φ : FragmentationMap M 𝒴 𝒳) {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (hY_meas : ∀ i, Measurable (Y i)) {k : ℕ}
    (hM : IsKthOrderMarkov Y μ k) (w : ℕ) :
    (optimalFragLoss φ Y μ (M * w) - optimalSourceLoss Y μ w =
      contextDeficit φ Y μ w + phaseAmbiguity φ Y μ w) ∧
    (0 ≤ contextDeficit φ Y μ w ∧ 0 ≤ phaseAmbiguity φ Y μ w) ∧
    (optimalSourceLoss Y μ w ≤ optimalFragLoss φ Y μ (M * w)) ∧
    (k < w → contextDeficit φ Y μ w = 0) :=
  ⟨fragmentation_decomposition φ hY w,
   ⟨contextDeficit_nonneg φ hY.aemeasurable w, phaseAmbiguity_nonneg φ hY.aemeasurable w⟩,
   optimalSourceLoss_le_optimalFragLoss_mul φ hY w,
   fun hkw ↦ contextDeficit_eq_zero_of_isKthOrderMarkov φ hY_meas hM hkw⟩

end FragmentationTheorem

/-! ### 4. Motivating Example (`fig:motivating_example`) and Strict-Gap Joint Non-Vacuity Witness -/

section MotivatingExampleAndWitness

/-- The `4`-to-`2`-bit fragmentation map `φ(a)=00, φ(b)=01, φ(c)=10, φ(d)=11`
(`fig:motivating_example`). -/
def motivatingFragMap : FragmentationMap 2 (Fin 4) Bool where
  one_lt_M := by decide
  toFun y θ := if θ.1 = 0 then decide (2 ≤ y.1) else decide (y.1 % 2 = 1)
  inj a b h := by
    have h0 := congrFun h 0; have h1 := congrFun h 1
    fin_cases a <;> fin_cases b <;> simp_all

/-- **Context-`101` phase ambiguity (`fig:motivating_example`):** the fragmented bit context `101`
arises both at block boundary (`j = 1`, Case 1) and mid-block (`j = 2`, Case 2). -/
lemma motivatingExample_context_101 {Ω : Type*} (Y : ℤ → Ω → Fin 4) (ω : Ω) :
    let X := fragmentedProcess motivatingFragMap Y
    (Y (-1) ω = 3 → Y 0 ω = 1 →
      pastWindow X 1 3 ω = ![true, false, true] ∧ X 1 ω = motivatingFragMap (Y 1 ω) 0) ∧
    (Y 0 ω = 2 → (Y 1 ω = 2 ∨ Y 1 ω = 3) →
      pastWindow X 2 3 ω = ![true, false, true] ∧ X 2 ω = motivatingFragMap (Y 1 ω) 1) ∧
    (∀ y : Fin 4, motivatingFragMap y 0 = true ↔ y = 2 ∨ y = 3) := by
  intro X
  have hfrag : ∀ {j i : ℤ} {θ : Fin 2}, j = (2 : ℕ) * (i - 1) + (θ.1 + 1 : ℤ) →
      X j ω = motivatingFragMap (Y i ω) θ := fun h ↦
    h ▸ fragmentedProcess_block motivatingFragMap Y _ _ ω
  refine ⟨fun hm1 h0 ↦ ⟨?_, hfrag (by decide)⟩, fun h0 h1 ↦ ⟨?_, hfrag (by decide)⟩,
    fun y ↦ by fin_cases y <;> decide⟩
  · ext r; rw [pastWindow_apply]; fin_cases r <;>
      first | (rw [hfrag (i := -1) (θ := 1) (by decide), hm1]; decide) |
        (rw [hfrag (i := 0) (θ := 0) (by decide), h0]; decide) |
        (rw [hfrag (i := 0) (θ := 1) (by decide), h0]; decide)
  · ext r; rw [pastWindow_apply]; fin_cases r <;>
      first | (rw [hfrag (i := 0) (θ := 0) (by decide), h0]; decide) |
        (rw [hfrag (i := 0) (θ := 1) (by decide), h0]; decide) |
        (rw [hfrag (i := 1) (θ := 0) (by decide)]; rcases h1 with h1 | h1 <;> rw [h1] <;> decide)

/-- Two-sided i.i.d. coordinate process on `(ℤ → α, Measure.infinitePi fun _ ↦ ν)` is ergodic. -/
theorem isTwoSidedErgodic_coord_infinitePi {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    IsTwoSidedErgodic (fun i (ω : ℤ → α) ↦ ω i) (Measure.infinitePi fun _ : ℤ ↦ ν) := by
  refine isTwoSidedErgodic_iff.mpr ⟨fun i ↦ (measurable_pi_apply i).aemeasurable, ?_⟩
  rw [pathLawZ_def, show (fun (ω : ℤ → α) (i : ℤ) ↦ ω i) = id from rfl, Measure.map_id,
    show shiftInt α 1 = bilateralCoordShift α from funext fun ω ↦ funext fun k ↦
      shiftInt_apply α 1 ω k]
  exact MeasureTheory.ergodic_bilateralCoordShift ν

/-- Any mutually independent two-sided measurable process is `0`-th order Markov. -/
theorem isKthOrderMarkov_zero_of_iIndepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {Y : ℤ → Ω → α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) :
    IsKthOrderMarkov Y μ 0 := by
  refine isKthOrderMarkov_iff.mpr fun i ↦ ?_
  rw [show Set.Ico (i - (0 : ℕ)) i = ∅ by simp, blockCondIndep_iff,
    TauCeti.Probability.blockSigma_empty]
  have hind_blk := TauCeti.Probability.indep_blockSigma_of_disjoint hind hY
    (S := {i}) (T := Set.Iio i) (Set.disjoint_singleton_left.mpr (lt_irrefl i))
  have hm₁ : blockSigma Y {i} ≤ _ := blockSigma_le _ fun t _ ↦ hY t
  have hm₂ : blockSigma Y (Set.Iio i) ≤ _ := blockSigma_le _ fun t _ ↦ hY t
  rw [subsigmaCondIndep_iff]; intro t₁ ht₁ t₂ ht₂
  have hprod := (Indep_iff _ _ μ).mp hind_blk t₁ t₂ ht₁ ht₂
  rw [condExp_bot, condExp_bot, condExp_bot]
  refine Filter.EventuallyEq.of_eq (funext fun _ ↦ ?_)
  simp only [Pi.mul_apply, integral_indicator ((hm₁ _ ht₁).inter (hm₂ _ ht₂)),
    integral_indicator (hm₁ _ ht₁), integral_indicator (hm₂ _ ht₂), setIntegral_const,
    smul_eq_mul, mul_one, Measure.real, hprod, ENNReal.toReal_mul]

/-- Nonuniform PMF on `Fin 4`: `P(0)=1/2, P(1)=1/4, P(2)=1/8, P(3)=1/8`. -/
def motivatingSourcePMF : PMF (Fin 4) :=
  PMF.ofFintype (fun y : Fin 4 ↦ ENNReal.ofReal
    (if y = 0 then (1 / 2 : ℝ) else if y = 1 then 1 / 4 else 1 / 8)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by split_ifs <;> norm_num, Fin.sum_univ_four]
    simp; norm_num)

private lemma motivatingSourcePMF_apply (y : Fin 4) :
    motivatingSourcePMF y = ENNReal.ofReal
      (if y = 0 then (1 / 2 : ℝ) else if y = 1 then 1 / 4 else 1 / 8) := by rfl

/-- Doubly infinite i.i.d. law on `ℤ → Fin 4` with marginal `motivatingSourcePMF`. -/
def motivatingSourceLaw : Measure (ℤ → Fin 4) :=
  Measure.infinitePi fun _ : ℤ ↦ motivatingSourcePMF.toMeasure

private instance isProbabilityMeasure_motivatingSourceLaw :
    IsProbabilityMeasure motivatingSourceLaw := by dsimp [motivatingSourceLaw]; infer_instance

lemma motivatingSource_isTwoSidedErgodic :
    IsTwoSidedErgodic (fun i (ω : ℤ → Fin 4) ↦ ω i) motivatingSourceLaw :=
  isTwoSidedErgodic_coord_infinitePi motivatingSourcePMF.toMeasure

lemma motivatingSource_isKthOrderMarkov_zero :
    IsKthOrderMarkov (fun i (ω : ℤ → Fin 4) ↦ ω i) motivatingSourceLaw 0 :=
  isKthOrderMarkov_zero_of_iIndepFun (fun i ↦ measurable_pi_apply i)
    (iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id)

/-- **Joint non-vacuity strict-gap witness:** for `motivatingFragMap` on the i.i.d. (`k = 0`)
`motivatingSourceLaw` at `w = 1 > 0 = k`, we simultaneously have `IsTwoSidedErgodic`,
`IsKthOrderMarkov ... 0`, `contextDeficit = 0`, `0 < phaseAmbiguity`, and strict excess loss
`optimalSourceLoss ... 1 < optimalFragLoss ... 2 ≤ optimalFragLoss ... 1`. -/
theorem motivatingSource_strict_fragmentation_gap :
    let Y : ℤ → (ℤ → Fin 4) → Fin 4 := fun i ω ↦ ω i
    IsTwoSidedErgodic Y motivatingSourceLaw ∧
    IsKthOrderMarkov Y motivatingSourceLaw 0 ∧
    contextDeficit motivatingFragMap Y motivatingSourceLaw 1 = 0 ∧
    0 < phaseAmbiguity motivatingFragMap Y motivatingSourceLaw 1 ∧
    optimalSourceLoss Y motivatingSourceLaw 1 <
      optimalFragLoss motivatingFragMap Y motivatingSourceLaw (2 * 1) ∧
    optimalSourceLoss Y motivatingSourceLaw 1 <
      optimalFragLoss motivatingFragMap Y motivatingSourceLaw 1 := by
  let Y : ℤ → (ℤ → Fin 4) → Fin 4 := fun i ω ↦ ω i
  let μ : Measure (ℤ → Fin 4) := motivatingSourceLaw
  have hErg := motivatingSource_isTwoSidedErgodic
  have hMk := motivatingSource_isKthOrderMarkov_zero
  have hDef : contextDeficit motivatingFragMap Y μ 1 = 0 :=
    contextDeficit_eq_zero_of_isKthOrderMarkov motivatingFragMap (fun i ↦ measurable_pi_apply i)
      hMk zero_lt_one
  have hPhasePos : 0 < phaseAmbiguity motivatingFragMap Y μ 1 := by
    refine lt_of_le_of_ne
      (phaseAmbiguity_nonneg motivatingFragMap hErg.isTwoSidedStationary.aemeasurable 1)
      (Ne.symm fun h0 ↦ ?_)
    let ν : Measure (Fin 4) := motivatingSourcePMF.toMeasure
    let ν₂ : Measure (Fin 2) := (PMF.uniformFintype (Fin 2)).toMeasure
    let P : Measure ((ℤ → Fin 4) × Fin 2) := μ.prod ν₂
    let X' := phaseRandomizedProcess motivatingFragMap Y
    have hX'_ae : ∀ j, AEMeasurable (X' j) P :=
      aemeasurable_phaseRandomizedProcess motivatingFragMap hErg.isTwoSidedStationary.aemeasurable
    have hcm0 : condMutualInfoRVReal (Prod.snd : (ℤ → Fin 4) × Fin 2 → Fin 2)
        (X' 0) (pastWindow X' 0 2) P = 0 := by
      rw [phaseAmbiguity_def, condMutualInfo2_def, mul_eq_zero, div_eq_zero_iff] at h0
      exact (h0.resolve_left (by norm_num)).resolve_right (Real.log_pos (by norm_num)).ne'
    have hci := (condMutualInfoRVReal_eq_zero_iff measurable_snd.aemeasurable (hX'_ae 0)
      (aemeasurable_pastWindow hX'_ae 0 2)).1 hcm0
    let ctx : Fin 2 → Bool := fun r ↦ decide (r.1 = 1)
    have h0_eq := hci 0 true ctx; have h1_eq := hci 1 true ctx
    let pair : (ℤ → Fin 4) → Fin 4 × Fin 4 := fun ω ↦ (ω 0, ω 1)
    have hpair_meas : Measurable pair := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hP_map : μ.map pair = ν.prod ν := by
      simpa [μ, motivatingSourceLaw, ν, pair] using
        Measure.infinitePi_map_eval_prod (P := fun _ : ℤ ↦ ν) (show (0 : ℤ) ≠ 1 by decide)
    have hν_real : ∀ y : Fin 4, ν.real {y} =
        if y = 0 then (1 / 2 : ℝ) else if y = 1 then 1 / 4 else 1 / 8 := fun y ↦ by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        motivatingSourcePMF_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
    have hval_eq : ∀ (θ : Fin 2) (S : Set ((ℤ → Fin 4) × Fin 2))
        (P4 : Fin 4 × Fin 4 → Prop) [DecidablePred P4],
        (∀ ω, (ω, θ) ∈ S ↔ P4 (pair ω)) →
        P.real (Prod.snd ⁻¹' {θ} ∩ S) = (2 : ℝ)⁻¹ * ∑ a : Fin 4, ∑ b : Fin 4,
          if P4 (a, b) then ν.real {a} * ν.real {b} else 0 := by
      intro θ S P4 _ h
      let T : Finset (Fin 4 × Fin 4) := Finset.univ.filter P4
      rw [show Prod.snd ⁻¹' {θ} ∩ S = (pair ⁻¹' (T : Set (Fin 4 × Fin 4))) ×ˢ {θ} from by
        ext ⟨ω, θ'⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
          Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hθ, hS⟩ ↦ ⟨(h ω).1 (hθ ▸ hS), hθ⟩, fun ⟨hT, hθ⟩ ↦ ⟨hθ, hθ ▸ (h ω).2 hT⟩⟩]
      rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
        show (ν₂ {θ}).toReal = (2 : ℝ)⁻¹ by simp [ν₂, ENNReal.toReal_inv], mul_comm _ ((2 : ℝ)⁻¹)]
      congr 1
      rw [← Measure.map_apply hpair_meas (Finset.measurableSet T), hP_map, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs
      · rw [← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]; rfl
      · simp
    have hF0 : ∀ y : Fin 4, (motivatingFragMap y 0 = false ∧ motivatingFragMap y 1 = true) ↔
        y = 1 := fun y ↦ by fin_cases y <;> decide
    have hF1 : ∀ y : Fin 4, motivatingFragMap y 0 = true ↔ (y = 2 ∨ y = 3) := fun y ↦ by
      fin_cases y <;> decide
    have hF2 : ∀ y : Fin 4, motivatingFragMap y 1 = false ↔ (y = 0 ∨ y = 2) := fun y ↦ by
      fin_cases y <;> decide
    have hF13 : ∀ y : Fin 4, (motivatingFragMap y 0 = true ∧ motivatingFragMap y 1 = true) ↔
        y = 3 := fun y ↦ by fin_cases y <;> decide
    have hX_eval : ∀ ω : ℤ → Fin 4,
        X' 0 (ω, (0 : Fin 2)) = motivatingFragMap (ω 1) 0 ∧
        X' 0 (ω, (1 : Fin 2)) = motivatingFragMap (ω 1) 1 ∧
        pastWindow X' 0 2 (ω, (0 : Fin 2)) 0 = motivatingFragMap (ω 0) 0 ∧
        pastWindow X' 0 2 (ω, (0 : Fin 2)) 1 = motivatingFragMap (ω 0) 1 ∧
        pastWindow X' 0 2 (ω, (1 : Fin 2)) 0 = motivatingFragMap (ω 0) 1 ∧
        pastWindow X' 0 2 (ω, (1 : Fin 2)) 1 = motivatingFragMap (ω 1) 0 := fun ω ↦ by
      have hfrag : ∀ {j i : ℤ} {θ : Fin 2}, j = (2 : ℕ) * (i - 1) + (θ.1 + 1 : ℤ) →
          fragmentedProcess motivatingFragMap Y j ω = motivatingFragMap (ω i) θ := fun h ↦
        h ▸ fragmentedProcess_block motivatingFragMap Y _ _ ω
      dsimp only [X']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | (rw [phaseRandomizedProcess_apply]; exact hfrag (by decide)) |
          (rw [pastWindow_apply, phaseRandomizedProcess_apply]; exact hfrag (by decide))
    have hctx_eq : ∀ f : Fin 2 → Bool, f = ctx ↔ f 0 = false ∧ f 1 = true := fun f ↦
      ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨a, b⟩ ↦ funext fun r ↦ by fin_cases r <;> [exact a; exact b]⟩
    have hq0_val : P.real (Prod.snd ⁻¹' {(0 : Fin 2)} ∩ pastWindow X' 0 2 ⁻¹' {ctx}) = 1 / 8 := by
      rw [hval_eq 0 _ (fun p ↦ p.1 = 1) fun ω ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, pair, hctx_eq, hX_eval, hF0]]
      simp only [Fin.sum_univ_four, Fin.isValue, hν_real]; norm_num
    have hp0_val : P.real (Prod.snd ⁻¹' {(0 : Fin 2)} ∩
        (X' 0 ⁻¹' {true} ∩ pastWindow X' 0 2 ⁻¹' {ctx})) = 1 / 32 := by
      rw [hval_eq 0 _ (fun p ↦ p.1 = 1 ∧ (p.2 = 2 ∨ p.2 = 3)) fun ω ↦ by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, pair, hctx_eq,
          hX_eval, hF0, hF1]; tauto]
      simp only [Fin.sum_univ_four, Fin.isValue, hν_real]; norm_num
    have hq1_val : P.real (Prod.snd ⁻¹' {(1 : Fin 2)} ∩ pastWindow X' 0 2 ⁻¹' {ctx}) = 5 / 64 := by
      rw [hval_eq 1 _ (fun p ↦ (p.1 = 0 ∨ p.1 = 2) ∧ (p.2 = 2 ∨ p.2 = 3)) fun ω ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, pair, hctx_eq, hX_eval, hF2, hF1]]
      simp only [Fin.sum_univ_four, Fin.isValue, hν_real]; norm_num
    have hp1_val : P.real (Prod.snd ⁻¹' {(1 : Fin 2)} ∩
        (X' 0 ⁻¹' {true} ∩ pastWindow X' 0 2 ⁻¹' {ctx})) = 5 / 128 := by
      rw [hval_eq 1 _ (fun p ↦ (p.1 = 0 ∨ p.1 = 2) ∧ p.2 = 3) fun ω ↦ by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, pair, hctx_eq,
          hX_eval]; rw [← hF2 (ω 0), ← hF13 (ω 1)]; tauto]
      simp only [Fin.sum_univ_four, Fin.isValue, hν_real]; norm_num
    have hle : (1 / 8 : ℝ) ≤ P.real (pastWindow X' 0 2 ⁻¹' {ctx}) :=
      hq0_val ▸ measureReal_mono Set.inter_subset_right
    rw [hp0_val, hq0_val] at h0_eq; rw [hp1_val, hq1_val] at h1_eq; linarith
  have hDecomp := fragmentation_decomposition motivatingFragMap hErg.isTwoSidedStationary 1
  have hGap2 : optimalSourceLoss Y μ 1 < optimalFragLoss motivatingFragMap Y μ (2 * 1) := by
    linarith
  exact ⟨hErg, hMk, hDef, hPhasePos, hGap2, lt_of_lt_of_le hGap2
    (optimalFragLoss_antitone motivatingFragMap hErg.isTwoSidedStationary.aemeasurable (by omega))⟩

/-- Existential strict-gap non-vacuity witness for `thm:fragmentation`: there exists a two-sided
ergodic `0`-th order Markov source on `Fin 4` and a binary `2`-fragmentation map `φ` such that at
`w = 1 > 0 = k`, `contextDeficit = 0`, `0 < phaseAmbiguity`, and
`optimalSourceLoss Y μ 1 < optimalFragLoss φ Y μ 2 ≤ optimalFragLoss φ Y μ 1`. -/
theorem exists_strict_fragmentation_gap :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℤ → Ω → Fin 4) (φ : FragmentationMap 2 (Fin 4) Bool),
      IsTwoSidedErgodic Y μ ∧ IsKthOrderMarkov Y μ 0 ∧
        contextDeficit φ Y μ 1 = 0 ∧ 0 < phaseAmbiguity φ Y μ 1 ∧
        optimalSourceLoss Y μ 1 < optimalFragLoss φ Y μ (2 * 1) ∧
        optimalSourceLoss Y μ 1 < optimalFragLoss φ Y μ 1 :=
  ⟨ℤ → Fin 4, inferInstance, motivatingSourceLaw, inferInstance, fun i ω ↦ ω i, motivatingFragMap,
    motivatingSource_strict_fragmentation_gap⟩

end MotivatingExampleAndWitness

end Papers.arxiv_2605_13485
