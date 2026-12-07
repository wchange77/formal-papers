module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic J. N. Jorgensen, Steven G.
   Johnson, "Fundamental Bounds and Efficient Estimation for Dead-Time-Constrained Event
   Detection, with Application to Single-Photon Lidar", arXiv:2605.23210 (v1),
   https://arxiv.org/abs/2605.23210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality
public import Papers.arxiv_2605_23210.ScoreCLT

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.Contiguity.Basic
import PaperLib.Statistics.Asymptotic.Contiguity.LeCamFirst
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Local Asymptotic Normality and Contiguity for DED Processes

Formalizes Section 3.1 (`prop:lan` (1)–(2)) and the `ProbabilityTheory.HasLAN` bridge
(`ded_hasLAN`) of Jorgensen and Johnson (`arXiv:2605.23210v1`): safe probability model `safeLaw`,
log-likelihood ratio `dedLLR`, quadratic LAN expansion for bounded local sequences
(`prop_lan_expansion`), mutual contiguity (`prop_lan_contiguity`), and the canonical `HasLAN`
instance (`ded_hasLAN`).

All declarations reside inside `namespace Papers.«arxiv-2605.23210»` under standard Lean axioms.

## Source correspondence (`arXiv:2605.23210v1`)

* `main.tex` L409–435 (`prop:lan`):
  `prop_lan_expansion`, `prop_lan_contiguity`, `ded_hasLAN`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_23210

section LANAndContiguity

/-- Globally defined finite-horizon probability model `P_{θ, T}` clamped to `θ₀` outside `Θ`. -/
def safeLaw {I₀ Ω : Type*} [MeasurableSpace Ω] (Θ : Set (EuclideanSpace ℝ I₀))
    (P : EuclideanSpace ℝ I₀ → Measure Ω) (G Y : ℕ → Ω → Bool)
    (θ₀ : EuclideanSpace ℝ I₀) (T : ℕ) (θ : EuclideanSpace ℝ I₀) :
    Measure (Fin T → Bool × Bool) :=
  @ite _ (θ ∈ Θ) (Classical.propDecidable _)
    (finiteHorizonLaw T (P θ) G Y) (finiteHorizonLaw T (P θ₀) G Y)

/-- Definitional equality for `safeLaw`. -/
theorem safeLaw_def {I₀ Ω : Type*} [MeasurableSpace Ω] (Θ : Set (EuclideanSpace ℝ I₀))
    (P : EuclideanSpace ℝ I₀ → Measure Ω) (G Y : ℕ → Ω → Bool)
    (θ₀ : EuclideanSpace ℝ I₀) (T : ℕ) (θ : EuclideanSpace ℝ I₀) :
    safeLaw Θ P G Y θ₀ T θ = @ite _ (θ ∈ Θ) (Classical.propDecidable _)
      (finiteHorizonLaw T (P θ) G Y) (finiteHorizonLaw T (P θ₀) G Y) := by rfl

theorem safeLaw_eq_of_mem {I₀ Ω : Type*} [MeasurableSpace Ω] (Θ : Set (EuclideanSpace ℝ I₀))
    (P : EuclideanSpace ℝ I₀ → Measure Ω) (G Y : ℕ → Ω → Bool)
    (θ₀ : EuclideanSpace ℝ I₀) (T : ℕ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) :
    safeLaw Θ P G Y θ₀ T θ = finiteHorizonLaw T (P θ) G Y := by
  rw [safeLaw_def, ite_eq_left hθ]

theorem safeLaw_eq_base_of_notMem {I₀ Ω : Type*} [MeasurableSpace Ω]
    (Θ : Set (EuclideanSpace ℝ I₀)) (P : EuclideanSpace ℝ I₀ → Measure Ω)
    (G Y : ℕ → Ω → Bool) (θ₀ : EuclideanSpace ℝ I₀) (T : ℕ) {θ : EuclideanSpace ℝ I₀}
    (hθ : θ ∉ Θ) :
    safeLaw Θ P G Y θ₀ T θ = finiteHorizonLaw T (P θ₀) G Y := by
  rw [safeLaw_def, ite_eq_right hθ]

theorem safeLaw_base {I₀ Ω : Type*} [MeasurableSpace Ω] (Θ : Set (EuclideanSpace ℝ I₀))
    (P : EuclideanSpace ℝ I₀ → Measure Ω) (G Y : ℕ → Ω → Bool)
    {θ₀ : EuclideanSpace ℝ I₀} (hθ₀ : θ₀ ∈ Θ) (T : ℕ) :
    safeLaw Θ P G Y θ₀ T θ₀ = finiteHorizonLaw T (P θ₀) G Y :=
  safeLaw_eq_of_mem Θ P G Y θ₀ T hθ₀

theorem isProbabilityMeasure_safeLaw {I₀ Ω : Type*} [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K}
    {Θ : Set (EuclideanSpace ℝ I₀)} {p : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {P : EuclideanSpace ℝ I₀ → Measure Ω} {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ₀ : EuclideanSpace ℝ I₀} (hθ₀ : θ₀ ∈ Θ)
    (T : ℕ) (θ : EuclideanSpace ℝ I₀) :
    IsProbabilityMeasure (safeLaw Θ P G Y θ₀ T θ) := by
  by_cases hθ : θ ∈ Θ
  · rw [safeLaw_eq_of_mem Θ P G Y θ₀ T hθ]
    have _ := hDED.isProbabilityMeasure hθ
    exact isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  · rw [safeLaw_eq_base_of_notMem Θ P G Y θ₀ T hθ]
    have _ := hDED.isProbabilityMeasure hθ₀
    exact isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y

/-- Log-likelihood ratio `Λ_T(θ', θ) = log(dP_{θ',T} / dP_{θ,T})` on `Fin T → Bool × Bool`. -/
def dedLLR {I₀ Ω : Type*} [MeasurableSpace Ω] (Θ : Set (EuclideanSpace ℝ I₀))
    (P : EuclideanSpace ℝ I₀ → Measure Ω) (G Y : ℕ → Ω → Bool)
    (θ₀ : EuclideanSpace ℝ I₀) (T : ℕ) (θ' θ : EuclideanSpace ℝ I₀)
    (x : Fin T → Bool × Bool) : ℝ :=
  Real.log ((safeLaw Θ P G Y θ₀ T θ').real {x} / (safeLaw Θ P G Y θ₀ T θ).real {x})

/-- Definitional equality for `dedLLR`. -/
theorem dedLLR_def {I₀ Ω : Type*} [MeasurableSpace Ω] (Θ : Set (EuclideanSpace ℝ I₀))
    (P : EuclideanSpace ℝ I₀ → Measure Ω) (G Y : ℕ → Ω → Bool)
    (θ₀ : EuclideanSpace ℝ I₀) (T : ℕ) (θ' θ : EuclideanSpace ℝ I₀) :
    dedLLR Θ P G Y θ₀ T θ' θ = fun x ↦
      Real.log ((safeLaw Θ P G Y θ₀ T θ').real {x} /
        (safeLaw Θ P G Y θ₀ T θ).real {x}) := by rfl

theorem dedLLR_apply {I₀ Ω : Type*} [MeasurableSpace Ω] (Θ : Set (EuclideanSpace ℝ I₀))
    (P : EuclideanSpace ℝ I₀ → Measure Ω) (G Y : ℕ → Ω → Bool)
    (θ₀ : EuclideanSpace ℝ I₀) (T : ℕ) (θ' θ : EuclideanSpace ℝ I₀)
    (x : Fin T → Bool × Bool) :
    dedLLR Θ P G Y θ₀ T θ' θ x =
      Real.log ((safeLaw Θ P G Y θ₀ T θ').real {x} /
        (safeLaw Θ P G Y θ₀ T θ).real {x}) := by rfl

@[fun_prop]
theorem measurable_dedLLR {I₀ Ω : Type*} [MeasurableSpace Ω] (Θ : Set (EuclideanSpace ℝ I₀))
    (P : EuclideanSpace ℝ I₀ → Measure Ω) (G Y : ℕ → Ω → Bool)
    (θ₀ : EuclideanSpace ℝ I₀) (T : ℕ) (θ' θ : EuclideanSpace ℝ I₀) :
    Measurable (dedLLR Θ P G Y θ₀ T θ' θ) :=
  measurable_of_finite _

private lemma safeLaw_singleton_pos_iff {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (T : ℕ) (θ' θ : EuclideanSpace ℝ I₀) (x : Fin T → Bool × Bool) :
    0 < (safeLaw Θ P G Y θ₀ T θ').real {x} ↔ 0 < (safeLaw Θ P G Y θ₀ T θ).real {x} := by
  classical
  obtain ⟨eps, heps, hp_bdd⟩ := hAss.exists_prob_bounds
  have hpos_mem : ∀ ϑ ∈ Θ, 0 < (finiteHorizonLaw T (P ϑ) G Y).real {x} ↔
      IsFeasiblePath T x ∧ 0 < gatingPathWeight T Φ x := fun ϑ hϑ ↦ by
    rw [ded_finiteHorizon_factorization hDED hϑ T x]
    by_cases hx : IsFeasiblePath T x
    · rw [ite_eq_left hx]
      have hbf_pos : 0 < bernoulliPathFactor K T p x ϑ :=
        bernoulliPathFactor_pos (fun r ↦
          ⟨heps.trans_le (hp_bdd ϑ hϑ r).1, by linarith [(hp_bdd ϑ hϑ r).2]⟩) x
      exact ⟨fun hm ↦ ⟨hx, pos_of_mul_pos_left hm hbf_pos.le⟩,
        fun ⟨_, hg⟩ ↦ mul_pos hg hbf_pos⟩
    · rw [ite_eq_right hx]
      exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun ⟨hx', _⟩ ↦ absurd hx' hx⟩
  let ϑ' := if θ' ∈ Θ then θ' else θ₀
  let ϑ := if θ ∈ Θ then θ else θ₀
  have hϑ' : ϑ' ∈ Θ := by dsimp [ϑ']; split_ifs with h <;> [exact h; exact hAss.theta0_mem]
  have hϑ : ϑ ∈ Θ := by dsimp [ϑ]; split_ifs with h <;> [exact h; exact hAss.theta0_mem]
  have heq' : safeLaw Θ P G Y θ₀ T θ' = finiteHorizonLaw T (P ϑ') G Y := by
    dsimp [ϑ']; split_ifs with h
    · exact safeLaw_eq_of_mem Θ P G Y θ₀ T h
    · exact safeLaw_eq_base_of_notMem Θ P G Y θ₀ T h
  have heq : safeLaw Θ P G Y θ₀ T θ = finiteHorizonLaw T (P ϑ) G Y := by
    dsimp [ϑ]; split_ifs with h
    · exact safeLaw_eq_of_mem Θ P G Y θ₀ T h
    · exact safeLaw_eq_base_of_notMem Θ P G Y θ₀ T h
  rw [heq', heq, hpos_mem ϑ' hϑ', hpos_mem ϑ hϑ]

theorem safeLaw_absolutelyContinuous {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (T : ℕ) (θ' θ : EuclideanSpace ℝ I₀) :
    safeLaw Θ P G Y θ₀ T θ' ≪ safeLaw Θ P G Y θ₀ T θ := by
  classical
  have _ := isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ'
  have _ := isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  intro S hS0
  have hS_eq : S = ⋃ x ∈ Finset.univ.filter (· ∈ S), ({x} : Set (Fin T → Bool × Bool)) := by
    ext x; simp
  rw [hS_eq, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    fun _ _ ↦ MeasurableSet.singleton _]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hxS : x ∈ S := (Finset.mem_filter.mp hx).2
  have hx0 : (safeLaw Θ P G Y θ₀ T θ).real {x} = 0 := by
    rw [measureReal_def, measure_mono_null (Set.singleton_subset_iff.mpr hxS) hS0,
      ENNReal.toReal_zero]
  have hx'0 : (safeLaw Θ P G Y θ₀ T θ').real {x} = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    rw [safeLaw_singleton_pos_iff hDED hAss T θ' θ x, hx0] at hpos
    exact lt_irrefl 0 hpos
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hx'0
  rcases hx'0 with h | htop
  · exact h
  · exact absurd htop (measure_ne_top _ _)

theorem safeLaw_rnDeriv_ae_eq_exp_dedLLR {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (T : ℕ) (θ' θ : EuclideanSpace ℝ I₀) :
    (fun x ↦ ((safeLaw Θ P G Y θ₀ T θ').rnDeriv (safeLaw Θ P G Y θ₀ T θ) x).toReal) =ᵐ[
        safeLaw Θ P G Y θ₀ T θ]
      fun x ↦ Real.exp (dedLLR Θ P G Y θ₀ T θ' θ x) := by
  classical
  let μ' := safeLaw Θ P G Y θ₀ T θ'
  let μ := safeLaw Θ P G Y θ₀ T θ
  have _ : IsProbabilityMeasure μ' := isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ'
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  have hae_pos : ∀ᵐ x ∂μ, 0 < μ.real {x} := by
    rw [ae_iff]
    have hsub : {x : Fin T → Bool × Bool | ¬ 0 < μ.real {x}} =
        ⋃ x ∈ Finset.univ.filter (fun x ↦ ¬ 0 < μ.real {x}),
          ({x} : Set (Fin T → Bool × Bool)) := by
      ext x; simp
    rw [hsub, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      fun _ _ ↦ MeasurableSet.singleton _]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnot : ¬ 0 < μ.real {x} := (Finset.mem_filter.mp hx).2
    have h0 : μ.real {x} = 0 := le_antisymm (not_lt.mp hnot) measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    rcases h0 with h | htop
    · exact h
    · exact absurd htop (measure_ne_top _ _)
  let f : (Fin T → Bool × Bool) → ℝ≥0∞ := fun y ↦ μ' {y} / μ {y}
  have hwith : μ' = μ.withDensity f := by
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_fintype]
    have hsum_univ : s = ⋃ y ∈ (Finset.univ : Finset (Fin T → Bool × Bool)).filter (· ∈ s),
        ({y} : Set (Fin T → Bool × Bool)) := by
      ext y; simp
    conv_lhs => rw [hsum_univ]
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      fun _ _ ↦ MeasurableSet.singleton _, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hys : y ∈ s
    · rw [Set.indicator_of_mem hys, ite_eq_left hys]
      dsimp only [f]
      by_cases hy0 : μ {y} = 0
      · have hy'0 : μ' {y} = 0 := safeLaw_absolutelyContinuous hDED hAss T θ' θ hy0
        simp [hy0, hy'0]
      · exact (ENNReal.div_mul_cancel hy0 (measure_ne_top μ {y})).symm
    · rw [Set.indicator_of_notMem hys, ite_eq_right hys, zero_mul]
  have hrn_ae : μ'.rnDeriv μ =ᵐ[μ] f := by
    rw [hwith]
    exact Measure.rnDeriv_withDensity μ (measurable_of_finite f)
  filter_upwards [hae_pos, hrn_ae] with x hx_pos hrn_x
  change (μ'.rnDeriv μ x).toReal = Real.exp (dedLLR Θ P G Y θ₀ T θ' θ x)
  rw [hrn_x]
  dsimp only [f]
  rw [ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, dedLLR_apply]
  have hx'_pos : 0 < μ'.real {x} := (safeLaw_singleton_pos_iff hDED hAss T θ' θ x).mpr hx_pos
  exact (Real.exp_log (div_pos hx'_pos hx_pos)).symm

theorem dedLLR_eq_phaseLogLik_sub {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {T : ℕ} {θ' : EuclideanSpace ℝ I₀} (hθ' : θ' ∈ Θ) {x : Fin T → Bool × Bool}
    (hx : 0 < (finiteHorizonLaw T (P θ₀) G Y).real {x}) :
    dedLLR Θ P G Y θ₀ T θ' θ₀ x = phaseLogLik K T p x θ' - phaseLogLik K T p x θ₀ := by
  obtain ⟨eps, heps, hp_bdd⟩ := hAss.exists_prob_bounds
  have hp_ioo : ∀ ϑ ∈ Θ, ∀ r : Fin K, p ϑ r ∈ Set.Ioo (0 : ℝ) 1 := fun ϑ hϑ r ↦
    ⟨heps.trans_le (hp_bdd ϑ hϑ r).1, by linarith [(hp_bdd ϑ hϑ r).2]⟩
  rw [dedLLR_apply, safeLaw_eq_of_mem Θ P G Y θ₀ T hθ', safeLaw_base Θ P G Y hAss.theta0_mem T]
  have hx' : 0 < (finiteHorizonLaw T (P θ') G Y).real {x} := by
    rw [← safeLaw_eq_of_mem Θ P G Y θ₀ T hθ', safeLaw_singleton_pos_iff hDED hAss T θ' θ₀ x,
      safeLaw_base Θ P G Y hAss.theta0_mem T]
    exact hx
  rw [Real.log_div hx'.ne' hx.ne',
    ded_log_finiteHorizon_eq_phaseLogLik hDED hθ' hx' (hp_ioo θ' hθ'),
    ded_log_finiteHorizon_eq_phaseLogLik hDED hAss.theta0_mem hx (hp_ioo θ₀ hAss.theta0_mem)]
  ring

private lemma finiteHorizonLaw_ae_pos_feasible {I₀ Ω : Type*} [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hθ₀ : θ₀ ∈ Θ) (T : ℕ) :
    ∀ᵐ x ∂(finiteHorizonLaw T (P θ₀) G Y),
      0 < (finiteHorizonLaw T (P θ₀) G Y).real {x} ∧ IsFeasiblePath T x := by
  classical
  let _ := hDED.isProbabilityMeasure hθ₀
  let μ := finiteHorizonLaw T (P θ₀) G Y
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  have hae : ∀ᵐ x ∂μ, 0 < μ.real {x} := by
    rw [ae_iff]
    have hsub : {x : Fin T → Bool × Bool | ¬ 0 < μ.real {x}} =
        ⋃ x ∈ Finset.univ.filter (fun x ↦ ¬ 0 < μ.real {x}),
          ({x} : Set (Fin T → Bool × Bool)) := by
      ext x; simp
    rw [hsub, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      fun _ _ ↦ MeasurableSet.singleton _]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have h0 : μ.real {x} = 0 :=
      le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    rcases h0 with h | htop
    · exact h
    · exact absurd htop (measure_ne_top _ _)
  filter_upwards [hae] with x hx
  exact ⟨hx, isFeasiblePath_of_finiteHorizonLaw_pos hDED hθ₀ hx⟩

private lemma tendstoInProb_finiteHorizonLaw_iff {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {P : Measure Ω} {G Y : ℕ → Ω → Bool}
    (hG : ∀ t, Measurable (G t)) (hY : ∀ t, Measurable (Y t))
    (X : (t : ℕ) → (Fin t → Bool × Bool) → E) (c : E) :
    TendstoInProb atTop (fun t ↦ finiteHorizonLaw t P G Y) X c ↔
      TendstoInProb atTop (fun _ ↦ P) (fun t ω ↦ X t (finiteHorizonObs t G Y ω)) c := by
  simp only [tendstoInProb_iff]
  refine forall₂_congr fun ε _ ↦ tendsto_congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [finiteHorizonLaw_def, MeasureTheory.map_measureReal_apply
    (measurable_finiteHorizonObs t hG hY) (MeasurableSet.of_discrete)]
  rfl

/-- **Proposition (`prop:lan` (2), `main.tex` L421–431)**: For ANY bounded sequence
`h : ℕ → EuclideanSpace ℝ I₀`, the log-likelihood ratio `dedLLR` satisfies the quadratic LAN
expansion in `P_{θ₀, t}`-probability. -/
theorem prop_lan_expansion {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {h : ℕ → EuclideanSpace ℝ I₀} (hbdd : ∃ M : ℝ, ∀ t : ℕ, ‖h t‖ ≤ M) :
    TendstoInProb atTop (fun t ↦ finiteHorizonLaw t (P θ₀) G Y)
      (fun t x ↦ dedLLR Θ P G Y θ₀ t (θ₀ + (Real.sqrt t)⁻¹ • h t) θ₀ x -
        (⟪h t, dedNormalizedScore K t hK p lam θ₀ x⟫ -
          (1 / 2) * ⟪h t, (fisherInfoRate K p lam (γ θ₀) θ₀).toEuclideanLin (h t)⟫)) 0 := by
  let _ : IsProbabilityMeasure (P θ₀) := hDED.isProbabilityMeasure hAss.theta0_mem
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (norm_nonneg (h 0)).trans (hM 0)
  obtain ⟨ρ, hρ_pos, C, hC0, hball, htay⟩ := exists_ball_taylor_binLogProb hAss
  let I₀_mat := fisherInfoRate K p lam (γ θ₀) θ₀
  rw [tendstoInProb_finiteHorizonLaw_iff hDED.measurable_G hDED.measurable_Y]
  rw [tendstoInProb_iff]
  intro ε hε
  have hquad_prob : ∀ η > 0, Tendsto (fun t : ℕ ↦ (P θ₀).real {ω | η ≤
      |⟪h t, ((empHessAvg K t hK lam (finiteHorizonObs t G Y ω) θ₀ + I₀_mat).toEuclideanLin
        (h t))⟫|}) atTop (𝓝 0) := by
    intro η hη
    let c_entry : ℝ := M ^ 2 + 1
    have hc_pos : 0 < c_entry := by positivity
    have hentry := fun i j : I₀ ↦ (tendstoInProb_iff.mp
      (tendstoInProb_empHessAvg hDED hAss i j)) (η / ((Fintype.card I₀ : ℝ) ^ 2 * c_entry + 1))
      (by positivity)
    have hsum : Tendsto (fun t : ℕ ↦ ∑ p_ij : I₀ × I₀, (P θ₀).real {ω |
        η / ((Fintype.card I₀ : ℝ) ^ 2 * c_entry + 1) ≤
          dist (empHessAvg K t hK lam (finiteHorizonObs t G Y ω) θ₀ p_ij.1 p_ij.2)
            (-I₀_mat p_ij.1 p_ij.2)}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset (I₀ × I₀)) fun p_ij _ ↦
        hentry p_ij.1 p_ij.2
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_) hsum
    refine (measureReal_mono (h₂ := measure_ne_top _ _) fun ω hω ↦ ?_).trans
      (measureReal_biUnion_finset_le _ _)
    simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_univ, Real.dist_eq,
      sub_neg_eq_add, Prod.exists]
    by_contra hnot; push Not at hnot
    let D_mat := empHessAvg K t hK lam (finiteHorizonObs t G Y ω) θ₀ + I₀_mat
    have hinner_eq : ⟪h t, D_mat.toEuclideanLin (h t)⟫ =
        ∑ i : I₀, ∑ j : I₀, h t i * h t j * D_mat i j := by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hcoord_le : ∀ i : I₀, |h t i| ≤ M := fun i ↦
      (PiLp.norm_apply_le (h t) i).trans (hM t)
    have hcard_pos : (0 : ℝ) ≤ (Fintype.card I₀ : ℝ) ^ 2 * c_entry + 1 := by positivity
    have hbound : |⟪h t, D_mat.toEuclideanLin (h t)⟫| ≤
        ∑ i : I₀, ∑ j : I₀, M ^ 2 * (η / ((Fintype.card I₀ : ℝ) ^ 2 * c_entry + 1)) := by
      rw [hinner_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [abs_mul, abs_mul]
      have hij : |h t i| * |h t j| ≤ M ^ 2 := by
        rw [sq]; exact mul_le_mul (hcoord_le i) (hcoord_le j) (abs_nonneg _) hM0
      have hij_lt := hnot i j trivial
      exact mul_le_mul hij hij_lt.le (abs_nonneg _) (sq_nonneg M)
    have hsum_lt : (∑ _i : I₀, ∑ _j : I₀,
        M ^ 2 * (η / ((Fintype.card I₀ : ℝ) ^ 2 * c_entry + 1))) < η := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hle_m : (Fintype.card I₀ : ℝ) * ((Fintype.card I₀ : ℝ) * M ^ 2) <
          (Fintype.card I₀ : ℝ) ^ 2 * c_entry + 1 := by
        nlinarith [sq_nonneg (Fintype.card I₀ : ℝ)]
      have hdiv_lt : ((Fintype.card I₀ : ℝ) * ((Fintype.card I₀ : ℝ) * M ^ 2)) *
          (η / ((Fintype.card I₀ : ℝ) ^ 2 * c_entry + 1)) < η := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        rw [mul_comm η]; exact mul_lt_mul_of_pos_right hle_m hη
      simpa [mul_assoc] using hdiv_lt
    exact not_le_of_gt (hbound.trans_lt hsum_lt) hω
  have hstep_small : ∀ᶠ t : ℕ in atTop,
      0 < t ∧ (Real.sqrt t)⁻¹ * M < ρ ∧ C * M ^ 3 / Real.sqrt t < ε / 2 := by
    have h1 := eventually_gt_atTop 0
    have h2 : Tendsto (fun t : ℕ ↦ (Real.sqrt t)⁻¹ * M) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
        tendsto_natCast_atTop_atTop).mul_const M
    have h3 : Tendsto (fun t : ℕ ↦ C * M ^ 3 / Real.sqrt t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
          tendsto_natCast_atTop_atTop).const_mul (C * M ^ 3)
    exact h1.and ((h2.eventually (gt_mem_nhds hρ_pos)).and
      (h3.eventually (gt_mem_nhds (half_pos hε))))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hquad_prob ε hε)
  filter_upwards [hstep_small] with t ⟨ht_pos, hρ_t, hrem_t⟩
  have ht_rpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_rpos
  have hh_norm : ‖(Real.sqrt t)⁻¹ • h t‖ < ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    exact (mul_le_mul_of_nonneg_left (hM t) (inv_nonneg.mpr hsqrt_pos.le)).trans_lt hρ_t
  have hθ_t_mem : θ₀ + (Real.sqrt t)⁻¹ • h t ∈ Θ := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh_norm)
  have hae_x : ∀ᵐ ω ∂(P θ₀),
      0 < (finiteHorizonLaw t (P θ₀) G Y).real {finiteHorizonObs t G Y ω} ∧
      IsFeasiblePath t (finiteHorizonObs t G Y ω) := by
    have hlaw_ae := finiteHorizonLaw_ae_pos_feasible hDED hAss.theta0_mem t
    rw [finiteHorizonLaw_def] at hlaw_ae ⊢
    exact ae_of_ae_map
      (measurable_finiteHorizonObs t hDED.measurable_G hDED.measurable_Y).aemeasurable hlaw_ae
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hae_x] with ω ⟨hx_pos, hx_feas⟩ hdist
  simp only [Real.dist_eq, sub_zero] at hdist ⊢
  let x := finiteHorizonObs t G Y ω
  have hllr_eq := dedLLR_eq_phaseLogLik_sub hDED hAss hθ_t_mem hx_pos
  rw [hllr_eq, phaseLogLik_eq_sum_fin hK hx_feas, phaseLogLik_eq_sum_fin hK hx_feas,
    ← Finset.sum_sub_distrib] at hdist
  have hquad_eq : ⟪h t, dedNormalizedScore K t hK p lam θ₀ x⟫ +
      (1 / 2) * ⟪h t, (empHessAvg K t hK lam x θ₀).toEuclideanLin (h t)⟫ =
      ∑ s : Fin t, boolVal (x s).1 * (⟪(Real.sqrt t)⁻¹ • h t,
          binScore (fun ϑ ↦ p ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩)
            (fun ϑ ↦ lam ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩) (x s).2 θ₀⟫ +
        (1 / 2) * ⟪(Real.sqrt t)⁻¹ • h t,
          (binHessian (fun ϑ ↦ lam ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩) (x s).2 θ₀).toEuclideanLin
            ((Real.sqrt t)⁻¹ • h t)⟫) := by
    rw [dedNormalizedScore_eq_phaseLogLikGrad, phaseLogLikGrad_apply, empHessAvg_apply,
      phaseLogLikHess_apply, inner_smul_right, inner_sum, Finset.mul_sum]
    simp only [map_sum Matrix.toEuclideanLin, LinearMap.sum_apply, inner_sum,
      map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, inner_smul_right, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hinv_sq (z : ℝ) : (Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * z) = (t : ℝ)⁻¹ * z := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt ht_rpos.le]
    rw [inner_smul_left, conj_trivial, inner_smul_left, conj_trivial,
      LinearMap.map_smul, inner_smul_right, hinv_sq]
    ring
  have hsplit_err : (∑ s : Fin t, boolVal (x s).1 * (binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K,
      Nat.mod_lt s.1 hK⟩) (x s).2 (θ₀ + (Real.sqrt t)⁻¹ • h t) - binLogProb (fun ϑ ↦ p ϑ
      ⟨s.1 % K, Nat.mod_lt s.1 hK⟩) (x s).2 θ₀)) -
      (⟪h t, dedNormalizedScore K t hK p lam θ₀ x⟫ -
        (1 / 2) * ⟪h t, I₀_mat.toEuclideanLin (h t)⟫) =
      (∑ s : Fin t, boolVal (x s).1 * (binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩)
        (x s).2 (θ₀ + (Real.sqrt t)⁻¹ • h t) - binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K,
        Nat.mod_lt s.1 hK⟩) (x s).2 θ₀ -
        ⟪(Real.sqrt t)⁻¹ • h t, binScore (fun ϑ ↦ p ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩)
          (fun ϑ ↦ lam ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩) (x s).2 θ₀⟫ -
        (1 / 2) * ⟪(Real.sqrt t)⁻¹ • h t, (binHessian (fun ϑ ↦ lam ϑ ⟨s.1 % K,
          Nat.mod_lt s.1 hK⟩) (x s).2 θ₀).toEuclideanLin ((Real.sqrt t)⁻¹ • h t)⟫)) +
      (1 / 2) * ⟪h t, (empHessAvg K t hK lam x θ₀ + I₀_mat).toEuclideanLin (h t)⟫ := by
    have halg : ∀ a b c d : ℝ, a - (b - c) = (a - (b + d)) + (d + c) := fun _ _ _ _ ↦ by ring
    rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right, mul_add,
      halg _ _ _ ((1 / 2) * ⟪h t, (empHessAvg K t hK lam x θ₀).toEuclideanLin (h t)⟫),
      hquad_eq, ← Finset.sum_sub_distrib]
    have hsub_sum : ∑ s : Fin t, (boolVal (x s).1 * (binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K,
        Nat.mod_lt s.1 hK⟩) (x s).2 (θ₀ + (Real.sqrt t)⁻¹ • h t) - binLogProb (fun ϑ ↦ p ϑ
        ⟨s.1 % K, Nat.mod_lt s.1 hK⟩) (x s).2 θ₀) - boolVal (x s).1 *
        (⟪(Real.sqrt t)⁻¹ • h t, binScore (fun ϑ ↦ p ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩)
          (fun ϑ ↦ lam ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩) (x s).2 θ₀⟫ + (1 / 2) *
          ⟪(Real.sqrt t)⁻¹ • h t, (binHessian (fun ϑ ↦ lam ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩)
          (x s).2 θ₀).toEuclideanLin ((Real.sqrt t)⁻¹ • h t)⟫)) =
        ∑ s : Fin t, boolVal (x s).1 * (binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩)
          (x s).2 (θ₀ + (Real.sqrt t)⁻¹ • h t) - binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K,
          Nat.mod_lt s.1 hK⟩) (x s).2 θ₀ -
          ⟪(Real.sqrt t)⁻¹ • h t, binScore (fun ϑ ↦ p ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩)
            (fun ϑ ↦ lam ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩) (x s).2 θ₀⟫ -
          (1 / 2) * ⟪(Real.sqrt t)⁻¹ • h t, (binHessian (fun ϑ ↦ lam ϑ ⟨s.1 % K,
            Nat.mod_lt s.1 hK⟩) (x s).2 θ₀).toEuclideanLin ((Real.sqrt t)⁻¹ • h t)⟫) := by
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsub_sum]
  have hrem_det : |∑ s : Fin t, boolVal (x s).1 * (binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K,
      Nat.mod_lt s.1 hK⟩) (x s).2 (θ₀ + (Real.sqrt t)⁻¹ • h t) - binLogProb (fun ϑ ↦ p ϑ
      ⟨s.1 % K, Nat.mod_lt s.1 hK⟩) (x s).2 θ₀ -
      ⟪(Real.sqrt t)⁻¹ • h t, binScore (fun ϑ ↦ p ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩)
        (fun ϑ ↦ lam ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩) (x s).2 θ₀⟫ -
      (1 / 2) * ⟪(Real.sqrt t)⁻¹ • h t, (binHessian (fun ϑ ↦ lam ϑ ⟨s.1 % K,
        Nat.mod_lt s.1 hK⟩) (x s).2 θ₀).toEuclideanLin ((Real.sqrt t)⁻¹ • h t)⟫)| ≤
      C * M ^ 3 / Real.sqrt t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hnorm3 : ‖(Real.sqrt t)⁻¹ • h t‖ ^ 3 ≤ (M / Real.sqrt t) ^ 3 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 3
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hM t) hsqrt_pos.le
    calc ∑ s : Fin t, |boolVal (x s).1 * _|
        ≤ ∑ _s : Fin t, (C * (M / Real.sqrt t) ^ 3) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (boolVal_nonneg _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (boolVal_le_one _)).trans
            ((htay ⟨s.1 % K, Nat.mod_lt s.1 hK⟩ (x s).2 _ hh_norm).trans
              (mul_le_mul_of_nonneg_left hnorm3 hC0))
      _ = (t : ℝ) * (C * (M / Real.sqrt t) ^ 3) := by simp
      _ = C * M ^ 3 / Real.sqrt t := by
          rw [div_pow, mul_div_assoc', pow_succ (Real.sqrt t) 2, Real.sq_sqrt ht_rpos.le,
            mul_comm (t : ℝ) (Real.sqrt t)]
          field_simp [ht_rpos.ne', hsqrt_pos.ne']
  have hsplit_err' : (∑ s : Fin t, (boolVal (x s).1 * binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K,
      Nat.mod_lt s.1 hK⟩) (x s).2 (θ₀ + (Real.sqrt t)⁻¹ • h t) - boolVal (x s).1 *
      binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩) (x s).2 θ₀)) -
      (⟪h t, dedNormalizedScore K t hK p lam θ₀ x⟫ -
        (1 / 2) * ⟪h t, I₀_mat.toEuclideanLin (h t)⟫) =
      (∑ s : Fin t, boolVal (x s).1 * (binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩)
        (x s).2 (θ₀ + (Real.sqrt t)⁻¹ • h t) - binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K,
        Nat.mod_lt s.1 hK⟩) (x s).2 θ₀ -
        ⟪(Real.sqrt t)⁻¹ • h t, binScore (fun ϑ ↦ p ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩)
          (fun ϑ ↦ lam ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩) (x s).2 θ₀⟫ -
        (1 / 2) * ⟪(Real.sqrt t)⁻¹ • h t, (binHessian (fun ϑ ↦ lam ϑ ⟨s.1 % K,
          Nat.mod_lt s.1 hK⟩) (x s).2 θ₀).toEuclideanLin ((Real.sqrt t)⁻¹ • h t)⟫)) +
      (1 / 2) * ⟪h t, (empHessAvg K t hK lam x θ₀ + I₀_mat).toEuclideanLin (h t)⟫ := by
    simpa [mul_sub] using hsplit_err
  change ε ≤ |(∑ s : Fin t, (boolVal (x s).1 * binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K,
      Nat.mod_lt s.1 hK⟩) (x s).2 (θ₀ + (Real.sqrt t)⁻¹ • h t) - boolVal (x s).1 *
      binLogProb (fun ϑ ↦ p ϑ ⟨s.1 % K, Nat.mod_lt s.1 hK⟩) (x s).2 θ₀)) -
      (⟪h t, dedNormalizedScore K t hK p lam θ₀ x⟫ -
        (1 / 2) * ⟪h t, I₀_mat.toEuclideanLin (h t)⟫)| at hdist
  rw [hsplit_err'] at hdist
  have htri := hdist.trans (abs_add_le _ _)
  rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri
  linarith only [htri, hrem_det, hrem_t]

private lemma isContiguous_of_subseq_isContiguous {Ω : ℕ → Type*}
    [∀ t, MeasurableSpace (Ω t)] {A B : (t : ℕ) → Measure (Ω t)}
    [∀ t, IsFiniteMeasure (A t)] [∀ t, IsFiniteMeasure (B t)]
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      IsContiguous atTop (fun k ↦ A (φ (ψ k))) (fun k ↦ B (φ (ψ k)))) :
    IsContiguous atTop A B := by
  by_contra hnot
  rw [isContiguous_atTop_iff_forall_pos_exists_lt] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hbad⟩ := hnot
  choose φ₀ hφ₀_ge hφ₀_good using fun k : ℕ ↦ hbad ((1 / 2 : ℝ) ^ k) (by positivity) k
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (φ₀ 0) (fun m prev ↦ φ₀ (max (m + 1) (prev + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Nat.lt_succ_self (φ k)).trans_le ((le_max_right (k + 1) (φ k + 1)).trans (hφ₀_ge _))
  have hφ_good (k : ℕ) : ∃ S : Set (Ω (φ k)), MeasurableSet S ∧
      (B (φ k)).real S < (1 / 2 : ℝ) ^ k ∧ ε₀ ≤ (A (φ k)).real S := by
    cases k with
    | zero => exact hφ₀_good 0
    | succ k =>
      obtain ⟨S, hSm, hSB, hSA⟩ := hφ₀_good (max (k + 1) (φ k + 1))
      exact ⟨S, hSm, hSB.trans_le
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left _ _)), hSA⟩
  choose S hS_meas hS_B hS_A using hφ_good
  obtain ⟨ψ, hψ_strict, hcont⟩ := hsub φ hφ_strict
  have hB_lim : Tendsto (fun k : ℕ ↦ (B (φ (ψ k))).real (S (ψ k))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ (hS_B (ψ k)).le) ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      hψ_strict.tendsto_atTop
  have hA_lim := hcont.tendsto_measureReal (A := fun k ↦ S (ψ k)) (fun k ↦ hS_meas (ψ k)) hB_lim
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hA_lim).2 ε₀ hε₀).exists
  exact not_lt_of_ge (hS_A (ψ k)) hk

/-- **Proposition (`prop:lan` (1), `main.tex` L420)**: For ANY bounded sequence
`h : ℕ → EuclideanSpace ℝ I₀`, `safeLaw ... t (θ₀ + (Real.sqrt t)⁻¹ • h t)` and
`finiteHorizonLaw t (P θ₀) G Y` are mutually contiguous along `atTop`. -/
theorem prop_lan_contiguity {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {h : ℕ → EuclideanSpace ℝ I₀} (hbdd : ∃ M : ℝ, ∀ t : ℕ, ‖h t‖ ≤ M) :
    IsMutuallyContiguous atTop
      (fun t ↦ safeLaw Θ P G Y θ₀ t (θ₀ + (Real.sqrt t)⁻¹ • h t))
      (fun t ↦ finiteHorizonLaw t (P θ₀) G Y) := by
  classical
  let _ : IsProbabilityMeasure (P θ₀) := hDED.isProbabilityMeasure hAss.theta0_mem
  have _ : ∀ t θ, IsProbabilityMeasure (safeLaw Θ P G Y θ₀ t θ) :=
    fun t θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem t θ
  have _ : ∀ t, IsProbabilityMeasure (finiteHorizonLaw t (P θ₀) G Y) := fun t ↦
    isProbabilityMeasure_finiteHorizonLaw t hDED.measurable_G hDED.measurable_Y
  obtain ⟨M, hM⟩ := hbdd
  let Q : (t : ℕ) → Measure (Fin t → Bool × Bool) :=
    fun t ↦ safeLaw Θ P G Y θ₀ t (θ₀ + (Real.sqrt t)⁻¹ • h t)
  let P₀ : (t : ℕ) → Measure (Fin t → Bool × Bool) :=
    fun t ↦ finiteHorizonLaw t (P θ₀) G Y
  let I₀_mat := fisherInfoRate K p lam (γ θ₀) θ₀
  have hI₀_psd : I₀_mat.PosSemidef := hAss.fisherInfoRate_posDef.posSemidef
  have hscore := ded_score_tendstoInDistribution hDED hAss
  have hexp := prop_lan_expansion hDED hAss ⟨M, hM⟩
  have hsub_mut : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      IsMutuallyContiguous atTop (fun k ↦ P₀ (φ (ψ k))) (fun k ↦ Q (φ (ψ k))) := by
    intro φ hφ
    have hmem : ∀ k, h (φ k) ∈ Metric.closedBall (0 : EuclideanSpace ℝ I₀) M := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hM (φ k)
    obtain ⟨h_lim, _hh_mem, ψ, hψ_strict, hh_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ I₀) M).tendsto_subseq hmem
    let α : ℕ → ℕ := φ ∘ ψ
    have hα_strict : StrictMono α := hφ.comp hψ_strict
    have hα_top : Tendsto α atTop atTop := hα_strict.tendsto_atTop
    have hscore_sub : TendstoInDistribution
        (fun k x ↦ dedNormalizedScore K (α k) hK p lam θ₀ x) atTop
        (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀) (fun k ↦ P₀ (α k))
        (multivariateGaussian 0 I₀_mat) :=
      hscore.comp_tendsto hα_top
    have hh_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P₀ (α k)).real {x |
        ε ≤ dist (h (α k)) h_lim}) atTop (𝓝 0) := by
      intro ε hε
      refine tendsto_const_nhds.congr' ((hh_lim.eventually (Metric.ball_mem_nhds h_lim hε)).mono
        fun k hk ↦ ?_)
      have hk' : dist (h (α k)) h_lim < ε := hk
      have hemp : {x : Fin (α k) → Bool × Bool | ε ≤ dist (h (α k)) h_lim} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact hk'
      dsimp only
      rw [hemp, measureReal_empty]
    let g : EuclideanSpace ℝ I₀ × EuclideanSpace ℝ I₀ → ℝ := fun q ↦
      ⟪q.2, q.1⟫ - (1 / 2) * ⟪q.2, I₀_mat.toEuclideanLin q.2⟫
    have hg_cont : Continuous g :=
      (continuous_snd.inner continuous_fst).sub (continuous_const.mul
        (continuous_snd.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat).continuous.comp
          continuous_snd |>.congr fun q ↦ Matrix.toEuclideanCLM_apply I₀_mat q.2)))
    have hquad_sub := hscore_sub.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (W := fun k _ ↦ h (α k)) (c := h_lim) hg_cont (fun _ ↦ aemeasurable_const) hh_prob
    let σ_sq : ℝ≥0 := ⟨⟪h_lim, I₀_mat.toEuclideanLin h_lim⟫, by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
      exact hI₀_psd.dotProduct_mulVec_nonneg h_lim.ofLp⟩
    have hlim_law : HasLaw (fun q : EuclideanSpace ℝ I₀ ↦ g (id q, h_lim))
        (gaussianReal (-(σ_sq : ℝ) / 2) σ_sq) (multivariateGaussian 0 I₀_mat) := by
      have hproj := hasLaw_inner_right_multivariateGaussian hI₀_psd
        (HasLaw.id (μ := multivariateGaussian 0 I₀_mat)) h_lim
      have hv : (⟨h_lim.ofLp ⬝ᵥ I₀_mat.mulVec h_lim.ofLp,
          hI₀_psd.dotProduct_mulVec_nonneg h_lim.ofLp⟩ : ℝ≥0) = σ_sq := by
        ext
        exact (Matrix.inner_toEuclideanCLM I₀_mat h_lim h_lim).symm.trans
          (congrArg (⟪h_lim, ·⟫) (Matrix.toEuclideanCLM_apply I₀_mat h_lim))
      rw [inner_zero_left, hv] at hproj
      have hshift := gaussianReal_add_const hproj (-(σ_sq : ℝ) / 2)
      rw [zero_add] at hshift
      have hfun : (fun z : EuclideanSpace ℝ I₀ ↦ ⟪id z, h_lim⟫ + -(σ_sq : ℝ) / 2) =
          fun q ↦ g (id q, h_lim) := by
        ext z; dsimp only [g, id_eq]
        rw [show (σ_sq : ℝ) = ⟪h_lim, I₀_mat.toEuclideanLin h_lim⟫ from rfl, real_inner_comm]
        ring
      exact hfun ▸ hshift
    have hquad_id : TendstoInDistribution (fun k x ↦ g (dedNormalizedScore K (α k) hK p lam θ₀ x,
        h (α k))) atTop (id : ℝ → ℝ) (fun k ↦ P₀ (α k))
        (gaussianReal (-(σ_sq : ℝ) / 2) σ_sq) := by
      have hpm : (⟨(multivariateGaussian 0 I₀_mat).map (fun q ↦ g (id q, h_lim)),
            inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨(gaussianReal (-(σ_sq : ℝ) / 2) σ_sq).map id, inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective (hlim_law.map_eq.trans Measure.map_id.symm)
      exact ⟨hquad_sub.forall_aemeasurable, aemeasurable_id, hpm ▸ hquad_sub.tendsto⟩
    have hexp_sub : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P₀ (α k)).real {x |
        ε ≤ dist (dedLLR Θ P G Y θ₀ (α k) (θ₀ + (Real.sqrt (α k))⁻¹ • h (α k)) θ₀ x)
          (g (dedNormalizedScore K (α k) hK p lam θ₀ x, h (α k)))}) atTop (𝓝 0) := by
      intro ε hε
      have hexp' := ((tendstoInProb_iff.mp hexp) ε hε).comp hα_top
      refine hexp'.congr fun k ↦ congrArg (P₀ (α k)).real ?_
      ext x; simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, g]; rfl
    have hllr_sub := tendstoInDistribution_of_tendsto_measure_dist_ge hquad_id
      (fun k ↦ (measurable_dedLLR Θ P G Y θ₀ (α k) _ _).aemeasurable) hexp_sub
    have hac : ∀ᶠ k in atTop, Q (α k) ≪ P₀ (α k) := Eventually.of_forall fun k ↦ by
      dsimp only [P₀]
      rw [← safeLaw_base Θ P G Y hAss.theta0_mem (α k)]
      exact safeLaw_absolutelyContinuous hDED hAss (α k) _ _
    have hrn : ∀ᶠ k in atTop,
        (fun x ↦ ((Q (α k)).rnDeriv (P₀ (α k)) x).toReal) =ᵐ[P₀ (α k)]
          fun x ↦ Real.exp (dedLLR Θ P G Y θ₀ (α k)
            (θ₀ + (Real.sqrt (α k))⁻¹ • h (α k)) θ₀ x) :=
      Eventually.of_forall fun k ↦ by
        dsimp only [P₀]
        rw [← safeLaw_base Θ P G Y hAss.theta0_mem (α k)]
        exact safeLaw_rnDeriv_ae_eq_exp_dedLLR hDED hAss (α k) _ _
    exact ⟨ψ, hψ_strict, isMutuallyContiguous_of_eventually_ac_tendstoInDistribution_gaussianReal
      hllr_sub (HasLaw.id (μ := gaussianReal (-(σ_sq : ℝ) / 2) σ_sq)) hac hrn⟩
  refine ⟨isContiguous_of_subseq_isContiguous fun φ hφ ↦ ?_,
    isContiguous_of_subseq_isContiguous fun φ hφ ↦ ?_⟩
  · obtain ⟨ψ, hψ, hmut⟩ := hsub_mut φ hφ
    exact ⟨ψ, hψ, hmut.2⟩
  · obtain ⟨ψ, hψ, hmut⟩ := hsub_mut φ hφ
    exact ⟨ψ, hψ, hmut.1⟩

/-- **Canonical `ProbabilityTheory.HasLAN` Bridge (`ded_hasLAN`)**:
The DED experiment `(safeLaw Θ P G Y θ₀)` satisfies `ProbabilityTheory.HasLAN` at `θ₀` with rate
`Real.sqrt`, central score `dedNormalizedScore`, log-likelihood ratios `dedLLR`, and Fisher
information rate `fisherInfoRate K p lam (γ θ₀) θ₀`. -/
theorem ded_hasLAN {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    ProbabilityTheory.HasLAN atTop (safeLaw Θ P G Y θ₀) θ₀ (fun t : ℕ ↦ Real.sqrt (t : ℝ))
      (fun t ↦ dedNormalizedScore K t hK p lam θ₀)
      (fun t h ↦ dedLLR Θ P G Y θ₀ t (θ₀ + (Real.sqrt t)⁻¹ • h) θ₀)
      (fisherInfoRate K p lam (γ θ₀) θ₀) := by
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  have hr_pos : ∀ᶠ t : ℕ in atTop, 0 < Real.sqrt (t : ℝ) :=
    (eventually_gt_atTop 0).mono fun t ht ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  have hr_top : Tendsto (fun t : ℕ ↦ Real.sqrt (t : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hscore_safe : TendstoInDistribution (fun t ↦ dedNormalizedScore K t hK p lam θ₀) atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun t ↦ safeLaw Θ P G Y θ₀ t θ₀)
      (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)) := by
    have hs := ded_score_tendstoInDistribution hDED hAss
    simp_rw [safeLaw_base Θ P G Y hAss.theta0_mem]
    exact hs
  refine ProbabilityTheory.HasLAN.of_tendstoInDistribution hAss.fisherInfoRate_posDef.posSemidef
    hr_pos hr_top hscore_safe HasLaw.id
    (fun h t ↦ (measurable_dedNormalizedScore K t hK p lam θ₀).aemeasurable)
    (fun h t ↦ (measurable_dedLLR Θ P G Y θ₀ t _ _).aemeasurable)
    (fun h ↦ Eventually.of_forall fun t ↦ safeLaw_absolutelyContinuous hDED hAss t _ _)
    (fun h ↦ Eventually.of_forall fun t ↦ safeLaw_rnDeriv_ae_eq_exp_dedLLR hDED hAss t _ _)
    (fun h ε hε ↦ ?_)
  have hexp := (tendstoInProb_iff.mp
    (prop_lan_expansion hDED hAss ⟨‖h‖, fun _ ↦ le_rfl⟩)) ε hε
  refine hexp.congr fun t ↦ ?_
  rw [safeLaw_base Θ P G Y hAss.theta0_mem t]
  congr 1; ext x; simp

end LANAndContiguity

end Papers.arxiv_2605_23210

end
