module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Qi, "Optimal Depth of Neural
   Networks", arXiv:2506.16862 (v1), https://arxiv.org/abs/2506.16862. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.OptimalStopping.SnellEnvelope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2506_16862.ResNetProcess
public import TauCeti.Probability.Process.StoppedValue

/-!
# Finite-Horizon Optimal Stopping Policy and Negative Expected Utility Drift

This module formalizes Section 4.1 (`\label{prop:structure}` and
`\label{prop:diminishing_returns}`) and Appendix A.2 of Qian Qi, *"Optimal Depth of Neural
Networks"* (`arXiv:2506.16862v1`).

For a fixed pre-trained Residual Network `h_{l+1} = h_l + f_l(h_l)` over an input probability
space `(Ω, P)` taking values in a real normed space `E`, with utility `g : E → ℝ`, per-layer cost
`c : ℝ`, and finite depth horizon `L : ℕ`:

* `deterministicValueFn`: deterministic backward dynamic programming value function `v_l : E → ℝ`
  defined by `v_L(h) = g(h) - c * L` and `v_l(h) = max (g(h) - c * l) (v_{l+1}(h + f_l(h)))`
  for `l < L`, with `deterministicValueFn_def`, `@[simp, grind =] deterministicValueFn_self`,
  `deterministicValueFn_of_ge`, `deterministicValueFn_of_lt`, `le_deterministicValueFn`,
  `measurable_deterministicValueFn`, and integrability along `resnetState`.
* `resnetSnellEnvelope_ae_eq_deterministicValueFn` and `condExp_resnetSnellEnvelope_succ_ae_eq`:
  Markov reduction showing that `U_l =ᵐ[P] v_l ∘ h_l` for `l ≤ L`, and that for `l < L`,
  `P[U_{l+1} | ℱ_l] =ᵐ[P] P[U_{l+1} | σ(h_l)] =ᵐ[P] v_{l+1}(h_l + f_l(h_l))`.
* `optimal_stopping_rule_structure`: structure of the finite-horizon optimal policy, proving
  admissibility and expected-reward optimality of `resnetOptimalStoppingTime`, pointwise and
  `P`-almost-everywhere equivalence of stopping `U_l = Y_l` with `g(h_l) - c * l ≥ P[U_{l+1} | h_l]`
  and the state-only rule `g(h_l) - c * l ≥ v_{l+1}(h_l + f_l(h_l))`, and the minimal hitting-time
  representation `τ^* = min {l ≤ L | U_l = Y_l}` (with versions under Assumptions A1 and A2).
* `expected_utility_drift_le_mul_residual_norm`, `negative_expected_utility_drift`, and
  `negative_expected_utility_drift_of_lipschitzWith`: Lipschitz bound
  `E[g(h_{l+1}) - g(h_l)] ≤ K_g * E[‖f_l(h_l)‖]` and the negative expected utility drift condition
  `E[g(h_{l+1}) - g(h_l)] < c` whenever `E[‖f_l(h_l)‖] ≤ δ` for `l ≥ L₀` and `K_g * δ < c`.
* `exists_finiteHorizonPolicy_witness`: non-degenerate intended-domain witness on
  `EuclideanSpace ℝ (Fin 2)` over the fair-coin probability space on `Bool`.

## Main declarations

* `Papers.arxiv_2506_16862.deterministicValueFn`
* `Papers.arxiv_2506_16862.measurable_deterministicValueFn`
* `Papers.arxiv_2506_16862.integrable_deterministicValueFn`
* `Papers.arxiv_2506_16862.resnetSnellEnvelope_ae_eq_deterministicValueFn`
* `Papers.arxiv_2506_16862.condExp_resnetSnellEnvelope_succ_ae_eq`
* `Papers.arxiv_2506_16862.optimal_stopping_rule_structure`
* `Papers.arxiv_2506_16862.optimal_stopping_rule_structure_of_isBoundedUtility`
* `Papers.arxiv_2506_16862.optimal_stopping_rule_structure_of_hasCompactLipschitzTrajectory`
* `Papers.arxiv_2506_16862.expected_utility_drift_le_mul_residual_norm`
* `Papers.arxiv_2506_16862.negative_expected_utility_drift`
* `Papers.arxiv_2506_16862.negative_expected_utility_drift_of_lipschitzWith`
* `Papers.arxiv_2506_16862.exists_finiteHorizonPolicy_witness`

## Source correspondence

All labels below refer to `neurips_2025.tex`:

* Section 4.1 (`\label{prop:structure}`, `\eqref{eq:optimal_rule}`): `deterministicValueFn`,
  `deterministicValueFn_def`, `deterministicValueFn_self`, `deterministicValueFn_of_ge`,
  `deterministicValueFn_of_lt`, `le_deterministicValueFn`, `measurable_deterministicValueFn`,
  `integrable_deterministicValueFn`, `resnetSnellEnvelope_ae_eq_deterministicValueFn`,
  `condExp_resnetSnellEnvelope_succ_ae_eq`, `resnetSnellEnvelope_eq_rewardProcess_iff`,
  `resnetSnellEnvelope_eq_rewardProcess_ae_iff`, `measurableSet_comap_deterministic_stopping_rule`,
  `optimal_stopping_rule_structure`, `optimal_stopping_rule_structure_of_isBoundedUtility`,
  `optimal_stopping_rule_structure_of_hasCompactLipschitzTrajectory`.
* Section 4.1 & Appendix A.2:
  `abs_utility_step_le_mul_norm_residual`, `expected_utility_drift_le_mul_residual_norm`,
  `negative_expected_utility_drift`, `negative_expected_reward_drift`,
  `expected_utility_drift_le_mul_residual_norm_of_lipschitzWith`,
  `negative_expected_utility_drift_of_lipschitzWith`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2506_16862

/-! ### Deterministic backward dynamic programming value function -/

section DeterministicValueFunction

private noncomputable def deterministicValueAux {E : Type*} [Add E]
    (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L : ℕ) : ℕ → E → ℝ
  | 0 => fun h ↦ g h - c * (L : ℝ)
  | k + 1 =>
    let l := L - (k + 1)
    fun h ↦ max (g h - c * (l : ℝ)) (deterministicValueAux f g c L k (h + f l h))

/-- Deterministic backward dynamic programming value function `v_l : E → ℝ` for horizon `L`,
defined by `v_L(h) = g(h) - c * L` and `v_l(h) = max (g(h) - c * l) (v_{l+1}(h + f_l(h)))` for
`l < L`. -/
@[no_expose]
noncomputable def deterministicValueFn {E : Type*} [Add E]
    (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L l : ℕ) (h : E) : ℝ :=
  if l ≤ L then deterministicValueAux f g c L (L - l) h else g h - c * (l : ℝ)

/-- Backward dynamic programming characterization of `deterministicValueFn`. -/
theorem deterministicValueFn_def {E : Type*} [Add E]
    (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L l : ℕ) (h : E) :
    deterministicValueFn f g c L l h =
      if l ≤ L then
        if l = L then g h - c * (L : ℝ)
        else max (g h - c * (l : ℝ)) (deterministicValueFn f g c L (l + 1) (h + f l h))
      else g h - c * (l : ℝ) := by
  by_cases hl : l ≤ L
  · by_cases heq : l = L
    · subst heq
      simp [deterministicValueFn, deterministicValueAux]
    · have hlt : l < L := lt_of_le_of_ne hl heq
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
      have hl_eq : L - (k + 1) = l := by omega
      have hsucc_sub : L - (l + 1) = k := by omega
      have hlt_le : l + 1 ≤ L := hlt
      simp only [deterministicValueFn, hl, ↓reduceIte, heq, hlt_le, hk, deterministicValueAux,
        hl_eq, hsucc_sub]
  · simp [deterministicValueFn, hl]

/-- At the terminal horizon `L`, `deterministicValueFn f g c L L h` equals `g h - c * L`. -/
@[simp, grind =]
theorem deterministicValueFn_self {E : Type*} [Add E]
    (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L : ℕ) (h : E) :
    deterministicValueFn f g c L L h = g h - c * (L : ℝ) := by
  simp [deterministicValueFn_def]

/-- At or beyond the horizon `L ≤ l`, `deterministicValueFn f g c L l h` equals `g h - c * l`. -/
theorem deterministicValueFn_of_ge {E : Type*} [Add E]
    (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) {L l : ℕ} (hl : L ≤ l) (h : E) :
    deterministicValueFn f g c L l h = g h - c * (l : ℝ) := by
  rw [deterministicValueFn_def]
  rcases eq_or_lt_of_le hl with rfl | hlt
  · simp
  · simp [not_le_of_gt hlt]

/-- One-step backward Bellman recursion for `deterministicValueFn` at any pre-horizon layer
`l < L`. -/
theorem deterministicValueFn_of_lt {E : Type*} [Add E]
    (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) {L l : ℕ} (hl : l < L) (h : E) :
    deterministicValueFn f g c L l h =
      max (g h - c * (l : ℝ)) (deterministicValueFn f g c L (l + 1) (h + f l h)) := by
  rw [deterministicValueFn_def]
  simp [hl.le, hl.ne]

/-- At every layer `l`, `deterministicValueFn f g c L l h` pointwise majorizes `g h - c * l`. -/
theorem le_deterministicValueFn {E : Type*} [Add E]
    (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L l : ℕ) (h : E) :
    g h - c * (l : ℝ) ≤ deterministicValueFn f g c L l h := by
  rcases lt_or_ge l L with hlt | hge
  · rw [deterministicValueFn_of_lt f g c hlt]
    exact le_max_left _ _
  · rw [deterministicValueFn_of_ge f g c hge]

private lemma backward_induction {N : ℕ} {P : ℕ → Prop} (hbase : P N)
    (hstep : ∀ m < N, P (m + 1) → P m) {k : ℕ} (hk : k ≤ N) : P k := by
  suffices ∀ d m, m ≤ N → N - m = d → P m from this (N - k) k hk rfl
  intro d
  induction d with
  | zero =>
    intro m _ hsub
    exact (by omega : m = N) ▸ hbase
  | succ _ ih =>
    intro m _ hsub
    exact hstep m (by omega) (ih (m + 1) (by omega) (by omega))

/-- For measurable residual functions `f` and utility `g`, every slice
`deterministicValueFn f g c L l` is measurable. -/
theorem measurable_deterministicValueFn {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : ℕ → E → E} {g : E → ℝ}
    (hf : ∀ l, Measurable (f l)) (hg : Measurable g) (c : ℝ) (L l : ℕ) :
    Measurable (deterministicValueFn f g c L l) := by
  rcases le_or_gt l L with hl | hl
  · refine backward_induction (P := fun m ↦ Measurable (deterministicValueFn f g c L m))
      ?_ ?_ hl
    · have hfun : deterministicValueFn f g c L L = fun h ↦ g h - c * (L : ℝ) :=
        funext (deterministicValueFn_self f g c L)
      rw [hfun]
      exact hg.sub measurable_const
    · intro m hm ih
      have hfun : deterministicValueFn f g c L m =
          fun h ↦ max (g h - c * (m : ℝ)) (deterministicValueFn f g c L (m + 1) (h + f m h)) :=
        funext (deterministicValueFn_of_lt f g c hm)
      rw [hfun]
      exact (hg.sub measurable_const).max (ih.comp (measurable_id.add (hf m)))
  · have hfun : deterministicValueFn f g c L l = fun h ↦ g h - c * (l : ℝ) :=
      funext (deterministicValueFn_of_ge f g c hl.le)
    rw [hfun]
    exact hg.sub measurable_const

/-- If every reward slice `rewardProcess h₀ f g c k` up to `L` is integrable with respect to `P`,
then `fun x ↦ deterministicValueFn f g c L l (resnetState h₀ f l x)` is integrable for all
`l ≤ L`. -/
theorem integrable_deterministicValueFn {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [NormedAddCommGroup E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) {L l : ℕ} (hl : l ≤ L)
    (hY_int : ∀ k ≤ L, Integrable (rewardProcess h₀ f g c k) P) :
    Integrable (fun x ↦ deterministicValueFn f g c L l (resnetState h₀ f l x)) P := by
  refine backward_induction (P := fun m ↦
    Integrable (fun x ↦ deterministicValueFn f g c L m (resnetState h₀ f m x)) P) ?_ ?_ hl
  · have hfun :
        (fun x ↦ deterministicValueFn f g c L L (resnetState h₀ f L x)) =
          rewardProcess h₀ f g c L := by
      ext x
      rw [deterministicValueFn_self, rewardProcess_apply]
    rw [hfun]
    exact hY_int L le_rfl
  · intro m hm ih
    have hfun :
        (fun x ↦ deterministicValueFn f g c L m (resnetState h₀ f m x)) =
          rewardProcess h₀ f g c m ⊔
            (fun x ↦ deterministicValueFn f g c L (m + 1) (resnetState h₀ f (m + 1) x)) := by
      ext x
      change deterministicValueFn f g c L m (resnetState h₀ f m x) =
        max (rewardProcess h₀ f g c m x)
          (deterministicValueFn f g c L (m + 1) (resnetState h₀ f (m + 1) x))
      rw [deterministicValueFn_of_lt f g c hm, rewardProcess_apply, resnetState_succ]
    rw [hfun]
    exact (hY_int m hm.le).sup ih

/-- Under Assumption A1 (`IsBoundedUtility`), `fun x ↦ deterministicValueFn f g c L l (h_l(x))` is
integrable with respect to `P` for every `l ≤ L`. -/
theorem integrable_deterministicValueFn_of_isBoundedUtility {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (hg_bdd : IsBoundedUtility g gMin gMax) (c : ℝ) {L l : ℕ} (hl : l ≤ L) :
    Integrable (fun x ↦ deterministicValueFn f g c L l (resnetState h₀ f l x)) P :=
  integrable_deterministicValueFn P h₀ f g c hl
    (fun k _ ↦ integrable_rewardProcess_of_isBoundedUtility P hh₀ hf hg hg_bdd c k)

private lemma measurable_indicator_of_isCompact_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} {g : E → ℝ} {Kg : NNReal}
    (hK : IsCompact K) (hlip : LipschitzOnWith Kg g K) :
    Measurable (K.indicator g) := by
  have hK_closed : IsClosed K := hK.isClosed
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hdom : Measurable (K.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.mp hlip.continuousOn).measurable
  have hemb : MeasurableEmbedding (Subtype.val : K → E) :=
    hK_closed.isClosedEmbedding_subtypeVal.measurableEmbedding
  intro s hs
  have himg_eq : Subtype.val '' ((K.domRestrict g) ⁻¹' s) = K ∩ g ⁻¹' s := by
    ext v
    simp only [Set.mem_image, Set.mem_preimage, Set.domRestrict_apply, Set.mem_inter_iff,
      Subtype.exists, exists_prop]
    exact ⟨fun ⟨a, ha, has, hav⟩ ↦ hav ▸ ⟨ha, has⟩, fun ⟨hv, hvs⟩ ↦ ⟨v, hv, hvs, rfl⟩⟩
  have hKs : MeasurableSet (K ∩ g ⁻¹' s) := by
    rw [← himg_eq]
    exact hemb.measurableSet_image.mpr (hdom hs)
  by_cases h0 : (0 : ℝ) ∈ s
  · have hpre : (K.indicator g) ⁻¹' s = Kᶜ ∪ (K ∩ g ⁻¹' s) := by
      ext v
      by_cases hv : v ∈ K
      · simp [hv, Set.indicator_of_mem]
      · simp [hv, Set.indicator_of_notMem, h0]
    rw [hpre]
    exact hK_meas.compl.union hKs
  · have hpre : (K.indicator g) ⁻¹' s = K ∩ g ⁻¹' s := by
      ext v
      by_cases hv : v ∈ K
      · simp [hv, Set.indicator_of_mem]
      · simp [hv, Set.indicator_of_notMem, h0]
    rw [hpre]
    exact hKs

private lemma deterministicValueFn_indicator_eq {Ω E : Type*} [Add E] [TopologicalSpace E]
    [PseudoMetricSpace E] {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (c : ℝ) {L l : ℕ} (hl : l ≤ L) (x : Ω) :
    deterministicValueFn f (K.indicator g) c L l (resnetState h₀ f l x) =
      deterministicValueFn f g c L l (resnetState h₀ f l x) := by
  have htraj := (hasCompactLipschitzTrajectory_iff.mp hA2).2.1
  revert x
  refine backward_induction (P := fun m ↦ ∀ x,
    deterministicValueFn f (K.indicator g) c L m (resnetState h₀ f m x) =
      deterministicValueFn f g c L m (resnetState h₀ f m x)) ?_ ?_ hl
  · intro x
    rw [deterministicValueFn_self, deterministicValueFn_self, Set.indicator_of_mem (htraj L x)]
  · intro m hm ih x
    rw [deterministicValueFn_of_lt f (K.indicator g) c hm, deterministicValueFn_of_lt f g c hm]
    rw [← resnetState_succ h₀ f m x, Set.indicator_of_mem (htraj m x), ih x]

/-- Under Assumption A2 (`HasCompactLipschitzTrajectory`),
`fun x ↦ deterministicValueFn f g c L l (h_l(x))` is integrable with respect to `P` for every
`l ≤ L`. -/
theorem integrable_deterministicValueFn_of_hasCompactLipschitzTrajectory {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (c : ℝ) {L l : ℕ} (hl : l ≤ L) :
    Integrable (fun x ↦ deterministicValueFn f g c L l (resnetState h₀ f l x)) P :=
  integrable_deterministicValueFn P h₀ f g c hl
    (fun k _ ↦ integrable_rewardProcess_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 c k)

end DeterministicValueFunction

/-! ### Markov reduction and structure of the optimal stopping policy -/

section MarkovBellmanAndOptimalPolicy

private lemma condExp_deterministicValueFn_succ {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (hg : Measurable g) (c : ℝ) {L l : ℕ} (hl : l < L)
    (hY_int : ∀ k ≤ L, Integrable (rewardProcess h₀ f g c k) P) :
    P[fun x ↦ deterministicValueFn f g c L (l + 1) (resnetState h₀ f (l + 1) x) |
      resnetFiltration h₀ f hh₀ hf l] =
      (fun x ↦ deterministicValueFn f g c L (l + 1)
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) ∧
    P[fun x ↦ deterministicValueFn f g c L (l + 1) (resnetState h₀ f (l + 1) x) |
      MeasurableSpace.comap (resnetState h₀ f l) inferInstance] =
      (fun x ↦ deterministicValueFn f g c L (l + 1)
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) := by
  let Vsucc : Ω → ℝ := fun x ↦
    deterministicValueFn f g c L (l + 1) (resnetState h₀ f l x + f l (resnetState h₀ f l x))
  have hfun_eq :
      (fun x ↦ deterministicValueFn f g c L (l + 1) (resnetState h₀ f (l + 1) x)) = Vsucc := by
    ext x
    rw [resnetState_succ]
  have hφ : Measurable (fun v : E ↦ deterministicValueFn f g c L (l + 1) (v + f l v)) :=
    (measurable_deterministicValueFn hf hg c L (l + 1)).comp (measurable_id.add (hf l))
  have hcomap_meas :
      StronglyMeasurable[MeasurableSpace.comap (resnetState h₀ f l) inferInstance] Vsucc :=
    (hφ.comp (comap_measurable (resnetState h₀ f l))).stronglyMeasurable
  have hfilt_meas : StronglyMeasurable[resnetFiltration h₀ f hh₀ hf l] Vsucc :=
    hcomap_meas.mono (comap_resnetState_le_resnetFiltration h₀ f hh₀ hf l)
  have hV_int : Integrable Vsucc P := by
    rw [← hfun_eq]
    exact integrable_deterministicValueFn P h₀ f g c hl hY_int
  have hle_comap :
      MeasurableSpace.comap (resnetState h₀ f l) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (measurable_resnetState hh₀ hf l).comap_le
  have hle_filt : resnetFiltration h₀ f hh₀ hf l ≤ ‹MeasurableSpace Ω› :=
    (resnetFiltration h₀ f hh₀ hf).le l
  rw [hfun_eq]
  exact ⟨condExp_of_stronglyMeasurable hle_filt hfilt_meas hV_int,
    condExp_of_stronglyMeasurable hle_comap hcomap_meas hV_int⟩

/-- Almost-everywhere equality between the finite-horizon Snell envelope
`resnetSnellEnvelope h₀ f hh₀ hf g c P L l` and the deterministic value function evaluated along
the ResNet state trajectory `fun x ↦ deterministicValueFn f g c L l (h_l(x))` for all `l ≤ L`. -/
theorem resnetSnellEnvelope_ae_eq_deterministicValueFn {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (hg : Measurable g) (c : ℝ) {L l : ℕ} (hl : l ≤ L)
    (hY_int : ∀ k ≤ L, Integrable (rewardProcess h₀ f g c k) P) :
    resnetSnellEnvelope h₀ f hh₀ hf g c P L l =ᵐ[P]
      fun x ↦ deterministicValueFn f g c L l (resnetState h₀ f l x) := by
  refine backward_induction (P := fun m ↦
    resnetSnellEnvelope h₀ f hh₀ hf g c P L m =ᵐ[P]
      fun x ↦ deterministicValueFn f g c L m (resnetState h₀ f m x)) ?_ ?_ hl
  · refine EventuallyEq.of_eq ?_
    ext x
    rw [resnetSnellEnvelope_self, rewardProcess_apply, deterministicValueFn_self]
  · intro m hm ih
    obtain ⟨hfilt_eq, _⟩ := condExp_deterministicValueFn_succ P h₀ f hh₀ hf g hg c hm hY_int
    have hcond :
        P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (m + 1) |
          resnetFiltration h₀ f hh₀ hf m] =ᵐ[P]
          fun x ↦ deterministicValueFn f g c L (m + 1)
            (resnetState h₀ f m x + f m (resnetState h₀ f m x)) :=
      (condExp_congr_ae ih).trans (EventuallyEq.of_eq hfilt_eq)
    filter_upwards [hcond] with x hx
    rw [resnetSnellEnvelope_of_lt h₀ f hh₀ hf g c P hm x, rewardProcess_apply, hx,
      deterministicValueFn_of_lt f g c hm]

/-- Under Assumption A1 (`IsBoundedUtility`), the Snell envelope coincides `P`-almost everywhere
with `fun x ↦ deterministicValueFn f g c L l (h_l(x))` for all `l ≤ L`. -/
theorem resnetSnellEnvelope_ae_eq_deterministicValueFn_of_isBoundedUtility {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (hg_bdd : IsBoundedUtility g gMin gMax) (c : ℝ) {L l : ℕ} (hl : l ≤ L) :
    resnetSnellEnvelope h₀ f hh₀ hf g c P L l =ᵐ[P]
      fun x ↦ deterministicValueFn f g c L l (resnetState h₀ f l x) :=
  resnetSnellEnvelope_ae_eq_deterministicValueFn P h₀ f hh₀ hf g hg c hl
    (fun k _ ↦ integrable_rewardProcess_of_isBoundedUtility P hh₀ hf hg hg_bdd c k)

private lemma rewardProcess_indicator_eq {Ω E : Type*} [Add E] [TopologicalSpace E]
    [PseudoMetricSpace E] {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (c : ℝ) :
    rewardProcess h₀ f (K.indicator g) c = rewardProcess h₀ f g c := by
  ext m x
  rw [rewardProcess_apply, rewardProcess_apply,
    Set.indicator_of_mem ((hasCompactLipschitzTrajectory_iff.mp hA2).2.1 m x)]

private lemma hasCompactLipschitzTrajectory_snell_setup {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ}
    {K : Set E} {Kg : NNReal} (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (c : ℝ) (L : ℕ) :
    Measurable (K.indicator g) ∧
      (∀ m, resnetSnellEnvelope h₀ f hh₀ hf (K.indicator g) c P L m =
        resnetSnellEnvelope h₀ f hh₀ hf g c P L m) ∧
      (∀ k ≤ L, Integrable (rewardProcess h₀ f (K.indicator g) c k) P) := by
  obtain ⟨hK, _, hlip⟩ := hasCompactLipschitzTrajectory_iff.mp hA2
  have hgK : Measurable (K.indicator g) :=
    measurable_indicator_of_isCompact_lipschitzOnWith hK hlip
  have hrew : rewardProcess h₀ f (K.indicator g) c = rewardProcess h₀ f g c :=
    rewardProcess_indicator_eq hA2 c
  refine ⟨hgK, fun m ↦ ?_, fun k _ ↦ ?_⟩
  · ext x
    rw [resnetSnellEnvelope_def, resnetSnellEnvelope_def, hrew]
  · rw [hrew]
    exact integrable_rewardProcess_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 c k

/-- Under Assumption A2 (`HasCompactLipschitzTrajectory`), the Snell envelope coincides `P`-almost
everywhere with `fun x ↦ deterministicValueFn f g c L l (h_l(x))` for all `l ≤ L`. -/
theorem resnetSnellEnvelope_ae_eq_deterministicValueFn_of_hasCompactLipschitzTrajectory
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (c : ℝ) {L l : ℕ} (hl : l ≤ L) :
    resnetSnellEnvelope h₀ f hh₀ hf g c P L l =ᵐ[P]
      fun x ↦ deterministicValueFn f g c L l (resnetState h₀ f l x) := by
  obtain ⟨hgK, hsnell, hY_int⟩ :=
    hasCompactLipschitzTrajectory_snell_setup P hh₀ hf hA2 c L
  have hae := resnetSnellEnvelope_ae_eq_deterministicValueFn P h₀ f hh₀ hf (K.indicator g) hgK
    c hl hY_int
  rw [hsnell l] at hae
  filter_upwards [hae] with x hx
  exact hx.trans (deterministicValueFn_indicator_eq hA2 c hl x)

/-- Markov conditional expectation identity for the Snell envelope: for any pre-horizon layer
`l < L`, `P[U_{l+1} | ℱ_l]` agrees `P`-almost everywhere with `P[U_{l+1} | σ(h_l)]`, and both
equal `fun x ↦ deterministicValueFn f g c L (l + 1) (h_l(x) + f_l(h_l(x)))` `P`-almost
everywhere. -/
theorem condExp_resnetSnellEnvelope_succ_ae_eq {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (hg : Measurable g) (c : ℝ) {L l : ℕ} (hl : l < L)
    (hY_int : ∀ k ≤ L, Integrable (rewardProcess h₀ f g c k) P) :
    (P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
      resnetFiltration h₀ f hh₀ hf l] =ᵐ[P]
    P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
      MeasurableSpace.comap (resnetState h₀ f l) inferInstance]) ∧
    (P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
      resnetFiltration h₀ f hh₀ hf l] =ᵐ[P]
      fun x ↦ deterministicValueFn f g c L (l + 1)
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) ∧
    (P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
      MeasurableSpace.comap (resnetState h₀ f l) inferInstance] =ᵐ[P]
      fun x ↦ deterministicValueFn f g c L (l + 1)
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) := by
  have hae := resnetSnellEnvelope_ae_eq_deterministicValueFn P h₀ f hh₀ hf g hg c hl hY_int
  obtain ⟨hfilt_eq, hcomap_eq⟩ :=
    condExp_deterministicValueFn_succ P h₀ f hh₀ hf g hg c hl hY_int
  have h1 :
      P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
        resnetFiltration h₀ f hh₀ hf l] =ᵐ[P]
        fun x ↦ deterministicValueFn f g c L (l + 1)
          (resnetState h₀ f l x + f l (resnetState h₀ f l x)) :=
    (condExp_congr_ae hae).trans (EventuallyEq.of_eq hfilt_eq)
  have h2 :
      P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
        MeasurableSpace.comap (resnetState h₀ f l) inferInstance] =ᵐ[P]
        fun x ↦ deterministicValueFn f g c L (l + 1)
          (resnetState h₀ f l x + f l (resnetState h₀ f l x)) :=
    (condExp_congr_ae hae).trans (EventuallyEq.of_eq hcomap_eq)
  exact ⟨h1.trans h2.symm, h1, h2⟩

/-- Under Assumption A1 (`IsBoundedUtility`), `P[U_{l+1} | ℱ_l] =ᵐ[P] P[U_{l+1} | σ(h_l)]` and
both equal `fun x ↦ deterministicValueFn f g c L (l + 1) (h_l(x) + f_l(h_l(x)))` `P`-almost
everywhere for `l < L`. -/
theorem condExp_resnetSnellEnvelope_succ_ae_eq_of_isBoundedUtility {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (hg_bdd : IsBoundedUtility g gMin gMax) (c : ℝ) {L l : ℕ} (hl : l < L) :
    (P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
      resnetFiltration h₀ f hh₀ hf l] =ᵐ[P]
    P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
      MeasurableSpace.comap (resnetState h₀ f l) inferInstance]) ∧
    (P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
      resnetFiltration h₀ f hh₀ hf l] =ᵐ[P]
      fun x ↦ deterministicValueFn f g c L (l + 1)
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) ∧
    (P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
      MeasurableSpace.comap (resnetState h₀ f l) inferInstance] =ᵐ[P]
      fun x ↦ deterministicValueFn f g c L (l + 1)
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) :=
  condExp_resnetSnellEnvelope_succ_ae_eq P h₀ f hh₀ hf g hg c hl
    (fun k _ ↦ integrable_rewardProcess_of_isBoundedUtility P hh₀ hf hg hg_bdd c k)

/-- Under Assumption A2 (`HasCompactLipschitzTrajectory`),
`P[U_{l+1} | ℱ_l] =ᵐ[P] P[U_{l+1} | σ(h_l)]` and both equal
`fun x ↦ deterministicValueFn f g c L (l + 1) (h_l(x) + f_l(h_l(x)))` `P`-almost everywhere for
`l < L`. -/
theorem condExp_resnetSnellEnvelope_succ_ae_eq_of_hasCompactLipschitzTrajectory {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (c : ℝ) {L l : ℕ} (hl : l < L) :
    (P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
      resnetFiltration h₀ f hh₀ hf l] =ᵐ[P]
    P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
      MeasurableSpace.comap (resnetState h₀ f l) inferInstance]) ∧
    (P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
      resnetFiltration h₀ f hh₀ hf l] =ᵐ[P]
      fun x ↦ deterministicValueFn f g c L (l + 1)
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) ∧
    (P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
      MeasurableSpace.comap (resnetState h₀ f l) inferInstance] =ᵐ[P]
      fun x ↦ deterministicValueFn f g c L (l + 1)
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) := by
  obtain ⟨hgK, hsnell, hY_int⟩ :=
    hasCompactLipschitzTrajectory_snell_setup P hh₀ hf hA2 c L
  have hdet :
      (fun x ↦ deterministicValueFn f (K.indicator g) c L (l + 1)
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) =
      (fun x ↦ deterministicValueFn f g c L (l + 1)
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) := by
    ext x
    rw [← resnetState_succ h₀ f l x]
    exact deterministicValueFn_indicator_eq hA2 c hl x
  have hmain := condExp_resnetSnellEnvelope_succ_ae_eq P h₀ f hh₀ hf (K.indicator g) hgK c hl hY_int
  rwa [hsnell (l + 1), hdet] at hmain

/-- Pointwise equivalence at any pre-horizon layer `l < L` between the stopping condition
`U_l(x) = Y_l(x)` and `P[U_{l+1} | ℱ_l](x) ≤ Y_l(x)`. -/
theorem resnetSnellEnvelope_eq_rewardProcess_iff {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (c : ℝ) (P : Measure Ω) {L l : ℕ} (hl : l < L) (x : Ω) :
    resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x ↔
      P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
        resnetFiltration h₀ f hh₀ hf l] x ≤ rewardProcess h₀ f g c l x := by
  rw [resnetSnellEnvelope_of_lt h₀ f hh₀ hf g c P hl x, max_eq_left_iff]

/-- Almost-everywhere Markov characterization of the stopping event `U_l = Y_l` at `l < L` in
terms of `P[U_{l+1} | σ(h_l)]` and the deterministic state-only condition
`v_{l+1}(h_l + f_l(h_l)) ≤ g(h_l) - c * l`. -/
theorem resnetSnellEnvelope_eq_rewardProcess_ae_iff {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (hg : Measurable g) (c : ℝ) {L l : ℕ} (hl : l < L)
    (hY_int : ∀ k ≤ L, Integrable (rewardProcess h₀ f g c k) P) :
    ∀ᵐ x ∂P,
      (resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x ↔
        P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
          MeasurableSpace.comap (resnetState h₀ f l) inferInstance] x ≤
          g (resnetState h₀ f l x) - c * (l : ℝ)) ∧
      (resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x ↔
        deterministicValueFn f g c L (l + 1)
          (resnetState h₀ f l x + f l (resnetState h₀ f l x)) ≤
          g (resnetState h₀ f l x) - c * (l : ℝ)) := by
  obtain ⟨_, hfilt_det, hcomap_det⟩ :=
    condExp_resnetSnellEnvelope_succ_ae_eq P h₀ f hh₀ hf g hg c hl hY_int
  filter_upwards [hfilt_det, hcomap_det] with x hx_filt hx_comap
  rw [resnetSnellEnvelope_eq_rewardProcess_iff h₀ f hh₀ hf g c P hl x, rewardProcess_apply,
    hx_filt, hx_comap]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The deterministic one-step stopping decision set
`{x | v_{l+1}(h_l(x) + f_l(h_l(x))) ≤ g(h_l(x)) - c * l}` is measurable with respect to
`σ(h_l)`, showing that the optimal stopping rule depends only on the current state `h_l`. -/
theorem measurableSet_comap_deterministic_stopping_rule {Ω E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (hg : Measurable g) (c : ℝ) (L l : ℕ) :
    MeasurableSet[MeasurableSpace.comap (resnetState h₀ f l) inferInstance]
      {x : Ω | deterministicValueFn f g c L (l + 1)
        (resnetState h₀ f l x + f l (resnetState h₀ f l x)) ≤
        g (resnetState h₀ f l x) - c * (l : ℝ)} := by
  let : MeasurableSpace Ω := MeasurableSpace.comap (resnetState h₀ f l) inferInstance
  have hlhs :
      Measurable (fun x : Ω ↦ deterministicValueFn f g c L (l + 1)
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) :=
    (measurable_deterministicValueFn hf hg c L (l + 1)).comp
      ((measurable_id.add (hf l)).comp (comap_measurable (resnetState h₀ f l)))
  have hrhs : Measurable (fun x : Ω ↦ g (resnetState h₀ f l x) - c * (l : ℝ)) :=
    (hg.comp (comap_measurable (resnetState h₀ f l))).sub measurable_const
  exact measurableSet_le hlhs hrhs

/-- Structure of the optimal finite-horizon ResNet stopping policy:
(a) `resnetOptimalStoppingTime` is admissible on `[0, L]` and maximizes expected reward;
(b) at every pre-horizon layer `l < L`, stopping `U_l(x) = Y_l(x)` holds pointwise iff
`P[U_{l+1} | ℱ_l](x) ≤ Y_l(x)`, and `P`-almost everywhere iff
`P[U_{l+1} | σ(h_l)](x) ≤ g(h_l(x)) - c * l` iff
`v_{l+1}(h_l(x) + f_l(h_l(x))) ≤ g(h_l(x)) - c * l` (depending only on `h_l(x)`);
(c) `resnetOptimalStoppingTime` equals the earliest hitting time `min {l ≤ L | U_l(x) = Y_l(x)}`.
-/
theorem optimal_stopping_rule_structure {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (hg : Measurable g) (c : ℝ) (L : ℕ)
    (hY_int : ∀ l ≤ L, Integrable (rewardProcess h₀ f g c l) P) :
    ProbabilityTheory.IsAdmissibleStoppingTime (resnetFiltration h₀ f hh₀ hf) 0 L
      (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) ∧
    IsGreatest
      ((fun τ ↦ ∫ x, MeasureTheory.stoppedValue (rewardProcess h₀ f g c) τ x ∂P) ''
        {τ | ProbabilityTheory.IsAdmissibleStoppingTime
          (resnetFiltration h₀ f hh₀ hf) 0 L τ})
      (∫ x, MeasureTheory.stoppedValue (rewardProcess h₀ f g c)
        (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) x ∂P) ∧
    (∀ {l : ℕ}, l < L →
      (∀ x, resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x ↔
        P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
          resnetFiltration h₀ f hh₀ hf l] x ≤ rewardProcess h₀ f g c l x) ∧
      (∀ᵐ x ∂P,
        (resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x ↔
          P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
            MeasurableSpace.comap (resnetState h₀ f l) inferInstance] x ≤
            g (resnetState h₀ f l x) - c * (l : ℝ)) ∧
        (resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x ↔
          deterministicValueFn f g c L (l + 1)
            (resnetState h₀ f l x + f l (resnetState h₀ f l x)) ≤
            g (resnetState h₀ f l x) - c * (l : ℝ)))) ∧
    (∀ x, resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x =
      ((({l ∈ Finset.Icc 0 L |
        resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x}).min'
        ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le L, le_rfl⟩,
          resnetSnellEnvelope_self h₀ f hh₀ hf g c P L x⟩⟩ : ℕ) : WithTop ℕ)) :=
  ⟨isAdmissible_resnetOptimalStoppingTime h₀ f hh₀ hf g hg c P L,
   isGreatest_expectedReward_resnetOptimalStoppingTime P h₀ f hh₀ hf g hg c L hY_int,
   fun hl ↦ ⟨resnetSnellEnvelope_eq_rewardProcess_iff h₀ f hh₀ hf g c P hl,
     resnetSnellEnvelope_eq_rewardProcess_ae_iff P h₀ f hh₀ hf g hg c hl hY_int⟩,
   resnetOptimalStoppingTime_eq_min_eq h₀ f hh₀ hf g c P L⟩

/-- Under Assumption A1 (`IsBoundedUtility`), `optimal_stopping_rule_structure` holds without an
external integrability hypothesis on `rewardProcess`. -/
theorem optimal_stopping_rule_structure_of_isBoundedUtility {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (hg_bdd : IsBoundedUtility g gMin gMax) (c : ℝ) (L : ℕ) :
    ProbabilityTheory.IsAdmissibleStoppingTime (resnetFiltration h₀ f hh₀ hf) 0 L
      (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) ∧
    IsGreatest
      ((fun τ ↦ ∫ x, MeasureTheory.stoppedValue (rewardProcess h₀ f g c) τ x ∂P) ''
        {τ | ProbabilityTheory.IsAdmissibleStoppingTime
          (resnetFiltration h₀ f hh₀ hf) 0 L τ})
      (∫ x, MeasureTheory.stoppedValue (rewardProcess h₀ f g c)
        (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) x ∂P) ∧
    (∀ {l : ℕ}, l < L →
      (∀ x, resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x ↔
        P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
          resnetFiltration h₀ f hh₀ hf l] x ≤ rewardProcess h₀ f g c l x) ∧
      (∀ᵐ x ∂P,
        (resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x ↔
          P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
            MeasurableSpace.comap (resnetState h₀ f l) inferInstance] x ≤
            g (resnetState h₀ f l x) - c * (l : ℝ)) ∧
        (resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x ↔
          deterministicValueFn f g c L (l + 1)
            (resnetState h₀ f l x + f l (resnetState h₀ f l x)) ≤
            g (resnetState h₀ f l x) - c * (l : ℝ)))) ∧
    (∀ x, resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x =
      ((({l ∈ Finset.Icc 0 L |
        resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x}).min'
        ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le L, le_rfl⟩,
          resnetSnellEnvelope_self h₀ f hh₀ hf g c P L x⟩⟩ : ℕ) : WithTop ℕ)) :=
  optimal_stopping_rule_structure P h₀ f hh₀ hf g hg c L
    (fun k _ ↦ integrable_rewardProcess_of_isBoundedUtility P hh₀ hf hg hg_bdd c k)

/-- Under Assumption A2 (`HasCompactLipschitzTrajectory`), `optimal_stopping_rule_structure`
holds without requiring global measurability of `g`. -/
theorem optimal_stopping_rule_structure_of_hasCompactLipschitzTrajectory {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (c : ℝ) (L : ℕ) :
    ProbabilityTheory.IsAdmissibleStoppingTime (resnetFiltration h₀ f hh₀ hf) 0 L
      (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) ∧
    IsGreatest
      ((fun τ ↦ ∫ x, MeasureTheory.stoppedValue (rewardProcess h₀ f g c) τ x ∂P) ''
        {τ | ProbabilityTheory.IsAdmissibleStoppingTime
          (resnetFiltration h₀ f hh₀ hf) 0 L τ})
      (∫ x, MeasureTheory.stoppedValue (rewardProcess h₀ f g c)
        (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) x ∂P) ∧
    (∀ {l : ℕ}, l < L →
      (∀ x, resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x ↔
        P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
          resnetFiltration h₀ f hh₀ hf l] x ≤ rewardProcess h₀ f g c l x) ∧
      (∀ᵐ x ∂P,
        (resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x ↔
          P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
            MeasurableSpace.comap (resnetState h₀ f l) inferInstance] x ≤
            g (resnetState h₀ f l x) - c * (l : ℝ)) ∧
        (resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x ↔
          deterministicValueFn f g c L (l + 1)
            (resnetState h₀ f l x + f l (resnetState h₀ f l x)) ≤
            g (resnetState h₀ f l x) - c * (l : ℝ)))) ∧
    (∀ x, resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x =
      ((({l ∈ Finset.Icc 0 L |
        resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x}).min'
        ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le L, le_rfl⟩,
          resnetSnellEnvelope_self h₀ f hh₀ hf g c P L x⟩⟩ : ℕ) : WithTop ℕ)) := by
  obtain ⟨hgK, hsnell, hY_int⟩ :=
    hasCompactLipschitzTrajectory_snell_setup P hh₀ hf hA2 c L
  have hrew : rewardProcess h₀ f (K.indicator g) c = rewardProcess h₀ f g c :=
    rewardProcess_indicator_eq hA2 c
  obtain ⟨hadm, hgreat, hrule, hmin⟩ :=
    optimal_stopping_rule_structure P h₀ f hh₀ hf (K.indicator g) hgK c L hY_int
  have hopt :
      resnetOptimalStoppingTime h₀ f hh₀ hf (K.indicator g) c P L =
        resnetOptimalStoppingTime h₀ f hh₀ hf g c P L := by
    ext x
    rw [resnetOptimalStoppingTime_def, resnetOptimalStoppingTime_def, hrew]
  rw [hopt] at hadm hgreat
  rw [hrew] at hgreat
  refine ⟨hadm, hgreat, fun {l} hl ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hpt, hae⟩ := hrule hl
    rw [hsnell l, hsnell (l + 1), hrew] at hpt
    refine ⟨hpt, ?_⟩
    filter_upwards [hae] with x hx
    have hdet :
        deterministicValueFn f (K.indicator g) c L (l + 1)
          (resnetState h₀ f l x + f l (resnetState h₀ f l x)) =
        deterministicValueFn f g c L (l + 1)
          (resnetState h₀ f l x + f l (resnetState h₀ f l x)) := by
      rw [← resnetState_succ h₀ f l x]
      exact deterministicValueFn_indicator_eq hA2 c hl x
    have hg_eq :
        (K.indicator g) (resnetState h₀ f l x) = g (resnetState h₀ f l x) :=
      Set.indicator_of_mem ((hasCompactLipschitzTrajectory_iff.mp hA2).2.1 l x) g
    simpa only [hsnell l, hsnell (l + 1), hrew, hdet, hg_eq] using hx
  · simpa only [hopt, hsnell, hrew] using hmin x

end MarkovBellmanAndOptimalPolicy

/-! ### Condition for negative expected utility drift -/

section NegativeExpectedUtilityDrift

/-- Pointwise Lipschitz bound on the one-step utility increment under Assumption A2
(`HasCompactLipschitzTrajectory`): `|g(h_{l+1}(x)) - g(h_l(x))| ≤ K_g * ‖f_l(h_l(x))‖`. -/
theorem abs_utility_step_le_mul_norm_residual {Ω E : Type*} [NormedAddCommGroup E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (l : ℕ) (x : Ω) :
    |g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)| ≤
      (Kg : ℝ) * ‖f l (resnetState h₀ f l x)‖ := by
  obtain ⟨_, htraj, hlip⟩ := hasCompactLipschitzTrajectory_iff.mp hA2
  have hdist := hlip.dist_le_mul (resnetState h₀ f (l + 1) x) (htraj (l + 1) x)
    (resnetState h₀ f l x) (htraj l x)
  rw [Real.dist_eq, dist_eq_norm, resnetState_succ, add_sub_cancel_left] at hdist
  exact hdist

/-- Expected one-step utility drift bound under Assumption A2 (`HasCompactLipschitzTrajectory`):
`∫ x, (g(h_{l+1}(x)) - g(h_l(x))) ∂P ≤ K_g * ∫ x, ‖f_l(h_l(x))‖ ∂P`. -/
theorem expected_utility_drift_le_mul_residual_norm {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (l : ℕ) :
    ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P ≤
      (Kg : ℝ) * ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P := by
  have hint_diff :
      Integrable (fun x ↦ g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) P :=
    (integrable_utility_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 (l + 1)).sub
      (integrable_utility_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 l)
  have hint_rhs :
      Integrable (fun x ↦ (Kg : ℝ) * ‖f l (resnetState h₀ f l x)‖) P :=
    (integrable_norm_residual_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 l).const_mul (Kg : ℝ)
  have hle :
      (fun x ↦ g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ≤
        fun x ↦ (Kg : ℝ) * ‖f l (resnetState h₀ f l x)‖ := fun x ↦
    (le_abs_self _).trans (abs_utility_step_le_mul_norm_residual hA2 l x)
  calc
    ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P
      ≤ ∫ x, (Kg : ℝ) * ‖f l (resnetState h₀ f l x)‖ ∂P :=
        integral_mono hint_diff hint_rhs hle
    _ = (Kg : ℝ) * ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P :=
        integral_const_mul (Kg : ℝ) _

/-- Condition for negative expected utility drift under Assumption A2: if for all layers `l ≥ L₀`,
`∫ x, ‖f_l(h_l(x))‖ ∂P ≤ δ` and `K_g * δ < c`, then for all `l ≥ L₀`,
`∫ x, (g(h_{l+1}(x)) - g(h_l(x))) ∂P < c`. -/
theorem negative_expected_utility_drift {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (L₀ : ℕ) (δ c : ℝ)
    (hres : ∀ l ≥ L₀, ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P ≤ δ)
    (hc : (Kg : ℝ) * δ < c) :
    ∀ l ≥ L₀, ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P < c := by
  intro l hl
  calc
    ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P
      ≤ (Kg : ℝ) * ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P :=
        expected_utility_drift_le_mul_residual_norm P hh₀ hf hA2 l
    _ ≤ (Kg : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (hres l hl) Kg.coe_nonneg
    _ < c := hc

/-- Equivalent net-reward drift form under Assumption A2: for all `l ≥ L₀`, the expected one-step
change in the net stopping reward `Y_{l+1} - Y_l` is strictly negative. -/
theorem negative_expected_reward_drift {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (L₀ : ℕ) (δ c : ℝ)
    (hres : ∀ l ≥ L₀, ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P ≤ δ)
    (hc : (Kg : ℝ) * δ < c) :
    ∀ l ≥ L₀,
      ∫ x, (rewardProcess h₀ f g c (l + 1) x - rewardProcess h₀ f g c l x) ∂P < 0 := by
  intro l hl
  have hfun :
      (fun x ↦ rewardProcess h₀ f g c (l + 1) x - rewardProcess h₀ f g c l x) =
        fun x ↦ (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) - c := by
    ext x
    rw [rewardProcess_apply, rewardProcess_apply]
    push_cast
    ring
  have hint_diff :
      Integrable (fun x ↦ g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) P :=
    (integrable_utility_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 (l + 1)).sub
      (integrable_utility_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 l)
  rw [hfun, integral_sub hint_diff (integrable_const c), integral_const, smul_eq_mul,
    Measure.real, measure_univ, ENNReal.toReal_one, one_mul, sub_lt_zero]
  exact negative_expected_utility_drift P hh₀ hf hA2 L₀ δ c hres hc l hl

/-- Global-Lipschitz one-step expected utility drift bound: if `g` is globally `Kg`-Lipschitz and
`fun x ↦ ‖f_l(h_l(x))‖` is `P`-integrable, then
`∫ x, (g(h_{l+1}(x)) - g(h_l(x))) ∂P ≤ K_g * ∫ x, ‖f_l(h_l(x))‖ ∂P`. -/
theorem expected_utility_drift_le_mul_residual_norm_of_lipschitzWith {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg_lip : LipschitzWith Kg g) (l : ℕ)
    (hint_res : Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖) P) :
    ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P ≤
      (Kg : ℝ) * ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P := by
  have hg_meas : Measurable g := hg_lip.continuous.measurable
  have hdiff_meas :
      Measurable (fun x ↦ g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) :=
    (hg_meas.comp (measurable_resnetState hh₀ hf (l + 1))).sub
      (hg_meas.comp (measurable_resnetState hh₀ hf l))
  have hint_rhs :
      Integrable (fun x ↦ (Kg : ℝ) * ‖f l (resnetState h₀ f l x)‖) P :=
    hint_res.const_mul (Kg : ℝ)
  have hpt : ∀ x, |g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)| ≤
      (Kg : ℝ) * ‖f l (resnetState h₀ f l x)‖ := by
    intro x
    have hdist := hg_lip.dist_le_mul (resnetState h₀ f (l + 1) x) (resnetState h₀ f l x)
    rw [Real.dist_eq, dist_eq_norm, resnetState_succ, add_sub_cancel_left] at hdist
    exact hdist
  have hint_diff :
      Integrable (fun x ↦ g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) P := by
    refine Integrable.mono' hint_rhs hdiff_meas.aestronglyMeasurable (ae_of_all P fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hpt x
  calc
    ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P
      ≤ ∫ x, (Kg : ℝ) * ‖f l (resnetState h₀ f l x)‖ ∂P :=
        integral_mono hint_diff hint_rhs (fun x ↦ (le_abs_self _).trans (hpt x))
    _ = (Kg : ℝ) * ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P :=
        integral_const_mul (Kg : ℝ) _

/-- Global-Lipschitz version of negative expected utility drift: if `g` is globally `Kg`-Lipschitz,
`fun x ↦ ‖f_l(h_l(x))‖` is `P`-integrable with `∫ x, ‖f_l(h_l(x))‖ ∂P ≤ δ` for all `l ≥ L₀`,
and `K_g * δ < c`, then `∫ x, (g(h_{l+1}(x)) - g(h_l(x))) ∂P < c` for all `l ≥ L₀`. -/
theorem negative_expected_utility_drift_of_lipschitzWith {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg_lip : LipschitzWith Kg g)
    (L₀ : ℕ) (δ c : ℝ)
    (hint_res : ∀ l ≥ L₀, Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖) P)
    (hres : ∀ l ≥ L₀, ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P ≤ δ)
    (hc : (Kg : ℝ) * δ < c) :
    ∀ l ≥ L₀, ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P < c := by
  intro l hl
  calc
    ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P
      ≤ (Kg : ℝ) * ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P :=
        expected_utility_drift_le_mul_residual_norm_of_lipschitzWith
          P hh₀ hf hg_lip l (hint_res l hl)
    _ ≤ (Kg : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (hres l hl) Kg.coe_nonneg
    _ < c := hc

end NegativeExpectedUtilityDrift

/-! ### Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def policyWitnessMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure policyWitnessMeasure :=
  ⟨by
    simp only [policyWitnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply_of_mem, Set.mem_univ, smul_eq_mul, mul_one, one_div,
      ENNReal.inv_two_add_inv_two]⟩

private noncomputable def policyWitnessH0 (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then !₂[1, 0] else !₂[0, 0]

private noncomputable def policyWitnessResidual (_ : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  -(1 / 2 : ℝ) • v

private noncomputable def policyWitnessUtility (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min 2 ‖v‖

private lemma policyWitnessState_succ_eq (l : ℕ) (b : Bool) :
    resnetState policyWitnessH0 policyWitnessResidual (l + 1) b =
      (1 / 2 : ℝ) • resnetState policyWitnessH0 policyWitnessResidual l b := by
  rw [resnetState_succ, policyWitnessResidual]
  calc
    resnetState policyWitnessH0 policyWitnessResidual l b +
        -(1 / 2 : ℝ) • resnetState policyWitnessH0 policyWitnessResidual l b
      = (1 : ℝ) • resnetState policyWitnessH0 policyWitnessResidual l b +
          (-(1 / 2 : ℝ)) • resnetState policyWitnessH0 policyWitnessResidual l b := by
        rw [one_smul, neg_smul]
    _ = ((1 : ℝ) + -(1 / 2 : ℝ)) • resnetState policyWitnessH0 policyWitnessResidual l b :=
        (add_smul _ _ _).symm
    _ = (1 / 2 : ℝ) • resnetState policyWitnessH0 policyWitnessResidual l b := by norm_num

private lemma norm_policyWitnessState_le (l : ℕ) (b : Bool) :
    ‖resnetState policyWitnessH0 policyWitnessResidual l b‖ ≤ (1 / 2 : ℝ) ^ l := by
  induction l with
  | zero =>
    cases b <;> simp [policyWitnessH0, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  | succ k ih =>
    rw [policyWitnessState_succ_eq, norm_smul, Real.norm_of_nonneg (by norm_num), pow_succ']
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` over the fair-coin input space `Bool`
satisfying Assumption A2 (`HasCompactLipschitzTrajectory`), the Markov Bellman optimal stopping
policy characterization (`optimal_stopping_rule_structure_of_hasCompactLipschitzTrajectory`), and
negative expected utility drift (`negative_expected_utility_drift`). -/
theorem exists_finiteHorizonPolicy_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (h₀ : Bool → EuclideanSpace ℝ (Fin 2))
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ) (K : Set (EuclideanSpace ℝ (Fin 2))),
      h₀ true ≠ h₀ false ∧
      f 0 (h₀ true) ≠ 0 ∧
      HasCompactLipschitzTrajectory h₀ f g K 1 ∧
      (∀ l < 3, ∀ᵐ x ∂P,
        resnetSnellEnvelope h₀ f hh₀ hf g (1 / 4) P 3 l x = rewardProcess h₀ f g (1 / 4) l x ↔
          deterministicValueFn f g (1 / 4) 3 (l + 1)
            (resnetState h₀ f l x + f l (resnetState h₀ f l x)) ≤
            g (resnetState h₀ f l x) - (1 / 4 : ℝ) * (l : ℝ)) ∧
      (∀ l ≥ 2, ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P <
        (1 / 4 : ℝ)) := by
  have hh₀ : Measurable policyWitnessH0 := Measurable.of_discrete
  have hf : ∀ l, Measurable (policyWitnessResidual l) :=
    fun _ ↦ (continuous_const_smul (-(1 / 2 : ℝ))).measurable
  have hne_h0 : policyWitnessH0 true ≠ policyWitnessH0 false := by
    intro heq
    have h0 : policyWitnessH0 true 0 = policyWitnessH0 false 0 := congrArg (fun v ↦ v 0) heq
    norm_num [policyWitnessH0] at h0
  have hne_f0 : policyWitnessResidual 0 (policyWitnessH0 true) ≠ 0 := by
    intro heq
    have h0 : policyWitnessResidual 0 (policyWitnessH0 true) 0 =
        (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
      congrArg (fun v ↦ v 0) heq
    norm_num [policyWitnessResidual, policyWitnessH0] at h0
  have hA2 : HasCompactLipschitzTrajectory policyWitnessH0 policyWitnessResidual
      policyWitnessUtility (Metric.closedBall 0 1) 1 := by
    refine ⟨isCompact_closedBall 0 1, fun l b ↦ (mem_closedBall_zero_iff).mpr ?_, ?_⟩
    · exact (norm_policyWitnessState_le l b).trans (pow_le_one₀ (by norm_num) (by norm_num))
    · refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
      have hu2 : ‖u‖ ≤ 2 := (mem_closedBall_zero_iff.mp hu).trans (by norm_num)
      have hv2 : ‖v‖ ≤ 2 := (mem_closedBall_zero_iff.mp hv).trans (by norm_num)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, policyWitnessUtility, min_eq_right hu2,
        min_eq_right hv2]
      exact (abs_norm_sub_norm_le u v).trans_eq (dist_eq_norm u v).symm
  obtain ⟨_, _, hrule, _⟩ := optimal_stopping_rule_structure_of_hasCompactLipschitzTrajectory
    policyWitnessMeasure hh₀ hf hA2 (1 / 4) 3
  have hres : ∀ l ≥ 2,
      ∫ x, ‖policyWitnessResidual l (resnetState policyWitnessH0 policyWitnessResidual l x)‖
        ∂policyWitnessMeasure ≤ (1 / 8 : ℝ) := by
    intro l hl
    have hint : Integrable
        (fun x ↦ ‖policyWitnessResidual l (resnetState policyWitnessH0 policyWitnessResidual l x)‖)
        policyWitnessMeasure :=
      integrable_norm_residual_of_hasCompactLipschitzTrajectory
        policyWitnessMeasure hh₀ hf hA2 l
    have hpt : ∀ x,
        ‖policyWitnessResidual l (resnetState policyWitnessH0 policyWitnessResidual l x)‖ ≤
          (1 / 8 : ℝ) := by
      intro x
      rw [policyWitnessResidual, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hpow : (1 / 2 : ℝ) ^ l ≤ (1 / 4 : ℝ) := by
        have hle := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hl
        norm_num at hle ⊢
        exact hle
      nlinarith [norm_policyWitnessState_le l x]
    calc
      ∫ x, ‖policyWitnessResidual l (resnetState policyWitnessH0 policyWitnessResidual l x)‖
          ∂policyWitnessMeasure
        ≤ ∫ _ : Bool, (1 / 8 : ℝ) ∂policyWitnessMeasure :=
            integral_mono hint (integrable_const _) hpt
      _ = (1 / 8 : ℝ) := by
            rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
              one_mul]
  have hdrift := negative_expected_utility_drift policyWitnessMeasure hh₀ hf hA2 2 (1 / 8) (1 / 4)
    hres (by norm_num)
  exact ⟨policyWitnessMeasure, inferInstance, policyWitnessH0, policyWitnessResidual, hh₀, hf,
    policyWitnessUtility, Metric.closedBall 0 1, hne_h0, hne_f0, hA2,
    fun l hl ↦ (hrule hl).2.mono fun _ hx ↦ hx.2, hdrift⟩

end Witnesses

end Papers.arxiv_2506_16862
