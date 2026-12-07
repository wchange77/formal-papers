module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei You, "Epistemic Throughput: Fundamental
   Limits of Attention-Constrained Inference", arXiv:2602.09127 (v1),
   https://arxiv.org/abs/2602.09127v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09127.BenchmarkModel
public import Papers.arxiv_2602_09127.TopScoreAsymptotics

import PaperLib.InformationTheory.Entropy.SourceCoding
import Papers.arxiv_2602_09127.BenchmarkRegion

/-!
# Asymptotic Single-Letter Benchmark Boundary and Non-Vacuity Witness

Large-system single-letter quantile integral limit (`cor:single-letter`, `eq:topB-quantile`,
`eq:Dstar-single-letter`) as $K \to \infty$ with $B = \lfloor \alpha K \rfloor$ and concrete joint
non-vacuity witness for `IsBenchmarkChannel` and `IsExactBudgetPolicy` in `arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.scoreLaw`, `tendsto_topBSum_score_div_nat`,
  `tendsto_benchmarkOptRisk_single_letter`: single-letter score law and asymptotic quantile
  boundary.
- `Papers.arxiv_2602_09127.exists_nontrivial_benchmark_witness`: non-degenerate witness showing
  joint inhabitability of `IsBenchmarkChannel`, `IsExactBudgetPolicy`, positive verification
  information, and tight optimality.

## Source correspondence

- `sections/tight_region.tex`: single-letter limit `\label{cor:single-letter}`, and
  `\label{eq:Dstar-single-letter}`.
- `sections/appendices.tex` (lines 653–682): proof of `\label{cor:single-letter}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide source notes.
-/

public section

namespace Papers.arxiv_2602_09127

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Asymptotic single-letter benchmark boundary -/

section SingleLetterBoundary

open scoped Interval

/-- Single-letter probability distribution $\mu_\eta = \mathrm{Law}(\eta(Z_i))$ of the Bayesian
screening score on any record of a positive-length window. -/
noncomputable def scoreLaw {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩] {K : ℕ}
    (hK : 0 < K) (P : Measure Ω) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩) : Measure ℝ :=
  P.map (fun ω ↦ bayesScore P (T ⟨0, hK⟩) (Z ⟨0, hK⟩) (Z ⟨0, hK⟩ ω))

lemma scoreLaw_def {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩] {K : ℕ}
    (hK : 0 < K) (P : Measure Ω) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩) :
    scoreLaw hK P T Z =
      P.map (fun ω ↦ bayesScore P (T ⟨0, hK⟩) (Z ⟨0, hK⟩) (Z ⟨0, hK⟩ ω)) := by rfl

/-- `scoreLaw` is a probability measure whenever $P$ is a probability measure and $Z_0$ is
measurable. -/
lemma isProbabilityMeasure_scoreLaw {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    {K : ℕ} (hK : 0 < K) (P : Measure Ω) [IsProbabilityMeasure P] {T : Fin K → Ω → Bool}
    {Z : Fin K → Ω → 𝓩} (hZ0 : Measurable (Z ⟨0, hK⟩)) :
    IsProbabilityMeasure (scoreLaw hK P T Z) :=
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_bayesScore P _ _).comp hZ0).aemeasurable).2 inferInstance

/-- Because $\eta(Z_0) \in [0, 1]$ everywhere, the identity function is integrable under
`scoreLaw`. -/
lemma integrable_id_scoreLaw {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩] {K : ℕ}
    (hK : 0 < K) (P : Measure Ω) [IsProbabilityMeasure P] {T : Fin K → Ω → Bool}
    {Z : Fin K → Ω → 𝓩} (hZ0 : Measurable (Z ⟨0, hK⟩)) :
    Integrable id (scoreLaw hK P T Z) := by
  have hη : Measurable fun ω ↦ bayesScore P (T ⟨0, hK⟩) (Z ⟨0, hK⟩) (Z ⟨0, hK⟩ ω) :=
    (measurable_bayesScore P _ _).comp hZ0
  refine (integrable_map_measure aestronglyMeasurable_id hη.aemeasurable).2
    (Integrable.of_bound hη.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Function.comp_def, id_eq]
      rw [Real.norm_of_nonneg (bayesScore_nonneg P _ _ _)]; exact bayesScore_le_one P _ _ _))

private lemma family_topBSum_score_integral_eq_pi {Ω : ℕ → Type*} {𝓩 : Type*}
    [∀ K, MeasurableSpace (Ω K)] [MeasurableSpace 𝓩] {P : ∀ K, Measure (Ω K)}
    {T : ∀ K, Fin K → Ω K → Bool} {Z : ∀ K, Fin K → Ω K → 𝓩}
    (hT : ∀ K i, Measurable (T K i)) (hZ : ∀ K i, Measurable (Z K i))
    (hind : ∀ K, iIndepFun (fun i ω ↦ (T K i ω, Z K i ω)) (P K))
    (hident : ∀ K (i : Fin K),
      IdentDistrib (fun ω ↦ (T K i ω, Z K i ω)) (fun ω ↦ (T 1 0 ω, Z 1 0 ω)) (P K) (P 1))
    (B : ℕ → ℕ) (K : ℕ) :
    (∫ ω, topBSum (B K)
        (fun i : Fin K ↦ bayesScore (P K) (T K i) (Z K i) (Z K i ω)) ∂(P K)) =
      ∫ x : Fin K → ℝ, topBSum (B K) x
        ∂Measure.pi (fun _ : Fin K ↦ scoreLaw Nat.one_pos (P 1) (T 1) (Z 1)) := by
  let η₁ := bayesScore (P 1) (T 1 0) (Z 1 0)
  have hη₁ : Measurable η₁ := measurable_bayesScore (P 1) (T 1 0) (Z 1 0)
  simp_rw [fun i ↦ bayesScore_eq_of_identDistrib (hT K i) (hZ K i) (hT 1 0) (hZ 1 0) (hident K i)]
  refine integral_topBSum_eq_pi (B K) (fun i ↦ hη₁.comp (hZ K i))
    ((hind K).comp (fun _ p ↦ η₁ p.2) fun _ ↦ hη₁.comp measurable_snd) fun i ↦ ?_
  have hZid : (P K).map (Z K i) = (P 1).map (Z 1 0) := ((hident K i).comp measurable_snd).map_eq
  rw [scoreLaw_def, show (⟨0, Nat.one_pos⟩ : Fin 1) = 0 from rfl,
    show (fun ω ↦ η₁ (Z K i ω)) = η₁ ∘ Z K i from rfl,
    show (fun ω ↦ η₁ (Z 1 0 ω)) = η₁ ∘ Z 1 0 from rfl,
    ← Measure.map_map hη₁ (hZ K i), ← Measure.map_map hη₁ (hZ 1 0), hZid]

/-- Asymptotic single-letter quantile integral limit (`cor:single-letter`, `eq:topB-quantile`):
for a family of $K$-record screening windows sharing the marginal score distribution $\mu_\eta$ with
continuous CDF and $B = \lfloor \alpha K \rfloor$ ($\alpha \in (0, 1)$),
$\frac{1}{K} \mathbb{E}[\sum_{\ell=1}^B \eta_{(\ell)}] \to \int_{1-\alpha}^1 Q_\eta(u)\,du$. -/
theorem tendsto_topBSum_score_div_nat {Ω : ℕ → Type*} {𝓩 : Type*}
    [∀ K, MeasurableSpace (Ω K)] [MeasurableSpace 𝓩] {P : ∀ K, Measure (Ω K)}
    [∀ K, IsProbabilityMeasure (P K)] {T : ∀ K, Fin K → Ω K → Bool} {Z : ∀ K, Fin K → Ω K → 𝓩}
    (hT : ∀ K i, Measurable (T K i)) (hZ : ∀ K i, Measurable (Z K i))
    (hind : ∀ K, iIndepFun (fun i ω ↦ (T K i ω, Z K i ω)) (P K))
    (hident : ∀ K (i : Fin K),
      IdentDistrib (fun ω ↦ (T K i ω, Z K i ω)) (fun ω ↦ (T 1 0 ω, Z 1 0 ω)) (P K) (P 1))
    (hcont : Continuous (cdf (scoreLaw Nat.one_pos (P 1) (T 1) (Z 1))))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let μ_η := scoreLaw Nat.one_pos (P 1) (T 1) (Z 1)
    Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ *
        ∫ ω, topBSum ⌊α * (K : ℝ)⌋₊
          (fun i : Fin K ↦ bayesScore (P K) (T K i) (Z K i) (Z K i ω)) ∂(P K))
      atTop (𝓝 (∫ u in (1 - α)..1, μ_η.quantile u)) := by
  intro μ_η
  have _ : IsProbabilityMeasure μ_η := isProbabilityMeasure_scoreLaw Nat.one_pos (P 1) (hZ 1 0)
  have _ : NullSingletonClass μ_η := (continuous_cdf_iff_nullSingletonClass μ_η).1 hcont
  refine (tendsto_integral_pi_topBSum_div_nat
    (integrable_id_scoreLaw Nat.one_pos (P 1) (T := T 1) (hZ 1 0)) hα).congr fun K ↦ ?_
  rw [family_topBSum_score_integral_eq_pi hT hZ hind hident (fun n ↦ ⌊α * (n : ℝ)⌋₊) K]

/-- Asymptotic single-letter benchmark risk boundary (`cor:single-letter`,
`eq:Dstar-single-letter`): under continuous score law $\mu_\eta$ and $B = \lfloor \alpha K \rfloor$
($\alpha \in (0, 1)$),
$\bar{D}^\star(K, \lfloor \alpha K \rfloor) \to \mathrm{H}(\Theta) -
\frac{I_{\mathrm{ver}}^{\mathrm{bm}}}{\alpha} \int_{1-\alpha}^1 Q_\eta(u)\,du$. -/
theorem tendsto_benchmarkOptRisk_single_letter {Ω : ℕ → Type*} {𝓣₀ 𝓩 𝓥 : Type*}
    [∀ K, MeasurableSpace (Ω K)] [Fintype 𝓣₀] [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {P : ∀ K, Measure (Ω K)}
    [∀ K, IsProbabilityMeasure (P K)] {Θ : ∀ K, Fin K → Ω K → 𝓣₀}
    {T : ∀ K, Fin K → Ω K → Bool} {Z : ∀ K, Fin K → Ω K → 𝓩} {V : ∀ K, Fin K → Ω K → 𝓥}
    {v₀ : 𝓥} {p J Iver : ℝ}
    (hch : ∀ K, IsBenchmarkChannel (P K) (Θ K) (T K) (Z K) (V K) v₀ p J Iver)
    (hident_Θ : ∀ K (i : Fin K), IdentDistrib (Θ K i) (Θ 1 0) (P K) (P 1))
    (hident_TZ : ∀ K (i : Fin K),
      IdentDistrib (fun ω ↦ (T K i ω, Z K i ω)) (fun ω ↦ (T 1 0 ω, Z 1 0 ω)) (P K) (P 1))
    (hcont : Continuous (cdf (scoreLaw Nat.one_pos (P 1) (T 1) (Z 1))))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let H₀ := entropyBits (Θ 1 0) (P 1)
    let μ_η := scoreLaw Nat.one_pos (P 1) (T 1) (Z 1)
    Tendsto (fun K : ℕ ↦ benchmarkOptRisk K ⌊α * (K : ℝ)⌋₊ (P K) (Θ K) (T K) (Z K) (V K))
      atTop (𝓝 (H₀ - (Iver / α) * ∫ u in (1 - α)..1, μ_η.quantile u)) := by
  intro H₀ μ_η
  have _ : IsProbabilityMeasure μ_η :=
    isProbabilityMeasure_scoreLaw Nat.one_pos (P 1) ((hch 1).measurable_screen 0)
  have _ : NullSingletonClass μ_η := (continuous_cdf_iff_nullSingletonClass μ_η).1 hcont
  have hint_id := integrable_id_scoreLaw Nat.one_pos (P 1) (T := T 1) ((hch 1).measurable_screen 0)
  have htail_eq : Iver * tailMean μ_η α = (Iver / α) * ∫ u in (1 - α)..1, μ_η.quantile u := by
    rw [tailMean_def, setIntegral_Ici_quantile_eq_intervalIntegral hint_id hα]; ring
  refine (htail_eq ▸ tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (tendsto_integral_pi_topBSum_div_floor hint_id hα))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK1
  let i₀ : Fin K := ⟨0, hK1⟩
  rw [benchmarkOptRisk_eq (hch K).toIsDecoupledClaimChannel i₀,
    show entropyBits (Θ K i₀) (P K) = H₀ by
      dsimp only [H₀]
      rw [entropyBits_def, entropyBits_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        (hident_Θ K i₀).map_eq],
    family_topBSum_score_integral_eq_pi (fun k i ↦ (hch k).measurable_type i)
      (fun k i ↦ (hch k).measurable_screen i) (fun k ↦ (hch k).indep_screen) hident_TZ
      (fun n ↦ ⌊α * (n : ℝ)⌋₊) K]
  change H₀ - Iver * ((⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * _) = H₀ - Iver / (⌊α * (K : ℝ)⌋₊ : ℝ) * _
  rw [div_eq_mul_inv, mul_assoc]

end SingleLetterBoundary

/-! ### 5. Concrete non-vacuity witness for `IsBenchmarkChannel` and `IsExactBudgetPolicy` -/

section BenchmarkNonVacuity

/-- Non-degenerate concrete witness on $K = 2$ i.i.d. records with $B = 1$, prevalence $p = 1/2$,
screening quality $J = 1 > 0$ (perfect screening $Z_i = T_i$), and verification information
$I_{\mathrm{ver}}^{\mathrm{bm}} = 1 > 0$ ($V_i = \mathrm{some}\,\Theta_i$ when $T_i = \mathrm{true}$
and $V_i = \mathrm{none}$ when $T_i = \mathrm{false}$): satisfies `IsBenchmarkChannel`,
`IsExactBudgetPolicy`, `bmVerifInfo = 1 > 0`, and `topBScorePolicy` achieves `benchmarkOptRisk`.
-/
theorem exists_nontrivial_benchmark_witness :
    ∃ (Ω 𝓣₀ 𝓩 𝓥 𝓦 : Type) (_ : MeasurableSpace Ω) (_ : Fintype 𝓣₀) (_ : Nonempty 𝓣₀)
      (_ : MeasurableSpace 𝓣₀) (_ : MeasurableSingletonClass 𝓣₀) (_ : MeasurableSpace 𝓩)
      (_ : MeasurableSpace 𝓥) (_ : MeasurableSpace 𝓦) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Θ : Fin 2 → Ω → 𝓣₀) (T : Fin 2 → Ω → Bool) (Z : Fin 2 → Ω → 𝓩) (V : Fin 2 → Ω → 𝓥)
      (v₀ : 𝓥) (Wpriv : Ω → 𝓦) (S : Ω → Fin 2 → Bool),
      IsBenchmarkChannel P Θ T Z V v₀ (1 / 2) 1 1 ∧
      IsExactBudgetPolicy 1 P Θ T Z V Wpriv S ∧
      0 < bmVerifInfo P (Θ 0) (T 0) (V 0) ∧
      benchmarkVerifiedRisk 1 P Θ T Z V S
        (fun i ↦ bayesPosterior P (Θ i) (benchmarkObs T Z V S)) =
        benchmarkOptRisk 2 1 P Θ T Z V := by
  let μπ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ uniformBoolMeasure)
  let Ω := (Fin 2 → Bool) × (Fin 2 → Bool); let P : Measure Ω := μπ.prod μπ
  have _ : IsProbabilityMeasure P := inferInstance
  let Θ : Fin 2 → Ω → Bool := fun i ω ↦ ω.1 i; let T : Fin 2 → Ω → Bool := fun i ω ↦ ω.2 i
  let V : Fin 2 → Ω → Option Bool := fun i ω ↦ if ω.2 i then some (ω.1 i) else none
  have hΘ : ∀ i, Measurable (Θ i) := fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hT : ∀ i, Measurable (T i) := fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hV : ∀ i, Measurable (V i) := fun i ↦
    (Option.measurable_some.comp (hΘ i)).ite (hT i (measurableSet_singleton true)) measurable_const
  have hm_pair : Measurable (fun ω : Ω ↦ fun i : Fin 2 ↦ (Θ i ω, T i ω)) :=
    measurable_pi_iff.2 fun i ↦ (hΘ i).prodMk (hT i)
  have hind_fst_snd : IndepFun (fun ω : Ω ↦ ω.1) (fun ω : Ω ↦ ω.2) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]; simp [P, Measure.map_fst_prod, Measure.map_snd_prod]
  have hpi_pairs : P.map (fun ω (i : Fin 2) ↦ (Θ i ω, T i ω)) =
      Measure.pi (fun _ : Fin 2 ↦ uniformBoolMeasure.prod uniformBoolMeasure) := by
    refine Measure.ext_of_singleton fun f ↦ ?_
    have hpre : (fun ω : Ω ↦ fun i ↦ (Θ i ω, T i ω)) ⁻¹' ({f} : Set (Fin 2 → Bool × Bool)) =
        ({fun i ↦ (f i).1} : Set (Fin 2 → Bool)) ×ˢ ({fun i ↦ (f i).2} : Set (Fin 2 → Bool)) := by
      ext ⟨w1, w2⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Θ, T]
      exact ⟨fun h ↦ ⟨funext fun i ↦ congrArg Prod.fst (congrFun h i),
          funext fun i ↦ congrArg Prod.snd (congrFun h i)⟩,
        fun ⟨h1, h2⟩ ↦ funext fun i ↦ Prod.ext (congrFun h1 i) (congrFun h2 i)⟩
    rw [Measure.map_apply hm_pair (measurableSet_singleton f), hpre, Measure.prod_prod,
      Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have hind_pairs : iIndepFun (fun i ω ↦ (Θ i ω, T i ω)) P :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ ((hΘ i).prodMk (hT i)).aemeasurable)).2 (by
      rw [hpi_pairs]; congr 1; ext i
      rw [← Function.comp_def (Function.eval i) (fun ω j ↦ (Θ j ω, T j ω)),
        ← Measure.map_map (measurable_pi_apply i) hm_pair, hpi_pairs,
        (measurePreserving_eval _ i).map_eq])
  have hmap_Θ : ∀ i : Fin 2, P.map (Θ i) = uniformBoolMeasure := fun i ↦ by
    rw [show Θ i = Function.eval i ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_fst,
      show P.map Prod.fst = μπ by simp [P, Measure.map_fst_prod],
      (measurePreserving_eval _ i).map_eq]
  have hmap_T : ∀ i : Fin 2, P.map (T i) = uniformBoolMeasure := fun i ↦ by
    rw [show T i = Function.eval i ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_snd,
      show P.map Prod.snd = μπ by simp [P, Measure.map_snd_prod],
      (measurePreserving_eval _ i).map_eq]
  have hP_Ti : ∀ i b, P {ω | T i ω = b} = (2 : ℝ≥0∞)⁻¹ := fun i b ↦ by
    rw [show {ω : Ω | T i ω = b} = T i ⁻¹' {b} from rfl, ← Measure.map_apply (hT i)
      (measurableSet_singleton b), hmap_T i, uniformBoolMeasure_singleton]
  have hcond_map_Θ_true : ∀ i : Fin 2,
      (ProbabilityTheory.cond P {ω | T i ω = true}).map (Θ i) = uniformBoolMeasure := fun i ↦ by
    have hind_ΘT : IndepFun (Θ i) (T i) P :=
      hind_fst_snd.comp (measurable_pi_apply i) (measurable_pi_apply i)
    ext A hA
    rw [Measure.map_apply (hΘ i) hA, show {ω | T i ω = true} = T i ⁻¹' {true} from rfl,
      ProbabilityTheory.cond_apply (hT i (measurableSet_singleton true)),
      show P (T i ⁻¹' {true}) = (2 : ℝ≥0∞)⁻¹ from hP_Ti i true, Set.inter_comm,
      hind_ΘT.measure_inter_preimage_eq_mul A {true} hA (measurableSet_singleton true),
      show P (T i ⁻¹' {true}) = (2 : ℝ≥0∞)⁻¹ from hP_Ti i true, mul_left_comm,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one, ← Measure.map_apply (hΘ i) hA, hmap_Θ i]
  have hcond_ae_V : ∀ i : Fin 2,
      ∀ᵐ ω ∂(ProbabilityTheory.cond P {ω | T i ω = false}), V i ω = none := fun i ↦
    (ProbabilityTheory.ae_cond_of_forall_mem (hT i (measurableSet_singleton false)) (μ := P)
      fun _ h ↦ h).mono fun ω (hF : T i ω = false) ↦ by simp [V, T, hF]
  have hscreen_J : ∀ i : Fin 2, screeningQuality (T i) (T i) P = 1 := fun i ↦ by
    rw [screeningQuality_def, mutualInfoBits_def, mutualInfoRV_def,
      show (fun ω : Ω ↦ (T i ω, T i ω)) = (fun b : Bool ↦ (b, b)) ∘ T i from rfl,
      ← Measure.map_map (by fun_prop) (hT i), hmap_T i, ← diagonalBoolMeasure_def,
      mutualInfo_diagonalBoolMeasure, ENNReal.toReal_ofReal (Real.log_pos (by norm_num)).le,
      div_self (Real.log_pos (by norm_num)).ne']
  have hver_I : ∀ i : Fin 2, verifInfo P (Θ i) (T i) (V i) = 1 := fun i ↦ by
    have hPTi : P {ω | T i ω = true} ≠ 0 := by rw [hP_Ti i true]; simp
    have _ := ProbabilityTheory.cond_isProbabilityMeasure hPTi
    let P₁ := ProbabilityTheory.cond P {ω | T i ω = true}
    have hae : (fun ω ↦ (Θ i ω, V i ω)) =ᵐ[P₁] fun ω ↦ (Θ i ω, some (Θ i ω)) :=
      (ProbabilityTheory.ae_cond_of_forall_mem (hT i (measurableSet_singleton true)) (μ := P)
        fun _ h ↦ h).mono fun ω (hTω : T i ω = true) ↦ by simp [Θ, V, show ω.2 i = true from hTω]
    have hm_ps : Measurable (Prod.map (id : Bool → Bool) (some : Bool → Option Bool)) :=
      measurable_fst.prodMk (Option.measurable_some.comp measurable_snd)
    have hm_getD : Measurable (fun o : Option Bool ↦ o.getD false) :=
      Option.measurable_iff.2 measurable_id
    have hmap₁ : P₁.map (fun ω ↦ (Θ i ω, V i ω)) =
        diagonalBoolMeasure.map (Prod.map id some) := by
      refine (Measure.map_congr hae).trans ?_
      rw [show (fun ω ↦ (Θ i ω, some (Θ i ω))) =
          (Prod.map id some) ∘ ((fun b : Bool ↦ (b, b)) ∘ Θ i) from rfl,
        ← Measure.map_map hm_ps ((by fun_prop : Measurable (fun b : Bool ↦ (b, b))).comp (hΘ i)),
        ← Measure.map_map (by fun_prop) (hΘ i), hcond_map_Θ_true i, ← diagonalBoolMeasure_def]
    have hle1 : mutualInfoRV (Θ i) (V i) P₁ ≤ ENNReal.ofReal (Real.log 2) := by
      have hcomp := mutualInfoRV_comp_le (P := P₁) (hΘ i).aemeasurable (hΘ i).aemeasurable
        measurable_id Option.measurable_some
      have hmap_diag : P₁.map (fun ω ↦ (Θ i ω, Θ i ω)) = diagonalBoolMeasure := by
        rw [show (fun ω : Ω ↦ (Θ i ω, Θ i ω)) = (fun b : Bool ↦ (b, b)) ∘ Θ i from rfl,
          ← Measure.map_map (by fun_prop) (hΘ i), hcond_map_Θ_true i, ← diagonalBoolMeasure_def]
      rw [mutualInfoRV_def, mutualInfoRV_def, hmap_diag, mutualInfo_diagonalBoolMeasure] at hcomp
      refine hcomp.trans_eq' ?_
      rw [mutualInfoRV_def, show (fun ω ↦ ((id ∘ Θ i) ω, (some ∘ Θ i) ω)) =
          Prod.map (id : Bool → Bool) (some : Bool → Option Bool) ∘ fun ω ↦ (Θ i ω, Θ i ω) from rfl,
        ← Measure.map_map hm_ps ((hΘ i).prodMk (hΘ i)), hmap_diag, hmap₁]
    have hle2 : ENNReal.ofReal (Real.log 2) ≤ mutualInfoRV (Θ i) (V i) P₁ := by
      have hcomp := mutualInfoRV_comp_le (P := P₁) (hΘ i).aemeasurable (hV i).aemeasurable
        measurable_id hm_getD
      have hm_pg : Measurable (Prod.map (id : Bool → Bool) (fun o : Option Bool ↦ o.getD false)) :=
        measurable_fst.prodMk (hm_getD.comp measurable_snd)
      rw [mutualInfoRV_def (id ∘ Θ i), show (fun ω ↦ ((id ∘ Θ i) ω,
          ((fun o : Option Bool ↦ o.getD false) ∘ V i) ω)) =
          Prod.map id (fun o : Option Bool ↦ o.getD false) ∘ fun ω ↦ (Θ i ω, V i ω) from rfl,
        ← Measure.map_map hm_pg ((hΘ i).prodMk (hV i)), hmap₁, Measure.map_map hm_pg hm_ps,
        show (Prod.map (id : Bool → Bool) (fun o : Option Bool ↦ o.getD false)) ∘
          Prod.map id some = id by ext ⟨a, b⟩ <;> rfl,
        Measure.map_id, mutualInfo_diagonalBoolMeasure] at hcomp; exact hcomp
    rw [verifInfo_def, mutualInfoBits_def, le_antisymm hle1 hle2,
      ENNReal.toReal_ofReal (Real.log_pos (by norm_num)).le,
      div_self (Real.log_pos (by norm_num)).ne']
  have hch : IsBenchmarkChannel P Θ T T V none (1 / 2) 1 1 :=
    { hp := ⟨by norm_num, by norm_num⟩, measurable_claim := hΘ, measurable_type := hT,
      measurable_screen := hT, measurable_verif := hV,
      indep_claims := hind_pairs.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst),
      ident_claims := fun i j ↦ ⟨(hΘ i).aemeasurable, (hΘ j).aemeasurable, by
        rw [hmap_Θ i, hmap_Θ j]⟩,
      indep_screen := hind_pairs.comp (fun _ x ↦ (x.2, x.2))
        (fun _ ↦ measurable_snd.prodMk measurable_snd),
      ident_screen := fun i j ↦ ⟨((hT i).prodMk (hT i)).aemeasurable,
        ((hT j).prodMk (hT j)).aemeasurable, by
        rw [show (fun ω : Ω ↦ (T i ω, T i ω)) = (fun b : Bool ↦ (b, b)) ∘ T i from rfl,
          show (fun ω : Ω ↦ (T j ω, T j ω)) = (fun b : Bool ↦ (b, b)) ∘ T j from rfl,
          ← Measure.map_map (by fun_prop) (hT i), ← Measure.map_map (by fun_prop) (hT j),
          hmap_T i, hmap_T j]⟩,
      prob_type_true := fun i ↦ by
        rw [measureReal_def, hP_Ti i true, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
      screen_quality := hscreen_J,
      claims_indep_screen := hind_fst_snd.comp measurable_id
        (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).prodMk (measurable_pi_apply i)),
      indep_full_records := hind_pairs.comp
        (fun _ x ↦ (x.1, x.2, x.2, if x.2 then some x.1 else none))
        (fun _ ↦ measurable_fst.prodMk (measurable_snd.prodMk (measurable_snd.prodMk
          ((Option.measurable_some.comp measurable_fst).ite
            (measurable_snd (measurableSet_singleton true)) measurable_const)))),
      record_verif_channel := fun i ↦ ⟨isVerificationChannel_iff.2 ⟨hV i, fun θ t ↦
          (indepFun_const_right (V i) t).congr EventuallyEq.rfl
            ((ProbabilityTheory.ae_cond_of_forall_mem
              ((hΘ i (measurableSet_singleton θ)).inter (hT i (measurableSet_singleton t)))
              (μ := P) fun _ h ↦ h.2).mono fun _ h ↦ h.symm),
          (indepFun_const_left (none : Option Bool) (Θ i)).congr
            ((hcond_ae_V i).mono fun _ h ↦ h.symm) EventuallyEq.rfl⟩, hver_I i⟩,
      side_channel := hcond_ae_V }
  refine ⟨Ω, Bool, Bool, Option Bool, Unit, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, P, inferInstance, Θ,
    T, T, V, none, (fun _ ↦ ()), topBScorePolicy 1 P T T, hch,
    isExactBudgetPolicy_topBScorePolicy (by omega) P Θ T T V, ?_, ?_⟩
  · rw [hch.bmVerifInfo_eq 0]; norm_num
  · exact (tight_region_achievable le_rfl (by omega) hch).2

end BenchmarkNonVacuity

end Papers.arxiv_2602_09127
