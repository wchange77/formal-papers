module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Díaz-Infante Velasco, Yofre H.
   García Gómez, Jesús Adolfo Minjárez-Sosa, "Recursive Filtering and Stochastic Control under
   Finite Partition-Based Observations", arXiv:2608.13825 (v1), https://arxiv.org/abs/2608.13825.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import PaperLib.Probability.Coupling.PseudoMinorization
public import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import Papers.arxiv_2608_13825.InformationState
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Finite-Dimensional Classwise Projections and Projected Filter Consistency

This module formalizes the class-dependent finite-dimensional approximation of the partition-based
information-state filter and controlled Markov transition kernel under standard Lean axioms:
normalized total-variation distance with supremum, span, and $L^1$ Radon–Nikodym representations;
Bayes normalization total-variation stability bounds; reachable beliefs, forward-closed families,
approximate information spaces, and histogram / mixed atomic–histogram families over connected or
disconnected observable classes; measurable probability-preserving classwise projection schemes and
reachable-set consistency; and consistency of the projected filter and projected transition kernel.

## Main declarations

* `Papers.arxiv_2608_13825.tvProbDist`, `Papers.arxiv_2608_13825.normFiniteMeasure`,
  `Papers.arxiv_2608_13825.tvProbDist_normFiniteMeasure_le`,
  `Papers.arxiv_2608_13825.ExactReachableBeliefs`, `Papers.arxiv_2608_13825.ApproxInfoSpace`.
* `Papers.arxiv_2608_13825.ClassHistogramPartition`, `Papers.arxiv_2608_13825.histogramFamily`,
  `Papers.arxiv_2608_13825.mixedHistogramFamily`, `Papers.arxiv_2608_13825.histProjection`,
  `Papers.arxiv_2608_13825.mixedHistProjection`, `Papers.arxiv_2608_13825.classProjError`,
  `Papers.arxiv_2608_13825.ClassProjectionScheme`, `Papers.arxiv_2608_13825.globalProjError`,
  `Papers.arxiv_2608_13825.ReachableProjectionConsistency`.
* `Papers.arxiv_2608_13825.approxFilterUpdate`, `Papers.arxiv_2608_13825.approxInfoUpdate`,
  `Papers.arxiv_2608_13825.approxInfoKernel`, `Papers.arxiv_2608_13825.reachableFilterError`,
  `Papers.arxiv_2608_13825.LipBoundedInfoFn`,
  `Papers.arxiv_2608_13825.sSup_abs_integral_approxInfoKernel_sub_le`.

## Source correspondence & errata
* Section 7.1–7.4, Remark 12 & Appendix D (`arXiv:2608.13825v1`). Source discrepancies: None.
-/

@[expose] public section
namespace Papers.arxiv_2608_13825
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

private theorem finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]
private theorem sSup_image_nonneg {α : Type*} {S : Set α} {f : α → ℝ}
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hbdd : BddAbove (f '' S)) : 0 ≤ sSup (f '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [image_empty, Real.sSup_empty]
  · exact (hf0 x hx).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
private theorem sSup_image_le {α : Type*} {S : Set α} {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ S, f x ≤ c) : sSup (f '' S) ≤ c := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [image_empty, Real.sSup_empty]; exact hc
  · refine csSup_le (hne.image f) ?_; rintro _ ⟨x, hx, rfl⟩; exact hf x hx

/-! ### Total-variation distance on $\mathcal{P}(\mathcal{X})$ and $L^1$ density equivalence -/
section TotalVariation
variable {𝒳 : Type*} [MeasurableSpace 𝒳] (μ ν ρ : ProbabilityMeasure 𝒳)
/-- Normalized total-variation distance $d_{\mathrm{TV}}(\mu, \nu) \in [0, 1]$. -/
noncomputable def tvProbDist : ℝ := ProbabilityTheory.probTvDist (μ : Measure 𝒳) (ν : Measure 𝒳)
theorem tvProbDist_def :
    tvProbDist μ ν = ProbabilityTheory.probTvDist (μ : Measure 𝒳) (ν : Measure 𝒳) := rfl
@[simp, grind =] theorem tvProbDist_self : tvProbDist μ μ = 0 :=
  ProbabilityTheory.probTvDist_self (μ : Measure 𝒳)
theorem tvProbDist_comm : tvProbDist μ ν = tvProbDist ν μ :=
  ProbabilityTheory.probTvDist_comm (μ : Measure 𝒳) (ν : Measure 𝒳)
theorem tvProbDist_nonneg : 0 ≤ tvProbDist μ ν :=
  ProbabilityTheory.probTvDist_nonneg (μ : Measure 𝒳) (ν : Measure 𝒳)
theorem tvProbDist_le_one : tvProbDist μ ν ≤ 1 :=
  ProbabilityTheory.probTvDist_le_one (μ : Measure 𝒳) (ν : Measure 𝒳)
theorem tvProbDist_triangle : tvProbDist μ ρ ≤ tvProbDist μ ν + tvProbDist ν ρ :=
  ProbabilityTheory.probTvDist_triangle (μ : Measure 𝒳) (ν : Measure 𝒳) (ρ : Measure 𝒳)
theorem abs_measureReal_sub_le_tvProbDist {C : Set 𝒳} (hC : MeasurableSet C) :
    |(μ : Measure 𝒳).real C - (ν : Measure 𝒳).real C| ≤ tvProbDist μ ν :=
  ProbabilityTheory.abs_measureReal_sub_le_probTvDist (μ : Measure 𝒳) (ν : Measure 𝒳) hC
/-- Event-supremum identity $d_{\mathrm{TV}}(\mu, \nu) = \sup_C |\mu(C) - \nu(C)|$. -/
theorem tvProbDist_eq_iSup_abs_sub : tvProbDist μ ν =
    ⨆ (C : Set 𝒳) (_ : MeasurableSet C), |(μ : Measure 𝒳).real C - (ν : Measure 𝒳).real C| :=
  ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub (μ : Measure 𝒳) (ν : Measure 𝒳)
/-- Bounded integral bound $|\int f\,d\mu - \int f\,d\nu| \le 2 B\,d_{\mathrm{TV}}(\mu, \nu)$. -/
theorem abs_integral_sub_le_two_mul_tvProbDist {f : 𝒳 → ℝ} (hf : Measurable f) {B : ℝ}
    (hB_le : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂(μ : Measure 𝒳) - ∫ x, f x ∂(ν : Measure 𝒳)| ≤ 2 * B * tvProbDist μ ν := by
  by_cases h𝒳 : Nonempty 𝒳
  · exact ProbabilityTheory.abs_integral_sub_integral_le_two_mul_probTvDist (μ : Measure 𝒳)
      (ν : Measure 𝒳) hf ((abs_nonneg (f h𝒳.some)).trans (hB_le h𝒳.some))
      (ae_of_all _ hB_le) (ae_of_all _ hB_le)
  · have := not_nonempty_iff.mp h𝒳; simp [tvProbDist, Subsingleton.elim (μ : Measure 𝒳) ν]
/-- Span integral bound $|\int f\,d\mu - \int f\,d\nu| \le (M - m)\,d_{\mathrm{TV}}(\mu, \nu)$
when $m \le f \le M$. -/
theorem abs_integral_sub_le_span_mul_tvProbDist {f : 𝒳 → ℝ} (hf : Measurable f) {m M : ℝ}
    (hfm : ∀ x, m ≤ f x ∧ f x ≤ M) :
    |∫ x, f x ∂(μ : Measure 𝒳) - ∫ x, f x ∂(ν : Measure 𝒳)| ≤ (M - m) * tvProbDist μ ν := by
  let c : ℝ := (m + M) / 2
  have hg_le : ∀ x, |f x - c| ≤ (M - m) / 2 := fun x ↦
    abs_le.mpr ⟨by dsimp [c]; linarith [(hfm x).1], by dsimp [c]; linarith [(hfm x).2]⟩
  have hf_int : ∀ η : ProbabilityMeasure 𝒳, Integrable f (η : Measure 𝒳) := fun _ ↦
    Integrable.of_bound hf.aestronglyMeasurable (max |m| |M|) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_le.mpr
        ⟨by linarith [(hfm x).1, neg_abs_le m, le_max_left |m| |M|],
          by linarith [(hfm x).2, le_abs_self M, le_max_right |m| |M|]⟩)
  have hshift : ∫ x, f x ∂(μ : Measure 𝒳) - ∫ x, f x ∂(ν : Measure 𝒳) =
      ∫ x, (f x - c) ∂(μ : Measure 𝒳) - ∫ x, (f x - c) ∂(ν : Measure 𝒳) := by
    rw [integral_sub (hf_int μ) (integrable_const c),
      integral_sub (hf_int ν) (integrable_const c)]; simp [integral_const]
  rw [hshift]; exact (abs_integral_sub_le_two_mul_tvProbDist μ ν (hf.sub measurable_const)
    hg_le).trans_eq (by ring)
/-- Radon–Nikodym $L^1$ density representation $d_{\mathrm{TV}}(\mu, \nu) =
\frac{1}{2} \int |d\mu/d\lambda_j - d\nu/d\lambda_j|\,d\lambda_j$ when $\mu, \nu \ll \lambda_j$. -/
theorem tvProbDist_eq_half_L1_rnDeriv (lam_j : Measure 𝒳) [SigmaFinite lam_j]
    (hμ : (μ : Measure 𝒳) ≪ lam_j) (hν : (ν : Measure 𝒳) ≪ lam_j) :
    tvProbDist μ ν = (1 / 2 : ℝ) * ∫ x, |((μ : Measure 𝒳).rnDeriv lam_j x).toReal -
      ((ν : Measure 𝒳).rnDeriv lam_j x).toReal| ∂lam_j := by
  have hwd : ∀ (η : ProbabilityMeasure 𝒳), (η : Measure 𝒳) ≪ lam_j →
      lam_j.withDensity (fun x ↦ ENNReal.ofReal (((η : Measure 𝒳).rnDeriv lam_j x).toReal)) =
        (η : Measure 𝒳) := fun η hη ↦
    (withDensity_congr_ae ((Measure.rnDeriv_lt_top (η : Measure 𝒳) lam_j).mono fun _ hx ↦
      ENNReal.ofReal_toReal hx.ne)).trans (Measure.withDensity_rnDeriv_eq _ _ hη)
  have h := ProbabilityTheory.probTvDist_withDensity_eq_half_integral_abs_sub lam_j
    (Measure.measurable_rnDeriv _ _).ennreal_toReal (Measure.measurable_rnDeriv _ _).ennreal_toReal
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    Measure.integrable_toReal_rnDeriv Measure.integrable_toReal_rnDeriv
    (by simpa [Measure.real] using Measure.integral_toReal_rnDeriv hμ)
    (by simpa [Measure.real] using Measure.integral_toReal_rnDeriv hν)
  rwa [hwd μ hμ, hwd ν hν, ← tvProbDist_def] at h
end TotalVariation

/-! ### Bayes normalization total-variation stability -/

section BayesNormalization
variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private theorem isFiniteMeasure_smul_of_ne_top {c : ℝ≥0∞} (hc : c ≠ ∞) (ζ : Measure 𝒳)
    [IsFiniteMeasure ζ] : IsFiniteMeasure (c • ζ) :=
  ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top ζ _)⟩

private theorem probTvDist_smul_same_eq (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞)
    (ζ : Measure 𝒳) [IsFiniteMeasure ζ] : ProbabilityTheory.probTvDist (a • ζ) (b • ζ) =
      (1 / 2 : ℝ) * |a.toReal - b.toReal| * ζ.real Set.univ := by
  have hle : ∀ {u v : ℝ≥0∞}, u ≤ v → v ≠ ∞ → ProbabilityTheory.probTvDist (u • ζ) (v • ζ) =
      (1 / 2 : ℝ) * (v.toReal - u.toReal) * ζ.real Set.univ := fun {u v} huv hv ↦ by
    have := isFiniteMeasure_smul_of_ne_top hv ζ
    have hm : u • ζ ≤ v • ζ := fun _ ↦ by simp only [smul_apply, smul_eq_mul]; gcongr
    rw [ProbabilityTheory.probTvDist_def, MeasureTheory.tvDist_of_le hm]
    simp [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul]; ring
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hb h)), hle h hb]
  · rw [ProbabilityTheory.probTvDist_comm,
      abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono ha h)), hle h ha]

variable (ξ ζ : Measure 𝒳) [IsFiniteMeasure ξ] [IsFiniteMeasure ζ]

/-- Normalized probability measure $\xi / \xi(\mathcal{X})$ when $\xi(\mathcal{X}) \neq 0$. -/
noncomputable def normFiniteMeasure (hξ : ξ Set.univ ≠ 0) : ProbabilityMeasure 𝒳 :=
  ⟨(ξ Set.univ)⁻¹ • ξ,
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hξ (measure_ne_top ξ Set.univ)]⟩⟩
@[simp] theorem normFiniteMeasure_toMeasure (hξ : ξ Set.univ ≠ 0) :
    (normFiniteMeasure ξ hξ : Measure 𝒳) = (ξ Set.univ)⁻¹ • ξ := rfl
theorem normFiniteMeasure_apply (hξ : ξ Set.univ ≠ 0) (C : Set 𝒳) :
    (normFiniteMeasure ξ hξ : Measure 𝒳) C = ξ C / ξ Set.univ := by
  rw [normFiniteMeasure_toMeasure, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem tvProbDist_normFiniteMeasure_le_add_half (hξ : ξ Set.univ ≠ 0)
    (hζ : ζ Set.univ ≠ 0) : tvProbDist (normFiniteMeasure ξ hξ) (normFiniteMeasure ζ hζ) ≤
      (1 / ξ.real Set.univ) * ProbabilityTheory.probTvDist ξ ζ +
        (1 / 2 : ℝ) * |1 / ξ.real Set.univ - 1 / ζ.real Set.univ| * ζ.real Set.univ := by
  have hξ_inv : (ξ Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hξ
  have hζ_inv : (ζ Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hζ
  have := isFiniteMeasure_smul_of_ne_top hξ_inv ζ
  have htri := ProbabilityTheory.probTvDist_triangle
    ((ξ Set.univ)⁻¹ • ξ) ((ξ Set.univ)⁻¹ • ζ) ((ζ Set.univ)⁻¹ • ζ)
  have h1 : ProbabilityTheory.probTvDist ((ξ Set.univ)⁻¹ • ξ) ((ξ Set.univ)⁻¹ • ζ) =
      (1 / ξ.real Set.univ) * ProbabilityTheory.probTvDist ξ ζ := by
    rw [ProbabilityTheory.probTvDist_def, ProbabilityTheory.tvDist_smul hξ_inv ξ ζ,
      ProbabilityTheory.probTvDist_def, ENNReal.toReal_inv, Measure.real]; ring
  have h2 : ProbabilityTheory.probTvDist ((ξ Set.univ)⁻¹ • ζ) ((ζ Set.univ)⁻¹ • ζ) =
      (1 / 2 : ℝ) * |1 / ξ.real Set.univ - 1 / ζ.real Set.univ| * ζ.real Set.univ := by
    simpa [ENNReal.toReal_inv, Measure.real, one_div] using
      probTvDist_smul_same_eq (ξ Set.univ)⁻¹ (ζ Set.univ)⁻¹ hξ_inv hζ_inv ζ
  rw [tvProbDist_def, normFiniteMeasure_toMeasure, normFiniteMeasure_toMeasure]; linarith

/-- Intermediate Bayes normalization decomposition for $d_{\mathrm{TV}}(\xi/\xi(\mathcal{X}),
\zeta/\zeta(\mathcal{X}))$. -/
theorem tvProbDist_normFiniteMeasure_le_add (hξ : ξ Set.univ ≠ 0) (hζ : ζ Set.univ ≠ 0) :
    tvProbDist (normFiniteMeasure ξ hξ) (normFiniteMeasure ζ hζ) ≤
      (1 / ξ.real Set.univ) * ProbabilityTheory.probTvDist ξ ζ +
        |1 / ξ.real Set.univ - 1 / ζ.real Set.univ| * ζ.real Set.univ := by
  linarith [tvProbDist_normFiniteMeasure_le_add_half ξ ζ hξ hζ,
    mul_nonneg (abs_nonneg (1 / ξ.real Set.univ - 1 / ζ.real Set.univ))
      (@measureReal_nonneg _ _ ζ Set.univ)]

/-- Uniform Bayes normalization bound $d_{\mathrm{TV}}(\xi/\xi(\mathcal{X}),
\zeta/\zeta(\mathcal{X})) \le \frac{2}{\underline{p}} d_{\mathrm{TV}}(\xi, \zeta)$ under
$\xi(\mathcal{X}), \zeta(\mathcal{X}) \ge \underline{p} > 0$. -/
theorem tvProbDist_normFiniteMeasure_le (hξ : ξ Set.univ ≠ 0) (hζ : ζ Set.univ ≠ 0)
    {p_low : ℝ} (hp : 0 < p_low) (hξ_low : p_low ≤ ξ.real Set.univ)
    (hζ_low : p_low ≤ ζ.real Set.univ) :
    tvProbDist (normFiniteMeasure ξ hξ) (normFiniteMeasure ζ hζ) ≤
      (2 / p_low) * ProbabilityTheory.probTvDist ξ ζ := by
  have hξ_pos : 0 < ξ.real Set.univ := hp.trans_le hξ_low
  have hζ_pos : 0 < ζ.real Set.univ := hp.trans_le hζ_low
  have hhalf := tvProbDist_normFiniteMeasure_le_add_half ξ ζ hξ hζ
  have h1 : (1 / ξ.real Set.univ) * ProbabilityTheory.probTvDist ξ ζ ≤
      (1 / p_low) * ProbabilityTheory.probTvDist ξ ζ :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hp hξ_low)
      (ProbabilityTheory.probTvDist_nonneg ξ ζ)
  have hinv_eq : |1 / ξ.real Set.univ - 1 / ζ.real Set.univ| * ζ.real Set.univ =
      (1 / ξ.real Set.univ) * |ξ.real Set.univ - ζ.real Set.univ| := by
    rw [show 1 / ξ.real Set.univ - 1 / ζ.real Set.univ =
        (ζ.real Set.univ - ξ.real Set.univ) / (ξ.real Set.univ * ζ.real Set.univ) by
      field_simp [hξ_pos.ne', hζ_pos.ne'], abs_div, abs_of_pos (mul_pos hξ_pos hζ_pos),
      abs_sub_comm]; field_simp [hξ_pos.ne', hζ_pos.ne']
  have huniv_le : |ξ.real Set.univ - ζ.real Set.univ| ≤ 2 * ProbabilityTheory.probTvDist ξ ζ := by
    have h := abs_measureReal_sub_le_tvDist (μ := ξ) (ν := ζ) MeasurableSet.univ
    rw [ProbabilityTheory.probTvDist_def]; linarith
  have h2 : (1 / 2 : ℝ) * |1 / ξ.real Set.univ - 1 / ζ.real Set.univ| * ζ.real Set.univ ≤
      (1 / p_low) * ProbabilityTheory.probTvDist ξ ζ := by
    rw [mul_assoc, hinv_eq]; exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left huniv_le (one_div_nonneg.mpr hξ_pos.le)) (by norm_num)).trans
      (by ring_nf; simpa [one_div, mul_comm] using h1)
  linarith [show (1 / p_low) * ProbabilityTheory.probTvDist ξ ζ +
    (1 / p_low) * ProbabilityTheory.probTvDist ξ ζ =
    (2 / p_low) * ProbabilityTheory.probTvDist ξ ζ by ring]
end BayesNormalization

/-! ### Class-dependent approximation families and reachable belief sets -/

section ApproximationFamilies
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  (Part : ObservablePartition 𝒳 m r)

section Reachable
variable (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)

/-- Inductive reachability relation generating exact class-$j$ conditional beliefs from `init`. -/
inductive ExactReachableRel (init : ∀ _ : NonemptyObsClass Part, Set (ProbabilityMeasure 𝒳)) :
    NonemptyObsClass Part → ProbabilityMeasure 𝒳 → Prop
  /-- Initial class-$j$ beliefs belong to the reachable relation. -/
  | base {j : NonemptyObsClass Part} {μ : ProbabilityMeasure 𝒳} (hμ : μ ∈ init j) :
      ExactReachableRel init j μ
  /-- Positive-probability Bayesian filter updates preserve reachability. -/
  | step {j k : NonemptyObsClass Part} {μ : ProbabilityMeasure 𝒳} (u : 𝒰)
      (hreach : ExactReachableRel init j μ) (hpos : 0 < classProb Part Q μ u k.1) :
      ExactReachableRel init k (filterUpdate Part Q Z k.1 k.2 μ u)

/-- Inductively generated family $\mathcal{R}_j \subseteq \mathcal{P}_j$ of exact class-$j$
conditional beliefs reachable from `init` under positive-probability observation branches. -/
def ExactReachableBeliefs (init : ∀ _ : NonemptyObsClass Part, Set (ProbabilityMeasure 𝒳)) :
    NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳) :=
  fun j ↦ {μ | ExactReachableRel Part Q Z init j μ}
theorem subset_exactReachableBeliefs
    (init : ∀ _ : NonemptyObsClass Part, Set (ProbabilityMeasure 𝒳)) (j : NonemptyObsClass Part) :
    init j ⊆ ExactReachableBeliefs Part Q Z init j := fun _ ↦ ExactReachableRel.base
theorem filterUpdate_mem_exactReachableBeliefs
    {init : ∀ _ : NonemptyObsClass Part, Set (ProbabilityMeasure 𝒳)} {j : NonemptyObsClass Part}
    {μ : ProbabilityMeasure 𝒳} (hμ : μ ∈ ExactReachableBeliefs Part Q Z init j) (u : 𝒰)
    (k : NonemptyObsClass Part) (hpos : 0 < classProb Part Q μ u k.1) :
    filterUpdate Part Q Z k.1 k.2 μ u ∈ ExactReachableBeliefs Part Q Z init k :=
  ExactReachableRel.step u hμ hpos

/-- Predicate asserting that $\mathcal{R}_j \subseteq \mathcal{P}_j$ is supported on each $O_j$ and
closed under positive-probability updates $\Phi_k(\mu, u)$. -/
def IsForwardClosedBeliefFamily (R : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)) : Prop :=
  (∀ j, R j ⊆ ClassSupportedProb Part j.1) ∧ ∀ j μ, μ ∈ R j →
    ∀ u (k : NonemptyObsClass Part), 0 < classProb Part Q μ u k.1 →
      filterUpdate Part Q Z k.1 k.2 μ u ∈ R k
theorem exactReachableBeliefs_subset_classSupportedProb
    {init : ∀ _ : NonemptyObsClass Part, Set (ProbabilityMeasure 𝒳)}
    (hinit : ∀ j, init j ⊆ ClassSupportedProb Part j.1) (j : NonemptyObsClass Part) :
    ExactReachableBeliefs Part Q Z init j ⊆ ClassSupportedProb Part j.1 := by
  intro μ hμ; induction hμ with
  | base h0 => exact hinit _ h0
  | step u _ _ _ => exact filterUpdate_obsClass_eq_one Part Q Z _ _ _ u
theorem isForwardClosedBeliefFamily_exactReachableBeliefs
    {init : ∀ _ : NonemptyObsClass Part, Set (ProbabilityMeasure 𝒳)}
    (hinit : ∀ j, init j ⊆ ClassSupportedProb Part j.1) :
    IsForwardClosedBeliefFamily Part Q Z (ExactReachableBeliefs Part Q Z init) :=
  ⟨exactReachableBeliefs_subset_classSupportedProb Part Q Z hinit,
    fun _ _ hμ u k hpos ↦ filterUpdate_mem_exactReachableBeliefs Part Q Z hμ u k hpos⟩
end Reachable

/-- Initial class-belief family induced by $\mu_0 \in \mathcal{P}(\mathcal{X})$. -/
def initialClassBeliefs (μ₀ : ProbabilityMeasure 𝒳) (j : NonemptyObsClass Part) :
    Set (ProbabilityMeasure 𝒳) :=
  {μ | ∃ h : (μ₀ : Measure 𝒳) (Part.obsClass j.1) ≠ 0,
    μ = condProbMeasure μ₀ (Part.obsClass j.1) h}
theorem initialClassBeliefs_subset_classSupportedProb (μ₀ : ProbabilityMeasure 𝒳)
    (j : NonemptyObsClass Part) :
    initialClassBeliefs Part μ₀ j ⊆ ClassSupportedProb Part j.1 := by
  rintro _ ⟨h, rfl⟩; exact condProbMeasure_self μ₀ (Part.obsClass j.1) h

/-- Reachable information-state subset $\mathcal{R} = \bigcup_{j \in \mathsf{J}}
(\{j\} \times \mathcal{R}_j) \subseteq \mathcal{I}$. -/
def ReachableInfoSet (R : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)) :
    Set (InfoSpace Part) := {I : InfoSpace Part | I.belief ∈ R I.obsLabel}
@[simp, grind =] theorem mem_reachableInfoSet_iff {Part : ObservablePartition 𝒳 m r}
    {R : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)} {I : InfoSpace Part} :
    I ∈ ReachableInfoSet Part R ↔ I.belief ∈ R I.obsLabel := Iff.rfl

/-- Approximate information space $\mathcal{I}_N = \bigcup_{j \in \mathsf{J}}
(\{j\} \times \mathcal{Z}_{N,j}) \subseteq \mathcal{I}$ at level $N \in \mathbb{N}$. -/
def ApproxInfoSpace (Z_fam : ℕ → NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)) (N : ℕ) :
    Set (InfoSpace Part) := {I : InfoSpace Part | I.belief ∈ Z_fam N I.obsLabel}
@[simp, grind =] theorem mem_approxInfoSpace_iff {Part : ObservablePartition 𝒳 m r}
    {Z_fam : ℕ → NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)} {N : ℕ}
    {I : InfoSpace Part} :
    I ∈ ApproxInfoSpace Part Z_fam N ↔ I.belief ∈ Z_fam N I.obsLabel := Iff.rfl

/-- Finite measurable histogram partition $\mathscr{C}_{N,j}$ of observable class $O_j$ (whether
connected or disconnected) up to $\lambda_j$-null sets, with positive finite cell masses. -/
structure ClassHistogramPartition (j : NonemptyObsClass Part) (lam_j : Measure 𝒳) (M_cells : ℕ)
    where
  /-- Indexed measurable cells $C_{N,j,\ell} \subseteq O_j$. -/
  cell : Fin M_cells → Set 𝒳
  /-- Every cell is Borel measurable. -/
  measurableSet_cell : ∀ ℓ, MeasurableSet (cell ℓ)
  /-- No cell crosses outside $O_j$: $C_{N,j,\ell} \subseteq O_j$. -/
  cell_subset_obsClass : ∀ ℓ, cell ℓ ⊆ Part.obsClass j.1
  /-- Distinct cells are pairwise disjoint. -/
  pairwiseDisjoint_cell : Pairwise fun ℓ₁ ℓ₂ ↦ Disjoint (cell ℓ₁) (cell ℓ₂)
  /-- Each cell has strictly positive $\lambda_j$-mass. -/
  measure_cell_pos : ∀ ℓ, 0 < lam_j (cell ℓ)
  /-- Each cell has finite $\lambda_j$-mass. -/
  measure_cell_lt_top : ∀ ℓ, lam_j (cell ℓ) < ⊤
  /-- The union of cells covers $O_j$ up to a $\lambda_j$-null set. -/
  ae_cover_obsClass : lam_j (Part.obsClass j.1 \ ⋃ ℓ, cell ℓ) = 0

section HistogramConstructions
variable {Part} {j : NonemptyObsClass Part} {lam_j : Measure 𝒳} {M_cells : ℕ}
  (H : ClassHistogramPartition Part j lam_j M_cells)

/-- Normalized cell probability measure $\lambda_{N,j,\ell}^\circ(C) =
\lambda_j(C \cap C_{N,j,\ell}) / \lambda_j(C_{N,j,\ell})$. -/
noncomputable def normHistCellMeasure (ℓ : Fin M_cells) : ProbabilityMeasure 𝒳 :=
  ⟨(lam_j (H.cell ℓ))⁻¹ • lam_j.restrict (H.cell ℓ),
    ⟨by rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel (H.measure_cell_pos ℓ).ne' (H.measure_cell_lt_top ℓ).ne]⟩⟩
theorem normHistCellMeasure_toMeasure_apply (ℓ : Fin M_cells) {C : Set 𝒳} (hC : MeasurableSet C) :
    (normHistCellMeasure H ℓ : Measure 𝒳) C = lam_j (C ∩ H.cell ℓ) / lam_j (H.cell ℓ) := by
  change ((lam_j (H.cell ℓ))⁻¹ • lam_j.restrict (H.cell ℓ)) C = _
  rw [smul_apply, Measure.restrict_apply hC, smul_eq_mul, div_eq_mul_inv, mul_comm]
theorem normHistCellMeasure_mem_classSupportedProb (ℓ : Fin M_cells) :
    normHistCellMeasure H ℓ ∈ ClassSupportedProb Part j.1 := by
  rw [mem_classSupportedProb_iff,
    normHistCellMeasure_toMeasure_apply H ℓ (Part.measurableSet_obsClass j.1),
    inter_eq_self_of_subset_right (H.cell_subset_obsClass ℓ),
    ENNReal.div_self (H.measure_cell_pos ℓ).ne' (H.measure_cell_lt_top ℓ).ne]

/-- Classwise histogram approximation family $\mathcal{Z}_{N,j}^{\mathrm{hist}}$. -/
def histogramFamily : Set (ProbabilityMeasure 𝒳) :=
  {ν : ProbabilityMeasure 𝒳 | ∃ w : Fin M_cells → ℝ, (∀ ℓ, 0 ≤ w ℓ) ∧ (∑ ℓ, w ℓ = 1) ∧
    (ν : Measure 𝒳) = ∑ ℓ, ENNReal.ofReal (w ℓ) • (normHistCellMeasure H ℓ : Measure 𝒳)}
theorem histogramFamily_subset_classSupportedProb :
    histogramFamily H ⊆ ClassSupportedProb Part j.1 := by
  rintro ν ⟨w, hw_nn, hw_sum, hν⟩
  rw [mem_classSupportedProb_iff, hν, finset_sum_measure_apply]
  have hc : ∀ ℓ, (ENNReal.ofReal (w ℓ) • (normHistCellMeasure H ℓ : Measure 𝒳))
      (Part.obsClass j.1) = ENNReal.ofReal (w ℓ) := fun ℓ ↦ by
    rw [smul_apply, smul_eq_mul,
      mem_classSupportedProb_iff.mp (normHistCellMeasure_mem_classSupportedProb H ℓ), mul_one]
  simp_rw [hc, ← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ hw_nn ℓ), hw_sum, ENNReal.ofReal_one]
theorem normHistCellMeasure_mem_histogramFamily (ℓ₀ : Fin M_cells) :
    normHistCellMeasure H ℓ₀ ∈ histogramFamily H := by
  classical
  refine ⟨fun ℓ ↦ if ℓ = ℓ₀ then 1 else 0, fun _ ↦ by dsimp only; split_ifs <;> norm_num,
    by simp, ?_⟩
  ext C _; rw [finset_sum_measure_apply, Finset.sum_eq_single ℓ₀]
  exacts [by simp, fun _ _ hne ↦ by simp [hne], fun hmem ↦ (hmem (Finset.mem_univ ℓ₀)).elim]

/-- Classwise mixed atomic–histogram approximation family $\mathcal{Z}_{N,j}^{\mathrm{mix}}$. -/
def mixedHistogramFamily {m_atoms : ℕ} (atom : Fin m_atoms → 𝒳) : Set (ProbabilityMeasure 𝒳) :=
  {ν : ProbabilityMeasure 𝒳 | ∃ (w_atom : Fin m_atoms → ℝ) (w_cell : Fin M_cells → ℝ),
    (∀ q, 0 ≤ w_atom q) ∧ (∀ ℓ, 0 ≤ w_cell ℓ) ∧ (∑ q, w_atom q) + (∑ ℓ, w_cell ℓ) = 1 ∧
      (ν : Measure 𝒳) = (∑ q, ENNReal.ofReal (w_atom q) • Measure.dirac (atom q)) +
        (∑ ℓ, ENNReal.ofReal (w_cell ℓ) • (normHistCellMeasure H ℓ : Measure 𝒳))}
theorem mixedHistogramFamily_subset_classSupportedProb {m_atoms : ℕ} {atom : Fin m_atoms → 𝒳}
    (hatom : ∀ q, atom q ∈ Part.obsClass j.1) :
    mixedHistogramFamily H atom ⊆ ClassSupportedProb Part j.1 := by
  rintro ν ⟨w_atom, w_cell, hwa, hwc, hsum, hν⟩
  rw [mem_classSupportedProb_iff, hν, add_apply, finset_sum_measure_apply, finset_sum_measure_apply]
  have ha : ∀ q, (ENNReal.ofReal (w_atom q) • Measure.dirac (atom q)) (Part.obsClass j.1) =
      ENNReal.ofReal (w_atom q) := fun q ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (hatom q), mul_one]
  have hc : ∀ ℓ, (ENNReal.ofReal (w_cell ℓ) • (normHistCellMeasure H ℓ : Measure 𝒳))
      (Part.obsClass j.1) = ENNReal.ofReal (w_cell ℓ) := fun ℓ ↦ by
    rw [smul_apply, smul_eq_mul,
      mem_classSupportedProb_iff.mp (normHistCellMeasure_mem_classSupportedProb H ℓ), mul_one]
  simp_rw [ha, hc, ← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ hwa q),
    ← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ hwc ℓ),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun q _ ↦ hwa q) (Finset.sum_nonneg fun ℓ _ ↦ hwc ℓ),
    hsum, ENNReal.ofReal_one]
theorem normHistCellMeasure_mem_mixedHistogramFamily {m_atoms : ℕ} (atom : Fin m_atoms → 𝒳)
    (ℓ₀ : Fin M_cells) : normHistCellMeasure H ℓ₀ ∈ mixedHistogramFamily H atom := by
  classical
  refine ⟨fun _ ↦ 0, fun ℓ ↦ if ℓ = ℓ₀ then 1 else 0, fun _ ↦ le_rfl,
    fun _ ↦ by dsimp only; split_ifs <;> norm_num, by simp, ?_⟩
  ext C _; rw [add_apply, finset_sum_measure_apply, finset_sum_measure_apply,
    Finset.sum_eq_single ℓ₀]
  exacts [by simp, fun _ _ hne ↦ by simp [hne], fun hmem ↦ (hmem (Finset.mem_univ ℓ₀)).elim]
end HistogramConstructions
end ApproximationFamilies

/-! ### Classwise projection schemes, histogram projections, and reachable-set consistency -/

section ProjectionSchemes
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}

/-- Class-dependent finite-dimensional approximation and measurable probability-preserving
projection scheme $(\mathcal{Z}_{N,j}, \Pi_{N,j})_{N \in \mathbb{N},\, j \in \mathsf{J}}$. -/
structure ClassProjectionScheme (Part : ObservablePartition 𝒳 m r) where
  /-- Target finite-dimensional classwise family $\mathcal{Z}_{N,j} \subseteq \mathcal{P}_j$. -/
  family : ℕ → NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳)
  /-- Every member of $\mathcal{Z}_{N,j}$ concentrates on $O_j$. -/
  family_subset : ∀ N j, family N j ⊆ ClassSupportedProb Part j.1
  /-- Classwise probability-preserving projection $\Pi_{N,j}$. -/
  proj : ℕ → NonemptyObsClass Part → ProbabilityMeasure 𝒳 → ProbabilityMeasure 𝒳
  /-- Borel measurability of $\Pi_{N,j}$ with respect to the Giry $\sigma$-field. -/
  measurable_proj : ∀ N j, Measurable (proj N j)
  /-- $\Pi_{N,j}$ maps every probability measure into $\mathcal{Z}_{N,j}$. -/
  proj_mem_family : ∀ N j μ, proj N j μ ∈ family N j

theorem ClassProjectionScheme.proj_mem_classSupportedProb {Part : ObservablePartition 𝒳 m r}
    (P_scheme : ClassProjectionScheme Part) (N : ℕ) (j : NonemptyObsClass Part)
    (μ : ProbabilityMeasure 𝒳) : P_scheme.proj N j μ ∈ ClassSupportedProb Part j.1 :=
  P_scheme.family_subset N j (P_scheme.proj_mem_family N j μ)
theorem ClassProjectionScheme.proj_obsClass_eq_one {Part : ObservablePartition 𝒳 m r}
    (P_scheme : ClassProjectionScheme Part) (N : ℕ) (j : NonemptyObsClass Part)
    (μ : ProbabilityMeasure 𝒳) : (P_scheme.proj N j μ : Measure 𝒳) (Part.obsClass j.1) = 1 :=
  P_scheme.proj_mem_classSupportedProb N j μ

/-- Generic probability-preserving projection built from `raw` when `raw μ Set.univ = 1`. -/
noncomputable def projOfRawMeasure (raw : ProbabilityMeasure 𝒳 → Measure 𝒳)
    (fallback : ProbabilityMeasure 𝒳) (μ : ProbabilityMeasure 𝒳) : ProbabilityMeasure 𝒳 := by
  classical exact if h : raw μ Set.univ = 1 then (⟨raw μ, ⟨h⟩⟩ : ProbabilityMeasure 𝒳) else fallback
private theorem projOfRawMeasure_toMeasure_of_eq_one {raw : ProbabilityMeasure 𝒳 → Measure 𝒳}
    {fallback μ : ProbabilityMeasure 𝒳} (h : raw μ Set.univ = 1) :
    (projOfRawMeasure raw fallback μ : Measure 𝒳) = raw μ := by
  have heq : projOfRawMeasure raw fallback μ = (⟨raw μ, ⟨h⟩⟩ : ProbabilityMeasure 𝒳) := by
    classical rw [projOfRawMeasure]; exact dite_eq_left_of_eq_true (eq_true h)
  rw [heq]; rfl
private theorem projOfRawMeasure_of_ne_one {raw : ProbabilityMeasure 𝒳 → Measure 𝒳}
    {fallback μ : ProbabilityMeasure 𝒳} (h : raw μ Set.univ ≠ 1) :
    projOfRawMeasure raw fallback μ = fallback := by
  classical rw [projOfRawMeasure]; exact dite_eq_right_iff.mpr fun h1 ↦ (h h1).elim
private theorem measurable_projOfRawMeasure {raw : ProbabilityMeasure 𝒳 → Measure 𝒳}
    (hraw : ∀ ⦃C : Set 𝒳⦄, MeasurableSet C → Measurable fun μ ↦ raw μ C)
    (fallback : ProbabilityMeasure 𝒳) : Measurable (projOfRawMeasure raw fallback) := by
  classical
  rw [ProbabilityMeasure.measurable_iff_forall_measurableSet_apply]; intro C hC
  have hpiece : (fun μ ↦ (projOfRawMeasure raw fallback μ : Measure 𝒳) C) =
      {μ | raw μ Set.univ = 1}.piecewise (fun μ ↦ raw μ C) (fun _ ↦ (fallback : Measure 𝒳) C) := by
    ext μ; by_cases h : raw μ Set.univ = 1
    · rw [piecewise_eq_of_mem _ _ _ h, projOfRawMeasure_toMeasure_of_eq_one h]
    · rw [piecewise_eq_of_notMem _ _ _ h, projOfRawMeasure_of_ne_one h]
  rw [hpiece]; exact Measurable.piecewise
    (measurableSet_eq_fun (hraw MeasurableSet.univ) measurable_const) (hraw hC) measurable_const

section ConcreteHistogramProjection
variable {Part : ObservablePartition 𝒳 m r} {j : NonemptyObsClass Part}
  {lam_j : Measure 𝒳} {M_cells : ℕ} (H : ClassHistogramPartition Part j lam_j M_cells)

/-- Unnormalized histogram-projected measure $\sum_{\ell} \mu(C_{N,j,\ell})\,
\lambda_{N,j,\ell}^\circ$. -/
noncomputable def rawHistProjMeasure (μ : ProbabilityMeasure 𝒳) : Measure 𝒳 :=
  ∑ ℓ : Fin M_cells, (μ : Measure 𝒳) (H.cell ℓ) • (normHistCellMeasure H ℓ : Measure 𝒳)
theorem rawHistProjMeasure_univ (μ : ProbabilityMeasure 𝒳) :
    rawHistProjMeasure H μ Set.univ = (μ : Measure 𝒳) (⋃ ℓ, H.cell ℓ) := by
  rw [rawHistProjMeasure, finset_sum_measure_apply]
  simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦ H.pairwiseDisjoint_cell hne)
    (fun ℓ _ ↦ H.measurableSet_cell ℓ)]; simp

/-- Probability-preserving classwise histogram projection $\Pi_{N,j}^{\mathrm{hist}}\mu$. -/
noncomputable def histProjection (hM : 0 < M_cells) :
    ProbabilityMeasure 𝒳 → ProbabilityMeasure 𝒳 :=
  projOfRawMeasure (rawHistProjMeasure H) (normHistCellMeasure H ⟨0, hM⟩)
theorem histProjection_toMeasure_of_iUnion_eq_one (hM : 0 < M_cells) {μ : ProbabilityMeasure 𝒳}
    (h : (μ : Measure 𝒳) (⋃ ℓ, H.cell ℓ) = 1) : (histProjection H hM μ : Measure 𝒳) =
      ∑ ℓ : Fin M_cells, (μ : Measure 𝒳) (H.cell ℓ) • (normHistCellMeasure H ℓ : Measure 𝒳) :=
  projOfRawMeasure_toMeasure_of_eq_one (by rwa [rawHistProjMeasure_univ])
theorem histProjection_toMeasure_of_exact_cover (hM : 0 < M_cells)
    (hcover : (⋃ ℓ, H.cell ℓ) = Part.obsClass j.1) {μ : ProbabilityMeasure 𝒳}
    (hμ : μ ∈ ClassSupportedProb Part j.1) : (histProjection H hM μ : Measure 𝒳) =
      ∑ ℓ : Fin M_cells, (μ : Measure 𝒳) (H.cell ℓ) • (normHistCellMeasure H ℓ : Measure 𝒳) :=
  histProjection_toMeasure_of_iUnion_eq_one H hM (by rwa [hcover])
theorem histProjection_toMeasure_of_ac (hM : 0 < M_cells) {μ : ProbabilityMeasure 𝒳}
    (hμ : μ ∈ ClassSupportedProb Part j.1) (hac : (μ : Measure 𝒳) ≪ lam_j) :
    (histProjection H hM μ : Measure 𝒳) =
      ∑ ℓ : Fin M_cells, (μ : Measure 𝒳) (H.cell ℓ) • (normHistCellMeasure H ℓ : Measure 𝒳) := by
  refine histProjection_toMeasure_of_iUnion_eq_one H hM ?_
  have hsplit : (μ : Measure 𝒳) (Part.obsClass j.1) =
      (μ : Measure 𝒳) (⋃ ℓ, H.cell ℓ) + (μ : Measure 𝒳) (Part.obsClass j.1 \ ⋃ ℓ, H.cell ℓ) := by
    conv_lhs => rw [← Set.union_sdiff_cancel (iUnion_subset H.cell_subset_obsClass)]
    exact measure_union disjoint_sdiff_self_right
      ((Part.measurableSet_obsClass j.1).diff (MeasurableSet.iUnion H.measurableSet_cell))
  rw [mem_classSupportedProb_iff] at hμ
  rw [hμ, hac H.ae_cover_obsClass, add_zero] at hsplit; exact hsplit.symm
theorem histProjection_mem_histogramFamily (hM : 0 < M_cells) (μ : ProbabilityMeasure 𝒳) :
    histProjection H hM μ ∈ histogramFamily H := by
  by_cases h : (μ : Measure 𝒳) (⋃ ℓ, H.cell ℓ) = 1
  · refine ⟨fun ℓ ↦ (μ : Measure 𝒳).real (H.cell ℓ), fun _ ↦ measureReal_nonneg, ?_, ?_⟩
    · simp only [Measure.real]; rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
        ← measure_biUnion_finset (fun _ _ _ _ hne ↦ H.pairwiseDisjoint_cell hne)
          (fun ℓ _ ↦ H.measurableSet_cell ℓ)]; simp [h]
    · rw [histProjection_toMeasure_of_iUnion_eq_one H hM h]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [ofReal_measureReal (measure_ne_top _ _)]
  · rw [histProjection, projOfRawMeasure_of_ne_one (by rwa [rawHistProjMeasure_univ])]
    exact normHistCellMeasure_mem_histogramFamily H ⟨0, hM⟩
theorem measurable_histProjection (hM : 0 < M_cells) : Measurable (histProjection H hM) :=
  measurable_projOfRawMeasure (fun _ _ ↦ by
    simp_rw [rawHistProjMeasure, finset_sum_measure_apply, smul_apply, smul_eq_mul]
    exact Finset.measurable_sum Finset.univ fun ℓ _ ↦
      (ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp measurable_id _
        (H.measurableSet_cell ℓ)).mul measurable_const) _

/-- Bundled `ClassProjectionScheme` generated by classwise histogram partitions $H_{N,j}$. -/
noncomputable def histClassProjectionScheme {M_cells : ℕ → NonemptyObsClass Part → ℕ}
    (lam : NonemptyObsClass Part → Measure 𝒳)
    (H : ∀ N j, ClassHistogramPartition Part j (lam j) (M_cells N j))
    (hM : ∀ N j, 0 < M_cells N j) : ClassProjectionScheme Part :=
  ⟨fun N j ↦ histogramFamily (H N j), fun N j ↦ histogramFamily_subset_classSupportedProb (H N j),
    fun N j ↦ histProjection (H N j) (hM N j), fun N j ↦ measurable_histProjection (H N j) (hM N j),
    fun N j ↦ histProjection_mem_histogramFamily (H N j) (hM N j)⟩

/-- Unnormalized mixed atomic–histogram measure retaining exact atomic masses $\mu(\{a_{j,q}\})$
and non-atomic cell masses $\mu(C_{N,j,\ell} \setminus \{a_{j,1}, \dots, a_{j,m_j}\})$. -/
noncomputable def rawMixedHistProjMeasure {m_atoms : ℕ} (atom : Fin m_atoms → 𝒳)
    (μ : ProbabilityMeasure 𝒳) : Measure 𝒳 :=
  (∑ q : Fin m_atoms, (μ : Measure 𝒳) {atom q} • Measure.dirac (atom q)) +
    (∑ ℓ : Fin M_cells,
      (μ : Measure 𝒳) (H.cell ℓ \ Set.range atom) • (normHistCellMeasure H ℓ : Measure 𝒳))
private theorem measurableSet_range_atom {m_atoms : ℕ} {atom : Fin m_atoms → 𝒳}
    (hatom_meas : ∀ q, MeasurableSet ({atom q} : Set 𝒳)) : MeasurableSet (Set.range atom) := by
  have heq : Set.range atom = ⋃ q, ({atom q} : Set 𝒳) :=
    Subset.antisymm (by rintro _ ⟨q, rfl⟩; exact mem_iUnion.mpr ⟨q, rfl⟩)
      (iUnion_subset fun q _ hx ↦ ⟨q, hx.symm⟩)
  exact heq ▸ MeasurableSet.iUnion hatom_meas
theorem rawMixedHistProjMeasure_univ {m_atoms : ℕ} {atom : Fin m_atoms → 𝒳}
    (hinj : Function.Injective atom) (hatom_meas : ∀ q, MeasurableSet ({atom q} : Set 𝒳))
    (μ : ProbabilityMeasure 𝒳) : rawMixedHistProjMeasure H atom μ Set.univ =
      (μ : Measure 𝒳) (Set.range atom ∪ ⋃ ℓ, H.cell ℓ) := by
  have hrange : MeasurableSet (Set.range atom) := measurableSet_range_atom hatom_meas
  rw [rawMixedHistProjMeasure, add_apply, finset_sum_measure_apply, finset_sum_measure_apply]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), measure_univ, mul_one]
  have h1 : (∑ q : Fin m_atoms, (μ : Measure 𝒳) {atom q}) = (μ : Measure 𝒳) (Set.range atom) := by
    rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr (hinj.ne hne))
      (fun q _ ↦ hatom_meas q)]; congr 1; ext x
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_singleton_iff, mem_range, eq_comm]
  have h2 : (∑ ℓ : Fin M_cells, (μ : Measure 𝒳) (H.cell ℓ \ Set.range atom)) =
      (μ : Measure 𝒳) ((⋃ ℓ, H.cell ℓ) \ Set.range atom) := by
    rw [← measure_biUnion_finset
      (fun _ _ _ _ hne ↦ (H.pairwiseDisjoint_cell hne).mono sdiff_le sdiff_le)
      (fun ℓ _ ↦ (H.measurableSet_cell ℓ).diff hrange)]; congr 1; ext x; simp
  rw [h1, h2, ← measure_union disjoint_sdiff_self_right
    ((MeasurableSet.iUnion H.measurableSet_cell).diff hrange), union_sdiff_self]

/-- Probability-preserving mixed atomic–histogram projection $\Pi_{N,j}^{\mathrm{mix}}\mu$. -/
noncomputable def mixedHistProjection {m_atoms : ℕ} (atom : Fin m_atoms → 𝒳)
    (hM : 0 < M_cells) : ProbabilityMeasure 𝒳 → ProbabilityMeasure 𝒳 :=
  projOfRawMeasure (rawMixedHistProjMeasure H atom) (normHistCellMeasure H ⟨0, hM⟩)
theorem mixedHistProjection_toMeasure_of_univ_eq_one {m_atoms : ℕ} (atom : Fin m_atoms → 𝒳)
    (hM : 0 < M_cells) {μ : ProbabilityMeasure 𝒳}
    (h : rawMixedHistProjMeasure H atom μ Set.univ = 1) :
    (mixedHistProjection H atom hM μ : Measure 𝒳) = rawMixedHistProjMeasure H atom μ :=
  projOfRawMeasure_toMeasure_of_eq_one h
theorem mixedHistProjection_toMeasure_of_exact_cover {m_atoms : ℕ} {atom : Fin m_atoms → 𝒳}
    (hinj : Function.Injective atom) (hatom_mem : ∀ q, atom q ∈ Part.obsClass j.1)
    (hatom_meas : ∀ q, MeasurableSet ({atom q} : Set 𝒳)) (hM : 0 < M_cells)
    (hcover : (⋃ ℓ, H.cell ℓ) = Part.obsClass j.1) {μ : ProbabilityMeasure 𝒳}
    (hμ : μ ∈ ClassSupportedProb Part j.1) :
    (mixedHistProjection H atom hM μ : Measure 𝒳) = rawMixedHistProjMeasure H atom μ :=
  mixedHistProjection_toMeasure_of_univ_eq_one H atom hM <| by
    rw [rawMixedHistProjMeasure_univ H hinj hatom_meas, hcover,
      union_eq_self_of_subset_left (range_subset_iff.mpr hatom_mem), hμ]
theorem mixedHistProjection_mem_mixedHistogramFamily {m_atoms : ℕ} (atom : Fin m_atoms → 𝒳)
    (hM : 0 < M_cells) (μ : ProbabilityMeasure 𝒳) :
    mixedHistProjection H atom hM μ ∈ mixedHistogramFamily H atom := by
  by_cases h : rawMixedHistProjMeasure H atom μ Set.univ = 1
  · refine ⟨fun q ↦ (μ : Measure 𝒳).real {atom q},
      fun ℓ ↦ (μ : Measure 𝒳).real (H.cell ℓ \ Set.range atom),
      fun _ ↦ measureReal_nonneg, fun _ ↦ measureReal_nonneg, ?_, ?_⟩
    · have huniv : rawMixedHistProjMeasure H atom μ Set.univ =
          (∑ q : Fin m_atoms, (μ : Measure 𝒳) {atom q}) +
            (∑ ℓ : Fin M_cells, (μ : Measure 𝒳) (H.cell ℓ \ Set.range atom)) := by
        rw [rawMixedHistProjMeasure, add_apply, finset_sum_measure_apply, finset_sum_measure_apply]
        simp
      have h1 : ((∑ q : Fin m_atoms, (μ : Measure 𝒳) {atom q}) +
          (∑ ℓ : Fin M_cells, (μ : Measure 𝒳) (H.cell ℓ \ Set.range atom))).toReal = 1 := by
        rw [← huniv, h, ENNReal.toReal_one]
      rw [ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
          (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at h1
      simpa [Measure.real] using h1
    · rw [mixedHistProjection_toMeasure_of_univ_eq_one H atom hM h, rawMixedHistProjMeasure]
      congr 1 <;>
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [ofReal_measureReal (measure_ne_top _ _)]
  · rw [mixedHistProjection, projOfRawMeasure_of_ne_one h]
    exact normHistCellMeasure_mem_mixedHistogramFamily H atom ⟨0, hM⟩
theorem measurable_mixedHistProjection {m_atoms : ℕ} (atom : Fin m_atoms → 𝒳)
    (hatom_meas : ∀ q, MeasurableSet ({atom q} : Set 𝒳)) (hM : 0 < M_cells) :
    Measurable (mixedHistProjection H atom hM) := by
  have hrange := measurableSet_range_atom hatom_meas
  refine measurable_projOfRawMeasure (fun _ _ ↦ ?_) _
  have hm := ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp
    (measurable_id (α := ProbabilityMeasure 𝒳))
  simp_rw [rawMixedHistProjMeasure, add_apply, finset_sum_measure_apply, smul_apply, smul_eq_mul]
  exact (Finset.measurable_sum Finset.univ fun q _ ↦ (hm _ (hatom_meas q)).mul measurable_const)
    |>.add (Finset.measurable_sum Finset.univ fun ℓ _ ↦
      (hm _ ((H.measurableSet_cell ℓ).diff hrange)).mul measurable_const)

/-- Bundled `ClassProjectionScheme` generated by mixed atomic–histogram partitions. -/
noncomputable def mixedHistClassProjectionScheme
    {m_atoms : NonemptyObsClass Part → ℕ} {M_cells : ℕ → NonemptyObsClass Part → ℕ}
    (atom : ∀ j, Fin (m_atoms j) → 𝒳) (hatom_mem : ∀ j q, atom j q ∈ Part.obsClass j.1)
    (hatom_meas : ∀ j q, MeasurableSet ({atom j q} : Set 𝒳))
    (lam : NonemptyObsClass Part → Measure 𝒳)
    (H : ∀ N j, ClassHistogramPartition Part j (lam j) (M_cells N j))
    (hM : ∀ N j, 0 < M_cells N j) : ClassProjectionScheme Part :=
  ⟨fun N j ↦ mixedHistogramFamily (H N j) (atom j),
    fun N j ↦ mixedHistogramFamily_subset_classSupportedProb (H N j) (hatom_mem j),
    fun N j ↦ mixedHistProjection (H N j) (atom j) (hM N j),
    fun N j ↦ measurable_mixedHistProjection (H N j) (atom j) (hatom_meas j) (hM N j),
    fun N j ↦ mixedHistProjection_mem_mixedHistogramFamily (H N j) (atom j) (hM N j)⟩
end ConcreteHistogramProjection

section ProjectionErrorsAndConsistency
variable {Part : ObservablePartition 𝒳 m r} (P_scheme : ClassProjectionScheme Part)
  (R : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳))

/-- Classwise reachable projection error $\varepsilon_{N,j}^\Pi \in [0, 1]$. -/
noncomputable def classProjError (N : ℕ) (j : NonemptyObsClass Part) : ℝ :=
  sSup ((fun μ ↦ tvProbDist (P_scheme.proj N j μ) μ) '' R j)
theorem classProjError_nonneg (N : ℕ) (j : NonemptyObsClass Part) :
    0 ≤ classProjError P_scheme R N j := sSup_image_nonneg (fun _ _ ↦ tvProbDist_nonneg _ _)
  ⟨1, by rintro _ ⟨_, _, rfl⟩; exact tvProbDist_le_one _ _⟩
theorem classProjError_le_one (N : ℕ) (j : NonemptyObsClass Part) :
    classProjError P_scheme R N j ≤ 1 := sSup_image_le zero_le_one (fun _ _ ↦ tvProbDist_le_one _ _)
theorem tvProbDist_proj_le_classProjError (N : ℕ) {j : NonemptyObsClass Part}
    {μ : ProbabilityMeasure 𝒳} (hμ : μ ∈ R j) :
    tvProbDist (P_scheme.proj N j μ) μ ≤ classProjError P_scheme R N j :=
  le_csSup ⟨1, by rintro _ ⟨_, _, rfl⟩; exact tvProbDist_le_one _ _⟩ ⟨μ, hμ, rfl⟩

/-- Global reachable projection error $\varepsilon_N^\Pi = \max_{j \in \mathsf{J}}
\varepsilon_{N,j}^\Pi \in [0, 1]$. -/
noncomputable def globalProjError (N : ℕ) : ℝ := sSup (Set.range (classProjError P_scheme R N))
theorem classProjError_le_globalProjError (N : ℕ) (j : NonemptyObsClass Part) :
    classProjError P_scheme R N j ≤ globalProjError P_scheme R N :=
  le_csSup ⟨1, by rintro _ ⟨k, rfl⟩; exact classProjError_le_one P_scheme R N k⟩ ⟨j, rfl⟩
theorem globalProjError_nonneg (N : ℕ) : 0 ≤ globalProjError P_scheme R N := by
  rw [globalProjError, ← image_univ]; exact sSup_image_nonneg
    (fun j _ ↦ classProjError_nonneg P_scheme R N j)
    ⟨1, by rintro _ ⟨k, _, rfl⟩; exact classProjError_le_one P_scheme R N k⟩
theorem globalProjError_le_one (N : ℕ) : globalProjError P_scheme R N ≤ 1 := by
  rw [globalProjError, ← image_univ]
  exact sSup_image_le zero_le_one (fun j _ ↦ classProjError_le_one P_scheme R N j)
theorem tvProbDist_proj_le_globalProjError (N : ℕ) {j : NonemptyObsClass Part}
    {μ : ProbabilityMeasure 𝒳} (hμ : μ ∈ R j) :
    tvProbDist (P_scheme.proj N j μ) μ ≤ globalProjError P_scheme R N :=
  (tvProbDist_proj_le_classProjError P_scheme R N hμ).trans
    (classProjError_le_globalProjError P_scheme R N j)

/-- Reachable-set projection consistency: $\varepsilon_{N,j}^\Pi \to 0$ for every $j$. -/
def ReachableProjectionConsistency : Prop :=
  ∀ j : NonemptyObsClass Part, Tendsto (fun N ↦ classProjError P_scheme R N j) atTop (𝓝 0)
/-- Equivalence between classwise consistency and global convergence $\varepsilon_N^\Pi \to 0$. -/
theorem tendsto_globalProjError_zero_iff : ReachableProjectionConsistency P_scheme R ↔
    Tendsto (globalProjError P_scheme R) atTop (𝓝 0) := by
  refine ⟨fun hcons ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, fun hglob j ↦
    squeeze_zero (fun N ↦ classProjError_nonneg P_scheme R N j)
      (fun N ↦ classProjError_le_globalProjError P_scheme R N j) hglob⟩
  have hall : ∀ j : NonemptyObsClass Part, ∀ᶠ N in atTop,
      classProjError P_scheme R N j ≤ ε / 2 := fun j ↦ by
    filter_upwards [(tendsto_order.mp (hcons j)).2 (ε / 2) (half_pos hε)] with _ hN using hN.le
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hall)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (globalProjError_nonneg P_scheme R N)]
  have hle : globalProjError P_scheme R N ≤ ε / 2 := by
    rw [globalProjError, ← image_univ]; exact sSup_image_le (half_pos hε).le (fun j _ ↦ hN₀ N hN j)
  linarith
end ProjectionErrorsAndConsistency
end ProjectionSchemes

/-! ### Approximate filter, approximate update, and projected transition kernel -/
section ApproximateFilterAndKernel
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
  (Z : ZeroMassBranchReference Part) (P_scheme : ClassProjectionScheme Part)
/-- Projected class-$k$ Bayesian filter update $\Phi_{N,k}(\mu, u) = \Pi_{N,k}(\Phi_k(\mu, u))$. -/
noncomputable def approxFilterUpdate (N : ℕ) (k : NonemptyObsClass Part)
    (μ : ProbabilityMeasure 𝒳) (u : 𝒰) : ProbabilityMeasure 𝒳 :=
  P_scheme.proj N k (filterUpdate Part Q Z k.1 k.2 μ u)
@[simp] theorem approxFilterUpdate_apply (N : ℕ) (k : NonemptyObsClass Part)
    (μ : ProbabilityMeasure 𝒳) (u : 𝒰) : approxFilterUpdate Part Q Z P_scheme N k μ u =
      P_scheme.proj N k (filterUpdate Part Q Z k.1 k.2 μ u) := rfl
/-- Positive-mass branch formula $\Phi_{N,k}(\mu, u) = \Pi_{N,k}((\mathcal{L}_u\mu)^{O_k})$. -/
theorem approxFilterUpdate_of_pos (N : ℕ) (k : NonemptyObsClass Part)
    {μ : ProbabilityMeasure 𝒳} {u : 𝒰} (h : 0 < classProb Part Q μ u k.1) :
    approxFilterUpdate Part Q Z P_scheme N k μ u = P_scheme.proj N k
      (condProbMeasure (predictiveOp Q u μ) (Part.obsClass k.1)
        ((classProb_pos_iff Part Q μ u k.1).mp h)) := by
  rw [approxFilterUpdate, filterUpdate_of_pos Part Q Z k.1 k.2 h]
/-- Zero-mass branch formula $\Phi_{N,k}(\mu, u) = \Pi_{N,k}\rho_k$. -/
theorem approxFilterUpdate_of_zero (N : ℕ) (k : NonemptyObsClass Part)
    {μ : ProbabilityMeasure 𝒳} {u : 𝒰} (h : classProb Part Q μ u k.1 = 0) :
    approxFilterUpdate Part Q Z P_scheme N k μ u = P_scheme.proj N k (Z.ref k.1 k.2) := by
  rw [approxFilterUpdate, filterUpdate_of_zero Part Q Z k.1 k.2 h]
theorem approxFilterUpdate_mem_family (N : ℕ) (k : NonemptyObsClass Part)
    (μ : ProbabilityMeasure 𝒳) (u : 𝒰) :
    approxFilterUpdate Part Q Z P_scheme N k μ u ∈ P_scheme.family N k :=
  P_scheme.proj_mem_family N k _
theorem approxFilterUpdate_obsClass_eq_one (N : ℕ) (k : NonemptyObsClass Part)
    (μ : ProbabilityMeasure 𝒳) (u : 𝒰) :
    (approxFilterUpdate Part Q Z P_scheme N k μ u : Measure 𝒳) (Part.obsClass k.1) = 1 :=
  P_scheme.proj_obsClass_eq_one N k _
theorem measurable_approxFilterUpdate (N : ℕ) (k : NonemptyObsClass Part) :
    Measurable fun p : ProbabilityMeasure 𝒳 × 𝒰 ↦
      approxFilterUpdate Part Q Z P_scheme N k p.1 p.2 :=
  (P_scheme.measurable_proj N k).comp (measurable_filterUpdate Part Q Z k.1 k.2)
/-- Approximate information-state update $\Psi_N(I, u, k) = (k, \Phi_{N,k}(\mu, u))$. -/
noncomputable def approxInfoUpdate (N : ℕ) (I : InfoSpace Part) (u : 𝒰)
    (k : NonemptyObsClass Part) : InfoSpace Part :=
  InfoSpace.mk' k (approxFilterUpdate Part Q Z P_scheme N k I.belief u)
    (approxFilterUpdate_obsClass_eq_one Part Q Z P_scheme N k I.belief u)
@[simp, grind =] theorem approxInfoUpdate_obsLabel (N : ℕ) (I : InfoSpace Part) (u : 𝒰)
    (k : NonemptyObsClass Part) : (approxInfoUpdate Part Q Z P_scheme N I u k).obsLabel = k := rfl
@[simp, grind =] theorem approxInfoUpdate_obsIndex (N : ℕ) (I : InfoSpace Part) (u : 𝒰)
    (k : NonemptyObsClass Part) :
    (approxInfoUpdate Part Q Z P_scheme N I u k).obsIndex = k.1 := rfl
@[simp, grind =] theorem approxInfoUpdate_belief (N : ℕ) (I : InfoSpace Part) (u : 𝒰)
    (k : NonemptyObsClass Part) : (approxInfoUpdate Part Q Z P_scheme N I u k).belief =
      approxFilterUpdate Part Q Z P_scheme N k I.belief u := rfl
theorem approxInfoUpdate_mem_approxInfoSpace (N : ℕ) (I : InfoSpace Part) (u : 𝒰)
    (k : NonemptyObsClass Part) :
    approxInfoUpdate Part Q Z P_scheme N I u k ∈ ApproxInfoSpace Part P_scheme.family N :=
  approxFilterUpdate_mem_family Part Q Z P_scheme N k I.belief u
/-- Joint Borel measurability of $\Psi_N$. -/
theorem measurable_approxInfoUpdate (N : ℕ) :
    Measurable fun p : InfoSpace Part × 𝒰 × NonemptyObsClass Part ↦
      approxInfoUpdate Part Q Z P_scheme N p.1 p.2.1 p.2.2 := by
  have hm : Measurable fun q : (InfoSpace Part × 𝒰) × NonemptyObsClass Part ↦
      approxInfoUpdate Part Q Z P_scheme N q.1.1 q.1.2 q.2 :=
    measurable_from_prod_countable_left fun k ↦ InfoSpace.measurable_iff.mpr
      ⟨measurable_const, fun _ hs ↦
        ((show Measurable fun r : InfoSpace Part × 𝒰 ↦ r.1.belief from
            fun _ ht ↦ measurable_fst (InfoSpace.measurable_belief ht)).prodMk
          measurable_snd) (measurable_approxFilterUpdate Part Q Z P_scheme N k hs)⟩
  exact fun _ hs ↦ ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)) (hm hs)
/-- Exact branch observation probability $\vartheta_{N,k}(I, u) := \vartheta_k(I, u)$. -/
noncomputable abbrev approxObsProb (I : InfoSpace Part) (u : 𝒰) (k : NonemptyObsClass Part) : ℝ :=
  infoObsProb Part Q I u k
/-- Projected controlled transition kernel $\mathcal{K}_N(D \mid I, u) =
\sum_{k \in \mathsf{J}} \vartheta_k(I, u)\,\mathbf{1}_D(\Psi_N(I, u, k))$. -/
noncomputable def approxInfoKernel (N : ℕ) : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part) :=
  ⟨fun p ↦ ∑ k : NonemptyObsClass Part, ENNReal.ofReal (infoObsProb Part Q p.1 p.2 k) •
        Measure.dirac (approxInfoUpdate Part Q Z P_scheme N p.1 p.2 k),
    Measure.measurable_of_measurable_coe _ fun D hD ↦ by
      simp_rw [finset_sum_measure_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hD]
      refine Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_infoObsProb Part Q k).ennreal_ofReal.mul ?_
      have hm_k : Measurable fun p : InfoSpace Part × 𝒰 ↦ (p.1, p.2, k) :=
        measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
      exact fun _ hs ↦
        hm_k (measurable_approxInfoUpdate Part Q Z P_scheme N ((measurable_one.indicator hD) hs))⟩
theorem approxInfoKernel_toMeasure (N : ℕ) (I : InfoSpace Part) (u : 𝒰) :
    approxInfoKernel Part Q Z P_scheme N (I, u) = ∑ k : NonemptyObsClass Part,
      ENNReal.ofReal (infoObsProb Part Q I u k) •
        Measure.dirac (approxInfoUpdate Part Q Z P_scheme N I u k) := rfl
theorem approxInfoKernel_apply (N : ℕ) (I : InfoSpace Part) (u : 𝒰) {D : Set (InfoSpace Part)}
    (hD : MeasurableSet D) : approxInfoKernel Part Q Z P_scheme N (I, u) D =
      ∑ k : NonemptyObsClass Part, ENNReal.ofReal (infoObsProb Part Q I u k) *
        D.indicator 1 (approxInfoUpdate Part Q Z P_scheme N I u k) := by
  rw [approxInfoKernel_toMeasure, finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hD]
/-- `approxInfoKernel` is a Markov transition kernel on $\mathcal{I}$. -/
instance instIsMarkovKernelApproxInfoKernel (N : ℕ) :
    IsMarkovKernel (approxInfoKernel Part Q Z P_scheme N) :=
  ⟨fun ⟨I, u⟩ ↦ ⟨by rw [approxInfoKernel_apply Part Q Z P_scheme N I u MeasurableSet.univ]; simp [
    sum_ofReal_infoObsProb_eq_one]⟩⟩
/-- Every transition law $\mathcal{K}_N(\cdot \mid I, u)$ concentrates on $\mathcal{I}_N$. -/
theorem approxInfoKernel_apply_compl_approxInfoSpace_eq_zero [StandardBorelSpace 𝒳] (N : ℕ)
    (I : InfoSpace Part) (u : 𝒰) :
    approxInfoKernel Part Q Z P_scheme N (I, u) (ApproxInfoSpace Part P_scheme.family N)ᶜ = 0 := by
  rw [approxInfoKernel_toMeasure, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply,
    indicator_of_notMem (not_not.mpr (approxInfoUpdate_mem_approxInfoSpace Part Q Z P_scheme N I
      u k)), mul_zero]
private theorem integral_finsetSum_dirac_of_stronglyMeasurable
    (pt : NonemptyObsClass Part → InfoSpace Part) (I : InfoSpace Part) (u : 𝒰)
    {v : InfoSpace Part → ℝ} (hv : StronglyMeasurable v) :
    ∫ I', v I' ∂(∑ k : NonemptyObsClass Part,
        ENNReal.ofReal (infoObsProb Part Q I u k) • Measure.dirac (pt k)) =
      ∑ k : NonemptyObsClass Part, infoObsProb Part Q I u k * v (pt k) := by
  rw [integral_finsetSum_measure
    (fun _ _ ↦ (integrable_dirac' hv (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (infoObsProb_nonneg Part Q I u k), integral_dirac' v _ hv]
/-- Integral against $\mathcal{K}_N(\cdot \mid I, u)$ for strongly measurable test functions. -/
theorem integral_approxInfoKernel_of_stronglyMeasurable (N : ℕ) (I : InfoSpace Part) (u : 𝒰)
    {v : InfoSpace Part → ℝ} (hv : StronglyMeasurable v) :
    ∫ I', v I' ∂approxInfoKernel Part Q Z P_scheme N (I, u) = ∑ k : NonemptyObsClass Part,
      infoObsProb Part Q I u k * v (approxInfoUpdate Part Q Z P_scheme N I u k) :=
  integral_finsetSum_dirac_of_stronglyMeasurable Part Q _ I u hv
/-- Integral representation of $\mathcal{K}_N(\cdot \mid I, u)$ on standard Borel state spaces. -/
theorem integral_approxInfoKernel [StandardBorelSpace 𝒳] (N : ℕ) (I : InfoSpace Part) (u : 𝒰)
    (v : InfoSpace Part → ℝ) :
    ∫ I', v I' ∂approxInfoKernel Part Q Z P_scheme N (I, u) = ∑ k : NonemptyObsClass Part,
      infoObsProb Part Q I u k * v (approxInfoUpdate Part Q Z P_scheme N I u k) := by
  rw [approxInfoKernel_toMeasure, integral_finsetSum_measure
    (fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (infoObsProb_nonneg Part Q I u k), integral_dirac]
end ApproximateFilterAndKernel

/-! ### Consistency of the projected filter and projected transition kernel -/
section Consistency
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
  (Z : ZeroMassBranchReference Part) (P_scheme : ClassProjectionScheme Part)
  (R : NonemptyObsClass Part → Set (ProbabilityMeasure 𝒳))
/-- Domain of reachable positive-probability observation branches. -/
def ReachablePosBranches : Set (InfoSpace Part × 𝒰 × NonemptyObsClass Part) :=
  {p | p.1 ∈ ReachableInfoSet Part R ∧ 0 < infoObsProb Part Q p.1 p.2.1 p.2.2}
/-- Reachable filter approximation error $\varepsilon_N^\Phi$. -/
noncomputable def reachableFilterError (N : ℕ) : ℝ :=
  sSup ((fun p : InfoSpace Part × 𝒰 × NonemptyObsClass Part ↦
    tvProbDist (approxFilterUpdate Part Q Z P_scheme N p.2.2 p.1.belief p.2.1)
      (filterUpdate Part Q Z p.2.2.1 p.2.2.2 p.1.belief p.2.1)) '' ReachablePosBranches Part Q R)
theorem reachableFilterError_nonneg (N : ℕ) : 0 ≤ reachableFilterError Part Q Z P_scheme R N :=
  sSup_image_nonneg (fun _ _ ↦ tvProbDist_nonneg _ _)
    ⟨1, by rintro _ ⟨_, _, rfl⟩; exact tvProbDist_le_one _ _⟩
theorem reachableFilterError_le_one (N : ℕ) : reachableFilterError Part Q Z P_scheme R N ≤ 1 :=
  sSup_image_le zero_le_one (fun _ _ ↦ tvProbDist_le_one _ _)
theorem tvProbDist_approxFilterUpdate_le_reachableFilterError (N : ℕ)
    {I : InfoSpace Part} (hI : I ∈ ReachableInfoSet Part R) {u : 𝒰} {k : NonemptyObsClass Part}
    (hpos : 0 < infoObsProb Part Q I u k) :
    tvProbDist (approxFilterUpdate Part Q Z P_scheme N k I.belief u)
      (filterUpdate Part Q Z k.1 k.2 I.belief u) ≤ reachableFilterError Part Q Z P_scheme R N :=
  le_csSup ⟨1, by rintro _ ⟨_, _, rfl⟩; exact tvProbDist_le_one _ _⟩ ⟨(I, u, k), ⟨hI, hpos⟩, rfl⟩
/-- Projected filter error bound $\varepsilon_N^\Phi \le \varepsilon_N^\Pi$. -/
theorem reachableFilterError_le_globalProjError
    (hclosed : IsForwardClosedBeliefFamily Part Q Z R) (N : ℕ) :
    reachableFilterError Part Q Z P_scheme R N ≤ globalProjError P_scheme R N :=
  sSup_image_le (globalProjError_nonneg P_scheme R N) fun p ⟨hI, hpos⟩ ↦
    tvProbDist_proj_le_globalProjError P_scheme R N
      (hclosed.2 p.1.obsLabel p.1.belief hI p.2.1 p.2.2 hpos)
/-- Consistency of the projected filter: $\varepsilon_N^\Phi \to 0$ as $N \to \infty$. -/
theorem tendsto_reachableFilterError_zero (hclosed : IsForwardClosedBeliefFamily Part Q Z R)
    (hcons : ReachableProjectionConsistency P_scheme R) :
    Tendsto (reachableFilterError Part Q Z P_scheme R) atTop (𝓝 0) :=
  squeeze_zero (reachableFilterError_nonneg Part Q Z P_scheme R)
    (reachableFilterError_le_globalProjError Part Q Z P_scheme R hclosed)
    ((tendsto_globalProjError_zero_iff P_scheme R).mp hcons)
/-- Classwise total-variation Lipschitz predicate $|v(k, \mu) - v(k, \nu)| \le
L_v\,d_{\mathrm{TV}}(\mu, \nu)$. -/
def IsClasswiseTVLipschitz {Part : ObservablePartition 𝒳 m r} (L_v : ℝ)
    (v : InfoSpace Part → ℝ) : Prop :=
  0 ≤ L_v ∧ ∀ (I₁ I₂ : InfoSpace Part), I₁.obsLabel = I₂.obsLabel →
    |v I₁ - v I₂| ≤ L_v * tvProbDist I₁.belief I₂.belief
/-- Class $\mathrm{Lip}_b(\mathcal{I})$ of bounded Borel measurable functions on $\mathcal{I}$
admitting a common classwise total-variation Lipschitz constant $L_v \ge 0$. -/
structure LipBoundedInfoFn (Part : ObservablePartition 𝒳 m r) where
  /-- Underlying bounded Borel map $v \in B_b(\mathcal{I})$. -/
  toBoundedBorelMap : BoundedBorelMap (InfoSpace Part) ℝ
  /-- Common classwise total-variation Lipschitz constant $L_v$. -/
  lipConst : ℝ
  /-- Proof that $v$ is $L_v$-Lipschitz in total variation on each class component. -/
  isClasswiseTVLipschitz : IsClasswiseTVLipschitz lipConst toBoundedBorelMap
/-- Coercion of `LipBoundedInfoFn` to functions `InfoSpace Part → ℝ`. -/
noncomputable instance instCoeFunLipBoundedInfoFn :
    CoeFun (LipBoundedInfoFn Part) (fun _ ↦ InfoSpace Part → ℝ) where coe v := v.toBoundedBorelMap
theorem LipBoundedInfoFn.lipConst_nonneg {Part : ObservablePartition 𝒳 m r}
    (v : LipBoundedInfoFn Part) : 0 ≤ v.lipConst := v.isClasswiseTVLipschitz.1
theorem LipBoundedInfoFn.measurable {Part : ObservablePartition 𝒳 m r}
    (v : LipBoundedInfoFn Part) : Measurable v := v.toBoundedBorelMap.measurable
theorem LipBoundedInfoFn.abs_sub_le {Part : ObservablePartition 𝒳 m r}
    (v : LipBoundedInfoFn Part) {I₁ I₂ : InfoSpace Part} (h : I₁.obsLabel = I₂.obsLabel) :
    |v I₁ - v I₂| ≤ v.lipConst * tvProbDist I₁.belief I₂.belief :=
  v.isClasswiseTVLipschitz.2 I₁ I₂ h
/-- Pointwise kernel consistency bound $|\int v\,d\mathcal{K}_N(\cdot \mid I, u) -
\int v\,d\mathcal{K}(\cdot \mid I, u)| \le L_v\,\varepsilon_N^\Phi$ for $I \in \mathcal{R}$. -/
theorem abs_integral_approxInfoKernel_sub_le (N : ℕ) {L_v : ℝ} {v : InfoSpace Part → ℝ}
    (hv_meas : Measurable v) (hv_lip : IsClasswiseTVLipschitz L_v v)
    {I : InfoSpace Part} (hI : I ∈ ReachableInfoSet Part R) (u : 𝒰) :
    |∫ I', v I' ∂approxInfoKernel Part Q Z P_scheme N (I, u) -
        ∫ I', v I' ∂infoKernel Part Q Z (I, u)| ≤
      L_v * reachableFilterError Part Q Z P_scheme R N := by
  rw [integral_approxInfoKernel_of_stronglyMeasurable Part Q Z P_scheme N I u
      hv_meas.stronglyMeasurable,
    show ∫ I', v I' ∂infoKernel Part Q Z (I, u) = ∑ k : NonemptyObsClass Part,
        infoObsProb Part Q I u k * v (infoUpdate Part Q Z I u k) from
      integral_finsetSum_dirac_of_stronglyMeasurable Part Q _ I u hv_meas.stronglyMeasurable,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ k : NonemptyObsClass Part,
      |infoObsProb Part Q I u k * v (approxInfoUpdate Part Q Z P_scheme N I u k) -
          infoObsProb Part Q I u k * v (infoUpdate Part Q Z I u k)| ≤
        infoObsProb Part Q I u k * (L_v * reachableFilterError Part Q Z P_scheme R N) := by
    intro k; by_cases h0 : infoObsProb Part Q I u k = 0
    · simp [h0]
    · have hpos := lt_of_le_of_ne (infoObsProb_nonneg Part Q I u k) (Ne.symm h0)
      rw [← mul_sub, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left ((hv_lip.2 _ _ (by simp)).trans
        (mul_le_mul_of_nonneg_left (tvProbDist_approxFilterUpdate_le_reachableFilterError
          Part Q Z P_scheme R N hI hpos) hv_lip.1)) hpos.le
  calc |∑ k : NonemptyObsClass Part,
        (infoObsProb Part Q I u k * v (approxInfoUpdate Part Q Z P_scheme N I u k) -
          infoObsProb Part Q I u k * v (infoUpdate Part Q Z I u k))|
    _ ≤ ∑ k : NonemptyObsClass Part,
          infoObsProb Part Q I u k * (L_v * reachableFilterError Part Q Z P_scheme R N) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)
    _ = L_v * reachableFilterError Part Q Z P_scheme R N := by
        rw [← Finset.sum_mul, sum_infoObsProb_eq_one, one_mul]
/-- Uniform reachable kernel consistency on $\mathrm{Lip}_b(\mathcal{I})$:
$\sup_{I \in \mathcal{R},\, u \in \mathcal{U}} |\int v\,d\mathcal{K}_N - \int v\,d\mathcal{K}|
\le L_v\,\varepsilon_N^\Phi$. -/
theorem sSup_abs_integral_approxInfoKernel_sub_le (N : ℕ) (v : LipBoundedInfoFn Part) :
    sSup ((fun p : InfoSpace Part × 𝒰 ↦
      |∫ I', v I' ∂approxInfoKernel Part Q Z P_scheme N p -
        ∫ I', v I' ∂infoKernel Part Q Z p|) ''
      (ReachableInfoSet Part R ×ˢ (Set.univ : Set 𝒰))) ≤
      v.lipConst * reachableFilterError Part Q Z P_scheme R N :=
  sSup_image_le (mul_nonneg v.lipConst_nonneg (reachableFilterError_nonneg Part Q Z P_scheme R N))
    fun p ⟨hI, _⟩ ↦ abs_integral_approxInfoKernel_sub_le Part Q Z P_scheme R N v.measurable
      v.isClasswiseTVLipschitz hI p.2
end Consistency
end Papers.arxiv_2608_13825
