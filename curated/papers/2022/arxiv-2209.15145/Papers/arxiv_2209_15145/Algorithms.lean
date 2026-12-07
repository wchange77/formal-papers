module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Jung, Georgy Noarov, Ramya
   Ramalingam, Aaron Roth, "Batch Multivalid Conformal Prediction", arXiv:2209.15145 (v1),
   https://arxiv.org/abs/2209.15145. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15145.Defs
public import Papers.arxiv_2209_15145.PinballProgress
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Distributional Guarantees for `BatchGCP` and `BatchMVP`

This module formalizes the distributional optimization, group-conditional validity, quantile
multicalibration-to-marginal coverage transfer, one-round pinball progress, and finite-round
multivalid convergence guarantees for `BatchGCP` and `BatchMVP` from *Batch Multivalid Conformal
Prediction* (`arXiv:2209.15145v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_15145.gcpModel_update_coord`,
  `Papers.arxiv_2209_15145.integrable_gcpModel`,
  `Papers.arxiv_2209_15145.exists_isBatchGCPSolution`: coordinate-patching identity,
  integrability, and existence of an optimal `BatchGCP` parameter vector $\lambda^*$.
* `Papers.arxiv_2209_15145.batchGCP_group_conditional_score_coverage`,
  `Papers.arxiv_2209_15145.batchGCP_group_conditional_score_coverage_of_lipschitz`,
  `Papers.arxiv_2209_15145.batchGCP_group_conditional_predictionSet_coverage`,
  `Papers.arxiv_2209_15145.exists_batchGCP_predictionSet_coverage`: exact group-conditional
  coverage and pinball risk improvement of `BatchGCP`.
* `Papers.arxiv_2209_15145.approxQuantileMulticalibrated_cond_score_bound_of_range_subset`,
  `Papers.arxiv_2209_15145.approxQuantileMulticalibrated_cond_score_bound`,
  `Papers.arxiv_2209_15145.approxQuantileMulticalibrated_predictionSet_bound`: worst-case
  group-and-threshold conditional coverage error bounds from $\alpha$-approximate $q$-quantile
  multicalibration.
* `Papers.arxiv_2209_15145.div_lt_bucketQuantileError_mvpSelectedPair`,
  `Papers.arxiv_2209_15145.batchMVPStep_pinballRisk_le`,
  `Papers.arxiv_2209_15145.batchMVP_convergence`,
  `Papers.arxiv_2209_15145.batchMVP_predictionSet_convergence`: one-round pinball risk reduction
  of at least $\alpha^2 / (32\rho^3)$ and halting convergence of `BatchMVP` within
  $T \le 32\rho^3 / \alpha^2$ rounds.

## Source correspondence

* `BatchGCP` (`alg:simplegroupquantileconditional`, `thm:group-conditional`,
  `main.tex`, lines 499--531 and 939--964):
  `gcpModel_update_coord`, `exists_isBatchGCPSolution`,
  `batchGCP_group_conditional_score_coverage`,
  `batchGCP_group_conditional_score_coverage_of_lipschitz`,
  `batchGCP_group_conditional_predictionSet_coverage`,
  `exists_batchGCP_predictionSet_coverage`.
* Quantile multicalibration coverage transfer
  (`claim:multicalibration-to-marginal-uncertainty-guarantee`, `main.tex`, lines 559--572 and
  968--984): `approxQuantileMulticalibrated_cond_score_bound_of_range_subset`,
  `approxQuantileMulticalibrated_cond_score_bound`,
  `approxQuantileMulticalibrated_predictionSet_bound`.
* `BatchMVP` distributional convergence (`thm:main-multivalid`, `main.tex`, lines 598--615 and
  986--1055): `div_lt_bucketQuantileError_mvpSelectedPair`, `batchMVPStep_pinballRisk_le`,
  `batchMVP_convergence`, `batchMVP_predictionSet_convergence`.

## Formalization Notes

See `Papers/arxiv_2209_15145/Defs.lean` and `README.md#formalization-notes` regarding the
grid-rounding and pinball-argmin update rules formalized in `mvpInitModel` and `batchMVPStep`.
-/

public section

namespace Papers.arxiv_2209_15145

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ### `BatchGCP`: Coordinate patching, optimizer existence, and group-conditional validity -/

section BatchGCPGuarantees

variable {𝒳 𝒴 ι : Type*}

/-- Patching `gcpModel f g lam` on group `g i` by `Δ` shifts coordinate `i` of `lam` by `Δ`. -/
theorem gcpModel_update_coord [Fintype ι] [DecidableEq ι]
    (f : 𝒳 → ℝ) (g : ι → Set 𝒳) (lam : EuclideanSpace ℝ ι) (i : ι) (Δ : ℝ) :
    patchModel (gcpModel f g lam) (g i) Δ =
      gcpModel f g (lam + EuclideanSpace.single i Δ) := by
  ext x
  rw [patchModel_apply, gcpModel_apply, gcpModel_apply, add_assoc]
  congr 1
  have hsum : ∑ j : ι, (lam + EuclideanSpace.single i Δ) j * (g j).indicator (1 : 𝒳 → ℝ) x =
      (∑ j : ι, lam j * (g j).indicator (1 : 𝒳 → ℝ) x) +
        ∑ j : ι, (if j = i then Δ else 0) * (g j).indicator (1 : 𝒳 → ℝ) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.add_apply, PiLp.single_apply, add_mul]
  rw [hsum]
  congr 1
  have hite : (∑ j : ι, (if j = i then Δ else 0) * (g j).indicator (1 : 𝒳 → ℝ) x) =
      Δ * (g i).indicator (1 : 𝒳 → ℝ) x := by
    simp [ite_mul]
  rw [hite]
  by_cases hx : x ∈ g i <;> simp [hx]

/-- Any `BatchGCP` minimizer achieves expected pinball loss at most that of the base model `f`. -/
theorem pinballRisk_le_of_isBatchGCPSolution [MeasurableSpace 𝒳] [Fintype ι]
    {𝒮 : Measure (𝒳 × ℝ)} {q : ℝ} {f : 𝒳 → ℝ} {g : ι → Set 𝒳}
    {lamStar : EuclideanSpace ℝ ι} (hsol : IsBatchGCPSolution 𝒮 q f g lamStar) :
    pinballRisk 𝒮 q (gcpModel f g lamStar) ≤ pinballRisk 𝒮 q f := by
  simpa only [gcpModel_zero] using isBatchGCPSolution_iff.mp hsol 0

/-- Feature-projection integrability of `gcpModel f g lam` whenever `f` is integrable and each
group `g i` is measurable. -/
theorem integrable_gcpModel [MeasurableSpace 𝒳] [Fintype ι]
    {𝒮 : Measure (𝒳 × ℝ)} [IsFiniteMeasure 𝒮]
    {f : 𝒳 → ℝ} (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) 𝒮)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    (lam : EuclideanSpace ℝ ι) :
    Integrable (fun p : 𝒳 × ℝ ↦ gcpModel f g lam p.1) 𝒮 := by
  have hsum_int : Integrable
      (fun p : 𝒳 × ℝ ↦ ∑ i : ι, lam i * (g i).indicator (1 : 𝒳 → ℝ) p.1) 𝒮 := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hm : Measurable (fun p : 𝒳 × ℝ ↦ lam i * (g i).indicator (1 : 𝒳 → ℝ) p.1) :=
      measurable_const.mul ((measurable_const.indicator (hg i)).comp measurable_fst)
    refine Integrable.of_bound hm.aestronglyMeasurable |lam i| (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p.1 ∈ g i <;> simp [hp]
  exact (hf_int.add hsum_int).congr
    (Eventually.of_forall fun p ↦ (gcpModel_apply f g lam p.1).symm)

private lemma gcpModel_mem_Icc [Fintype ι] {f : 𝒳 → ℝ} {a b : ℝ}
    (hf_mem : ∀ x, f x ∈ Set.Icc a b) (g : ι → Set 𝒳) (lam : EuclideanSpace ℝ ι) (x : 𝒳) :
    gcpModel f g lam x ∈
      Set.Icc (a - ∑ i : ι, |lam i|) (b + ∑ i : ι, |lam i|) := by
  rw [gcpModel_apply]
  have habs : |∑ i : ι, lam i * (g i).indicator (1 : 𝒳 → ℝ) x| ≤ ∑ i : ι, |lam i| := by
    calc |∑ i : ι, lam i * (g i).indicator (1 : 𝒳 → ℝ) x|
        ≤ ∑ i : ι, |lam i * (g i).indicator (1 : 𝒳 → ℝ) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, |lam i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hx : x ∈ g i <;> simp [hx]
  have hbounds := abs_le.mp habs
  exact ⟨by linarith [(hf_mem x).1], by linarith [(hf_mem x).2]⟩

private lemma pinballLoss_ge_min_mul_abs (q τ s : ℝ) :
    min q (1 - q) * |τ - s| ≤ ProbabilityTheory.pinballLoss q s τ := by
  rw [ProbabilityTheory.pinballLoss_eq_ite]
  split_ifs with hlt
  · have hnn : 0 ≤ τ - s := sub_nonneg.mpr hlt.le
    rw [abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hnn
  · have hle : τ ≤ s := not_lt.mp hlt
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hle)

/-- Existence of an optimal `BatchGCP` solution $\lambda^* \in \mathbb{R}^\iota$ minimizing
expected pinball loss for any bounded measurable base predictor $f : \mathcal{X} \to [a, b]$,
measurable finite group collection $g : \iota \to \mathrm{Set}\,\mathcal{X}$, $q \in [0, 1]$,
and finite measure $\mathcal{S}$ supported on $\mathcal{X} \times [0, 1]$. -/
theorem exists_isBatchGCPSolution [MeasurableSpace 𝒳] [Fintype ι]
    (𝒮 : Measure (𝒳 × ℝ)) [IsFiniteMeasure 𝒮]
    (hsupp : 𝒮 (Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ) = 0)
    {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : 𝒳 → ℝ} (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc a b)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) :
    ∃ lamStar : EuclideanSpace ℝ ι, IsBatchGCPSolution 𝒮 q f g lamStar := by
  classical
  have hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) 𝒮 := integrable_fst_of_mem_Icc hf hf_mem
  have hs_int : Integrable Prod.snd 𝒮 := integrable_snd_of_supp_Icc hsupp
  have hae_s : ∀ᵐ p ∂𝒮, p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hp ↦ Set.mem_prod.mpr ⟨trivial, hp⟩) hsupp
  rcases eq_or_lt_of_le hq0 with rfl | hq0_lt
  · let c0 : ℝ := -(max 0 b)
    let lamStar : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ c0)
    refine ⟨lamStar, isBatchGCPSolution_iff.mpr fun lam ↦ ?_⟩
    rw [pinballRisk_def, pinballRisk_def]
    refine integral_mono_ae
      (integrable_pinballLoss 0 (integrable_gcpModel hf_int hg lamStar) hs_int)
      (integrable_pinballLoss 0 (integrable_gcpModel hf_int hg lam) hs_int) ?_
    filter_upwards [hae_s] with p hp
    by_cases hex : ∃ i : ι, p.1 ∈ g i
    · rcases hex with ⟨i₀, hi₀⟩
      have hc0_nonpos : c0 ≤ 0 := neg_nonpos.mpr (le_max_left 0 b)
      have hsum_le : ∑ i : ι, lamStar i * (g i).indicator (1 : 𝒳 → ℝ) p.1 ≤ c0 := by
        calc ∑ i : ι, lamStar i * (g i).indicator (1 : 𝒳 → ℝ) p.1
            = c0 + ∑ i ∈ Finset.univ.erase i₀, c0 * (g i).indicator (1 : 𝒳 → ℝ) p.1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
              simp [lamStar, hi₀]
          _ ≤ c0 + 0 := by
              refine add_le_add le_rfl (Finset.sum_nonpos fun i _ ↦ ?_)
              by_cases hxi : p.1 ∈ g i
              · simp [hxi, hc0_nonpos]
              · simp [hxi]
          _ = c0 := add_zero c0
      have hle_s : gcpModel f g lamStar p.1 ≤ p.2 := by
        have hfb : f p.1 ≤ b := (hf_mem p.1).2
        have hcb : c0 ≤ -b := neg_le_neg (le_max_right 0 b)
        have hmod : gcpModel f g lamStar p.1 ≤ 0 := by
          rw [gcpModel_apply]; linarith
        exact hmod.trans hp.1
      have hloss0 : ProbabilityTheory.pinballLoss 0 p.2 (gcpModel f g lamStar p.1) = 0 := by
        rw [ProbabilityTheory.pinballLoss_eq_ite]
        split_ifs with hlt
        · exact absurd hle_s (not_le_of_gt hlt)
        · simp
      rw [hloss0]
      exact ProbabilityTheory.pinballLoss_nonneg ⟨le_rfl, zero_le_one⟩ _ _
    · push Not at hex
      have heq : gcpModel f g lamStar p.1 = gcpModel f g lam p.1 := by
        simp [gcpModel_apply, hex]
      rw [heq]
  · rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
    · let c1 : ℝ := max 0 (1 - a)
      let lamStar : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ c1)
      refine ⟨lamStar, isBatchGCPSolution_iff.mpr fun lam ↦ ?_⟩
      rw [pinballRisk_def, pinballRisk_def]
      refine integral_mono_ae
        (integrable_pinballLoss 1 (integrable_gcpModel hf_int hg lamStar) hs_int)
        (integrable_pinballLoss 1 (integrable_gcpModel hf_int hg lam) hs_int) ?_
      filter_upwards [hae_s] with p hp
      by_cases hex : ∃ i : ι, p.1 ∈ g i
      · rcases hex with ⟨i₀, hi₀⟩
        have hc1_nonneg : 0 ≤ c1 := le_max_left 0 (1 - a)
        have hsum_ge : c1 ≤ ∑ i : ι, lamStar i * (g i).indicator (1 : 𝒳 → ℝ) p.1 := by
          calc c1 = c1 + 0 := (add_zero c1).symm
            _ ≤ c1 + ∑ i ∈ Finset.univ.erase i₀, c1 * (g i).indicator (1 : 𝒳 → ℝ) p.1 := by
                refine add_le_add le_rfl (Finset.sum_nonneg fun i _ ↦ ?_)
                by_cases hxi : p.1 ∈ g i <;> simp [hxi, hc1_nonneg]
            _ = ∑ i : ι, lamStar i * (g i).indicator (1 : 𝒳 → ℝ) p.1 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
                simp [lamStar, hi₀]
        have hge_s : p.2 ≤ gcpModel f g lamStar p.1 := by
          have hfa : a ≤ f p.1 := (hf_mem p.1).1
          have hca : 1 - a ≤ c1 := le_max_right 0 (1 - a)
          have hmod : 1 ≤ gcpModel f g lamStar p.1 := by
            rw [gcpModel_apply]; linarith
          exact hp.2.trans hmod
        have hloss0 : ProbabilityTheory.pinballLoss 1 p.2 (gcpModel f g lamStar p.1) = 0 := by
          rw [ProbabilityTheory.pinballLoss_eq_ite]
          split_ifs with hlt
          · simp
          · have heq : p.2 = gcpModel f g lamStar p.1 := le_antisymm hge_s (not_lt.mp hlt)
            simp [heq]
        rw [hloss0]
        exact ProbabilityTheory.pinballLoss_nonneg ⟨zero_le_one, le_rfl⟩ _ _
      · push Not at hex
        have heq : gcpModel f g lamStar p.1 = gcpModel f g lam p.1 := by
          simp [gcpModel_apply, hex]
        rw [heq]
    · let atom : (ι → Bool) → Set 𝒳 := fun σ ↦ ⋂ i : ι, if σ i then g i else (g i)ᶜ
      let sigOf : 𝒳 → (ι → Bool) := fun x i ↦ decide (x ∈ g i)
      have hatom_meas : ∀ σ : ι → Bool, MeasurableSet (atom σ) := fun σ ↦
        MeasurableSet.iInter fun i ↦ by split_ifs <;> [exact hg i; exact (hg i).compl]
      have hmem_atom_iff : ∀ (σ : ι → Bool) (x : 𝒳), x ∈ atom σ ↔ σ = sigOf x := by
        intro σ x
        simp only [atom, Set.mem_iInter, funext_iff, sigOf]
        refine forall_congr' fun i ↦ ?_
        cases σ i <;> simp
      let P : Finset (ι → Bool) :=
        Finset.univ.filter fun σ : ι → Bool ↦ 𝒮 (atom σ ×ˢ Set.univ) ≠ 0
      let Φ : EuclideanSpace ℝ ι →ₗ[ℝ] (P → ℝ) :=
        { toFun := fun lam σ ↦ ∑ i : ι, if σ.1 i then lam i else 0
          map_add' := fun lam₁ lam₂ ↦ by
            ext σ
            simp only [Pi.add_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
          map_smul' := fun r lam ↦ by
            ext σ
            simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring }
      let J : (P → ℝ) → ℝ := fun c ↦
        ∑ σ : P, ∫ p in atom σ.1 ×ˢ Set.univ,
          ProbabilityTheory.pinballLoss q p.2 (f p.1 + c σ) ∂𝒮
      have hshift_int : ∀ d : ℝ,
          Integrable (fun p : 𝒳 × ℝ ↦ ProbabilityTheory.pinballLoss q p.2 (f p.1 + d)) 𝒮 :=
        fun d ↦ by
          have hd : Integrable (fun p : 𝒳 × ℝ ↦ (fun x ↦ f x + d) p.1) 𝒮 :=
            (hf_int.add (integrable_const d)).congr (Eventually.of_forall fun _ ↦ rfl)
          exact integrable_pinballLoss q (f := fun x ↦ f x + d) hd hs_int
      have hrisk_eq_J : ∀ lam : EuclideanSpace ℝ ι,
          pinballRisk 𝒮 q (gcpModel f g lam) = J (Φ lam) := by
        intro lam
        have hL_int := integrable_pinballLoss q (integrable_gcpModel hf_int hg lam) hs_int
        have hpt : (fun p : 𝒳 × ℝ ↦
              ProbabilityTheory.pinballLoss q p.2 (gcpModel f g lam p.1)) =
            fun p : 𝒳 × ℝ ↦ ∑ σ : ι → Bool,
              (atom σ ×ˢ (Set.univ : Set ℝ)).indicator
                (fun z : 𝒳 × ℝ ↦
                  ProbabilityTheory.pinballLoss q z.2 (gcpModel f g lam z.1)) p := by
          ext p
          symm
          rw [Finset.sum_eq_single (sigOf p.1)]
          · have hp_mem : p ∈ atom (sigOf p.1) ×ˢ (Set.univ : Set ℝ) :=
              ⟨(hmem_atom_iff (sigOf p.1) p.1).mpr rfl, trivial⟩
            simp [hp_mem]
          · intro σ _ hne
            have hp_not : p ∉ atom σ ×ˢ (Set.univ : Set ℝ) := fun hp ↦
              hne ((hmem_atom_iff σ p.1).mp hp.1)
            simp [hp_not]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [pinballRisk_def, hpt, integral_finsetSum Finset.univ fun σ _ ↦
          hL_int.indicator ((hatom_meas σ).prod MeasurableSet.univ)]
        have hfilter : (∑ σ : ι → Bool, ∫ p,
              (atom σ ×ˢ (Set.univ : Set ℝ)).indicator
                (fun z : 𝒳 × ℝ ↦
                  ProbabilityTheory.pinballLoss q z.2 (gcpModel f g lam z.1)) p ∂𝒮) =
            ∑ σ ∈ P, ∫ p in atom σ ×ˢ Set.univ,
              ProbabilityTheory.pinballLoss q p.2 (gcpModel f g lam p.1) ∂𝒮 := by
          have hind_eq : ∀ σ : ι → Bool,
              (∫ p, (atom σ ×ˢ (Set.univ : Set ℝ)).indicator
                (fun z : 𝒳 × ℝ ↦
                  ProbabilityTheory.pinballLoss q z.2 (gcpModel f g lam z.1)) p ∂𝒮) =
              ∫ p in atom σ ×ˢ Set.univ,
                ProbabilityTheory.pinballLoss q p.2 (gcpModel f g lam p.1) ∂𝒮 := fun σ ↦
            integral_indicator ((hatom_meas σ).prod MeasurableSet.univ)
          simp_rw [hind_eq]
          symm
          refine Finset.sum_subset (Finset.subset_univ P) fun σ _ hnotP ↦ ?_
          have h0 : 𝒮 (atom σ ×ˢ Set.univ) = 0 := by
            simpa [P] using hnotP
          simp [Measure.restrict_eq_zero.mpr h0]
        rw [hfilter, ← Finset.sum_coe_sort P]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        refine setIntegral_congr_fun ((hatom_meas σ.1).prod MeasurableSet.univ) fun p hp ↦ ?_
        have hsig : σ.1 = sigOf p.1 := (hmem_atom_iff σ.1 p.1).mp hp.1
        have hmod : gcpModel f g lam p.1 = f p.1 + Φ lam σ := by
          rw [gcpModel_apply]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hxi : p.1 ∈ g i <;> simp [hsig, sigOf, hxi]
        simp only [hmod]
      by_cases hP : P.Nonempty
      · have _ : Nonempty P := Finset.Nonempty.coe_sort hP
        have hJ_cont : Continuous J := by
          refine continuous_finsetSum Finset.univ fun σ _ ↦ ?_
          rw [Metric.continuous_iff]
          intro c₁ ε hε
          let C : ℝ := 𝒮.real (atom σ.1 ×ˢ Set.univ) + 1
          have hC_pos : 0 < C := by dsimp [C]; positivity
          refine ⟨ε / C, div_pos hε hC_pos, fun c₂ hc₂ ↦ ?_⟩
          rw [Real.dist_eq]
          rw [dist_pi_lt_iff (div_pos hε hC_pos)] at hc₂
          have hc₂_σ := hc₂ σ
          rw [Real.dist_eq] at hc₂_σ
          rw [← integral_sub (hshift_int (c₂ σ)).restrict (hshift_int (c₁ σ)).restrict]
          have hnorm_le := norm_integral_le_integral_norm
            (μ := 𝒮.restrict (atom σ.1 ×ˢ Set.univ))
            (fun p : 𝒳 × ℝ ↦
              ProbabilityTheory.pinballLoss q p.2 (f p.1 + c₂ σ) -
                ProbabilityTheory.pinballLoss q p.2 (f p.1 + c₁ σ))
          have hpt_lip : ∀ p : 𝒳 × ℝ,
              ‖ProbabilityTheory.pinballLoss q p.2 (f p.1 + c₂ σ) -
                  ProbabilityTheory.pinballLoss q p.2 (f p.1 + c₁ σ)‖ ≤
                |c₂ σ - c₁ σ| := by
            intro p
            rw [Real.norm_eq_abs]
            calc |ProbabilityTheory.pinballLoss q p.2 (f p.1 + c₂ σ) -
                    ProbabilityTheory.pinballLoss q p.2 (f p.1 + c₁ σ)|
                ≤ max q (1 - q) * |(f p.1 + c₂ σ) - (f p.1 + c₁ σ)| :=
                  ProbabilityTheory.abs_pinballLoss_sub_le ⟨hq0, hq1⟩ _ _ _
              _ = max q (1 - q) * |c₂ σ - c₁ σ| := by
                  rw [show (f p.1 + c₂ σ) - (f p.1 + c₁ σ) = c₂ σ - c₁ σ by ring]
              _ ≤ 1 * |c₂ σ - c₁ σ| :=
                  mul_le_mul_of_nonneg_right
                    (max_le hq1 (by linarith)) (abs_nonneg _)
              _ = |c₂ σ - c₁ σ| := one_mul _
          have hint_le : (∫ p in atom σ.1 ×ˢ Set.univ,
              ‖ProbabilityTheory.pinballLoss q p.2 (f p.1 + c₂ σ) -
                  ProbabilityTheory.pinballLoss q p.2 (f p.1 + c₁ σ)‖ ∂𝒮) ≤
              𝒮.real (atom σ.1 ×ˢ Set.univ) * |c₂ σ - c₁ σ| := by
            calc (∫ p in atom σ.1 ×ˢ Set.univ,
                  ‖ProbabilityTheory.pinballLoss q p.2 (f p.1 + c₂ σ) -
                      ProbabilityTheory.pinballLoss q p.2 (f p.1 + c₁ σ)‖ ∂𝒮)
                ≤ ∫ _ in atom σ.1 ×ˢ Set.univ, |c₂ σ - c₁ σ| ∂𝒮 :=
                  integral_mono
                    ((hshift_int (c₂ σ)).restrict.sub (hshift_int (c₁ σ)).restrict).norm
                    (integrable_const _) hpt_lip
              _ = 𝒮.real (atom σ.1 ×ˢ Set.univ) * |c₂ σ - c₁ σ| := by
                  rw [setIntegral_const, smul_eq_mul]
          rw [← Real.norm_eq_abs]
          calc ‖∫ p in atom σ.1 ×ˢ Set.univ,
                (ProbabilityTheory.pinballLoss q p.2 (f p.1 + c₂ σ) -
                  ProbabilityTheory.pinballLoss q p.2 (f p.1 + c₁ σ)) ∂𝒮‖
              ≤ 𝒮.real (atom σ.1 ×ˢ Set.univ) * |c₂ σ - c₁ σ| := hnorm_le.trans hint_le
            _ ≤ C * |c₂ σ - c₁ σ| :=
                mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _)
            _ < C * (ε / C) := mul_lt_mul_of_pos_left hc₂_σ hC_pos
            _ = ε := mul_div_cancel₀ ε hC_pos.ne'
        let γ : ℝ := min q (1 - q)
        have hγ_pos : 0 < γ := lt_min hq0_lt (sub_pos.mpr hq1_lt)
        let pMin : ℝ := Finset.univ.inf' Finset.univ_nonempty
          (fun σ : P ↦ 𝒮.real (atom σ.1 ×ˢ Set.univ))
        have hpMin_pos : 0 < pMin := by
          rw [Finset.lt_inf'_iff]
          intro σ _
          have hne0 : 𝒮 (atom σ.1 ×ˢ Set.univ) ≠ 0 := (Finset.mem_filter.mp σ.2).2
          exact ENNReal.toReal_pos hne0 (measure_ne_top 𝒮 _)
        have hJ0_nonneg : 0 ≤ J 0 :=
          Finset.sum_nonneg fun σ _ ↦
            integral_nonneg fun p ↦ ProbabilityTheory.pinballLoss_nonneg ⟨hq0, hq1⟩ _ _
        let M : ℝ := max |a| |b| + 1
        let R : ℝ := J 0 / (pMin * γ) + M
        have hR_nonneg : 0 ≤ R := by dsimp [R, M]; positivity
        have hS_closed : IsClosed (LinearMap.range Φ : Set (P → ℝ)) :=
          Submodule.isClosed_of_finiteDimensional (LinearMap.range Φ)
        let K : Set (P → ℝ) := (LinearMap.range Φ : Set (P → ℝ)) ∩ Metric.closedBall 0 R
        have hK_comp : IsCompact K :=
          (isCompact_closedBall (0 : P → ℝ) R).inter_left hS_closed
        have h0_mem_K : (0 : P → ℝ) ∈ K :=
          ⟨⟨0, map_zero Φ⟩, Metric.mem_closedBall_self hR_nonneg⟩
        rcases hK_comp.exists_isMinOn ⟨0, h0_mem_K⟩ hJ_cont.continuousOn with
          ⟨cStar, hcStar_K, hcStar_min⟩
        have hcStar_le_J0 : J cStar ≤ J 0 := hcStar_min h0_mem_K
        rcases hcStar_K.1 with ⟨lamStar, hΦ_lamStar⟩
        refine ⟨lamStar, isBatchGCPSolution_iff.mpr fun lam ↦ ?_⟩
        rw [hrisk_eq_J lamStar, hrisk_eq_J lam, hΦ_lamStar]
        by_cases hball : Φ lam ∈ Metric.closedBall (0 : P → ℝ) R
        · exact hcStar_min ⟨⟨lam, rfl⟩, hball⟩
        · have hnorm_gt : R < ‖Φ lam‖ := by
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hball
            exact hball
          have hex_coord : ∃ σ₀ : P, R < |Φ lam σ₀| := by
            by_contra hall
            push Not at hall
            have hle : ‖Φ lam‖ ≤ R :=
              (pi_norm_le_iff_of_nonneg hR_nonneg).mpr fun σ ↦ by
                simpa only [Real.norm_eq_abs] using hall σ
            linarith
          rcases hex_coord with ⟨σ₀, hσ₀⟩
          have hterm_le_J : (∫ p in atom σ₀.1 ×ˢ Set.univ,
              ProbabilityTheory.pinballLoss q p.2 (f p.1 + Φ lam σ₀) ∂𝒮) ≤ J (Φ lam) := by
            dsimp only [J]
            exact Finset.single_le_sum
              (f := fun σ : P ↦
                ∫ p in atom σ.1 ×ˢ Set.univ,
                  ProbabilityTheory.pinballLoss q p.2 (f p.1 + Φ lam σ) ∂𝒮)
              (fun σ _ ↦
                integral_nonneg fun p ↦ ProbabilityTheory.pinballLoss_nonneg ⟨hq0, hq1⟩ _ _)
              (Finset.mem_univ σ₀)
          have hae_atom : ∀ᵐ p ∂𝒮.restrict (atom σ₀.1 ×ˢ Set.univ),
              J 0 / pMin ≤ ProbabilityTheory.pinballLoss q p.2 (f p.1 + Φ lam σ₀) := by
            filter_upwards [ae_restrict_of_ae hae_s] with p hp
            have hfp_abs : |f p.1| ≤ max |a| |b| := by
              rcases le_or_gt 0 (f p.1) with hnn | hneg
              · rw [abs_of_nonneg hnn]
                exact (hf_mem p.1).2.trans ((le_abs_self b).trans (le_max_right _ _))
              · rw [abs_of_neg hneg]
                have : -f p.1 ≤ -a := by linarith [(hf_mem p.1).1]
                exact this.trans ((neg_le_abs a).trans (le_max_left _ _))
            have hps_abs : |p.2| ≤ 1 := by
              rw [abs_of_nonneg hp.1]; exact hp.2
            have hus_le : |f p.1 - p.2| ≤ M := by
              calc |f p.1 - p.2| ≤ |f p.1| + |p.2| := abs_sub _ _
                _ ≤ max |a| |b| + 1 := add_le_add hfp_abs hps_abs
            have hdiff_ge : R - M ≤ |(f p.1 + Φ lam σ₀) - p.2| := by
              have htri : |Φ lam σ₀| ≤ |(f p.1 + Φ lam σ₀) - p.2| + |f p.1 - p.2| := by
                have := abs_add_le ((f p.1 + Φ lam σ₀) - p.2) (p.2 - f p.1)
                rw [show ((f p.1 + Φ lam σ₀) - p.2) + (p.2 - f p.1) = Φ lam σ₀ by ring,
                  abs_sub_comm p.2 (f p.1)] at this
                exact this
              linarith
            calc J 0 / pMin
                = γ * (R - M) := by
                  dsimp [R]
                  field_simp [hpMin_pos.ne', hγ_pos.ne']
                  ring
              _ ≤ γ * |(f p.1 + Φ lam σ₀) - p.2| :=
                  mul_le_mul_of_nonneg_left hdiff_ge hγ_pos.le
              _ ≤ ProbabilityTheory.pinballLoss q p.2 (f p.1 + Φ lam σ₀) :=
                  pinballLoss_ge_min_mul_abs q _ _
          have hint_ge : J 0 ≤ ∫ p in atom σ₀.1 ×ˢ Set.univ,
              ProbabilityTheory.pinballLoss q p.2 (f p.1 + Φ lam σ₀) ∂𝒮 := by
            have hpMin_le : pMin ≤ 𝒮.real (atom σ₀.1 ×ˢ Set.univ) :=
              Finset.inf'_le _ (Finset.mem_univ σ₀)
            calc J 0 = pMin * (J 0 / pMin) := by field_simp [hpMin_pos.ne']
              _ ≤ 𝒮.real (atom σ₀.1 ×ˢ Set.univ) * (J 0 / pMin) :=
                  mul_le_mul_of_nonneg_right hpMin_le (div_nonneg hJ0_nonneg hpMin_pos.le)
              _ = ∫ _ in atom σ₀.1 ×ˢ Set.univ, (J 0 / pMin) ∂𝒮 := by
                  rw [setIntegral_const, smul_eq_mul]
              _ ≤ ∫ p in atom σ₀.1 ×ˢ Set.univ,
                  ProbabilityTheory.pinballLoss q p.2 (f p.1 + Φ lam σ₀) ∂𝒮 :=
                  integral_mono_ae (integrable_const _) (hshift_int (Φ lam σ₀)).restrict hae_atom
          exact hcStar_le_J0.trans (hint_ge.trans hterm_le_J)
      · refine ⟨0, isBatchGCPSolution_iff.mpr fun lam ↦ ?_⟩
        have hJ_eq0 : ∀ c : P → ℝ, J c = 0 := fun c ↦ by
          dsimp [J]
          exact Finset.sum_eq_zero fun σ _ ↦ False.elim (hP ⟨σ.1, σ.2⟩)
        rw [hrisk_eq_J 0, hrisk_eq_J lam, hJ_eq0, hJ_eq0]

/-- Group-conditional score coverage and expected pinball risk improvement of `BatchGCP` under a
continuous unit-interval score kernel $\kappa_{\mathcal{S}}$ (without requiring Lipschitzness). -/
theorem batchGCP_group_conditional_score_coverage [MeasurableSpace 𝒳] [Fintype ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) (μ𝒳 ⊗ₘ κ𝒮))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q : ℝ} {lamStar : EuclideanSpace ℝ ι}
    (hsol : IsBatchGCPSolution (μ𝒳 ⊗ₘ κ𝒮) q f g lamStar) :
    (∀ i : ι, μ𝒳 (g i) ≠ 0 →
      ((μ𝒳 ⊗ₘ κ𝒮)[|g i ×ˢ Set.univ]).real
        {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStar p.1} = q) ∧
      pinballRisk (μ𝒳 ⊗ₘ κ𝒮) q (gcpModel f g lamStar) ≤
        pinballRisk (μ𝒳 ⊗ₘ κ𝒮) q f := by
  classical
  refine ⟨fun i hgi0 ↦ ?_, pinballRisk_le_of_isBatchGCPSolution hsol⟩
  let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  let fHat : 𝒳 → ℝ := gcpModel f g lamStar
  have hfHat_meas : Measurable fHat := measurable_gcpModel hf hg lamStar
  have hfHat_int : Integrable (fun p : 𝒳 × ℝ ↦ fHat p.1) 𝒮 :=
    integrable_gcpModel hf_int hg lamStar
  have hs_int : Integrable Prod.snd 𝒮 :=
    integrable_snd_of_supp_Icc (supp_Icc_compProd μ𝒳 hcont)
  have hS_ne0 : 𝒮 (g i ×ˢ Set.univ) ≠ 0 := by
    rwa [compProd_prod_univ μ𝒳 κ𝒮 (hg i)]
  have hS_pos : 0 < 𝒮.real (g i ×ˢ Set.univ) :=
    ENNReal.toReal_pos hS_ne0 (measure_ne_top 𝒮 _)
  let _ : IsProbabilityMeasure (μ𝒳[|g i]) := cond_isProbabilityMeasure hgi0
  let _ : IsProbabilityMeasure (𝒮[|g i ×ˢ Set.univ]) := cond_isProbabilityMeasure hS_ne0
  have hinv_ne_top : (𝒮 (g i ×ˢ Set.univ))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hS_ne0
  have hfHat_int_c : Integrable (fun p : 𝒳 × ℝ ↦ fHat p.1) (𝒮[|g i ×ˢ Set.univ]) :=
    hfHat_int.restrict.smul_measure hinv_ne_top
  have hs_int_c : Integrable Prod.snd (𝒮[|g i ×ˢ Set.univ]) :=
    hs_int.restrict.smul_measure hinv_ne_top
  let H : ℝ → ℝ := fun τ ↦
    (𝒮[|g i ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ fHat p.1 + τ}
  have hH_cont : Continuous H := by
    have hcond := cond_compProd_univ_eq μ𝒳 κ𝒮 (hg i)
    have heq : H = fun τ ↦ ((μ𝒳[|g i]) ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ fHat p.1 + τ} := by
      ext τ; dsimp [H, 𝒮]; rw [hcond]
    rw [heq]
    exact continuous_shiftedScoreCDF (μ𝒳[|g i]) hcont hfHat_meas
  have hopt_int : ∀ Δ : ℝ, Δ * q ≤ ∫ τ in (0 : ℝ)..Δ, H τ := by
    intro Δ
    have hmin_Δ : 0 ≤ pinballRisk 𝒮 q (patchModel fHat (g i) Δ) - pinballRisk 𝒮 q fHat := by
      rw [gcpModel_update_coord f g lamStar i Δ]
      exact sub_nonneg.mpr (isBatchGCPSolution_iff.mp hsol _)
    rw [pinballRisk_patchModel_sub_eq q (hg i) Δ hfHat_int hs_int,
      pinballRisk_add_const_sub_eq q hfHat_meas hfHat_int_c hs_int_c Δ] at hmin_Δ
    have hnn := nonneg_of_mul_nonneg_right hmin_Δ hS_pos
    linarith
  have hH0_eq : H 0 = (𝒮[|g i ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ fHat p.1} := by
    simp [H]
  rw [← hH0_eq]
  rcases lt_trichotomy (H 0) q with hlt | heq | hgt
  · exfalso
    let mid : ℝ := (H 0 + q) / 2
    have hmid_gt : H 0 < mid := by dsimp [mid]; linarith
    have hmid_lt : mid < q := by dsimp [mid]; linarith
    have hnhds : {τ : ℝ | H τ < mid} ∈ 𝓝 (0 : ℝ) :=
      hH_cont.continuousAt (gt_mem_nhds hmid_gt)
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    have hint_le : (∫ τ in (0 : ℝ)..δ, H τ) ≤ δ * mid := by
      have hsub : ∀ τ ∈ Set.Icc (0 : ℝ) δ, H τ ≤ mid := by
        intro τ hτ
        have hmem_ball : τ ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
          dsimp [δ] at hτ
          linarith [hτ.2]
        exact (hball hmem_ball).le
      calc (∫ τ in (0 : ℝ)..δ, H τ)
          ≤ ∫ _ in (0 : ℝ)..δ, mid :=
            intervalIntegral.integral_mono_on hδ_pos.le (hH_cont.intervalIntegrable 0 δ)
              intervalIntegrable_const hsub
        _ = δ * mid := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hlo := hopt_int δ
    nlinarith
  · exact heq
  · exfalso
    let mid : ℝ := (H 0 + q) / 2
    have hmid_lt : mid < H 0 := by dsimp [mid]; linarith
    have hmid_gt : q < mid := by dsimp [mid]; linarith
    have hnhds : {τ : ℝ | mid < H τ} ∈ 𝓝 (0 : ℝ) :=
      hH_cont.continuousAt (lt_mem_nhds hmid_lt)
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    have hint_ge : δ * mid ≤ ∫ τ in (-δ)..(0 : ℝ), H τ := by
      have hsub : ∀ τ ∈ Set.Icc (-δ) (0 : ℝ), mid ≤ H τ := by
        intro τ hτ
        have hmem_ball : τ ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hτ.2]
          dsimp [δ] at hτ
          linarith [hτ.1]
        exact (hball hmem_ball).le
      calc δ * mid
          = ∫ _ in (-δ)..(0 : ℝ), mid := by
            rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, neg_neg]
        _ ≤ ∫ τ in (-δ)..(0 : ℝ), H τ :=
            intervalIntegral.integral_mono_on (neg_nonpos.mpr hδ_pos.le)
              intervalIntegrable_const (hH_cont.intervalIntegrable (-δ) 0) hsub
    have hlo := hopt_int (-δ)
    rw [intervalIntegral.integral_symm (-δ) 0] at hlo
    nlinarith

/-- Group-conditional score coverage of `BatchGCP` proved directly by the region-patching
contradiction argument under $\rho$-Lipschitz conditional score distributions and bounded $f$. -/
theorem batchGCP_group_conditional_score_coverage_of_lipschitz [MeasurableSpace 𝒳] [Fintype ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ)
    {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : 𝒳 → ℝ} (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc a b)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {lamStar : EuclideanSpace ℝ ι}
    (hsol : IsBatchGCPSolution (μ𝒳 ⊗ₘ κ𝒮) q f g lamStar) :
    (∀ i : ι, μ𝒳 (g i) ≠ 0 →
      ((μ𝒳 ⊗ₘ κ𝒮)[|g i ×ˢ Set.univ]).real
        {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStar p.1} = q) ∧
      pinballRisk (μ𝒳 ⊗ₘ κ𝒮) q (gcpModel f g lamStar) ≤
        pinballRisk (μ𝒳 ⊗ₘ κ𝒮) q f := by
  classical
  refine ⟨fun i hgi0 ↦ ?_, pinballRisk_le_of_isBatchGCPSolution hsol⟩
  let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  let fHat : 𝒳 → ℝ := gcpModel f g lamStar
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (one_le_of_isLipschitzScoreKernel μ𝒳 hcont hL)
  have hfHat_meas : Measurable fHat := measurable_gcpModel hf hg lamStar
  have hfHat_int : Integrable (fun p : 𝒳 × ℝ ↦ fHat p.1) 𝒮 :=
    integrable_gcpModel (integrable_fst_of_mem_Icc hf hf_mem) hg lamStar
  have hs_int : Integrable Prod.snd 𝒮 :=
    integrable_snd_of_supp_Icc (supp_Icc_compProd μ𝒳 hcont)
  rcases exists_shift_quantile_cond_compProd μ𝒳 hcont hq0 hq1 (hg i) hgi0 hfHat_meas
      (fun x _ ↦ gcpModel_mem_Icc hf_mem g lamStar x) with ⟨Δ, _, hcons⟩
  let errSq : ℝ := 𝒮.real (g i ×ˢ Set.univ) *
    ((𝒮[|g i ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ fHat p.1} - q) ^ 2
  have hpatch_le : pinballRisk 𝒮 q (patchModel fHat (g i) Δ) ≤
      pinballRisk 𝒮 q fHat - errSq / (2 * ρ) :=
    pinballRisk_patchModel_le (hg i) hfHat_meas hfHat_int hs_int hρ le_rfl
      (fun _ ↦ isLipschitzShiftedScore_cond_compProd μ𝒳 hcont hL (hg i) hgi0)
      (fun _ ↦ hcons)
  rw [gcpModel_update_coord f g lamStar i Δ] at hpatch_le
  have hopt : pinballRisk 𝒮 q fHat ≤
      pinballRisk 𝒮 q (gcpModel f g (lamStar + EuclideanSpace.single i Δ)) :=
    isBatchGCPSolution_iff.mp hsol _
  have herr_le0 : errSq ≤ 0 := by
    have hdiv_le0 : errSq / (2 * ρ) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_left
      (by rwa [div_eq_mul_inv] at hdiv_le0) (inv_pos.mpr (by positivity))
  have hS_pos : 0 < 𝒮.real (g i ×ˢ Set.univ) := by
    rw [compProd_real_prod_univ μ𝒳 κ𝒮 (hg i)]
    exact ENNReal.toReal_pos hgi0 (measure_ne_top μ𝒳 _)
  have hsq_le0 : ((𝒮[|g i ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ fHat p.1} - q) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right herr_le0 hS_pos
  have hsq_eq0 : ((𝒮[|g i ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ fHat p.1} - q) ^ 2 = 0 :=
    le_antisymm hsq_le0 (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq0)

/-- Group-conditional conformal prediction set coverage and pinball risk improvement of
`BatchGCP` on a labeled feature-label distribution
$\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{Y}}$ with nonconformity score
$s : \mathcal{X} \times \mathcal{Y} \to \mathbb{R}$. -/
theorem batchGCP_group_conditional_predictionSet_coverage
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Fintype ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒴 : Kernel 𝒳 𝒴) [IsMarkovKernel κ𝒴]
    {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s)
    (hcont : IsContinuousUnitScoreKernel (scoreKernel κ𝒴 s))
    {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q : ℝ} {lamStar : EuclideanSpace ℝ ι}
    (hsol : IsBatchGCPSolution (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s) q f g lamStar) :
    (∀ i : ι, μ𝒳 (g i) ≠ 0 →
      ((μ𝒳 ⊗ₘ κ𝒴)[|g i ×ˢ Set.univ]).real
        {z : 𝒳 × 𝒴 | z.2 ∈ predictionSet s (gcpModel f g lamStar) z.1} = q) ∧
      pinballRisk (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s) q (gcpModel f g lamStar) ≤
        pinballRisk (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s) q f := by
  let _ : IsMarkovKernel (scoreKernel κ𝒴 s) := isMarkovKernel_scoreKernel κ𝒴 hs
  obtain ⟨hcov, hrisk⟩ :=
    batchGCP_group_conditional_score_coverage μ𝒳 (scoreKernel κ𝒴 s) hcont hf hf_int hg hsol
  refine ⟨fun i hgi0 ↦ ?_, hrisk⟩
  rw [cond_predictionSet_eq_cond_score μ𝒳 κ𝒴 hs (measurable_gcpModel hf hg lamStar) (hg i)]
  exact hcov i hgi0

/-- End-to-end existence and group-conditional prediction-set validity for `BatchGCP` when the
input threshold predictor $f : \mathcal{X} \to [a, b]$ is bounded and measurable and
$q \in [0, 1]$. -/
theorem exists_batchGCP_predictionSet_coverage
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Fintype ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒴 : Kernel 𝒳 𝒴) [IsMarkovKernel κ𝒴]
    {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s)
    (hcont : IsContinuousUnitScoreKernel (scoreKernel κ𝒴 s))
    {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : 𝒳 → ℝ} (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc a b)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) :
    ∃ lamStar : EuclideanSpace ℝ ι,
      IsBatchGCPSolution (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s) q f g lamStar ∧
        (∀ i : ι, μ𝒳 (g i) ≠ 0 →
          ((μ𝒳 ⊗ₘ κ𝒴)[|g i ×ˢ Set.univ]).real
            {z : 𝒳 × 𝒴 | z.2 ∈ predictionSet s (gcpModel f g lamStar) z.1} = q) ∧
        pinballRisk (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s) q (gcpModel f g lamStar) ≤
          pinballRisk (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s) q f := by
  let _ : IsMarkovKernel (scoreKernel κ𝒴 s) := isMarkovKernel_scoreKernel κ𝒴 hs
  rcases exists_isBatchGCPSolution (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s)
      (supp_Icc_compProd μ𝒳 hcont) hq0 hq1 hf hf_mem hg with ⟨lamStar, hsol⟩
  have hf_int := integrable_fst_of_mem_Icc (𝒮 := μ𝒳 ⊗ₘ scoreKernel κ𝒴 s) hf hf_mem
  obtain ⟨hcov, hrisk⟩ :=
    batchGCP_group_conditional_predictionSet_coverage μ𝒳 κ𝒴 hs hcont hf hf_int hg hsol
  exact ⟨lamStar, hsol, hcov, hrisk⟩

end BatchGCPGuarantees

/-! ### Quantile multicalibration implies worst-case bucket conditional coverage -/

section MulticalibrationToCoverage

variable {𝒳 𝒴 ι : Type*} [MeasurableSpace 𝒳]

/-- If $f$ has range contained in a finite set $V$ and is $\alpha$-approximately $q$-quantile
multicalibrated with respect to $g$, then on every positive-measure bucket
$B(f, v, g_i) = \{x \mid f(x) = v \land x \in g_i\}$, the conditional score coverage error is at
most $\sqrt{\alpha} / \sqrt{\mathcal{S}(x \in B(f, v, g_i))}$. -/
theorem approxQuantileMulticalibrated_cond_score_bound_of_range_subset
    (𝒮 : Measure (𝒳 × ℝ)) [IsFiniteMeasure 𝒮]
    {q α : ℝ} {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {f : 𝒳 → ℝ} {V : Finset ℝ} (hV : Set.range f ⊆ (V : Set ℝ))
    (hcal : IsApproxQuantileMulticalibrated 𝒮 q α g f)
    (i : ι) (v : ℝ)
    (hpos : 0 < 𝒮.real (levelGroupSet f v (g i) ×ˢ Set.univ)) :
    |(𝒮[|levelGroupSet f v (g i) ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1} - q| ≤
      Real.sqrt α / Real.sqrt (𝒮.real (levelGroupSet f v (g i) ×ˢ Set.univ)) := by
  have hv_mem : v ∈ V := by
    have hne : (levelGroupSet f v (g i)).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp] at hpos
      simp [Measure.real] at hpos
    rcases hne with ⟨x₀, hx₀⟩
    exact hV ⟨x₀, (mem_levelGroupSet_iff.mp hx₀).1⟩
  have hsum_le : ∑ u ∈ V, bucketQuantileError 𝒮 q f u (g i) ≤ α := by
    rw [← mul_quantileCalibError_eq_sum 𝒮 q f (hg i) hV]
    exact isApproxQuantileMulticalibrated_iff.mp hcal i
  have hbucket_le : bucketQuantileError 𝒮 q f v (g i) ≤ α :=
    (Finset.single_le_sum (fun u _ ↦ bucketQuantileError_nonneg 𝒮 q f u (g i)) hv_mem).trans
      hsum_le
  have hα_nonneg : 0 ≤ α := (bucketQuantileError_nonneg 𝒮 q f v (g i)).trans hbucket_le
  let pB : ℝ := 𝒮.real (levelGroupSet f v (g i) ×ˢ Set.univ)
  let err : ℝ :=
    |(𝒮[|levelGroupSet f v (g i) ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1} - q|
  have hprod_le : pB * err ^ 2 ≤ α := by
    have heq : bucketQuantileError 𝒮 q f v (g i) = pB * err ^ 2 := by
      rw [bucketQuantileError_def]
      dsimp [pB, err]
      rw [sq_abs]
      congr 1
      ring
    rwa [← heq]
  have hsq_le : err ^ 2 ≤ α / pB := (le_div_iff₀' hpos).mpr hprod_le
  have herr_le : err ≤ Real.sqrt (α / pB) := by
    have herr_nn : 0 ≤ err := abs_nonneg _
    rw [← Real.sqrt_sq herr_nn]
    exact Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_div hα_nonneg pB] at herr_le

/-- Finite-range version: if $f$ has finite range and is $\alpha$-approximately $q$-quantile
multicalibrated with respect to $g$, then on every positive-measure bucket $B(f, v, g_i)$, the
conditional score coverage error is at most
$\sqrt{\alpha} / \sqrt{\mathcal{S}(x \in B(f, v, g_i))}$. -/
theorem approxQuantileMulticalibrated_cond_score_bound
    (𝒮 : Measure (𝒳 × ℝ)) [IsFiniteMeasure 𝒮]
    {q α : ℝ} {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {f : 𝒳 → ℝ} (hfin : (Set.range f).Finite)
    (hcal : IsApproxQuantileMulticalibrated 𝒮 q α g f)
    (i : ι) (v : ℝ)
    (hpos : 0 < 𝒮.real (levelGroupSet f v (g i) ×ˢ Set.univ)) :
    |(𝒮[|levelGroupSet f v (g i) ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1} - q| ≤
      Real.sqrt α / Real.sqrt (𝒮.real (levelGroupSet f v (g i) ×ˢ Set.univ)) :=
  approxQuantileMulticalibrated_cond_score_bound_of_range_subset 𝒮 hg
    hfin.coe_toFinset.symm.subset hcal i v hpos

/-- Conformal prediction-set conditional coverage error bound on positive-measure group-threshold
buckets $B(f, v, g_i)$ for any finite-range $\alpha$-approximately $q$-quantile multicalibrated
predictor $f$. -/
theorem approxQuantileMulticalibrated_predictionSet_bound [MeasurableSpace 𝒴]
    (μ𝒳 : Measure 𝒳) [IsFiniteMeasure μ𝒳]
    (κ𝒴 : Kernel 𝒳 𝒴) [IsMarkovKernel κ𝒴]
    {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s)
    {q α : ℝ} {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {f : 𝒳 → ℝ} (hf : Measurable f) (hfin : (Set.range f).Finite)
    (hcal : IsApproxQuantileMulticalibrated (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s) q α g f)
    (i : ι) (v : ℝ)
    (hpos : 0 < (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s).real (levelGroupSet f v (g i) ×ˢ Set.univ)) :
    |((μ𝒳 ⊗ₘ κ𝒴)[|levelGroupSet f v (g i) ×ˢ Set.univ]).real
        {z : 𝒳 × 𝒴 | z.2 ∈ predictionSet s f z.1} - q| ≤
      Real.sqrt α /
        Real.sqrt ((μ𝒳 ⊗ₘ scoreKernel κ𝒴 s).real (levelGroupSet f v (g i) ×ˢ Set.univ)) := by
  let _ : IsMarkovKernel (scoreKernel κ𝒴 s) := isMarkovKernel_scoreKernel κ𝒴 hs
  rw [cond_predictionSet_eq_cond_score μ𝒳 κ𝒴 hs hf (measurableSet_levelGroupSet hf v (hg i))]
  exact approxQuantileMulticalibrated_cond_score_bound (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s) hg hfin hcal
    i v hpos

end MulticalibrationToCoverage

/-! ### `BatchMVP`: One-round pinball progress and finite-round multivalid convergence -/

section BatchMVPConvergence

variable {𝒳 𝒴 ι : Type*} [MeasurableSpace 𝒳]

/-- Every iterate `batchMVPRun 𝒮 m q α g f t` maps into `unitGrid m`. -/
theorem batchMVPRun_range_subset_unitGrid [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q α : ℝ) (g : ι → Set 𝒳) (f : 𝒳 → ℝ) (t : ℕ) :
    Set.range (batchMVPRun 𝒮 m q α g f t) ⊆ (unitGrid m : Set ℝ) := by
  have hf₀ : Set.range (mvpInitModel m f) ⊆ (unitGrid m : Set ℝ) := by
    rintro _ ⟨x, rfl⟩
    exact mvpInitModel_mem_unitGrid m f x
  exact range_subset_unitGrid_of_mem_mvpModelFinset hf₀ t _
    (batchMVPRun_mem_mvpModelFinset 𝒮 m q α g f t)

/-- Every iterate `batchMVPRun 𝒮 m q α g f t` is measurable whenever `f` and all `g i` are
measurable. -/
theorem measurable_batchMVPRun [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q α : ℝ) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {f : 𝒳 → ℝ} (hf : Measurable f) (t : ℕ) :
    Measurable (batchMVPRun 𝒮 m q α g f t) :=
  measurable_of_mem_mvpModelFinset hg (measurable_mvpInitModel m hf) t _
    (batchMVPRun_mem_mvpModelFinset 𝒮 m q α g f t)

/-- Once `batchMVPRun` reaches an $\alpha$-approximately $q$-quantile multicalibrated model at
round $T$, all subsequent rounds remain equal to $f_T$. -/
theorem batchMVPRun_eq_of_ge_of_multicalibrated [Fintype ι] [Nonempty ι]
    {𝒮 : Measure (𝒳 × ℝ)} {m : ℕ} {q α : ℝ} {g : ι → Set 𝒳} {f : 𝒳 → ℝ} {T : ℕ}
    (hcal : IsApproxQuantileMulticalibrated 𝒮 q α g (batchMVPRun 𝒮 m q α g f T))
    {t : ℕ} (ht : T ≤ t) :
    batchMVPRun 𝒮 m q α g f t = batchMVPRun 𝒮 m q α g f T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, batchMVPRun_succ, ih (Nat.le_add_right T k),
        batchMVPStep_of_multicalibrated hcal]

/-- Whenever $f_t$ maps into `unitGrid m` ($1 \le m$) and is not $\alpha$-approximately
$q$-quantile multicalibrated on a finite measure $\mathcal{S}$, the pair `(v_t, i_t)` selected by
`mvpSelectedPair` has bucket quantile error strictly exceeding $\alpha / (m + 1)$. -/
theorem div_lt_bucketQuantileError_mvpSelectedPair [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) [IsFiniteMeasure 𝒮]
    {m : ℕ} (hm : 1 ≤ m) {q α : ℝ} {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {ft : 𝒳 → ℝ} (hft_grid : Set.range ft ⊆ (unitGrid m : Set ℝ))
    (hnot : ¬ IsApproxQuantileMulticalibrated 𝒮 q α g ft) :
    α / ((m : ℝ) + 1) <
      bucketQuantileError 𝒮 q ft (mvpSelectedPair 𝒮 m q g ft).1
        (g (mvpSelectedPair 𝒮 m q g ft).2) := by
  rw [isApproxQuantileMulticalibrated_iff, not_forall] at hnot
  rcases hnot with ⟨i₀, hi₀⟩
  push Not at hi₀
  rw [mul_quantileCalibError_eq_sum 𝒮 q ft (hg i₀) hft_grid] at hi₀
  let vi := mvpSelectedPair 𝒮 m q g ft
  have hsum_le : ∑ v ∈ unitGrid m, bucketQuantileError 𝒮 q ft v (g i₀) ≤
      ((m : ℝ) + 1) * bucketQuantileError 𝒮 q ft vi.1 (g vi.2) := by
    calc ∑ v ∈ unitGrid m, bucketQuantileError 𝒮 q ft v (g i₀)
        ≤ ∑ _ ∈ unitGrid m, bucketQuantileError 𝒮 q ft vi.1 (g vi.2) :=
          Finset.sum_le_sum fun v hv ↦ le_bucketQuantileError_mvpSelectedPair 𝒮 m q g ft hv i₀
      _ = ((unitGrid m).card : ℝ) * bucketQuantileError 𝒮 q ft vi.1 (g vi.2) := by
          simp
      _ = ((m : ℝ) + 1) * bucketQuantileError 𝒮 q ft vi.1 (g vi.2) := by
          rw [card_unitGrid hm]; push_cast; rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [mul_comm] at hsum_le
  exact (div_lt_iff₀ hm_pos).mpr (hi₀.trans_le hsum_le)

private lemma multicalibrated_of_one_lt_alpha
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮]
    {m : ℕ} {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα1 : 1 < α)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {ft : 𝒳 → ℝ} (hft_meas : Measurable ft) (hft_grid : Set.range ft ⊆ (unitGrid m : Set ℝ)) :
    IsApproxQuantileMulticalibrated 𝒮 q α g ft := by
  rw [isApproxQuantileMulticalibrated_iff]
  intro i
  rw [mul_quantileCalibError_eq_sum 𝒮 q ft (hg i) hft_grid]
  let E : ℝ → Set (𝒳 × ℝ) := fun v ↦ levelGroupSet ft v (g i) ×ˢ Set.univ
  have hE_meas : ∀ v : ℝ, MeasurableSet (E v) := fun v ↦
    (measurableSet_levelGroupSet hft_meas v (hg i)).prod MeasurableSet.univ
  have hterm_le : ∀ v ∈ unitGrid m, bucketQuantileError 𝒮 q ft v (g i) ≤ 𝒮.real (E v) := by
    intro v _
    rw [bucketQuantileError_def]
    have hcond_Icc : (𝒮[|E v]).real {p : 𝒳 × ℝ | p.2 ≤ ft p.1} ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases h0 : 𝒮 (E v) = 0
      · rw [cond_eq_zero_of_meas_eq_zero h0]
        simp [Measure.real]
      · let _ : IsProbabilityMeasure (𝒮[|E v]) := cond_isProbabilityMeasure h0
        exact ⟨measureReal_nonneg, measureReal_le_one⟩
    have hsq_le : (q - (𝒮[|E v]).real {p : 𝒳 × ℝ | p.2 ≤ ft p.1}) ^ 2 ≤ 1 := by
      nlinarith [hcond_Icc.1, hcond_Icc.2]
    calc 𝒮.real (E v) * (q - (𝒮[|E v]).real {p : 𝒳 × ℝ | p.2 ≤ ft p.1}) ^ 2
        ≤ 𝒮.real (E v) * 1 := mul_le_mul_of_nonneg_left hsq_le measureReal_nonneg
      _ = 𝒮.real (E v) := mul_one _
  have hdisj : Set.PairwiseDisjoint (unitGrid m : Set ℝ) E := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    exact hne (((mem_levelGroupSet_iff.mp hp₁.1).1).symm.trans (mem_levelGroupSet_iff.mp hp₂.1).1)
  have hsum_E_le_one : ∑ v ∈ unitGrid m, 𝒮.real (E v) ≤ 1 := by
    have heq_u : ∑ v ∈ unitGrid m, 𝒮.real (E v) = 𝒮.real (⋃ v ∈ unitGrid m, E v) := by
      simp only [Measure.real]
      rw [measure_biUnion_finset hdisj (fun v _ ↦ hE_meas v),
        ENNReal.toReal_sum (fun v _ ↦ measure_ne_top 𝒮 _)]
    rw [heq_u]
    exact measureReal_le_one
  exact ((Finset.sum_le_sum hterm_le).trans hsum_E_le_one).trans hα1.le

/-- One-round pinball progress of `BatchMVP`: if $f_t$ maps into `unitGrid m` with
$m = 8\rho^2 / \alpha$ ($1 \le m$) and is not $\alpha$-approximately $q$-quantile multicalibrated
on $\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}}$, then one step of `BatchMVP` decreases
expected pinball loss by at least $\alpha^2 / (32\rho^3)$. -/
theorem batchMVPStep_pinballRisk_le [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α)
    {m : ℕ} (hm : 1 ≤ m) (hm_eq : (m : ℝ) = 8 * ρ ^ 2 / α)
    {ft : 𝒳 → ℝ} (hft_meas : Measurable ft) (hft_grid : Set.range ft ⊆ (unitGrid m : Set ℝ))
    (hnot : ¬ IsApproxQuantileMulticalibrated (μ𝒳 ⊗ₘ κ𝒮) q α g ft) :
    pinballRisk (μ𝒳 ⊗ₘ κ𝒮) q (batchMVPStep (μ𝒳 ⊗ₘ κ𝒮) m q α g ft) ≤
      pinballRisk (μ𝒳 ⊗ₘ κ𝒮) q ft - α ^ 2 / (32 * ρ ^ 3) := by
  let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  have hρ1 : 1 ≤ ρ := one_le_of_isLipschitzScoreKernel μ𝒳 hcont hL
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  have hα_le1 : α ≤ 1 := by
    by_contra hgt1
    push Not at hgt1
    exact hnot (multicalibrated_of_one_lt_alpha 𝒮 hq0 hq1 hgt1 hg hft_meas hft_grid)
  have hm_ge8 : 8 ≤ (m : ℝ) := by
    rw [hm_eq, le_div_iff₀ hα]
    have hρ2 : 1 ≤ ρ ^ 2 := by nlinarith
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hft_Icc : ∀ x : 𝒳, ft x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ mem_Icc_of_mem_unitGrid (hft_grid ⟨x, rfl⟩)
  have hft_int : Integrable (fun p : 𝒳 × ℝ ↦ ft p.1) 𝒮 :=
    integrable_fst_of_mem_Icc hft_meas hft_Icc
  have hs_int : Integrable Prod.snd 𝒮 :=
    integrable_snd_of_supp_Icc (supp_Icc_compProd μ𝒳 hcont)
  let vi := mvpSelectedPair 𝒮 m q g ft
  let Bt := levelGroupSet ft vi.1 (g vi.2)
  have hBt_meas : MeasurableSet Bt := measurableSet_levelGroupSet hft_meas vi.1 (hg vi.2)
  have herr_gt : α / ((m : ℝ) + 1) < bucketQuantileError 𝒮 q ft vi.1 (g vi.2) :=
    div_lt_bucketQuantileError_mvpSelectedPair 𝒮 hm hg hft_grid hnot
  have hS_Bt_ne0 : 𝒮 (Bt ×ˢ Set.univ) ≠ 0 := by
    intro h0
    have hbucket0 : bucketQuantileError 𝒮 q ft vi.1 (g vi.2) = 0 := by
      rw [bucketQuantileError_def]
      change 𝒮.real (Bt ×ˢ Set.univ) * _ = 0
      simp [Measure.real, h0]
    have hdiv_pos : 0 < α / ((m : ℝ) + 1) := div_pos hα (by positivity)
    linarith
  have hμ_Bt_ne0 : μ𝒳 Bt ≠ 0 := by
    rwa [← compProd_prod_univ μ𝒳 κ𝒮 hBt_meas]
  let _ : IsProbabilityMeasure (μ𝒳[|Bt]) := cond_isProbabilityMeasure hμ_Bt_ne0
  let _ : IsProbabilityMeasure (𝒮[|Bt ×ˢ Set.univ]) := cond_isProbabilityMeasure hS_Bt_ne0
  rcases exists_const_quantile_compProd (μ𝒳[|Bt]) hcont hq0 hq1 with ⟨vStar, hvStar, hcons_const⟩
  have hcons_shift :
      IsMarginalQuantileConsistent (𝒮[|Bt ×ˢ Set.univ]) q
        (fun x ↦ ft x + (vStar - vi.1)) := by
    rw [isMarginalQuantileConsistent_iff]
    rw [← cond_compProd_univ_eq μ𝒳 κ𝒮 hBt_meas, isMarginalQuantileConsistent_iff] at hcons_const
    rw [← hcons_const]
    have hBu : MeasurableSet (Bt ×ˢ (Set.univ : Set ℝ)) := hBt_meas.prod MeasurableSet.univ
    simp only [Measure.real, ProbabilityTheory.cond_apply hBu]
    have hinter : (Bt ×ˢ (Set.univ : Set ℝ)) ∩ {p : 𝒳 × ℝ | p.2 ≤ ft p.1 + (vStar - vi.1)} =
        (Bt ×ˢ (Set.univ : Set ℝ)) ∩ {p : 𝒳 × ℝ | p.2 ≤ vStar} := by
      ext ⟨x, s⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]
      refine and_congr_right fun hx ↦ ?_
      rw [(mem_levelGroupSet_iff.mp hx).1, add_sub_cancel]
    rw [hinter]
  have herr_le : α / ((m : ℝ) + 1) ≤ 𝒮.real (Bt ×ˢ Set.univ) *
      ((𝒮[|Bt ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ ft p.1} - q) ^ 2 := by
    refine herr_gt.le.trans (le_of_eq ?_)
    rw [bucketQuantileError_def]
    dsimp [Bt]
    congr 1
    ring
  have hLip_Bt : IsLipschitzShiftedScore (𝒮[|Bt ×ˢ Set.univ]) ρ :=
    isLipschitzShiftedScore_cond_compProd μ𝒳 hcont hL hBt_meas hμ_Bt_ne0
  let fTilde : 𝒳 → ℝ := patchModel ft Bt (vStar - vi.1)
  have hstep1 : pinballRisk 𝒮 q fTilde ≤
      pinballRisk 𝒮 q ft - (α / ((m : ℝ) + 1)) / (2 * ρ) :=
    pinballRisk_patchModel_le hBt_meas hft_meas hft_int hs_int hρ_pos herr_le
      (fun _ ↦ hLip_Bt) (fun _ ↦ hcons_shift)
  let vGrid : ℝ := roundToGrid m vStar
  have hvGrid_mem : vGrid ∈ unitGrid m := roundToGrid_mem_unitGrid m vStar
  have hvGrid_dist : |vStar - vGrid| ≤ 1 / (2 * (m : ℝ)) :=
    abs_sub_roundToGrid_le hm hvStar.1 hvStar.2
  have hfTilde_meas : Measurable fTilde :=
    measurable_patchModel hft_meas hBt_meas (vStar - vi.1)
  have hfTilde_int : Integrable (fun p : 𝒳 × ℝ ↦ fTilde p.1) 𝒮 := by
    have hvi_Icc := mem_Icc_of_mem_unitGrid (mvpSelectedPair_mem_unitGrid 𝒮 m q g ft)
    refine integrable_fst_of_mem_Icc (a := -1) (b := 2) hfTilde_meas fun x ↦ ?_
    by_cases hx : x ∈ Bt
    · simp only [fTilde, patchModel_of_mem hx, Set.mem_Icc]
      exact ⟨by linarith [(hft_Icc x).1, hvStar.1, hvi_Icc.2],
        by linarith [(hft_Icc x).2, hvStar.2, hvi_Icc.1]⟩
    · simp only [fTilde, patchModel_of_not_mem hx, Set.mem_Icc]
      exact ⟨by linarith [(hft_Icc x).1], by linarith [(hft_Icc x).2]⟩
  have hcons_fTilde : IsMarginalQuantileConsistent (𝒮[|Bt ×ˢ Set.univ]) q fTilde := by
    rw [isMarginalQuantileConsistent_iff]
    rw [isMarginalQuantileConsistent_iff] at hcons_shift
    rw [← hcons_shift]
    have hBu : MeasurableSet (Bt ×ˢ (Set.univ : Set ℝ)) := hBt_meas.prod MeasurableSet.univ
    simp only [Measure.real, ProbabilityTheory.cond_apply hBu]
    have hinter : (Bt ×ˢ (Set.univ : Set ℝ)) ∩ {p : 𝒳 × ℝ | p.2 ≤ fTilde p.1} =
        (Bt ×ˢ (Set.univ : Set ℝ)) ∩ {p : 𝒳 × ℝ | p.2 ≤ ft p.1 + (vStar - vi.1)} := by
      ext ⟨x, s⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]
      refine and_congr_right fun hx ↦ ?_
      simp [fTilde, hx]
    rw [hinter]
  have hpatch_grid_eq : patchModel ft Bt (vGrid - vi.1) =
      patchModel fTilde Bt (vGrid - vStar) := by
    dsimp [fTilde]
    rw [patchModel_patchModel_same]
    congr 1
    ring
  have hstep2 : pinballRisk 𝒮 q (patchModel ft Bt (vGrid - vi.1)) - pinballRisk 𝒮 q fTilde ≤
      ρ / (8 * (m : ℝ) ^ 2) := by
    rw [hpatch_grid_eq, pinballRisk_patchModel_sub_eq q hBt_meas (vGrid - vStar) hfTilde_int hs_int]
    have hinv_ne_top : (𝒮 (Bt ×ˢ Set.univ))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hS_Bt_ne0
    have hfTilde_int_c : Integrable (fun p : 𝒳 × ℝ ↦ fTilde p.1) (𝒮[|Bt ×ˢ Set.univ]) :=
      hfTilde_int.restrict.smul_measure hinv_ne_top
    have hs_int_c : Integrable Prod.snd (𝒮[|Bt ×ˢ Set.univ]) :=
      hs_int.restrict.smul_measure hinv_ne_top
    have hpert := pinballRisk_perturb_of_consistent_le hρ_pos hLip_Bt hfTilde_meas
      hfTilde_int_c hs_int_c hcons_fTilde (vGrid - vStar)
    have hsq_le : (vGrid - vStar) ^ 2 ≤ 1 / (4 * (m : ℝ) ^ 2) := by
      have habs : |vGrid - vStar| ≤ 1 / (2 * (m : ℝ)) := by
        rwa [abs_sub_comm] at hvGrid_dist
      have hmul := mul_self_le_mul_self (abs_nonneg _) habs
      rw [← sq, sq_abs] at hmul
      refine hmul.trans (le_of_eq ?_)
      field_simp [hm_pos.ne']
      ring
    have hpert' : pinballRisk (𝒮[|Bt ×ˢ Set.univ]) q (fun x ↦ fTilde x + (vGrid - vStar)) -
        pinballRisk (𝒮[|Bt ×ˢ Set.univ]) q fTilde ≤ ρ / (8 * (m : ℝ) ^ 2) := by
      refine hpert.trans ?_
      calc ρ * (vGrid - vStar) ^ 2 / 2
          ≤ ρ * (1 / (4 * (m : ℝ) ^ 2)) / 2 := by
            gcongr
        _ = ρ / (8 * (m : ℝ) ^ 2) := by ring
    calc 𝒮.real (Bt ×ˢ Set.univ) *
          (pinballRisk (𝒮[|Bt ×ˢ Set.univ]) q (fun x ↦ fTilde x + (vGrid - vStar)) -
            pinballRisk (𝒮[|Bt ×ˢ Set.univ]) q fTilde)
        ≤ 𝒮.real (Bt ×ˢ Set.univ) * (ρ / (8 * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hpert' measureReal_nonneg
      _ ≤ 1 * (ρ / (8 * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
      _ = ρ / (8 * (m : ℝ) ^ 2) := one_mul _
  have hstep3 : pinballRisk 𝒮 q (batchMVPStep 𝒮 m q α g ft) ≤
      pinballRisk 𝒮 q (patchModel ft Bt (vGrid - vi.1)) := by
    rw [batchMVPStep_of_not_multicalibrated hnot]
    exact pinballRisk_mvpSelectedNewVal_le 𝒮 m q g ft hvGrid_mem
  have hα_eq : α = 8 * ρ ^ 2 / (m : ℝ) := by
    have hmul : (m : ℝ) * α = 8 * ρ ^ 2 := (eq_div_iff hα.ne').mp hm_eq
    exact (eq_div_iff hm_pos.ne').mpr (by linarith)
  have halg : -(α / ((m : ℝ) + 1)) / (2 * ρ) + ρ / (8 * (m : ℝ) ^ 2) ≤
      -(α ^ 2 / (32 * ρ ^ 3)) := by
    rw [hα_eq]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hid : -((8 * ρ ^ 2 / (m : ℝ)) ^ 2 / (32 * ρ ^ 3)) -
        (-(8 * ρ ^ 2 / (m : ℝ) / ((m : ℝ) + 1)) / (2 * ρ) + ρ / (8 * (m : ℝ) ^ 2)) =
        ρ * (15 * (m : ℝ) - 17) / (8 * (m : ℝ) ^ 2 * ((m : ℝ) + 1)) := by
      field_simp [hm_pos.ne', hm1_pos.ne', hρ_pos.ne']
      ring
    have hdiff_nn : 0 ≤ ρ * (15 * (m : ℝ) - 17) / (8 * (m : ℝ) ^ 2 * ((m : ℝ) + 1)) :=
      div_nonneg (mul_nonneg hρ_pos.le (by linarith)) (by positivity)
    linarith [hid, hdiff_nn]
  calc pinballRisk 𝒮 q (batchMVPStep 𝒮 m q α g ft)
      ≤ pinballRisk 𝒮 q (patchModel ft Bt (vGrid - vi.1)) := hstep3
    _ ≤ pinballRisk 𝒮 q fTilde + ρ / (8 * (m : ℝ) ^ 2) := by linarith [hstep2]
    _ ≤ pinballRisk 𝒮 q ft - (α / ((m : ℝ) + 1)) / (2 * ρ) + ρ / (8 * (m : ℝ) ^ 2) := by
        linarith [hstep1]
    _ ≤ pinballRisk 𝒮 q ft - α ^ 2 / (32 * ρ ^ 3) := by
        rw [sub_eq_add_neg, add_assoc, ← neg_div]
        exact add_le_add le_rfl halg

private lemma batchMVPRun_pinballRisk_telescope [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α)
    {m : ℕ} (hm : 1 ≤ m) (hm_eq : (m : ℝ) = 8 * ρ ^ 2 / α)
    {f : 𝒳 → ℝ} (hf : Measurable f) :
    ∀ k : ℕ,
      (∀ t < k, ¬ IsApproxQuantileMulticalibrated (μ𝒳 ⊗ₘ κ𝒮) q α g
        (batchMVPRun (μ𝒳 ⊗ₘ κ𝒮) m q α g f t)) →
      pinballRisk (μ𝒳 ⊗ₘ κ𝒮) q (batchMVPRun (μ𝒳 ⊗ₘ κ𝒮) m q α g f k) ≤
        pinballRisk (μ𝒳 ⊗ₘ κ𝒮) q (mvpInitModel m f) - (k : ℝ) * (α ^ 2 / (32 * ρ ^ 3))
  | 0, _ => by simp
  | k + 1, hunc => by
      have ih := batchMVPRun_pinballRisk_telescope μ𝒳 κ𝒮 hcont hL hg hq0 hq1 hα hm hm_eq hf k
        (fun t ht ↦ hunc t (Nat.lt_succ_of_lt ht))
      have hstep := batchMVPStep_pinballRisk_le μ𝒳 κ𝒮 hcont hL hg hq0 hq1 hα hm hm_eq
        (measurable_batchMVPRun (μ𝒳 ⊗ₘ κ𝒮) m q α hg hf k)
        (batchMVPRun_range_subset_unitGrid (μ𝒳 ⊗ₘ κ𝒮) m q α g f k)
        (hunc k (Nat.lt_succ_self k))
      rw [batchMVPRun_succ, Nat.cast_add, Nat.cast_one]
      linarith

/-- Finite-round convergence of `BatchMVP` on the joint score distribution
$\mathcal{S} = \mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}}$: when $\kappa_{\mathcal{S}}$ is a
continuous $\rho$-Lipschitz $[0, 1]$ score kernel and $m = 8\rho^2 / \alpha$ ($1 \le m$),
`BatchMVP` halts in $T \le 32\rho^3 / \alpha^2$ rounds at an $\alpha$-approximately $q$-quantile
multicalibrated predictor $f_T$ satisfying cumulative pinball risk progress and worst-case bucket
conditional score coverage bounds. -/
theorem batchMVP_convergence [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α)
    {m : ℕ} (hm : 1 ≤ m) (hm_eq : (m : ℝ) = 8 * ρ ^ 2 / α)
    {f : 𝒳 → ℝ} (hf : Measurable f) :
    let 𝒮 := μ𝒳 ⊗ₘ κ𝒮
    ∃ T : ℕ,
      (T : ℝ) ≤ 32 * ρ ^ 3 / α ^ 2 ∧
        pinballRisk 𝒮 q (batchMVPRun 𝒮 m q α g f T) ≤
          pinballRisk 𝒮 q (mvpInitModel m f) - (T : ℝ) * (α ^ 2 / (32 * ρ ^ 3)) ∧
        IsApproxQuantileMulticalibrated 𝒮 q α g (batchMVPRun 𝒮 m q α g f T) ∧
        ∀ (i : ι) (v : ℝ),
          0 < 𝒮.real (levelGroupSet (batchMVPRun 𝒮 m q α g f T) v (g i) ×ˢ Set.univ) →
          |(𝒮[|levelGroupSet (batchMVPRun 𝒮 m q α g f T) v (g i) ×ˢ Set.univ]).real
              {p : 𝒳 × ℝ | p.2 ≤ batchMVPRun 𝒮 m q α g f T p.1} - q| ≤
            Real.sqrt α /
              Real.sqrt
                (𝒮.real (levelGroupSet (batchMVPRun 𝒮 m q α g f T) v (g i) ×ˢ Set.univ)) := by
  classical
  intro 𝒮
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one (one_le_of_isLipschitzScoreKernel μ𝒳 hcont hL)
  let Bnd : ℝ := 32 * ρ ^ 3 / α ^ 2
  have hBnd_pos : 0 < Bnd := by dsimp [Bnd]; positivity
  let K : ℕ := ⌊Bnd⌋₊ + 1
  have hex_lt_K : ∃ t < K,
      IsApproxQuantileMulticalibrated 𝒮 q α g (batchMVPRun 𝒮 m q α g f t) := by
    by_contra hall
    push Not at hall
    have htel := batchMVPRun_pinballRisk_telescope μ𝒳 κ𝒮 hcont hL hg hq0 hq1 hα hm hm_eq hf K hall
    have hlo : 0 ≤ pinballRisk 𝒮 q (batchMVPRun 𝒮 m q α g f K) :=
      pinballRisk_nonneg 𝒮 hq0 hq1 _
    have hhi : pinballRisk 𝒮 q (mvpInitModel m f) ≤ 1 :=
      pinballRisk_le_one hq0 hq1
        (fun x ↦ mem_Icc_of_mem_unitGrid (mvpInitModel_mem_unitGrid m f x))
        (supp_Icc_compProd μ𝒳 hcont)
    have hK_gt : Bnd < (K : ℝ) := by
      dsimp [K]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one Bnd
    have hprod_gt : 1 < (K : ℝ) * (α ^ 2 / (32 * ρ ^ 3)) := by
      have hstep_pos : 0 < α ^ 2 / (32 * ρ ^ 3) := by positivity
      calc (1 : ℝ) = Bnd * (α ^ 2 / (32 * ρ ^ 3)) := by
            dsimp [Bnd]; field_simp [hρ_pos.ne', hα.ne']
        _ < (K : ℝ) * (α ^ 2 / (32 * ρ ^ 3)) :=
            mul_lt_mul_of_pos_right hK_gt hstep_pos
    linarith
  rcases hex_lt_K with ⟨t₀, ht₀_lt, ht₀_cal⟩
  have hex : ∃ t : ℕ, IsApproxQuantileMulticalibrated 𝒮 q α g (batchMVPRun 𝒮 m q α g f t) :=
    ⟨t₀, ht₀_cal⟩
  let T : ℕ := Nat.find hex
  have hT_cal : IsApproxQuantileMulticalibrated 𝒮 q α g (batchMVPRun 𝒮 m q α g f T) :=
    Nat.find_spec hex
  have hT_le_t₀ : T ≤ t₀ := Nat.find_min' hex ht₀_cal
  have hT_le_floor : T ≤ ⌊Bnd⌋₊ := Nat.le_of_lt_succ (hT_le_t₀.trans_lt ht₀_lt)
  have hT_bound : (T : ℝ) ≤ Bnd :=
    (Nat.cast_le.mpr hT_le_floor).trans (Nat.floor_le hBnd_pos.le)
  have hT_tel : pinballRisk 𝒮 q (batchMVPRun 𝒮 m q α g f T) ≤
      pinballRisk 𝒮 q (mvpInitModel m f) - (T : ℝ) * (α ^ 2 / (32 * ρ ^ 3)) :=
    batchMVPRun_pinballRisk_telescope μ𝒳 κ𝒮 hcont hL hg hq0 hq1 hα hm hm_eq hf T
      (fun t ht ↦ Nat.find_min hex ht)
  refine ⟨T, hT_bound, hT_tel, hT_cal, fun i v hpos ↦ ?_⟩
  exact approxQuantileMulticalibrated_cond_score_bound_of_range_subset 𝒮 hg
    (batchMVPRun_range_subset_unitGrid 𝒮 m q α g f T) hT_cal i v hpos

/-- Full multivalid conformal prediction-set convergence of `BatchMVP` on
$\mathcal{D} = \mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{Y}}$ with nonconformity score
$s : \mathcal{X} \times \mathcal{Y} \to \mathbb{R}$. -/
theorem batchMVP_predictionSet_convergence [MeasurableSpace 𝒴] [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒴 : Kernel 𝒳 𝒴) [IsMarkovKernel κ𝒴]
    {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s)
    (hcont : IsContinuousUnitScoreKernel (scoreKernel κ𝒴 s))
    {ρ : ℝ} (hL : IsLipschitzScoreKernel (scoreKernel κ𝒴 s) ρ)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α)
    {m : ℕ} (hm : 1 ≤ m) (hm_eq : (m : ℝ) = 8 * ρ ^ 2 / α)
    {f : 𝒳 → ℝ} (hf : Measurable f) :
    let 𝒮 := μ𝒳 ⊗ₘ scoreKernel κ𝒴 s
    ∃ T : ℕ,
      (T : ℝ) ≤ 32 * ρ ^ 3 / α ^ 2 ∧
        pinballRisk 𝒮 q (batchMVPRun 𝒮 m q α g f T) ≤
          pinballRisk 𝒮 q (mvpInitModel m f) - (T : ℝ) * (α ^ 2 / (32 * ρ ^ 3)) ∧
        IsApproxQuantileMulticalibrated 𝒮 q α g (batchMVPRun 𝒮 m q α g f T) ∧
        ∀ (i : ι) (v : ℝ),
          0 < 𝒮.real (levelGroupSet (batchMVPRun 𝒮 m q α g f T) v (g i) ×ˢ Set.univ) →
          |((μ𝒳 ⊗ₘ κ𝒴)[|levelGroupSet (batchMVPRun 𝒮 m q α g f T) v (g i) ×ˢ Set.univ]).real
              {z : 𝒳 × 𝒴 | z.2 ∈ predictionSet s (batchMVPRun 𝒮 m q α g f T) z.1} - q| ≤
            Real.sqrt α /
              Real.sqrt
                (𝒮.real (levelGroupSet (batchMVPRun 𝒮 m q α g f T) v (g i) ×ˢ Set.univ)) := by
  intro 𝒮
  let _ : IsMarkovKernel (scoreKernel κ𝒴 s) := isMarkovKernel_scoreKernel κ𝒴 hs
  rcases batchMVP_convergence μ𝒳 (scoreKernel κ𝒴 s) hcont hL hg hq0 hq1 hα hm hm_eq hf with
    ⟨T, hT_bound, hT_tel, hT_cal, hT_cov⟩
  refine ⟨T, hT_bound, hT_tel, hT_cal, fun i v hpos ↦ ?_⟩
  have hfT_meas : Measurable (batchMVPRun 𝒮 m q α g f T) :=
    measurable_batchMVPRun 𝒮 m q α hg hf T
  rw [cond_predictionSet_eq_cond_score μ𝒳 κ𝒴 hs hfT_meas
    (measurableSet_levelGroupSet hfT_meas v (hg i))]
  exact hT_cov i v hpos

end BatchMVPConvergence

end Papers.arxiv_2209_15145
