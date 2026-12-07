module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Feng, Zheng Shi, Guanghua Yang,
   Nikolaos I. Miridakis, Shaodan Ma, Theodoros A. Tsiftsis, "Outage Performance of Cross-Packet
   HARQ", arXiv:2209.12785 (v1), https://arxiv.org/abs/2209.12785. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Cross-Packet HARQ System Model and Outage Formulation

This module formalizes the system model and outage probability formulation for cross-packet
hybrid automatic repeat request (XP-HARQ) over independent Rayleigh block-fading channels.

## Main declarations

- `roundMI`: per-round mutual information `log₂ (1 + γ)` for received SNR `γ`.
- `accumRate`: accumulated transmission rate `∑ l < k, R l` after `k` HARQ rounds.
- `accumMI`: accumulated mutual information `∑ l < k, roundMI (γ l)` after `k` HARQ rounds.
- `outageEvent`, `outageProb`: the `K`-round XP-HARQ outage event and its probability.
- `outageProbLowerBound`, `outageProbUpperBound`: lower and upper outage probability bounds.
- `phiIntegral`: the two-round auxiliary integral appearing in exact outage evaluation.
- `HasDiversityOrder`, `diversityOrder`: high-SNR diversity order predicate and limit.
- `rayleighSNR`, `canonicalRayleighMeasure`: Rayleigh fading SNR transformation and canonical
  product probability space over `K` independent fading rounds.

## Source correspondence

Formalizes Section II and Section III outage definitions from `arXiv:2209.12785v1`
(`shi_WCL2022_0705.tex`): received signal model `\eqref{eqn:yk}`, outage probability
`\eqref{eqn:p_out}`, two-round integral `\eqref{eqn:outagek2_exp_expt}`, diversity order
`\eqref{div_ord}`, outage bounds `\eqref{eqn:out_bounds}`, and closed-form lower bound
`\eqref{eqn:out_lower_fin}`.
-/

namespace Papers.arxiv_2209_12785

@[expose] public section

open MeasureTheory
open scoped Topology

section MutualInformation

/-- Per-round mutual information `log₂ (1 + γ)` (in bps/Hz) for received SNR `γ`. -/
noncomputable def roundMI (γ : ℝ) : ℝ :=
  Real.logb 2 (1 + γ)

/-- Unfolding lemma for `roundMI`. -/
theorem roundMI_def (γ : ℝ) : roundMI γ = Real.logb 2 (1 + γ) := rfl

@[simp]
theorem roundMI_zero : roundMI 0 = 0 := by
  simp [roundMI]

/-- Per-round mutual information is nonnegative for nonnegative SNR. -/
theorem roundMI_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ roundMI γ :=
  Real.logb_nonneg (by norm_num) (by linarith)

/-- Per-round mutual information is strictly positive for positive SNR. -/
theorem roundMI_pos {γ : ℝ} (hγ : 0 < γ) : 0 < roundMI γ :=
  Real.logb_pos (by norm_num) (by linarith)

/-- For `γ > -1`, `roundMI γ < R` is equivalent to `1 + γ < 2 ^ R`. -/
theorem roundMI_lt_iff {γ R : ℝ} (hγ : -1 < γ) : roundMI γ < R ↔ 1 + γ < 2 ^ R :=
  Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)

end MutualInformation

section AccumulatedRate

/-- Accumulated transmission rate `∑ l < k, R l` over the first `k` HARQ rounds. -/
def accumRate {K : ℕ} (R : Fin K → ℝ) (k : ℕ) : ℝ :=
  ∑ l : Fin K, if (l : ℕ) < k then R l else 0

/-- Unfolding lemma for `accumRate`. -/
theorem accumRate_def {K : ℕ} (R : Fin K → ℝ) (k : ℕ) :
    accumRate R k = ∑ l : Fin K, if (l : ℕ) < k then R l else 0 := rfl

@[simp]
theorem accumRate_zero {K : ℕ} (R : Fin K → ℝ) : accumRate R 0 = 0 := by
  simp [accumRate]

/-- Recurrence relating `accumRate R (k + 1)` to `accumRate R k`. -/
theorem accumRate_succ {K : ℕ} (R : Fin K → ℝ) (k : ℕ) :
    accumRate R (k + 1) = accumRate R k + if h : k < K then R ⟨k, h⟩ else 0 := by
  rw [accumRate_def, accumRate_def]
  have hterm : ∀ l : Fin K,
      (if (l : ℕ) < k + 1 then R l else 0) =
        (if (l : ℕ) < k then R l else 0) + (if (l : ℕ) = k then R l else 0) := by
    intro l
    rcases lt_trichotomy (l : ℕ) k with hlt | heq | hgt
    · have h1 : (l : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, h1, hlt.ne]
    · simp [heq]
    · have h1 : ¬ ((l : ℕ) < k + 1) := not_lt.mpr hgt
      have h2 : ¬ ((l : ℕ) < k) := not_lt.mpr (le_of_lt hgt)
      simp [h1, h2, hgt.ne']
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  split_ifs with hk
  · have hsum : (∑ l : Fin K, if (l : ℕ) = k then R l else 0) =
        ∑ l : Fin K, if l = ⟨k, hk⟩ then R l else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [Fin.ext_iff]
    rw [hsum, Finset.sum_ite_eq' Finset.univ ⟨k, hk⟩ R]
    simp
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : (l : ℕ) ≠ k := fun heq ↦ hk (heq ▸ l.isLt)
    simp [hne]

@[simp]
theorem accumRate_self {K : ℕ} (R : Fin K → ℝ) : accumRate R K = ∑ l : Fin K, R l := by
  rw [accumRate_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [l.isLt]

/-- Accumulated rate after one round equals the initial transmission rate `R 0`. -/
theorem accumRate_one {K : ℕ} (hK : 0 < K) (R : Fin K → ℝ) :
    accumRate R 1 = R ⟨0, hK⟩ := by
  rw [← zero_add 1, accumRate_succ, accumRate_zero, zero_add]
  simp [hK]

/-- With positive incremental rates, `accumRate R` is strictly increasing on `{0, ..., K}`. -/
theorem accumRate_strictMonoOn {K : ℕ} {R : Fin K → ℝ} (hR : ∀ l, 0 < R l) :
    StrictMonoOn (accumRate R) (Set.Iic K) := by
  intro a _ b hb hab
  rw [accumRate_def, accumRate_def]
  refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨⟨a, lt_of_lt_of_le hab hb⟩, Finset.mem_univ _, ?_⟩
  · split_ifs with ha hb'
    · exact le_rfl
    · exact absurd (lt_trans ha hab) hb'
    · exact (hR l).le
    · exact le_rfl
  · have hlt : (⟨a, lt_of_lt_of_le hab hb⟩ : Fin K).1 < b := hab
    simp [hlt, hR ⟨a, lt_of_lt_of_le hab hb⟩]

/-- Accumulated rate is strictly positive for `0 < k ≤ K` when all incremental rates are
positive. -/
theorem accumRate_pos {K : ℕ} {R : Fin K → ℝ} (hR : ∀ l, 0 < R l)
    {k : ℕ} (hk₀ : 0 < k) (hkK : k ≤ K) : 0 < accumRate R k := by
  simpa using accumRate_strictMonoOn hR (Nat.zero_le K) hkK hk₀

/-- Exponential base-2 identity for accumulated rates. -/
theorem two_rpow_accumRate {K : ℕ} (R : Fin K → ℝ) (k : ℕ) :
    (2 : ℝ) ^ accumRate R k = ∏ l : Fin K, if (l : ℕ) < k then (2 : ℝ) ^ R l else 1 := by
  rw [accumRate_def, Real.rpow_sum_of_pos (by norm_num)]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp

end AccumulatedRate

section AccumulatedMI

/-- Accumulated mutual information `∑ l < k, roundMI (γ l)` after `k` HARQ rounds. -/
noncomputable def accumMI {K : ℕ} (γ : Fin K → ℝ) (k : ℕ) : ℝ :=
  accumRate (fun l ↦ roundMI (γ l)) k

/-- Unfolding lemma for `accumMI`. -/
theorem accumMI_def {K : ℕ} (γ : Fin K → ℝ) (k : ℕ) :
    accumMI γ k = accumRate (fun l ↦ roundMI (γ l)) k := rfl

@[simp]
theorem accumMI_zero {K : ℕ} (γ : Fin K → ℝ) : accumMI γ 0 = 0 :=
  accumRate_zero _

/-- Recurrence relating `accumMI γ (k + 1)` to `accumMI γ k`. -/
theorem accumMI_succ {K : ℕ} (γ : Fin K → ℝ) (k : ℕ) :
    accumMI γ (k + 1) = accumMI γ k + if h : k < K then roundMI (γ ⟨k, h⟩) else 0 :=
  accumRate_succ _ k

@[simp]
theorem accumMI_self {K : ℕ} (γ : Fin K → ℝ) :
    accumMI γ K = ∑ l : Fin K, roundMI (γ l) :=
  accumRate_self _

/-- Accumulated mutual information after one round equals `roundMI (γ 0)`. -/
theorem accumMI_one {K : ℕ} (hK : 0 < K) (γ : Fin K → ℝ) :
    accumMI γ 1 = roundMI (γ ⟨0, hK⟩) :=
  accumRate_one hK _

/-- Product identity `2 ^ accumMI γ k = ∏ l < k, (1 + γ l)` when `γ l > -1` for all `l`. -/
theorem two_rpow_accumMI {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ l, -1 < γ l) (k : ℕ) :
    (2 : ℝ) ^ accumMI γ k = ∏ l : Fin K, if (l : ℕ) < k then 1 + γ l else 1 := by
  rw [accumMI_def, two_rpow_accumRate]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  split_ifs
  · rw [roundMI_def, Real.rpow_logb (by norm_num) (by norm_num) (by linarith [hγ l])]
  · rfl

/-- Equivalence between `accumMI γ k < accumRate R k` and the product SNR inequality. -/
theorem accumMI_lt_accumRate_iff {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ l, -1 < γ l)
    (R : Fin K → ℝ) (k : ℕ) :
    accumMI γ k < accumRate R k ↔
      (∏ l : Fin K, if (l : ℕ) < k then 1 + γ l else 1) < (2 : ℝ) ^ accumRate R k := by
  rw [← two_rpow_accumMI hγ k]
  exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).symm

end AccumulatedMI

section OutageDefinitions

/-- Outage event after `K` XP-HARQ rounds: the accumulated mutual information remains strictly
below the accumulated target rate at every round `1, ..., K`. -/
def outageEvent {K : ℕ} (R : Fin K → ℝ) {Ω : Type*} (γ : Fin K → Ω → ℝ) : Set Ω :=
  {ω | ∀ k : Fin K, accumMI (fun l ↦ γ l ω) (k.1 + 1) < accumRate R (k.1 + 1)}

/-- Unfolding lemma for `outageEvent`. -/
theorem outageEvent_def {K : ℕ} (R : Fin K → ℝ) {Ω : Type*} (γ : Fin K → Ω → ℝ) :
    outageEvent R γ =
      {ω | ∀ k : Fin K, accumMI (fun l ↦ γ l ω) (k.1 + 1) < accumRate R (k.1 + 1)} := rfl

/-- Outage probability expression for `K`-round XP-HARQ under measure `ℙ`. -/
noncomputable def outageProb {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Fin K → ℝ) (γ : Fin K → Ω → ℝ) : ℝ :=
  ℙ.real (outageEvent R γ)

/-- Unfolding lemma for `outageProb`. -/
theorem outageProb_def {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Fin K → ℝ) (γ : Fin K → Ω → ℝ) :
    outageProb ℙ R γ = ℙ.real (outageEvent R γ) := rfl

/-- Closed-form lower bound on the `K`-round XP-HARQ outage probability over independent Rayleigh
fading channels with transmit powers `P`, noise variance `σsq`, and incremental rates `R`. -/
noncomputable def outageProbLowerBound {K : ℕ} (P : Fin K → ℝ) (σsq : ℝ)
    (R : Fin K → ℝ) : ℝ :=
  ∏ k : Fin K, (1 - Real.exp (-(σsq / P k) * (2 ^ R k - 1)))

/-- Unfolding lemma for `outageProbLowerBound`. -/
theorem outageProbLowerBound_def {K : ℕ} (P : Fin K → ℝ) (σsq : ℝ) (R : Fin K → ℝ) :
    outageProbLowerBound P σsq R =
      ∏ k : Fin K, (1 - Real.exp (-(σsq / P k) * (2 ^ R k - 1))) := rfl

/-- Upper-bound expression on the `K`-round XP-HARQ outage probability under measure `ℙ`, given by
the measure of the event that final accumulated mutual information is below total rate. -/
noncomputable def outageProbUpperBound {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Fin K → ℝ) (γ : Fin K → Ω → ℝ) : ℝ :=
  ℙ.real {ω | accumMI (fun l ↦ γ l ω) K < accumRate R K}

/-- Unfolding lemma for `outageProbUpperBound`. -/
theorem outageProbUpperBound_def {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Fin K → ℝ) (γ : Fin K → Ω → ℝ) :
    outageProbUpperBound ℙ R γ =
      ℙ.real {ω | accumMI (fun l ↦ γ l ω) K < accumRate R K} := rfl

/-- Auxiliary integral `φ(R₁, R₂)` arising in the exact outage probability of two-round XP-HARQ. -/
noncomputable def phiIntegral (P₁ P₂ σsq R₁ R₂ : ℝ) : ℝ :=
  (σsq / P₂) * Real.exp (σsq / P₁ + σsq / P₂) *
    ∫ z in (2 ^ R₂)..(2 ^ (R₁ + R₂)),
      Real.exp (-(2 ^ (R₁ + R₂) * σsq / (z * P₁)) - (σsq / P₂) * z)

/-- Unfolding lemma for `phiIntegral`. -/
theorem phiIntegral_def (P₁ P₂ σsq R₁ R₂ : ℝ) :
    phiIntegral P₁ P₂ σsq R₁ R₂ =
      (σsq / P₂) * Real.exp (σsq / P₁ + σsq / P₂) *
        ∫ z in (2 ^ R₂)..(2 ^ (R₁ + R₂)),
          Real.exp (-(2 ^ (R₁ + R₂) * σsq / (z * P₁)) - (σsq / P₂) * z) := rfl

/-- Predicate stating that an outage probability function `Pout` achieves diversity order `d` in
the high-SNR limit. -/
def HasDiversityOrder (Pout : ℝ → ℝ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun γbar ↦ -Real.log (Pout γbar) / Real.log γbar) Filter.atTop (𝓝 d)

/-- Unfolding lemma for `HasDiversityOrder`. -/
theorem hasDiversityOrder_def (Pout : ℝ → ℝ) (d : ℝ) :
    HasDiversityOrder Pout d ↔
      Filter.Tendsto (fun γbar ↦ -Real.log (Pout γbar) / Real.log γbar)
        Filter.atTop (𝓝 d) := Iff.rfl

/-- Diversity order of an outage probability function `Pout` in the high-SNR limit. -/
noncomputable def diversityOrder (Pout : ℝ → ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun γbar ↦ -Real.log (Pout γbar) / Real.log γbar)

/-- Unfolding lemma for `diversityOrder`. -/
theorem diversityOrder_def (Pout : ℝ → ℝ) :
    diversityOrder Pout =
      Filter.limUnder Filter.atTop (fun γbar ↦ -Real.log (Pout γbar) / Real.log γbar) := rfl

/-- When `Pout` has diversity order `d`, `diversityOrder Pout` equals `d`. -/
theorem HasDiversityOrder.diversityOrder_eq {Pout : ℝ → ℝ} {d : ℝ}
    (h : HasDiversityOrder Pout d) : diversityOrder Pout = d :=
  h.limUnder_eq

end OutageDefinitions

section RayleighChannel

/-- Instantaneous received SNR `|h_k|² P_k / σ²` from squared Rayleigh channel gain `hSq`. -/
noncomputable def rayleighSNR (P_k σsq hSq : ℝ) : ℝ :=
  hSq * P_k / σsq

/-- Unfolding lemma for `rayleighSNR`. -/
theorem rayleighSNR_def (P_k σsq hSq : ℝ) :
    rayleighSNR P_k σsq hSq = hSq * P_k / σsq := rfl

/-- If `hSq` follows a unit-rate exponential law, then `rayleighSNR P_k σsq hSq` follows an
exponential law with rate `σsq / P_k` whenever `0 < P_k` and `0 < σsq`. -/
theorem hasLaw_rayleighSNR {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} {hSq : Ω → ℝ}
    (hh : ProbabilityTheory.HasLaw hSq (ProbabilityTheory.expMeasure 1) ℙ)
    {P_k σsq : ℝ} (hP : 0 < P_k) (hσ : 0 < σsq) :
    ProbabilityTheory.HasLaw (fun ω ↦ rayleighSNR P_k σsq (hSq ω))
      (ProbabilityTheory.expMeasure (σsq / P_k)) ℙ := by
  have hc : 0 < P_k / σsq := div_pos hP hσ
  have hmul : ProbabilityTheory.HasLaw (fun x : ℝ ↦ (P_k / σsq) * x)
      ((ProbabilityTheory.expMeasure 1).map (fun x : ℝ ↦ (P_k / σsq) * x))
      (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.hasLaw_map (by fun_prop)
  have hcomp := hmul.comp hh
  rw [TauCeti.Probability.expMeasure_map_const_mul hc, one_div_div] at hcomp
  refine hcomp.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Function.comp_apply, rayleighSNR]
  ring

/-- Canonical product probability measure on `Fin K → ℝ` for independent Rayleigh fading SNRs
with transmit powers `P` and noise variance `σsq`. -/
noncomputable def canonicalRayleighMeasure (K : ℕ) (P : Fin K → ℝ) (σsq : ℝ) :
    MeasureTheory.Measure (Fin K → ℝ) :=
  MeasureTheory.Measure.pi (fun k ↦ ProbabilityTheory.expMeasure (σsq / P k))

/-- Unfolding lemma for `canonicalRayleighMeasure`. -/
theorem canonicalRayleighMeasure_def (K : ℕ) (P : Fin K → ℝ) (σsq : ℝ) :
    canonicalRayleighMeasure K P σsq =
      MeasureTheory.Measure.pi (fun k ↦ ProbabilityTheory.expMeasure (σsq / P k)) := rfl

/-- When all transmit powers `P k` and noise variance `σsq` are positive,
`canonicalRayleighMeasure K P σsq` is a probability measure. -/
theorem isProbabilityMeasure_canonicalRayleighMeasure {K : ℕ} {P : Fin K → ℝ} {σsq : ℝ}
    (hP : ∀ k, 0 < P k) (hσ : 0 < σsq) :
    MeasureTheory.IsProbabilityMeasure (canonicalRayleighMeasure K P σsq) := by
  have _ : ∀ k, IsProbabilityMeasure (ProbabilityTheory.expMeasure (σsq / P k)) :=
    fun k ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (div_pos hσ (hP k))
  rw [canonicalRayleighMeasure_def]
  infer_instance

/-- Under `canonicalRayleighMeasure K P σsq`, the coordinate SNRs `ω ↦ ω k` are mutually
independent random variables. -/
theorem iIndepFun_canonicalRayleighMeasure {K : ℕ} {P : Fin K → ℝ} {σsq : ℝ}
    (hP : ∀ k, 0 < P k) (hσ : 0 < σsq) :
    ProbabilityTheory.iIndepFun (fun k (ω : Fin K → ℝ) ↦ ω k)
      (canonicalRayleighMeasure K P σsq) := by
  have _ : ∀ k, IsProbabilityMeasure (ProbabilityTheory.expMeasure (σsq / P k)) :=
    fun k ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (div_pos hσ (hP k))
  rw [canonicalRayleighMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)

/-- Under `canonicalRayleighMeasure K P σsq`, the `k`-th coordinate SNR `ω ↦ ω k` has the
exponential law with rate `σsq / P k`. -/
theorem hasLaw_canonicalRayleighMeasure {K : ℕ} {P : Fin K → ℝ} {σsq : ℝ}
    (hP : ∀ k, 0 < P k) (hσ : 0 < σsq) (k : Fin K) :
    ProbabilityTheory.HasLaw (fun ω : Fin K → ℝ ↦ ω k)
      (ProbabilityTheory.expMeasure (σsq / P k)) (canonicalRayleighMeasure K P σsq) := by
  have _ : ∀ j, IsProbabilityMeasure (ProbabilityTheory.expMeasure (σsq / P j)) :=
    fun j ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (div_pos hσ (hP j))
  rw [canonicalRayleighMeasure_def]
  exact ⟨(measurable_pi_apply k).aemeasurable,
    (MeasureTheory.measurePreserving_eval _ k).map_eq⟩

end RayleighChannel

end

end Papers.arxiv_2209_12785
