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

public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import Papers.arxiv_2605_23210.AsymptoticLAN
public import Papers.arxiv_2605_23210.LowerBounds

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.Contiguity.Basic
import PaperLib.Statistics.Asymptotic.Contiguity.LeCamThird
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Maximum Likelihood Estimator Consistency, Normality, Regularity, and Efficiency

Formalizes Section 4.1 (`eq:mle`, `thm:mle_efficient`) and Appendix C (`main.tex` L549–597,
L1522–1713) of Jorgensen and Johnson (`arXiv:2605.23210v1`):

* DED maximum likelihood estimator predicate (`IsDEDMLE`, `isDEDMLE_def`, `isDEDMLE_iff`,
  `isDEDMLE_iff_isEmpiricalMaximizerOn_finiteHorizonLaw`).
* Empirical gating and phase-count convergence in probability (`tendstoInProb_empGatingFreq`,
  `tendstoInProb_phaseActiveCount_div`, `tendstoInProb_phaseDetectCount_sub_prob_mul`,
  `tendstoInProb_phaseDetectCount_div`, `tendstoInProb_phaseMissCount_div`).
* Limiting log-likelihood criterion, strict KL identifiability, and uniform convergence in
  probability (`dedLimLogLik`, `continuousOn_dedLimLogLik`, `isKLIdentifiableOn_dedLimLogLik`,
  `tendstoInProb_sup_phaseLogLik_div`).
* Consistency, asymptotic linear expansion, asymptotic normality, Le Cam regularity, combined
  efficiency, and attainment of the Hájek risk lower bound for the DED MLE (`ded_mle_consistent`,
  `ded_mle_linearization`, `ded_mle_asymptotic_normal`, `ded_mle_regular`,
  `isRegularEstimator_ded_mle`, `ded_mle_efficient`, `ded_mle_attains_hajek_lower_bound`).

All declarations reside inside `namespace Papers.«arxiv-2605.23210»` under standard Lean axioms.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology unitInterval

namespace Papers.arxiv_2605_23210

/-! ### 1. DED Maximum Likelihood Estimator (`eq:mle`) -/

section MLEDef

/-- A **DED maximum likelihood estimator** (`eq:mle`) on `Θ` for path `x : Fin T → Bool × Bool`
is an empirical maximizer of `phaseLogLik K T p x` over `Θ`. -/
def IsDEDMLE {I₀ : Type*} (K T : ℕ) (p : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (Θ : Set (EuclideanSpace ℝ I₀)) (x : Fin T → Bool × Bool)
    (θ_hat : EuclideanSpace ℝ I₀) : Prop :=
  IsEmpiricalMaximizerOn Θ (phaseLogLik K T p x) θ_hat

/-- Definitional equality for `IsDEDMLE`. -/
theorem isDEDMLE_def {I₀ : Type*} (K T : ℕ) (p : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (Θ : Set (EuclideanSpace ℝ I₀)) (x : Fin T → Bool × Bool)
    (θ_hat : EuclideanSpace ℝ I₀) :
    IsDEDMLE K T p Θ x θ_hat = IsEmpiricalMaximizerOn Θ (phaseLogLik K T p x) θ_hat := by rfl

/-- Characterization of `IsDEDMLE`. -/
@[simp, grind =]
theorem isDEDMLE_iff {I₀ : Type*} {K T : ℕ} {p : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {Θ : Set (EuclideanSpace ℝ I₀)} {x : Fin T → Bool × Bool}
    {θ_hat : EuclideanSpace ℝ I₀} :
    IsDEDMLE K T p Θ x θ_hat ↔
      θ_hat ∈ Θ ∧ ∀ θ ∈ Θ, phaseLogLik K T p x θ ≤ phaseLogLik K T p x θ_hat := Iff.rfl

/-- On any path `x` having positive probability under `P_{θ₀, T}`, maximizing `phaseLogLik K T p x`
over `Θ` is equivalent to maximizing the full finite-horizon likelihood
`θ ↦ (finiteHorizonLaw T (P θ) G Y).real {x}` over `Θ` (`eq:mle`, `eq:phase_loglikelihood_intro`).
-/
theorem isDEDMLE_iff_isEmpiricalMaximizerOn_finiteHorizonLaw {I₀ Ω : Type*} [MeasurableSpace Ω]
    {K D T : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ θ_hat : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hθ₀ : θ₀ ∈ Θ)
    (hp : ∀ θ ∈ Θ, ∀ r : Fin K, p θ r ∈ Set.Ioo (0 : ℝ) 1) {x : Fin T → Bool × Bool}
    (hx : 0 < (finiteHorizonLaw T (P θ₀) G Y).real {x}) :
    IsDEDMLE K T p Θ x θ_hat ↔
      IsEmpiricalMaximizerOn Θ (fun θ ↦ (finiteHorizonLaw T (P θ) G Y).real {x}) θ_hat := by
  have hx_feas : IsFeasiblePath T x := isFeasiblePath_of_finiteHorizonLaw_pos hDED hθ₀ hx
  have hgate_pos : 0 < gatingPathWeight T Φ x := by
    rw [ded_finiteHorizon_factorization_of_feasible hDED hθ₀ hx_feas] at hx
    exact pos_of_mul_pos_left hx (bernoulliPathFactor_pos (hp θ₀ hθ₀) x).le
  have hpos_all : ∀ θ ∈ Θ, 0 < (finiteHorizonLaw T (P θ) G Y).real {x} := fun θ hθ ↦ by
    rw [ded_finiteHorizon_factorization_of_feasible hDED hθ hx_feas]
    exact mul_pos hgate_pos (bernoulliPathFactor_pos (hp θ hθ) x)
  rw [isDEDMLE_iff, isEmpiricalMaximizerOn_iff]
  refine and_congr_right fun hhat ↦ forall₂_congr fun θ hθ ↦ ?_
  have h1 := ded_log_finiteHorizon_eq_phaseLogLik hDED hθ (hpos_all θ hθ) (hp θ hθ)
  have h2 := ded_log_finiteHorizon_eq_phaseLogLik hDED hhat (hpos_all θ_hat hhat) (hp θ_hat hhat)
  rw [← Real.log_le_log_iff (hpos_all θ hθ) (hpos_all θ_hat hhat), h1, h2]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end MLEDef

/-! ### 2. Empirical Gating and Phase-Count Convergence -/

section EmpiricalCounts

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
    (measurable_finiteHorizonObs t hG hY) MeasurableSet.of_discrete]
  rfl

private def mleFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (G Y : ℕ → Ω → Bool)
    (hG : ∀ t, Measurable (G t)) (hY : ∀ t, Measurable (Y t)) : Filtration ℕ mΩ where
  seq r := MeasurableSpace.comap (dedObsPrefix G Y r) inferInstance
  mono' := monotone_nat_of_le_succ fun r ↦ by
    let proj : (Fin (r + 1) → Bool × Bool) × Bool → (Fin r → Bool × Bool) × Bool :=
      fun q ↦ (fun s : Fin r ↦ q.1 s.castSucc, (q.1 (Fin.last r)).1)
    have hcomp : dedObsPrefix G Y r = proj ∘ dedObsPrefix G Y (r + 1) := by
      funext ω
      refine Prod.ext (funext fun s ↦ ?_) ?_
      · simp [dedObsPrefix_def, proj, finiteHorizonObs_apply]
      · simp [dedObsPrefix_def, proj, finiteHorizonObs_apply]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_finite proj).comap_le
  le' r := (measurable_dedObsPrefix hG hY r).comap_le

private lemma abs_phaseActiveCount_div_sub_empGatingFreq_div_le {K T : ℕ} (hK : 0 < K)
    (hT : K ≤ T) (x : Fin T → Bool × Bool) (r : Fin K) :
    |(phaseActiveCount K T x r : ℝ) / (T : ℝ) - empGatingFreq K T x r / (K : ℝ)| ≤
      2 * (K : ℝ) / (T : ℝ) := by
  let L : ℕ := T / K
  have hKL_le : K * L ≤ T := by simpa [L, mul_comm] using Nat.div_mul_le_self T K
  have hL_pos : 0 < L := Nat.div_pos hT hK
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (hK.trans_le hT)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hL_rpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hidx_lt : ∀ ℓ : Fin L, r.1 + ℓ.1 * K < T := fun ℓ ↦ by
    have h1 : (ℓ.1 + 1) * K ≤ T := (Nat.mul_le_mul_right K ℓ.isLt).trans (Nat.div_mul_le_self T K)
    have h2 : r.1 + ℓ.1 * K < (ℓ.1 + 1) * K := by
      rw [Nat.add_mul, Nat.one_mul, add_comm (ℓ.1 * K) K]
      exact Nat.add_lt_add_right r.isLt (ℓ.1 * K)
    exact h2.trans_le h1
  let A : ℝ := ∑ ℓ : Fin L, boolVal (x ⟨r.1 + ℓ.1 * K, hidx_lt ℓ⟩).1
  let S_main : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ t.1 < K * L
  let S_rem : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ K * L ≤ t.1
  let R : ℝ := ∑ t ∈ S_rem, if t.1 % K = r.1 ∧ (x t).1 = true then (1 : ℝ) else 0
  have hN_split : (phaseActiveCount K T x r : ℝ) =
      (∑ t ∈ S_main, if t.1 % K = r.1 ∧ (x t).1 = true then (1 : ℝ) else 0) + R := by
    rw [phaseActiveCount_apply, Nat.cast_sum]
    have hcast : ∀ t : Fin T, ((if t.1 % K = r.1 ∧ (x t).1 = true then (1 : ℕ) else 0 : ℕ) : ℝ) =
        if t.1 % K = r.1 ∧ (x t).1 = true then (1 : ℝ) else 0 := fun t ↦ by split_ifs <;> simp
    simp_rw [hcast]
    have hdisj : Disjoint S_main S_rem :=
      Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ not_le_of_gt h1 h2
    have hunion : S_main ∪ S_rem = Finset.univ := by ext t; simp [S_main, S_rem, lt_or_ge]
    rw [← Finset.sum_union hdisj, hunion]
  have hmain_eq : (∑ t ∈ S_main, if t.1 % K = r.1 ∧ (x t).1 = true then (1 : ℝ) else 0) = A := by
    have hfilt : (∑ t ∈ S_main, if t.1 % K = r.1 ∧ (x t).1 = true then (1 : ℝ) else 0) =
        ∑ t ∈ S_main.filter (fun t : Fin T ↦ t.1 % K = r.1), boolVal (x t).1 := by
      rw [Finset.sum_filter (s := S_main)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hmod : t.1 % K = r.1
      · cases (x t).1 <;> simp [hmod]
      · simp [hmod]
    rw [hfilt]
    refine (Finset.sum_bij (fun (ℓ : Fin L) _ ↦ (⟨r.1 + ℓ.1 * K, hidx_lt ℓ⟩ : Fin T))
      (fun ℓ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
      (fun ℓ₁ _ ℓ₂ _ h ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)).symm
    · have h1 : (ℓ.1 + 1) * K ≤ K * L := by rw [mul_comm K L]; exact Nat.mul_le_mul_right K ℓ.isLt
      have h2 : r.1 + ℓ.1 * K < (ℓ.1 + 1) * K := by
        rw [Nat.add_mul, Nat.one_mul, add_comm (ℓ.1 * K) K]
        exact Nat.add_lt_add_right r.isLt (ℓ.1 * K)
      exact h2.trans_le h1
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    · have hval : r.1 + ℓ₁.1 * K = r.1 + ℓ₂.1 * K := congrArg Fin.val h
      have hd1 : (r.1 + ℓ₁.1 * K) / K = ℓ₁.1 := by
        rw [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt r.isLt, zero_add]
      have hd2 : (r.1 + ℓ₂.1 * K) / K = ℓ₂.1 := by
        rw [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt r.isLt, zero_add]
      exact Fin.ext (by rw [← hd1, ← hd2, hval])
    · obtain ⟨ht_main, ht_mod⟩ := Finset.mem_filter.mp ht
      refine ⟨⟨t.1 / K, Nat.div_lt_of_lt_mul (Finset.mem_filter.mp ht_main).2⟩,
        Finset.mem_univ _, Fin.ext (by simpa [ht_mod, mul_comm] using Nat.mod_add_div t.1 K)⟩
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ boolVal_nonneg _
  have hA_le : A ≤ L := (Finset.sum_le_sum fun _ _ ↦ boolVal_le_one _).trans_eq (by simp)
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hsub_nat : T - K * L ≤ K := by
    have hdiv : T = K * L + T % K := by simpa [L, mul_comm] using (Nat.div_add_mod T K).symm
    have hmod : T % K < K := Nat.mod_lt T hK
    omega
  have hR_le : R ≤ K := by
    have hcard_le : S_rem.card ≤ K :=
      (Finset.card_le_card_of_injOn Fin.val (fun t ht ↦ Finset.mem_Ico.mpr
        ⟨(Finset.mem_filter.mp ht).2, t.isLt⟩) (fun _ _ _ _ h ↦ Fin.ext h)).trans
        (by simpa only [Nat.card_Ico] using hsub_nat)
    calc R ≤ ∑ _t ∈ S_rem, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = (S_rem.card : ℝ) := by simp
      _ ≤ K := by exact_mod_cast hcard_le
  have hdiff : (phaseActiveCount K T x r : ℝ) / (T : ℝ) - empGatingFreq K T x r / (K : ℝ) =
      A * ((T : ℝ)⁻¹ - ((K : ℝ) * L)⁻¹) + R / (T : ℝ) := by
    have hemp : empGatingFreq K T x r / (K : ℝ) = A / ((K : ℝ) * L) := by
      rw [empGatingFreq_apply_fin]; change ((L : ℝ)⁻¹ * A) / (K : ℝ) = A / ((K : ℝ) * L)
      field_simp [hK_pos.ne', hL_rpos.ne']
    rw [hN_split, hmain_eq, hemp]; field_simp [hT_pos.ne', hK_pos.ne', hL_rpos.ne']; ring
  have hinv_le : |(T : ℝ)⁻¹ - ((K : ℝ) * L)⁻¹| ≤ (K : ℝ) / ((T : ℝ) * (K : ℝ) * L) := by
    have h1 : (K : ℝ) * L ≤ T := by exact_mod_cast hKL_le
    have h2 : (T : ℝ) - (K : ℝ) * L ≤ K := by exact_mod_cast hsub_nat
    have heq : (T : ℝ)⁻¹ - ((K : ℝ) * L)⁻¹ =
        -(((T : ℝ) - (K : ℝ) * L) / ((T : ℝ) * (K : ℝ) * L)) := by
      field_simp [hT_pos.ne', hK_pos.ne', hL_rpos.ne']; ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) (by positivity))]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have h1_le_K : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [hdiff]
  calc |A * ((T : ℝ)⁻¹ - ((K : ℝ) * L)⁻¹) + R / (T : ℝ)|
      ≤ A * |(T : ℝ)⁻¹ - ((K : ℝ) * L)⁻¹| + R / (T : ℝ) := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg hA_nn, abs_of_nonneg (div_nonneg hR_nn hT_pos.le)]
    _ ≤ L * ((K : ℝ) / ((T : ℝ) * (K : ℝ) * L)) + (K : ℝ) / (T : ℝ) := by gcongr
    _ = (1 + (K : ℝ)) / (T : ℝ) := by field_simp [hT_pos.ne', hK_pos.ne', hL_rpos.ne']
    _ ≤ 2 * (K : ℝ) / (T : ℝ) := div_le_div_of_nonneg_right (by linarith) hT_pos.le

variable {I₀ Ω : Type*} [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K}
  {Θ : Set (EuclideanSpace ℝ I₀)} {p : EuclideanSpace ℝ I₀ → Fin K → ℝ}
  {P : EuclideanSpace ℝ I₀ → Measure Ω} {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
  {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool} {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ}

private lemma finiteHorizonLaw_ae_feasible (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (T : ℕ) :
    ∀ᵐ x ∂(finiteHorizonLaw T (P θ) G Y), IsFeasiblePath T x := by
  classical
  let _ := hDED.isProbabilityMeasure hθ
  let μ := finiteHorizonLaw T (P θ) G Y
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  have hae : ∀ᵐ x ∂μ, 0 < μ.real {x} := by
    rw [ae_iff, show {x : Fin T → Bool × Bool | ¬ 0 < μ.real {x}} =
        ⋃ x ∈ Finset.univ.filter (fun x ↦ ¬ 0 < μ.real {x}),
          ({x} : Set (Fin T → Bool × Bool)) from by ext x; simp,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        fun _ _ ↦ MeasurableSet.singleton _]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have h0 : μ.real {x} = 0 :=
      le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (measure_ne_top _ _)
  filter_upwards [hae] with x hx
  exact isFeasiblePath_of_finiteHorizonLaw_pos hDED hθ hx

/-- Empirical gating-frequency convergence under `finiteHorizonLaw T (P θ) G Y`. -/
theorem tendstoInProb_empGatingFreq (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (r : Fin K) :
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ) G Y)
      (fun T x ↦ empGatingFreq K T x r) (γ θ r) := by
  rw [tendstoInProb_finiteHorizonLaw_iff hDED.measurable_G hDED.measurable_Y, tendstoInProb_iff]
  intro ε hε
  have hdiv : Tendsto (fun T : ℕ ↦ T / K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * K, fun n hn ↦ (Nat.le_div_iff_mul_le hK).mpr hn⟩
  refine (((isGatingFreqConvergent_iff.mp hDED.isGatingFreqConvergent θ hθ r).2 ε hε).comp
    hdiv).congr fun T ↦ congrArg (P θ).real ?_
  ext ω; simp only [mem_ofPred_eq, Real.dist_eq, empGatingFreq_finiteHorizonObs]

/-- Phase active-count ratio convergence `N_r(T) / T →_{P_θ} γ_r(θ) / K`. -/
theorem tendstoInProb_phaseActiveCount_div (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (r : Fin K) :
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ) G Y)
      (fun T x ↦ (phaseActiveCount K T x r : ℝ) / (T : ℝ)) (γ θ r / (K : ℝ)) := by
  have _ := hDED.isProbabilityMeasure hθ
  have _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [tendstoInProb_iff]; intro ε hε
  have hg := (tendstoInProb_iff.mp (tendstoInProb_empGatingFreq hDED hθ r))
    ((K : ℝ) * (ε / 2)) (by positivity)
  have htail : ∀ᶠ T : ℕ in atTop, K ≤ T ∧ 2 * (K : ℝ) / (T : ℝ) < ε / 2 :=
    (eventually_ge_atTop K).and
      ((tendsto_const_div_atTop_nhds_zero_nat (2 * (K : ℝ))).eventually (gt_mem_nhds (half_pos hε)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hg
  filter_upwards [htail] with T ⟨hKT, hrem⟩
  refine measureReal_mono fun x hx ↦ ?_
  simp only [mem_ofPred_eq, Real.dist_eq] at hx ⊢
  have hdet := abs_phaseActiveCount_div_sub_empGatingFreq_div_le hK hKT x r
  have htri : |(phaseActiveCount K T x r : ℝ) / (T : ℝ) - γ θ r / (K : ℝ)| ≤
      |(phaseActiveCount K T x r : ℝ) / (T : ℝ) - empGatingFreq K T x r / (K : ℝ)| +
      |empGatingFreq K T x r - γ θ r| / (K : ℝ) := by
    have hdiv : |empGatingFreq K T x r / (K : ℝ) - γ θ r / (K : ℝ)| =
        |empGatingFreq K T x r - γ θ r| / (K : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hK_pos]
    rw [← hdiv]; exact abs_sub_le _ _ _
  have hgt : ε / 2 < |empGatingFreq K T x r - γ θ r| / (K : ℝ) := by linarith
  rw [mul_comm]; exact (le_div_iff₀ hK_pos).mp hgt.le

private lemma condExp_boolVal_G_mul_eq_ae_mle (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (s : ℕ) (f : Bool → ℝ) :
    (P θ)[fun ω ↦ boolVal (G s ω) * f (Y s ω) |
        mleFiltration G Y hDED.measurable_G hDED.measurable_Y s] =ᵐ[P θ]
      fun ω ↦ boolVal (G s ω) *
        (p θ ⟨s % K, Nat.mod_lt s hK⟩ * f true +
          (1 - p θ ⟨s % K, Nat.mod_lt s hK⟩) * f false) := by
  have _ : IsProbabilityMeasure (P θ) := hDED.isProbabilityMeasure hθ
  let ℱ := mleFiltration G Y hDED.measurable_G hDED.measurable_Y
  have hae_Z : (fun ω ↦ boolVal (G s ω) * f (Y s ω)) =ᵐ[P θ]
      fun ω ↦ boolVal (G s ω) * f (Z s ω) := by
    filter_upwards [hDED.Y_ae_eq hθ s] with ω hω
    cases hGs : G s ω <;> simp [hω, hGs]
  have hf_Z_int : Integrable (fun ω ↦ f (Z s ω)) (P θ) :=
    Integrable.of_bound ((measurable_of_finite f).comp (hDED.measurable_Z s)).aestronglyMeasurable
      (max |f true| |f false|) (ae_of_all _ fun ω ↦ by cases Z s ω <;> simp)
  have hG_sm : StronglyMeasurable[ℱ s] (fun ω ↦ boolVal (G s ω)) := by
    have hcomp : (fun ω ↦ boolVal (G s ω)) =
        (fun q : (Fin s → Bool × Bool) × Bool ↦ boolVal q.2) ∘ dedObsPrefix G Y s := by
      ext ω; simp [dedObsPrefix_def]
    exact (hcomp ▸ (measurable_of_finite _).comp
      (comap_measurable (dedObsPrefix G Y s))).stronglyMeasurable
  have hprod_int : Integrable (fun ω ↦ boolVal (G s ω) * f (Z s ω)) (P θ) :=
    Integrable.bdd_mul hf_Z_int
      (measurable_boolVal.comp (hDED.measurable_G s)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (boolVal_nonneg _)]; exact boolVal_le_one _)
  have hindep : Indep (MeasurableSpace.comap (Z s) inferInstance) (ℱ s) (P θ) := by
    change IndepFun (Z s) (dedObsPrefix G Y s) (P θ)
    refine (ded_indep_obsPrefix_Z hDED hθ s).symm.congr EventuallyEq.rfl (ae_of_all _ fun ω ↦ ?_)
    rw [dedObsPrefix_def]
    exact Prod.ext (funext fun i ↦ (finiteHorizonObs_apply s G Y ω i).symm) rfl
  have hcond_ind : (P θ)[fun ω ↦ f (Z s ω) | ℱ s] =ᵐ[P θ] fun _ ↦ ∫ ω', f (Z s ω') ∂(P θ) :=
    condExp_indep_eq (hDED.measurable_Z s).comap_le (ℱ.le s)
      ((measurable_of_finite f).comp (comap_measurable (Z s))).stronglyMeasurable hindep
  have hint_Z : ∫ ω', f (Z s ω') ∂(P θ) =
      p θ ⟨s % K, Nat.mod_lt s hK⟩ * f true + (1 - p θ ⟨s % K, Nat.mod_lt s hK⟩) * f false := by
    have hsplit : (fun ω' ↦ f (Z s ω')) =
        fun ω' ↦ f false + (f true - f false) * {ω' | Z s ω' = true}.indicator (fun _ ↦ 1) ω' := by
      ext ω'; cases hZ : Z s ω' <;> simp [Set.indicator, hZ]
    have hset_m : MeasurableSet {ω' | Z s ω' = true} :=
      (measurableSet_singleton true).preimage (hDED.measurable_Z s)
    have hind_int : Integrable ({ω' | Z s ω' = true}.indicator (fun _ ↦ (1 : ℝ))) (P θ) :=
      (integrable_const 1).indicator hset_m
    rw [hsplit, integral_add (integrable_const _) (hind_int.const_mul _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_indicator hset_m,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hDED.prob_Z hθ s,
      ENNReal.toReal_ofReal (hDED.p_mem_Icc hθ _).1]
    ring
  refine (condExp_congr_ae hae_Z).trans ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hG_sm hprod_int hf_Z_int, hcond_ind]
    with ω h1 h2
  change ((P θ)[(fun ω ↦ boolVal (G s ω)) * fun ω ↦ f (Z s ω) | ℱ s]) ω = _
  rw [h1, Pi.mul_apply, h2, hint_Z]

/-- Martingale `L²` convergence `(S_r(T) - p_r(θ) N_r(T)) / T →_{P_θ} 0` (`main.tex` L1536–1551). -/
theorem tendstoInProb_phaseDetectCount_sub_prob_mul (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (r : Fin K) :
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ) G Y)
      (fun T x ↦ ((phaseDetectCount K T x r : ℝ) - p θ r * (phaseActiveCount K T x r : ℝ)) /
        (T : ℝ)) 0 := by
  let _ : IsProbabilityMeasure (P θ) := hDED.isProbabilityMeasure hθ
  let ℱ := mleFiltration G Y hDED.measurable_G hDED.measurable_Y
  let Z_md : ℕ → ℕ → Ω → ℝ := fun _ s ω ↦
    if s % K = r.1 then boolVal (G s ω) * (boolVal (Y s ω) - p θ r) else 0
  have hp_icc := hDED.p_mem_Icc hθ r
  have hZ_bdd : ∀ n s ω, |Z_md n s ω| ≤ 1 := fun _ s ω ↦ by
    dsimp [Z_md]; split_ifs
    · rw [abs_mul, abs_of_nonneg (boolVal_nonneg _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (boolVal_le_one _)).trans ?_
      rw [abs_le]; cases Y s ω <;> constructor <;> simp <;> linarith [hp_icc.1, hp_icc.2]
    · simp
  have hZ_meas : ∀ n s, Measurable (Z_md n s) := fun _ s ↦ by
    by_cases hmod : s % K = r.1
    · have hcomp : Z_md 0 s = (fun q : Bool × Bool ↦ boolVal q.1 * (boolVal q.2 - p θ r)) ∘
          fun ω ↦ (G s ω, Y s ω) := by ext ω; simp [Z_md, hmod]
      exact hcomp ▸ (measurable_of_finite _).comp
        ((hDED.measurable_G s).prodMk (hDED.measurable_Y s))
    · exact (show Z_md 0 s = 0 from by ext ω; simp [Z_md, hmod]) ▸ measurable_const
  have hmda : IsMartingaleDiffArray Z_md (fun _ ↦ ℱ) id (fun _ ↦ P θ) := by
    rw [isMartingaleDiffArray_iff]; intro t s _
    by_cases hmod : s % K = r.1
    · have hcomp : Z_md t s = (fun q : (Fin (s + 1) → Bool × Bool) × Bool ↦
          boolVal (q.1 (Fin.last s)).1 * (boolVal (q.1 (Fin.last s)).2 - p θ r)) ∘
          dedObsPrefix G Y (s + 1) := by
        ext ω; simp [Z_md, hmod, dedObsPrefix_def, finiteHorizonObs_apply]
      have hsm1 : StronglyMeasurable[ℱ (s + 1)] (Z_md t s) :=
        (hcomp ▸ (measurable_of_finite _).comp
          (comap_measurable (dedObsPrefix G Y (s + 1)))).stronglyMeasurable
      have hmem : MemLp (Z_md t s) 2 (P θ) :=
        MemLp.of_bound (hZ_meas t s).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hZ_bdd t s ω)
      have hcond : (P θ)[Z_md t s | ℱ s] =ᵐ[P θ] 0 := by
        rw [show Z_md t s = fun ω ↦ boolVal (G s ω) * (boolVal (Y s ω) - p θ r) from by
          ext ω; simp [Z_md, hmod]]
        refine (condExp_boolVal_G_mul_eq_ae_mle hDED hθ s (fun y ↦ boolVal y - p θ r)).trans ?_
        filter_upwards with ω
        rw [show (⟨s % K, Nat.mod_lt s hK⟩ : Fin K) = r from Fin.ext hmod, Pi.zero_apply,
          mul_eq_zero]
        right; simp; ring
      exact ⟨hsm1, hmem, hmem.integrable one_le_two, hcond⟩
    · rw [show Z_md t s = 0 from by ext ω; simp [Z_md, hmod]]
      exact ⟨stronglyMeasurable_const, MemLp.zero, integrable_zero _ _ _, condExp_zero.eventuallyEq⟩
  rw [tendstoInProb_finiteHorizonLaw_iff hDED.measurable_G hDED.measurable_Y, tendstoInProb_iff]
  intro ε hε
  have hL2 : ∀ T : ℕ, 0 < T →
      ∫ ω, ((T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, Z_md T s ω) ^ 2 ∂(P θ) ≤ 1 / (T : ℝ) := fun T hT ↦ by
    have hT_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    rw [show (fun ω ↦ ((T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, Z_md T s ω) ^ 2) =
        fun ω ↦ (T : ℝ)⁻¹ ^ 2 * (∑ s ∈ Finset.range (id T), Z_md T s ω) ^ 2 from by
          ext ω; dsimp only [id_eq]; ring,
      integral_const_mul, hmda.integral_sum_sq_eq T]
    have hquad_le : ∫ ω, rowPredictableQuadVar Z_md (fun _ ↦ ℱ) id (fun _ ↦ P θ) T ω ∂(P θ) ≤
        (T : ℝ) := by
      simp_rw [rowPredictableQuadVar_def]; simp only [id_eq]
      rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp]
      have hterm : ∀ s ∈ Finset.range T,
          ∫ ω, ((P θ)[fun ω' ↦ Z_md T s ω' ^ 2 | ℱ s]) ω ∂(P θ) ≤ (1 : ℝ) := fun s _ ↦ by
        rw [integral_condExp (ℱ.le s)]
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const 1)
          (ae_of_all _ fun ω ↦ by
            rw [← sq_abs]
            simpa using pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd T s ω) 2)).trans_eq (by simp)
      exact (Finset.sum_le_sum hterm).trans_eq (by simp)
    calc (T : ℝ)⁻¹ ^ 2 *
          ∫ ω, rowPredictableQuadVar Z_md (fun _ ↦ ℱ) id (fun _ ↦ P θ) T ω ∂(P θ)
        ≤ (T : ℝ)⁻¹ ^ 2 * (T : ℝ) := mul_le_mul_of_nonneg_left hquad_le (sq_nonneg _)
      _ = 1 / (T : ℝ) := by field_simp [hT_r.ne']
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).div_const (ε ^ 2))
  filter_upwards [eventually_gt_atTop 0] with T hT_pos
  have hae_feas : ∀ᵐ ω ∂(P θ), IsFeasiblePath T (finiteHorizonObs T G Y ω) := by
    have hlaw := finiteHorizonLaw_ae_feasible hDED hθ T
    rw [finiteHorizonLaw_def] at hlaw
    exact ae_of_ae_map
      (measurable_finiteHorizonObs T hDED.measurable_G hDED.measurable_Y).aemeasurable hlaw
  have hae_eq : ∀ᵐ ω ∂(P θ),
      ((phaseDetectCount K T (finiteHorizonObs T G Y ω) r : ℝ) -
        p θ r * (phaseActiveCount K T (finiteHorizonObs T G Y ω) r : ℝ)) / (T : ℝ) =
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, Z_md T s ω := by
    filter_upwards [hae_feas] with ω hfeas
    rw [div_eq_inv_mul]; congr 1
    rw [phaseDetectCount_apply, phaseActiveCount_apply, Nat.cast_sum, Nat.cast_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Z_md, finiteHorizonObs_apply]
    by_cases hmod : s.1 % K = r.1
    · cases hGs : G s.1 ω <;> cases hYs : Y s.1 ω
      · simp [hmod]
      · have hcontra := (isFeasiblePath_iff T _).mp hfeas s
        simp only [finiteHorizonObs_apply, hGs, hYs] at hcontra
        exact absurd (hcontra trivial) (by decide)
      · simp [hmod]
      · simp [hmod]
    · simp [hmod]
  have hS_sq_int : Integrable (fun ω ↦ ((T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, Z_md T s ω) ^ 2)
      (P θ) :=
    Integrable.of_bound
      ((measurable_const.mul (Finset.measurable_sum _ fun s _ ↦ hZ_meas T s)).pow_const
        2).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have habs : |(T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, Z_md T s ω| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        calc (T : ℝ)⁻¹ * |∑ s ∈ Finset.range T, Z_md T s ω|
            ≤ (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, |Z_md T s ω| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (T : ℝ)⁻¹ * ∑ _s ∈ Finset.range T, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hZ_bdd T s ω) (by positivity)
          _ = 1 := by
              have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT_pos.ne'
              simp [inv_mul_cancel₀ hT_ne]
      simpa using pow_le_pow_left₀ (abs_nonneg _) habs 2)
  have hmono_ae : (P θ).real {ω | ε ≤ dist (((phaseDetectCount K T (finiteHorizonObs T G Y ω) r : ℝ)
      - p θ r * (phaseActiveCount K T (finiteHorizonObs T G Y ω) r : ℝ)) / (T : ℝ)) 0} ≤
      (P θ).real {ω | ε ^ 2 ≤ ((T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, Z_md T s ω) ^ 2} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hae_eq] with ω hω hge
    simp only [Real.dist_eq, sub_zero] at hge ⊢
    rw [hω] at hge
    rw [← sq_abs ((T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, Z_md T s ω)]
    exact pow_le_pow_left₀ hε.le hge 2
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  exact hmono_ae.trans (((le_div_iff₀' hε2).mpr (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ sq_nonneg _) hS_sq_int (ε ^ 2))).trans
    (div_le_div_of_nonneg_right (by simpa only [one_div] using hL2 T hT_pos) hε2.le))

/-- Phase detection-count ratio convergence `S_r(T) / T →_{P_θ} γ_r(θ) p_r(θ) / K`
(`main.tex` L1554). -/
theorem tendstoInProb_phaseDetectCount_div (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (r : Fin K) :
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ) G Y)
      (fun T x ↦ (phaseDetectCount K T x r : ℝ) / (T : ℝ)) (γ θ r * p θ r / (K : ℝ)) := by
  have _ := hDED.isProbabilityMeasure hθ
  have _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  have hp_icc := hDED.p_mem_Icc hθ r
  rw [tendstoInProb_iff]; intro ε hε
  have hsum := ((tendstoInProb_iff.mp (tendstoInProb_phaseDetectCount_sub_prob_mul hDED hθ r))
    (ε / 2) (half_pos hε)).add
    ((tendstoInProb_iff.mp (tendstoInProb_phaseActiveCount_div hDED hθ r)) (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum
  refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_union_le _ _)
  simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, mem_union] at hx ⊢
  have hid : (phaseDetectCount K T x r : ℝ) / (T : ℝ) - γ θ r * p θ r / (K : ℝ) =
      ((phaseDetectCount K T x r : ℝ) - p θ r * (phaseActiveCount K T x r : ℝ)) / (T : ℝ) +
      p θ r * ((phaseActiveCount K T x r : ℝ) / (T : ℝ) - γ θ r / (K : ℝ)) := by ring
  rw [hid] at hx
  have htri : |((phaseDetectCount K T x r : ℝ) - p θ r * (phaseActiveCount K T x r : ℝ)) /
        (T : ℝ) + p θ r * ((phaseActiveCount K T x r : ℝ) / (T : ℝ) - γ θ r / (K : ℝ))| ≤
      |((phaseDetectCount K T x r : ℝ) - p θ r * (phaseActiveCount K T x r : ℝ)) / (T : ℝ)| +
      |(phaseActiveCount K T x r : ℝ) / (T : ℝ) - γ θ r / (K : ℝ)| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg hp_icc.1]; exact mul_le_of_le_one_left (abs_nonneg _) hp_icc.2
  by_contra hnot; push Not at hnot; linarith [hnot.1, hnot.2]

/-- Phase non-detection count ratio convergence
`(N_r(T) - S_r(T)) / T →_{P_θ} γ_r(θ) (1 - p_r(θ)) / K` (`main.tex` L1556). -/
theorem tendstoInProb_phaseMissCount_div (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (r : Fin K) :
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ) G Y)
      (fun T x ↦ ((phaseActiveCount K T x r - phaseDetectCount K T x r : ℕ) : ℝ) / (T : ℝ))
      (γ θ r * (1 - p θ r) / (K : ℝ)) := by
  have _ := hDED.isProbabilityMeasure hθ
  have _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  rw [tendstoInProb_iff]; intro ε hε
  have hsum := ((tendstoInProb_iff.mp (tendstoInProb_phaseActiveCount_div hDED hθ r))
    (ε / 2) (half_pos hε)).add
    ((tendstoInProb_iff.mp (tendstoInProb_phaseDetectCount_div hDED hθ r)) (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
    (measureReal_union_le _ _)
  filter_upwards [finiteHorizonLaw_ae_feasible hDED hθ T] with x hx_feas hx
  simp only [mem_ofPred_eq, Real.dist_eq, mem_union] at hx ⊢
  rw [Nat.cast_sub (phaseDetectCount_le_phaseActiveCount hx_feas r), sub_div] at hx
  have hid : (phaseActiveCount K T x r : ℝ) / (T : ℝ) - (phaseDetectCount K T x r : ℝ) / (T : ℝ) -
      γ θ r * (1 - p θ r) / (K : ℝ) =
      ((phaseActiveCount K T x r : ℝ) / (T : ℝ) - γ θ r / (K : ℝ)) -
      ((phaseDetectCount K T x r : ℝ) / (T : ℝ) - γ θ r * p θ r / (K : ℝ)) := by ring
  rw [hid] at hx
  by_contra hnot; push Not at hnot
  linarith [abs_sub ((phaseActiveCount K T x r : ℝ) / (T : ℝ) - γ θ r / (K : ℝ))
    ((phaseDetectCount K T x r : ℝ) / (T : ℝ) - γ θ r * p θ r / (K : ℝ)), hnot.1, hnot.2]

end EmpiricalCounts

/-! ### 3. Limiting Log-Likelihood, KL Identifiability, and Uniform Convergence -/

section LimitingCriterion

/-- Limiting per-step log-likelihood criterion
`m(θ) = K⁻¹ ∑_{r=0}^{K-1} γ_r(θ₀) [p_r(θ₀) log p_r(θ) + (1 - p_r(θ₀)) log(1 - p_r(θ))]`
(`main.tex` L1565–1570). -/
def dedLimLogLik {I₀ : Type*} (K : ℕ) (p : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (γ : EuclideanSpace ℝ I₀ → Fin K → ℝ) (θ₀ θ : EuclideanSpace ℝ I₀) : ℝ :=
  (K : ℝ)⁻¹ * ∑ r : Fin K,
    γ θ₀ r * (p θ₀ r * Real.log (p θ r) + (1 - p θ₀ r) * Real.log (1 - p θ r))

/-- Definitional equality for `dedLimLogLik`. -/
theorem dedLimLogLik_def {I₀ : Type*} (K : ℕ) (p : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (γ : EuclideanSpace ℝ I₀ → Fin K → ℝ) (θ₀ : EuclideanSpace ℝ I₀) :
    dedLimLogLik K p γ θ₀ = fun θ ↦ (K : ℝ)⁻¹ * ∑ r : Fin K,
      γ θ₀ r * (p θ₀ r * Real.log (p θ r) + (1 - p θ₀ r) * Real.log (1 - p θ r)) := by rfl

/-- Evaluation lemma for `dedLimLogLik`. -/
@[simp, grind =]
theorem dedLimLogLik_apply {I₀ : Type*} (K : ℕ) (p : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (γ : EuclideanSpace ℝ I₀ → Fin K → ℝ) (θ₀ θ : EuclideanSpace ℝ I₀) :
    dedLimLogLik K p γ θ₀ θ = (K : ℝ)⁻¹ * ∑ r : Fin K,
      γ θ₀ r * (p θ₀ r * Real.log (p θ r) + (1 - p θ₀ r) * Real.log (1 - p θ r)) := by rfl

/-- Continuity of the limiting log-likelihood `dedLimLogLik K p γ θ₀` on `Θ`. -/
theorem continuousOn_dedLimLogLik {I₀ : Type*} [Fintype I₀] {K : ℕ}
    {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    ContinuousOn (dedLimLogLik K p γ θ₀) Θ := by
  obtain ⟨eps, heps, hp_bdd⟩ := hAss.exists_prob_bounds
  obtain ⟨U, _hU, hΘU, hcont⟩ := hAss.exists_contDiffOn
  rw [dedLimLogLik_def]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun r _ ↦ ?_)
  have hp_cont : ContinuousOn (fun θ ↦ p θ r) Θ :=
    (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
      ((hcont r).continuousOn.mono hΘU).neg)).congr fun θ hθ ↦ hAss.p_eq hθ r
  exact continuousOn_const.mul ((continuousOn_const.mul
    (hp_cont.log fun θ hθ ↦ (heps.trans_le (hp_bdd θ hθ r).1).ne')).add
    (continuousOn_const.mul ((continuousOn_const.sub hp_cont).log fun θ hθ ↦
      (by linarith [(hp_bdd θ hθ r).2] : 0 < 1 - p θ r).ne')))

/-- Strict Kullback–Leibler identifiability of `dedLimLogLik K p γ θ₀` at `θ₀` on `Θ`
(`main.tex` L1572–1583). -/
theorem isKLIdentifiableOn_dedLimLogLik {I₀ : Type*} [Fintype I₀] {K : ℕ} (hK : 0 < K)
    {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) (hγ_nn : ∀ r : Fin K, 0 ≤ γ θ₀ r) :
    IsKLIdentifiableOn Θ (dedLimLogLik K p γ θ₀) θ₀ := by
  obtain ⟨eps, heps, hp_bdd⟩ := hAss.exists_prob_bounds
  have hp_ioo : ∀ θ ∈ Θ, ∀ r : Fin K, p θ r ∈ Set.Ioo (0 : ℝ) 1 := fun θ hθ r ↦
    ⟨heps.trans_le (hp_bdd θ hθ r).1, by linarith [(hp_bdd θ hθ r).2]⟩
  rw [isKLIdentifiableOn_iff]
  refine ⟨hAss.theta0_mem, fun θ hθ hne ↦ ?_⟩
  let D : Fin K → ℝ := fun r ↦
    p θ₀ r * Real.log (p θ₀ r / p θ r) + (1 - p θ₀ r) * Real.log ((1 - p θ₀ r) / (1 - p θ r))
  have hD_kl : ∀ r : Fin K,
      binaryKL ⟨p θ₀ r, (hp_ioo θ₀ hAss.theta0_mem r).1.le, (hp_ioo θ₀ hAss.theta0_mem r).2.le⟩
        ⟨p θ r, (hp_ioo θ hθ r).1.le, (hp_ioo θ hθ r).2.le⟩ = ENNReal.ofReal (D r) := fun r ↦
    binaryKL_of_pos_of_lt_one _ (hp_ioo θ hθ r).1 (hp_ioo θ hθ r).2
  have hD_pos_of_ne : ∀ r : Fin K, p θ₀ r ≠ p θ r → 0 < D r := fun r hp_ne ↦ by
    have hkl_ne :
        binaryKL ⟨p θ₀ r, (hp_ioo θ₀ hAss.theta0_mem r).1.le, (hp_ioo θ₀ hAss.theta0_mem r).2.le⟩
          ⟨p θ r, (hp_ioo θ hθ r).1.le, (hp_ioo θ hθ r).2.le⟩ ≠ 0 :=
      fun h0 ↦ hp_ne (congrArg Subtype.val (binaryKL_eq_zero_iff.mp h0))
    rw [hD_kl r] at hkl_ne
    exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hkl_ne)
  have hD_nn : ∀ r : Fin K, 0 ≤ D r := fun r ↦ by
    by_cases heq : p θ₀ r = p θ r
    · simp [D, heq, div_self (hp_ioo θ hθ r).1.ne', div_self (sub_pos.mpr (hp_ioo θ hθ r).2).ne']
    · exact (hD_pos_of_ne r heq).le
  have hdiff : dedLimLogLik K p γ θ₀ θ₀ - dedLimLogLik K p γ θ₀ θ =
      (K : ℝ)⁻¹ * ∑ r : Fin K, γ θ₀ r * D r := by
    rw [dedLimLogLik_apply, dedLimLogLik_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h0 := hp_ioo θ₀ hAss.theta0_mem r; have h1 := hp_ioo θ hθ r
    dsimp only [D]
    rw [Real.log_div h0.1.ne' h1.1.ne',
      Real.log_div (sub_pos.mpr h0.2).ne' (sub_pos.mpr h1.2).ne']; ring
  obtain ⟨r₀, hr₀_pos, hr₀_ne⟩ : ∃ r₀ : Fin K, 0 < γ θ₀ r₀ ∧ lam θ r₀ ≠ lam θ₀ r₀ := by
    by_contra hall; push Not at hall; exact hne (hAss.identifiable hθ hall)
  have hp_ne : p θ₀ r₀ ≠ p θ r₀ := by
    rw [hAss.p_eq hAss.theta0_mem r₀, hAss.p_eq hθ r₀]
    exact fun heq ↦ hr₀_ne (neg_inj.mp (Real.exp_injective (by linarith))).symm
  have hsum_pos : 0 < ∑ r : Fin K, γ θ₀ r * D r :=
    Finset.sum_pos' (fun r _ ↦ mul_nonneg (hγ_nn r) (hD_nn r))
      ⟨r₀, Finset.mem_univ r₀, mul_pos hr₀_pos (hD_pos_of_ne r₀ hp_ne)⟩
  have hpos : 0 < dedLimLogLik K p γ θ₀ θ₀ - dedLimLogLik K p γ θ₀ θ := by
    rw [hdiff]; exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hK)) hsum_pos
  linarith

/-- Uniform convergence in probability of `phaseLogLik K T p x θ / T` to `dedLimLogLik K p γ θ₀ θ`
over `Θ` (`main.tex` L1558–1562). -/
theorem tendstoInProb_sup_phaseLogLik_div {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T : ℕ ↦ (finiteHorizonLaw T (P θ₀) G Y).real
        {x | ∃ θ ∈ Θ, ε ≤ |phaseLogLik K T p x θ / (T : ℝ) - dedLimLogLik K p γ θ₀ θ|})
        atTop (𝓝 0) := by
  have _ := hDED.isProbabilityMeasure hAss.theta0_mem
  have _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  obtain ⟨eps, heps, hp_bdd⟩ := hAss.exists_prob_bounds
  let L_log : ℝ := |Real.log eps| + 1
  have hL_pos : 0 < L_log := by positivity
  have hlog_le : ∀ {q : ℝ}, eps ≤ q → q ≤ 1 - eps → |Real.log q| ≤ L_log := fun {q} hq1 hq2 ↦ by
    rw [abs_of_nonpos (Real.log_nonpos (heps.trans_le hq1).le (by linarith))]
    linarith [Real.log_le_log heps hq1, neg_le_abs (Real.log eps)]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  intro ε hε
  let η : ℝ := ε / (2 * (K : ℝ) * L_log)
  have hη_pos : 0 < η := by positivity
  have hsum_lim : Tendsto (fun T : ℕ ↦ ∑ r : Fin K,
      ((finiteHorizonLaw T (P θ₀) G Y).real
        {x | η ≤ dist ((phaseDetectCount K T x r : ℝ) / (T : ℝ))
          (γ θ₀ r * p θ₀ r / (K : ℝ))} +
      (finiteHorizonLaw T (P θ₀) G Y).real
        {x | η ≤ dist (((phaseActiveCount K T x r - phaseDetectCount K T x r : ℕ) : ℝ) / (T : ℝ))
          (γ θ₀ r * (1 - p θ₀ r) / (K : ℝ))})) atTop (𝓝 0) := by
    have h0 := tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun r _ ↦ by
      have ha := ((tendstoInProb_iff.mp (tendstoInProb_phaseDetectCount_div hDED
        hAss.theta0_mem r)) η hη_pos).add ((tendstoInProb_iff.mp
        (tendstoInProb_phaseMissCount_div hDED hAss.theta0_mem r)) η hη_pos)
      rwa [add_zero] at ha
    rwa [Finset.sum_const_zero] at h0
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum_lim
  refine (measureReal_mono (h₂ := measure_ne_top _ _) fun x hx ↦ ?_).trans
    ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun r _ ↦ measureReal_union_le _ _))
  obtain ⟨θ, hθ, hge⟩ := hx
  simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_union, mem_ofPred_eq, Real.dist_eq]
  by_contra hnot; push Not at hnot
  have hdiff : phaseLogLik K T p x θ / (T : ℝ) - dedLimLogLik K p γ θ₀ θ =
      ∑ r : Fin K,
        (((phaseDetectCount K T x r : ℝ) / (T : ℝ) - γ θ₀ r * p θ₀ r / (K : ℝ)) *
          Real.log (p θ r) +
        (((phaseActiveCount K T x r - phaseDetectCount K T x r : ℕ) : ℝ) / (T : ℝ) -
          γ θ₀ r * (1 - p θ₀ r) / (K : ℝ)) * Real.log (1 - p θ r)) := by
    rw [phaseLogLik_apply, dedLimLogLik_apply, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_div, mul_div_right_comm, mul_div_right_comm]; ring
  have hbound : |phaseLogLik K T p x θ / (T : ℝ) - dedLimLogLik K p γ θ₀ θ| < ε := by
    rw [hdiff]
    have hlt_sum : ∑ r : Fin K,
        |((phaseDetectCount K T x r : ℝ) / (T : ℝ) - γ θ₀ r * p θ₀ r / (K : ℝ)) *
          Real.log (p θ r) +
        (((phaseActiveCount K T x r - phaseDetectCount K T x r : ℕ) : ℝ) / (T : ℝ) -
          γ θ₀ r * (1 - p θ₀ r) / (K : ℝ)) * Real.log (1 - p θ r)| <
        ∑ _r : Fin K, (2 * L_log * η) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun r _ ↦ ?_
      have hr_p := hp_bdd θ hθ r
      have h1 := hlog_le hr_p.1 hr_p.2
      have h2 := hlog_le (q := 1 - p θ r) (by linarith [hr_p.2]) (by linarith [hr_p.1])
      have hlt1 : |((phaseDetectCount K T x r : ℝ) / (T : ℝ) - γ θ₀ r * p θ₀ r / (K : ℝ)) *
          Real.log (p θ r)| < L_log * η := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_lt
          (by rw [mul_comm]; exact mul_lt_mul_of_pos_left (hnot r).1 hL_pos)
      have hlt2 : |(((phaseActiveCount K T x r - phaseDetectCount K T x r : ℕ) : ℝ) / (T : ℝ) -
          γ θ₀ r * (1 - p θ₀ r) / (K : ℝ)) * Real.log (1 - p θ r)| < L_log * η := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_lt
          (by rw [mul_comm]; exact mul_lt_mul_of_pos_left (hnot r).2 hL_pos)
      exact (abs_add_le _ _).trans_lt (by linarith)
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (hlt_sum.trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η]
    field_simp [hK_pos.ne', hL_pos.ne']
  exact not_le_of_gt hbound hge

end LimitingCriterion

/-! ### 4. MLE Consistency, Linearization, Normality, Regularity, and Efficiency -/

section MLEEfficiency

private lemma norm_toEuclideanLin_le_card_sq_mul {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (D : Matrix I₀ I₀ ℝ) (v : EuclideanSpace ℝ I₀) {η : ℝ} (hη : 0 ≤ η)
    (hD : ∀ i j : I₀, |D i j| ≤ η) :
    ‖D.toEuclideanLin v‖ ≤ (Fintype.card I₀ : ℝ) ^ 2 * η * ‖v‖ := by
  have hcoord : ∀ i : I₀, |(D.toEuclideanLin v) i| ≤ (Fintype.card I₀ : ℝ) * η * ‖v‖ := fun i ↦ by
    change |∑ j : I₀, D i j * v j| ≤ _
    calc |∑ j : I₀, D i j * v j|
        ≤ ∑ j : I₀, |D i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : I₀, η * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hD i j) (PiLp.norm_apply_le v j) (abs_nonneg _) hη
      _ = (Fintype.card I₀ : ℝ) * η * ‖v‖ := by simp [mul_assoc]
  have hcard : (Fintype.card I₀ : ℝ) ≤ (Fintype.card I₀ : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card I₀) with hc | hc
    · simp [hc]
    · have : (1 : ℝ) ≤ (Fintype.card I₀ : ℝ) := by exact_mod_cast hc
      nlinarith
  have hsq : ‖D.toEuclideanLin v‖ ^ 2 ≤ ((Fintype.card I₀ : ℝ) ^ 2 * η * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : I₀, ‖(D.toEuclideanLin v) i‖ ^ 2
        ≤ ∑ _i : I₀, ((Fintype.card I₀ : ℝ) * η * ‖v‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (Fintype.card I₀ : ℝ) * ((Fintype.card I₀ : ℝ) * η * ‖v‖) ^ 2 := by simp
      _ ≤ (Fintype.card I₀ : ℝ) ^ 2 * ((Fintype.card I₀ : ℝ) * η * ‖v‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ((Fintype.card I₀ : ℝ) ^ 2 * η * ‖v‖) ^ 2 := by ring
  nlinarith [norm_nonneg (D.toEuclideanLin v),
    show 0 ≤ (Fintype.card I₀ : ℝ) ^ 2 * η * ‖v‖ by positivity]

private lemma inv_toEuclideanLin_cancel {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {A : Matrix I₀ I₀ ℝ} (hA : A.PosDef) (v : EuclideanSpace ℝ I₀) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  have hmul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  ext i; change (A⁻¹.mulVec (A.mulVec v.ofLp)) i = v i
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

private lemma inv_mul_inv_transpose_eq {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {A : Matrix I₀ I₀ ℝ} (hA : A.PosDef) : A⁻¹ * A * A⁻¹ᵀ = A⁻¹ := by
  have hmul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hsym : A⁻¹ᵀ = A⁻¹ := by simpa using hA.inv.isHermitian.eq
  rw [hmul, Matrix.one_mul, hsym]

private lemma mul_div_two_add_one_lt {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    a * (ε / (2 * a * b + 1)) * b < ε / 2 := by
  have hden : 0 < 2 * a * b + 1 := by positivity
  rw [show a * (ε / (2 * a * b + 1)) * b = ((2 * a * b) / (2 * a * b + 1)) * (ε / 2) by ring]
  exact (mul_lt_mul_of_pos_right ((div_lt_one hden).mpr (by linarith)) (half_pos hε)).trans_eq
    (one_mul _)

private noncomputable def tailBumpBCF {I₀ : Type*} [Fintype I₀] (R : ℝ) :
    EuclideanSpace ℝ I₀ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ min 1 (max 0 (‖z‖ - (R - 1))))
    (continuous_const.min (continuous_const.max (continuous_norm.sub continuous_const))) 1
    fun z ↦ by
      rw [Real.norm_of_nonneg (le_min zero_le_one (le_max_left 0 _))]; exact min_le_left _ _

private lemma isBoundedInProb_of_tendstoInDistribution_gaussian {I₀ : Type*} [Fintype I₀]
    [DecidableEq I₀] {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : (T : ℕ) → Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    {X : (T : ℕ) → Ω T → EuclideanSpace ℝ I₀} {S : Matrix I₀ I₀ ℝ} (hS : S.PosSemidef)
    (hX_meas : ∀ T, Measurable (X T))
    (hX : TendstoInDistribution X atTop (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀) P
      (multivariateGaussian 0 S)) :
    IsBoundedInProb atTop P X := by
  rw [isBoundedInProb_iff]; intro α hα
  have hint_sq : Integrable (fun z : EuclideanSpace ℝ I₀ ↦ ‖z‖ ^ 2) (multivariateGaussian 0 S) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
      (IsGaussian.memLp_id _ 2 (by simp))
  have htr_nn : 0 ≤ Matrix.trace S := by
    rw [← integral_sq_norm_multivariateGaussian hS]; exact integral_nonneg fun _ ↦ sq_nonneg _
  let R : ℝ := 1 + Real.sqrt (2 * (Matrix.trace S + 1) / α)
  have hR_gt1 : 1 < R := by
    have hsq_pos : 0 < Real.sqrt (2 * (Matrix.trace S + 1) / α) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hRm1_pos : 0 < R - 1 := sub_pos.mpr hR_gt1
  have hRm1_sq : (R - 1) ^ 2 = 2 * (Matrix.trace S + 1) / α := by
    rw [show R - 1 = Real.sqrt (2 * (Matrix.trace S + 1) / α) by ring]
    exact Real.sq_sqrt (by positivity)
  have hbf_bdd : ∀ z : EuclideanSpace ℝ I₀, ‖tailBumpBCF R z‖ ≤ 1 := fun z ↦ by
    change ‖min 1 (max 0 (‖z‖ - (R - 1)))‖ ≤ 1
    rw [Real.norm_of_nonneg (le_min zero_le_one (le_max_left 0 _))]; exact min_le_left _ _
  have hlim_le : ∫ z, tailBumpBCF R z ∂(multivariateGaussian 0 S) ≤ α / 2 := by
    have hpt : ∀ z : EuclideanSpace ℝ I₀, tailBumpBCF R z ≤ ‖z‖ ^ 2 / (R - 1) ^ 2 := fun z ↦ by
      change min 1 (max 0 (‖z‖ - (R - 1))) ≤ ‖z‖ ^ 2 / (R - 1) ^ 2
      by_cases hz : ‖z‖ ≤ R - 1
      · rw [max_eq_left (by linarith), min_eq_right zero_le_one]; positivity
      · push Not at hz
        exact (min_le_left _ _).trans ((one_le_div (sq_pos_of_pos hRm1_pos)).mpr
          (pow_le_pow_left₀ hRm1_pos.le hz.le 2))
    have hbf_int : Integrable (fun z ↦ tailBumpBCF R z) (multivariateGaussian 0 S) :=
      Integrable.of_bound (tailBumpBCF R).continuous.aestronglyMeasurable 1 (ae_of_all _ hbf_bdd)
    calc ∫ z, tailBumpBCF R z ∂(multivariateGaussian 0 S)
        ≤ (∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian 0 S)) / (R - 1) ^ 2 := by
          rw [← integral_div]; exact integral_mono hbf_int (hint_sq.div_const _) hpt
      _ ≤ (Matrix.trace S + 1) / (R - 1) ^ 2 := by
          rw [integral_sq_norm_multivariateGaussian hS]
          exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = α / 2 := by rw [hRm1_sq]; field_simp [hα.ne', (by linarith : Matrix.trace S + 1 ≠ 0)]
  refine ⟨R, zero_lt_one.trans hR_gt1, ?_⟩
  have hev := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX.forall_aemeasurable
    aemeasurable_id).mp hX (tailBumpBCF R)).eventually (gt_mem_nhds (by linarith :
    ∫ z, tailBumpBCF R z ∂(multivariateGaussian 0 S) < α))
  filter_upwards [hev] with T hT
  have hmeas_set : MeasurableSet {ω | R < ‖X T ω‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp (hX_meas T))
  have hint_bf : Integrable (fun ω ↦ tailBumpBCF R (X T ω)) (P T) :=
    Integrable.of_bound
      ((tailBumpBCF R).continuous.measurable.comp (hX_meas T)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ hbf_bdd (X T ω))
  have hprob_le : (P T).real {ω | R < ‖X T ω‖} ≤ ∫ ω, tailBumpBCF R (X T ω) ∂(P T) := by
    calc (P T).real {ω | R < ‖X T ω‖}
        = ∫ ω, {ω | R < ‖X T ω‖}.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P T) := by
          rw [integral_indicator hmeas_set, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ ω, tailBumpBCF R (X T ω) ∂(P T) :=
          integral_mono ((integrable_const 1).indicator hmeas_set) hint_bf fun ω ↦ by
            by_cases hω : R < ‖X T ω‖
            · rw [Set.indicator_of_mem hω]
              exact le_min le_rfl (le_max_of_le_right (by linarith))
            · rw [Set.indicator_of_notMem hω]
              exact le_min zero_le_one (le_max_left 0 _)
  exact hprob_le.trans_lt hT

variable {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K}
  {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
  {P : EuclideanSpace ℝ I₀ → Measure Ω} {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
  {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool} {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ}
  {θ₀ : EuclideanSpace ℝ I₀}

/-- **Consistency of the DED MLE (`thm:mle_efficient` (1), `main.tex` L572, L1584–1587)**:
any sequence of DED MLEs `θ_hat` converges in `P_{θ₀, T}`-probability to `θ₀`. -/
theorem ded_mle_consistent (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hMLE : ∀ T : ℕ, ∀ x : Fin T → Bool × Bool, IsFeasiblePath T x →
      IsDEDMLE K T p Θ x (θ_hat T x)) :
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y) θ_hat θ₀ := by
  have _ := hDED.isProbabilityMeasure hAss.theta0_mem
  have _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  have hγ_nn : ∀ r : Fin K, 0 ≤ γ θ₀ r := fun r ↦
    ((isGatingFreqConvergent_iff.mp hDED.isGatingFreqConvergent θ₀ hAss.theta0_mem r).1).1
  rw [tendstoInProb_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hgap⟩ := exists_gap_of_isKLIdentifiableOn hAss.isCompact
    (continuousOn_dedLimLogLik hAss) (isKLIdentifiableOn_dedLimLogLik hK hAss hγ_nn) hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendstoInProb_sup_phaseLogLik_div hDED hAss (δ / 2) (half_pos hδ_pos))
  filter_upwards [eventually_gt_atTop 0] with T hT_pos
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [finiteHorizonLaw_ae_feasible hDED hAss.theta0_mem T] with x hx_feas hdist
  obtain ⟨hhat_mem, hhat_max⟩ := isDEDMLE_iff.mp (hMLE T x hx_feas)
  have hle_M : phaseLogLik K T p x θ₀ / (T : ℝ) ≤ phaseLogLik K T p x (θ_hat T x) / (T : ℝ) :=
    div_le_div_of_nonneg_right (hhat_max θ₀ hAss.theta0_mem) (Nat.cast_nonneg T)
  have hle_m := hgap (θ_hat T x) hhat_mem hdist
  by_contra hnot; push Not at hnot
  linarith [(abs_lt.mp (hnot θ₀ hAss.theta0_mem)).1, (abs_lt.mp (hnot (θ_hat T x) hhat_mem)).2]

variable [DecidableEq I₀]

/-- **Asymptotic Linearization of the DED MLE (`eq:linearization_final`, `main.tex` L1645–1655)**:
`√T • (θ_hat T - θ₀) - I₀⁻¹ Δ_T(θ₀) →_{P_{θ₀, T}} 0`. -/
theorem ded_mle_linearization (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hMLE : ∀ T : ℕ, ∀ x : Fin T → Bool × Bool, IsFeasiblePath T x →
      IsDEDMLE K T p Θ x (θ_hat T x)) :
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_hat T x - θ₀) -
        (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹.toEuclideanLin
          (dedNormalizedScore K T hK p lam θ₀ x)) 0 := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  let I₀_mat := fisherInfoRate K p lam (γ θ₀) θ₀
  have hI₀ : I₀_mat.PosDef := hAss.fisherInfoRate_posDef
  obtain ⟨ρ₁, hρ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hAss.theta0_mem_interior
  obtain ⟨ρ₂, hρ₂_pos, C, hC0, _hball₂, htay⟩ := exists_ball_binScore_taylor hAss
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
  let M_inv : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat⁻¹‖ + 1
  have hM_pos : 0 < M_inv := by positivity
  have hdet_lin : ∀ (T : ℕ), 0 < T → ∀ (x : Fin T → Bool × Bool) (η : ℝ), 0 ≤ η →
      IsFeasiblePath T x → ‖θ_hat T x - θ₀‖ < ρ →
      (∀ i j : I₀, |(empHessAvg K T hK lam x θ₀ + I₀_mat) i j| ≤ η) →
      ‖Real.sqrt (T : ℝ) • (θ_hat T x - θ₀) -
          I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x)‖ ≤
        M_inv * (C * ‖θ_hat T x - θ₀‖ + (Fintype.card I₀ : ℝ) ^ 2 * η) *
          ‖Real.sqrt (T : ℝ) • (θ_hat T x - θ₀)‖ := by
    intro T hT_pos x η hη hx_feas hlt hD
    have hT_rpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
    have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_rpos
    have hT_sq : (T : ℝ) = Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
      (Real.mul_self_sqrt hT_rpos.le).symm
    have hmem_int : θ_hat T x ∈ interior Θ :=
      hball₁ (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt.trans_le (min_le_left _ _))
    have hloc_max : IsLocalMax (phaseLogLik K T p x) (θ_hat T x) :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hmem_int) fun θ hθ ↦
        (isDEDMLE_iff.mp (hMLE T x hx_feas)).2 θ hθ
    have hgrad_zero : phaseLogLikGrad K T hK p lam x (θ_hat T x) = 0 := by
      rw [← gradient_phaseLogLik hK hAss hmem_int hx_feas]
      simp [gradient, hloc_max.fderiv_eq_zero]
    let h : EuclideanSpace ℝ I₀ := θ_hat T x - θ₀
    let v : EuclideanSpace ℝ I₀ := Real.sqrt (T : ℝ) • h
    let Δ : EuclideanSpace ℝ I₀ := dedNormalizedScore K T hK p lam θ₀ x
    let D : Matrix I₀ I₀ ℝ := empHessAvg K T hK lam x θ₀ + I₀_mat
    have hsum_eq : -phaseLogLikGrad K T hK p lam x θ₀ -
        (phaseLogLikHess K T hK lam x θ₀).toEuclideanLin h =
        ∑ t : Fin T, boolVal (x t).1 •
          (binScore (fun ϑ ↦ p ϑ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩)
              (fun ϑ ↦ lam ϑ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 (θ₀ + h) -
            binScore (fun ϑ ↦ p ϑ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩)
              (fun ϑ ↦ lam ϑ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 θ₀ -
            (binHessian (fun ϑ ↦ lam ϑ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 θ₀).toEuclideanLin
              h) := by
      have h0 : phaseLogLikGrad K T hK p lam x (θ₀ + h) = 0 := by
        simpa [h, add_sub_cancel] using hgrad_zero
      rw [show -phaseLogLikGrad K T hK p lam x θ₀ =
            phaseLogLikGrad K T hK p lam x (θ₀ + h) - phaseLogLikGrad K T hK p lam x θ₀ by
          rw [h0, zero_sub],
        phaseLogLikGrad_apply, phaseLogLikGrad_apply, phaseLogLikHess_apply,
        map_sum Matrix.toEuclideanLin, LinearMap.sum_apply, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, smul_sub]
    have hsum_le : ‖-phaseLogLikGrad K T hK p lam x θ₀ -
        (phaseLogLikHess K T hK lam x θ₀).toEuclideanLin h‖ ≤ (T : ℝ) * (C * ‖h‖ ^ 2) := by
      rw [hsum_eq]
      calc ‖∑ t : Fin T, boolVal (x t).1 • _‖
          ≤ ∑ t : Fin T, ‖boolVal (x t).1 • _‖ := norm_sum_le _ _
        _ ≤ ∑ _t : Fin T, (C * ‖h‖ ^ 2) := Finset.sum_le_sum fun t _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (boolVal_nonneg _)]
            exact (mul_le_of_le_one_left (norm_nonneg _) (boolVal_le_one _)).trans
              (htay ⟨t.1 % K, Nat.mod_lt t.1 hK⟩ (x t).2 h (hlt.trans_le (min_le_right _ _)))
        _ = (T : ℝ) * (C * ‖h‖ ^ 2) := by simp
    have htay_v : ‖-Δ - (empHessAvg K T hK lam x θ₀).toEuclideanLin v‖ ≤ C * ‖h‖ * ‖v‖ := by
      have hinv : (T : ℝ)⁻¹ * Real.sqrt (T : ℝ) = (Real.sqrt (T : ℝ))⁻¹ :=
        mul_right_cancel₀ hsqrt_pos.ne' (by
          rw [mul_assoc, Real.mul_self_sqrt hT_rpos.le, inv_mul_cancel₀ hT_rpos.ne',
            inv_mul_cancel₀ hsqrt_pos.ne'])
      have hscale : -Δ - (empHessAvg K T hK lam x θ₀).toEuclideanLin v =
          (Real.sqrt (T : ℝ))⁻¹ • (-phaseLogLikGrad K T hK p lam x θ₀ -
            (phaseLogLikHess K T hK lam x θ₀).toEuclideanLin h) := by
        dsimp only [Δ, v]
        rw [dedNormalizedScore_eq_phaseLogLikGrad, empHessAvg_apply,
          map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, LinearMap.map_smul, smul_smul,
          smul_sub, smul_neg, hinv]
      rw [hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
      calc (Real.sqrt (T : ℝ))⁻¹ * ‖-phaseLogLikGrad K T hK p lam x θ₀ -
              (phaseLogLikHess K T hK lam x θ₀).toEuclideanLin h‖
          ≤ (Real.sqrt (T : ℝ))⁻¹ * ((T : ℝ) * (C * ‖h‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hsqrt_pos.le)
        _ = C * ‖h‖ * (Real.sqrt (T : ℝ) * ‖h‖) := by
            apply mul_left_cancel₀ hsqrt_pos.ne'
            rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
            calc (T : ℝ) * (C * ‖h‖ ^ 2)
                = (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) * (C * ‖h‖ ^ 2) := by
                  rw [Real.mul_self_sqrt hT_rpos.le]
              _ = Real.sqrt (T : ℝ) * (C * ‖h‖ * (Real.sqrt (T : ℝ) * ‖h‖)) := by ring
        _ = C * ‖h‖ * ‖v‖ := by dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
    have hsplit : I₀_mat.toEuclideanLin v - Δ =
        (-Δ - (empHessAvg K T hK lam x θ₀).toEuclideanLin v) + D.toEuclideanLin v := by
      dsimp only [D]; rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply]; abel
    have hnorm_inner : ‖I₀_mat.toEuclideanLin v - Δ‖ ≤
        (C * ‖h‖ + (Fintype.card I₀ : ℝ) ^ 2 * η) * ‖v‖ := by
      rw [hsplit]
      calc ‖(-Δ - (empHessAvg K T hK lam x θ₀).toEuclideanLin v) + D.toEuclideanLin v‖
          ≤ ‖-Δ - (empHessAvg K T hK lam x θ₀).toEuclideanLin v‖ + ‖D.toEuclideanLin v‖ :=
            norm_add_le _ _
        _ ≤ C * ‖h‖ * ‖v‖ + (Fintype.card I₀ : ℝ) ^ 2 * η * ‖v‖ :=
            add_le_add htay_v (norm_toEuclideanLin_le_card_sq_mul D v hη hD)
        _ = (C * ‖h‖ + (Fintype.card I₀ : ℝ) ^ 2 * η) * ‖v‖ := by ring
    change ‖v - I₀_mat⁻¹.toEuclideanLin Δ‖ ≤ _
    rw [show v - I₀_mat⁻¹.toEuclideanLin Δ = I₀_mat⁻¹.toEuclideanLin (I₀_mat.toEuclideanLin v - Δ)
        from by rw [map_sub, inv_toEuclideanLin_cancel hI₀ v],
      ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat⁻¹ (I₀_mat.toEuclideanLin v - Δ)‖
        ≤ M_inv * ‖I₀_mat.toEuclideanLin v - Δ‖ :=
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat⁻¹).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (by dsimp [M_inv]; linarith) (norm_nonneg _))
      _ ≤ M_inv * ((C * ‖h‖ + (Fintype.card I₀ : ℝ) ^ 2 * η) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hnorm_inner hM_pos.le
      _ = M_inv * (C * ‖h‖ + (Fintype.card I₀ : ℝ) ^ 2 * η) * ‖v‖ := by ring
  have hhess_law : ∀ i j : I₀, TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ empHessAvg K T hK lam x θ₀ i j) (-I₀_mat i j) := fun i j ↦
    (tendstoInProb_finiteHorizonLaw_iff hDED.measurable_G hDED.measurable_Y _ _).mpr
      (tendstoInProb_empHessAvg hDED hAss i j)
  have hscore_bdd := isBoundedInProb_of_tendstoInDistribution_gaussian hI₀.posSemidef
    (fun T ↦ measurable_dedNormalizedScore K T hK p lam θ₀)
    (ded_score_tendstoInDistribution hDED hAss)
  rw [tendstoInProb_iff]; intro ε hε; rw [Metric.tendsto_nhds]; intro α hα
  obtain ⟨R, hR_pos, hR_ev⟩ := (isBoundedInProb_iff.mp hscore_bdd) (α / 3) (by positivity)
  let B : ℝ := 2 * M_inv * R
  have hB_pos : 0 < B := by positivity
  let δ' : ℝ := min (min ρ (1 / (4 * M_inv * (C + 1)))) (ε / (2 * (M_inv * (C + 1)) * B + 1))
  let η' : ℝ := min (1 / (4 * M_inv * ((Fintype.card I₀ : ℝ) ^ 2 + 1)))
    (ε / (2 * (M_inv * ((Fintype.card I₀ : ℝ) ^ 2 + 1)) * B + 1))
  have hδ'_pos : 0 < δ' := lt_min (lt_min hρ_pos (by positivity)) (by positivity)
  have hη'_pos : 0 < η' := lt_min (by positivity) (by positivity)
  have hcons_ev := ((tendstoInProb_iff.mp (ded_mle_consistent hDED hAss hMLE)) δ'
    hδ'_pos).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < α / 3))
  have hhess_ev : ∀ᶠ T : ℕ in atTop,
      ∑ p_ij : I₀ × I₀, (finiteHorizonLaw T (P θ₀) G Y).real
        {x | η' ≤ dist (empHessAvg K T hK lam x θ₀ p_ij.1 p_ij.2) (-I₀_mat p_ij.1 p_ij.2)} <
        α / 3 := by
    have hsum : Tendsto (fun T : ℕ ↦ ∑ p_ij : I₀ × I₀, (finiteHorizonLaw T (P θ₀) G Y).real
        {x | η' ≤ dist (empHessAvg K T hK lam x θ₀ p_ij.1 p_ij.2) (-I₀_mat p_ij.1 p_ij.2)})
        atTop (𝓝 0) := by
      have h0 := tendsto_finsetSum (Finset.univ : Finset (I₀ × I₀)) fun p_ij _ ↦
        (tendstoInProb_iff.mp (hhess_law p_ij.1 p_ij.2)) η' hη'_pos
      rwa [Finset.sum_const_zero] at h0
    exact hsum.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < α / 3))
  filter_upwards [eventually_gt_atTop 0, hR_ev, hcons_ev, hhess_ev] with T hT_pos hRT hconsT hhessT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let μ := finiteHorizonLaw T (P θ₀) G Y
  let E_cons : Set (Fin T → Bool × Bool) := {x | δ' ≤ dist (θ_hat T x) θ₀}
  let E_score : Set (Fin T → Bool × Bool) := {x | R < ‖dedNormalizedScore K T hK p lam θ₀ x‖}
  let E_hess : Set (Fin T → Bool × Bool) := ⋃ p_ij ∈ (Finset.univ : Finset (I₀ × I₀)),
    {x | η' ≤ dist (empHessAvg K T hK lam x θ₀ p_ij.1 p_ij.2) (-I₀_mat p_ij.1 p_ij.2)}
  have hsub_ae : ({x | ε ≤ dist (Real.sqrt (T : ℝ) • (θ_hat T x - θ₀) -
      I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x)) 0} :
        Set (Fin T → Bool × Bool)) ≤ᵐ[μ] (E_cons ∪ E_score) ∪ E_hess := by
    filter_upwards [finiteHorizonLaw_ae_feasible hDED hAss.theta0_mem T] with x hx_feas hge
    by_contra hnot
    simp only [mem_union, not_or, E_cons, E_score, E_hess, mem_iUnion, Finset.mem_univ,
      exists_true_left, mem_ofPred_eq, not_exists, not_le, not_lt, Prod.forall,
      Real.dist_eq, sub_neg_eq_add] at hnot
    obtain ⟨⟨hh_lt, hscore_le⟩, hD_lt⟩ := hnot
    rw [dist_eq_norm] at hh_lt
    have hlin := hdet_lin T hT_pos x η' hη'_pos.le hx_feas
      (hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))) (fun i j ↦ (hD_lt i j).le)
    have hC_fac : M_inv * (C * ‖θ_hat T x - θ₀‖) ≤ 1 / 4 := by
      have h1 : ‖θ_hat T x - θ₀‖ ≤ 1 / (4 * M_inv * (C + 1)) :=
        hh_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      calc M_inv * (C * ‖θ_hat T x - θ₀‖)
          ≤ M_inv * ((C + 1) * (1 / (4 * M_inv * (C + 1)))) := by gcongr; linarith
        _ = 1 / 4 := by field_simp [hM_pos.ne', (by linarith : C + 1 ≠ 0)]
    have hη_fac : M_inv * ((Fintype.card I₀ : ℝ) ^ 2 * η') ≤ 1 / 4 := by
      have h1 : η' ≤ 1 / (4 * M_inv * ((Fintype.card I₀ : ℝ) ^ 2 + 1)) := min_le_left _ _
      calc M_inv * ((Fintype.card I₀ : ℝ) ^ 2 * η')
          ≤ M_inv * (((Fintype.card I₀ : ℝ) ^ 2 + 1) *
              (1 / (4 * M_inv * ((Fintype.card I₀ : ℝ) ^ 2 + 1)))) := by gcongr; linarith
        _ = 1 / 4 := by
            field_simp [hM_pos.ne', (by positivity : (Fintype.card I₀ : ℝ) ^ 2 + 1 ≠ 0)]
    have hhalf : ‖Real.sqrt (T : ℝ) • (θ_hat T x - θ₀) -
        I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x)‖ ≤
        (1 / 2) * ‖Real.sqrt (T : ℝ) • (θ_hat T x - θ₀)‖ :=
      hlin.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hinv_Δ : ‖I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x)‖ ≤ M_inv * R := by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
      exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat⁻¹).le_opNorm _).trans
        (mul_le_mul (by dsimp [M_inv]; linarith) hscore_le (norm_nonneg _) hM_pos.le)
    have hv_le_B : ‖Real.sqrt (T : ℝ) • (θ_hat T x - θ₀)‖ ≤ B := by
      have hrev := norm_sub_norm_le (Real.sqrt (T : ℝ) • (θ_hat T x - θ₀))
        (I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x))
      dsimp only [B]; linarith
    have hε1 : M_inv * (C * ‖θ_hat T x - θ₀‖) * B < ε / 2 := by
      have h1 : ‖θ_hat T x - θ₀‖ ≤ ε / (2 * (M_inv * (C + 1)) * B + 1) :=
        hh_lt.le.trans (min_le_right _ _)
      have h2 : M_inv * (C * ‖θ_hat T x - θ₀‖) * B ≤
          (M_inv * (C + 1)) * (ε / (2 * (M_inv * (C + 1)) * B + 1)) * B := by
        rw [mul_assoc M_inv (C + 1)]; gcongr; linarith
      exact h2.trans_lt (mul_div_two_add_one_lt (by positivity) hB_pos hε)
    have hε2 : M_inv * ((Fintype.card I₀ : ℝ) ^ 2 * η') * B < ε / 2 := by
      have h1 : η' ≤ ε / (2 * (M_inv * ((Fintype.card I₀ : ℝ) ^ 2 + 1)) * B + 1) := min_le_right _ _
      have h2 : M_inv * ((Fintype.card I₀ : ℝ) ^ 2 * η') * B ≤
          (M_inv * ((Fintype.card I₀ : ℝ) ^ 2 + 1)) *
            (ε / (2 * (M_inv * ((Fintype.card I₀ : ℝ) ^ 2 + 1)) * B + 1)) * B := by
        rw [mul_assoc M_inv ((Fintype.card I₀ : ℝ) ^ 2 + 1)]; gcongr; linarith
      exact h2.trans_lt (mul_div_two_add_one_lt (by positivity) hB_pos hε)
    have hlt_ε : ‖Real.sqrt (T : ℝ) • (θ_hat T x - θ₀) -
        I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x)‖ < ε := by
      have hmulB := hlin.trans (mul_le_mul_of_nonneg_left hv_le_B (by positivity))
      linarith
    rw [dist_zero_right] at hge
    exact not_le_of_gt hlt_ε hge
  have hle_sum : μ.real {x | ε ≤ dist (Real.sqrt (T : ℝ) • (θ_hat T x - θ₀) -
      I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x)) 0} ≤
      μ.real E_cons + μ.real E_score +
      ∑ p_ij : I₀ × I₀, μ.real
        {x | η' ≤ dist (empHessAvg K T hK lam x θ₀ p_ij.1 p_ij.2) (-I₀_mat p_ij.1 p_ij.2)} :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
      ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) (measureReal_biUnion_finset_le _ _)))
  linarith

/-- **Asymptotic Normality of the DED MLE (`thm:mle_efficient` (2), `main.tex` L573–574,
L1656–1658)**: `√T • (θ_hat T - θ₀) ⇒ N(0, I₀⁻¹)` under `P_{θ₀, T}`. -/
theorem ded_mle_asymptotic_normal (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hMLE : ∀ T : ℕ, ∀ x : Fin T → Bool × Bool, IsFeasiblePath T x →
      IsDEDMLE K T p Θ x (θ_hat T x)) :
    let _ := hDED.isProbabilityMeasure hAss.theta0_mem
    let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
      @isProbabilityMeasure_finiteHorizonLaw _ _ T (P θ₀)
        (hDED.isProbabilityMeasure hAss.theta0_mem) G Y hDED.measurable_G hDED.measurable_Y
    TendstoInDistribution (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (θ_hat T x - θ₀)) atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  let I₀_mat := fisherInfoRate K p lam (γ θ₀) θ₀
  have hI₀ : I₀_mat.PosDef := hAss.fisherInfoRate_posDef
  have hcont_lin : Continuous (fun z : EuclideanSpace ℝ I₀ ↦ I₀_mat⁻¹.toEuclideanLin z) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat⁻¹).continuous.congr fun z ↦
      Matrix.toEuclideanCLM_apply I₀_mat⁻¹ z
  have hlin_dist0 := (ded_score_tendstoInDistribution hDED hAss).continuous_comp hcont_lin
  have hmap_eq : (multivariateGaussian 0 I₀_mat).map (fun z ↦ I₀_mat⁻¹.toEuclideanLin z) =
      (multivariateGaussian 0 I₀_mat⁻¹).map id := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ I₀) hI₀.posSemidef I₀_mat⁻¹ 0
    simp only [add_zero, map_zero, inv_mul_inv_transpose_eq hI₀] at haff
    rw [haff, Measure.map_id]
  have hlin_dist : TendstoInDistribution
      (fun (T : ℕ) x ↦ I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x)) atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun T ↦ finiteHorizonLaw T (P θ₀) G Y) (multivariateGaussian 0 I₀_mat⁻¹) :=
    ⟨hlin_dist0.forall_aemeasurable, aemeasurable_id,
      (Subtype.ext hmap_eq :
        (⟨(multivariateGaussian 0 I₀_mat).map (fun z ↦ I₀_mat⁻¹.toEuclideanLin z),
          inferInstance⟩ : ProbabilityMeasure _) =
        ⟨(multivariateGaussian 0 I₀_mat⁻¹).map id, inferInstance⟩) ▸ hlin_dist0.tendsto⟩
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin_dist
    (fun T ↦ (measurable_of_finite _).aemeasurable) fun ε hε ↦ ?_
  refine ((tendstoInProb_iff.mp (ded_mle_linearization hDED hAss hMLE)) ε hε).congr fun T ↦
    congrArg (finiteHorizonLaw T (P θ₀) G Y).real ?_
  ext x; simp [dist_eq_norm, I₀_mat]

/-- **Local Regularity of the DED MLE (`thm:mle_efficient` (3), `main.tex` L575–581, L1660–1712)**:
for every local perturbation `h : EuclideanSpace ℝ I₀`,
`√T • (θ_hat T - θ₀ - (√T)⁻¹ • h) ⇒ N(0, I₀⁻¹)` under `P_{θ₀ + h / √T, T}`. -/
theorem ded_mle_regular (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hMLE : ∀ T : ℕ, ∀ x : Fin T → Bool × Bool, IsFeasiblePath T x →
      IsDEDMLE K T p Θ x (θ_hat T x))
    (h : EuclideanSpace ℝ I₀) :
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    TendstoInDistribution
      (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (θ_hat T x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h)) atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun T ↦ safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))
      (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  let I₀_mat := fisherInfoRate K p lam (γ θ₀) θ₀
  have hI₀ : I₀_mat.PosDef := hAss.fisherInfoRate_posDef
  let P₀ : (T : ℕ) → Measure (Fin T → Bool × Bool) := fun T ↦ finiteHorizonLaw T (P θ₀) G Y
  let Q : (T : ℕ) → Measure (Fin T → Bool × Bool) :=
    fun T ↦ safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h)
  let Δ_seq : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀ :=
    fun T ↦ dedNormalizedScore K T hK p lam θ₀
  let Λ_seq : (T : ℕ) → (Fin T → Bool × Bool) → ℝ :=
    fun T ↦ dedLLR Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h) θ₀
  let R_seq : (T : ℕ) → (Fin T → Bool × Bool) → ℝ := fun T x ↦
    Λ_seq T x - (⟪h, Δ_seq T x⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)
  have hscore_shift : TendstoInDistribution Δ_seq atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀) Q
      (multivariateGaussian (0 + I₀_mat.toEuclideanLin h) I₀_mat) :=
    tendstoInDistribution_multivariateGaussian_shift_of_linear_expansion
      (Δ_seq := Δ_seq) (Λ_seq := Λ_seq) (R_seq := R_seq) (μ := 0) (h := h) (I_mat := I₀_mat)
      hI₀.posSemidef (ded_score_tendstoInDistribution hDED hAss) HasLaw.id HasLaw.id
      (fun T ↦ (measurable_dedNormalizedScore K T hK p lam θ₀).aemeasurable)
      (fun T ↦ (measurable_dedLLR Θ P G Y θ₀ T _ _).aemeasurable)
      (Eventually.of_forall fun T x ↦ by dsimp only [R_seq]; rw [inner_zero_right]; ring)
      (fun ε hε ↦ ((tendstoInProb_iff.mp
          (prop_lan_expansion hDED hAss ⟨‖h‖, fun _ ↦ le_rfl⟩)) ε hε).congr fun T ↦
        congrArg (P₀ T).real (by ext x; simp [R_seq, Λ_seq, Δ_seq, I₀_mat]))
      (Eventually.of_forall fun T ↦ by
        dsimp only [Q, P₀]; rw [← safeLaw_base Θ P G Y hAss.theta0_mem T]
        exact safeLaw_absolutelyContinuous hDED hAss T _ _)
      (Eventually.of_forall fun T ↦ by
        dsimp only [Q, P₀]; rw [← safeLaw_base Θ P G Y hAss.theta0_mem T]
        exact safeLaw_rnDeriv_ae_eq_exp_dedLLR hDED hAss T _ _)
  have hcont_aff : Continuous (fun z : EuclideanSpace ℝ I₀ ↦ I₀_mat⁻¹.toEuclideanLin z + (-h)) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat⁻¹).continuous.congr fun z ↦
      Matrix.toEuclideanCLM_apply I₀_mat⁻¹ z).add continuous_const
  have hlin_Q0 := hscore_shift.continuous_comp hcont_aff
  have hmap_Q : (multivariateGaussian (0 + I₀_mat.toEuclideanLin h) I₀_mat).map
      (fun z ↦ I₀_mat⁻¹.toEuclideanLin z + (-h)) = (multivariateGaussian 0 I₀_mat⁻¹).map id := by
    rw [zero_add, TauCeti.Probability.map_affine_multivariateGaussian _ hI₀.posSemidef I₀_mat⁻¹
      (-h), inv_toEuclideanLin_cancel hI₀ h, add_neg_cancel, inv_mul_inv_transpose_eq hI₀,
      Measure.map_id]
  have hlin_Q : TendstoInDistribution
      (fun (T : ℕ) x ↦ I₀_mat⁻¹.toEuclideanLin (Δ_seq T x) + (-h)) atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀) Q (multivariateGaussian 0 I₀_mat⁻¹) :=
    ⟨hlin_Q0.forall_aemeasurable, aemeasurable_id,
      (Subtype.ext hmap_Q :
        (⟨(multivariateGaussian (0 + I₀_mat.toEuclideanLin h) I₀_mat).map
          (fun z ↦ I₀_mat⁻¹.toEuclideanLin z + (-h)), inferInstance⟩ : ProbabilityMeasure _) =
        ⟨(multivariateGaussian 0 I₀_mat⁻¹).map id, inferInstance⟩) ▸ hlin_Q0.tendsto⟩
  have hcont_Q : IsContiguous atTop Q P₀ :=
    (prop_lan_contiguity hDED hAss ⟨‖h‖, fun _ ↦ le_rfl⟩).2
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin_Q
    (fun T ↦ (measurable_of_finite _).aemeasurable) fun ε hε ↦ ?_
  have hP0_lim : Tendsto (fun T : ℕ ↦ (P₀ T).real {x | ε ≤
      dist (Real.sqrt (T : ℝ) • (θ_hat T x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h))
        (I₀_mat⁻¹.toEuclideanLin (Δ_seq T x) + (-h))}) atTop (𝓝 0) := by
    refine ((tendstoInProb_iff.mp (ded_mle_linearization hDED hAss hMLE)) ε hε).congr'
      ((eventually_gt_atTop 0).mono fun T hT ↦ congrArg (P₀ T).real ?_)
    have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
    ext x
    simp only [mem_ofPred_eq, dist_eq_norm, sub_zero, Δ_seq]
    have heq : Real.sqrt (T : ℝ) • (θ_hat T x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h) -
        (I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x) + (-h)) =
        Real.sqrt (T : ℝ) • (θ_hat T x - θ₀) -
          I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x) := by
      rw [smul_sub, smul_inv_smul₀ hsqrt_pos.ne']; abel
    rw [heq]
  exact hcont_Q.tendsto_measureReal (fun _ ↦ MeasurableSet.of_discrete) hP0_lim

/-- Any DED MLE sequence is a regular estimator (`def:regular_estimator`) with optimal Gaussian
limit law `N(0, I₀⁻¹)`. -/
theorem isRegularEstimator_ded_mle (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hMLE : ∀ T : ℕ, ∀ x : Fin T → Bool × Bool, IsFeasiblePath T x →
      IsDEDMLE K T p Θ x (θ_hat T x)) :
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    IsRegularEstimator Θ P G Y θ₀ θ_hat
      (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) := by
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  rw [isRegularEstimator_iff]
  exact ⟨1, one_pos, fun h _ ↦ ded_mle_regular hDED hAss hMLE h⟩

/-- **Theorem (`thm:mle_efficient`, `main.tex` L569–583)**: Under `IsDEDProcess` and
`HasDEDLANAssumptions`, any DED MLE sequence `θ_hat` is (1) consistent, (2) asymptotically normal
with efficient covariance `I₀⁻¹`, and (3) regular under every local perturbation `θ₀ + h / √T`. -/
theorem ded_mle_efficient (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hMLE : ∀ T : ℕ, ∀ x : Fin T → Bool × Bool, IsFeasiblePath T x →
      IsDEDMLE K T p Θ x (θ_hat T x)) :
    let _ := hDED.isProbabilityMeasure hAss.theta0_mem
    let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
      @isProbabilityMeasure_finiteHorizonLaw _ _ T (P θ₀)
        (hDED.isProbabilityMeasure hAss.theta0_mem) G Y hDED.measurable_G hDED.measurable_Y
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y) θ_hat θ₀ ∧
    TendstoInDistribution (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (θ_hat T x - θ₀)) atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) ∧
    (∀ h : EuclideanSpace ℝ I₀,
      TendstoInDistribution
        (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (θ_hat T x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h)) atTop
        (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
        (fun T ↦ safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))
        (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹)) ∧
    IsRegularEstimator Θ P G Y θ₀ θ_hat
      (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) :=
  ⟨ded_mle_consistent hDED hAss hMLE,
    ded_mle_asymptotic_normal hDED hAss hMLE,
    ded_mle_regular hDED hAss hMLE,
    isRegularEstimator_ded_mle hDED hAss hMLE⟩

/-- **Hájek Lower-Bound Attainment for the DED MLE (`main.tex` L584)**: any DED MLE attains the
Hájek truncated risk lower bound `Tr(I₀⁻¹)`. -/
theorem ded_mle_attains_hajek_lower_bound (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_hat : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hMLE : ∀ T : ℕ, ∀ x : Fin T → Bool × Bool, IsFeasiblePath T x →
      IsDEDMLE K T p Θ x (θ_hat T x)) :
    (∀ b : ℝ, 0 ≤ b →
      Tendsto (fun T : ℕ ↦
          ∫ x, min b ((T : ℝ) * ‖θ_hat T x - θ₀‖ ^ 2) ∂(finiteHorizonLaw T (P θ₀) G Y))
        atTop (𝓝 (∫ z, min b (‖z‖ ^ 2)
          ∂(multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹)))) ∧
    Tendsto (fun b : ℝ ↦ Filter.liminf (fun T : ℕ ↦
        ∫ x, min b ((T : ℝ) * ‖θ_hat T x - θ₀‖ ^ 2) ∂(finiteHorizonLaw T (P θ₀) G Y)) atTop)
      atTop (𝓝 (Matrix.trace (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹)) :=
  ded_hajek_lower_bound_attainment hDED hAss (isRegularEstimator_ded_mle hDED hAss hMLE)

end MLEEfficiency

end Papers.arxiv_2605_23210

end
