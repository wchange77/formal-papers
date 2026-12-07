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


public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2605_23210.BinLikelihoodDeriv

import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference
import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Causal DED Filtration, Empirical Fisher/Hessian Convergence, and Score CLT

Formalizes the causal observed-history filtration `dedFiltration`, empirical Fisher and Hessian
convergence in probability (`tendstoInProb_empFisherAvg`, `tendstoInProb_empHessAvg`), and the
martingale-difference central limit theorem for the normalized DED score
(`ded_score_tendstoInDistribution`, `prop:lan` (3)) of Jorgensen and Johnson
(`arXiv:2605.23210v1`).

All declarations reside inside `namespace Papers.«arxiv-2605.23210»` under standard Lean axioms.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_23210

section EmpiricalConvergenceAndCLT

/-- Causal observed-history prefix `((X_0, ..., X_{r-1}), G_r)` at time `r`. -/
def dedObsPrefix {Ω : Type*} (G Y : ℕ → Ω → Bool) (r : ℕ) (ω : Ω) :
    (Fin r → Bool × Bool) × Bool :=
  (finiteHorizonObs r G Y ω, G r ω)

/-- Definitional equality for `dedObsPrefix`. -/
theorem dedObsPrefix_def {Ω : Type*} (G Y : ℕ → Ω → Bool) (r : ℕ) :
    dedObsPrefix G Y r = fun ω ↦ (finiteHorizonObs r G Y ω, G r ω) := by rfl

@[fun_prop]
theorem measurable_dedObsPrefix {Ω : Type*} [MeasurableSpace Ω] {G Y : ℕ → Ω → Bool}
    (hG : ∀ t, Measurable (G t)) (hY : ∀ t, Measurable (Y t)) (r : ℕ) :
    Measurable (dedObsPrefix G Y r) :=
  (measurable_finiteHorizonObs r hG hY).prodMk (hG r)

/-- Causal filtration `ℱ_{r-1} = σ(X_{0:r-1}, G_r)` for DED martingale difference arguments. -/
def dedFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (G Y : ℕ → Ω → Bool)
    (hG : ∀ t, Measurable (G t)) (hY : ∀ t, Measurable (Y t)) :
    Filtration ℕ mΩ where
  seq r := MeasurableSpace.comap (dedObsPrefix G Y r) inferInstance
  mono' := monotone_nat_of_le_succ fun r ↦ by
    let proj : (Fin (r + 1) → Bool × Bool) × Bool → (Fin r → Bool × Bool) × Bool :=
      fun q ↦ (fun s : Fin r ↦ q.1 s.castSucc, (q.1 (Fin.last r)).1)
    have hcomp : dedObsPrefix G Y r = proj ∘ dedObsPrefix G Y (r + 1) := by
      funext ω
      refine Prod.ext (funext fun s ↦ ?_) ?_
      · simp [dedObsPrefix, proj, finiteHorizonObs_apply]
      · dsimp only [Function.comp_def, dedObsPrefix, proj]; rw [finiteHorizonObs_apply]; rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_finite proj).comap_le
  le' r := (measurable_dedObsPrefix hG hY r).comap_le

private lemma stronglyMeasurable_dedFiltration_of_G {Ω : Type*} [MeasurableSpace Ω]
    {G Y : ℕ → Ω → Bool} (hG : ∀ t, Measurable (G t)) (hY : ∀ t, Measurable (Y t))
    (r : ℕ) (f : Bool → ℝ) :
    StronglyMeasurable[dedFiltration G Y hG hY r] (fun ω ↦ f (G r ω)) := by
  have hcomp : (fun ω ↦ f (G r ω)) = (fun q : (Fin r → Bool × Bool) × Bool ↦ f q.2) ∘
      dedObsPrefix G Y r := rfl
  have hmeas : Measurable[dedFiltration G Y hG hY r] (fun ω ↦ f (G r ω)) := by
    rw [hcomp]
    exact (measurable_of_finite _).comp (comap_measurable (dedObsPrefix G Y r))
  exact Measurable.stronglyMeasurable hmeas

private lemma stronglyMeasurable_dedFiltration_succ_of_GY {Ω : Type*} [MeasurableSpace Ω]
    {G Y : ℕ → Ω → Bool} (hG : ∀ t, Measurable (G t)) (hY : ∀ t, Measurable (Y t))
    (r : ℕ) (f : Bool → Bool → ℝ) :
    StronglyMeasurable[dedFiltration G Y hG hY (r + 1)] (fun ω ↦ f (G r ω) (Y r ω)) := by
  have hcomp : (fun ω ↦ f (G r ω) (Y r ω)) =
      (fun q : (Fin (r + 1) → Bool × Bool) × Bool ↦
        f (q.1 (Fin.last r)).1 (q.1 (Fin.last r)).2) ∘ dedObsPrefix G Y (r + 1) := by
    ext ω; simp [dedObsPrefix, finiteHorizonObs_apply]
  have hmeas : Measurable[dedFiltration G Y hG hY (r + 1)] (fun ω ↦ f (G r ω) (Y r ω)) := by
    rw [hcomp]
    exact (measurable_of_finite _).comp (comap_measurable (dedObsPrefix G Y (r + 1)))
  exact Measurable.stronglyMeasurable hmeas

private lemma condExp_boolVal_G_mul_eq_ae {I₀ Ω : Type*} [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (r : ℕ) (f : Bool → ℝ) :
    (P θ)[fun ω ↦ boolVal (G r ω) * f (Y r ω) |
        dedFiltration G Y hDED.measurable_G hDED.measurable_Y r] =ᵐ[P θ]
      fun ω ↦ boolVal (G r ω) *
        (p θ ⟨r % K, Nat.mod_lt r hK⟩ * f true +
          (1 - p θ ⟨r % K, Nat.mod_lt r hK⟩) * f false) := by
  have _ : IsProbabilityMeasure (P θ) := hDED.isProbabilityMeasure hθ
  let ℱ := dedFiltration G Y hDED.measurable_G hDED.measurable_Y
  have hae_Z : (fun ω ↦ boolVal (G r ω) * f (Y r ω)) =ᵐ[P θ]
      fun ω ↦ boolVal (G r ω) * f (Z r ω) := by
    filter_upwards [hDED.Y_ae_eq hθ r] with ω hω
    cases hGr : G r ω <;> simp [hω, hGr]
  have hf_Z_meas : Measurable (fun ω ↦ f (Z r ω)) :=
    (measurable_of_finite f).comp (hDED.measurable_Z r)
  have hf_Z_bdd : ∀ ω, |f (Z r ω)| ≤ max |f true| |f false| := fun ω ↦ by
    cases Z r ω <;> simp
  have hf_Z_int : Integrable (fun ω ↦ f (Z r ω)) (P θ) :=
    Integrable.of_bound hf_Z_meas.aestronglyMeasurable (max |f true| |f false|)
      (ae_of_all _ hf_Z_bdd)
  have hG_sm : StronglyMeasurable[ℱ r] (fun ω ↦ boolVal (G r ω)) :=
    stronglyMeasurable_dedFiltration_of_G hDED.measurable_G hDED.measurable_Y r boolVal
  have hprod_int : Integrable (fun ω ↦ boolVal (G r ω) * f (Z r ω)) (P θ) :=
    Integrable.bdd_mul hf_Z_int
      (measurable_boolVal.comp (hDED.measurable_G r)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (boolVal_nonneg _)]; exact boolVal_le_one _)
  have hindep : Indep (MeasurableSpace.comap (Z r) inferInstance) (ℱ r) (P θ) := by
    change IndepFun (Z r) (dedObsPrefix G Y r) (P θ)
    refine (ded_indep_obsPrefix_Z hDED hθ r).symm.congr EventuallyEq.rfl (ae_of_all _ fun ω ↦ ?_)
    exact Prod.ext (funext fun s ↦ (finiteHorizonObs_apply r G Y ω s).symm) rfl
  have hf_sm_Z : StronglyMeasurable[MeasurableSpace.comap (Z r) inferInstance]
      (fun ω ↦ f (Z r ω)) :=
    ((measurable_of_finite f).comp (comap_measurable (Z r))).stronglyMeasurable
  have hcond_ind : (P θ)[fun ω ↦ f (Z r ω) | ℱ r] =ᵐ[P θ] fun _ ↦ ∫ ω', f (Z r ω') ∂(P θ) :=
    condExp_indep_eq (hDED.measurable_Z r).comap_le (ℱ.le r) hf_sm_Z hindep
  have hint_Z : ∫ ω', f (Z r ω') ∂(P θ) =
      p θ ⟨r % K, Nat.mod_lt r hK⟩ * f true + (1 - p θ ⟨r % K, Nat.mod_lt r hK⟩) * f false := by
    have hsplit : (fun ω' ↦ f (Z r ω')) =
        fun ω' ↦ f false + (f true - f false) * if Z r ω' = true then (1 : ℝ) else 0 := by
      ext ω'; cases Z r ω' <;> simp
    have hind_int : Integrable (fun ω' ↦ if Z r ω' = true then (1 : ℝ) else (0 : ℝ)) (P θ) :=
      Integrable.of_bound
        ((measurable_of_finite fun b : Bool ↦ if b = true then (1 : ℝ) else 0).comp
          (hDED.measurable_Z r)).aestronglyMeasurable 1 (ae_of_all _ fun ω' ↦ by
            split_ifs <;> norm_num)
    have hind_eq : ∫ ω', (if Z r ω' = true then (1 : ℝ) else 0) ∂(P θ) =
        p θ ⟨r % K, Nat.mod_lt r hK⟩ := by
      have hset : (fun ω' ↦ if Z r ω' = true then (1 : ℝ) else (0 : ℝ)) =
          {ω' | Z r ω' = true}.indicator (fun _ ↦ 1) := by
        ext ω'; by_cases hZ : Z r ω' = true <;> simp [hZ]
      have hset_meas : MeasurableSet {ω' | Z r ω' = true} :=
        (measurableSet_singleton true).preimage (hDED.measurable_Z r)
      rw [hset, integral_indicator hset_meas, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, hDED.prob_Z hθ r, ENNReal.toReal_ofReal (hDED.p_mem_Icc hθ _).1]
    rw [hsplit, integral_add (integrable_const _) (hind_int.const_mul _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hind_eq]
    ring
  refine (condExp_congr_ae hae_Z).trans ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hG_sm hprod_int hf_Z_int, hcond_ind]
    with ω h1 h2
  rw [show (fun ω ↦ boolVal (G r ω) * f (Z r ω)) =
      (fun ω ↦ boolVal (G r ω)) * fun ω ↦ f (Z r ω) from rfl, h1]
  dsimp only [Pi.mul_apply]
  rw [h2, hint_Z]

/-- Empirical Fisher information `t⁻¹ ∑_{r < t} G_r I_r(θ)`. -/
def empFisherAvg {I₀ : Type*} [Fintype I₀] (K t : ℕ) (hK : 0 < K)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin t → Bool × Bool)
    (θ : EuclideanSpace ℝ I₀) : Matrix I₀ I₀ ℝ :=
  (t : ℝ)⁻¹ • ∑ r : Fin t,
    boolVal (x r).1 • phaseFisher K p lam ⟨r.1 % K, Nat.mod_lt r.1 hK⟩ θ

/-- Definitional equality for `empFisherAvg`. -/
theorem empFisherAvg_def {I₀ : Type*} [Fintype I₀] (K t : ℕ) (hK : 0 < K)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin t → Bool × Bool) :
    empFisherAvg K t hK p lam x = fun θ ↦ (t : ℝ)⁻¹ • ∑ r : Fin t,
      boolVal (x r).1 • phaseFisher K p lam ⟨r.1 % K, Nat.mod_lt r.1 hK⟩ θ := by rfl

theorem empFisherAvg_apply {I₀ : Type*} [Fintype I₀] (K t : ℕ) (hK : 0 < K)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin t → Bool × Bool)
    (θ : EuclideanSpace ℝ I₀) :
    empFisherAvg K t hK p lam x θ = (t : ℝ)⁻¹ • ∑ r : Fin t,
      boolVal (x r).1 • phaseFisher K p lam ⟨r.1 % K, Nat.mod_lt r.1 hK⟩ θ := by rfl

/-- Empirical observed Hessian `A_t = t⁻¹ ∑_{r < t} G_r J_r(Y_r; θ₀)` (`main.tex` L1260). -/
def empHessAvg {I₀ : Type*} [DecidableEq I₀] (K t : ℕ) (hK : 0 < K)
    (lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin t → Bool × Bool)
    (θ : EuclideanSpace ℝ I₀) : Matrix I₀ I₀ ℝ :=
  (t : ℝ)⁻¹ • phaseLogLikHess K t hK lam x θ

/-- Definitional equality for `empHessAvg`. -/
theorem empHessAvg_def {I₀ : Type*} [DecidableEq I₀] (K t : ℕ) (hK : 0 < K)
    (lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin t → Bool × Bool) :
    empHessAvg K t hK lam x = fun θ ↦ (t : ℝ)⁻¹ • phaseLogLikHess K t hK lam x θ := by rfl

theorem empHessAvg_apply {I₀ : Type*} [DecidableEq I₀] (K t : ℕ) (hK : 0 < K)
    (lam : EuclideanSpace ℝ I₀ → Fin K → ℝ) (x : Fin t → Bool × Bool)
    (θ : EuclideanSpace ℝ I₀) :
    empHessAvg K t hK lam x θ = (t : ℝ)⁻¹ • phaseLogLikHess K t hK lam x θ := by rfl

private lemma abs_sum_range_phase_decomp_le {K : ℕ} (hK : 0 < K) {t : ℕ} (ht : K ≤ t)
    (a : ℕ → ℝ) (ha : ∀ s, a s ∈ Set.Icc (0 : ℝ) 1) (c : Fin K → ℝ)
    {M : ℝ} (hM : ∀ r : Fin K, |c r| ≤ M) :
    |(t : ℝ)⁻¹ * (∑ s ∈ Finset.range t, a s * c ⟨s % K, Nat.mod_lt s hK⟩) -
      (K : ℝ)⁻¹ * ∑ r : Fin K, c r * (((t / K : ℕ) : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.range (t / K), a (r.1 + ℓ * K))| ≤ 2 * (K : ℝ) * M / (t : ℝ) := by
  let L : ℕ := t / K
  have hKL_le : K * L ≤ t := by simpa [L, mul_comm] using Nat.div_mul_le_self t K
  have hL_pos : 0 < L := Nat.div_pos ht hK
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (hK.trans_le ht)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hL_real_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hM0 : 0 ≤ M := (abs_nonneg (c ⟨0, hK⟩)).trans (hM ⟨0, hK⟩)
  have hsplit : ∑ s ∈ Finset.range t, a s * c ⟨s % K, Nat.mod_lt s hK⟩ =
      (∑ s ∈ Finset.range (K * L), a s * c ⟨s % K, Nat.mod_lt s hK⟩) +
        ∑ s ∈ Finset.Ico (K * L) t, a s * c ⟨s % K, Nat.mod_lt s hK⟩ := by
    rw [← Finset.sum_range_add_sum_Ico _ hKL_le]
  have hbij : ∑ s ∈ Finset.range (K * L), a s * c ⟨s % K, Nat.mod_lt s hK⟩ =
      ∑ r : Fin K, c r * ∑ ℓ ∈ Finset.range L, a (r.1 + ℓ * K) := by
    have hprod_sum :
        ∑ p ∈ (Finset.univ : Finset (Fin K)) ×ˢ Finset.range L,
          a (p.1.1 + p.2 * K) * c ⟨(p.1.1 + p.2 * K) % K, Nat.mod_lt _ hK⟩ =
        ∑ s ∈ Finset.range (K * L), a s * c ⟨s % K, Nat.mod_lt s hK⟩ := by
      refine Finset.sum_bij (fun p _ ↦ p.1.1 + p.2 * K)
        (fun p hp ↦ Finset.mem_range.mpr ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
      · have hLmem := (Finset.mem_product.mp hp).2
        have hℓ : p.2 + 1 ≤ L := Finset.mem_range.mp hLmem
        have hmul : (p.2 + 1) * K ≤ K * L := by
          rw [mul_comm K L]; exact Nat.mul_le_mul_right K hℓ
        have hlt : p.1.1 + p.2 * K < (p.2 + 1) * K := by
          rw [Nat.add_mul, Nat.one_mul, add_comm (p.2 * K) K]
          exact Nat.add_lt_add_right p.1.isLt (p.2 * K)
        exact hlt.trans_le hmul
      · have h1 : (p₁.1.1 + p₁.2 * K) % K = p₁.1.1 := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p₁.1.isLt]
        have h2 : (p₂.1.1 + p₂.2 * K) % K = p₂.1.1 := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p₂.1.isLt]
        have hd1 : (p₁.1.1 + p₁.2 * K) / K = p₁.2 := by
          rw [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt p₁.1.isLt, zero_add]
        have hd2 : (p₂.1.1 + p₂.2 * K) / K = p₂.2 := by
          rw [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt p₂.1.isLt, zero_add]
        have hr : p₁.1 = p₂.1 := Fin.ext (by rw [← h1, ← h2, h])
        have hℓ : p₁.2 = p₂.2 := by rw [← hd1, ← hd2, h]
        exact Prod.ext hr hℓ
      · refine ⟨(⟨s % K, Nat.mod_lt s hK⟩, s / K), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mpr ?_⟩, ?_⟩
        · exact Nat.div_lt_of_lt_mul (Finset.mem_range.mp hs)
        · simpa [mul_comm] using Nat.mod_add_div s K
    rw [← hprod_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hmod : (r.1 + ℓ * K) % K = r.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    rw [show (⟨(r.1 + ℓ * K) % K, Nat.mod_lt _ hK⟩ : Fin K) = r from Fin.ext hmod, mul_comm]
  have hmain : (K : ℝ)⁻¹ * ∑ r : Fin K, c r * (((L : ℝ)⁻¹) * ∑ ℓ ∈ Finset.range L,
        a (r.1 + ℓ * K)) =
      ((K : ℝ) * L)⁻¹ * ∑ r : Fin K, c r * ∑ ℓ ∈ Finset.range L, a (r.1 + ℓ * K) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_inv]; ring
  let S_main := ∑ r : Fin K, c r * ∑ ℓ ∈ Finset.range L, a (r.1 + ℓ * K)
  let S_rem := ∑ s ∈ Finset.Ico (K * L) t, a s * c ⟨s % K, Nat.mod_lt s hK⟩
  have hS_main_le : |S_main| ≤ (K : ℝ) * M * L := by
    calc |S_main| ≤ ∑ r : Fin K, |c r * ∑ ℓ ∈ Finset.range L, a (r.1 + ℓ * K)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin K, M * L := Finset.sum_le_sum fun r _ ↦ by
          rw [abs_mul]
          refine mul_le_mul (hM r) ?_ (abs_nonneg _) hM0
          calc |∑ ℓ ∈ Finset.range L, a (r.1 + ℓ * K)|
              ≤ ∑ ℓ ∈ Finset.range L, |a (r.1 + ℓ * K)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ℓ ∈ Finset.range L, (1 : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ by
                rw [abs_of_nonneg (ha _).1]; exact (ha _).2
            _ = L := by simp
      _ = (K : ℝ) * M * L := by simp [mul_assoc]
  have hS_rem_le : |S_rem| ≤ (K : ℝ) * M := by
    have hcard : t - K * L ≤ K := by
      have h1 : t = K * L + t % K := by
        simpa [L, mul_comm] using (Nat.div_add_mod t K).symm
      have hlt : t % K < K := Nat.mod_lt t hK
      omega
    calc |S_rem| ≤ ∑ s ∈ Finset.Ico (K * L) t, |a s * c ⟨s % K, Nat.mod_lt s hK⟩| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Finset.Ico (K * L) t, M := Finset.sum_le_sum fun s _ ↦ by
          rw [abs_mul, abs_of_nonneg (ha s).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (ha s).2).trans (hM _)
      _ = ((t - K * L : ℕ) : ℝ) * M := by simp
      _ ≤ (K : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hM0
  have hdiff_inv : |(t : ℝ)⁻¹ - ((K : ℝ) * L)⁻¹| ≤ (K : ℝ) / ((t : ℝ) * (K : ℝ) * L) := by
    have h1 : (K : ℝ) * L ≤ t := by exact_mod_cast hKL_le
    have h2 : (t : ℝ) - (K : ℝ) * L ≤ K := by
      have hdiv : t = K * L + t % K := by simpa [L, mul_comm] using (Nat.div_add_mod t K).symm
      have hmod : t % K < K := Nat.mod_lt t hK
      exact_mod_cast (by omega : t - K * L ≤ K)
    have heq : (t : ℝ)⁻¹ - ((K : ℝ) * L)⁻¹ =
        -(((t : ℝ) - (K : ℝ) * L) / ((t : ℝ) * (K : ℝ) * L)) := by
      field_simp [ht_pos.ne', hK_pos.ne', hL_real_pos.ne']; ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) (by positivity))]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have hdecomp : (t : ℝ)⁻¹ * (∑ s ∈ Finset.range t, a s * c ⟨s % K, Nat.mod_lt s hK⟩) -
      (K : ℝ)⁻¹ * ∑ r : Fin K, c r * (((L : ℝ)⁻¹) * ∑ ℓ ∈ Finset.range L, a (r.1 + ℓ * K)) =
      ((t : ℝ)⁻¹ - ((K : ℝ) * L)⁻¹) * S_main + (t : ℝ)⁻¹ * S_rem := by
    rw [hsplit, hbij, hmain]; change (t : ℝ)⁻¹ * (S_main + S_rem) - ((K : ℝ) * L)⁻¹ * S_main = _
    ring
  rw [hdecomp]
  calc |((t : ℝ)⁻¹ - ((K : ℝ) * L)⁻¹) * S_main + (t : ℝ)⁻¹ * S_rem|
      ≤ |((t : ℝ)⁻¹ - ((K : ℝ) * L)⁻¹) * S_main| + |(t : ℝ)⁻¹ * S_rem| := abs_add_le _ _
    _ = |(t : ℝ)⁻¹ - ((K : ℝ) * L)⁻¹| * |S_main| + (t : ℝ)⁻¹ * |S_rem| := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
    _ ≤ ((K : ℝ) / ((t : ℝ) * (K : ℝ) * L)) * ((K : ℝ) * M * L) + (t : ℝ)⁻¹ * ((K : ℝ) * M) := by
        gcongr
    _ = 2 * (K : ℝ) * M / (t : ℝ) := by
        field_simp [ht_pos.ne', hK_pos.ne', hL_real_pos.ne']; ring

private lemma tendstoInProb_phase_weighted_G_avg {I₀ Ω : Type*} [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (c : Fin K → ℝ) :
    TendstoInProb atTop (fun _ ↦ P θ)
      (fun (t : ℕ) ω ↦ (t : ℝ)⁻¹ * ∑ r ∈ Finset.range t,
        boolVal (G r ω) * c ⟨r % K, Nat.mod_lt r hK⟩)
      ((K : ℝ)⁻¹ * ∑ r : Fin K, γ θ r * c r) := by
  classical
  have _ : IsProbabilityMeasure (P θ) := hDED.isProbabilityMeasure hθ
  rw [tendstoInProb_iff]
  intro ε hε
  let M : ℝ := ∑ r : Fin K, |c r|
  have hM : ∀ r : Fin K, |c r| ≤ M := fun r ↦
    Finset.single_le_sum (fun r' _ ↦ abs_nonneg (c r')) (Finset.mem_univ r)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun r' _ ↦ abs_nonneg (c r')
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hdiv_top : Tendsto (fun t : ℕ ↦ t / K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * K, fun n hn ↦ (Nat.le_div_iff_mul_le hK).mpr hn⟩
  have hconv_r : ∀ r : Fin K, ∀ η > 0, Tendsto (fun t : ℕ ↦ (P θ).real {ω |
      η ≤ |c r * (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K),
        boolVal (G (r.1 + ℓ * K) ω)) - γ θ r * c r|}) atTop (𝓝 0) := by
    intro r η hη
    have hg := ((isGatingFreqConvergent_iff.mp hDED.isGatingFreqConvergent θ hθ r).2
      (η / (|c r| + 1)) (by positivity)).comp hdiv_top
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ measureReal_mono fun ω hω ↦ ?_) hg
    change η ≤ _ at hω
    change η / (|c r| + 1) ≤ _
    have heq : c r * (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K),
        boolVal (G (r.1 + ℓ * K) ω)) - γ θ r * c r =
        c r * ((((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K),
          boolVal (G (r.1 + ℓ * K) ω)) - γ θ r) := by ring
    rw [heq, abs_mul] at hω
    refine (div_le_iff₀ (by positivity : 0 < |c r| + 1)).mpr ?_
    nlinarith [abs_nonneg (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K),
      boolVal (G (r.1 + ℓ * K) ω) - γ θ r)]
  have hsum_prob : Tendsto (fun t : ℕ ↦ (P θ).real {ω |
      (K : ℝ) * (ε / 2) ≤ |(∑ r : Fin K, c r * (((t / K : ℕ) : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.range (t / K), boolVal (G (r.1 + ℓ * K) ω))) -
        ∑ r : Fin K, γ θ r * c r|}) atTop (𝓝 0) := by
    have hev : ∀ r ∈ (Finset.univ : Finset (Fin K)), ∀ δ > 0,
        Tendsto (fun t ↦ (P θ).real {ω | δ ≤ |c r * (((t / K : ℕ) : ℝ)⁻¹ *
          ∑ ℓ ∈ Finset.range (t / K), boolVal (G (r.1 + ℓ * K) ω)) - γ θ r * c r|})
          atTop (𝓝 0) := fun r _ δ hδ ↦ hconv_r r δ hδ
    have hK_inv_pos : 0 < (K : ℝ) * (ε / 2) := by positivity
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hfin : Tendsto (fun t : ℕ ↦ ∑ r : Fin K, (P θ).real {ω |
        ε / 2 ≤ |c r * (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K),
          boolVal (G (r.1 + ℓ * K) ω)) - γ θ r * c r|}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun r _ ↦
        hconv_r r (ε / 2) (half_pos hε)
    have hle : ∀ t : ℕ, ‖(P θ).real {ω | (K : ℝ) * (ε / 2) ≤ |(∑ r : Fin K, c r *
        (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K), boolVal (G (r.1 + ℓ * K) ω))) -
        ∑ r : Fin K, γ θ r * c r|} - 0‖ ≤ ∑ r : Fin K, (P θ).real {ω |
        ε / 2 ≤ |c r * (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K),
          boolVal (G (r.1 + ℓ * K) ω)) - γ θ r * c r|} := by
      intro t
      rw [sub_zero, Real.norm_of_nonneg measureReal_nonneg]
      have hsub : {ω | (K : ℝ) * (ε / 2) ≤ |(∑ r : Fin K, c r *
          (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K), boolVal (G (r.1 + ℓ * K) ω))) -
          ∑ r : Fin K, γ θ r * c r|} ⊆ ⋃ r ∈ (Finset.univ : Finset (Fin K)),
            {ω | ε / 2 ≤ |c r * (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K),
              boolVal (G (r.1 + ℓ * K) ω)) - γ θ r * c r|} := by
        intro ω hω
        by_contra hnot
        simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq,
          not_exists, not_le] at hnot
        have htri : |(∑ r : Fin K, c r * (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K),
            boolVal (G (r.1 + ℓ * K) ω))) - ∑ r : Fin K, γ θ r * c r| ≤
            ∑ r : Fin K, |c r * (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K),
              boolVal (G (r.1 + ℓ * K) ω)) - γ θ r * c r| := by
          rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
        have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
        have hsum_lt : ∑ r : Fin K, |c r * (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K),
            boolVal (G (r.1 + ℓ * K) ω)) - γ θ r * c r| < ∑ _r : Fin K, ε / 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ hnot r
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
        exact not_le_of_gt (htri.trans_lt hsum_lt) hω
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hfin
  have hK_tail : ∀ᶠ t : ℕ in atTop, K ≤ t ∧ 2 * (K : ℝ) * M / (t : ℝ) < ε / 2 := by
    have ht1 := eventually_ge_atTop K
    have ht2 : Tendsto (fun t : ℕ ↦ 2 * (K : ℝ) * M / (t : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * (K : ℝ) * M))
    exact ht1.and (ht2.eventually (gt_mem_nhds (half_pos hε)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_prob
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hK_tail] with t ⟨htK, hbound⟩
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
  have hdet := abs_sum_range_phase_decomp_le hK htK (fun s ↦ boolVal (G s ω))
    (fun s ↦ ⟨boolVal_nonneg _, boolVal_le_one _⟩) c hM
  have htri : |(t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, boolVal (G r ω) * c ⟨r % K, Nat.mod_lt r hK⟩ -
      (K : ℝ)⁻¹ * ∑ r : Fin K, γ θ r * c r| ≤
      |(t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, boolVal (G r ω) * c ⟨r % K, Nat.mod_lt r hK⟩ -
        (K : ℝ)⁻¹ * ∑ r : Fin K, c r * (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K),
          boolVal (G (r.1 + ℓ * K) ω))| +
      (K : ℝ)⁻¹ * |(∑ r : Fin K, c r * (((t / K : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (t / K),
        boolVal (G (r.1 + ℓ * K) ω))) - ∑ r : Fin K, γ θ r * c r| := by
    have hmul : (K : ℝ)⁻¹ * |(∑ r : Fin K, c r * (((t / K : ℕ) : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.range (t / K), boolVal (G (r.1 + ℓ * K) ω))) -
        ∑ r : Fin K, γ θ r * c r| =
        |(K : ℝ)⁻¹ * ∑ r : Fin K, c r * (((t / K : ℕ) : ℝ)⁻¹ *
          ∑ ℓ ∈ Finset.range (t / K), boolVal (G (r.1 + ℓ * K) ω)) -
        (K : ℝ)⁻¹ * ∑ r : Fin K, γ θ r * c r| := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK_pos)]
    rw [hmul]
    exact abs_sub_le _ _ _
  have hle_half : ε / 2 < (K : ℝ)⁻¹ * |(∑ r : Fin K, c r * (((t / K : ℕ) : ℝ)⁻¹ *
      ∑ ℓ ∈ Finset.range (t / K), boolVal (G (r.1 + ℓ * K) ω))) -
      ∑ r : Fin K, γ θ r * c r| := by linarith
  have hmul_le := mul_le_mul_of_nonneg_left hle_half.le hK_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at hmul_le

private lemma tendstoInProb_empFisher_entry {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (c : Fin K → ℝ) :
    TendstoInProb atTop (fun _ ↦ P θ₀)
      (fun (t : ℕ) ω ↦ (t : ℝ)⁻¹ * ∑ r ∈ Finset.range t,
        boolVal (G r ω) * c ⟨r % K, Nat.mod_lt r hK⟩)
      ((K : ℝ)⁻¹ * ∑ r : Fin K, γ θ₀ r * c r) :=
  tendstoInProb_phase_weighted_G_avg hDED hAss.theta0_mem c

theorem tendstoInProb_empFisherAvg {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (i j : I₀) :
    TendstoInProb atTop (fun _ ↦ P θ₀)
      (fun t ω ↦ empFisherAvg K t hK p lam (finiteHorizonObs t G Y ω) θ₀ i j)
      (fisherInfoRate K p lam (γ θ₀) θ₀ i j) := by
  have heq1 : (fun t ω ↦ empFisherAvg K t hK p lam (finiteHorizonObs t G Y ω) θ₀ i j) =
      fun (t : ℕ) ω ↦ (t : ℝ)⁻¹ * ∑ r ∈ Finset.range t,
        boolVal (G r ω) * phaseFisher K p lam ⟨r % K, Nat.mod_lt r hK⟩ θ₀ i j := by
    ext t ω
    rw [empFisherAvg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      ← Fin.sum_univ_eq_sum_range]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [finiteHorizonObs_apply]
  have heq2 : fisherInfoRate K p lam (γ θ₀) θ₀ i j =
      (K : ℝ)⁻¹ * ∑ r : Fin K, γ θ₀ r * phaseFisher K p lam r θ₀ i j := by
    rw [fisherInfoRate_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    simp [smul_eq_mul]
  rw [heq1, heq2]
  exact tendstoInProb_empFisher_entry hDED hAss fun r ↦ phaseFisher K p lam r θ₀ i j

theorem tendstoInProb_empHessAvg {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀] [MeasurableSpace Ω]
    {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    (i j : I₀) :
    TendstoInProb atTop (fun _ ↦ P θ₀)
      (fun t ω ↦ empHessAvg K t hK lam (finiteHorizonObs t G Y ω) θ₀ i j)
      (-fisherInfoRate K p lam (γ θ₀) θ₀ i j) := by
  let _ : IsProbabilityMeasure (P θ₀) := hDED.isProbabilityMeasure hAss.theta0_mem
  let ℱ := dedFiltration G Y hDED.measurable_G hDED.measurable_Y
  obtain ⟨C, hC0, hC⟩ := exists_uniform_binHessian_bound hAss
  let M : ℝ := C + ∑ r : Fin K, |phaseFisher K p lam r θ₀ i j|
  have hM0 : 0 ≤ M := add_nonneg hC0 (Finset.sum_nonneg fun r _ ↦ abs_nonneg _)
  let Z_md : ℕ → ℕ → Ω → ℝ := fun _ r ω ↦
    boolVal (G r ω) * (binHessian (fun ϑ ↦ lam ϑ ⟨r % K, Nat.mod_lt r hK⟩) (Y r ω) θ₀ i j +
      phaseFisher K p lam ⟨r % K, Nat.mod_lt r hK⟩ θ₀ i j)
  have hZ_bdd : ∀ n r ω, |Z_md n r ω| ≤ M := fun n r ω ↦ by
    dsimp [Z_md]
    rw [abs_mul, abs_of_nonneg (boolVal_nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (boolVal_le_one _)).trans ?_
    refine (abs_add_le _ _).trans (add_le_add ((hC _ _ θ₀ hAss.theta0_mem).2 i j) ?_)
    exact Finset.single_le_sum (fun r' _ ↦ abs_nonneg (phaseFisher K p lam r' θ₀ i j))
      (Finset.mem_univ _)
  have hmda : IsMartingaleDiffArray Z_md (fun _ ↦ ℱ) id (fun _ ↦ P θ₀) := by
    rw [isMartingaleDiffArray_iff]
    intro t r _
    let rK : Fin K := ⟨r % K, Nat.mod_lt r hK⟩
    let f : Bool → ℝ := fun y ↦
      binHessian (fun ϑ ↦ lam ϑ rK) y θ₀ i j + phaseFisher K p lam rK θ₀ i j
    have hsm1 : StronglyMeasurable[ℱ (r + 1)] (Z_md t r) :=
      stronglyMeasurable_dedFiltration_succ_of_GY hDED.measurable_G hDED.measurable_Y r
        fun g y ↦ boolVal g * f y
    have hmeas_amb : Measurable (Z_md t r) := by
      let φ : Bool × Bool → ℝ := fun q ↦ boolVal q.1 * f q.2
      have hcomp : Z_md t r = φ ∘ fun ω ↦ (G r ω, Y r ω) := rfl
      rw [hcomp]
      exact (measurable_of_finite φ).comp ((hDED.measurable_G r).prodMk (hDED.measurable_Y r))
    have hmem : MemLp (Z_md t r) 2 (P θ₀) :=
      MemLp.of_bound hmeas_amb.aestronglyMeasurable M (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hZ_bdd t r ω)
    have hint : Integrable (Z_md t r) (P θ₀) := hmem.integrable one_le_two
    have h2m := (second_moment_identity hAss hAss.theta0_mem rK).1
    have hcond_coeff : p θ₀ rK * f true + (1 - p θ₀ rK) * f false = 0 := by
      dsimp [f]
      have hij := congrArg (fun (A : Matrix I₀ I₀ ℝ) ↦ A i j) h2m
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
      linarith
    have hcond : (P θ₀)[Z_md t r | ℱ r] =ᵐ[P θ₀] 0 := by
      refine (condExp_boolVal_G_mul_eq_ae hDED hAss.theta0_mem r f).trans ?_
      filter_upwards with ω
      rw [Pi.zero_apply, mul_eq_zero]
      exact Or.inr hcond_coeff
    exact ⟨hsm1, hmem, hint, hcond⟩
  have hB_prob : TendstoInProb atTop (fun _ ↦ P θ₀)
      (fun (t : ℕ) ω ↦ (t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω) 0 := by
    rw [tendstoInProb_iff]
    intro δ hδ
    have hL2 : ∀ t : ℕ, 0 < t →
        ∫ ω, ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω) ^ 2 ∂(P θ₀) ≤ M ^ 2 / (t : ℝ) := by
      intro t ht_pos
      have ht_r : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
      have hmul_eq : (fun ω ↦ ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω) ^ 2) =
          fun ω ↦ (t : ℝ)⁻¹ ^ 2 * (∑ r ∈ Finset.range t, Z_md t r ω) ^ 2 := by
        ext ω; ring
      rw [hmul_eq, integral_const_mul,
        show (fun ω ↦ (∑ r ∈ Finset.range t, Z_md t r ω) ^ 2) =
          fun ω ↦ (∑ r ∈ Finset.range (id t), Z_md t r ω) ^ 2 from rfl,
        hmda.integral_sum_sq_eq t]
      have hquad_le : ∫ ω, rowPredictableQuadVar Z_md (fun _ ↦ ℱ) id (fun _ ↦ P θ₀) t ω ∂(P θ₀) ≤
          (t : ℝ) * M ^ 2 := by
        simp_rw [rowPredictableQuadVar_def]
        simp only [id_eq]
        rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp]
        have hterm : ∀ r ∈ Finset.range t,
            ∫ ω, ((P θ₀)[fun ω' ↦ Z_md t r ω' ^ 2 | ℱ r]) ω ∂(P θ₀) ≤ M ^ 2 := by
          intro r hr
          rw [integral_condExp (ℱ.le r)]
          refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (integrable_const (M ^ 2)) (ae_of_all _ fun ω ↦ ?_)).trans_eq (by simp)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd t r ω) 2
        exact (Finset.sum_le_sum hterm).trans_eq (by simp [nsmul_eq_mul])
      calc (t : ℝ)⁻¹ ^ 2 *
            ∫ ω, rowPredictableQuadVar Z_md (fun _ ↦ ℱ) id (fun _ ↦ P θ₀) t ω ∂(P θ₀)
          ≤ (t : ℝ)⁻¹ ^ 2 * ((t : ℝ) * M ^ 2) :=
            mul_le_mul_of_nonneg_left hquad_le (sq_nonneg _)
        _ = M ^ 2 / (t : ℝ) := by field_simp [ht_r.ne']
    have hlim : Tendsto (fun t : ℕ ↦ (M ^ 2 / (t : ℝ)) / δ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (M ^ 2)).div_const (δ ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with t ht_pos
    have hS_meas : Measurable (fun ω ↦ (t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω) :=
      measurable_const.mul (Finset.measurable_sum _ fun r _ ↦ by
        let φ : Bool × Bool → ℝ := fun q ↦ boolVal q.1 *
          (binHessian (fun ϑ ↦ lam ϑ ⟨r % K, Nat.mod_lt r hK⟩) q.2 θ₀ i j +
            phaseFisher K p lam ⟨r % K, Nat.mod_lt r hK⟩ θ₀ i j)
        exact (measurable_of_finite φ).comp ((hDED.measurable_G r).prodMk (hDED.measurable_Y r)))
    have hS_sq_int : Integrable (fun ω ↦ ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω) ^ 2)
        (P θ₀) :=
      Integrable.of_bound (hS_meas.pow_const 2).aestronglyMeasurable
        (((t : ℝ)⁻¹ * (t * M)) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
          exact (Finset.sum_le_sum fun r _ ↦ hZ_bdd t r ω).trans_eq (by simp))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      hS_sq_int (δ ^ 2)
    have hsub : {ω | δ ≤ dist ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω) 0} ⊆
        {ω | δ ^ 2 ≤ ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω) ^ 2} := fun ω hω ↦ by
      simp only [mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
      rw [← sq_abs ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω)]
      exact pow_le_pow_left₀ hδ.le hω 2
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    calc (P θ₀).real {ω | δ ≤ dist ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω) 0}
        ≤ (P θ₀).real {ω | δ ^ 2 ≤ ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω) ^ 2} :=
          measureReal_mono hsub
      _ ≤ (∫ ω, ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω) ^ 2 ∂(P θ₀)) / δ ^ 2 :=
          (le_div_iff₀' hδ2).mpr hmarkov
      _ ≤ (M ^ 2 / (t : ℝ)) / δ ^ 2 := div_le_div_of_nonneg_right (hL2 t ht_pos) hδ2.le
  have hF_prob := tendstoInProb_empFisherAvg hDED hAss i j
  rw [tendstoInProb_iff] at hF_prob hB_prob ⊢
  intro ε hε
  have hsum_t : Tendsto (fun (t : ℕ) ↦
      (P θ₀).real {ω | ε / 2 ≤ dist ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω) 0} +
      (P θ₀).real {ω | ε / 2 ≤ dist (empFisherAvg K t hK p lam (finiteHorizonObs t G Y ω) θ₀ i j)
        (fisherInfoRate K p lam (γ θ₀) θ₀ i j)}) atTop (𝓝 0) := by
    simpa using (hB_prob (ε / 2) (half_pos hε)).add (hF_prob (ε / 2) (half_pos hε))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_) hsum_t
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, sub_neg_eq_add, mem_union] at hω ⊢
  have hid : empHessAvg K t hK lam (finiteHorizonObs t G Y ω) θ₀ i j +
      fisherInfoRate K p lam (γ θ₀) θ₀ i j =
      (t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω -
        (empFisherAvg K t hK p lam (finiteHorizonObs t G Y ω) θ₀ i j -
          fisherInfoRate K p lam (γ θ₀) θ₀ i j) := by
    rw [empHessAvg_apply, phaseLogLikHess_apply, empFisherAvg_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply, smul_eq_mul, smul_eq_mul,
      ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    simp only [Z_md, Matrix.smul_apply, smul_eq_mul, finiteHorizonObs_apply, mul_add]
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    ring
  rw [hid] at hω
  by_contra hnot; push Not at hnot
  linarith [abs_sub ((t : ℝ)⁻¹ * ∑ r ∈ Finset.range t, Z_md t r ω)
    (empFisherAvg K t hK p lam (finiteHorizonObs t G Y ω) θ₀ i j -
      fisherInfoRate K p lam (γ θ₀) θ₀ i j), hnot.1, hnot.2]

/-- **Proposition (`prop:lan` (3), `main.tex` L432)**: Under `IsDEDProcess` and
`HasDEDLANAssumptions`, the normalized score `Δ_t(θ₀)` converges in distribution under `P_{θ₀, t}`
to the centered multivariate Gaussian `N(0, I₀)`. -/
theorem ded_score_tendstoInDistribution {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀]
    [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K} {Θ : Set (EuclideanSpace ℝ I₀)}
    {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ} {P : EuclideanSpace ℝ I₀ → Measure Ω}
    {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
    {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool}
    {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀) :
    let _ := hDED.isProbabilityMeasure hAss.theta0_mem;
    let _ : ∀ t, IsProbabilityMeasure (finiteHorizonLaw t (P θ₀) G Y) := fun t ↦
      @isProbabilityMeasure_finiteHorizonLaw _ _ t (P θ₀)
        (hDED.isProbabilityMeasure hAss.theta0_mem) G Y hDED.measurable_G hDED.measurable_Y;
    TendstoInDistribution (dedNormalizedScore K · hK p lam θ₀) atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun t ↦ finiteHorizonLaw t (P θ₀) G Y)
      (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)) := by
  classical
  let _ : IsProbabilityMeasure (P θ₀) := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ t, IsProbabilityMeasure (finiteHorizonLaw t (P θ₀) G Y) := fun t ↦
    isProbabilityMeasure_finiteHorizonLaw t hDED.measurable_G hDED.measurable_Y
  let I₀_mat := fisherInfoRate K p lam (γ θ₀) θ₀
  have hI₀_psd : I₀_mat.PosSemidef := hAss.fisherInfoRate_posDef.posSemidef
  have hΩ_dist : TendstoInDistribution
      (fun t ω ↦ dedNormalizedScore K t hK p lam θ₀ (finiteHorizonObs t G Y ω)) atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀) (fun _ ↦ P θ₀)
      (multivariateGaussian 0 I₀_mat) := by
    change TendstoInDistribution (fun t ↦ dedNormalizedScore K t hK p lam θ₀ ∘
        finiteHorizonObs t G Y) atTop id (fun _ ↦ P θ₀) (multivariateGaussian 0 I₀_mat)
    rw [tendstoInDistribution_multivariateGaussian_iff hI₀_psd
      (fun t ↦ ((measurable_dedNormalizedScore K t hK p lam θ₀).comp
        (measurable_finiteHorizonObs t hDED.measurable_G hDED.measurable_Y)).aemeasurable)
      HasLaw.id]
    intro u
    rw [inner_zero_left]
    let ℱ := dedFiltration G Y hDED.measurable_G hDED.measurable_Y
    let ξ : ℕ → ℕ → Ω → ℝ := fun t r ω ↦
      (Real.sqrt t)⁻¹ * boolVal (G r ω) *
        ((boolVal (Y r ω) - p θ₀ ⟨r % K, Nat.mod_lt r hK⟩) / p θ₀ ⟨r % K, Nat.mod_lt r hK⟩) *
        ⟪gradient (fun ϑ ↦ lam ϑ ⟨r % K, Nat.mod_lt r hK⟩) θ₀, u⟫
    obtain ⟨eps, heps, hp_bdd⟩ := hAss.exists_prob_bounds
    let M_grad : ℝ := ∑ r : Fin K, ‖gradient (fun ϑ ↦ lam ϑ r) θ₀‖
    let C_u : ℝ := (1 / eps) * M_grad * ‖u‖
    have hC_u0 : 0 ≤ C_u := by positivity
    have hξ_bdd : ∀ t r ω, |ξ t r ω| ≤ (Real.sqrt t)⁻¹ * C_u := fun t r ω ↦ by
      dsimp [ξ]
      have h1 : |boolVal (G r ω)| ≤ 1 := by
        rw [abs_of_nonneg (boolVal_nonneg _)]; exact boolVal_le_one _
      have h2 : |(boolVal (Y r ω) - p θ₀ ⟨r % K, Nat.mod_lt r hK⟩) /
          p θ₀ ⟨r % K, Nat.mod_lt r hK⟩| ≤ 1 / eps := by
        have hpr := hp_bdd θ₀ hAss.theta0_mem ⟨r % K, Nat.mod_lt r hK⟩
        have hnum : |boolVal (Y r ω) - p θ₀ ⟨r % K, Nat.mod_lt r hK⟩| ≤ 1 := by
          cases Y r ω
          · simp only [boolVal_false, zero_sub, abs_neg]
            rw [abs_le]; constructor <;> linarith
          · simp only [boolVal_true]
            rw [abs_le]; constructor <;> linarith
        rw [abs_div, abs_of_pos (heps.trans_le hpr.1)]
        exact div_le_div₀ zero_le_one hnum heps hpr.1
      have h3 : |⟪gradient (fun ϑ ↦ lam ϑ ⟨r % K, Nat.mod_lt r hK⟩) θ₀, u⟫| ≤ M_grad * ‖u‖ := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
        exact Finset.single_le_sum (f := fun r' : Fin K ↦ ‖gradient (fun ϑ ↦ lam ϑ r') θ₀‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      calc (Real.sqrt t)⁻¹ * |boolVal (G r ω)| *
              |(boolVal (Y r ω) - p θ₀ _) / p θ₀ _| * |⟪_, u⟫|
          ≤ (Real.sqrt t)⁻¹ * 1 * (1 / eps) * (M_grad * ‖u‖) := by gcongr
        _ = (Real.sqrt t)⁻¹ * C_u := by dsimp [C_u]; ring
    have hmda : IsMartingaleDiffArray ξ (fun _ ↦ ℱ) id (fun _ ↦ P θ₀) := by
      rw [isMartingaleDiffArray_iff]
      intro t r _
      let rK : Fin K := ⟨r % K, Nat.mod_lt r hK⟩
      let f : Bool → ℝ := fun y ↦ (Real.sqrt t)⁻¹ *
        ((boolVal y - p θ₀ rK) / p θ₀ rK) * ⟪gradient (fun ϑ ↦ lam ϑ rK) θ₀, u⟫
      have hsm1 : StronglyMeasurable[ℱ (r + 1)] (ξ t r) := by
        have heq : ξ t r = fun ω ↦ boolVal (G r ω) * f (Y r ω) := by
          ext ω; dsimp [ξ, f]; ring
        rw [heq]
        exact stronglyMeasurable_dedFiltration_succ_of_GY hDED.measurable_G hDED.measurable_Y r
          fun g y ↦ boolVal g * f y
      have hmeas_amb : Measurable (ξ t r) := by
        have heq : ξ t r = (fun q : Bool × Bool ↦ boolVal q.1 * f q.2) ∘
            fun ω ↦ (G r ω, Y r ω) := by ext ω; dsimp [ξ, f]; ring
        rw [heq]
        exact (measurable_of_finite _).comp ((hDED.measurable_G r).prodMk (hDED.measurable_Y r))
      have hmem : MemLp (ξ t r) 2 (P θ₀) :=
        MemLp.of_bound hmeas_amb.aestronglyMeasurable ((Real.sqrt t)⁻¹ * C_u)
          (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hξ_bdd t r ω)
      have hint : Integrable (ξ t r) (P θ₀) := hmem.integrable one_le_two
      have hpr_ne : p θ₀ rK ≠ 0 := (heps.trans_le (hp_bdd θ₀ hAss.theta0_mem rK).1).ne'
      have hcond_coeff : p θ₀ rK * f true + (1 - p θ₀ rK) * f false = 0 := by
        dsimp [f]; rw [boolVal_true, boolVal_false]; field_simp [hpr_ne]; ring
      have hcond : (P θ₀)[ξ t r | ℱ r] =ᵐ[P θ₀] 0 := by
        have heq : ξ t r = fun ω ↦ boolVal (G r ω) * f (Y r ω) := by
          ext ω; dsimp [ξ, f]; ring
        rw [heq]
        refine (condExp_boolVal_G_mul_eq_ae hDED hAss.theta0_mem r f).trans ?_
        filter_upwards with ω
        rw [Pi.zero_apply, mul_eq_zero]
        exact Or.inr hcond_coeff
      exact ⟨hsm1, hmem, hint, hcond⟩
    let v : ℝ≥0 := ⟨u.ofLp ⬝ᵥ I₀_mat.mulVec u.ofLp, hI₀_psd.dotProduct_mulVec_nonneg u.ofLp⟩
    have hv_inner : (v : ℝ) = ⟪u, I₀_mat.toEuclideanLin u⟫ :=
      (Matrix.inner_toEuclideanCLM I₀_mat u u).symm.trans
        (congrArg (⟪u, ·⟫) (Matrix.toEuclideanCLM_apply I₀_mat u))
    have hV_prob : ∀ ε > 0, Tendsto (fun t ↦ (P θ₀).real {ω |
        ε ≤ |rowPredictableQuadVar ξ (fun _ ↦ ℱ) id (fun _ ↦ P θ₀) t ω - (v : ℝ)|})
        atTop (𝓝 0) := by
      intro ε hε
      let c_r : Fin K → ℝ := fun r ↦ ⟪u, (phaseFisher K p lam r θ₀).toEuclideanLin u⟫
      have hv_sum : (v : ℝ) = (K : ℝ)⁻¹ * ∑ r : Fin K, γ θ₀ r * c_r r := by
        rw [hv_inner]
        dsimp only [I₀_mat]
        rw [fisherInfoRate_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
          map_smul, map_sum, smul_apply, sum_apply, inner_smul_right, inner_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, smul_apply, inner_smul_right, Matrix.toEuclideanCLM_apply]
      have havg := (tendstoInProb_empFisher_entry hDED hAss c_r)
      rw [tendstoInProb_iff] at havg
      refine (havg ε hε).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht_pos
      have hrow_ae : rowPredictableQuadVar ξ (fun _ ↦ ℱ) id (fun _ ↦ P θ₀) t =ᵐ[P θ₀]
          fun ω ↦ (t : ℝ)⁻¹ * ∑ r ∈ Finset.range t,
            boolVal (G r ω) * c_r ⟨r % K, Nat.mod_lt r hK⟩ := by
        have hall : ∀ r : Fin t, ∀ᵐ ω ∂(P θ₀),
            ((P θ₀)[fun ω' ↦ ξ t r.1 ω' ^ 2 | ℱ r.1]) ω =
              (t : ℝ)⁻¹ * (boolVal (G r.1 ω) * c_r ⟨r.1 % K, Nat.mod_lt r.1 hK⟩) := by
          intro r
          let rK : Fin K := ⟨r.1 % K, Nat.mod_lt r.1 hK⟩
          let g : Bool → ℝ := fun y ↦ (t : ℝ)⁻¹ *
            (((boolVal y - p θ₀ rK) / p θ₀ rK) * ⟪gradient (fun ϑ ↦ lam ϑ rK) θ₀, u⟫) ^ 2
          have heq_sq : (fun ω' ↦ ξ t r.1 ω' ^ 2) =
              fun ω' ↦ boolVal (G r.1 ω') * g (Y r.1 ω') := by
            ext ω'
            have hG2 : boolVal (G r.1 ω') ^ 2 = boolVal (G r.1 ω') := by
              cases G r.1 ω' <;> simp
            dsimp [ξ, g]
            rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg t), hG2]
            ring
          have hpr_ne : p θ₀ rK ≠ 0 := (heps.trans_le (hp_bdd θ₀ hAss.theta0_mem rK).1).ne'
          have hcoeff : p θ₀ rK * g true + (1 - p θ₀ rK) * g false = (t : ℝ)⁻¹ * c_r rK := by
            dsimp [g, c_r]
            rw [phaseFisher_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), map_smul,
              smul_apply, Matrix.toEuclideanCLM_apply, inner_smul_right,
              inner_toEuclideanLin_outerProdVec, boolVal_true, boolVal_false]
            field_simp [hpr_ne]; ring
          rw [heq_sq]
          refine (condExp_boolVal_G_mul_eq_ae hDED hAss.theta0_mem r.1 g).trans ?_
          filter_upwards with ω
          rw [hcoeff]; ring
        filter_upwards [eventually_all.mpr hall] with ω hω
        rw [rowPredictableQuadVar_def, id_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r hr ↦ hω ⟨r, Finset.mem_range.mp hr⟩
      refine measureReal_congr (hrow_ae.mono fun ω hω ↦ ?_)
      simp only [mem_ofPred_eq, Real.dist_eq, hω, hv_sum]
    have hL : IsCondLindebergArray ξ (fun _ ↦ ℱ) id (fun _ ↦ P θ₀) := by
      refine (isUncondLindebergArray_iff.mpr fun ε hε ↦ ?_).isCondLindebergArray
      have hsqrt_inv : Tendsto (fun t : ℕ ↦ (Real.sqrt t)⁻¹ * C_u) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const C_u
      refine tendsto_const_nhds.congr' ((hsqrt_inv.eventually (gt_mem_nhds hε)).mono fun t ht ↦ ?_)
      symm
      refine Finset.sum_eq_zero fun r _ ↦ setIntegral_measure_zero _ ?_
      have hemp : {ω : Ω | ε < |ξ t r ω|} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hξ_bdd t r ω).trans ht.le
      rw [hemp, measure_empty]
    have hclt := hmda.tendstoInDistribution_sum_of_condLindeberg (v := v) hV_prob hL HasLaw.id
    have hsum_eq : (fun t ω ↦ ∑ r ∈ Finset.range (id t), ξ t r ω) =
        fun t ω ↦ ⟪dedNormalizedScore K t hK p lam θ₀ (finiteHorizonObs t G Y ω), u⟫ := by
      ext t ω
      rw [id_eq, ← Fin.sum_univ_eq_sum_range, dedNormalizedScore_apply, inner_smul_left,
        conj_trivial, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [ξ]
      rw [inner_smul_left, conj_trivial, finiteHorizonObs_apply]
      ring
    exact hsum_eq ▸ hclt
  refine ⟨fun t ↦ (measurable_dedNormalizedScore K t hK p lam θ₀).aemeasurable,
    aemeasurable_id, ?_⟩
  refine hΩ_dist.tendsto.congr fun t ↦ Subtype.ext ?_
  change (Measure.map _ (P θ₀)) = (Measure.map _ (finiteHorizonLaw t (P θ₀) G Y))
  rw [finiteHorizonLaw_def, Measure.map_map (measurable_dedNormalizedScore K t hK p lam θ₀)
    (measurable_finiteHorizonObs t hDED.measurable_G hDED.measurable_Y)]
  rfl

end EmpiricalConvergenceAndCLT


end Papers.arxiv_2605_23210

end
