module

public import Papers.arxiv_1308_5875.Defs
public import Papers.arxiv_1308_5875.VBAKBoundedness
public import Papers.arxiv_1308_5875.KernelAndSLLN

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isambi S. Mbalawata, Simo Särkkä, Matti
   Vihola, Heikki Haario, "Adaptive Metropolis Algorithm Using Variational Bayesian Adaptive
   Kalman Filter", arXiv:1308.5875, https://arxiv.org/abs/1308.5875. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# End-to-End Strong Law of Large Numbers for VBAM (`arXiv:1308.5875`, Theorem 1)

Formalizes the end-to-end Strong Law of Large Numbers (Theorem 1 `th:slln`) and the Section 5
random-walk model specialization (`th_slln_rwm`) for the Variational Bayesian Adaptive Metropolis
(VBAM) algorithm from Mbalawata–Särkkä–Vihola–Haario (`arXiv:1308.5875`), combining:
- `ae_stay_in_support_of_hstep`: almost-sure support invariance of the Markov chain `{X_k}`;
- `lem_boundedness_frob_bounds` and `lem_sigmadifference`: uniform boundedness and diminishing
  covariance increments of the VB-AKF fixed-point sequence;
- `abs_vbamScaleUpdate_sub_le`: diminishing Robbins–Monro scale adaptation;
- `th_slln_of_diminishing`: adaptive MCMC strong law via `AdaptiveStrongLaw`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix ENNReal

namespace Papers.arxiv_1308_5875

/-! ### 1. Summability of Harmonic-Weighted Step Sizes -/

/-- Shifting index by `1` relates `∑_{k ≥ 1} k⁻¹ * gamma (k - 1)` to `∑_{k ≥ 0} (k + 1)⁻¹ * gamma k`
for summability. -/
theorem summable_inv_mul_shift_iff (gamma : ℕ → ℝ) :
    Summable (fun k : ℕ ↦ (k : ℝ)⁻¹ * gamma (k - 1)) ↔
      Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * gamma k) := by
  rw [← summable_nat_add_iff 1]
  refine summable_congr fun k ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]

/-- Exact `tsum` identity relating the 1-indexed series `∑' k, k⁻¹ * gamma (k - 1)` to the
0-indexed series `∑' k, (k + 1)⁻¹ * gamma k`. -/
theorem tsum_inv_mul_shift (gamma : ℕ → ℝ) :
    (∑' k : ℕ, (k : ℝ)⁻¹ * gamma (k - 1)) = ∑' k : ℕ, ((k : ℝ) + 1)⁻¹ * gamma k := by
  by_cases h : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * gamma k)
  · have hshift : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹ * gamma (k - 1)) :=
      (summable_inv_mul_shift_iff gamma).mpr h
    rw [hshift.tsum_eq_zero_add]
    simp only [Nat.cast_zero, _root_.inv_zero, zero_mul, zero_add]
    refine tsum_congr fun k ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  · have hns : ¬ Summable (fun k : ℕ ↦ (k : ℝ)⁻¹ * gamma (k - 1)) := by
      rwa [summable_inv_mul_shift_iff gamma]
    rw [tsum_eq_zero_of_not_summable hns, tsum_eq_zero_of_not_summable h]

/-- For a nonnegative sequence `gamma : ℕ → ℝ`, summability of `k⁻¹ * gamma k` is equivalent to
summability of `((k + 1)⁻¹ * gamma k)`. -/
theorem summable_inv_mul_iff_of_nonneg (gamma : ℕ → ℝ) (hgamma : ∀ k, 0 ≤ gamma k) :
    Summable (fun k : ℕ ↦ (k : ℝ)⁻¹ * gamma k) ↔
      Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * gamma k) := by
  rw [← summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹ * gamma k) 1,
    ← summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * gamma k) 1]
  constructor
  · intro hs
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity [hgamma (k + 1)]) (fun k ↦ ?_) hs
    refine mul_le_mul_of_nonneg_right ?_ (hgamma (k + 1))
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    exact inv_anti₀ hk (by push_cast; linarith)
  · intro hs
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity [hgamma (k + 1)]) (fun k ↦ ?_)
      (hs.mul_left 2)
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (((k + 1 : ℕ) : ℝ) + 1)⁻¹ := by
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hk hk1]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    calc ((k + 1 : ℕ) : ℝ)⁻¹ * gamma (k + 1)
        ≤ (2 * (((k + 1 : ℕ) : ℝ) + 1)⁻¹) * gamma (k + 1) :=
          mul_le_mul_of_nonneg_right hinv (hgamma (k + 1))
      _ = 2 * ((((k + 1 : ℕ) : ℝ) + 1)⁻¹ * gamma (k + 1)) := by ring

/-! ### 2. Almost-Sure Support Preservation -/

/-- If `X 0` starts almost surely in `{z | 0 < piHat z}` and each conditional transition
distribution matches `vbamKernel piHat (lam k ω) (st k ω).Sigma (X k ω)`, then almost surely
`0 < piHat (X k ω)` holds simultaneously for all `k : ℕ`. -/
theorem ae_stay_in_support_of_hstep {d n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {piHat : EuclideanSpace ℝ (Fin d) → ℝ} (hpi : Measurable piHat)
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ k, Measurable[ℱ k] (X k))
    {lam : ℕ → Ω → ℝ} {st : ℕ → Ω → VBAKFState n d}
    (hX0 : ∀ᵐ ω ∂P, 0 < piHat (X 0 ω))
    (hstep : ∀ k ⦃A_set : Set (EuclideanSpace ℝ (Fin d))⦄, MeasurableSet A_set →
      P[A_set.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
        fun ω ↦ (vbamKernel piHat (lam k ω) (st k ω).Sigma (X k ω)).real A_set) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < piHat (X k ω) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z | 0 < piHat z}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hpi
  have hSc : MeasurableSet Sᶜ := hS.compl
  have hk_all : ∀ k : ℕ, ∀ᵐ ω ∂P, 0 < piHat (X k ω) := by
    intro k
    induction k with
    | zero => exact hX0
    | succ k ih =>
      have hX_mΩ : Measurable (X (k + 1)) := (hX_meas (k + 1)).mono (ℱ.le (k + 1)) le_rfl
      have hind_meas : Measurable (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1)) :=
        (measurable_const.indicator hSc).comp hX_mΩ
      have hind_int : Integrable (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1)) P := by
        refine Integrable.of_bound hind_meas.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
        dsimp only [Function.comp_apply]
        by_cases hmem : X (k + 1) ω ∈ Sᶜ
        · simp [Set.indicator_of_mem hmem]
        · simp [Set.indicator_of_notMem hmem]
      have hce_int :
          ∫ ω, P[Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] ω ∂P =
            ∫ ω, (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1)) ω ∂P :=
        integral_condExp (ℱ.le k)
      have hrhs_zero :
          (fun ω ↦ (vbamKernel piHat (lam k ω) (st k ω).Sigma (X k ω)).real Sᶜ) =ᵐ[P] 0 := by
        refine ih.mono fun ω hω ↦ ?_
        dsimp only [Pi.zero_apply]
        rw [vbamKernel_def, Measure.real]
        have hzero : covGaussianRWMHKernel piHat (lam k ω • (st k ω).Sigma) (X k ω) Sᶜ = 0 :=
          covGaussianRWMHKernel_apply_support_compl hpi (show X k ω ∈ S from hω)
        rw [hzero, ENNReal.toReal_zero]
      have hlhs_zero : ∫ ω, (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1)) ω ∂P = 0 := by
        calc ∫ ω, (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1)) ω ∂P
            = ∫ ω, P[Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] ω ∂P := hce_int.symm
          _ = ∫ ω, (vbamKernel piHat (lam k ω) (st k ω).Sigma (X k ω)).real Sᶜ ∂P :=
              integral_congr_ae (hstep k hSc)
          _ = ∫ _ω, (0 : ℝ) ∂P := integral_congr_ae hrhs_zero
          _ = 0 := integral_zero _ _
      have hpre_meas : MeasurableSet (X (k + 1) ⁻¹' Sᶜ) := hX_mΩ hSc
      have hind_eq : (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1)) =
          (X (k + 1) ⁻¹' Sᶜ).indicator 1 := by
        ext ω
        simp only [Function.comp_apply, Set.indicator, Set.mem_preimage, Pi.one_apply]
      rw [hind_eq, integral_indicator_one hpre_meas, Measure.real] at hlhs_zero
      have hnull : P (X (k + 1) ⁻¹' Sᶜ) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hlhs_zero).resolve_right (measure_ne_top P _)
      have hae : ∀ᵐ ω ∂P, ω ∉ X (k + 1) ⁻¹' Sᶜ := by
        rw [ae_iff]
        have hset : {a : Ω | ¬a ∉ X (k + 1) ⁻¹' Sᶜ} = X (k + 1) ⁻¹' Sᶜ := by
          ext ω; simp only [Set.mem_ofPred_eq, not_not, Set.mem_preimage, Set.mem_compl_iff]
        rw [hset, hnull]
      exact hae.mono fun ω hω ↦ by
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, S] at hω
        exact hω
  exact MeasureTheory.ae_all_iff.mpr hk_all

/-! ### 3. End-to-End Strong Law of Large Numbers (Theorem 1 `th:slln`) -/

private lemma isFeasibleCov_of_vbamSeq {n d : ℕ} {mu₁ mu₂ : ℝ}
    {A Q : ℕ → Matrix (Fin n) (Fin n) ℝ} {H : ℕ → Matrix (Fin d) (Fin n) ℝ}
    {y : ℕ → Fin d → ℝ} {st : ℕ → VBAKFState n d}
    (hseq : IsVBAMFixedPointSequence mu₁ mu₂ A Q H y st) (k : ℕ) :
    IsFeasibleCov mu₁ mu₂ (st k).Sigma := by
  rw [isVBAMFixedPointSequence_iff] at hseq
  cases k with
  | zero => exact hseq.1
  | succ k => exact (hseq.2.2.2 k).2.1

private lemma nu_eq_init_add_of_vbamSeq {n d : ℕ} {mu₁ mu₂ : ℝ}
    {A Q : ℕ → Matrix (Fin n) (Fin n) ℝ} {H : ℕ → Matrix (Fin d) (Fin n) ℝ}
    {y : ℕ → Fin d → ℝ} {st : ℕ → VBAKFState n d} {nu₀ : ℝ}
    (hnu0 : (st 0).nu = nu₀) (hseq : IsVBAMFixedPointSequence mu₁ mu₂ A Q H y st) (k : ℕ) :
    (st k).nu = nu₀ + k := by
  rw [isVBAMFixedPointSequence_iff] at hseq
  induction k with
  | zero => simp [hnu0]
  | succ k ih =>
    rw [(hseq.2.2.2 k).1, ih]
    push_cast
    ring

private lemma frobNorm_seq_diff_le_of_bounded {d n : ℕ} {mu₁ mu₂ nu₀ R : ℝ}
    {A Q : ℕ → Matrix (Fin n) (Fin n) ℝ} {H : ℕ → Matrix (Fin d) (Fin n) ℝ}
    {y : ℕ → Fin d → ℝ} {st : ℕ → VBAKFState n d}
    {L : ℕ} {β₁ β₂ γ₁ γ₂ M_A M_Ainv M_Q M_H : ℝ}
    (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂) (hnu₀ : (d : ℝ) + 1 < nu₀)
    (hQ_psd : ∀ k, (Q k).PosSemidef) (hA_unit : ∀ k, IsUnit (A k))
    (hMA : ∀ k i j, |A k i j| ≤ M_A) (hMAinv : ∀ k i j, |(A k)⁻¹ i j| ≤ M_Ainv)
    (hMQ : ∀ k i j, |Q k i j| ≤ M_Q) (hMH : ∀ k i j, |H k i j| ≤ M_H)
    (hy_bd : ∀ k, Real.sqrt (y k ⬝ᵥ y k) ≤ max R 0)
    (hnu_init : (st 0).nu = nu₀)
    (hseq : IsVBAMFixedPointSequence mu₁ mu₂ A Q H y st)
    (hUCO : IsVBAMUniformlyCompletelyObservable A (fun j ↦ H (j + 1))
      (fun j ↦ (st (j + 1)).Sigma) L β₁ β₂)
    (hUCC : IsVBAMUniformlyCompletelyControllable A Q L γ₁ γ₂) :
    ∃ cSigma : ℝ, 0 ≤ cSigma ∧ ∀ k : ℕ,
      frobNorm ((st (k + 1)).Sigma - (st k).Sigma) ≤
        cSigma * (nu₀ + ((k + 1 : ℕ) : ℝ) - (d : ℝ) - 1)⁻¹ := by
  obtain ⟨cS, cP, cXi, hcS, hcP, hcXi, hbounds⟩ :=
    lem_boundedness_frob_bounds hmu₁ hmu₁₂ hQ_psd hA_unit hMA hMAinv hMQ hMH hy_bd hseq hUCO hUCC
  have hnu_all : ∀ k, (st k).nu = nu₀ + k := nu_eq_init_add_of_vbamSeq hnu_init hseq
  have hnu_pos : ∀ k ≥ 1, (d : ℝ) + 1 < (st k).nu := fun k _ ↦ by
    rw [hnu_all k]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hseq' := (isVBAMFixedPointSequence_iff mu₁ mu₂ A Q H y st).mp hseq
  have hstep_sig : ∀ k ≥ 1, (st k).Sigma = (st (k - 1)).Sigma ∨
      ((st k).nu = (st (k - 1)).nu + 1 ∧
        (st k).Sigma = (((st (k - 1)).nu - d - 1) / ((st k).nu - d - 1)) • (st (k - 1)).Sigma +
          (1 / ((st k).nu - d - 1)) • (H k * (st k).cov * (H k)ᵀ) +
          (1 / ((st k).nu - d - 1)) •
            Matrix.vecMulVec (y k - H k *ᵥ (st k).mean) (y k - H k *ᵥ (st k).mean)) := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rcases isVBAMFixedPointUpdate_sigma_eq_or_trunc (hseq'.2.2.2 j).2.2 with htr | hfp
    · exact Or.inl htr
    · exact Or.inr ⟨(hseq'.2.2.2 j).1, hfp⟩
  have hSigma_bdd : ∀ k ≥ 1, frobNorm (st (k - 1)).Sigma ≤ cS := fun k hk ↦ by
    rw [frobNorm_def]; exact (hbounds k hk).1
  have hP_bdd : ∀ k ≥ 1, frobNorm (H k * (st k).cov * (H k)ᵀ) ≤ cP := fun k hk ↦ by
    rw [frobNorm_def]; exact (hbounds k hk).2.1
  have hXi_bdd : ∀ k ≥ 1,
      frobNorm (Matrix.vecMulVec (y k - H k *ᵥ (st k).mean) (y k - H k *ᵥ (st k).mean)) ≤ cXi :=
    fun k hk ↦ by rw [frobNorm_def]; exact (hbounds k hk).2.2
  have hdiff := lem_sigmadifference (fun k ↦ (st k).Sigma) (fun k ↦ (st k).nu) H
    (fun k ↦ (st k).cov) y (fun k ↦ (st k).mean) hcS hcP hcXi hnu_pos hstep_sig
    hSigma_bdd hP_bdd hXi_bdd
  refine ⟨cS + cP + cXi, by positivity, fun k ↦ ?_⟩
  have hk := hdiff (k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hk
  rwa [hnu_all (k + 1)] at hk

/-- **Strong Law of Large Numbers for VBAM (`arXiv:1308.5875`, Theorem 1 `th:slln`)**:
Suppose the unnormalized target density `piHat` on `ℝ^d` is measurable, nonnegative, bounded
(`piHat ≤ M_pi`), integrable with positive total mass, and compactly supported
(`‖x‖ > R → piHat x = 0`). Assume `(X_k, lam_k, st_k)` is an adapted VBAM Markov process whose
filter trajectory satisfies the VBAM fixed-point sequence relation under UCO and UCC, with scale
`lam_k ∈ [deltaLambda, deltaLambda⁻¹]` updated via `vbamScaleUpdate` (or kept constant) with
nonnegative step sizes `gamma_k` satisfying `∑ (k + 1)⁻¹ * gamma_k < ∞`. Then for every bounded
measurable observable `f`, the Cesàro averages `n⁻¹ * ∑_{k=1}^n f(X_k)` converge almost surely to
`∫ f dπ`. -/
theorem th_slln {d n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {piHat : EuclideanSpace ℝ (Fin d) → ℝ} (hpi : Measurable piHat)
    {M_pi R deltaLambda mu₁ mu₂ nu₀ : ℝ} (hM_pos : 0 < M_pi) (hdelta : 0 < deltaLambda)
    (hdelta1 : deltaLambda ≤ 1) (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂) (hnu₀ : (d : ℝ) + 1 < nu₀)
    (hpi_nonneg : ∀ x, 0 ≤ piHat x) (hpi_le : ∀ x, piHat x ≤ M_pi)
    (hpi_int_pos : 0 < ∫ x, piHat x ∂volume)
    (hR_supp : ∀ x, R < ‖x‖ → piHat x = 0)
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ k, Measurable[ℱ k] (X k))
    {lam : ℕ → Ω → ℝ} {st : ℕ → Ω → VBAKFState n d} {gamma : ℕ → ℝ}
    (hlam_meas : ∀ k, Measurable[ℱ k] (lam k))
    (hSigma_meas : ∀ k, Measurable[ℱ k] (fun ω ↦ (st k ω).Sigma))
    (hlam_mem : ∀ ω k, lam k ω ∈ Set.Icc deltaLambda deltaLambda⁻¹)
    (hlam_step : ∀ k ω, lam (k + 1) ω = lam k ω ∨
      ∃ alphaBar ∈ Set.Icc (0 : ℝ) 1, ∃ alphaK ∈ Set.Icc (0 : ℝ) 1,
        lam (k + 1) ω = vbamScaleUpdate deltaLambda alphaBar (gamma k) alphaK (lam k ω))
    (hnu_init : ∀ ω, (st 0 ω).nu = nu₀)
    (hX0 : ∀ᵐ ω ∂P, 0 < piHat (X 0 ω))
    (hstep : ∀ k ⦃A_set : Set (EuclideanSpace ℝ (Fin d))⦄, MeasurableSet A_set →
      P[A_set.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
        fun ω ↦ (vbamKernel piHat (lam k ω) (st k ω).Sigma (X k ω)).real A_set)
    {A Q : ℕ → Matrix (Fin n) (Fin n) ℝ} {H : ℕ → Matrix (Fin d) (Fin n) ℝ}
    {L : ℕ} {β₁ β₂ γ₁ γ₂ M_A M_Ainv M_Q M_H : ℝ}
    (hQ_psd : ∀ k, (Q k).PosSemidef) (hA_unit : ∀ k, IsUnit (A k))
    (hMA : ∀ k i j, |A k i j| ≤ M_A) (hMAinv : ∀ k i j, |(A k)⁻¹ i j| ≤ M_Ainv)
    (hMQ : ∀ k i j, |Q k i j| ≤ M_Q) (hMH : ∀ k i j, |H k i j| ≤ M_H)
    (hUCO : ∀ Sigma_seq : ℕ → Matrix (Fin d) (Fin d) ℝ,
      (∀ k, IsFeasibleCov mu₁ mu₂ (Sigma_seq k)) →
      IsVBAMUniformlyCompletelyObservable A (fun j ↦ H (j + 1)) Sigma_seq L β₁ β₂)
    (hUCC : IsVBAMUniformlyCompletelyControllable A Q L γ₁ γ₂)
    (hseq : ∀ ω, IsVBAMFixedPointSequence mu₁ mu₂ A Q H (fun k ↦ (X k ω).ofLp) (fun k ↦ st k ω))
    (hgamma_nn : ∀ k, 0 ≤ gamma k)
    (hgamma_sum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * gamma k))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {C_f : ℝ} (hf_bdd : ∀ x, |f x| ≤ C_f) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, f (X k ω))
      atTop (𝓝 (∫ x,
        f x ∂(normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (piHat x))))) := by
  classical
  let Θ_proc : ℕ → Ω → FeasibleVBAMParam d deltaLambda mu₁ mu₂ := fun k ω ↦
    ⟨(lam k ω, (st k ω).Sigma), hlam_mem ω k, isFeasibleCov_of_vbamSeq (hseq ω) k⟩
  have hΘ_meas : ∀ k, Measurable[ℱ k] (Θ_proc k) := fun k ↦
    ((hlam_meas k).prodMk (hSigma_meas k)).subtype_mk
  have hstep' : ∀ k ⦃A_set : Set (EuclideanSpace ℝ (Fin d))⦄, MeasurableSet A_set →
      P[A_set.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
        fun ω ↦ (vbamParamKernel piHat hpi hdelta hmu₁ (Θ_proc k ω, X k ω)).real A_set := by
    intro k A_set hA_set
    refine (hstep k hA_set).trans (ae_of_all P fun ω ↦ ?_)
    change (vbamKernel piHat (lam k ω) (st k ω).Sigma (X k ω)).real A_set =
      (vbamParamKernel piHat hpi hdelta hmu₁ (Θ_proc k ω, X k ω)).real A_set
    rw [vbamParamKernel_apply]
  have hX_supp : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < piHat (X k ω) :=
    ae_stay_in_support_of_hstep hpi hX_meas hX0 hstep
  have hX_norm : ∀ᵐ ω ∂P, ∀ k : ℕ, ‖X k ω‖ ≤ max R 0 := by
    refine hX_supp.mono fun ω hω k ↦ ?_
    have hleR : ‖X k ω‖ ≤ R := by
      by_contra hlt
      exact (hω k).ne' (hR_supp (X k ω) (lt_of_not_ge hlt))
    exact hleR.trans (le_max_left R 0)
  let a : ℕ → ℝ := fun k ↦ (nu₀ + ((k + 1 : ℕ) : ℝ) - (d : ℝ) - 1)⁻¹
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp only [a]
    have hpos : 0 < nu₀ + ((k + 1 : ℕ) : ℝ) - (d : ℝ) - 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    exact inv_nonneg.mpr hpos.le
  have ha_sum : Summable (fun k : ℕ ↦ a k / ((k : ℝ) + 1)) := by
    have hs := summable_inv_mul_vbakfWeight hnu₀ (fun k : ℕ ↦ rfl)
    exact hs.congr fun k ↦ (div_eq_inv_mul _ _).symm
  have hgamma_sum' : Summable (fun k : ℕ ↦ gamma k / ((k : ℝ) + 1)) :=
    hgamma_sum.congr fun k ↦ (div_eq_inv_mul _ _).symm
  have hpath_bound : ∀ ω, (∀ k : ℕ, ‖X k ω‖ ≤ max R 0) →
      ∃ cS : ℝ, 0 ≤ cS ∧ ∀ k : ℕ,
        frobNorm ((Θ_proc (k + 1) ω).1.2 - (Θ_proc k ω).1.2) ≤ cS * a k := by
    intro ω hω_norm
    have hy_bd : ∀ k, Real.sqrt ((X k ω).ofLp ⬝ᵥ (X k ω).ofLp) ≤ max R 0 := fun k ↦ by
      have hdot : (X k ω).ofLp ⬝ᵥ (X k ω).ofLp = ∑ i : Fin d, ‖(X k ω).ofLp i‖ ^ 2 := by
        simp only [dotProduct, Real.norm_eq_abs, sq_abs]
        exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
      rw [hdot, ← EuclideanSpace.norm_eq (X k ω)]
      exact hω_norm k
    have hUCO_ω := hUCO (fun j ↦ (st (j + 1) ω).Sigma)
      (fun j ↦ isFeasibleCov_of_vbamSeq (hseq ω) (j + 1))
    exact frobNorm_seq_diff_le_of_bounded hmu₁ hmu₁₂ hnu₀ hQ_psd hA_unit hMA hMAinv hMQ hMH
      hy_bd (hnu_init ω) (hseq ω) hUCO_ω hUCC
  let cSigma : Ω → ℝ := fun ω ↦
    if h : ∀ k : ℕ, ‖X k ω‖ ≤ max R 0 then (hpath_bound ω h).choose else 0
  have hcSigma_nn : ∀ ω, 0 ≤ cSigma ω := fun ω ↦ by
    dsimp only [cSigma]
    split_ifs with h
    · exact (hpath_bound ω h).choose_spec.1
    · exact le_rfl
  let cLambda : Ω → ℝ := fun _ ↦ deltaLambda⁻¹ * Real.exp 1
  have hcLambda_nn : ∀ ω, 0 ≤ cLambda ω := fun _ ↦ by
    dsimp only [cLambda]
    positivity
  have hdim : ∀ᵐ ω ∂P, ∀ k : ℕ,
      frobNorm ((Θ_proc (k + 1) ω).1.2 - (Θ_proc k ω).1.2) ≤ cSigma ω * a k ∧
        |(Θ_proc (k + 1) ω).1.1 - (Θ_proc k ω).1.1| ≤ cLambda ω * gamma k := by
    refine hX_norm.mono fun ω hω k ↦ ⟨?_, ?_⟩
    · have hcS : cSigma ω = (hpath_bound ω hω).choose := by
        dsimp only [cSigma]
        split_ifs; rfl
      rw [hcS]
      exact (hpath_bound ω hω).choose_spec.2 k
    · dsimp only [Θ_proc, cLambda]
      rcases hlam_step k ω with hconst | ⟨alphaBar, haBar, alphaK, haK, hupd⟩
      · rw [hconst, sub_self, abs_zero]
        exact mul_nonneg (by positivity) (hgamma_nn k)
      · rw [hupd]
        exact abs_vbamScaleUpdate_sub_le hdelta hdelta1 (hlam_mem ω k) haBar haK (hgamma_nn k)
  exact th_slln_of_diminishing hpi hM_pos hdelta hdelta1 hmu₁ hmu₁₂ hpi_nonneg hpi_le hpi_int_pos
    hR_supp hX_meas hΘ_meas hX0 hstep' ha_nn hgamma_nn hcSigma_nn hcLambda_nn hdim ha_sum
    hgamma_sum' hf_meas hf_bdd

/-- **Section 5 Random-Walk Model SLLN Corollary (`th:slln` for Eq. (27), `eq:RWM`)**:
Specializes `th_slln` to the Section 5 random-walk state-space model `A_k = I`, `H_k = I`, and
`Q_k = rwmProcessCov d sigmaQ` (`sigmaQ ≠ 0`), automatically discharging positive semidefiniteness,
invertibility, uniform entry bounds, UCO (`rwm_isUCO`), and UCC (`rwm_isUCC`). -/
theorem th_slln_rwm {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {piHat : EuclideanSpace ℝ (Fin d) → ℝ} (hpi : Measurable piHat)
    {M_pi R deltaLambda mu₁ mu₂ nu₀ sigmaQ : ℝ}
    (hM_pos : 0 < M_pi) (hdelta : 0 < deltaLambda) (hdelta1 : deltaLambda ≤ 1)
    (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂) (hnu₀ : (d : ℝ) + 1 < nu₀) (hsigmaQ : sigmaQ ≠ 0)
    (hpi_nonneg : ∀ x, 0 ≤ piHat x) (hpi_le : ∀ x, piHat x ≤ M_pi)
    (hpi_int_pos : 0 < ∫ x, piHat x ∂volume)
    (hR_supp : ∀ x, R < ‖x‖ → piHat x = 0)
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ k, Measurable[ℱ k] (X k))
    {lam : ℕ → Ω → ℝ} {st : ℕ → Ω → VBAKFState d d} {gamma : ℕ → ℝ}
    (hlam_meas : ∀ k, Measurable[ℱ k] (lam k))
    (hSigma_meas : ∀ k, Measurable[ℱ k] (fun ω ↦ (st k ω).Sigma))
    (hlam_mem : ∀ ω k, lam k ω ∈ Set.Icc deltaLambda deltaLambda⁻¹)
    (hlam_step : ∀ k ω, lam (k + 1) ω = lam k ω ∨
      ∃ alphaBar ∈ Set.Icc (0 : ℝ) 1, ∃ alphaK ∈ Set.Icc (0 : ℝ) 1,
        lam (k + 1) ω = vbamScaleUpdate deltaLambda alphaBar (gamma k) alphaK (lam k ω))
    (hnu_init : ∀ ω, (st 0 ω).nu = nu₀)
    (hX0 : ∀ᵐ ω ∂P, 0 < piHat (X 0 ω))
    (hstep : ∀ k ⦃A_set : Set (EuclideanSpace ℝ (Fin d))⦄, MeasurableSet A_set →
      P[A_set.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
        fun ω ↦ (vbamKernel piHat (lam k ω) (st k ω).Sigma (X k ω)).real A_set)
    (hseq : ∀ ω, IsVBAMFixedPointSequence mu₁ mu₂
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ rwmProcessCov d sigmaQ)
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun k ↦ (X k ω).ofLp) (fun k ↦ st k ω))
    (hgamma_nn : ∀ k, 0 ≤ gamma k)
    (hgamma_sum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * gamma k))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {C_f : ℝ} (hf_bdd : ∀ x, |f x| ≤ C_f) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, f (X k ω))
      atTop
      (𝓝 (∫ x, f x ∂(normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (piHat x))))) := by
  have hQ_psd : ∀ _k : ℕ, (rwmProcessCov d sigmaQ).PosSemidef := fun _ ↦ by
    rw [rwmProcessCov_def]
    exact Matrix.PosSemidef.one.smul (sq_nonneg sigmaQ)
  have hA_unit : ∀ _k : ℕ, IsUnit (1 : Matrix (Fin d) (Fin d) ℝ) := fun _ ↦ isUnit_one
  have h1_bd : ∀ (_k : ℕ) (i j : Fin d), |(1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ 1 :=
    fun _ i j ↦ by
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
  have hAinv_bd : ∀ (_k : ℕ) (i j : Fin d),
      |((1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ i j| ≤ 1 := fun k i j ↦ by
    rw [inv_one]
    exact h1_bd k i j
  have hQ_bd : ∀ (_k : ℕ) (i j : Fin d), |rwmProcessCov d sigmaQ i j| ≤ sigmaQ ^ 2 :=
    fun k i j ↦ by
      rw [rwmProcessCov_def, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      simpa using mul_le_of_le_one_right (sq_nonneg sigmaQ) (h1_bd k i j)
  have hUCO : ∀ Sigma_seq : ℕ → Matrix (Fin d) (Fin d) ℝ,
      (∀ k, IsFeasibleCov mu₁ mu₂ (Sigma_seq k)) →
      IsVBAMUniformlyCompletelyObservable (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Sigma_seq 1 mu₂⁻¹ mu₁⁻¹ :=
    fun Sigma_seq hfeas ↦ rwm_isUCO hmu₁ hmu₁₂ hfeas
  have hUCC : IsVBAMUniformlyCompletelyControllable
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ ↦ rwmProcessCov d sigmaQ)
      1 (sigmaQ ^ 2) (sigmaQ ^ 2) :=
    rwm_isUCC hsigmaQ
  exact th_slln hpi hM_pos hdelta hdelta1 hmu₁ hmu₁₂ hnu₀ hpi_nonneg hpi_le hpi_int_pos hR_supp
    hX_meas hlam_meas hSigma_meas hlam_mem hlam_step hnu_init hX0 hstep hQ_psd hA_unit h1_bd
    hAinv_bd hQ_bd h1_bd hUCO hUCC hseq hgamma_nn hgamma_sum hf_meas hf_bdd

/-! ### 4. Unconditional Non-Vacuity Witness -/

/-- **Unconditional non-vacuity witness for `th_slln_rwm` (and hence `th_slln`)**: on `ℝ^2` with
target density `1_{closedBall 0 1}`, anisotropic feasible proposal covariance
`Sigma₀ = diag(1, 3 / 2)`, non-constant Robbins–Monro scale sequence `(lam_k)`, and non-constant
bounded measurable observable `f(x) = min 1 (max (-1) (x 0))`, all hypotheses and the almost-sure
SLLN conclusion of `th_slln_rwm` hold simultaneously. -/
theorem th_slln_nonvacuous_witness :
    ∃ (piHat : EuclideanSpace ℝ (Fin 2) → ℝ)
      (M_pi R deltaLambda mu₁ mu₂ nu₀ sigmaQ : ℝ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → EuclideanSpace ℝ (Fin 2))))
      (P : Measure (ℕ → EuclideanSpace ℝ (Fin 2)))
      (X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
      (lam : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ)
      (st : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → VBAKFState 2 2)
      (gamma : ℕ → ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (C_f : ℝ),
      Measurable piHat ∧
      0 < M_pi ∧ 0 < deltaLambda ∧ deltaLambda ≤ 1 ∧ 0 < mu₁ ∧ mu₁ ≤ mu₂ ∧
      ((2 : ℕ) : ℝ) + 1 < nu₀ ∧ sigmaQ ≠ 0 ∧
      (∀ x, 0 ≤ piHat x) ∧ (∀ x, piHat x ≤ M_pi) ∧
      0 < ∫ x, piHat x ∂volume ∧
      (∀ x, R < ‖x‖ → piHat x = 0) ∧
      IsProbabilityMeasure P ∧
      (∀ k, Measurable[ℱ k] (X k)) ∧
      (∀ k, Measurable[ℱ k] (lam k)) ∧
      (∀ k, Measurable[ℱ k] (fun ω ↦ (st k ω).Sigma)) ∧
      (∀ ω k, lam k ω ∈ Set.Icc deltaLambda deltaLambda⁻¹) ∧
      (∀ k ω, lam (k + 1) ω = lam k ω ∨
        ∃ alphaBar ∈ Set.Icc (0 : ℝ) 1, ∃ alphaK ∈ Set.Icc (0 : ℝ) 1,
          lam (k + 1) ω = vbamScaleUpdate deltaLambda alphaBar (gamma k) alphaK (lam k ω)) ∧
      (∀ ω, (st 0 ω).nu = nu₀) ∧
      (∀ᵐ ω ∂P, 0 < piHat (X 0 ω)) ∧
      (∀ k ⦃A_set : Set (EuclideanSpace ℝ (Fin 2))⦄, MeasurableSet A_set →
        P[A_set.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
          fun ω ↦ (vbamKernel piHat (lam k ω) (st k ω).Sigma (X k ω)).real A_set) ∧
      (∀ ω, IsVBAMFixedPointSequence mu₁ mu₂
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ rwmProcessCov 2 sigmaQ)
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun k ↦ (X k ω).ofLp) (fun k ↦ st k ω)) ∧
      (∀ k, 0 ≤ gamma k) ∧
      Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * gamma k) ∧
      Measurable f ∧ (∀ x, |f x| ≤ C_f) ∧
      lam 1 (fun _ ↦ 0) ≠ lam 0 (fun _ ↦ 0) ∧
      (st 0 (fun _ ↦ 0)).Sigma 0 0 ≠ (st 0 (fun _ ↦ 0)).Sigma 1 1 ∧
      (∃ x₁ x₂, f x₁ ≠ f x₂) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, f (X k ω))
        atTop
        (𝓝 (∫ x, f x ∂(normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (piHat x)))))) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let piHat : E → ℝ := (Metric.closedBall (0 : E) 1).indicator 1
  have hpi_meas : Measurable piHat := measurable_const.indicator measurableSet_closedBall
  have hpi_nonneg : ∀ x : E, 0 ≤ piHat x := fun x ↦ by
    dsimp only [piHat]
    by_cases hx : x ∈ Metric.closedBall (0 : E) 1
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hpi_le : ∀ x : E, piHat x ≤ 1 := fun x ↦ by
    dsimp only [piHat]
    by_cases hx : x ∈ Metric.closedBall (0 : E) 1
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hpi_int_pos : 0 < ∫ x, piHat x ∂volume := by
    dsimp only [piHat]
    rw [integral_indicator_one measurableSet_closedBall, Measure.real]
    have hpos : 0 < volume (Metric.closedBall (0 : E) 1) :=
      lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) zero_lt_one)
        (measure_mono Metric.ball_subset_closedBall)
    exact ENNReal.toReal_pos hpos.ne' measure_closedBall_lt_top.ne
  have hR_supp : ∀ x : E, (1 : ℝ) < ‖x‖ → piHat x = 0 := fun x hx ↦ by
    have hnot : x ∉ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact not_le.mpr hx
    exact Set.indicator_of_notMem hnot _
  let deltaLambda : ℝ := 1 / 2
  let mu₁ : ℝ := 1 / 2
  let mu₂ : ℝ := 2
  let gamma : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hgamma_nn : ∀ k, 0 ≤ gamma k := fun k ↦ by dsimp only [gamma]; positivity
  have hgamma_sum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * gamma k) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun k ↦ by
      dsimp only [gamma]
      push_cast
      rw [one_div, ← inv_pow, sq]
      ring
  let lamDet : ℕ → ℝ := Nat.rec 1 fun k prev ↦
    vbamScaleUpdate deltaLambda (1 / 4) (gamma k) (1 / 2) prev
  have hlamDet_mem : ∀ k, lamDet k ∈ Set.Icc deltaLambda deltaLambda⁻¹ := fun k ↦ by
    cases k with
    | zero =>
      dsimp only [lamDet, deltaLambda]
      constructor <;> norm_num
    | succ k =>
      exact clampInterval_mem_Icc (by dsimp only [deltaLambda]; norm_num) _
  have hlamDet_ne : lamDet 1 ≠ lamDet 0 := by
    have h1 : (1 : ℝ) < lamDet 1 := by
      change (1 : ℝ) < max (1 / 2) (min (1 / 2 : ℝ)⁻¹
        (1 * Real.exp (gamma 0 * (1 / 2 - 1 / 4))))
      have hexp : (1 : ℝ) < 1 * Real.exp (gamma 0 * (1 / 2 - 1 / 4)) := by
        rw [one_mul, Real.one_lt_exp_iff]
        dsimp only [gamma]
        norm_num
      have hmin : (1 : ℝ) < min (1 / 2 : ℝ)⁻¹ (1 * Real.exp (gamma 0 * (1 / 2 - 1 / 4))) :=
        lt_min (by norm_num) hexp
      exact lt_of_lt_of_le hmin (le_max_right _ _)
    exact ne_of_gt h1
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let Sigma₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3 / 2]
  have hSig0_feas : IsFeasibleCov mu₁ mu₂ Sigma₀ := by
    rw [isFeasibleCov_iff]
    constructor
    · rw [show Sigma₀ - mu₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1 / 2, 1] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Sigma₀, mu₁] <;> norm_num]
      exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
    · rw [show mu₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Sigma₀ = Matrix.diagonal ![1, 1 / 2] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Sigma₀, mu₂] <;> norm_num]
      exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hP0_pd : P₀.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  let st₀ : VBAKFState 2 2 := ⟨4, 0, P₀, Sigma₀⟩
  let stepFn : (ℕ → E) → ℕ → VBAKFState 2 2 → VBAKFState 2 2 := fun ω k prev ↦
    let P_pred := 1 * prev.cov * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ + rwmProcessCov 2 1
    let m_pred := (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ prev.mean
    let K := kalmanFilterGain (1 : Matrix (Fin 2) (Fin 2) ℝ) prev.Sigma P_pred
    ⟨prev.nu + 1,
      m_pred + K *ᵥ ((ω (k + 1)).ofLp - (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ m_pred),
      kalmanMeasUpdateCov (1 : Matrix (Fin 2) (Fin 2) ℝ) prev.Sigma P_pred, prev.Sigma⟩
  let st : ℕ → (ℕ → E) → VBAKFState 2 2 := fun k ω ↦ Nat.rec st₀ (stepFn ω) k
  have hSig_const : ∀ ω k, (st k ω).Sigma = Sigma₀ := fun ω k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  let lam : ℕ → (ℕ → E) → ℝ := fun k _ ↦ lamDet k
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → E)) := Filtration.piLE
  let X : ℕ → (ℕ → E) → E := fun k ω ↦ ω k
  have hX_meas : ∀ k, Measurable[ℱ k] (X k) := fun k ↦ by
    dsimp only [ℱ, X]
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact (measurable_pi_apply (⟨k, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic k)).comp
      (comap_measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ E) k))
  have hlam_meas : ∀ k, Measurable[ℱ k] (lam k) := fun _ ↦ measurable_const
  have hSigma_meas : ∀ k, Measurable[ℱ k] (fun ω ↦ (st k ω).Sigma) := fun k ↦ by
    have heq : (fun ω : ℕ → E ↦ (st k ω).Sigma) = fun _ ↦ Sigma₀ :=
      funext fun ω ↦ hSig_const ω k
    rw [heq]
    exact measurable_const
  have hlam_mem : ∀ ω k, lam k ω ∈ Set.Icc deltaLambda deltaLambda⁻¹ := fun _ k ↦ hlamDet_mem k
  have hlam_step : ∀ k ω, lam (k + 1) ω = lam k ω ∨
      ∃ alphaBar ∈ Set.Icc (0 : ℝ) 1, ∃ alphaK ∈ Set.Icc (0 : ℝ) 1,
        lam (k + 1) ω = vbamScaleUpdate deltaLambda alphaBar (gamma k) alphaK (lam k ω) :=
    fun k _ ↦ Or.inr ⟨1 / 4, by norm_num, 1 / 2, by norm_num, rfl⟩
  have hnu_init : ∀ ω, (st 0 ω).nu = 4 := fun _ ↦ rfl
  have hseq : ∀ ω, IsVBAMFixedPointSequence mu₁ mu₂
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ ↦ rwmProcessCov 2 1)
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun k ↦ (X k ω).ofLp) (fun k ↦ st k ω) := fun ω ↦ by
    rw [isVBAMFixedPointSequence_iff]
    refine ⟨hSig0_feas, hP0_pd, by dsimp only [st, st₀]; norm_num, fun k ↦ ⟨rfl, ?_, ?_⟩⟩
    · rw [hSig_const ω (k + 1)]
      exact hSig0_feas
    · rw [isVBAMFixedPointUpdate_iff]
      exact Or.inr ⟨rfl, rfl, rfl⟩
  have hdelta_pos : 0 < deltaLambda := by dsimp only [deltaLambda]; norm_num
  have hmu₁_pos : 0 < mu₁ := by dsimp only [mu₁]; norm_num
  let K : Kernel (FeasibleVBAMParam 2 deltaLambda mu₁ mu₂ × E) E :=
    vbamParamKernel (mu₂ := mu₂) piHat hpi_meas hdelta_pos hmu₁_pos
  have : IsMarkovKernel K :=
    isMarkovKernel_vbamParamKernel piHat hpi_meas hdelta_pos hmu₁_pos
  let θ : ℕ → FeasibleVBAMParam 2 deltaLambda mu₁ mu₂ := fun k ↦
    ⟨(lamDet k, Sigma₀), hlamDet_mem k, hSig0_feas⟩
  let κ : (k : ℕ) → Kernel (Π _i : Finset.Iic k, E) E := fun k ↦
    K.comap (fun u ↦ (θ k, u ⟨k, Finset.mem_Iic.2 le_rfl⟩))
      (measurable_const.prodMk (measurable_pi_apply _))
  have : ∀ k, IsMarkovKernel (κ k) := fun _ ↦ Kernel.IsMarkovKernel.comap _ _
  let P : Measure (ℕ → E) := Kernel.traj κ 0 (fun _ ↦ (0 : E))
  have hX0 : ∀ᵐ ω ∂P, 0 < piHat (X 0 ω) := by
    have hmap0 : P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ E) 0) =
        Measure.dirac (fun _ : Finset.Iic 0 ↦ (0 : E)) := by
      have h := Kernel.traj_map_frestrictLe_of_le (X := fun _ : ℕ ↦ E) (κ := κ) (le_refl 0)
      have h' := congrArg (fun M : Kernel _ _ ↦ M (fun _ : Finset.Iic 0 ↦ (0 : E))) h
      rw [Kernel.map_apply _ (Preorder.measurable_frestrictLe 0),
        Kernel.deterministic_apply] at h'
      exact h'
    rw [ae_iff]
    let T : Set (Π _i : Finset.Iic 0, E) :=
      {u | ¬ 0 < piHat (u ⟨0, Finset.mem_Iic.2 le_rfl⟩)}
    have hT : MeasurableSet T :=
      (measurableSet_lt measurable_const (hpi_meas.comp (measurable_pi_apply _))).compl
    have hpre : {ω : ℕ → E | ¬ 0 < piHat (X 0 ω)} = Preorder.frestrictLe 0 ⁻¹' T := rfl
    rw [hpre, ← Measure.map_apply (Preorder.measurable_frestrictLe 0) hT, hmap0,
      Measure.dirac_apply' _ hT]
    have hmem : (fun _ : Finset.Iic 0 ↦ (0 : E)) ∉ T := by
      simp only [T, Set.mem_ofPred_eq, not_not, piHat,
        Set.indicator_of_mem (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1)),
        Pi.one_apply]
      norm_num
    simp [Set.indicator_of_notMem hmem]
  have hstep : ∀ k ⦃A_set : Set E⦄, MeasurableSet A_set →
      P[A_set.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
        fun ω ↦ (vbamKernel piHat (lam k ω) (st k ω).Sigma (X k ω)).real A_set := by
    classical
    intro k A_set hA
    have hint : Integrable (A_set.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1)) P := by
      refine Integrable.of_bound
        ((measurable_const.indicator hA).comp (measurable_pi_apply (k + 1))).aestronglyMeasurable
        1 (ae_of_all P fun ω ↦ ?_)
      rw [Function.comp_apply, Set.indicator_apply]
      split_ifs <;> norm_num
    refine (Kernel.condExp_traj (Nat.zero_le k) hint).trans (ae_of_all P fun ω ↦ ?_)
    change ∫ y : ℕ → E, A_set.indicator (fun _ ↦ (1 : ℝ)) (y (k + 1))
        ∂(Kernel.traj κ k (Preorder.frestrictLe k ω)) =
      (vbamKernel piHat (lam k ω) (st k ω).Sigma (X k ω)).real A_set
    rw [← integral_map (measurable_pi_apply (k + 1)).aemeasurable
        (measurable_const.indicator hA).aestronglyMeasurable,
      ← Kernel.map_apply _ (measurable_pi_apply (k + 1)), Kernel.map_traj_succ_self,
      integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
      hSig_const ω k]
    dsimp only [κ]
    rw [Kernel.comap_apply]
    dsimp only [K, θ, lam, X]
    rw [vbamParamKernel_apply]
    rfl
  let f : E → ℝ := fun x ↦ min 1 (max (-1) (x 0))
  have hf_meas : Measurable f :=
    measurable_const.min (measurable_const.max (PiLp.continuous_apply 2 _ (0 : Fin 2)).measurable)
  have hf_bdd : ∀ x : E, |f x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hf_ne : ∃ x₁ x₂ : E, f x₁ ≠ f x₂ :=
    ⟨0, WithLp.toLp 2 ![1, 0], by norm_num [f]⟩
  have hSig_aniso : (st 0 (fun _ ↦ 0)).Sigma 0 0 ≠ (st 0 (fun _ ↦ 0)).Sigma 1 1 := by
    norm_num [st, st₀, Sigma₀]
  have hslln := th_slln_rwm hpi_meas (M_pi := 1) (R := 1) (deltaLambda := deltaLambda)
    (mu₁ := mu₁) (mu₂ := mu₂) (nu₀ := 4) (sigmaQ := 1)
    zero_lt_one hdelta_pos (by dsimp only [deltaLambda]; norm_num) hmu₁_pos
    (by dsimp only [mu₁, mu₂]; norm_num) (by norm_num) one_ne_zero
    hpi_nonneg hpi_le hpi_int_pos hR_supp
    hX_meas hlam_meas hSigma_meas hlam_mem hlam_step hnu_init hX0 hstep hseq
    hgamma_nn hgamma_sum hf_meas hf_bdd
  exact ⟨piHat, 1, 1, deltaLambda, mu₁, mu₂, 4, 1, ℱ, P, X, lam, st, gamma, f, 1,
    hpi_meas, zero_lt_one, hdelta_pos, by dsimp only [deltaLambda]; norm_num,
    hmu₁_pos, by dsimp only [mu₁, mu₂]; norm_num, by norm_num, one_ne_zero,
    hpi_nonneg, hpi_le, hpi_int_pos, hR_supp, inferInstance,
    hX_meas, hlam_meas, hSigma_meas, hlam_mem, hlam_step, hnu_init, hX0, hstep, hseq,
    hgamma_nn, hgamma_sum, hf_meas, hf_bdd, hlamDet_ne, hSig_aniso, hf_ne, hslln⟩

end Papers.arxiv_1308_5875
