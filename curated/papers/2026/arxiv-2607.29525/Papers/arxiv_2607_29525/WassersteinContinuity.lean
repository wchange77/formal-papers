module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Jalal Fadili, Jin Guo, Roy Y.
   He, "Physics Matters in PnP: Recovery Guarantees with the MMSE and NN Denoisers",
   arXiv:2607.29525, https://arxiv.org/abs/2607.29525. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29525.Defs
public import Papers.arxiv_2607_29525.WassersteinRecurrence
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2607_29525.MMSEProperties
import Papers.arxiv_2607_29525.PriorStability
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Continuity, Integrability, and Initial-Error Bounds for Conditional PnP Laws

This module proves continuity and `μ^{⊗ N}`-integrability of the sample-dependent Wasserstein-2
discrepancy `xs ↦ W_2(pnpLaw ... xs k, μ)` together with the Cauchy–Schwarz/Jensen bound for random
empirical initialization `X_0 ~ μ^N` (`integral_sqrt_empM_prod_le`), supporting Theorem 3.6 and
Proposition 3.9 in `WassersteinTheorem.lean`.
-/

public section

namespace Papers.arxiv_2607_29525

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal NNReal MatrixOrder

noncomputable section

section ContinuityAndIntegrability

private abbrev empM {n N : ℕ} [NeZero N] (xs : Fin N → EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))

private lemma continuous_pnpIterate_empM {n r m N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin m))
    {u : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)} (hu : Continuous u)
    (k : ℕ) :
    Continuous fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      pnpIterate (mmseDenoiser P S_tilde (empM xs)) A B γ y (u xs) k := by
  induction k with
  | zero => simpa only [pnpIterate_def, Function.iterate_zero, id_eq] using hu
  | succ k ih =>
    have hfun : (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
        pnpIterate (mmseDenoiser P S_tilde (empM xs)) A B γ y (u xs) (k + 1)) =
        fun xs ↦ mmseDenoiser P S_tilde (empM xs)
          (pnpIterate (mmseDenoiser P S_tilde (empM xs)) A B γ y (u xs) k +
            γ • B.toEuclideanLin (y - A.toEuclideanLin
              (pnpIterate (mmseDenoiser P S_tilde (empM xs)) A B γ y (u xs) k))) := by
      funext xs
      rw [pnpIterate_def, Function.iterate_succ_apply', ← pnpIterate_def, pnpStep_apply]
    rw [hfun]
    have hA : Continuous A.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    have hB : Continuous B.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    have harg : Continuous fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
        pnpIterate (mmseDenoiser P S_tilde (empM xs)) A B γ y (u xs) k +
          γ • B.toEuclideanLin (y - A.toEuclideanLin
            (pnpIterate (mmseDenoiser P S_tilde (empM xs)) A B γ y (u xs) k)) :=
      ih.add ((hB.comp (continuous_const.sub (hA.comp ih))).const_smul γ)
    exact (continuous_mmseDenoiser_empM_uncurry P S_tilde).comp (continuous_id.prodMk harg)

private lemma continuous_mmseDenoiser_empM {n r N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
    (xs : Fin N → EuclideanSpace ℝ (Fin n)) :
    Continuous (mmseDenoiser P S_tilde (empM xs)) :=
  (continuous_mmseDenoiser_empM_uncurry P S_tilde).comp (continuous_const.prodMk continuous_id)

private lemma continuous_pnpIterate_triple {n m : ℕ}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hD : Continuous D)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) (k : ℕ) :
    Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦
      pnpIterate D A B γ (A.toEuclideanLin q.2.1 + q.2.2) q.1 k := by
  induction k with
  | zero => simpa only [pnpIterate_def, Function.iterate_zero, id_eq] using continuous_fst
  | succ k ih =>
    have hA : Continuous A.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    have hB : Continuous B.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    have hstep : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin m) ↦
          pnpIterate D A B γ (A.toEuclideanLin q.2.1 + q.2.2) q.1 (k + 1)) =
        fun q ↦ D (pnpIterate D A B γ (A.toEuclideanLin q.2.1 + q.2.2) q.1 k +
          γ • B.toEuclideanLin ((A.toEuclideanLin q.2.1 + q.2.2) -
            A.toEuclideanLin (pnpIterate D A B γ (A.toEuclideanLin q.2.1 + q.2.2) q.1 k))) := by
      funext q
      rw [pnpIterate_def, Function.iterate_succ_apply', ← pnpIterate_def, pnpStep_apply]
    rw [hstep]
    have hy : Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦ A.toEuclideanLin q.2.1 + q.2.2 :=
      (hA.comp (continuous_fst.comp continuous_snd)).add (continuous_snd.comp continuous_snd)
    exact hD.comp (ih.add ((hB.comp (hy.sub (hA.comp ih))).const_smul γ))

private lemma supportsInCompact_pnpLaw_succ {n r m N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν₀ μ : Measure (EuclideanSpace ℝ (Fin n))) {R : ℝ} (hR : 0 < R)
    {xs : Fin N → EuclideanSpace ℝ (Fin n)} (hxs : ∀ j, ‖xs j‖ ≤ R) (k : ℕ) :
    SupportsInCompact (Metric.closedBall 0 R) R (pnpLaw P S_tilde A B S_E γ ν₀ μ xs (k + 1)) := by
  have hxsB := supportsInCompact_closedBall_empM hR hxs
  have hmeas : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦
      pnpIterate (mmseDenoiser P S_tilde (empM xs)) A B γ
        (A.toEuclideanLin q.2.1 + q.2.2) q.1 (k + 1) :=
    (continuous_pnpIterate_triple
      (continuous_mmseDenoiser_empM P S_tilde xs) A B γ (k + 1)).measurable
  refine (supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 R, hR,
    fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx, ?_⟩
  rw [pnpLaw_def, Measure.map_apply hmeas (isCompact_closedBall 0 R).isClosed.measurableSet.compl]
  have hempty : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦
        pnpIterate (mmseDenoiser P S_tilde (empM xs)) A B γ
          (A.toEuclideanLin q.2.1 + q.2.2) q.1 (k + 1)) ⁻¹'
      (Metric.closedBall 0 R)ᶜ = ∅ := by
    ext q
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_not]
    rw [pnpIterate_def, Function.iterate_succ_apply', pnpStep_apply]
    exact norm_mmseDenoiser_le P hS hxsB _
  rw [hempty, measure_empty]

private lemma isProbabilityMeasure_pnpLaw {n r m N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν₀ μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ] (xs : Fin N → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    IsProbabilityMeasure (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) := by
  have hmeas : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦
      pnpIterate (mmseDenoiser P S_tilde (empM xs)) A B γ
        (A.toEuclideanLin q.2.1 + q.2.2) q.1 k :=
    (continuous_pnpIterate_triple (continuous_mmseDenoiser_empM P S_tilde xs) A B γ k).measurable
  rw [pnpLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

private def pnpCoupledVal {n r m N : ℕ} [NeZero N] {Ω₀ : Type*}
    (P : Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (initMap : (Fin N → EuclideanSpace ℝ (Fin n)) → Ω₀ → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (xs : Fin N → EuclideanSpace ℝ (Fin n))
    (q : Ω₀ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  pnpIterate (mmseDenoiser P S_tilde (empM xs)) A B γ
    (A.toEuclideanLin q.2.1 + q.2.2) (initMap xs q.1) (k + 1)

private lemma measurable_pnpCoupledVal {n r m N : ℕ} [NeZero N] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (initMap : (Fin N → EuclideanSpace ℝ (Fin n)) → Ω₀ → EuclideanSpace ℝ (Fin n))
    (hinit_meas : ∀ xs, Measurable (initMap xs)) (k : ℕ)
    (xs : Fin N → EuclideanSpace ℝ (Fin n)) :
    Measurable (pnpCoupledVal P S_tilde A B γ initMap k xs) := by
  unfold pnpCoupledVal
  have hc := continuous_pnpIterate_triple (continuous_mmseDenoiser_empM P S_tilde xs) A B γ (k + 1)
  have hm : Measurable fun q : Ω₀ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      (initMap xs q.1, q.2) := ((hinit_meas xs).comp measurable_fst).prodMk measurable_snd
  simpa only [Function.comp_def] using hc.measurable.comp hm

private lemma map_pnpCoupledVal {n r m N : ℕ} [NeZero N] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀)
    (P : Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (init : (Fin N → EuclideanSpace ℝ (Fin n)) → Measure (EuclideanSpace ℝ (Fin n)))
    (initMap : (Fin N → EuclideanSpace ℝ (Fin n)) → Ω₀ → EuclideanSpace ℝ (Fin n))
    (hinit_meas : ∀ xs, Measurable (initMap xs))
    (hinit_law : ∀ xs, P₀.map (initMap xs) = init xs)
    (hcontD : ∀ xs : Fin N → EuclideanSpace ℝ (Fin n),
      Continuous (mmseDenoiser P S_tilde (empM xs)))
    (k : ℕ) (xs : Fin N → EuclideanSpace ℝ (Fin n)) :
    (P₀.prod (μ.prod (ProbabilityTheory.multivariateGaussian 0 S_E))).map
        (pnpCoupledVal P S_tilde A B γ initMap k xs) =
      pnpLaw P S_tilde A B S_E γ (init xs) μ xs (k + 1) := by
  let P_tail : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    μ.prod (ProbabilityTheory.multivariateGaussian 0 S_E)
  have hmp : (P₀.prod P_tail).map (Prod.map (initMap xs) id) = (init xs).prod P_tail := by
    calc (P₀.prod P_tail).map (Prod.map (initMap xs) id)
        = (P₀.map (initMap xs)).prod (P_tail.map id) :=
          (Measure.map_prod_map P₀ P_tail (hinit_meas xs) measurable_id).symm
      _ = (init xs).prod P_tail := by rw [hinit_law xs, Measure.map_id]
  have hm_trip : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦
      pnpIterate (mmseDenoiser P S_tilde (empM xs)) A B γ
        (A.toEuclideanLin q.2.1 + q.2.2) q.1 (k + 1) :=
    (continuous_pnpIterate_triple (hcontD xs) A B γ (k + 1)).measurable
  rw [pnpLaw_def, ← hmp, Measure.map_map hm_trip ((hinit_meas xs).prodMap measurable_id)]
  rfl

private lemma wassersteinEDist_pnpLaw_succ_ne_top {n r m N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {ν₀ μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (xs : Fin N → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs (k + 1)) μ ≠ ⊤ := by
  obtain ⟨_, hMpos, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have := isProbabilityMeasure_pnpLaw P S_tilde A B S_E γ ν₀ μ xs (k + 1)
  set R := max M (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖xs j‖) + 1)
  have hR : 0 < R := lt_of_lt_of_le hMpos (le_max_left _ _)
  have hX_R : SupportsInCompact (Metric.closedBall 0 R) R μ :=
    (supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 R, hR,
      fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
      measure_mono_null (Set.compl_subset_compl.mpr fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (hXbound x hx) (le_max_left _ _)) hμX⟩
  have hlaw_R := supportsInCompact_pnpLaw_succ P hS A B S_E γ ν₀ μ hR
    (fun j ↦ le_trans (by linarith [Finset.le_sup' (f := fun i ↦ ‖xs i‖) (Finset.mem_univ j)])
      (le_max_right M _)) k
  exact wassersteinEDist_ne_top_of_supportsInCompact hlaw_R hX_R 2

private lemma abs_sub_wassersteinEDist_pnpLaw_succ_le {n r m N : ℕ} [NeZero N] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (P : Matrix (Fin n) (Fin r) ℝ) {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ)
    (init : (Fin N → EuclideanSpace ℝ (Fin n)) → Measure (EuclideanSpace ℝ (Fin n)))
    (hinit_prob : ∀ xs, IsProbabilityMeasure (init xs))
    (initMap : (Fin N → EuclideanSpace ℝ (Fin n)) → Ω₀ → EuclideanSpace ℝ (Fin n))
    (hinit_meas : ∀ xs, Measurable (initMap xs))
    (hinit_law : ∀ xs, P₀.map (initMap xs) = init xs) (k : ℕ)
    {R : ℝ} (xs₀ ys : Fin N → EuclideanSpace ℝ (Fin n))
    (hbd₀ : ∀ q, ‖pnpCoupledVal P S_tilde A B γ initMap k xs₀ q‖ ≤ R)
    (hbd₁ : ∀ q, ‖pnpCoupledVal P S_tilde A B γ initMap k ys q‖ ≤ R) :
    |(TauCeti.wassersteinEDist 2
        (pnpLaw P S_tilde A B S_E γ (init ys) μ ys (k + 1)) μ).toReal -
      (TauCeti.wassersteinEDist 2
        (pnpLaw P S_tilde A B S_E γ (init xs₀) μ xs₀ (k + 1)) μ).toReal| ≤
      Real.sqrt (∫ q, ‖pnpCoupledVal P S_tilde A B γ initMap k xs₀ q -
          pnpCoupledVal P S_tilde A B γ initMap k ys q‖ ^ 2
        ∂(P₀.prod (μ.prod (ProbabilityTheory.multivariateGaussian 0 S_E)))) := by
  let P_tot := P₀.prod (μ.prod (ProbabilityTheory.multivariateGaussian 0 S_E))
  let f₀ := pnpCoupledVal P S_tilde A B γ initMap k xs₀
  let f₁ := pnpCoupledVal P S_tilde A B γ initMap k ys
  let νₓ := pnpLaw P S_tilde A B S_E γ (init xs₀) μ xs₀ (k + 1)
  let νᵧ := pnpLaw P S_tilde A B S_E γ (init ys) μ ys (k + 1)
  have hd : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      edist z.1 z.2 := continuous_edist.measurable
  have hf₀_meas : Measurable f₀ := measurable_pnpCoupledVal P S_tilde A B γ initMap hinit_meas k xs₀
  have hf₁_meas : Measurable f₁ := measurable_pnpCoupledVal P S_tilde A B γ initMap hinit_meas k ys
  have hf₀_map : P_tot.map f₀ = νₓ :=
    map_pnpCoupledVal P₀ P S_tilde A B S_E γ μ init initMap hinit_meas hinit_law
      (continuous_mmseDenoiser_empM P S_tilde) k xs₀
  have hf₁_map : P_tot.map f₁ = νᵧ :=
    map_pnpCoupledVal P₀ P S_tilde A B S_E γ μ init initMap hinit_meas hinit_law
      (continuous_mmseDenoiser_empM P S_tilde) k ys
  have : IsProbabilityMeasure (init xs₀) := hinit_prob xs₀
  have : IsProbabilityMeasure (init ys) := hinit_prob ys
  have : IsProbabilityMeasure νₓ :=
    isProbabilityMeasure_pnpLaw P S_tilde A B S_E γ (init xs₀) μ xs₀ (k + 1)
  have : IsProbabilityMeasure νᵧ :=
    isProbabilityMeasure_pnpLaw P S_tilde A B S_E γ (init ys) μ ys (k + 1)
  have hne₀ : TauCeti.wassersteinEDist 2 νₓ μ ≠ ⊤ :=
    wassersteinEDist_pnpLaw_succ_ne_top P hS A B S_E γ hX xs₀ k
  have hne₁ : TauCeti.wassersteinEDist 2 νᵧ μ ≠ ⊤ :=
    wassersteinEDist_pnpLaw_succ_ne_top P hS A B S_E γ hX ys k
  have hcoup : TauCeti.IsCoupling (P_tot.map fun q ↦ (f₀ q, f₁ q)) νₓ νᵧ :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hf₀_meas.aemeasurable
      hf₁_meas.aemeasurable hf₀_map hf₁_map
  have hmem : MemLp (fun q ↦ f₀ q - f₁ q) 2 P_tot :=
    (memLp_const (2 * R)).mono' (hf₀_meas.sub hf₁_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦
        le_trans (norm_sub_le _ _) (by linarith [hbd₀ q, hbd₁ q]))
  have hpair_enn : TauCeti.wassersteinEDist 2 νₓ νᵧ ≤
      ENNReal.ofReal (Real.sqrt (∫ q, ‖f₀ q - f₁ q‖ ^ 2 ∂P_tot)) := by
    calc TauCeti.wassersteinEDist 2 νₓ νᵧ
        ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            edist z.1 z.2) 2 (P_tot.map fun q ↦ (f₀ q, f₁ q)) :=
          TauCeti.wassersteinEDist_le hcoup 2
      _ = eLpNorm (fun q ↦ edist (f₀ q) (f₁ q)) 2 P_tot := by
          rw [eLpNorm_map_measure continuous_edist.aestronglyMeasurable
            (hf₀_meas.prodMk hf₁_meas).aemeasurable]; rfl
      _ = eLpNorm (fun q ↦ f₀ q - f₁ q) 2 P_tot :=
          eLpNorm_edist_eq_eLpNorm_sub (by norm_num) (by norm_num)
            (hd.comp (hf₀_meas.prodMk hf₁_meas)).aestronglyMeasurable
            (hf₀_meas.sub hf₁_meas).aestronglyMeasurable
      _ = ENNReal.ofReal (Real.sqrt (∫ q, ‖f₀ q - f₁ q‖ ^ 2 ∂P_tot)) :=
          eLpNorm_two_eq_ofReal_sqrt_integral_sq hmem
  have hpair_ne : TauCeti.wassersteinEDist 2 νₓ νᵧ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpair_enn
  have hpair_le : (TauCeti.wassersteinEDist 2 νₓ νᵧ).toReal ≤
      Real.sqrt (∫ q, ‖f₀ q - f₁ q‖ ^ 2 ∂P_tot) := by
    simpa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hpair_enn
  refine le_trans (abs_sub_le_iff.mpr ⟨?_, ?_⟩) hpair_le
  · have htri := TauCeti.wassersteinEDist_triangle hd (by norm_num : (1 : ℝ≥0∞) ≤ 2) νᵧ νₓ μ
    rw [TauCeti.wassersteinEDist_comm hd 2 νᵧ νₓ] at htri
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpair_ne, hne₀⟩) htri
    rw [ENNReal.toReal_add hpair_ne hne₀] at hr; linarith
  · have htri := TauCeti.wassersteinEDist_triangle hd (by norm_num : (1 : ℝ≥0∞) ≤ 2) νₓ νᵧ μ
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpair_ne, hne₁⟩) htri
    rw [ENNReal.toReal_add hpair_ne hne₁] at hr; linarith

private lemma continuous_wassersteinEDist_pnpLaw_succ_aux {n r m N : ℕ} [NeZero N]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (P : Matrix (Fin n) (Fin r) ℝ) {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ)
    (init : (Fin N → EuclideanSpace ℝ (Fin n)) → Measure (EuclideanSpace ℝ (Fin n)))
    (hinit_prob : ∀ xs, IsProbabilityMeasure (init xs))
    (initMap : (Fin N → EuclideanSpace ℝ (Fin n)) → Ω₀ → EuclideanSpace ℝ (Fin n))
    (hinit_meas : ∀ xs, Measurable (initMap xs))
    (hinit_cont : ∀ ω₀, Continuous fun xs ↦ initMap xs ω₀)
    (hinit_law : ∀ xs, P₀.map (initMap xs) = init xs) (k : ℕ) :
    Continuous fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist 2
        (pnpLaw P S_tilde A B S_E γ (init xs) μ xs (k + 1)) μ).toReal := by
  let P_tot := P₀.prod (μ.prod (ProbabilityTheory.multivariateGaussian 0 S_E))
  let g := pnpCoupledVal P S_tilde A B γ initMap k
  have hg_meas : ∀ xs, Measurable (g xs) :=
    measurable_pnpCoupledVal P S_tilde A B γ initMap hinit_meas k
  rw [continuous_iff_continuousAt]; intro xs₀; rw [Metric.continuousAt_iff]; intro ε hε
  set R := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖xs₀ i‖) + 1
  have hR : 0 < R := by
    have j₀ : Fin N := Classical.arbitrary (Fin N)
    linarith [norm_nonneg (xs₀ j₀), Finset.le_sup' (f := fun i ↦ ‖xs₀ i‖) (Finset.mem_univ j₀)]
  have hball_bd : ∀ ys ∈ Metric.ball xs₀ 1, ∀ j : Fin N, ‖ys j‖ ≤ R := fun ys hys j ↦ by
    have hj : dist (ys j) (xs₀ j) < 1 := lt_of_le_of_lt (dist_le_pi_dist ys xs₀ j) hys
    rw [dist_eq_norm] at hj
    linarith [norm_sub_norm_le (ys j) (xs₀ j),
      Finset.le_sup' (f := fun i ↦ ‖xs₀ i‖) (Finset.mem_univ j)]
  have hg_bd : ∀ ys ∈ Metric.ball xs₀ 1, ∀ q, ‖g ys q‖ ≤ R := fun ys hys q ↦ by
    have hysB := supportsInCompact_closedBall_empM hR (hball_bd ys hys)
    dsimp only [g, pnpCoupledVal]; rw [pnpIterate_def, Function.iterate_succ_apply', pnpStep_apply]
    exact norm_mmseDenoiser_le P hS hysB _
  have hF_meas : ∀ᶠ ys in nhds xs₀, AEStronglyMeasurable
      (fun q ↦ ‖g xs₀ q - g ys q‖ ^ 2) P_tot :=
    Filter.Eventually.of_forall fun ys ↦
      ((((hg_meas xs₀).sub (hg_meas ys)).norm).pow_const 2).aestronglyMeasurable
  have hF_bound : ∀ᶠ ys in nhds xs₀, ∀ᵐ q ∂P_tot, ‖‖g xs₀ q - g ys q‖ ^ 2‖ ≤ (2 * R) ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds xs₀ one_pos] with ys hys
    refine Filter.Eventually.of_forall fun q ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      linarith [norm_sub_le (g xs₀ q) (g ys q),
        hg_bd xs₀ (Metric.mem_ball_self one_pos) q, hg_bd ys hys q]) 2
  have hF_lim : ∀ᵐ q ∂P_tot, Filter.Tendsto (fun ys ↦ ‖g xs₀ q - g ys q‖ ^ 2)
      (nhds xs₀) (nhds 0) :=
    Filter.Eventually.of_forall fun q ↦ by
      have hcont_g : Continuous fun ys ↦ g ys q :=
        continuous_pnpIterate_empM P S_tilde A B γ (A.toEuclideanLin q.2.1 + q.2.2)
          (hinit_cont q.1) (k + 1)
      have hc : Continuous fun ys ↦ ‖g xs₀ q - g ys q‖ ^ 2 :=
        ((continuous_const (y := g xs₀ q)).sub hcont_g).norm.pow 2
      simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        using hc.tendsto xs₀
  have h_tend : Filter.Tendsto (fun ys ↦ Real.sqrt (∫ q, ‖g xs₀ q - g ys q‖ ^ 2 ∂P_tot))
      (nhds xs₀) (nhds 0) := by
    have hdom : Filter.Tendsto (fun ys ↦ ∫ q, ‖g xs₀ q - g ys q‖ ^ 2 ∂P_tot)
        (nhds xs₀) (nhds (∫ _q, (0 : ℝ) ∂P_tot)) :=
      tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * R) ^ 2)
        hF_meas hF_bound (integrable_const _) hF_lim
    rw [integral_zero] at hdom
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hdom
    simpa only [Function.comp_def, Real.sqrt_zero] using hcomp
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.tendsto_nhds_nhds.mp h_tend ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun ys hys ↦ ?_⟩
  have hys_ball : ys ∈ Metric.ball xs₀ 1 := lt_of_lt_of_le hys (min_le_right _ _)
  have hlt := hball (lt_of_lt_of_le hys (min_le_left _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hlt
  have hdist_le := abs_sub_wassersteinEDist_pnpLaw_succ_le P₀ P hS A B S_E γ hX init
    hinit_prob initMap hinit_meas hinit_law k xs₀ ys
    (hg_bd xs₀ (Metric.mem_ball_self one_pos)) (hg_bd ys hys_ball)
  rw [Real.dist_eq]; exact lt_of_le_of_lt hdist_le hlt

private lemma wassersteinEDist_empM_le_edist {n N : ℕ} [NeZero N] (p : ℝ≥0∞)
    (xs ys : Fin N → EuclideanSpace ℝ (Fin n)) :
    TauCeti.wassersteinEDist p (empM xs) (empM ys) ≤ edist xs ys := by
  set uN : Measure (Fin N) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin N))
  have : IsProbabilityMeasure uN :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hπ : TauCeti.IsCoupling (uN.map fun j ↦ (xs j, ys j)) (empM xs) (empM ys) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable
      (measurable_of_finite xs).aemeasurable (measurable_of_finite ys).aemeasurable
      (TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn xs).symm
      (TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn ys).symm
  calc TauCeti.wassersteinEDist p (empM xs) (empM ys)
      ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          edist z.1 z.2) p (uN.map fun j ↦ (xs j, ys j)) := TauCeti.wassersteinEDist_le hπ p
    _ = eLpNorm (fun j : Fin N ↦ edist (xs j) (ys j)) p uN := by
        rw [eLpNorm_map_measure continuous_edist.aestronglyMeasurable
          (measurable_of_finite _).aemeasurable]; rfl
    _ ≤ edist xs ys :=
        eLpNorm_ennreal_le_const_of_ae_le (measurable_of_finite _).aestronglyMeasurable
          (Filter.Eventually.of_forall fun j ↦ edist_le_pi_edist xs ys j)

private lemma continuous_wassersteinEDist_empM_two {n N : ℕ} [NeZero N]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) :
    Continuous fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist 2 (empM xs) μ).toReal := by
  obtain ⟨_, hMpos, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have hd : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      edist z.1 z.2 := continuous_edist.measurable
  have hne_emp : ∀ xs : Fin N → EuclideanSpace ℝ (Fin n),
      TauCeti.wassersteinEDist 2 (empM xs) μ ≠ ⊤ := fun xs ↦ by
    obtain ⟨R₀, _, hxsB₀⟩ := exists_ball_supportsInCompact_empM xs
    set R := max M R₀; have hR : 0 < R := lt_of_lt_of_le hMpos (le_max_left M R₀)
    exact wassersteinEDist_ne_top_of_supportsInCompact
      ((supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 R, hR,
        fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
        measure_mono_null (Set.compl_subset_compl.mpr
          (Metric.closedBall_subset_closedBall (le_max_right M R₀)))
          ((supportsInCompact_iff _ _ _).mp hxsB₀).2.2.2⟩)
      ((supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 R, hR,
        fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
        measure_mono_null (Set.compl_subset_compl.mpr fun x hx ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact le_trans (hXbound x hx) (le_max_left M R₀)) hμX⟩) 2
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun xs ys ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have hstep : ∀ a b : Fin N → EuclideanSpace ℝ (Fin n),
      (TauCeti.wassersteinEDist 2 (empM a) μ).toReal -
        (TauCeti.wassersteinEDist 2 (empM b) μ).toReal ≤ dist a b := fun a b ↦ by
    have hab := wassersteinEDist_empM_le_edist (p := 2) a b
    rw [edist_dist] at hab
    have hle : TauCeti.wassersteinEDist 2 (empM a) μ ≤
        TauCeti.wassersteinEDist 2 (empM b) μ + ENNReal.ofReal (dist a b) := by
      calc TauCeti.wassersteinEDist 2 (empM a) μ
          ≤ TauCeti.wassersteinEDist 2 (empM a) (empM b) +
              TauCeti.wassersteinEDist 2 (empM b) μ :=
            TauCeti.wassersteinEDist_triangle hd (by norm_num : (1 : ℝ≥0∞) ≤ 2)
              (empM a) (empM b) μ
        _ = TauCeti.wassersteinEDist 2 (empM b) μ +
              TauCeti.wassersteinEDist 2 (empM a) (empM b) := add_comm _ _
        _ ≤ TauCeti.wassersteinEDist 2 (empM b) μ + ENNReal.ofReal (dist a b) := by gcongr
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hne_emp b, ENNReal.ofReal_ne_top⟩) hle
    rw [ENNReal.toReal_add (hne_emp b) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal dist_nonneg] at hreal; linarith
  exact ⟨hstep xs ys, by rw [dist_comm]; exact hstep ys xs⟩

/-- Continuity of `xs ↦ W_2(pnpLaw ... (empM xs) μ xs k, μ)` on `Fin N → ℝ^n`. -/
lemma continuous_wassersteinEDist_pnpLaw_empM {n r m N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (k : ℕ) :
    Continuous fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ
        (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
        μ xs k) μ).toReal := by
  cases k with
  | zero =>
    have h0 : ∀ xs : Fin N → EuclideanSpace ℝ (Fin n),
        pnpLaw P S_tilde A B S_E γ (empM xs) μ xs 0 = empM xs := fun xs ↦ by
      rw [pnpLaw_def]
      simp only [pnpIterate_def, Function.iterate_zero, id_eq]
      exact MeasureTheory.Measure.fst_prod
    simp_rw [h0]
    exact continuous_wassersteinEDist_empM_two hX
  | succ k =>
    set uN : Measure (Fin N) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin N))
    have : IsProbabilityMeasure uN :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    exact continuous_wassersteinEDist_pnpLaw_succ_aux uN P hS A B S_E γ hX
      (fun xs ↦ empM xs) (fun _ ↦ inferInstance) (fun xs j ↦ xs j)
      (fun xs ↦ measurable_of_finite xs) (fun j ↦ continuous_apply j)
      (fun xs ↦ (TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn xs).symm) k

/-- Continuity of `xs ↦ W_2(pnpLaw ... ν₀ μ xs k, μ)` for fixed `ν₀`. -/
lemma continuous_wassersteinEDist_pnpLaw_fixed {n r m N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {ν₀ μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (k : ℕ) :
    Continuous fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ).toReal := by
  cases k with
  | zero =>
    have h0 : ∀ xs : Fin N → EuclideanSpace ℝ (Fin n),
        pnpLaw P S_tilde A B S_E γ ν₀ μ xs 0 = ν₀ := fun xs ↦ by
      rw [pnpLaw_def]
      simp only [pnpIterate_def, Function.iterate_zero, id_eq]
      exact MeasureTheory.Measure.fst_prod
    simp_rw [h0]
    exact continuous_const
  | succ k =>
    exact continuous_wassersteinEDist_pnpLaw_succ_aux ν₀ P hS A B S_E γ hX
      (fun _ ↦ ν₀) (fun _ ↦ inferInstance) (fun _ x₀ ↦ x₀)
      (fun _ ↦ measurable_id) (fun _ ↦ continuous_const)
      (fun _ ↦ Measure.map_id) k

private lemma supportsInCompact_closedBall_of_convexHull_support {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ ν₀ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) (hν₀ : ν₀ (convexHull ℝ μ.support)ᶜ = 0) :
    SupportsInCompact (Metric.closedBall 0 M) M ν₀ := by
  obtain ⟨_, hMpos, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  refine (supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 M, hMpos,
    fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
    measure_mono_null (Set.compl_subset_compl.mpr fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_mem_convexHull_support hX hx) hν₀⟩

private lemma supportsInCompact_closedBall_of_supportsInCompact {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) : SupportsInCompact (Metric.closedBall 0 M) M μ := by
  obtain ⟨_, hMpos, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  exact (supportsInCompact_iff _ _ _).mpr ⟨isCompact_closedBall 0 M, hMpos,
    fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
    measure_mono_null (Set.compl_subset_compl.mpr fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hXbound x hx) hμX⟩

/-- Integrability of `xs ↦ W_2(pnpLaw ... (empM xs) μ xs k, μ)` under `μ^{⊗ N}`. -/
lemma integrable_wassersteinEDist_pnpLaw_empM {n r m N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (k : ℕ) :
    Integrable (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ
        (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin n)))
        μ xs k) μ).toReal) (Measure.pi fun _ : Fin N ↦ μ) := by
  obtain ⟨_, hMpos, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hX
  refine Integrable.mono' (integrable_const (2 * M))
    (continuous_wassersteinEDist_pnpLaw_empM P hS A B S_E γ hX k).aestronglyMeasurable ?_
  filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hball_M : SupportsInCompact (Metric.closedBall 0 M) M μ :=
    supportsInCompact_closedBall_of_supportsInCompact hX
  have hlaw_M : SupportsInCompact (Metric.closedBall 0 M) M
      (pnpLaw P S_tilde A B S_E γ (empM xs) μ xs k) := by
    cases k with
    | zero =>
      have h0 : pnpLaw P S_tilde A B S_E γ (empM xs) μ xs 0 = empM xs := by
        rw [pnpLaw_def]; simp only [pnpIterate_def, Function.iterate_zero, id_eq]
        exact MeasureTheory.Measure.fst_prod
      rw [h0]
      exact supportsInCompact_closedBall_of_supportsInCompact (supportsInCompact_empM hX hxs)
    | succ k =>
      exact supportsInCompact_pnpLaw_succ P hS A B S_E γ (empM xs) μ hMpos
        (fun j ↦ hXbound (xs j) (hX.support_subset (hxs j))) k
  have := isProbabilityMeasure_pnpLaw P S_tilde A B S_E γ (empM xs) μ xs k
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_le_two_mul_of_supportsInCompact hlaw_M hball_M 2)
  rwa [ENNReal.toReal_ofReal (by linarith)] at hle

/-- Integrability of `xs ↦ W_2(pnpLaw ... ν₀ μ xs k, μ)` under `μ^{⊗ N}` for fixed `ν₀`. -/
lemma integrable_wassersteinEDist_pnpLaw_fixed {n r m N : ℕ} [NeZero N]
    (P : Matrix (Fin n) (Fin r) ℝ) {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S_E : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {ν₀ μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (hν₀_supp : ν₀ (convexHull ℝ μ.support)ᶜ = 0) (k : ℕ) :
    Integrable (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist 2 (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) μ).toReal)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  obtain ⟨_, hMpos, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hX
  refine Integrable.mono' (integrable_const (2 * M))
    (continuous_wassersteinEDist_pnpLaw_fixed P hS A B S_E γ hX k).aestronglyMeasurable ?_
  filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hball_M : SupportsInCompact (Metric.closedBall 0 M) M μ :=
    supportsInCompact_closedBall_of_supportsInCompact hX
  have hlaw_M : SupportsInCompact (Metric.closedBall 0 M) M
      (pnpLaw P S_tilde A B S_E γ ν₀ μ xs k) := by
    cases k with
    | zero =>
      have h0 : pnpLaw P S_tilde A B S_E γ ν₀ μ xs 0 = ν₀ := by
        rw [pnpLaw_def]; simp only [pnpIterate_def, Function.iterate_zero, id_eq]
        exact MeasureTheory.Measure.fst_prod
      rw [h0]
      exact supportsInCompact_closedBall_of_convexHull_support hX hν₀_supp
    | succ k =>
      exact supportsInCompact_pnpLaw_succ P hS A B S_E γ ν₀ μ hMpos
        (fun j ↦ hXbound (xs j) (hX.support_subset (hxs j))) k
  have := isProbabilityMeasure_pnpLaw P S_tilde A B S_E γ ν₀ μ xs k
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_le_two_mul_of_supportsInCompact hlaw_M hball_M 2)
  rwa [ENNReal.toReal_ofReal (by linarith)] at hle

/-- Integrability of `xs ↦ W_2(μ, empM xs)` under `μ^{⊗ N}`. -/
lemma integrable_wassersteinEDist_empM {n N : ℕ} [NeZero N]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) :
    Integrable (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist 2 μ
        (TauCeti.Probability.empiricalMeasureOfFintype xs :
          Measure (EuclideanSpace ℝ (Fin n)))).toReal)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  have hcomm : (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.wassersteinEDist 2 μ (empM xs)).toReal) =
      fun xs ↦ (TauCeti.wassersteinEDist 2 (empM xs) μ).toReal := by
    funext xs; rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable 2 μ (empM xs)]
  rw [hcomm]
  obtain ⟨_, _, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  refine Integrable.mono' (integrable_const (2 * M))
    (continuous_wassersteinEDist_empM_two hX).aestronglyMeasurable ?_
  filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_le_two_mul_of_supportsInCompact (supportsInCompact_empM hX hxs) hX 2)
  have hMnn : 0 ≤ 2 * M := by linarith [((supportsInCompact_iff X M μ).mp hX).2.1]
  rwa [ENNReal.toReal_ofReal hMnn] at hle

private lemma sqrt_empM_prod_memLp {n N : ℕ} [NeZero N]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) :
    let PN : Measure (Fin N → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin N ↦ μ
    let f : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ := fun xs ↦
      Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂((empM xs).prod μ))
    MemLp f (ENNReal.ofReal 2) PN ∧
      ∫ xs, (f xs) ^ 2 ∂PN = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ) := by
  obtain ⟨_, hMpos, hXbound, _⟩ := (supportsInCompact_iff X M μ).mp hX
  set PN : Measure (Fin N → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin N ↦ μ
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∫ y, ‖x - y‖ ^ 2 ∂μ
  let g : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun xs ↦ ∫ p, ‖p.1 - p.2‖ ^ 2 ∂((empM xs).prod μ)
  let f : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ := fun xs ↦ Real.sqrt (g xs)
  have hy_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ y) μ :=
    Integrable.mono' (integrable_const M) aestronglyMeasurable_id
      ((ae_mem_compact hX).mono fun y hy ↦ hXbound y hy)
  have hy_sq_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) μ :=
    Integrable.mono' (integrable_const (M ^ 2)) (continuous_norm.pow 2).aestronglyMeasurable
      ((ae_mem_compact hX).mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hXbound y hy) 2)
  have hh_eq : ∀ x, h x = ‖x‖ ^ 2 - 2 * ⟪x, ∫ y, y ∂μ⟫ + ∫ y, ‖y‖ ^ 2 ∂μ := fun x ↦ by
    have hinner_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪x, y⟫) μ :=
      ((innerSL ℝ x).integrable_comp hy_int).const_mul 2
    have hinner_eq : ∫ y, 2 * ⟪x, y⟫ ∂μ = 2 * ⟪x, ∫ y, y ∂μ⟫ := by
      rw [integral_const_mul]
      congr 1
      exact ContinuousLinearMap.integral_comp_comm (innerSL ℝ x) hy_int
    have h_exp : ∀ y, ‖x - y‖ ^ 2 = (‖x‖ ^ 2 - 2 * ⟪x, y⟫) + ‖y‖ ^ 2 := fun y ↦ by
      rw [norm_sub_sq_real]
    simp_rw [h, h_exp]
    rw [integral_add (f := fun y ↦ ‖x‖ ^ 2 - 2 * ⟪x, y⟫) (g := fun y ↦ ‖y‖ ^ 2)
        ((integrable_const _).sub hinner_int) hy_sq_int,
      integral_sub (f := fun _ ↦ ‖x‖ ^ 2) (g := fun y ↦ 2 * ⟪x, y⟫)
        (integrable_const _) hinner_int,
      integral_const, probReal_univ, one_smul, hinner_eq]
  have hh_cont : Continuous h := by
    have hfun : h = fun x ↦ ‖x‖ ^ 2 - 2 * ⟪x, ∫ y, y ∂μ⟫ + ∫ y, ‖y‖ ^ 2 ∂μ := funext hh_eq
    rw [hfun]; fun_prop
  have hg_eq : ∀ xs : Fin N → EuclideanSpace ℝ (Fin n),
      g xs = (Fintype.card (Fin N) : ℝ)⁻¹ * ∑ j : Fin N, h (xs j) := fun xs ↦ by
    obtain ⟨R, _, hxsB⟩ := exists_ball_supportsInCompact_empM xs
    have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.1 - p.2‖ ^ 2) ((empM xs).prod μ) :=
      Integrable.mono' (integrable_const ((R + M) ^ 2))
        ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
        ((Measure.quasiMeasurePreserving_fst.ae (ae_mem_compact hxsB)).mp
          ((Measure.quasiMeasurePreserving_snd.ae (ae_mem_compact hX)).mono fun p hp2 hp1 ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have h1 : ‖p.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp1
            exact pow_le_pow_left₀ (norm_nonneg _)
              (le_trans (norm_sub_le _ _) (add_le_add h1 (hXbound p.2 hp2))) 2))
    rw [show g xs = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂((empM xs).prod μ) from rfl, integral_prod _ hint_prod]
    exact TauCeti.Probability.integral_empiricalMeasureOfFintype (f := h) hh_cont.stronglyMeasurable
  have hg_cont : Continuous g := by
    have hfun : g = fun xs ↦ (Fintype.card (Fin N) : ℝ)⁻¹ * ∑ j : Fin N, h (xs j) :=
      funext hg_eq
    rw [hfun]; fun_prop
  have hf_cont : Continuous f := Real.continuous_sqrt.comp hg_cont
  have hg_nn : ∀ xs, 0 ≤ g xs := fun xs ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hh_bd : ∀ x ∈ X, h x ≤ (2 * M) ^ 2 := fun x hx ↦ by
    have hpt : ∀ᵐ y ∂μ, ‖x - y‖ ^ 2 ≤ (2 * M) ^ 2 :=
      (ae_mem_compact hX).mono fun y hy ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (by linarith [norm_sub_le x y, hXbound x hx, hXbound y hy]) 2
    have hint_y : Integrable (fun y ↦ ‖x - y‖ ^ 2) μ :=
      Integrable.mono' (integrable_const ((2 * M) ^ 2))
        ((continuous_const.sub continuous_id).norm.pow 2).aestronglyMeasurable
        (hpt.mono fun y hy ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
    simpa using integral_mono_ae hint_y (integrable_const ((2 * M) ^ 2)) hpt
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hg_bd : ∀ᵐ xs ∂PN, g xs ≤ (2 * M) ^ 2 := by
    filter_upwards [ae_forall_mem_support_pi (N := N) (μ := μ)] with xs hxs
    rw [hg_eq xs]
    have hsum : ∑ j : Fin N, h (xs j) ≤ (Fintype.card (Fin N) : ℝ) * (2 * M) ^ 2 := by
      calc ∑ j : Fin N, h (xs j)
          ≤ ∑ _j : Fin N, (2 * M) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hh_bd (xs j) (hX.support_subset (hxs j))
        _ = (Fintype.card (Fin N) : ℝ) * (2 * M) ^ 2 := by simp [nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin N) := by positivity
    calc (Fintype.card (Fin N) : ℝ)⁻¹ * ∑ j : Fin N, h (xs j)
        ≤ (Fintype.card (Fin N) : ℝ)⁻¹ * ((Fintype.card (Fin N) : ℝ) * (2 * M) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
      _ = (2 * M) ^ 2 := by field_simp [hcard_pos.ne']
  have hg_int : Integrable g PN :=
    Integrable.mono' (integrable_const ((2 * M) ^ 2)) hg_cont.aestronglyMeasurable
      (hg_bd.mono fun xs hxs ↦ by rwa [Real.norm_of_nonneg (hg_nn xs)])
  have hf_memLp : MemLp f (ENNReal.ofReal 2) PN := by
    rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num,
      memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable]
    exact hg_int.congr (Filter.Eventually.of_forall fun xs ↦ (Real.sq_sqrt (hg_nn xs)).symm)
  have hh_int : Integrable h μ :=
    Integrable.mono' (integrable_const ((2 * M) ^ 2)) hh_cont.aestronglyMeasurable
      ((ae_mem_compact hX).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (hh_nn x)]; exact hh_bd x hx)
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1 - p.2‖ ^ 2) (μ.prod μ) :=
    Integrable.mono' (integrable_const ((2 * M) ^ 2))
      ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst.ae (ae_mem_compact hX)).mp
        ((Measure.quasiMeasurePreserving_snd.ae (ae_mem_compact hX)).mono fun p hp2 hp1 ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (by linarith [norm_sub_le p.1 p.2, hXbound p.1 hp1, hXbound p.2 hp2]) 2))
  have hint_g_eq : ∫ xs, (f xs) ^ 2 ∂PN = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ) := by
    have heval : ∀ j : Fin N, ∫ xs, h (xs j) ∂PN = ∫ x, h x ∂μ := fun j ↦
      integral_comp_eval (μ := fun _ : Fin N ↦ μ) hh_int.aestronglyMeasurable
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin N) := by positivity
    calc ∫ xs, (f xs) ^ 2 ∂PN
        = ∫ xs, g xs ∂PN := integral_congr_ae (ae_of_all _ fun xs ↦ Real.sq_sqrt (hg_nn xs))
      _ = ∫ xs, (Fintype.card (Fin N) : ℝ)⁻¹ * ∑ j : Fin N, h (xs j) ∂PN :=
          integral_congr_ae (ae_of_all _ hg_eq)
      _ = (Fintype.card (Fin N) : ℝ)⁻¹ * ∑ j : Fin N, ∫ xs, h (xs j) ∂PN := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_comp_eval hh_int]
      _ = (Fintype.card (Fin N) : ℝ)⁻¹ * ((Fintype.card (Fin N) : ℝ) * ∫ x, h x ∂μ) := by
          simp_rw [heval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∫ x, h x ∂μ := by field_simp [hcard_pos.ne']
      _ = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ) := (integral_prod _ hprod_int).symm
  exact ⟨hf_memLp, hint_g_eq⟩

/-- Integrability of `xs ↦ √(𝔼[(‖X_0 - X‖^2) | xs])` under `μ^{⊗ N}` for `X_0 ~ empM xs`. -/
lemma integrable_sqrt_empM_prod {n N : ℕ} [NeZero N]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) :
    Integrable (fun xs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂
        ((TauCeti.Probability.empiricalMeasureOfFintype xs :
          Measure (EuclideanSpace ℝ (Fin n))).prod μ)))
      (Measure.pi fun _ : Fin N ↦ μ) :=
  (sqrt_empM_prod_memLp hX).1.integrable (by norm_num)

/-- Jensen / Cauchy–Schwarz bound for the random initial error under `X_0 ~ μ^N`:
`𝔼_{xs}[√(𝔼[(‖X_0 - X‖^2) | xs])] ≤ √(𝔼_{μ × μ}[‖X_0 - X‖^2])`. -/
lemma integral_sqrt_empM_prod_le {n N : ℕ} [NeZero N]
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) :
    ∫ xs : Fin N → EuclideanSpace ℝ (Fin n),
        Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂
          ((TauCeti.Probability.empiricalMeasureOfFintype xs :
            Measure (EuclideanSpace ℝ (Fin n))).prod μ))
      ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ)) := by
  set PN : Measure (Fin N → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ : Fin N ↦ μ
  let f : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun xs ↦ Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂((empM xs).prod μ))
  obtain ⟨hf_memLp, hint_sq⟩ := sqrt_empM_prod_memLp (N := N) hX
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ zero_le_one)
    (ae_of_all _ fun xs ↦ Real.sqrt_nonneg _) (memLp_const (1 : ℝ)) hf_memLp
  have hnorm : (∫ xs, f xs ^ (2 : ℝ) ∂PN) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ)) := by
    rw [Real.sqrt_eq_rpow, ← hint_sq]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun xs ↦ by
      dsimp only [f]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  simp only [one_mul, Real.one_rpow, integral_const, probReal_univ, one_smul] at hholder
  exact hholder.trans_eq hnorm

end ContinuityAndIntegrability

end

end Papers.arxiv_2607_29525

end
