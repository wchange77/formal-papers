/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Tsinias, Constantinos Kitsos,
   "Observability and State Estimation for a Class of Nonlinear Systems", arXiv:1803.08386,
   https://arxiv.org/abs/1803.08386. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_08386.CaratheodoryLinear

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Variation of Constants, Perturbation Bounds, and Congruence for Fundamental Matrices

Variation-of-constants integral representation (2.13) for forced linear Carathéodory ODEs,
operator-norm deviation estimate $\|\Phi(t, s) - I_n\| \le B |t - s| e^{B |t - s|}$, and
invariance of $\Phi(t, s)$ under almost-everywhere equal matrix functions.

## Main declarations

* `variationOfConstants_eq`: variation-of-constants formula (2.13).
* `norm_fundamentalMatrix_sub_one_le`: bound on $\|\Phi(t, s) - I_n\|$ near $t = s$.
* `fundamentalMatrix_congr_ae`: a.e.-equality invariance of $\Phi(t, s)$.

## Source correspondence

* `Observability_and_State_Estimation_for_a_Class_of_Nonlinear_Systems.tex` (`arXiv:1803.08386`):
  variation-of-constants formula (2.13) and local identity approximation of $\Phi(t, t_0)$.

## Formalization Notes

* None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1803_08386

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedRing
  Matrix.instL2OpNormedSpace Matrix.instL2OpNormedAlgebra

section VariationOfConstants

private lemma toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (A * B) v =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  rw [← Matrix.toEuclideanCLM_apply, map_mul, mul_apply_eq_comp,
    Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]

private lemma continuousOn_finset_sum' {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {T : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) T) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := intervalIntegrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [intervalIntegral.integral_add h1 h2,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma absolutelyContinuousOnInterval_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∑ i ∈ s, f i x) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma variationOfConstants_aux_sol {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ τ : ℝ)
    (ht₀τ : t₀ ≤ τ) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc t₀ τ)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), ‖M r‖ ≤ B)
    (z₀ : EuclideanSpace ℝ (Fin n)) {g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg : IntegrableOn g (Icc t₀ τ))
    (w : ℝ → EuclideanSpace ℝ (Fin n))
    (hw_def : ∀ r, w r =
      Matrix.toEuclideanLin (fundamentalMatrix M t₀ τ ht₀τ hM_meas hM_bound r t₀)
        (z₀ + ∫ s in t₀..r,
          Matrix.toEuclideanLin (fundamentalMatrix M t₀ τ ht₀τ hM_meas hM_bound t₀ s) (g s))) :
    ContinuousOn w (Icc t₀ τ) ∧
    ∀ s ∈ Icc t₀ τ,
      w s = z₀ + ∫ r in t₀..s, (linearMatrixField M r (w r) + g r) := by
  let Φ := fundamentalMatrix M t₀ τ ht₀τ hM_meas hM_bound
  let hlip := isCaratheodoryLipschitzOn_linearMatrixField ht₀τ hM_meas hM_bound
  have ht₀_mem : t₀ ∈ Icc t₀ τ := left_mem_Icc.mpr ht₀τ
  let h : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ Matrix.toEuclideanLin (Φ t₀ s) (g s)
  have hh_int : IntegrableOn h (Icc t₀ τ) := by
    have hcont_clm : ContinuousOn
        (fun s ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Φ t₀ s)) (Icc t₀ τ) :=
      (Matrix.continuous_toEuclideanCLM (ι := Fin n) (𝕜 := ℝ)).comp_continuousOn
        (continuousOn_fundamentalMatrix_right M t₀ τ ht₀τ hM_meas hM_bound ht₀_mem)
    obtain ⟨CΦ, hCΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_clm
    refine (hg.norm.mul_const (max CΦ 0)).mono' ?_ ?_
    · have hmeas_clm : AEStronglyMeasurable
          (fun s ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Φ t₀ s))
          (volume.restrict (Icc t₀ τ)) :=
        hcont_clm.aestronglyMeasurable measurableSet_Icc
      exact (hmeas_clm.prodMk hg.1).apply_of_forall_of_continuousAt
        (g := fun _ (p : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin n)) ↦ p.1 p.2)
        (fun _ ↦ aestronglyMeasurable_const)
        (Eventually.of_forall fun _ ↦ isBoundedBilinearMap_apply.continuous.continuousAt)
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards with s hs
      dsimp only [h]
      rw [← Matrix.toEuclideanCLM_apply]
      exact (ContinuousLinearMap.le_opNorm _ (g s)).trans
        ((mul_le_mul_of_nonneg_right ((hCΦ s hs).trans (le_max_left CΦ 0))
          (norm_nonneg (g s))).trans_eq (mul_comm _ _))
  have hh_ii : IntervalIntegrable h volume t₀ τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀τ).mpr hh_int
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ z₀ + ∫ s in t₀..r, h s
  have hw_u : ∀ r, w r = Matrix.toEuclideanLin (Φ r t₀) (u r) := hw_def
  have hu_cont : ContinuousOn u (Icc t₀ τ) := by
    refine continuousOn_const.add
      ((intervalIntegral.continuousOn_primitive_interval' hh_ii left_mem_uIcc).mono ?_)
    rw [uIcc_of_le ht₀τ]
  have hw_eq_sum : ∀ r : ℝ, w r = ∑ j : Fin n,
      (u r j) • fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j r :=
    fun r ↦ (hw_u r).trans
      (toEuclideanLin_fundamentalMatrix_eq_sum M t₀ τ ht₀τ hM_meas hM_bound r t₀ (u r))
  have hw_cont : ContinuousOn w (Icc t₀ τ) := by
    have : w = fun r ↦ ∑ j : Fin n,
        (u r j) • fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j r := funext hw_eq_sum
    rw [this]
    exact continuousOn_finset_sum' (Finset.univ : Finset (Fin n)) fun j _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp_continuousOn hu_cont).smul
        (continuousOn_fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound ht₀_mem j)
  refine ⟨hw_cont, ?_⟩
  have hu_ac_deriv : AbsolutelyContinuousOnInterval u t₀ τ ∧
      ∀ᵐ r ∂volume.restrict (Icc t₀ τ), HasDerivAt u (h r) r := by
    refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht₀τ hh_int).mpr fun r _ ↦ ?_
    simp [u]
  obtain ⟨hu_ac, hu_deriv⟩ := hu_ac_deriv
  have hcol_ac : ∀ j : Fin n,
      AbsolutelyContinuousOnInterval
        (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j) t₀ τ := by
    intro j
    have hcongr : EqOn (hlip.forwardSol (EuclideanSpace.single j 1))
        (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j) (uIcc t₀ τ) := by
      rw [uIcc_of_le ht₀τ]
      intro r hr
      exact (fundamentalMatrixCol_eq_forwardSol M t₀ τ ht₀τ hM_meas hM_bound j hr).symm
    exact (hlip.absolutelyContinuousOnInterval_forwardSol (EuclideanSpace.single j 1)).congr hcongr
  have hcol_deriv : ∀ j : Fin n, ∀ᵐ r ∂volume.restrict (Icc t₀ τ),
      HasDerivAt (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j)
        (linearMatrixField M r (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j r)) r := by
    intro j
    have hd := hlip.ae_hasDerivAt_forwardSol (EuclideanSpace.single j 1)
    have hne : ∀ᵐ r : ℝ, r ≠ t₀ := by simp [ae_iff, measure_singleton]
    have hne_τ : ∀ᵐ r : ℝ, r ≠ τ := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc] at hd ⊢
    filter_upwards [hd, hne, hne_τ] with r hdr hrt₀ hrτ hr
    have hgt : t₀ < r := hr.1.lt_of_ne' hrt₀
    have hlt_τ : r < τ := hr.2.lt_of_ne hrτ
    have heq_nhd : fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j =ᶠ[𝓝 r]
        hlip.forwardSol (EuclideanSpace.single j 1) := by
      filter_upwards [Ioo_mem_nhds hgt hlt_τ] with ρ hρ
      exact fundamentalMatrixCol_eq_forwardSol M t₀ τ ht₀τ hM_meas hM_bound j
        ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩
    have hval : linearMatrixField M r
        (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j r) =
        linearMatrixField M r (hlip.forwardSol (EuclideanSpace.single j 1) r) := by
      rw [fundamentalMatrixCol_eq_forwardSol M t₀ τ ht₀τ hM_meas hM_bound j hr]
    rw [hval]
    exact (hdr hr).congr_of_eventuallyEq heq_nhd
  intro s hs
  have hcoord_eq : ∀ i : Fin n,
      w s i = z₀ i + (∫ r in t₀..s, (linearMatrixField M r (w r) + g r)) i := by
    intro i
    let wi : ℝ → ℝ := fun r ↦ w r i
    let gi : ℝ → ℝ := fun r ↦ (linearMatrixField M r (w r) + g r) i
    have hwi_sum : wi = fun r ↦ ∑ j : Fin n,
        u r j * fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j r i := by
      ext r
      simp [wi, hw_eq_sum r, Finset.sum_apply]
    have hwi_ac : AbsolutelyContinuousOnInterval wi t₀ τ := by
      rw [hwi_sum]
      refine absolutelyContinuousOnInterval_finset_sum (Finset.univ : Finset (Fin n)) fun j _ ↦ ?_
      let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j
      let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
      exact (pj.lipschitzWith.comp_absolutelyContinuousOnInterval hu_ac).mul
        (pi.lipschitzWith.comp_absolutelyContinuousOnInterval (hcol_ac j))
    have hwi_deriv : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), HasDerivAt wi (gi r) r := by
      have hfin : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), ∀ j : Fin n,
          HasDerivAt (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j)
            (linearMatrixField M r (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j r)) r :=
        ae_all_iff.mpr hcol_deriv
      rw [ae_restrict_iff' measurableSet_Icc] at hu_deriv hfin ⊢
      filter_upwards [hu_deriv, hfin] with r hru hrc hr
      have hsum_d : HasDerivAt
          (fun ρ ↦ ∑ j : Fin n,
            u ρ j * fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j ρ i)
          (∑ j : Fin n,
            (h r j * fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j r i +
             u r j * linearMatrixField M r
               (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j r) i)) r := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j
        let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
        have h1 : HasDerivAt (fun ρ ↦ u ρ j) (h r j) r :=
          HasFDerivAt.comp_hasDerivAt r pj.hasFDerivAt (hru hr)
        have h2 : HasDerivAt
            (fun ρ ↦ fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j ρ i)
            (linearMatrixField M r
              (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j r) i) r :=
          HasFDerivAt.comp_hasDerivAt r pi.hasFDerivAt (hrc hr j)
        exact h1.mul h2
      rw [← hwi_sum] at hsum_d
      refine hsum_d.congr_deriv ?_
      have hlin_sum : (∑ j : Fin n,
          u r j * linearMatrixField M r
            (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j r) i) =
          linearMatrixField M r (w r) i := by
        have hlin_w : linearMatrixField M r (w r) = ∑ j : Fin n,
            (u r j) • linearMatrixField M r
              (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j r) := by
          rw [hw_eq_sum r]; simp [linearMatrixField_apply, map_sum, map_smul]
        have hcomp_i := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hlin_w
        simpa [Finset.sum_apply, smul_eq_mul] using hcomp_i.symm
      have hh_sum : (∑ j : Fin n,
          h r j * fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound t₀ j r i) = g r i := by
        have hvec : Matrix.toEuclideanLin (Φ r t₀) (h r) = g r := by
          have hmul := fundamentalMatrix_mul_inv M t₀ τ ht₀τ hM_meas hM_bound hr ht₀_mem
          rw [← toEuclideanLin_mul_apply, hmul, ← Matrix.toEuclideanCLM_apply, map_one,
            one_apply_eq_self]
        have hvec' := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hvec
        rw [toEuclideanLin_fundamentalMatrix_eq_sum M t₀ τ ht₀τ hM_meas hM_bound r t₀ (h r)]
          at hvec'
        simpa [Finset.sum_apply, smul_eq_mul] using hvec'
      simp only [gi, PiLp.add_apply, Finset.sum_add_distrib, hlin_sum, hh_sum]
      ring
    have hgi_int : IntegrableOn gi (Icc t₀ τ) := by
      have hMw_int : IntegrableOn (fun r ↦ linearMatrixField M r (w r)) (Icc t₀ τ) :=
        hlip.integrableOn_comp hw_cont
      refine (hMw_int.add hg).norm.mono'
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_aestronglyMeasurable
          (hMw_int.add hg).1) ?_
      filter_upwards with r
      simpa [gi, Real.norm_eq_abs] using
        PiLp.norm_apply_le (linearMatrixField M r (w r) + g r) i
    have h_ac_eq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        ht₀τ hgi_int).mp ⟨hwi_ac, hwi_deriv⟩ s hs
    have hwt₀ : wi t₀ = z₀ i := by
      simp [wi, hw_u, u, Φ]
    have hsum_ii : IntervalIntegrable (fun r ↦ linearMatrixField M r (w r) + g r) volume t₀ s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((hlip.integrableOn_comp hw_cont |>.add hg).mono_set (Icc_subset_Icc_right hs.2))
    let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
    have hproj := pi.intervalIntegral_comp_comm hsum_ii
    change wi s = wi t₀ +
      ∫ r in t₀..s, pi (linearMatrixField M r (w r) + g r)
      at h_ac_eq
    rw [hproj, hwt₀] at h_ac_eq
    exact h_ac_eq
  ext i
  exact (hcoord_eq i).trans (by simp [PiLp.add_apply])

/-- **Variation-of-constants formula (equation (2.13)):**
If `z` is continuous on `[t₀, τ]` and satisfies `z(t) = z(t₀) + ∫_s M(s) z(s) + g(s) ds`, then
`z(t) = Φ(t, t₀) z(t₀) + ∫_{t₀}^t Φ(t, s) g(s) ds`. -/
theorem variationOfConstants_eq {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ τ : ℝ)
    (ht₀τ : t₀ ≤ τ) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc t₀ τ)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), ‖M r‖ ≤ B)
    {z g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hz : ContinuousOn z (Icc t₀ τ))
    (hg : IntegrableOn g (Icc t₀ τ))
    (hsol : ∀ t ∈ Icc t₀ τ,
      z t = z t₀ + ∫ r in t₀..t, (linearMatrixField M r (z r) + g r)) :
    ∀ t ∈ Icc t₀ τ,
      z t =
        Matrix.toEuclideanLin
          (fundamentalMatrix M t₀ τ ht₀τ hM_meas hM_bound t t₀) (z t₀) +
        ∫ s in t₀..t,
          Matrix.toEuclideanLin
            (fundamentalMatrix M t₀ τ ht₀τ hM_meas hM_bound t s) (g s) := by
  intro t ht
  let Φ := fundamentalMatrix M t₀ τ ht₀τ hM_meas hM_bound
  let hlip := isCaratheodoryLipschitzOn_linearMatrixField ht₀τ hM_meas hM_bound
  have ht₀_mem : t₀ ∈ Icc t₀ τ := left_mem_Icc.mpr ht₀τ
  let h : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ Matrix.toEuclideanLin (Φ t₀ s) (g s)
  have hh_int : IntegrableOn h (Icc t₀ τ) := by
    have hcont_clm : ContinuousOn
        (fun s ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Φ t₀ s)) (Icc t₀ τ) :=
      (Matrix.continuous_toEuclideanCLM (ι := Fin n) (𝕜 := ℝ)).comp_continuousOn
        (continuousOn_fundamentalMatrix_right M t₀ τ ht₀τ hM_meas hM_bound ht₀_mem)
    obtain ⟨CΦ, hCΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_clm
    refine (hg.norm.mul_const (max CΦ 0)).mono' ?_ ?_
    · have hmeas_clm : AEStronglyMeasurable
          (fun s ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Φ t₀ s))
          (volume.restrict (Icc t₀ τ)) :=
        hcont_clm.aestronglyMeasurable measurableSet_Icc
      exact (hmeas_clm.prodMk hg.1).apply_of_forall_of_continuousAt
        (g := fun _ (p : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin n)) ↦ p.1 p.2)
        (fun _ ↦ aestronglyMeasurable_const)
        (Eventually.of_forall fun _ ↦ isBoundedBilinearMap_apply.continuous.continuousAt)
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards with s hs
      dsimp only [h]
      rw [← Matrix.toEuclideanCLM_apply]
      exact (ContinuousLinearMap.le_opNorm _ (g s)).trans
        ((mul_le_mul_of_nonneg_right ((hCΦ s hs).trans (le_max_left CΦ 0))
          (norm_nonneg (g s))).trans_eq (mul_comm _ _))
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ z t₀ + ∫ s in t₀..r, h s
  let w : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ Matrix.toEuclideanLin (Φ r t₀) (u r)
  obtain ⟨hw_cont, hw_sol⟩ :=
    variationOfConstants_aux_sol M t₀ τ ht₀τ hM_meas hM_bound (z t₀) hg w (fun _ ↦ rfl)
  have hzw : z t = w t := by
    have hgr : ∀ r ∈ Icc t₀ τ, ‖z r - w r‖ ≤ 0 + ∫ s in t₀..r, max B 0 * ‖z s - w s‖ := by
      intro r hr
      have hsub_eq : z r - w r = ∫ s in t₀..r, linearMatrixField M s (z s - w s) := by
        have hz_ii : IntervalIntegrable (fun s ↦ linearMatrixField M s (z s) + g s) volume t₀ r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            ((hlip.integrableOn_comp hz |>.add hg).mono_set (Icc_subset_Icc_right hr.2))
        have hw_ii : IntervalIntegrable (fun s ↦ linearMatrixField M s (w s) + g s) volume t₀ r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            ((hlip.integrableOn_comp hw_cont |>.add hg).mono_set (Icc_subset_Icc_right hr.2))
        rw [hsol r hr, hw_sol r hr, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub hz_ii hw_ii]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [linearMatrixField_apply, map_sub]
      rw [hsub_eq, zero_add]
      have hnorm_ii : IntervalIntegrable (fun s ↦ max B 0 * ‖z s - w s‖) volume t₀ r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((continuousOn_const.mul ((hz.sub hw_cont).norm.mono
            (Icc_subset_Icc_right hr.2))).integrableOn_Icc)
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hnorm_ii
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hM_bound] with s hsB hsr
      have hs_mem : s ∈ Icc t₀ τ := ⟨hsr.1.le, hsr.2.trans hr.2⟩
      have h1 : ‖linearMatrixField M s (z s - w s)‖ ≤ ‖M s‖ * ‖z s - w s‖ := by
        rw [linearMatrixField_apply, ← Matrix.toEuclideanCLM_apply,
          ← Matrix.l2_opNorm_toEuclideanCLM]
        exact ContinuousLinearMap.le_opNorm _ _
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((hsB hs_mem).trans (le_max_left B 0)) (norm_nonneg _))
    have hb := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (hz.sub hw_cont).norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ le_max_right B 0) hgr t ht
    simp only [zero_mul] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  rw [hzw]
  simp only [w, u, map_add]
  congr 1
  have hsub_ii : IntervalIntegrable h volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hh_int.mono_set (Icc_subset_Icc_right ht.2))
  have hclm := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Φ t t₀)).intervalIntegral_comp_comm
    hsub_ii
  rw [← Matrix.toEuclideanCLM_apply, ← hclm]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hs_mem : s ∈ Icc t₀ τ := ⟨hs.1, hs.2.trans ht.2⟩
  rw [Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply,
    fundamentalMatrix_mul_fundamentalMatrix M t₀ τ ht₀τ hM_meas hM_bound ht ht₀_mem hs_mem]

/-- Operator-norm bound `‖Φ(t, s) - 1‖ ≤ max B 0 * |t - s| * exp (max B 0 * |t - s|)` on
`[a, b]`. -/
theorem norm_fundamentalMatrix_sub_one_le {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    ‖fundamentalMatrix M a b hab hM_meas hM_bound t s - 1‖ ≤
      max B 0 * |t - s| * Real.exp (max B 0 * |t - s|) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hB₀ (abs_nonneg _)) (Real.exp_nonneg _)) fun v ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, map_sub, LinearMap.sub_apply]
  have hone : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
    rw [← Matrix.toEuclideanCLM_apply, map_one, one_apply_eq_self]
  rw [hone]
  let Φ := fundamentalMatrix M a b hab hM_meas hM_bound
  have hdiff : Matrix.toEuclideanLin (Φ t s) v - v =
      ∫ ρ in s..t, linearMatrixField M ρ (Matrix.toEuclideanLin (Φ ρ s) v) := by
    simp only [Φ, toEuclideanLin_fundamentalMatrix_eq_sum]
    have hterm : ∀ j : Fin n,
        v j • fundamentalMatrixCol M a b hab hM_meas hM_bound s j t =
        v j • EuclideanSpace.single j 1 +
          ∫ ρ in s..t, linearMatrixField M ρ
            (v j • fundamentalMatrixCol M a b hab hM_meas hM_bound s j ρ) := by
      intro j
      rw [fundamentalMatrixCol_eq_add_intervalIntegral M a b hab hM_meas hM_bound hs ht j,
        smul_add, ← intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
      simp [linearMatrixField_apply, map_smul]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hv : ∑ j : Fin n, v j • (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n)) = v := by
      ext m; simp [Pi.single_apply]
    rw [hv, add_sub_cancel_left, ← intervalIntegral_finset_sum']
    · refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
      simp [linearMatrixField_apply, map_sum]
    · intro j _
      let hlip := isCaratheodoryLipschitzOn_linearMatrixField hab hM_meas hM_bound
      have hint_j := hlip.integrableOn_comp ((continuousOn_const (c := v j)).smul
        (continuousOn_fundamentalMatrixCol M a b hab hM_meas hM_bound hs j))
      rcases le_total s t with hst | hts
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
          (hint_j.mono_set (Icc_subset_Icc hs.1 ht.2))
      · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr
          (hint_j.mono_set (Icc_subset_Icc ht.1 hs.2))).symm
  rw [hdiff]
  have hbound_ρ : ∀ ρ ∈ uIcc s t,
      ‖Matrix.toEuclideanLin (Φ ρ s) v‖ ≤ Real.exp (B₀ * |t - s|) * ‖v‖ := by
    intro ρ hρ
    have hρab : ρ ∈ Icc a b := uIcc_subset_Icc hs ht hρ
    have h1 : ‖Matrix.toEuclideanLin (Φ ρ s) v‖ ≤ ‖Φ ρ s‖ * ‖v‖ := by
      rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM]
      exact ContinuousLinearMap.le_opNorm _ _
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    refine (norm_fundamentalMatrix_le M a b hab hM_meas hM_bound hρab hs).trans ?_
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hB₀)
    rw [mem_uIcc] at hρ
    rcases hρ with ⟨hsρ, hρt⟩ | ⟨htρ, hρs⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hsρ), abs_of_nonneg (sub_nonneg.mpr (hsρ.trans hρt))]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hρs), abs_of_nonpos (sub_nonpos.mpr (htρ.trans hρs))]
      linarith
  let C := B₀ * (Real.exp (B₀ * |t - s|) * ‖v‖)
  have hint_norm : ‖∫ ρ in s..t, linearMatrixField M ρ (Matrix.toEuclideanLin (Φ ρ s) v)‖ ≤
      C * |t - s| := by
    rcases le_total s t with hst | hts
    · have hle : ‖∫ ρ in s..t, linearMatrixField M ρ (Matrix.toEuclideanLin (Φ ρ s) v)‖ ≤
          ∫ _ in s..t, C :=
        intervalIntegral.norm_integral_le_of_norm_le hst
          (g := fun _ : ℝ ↦ C) ?_ (intervalIntegrable_const (μ := volume))
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hle
        rw [abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
        exact hle
      · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hM_bound] with ρ hρB hρst
        have hρu : ρ ∈ uIcc s t :=
          ⟨le_trans (min_le_left _ _) hρst.1.le, le_trans hρst.2 (le_max_right _ _)⟩
        have hρab : ρ ∈ Icc a b := uIcc_subset_Icc hs ht hρu
        have h1 : ‖linearMatrixField M ρ (Matrix.toEuclideanLin (Φ ρ s) v)‖ ≤
            ‖M ρ‖ * ‖Matrix.toEuclideanLin (Φ ρ s) v‖ := by
          rw [linearMatrixField_apply, ← Matrix.toEuclideanCLM_apply,
          ← Matrix.l2_opNorm_toEuclideanCLM]
          exact ContinuousLinearMap.le_opNorm _ _
        calc ‖linearMatrixField M ρ (Matrix.toEuclideanLin (Φ ρ s) v)‖
          _ ≤ ‖M ρ‖ * ‖Matrix.toEuclideanLin (Φ ρ s) v‖ := h1
          _ ≤ C := mul_le_mul ((hρB hρab).trans (le_max_left B 0)) (hbound_ρ ρ hρu)
                (norm_nonneg _) hB₀
    · rw [intervalIntegral.integral_symm t s, norm_neg]
      have hle : ‖∫ ρ in t..s, linearMatrixField M ρ (Matrix.toEuclideanLin (Φ ρ s) v)‖ ≤
          ∫ _ in t..s, C :=
        intervalIntegral.norm_integral_le_of_norm_le hts
          (g := fun _ : ℝ ↦ C) ?_ (intervalIntegrable_const (μ := volume))
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hle
        rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub, mul_comm]
        exact hle
      · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hM_bound] with ρ hρB hρts
        have hρu : ρ ∈ uIcc s t :=
          ⟨le_trans (min_le_right _ _) hρts.1.le, le_trans hρts.2 (le_max_left _ _)⟩
        have hρab : ρ ∈ Icc a b := uIcc_subset_Icc hs ht hρu
        have h1 : ‖linearMatrixField M ρ (Matrix.toEuclideanLin (Φ ρ s) v)‖ ≤
            ‖M ρ‖ * ‖Matrix.toEuclideanLin (Φ ρ s) v‖ := by
          rw [linearMatrixField_apply, ← Matrix.toEuclideanCLM_apply,
          ← Matrix.l2_opNorm_toEuclideanCLM]
          exact ContinuousLinearMap.le_opNorm _ _
        calc ‖linearMatrixField M ρ (Matrix.toEuclideanLin (Φ ρ s) v)‖
          _ ≤ ‖M ρ‖ * ‖Matrix.toEuclideanLin (Φ ρ s) v‖ := h1
          _ ≤ C := mul_le_mul ((hρB hρab).trans (le_max_left B 0)) (hbound_ρ ρ hρu)
                (norm_nonneg _) hB₀
  calc ‖∫ ρ in s..t, linearMatrixField M ρ (Matrix.toEuclideanLin (Φ ρ s) v)‖
    _ ≤ C * |t - s| := hint_norm
    _ = B₀ * |t - s| * Real.exp (B₀ * |t - s|) * ‖v‖ := by dsimp [C]; ring

/-- Congruence of `fundamentalMatrix` under a.e.-equal matrix functions on `[a, b]`. -/
theorem fundamentalMatrix_congr_ae {n : ℕ}
    {M₁ M₂ : ℝ → Matrix (Fin n) (Fin n) ℝ} {a b B₁ B₂ : ℝ} (hab : a ≤ b)
    (hM₁_meas : AEStronglyMeasurable M₁ (volume.restrict (Icc a b)))
    (hM₁_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M₁ r‖ ≤ B₁)
    (hM₂_meas : AEStronglyMeasurable M₂ (volume.restrict (Icc a b)))
    (hM₂_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M₂ r‖ ≤ B₂)
    (hae : ∀ᵐ r ∂volume.restrict (Icc a b), M₁ r = M₂ r)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    fundamentalMatrix M₁ a b hab hM₁_meas hM₁_bound t s =
      fundamentalMatrix M₂ a b hab hM₂_meas hM₂_bound t s := by
  ext i j
  have hcol_eq : fundamentalMatrixCol M₁ a b hab hM₁_meas hM₁_bound s j t =
      fundamentalMatrixCol M₂ a b hab hM₂_meas hM₂_bound s j t := by
    rcases le_total s t with hst | hts
    · have hsub_sb : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
      have hlip_sb := isCaratheodoryLipschitzOn_linearMatrixField hs.2
        (hM₁_meas.mono_measure (Measure.restrict_mono hsub_sb le_rfl))
        (ae_restrict_of_ae_restrict_of_subset hsub_sb hM₁_bound)
      have h1 := hlip_sb.eqOn_forwardSol_of_eq_add_intervalIntegral
        ((continuousOn_fundamentalMatrixCol M₁ a b hab hM₁_meas hM₁_bound hs j).mono hsub_sb)
        (fun τ hτ ↦ fundamentalMatrixCol_eq_add_intervalIntegral
          M₁ a b hab hM₁_meas hM₁_bound hs (hsub_sb hτ) j) ⟨hst, ht.2⟩
      have h2 := hlip_sb.eqOn_forwardSol_of_eq_add_intervalIntegral
        ((continuousOn_fundamentalMatrixCol M₂ a b hab hM₂_meas hM₂_bound hs j).mono hsub_sb)
        (fun τ hτ ↦ by
          rw [fundamentalMatrixCol_eq_add_intervalIntegral
            M₂ a b hab hM₂_meas hM₂_bound hs (hsub_sb hτ) j]
          congr 1
          refine intervalIntegral.integral_congr_ae ?_
          have hsub_u : uIoc s τ ⊆ Icc a b :=
            Ioc_subset_Icc_self.trans (uIcc_subset_Icc hs (hsub_sb hτ))
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with r hr hru
          simp [linearMatrixField_apply, hr (hsub_u hru)]) ⟨hst, ht.2⟩
      exact h1.trans h2.symm
    · have hsub_as : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
      have hlip_as := isCaratheodoryLipschitzOn_linearMatrixField hs.1
        (hM₁_meas.mono_measure (Measure.restrict_mono hsub_as le_rfl))
        (ae_restrict_of_ae_restrict_of_subset hsub_as hM₁_bound)
      have h1 := hlip_as.eqOn_backwardSol_of_eq_sub_intervalIntegral
        ((continuousOn_fundamentalMatrixCol M₁ a b hab hM₁_meas hM₁_bound hs j).mono hsub_as)
        (fun τ hτ ↦ by
          rw [fundamentalMatrixCol_eq_add_intervalIntegral
            M₁ a b hab hM₁_meas hM₁_bound hs (hsub_as hτ) j,
            intervalIntegral.integral_symm s τ, sub_neg_eq_add]) ⟨ht.1, hts⟩
      have h2 := hlip_as.eqOn_backwardSol_of_eq_sub_intervalIntegral
        ((continuousOn_fundamentalMatrixCol M₂ a b hab hM₂_meas hM₂_bound hs j).mono hsub_as)
        (fun τ hτ ↦ by
          rw [fundamentalMatrixCol_eq_add_intervalIntegral
            M₂ a b hab hM₂_meas hM₂_bound hs (hsub_as hτ) j,
            intervalIntegral.integral_symm s τ, sub_neg_eq_add]
          congr 1
          refine intervalIntegral.integral_congr_ae ?_
          have hsub_u : uIoc τ s ⊆ Icc a b :=
            Ioc_subset_Icc_self.trans (uIcc_subset_Icc (hsub_as hτ) hs)
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with r hr hru
          rw [uIoc_comm] at hru
          simp [linearMatrixField_apply, hr (hsub_u hru)]) ⟨ht.1, hts⟩
      exact h1.trans h2.symm
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hcol_eq

end VariationOfConstants

end Papers.arxiv_1803_08386
