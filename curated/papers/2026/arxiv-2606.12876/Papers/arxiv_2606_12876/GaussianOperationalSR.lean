module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import PaperLib.InformationTheory.RateDistortion.GaussianExt
public import Papers.arxiv_2606_12876.GaussianSR
public import Papers.arxiv_2606_12876.ScalarGaussianOperationalSR

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Operational Successive Refinability of Independent Vector and Multivariate Gaussians

This module proves operational `K`-stage and two-stage successive refinability for independent
Gaussian vectors (Theorem 3) and correlated multivariate
Gaussians (Theorem 5 Part 1) in Liza Babaoglu, Shuangyi Chen, and Ashish
Khisti, *"Multi-Bitwidth Quantization for LLMs Using Additive Codebooks"*, `arXiv:2606.12876v2`,
under standard Lean axioms, building on the scalar Gaussian operational successive refinement
theorems in `ScalarGaussianOperationalSR`.

## Main results

- `Papers.arxiv_2606_12876.pi_gaussianReal_isSuccessivelyRefinableAcrossChain`
- `Papers.arxiv_2606_12876.pi_gaussianReal_isVectorSourceSuccessivelyRefinable`
- `Papers.arxiv_2606_12876.pi_gaussianReal_isGeneralSourceSuccessivelyRefinable`
- `Papers.arxiv_2606_12876.isSuccessivelyRefinableAcrossChain_of_measurableEquiv`
- `Papers.arxiv_2606_12876.isVectorSourceSuccessivelyRefinable_of_measurableEquiv`
- `Papers.arxiv_2606_12876.multivariateGaussian_isSuccessivelyRefinableAcrossChain`
- `Papers.arxiv_2606_12876.multivariateGaussian_isVectorSourceSuccessivelyRefinable`
- `Papers.arxiv_2606_12876.multivariateGaussian_isGeneralSourceSuccessivelyRefinable`
-/

public section

namespace Papers.arxiv_2606_12876

open Filter InformationTheory.RateDistortion MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Part 1: `limsup` Subadditivity and Diagonal Product Gaussian Rate-Distortion -/

private lemma limsup_add_le_ennreal (u v : ℕ → ℝ≥0∞) :
    Filter.limsup (fun n ↦ u n + v n) Filter.atTop ≤
      Filter.limsup u Filter.atTop + Filter.limsup v Filter.atTop := by
  by_cases hu : Filter.limsup u Filter.atTop = ⊤
  · simp [hu]
  by_cases hv : Filter.limsup v Filter.atTop = ⊤
  · simp [hv]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by simp)
  have h1 : ∀ᶠ n in Filter.atTop, u n < Filter.limsup u Filter.atTop + (ε : ℝ≥0∞) / 2 :=
    Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu hε2.ne')
  have h2 : ∀ᶠ n in Filter.atTop, v n < Filter.limsup v Filter.atTop + (ε : ℝ≥0∞) / 2 :=
    Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hε2.ne')
  have hle : Filter.limsup (fun n ↦ u n + v n) Filter.atTop ≤
      Filter.limsup (fun _ : ℕ ↦
        (Filter.limsup u Filter.atTop + (ε : ℝ≥0∞) / 2) +
        (Filter.limsup v Filter.atTop + (ε : ℝ≥0∞) / 2)) Filter.atTop :=
    Filter.limsup_le_limsup (by
      filter_upwards [h1, h2] with n hn1 hn2
      exact add_le_add hn1.le hn2.le)
  rw [Filter.limsup_const] at hle
  refine hle.trans_eq ?_
  calc
    (Filter.limsup u Filter.atTop + (ε : ℝ≥0∞) / 2) +
        (Filter.limsup v Filter.atTop + (ε : ℝ≥0∞) / 2)
      = Filter.limsup u Filter.atTop + Filter.limsup v Filter.atTop +
          ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
    _ = Filter.limsup u Filter.atTop + Filter.limsup v Filter.atTop + (ε : ℝ≥0∞) := by
          rw [ENNReal.add_halves]

private lemma limsup_finset_sum_le_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    Filter.limsup (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop ≤
      ∑ i ∈ s, Filter.limsup (f i) Filter.atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (limsup_add_le_ennreal (f a) (fun n ↦ ∑ i ∈ s, f i n)).trans (add_le_add le_rfl ih)

private def euclideanToPiMeasurableEquiv (α : Type*) [Fintype α] :
    EuclideanSpace ℝ α ≃ᵐ (α → ℝ) where
  toEquiv := WithLp.equiv 2 (α → ℝ)
  measurable_toFun := (PiLp.continuous_ofLp 2 fun _ : α ↦ ℝ).measurable
  measurable_invFun := (PiLp.continuous_toLp 2 fun _ : α ↦ ℝ).measurable

private lemma map_toLp_pi_gaussianReal' {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) (hd : ∀ i, 0 ≤ d i) :
    multivariateGaussian (0 : EuclideanSpace ℝ α) (Matrix.diagonal d) =
      (Measure.pi fun i : α ↦ gaussianReal 0 (Real.toNNReal (d i))).map (WithLp.toLp 2) := by
  let L : Matrix α α ℝ := Matrix.diagonal fun i ↦ Real.sqrt (d i)
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ α) Matrix.PosSemidef.one L 0
  have hcov : L * (1 : Matrix α α ℝ) * Lᵀ = Matrix.diagonal d := by
    rw [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt (hd i))
  simp only [map_zero, add_zero, hcov] at haff
  rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [PiLp.zero_apply]
  rw [show ((fun x : EuclideanSpace ℝ α ↦ L.toEuclideanLin x) ∘ WithLp.toLp 2) =
        WithLp.toLp 2 ∘ fun x i ↦ Real.sqrt (d i) * x i by
      ext x i; simp [L, Matrix.mulVec_diagonal],
    ← Measure.map_map (by fun_prop) (by fun_prop), Measure.pi_map_pi (fun _ ↦ by fun_prop)]
  congr 1; refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  exact congrArg (gaussianReal 0) (NNReal.coe_injective (by
    simp [Real.sq_sqrt (hd i), Real.coe_toNNReal (d i) (hd i)]))

private lemma eigenvalues_diagonal_multiset_eq {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) (hS : (Matrix.diagonal d).PosSemidef) :
    Finset.univ.val.map hS.isHermitian.eigenvalues = Finset.univ.val.map d := by
  let U : Matrix α α ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix α α ℝ)
  have hU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hS.isHermitian.eigenvectorUnitary
  have hspec : Matrix.diagonal d = U * Matrix.diagonal hS.isHermitian.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.spectral_theorem
  have hcp : (Matrix.diagonal hS.isHermitian.eigenvalues).charpoly =
      (Matrix.diagonal d).charpoly := by
    calc
      (Matrix.diagonal hS.isHermitian.eigenvalues).charpoly
        = ((Uᵀ * U) * Matrix.diagonal hS.isHermitian.eigenvalues).charpoly := by
            rw [hU, Matrix.one_mul]
      _ = (Uᵀ * (U * Matrix.diagonal hS.isHermitian.eigenvalues)).charpoly := by
            rw [Matrix.mul_assoc]
      _ = (U * Matrix.diagonal hS.isHermitian.eigenvalues * Uᵀ).charpoly :=
            Matrix.charpoly_mul_comm _ _
      _ = (Matrix.diagonal d).charpoly := by rw [← hspec]
  have hroots := congrArg Polynomial.roots hcp
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at hroots
  have hprod : ∀ f : α → ℝ,
      (∏ i : α, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := fun f ↦ by
    have h1 : (∏ i : α, (Polynomial.X - Polynomial.C (f i))) =
        ((Finset.univ.val.map f).map (fun a : ℝ ↦ Polynomial.X - Polynomial.C a)).prod := by
      rw [Multiset.map_map]; rfl
    rw [h1, Polynomial.roots_multiset_prod_X_sub_C]
  rwa [hprod, hprod] at hroots

private lemma sum_comp_eigenvalues_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) (hS : (Matrix.diagonal d).PosSemidef) (f : ℝ → ℝ) :
    ∑ i : α, f (hS.isHermitian.eigenvalues i) = ∑ i : α, f (d i) := by
  have h1 : ∀ g : α → ℝ, ∑ i : α, f (g i) = ((Finset.univ.val.map g).map f).sum := fun g ↦ by
    rw [Multiset.map_map]; rfl
  rw [h1, h1, eigenvalues_diagonal_multiset_eq d hS]

private lemma rateDistortion_pi_gaussianReal {α : Type*} [Fintype α] (v : α → ℝ≥0)
    {D' : ℝ} (hD' : 0 < D') :
    rateDistortion (Measure.pi fun i : α ↦ gaussianReal 0 (v i))
        (fun x y : α → ℝ ↦ ∑ i : α, (x i - y i) ^ 2) D' =
      ENNReal.ofReal (2⁻¹ * ∑ i : α, posLog ((v i : ℝ) /
        waterFillDistortion (fun i ↦ (v i : ℝ))
          (waterFillLevel (fun i ↦ (v i : ℝ)) D') i)) := by
  classical
  let d : α → ℝ := fun i ↦ (v i : ℝ)
  have hd : ∀ i, 0 ≤ d i := fun i ↦ (v i).coe_nonneg
  have hS : (Matrix.diagonal d).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd
  let e := euclideanToPiMeasurableEquiv α
  have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ α) (Matrix.diagonal d)).map e =
      Measure.pi fun i : α ↦ gaussianReal 0 (v i) := by
    rw [map_toLp_pi_gaussianReal' d hd, Measure.map_map e.measurable (by fun_prop),
      show ((e : EuclideanSpace ℝ α → (α → ℝ)) ∘ WithLp.toLp 2) = id by ext x i; rfl,
      Measure.map_id]
    exact congrArg Measure.pi (funext fun i ↦ congrArg (gaussianReal 0)
      (NNReal.coe_injective (Real.coe_toNNReal (v i : ℝ) (v i).coe_nonneg)))
  rw [← hmap, rateDistortion_map _ e e squaredEuclideanDistortion
      measurable_squaredEuclideanDistortion _
      (fun x y ↦ (squaredEuclideanDistortion_euclideanSpace x y).symm) D',
    rateDistortion_multivariateGaussian 0 hS hD']
  congr 2
  have hsum_eq : ∑ i : α, hS.isHermitian.eigenvalues i = ∑ i : α, d i :=
    sum_comp_eigenvalues_diagonal d hS id
  by_cases hlt : D' < ∑ i : α, d i
  · have hθ_eq : waterFillLevel hS.isHermitian.eigenvalues D' = waterFillLevel d D' := by
      refine waterFillLevel_eq_of_sum_eq hS.eigenvalues_nonneg hD'.le (hsum_eq.symm ▸ hlt) ?_
      simp only [waterFillDistortion_apply]
      rw [sum_comp_eigenvalues_diagonal d hS (fun x ↦ min (waterFillLevel d D') x)]
      simpa only [waterFillDistortion_apply] using
        sum_waterFillDistortion_waterFillLevel hd hD'.le hlt.le
    rw [hθ_eq]
    simp only [waterFillDistortion_apply]
    exact sum_comp_eigenvalues_diagonal d hS (fun x ↦ posLog (x / min (waterFillLevel d D') x))
  · have hge : ∑ i : α, d i ≤ D' := not_lt.mp hlt
    have hzero : ∀ x : ℝ, posLog (x / x) = 0 := fun x ↦ by
      by_cases hx : x = 0 <;> simp [hx, posLog_apply]
    rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [waterFillDistortion_waterFillLevel_eq_self hS.eigenvalues_nonneg
          (hsum_eq.symm ▸ hge) i, hzero],
      Finset.sum_eq_zero fun i _ ↦ by
        rw [waterFillDistortion_waterFillLevel_eq_self hd hge i, hzero]]

private lemma antitone_waterFillDistortion_waterFillLevel {α : Type*} [Fintype α]
    {σSq : α → ℝ} (hσ : ∀ i, 0 ≤ σSq i) {K : ℕ} {D : Fin K → ℝ}
    (hD_anti : Antitone D) (hD_pos : ∀ k, 0 < D k) (i : α) :
    Antitone (fun k : Fin K ↦ waterFillDistortion σSq (waterFillLevel σSq (D k)) i) := by
  intro k₁ k₂ hle
  dsimp only
  have hDle : D k₂ ≤ D k₁ := hD_anti hle
  by_cases hsat : ∑ j : α, σSq j ≤ D k₁
  · rw [waterFillDistortion_waterFillLevel_eq_self hσ hsat i, waterFillDistortion_apply]
    exact min_le_right _ _
  · have hlt₁ : D k₁ < ∑ j : α, σSq j := not_le.mp hsat
    have hlt₂ : D k₂ < ∑ j : α, σSq j := hDle.trans_lt hlt₁
    have hθ_le : waterFillLevel σSq (D k₂) ≤ waterFillLevel σSq (D k₁) := by
      by_contra hgt; push Not at hgt
      have hsum₁ := sum_waterFillDistortion_waterFillLevel hσ (hD_pos k₁).le hlt₁.le
      have hsum₂ := sum_waterFillDistortion_waterFillLevel hσ (hD_pos k₂).le hlt₂.le
      obtain ⟨j₀, hj₀⟩ : ∃ j : α, waterFillLevel σSq (D k₁) < σSq j := by
        by_contra hall; push Not at hall
        have heq : ∑ j : α, waterFillDistortion σSq (waterFillLevel σSq (D k₁)) j =
            ∑ j : α, σSq j := Finset.sum_congr rfl fun j _ ↦ by
          rw [waterFillDistortion_apply, min_eq_right (hall j)]
        linarith
      have hstrict :
          ∑ j : α, waterFillDistortion σSq (waterFillLevel σSq (D k₁)) j <
          ∑ j : α, waterFillDistortion σSq (waterFillLevel σSq (D k₂)) j := by
        refine Finset.sum_lt_sum
          (fun j _ ↦ by simp only [waterFillDistortion_apply]; exact min_le_min_right _ hgt.le)
          ⟨j₀, Finset.mem_univ _, ?_⟩
        simp only [waterFillDistortion_apply, min_eq_left hj₀.le, lt_min_iff]
        exact ⟨hgt, hj₀⟩
      linarith
    simp only [waterFillDistortion_apply]
    exact min_le_min_right (σSq i) hθ_le

private lemma kStageBlockDistortion_pi_coord {α : Type*} [Fintype α]
    (μ : α → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {K n : ℕ} {Mi : α → Fin K → ℕ}
    (ci : ∀ i : α, KStageBlockCode ℝ ℝ K n (Mi i))
    {M : Fin K → ℕ} (c : KStageBlockCode (α → ℝ) (α → ℝ) K n M) (k : Fin K)
    (hrec : ∀ w t i, c.reconstruct k w t i = (ci i).reconstruct k (fun s ↦ w s i) t) :
    kStageBlockDistortion (Measure.pi μ)
      (fun w w_hat : α → ℝ ↦ ∑ i : α, (w i - w_hat i) ^ 2) c k =
      ∑ i : α, kStageBlockDistortion (μ i)
        (fun x y : ℝ ↦ (x - y) ^ 2) (ci i) k := by
  let fi : α → (Fin n → ℝ) → ℝ≥0∞ := fun i u ↦
    ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, (u t - (ci i).reconstruct k u t) ^ 2)
  let proj : α → (Fin n → α → ℝ) → (Fin n → ℝ) := fun i w t ↦ w t i
  have hfi_meas : ∀ i : α, Measurable (fi i) := fun i ↦
    ((Finset.measurable_sum Finset.univ fun t _ ↦
      ((measurable_pi_apply t).sub
        ((measurable_pi_apply t).comp ((ci i).measurable_reconstruct k))).pow_const 2).const_mul
      (n : ℝ)⁻¹).ennreal_ofReal
  have hproj_meas : ∀ i : α, Measurable (proj i) := fun i ↦
    measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply i).comp (measurable_pi_apply s)
  have hfun :
      (fun w : Fin n → α → ℝ ↦
        ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n,
          ∑ i : α, (w t i - c.reconstruct k w t i) ^ 2)) =
      fun w ↦ ∑ i : α, fi i (proj i w) := by
    ext w
    simp_rw [hrec]
    rw [Finset.sum_comm, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun t _ ↦ sq_nonneg _))]
  rw [kStageBlockDistortion_def, hfun,
    lintegral_finsetSum (f := fun i w ↦ fi i (proj i w))
      Finset.univ fun i _ ↦ (hfi_meas i).comp (hproj_meas i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj_map : (Measure.pi fun _ : Fin n ↦ Measure.pi μ).map (proj i) =
      Measure.pi fun _ : Fin n ↦ μ i := by
    rw [Measure.pi_map_pi (fun _ ↦ (measurable_pi_apply i).aemeasurable)]
    exact congrArg Measure.pi (funext fun _ ↦ (measurePreserving_eval μ i).map_eq)
  rw [kStageBlockDistortion_def]
  change (∫⁻ w, fi i (proj i w) ∂Measure.pi fun _ : Fin n ↦ Measure.pi μ) =
    ∫⁻ u, fi i u ∂Measure.pi fun _ : Fin n ↦ μ i
  rw [← hproj_map, lintegral_map (hfi_meas i) (hproj_meas i)]

/-! ### Part 2: Independent Gaussian Vector Operational SR (Theorem 3) -/

/-- **Independent Gaussian vector operational `K`-stage successive refinability** (Theorem 3),
assembled from scalar Gaussian `K`-stage codes along the
reverse water-filling distortion schedule. -/
theorem pi_gaussianReal_isSuccessivelyRefinableAcrossChain {α : Type*} [Fintype α]
    (v : α → ℝ≥0) {K : ℕ} {D : Fin K → ℝ}
    (hD_anti : StrictAnti D) (hD_pos : ∀ k : Fin K, 0 < D k) :
    IsSuccessivelyRefinableAcrossChain (Measure.pi fun i : α ↦ gaussianReal 0 (v i))
      (fun w w_hat : α → ℝ ↦ ∑ i : α, (w i - w_hat i) ^ 2) D := by
  classical
  rw [isSuccessivelyRefinableAcrossChain_iff]
  let μ_vec : Measure (α → ℝ) := Measure.pi fun i : α ↦ gaussianReal 0 (v i)
  let d_vec : (α → ℝ) → (α → ℝ) → ℝ := fun w w_hat ↦ ∑ i : α, (w i - w_hat i) ^ 2
  let σSq : α → ℝ := fun i ↦ (v i : ℝ)
  have hσ : ∀ i, 0 ≤ σSq i := fun i ↦ (v i).coe_nonneg
  have hfin : ∀ k : Fin K, rateDistortionBits μ_vec d_vec (D k) ≠ ⊤ := fun k ↦ by
    rw [rateDistortionBits_def, rateDistortion_pi_gaussianReal v (hD_pos k)]
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'
  refine ⟨hfin, fun ε hε ↦ ?_⟩
  let R_vec : ℝ → ℝ := fun D' ↦ (rateDistortionBits μ_vec d_vec D').toReal
  have hR_inc_nonneg : ∀ k : Fin K, 0 ≤ kStageIncrementalRate R_vec D k :=
    kStageIncrementalRate_nonneg_of_antitone μ_vec d_vec hD_anti.antitone hfin
  by_cases hsum_pos : 0 < ∑ i : α, σSq i
  · have hnonempty : Nonempty α := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      simp [Finset.univ_eq_empty] at hsum_pos
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let D_wf : α → Fin K → ℝ := fun i k ↦ waterFillDistortion σSq (waterFillLevel σSq (D k)) i
    have hθ_pos : ∀ k : Fin K, 0 < waterFillLevel σSq (D k) := fun k ↦
      waterFillLevel_pos hσ (hD_pos k) hsum_pos
    have hD_wf_sum : ∀ k : Fin K, ∑ i : α, D_wf i k ≤ D k := fun k ↦ by
      by_cases hle : D k ≤ ∑ i : α, σSq i
      · exact (sum_waterFillDistortion_waterFillLevel hσ (hD_pos k).le hle).le
      · have hge := (not_le.mp hle).le
        exact (Finset.sum_congr rfl fun i _ ↦
          waterFillDistortion_waterFillLevel_eq_self hσ hge i).trans_le hge
    have hD_wf_nonneg : ∀ i k, 0 ≤ D_wf i k := fun i k ↦ by
      simp only [D_wf, waterFillDistortion_apply]
      exact le_min (hθ_pos k).le (hσ i)
    let R_comp : α → ℝ → ℝ := fun i D' ↦
      (rateDistortionBits (gaussianReal 0 (v i)) (fun x y ↦ (x - y) ^ 2) D').toReal
    have hR_sum : ∀ k : Fin K, R_vec (D k) = ∑ i : α, R_comp i (D_wf i k) := fun k ↦ by
      rw [show R_vec (D k) = (2⁻¹ * ∑ i : α, posLog (σSq i / D_wf i k)) / Real.log 2 by
        rw [show R_vec (D k) = (rateDistortion μ_vec d_vec (D k)).toReal / Real.log 2 from
            toReal_rateDistortionBits _ _ _,
          rateDistortion_pi_gaussianReal v (hD_pos k),
          ENNReal.toReal_ofReal (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun i _ ↦ posLog_nonneg _))]]
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hvi : v i = 0
      · have h0 : σSq i = 0 := by simp [σSq, hvi]
        dsimp only [R_comp]
        rw [toReal_rateDistortionBits, hvi, rateDistortion_gaussianReal_zero_var]
        simp [h0, posLog_apply]
      · have hvi_pos : 0 < σSq i := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvi)
        have hDi_pos : 0 < D_wf i k := by
          simp only [D_wf, waterFillDistortion_apply]
          exact lt_min (hθ_pos k) hvi_pos
        rw [show R_comp i (D_wf i k) =
            (rateDistortion (gaussianReal 0 (v i)) (fun x y ↦ (x - y) ^ 2) (D_wf i k)).toReal /
              Real.log 2 from toReal_rateDistortionBits _ _ _,
          rateDistortion_gaussianReal 0 (v i) hDi_pos,
          ENNReal.toReal_ofReal (mul_nonneg (by positivity) (posLog_nonneg _))]
    have hR_inc_sum : ∀ k : Fin K,
        kStageIncrementalRate R_vec D k =
          ∑ i : α, kStageIncrementalRate (R_comp i) (D_wf i) k := fun k ↦ by
      simp only [kStageIncrementalRate_def]
      split_ifs with hk
      · rw [hR_sum k, hR_sum ⟨k.1 - 1, _⟩, Finset.sum_sub_distrib]
      · exact hR_sum k
    let ε_comp : Fin K → ℝ := fun k ↦ ε k / (Fintype.card α : ℝ)
    have hε_comp : ∀ k : Fin K, 0 < ε_comp k := fun k ↦ div_pos (hε k) hcard_pos
    have hcomp_codes : ∀ i : α,
        ∃ (Mi : ℕ → Fin K → ℕ) (ci : ∀ n, KStageBlockCode ℝ ℝ K n (Mi n)),
          (∀ n, 1 ≤ n → ∀ k : Fin K, 1 ≤ Mi n k) ∧
          (∀ n, 1 ≤ n → ∀ k : Fin K,
            (Mi n k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) *
              (kStageIncrementalRate (R_comp i) (D_wf i) k + ε_comp k))) ∧
          (∀ k : Fin K,
            Filter.limsup (fun n ↦ kStageBlockDistortion (gaussianReal 0 (v i))
              (fun x y ↦ (x - y) ^ 2) (ci n) k) Filter.atTop ≤ ENNReal.ofReal (D_wf i k)) := by
      intro i
      by_cases hvi : v i = 0
      · let c₀i : ∀ n, KStageBlockCode ℝ ℝ K n (fun _ ↦ 1) := fun _ ↦
          { encode := fun _ _ ↦ 0
            measurable_encode := fun _ ↦ measurable_const
            decode := fun _ _ _ ↦ 0 }
        refine ⟨fun _ _ ↦ 1, c₀i, fun _ _ _ ↦ le_rfl, fun n _ k ↦ ?_, fun k ↦ ?_⟩
        · have hR_zero : ∀ D' : ℝ, R_comp i D' = 0 := fun D' ↦ by
            dsimp only [R_comp]
            rw [toReal_rateDistortionBits, hvi, rateDistortion_gaussianReal_zero_var]
            simp
          have hR0 : kStageIncrementalRate (R_comp i) (D_wf i) k = 0 := by
            rw [kStageIncrementalRate_def]
            split_ifs <;> simp [hR_zero]
          rw [hR0, zero_add, Nat.cast_one]
          exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) (hε_comp k).le)
        · have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
              kStageBlockDistortion (gaussianReal 0 (v i)) (fun x y ↦ (x - y) ^ 2) (c₀i n) k ≤
                ENNReal.ofReal (D_wf i k) := by
            filter_upwards [Filter.eventually_ge_atTop 1] with n hn
            rw [kStageBlockDistortion_def]
            simp only [c₀i, KStageBlockCode.reconstruct_apply, sub_zero]
            rw [lintegral_avg_sq_pi_gaussianReal (v i) hn, hvi, NNReal.coe_zero,
              ENNReal.ofReal_zero]
            exact zero_le
          exact (Filter.limsup_le_limsup hle_ev).trans_eq
            (Filter.limsup_const (ENNReal.ofReal (D_wf i k)))
      · have hvi_pos : 0 < σSq i := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvi)
        exact ((isSuccessivelyRefinableAcrossChain_iff _ _ _).mp
          (gaussianReal_isSuccessivelyRefinableAcrossChain_of_antitone (v i)
            (antitone_waterFillDistortion_waterFillLevel hσ hD_anti.antitone hD_pos i)
            (fun k ↦ by
              simp only [waterFillDistortion_apply]
              exact lt_min (hθ_pos k) hvi_pos))).2 ε_comp hε_comp
    choose Mi ci hMi_pos hMi_le hdist_i using hcomp_codes
    let M : ℕ → Fin K → ℕ := fun n k ↦ ∏ i : α, Mi i n k
    let eIdx : ∀ n k, (∀ i : α, Fin (Mi i n k)) ≃ Fin (M n k) := fun n k ↦
      (Fintype.equivFin _).trans (finCongr (by simp [M]))
    let c : ∀ n, KStageBlockCode (α → ℝ) (α → ℝ) K n (M n) := fun n ↦
      { encode := fun k w ↦ eIdx n k (fun i ↦ (ci i n).encode k (fun t ↦ w t i))
        measurable_encode := fun k ↦
          (measurable_of_countable (eIdx n k)).comp
            (measurable_pi_iff.mpr fun i ↦ ((ci i n).measurable_encode k).comp
              (measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply i).comp (measurable_pi_apply t)))
        decode := fun k idx t i ↦ (ci i n).decode k (fun j ↦ (eIdx n j.1).symm (idx j) i) t }
    refine ⟨M, c, fun n hn k ↦ Finset.one_le_prod fun i _ ↦ hMi_pos i n hn k,
      fun n hn k ↦ ?_, fun k ↦ ?_⟩
    · calc
        (M n k : ℝ) = ∏ i : α, (Mi i n k : ℝ) := Nat.cast_prod _ _
        _ ≤ ∏ i : α, (2 : ℝ) ^ ((n : ℝ) *
              (kStageIncrementalRate (R_comp i) (D_wf i) k + ε_comp k)) := by
              gcongr with i _
              exact hMi_le i n hn k
        _ = (2 : ℝ) ^ (∑ i : α, (n : ℝ) *
              (kStageIncrementalRate (R_comp i) (D_wf i) k + ε_comp k)) :=
              (Real.rpow_sum_of_pos two_pos _ _).symm
        _ = (2 : ℝ) ^ ((n : ℝ) * (kStageIncrementalRate R_vec D k + ε k)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hR_inc_sum k]
              congr 2
              simp [ε_comp, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    · have hdecomp : ∀ n : ℕ,
          kStageBlockDistortion μ_vec d_vec (c n) k =
            ∑ i : α, kStageBlockDistortion (gaussianReal 0 (v i))
              (fun x y ↦ (x - y) ^ 2) (ci i n) k := fun n ↦
        kStageBlockDistortion_pi_coord (fun i ↦ gaussianReal 0 (v i)) (fun i ↦ ci i n) (c n) k
          fun w t i ↦ by simp [c, KStageBlockCode.reconstruct_apply]
      change Filter.limsup (fun n ↦ kStageBlockDistortion μ_vec d_vec (c n) k) Filter.atTop ≤
        ENNReal.ofReal (D k)
      simp_rw [hdecomp]
      calc
        Filter.limsup (fun n ↦ ∑ i : α,
            kStageBlockDistortion (gaussianReal 0 (v i)) (fun x y ↦ (x - y) ^ 2) (ci i n) k)
            Filter.atTop
          ≤ ∑ i : α, Filter.limsup (fun n ↦
              kStageBlockDistortion (gaussianReal 0 (v i)) (fun x y ↦ (x - y) ^ 2) (ci i n) k)
              Filter.atTop := limsup_finset_sum_le_ennreal Finset.univ _
        _ ≤ ∑ i : α, ENNReal.ofReal (D_wf i k) := Finset.sum_le_sum fun i _ ↦ hdist_i i k
        _ = ENNReal.ofReal (∑ i : α, D_wf i k) :=
              (ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hD_wf_nonneg i k)).symm
        _ ≤ ENNReal.ofReal (D k) := ENNReal.ofReal_le_ofReal (hD_wf_sum k)
  · have hsum_zero : ∑ i : α, σSq i = 0 :=
      le_antisymm (not_lt.mp hsum_pos) (Finset.sum_nonneg fun i _ ↦ hσ i)
    have hvi_zero : ∀ i : α, v i = 0 := fun i ↦
      NNReal.coe_injective ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hσ j).mp hsum_zero
        i (Finset.mem_univ i))
    let c₀ : ∀ n, KStageBlockCode (α → ℝ) (α → ℝ) K n (fun _ ↦ 1) := fun _ ↦
      { encode := fun _ _ ↦ 0
        measurable_encode := fun _ ↦ measurable_const
        decode := fun _ _ _ ↦ 0 }
    let c₀s : ∀ n, KStageBlockCode ℝ ℝ K n (fun _ ↦ 1) := fun _ ↦
      { encode := fun _ _ ↦ 0
        measurable_encode := fun _ ↦ measurable_const
        decode := fun _ _ _ ↦ 0 }
    refine ⟨fun _ _ ↦ 1, c₀, fun _ _ _ ↦ le_rfl, fun n _ k ↦ ?_, fun k ↦ ?_⟩
    · simp only [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num)
        (mul_nonneg (Nat.cast_nonneg n) (add_nonneg (hR_inc_nonneg k) (hε k).le))
    · have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
          kStageBlockDistortion μ_vec d_vec (c₀ n) k ≤ ENNReal.ofReal (D k) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        rw [kStageBlockDistortion_pi_coord (fun i ↦ gaussianReal 0 (v i)) (fun _ ↦ c₀s n) (c₀ n) k
          (fun w t i ↦ by simp [c₀, c₀s, KStageBlockCode.reconstruct_apply])]
        have hzero : ∀ i : α,
            kStageBlockDistortion (gaussianReal 0 (v i)) (fun x y : ℝ ↦ (x - y) ^ 2) (c₀s n) k =
              0 := fun i ↦ by
          rw [kStageBlockDistortion_def]
          simp only [c₀s, KStageBlockCode.reconstruct_apply, sub_zero]
          rw [lintegral_avg_sq_pi_gaussianReal (v i) hn, hvi_zero i, NNReal.coe_zero,
            ENNReal.ofReal_zero]
        simp [hzero]
      exact (Filter.limsup_le_limsup hle_ev).trans_eq (Filter.limsup_const (ENNReal.ofReal (D k)))

/-- **Independent Gaussian vector operational `K`-stage successive refinability** across every
strictly decreasing positive distortion chain (Theorem 3). -/
theorem pi_gaussianReal_isVectorSourceSuccessivelyRefinable {α : Type*} [Fintype α]
    (v : α → ℝ≥0) :
    IsVectorSourceSuccessivelyRefinable (Measure.pi fun i : α ↦ gaussianReal 0 (v i))
      (fun w w_hat : α → ℝ ↦ ∑ i : α, (w i - w_hat i) ^ 2) :=
  (isVectorSourceSuccessivelyRefinable_iff _ _).mpr fun _ _ hD_anti hD_pos ↦
    pi_gaussianReal_isSuccessivelyRefinableAcrossChain v hD_anti hD_pos

/-- **Independent Gaussian vector operational two-stage successive refinability** (Theorem 3). -/
theorem pi_gaussianReal_isGeneralSourceSuccessivelyRefinable {α : Type*} [Fintype α]
    (v : α → ℝ≥0) :
    IsGeneralSourceSuccessivelyRefinable (Measure.pi fun i : α ↦ gaussianReal 0 (v i))
      (fun w w_hat : α → ℝ ↦ ∑ i : α, (w i - w_hat i) ^ 2) :=
  isGeneralSourceSuccessivelyRefinable_of_isVectorSourceSuccessivelyRefinable
    (pi_gaussianReal_isVectorSourceSuccessivelyRefinable v)

/-! ### Part 3: Measurable-Equivalence Transport & Correlated Multivariate Gaussian SR -/

/-- Operational `K`-stage successive refinability pulls back along any measurable equivalences
`eW : W₁ ≃ᵐ W₂` and `eH : W_hat₁ ≃ᵐ W_hat₂` preserving the measurable distortion function. -/
theorem isSuccessivelyRefinableAcrossChain_of_measurableEquiv
    {W₁ W₂ W_hat₁ W_hat₂ : Type*}
    [MeasurableSpace W₁] [MeasurableSpace W₂]
    [MeasurableSpace W_hat₁] [MeasurableSpace W_hat₂]
    {μ : Measure W₁} [IsProbabilityMeasure μ]
    {d₁ : W₁ → W_hat₁ → ℝ} {d₂ : W₂ → W_hat₂ → ℝ}
    (eW : W₁ ≃ᵐ W₂) (eH : W_hat₁ ≃ᵐ W_hat₂)
    (hd₁ : Measurable (Function.uncurry d₁))
    (hd : ∀ x y, d₂ (eW x) (eH y) = d₁ x y)
    {K : ℕ} {D : Fin K → ℝ}
    (h : IsSuccessivelyRefinableAcrossChain (μ.map eW) d₂ D) :
    IsSuccessivelyRefinableAcrossChain μ d₁ D := by
  rw [isSuccessivelyRefinableAcrossChain_iff] at h ⊢
  have hRD : ∀ D' : ℝ, rateDistortionBits (μ.map eW) d₂ D' = rateDistortionBits μ d₁ D' :=
    fun D' ↦ by
      rw [rateDistortionBits_def, rateDistortionBits_def,
        rateDistortion_map μ eW eH d₁ hd₁ d₂ hd D']
  have hd₂ : Measurable (Function.uncurry d₂) := by
    have hcomp : Function.uncurry d₂ = Function.uncurry d₁ ∘ Prod.map eW.symm eH.symm := by
      ext ⟨x, y⟩; simpa using hd (eW.symm x) (eH.symm y)
    rw [hcomp]
    exact hd₁.comp (eW.symm.measurable.prodMap eH.symm.measurable)
  refine ⟨fun k ↦ (hRD (D k)) ▸ h.1 k, fun ε hε ↦ ?_⟩
  rcases h.2 ε hε with ⟨M, c₂, hpos, hM, hdist⟩
  let c₁ : ∀ n, KStageBlockCode W₁ W_hat₁ K n (M n) := fun n ↦
    { encode := fun k w ↦ (c₂ n).encode k (fun t ↦ eW (w t))
      measurable_encode := fun k ↦ ((c₂ n).measurable_encode k).comp
        (measurable_pi_iff.mpr fun t ↦ eW.measurable.comp (measurable_pi_apply t))
      decode := fun k idx t ↦ eH.symm ((c₂ n).decode k idx t) }
  have hdist_eq : ∀ n k,
      kStageBlockDistortion μ d₁ (c₁ n) k = kStageBlockDistortion (μ.map eW) d₂ (c₂ n) k := by
    intro n k
    let φ : (Fin n → W₁) → (Fin n → W₂) := fun w t ↦ eW (w t)
    have hφ_meas : Measurable φ :=
      measurable_pi_iff.mpr fun t ↦ eW.measurable.comp (measurable_pi_apply t)
    have hφ_map : (Measure.pi fun _ : Fin n ↦ μ).map φ = Measure.pi fun _ : Fin n ↦ μ.map eW :=
      Measure.pi_map_pi (fun _ ↦ eW.measurable.aemeasurable)
    have hmeas_g : Measurable (fun u : Fin n → W₂ ↦
        ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (u t) ((c₂ n).reconstruct k u t))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
        hd₂.comp ((measurable_pi_apply t).prodMk
          ((measurable_pi_apply t).comp ((c₂ n).measurable_reconstruct k)))))
    rw [kStageBlockDistortion_def, kStageBlockDistortion_def, ← hφ_map,
      lintegral_map hmeas_g hφ_meas]
    refine lintegral_congr fun w ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simpa [c₁, φ, KStageBlockCode.reconstruct_apply] using
      (hd (w t) (eH.symm ((c₂ n).reconstruct k (fun s ↦ eW (w s)) t))).symm
  refine ⟨M, c₁, hpos, fun n hn k ↦ ?_, fun k ↦ by simpa [hdist_eq] using hdist k⟩
  simpa [hRD] using hM n hn k

/-- Operational `K`-stage successive refinability across all strictly decreasing positive distortion
chains pulls back along distortion-preserving measurable equivalences. -/
theorem isVectorSourceSuccessivelyRefinable_of_measurableEquiv
    {W₁ W₂ W_hat₁ W_hat₂ : Type*}
    [MeasurableSpace W₁] [MeasurableSpace W₂]
    [MeasurableSpace W_hat₁] [MeasurableSpace W_hat₂]
    {μ : Measure W₁} [IsProbabilityMeasure μ]
    {d₁ : W₁ → W_hat₁ → ℝ} {d₂ : W₂ → W_hat₂ → ℝ}
    (eW : W₁ ≃ᵐ W₂) (eH : W_hat₁ ≃ᵐ W_hat₂)
    (hd₁ : Measurable (Function.uncurry d₁))
    (hd : ∀ x y, d₂ (eW x) (eH y) = d₁ x y)
    (h : IsVectorSourceSuccessivelyRefinable (μ.map eW) d₂) :
    IsVectorSourceSuccessivelyRefinable μ d₁ :=
  (isVectorSourceSuccessivelyRefinable_iff _ _).mpr fun K D hD_anti hD_pos ↦
    isSuccessivelyRefinableAcrossChain_of_measurableEquiv eW eH hd₁ hd
      ((isVectorSourceSuccessivelyRefinable_iff _ _).mp h K D hD_anti hD_pos)

private lemma eigenvectorBasis_repr_eq_transpose_toEuclideanLin' {α : Type*} [Fintype α]
    [DecidableEq α] {S : Matrix α α ℝ} (hS : S.IsHermitian) (x : EuclideanSpace ℝ α) :
    hS.eigenvectorBasis.repr x = (hS.eigenvectorUnitary : Matrix α α ℝ)ᵀ.toEuclideanLin x := by
  ext i; rw [hS.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, star_trivial, hS.eigenvectorUnitary_apply]
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

/-- **Correlated multivariate Gaussian operational `K`-stage successive refinability**
(Theorem 5 Part 1): any zero-mean multivariate Gaussian with positive
semidefinite covariance `S` is operationally `K`-stage successively refinable under squared
Euclidean distortion along every strictly decreasing positive distortion chain `D`. -/
theorem multivariateGaussian_isSuccessivelyRefinableAcrossChain
    {α : Type*} [Fintype α] [DecidableEq α]
    {S : Matrix α α ℝ} (hS : S.PosSemidef)
    {K : ℕ} {D : Fin K → ℝ} (hD_anti : StrictAnti D) (hD_pos : ∀ k : Fin K, 0 < D k) :
    IsSuccessivelyRefinableAcrossChain (multivariateGaussian (0 : EuclideanSpace ℝ α) S)
      squaredEuclideanDistortion D := by
  let U : Matrix α α ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix α α ℝ)
  let eRot : EuclideanSpace ℝ α ≃ᵐ EuclideanSpace ℝ α :=
    hS.isHermitian.eigenvectorBasis.repr.toMeasurableEquiv
  let eAll : EuclideanSpace ℝ α ≃ᵐ (α → ℝ) := eRot.trans (euclideanToPiMeasurableEquiv α)
  have hdiag : Uᵀ * S * U = Matrix.diagonal hS.isHermitian.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ α) hS Uᵀ 0
  simp only [map_zero, add_zero, Matrix.transpose_transpose, hdiag] at haff
  have hall_map : (multivariateGaussian (0 : EuclideanSpace ℝ α) S).map eAll =
      Measure.pi fun i : α ↦ gaussianReal 0 (Real.toNNReal (hS.isHermitian.eigenvalues i)) := by
    change (multivariateGaussian (0 : EuclideanSpace ℝ α) S).map
      ((euclideanToPiMeasurableEquiv α) ∘ eRot) = _
    rw [← Measure.map_map (euclideanToPiMeasurableEquiv α).measurable eRot.measurable,
      show (eRot : EuclideanSpace ℝ α → EuclideanSpace ℝ α) =
          fun x ↦ Uᵀ.toEuclideanLin x from funext fun x ↦
        eigenvectorBasis_repr_eq_transpose_toEuclideanLin' hS.isHermitian x,
      haff, map_toLp_pi_gaussianReal' _ hS.eigenvalues_nonneg,
      Measure.map_map (euclideanToPiMeasurableEquiv α).measurable (by fun_prop),
      show ((euclideanToPiMeasurableEquiv α : EuclideanSpace ℝ α → (α → ℝ)) ∘ WithLp.toLp 2) = id by
        ext x i; rfl,
      Measure.map_id]
  have hd : ∀ x y : EuclideanSpace ℝ α,
      ∑ i : α, (eAll x i - eAll y i) ^ 2 = squaredEuclideanDistortion x y := fun x y ↦ by
    change ∑ i : α, (hS.isHermitian.eigenvectorBasis.repr x i -
      hS.isHermitian.eigenvectorBasis.repr y i) ^ 2 = squaredEuclideanDistortion x y
    rw [← squaredEuclideanDistortion_euclideanSpace, squaredEuclideanDistortion_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, squaredEuclideanDistortion_apply]
  refine isSuccessivelyRefinableAcrossChain_of_measurableEquiv
    (d₂ := fun x y : α → ℝ ↦ ∑ i : α, (x i - y i) ^ 2) eAll eAll
    measurable_squaredEuclideanDistortion hd ?_
  rw [hall_map]
  exact pi_gaussianReal_isSuccessivelyRefinableAcrossChain
    (fun i ↦ Real.toNNReal (hS.isHermitian.eigenvalues i)) hD_anti hD_pos

/-- **Correlated multivariate Gaussian operational `K`-stage successive refinability** across every
strictly decreasing positive distortion chain (Theorem 5 Part 1). -/
theorem multivariateGaussian_isVectorSourceSuccessivelyRefinable
    {α : Type*} [Fintype α] [DecidableEq α]
    {S : Matrix α α ℝ} (hS : S.PosSemidef) :
    IsVectorSourceSuccessivelyRefinable (multivariateGaussian (0 : EuclideanSpace ℝ α) S)
      squaredEuclideanDistortion :=
  (isVectorSourceSuccessivelyRefinable_iff _ _).mpr fun _ _ hD_anti hD_pos ↦
    multivariateGaussian_isSuccessivelyRefinableAcrossChain hS hD_anti hD_pos

/-- **Correlated multivariate Gaussian operational two-stage successive refinability**
(Theorem 5 Part 1). -/
theorem multivariateGaussian_isGeneralSourceSuccessivelyRefinable
    {α : Type*} [Fintype α] [DecidableEq α]
    {S : Matrix α α ℝ} (hS : S.PosSemidef) :
    IsGeneralSourceSuccessivelyRefinable (multivariateGaussian (0 : EuclideanSpace ℝ α) S)
      squaredEuclideanDistortion :=
  isGeneralSourceSuccessivelyRefinable_of_isVectorSourceSuccessivelyRefinable
    (multivariateGaussian_isVectorSourceSuccessivelyRefinable hS)

end Papers.arxiv_2606_12876
