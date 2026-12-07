module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifeng Zhang, Peng Ding, Wen Zhou, Haonan
   Wang, "With random regressors, least squares inference is robust to correlated errors with
   unknown correlation structure", arXiv:2410.05567, https://arxiv.org/abs/2410.05567v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05567.LinearRegression
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2410_05567.SubgaussianConcentration
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Quadratic Error Asymptotics, Lyapunov Triangular CLT, and Cramér--Wold Device

Formalizes `arXiv:2410.05567v1` (`ArxivVersionFinal.tex`):
- `lyapunov_triangular_clt`, `exists_rademacher_lyapunov_lim_lt_top_not_gaussian`:
  repaired Lemma S.3 (lines 1680--1688) and Rademacher counterexample showing `< ∞` fails.
- `cramerWold_euclideanSpace`: Cramér--Wold device (Lemma S.4, lines 1690--1694).
- `tendstoInDistribution_errorQuadStat_of_eig`,
  `RegularityConditions.tendstoInDistribution_errorQuadStat_of_eig`: Appendix Lemma A.2(b)
  (lines 1175--1183, 1494--1646).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

section LyapunovAndCramerWold

/-- **Repaired Lemma S.3 (Lyapunov triangular CLT)**: row-wise independent centered `ξ n i`
(`i < r n`) with `s n ^ 2 = ∑ i < r n, E[ξ n i ^ 2] > 0` and vanishing `(2 + η)`-Lyapunov ratio
(`η > 0`) converge in distribution after scaling by `(s n)⁻¹` to `gaussianReal 0 1`. -/
theorem lyapunov_triangular_clt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {r : ℕ → ℕ}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {s : ℕ → ℝ} {Z : Ω' → ℝ} {η : ℝ} (hη : 0 < η)
    (hs_pos : ∀ n, 0 < s n) (hmeas : ∀ n, ∀ i < r n, AEStronglyMeasurable (ξ n i) (P n))
    (hint : ∀ n, ∀ i < r n, Integrable (fun ω ↦ |ξ n i ω| ^ (2 + η)) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (r n)).restrict (ξ n)) (P n))
    (hmean : ∀ n, ∀ i < r n, ∫ ω, ξ n i ω ∂(P n) = 0)
    (hs_sq : ∀ n, s n ^ 2 = ∑ i ∈ Finset.range (r n), ∫ ω, ξ n i ω ^ 2 ∂(P n))
    (hlyap : Tendsto (fun n ↦ (s n) ^ (-(2 + η)) *
        ∑ i ∈ Finset.range (r n), ∫ ω, |ξ n i ω| ^ (2 + η) ∂(P n)) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ (s n)⁻¹ * ∑ i ∈ Finset.range (r n), ξ n i ω)
      atTop Z P P' := by
  let X : (n : ℕ) → ℕ → Ω n → ℝ := fun n i ω ↦ (s n)⁻¹ * ξ n i ω
  have hX_rpow n i ω : |X n i ω| ^ (2 + η) = s n ^ (-(2 + η)) * |ξ n i ω| ^ (2 + η) := by
    have hs := (hs_pos n).le
    rw [show X n i ω = (s n)⁻¹ * ξ n i ω from rfl, abs_mul, abs_inv, abs_of_pos (hs_pos n),
      Real.mul_rpow (inv_nonneg.mpr hs) (abs_nonneg _), Real.inv_rpow hs, ← Real.rpow_neg hs]
  have hX_var : Tendsto (fun n ↦ ∑ i ∈ Finset.range (r n), ∫ ω, X n i ω ^ 2 ∂(P n))
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := tendsto_const_nhds.congr fun n ↦ by
    simp_rw [X, mul_pow, integral_const_mul, ← Finset.mul_sum, ← hs_sq n, inv_pow,
      inv_mul_cancel₀ (sq_pos_of_pos (hs_pos n)).ne', NNReal.coe_one]
  rw [show (fun n ω ↦ (s n)⁻¹ * ∑ i ∈ Finset.range (r n), ξ n i ω) =
      fun n ω ↦ ∑ i ∈ Finset.range (r n), X n i ω from funext₂ fun _ _ ↦ Finset.mul_sum _ _ _]
  exact ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov hη
    (fun n i hi ↦ (hmeas n i hi).const_mul (s n)⁻¹)
    (fun n i hi ↦ by simp_rw [hX_rpow]; exact (hint n i hi).const_mul _)
    (hlyap.congr fun n ↦ by simp_rw [hX_rpow, integral_const_mul, ← Finset.mul_sum])
    (fun n ↦ (hindep n).comp (fun _ y ↦ (s n)⁻¹ * y) (fun _ ↦ by fun_prop))
    (fun n i hi ↦ by simp [X, integral_const_mul, hmean n i hi]) hX_var hZ

/-- **Erratum counterexample for Lemma S.3**: with `r n = 1`, `η = 1`, and one Rademacher
summand, the Lyapunov ratio tends to `1 < ∞` while the sum does not converge to `gaussianReal 0 1`.
-/
theorem exists_rademacher_lyapunov_lim_lt_top_not_gaussian :
    ∃ (r : ℕ → ℕ) (ξ : (n : ℕ) → ℕ → ℝ → ℝ) (s : ℕ → ℝ) (η L : ℝ),
      0 < η ∧ (∀ n, 0 < r n) ∧ (∀ n, 0 < s n) ∧
      (∀ n, ∀ i < r n, AEStronglyMeasurable (ξ n i) TauCeti.Probability.rademacherMeasure) ∧
      (∀ n, ∀ i < r n, Integrable (fun x ↦ |ξ n i x| ^ (2 + η))
        TauCeti.Probability.rademacherMeasure) ∧
      (∀ n, iIndepFun ((Finset.range (r n)).restrict (ξ n))
        TauCeti.Probability.rademacherMeasure) ∧
      (∀ n, ∀ i < r n, ∫ x, ξ n i x ∂TauCeti.Probability.rademacherMeasure = 0) ∧
      (∀ n, s n ^ 2 = ∑ i ∈ Finset.range (r n),
        ∫ x, ξ n i x ^ 2 ∂TauCeti.Probability.rademacherMeasure) ∧
      Tendsto (fun n ↦ (s n) ^ (-(2 + η)) * ∑ i ∈ Finset.range (r n),
          ∫ x, |ξ n i x| ^ (2 + η) ∂TauCeti.Probability.rademacherMeasure) atTop (𝓝 L) ∧
      ((L : EReal) < ⊤) ∧
      ¬ TendstoInDistribution (fun n x ↦ (s n)⁻¹ * ∑ i ∈ Finset.range (r n), ξ n i x)
        atTop (id : ℝ → ℝ) (fun _ ↦ TauCeti.Probability.rademacherMeasure) (gaussianReal 0 1) := by
  refine ⟨fun _ ↦ 1, fun _ _ x ↦ x, fun _ ↦ 1, 1, 1, zero_lt_one,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ _ _ ↦ aemeasurable_id.aestronglyMeasurable,
    fun _ _ _ ↦ TauCeti.Probability.integrable_rademacherMeasure _, fun _ ↦ ?_,
    fun _ _ _ ↦ TauCeti.Probability.integral_id_rademacherMeasure,
    fun _ ↦ by simp [TauCeti.Probability.integral_rademacherMeasure]; norm_num,
    tendsto_const_nhds.congr fun _ ↦ by
      simp [TauCeti.Probability.integral_rademacherMeasure]; norm_num,
    EReal.coe_lt_top 1, fun h ↦ ?_⟩
  · refine (iIndepFun.of_subsingleton (f := fun (_ : Fin 1) (x : ℝ) ↦ x)
      (μ := TauCeti.Probability.rademacherMeasure)).precomp (g := fun _ ↦ (0 : Fin 1))
      fun a b _ ↦ Subtype.ext ((Nat.lt_one_iff.mp (Finset.mem_range.mp a.2)).trans
        (Nat.lt_one_iff.mp (Finset.mem_range.mp b.2)).symm)
  · rw [show (fun (_ : ℕ) (x : ℝ) ↦ (1 : ℝ)⁻¹ * ∑ _i ∈ Finset.range 1, x) = fun _ ↦ id from by
      ext _ x; simp] at h
    have hcf := h.tendsto_charFun Real.pi; simp only [Measure.map_id] at hcf
    have hpi := tendsto_nhds_unique hcf tendsto_const_nhds
    rw [TauCeti.Probability.charFun_rademacherMeasure, Real.cos_pi,
      ProbabilityTheory.charFun_gaussianReal] at hpi
    have hre := congrArg Complex.re hpi
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, one_mul,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.neg_re, Complex.one_re] at hre
    rw [show -((Real.pi : ℂ) ^ 2 / 2) = ((-(Real.pi ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_ofReal_re] at hre
    linarith [Real.exp_pos (-(Real.pi ^ 2 / 2))]

/-- Shared-carrier counterexample to the literal `< ∞` Lyapunov condition in Lemma S.3
(`\label{lemma: Lyapounov triangle CLT}`, `ArxivVersionFinal.tex:L1680-1688`): a single Rademacher
summand has Lyapunov limit `1 < ∞` yet fails to converge in distribution to `gaussianReal 0 1`. -/
theorem counterexample_lyapunov_lim_lt_top :
    ∃ (r : ℕ → ℕ) (ξ : (n : ℕ) → ℕ → ℝ → ℝ) (s : ℕ → ℝ) (η L : ℝ),
      0 < η ∧ (∀ n, 0 < r n) ∧ (∀ n, 0 < s n) ∧
      (∀ n, ∀ i < r n, AEStronglyMeasurable (ξ n i) TauCeti.Probability.rademacherMeasure) ∧
      (∀ n, ∀ i < r n, Integrable (fun x ↦ |ξ n i x| ^ (2 + η))
        TauCeti.Probability.rademacherMeasure) ∧
      (∀ n, iIndepFun ((Finset.range (r n)).restrict (ξ n))
        TauCeti.Probability.rademacherMeasure) ∧
      (∀ n, ∀ i < r n, ∫ x, ξ n i x ∂TauCeti.Probability.rademacherMeasure = 0) ∧
      (∀ n, s n ^ 2 = ∑ i ∈ Finset.range (r n),
        ∫ x, ξ n i x ^ 2 ∂TauCeti.Probability.rademacherMeasure) ∧
      Tendsto (fun n ↦ (s n) ^ (-(2 + η)) * ∑ i ∈ Finset.range (r n),
          ∫ x, |ξ n i x| ^ (2 + η) ∂TauCeti.Probability.rademacherMeasure) atTop (𝓝 L) ∧
      ((L : EReal) < ⊤) ∧
      ¬ TendstoInDistribution (fun n x ↦ (s n)⁻¹ * ∑ i ∈ Finset.range (r n), ξ n i x)
        atTop (id : ℝ → ℝ) (fun _ ↦ TauCeti.Probability.rademacherMeasure) (gaussianReal 0 1) :=
  exists_rademacher_lyapunov_lim_lt_top_not_gaussian

/-- **Lemma S.4 (Cramér--Wold theorem)**: convergence in distribution on `EuclideanSpace ℝ (Fin K)`
is equivalent to convergence in distribution of all linear projections `b ⬝ᵥ (·).ofLp`. -/
theorem cramerWold_euclideanSpace {K : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin K)} {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z P P' ↔
      ∀ b : Fin K → ℝ, TendstoInDistribution (fun n ω ↦ b ⬝ᵥ (X n ω).ofLp) atTop
        (fun ω' ↦ b ⬝ᵥ (Z ω').ofLp) P P' := by
  rw [MeasureTheory.tendstoInDistribution_iff_forall_inner hX hZ]
  have hinner (x : EuclideanSpace ℝ (Fin K)) (b : Fin K → ℝ) :
      ⟪x, WithLp.toLp 2 b⟫ = b ⬝ᵥ x.ofLp := by simp [PiLp.inner_apply, dotProduct]
  exact ⟨fun h b ↦ by simpa only [hinner] using h (WithLp.toLp 2 b),
    fun h u ↦ by simpa only [← hinner, WithLp.toLp_ofLp] using h u.ofLp⟩

end LyapunovAndCramerWold

section AppendixA2Helpers

private lemma integral_sq_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_aem : AEStronglyMeasurable f P)
    (hf_mean : ∫ ω, f ω ∂P = 0) (hf_var : Var[f; P] = 1) :
    MemLp f 2 P ∧ ∫ ω, f ω ^ 2 ∂P = 1 := by
  have hm := ProbabilityTheory.memLp_two_of_variance_ne_zero hf_aem (by rw [hf_var]; norm_num)
  have hv := ProbabilityTheory.variance_eq_sub hm
  rw [hf_var, hf_mean, zero_pow two_ne_zero, sub_zero] at hv
  exact ⟨hm, by simpa [Pi.pow_apply] using hv.symm⟩

private lemma integral_sq_sum_mul_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : Ω → Fin n → ℝ} (hw_aem : AEMeasurable w P)
    (hw_indep : iIndepFun (fun i ω ↦ w ω i) P) (hw_mean : ∀ i : Fin n, ∫ ω, w ω i ∂P = 0)
    (hw_var : ∀ i : Fin n, Var[fun ω ↦ w ω i; P] = 1) (a : Fin n → ℝ) :
    Integrable (fun ω ↦ (∑ i : Fin n, a i * w ω i) ^ 2) P ∧
      ∫ ω, (∑ i : Fin n, a i * w ω i) ^ 2 ∂P = ∑ i : Fin n, a i ^ 2 := by
  let X : Fin n → Ω → ℝ := fun i ω ↦ a i * w ω i
  have hm i : MemLp (X i) 2 P := (integral_sq_eq_one
    ((measurable_pi_apply i).comp_aemeasurable hw_aem).aestronglyMeasurable
    (hw_mean i) (hw_var i)).1.const_mul (a i)
  have hsum : MemLp (∑ i : Fin n, X i) 2 P := by
    simpa only [Finset.sum_fn] using memLp_finsetSum Finset.univ fun i _ ↦ hm i
  refine ⟨by simpa only [X, Finset.sum_apply] using hsum.integrable_sq, ?_⟩
  have hv := variance_eq_sub hsum
  rw [show ∫ ω, (∑ i : Fin n, X i) ω ∂P = 0 by simp [X, integral_finsetSum Finset.univ
    fun i _ ↦ (hm i).integrable one_le_two, integral_const_mul, hw_mean],
    zero_pow two_ne_zero, sub_zero] at hv
  rw [show (fun ω ↦ (∑ i, a i * w ω i) ^ 2) = fun ω ↦ ((∑ i, X i) ^ 2) ω from
      funext fun ω ↦ by simp [X],
    ← hv, IndepFun.variance_sum (fun i _ ↦ hm i) fun i _ j _ hij ↦
      (hw_indep.indepFun hij).comp (by fun_prop) (by fun_prop)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [X, variance_const_mul, hw_var i]

private noncomputable def eigIdx (n : ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))

section EigMat

variable {n K : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)

private noncomputable def eigVal (r : Fin n) : ℝ :=
  Matrix.IsHermitian.eigenvalues₀ hV.isHermitian (finCongr (Fintype.card_fin n).symm r)

private noncomputable def eigVec (r : Fin n) : Fin n → ℝ :=
  ⇑(Matrix.IsHermitian.eigenvectorBasis hV.isHermitian (eigIdx n r))

private noncomputable def eigMat (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let U : Matrix (Fin n) (Fin n) ℝ := hV.isHermitian.eigenvectorUnitary
  U * Matrix.diagonal (d ∘ (eigIdx n).symm) * Uᵀ

private noncomputable def eigTail (K : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  eigMat hV (fun r ↦ if K ≤ (r : ℕ) then eigVal hV r else 0)

private lemma eigVal_pos (r : Fin n) : 0 < eigVal hV r := by
  rw [← show hV.isHermitian.eigenvalues (eigIdx n r) = eigVal hV r by
    simp [Matrix.IsHermitian.eigenvalues, eigVal, eigIdx]]; exact hV.eigenvalues_pos _

private lemma eigVal_antitone : Antitone (eigVal hV) :=
  fun _ _ h ↦ Matrix.IsHermitian.eigenvalues₀_antitone hV.isHermitian h

private lemma eigU_orth :
    (hV.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (hV.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hV.isHermitian.eigenvectorUnitary

private lemma eigVec_dotProduct (r s : Fin n) :
    eigVec hV r ⬝ᵥ eigVec hV s = if r = s then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hV.isHermitian.eigenvectorBasis.orthonormal
    (eigIdx n s) (eigIdx n r)
  simpa [eigVec, PiLp.inner_apply, dotProduct, eq_comm, (eigIdx n).injective.eq_iff] using h

private lemma eigMat_eq_V : eigMat hV (eigVal hV) = V := by
  have hVH := hV.isHermitian; have hsp := hVH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, show hVH.eigenvalues = (eigVal hV) ∘ (eigIdx n).symm from
    funext fun j ↦ by simp [Matrix.IsHermitian.eigenvalues, eigVal, eigIdx]] at hsp
  simpa [eigMat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hsp.symm

private lemma eigMat_dotProduct_mulVec (d x : Fin n → ℝ) :
    x ⬝ᵥ (eigMat hV d *ᵥ x) = ∑ r : Fin n, d r * (x ⬝ᵥ eigVec hV r) ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hV.isHermitian.eigenvectorUnitary
  change x ⬝ᵥ ((U * Matrix.diagonal (d ∘ (eigIdx n).symm) * Uᵀ) *ᵥ x) = _
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct, ← (eigIdx n).sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmul : (Uᵀ *ᵥ x) (eigIdx n r) = x ⬝ᵥ eigVec hV r := by
    simp [U, Matrix.mulVec, dotProduct, Matrix.IsHermitian.eigenvectorUnitary_apply, eigVec,
      mul_comm]
  simp only [Matrix.mulVec_diagonal, Function.comp_apply, Equiv.symm_apply_apply, hmul]; ring

private lemma eigMat_trace (d : Fin n → ℝ) : (eigMat hV d).trace = ∑ r : Fin n, d r := by
  dsimp only [eigMat]; rw [Matrix.trace_mul_cycle, eigU_orth hV, Matrix.one_mul,
    Matrix.trace_diagonal, ← (eigIdx n).sum_comp]; simp

private lemma eigMat_frob_eq (d : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (eigMat hV d i j) ^ 2 = ∑ r : Fin n, d r ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hV.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal (d ∘ (eigIdx n).symm)
  have hsq : (eigMat hV d)ᵀ * eigMat hV d = eigMat hV (fun r ↦ d r ^ 2) := by
    calc (U * D * Uᵀ)ᵀ * (U * D * Uᵀ)
        = U * (D * ((Uᵀ * U) * D)) * Uᵀ := by simp [Matrix.mul_assoc, D]
      _ = eigMat hV (fun r ↦ d r ^ 2) := by
          rw [eigU_orth hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          dsimp only [eigMat, U, D]; simp_rw [← sq]; rfl
  rw [← eigMat_trace hV (fun r ↦ d r ^ 2), ← hsq, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, sq]

private lemma eigMat_spectralNorm_le {d : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ r, d r ^ 2 ≤ C ^ 2) : Matrix.spectralNorm (eigMat hV d) ≤ C := by
  let U : Matrix (Fin n) (Fin n) ℝ := hV.isHermitian.eigenvectorUnitary
  have hU : U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr (eigU_orth hV)
  rw [eigMat, hU.spectralNorm_mul_transpose_right, hU.spectralNorm_mul_left]
  refine (Matrix.spectralNorm_le_iff hC).mpr fun x ↦
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (norm_nonneg x)) ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change ((Matrix.diagonal (d ∘ (eigIdx n).symm) *ᵥ x.ofLp) j) ^ 2 ≤ C ^ 2 * x.ofLp j ^ 2
  rw [Matrix.mulVec_diagonal, Function.comp_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right (hd _) (sq_nonneg _)

private lemma sum_lt_eq_fin (hKn : K ≤ n) (f : Fin n → ℝ) :
    (∑ r : Fin n, if (r : ℕ) < K then f r else 0) =
      ∑ k : Fin K, f ⟨k.1, lt_of_lt_of_le k.isLt hKn⟩ := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.isLt hKn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩) (fun _ _ ↦ rfl)

private lemma eigTail_split (hKn : K ≤ n) (x : Fin n → ℝ) :
    x ⬝ᵥ (V *ᵥ x) = (∑ k : Fin K, eigVal hV ⟨k.1, lt_of_lt_of_le k.isLt hKn⟩ *
        (x ⬝ᵥ eigVec hV ⟨k.1, lt_of_lt_of_le k.isLt hKn⟩) ^ 2) + x ⬝ᵥ (eigTail hV K *ᵥ x) := by
  conv_lhs => rw [← eigMat_eq_V hV]
  rw [eigMat_dotProduct_mulVec, eigTail, eigMat_dotProduct_mulVec,
    ← sum_lt_eq_fin hKn (fun r ↦ eigVal hV r * (x ⬝ᵥ eigVec hV r) ^ 2), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by by_cases hr : (r : ℕ) < K <;> simp [hr, Nat.le_of_not_lt]

private lemma eigVec_sq_le_diag_div (hK : 1 ≤ K) (hKn : K ≤ n) {C_diag : ℝ}
    (hdiag : ∀ i : Fin n, V i i ≤ C_diag) (i : Fin n) (k : Fin K) :
    eigVec hV ⟨k.1, lt_of_lt_of_le k.isLt hKn⟩ i ^ 2 ≤
      C_diag / eigVal hV ⟨K - 1, lt_of_lt_of_le (by omega) hKn⟩ := by
  have hVii : V i i = ∑ r : Fin n, eigVal hV r * eigVec hV r i ^ 2 := by
    have h := eigMat_dotProduct_mulVec hV (eigVal hV) (basisVec n i)
    rw [eigMat_eq_V, basisVec_dotProduct_matrix_mulVec_basisVec] at h
    simpa only [dotProduct_basisVec_left] using h
  have hsingle : eigVal hV ⟨k.1, lt_of_lt_of_le k.isLt hKn⟩ *
      eigVec hV ⟨k.1, lt_of_lt_of_le k.isLt hKn⟩ i ^ 2 ≤ C_diag :=
    (Finset.single_le_sum (fun r _ ↦ mul_nonneg (eigVal_pos hV r).le (sq_nonneg _))
      (Finset.mem_univ (⟨k.1, lt_of_lt_of_le k.isLt hKn⟩ : Fin n))).trans_eq hVii.symm |>.trans
      (hdiag i)
  have hC_nn : 0 ≤ C_diag := hsingle.trans' (mul_nonneg (eigVal_pos hV _).le (sq_nonneg _))
  exact ((le_div_iff₀ (eigVal_pos hV _)).2 (by rw [mul_comm]; exact hsingle)).trans
    (div_le_div_of_nonneg_left hC_nn (eigVal_pos hV ⟨K - 1, lt_of_lt_of_le (by omega) hKn⟩)
      (eigVal_antitone hV (by rw [Fin.le_def]; dsimp; have := k.isLt; omega)))

private lemma eigTail_trace (hKn : K ≤ n) :
    (eigTail hV K).trace = V.trace - ∑ k : Fin K, eigVal hV ⟨k.1, lt_of_lt_of_le k.isLt hKn⟩ := by
  rw [eigTail, eigMat_trace hV, show V.trace = ∑ r : Fin n, eigVal hV r from by
    conv_lhs => rw [← eigMat_eq_V hV]; exact eigMat_trace hV _, ← sum_lt_eq_fin hKn,
    eq_sub_iff_add_eq', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by by_cases hr : (r : ℕ) < K <;> simp [hr, Nat.le_of_not_lt]

private lemma eigTail_props (hK_lt : K < n) :
    eigTail hV K ≠ 0 ∧ 0 < ∑ i : Fin n, ∑ j : Fin n, eigTail hV K i j ^ 2 ∧
      ∑ i : Fin n, ∑ j : Fin n, eigTail hV K i j ^ 2 ≤ eigVal hV ⟨K, hK_lt⟩ * V.trace ∧
      Matrix.spectralNorm (eigTail hV K) ≤ eigVal hV ⟨K, hK_lt⟩ := by
  have hlam := eigVal_pos hV ⟨K, hK_lt⟩
  have hfrob_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, eigTail hV K i j ^ 2 := by
    rw [eigTail, eigMat_frob_eq]
    have hle := Finset.single_le_sum
      (f := fun r : Fin n ↦ (if K ≤ (r : ℕ) then eigVal hV r else 0) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨K, hK_lt⟩ : Fin n))
    exact lt_of_lt_of_le (sq_pos_of_pos hlam) (by simpa using hle)
  refine ⟨fun h0 ↦ by simp [h0] at hfrob_pos, hfrob_pos, ?_,
      eigMat_spectralNorm_le hV hlam.le fun r ↦ ?_⟩
  · have htr_le : ∑ r : Fin n, (if K ≤ (r : ℕ) then eigVal hV r else 0) ≤ V.trace := by
      conv_rhs => rw [← eigMat_eq_V hV, eigMat_trace]
      exact Finset.sum_le_sum fun r _ ↦ by
        split_ifs <;> [exact le_rfl; exact (eigVal_pos hV r).le]
    have hle_sum : ∑ r : Fin n, (if K ≤ (r : ℕ) then eigVal hV r else 0) ^ 2 ≤
        eigVal hV ⟨K, hK_lt⟩ * ∑ r : Fin n, (if K ≤ (r : ℕ) then eigVal hV r else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
      split_ifs with hr
      · rw [sq, mul_comm]
        exact mul_le_mul_of_nonneg_right (eigVal_antitone hV hr) (eigVal_pos hV r).le
      · simp
    rw [eigTail, eigMat_frob_eq]
    exact hle_sum.trans (mul_le_mul_of_nonneg_left htr_le hlam.le)
  · split_ifs with hr
    · exact pow_le_pow_left₀ (eigVal_pos hV r).le (eigVal_antitone hV hr) 2
    · simp [sq_nonneg]

private lemma sum_dotProduct_eigVec_sq (hKn : K ≤ n) (b : Fin K → ℝ) :
    ∑ i : Fin n, (∑ k : Fin K, b k * eigVec hV ⟨k.1, lt_of_lt_of_le k.isLt hKn⟩ i) ^ 2 =
      b ⬝ᵥ b := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  have hterm (k l : Fin K) : (∑ i : Fin n,
      (b k * eigVec hV ⟨k.1, lt_of_lt_of_le k.isLt hKn⟩ i) *
        (b l * eigVec hV ⟨l.1, lt_of_lt_of_le l.isLt hKn⟩ i)) =
      b k * b l * (if k = l then 1 else 0) := by
    have hd := eigVec_dotProduct hV ⟨k.1, lt_of_lt_of_le k.isLt hKn⟩
      ⟨l.1, lt_of_lt_of_le l.isLt hKn⟩
    rw [show (if (⟨k.1, lt_of_lt_of_le k.isLt hKn⟩ : Fin n) =
        ⟨l.1, lt_of_lt_of_le l.isLt hKn⟩ then (1 : ℝ) else 0) = if k = l then 1 else 0 from
      if_congr (by simp [Fin.ext_iff]) rfl rfl] at hd
    rw [← hd, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp [hterm, dotProduct]

end EigMat

private lemma aemeasurable_errorQuadStat {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (V : Matrix (Fin n) (Fin n) ℝ) {w : Ω → Fin n → ℝ} (hw : AEMeasurable w P) :
    AEMeasurable (fun ω ↦ errorQuadStat V (w ω)) P :=
  (show Continuous (errorQuadStat V) by
    rw [show errorQuadStat V = fun x ↦ (x ⬝ᵥ (V *ᵥ x)) / (n : ℝ) from funext (errorQuadStat_def V)]
    fun_prop).measurable.comp_aemeasurable hw

private lemma tendsto_eigVal_div_shifted {n₀ : ℕ} {V : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {hV : ∀ n, n₀ ≤ n → (V n).PosDef} {L : ℝ} (N₀ : ℕ) (hN₀ : n₀ ≤ N₀)
    {idx : ℕ → ℕ} (hidx : ∀ m, idx (m + N₀) < m + N₀)
    (ht : Tendsto (fun n ↦ if hn : n₀ ≤ n then
      if hk : idx n < Fintype.card (Fin n) then
        Matrix.IsHermitian.eigenvalues₀ (hV n hn).isHermitian ⟨idx n, hk⟩ / (n : ℝ)
      else 0 else 0) atTop (𝓝 L)) :
    Tendsto (fun m ↦ eigVal (hV (m + N₀) (by omega)) ⟨idx (m + N₀), hidx m⟩ /
        ((m + N₀ : ℕ) : ℝ)) atTop (𝓝 L) := by
  refine (ht.comp (tendsto_add_atTop_nat N₀)).congr fun m ↦ ?_
  have hm : n₀ ≤ m + N₀ := by omega
  have hkm : idx (m + N₀) < Fintype.card (Fin (m + N₀)) := by simpa [Fintype.card_fin] using hidx m
  simp only [Function.comp_apply, dite_eq_left hm, dite_eq_left hkm, eigVal]; congr 2

end AppendixA2Helpers

section AppendixA2b

section ShiftedHelpers

variable {n₀ K N₀ : ℕ} (hN₀_n₀ : n₀ ≤ N₀) (hN₀_K : K + 1 ≤ N₀) {α : Fin K → ℝ}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {V : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {w : ∀ n, Ω n → Fin n → ℝ} {K_w : ℝ} (hK_w : 0 < K_w)
  (hV_posDef : ∀ n, n₀ ≤ n → (V n).PosDef) (hw_aem : ∀ n, AEMeasurable (w n) (P n))
  (hw_indep : ∀ n, n₀ ≤ n → iIndepFun (fun i ω ↦ w n ω i) (P n))
  (hw_mean : ∀ n, n₀ ≤ n → ∀ i : Fin n, ∫ ω, w n ω i ∂(P n) = 0)
  (hw_var : ∀ n, n₀ ≤ n → ∀ i : Fin n, Var[fun ω ↦ w n ω i; P n] = 1)
  (hw_psi2 : ∀ n, n₀ ≤ n → ∀ i : Fin n,
    eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w n ω i) (P n) ≤ ENNReal.ofReal K_w)

include hN₀_n₀ hN₀_K hK_w hV_posDef hw_aem hw_indep hw_mean hw_var hw_psi2

private lemma tendstoInDistribution_topEigProj (hK_pos : 1 ≤ K) (hα_pos : ∀ k : Fin K, 0 < α k)
    {C_diag : ℝ} (hdiag_le : ∀ n, n₀ ≤ n → ∀ i : Fin n, V n i i ≤ C_diag)
    (heig_last : Tendsto (fun m ↦ eigVal (hV_posDef (m + N₀) (by omega))
        ⟨K - 1, by omega⟩ / ((m + N₀ : ℕ) : ℝ)) atTop (𝓝 (α ⟨K - 1, by omega⟩)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Fin K → Ω' → ℝ} (hZ_indep : iIndepFun Z P')
    (hZ_law : ∀ k : Fin K, HasLaw (Z k) (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun m ω ↦ WithLp.toLp 2 fun k : Fin K ↦
        w (m + N₀) ω ⬝ᵥ eigVec (hV_posDef (m + N₀) (by omega)) ⟨k.1, by omega⟩)
      atTop (fun ω' ↦ WithLp.toLp 2 fun k : Fin K ↦ Z k ω') (fun m ↦ P (m + N₀)) P' := by
  let hVm : ∀ m : ℕ, (V (m + N₀)).PosDef := fun m ↦ hV_posDef (m + N₀) (by omega)
  let S : ∀ m : ℕ, Ω (m + N₀) → EuclideanSpace ℝ (Fin K) := fun m ω ↦
    WithLp.toLp 2 fun k : Fin K ↦ w (m + N₀) ω ⬝ᵥ eigVec (hVm m) ⟨k.1, by omega⟩
  let Zvec : Ω' → EuclideanSpace ℝ (Fin K) := fun ω' ↦ WithLp.toLp 2 fun k : Fin K ↦ Z k ω'
  have hS_aem m : AEMeasurable (S m) (P (m + N₀)) := by
    have hc : Continuous (fun v : Fin (m + N₀) → ℝ ↦
        WithLp.toLp 2 fun k : Fin K ↦ v ⬝ᵥ eigVec (hVm m) ⟨k.1, by omega⟩) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ by simp only [dotProduct]; fun_prop)
    exact hc.measurable.comp_aemeasurable (hw_aem (m + N₀))
  have hZvec_law : HasLaw Zvec (multivariateGaussian 0 1) P' := by
    have hpi := hZ_indep.hasLaw_pi hZ_law
    refine ⟨(PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hpi.aemeasurable, ?_⟩
    change P'.map (WithLp.toLp 2 ∘ fun ω' k ↦ Z k ω') = _
    rw [← AEMeasurable.map_map_of_aemeasurable
        (PiLp.continuous_toLp 2 _).measurable.aemeasurable hpi.aemeasurable,
      hpi.map_eq, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]; simp
  refine (cramerWold_euclideanSpace hS_aem hZvec_law.aemeasurable).mpr fun b ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0; simp only [zero_dotProduct]
    exact ⟨fun _ ↦ aemeasurable_const, aemeasurable_const,
      tendsto_const_nhds.congr fun _ ↦ Subtype.ext (by simp)⟩
  have hb_pos : 0 < b ⬝ᵥ b := by
    rcases Function.ne_iff.mp hb0 with ⟨k₀, hk₀⟩
    exact lt_of_lt_of_le (sq_pos_iff.mpr hk₀) (Finset.single_le_sum (fun k _ ↦ sq_nonneg (b k))
      (Finset.mem_univ k₀) |>.trans_eq (by simp [dotProduct, sq]))
  let sb : ℝ := Real.sqrt (b ⬝ᵥ b)
  have hsb_pos : 0 < sb := Real.sqrt_pos.mpr hb_pos
  have hsb_sq : sb ^ 2 = b ⬝ᵥ b := Real.sq_sqrt hb_pos.le
  let W : Ω' → ℝ := fun ω' ↦ sb⁻¹ * (b ⬝ᵥ (Zvec ω').ofLp)
  have hW_law : HasLaw W (gaussianReal 0 1) P' := by
    have hproj := ProbabilityTheory.hasLaw_inner_right_multivariateGaussian
      Matrix.PosSemidef.one hZvec_law (WithLp.toLp 2 b)
    rw [show (fun ω' ↦ ⟪Zvec ω', WithLp.toLp 2 b⟫) = fun ω' ↦ b ⬝ᵥ (Zvec ω').ofLp from
        funext fun _ ↦ by simp [PiLp.inner_apply, dotProduct], inner_zero_left] at hproj
    have hsc := ProbabilityTheory.gaussianReal_const_mul hproj sb⁻¹
    refine ⟨hsc.aemeasurable, hsc.map_eq.trans ?_⟩
    congr 1; · simp
    · ext
      change sb⁻¹ ^ 2 * ((WithLp.toLp 2 b).ofLp ⬝ᵥ (1 : Matrix (Fin K) (Fin K) ℝ) *ᵥ
        (WithLp.toLp 2 b).ofLp) = 1
      rw [WithLp.ofLp_toLp, Matrix.one_mulVec, inv_pow, hsb_sq, inv_mul_cancel₀ hb_pos.ne']
  let c : ∀ m : ℕ, Fin (m + N₀) → ℝ := fun m i ↦
    ∑ k : Fin K, b k * eigVec (hVm m) ⟨k.1, by omega⟩ i
  let ξ : (m : ℕ) → ℕ → Ω (m + N₀) → ℝ := fun m i ω ↦
    if hi : i < m + N₀ then c m ⟨i, hi⟩ * w (m + N₀) ω ⟨i, hi⟩ else 0
  have hw_c m (i : Fin (m + N₀)) :
      AEStronglyMeasurable (fun ω ↦ w (m + N₀) ω i) (P (m + N₀)) :=
    ((measurable_pi_apply i).comp_aemeasurable (hw_aem (m + N₀))).aestronglyMeasurable
  have hξ_sum m ω : (sb⁻¹ * ∑ i ∈ Finset.range (m + N₀), ξ m i ω) =
      sb⁻¹ * (b ⬝ᵥ (S m ω).ofLp) := by
    congr 1; rw [← Fin.sum_univ_eq_sum_range]
    simp only [ξ, dite_true, Fin.is_lt, Fin.eta, c, S, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hξ_indep m : iIndepFun ((Finset.range (m + N₀)).restrict (ξ m)) (P (m + N₀)) :=
    ((hw_indep (m + N₀) (by omega)).precomp
      (g := fun i : ↥(Finset.range (m + N₀)) ↦ (⟨i.1, Finset.mem_range.mp i.2⟩ : Fin (m + N₀)))
      (fun _ _ h ↦ Subtype.ext (Fin.mk.inj h))).comp
      (fun i y ↦ c m ⟨i.1, Finset.mem_range.mp i.2⟩ * y) (fun _ ↦ by fun_prop) |>.congr
      fun i ↦ ae_of_all _ fun ω ↦ by simp [ξ, Finset.mem_range.mp i.2]
  have hξ_sq m : sb ^ 2 = ∑ i ∈ Finset.range (m + N₀), ∫ ω, ξ m i ω ^ 2 ∂(P (m + N₀)) := by
    rw [hsb_sq, ← Fin.sum_univ_eq_sum_range]
    simp_rw [show ∀ i : Fin (m + N₀), ∫ ω, ξ m i ω ^ 2 ∂(P (m + N₀)) = c m i ^ 2 from fun i ↦ by
      simp [ξ, dite_eq_left i.isLt, mul_pow, integral_const_mul,
        (integral_sq_eq_one (hw_c m i) (hw_mean (m + N₀) (by omega) i)
          (hw_var (m + N₀) (by omega) i)).2]]
    exact (sum_dotProduct_eigVec_sq (hVm m) (by omega) b).symm
  let M : ℕ → ℝ := fun m ↦ (K : ℝ) * C_diag / eigVal (hVm m) ⟨K - 1, by omega⟩
  have hM_tendsto : Tendsto M atTop (𝓝 0) := by
    have hnum : Tendsto (fun m ↦ (K : ℝ) * C_diag / ((m + N₀ : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀))
    simpa [zero_div] using (hnum.div heig_last (hα_pos ⟨K - 1, by omega⟩).ne').congr'
      (Eventually.of_forall fun m ↦ by
        have hm_ne : ((m + N₀ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + N₀ ≠ 0)
        simp only [Pi.div_apply, M]; field_simp [hm_ne])
  have hξ_lyap : Tendsto (fun m ↦ sb ^ (-(2 + (1 : ℝ))) * ∑ i ∈ Finset.range (m + N₀),
      ∫ ω, |ξ m i ω| ^ (2 + (1 : ℝ)) ∂(P (m + N₀))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ mul_nonneg (Real.rpow_nonneg hsb_pos.le _)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      (fun m ↦ ?_) (by simpa using (hM_tendsto.sqrt).const_mul (3 * K_w ^ 3))
    rw [show sb ^ (-(2 + (1 : ℝ))) = (sb ^ 3)⁻¹ by
      rw [show -(2 + (1 : ℝ)) = (-3 : ℤ) by norm_num, Real.rpow_intCast]; norm_num,
      ← Fin.sum_univ_eq_sum_range]
    have hterm (i : Fin (m + N₀)) : ∫ ω, |ξ m i ω| ^ (2 + (1 : ℝ)) ∂(P (m + N₀)) ≤
        3 * K_w ^ 3 * sb * Real.sqrt (M m) * c m i ^ 2 := by
      have h3 := integrable_abs_pow_three_and_integral_le_of_eLuxemburgNorm_two
        (hw_c m i) hK_w.le (hw_psi2 (m + N₀) (by omega) i)
      have hcs : c m i ^ 2 ≤ sb ^ 2 * M m := by
        rw [hsb_sq, show b ⬝ᵥ b = ∑ k : Fin K, b k ^ 2 from by simp [dotProduct, sq]]
        refine (Finset.sum_mul_sq_le_sq_mul_sq _ b _).trans (mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum fun k _ ↦ eigVec_sq_le_diag_div (hVm m) hK_pos (by omega)
            (hdiag_le (m + N₀) (by omega)) i k).trans_eq (by simp [M, mul_div_assoc]))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have habs : |c m i| ≤ sb * Real.sqrt (M m) := by
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
        exact (Real.sqrt_le_sqrt hcs).trans_eq
          (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsb_pos.le])
      rw [show (fun ω ↦ |ξ m i ω| ^ (2 + (1 : ℝ))) = fun ω ↦ |c m i| ^ 3 * |w (m + N₀) ω i| ^ 3
          from funext fun ω ↦ by simp only [ξ, dite_eq_left i.isLt, Fin.eta, abs_mul, mul_pow,
            show (2 + (1 : ℝ)) = (3 : ℕ) by norm_num, Real.rpow_natCast],
        integral_const_mul, show |c m i| ^ 3 = |c m i| * c m i ^ 2 by rw [← sq_abs]; ring]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right habs (sq_nonneg _)) h3.2
        (integral_nonneg fun _ ↦ by positivity) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
      (inv_nonneg.mpr (pow_nonneg hsb_pos.le 3))).trans_eq (by
      rw [← Finset.mul_sum, (sum_dotProduct_eigVec_sq (hVm m) (by omega) b).trans hsb_sq.symm]
      field_simp [hsb_pos.ne'])
  have hclt := lyapunov_triangular_clt zero_lt_one (fun _ ↦ hsb_pos)
    (fun m i hi ↦ by simp only [ξ, dite_eq_left hi]; exact (hw_c m ⟨i, hi⟩).const_mul _)
    (fun m i hi ↦ by
      simp only [ξ, dite_eq_left hi, abs_mul, mul_pow,
        show (2 + (1 : ℝ)) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      exact (integrable_abs_pow_three_and_integral_le_of_eLuxemburgNorm_two
        (hw_c m ⟨i, hi⟩) hK_w.le (hw_psi2 (m + N₀) (by omega) ⟨i, hi⟩)).1.const_mul _)
    hξ_indep (fun m i hi ↦ by simp only [ξ, dite_eq_left hi, integral_const_mul,
      hw_mean (m + N₀) (by omega) ⟨i, hi⟩, mul_zero]) hξ_sq hξ_lyap hW_law
  simp_rw [hξ_sum] at hclt
  refine (hclt.continuous_comp (g := fun y : ℝ ↦ sb * y) (by fun_prop)).congr
    (fun m ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω' ↦ ?_) <;>
    simp [W, ← mul_assoc, mul_inv_cancel₀ hsb_pos.ne']

private lemma tendsto_measureReal_tailQuad_ge
    (hV_trace : ∀ n, n₀ ≤ n → (V n).trace = (n : ℝ))
    (heig_top : ∀ k : Fin K, Tendsto (fun m ↦ eigVal (hV_posDef (m + N₀) (by omega))
        ⟨k.1, by omega⟩ / ((m + N₀ : ℕ) : ℝ)) atTop (𝓝 (α k)))
    (heig_tail : Tendsto (fun m ↦ eigVal (hV_posDef (m + N₀) (by omega))
        ⟨K, by omega⟩ / ((m + N₀ : ℕ) : ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P (m + N₀)).real {ω | ε / 2 ≤
      |quadForm (eigTail (hV_posDef (m + N₀) (by omega)) K)
        (fun i ω' ↦ w (m + N₀) ω' i) ω / ((m + N₀ : ℕ) : ℝ) - (1 - ∑ k : Fin K, α k)|})
      atTop (𝓝 0) := by
  let hVm : ∀ m : ℕ, (V (m + N₀)).PosDef := fun m ↦ hV_posDef (m + N₀) (by omega)
  let Vtail : ∀ m : ℕ, Matrix (Fin (m + N₀)) (Fin (m + N₀)) ℝ := fun m ↦ eigTail (hVm m) K
  have htr_tendsto : Tendsto (fun m ↦ (Vtail m).trace / ((m + N₀ : ℕ) : ℝ))
      atTop (𝓝 (1 - ∑ k : Fin K, α k)) := by
    refine (tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ fun k _ ↦ heig_top k)).congr
      fun m ↦ ?_
    have hm_ne : ((m + N₀ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + N₀ ≠ 0)
    rw [eigTail_trace _ (by omega), hV_trace (m + N₀) (by omega), sub_div, div_self hm_ne,
      Finset.sum_div]
  let c_hw : ℝ := min ((ε / 4) ^ 2 / K_w ^ 4) ((ε / 4) / K_w ^ 2)
  have hc_hw_pos : 0 < c_hw := lt_min (by positivity) (by positivity)
  have hratio_top :
      Tendsto (fun m : ℕ ↦ ((m + N₀ : ℕ) : ℝ) / eigVal (hVm m) ⟨K, by omega⟩) atTop atTop :=
    (Filter.Tendsto.inv_tendsto_nhdsGT_zero <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ heig_tail <|
        Eventually.of_forall fun m ↦ div_pos (eigVal_pos (hVm m) ⟨K, by omega⟩)
          (by exact_mod_cast (by omega : 0 < m + N₀))).congr fun m ↦ by simp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using (Real.tendsto_exp_atBot.comp ((hratio_top.const_mul_atTop
      hc_hw_pos).const_mul_atTop_of_neg (by norm_num : -(1 / 131072 : ℝ) < 0))).const_mul 2)
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp htr_tendsto).eventually
    (gt_mem_nhds (by positivity : 0 < ε / 4))] with m hm_tr
  set nR : ℝ := ((m + N₀ : ℕ) : ℝ); let lamK := eigVal (hVm m) ⟨K, by omega⟩
  have hm_pos : 0 < nR := by dsimp only [nR]; exact_mod_cast (by omega : 0 < m + N₀)
  have hsub : {ω | ε / 2 ≤ |quadForm (Vtail m) (fun i ω' ↦ w (m + N₀) ω' i) ω / nR -
      (1 - ∑ k : Fin K, α k)|} ⊆
      {ω | nR * (ε / 4) ≤
        |quadForm (Vtail m) (fun i ω' ↦ w (m + N₀) ω' i) ω - (Vtail m).trace|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri := (abs_add_le
      ((quadForm (Vtail m) (fun i ω' ↦ w (m + N₀) ω' i) ω - (Vtail m).trace) / nR)
      ((Vtail m).trace / nR - (1 - ∑ k : Fin K, α k))).trans_eq (by rw [abs_div, abs_of_pos hm_pos])
    rw [sub_div, sub_add_sub_cancel] at htri
    have hm_tr' : |(Vtail m).trace / nR - (1 - ∑ k : Fin K, α k)| < ε / 4 := by
      simpa [nR, Real.norm_eq_abs] using hm_tr
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hm_pos).1 (by linarith))
  have hlam_pos : 0 < lamK := eigVal_pos (hVm m) ⟨K, by omega⟩
  obtain ⟨hne, hfrob_pos, hfrob0, hspec⟩ := eigTail_props (hVm m) (by omega : K < m + N₀)
  have hfrob : ∑ i : Fin (m + N₀), ∑ j : Fin (m + N₀), Vtail m i j ^ 2 ≤ lamK * nR := by
    simpa only [nR, hV_trace (m + N₀) (by omega)] using hfrob0
  have hspec_pos : 0 < Matrix.spectralNorm (Vtail m) := lt_of_le_of_ne
    (Matrix.spectralNorm_nonneg _) (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff (Vtail m)).1 hne))
  have hhw := hansonWright_orliczPsi2_unitVar hK_w (hw_indep (m + N₀) (by omega))
    (fun i ↦ ((measurable_pi_apply i).comp_aemeasurable (hw_aem (m + N₀))).aestronglyMeasurable)
    (hw_mean (m + N₀) (by omega)) (hw_var (m + N₀) (by omega))
    (hw_psi2 (m + N₀) (by omega)) hne (by positivity : 0 ≤ nR * (ε / 4))
  have hmin : c_hw * (nR / lamK) ≤ min
      ((nR * (ε / 4)) ^ 2 / (K_w ^ 4 * ∑ i : Fin (m + N₀), ∑ j : Fin (m + N₀), Vtail m i j ^ 2))
      ((nR * (ε / 4)) / (K_w ^ 2 * Matrix.spectralNorm (Vtail m))) := by
    refine le_min ?_ ?_
    · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
        (by dsimp only [lamK]; field_simp [hm_pos.ne', hlam_pos.ne', hK_w.ne'])).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hfrob (by positivity)))
    · exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (by dsimp only [lamK]; field_simp [hlam_pos.ne', hK_w.ne'])).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hspec (by positivity)))
  refine ((measureReal_mono hsub).trans hhw).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 ((mul_le_mul_of_nonpos_left hmin
      (by norm_num : -(1 / 131072 : ℝ) ≤ 0)).trans_eq
      (by dsimp only [nR, lamK]; push_cast; ring))) zero_le_two)

end ShiftedHelpers

/-- **Appendix Lemma A.2(b)** (`\label{lemma: non stable for non standardized epsilon}`,
`arXiv:2410.05567v1` lines 1175--1183): under Assumption 1(i)+(iv) (`K ≥ 1`, top `K` eigenvalues
`λ_k↓(V_n) / n → α k ∈ (0, 1]` with `∑ k, α k ≤ 1` and tail `λ_K↓(V_n) / n → 0`),
`errorQuadStat (V n) (w n ω)` converges in distribution to
`∑ k, α k * Z k ^ 2 + (1 - ∑ k, α k)` for i.i.d. standard Gaussian `Z`. -/
theorem tendstoInDistribution_errorQuadStat_of_eig {n₀ K : ℕ} (hK_pos : 1 ≤ K) {α : Fin K → ℝ}
    (hα_mem : ∀ k : Fin K, α k ∈ Set.Ioc 0 1) (hα_sum : ∑ k : Fin K, α k ≤ 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {V : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {w : ∀ n, Ω n → Fin n → ℝ} {K_w C_diag : ℝ} (hK_w : 0 < K_w)
    (hV_posDef : ∀ n, n₀ ≤ n → (V n).PosDef) (hV_trace : ∀ n, n₀ ≤ n → (V n).trace = (n : ℝ))
    (hdiag_le : ∀ n, n₀ ≤ n → ∀ i : Fin n, V n i i ≤ C_diag)
    (hw_aem : ∀ n, AEMeasurable (w n) (P n))
    (hw_indep : ∀ n, n₀ ≤ n → iIndepFun (fun i ω ↦ w n ω i) (P n))
    (hw_mean : ∀ n, n₀ ≤ n → ∀ i : Fin n, ∫ ω, w n ω i ∂(P n) = 0)
    (hw_var : ∀ n, n₀ ≤ n → ∀ i : Fin n, Var[fun ω ↦ w n ω i; P n] = 1)
    (hw_psi2 : ∀ n, n₀ ≤ n → ∀ i : Fin n,
      eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w n ω i) (P n) ≤ ENNReal.ofReal K_w)
    (heig_top : ∀ k : Fin K, Tendsto (fun n ↦ if hn : n₀ ≤ n then
      if hk : (k : ℕ) < Fintype.card (Fin n) then
        Matrix.IsHermitian.eigenvalues₀ (hV_posDef n hn).isHermitian ⟨k, hk⟩ / (n : ℝ)
      else 0 else 0) atTop (𝓝 (α k)))
    (heig_tail : Tendsto (fun n ↦ if hn : n₀ ≤ n then
      if hK : K < Fintype.card (Fin n) then
        Matrix.IsHermitian.eigenvalues₀ (hV_posDef n hn).isHermitian ⟨K, hK⟩ / (n : ℝ)
      else 0 else 0) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Fin K → Ω' → ℝ} (hZ_indep : iIndepFun Z P')
    (hZ_law : ∀ k : Fin K, HasLaw (Z k) (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ errorQuadStat (V n) (w n ω)) atTop
      (fun ω' ↦ ∑ k : Fin K, α k * Z k ω' ^ 2 + (1 - ∑ k : Fin K, α k)) P P' := by
  let _ := hα_sum; let N₀ : ℕ := max n₀ (K + 1)
  have hN₀_n₀ : n₀ ≤ N₀ := le_max_left _ _; have hN₀_K : K + 1 ≤ N₀ := le_max_right _ _
  let hVm : ∀ m : ℕ, (V (m + N₀)).PosDef := fun m ↦ hV_posDef (m + N₀) (by omega)
  have heig_top_shift k : Tendsto (fun m ↦ eigVal (hVm m) ⟨k.1, by omega⟩ /
      ((m + N₀ : ℕ) : ℝ)) atTop (𝓝 (α k)) :=
    tendsto_eigVal_div_shifted N₀ hN₀_n₀ (fun _ ↦ by omega) (heig_top k)
  have heig_tail_shift :
      Tendsto (fun m ↦ eigVal (hVm m) ⟨K, by omega⟩ / ((m + N₀ : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_eigVal_div_shifted N₀ hN₀_n₀ (fun _ ↦ by omega) heig_tail
  have hS_clt := tendstoInDistribution_topEigProj hN₀_n₀ hN₀_K hK_w hV_posDef hw_aem hw_indep
    hw_mean hw_var hw_psi2 hK_pos (fun k ↦ (hα_mem k).1) hdiag_le
    (heig_top_shift ⟨K - 1, by omega⟩) hZ_indep hZ_law
  let g : EuclideanSpace ℝ (Fin K) → ℝ := fun x ↦
    ∑ k : Fin K, α k * x k ^ 2 + (1 - ∑ k : Fin K, α k)
  let Sω : ∀ m : ℕ, Ω (m + N₀) → Fin K → ℝ := fun m ω k ↦
    w (m + N₀) ω ⬝ᵥ eigVec (hVm m) ⟨k.1, by omega⟩
  have h_quad_shift : TendstoInDistribution (fun m ω ↦ errorQuadStat (V (m + N₀)) (w (m + N₀) ω))
      atTop (fun ω' ↦ ∑ k : Fin K, α k * Z k ω' ^ 2 + (1 - ∑ k : Fin K, α k))
      (fun m ↦ P (m + N₀)) P' := by
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge
      (hS_clt.continuous_comp (g := g) (by dsimp only [g]; fun_prop))
      (fun m ↦ aemeasurable_errorQuadStat (V (m + N₀)) (hw_aem (m + N₀))) fun ε hε ↦ ?_
    let err₁ : ∀ m : ℕ, Ω (m + N₀) → ℝ := fun m ω ↦ ∑ k : Fin K,
      |eigVal (hVm m) ⟨k.1, by omega⟩ / ((m + N₀ : ℕ) : ℝ) - α k| * Sω m ω k ^ 2
    let err₂ : ∀ m : ℕ, Ω (m + N₀) → ℝ := fun m ω ↦
      |quadForm (eigTail (hVm m) K) (fun i ω' ↦ w (m + N₀) ω' i) ω / ((m + N₀ : ℕ) : ℝ) -
        (1 - ∑ k : Fin K, α k)|
    have herr₁_tendsto :
        Tendsto (fun m ↦ (P (m + N₀)).real {ω | ε / 2 ≤ err₁ m ω}) atTop (𝓝 0) := by
      have hsum_coeff : Tendsto (fun m ↦ ∑ k : Fin K, |eigVal (hVm m) ⟨k.1, by omega⟩ /
          ((m + N₀ : ℕ) : ℝ) - α k|) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun k _ ↦
          tendsto_iff_norm_sub_tendsto_zero.mp (heig_top_shift k)
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
        (by simpa only [mul_zero] using hsum_coeff.const_mul (ε / 2)⁻¹)
      have hSk k : Integrable (fun ω ↦ Sω m ω k ^ 2) (P (m + N₀)) ∧
          ∫ ω, Sω m ω k ^ 2 ∂(P (m + N₀)) = 1 := by
        have hs := integral_sq_sum_mul_eq (hw_aem (m + N₀)) (hw_indep (m + N₀) (by omega))
          (hw_mean (m + N₀) (by omega)) (hw_var (m + N₀) (by omega))
          (eigVec (hVm m) ⟨k.1, by omega⟩)
        have hdot1 : ∑ i : Fin (m + N₀), eigVec (hVm m) ⟨k.1, by omega⟩ i ^ 2 = 1 := by
          simpa only [dotProduct, ← sq, ite_true] using
            eigVec_dotProduct (hVm m) ⟨k.1, by omega⟩ ⟨k.1, by omega⟩
        simpa only [Sω, dotProduct, mul_comm, hdot1] using hs
      have herr₁_nn : 0 ≤ᵐ[P (m + N₀)] err₁ m := ae_of_all _ fun ω ↦
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
      have hm_ineq := mul_meas_ge_le_integral_of_nonneg herr₁_nn
        (integrable_finsetSum Finset.univ fun k _ ↦ (hSk k).1.const_mul _) (ε / 2)
      rw [show ∫ ω, err₁ m ω ∂(P (m + N₀)) =
          ∑ k : Fin K, |eigVal (hVm m) ⟨k.1, by omega⟩ / ((m + N₀ : ℕ) : ℝ) - α k| by
        simp_rw [err₁, integral_finsetSum Finset.univ fun k _ ↦ (hSk k).1.const_mul _,
          integral_const_mul, (hSk _).2, mul_one]] at hm_ineq
      exact (le_inv_mul_iff₀ (half_pos hε)).mpr hm_ineq
    have herr₂_tendsto := tendsto_measureReal_tailQuad_ge hN₀_n₀ hN₀_K hK_w hV_posDef hw_aem
      hw_indep hw_mean hw_var hw_psi2 hV_trace heig_top_shift heig_tail_shift hε
    have hdist_le m ω : dist (errorQuadStat (V (m + N₀)) (w (m + N₀) ω))
        (g (WithLp.toLp 2 (Sω m ω))) ≤ err₁ m ω + err₂ m ω := by
      let q := quadForm (eigTail (hVm m) K) (fun i ω' ↦ w (m + N₀) ω' i) ω
      have hqf : q = w (m + N₀) ω ⬝ᵥ (eigTail (hVm m) K *ᵥ w (m + N₀) ω) := by
        simp only [q, quadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
        congr! 2 with i _ j _; ring
      rw [Real.dist_eq, errorQuadStat_def,
        eigTail_split (hVm m) (by omega : K ≤ m + N₀) (w (m + N₀) ω), add_div, ← hqf,
        show g (WithLp.toLp 2 (Sω m ω)) =
          (∑ k : Fin K, α k * Sω m ω k ^ 2) + (1 - ∑ k : Fin K, α k) from rfl,
        show (∑ k : Fin K, eigVal (hVm m) ⟨k.1, by omega⟩ * Sω m ω k ^ 2) / ((m + N₀ : ℕ) : ℝ) +
          q / ((m + N₀ : ℕ) : ℝ) -
          ((∑ k : Fin K, α k * Sω m ω k ^ 2) + (1 - ∑ k : Fin K, α k)) =
          (∑ k : Fin K, (eigVal (hVm m) ⟨k.1, by omega⟩ / ((m + N₀ : ℕ) : ℝ) - α k) *
            Sω m ω k ^ 2) + (q / ((m + N₀ : ℕ) : ℝ) - (1 - ∑ k : Fin K, α k)) by
        rw [Finset.sum_div]; simp_rw [mul_div_right_comm, sub_mul, Finset.sum_sub_distrib]; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (Sω m ω k))])
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
      (by simpa only [add_zero] using herr₁_tendsto.add herr₂_tendsto)
    have hsub : {ω | ε ≤ dist (errorQuadStat (V (m + N₀)) (w (m + N₀) ω))
        ((g ∘ fun ω ↦ WithLp.toLp 2 (Sω m ω)) ω)} ⊆
        {ω | ε / 2 ≤ err₁ m ω} ∪ {ω | ε / 2 ≤ err₂ m ω} := fun ω hω ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq, Function.comp_apply] at hω ⊢
      by_contra! hnot; linarith [hω.trans (hdist_le m ω)]
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  exact ⟨fun n ↦ aemeasurable_errorQuadStat (V n) (hw_aem n), h_quad_shift.aemeasurable_limit,
    (Filter.tendsto_add_atTop_iff_nat N₀).mp h_quad_shift.tendsto⟩

/-- Specialization of Appendix Lemma A.2(b) to `RegularityConditions` (Assumption 1). -/
theorem RegularityConditions.tendstoInDistribution_errorQuadStat_of_eig
    {n₀ : ℕ} {d_dim : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {SigmaX : ∀ n, Matrix (Fin (d_dim n)) (Fin (d_dim n)) ℝ}
    {Z_cov : ∀ n, Ω n → Matrix (Fin n) (Fin (d_dim n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (hreg : RegularityConditions n₀ d_dim P V SigmaX Z_cov w σ K_w K_z V_lo V_up)
    (hw_aem : ∀ n, AEMeasurable (w n) (P n)) {K : ℕ} (hK_pos : 1 ≤ K) {α : Fin K → ℝ}
    (hα_mem : ∀ k : Fin K, α k ∈ Set.Ioc 0 1) (hα_sum : ∑ k : Fin K, α k ≤ 1)
    (heig_top : ∀ k : Fin K, Tendsto (fun n ↦ if hn : n₀ ≤ n then
      if hk : (k : ℕ) < Fintype.card (Fin n) then
        Matrix.IsHermitian.eigenvalues₀ (hreg.V_posDef n hn).isHermitian ⟨k, hk⟩ / (n : ℝ)
      else 0 else 0) atTop (𝓝 (α k)))
    (heig_tail : Tendsto (fun n ↦ if hn : n₀ ≤ n then
      if hK : K < Fintype.card (Fin n) then
        Matrix.IsHermitian.eigenvalues₀ (hreg.V_posDef n hn).isHermitian ⟨K, hK⟩ / (n : ℝ)
      else 0 else 0) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Fin K → Ω' → ℝ} (hZ_indep : iIndepFun Z P')
    (hZ_law : ∀ k : Fin K, HasLaw (Z k) (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ errorQuadStat (V n) (w n ω)) atTop
      (fun ω' ↦ ∑ k : Fin K, α k * Z k ω' ^ 2 + (1 - ∑ k : Fin K, α k)) P P' :=
  Papers.arxiv_2410_05567.tendstoInDistribution_errorQuadStat_of_eig hK_pos hα_mem hα_sum
    hreg.K_w_pos hreg.V_posDef hreg.V_trace (fun _ hn i ↦ hreg.diag_V_le hn i)
    hw_aem hreg.w_indep hreg.w_mean hreg.w_var hreg.w_psi2
    heig_top heig_tail hZ_indep hZ_law

end AppendixA2b

end Papers.arxiv_2410_05567
